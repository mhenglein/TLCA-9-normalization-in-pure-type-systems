import Lean

/- Focused clean kernel replay. This is a separate executable, never imported
by any proof. Like LeanChecker it reads private bodies and starts from an empty
kernel. Unlike a replay of the entire library, only dependencies are admitted. -/
open Lean

abbrev Closure := Std.HashMap Name ConstantInfo

def gather (env : Kernel.Environment) (roots : List Name) : IO Closure := do
  let mut todo := roots.toArray
  let mut seen : Closure := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    let some ci := env.find? n | throw (IO.userError s!"unknown constant {n}")
    if ci.isUnsafe || ci.isPartial then
      throw (IO.userError s!"unsafe or partial dependency {n}")
    seen := seen.insert n ci
    for d in ci.getUsedConstantsAsSet do todo := todo.push d
    match ci with
    | .inductInfo i => todo := todo ++ i.all.toArray
    | .ctorInfo i => todo := todo.push i.induct
    | .quotInfo _ => todo := todo.push `Eq
    | _ => pure ()
  return seen

def axiomNames (cs : Closure) : List String :=
  ((cs.toList.filterMap fun (n,c) => if c.isAxiom then some n.toString else none).mergeSort)

unsafe def main (args : List String) : IO Unit := do
  let mod :: targets := args | throw (IO.userError "Provide a module and the theorem names")
  if targets.isEmpty then throw (IO.userError "Empty theorem list")
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := mod.toName}] {} fun env => do
    let roots := targets.map String.toName
    let source := env.toKernelEnv
    for n in roots do
      unless (source.find? n).any (·.isTheorem) do
        throw (IO.userError s!"expected theorem {n}")
    let cs ← gather source roots
    let axs := axiomNames cs
    let allow := ["Classical.choice", "Quot.sound", "propext"]
    unless axs.all (allow.contains ·) do throw (IO.userError s!"unexpected axioms {axs}")
    IO.println s!"{mod}: {roots.length} roots, {cs.size} declarations, axioms {axs}"
    let fresh := (← mkEmptyEnvironment).toKernelEnv
    let checked ← fresh.replay cs
    for (n,ci) in cs.toList do
      let some ci' := checked.find? n | throw (IO.userError s!"not replayed {n}")
      unless ci'.type == ci.type do throw (IO.userError s!"changed type {n}")
    for n in roots do
      let some (.thmInfo t) := checked.find? n | throw (IO.userError s!"not checked {n}")
      let some (.thmInfo orig) := source.find? n | throw (IO.userError s!"missing {n}")
      unless t.value == orig.value do throw (IO.userError s!"changed proof {n}")
      IO.println s!"checked {n}"
    IO.println "Fresh kernel replay passed."
