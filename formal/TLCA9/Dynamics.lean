import TLCA9.Inputs
import TLCA9.Examples

namespace TLCA9
universe u
variable {S : Type u} {x y z : Term S} {k n : Nat}

/-- One simultaneous round of independent free-occurrence replacements,
followed by exactly one ordinary β step. Replacements are never steps alone. -/
def InputStep (x z : Term S) : Prop := ∃ y, Fill 0 x y ∧ Step y z

theorem Step.withInputs (s : Step x y) : InputStep x y := ⟨x, .refl _ _, s⟩

inductive InputRun : Term S → Nat → Prop
  | zero (m) : InputRun m 0
  | next {m x n} : InputStep m x → InputRun x n → InputRun m (n+1)

inductive InputWN : Term S → Prop
  | stop {m} : (∀ t, ¬InputStep m t) → InputWN m
  | more {m t} : InputStep m t → InputWN t → InputWN m

def InputSN (m : Term S) : Prop :=
  ¬ ∃ r : Nat → Term S, r 0 = m ∧ ∀ i, InputStep (r i) (r (i+1))

theorem Fill.run (e : Fill k x y) (r : Run y n) : Run x n := by
  induction r generalizing x with
  | zero => exact .zero _
  | next s _ ih =>
    obtain ⟨_,h,g⟩ := e.pull s
    exact .next h (ih g)

/-- The set of lengths is unchanged, despite unbounded branching. -/
theorem input_run_iff : InputRun x n ↔ Run x n := by
  constructor
  · intro h
    induction h with
    | zero => exact .zero _
    | next s _ ih =>
      obtain ⟨_,e,r⟩ := s
      exact e.run (.next r ih)
  · intro h
    induction h with
    | zero => exact .zero _
    | next s _ ih => exact .next s.withInputs ih

theorem Fill.weak (e : Fill k x y) (h : WN y) : WN x := by
  obtain ⟨z,p,nf⟩ := h
  induction p generalizing x with
  | nil =>
    refine ⟨_,.nil,?_⟩
    rintro ⟨t,s⟩
    obtain ⟨u,r,_⟩ := e.push s
    exact nf ⟨u,r⟩
  | cons s _ ih =>
    obtain ⟨u,r,g⟩ := e.pull s
    obtain ⟨_,h,hu⟩ := ih g nf
    exact ⟨_,.cons r h,hu⟩

theorem input_wn_iff : InputWN x ↔ WN x := by
  constructor
  · intro hw
    induction hw with
    | stop h =>
      refine ⟨_,.nil,?_⟩
      rintro ⟨t,s⟩
      exact h t s.withInputs
    | more h _ ih =>
      obtain ⟨_,e,r⟩ := h
      obtain ⟨_,p,nf⟩ := ih
      exact e.weak ⟨_,.cons r p,nf⟩
  · rintro ⟨n,r,nf⟩
    induction r with
    | nil =>
      apply InputWN.stop
      rintro _ ⟨_,e,s⟩
      obtain ⟨_,h,_⟩ := e.pull s
      exact nf ⟨_,h⟩
    | cons s _ ih => exact .more s.withInputs (ih nf)

theorem input_sn_iff : InputSN x ↔ SN x := by
  constructor
  · rintro h ⟨r,rfl,hr⟩
    exact h ⟨r,rfl,fun i => (hr i).withInputs⟩
  · rintro h ⟨r,rfl,hr⟩
    have hh (n i : Nat) : InputRun (r i) n := by
      induction n generalizing i with
      | zero => exact .zero _
      | succ n ih => exact .next (hr i) (ih _)
    obtain ⟨c,hc⟩ := (bounded_iff_sn _).mpr h
    exact Nat.not_succ_le_self c (hc _ (input_run_iff.mp (hh (c+1) 0)))

/-- An exact length to a normal endpoint, rather than an arbitrary prefix. -/
inductive Finishes (R : Term S → Term S → Prop) : Term S → Nat → Prop
  | stop {m} : (∀ t, ¬R m t) → Finishes R m 0
  | more {m t i} : R m t → Finishes R t i → Finishes R m (i+1)

theorem Fill.finishes (e : Fill k x y) (r : Finishes Step y n) :
    Finishes Step x n := by
  induction r generalizing x with
  | stop nf =>
    apply Finishes.stop
    intro t s
    obtain ⟨u,h,_⟩ := e.push s
    exact nf u h
  | more s _ ih =>
    obtain ⟨_,h,g⟩ := e.pull s
    exact .more h (ih g)

/-- Changing inputs preserves the exact lengths of terminating reductions.
In particular a missing length between two attainable ones stays missing. -/
theorem input_finishes_iff : Finishes InputStep x n ↔ Finishes Step x n := by
  constructor
  · intro h
    induction h with
    | stop nf => exact .stop (fun t s => nf t s.withInputs)
    | more s _ ih =>
      obtain ⟨_,e,r⟩ := s
      exact e.finishes (.more r ih)
  · intro h
    induction h with
    | stop nf =>
      apply Finishes.stop
      rintro _ ⟨_,e,s⟩
      obtain ⟨_,h,_⟩ := e.pull s
      exact nf _ h
    | more s _ ih => exact .more s.withInputs ih

namespace Examples
open Term

/-- The legal term D has infinitely many one-step outputs with changing inputs. -/
theorem branches (i : Nat) : InputStep D (.v i) := by
  have e : Fill 0 (.v 0) (Term.v i : Term Nat) :=
    .input (x := .v i) (Nat.le_refl 0) (by intro t h; cases h) (by intro _ _ h; cases h)
  exact ⟨_, .app (.refl 0 I) e, @Step.contract Nat U (.v 0) (.v i)⟩

/-- The step to index 1 is impossible under ordinary β. -/
theorem strict : InputStep D (.v 1) ∧ ¬Step D (.v 1) := by
  refine ⟨branches 1, ?_⟩
  intro h
  have only {n : Term Nat} (e : Step D n) : n = .v 0 := by
    cases e with
    | contract => rfl
    | fn e =>
      cases e with
      | ann r | body r => cases r
    | arg e => cases e
  cases only h

end Examples
end TLCA9

namespace TLCA9.Examples
open Term

/-- The two side conditions on replacements matter. As a warning, this
typed normal application could loop if normal lambdas were allowed. -/
def fx : Term Nat := .ap (.v 0) (.v 1)
def delta : Term Nat := .abs U (.ap (.v 0) (.v 0))

theorem normal_start : Derives toy [.all U U,U] fx U ∧ (∀ n, ¬Step fx n) := by
  have p : Derives toy [U] (.all U U) (.s 1) := .weak two_products.1 ax_one
  have f : Derives toy [.all U U,U] (.v 0) (.all U U) := .start p
  have x : Derives toy [U] (.v 0) U := .start ax_one
  have x' : Derives toy [.all U U,U] (.v 1) U := .weak x p
  refine ⟨Derives.elim f x', ?_⟩
  intro _ h
  cases h with
  | fn h | arg h => cases h

theorem forbidden_payload :
    (∀ n, ¬Step delta n) ∧ Step (.ap delta delta) (.ap delta delta) := by
  refine ⟨?_, @Step.contract Nat U (.ap (.v 0) (.v 0)) delta⟩
  intro _ h
  cases h with
  | ann e => cases e
  | body e =>
    cases e with
    | fn g | arg g => cases g

end TLCA9.Examples
