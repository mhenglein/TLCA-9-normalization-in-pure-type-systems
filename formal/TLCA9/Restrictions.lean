import TLCA9.Dynamics

/- Check the two changes of hypothesis at the end of Section 5.
   The replacement test is the only parameter of the modified rule. -/
namespace TLCA9.Examples
open Term

def NormalTerm (m : Term Nat) := ∀ t, ¬Step m t

/-- The input rule with an explicit predicate on the inserted term. -/
inductive Replace (ok : Term Nat → Prop) : Nat → Term Nat → Term Nat → Prop
  | var {k i} : Replace ok k (.v i) (.v i)
  | put {k i a} : k ≤ i → ok a → Replace ok k (.v i) (raiseBy k 0 a)
  | sort {k s} : Replace ok k (.s s) (.s s)
  | app {k f g a b} : Replace ok k f g → Replace ok k a b →
      Replace ok k (.ap f a) (.ap g b)
  | lam {k A B m n} : Replace ok k A B → Replace ok (k+1) m n →
      Replace ok k (.abs A m) (.abs B n)
  | pi {k A B m n} : Replace ok k A B → Replace ok (k+1) m n →
      Replace ok k (.all A m) (.all B n)

def Changed (ok : Term Nat → Prop) (m t : Term Nat) :=
  ∃ u, Replace ok 0 m u ∧ Step u t

def permitted (a : Term Nat) := NormalTerm a ∧ NonLambda a

private theorem replace_iff {k : Nat} {m t : Term Nat} :
    Replace permitted k m t ↔ Fill k m t := by
  constructor
  · intro h
    induction h with
    | var => exact .var
    | put hi h => exact .input hi h.1 h.2
    | sort => exact .sort
    | app _ _ l r => exact .app l r
    | lam _ _ l r => exact .lam l r
    | pi _ _ l r => exact .pi l r
  · intro h
    induction h with
    | var => exact .var
    | input hi hn hl => exact .put hi ⟨hn,hl⟩
    | sort => exact .sort
    | app _ _ l r => exact .app l r
    | lam _ _ l r => exact .lam l r
    | pi _ _ l r => exact .pi l r

/-- With both checks enabled this is exactly the relation of Theorem 4. -/
theorem changed_iff (m t : Term Nat) : Changed permitted m t ↔ InputStep m t := by
  constructor
  · rintro ⟨u,h,s⟩; exact ⟨u, replace_iff.mp h, s⟩
  · rintro ⟨u,h,s⟩; exact ⟨u, replace_iff.mpr h, s⟩

def Diverges (R : Term Nat → Term Nat → Prop) (m : Term Nat) :=
  ∃ r : Nat → Term Nat, r 0 = m ∧ ∀ i, R (r i) (r (i+1))

/-- Without normality the legal variable x can be refilled by I x forever. -/
theorem reducible_input :
    Derives toy [U] (.v 0) U ∧ NormalTerm (.v 0) ∧
    Changed NonLambda (.v 0) (.v 0) ∧ Diverges (Changed NonLambda) (.v 0) := by
  have r : Replace NonLambda 0 (.v 0) D :=
    .put (a := D) (Nat.le_refl 0) (by intro _ _ h; cases h)
  have s : Changed NonLambda (.v 0) (.v 0) :=
    ⟨D, r, @Step.contract Nat U (.v 0) (.v 0)⟩
  have nf : NormalTerm (.v 0) := by intro _ h; cases h
  exact ⟨.start ax_one, nf, s, ⟨fun _ => .v 0, rfl, fun _ => s⟩⟩

/-- If the root restriction is removed, a legal normal application reaches
the self-loop in one changed step. The constant tail uses identity fillings. -/
theorem lambda_input :
    Derives toy [.all U U,U] fx U ∧ NormalTerm fx ∧
    Changed NormalTerm fx (.ap delta delta) ∧
    Changed NormalTerm (.ap delta delta) (.ap delta delta) ∧
    Diverges (Changed NormalTerm) fx := by
  have r (i : Nat) : Replace NormalTerm 0 (.v i) delta :=
    .put (a := delta) (Nat.zero_le i) forbidden_payload.1
  have s : Changed NormalTerm fx (.ap delta delta) :=
    ⟨_, .app (r 0) (r 1), forbidden_payload.2⟩
  have fixed : Replace NormalTerm 0 delta delta :=
    .lam .sort (.app .var .var)
  have loop : Changed NormalTerm (.ap delta delta) (.ap delta delta) :=
    ⟨_,.app fixed fixed, forbidden_payload.2⟩
  refine ⟨normal_start.1, normal_start.2, s, loop,
    (fun i => match i with | 0 => fx | _+1 => .ap delta delta), rfl, ?_⟩
  intro i
  cases i with
  | zero => exact s
  | succ => exact loop

/-- The two orders of quantification differ already on raw expressions.
There is no assertion of typing for this erasing application. -/
theorem raw_weak_not_strong :
    ∃ m : Term Nat, WN m ∧ ¬SN m := by
  let erase : Term Nat := .abs U U
  let m := ap erase (ap delta delta)
  have root : Step m U := @Step.contract Nat U U (ap delta delta)
  have loop : Step m m := .arg forbidden_payload.2
  refine ⟨m, ⟨U, .cons root .nil, ?_⟩, fun h => h ⟨fun _ => m,rfl,fun _ => loop⟩⟩
  rintro ⟨_,h⟩
  cases h

end TLCA9.Examples
