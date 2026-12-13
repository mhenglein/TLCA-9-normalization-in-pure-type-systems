import TLCA9.Worked
import TLCA9.Restrictions

/- The notation used in the paper. A context or binder name is a natural
number. Extra free names have their own tag so even an untyped conversion
can mention them without capture. Both core calculi still use indices. -/
namespace TLCA9
universe u
variable {S : Type u}

inductive Named (S : Type u) where
  | var : Nat → Named S
  | extra : Nat → Named S
  | sort : S → Named S
  | app : Named S → Named S → Named S
  | lam : Nat → Named S → Named S → Named S
  | pi : Nat → Named S → Named S → Named S

namespace Named

-- Look up the nearest occurrence. A name outside the stack must be tagged.
def lookup (i : Nat) : List Nat → Option Nat
  | [] => none
  | j :: Γ => if i = j then some 0 else (lookup i Γ).map Nat.succ

def read (Γ : List Nat) : Named S → Option (Term S)
  | .var i => (lookup i Γ).map Term.v
  | .extra i => some (.v (Γ.length + i))
  | .sort s => some (.s s)
  | .app f a => return .ap (← read Γ f) (← read Γ a)
  | .lam i A b => return .abs (← read Γ A) (← read (i :: Γ) b)
  | .pi i A b => return .all (← read Γ A) (← read (i :: Γ) b)

-- Use levels k-1,...,0 as canonical names in a stack of length k.
def stack : Nat → List Nat
  | 0 => []
  | k+1 => k :: stack k

def render (k : Nat) : Term S → Named S
  | .v i => if i < k then .var (k-1-i) else .extra (i-k)
  | .s s => .sort s
  | .ap f a => .app (render k f) (render k a)
  | .abs A b => .lam k (render k A) (render (k+1) b)
  | .all A b => .pi k (render k A) (render (k+1) b)

private theorem stack_length (k : Nat) : (stack k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

private theorem stack_lookup {k i : Nat} (h : i < k) :
    lookup (k-1-i) (stack k) = some i := by
  induction k generalizing i with
  | zero => cases h
  | succ k ih =>
    cases i with
    | zero => simp [stack, lookup]
    | succ i =>
      rw [stack, lookup, ite_eq_right (by omega), show k+1-1-(i+1) = k-1-i by omega]
      rw [ih (by omega)]
      rfl

/-- Every indexed raw term, including an arbitrary conversion intermediate,
has a named spelling. Only binder bodies see the extra name. -/
theorem read_render (k : Nat) (m : Term S) : read (stack k) (render k m) = some m := by
  induction m generalizing k with
  | v i =>
    by_cases h : i < k
    · rw [render, ite_eq_left h, read, stack_lookup h]
      rfl
    · rw [render, ite_eq_right h, read, stack_length, Nat.add_sub_of_le (Nat.le_of_not_lt h)]
  | s => rfl
  | ap _ _ l r => simp [render, read, l k, r k]
  | abs _ _ l r | all _ _ l r =>
    have hr := r (k+1)
    rw [stack] at hr
    simp [render, read, l k, hr]

/-- A successful spelling and the canonical spelling have the same
indexed reading, our convention for equality up to renaming. -/
theorem canonical {Γ : List Nat} {a : Named S} {m : Term S} (h : read Γ a = some m) :
    read Γ a = read (stack Γ.length) (render Γ.length m) :=
  h.trans (read_render Γ.length m).symm

end Named

/-- Exactly when a valid prefix admits some judgement, including the
empty context and specifications with no axioms. -/
theorem admits_iff {P : Spec S} {Γ : List (Term S)} (v : Valid P Γ) :
    (∃ m T, Derives P Γ m T) ↔ Γ ≠ [] ∨ ∃ i j, P.ax i j := by
  constructor
  · rintro ⟨m,T,d⟩
    right
    clear v
    induction d with
    | axiomRule h => exact ⟨_,_,h⟩
    | start _ ih => exact ih
    | weak _ _ ih _ | form _ _ _ ih _ | intro _ _ ih _
    | elim _ _ ih _ | conv _ _ _ ih _ => exact ih
  · intro h
    cases v with
    | empty =>
      obtain ⟨i,j,a⟩ := h.resolve_left (fun no => no rfl)
      exact ⟨_,_,.axiomRule a⟩
    | extend _ t => exact ⟨_,_,.start t⟩

namespace Examples

/-- Read the paper's two named examples in their actual contexts.
The names 0,1,2,3 stand for x,g,u,z respectively. -/
theorem named_examples :
    let ident : Named Nat := .lam 3 (.sort 0) (.var 3)
    let d := Named.app ident (.var 0)
    let b := Named.app (.app (.app (.var 1) (.var 2)) (.var 2)) (.var 2)
    Named.read [0] (.lam 2 d (.var 2)) = some (.abs D (.v 0)) ∧
    Named.read [1,0] (.app (.lam 2 (.sort 0) b) d) = some MissingLength.N :=
  ⟨rfl,rfl⟩

/-- The output sorts V,W are unsorted. Both product input pairs really
allow both outputs, including the pair used for the outer annotation. -/
theorem toy_rules :
    (∀ j, ¬toy.ax 1 j ∧ ¬toy.ax 2 j) ∧
    toy.prod 0 0 1 ∧ toy.prod 0 0 2 ∧ toy.prod 1 1 1 ∧ toy.prod 1 1 2 := by
  refine ⟨fun _ => ⟨fun h => Nat.noConfusion h.1, fun h => Nat.noConfusion h.1⟩, ?_⟩
  exact ⟨⟨rfl,.inl rfl,.inl rfl⟩,⟨rfl,.inl rfl,.inr rfl⟩,
    ⟨rfl,.inr rfl,.inl rfl⟩,⟨rfl,.inr rfl,.inr rfl⟩⟩

/-- Check all successors, not just a witness to weak normalization. -/
theorem annotation_exact :
    (∀ t, Step D t ↔ t = .v 0) ∧
    (∀ t, Step (.abs D (.v 0)) t ↔ t = .abs (.v 0) (.v 0)) ∧
    NormalTerm (.abs (.v 0) (.v 0)) := by
  have only : ∀ t, Step D t ↔ t = .v 0 := by
    intro t
    constructor
    · intro s
      cases s with
      | contract => rfl
      | fn p => cases p with
        | ann q | body q => cases q
      | arg p => cases p
    · rintro rfl
      exact @Step.contract Nat U (.v 0) (.v 0)
  refine ⟨only,?_,?_⟩
  · intro t
    constructor
    · intro s
      cases s with
      | ann h => cases (only _).mp h; rfl
      | body h => cases h
    · rintro rfl
      exact open_annotation.2
  · intro _ s
    cases s with
    | ann h | body h => cases h

/-- Section 4's example of the distinction between bound and free leaves. -/
theorem shape_example (s : S) (i : Nat) :
    shape 1 (Term.v 0 : Term S) = .v 0 ∧
    shape 1 (Term.v (i+1) : Term S) = .v 1 ∧
    shape 1 (.s s) = .v 1 :=
  ⟨rfl, congrArg Term.v (Nat.min_eq_right (Nat.succ_le_succ (Nat.zero_le i))), rfl⟩

end Examples
end TLCA9
