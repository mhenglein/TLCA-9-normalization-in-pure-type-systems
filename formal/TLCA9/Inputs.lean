import TLCA9.Statement

/- A strict extension on the same raw terms. Only Init is required here. -/
namespace TLCA9
universe u
variable {S : Type u}
open Term

/-- Lift free indices by d, at cutoff l. -/
def raiseBy (d l : Nat) : Term S → Term S
  | .v i => .v (if i < l then i else i+d)
  | .s t => .s t
  | .ap f x => .ap (raiseBy d l f) (raiseBy d l x)
  | .abs A b => .abs (raiseBy d l A) (raiseBy d (l+1) b)
  | .all A B => .all (raiseBy d l A) (raiseBy d (l+1) B)

-- An index lifted past k binders lies at or above each cutoff up to k+l.
private theorem below_lift {i j k l : Nat} (h : j ≤ k+l) (e : ¬i < l) : j ≤ i+k :=
  Nat.le_trans h ((Nat.add_comm k i) ▸ Nat.add_le_add_left (Nat.le_of_not_lt e) k)

private theorem shift_raised (x : Term S) {j k l : Nat} (h : l ≤ j) (h' : j ≤ k+l) :
    shift j (raiseBy k l x) = raiseBy (k+1) l x := by
  induction x generalizing j l with
  | v i =>
    simp only [raiseBy, shift]
    by_cases e : i < l
    · rw [ite_eq_left e, ite_eq_left (Nat.lt_of_lt_of_le e h), ite_eq_left e]
    · rw [ite_eq_right e, ite_eq_right (Nat.not_lt.mpr (below_lift h' e)), ite_eq_right e]
      rfl
  | s => rfl
  | ap _ _ a b => rw [raiseBy, shift, raiseBy, a h h', b h h']
  | abs _ _ a b | all _ _ a b =>
    rw [raiseBy, shift, raiseBy, a h h', b (Nat.succ_le_succ h) (Nat.succ_le_succ h')]

private theorem plug_raised (x z : Term S) {j k l : Nat} (h : l ≤ j) (h' : j ≤ k+l) :
    plug j z (raiseBy (k+1) l x) = raiseBy k l x := by
  induction x generalizing z j l with
  | v i =>
    simp only [raiseBy, plug]
    by_cases e : i < l
    · rw [ite_eq_left e, ite_eq_left (Nat.lt_of_lt_of_le e h), ite_eq_left e]
    · have gt : j < i+(k+1) := Nat.lt_succ_of_le (below_lift h' e)
      rw [ite_eq_right e, ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt gt)),
        ite_eq_right (Nat.ne_of_gt gt), ite_eq_right e]
      rfl
  | s => rfl
  | ap _ _ a b => rw [raiseBy, plug, raiseBy, a z h h', b z h h']
  | abs _ _ a b | all _ _ a b =>
    rw [raiseBy, plug, raiseBy, a z h h', b _ (Nat.succ_le_succ h) (Nat.succ_le_succ h')]

def NonLambda (m : Term S) := ∀ A b, m ≠ .abs A b

private theorem raised_nonlambda {x : Term S} (h : NonLambda x) (d l : Nat) :
    NonLambda (raiseBy d l x) := by
  intro A b e
  cases x with
  | abs U t => exact h U t rfl
  | v | s | ap | all => cases e

private theorem raised_normal {x : Term S} (nf : ∀ t, ¬ Step x t) (d l : Nat) :
    ∀ t, ¬ Step (raiseBy d l x) t := by
  induction x generalizing l with
  | v | s => intro _ h; cases h
  | ap f x i j =>
    have other : NonLambda f := by
      rintro A b rfl
      exact nf _ .contract
    have aux {g a : Term S} (ng : NonLambda g) (fg : ∀ t, ¬Step g t)
        (fa : ∀ t, ¬Step a t) : ∀ t, ¬Step (.ap g a) t := by
      intro _ h
      cases h with
      | contract => exact ng _ _ rfl
      | fn e => exact fg _ e
      | arg e => exact fa _ e
    exact aux (raised_nonlambda other d l) (i (fun _ s => nf _ (.fn s)) l)
      (j (fun _ s => nf _ (.arg s)) l)
  | abs A b i j =>
    intro _ h
    cases h with
    | ann e => exact i (fun _ s => nf _ (.ann s)) _ _ e
    | body e => exact j (fun _ s => nf _ (.body s)) _ _ e
  | all A B i j =>
    intro _ h
    cases h with
    | dom e => exact i (fun _ s => nf _ (.dom s)) _ _ e
    | cod e => exact j (fun _ s => nf _ (.cod s)) _ _ e

/-- At depth k, each free occurrence can be filled independently. Raising
prevents capture. There is no requirement that the replacement be typed. -/
inductive Fill : Nat → Term S → Term S → Prop
  | var {k i} : Fill k (.v i) (.v i)
  | input {k i x} : k ≤ i → (∀ t, ¬Step x t) → NonLambda x →
      Fill k (.v i) (raiseBy k 0 x)
  | sort {k s} : Fill k (.s s) (.s s)
  | app {k f f' a a'} : Fill k f f' → Fill k a a' → Fill k (.ap f a) (.ap f' a')
  | lam {k A D b c} : Fill k A D → Fill (k+1) b c → Fill k (.abs A b) (.abs D c)
  | pi {k A D B C} : Fill k A D → Fill (k+1) B C → Fill k (.all A B) (.all D C)

namespace Fill
variable {k j : Nat} {x y t a b : Term S}

theorem refl (k : Nat) (m : Term S) : Fill k m m := by
  induction m generalizing k with
  | v => exact .var
  | s => exact .sort
  | ap _ _ i j => exact .app (i _) (j _)
  | abs _ _ i j => exact .lam (i _) (j _)
  | all _ _ i j => exact .pi (i _) (j _)

theorem shifted (e : Fill k x y) (h : j ≤ k) : Fill (k+1) (shift j x) (shift j y) := by
  induction e generalizing j with
  | var => exact .var
  | @input k i x hi nf nl =>
    rw [shift_raised x (Nat.zero_le _) h]
    rw [shift, ite_eq_right (Nat.not_lt.mpr (Nat.le_trans h hi))]
    exact .input (Nat.succ_le_succ hi) nf nl
  | sort => exact .sort
  | app _ _ q r => exact .app (q h) (r h)
  | lam _ _ q r => exact .lam (q h) (r (Nat.succ_le_succ h))
  | pi _ _ q r => exact .pi (q h) (r (Nat.succ_le_succ h))

private theorem plugged_aux {p : Nat} (e : Fill p x y) (g : Fill k a b) (h : j ≤ k)
    (hp : p = k+1) : Fill k (plug j a x) (plug j b y) := by
  induction e generalizing j k a b with
  | @var p i =>
    simp only [plug]
    split
    · exact .var
    · split
      · exact g
      · exact .var
  | @input p i x hi nf nl =>
    subst p
    rw [plug_raised x b (Nat.zero_le _) h]
    have gt : j < i := Nat.lt_of_le_of_lt h hi
    rw [plug, ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt gt)), ite_eq_right (Nat.ne_of_gt gt)]
    exact .input (Nat.le_sub_one_of_lt hi) nf nl
  | sort => exact .sort
  | app _ _ q r => exact .app (q g h hp) (r g h hp)
  | lam _ _ q r =>
    exact .lam (q g h hp) (r (g.shifted (Nat.zero_le _)) (Nat.succ_le_succ h) (congrArg Nat.succ hp))
  | pi _ _ q r =>
    exact .pi (q g h hp) (r (g.shifted (Nat.zero_le _)) (Nat.succ_le_succ h) (congrArg Nat.succ hp))

theorem plugged (e : Fill (k+1) x y) (g : Fill k a b) :
    Fill k (plug 0 a x) (plug 0 b y) := plugged_aux e g (Nat.zero_le _) rfl

private theorem lam_inv {A c : Term S} (e : Fill k x y) (eq : y = .abs A c) :
    ∃ D b, x = .abs D b ∧ Fill (k+1) b c := by
  cases e with
  | input _ _ nl => exact False.elim (raised_nonlambda nl _ _ _ _ eq)
  | lam _ f => cases eq; exact ⟨_,_,rfl,f⟩
  | var | sort | app | pi => cases eq

theorem pull (e : Fill k x y) (s : Step y t) : ∃ z, Step x z ∧ Fill k z t := by
  induction e generalizing t with
  | var | sort => cases s
  | input _ nf _ => exact False.elim (raised_normal nf _ _ _ s)
  | app f a i j =>
    cases s with
    | contract =>
      obtain ⟨D,b,rfl,h⟩ := lam_inv f rfl
      exact ⟨_,.contract,h.plugged a⟩
    | fn r =>
      obtain ⟨_,h,g⟩ := i r
      exact ⟨_,.fn h,.app g a⟩
    | arg r =>
      obtain ⟨_,h,g⟩ := j r
      exact ⟨_,.arg h,.app f g⟩
  | lam d b i j =>
    cases s with
    | ann r =>
      obtain ⟨_,h,g⟩ := i r
      exact ⟨_,.ann h,.lam g b⟩
    | body r =>
      obtain ⟨_,h,g⟩ := j r
      exact ⟨_,.body h,.lam d g⟩
  | pi d b i j =>
    cases s with
    | dom r =>
      obtain ⟨_,h,g⟩ := i r
      exact ⟨_,.dom h,.pi g b⟩
    | cod r =>
      obtain ⟨_,h,g⟩ := j r
      exact ⟨_,.cod h,.pi d g⟩

theorem push (e : Fill k x y) (s : Step x t) : ∃ z, Step y z ∧ Fill k t z := by
  induction e generalizing t with
  | var | sort | input => cases s
  | app f a i j =>
    cases s with
    | contract =>
      cases f with
      | lam _ b => exact ⟨_,.contract,b.plugged a⟩
    | fn r =>
      obtain ⟨_,h,g⟩ := i r
      exact ⟨_,.fn h,.app g a⟩
    | arg r =>
      obtain ⟨_,h,g⟩ := j r
      exact ⟨_,.arg h,.app f g⟩
  | lam d b i j =>
    cases s with
    | ann r =>
      obtain ⟨_,h,g⟩ := i r
      exact ⟨_,.ann h,.lam g b⟩
    | body r =>
      obtain ⟨_,h,g⟩ := j r
      exact ⟨_,.body h,.lam d g⟩
  | pi d b i j =>
    cases s with
    | dom r =>
      obtain ⟨_,h,g⟩ := i r
      exact ⟨_,.dom h,.pi g b⟩
    | cod r =>
      obtain ⟨_,h,g⟩ := j r
      exact ⟨_,.cod h,.pi d g⟩

end Fill

variable {x y : Term S} {k n : Nat}

/-- One simultaneous round of independent free-occurrence replacements,
followed by exactly one ordinary β step. Replacements are never steps alone. -/
def InputStep (x z : Term S) : Prop := ∃ y, Fill 0 x y ∧ Step y z

theorem Step.withInputs (s : Step x y) : InputStep x y := ⟨x, .refl _ _, s⟩

/-- Count steps to an endpoint with no outgoing step for the same relation. -/
inductive Finishes (R : Term S → Term S → Prop) : Term S → Nat → Prop
  | stop {m} : (∀ t, ¬R m t) → Finishes R m 0
  | more {m t i} : R m t → Finishes R t i → Finishes R m (i+1)

theorem Fill.finishes (e : Fill k x y) (r : Finishes Step y n) :
    Finishes Step x n := by
  induction r generalizing x with
  | stop nf => exact .stop fun _ s => (e.push s).elim fun _ h => nf _ h.1
  | more s _ ih =>
    obtain ⟨_,h,g⟩ := e.pull s
    exact .more h (ih g)

/-- Identity fillings give one implication. Pulling back a proposed step gives the other. -/
theorem input_normal_iff : (∀ t, ¬InputStep x t) ↔ (∀ t, ¬Step x t) :=
  ⟨fun nf _ s => nf _ s.withInputs,
   fun nf _ ⟨_,e,r⟩ => (e.pull r).elim fun _ h => nf _ h.1⟩

/-- Pull an ordinary finishing path back through the first filling.
There is no need to compose fillings, or to bound the length of a path. -/
theorem input_finishes_iff : Finishes InputStep x n ↔ Finishes Step x n :=
  ⟨Finishes.rec (fun nf => .stop (input_normal_iff.mp nf))
      (fun ⟨_,e,r⟩ _ ih => e.finishes (.more r ih)),
   Finishes.rec (fun nf => .stop (input_normal_iff.mpr nf))
      (fun r _ ih => .more r.withInputs ih)⟩

end TLCA9
