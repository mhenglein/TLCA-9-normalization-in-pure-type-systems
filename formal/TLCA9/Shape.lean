import TLCA9.Statement

/- Only Init. A shape forgets labels, never annotations or binding structure.
The target universe is always Type 0, even for large source universes. -/
namespace TLCA9
universe u
variable {S : Type u}
open Term

def depth : Term S → Nat
  | .v _ | .s _ => 0
  | .ap x y | .abs x y | .all x y => max (depth x) (depth y) + 1

/-- At depth k, indices below k are bound. All other leaves are inert. -/
def shape (k : Nat) : Term S → Term Unit
  | .v i => .v (min i k)
  | .s _ => .v k
  | .ap f a => .ap (shape k f) (shape k a)
  | .abs A b => .abs (shape k A) (shape (k+1) b)
  | .all A B => .all (shape k A) (shape (k+1) B)

theorem shape_shift (m : Term S) {l k : Nat} (h : l ≤ k) :
    shape (k+1) (shift l m) = shift l (shape k m) := by
  induction m generalizing k l with
  | v i =>
    simp only [shift, shape]
    congr 1
    split <;> split <;> omega
  | s => simp [shift, shape, Nat.not_lt.mpr h]
  | ap _ _ i j => simp only [shape, shift, i h, j h]
  | abs _ _ i j | all _ _ i j =>
    simp only [shape, shift, i h, j (Nat.succ_le_succ h)]

theorem shape_plug (m a : Term S) {l k : Nat} (h : l ≤ k) :
    shape k (plug l a m) = plug l (shape k a) (shape (k+1) m) := by
  induction m generalizing a k l with
  | v i =>
    simp only [plug, shape]
    split <;> rename_i e
    · rw [ite_eq_left (by omega : min i (k+1) < l)]
      simp [shape, Nat.min_eq_left (show i ≤ k by omega),
        Nat.min_eq_left (show i ≤ k+1 by omega)]
    · rw [ite_eq_right (by omega : ¬min i (k+1) < l)]
      split <;> rename_i f
      · rw [ite_eq_left (by omega : min i (k+1) = l)]
      · rw [ite_eq_right (by omega : min i (k+1) ≠ l)]
        simp only [shape]
        congr 1
        omega
  | s =>
    simp [shape, plug, show ¬ k+1 < l by omega, show k+1 ≠ l by omega]
  | ap _ _ i j => simp only [shape, plug, i a h, j a h]
  | abs _ _ i j | all _ _ i j =>
    simp only [shape, plug, i a h, j _ (Nat.succ_le_succ h), shape_shift a (Nat.zero_le k)]

theorem Step.project {x y : Term S} (s : Step x y) (k : Nat) :
    Step (shape k x) (shape k y) := by
  induction s generalizing k with
  | contract => rw [shape_plug _ _ (Nat.zero_le k)]; exact .contract
  | fn _ ih => exact .fn (ih k)
  | arg _ ih => exact .arg (ih k)
  | ann _ ih => exact .ann (ih k)
  | body _ ih => exact .body (ih (k+1))
  | dom _ ih => exact .dom (ih k)
  | cod _ ih => exact .cod (ih (k+1))

theorem lift_step {m : Term S} {k : Nat} {t : Term Unit} (s : Step (shape k m) t) :
    ∃ n, Step m n ∧ shape k n = t := by
  induction m generalizing k t with
  | v | s => cases s
  | ap f x i j =>
    simp only [shape] at s
    generalize hf : shape k f = w at s
    cases s with
    | contract =>
      cases f <;> simp only [shape, Term.abs.injEq, reduceCtorEq] at hf
      obtain ⟨rfl,rfl⟩ := hf
      exact ⟨_,.contract,shape_plug _ _ (Nat.zero_le k)⟩
    | fn h =>
      subst w
      obtain ⟨_,r,rfl⟩ := i h
      exact ⟨_,.fn r,rfl⟩
    | arg h =>
      subst w
      obtain ⟨_,r,rfl⟩ := j h
      exact ⟨_,.arg r,rfl⟩
  | abs A b i j =>
    cases s with
    | ann h =>
      obtain ⟨_,r,rfl⟩ := i h
      exact ⟨_,.ann r,rfl⟩
    | body h =>
      obtain ⟨_,r,rfl⟩ := j h
      exact ⟨_,.body r,rfl⟩
  | all A B i j =>
    cases s with
    | dom h =>
      obtain ⟨_,r,rfl⟩ := i h
      exact ⟨_,.dom r,rfl⟩
    | cod h =>
      obtain ⟨_,r,rfl⟩ := j h
      exact ⟨_,.cod r,rfl⟩

end TLCA9
