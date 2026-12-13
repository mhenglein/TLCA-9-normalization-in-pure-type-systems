import TLCA9.Shape

/- This file does not import Mathlib, a typing theorem or the OAI development. -/
namespace TLCA9
universe u
variable {S : Type u}
open Term

/-- An arbitrary prefix of exactly n steps, not necessarily maximal. -/
inductive Run : Term S → Nat → Prop
  | zero (m) : Run m 0
  | next {m x n} : Step m x → Run x n → Run m (n+1)

/-- Every finite length is preserved in both directions, even on untyped syntax. -/
theorem shape_runs (m : Term S) (k n : Nat) : Run (shape k m) n ↔ Run m n := by
  constructor
  · induction n generalizing m with
    | zero => intro; exact .zero _
    | succ n ih =>
      intro h
      cases h with
      | next s r =>
        obtain ⟨x,s',rfl⟩ := lift_step s
        exact .next s' (ih x r)
  · intro h
    induction h with
    | zero => exact .zero _
    | next s _ ih => exact .next (s.project k) ih

def Bounded (m : Term S) : Prop := ∃ c, ∀ n, Run m n → n ≤ c

private theorem common {α : Type u} (xs : List α) (p : α → Nat → Prop)
    (h : ∀ x ∈ xs, ∃ c, ∀ n, p x n → n ≤ c) :
    ∃ c, ∀ x ∈ xs, ∀ n, p x n → n ≤ c := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons a xs ih =>
    obtain ⟨c,hc⟩ := h a (by simp)
    obtain ⟨d,hd⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨max c d, ?_⟩
    intro x hx n r
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_trans (hc n r) (Nat.le_max_left _ _)
    · exact Nat.le_trans (hd x hx n r) (Nat.le_max_right _ _)

/-- A finite cover of the immediate reducts. -/
private def roots : Term S → Term S → List (Term S)
  | .abs _ b, x => [plug 0 x b]
  | _, _ => []

private def succs : Term S → List (Term S)
  | .v _ | .s _ => []
  | .ap f x => roots f x ++ ((succs f).map (fun g => ap g x) ++ (succs x).map (ap f))
  | .abs A b => (succs A).map (fun D => abs D b) ++ (succs b).map (abs A)
  | .all A B => (succs A).map (fun D => all D B) ++ (succs B).map (all A)

private theorem covered {m t : Term S} (h : Step m t) : t ∈ succs m := by
  induction h with
  | contract => simp [succs, roots]
  | fn _ ih => exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem ih))
  | arg _ ih => exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem ih))
  | ann _ ih | dom _ ih => exact List.mem_append_left _ (List.mem_map_of_mem ih)
  | body _ ih | cod _ ih => exact List.mem_append_right _ (List.mem_map_of_mem ih)

private theorem unbounded_step {m : Term S} (bad : ¬Bounded m) :
    ∃ t, Step m t ∧ ¬Bounded t := by
  apply Classical.byContradiction
  intro no
  have b : ∀ x ∈ succs m, ∃ c, ∀ n, (Step m x ∧ Run x n) → n ≤ c := by
    intro x _
    by_cases h : Step m x
    · have good : Bounded x := Classical.byContradiction fun hn => no ⟨x,h,hn⟩
      obtain ⟨c,hc⟩ := good
      exact ⟨c, fun n r => hc n r.2⟩
    · exact ⟨0,fun _ r => False.elim (h r.1)⟩
  obtain ⟨c,hc⟩ := common (succs m) (fun x n => Step m x ∧ Run x n) b
  apply bad
  refine ⟨c+1, ?_⟩
  intro n h
  cases h with
  | zero => exact Nat.zero_le _
  | next s r => exact Nat.succ_le_succ (hc _ (covered s) _ ⟨s,r⟩)

theorem bounded_iff_sn (m : Term S) : Bounded m ↔ SN m := by
  constructor
  · rintro ⟨c,hc⟩ ⟨r,rfl,hs⟩
    have hh (n i : Nat) : Run (r i) n := by
      induction n generalizing i with
      | zero => exact .zero _
      | succ n ih => exact .next (hs i) (ih _)
    exact Nat.not_succ_le_self c (hc _ (hh (c+1) 0))
  · intro h
    apply Classical.byContradiction
    intro bad
    let X := {m : Term S // ¬Bounded m}
    let nextBad : X → X := fun x => ⟨(unbounded_step x.2).choose,
      (unbounded_step x.2).choose_spec.2⟩
    let seq : Nat → X := Nat.rec ⟨m,bad⟩ fun _ x => nextBad x
    exact h ⟨fun i => (seq i).1, rfl, fun i => (unbounded_step (seq i).2).choose_spec.1⟩

private def pairs (f : Term Unit → Term Unit → Term Unit)
    (xs ys : List (Term Unit)) := xs.flatMap fun x => ys.map (f x)

private theorem mem_pairs {x y : Term Unit} {xs ys : List (Term Unit)}
    {f : Term Unit → Term Unit → Term Unit} (hx : x ∈ xs) (hy : y ∈ ys) :
    f x y ∈ pairs f xs ys :=
  List.mem_flatMap.mpr ⟨x, hx, List.mem_map_of_mem hy⟩

/-- Finite cover of the collapsed terms of depth ≤ d under k binders. -/
private def trees (k : Nat) : Nat → List (Term Unit)
  | 0 => (List.range (k+1)).map v
  | d+1 =>
    let a := trees k d
    let b := trees (k+1) d
    (List.range (k+1)).map v ++ (pairs ap a a ++ (pairs abs a b ++ pairs all a b))

private theorem mem_trees (m : Term S) (k d : Nat) (h : depth m ≤ d) :
    shape k m ∈ trees k d := by
  induction m generalizing k d with
  | v i =>
    have hv : min i k ∈ List.range (k+1) := List.mem_range.mpr (by omega)
    cases d with
    | zero => exact List.mem_map_of_mem hv
    | succ => exact List.mem_append_left _ (List.mem_map_of_mem hv)
  | s s =>
    have hv : k ∈ List.range (k+1) := List.mem_range.mpr (by omega)
    cases d with
    | zero => exact List.mem_map_of_mem hv
    | succ => exact List.mem_append_left _ (List.mem_map_of_mem hv)
  | ap x y i j | abs x y i j | all x y i j =>
    simp only [depth] at h
    cases d with
    | zero => omega
    | succ d =>
      have a := i k d (by omega)
      have b := j k d (by omega)
      have c := j (k+1) d (by omega)
      simp only [shape, trees, List.mem_append]
      first
      | exact .inr (.inl (mem_pairs a b))
      | exact .inr (.inr (.inl (mem_pairs a c)))
      | exact .inr (.inr (.inr (mem_pairs a c)))

private theorem finite_cap (d : Nat) :
    ∃ c, ∀ t ∈ trees 0 d, ∀ n, (Bounded t ∧ Run t n) → n ≤ c := by
  apply common
  intro x _
  by_cases h : Bounded x
  · obtain ⟨c,hc⟩ := h
    exact ⟨c, fun n r => hc n r.2⟩
  · exact ⟨0, fun _ r => False.elim (h r.1)⟩

/-- A single classical bound, independent of the source universe and specification.
No algorithm for recognizing the bounded shapes is asserted. -/
noncomputable def cap (d : Nat) : Nat := (finite_cap d).choose

theorem depth_bound {m : Term S} (hs : SN m) {d n : Nat} (hd : depth m ≤ d)
    (r : Run m n) : n ≤ cap d := by
  obtain ⟨c,hc⟩ := (bounded_iff_sn m).mpr hs
  have b : Bounded (shape 0 m) := ⟨c, fun k t => hc k ((shape_runs m 0 k).mp t)⟩
  exact (finite_cap d).choose_spec _ (mem_trees m 0 d hd) n ⟨b,(shape_runs m 0 n).mpr r⟩

end TLCA9
