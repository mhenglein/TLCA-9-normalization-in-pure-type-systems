import TLCA9.Dynamics

/- The two paths in Section 5 and the proof that there is no third length.
   This file needs only Init. It assumes no normalization property of toy. -/
namespace TLCA9.Examples.MissingLength
open Term

-- Contexts store the newest declaration first. Outside the lambda, g = 0
-- and x = 1. Inside its body, u = 0 and g = 1.
def G : Term Nat := .all U (.all U (.all U U))
def Γ := [G, U]
def g : Term Nat := .v 0
def x : Term Nat := .v 1
def argD := D.shift 0

def triple (f a b c : Term Nat) := ap (ap (ap f a) b) c
def body := triple (.v 1) (.v 0) (.v 0) (.v 0)
def L := abs U body
def N := ap L argD
def result := triple g x x x

private theorem typed_triple {Δ : List (Term Nat)} {f a : Term Nat}
    (hf : Derives toy Δ f G) (ha : Derives toy Δ a U) :
    Derives toy Δ (triple f a a a) U := by
  have h₁ : Derives toy Δ (ap f a) (.all U (.all U U)) := Derives.elim hf ha
  have h₂ : Derives toy Δ (ap (ap f a) a) (.all U U) := Derives.elim h₁ ha
  exact Derives.elim h₂ ha

/-- All three products use (V,V,V). The domain and the expected type
of the argument stay U after weakening by the declaration of g. -/
theorem typing :
    Valid toy Γ ∧ Derives toy [U] G (.s 1) ∧
    Derives toy (U :: Γ) body U ∧ Derives toy Γ L (.all U U) ∧
    Derives toy Γ argD U ∧ Derives toy Γ N U ∧ Derives toy Γ result U := by
  have r : toy.prod 1 1 1 := ⟨rfl,.inr rfl,.inl rfl⟩
  have p₂ : Derives toy [] (.all U (.all U U)) (.s 1) :=
    .form r ax_one (.weak two_products.1 ax_one)
  have p₃ : Derives toy [] G (.s 1) := .form r ax_one (.weak p₂ ax_one)
  have p : Derives toy [U] G (.s 1) := .weak p₃ ax_one
  have hg : Derives toy Γ g G := .start p
  have hx : Derives toy Γ x U := .weak (.start ax_one) p
  have hu : Derives toy Γ U (.s 1) := .weak (.weak ax_one ax_one) p
  have hb : Derives toy (U :: Γ) body U := typed_triple (.weak hg hu) (.start hu)
  have hl : Derives toy Γ L (.all U U) :=
    .intro (.weak (.weak two_products.1 ax_one) p) hb
  have hd : Derives toy Γ argD U := .weak open_redex p
  exact ⟨.extend (.extend .empty ax_one) p, p, hb, hl, hd,
    Derives.elim hl hd, typed_triple hg hx⟩

private theorem plain (i j : Nat) (t : Term Nat) :
    ¬Step (triple (.v i) (.v j) (.v j) (.v j)) t := by
  intro s
  cases s with
  | arg p => cases p
  | fn p =>
    cases p with
    | arg p => cases p
    | fn p => cases p with
      | fn p | arg p => cases p

private theorem lam_normal (t : Term Nat) : ¬Step L t := by
  intro s
  cases s with
  | ann p => cases p
  | body p => exact plain 1 0 _ p

private theorem shrink : Step argD x := @Step.contract Nat U (.v 0) x

private theorem only_shrink {t : Term Nat} (s : Step argD t) : t = x := by
  cases s with
  | contract => rfl
  | fn p => cases p with
    | ann q | body q => cases q
  | arg p => cases p

private theorem outer (a : Term Nat) : Step (ap L a) (triple g a a a) :=
  @Step.contract Nat U body a

/-- In particular no reduction is hiding in a type annotation. -/
theorem first_steps (t : Term Nat) :
    Step N t ↔ t = ap L x ∨ t = triple g argD argD argD := by
  constructor
  · intro s
    cases s with
    | contract => exact .inr rfl
    | fn p => exact (lam_normal _ p).elim
    | arg p => cases only_shrink p; exact .inl rfl
  · rintro (rfl | rfl)
    · exact .arg shrink
    · exact outer _

/-- Both displayed paths end at the very same normal term. -/
theorem paths :
    Step N (ap L x) ∧ Step (ap L x) result ∧
    Step N (triple g argD argD argD) ∧
    Step (triple g argD argD argD) (triple g x argD argD) ∧
    Step (triple g x argD argD) (triple g x x argD) ∧
    Step (triple g x x argD) result ∧ (∀ t, ¬Step result t) :=
  ⟨.arg shrink, outer x, outer argD, .fn (.fn (.arg shrink)),
    .fn (.arg shrink), .arg shrink, plain 0 1⟩

-- Count copies of D anywhere in a variable-headed application.
-- Each argument is either x or D. The count is independent of their order.
private inductive Copies : Term Nat → Nat → Prop
  | head : Copies g 0
  | done {m k} : Copies m k → Copies (ap m x) k
  | pending {m k} : Copies m k → Copies (ap m argD) (k+1)

variable {m t : Term Nat} {n k : Nat}

private theorem Copies.decrease (h : Copies m k) (s : Step m t) :
    ∃ i, k = i+1 ∧ Copies t i := by
  induction h generalizing t with
  | head => cases s
  | done h ih =>
    cases s with
    | contract => cases h
    | fn p =>
      obtain ⟨i,rfl,h'⟩ := ih p
      exact ⟨i,rfl,.done h'⟩
    | arg p => cases p
  | pending h ih =>
    cases s with
    | contract => cases h
    | fn p =>
      obtain ⟨i,rfl,h'⟩ := ih p
      exact ⟨i+1,rfl,.pending h'⟩
    | arg p =>
      cases only_shrink p
      exact ⟨_,rfl,.done h⟩

private theorem Copies.empty (h : Copies m k) (nf : ∀ u, ¬Step m u) : k = 0 := by
  induction h with
  | head => rfl
  | done _ ih => exact ih (fun _ s => nf _ (.fn s))
  | pending => exact (nf _ (.arg shrink)).elim

private theorem Copies.length (h : Copies m k) (r : Finishes Step m n) : n = k := by
  induction r generalizing k with
  | stop nf => exact (h.empty nf).symm
  | more s _ ih =>
    obtain ⟨i,rfl,h'⟩ := h.decrease s
    exact congrArg Nat.succ (ih h')

private theorem short (r : Finishes Step (ap L x) n) : n = 1 := by
  cases r with
  | stop nf => exact (nf _ (outer x)).elim
  | more s tail =>
    cases s with
    | contract =>
      exact congrArg Nat.succ (Copies.length (.done (.done (.done .head))) tail)
    | fn p => exact (lam_normal _ p).elim
    | arg p => cases p

/-- The two ordinary lengths are exhaustive, including all six orders of
reducing the independent copies after the outer contraction. -/
theorem exact_lengths (i : Nat) : Finishes Step N i ↔ i = 2 ∨ i = 4 := by
  obtain ⟨a,b,c,d,e,f,nf⟩ := paths
  constructor
  · intro r
    cases r with
    | stop h => exact (h _ a).elim
    | more s tail =>
      rcases (first_steps _).mp s with rfl | rfl
      · exact .inl (congrArg Nat.succ (short tail))
      · exact .inr (congrArg Nat.succ
          (Copies.length (.pending (.pending (.pending .head))) tail))
  · rintro (rfl | rfl)
    · exact .more a (.more b (.stop nf))
    · exact .more c (.more d (.more e (.more f (.stop nf))))

theorem exact_input_lengths (i : Nat) :
    Finishes InputStep N i ↔ i = 2 ∨ i = 4 :=
  input_finishes_iff.trans (exact_lengths i)

private theorem Copies.bound (h : Copies m k) (r : Run m n) : n ≤ k := by
  induction r generalizing k with
  | zero => exact Nat.zero_le _
  | next s _ ih =>
    obtain ⟨i,rfl,h'⟩ := h.decrease s
    exact Nat.succ_le_succ (ih h')

private theorem short_bound (r : Run (ap L x) n) : n ≤ 1 := by
  cases r with
  | zero => exact Nat.zero_le _
  | next s tail =>
    cases s with
    | contract => exact Nat.succ_le_succ (Copies.bound (.done (.done (.done .head))) tail)
    | fn p => exact (lam_normal _ p).elim
    | arg p => cases p

/-- The length classifications do not leave room for an infinite path. -/
theorem prefix_bound (i : Nat) : (Run N i → i ≤ 4) ∧ (InputRun N i → i ≤ 4) := by
  suffices h : Run N i → i ≤ 4 from ⟨h,fun r => h (input_run_iff.mp r)⟩
  intro r
  cases r with
  | zero => exact Nat.zero_le _
  | next s tail =>
    rcases (first_steps _).mp s with rfl | rfl
    · exact Nat.succ_le_succ (Nat.le_trans (short_bound tail) (by decide : 1 ≤ 3))
    · exact Nat.succ_le_succ (Copies.bound (.pending (.pending (.pending .head))) tail)

/-- Three steps are possible, but three steps can never finish. -/
theorem missing_three :
    Run N 3 ∧ InputRun N 3 ∧ ¬Finishes Step N 3 ∧ ¬Finishes InputStep N 3 := by
  obtain ⟨_,_,c,d,e,_,_⟩ := paths
  have r : Run N 3 := .next c (.next d (.next e (.zero _)))
  have gap : ¬ (3 = 2 ∨ 3 = 4) := by decide
  exact ⟨r, input_run_iff.mpr r, fun h => gap ((exact_lengths 3).mp h),
    fun h => gap ((exact_input_lengths 3).mp h)⟩

end TLCA9.Examples.MissingLength
