import TLCA9.Dynamics

/- Section 5. Generalize the three copies of u to k copies.
No normalization property of the toy system is assumed. -/
namespace TLCA9.Examples.MissingLength
open Term

-- Outside the lambda g = 0 and x = 1. In its body u = 0 and g = 1.
def g : Term Nat := .v 0
def x : Term Nat := .v 1
def argD := D.shift 0

private theorem shrink : Step argD x := @Step.contract Nat U (.v 0) x

private theorem only_shrink {t : Term Nat} (s : Step argD t) : t = x := by
  cases s with
  | contract => rfl
  | fn p => cases p with
    | ann q | body q => cases q
  | arg p => cases p

namespace Family

def arrows : Nat → Term Nat
  | 0 => U
  | k+1 => .all U (arrows k)

/-- Apply f to k copies of a, associating to the left. -/
def spine : Nat → Term Nat → Term Nat → Term Nat
  | 0, f, _ => f
  | k+1, f, a => ap (spine k f a) a

def Γ (k : Nat) := [arrows k, U]
def body (k : Nat) := spine k (.v 1) (.v 0)
def L (k : Nat) := abs U (body k)
def N (k : Nat) := ap (L k) argD
def result (k : Nat) := spine k g x

private theorem shift_arrows (k j : Nat) : shift j (arrows k) = arrows k := by
  induction k generalizing j with
  | zero => rfl
  | succ _ ih => exact congrArg (Term.all U) (ih (j+1))

private theorem plug_arrows (k j : Nat) (a : Term Nat) : plug j a (arrows k) = arrows k := by
  induction k generalizing j a with
  | zero => rfl
  | succ _ ih => exact congrArg (Term.all U) (ih (j+1) (a.shift 0))

private theorem sorted (k : Nat) : Derives toy [] (arrows k) (.s 1) := by
  induction k with
  | zero => exact ax_one
  | succ k ih =>
    have h := Derives.weak ih ax_one
    rw [shift_arrows] at h
    exact .form ⟨rfl,.inr rfl,.inl rfl⟩ ax_one h

-- After k applications there are b arguments left to supply.
private theorem typed_spine {Δ : List (Term Nat)} {f a : Term Nat} (k b : Nat)
    (hf : Derives toy Δ f (arrows (k+b))) (ha : Derives toy Δ a U) :
    Derives toy Δ (spine k f a) (arrows b) := by
  induction k generalizing b with
  | zero => rw [Nat.zero_add] at hf; exact hf
  | succ k ih =>
    rw [Nat.succ_add] at hf
    have h := Derives.elim (B := arrows b) (ih (b+1) hf) ha
    rw [plug_arrows] at h
    exact h

/-- Every product uses (V,V,V). Check the context, redex, and ordinary endpoint. -/
theorem typing (k : Nat) :
    Valid toy (Γ k) ∧ Derives toy [U] (arrows k) (.s 1) ∧
    Derives toy (U :: Γ k) (body k) U ∧ Derives toy (Γ k) (L k) (.all U U) ∧
    Derives toy (Γ k) argD U ∧ Derives toy (Γ k) (N k) U ∧ Derives toy (Γ k) (result k) U := by
  have p := Derives.weak (sorted k) ax_one
  rw [shift_arrows] at p
  have hg := Derives.start p
  rw [shift_arrows] at hg
  have hx : Derives toy (Γ k) x U := .weak (.start ax_one) p
  have hu : Derives toy (Γ k) U (.s 1) := .weak (.weak ax_one ax_one) p
  have hg' := Derives.weak hg hu
  rw [shift_arrows] at hg'
  have hb : Derives toy (U :: Γ k) (body k) U := typed_spine k 0 hg' (.start hu)
  have hl : Derives toy (Γ k) (L k) (.all U U) :=
    .intro (.weak (.weak two_products.1 ax_one) p) hb
  have hd : Derives toy (Γ k) argD U := .weak open_redex p
  exact ⟨.extend (.extend .empty ax_one) p, p, hb, hl, hd,
    Derives.elim hl hd, typed_spine k 0 hg hx⟩

private theorem substitute (k : Nat) (a : Term Nat) :
    plug 0 a (body k) = spine k g a := by
  induction k with
  | zero => rfl
  | succ _ ih => exact congrArg (fun f => ap f a) ih

private theorem outer (k : Nat) (a : Term Nat) : Step (ap (L k) a) (spine k g a) :=
  substitute k a ▸ (@Step.contract Nat U (body k) a)

-- Count the pending copies in any variable-headed application whose
-- arguments are variables or D. This includes the normal lambda body.
private inductive Copies : Term Nat → Nat → Prop
  | head (i) : Copies (.v i) 0
  | done {m k} (j) : Copies m k → Copies (ap m (.v j)) k
  | pending {m k} : Copies m k → Copies (ap m argD) (k+1)

variable {m t : Term Nat} {n k : Nat}

private theorem plain (k i j : Nat) : Copies (spine k (.v i) (.v j)) 0 := by
  induction k with
  | zero => exact .head i
  | succ _ ih => exact .done j ih

private theorem copied (k : Nat) : Copies (spine k g argD) k := by
  induction k with
  | zero => exact .head 0
  | succ _ ih => exact .pending ih

private theorem Copies.decrease (h : Copies m k) (s : Step m t) :
    ∃ i, k = i+1 ∧ Copies t i := by
  induction h generalizing t with
  | head => cases s
  | done j h ih =>
    cases s with
    | contract => cases h
    | fn p =>
      obtain ⟨i,rfl,h'⟩ := ih p
      exact ⟨i,rfl,.done j h'⟩
    | arg p => cases p
  | pending h ih =>
    cases s with
    | contract => cases h
    | fn p =>
      obtain ⟨i,rfl,h'⟩ := ih p
      exact ⟨i+1,rfl,.pending h'⟩
    | arg p =>
      cases only_shrink p
      exact ⟨_,rfl,.done 1 h⟩

private theorem Copies.normal (h : Copies m 0) (t : Term Nat) : ¬Step m t := by
  intro s
  obtain ⟨_,e,_⟩ := h.decrease s
  cases e

private theorem Copies.progress (h : Copies m k) : k = 0 ∨ ∃ t, Step m t := by
  induction h with
  | head => exact .inl rfl
  | done _ _ ih =>
    obtain h | ⟨_,s⟩ := ih
    · exact .inl h
    · exact .inr ⟨_,.fn s⟩
  | pending => exact .inr ⟨_,.arg shrink⟩

private theorem Copies.finish (h : Copies m k) : Finishes Step m k := by
  induction k generalizing m with
  | zero => exact .stop h.normal
  | succ k ih =>
    obtain ⟨_,s⟩ := h.progress.resolve_left (fun e => nomatch e)
    obtain ⟨i,e,h'⟩ := h.decrease s
    cases Nat.succ.inj e
    exact .more s (ih h')

private theorem Copies.length (h : Copies m k) (r : Finishes Step m n) : n = k := by
  induction r generalizing k with
  | stop nf => exact (h.progress.resolve_right fun ⟨_,r⟩ => nf _ r).symm
  | more s _ ih =>
    obtain ⟨i,rfl,h'⟩ := h.decrease s
    exact congrArg Nat.succ (ih h')

private theorem Copies.bound (h : Copies m k) (r : Run m n) : n ≤ k := by
  induction r generalizing k with
  | zero => exact Nat.zero_le _
  | next s _ ih =>
    obtain ⟨i,rfl,h'⟩ := h.decrease s
    exact Nat.succ_le_succ (ih h')

private theorem lam_normal (k : Nat) (t : Term Nat) : ¬Step (L k) t := by
  intro s
  cases s with
  | ann p => cases p
  | body p => exact (plain k 1 0).normal _ p

/-- No other first step is possible, including under the binder. -/
theorem first_steps (k : Nat) (t : Term Nat) :
    Step (N k) t ↔ t = ap (L k) x ∨ t = spine k g argD := by
  constructor
  · intro s
    cases s with
    | contract => exact .inr (substitute k argD)
    | fn p => exact (lam_normal _ _ p).elim
    | arg p => cases only_shrink p; exact .inl rfl
  · rintro (rfl | rfl)
    · exact .arg shrink
    · exact outer _ _

private theorem short (s : Step (ap (L k) x) t) : Copies t 0 := by
  cases s with
  | contract => rw [substitute]; exact plain k 0 1
  | fn p => exact (lam_normal _ _ p).elim
  | arg p => cases p

/-- This includes k = 0 (erasure) and k = 1 (coincident lengths). -/
theorem exact_lengths (k i : Nat) : Finishes Step (N k) i ↔ i = 2 ∨ i = k+1 := by
  constructor
  · intro r
    cases r with
    | stop h => exact (h _ (outer k argD)).elim
    | more s tail =>
      rcases (first_steps _ _).mp s with rfl | rfl
      · cases tail with
        | stop h => exact (h _ (outer k x)).elim
        | more p r => exact .inl (congrArg (· + 2) ((short p).length r))
      · exact .inr (congrArg Nat.succ ((copied k).length tail))
  · rintro (rfl | rfl)
    · exact .more (.arg shrink) (.more (outer k x) (.stop (plain k 0 1).normal))
    · exact .more (outer k argD) (copied k).finish

theorem exact_input_lengths (k i : Nat) :
    Finishes InputStep (N k) i ↔ i = 2 ∨ i = k+1 :=
  input_finishes_iff.trans (exact_lengths k i)

private theorem take_prefix (r : Finishes Step m n) (i : Nat) (h : i ≤ n) : Run m i := by
  induction r generalizing i with
  | stop => cases Nat.eq_zero_of_le_zero h; exact .zero _
  | more s _ ih =>
    cases i with
    | zero => exact .zero _
    | succ i => exact .next s (ih i (Nat.le_of_succ_le_succ h))

/-- With positive arity the outer-first path realizes every prefix length. -/
theorem prefix_iff (k i : Nat) : Run (N (k+1)) i ↔ i ≤ k+2 := by
  constructor
  · intro r
    cases r with
    | zero => exact Nat.zero_le _
    | next s tail =>
      apply Nat.succ_le_succ
      rcases (first_steps _ _).mp s with rfl | rfl
      · cases tail with
        | zero => exact Nat.zero_le _
        | next p r => exact Nat.succ_le_succ (Nat.le_trans ((short p).bound r) (Nat.zero_le _))
      · exact (copied _).bound tail
  · exact take_prefix ((exact_lengths _ _).mpr (.inr rfl)) i

theorem input_prefix_iff (k i : Nat) : InputRun (N (k+1)) i ↔ i ≤ k+2 :=
  input_run_iff.trans (prefix_iff k i)

/-- Arity d+2 leaves precisely the d intervening times 3,...,d+2 unfinished. -/
theorem gap (d i : Nat) (lo : 2 < i) (hi : i < d+3) :
    Run (N (d+2)) i ∧ InputRun (N (d+2)) i ∧
    ¬Finishes Step (N (d+2)) i ∧ ¬Finishes InputStep (N (d+2)) i := by
  have r := (prefix_iff (d+1) i).mpr (Nat.le_of_lt hi)
  have no : ¬Finishes Step (N (d+2)) i := fun h =>
    ((exact_lengths _ _).mp h).elim (Nat.ne_of_gt lo) (Nat.ne_of_lt hi)
  exact ⟨r,input_run_iff.mpr r,no,fun h => no (input_finishes_iff.mp h)⟩

/-- A single typed witness for each gap size. Both relations have the same
two finishing times and every prefix length through the second one. -/
theorem arbitrary_gaps (d : Nat) :
    ∃ Δ m, Valid toy Δ ∧ Derives toy Δ m U ∧
      (∀ i, Finishes Step m i ↔ i = 2 ∨ i = d+3) ∧
      (∀ i, Finishes InputStep m i ↔ i = 2 ∨ i = d+3) ∧
      (∀ i, Run m i ↔ i ≤ d+3) ∧ (∀ i, InputRun m i ↔ i ≤ d+3) := by
  obtain ⟨valid,_,_,_,_,typed,_⟩ := typing (d+2)
  exact ⟨Γ (d+2), N (d+2), valid, typed, exact_lengths (d+2), exact_input_lengths (d+2),
    prefix_iff (d+1), input_prefix_iff (d+1)⟩

end Family

-- The original example is definitionally the instance k = 3.
def G := Family.arrows 3
def Γ := [G, U]
def triple (f a b c : Term Nat) := ap (ap (ap f a) b) c
def body := triple (.v 1) (.v 0) (.v 0) (.v 0)
def L := abs U body
def N := ap L argD
def result := triple g x x x

theorem typing :
    Valid toy Γ ∧ Derives toy [U] G (.s 1) ∧
    Derives toy (U :: Γ) body U ∧ Derives toy Γ L (.all U U) ∧
    Derives toy Γ argD U ∧ Derives toy Γ N U ∧ Derives toy Γ result U :=
  Family.typing 3

theorem first_steps (t : Term Nat) :
    Step N t ↔ t = ap L x ∨ t = triple g argD argD argD :=
  Family.first_steps 3 t

/-- Both displayed paths end at the very same normal term. -/
theorem paths :
    Step N (ap L x) ∧ Step (ap L x) result ∧
    Step N (triple g argD argD argD) ∧
    Step (triple g argD argD argD) (triple g x argD argD) ∧
    Step (triple g x argD argD) (triple g x x argD) ∧
    Step (triple g x x argD) result ∧ (∀ t, ¬Step result t) :=
  ⟨.arg shrink, Family.outer 3 x, Family.outer 3 argD, .fn (.fn (.arg shrink)),
    .fn (.arg shrink), .arg shrink, (Family.plain 3 0 1).normal⟩

theorem exact_lengths (i : Nat) : Finishes Step N i ↔ i = 2 ∨ i = 4 :=
  Family.exact_lengths 3 i

theorem exact_input_lengths (i : Nat) :
    Finishes InputStep N i ↔ i = 2 ∨ i = 4 :=
  Family.exact_input_lengths 3 i

theorem prefix_bound (i : Nat) : (Run N i → i ≤ 4) ∧ (InputRun N i → i ≤ 4) :=
  ⟨(Family.prefix_iff 2 i).mp, (Family.input_prefix_iff 2 i).mp⟩

/-- Three steps are possible, but three steps can never finish. -/
theorem missing_three :
    Run N 3 ∧ InputRun N 3 ∧ ¬Finishes Step N 3 ∧ ¬Finishes InputStep N 3 :=
  Family.gap 1 3 (by decide) (by decide)

end TLCA9.Examples.MissingLength
