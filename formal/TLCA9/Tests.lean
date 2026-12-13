import OAI.Computability.TypeSystem.Typing

/- The implication to system WN uses only β metatheory, never system SN. -/
namespace TLCA9
open OAI.PureTypeSystem
universe u
variable {S : Type u} {P : Specification S}
variable {Γ Δ : List (Expr S)} {m n f x T : Expr S}

/-- The only WN tests. There is just one redex. No tests in reducible contexts. -/
def LambdaTests (P : Specification S) : Prop :=
  ∀ {Γ A b D d T}, (∀ U ∈ Γ, Normal U) →
    HasType P Γ (.app (.lam A b) (.lam D d)) T →
    Normal (.lam A b) → Normal (.lam D d) →
    WeaklyNormalizing (.app (.lam A b) (.lam D d))

private def OtherHead (m : Expr S) : Prop := ∀ D d, m ≠ .lam D d

private theorem other_rename (h : OtherHead m) (ρ : Nat → Nat) :
    OtherHead (m.rename ρ) := by
  intro D d e
  cases m with
  | lam A b => exact h A b rfl
  | var | sort | app | pi => cases e

private theorem other_subst {σ : Nat → Expr S} (h : OtherHead m)
    (hs : ∀ i, OtherHead (σ i)) : OtherHead (m.subst σ) := by
  cases m with
  | var i => exact hs i
  | lam A b => exact False.elim (h A b rfl)
  | sort | app | pi => intro D d e; cases e

private theorem app_normal (hf : Normal f) (hx : Normal x) (ho : OtherHead f) :
    Normal (.app f x) := by
  intro _ step
  cases step with
  | head D d => exact ho D d rfl
  | app_left h => exact hf _ h
  | app_right h => exact hx _ h

/-- Substituting a normal non-abstraction cannot expose any new β-redex. -/
private theorem subst_normal (hm : Normal m) (σ : Nat → Expr S)
    (hs : ∀ i, Normal (σ i) ∧ OtherHead (σ i)) : Normal (m.subst σ) := by
  have lift (τ : Nat → Expr S) (ht : ∀ i, Normal (τ i) ∧ OtherHead (τ i)) :
      ∀ i, Normal (Expr.liftSub τ i) ∧ OtherHead (Expr.liftSub τ i) := by
    rintro (_|i)
    · exact ⟨Normal.var 0, by intro _ _ e; cases e⟩
    · exact ⟨(ht i).1.rename _, other_rename (ht i).2 _⟩
  induction m generalizing σ with
  | var i => exact (hs i).1
  | sort s => exact Normal.sort s
  | lam A b ih ib =>
    exact (ih hm.lam_domain σ hs).lam (ib hm.lam_body _ (lift σ hs))
  | pi A B ih ib =>
    exact (ih hm.pi_domain σ hs).pi (ib hm.pi_body _ (lift σ hs))
  | app f x ih ix =>
    have hf : OtherHead f := by
      rintro D d rfl
      exact hm _ (.head D d x)
    exact app_normal (ih hm.app_left σ hs) (ix hm.app_right σ hs)
      (other_subst hf (fun i => (hs i).2))

/-- Transport every original judgement by a typed identity, not by changing
its free indices or assuming a globally chosen sort for a declaration. -/
private theorem normalize_context (hv : ValidContext P Γ)
    (hw : ∀ U ∈ Γ, WeaklyNormalizing U) :
    ∃ Δ, ValidContext P Δ ∧ (∀ U ∈ Δ, Normal U) ∧ TypedSubstitution P Γ Δ Expr.var := by
  induction hv with
  | nil => exact ⟨[], .nil, by simp, TypedSubstitution.identity .nil⟩
  | @cons Γ A s hv ht ih =>
    obtain ⟨Δ, hd, hn, hs⟩ := ih (fun U u => hw U (List.mem_cons_of_mem _ u))
    obtain ⟨B, r, nb⟩ := hw A (by simp)
    have hA : HasType P Δ A (.sort s) := by
      simpa only [Expr.subst_var] using ht.subst hd _ hs
    have hB := hA.subject_reduces r
    refine ⟨B :: Δ, .cons hd hB, ?_, ?_⟩
    · intro U u
      rcases List.mem_cons.mp u with rfl | he
      · exact nb
      · exact hn U he
    · intro i U hu
      rw [Expr.subst_var]
      cases hu with
      | zero =>
        exact .conversion (.var hB) (.weaken hA hB)
          (.symm _ _ ((Reduces.converts r).rename Nat.succ))
      | succ _ h =>
        have hi := hs _ _ h
        rw [Expr.subst_var] at hi
        exact .weaken hi hB

private theorem normal_pair (tests : LambdaTests P)
    (hw : ∀ U ∈ Γ, WeaklyNormalizing U) (ht : HasType P Γ (.app f x) T)
    (hf : Normal f) (hx : Normal x) : WeaklyNormalizing (.app f x) := by
  by_cases h : ∃ D d, f = .lam D d
  · obtain ⟨D,d,rfl⟩ := h
    by_cases g : ∃ A b, x = .lam A b
    · obtain ⟨A,b,rfl⟩ := g
      obtain ⟨Δ,hv,hn,hs⟩ := normalize_context ht.valid hw
      have hh : HasType P Δ (.app (.lam D d) (.lam A b)) T := by
        simpa only [Expr.subst_var] using ht.subst hv _ hs
      exact tests hn hh hf hx
    · refine ⟨_, .single (.head D d x), subst_normal hf.lam_body (Expr.single x) ?_⟩
      rintro (_|i)
      · exact ⟨hx, fun A b e => g ⟨A,b,e⟩⟩
      · exact ⟨Normal.var i, by intro _ _ e; cases e⟩
  · exact ⟨_, .refl, app_normal hf hx (fun D d e => h ⟨D,d,e⟩)⟩

private theorem add_decl {D : Expr S} (h : ∀ U ∈ Γ, WeaklyNormalizing U)
    (hd : WeaklyNormalizing D) : ∀ U ∈ D :: Γ, WeaklyNormalizing U := by
  intro U u
  rcases List.mem_cons.mp u with rfl | he
  · exact hd
  · exact h _ he

/-- Induct on the subject, carrying WN of its own context only. -/
private theorem local_wn (tests : LambdaTests P) (t : HasType P Γ m T)
    (hw : ∀ U ∈ Γ, WeaklyNormalizing U) : WeaklyNormalizing m := by
  induction m generalizing Γ T with
  | var i => exact ⟨_, .refl, Normal.var i⟩
  | sort s => exact ⟨_, .refl, Normal.sort s⟩
  | app f x ih ix =>
    obtain ⟨_,_,hf,hx,_⟩ := t.generation_app
    obtain ⟨_,rf,nf⟩ := ih hf hw
    obtain ⟨_,rx,nx⟩ := ix hx hw
    have r := Reduces.app rf rx
    obtain ⟨_,rt,nt⟩ := normal_pair tests hw (t.subject_reduces r) nf nx
    exact ⟨_,r.trans rt,nt⟩
  | lam D b ih ib =>
    obtain ⟨_,_,hb,hp,_⟩ := t.generation_lam
    obtain ⟨_,hD⟩ := hp.product_domain _ _ rfl
    have wd := ih hD hw
    obtain ⟨_,rb,nb⟩ := ib hb (add_decl hw wd)
    obtain ⟨_,rd,nd⟩ := wd
    exact ⟨_,Reduces.lam rd rb,nd.lam nb⟩
  | pi D B ih ib =>
    obtain ⟨_,_,_,hD,hB,_,_⟩ := t.generation_pi
    have wd := ih hD hw
    obtain ⟨_,rb,nb⟩ := ib hB (add_decl hw wd)
    obtain ⟨_,rd,nd⟩ := wd
    exact ⟨_,Reduces.pi rd rb,nd.pi nb⟩

theorem tests_iff_weak (P : Specification S) : LambdaTests P ↔ SystemWeaklyNormalizing P := by
  constructor
  · intro tests Γ hv m hl
    have hw : ∀ U ∈ Γ, WeaklyNormalizing U := by
      clear hl
      induction hv with
      | nil => simp
      | cons _ ht ih => exact add_decl ih (local_wn tests ht ih)
    obtain ⟨T,t|t⟩ := hl
    · exact local_wn tests t hw
    · obtain ⟨s,rfl⟩ | ⟨_,h⟩ := t.regularity
      · exact ⟨_,.refl,Normal.sort s⟩
      · exact local_wn tests h hw
  · intro hw Γ A b D d T _ t _ _
    exact hw Γ t.valid _ ⟨T,.inl t⟩

end TLCA9
