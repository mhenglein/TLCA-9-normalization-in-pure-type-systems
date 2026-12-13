import TLCA9.Bridge
import TLCA9.Tests
import TLCA9.Bounds

/- This module does not import the solution. It compares propositions. -/
namespace TLCA9
open OAI.PureTypeSystem
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Term S)} {m A : Term S}

theorem problem_iff : Problem9.{u} ↔
    ∀ {S : Type u} (Q : Specification S),
      SystemWeaklyNormalizing Q → SystemStronglyNormalizing Q := by
  constructor
  · intro h S Q hw
    let P : Spec S := ⟨Q.axioms,Q.rule⟩
    exact (strong_iff P).mp (h P ((weak_iff P).mpr hw))
  · intro h S P hw
    exact (strong_iff P).mpr (h P.oai ((weak_iff P).mp hw))

theorem Derives.valid (h : Derives P Γ m A) : Valid P Γ :=
  valid_iff.mpr h.encodes.valid

theorem declarations {q : Term S → Prop} (sys : System P q) (v : Valid P Γ) :
    ∀ A ∈ Γ, q A := by
  induction v with
  | empty => simp
  | extend v t ih =>
    intro U hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact sys _ v _ (.inl ⟨_,t⟩)
    · exact ih _ h

/-- A subjects-only reading also suffices. A literal top sort need have no type. -/
theorem subjects_iff (P : Spec S) :
    (∀ {Γ m A}, Derives P Γ m A → WN m) ↔ System P WN := by
  constructor
  · intro h Γ _ m hm
    rcases hm with ⟨_,t⟩ | ⟨_,t⟩
    · exact h t
    · obtain ⟨s,e⟩ | ⟨s,ht⟩ := t.encodes.regularity
      · apply wn_iff.mpr
        rw [e]
        exact ⟨_,.refl,Normal.sort s⟩
      · have d : Derives P Γ m (.s s) := derives_iff.mpr ht
        exact h d
  · intro h Γ m A t
    exact h _ t.valid _ (.inl ⟨A,t⟩)

def NF (m : Term S) : Prop := ¬ ∃ n, Step m n

def Tests (P : Spec S) : Prop :=
  ∀ {Γ A b D d T}, (∀ U ∈ Γ, NF U) →
    Derives P Γ (.ap (.abs A b) (.abs D d)) T →
    NF (.abs A b) → NF (.abs D d) → WN (.ap (.abs A b) (.abs D d))

private theorem nf_dec {M : Expr S} (h : Normal M) : NF (dec M) := by
  rintro ⟨n,t⟩
  exact h (enc n) (by simpa only [enc_dec] using t.encodes)

theorem tests_iff (P : Spec S) : Tests P ↔ System P WN := by
  constructor
  · intro test
    apply (weak_iff P).mpr
    apply (tests_iff_weak P.oai).mp
    intro Δ A b D d T hn ht hf hx
    have hd : ∀ U ∈ Δ.map dec, NF U := by
      intro U hU
      obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hU
      exact nf_dec (hn V hV)
    have w : WN (dec (.app (.lam A b) (.lam D d))) :=
      test hd (dec_type ht) (nf_dec hf) (nf_dec hx)
    simpa only [enc_dec] using wn_iff.mp w
  · intro h Γ A b D d T _ t _ _
    exact h _ t.valid _ (.inl ⟨T,t⟩)

theorem from_sn (h : SN m) : WN m := by
  obtain ⟨c,hc⟩ := (bounded_iff_sn m).mpr h
  clear h
  induction c generalizing m with
  | zero =>
    refine ⟨m,.nil,?_⟩
    rintro ⟨n,t⟩
    exact Nat.not_succ_le_self 0 (hc _ (.next t (.zero n)))
  | succ c ih =>
    by_cases a : ∃ n, Step m n
    · obtain ⟨n,t⟩ := a
      obtain ⟨u,r,nf⟩ := ih (m := n) (fun _ h => Nat.le_of_succ_le_succ (hc _ (.next t h)))
      exact ⟨_,.cons t r,nf⟩
    · exact ⟨_,.nil,a⟩

end TLCA9
