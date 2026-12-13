import TLCA9.Transfer
import TLCA9.Notation
import OAI.Computability.TypeSystem.Normalization

namespace TLCA9
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Term S)} {m A : Term S}

/-- The original β theorem. The normalization argument is OpenAI's. -/
theorem problem9 : Problem9.{u} :=
  problem_iff.mpr OAI.PureTypeSystem.weak_implies_strong

/-- Geuvers 4.2.4 takes the union over contexts admitting a judgement.
The extra empty valid context in an axiom-free PTS contributes no terms. -/
def Typable (P : Spec S) (m : Term S) := ∃ Γ, Occurs P Γ m

theorem typable_iff (P : Spec S) (q : Term S → Prop) :
    (∀ m, Typable P m → q m) ↔ System P q := by
  constructor
  · intro h Δ _ t ht
    exact h t ⟨Δ,ht⟩
  · rintro h t ⟨Δ,ht⟩
    have hv : Valid P Δ := by
      rcases ht with ⟨_,d⟩ | ⟨_,d⟩ <;> exact d.valid
    exact h Δ hv t ht

theorem legal_step (t : Occurs P Γ m) {n : Term S} (s : Step m n) : Occurs P Γ n := by
  rcases t with ⟨U,d⟩ | ⟨x,d⟩
  · exact .inl ⟨U, derives_iff.mpr (d.encodes.subject_reduction s.encodes)⟩
  · obtain ⟨u,e⟩ | ⟨u,h⟩ := d.encodes.regularity
    · have b := s.encodes
      rw [e] at b
      cases b
    · exact .inl ⟨.s u, derives_iff.mpr (h.subject_reduction s.encodes)⟩

theorem geuvers_beta (P : Spec S) (h : ∀ m, Typable P m → WN m) :
    ∀ m, Typable P m → SN m :=
  (typable_iff P SN).mpr (problem9 P ((typable_iff P WN).mp h))

theorem both_sides (h : ∀ {Δ t T}, Derives P Δ t T → WN t) (d : Derives P Γ m A) :
    SN m ∧ SN A ∧ ∀ B ∈ Γ, SN B := by
  have sys := problem9 P ((subjects_iff P).mp h)
  exact ⟨sys Γ d.valid m (.inl ⟨A,d⟩), sys Γ d.valid A (.inr ⟨m,d⟩),
    declarations sys d.valid⟩

/-- A characterization by isolated redexes, including the converse. -/
theorem tests_iff_strong (P : Spec S) : Tests P ↔ System P SN := by
  refine ⟨fun h => problem9 P ((tests_iff P).mp h), ?_⟩
  intro h
  exact (tests_iff P).mpr (fun Γ v x t => from_sn (h Γ v x t))

/-- An infinite legal reduction anywhere implies a single-redex WN failure
somewhere, possibly in another context and at another type. -/
theorem obstruction (hv : Valid P Γ) (hl : Occurs P Γ m) (bad : ¬SN m) :
    ∃ Δ A b D d T, (∀ U ∈ Δ, NF U) ∧
      Derives P Δ (.ap (.abs A b) (.abs D d)) T ∧
      NF (.abs A b) ∧ NF (.abs D d) ∧ ¬WN (.ap (.abs A b) (.abs D d)) := by
  by_contra no
  apply bad
  apply (tests_iff_strong P).mp _ Γ hv m hl
  intro Δ A b D d T h t f x
  exact Classical.byContradiction (fun hn => no ⟨Δ,A,b,D,d,T,h,t,f,x,hn⟩)

/-- The same cap works for all systems, all contexts and all sort universes. -/
theorem uniform (tests : Tests P) (hv : Valid P Γ) (hl : Occurs P Γ m)
    {d n : Nat} (hd : depth m ≤ d) (r : Run m n) : n ≤ cap d :=
  depth_bound ((tests_iff_strong P).mp tests _ hv _ hl) hd r

/-- Only the initial term needs to be legal. Later inputs can be untyped. -/
theorem input_uniform (tests : Tests P) (hv : Valid P Γ) (hl : Occurs P Γ m)
    {d n : Nat} (hd : depth m ≤ d) (r : InputRun m n) : n ≤ cap d :=
  uniform tests hv hl hd (input_run_iff.mp r)

/-- BGK for the changing-input relation, on ordinary legal starting terms. -/
theorem input_bgk (P : Spec S) : System P InputWN → System P InputSN := by
  intro h Γ v x t
  have hw : System P WN := fun Δ w y u => input_wn_iff.mp (h Δ w y u)
  exact input_sn_iff.mpr (problem9 P hw Γ v x t)

end TLCA9
