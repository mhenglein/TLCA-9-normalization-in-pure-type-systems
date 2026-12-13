import TLCA9.Statement
import OAI.Computability.TypeSystem.Basic

/- No normalization result is imported here. -/
namespace TLCA9
open OAI.PureTypeSystem
universe u
variable {S : Type u}

def Spec.oai (P : Spec S) : Specification S := ⟨P.ax, P.prod⟩

def enc : Term S → Expr S
  | .v i => .var i
  | .s s => .sort s
  | .ap f a => .app (enc f) (enc a)
  | .abs A b => .lam (enc A) (enc b)
  | .all A B => .pi (enc A) (enc B)

def dec : Expr S → Term S
  | .var i => .v i
  | .sort s => .s s
  | .app f a => .ap (dec f) (dec a)
  | .lam A b => .abs (dec A) (dec b)
  | .pi A B => .all (dec A) (dec B)

@[simp] theorem dec_enc (m : Term S) : dec (enc m) = m := by
  induction m <;> simp_all only [enc, dec]

@[simp] theorem enc_dec (m : Expr S) : enc (dec m) = m := by
  induction m <;> simp_all only [enc, dec]

@[simp] theorem map_dec_enc (Γ : List (Term S)) : (Γ.map enc).map dec = Γ := by
  induction Γ <;> simp_all only [List.map_nil, List.map_cons, dec_enc]

@[simp] theorem map_enc_dec (Γ : List (Expr S)) : (Γ.map dec).map enc = Γ := by
  induction Γ <;> simp_all only [List.map_nil, List.map_cons, enc_dec]

private def bump (k i : Nat) := if i < k then i else i+1

private theorem bump_up (k : Nat) : bump (k+1) = Expr.liftRen (bump k) := by
  funext i
  cases i with
  | zero => simp [bump]
  | succ i => by_cases h : i < k <;> simp [bump, h]

private theorem enc_shift_at (m : Term S) (k : Nat) :
    enc (m.shift k) = (enc m).rename (bump k) := by
  induction m generalizing k with
  | v | s => rfl
  | ap f x ih ix => simp only [Term.shift, enc, Expr.rename, ih, ix]
  | abs A b ih ib | all A b ih ib =>
    simp only [Term.shift, enc, Expr.rename, ih, ib, bump_up]

theorem enc_shift (m : Term S) : enc (m.shift 0) = (enc m).rename Nat.succ := by
  have h : bump 0 = Nat.succ := by funext i; simp [bump]
  rw [enc_shift_at, h]

private def replaceAt (k : Nat) (a : Expr S) (i : Nat) : Expr S :=
  if i < k then .var i else if i = k then a else .var (i-1)

private theorem replace_up (k : Nat) (a : Expr S) :
    replaceAt (k+1) (a.rename Nat.succ) = Expr.liftSub (replaceAt k a) := by
  funext i
  cases i with
  | zero => simp [replaceAt]
  | succ i =>
    rcases lt_trichotomy i k with h | h | h
    · simp [replaceAt, h, Expr.rename]
    · subst i; simp [replaceAt]
    · have him : i-1+1 = i := by omega
      simp [replaceAt, not_lt.mpr h.le, h.ne', Expr.rename, him]

private theorem enc_plug_at (b a : Term S) (k : Nat) :
    enc (Term.plug k a b) = (enc b).subst (replaceAt k (enc a)) := by
  induction b generalizing k a with
  | v i => simp only [Term.plug, apply_ite enc, enc, Expr.subst, replaceAt]
  | s => rfl
  | ap f x ih ix => simp only [Term.plug, enc, Expr.subst, ih, ix]
  | abs A b ih ib | all A b ih ib =>
    simp only [Term.plug, enc, Expr.subst, ih, ib, enc_shift, replace_up]

theorem enc_plug (b a : Term S) : enc (Term.plug 0 a b) = (enc b).instantiate (enc a) := by
  have h : replaceAt 0 (enc a) = Expr.single (enc a) := by
    funext i; cases i <;> simp [replaceAt, Expr.single]
  rw [enc_plug_at, h]; rfl

theorem dec_shift (m : Expr S) : dec (m.rename Nat.succ) = (dec m).shift 0 := by
  simpa only [enc_dec, dec_enc] using congrArg dec (enc_shift (dec m)).symm

theorem dec_plug (b a : Expr S) : dec (b.instantiate a) = Term.plug 0 (dec a) (dec b) := by
  simpa only [enc_dec, dec_enc] using congrArg dec (enc_plug (dec b) (dec a)).symm

variable {m n t : Term S} {M N : Expr S}

theorem Step.encodes (h : Step m n) : Beta (enc m) (enc n) := by
  induction h with
  | contract => rw [enc_plug]; exact .head _ _ _
  | fn _ ih => exact .app_left ih
  | arg _ ih => exact .app_right ih
  | ann _ ih => exact .lam_domain ih
  | body _ ih => exact .lam_body ih
  | dom _ ih => exact .pi_domain ih
  | cod _ ih => exact .pi_body ih

theorem dec_step (h : Beta M N) : Step (dec M) (dec N) := by
  induction h with
  | head => rw [dec_plug]; exact .contract
  | app_left _ ih => exact .fn ih
  | app_right _ ih => exact .arg ih
  | lam_domain _ ih => exact .ann ih
  | lam_body _ ih => exact .body ih
  | pi_domain _ ih => exact .dom ih
  | pi_body _ ih => exact .cod ih

theorem step_iff : Step m n ↔ Beta (enc m) (enc n) :=
  ⟨Step.encodes, fun h => by simpa only [dec_enc] using dec_step h⟩

theorem Conv.trans (h : Conv m n) (g : Conv n t) : Conv m t := by
  induction h with
  | stop => exact g
  | fwd s _ ih => exact .fwd s (ih g)
  | bwd s _ ih => exact .bwd s (ih g)

theorem Conv.symm (h : Conv m n) : Conv n m := by
  induction h with
  | stop => exact .stop
  | fwd s _ ih => exact ih.trans (.bwd s .stop)
  | bwd s _ ih => exact ih.trans (.fwd s .stop)

theorem Conv.encodes (h : Conv m n) : Converts (enc m) (enc n) := by
  induction h with
  | stop => exact .refl _
  | fwd s _ ih => exact .trans _ _ _ (.rel _ _ s.encodes) ih
  | bwd s _ ih => exact .trans _ _ _ (.symm _ _ (.rel _ _ s.encodes)) ih

theorem dec_conv (h : Converts M N) : Conv (dec M) (dec N) := by
  induction h with
  | refl => exact .stop
  | rel _ _ h => exact .fwd (dec_step h) .stop
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ig => exact ih.trans ig

theorem conv_iff : Conv m n ↔ Converts (enc m) (enc n) :=
  ⟨Conv.encodes, fun h => by simpa only [dec_enc] using dec_conv h⟩

variable {P : Spec S} {Γ : List (Term S)} {Δ : List (Expr S)}

theorem Derives.encodes (h : Derives P Γ m t) : HasType P.oai (Γ.map enc) (enc m) (enc t) := by
  induction h with
  | axiomRule a => exact .ax a
  | start _ ih => rw [enc_shift]; exact .var ih
  | weak _ _ ih ig => rw [enc_shift, enc_shift]; exact .weaken ih ig
  | form r _ _ ih ig => exact .product ih ig r
  | intro _ _ ih ig => exact .abstraction ig ih
  | elim _ _ ih ig => rw [enc_plug]; exact .application ih ig
  | conv _ c _ ih ig => exact .conversion ih ig c.encodes

theorem dec_type (h : HasType P.oai Δ M N) : Derives P (Δ.map dec) (dec M) (dec N) := by
  induction h with
  | ax a => exact .axiomRule a
  | var _ ih => rw [dec_shift]; exact .start ih
  | weaken _ _ ih ig => rw [dec_shift, dec_shift]; exact .weak ih ig
  | product _ _ r ih ig => exact .form r ih ig
  | abstraction _ _ ih ig => exact .intro ig ih
  | application _ _ ih ig => rw [dec_plug]; exact .elim ih ig
  | conversion _ _ c ih ig => exact .conv ih (dec_conv c) ig

theorem derives_iff : Derives P Γ m t ↔ HasType P.oai (Γ.map enc) (enc m) (enc t) :=
  ⟨Derives.encodes, fun h => by simpa only [dec_enc, map_dec_enc] using dec_type h⟩

theorem Valid.encodes (h : Valid P Γ) : ValidContext P.oai (Γ.map enc) := by
  induction h with
  | empty => exact .nil
  | extend _ ht ih => exact .cons ih ht.encodes

theorem dec_valid (h : ValidContext P.oai Δ) : Valid P (Δ.map dec) := by
  induction h with
  | nil => exact .empty
  | cons _ ht ih => exact .extend ih (dec_type ht)

theorem valid_iff : Valid P Γ ↔ ValidContext P.oai (Γ.map enc) :=
  ⟨Valid.encodes, fun h => by simpa only [map_dec_enc] using dec_valid h⟩

theorem Occurs.encodes (h : Occurs P Γ m) : Legal P.oai (Γ.map enc) (enc m) := by
  rcases h with ⟨T,h⟩ | ⟨x,h⟩
  · exact ⟨enc T,.inl h.encodes⟩
  · exact ⟨enc x,.inr h.encodes⟩

theorem dec_legal (h : Legal P.oai Δ M) : Occurs P (Δ.map dec) (dec M) := by
  obtain ⟨N,h|h⟩ := h
  · exact .inl ⟨dec N, dec_type h⟩
  · exact .inr ⟨dec N, dec_type h⟩

theorem occurs_iff : Occurs P Γ m ↔ Legal P.oai (Γ.map enc) (enc m) :=
  ⟨Occurs.encodes, fun h => by simpa only [map_dec_enc, dec_enc] using dec_legal h⟩

theorem Path.encodes (h : Path m n) : Relation.ReflTransGen Beta (enc m) (enc n) := by
  induction h with
  | nil => exact .refl
  | cons s _ ih => exact .head s.encodes ih

theorem Path.append (h : Path m n) (s : Step n t) : Path m t := by
  induction h with
  | nil => exact .cons s .nil
  | cons h _ ih => exact .cons h (ih s)

theorem dec_path (h : Relation.ReflTransGen Beta M N) : Path (dec M) (dec N) := by
  induction h with
  | refl => exact .nil
  | tail _ s ih => exact ih.append (dec_step s)

theorem path_iff : Path m n ↔ Relation.ReflTransGen Beta (enc m) (enc n) :=
  ⟨Path.encodes, fun h => by simpa only [dec_enc] using dec_path h⟩

theorem wn_iff : WN m ↔ WeaklyNormalizing (enc m) := by
  constructor
  · rintro ⟨t,h,hn⟩
    exact ⟨_, h.encodes, fun N s => hn ⟨dec N, by simpa only [dec_enc] using dec_step s⟩⟩
  · rintro ⟨T,h,hn⟩
    refine ⟨dec T, by simpa only [dec_enc] using dec_path h, ?_⟩
    rintro ⟨n,s⟩
    exact hn (enc n) (by simpa only [enc_dec] using s.encodes)

theorem sn_iff : SN m ↔ StronglyNormalizing (enc m) := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨r,h0,hr⟩ := not_acc_iff_exists_descending_chain.mp hn
    exact h ⟨fun i => dec (r i), by simp only [h0, dec_enc], fun i => dec_step (hr i)⟩
  · rintro h ⟨r,h0,hr⟩
    exact not_acc_iff_exists_descending_chain.mpr
      ⟨fun i => enc (r i), congrArg enc h0, fun i => (hr i).encodes⟩ h

private theorem system_iff (q : Term S → Prop) (p : Expr S → Prop)
    (hp : ∀ a, q a ↔ p (enc a)) :
    System P q ↔ ∀ Δ, ValidContext P.oai Δ → ∀ M, Legal P.oai Δ M → p M := by
  constructor
  · intro h Δ hv M hl
    simpa only [enc_dec] using (hp _).mp (h _ (dec_valid hv) _ (dec_legal hl))
  · intro h Γ hv a ha
    exact (hp _).mpr (h _ hv.encodes _ ha.encodes)

theorem weak_iff (P : Spec S) : System P WN ↔ SystemWeaklyNormalizing P.oai :=
  system_iff _ _ (fun _ => wn_iff)

theorem strong_iff (P : Spec S) : System P SN ↔ SystemStronglyNormalizing P.oai :=
  system_iff _ _ (fun _ => sn_iff)

end TLCA9
