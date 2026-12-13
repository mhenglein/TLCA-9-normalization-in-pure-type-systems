/- Independent formulation. Uses only Lean's implicit Init import. -/
set_option autoImplicit false

namespace TLCA9
universe u

/-- Sorts are arbitrary. Both relations may be many-valued. -/
structure Spec (S : Type u) where
  ax : S → S → Prop
  prod : S → S → S → Prop

/-- de Bruijn index 0 refers to the most recent binder. -/
inductive Term (S : Type u)
  | v : Nat → Term S
  | s : S → Term S
  | ap : Term S → Term S → Term S
  | abs : Term S → Term S → Term S
  | all : Term S → Term S → Term S

variable {S : Type u}

namespace Term

/-- Make space at index k. A binder scopes only over its second child. -/
def shift (k : Nat) : Term S → Term S
  | .v i => .v (if i < k then i else i+1)
  | .s t => .s t
  | .ap f x => .ap (shift k f) (shift k x)
  | .abs A b => .abs (shift k A) (shift (k+1) b)
  | .all A B => .all (shift k A) (shift (k+1) B)

/-- Replace index k by a and close the hole above k. -/
def plug (k : Nat) (a : Term S) : Term S → Term S
  | .v i => if i < k then .v i else if i = k then a else .v (i-1)
  | .s t => .s t
  | .ap f x => .ap (plug k a f) (plug k a x)
  | .abs A b => .abs (plug k a A) (plug (k+1) (shift 0 a) b)
  | .all A B => .all (plug k a A) (plug (k+1) (shift 0 a) B)
end Term

/-- A step changes exactly one redex, including below any annotation. -/
inductive Step : Term S → Term S → Prop
  | contract {A b a} : Step (.ap (.abs A b) a) (Term.plug 0 a b)
  | fn {f g x} : Step f g → Step (.ap f x) (.ap g x)
  | arg {f x y} : Step x y → Step (.ap f x) (.ap f y)
  | ann {A D b} : Step A D → Step (.abs A b) (.abs D b)
  | body {A b c} : Step b c → Step (.abs A b) (.abs A c)
  | dom {A D B} : Step A D → Step (.all A B) (.all D B)
  | cod {A B C} : Step B C → Step (.all A B) (.all A C)

/-- Raw conversion is a finite zigzag. Intermediate terms need no typing. -/
inductive Conv : Term S → Term S → Prop
  | stop {t} : Conv t t
  | fwd {t u v} : Step t u → Conv u v → Conv t v
  | bwd {t u v} : Step u t → Conv u v → Conv t v

/-- A context stores each declaration in its own prefix, newest first. -/
inductive Derives (P : Spec S) : List (Term S) → Term S → Term S → Prop
  | axiomRule {s t} : P.ax s t → Derives P [] (.s s) (.s t)
  | start {Γ A s} : Derives P Γ A (.s s) → Derives P (A :: Γ) (.v 0) (A.shift 0)
  | weak {Γ m B A s} : Derives P Γ m B → Derives P Γ A (.s s) →
      Derives P (A :: Γ) (m.shift 0) (B.shift 0)
  | form {Γ A B i j k} : P.prod i j k → Derives P Γ A (.s i) →
      Derives P (A :: Γ) B (.s j) → Derives P Γ (.all A B) (.s k)
  | intro {Γ A b B s} : Derives P Γ (.all A B) (.s s) →
      Derives P (A :: Γ) b B → Derives P Γ (.abs A b) (.all A B)
  | elim {Γ A B f x} : Derives P Γ f (.all A B) → Derives P Γ x A →
      Derives P Γ (.ap f x) (Term.plug 0 x B)
  | conv {Γ m A B s} : Derives P Γ m A → Conv A B → Derives P Γ B (.s s) →
      Derives P Γ m B

inductive Valid (P : Spec S) : List (Term S) → Prop
  | empty : Valid P []
  | extend {Γ A s} : Valid P Γ → Derives P Γ A (.s s) → Valid P (A :: Γ)

def Occurs (P : Spec S) (Γ : List (Term S)) (m : Term S) : Prop :=
  (∃ T, Derives P Γ m T) ∨ (∃ t, Derives P Γ t m)

/-- Finite reduction, including paths of length zero. -/
inductive Path : Term S → Term S → Prop
  | nil {m} : Path m m
  | cons {m n t} : Step m n → Path n t → Path m t

def WN (m : Term S) : Prop := ∃ n, Path m n ∧ ¬ ∃ t, Step n t
def SN (m : Term S) : Prop :=
  ¬ ∃ r : Nat → Term S, r 0 = m ∧ ∀ i, Step (r i) (r (i+1))

def System (P : Spec S) (q : Term S → Prop) : Prop :=
  ∀ Γ, Valid P Γ → ∀ m, Occurs P Γ m → q m

/-- The system-wide β question, separately at every Lean universe. -/
def Problem9 : Prop :=
  ∀ {S : Type u} (P : Spec S), System P WN → System P SN

end TLCA9
