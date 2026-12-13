import TLCA9.Statement

namespace TLCA9.Examples
open Term

/-- Only 0 has axioms. Both 1 and 2 are unsorted. -/
def toy : Spec Nat where
  ax x y := x = 0 ∧ (y = 1 ∨ y = 2)
  prod i j k := i = j ∧ (i = 0 ∨ i = 1) ∧ (k = 1 ∨ k = 2)

def U : Term Nat := .s 0
def I : Term Nat := .abs U (.v 0)
def D : Term Nat := .ap I (.v 0)

theorem ax_one : Derives toy [] U (.s 1) := .axiomRule ⟨rfl,.inl rfl⟩
theorem ax_two : Derives toy [] U (.s 2) := .axiomRule ⟨rfl,.inr rfl⟩
theorem two_products : Derives toy [] (.all U U) (.s 1) ∧
    Derives toy [] (.all U U) (.s 2) :=
  ⟨.form ⟨rfl,.inr rfl,.inl rfl⟩ ax_one (.weak ax_one ax_one),
   .form ⟨rfl,.inr rfl,.inr rfl⟩ ax_one (.weak ax_one ax_one)⟩

theorem open_redex : Derives toy [U] D U := by
  have idt : Derives toy [] I (.all U U) := .intro two_products.1 (.start ax_one)
  have i : Derives toy [U] I (.all U U) := .weak idt ax_one
  have x : Derives toy [U] (.v 0) U := .start ax_one
  exact Derives.elim i x

/-- D : 0 makes D usable as an annotation. Its only redex occurs in that
annotation in the outer identity. No system WN hypothesis is used. -/
theorem open_annotation :
    Derives toy [U] (.abs D (.v 0)) (.all D (D.shift 0)) ∧
    Step (.abs D (.v 0)) (.abs (.v 0) (.v 0)) := by
  have d : Derives toy [U] D (.s 0) := open_redex
  have dr : Derives toy (D :: [U]) (D.shift 0) (.s 0) := .weak d d
  have p : Derives toy [U] (.all D (D.shift 0)) (.s 1) :=
    .form ⟨rfl,.inl rfl,.inl rfl⟩ d dr
  have hd : Step D (.v 0) := @Step.contract Nat U (.v 0) (.v 0)
  exact ⟨.intro p (.start d), .ann hd⟩

theorem annotation_wn : WN (.abs D (.v 0)) := by
  refine ⟨_, .cons open_annotation.2 .nil, ?_⟩
  rintro ⟨_,s⟩
  cases s with
  | ann h | body h => cases h

/-- Under the inner binder the free argument becomes 1, not 0.
The old index 2 moves down to 1. -/
theorem capture : Step (.ap (.abs U (.abs (.v 2) (.v 1))) (.v 0))
    (.abs (.v 1) (.v 1)) :=
  @Step.contract Nat U (.abs (.v 2) (.v 1)) (.v 0)
end TLCA9.Examples
