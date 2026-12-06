{-# OPTIONS --postfix-projections --safe #-}

open import LL.Model

module LL.SequentCalculus.Interpretation {a} (Atom : Set a) {c} {ℓ₁} {ℓ₂} (ℳ : LLModel Atom c ℓ₁ ℓ₂) where

open import LL.Formula Atom
open import LL.SequentCalculus Atom
import Relation.Binary.Reasoning.PartialOrder as PosetReasoning

open LLModel ℳ

module ℳ = LLModel ℳ

Fm⟦_⟧ : formula → Carrier
Fm⟦ `+ a ⟧ = atom a
Fm⟦ `- a ⟧ = ¬ (atom a)
Fm⟦ `I ⟧ = I
Fm⟦ P `⊗ Q ⟧ = Fm⟦ P ⟧ ⊗ Fm⟦ Q ⟧
Fm⟦ P `⅋ Q ⟧ = Fm⟦ P ⟧ ⅋ Fm⟦ Q ⟧
Fm⟦ P `⊕ Q ⟧ = Fm⟦ P ⟧ ∨ Fm⟦ Q ⟧
Fm⟦ P `& Q ⟧ = Fm⟦ P ⟧ ∧ Fm⟦ Q ⟧

Sq⟦_⟧ : sequent → Carrier
Sq⟦ ε ⟧ = ¬ I
Sq⟦ Γ , Δ ⟧ = Sq⟦ Γ ⟧ ⅋ Sq⟦ Δ ⟧
Sq⟦ [ P ] ⟧ = Fm⟦ P ⟧

Eq⟦_⟧ : ∀ {Γ Δ} → Γ ≃ Δ → Sq⟦ Γ ⟧ ≈ Sq⟦ Δ ⟧
Eq⟦ `assoc ⟧ = ⅋-assoc _ _ _
Eq⟦ `assoc⁻¹ ⟧ = Eq.sym (⅋-assoc _ _ _)
Eq⟦ `swap ⟧ = ⅋-comm _ _
Eq⟦ `lunit ⟧ = ⅋-identityˡ _
Eq⟦ `lunit⁻¹ ⟧ = Eq.sym (⅋-identityˡ _)
Eq⟦ `runit ⟧ = ⅋-identityʳ _
Eq⟦ `runit⁻¹ ⟧ = Eq.sym (⅋-identityʳ _)
Eq⟦ `inl e ⟧ = ⅋-cong Eq⟦ e ⟧ Eq.refl
Eq⟦ `inr e ⟧ = ⅋-cong Eq.refl Eq⟦ e ⟧

Prf⟦_⟧ : ∀ {Γ} → ⊢ Γ → I ≤ Sq⟦ Γ ⟧
Prf⟦ `axiom ⟧ = coev
Prf⟦ `struct {Γ}{Δ} π eq ⟧ = begin
  I ≤⟨ Prf⟦ π ⟧ ⟩ Sq⟦ Γ ⟧ ≈⟨ Eq⟦ eq ⟧ ⟩ Sq⟦ Δ ⟧
  ∎
  where open PosetReasoning poset
Prf⟦ `mix0 ⟧ = reflexive mix
Prf⟦ `mix {Γ} {Δ} π₁ π₂ ⟧ = begin
    I                   ≈˘⟨ ⅋-identityʳ _ ⟩
    I ⅋ (¬ I)          ≈⟨ ⅋-cong ℳ.Eq.refl (ℳ.Eq.sym ℳ.mix) ⟩
    I ⅋ I              ≤⟨ ⅋-mono Prf⟦ π₁ ⟧ Prf⟦ π₂ ⟧ ⟩
    Sq⟦ Γ ⟧ ⅋ Sq⟦ Δ ⟧
  ∎
  where open PosetReasoning poset
Prf⟦ `I-rule {Γ} π ⟧ = begin
    I                 ≤⟨ Prf⟦ π ⟧ ⟩
    Sq⟦ Γ ⟧           ≈˘⟨ ⅋-identityʳ _ ⟩
    Sq⟦ Γ ⟧ ⅋ (¬ I)   ≈˘⟨ ⅋-cong Eq.refl mix ⟩
    Sq⟦ Γ ⟧ ⅋ I       ∎
  where open PosetReasoning poset
Prf⟦ `⊗-rule {Γ} {Δ} {P} {Q} π₁ π₂ ⟧ = begin
    I                                             ≈˘⟨ ⊗-identityʳ _ ⟩
    I ⊗ I                                         ≤⟨ ⊗-mono Prf⟦ π₁ ⟧ Prf⟦ π₂ ⟧ ⟩
    (Sq⟦ Γ ⟧ ⅋ Fm⟦ P ⟧) ⊗ (Sq⟦ Δ ⟧ ⅋ Fm⟦ Q ⟧)   ≤⟨ ⊗-⅋-medial ⟩
    (Sq⟦ Γ ⟧ ⅋ Sq⟦ Δ ⟧) ⅋ (Fm⟦ P ⟧ ⊗ Fm⟦ Q ⟧)   ∎
  where open PosetReasoning poset
Prf⟦ `⅋-rule π ⟧ = Prf⟦ π ⟧
Prf⟦ `⊕-rule1 {Γ} {P} {Q} π ⟧ = begin
    ℳ.I                     ≤⟨ Prf⟦ π ⟧ ⟩
    Sq⟦ Γ ⟧ ⅋ Fm⟦ P ⟧       ≤⟨ ⅋-mono refl (x≤x∨y _ _) ⟩
    Sq⟦ Γ ⟧ ⅋ Fm⟦ P `⊕ Q ⟧
  ∎
  where open PosetReasoning poset
Prf⟦ `⊕-rule2 {Γ} {P} {Q} π ⟧ = begin
    ℳ.I                     ≤⟨ Prf⟦ π ⟧ ⟩
    Sq⟦ Γ ⟧ ⅋ Fm⟦ Q ⟧        ≤⟨ ⅋-mono refl (y≤x∨y _ _) ⟩
    Sq⟦ Γ ⟧ ⅋ Fm⟦ P `⊕ Q ⟧
  ∎
  where open PosetReasoning poset
Prf⟦ `&-rule {Γ} {P} {Q} π₁ π₂ ⟧ = begin
    I
  ≤⟨ ∧-greatest Prf⟦ π₁ ⟧ Prf⟦ π₂ ⟧ ⟩
    Sq⟦ Γ , [ P ] ⟧ ∧ Sq⟦ Γ , [ Q ] ⟧
  ≤⟨ ∧-⅋-distribʳ ⟩
    Sq⟦ Γ , [ P `& Q ] ⟧
  ∎
  where open PosetReasoning poset
