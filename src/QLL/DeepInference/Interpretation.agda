{-# OPTIONS --postfix-projections --safe #-}

open import QLL.Model

module QLL.DeepInference.Interpretation {a} (Atom : Set a)
  {c} {ℓ₁} {ℓ₂} (ℳ : LLModel Atom c ℓ₁ ℓ₂)
  where

open import Data.Product using (proj₁; proj₂)
open import QLL.Formula Atom
open import QLL.DeepInference Atom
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
Fm⟦ P `⊔ Q ⟧ = Fm⟦ P ⟧ ⊔ Fm⟦ Q ⟧
Fm⟦ P `⊓ Q ⟧ = Fm⟦ P ⟧ ⊓ Fm⟦ Q ⟧

Eq⟦_⟧ : ∀ {P Q} → P ≃ Q → Fm⟦ P ⟧ ≈ Fm⟦ Q ⟧
Eq⟦ `⊗-comm ⟧ = ⊗-comm _ _
Eq⟦ `⊗-identityʳ ⟧ = ⊗-identity .proj₂ _
Eq⟦ `⅋-assoc ⟧ = ⅋-assoc _ _ _
Eq⟦ `⅋-comm ⟧ = ⅋-comm _ _
Eq⟦ `⅋-identityʳ ⟧ = Eq.trans (⅋-cong Eq.refl mix) (⅋-identity .proj₂ _)

Prfᵇ⟦_⟧ : ∀ {P Q} → P ⟶ᵇ Q → Fm⟦ Q ⟧ ≤ Fm⟦ P ⟧
Prfᵇ⟦ `axiom ⟧ = coev
Prfᵇ⟦ `switch ⟧ = linear-distrib
Prfᵇ⟦ `left ⟧ = x≤x∨y _ _
Prfᵇ⟦ `right ⟧ = y≤x∨y _ _
Prfᵇ⟦ `distrib ⟧ = ∧-⅋-distribʳ
Prfᵇ⟦ `tidy ⟧ = ∧-greatest refl refl
-- Prfᵇ⟦ `distrib-⊓ ⟧ = distrib-⊓
Prfᵇ⟦ `tidy-⊓ ⟧ = ⊓-monoidal-unit
Prfᵇ⟦ `medial-⊓ ⟧ = ⊓-⊔-interact
Prfᵇ⟦ `idem ⟧ = ⊔-idem

Prfˢ⟦_⟧ : ∀ {P Q} → P ⟶ Q → Fm⟦ Q ⟧ ≤ Fm⟦ P ⟧
Prfˢ⟦ `equiv x ⟧ = reflexive (Eq.sym Eq⟦ x ⟧)
Prfˢ⟦ `equiv⁻¹ x ⟧ = reflexive Eq⟦ x ⟧
Prfˢ⟦ `basic x ⟧ = Prfᵇ⟦ x ⟧
Prfˢ⟦ `⊗-left π ⟧ = ⊗-mono Prfˢ⟦ π ⟧ refl
Prfˢ⟦ `⊗-right π ⟧ = ⊗-mono refl Prfˢ⟦ π ⟧
Prfˢ⟦ `⅋-left π ⟧ = ⅋-mono Prfˢ⟦ π ⟧ refl
Prfˢ⟦ `⅋-right π ⟧ = ⅋-mono refl Prfˢ⟦ π ⟧
Prfˢ⟦ `&-left π ⟧ = ∧-mono Prfˢ⟦ π ⟧ refl
Prfˢ⟦ `&-right π ⟧ = ∧-mono refl Prfˢ⟦ π ⟧
Prfˢ⟦ `⊓-left π ⟧ = ⊓-mono Prfˢ⟦ π ⟧ refl
Prfˢ⟦ `⊓-right π ⟧ = ⊓-mono refl Prfˢ⟦ π ⟧

Prf*⟦_⟧ : ∀ {P Q} → P ⟶* Q → Fm⟦ Q ⟧ ≤ Fm⟦ P ⟧
Prf*⟦ stop ⟧ = refl
Prf*⟦ x step π ⟧ = trans Prf*⟦ π ⟧ Prfˢ⟦ x ⟧

Prf⟦_⟧ : ∀ {P} → ⊢ P → I ≤ Fm⟦ P ⟧
Prf⟦ π ⟧ = Prf*⟦ π ⟧
