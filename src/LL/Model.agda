{-# OPTIONS --postfix-projections --safe #-}

module LL.Model {a} (Atom : Set a) where

open import Level using (suc; _⊔_)
open import Relation.Binary using (Rel)
open import Algebra.Ordered using (IsStarAutonomous)

record LLModel c ℓ₁ ℓ₂ : Set (a ⊔ suc (c ⊔ ℓ₁ ⊔ ℓ₂)) where
  field
    Carrier : Set c
    _≈_     : Rel Carrier ℓ₁
    _≤_     : Rel Carrier ℓ₂

    _⊗_ : Carrier → Carrier → Carrier
    I   : Carrier
    ¬_  : Carrier → Carrier

    isStarAutonomous : IsStarAutonomous _≈_ _≤_ _⊗_ I ¬_

  open IsStarAutonomous isStarAutonomous public

  field
    atom : Atom → Carrier
    mix  : I ≈ (¬ I)
