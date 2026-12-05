{-# OPTIONS --postfix-projections --safe #-}

open import Level using (_⊔_; suc; Lift; lift; lower)
open import Data.Product using (proj₁; proj₂; _,_)
open import Relation.Binary using (Poset)
open import Algebra.Ordered.Structures using (IsCommutativePomonoid)
open import Function.EquiInhabited using (_↔_)
open import LL.Model using (LLModel)

module LL.Frame {a} (Atom : Set a) where

-- A frame is a commutative monoid. The pole is always the elements
-- less than the unit.

record LLFrame c ℓ₁ ℓ₂ : Set (a ⊔ suc (c ⊔ ℓ₁ ⊔ ℓ₂)) where
  field
    Carrier : Set c
    _≈_     : Carrier → Carrier → Set ℓ₁
    _≤_     : Carrier → Carrier → Set ℓ₂

  field
    _∙_     : Carrier → Carrier → Carrier
    ε       : Carrier

    isCommutativePomonoid : IsCommutativePomonoid _≈_ _≤_ _∙_ ε

  open IsCommutativePomonoid isCommutativePomonoid public

  poset : Poset c ℓ₁ ℓ₂
  poset = record { isPartialOrder = isPartialOrder }

  field
    atom    : Atom → Carrier

module _ {c} {ℓ₁} {ℓ₂} (F : LLFrame c ℓ₁ ℓ₂) where

  module F = LLFrame F

  open import Algebra.Ordered.Construction.LowerSet F.poset

  private
    module D = DayCommutative F.isCommutativePomonoid

  -- Pole : LowerSet
  -- Pole .ICarrier x = Lift c (x F.≤ F.ε)
  -- Pole .≤-closed x≤y (lift y≤ε) = lift (F.trans x≤y y≤ε)

  -- ε≈Pole : D.ε ≈ Pole
  -- ε≈Pole .proj₁ = mk-≤ (λ {x} z → z)
  -- ε≈Pole .proj₂ = mk-≤ (λ {x} z → z)

  open import Algebra.Ordered.Construction.DoubleNegation D.residuatedCommutativePomonoid D.ε
    renaming (η to η¬¬)

  module La = lattice ∧-isMeetSemilattice

  model : LLModel Atom (suc (c ⊔ ℓ₂)) (c ⊔ ℓ₂) (c ⊔ ℓ₂)
  model .LLModel.Carrier = Elt
  model .LLModel._≈_ = _≃_
  model .LLModel._≤_ = _⊑_
  model .LLModel._⊗_ = _⊗_
  model .LLModel.I = 𝟙
  model .LLModel.¬_ = ¬_
  model .LLModel.isStarAutonomous = isStarAutonomous
  model .LLModel.atom a = η¬¬ (η (F.atom a))
  model .LLModel.mix = mix (mk-≤ (λ {x} z → z) , mk-≤ (λ {x} z → z)) -- mix ε≈Pole
  model .LLModel._∧_ = La._∧_
  model. LLModel.∧-isMeet = La.∧-isMeetSemilattice
