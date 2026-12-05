{-# OPTIONS --postfix-projections --safe #-}

module LL.Model {a} (Atom : Set a) where

open import Level using (suc; _⊔_)
open import Algebra using (_DistributesOver_)
open import Data.Product using (_,_; proj₂)
open import Relation.Binary using (Rel)
open import Relation.Binary.Lattice using (IsMeetSemilattice; IsJoinSemilattice)
open import Algebra.Ordered using (IsStarAutonomous)
open import Algebra.Ordered.Consequences using (supremum∧residuated⇒distrib)
import Relation.Binary.Reasoning.PartialOrder as PosetReasoning

record LLModel c ℓ₁ ℓ₂ : Set (a ⊔ suc (c ⊔ ℓ₁ ⊔ ℓ₂)) where
  field
    Carrier : Set c
    _≈_     : Rel Carrier ℓ₁
    _≤_     : Rel Carrier ℓ₂

    _⊗_ : Carrier → Carrier → Carrier
    I   : Carrier
    ¬_  : Carrier → Carrier

    _∧_ : Carrier → Carrier → Carrier

    isStarAutonomous : IsStarAutonomous _≈_ _≤_ _⊗_ I ¬_
    ∧-isMeet         : IsMeetSemilattice _≈_ _≤_ _∧_

  open IsStarAutonomous isStarAutonomous public

  field
    atom : Atom → Carrier
    mix  : I ≈ (¬ I)

  open IsMeetSemilattice ∧-isMeet public
    using ( infimum; x∧y≤x; x∧y≤y; ∧-greatest )

  ∧-mono : ∀ {x₁ y₁ x₂ y₂} → x₁ ≤ x₂ → y₁ ≤ y₂ → (x₁ ∧ y₁) ≤ (x₂ ∧ y₂)
  ∧-mono x₁≤x₂ y₁≤y₂ = ∧-greatest (trans (x∧y≤x _ _) x₁≤x₂) (trans (x∧y≤y _ _) y₁≤y₂)

  _∨_ : Carrier → Carrier → Carrier
  x ∨ y = ¬ ((¬ x) ∧ (¬ y))

  x≤x∨y : ∀ x y → x ≤ (x ∨ y)
  x≤x∨y x y = begin
      x       ≈˘⟨ ¬-involutive _ ⟩
      ¬ ¬ x   ≤⟨ ¬-mono (x∧y≤x _ _) ⟩
      x ∨ y   ∎
    where open PosetReasoning poset

  y≤x∨y : ∀ x y → y ≤ (x ∨ y)
  y≤x∨y x y = begin
      y       ≈˘⟨ ¬-involutive _ ⟩
      ¬ ¬ y   ≤⟨ ¬-mono (x∧y≤y _ _) ⟩
      x ∨ y   ∎
    where open PosetReasoning poset

  ∨-least : ∀ {x y z} → x ≤ z → y ≤ z → (x ∨ y) ≤ z
  ∨-least {x} {y} {z} x≤z y≤z = begin
      x ∨ y               ≡⟨⟩
      ¬ ((¬ x) ∧ (¬ y))   ≤⟨ ¬-mono (∧-greatest (¬-mono x≤z) (¬-mono y≤z)) ⟩
      ¬ ¬ z               ≈⟨ ¬-involutive z ⟩
      z                   ∎
    where open PosetReasoning poset

  ∨-mono : ∀ {x₁ y₁ x₂ y₂} → x₁ ≤ x₂ → y₁ ≤ y₂ → (x₁ ∨ y₁) ≤ (x₂ ∨ y₂)
  ∨-mono x₁≤x₂ y₁≤y₂ = ∨-least (trans x₁≤x₂ (x≤x∨y _ _)) (trans y₁≤y₂ (y≤x∨y _ _))

  ∨-isJoinSemilattice : IsJoinSemilattice _≈_ _≤_ _∨_
  ∨-isJoinSemilattice = record
    { isPartialOrder = isPartialOrder
    ; supremum       = λ x y → x≤x∨y _ _ , y≤x∨y _ _ , λ z → ∨-least
    }

  open IsJoinSemilattice ∨-isJoinSemilattice using (supremum)

  ⊕-⊗-distrib : _DistributesOver_ _≤_ _⊗_ _∨_
  ⊕-⊗-distrib =
    supremum∧residuated⇒distrib isPreorder supremum ⊗-⊸-residuated

  ∧-⅋-distrib : ∀ {x y z} → ((x ⅋ z) ∧ (y ⅋ z)) ≤ ((x ∧ y) ⅋ z)
  ∧-⅋-distrib {x} {y} {z} = begin
      (x ⅋ z) ∧ (y ⅋ z)
    ≈˘⟨ ¬-involutive _ ⟩
      ¬ ¬ ((x ⅋ z) ∧ (y ⅋ z))
    ≤⟨ ¬-mono (⊕-⊗-distrib .proj₂ _ _ _) ⟩
      ¬ (((¬ x) ∨ (¬ y)) ⊗ (¬ z))
    ≤⟨ ¬-mono (⊗-mono (¬-mono (∧-mono (reflexive (¬-involutive _)) (reflexive (¬-involutive _)))) refl) ⟩
      ¬ ((¬ (x ∧ y)) ⊗ (¬ z))
    ≡⟨⟩
      (x ∧ y) ⅋ z
    ∎
    where open PosetReasoning poset

  ∧-⅋-distribʳ : ∀ {x y z} → ((x ⅋ y) ∧ (x ⅋ z)) ≤ (x ⅋ (y ∧ z))
  ∧-⅋-distribʳ {x} {y} {z} = begin
      (x ⅋ y) ∧ (x ⅋ z)
    ≤⟨ ∧-mono (reflexive (⅋-comm _ _)) (reflexive (⅋-comm _ _)) ⟩
      (y ⅋ x) ∧ (z ⅋ x)
    ≤⟨ ∧-⅋-distrib ⟩
      (y ∧ z) ⅋ x
    ≈⟨ ⅋-comm _ _ ⟩
      x ⅋ (y ∧ z)
    ∎
    where open PosetReasoning poset
