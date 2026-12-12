{-# OPTIONS --postfix-projections --safe #-}

module QLL.Model {a} (Atom : Set a) where

open import Level using (suc) renaming (_⊔_ to _⊔ˡ_)
open import Algebra using (_DistributesOver_)
open import Data.Product using (_,_; proj₂)
open import Relation.Binary using (Rel; Monotonic₂)
open import Relation.Binary.Lattice using (IsMeetSemilattice; IsJoinSemilattice)
open import Algebra.Ordered using (IsStarAutonomous)
open import Algebra.Ordered.Consequences using (supremum∧residuated⇒distrib)
import Relation.Binary.Reasoning.PartialOrder as PosetReasoning

record LLModel c ℓ₁ ℓ₂ : Set (a ⊔ˡ suc (c ⊔ˡ ℓ₁ ⊔ˡ ℓ₂)) where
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

  field
    _⊓_ : Carrier → Carrier → Carrier
    ⊓-mono : Monotonic₂ _≤_ _≤_ _≤_ _⊓_
    ⊓-monoidal-mult : ∀ {w x y z} → ((w ⊓ x) ⊗ (y ⊓ z)) ≤ ((w ⊗ y) ⊓ (x ⊗ z))
    ⊓-monoidal-unit : I ≤ (I ⊓ I)
    ⊓-idem : ∀ {x} → x ≤ (x ⊓ x)
--    distrib-⊔ : ∀ {x y z} → (x ⊗ (y ⊔ z)) ≤ ((x ⊗ y) ⊔ (x ⊗ z))

  ⊓-cong : ∀ {x₁ x₂ y₁ y₂} → x₁ ≈ x₂ → y₁ ≈ y₂ → (x₁ ⊓ y₁) ≈ (x₂ ⊓ y₂)
  ⊓-cong x₁≈x₂ y₁≈y₂ =
    antisym
      (⊓-mono (reflexive x₁≈x₂) (reflexive y₁≈y₂))
      (⊓-mono (reflexive (Eq.sym x₁≈x₂)) (reflexive (Eq.sym y₁≈y₂)))

  _⊔_ : Carrier → Carrier → Carrier
  x ⊔ y = ¬ ((¬ x) ⊓ (¬ y))

  ⊔-mono : Monotonic₂ _≤_ _≤_ _≤_ _⊔_
  ⊔-mono {x} {y} {u} {v} x≤y u≤v = begin
      x ⊔ u
    ≡⟨⟩
      ¬ ((¬ x) ⊓ (¬ u))
    ≤⟨ ¬-mono (⊓-mono (¬-mono x≤y) (¬-mono u≤v)) ⟩
      ¬ ((¬ y) ⊓ (¬ v))
    ≡⟨⟩
      y ⊔ v
    ∎
    where open PosetReasoning poset

  ⊔-monoidal-mult : ∀ {w x y z} → ((w ⅋ y) ⊔ (x ⅋ z)) ≤ ((w ⊔ x) ⅋ (y ⊔ z))
  ⊔-monoidal-mult {w} {x} {y} {z} = ¬-mono (begin
      (¬ (¬ ((¬ w) ⊓ (¬ x)))) ⊗ (¬ (¬ ((¬ y) ⊓ (¬ z))))
    ≈⟨ ⊗-cong (¬-involutive _) (¬-involutive _) ⟩
      ((¬ w) ⊓ (¬ x)) ⊗ ((¬ y) ⊓ (¬ z))
    ≤⟨ ⊓-monoidal-mult ⟩
      ((¬ w) ⊗ (¬ y)) ⊓ ((¬ x) ⊗ (¬ z))
    ≈˘⟨ ⊓-cong (¬-involutive _) (¬-involutive _) ⟩
      (¬ (¬ ((¬ w) ⊗ (¬ y)))) ⊓ (¬ (¬ ((¬ x) ⊗ (¬ z))))
    ∎)
    where open PosetReasoning poset

  ⊓-⊔-interact : ∀ {w x y z} → ((w ⅋ x) ⊓ (y ⅋ z)) ≤ ((w ⊓ y) ⅋ (x ⊔ z))
  ⊓-⊔-interact {w} {x} {y} {z} = trans (*-aut (begin
      ((w ⅋ x) ⊓ (y ⅋ z)) ⊗ (¬ (x ⊔ z))
    ≈⟨ ⊗-cong Eq.refl (¬-involutive _) ⟩
      ((w ⅋ x) ⊓ (y ⅋ z)) ⊗ ((¬ x) ⊓ (¬ z))
    ≤⟨ ⊓-monoidal-mult ⟩
      ((w ⅋ x) ⊗ (¬ x)) ⊓ ((y ⅋ z) ⊗ (¬ z))
    ≤⟨ ⊓-mono linear-distribʳ linear-distribʳ ⟩
      ((x ⊗ (¬ x)) ⅋ w) ⊓ ((z ⊗ (¬ z)) ⅋ y)
    ≤⟨ ⊓-mono (⅋-mono ev refl) (⅋-mono ev refl) ⟩
      (⊥ ⅋ w) ⊓ (⊥ ⅋ y)
    ≈⟨ ⊓-cong (⅋-identityˡ _) (⅋-identityˡ _) ⟩
      w ⊓ y
    ≈˘⟨ ¬-involutive _ ⟩
      ¬ (¬ (w ⊓ y))
    ∎)) (reflexive (⅋-comm _ _))
    where open PosetReasoning poset

  ⊔-idem : ∀ {x} → (x ⊔ x) ≤ x
  ⊔-idem {x} = begin
      ¬ ((¬ x) ⊓ (¬ x))
    ≤⟨ ¬-mono ⊓-idem ⟩
      ¬ (¬ x)
    ≈⟨ ¬-involutive _ ⟩
      x
    ∎
    where open PosetReasoning poset

{-
  distrib-⊓ : ∀ {x y z} → ((x ⅋ y) ⊓ (x ⅋ z)) ≤ (x ⅋ (y ⊓ z))
  distrib-⊓ {x} {y} {z} = begin
      (x ⅋ y) ⊓ (x ⅋ z)
    ≡⟨⟩
      ¬ ((¬ (x ⅋ y)) ⊔ (¬ (x ⅋ z)))
    ≤⟨ ¬-mono (⊔-mono (reflexive (Eq.sym (¬-involutive _))) (reflexive (Eq.sym (¬-involutive _)))) ⟩
      ¬ (((¬ x) ⊗ (¬ y)) ⊔ ((¬ x) ⊗ (¬ z)))
    ≤⟨ ¬-mono distrib-⊔ ⟩
      ¬ ((¬ x) ⊗ ((¬ y) ⊔ (¬ z)))
    ≤⟨ ¬-mono (⊗-mono refl (reflexive (¬-involutive _))) ⟩
      ¬ ((¬ x) ⊗ (¬ ¬ ((¬ y) ⊔ (¬ z))))
    ≡⟨⟩
      x ⅋ (y ⊓ z)
    ∎
    where open PosetReasoning poset
-}

  -- tidy-⊓ : I ≤ (I ⊓ I)
  -- tidy-⊓ = begin
  --     I
  --   ≈⟨ mix ⟩
  --     ¬ I
  --   ≤⟨ ¬-mono tidy-⊔ ⟩
  --     ¬ (I ⊔ I)
  --   ≤⟨ ¬-mono (⊔-mono (reflexive (Eq.sym mix)) (reflexive (Eq.sym mix))) ⟩
  --     I ⊓ I
  --   ∎
  --   where open PosetReasoning poset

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
