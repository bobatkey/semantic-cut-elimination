{-# OPTIONS --postfix-projections --safe #-}

module QLL.DeepInference {a} (Atom : Set a) where

open import QLL.Formula Atom

infix 5 _⟶ᵇ_ _⟶_ _≃_

-- Structural Equivalences
data _≃_ : formula → formula → Set a where
  `⊗-comm      : ∀ {P Q}   → P `⊗ Q ≃ Q `⊗ P
  `⊗-identityʳ : ∀ {P}     → P `⊗ `I ≃ P
  `⅋-assoc     : ∀ {P Q R} → (P `⅋ Q) `⅋ R ≃ P `⅋ (Q `⅋ R)
  `⅋-comm      : ∀ {P Q}   → P `⅋ Q ≃ Q `⅋ P
  `⅋-identityʳ : ∀ {P}     → P `⅋ `I ≃ P

-- Basic proof steps
data _⟶ᵇ_ : formula → formula → Set a where
  `axiom   : ∀ {a : Atom} →
               `+ a `⅋ `- a ⟶ᵇ `I
  `switch  : ∀ {P Q R} →
               (P `⊗ Q) `⅋ R ⟶ᵇ P `⊗ (Q `⅋ R)
  `left    : ∀ {P Q} →
               (P `⊕ Q) ⟶ᵇ P
  `right   : ∀ {P Q} →
               (P `⊕ Q) ⟶ᵇ Q
  `distrib : ∀ {P Q R} →
               P `⅋ (Q `& R) ⟶ᵇ (P `⅋ Q) `& (P `⅋ R)
  `tidy    : `I `& `I ⟶ᵇ `I

  -- `distrib-⊓ : ∀ {P Q R} →
  --               (P `⅋ (Q `⊓ R)) ⟶ᵇ ((P `⅋ Q) `⊓ (P `⅋ R))
  `tidy-⊓    : `I `⊓ `I ⟶ᵇ `I

  `medial-⊓  : ∀ {P Q R S} →
                (P `⊓ Q) `⅋ (R `⊔ S) ⟶ᵇ (P `⅋ R) `⊓ (Q `⅋ S)
  `idem      : ∀ {P} →
                P ⟶ᵇ (P `⊔ P)

-- Contextualised proof steps
data _⟶_ : formula → formula → Set a where
  `equiv   : ∀ {P Q} →
            P ≃ Q →
            P ⟶ Q
  `equiv⁻¹ : ∀ {P Q} →
            P ≃ Q →
            Q ⟶ P
  `basic   : ∀ {P Q} →
            P ⟶ᵇ Q →
            P ⟶ Q
  `⊗-left  : ∀ {P Q R} →
            P ⟶ Q →
            P `⊗ R ⟶ Q `⊗ R
  `⊗-right : ∀ {P Q R} →
            P ⟶ Q →
            R `⊗ P ⟶ R `⊗ Q
  `⅋-left  : ∀ {P Q R} →
            P ⟶ Q →
            P `⅋ R ⟶ Q `⅋ R
  `⅋-right : ∀ {P Q R} →
            P ⟶ Q →
            R `⅋ P ⟶ R `⅋ Q
  `&-left  : ∀ {P Q R} →
            P ⟶ Q →
            P `& R ⟶ Q `& R
  `&-right : ∀ {P Q R} →
            P ⟶ Q →
            R `& P ⟶ R `& Q
  `⊓-left  : ∀ {P Q R} →
            P ⟶ Q →
            P `⊓ R ⟶ Q `⊓ R
  `⊓-right : ∀ {P Q R} →
            P ⟶ Q →
            R `⊓ P ⟶ R `⊓ Q

infixr 3 _step_

data _⟶*_ : formula → formula → Set a where
  stop : ∀ {P} → P ⟶* P
  _step_ : ∀ {P Q R} → P ⟶ Q → Q ⟶* R → P ⟶* R

⊢_ : formula → Set a
⊢_ P = P ⟶* `I

infix 5 ⊢_

-- Sub additive properties
sub-⊕ : ∀ {α β} → ⊢ (`+ α `⊔ `+ β) `⊸ (`+ α `⊕ `+ β)
sub-⊕ {α} {β} =
  `⅋-right (`basic `idem) step
  `basic `medial-⊓ step
  `⊓-left (`⅋-right (`basic `left)) step
  `⊓-right (`⅋-right (`basic `right)) step
  `⊓-left (`equiv `⅋-comm) step
  `⊓-right (`equiv `⅋-comm) step
  `⊓-left (`basic `axiom) step
  `⊓-right (`basic `axiom) step
  `basic `tidy-⊓ step
  stop

monoidal-unit :
         ⊢ `I `⊸ `I `⊓ `I
monoidal-unit =
  `⅋-right (`basic `tidy-⊓) step
  `equiv `⅋-identityʳ step
  stop

monoidal : ∀ {α β γ δ} →
         ⊢ (`+ α `⊓ `+ β) `⊗ (`+ γ `⊓ `+ δ) `⊸ ((`+ α `⊗ `+ γ) `⊓ (`+ β `⊗ `+ δ))
monoidal =
  `equiv `⅋-assoc step
  `⅋-right (`equiv `⅋-comm) step
  `⅋-right (`basic `medial-⊓) step
  `equiv `⅋-comm step
  `basic `medial-⊓ step
  `⊓-left (`⅋-left (`basic `switch)) step
  `⊓-left (`⅋-left (`⊗-right (`basic `axiom))) step
  `⊓-left (`⅋-left (`equiv `⊗-identityʳ)) step
  `⊓-left (`basic `axiom) step
  `⊓-right (`⅋-left (`basic `switch)) step
  `⊓-right (`⅋-left (`⊗-right (`basic `axiom))) step
  `⊓-right (`⅋-left (`equiv `⊗-identityʳ)) step
  `⊓-right (`basic `axiom) step
  `basic `tidy-⊓ step
  stop

--  Don't think this is true?
-- between : ∀ {α β} → ⊢ (`+ α `⊓ `+ β) `⊸ (`+ α `⊔ `+ β)
-- between = {!!}
