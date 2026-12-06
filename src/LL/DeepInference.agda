{-# OPTIONS --postfix-projections --safe #-}

module LL.DeepInference {a} (Atom : Set a) where

open import LL.Formula Atom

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
               (P `⅋ (Q `& R)) ⟶ᵇ ((P `⅋ Q) `& (P `⅋ R))
  `tidy    : `I `& `I ⟶ᵇ `I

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

infixr 3 _step_

data _⟶*_ : formula → formula → Set a where
  stop : ∀ {P} → P ⟶* P
  _step_ : ∀ {P Q R} → P ⟶ Q → Q ⟶* R → P ⟶* R

⊢_ : formula → Set a
⊢_ P = P ⟶* `I
