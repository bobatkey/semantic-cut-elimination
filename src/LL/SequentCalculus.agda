{-# OPTIONS --postfix-projections --safe #-}

module LL.SequentCalculus {a} (Atom : Set a) where

open import LL.Formula Atom

-- sequents as trees, treequents
data sequent : Set a where
  ε : sequent
  _,_ : sequent → sequent → sequent
  [_] : formula → sequent

infix 4 ⊢_
infix 5 _≃_

data _≃_ : sequent → sequent → Set a where
  `assoc   : ∀ {Γ₁ Γ₂ Γ₃} → (Γ₁ , Γ₂) , Γ₃ ≃ Γ₁ , (Γ₂ , Γ₃)
  `assoc⁻¹ : ∀ {Γ₁ Γ₂ Γ₃} → Γ₁ , (Γ₂ , Γ₃) ≃ (Γ₁ , Γ₂) , Γ₃
  `swap    : ∀ {Γ₁ Γ₂}    → Γ₁ , Γ₂ ≃ Γ₂ , Γ₁
  `lunit   : ∀ {Γ}        → ε , Γ ≃ Γ
  `lunit⁻¹ : ∀ {Γ}        → Γ ≃ ε , Γ
  `runit   : ∀ {Γ}        → Γ , ε ≃ Γ
  `runit⁻¹ : ∀ {Γ}        → Γ ≃ Γ , ε
  `inl     : ∀ {Γ₁ Γ₂ Δ}  → Γ₁ ≃ Γ₂ → Γ₁ , Δ ≃ Γ₂ , Δ
  `inr     : ∀ {Γ₁ Γ₂ Δ}  → Γ₁ ≃ Γ₂ → Δ , Γ₁ ≃ Δ , Γ₂

data ⊢_ : sequent → Set a where
  `axiom  : ∀ {a} → ⊢ [ `+ a ] , [ `- a ]
  `struct : ∀ {Γ Δ} → ⊢ Γ → Γ ≃ Δ → ⊢ Δ
  `mix0   : ⊢ ε
  `mix    : ∀ {Γ Δ} → ⊢ Γ → ⊢ Δ → ⊢ Γ , Δ
  `I-rule : ∀ {Γ} → ⊢ Γ → ⊢ Γ , [ `I ]
  `⊗-rule : ∀ {Γ Δ P Q} → ⊢ Γ , [ P ] → ⊢ Δ , [ Q ] → ⊢ (Γ , Δ) , [ P `⊗ Q ]
  `⅋-rule : ∀ {Γ P Q} → ⊢ Γ , ([ P ] , [ Q ]) → ⊢ Γ , [ P `⅋ Q ]
  `⊕-rule1 : ∀ {Γ P Q} → ⊢ Γ , [ P ] → ⊢ Γ , [ P `⊕ Q ]
  `⊕-rule2 : ∀ {Γ P Q} → ⊢ Γ , [ Q ] → ⊢ Γ , [ P `⊕ Q ]
  `&-rule  : ∀ {Γ P Q} → ⊢ Γ , [ P ] → ⊢ Γ , [ Q ] → ⊢ Γ , [ P `& Q ]
