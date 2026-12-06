{-# OPTIONS --postfix-projections --safe #-}

module LL.DeepInference.Completeness {a} (Atom : Set a) where

open import Level using (suc; _⊔_; lift; lower)
open import Data.Product using (proj₁; proj₂; _,_; ∃-syntax; _×_)
import Relation.Binary.Reasoning.PartialOrder as PosetReasoning

open import LL.Formula Atom
open import LL.DeepInference Atom
open import LL.Model Atom
open import LL.Frame Atom
open import LL.DeepInference.SyntacticFrame Atom

_⊧_ : LLFrame a a a → formula → Set a
ℱ ⊧ Γ = ℳ.I ℳ.≤ Fm⟦ Γ ⟧
  where ℳ = model ℱ
        open import LL.DeepInference.Interpretation Atom ℳ

⊧_ : formula → Set (suc a)
⊧ Γ = ∀ ℱ → ℱ ⊧ Γ

soundness : ∀ {Γ} → ⊢ Γ → ⊧ Γ
soundness π ℱ = Prf⟦ π ⟧
  where ℳ = model ℱ
        open import LL.DeepInference.Interpretation Atom ℳ

module _ where

  module SF = LLFrame syntacticFrame

  import Algebra.Ordered.Construction.LowerSet SF.poset as L
  module D = L.DayCommutative SF.isCommutativePomonoid
  open import Algebra.Ordered.Construction.DoubleNegation D.residuatedCommutativePomonoid D.ε
    renaming (η to η¬¬; η-mono to η¬¬-mono)

  ℳ : LLModel (suc a) a a
  ℳ = model syntacticFrame

  open import LL.DeepInference.Interpretation Atom ℳ

  open Elt
  open _⊑_
  open L._≤_
  open L.LowerSet

  ⟘ : L.LowerSet
  ⟘ = D.ε

  axiom : ∀ {α} → L.η (`- α) L.≤ (L.η (`+ α) D.⊸ ⟘)
  axiom {α} = D.⊸-residual-to (begin
      L.η (`+ α) D.∙ L.η (`- α)
    ≤⟨ D.η-preserve-∙⁻¹ ⟩
      L.η (`+ α `⅋ `- α)
    ≤⟨ L.η-mono (`basic `axiom step _⟶*_.stop) ⟩
      ⟘
    ∎)
    where open PosetReasoning L.≤-poset

  pair : ∀ P Q → (L.η P D.⊸ ⟘) D.∙ (L.η Q D.⊸ ⟘) L.≤ (L.η (P `⊗ Q) D.⊸ ⟘)
  pair P Q .*≤* {R} (R₁ , R₂ , ϕ , ψ₁ , ψ₂) {R'} (lift R'⟶P⊗Q) .lower =
     begin
       R `⅋ R'
     ≤⟨ ⅋-mono ϕ R'⟶P⊗Q ⟩
       (R₁ `⅋ R₂) `⅋ (P `⊗ Q)
     ≈⟨ ⅋-comm _ _ ⟩
       (P `⊗ Q) `⅋ (R₁ `⅋ R₂)
     ≤⟨ ⅋-right (`equiv `⅋-comm step _⟶*_.stop) ⟩
       (P `⊗ Q) `⅋ (R₂ `⅋ R₁)
     ≤⟨ `equiv⁻¹ `⅋-assoc step _⟶*_.stop ⟩
       ((P `⊗ Q) `⅋ R₂) `⅋ R₁
     ≤⟨ `⅋-left (`basic `switch) step _⟶*_.stop ⟩
       (P `⊗ (Q `⅋ R₂)) `⅋ R₁
     ≤⟨ `⅋-left (`equiv `⊗-comm) step _⟶*_.stop ⟩
       ((Q `⅋ R₂) `⊗ P) `⅋ R₁
     ≤⟨ `basic `switch step _⟶*_.stop ⟩
       (Q `⅋ R₂) `⊗ (P `⅋ R₁)
     ≤⟨ `⊗-mono (`equiv `⅋-comm step _⟶*_.stop) (`equiv `⅋-comm step _⟶*_.stop) ⟩
       (R₂ `⅋ Q) `⊗ (R₁ `⅋ P)
     ≤⟨ `⊗-mono (ψ₂ (lift _⟶*_.stop) .lower) (ψ₁ (lift _⟶*_.stop) .lower) ⟩
       `I `⊗ `I
     ≤⟨ `equiv `⊗-identityʳ step _⟶*_.stop ⟩
       `I
     ∎
     where open PosetReasoning ≤-poset

  case-analysis : ∀ {P Q} → (η¬¬ (L.η P D.⊸ ⟘)) ℳ.∧ (η¬¬ (L.η Q D.⊸ ⟘))
                            ⊑ η¬¬ (L.η (P `& Q) D.⊸ ⟘)
  case-analysis {P} {Q} .*⊑* .*≤* {R₁} (P-prf , Q-prf) {R₂} y .lower =
    ≤-trans (≤-reflexive (⅋-comm _ _))
    (y (λ π → lift (≤-trans (⅋-right (π .lower))
                   (≤-trans (`basic `distrib step stop)
                   (≤-trans (&-mono
                     (P-prf (λ {y = y₂} z → lift (`equiv `⅋-comm step z (lift stop) .lower)) .lower)
                     (Q-prf (λ {y = y₂} z → lift (`equiv `⅋-comm step z (lift stop) .lower)) .lower))
                            (`basic `tidy step stop))))) .lower)

  reify : ∀ P → Fm⟦ P ⟧ ⊑ ¬ η¬¬ (L.η P)
  reify (`+ α) = begin
      Fm⟦ `+ α ⟧ ≡⟨⟩
      η¬¬ (L.η (`- α)) ≤⟨ η¬¬-mono axiom ⟩
      η¬¬ (L.η (`+ α) D.⊸ ⟘) ≤⟨ η-¬⁻¹ ⟩
      ¬ η¬¬ (L.η (`+ α)) ∎
    where open PosetReasoning ⊑-poset
  reify (`- α) = ⊑-refl
  reify `I = begin
      Fm⟦ `I ⟧
    ≡⟨⟩
      𝟙
    ≈⟨ mix L.Eq.refl ⟩
      ¬ 𝟙
    ≤⟨ ¬-mono (⊑-reflexive η-preserve-ε) ⟩
      ¬ η¬¬ (L.η `I)
    ∎
    where open PosetReasoning ⊑-poset
  reify (P `⊗ Q) = begin
      Fm⟦ P `⊗ Q ⟧
    ≡⟨⟩
      Fm⟦ P ⟧ ⊗ Fm⟦ Q ⟧
    ≤⟨ ⊗-mono (reify P) (reify Q) ⟩
      (¬ η¬¬ (L.η P)) ⊗ (¬ η¬¬ (L.η Q))
    ≤⟨ ⊗-mono η-¬ η-¬ ⟩
      η¬¬ (L.η P D.⊸ ⟘) ⊗ η¬¬ (L.η Q D.⊸ ⟘)
    ≈˘⟨ η-preserve-∙ ⟩
      η¬¬ ((L.η P D.⊸ ⟘) D.∙ (L.η Q D.⊸ ⟘))
    ≤⟨ η¬¬-mono (pair P Q) ⟩
      η¬¬ (L.η (P `⊗ Q) D.⊸ ⟘)
    ≤⟨ η-¬⁻¹ ⟩
      ¬ η¬¬ (L.η (P `⊗ Q))
    ∎
    where open PosetReasoning ⊑-poset
  reify (P `⅋ Q) = begin
      Fm⟦ P `⅋ Q ⟧
    ≡⟨⟩
      ¬ ((¬ Fm⟦ P ⟧) ⊗ (¬ Fm⟦ Q ⟧))
    ≤⟨ ¬-mono (⊗-mono (¬-mono (reify P)) (¬-mono (reify Q))) ⟩
      ¬ ((¬ ¬ η¬¬ (L.η P)) ⊗ (¬ ¬ η¬¬ (L.η Q)))
    ≤⟨ ¬-mono (⊗-mono (⊑-reflexive (≃-sym (¬-involutive _))) (⊑-reflexive (≃-sym (¬-involutive _)))) ⟩
      ¬ (η¬¬ (L.η P) ⊗ η¬¬ (L.η Q))
    ≤⟨ ¬-mono (⊑-reflexive η-preserve-∙) ⟩
      ¬ (η¬¬ (L.η P D.∙ L.η Q))
    ≤⟨ ¬-mono (η¬¬-mono D.η-preserve-∙) ⟩
      ¬ η¬¬ (L.η (P `⅋ Q))
    ∎
    where open PosetReasoning ⊑-poset
  reify (P `⊕ Q) = begin
      Fm⟦ P `⊕ Q ⟧
    ≡⟨⟩
      Fm⟦ P ⟧ ℳ.∨ Fm⟦ Q ⟧
    ≤⟨ ℳ.∨-mono (reify P) (reify Q) ⟩
      (¬ η¬¬ (L.η P)) ℳ.∨ (¬ η¬¬ (L.η Q))
    ≤⟨ ¬-mono (ℳ.∧-mono (⊑-reflexive (≃-sym (¬-involutive _))) (⊑-reflexive (≃-sym (¬-involutive _)))) ⟩
      ¬ ((η¬¬ (L.η P)) ℳ.∧ (η¬¬ (L.η Q)))
    ≤⟨ ¬-mono (ℳ.∧-greatest
                (η¬¬-mono (L.η-mono (`basic `left step _⟶*_.stop)))
                (η¬¬-mono (L.η-mono (`basic `right step _⟶*_.stop)))) ⟩
      ¬ η¬¬ (L.η (P `⊕ Q))
    ∎
    where open PosetReasoning ⊑-poset
  reify (P `& Q) = begin
      Fm⟦ P `& Q ⟧
    ≡⟨⟩
      Fm⟦ P ⟧ ℳ.∧ Fm⟦ Q ⟧
    ≤⟨ ℳ.∧-mono (reify P) (reify Q) ⟩
      (¬ η¬¬ (L.η P)) ℳ.∧ (¬ η¬¬ (L.η Q))
    ≤⟨ ℳ.∧-mono η-¬ η-¬ ⟩
      (η¬¬ (L.η P D.⊸ ⟘)) ℳ.∧ (η¬¬ (L.η Q D.⊸ ⟘))
    ≤⟨ case-analysis ⟩
      η¬¬ (L.η (P `& Q) D.⊸ ⟘)
    ≤⟨ η-¬⁻¹ ⟩
      ¬ η¬¬ (L.η (P `& Q))
    ∎
    where open PosetReasoning ⊑-poset

  completeness : ∀ {P} → ⊧ P → ⊢ P
  completeness {P} σ =
    ≤-trans (`equiv⁻¹ `⅋-identityʳ step `equiv⁻¹ `⅋-comm step stop)
      (reify P .*⊑* .*≤* (σ syntacticFrame .*⊑* .*≤* {`I} (λ {y} z → lift (`equiv `⅋-comm step z (lift stop) .lower)))
        (λ {y} z → lift (`equiv `⅋-comm step z (lift stop) .lower)) .lower)
