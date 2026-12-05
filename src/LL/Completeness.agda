{-# OPTIONS --postfix-projections --safe #-}

module LL.Completeness {a} (Atom : Set a) where

open import Level using (suc; _⊔_; lift; lower)
open import Data.Product using (proj₁; proj₂; _,_; ∃-syntax; _×_)
import Relation.Binary.Reasoning.PartialOrder as PosetReasoning

open import LL.Formula Atom
open import LL.SequentCalculus Atom
open import LL.Model Atom
open import LL.Frame Atom
open import LL.SyntacticFrame Atom

_⊧_ : LLFrame a a a → sequent → Set a
ℱ ⊧ Γ = ℳ.I ℳ.≤ Sq⟦ Γ ⟧
  where ℳ = model ℱ
        open import LL.Interpretation Atom ℳ

⊧_ : sequent → Set (suc a)
⊧ Γ = ∀ ℱ → ℱ ⊧ Γ

soundness : ∀ {Γ} → ⊢ Γ → ⊧ Γ
soundness π ℱ = Prf⟦ π ⟧
  where ℳ = model ℱ
        open import LL.Interpretation Atom ℳ

module _ where

  module SF = LLFrame syntacticFrame

  import Algebra.Ordered.Construction.LowerSet SF.poset as L
  module D = L.DayCommutative SF.isCommutativePomonoid
  open import Algebra.Ordered.Construction.DoubleNegation D.residuatedCommutativePomonoid D.ε
    renaming (η to η¬¬; η-mono to η¬¬-mono)

  ℳ : LLModel (suc a) a a
  ℳ = model syntacticFrame

  open import LL.Interpretation Atom ℳ

  open Elt
  open _⊑_
  open L._≤_
  open L.LowerSet

  ⟘ : L.LowerSet
  ⟘ = D.ε

  axiom : ∀ {α} → L.η [ `- α ] L.≤ (L.η [ `+ α ] D.⊸ ⟘)
  axiom {α} = D.⊸-residual-to (begin
      L.η [ `+ α ] D.∙ L.η [ `- α ]
    ≤⟨ D.η-preserve-∙⁻¹ ⟩
      L.η ([ `+ α ] , [ `- α ])
    ≤⟨ L.η-mono (λ π → `mix `axiom (`struct π `lunit)) ⟩
      ⟘
    ∎)
    where open PosetReasoning L.≤-poset

  -- FIXME: URRGH!
  pair : ∀ P Q → (L.η [ P ] D.⊸ ⟘) D.∙ (L.η [ Q ] D.⊸ ⟘) L.≤ (L.η [ P `⊗ Q ] D.⊸ ⟘)
  pair P Q = D.⊸-residual-to (begin
      L.η [ P `⊗ Q ] D.∙ ((L.η [ P ] D.⊸ ⟘) D.∙ (L.η [ Q ] D.⊸ ⟘))
    ≤⟨ L.mk-≤ (λ { {Γ} (Γ₁ , Γ₂ , ϕ , ψ₁ , Δ₁ , Δ₂ , ψ₂ , χ₁ , χ₂) .lower π →
        ϕ (`struct (ψ₁ .lower (`struct (`struct (`struct (ψ₂ (`struct (`struct (`struct (`⊗-rule (`struct (χ₁ (lift ≤-refl) .lower (`struct `mix0 `lunit⁻¹)) `runit) (`struct (`struct (`struct (χ₂ (lift ≤-refl) .lower π) `assoc) (`inr `swap)) `assoc⁻¹)) (`inl `assoc⁻¹)) `assoc) (`inr `swap))) `assoc⁻¹) (`inl `swap)) `assoc)) `assoc⁻¹) }) ⟩
      ⟘
    ∎)
    where open PosetReasoning L.≤-poset

  project₁ : ∀ {P Q} → [ P `⊕ Q ] ≤ [ P ]
  project₁ π = `struct (`⊕-rule1 (`struct π `swap)) `swap

  project₂ : ∀ {P Q} → [ P `⊕ Q ] ≤ [ Q ]
  project₂ π = `struct (`⊕-rule2 (`struct π `swap)) `swap

  case-analysis : ∀ {P Q} → (η¬¬ (L.η [ P ] D.⊸ ⟘)) ℳ.∧ (η¬¬ (L.η [ Q ] D.⊸ ⟘))
                            ⊑ η¬¬ (L.η [ P `& Q ] D.⊸ ⟘)
  case-analysis .*⊑* .*≤* {Γ} (P-prf , Q-prf) {Δ} y .lower π =
    `struct
      (y (λ {Δ'} z → lift λ π' →
            `struct
              (`struct
                (z .lower
                  (`struct (`&-rule
                    (`struct (`struct (`struct (P-prf (λ w → lift λ π'' → `struct (w (lift ≤-refl) .lower π'') (`inl `swap)) .lower π') `assoc) (`inr `swap)) `assoc⁻¹)
                    (`struct (`struct (`struct (Q-prf (λ w → lift λ π'' → `struct (w (lift ≤-refl) .lower π'') (`inl `swap)) .lower π') `assoc) (`inr `swap)) `assoc⁻¹))
                    `swap))
                `assoc⁻¹)
              (`inl `swap))
         .lower π)
      (`inl `swap)

  reifyFm : ∀ P → Fm⟦ P ⟧ ⊑ ¬ η¬¬ (L.η [ P ])
  reifyFm (`+ α) = begin
      Fm⟦ `+ α ⟧                   ≡⟨⟩
      η¬¬ (L.η [ `- α ])           ≤⟨ η¬¬-mono axiom ⟩
      η¬¬ (L.η [ `+ α ] D.⊸ ⟘)    ≤⟨ η-¬⁻¹ ⟩
      ¬ η¬¬ (L.η [ `+ α ])         ∎
    where open PosetReasoning ⊑-poset
  reifyFm (`- α) = ⊑-refl
  reifyFm `I = begin
      Fm⟦ `I ⟧
    ≡⟨⟩
      𝟙
    ≈⟨ mix L.Eq.refl ⟩
      ¬ 𝟙
    ≤⟨ ¬-mono (⊑-reflexive η-preserve-ε) ⟩
      ¬ η¬¬ (L.η ε)
    ≤⟨ ¬-mono (η¬¬-mono (L.η-mono (λ {Δ} z → `struct (`I-rule (`struct z `lunit)) `swap))) ⟩
      ¬ η¬¬ (L.η [ `I ])
    ∎
    where open PosetReasoning ⊑-poset
  reifyFm (P `⊗ Q) = begin
      Fm⟦ P `⊗ Q ⟧
    ≡⟨⟩
      Fm⟦ P ⟧ ⊗ Fm⟦ Q ⟧
    ≤⟨ ⊗-mono (reifyFm P) (reifyFm Q) ⟩
      (¬ η¬¬ (L.η [ P ])) ⊗ (¬ η¬¬ (L.η [ Q ]))
    ≤⟨ ⊗-mono η-¬ η-¬ ⟩
      η¬¬ (L.η [ P ] D.⊸ ⟘) ⊗ η¬¬ (L.η [ Q ] D.⊸ ⟘)
    ≈˘⟨ η-preserve-∙ ⟩
      η¬¬ ((L.η [ P ] D.⊸ ⟘) D.∙ (L.η [ Q ] D.⊸ ⟘))
    ≤⟨ η¬¬-mono (pair P Q) ⟩
      η¬¬ (L.η [ P `⊗ Q ] D.⊸ ⟘)
    ≤⟨ η-¬⁻¹ ⟩
      ¬ η¬¬ (L.η [ P `⊗ Q ])
    ∎
    where open PosetReasoning ⊑-poset
  reifyFm (P `⅋ Q) = begin
      Fm⟦ P `⅋ Q ⟧
    ≡⟨⟩
      ¬ ((¬ Fm⟦ P ⟧) ⊗ (¬ Fm⟦ Q ⟧))
    ≤⟨ ¬-mono (⊗-mono (¬-mono (reifyFm P)) (¬-mono (reifyFm Q))) ⟩
      ¬ ((¬ ¬ η¬¬ (L.η [ P ])) ⊗ (¬ ¬ η¬¬ (L.η [ Q ])))
    ≤⟨ ¬-mono (⊗-mono (⊑-reflexive (≃-sym (¬-involutive _))) (⊑-reflexive (≃-sym (¬-involutive _)))) ⟩
      ¬ (η¬¬ (L.η [ P ]) ⊗ η¬¬ (L.η [ Q ]))
    ≤⟨ ¬-mono (⊑-reflexive η-preserve-∙) ⟩
      ¬ (η¬¬ (L.η [ P ] D.∙ L.η [ Q ]))
    ≤⟨ ¬-mono (η¬¬-mono D.η-preserve-∙) ⟩
      ¬ (η¬¬ (L.η ([ P ] , [ Q ])))
    ≤⟨ ¬-mono (η¬¬-mono (L.η-mono (λ {Δ} z → `struct (`⅋-rule (`struct z `swap)) `swap))) ⟩
      ¬ η¬¬ (L.η [ P `⅋ Q ])
    ∎
    where open PosetReasoning ⊑-poset
  reifyFm (P `⊕ Q) = begin
      Fm⟦ P `⊕ Q ⟧
    ≡⟨⟩
      Fm⟦ P ⟧ ℳ.∨ Fm⟦ Q ⟧
    ≤⟨ ℳ.∨-mono (reifyFm P) (reifyFm Q) ⟩
      (¬ η¬¬ (L.η [ P ])) ℳ.∨ (¬ η¬¬ (L.η [ Q ]))
    ≤⟨ ¬-mono (ℳ.∧-mono (⊑-reflexive (≃-sym (¬-involutive _))) (⊑-reflexive (≃-sym (¬-involutive _)))) ⟩
      ¬ ((η¬¬ (L.η [ P ])) ℳ.∧ (η¬¬ (L.η [ Q ])))
    ≤⟨ ¬-mono (ℳ.∧-greatest (η¬¬-mono (L.η-mono project₁)) (η¬¬-mono (L.η-mono project₂))) ⟩
      ¬ η¬¬ (L.η [ P `⊕ Q ])
    ∎
    where open PosetReasoning ⊑-poset
  reifyFm (P `& Q) = begin
      Fm⟦ P `& Q ⟧
    ≡⟨⟩
      Fm⟦ P ⟧ ℳ.∧ Fm⟦ Q ⟧
    ≤⟨ ℳ.∧-mono (reifyFm P) (reifyFm Q) ⟩
      (¬ η¬¬ (L.η [ P ])) ℳ.∧ (¬ η¬¬ (L.η [ Q ]))
    ≤⟨ ℳ.∧-mono η-¬ η-¬ ⟩
      (η¬¬ (L.η [ P ] D.⊸ ⟘)) ℳ.∧ (η¬¬ (L.η [ Q ] D.⊸ ⟘))
    ≤⟨ case-analysis ⟩
      η¬¬ (L.η [ P `& Q ] D.⊸ ⟘)
    ≤⟨ η-¬⁻¹ ⟩
      ¬ η¬¬ (L.η [ P `& Q ])
    ∎
    where open PosetReasoning ⊑-poset

  reify : ∀ Γ → Sq⟦ Γ ⟧ ⊑ ¬ η¬¬ (L.η Γ)
  reify ε = begin
      Sq⟦ ε ⟧
    ≡⟨⟩
      ¬ 𝟙
    ≤⟨ ¬-mono (⊑-reflexive η-preserve-ε) ⟩
      ¬ η¬¬ (L.η ε)
    ∎
    where open PosetReasoning ⊑-poset
  reify (Γ₁ , Γ₂) = begin
      Sq⟦ Γ₁ , Γ₂ ⟧
    ≡⟨⟩
      ¬ ((¬ Sq⟦ Γ₁ ⟧) ⊗ (¬ Sq⟦ Γ₂ ⟧))
    ≤⟨ ¬-mono (⊗-mono (¬-mono (reify Γ₁)) (¬-mono (reify Γ₂))) ⟩
      ¬ ((¬ (¬ η¬¬ (L.η Γ₁))) ⊗ (¬ (¬ η¬¬ (L.η Γ₂))))
    ≤⟨ ¬-mono (⊗-mono (⊑-reflexive (≃-sym (¬-involutive _))) (⊑-reflexive (≃-sym (¬-involutive _)))) ⟩
      ¬ ((η¬¬ (L.η Γ₁)) ⊗ (η¬¬ (L.η Γ₂)))
    ≤⟨ ¬-mono (⊑-reflexive η-preserve-∙) ⟩
      ¬ (η¬¬ (L.η Γ₁ D.∙ L.η Γ₂))
    ≤⟨ ¬-mono (η¬¬-mono D.η-preserve-∙) ⟩
      ¬ (η¬¬ (L.η (Γ₁ , Γ₂)))
    ∎
    where open PosetReasoning ⊑-poset
  reify [ P ] = reifyFm P

  completeness : ∀ {Γ} → ⊧ Γ → ⊢ Γ
  completeness {Γ} σ =
    `struct
      (`struct (reify Γ .*⊑* .*≤* x {Γ} (λ {y} z →
                                         lift
                                         (λ {Δ} z₁ →
                                            `struct (z (lift (λ {Δ = Δ₁} z₂ → z₂)) .lower z₁) (`inl `swap))) .lower (`struct `mix0 `lunit⁻¹)) `runit)
      `lunit
    where
      x : Sq⟦ Γ ⟧ .elem .ICarrier ε
      x = σ syntacticFrame .*⊑* .*≤* {ε}
            λ {y} z →
               lift
               (λ {Δ} z₁ →
                  `struct (z (lift (λ {Δ = Δ₁} z₂ → z₂)) .lower z₁) (`inl `swap))
