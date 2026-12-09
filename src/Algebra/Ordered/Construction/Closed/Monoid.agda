{-# OPTIONS --postfix-projections --safe #-}

open import Algebra using (Associative; LeftIdentity; RightIdentity; Commutative; Identity)
open import Algebra.Ordered
  using (IsStrongClosureOp;
         CommutativePomonoid; IsPomagma; IsPosemigroup; IsPomonoid; IsCommutativePomonoid)
import Algebra.Ordered.Construction.Closed as Closed
open import Data.Product using (proj₁; proj₂)
open import Relation.Binary using (Monotonic₂)
import Relation.Binary.Reasoning.PartialOrder as PosetReasoning
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

module Algebra.Ordered.Construction.Closed.Monoid
  {c} {ℓ₁} {ℓ₂}
  (M : CommutativePomonoid c ℓ₁ ℓ₂)
  (let module M = CommutativePomonoid M)
  {𝐂} (𝐂-isStrongClosureOp : IsStrongClosureOp M._≈_ M._≤_ 𝐂 M._∙_)
  where

private
  module C = IsStrongClosureOp 𝐂-isStrongClosureOp

open Closed M.poset C.isClosureOp
  public

𝐂-strength'-≈ : ∀ {x y} → 𝐂 (𝐂 x M.∙ y) M.≈ 𝐂 (x M.∙ y)
𝐂-strength'-≈ {x} {y} = begin
    𝐂 (𝐂 x M.∙ y)    ≈⟨ C.cong (M.comm _ _) ⟩
    𝐂 (y M.∙ 𝐂 x)    ≈⟨ C.strength-≈ ⟩
    𝐂 (y M.∙ x)       ≈⟨ C.cong (M.comm _ _) ⟩
    𝐂 (x M.∙ y)       ∎
  where open SetoidReasoning M.setoid

open Elt
open _≤_
open _≈_

_⊗_ : Elt → Elt → Elt
(X ⊗ Y) .elt = 𝐂 (X .elt M.∙ Y .elt)
(X ⊗ Y) .closed = C.closed _

𝟙 : Elt
𝟙 = η M.ε

⊗-mono : Monotonic₂ _≤_ _≤_ _≤_ _⊗_
⊗-mono x₁≤x₂ y₁≤y₂ .*≤* = C.mono (M.mono (x₁≤x₂ .*≤*) (y₁≤y₂ .*≤*))

⊗-assoc : Associative _≈_ _⊗_
⊗-assoc x y z .*≈* = begin
    𝐂 (𝐂 (x .elt M.∙ y .elt) M.∙ z .elt)  ≈⟨ 𝐂-strength'-≈ ⟩
    𝐂 ((x .elt M.∙ y .elt) M.∙ z .elt)     ≈⟨ C.cong (M.assoc _ _ _) ⟩
    𝐂 (x .elt M.∙ (y .elt M.∙ z .elt))     ≈˘⟨ C.strength-≈ ⟩
    𝐂 (x .elt M.∙ 𝐂 (y .elt M.∙ z .elt))  ∎
  where open SetoidReasoning M.setoid

𝟙-⊗-identityˡ : LeftIdentity _≈_ 𝟙 _⊗_
𝟙-⊗-identityˡ X .*≈* = begin
    𝐂 (𝐂 M.ε M.∙ X .elt) ≈⟨ 𝐂-strength'-≈ ⟩
    𝐂 (M.ε M.∙ X .elt)    ≈⟨ C.cong (M.identityˡ _) ⟩
    𝐂 (X .elt)            ≈⟨ ≈-closed X ⟩
    X .elt                ∎
  where open SetoidReasoning (record { isEquivalence = M.isEquivalence })

𝟙-⊗-identityʳ : RightIdentity _≈_ 𝟙 _⊗_
𝟙-⊗-identityʳ X .*≈* = begin
    𝐂 (X .elt M.∙ 𝐂 M.ε) ≈⟨ C.strength-≈ ⟩
    𝐂 (X .elt M.∙ M.ε)    ≈⟨ C.cong (M.identityʳ _) ⟩
    𝐂 (X .elt)            ≈⟨ ≈-closed X ⟩
    X .elt                 ∎
  where open SetoidReasoning (record { isEquivalence = M.isEquivalence })

𝟙-⊗-identity : Identity _≈_ 𝟙 _⊗_
𝟙-⊗-identity .proj₁ = 𝟙-⊗-identityˡ
𝟙-⊗-identity .proj₂ = 𝟙-⊗-identityʳ

⊗-comm : Commutative _≈_ _⊗_
⊗-comm X Y .*≈* = C.cong (M.comm _ _)

⊗-isPomagma : IsPomagma _≈_ _≤_ _⊗_
⊗-isPomagma = record { isPartialOrder = ≤-isPartialOrder ; mono = ⊗-mono }

⊗-isPosemigroup : IsPosemigroup _≈_ _≤_ _⊗_
⊗-isPosemigroup = record { isPomagma = ⊗-isPomagma ; assoc = ⊗-assoc }

⊗-isPomonoid : IsPomonoid _≈_ _≤_ _⊗_ 𝟙
⊗-isPomonoid = record { isPosemigroup = ⊗-isPosemigroup ; identity = 𝟙-⊗-identity }

⊗-isCommutativePomonoid : IsCommutativePomonoid _≈_ _≤_ _⊗_ 𝟙
⊗-isCommutativePomonoid = record { isPomonoid = ⊗-isPomonoid ; comm = ⊗-comm }
