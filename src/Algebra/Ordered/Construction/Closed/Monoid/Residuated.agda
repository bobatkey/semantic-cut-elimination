{-# OPTIONS --postfix-projections --safe #-}

open import Algebra using (Associative; LeftIdentity; RightIdentity; Commutative; Identity)
open import Algebra.Ordered
  using (IsStrongClosureOp;
         CommutativePomonoid; IsPomagma; IsPosemigroup; IsPomonoid; IsCommutativePomonoid;
         ResiduatedCommutativePomonoid; IsResiduatedCommutativePomonoid; RightResidual)
open import Algebra.Ordered.Consequences using (comm∧residual⇒residuated)
import Algebra.Ordered.Construction.Closed.Monoid as Closed
open import Data.Product using (proj₁; proj₂)
open import Function using (flip)
open import Function.EquiInhabited using (_↔_)
import Relation.Binary.Reasoning.PartialOrder as PosetReasoning

module Algebra.Ordered.Construction.Closed.Monoid.Residuated
  {c} {ℓ₁} {ℓ₂}
  (M : ResiduatedCommutativePomonoid c ℓ₁ ℓ₂)
  (let module M = ResiduatedCommutativePomonoid M)
  {𝐂} (𝐂-isStrongClosureOp : IsStrongClosureOp M._≈_ M._≤_ 𝐂 M._∙_)
  where

private
  module C = IsStrongClosureOp 𝐂-isStrongClosureOp

open Closed M.commutativePomonoid 𝐂-isStrongClosureOp

open Elt
open _≤_
open _≈_

_⊸_ : Elt → Elt → Elt
(X ⊸ Y) .elt = X .elt M.⊸ Y .elt
(X ⊸ Y) .closed = M.residualʳ ._↔_.to (begin
    X .elt M.∙ 𝐂 (X .elt M.⊸ Y .elt)    ≤⟨ C.strength ⟩
    𝐂 (X .elt M.∙ (X .elt M.⊸ Y .elt))  ≤⟨ C.mono M.evalʳ ⟩
    𝐂 (Y .elt)                           ≤⟨ Y .closed ⟩
    Y .elt                               ∎)
  where open PosetReasoning M.poset

⊸-residual : RightResidual _≤_ _⊗_ _⊸_
⊸-residual {X} {Y} {Z} ._↔_.to XY≤Z .*≤* = M.residualʳ ._↔_.to (begin
    X .elt M.∙ Y .elt       ≤⟨ C.inflate _ ⟩
    𝐂 (X .elt M.∙ Y .elt)  ≤⟨ XY≤Z .*≤* ⟩
    Z .elt                 ∎)
  where open PosetReasoning M.poset
⊸-residual {X} {Y} {Z} ._↔_.from Y≤X⊸Z .*≤* = begin
    𝐂 (X .elt M.∙ Y .elt)                ≤⟨ C.mono (M.mono M.refl (Y≤X⊸Z .*≤*)) ⟩
    𝐂 (X .elt M.∙ (X .elt M.⊸ Z .elt))   ≤⟨ C.mono M.evalʳ ⟩
    𝐂 (Z .elt)                           ≤⟨ Z .closed ⟩
    Z .elt                               ∎
  where open PosetReasoning M.poset

isResiduatedCommutativePomonoid : IsResiduatedCommutativePomonoid _≈_ _≤_ _⊗_ _⊸_ 𝟙
isResiduatedCommutativePomonoid = record
  { isCommutativePomonoid = ⊗-isCommutativePomonoid
  ; residuated =
     comm∧residual⇒residuated ≤-isPreorder ⊗-comm (λ {X} {Y} {Z} → ⊸-residual {X} {Y} {Z})
  }
