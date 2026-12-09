{-# OPTIONS --postfix-projections --safe #-}

open import Level renaming (_⊔_ to _⊔ℓ_)
open import Algebra using (Associative; Op₂; Commutative; LeftIdentity; RightIdentity)
open import Data.Product using (_,_; proj₁; proj₂)
open import Relation.Binary
  using (Poset; Rel; IsEquivalence; IsPreorder; IsPartialOrder; Monotonic₂; Maximum; Minimum)
open import Algebra.Ordered
  using (IsClosureOp)
open import Relation.Binary.Lattice.Definitions using (Infimum; Supremum)
open import Relation.Binary.Lattice.Structures using (IsBoundedMeetSemilattice; IsBoundedJoinSemilattice; IsMeetSemilattice; IsJoinSemilattice; IsBoundedLattice; IsLattice)
import Relation.Binary.Reasoning.PartialOrder as PosetReasoning
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

module Algebra.Ordered.Construction.Closed
   {c} {ℓ₁} {ℓ₂}
   (P : Poset c ℓ₁ ℓ₂)
   {𝐂} (𝐂-isClosureOp : IsClosureOp (P .Poset._≈_) (P .Poset._≤_) 𝐂)
  where

private
  module P = Poset P
  module C = IsClosureOp 𝐂-isClosureOp

record Elt : Set (c ⊔ℓ ℓ₂) where
  field
    elt    : P.Carrier
    closed : 𝐂 elt P.≤ elt
  ≈-closed : 𝐂 elt P.≈ elt
  ≈-closed = P.antisym closed (C.inflate _)
open Elt

record _≈_ (X Y : Elt) : Set ℓ₁ where
  field
    *≈* : X .elt P.≈ Y .elt
open _≈_

≈-isEquivalence : IsEquivalence _≈_
≈-isEquivalence .IsEquivalence.refl .*≈* = P.Eq.refl
≈-isEquivalence .IsEquivalence.sym ϕ .*≈* = P.Eq.sym (ϕ .*≈*)
≈-isEquivalence .IsEquivalence.trans ϕ ψ .*≈* = P.Eq.trans (ϕ .*≈*) (ψ .*≈*)


record _≤_ (X Y : Elt) : Set ℓ₂ where
  field
    *≤* : X .elt P.≤ Y .elt
open _≤_

≤-isPreorder : IsPreorder _≈_ _≤_
≤-isPreorder .IsPreorder.isEquivalence = ≈-isEquivalence
≤-isPreorder .IsPreorder.reflexive ϕ .*≤* = P.reflexive (ϕ .*≈*)
≤-isPreorder .IsPreorder.trans ϕ ψ .*≤* = P.trans (ϕ .*≤*) (ψ .*≤*)

≤-isPartialOrder : IsPartialOrder _≈_ _≤_
≤-isPartialOrder .IsPartialOrder.isPreorder = ≤-isPreorder
≤-isPartialOrder .IsPartialOrder.antisym ϕ ψ .*≈* = P.antisym (ϕ .*≤*) (ψ .*≤*)

infix 4 _≈_ _≤_

poset : Poset (c ⊔ℓ ℓ₂) ℓ₁ ℓ₂
poset .Poset.Carrier = Elt
poset .Poset._≈_ = _≈_
poset .Poset._≤_ = _≤_
poset .Poset.isPartialOrder = ≤-isPartialOrder

------------------------------------------------------------------------------
η : P.Carrier → Elt
η x .elt = 𝐂 x
η x .closed = C.closed _

η-mono : ∀ {x y} → x P.≤ y → η x ≤ η y
η-mono ϕ .*≤* = C.mono ϕ

η-cong : ∀ {x y} → x P.≈ y → η x ≈ η y
η-cong ϕ .*≈* = P.antisym (C.mono (P.reflexive ϕ)) (C.mono (P.reflexive (P.Eq.sym ϕ)))


{-

module _ {_-∙_} (-∙-residual : RightResidual _≤_ _∙_ _-∙_) where

  open import Function.EquiInhabited using (_↔_)
  open _↔_

  _⊸_ : Elt → Elt → Elt
  (X ⊸ Y) .elt = X .elt -∙ Y .elt
  (X ⊸ Y) .closed =
    -∙-residual .to (A.trans C.strength
                    (A.trans (C.mono (-∙-residual .from A.refl))
                             (Y .closed)))

  ⊸-residual : RightResidual _≤_ _⊗_ _⊸_
  ⊸-residual .to ϕ .*≤* = -∙-residual .to (A.trans (C.inflate _) (ϕ .*≤*))
  ⊸-residual {X} {Y} {Z} .from ϕ .*≤* =
    A.trans (C.mono (-∙-residual .from (ϕ .*≤*))) (Z .closed)
-}

------------------------------------------------------------------------------
-- Meets and Joins

module BoundedLattice
    {_∨_ _∧_ : Op₂ P.Carrier} {⊤ ⊥ : P.Carrier}
    (P-isBoundedLattice : IsBoundedLattice P._≈_ P._≤_ _∨_ _∧_ ⊤ ⊥)
  where

  module PBL = IsBoundedLattice P-isBoundedLattice

  _⊓_ : Elt → Elt → Elt
  (X ⊓ Y) .elt = X .elt ∧ Y .elt
  (X ⊓ Y) .closed =
    PBL.∧-greatest
      (P.trans (C.mono (PBL.x∧y≤x _ _)) (X .closed))
      (P.trans (C.mono (PBL.x∧y≤y _ _)) (Y .closed))

  x⊓y≤x : ∀ X Y → (X ⊓ Y) ≤ X
  x⊓y≤x X Y .*≤* = PBL.x∧y≤x (X .elt) (Y .elt)

  x⊓y≤y : ∀ X Y → (X ⊓ Y) ≤ Y
  x⊓y≤y X Y .*≤* = PBL.x∧y≤y (X .elt) (Y .elt)

  ⊓-greatest : ∀ X Y Z → Z ≤ X → Z ≤ Y → Z ≤ (X ⊓ Y)
  ⊓-greatest X Y Z Z≤X Z≤Y .*≤* = PBL.∧-greatest (Z≤X .*≤*) (Z≤Y .*≤*)

  ⊓-infimum : Infimum _≤_ _⊓_
  ⊓-infimum x y = x⊓y≤x x y , x⊓y≤y x y , ⊓-greatest x y

  _⊔_ : Elt → Elt → Elt
  (X ⊔ Y) .elt = 𝐂 (X .elt ∨ Y .elt)
  (X ⊔ Y) .closed = C.closed _

  x≤x⊔y : ∀ X Y → X ≤ (X ⊔ Y)
  x≤x⊔y X Y .*≤* = begin
      X .elt                  ≤⟨ PBL.x≤x∨y _ _ ⟩
      X .elt ∨ Y .elt         ≤⟨ C.inflate _ ⟩
      𝐂 (X .elt ∨ Y .elt)    ∎
    where open PosetReasoning (record { isPartialOrder = P.isPartialOrder })

  y≤x⊔y : ∀ X Y → Y ≤ (X ⊔ Y)
  y≤x⊔y X Y .*≤* = begin
      Y .elt                  ≤⟨ PBL.y≤x∨y _ _ ⟩
      X .elt ∨ Y .elt         ≤⟨ C.inflate _ ⟩
      𝐂 (X .elt ∨ Y .elt)    ∎
    where open PosetReasoning (record { isPartialOrder = P.isPartialOrder })

  ⊔-least : ∀ x y z → x ≤ z → y ≤ z → (x ⊔ y) ≤ z
  ⊔-least X Y Z X≤Z Y≤Z .*≤* = begin
      𝐂 (X .elt ∨ Y .elt)    ≤⟨ C.mono (PBL.∨-least (X≤Z .*≤*) (Y≤Z .*≤*)) ⟩
      𝐂 (Z .elt)             ≤⟨ Z .closed ⟩
      Z .elt                  ∎
    where open PosetReasoning (record { isPartialOrder = P.isPartialOrder })

  ⊔-supremum : Supremum _≤_ _⊔_
  ⊔-supremum X Y = x≤x⊔y X Y , y≤x⊔y X Y , ⊔-least X Y

  -- If we have strength wrt _∧_, then we have distribution

  ⟙ : Elt
  ⟙ .elt = ⊤
  ⟙ .closed = PBL.maximum _

  ⟙-maximum : Maximum _≤_ ⟙
  ⟙-maximum x .*≤* = PBL.maximum _

  η-⊤ : ⟙ ≤ η ⊤
  η-⊤ .*≤* = C.inflate _

  𝟘 : Elt
  𝟘 .elt = 𝐂 ⊥
  𝟘 .closed = C.closed _

  𝟘-minimum : Minimum _≤_ 𝟘
  𝟘-minimum X .*≤* = P.trans (C.mono (PBL.minimum _)) (X .closed)

  isLattice : IsLattice _≈_ _≤_ _⊔_ _⊓_
  isLattice .IsLattice.isPartialOrder = ≤-isPartialOrder
  isLattice .IsLattice.supremum = ⊔-supremum
  isLattice .IsLattice.infimum = ⊓-infimum

  isBoundedLattice : IsBoundedLattice _≈_ _≤_ _⊔_ _⊓_ ⟙ 𝟘
  isBoundedLattice .IsBoundedLattice.isLattice = isLattice
  isBoundedLattice .IsBoundedLattice.maximum = ⟙-maximum
  isBoundedLattice .IsBoundedLattice.minimum = 𝟘-minimum

{-

------------------------------------------------------------------------------
-- Unary operators, aka “modalities”

-- Options:
--   1. No interaction with 𝐂
--   2. Absorbing    : 𝐂 (F x) ≤ F x
--   3. Distributing : 𝐂 (F x) ≤ F (𝐂 x)

------------------------------------------------------------------------------
-- Binary operators, beyond modalities

-}
