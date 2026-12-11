{-# OPTIONS --postfix-projections --safe --without-K --cubical-compatible #-}

open import Level renaming (_⊔_ to _⊔ˡ_)
open import Algebra using (Associative; LeftIdentity; RightIdentity; Identity; Commutative; Involutive; Op₂)
open import Algebra.Ordered using (ResiduatedCommutativePomonoid; IsPomagma; IsPosemigroup; IsPomonoid; IsCommutativePomonoid; IsStarAutonomous)
open import Data.Product using (proj₁; proj₂; _,_)
open import Function.EquiInhabited using (_↔_)
open import Relation.Binary using (Reflexive; Symmetric; Transitive; IsEquivalence; _⇒_; IsPreorder; Antisymmetric; IsPartialOrder; Monotonic₂; Antitonic₁; Maximum; Minimum; Poset)
open import Relation.Binary.Lattice.Definitions using (Infimum; Supremum)
open import Relation.Binary.Lattice.Structures using (IsBoundedMeetSemilattice; IsBoundedJoinSemilattice; IsMeetSemilattice; IsJoinSemilattice; IsBoundedLattice)
import Relation.Binary.Reasoning.PartialOrder as PosetReasoning
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

module Algebra.Ordered.Construction.DoubleNegation
  {c} {ℓ₁} {ℓ₂}
  (M : ResiduatedCommutativePomonoid c ℓ₁ ℓ₂)
  (⟘ : M .ResiduatedCommutativePomonoid.Carrier)
  where

-- Phase spaces are the special case when M is (lower) sets on a
-- monoid. In this case, we should have that any meets and joins are
-- preserved.

module M = ResiduatedCommutativePomonoid M
open M using (_≈_; _≤_; _⊸_; _∙_; ε)

open _↔_

------------------------------------------------------------------------------
-- Double negation as a closure operator

~_ : M.Carrier → M.Carrier
~_ P = P ⊸ ⟘

~-cong : ∀ {P Q} → P ≈ Q → ~ P ≈ ~ Q
~-cong P≈Q = M.antisym
               (M.mono-antiˡ M.refl (M.reflexive (M.Eq.sym P≈Q)))
               (M.mono-antiˡ M.refl (M.reflexive P≈Q))

~-anti-mono : ∀ {P Q} → P ≤ Q → ~ Q ≤ ~ P
~-anti-mono P≤Q = M.mono-antiˡ M.refl P≤Q

𝐂 : M.Carrier → M.Carrier
𝐂 P = ~ ~ P

𝐂-mono : ∀ {P Q} → P ≤ Q → 𝐂 P ≤ 𝐂 Q
𝐂-mono P≤Q = ~-anti-mono (~-anti-mono P≤Q)

𝐂-cong : ∀ {P Q} → P ≈ Q → 𝐂 P ≈ 𝐂 Q
𝐂-cong P≈Q = M.antisym (𝐂-mono (M.reflexive P≈Q)) (𝐂-mono (M.reflexive (M.Eq.sym P≈Q)))

𝐂-unit : ∀ P → P ≤ 𝐂 P
𝐂-unit P = M.residuated .proj₁ .to M.evalʳ

𝐂-closure : ∀ P → 𝐂 (𝐂 P) ≈ 𝐂 P
𝐂-closure P = M.antisym
  (M.residuated .proj₁ .to (M.trans (M.mono M.refl (𝐂-unit _)) M.evalˡ))
  (𝐂-unit _)

𝐂-join : ∀ {P} → 𝐂 (𝐂 P) ≤ 𝐂 P
𝐂-join = M.reflexive (𝐂-closure _)

𝐂-strong : ∀ {P Q} → P ∙ 𝐂 Q ≤ 𝐂 (P ∙ Q)
𝐂-strong {P} {Q} = M.residualʳ .to (begin
    (P ∙ Q ⊸ ⟘) ∙ (P ∙ ((Q ⊸ ⟘) ⊸ ⟘))
  ≈˘⟨ M.assoc _ _ _ ⟩
    ((P ∙ Q ⊸ ⟘) ∙ P) ∙ ((Q ⊸ ⟘) ⊸ ⟘)
  ≤⟨ M.mono (M.residualˡ .to (M.trans (M.reflexive (M.assoc _ _ _)) M.evalˡ)) M.refl ⟩
    (Q ⊸ ⟘) ∙ ((Q ⊸ ⟘) ⊸ ⟘)
  ≤⟨ M.evalʳ ⟩
    ⟘
  ∎)
  where open PosetReasoning M.poset

𝐂-strong' : ∀ {P Q} → 𝐂 P ∙ Q ≤ 𝐂 (P ∙ Q)
𝐂-strong' {P} {Q} = begin
    𝐂 P ∙ Q    ≈⟨ M.comm (𝐂 P) Q ⟩
    Q ∙ 𝐂 P    ≤⟨ 𝐂-strong ⟩
    𝐂 (Q ∙ P)  ≈⟨ 𝐂-cong (M.comm _ _) ⟩
    𝐂 (P ∙ Q)  ∎
  where open PosetReasoning M.poset

𝐂-strong-2 : ∀ {P Q} → 𝐂 (P ∙ 𝐂 Q) ≈ 𝐂 (P ∙ Q)
𝐂-strong-2 {P} {Q} = M.antisym
    (begin
      𝐂 (P ∙ 𝐂 Q) ≤⟨ 𝐂-mono 𝐂-strong ⟩ 𝐂 (𝐂 (P ∙ Q)) ≈⟨ 𝐂-closure _ ⟩ 𝐂 (P ∙ Q)
    ∎)
    (begin
      𝐂 (P ∙ Q) ≤⟨ 𝐂-mono (M.mono M.refl (𝐂-unit _)) ⟩ 𝐂 (P ∙ 𝐂 Q)
    ∎)
  where open PosetReasoning M.poset

𝐂-strong'-2 : ∀ {P Q} → 𝐂 (𝐂 P ∙ Q) ≈ 𝐂 (P ∙ Q)
𝐂-strong'-2 {P} {Q} = M.antisym
    (begin
      𝐂 (𝐂 P ∙ Q) ≤⟨ 𝐂-mono 𝐂-strong' ⟩ 𝐂 (𝐂 (P ∙ Q)) ≈⟨ 𝐂-closure _ ⟩ 𝐂 (P ∙ Q)
    ∎)
    (begin
      𝐂 (P ∙ Q) ≤⟨ 𝐂-mono (M.mono (𝐂-unit _) M.refl) ⟩ 𝐂 (𝐂 P ∙ Q)
    ∎)
  where open PosetReasoning M.poset

𝐂-⟘ : 𝐂 ⟘ ≤ ⟘
𝐂-⟘ = begin
    (⟘ ⊸ ⟘) ⊸ ⟘
  ≈˘⟨ M.identityʳ _ ⟩
    ((⟘ ⊸ ⟘) ⊸ ⟘) ∙ ε
  ≤⟨ M.mono M.refl (M.residualˡ .to (M.reflexive (M.identityˡ ⟘))) ⟩
    ((⟘ ⊸ ⟘) ⊸ ⟘) ∙ (⟘ ⊸ ⟘)
  ≤⟨ M.evalˡ ⟩
    ⟘
  ∎
  where open PosetReasoning M.poset

------------------------------------------------------------------------------
-- Closed elements of M
record Elt : Set (c ⊔ˡ ℓ₁) where
  no-eta-equality
  field
    elem   : M.Carrier
    closed : 𝐂 elem ≈ elem
open Elt



------------------------------------------------------------------------------
-- Equality

record _≃_ (X Y : Elt) : Set ℓ₁ where
  no-eta-equality
  field
    *≃* : X .elem ≈ Y .elem
open _≃_

≃-refl : Reflexive _≃_
≃-refl .*≃* = M.Eq.refl

≃-sym : Symmetric _≃_
≃-sym X≃Y .*≃* = M.Eq.sym (X≃Y .*≃*)

≃-trans : Transitive _≃_
≃-trans X≃Y Y≃Z .*≃* = M.Eq.trans (X≃Y .*≃*) (Y≃Z .*≃*)

≃-isEquivalence : IsEquivalence _≃_
≃-isEquivalence = record { refl = ≃-refl ; sym = ≃-sym ; trans = ≃-trans }

------------------------------------------------------------------------------
-- Ordering

record _⊑_ (X Y : Elt) : Set ℓ₂ where
  no-eta-equality
  field
    *⊑* : X .elem ≤ Y .elem
open _⊑_

⊑-reflexive : _≃_ ⇒ _⊑_
⊑-reflexive X≃Y .*⊑* = M.reflexive (X≃Y .*≃*)

⊑-refl : Reflexive _⊑_
⊑-refl = ⊑-reflexive ≃-refl

⊑-trans : Transitive _⊑_
⊑-trans X⊑Y Y⊑Z .*⊑* = M.trans (X⊑Y .*⊑*) (Y⊑Z .*⊑*)

⊑-isPreorder : IsPreorder _≃_ _⊑_
⊑-isPreorder = record { isEquivalence = ≃-isEquivalence ; reflexive = ⊑-reflexive ; trans = ⊑-trans }

⊑-antisym : Antisymmetric _≃_ _⊑_
⊑-antisym X⊑Y Y⊑X .*≃* = M.antisym (X⊑Y .*⊑*) (Y⊑X .*⊑*)

⊑-isPartialOrder : IsPartialOrder _≃_ _⊑_
⊑-isPartialOrder = record { isPreorder = ⊑-isPreorder ; antisym = ⊑-antisym }

⊑-poset : Poset (c ⊔ˡ ℓ₁) ℓ₁ ℓ₂
⊑-poset = record
           { isPartialOrder = ⊑-isPartialOrder
           }

infix 4 _⊑_ _≃_

------------------------------------------------------------------------------

η : M.Carrier → Elt
η P .elem = 𝐂 P
η P .closed = 𝐂-closure _

η-mono : ∀ {P Q} → P ≤ Q → η P ⊑ η Q
η-mono P≤Q .*⊑* = 𝐂-mono P≤Q

-- When is it an order embedding?

------------------------------------------------------------------------------
_⊗_ : Elt → Elt → Elt
(X ⊗ Y) .elem = 𝐂 (X .elem ∙ Y .elem)
(X ⊗ Y) .closed = 𝐂-closure _

𝟙 : Elt
𝟙 .elem = 𝐂 ε
𝟙 .closed = 𝐂-closure _

⊗-mono : Monotonic₂ _⊑_ _⊑_ _⊑_ _⊗_
⊗-mono x⊑y u⊑v .*⊑* = 𝐂-mono (M.mono (x⊑y .*⊑*) (u⊑v .*⊑*))

⊗-assoc : Associative _≃_ _⊗_
⊗-assoc X Y Z .*≃* = M.antisym
    (begin
      𝐂 (𝐂 (X .elem ∙ Y .elem) ∙ Z .elem)
    ≤⟨ 𝐂-mono 𝐂-strong' ⟩
      𝐂 (𝐂 ((X .elem ∙ Y .elem) ∙ Z .elem))
    ≈⟨ 𝐂-cong (𝐂-cong (M.assoc _ _ _)) ⟩
      𝐂 (𝐂 (X .elem ∙ (Y .elem ∙ Z .elem)))
    ≈⟨ 𝐂-closure _ ⟩
      𝐂 (X .elem ∙ (Y .elem ∙ Z .elem))
    ≤⟨ 𝐂-mono (M.mono M.refl (𝐂-unit _)) ⟩
      𝐂 (X .elem ∙ 𝐂 (Y .elem ∙ Z .elem))
    ∎)
    (begin
      𝐂 (X .elem ∙ 𝐂 (Y .elem ∙ Z .elem))
    ≤⟨ 𝐂-mono 𝐂-strong ⟩
      𝐂 (𝐂 (X .elem ∙ (Y .elem ∙ Z .elem)))
    ≈⟨ 𝐂-closure _ ⟩
      𝐂 (X .elem ∙ (Y .elem ∙ Z .elem))
    ≈˘⟨ 𝐂-cong (M.assoc _ _ _) ⟩
      𝐂 ((X .elem ∙ Y .elem) ∙ Z .elem)
    ≤⟨ 𝐂-mono (M.mono (𝐂-unit _) M.refl) ⟩
      𝐂 (𝐂 (X .elem ∙ Y .elem) ∙ Z .elem)
    ∎)
  where open PosetReasoning M.poset

⊗-identityˡ : LeftIdentity _≃_ 𝟙 _⊗_
⊗-identityˡ X .*≃* = begin
    𝐂 (𝐂 ε ∙ X .elem) ≈⟨ 𝐂-strong'-2 ⟩
    𝐂 (ε ∙ X .elem)   ≈⟨ 𝐂-cong (M.identityˡ _) ⟩
    𝐂 (X .elem)        ≈⟨ X .closed ⟩
    X .elem
  ∎
  where open SetoidReasoning M.setoid

⊗-identityʳ : RightIdentity _≃_ 𝟙 _⊗_
⊗-identityʳ X .*≃* = begin
    𝐂 (X .elem ∙ 𝐂 ε) ≈⟨ 𝐂-strong-2 ⟩
    𝐂 (X .elem ∙ ε)   ≈⟨ 𝐂-cong (M.identityʳ _) ⟩
    𝐂 (X .elem)        ≈⟨ X .closed ⟩
    X .elem
  ∎
  where open SetoidReasoning M.setoid

⊗-identity : Identity _≃_ 𝟙 _⊗_
⊗-identity = ⊗-identityˡ , ⊗-identityʳ

⊗-comm : Commutative _≃_ _⊗_
⊗-comm X Y .*≃* = 𝐂-cong (M.comm _ _)

⊗-isPomagma : IsPomagma _≃_ _⊑_ _⊗_
⊗-isPomagma = record { isPartialOrder = ⊑-isPartialOrder ; mono = ⊗-mono }

⊗-isPosemigroup : IsPosemigroup _≃_ _⊑_ _⊗_
⊗-isPosemigroup = record { isPomagma = ⊗-isPomagma ; assoc = ⊗-assoc }

⊗-𝟙-isPomonoid : IsPomonoid _≃_ _⊑_ _⊗_ 𝟙
⊗-𝟙-isPomonoid = record { isPosemigroup = ⊗-isPosemigroup ; identity = ⊗-identity }

⊗-𝟙-isCommutativePomonoid : IsCommutativePomonoid _≃_ _⊑_ _⊗_ 𝟙
⊗-𝟙-isCommutativePomonoid = record { isPomonoid = ⊗-𝟙-isPomonoid ; comm = ⊗-comm }

------------------------------------------------------------------------------
-- Preservation

η-preserve-∙ : ∀ {x y} → η (x ∙ y) ≃ (η x ⊗ η y)
η-preserve-∙ {x} {y} .*≃* = begin
    𝐂 (x ∙ y)        ≈˘⟨ 𝐂-strong-2 ⟩
    𝐂 (x ∙ 𝐂 y)     ≈˘⟨ 𝐂-strong'-2 ⟩
    𝐂 (𝐂 x ∙ 𝐂 y)  ∎
  where open SetoidReasoning M.setoid

η-preserve-ε : η ε ≃ 𝟙
η-preserve-ε .*≃* = M.Eq.refl

------------------------------------------------------------------------------
-- Negation

¬_ : Elt → Elt
(¬ X) .elem = ~ (X .elem)
(¬ X) .closed = ~-cong (X .closed)

¬-involutive : Involutive _≃_ ¬_
¬-involutive X .*≃* = X .closed

¬-mono : Antitonic₁ _⊑_ _⊑_ ¬_
¬-mono Y⊑X .*⊑* = ~-anti-mono (Y⊑X .*⊑*)

η-¬ : ∀ {P} → ¬ (η P) ⊑ η (P ⊸ ⟘)
η-¬ = record { *⊑* = M.reflexive M.Eq.refl }

η-¬⁻¹ : ∀ {P} → η (P ⊸ ⟘) ⊑ ¬ (η P)
η-¬⁻¹ = record { *⊑* = M.reflexive M.Eq.refl }


------------------------------------------------------------------------------
-- *-autonomous property

*-aut : ∀ {X Y Z} → (X ⊗ Y) ⊑ ¬ Z → X ⊑ ¬ (Y ⊗ Z)
*-aut {X} {Y} {Z} ϕ .*⊑* = M.residualˡ .to (begin
     X .elem ∙ 𝐂 (Y .elem ∙ Z .elem)
   ≤⟨ 𝐂-strong ⟩
     𝐂 (X .elem ∙ (Y .elem ∙ Z .elem))
   ≈˘⟨ 𝐂-cong (M.assoc _ _ _) ⟩
     𝐂 ((X .elem ∙ Y .elem) ∙ Z .elem)
   ≈⟨ 𝐂-cong (M.comm _ _) ⟩
     𝐂 (Z .elem ∙ (X .elem ∙ Y .elem))
   ≤⟨ 𝐂-mono (M.mono M.refl (𝐂-unit _)) ⟩
     𝐂 (Z .elem ∙ 𝐂 (X .elem ∙ Y .elem))
   ≤⟨ 𝐂-mono (M.residualʳ .from (ϕ .*⊑*)) ⟩
     𝐂 ⟘
   ≤⟨ 𝐂-⟘ ⟩
     ⟘
   ∎)
  where open PosetReasoning M.poset

*-aut⁻¹ : ∀ {X Y Z} → X ⊑ ¬ (Y ⊗ Z) → (X ⊗ Y) ⊑ ¬ Z
*-aut⁻¹ {X} {Y} {Z} ϕ .*⊑* = M.residualˡ .to (begin
    𝐂 (X .elem ∙ Y .elem) ∙ Z .elem
  ≤⟨ 𝐂-strong' ⟩
    𝐂 ((X .elem ∙ Y .elem) ∙ Z .elem)
  ≈⟨ 𝐂-cong (M.assoc _ _ _) ⟩
    𝐂 (X .elem ∙ (Y .elem ∙ Z .elem))
  ≤⟨ 𝐂-mono (M.mono M.refl (𝐂-unit _)) ⟩
    𝐂 (X .elem ∙ 𝐂 (Y .elem ∙ Z .elem))
  ≤⟨ 𝐂-mono (M.residualˡ .from (ϕ .*⊑*)) ⟩
    𝐂 ⟘
  ≤⟨ 𝐂-⟘ ⟩
    ⟘
  ∎)
  where open PosetReasoning M.poset

isStarAutonomous : IsStarAutonomous _≃_ _⊑_ _⊗_ 𝟙 ¬_
isStarAutonomous = record
                    { isCommutativePomonoid = ⊗-𝟙-isCommutativePomonoid
                    ; ¬-mono = ¬-mono
                    ; ¬-involutive = ¬-involutive
                    ; *-aut = *-aut
                    ; *-aut⁻¹ = *-aut⁻¹
                    }

mix : ε ≈ ⟘ → 𝟙 ≃ ¬ 𝟙
mix ε≈⟘ .*≃* =
  M.antisym
    (𝐂-mono (M.residualʳ .to
               (M.trans (M.reflexive (M.identityʳ _))
                        (M.reflexive ε≈⟘))))
    (𝐂-mono (M.trans (M.reflexive (M.Eq.sym (M.identityʳ _)))
             (M.trans M.evalˡ
                      (M.reflexive (M.Eq.sym ε≈⟘)))))

------------------------------------------------------------------------------
-- Meets and Joins, if the original poset does

module lattice
    {_∧ᶜ_ : Op₂ M.Carrier}
    (∧ᶜ-isMeetSemilattice : IsMeetSemilattice _≈_ _≤_ _∧ᶜ_)
  where

  open IsMeetSemilattice ∧ᶜ-isMeetSemilattice
    renaming (x∧y≤x to x∧y≤ᶜx; x∧y≤y to x∧y≤ᶜy; ∧-greatest to ∧ᶜ-greatest)

  _∧_ : Elt → Elt → Elt
  (X ∧ Y) .elem = X .elem ∧ᶜ Y .elem
  (X ∧ Y) .closed = M.antisym
    (∧ᶜ-greatest
      (M.trans (𝐂-mono (x∧y≤ᶜx _ _)) (M.reflexive (X .closed)))
      (M.trans (𝐂-mono (x∧y≤ᶜy _ _)) (M.reflexive (Y .closed))))
    (𝐂-unit _)

  x∧y≤x : ∀ X Y → (X ∧ Y) ⊑ X
  x∧y≤x X Y .*⊑* = x∧y≤ᶜx _ _

  x∧y≤y : ∀ X Y → (X ∧ Y) ⊑ Y
  x∧y≤y X Y .*⊑* = x∧y≤ᶜy _ _

  ∧-greatest : ∀ X Y Z → Z ⊑ X → Z ⊑ Y → Z ⊑ (X ∧ Y)
  ∧-greatest X Y Z Z⊑X Z⊑Y .*⊑* = ∧ᶜ-greatest (Z⊑X .*⊑*) (Z⊑Y .*⊑*)

  ∧-isMeetSemilattice : IsMeetSemilattice _≃_ _⊑_ _∧_
  ∧-isMeetSemilattice = record
    { isPartialOrder = ⊑-isPartialOrder
    ; infimum = λ x y → x∧y≤x _ _ , x∧y≤y _ _ , λ z → ∧-greatest _ _ _
    }

  -- FIXME: this is a generic construction of joins from meets on a
  -- *-autonomous poset. Move it somewhere else!
  _∨_ : Elt → Elt → Elt
  x ∨ y = ¬ ((¬ x) ∧ (¬ y))

  x≤x∨y : ∀ x y → x ⊑ (x ∨ y)
  x≤x∨y x y = begin
      x       ≈˘⟨ ¬-involutive _ ⟩
      ¬ ¬ x   ≤⟨ ¬-mono (x∧y≤x _ _) ⟩
      x ∨ y   ∎
    where open PosetReasoning ⊑-poset

  y≤x∨y : ∀ x y → y ⊑ (x ∨ y)
  y≤x∨y x y = begin
      y       ≈˘⟨ ¬-involutive _ ⟩
      ¬ ¬ y   ≤⟨ ¬-mono (x∧y≤y _ _) ⟩
      x ∨ y   ∎
    where open PosetReasoning ⊑-poset

  ∨-least : ∀ {x y z} → x ⊑ z → y ⊑ z → (x ∨ y) ⊑ z
  ∨-least {x} {y} {z} x⊑z y⊑z = begin
      x ∨ y               ≡⟨⟩
      ¬ ((¬ x) ∧ (¬ y))   ≤⟨ ¬-mono (∧-greatest _ _ _ (¬-mono x⊑z) (¬-mono y⊑z)) ⟩
      ¬ ¬ z               ≈⟨ ¬-involutive z ⟩
      z                   ∎
    where open PosetReasoning ⊑-poset

  module _ {_∨ᶜ_ : Op₂ M.Carrier}
           (∨ᶜ-isJoinSemilattice : IsJoinSemilattice _≈_ _≤_ _∨ᶜ_)
           where

    open IsJoinSemilattice ∨ᶜ-isJoinSemilattice
      renaming (x≤x∨y to x≤ᶜx∨y; y≤x∨y to y≤ᶜx∨y; ∨-least to ∨ᶜ-least)

    _⊔_ : Elt → Elt → Elt
    (X ⊔ Y) .elem = 𝐂 (X .elem ∨ᶜ Y .elem)
    (X ⊔ Y) .closed = 𝐂-closure _

    x⊑x⊔y : ∀ X Y → X ⊑ (X ⊔ Y)
    x⊑x⊔y X Y .*⊑* = begin
        X .elem                   ≤⟨ x≤ᶜx∨y _ _ ⟩
        X .elem ∨ᶜ Y .elem         ≤⟨ 𝐂-unit _ ⟩
        𝐂 (X .elem ∨ᶜ Y .elem)    ∎
      where open PosetReasoning M.poset

    y⊑x⊔y : ∀ X Y → Y ⊑ (X ⊔ Y)
    y⊑x⊔y X Y .*⊑* = begin
        Y .elem                   ≤⟨ y≤ᶜx∨y _ _ ⟩
        X .elem ∨ᶜ Y .elem         ≤⟨ 𝐂-unit _ ⟩
        𝐂 (X .elem ∨ᶜ Y .elem)    ∎
      where open PosetReasoning M.poset

    ⊔-least : ∀ x y z → x ⊑ z → y ⊑ z → (x ⊔ y) ⊑ z
    ⊔-least X Y Z X⊑Z Y⊑Z .*⊑* = begin
        𝐂 (X .elem ∨ᶜ Y .elem)
      ≤⟨ 𝐂-mono (∨ᶜ-least (X⊑Z .*⊑*) (Y⊑Z .*⊑*)) ⟩
        𝐂 (Z .elem)
      ≈⟨ Z .closed ⟩
        Z .elem
      ∎
      where open PosetReasoning M.poset

    --- FIXME: and the reverse
    η-preserve-∨ : ∀ x y → η (x ∨ᶜ y) ⊑ η x ∨ η y
    η-preserve-∨ x y =
      ⊑-trans (record { *⊑* = 𝐂-mono (∨ᶜ-least (M.trans (𝐂-unit _) (x≤ᶜx∨y _ _))
                                                (M.trans (𝐂-unit _) (y≤ᶜx∨y _ _))) })
              (⊔-least _ _ _ (x≤x∨y _ _) (y≤x∨y _ _))

{-
    η-preserve-∨ : ∀ x y → η (x ∨ᶜ y) ≃ ¬ ((¬ η x) ∧ (¬ η y))
    η-preserve-∨ x y .*≃* = M.antisym
      (begin
        𝐂 (x ∨ᶜ y)
      ≤⟨ 𝐂-unit _ ⟩
        ~ ~ 𝐂 (x ∨ᶜ y)
      ≤⟨ ~-anti-mono (M.trans {!!} (𝐂-unit _)) ⟩
        ~ ((~ 𝐂 x) ∧ᶜ (~ 𝐂 y))
      ∎)
      (M.residuated .proj₁ .to {!!})
      where open PosetReasoning M.poset
-}

module bounded-lattice
    {_∨_ _∧_ : Op₂ M.Carrier} {⊤ ⊥ : M.Carrier}
    (isBoundedLattice : IsBoundedLattice _≈_ _≤_ _∨_ _∧_ ⊤ ⊥)
  where

  open IsBoundedLattice isBoundedLattice

  _⊓_ : Elt → Elt → Elt
  (X ⊓ Y) .elem = X .elem ∧ Y .elem
  (X ⊓ Y) .closed = M.antisym
    (∧-greatest
      (M.trans (𝐂-mono (x∧y≤x _ _)) (M.reflexive (X .closed)))
      (M.trans (𝐂-mono (x∧y≤y _ _)) (M.reflexive (Y .closed))))
    (𝐂-unit _)

  x⊓y⊑x : ∀ X Y → (X ⊓ Y) ⊑ X
  x⊓y⊑x X Y .*⊑* = x∧y≤x (X .elem) (Y .elem)

  x⊓y⊑y : ∀ X Y → (X ⊓ Y) ⊑ Y
  x⊓y⊑y X Y .*⊑* = x∧y≤y (X .elem) (Y .elem)

  ⊓-greatest : ∀ X Y Z → Z ⊑ X → Z ⊑ Y → Z ⊑ (X ⊓ Y)
  ⊓-greatest X Y Z Z⊑X Z⊑Y .*⊑* = ∧-greatest (Z⊑X .*⊑*) (Z⊑Y .*⊑*)

  ⊓-infimum : Infimum _⊑_ _⊓_
  ⊓-infimum x y = x⊓y⊑x x y , x⊓y⊑y x y , ⊓-greatest x y

  _⊔_ : Elt → Elt → Elt
  (X ⊔ Y) .elem = 𝐂 (X .elem ∨ Y .elem)
  (X ⊔ Y) .closed = 𝐂-closure _

  x⊑x⊔y : ∀ X Y → X ⊑ (X ⊔ Y)
  x⊑x⊔y X Y .*⊑* = begin
      X .elem                   ≤⟨ x≤x∨y _ _ ⟩
      X .elem ∨ Y .elem         ≤⟨ 𝐂-unit _ ⟩
      𝐂 (X .elem ∨ Y .elem)    ∎
    where open PosetReasoning M.poset

  y⊑x⊔y : ∀ X Y → Y ⊑ (X ⊔ Y)
  y⊑x⊔y X Y .*⊑* = begin
      Y .elem                   ≤⟨ y≤x∨y _ _ ⟩
      X .elem ∨ Y .elem         ≤⟨ 𝐂-unit _ ⟩
      𝐂 (X .elem ∨ Y .elem)    ∎
    where open PosetReasoning M.poset

  ⊔-least : ∀ x y z → x ⊑ z → y ⊑ z → (x ⊔ y) ⊑ z
  ⊔-least X Y Z X⊑Z Y⊑Z .*⊑* = begin
      𝐂 (X .elem ∨ Y .elem)
    ≤⟨ 𝐂-mono (∨-least (X⊑Z .*⊑*) (Y⊑Z .*⊑*)) ⟩
      𝐂 (Z .elem)
    ≈⟨ Z .closed ⟩
      Z .elem
    ∎
    where open PosetReasoning M.poset

  ⊔-supremum : Supremum _⊑_ _⊔_
  ⊔-supremum X Y = x⊑x⊔y X Y , y⊑x⊔y X Y , ⊔-least X Y

  -- FIXME: this isn't the preservation property we need for the phase
  -- semantics
  η-preserve-∨ : ∀ x y → η (x ∨ y) ≃ (η x ⊔ η y)
  η-preserve-∨ x y .*≃* =
    M.antisym
      (𝐂-mono (∨-least
                (M.trans (𝐂-unit x) (x≤x∨y _ _))
                (M.trans (𝐂-unit _) (y≤x∨y _ _))))
      (⊔-least _ _ _ (η-mono (x≤x∨y _ _)) (η-mono (y≤x∨y _ _)) .*⊑*)

  ⟙ : Elt
  ⟙ .elem = ⊤
  ⟙ .closed = M.antisym (maximum _) (𝐂-unit _)

  ⟙-maximum : Maximum _⊑_ ⟙
  ⟙-maximum x .*⊑* = maximum _

  𝟘 : Elt
  𝟘 .elem = 𝐂 ⊥
  𝟘 .closed = 𝐂-closure _

  𝟘-minimum : Minimum _⊑_ 𝟘
  𝟘-minimum x .*⊑* = M.trans (𝐂-mono (minimum _)) (M.reflexive (x .closed))

------------------------------------------------------------------------------
-- Additional operators

module MonoidalBinOp
    {_□_ : Op₂ M.Carrier}
    (□-mono : Monotonic₂ _≤_ _≤_ _≤_ _□_)
    (□-unit : ε ≤ ε □ ε)
    (□-mult : ∀ {w x y z} → (w □ x) ∙ (y □ z) ≤ (w ∙ y) □ (x ∙ z))
  where

  _⊓_ : Elt → Elt → Elt
  X ⊓ Y = η (X .elem □ Y .elem)

  η-preserve-⊓ : ∀ {x y} → η (x □ y) ⊑ (η x ⊓ η y)
  η-preserve-⊓ .*⊑* = 𝐂-mono (□-mono (𝐂-unit _) (𝐂-unit _))

  ⊓-mono : Monotonic₂ _⊑_ _⊑_ _⊑_ _⊓_
  ⊓-mono X₁≤X₂ Y₁≤Y₂ = η-mono (□-mono (X₁≤X₂ .*⊑*) (Y₁≤Y₂ .*⊑*))

  ⊓-unit : 𝟙 ⊑ 𝟙 ⊓ 𝟙
  ⊓-unit .*⊑* = 𝐂-mono (M.trans □-unit (□-mono (𝐂-unit _) (𝐂-unit _)))

  ⊓-mult : ∀ {W X Y Z} → (W ⊓ X) ⊗ (Y ⊓ Z) ⊑ ((W ⊗ Y) ⊓ (X ⊗ Z))
  ⊓-mult {W} {X} {Y} {Z} .*⊑* = begin
      𝐂 (𝐂 (W .elem □ X .elem) ∙ 𝐂 (Y .elem □ Z .elem))
    ≤⟨ 𝐂-mono 𝐂-strong ⟩
      𝐂 (𝐂 (𝐂 (W .elem □ X .elem) ∙ (Y .elem □ Z .elem)))
    ≤⟨ 𝐂-mono (𝐂-mono 𝐂-strong') ⟩
      𝐂 (𝐂 (𝐂 ((W .elem □ X .elem) ∙ (Y .elem □ Z .elem))))
    ≤⟨ 𝐂-mono 𝐂-join ⟩
      𝐂 (𝐂 ((W .elem □ X .elem) ∙ (Y .elem □ Z .elem)))
    ≤⟨ 𝐂-join ⟩
      𝐂 ((W .elem □ X .elem) ∙ (Y .elem □ Z .elem))
    ≤⟨ 𝐂-mono □-mult ⟩
      𝐂 ((W .elem ∙ Y .elem) □ (X .elem ∙ Z .elem))
    ≤⟨ 𝐂-mono (□-mono (𝐂-unit _) (𝐂-unit _)) ⟩
      𝐂 (𝐂 (W .elem ∙ Y .elem) □ 𝐂 (X .elem ∙ Z .elem))
    ∎
    where open PosetReasoning M.poset

  ⊓-duplicate : (∀ {x} → x ≤ (x □ x)) → ∀ {X} → X ⊑ (X ⊓ X)
  ⊓-duplicate □-dup {X} .*⊑* = begin
      X .elem
    ≤⟨ □-dup ⟩
      X .elem □ X .elem
    ≤⟨ 𝐂-unit _ ⟩
      𝐂 (X .elem □ X .elem)
    ∎
    where open PosetReasoning M.poset

  ⊓-merge : (∀ {x} → (x □ x) ≤ x) → ∀ {X} → (X ⊓ X) ⊑ X
  ⊓-merge □-merge {X} .*⊑* = begin
      𝐂 (X .elem □ X .elem)
    ≤⟨ 𝐂-mono □-merge ⟩
      𝐂 (X .elem)
    ≈⟨ X .closed ⟩
      X .elem
    ∎
    where open PosetReasoning M.poset

module BinaryOp
    {_□M_       : Op₂ M.Carrier}
    (□M-mono    : ∀ {x₁ x₂ y₁ y₂} → x₁ ≤ x₂ → y₁ ≤ y₂ → x₁ □M y₁ ≤ x₂ □M y₂)
    (□M-distrib : ∀ {x y z} → x ∙ (y □M z) ≤ (x ∙ y) □M (x ∙ z))
    (□M-tidy    : ε □M ε ≤ ε)
  where

  -- This is the weak disjunction
  _⊔_ : Elt → Elt → Elt
  (X ⊔ Y) = η (X .elem □M Y .elem)

  ⊔-mono : Monotonic₂ _⊑_ _⊑_ _⊑_ _⊔_
  ⊔-mono X₁≤X₂ Y₁≤Y₂ = η-mono (□M-mono (X₁≤X₂ .*⊑*) (Y₁≤Y₂ .*⊑*))

  -- η-⊔ : ∀ {x y} → η (x □M y) ⊑ (η x ⊔ η y)
  -- η-⊔ .*⊑* = {!!}

{-
  -- Need P ≤ (P □M Q) and Q ≤ (P □M Q) and ⟘ □M ⟘ ≤ ⟘
  --
  -- Which are not true of addition or midpoint.
  --
  -- And they would give us a normal additive?
  □-strong : ∀ {P Q} → P □M 𝐂 Q ≤ 𝐂 (P □M Q)
  □-strong = M.residualʳ .to
    (M.trans □M-distrib
    (M.trans (□M-mono (M.mono M.refl {!!})
                      (M.mono M.refl (~-anti-mono (~-anti-mono {!!}))))
    (M.trans (□M-mono M.evalˡ M.evalʳ)
    {!!})))
-}

  -- A logic:
  --   1. Axiom   : P ⅋ P* ⇒ I
  --   2. Switch  : (P ⊗ Q) ⅋ R ⇒ P ⊗ (Q ⅋ R)
  --   3. Distrib : (P ⊓ Q) ⅋ R ⇒ (P ⅋ R) ⊓ (Q ⅋ R)
  --   4. Tidy    : I ⊓ I ⇒ I  or P ⊓ P ⇒ P

  -- Dual of distrib:
  --       (P ⊗ R) ⊔ (Q ⊗ R) ⇒ (P ⊔ Q) ⅋ R

  --


  -- Logic of something? This is sound for midpoint as ⊓, I think.
  --   Is it possible to prove (P ⊓ Q) ⅋ (R ⊔ S) ⇒ (P ⅋ R) ⊓ (Q ⅋ S)
  -- Maybe using projections?
  --
  -- Ross has contract P ⇒ P ⊔ P and medial instead of distrib.
  --
  -- But could also be derived from *-autonomy and monoidal?

  -- Alternative logic:
  --   3. Medial  : (P ⊓ Q) ⅋ (

  -- Does this also work with Chu? I think the distributivity doesn't work.

  -- What happens in each logic when we add the true additives back
  -- in? We see that they are sub-additives:
  --
  --   (P ⊔ Q)* ⅋ (P ∨ Q)
  -- → (P* ⊓ Q*) ⅋ (P ∨ Q)
  -- → (P* ⅋ (P ∨ Q)) ⊓ (Q* ⅋ (P ∨ Q))
  -- → (P* ⅋ P) ⊓ (Q* ⅋ Q)
  -- → I ⊓ I
  -- → I
  --
  --   (P ∧ Q)* ⅋ (P ⊓ Q)
  -- → (P* ∨ Q*) ⅋ (P ⊓ Q)
  -- → ((P* ∨ Q*) ⅋ P) ⊓ ((P* ∨ Q*) ⅋ Q)
  -- → (P* ⅋ P) ⊓ (Q* ⅋ Q)
  -- → I ⊓ I
  -- → I
  --
  -- For super-additives, we don't have distributivity of ⅋ wrt the
  -- weak additives, but do have projections:
  --
  --   (P ∨ Q)* ⅋ (P ⊔ Q)
  -- ⇒ (P* ∧ Q*) ⅋ (P ⊔ Q)
  -- ⇒ (P* ⅋ (P ⊔ Q)) ∧ (Q* ⅋ (P ⊔ Q))
  -- ⇒ (P* ⅋ P) ∧ (Q* ⅋ Q)
  -- ⇒ I ∧ I
  -- ⇒ I
  --
  --   (P ⊓ Q)* ⅋ (P ∧ Q)
  -- ⇒ (P* ⊔ Q*) ⅋ (P ∧ Q)
  -- ⇒ ((P* ⊔ Q*) ⅋ P) ∧ ((P* ⊔ Q*) ⅋ Q)
  -- ⇒ (P* ⅋ P) ∧ (Q* ⅋ Q)
  -- ⇒ I ∧ I
  -- ⇒ I
  --
  -- This gives two logics that are somewhat canonical, and have
  -- readings as 'midpoint' and 'addition'.

  ⊔-monoidal : (∀ {x₁ x₂ y₁ y₂} → (x₁ □M x₂) ∙ (y₁ □M y₂) ≤ (x₁ ∙ y₁) □M (x₂ ∙ y₂)) →
               ∀ {X₁ X₂ Y₁ Y₂} → (X₁ ⊔ X₂) ⊗ (Y₁ ⊔ Y₂) ⊑ (X₁ ⊗ Y₁) ⊔ (X₂ ⊗ Y₂)
  ⊔-monoidal □M-monoidal .*⊑* =
    M.trans (𝐂-mono 𝐂-strong)
    (M.trans (𝐂-mono (𝐂-mono 𝐂-strong'))
    (M.trans 𝐂-join
    (M.trans 𝐂-join
    (M.trans (𝐂-mono □M-monoidal)
    (𝐂-mono (□M-mono (𝐂-unit _) (𝐂-unit _)))))))

{-
  -- This isn't true!? unless it comes from monoidality?
  ⊔-assoc : (∀ {x y z} → ((x □M y) □M z) ≤ (x □M (y □M z))) →
            ∀ {X Y Z} → ((X ⊔ Y) ⊔ Z) ⊑ (X ⊔ (Y ⊔ Z))
  ⊔-assoc □-assoc {X} {Y} {Z} .*⊑* = begin
      𝐂 (𝐂 (X .elem □M Y .elem) □M Z .elem)
    ≤⟨ {!!} ⟩
      𝐂 (X .elem □M 𝐂 (Y .elem □M Z .elem))
    ∎
    where open PosetReasoning M.poset
-}

  contract : (∀ {x} → (x □M x) ≤ x) → ∀ {X} → (X ⊔ X) ⊑ X
  contract c {X} .*⊑* = M.trans (𝐂-mono c) (M.reflexive (X .closed))

  expand : (∀ {x} → x ≤ (x □M x)) → ∀ {X} → X ⊑ (X ⊔ X)
  expand exp .*⊑* = M.trans exp (𝐂-unit _)

  ⊓-monoidal-unit : ε ≤ (ε □M ε) → 𝟙 ⊑ 𝟙 ⊔ 𝟙
  ⊓-monoidal-unit □-monoidal-unit .*⊑* =
    ~-anti-mono (~-anti-mono (M.trans □-monoidal-unit (□M-mono (𝐂-unit _) (𝐂-unit _))))

  ⊔-tidy : ε ≈ ⟘ → 𝟙 ⊔ 𝟙 ⊑ 𝟙
  ⊔-tidy ε≈⟘ .*⊑* = ~-anti-mono (~-anti-mono (M.trans (□M-mono help help) □M-tidy))
    where open PosetReasoning M.poset
          help : (ε ⊸ ⟘) ⊸ ⟘ ≤ ε
          help = begin
              (ε ⊸ ⟘) ⊸ ⟘
            ≈˘⟨ M.identity .proj₂ _ ⟩
              ((ε ⊸ ⟘) ⊸ ⟘) ∙ ε
            ≤⟨ M.mono (M.anti-monoʳ (M.anti-monoʳ M.refl (M.reflexive ε≈⟘)) (M.reflexive (M.Eq.sym ε≈⟘)))
                      (M.residualʳ .to (M.reflexive (M.identity .proj₁ ε))) ⟩
              ((ε ⊸ ε) ⊸ ε) ∙ (ε ⊸ ε)
            ≤⟨ M.evalˡ ⟩
              ε
            ∎

  ⊔-distrib : ∀ {X Y Z} → X ⊗ (Y ⊔ Z) ⊑ (X ⊗ Y) ⊔ (X ⊗ Z)
  ⊔-distrib .*⊑* =
    M.trans (𝐂-mono 𝐂-strong)
    (M.trans 𝐂-join
    (M.trans (𝐂-mono □M-distrib)
    (𝐂-mono (□M-mono (𝐂-unit _) (𝐂-unit _)))))

  module projections (p1 : ∀ {x y} → x ≤ (x □M y)) (p2 : ∀ {x y} → y ≤ (x □M y)) where

    in₁ : ∀ {X Y} → X ⊑ (X ⊔ Y)
    in₁ .*⊑* = M.trans p1 (𝐂-unit _)
