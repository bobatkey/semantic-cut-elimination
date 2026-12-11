{-# OPTIONS --postfix-projections --safe --without-K #-}

module MALL.Frame where

open import Level using (suc; _⊔_)
open import Algebra.Ordered
open import Algebra using (_DistributesOver_)
open import Data.Product as Product using (_×_; _,_)
open import Relation.Binary.Bundles using (Poset)
open import Relation.Binary.Definitions

open import MALL.Model

record Frame c ℓ₁ ℓ₂ : Set (suc (c ⊔ ℓ₁ ⊔ ℓ₂)) where
  field
    Carrier : Set c
    _≈_     : Carrier → Carrier → Set ℓ₁
    _≲_     : Carrier → Carrier → Set ℓ₂

    I       : Carrier
    _⅋_     : Carrier → Carrier → Carrier
    _+_     : Carrier → Carrier → Carrier
    𝟘       : Carrier

    ⅋-isCommutativePomonoid  : IsCommutativePomonoid _≈_ _≲_ _⅋_ I
    ⅋-distrib-+              : _DistributesOver_ _≲_ _⅋_ _+_
    ⅋-distrib-𝟘              : ∀ {x} → (𝟘 ⅋ x) ≲ 𝟘

    +-mono                  : Monotonic₂ _≲_ _≲_ _≲_ _+_
    +-tidy                  : (I + I) ≲ I
    𝟘≲I                     : 𝟘 ≲ I

  open IsCommutativePomonoid ⅋-isCommutativePomonoid public
    using
      ( isPreorder
      ; isPartialOrder
      ; refl
      ; reflexive
      ; trans
      ; antisym
      ; isEquivalence
      ; setoid
      ; module Eq
      )
    renaming
      ( isMagma               to ⅋-isMagma
      ; isSemigroup           to ⅋-isSemigroup
      ; isMonoid              to ⅋-isMonoid
      ; isPromagma            to ⅋-isPromagma
      ; isProsemigroup        to ⅋-isProsemigroup
      ; isPromonoid           to ⅋-isPromonoid
      ; isPomagma             to ⅋-isPomagma
      ; isPosemigroup         to ⅋-isPosemigroup
      ; isPomonoid            to ⅋-isPomonoid
      ; ∙-cong                to ⅋-cong
      ; ∙-congˡ               to ⅋-congˡ
      ; ∙-congʳ               to ⅋-congʳ
      ; mono                  to ⅋-mono
      ; monoˡ                 to ⅋-monoˡ
      ; monoʳ                 to ⅋-monoʳ
      ; assoc                 to ⅋-assoc
      ; identity              to ⅋-identity
      ; identityˡ             to ⅋-identityˡ
      ; identityʳ             to ⅋-identityʳ
      ; comm                  to ⅋-comm
      )

  poset : Poset _ _ _
  poset = record { isPartialOrder = isPartialOrder }

  +-isPomagma : IsPomagma _≈_ _≲_ _+_
  +-isPomagma = record
    { isPartialOrder = isPartialOrder
    ; mono = +-mono
    }

  +-pomagma : Pomagma _ _ _
  +-pomagma = record { isPomagma = +-isPomagma }

module FrameModel {a ℓ₁ ℓ₂} (frame : Frame a ℓ₁ ℓ₂) where

  import Algebra.Ordered.Construction.LowerSet
  import Algebra.Ordered.Construction.ZeroPlusIdeal
  import Algebra.Ordered.Construction.Chu

  open Frame frame

  module L where
    open Algebra.Ordered.Construction.LowerSet poset public
    open DayCommutative ⅋-isCommutativePomonoid public
      renaming
        ( _∙_             to _⅋_
        ; ∙-mono          to ⅋-mono
        ; ∙-monoˡ         to ⅋-monoˡ
        ; ∙-monoʳ         to ⅋-monoʳ
        ; ∙-cong          to ⅋-cong
        ; ∙-congˡ         to ⅋-congˡ
        ; ∙-congʳ         to ⅋-congʳ
        ; ∙-assoc         to ⅋-assoc
        ; ∙-identity      to ⅋-identity
        ; ∙-identityˡ     to ⅋-identityˡ
        ; ∙-identityʳ     to ⅋-identityʳ
        ; ∙-isPomonoid    to ⅋-isPomonoid
        )

  module I where
    open Algebra.Ordered.Construction.ZeroPlusIdeal +-pomagma 𝟘 public
    open DayCommutative ⅋-isCommutativePomonoid ⅋-distrib-+ ⅋-distrib-𝟘 public
      renaming
        ( _∙_             to _⅋_
        ; ∙-mono          to ⅋-mono
        ; ∙-comm          to ⅋-comm
        ; ∙-assoc         to ⅋-assoc
        ; ∙-identityˡ     to ⅋-identityˡ
        ; ∙-identityʳ     to ⅋-identityʳ
        )

  open I
    public
    using
      ( Ideal
      ; ICarrier
      ; ≤-closed
      ; ∨-closed
      ; _≤_
      ; *≤*
      )

  module C where
    private
      module C where
        open Algebra.Ordered.Construction.Chu.Construction
              I.⊸-∙-isResiduatedCommutativePomonoid
              I.∧-⊤-isBoundedMeetSemilattice
              I.∨-⊥-isBoundedJoinSemilattice
              I.ε
          public

    open C public

    mix : C.ε C.≈ C.¬ C.ε
    mix .Product.proj₁ .C.fpos = I.≤-refl
    mix .Product.proj₁ .C.fneg = I.≤-refl
    mix .Product.proj₂ .C.fpos = I.≤-refl
    mix .Product.proj₂ .C.fneg = I.≤-refl

  open C public using (Chu)

  model : Model (suc (suc (a ⊔ ℓ₂))) (a ⊔ ℓ₂) (a ⊔ ℓ₂)
  model .Model.Carrier = C.Chu
  model .Model._≈_ = C._≈_
  model .Model._≲_ = C._≤_
  model .Model.¬ = C.¬
  model .Model.I = C.ε
  model .Model._⊗_ = C._⊗_
  model .Model._&_ = C._&_
  model .Model.⊤ = C.⊤
  model .Model.mix = C.mix
  model .Model.&-⊤-isBoundedMeet = C.&-⊤-isBoundedMeet
  model .Model.⊗-isCommutativePomonoid = C.⊗-isCommutativePomonoid
  model .Model.⊗-isStarAutonomous = C.⊗-isStarAutonomous

  embed : Carrier → Chu
  embed x = C.embed (I.η x)
