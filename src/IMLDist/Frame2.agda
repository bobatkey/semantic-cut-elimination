{-# OPTIONS --postfix-projections --safe #-}

module IMLDist.Frame2 {a} (Atom : Set a) where

open import Level using (suc; _⊔_)
open import Data.Product using (Σ-syntax; _×_)
open import Relation.Binary using (Rel; IsPartialOrder; Poset)
open import IMLDist.Model Atom using (IMLDistModel)

record Frame c ℓ₁ ℓ₂ : Set (a ⊔ suc (c ⊔ ℓ₁ ⊔ ℓ₂)) where
  field
    Carrier : Set c
    _≈_     : Rel Carrier ℓ₁
    _≤_     : Rel Carrier ℓ₂

    isPartialOrder : IsPartialOrder _≈_ _≤_

    atom : Atom → Carrier → Set (c ⊔ ℓ₂)
    atom-≤ : ∀ {at x y} → x ≤ y → atom at y → atom at x

    -- the “coverage”
    Cover   : Carrier → Set (c ⊔ ℓ₂)
    Cover-≤ : ∀ {x y} → x ≤ y → Cover y → Cover x        -- 'Cover' is a lower set
    Elem    : ∀ x → Cover x → Carrier → Set (c ⊔ ℓ₂)
    Elem-≤  : ∀ {x y z} c (x≤y : x ≤ y) → Elem x (Cover-≤ x≤y c) z → Elem y c z

    -- Covers actually cover, which yields distributivity and a
    -- HeytingAlgebra
    isCover : ∀ {x y} c → Elem x c y → y ≤ x

    -- The relation for the modality
    R : Carrier → Carrier → Set (c ⊔ ℓ₂)
    R-≤ : ∀ {x y z} → x ≤ y → R y z → R x z

    -- Distribution of R and the Cover
    Cover-R : ∀ {x z} → R x z → Cover z → Cover x
    Elem-R : ∀ {x y z c} (r : R x z) → Elem x (Cover-R r c) y →
         Σ[ y' ∈ Carrier ] (Elem z c y' × R y y')

  open IsPartialOrder isPartialOrder

  poset : Poset c ℓ₁ ℓ₂
  poset = record { isPartialOrder = isPartialOrder }

module _ {c} {ℓ₁} {ℓ₂} (F : Frame c ℓ₁ ℓ₂) where

  module F = Frame F

  import Algebra.Ordered.Construction.LowerSet F.poset as L
  module LR = L.RelationalModality F.R F.R-≤
  import Algebra.Ordered.Construction.Covered F.poset F.Cover F.Cover-≤ F.Elem F.Elem-≤ as Cl
  open Cl.StrongProduct F.isCover using (𝐂-isStrongClosureOp)
  open Cl.UnaryDistributivity F.R F.R-≤ F.Cover-R F.Elem-R using (distribute)
  import Algebra.Ordered.Construction.Closed.HeytingAlgebra L.heytingAlgebra 𝐂-isStrongClosureOp as M

  ◯ : M.Elt → M.Elt
  ◯ X = M.η (LR.◯ (X .M.Elt.elt))

  ◯-mono : ∀ {x y} → x M.≤ y → ◯ x M.≤ ◯ y
  ◯-mono x≤y = M.η-mono (LR.◯-mono (x≤y .M._≤_.*≤*))

  ◯-⊥ : ◯ M.⊥ M.≤ M.⊥
  ◯-⊥ .M._≤_.*≤* =
    L.≤-trans (Cl.𝐂-mono (distribute _))
   (L.≤-trans Cl.𝐂-join
             (Cl.𝐂-mono LR.◯-⊥))

  ◯-∨ : ∀ x y → ◯ (x M.∨ y) M.≤ (◯ x M.∨ ◯ y)
  ◯-∨ x y .M._≤_.*≤* =
    L.≤-trans (Cl.𝐂-mono (distribute _))
    (L.≤-trans Cl.𝐂-join
    (L.≤-trans (Cl.𝐂-mono (LR.◯-∨ _ _))
               (Cl.𝐂-mono (L.∨-least (L.≤-trans Cl.𝐂-unit L.x≤x∨y)
                                      (L.≤-trans Cl.𝐂-unit L.y≤x∨y)))))

  atom₀ : Atom → L.LowerSet
  atom₀ at .L.LowerSet.ICarrier = F.atom at
  atom₀ at .L.LowerSet.≤-closed = F.atom-≤

  atom : Atom → M.Elt
  atom at = M.η (atom₀ at)

  model : IMLDistModel (suc (c ⊔ ℓ₂)) (c ⊔ ℓ₂) (c ⊔ ℓ₂)
  model = record
           { isHeytingAlgebra = M.isHeytingAlgebra
           ; ◯ = ◯
           ; ◯-mono = ◯-mono
           ; ◯-∨ = ◯-∨
           ; ◯-⊥ = ◯-⊥
           ; atom = atom
           }
