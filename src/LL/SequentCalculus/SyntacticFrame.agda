{-# OPTIONS --postfix-projections --safe #-}

module LL.SequentCalculus.SyntacticFrame {a} (Atom : Set a) where

open import Algebra using (Associative; Identity; Commutative)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary
  using (Reflexive; Symmetric; Transitive; IsEquivalence; _⇒_; IsPreorder;
         IsPartialOrder; Antisymmetric; Monotonic₂)
open import Algebra.Ordered
  using (IsCommutativePomonoid; IsPomonoid; IsPosemigroup; IsPomagma)

open import LL.Formula Atom
open import LL.SequentCalculus Atom
open import LL.Frame Atom

_≤_ : sequent → sequent → Set a
Γ₁ ≤ Γ₂ = ∀ {Δ} → ⊢ Γ₂ , Δ → ⊢ Γ₁ , Δ

≤-refl : Reflexive _≤_
≤-refl π = π

≤-trans : Transitive _≤_
≤-trans ϕ ψ π = ϕ (ψ π)

_≈_ : sequent → sequent → Set a
Γ ≈ Δ = Γ ≤ Δ × Δ ≤ Γ

≈-refl : Reflexive _≈_
≈-refl .proj₁ = ≤-refl
≈-refl .proj₂ = ≤-refl

≈-sym : Symmetric _≈_
≈-sym (ϕ , ψ) .proj₁ = ψ
≈-sym (ϕ , ψ) .proj₂ = ϕ

≈-trans : Transitive _≈_
≈-trans (ϕ₁ , ϕ₂) (ψ₁ , ψ₂) .proj₁ = ≤-trans ϕ₁ ψ₁
≈-trans (ϕ₁ , ϕ₂) (ψ₁ , ψ₂) .proj₂ = ≤-trans ψ₂ ϕ₂

≈-isEquivalence : IsEquivalence _≈_
≈-isEquivalence = record { refl = ≈-refl ; sym = ≈-sym ; trans = ≈-trans }

≤-reflexive : _≈_ ⇒ _≤_
≤-reflexive (ϕ , _) = ϕ

≤-isPreorder : IsPreorder _≈_ _≤_
≤-isPreorder = record
  { isEquivalence = ≈-isEquivalence ; reflexive = ≤-reflexive ; trans = ≤-trans }

≤-antisym : Antisymmetric _≈_ _≤_
≤-antisym ϕ ψ = ϕ , ψ

≤-isPartialOrder : IsPartialOrder _≈_ _≤_
≤-isPartialOrder = record { isPreorder = ≤-isPreorder ; antisym = ≤-antisym }

∙-mono : Monotonic₂ _≤_ _≤_ _≤_ _,_
∙-mono {Γ₁}{Γ₂}{Δ₁}{Δ₂} Γ₁≤Γ₂ Δ₁≤Δ₂ {Ξ} π =
  `struct (Γ₁≤Γ₂ (`struct (`struct (`struct (Δ₁≤Δ₂ (`struct (`struct π (`inl `swap)) `assoc)) `assoc⁻¹) (`inl `swap)) `assoc)) `assoc⁻¹

∙-isPomagma : IsPomagma _≈_ _≤_ _,_
∙-isPomagma = record { isPartialOrder = ≤-isPartialOrder ; mono = ∙-mono }

∙-assoc : Associative _≈_ _,_
∙-assoc x y z .proj₁ π = `struct π (`inl `assoc⁻¹)
∙-assoc x y z .proj₂ π = `struct π (`inl `assoc)

∙-isPosemigroup : IsPosemigroup _≈_ _≤_ _,_
∙-isPosemigroup = record { isPomagma = ∙-isPomagma ; assoc = ∙-assoc }

∙-identity : Identity _≈_ ε _,_
∙-identity .proj₁ x .proj₁ π = `struct π (`inl `lunit⁻¹)
∙-identity .proj₁ x .proj₂ π = `struct π (`inl `lunit)
∙-identity .proj₂ x .proj₁ π = `struct π (`inl `runit⁻¹)
∙-identity .proj₂ x .proj₂ π = `struct π (`inl `runit)

∙-isPomonoid : IsPomonoid _≈_ _≤_ _,_ ε
∙-isPomonoid = record { isPosemigroup = ∙-isPosemigroup ; identity = ∙-identity }

∙-comm : Commutative _≈_ _,_
∙-comm x y .proj₁ π = `struct π (`inl `swap)
∙-comm x y .proj₂ π = `struct π (`inl `swap)

∙-isCommutativePomonoid : IsCommutativePomonoid _≈_ _≤_ _,_ ε
∙-isCommutativePomonoid = record { isPomonoid = ∙-isPomonoid ; comm = ∙-comm }

syntacticFrame : LLFrame a a a
syntacticFrame = record
                  { isCommutativePomonoid = ∙-isCommutativePomonoid
                  ; atom = λ a → [ `- a ]
                  }
