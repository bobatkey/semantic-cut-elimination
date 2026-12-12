{-# OPTIONS --postfix-projections --safe #-}

module QLL.DeepInference.SyntacticFrame {a} (Atom : Set a) where

open import Algebra using (Associative; Identity; Commutative)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary
  using (Reflexive; Symmetric; Transitive; IsEquivalence; _⇒_; IsPreorder;
         IsPartialOrder; Antisymmetric; Monotonic₂; Poset)
open import Algebra.Ordered
  using (IsCommutativePomonoid; IsPomonoid; IsPosemigroup; IsPomagma)

open import QLL.Formula Atom
open import QLL.DeepInference Atom
open import QLL.Frame Atom

_≤_ : formula → formula → Set a
P ≤ Q = P ⟶* Q

≤-refl : Reflexive _≤_
≤-refl = stop

≤-trans : Transitive _≤_
≤-trans stop ψ = ψ
≤-trans (ρ step ϕ) ψ = ρ step ≤-trans ϕ ψ

-- FIXME: the following to HERE ought to be genericaly defined

_≈_ : formula → formula → Set a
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

≤-poset : Poset a a a
≤-poset = record { isPartialOrder = ≤-isPartialOrder }

-- HERE

⅋-left : ∀ {P Q R} → P ≤ Q → (P `⅋ R) ≤ (Q `⅋ R)
⅋-left stop = stop
⅋-left (x step ϕ) = `⅋-left x step ⅋-left ϕ

⅋-right : ∀ {P Q R} → P ≤ Q → (R `⅋ P) ≤ (R `⅋ Q)
⅋-right stop = stop
⅋-right (x step ϕ) = `⅋-right x step ⅋-right ϕ

⅋-mono : Monotonic₂ _≤_ _≤_ _≤_ _`⅋_
⅋-mono ϕ ψ = ≤-trans (⅋-left ϕ) (⅋-right ψ)

⅋-assoc : Associative _≈_ _`⅋_
⅋-assoc P Q R .proj₁ = `equiv `⅋-assoc step stop
⅋-assoc P Q R .proj₂ = `equiv⁻¹ `⅋-assoc step stop

⅋-identity : Identity _≈_ `I _`⅋_
⅋-identity .proj₁ P .proj₁ = `equiv `⅋-comm step `equiv `⅋-identityʳ step stop
⅋-identity .proj₁ P .proj₂ = `equiv⁻¹ `⅋-identityʳ step `equiv⁻¹ `⅋-comm step stop
⅋-identity .proj₂ P .proj₁ = `equiv `⅋-identityʳ step stop
⅋-identity .proj₂ P .proj₂ = `equiv⁻¹ `⅋-identityʳ step stop

⅋-isPomagma : IsPomagma _≈_ _≤_ _`⅋_
⅋-isPomagma = record { isPartialOrder = ≤-isPartialOrder ; mono = ⅋-mono }

⅋-isPosemigroup : IsPosemigroup _≈_ _≤_ _`⅋_
⅋-isPosemigroup = record { isPomagma = ⅋-isPomagma ; assoc = ⅋-assoc }

⅋-isPomonoid : IsPomonoid _≈_ _≤_ _`⅋_ `I
⅋-isPomonoid = record { isPosemigroup = ⅋-isPosemigroup ; identity = ⅋-identity }

⅋-comm : Commutative _≈_ _`⅋_
⅋-comm P Q .proj₁ = `equiv `⅋-comm step stop
⅋-comm P Q .proj₂ = `equiv `⅋-comm step stop

⅋-isCommutativePomonoid : IsCommutativePomonoid _≈_ _≤_ _`⅋_ `I
⅋-isCommutativePomonoid = record { isPomonoid = ⅋-isPomonoid ; comm = ⅋-comm }

&-left : ∀ {P Q R} → P ≤ Q → (P `& R) ≤ (Q `& R)
&-left stop = stop
&-left (x step π) = `&-left x step &-left π

&-right : ∀ {P Q R} → P ≤ Q → (R `& P) ≤ (R `& Q)
&-right stop = stop
&-right (x step ϕ) = `&-right x step &-right ϕ

&-mono : Monotonic₂ _≤_ _≤_ _≤_ _`&_
&-mono ϕ ψ = ≤-trans (&-left ϕ) (&-right ψ)

⊗-left : ∀ {P Q R} → P ≤ Q → (P `⊗ R) ≤ (Q `⊗ R)
⊗-left stop = stop
⊗-left (x step ϕ) = `⊗-left x step ⊗-left ϕ

⊗-right : ∀ {P Q R} → P ≤ Q → (R `⊗ P) ≤ (R `⊗ Q)
⊗-right stop = stop
⊗-right (x step ϕ) = `⊗-right x step ⊗-right ϕ

`⊗-mono : Monotonic₂ _≤_ _≤_ _≤_ _`⊗_
`⊗-mono ϕ ψ = ≤-trans (⊗-left ϕ) (⊗-right ψ)

⊓-left : ∀ {P Q R} → P ≤ Q → (P `⊓ R) ≤ (Q `⊓ R)
⊓-left stop = stop
⊓-left (x step ϕ) = `⊓-left x step ⊓-left ϕ

⊓-right : ∀ {P Q R} → P ≤ Q → (R `⊓ P) ≤ (R `⊓ Q)
⊓-right stop = stop
⊓-right (x step ϕ) = `⊓-right x step ⊓-right ϕ

`⊓-mono : Monotonic₂ _≤_ _≤_ _≤_ _`⊓_
`⊓-mono ϕ ψ = ≤-trans (⊓-left ϕ) (⊓-right ψ)

syntacticFrame : LLFrame a a a
syntacticFrame = record
                  { isCommutativePomonoid = ⅋-isCommutativePomonoid
                  ; atom = λ a → `- a
                  ; _⊓_ = _`⊔_
                  ; ⊓-idem = λ {x} → `basic `idem step stop
                  -- ; ⊓-mono = `⊓-mono
                  -- ; ⊓-distrib = λ {x} {y} {z} → `basic `distrib-⊓ step stop
                  -- ; ⊓-tidy = `basic `tidy-⊓ step stop
                  }
