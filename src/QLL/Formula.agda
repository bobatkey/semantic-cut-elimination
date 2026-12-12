{-# OPTIONS --postfix-projections --safe #-}

module QLL.Formula {a} (Atom : Set a) where

infix 20 `+_
infix 20 `-_
infix 15 `¬_
infixl 10 _`⅋_ _`⊗_ _`⊔_ _`⊓_ _`⊕_ _`&_

data formula : Set a where
  `+_   : Atom → formula
  `-_   : Atom → formula
  `I    : formula
  _`⊗_  : formula → formula → formula
  _`⅋_  : formula → formula → formula
  _`⊕_  : formula → formula → formula
  _`&_  : formula → formula → formula
  _`⊔_  : formula → formula → formula
  _`⊓_  : formula → formula → formula

`¬_ : formula → formula
`¬ (`+ a) = `- a
`¬ (`- a) = `+ a
`¬ `I = `I
`¬ (P `⊗ Q) = (`¬ P) `⅋ (`¬ Q)
`¬ (P `⅋ Q) = (`¬ P) `⊗ (`¬ Q)
`¬ (P `⊕ Q) = (`¬ P) `& (`¬ Q)
`¬ (P `& Q) = (`¬ P) `⊕ (`¬ Q)
`¬ (P `⊔ Q) = (`¬ P) `⊓ (`¬ Q)
`¬ (P `⊓ Q) = (`¬ P) `⊔ (`¬ Q)

infixr 9 _`⊸_

_`⊸_ : formula → formula → formula
P `⊸ Q = `¬ P `⅋ Q
