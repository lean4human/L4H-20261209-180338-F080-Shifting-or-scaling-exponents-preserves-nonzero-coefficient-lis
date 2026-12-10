import Mathlib

-- note.tex, after (products), orders the nonzero coefficients by increasing degree.
noncomputable def nonzeroCoeffs (p : Polynomial ℤ) : List ℤ :=
  (p.support.sort (· ≤ ·)).map p.coeff

-- note.tex, after (products), defines almost palindromicity for nonzero polynomials.
def almostPalindromic (p : Polynomial ℤ) : Prop :=
  p ≠ 0 ∧ (nonzeroCoeffs p).Palindrome

def wishpool_target_prop : Prop :=
  ∀ p : Polynomial ℤ,
    (∀ s : ℕ,
      let shifted := Polynomial.X ^ s * p
      nonzeroCoeffs shifted = nonzeroCoeffs p ∧
        (almostPalindromic shifted ↔ almostPalindromic p)) ∧
    (∀ k : ℕ, 1 ≤ k →
      let substituted := p.comp (Polynomial.X ^ k)
      nonzeroCoeffs substituted = nonzeroCoeffs p ∧
        (almostPalindromic substituted ↔ almostPalindromic p))
