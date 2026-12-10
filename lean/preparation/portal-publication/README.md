# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Shifting or scaling exponents preserves nonzero coefficient lists

## Original statement

    For any $p\in\mathbb Z[q]$, its ordered nonzero coefficient list is obtained by reading its coefficients in increasing degree and omitting the zeros. The zero polynomial gives the empty list. A polynomial is almost palindromic if it is nonzero and this list is a palindrome.
    
    For every $p\in\mathbb Z[q]$ and every integer $s\ge0$, the list for $q^s p(q)$ equals the list for $p(q)$, and $q^s p(q)$ is almost palindromic if and only if $p(q)$ is. For every $p\in\mathbb Z[q]$ and every integer $k\ge1$, the list for $p(q^k)$ equals the list for $p(q)$, and $p(q^k)$ is almost palindromic if and only if $p(q)$ is.

## Source or original work

    Mathesis: okada-2020-premerged-determinant-nonpalindromic, version 3.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23927423-almost-palindromicity-of-okada-s-pre-merged-determinants/blob/c637782670bc88601fbd86d1ada00baae5a5168d/versions/v3/manuscript/okada-premerged-v3/note.tex
    Statement location: quote_1: bytes 20819..21127 sha256 d1b7e27d8d963c8732fa0f41559b129c5376ec16b6b1efc56b6e0b31648eee4f
    Mathesis target: mathesis-papers/10.5281-zenodo.23927423-almost-palindromicity-of-okada-s-pre-merged-determinants/direct-c7ea59027b70fcbb1050cdcd
    Source SHA-256: d811b5724986db4b7ed6c06704658706922695318f7b1e390fec96100efa7c1b
    Target SHA-256: 69e5701fd704d771ed3be836cdefae9eecc152175e19e9f7ee3311d84a9f90c4
    Public package SHA-256: d11f0283230f060f417b3d3596222b9246ebc52d4722cec95ccc65c83a256eb5

## Definitions and assumptions

    definitions: The ordered nonzero coefficient list consists of all nonzero coefficients read in increasing degree. A nonzero polynomial is almost palindromic when that list is a palindrome. The two operations are multiplication by $q^s$ and substitution $q\mapsto q^k$.
    
    domains: $p$ is an integer polynomial in $q$. $s$ and $k$ are integers subject to the stated bounds.
    
    quantifiers: For each integer polynomial $p$, assert the invariance under multiplication for every $s\ge0$, and independently the invariance under substitution for every $k\ge1$.
    
    assumptions: $s\ge0$ for the multiplication statement and $k\ge1$ for the substitution statement. The transformations act on the whole polynomial.
    
    boundaries: $s=0$ and $k=1$ give the identity. The list of the zero polynomial is empty and the source's almost-palindromicity predicate requires a nonzero polynomial. The substitution parameter $k=0$ is outside the range.
    
    nonvacuity: The nonzero polynomial $P=q+3q^2+4q^3+4q^4+2q^5+q^6$ displayed after Theorem 1 is an instance, for example at $s=1$ and $k=2$.
    
    prerequisites: The transformations send an exponent $j$ to $s+j$ or $kj$, respectively. Each exponent map is strictly increasing under the stated bounds, so no nonzero terms collide and their order is preserved.
