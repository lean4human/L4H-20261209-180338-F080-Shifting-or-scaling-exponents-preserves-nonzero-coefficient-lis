import Target

/-!
Multiplying by `X ^ s` moves every exponent `n` to `n + s`, and substituting `X ^ k` with `k ≥ 1`
moves it to `n * k`. Both maps are strictly increasing on exponents and keep each coefficient, so the
sorted support is carried to the sorted support and the list of nonzero coefficients is unchanged.
Neither operation sends a nonzero polynomial to zero, so almost palindromicity is preserved too.
-/

open Polynomial

/-- If `q` has the support of `p` moved by a strictly increasing embedding `f`, with matching
coefficients, then both polynomials have the same nonzero coefficient list. -/
theorem ShiftScaleProof.nonzeroCoeffs_eq_of_map (p q : Polynomial ℤ) (f : ℕ ↪ ℕ) (hf : StrictMono f)
    (hsupp : q.support = p.support.map f) (hcoeff : ∀ n, q.coeff (f n) = p.coeff n) :
    nonzeroCoeffs q = nonzeroCoeffs p := by
  unfold nonzeroCoeffs
  rw [hsupp, ← Finset.map_sort f p.support (· ≤ ·) (· ≤ ·)
    (fun a _ b _ => hf.le_iff_le.symm), List.map_map]
  have h : q.coeff ∘ f = p.coeff := funext fun n => hcoeff n
  rw [h]

theorem ShiftScaleProof.addRight_strictMono (s : ℕ) : StrictMono (addRightEmbedding s) := by
  intro a b h
  simp only [addRightEmbedding_apply]
  omega

theorem ShiftScaleProof.support_X_pow_mul_eq (p : Polynomial ℤ) (s : ℕ) :
    (X ^ s * p).support = p.support.map (addRightEmbedding s) := by
  ext n
  simp only [Finset.mem_map, mem_support_iff, coeff_X_pow_mul', addRightEmbedding_apply]
  constructor
  · intro h
    split_ifs at h with hs
    · exact ⟨n - s, h, Nat.sub_add_cancel hs⟩
    · exact absurd rfl h
  · rintro ⟨a, ha, rfl⟩
    rw [if_pos (Nat.le_add_left s a), Nat.add_sub_cancel]
    exact ha

theorem ShiftScaleProof.coeff_X_pow_mul_shift (p : Polynomial ℤ) (s n : ℕ) :
    (X ^ s * p).coeff (addRightEmbedding s n) = p.coeff n := by
  rw [addRightEmbedding_apply]
  exact coeff_X_pow_mul p s n

/-- Multiplication of exponents by a positive `k`. -/
def ShiftScaleProof.mulRightEmb (k : ℕ) (hk : 0 < k) : ℕ ↪ ℕ :=
  ⟨fun n => n * k, fun a b h => Nat.eq_of_mul_eq_mul_right hk h⟩

theorem ShiftScaleProof.mulRightEmb_apply (k : ℕ) (hk : 0 < k) (n : ℕ) : mulRightEmb k hk n = n * k := rfl

theorem ShiftScaleProof.mulRightEmb_strictMono (k : ℕ) (hk : 0 < k) : StrictMono (mulRightEmb k hk) := by
  intro a b h
  rw [mulRightEmb_apply, mulRightEmb_apply]
  exact Nat.mul_lt_mul_of_pos_right h hk

theorem ShiftScaleProof.support_expand_eq (p : Polynomial ℤ) (k : ℕ) (hk : 0 < k) :
    (expand ℤ k p).support = p.support.map (mulRightEmb k hk) := by
  ext n
  simp only [Finset.mem_map, mem_support_iff, coeff_expand hk, mulRightEmb_apply]
  constructor
  · intro h
    split_ifs at h with hd
    · exact ⟨n / k, h, Nat.div_mul_cancel hd⟩
    · exact absurd rfl h
  · rintro ⟨a, ha, rfl⟩
    rw [if_pos (dvd_mul_left k a), Nat.mul_div_cancel a hk]
    exact ha

theorem ShiftScaleProof.coeff_expand_scale (p : Polynomial ℤ) (k : ℕ) (hk : 0 < k) (n : ℕ) :
    (expand ℤ k p).coeff (mulRightEmb k hk n) = p.coeff n := by
  rw [mulRightEmb_apply]
  exact coeff_expand_mul hk p n

open ShiftScaleProof Polynomial in
theorem wishpool_solution : wishpool_target_prop := by
  intro p
  refine ⟨fun s => ?_, fun k hk => ?_⟩
  · dsimp only
    have hnz : nonzeroCoeffs (X ^ s * p) = nonzeroCoeffs p :=
      nonzeroCoeffs_eq_of_map p _ (addRightEmbedding s) (addRight_strictMono s)
        (support_X_pow_mul_eq p s) (coeff_X_pow_mul_shift p s)
    have hzero : X ^ s * p = 0 ↔ p = 0 :=
      ⟨fun h => (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ X_ne_zero),
        fun h => by rw [h, mul_zero]⟩
    refine ⟨hnz, ?_⟩
    simp only [almostPalindromic, ne_eq, hzero, hnz]
  · dsimp only
    have hk0 : 0 < k := by omega
    rw [← expand_eq_comp_X_pow]
    have hnz : nonzeroCoeffs (expand ℤ k p) = nonzeroCoeffs p :=
      nonzeroCoeffs_eq_of_map p _ (mulRightEmb k hk0) (mulRightEmb_strictMono k hk0)
        (support_expand_eq p k hk0) (coeff_expand_scale p k hk0)
    refine ⟨hnz, ?_⟩
    simp only [almostPalindromic, ne_eq, expand_eq_zero hk0, hnz]
