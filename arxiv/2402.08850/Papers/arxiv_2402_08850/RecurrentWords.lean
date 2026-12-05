module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard de Mathan, "Simultaneous
   Diophantine approximation with a divisibility condition", arXiv:2402.08850,
   https://arxiv.org/abs/2402.08850, DOI: https://doi.org/10.5802/jtnb.1303. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08850.ApproximationSequences

import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# Recurrent Coefficient Words and Divisibility in Simultaneous Approximation

Determinant sequences `(2.1)`, recurrence ratio and multiplicative denominator growth lemmas,
common-divisor bound, Theorem 1.3 on `(Ldiv2)` from recurrent coefficient words, `(1.9)`, and
Corollary 1.4 on the pair Lagrange constant from Bernard de Mathan, *Simultaneous Diophantine
approximation with a divisibility condition* (`arXiv:2402.08850`,
`main.tex`).

## Main declarations

- `(2.1)`: `detX`, `detX_def`, `detY`, `detY_def`, `detZ`, `detZ_def`.
- Lemma 2.1: `lemma_2_1_bounds`, `lemma_2_1_ne_zero`.
- Lemma 2.2: `lemma_2_2_ratio_eq`, `exists_linear_comb_shift`, `lemma_2_2_growth`.
- Lemma 2.3: `lemma_2_3_gcd_dvd`.
- Theorem 1.3, `(1.9)`, & Corollary 1.4: `theorem_1_3`, `theorem_1_3_exists`,
  `theorem_1_3_of_isRecurrentOneSided`, `frequently_mul_max_distInt_le_of_recurrent`,
  `corollary_1_4`.

## Source correspondence & errata

- `main.tex`, Section 1 (lines 130–148) and Section 2
  (lines 169–293): `(1.8)–(1.10)`, `(2.1)–(2.16)`, Lemma 2.1, Lemma 2.2, Lemma 2.3, Theorem 1.3,
  Corollary 1.4.
- Source discrepancies: None.
-/

public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2402_08850

/-! ### 1. Determinant sequences -/

/-- Determinant `x_{m,k}` with rows `(q (m - i), r (m - i), q (k - i))` for `i = 0, 1, 2`. -/
def detX (q r : ℕ → ℤ) (m k : ℕ) : ℤ := (Matrix.of fun i j : Fin 3 ↦
  match j with | 0 => q (m - (i : ℕ)) | 1 => r (m - (i : ℕ)) | 2 => q (k - (i : ℕ))).det

/-- Definitional equality for `detX`. -/
theorem detX_def (q r : ℕ → ℤ) (m k : ℕ) : detX q r m k = (Matrix.of fun i j : Fin 3 ↦
    match j with | 0 => q (m - (i : ℕ)) | 1 => r (m - (i : ℕ)) | 2 => q (k - (i : ℕ))).det := by
  rfl

/-- Determinant `y_{m,k}` with rows `(q (m - i), r (m - i), r (k - i))` for `i = 0, 1, 2`. -/
def detY (q r : ℕ → ℤ) (m k : ℕ) : ℤ := (Matrix.of fun i j : Fin 3 ↦
  match j with | 0 => q (m - (i : ℕ)) | 1 => r (m - (i : ℕ)) | 2 => r (k - (i : ℕ))).det

/-- Definitional equality for `detY`. -/
theorem detY_def (q r : ℕ → ℤ) (m k : ℕ) : detY q r m k = (Matrix.of fun i j : Fin 3 ↦
    match j with | 0 => q (m - (i : ℕ)) | 1 => r (m - (i : ℕ)) | 2 => r (k - (i : ℕ))).det := by
  rfl

/-- Determinant `z_{m,k}` with rows `(q (m - i), r (m - i), s (k - i))` for `i = 0, 1, 2`. -/
def detZ (q r s : ℕ → ℤ) (m k : ℕ) : ℤ := (Matrix.of fun i j : Fin 3 ↦
  match j with | 0 => q (m - (i : ℕ)) | 1 => r (m - (i : ℕ)) | 2 => s (k - (i : ℕ))).det

/-- Definitional equality for `detZ`. -/
theorem detZ_def (q r s : ℕ → ℤ) (m k : ℕ) : detZ q r s m k = (Matrix.of fun i j : Fin 3 ↦
    match j with | 0 => q (m - (i : ℕ)) | 1 => r (m - (i : ℕ)) | 2 => s (k - (i : ℕ))).det := by
  rfl

private def col3Matrix {R : Type*} (c₀ c₁ c₂ : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ match j with | 0 => c₀ i | 1 => c₁ i | 2 => c₂ i

private lemma col3Matrix_det_eq_detX (q r : ℕ → ℤ) (m k : ℕ) :
    (col3Matrix (fun i ↦ q (m - (i : ℕ))) (fun i ↦ r (m - (i : ℕ)))
      (fun i ↦ q (k - (i : ℕ)))).det = detX q r m k := by rw [detX_def, col3Matrix]; congr 1

private lemma col3Matrix_det_eq_detY (q r : ℕ → ℤ) (m k : ℕ) :
    (col3Matrix (fun i ↦ q (m - (i : ℕ))) (fun i ↦ r (m - (i : ℕ)))
      (fun i ↦ r (k - (i : ℕ)))).det = detY q r m k := by rw [detY_def, col3Matrix]; congr 1

private lemma col3Matrix_det_eq_detZ (q r s : ℕ → ℤ) (m k : ℕ) :
    (col3Matrix (fun i ↦ q (m - (i : ℕ))) (fun i ↦ r (m - (i : ℕ)))
      (fun i ↦ s (k - (i : ℕ)))).det = detZ q r s m k := by rw [detZ_def, col3Matrix]; congr 1

private lemma abs_det_col3Matrix_le {c₀ c₁ c₂ : Fin 3 → ℝ} {B₀ B₁ B₂ : ℝ}
    (h₀ : ∀ i, |c₀ i| ≤ B₀) (h₁ : ∀ i, |c₁ i| ≤ B₁) (h₂ : ∀ i, |c₂ i| ≤ B₂) :
    |(col3Matrix c₀ c₁ c₂).det| ≤ 6 * B₀ * B₁ * B₂ := by
  have hB₀ : 0 ≤ B₀ := (abs_nonneg _).trans (h₀ 0); have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans (h₁ 0)
  rw [col3Matrix, Matrix.det_fin_three]; simp only [Matrix.of_apply]
  have hterm (i₀ i₁ i₂ : Fin 3) : |c₀ i₀ * c₁ i₁ * c₂ i₂| ≤ B₀ * B₁ * B₂ := by
    rw [abs_mul, abs_mul]; exact mul_le_mul (mul_le_mul (h₀ i₀) (h₁ i₁) (abs_nonneg _) hB₀)
      (h₂ i₂) (abs_nonneg _) (mul_nonneg hB₀ hB₁)
  have htri (x0 x1 x2 x3 x4 x5 : ℝ) :
      |x0 - x1 - x2 + x3 + x4 - x5| ≤ |x0| + |x1| + |x2| + |x3| + |x4| + |x5| := by
    grw [abs_sub, abs_add_le, abs_add_le, abs_sub, abs_sub]
  have hsum := htri (c₀ 0 * c₁ 1 * c₂ 2) (c₀ 0 * c₁ 2 * c₂ 1) (c₀ 1 * c₁ 0 * c₂ 2)
    (c₀ 2 * c₁ 0 * c₂ 1) (c₀ 1 * c₁ 2 * c₂ 0) (c₀ 2 * c₁ 1 * c₂ 0)
  exact (le_of_eq (congrArg abs (by ring))).trans (hsum.trans (by
    linarith [hterm 0 1 2, hterm 0 2 1, hterm 1 0 2, hterm 2 0 1, hterm 1 2 0, hterm 2 1 0]))

private lemma cast_det_mixed (q r t : ℕ → ℤ) (m k : ℕ) (α : ℝ) :
    (((col3Matrix (fun i ↦ q (m - (i : ℕ))) (fun i ↦ r (m - (i : ℕ)))
        (fun i ↦ t (k - (i : ℕ)))).det : ℤ) : ℝ) =
      -(col3Matrix (fun i ↦ (q (m - (i : ℕ)) : ℝ))
          (fun i ↦ (q (m - (i : ℕ)) : ℝ) * α - r (m - (i : ℕ)))
          (fun i ↦ (t (k - (i : ℕ)) : ℝ))).det := by
  simp only [col3Matrix, Matrix.det_fin_three, Matrix.of_apply]; push_cast; ring

private lemma detX_mul_sub_mixed (q r t : ℕ → ℤ) (m k : ℕ) (α γ : ℝ) :
    (detX q r m k : ℝ) * γ - (((col3Matrix (fun i ↦ q (m - (i : ℕ))) (fun i ↦ r (m - (i : ℕ)))
        (fun i ↦ t (k - (i : ℕ)))).det : ℤ) : ℝ) =
      -(col3Matrix (fun i ↦ (q (m - (i : ℕ)) : ℝ))
          (fun i ↦ (q (m - (i : ℕ)) : ℝ) * α - r (m - (i : ℕ)))
          (fun i ↦ (q (k - (i : ℕ)) : ℝ) * γ - t (k - (i : ℕ)))).det := by
  simp only [detX_def, col3Matrix, Matrix.det_fin_three, Matrix.of_apply]; push_cast; ring

/-! ### 2. Ratio window bounds, geometric growth, and determinant estimates -/

private lemma normalized_pow_bounds {q : ℕ → ℤ} (hq : ∀ n, 0 < q n) (hbr : HasBoundedRatio q) :
    ∃ b₁ b₂ : ℝ, 0 < b₁ ∧ b₁ ≤ 1 ∧ 1 ≤ b₂ ∧
      ∀ n d : ℕ, b₁ ^ d * q n ≤ q (n + d) ∧ (q (n + d) : ℝ) ≤ b₂ ^ d * q n := by
  obtain ⟨C₁, C₂, hC₁, _, hpow⟩ := hbr.exists_pow_bounds
  refine ⟨min 1 C₁, max 1 C₂, lt_min zero_lt_one hC₁, min_le_left _ _, le_max_left _ _, fun n d ↦
    ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (min_le_right 1 C₁) d)
        (Int.cast_nonneg (hq n).le)).trans (hpow n d).1,
      (hpow n d).2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (hC₁.le.trans (by linarith [le_max_right 1 C₂])) (le_max_right 1 C₂) d)
        (Int.cast_nonneg (hq n).le))⟩⟩

private lemma rpow_half_mul_neg_half {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 2 : ℝ) * x ^ (-1 / 2 : ℝ) = 1 := by rw [← Real.rpow_add hx]; norm_num

private lemma mul_rpow_neg_half_eq_rpow_half {x : ℝ} (hx : 0 < x) :
    x * x ^ (-1 / 2 : ℝ) = x ^ (1 / 2 : ℝ) := by
  nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx]; norm_num

private lemma approx_err_rpow_le {α β C : ℝ} {q r s : ℕ → ℤ} (hq : ∀ n, 0 < q n)
    (herr : ∀ n : ℕ, (q n : ℝ) ^ (1 / 2 : ℝ) * |(q n : ℝ) * α - r n| ≤ C ∧
      (q n : ℝ) ^ (1 / 2 : ℝ) * |(q n : ℝ) * β - s n| ≤ C) (n : ℕ) :
    |(q n : ℝ) * α - r n| ≤ C * (q n : ℝ) ^ (-1 / 2 : ℝ) ∧
    |(q n : ℝ) * β - s n| ≤ C * (q n : ℝ) ^ (-1 / 2 : ℝ) := by
  have hqn : (0 : ℝ) < q n := Int.cast_pos.mpr (hq n)
  have hmul (e : ℝ) (h : (q n : ℝ) ^ (1 / 2 : ℝ) * |e| ≤ C) : |e| ≤ C * (q n : ℝ) ^ (-1 / 2 : ℝ) :=
    (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hqn.le (-1 / 2 : ℝ))).trans_eq'
      (by rw [mul_right_comm, rpow_half_mul_neg_half hqn, one_mul])
  exact ⟨hmul _ (herr n).1, hmul _ (herr n).2⟩

private lemma window_err_bounds {α β : ℝ} {q r s : ℕ → ℤ} (hq : ∀ n, 0 < q n)
    (herr : HasApproxErrorBound α β q r s) (hbr : HasBoundedRatio q) :
    ∃ W₂ C_err C_e : ℝ, 0 < W₂ ∧ 0 < C_err ∧ 0 < C_e ∧
      (∀ n : ℕ, |(q n : ℝ) * α - r n| ≤ C_e * (q n : ℝ) ^ (-1 / 2 : ℝ) ∧
        |(q n : ℝ) * β - s n| ≤ C_e * (q n : ℝ) ^ (-1 / 2 : ℝ)) ∧
      ∀ n : ℕ, 2 ≤ n → ∀ i : Fin 3, (q (n - (i : ℕ)) : ℝ) ≤ W₂ * q n ∧
        |(q (n - (i : ℕ)) : ℝ) * α - r (n - (i : ℕ))| ≤ C_err * (q n : ℝ) ^ (-1 / 2 : ℝ) ∧
        |(q (n - (i : ℕ)) : ℝ) * β - s (n - (i : ℕ))| ≤ C_err * (q n : ℝ) ^ (-1 / 2 : ℝ) := by
  rw [hasApproxErrorBound_iff] at herr; obtain ⟨C_e, hC_e, herr'⟩ := herr
  obtain ⟨b₁, b₂, hb₁, hb₁_le, hb₂_ge, hpow⟩ := normalized_pow_bounds hq hbr
  have hb₂_pos : 0 < b₂ := zero_lt_one.trans_le hb₂_ge
  set W₁ : ℝ := (b₂ ^ 2)⁻¹; set W₂ : ℝ := (b₁ ^ 2)⁻¹; have hW₁ : 0 < W₁ := by positivity
  refine ⟨W₂, C_e * W₁ ^ (-1 / 2 : ℝ), C_e, by positivity, by positivity, hC_e,
    approx_err_rpow_le hq herr', fun n hn i ↦ ?_⟩
  have hp := hpow (n - (i : ℕ)) (i : ℕ); rw [Nat.sub_add_cancel (by omega)] at hp
  have hqi : (0 : ℝ) ≤ q (n - (i : ℕ)) := Int.cast_nonneg (hq _).le
  have hlo : W₁ * q n ≤ q (n - (i : ℕ)) := (inv_mul_le_iff₀ (by positivity)).mpr
    (hp.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb₂_ge (by omega)) hqi))
  have hqn_pos : (0 : ℝ) < q n := Int.cast_pos.mpr (hq n)
  have hrpow := (Real.rpow_le_rpow_of_nonpos (mul_pos hW₁ hqn_pos) hlo
    (by norm_num : (-1 / 2 : ℝ) ≤ 0)).trans_eq (Real.mul_rpow hW₁.le hqn_pos.le)
  have he := approx_err_rpow_le hq herr' (n - (i : ℕ))
  exact ⟨(le_inv_mul_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hb₁.le hb₁_le (by omega)) hqi).trans hp.1),
    he.1.trans ((mul_le_mul_of_nonneg_left hrpow hC_e.le).trans_eq (by ring)),
    he.2.trans ((mul_le_mul_of_nonneg_left hrpow hC_e.le).trans_eq (by ring))⟩

private lemma geometric_growth_two_indices {q : ℕ → ℤ} (hq : ∀ n, 0 < q n)
    (hbr : HasBoundedRatio q) (hgg : HasGeometricGrowth q) :
    ∃ K₂ θ : ℝ, 0 < K₂ ∧ 1 < θ ∧ ∀ l n : ℕ, l ≤ n → K₂ * θ ^ (n - l) * q l ≤ q n := by
  obtain ⟨b₁, _, hb₁, hb₁_le, _, hpow⟩ := normalized_pow_bounds hq hbr
  rw [hasGeometricGrowth_iff] at hgg; obtain ⟨χ, K, hχ, hK, hstep⟩ := hgg
  have hK_pos : 0 < K := zero_lt_one.trans hK
  have hiter (l t : ℕ) : K ^ t * q l ≤ q (l + t * χ) := by
    induction t with
    | zero => simp
    | succ t ih => calc K ^ (t + 1) * q l = K * (K ^ t * q l) := by ring
        _ ≤ K * q (l + t * χ) := mul_le_mul_of_nonneg_left ih hK_pos.le
        _ ≤ q (l + (t + 1) * χ) := by rw [Nat.succ_mul, ← Nat.add_assoc]; exact hstep _
  set θ : ℝ := K ^ ((1 : ℝ) / (χ : ℝ)); have hχR : (0 : ℝ) < χ := Nat.cast_pos.mpr hχ
  refine ⟨b₁ ^ χ * K⁻¹, θ, by positivity, Real.one_lt_rpow hK (by positivity), fun l n hln ↦ ?_⟩
  set d := n - l; set t := d / χ; set rem := d % χ
  have hd_eq : t * χ + rem = d := by rw [mul_comm]; exact Nat.div_add_mod d χ
  have hK_inv : K⁻¹ * θ ^ d ≤ K ^ t := by
    rw [inv_mul_le_iff₀ hK_pos]
    have hd_le : d ≤ (t + 1) * χ := by
      rw [Nat.add_one_mul, ← hd_eq]; have := Nat.mod_lt d hχ; omega
    calc θ ^ d = K ^ ((d : ℝ) / (χ : ℝ)) := by
          rw [← Real.rpow_natCast θ d, ← Real.rpow_mul hK_pos.le]; congr 1; ring
      _ ≤ K ^ ((t + 1 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hK.le
          ((div_le_iff₀ hχR).mpr (by exact_mod_cast hd_le))
      _ = K * K ^ t := by rw [Real.rpow_natCast, pow_succ']
  calc b₁ ^ χ * K⁻¹ * θ ^ d * q l = b₁ ^ χ * ((K⁻¹ * θ ^ d) * q l) := by ring
    _ ≤ b₁ ^ χ * (K ^ t * q l) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hK_inv (Int.cast_nonneg (hq l).le)) (by positivity)
    _ ≤ b₁ ^ χ * q (l + t * χ) := mul_le_mul_of_nonneg_left (hiter l t) (by positivity)
    _ ≤ b₁ ^ rem * q (l + t * χ) := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hb₁.le hb₁_le (Nat.mod_lt d hχ).le) (Int.cast_nonneg (hq _).le)
    _ ≤ q n := (by omega : l + t * χ + rem = n) ▸ (hpow (l + t * χ) rem).1

/-- Size and simultaneous approximation bounds for `detX`, `detY`, and `detZ` for `2 ≤ m < k`. -/
theorem lemma_2_1_bounds {α β : ℝ} {q r s : ℕ → ℤ} (hq : ∀ n, 0 < q n)
    (herr : HasApproxErrorBound α β q r s) (hbr : HasBoundedRatio q) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ m k : ℕ, 2 ≤ m → m < k →
      max |(detX q r m k : ℝ)| (max |(detY q r m k : ℝ)| |(detZ q r s m k : ℝ)|) ≤
        C₁ * (q m : ℝ) ^ (1 / 2 : ℝ) * (q k : ℝ) ∧
      max |(detX q r m k : ℝ) * α - detY q r m k| |(detX q r m k : ℝ) * β - detZ q r s m k| ≤
        C₂ * (q m : ℝ) ^ (1 / 2 : ℝ) * (q k : ℝ) ^ (-1 / 2 : ℝ) := by
  obtain ⟨W₂, C_err, C_e, hW₂, hC_err, hC_e, he_pt, hwin⟩ := window_err_bounds hq herr hbr
  set K_lin : ℝ := (1 + |α| + |β| + C_e) * W₂
  refine ⟨6 * W₂ * C_err * K_lin, 6 * W₂ * C_err ^ 2, by positivity, by positivity,
    fun m k hm hmk ↦ ?_⟩
  have hk2 : 2 ≤ k := by omega
  have hqm_pos : (0 : ℝ) < q m := Int.cast_pos.mpr (hq m)
  have hqm_col (i : Fin 3) : |(q (m - (i : ℕ)) : ℝ)| ≤ W₂ * q m := by
    rw [abs_of_pos (Int.cast_pos.mpr (hq _))]; exact (hwin m hm i).1
  have hnum_le (t : ℕ → ℤ) (γ : ℝ) (hγ : |γ| ≤ 1 + |α| + |β|)
      (he : ∀ n, |(q n : ℝ) * γ - t n| ≤ C_e * (q n : ℝ) ^ (-1 / 2 : ℝ)) (n : ℕ) :
      |(t n : ℝ)| ≤ (1 + |α| + |β| + C_e) * q n := by
    have hqn1 : (1 : ℝ) ≤ q n := by exact_mod_cast hq n
    have htri : |(t n : ℝ)| ≤ |(q n : ℝ) * γ| + C_e := by
      rw [show (t n : ℝ) = (q n : ℝ) * γ - ((q n : ℝ) * γ - t n) by ring]
      exact (abs_sub _ _).trans (add_le_add_right ((he n).trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos hqn1 (by norm_num)) hC_e.le).trans_eq (mul_one C_e)))
        _)
    rw [abs_mul, abs_of_pos (Int.cast_pos.mpr (hq n))] at htri
    linarith [mul_le_mul_of_nonneg_left hγ (Int.cast_nonneg (hq n).le),
      le_mul_of_one_le_right hC_e.le hqn1]
  have hlin_bound (t : ℕ → ℤ) (ht : ∀ n, |(t n : ℝ)| ≤ (1 + |α| + |β| + C_e) * q n) :
      |(((col3Matrix (fun i ↦ q (m - (i : ℕ))) (fun i ↦ r (m - (i : ℕ)))
          (fun i ↦ t (k - (i : ℕ)))).det : ℤ) : ℝ)| ≤
        6 * W₂ * C_err * K_lin * (q m : ℝ) ^ (1 / 2 : ℝ) * (q k : ℝ) := by
    rw [cast_det_mixed q r t m k α, abs_neg]
    have ht_col (i : Fin 3) : |(t (k - (i : ℕ)) : ℝ)| ≤ K_lin * q k := (ht _).trans
      ((mul_le_mul_of_nonneg_left (hwin k hk2 i).1 (by positivity)).trans_eq
        (by simp only [K_lin]; ring))
    exact (abs_det_col3Matrix_le hqm_col (fun i ↦ (hwin m hm i).2.1) ht_col).trans_eq
      (by rw [show 6 * (W₂ * q m) * (C_err * (q m : ℝ) ^ (-1 / 2 : ℝ)) * (K_lin * q k) =
        6 * W₂ * C_err * K_lin * ((q m : ℝ) * (q m : ℝ) ^ (-1 / 2 : ℝ)) * (q k : ℝ) by ring,
        mul_rpow_neg_half_eq_rpow_half hqm_pos])
  have herr_bound (t : ℕ → ℤ) (γ : ℝ) (ht : ∀ i : Fin 3,
      |(q (k - (i : ℕ)) : ℝ) * γ - t (k - (i : ℕ))| ≤ C_err * (q k : ℝ) ^ (-1 / 2 : ℝ)) :
      |(detX q r m k : ℝ) * γ - (((col3Matrix (fun i ↦ q (m - (i : ℕ))) (fun i ↦ r (m - (i : ℕ)))
          (fun i ↦ t (k - (i : ℕ)))).det : ℤ) : ℝ)| ≤
        6 * W₂ * C_err ^ 2 * (q m : ℝ) ^ (1 / 2 : ℝ) * (q k : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [detX_mul_sub_mixed q r t m k α γ, abs_neg]
    exact (abs_det_col3Matrix_le hqm_col (fun i ↦ (hwin m hm i).2.1) ht).trans_eq
      (by rw [show 6 * (W₂ * q m) * (C_err * (q m : ℝ) ^ (-1 / 2 : ℝ)) *
          (C_err * (q k : ℝ) ^ (-1 / 2 : ℝ)) = 6 * W₂ * C_err ^ 2 *
          ((q m : ℝ) * (q m : ℝ) ^ (-1 / 2 : ℝ)) * (q k : ℝ) ^ (-1 / 2 : ℝ) by ring,
        mul_rpow_neg_half_eq_rpow_half hqm_pos])
  exact ⟨max_le (col3Matrix_det_eq_detX q r m k ▸ hlin_bound q (hnum_le q 1
        (by rw [abs_one]; linarith [abs_nonneg α, abs_nonneg β]) fun n ↦ by
          simpa using mul_nonneg hC_e.le (Real.rpow_nonneg (Int.cast_nonneg (hq n).le) _)))
      (max_le (col3Matrix_det_eq_detY q r m k ▸
          hlin_bound r (hnum_le r α (by linarith [abs_nonneg β]) fun n ↦ (he_pt n).1))
        (col3Matrix_det_eq_detZ q r s m k ▸
          hlin_bound s (hnum_le s β (by linarith [abs_nonneg α]) fun n ↦ (he_pt n).2))),
    max_le (col3Matrix_det_eq_detY q r m k ▸ herr_bound r α fun i ↦ (hwin k hk2 i).2.1)
      (col3Matrix_det_eq_detZ q r s m k ▸ herr_bound s β fun i ↦ (hwin k hk2 i).2.2)⟩

private lemma not_all_detXYZ_zero {q r s : ℕ → ℤ} {m k : ℕ}
    (hdetm : tripleDet q r s m ≠ 0) (hdetk : tripleDet q r s k ≠ 0)
    (hx : detX q r m k = 0) (hy : detY q r m k = 0) (hz : detZ q r s m k = 0) : False := by
  let v : Fin 3 → ℤ := ![q (m - 1) * r (m - 2) - q (m - 2) * r (m - 1),
    -(q m * r (m - 2) - q (m - 2) * r m), q m * r (m - 1) - q (m - 1) * r m]
  have hcol (t : ℕ → ℤ) (h0 : (col3Matrix (fun i ↦ q (m - (i : ℕ))) (fun i ↦ r (m - (i : ℕ)))
      (fun i ↦ t (k - (i : ℕ)))).det = 0) : t k * v 0 + t (k - 1) * v 1 + t (k - 2) * v 2 = 0 := by
    rw [col3Matrix, Matrix.det_fin_three] at h0
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 ⊢; linarith
  have hmul : (tripleMatrix q r s k)ᵀ.mulVec v = 0 := by
    ext j; fin_cases j <;>
    [ simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        hcol q ((col3Matrix_det_eq_detX q r m k).trans hx);
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        hcol r ((col3Matrix_det_eq_detY q r m k).trans hy);
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        hcol s ((col3Matrix_det_eq_detZ q r s m k).trans hz) ]
  have hadj := congrArg ((tripleMatrix q r s k)ᵀ.adjugate.mulVec ·) hmul
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, ← tripleDet_def,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at hadj
  have hv0 (i : Fin 3) : v i = 0 :=
    (mul_eq_zero.mp (by simpa using congrFun hadj i)).resolve_left hdetk
  apply hdetm; rw [tripleDet_def, tripleMatrix_def, Matrix.det_fin_three]
  have h0 := hv0 0; have h1 := hv0 1; have h2 := hv0 2
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, v,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 ⊢
  linear_combination s m * h0 + s (m - 1) * h1 + s (m - 2) * h2

/-- Eventual nonvanishing of `detX q r m k` once `k - m ≥ L`. -/
theorem lemma_2_1_ne_zero {α β : ℝ} {q r s : ℕ → ℤ} (hq : ∀ n, 0 < q n)
    (herr : HasApproxErrorBound α β q r s) (hbr : HasBoundedRatio q)
    (hgg : HasGeometricGrowth q) (hdet : HasNonzeroTripleDet q r s) :
    ∃ L : ℕ, 0 < L ∧ ∀ m k : ℕ, 2 ≤ m → m < k → L ≤ k - m → detX q r m k ≠ 0 := by
  obtain ⟨_, C₂, _, hC₂, hbounds⟩ := lemma_2_1_bounds hq herr hbr
  obtain ⟨K₂, θ, hK₂, hθ, hgeom⟩ := geometric_growth_two_indices hq hbr hgg
  obtain ⟨L₀, hL₀⟩ := pow_unbounded_of_one_lt (C₂ ^ 2 / K₂) hθ
  refine ⟨L₀ + 1, Nat.succ_pos _, fun m k hm hmk hgap hx0 ↦ ?_⟩
  have hqm_pos : (0 : ℝ) < q m := Int.cast_pos.mpr (hq m)
  have hqk_pos : (0 : ℝ) < q k := Int.cast_pos.mpr (hq k)
  have hC₂_sq_lt : C₂ ^ 2 * q m < q k :=
    (mul_lt_mul_of_pos_right ((div_lt_iff₀ hK₂).mp
      (hL₀.trans_le (pow_le_pow_right₀ hθ.le (by omega)))) hqm_pos).trans_le
      ((by ring : θ ^ (k - m) * K₂ * q m = K₂ * θ ^ (k - m) * q m) ▸ hgeom m k hmk.le)
  have hlt_one : C₂ * (q m : ℝ) ^ (1 / 2 : ℝ) * (q k : ℝ) ^ (-1 / 2 : ℝ) < 1 :=
    (mul_lt_mul_of_pos_right (lt_of_pow_lt_pow_left₀ 2 (by positivity) (by
      rw [mul_pow, ← Real.rpow_natCast ((q m : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hqm_pos.le,
        ← Real.rpow_natCast ((q k : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hqk_pos.le]
      norm_num; exact hC₂_sq_lt))
      (Real.rpow_pos_of_pos hqk_pos _)).trans_eq (rpow_half_mul_neg_half hqk_pos)
  have herr_mk := ((hbounds m k hm hmk).2).trans_lt hlt_one
  simp only [hx0, Int.cast_zero, zero_mul, zero_sub, abs_neg, max_lt_iff] at herr_mk
  have hint_zero {z : ℤ} (hz : |(z : ℝ)| < 1) : z = 0 := by
    by_contra hne; linarith [show (1 : ℝ) ≤ |(z : ℝ)| by exact_mod_cast Int.one_le_abs hne]
  rw [hasNonzeroTripleDet_iff] at hdet
  exact not_all_detXYZ_zero (hdet m hm) (hdet k (by omega)) hx0
    (hint_zero herr_mk.1) (hint_zero herr_mk.2)

/-! ### 3. Recurrence invariance and multiplicative denominator growth -/

private def companionMatrix (a b c : ℕ → ℚ) (n : ℕ) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a n | 0, 1 => b n | 0, 2 => c n
    | 1, 0 => 1   | 1, 1 => 0   | 1, 2 => 0
    | 2, 0 => 0   | 2, 1 => 1   | 2, 2 => 0

private lemma companionMatrix_det_step {q r t : ℕ → ℤ} {a b c : ℕ → ℚ}
    (hq_rec : ∀ n ≥ 2, (q (n + 1) : ℚ) = a (n + 1) * q n + b (n + 1) * q (n - 1) +
      c (n + 1) * q (n - 2))
    (hr_rec : ∀ n ≥ 2, (r (n + 1) : ℚ) = a (n + 1) * r n + b (n + 1) * r (n - 1) +
      c (n + 1) * r (n - 2))
    (ht_rec : ∀ n ≥ 2, (t (n + 1) : ℚ) = a (n + 1) * t n + b (n + 1) * t (n - 1) +
      c (n + 1) * t (n - 2))
    {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k) (hmu : (a k, b k, c k) = (a m, b m, c m)) :
    (((col3Matrix (fun i ↦ q (m - (i : ℕ))) (fun i ↦ r (m - (i : ℕ)))
        (fun i ↦ t (k - (i : ℕ)))).det : ℤ) : ℚ) = (companionMatrix a b c m).det *
      (((col3Matrix (fun i ↦ q (m - 1 - (i : ℕ))) (fun i ↦ r (m - 1 - (i : ℕ)))
        (fun i ↦ t (k - 1 - (i : ℕ)))).det : ℤ) : ℚ) := by
  have hcast (c₀ c₁ c₂ : Fin 3 → ℤ) : (((col3Matrix c₀ c₁ c₂).det : ℤ) : ℚ) =
      (col3Matrix (fun i ↦ (c₀ i : ℚ)) (fun i ↦ (c₁ i : ℚ)) (fun i ↦ (c₂ i : ℚ))).det := by
    simp only [col3Matrix, Matrix.det_fin_three, Matrix.of_apply]; push_cast; ring
  rw [hcast, hcast, ← Matrix.det_mul]; congr 1
  obtain ⟨ha, hb, hc⟩ : a k = a m ∧ b k = b m ∧ c k = c m := by simpa using hmu
  have hqm := hq_rec (m - 1) (by omega); have hrm := hr_rec (m - 1) (by omega)
  have htk := ht_rec (k - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at hqm hrm; rw [show k - 1 + 1 = k by omega, ha, hb, hc] at htk
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [companionMatrix, col3Matrix, Matrix.mul_apply, Fin.sum_univ_three, Nat.sub_sub,
      hqm, hrm, htk]

/-- Invariance of the normalized determinant ratios `x_{m,k} / Δ_m`, `y_{m,k} / Δ_m`, and
`z_{m,k} / Δ_m` under matching blocks of three-term recurrence coefficients. -/
theorem lemma_2_2_ratio_eq {q r s : ℕ → ℤ} {a b c : ℕ → ℚ}
    (hdet : HasNonzeroTripleDet q r s) (hrec : SatisfiesThreeTermRecurrence q r s a b c)
    {m k : ℕ} (hm : 2 < m) (hmk : m < k)
    (hmu : ∀ i : ℕ, i ≤ m - 3 →
      (a (k - i), b (k - i), c (k - i)) = (a (m - i), b (m - i), c (m - i))) :
    (detX q r m k : ℚ) / tripleDet q r s m = (detX q r 2 (k - m + 2) : ℚ) / tripleDet q r s 2 ∧
    (detY q r m k : ℚ) / tripleDet q r s m = (detY q r 2 (k - m + 2) : ℚ) / tripleDet q r s 2 ∧
    (detZ q r s m k : ℚ) / tripleDet q r s m =
      (detZ q r s 2 (k - m + 2) : ℚ) / tripleDet q r s 2 := by
  rw [hasNonzeroTripleDet_iff] at hdet; rw [satisfiesThreeTermRecurrence_iff] at hrec
  have hgen (t : ℕ → ℤ) (ht_rec : ∀ n ≥ 2, (t (n + 1) : ℚ) =
      a (n + 1) * t n + b (n + 1) * t (n - 1) + c (n + 1) * t (n - 2)) (d : ℕ) (hd : d ≤ m - 2) :
      (((col3Matrix (fun i ↦ q (2 + d - (i : ℕ))) (fun i ↦ r (2 + d - (i : ℕ)))
          (fun i ↦ t (k - m + 2 + d - (i : ℕ)))).det : ℤ) : ℚ) / (tripleDet q r s (2 + d) : ℚ) =
      (((col3Matrix (fun i ↦ q (2 - (i : ℕ))) (fun i ↦ r (2 - (i : ℕ)))
          (fun i ↦ t (k - m + 2 - (i : ℕ)))).det : ℤ) : ℚ) / (tripleDet q r s 2 : ℚ) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← ih (by omega)]; set m' := 2 + (d + 1); set k' := k - m + 2 + (d + 1)
      have hmu_step : (a k', b k', c k') = (a m', b m', c m') := by
        have hstep := hmu (m - 3 - d) (Nat.sub_le _ _)
        rwa [show k - (m - 3 - d) = k' by omega, show m - (m - 3 - d) = m' by omega] at hstep
      have hdet_t := companionMatrix_det_step (fun n hn ↦ (hrec n hn).1)
        (fun n hn ↦ (hrec n hn).2.1) ht_rec (by omega) (by omega) hmu_step
      have hdet_Δ : (tripleDet q r s m' : ℚ) =
          (companionMatrix a b c m').det * (tripleDet q r s (2 + d) : ℚ) := by
        rw [tripleDet_def, tripleDet_def, tripleMatrix_def, tripleMatrix_def]
        exact companionMatrix_det_step (fun n hn ↦ (hrec n hn).1) (fun n hn ↦ (hrec n hn).2.1)
          (fun n hn ↦ (hrec n hn).2.2) (m := m') (k := m') (by omega) (by omega) rfl
      have hA_ne : (companionMatrix a b c m').det ≠ 0 :=
        left_ne_zero_of_mul (hdet_Δ ▸ Int.cast_ne_zero.mpr (hdet m' (by omega)))
      rw [hdet_t, hdet_Δ, mul_div_mul_left _ _ hA_ne]; rfl
  have hm_eq : 2 + (m - 2) = m := by omega
  have hk_eq : k - m + 2 + (m - 2) = k := by omega
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hm_eq, hk_eq, col3Matrix_det_eq_detX] using
      hgen q (fun n hn ↦ (hrec n hn).1) (m - 2) le_rfl
  · simpa only [hm_eq, hk_eq, col3Matrix_det_eq_detY] using
      hgen r (fun n hn ↦ (hrec n hn).2.1) (m - 2) le_rfl
  · simpa only [hm_eq, hk_eq, col3Matrix_det_eq_detZ] using
      hgen s (fun n hn ↦ (hrec n hn).2.2) (m - 2) le_rfl

/-- Shifted denominator representation `q (j + h) = U * q j + V * r j + W * s j` for `j ≤ m`
from matching recurrence coefficients on `3 ≤ n ≤ m`. -/
theorem exists_linear_comb_shift {q r s : ℕ → ℤ} {a b c : ℕ → ℚ}
    (hdet : HasNonzeroTripleDet q r s) (hrec : SatisfiesThreeTermRecurrence q r s a b c) (m h : ℕ)
    (hmu : ∀ n : ℕ, 3 ≤ n → n ≤ m → (a (n + h), b (n + h), c (n + h)) = (a n, b n, c n)) :
    let M₂ := tripleMatrix q r s 2; let b_vec : Fin 3 → ℤ := fun i ↦ q (2 - (i : ℕ) + h)
    let U : ℚ := (M₂.cramer b_vec 0 : ℚ) / (tripleDet q r s 2 : ℚ)
    let V : ℚ := (M₂.cramer b_vec 1 : ℚ) / (tripleDet q r s 2 : ℚ)
    let W : ℚ := (M₂.cramer b_vec 2 : ℚ) / (tripleDet q r s 2 : ℚ)
    ∀ j ≤ m, (q (j + h) : ℚ) = U * q j + V * r j + W * s j := by
  intro M₂ b_vec U V W
  rw [hasNonzeroTripleDet_iff] at hdet; rw [satisfiesThreeTermRecurrence_iff] at hrec
  have hbase (i : Fin 3) : (q (2 - (i : ℕ) + h) : ℚ) =
      U * q (2 - (i : ℕ)) + V * r (2 - (i : ℕ)) + W * s (2 - (i : ℕ)) := by
    have hi := congrArg (Int.cast : ℤ → ℚ) (congrFun (Matrix.mulVec_cramer M₂ b_vec) i)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, M₂, tripleMatrix_apply_zero,
      tripleMatrix_apply_one, tripleMatrix_apply_two, Pi.smul_apply, smul_eq_mul,
      Int.cast_add, Int.cast_mul, ← tripleDet_def, b_vec] at hi; simp only [U, V, W]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div,
      eq_div_iff (Int.cast_ne_zero.mpr (hdet 2 le_rfl)), mul_comm (q _ : ℚ), ← hi]; ring
  intro j hj; induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj2 : j ≤ 2
    · interval_cases j <;> [simpa using hbase 2; simpa using hbase 1; simpa using hbase 0]
    · push Not at hj2; set n := j - 1
      have hrec_nh := (hrec (n + h) (by omega)).1; have hrec_n := hrec n (by omega)
      obtain ⟨ha, hb, hc⟩ : a (n + 1 + h) = a (n + 1) ∧ b (n + 1 + h) = b (n + 1) ∧
          c (n + 1 + h) = c (n + 1) := by simpa using hmu (n + 1) (by omega) (by omega)
      rw [show n + h + 1 = n + 1 + h by omega, show n + h - 1 = n - 1 + h by omega,
        show n + h - 2 = n - 2 + h by omega] at hrec_nh
      rw [show j = n + 1 by omega, hrec_nh, ha, hb, hc, ih n (by omega) (by omega),
        ih (n - 1) (by omega) (by omega), ih (n - 2) (by omega) (by omega),
        hrec_n.1, hrec_n.2.1, hrec_n.2.2]; ring

private lemma exists_cramer_shift_bounds {q r s : ℕ → ℤ} {a b c : ℕ → ℚ}
    (hq : ∀ n, 0 < q n) {b₂ : ℝ} (hb₂_ge : 1 ≤ b₂)
    (hpow_hi : ∀ n d : ℕ, (q (n + d) : ℝ) ≤ b₂ ^ d * q n)
    (hdet : HasNonzeroTripleDet q r s) (hrec : SatisfiesThreeTermRecurrence q r s a b c) :
    ∃ C_u > (0 : ℝ), ∀ m h : ℕ,
      (∀ n : ℕ, 3 ≤ n → n ≤ m → (a (n + h), b (n + h), c (n + h)) = (a n, b n, c n)) →
      ∃ U V W : ℝ, |V| ≤ C_u * q h ∧ |W| ≤ C_u * q h ∧
        ∀ j ≤ m, (q (j + h) : ℝ) = U * q j + V * r j + W * s j := by
  let M₂ := tripleMatrix q r s 2; let e : Fin 3 → Fin 3 → ℤ := fun i j ↦ if i = j then 1 else 0
  set K_M : ℝ := 1 + ∑ l : Fin 3, ∑ i : Fin 3, |(M₂.cramer (e i) l : ℝ)|
  have hb₂ : 0 < b₂ := zero_lt_one.trans_le hb₂_ge; set C_u : ℝ := K_M * b₂ ^ 2
  refine ⟨C_u, by positivity, fun m h hmu_shift ↦ ?_⟩
  let b_vec : Fin 3 → ℤ := fun i ↦ q (2 - (i : ℕ) + h)
  have hqh_pos : (0 : ℝ) < q h := Int.cast_pos.mpr (hq h)
  have hb_vec_le (i : Fin 3) : |(b_vec i : ℝ)| ≤ b₂ ^ 2 * q h := by
    rw [abs_of_pos (Int.cast_pos.mpr (hq _))]
    have hp := hpow_hi h (2 - (i : ℕ)); rw [Nat.add_comm h (2 - (i : ℕ))] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb₂_ge (by omega)) hqh_pos.le)
  have hΔ₂_ge1 : (1 : ℝ) ≤ |(tripleDet q r s 2 : ℝ)| := by
    rw [hasNonzeroTripleDet_iff] at hdet; exact_mod_cast Int.one_le_abs (hdet 2 le_rfl)
  have hcramer_le (l : Fin 3) :
      |(((M₂.cramer b_vec l : ℚ) / (tripleDet q r s 2 : ℚ) : ℚ) : ℝ)| ≤ C_u * q h := by
    push_cast; rw [abs_div]; refine (div_le_self (abs_nonneg _) hΔ₂_ge1).trans ?_
    have hlin_cr : (M₂.cramer b_vec l : ℝ) = ∑ i : Fin 3, (b_vec i : ℝ) * M₂.cramer (e i) l := by
      nth_rw 1 [show b_vec = b_vec 0 • e 0 + b_vec 1 • e 1 + b_vec 2 • e 2 by
        ext i; fin_cases i <;> simp [e]]
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      push_cast; ring
    have hle_sum := Finset.single_le_sum
      (f := fun l' : Fin 3 ↦ ∑ i : Fin 3, |(M₂.cramer (e i) l' : ℝ)|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)
    rw [hlin_cr]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin 3, |(b_vec i : ℝ) * M₂.cramer (e i) l|
        ≤ ∑ i : Fin 3, (b₂ ^ 2 * q h) * |(M₂.cramer (e i) l : ℝ)| := Finset.sum_le_sum fun i _ ↦
          (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hb_vec_le i) (abs_nonneg _))
      _ = (b₂ ^ 2 * q h) * ∑ i : Fin 3, |(M₂.cramer (e i) l : ℝ)| := (Finset.mul_sum _ _ _).symm
      _ ≤ (b₂ ^ 2 * q h) * K_M := mul_le_mul_of_nonneg_left (by linarith [hle_sum]) (by positivity)
      _ = C_u * q h := by ring
  let cr (l : Fin 3) : ℝ := (((M₂.cramer b_vec l : ℚ) / (tripleDet q r s 2 : ℚ) : ℚ) : ℝ)
  refine ⟨cr 0, cr 1, cr 2, hcramer_le 1, hcramer_le 2, fun j hj ↦ ?_⟩
  simpa only [Rat.cast_intCast, Rat.cast_add, Rat.cast_mul] using
    congrArg (Rat.cast : ℚ → ℝ) (exists_linear_comb_shift hdet hrec m h hmu_shift j hj)

/-- Two-sided multiplicative denominator estimate `q_k ≍ q_m * q_{k - m}` when blocks of
three-term recurrence coefficients match. -/
theorem lemma_2_2_growth {α β : ℝ} {q r s : ℕ → ℤ} {a b c : ℕ → ℚ}
    (hq : ∀ n, 0 < q n) (herr : HasApproxErrorBound α β q r s)
    (hbr : HasBoundedRatio q) (hgg : HasGeometricGrowth q)
    (hdet : HasNonzeroTripleDet q r s) (hrec : SatisfiesThreeTermRecurrence q r s a b c) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ ∀ m k : ℕ, 2 < m → m < k →
      (∀ i : ℕ, i ≤ m - 3 →
        (a (k - i), b (k - i), c (k - i)) = (a (m - i), b (m - i), c (m - i))) →
      C₁ * (q m : ℝ) * (q (k - m) : ℝ) ≤ (q k : ℝ) ∧
      (q k : ℝ) ≤ C₂ * (q m : ℝ) * (q (k - m) : ℝ) := by
  rw [hasApproxErrorBound_iff] at herr; obtain ⟨C_e, hC_e, herr'⟩ := herr
  obtain ⟨b₁, b₂, hb₁, hb₁_le, hb₂_ge, hpow⟩ := normalized_pow_bounds hq hbr
  have hb₂ : 0 < b₂ := zero_lt_one.trans_le hb₂_ge
  obtain ⟨K₂, θ, hK₂, hθ, hgeom⟩ := geometric_growth_two_indices hq hbr hgg
  obtain ⟨C_u, hC_u, hcramer⟩ :=
    exists_cramer_shift_bounds hq hb₂_ge (fun n d ↦ (hpow n d).2) hdet hrec
  set K₁ : ℝ := 2 * C_u * C_e
  obtain ⟨j₀_raw, hj₀_raw⟩ := pow_unbounded_of_one_lt (2 * K₁ / K₂) hθ; set j₀ : ℕ := max 3 j₀_raw
  have hj₀_pow : 2 * K₁ / K₂ < θ ^ j₀ :=
    hj₀_raw.trans_le (pow_le_pow_right₀ hθ.le (le_max_right 3 _))
  have hqj₀_pos : (0 : ℝ) < q j₀ := Int.cast_pos.mpr (hq j₀)
  have hq0_pos : (0 : ℝ) < q 0 := Int.cast_pos.mpr (hq 0)
  set C₁_hi : ℝ := (1 / 3) * b₁ ^ j₀ / (q j₀ : ℝ); set C₂_hi : ℝ := 3 * b₂ ^ j₀ / (q j₀ : ℝ)
  set C₁_lo : ℝ := b₁ ^ j₀ / (b₂ ^ j₀ * (q 0 : ℝ)); set C₂_lo : ℝ := b₂ ^ j₀ / (b₁ ^ j₀ * (q 0 : ℝ))
  set C₁ : ℝ := min C₁_hi C₁_lo; set C₂ : ℝ := max C₁ (max C₂_hi C₂_lo)
  refine ⟨C₁, C₂, lt_min (by positivity) (by positivity), le_max_left _ _, fun m k hm hmk hmu ↦ ?_⟩
  set h := k - m; have hmh : m + h = k := by omega
  have hqh_pos : (0 : ℝ) < q h := Int.cast_pos.mpr (hq h)
  have hqm_pos : (0 : ℝ) < q m := Int.cast_pos.mpr (hq m)
  by_cases hmj : m < j₀
  · have hshift (n : ℕ) : b₁ ^ j₀ * q n ≤ q (n + m) ∧ (q (n + m) : ℝ) ≤ b₂ ^ j₀ * q n :=
      ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hb₁.le hb₁_le hmj.le)
          (Int.cast_nonneg (hq n).le)).trans (hpow n m).1,
        (hpow n m).2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb₂_ge hmj.le)
          (Int.cast_nonneg (hq n).le))⟩
    obtain ⟨_, hqm_hi⟩ := by simpa only [Nat.zero_add] using hshift 0
    obtain ⟨hqk_lo, hqk_hi⟩ := by simpa only [Nat.add_comm h m, hmh] using hshift h
    exact ⟨(by gcongr; exact min_le_right _ _ :
          C₁ * q m * q h ≤ C₁_lo * (b₂ ^ j₀ * q 0) * q h).trans
        ((by simp only [C₁_lo]; field_simp : C₁_lo * (b₂ ^ j₀ * q 0) * q h = b₁ ^ j₀ * q h).le.trans
          hqk_lo),
      hqk_hi.trans ((by simp only [C₂_lo]; field_simp :
          b₂ ^ j₀ * q h = C₂_lo * (b₁ ^ j₀ * q 0) * q h).le.trans
        (by gcongr; exact (le_max_right C₂_hi C₂_lo).trans (le_max_right _ _)))⟩
  · push Not at hmj
    obtain ⟨U, V, W, hV_le, hW_le, hlin⟩ := hcramer m h fun n hn3 hnm ↦ by
      have hstep := hmu (m - n) (by omega)
      rwa [show k - (m - n) = n + h by omega, show m - (m - n) = n by omega] at hstep
    set U' : ℝ := U + V * α + W * β
    have hconj (j : ℕ) (hj_lo : j₀ ≤ j) (hj_hi : j ≤ m) :
        (1 / 2 : ℝ) * q (j + h) ≤ U' * q j ∧ U' * q j ≤ (3 / 2 : ℝ) * q (j + h) := by
      have hqj_eq : (q (j + h) : ℝ) = U' * q j -
          (V * ((q j : ℝ) * α - r j) + W * ((q j : ℝ) * β - s j)) := by
        rw [hlin j hj_hi]; simp only [U']; ring
      have he := approx_err_rpow_le hq herr' j
      have hr1 : (q j : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq j) (by norm_num)
      have herr_j : |V * ((q j : ℝ) * α - r j) + W * ((q j : ℝ) * β - s j)| ≤ K₁ * q h := by
        have heα := he.1.trans ((mul_le_mul_of_nonneg_left hr1 hC_e.le).trans_eq (mul_one C_e))
        have heβ := he.2.trans ((mul_le_mul_of_nonneg_left hr1 hC_e.le).trans_eq (mul_one C_e))
        calc |V * ((q j : ℝ) * α - r j) + W * ((q j : ℝ) * β - s j)|
            ≤ |V| * |(q j : ℝ) * α - r j| + |W| * |(q j : ℝ) * β - s j| := by
              grw [abs_add_le, abs_mul, abs_mul]
          _ ≤ (C_u * q h) * C_e + (C_u * q h) * C_e := by gcongr
          _ = K₁ * q h := by simp only [K₁]; ring
      have h1 := (div_lt_iff₀ hK₂).mp (hj₀_pow.trans_le (pow_le_pow_right₀ hθ.le hj_lo))
      have hg := hgeom h (j + h) (Nat.le_add_left h j); rw [Nat.add_sub_cancel] at hg
      have habs := abs_le.mp (herr_j.trans (show K₁ * q h ≤ (1 / 2 : ℝ) * q (j + h) by
        linarith [mul_le_mul_of_nonneg_right h1.le hqh_pos.le]))
      exact ⟨by linarith, by linarith⟩
    have hs_j₀ := hconj j₀ le_rfl hmj; have hs_m := hconj m hmj le_rfl; rw [hmh] at hs_m
    have hqj₀h_bd := hpow h j₀; rw [Nat.add_comm h j₀] at hqj₀h_bd
    have hm1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hqj₀_pos).mpr (by linarith [hqj₀h_bd.1]) :
      (1 / 2 : ℝ) * b₁ ^ j₀ * q h / q j₀ ≤ U') hqm_pos.le
    have hm2 := mul_le_mul_of_nonneg_right ((le_div_iff₀ hqj₀_pos).mpr (by linarith [hqj₀h_bd.2]) :
      U' ≤ (3 / 2 : ℝ) * b₂ ^ j₀ * q h / q j₀) hqm_pos.le
    refine ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hqm_pos.le)
        hqh_pos.le).trans (by rw [show C₁_hi * q m * q h = ((1 / 2 : ℝ) * b₁ ^ j₀ * q h / q j₀) *
          q m * (2 / 3 : ℝ) by simp only [C₁_hi]; ring]; linarith [hs_m.2]), ?_⟩
    have : 2 * (((3 / 2 : ℝ) * b₂ ^ j₀ * q h / q j₀) * q m) = C₂_hi * q m * q h := by
      simp only [C₂_hi]; ring
    exact (by linarith [hs_m.1] : (q k : ℝ) ≤ C₂_hi * q m * q h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_left C₂_hi C₂_lo).trans (le_max_right _ _)) hqm_pos.le)
      hqh_pos.le)

/-! ### 4. Bounded common divisor lemma -/

/-- Any integer triple `(Q, R, S)` with `Q ≠ 0` approximating a simultaneously badly approximable
pair `(α, β)` to order `|Q| ^ (-1 / 2)` has greatest common divisor dividing a positive integer
`G` depending only on `(α, β)` and `C₂`. -/
theorem lemma_2_3_gcd_dvd {α β : ℝ} (hBad : IsSimultaneouslyBadlyApproximable α β)
    {C₂ : ℝ} (hC₂ : 0 < C₂) :
    ∃ G : ℕ, 0 < G ∧ ∀ Q R S : ℤ, Q ≠ 0 → |(Q : ℝ) * α - R| ≤ |(Q : ℝ)| ^ (-1 / 2 : ℝ) →
      |(Q : ℝ) * β - S| ≤ C₂ * |(Q : ℝ)| ^ (-1 / 2 : ℝ) → Int.gcd Q (Int.gcd R S) ∣ G := by
  rw [isSimultaneouslyBadlyApproximable_iff] at hBad; obtain ⟨C, hC, hbd⟩ := hBad
  set M : ℝ := 1 + C₂; set G : ℕ := (Finset.Icc 1 (max 1 ⌊M / C⌋₊)).lcm id
  have hG_pos : 0 < G := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [Finset.lcm_eq_zero_iff] at h0
    rcases h0 with ⟨x, hx, hx0⟩; have := (Finset.mem_Icc.mp hx).1; simp only [id_eq] at hx0; omega
  have hpos_case (Q R S : ℤ) (hQ : 0 < Q) (hα : |(Q : ℝ) * α - R| ≤ (Q : ℝ) ^ (-1 / 2 : ℝ))
      (hβ : |(Q : ℝ) * β - S| ≤ C₂ * (Q : ℝ) ^ (-1 / 2 : ℝ)) : Int.gcd Q (Int.gcd R S) ∣ G := by
    set g : ℕ := Int.gcd Q (Int.gcd R S)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hQ.ne')
    obtain ⟨q₀, hQ_eq⟩ := Int.gcd_dvd_left Q (Int.gcd R S)
    obtain ⟨r₀, hR_eq⟩ := (Int.gcd_dvd_right Q (Int.gcd R S)).trans (Int.gcd_dvd_left R S)
    obtain ⟨s₀, hS_eq⟩ := (Int.gcd_dvd_right Q (Int.gcd R S)).trans (Int.gcd_dvd_right R S)
    have hq₀_pos : 0 < q₀ := Int.pos_of_mul_pos_right (hQ_eq ▸ hQ) (Int.natCast_pos.mpr hg_pos)
    have hQR_pos : (0 : ℝ) < Q := Int.cast_pos.mpr hQ
    have hscale (t₀ T : ℤ) (hT : T = (g : ℤ) * t₀) (γ : ℝ) :
        |(Q : ℝ) * γ - T| = (g : ℝ) * |(q₀ : ℝ) * γ - t₀| := by
      rw [hQ_eq, hT]; push_cast; rw [show (g : ℝ) * (q₀ : ℝ) * γ - (g : ℝ) * t₀ =
        (g : ℝ) * ((q₀ : ℝ) * γ - t₀) by ring, abs_mul, abs_of_pos (Nat.cast_pos.mpr hg_pos)]
    have hmax_le : (Q : ℝ) ^ (1 / 2 : ℝ) * max |(Q : ℝ) * α - R| |(Q : ℝ) * β - S| ≤ M :=
      (mul_le_mul_of_nonneg_left (max_le (hα.trans ((one_mul _).symm.trans_le
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂.le)
          (Real.rpow_nonneg hQR_pos.le _))))
        (hβ.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
          (Real.rpow_nonneg hQR_pos.le _)))) (Real.rpow_nonneg hQR_pos.le _)).trans_eq
        (by rw [mul_left_comm, rpow_half_mul_neg_half hQR_pos, mul_one])
    rw [hscale r₀ R hR_eq α, hscale s₀ S hS_eq β,
      show (Q : ℝ) = (g : ℝ) * (q₀ : ℝ) by rw [hQ_eq]; push_cast; rfl,
      ← mul_max_of_nonneg _ _ (Nat.cast_nonneg g),
      Real.mul_rpow (Nat.cast_nonneg g) (Int.cast_nonneg hq₀_pos.le)] at hmax_le
    have hgC_le : (g : ℝ) * C ≤ M := calc (g : ℝ) * C
      _ ≤ (g : ℝ) ^ (1 / 2 : ℝ) * (g : ℝ) * C := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (Nat.cast_nonneg g)
            (Real.one_le_rpow (by exact_mod_cast hg_pos) (by norm_num))) hC.le
      _ ≤ (g : ℝ) ^ (1 / 2 : ℝ) * (g : ℝ) *
            ((q₀ : ℝ) ^ (1 / 2 : ℝ) * max |(q₀ : ℝ) * α - r₀| |(q₀ : ℝ) * β - s₀|) :=
          mul_le_mul_of_nonneg_left (hbd q₀ r₀ s₀ hq₀_pos) (by positivity)
      _ = (g : ℝ) ^ (1 / 2 : ℝ) * (q₀ : ℝ) ^ (1 / 2 : ℝ) *
            ((g : ℝ) * max |(q₀ : ℝ) * α - r₀| |(q₀ : ℝ) * β - s₀|) := by ring
      _ ≤ M := hmax_le
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr
      ⟨hg_pos, (Nat.le_floor ((le_div_iff₀ hC).mpr hgC_le)).trans (le_max_right 1 _)⟩)
  refine ⟨G, hG_pos, fun Q R S hQ hα hβ ↦ ?_⟩
  rcases lt_or_gt_of_ne hQ with hneg | hpos
  · have hflip (T : ℤ) (γ : ℝ) : |((-Q : ℤ) : ℝ) * γ - (-T : ℤ)| = |(Q : ℝ) * γ - T| := by
      push_cast; rw [← abs_neg]; congr 1; ring
    have hq_abs : ((-Q : ℤ) : ℝ) = |(Q : ℝ)| := by
      push_cast; exact (abs_of_neg (Int.cast_lt_zero.mpr hneg)).symm
    simpa [Int.gcd] using hpos_case (-Q) (-R) (-S) (neg_pos.mpr hneg)
      (by rwa [hflip, hq_abs]) (by rwa [hflip, hq_abs])
  · rw [abs_of_pos (Int.cast_pos.mpr hpos)] at hα hβ; exact hpos_case Q R S hpos hα hβ

/-! ### 5. Main theorem on `(Ldiv2)` from recurrent coefficient words -/

private lemma exists_shift_ge_of_isPrefixRecurrent {α : Type*} {w : ℕ → α}
    (hw : IsPrefixRecurrent w) (M N : ℕ) : ∃ s : ℕ, M ≤ s ∧ ∀ n ≤ N, w n = w (n + s) := by
  rw [isPrefixRecurrent_iff] at hw; induction M with
  | zero => exact ⟨0, le_rfl, fun _ _ ↦ rfl⟩
  | succ M ih =>
    obtain ⟨s₁, hs₁_ge, hs₁_eq⟩ := ih; obtain ⟨s₂, hs₂_pos, hs₂_eq⟩ := hw (N + s₁)
    exact ⟨s₁ + s₂, by omega, fun n hn ↦ by
      rw [hs₁_eq n hn, hs₂_eq (n + s₁) (by omega), Nat.add_assoc]⟩

private lemma exists_recurrent_index_tower {α : Type*} {μ : ℕ → α}
    (hword : IsPrefixRecurrent (fun n ↦ μ (n + 3))) {L : ℕ} (hL : 0 < L) :
    ∃ kseq : ℕ → ℕ, (∀ i, 3 ≤ kseq i) ∧
      ∀ i h, i < h → kseq i + L ≤ kseq h ∧ ∀ j ≤ kseq i - 3, μ (kseq h - j) = μ (kseq i - j) := by
  classical
  let step (cur : { m : ℕ // 3 ≤ m }) : { nxt : { m : ℕ // 3 ≤ m } //
      cur.1 + L ≤ nxt.1 ∧ ∀ j ≤ cur.1 - 3, μ (nxt.1 - j) = μ (cur.1 - j) } :=
    let hex := exists_shift_ge_of_isPrefixRecurrent hword L (cur.1 - 3)
    let s := Classical.choose hex; have hs := Classical.choose_spec hex
    ⟨⟨cur.1 + s, le_trans cur.2 (Nat.le_add_right _ _)⟩, Nat.add_le_add_left hs.1 cur.1,
      fun j hj ↦ by
        have h1 := hs.2 (cur.1 - 3 - j) (Nat.sub_le _ _); have hm3 := cur.2
        rw [show cur.1 - 3 - j + 3 = cur.1 - j by omega,
          show cur.1 - 3 - j + s + 3 = cur.1 + s - j by omega] at h1; exact h1.symm⟩
  let kseqP : ℕ → { m : ℕ // 3 ≤ m } := Nat.rec ⟨3, le_rfl⟩ (fun _ cur ↦ (step cur).1)
  let kseq : ℕ → ℕ := fun i ↦ (kseqP i).1
  have hk_step (t : ℕ) : kseq t + L ≤ kseq (t + 1) ∧
      ∀ j ≤ kseq t - 3, μ (kseq (t + 1) - j) = μ (kseq t - j) := (step (kseqP t)).2
  have hchain (i d : ℕ) : kseq i + L ≤ kseq (i + d + 1) ∧
      ∀ j ≤ kseq i - 3, μ (kseq (i + d + 1) - j) = μ (kseq i - j) := by
    induction d with
    | zero => simpa [Nat.add_assoc] using hk_step i
    | succ d ih =>
      have hs := hk_step (i + d + 1); have hidx : i + (d + 1) + 1 = i + d + 1 + 1 := by omega
      exact ⟨by rw [hidx]; omega, fun j hj ↦ by
        rw [hidx]; exact (hs.2 j (hj.trans (Nat.sub_le_sub_right (by omega) 3))).trans (ih.2 j hj)⟩
  refine ⟨kseq, fun i ↦ (kseqP i).2, fun i h hih ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hih; exact hchain i d

private lemma exists_projective_close_pair {v : ℕ → (Fin 3 → ℝ)} (hv : ∀ t, v t ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₁ t₂ : ℕ, t₁ < t₂ ∧ ∃ lam : ℝ, ∀ j : Fin 3, |v t₂ j - lam * v t₁ j| ≤ δ * ‖v t₂‖ := by
  have hnorm_pos (t : ℕ) : 0 < ‖v t‖ := norm_pos_iff.mpr (hv t)
  let u : ℕ → (Fin 3 → ℝ) := fun t ↦ (‖v t‖)⁻¹ • v t
  have hu_mem (t : ℕ) : u t ∈ Set.Icc (-1 : Fin 3 → ℝ) 1 := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;>
    · have habs : |u t j| ≤ 1 := by
        simp only [u, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr (hnorm_pos t))]
        exact (inv_mul_le_one₀ (hnorm_pos t)).mpr (norm_le_pi_norm (v t) j)
      simp only [Pi.neg_apply, Pi.one_apply]; linarith [(abs_le.mp habs).1, (abs_le.mp habs).2]
  obtain ⟨x₀, -, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hu_mem
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_tend (δ / 2) (half_pos hδ)
  set t₁ := φ N; set t₂ := φ (N + 1)
  have hdist : ‖u t₂ - u t₁‖ ≤ δ := by
    rw [← dist_eq_norm]
    have h1 : dist (u t₂) x₀ < δ / 2 := hN (N + 1) (Nat.le_succ N)
    have h0 : dist (u t₁) x₀ < δ / 2 := hN N le_rfl
    exact (dist_triangle_right _ _ x₀).trans (by linarith)
  refine ⟨t₁, t₂, hφ_mono (Nat.lt_succ_self N), ‖v t₂‖ / ‖v t₁‖, fun j ↦ ?_⟩
  have hid : v t₂ j - ‖v t₂‖ / ‖v t₁‖ * v t₁ j = ‖v t₂‖ * (u t₂ j - u t₁ j) := by
    have h1 := (hnorm_pos t₁).ne'; have h2 := (hnorm_pos t₂).ne'
    simp only [u, Pi.smul_apply, smul_eq_mul]; field_simp
  rw [hid, abs_mul, abs_of_pos (hnorm_pos t₂), mul_comm δ]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (u t₂ - u t₁) j).trans hdist) (hnorm_pos t₂).le

private lemma dvd_detX_detY_of_zmod_eq {q r : ℕ → ℤ} {D m k : ℕ}
    (hq_eq : ∀ j : Fin 3, (q (m - (j : ℕ)) : ZMod D) = (q (k - (j : ℕ)) : ZMod D))
    (hr_eq : ∀ j : Fin 3, (r (m - (j : ℕ)) : ZMod D) = (r (k - (j : ℕ)) : ZMod D)) :
    (D : ℤ) ∣ detX q r m k ∧ (D : ℤ) ∣ detY q r m k := by
  refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ D).mp ?_,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ D).mp ?_⟩
  · rw [detX_def, Matrix.det_fin_three]; push_cast
    simp only [Matrix.of_apply, hq_eq 0, hq_eq 1, hq_eq 2]; ring
  · rw [detY_def, Matrix.det_fin_three]; push_cast
    simp only [Matrix.of_apply, hr_eq 0, hr_eq 1, hr_eq 2]; ring

private lemma ratio_bounds_detX_detZ {α β : ℝ} {q r s : ℕ → ℤ} {a b c : ℕ → ℚ}
    (hq : ∀ n, 0 < q n) (herr : HasApproxErrorBound α β q r s) (hbr : HasBoundedRatio q)
    (hdet : HasNonzeroTripleDet q r s) (hrec : SatisfiesThreeTermRecurrence q r s a b c) :
    ∃ C_X C₂ : ℝ, 0 < C_X ∧ 0 < C₂ ∧ ∀ m k : ℕ, 2 < m → m < k → detX q r m k ≠ 0 →
      (∀ i ≤ m - 3, (a (k - i), b (k - i), c (k - i)) = (a (m - i), b (m - i), c (m - i))) →
      (q (k - m) : ℝ) ^ (-1 / 2 : ℝ) ≤ C_X ^ (1 / 2 : ℝ) * |(detX q r m k : ℝ)| ^ (-1 / 2 : ℝ) ∧
      |(detX q r m k : ℝ) * β - detZ q r s m k| ≤ C₂ * |(detX q r m k : ℝ)| ^ (-1 / 2 : ℝ) := by
  obtain ⟨C₁_21, C₂_21, hC₁_21, hC₂_21, hbounds_21⟩ := lemma_2_1_bounds hq herr hbr
  obtain ⟨C_Δ, hC_Δ, hΔ_bd⟩ := exists_bound_abs_tripleDet hq herr hbr hdet
  obtain ⟨b₁, b₂, hb₁, _, hb₂_ge, hpow⟩ := normalized_pow_bounds hq hbr
  have hb₂ : 0 < b₂ := zero_lt_one.trans_le hb₂_ge
  have hq2_pos : (0 : ℝ) < q 2 := Int.cast_pos.mpr (hq 2)
  set C_X : ℝ := C_Δ * C₁_21 * (q 2 : ℝ) ^ (1 / 2 : ℝ) * b₂ ^ 2
  set C_β : ℝ := C_Δ * C₂_21 * (q 2 : ℝ) ^ (1 / 2 : ℝ) * (b₁ ^ 2) ^ (-1 / 2 : ℝ)
  have hC_X : 0 < C_X := by positivity
  have hC_β : 0 < C_β := by positivity
  refine ⟨C_X, C_β * C_X ^ (1 / 2 : ℝ), hC_X, by positivity, fun m k hm2 hmk hQ₀_ne hmu_ih ↦ ?_⟩
  have hratio := lemma_2_2_ratio_eq hdet hrec hm2 hmk hmu_ih
  have hΔ_ratio_le : |(tripleDet q r s m : ℝ)| / |(tripleDet q r s 2 : ℝ)| ≤ C_Δ :=
    (div_le_self (abs_nonneg _) (hΔ_bd 2 le_rfl).1).trans (hΔ_bd m hm2.le).2
  have hratio_mul {X X₂ : ℤ} (hr : (X : ℚ) / tripleDet q r s m = (X₂ : ℚ) / tripleDet q r s 2) :
      (X : ℝ) = ((tripleDet q r s m : ℝ) / (tripleDet q r s 2 : ℝ)) * (X₂ : ℝ) := by
    have hΔm_ne : (tripleDet q r s m : ℝ) ≠ 0 :=
      Int.cast_ne_zero.mpr (hasNonzeroTripleDet_iff.mp hdet m hm2.le)
    have hrR := congrArg (Rat.cast : ℚ → ℝ) hr; push_cast at hrR; rw [div_eq_iff hΔm_ne] at hrR
    rw [hrR]; ring
  have hQ₀_eq := hratio_mul hratio.1; have hS₀_eq := hratio_mul hratio.2.2
  have h2_bd := hbounds_21 2 (k - m + 2) le_rfl (by omega)
  have hqh_pos : (0 : ℝ) < q (k - m) := Int.cast_pos.mpr (hq _)
  have hQ₀_le : |(detX q r m k : ℝ)| ≤ C_X * q (k - m) := by
    have hx2 := ((le_max_left _ _).trans h2_bd.1).trans
      (mul_le_mul_of_nonneg_left (hpow (k - m) 2).2 (by positivity))
    rw [hQ₀_eq, abs_mul, abs_div]
    exact (mul_le_mul hΔ_ratio_le hx2 (abs_nonneg _) hC_Δ.le).trans_eq (by ring)
  have hqh_rpow_le : (q (k - m) : ℝ) ^ (-1 / 2 : ℝ) ≤
      C_X ^ (1 / 2 : ℝ) * |(detX q r m k : ℝ)| ^ (-1 / 2 : ℝ) := by
    have h1 := (Real.mul_rpow hC_X.le hqh_pos.le).symm.trans_le (Real.rpow_le_rpow_of_nonpos
      (abs_pos.mpr (Int.cast_ne_zero.mpr hQ₀_ne)) hQ₀_le (by norm_num : (-1 / 2 : ℝ) ≤ 0))
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hC_X.le (1 / 2 : ℝ))
    rwa [← mul_assoc, rpow_half_mul_neg_half hC_X, one_mul] at h2
  have hrpow2 := (Real.rpow_le_rpow_of_nonpos (by positivity) (hpow (k - m) 2).1
    (by norm_num : (-1 / 2 : ℝ) ≤ 0)).trans_eq (Real.mul_rpow (by positivity) hqh_pos.le)
  have hz2 := ((le_max_right _ _).trans h2_bd.2).trans
    (mul_le_mul_of_nonneg_left hrpow2 (by positivity))
  refine ⟨hqh_rpow_le, ?_⟩
  rw [show (detX q r m k : ℝ) * β - detZ q r s m k = ((tripleDet q r s m : ℝ) /
    (tripleDet q r s 2 : ℝ)) * ((detX q r 2 (k - m + 2) : ℝ) * β - detZ q r s 2 (k - m + 2)) by
    rw [hQ₀_eq, hS₀_eq]; ring, abs_mul, abs_div]
  exact ((mul_le_mul hΔ_ratio_le hz2 (abs_nonneg _) hC_Δ.le).trans_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_left hqh_rpow_le hC_β.le).trans_eq (by ring))

private lemma exists_div_approx_unreduced {α β : ℝ} (hBad : IsSimultaneouslyBadlyApproximable α β)
    {q r s : ℕ → ℤ} (hq : ∀ n, 0 < q n) (herr : HasApproxErrorBound α β q r s)
    (hbr : HasBoundedRatio q) (hgg : HasGeometricGrowth q)
    (hdet : HasNonzeroTripleDet q r s) {a b c : ℕ → ℚ}
    (hrec : SatisfiesThreeTermRecurrence q r s a b c)
    (hword : IsPrefixRecurrent (fun n ↦ (a (n + 3), b (n + 3), c (n + 3)))) :
    ∃ C₂ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ D : ℕ, 0 < D →
      ∃ Q R S : ℤ, 0 < Q ∧ |(Q : ℝ) * α - R| ≤ ε * (Q : ℝ) ^ (-1 / 2 : ℝ) ∧
        |(Q : ℝ) * β - S| ≤ C₂ * (Q : ℝ) ^ (-1 / 2 : ℝ) ∧ (D : ℤ) ∣ Q ∧ (D : ℤ) ∣ R := by
  classical
  obtain ⟨L, hL, hne_zero⟩ := lemma_2_1_ne_zero hq herr hbr hgg hdet
  obtain ⟨C₁_22, _, hC₁_22, _, hgrowth_22⟩ := lemma_2_2_growth hq herr hbr hgg hdet hrec
  obtain ⟨C_X, C₂, hC_X, hC₂, hratio_bd⟩ := ratio_bounds_detX_detZ hq herr hbr hdet hrec
  obtain ⟨W₂, C_err, _, hW₂, hC_err, _, _, hwin⟩ := window_err_bounds hq herr hbr
  set C_α : ℝ := 6 * W₂ * C_err ^ 2 * C₁_22 ^ (-1 / 2 : ℝ) * C_X ^ (1 / 2 : ℝ)
  have hC_α : 0 < C_α := by positivity
  obtain ⟨kseq, hk3, htower⟩ :=
    exists_recurrent_index_tower (μ := fun n ↦ (a n, b n, c n)) hword hL
  refine ⟨C₂, hC₂, fun ε hε D hD ↦ ?_⟩; have : NeZero D := ⟨hD.ne'⟩
  let modTuple : ℕ → (Fin 3 → ZMod D) × (Fin 3 → ZMod D) :=
    fun i ↦ (fun j ↦ (q (kseq i - (j : ℕ)) : ZMod D), fun j ↦ (r (kseq i - (j : ℕ)) : ZMod D))
  obtain ⟨p₀, hp₀⟩ := Finite.exists_infinite_fiber modTuple
  have hH : (modTuple ⁻¹' {p₀}).Infinite := Set.infinite_coe_iff.mp hp₀
  let idxPair : ℕ → { i : ℕ // i ∈ modTuple ⁻¹' {p₀} } :=
    Nat.rec ⟨hH.nonempty.some, hH.nonempty.some_mem⟩ fun _ cur ↦
      let hex := hH.exists_gt cur.1; ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  let idx : ℕ → ℕ := fun t ↦ (idxPair t).1
  let α_err (n : ℕ) : ℝ := (q n : ℝ) * α - r n
  have hv_ne (t : ℕ) : (fun j : Fin 3 ↦ α_err (kseq (idx t) - (j : ℕ))) ≠ 0 := fun h0 ↦ by
    have h00 : α_err (kseq (idx t)) = 0 := by simpa using congrFun h0 0
    exact hBad.irrational_fst ⟨(r (kseq (idx t)) : ℚ) / (q (kseq (idx t)) : ℚ), by
      push_cast; rw [div_eq_iff (Int.cast_ne_zero.mpr (hq _).ne')]
      dsimp only [α_err] at h00; linarith⟩
  obtain ⟨t₁, t₂, ht_lt, lam, hlam⟩ := exists_projective_close_pair hv_ne (div_pos hε hC_α)
  obtain ⟨hgap_ih, hmu_ih⟩ := htower (idx t₁) (idx t₂) ((strictMono_nat_of_lt_succ fun t ↦
    (Classical.choose_spec (hH.exists_gt (idxPair t).1)).2) ht_lt)
  set m := kseq (idx t₁); set k := kseq (idx t₂)
  have hm2 : 2 < m := lt_of_lt_of_le (by omega) (hk3 (idx t₁)); have hmk : m < k := by omega
  set Q₀ := detX q r m k; set R₀ := detY q r m k; set S₀ := detZ q r s m k
  have hQ₀_ne : Q₀ ≠ 0 := hne_zero m k hm2.le hmk (by omega)
  have hmod_eq : modTuple (idx t₁) = modTuple (idx t₂) :=
    ((idxPair t₁).2 : modTuple _ = p₀).trans ((idxPair t₂).2 : modTuple _ = p₀).symm
  have hdvd₀ := dvd_detX_detY_of_zmod_eq (m := m) (k := k) (D := D)
    (fun j ↦ congrFun (congrArg Prod.fst hmod_eq) j)
    (fun j ↦ congrFun (congrArg Prod.snd hmod_eq) j)
  obtain ⟨hqh_rpow_le, hβ_bd⟩ := hratio_bd m k hm2 hmk hQ₀_ne hmu_ih
  have hα_bd : |(Q₀ : ℝ) * α - R₀| ≤ ε * |(Q₀ : ℝ)| ^ (-1 / 2 : ℝ) := by
    have hqm_pos : (0 : ℝ) < q m := Int.cast_pos.mpr (hq m)
    have hqk_pos : (0 : ℝ) < q k := Int.cast_pos.mpr (hq k)
    have hqh_pos : (0 : ℝ) < q (k - m) := Int.cast_pos.mpr (hq _)
    have hdet_lam : (Q₀ : ℝ) * α - R₀ = -(col3Matrix (fun j ↦ (q (m - (j : ℕ)) : ℝ))
        (fun j ↦ α_err (m - (j : ℕ)))
        (fun j ↦ α_err (k - (j : ℕ)) - lam * α_err (m - (j : ℕ)))).det := by
      have h1 := detX_mul_sub_mixed q r r m k α α; rw [col3Matrix_det_eq_detY] at h1; rw [h1]
      congr 1; simp only [col3Matrix, Matrix.det_fin_three, Matrix.of_apply, α_err]; ring
    have hqk_Q₀ : (q k : ℝ) ^ (-1 / 2 : ℝ) ≤ C₁_22 ^ (-1 / 2 : ℝ) * C_X ^ (1 / 2 : ℝ) *
        (q m : ℝ) ^ (-1 / 2 : ℝ) * |(Q₀ : ℝ)| ^ (-1 / 2 : ℝ) :=
      ((Real.rpow_le_rpow_of_nonpos (by positivity) (hgrowth_22 m k hm2 hmk hmu_ih).1
        (by norm_num)).trans_eq (by rw [Real.mul_rpow (by positivity) hqh_pos.le,
          Real.mul_rpow hC₁_22.le hqm_pos.le])).trans
        ((mul_le_mul_of_nonneg_left hqh_rpow_le (by positivity)).trans_eq (by ring))
    rw [hdet_lam, abs_neg]
    calc |(col3Matrix _ _ _).det|
        ≤ 6 * (W₂ * q m) * (C_err * (q m : ℝ) ^ (-1 / 2 : ℝ)) *
            ((ε / C_α) * (C_err * (q k : ℝ) ^ (-1 / 2 : ℝ))) :=
          abs_det_col3Matrix_le (fun j ↦ by
            rw [abs_of_pos (Int.cast_pos.mpr (hq _))]; exact (hwin m hm2.le j).1)
            (fun j ↦ (hwin m hm2.le j).2.1) (fun j ↦ (hlam j).trans (mul_le_mul_of_nonneg_left
              ((pi_norm_le_iff_of_nonneg (mul_nonneg hC_err.le (Real.rpow_nonneg hqk_pos.le _))).mpr
                fun j' ↦ (hwin k (by omega) j').2.1) (by positivity)))
      _ ≤ 6 * (W₂ * q m) * (C_err * (q m : ℝ) ^ (-1 / 2 : ℝ)) *
            ((ε / C_α) * (C_err * (C₁_22 ^ (-1 / 2 : ℝ) * C_X ^ (1 / 2 : ℝ) *
              (q m : ℝ) ^ (-1 / 2 : ℝ) * |(Q₀ : ℝ)| ^ (-1 / 2 : ℝ)))) := by gcongr
      _ = (ε / C_α * C_α) * ((q m : ℝ) * (q m : ℝ) ^ (-1 / 2 : ℝ) * (q m : ℝ) ^ (-1 / 2 : ℝ)) *
            |(Q₀ : ℝ)| ^ (-1 / 2 : ℝ) := by simp only [C_α]; ring
      _ = ε * |(Q₀ : ℝ)| ^ (-1 / 2 : ℝ) := by
          rw [div_mul_cancel₀ _ hC_α.ne', mul_rpow_neg_half_eq_rpow_half hqm_pos,
            rpow_half_mul_neg_half hqm_pos, mul_one]
  rcases lt_or_gt_of_ne hQ₀_ne with hneg | hpos
  · have hq_abs : ((-Q₀ : ℤ) : ℝ) = |(Q₀ : ℝ)| := by
      push_cast; exact (abs_of_neg (Int.cast_lt_zero.mpr hneg)).symm
    have heq (T₀ : ℤ) (γ : ℝ) : |((-Q₀ : ℤ) : ℝ) * γ - (-T₀ : ℤ)| = |(Q₀ : ℝ) * γ - T₀| := by
      push_cast; rw [← abs_neg]; congr 1; ring
    exact ⟨-Q₀, -R₀, -S₀, neg_pos.mpr hneg, by rwa [heq, hq_abs], by rwa [heq, hq_abs],
      hdvd₀.1.neg_right, hdvd₀.2.neg_right⟩
  · exact ⟨Q₀, R₀, S₀, hpos, by rwa [abs_of_pos (Int.cast_pos.mpr hpos)] at hα_bd,
      by rwa [abs_of_pos (Int.cast_pos.mpr hpos)] at hβ_bd, hdvd₀.1, hdvd₀.2⟩

/-- For a simultaneously badly approximable pair `(α, β)` admitting a positive-denominator
approximation sequence `(q, r, s)` with prefix-recurrent three-term recurrence word, `(α, β)`
satisfies `(Ldiv2)` together with the quantitative simultaneous divisibility bound on primitive
triples with `D ∣ Q` and `D ∣ R`. -/
theorem theorem_1_3 {α β : ℝ} (hBad : IsSimultaneouslyBadlyApproximable α β)
    {q r s : ℕ → ℤ} (hq : ∀ n, 0 < q n) (herr : HasApproxErrorBound α β q r s)
    (hbr : HasBoundedRatio q) (hgg : HasGeometricGrowth q)
    (hdet : HasNonzeroTripleDet q r s) {a b c : ℕ → ℚ}
    (hrec : SatisfiesThreeTermRecurrence q r s a b c)
    (hword : IsPrefixRecurrent (fun n ↦ (a (n + 3), b (n + 3), c (n + 3)))) :
    SatisfiesLittlewoodDiv2 α β ∧
      ∃ C₂ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ D : ℕ, 0 < D →
        ∃ Q R S : ℤ, 0 < Q ∧ Int.gcd Q (Int.gcd R S) = 1 ∧
          |(Q : ℝ) * α - R| ≤ ε * (Q : ℝ) ^ (-1 / 2 : ℝ) ∧
          |(Q : ℝ) * β - S| ≤ C₂ * (Q : ℝ) ^ (-1 / 2 : ℝ) ∧ (D : ℤ) ∣ Q ∧ (D : ℤ) ∣ R := by
  obtain ⟨C₂, hC₂, hunred⟩ := exists_div_approx_unreduced hBad hq herr hbr hgg hdet hrec hword
  obtain ⟨G, hG, hgcd_dvd⟩ := lemma_2_3_gcd_dvd hBad hC₂
  have hmain : ∀ ε > (0 : ℝ), ∀ D : ℕ, 0 < D →
      ∃ Q R S : ℤ, 0 < Q ∧ Int.gcd Q (Int.gcd R S) = 1 ∧
        |(Q : ℝ) * α - R| ≤ ε * (Q : ℝ) ^ (-1 / 2 : ℝ) ∧
        |(Q : ℝ) * β - S| ≤ C₂ * (Q : ℝ) ^ (-1 / 2 : ℝ) ∧ (D : ℤ) ∣ Q ∧ (D : ℤ) ∣ R := by
    intro ε hε D hD; set ε₁ : ℝ := min ε 1; have hε₁_pos : 0 < ε₁ := lt_min hε zero_lt_one
    obtain ⟨Q, R, S, hQ_pos, hα_Q, hβ_Q, hGD_Q, hGD_R⟩ :=
      hunred ε₁ hε₁_pos (G * D) (Nat.mul_pos hG hD)
    have hQR_pos : (0 : ℝ) < Q := Int.cast_pos.mpr hQ_pos
    set g : ℕ := Int.gcd Q (Int.gcd R S)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hQ_pos.ne')
    have hg_dvd_G : g ∣ G := hgcd_dvd Q R S hQ_pos.ne'
      (by rw [abs_of_pos hQR_pos]; exact hα_Q.trans ((mul_le_mul_of_nonneg_right (min_le_right ε 1)
        (Real.rpow_nonneg hQR_pos.le _)).trans_eq (one_mul _))) (by rwa [abs_of_pos hQR_pos])
    obtain ⟨Q', hQ_eq⟩ := Int.gcd_dvd_left Q (Int.gcd R S)
    obtain ⟨R', hR_eq⟩ := (Int.gcd_dvd_right Q (Int.gcd R S)).trans (Int.gcd_dvd_left R S)
    obtain ⟨S', hS_eq⟩ := (Int.gcd_dvd_right Q (Int.gcd R S)).trans (Int.gcd_dvd_right R S)
    have hQ'_pos : 0 < Q' := Int.pos_of_mul_pos_right (hQ_eq ▸ hQ_pos) (Int.natCast_pos.mpr hg_pos)
    have hQ'R_pos : (0 : ℝ) < Q' := Int.cast_pos.mpr hQ'_pos
    have hgR_pos : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
    have hcop : Int.gcd Q' (Int.gcd R' S') = 1 := by
      set g' : ℕ := Int.gcd Q' (Int.gcd R' S')
      have hdvd {X X' : ℤ} (hX : X = (g : ℤ) * X') (hd : (g' : ℤ) ∣ X') : g * g' ∣ X.natAbs := by
        rw [hX, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_dvd_mul_left g (Int.natCast_dvd.mp hd)
      have hle := Nat.le_of_dvd hg_pos (Nat.dvd_gcd
        (hdvd hQ_eq (Int.gcd_dvd_left Q' (Int.gcd R' S')))
        (Nat.dvd_gcd (hdvd hR_eq ((Int.gcd_dvd_right Q' _).trans (Int.gcd_dvd_left R' S')))
          (hdvd hS_eq ((Int.gcd_dvd_right Q' _).trans (Int.gcd_dvd_right R' S')))))
      have : 0 < g' := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hQ'_pos.ne'); nlinarith
    have hdvd_cancel {X' : ℤ} (hGD : ((G * D : ℕ) : ℤ) ∣ (g : ℤ) * X') : (D : ℤ) ∣ X' := by
      obtain ⟨kG, rfl⟩ := hg_dvd_G
      have hmul : (g : ℤ) * ((kG * D : ℕ) : ℤ) ∣ (g : ℤ) * X' := by
        simpa [Nat.cast_mul, mul_assoc] using hGD
      exact (dvd_mul_left (D : ℤ) (kG : ℤ)).trans (by simpa [Nat.cast_mul] using
        (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hg_pos.ne')).mp hmul)
    have hshrink {T' : ℤ} {γ K : ℝ} (hK : 0 ≤ K) (hbd : |(((g : ℤ) * Q' : ℤ) : ℝ) * γ -
        ((g : ℤ) * T' : ℤ)| ≤ K * (((g : ℤ) * Q' : ℤ) : ℝ) ^ (-1 / 2 : ℝ)) :
        |(Q' : ℝ) * γ - T'| ≤ K * (Q' : ℝ) ^ (-1 / 2 : ℝ) := by
      have hg_le : (g : ℝ) ^ (-1 / 2 : ℝ) ≤ g := (Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast hg_pos) (by norm_num)).trans (by exact_mod_cast hg_pos)
      refine le_of_mul_le_mul_left ?_ hgR_pos
      calc (g : ℝ) * |(Q' : ℝ) * γ - T'|
          = |(((g : ℤ) * Q' : ℤ) : ℝ) * γ - ((g : ℤ) * T' : ℤ)| := by
            push_cast; rw [show (g : ℝ) * (Q' : ℝ) * γ - (g : ℝ) * T' =
              (g : ℝ) * ((Q' : ℝ) * γ - T') by ring, abs_mul, abs_of_pos hgR_pos]
        _ ≤ K * ((g : ℝ) ^ (-1 / 2 : ℝ) * (Q' : ℝ) ^ (-1 / 2 : ℝ)) := by
            simpa [Int.cast_mul, Int.cast_natCast, Real.mul_rpow hgR_pos.le hQ'R_pos.le] using hbd
        _ ≤ K * ((g : ℝ) * (Q' : ℝ) ^ (-1 / 2 : ℝ)) := by gcongr
        _ = (g : ℝ) * (K * (Q' : ℝ) ^ (-1 / 2 : ℝ)) := by ring
    exact ⟨Q', R', S', hQ'_pos, hcop,
      (hshrink hε₁_pos.le (by rwa [← hQ_eq, ← hR_eq])).trans
        (mul_le_mul_of_nonneg_right (min_le_left ε 1) (Real.rpow_nonneg hQ'R_pos.le _)),
      hshrink hC₂.le (by rwa [← hQ_eq, ← hS_eq]),
      hdvd_cancel (hQ_eq ▸ hGD_Q), hdvd_cancel (hR_eq ▸ hGD_R)⟩
  refine ⟨?_, C₂, hC₂, hmain⟩; rw [satisfiesLittlewoodDiv2_iff]; intro ε₀ hε₀ D hD
  obtain ⟨Q, R, S, hQ, hcop, hα_bd, hβ_bd, hDQ, hDR⟩ := hmain (ε₀ / C₂) (div_pos hε₀ hC₂) D hD
  have hQR_pos : (0 : ℝ) < Q := Int.cast_pos.mpr hQ; refine ⟨Q, R, S, hQ, ?_, hDQ, hDR, hcop⟩
  calc (Q : ℝ) * |(Q : ℝ) * α - R| * |(Q : ℝ) * β - S|
      ≤ (Q : ℝ) * ((ε₀ / C₂) * (Q : ℝ) ^ (-1 / 2 : ℝ)) * (C₂ * (Q : ℝ) ^ (-1 / 2 : ℝ)) := by gcongr
    _ = (ε₀ / C₂ * C₂) *
          ((Q : ℝ) ^ (1 : ℝ) * ((Q : ℝ) ^ (-1 / 2 : ℝ) * (Q : ℝ) ^ (-1 / 2 : ℝ))) := by
        rw [Real.rpow_one]; ring
    _ = ε₀ := by rw [div_mul_cancel₀ _ hC₂.ne', ← Real.rpow_add hQR_pos, ← Real.rpow_add hQR_pos]
                 norm_num

/-- Existentially packaged form of the recurrent-word divisibility theorem, making explicit that
the constant `C₂` in the quantitative bound depends only on `(α, β)`. -/
theorem theorem_1_3_exists {α β : ℝ} (hBad : IsSimultaneouslyBadlyApproximable α β)
    (hSeq : ∃ (q r s : ℕ → ℤ) (a b c : ℕ → ℚ),
      (∀ n, 0 < q n) ∧ HasApproxErrorBound α β q r s ∧ HasBoundedRatio q ∧
        HasGeometricGrowth q ∧ HasNonzeroTripleDet q r s ∧
        SatisfiesThreeTermRecurrence q r s a b c ∧
        IsPrefixRecurrent (fun n ↦ (a (n + 3), b (n + 3), c (n + 3)))) :
    SatisfiesLittlewoodDiv2 α β ∧
      ∃ C₂ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ D : ℕ, 0 < D →
        ∃ Q R S : ℤ, 0 < Q ∧ Int.gcd Q (Int.gcd R S) = 1 ∧
          |(Q : ℝ) * α - R| ≤ ε * (Q : ℝ) ^ (-1 / 2 : ℝ) ∧
          |(Q : ℝ) * β - S| ≤ C₂ * (Q : ℝ) ^ (-1 / 2 : ℝ) ∧ (D : ℤ) ∣ Q ∧ (D : ℤ) ∣ R := by
  obtain ⟨q, r, s, a, b, c, hq, herr, hbr, hgg, hdet, hrec, hword⟩ := hSeq
  exact theorem_1_3 hBad hq herr hbr hgg hdet hrec hword

/-- Formulation of the recurrent-word divisibility theorem taking factor recurrence
`InfiniteWord.IsRecurrentOneSided` of the shifted coefficient word. -/
theorem theorem_1_3_of_isRecurrentOneSided {α β : ℝ}
    (hBad : IsSimultaneouslyBadlyApproximable α β) {q r s : ℕ → ℤ} (hq : ∀ n, 0 < q n)
    (herr : HasApproxErrorBound α β q r s) (hbr : HasBoundedRatio q)
    (hgg : HasGeometricGrowth q) (hdet : HasNonzeroTripleDet q r s) {a b c : ℕ → ℚ}
    (hrec : SatisfiesThreeTermRecurrence q r s a b c)
    (hword : InfiniteWord.IsRecurrentOneSided (fun n ↦ (a (n + 3), b (n + 3), c (n + 3)))) :
    SatisfiesLittlewoodDiv2 α β ∧
      ∃ C₂ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ D : ℕ, 0 < D →
        ∃ Q R S : ℤ, 0 < Q ∧ Int.gcd Q (Int.gcd R S) = 1 ∧
          |(Q : ℝ) * α - R| ≤ ε * (Q : ℝ) ^ (-1 / 2 : ℝ) ∧
          |(Q : ℝ) * β - S| ≤ C₂ * (Q : ℝ) ^ (-1 / 2 : ℝ) ∧ (D : ℤ) ∣ Q ∧ (D : ℤ) ∣ R :=
  theorem_1_3 hBad hq herr hbr hgg hdet hrec (isPrefixRecurrent_iff_isRecurrentOneSided.mpr hword)

/-! ### 6. Infinitely many divisible approximations and decay of the pair Lagrange constant -/

/-- Under the hypotheses of a prefix-recurrent three-term recurrence word for a simultaneously
badly approximable pair `(α, β)`, there exists `C₀ > 0` such that for every integer `D > 0`,
infinitely many positive integers `Q` divisible by `D` satisfy
`Q ^ (1 / 2) * max(‖Q α‖, ‖Q β‖) ≤ C₀`. -/
theorem frequently_mul_max_distInt_le_of_recurrent {α β : ℝ}
    (hBad : IsSimultaneouslyBadlyApproximable α β) {q r s : ℕ → ℤ} (hq : ∀ n, 0 < q n)
    (herr : HasApproxErrorBound α β q r s) (hbr : HasBoundedRatio q)
    (hgg : HasGeometricGrowth q) (hdet : HasNonzeroTripleDet q r s) {a b c : ℕ → ℚ}
    (hrec : SatisfiesThreeTermRecurrence q r s a b c)
    (hword : IsPrefixRecurrent (fun n ↦ (a (n + 3), b (n + 3), c (n + 3)))) :
    ∃ C₀ > (0 : ℝ), ∀ D : ℕ, 0 < D →
      ∃ᶠ Q : ℕ in Filter.atTop, D ∣ Q ∧
        (Q : ℝ) ^ (1 / 2 : ℝ) *
          max (Real.distInt ((Q : ℝ) * α)) (Real.distInt ((Q : ℝ) * β)) ≤ C₀ := by
  classical
  obtain ⟨-, C₂, hC₂, hmain⟩ := theorem_1_3 hBad hq herr hbr hgg hdet hrec hword
  set C₀ : ℝ := max 1 C₂; have hC₀ : 0 < C₀ := lt_max_of_lt_left zero_lt_one
  have hdist_pos (n : ℕ) (hn : 1 ≤ n) : 0 < Real.distInt ((n : ℝ) * α) :=
    (Real.distInt_nonneg _).lt_of_ne' fun h0 ↦ by
      obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((n : ℝ) * α)
      rw [h0, eq_comm, abs_eq_zero, sub_eq_zero] at hm
      exact hBad.irrational_fst ⟨(m : ℚ) / (n : ℚ), by
        push_cast; rw [div_eq_iff (Nat.cast_ne_zero.mpr (by omega))]; linarith⟩
  refine ⟨C₀, hC₀, fun D hD ↦ ?_⟩
  rw [Filter.frequently_atTop]; intro N
  let f : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) * Real.distInt ((n : ℝ) * α)
  let S_ε : Finset ℝ := insert 1 ((Finset.Icc 1 (max 1 N)).image f)
  have hε_pos : 0 < S_ε.min' (Finset.insert_nonempty _ _) :=
    (Finset.lt_min'_iff _ _).mpr fun x hx ↦ by
      simp only [S_ε, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hx
      rcases hx with rfl | ⟨n, ⟨hn1, -⟩, rfl⟩
      · exact zero_lt_one
      · exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos
          (Nat.cast_pos.mpr (by omega)) _)) (hdist_pos n hn1)
  set ε : ℝ := S_ε.min' (Finset.insert_nonempty _ _)
  have hε_le1 : ε ≤ 1 := Finset.min'_le S_ε 1 (Finset.mem_insert_self _ _)
  obtain ⟨Q, R, S, hQ, -, hα_bd, hβ_bd, hDQ, -⟩ := hmain ε hε_pos D hD
  have hQR : (0 : ℝ) < Q := Int.cast_pos.mpr hQ
  set Qn : ℕ := Q.toNat
  have hQn_cast : (Qn : ℝ) = (Q : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hQ.le
  have hQn_pos : 0 < Qn := Int.pos_iff_toNat_pos.mp hQ
  have hDQn : D ∣ Qn := by
    obtain ⟨k, hk⟩ := hDQ
    have hk_pos : 0 < k := Int.pos_of_mul_pos_right (hk ▸ hQ) (Int.natCast_pos.mpr hD)
    refine ⟨k.toNat, ?_⟩
    have h1 : (Qn : ℤ) = (D : ℤ) * (k.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hQ.le, Int.toNat_of_nonneg hk_pos.le, hk]
    exact_mod_cast h1
  have hQn_ge : N ≤ Qn := by
    by_contra! hlt
    have hε_le_f := Finset.min'_le S_ε _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem f (Finset.mem_Icc.mpr ⟨hQn_pos, hlt.le.trans (le_max_right 1 N)⟩)))
    have hprod_le : (Q : ℝ) ^ (1 / 2 : ℝ) * Real.distInt ((Q : ℝ) * α) ≤ ε :=
      (mul_le_mul_of_nonneg_left ((Real.distInt_le_abs_sub_int _ R).trans hα_bd)
        (Real.rpow_nonneg hQR.le _)).trans_eq
        (by rw [mul_left_comm, rpow_half_mul_neg_half hQR, mul_one])
    dsimp only [f] at hε_le_f; rw [hQn_cast] at hε_le_f; linarith
  refine ⟨Qn, hQn_ge, hDQn, ?_⟩
  rw [hQn_cast]
  have hd_bd (T : ℤ) (γ K : ℝ) (hK : K ≤ C₀)
      (hbd : |(Q : ℝ) * γ - T| ≤ K * (Q : ℝ) ^ (-1 / 2 : ℝ)) :
      Real.distInt ((Q : ℝ) * γ) ≤ C₀ * (Q : ℝ) ^ (-1 / 2 : ℝ) :=
    (Real.distInt_le_abs_sub_int _ T).trans (hbd.trans
      (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hQR.le _)))
  calc (Q : ℝ) ^ (1 / 2 : ℝ) * max (Real.distInt ((Q : ℝ) * α)) (Real.distInt ((Q : ℝ) * β))
      ≤ (Q : ℝ) ^ (1 / 2 : ℝ) * (C₀ * (Q : ℝ) ^ (-1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (max_le (hd_bd R α ε (hε_le1.trans (le_max_left 1 C₂)) hα_bd)
          (hd_bd S β C₂ (le_max_right 1 C₂) hβ_bd)) (Real.rpow_nonneg hQR.le _)
    _ = C₀ * ((Q : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ (-1 / 2 : ℝ)) := by ring
    _ = C₀ := by rw [rpow_half_mul_neg_half hQR, mul_one]

/-- Upper bound `c(D α, D β) ≤ C₀ * D ^ (-1 / 2)` for every `D > 0` and vanishing limit
`lim_{D → ∞} c(D α, D β) = 0` for the pair Lagrange constant under a prefix-recurrent
three-term recurrence word. -/
theorem corollary_1_4 {α β : ℝ} (hBad : IsSimultaneouslyBadlyApproximable α β)
    {q r s : ℕ → ℤ} (hq : ∀ n, 0 < q n) (herr : HasApproxErrorBound α β q r s)
    (hbr : HasBoundedRatio q) (hgg : HasGeometricGrowth q)
    (hdet : HasNonzeroTripleDet q r s) {a b c : ℕ → ℚ}
    (hrec : SatisfiesThreeTermRecurrence q r s a b c)
    (hword : IsPrefixRecurrent (fun n ↦ (a (n + 3), b (n + 3), c (n + 3)))) :
    ∃ C₀ > (0 : ℝ),
      (∀ D : ℕ, 0 < D →
        pairLagrangeConstant ((D : ℝ) * α) ((D : ℝ) * β) ≤ C₀ * (D : ℝ) ^ (-1 / 2 : ℝ)) ∧
      Filter.Tendsto (fun D : ℕ ↦ pairLagrangeConstant ((D : ℝ) * α) ((D : ℝ) * β))
        Filter.atTop (nhds 0) := by
  obtain ⟨C₀, hC₀, hfreq⟩ :=
    frequently_mul_max_distInt_le_of_recurrent hBad hq herr hbr hgg hdet hrec hword
  have hbound : ∀ D : ℕ, 0 < D →
      pairLagrangeConstant ((D : ℝ) * α) ((D : ℝ) * β) ≤ C₀ * (D : ℝ) ^ (-1 / 2 : ℝ) := by
    intro D hD; have hDR : (0 : ℝ) < D := Nat.cast_pos.mpr hD; rw [pairLagrangeConstant_def]
    refine Filter.liminf_le_of_frequently_le ?_
      (isBoundedUnder_ge_pairLagrangeSeq ((D : ℝ) * α) ((D : ℝ) * β))
    rw [Filter.frequently_atTop]; intro N
    obtain ⟨Q, hQ_ge, ⟨K, hQK⟩, hQ_bd⟩ := (Filter.frequently_atTop.mp (hfreq D hD)) ((N + 1) * D)
    have hK_ge : N + 1 ≤ K := by
      have : (N + 1) * D ≤ K * D := by simpa [hQK, mul_comm] using hQ_ge
      exact Nat.le_of_mul_le_mul_right this hD
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, K = m + 1 := ⟨K - 1, by omega⟩
    have hmR_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hQ_cast : (Q : ℝ) = ((m + 1 : ℕ) : ℝ) * (D : ℝ) := by
      rw [hQK, mul_comm]; push_cast; ring
    refine ⟨m, by omega, ?_⟩
    have hmul : ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) *
        max (Real.distInt (((m + 1 : ℕ) : ℝ) * ((D : ℝ) * α)))
          (Real.distInt (((m + 1 : ℕ) : ℝ) * ((D : ℝ) * β))) ≤ C₀ := by
      simpa only [hQ_cast, Real.mul_rpow hmR_pos.le hDR.le, mul_assoc] using hQ_bd
    calc ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
          max (Real.distInt (((m + 1 : ℕ) : ℝ) * ((D : ℝ) * α)))
            (Real.distInt (((m + 1 : ℕ) : ℝ) * ((D : ℝ) * β)))
        = (((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) *
            max (Real.distInt (((m + 1 : ℕ) : ℝ) * ((D : ℝ) * α)))
              (Real.distInt (((m + 1 : ℕ) : ℝ) * ((D : ℝ) * β)))) *
          (D : ℝ) ^ (-1 / 2 : ℝ) := by
          rw [show (((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) *
              max (Real.distInt (((m + 1 : ℕ) : ℝ) * ((D : ℝ) * α)))
                (Real.distInt (((m + 1 : ℕ) : ℝ) * ((D : ℝ) * β)))) *
              (D : ℝ) ^ (-1 / 2 : ℝ) =
            ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
              max (Real.distInt (((m + 1 : ℕ) : ℝ) * ((D : ℝ) * α)))
                (Real.distInt (((m + 1 : ℕ) : ℝ) * ((D : ℝ) * β))) *
              ((D : ℝ) ^ (1 / 2 : ℝ) * (D : ℝ) ^ (-1 / 2 : ℝ)) by ring,
            rpow_half_mul_neg_half hDR, mul_one]
      _ ≤ C₀ * (D : ℝ) ^ (-1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hDR.le _)
  refine ⟨C₀, hC₀, hbound, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun D ↦ pairLagrangeConstant_nonneg _ _)
    (eventually_atTop.mpr ⟨1, fun D hD ↦ hbound D hD⟩)⟩
  rw [show (fun D : ℕ ↦ C₀ * (D : ℝ) ^ (-1 / 2 : ℝ)) = fun D : ℕ ↦ C₀ * (D : ℝ) ^ (-(1 / 2 : ℝ)) by
    funext D; norm_num]
  simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    tendsto_natCast_atTop_atTop).const_mul C₀

end Papers.arxiv_2402_08850
