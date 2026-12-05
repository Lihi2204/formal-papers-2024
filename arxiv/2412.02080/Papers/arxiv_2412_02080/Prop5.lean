module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Gao, "Lower bounds for negative
   moments of Dirichlet $L$-functions to a fixed modulus", arXiv:2412.02080,
   https://arxiv.org/abs/2412.02080v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02080.Prop4

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proposition 5: Upper Bound for the Mixed Fourth/Weight Moment

Formalizes Proposition \ref{Prop5} of Peng Gao's preprint `arXiv:2412.02080v1`
(*Lower bounds for negative moments of Dirichlet $L$-functions to a fixed modulus*) under standard
Lean axioms:
$$\sum_{\chi \pmod q}^{\star}
  \left|\mathcal{N}(\chi, k)^2 \mathcal{M}(\chi, 1 - k)^{-k / (1 - k)}\right|^2
  \ll_k \phi^\star(q) (\log q)^{k^2}$$
for any real $k < 0$ and sufficiently large prime $q$.

Also establishes reusable pointwise splitting bounds comparing `curlyM_j` / `curlyN_j` with
`polyQ` for Section 2.3 and Section 2.4 of the paper.

## Main declarations

- `Papers.arxiv_2412_02080.norm_curlyN_sq_mul_curlyM_rpow_le`: pointwise blockwise bound
  $\|\mathcal{N}_j(\chi, k)^2\,\mathcal{M}_j(\chi, 1 - k)^{-k/(1-k)}\|^2
  \le (1 + 20\,e^{-\ell_j}) \|\mathcal{N}_j(\chi, k)\|^2 + \|\mathcal{Q}_j(\chi, k)\|^2$.
- `Papers.arxiv_2412_02080.norm_curlyM_sub_sq_le`: pointwise blockwise bound for `Prop6`,
  $\|\mathcal{M}_j(\chi, k - 1)\|^2
  \le (1 + 11\,e^{-\ell_j}) (\|\mathcal{N}_j(\chi, k - 1)\|^2 + \|\mathcal{Q}_j(\chi, k)\|^2)$.
- `Papers.arxiv_2412_02080.sum_dirichletCharacter_subset_curlyN_sq_mul_polyQ_sq_le`:
  orthogonality and Cauchy–Schwarz estimate for a single subset `S ⊆ Icc 1 R`.
- `Papers.arxiv_2412_02080.sum_primitive_curlyN_sq_add_polyQ_sq_le`: full sum bound
  $\sum_{\chi}^\star \prod_{j=1}^R (\|\mathcal{N}_j(\chi, \alpha)\|^2
  + \|\mathcal{Q}_j(\chi, k)\|^2) \ll_{k,\alpha} \phi^\star(q) (\log q)^{\alpha^2}$
  for $q$ sufficiently large.
- `Papers.arxiv_2412_02080.prop5_of_params` and `Papers.arxiv_2412_02080.prop5`:
  Proposition \ref{Prop5} of `arXiv:2412.02080v1`.

## Source correspondence

- `LowerBoundsNMDirichletLfcnsmodq_020.tex` (`arXiv:2412.02080v1`),
  Section 2.3 (`Proof of Proposition \ref{Prop5}`, `\eqref{Ebound}`–`\eqref{est2}`):
  `Papers.arxiv_2412_02080.prop5_of_params`, `Papers.arxiv_2412_02080.prop5`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_02080

/-! ### Small-Argument and Large-Argument Pointwise Comparisons -/

private lemma one_sub_inv_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ 1 + 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  rw [inv_le_iff_one_le_mul₀ hpos]
  nlinarith

private lemma exp_one_div_five_mul_le_exp_neg_one :
    Real.exp (1 / 5 : ℝ) * (Real.exp 1 / 10) ≤ Real.exp (-1) := by
  have h11 : Real.exp (11 / 5 : ℝ) ≤ 10 := by
    have hpow : Real.exp (11 / 5 : ℝ) ^ 5 = Real.exp 1 ^ 11 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    have he : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have hpow11 : Real.exp 1 ^ 11 < (272 / 100 : ℝ) ^ 11 :=
      pow_lt_pow_left₀ he (Real.exp_pos _).le (by norm_num)
    have hnum : (272 / 100 : ℝ) ^ 11 ≤ (10 : ℝ) ^ 5 := by norm_num
    exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : 5 ≠ 0)).mp
      (hpow ▸ hpow11.le.trans hnum)
  have hsplit : Real.exp (1 / 5 : ℝ) * Real.exp 1 * Real.exp 1 = Real.exp (11 / 5 : ℝ) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
  have h10 : Real.exp (1 / 5 : ℝ) * Real.exp 1 * Real.exp 1 ≤ 10 := hsplit ▸ h11
  rw [Real.exp_neg, mul_div_assoc', div_le_iff₀ (by norm_num : (0 : ℝ) < 10)]
  calc Real.exp (1 / 5 : ℝ) * Real.exp 1
      = (Real.exp (1 / 5 : ℝ) * Real.exp 1 * Real.exp 1) * (Real.exp 1)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos 1).ne', mul_one]
    _ ≤ 10 * (Real.exp 1)⁻¹ := mul_le_mul_of_nonneg_right h10 (by positivity)
    _ = (Real.exp 1)⁻¹ * 10 := by ring

/-- Small-argument comparison for `truncExp ℓ (α * P)`: if `‖z‖ ≤ ℓ / (10 * (1 + |k|))` and
`|α| ≤ 1 + |k|`, then `‖truncExp ℓ (α * z) - exp (α * z)‖ ≤ exp (-ℓ) * ‖exp (α * z)‖`. -/
private theorem norm_truncExp_sub_exp_small {ℓ : ℕ} {α k : ℝ} {z : ℂ}
    (hα : |α| ≤ 1 + |k|) (hz : ‖z‖ ≤ (ℓ : ℝ) / (10 * (1 + |k|))) :
    ‖AnalyticNumberTheory.truncExp ℓ ((α : ℂ) * z) - Complex.exp ((α : ℂ) * z)‖ ≤
      Real.exp (-(ℓ : ℝ)) * ‖Complex.exp ((α : ℂ) * z)‖ := by
  have hnorm_le : ‖(α : ℂ) * z‖ ≤ (ℓ : ℝ) / 10 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |α| * ‖z‖ ≤ (1 + |k|) * ((ℓ : ℝ) / (10 * (1 + |k|))) :=
          mul_le_mul hα hz (norm_nonneg z) (by positivity)
      _ = (ℓ : ℝ) / 10 := by
          have h1k : (1 + |k| : ℝ) ≠ 0 := by positivity
          field_simp [h1k]
  have htail := AnalyticNumberTheory.norm_truncExp_sub_exp_le_of_norm_le (K := ℓ) (a := 1)
    (z := (α : ℂ) * z) one_pos le_rfl (by simpa using hnorm_le)
  have htail1 : ‖AnalyticNumberTheory.truncExp ℓ ((α : ℂ) * z) -
        Complex.exp ((α : ℂ) * z)‖ ≤ (1 * Real.exp 1 / 10) ^ ℓ :=
    htail.1.trans htail.2
  have hexp_inv : ‖Complex.exp (-((α : ℂ) * z))‖ ≤ Real.exp ((ℓ : ℝ) / 10) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    calc (-((α : ℂ) * z)).re ≤ ‖-((α : ℂ) * z)‖ := Complex.re_le_norm _
      _ = ‖(α : ℂ) * z‖ := norm_neg _
      _ ≤ (ℓ : ℝ) / 10 := hnorm_le
  have hpow_le : Real.exp ((ℓ : ℝ) / 10) * (1 * Real.exp 1 / 10) ^ ℓ ≤ Real.exp (-(ℓ : ℝ)) := by
    rw [show ((ℓ : ℝ) / 10 : ℝ) = (ℓ : ℕ) * (1 / 10 : ℝ) by ring, Real.exp_nat_mul, ← mul_pow,
      show (-(ℓ : ℝ)) = (ℓ : ℕ) * (-1 : ℝ) by ring, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ ℓ
    have h110 : Real.exp (1 / 10 : ℝ) ≤ Real.exp (1 / 5 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
    calc Real.exp (1 / 10 : ℝ) * (1 * Real.exp 1 / 10)
        ≤ Real.exp (1 / 5 : ℝ) * (Real.exp 1 / 10) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right h110 (by positivity)
      _ ≤ Real.exp (-1) := exp_one_div_five_mul_le_exp_neg_one
  have hprod_eq : ‖Complex.exp (-((α : ℂ) * z))‖ * ‖Complex.exp ((α : ℂ) * z)‖ = 1 := by
    rw [← norm_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, norm_one]
  calc ‖AnalyticNumberTheory.truncExp ℓ ((α : ℂ) * z) - Complex.exp ((α : ℂ) * z)‖
      = ‖AnalyticNumberTheory.truncExp ℓ ((α : ℂ) * z) - Complex.exp ((α : ℂ) * z)‖ *
          (‖Complex.exp (-((α : ℂ) * z))‖ * ‖Complex.exp ((α : ℂ) * z)‖) := by
        rw [hprod_eq, mul_one]
    _ = (‖AnalyticNumberTheory.truncExp ℓ ((α : ℂ) * z) - Complex.exp ((α : ℂ) * z)‖ *
          ‖Complex.exp (-((α : ℂ) * z))‖) * ‖Complex.exp ((α : ℂ) * z)‖ := by ring
    _ ≤ ((1 * Real.exp 1 / 10) ^ ℓ * Real.exp ((ℓ : ℝ) / 10)) * ‖Complex.exp ((α : ℂ) * z)‖ := by
        gcongr
    _ = (Real.exp ((ℓ : ℝ) / 10) * (1 * Real.exp 1 / 10) ^ ℓ) * ‖Complex.exp ((α : ℂ) * z)‖ := by
        ring
    _ ≤ Real.exp (-(ℓ : ℝ)) * ‖Complex.exp ((α : ℂ) * z)‖ := by
        gcongr

/-- Two-sided ratio bound for small arguments:
`(1 - exp (-ℓ)) * ‖exp (α * z)‖ ≤ ‖truncExp ℓ (α * z)‖ ≤ (1 + exp (-ℓ)) * ‖exp (α * z)‖`. -/
private theorem norm_truncExp_ratio_small {ℓ : ℕ} {α k : ℝ} {z : ℂ}
    (hα : |α| ≤ 1 + |k|) (hz : ‖z‖ ≤ (ℓ : ℝ) / (10 * (1 + |k|))) :
    (1 - Real.exp (-(ℓ : ℝ))) * ‖Complex.exp ((α : ℂ) * z)‖ ≤
        ‖AnalyticNumberTheory.truncExp ℓ ((α : ℂ) * z)‖ ∧
      ‖AnalyticNumberTheory.truncExp ℓ ((α : ℂ) * z)‖ ≤
        (1 + Real.exp (-(ℓ : ℝ))) * ‖Complex.exp ((α : ℂ) * z)‖ := by
  have hdiff := norm_truncExp_sub_exp_small hα hz
  constructor
  · have htri : ‖Complex.exp ((α : ℂ) * z)‖ -
        ‖AnalyticNumberTheory.truncExp ℓ ((α : ℂ) * z) - Complex.exp ((α : ℂ) * z)‖ ≤
        ‖AnalyticNumberTheory.truncExp ℓ ((α : ℂ) * z)‖ := by
      have := norm_sub_norm_le (Complex.exp ((α : ℂ) * z))
        (AnalyticNumberTheory.truncExp ℓ ((α : ℂ) * z))
      rw [norm_sub_rev] at this
      linarith
    linarith
  · have htri : ‖AnalyticNumberTheory.truncExp ℓ ((α : ℂ) * z)‖ ≤
        ‖Complex.exp ((α : ℂ) * z)‖ +
          ‖AnalyticNumberTheory.truncExp ℓ ((α : ℂ) * z) - Complex.exp ((α : ℂ) * z)‖ := by
      have := norm_add_le (Complex.exp ((α : ℂ) * z))
        (AnalyticNumberTheory.truncExp ℓ ((α : ℂ) * z) - Complex.exp ((α : ℂ) * z))
      simpa using this
    linarith

private lemma exp_neg_two_le_quarter {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : Real.exp (-(ℓ : ℝ)) ≤ 1 / 4 := by
  have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  calc Real.exp (-(ℓ : ℝ)) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp 1 ^ 2)⁻¹ := by
        rw [Real.exp_neg, show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    _ ≤ 4⁻¹ := by
        have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h4 : (4 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
        exact inv_anti₀ (by norm_num) h4
    _ = 1 / 4 := by norm_num

private lemma one_add_rpow_sq_le {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (hc1 : c ≤ 1) : ((1 + δ) ^ (1 + c)) ^ 2 ≤ 1 + 20 * δ := by
  have hpow1 : (1 + δ) ^ (1 + c) ≤ (1 + δ) ^ 2 := by
    rw [← Real.rpow_natCast (1 + δ) 2]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have hsq : ((1 + δ) ^ (1 + c)) ^ 2 ≤ (1 + δ) ^ 4 := by
    have h1 := pow_le_pow_left₀ (by positivity) hpow1 2
    nlinarith
  have hbinom : (1 + δ) ^ 4 ≤ 1 + 20 * δ := by
    have h4 : (1 + δ) ^ 4 = 1 + δ * (4 + 6 * δ + 4 * δ ^ 2 + δ ^ 3) := by ring
    have hδ_le : 4 + 6 * δ + 4 * δ ^ 2 + δ ^ 3 ≤ 20 := by nlinarith [sq_nonneg δ]
    nlinarith
  exact hsq.trans hbinom

/-- Blockwise pointwise norm estimate on block `j ≤ R`: for `k < 0` and `2 ≤ ell q N j`,
`‖curlyN_j(χ, k)^2 * curlyM_j(χ, 1-k)^(-k/(1-k))‖^2` is bounded above by
`(1 + 20 * exp (-ℓ_j)) * ‖curlyN_j(χ, k)‖^2 + ‖polyQ_j(χ, k)‖^2`. -/
theorem norm_curlyN_sq_mul_curlyM_rpow_le {q N j R : ℕ} {k : ℝ} (hk : k < 0) (hj : j ≤ R)
    (hℓ2 : 2 ≤ ell q N j) (χ : DirichletCharacter ℂ q) :
    ‖curlyN_j q N j χ k ^ 2 *
        curlyM_j q N j χ (1 - k) ^ ((-k / (1 - k) : ℝ) : ℂ)‖ ^ 2 ≤
      (1 + 20 * Real.exp (-(ell q N j : ℝ))) * ‖curlyN_j q N j χ k‖ ^ 2 +
        ‖polyQ q N j R k χ‖ ^ 2 := by
  have h1k : 0 < 1 - k := by linarith
  have hk_neg_eq : |k| = -k := abs_of_neg hk
  have hα1 : |k| ≤ 1 + |k| := by linarith [abs_nonneg k]
  have hα2 : |1 - k| ≤ 1 + |k| := by
    rw [abs_of_pos h1k, hk_neg_eq]; ring_nf; linarith
  have hexp_M : ‖Complex.exp (((1 - k : ℝ) : ℂ) * ((polyP q N j χ).re : ℂ))‖ =
      Real.exp ((1 - k) * (polyP q N j χ).re) := by
    rw [← Complex.ofReal_mul, Complex.norm_exp]; simp
  have hexp_N : ‖Complex.exp ((k : ℂ) * polyP q N j χ)‖ =
      Real.exp (k * (polyP q N j χ).re) := by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hM_re : ‖curlyM_j q N j χ (1 - k)‖ = (curlyM_j q N j χ (1 - k)).re :=
    norm_curlyM_j_eq_re q N j χ (1 - k)
  have hM_pos : 0 < (curlyM_j q N j χ (1 - k)).re := re_curlyM_j_pos q N j χ (1 - k)
  have hnorm_lhs :
      ‖curlyN_j q N j χ k ^ 2 *
          curlyM_j q N j χ (1 - k) ^ ((-k / (1 - k) : ℝ) : ℂ)‖ ^ 2 =
        (‖curlyN_j q N j χ k‖ ^ 2 *
          ‖curlyM_j q N j χ (1 - k)‖ ^ (-k / (1 - k))) ^ 2 := by
    rw [norm_mul, norm_pow]
    congr 2
    rw [curlyM_j_eq_ofReal_re, ← Complex.ofReal_cpow hM_pos.le, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hM_pos _), Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hM_pos]
  rw [hnorm_lhs]
  have he2 : Real.exp (-(ell q N j : ℝ)) ≤ 1 / 4 := exp_neg_two_le_quarter hℓ2
  rcases le_or_gt ‖polyP q N j χ‖ ((ell q N j : ℝ) / (10 * (1 + |k|))) with hz_le | hz_gt
  · have hz_re_le : ‖((polyP q N j χ).re : ℂ)‖ ≤ (ell q N j : ℝ) / (10 * (1 + |k|)) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans hz_le
    have hN_rat := norm_truncExp_ratio_small hα1 hz_le
    have hM_rat := norm_truncExp_ratio_small hα2 hz_re_le
    change (1 - Real.exp (-(ell q N j : ℝ))) * ‖Complex.exp ((k : ℂ) * polyP q N j χ)‖ ≤
        ‖curlyN_j q N j χ k‖ ∧
      ‖curlyN_j q N j χ k‖ ≤
        (1 + Real.exp (-(ell q N j : ℝ))) * ‖Complex.exp ((k : ℂ) * polyP q N j χ)‖ at hN_rat
    change (1 - Real.exp (-(ell q N j : ℝ))) *
          ‖Complex.exp (((1 - k : ℝ) : ℂ) * ((polyP q N j χ).re : ℂ))‖ ≤
        ‖curlyM_j q N j χ (1 - k)‖ ∧
      ‖curlyM_j q N j χ (1 - k)‖ ≤
        (1 + Real.exp (-(ell q N j : ℝ))) *
          ‖Complex.exp (((1 - k : ℝ) : ℂ) * ((polyP q N j χ).re : ℂ))‖ at hM_rat
    rw [hexp_N] at hN_rat
    rw [hexp_M] at hM_rat
    set δ : ℝ := Real.exp (-(ell q N j : ℝ))
    have hδ0 : 0 ≤ δ := (Real.exp_pos _).le
    have hc_pos : 0 < -k / (1 - k) := div_pos (neg_pos.mpr hk) h1k
    have hc_le1 : -k / (1 - k) ≤ 1 := by rw [div_le_one h1k]; linarith
    have hM_pow : ‖curlyM_j q N j χ (1 - k)‖ ^ (-k / (1 - k)) ≤
        (1 + δ) ^ (-k / (1 - k)) * Real.exp (-k * (polyP q N j χ).re) := by
      have h1 : ‖curlyM_j q N j χ (1 - k)‖ ^ (-k / (1 - k)) ≤
          ((1 + δ) * Real.exp ((1 - k) * (polyP q N j χ).re)) ^ (-k / (1 - k)) :=
        Real.rpow_le_rpow (norm_nonneg _) hM_rat.2 hc_pos.le
      rw [Real.mul_rpow (by linarith) (Real.exp_pos _).le,
        ← Real.exp_mul ((1 - k) * (polyP q N j χ).re) (-k / (1 - k))] at h1
      simpa [show ((1 - k) * (polyP q N j χ).re) * (-k / (1 - k)) =
          -k * (polyP q N j χ).re by field_simp [h1k.ne']] using h1
    have hexp_cancel :
        Real.exp (k * (polyP q N j χ).re) * Real.exp (-k * (polyP q N j χ).re) = 1 := by
      rw [← Real.exp_add, show k * (polyP q N j χ).re + -k * (polyP q N j χ).re = 0 by ring,
        Real.exp_zero]
    have hprod_le : ‖curlyN_j q N j χ k‖ ^ 2 * ‖curlyM_j q N j χ (1 - k)‖ ^ (-k / (1 - k)) ≤
        (1 + δ) ^ (1 + (-k / (1 - k))) * ‖curlyN_j q N j χ k‖ := by
      have hn2 : ‖curlyN_j q N j χ k‖ ^ 2 ≤
          ‖curlyN_j q N j χ k‖ * ((1 + δ) * Real.exp (k * (polyP q N j χ).re)) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hN_rat.2 (norm_nonneg _)
      calc ‖curlyN_j q N j χ k‖ ^ 2 * ‖curlyM_j q N j χ (1 - k)‖ ^ (-k / (1 - k))
          ≤ (‖curlyN_j q N j χ k‖ * ((1 + δ) * Real.exp (k * (polyP q N j χ).re))) *
              ((1 + δ) ^ (-k / (1 - k)) * Real.exp (-k * (polyP q N j χ).re)) :=
            mul_le_mul hn2 hM_pow (by positivity) (by positivity)
        _ = ((1 + δ) * (1 + δ) ^ (-k / (1 - k))) *
              (Real.exp (k * (polyP q N j χ).re) * Real.exp (-k * (polyP q N j χ).re)) *
              ‖curlyN_j q N j χ k‖ := by ring
        _ = (1 + δ) ^ (1 + (-k / (1 - k))) * ‖curlyN_j q N j χ k‖ := by
            rw [hexp_cancel, mul_one, Real.rpow_add (by linarith), Real.rpow_one]
    have hsq_le : (‖curlyN_j q N j χ k‖ ^ 2 * ‖curlyM_j q N j χ (1 - k)‖ ^ (-k / (1 - k))) ^ 2 ≤
        (1 + 20 * δ) * ‖curlyN_j q N j χ k‖ ^ 2 := by
      calc (‖curlyN_j q N j χ k‖ ^ 2 * ‖curlyM_j q N j χ (1 - k)‖ ^ (-k / (1 - k))) ^ 2
          ≤ ((1 + δ) ^ (1 + (-k / (1 - k))) * ‖curlyN_j q N j χ k‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hprod_le 2
        _ = ((1 + δ) ^ (1 + (-k / (1 - k)))) ^ 2 * ‖curlyN_j q N j χ k‖ ^ 2 := by ring
        _ ≤ (1 + 20 * δ) * ‖curlyN_j q N j χ k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (one_add_rpow_sq_le hδ0 he2 hc_le1) (sq_nonneg _)
    linarith [sq_nonneg ‖polyQ q N j R k χ‖]
  · have hℓ1 : 1 ≤ ell q N j := by omega
    have hN_lg : ‖curlyN_j q N j χ k‖ ≤
        (12 * (1 + |k|) * ‖polyP q N j χ‖ / (ell q N j : ℝ)) ^ (ell q N j) := by
      rw [curlyN_j_def]
      exact norm_truncExp_mul_le_of_norm_le_of_le hℓ1 (by positivity) hα1 le_rfl hz_gt.le
    have hM_lg : ‖curlyM_j q N j χ (1 - k)‖ ≤
        (12 * (1 + |k|) * ‖polyP q N j χ‖ / (ell q N j : ℝ)) ^ (ell q N j) := by
      rw [curlyM_j_def]
      have hz_re : ‖((polyP q N j χ).re : ℂ)‖ ≤ ‖polyP q N j χ‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
      exact norm_truncExp_mul_le_of_norm_le_of_le hℓ1 (by positivity) hα2 hz_re hz_gt.le
    set B : ℝ := 12 * (1 + |k|) * ‖polyP q N j χ‖ / (ell q N j : ℝ)
    have hB_nn : 0 ≤ B := by positivity
    have hc_pos : 0 < -k / (1 - k) := div_pos (neg_pos.mpr hk) h1k
    have hM_pow : ‖curlyM_j q N j χ (1 - k)‖ ^ (-k / (1 - k)) ≤
        (B ^ (ell q N j)) ^ (-k / (1 - k)) :=
      Real.rpow_le_rpow (norm_nonneg _) hM_lg hc_pos.le
    have hN_sq : ‖curlyN_j q N j χ k‖ ^ 2 ≤ (B ^ (ell q N j)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hN_lg 2
    have hprod_le : (‖curlyN_j q N j χ k‖ ^ 2 * ‖curlyM_j q N j χ (1 - k)‖ ^ (-k / (1 - k))) ^ 2 ≤
        ‖polyQ q N j R k χ‖ ^ 2 := by
      rw [norm_polyQ_of_le hj]
      have hBr : (B ^ (ell q N j)) ^ 2 * (B ^ (ell q N j)) ^ (-k / (1 - k)) =
          B ^ ((2 - k / (1 - k)) * (ell q N j : ℝ)) := by
        rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
        · have hℓ_ne : (ell q N j : ℝ) ≠ 0 := by positivity
          have h2_pos : 0 < 2 - k / (1 - k) := by
            have : 2 - k / (1 - k) = 2 + (-k / (1 - k)) := by ring
            linarith
          have hexp_ne : (2 - k / (1 - k)) * (ell q N j : ℝ) ≠ 0 :=
            mul_ne_zero h2_pos.ne' hℓ_ne
          rw [← hB0, Real.zero_rpow hexp_ne, zero_pow (by omega), zero_pow (by norm_num),
            Real.zero_rpow hc_pos.ne', mul_zero]
        · rw [← Real.rpow_natCast B (ell q N j), ← Real.rpow_natCast (B ^ (ell q N j : ℝ)) 2,
            ← Real.rpow_mul hB_pos.le, ← Real.rpow_mul hB_pos.le, ← Real.rpow_add hB_pos]
          congr 1; ring
      exact pow_le_pow_left₀ (by positivity)
        ((mul_le_mul hN_sq hM_pow (by positivity) (by positivity)).trans_eq hBr) 2
    have hnn : 0 ≤ (1 + 20 * Real.exp (-(ell q N j : ℝ))) * ‖curlyN_j q N j χ k‖ ^ 2 := by
      positivity
    linarith

/-- Blockwise pointwise norm estimate bounding `‖curlyM_j(χ, k - 1)‖^2` by
`(1 + 11 * exp (-ℓ_j)) * (‖curlyN_j(χ, k - 1)‖^2 + ‖polyQ_j(χ, k)‖^2)` for `k < 0`, `j ≤ R`,
and `2 ≤ ell q N j`. -/
theorem norm_curlyM_sub_sq_le {q N j R : ℕ} {k : ℝ} (hk : k < 0) (hj : j ≤ R)
    (hℓ2 : 2 ≤ ell q N j) (χ : DirichletCharacter ℂ q) :
    ‖curlyM_j q N j χ (k - 1)‖ ^ 2 ≤
      (1 + 11 * Real.exp (-(ell q N j : ℝ))) *
        (‖curlyN_j q N j χ (k - 1)‖ ^ 2 + ‖polyQ q N j R k χ‖ ^ 2) := by
  have hk_neg_eq : |k| = -k := abs_of_neg hk
  have hα : |k - 1| ≤ 1 + |k| := by
    rw [abs_of_neg (by linarith : k - 1 < 0), hk_neg_eq]; linarith
  have he2 : Real.exp (-(ell q N j : ℝ)) ≤ 1 / 4 := exp_neg_two_le_quarter hℓ2
  rcases le_or_gt ‖polyP q N j χ‖ ((ell q N j : ℝ) / (10 * (1 + |k|))) with hz_le | hz_gt
  · have hz_re_le : ‖((polyP q N j χ).re : ℂ)‖ ≤ (ell q N j : ℝ) / (10 * (1 + |k|)) := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans hz_le
    have hN_rat := norm_truncExp_ratio_small hα hz_le
    have hM_rat := norm_truncExp_ratio_small hα hz_re_le
    change (1 - Real.exp (-(ell q N j : ℝ))) *
          ‖Complex.exp (((k - 1 : ℝ) : ℂ) * polyP q N j χ)‖ ≤
        ‖curlyN_j q N j χ (k - 1)‖ ∧
      ‖curlyN_j q N j χ (k - 1)‖ ≤
        (1 + Real.exp (-(ell q N j : ℝ))) *
          ‖Complex.exp (((k - 1 : ℝ) : ℂ) * polyP q N j χ)‖ at hN_rat
    change (1 - Real.exp (-(ell q N j : ℝ))) *
          ‖Complex.exp (((k - 1 : ℝ) : ℂ) * ((polyP q N j χ).re : ℂ))‖ ≤
        ‖curlyM_j q N j χ (k - 1)‖ ∧
      ‖curlyM_j q N j χ (k - 1)‖ ≤
        (1 + Real.exp (-(ell q N j : ℝ))) *
          ‖Complex.exp (((k - 1 : ℝ) : ℂ) * ((polyP q N j χ).re : ℂ))‖ at hM_rat
    have hexp_eq : ‖Complex.exp (((k - 1 : ℝ) : ℂ) * polyP q N j χ)‖ =
        ‖Complex.exp (((k - 1 : ℝ) : ℂ) * ((polyP q N j χ).re : ℂ))‖ := by
      rw [Complex.norm_exp, ← Complex.ofReal_mul, Complex.norm_exp]
      simp [Complex.mul_re]
    rw [hexp_eq] at hN_rat
    set δ : ℝ := Real.exp (-(ell q N j : ℝ))
    have hδ0 : 0 ≤ δ := (Real.exp_pos _).le
    have hinv : (1 - δ)⁻¹ ≤ 1 + 2 * δ := one_sub_inv_le_one_add_two_mul hδ0 (by linarith)
    have hexp_le : ‖Complex.exp (((k - 1 : ℝ) : ℂ) * ((polyP q N j χ).re : ℂ))‖ ≤
        (1 - δ)⁻¹ * ‖curlyN_j q N j χ (k - 1)‖ := by
      rw [← div_eq_inv_mul, le_div_iff₀' (by linarith)]
      exact hN_rat.1
    have hM_le_N : ‖curlyM_j q N j χ (k - 1)‖ ≤
        ((1 + δ) * (1 + 2 * δ)) * ‖curlyN_j q N j χ (k - 1)‖ := by
      calc ‖curlyM_j q N j χ (k - 1)‖
          ≤ (1 + δ) * ‖Complex.exp (((k - 1 : ℝ) : ℂ) * ((polyP q N j χ).re : ℂ))‖ := hM_rat.2
        _ ≤ (1 + δ) * ((1 - δ)⁻¹ * ‖curlyN_j q N j χ (k - 1)‖) :=
            mul_le_mul_of_nonneg_left hexp_le (by linarith)
        _ ≤ (1 + δ) * ((1 + 2 * δ) * ‖curlyN_j q N j χ (k - 1)‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)) (by linarith)
        _ = ((1 + δ) * (1 + 2 * δ)) * ‖curlyN_j q N j χ (k - 1)‖ := by ring
    have hsq_const : ((1 + δ) * (1 + 2 * δ)) ^ 2 ≤ 1 + 11 * δ := by
      have hexp : ((1 + δ) * (1 + 2 * δ)) ^ 2 =
          1 + δ * (6 + 13 * δ + 12 * δ ^ 2 + 4 * δ ^ 3) := by ring
      have h1 : 13 * δ ≤ 13 / 4 := by linarith
      have h2 : δ ^ 2 ≤ 1 / 16 := by nlinarith
      have h3 : δ ^ 3 ≤ 1 / 64 := by nlinarith [sq_nonneg δ]
      have hbd : 6 + 13 * δ + 12 * δ ^ 2 + 4 * δ ^ 3 ≤ 11 := by linarith
      nlinarith
    calc ‖curlyM_j q N j χ (k - 1)‖ ^ 2
        ≤ (((1 + δ) * (1 + 2 * δ)) * ‖curlyN_j q N j χ (k - 1)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hM_le_N 2
      _ = ((1 + δ) * (1 + 2 * δ)) ^ 2 * ‖curlyN_j q N j χ (k - 1)‖ ^ 2 := by ring
      _ ≤ (1 + 11 * δ) * ‖curlyN_j q N j χ (k - 1)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsq_const (sq_nonneg _)
      _ ≤ (1 + 11 * δ) * (‖curlyN_j q N j χ (k - 1)‖ ^ 2 + ‖polyQ q N j R k χ‖ ^ 2) := by
          gcongr; exact le_add_of_nonneg_right (sq_nonneg _)
  · have hℓ1 : 1 ≤ ell q N j := by omega
    have hM_lg : ‖curlyM_j q N j χ (k - 1)‖ ≤
        (12 * (1 + |k|) * ‖polyP q N j χ‖ / (ell q N j : ℝ)) ^ (ell q N j) := by
      rw [curlyM_j_def]
      have hz_re : ‖((polyP q N j χ).re : ℂ)‖ ≤ ‖polyP q N j χ‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
      exact norm_truncExp_mul_le_of_norm_le_of_le hℓ1 (by positivity) hα hz_re hz_gt.le
    set B : ℝ := 12 * (1 + |k|) * ‖polyP q N j χ‖ / (ell q N j : ℝ)
    have hB1 : 1 ≤ B := by
      have hell_pos : (0 : ℝ) < (ell q N j : ℝ) := by positivity
      have h10_le : (ell q N j : ℝ) / (10 * (1 + |k|)) < ‖polyP q N j χ‖ := hz_gt
      rw [le_div_iff₀ hell_pos, one_mul]
      have hlt := (div_lt_iff₀' (by positivity : 0 < 10 * (1 + |k|))).mp h10_le
      linarith
    have hpow_le : (B ^ (ell q N j)) ^ 2 ≤ ‖polyQ q N j R k χ‖ ^ 2 := by
      rw [norm_polyQ_of_le hj]
      have hexp_le : (ell q N j : ℝ) * 2 ≤ (2 - k / (1 - k)) * (ell q N j : ℝ) * 2 := by
        have hk_pos : 0 < -k / (1 - k) := div_pos (neg_pos.mpr hk) (by linarith)
        have h2le : (2 : ℝ) ≤ (2 - k / (1 - k)) * 2 := by
          have : 2 - k / (1 - k) = 2 + (-k / (1 - k)) := by ring
          linarith
        nlinarith [show (0 : ℝ) ≤ (ell q N j : ℝ) by positivity]
      have hBr : (B ^ (ell q N j)) ^ 2 = B ^ ((ell q N j : ℝ) * 2) := by
        rw [← Real.rpow_natCast B (ell q N j), ← Real.rpow_natCast (B ^ (ell q N j : ℝ)) 2,
          ← Real.rpow_mul (by positivity)]; push_cast; rfl
      have hQr : (B ^ ((2 - k / (1 - k)) * (ell q N j : ℝ))) ^ 2 =
          B ^ ((2 - k / (1 - k)) * (ell q N j : ℝ) * 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; push_cast; rfl
      rw [hBr, hQr]
      exact Real.rpow_le_rpow_of_exponent_le hB1 hexp_le
    have hM_sq : ‖curlyM_j q N j χ (k - 1)‖ ^ 2 ≤ ‖polyQ q N j R k χ‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hM_lg 2).trans hpow_le
    calc ‖curlyM_j q N j χ (k - 1)‖ ^ 2
        ≤ 1 * (‖curlyN_j q N j χ (k - 1)‖ ^ 2 + ‖polyQ q N j R k χ‖ ^ 2) := by
          linarith [sq_nonneg ‖curlyN_j q N j χ (k - 1)‖]
      _ ≤ (1 + 11 * Real.exp (-(ell q N j : ℝ))) *
            (‖curlyN_j q N j χ (k - 1)‖ ^ 2 + ‖polyQ q N j R k χ‖ ^ 2) := by
          gcongr; linarith [(Real.exp_pos (-(ell q N j : ℝ))).le]

/-! ### Sum of Products over Subsets `(S, S^c)` and Full Proposition 5 Bound -/

private lemma rpow_barrier_le_one_add_six_mul {k : ℝ} (hk : k < 0) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (u : ℝ) (hu : 0 ≤ u) :
    ((12 * (1 + |k|) * u / (ℓ : ℝ)) ^ ((2 - k / (1 - k)) * (ℓ : ℝ))) ^ 2 ≤
      Real.exp (-2 * (ℓ : ℝ)) +
        Real.exp (2 * (ℓ : ℝ)) * ((12 * (1 + |k|) * u / (ℓ : ℝ)) ^ (6 * ℓ)) := by
  set x : ℝ := 12 * (1 + |k|) * u / (ℓ : ℝ)
  have hx_nn : 0 ≤ x := by positivity
  have h1k : 0 < 1 - k := by linarith
  have hk_ratio_pos : 0 < -k / (1 - k) := div_pos (neg_pos.mpr hk) h1k
  have hk_ratio_lt1 : -k / (1 - k) < 1 := by rw [div_lt_one h1k]; linarith
  have hc_lt6 : 2 * (2 - k / (1 - k)) < 6 := by
    have : 2 - k / (1 - k) = 2 + (-k / (1 - k)) := by ring
    linarith
  have hc_gt4 : 4 < 2 * (2 - k / (1 - k)) := by
    have : 2 - k / (1 - k) = 2 + (-k / (1 - k)) := by ring
    linarith
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hsq_eq : (x ^ ((2 - k / (1 - k)) * (ℓ : ℝ))) ^ 2 =
      x ^ (2 * (2 - k / (1 - k)) * (ℓ : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx_nn]
    congr 1; push_cast; ring
  rw [hsq_eq]
  rcases le_or_gt x (Real.exp (-1)) with hx_le | hx_gt
  · have hx_le1 : x ≤ 1 := hx_le.trans (Real.exp_le_one_iff.mpr (by norm_num))
    rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
    · rw [← hx0, Real.zero_rpow (by positivity)]
      positivity
    · have hexp_ge : (4 : ℝ) * (ℓ : ℝ) ≤ 2 * (2 - k / (1 - k)) * (ℓ : ℝ) := by
        nlinarith
      have h1 : x ^ (2 * (2 - k / (1 - k)) * (ℓ : ℝ)) ≤ x ^ ((4 : ℝ) * (ℓ : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le1 hexp_ge
      have h2 : x ^ ((4 : ℝ) * (ℓ : ℝ)) ≤ Real.exp (-1) ^ ((4 : ℝ) * (ℓ : ℝ)) :=
        Real.rpow_le_rpow hx_nn hx_le (by positivity)
      have h3 : Real.exp (-1) ^ ((4 : ℝ) * (ℓ : ℝ)) = Real.exp (-4 * (ℓ : ℝ)) := by
        rw [← Real.exp_mul]; congr 1; ring
      have h4 : Real.exp (-4 * (ℓ : ℝ)) ≤ Real.exp (-2 * (ℓ : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hnn : 0 ≤ Real.exp (2 * (ℓ : ℝ)) * x ^ (6 * ℓ) := by positivity
      linarith
  · have hex_gt1 : 1 < Real.exp 1 * x := by
      have := mul_lt_mul_of_pos_left hx_gt (Real.exp_pos 1)
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      exact this
    have hex_pos : 0 < Real.exp 1 * x := zero_lt_one.trans hex_gt1
    have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx_gt
    set A : ℝ := 2 * (2 - k / (1 - k)) * (ℓ : ℝ)
    have hA_ge : 4 * (ℓ : ℝ) ≤ A := by dsimp [A]; nlinarith
    have hA_le : A ≤ (6 * ℓ : ℕ) := by
      dsimp [A]; push_cast; nlinarith
    have hpow_ex : (Real.exp 1 * x) ^ A ≤ (Real.exp 1 * x) ^ (6 * ℓ : ℕ) := by
      rw [← Real.rpow_natCast (Real.exp 1 * x) (6 * ℓ)]
      exact Real.rpow_le_rpow_of_exponent_le hex_gt1.le hA_le
    have hsplit_lhs : x ^ A = Real.exp (-A) * (Real.exp 1 * x) ^ A := by
      rw [Real.mul_rpow (Real.exp_pos 1).le hx_nn, ← Real.exp_mul, one_mul, ← mul_assoc,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hsplit_rhs : Real.exp (-A) * (Real.exp 1 * x) ^ (6 * ℓ : ℕ) =
        Real.exp ((6 * (ℓ : ℝ) - A)) * x ^ (6 * ℓ) := by
      rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
      congr 2; push_cast; ring
    have hexp_diff : Real.exp (6 * (ℓ : ℝ) - A) ≤ Real.exp (2 * (ℓ : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    calc x ^ A = Real.exp (-A) * (Real.exp 1 * x) ^ A := hsplit_lhs
      _ ≤ Real.exp (-A) * (Real.exp 1 * x) ^ (6 * ℓ : ℕ) :=
          mul_le_mul_of_nonneg_left hpow_ex (Real.exp_pos _).le
      _ = Real.exp (6 * (ℓ : ℝ) - A) * x ^ (6 * ℓ) := hsplit_rhs
      _ ≤ Real.exp (2 * (ℓ : ℝ)) * x ^ (6 * ℓ) :=
          mul_le_mul_of_nonneg_right hexp_diff (by positivity)
      _ ≤ Real.exp (-2 * (ℓ : ℝ)) + Real.exp (2 * (ℓ : ℝ)) * x ^ (6 * ℓ) :=
          le_add_of_nonneg_left (Real.exp_pos _).le

private lemma prod_add_eq_sum_powerset {ι : Type*} [DecidableEq ι] (J : Finset ι) (f g : ι → ℝ) :
    ∏ j ∈ J, (f j + g j) = ∑ S ∈ J.powerset, (∏ j ∈ S, f j) * ∏ i ∈ J \ S, g i := by
  have h := Finset.prod_add (s := J) (f := f) (g := g)
  rw [h]

private lemma sum_powerset_exp_neg_eq_prod {ι : Type*} [DecidableEq ι] (J : Finset ι)
    (f : ι → ℝ) :
    ∑ S ∈ J.powerset, ∏ i ∈ J \ S, f i = ∏ j ∈ J, (1 + f j) := by
  simpa using (prod_add_eq_sum_powerset J (fun _ ↦ (1 : ℝ)) f).symm

/-- Splitting a single `(S, J \ S)` product into `2^R` subset terms replacing each `‖polyQ_i‖^2`
by `exp (-2 ℓ_i) + exp (2 ℓ_i) * (12(1+|k|)/ℓ_i)^{6 ℓ_i} * ‖(polyP_i)^{3 ℓ_i}‖^2`.
More generally, splitting `i ∈ T := J \ S` across `U ⊆ T`, every subset `U` gives a pure
Dirichlet polynomial of block degrees `ℓ_j` on `j ∈ S` and `3 ℓ_i` on `i ∈ U`. -/
private lemma prod_subset_polyQ_sq_le_sum_powerset {q N R : ℕ} {k α : ℝ} (hk : k < 0)
    (S : Finset ℕ) (hge2 : ∀ j ∈ Finset.Icc 1 R, 2 ≤ ell q N j) (χ : DirichletCharacter ℂ q) :
    (∏ j ∈ S, ‖curlyN_j q N j χ α‖ ^ 2) * (∏ i ∈ Finset.Icc 1 R \ S, ‖polyQ q N i R k χ‖ ^ 2) ≤
      ∑ U ∈ (Finset.Icc 1 R \ S).powerset,
        (∏ j ∈ (Finset.Icc 1 R \ S) \ U, Real.exp (-2 * (ell q N j : ℝ))) *
          (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
            (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i)) *
          ‖(∏ j ∈ S, curlyN_j q N j χ α) *
            ∏ i ∈ U, polyP q N i χ ^ (3 * ell q N i)‖ ^ 2 := by
  classical
  set T : Finset ℕ := Finset.Icc 1 R \ S
  have hQ_bound : ∀ i ∈ T, ‖polyQ q N i R k χ‖ ^ 2 ≤
      Real.exp (-2 * (ell q N i : ℝ)) +
        Real.exp (2 * (ell q N i : ℝ)) *
          (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
          ‖polyP q N i χ ^ (3 * ell q N i)‖ ^ 2 := fun i hi ↦ by
    have hiR : i ≤ R := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hi).1).2
    have hi_ge1 : 1 ≤ ell q N i := by
      have := hge2 i (Finset.mem_sdiff.mp hi).1; omega
    rw [norm_polyQ_of_le hiR]
    have hr := rpow_barrier_le_one_add_six_mul hk hi_ge1 ‖polyP q N i χ‖ (norm_nonneg _)
    have hpow6 : (12 * (1 + |k|) * ‖polyP q N i χ‖ / (ell q N i : ℝ)) ^ (6 * ell q N i) =
        (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
          ‖polyP q N i χ ^ (3 * ell q N i)‖ ^ 2 := by
      rw [mul_div_right_comm, mul_pow, norm_pow, ← pow_mul, mul_comm (3 * ell q N i) 2,
        show 2 * (3 * ell q N i) = 6 * ell q N i by ring]
    rw [hpow6] at hr
    linarith
  have hprod_Q : ∏ i ∈ T, ‖polyQ q N i R k χ‖ ^ 2 ≤
      ∑ U ∈ T.powerset,
        (∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
          (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
            (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i)) *
          (∏ i ∈ U, ‖polyP q N i χ ^ (3 * ell q N i)‖ ^ 2) := by
    calc ∏ i ∈ T, ‖polyQ q N i R k χ‖ ^ 2
        ≤ ∏ i ∈ T, (Real.exp (2 * (ell q N i : ℝ)) *
              (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
              ‖polyP q N i χ ^ (3 * ell q N i)‖ ^ 2 +
            Real.exp (-2 * (ell q N i : ℝ))) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun i hi ↦ ?_
          linarith [hQ_bound i hi]
      _ = ∑ U ∈ T.powerset,
            (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
              (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
              ‖polyP q N i χ ^ (3 * ell q N i)‖ ^ 2) *
              (∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) :=
          prod_add_eq_sum_powerset T _ _
      _ = ∑ U ∈ T.powerset,
            (∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
              (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i)) *
              (∏ i ∈ U, ‖polyP q N i χ ^ (3 * ell q N i)‖ ^ 2) := by
          refine Finset.sum_congr rfl fun U _ ↦ ?_
          rw [Finset.prod_mul_distrib]; ring
  have hN_nn : 0 ≤ ∏ j ∈ S, ‖curlyN_j q N j χ α‖ ^ 2 := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  calc (∏ j ∈ S, ‖curlyN_j q N j χ α‖ ^ 2) * (∏ i ∈ T, ‖polyQ q N i R k χ‖ ^ 2)
      ≤ (∏ j ∈ S, ‖curlyN_j q N j χ α‖ ^ 2) *
          ∑ U ∈ T.powerset,
            (∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
              (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i)) *
              (∏ i ∈ U, ‖polyP q N i χ ^ (3 * ell q N i)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hprod_Q hN_nn
    _ = ∑ U ∈ T.powerset,
          (∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
            (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
              (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i)) *
            ‖(∏ j ∈ S, curlyN_j q N j χ α) *
              ∏ i ∈ U, polyP q N i χ ^ (3 * ell q N i)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [norm_mul, mul_pow, norm_prod, norm_prod, Finset.prod_pow, Finset.prod_pow]
        ring

private lemma prod_subset_dirichlet_sum_eq {q N R : ℕ} {α : ℝ}
    {S U : Finset ℕ} (hS : S ⊆ Finset.Icc 1 R) (hU : U ⊆ Finset.Icc 1 R) (hdisj_SU : Disjoint S U)
    (hdisj_P : ∀ i ∈ Finset.Icc 1 R, ∀ j ∈ Finset.Icc 1 R, i ≠ j →
      Disjoint (primeSet q N i) (primeSet q N j))
    (χ : DirichletCharacter ℂ q) :
    (∏ j ∈ S, curlyN_j q N j χ α) * (∏ i ∈ U, polyP q N i χ ^ (3 * ell q N i)) =
      ∑ n ∈ factoredProdFinset (S ∪ U) (primeSet q N)
          (fun j ↦ if j ∈ S then blockSupport (primeSet q N j) (ell q N j)
            else powerSupport (primeSet q N j) (3 * ell q N j)),
        (∏ j ∈ S ∪ U,
          (fun j n : ℕ ↦
            if j ∈ S then
              (((α ^ ArithmeticFunction.cardFactors n / (wWeight n : ℝ)) *
                (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
            else
              ((((3 * ell q N j).factorial : ℝ) / (wWeight n : ℝ) *
                (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
            j (blockPart (primeSet q N j) n)) * χ n := by
  classical
  let J : Finset ℕ := S ∪ U
  have hJ : J ⊆ Finset.Icc 1 R := Finset.union_subset hS hU
  have hdisj_J : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (primeSet q N i) (primeSet q N j) :=
    fun i hi j hj hij ↦ hdisj_P i (hJ hi) j (hJ hj) hij
  let supp : ℕ → Finset ℕ := fun j ↦
    if j ∈ S then blockSupport (primeSet q N j) (ell q N j)
    else powerSupport (primeSet q N j) (3 * ell q N j)
  let c : ℕ → ℕ → ℂ := fun j n ↦
    if j ∈ S then
      (((α ^ ArithmeticFunction.cardFactors n / (wWeight n : ℝ)) *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    else
      ((((3 * ell q N j).factorial : ℝ) / (wWeight n : ℝ) *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  have hsupp_fact : ∀ j ∈ J, ∀ n ∈ supp j, n ∈ Nat.factoredNumbers (primeSet q N j) := by
    intro j _ n hn
    dsimp [supp] at hn
    split_ifs at hn
    · exact (mem_blockSupport.mp hn).1
    · exact (mem_powerSupport.mp hn).1
  have hS_term : ∀ j ∈ S, curlyN_j q N j χ α = ∑ n ∈ supp j, c j n * χ n := fun j hj ↦ by
    have hsupp_j : supp j = blockSupport (primeSet q N j) (ell q N j) := by
      dsimp [supp]; exact ite_eq_left hj
    rw [hsupp_j, curlyN_j_def, polyP_def]
    rw [truncExp_primeSum_dirichletCharacter_eq_sum_blockSupport χ
      (fun _ hp ↦ prime_of_mem_primeSet hp) α (ell q N j)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp [c]; rw [ite_eq_left hj]
  have hU_term : ∀ i ∈ U, polyP q N i χ ^ (3 * ell q N i) = ∑ n ∈ supp i, c i n * χ n := by
    intro i hi
    have hiS : i ∉ S := Finset.disjoint_right.mp hdisj_SU hi
    have hsupp_i : supp i = powerSupport (primeSet q N i) (3 * ell q N i) := by
      dsimp [supp]; exact ite_eq_right hiS
    rw [hsupp_i, polyP_def]
    rw [primeSum_pow_eq_sum_powerSupport (f := fun n : ℕ ↦ χ n)
      (fun _ hp ↦ prime_of_mem_primeSet hp) (3 * ell q N i)
      (by simp) (fun {a b} _ _ ↦ by rw [Nat.cast_mul, map_mul])]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp [c]; rw [ite_eq_right hiS]
  calc (∏ j ∈ S, curlyN_j q N j χ α) * (∏ i ∈ U, polyP q N i χ ^ (3 * ell q N i))
      = (∏ j ∈ S, ∑ n ∈ supp j, c j n * χ n) * (∏ i ∈ U, ∑ n ∈ supp i, c i n * χ n) := by
        rw [Finset.prod_congr rfl hS_term, Finset.prod_congr rfl hU_term]
    _ = ∏ j ∈ J, ∑ n ∈ supp j, c j n * χ n := (Finset.prod_union hdisj_SU).symm
    _ = ∑ n ∈ factoredProdFinset J (primeSet q N) supp,
          (∏ j ∈ J, c j (blockPart (primeSet q N j) n)) * χ n :=
        prod_sum_factoredNumbers_eq_sum hdisj_J hsupp_fact c (by simp)
          (fun _ _ _ ↦ by rw [Nat.cast_mul, map_mul])

private lemma sum_sq_polyQ_tail_factor_le {q N M R i : ℕ} {k : ℝ} (hq : 3 ≤ q)
    (hN : Nat.ceil (100 * (12 * (1 + |k|)) ^ 2) + 1 ≤ N)
    (hM_k : 100 * (12 * (1 + |k|)) ^ 2 * mertensBlockErr ≤ (10 ^ M : ℝ))
    (hM_bound : ∀ x : ℝ, (10 ^ M : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x)
    (h1 : 10 ^ M < ell q N 1) (hcut : 2 ≤ primeCutoff q N 1)
    (hR : R = Rparam q N M)
    (hanti : ∀ j ∈ Finset.Ico 1 R, ell q N (j + 1) ≤ ell q N j) (hR1 : 1 ≤ R)
    (hR_pos : 0 < ell q N R) (hi : i ∈ Finset.Icc 1 R) :
    Real.exp (2 * (ell q N i : ℝ)) *
        (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
        ∑ n ∈ powerSupport (primeSet q N i) (3 * ell q N i),
          ‖((((3 * ell q N i).factorial : ℝ) / (wWeight n : ℝ) *
            (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ^ 2 ≤
      Real.exp (-2 * (ell q N i : ℝ)) := by
  subst hR
  have hN1 : 1 ≤ N := by omega
  have hi_gt : 10 ^ M < ell q N i := pow_ten_lt_ell_of_mem_Icc hN1 hq hM_bound h1 hi
  have hi_pos : (0 : ℝ) < (ell q N i : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hi_gt
  have hP_i : ∀ p ∈ primeSet q N i, p.Prime := fun _ hp ↦ prime_of_mem_primeSet hp
  have hcoeff := sum_powerSupport_sq_coeff_le hP_i (3 * ell q N i)
  have hcoeff_c :
      ∑ n ∈ powerSupport (primeSet q N i) (3 * ell q N i),
        ‖((((3 * ell q N i).factorial : ℝ) / (wWeight n : ℝ) *
          (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ^ 2 ≤
      ((3 * ell q N i).factorial : ℝ) *
        (∑ p ∈ primeSet q N i, (1 / (p : ℝ))) ^ (3 * ell q N i) := by
    refine le_trans (le_of_eq ?_) hcoeff
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsum_P := sum_primeSet_one_div_le hN1 hq hR1 hanti hR_pos hcut hi
  have hsum_nn : 0 ≤ ∑ p ∈ primeSet q N i, (1 / (p : ℝ)) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hell_real : (10 ^ M : ℝ) < (ell q N i : ℝ) := by exact_mod_cast hi_gt
  have hN_ge : 100 * (12 * (1 + |k|)) ^ 2 ≤ (N : ℝ) := by
    have h1' : 100 * (12 * (1 + |k|)) ^ 2 ≤ (Nat.ceil (100 * (12 * (1 + |k|)) ^ 2) : ℝ) :=
      Nat.le_ceil _
    have h2' : (Nat.ceil (100 * (12 * (1 + |k|)) ^ 2) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (100 * (12 * (1 + |k|)) ^ 2) ≤ N)
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hC2_pos : 0 < (12 * (1 + |k|)) ^ 2 := by positivity
  have hsum_le : ∑ p ∈ primeSet q N i, (1 / (p : ℝ)) ≤
      (ell q N i : ℝ) / (50 * (12 * (1 + |k|)) ^ 2) := by
    have ht1 : (ell q N i : ℝ) / (N : ℝ) ≤
        (ell q N i : ℝ) / (100 * (12 * (1 + |k|)) ^ 2) :=
      div_le_div_of_nonneg_left hi_pos.le (by positivity) hN_ge
    have ht2 : mertensBlockErr ≤ (ell q N i : ℝ) / (100 * (12 * (1 + |k|)) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hhalf : (ell q N i : ℝ) / (100 * (12 * (1 + |k|)) ^ 2) +
        (ell q N i : ℝ) / (100 * (12 * (1 + |k|)) ^ 2) =
        (ell q N i : ℝ) / (50 * (12 * (1 + |k|)) ^ 2) := by
      field_simp [hC2_pos.ne']
      ring
    calc ∑ p ∈ primeSet q N i, (1 / (p : ℝ))
        ≤ (ell q N i : ℝ) / (N : ℝ) + mertensBlockErr := hsum_P
      _ ≤ (ell q N i : ℝ) / (100 * (12 * (1 + |k|)) ^ 2) +
            (ell q N i : ℝ) / (100 * (12 * (1 + |k|)) ^ 2) := add_le_add ht1 ht2
      _ = (ell q N i : ℝ) / (50 * (12 * (1 + |k|)) ^ 2) := hhalf
  have hfac_le : ((3 * ell q N i).factorial : ℝ) ≤ (3 * (ell q N i : ℝ)) ^ (3 * ell q N i) := by
    exact_mod_cast Nat.factorial_le_pow (3 * ell q N i)
  have hbase_le : (12 * (1 + |k|) / (ell q N i : ℝ)) ^ 2 * (3 * (ell q N i : ℝ)) *
      ((ell q N i : ℝ) / (50 * (12 * (1 + |k|)) ^ 2)) = 3 / 50 := by
    have h12 : (12 * (1 + |k|)) ≠ 0 := by positivity
    field_simp [h12, hi_pos.ne']
  have hprod_le :
      (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
        ∑ n ∈ powerSupport (primeSet q N i) (3 * ell q N i),
          ‖((((3 * ell q N i).factorial : ℝ) / (wWeight n : ℝ) *
            (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ^ 2 ≤
      (3 / 50 : ℝ) ^ (3 * ell q N i) := by
    calc (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
          ∑ n ∈ powerSupport (primeSet q N i) (3 * ell q N i),
            ‖((((3 * ell q N i).factorial : ℝ) / (wWeight n : ℝ) *
              (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ^ 2
        ≤ (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
            (((3 * ell q N i).factorial : ℝ) *
              (∑ p ∈ primeSet q N i, (1 / (p : ℝ))) ^ (3 * ell q N i)) :=
          mul_le_mul_of_nonneg_left hcoeff_c (by positivity)
      _ ≤ (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
            ((3 * (ell q N i : ℝ)) ^ (3 * ell q N i) *
              ((ell q N i : ℝ) / (50 * (12 * (1 + |k|)) ^ 2)) ^ (3 * ell q N i)) := by
          gcongr
      _ = ((12 * (1 + |k|) / (ell q N i : ℝ)) ^ 2 * (3 * (ell q N i : ℝ)) *
            ((ell q N i : ℝ) / (50 * (12 * (1 + |k|)) ^ 2))) ^ (3 * ell q N i) := by
          rw [show 6 * ell q N i = 2 * (3 * ell q N i) by ring, pow_mul, ← mul_pow, ← mul_pow]
          ring
      _ = (3 / 50 : ℝ) ^ (3 * ell q N i) := by rw [hbase_le]
  have h350_le : Real.exp 2 * (3 / 50 : ℝ) ^ 3 ≤ Real.exp (-2) := by
    have he4 : Real.exp 4 ≤ 60 := by
      have he : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
      have hpow4 : Real.exp 1 ^ 4 < (272 / 100 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ he (Real.exp_pos _).le (by norm_num)
      rw [← Real.exp_nat_mul] at hpow4
      norm_num at hpow4
      linarith
    have h4 : Real.exp 4 * (27 / 125000 : ℝ) ≤ 1 := by linarith
    have hsplit : Real.exp 2 * (3 / 50 : ℝ) ^ 3 =
        Real.exp (-2) * (Real.exp 4 * (27 / 125000 : ℝ)) := by
      have : Real.exp (-2) * Real.exp 4 = Real.exp 2 := by
        rw [← Real.exp_add]; norm_num
      linarith [show (3 / 50 : ℝ) ^ 3 = 27 / 125000 by norm_num]
    rw [hsplit]
    exact mul_le_of_le_one_right (Real.exp_pos _).le h4
  have hexp_pow : Real.exp (2 * (ell q N i : ℝ)) * (3 / 50 : ℝ) ^ (3 * ell q N i) ≤
      Real.exp (-2 * (ell q N i : ℝ)) := by
    rw [show (2 * (ell q N i : ℝ)) = (ell q N i : ℕ) * (2 : ℝ) by ring, Real.exp_nat_mul,
      pow_mul, ← mul_pow,
      show (-2 * (ell q N i : ℝ)) = (ell q N i : ℕ) * (-2 : ℝ) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) h350_le _
  calc Real.exp (2 * (ell q N i : ℝ)) *
          (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
          ∑ n ∈ powerSupport (primeSet q N i) (3 * ell q N i),
            ‖((((3 * ell q N i).factorial : ℝ) / (wWeight n : ℝ) *
              (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ^ 2
      = Real.exp (2 * (ell q N i : ℝ)) *
          ((12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
            ∑ n ∈ powerSupport (primeSet q N i) (3 * ell q N i),
              ‖((((3 * ell q N i).factorial : ℝ) / (wWeight n : ℝ) *
                (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ^ 2) := by ring
    _ ≤ Real.exp (2 * (ell q N i : ℝ)) * (3 / 50 : ℝ) ^ (3 * ell q N i) :=
        mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
    _ ≤ Real.exp (-2 * (ell q N i : ℝ)) := hexp_pow

/-- Orthogonality and tail bound for a single subset `S ⊆ Finset.Icc 1 R`:
$\sum_{\chi \pmod q}^\star \prod_{j \in S} \|\mathcal{N}_j(\chi, \alpha)\|^2
  \prod_{i \in [1,R] \setminus S} \|\mathcal{Q}_i(\chi, k)\|^2
  \le \phi(q) (\prod_{i \in [1,R] \setminus S} (2 \exp(-2 \ell_i)))
      \prod_{j \in S} \sum_{n \in B_j} \mathrm{diagWeight}(\alpha^2, n)$. -/
theorem sum_dirichletCharacter_subset_curlyN_sq_mul_polyQ_sq_le {q N M R : ℕ} {k α : ℝ}
    (hk : k < 0) (hq : q.Prime) (hq3 : 3 ≤ q)
    (hN : Nat.ceil (100 * (12 * (1 + |k|)) ^ 2) + 1 ≤ N)
    (hM_k : 100 * (12 * (1 + |k|)) ^ 2 * mertensBlockErr ≤ (10 ^ M : ℝ)) (hM2 : 2 ≤ M)
    (hM_bound : ∀ x : ℝ, (10 ^ M : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x)
    (h1 : 10 ^ M < ell q N 1) (hcut : 2 ≤ primeCutoff q N 1)
    (hR : R = Rparam q N M) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 R) :
    ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
        (∏ j ∈ S, ‖curlyN_j q N j χ α‖ ^ 2) *
          (∏ i ∈ Finset.Icc 1 R \ S, ‖polyQ q N i R k χ‖ ^ 2) ≤
      (q.totient : ℝ) *
        (∏ i ∈ Finset.Icc 1 R \ S, (2 * Real.exp (-2 * (ell q N i : ℝ)))) *
        (∏ j ∈ S, ∑ n ∈ blockSupport (primeSet q N j) (ell q N j),
          diagWeight (α ^ 2) n) := by
  classical
  have : NeZero q := ⟨hq.ne_zero⟩
  subst hR
  set R : ℕ := Rparam q N M
  have hN1 : 1 ≤ N := by omega
  have hR1 : 1 ≤ R := one_le_Rparam hN1 hq3 hM_bound h1
  have hsq : ∀ j ∈ Finset.Ico 1 R, ell q N (j + 1) ^ 2 < ell q N j :=
    fun j hj ↦ ell_succ_sq_lt_of_mem_Ico hN1 hq3 hM_bound h1 hj
  have hanti : ∀ j ∈ Finset.Ico 1 R, ell q N (j + 1) ≤ ell q N j := fun j hj ↦
    (lt_of_le_of_lt (Nat.le_self_pow (by norm_num) _) (hsq j hj)).le
  have hR_gt : 10 ^ M < ell q N R :=
    pow_ten_lt_ell_of_mem_Icc hN1 hq3 hM_bound h1 (Finset.mem_Icc.mpr ⟨hR1, le_rfl⟩)
  have hR_pos : 0 < ell q N R := lt_of_le_of_lt (Nat.zero_le _) hR_gt
  have hdisj : (Finset.Icc 1 R : Set ℕ).PairwiseDisjoint (primeSet q N) :=
    primeSet_pairwiseDisjoint (by omega) hanti hR_pos
  have hdisj' : ∀ i ∈ Finset.Icc 1 R, ∀ j ∈ Finset.Icc 1 R, i ≠ j →
      Disjoint (primeSet q N i) (primeSet q N j) := fun i hi j hj hij ↦ hdisj hi hj hij
  have hsum_ell : ∑ j ∈ Finset.Icc 1 R, (1 / (ell q N j : ℝ)) < 2 / (10 ^ M : ℝ) :=
    sum_one_div_ell_Rparam_lt hN1 hq3 hM_bound h1
  have hge2 : ∀ j ∈ Finset.Icc 1 R, 2 ≤ ell q N j := fun j hj ↦
    two_le_ell_of_one_le hN1 hq3 (Finset.mem_Icc.mp hj).1
  set T : Finset ℕ := Finset.Icc 1 R \ S
  have hsum_prim_le :
      ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
          (∏ j ∈ S, ‖curlyN_j q N j χ α‖ ^ 2) * (∏ i ∈ T, ‖polyQ q N i R k χ‖ ^ 2) ≤
        ∑ χ : DirichletCharacter ℂ q,
          (∏ j ∈ S, ‖curlyN_j q N j χ α‖ ^ 2) * (∏ i ∈ T, ‖polyQ q N i R k χ‖ ^ 2) := by
    rw [DirichletCharacter.primitiveFinset_def]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  have hstep1 :
      ∑ χ : DirichletCharacter ℂ q,
          (∏ j ∈ S, ‖curlyN_j q N j χ α‖ ^ 2) * (∏ i ∈ T, ‖polyQ q N i R k χ‖ ^ 2) ≤
        ∑ U ∈ T.powerset,
          (∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
            (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
              (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i)) *
            ∑ χ : DirichletCharacter ℂ q,
              ‖(∏ j ∈ S, curlyN_j q N j χ α) * ∏ i ∈ U, polyP q N i χ ^ (3 * ell q N i)‖ ^ 2 := by
    calc ∑ χ : DirichletCharacter ℂ q,
            (∏ j ∈ S, ‖curlyN_j q N j χ α‖ ^ 2) * (∏ i ∈ T, ‖polyQ q N i R k χ‖ ^ 2)
        ≤ ∑ χ : DirichletCharacter ℂ q,
            ∑ U ∈ T.powerset,
              (∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
                (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                  (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i)) *
                ‖(∏ j ∈ S, curlyN_j q N j χ α) *
                  ∏ i ∈ U, polyP q N i χ ^ (3 * ell q N i)‖ ^ 2 :=
          Finset.sum_le_sum fun χ _ ↦ prod_subset_polyQ_sq_le_sum_powerset hk S hge2 χ
      _ = ∑ U ∈ T.powerset,
            ∑ χ : DirichletCharacter ℂ q,
              (∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
                (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                  (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i)) *
                ‖(∏ j ∈ S, curlyN_j q N j χ α) *
                  ∏ i ∈ U, polyP q N i χ ^ (3 * ell q N i)‖ ^ 2 := Finset.sum_comm
      _ = ∑ U ∈ T.powerset,
            (∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
              (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i)) *
              ∑ χ : DirichletCharacter ℂ q,
                ‖(∏ j ∈ S, curlyN_j q N j χ α) *
                  ∏ i ∈ U, polyP q N i χ ^ (3 * ell q N i)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun U _ ↦ (Finset.mul_sum _ _ _).symm
  have hU_bound : ∀ U ∈ T.powerset,
      (∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
          (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
            (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i)) *
          ∑ χ : DirichletCharacter ℂ q,
            ‖(∏ j ∈ S, curlyN_j q N j χ α) *
              ∏ i ∈ U, polyP q N i χ ^ (3 * ell q N i)‖ ^ 2 ≤
        (q.totient : ℝ) *
          (∏ j ∈ T, Real.exp (-2 * (ell q N j : ℝ))) *
          (∏ j ∈ S, ∑ n ∈ blockSupport (primeSet q N j) (ell q N j), diagWeight (α ^ 2) n) := by
    intro U hU
    have hUT : U ⊆ T := Finset.mem_powerset.mp hU
    have hU_Icc : U ⊆ Finset.Icc 1 R := hUT.trans Finset.sdiff_subset
    have hdisj_SU : Disjoint S U := (Finset.disjoint_sdiff : Disjoint S T).mono_right hUT
    let J : Finset ℕ := S ∪ U
    have hJ_Icc : J ⊆ Finset.Icc 1 R := Finset.union_subset hS hU_Icc
    have hdisj_J : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (primeSet q N i) (primeSet q N j) :=
      fun i hi j hj hij ↦ hdisj' i (hJ_Icc hi) j (hJ_Icc hj) hij
    let supp : ℕ → Finset ℕ := fun j ↦
      if j ∈ S then blockSupport (primeSet q N j) (ell q N j)
      else powerSupport (primeSet q N j) (3 * ell q N j)
    let c : ℕ → ℕ → ℂ := fun j n ↦
      if j ∈ S then
        (((α ^ ArithmeticFunction.cardFactors n / (wWeight n : ℝ)) *
          (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
      else
        ((((3 * ell q N j).factorial : ℝ) / (wWeight n : ℝ) *
          (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    have hsupp_fact : ∀ j ∈ J, ∀ n ∈ supp j, n ∈ Nat.factoredNumbers (primeSet q N j) := by
      intro j _ n hn; dsimp [supp] at hn; split_ifs at hn
      · exact (mem_blockSupport.mp hn).1
      · exact (mem_powerSupport.mp hn).1
    have hsupp_sub : ∀ j ∈ J, supp j ⊆ blockSupport (primeSet q N j) (3 * ell q N j) := by
      intro j _ n hn; dsimp [supp] at hn; split_ifs at hn
      · rw [mem_blockSupport] at hn ⊢; exact ⟨hn.1, hn.2.trans (by omega)⟩
      · exact powerSupport_subset_blockSupport le_rfl hn
    let m : ℕ → ℕ := fun j ↦ if j ∈ J then 3 * ell q N j else 0
    have hlen_lt_q : ∏ j ∈ J, max 1 ((supp j).sup id) < q := by
      have hlen_le_Icc :
          ∏ j ∈ J, max 1 ((supp j).sup id) ≤
            ∏ j ∈ Finset.Icc 1 R, max 1 ((blockSupport (primeSet q N j) (m j)).sup id) := by
        calc ∏ j ∈ J, max 1 ((supp j).sup id)
            ≤ ∏ j ∈ J, max 1 ((blockSupport (primeSet q N j) (m j)).sup id) := by
              refine Finset.prod_le_prod fun j hj ↦ ?_
              dsimp [m]; rw [ite_eq_left hj]
              exact max_le_max_left 1 (Finset.sup_mono (hsupp_sub j hj))
          _ ≤ ∏ j ∈ Finset.Icc 1 R, max 1 ((blockSupport (primeSet q N j) (m j)).sup id) :=
              Finset.prod_le_prod_of_subset_of_one_le hJ_Icc fun _ _ _ ↦ le_max_left 1 _
      refine lt_of_le_of_lt hlen_le_Icc (prod_blockSupport_sup_lt_q hR1 hq3 (K := 3) (by norm_num)
        (by
          calc 2 * 3 = 6 := by norm_num
            _ ≤ 10 ^ 2 := by norm_num
            _ ≤ 10 ^ M := Nat.pow_le_pow_right (by norm_num) hM2)
        hanti hR_pos hcut hsum_ell fun j _ ↦ by dsimp [m]; split_ifs <;> omega)
    have horth :
        ∑ χ : DirichletCharacter ℂ q,
            ‖(∏ j ∈ S, curlyN_j q N j χ α) * ∏ i ∈ U, polyP q N i χ ^ (3 * ell q N i)‖ ^ 2 =
          (q.totient : ℝ) * ∏ j ∈ J, ∑ n ∈ supp j, ‖c j n‖ ^ 2 := by
      have hrew : ∀ χ : DirichletCharacter ℂ q,
          (∏ j ∈ S, curlyN_j q N j χ α) * ∏ i ∈ U, polyP q N i χ ^ (3 * ell q N i) =
            ∏ j ∈ J, ∑ n ∈ supp j, c j n * χ n := fun χ ↦ by
        rw [prod_subset_dirichlet_sum_eq hS hU_Icc hdisj_SU hdisj' χ]
        exact (prod_sum_factoredNumbers_eq_sum hdisj_J hsupp_fact c (by simp)
          (fun _ _ _ ↦ by rw [Nat.cast_mul, map_mul])).symm
      simp_rw [hrew]
      exact sum_dirichletCharacter_norm_sq_prod_of_prime hq hdisj_J hsupp_fact hlen_lt_q c
    have hprod_JU :
        (∏ j ∈ J, ∑ n ∈ supp j, ‖c j n‖ ^ 2) =
          (∏ j ∈ S, ∑ n ∈ blockSupport (primeSet q N j) (ell q N j), diagWeight (α ^ 2) n) *
            ∏ i ∈ U, ∑ n ∈ powerSupport (primeSet q N i) (3 * ell q N i),
              ‖((((3 * ell q N i).factorial : ℝ) / (wWeight n : ℝ) *
                (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ^ 2 := by
      rw [show J = S ∪ U by rfl, Finset.prod_union hdisj_SU]
      congr 1
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hsupp_j : supp j = blockSupport (primeSet q N j) (ell q N j) := by
          dsimp [supp]; exact ite_eq_left hj
        rw [hsupp_j]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn0 : n ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers (mem_blockSupport.mp hn).1
        have hcj : c j n = (((α ^ ArithmeticFunction.cardFactors n / (wWeight n : ℝ)) *
            (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
          dsimp [c]; exact ite_eq_left hj
        rw [hcj]
        exact norm_sq_blockCoeff_eq_diagWeight α hn0
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hiS : i ∉ S := Finset.disjoint_right.mp hdisj_SU hi
        have hsupp_i : supp i = powerSupport (primeSet q N i) (3 * ell q N i) := by
          dsimp [supp]; exact ite_eq_right hiS
        rw [hsupp_i]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hci : c i n = ((((3 * ell q N i).factorial : ℝ) / (wWeight n : ℝ) *
            (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
          dsimp [c]; exact ite_eq_right hiS
        rw [hci]
    have hU_tail :
        (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
            (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i)) *
          (∏ i ∈ U, ∑ n ∈ powerSupport (primeSet q N i) (3 * ell q N i),
            ‖((((3 * ell q N i).factorial : ℝ) / (wWeight n : ℝ) *
              (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ^ 2) ≤
        ∏ i ∈ U, Real.exp (-2 * (ell q N i : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
      exact sum_sq_polyQ_tail_factor_le hq3 hN hM_k hM_bound h1 hcut rfl hanti hR1 hR_pos
        (hU_Icc hi)
    have hTU_union : (T \ U) ∪ U = T := Finset.sdiff_union_of_subset hUT
    have hdisj_TU : Disjoint (T \ U) U := Finset.disjoint_sdiff.symm
    have hT_split :
        (∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
            (∏ i ∈ U, Real.exp (-2 * (ell q N i : ℝ))) =
          ∏ j ∈ T, Real.exp (-2 * (ell q N j : ℝ)) := by
      rw [← Finset.prod_union hdisj_TU, hTU_union]
    rw [horth, hprod_JU]
    have hS_nn : 0 ≤ ∏ j ∈ S, ∑ n ∈ blockSupport (primeSet q N j) (ell q N j),
        diagWeight (α ^ 2) n :=
      Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ diagWeight_nonneg (sq_nonneg _) _
    calc (∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
            (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
              (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i)) *
            ((q.totient : ℝ) *
              ((∏ j ∈ S, ∑ n ∈ blockSupport (primeSet q N j) (ell q N j), diagWeight (α ^ 2) n) *
                ∏ i ∈ U, ∑ n ∈ powerSupport (primeSet q N i) (3 * ell q N i),
                  ‖((((3 * ell q N i).factorial : ℝ) / (wWeight n : ℝ) *
                    (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ^ 2))
        = (q.totient : ℝ) *
            ((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
              ((∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                  (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i)) *
                (∏ i ∈ U, ∑ n ∈ powerSupport (primeSet q N i) (3 * ell q N i),
                  ‖((((3 * ell q N i).factorial : ℝ) / (wWeight n : ℝ) *
                    (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ^ 2))) *
            (∏ j ∈ S, ∑ n ∈ blockSupport (primeSet q N j) (ell q N j), diagWeight (α ^ 2) n) := by
          ring
      _ ≤ (q.totient : ℝ) *
            ((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
              ∏ i ∈ U, Real.exp (-2 * (ell q N i : ℝ))) *
            (∏ j ∈ S, ∑ n ∈ blockSupport (primeSet q N j) (ell q N j), diagWeight (α ^ 2) n) := by
          gcongr
      _ = (q.totient : ℝ) * (∏ j ∈ T, Real.exp (-2 * (ell q N j : ℝ))) *
            (∏ j ∈ S, ∑ n ∈ blockSupport (primeSet q N j) (ell q N j), diagWeight (α ^ 2) n) := by
          rw [hT_split]
  have hcard_T : (T.powerset.card : ℝ) * (∏ j ∈ T, Real.exp (-2 * (ell q N j : ℝ))) =
      ∏ i ∈ T, (2 * Real.exp (-2 * (ell q N i : ℝ))) := by
    rw [Finset.card_powerset, Finset.prod_mul_distrib, Finset.prod_const, Nat.cast_pow,
      Nat.cast_ofNat]
  calc ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
          (∏ j ∈ S, ‖curlyN_j q N j χ α‖ ^ 2) * (∏ i ∈ T, ‖polyQ q N i R k χ‖ ^ 2)
      ≤ ∑ χ : DirichletCharacter ℂ q,
          (∏ j ∈ S, ‖curlyN_j q N j χ α‖ ^ 2) * (∏ i ∈ T, ‖polyQ q N i R k χ‖ ^ 2) :=
        hsum_prim_le
    _ ≤ ∑ U ∈ T.powerset,
          (∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
            (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
              (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i)) *
            ∑ χ : DirichletCharacter ℂ q,
              ‖(∏ j ∈ S, curlyN_j q N j χ α) * ∏ i ∈ U, polyP q N i χ ^ (3 * ell q N i)‖ ^ 2 :=
        hstep1
    _ ≤ ∑ _U ∈ T.powerset,
          (q.totient : ℝ) * (∏ j ∈ T, Real.exp (-2 * (ell q N j : ℝ))) *
            (∏ j ∈ S, ∑ n ∈ blockSupport (primeSet q N j) (ell q N j), diagWeight (α ^ 2) n) :=
        Finset.sum_le_sum hU_bound
    _ = (q.totient : ℝ) * ((T.powerset.card : ℝ) * (∏ j ∈ T, Real.exp (-2 * (ell q N j : ℝ)))) *
          (∏ j ∈ S, ∑ n ∈ blockSupport (primeSet q N j) (ell q N j), diagWeight (α ^ 2) n) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ = (q.totient : ℝ) * (∏ i ∈ T, (2 * Real.exp (-2 * (ell q N i : ℝ)))) *
          (∏ j ∈ S, ∑ n ∈ blockSupport (primeSet q N j) (ell q N j), diagWeight (α ^ 2) n) := by
        rw [hcard_T]

/-- Full sum upper bound for $\sum_{\chi}^\star \prod_{j=1}^R (\|\mathcal{N}_j(\chi, \alpha)\|^2
+ \|\mathcal{Q}_j(\chi, k)\|^2)$: under the setup parameter assumptions, bounded above by
`C * primitiveCard ℂ q * (log q) ^ (α ^ 2)` with explicit constant `C > 0` depending only on
`k, α`. -/
theorem sum_primitive_curlyN_sq_add_polyQ_sq_le {q N M R : ℕ} {k α : ℝ}
    (hk : k < 0) (hq : q.Prime) (hq3 : 3 ≤ q)
    (hN : Nat.ceil (100 * (12 * (1 + |k|)) ^ 2) + 1 ≤ N)
    (hM_k : 100 * (12 * (1 + |k|)) ^ 2 * mertensBlockErr ≤ (10 ^ M : ℝ)) (hM2 : 2 ≤ M)
    (hM_bound : ∀ x : ℝ, (10 ^ M : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x)
    (h1 : 10 ^ M < ell q N 1) (hcut : 2 ≤ primeCutoff q N 1) (hR : R = Rparam q N M) :
    ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
        ∏ j ∈ Finset.Icc 1 R, (‖curlyN_j q N j χ α‖ ^ 2 + ‖polyQ q N j R k χ‖ ^ 2) ≤
      2 * Real.exp (2 * (1 - Real.exp (-2 : ℝ))⁻¹ + α ^ 2 * mertensBlockErr) *
        (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (α ^ 2) := by
  subst hR
  set R : ℕ := Rparam q N M
  have hN1 : 1 ≤ N := by omega
  have hR1 : 1 ≤ R := one_le_Rparam hN1 hq3 hM_bound h1
  have hsq : ∀ j ∈ Finset.Ico 1 R, ell q N (j + 1) ^ 2 < ell q N j :=
    fun j hj ↦ ell_succ_sq_lt_of_mem_Ico hN1 hq3 hM_bound h1 hj
  have hanti : ∀ j ∈ Finset.Ico 1 R, ell q N (j + 1) ≤ ell q N j := fun j hj ↦
    (lt_of_le_of_lt (Nat.le_self_pow (by norm_num) _) (hsq j hj)).le
  have hanti_strict : StrictAntiOn (ell q N) (Finset.Icc 1 R) := strictAntiOn_ell_of_sq_lt hsq
  have hR_gt : 10 ^ M < ell q N R :=
    pow_ten_lt_ell_of_mem_Icc hN1 hq3 hM_bound h1 (Finset.mem_Icc.mpr ⟨hR1, le_rfl⟩)
  have hR_pos : 0 < ell q N R := lt_of_le_of_lt (Nat.zero_le _) hR_gt
  have hP_prime : ∀ j ∈ Finset.Icc 1 R, ∀ p ∈ primeSet q N j, p.Prime :=
    fun _ _ _ hp ↦ prime_of_mem_primeSet hp
  have hexpand :
      ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
          ∏ j ∈ Finset.Icc 1 R, (‖curlyN_j q N j χ α‖ ^ 2 + ‖polyQ q N j R k χ‖ ^ 2) =
        ∑ S ∈ (Finset.Icc 1 R).powerset,
          ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
            (∏ j ∈ S, ‖curlyN_j q N j χ α‖ ^ 2) *
              (∏ i ∈ Finset.Icc 1 R \ S, ‖polyQ q N i R k χ‖ ^ 2) := by
    have hinner : ∀ χ : DirichletCharacter ℂ q,
        ∏ j ∈ Finset.Icc 1 R, (‖curlyN_j q N j χ α‖ ^ 2 + ‖polyQ q N j R k χ‖ ^ 2) =
          ∑ S ∈ (Finset.Icc 1 R).powerset,
            (∏ j ∈ S, ‖curlyN_j q N j χ α‖ ^ 2) *
              (∏ i ∈ Finset.Icc 1 R \ S, ‖polyQ q N i R k χ‖ ^ 2) :=
      fun χ ↦ prod_add_eq_sum_powerset (Finset.Icc 1 R)
        (fun j ↦ ‖curlyN_j q N j χ α‖ ^ 2) (fun j ↦ ‖polyQ q N j R k χ‖ ^ 2)
    rw [Finset.sum_congr rfl fun χ _ ↦ hinner χ]
    exact Finset.sum_comm
  rw [hexpand]
  let D : ℕ → ℝ := fun j ↦ ∑ n ∈ blockSupport (primeSet q N j) (ell q N j), diagWeight (α ^ 2) n
  have hD_pos : ∀ j ∈ Finset.Icc 1 R, 1 ≤ D j := fun j hj ↦ by
    have h1_mem : 1 ∈ blockSupport (primeSet q N j) (ell q N j) := by
      rw [mem_blockSupport]
      exact ⟨Nat.mem_factoredNumbers_of_primeFactors_subset one_ne_zero (by simp), by simp⟩
    have hle := Finset.single_le_sum (f := diagWeight (α ^ 2))
      (fun _ _ ↦ diagWeight_nonneg (sq_nonneg α) _) h1_mem
    simpa [diagWeight_one] using hle
  have hD_le : ∀ S ∈ (Finset.Icc 1 R).powerset,
      ∏ j ∈ S, D j ≤ ∏ j ∈ Finset.Icc 1 R, D j := fun S hS ↦ by
    have hsub : S ⊆ Finset.Icc 1 R := Finset.mem_powerset.mp hS
    rw [← Finset.prod_sdiff hsub]
    have h1 : 1 ≤ ∏ j ∈ Finset.Icc 1 R \ S, D j := by
      have heq : (1 : ℝ) = ∏ _j ∈ Finset.Icc 1 R \ S, (1 : ℝ) := (Finset.prod_const_one).symm
      rw [heq]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun j hj ↦
        hD_pos j (Finset.mem_sdiff.mp hj).1
    have hS_nn : 0 ≤ ∏ j ∈ S, D j :=
      Finset.prod_nonneg fun j hj ↦ zero_le_one.trans (hD_pos j (hsub hj))
    exact le_mul_of_one_le_left hS_nn h1
  have hD_full : ∏ j ∈ Finset.Icc 1 R, D j ≤
      Real.exp (α ^ 2 * mertensBlockErr) * Real.log (q : ℝ) ^ (α ^ 2) := by
    have hfac : ∀ j ∈ Finset.Icc 1 R,
        D j ≤ Real.exp (α ^ 2 * ∑ p ∈ primeSet q N j, (1 / (p : ℝ))) := fun j hj ↦
      (sum_blockSupport_diagWeight_le (hP_prime j hj) (sq_nonneg α) (ell q N j)).1.trans
        (sum_blockSupport_diagWeight_le (hP_prime j hj) (sq_nonneg α) (ell q N j)).2
    have hprod_le : ∏ j ∈ Finset.Icc 1 R, D j ≤
        Real.exp (α ^ 2 * ∑ j ∈ Finset.Icc 1 R, ∑ p ∈ primeSet q N j, (1 / (p : ℝ))) := by
      calc ∏ j ∈ Finset.Icc 1 R, D j
          ≤ ∏ j ∈ Finset.Icc 1 R,
              Real.exp (α ^ 2 * ∑ p ∈ primeSet q N j, (1 / (p : ℝ))) :=
            Finset.prod_le_prod₀ (fun j hj ↦ (zero_le_one.trans (hD_pos j hj))) hfac
        _ = Real.exp (∑ j ∈ Finset.Icc 1 R, α ^ 2 * ∑ p ∈ primeSet q N j, (1 / (p : ℝ))) :=
            (Real.exp_sum _ _).symm
        _ = Real.exp (α ^ 2 * ∑ j ∈ Finset.Icc 1 R, ∑ p ∈ primeSet q N j, (1 / (p : ℝ))) := by
            rw [← Finset.mul_sum]
    have hmert := sum_biUnion_primeSet_one_div_le hR1 hq3 hanti hR_pos hcut
    have hq_ge3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have hlogq_pos : 0 < Real.log (q : ℝ) := by
      have he : Real.exp 1 < (q : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hq_ge3
      have : 1 < Real.log (q : ℝ) := by
        rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) he
      linarith
    have hrpow_log : Real.exp (α ^ 2 * Real.log (Real.log (q : ℝ))) =
        Real.log (q : ℝ) ^ (α ^ 2) := by
      rw [Real.rpow_def_of_pos hlogq_pos, mul_comm]
    calc ∏ j ∈ Finset.Icc 1 R, D j
        ≤ Real.exp (α ^ 2 * ∑ j ∈ Finset.Icc 1 R, ∑ p ∈ primeSet q N j, (1 / (p : ℝ))) :=
          hprod_le
      _ ≤ Real.exp (α ^ 2 * (Real.log (Real.log (q : ℝ)) + mertensBlockErr)) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmert (sq_nonneg α))
      _ = Real.exp (α ^ 2 * mertensBlockErr) * Real.exp (α ^ 2 * Real.log (Real.log (q : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp (α ^ 2 * mertensBlockErr) * Real.log (q : ℝ) ^ (α ^ 2) := by
          rw [hrpow_log]
  have hsum_S :
      ∑ S ∈ (Finset.Icc 1 R).powerset,
          ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
            (∏ j ∈ S, ‖curlyN_j q N j χ α‖ ^ 2) *
              (∏ i ∈ Finset.Icc 1 R \ S, ‖polyQ q N i R k χ‖ ^ 2) ≤
        (q.totient : ℝ) * (∏ j ∈ Finset.Icc 1 R, D j) *
          ∏ j ∈ Finset.Icc 1 R, (1 + 2 * Real.exp (-2 * (ell q N j : ℝ))) := by
    calc ∑ S ∈ (Finset.Icc 1 R).powerset,
            ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
              (∏ j ∈ S, ‖curlyN_j q N j χ α‖ ^ 2) *
                (∏ i ∈ Finset.Icc 1 R \ S, ‖polyQ q N i R k χ‖ ^ 2)
        ≤ ∑ S ∈ (Finset.Icc 1 R).powerset,
            (q.totient : ℝ) *
              (∏ i ∈ Finset.Icc 1 R \ S, (2 * Real.exp (-2 * (ell q N i : ℝ)))) *
              (∏ j ∈ S, D j) :=
          Finset.sum_le_sum fun S hS ↦
            sum_dirichletCharacter_subset_curlyN_sq_mul_polyQ_sq_le hk hq hq3 hN hM_k hM2
              hM_bound h1 hcut rfl (Finset.mem_powerset.mp hS)
      _ ≤ ∑ S ∈ (Finset.Icc 1 R).powerset,
            (q.totient : ℝ) *
              (∏ i ∈ Finset.Icc 1 R \ S, (2 * Real.exp (-2 * (ell q N i : ℝ)))) *
              (∏ j ∈ Finset.Icc 1 R, D j) := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          refine mul_le_mul_of_nonneg_left (hD_le S hS) ?_
          exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
      _ = (q.totient : ℝ) * (∏ j ∈ Finset.Icc 1 R, D j) *
            ∑ S ∈ (Finset.Icc 1 R).powerset,
              ∏ i ∈ Finset.Icc 1 R \ S, (2 * Real.exp (-2 * (ell q N i : ℝ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          ring
      _ = (q.totient : ℝ) * (∏ j ∈ Finset.Icc 1 R, D j) *
            ∏ j ∈ Finset.Icc 1 R, (1 + 2 * Real.exp (-2 * (ell q N j : ℝ))) := by
          rw [sum_powerset_exp_neg_eq_prod]
  have hprod_err := prod_one_add_exp_neg_le (C := 2) (c := 2) (by norm_num) (by norm_num)
    hanti_strict
  have htot_le : (q.totient : ℝ) ≤ 2 * (DirichletCharacter.primitiveCard ℂ q : ℝ) := by
    rw [Nat.totient_prime hq, DirichletCharacter.primitiveCard_complex_prime hq]
    have hq2 : 2 ≤ q := hq.two_le
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub hq2]
    have hq_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    push_cast; linarith
  have hD_full_nn : 0 ≤ ∏ j ∈ Finset.Icc 1 R, D j :=
    Finset.prod_nonneg fun j hj ↦ zero_le_one.trans (hD_pos j hj)
  calc ∑ S ∈ (Finset.Icc 1 R).powerset,
          ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
            (∏ j ∈ S, ‖curlyN_j q N j χ α‖ ^ 2) *
              (∏ i ∈ Finset.Icc 1 R \ S, ‖polyQ q N i R k χ‖ ^ 2)
      ≤ (q.totient : ℝ) * (∏ j ∈ Finset.Icc 1 R, D j) *
          ∏ j ∈ Finset.Icc 1 R, (1 + 2 * Real.exp (-2 * (ell q N j : ℝ))) := hsum_S
    _ ≤ (2 * (DirichletCharacter.primitiveCard ℂ q : ℝ)) *
          (Real.exp (α ^ 2 * mertensBlockErr) * Real.log (q : ℝ) ^ (α ^ 2)) *
          Real.exp (2 * (1 - Real.exp (-2 : ℝ))⁻¹) := by
        gcongr
    _ = 2 * Real.exp (2 * (1 - Real.exp (-2 : ℝ))⁻¹ + α ^ 2 * mertensBlockErr) *
          (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (α ^ 2) := by
        rw [show (2 * (DirichletCharacter.primitiveCard ℂ q : ℝ)) *
              (Real.exp (α ^ 2 * mertensBlockErr) * Real.log (q : ℝ) ^ (α ^ 2)) *
              Real.exp (2 * (1 - Real.exp (-2 : ℝ))⁻¹) =
            2 * (Real.exp (2 * (1 - Real.exp (-2 : ℝ))⁻¹) *
              Real.exp (α ^ 2 * mertensBlockErr)) *
              (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (α ^ 2) by ring,
          ← Real.exp_add]

/-- Explicit parameter-form upper bound for the mixed fourth/weight moment: for `k < 0`, large
`N, M`, and prime `q` satisfying the setup conditions,
$\sum_{\chi \pmod q}^\star |\mathcal{N}(\chi, k)^2\,\mathcal{M}(\chi, 1-k)^{-k/(1-k)}|^2$ is
bounded above by `C5 * primitiveCard ℂ q * (log q) ^ (k ^ 2)`. -/
theorem prop5_of_params {k : ℝ} (hk : k < 0) {N M q : ℕ}
    (hN : Nat.ceil (100 * (12 * (1 + |k|)) ^ 2) + 1 ≤ N)
    (hM_k : 100 * (12 * (1 + |k|)) ^ 2 * mertensBlockErr ≤ (10 ^ M : ℝ)) (hM2 : 2 ≤ M)
    (hM_bound : ∀ x : ℝ, (10 ^ M : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x)
    (hq : q.Prime) (hq3 : 3 ≤ q) (h1 : 10 ^ M < ell q N 1) (hcut : 2 ≤ primeCutoff q N 1) :
    let R := Rparam q N M
    let C5 : ℝ := 2 * Real.exp (20 * (1 - Real.exp (-1 : ℝ))⁻¹ +
      2 * (1 - Real.exp (-2 : ℝ))⁻¹ + k ^ 2 * mertensBlockErr)
    0 < C5 ∧
      ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
          ‖curlyN q N R χ k ^ 2 *
            curlyM q N R χ (1 - k) ^ ((-k / (1 - k) : ℝ) : ℂ)‖ ^ 2 ≤
        C5 * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (k ^ 2) := by
  set R : ℕ := Rparam q N M
  set C5 : ℝ := 2 * Real.exp (20 * (1 - Real.exp (-1 : ℝ))⁻¹ +
    2 * (1 - Real.exp (-2 : ℝ))⁻¹ + k ^ 2 * mertensBlockErr)
  refine ⟨by positivity, ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hR1 : 1 ≤ R := one_le_Rparam hN1 hq3 hM_bound h1
  have hsq : ∀ j ∈ Finset.Ico 1 R, ell q N (j + 1) ^ 2 < ell q N j :=
    fun j hj ↦ ell_succ_sq_lt_of_mem_Ico hN1 hq3 hM_bound h1 hj
  have hanti_strict : StrictAntiOn (ell q N) (Finset.Icc 1 R) := strictAntiOn_ell_of_sq_lt hsq
  have hge2 : ∀ j ∈ Finset.Icc 1 R, 2 ≤ ell q N j := fun j hj ↦
    two_le_ell_of_one_le hN1 hq3 (Finset.mem_Icc.mp hj).1
  have hpt : ∀ χ : DirichletCharacter ℂ q,
      ‖curlyN q N R χ k ^ 2 *
          curlyM q N R χ (1 - k) ^ ((-k / (1 - k) : ℝ) : ℂ)‖ ^ 2 ≤
        (∏ j ∈ Finset.Icc 1 R, (1 + 20 * Real.exp (-(ell q N j : ℝ)))) *
          ∏ j ∈ Finset.Icc 1 R, (‖curlyN_j q N j χ k‖ ^ 2 + ‖polyQ q N j R k χ‖ ^ 2) := by
    intro χ
    have hprod_eq :
        curlyN q N R χ k ^ 2 * curlyM q N R χ (1 - k) ^ ((-k / (1 - k) : ℝ) : ℂ) =
          ∏ j ∈ Finset.Icc 1 R, (curlyN_j q N j χ k ^ 2 *
            curlyM_j q N j χ (1 - k) ^ ((-k / (1 - k) : ℝ) : ℂ)) := by
      have hpos_j : ∀ j ∈ Finset.Icc 1 R, 0 < (curlyM_j q N j χ (1 - k)).re := fun j _ ↦
        re_curlyM_j_pos q N j χ (1 - k)
      have hrew_j : ∀ j ∈ Finset.Icc 1 R,
          curlyM_j q N j χ (1 - k) ^ ((-k / (1 - k) : ℝ) : ℂ) =
            (((curlyM_j q N j χ (1 - k)).re ^ (-k / (1 - k)) : ℝ) : ℂ) := fun j hj ↦ by
        rw [curlyM_j_eq_ofReal_re]
        exact (Complex.ofReal_cpow (hpos_j j hj).le _).symm
      have hrew_prod :
          (∏ j ∈ Finset.Icc 1 R, curlyM_j q N j χ (1 - k)) ^ ((-k / (1 - k) : ℝ) : ℂ) =
            ((((∏ j ∈ Finset.Icc 1 R, (curlyM_j q N j χ (1 - k)).re) ^ (-k / (1 - k) : ℝ) :
              ℝ) : ℂ)) := by
        rw [← re_curlyM_eq_prod, ← curlyM_def, curlyM_eq_ofReal_re]
        exact (Complex.ofReal_cpow (re_curlyM_pos q N R χ (1 - k)).le _).symm
      rw [curlyN_def, curlyM_def, hrew_prod, Finset.prod_mul_distrib]
      congr 1
      · exact (Finset.prod_pow (s := Finset.Icc 1 R) (f := fun j ↦ curlyN_j q N j χ k) 2).symm
      · rw [Finset.prod_congr rfl hrew_j, ← Complex.ofReal_prod,
          ← Real.finsetProd_rpow (Finset.Icc 1 R) _ fun j hj ↦ (hpos_j j hj).le]
    rw [hprod_eq, norm_prod]
    calc (∏ j ∈ Finset.Icc 1 R, ‖curlyN_j q N j χ k ^ 2 *
            curlyM_j q N j χ (1 - k) ^ ((-k / (1 - k) : ℝ) : ℂ)‖) ^ 2
        = ∏ j ∈ Finset.Icc 1 R, ‖curlyN_j q N j χ k ^ 2 *
            curlyM_j q N j χ (1 - k) ^ ((-k / (1 - k) : ℝ) : ℂ)‖ ^ 2 := by
          rw [Finset.prod_pow]
      _ ≤ ∏ j ∈ Finset.Icc 1 R, ((1 + 20 * Real.exp (-(ell q N j : ℝ))) *
            (‖curlyN_j q N j χ k‖ ^ 2 + ‖polyQ q N j R k χ‖ ^ 2)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun j hj ↦ ?_
          have hjR : j ≤ R := (Finset.mem_Icc.mp hj).2
          have h1 := norm_curlyN_sq_mul_curlyM_rpow_le hk hjR (hge2 j hj) χ
          have h2 : (1 + 20 * Real.exp (-(ell q N j : ℝ))) * ‖curlyN_j q N j χ k‖ ^ 2 +
                ‖polyQ q N j R k χ‖ ^ 2 ≤
              (1 + 20 * Real.exp (-(ell q N j : ℝ))) *
                (‖curlyN_j q N j χ k‖ ^ 2 + ‖polyQ q N j R k χ‖ ^ 2) := by
            have he_nn : 0 ≤ 20 * Real.exp (-(ell q N j : ℝ)) := by positivity
            nlinarith [sq_nonneg ‖polyQ q N j R k χ‖]
          exact h1.trans h2
      _ = (∏ j ∈ Finset.Icc 1 R, (1 + 20 * Real.exp (-(ell q N j : ℝ)))) *
            ∏ j ∈ Finset.Icc 1 R, (‖curlyN_j q N j χ k‖ ^ 2 + ‖polyQ q N j R k χ‖ ^ 2) :=
          Finset.prod_mul_distrib
  have hprod_20 :
      ∏ j ∈ Finset.Icc 1 R, (1 + 20 * Real.exp (-(ell q N j : ℝ))) ≤
        Real.exp (20 * (1 - Real.exp (-1 : ℝ))⁻¹) := by
    simpa [neg_one_mul] using
      prod_one_add_exp_neg_le (C := 20) (c := 1) (by norm_num) one_pos hanti_strict
  have hsum_all := sum_primitive_curlyN_sq_add_polyQ_sq_le (α := k) hk hq hq3 hN hM_k hM2
    hM_bound h1 hcut rfl
  have hsum_nn : 0 ≤ ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
      ∏ j ∈ Finset.Icc 1 R, (‖curlyN_j q N j χ k‖ ^ 2 + ‖polyQ q N j R k χ‖ ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
  calc ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
          ‖curlyN q N R χ k ^ 2 *
            curlyM q N R χ (1 - k) ^ ((-k / (1 - k) : ℝ) : ℂ)‖ ^ 2
      ≤ ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
          (∏ j ∈ Finset.Icc 1 R, (1 + 20 * Real.exp (-(ell q N j : ℝ)))) *
            ∏ j ∈ Finset.Icc 1 R, (‖curlyN_j q N j χ k‖ ^ 2 + ‖polyQ q N j R k χ‖ ^ 2) :=
        Finset.sum_le_sum fun χ _ ↦ hpt χ
    _ = (∏ j ∈ Finset.Icc 1 R, (1 + 20 * Real.exp (-(ell q N j : ℝ)))) *
          ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
            ∏ j ∈ Finset.Icc 1 R, (‖curlyN_j q N j χ k‖ ^ 2 + ‖polyQ q N j R k χ‖ ^ 2) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (20 * (1 - Real.exp (-1 : ℝ))⁻¹) *
          (2 * Real.exp (2 * (1 - Real.exp (-2 : ℝ))⁻¹ + k ^ 2 * mertensBlockErr) *
            (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (k ^ 2)) :=
        mul_le_mul hprod_20 hsum_all hsum_nn (Real.exp_pos _).le
    _ = C5 * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (k ^ 2) := by
        dsimp [C5]
        rw [show Real.exp (20 * (1 - Real.exp (-1 : ℝ))⁻¹) *
              (2 * Real.exp (2 * (1 - Real.exp (-2 : ℝ))⁻¹ + k ^ 2 * mertensBlockErr) *
                (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (k ^ 2)) =
            2 * (Real.exp (20 * (1 - Real.exp (-1 : ℝ))⁻¹) *
              Real.exp (2 * (1 - Real.exp (-2 : ℝ))⁻¹ + k ^ 2 * mertensBlockErr)) *
              (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (k ^ 2) by ring,
          ← Real.exp_add]
        congr 3; ring_nf

/-- Mixed fourth/weight moment upper bound: for any `k < 0`, there exist parameters `(N, M)` and
thresholds `(C5, Q₀)` depending only on `k` such that for every prime `q ≥ Q₀`,
$\sum_{\chi \pmod q}^\star |\mathcal{N}(\chi, k)^2\,\mathcal{M}(\chi, 1-k)^{-k/(1-k)}|^2
  \le C_5 \phi^\star(q) (\log q)^{k^2}$. -/
theorem prop5 {k : ℝ} (hk : k < 0) :
    ∃ N M : ℕ, ∃ C5 > 0, ∃ Q₀ : ℕ, ∀ {q : ℕ}, q.Prime → Q₀ ≤ q →
      let R := Rparam q N M
      ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
          ‖curlyN q N R χ k ^ 2 *
            curlyM q N R χ (1 - k) ^ ((-k / (1 - k) : ℝ) : ℂ)‖ ^ 2 ≤
        C5 * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (k ^ 2) := by
  let N : ℕ := Nat.ceil (100 * (12 * (1 + |k|)) ^ 2) + 1
  obtain ⟨M₀, _, hM₀⟩ := exists_M_large_for_N N
  let M_req : ℕ := max M₀
    (max 2 (Nat.ceil (100 * (12 * (1 + |k|)) ^ 2 * mertensBlockErr) + 1))
  have hM_bound : ∀ x : ℝ, (10 ^ M_req : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x :=
    hM₀ M_req (le_max_left _ _)
  have hM_k : 100 * (12 * (1 + |k|)) ^ 2 * mertensBlockErr ≤ (10 ^ M_req : ℝ) := by
    have h1 : Nat.ceil (100 * (12 * (1 + |k|)) ^ 2 * mertensBlockErr) + 1 ≤ M_req :=
      (le_max_right 2 _).trans (le_max_right M₀ _)
    have hpow : M_req ≤ 10 ^ M_req := by
      have : ∀ m : ℕ, m ≤ 10 ^ m := fun m ↦ by
        induction m with
        | zero => norm_num
        | succ m ih =>
          have h10m : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by norm_num)
          rw [pow_succ']
          nlinarith
      exact this M_req
    have hceil : 100 * (12 * (1 + |k|)) ^ 2 * mertensBlockErr ≤
        (Nat.ceil (100 * (12 * (1 + |k|)) ^ 2 * mertensBlockErr) : ℝ) := Nat.le_ceil _
    have hcast : (Nat.ceil (100 * (12 * (1 + |k|)) ^ 2 * mertensBlockErr) : ℝ) ≤
        (10 ^ M_req : ℝ) := by
      exact_mod_cast (by
        omega : Nat.ceil (100 * (12 * (1 + |k|)) ^ 2 * mertensBlockErr) ≤ 10 ^ M_req)
    linarith
  let B : ℝ := max (Real.exp (10 ^ M_req : ℝ)) (((8 * (N : ℝ) + 2) ^ 2 * 2) ^ 2)
  let Q₀ : ℕ := ⌈Real.exp B⌉₊ + 3
  let C5 : ℝ := 2 * Real.exp (20 * (1 - Real.exp (-1 : ℝ))⁻¹ +
    2 * (1 - Real.exp (-2 : ℝ))⁻¹ + k ^ 2 * mertensBlockErr)
  refine ⟨N, M_req, C5, by positivity, Q₀, fun {q} hq hqQ ↦ ?_⟩
  have hq3 : 3 ≤ q := by omega
  have hq_exp : Real.exp B < (q : ℝ) := by
    have hlt : Real.exp B ≤ (⌈Real.exp B⌉₊ : ℝ) := Nat.le_ceil _
    have hq0 : (⌈Real.exp B⌉₊ : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : ⌈Real.exp B⌉₊ < q)
    linarith
  have hu_gt : B < Real.log (q : ℝ) := by
    rw [← Real.log_exp B]
    exact Real.log_lt_log (Real.exp_pos B) hq_exp
  have hu_exp : Real.exp (10 ^ M_req : ℝ) < Real.log (q : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hu_gt
  have hu_pos : 0 < Real.log (q : ℝ) := lt_trans (Real.exp_pos _) hu_exp
  have hloglog : (10 ^ M_req : ℝ) < Real.log (Real.log (q : ℝ)) := by
    rw [← Real.log_exp (10 ^ M_req : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hu_exp
  have h1 : 10 ^ M_req < ell q N 1 := by
    have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have h10_pos : (0 : ℝ) < (10 ^ M_req : ℝ) := by positivity
    have h10_lt : (10 ^ M_req : ℝ) < (N : ℝ) * Real.log (Real.log (q : ℝ)) := by
      have hmul : 1 * (10 ^ M_req : ℝ) < (N : ℝ) * Real.log (Real.log (q : ℝ)) :=
        mul_lt_mul' hN_real hloglog h10_pos.le (by positivity)
      linarith
    have hceil : (N : ℝ) * Real.log (Real.log (q : ℝ)) ≤
        (⌈(N : ℝ) * Real.log (Real.log (q : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
    have hcast : ((10 ^ M_req : ℕ) : ℝ) < (ell q N 1 : ℝ) := by
      rw [ell_one]; push_cast; linarith
    exact_mod_cast hcast
  have hcut : 2 ≤ primeCutoff q N 1 := by
    have hu_ge1 : 1 ≤ Real.log (q : ℝ) := by
      have : (1 : ℝ) ≤ Real.exp (10 ^ M_req : ℝ) := Real.one_le_exp (by positivity)
      linarith
    have hlog2_le : (ell q N 1 : ℝ) ^ 2 * Real.log 2 ≤ Real.log (q : ℝ) := by
      have hlog_u : Real.log (Real.log (q : ℝ)) <
          4 * Real.sqrt (Real.sqrt (Real.log (q : ℝ))) := by
        set y := Real.sqrt (Real.sqrt (Real.log (q : ℝ)))
        have hy : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hu_pos)
        have hy4 : y ^ 4 = Real.log (q : ℝ) := by
          calc y ^ 4 = (Real.sqrt (Real.sqrt (Real.log (q : ℝ))) ^ 2) ^ 2 := by ring
            _ = Real.sqrt (Real.log (q : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
            _ = Real.log (q : ℝ) := Real.sq_sqrt hu_pos.le
        have hlog : Real.log (Real.log (q : ℝ)) = 4 * Real.log y := by
          rw [← hy4, Real.log_pow]; norm_num
        linarith [Real.log_le_sub_one_of_pos hy]
      have harg_nn : 0 ≤ (N : ℝ) * Real.log (Real.log (q : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg hu_ge1)
      have hell1_lt : (ell q N 1 : ℝ) <
          (8 * (N : ℝ) + 2) * Real.sqrt (Real.sqrt (Real.log (q : ℝ))) := by
        rw [ell_one]; push_cast
        have hceil_lt := Nat.ceil_lt_add_one harg_nn
        nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity,
          show (1 : ℝ) ≤ Real.sqrt (Real.sqrt (Real.log (q : ℝ))) from
            Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hu_ge1)]
      have hell1_sq : (ell q N 1 : ℝ) ^ 2 <
          (8 * (N : ℝ) + 2) ^ 2 * Real.sqrt (Real.log (q : ℝ)) := by
        have hsq' := pow_lt_pow_left₀ hell1_lt (Nat.cast_nonneg (ell q N 1)) (by norm_num : 2 ≠ 0)
        rwa [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)] at hsq'
      have hu_sq_bound : ((8 * (N : ℝ) + 2) ^ 2 * 2) ^ 2 < Real.log (q : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hu_gt
      have hsqrt_bound : (8 * (N : ℝ) + 2) ^ 2 * 2 ≤ Real.sqrt (Real.log (q : ℝ)) :=
        Real.le_sqrt_of_sq_le hu_sq_bound.le
      have hlog2_lt2 : Real.log 2 < 2 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hsq' : (2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
        rw [← Real.exp_nat_mul] at hsq'
        norm_num at hsq'
        linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (ell q N 1 : ℝ) ^ 2 * Real.log 2
          ≤ ((8 * (N : ℝ) + 2) ^ 2 * Real.sqrt (Real.log (q : ℝ))) * 2 :=
            mul_le_mul hell1_sq.le hlog2_lt2.le (Real.log_nonneg one_le_two) (by positivity)
        _ = ((8 * (N : ℝ) + 2) ^ 2 * 2) * Real.sqrt (Real.log (q : ℝ)) := by ring
        _ ≤ Real.sqrt (Real.log (q : ℝ)) * Real.sqrt (Real.log (q : ℝ)) :=
            mul_le_mul_of_nonneg_right hsqrt_bound (Real.sqrt_nonneg _)
        _ = Real.log (q : ℝ) := Real.mul_self_sqrt hu_pos.le
    have hell1_pos : 0 < (ell q N 1 : ℝ) := by
      exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) h1
    have hdiv : Real.log 2 ≤ Real.log (q : ℝ) / (ell q N 1 : ℝ) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hell1_pos)).mpr (by linarith)
    have hcut_pos : 0 < primeCutoff q N 1 :=
      Real.rpow_pos_of_pos (by exact_mod_cast hq.pos) _
    rw [← Real.log_le_log_iff (by norm_num) hcut_pos, primeCutoff_def,
      Real.log_rpow (by exact_mod_cast hq.pos)]
    simpa [div_eq_mul_inv, mul_comm] using hdiv
  exact (prop5_of_params hk le_rfl hM_k ((le_max_left 2 _).trans (le_max_right M₀ _))
    hM_bound hq hq3 h1 hcut).2

end Papers.arxiv_2412_02080
