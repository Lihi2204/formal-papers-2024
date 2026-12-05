module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham L. Giller, "An Analytic Solution for
   Asset Allocation with a Multivariate Laplace Distribution", arXiv:2411.08967 (v1),
   https://arxiv.org/abs/2411.08967. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08967.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2411_08967.EllipsoidalDistribution

/-!
# Multivariate Laplace Distribution Normalization, Moments, and Marginals

Formalization of Section 1.3 of Graham L. Giller, *An Analytic Solution for Asset Allocation with
a Multivariate Laplace Distribution* (`arXiv:2411.08967v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `gedPDF_one`, `gedCovScale_one`, `multivariateLaplacePDF_radial_eq`: specialization of the
  Generalized Error Distribution at `\kappa = 1` (`\eqnlab{multilaplace}`).
- `multivariateLaplacePDF_integral_eq_one`, `multivariateLaplacePDF_mean`,
  `multivariateLaplacePDF_covariance`: exact normalization, mean `\alpha`, and covariance matrix
  `V = ((n + 1) / 2) \cdot S` for all `1 \le n` (`\eqnlab{multilaplace}`, Eq. (231)).
- `multivariateLaplacePDF_radial_integral`, `multivariateLaplacePDF_dim2_radial_integral`,
  `multivariateLaplace_dim2_marginal_ne_univariateLaplace`,
  `erratum_radial_marginal_not_laplace_dim2`: radial `\mathrm{Gamma}(n, \sqrt{2})` integral
  identity in all dimensions `1 \le n`, non-Laplace 1D coordinate marginal in dimension `2`, and
  clarification that the radial distance `g` is `\mathrm{Gamma}(n, \sqrt{2})` rather than Laplace
  when `2 \le n` (`main.tex:86`).

## Source correspondence

- Section 1.3 (`\eqnlab{multilaplace}`, `main.tex:86`): `section Section1Laplace`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2411_08967

section Section1Laplace

variable {n : ℕ}

/-- For `\kappa = 1`, the multivariate GED density coincides with the multivariate Laplace density
(`\eqnlab{multipdf}`, `\eqnlab{multilaplace}`). -/
theorem gedPDF_one (S : Matrix (Fin n) (Fin n) ℝ) (α r : EuclideanSpace ℝ (Fin n)) :
    gedPDF S α 1 r = multivariateLaplacePDF S α r := by
  rw [gedPDF_def, multivariateLaplacePDF_def]
  dsimp only
  have hc : Real.Gamma (3 * (1 : ℝ)) / Real.Gamma 1 = 2 := by
    have h3 : Real.Gamma (3 * (1 : ℝ)) = 2 := by
      rw [mul_one]
      norm_num [Real.Gamma_ofNat_eq_factorial 2]
    rw [h3, Real.Gamma_one, div_one]
  have hpow : (2 : ℝ) ^ ((n : ℝ) / 2) = Real.sqrt ((2 : ℝ) ^ n) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hsqrt :
      (Real.sqrt (Real.pi ^ n * S.det))⁻¹ * Real.sqrt ((2 : ℝ) ^ n) =
        Real.sqrt ((2 : ℝ) ^ n / (Real.pi ^ n * S.det)) := by
    rw [mul_comm, ← div_eq_mul_inv, ← Real.sqrt_div (by positivity)]
  have hexp :
      (2 * mahalanobisDistSq S r α) ^ (1 / (2 * (1 : ℝ))) =
        Real.sqrt (2 * mahalanobisDistSq S r α) := by
    rw [mul_one, ← Real.sqrt_eq_rpow]
  rw [hc, mul_one, hpow, hexp]
  calc
    (Real.sqrt (Real.pi ^ n * S.det))⁻¹ *
        (Real.Gamma (1 + (n : ℝ) / 2) / Real.Gamma (1 + (n : ℝ))) *
        Real.sqrt ((2 : ℝ) ^ n) *
        Real.exp (-Real.sqrt (2 * mahalanobisDistSq S r α))
        = ((Real.sqrt (Real.pi ^ n * S.det))⁻¹ * Real.sqrt ((2 : ℝ) ^ n)) *
            (Real.Gamma (1 + (n : ℝ) / 2) / Real.Gamma (1 + (n : ℝ))) *
            Real.exp (-Real.sqrt (2 * mahalanobisDistSq S r α)) := by
          ring
    _ = Real.sqrt ((2 : ℝ) ^ n / (Real.pi ^ n * S.det)) *
          (Real.Gamma (1 + (n : ℝ) / 2) / Real.Gamma (1 + (n : ℝ))) *
          Real.exp (-Real.sqrt (2 * mahalanobisDistSq S r α)) := by
        rw [hsqrt]

/-- For `\kappa = 1`, the GED covariance-to-scale factor `gedCovScale n 1` equals `(n + 1) / 2`
(`\eqnlab{vsigma}`, Eq. (231)). -/
theorem gedCovScale_one (n : ℕ) : gedCovScale n 1 = ((n : ℝ) + 1) / 2 := by
  rw [gedCovScale_def]
  have h1 : (((n : ℝ) + 2) * (1 : ℝ)) = ((n : ℝ) + 1) + 1 := by ring
  have h2 : Real.Gamma (1 + (1 : ℝ)) = 1 := by norm_num [Real.Gamma_ofNat_eq_factorial 1]
  have h3 : Real.Gamma (3 * (1 : ℝ)) = 2 := by
    rw [mul_one]
    norm_num [Real.Gamma_ofNat_eq_factorial 2]
  have h4 : (1 + (n : ℝ) * (1 : ℝ)) = (n : ℝ) + 1 := by ring
  have hg_add := Real.Gamma_add_one (by positivity : (n : ℝ) + 1 ≠ 0)
  have hg_ne : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [h1, h2, h3, h4, hg_add]
  field_simp [hg_ne]

/-- The multivariate Laplace density integrates to `1` over `\mathbb{R}^n` for every `1 \le n`,
`S.PosDef`, and `\alpha` (`\eqnlab{multilaplace}`). -/
theorem multivariateLaplacePDF_integral_eq_one (hn : 1 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (α : EuclideanSpace ℝ (Fin n)) :
    ∫ r : EuclideanSpace ℝ (Fin n), multivariateLaplacePDF S α r = 1 := by
  simp_rw [← gedPDF_one]
  exact gedPDF_integral_eq_one hn hS α zero_lt_one

/-- The mean of the multivariate Laplace distribution with location `\alpha` and positive definite
scaling matrix `S` equals `\alpha` for every `1 \le n` (`\eqnlab{multilaplace}`). -/
theorem multivariateLaplacePDF_mean (hn : 1 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (α : EuclideanSpace ℝ (Fin n)) :
    ∫ r : EuclideanSpace ℝ (Fin n), multivariateLaplacePDF S α r • r = α := by
  simp_rw [← gedPDF_one]
  exact gedPDF_mean hn hS α zero_lt_one

/-- Entrywise covariance matrix formula for the multivariate Laplace distribution:
`\int (r_i - \alpha_i)(r_j - \alpha_j) f(r \mid \alpha, S)\,dr = (((n + 1) / 2) \cdot S)_{i,j}`
for every `1 \le n` and `S.PosDef` (`\eqnlab{vsigma}`, Eq. (231)). -/
theorem multivariateLaplacePDF_covariance (hn : 1 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (α : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    ∫ r : EuclideanSpace ℝ (Fin n), (r i - α i) * (r j - α j) * multivariateLaplacePDF S α r =
      ((((n : ℝ) + 1) / 2) • S) i j := by
  simp_rw [← gedPDF_one]
  rw [gedPDF_covariance hn hS α zero_lt_one i j, gedCovScale_one]

/-- Radial form of the multivariate Laplace density (`\eqnlab{multilaplace}`). -/
theorem multivariateLaplacePDF_radial_eq (S : Matrix (Fin n) (Fin n) ℝ)
    (α r : EuclideanSpace ℝ (Fin n)) :
    multivariateLaplacePDF S α r =
      Real.sqrt ((2 : ℝ) ^ n / (Real.pi ^ n * S.det)) *
        (Real.Gamma (1 + (n : ℝ) / 2) / Real.Gamma (1 + (n : ℝ))) *
        Real.exp (-Real.sqrt 2 * mahalanobisDist S r α) := by
  rw [multivariateLaplacePDF_def, mahalanobisDist_def,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
  ring_nf

/-- General-dimension radial marginal law (`main.tex:86`): for every `1 \le n`, `S.PosDef`, and
`\alpha`, expectations of radial observables `\psi(g)` (`g = \sqrt{(r-\alpha)^T S^{-1}(r-\alpha)}`)
reduce to 1D integrals against the `\mathrm{Gamma}(n, \sqrt{2})` radial density
`2^{n/2} g^{n-1} e^{-\sqrt{2} g} / \Gamma(n)` on `(0, \infty)`. -/
theorem multivariateLaplacePDF_radial_integral (hn : 1 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (α : EuclideanSpace ℝ (Fin n)) (ψ : ℝ → ℝ) :
    ∫ r : EuclideanSpace ℝ (Fin n), ψ (mahalanobisDist S r α) * multivariateLaplacePDF S α r =
      ∫ g in Ioi (0 : ℝ),
        ψ g * ((Real.sqrt 2 ^ n / Real.Gamma n) * g ^ (n - 1) * Real.exp (-Real.sqrt 2 * g)) := by
  simp_rw [← gedPDF_one]
  rw [gedPDF_radial_integral hn hS α 1 ψ]
  dsimp only
  refine setIntegral_congr_fun measurableSet_Ioi fun g hg ↦ ?_
  have hg0 : 0 ≤ g := le_of_lt (mem_Ioi.mp hg)
  have hc : Real.Gamma (3 * (1 : ℝ)) / Real.Gamma 1 = 2 := by
    have h3 : Real.Gamma (3 * (1 : ℝ)) = 2 := by
      rw [mul_one]
      norm_num [Real.Gamma_ofNat_eq_factorial 2]
    rw [h3, Real.Gamma_one, div_one]
  have h2pow : (2 : ℝ) ^ ((n : ℝ) / 2) = Real.sqrt 2 ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) n,
      ← Real.rpow_mul zero_le_two]
    congr 1
    ring
  have hexp : -((2 * g ^ 2) ^ (1 / (2 * (1 : ℝ)))) = -Real.sqrt 2 * g := by
    rw [mul_one, ← Real.sqrt_eq_rpow, Real.sqrt_mul zero_le_two, Real.sqrt_sq hg0]
    ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hgam_half : Real.Gamma ((n : ℝ) / 2 + 1) = ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) :=
    Real.Gamma_add_one (by positivity)
  have hgam_half1 : Real.Gamma (1 + (n : ℝ) / 2) = ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) := by
    rw [add_comm]
    exact hgam_half
  have hgam_n : Real.Gamma (1 + (n : ℝ) * 1) = (n : ℝ) * Real.Gamma n := by
    rw [mul_one, add_comm]
    exact Real.Gamma_add_one hn_pos.ne'
  have hsqrt_pow : ∀ (k : ℕ) {a : ℝ}, 0 ≤ a → Real.sqrt (a ^ k) = Real.sqrt a ^ k := by
    intro k a ha
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg ha k), ih, pow_succ]
  have hpi_eq : Real.sqrt (Real.pi ^ n) = Real.sqrt Real.pi ^ n := hsqrt_pow n Real.pi_nonneg
  have hpi_ne : Real.sqrt Real.pi ^ n ≠ 0 := by positivity
  have hgh_ne : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgn_ne : Real.Gamma n ≠ 0 := (Real.Gamma_pos_of_pos hn_pos).ne'
  rw [hc, h2pow, hexp, hpi_eq, hgam_half, hgam_half1, hgam_n]
  field_simp [hn_pos.ne', hpi_ne, hgh_ne, hgn_ne]

/-- In dimension `n = 2` with `S = 1` and `\alpha = 0`, expectations of radial observables reduce to
1D integrals against the `\mathrm{Gamma}(2, \sqrt{2})` radial density `2 g e^{-\sqrt{2} g}` on
`(0, \infty)`. -/
theorem multivariateLaplacePDF_dim2_radial_integral (ψ : ℝ → ℝ) :
    ∫ r : EuclideanSpace ℝ (Fin 2),
        ψ (mahalanobisDist (1 : Matrix (Fin 2) (Fin 2) ℝ) r 0) *
          multivariateLaplacePDF (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 r =
      ∫ g in Ioi (0 : ℝ), ψ g * (2 * g * Real.exp (-Real.sqrt 2 * g)) := by
  rw [multivariateLaplacePDF_radial_integral (by norm_num) Matrix.PosDef.one 0 ψ]
  refine setIntegral_congr_fun measurableSet_Ioi fun g _ ↦ ?_
  have hg2 : Real.Gamma ((2 : ℕ) : ℝ) = 1 := by norm_num
  have h2 : Real.sqrt 2 ^ (2 : ℕ) = 2 := Real.sq_sqrt zero_le_two
  rw [hg2, h2]
  simp only [Nat.add_one_sub_one, pow_one, div_one]

/-- Counterexample in dimension `n = 2` to the prose statement in `main.tex:86` that the radial
coordinate `g` has a marginal Laplace distribution: the radial density `2 g e^{-\sqrt{2} g}` on
`(0, \infty)` vanishes at `g = 0`, whereas every non-degenerate univariate Laplace density
`f_{\mathrm{Lap}}(0 \mid \mu, b) = (2b)^{-1} e^{-|\mu|/b}` is strictly positive at `0`. -/
theorem erratum_radial_marginal_not_laplace_dim2 (μ b : ℝ) (hb : 0 < b) :
    (fun g : ℝ ↦ (Real.sqrt 2 ^ 2 / Real.Gamma (2 : ℕ)) * g ^ (2 - 1) *
        Real.exp (-Real.sqrt 2 * g)) 0 ≠
      univariateLaplacePDF μ b 0 := by
  simp only [Nat.add_one_sub_one, pow_one, mul_zero, zero_mul]
  rw [univariateLaplacePDF_def, TauCeti.Probability.laplacePDFReal_of_pos hb]
  exact ne_of_lt (by positivity)

private lemma dim2_marginal_integrand_eq (x y : ℝ) :
    multivariateLaplacePDF (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (WithLp.toLp 2 ![x, y]) =
      Real.pi⁻¹ * Real.exp (-Real.sqrt 2 * Real.sqrt (x ^ 2 + y ^ 2)) := by
  rw [multivariateLaplacePDF_radial_eq, mahalanobisDist_apply, sub_zero,
    ProbabilityTheory.mahalanobisForm_one, Real.sqrt_sq (norm_nonneg _), Matrix.det_one, mul_one]
  have hg2 : Real.Gamma (1 + (2 : ℝ) / 2) = 1 := by
    rw [show (1 + (2 : ℝ) / 2) = 2 by norm_num]
    norm_num [Real.Gamma_ofNat_eq_factorial 1]
  have hg3 : Real.Gamma (1 + (2 : ℝ)) = 2 := by
    rw [show (1 + (2 : ℝ)) = 3 by norm_num]
    norm_num [Real.Gamma_ofNat_eq_factorial 2]
  have hsqrt : Real.sqrt ((2 : ℝ) ^ 2 / Real.pi ^ 2) = 2 / Real.pi := by
    rw [← div_pow, Real.sqrt_sq (by positivity)]
  rw [Nat.cast_ofNat, hg2, hg3, hsqrt, PiLp.norm_eq_of_L2]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  ring

private lemma integrable_exp_neg_sqrt_two_abs :
    Integrable fun y : ℝ ↦ Real.pi⁻¹ * Real.exp (-Real.sqrt 2 * |y|) := by
  have hlap : Integrable (TauCeti.Probability.laplacePDFReal 0 (Real.sqrt 2)⁻¹) :=
    TauCeti.Probability.integrable_laplacePDFReal 0
  have hb : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (by positivity)
  have hconst := hlap.const_mul (2 * (Real.sqrt 2)⁻¹ * Real.pi⁻¹)
  refine hconst.congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.laplacePDFReal_of_pos hb, sub_zero, div_inv_eq_mul, neg_mul]
  have hne : 2 * (Real.sqrt 2)⁻¹ ≠ 0 := by positivity
  field_simp [hne]

private lemma dim2_marginal_continuous :
    Continuous fun x : ℝ ↦
      ∫ y : ℝ, multivariateLaplacePDF (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (WithLp.toLp 2 ![x, y]) := by
  simp_rw [dim2_marginal_integrand_eq]
  refine continuous_of_dominated
    (fun x ↦ (by fun_prop : Continuous fun y : ℝ ↦
      Real.pi⁻¹ * Real.exp (-Real.sqrt 2 * Real.sqrt (x ^ 2 + y ^ 2))).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun y ↦ ?_) integrable_exp_neg_sqrt_two_abs
    (ae_of_all _ fun y ↦ (by fun_prop : Continuous fun x : ℝ ↦
      Real.pi⁻¹ * Real.exp (-Real.sqrt 2 * Real.sqrt (x ^ 2 + y ^ 2))))
  rw [Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hle : |y| ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
  nlinarith [Real.sqrt_nonneg 2]

private lemma dim2_marginal_integrable (x : ℝ) :
    Integrable fun y : ℝ ↦
      multivariateLaplacePDF (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (WithLp.toLp 2 ![x, y]) := by
  simp_rw [dim2_marginal_integrand_eq]
  refine integrable_exp_neg_sqrt_two_abs.mono'
    (by fun_prop : Continuous fun y : ℝ ↦
      Real.pi⁻¹ * Real.exp (-Real.sqrt 2 * Real.sqrt (x ^ 2 + y ^ 2))).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hle : |y| ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
  nlinarith [Real.sqrt_nonneg 2]

private lemma dim2_marginal_differentiableAt_zero :
    DifferentiableAt ℝ (fun x : ℝ ↦
      ∫ y : ℝ, multivariateLaplacePDF (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
        (WithLp.toLp 2 ![x, y])) 0 := by
  simp_rw [dim2_marginal_integrand_eq]
  let F : ℝ → ℝ → ℝ := fun x y ↦ Real.pi⁻¹ * Real.exp (-Real.sqrt 2 * Real.sqrt (x ^ 2 + y ^ 2))
  let F' : ℝ → ℝ → ℝ := fun x y ↦
    Real.pi⁻¹ * (Real.exp (-Real.sqrt 2 * Real.sqrt (x ^ 2 + y ^ 2)) *
      (-Real.sqrt 2 * ((2 * x) / (2 * Real.sqrt (x ^ 2 + y ^ 2)))))
  let bound : ℝ → ℝ := fun y ↦ Real.pi⁻¹ * Real.sqrt 2 * Real.exp (-Real.sqrt 2 * |y|)
  have hbound_int : Integrable bound := by
    refine (integrable_exp_neg_sqrt_two_abs.const_mul (Real.sqrt 2)).congr
      (ae_of_all _ fun y ↦ ?_)
    dsimp only [bound]
    ring
  have hF'0 : F' 0 = 0 := by
    ext y
    simp [F']
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := bound) (s := univ) (x₀ := 0) univ_mem
    (Eventually.of_forall fun x ↦ (by fun_prop : Continuous (F x)).aestronglyMeasurable)
    (by
      refine integrable_exp_neg_sqrt_two_abs.mono'
        (by fun_prop : Continuous (F 0)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      simp [F, Real.sqrt_sq_eq_abs])
    (by rw [hF'0]; exact aestronglyMeasurable_zero)
    ?_ hbound_int ?_
  · exact hderiv.2.differentiableAt
  · have hae : ∀ᵐ y : ℝ ∂volume, y ≠ 0 :=
      ae_iff.mpr (by simp [measure_singleton])
    filter_upwards [hae] with y hy x _
    have hpos : 0 < x ^ 2 + y ^ 2 := by positivity [sq_pos_iff.mpr hy]
    have hsqrt_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hpos
    have hfrac : |x / Real.sqrt (x ^ 2 + y ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hsqrt_pos, div_le_one hsqrt_pos, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
    have hexp_le : Real.exp (-Real.sqrt 2 * Real.sqrt (x ^ 2 + y ^ 2)) ≤
        Real.exp (-Real.sqrt 2 * |y|) := by
      refine Real.exp_le_exp.mpr ?_
      have hle : |y| ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
      nlinarith [Real.sqrt_nonneg 2]
    have h2 : (2 * x) / (2 * Real.sqrt (x ^ 2 + y ^ 2)) = x / Real.sqrt (x ^ 2 + y ^ 2) := by
      ring
    dsimp only [F', bound]
    rw [h2, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_pos (Real.exp_pos _), abs_neg, abs_of_nonneg (Real.sqrt_nonneg 2)]
    calc
      Real.pi⁻¹ * (Real.exp (-Real.sqrt 2 * Real.sqrt (x ^ 2 + y ^ 2)) *
          (Real.sqrt 2 * |x / Real.sqrt (x ^ 2 + y ^ 2)|))
          ≤ Real.pi⁻¹ * (Real.exp (-Real.sqrt 2 * |y|) * (Real.sqrt 2 * 1)) := by
            gcongr
      _ = Real.pi⁻¹ * Real.sqrt 2 * Real.exp (-Real.sqrt 2 * |y|) := by ring
  · have hae : ∀ᵐ y : ℝ ∂volume, y ≠ 0 :=
      ae_iff.mpr (by simp [measure_singleton])
    filter_upwards [hae] with y hy x _
    have hne : x ^ 2 + y ^ 2 ≠ 0 := by positivity [sq_pos_iff.mpr hy]
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + y ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).add_const (y ^ 2))
    have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + y ^ 2))
        ((2 * x) / (2 * Real.sqrt (x ^ 2 + y ^ 2))) x := HasDerivAt.sqrt hsq hne
    exact ((hsqrt.const_mul (-Real.sqrt 2)).exp).const_mul Real.pi⁻¹

private lemma not_differentiableAt_univariateLaplacePDF_zero {σ : ℝ} (hσ : 0 < σ) :
    ¬ DifferentiableAt ℝ (univariateLaplacePDF 0 σ) 0 := by
  rintro hdiff
  have hd := hdiff.hasDerivAt
  have hpos_fun : EqOn (univariateLaplacePDF 0 σ)
      (fun t : ℝ ↦ (2 * σ)⁻¹ * Real.exp (-t / σ)) (Ici 0) := by
    intro t ht
    rw [univariateLaplacePDF_def, TauCeti.Probability.laplacePDFReal_of_pos hσ, sub_zero,
      abs_of_nonneg (mem_Ici.mp ht)]
  have hneg_fun : EqOn (univariateLaplacePDF 0 σ)
      (fun t : ℝ ↦ (2 * σ)⁻¹ * Real.exp (t / σ)) (Iic 0) := by
    intro t ht
    rw [univariateLaplacePDF_def, TauCeti.Probability.laplacePDFReal_of_pos hσ, sub_zero,
      abs_of_nonpos (mem_Iic.mp ht), neg_neg]
  have hd_right : HasDerivWithinAt (univariateLaplacePDF 0 σ) (-(2 * σ ^ 2)⁻¹) (Ici 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (2 * σ)⁻¹ * Real.exp (-t / σ))
        ((2 * σ)⁻¹ * (Real.exp (-0 / σ) * (-1 / σ))) 0 := by
      simpa [neg_div] using
        (((hasDerivAt_id 0).neg.div_const σ).exp).const_mul (2 * σ)⁻¹
    have h2 : (2 * σ)⁻¹ * (Real.exp (-0 / σ) * (-1 / σ)) = -(2 * σ ^ 2)⁻¹ := by
      have hσ0 : σ ≠ 0 := hσ.ne'
      simp only [neg_zero, zero_div, Real.exp_zero]
      field_simp [hσ0]
    rw [h2] at h1
    exact (h1.hasDerivWithinAt).congr hpos_fun (hpos_fun (mem_Ici.mpr le_rfl))
  have hd_left : HasDerivWithinAt (univariateLaplacePDF 0 σ) (2 * σ ^ 2)⁻¹ (Iic 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (2 * σ)⁻¹ * Real.exp (t / σ))
        ((2 * σ)⁻¹ * (Real.exp (0 / σ) * (1 / σ))) 0 :=
      ((((hasDerivAt_id 0).div_const σ).exp).const_mul (2 * σ)⁻¹)
    have h2 : (2 * σ)⁻¹ * (Real.exp (0 / σ) * (1 / σ)) = (2 * σ ^ 2)⁻¹ := by
      have hσ0 : σ ≠ 0 := hσ.ne'
      simp only [zero_div, Real.exp_zero]
      field_simp [hσ0]
    rw [h2] at h1
    exact (h1.hasDerivWithinAt).congr hneg_fun (hneg_fun (mem_Iic.mpr le_rfl))
  have h1 := (uniqueDiffWithinAt_Ici 0).eq_deriv _ hd.hasDerivWithinAt hd_right
  have h2 := (uniqueDiffWithinAt_Iic 0).eq_deriv _ hd.hasDerivWithinAt hd_left
  have hcontra : (0 : ℝ) < (2 * σ ^ 2)⁻¹ := by positivity
  linarith

/-- The 1D coordinate marginal density of the 2D multivariate Laplace distribution is not equal
(even almost everywhere) to any univariate Laplace density (`\eqnlab{multilaplace}`). -/
theorem multivariateLaplace_dim2_marginal_ne_univariateLaplace (μ σ : ℝ) :
    ¬ (fun x : ℝ ↦
        ∫ y : ℝ, multivariateLaplacePDF (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
          (WithLp.toLp 2 ![x, y])) =ᵐ[volume] univariateLaplacePDF μ σ := by
  intro hae
  let marg : ℝ → ℝ := fun x ↦
    ∫ y : ℝ, multivariateLaplacePDF (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (WithLp.toLp 2 ![x, y])
  have hmarg_pos : ∀ x : ℝ, 0 < marg x := by
    intro x
    have hint := dim2_marginal_integrable x
    have hpos : ∀ y : ℝ,
        0 < multivariateLaplacePDF (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
          (WithLp.toLp 2 ![x, y]) := by
      intro y
      rw [dim2_marginal_integrand_eq]
      positivity
    rw [integral_pos_iff_support_of_nonneg (fun y ↦ (hpos y).le) hint]
    have hsupp : Function.support (fun y : ℝ ↦
        multivariateLaplacePDF (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
          (WithLp.toLp 2 ![x, y])) = univ := by
      ext y
      simp [(hpos y).ne']
    rw [hsupp]
    simp
  rcases le_or_gt σ 0 with hσ | hσ
  · have hzero : univariateLaplacePDF μ σ = 0 := by
      ext r
      rw [univariateLaplacePDF_def, TauCeti.Probability.laplacePDFReal_of_nonpos hσ]
      rfl
    have hae0 : marg =ᵐ[volume] 0 := hae.trans (Filter.EventuallyEq.of_eq hzero)
    have heq : marg = 0 := (dim2_marginal_continuous.ae_eq_iff_eq volume continuous_zero).mp hae0
    exact (hmarg_pos 0).ne' (congrFun heq 0)
  · have hcont_lap : Continuous (univariateLaplacePDF μ σ) := by
      have h : univariateLaplacePDF μ σ =
          fun r ↦ (2 * σ)⁻¹ * Real.exp (-|r - μ| / σ) := by
        ext r
        rw [univariateLaplacePDF_def, TauCeti.Probability.laplacePDFReal_of_pos hσ]
      rw [h]
      fun_prop
    have heq : ∀ x : ℝ, marg x = univariateLaplacePDF μ σ x :=
      fun x ↦ congrFun ((dim2_marginal_continuous.ae_eq_iff_eq volume hcont_lap).mp hae) x
    have hμ : μ = 0 := by
      by_contra hne
      have heven : marg (-μ) = marg μ := by
        dsimp only [marg]
        simp_rw [dim2_marginal_integrand_eq, neg_sq]
      have hlt : univariateLaplacePDF μ σ (-μ) < univariateLaplacePDF μ σ μ := by
        simp_rw [univariateLaplacePDF_def, TauCeti.Probability.laplacePDFReal_of_pos hσ]
        rw [sub_self, abs_zero, neg_zero, zero_div, Real.exp_zero]
        refine mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr ?_) (by positivity)
        have hpos_abs : 0 < |-μ - μ| := abs_pos.mpr (by intro h; apply hne; linarith)
        exact div_neg_of_neg_of_pos (neg_neg_of_pos hpos_abs) hσ
      rw [← heq (-μ), ← heq μ, heven] at hlt
      exact lt_irrefl _ hlt
    subst hμ
    have hfun : marg = univariateLaplacePDF 0 σ := funext heq
    have hdiff : DifferentiableAt ℝ (univariateLaplacePDF 0 σ) 0 := by
      rw [← hfun]
      exact dim2_marginal_differentiableAt_zero
    exact not_differentiableAt_univariateLaplacePDF_zero hσ hdiff

end Section1Laplace

end Papers.arxiv_2411_08967

end
