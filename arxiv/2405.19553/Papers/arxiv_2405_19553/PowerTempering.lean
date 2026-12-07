module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, Matheau Santana-Gijzen,
   "Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft
   Decomposition", arXiv:2405.19553, https://arxiv.org/abs/2405.19553. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Kernel.DensityFilter
public import PaperLib.Probability.LogSobolev.Gaussian
public import PaperLib.Probability.LogSobolev.HolleyStroock

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Power Tempering for Gaussian Mixtures: Densities, Sandwich, Ratio, and Component LSI (§3.2.1)

This module formalizes the first part of Section 3.2.1 (`main.tex:731–786`) of Holden Lee &
Matheau Santana-Gijzen (`arXiv:2405.19553v2`), analyzing Sequential Monte Carlo along a
power-tempering schedule `π_i(x) ∝ π(x)^{β_i}` (`0 < β_1 < ⋯ < β_n = 1`) for a mixture of `M`
multivariate Gaussians `π(x) = ∑_{k=1}^M α_k q(x; μ_k, Σ_k)` on `EuclideanSpace ℝ (Fin d)`:

1. **Gaussian power identity & Ge–Lee–Risteski sandwich (`main.tex:758–785`)**:
   - `multivariateGaussianPDFReal_rpow`, `integral_multivariateGaussianPDFReal_rpow`:
     exact identity `q(x; μ_k, Σ_k)^β = C(β, Σ_k) * q(x; μ_k, β⁻¹ • Σ_k)` and integral
     `∫ q(x; μ_k, Σ_k)^β dx = (2π)^{d(1-β)/2} β^{-d/2} |Σ_k|^{(1-β)/2}` for `0 < β` and
     `Σ_k.PosDef`.
   - `temperedMixDensity_le_temperedDensity_and_le`: for `0 < β ≤ 1`, `α_k > 0`, `∑ α_k = 1`, and
     `α_min ≤ α_k`, proves `∑_k α_k q_k(x)^β ≤ π(x)^β ≤ (1 / α_min) ∑_k α_k q_k(x)^β`
     (`main.tex:758–761`, `\eqref{eq: lem 7.3}`).
2. **Density ratio & local log-Sobolev bounds (`Proposition`, Parts 1–2, `main.tex:731–786`)**:
   - `powerTempering_density_ratio_le`: normalized density-ratio bound
     `π_i / π_{i-1} ≤ (1 / α_min) (β_i / β_{i-1})^{d/2} (det_max / det_min)^{(β_i - β_{i-1})/2}`
     (`Assumption \ref{a}(2)`).
   - `powerTemperingCompMeasure`, `powerTempering_comp_lsi`: defines each soft component
     `ν_k^{(i)}` as a tilted Gaussian and proves `LogSobolevInequality` with constant
     `(1 / α_min) * (‖Σ_k‖ / β_i)` via `LogSobolevInequality.tilted` (Holley–Stroock) and
     `logSobolevInequality_multivariateGaussian` (Gross / Bakry–Émery).

The soft mixture decomposition, weight lower bounds, Radon–Nikodym identity, and total-variation
corollary (`Proposition`, Part 3 & `Corollary`, `main.tex:788–815`) are formalized in
`Papers.arxiv_2405_19553.PowerTemperingTV`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Set Matrix
open PaperLib.ProbabilityTheory (integrable_multivariateGaussianPDFReal
  integral_multivariateGaussianPDFReal_eq_one multivariateGaussianPDFReal_le_const)
open TauCeti.Probability (multivariateGaussianPDFReal multivariateGaussianPDF
  multivariateGaussianPDFReal_def multivariateGaussianPDF_def multivariateGaussianPDFReal_pos
  multivariateGaussianPDFReal_nonneg measurable_multivariateGaussianPDFReal
  measurable_multivariateGaussianPDF multivariateGaussian_eq_withDensity)
open scoped ENNReal NNReal BigOperators RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2405_19553

/-! ### 1. Gaussian Power Identity and Tempered Mixture Sandwich -/

section GaussianPowerAndSandwich

lemma nonempty_fin_of_sum_eq_one {M : ℕ} {α : Fin M → ℝ} (hsum : ∑ k : Fin M, α k = 1) :
    Nonempty (Fin M) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : ∑ k : Fin M, α k = 0 := by simp
  linarith

/-- Scaling factor `(2π)^{d(1-β)/2} β^{-d/2} (det Σ)^{(1-β)/2}` appearing in
`∫ q(x; μ, Σ)^β dx` (`main.tex:763`). -/
def gaussianPowerNorm (d : ℕ) (β detS : ℝ) : ℝ :=
  (2 * Real.pi) ^ ((d : ℝ) * (1 - β) / 2) * β ^ (-(d : ℝ) / 2) * detS ^ ((1 - β) / 2)

lemma gaussianPowerNorm_pos (d : ℕ) {β detS : ℝ} (hβ : 0 < β) (hdet : 0 < detS) :
    0 < gaussianPowerNorm d β detS := by
  unfold gaussianPowerNorm
  positivity

/-- Exact pointwise identity `q(x; m, S)^β = gaussianPowerNorm d β S.det * q(x; m, β⁻¹ • S)`
for `0 < β` and positive-definite covariance `S` (`main.tex:763, 785`). -/
theorem multivariateGaussianPDFReal_rpow {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {β : ℝ} (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianPDFReal m S x ^ β =
      gaussianPowerNorm d β S.det * multivariateGaussianPDFReal m (β⁻¹ • S) x := by
  have hdet : 0 < S.det := hS.det_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hinv_smul : (β⁻¹ • S)⁻¹ = β • S⁻¹ := by
    have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hdet.ne'
    simpa [Units.smul_def] using Matrix.inv_smul' S (Units.mk0 β⁻¹ (inv_ne_zero hβ.ne')) hu
  have hdet_smul : (β⁻¹ • S).det = β ^ (-(d : ℝ)) * S.det := by
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, ← Real.rpow_natCast β d,
      ← Real.rpow_neg hβ.le]
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
  dsimp only
  rw [Fintype.card_fin, Real.mul_rpow (mul_nonneg (rpow_nonneg h2pi.le _) (rpow_nonneg hdet.le _))
    (exp_nonneg _), Real.mul_rpow (rpow_nonneg h2pi.le _) (rpow_nonneg hdet.le _),
    ← Real.rpow_mul h2pi.le, ← Real.rpow_mul hdet.le, ← Real.exp_mul,
    hdet_smul, hinv_smul, map_smul, LinearMap.smul_apply, inner_smul_right,
    Real.mul_rpow (rpow_nonneg hβ.le _) hdet.le, ← Real.rpow_mul hβ.le]
  unfold gaussianPowerNorm
  have hexp_eq : -⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2 * β =
      -(β * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) / 2 := by ring
  have hp1 : (2 * Real.pi) ^ (-(d : ℝ) / 2 * β) =
      (2 * Real.pi) ^ ((d : ℝ) * (1 - β) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_add h2pi]; congr 1; ring
  have hp2 : S.det ^ (-(1 : ℝ) / 2 * β) =
      S.det ^ ((1 - β) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_add hdet]; congr 1; ring
  have hb_eq : -(d : ℝ) * (-(1 : ℝ) / 2) = (d : ℝ) / 2 := by ring
  have hb_inv : β ^ (-(d : ℝ) / 2) * β ^ ((d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hβ]
    have h0 : -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 := by ring
    rw [h0, Real.rpow_zero]
  rw [hexp_eq, hp1, hp2, hb_eq]
  calc ((2 * Real.pi) ^ ((d : ℝ) * (1 - β) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
        (S.det ^ ((1 - β) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
        exp (-(β * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) / 2)
      = ((2 * Real.pi) ^ ((d : ℝ) * (1 - β) / 2) * S.det ^ ((1 - β) / 2)) * 1 *
          ((2 * Real.pi) ^ (-(d : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
            exp (-(β * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) / 2)) := by ring
    _ = ((2 * Real.pi) ^ ((d : ℝ) * (1 - β) / 2) * S.det ^ ((1 - β) / 2)) *
          (β ^ (-(d : ℝ) / 2) * β ^ ((d : ℝ) / 2)) *
          ((2 * Real.pi) ^ (-(d : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
            exp (-(β * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) / 2)) := by rw [hb_inv]
    _ = _ := by ring

lemma integrable_multivariateGaussianPDFReal_rpow {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x ↦ multivariateGaussianPDFReal m S x ^ β) volume := by
  have hpt : (fun x ↦ multivariateGaussianPDFReal m S x ^ β) =
      fun x ↦ gaussianPowerNorm d β S.det * multivariateGaussianPDFReal m (β⁻¹ • S) x :=
    funext (multivariateGaussianPDFReal_rpow m hS hβ)
  rw [hpt]
  exact (integrable_multivariateGaussianPDFReal m (hS.smul (inv_pos.mpr hβ))).const_mul _

/-- Exact Lebesgue integral of `q(x; m, S)^β` (`main.tex:763`):
`∫ q(x; m, S)^β dx = (2π)^{d(1-β)/2} β^{-d/2} |S|^{(1-β)/2}`. -/
theorem integral_multivariateGaussianPDFReal_rpow {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {β : ℝ} (hβ : 0 < β) :
    ∫ x, multivariateGaussianPDFReal m S x ^ β ∂volume = gaussianPowerNorm d β S.det := by
  simp_rw [multivariateGaussianPDFReal_rpow m hS hβ]
  rw [integral_const_mul,
    integral_multivariateGaussianPDFReal_eq_one m (hS.smul (inv_pos.mpr hβ)), mul_one]

/-- Target Gaussian mixture density `π(x) = ∑_k α_k q(x; μ_k, Σ_k)` (`main.tex:733`). -/
def gaussianMixturePDF {d M : ℕ} (α : Fin M → ℝ) (m : Fin M → EuclideanSpace ℝ (Fin d))
    (S : Fin M → Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin M, α k * multivariateGaussianPDFReal (m k) (S k) x

/-- Unnormalized power-tempered mixture density `\tilde π_i(x) = π(x)^β` (`main.tex:735`). -/
def temperedDensity {d M : ℕ} (α : Fin M → ℝ) (m : Fin M → EuclideanSpace ℝ (Fin d))
    (S : Fin M → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussianMixturePDF α m S x ^ β

lemma temperedDensity_def {d M : ℕ} (α : Fin M → ℝ) (m : Fin M → EuclideanSpace ℝ (Fin d))
    (S : Fin M → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    temperedDensity α m S β = fun x ↦ gaussianMixturePDF α m S x ^ β := by
  ext x; rw [temperedDensity]

@[simp]
lemma temperedDensity_apply {d M : ℕ} (α : Fin M → ℝ) (m : Fin M → EuclideanSpace ℝ (Fin d))
    (S : Fin M → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    temperedDensity α m S β x = gaussianMixturePDF α m S x ^ β := by
  rw [temperedDensity]

/-- Auxiliary sum-of-powers density `\tilde π_{mix,i}(x) = ∑_k α_k q_k(x)^β` (`main.tex:772`). -/
def temperedMixDensity {d M : ℕ} (α : Fin M → ℝ) (m : Fin M → EuclideanSpace ℝ (Fin d))
    (S : Fin M → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin M, α k * (multivariateGaussianPDFReal (m k) (S k) x ^ β)

@[simp]
lemma temperedMixDensity_def {d M : ℕ} (α : Fin M → ℝ) (m : Fin M → EuclideanSpace ℝ (Fin d))
    (S : Fin M → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    temperedMixDensity α m S β x =
      ∑ k : Fin M, α k * (multivariateGaussianPDFReal (m k) (S k) x ^ β) := by
  rw [temperedMixDensity]

@[fun_prop]
lemma measurable_gaussianMixturePDF {d M : ℕ} (α : Fin M → ℝ)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) (S : Fin M → Matrix (Fin d) (Fin d) ℝ) :
    Measurable (gaussianMixturePDF α m S) :=
  Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul (measurable_multivariateGaussianPDFReal (m k) (S k))

@[fun_prop]
lemma measurable_temperedDensity {d M : ℕ} (α : Fin M → ℝ)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) (S : Fin M → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    Measurable (temperedDensity α m S β) :=
  (measurable_gaussianMixturePDF α m S).pow_const β

@[fun_prop]
lemma measurable_temperedMixDensity {d M : ℕ} (α : Fin M → ℝ)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) (S : Fin M → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    Measurable (temperedMixDensity α m S β) :=
  Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul ((measurable_multivariateGaussianPDFReal (m k) (S k)).pow_const β)

/-- Scalar subadditivity `(a + b)^β ≤ a^β + b^β` for `a, b ≥ 0` and `0 < β ≤ 1`. -/
private lemma add_rpow_le_rpow_add {a b β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) : (a + b) ^ β ≤ a ^ β + b ^ β := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    rw [ha0, hb0, add_zero, Real.zero_rpow hβ0.ne', add_zero]
  · have h1 : a / (a + b) ≤ (a / (a + b)) ^ β :=
      Real.self_le_rpow_of_le_one (div_nonneg ha hpos.le) ((div_le_one hpos).mpr (by linarith)) hβ1
    have h2 : b / (a + b) ≤ (b / (a + b)) ^ β :=
      Real.self_le_rpow_of_le_one (div_nonneg hb hpos.le) ((div_le_one hpos).mpr (by linarith)) hβ1
    have hsum : 1 ≤ (a ^ β + b ^ β) / (a + b) ^ β := by
      calc (1 : ℝ) = a / (a + b) + b / (a + b) := by field_simp [hpos.ne']
        _ ≤ (a / (a + b)) ^ β + (b / (a + b)) ^ β := add_le_add h1 h2
        _ = (a ^ β + b ^ β) / (a + b) ^ β := by
          rw [Real.div_rpow ha hpos.le, Real.div_rpow hb hpos.le, add_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hpos β)).mp hsum |>.trans_eq' (one_mul _)

private lemma finset_sum_rpow_le {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (∑ i ∈ s, f i) ^ β ≤ ∑ i ∈ s, f i ^ β := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hβ0.ne']
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (add_rpow_le_rpow_add hfa hfs hβ0 hβ1).trans
      (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- **Ge–Lee–Risteski Sandwich (`\eqref{eq: lem 7.3}`, `main.tex:758–761, 773–775`)**:
for any convex combination of Gaussian densities (`α_k > 0`, `∑_k α_k = 1`, `0 < α_min ≤ α_k`) and
inverse temperature `0 < β ≤ 1`,
`temperedMixDensity α m S β x ≤ temperedDensity α m S β x ≤ (1 / α_min) * temperedMixDensity`. -/
theorem temperedMixDensity_le_temperedDensity_and_le {d M : ℕ} {α : Fin M → ℝ}
    (hα_pos : ∀ k, 0 < α k) (hα_sum : ∑ k : Fin M, α k = 1)
    {α_min : ℝ} (hα_min_pos : 0 < α_min) (hα_min : ∀ k, α_min ≤ α k)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) (S : Fin M → Matrix (Fin d) (Fin d) ℝ)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    temperedMixDensity α m S β x ≤ temperedDensity α m S β x ∧
      temperedDensity α m S β x ≤ (1 / α_min) * temperedMixDensity α m S β x := by
  have hconc : ConcaveOn ℝ (Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ β) :=
    Real.concaveOn_rpow hβ0.le hβ1
  have hq_nn : ∀ k, 0 ≤ multivariateGaussianPDFReal (m k) (S k) x :=
    fun k ↦ multivariateGaussianPDFReal_nonneg (m k) (S k) x
  constructor
  · unfold temperedMixDensity temperedDensity gaussianMixturePDF
    exact hconc.le_map_sum (fun k _ ↦ (hα_pos k).le) hα_sum (fun k _ ↦ hq_nn k)
  · have hne : Nonempty (Fin M) := nonempty_fin_of_sum_eq_one hα_sum
    have hα_le_one : ∀ k, α k ≤ 1 := fun k ↦ by
      rw [← hα_sum]
      exact Finset.single_le_sum (fun j _ ↦ (hα_pos j).le) (Finset.mem_univ k)
    have hα_min_le_one : α_min ≤ 1 := (hα_min hne.some).trans (hα_le_one hne.some)
    unfold temperedDensity temperedMixDensity gaussianMixturePDF
    calc (∑ k : Fin M, α k * multivariateGaussianPDFReal (m k) (S k) x) ^ β
        ≤ ∑ k : Fin M, (α k * multivariateGaussianPDFReal (m k) (S k) x) ^ β :=
          finset_sum_rpow_le Finset.univ (fun k _ ↦ mul_nonneg (hα_pos k).le (hq_nn k)) hβ0 hβ1
      _ ≤ ∑ k : Fin M, (1 / α_min) * (α k * multivariateGaussianPDFReal (m k) (S k) x ^ β) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [Real.mul_rpow (hα_pos k).le (hq_nn k), ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (hq_nn k) β)
          have hpow1 : α k ^ β = α k * (α k) ^ (β - 1) := by
            have h1 := (Real.rpow_add (hα_pos k) 1 (β - 1)).symm
            rw [Real.rpow_one] at h1
            exact (congrArg (α k ^ ·) (show β = 1 + (β - 1) by ring)).trans h1.symm
          have hpow2 : (α k) ^ (β - 1) ≤ α_min ^ (β - 1) :=
            Real.rpow_le_rpow_of_nonpos hα_min_pos (hα_min k) (by linarith)
          have hpow3 : α_min ^ (β - 1) ≤ α_min ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hα_min_pos hα_min_le_one (by linarith)
          rw [hpow1, Real.rpow_neg_one α_min] at *
          calc α k * α k ^ (β - 1) ≤ α k * α_min⁻¹ :=
                mul_le_mul_of_nonneg_left (hpow2.trans hpow3) (hα_pos k).le
            _ = 1 / α_min * α k := by ring
      _ = (1 / α_min) * ∑ k : Fin M, α k * multivariateGaussianPDFReal (m k) (S k) x ^ β :=
          (Finset.mul_sum _ _ _).symm

lemma temperedMixDensity_pos {d M : ℕ} {α : Fin M → ℝ}
    (hα_pos : ∀ k, 0 < α k) (hα_sum : ∑ k : Fin M, α k = 1)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) {S : Fin M → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ k, (S k).PosDef) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < temperedMixDensity α m S β x := by
  have : Nonempty (Fin M) := nonempty_fin_of_sum_eq_one hα_sum
  exact Finset.sum_pos (fun k _ ↦ mul_pos (hα_pos k)
    (Real.rpow_pos_of_pos (multivariateGaussianPDFReal_pos (hS k).det_pos (m k) x) β))
    Finset.univ_nonempty

lemma temperedDensity_pos {d M : ℕ} {α : Fin M → ℝ}
    (hα_pos : ∀ k, 0 < α k) (hα_sum : ∑ k : Fin M, α k = 1)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) {S : Fin M → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ k, (S k).PosDef) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < temperedDensity α m S β x := by
  have : Nonempty (Fin M) := nonempty_fin_of_sum_eq_one hα_sum
  exact Real.rpow_pos_of_pos (Finset.sum_pos (fun k _ ↦ mul_pos (hα_pos k)
    (multivariateGaussianPDFReal_pos (hS k).det_pos (m k) x)) Finset.univ_nonempty) β

lemma integrable_temperedMixDensity {d M : ℕ} (α : Fin M → ℝ)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) {S : Fin M → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ k, (S k).PosDef) {β : ℝ} (hβ : 0 < β) :
    Integrable (temperedMixDensity α m S β) volume :=
  integrable_finsetSum Finset.univ fun k _ ↦
    (integrable_multivariateGaussianPDFReal_rpow (m k) (hS k) hβ).const_mul (α k)

lemma integrable_temperedDensity {d M : ℕ} {α : Fin M → ℝ}
    (hα_pos : ∀ k, 0 < α k) (hα_sum : ∑ k : Fin M, α k = 1)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) {S : Fin M → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ k, (S k).PosDef) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    Integrable (temperedDensity α m S β) volume := by
  have : Nonempty (Fin M) := nonempty_fin_of_sum_eq_one hα_sum
  obtain ⟨kmin, _, hkmin⟩ := Finset.exists_min_image Finset.univ α Finset.univ_nonempty
  refine (((integrable_temperedMixDensity α m hS hβ0).const_mul (1 / α kmin)).mono'
    (measurable_temperedDensity α m S β).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_))
  rw [Real.norm_of_nonneg (temperedDensity_pos hα_pos hα_sum m hS β x).le]
  exact (temperedMixDensity_le_temperedDensity_and_le hα_pos hα_sum (hα_pos kmin)
    (fun k ↦ hkmin k (Finset.mem_univ k)) m S hβ0 hβ1 x).2

lemma integral_temperedDensity_pos {d M : ℕ} {α : Fin M → ℝ}
    (hα_pos : ∀ k, 0 < α k) (hα_sum : ∑ k : Fin M, α k = 1)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) {S : Fin M → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ k, (S k).PosDef) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    0 < ∫ x, temperedDensity α m S β x ∂volume := by
  have : Nonempty (Fin M) := nonempty_fin_of_sum_eq_one hα_sum
  obtain ⟨kmin, _, hkmin⟩ := Finset.exists_min_image Finset.univ α Finset.univ_nonempty
  have hle : ∫ x, temperedMixDensity α m S β x ∂volume ≤
      ∫ x, temperedDensity α m S β x ∂volume :=
    integral_mono (integrable_temperedMixDensity α m hS hβ0)
      (integrable_temperedDensity hα_pos hα_sum m hS hβ0 hβ1) fun x ↦
      (temperedMixDensity_le_temperedDensity_and_le hα_pos hα_sum (hα_pos kmin)
        (fun k ↦ hkmin k (Finset.mem_univ k)) m S hβ0 hβ1 x).1
  have hpos_mix : 0 < ∫ x, temperedMixDensity α m S β x ∂volume := by
    unfold temperedMixDensity
    rw [integral_finsetSum Finset.univ fun k _ ↦
      (integrable_multivariateGaussianPDFReal_rpow (m k) (hS k) hβ0).const_mul (α k)]
    refine Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty
    rw [integral_const_mul, integral_multivariateGaussianPDFReal_rpow (m k) (hS k) hβ0]
    exact mul_pos (hα_pos k) (gaussianPowerNorm_pos d hβ0 (hS k).det_pos)
  exact hpos_mix.trans_le hle

end GaussianPowerAndSandwich

/-! ### 2. Power Tempering `Proposition` (`main.tex:731–795`) -/

section PowerTemperingProposition

/-- Normalized power-tempered density `π_i(x) = \tilde π_i(x) / ∫ \tilde π_i` (`main.tex:735`). -/
def powerTemperingPDF {d M : ℕ} (α : Fin M → ℝ) (m : Fin M → EuclideanSpace ℝ (Fin d))
    (S : Fin M → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  temperedDensity α m S β x / ∫ y, temperedDensity α m S β y ∂volume

@[simp]
lemma powerTemperingPDF_def {d M : ℕ} (α : Fin M → ℝ) (m : Fin M → EuclideanSpace ℝ (Fin d))
    (S : Fin M → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    powerTemperingPDF α m S β x =
      temperedDensity α m S β x / ∫ y, temperedDensity α m S β y ∂volume := by
  rw [powerTemperingPDF]

@[fun_prop]
lemma measurable_powerTemperingPDF {d M : ℕ} (α : Fin M → ℝ)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) (S : Fin M → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    Measurable (powerTemperingPDF α m S β) :=
  (measurable_temperedDensity α m S β).div_const _

/-- Normalized power-tempered probability measure `π_i = lebesgueDensityMeasure (\tilde π_i)`. -/
def powerTemperingMeasure {d M : ℕ} (α : Fin M → ℝ) (m : Fin M → EuclideanSpace ℝ (Fin d))
    (S : Fin M → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (powerTemperingPDF α m S β x)

lemma powerTemperingMeasure_def {d M : ℕ} (α : Fin M → ℝ) (m : Fin M → EuclideanSpace ℝ (Fin d))
    (S : Fin M → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    powerTemperingMeasure α m S β =
      volume.withDensity fun x ↦ ENNReal.ofReal (powerTemperingPDF α m S β x) := by
  rw [powerTemperingMeasure]

/-- Log-tilt potential `V_β(x) = log (\tilde π_i(x) / \tilde π_{mix,i}(x))` realizing each
power-tempering soft component `ν_k^{(i)}` as `(N(μ_k, β⁻¹ • Σ_k)).tilted V_β` (`main.tex:777`). -/
def powerTemperingTilt {d M : ℕ} (α : Fin M → ℝ) (m : Fin M → EuclideanSpace ℝ (Fin d))
    (S : Fin M → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (temperedDensity α m S β x / temperedMixDensity α m S β x)

lemma powerTemperingTilt_def {d M : ℕ} (α : Fin M → ℝ) (m : Fin M → EuclideanSpace ℝ (Fin d))
    (S : Fin M → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    powerTemperingTilt α m S β x =
      Real.log (temperedDensity α m S β x / temperedMixDensity α m S β x) := by
  rw [powerTemperingTilt]

@[fun_prop]
lemma measurable_powerTemperingTilt {d M : ℕ} (α : Fin M → ℝ)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) (S : Fin M → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    Measurable (powerTemperingTilt α m S β) :=
  ((measurable_temperedDensity α m S β).div (measurable_temperedMixDensity α m S β)).log

/-- Unnormalized soft component density `\tilde ν_k^{(i)}(x) = (\tilde π_i(x) / \tilde π_{mix,i}(x))
* q_k(x)^β` (`main.tex:741, 777`). -/
def powerTemperingCompUnnorm {d M : ℕ} (α : Fin M → ℝ) (m : Fin M → EuclideanSpace ℝ (Fin d))
    (S : Fin M → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (k : Fin M)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (temperedDensity α m S β x / temperedMixDensity α m S β x) *
    multivariateGaussianPDFReal (m k) (S k) x ^ β

@[simp]
lemma powerTemperingCompUnnorm_def {d M : ℕ} (α : Fin M → ℝ)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) (S : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (β : ℝ) (k : Fin M) (x : EuclideanSpace ℝ (Fin d)) :
    powerTemperingCompUnnorm α m S β k x =
      (temperedDensity α m S β x / temperedMixDensity α m S β x) *
        multivariateGaussianPDFReal (m k) (S k) x ^ β := by
  rw [powerTemperingCompUnnorm]

@[fun_prop]
lemma measurable_powerTemperingCompUnnorm {d M : ℕ} (α : Fin M → ℝ)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) (S : Fin M → Matrix (Fin d) (Fin d) ℝ) (β : ℝ)
    (k : Fin M) : Measurable (powerTemperingCompUnnorm α m S β k) :=
  ((measurable_temperedDensity α m S β).div (measurable_temperedMixDensity α m S β)).mul
    ((measurable_multivariateGaussianPDFReal (m k) (S k)).pow_const β)

lemma integrable_powerTemperingCompUnnorm {d M : ℕ} {α : Fin M → ℝ}
    (hα_pos : ∀ j, 0 < α j) (hα_sum : ∑ j : Fin M, α j = 1)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) {S : Fin M → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ j, (S j).PosDef) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (k : Fin M) :
    Integrable (powerTemperingCompUnnorm α m S β k) volume := by
  have : Nonempty (Fin M) := nonempty_fin_of_sum_eq_one hα_sum
  obtain ⟨kmin, _, hkmin⟩ := Finset.exists_min_image Finset.univ α Finset.univ_nonempty
  refine (((integrable_multivariateGaussianPDFReal_rpow (m k) (hS k) hβ0).const_mul
    (1 / α kmin)).mono' (measurable_powerTemperingCompUnnorm α m S β k).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_))
  have htm_pos := temperedMixDensity_pos hα_pos hα_sum m hS β x
  have htd_pos := temperedDensity_pos hα_pos hα_sum m hS β x
  have hsand := temperedMixDensity_le_temperedDensity_and_le hα_pos hα_sum (hα_pos kmin)
    (fun j ↦ hkmin j (Finset.mem_univ j)) m S hβ0 hβ1 x
  unfold powerTemperingCompUnnorm
  rw [Real.norm_of_nonneg (mul_nonneg (div_pos htd_pos htm_pos).le
    (rpow_nonneg (multivariateGaussianPDFReal_nonneg (m k) (S k) x) β))]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ htm_pos).mpr hsand.2)
    (rpow_nonneg (multivariateGaussianPDFReal_nonneg (m k) (S k) x) β)

/-- Normalized soft component measure `ν_k^{(i)}` (`main.tex:741`), defined directly as the
exponentially tilted Gaussian `(multivariateGaussian (m k) (β⁻¹ • S k)).tilted V_β`. -/
def powerTemperingCompMeasure {d M : ℕ} (α : Fin M → ℝ) (m : Fin M → EuclideanSpace ℝ (Fin d))
    (S : Fin M → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (k : Fin M) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (multivariateGaussian (m k) (β⁻¹ • S k)).tilted (powerTemperingTilt α m S β)

lemma powerTemperingCompMeasure_def {d M : ℕ} (α : Fin M → ℝ)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) (S : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (β : ℝ) (k : Fin M) :
    powerTemperingCompMeasure α m S β k =
      (multivariateGaussian (m k) (β⁻¹ • S k)).tilted (powerTemperingTilt α m S β) := by
  rw [powerTemperingCompMeasure]

/-- Normalized soft mixture weights `w_k^{(i)} = α_k ∫ \tilde ν_k^{(i)} / ∫ \tilde π_i`
(`main.tex:790`). -/
def powerTemperingWeight {d M : ℕ} (α : Fin M → ℝ) (m : Fin M → EuclideanSpace ℝ (Fin d))
    (S : Fin M → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (k : Fin M) : ℝ :=
  (α k * ∫ x, powerTemperingCompUnnorm α m S β k x ∂volume) /
    ∫ x, temperedDensity α m S β x ∂volume

@[simp]
lemma powerTemperingWeight_def {d M : ℕ} (α : Fin M → ℝ) (m : Fin M → EuclideanSpace ℝ (Fin d))
    (S : Fin M → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (k : Fin M) :
    powerTemperingWeight α m S β k =
      (α k * ∫ x, powerTemperingCompUnnorm α m S β k x ∂volume) /
        ∫ x, temperedDensity α m S β x ∂volume := by
  rw [powerTemperingWeight]

/-- **Power Tempering Density Ratio Bound (`Proposition`, Part 1, `main.tex:738–770`)**:
for `0 < β_prev ≤ β_curr ≤ 1`, `α_min ≤ α_k`, and `det_min ≤ det(Σ_k) ≤ det_max`, the normalized
power-tempered densities satisfy
`π_curr / π_prev ≤ (1 / α_min) * (β_curr / β_prev)^{d/2} *`
`(det_max / det_min)^{(β_curr - β_prev)/2}`. -/
theorem powerTempering_density_ratio_le {d M : ℕ} {α : Fin M → ℝ}
    (hα_pos : ∀ k, 0 < α k) (hα_sum : ∑ k : Fin M, α k = 1)
    {α_min : ℝ} (hα_min_pos : 0 < α_min) (hα_min : ∀ k, α_min ≤ α k)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) {S : Fin M → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ k, (S k).PosDef)
    {det_min det_max : ℝ} (hdet_min_pos : 0 < det_min)
    (hdet_min : ∀ k, det_min ≤ (S k).det) (hdet_max : ∀ k, (S k).det ≤ det_max)
    {β_prev β_curr : ℝ} (hβ_prev : 0 < β_prev) (hβ_le : β_prev ≤ β_curr) (hβ_curr1 : β_curr ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    powerTemperingPDF α m S β_curr x / powerTemperingPDF α m S β_prev x ≤
      (1 / α_min) * (β_curr / β_prev) ^ ((d : ℝ) / 2) *
        (det_max / det_min) ^ ((β_curr - β_prev) / 2) := by
  have hβ_curr : 0 < β_curr := hβ_prev.trans_le hβ_le
  have hΔ : 0 ≤ β_curr - β_prev := sub_nonneg.mpr hβ_le
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hne : Nonempty (Fin M) := nonempty_fin_of_sum_eq_one hα_sum
  have hdet_max_pos : 0 < det_max := hdet_min_pos.trans_le
    ((hdet_min hne.some).trans (hdet_max hne.some))
  have hπ_pos : 0 < gaussianMixturePDF α m S x :=
    Finset.sum_pos (fun k _ ↦ mul_pos (hα_pos k)
      (multivariateGaussianPDFReal_pos (hS k).det_pos (m k) x)) Finset.univ_nonempty
  have hπ_ub : gaussianMixturePDF α m S x ≤
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * det_min ^ (-(1 : ℝ) / 2) := by
    calc gaussianMixturePDF α m S x
        ≤ ∑ k : Fin M, α k * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * det_min ^ (-(1 : ℝ) / 2)) := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hα_pos k).le
          have h1 := multivariateGaussianPDFReal_le_const (hS k) (m k) x
          rw [Fintype.card_fin] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hdet_min_pos (hdet_min k) (by norm_num))
            (Real.rpow_nonneg h2pi.le _))
      _ = (∑ k : Fin M, α k) * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * det_min ^ (-(1 : ℝ) / 2)) :=
          (Finset.sum_mul _ _ _).symm
      _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * det_min ^ (-(1 : ℝ) / 2) := by rw [hα_sum, one_mul]
  let Z_prev := ∫ y, temperedDensity α m S β_prev y ∂volume
  let Z_curr := ∫ y, temperedDensity α m S β_curr y ∂volume
  have hZ_prev_pos : 0 < Z_prev :=
    integral_temperedDensity_pos hα_pos hα_sum m hS hβ_prev (hβ_le.trans hβ_curr1)
  have hZ_curr_pos : 0 < Z_curr :=
    integral_temperedDensity_pos hα_pos hα_sum m hS hβ_curr hβ_curr1
  have hZ_prev_ub : Z_prev ≤
      (1 / α_min) * ∑ k : Fin M, α k * gaussianPowerNorm d β_prev (S k).det := by
    calc Z_prev ≤ ∫ y, (1 / α_min) * temperedMixDensity α m S β_prev y ∂volume :=
          integral_mono (integrable_temperedDensity hα_pos hα_sum m hS hβ_prev
            (hβ_le.trans hβ_curr1))
            ((integrable_temperedMixDensity α m hS hβ_prev).const_mul _) fun y ↦
            (temperedMixDensity_le_temperedDensity_and_le hα_pos hα_sum hα_min_pos hα_min m S
              hβ_prev (hβ_le.trans hβ_curr1) y).2
      _ = (1 / α_min) * ∫ y, temperedMixDensity α m S β_prev y ∂volume := integral_const_mul _ _
      _ = (1 / α_min) * ∑ k : Fin M, α k * gaussianPowerNorm d β_prev (S k).det := by
          congr 1; unfold temperedMixDensity
          rw [integral_finsetSum Finset.univ fun k _ ↦
            (integrable_multivariateGaussianPDFReal_rpow (m k) (hS k) hβ_prev).const_mul (α k)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_const_mul, integral_multivariateGaussianPDFReal_rpow (m k) (hS k) hβ_prev]
  have hZ_curr_lb : ∑ k : Fin M, α k * gaussianPowerNorm d β_curr (S k).det ≤ Z_curr := by
    calc ∑ k : Fin M, α k * gaussianPowerNorm d β_curr (S k).det
        = ∫ y, temperedMixDensity α m S β_curr y ∂volume := by
          unfold temperedMixDensity
          rw [integral_finsetSum Finset.univ fun k _ ↦
            (integrable_multivariateGaussianPDFReal_rpow (m k) (hS k) hβ_curr).const_mul (α k)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_const_mul, integral_multivariateGaussianPDFReal_rpow (m k) (hS k) hβ_curr]
      _ ≤ Z_curr :=
          integral_mono (integrable_temperedMixDensity α m hS hβ_curr)
            (integrable_temperedDensity hα_pos hα_sum m hS hβ_curr hβ_curr1) fun y ↦
            (temperedMixDensity_le_temperedDensity_and_le hα_pos hα_sum hα_min_pos hα_min m S
              hβ_curr hβ_curr1 y).1
  let R_const := (β_curr / β_prev) ^ ((d : ℝ) / 2) *
      (2 * Real.pi) ^ ((d : ℝ) * (β_curr - β_prev) / 2) * det_max ^ ((β_curr - β_prev) / 2)
  have hcomp_ratio : ∀ k, gaussianPowerNorm d β_prev (S k).det ≤
      R_const * gaussianPowerNorm d β_curr (S k).det := fun k ↦ by
    have hdetk : 0 < (S k).det := (hS k).det_pos
    unfold gaussianPowerNorm
    have h2pi_split : (2 * Real.pi) ^ ((d : ℝ) * (1 - β_prev) / 2) =
        (2 * Real.pi) ^ ((d : ℝ) * (β_curr - β_prev) / 2) *
          (2 * Real.pi) ^ ((d : ℝ) * (1 - β_curr) / 2) := by
      rw [← Real.rpow_add h2pi]; congr 1; ring
    have hβ_split : β_prev ^ (-(d : ℝ) / 2) =
        (β_curr / β_prev) ^ ((d : ℝ) / 2) * β_curr ^ (-(d : ℝ) / 2) := by
      have h1 : β_prev ^ (-(d : ℝ) / 2) = (β_prev ^ ((d : ℝ) / 2))⁻¹ := by
        rw [← Real.rpow_neg hβ_prev.le]; congr 1; ring
      have h2 : β_curr ^ ((d : ℝ) / 2) * β_curr ^ (-(d : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hβ_curr]
        have h0 : (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 := by ring
        rw [h0, Real.rpow_zero]
      calc β_prev ^ (-(d : ℝ) / 2)
          = (β_prev ^ ((d : ℝ) / 2))⁻¹ * 1 := by rw [h1, mul_one]
        _ = (β_prev ^ ((d : ℝ) / 2))⁻¹ *
              (β_curr ^ ((d : ℝ) / 2) * β_curr ^ (-(d : ℝ) / 2)) := by rw [h2]
        _ = (β_curr ^ ((d : ℝ) / 2) / β_prev ^ ((d : ℝ) / 2)) *
              β_curr ^ (-(d : ℝ) / 2) := by ring
        _ = (β_curr / β_prev) ^ ((d : ℝ) / 2) * β_curr ^ (-(d : ℝ) / 2) := by
            rw [Real.div_rpow hβ_curr.le hβ_prev.le]
    have hdet_split : (S k).det ^ ((1 - β_prev) / 2) ≤
        det_max ^ ((β_curr - β_prev) / 2) * (S k).det ^ ((1 - β_curr) / 2) := by
      have heq : (S k).det ^ ((1 - β_prev) / 2) =
          (S k).det ^ ((β_curr - β_prev) / 2) * (S k).det ^ ((1 - β_curr) / 2) := by
        rw [← Real.rpow_add hdetk]; congr 1; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hdetk.le (hdet_max k) (div_nonneg hΔ zero_le_two))
        (Real.rpow_nonneg hdetk.le _)
    rw [h2pi_split, hβ_split]
    calc ((2 * Real.pi) ^ ((d : ℝ) * (β_curr - β_prev) / 2) *
          (2 * Real.pi) ^ ((d : ℝ) * (1 - β_curr) / 2)) *
          ((β_curr / β_prev) ^ ((d : ℝ) / 2) * β_curr ^ (-(d : ℝ) / 2)) *
          (S k).det ^ ((1 - β_prev) / 2)
        ≤ ((2 * Real.pi) ^ ((d : ℝ) * (β_curr - β_prev) / 2) *
            (2 * Real.pi) ^ ((d : ℝ) * (1 - β_curr) / 2)) *
            ((β_curr / β_prev) ^ ((d : ℝ) / 2) * β_curr ^ (-(d : ℝ) / 2)) *
            (det_max ^ ((β_curr - β_prev) / 2) * (S k).det ^ ((1 - β_curr) / 2)) :=
          mul_le_mul_of_nonneg_left hdet_split (by positivity)
      _ = R_const * ((2 * Real.pi) ^ ((d : ℝ) * (1 - β_curr) / 2) * β_curr ^ (-(d : ℝ) / 2) *
            (S k).det ^ ((1 - β_curr) / 2)) := by dsimp only [R_const]; ring
  have hZ_ratio : Z_prev / Z_curr ≤ (1 / α_min) * R_const := by
    rw [div_le_iff₀ hZ_curr_pos]
    calc Z_prev ≤ (1 / α_min) * ∑ k : Fin M, α k * gaussianPowerNorm d β_prev (S k).det :=
          hZ_prev_ub
      _ ≤ (1 / α_min) * ∑ k : Fin M, α k * (R_const * gaussianPowerNorm d β_curr (S k).det) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hcomp_ratio k) (hα_pos k).le) (by positivity)
      _ = ((1 / α_min) * R_const) * ∑ k : Fin M, α k * gaussianPowerNorm d β_curr (S k).det := by
          have hpull : ∑ k : Fin M, α k * (R_const * gaussianPowerNorm d β_curr (S k).det) =
              R_const * ∑ k : Fin M, α k * gaussianPowerNorm d β_curr (S k).det := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hpull]; ring
      _ ≤ ((1 / α_min) * R_const) * Z_curr :=
          mul_le_mul_of_nonneg_left hZ_curr_lb (by dsimp only [R_const]; positivity)
  have hπ_rpow : gaussianMixturePDF α m S x ^ (β_curr - β_prev) ≤
      (2 * Real.pi) ^ (-(d : ℝ) * (β_curr - β_prev) / 2) *
        det_min ^ (-(β_curr - β_prev) / 2) := by
    calc gaussianMixturePDF α m S x ^ (β_curr - β_prev)
        ≤ ((2 * Real.pi) ^ (-(d : ℝ) / 2) * det_min ^ (-(1 : ℝ) / 2)) ^ (β_curr - β_prev) :=
          Real.rpow_le_rpow hπ_pos.le hπ_ub hΔ
      _ = (2 * Real.pi) ^ (-(d : ℝ) * (β_curr - β_prev) / 2) *
            det_min ^ (-(β_curr - β_prev) / 2) := by
          rw [Real.mul_rpow (rpow_nonneg h2pi.le _) (rpow_nonneg hdet_min_pos.le _),
            ← Real.rpow_mul h2pi.le, ← Real.rpow_mul hdet_min_pos.le]
          congr 2 <;> ring
  have hpdf_eq : powerTemperingPDF α m S β_curr x / powerTemperingPDF α m S β_prev x =
      (Z_prev / Z_curr) * gaussianMixturePDF α m S x ^ (β_curr - β_prev) := by
    unfold powerTemperingPDF temperedDensity
    change (gaussianMixturePDF α m S x ^ β_curr / Z_curr) /
        (gaussianMixturePDF α m S x ^ β_prev / Z_prev) = _
    have hpow_div : gaussianMixturePDF α m S x ^ β_curr / gaussianMixturePDF α m S x ^ β_prev =
        gaussianMixturePDF α m S x ^ (β_curr - β_prev) :=
      (Real.rpow_sub hπ_pos β_curr β_prev).symm
    have hprev_ne : (gaussianMixturePDF α m S x ^ β_prev) ≠ 0 :=
      (Real.rpow_pos_of_pos hπ_pos β_prev).ne'
    calc (gaussianMixturePDF α m S x ^ β_curr / Z_curr) /
          (gaussianMixturePDF α m S x ^ β_prev / Z_prev)
        = (Z_prev / Z_curr) *
            (gaussianMixturePDF α m S x ^ β_curr / gaussianMixturePDF α m S x ^ β_prev) := by
          field_simp [hZ_prev_pos.ne', hZ_curr_pos.ne', hprev_ne]
      _ = (Z_prev / Z_curr) * gaussianMixturePDF α m S x ^ (β_curr - β_prev) := by rw [hpow_div]
  rw [hpdf_eq]
  calc (Z_prev / Z_curr) * gaussianMixturePDF α m S x ^ (β_curr - β_prev)
      ≤ ((1 / α_min) * R_const) *
          ((2 * Real.pi) ^ (-(d : ℝ) * (β_curr - β_prev) / 2) *
            det_min ^ (-(β_curr - β_prev) / 2)) :=
        mul_le_mul hZ_ratio hπ_rpow (Real.rpow_nonneg hπ_pos.le _)
          (by dsimp only [R_const]; positivity)
    _ = (1 / α_min) * (β_curr / β_prev) ^ ((d : ℝ) / 2) *
          (det_max / det_min) ^ ((β_curr - β_prev) / 2) := by
        dsimp only [R_const]
        have h2pi_cancel : (2 * Real.pi) ^ ((d : ℝ) * (β_curr - β_prev) / 2) *
            (2 * Real.pi) ^ (-(d : ℝ) * (β_curr - β_prev) / 2) = 1 := by
          rw [← Real.rpow_add h2pi]
          have : (d : ℝ) * (β_curr - β_prev) / 2 + -(d : ℝ) * (β_curr - β_prev) / 2 = 0 := by ring
          rw [this, Real.rpow_zero]
        have hdet_div : det_max ^ ((β_curr - β_prev) / 2) * det_min ^ (-(β_curr - β_prev) / 2) =
            (det_max / det_min) ^ ((β_curr - β_prev) / 2) := by
          have h1 : det_min ^ (-(β_curr - β_prev) / 2) = (det_min ^ ((β_curr - β_prev) / 2))⁻¹ := by
            rw [← Real.rpow_neg hdet_min_pos.le]; congr 1; ring
          rw [h1, ← div_eq_mul_inv, Real.div_rpow hdet_max_pos.le hdet_min_pos.le]
        calc (1 / α_min * ((β_curr / β_prev) ^ ((d : ℝ) / 2) *
              (2 * Real.pi) ^ ((d : ℝ) * (β_curr - β_prev) / 2) *
              det_max ^ ((β_curr - β_prev) / 2))) *
              ((2 * Real.pi) ^ (-(d : ℝ) * (β_curr - β_prev) / 2) *
                det_min ^ (-(β_curr - β_prev) / 2))
            = (1 / α_min) * (β_curr / β_prev) ^ ((d : ℝ) / 2) *
                ((2 * Real.pi) ^ ((d : ℝ) * (β_curr - β_prev) / 2) *
                  (2 * Real.pi) ^ (-(d : ℝ) * (β_curr - β_prev) / 2)) *
                (det_max ^ ((β_curr - β_prev) / 2) * det_min ^ (-(β_curr - β_prev) / 2)) := by ring
          _ = _ := by rw [h2pi_cancel, mul_one, hdet_div]

/-- **Power Tempering Local LSI Bound (`Proposition`, Part 2, `main.tex:740–743, 772–786`)**:
for `0 < β ≤ 1` and `0 < α_min ≤ α_j`, each soft component `powerTemperingCompMeasure α m S β k`
satisfies `LogSobolevInequality` with constant `(1 / α_min) * (‖S k‖ / β)` (where `‖S k‖` is the
Euclidean operator norm `λ_max(S k)`). -/
theorem powerTempering_comp_lsi {d M : ℕ} {α : Fin M → ℝ}
    (hα_pos : ∀ j, 0 < α j) (hα_sum : ∑ j : Fin M, α j = 1)
    {α_min : ℝ} (hα_min_pos : 0 < α_min) (hα_min : ∀ j, α_min ≤ α j)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) {S : Fin M → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ j, (S j).PosDef) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (k : Fin M) :
    (powerTemperingCompMeasure α m S β k).LogSobolevInequality ((1 / α_min) * (‖S k‖ / β)) := by
  have hpsd : (β⁻¹ • S k).PosSemidef := (hS k).posSemidef.smul (inv_nonneg.mpr hβ0.le)
  have hlsi₀ := logSobolevInequality_multivariateGaussian (m k) hpsd
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ0.le), inv_mul_eq_div] at hlsi₀
  have hV_bdd : ∀ x, powerTemperingTilt α m S β x ∈ Icc 0 (Real.log (1 / α_min)) := fun x ↦ by
    have htm_pos := temperedMixDensity_pos hα_pos hα_sum m hS β x
    have htd_pos := temperedDensity_pos hα_pos hα_sum m hS β x
    have hsand := temperedMixDensity_le_temperedDensity_and_le hα_pos hα_sum hα_min_pos hα_min
      m S hβ0 hβ1 x
    exact ⟨Real.log_nonneg ((one_le_div htm_pos).mpr hsand.1),
      Real.log_le_log (div_pos htd_pos htm_pos) ((div_le_iff₀ htm_pos).mpr hsand.2)⟩
  have htilted := hlsi₀.tilted (div_nonneg (norm_nonneg _) hβ0.le)
    (measurable_powerTemperingTilt α m S β).aestronglyMeasurable (ae_of_all _ hV_bdd)
  rwa [sub_zero, Real.exp_log (by positivity)] at htilted


end PowerTemperingProposition

end Papers.arxiv_2405_19553
