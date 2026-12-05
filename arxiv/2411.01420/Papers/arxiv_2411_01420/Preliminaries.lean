module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pulkit Sinha, "Dimension Independent and
   Computationally Efficient Shadow Tomography", arXiv:2411.01420,
   https://arxiv.org/abs/2411.01420. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Moments.Azuma

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Preliminaries for Dimension-Independent Shadow Tomography

Formalization of Section 2 (`sec-preliminaries`, `main.tex:223-356`) of Pulkit Sinha,
*Dimension Independent and Computationally Efficient Shadow Tomography* (`arXiv:2411.01420`).

## Main definitions

- `Papers.arxiv_2411_01420.momentGeneratingFunction`: moment generating function
  (`ProbabilityTheory.mgf`, `main.tex:270-273`).
- `Papers.arxiv_2411_01420.subGaussianNorm`: the Orlicz $\psi_2$ sub-Gaussian norm
  $\|X\|_{\psi_2} = \inf \{t > 0 : \mathbb{E}[\exp(X^2 / t^2)] \le 2\}$
  (following Vershynin [HDP] and `main.tex:590,746`).
- `Papers.arxiv_2411_01420.commutator`: operator commutator $[A, B] = AB - BA$
  (`main.tex:231`).

## Main results

- `markov_inequality`: Markov's inequality (`main.tex:264-267`).
- `hoeffding_inequality` and `hoeffding_empirical_mean`: Hoeffding's inequality (`lem_hoeffding`,
  `main.tex:275-278`) and its $[0, 1]$ i.i.d. empirical-mean corollary (`main.tex:279-290`).
- `azuma_inequality`: Azuma's inequality (`lem_azuma`, `main.tex:292-296`).
- `subGaussianNorm_sum_sq_le`: sums of independent mean-zero sub-Gaussian random variables
  (`subg_sum`, `main.tex:305-309`).
- `lipschitzOnWith_arcsin_sqrt` and `lipschitzOnWith_arcsin_sqrt_extended`: Lipschitz bounds for
  $x \mapsto \arcsin(\sqrt{x})$ (`lipschitz`, `main.tex:312-317`).
- `norm_exp_conj_sub_sub_commutator_le`: Campbell/Hadamard second-order unitary conjugation bound
  (`lem_conjugate_bound`, `main.tex:319-335`).
- `lem_cos_bound_literal_false` and `cos_le_quadratic_quartic_le`: counterexample to the
  transposed-exponent display at `main.tex:339` and the repaired cosine bound (`lem_cos_bound`,
  `main.tex:336-348`).
- `exp_neg_le_one_sub_add_sq_div_two`: quadratic exponential bound (`lem_e-x_bound`,
  `main.tex:349-356`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2411_01420

/-! ### Probability Preliminaries -/

section Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Markov's inequality (`main.tex:264-267`): for a nonnegative integrable random variable `X`
and `a > 0`, `μ.real {ω | a ≤ X ω} ≤ (1 / a) * ∫ ω, X ω ∂μ`. -/
theorem markov_inequality {X : Ω → ℝ} (hX_nonneg : 0 ≤ᵐ[μ] X) (hX_int : Integrable X μ)
    {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a ≤ X ω} ≤ (1 / a) * ∫ ω, X ω ∂μ := by
  have h := mul_meas_ge_le_integral_of_nonneg hX_nonneg hX_int a
  rw [one_div, inv_mul_eq_div, le_div_iff₀ ha, mul_comm]
  exact h

/-- Moment generating function of a real-valued random variable (`main.tex:270-273`),
directly reusing `ProbabilityTheory.mgf`. -/
public abbrev momentGeneratingFunction (X : Ω → ℝ) (μ : Measure Ω) (t : ℝ) : ℝ :=
  ProbabilityTheory.mgf X μ t

/-- Hoeffding's inequality (`lem_hoeffding`, `main.tex:275-278`): for independent random variables
`X 0, ..., X (n - 1)` supported almost surely on `[a i, b i]`, the sum deviates from its mean by
at least `t ≥ 0` with probability at most `2 * exp (-(2 * t ^ 2) / ∑ i, (b i - a i) ^ 2)`. -/
theorem hoeffding_inequality [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ}
    {a b : Fin n → ℝ} (h_indep : iIndepFun X μ)
    (h_meas : ∀ i, AEMeasurable (X i) μ)
    (h_mem : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(∑ i : Fin n, X i ω) - ∫ ω', (∑ i : Fin n, X i ω') ∂μ|} ≤
      2 * Real.exp (-(2 * t ^ 2) / ∑ i : Fin n, (b i - a i) ^ 2) := by
  have h_int : ∀ i : Fin n, Integrable (X i) μ := fun i ↦
    Integrable.of_mem_Icc (a i) (b i) (h_meas i) (h_mem i)
  have h_int_sum : ∫ ω', (∑ i : Fin n, X i ω') ∂μ = ∑ i : Fin n, ∫ ω', X i ω' ∂μ :=
    MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦ h_int i)
  let Y : Fin n → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂μ
  let c : Fin n → ℝ≥0 := fun i ↦ (‖b i - a i‖₊ / 2) ^ 2
  have hY_indep : iIndepFun Y μ :=
    h_indep.comp (fun i x ↦ x - ∫ ω', X i ω' ∂μ) (fun _ ↦ measurable_id.sub_const _)
  have hY_subG : ∀ i : Fin n, HasSubgaussianMGF (Y i) (c i) μ := fun i ↦
    hasSubgaussianMGF_of_mem_Icc (h_meas i) (h_mem i)
  have hS_subG : HasSubgaussianMGF (fun ω ↦ ∑ i : Fin n, Y i ω) (∑ i : Fin n, c i) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hY_indep (fun i _ ↦ hY_subG i)
  have hS_eq : ∀ ω, (∑ i : Fin n, X i ω) - ∫ ω', (∑ i : Fin n, X i ω') ∂μ =
      ∑ i : Fin n, Y i ω := fun ω ↦ by
    rw [h_int_sum, ← Finset.sum_sub_distrib]
  have hc_sum : (2 : ℝ) * ((∑ i : Fin n, c i : ℝ≥0) : ℝ) =
      (∑ i : Fin n, (b i - a i) ^ 2) / 2 := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs,
      div_pow, sq_abs]
    ring
  have h_exp_eq : -t ^ 2 / (2 * ((∑ i : Fin n, c i : ℝ≥0) : ℝ)) =
      -(2 * t ^ 2) / ∑ i : Fin n, (b i - a i) ^ 2 := by
    rw [hc_sum]
    ring
  have h_pos := hS_subG.measure_ge_le ht
  have h_neg := hS_subG.neg.measure_ge_le ht
  rw [h_exp_eq] at h_pos h_neg
  have h_subset : {ω | t ≤ |(∑ i : Fin n, X i ω) - ∫ ω', (∑ i : Fin n, X i ω') ∂μ|} ⊆
      {ω | t ≤ ∑ i : Fin n, Y i ω} ∪ {ω | t ≤ -(∑ i : Fin n, Y i ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, hS_eq ω, le_abs] at hω
    simpa [Set.mem_union, Set.mem_ofPred_eq] using hω
  calc
    μ.real {ω | t ≤ |(∑ i : Fin n, X i ω) - ∫ ω', (∑ i : Fin n, X i ω') ∂μ|}
      ≤ μ.real ({ω | t ≤ ∑ i : Fin n, Y i ω} ∪ {ω | t ≤ -(∑ i : Fin n, Y i ω)}) :=
        measureReal_mono h_subset
    _ ≤ μ.real {ω | t ≤ ∑ i : Fin n, Y i ω} + μ.real {ω | t ≤ -(∑ i : Fin n, Y i ω)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(2 * t ^ 2) / ∑ i : Fin n, (b i - a i) ^ 2) +
          Real.exp (-(2 * t ^ 2) / ∑ i : Fin n, (b i - a i) ^ 2) := add_le_add h_pos h_neg
    _ = 2 * Real.exp (-(2 * t ^ 2) / ∑ i : Fin n, (b i - a i) ^ 2) := by ring

/-- Empirical-mean corollary of Hoeffding's inequality (`main.tex:279-290`): for `n` independent
random variables on `[0, 1]` with common expectation `m₀`, if `n ≥ log (2 / δ) / (2 * ε ^ 2)` then
the empirical mean is within `ε` of `m₀` with probability at least `1 - δ`. -/
theorem hoeffding_empirical_mean [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} {m₀ ε δ : ℝ}
    (h_indep : iIndepFun X μ)
    (h_meas : ∀ i, AEMeasurable (X i) μ)
    (h_mem : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (h_mean : ∀ i, ∫ ω, X i ω ∂μ = m₀)
    (hε : 0 < ε) (hδ : 0 < δ)
    (hn_bound : Real.log (2 / δ) / (2 * ε ^ 2) ≤ (n : ℝ)) :
    μ.real {ω | ε ≤ |(∑ i : Fin n, X i ω) / (n : ℝ) - m₀|} ≤ δ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_int : ∀ i : Fin n, Integrable (X i) μ := fun i ↦
    Integrable.of_mem_Icc 0 1 (h_meas i) (h_mem i)
  have h_mean_sum : ∫ ω', (∑ i : Fin n, X i ω') ∂μ = (n : ℝ) * m₀ := by
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦ h_int i)]
    simp [h_mean]
  have h_set : {ω | ε ≤ |(∑ i : Fin n, X i ω) / (n : ℝ) - m₀|} =
      {ω | (n : ℝ) * ε ≤ |(∑ i : Fin n, X i ω) - ∫ ω', (∑ i : Fin n, X i ω') ∂μ|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, h_mean_sum]
    have hdiv : (∑ i : Fin n, X i ω) / (n : ℝ) - m₀ =
        ((∑ i : Fin n, X i ω) - (n : ℝ) * m₀) / (n : ℝ) := by
      field_simp
    rw [hdiv, abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos, mul_comm]
  rw [h_set]
  have h_hoeff := hoeffding_inequality h_indep h_meas h_mem (t := (n : ℝ) * ε) (by positivity)
  have h_denom : ∑ _i : Fin n, ((1 : ℝ) - 0) ^ 2 = (n : ℝ) := by simp
  rw [h_denom] at h_hoeff
  have h_exp_simp : -(2 * ((n : ℝ) * ε) ^ 2) / (n : ℝ) = -(2 * ε ^ 2 * (n : ℝ)) := by
    field_simp
  rw [h_exp_simp] at h_hoeff
  have h_le : Real.log (2 / δ) ≤ 2 * ε ^ 2 * (n : ℝ) := by
    rwa [div_le_iff₀ (by positivity), mul_comm] at hn_bound
  have h_exp_le : 2 * Real.exp (-(2 * ε ^ 2 * (n : ℝ))) ≤ δ := by
    have h1 : Real.exp (-(2 * ε ^ 2 * (n : ℝ))) ≤ Real.exp (-Real.log (2 / δ)) :=
      Real.exp_le_exp.mpr (neg_le_neg h_le)
    have h2 : Real.exp (-Real.log (2 / δ)) = δ / 2 := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    linarith
  exact h_hoeff.trans h_exp_le

/-- Azuma's inequality (`lem_azuma`, `main.tex:292-296`), directly instantiating
`TauCeti.Probability.measureReal_abs_sum_range_ge_le_of_bounded_martingale_differences`. -/
theorem azuma_inequality [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → ℝ} {c : ℕ → ℝ≥0}
    (h_adapted : StronglyAdapted ℱ Y) (n : ℕ)
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, |Y i ω| ≤ (c i : ℝ))
    (hmean0 : ∫ ω, Y 0 ω ∂μ = 0)
    (hmean : ∀ i < n - 1, μ[Y (i + 1) | ℱ i] =ᵐ[μ] 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ Finset.range n, Y i ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ∑ i ∈ Finset.range n, (c i : ℝ) ^ 2)) :=
  TauCeti.Probability.measureReal_abs_sum_range_ge_le_of_bounded_martingale_differences
    h_adapted n hbound hmean0 hmean hε

/-! ### Sub-Gaussian Orlicz $\psi_2$-Norm and Sums of Independent Sub-Gaussians -/

/-- The Orlicz $\psi_2$ sub-Gaussian norm
$\|X\|_{\psi_2} = \inf \{t > 0 : \mathbb{E}[\exp(X^2 / t^2)] \le 2\}$,
defined with `∫⁻` (and extended value in `ℝ≥0∞`) so non-integrable heavy-tailed variables receive
`⊤` rather than Bochner-integral default `0`. -/
def subGaussianNorm (X : Ω → ℝ) (μ : Measure Ω) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | 0 < t ∧ t ≠ ⊤ ∧
    ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / t.toReal ^ 2)) ∂μ ≤ 2}

/-- An explicit witness `0 < K` with `∫⁻ ω, exp (X ω ^ 2 / K ^ 2) ∂μ ≤ 2` upper-bounds
`subGaussianNorm X μ` by `ENNReal.ofReal K`. -/
theorem subGaussianNorm_le_of_lintegral_le {X : Ω → ℝ} {K : ℝ} (hK : 0 < K)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / K ^ 2)) ∂μ ≤ 2) :
    subGaussianNorm X μ ≤ ENNReal.ofReal K := by
  refine sInf_le ?_
  refine ⟨ENNReal.ofReal_pos.mpr hK, ENNReal.ofReal_ne_top, ?_⟩
  simpa only [ENNReal.toReal_ofReal hK.le] using h

/-- Monotonicity of the $\psi_2$ exponential integral in the scale parameter. -/
theorem lintegral_exp_div_sq_anti {X : Ω → ℝ} {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hle : K₁ ≤ K₂) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / K₂ ^ 2)) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / K₁ ^ 2)) ∂μ := by
  refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hK₁)
    (pow_le_pow_left₀ hK₁.le hle 2)

/-- If `subGaussianNorm X μ < ENNReal.ofReal K`, then `∫⁻ ω, exp (X ω ^ 2 / K ^ 2) ∂μ ≤ 2`. -/
theorem lintegral_exp_div_sq_le_two_of_subGaussianNorm_lt {X : Ω → ℝ} {K : ℝ}
    (hK : 0 < K) (hlt : subGaussianNorm X μ < ENNReal.ofReal K) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / K ^ 2)) ∂μ ≤ 2 := by
  obtain ⟨t, ⟨ht_pos, ht_top, ht_le⟩, ht_lt⟩ := sInf_lt_iff.mp hlt
  have ht_real_pos : 0 < t.toReal := ENNReal.toReal_pos ht_pos.ne' ht_top
  have ht_real_le : t.toReal ≤ K := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht_lt.le
    rwa [ENNReal.toReal_ofReal hK.le] at h1
  exact (lintegral_exp_div_sq_anti ht_real_pos ht_real_le).trans ht_le

private lemma tendsto_one_div_nat_succ :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  simpa only [Function.comp_def, one_div] using h

/-- If `subGaussianNorm X μ ≤ ENNReal.ofReal K` for `0 < K`, then
`∫⁻ ω, exp (X ω ^ 2 / K ^ 2) ∂μ ≤ 2` (by monotone convergence as `K + 1 / (n + 1) ↓ K`). -/
theorem lintegral_exp_div_sq_le_two_of_subGaussianNorm_le {X : Ω → ℝ} {K : ℝ}
    (hX : AEMeasurable X μ) (hK : 0 < K) (hle : subGaussianNorm X μ ≤ ENNReal.ofReal K) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / K ^ 2)) ∂μ ≤ 2 := by
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ENNReal.ofReal (Real.exp (X ω ^ 2 / (K + (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2))
  have hf_meas : ∀ n, AEMeasurable (f n) μ := fun n ↦ by
    have : AEMeasurable
        (fun ω ↦ Real.exp (X ω ^ 2 / (K + (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2)) μ :=
      ((hX.pow_const 2).div_const _).exp
    exact this.ennreal_ofReal
  have hf_mono : Monotone f := fun m n hmn ω ↦ by
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hpos : 0 < K + (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
    refine div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hpos) ?_
    gcongr
  have hf_iSup : ∀ ω, (⨆ n, f n ω) = ENNReal.ofReal (Real.exp (X ω ^ 2 / K ^ 2)) := fun ω ↦ by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hK)
        (pow_le_pow_left₀ hK.le
          (by linarith [show (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) by positivity]) 2)
    · have htend : Tendsto (fun n : ℕ ↦ f n ω) atTop
          (𝓝 (ENNReal.ofReal (Real.exp (X ω ^ 2 / K ^ 2)))) := by
        have h1 : Tendsto (fun n : ℕ ↦ K + (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (K + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_nat_succ
        rw [add_zero] at h1
        have h2 : Tendsto
            (fun n : ℕ ↦ Real.exp (X ω ^ 2 / (K + (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2))
            atTop (𝓝 (Real.exp (X ω ^ 2 / K ^ 2))) :=
          Real.continuous_exp.continuousAt.tendsto.comp
            (tendsto_const_nhds.div (h1.pow 2) (ne_of_gt (sq_pos_of_pos hK)))
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
      exact le_of_tendsto' htend fun n ↦ le_iSup (fun m ↦ f m ω) n
  have h_lim := lintegral_iSup' hf_meas (ae_of_all _ fun ω m n hmn ↦ hf_mono hmn ω)
  have h_eq : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / K ^ 2)) ∂μ = ⨆ n, ∫⁻ ω, f n ω ∂μ := by
    rw [← h_lim]
    exact lintegral_congr fun ω ↦ (hf_iSup ω).symm
  rw [h_eq]
  refine iSup_le fun n ↦ ?_
  have hlt : subGaussianNorm X μ < ENNReal.ofReal (K + (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
    hle.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
      (by linarith [show (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) by positivity]))
  exact lintegral_exp_div_sq_le_two_of_subGaussianNorm_lt (by positivity) hlt

/-- Scaling law for the sub-Gaussian norm: `‖c • X‖_{ψ₂} = |c| * ‖X‖_{ψ₂}` for `c ≠ 0`. -/
theorem subGaussianNorm_const_mul {X : Ω → ℝ} {c : ℝ} (hc : c ≠ 0) :
    subGaussianNorm (fun ω ↦ c * X ω) μ = ENNReal.ofReal |c| * subGaussianNorm X μ := by
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hofReal_pos : 0 < ENNReal.ofReal |c| := ENNReal.ofReal_pos.mpr hc_pos
  have hofReal_ne_top : ENNReal.ofReal |c| ≠ ⊤ := ENNReal.ofReal_ne_top
  refine le_antisymm ?_ ?_
  · rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hofReal_pos.ne') (Or.inl hofReal_ne_top)]
    refine le_sInf ?_
    rintro t ⟨ht_pos, ht_top, ht_le⟩
    rw [ENNReal.div_le_iff_le_mul (Or.inl hofReal_pos.ne') (Or.inl hofReal_ne_top), mul_comm]
    refine sInf_le ⟨ENNReal.mul_pos hofReal_pos.ne' ht_pos.ne',
      ENNReal.mul_ne_top hofReal_ne_top ht_top, ?_⟩
    have ht_real_pos : 0 < t.toReal := ENNReal.toReal_pos ht_pos.ne' ht_top
    have hmul_toReal : (ENNReal.ofReal |c| * t).toReal = |c| * t.toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le]
    have h_eq : ∀ ω, (c * X ω) ^ 2 / (ENNReal.ofReal |c| * t).toReal ^ 2 =
        X ω ^ 2 / t.toReal ^ 2 := fun ω ↦ by
      rw [hmul_toReal, mul_pow, mul_pow, sq_abs]
      field_simp [hc, ht_real_pos.ne']
    simpa only [h_eq] using ht_le
  · refine le_sInf ?_
    rintro s ⟨hs_pos, hs_top, hs_le⟩
    have hdiv_pos : 0 < s / ENNReal.ofReal |c| :=
      ENNReal.div_pos hs_pos.ne' hofReal_ne_top
    have hdiv_top : s / ENNReal.ofReal |c| ≠ ⊤ :=
      ENNReal.div_ne_top hs_top hofReal_pos.ne'
    have h_mem : s / ENNReal.ofReal |c| ∈ {t : ℝ≥0∞ | 0 < t ∧ t ≠ ⊤ ∧
        ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / t.toReal ^ 2)) ∂μ ≤ 2} := by
      refine ⟨hdiv_pos, hdiv_top, ?_⟩
      have hs_real_pos : 0 < s.toReal := ENNReal.toReal_pos hs_pos.ne' hs_top
      have hdiv_toReal : (s / ENNReal.ofReal |c|).toReal = s.toReal / |c| := by
        rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hc_pos.le]
      have h_eq : ∀ ω, X ω ^ 2 / (s / ENNReal.ofReal |c|).toReal ^ 2 =
          (c * X ω) ^ 2 / s.toReal ^ 2 := fun ω ↦ by
        rw [hdiv_toReal, div_pow, mul_pow, sq_abs]
        field_simp [hc, hs_real_pos.ne']
      simpa only [h_eq] using hs_le
    calc
      ENNReal.ofReal |c| * subGaussianNorm X μ
        ≤ ENNReal.ofReal |c| * (s / ENNReal.ofReal |c|) :=
          mul_le_mul_right (sInf_le h_mem) _
      _ = s := by rw [mul_comm, ENNReal.div_mul_cancel hofReal_pos.ne' hofReal_ne_top]

private lemma integral_exp_mul_le_of_symmetric_lintegral_le [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {K : ℝ} (hX : AEMeasurable X μ) (hK : 0 < K)
    (hsym : IdentDistrib X (-X) μ μ)
    (hbound : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / K ^ 2)) ∂μ ≤ 2) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) μ ∧
      ∫ ω, Real.exp (t * X ω) ∂μ ≤ Real.exp (K ^ 2 * t ^ 2) := by
  have h_int_sq : Integrable (fun ω ↦ Real.exp (X ω ^ 2 / K ^ 2)) μ := by
    refine ⟨((hX.pow_const 2).div_const _).exp.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∀ ω, ‖Real.exp (X ω ^ 2 / K ^ 2)‖ₑ =
        ENNReal.ofReal (Real.exp (X ω ^ 2 / K ^ 2)) := fun ω ↦ by
      rw [Real.eNorm_eq_ofReal (Real.exp_nonneg _)]
    simp_rw [heq]
    exact lt_of_le_of_lt hbound (by norm_num)
  have h_pt_bound : ∀ ω, Real.exp (t * X ω) ≤
      Real.exp (t ^ 2 * K ^ 2 / 4) * Real.exp (X ω ^ 2 / K ^ 2) := fun ω ↦ by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (X ω / K - t * K / 2) ^ 2 := sq_nonneg _
    have hexp : (X ω / K - t * K / 2) ^ 2 =
        X ω ^ 2 / K ^ 2 - t * X ω + t ^ 2 * K ^ 2 / 4 := by
      field_simp [hK.ne']
      ring
    linarith
  have h_int_t : Integrable (fun ω ↦ Real.exp (t * X ω)) μ := by
    refine Integrable.mono' (h_int_sq.const_mul (Real.exp (t ^ 2 * K ^ 2 / 4)))
      ((hX.const_mul t).exp.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact h_pt_bound ω
  have h_real_sq_le : ∫ ω, Real.exp (X ω ^ 2 / K ^ 2) ∂μ ≤ 2 := by
    have h1 := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ Real.exp_nonneg _)
      h_int_sq.aestronglyMeasurable
    rw [h1]
    have h2 := ENNReal.toReal_mono (by norm_num) hbound
    simpa using h2
  refine ⟨h_int_t, ?_⟩
  by_cases hcase : t ^ 2 * K ^ 2 ≤ 2
  · have h_int_neg : Integrable (fun ω ↦ Real.exp (-(t * X ω))) μ := by
      have h_eq : (fun ω ↦ Real.exp (-(t * X ω))) = fun ω ↦ Real.exp ((-t) * X ω) := by
        ext ω; ring_nf
      rw [h_eq]
      refine Integrable.mono' (h_int_sq.const_mul (Real.exp ((-t) ^ 2 * K ^ 2 / 4)))
        ((hX.const_mul (-t)).exp.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ (X ω / K - (-t) * K / 2) ^ 2 := sq_nonneg _
      have hexp : (X ω / K - (-t) * K / 2) ^ 2 =
          X ω ^ 2 / K ^ 2 - (-t) * X ω + (-t) ^ 2 * K ^ 2 / 4 := by
        field_simp [hK.ne']
        ring
      linarith
    have h_sym_eq : ∫ ω, Real.exp (-(t * X ω)) ∂μ = ∫ ω, Real.exp (t * X ω) ∂μ := by
      have h1 : (fun ω ↦ Real.exp (-(t * X ω))) = (fun x ↦ Real.exp (t * x)) ∘ (-X) := by
        ext ω; simp [mul_neg]
      have h2 : (fun ω ↦ Real.exp (t * X ω)) = (fun x ↦ Real.exp (t * x)) ∘ X := rfl
      rw [h1, h2]
      exact (hsym.symm.comp (measurable_id.const_mul t).exp).integral_eq
    have h_cosh_eq : ∫ ω, Real.exp (t * X ω) ∂μ = ∫ ω, Real.cosh (t * X ω) ∂μ := by
      have h_def : ∀ ω, Real.cosh (t * X ω) =
          (Real.exp (t * X ω) + Real.exp (-(t * X ω))) / 2 := fun ω ↦ Real.cosh_eq _
      simp_rw [h_def]
      rw [integral_div, integral_add h_int_t h_int_neg, h_sym_eq]
      ring
    set θ : ℝ := t ^ 2 * K ^ 2 / 2
    have hθ_nonneg : 0 ≤ θ := by positivity
    have hθ_le : θ ≤ 1 := by simp only [θ]; linarith
    have h_pt_θ : ∀ ω, Real.cosh (t * X ω) ≤
        (1 - θ) + θ * Real.exp (X ω ^ 2 / K ^ 2) := fun ω ↦ by
      have h1 : Real.cosh (t * X ω) ≤ Real.exp ((t * X ω) ^ 2 / 2) :=
        Real.cosh_le_exp_half_sq (t * X ω)
      have h2 : (t * X ω) ^ 2 / 2 = θ * (X ω ^ 2 / K ^ 2) := by
        simp only [θ]
        field_simp [hK.ne']
      rw [h2] at h1
      have h_conv := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (X ω ^ 2 / K ^ 2))
        (by linarith : 0 ≤ 1 - θ) hθ_nonneg (by ring : (1 - θ) + θ = 1)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h_conv
      exact h1.trans h_conv
    have h_int_cosh : Integrable (fun ω ↦ Real.cosh (t * X ω)) μ := by
      have : (fun ω ↦ Real.cosh (t * X ω)) =
          fun ω ↦ (Real.exp (t * X ω) + Real.exp (-(t * X ω))) / 2 := by
        ext ω; exact Real.cosh_eq _
      rw [this]
      exact (h_int_t.add h_int_neg).div_const 2
    calc
      ∫ ω, Real.exp (t * X ω) ∂μ = ∫ ω, Real.cosh (t * X ω) ∂μ := h_cosh_eq
      _ ≤ ∫ ω, ((1 - θ) + θ * Real.exp (X ω ^ 2 / K ^ 2)) ∂μ :=
        integral_mono h_int_cosh ((integrable_const _).add (h_int_sq.const_mul _)) h_pt_θ
      _ = (1 - θ) + θ * ∫ ω, Real.exp (X ω ^ 2 / K ^ 2) ∂μ := by
        rw [integral_add (integrable_const _) (h_int_sq.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul]
      _ ≤ (1 - θ) + θ * 2 := by gcongr
      _ = 1 + θ := by ring
      _ ≤ Real.exp θ := by linarith [Real.add_one_le_exp θ]
      _ ≤ Real.exp (K ^ 2 * t ^ 2) := Real.exp_le_exp.mpr (by simp only [θ]; nlinarith)
  · push Not at hcase
    calc
      ∫ ω, Real.exp (t * X ω) ∂μ
        ≤ ∫ ω, Real.exp (t ^ 2 * K ^ 2 / 4) * Real.exp (X ω ^ 2 / K ^ 2) ∂μ :=
          integral_mono h_int_t (h_int_sq.const_mul _) h_pt_bound
      _ = Real.exp (t ^ 2 * K ^ 2 / 4) * ∫ ω, Real.exp (X ω ^ 2 / K ^ 2) ∂μ :=
          integral_const_mul _ _
      _ ≤ Real.exp (t ^ 2 * K ^ 2 / 4) * 2 := by gcongr
      _ = Real.exp (t ^ 2 * K ^ 2 / 4 + Real.log 2) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (K ^ 2 * t ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hlog2 : Real.log 2 ≤ 1 := by
            have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
          nlinarith

/-- Symmetric sub-Gaussian variables satisfy `HasSubgaussianMGF X (2 * K ^ 2) μ` whenever
`∫⁻ exp (X ^ 2 / K ^ 2) ≤ 2` (`main.tex:821`, Vershynin Proposition 2.5.2 (v)). -/
theorem hasSubgaussianMGF_of_symmetric_lintegral_le [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {K : ℝ} (hX : AEMeasurable X μ) (hK : 0 < K)
    (hsym : IdentDistrib X (-X) μ μ)
    (hbound : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / K ^ 2)) ∂μ ≤ 2) :
    HasSubgaussianMGF X ⟨2 * K ^ 2, by positivity⟩ μ where
  integrable_exp_mul t := (integral_exp_mul_le_of_symmetric_lintegral_le hX hK hsym hbound t).1
  mgf_le t := by
    have h := (integral_exp_mul_le_of_symmetric_lintegral_le hX hK hsym hbound t).2
    have h_eq : (2 * K ^ 2 : ℝ) * t ^ 2 / 2 = K ^ 2 * t ^ 2 := by ring
    change ∫ ω, Real.exp (t * X ω) ∂μ ≤ Real.exp ((2 * K ^ 2) * t ^ 2 / 2)
    rwa [h_eq]

/-- General mean-zero sub-Gaussian variables satisfy `HasSubgaussianMGF X (8 * K ^ 2) μ` whenever
`∫⁻ exp (X ^ 2 / K ^ 2) ≤ 2` (via symmetrization on `μ.prod μ`). -/
theorem hasSubgaussianMGF_of_mean_zero_lintegral_le [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {K : ℝ} (hX : AEMeasurable X μ) (hK : 0 < K)
    (hmean : ∫ ω, X ω ∂μ = 0)
    (hbound : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / K ^ 2)) ∂μ ≤ 2) :
    HasSubgaussianMGF X ⟨8 * K ^ 2, by positivity⟩ μ := by
  have h_int_sq : Integrable (fun ω ↦ Real.exp (X ω ^ 2 / K ^ 2)) μ := by
    refine ⟨((hX.pow_const 2).div_const _).exp.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∀ ω, ‖Real.exp (X ω ^ 2 / K ^ 2)‖ₑ =
        ENNReal.ofReal (Real.exp (X ω ^ 2 / K ^ 2)) := fun ω ↦
      Real.eNorm_eq_ofReal (Real.exp_nonneg _)
    simp_rw [heq]
    exact lt_of_le_of_lt hbound (by norm_num)
  have h_int_t : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X ω)) μ := fun t ↦ by
    refine Integrable.mono' (h_int_sq.const_mul (Real.exp (t ^ 2 * K ^ 2 / 4)))
      ((hX.const_mul t).exp.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (X ω / K - t * K / 2) ^ 2 := sq_nonneg _
    have hexp : (X ω / K - t * K / 2) ^ 2 =
        X ω ^ 2 / K ^ 2 - t * X ω + t ^ 2 * K ^ 2 / 4 := by
      field_simp [hK.ne']
      ring
    linarith
  have h_int_X : Integrable X μ := by
    refine Integrable.mono' (h_int_sq.const_mul K) hX.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 : |X ω| / K ≤ Real.exp (X ω ^ 2 / K ^ 2) := by
      have hsq : |X ω| / K ≤ 1 + X ω ^ 2 / K ^ 2 := by
        have : 0 ≤ (|X ω| / K - 1 / 2) ^ 2 := sq_nonneg _
        have hsq' : (|X ω| / K) ^ 2 = X ω ^ 2 / K ^ 2 := by rw [div_pow, sq_abs]
        nlinarith
      exact hsq.trans (by linarith [Real.add_one_le_exp (X ω ^ 2 / K ^ 2)])
    rwa [div_le_iff₀ hK, mul_comm] at h1
  let D : Ω × Ω → ℝ := fun p ↦ X p.1 - X p.2
  have hD_meas : AEMeasurable D (μ.prod μ) :=
    (hX.comp_fst).sub (hX.comp_snd)
  have hD_sym : IdentDistrib D (-D) (μ.prod μ) (μ.prod μ) := by
    have h_swap : Measure.map Prod.swap (μ.prod μ) = μ.prod μ := Measure.prod_swap
    refine ⟨hD_meas, hD_meas.neg, ?_⟩
    have h_comp : (-D) = D ∘ Prod.swap := by ext p; simp [D]
    rw [h_comp, ← AEMeasurable.map_map_of_aemeasurable
      (by rwa [h_swap]) measurable_swap.aemeasurable, h_swap]
  have hD_bound : ∫⁻ p, ENNReal.ofReal (Real.exp (D p ^ 2 / (2 * K) ^ 2)) ∂(μ.prod μ) ≤ 2 := by
    have h_half : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / (2 * K ^ 2))) ∂μ ≤
        ENNReal.ofReal (Real.sqrt 2) := by
      have h_int_half : Integrable (fun ω ↦ Real.exp (X ω ^ 2 / (2 * K ^ 2))) μ := by
        refine Integrable.mono' h_int_sq
          (((hX.pow_const 2).div_const _).exp.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hK)
          (by nlinarith))
      have h_memLp : MemLp (fun ω ↦ Real.exp (X ω ^ 2 / (2 * K ^ 2))) (ENNReal.ofReal 2) μ := by
        rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num,
          memLp_two_iff_integrable_sq h_int_half.aestronglyMeasurable]
        have heq : (fun ω ↦ Real.exp (X ω ^ 2 / (2 * K ^ 2)) ^ 2) =
            fun ω ↦ Real.exp (X ω ^ 2 / K ^ 2) := by
          ext ω; rw [← Real.exp_nat_mul]; congr 1; ring
        rwa [heq]
      have h_cs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
        Real.HolderConjugate.two_two (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
        (ae_of_all _ fun _ ↦ zero_le_one) h_memLp (memLp_const 1)
      simp only [mul_one, Real.one_rpow, integral_const, probReal_univ, one_smul,
        one_div, Real.one_rpow] at h_cs
      have h_sq_eq : (∫ ω, Real.exp (X ω ^ 2 / (2 * K ^ 2)) ^ (2 : ℝ) ∂μ) =
          ∫ ω, Real.exp (X ω ^ 2 / K ^ 2) ∂μ := by
        congr 1; ext ω
        rw [Real.rpow_two, ← Real.exp_nat_mul]; congr 1; ring
      rw [h_sq_eq, ← one_div, ← Real.sqrt_eq_rpow] at h_cs
      have h_real_sq : ∫ ω, Real.exp (X ω ^ 2 / K ^ 2) ∂μ ≤ 2 := by
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
          h_int_sq.aestronglyMeasurable]
        simpa using ENNReal.toReal_mono (by norm_num) hbound
      have h_real_half : ∫ ω, Real.exp (X ω ^ 2 / (2 * K ^ 2)) ∂μ ≤ Real.sqrt 2 :=
        h_cs.trans (Real.sqrt_le_sqrt h_real_sq)
      rw [← ofReal_integral_eq_lintegral_ofReal h_int_half (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal h_real_half
    have h_le_prod : ∀ p : Ω × Ω,
        ENNReal.ofReal (Real.exp (D p ^ 2 / (2 * K) ^ 2)) ≤
          ENNReal.ofReal (Real.exp (X p.1 ^ 2 / (2 * K ^ 2))) *
            ENNReal.ofReal (Real.exp (X p.2 ^ 2 / (2 * K ^ 2))) := fun p ↦ by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hsq : (X p.1 - X p.2) ^ 2 ≤ 2 * X p.1 ^ 2 + 2 * X p.2 ^ 2 := by
        nlinarith [sq_nonneg (X p.1 + X p.2)]
      have h1 : (X p.1 - X p.2) ^ 2 / (2 * K) ^ 2 ≤
          (2 * X p.1 ^ 2 + 2 * X p.2 ^ 2) / (2 * K) ^ 2 :=
        div_le_div_of_nonneg_right hsq (by positivity)
      calc
        D p ^ 2 / (2 * K) ^ 2 ≤ (2 * X p.1 ^ 2 + 2 * X p.2 ^ 2) / (2 * K) ^ 2 := h1
        _ = X p.1 ^ 2 / (2 * K ^ 2) + X p.2 ^ 2 / (2 * K ^ 2) := by
            field_simp [hK.ne']
    calc
      ∫⁻ p, ENNReal.ofReal (Real.exp (D p ^ 2 / (2 * K) ^ 2)) ∂(μ.prod μ)
        ≤ ∫⁻ p, ENNReal.ofReal (Real.exp (X p.1 ^ 2 / (2 * K ^ 2))) *
            ENNReal.ofReal (Real.exp (X p.2 ^ 2 / (2 * K ^ 2))) ∂(μ.prod μ) :=
          lintegral_mono h_le_prod
      _ = (∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / (2 * K ^ 2))) ∂μ) *
            (∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / (2 * K ^ 2))) ∂μ) := by
          rw [lintegral_prod_mul (((hX.pow_const 2).div_const _).exp.ennreal_ofReal)
            (((hX.pow_const 2).div_const _).exp.ennreal_ofReal)]
      _ ≤ ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal (Real.sqrt 2) :=
          mul_le_mul' h_half h_half
      _ = 2 := by
          rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (by norm_num)]
          norm_num
  have hD_subG := hasSubgaussianMGF_of_symmetric_lintegral_le hD_meas (by positivity : 0 < 2 * K)
    hD_sym hD_bound
  refine ⟨h_int_t, fun t ↦ ?_⟩
  have h_prod_eq : mgf D (μ.prod μ) t = mgf X μ t * mgf X μ (-t) := by
    simp only [mgf, D]
    have h_eq : (fun p : Ω × Ω ↦ Real.exp (t * (X p.1 - X p.2))) =
        fun p ↦ Real.exp (t * X p.1) * Real.exp ((-t) * X p.2) := by
      ext p; rw [← Real.exp_add]; congr 1; ring
    rw [h_eq]
    exact integral_prod_mul (fun x ↦ Real.exp (t * X x)) (fun x ↦ Real.exp (-t * X x))
  have h_jensen : 1 ≤ mgf X μ (-t) := by
    have h_le : ∀ ω, 1 + (-t) * X ω ≤ Real.exp ((-t) * X ω) := fun ω ↦ by
      linarith [Real.add_one_le_exp ((-t) * X ω)]
    have h1 : ∫ ω, (1 + (-t) * X ω) ∂μ ≤ ∫ ω, Real.exp ((-t) * X ω) ∂μ :=
      integral_mono ((integrable_const 1).add (h_int_X.const_mul (-t))) (h_int_t (-t)) h_le
    rw [integral_add (integrable_const 1) (h_int_X.const_mul (-t)),
      integral_const, probReal_univ, one_smul, integral_const_mul, hmean, mul_zero, add_zero] at h1
    exact h1
  have h_param : ((⟨2 * (2 * K) ^ 2, by positivity⟩ : ℝ≥0) : ℝ) * t ^ 2 / 2 =
      ((⟨8 * K ^ 2, by positivity⟩ : ℝ≥0) : ℝ) * t ^ 2 / 2 := by
    change (2 * (2 * K) ^ 2 : ℝ) * t ^ 2 / 2 = (8 * K ^ 2 : ℝ) * t ^ 2 / 2
    ring
  calc
    mgf X μ t = mgf X μ t * 1 := (mul_one _).symm
    _ ≤ mgf X μ t * mgf X μ (-t) := mul_le_mul_of_nonneg_left h_jensen mgf_nonneg
    _ = mgf D (μ.prod μ) t := h_prod_eq.symm
    _ ≤ Real.exp (((⟨2 * (2 * K) ^ 2, by positivity⟩ : ℝ≥0) : ℝ) * t ^ 2 / 2) := hD_subG.mgf_le t
    _ = Real.exp (((⟨8 * K ^ 2, by positivity⟩ : ℝ≥0) : ℝ) * t ^ 2 / 2) := by rw [h_param]

/-- From `HasSubgaussianMGF X c μ` on a probability space, the Orlicz $\psi_2$ norm satisfies
`subGaussianNorm X μ ≤ ENNReal.ofReal (Real.sqrt (6 * c))`. -/
theorem subGaussianNorm_le_of_hasSubgaussianMGF [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) :
    subGaussianNorm X μ ≤ ENNReal.ofReal (Real.sqrt (6 * (c : ℝ))) := by
  rcases eq_zero_or_pos c with rfl | hc
  · rw [NNReal.coe_zero, mul_zero, Real.sqrt_zero, ENNReal.ofReal_zero]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have h0 : X =ᵐ[μ] 0 := hX.ae_eq_zero_of_hasSubgaussianMGF_zero
    have h_int : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / (ε : ℝ) ^ 2)) ∂μ ≤ 2 := by
      have h_ae : (fun ω ↦ ENNReal.ofReal (Real.exp (X ω ^ 2 / (ε : ℝ) ^ 2))) =ᵐ[μ]
          fun _ ↦ 1 := by
        filter_upwards [h0] with ω hω
        simp [hω]
      rw [lintegral_congr_ae h_ae, lintegral_const, measure_univ, mul_one]
      norm_num
    have hle := subGaussianNorm_le_of_lintegral_le (K := (ε : ℝ)) (NNReal.coe_pos.mpr hε) h_int
    simpa only [ENNReal.ofReal_coe_nnreal] using hle
  · have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr hc
    set K : ℝ := Real.sqrt (6 * (c : ℝ))
    have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
    have hK_sq : K ^ 2 = 6 * (c : ℝ) := Real.sq_sqrt (by positivity)
    refine subGaussianNorm_le_of_lintegral_le hK_pos ?_
    let Xm : Ω → ℝ := hX.aemeasurable.mk X
    have hXm_meas : Measurable Xm := hX.aemeasurable.measurable_mk
    have hXm_ae : X =ᵐ[μ] Xm := hX.aemeasurable.ae_eq_mk
    have hXm_subG : HasSubgaussianMGF Xm c μ := hX.congr hXm_ae
    have h_congr : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / K ^ 2)) ∂μ =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (Xm ω ^ 2 / K ^ 2)) ∂μ :=
      lintegral_congr_ae (hXm_ae.mono fun ω hω ↦ by simp [hω])
    rw [h_congr]
    have h_layer : ∀ a : ℝ, 0 ≤ a →
        ENNReal.ofReal (Real.exp a) =
          1 + ∫⁻ v in Set.Ioi (0 : ℝ),
            Set.indicator (Set.Iio a) (fun v ↦ ENNReal.ofReal (Real.exp v)) v := by
      intro a ha
      have h_set : Set.Iio a ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 a := by
        ext v; simp [Set.mem_Ioo, Set.mem_Ioi, Set.mem_Iio, and_comm]
      have h_ind : ∫⁻ v in Set.Ioi (0 : ℝ),
            Set.indicator (Set.Iio a) (fun v ↦ ENNReal.ofReal (Real.exp v)) v =
          ∫⁻ v in Set.Ioo (0 : ℝ) a, ENNReal.ofReal (Real.exp v) := by
        rw [lintegral_indicator measurableSet_Iio,
          Measure.restrict_restrict measurableSet_Iio, h_set]
      have h_int_Ioo : IntegrableOn Real.exp (Set.Ioo (0 : ℝ) a) volume :=
        (Real.continuous_exp.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
      rw [h_ind, ← ofReal_integral_eq_lintegral_ofReal h_int_Ioo
        (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
        setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le ha,
        integral_exp, Real.exp_zero, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (by linarith [Real.one_le_exp ha])]
      ring_nf
    have h_lhs : ∫⁻ ω, ENNReal.ofReal (Real.exp (Xm ω ^ 2 / K ^ 2)) ∂μ =
        1 + ∫⁻ ω, (∫⁻ v in Set.Ioi (0 : ℝ),
          Set.indicator (Set.Iio (Xm ω ^ 2 / K ^ 2))
            (fun v ↦ ENNReal.ofReal (Real.exp v)) v) ∂μ := by
      have h_eq : ∀ ω, ENNReal.ofReal (Real.exp (Xm ω ^ 2 / K ^ 2)) =
          1 + ∫⁻ v in Set.Ioi (0 : ℝ),
            Set.indicator (Set.Iio (Xm ω ^ 2 / K ^ 2))
              (fun v ↦ ENNReal.ofReal (Real.exp v)) v :=
        fun ω ↦ h_layer (Xm ω ^ 2 / K ^ 2) (by positivity)
      simp_rw [h_eq]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
    rw [h_lhs]
    let g : Ω → ℝ → ℝ≥0∞ := fun ω v ↦
      Set.indicator (Set.Iio (Xm ω ^ 2 / K ^ 2)) (fun u ↦ ENNReal.ofReal (Real.exp u)) v
    have hg_meas : Measurable (Function.uncurry g) := by
      have hset : MeasurableSet {q : Ω × ℝ | q.2 < Xm q.1 ^ 2 / K ^ 2} :=
        measurableSet_lt measurable_snd
          (((hXm_meas.comp measurable_fst).pow_const 2).div_const _)
      have h_eq : Function.uncurry g =
          Set.indicator {q : Ω × ℝ | q.2 < Xm q.1 ^ 2 / K ^ 2}
            (fun q ↦ ENNReal.ofReal (Real.exp q.2)) := by
        ext ⟨ω, v⟩
        by_cases hv : v < Xm ω ^ 2 / K ^ 2 <;> simp [g, hv]
      rw [h_eq]
      exact (Real.continuous_exp.measurable.comp measurable_snd).ennreal_ofReal.indicator hset
    have h_swap := lintegral_lintegral_swap (μ := μ)
      (ν := volume.restrict (Set.Ioi (0 : ℝ))) hg_meas.aemeasurable
    have h_inner_eq : ∫⁻ ω, (∫⁻ v in Set.Ioi (0 : ℝ),
          Set.indicator (Set.Iio (Xm ω ^ 2 / K ^ 2))
            (fun v ↦ ENNReal.ofReal (Real.exp v)) v) ∂μ =
        ∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp v) *
          μ {ω | v < Xm ω ^ 2 / K ^ 2} := by
      change ∫⁻ ω, (∫⁻ v in Set.Ioi (0 : ℝ), g ω v) ∂μ = _
      rw [h_swap]
      refine setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      have h2 : ∀ ω, g ω v = Set.indicator {ω | v < Xm ω ^ 2 / K ^ 2}
          (fun _ ↦ ENNReal.ofReal (Real.exp v)) ω := fun ω ↦ by
        by_cases hv : v < Xm ω ^ 2 / K ^ 2 <;> simp [g, hv]
      simp_rw [h2]
      rw [lintegral_indicator_const (measurableSet_lt measurable_const
        ((hXm_meas.pow_const 2).div_const _))]
    rw [h_inner_eq]
    have h_tail : ∀ v : ℝ, 0 < v →
        μ {ω | v < Xm ω ^ 2 / K ^ 2} ≤ ENNReal.ofReal (2 * Real.exp (-(3 * v))) := fun v hv ↦ by
      set t : ℝ := K * Real.sqrt v
      have ht_nonneg : 0 ≤ t := by positivity
      have h_sub : {ω | v < Xm ω ^ 2 / K ^ 2} ⊆ {ω | t ≤ Xm ω} ∪ {ω | t ≤ -Xm ω} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, lt_div_iff₀ (sq_pos_of_pos hK_pos)] at hω
        have h_abs : t ≤ |Xm ω| := by
          have ht_sq : t ^ 2 = v * K ^ 2 := by
            simp only [t, mul_pow, Real.sq_sqrt hv.le]; ring
          have hle : t ^ 2 ≤ |Xm ω| ^ 2 := by rw [ht_sq, sq_abs]; exact hω.le
          exact (sq_le_sq₀ ht_nonneg (abs_nonneg _)).mp hle
        simpa only [Set.mem_union, Set.mem_ofPred_eq, ← le_abs] using h_abs
      have h_pos := hXm_subG.measure_ge_le ht_nonneg
      have h_neg := hXm_subG.neg.measure_ge_le ht_nonneg
      have h_exp : -t ^ 2 / (2 * (c : ℝ)) = -(3 * v) := by
        have ht_sq : t ^ 2 = 6 * (c : ℝ) * v := by
          simp only [t, mul_pow, hK_sq, Real.sq_sqrt hv.le]
        rw [ht_sq]
        field_simp [hc_pos.ne']
        ring
      rw [h_exp] at h_pos h_neg
      have h_real : μ.real {ω | v < Xm ω ^ 2 / K ^ 2} ≤ 2 * Real.exp (-(3 * v)) := by
        calc
          μ.real {ω | v < Xm ω ^ 2 / K ^ 2}
            ≤ μ.real ({ω | t ≤ Xm ω} ∪ {ω | t ≤ -Xm ω}) := measureReal_mono h_sub
          _ ≤ μ.real {ω | t ≤ Xm ω} + μ.real {ω | t ≤ -Xm ω} := measureReal_union_le _ _
          _ ≤ Real.exp (-(3 * v)) + Real.exp (-(3 * v)) := add_le_add h_pos h_neg
          _ = 2 * Real.exp (-(3 * v)) := by ring
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal h_real
    have h_int_le : ∫⁻ v in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp v) * μ {ω | v < Xm ω ^ 2 / K ^ 2} ≤ 1 := by
      calc
        ∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp v) * μ {ω | v < Xm ω ^ 2 / K ^ 2}
          ≤ ∫⁻ v in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (Real.exp v) * ENNReal.ofReal (2 * Real.exp (-(3 * v))) :=
            setLIntegral_mono' measurableSet_Ioi
              fun v hv ↦ mul_le_mul_right (h_tail v hv) _
        _ = ∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.exp (-(2 * v))) := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
            congr 1
            rw [mul_left_comm, ← Real.exp_add]
            congr 2; ring
        _ = ENNReal.ofReal (∫ v in Set.Ioi (0 : ℝ), 2 * Real.exp (-(2 * v))) := by
            have hint : IntegrableOn (fun v : ℝ ↦ 2 * Real.exp (-(2 * v))) (Set.Ioi 0) := by
              have h := integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0
              have h' : (fun v : ℝ ↦ Real.exp (-(2 * v))) = fun v ↦ Real.exp (-2 * v) := by
                ext v; congr 1; ring
              rw [← h'] at h
              exact h.const_mul 2
            exact (ofReal_integral_eq_lintegral_ofReal hint
              (ae_of_all _ fun _ ↦ by positivity)).symm
        _ = 1 := by
            have hval : ∫ v in Set.Ioi (0 : ℝ), Real.exp (-2 * v) = 1 / 2 := by
              rw [integral_exp_mul_Ioi (a := -2) (by norm_num) 0]
              norm_num
            have h_eq : (fun v : ℝ ↦ 2 * Real.exp (-(2 * v))) =
                fun v ↦ 2 * Real.exp (-2 * v) := by
              ext v; congr 2; ring
            rw [h_eq, integral_const_mul, hval]
            norm_num
    calc
      1 + ∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp v) * μ {ω | v < Xm ω ^ 2 / K ^ 2}
        ≤ 1 + 1 := add_le_add_right h_int_le 1
      _ = 2 := by norm_num

private lemma tendsto_sum_ennreal {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ≥0∞} {l : ι → ℝ≥0∞}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Sums of independent mean-zero sub-Gaussian random variables (`subg_sum`, `main.tex:305-309`):
with absolute constant `C = 48`, for independent mean-zero random variables `X 0, ..., X (n - 1)`,
`(subGaussianNorm (∑ i, X i) μ) ^ 2 ≤ 48 * ∑ i, (subGaussianNorm (X i) μ) ^ 2`. -/
theorem subGaussianNorm_sum_sq_le [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X μ)
    (h_meas : ∀ i, AEMeasurable (X i) μ)
    (h_mean : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    subGaussianNorm (fun ω ↦ ∑ i : Fin n, X i ω) μ ^ 2 ≤
      48 * ∑ i : Fin n, subGaussianNorm (X i) μ ^ 2 := by
  by_cases h_top : ∃ i : Fin n, subGaussianNorm (X i) μ = ⊤
  · obtain ⟨i, hi⟩ := h_top
    have h_sum_top : ∑ j : Fin n, subGaussianNorm (X j) μ ^ 2 = ⊤ :=
      top_unique <| by
        calc
          ⊤ = subGaussianNorm (X i) μ ^ 2 := by simp [hi]
          _ ≤ ∑ j : Fin n, subGaussianNorm (X j) μ ^ 2 :=
            Finset.single_le_sum (f := fun j ↦ subGaussianNorm (X j) μ ^ 2)
              (fun _ _ ↦ zero_le) (Finset.mem_univ i)
    rw [h_sum_top, ENNReal.mul_top (by norm_num)]
    exact le_top
  push Not at h_top
  have h_eps : ∀ ε : ℝ, 0 < ε →
      subGaussianNorm (fun ω ↦ ∑ i : Fin n, X i ω) μ ^ 2 ≤
        48 * ∑ i : Fin n, ENNReal.ofReal (((subGaussianNorm (X i) μ).toReal + ε) ^ 2) := by
    intro ε hε
    let K : Fin n → ℝ := fun i ↦ (subGaussianNorm (X i) μ).toReal + ε
    have hK_pos : ∀ i, 0 < K i := fun i ↦ add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε
    have hK_lt : ∀ i, subGaussianNorm (X i) μ < ENNReal.ofReal (K i) := fun i ↦ by
      rw [← ENNReal.ofReal_toReal (h_top i)]
      exact ENNReal.ofReal_lt_ofReal_iff (hK_pos i) |>.mpr (by simp [K, hε])
    let c : Fin n → ℝ≥0 := fun i ↦ ⟨8 * K i ^ 2, by positivity⟩
    have h_subG : ∀ i, HasSubgaussianMGF (X i) (c i) μ := fun i ↦
      hasSubgaussianMGF_of_mean_zero_lintegral_le (h_meas i) (hK_pos i) (h_mean i)
        (lintegral_exp_div_sq_le_two_of_subGaussianNorm_lt (hK_pos i) (hK_lt i))
    have h_sum_subG := HasSubgaussianMGF.sum_of_iIndepFun h_indep
      (s := Finset.univ) (fun i _ ↦ h_subG i)
    have h_norm_le := subGaussianNorm_le_of_hasSubgaussianMGF h_sum_subG
    have h_sq_le : subGaussianNorm (fun ω ↦ ∑ i : Fin n, X i ω) μ ^ 2 ≤
        ENNReal.ofReal (6 * ((∑ i : Fin n, c i : ℝ≥0) : ℝ)) := by
      calc
        subGaussianNorm (fun ω ↦ ∑ i : Fin n, X i ω) μ ^ 2
          ≤ ENNReal.ofReal (Real.sqrt (6 * ((∑ i : Fin n, c i : ℝ≥0) : ℝ))) ^ 2 :=
            pow_le_pow_left' h_norm_le 2
        _ = ENNReal.ofReal (Real.sqrt (6 * ((∑ i : Fin n, c i : ℝ≥0) : ℝ)) ^ 2) := by
            rw [ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
        _ = ENNReal.ofReal (6 * ((∑ i : Fin n, c i : ℝ≥0) : ℝ)) := by
            rw [Real.sq_sqrt (by positivity)]
    refine h_sq_le.trans_eq ?_
    have h_cast : 6 * ((∑ i : Fin n, c i : ℝ≥0) : ℝ) = 48 * ∑ i : Fin n, K i ^ 2 := by
      rw [NNReal.coe_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change 6 * (8 * K i ^ 2) = 48 * K i ^ 2
      ring
    rw [h_cast, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    have h48 : ENNReal.ofReal (48 : ℝ) = 48 := by norm_num
    rw [h48]
  have h_tend : Tendsto
      (fun k : ℕ ↦ (48 : ℝ≥0∞) *
        ∑ i : Fin n,
          ENNReal.ofReal (((subGaussianNorm (X i) μ).toReal + 1 / ((k + 1 : ℕ) : ℝ)) ^ 2))
      atTop (𝓝 (48 * ∑ i : Fin n, subGaussianNorm (X i) μ ^ 2)) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr (by norm_num))
    refine tendsto_sum_ennreal Finset.univ fun i _ ↦ ?_
    have h1 : Tendsto (fun k : ℕ ↦ (subGaussianNorm (X i) μ).toReal + (1 : ℝ) / ((k + 1 : ℕ) : ℝ))
        atTop (𝓝 ((subGaussianNorm (X i) μ).toReal + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_nat_succ
    rw [add_zero] at h1
    have h2 : Tendsto
        (fun k : ℕ ↦
          ENNReal.ofReal (((subGaussianNorm (X i) μ).toReal + (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ 2))
        atTop (𝓝 (ENNReal.ofReal ((subGaussianNorm (X i) μ).toReal ^ 2))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h1.pow 2)
    simpa only [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (h_top i)] using h2
  exact ge_of_tendsto' h_tend fun k ↦ h_eps (1 / ((k + 1 : ℕ) : ℝ)) (by positivity)

end Probability

/-! ### Analytic and Operator Technical Lemmas -/

section AnalyticLemmas

/-- Derivative of `x ↦ arcsin (√x)` on `(0, 1)`. -/
theorem hasDerivAt_arcsin_sqrt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun y ↦ Real.arcsin (Real.sqrt y)) (1 / (2 * Real.sqrt (x * (1 - x)))) x := by
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsqrt_lt : Real.sqrt x < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using hx1
  have h1 : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - Real.sqrt x ^ 2)) (Real.sqrt x) :=
    Real.hasDerivAt_arcsin (by linarith) (by linarith)
  have h2 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x :=
    Real.hasDerivAt_sqrt hx0.ne'
  have hcomp := h1.comp x h2
  refine hcomp.congr_deriv ?_
  rw [Real.sq_sqrt hx0.le, Real.sqrt_mul hx0.le]
  field_simp [hsqrt_pos.ne', (Real.sqrt_pos.mpr (sub_pos.mpr hx1)).ne']

/-- Lemma `lipschitz` (`main.tex:312-317`): `x ↦ arcsin (√x)` is `(2 / √3)`-Lipschitz on
`(1 / 4, 3 / 4)` (and in fact on the closed interval `[1 / 4, 3 / 4]`). -/
theorem lipschitzOnWith_arcsin_sqrt_Icc :
    LipschitzOnWith ⟨2 / Real.sqrt 3, by positivity⟩
      (fun x ↦ Real.arcsin (Real.sqrt x)) (Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
  refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc _ _)
    (fun x hx ↦ (hasDerivAt_arcsin_sqrt (by linarith [hx.1]) (by linarith [hx.2])).hasDerivWithinAt)
    (fun x hx ↦ ?_)
  change ‖(1 : ℝ) / (2 * Real.sqrt (x * (1 - x)))‖ ≤ 2 / Real.sqrt 3
  have hx_prod : (3 : ℝ) / 16 ≤ x * (1 - x) := by
    have : (x - 1 / 2) ^ 2 ≤ (1 / 4) ^ 2 := by
      have habs : |x - 1 / 2| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    nlinarith
  have hsqrt_ge : Real.sqrt 3 / 4 ≤ Real.sqrt (x * (1 - x)) := by
    calc
      Real.sqrt 3 / 4 = Real.sqrt (3 / 16) := by
        rw [Real.sqrt_div (by norm_num), show Real.sqrt 16 = 4 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      _ ≤ Real.sqrt (x * (1 - x)) := Real.sqrt_le_sqrt hx_prod
  rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

/-- Lemma `lipschitz` (`main.tex:312-317`) on the open interval `(1 / 4, 3 / 4)`. -/
theorem lipschitzOnWith_arcsin_sqrt :
    LipschitzOnWith ⟨2 / Real.sqrt 3, by positivity⟩
      (fun x ↦ Real.arcsin (Real.sqrt x)) (Set.Ioo (1 / 4 : ℝ) (3 / 4)) :=
  lipschitzOnWith_arcsin_sqrt_Icc.mono Set.Ioo_subset_Icc_self

/-- Extended Lipschitz bound on `[1 / 8, 7 / 8]` covering boundary fluctuations near `1 / 4`
and `3 / 4` when `𝔼_ρ[M]` is close to `0` or `1`: `x ↦ arcsin (√x)` is `(4 / √7)`-Lipschitz
on `[1 / 8, 7 / 8]`. -/
theorem lipschitzOnWith_arcsin_sqrt_extended :
    LipschitzOnWith ⟨4 / Real.sqrt 7, by positivity⟩
      (fun x ↦ Real.arcsin (Real.sqrt x)) (Set.Icc (1 / 8 : ℝ) (7 / 8)) := by
  refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc _ _)
    (fun x hx ↦ (hasDerivAt_arcsin_sqrt (by linarith [hx.1]) (by linarith [hx.2])).hasDerivWithinAt)
    (fun x hx ↦ ?_)
  change ‖(1 : ℝ) / (2 * Real.sqrt (x * (1 - x)))‖ ≤ 4 / Real.sqrt 7
  have hx_prod : (7 : ℝ) / 64 ≤ x * (1 - x) := by
    have : (x - 1 / 2) ^ 2 ≤ (3 / 8) ^ 2 := by
      have habs : |x - 1 / 2| ≤ 3 / 8 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    nlinarith
  have hsqrt_ge : Real.sqrt 7 / 8 ≤ Real.sqrt (x * (1 - x)) := by
    calc
      Real.sqrt 7 / 8 = Real.sqrt (7 / 64) := by
        rw [Real.sqrt_div (by norm_num), show Real.sqrt 64 = 8 by
          rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      _ ≤ Real.sqrt (x * (1 - x)) := Real.sqrt_le_sqrt hx_prod
  rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have hsqrt7_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

/-- Estimator sensitivity on `[1 / 8, 7 / 8]`:
`|(6 / π) * arcsin(√μ) - 1 - ((6 / π) * arcsin(√p) - 1)| ≤ 3 * |μ - p|`. -/
theorem abs_shadowEstimator_sub_le {μ p : ℝ}
    (hμ : μ ∈ Set.Icc (1 / 8 : ℝ) (7 / 8)) (hp : p ∈ Set.Icc (1 / 8 : ℝ) (7 / 8)) :
    |((6 / Real.pi) * Real.arcsin (Real.sqrt μ) - 1) -
        ((6 / Real.pi) * Real.arcsin (Real.sqrt p) - 1)| ≤ 3 * |μ - p| := by
  have hlip := lipschitzOnWith_arcsin_sqrt_extended.dist_le_mul μ hμ p hp
  simp only [Real.dist_eq] at hlip
  have hconst : (6 / Real.pi) * (4 / Real.sqrt 7) ≤ 3 := by
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have h7 : (2.64 : ℝ) < Real.sqrt 7 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    nlinarith
  calc
    |((6 / Real.pi) * Real.arcsin (Real.sqrt μ) - 1) -
        ((6 / Real.pi) * Real.arcsin (Real.sqrt p) - 1)|
      = (6 / Real.pi) * |Real.arcsin (Real.sqrt μ) - Real.arcsin (Real.sqrt p)| := by
        rw [show ((6 / Real.pi) * Real.arcsin (Real.sqrt μ) - 1) -
              ((6 / Real.pi) * Real.arcsin (Real.sqrt p) - 1) =
              (6 / Real.pi) * (Real.arcsin (Real.sqrt μ) - Real.arcsin (Real.sqrt p)) by ring,
          abs_mul, abs_of_pos (by positivity)]
    _ ≤ (6 / Real.pi) * (4 / Real.sqrt 7 * |μ - p|) :=
        mul_le_mul_of_nonneg_left hlip (by positivity)
    _ = ((6 / Real.pi) * (4 / Real.sqrt 7)) * |μ - p| := by ring
    _ ≤ 3 * |μ - p| := mul_le_mul_of_nonneg_right hconst (abs_nonneg _)

/-- Operator commutator `[A, B] = A * B - B * A` (`main.tex:231`). -/
def commutator {𝔸 : Type*} [Ring 𝔸] (A B : 𝔸) : 𝔸 := A * B - B * A

/-- Expansion of the operator commutator `[A, B] = A * B - B * A`. -/
theorem commutator_eq {𝔸 : Type*} [Ring 𝔸] (A B : 𝔸) :
    commutator A B = A * B - B * A := by
  rw [commutator]

/-- Iterated adjoint action `ad_X^k(B)` in a ring. -/
def iterComm {𝔸 : Type*} [Ring 𝔸] (X : 𝔸) : ℕ → 𝔸 → 𝔸
  | 0, B => B
  | k + 1, B => commutator X (iterComm X k B)

@[simp] theorem iterComm_zero {𝔸 : Type*} [Ring 𝔸] (X B : 𝔸) :
    iterComm X 0 B = B := by rw [iterComm]

@[simp] theorem iterComm_succ {𝔸 : Type*} [Ring 𝔸] (X B : 𝔸) (k : ℕ) :
    iterComm X (k + 1) B = commutator X (iterComm X k B) := by rw [iterComm]

private lemma iterComm_eq_sum_choose {𝔸 : Type*} [Ring 𝔸] (X B : 𝔸) (n : ℕ) :
    iterComm X n B =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : 𝔸) * (X ^ k * B * (-X) ^ (n - k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterComm_succ, ih, commutator, Finset.mul_sum, Finset.sum_mul]
    have hL : ∑ k ∈ Finset.range (n + 1),
        X * ((Nat.choose n k : 𝔸) * (X ^ k * B * (-X) ^ (n - k))) =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : 𝔸) * (X ^ (k + 1) * B * (-X) ^ (n - k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, ← Nat.cast_comm, mul_assoc, ← mul_assoc X, ← mul_assoc X, ← pow_succ']
    have hR : -(∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : 𝔸) * (X ^ k * B * (-X) ^ (n - k)) * X) =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : 𝔸) * (X ^ k * B * (-X) ^ (n + 1 - k)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.sub_add_comm hk_le, pow_succ]
      simp only [mul_neg, mul_assoc]
    rw [sub_eq_add_neg, hL, hR]
    let f : ℕ → 𝔸 := fun k ↦ X ^ k * B * (-X) ^ (n + 1 - k)
    have h1 : ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : 𝔸) * (X ^ (k + 1) * B * (-X) ^ (n - k)) =
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : 𝔸) * f (k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ by simp [f]
    have h2 : ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : 𝔸) * (X ^ k * B * (-X) ^ (n + 1 - k)) =
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : 𝔸) * f k := rfl
    rw [h1, h2]
    have h_split1 : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : 𝔸) * f (k + 1) =
        (∑ k ∈ Finset.range n, (Nat.choose n k : 𝔸) * f (k + 1)) + f (n + 1) := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
    have h_split2 : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : 𝔸) * f k =
        f 0 + ∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : 𝔸) * f (k + 1) := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, add_comm]
    have h_rhs : ∑ k ∈ Finset.range (n + 2), (Nat.choose (n + 1) k : 𝔸) * f k =
        f 0 + (∑ k ∈ Finset.range n, (Nat.choose (n + 1) (k + 1) : 𝔸) * f (k + 1)) +
          f (n + 1) := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
        Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, add_comm (f 0)]
    rw [h_split1, h_split2, h_rhs]
    have h_mid : (∑ k ∈ Finset.range n, (Nat.choose n k : 𝔸) * f (k + 1)) +
        (∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : 𝔸) * f (k + 1)) =
        ∑ k ∈ Finset.range n, (Nat.choose (n + 1) (k + 1) : 𝔸) * f (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← add_mul, Nat.choose_succ_succ, Nat.cast_add]
    rw [← h_mid]
    abel

/-- Hadamard's lemma / Campbell identity (`main.tex:325`): in any complete normed `ℂ`-algebra,
`exp X * B * exp (-X) = ∑' j, (j ! : ℂ)⁻¹ • iterComm X j B`. -/
theorem exp_conj_eq_tsum_iterComm {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (X B : 𝔸) :
    NormedSpace.exp X * B * NormedSpace.exp (-X) =
      ∑' j : ℕ, ((j.factorial : ℂ)⁻¹) • iterComm X j B := by
  let u : ℕ → 𝔸 := fun k ↦ ((k.factorial : ℂ)⁻¹) • (X ^ k * B)
  let v : ℕ → 𝔸 := fun l ↦ ((l.factorial : ℂ)⁻¹) • (-X) ^ l
  let C1 : ℝ := max 1 ‖(1 : 𝔸)‖
  have hC1_ge : 1 ≤ C1 := le_max_left _ _
  have hpow_le : ∀ (Y : 𝔸) (k : ℕ), ‖Y ^ k‖ ≤ C1 * ‖Y‖ ^ k := fun Y k ↦ by
    cases k with
    | zero =>
      simp only [pow_zero, mul_one]
      exact le_max_right (1 : ℝ) ‖(1 : 𝔸)‖
    | succ k =>
      calc
        ‖Y ^ (k + 1)‖ ≤ ‖Y‖ ^ (k + 1) := norm_pow_le' Y (Nat.succ_pos k)
        _ = 1 * ‖Y‖ ^ (k + 1) := (one_mul _).symm
        _ ≤ C1 * ‖Y‖ ^ (k + 1) := mul_le_mul_of_nonneg_right hC1_ge (by positivity)
  have hX_norm_summ : Summable fun k : ℕ ↦ ‖((k.factorial : ℂ)⁻¹) • X ^ k‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((Real.summable_pow_div_factorial ‖X‖).mul_left C1)
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    calc
      (k.factorial : ℝ)⁻¹ * ‖X ^ k‖
        ≤ (k.factorial : ℝ)⁻¹ * (C1 * ‖X‖ ^ k) :=
          mul_le_mul_of_nonneg_left (hpow_le X k) (by positivity)
      _ = C1 * (‖X‖ ^ k / (k.factorial : ℝ)) := by ring
  have hX_hasSum : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • X ^ k) (NormedSpace.exp X) := by
    have htsum : NormedSpace.exp X = ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • X ^ k := by
      simp only [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    rw [htsum]
    exact hX_norm_summ.of_norm.hasSum
  have hv_norm : Summable fun l ↦ ‖v l‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
      ((Real.summable_pow_div_factorial ‖-X‖).mul_left C1)
    simp only [v, norm_smul, norm_inv, Complex.norm_natCast]
    calc
      (l.factorial : ℝ)⁻¹ * ‖(-X) ^ l‖
        ≤ (l.factorial : ℝ)⁻¹ * (C1 * ‖-X‖ ^ l) :=
          mul_le_mul_of_nonneg_left (hpow_le (-X) l) (by positivity)
      _ = C1 * (‖-X‖ ^ l / (l.factorial : ℝ)) := by ring
  have hv_sum : HasSum v (NormedSpace.exp (-X)) := by
    have htsum : NormedSpace.exp (-X) = ∑' l : ℕ, v l := by
      simp only [v, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    rw [htsum]
    exact hv_norm.of_norm.hasSum
  have hu_sum : HasSum u (NormedSpace.exp X * B) := by
    have h := hX_hasSum.mul_right B
    refine h.congr_fun fun k ↦ ?_
    simp only [u, smul_mul_assoc]
  have hu_norm : Summable fun k ↦ ‖u k‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (((Real.summable_pow_div_factorial ‖X‖).mul_left C1).mul_right ‖B‖)
    simp only [u, norm_smul, norm_inv, Complex.norm_natCast]
    calc
      (k.factorial : ℝ)⁻¹ * ‖X ^ k * B‖
        ≤ (k.factorial : ℝ)⁻¹ * (C1 * ‖X‖ ^ k * ‖B‖) :=
          mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (hpow_le X k) (norm_nonneg _)))
            (by positivity)
      _ = C1 * (‖X‖ ^ k / (k.factorial : ℝ)) * ‖B‖ := by ring
  have hprod : HasSum (fun n ↦ ∑ k ∈ Finset.range (n + 1), u k * v (n - k))
      (NormedSpace.exp X * B * NormedSpace.exp (-X)) := by
    rw [← hu_sum.tsum_eq, ← hv_sum.tsum_eq]
    exact hasSum_sum_range_mul_of_summable_norm hu_norm hv_norm
  have hterm : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), u k * v (n - k)) =
      ((n.factorial : ℂ)⁻¹) • iterComm X n B := fun n ↦ by
    rw [iterComm_eq_sum_choose, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [u, v, smul_mul_smul_comm, mul_assoc]
    have hcoeff : ((k.factorial : ℂ)⁻¹ * ((n - k).factorial : ℂ)⁻¹) =
        ((n.factorial : ℂ)⁻¹) * (Nat.choose n k : ℂ) := by
      have hfac := Nat.choose_mul_factorial_mul_factorial hk_le
      have hfacC : (Nat.choose n k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
          (n.factorial : ℂ) := by exact_mod_cast hfac
      have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hnk0 : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [← hfacC]
      have hch0 : (Nat.choose n k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
      field_simp [hk0, hnk0, hch0]
    rw [hcoeff, mul_smul]
    simp only [Algebra.smul_def, map_natCast]
  rw [(hprod.congr_fun fun n ↦ (hterm n).symm).tsum_eq]

/-- Norm bound on iterated commutators: `‖iterComm X (j + 2) B‖ ≤ (2 * ‖X‖) ^ j * ‖[X, [X, B]]‖`. -/
theorem norm_iterComm_add_two_le {𝔸 : Type*} [NormedRing 𝔸] (X B : 𝔸) (j : ℕ) :
    ‖iterComm X (j + 2) B‖ ≤ (2 * ‖X‖) ^ j * ‖commutator X (commutator X B)‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : ‖commutator X (iterComm X (j + 2) B)‖ ≤
        (2 * ‖X‖) * ‖iterComm X (j + 2) B‖ := by
      calc
        ‖X * iterComm X (j + 2) B - iterComm X (j + 2) B * X‖
          ≤ ‖X * iterComm X (j + 2) B‖ + ‖iterComm X (j + 2) B * X‖ := norm_sub_le _ _
        _ ≤ ‖X‖ * ‖iterComm X (j + 2) B‖ + ‖iterComm X (j + 2) B‖ * ‖X‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = (2 * ‖X‖) * ‖iterComm X (j + 2) B‖ := by ring
    calc
      ‖iterComm X (j + 3) B‖ ≤ (2 * ‖X‖) * ‖iterComm X (j + 2) B‖ := hstep
      _ ≤ (2 * ‖X‖) * ((2 * ‖X‖) ^ j * ‖commutator X (commutator X B)‖) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (2 * ‖X‖) ^ (j + 1) * ‖commutator X (commutator X B)‖ := by ring

/-- General radius conjugation remainder bound in any complete normed `ℂ`-algebra:
for `‖A‖ ≤ R` with `0 < R`,
`‖exp (iA) B exp (-iA) - B - i [A, B]‖ ≤ ‖[A, [A, B]]‖ * ((exp (2R) - 1 - 2R) / (4 R ^ 2))`. -/
theorem norm_exp_conj_sub_sub_commutator_le_of_norm_le {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {A B : 𝔸} {R : ℝ} (hR : 0 < R) (hA : ‖A‖ ≤ R) :
    ‖NormedSpace.exp (Complex.I • A) * B * NormedSpace.exp (-(Complex.I • A)) -
        B - Complex.I • commutator A B‖ ≤
      ‖commutator A (commutator A B)‖ * ((Real.exp (2 * R) - 1 - 2 * R) / (4 * R ^ 2)) := by
  let X : 𝔸 := Complex.I • A
  have hX_norm : ‖X‖ ≤ R := by
    calc
      ‖X‖ = ‖Complex.I‖ * ‖A‖ := norm_smul Complex.I A
      _ = ‖A‖ := by simp
      _ ≤ R := hA
  have hcomm1 : commutator X B = Complex.I • commutator A B := by
    simp [X, commutator, smul_sub]
  have hcomm2 : ‖commutator X (commutator X B)‖ = ‖commutator A (commutator A B)‖ := by
    have h2 : commutator X (commutator X B) = (-1 : ℂ) • commutator A (commutator A B) := by
      rw [hcomm1]
      change (Complex.I • A) * (Complex.I • commutator A B) -
          (Complex.I • commutator A B) * (Complex.I • A) =
        (-1 : ℂ) • (A * commutator A B - commutator A B * A)
      rw [smul_mul_smul_comm, smul_mul_smul_comm, Complex.I_mul_I, ← smul_sub]
    rw [h2, norm_smul]
    simp
  have h_summ : Summable fun j : ℕ ↦ ‖((j.factorial : ℂ)⁻¹) • iterComm X j B‖ := by
    have h_dom : Summable fun j : ℕ ↦ (2 * R) ^ j / (j.factorial : ℝ) * ‖B‖ :=
      (Real.summable_pow_div_factorial (2 * R)).mul_right ‖B‖
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) h_dom
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have h_iter : ∀ k, ‖iterComm X k B‖ ≤ (2 * R) ^ k * ‖B‖ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : ‖commutator X (iterComm X k B)‖ ≤ (2 * R) * ‖iterComm X k B‖ := by
          calc
            ‖X * iterComm X k B - iterComm X k B * X‖
              ≤ ‖X‖ * ‖iterComm X k B‖ + ‖iterComm X k B‖ * ‖X‖ :=
                (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
            _ ≤ R * ‖iterComm X k B‖ + ‖iterComm X k B‖ * R := by gcongr
            _ = (2 * R) * ‖iterComm X k B‖ := by ring
        calc
          ‖iterComm X (k + 1) B‖ ≤ (2 * R) * ‖iterComm X k B‖ := hstep
          _ ≤ (2 * R) * ((2 * R) ^ k * ‖B‖) := mul_le_mul_of_nonneg_left ih (by positivity)
          _ = (2 * R) ^ (k + 1) * ‖B‖ := by ring
    calc
      (j.factorial : ℝ)⁻¹ * ‖iterComm X j B‖
        ≤ (j.factorial : ℝ)⁻¹ * ((2 * R) ^ j * ‖B‖) :=
          mul_le_mul_of_nonneg_left (h_iter j) (by positivity)
      _ = (2 * R) ^ j / (j.factorial : ℝ) * ‖B‖ := by ring
  have h_tsum := exp_conj_eq_tsum_iterComm X B
  have h_split := h_summ.of_norm.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h_split
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, iterComm_zero,
    Nat.factorial_one, iterComm_succ, hcomm1] at h_split
  have h_rem : NormedSpace.exp X * B * NormedSpace.exp (-X) - B - Complex.I • commutator A B =
      ∑' j : ℕ, (((j + 2).factorial : ℂ)⁻¹) • iterComm X (j + 2) B := by
    rw [h_tsum, ← h_split]
    abel
  rw [h_rem]
  have h_summ_tail : Summable fun j : ℕ ↦
      (2 * R) ^ j / ((j + 2).factorial : ℝ) * ‖commutator A (commutator A B)‖ := by
    have h1 := ((Real.summable_pow_div_factorial (2 * R)).comp_injective
      (add_left_injective 2)).mul_left ((2 * R) ^ 2)⁻¹
    refine (h1.mul_right ‖commutator A (commutator A B)‖).congr fun j ↦ ?_
    simp only [Function.comp_apply, pow_add]
    field_simp [hR.ne']
  have h_tail_sum : (∑' j : ℕ, (2 * R) ^ j / ((j + 2).factorial : ℝ)) =
      (Real.exp (2 * R) - 1 - 2 * R) / (4 * R ^ 2) := by
    have h_exp : HasSum (fun n : ℕ ↦ (2 * R) ^ n / (n.factorial : ℝ)) (Real.exp (2 * R)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (2 * R)
    have h_s := (Real.summable_pow_div_factorial (2 * R)).sum_add_tsum_nat_add 2
    rw [h_exp.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at h_s
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_one] at h_s
    have h_tail_eq : (∑' j : ℕ, (2 * R) ^ (j + 2) / ((j + 2).factorial : ℝ)) =
        (4 * R ^ 2) * ∑' j : ℕ, (2 * R) ^ j / ((j + 2).factorial : ℝ) := by
      rw [← tsum_mul_left]
      congr 1; ext j
      rw [pow_add]
      ring
    rw [h_tail_eq] at h_s
    have h4R : (4 : ℝ) * R ^ 2 ≠ 0 := by positivity
    field_simp [h4R]
    linarith
  have h_norm_le : ‖∑' j : ℕ, (((j + 2).factorial : ℂ)⁻¹) • iterComm X (j + 2) B‖ ≤
      ∑' j : ℕ, (2 * R) ^ j / ((j + 2).factorial : ℝ) * ‖commutator A (commutator A B)‖ := by
    refine (norm_tsum_le_tsum_norm (h_summ.comp_injective (add_left_injective 2))).trans ?_
    refine Summable.tsum_le_tsum (fun j ↦ ?_) (h_summ.comp_injective (add_left_injective 2))
      h_summ_tail
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have h1 := norm_iterComm_add_two_le X B j
    rw [hcomm2] at h1
    have h2 : (2 * ‖X‖) ^ j ≤ (2 * R) ^ j :=
      pow_le_pow_left₀ (by positivity) (by linarith) j
    calc
      ((j + 2).factorial : ℝ)⁻¹ * ‖iterComm X (j + 2) B‖
        ≤ ((j + 2).factorial : ℝ)⁻¹ * ((2 * ‖X‖) ^ j * ‖commutator A (commutator A B)‖) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ((j + 2).factorial : ℝ)⁻¹ * ((2 * R) ^ j * ‖commutator A (commutator A B)‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity)
      _ = (2 * R) ^ j / ((j + 2).factorial : ℝ) * ‖commutator A (commutator A B)‖ := by ring
  rw [tsum_mul_right, h_tail_sum, mul_comm] at h_norm_le
  exact h_norm_le

/-- Lemma `lem_conjugate_bound` (`main.tex:319-335`): for Hermitian operators `A, B` on a finite
Hilbert space with `‖A‖ ≤ 1` (Euclidean operator norm),
`‖exp (i A) * B * exp (-i A) - B - i [A, B]‖ ≤ ‖[A, [A, B]]‖ * ((exp 2 - 3) / 4)`. -/
theorem norm_exp_conj_sub_sub_commutator_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (_hA_herm : A.IsHermitian) (_hB_herm : B.IsHermitian)
    (hA : ‖A‖ ≤ 1) :
    ‖NormedSpace.exp (Complex.I • A) * B * NormedSpace.exp (-(Complex.I • A)) -
        B - Complex.I • commutator A B‖ ≤
      ‖commutator A (commutator A B)‖ * ((Real.exp 2 - 3) / 4) := by
  have h := norm_exp_conj_sub_sub_commutator_le_of_norm_le (A := A) (B := B) (R := 1) one_pos hA
  have hconst : (Real.exp (2 * 1) - 1 - 2 * 1) / (4 * 1 ^ 2) = (Real.exp 2 - 3) / 4 := by
    norm_num
    ring
  rwa [hconst] at h

/-- Counterexample refuting the literal transposed-exponent display of Lemma `lem_cos_bound`
(`main.tex:336-340`, `arXiv:2411.01420`): at `x = π / 2 ∈ [-π / 2, π / 2]`, BOTH literal
inequalities `cos x ≤ 1 - x ^ 2 / 2 + x ^ 2 / 24` and
`1 - x ^ 2 / 2 + x ^ 2 / 24 ≤ 1 - x ^ 4 / 4` are false. -/
theorem lem_cos_bound_literal_false :
    ∃ x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
      ¬ (Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 2 / 24) ∧
      ¬ (1 - x ^ 2 / 2 + x ^ 2 / 24 ≤ 1 - x ^ 4 / 4) := by
  refine ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], le_rfl⟩, ?_, ?_⟩
  · rw [Real.cos_pi_div_two]
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    nlinarith
  · have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hsq : (2.4 : ℝ) < (Real.pi / 2) ^ 2 := by nlinarith
    have h4 : (Real.pi / 2) ^ 4 = ((Real.pi / 2) ^ 2) ^ 2 := by ring
    nlinarith

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf0 : f 0 = 0)
    (hf'_nonneg : ∀ y, 0 ≤ y → 0 ≤ f' y) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hf y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hf y).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by
        rw [(hf y).deriv]
        have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
        exact hf'_nonneg y hy0)
  have h := hm (le_refl (0 : ℝ)) ht ht
  rwa [hf0] at h

/-- Repaired Lemma `lem_cos_bound` (`main.tex:336-348`, matching the paper's proof and usage at
`main.tex:344-347,756`): for `x ∈ [-π / 2, π / 2]`,
`cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 ≤ 1 - x ^ 2 / 4`. -/
theorem cos_le_quadratic_quartic_le {x : ℝ} (hx : x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 ∧ 1 - x ^ 2 / 2 + x ^ 4 / 24 ≤ 1 - x ^ 2 / 4 := by
  constructor
  · suffices h_nonneg : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 by
      rcases le_total 0 x with h0 | h0
      · exact h_nonneg x h0
      · have h := h_nonneg (-x) (neg_nonneg.mpr h0)
        simpa [Real.cos_neg, show (-x) ^ 4 = x ^ 4 by ring] using h
    intro t ht
    have h1 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u - Real.sin u := fun u hu ↦
      nonneg_of_hasDerivAt_nonneg (f := fun s ↦ s - Real.sin s) (f' := fun y ↦ 1 - Real.cos y)
        (fun y ↦ (hasDerivAt_id y).sub (Real.hasDerivAt_sin y))
        (by simp) (fun y _ ↦ by linarith [Real.cos_le_one y]) hu
    have h2 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 2 / 2 - 1 + Real.cos u := fun u hu ↦
      nonneg_of_hasDerivAt_nonneg (f := fun s ↦ s ^ 2 / 2 - 1 + Real.cos s)
        (f' := fun y ↦ y - Real.sin y)
        (fun y ↦ by
          have hd := (((hasDerivAt_pow 2 y).div_const 2).sub_const 1).add (Real.hasDerivAt_cos y)
          refine hd.congr_deriv ?_
          norm_num; ring)
        (by simp) (fun y hy ↦ by linarith [h1 y hy]) hu
    have h3 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 3 / 6 - u + Real.sin u := fun u hu ↦
      nonneg_of_hasDerivAt_nonneg (f := fun s ↦ s ^ 3 / 6 - s + Real.sin s)
        (f' := fun y ↦ y ^ 2 / 2 - 1 + Real.cos y)
        (fun y ↦ by
          have hd := (((hasDerivAt_pow 3 y).div_const 6).sub (hasDerivAt_id y)).add
            (Real.hasDerivAt_sin y)
          refine hd.congr_deriv ?_
          norm_num; ring)
        (by simp) (fun y hy ↦ by linarith [h2 y hy]) hu
    have h4 : 0 ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t :=
      nonneg_of_hasDerivAt_nonneg (f := fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s)
        (f' := fun y ↦ y ^ 3 / 6 - y + Real.sin y)
        (fun y ↦ by
          have hd := (((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
            ((hasDerivAt_pow 4 y).div_const 24)).sub (Real.hasDerivAt_cos y)
          refine hd.congr_deriv ?_
          norm_num; ring)
        (by simp) (fun y hy ↦ by linarith [h3 y hy]) ht
    linarith
  · have hpi : Real.pi < 4 := Real.pi_lt_four
    have hx_abs : |x| ≤ Real.pi / 2 := abs_le.mpr hx
    have hx_sq : x ^ 2 ≤ 4 := by
      have h1 : x ^ 2 ≤ (Real.pi / 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
      nlinarith [Real.pi_pos]
    have h4 : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    nlinarith [sq_nonneg x]

/-- Lemma `lem_e-x_bound` (`main.tex:349-356`): for `x ≥ 0`,
`exp (-x) ≤ 1 - x + x ^ 2 / 2`. -/
theorem exp_neg_le_one_sub_add_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u - 1 + Real.exp (-u) := fun u hu ↦
    nonneg_of_hasDerivAt_nonneg (f := fun s ↦ s - 1 + Real.exp (-s))
      (f' := fun y ↦ 1 - Real.exp (-y))
      (fun y ↦ by
        have hd := ((hasDerivAt_id y).sub_const 1).add (hasDerivAt_neg y).exp
        refine hd.congr_deriv ?_
        ring)
      (by simp)
      (fun y hy ↦ by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)]) hu
  have h2 : 0 ≤ 1 - x + x ^ 2 / 2 - Real.exp (-x) :=
    nonneg_of_hasDerivAt_nonneg (f := fun s ↦ 1 - s + s ^ 2 / 2 - Real.exp (-s))
      (f' := fun y ↦ y - 1 + Real.exp (-y))
      (fun y ↦ by
        have hd := (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).add
          ((hasDerivAt_pow 2 y).div_const 2)).sub (hasDerivAt_neg y).exp
        refine hd.congr_deriv ?_
        norm_num; ring)
      (by simp) (fun y hy ↦ by linarith [h1 y hy]) hx
  linarith

end AnalyticLemmas

end Papers.arxiv_2411_01420
