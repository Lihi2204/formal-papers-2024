module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toon Ingelaere, Vince Maes, Giovanni
   Samaey, "Cell Escape Probabilities for Markov Processes on a Grid", arXiv:2404.00314 (v1),
   https://arxiv.org/abs/2404.00314v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2404_00314.GeneralFramework

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Monte Carlo Estimator, Cell Transition Probabilities, and Verification Geometries

Formalization of Section 4 (Monte Carlo algorithm and statistical error), Section 5 (Table 1
verification geometries and $n$-dimensional Wiener step density), and Appendix A (one-dimensional
transition probabilities and regular grid translation invariance) of Toon Ingelaere, Vince Maes,
and Giovanni Samaey, *Cell Escape Probabilities for Markov Processes on a Grid*
(`arXiv:2404.00314v1`).

## Main declarations

- `Papers.arxiv_2404_00314.escapeIndicator`,
  `Papers.arxiv_2404_00314.mcEscapeEstimate`: single-particle escape indicator and
  $N$-particle Monte Carlo escape probability estimator (Algorithm 1).
- `Papers.arxiv_2404_00314.integral_mcEscapeEstimate`: unbiasedness of the Monte Carlo
  escape probability estimator.
- `Papers.arxiv_2404_00314.variance_mcEscapeEstimate`,
  `Papers.arxiv_2404_00314.stdError_mcEscapeEstimate`: exact variance
  $p(1 - p) / N$ and statistical error $\sqrt{p(1 - p) / N}$ (`\eqref{eq:stat_error}`).
- `Papers.arxiv_2404_00314.volume_real_Icc_inter_translateBack_Icc`,
  `Papers.arxiv_2404_00314.condTransitionProb_Icc`: one-dimensional interval transition
  intersection length and conditional transition probability (Appendix A).
- `Papers.arxiv_2404_00314.condTransitionProb_affineTransform_translate`: translation
  invariance of conditional transition probabilities on regular affine grids (Remark 3).
- `Papers.arxiv_2404_00314.table1TriangleMatrix`,
  `Papers.arxiv_2404_00314.table1ParallelogramMatrix`,
  `Papers.arxiv_2404_00314.table1TetrahedronMatrix`,
  `Papers.arxiv_2404_00314.table1ParallelepipedMatrix`: concrete non-degenerate geometries
  from Table 1.
- `Papers.arxiv_2404_00314.wienerStepDensity`: isotropic $n$-dimensional Wiener process
  increment density.

## Source correspondence

- Section 4: Algorithm 1, unbiasedness (line 512),
  and statistical error formula `\eqref{eq:stat_error}`.
- Section 5: Table 1 and Wiener
  step density (`\label{ex:wiener}`, line 549).
- Appendix A: 1D interval transition length (lines 692–695),
  conditional transition probability (lines 699–702), and Remark 3 (line 714).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_00314

open MeasureTheory ProbabilityTheory Set

section MonteCarloEstimator

/-- Indicator function $\mathbf{1}_{y \notin C}$ equal to $1$ if a particle position $y$ lies
outside the cell $C$ and $0$ otherwise. -/
noncomputable def escapeIndicator {E : Type*} (C : Set E) (y : E) : ℝ :=
  Cᶜ.indicator (fun _ ↦ (1 : ℝ)) y

lemma escapeIndicator_def {E : Type*} (C : Set E) (y : E) :
    escapeIndicator C y = Cᶜ.indicator (fun _ ↦ (1 : ℝ)) y := rfl

lemma escapeIndicator_nonneg {E : Type*} (C : Set E) (y : E) :
    0 ≤ escapeIndicator C y :=
  indicator_nonneg (fun _ _ ↦ zero_le_one) y

lemma escapeIndicator_le_one {E : Type*} (C : Set E) (y : E) :
    escapeIndicator C y ≤ 1 :=
  indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) y

lemma measurable_escapeIndicator {E : Type*} [MeasurableSpace E]
    {C : Set E} (hC : MeasurableSet C) :
    Measurable (escapeIndicator C) :=
  measurable_const.indicator hC.compl

/-- Monte Carlo escape probability estimator $\hat{P}_N = \frac{1}{N} \sum_{n=1}^N
\mathbf{1}_{\{Y_n \notin C\}}$ (Algorithm 1). -/
noncomputable def mcEscapeEstimate {Ω E : Type*} (N : ℕ) (C : Set E)
    (Y : Fin N → Ω → E) (ω : Ω) : ℝ :=
  (∑ n : Fin N, escapeIndicator C (Y n ω)) / (N : ℝ)

lemma mcEscapeEstimate_def {Ω E : Type*} (N : ℕ) (C : Set E) (Y : Fin N → Ω → E) (ω : Ω) :
    mcEscapeEstimate N C Y ω = (∑ n : Fin N, escapeIndicator C (Y n ω)) / (N : ℝ) := rfl

lemma mcEscapeEstimate_nonneg {Ω E : Type*} (N : ℕ) (C : Set E) (Y : Fin N → Ω → E) (ω : Ω) :
    0 ≤ mcEscapeEstimate N C Y ω :=
  div_nonneg (Finset.sum_nonneg fun n _ ↦ escapeIndicator_nonneg C (Y n ω)) (Nat.cast_nonneg N)

lemma mcEscapeEstimate_le_one {Ω E : Type*} {N : ℕ} (hN : 0 < N) (C : Set E)
    (Y : Fin N → Ω → E) (ω : Ω) :
    mcEscapeEstimate N C Y ω ≤ 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [mcEscapeEstimate_def, div_le_one hN_pos]
  calc
    ∑ n : Fin N, escapeIndicator C (Y n ω) ≤ ∑ _n : Fin N, (1 : ℝ) :=
      Finset.sum_le_sum fun n _ ↦ escapeIndicator_le_one C (Y n ω)
    _ = (N : ℝ) := by simp

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

lemma memLp_escapeIndicator (P : Measure Ω) [IsFiniteMeasure P]
    {C : Set E} (hC : MeasurableSet C) {Y₀ : Ω → E} (hY₀ : Measurable Y₀) (p : ENNReal) :
    MemLp (fun ω ↦ escapeIndicator C (Y₀ ω)) p P := by
  refine MemLp.of_bound ((measurable_escapeIndicator hC).comp hY₀).aestronglyMeasurable 1 ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (escapeIndicator_nonneg C (Y₀ ω))]
  exact escapeIndicator_le_one C (Y₀ ω)

/-- Expectation of a single particle's escape indicator equals the true escape probability
$p = P(Y_0 \notin C)$. -/
theorem integral_escapeIndicator (P : Measure Ω)
    {C : Set E} (hC : MeasurableSet C) {Y₀ : Ω → E} (hY₀ : Measurable Y₀) :
    ∫ ω, escapeIndicator C (Y₀ ω) ∂P = P.real (Y₀ ⁻¹' Cᶜ) := by
  have h_eq : (fun ω ↦ escapeIndicator C (Y₀ ω)) =
      (Y₀ ⁻¹' Cᶜ).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    rfl
  rw [h_eq, integral_indicator (hY₀ hC.compl), setIntegral_const, smul_eq_mul, mul_one]

/-- Variance of a single Bernoulli escape indicator equals $p(1 - p)$ where
$p = P(Y_0 \notin C)$. -/
theorem variance_escapeIndicator (P : Measure Ω) [IsProbabilityMeasure P]
    {C : Set E} (hC : MeasurableSet C) {Y₀ : Ω → E} (hY₀ : Measurable Y₀) :
    ProbabilityTheory.variance (fun ω ↦ escapeIndicator C (Y₀ ω)) P =
      P.real (Y₀ ⁻¹' Cᶜ) * (1 - P.real (Y₀ ⁻¹' Cᶜ)) := by
  have h_mem : MemLp (fun ω ↦ escapeIndicator C (Y₀ ω)) 2 P :=
    memLp_escapeIndicator P hC hY₀ 2
  rw [variance_eq_sub h_mem, integral_escapeIndicator P hC hY₀]
  have h_sq : (fun ω ↦ (escapeIndicator C (Y₀ ω)) ^ 2) =
      fun ω ↦ escapeIndicator C (Y₀ ω) := by
    ext ω
    by_cases hω : Y₀ ω ∈ Cᶜ <;> simp [escapeIndicator, hω]
  simp only [Pi.pow_apply]
  rw [h_sq, integral_escapeIndicator P hC hY₀]
  ring

/-- Unbiasedness of the $N$-particle Monte Carlo escape probability estimator
(Section 4, line 512): $\mathbb{E}[\hat{P}_N] = P(Y_0 \notin C)$. -/
theorem integral_mcEscapeEstimate (P : Measure Ω) [IsFiniteMeasure P]
    {N : ℕ} (hN : 0 < N) {C : Set E} (hC : MeasurableSet C)
    {Y₀ : Ω → E} (hY₀ : Measurable Y₀)
    {Y : Fin N → Ω → E} (hY_meas : ∀ n, Measurable (Y n))
    (hY_ident : ∀ n, P.map (Y n) = P.map Y₀) :
    ∫ ω, mcEscapeEstimate N C Y ω ∂P = P.real (Y₀ ⁻¹' Cᶜ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [mcEscapeEstimate_def, div_eq_inv_mul]
  rw [integral_const_mul, integral_finsetSum _ fun n _ ↦
    (memLp_escapeIndicator P hC (hY_meas n) 1).integrable le_rfl]
  have h_each : ∀ n : Fin N, ∫ ω, escapeIndicator C (Y n ω) ∂P = P.real (Y₀ ⁻¹' Cᶜ) := by
    intro n
    rw [integral_escapeIndicator P hC (hY_meas n), measureReal_def, measureReal_def,
      ← Measure.map_apply (hY_meas n) hC.compl, hY_ident n,
      Measure.map_apply hY₀ hC.compl]
  simp_rw [h_each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]

/-- Exact variance of the $N$-particle Monte Carlo estimator for i.i.d. particle trials:
$\mathrm{Var}(\hat{P}_N) = \frac{p(1 - p)}{N}$. -/
theorem variance_mcEscapeEstimate (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 0 < N) {C : Set E} (hC : MeasurableSet C)
    {Y₀ : Ω → E} (hY₀ : Measurable Y₀)
    {Y : Fin N → Ω → E} (hY_meas : ∀ n, Measurable (Y n))
    (hY_ident : ∀ n, P.map (Y n) = P.map Y₀)
    (hY_indep : iIndepFun Y P) :
    ProbabilityTheory.variance (mcEscapeEstimate N C Y) P =
      (P.real (Y₀ ⁻¹' Cᶜ) * (1 - P.real (Y₀ ⁻¹' Cᶜ))) / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h_fun : mcEscapeEstimate N C Y =
      (N : ℝ)⁻¹ • ∑ n : Fin N, fun ω ↦ escapeIndicator C (Y n ω) := by
    ext ω
    simp [mcEscapeEstimate_def, div_eq_inv_mul]
  rw [h_fun, variance_smul]
  have h_ind_ind : iIndepFun (fun n ω ↦ escapeIndicator C (Y n ω)) P :=
    hY_indep.comp (fun _ ↦ escapeIndicator C) (fun _ ↦ measurable_escapeIndicator hC)
  rw [IndepFun.variance_sum (fun n _ ↦ memLp_escapeIndicator P hC (hY_meas n) 2)
    (fun i _ j _ hij ↦ h_ind_ind.indepFun hij)]
  have h_var_each : ∀ n : Fin N,
      ProbabilityTheory.variance (fun ω ↦ escapeIndicator C (Y n ω)) P =
        P.real (Y₀ ⁻¹' Cᶜ) * (1 - P.real (Y₀ ⁻¹' Cᶜ)) := by
    intro n
    rw [variance_escapeIndicator P hC (hY_meas n), measureReal_def, measureReal_def,
      ← Measure.map_apply (hY_meas n) hC.compl, hY_ident n,
      Measure.map_apply hY₀ hC.compl]
  simp_rw [h_var_each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]

/-- Theoretical statistical error of the Monte Carlo escape probability estimator
(`\eqref{eq:stat_error}`):
$|E_s| = \sqrt{\mathrm{Var}(\hat{P}_N)} = \sqrt{\frac{1}{N} \cdot p \cdot (1 - p)}$. -/
theorem stdError_mcEscapeEstimate (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 0 < N) {C : Set E} (hC : MeasurableSet C)
    {Y₀ : Ω → E} (hY₀ : Measurable Y₀)
    {Y : Fin N → Ω → E} (hY_meas : ∀ n, Measurable (Y n))
    (hY_ident : ∀ n, P.map (Y n) = P.map Y₀)
    (hY_indep : iIndepFun Y P) :
    Real.sqrt (ProbabilityTheory.variance (mcEscapeEstimate N C Y) P) =
      Real.sqrt ((1 / (N : ℝ)) * P.real (Y₀ ⁻¹' Cᶜ) * (1 - P.real (Y₀ ⁻¹' Cᶜ))) := by
  rw [variance_mcEscapeEstimate P hN hC hY₀ hY_meas hY_ident hY_indep]
  congr 1
  ring

end MonteCarloEstimator

section TransitionProbabilities1D

/-- Set-theoretic intersection of two 1D intervals $[a, b]$ and $[c, d] - \delta$. -/
lemma Icc_inter_translateBack_Icc (a b c d δ : ℝ) :
    Icc a b ∩ translateBack (Icc c d) δ =
      Icc (max a (c - δ)) (min b (d - δ)) := by
  ext x
  simp only [mem_inter_iff, mem_translateBack, mem_Icc, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
  · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
    exact ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩

/-- Intersection length between two 1D linear cells $\Omega_1 = [a, b]$ and $\Omega_2 = [c, d]$
(Appendix A, lines 692–695):
$V([a, b] \cap ([c, d] - \Delta x))
  = \text{if } c - b \le \Delta x \le d - a \text{ then }
    |\min(b, d - \Delta x) - \max(a, c - \Delta x)| \text{ else } 0$. -/
theorem volume_real_Icc_inter_translateBack_Icc {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (δ : ℝ) :
    volume.real (Icc a b ∩ translateBack (Icc c d) δ) =
      if c - b ≤ δ ∧ δ ≤ d - a then
        |min b (d - δ) - max a (c - δ)|
      else 0 := by
  rw [Icc_inter_translateBack_Icc, measureReal_def, Real.volume_Icc]
  split_ifs with hδ
  · have h_nonneg : 0 ≤ min b (d - δ) - max a (c - δ) := by
      rcases hδ with ⟨h1, h2⟩
      simp only [sub_nonneg, max_le_iff, le_min_iff]
      exact ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [abs_of_nonneg h_nonneg, ENNReal.toReal_ofReal h_nonneg]
  · have h_le : min b (d - δ) - max a (c - δ) ≤ 0 := by
      by_cases h1 : c - b ≤ δ
      · have h2 : d - a < δ := lt_of_not_ge fun h2 ↦ hδ ⟨h1, h2⟩
        have : d - δ ≤ a := by linarith
        have : min b (d - δ) ≤ d - δ := min_le_right _ _
        have : a ≤ max a (c - δ) := le_max_left _ _
        linarith
      · have : b ≤ c - δ := by linarith
        have : min b (d - δ) ≤ b := min_le_left _ _
        have : c - δ ≤ max a (c - δ) := le_max_right _ _
        linarith
    rw [ENNReal.ofReal_of_nonpos h_le, ENNReal.toReal_zero]

/-- Conditional transition probability between two 1D linear cells $\Omega_1 = [a, b]$ ($a < b$)
and $\Omega_2 = [c, d]$ ($c \le d$) (Appendix A, lines 699–702):
$P(x_{k+1} \in [c, d] \mid x_k \in [a, b], \Delta x)
  = \text{if } c - b \le \Delta x \le d - a \text{ then }
    |\min(b, d - \Delta x) - \max(a, c - \Delta x)| / (b - a) \text{ else } 0$. -/
theorem condTransitionProb_Icc {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d) (δ : ℝ) :
    condTransitionProb (Icc a b) (Icc c d) δ =
      if c - b ≤ δ ∧ δ ≤ d - a then
        |min b (d - δ) - max a (c - δ)| / (b - a)
      else 0 := by
  rw [condTransitionProb_def,
    show volume.real (Icc a b) = b - a by
      rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)],
    volume_real_Icc_inter_translateBack_Icc hab.le hcd δ]
  split_ifs <;> simp

/-- Regular-grid translation invariance of conditional transition probabilities
(Appendix A, Remark 3, line 714): when $\Omega_2 = \Omega_1 + \alpha$ and $\Omega_1 = g(U)$
for an invertible affine map $g(\xi) = A\xi + b$,
$\mathrm{condTransitionProb}(\Omega_1, \Omega_2, \delta)
  = \mathrm{condTransitionProb}(U, U, A^{-1}(\delta - \alpha))$. -/
theorem condTransitionProb_affineTransform_translate {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) (b α : Fin n → ℝ)
    (U : Set (Fin n → ℝ)) (δ : Fin n → ℝ) :
    condTransitionProb (affineTransform A b '' U)
        ((fun x ↦ x + α) '' (affineTransform A b '' U)) δ =
      condTransitionProb U U (A⁻¹.mulVec (δ - α)) := by
  have h_trans_eq :
      translateBack ((fun x ↦ x + α) '' (affineTransform A b '' U)) δ =
        translateBack (affineTransform A b '' U) (δ - α) := by
    ext x
    simp only [mem_translateBack, mem_image]
    constructor
    · rintro ⟨y, hy, hy_eq⟩
      have : x + (δ - α) = y := by
        calc
          x + (δ - α) = (x + δ) - α := by abel
          _ = (y + α) - α := by rw [hy_eq]
          _ = y := add_sub_cancel_right y α
      rwa [this]
    · intro hx
      refine ⟨x + (δ - α), hx, ?_⟩
      abel
  rw [condTransitionProb_def, h_trans_eq]
  have h_inv_img := affineTransformInv_translateBack_image hA b U (δ - α)
  have h_inter_img :
      affineTransform A b '' U ∩ translateBack (affineTransform A b '' U) (δ - α) =
        affineTransform A b '' (U ∩ translateBack U (A⁻¹.mulVec (δ - α))) := by
    ext x
    simp only [mem_inter_iff, mem_image]
    constructor
    · rintro ⟨⟨ξ, hξU, rfl⟩, hxT⟩
      refine ⟨ξ, ⟨hξU, ?_⟩, rfl⟩
      rw [← affineTransformInv_affineTransform hA b ξ, ← h_inv_img]
      exact ⟨affineTransform A b ξ, hxT, rfl⟩
    · rintro ⟨ξ, ⟨hξU, hξT⟩, rfl⟩
      refine ⟨⟨ξ, hξU, rfl⟩, ?_⟩
      have h_mem : affineTransformInv A b (affineTransform A b ξ) ∈
          translateBack U (A⁻¹.mulVec (δ - α)) := by
        rwa [affineTransformInv_affineTransform hA b ξ]
      rw [← h_inv_img, mem_image] at h_mem
      rcases h_mem with ⟨y, hyT, hy_eq⟩
      have hy_x : y = affineTransform A b ξ := by
        rw [← affineTransform_affineTransformInv hA b y, hy_eq,
          affineTransform_affineTransformInv hA b _]
      rwa [← hy_x]
  rw [h_inter_img,
    volume_real_ratio_affineTransform hA b (U ∩ translateBack U (A⁻¹.mulVec (δ - α))) U,
    condTransitionProb_def]

end TransitionProbabilities1D

section NumericalVerificationInstances

/-- Isotropic $n$-dimensional Wiener step probability density (`\label{ex:wiener}`, line 549):
$p(\Delta\boldsymbol x) = (2\pi\Delta t)^{-n/2} \exp(-\|\Delta\boldsymbol x\|^2 / (2\Delta t))$. -/
noncomputable def wienerStepDensity (n : ℕ) (dt : ℝ) (δ : Fin n → ℝ) : ℝ :=
  (2 * Real.pi * dt) ^ (-(n : ℝ) / 2) * Real.exp (-(∑ i : Fin n, (δ i) ^ 2) / (2 * dt))

lemma wienerStepDensity_nonneg (n : ℕ) {dt : ℝ} (hdt : 0 < dt) (δ : Fin n → ℝ) :
    0 ≤ wienerStepDensity n dt δ :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le

lemma measurable_wienerStepDensity (n : ℕ) (dt : ℝ) :
    Measurable (wienerStepDensity n dt) := by
  refine Measurable.const_mul ?_ _
  refine Real.measurable_exp.comp ?_
  refine Measurable.div_const ?_ _
  refine Measurable.neg ?_
  exact Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2

/-- Transformation matrix for the Table 1 2D triangle $A(0,0), B(2,0), C(3,2)$. -/
def table1TriangleMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 2 | 0, 1 => 3
    | 1, 0 => 0 | 1, 1 => 2

/-- Transformation matrix for the Table 1 2D parallelogram $A(0,0), B(2,0), C(1,2), D(3,2)$. -/
def table1ParallelogramMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 2 | 0, 1 => 1
    | 1, 0 => 0 | 1, 1 => 2

/-- Transformation matrix for the Table 1 3D tetrahedron
$A(0,0,0), B(2,0,0), C(3,2,0), D(1,1,1)$. -/
def table1TetrahedronMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => 2 | 0, 1 => 3 | 0, 2 => 1
    | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 1
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1

/-- Transformation matrix for the Table 1 3D parallelepiped with origin $A(0,0,0)$ and edge
vectors $B(2,0,0), C(1,2,1), D(0,0,2)$. -/
def table1ParallelepipedMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 2

lemma det_table1TriangleMatrix : table1TriangleMatrix.det = 4 := by
  simp [table1TriangleMatrix, Matrix.det_fin_two]
  norm_num

lemma det_table1ParallelogramMatrix : table1ParallelogramMatrix.det = 4 := by
  simp [table1ParallelogramMatrix, Matrix.det_fin_two]
  norm_num

lemma det_table1TetrahedronMatrix : table1TetrahedronMatrix.det = 4 := by
  simp [table1TetrahedronMatrix, Matrix.det_fin_three]
  norm_num

lemma det_table1ParallelepipedMatrix : table1ParallelepipedMatrix.det = 8 := by
  simp [table1ParallelepipedMatrix, Matrix.det_fin_three]
  norm_num

/-- Non-degeneracy and volume of the Table 1 2D parallelogram
$g(S_2)$ with vertices $A(0,0), B(2,0), C(1,2), D(3,2)$. -/
theorem table1Parallelogram_volume :
    volume.real (affineTransform table1ParallelogramMatrix 0 '' (Icc 0 1)) = 4 := by
  rw [volume_real_affineTransform_image, det_table1ParallelogramMatrix,
    measureReal_def, Real.volume_Icc_pi]
  norm_num

/-- Non-degeneracy and volume of the Table 1 3D parallelepiped
$g(C_3)$ with vertices $A(0,0,0), \dots, G(3,2,3), H(1,2,3)$. -/
theorem table1Parallelepiped_volume :
    volume.real (affineTransform table1ParallelepipedMatrix 0 '' (Icc 0 1)) = 8 := by
  rw [volume_real_affineTransform_image, det_table1ParallelepipedMatrix,
    measureReal_def, Real.volume_Icc_pi]
  norm_num

end NumericalVerificationInstances

end Papers.arxiv_2404_00314
