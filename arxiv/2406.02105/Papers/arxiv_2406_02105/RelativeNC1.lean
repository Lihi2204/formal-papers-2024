module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignesh Kothapalli, Tom Tirer, "Can Kernel
   Methods Explain How the Data Affects Neural Collapse?", arXiv:2406.02105 (v3),
   https://arxiv.org/abs/2406.02105. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02105.ReluAsymptotics

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Relative NC1 Metric and 1D Linear Data Kernel

This module formalizes Appendix F, Definition F.1 (`def:relative_nc1`, Eq. (148)) and the 1D linear
data kernel moments and algebraic leading-order ratio identities of Corollary F.2
(`cor:exp_rel_nc_nngp_1d_relu`, Eqs. (147)–(155)) in Vignesh Kothapalli and Tom Tirer, *"Can Kernel
Methods Explain How the Data Affects Neural Collapse?"* (`arXiv:2406.02105v3`), under standard
Lean axioms. Full stochastic expected-ratio convergence for Corollary F.2 is proved in
`Papers.arxiv_2406_02105.RelativeNC1Asymptotics`.

## Main declarations

* `Papers.arxiv_2406_02105.relativeNc1` and `Papers.arxiv_2406_02105.kernelRelativeNc1`:
  relative within-class variability collapse metric
  $\mathcal{N}\mathcal{C}_1(\mathbf{H} \mid \mathbf{X}) =
  \mathcal{N}\mathcal{C}_1(\mathbf{H}) / (\mathcal{N}\mathcal{C}_1(\mathbf{X}) + \tau)$ and its
  kernel formulation, with nonnegativity and feature-scaling invariance.
* `Papers.arxiv_2406_02105.linearDataKernel1D`,
  `Papers.arxiv_2406_02105.hasTwoClassKernelMoments_linearDataKernel1D_rv`,
  `Papers.arxiv_2406_02105.hasTwoClassKernelMoments_linearDataKernel1D`,
  `Papers.arxiv_2406_02105.paperExpectedTraceWithin_linearData_eq`,
  `Papers.arxiv_2406_02105.paperExpectedTraceBetween_linearData_eq`,
  `Papers.arxiv_2406_02105.exactExpectedTraceWithin_linearData_eq`,
  `Papers.arxiv_2406_02105.exactExpectedTraceBetween_linearData_eq`,
  `Papers.arxiv_2406_02105.kernelTraceWithin_linearData_eq`,
  `Papers.arxiv_2406_02105.kernelTraceBetween_linearData_eq`, and
  `Papers.arxiv_2406_02105.kernelNc1_linearData_nonneg_and_le`: 1D linear data kernel
  $K_{data}(x, x') = x x'$ and its finite-sample two-class kernel moments, exact algebraic trace
  decompositions, and $O(N)$ ratio bound under sign separation.
* `Papers.arxiv_2406_02105.dataLeadingNc1`,
  `Papers.arxiv_2406_02105.cor_exp_rel_nc_nngp_1d_relu_ratio`,
  `Papers.arxiv_2406_02105.cor_exp_rel_nc_nngp_1d_relu_balanced`,
  `Papers.arxiv_2406_02105.cor_exp_rel_nc_nngp_1d_relu_symmetric`,
  `Papers.arxiv_2406_02105.exists_imbalanced_cor_exp_rel_nc_counterexample`, and
  `Papers.arxiv_2406_02105.tendsto_relu_div_data_expected_trace_ratio_atTop`: leading-order
  algebraic ratios (reusing `reluLeadingNc1` from `ReluAsymptotics`) and a counterexample showing
  that the imbalanced-class unweighted display can become strictly negative.

## Source correspondence

* Appendix F, Eq. (147) & Definition F.1 (`def:relative_nc1`, Eq. (148)): `relativeNc1`,
  `kernelRelativeNc1`, `nc1Metric_nonneg`, `relativeNc1_nonneg`, `relativeNc1_smul_features`,
  `relativeNc1_self_zero`, `relativeNc1_eq_kernelRelativeNc1`, `kernelRelativeNc1_smul_left`.
* Appendix F, Corollary F.2 (`cor:exp_rel_nc_nngp_1d_relu`, Eqs. (149)–(155)):
  `linearDataKernel1D`, `hasTwoClassKernelMoments_linearDataKernel1D_rv`,
  `hasTwoClassKernelMoments_linearDataKernel1D`, `paperExpectedTraceWithin_linearData_eq`,
  `paperExpectedTraceBetween_linearData_eq`, `integral_paperKernelTraceWithin_linearData`,
  `integral_paperKernelTraceBetween_linearData`, `dataLeadingNc1`,
  `cor_exp_rel_nc_nngp_1d_relu_ratio`, `cor_exp_rel_nc_nngp_1d_relu_balanced`,
  `cor_exp_rel_nc_nngp_1d_relu_symmetric`, `exists_imbalanced_cor_exp_rel_nc_counterexample`,
  `tendsto_relu_div_data_expected_trace_ratio_atTop`.

## Formalization Notes

* **Imbalanced-class propagation in Appendix F (`arXiv:2406.02105v3`, Appendix F, Corollary F.2,
  Eq. (149))**: Inheriting the unweighted $1 / C$ subtraction from Theorem 4.1 (`SetupAndNC1`) and
  Appendix C (`GenericExpectations`), the general-$n_c$ display for
  $\mathbb{E}[\mathcal{N}\mathcal{C}_1(\mathbf{H}_{GP})] /
  \mathbb{E}[\mathcal{N}\mathcal{C}_1(\mathbf{X})]$ writes the between-class denominator as
  $\sum_c (\mu_c^2 / 2 - n_c^2 \mu_c^2 / N^2)$, which can become strictly negative on imbalanced
  classes (`n = ![3, 1]`, `μ = ![-10, 3]`, where the display evaluates to `-143 / 37 < 0`; see
  `exists_imbalanced_cor_exp_rel_nc_counterexample`). The exact general-count stochastic ratio limit
  $(\mu_0 - \mu_1)^2 / (\mu_0^2 + \mu_1^2) > 0$ for all proportional counts `![a * m, b * m]` is
  proved in `Papers.arxiv_2406_02105.RelativeNC1Asymptotics`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace MatrixOrder NNReal Topology

noncomputable section

namespace Papers.arxiv_2406_02105

/-! ### Appendix F: Relative NC1 Metric -/

/-- Relative within-class variability collapse metric
$\mathcal{N}\mathcal{C}_1(\mathbf{H} \mid \mathbf{X}) =
\frac{\mathcal{N}\mathcal{C}_1(\mathbf{H})}{\mathcal{N}\mathcal{C}_1(\mathbf{X}) + \tau}$
incorporating the raw data variability collapse $\mathcal{N}\mathcal{C}_1(\mathbf{X})$ and
numerical stabilizer $\tau$. -/
def relativeNc1 {C d d₀ : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d))
    (X : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d₀))
    (τ : ℝ) : ℝ :=
  nc1Metric n H / (nc1Metric n X + τ)

theorem relativeNc1_def {C d d₀ : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d))
    (X : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d₀))
    (τ : ℝ) :
    relativeNc1 n H X τ = nc1Metric n H / (nc1Metric n X + τ) :=
  rfl

/-- Kernel formulation of the relative within-class variability metric:
`kernelNc1 n Q H_in / (kernelNc1 n K_data X + τ)`. -/
def kernelRelativeNc1 {C : ℕ} {α β : Type*} (n : Fin C → ℕ)
    (Q : α → α → ℝ) (H_in : ((c : Fin C) × Fin (n c)) → α)
    (K_data : β → β → ℝ) (X : ((c : Fin C) × Fin (n c)) → β)
    (τ : ℝ) : ℝ :=
  kernelNc1 n Q H_in / (kernelNc1 n K_data X + τ)

theorem kernelRelativeNc1_def {C : ℕ} {α β : Type*} (n : Fin C → ℕ)
    (Q : α → α → ℝ) (H_in : ((c : Fin C) × Fin (n c)) → α)
    (K_data : β → β → ℝ) (X : ((c : Fin C) × Fin (n c)) → β)
    (τ : ℝ) :
    kernelRelativeNc1 n Q H_in K_data X τ =
      kernelNc1 n Q H_in / (kernelNc1 n K_data X + τ) :=
  rfl

/-- The within-class variability collapse metric `nc1Metric n H` is always nonnegative. -/
theorem nc1Metric_nonneg {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ nc1Metric n H := by
  rw [nc1Metric_def]
  exact div_nonneg (trace_withinClassCov_nonneg n H) (trace_betweenClassCov_nonneg n H)

/-- For any positive stabilizer $\tau > 0$, `relativeNc1 n H X τ` is nonnegative. -/
theorem relativeNc1_nonneg {C d d₀ : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d))
    (X : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d₀))
    {τ : ℝ} (hτ : 0 < τ) :
    0 ≤ relativeNc1 n H X τ := by
  rw [relativeNc1_def]
  exact div_nonneg (nc1Metric_nonneg n H) (by linarith [nc1Metric_nonneg n X])

/-- `relativeNc1` is invariant under nonzero scalar rescaling of the feature matrix `H`. -/
theorem relativeNc1_smul_features {C d d₀ : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d))
    (X : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d₀))
    (τ : ℝ) {α : ℝ} (hα : α ≠ 0) :
    relativeNc1 n (fun p => α • H p) X τ = relativeNc1 n H X τ := by
  rw [relativeNc1_def, relativeNc1_def, nc1Metric_smul n H hα]

/-- Evaluating `relativeNc1` of a representation against itself with $\tau = 0$ yields $1$
whenever `nc1Metric n X ≠ 0`. -/
theorem relativeNc1_self_zero {C d : ℕ} (n : Fin C → ℕ)
    (X : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d))
    (hX : nc1Metric n X ≠ 0) :
    relativeNc1 n X X 0 = 1 := by
  rw [relativeNc1_def, add_zero, div_self hX]

/-- Kernel representation of `relativeNc1` whenever the feature and data inner products are given
by kernels `Q` and `K_data` respectively. -/
theorem relativeNc1_eq_kernelRelativeNc1 {C d d₀ : ℕ} {α β : Type*} {n : Fin C → ℕ}
    (hC : 0 < C) (hn : ∀ c, 0 < n c)
    {H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)}
    {Q : α → α → ℝ} {H_in : ((c : Fin C) × Fin (n c)) → α}
    (hQ : ∀ p q, Q (H_in p) (H_in q) = ⟪H p, H q⟫_ℝ)
    {X : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d₀)}
    {K_data : β → β → ℝ} {X_in : ((c : Fin C) × Fin (n c)) → β}
    (hK : ∀ p q, K_data (X_in p) (X_in q) = ⟪X p, X q⟫_ℝ)
    (τ : ℝ) :
    relativeNc1 n H X τ = kernelRelativeNc1 n Q H_in K_data X_in τ := by
  rw [relativeNc1_def, kernelRelativeNc1_def,
    nc1Metric_eq_kernelNc1 hC hn hQ, nc1Metric_eq_kernelNc1 hC hn hK]

/-- `kernelRelativeNc1` is invariant under nonzero scalar rescaling of the feature kernel `Q`. -/
theorem kernelRelativeNc1_smul_left {C : ℕ} {α β : Type*} (n : Fin C → ℕ)
    (Q : α → α → ℝ) (H_in : ((c : Fin C) × Fin (n c)) → α)
    (K_data : β → β → ℝ) (X : ((c : Fin C) × Fin (n c)) → β)
    (τ : ℝ) {s : ℝ} (hs : s ≠ 0) :
    kernelRelativeNc1 n (fun x y => s * Q x y) H_in K_data X τ =
      kernelRelativeNc1 n Q H_in K_data X τ := by
  rw [kernelRelativeNc1_def, kernelRelativeNc1_def, kernelNc1_smul n Q H_in hs]

/-! ### 1D Linear Data Kernel Moments and Exact Traces -/

/-- 1D linear data kernel $K_{data}(x, x') = x x'$ corresponding to the identity feature map. -/
def linearDataKernel1D (x x' : ℝ) : ℝ :=
  x * x'

theorem linearDataKernel1D_def (x x' : ℝ) :
    linearDataKernel1D x x' = x * x' :=
  rfl

theorem linearDataKernel1D_comm (x x' : ℝ) :
    linearDataKernel1D x x' = linearDataKernel1D x' x :=
  mul_comm x x'

theorem posSemidef_linearDataKernel1D :
    Matrix.PosSemidef linearDataKernel1D :=
  TauCeti.posSemidef_rankOne (id : ℝ → ℝ)

/-- Under any independent two-class 1D random ensemble with finite second moments, class means
`μ c`, and class variances `σ c ^ 2`, `linearDataKernel1D` satisfies `HasTwoClassKernelMoments`
with $V_1(c) = \sigma_c^2 + \mu_c^2$, $V_2(c) = \mu_c^2$, and $V_3 = \mu_0 \mu_1$. -/
theorem hasTwoClassKernelMoments_linearDataKernel1D_rv
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : Fin 2 → ℕ} (X : ((c : Fin 2) × Fin (n c)) → Ω → ℝ) {μ σ : Fin 2 → ℝ}
    (hindep : iIndepFun (fun p ω => X p ω) P)
    (hmem2 : ∀ p, MemLp (X p) 2 P)
    (hmean : ∀ (c : Fin 2) (i : Fin (n c)), (∫ ω, X ⟨c, i⟩ ω ∂P) = μ c)
    (hvar : ∀ (c : Fin 2) (i : Fin (n c)), variance (fun ω => X ⟨c, i⟩ ω) P = σ c ^ 2) :
    HasTwoClassKernelMoments P n linearDataKernel1D X
      (fun c => σ c ^ 2 + μ c ^ 2) (fun c => μ c ^ 2) (μ 0 * μ 1) := by
  have hQ_int (p q : (c : Fin 2) × Fin (n c)) :
      Integrable (fun ω => linearDataKernel1D (X p ω) (X q ω)) P := by
    simp_rw [linearDataKernel1D_def]
    exact (hmem2 p).integrable_mul (hmem2 q)
  have hdiag (c : Fin 2) (i : Fin (n c)) :
      (∫ ω, linearDataKernel1D (X ⟨c, i⟩ ω) (X ⟨c, i⟩ ω) ∂P) = σ c ^ 2 + μ c ^ 2 := by
    simp_rw [linearDataKernel1D_def]
    have hv := variance_eq_sub (hmem2 ⟨c, i⟩)
    rw [hvar c i, hmean c i] at hv
    have hsq : (∫ ω, X ⟨c, i⟩ ω * X ⟨c, i⟩ ω ∂P) = ∫ ω, (X ⟨c, i⟩ ω) ^ 2 ∂P := by
      congr 1; funext ω; ring
    rw [hsq]
    change (∫ ω, (X ⟨c, i⟩ ^ 2) ω ∂P) = σ c ^ 2 + μ c ^ 2
    linarith
  have hoff_pair {p q : (c : Fin 2) × Fin (n c)} (hpq : p ≠ q) :
      (∫ ω, linearDataKernel1D (X p ω) (X q ω) ∂P) = μ p.1 * μ q.1 := by
    simp_rw [linearDataKernel1D_def]
    have hind : X p ⟂ᵢ[P] X q := ProbabilityTheory.iIndepFun.indepFun hindep hpq
    have hcov0 : covariance (X p) (X q) P = 0 := hind.covariance_eq_zero (hmem2 p) (hmem2 q)
    have hcov_sub : covariance (X p) (X q) P = P[X p * X q] - P[X p] * P[X q] :=
      covariance_eq_sub (hmem2 p) (hmem2 q)
    change (∫ ω, (X p * X q) ω ∂P) = μ p.1 * μ q.1
    rw [show P[X p] = μ p.1 from hmean p.1 p.2, show P[X q] = μ q.1 from hmean q.1 q.2] at hcov_sub
    linarith
  have hoff_within (c : Fin 2) (i j : Fin (n c)) (hij : i ≠ j) :
      (∫ ω, linearDataKernel1D (X ⟨c, i⟩ ω) (X ⟨c, j⟩ ω) ∂P) = μ c ^ 2 := by
    have hpq : (⟨c, i⟩ : (c : Fin 2) × Fin (n c)) ≠ ⟨c, j⟩ :=
      fun h => hij (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    rw [hoff_pair hpq]; ring
  have hoff_between (c c' : Fin 2) (hcc : c ≠ c') (i : Fin (n c)) (j : Fin (n c')) :
      (∫ ω, linearDataKernel1D (X ⟨c, i⟩ ω) (X ⟨c', j⟩ ω) ∂P) = μ 0 * μ 1 := by
    have hpq : (⟨c, i⟩ : (c : Fin 2) × Fin (n c)) ≠ ⟨c', j⟩ :=
      fun h => hcc (congrArg Sigma.fst h)
    rw [hoff_pair hpq]
    fin_cases c <;> fin_cases c'
    · exact absurd rfl hcc
    · rfl
    · exact mul_comm (μ 1) (μ 0)
    · exact absurd rfl hcc
  exact ⟨hQ_int, hdiag, hoff_within, hoff_between⟩

/-- Under an independent two-class 1D Gaussian product measure with class means `μ c` and
standard deviations `σ c`, `linearDataKernel1D` satisfies `HasTwoClassKernelMoments` with
$V_1(c) = \sigma_c^2 + \mu_c^2$, $V_2(c) = \mu_c^2$, and $V_3 = \mu_0 \mu_1$. -/
theorem hasTwoClassKernelMoments_linearDataKernel1D (n : Fin 2 → ℕ) (μ σ : Fin 2 → ℝ) :
    HasTwoClassKernelMoments
      (Measure.pi fun p : (c : Fin 2) × Fin (n c) =>
        ProbabilityTheory.gaussianReal (μ p.1) (NNReal.mk (σ p.1 ^ 2) (sq_nonneg (σ p.1))))
      n linearDataKernel1D (fun p ω => ω p)
      (fun c => σ c ^ 2 + μ c ^ 2) (fun c => μ c ^ 2) (μ 0 * μ 1) := by
  let P : ((c : Fin 2) × Fin (n c)) → Measure ℝ := fun p =>
    ProbabilityTheory.gaussianReal (μ p.1) (NNReal.mk (σ p.1 ^ 2) (sq_nonneg (σ p.1)))
  let ν : Measure (((c : Fin 2) × Fin (n c)) → ℝ) := Measure.pi P
  let X : ((c : Fin 2) × Fin (n c)) → (((c : Fin 2) × Fin (n c)) → ℝ) → ℝ := fun p ω => ω p
  have hmp (p : (c : Fin 2) × Fin (n c)) : MeasurePreserving (X p) ν (P p) :=
    measurePreserving_eval P p
  have hmem2 (p : (c : Fin 2) × Fin (n c)) : MemLp (X p) 2 ν :=
    (memLp_id_gaussianReal 2).comp_measurePreserving (hmp p)
  have hmean (c : Fin 2) (i : Fin (n c)) : (∫ ω, X ⟨c, i⟩ ω ∂ν) = μ c := by
    calc (∫ ω, X ⟨c, i⟩ ω ∂ν) = ∫ ω, id (X ⟨c, i⟩ ω) ∂ν := rfl
      _ = ∫ x, id x ∂(ν.map (X ⟨c, i⟩)) :=
        (integral_map (hmp ⟨c, i⟩).aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ x, id x ∂(P ⟨c, i⟩) := by rw [(hmp ⟨c, i⟩).map_eq]
      _ = μ c := integral_id_gaussianReal
  have hvar (c : Fin 2) (i : Fin (n c)) : variance (fun ω => X ⟨c, i⟩ ω) ν = σ c ^ 2 := by
    change variance (fun ω => id (X ⟨c, i⟩ ω)) ν = σ c ^ 2
    rw [(hmp ⟨c, i⟩).variance_fun_comp aemeasurable_id, variance_id_gaussianReal]
    rfl
  exact hasTwoClassKernelMoments_linearDataKernel1D_rv X
    (iIndepFun_pi (μ := P) (X := fun _ => id) fun _ => aemeasurable_id) hmem2 hmean hvar

/-- Simplified `paperExpectedTraceWithin` formula for `linearDataKernel1D` under two-class 1D
Gaussian moments. -/
theorem paperExpectedTraceWithin_linearData_eq (n : Fin 2 → ℕ) (μ σ : Fin 2 → ℝ) :
    paperExpectedTraceWithin n (fun c => σ c ^ 2 + μ c ^ 2) (fun c => μ c ^ 2) =
      ∑ c : Fin 2, (((n c : ℝ) * μ c ^ 2 + (n c : ℝ) * σ c ^ 2) / (totalSamples n : ℝ) -
        ((n c : ℝ) ^ 2 * μ c ^ 2 + (n c : ℝ) * σ c ^ 2) / (2 * (n c : ℝ) ^ 2)) := by
  rw [paperExpectedTraceWithin_def]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- Simplified `paperExpectedTraceBetween` formula for `linearDataKernel1D` under two-class 1D
Gaussian moments. -/
theorem paperExpectedTraceBetween_linearData_eq (n : Fin 2 → ℕ) (μ σ : Fin 2 → ℝ) :
    paperExpectedTraceBetween n (fun c => σ c ^ 2 + μ c ^ 2) (fun c => μ c ^ 2) (μ 0 * μ 1) =
      (∑ c : Fin 2, (1 / (2 * (n c : ℝ) ^ 2) - 1 / (totalSamples n : ℝ) ^ 2) *
          ((n c : ℝ) ^ 2 * μ c ^ 2 + (n c : ℝ) * σ c ^ 2)) -
        (2 / (totalSamples n : ℝ) ^ 2) * ((n 0 : ℝ) * μ 0 * ((n 1 : ℝ) * μ 1)) := by
  rw [paperExpectedTraceBetween_def]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    ring
  · ring

/-- Exact expectation of `paperKernelTraceWithin` for `linearDataKernel1D` under an independent
two-class 1D Gaussian product measure. -/
theorem integral_paperKernelTraceWithin_linearData (n : Fin 2 → ℕ) (μ σ : Fin 2 → ℝ) :
    (∫ ω, paperKernelTraceWithin n linearDataKernel1D (fun p => ω p)
      ∂(Measure.pi fun p : (c : Fin 2) × Fin (n c) =>
        ProbabilityTheory.gaussianReal (μ p.1) (NNReal.mk (σ p.1 ^ 2) (sq_nonneg (σ p.1))))) =
      ∑ c : Fin 2, (((n c : ℝ) * μ c ^ 2 + (n c : ℝ) * σ c ^ 2) / (totalSamples n : ℝ) -
        ((n c : ℝ) ^ 2 * μ c ^ 2 + (n c : ℝ) * σ c ^ 2) / (2 * (n c : ℝ) ^ 2)) :=
  (integral_paperKernelTraceWithin (hasTwoClassKernelMoments_linearDataKernel1D n μ σ)).trans
    (paperExpectedTraceWithin_linearData_eq n μ σ)

/-- Exact expectation of `paperKernelTraceBetween` for `linearDataKernel1D` under an independent
two-class 1D Gaussian product measure. -/
theorem integral_paperKernelTraceBetween_linearData (n : Fin 2 → ℕ) (μ σ : Fin 2 → ℝ) :
    (∫ ω, paperKernelTraceBetween n linearDataKernel1D (fun p => ω p)
      ∂(Measure.pi fun p : (c : Fin 2) × Fin (n c) =>
        ProbabilityTheory.gaussianReal (μ p.1) (NNReal.mk (σ p.1 ^ 2) (sq_nonneg (σ p.1))))) =
      (∑ c : Fin 2, (1 / (2 * (n c : ℝ) ^ 2) - 1 / (totalSamples n : ℝ) ^ 2) *
          ((n c : ℝ) ^ 2 * μ c ^ 2 + (n c : ℝ) * σ c ^ 2)) -
        (2 / (totalSamples n : ℝ) ^ 2) * ((n 0 : ℝ) * μ 0 * ((n 1 : ℝ) * μ 1)) :=
  (integral_paperKernelTraceBetween (hasTwoClassKernelMoments_linearDataKernel1D n μ σ)).trans
    (paperExpectedTraceBetween_linearData_eq n μ σ)

private lemma cast_totalSamples_two_rel (n : Fin 2 → ℕ) :
    (totalSamples n : ℝ) = (n 0 : ℝ) + (n 1 : ℝ) := by
  rw [totalSamples_succ, totalSamples_succ, totalSamples_zero]
  simp

/-- Simplified exact within-class expected trace for `linearDataKernel1D` on general class counts
`n` (`∀ c, 0 < n c`):
$\sum_{c=0}^1 \frac{n_c - 1}{N} \sigma_c^2$. -/
theorem exactExpectedTraceWithin_linearData_eq {n : Fin 2 → ℕ} (hn : ∀ c, 0 < n c)
    (μ σ : Fin 2 → ℝ) :
    exactExpectedTraceWithin n (fun c => σ c ^ 2 + μ c ^ 2) (fun c => μ c ^ 2) =
      ∑ c : Fin 2, (((n c : ℝ) - 1) / (totalSamples n : ℝ)) * σ c ^ 2 := by
  have hn0 : (n 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn 0).ne'
  have hn1 : (n 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn 1).ne'
  have hN : (totalSamples n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (totalSamples_pos two_pos hn).ne'
  rw [exactExpectedTraceWithin_def]
  simp only [Fin.sum_univ_two]
  field_simp [hn0, hn1, hN]; ring

/-- Simplified exact between-class expected trace for `linearDataKernel1D` on general class counts
`n` (`∀ c, 0 < n c`):
$\frac{n_0^2 + n_1^2}{2 N^2} (\mu_0 - \mu_1)^2 + \sum_{c=0}^1 \left(\frac{1}{2 n_c} - \frac{1}{N} +
\frac{n_c}{N^2}\right) \sigma_c^2$. -/
theorem exactExpectedTraceBetween_linearData_eq {n : Fin 2 → ℕ} (hn : ∀ c, 0 < n c)
    (μ σ : Fin 2 → ℝ) :
    exactExpectedTraceBetween n (fun c => σ c ^ 2 + μ c ^ 2) (fun c => μ c ^ 2) (μ 0 * μ 1) =
      (((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) / (2 * (totalSamples n : ℝ) ^ 2)) * (μ 0 - μ 1) ^ 2 +
        ∑ c : Fin 2,
          (1 / (2 * (n c : ℝ)) - 1 / (totalSamples n : ℝ) +
            (n c : ℝ) / (totalSamples n : ℝ) ^ 2) * σ c ^ 2 := by
  have hn0 : (n 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn 0).ne'
  have hn1 : (n 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn 1).ne'
  have hN_eq : (totalSamples n : ℝ) = (n 0 : ℝ) + (n 1 : ℝ) := cast_totalSamples_two_rel n
  have hN : (totalSamples n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (totalSamples_pos two_pos hn).ne'
  rw [exactExpectedTraceBetween_def]
  simp only [Fin.sum_univ_two, hN_eq]
  rw [hN_eq] at hN
  field_simp [hn0, hn1, hN]; ring

/-! ### Leading-Order Algebraic Ratios and Imbalanced-Class Counterexample -/

/-- Leading-order large-sample expression for $\mathbb{E}[\mathcal{N}\mathcal{C}_1(\mathbf{X})]$
under `linearDataKernel1D` on a two-class 1D Gaussian dataset. -/
def dataLeadingNc1 (n : Fin 2 → ℕ) (μ σ : Fin 2 → ℝ) : ℝ :=
  (∑ c : Fin 2, (((n c : ℝ) * μ c ^ 2 + (n c : ℝ) * σ c ^ 2) / (totalSamples n : ℝ) -
      μ c ^ 2 / 2)) /
    ((∑ c : Fin 2, (μ c ^ 2 / 2 - (n c : ℝ) ^ 2 * μ c ^ 2 / (totalSamples n : ℝ) ^ 2)) -
      (2 / (totalSamples n : ℝ) ^ 2) * ((n 0 : ℝ) * μ 0 * ((n 1 : ℝ) * μ 1)))

theorem dataLeadingNc1_def (n : Fin 2 → ℕ) (μ σ : Fin 2 → ℝ) :
    dataLeadingNc1 n μ σ =
      (∑ c : Fin 2, (((n c : ℝ) * μ c ^ 2 + (n c : ℝ) * σ c ^ 2) / (totalSamples n : ℝ) -
          μ c ^ 2 / 2)) /
        ((∑ c : Fin 2, (μ c ^ 2 / 2 - (n c : ℝ) ^ 2 * μ c ^ 2 / (totalSamples n : ℝ) ^ 2)) -
          (2 / (totalSamples n : ℝ) ^ 2) * ((n 0 : ℝ) * μ 0 * ((n 1 : ℝ) * μ 1))) :=
  rfl

private lemma div_div_div_cancel_left_nonzero {a b c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    a / c ≠ 0 ∧ (a / b) / (a / c) = c / b := by
  refine ⟨div_ne_zero ha hc, ?_⟩
  rw [div_eq_mul_inv (a / b) (a / c), div_eq_mul_inv a b, div_eq_mul_inv a c,
    mul_inv, inv_inv, mul_left_comm, ← mul_assoc a⁻¹ (a * b⁻¹) c, ← mul_assoc a⁻¹ a b⁻¹,
    inv_mul_cancel₀ ha, one_mul, mul_comm, ← div_eq_mul_inv]

/-- General two-class leading-order relative $\mathcal{N}\mathcal{C}_1$ ratio
`reluLeadingNc1 n μ σ / dataLeadingNc1 n μ σ` whenever the common numerator and both denominators
are nonzero (including nonvanishing of `dataLeadingNc1 n μ σ`). -/
theorem cor_exp_rel_nc_nngp_1d_relu_ratio (n : Fin 2 → ℕ) (μ σ : Fin 2 → ℝ)
    (hnum :
      (∑ c : Fin 2, (((n c : ℝ) * μ c ^ 2 + (n c : ℝ) * σ c ^ 2) / (totalSamples n : ℝ) -
        μ c ^ 2 / 2)) ≠ 0)
    (hden_relu :
      (∑ c : Fin 2, (μ c ^ 2 / 2 - (n c : ℝ) ^ 2 * μ c ^ 2 / (totalSamples n : ℝ) ^ 2)) ≠ 0)
    (hden_data :
      ((∑ c : Fin 2, (μ c ^ 2 / 2 - (n c : ℝ) ^ 2 * μ c ^ 2 / (totalSamples n : ℝ) ^ 2)) -
        (2 / (totalSamples n : ℝ) ^ 2) * ((n 0 : ℝ) * μ 0 * ((n 1 : ℝ) * μ 1))) ≠ 0) :
    dataLeadingNc1 n μ σ ≠ 0 ∧
      reluLeadingNc1 n μ σ / dataLeadingNc1 n μ σ =
        1 - ((2 / (totalSamples n : ℝ) ^ 2) * ((n 0 : ℝ) * μ 0 * ((n 1 : ℝ) * μ 1))) /
          (∑ c : Fin 2, (μ c ^ 2 / 2 - (n c : ℝ) ^ 2 * μ c ^ 2 / (totalSamples n : ℝ) ^ 2)) := by
  have h := div_div_div_cancel_left_nonzero
    (b := ∑ c : Fin 2, (μ c ^ 2 / 2 - (n c : ℝ) ^ 2 * μ c ^ 2 / (totalSamples n : ℝ) ^ 2))
    hnum hden_data
  rw [reluLeadingNc1_def, dataLeadingNc1_def]
  exact ⟨h.1, h.2.trans (by rw [sub_div, div_self hden_relu])⟩

private lemma cast_totalSamples_balanced_rel (m : ℕ) :
    (totalSamples ![m, m] : ℝ) = 2 * (m : ℝ) := by
  rw [cast_totalSamples_two_rel]; simp [two_mul]

/-- Balanced-class specialization (`n = ![m, m]`, `0 < m`) of the leading-order 1D
$\mathrm{ReLU}$ relative $\mathcal{N}\mathcal{C}_1$ ratio, simplifying to
$\frac{(\mu_0 - \mu_1)^2}{\mu_0^2 + \mu_1^2} = 1 - \frac{2\mu_0 \mu_1}{\mu_0^2 + \mu_1^2}$. -/
theorem cor_exp_rel_nc_nngp_1d_relu_balanced {m : ℕ} (hm : 0 < m) {μ σ : Fin 2 → ℝ}
    (hμ : μ 0 ^ 2 + μ 1 ^ 2 ≠ 0) (hσ : σ 0 ^ 2 + σ 1 ^ 2 ≠ 0) :
    reluLeadingNc1 ![m, m] μ σ / dataLeadingNc1 ![m, m] μ σ =
      (μ 0 - μ 1) ^ 2 / (μ 0 ^ 2 + μ 1 ^ 2) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hnum_eq :
      (∑ c : Fin 2, (((![m, m] c : ℝ) * μ c ^ 2 + (![m, m] c : ℝ) * σ c ^ 2) /
          (totalSamples ![m, m] : ℝ) - μ c ^ 2 / 2)) =
        (σ 0 ^ 2 + σ 1 ^ 2) / 2 := by
    rw [Fin.sum_univ_two, cast_totalSamples_balanced_rel]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hm_ne]; ring
  have hden_relu_eq :
      (∑ c : Fin 2, (μ c ^ 2 / 2 -
          (![m, m] c : ℝ) ^ 2 * μ c ^ 2 / (totalSamples ![m, m] : ℝ) ^ 2)) =
        (μ 0 ^ 2 + μ 1 ^ 2) / 4 := by
    rw [Fin.sum_univ_two, cast_totalSamples_balanced_rel]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hm_ne]; ring
  have hcross_eq :
      (2 / (totalSamples ![m, m] : ℝ) ^ 2) *
          ((![m, m] 0 : ℝ) * μ 0 * ((![m, m] 1 : ℝ) * μ 1)) =
        μ 0 * μ 1 / 2 := by
    rw [cast_totalSamples_balanced_rel]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hm_ne]
  have hnum_ne : (σ 0 ^ 2 + σ 1 ^ 2) / 2 ≠ 0 := div_ne_zero hσ (by norm_num)
  rw [reluLeadingNc1_def, dataLeadingNc1_def, hnum_eq, hden_relu_eq, hcross_eq]
  rw [div_eq_mul_inv ((σ 0 ^ 2 + σ 1 ^ 2) / 2 / ((μ 0 ^ 2 + μ 1 ^ 2) / 4)),
    div_eq_mul_inv ((σ 0 ^ 2 + σ 1 ^ 2) / 2), div_eq_mul_inv ((σ 0 ^ 2 + σ 1 ^ 2) / 2),
    mul_inv, inv_inv]
  field_simp [hnum_ne, hμ]; ring

/-- Symmetric opposite-mean specialization ($\mu_0 = -\mu_1 \ne 0$) of the balanced leading-order
1D $\mathrm{ReLU}$ relative $\mathcal{N}\mathcal{C}_1$ ratio, yielding the value $2$. -/
theorem cor_exp_rel_nc_nngp_1d_relu_symmetric {m : ℕ} (hm : 0 < m) {μ σ : Fin 2 → ℝ}
    (hsym : μ 0 = -μ 1) (hμ₁ : μ 1 ≠ 0) (hσ : σ 0 ^ 2 + σ 1 ^ 2 ≠ 0) :
    reluLeadingNc1 ![m, m] μ σ / dataLeadingNc1 ![m, m] μ σ = 2 := by
  have hμ : μ 0 ^ 2 + μ 1 ^ 2 ≠ 0 := by
    rw [hsym]
    have hpos : 0 < (-μ 1) ^ 2 + μ 1 ^ 2 := by positivity
    exact hpos.ne'
  rw [cor_exp_rel_nc_nngp_1d_relu_balanced hm hμ hσ, hsym]
  have hsq : μ 1 ^ 2 ≠ 0 := pow_ne_zero 2 hμ₁
  field_simp [hsq]; ring

/-- Counterexample showing that the unweighted imbalanced-class relative $\mathcal{N}\mathcal{C}_1$
ratio expression can become strictly negative: for `n = ![3, 1]` and opposite-sign means
`μ = ![-10, 3]`, the unweighted expression evaluates to `-143 / 37 < 0`, whereas the true
asymptotic ratio $(\mu_0 - \mu_1)^2 / (\mu_0^2 + \mu_1^2)$ equals `169 / 109 > 0`. -/
theorem exists_imbalanced_cor_exp_rel_nc_counterexample :
    ∃ (n : Fin 2 → ℕ) (μ : Fin 2 → ℝ),
      0 < n 0 ∧ 0 < n 1 ∧ μ 0 < 0 ∧ 0 < μ 1 ∧
      1 - ((2 / (totalSamples n : ℝ) ^ 2) * ((n 0 : ℝ) * μ 0 * ((n 1 : ℝ) * μ 1))) /
          (∑ c : Fin 2, (μ c ^ 2 / 2 - (n c : ℝ) ^ 2 * μ c ^ 2 / (totalSamples n : ℝ) ^ 2)) =
        -(143 : ℝ) / 37 ∧
      1 - ((2 / (totalSamples n : ℝ) ^ 2) * ((n 0 : ℝ) * μ 0 * ((n 1 : ℝ) * μ 1))) /
          (∑ c : Fin 2, (μ c ^ 2 / 2 - (n c : ℝ) ^ 2 * μ c ^ 2 / (totalSamples n : ℝ) ^ 2)) < 0 ∧
      (μ 0 - μ 1) ^ 2 / (μ 0 ^ 2 + μ 1 ^ 2) = (169 : ℝ) / 109 := by
  refine ⟨![3, 1], ![-10, 3], by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_two, cast_totalSamples_two_rel]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, Nat.cast_one]
    norm_num
  · rw [Fin.sum_univ_two, cast_totalSamples_two_rel]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, Nat.cast_one]
    norm_num
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

private lemma paperExpectedTraceWithin_balanced_rel {m : ℕ} (hm : 0 < m) (V₁ V₂ : Fin 2 → ℝ) :
    paperExpectedTraceWithin ![m, m] V₁ V₂ =
      (((m : ℝ) - 1) / (2 * (m : ℝ))) * ((V₁ 0 - V₂ 0) + (V₁ 1 - V₂ 1)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [paperExpectedTraceWithin_def, Fin.sum_univ_two, cast_totalSamples_balanced_rel]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hm_ne]; ring

private lemma paperExpectedTraceBetween_balanced_rel {m : ℕ} (hm : 0 < m)
    (V₁ V₂ : Fin 2 → ℝ) (V₃ : ℝ) :
    paperExpectedTraceBetween ![m, m] V₁ V₂ V₃ =
      (((m : ℝ) - 1) / (4 * (m : ℝ))) * (V₂ 0 + V₂ 1) +
        (1 / (4 * (m : ℝ))) * (V₁ 0 + V₁ 1) - (1 / 2) * V₃ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [paperExpectedTraceBetween_def, Fin.sum_univ_two, cast_totalSamples_balanced_rel]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hm_ne]; ring

/-- Asymptotic convergence as $m \to \infty$ of the exact balanced finite-sample expected-trace
ratio `(paperExpectedTraceWithin_relu / paperExpectedTraceBetween_relu) /
(paperExpectedTraceWithin_data / paperExpectedTraceBetween_data)` to
$\frac{(\mu_0 - \mu_1)^2}{\mu_0^2 + \mu_1^2}$. -/
theorem tendsto_relu_div_data_expected_trace_ratio_atTop
    {σ_w : ℝ} (hσw : σ_w ≠ 0) {μ σ : Fin 2 → ℝ}
    (hμ : μ 0 ^ 2 + μ 1 ^ 2 ≠ 0) (hσ : σ 0 ^ 2 + σ 1 ^ 2 ≠ 0) :
    Tendsto
      (fun m : ℕ =>
        (paperExpectedTraceWithin ![m, m]
            (fun c => (σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2))
            (fun c => (σ_w ^ 2 / 2) * μ c ^ 2) /
          paperExpectedTraceBetween ![m, m]
            (fun c => (σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2))
            (fun c => (σ_w ^ 2 / 2) * μ c ^ 2) 0) /
        (paperExpectedTraceWithin ![m, m]
            (fun c => σ c ^ 2 + μ c ^ 2) (fun c => μ c ^ 2) /
          paperExpectedTraceBetween ![m, m]
            (fun c => σ c ^ 2 + μ c ^ 2) (fun c => μ c ^ 2) (μ 0 * μ 1)))
      atTop (𝓝 ((μ 0 - μ 1) ^ 2 / (μ 0 ^ 2 + μ 1 ^ 2))) := by
  have hS_pos : 0 < σ 0 ^ 2 + σ 1 ^ 2 :=
    lt_of_le_of_ne (by positivity) hσ.symm
  have hM_pos : 0 < μ 0 ^ 2 + μ 1 ^ 2 :=
    lt_of_le_of_ne (by positivity) hμ.symm
  have hσw2_pos : 0 < σ_w ^ 2 / 2 := by positivity
  have hev :
      (fun m : ℕ =>
        (paperExpectedTraceWithin ![m, m]
            (fun c => (σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2))
            (fun c => (σ_w ^ 2 / 2) * μ c ^ 2) /
          paperExpectedTraceBetween ![m, m]
            (fun c => (σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2))
            (fun c => (σ_w ^ 2 / 2) * μ c ^ 2) 0) /
        (paperExpectedTraceWithin ![m, m]
            (fun c => σ c ^ 2 + μ c ^ 2) (fun c => μ c ^ 2) /
          paperExpectedTraceBetween ![m, m]
            (fun c => σ c ^ 2 + μ c ^ 2) (fun c => μ c ^ 2) (μ 0 * μ 1))) =ᶠ[atTop]
      fun m : ℕ =>
        ((μ 0 - μ 1) ^ 2 + (σ 0 ^ 2 + σ 1 ^ 2) * (m : ℝ)⁻¹) /
          ((μ 0 ^ 2 + μ 1 ^ 2) + (σ 0 ^ 2 + σ 1 ^ 2) * (m : ℝ)⁻¹) := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm_pos : 0 < m := by omega
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_ne : (m : ℝ) ≠ 0 := by linarith
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
    have hW_relu :
        paperExpectedTraceWithin ![m, m]
            (fun c => (σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2))
            (fun c => (σ_w ^ 2 / 2) * μ c ^ 2) =
          (((m : ℝ) - 1) / (2 * (m : ℝ))) * ((σ_w ^ 2 / 2) * (σ 0 ^ 2 + σ 1 ^ 2)) := by
      rw [paperExpectedTraceWithin_balanced_rel hm_pos]; ring
    have hB_relu :
        paperExpectedTraceBetween ![m, m]
            (fun c => (σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2))
            (fun c => (σ_w ^ 2 / 2) * μ c ^ 2) 0 =
          (σ_w ^ 2 / 2) *
            ((1 / 4) * (μ 0 ^ 2 + μ 1 ^ 2) + (1 / (4 * (m : ℝ))) * (σ 0 ^ 2 + σ 1 ^ 2)) := by
      rw [paperExpectedTraceBetween_balanced_rel hm_pos]; field_simp [hm_ne]; ring
    have hW_data :
        paperExpectedTraceWithin ![m, m]
            (fun c => σ c ^ 2 + μ c ^ 2) (fun c => μ c ^ 2) =
          (((m : ℝ) - 1) / (2 * (m : ℝ))) * (σ 0 ^ 2 + σ 1 ^ 2) := by
      rw [paperExpectedTraceWithin_balanced_rel hm_pos]; ring
    have hB_data :
        paperExpectedTraceBetween ![m, m]
            (fun c => σ c ^ 2 + μ c ^ 2) (fun c => μ c ^ 2) (μ 0 * μ 1) =
          (1 / 4) * (μ 0 - μ 1) ^ 2 + (1 / (4 * (m : ℝ))) * (σ 0 ^ 2 + σ 1 ^ 2) := by
      rw [paperExpectedTraceBetween_balanced_rel hm_pos]; field_simp [hm_ne]; ring
    have hden_relu_pos :
        0 < (1 / 4) * (μ 0 ^ 2 + μ 1 ^ 2) + (1 / (4 * (m : ℝ))) * (σ 0 ^ 2 + σ 1 ^ 2) := by
      positivity
    have hden_data_pos :
        0 < (1 / 4) * (μ 0 - μ 1) ^ 2 + (1 / (4 * (m : ℝ))) * (σ 0 ^ 2 + σ 1 ^ 2) := by
      have h1 : 0 ≤ (1 / 4) * (μ 0 - μ 1) ^ 2 := by positivity
      have h2 : 0 < (1 / (4 * (m : ℝ))) * (σ 0 ^ 2 + σ 1 ^ 2) := by positivity
      linarith
    rw [hW_relu, hB_relu, hW_data, hB_data]
    field_simp [hm_ne, hm1_ne, hσw2_pos.ne', hS_pos.ne', hden_relu_pos.ne', hden_data_pos.ne']
  rw [tendsto_congr' hev]
  have hinv : Tendsto (fun m : ℕ => (σ 0 ^ 2 + σ 1 ^ 2) * (m : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply, mul_zero] using
      (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.const_mul (σ 0 ^ 2 + σ 1 ^ 2))
  have hnum_lim :
      Tendsto (fun m : ℕ => (μ 0 - μ 1) ^ 2 + (σ 0 ^ 2 + σ 1 ^ 2) * (m : ℝ)⁻¹)
        atTop (𝓝 ((μ 0 - μ 1) ^ 2)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  have hden_lim :
      Tendsto (fun m : ℕ => (μ 0 ^ 2 + μ 1 ^ 2) + (σ 0 ^ 2 + σ 1 ^ 2) * (m : ℝ)⁻¹)
        atTop (𝓝 (μ 0 ^ 2 + μ 1 ^ 2)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  exact hnum_lim.div hden_lim hμ

/-! ### Exact Algebraic Linear-Data Kernel Traces and $O(N)$ Bound -/

private theorem kernelTraceWithin_eq_rel {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) :
    kernelTraceWithin n Q X =
      (1 / (totalSamples n : ℝ)) * (∑ p, Q (X p) (X p)) -
        (1 / (totalSamples n : ℝ)) * ∑ c : Fin C, (1 / (n c : ℝ)) *
          ∑ i : Fin (n c), ∑ j : Fin (n c), Q (X ⟨c, i⟩) (X ⟨c, j⟩) := rfl

private theorem kernelTraceBetween_eq_rel {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) :
    kernelTraceBetween n Q X =
      (1 / (C : ℝ)) * (∑ c : Fin C, (1 / (n c : ℝ) ^ 2) *
          ∑ i : Fin (n c), ∑ j : Fin (n c), Q (X ⟨c, i⟩) (X ⟨c, j⟩)) -
        (2 / ((C : ℝ) * (totalSamples n : ℝ))) *
          (∑ c : Fin C, (1 / (n c : ℝ)) * ∑ i : Fin (n c), ∑ p, Q (X ⟨c, i⟩) (X p)) +
        (1 / (totalSamples n : ℝ) ^ 2) * ∑ p, ∑ q, Q (X p) (X q) := rfl

/-- Exact algebraic within-class trace for `linearDataKernel1D` in terms of classwise sample
first and second moments (valid for all real inputs `X`). -/
theorem kernelTraceWithin_linearData_eq {n : Fin 2 → ℕ} (hn : ∀ c, 0 < n c)
    (X : ((c : Fin 2) × Fin (n c)) → ℝ) :
    kernelTraceWithin n linearDataKernel1D X =
      ((n 0 : ℝ) / (totalSamples n : ℝ)) * (sampleMeanSq n X 0 - sampleMean n X 0 ^ 2) +
        ((n 1 : ℝ) / (totalSamples n : ℝ)) * (sampleMeanSq n X 1 - sampleMean n X 1 ^ 2) := by
  have hn0 : (n 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn 0).ne'
  have hn1 : (n 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn 1).ne'
  have hN : (totalSamples n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (totalSamples_pos two_pos hn).ne'
  have hdiag : (∑ p : (c : Fin 2) × Fin (n c), linearDataKernel1D (X p) (X p)) =
      (n 0 : ℝ) * sampleMeanSq n X 0 + (n 1 : ℝ) * sampleMeanSq n X 1 := by
    rw [Fintype.sum_sigma, Fin.sum_univ_two]
    simp only [linearDataKernel1D_def, sampleMeanSq_def, ← sq]
    field_simp [hn0, hn1]
  have hblk (c : Fin 2) :
      (∑ i : Fin (n c), ∑ j : Fin (n c), linearDataKernel1D (X ⟨c, i⟩) (X ⟨c, j⟩)) =
        (n c : ℝ) ^ 2 * sampleMean n X c ^ 2 := by
    have hnc : (n c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn c).ne'
    simp only [linearDataKernel1D_def, ← Finset.mul_sum, ← Finset.sum_mul, sampleMean_def]
    field_simp [hnc]
  rw [kernelTraceWithin_eq_rel, hdiag, Fin.sum_univ_two, hblk 0, hblk 1]
  field_simp [hn0, hn1, hN]; ring

/-- Exact algebraic between-class trace for `linearDataKernel1D` in terms of classwise sample
means (valid for all real inputs `X`):
$\frac{n_0^2 + n_1^2}{2 N^2} (\overline{X}_0 - \overline{X}_1)^2$. -/
theorem kernelTraceBetween_linearData_eq {n : Fin 2 → ℕ} (hn : ∀ c, 0 < n c)
    (X : ((c : Fin 2) × Fin (n c)) → ℝ) :
    kernelTraceBetween n linearDataKernel1D X =
      (((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) / (2 * (totalSamples n : ℝ) ^ 2)) *
        (sampleMean n X 0 - sampleMean n X 1) ^ 2 := by
  have hn0 : (n 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn 0).ne'
  have hn1 : (n 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn 1).ne'
  have hN_eq : (totalSamples n : ℝ) = (n 0 : ℝ) + (n 1 : ℝ) := cast_totalSamples_two_rel n
  have hN : (totalSamples n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (totalSamples_pos two_pos hn).ne'
  have hsum_c (c : Fin 2) : (∑ i : Fin (n c), X ⟨c, i⟩) = (n c : ℝ) * sampleMean n X c := by
    have hnc : (n c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn c).ne'
    rw [sampleMean_def]; field_simp [hnc]
  have hsum_all : (∑ p : (c : Fin 2) × Fin (n c), X p) =
      (n 0 : ℝ) * sampleMean n X 0 + (n 1 : ℝ) * sampleMean n X 1 := by
    rw [Fintype.sum_sigma, Fin.sum_univ_two, hsum_c 0, hsum_c 1]
  have hblk (c : Fin 2) :
      (∑ i : Fin (n c), ∑ j : Fin (n c), linearDataKernel1D (X ⟨c, i⟩) (X ⟨c, j⟩)) =
        (n c : ℝ) ^ 2 * sampleMean n X c ^ 2 := by
    simp only [linearDataKernel1D_def, ← Finset.mul_sum, ← Finset.sum_mul, hsum_c c]; ring
  have hcross (c : Fin 2) :
      (∑ i : Fin (n c), ∑ p : (c' : Fin 2) × Fin (n c'), linearDataKernel1D (X ⟨c, i⟩) (X p)) =
        (n c : ℝ) * sampleMean n X c *
          ((n 0 : ℝ) * sampleMean n X 0 + (n 1 : ℝ) * sampleMean n X 1) := by
    simp only [linearDataKernel1D_def, ← Finset.mul_sum, ← Finset.sum_mul, hsum_c c, hsum_all]
  have hall :
      (∑ p : (c : Fin 2) × Fin (n c), ∑ q : (c : Fin 2) × Fin (n c),
          linearDataKernel1D (X p) (X q)) =
        ((n 0 : ℝ) * sampleMean n X 0 + (n 1 : ℝ) * sampleMean n X 1) ^ 2 := by
    simp only [linearDataKernel1D_def, ← Finset.mul_sum, ← Finset.sum_mul, hsum_all]; ring
  rw [kernelTraceBetween_eq_rel]
  simp only [Fin.sum_univ_two, Nat.cast_ofNat,
    hblk 0, hblk 1, hcross 0, hcross 1, hall, hN_eq]
  rw [hN_eq] at hN
  field_simp [hn0, hn1, hN]; ring

/-- Under positive class sizes `∀ c, 0 < n c` and sign separation `IsSignSeparated1D X`,
`kernelNc1 n linearDataKernel1D X` satisfies
$0 \le \mathcal{N}\mathcal{C}_1(\mathbf{X}) \le 4 N$. -/
theorem kernelNc1_linearData_nonneg_and_le {n : Fin 2 → ℕ} (hn : ∀ c, 0 < n c)
    {X : ((c : Fin 2) × Fin (n c)) → ℝ} (hsep : IsSignSeparated1D X) :
    0 ≤ kernelNc1 n linearDataKernel1D X ∧
      kernelNc1 n linearDataKernel1D X ≤ 4 * (totalSamples n : ℝ) := by
  have hN_eq : (totalSamples n : ℝ) = (n 0 : ℝ) + (n 1 : ℝ) := cast_totalSamples_two_rel n
  have hN_pos : (0 : ℝ) < (totalSamples n : ℝ) := Nat.cast_pos.mpr (totalSamples_pos two_pos hn)
  have hd0 := sampleMean_sq_le_sampleMeanSq X 0 (hn 0)
  have hd1 := sampleMean_sq_le_sampleMeanSq X 1 (hn 1)
  have hm0_le := sampleMeanSq_le_card_mul_sampleMean_sq_of_signSeparated hsep 0 (hn 0)
  have hm1_le := sampleMeanSq_le_card_mul_sampleMean_sq_of_signSeparated hsep 1 (hn 1)
  have hn0_pos : (0 : ℝ) < (n 0 : ℝ) := Nat.cast_pos.mpr (hn 0)
  have hn1_pos : (0 : ℝ) < (n 1 : ℝ) := Nat.cast_pos.mpr (hn 1)
  have hm0_neg : sampleMean n X 0 < 0 := by
    rw [sampleMean_def]
    have hsum : ∑ i : Fin (n 0), X ⟨0, i⟩ < 0 :=
      Finset.sum_neg (fun i _ => hsep.1 i)
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn 0⟩⟩)
    exact mul_neg_of_pos_of_neg (by positivity) hsum
  have hm1_pos : 0 < sampleMean n X 1 := by
    rw [sampleMean_def]
    have hsum : 0 < ∑ j : Fin (n 1), X ⟨1, j⟩ :=
      Finset.sum_pos (fun j _ => hsep.2 j)
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn 1⟩⟩)
    exact mul_pos (by positivity) hsum
  set M1sq : ℝ := sampleMean n X 0 ^ 2 + sampleMean n X 1 ^ 2
  have hdiff_ge : M1sq ≤ (sampleMean n X 0 - sampleMean n X 1) ^ 2 := by
    dsimp only [M1sq]
    have hprod : sampleMean n X 0 * sampleMean n X 1 < 0 := mul_neg_of_neg_of_pos hm0_neg hm1_pos
    nlinarith
  have hW_nn : 0 ≤ kernelTraceWithin n linearDataKernel1D X := by
    rw [kernelTraceWithin_linearData_eq hn]
    exact add_nonneg
      (mul_nonneg (by positivity) (sub_nonneg.mpr hd0))
      (mul_nonneg (by positivity) (sub_nonneg.mpr hd1))
  have hB_nn : 0 ≤ kernelTraceBetween n linearDataKernel1D X := by
    rw [kernelTraceBetween_linearData_eq hn]; positivity
  have hB_ge : (1 / 4) * M1sq ≤ kernelTraceBetween n linearDataKernel1D X := by
    rw [kernelTraceBetween_linearData_eq hn]
    have hcoef :
        (1 / 4 : ℝ) ≤ ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) / (2 * (totalSamples n : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity), hN_eq]; nlinarith [sq_nonneg ((n 0 : ℝ) - (n 1 : ℝ))]
    calc (1 / 4) * M1sq
        ≤ (((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) / (2 * (totalSamples n : ℝ) ^ 2)) * M1sq :=
          mul_le_mul_of_nonneg_right hcoef (by dsimp only [M1sq]; positivity)
      _ ≤ (((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) / (2 * (totalSamples n : ℝ) ^ 2)) *
            (sampleMean n X 0 - sampleMean n X 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hdiff_ge (by positivity)
  have hc_le (c : Fin 2) (hmc : sampleMeanSq n X c ≤ (n c : ℝ) * sampleMean n X c ^ 2) :
      ((n c : ℝ) / (totalSamples n : ℝ)) * (sampleMeanSq n X c - sampleMean n X c ^ 2) ≤
        (totalSamples n : ℝ) * sampleMean n X c ^ 2 := by
    have hsub : sampleMeanSq n X c - sampleMean n X c ^ 2 ≤ (n c : ℝ) * sampleMean n X c ^ 2 := by
      linarith [sq_nonneg (sampleMean n X c)]
    have hm := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ (n c : ℝ) / (totalSamples n : ℝ))
    refine hm.trans ?_
    have hnsq : ((n c : ℝ) / (totalSamples n : ℝ)) * (n c : ℝ) ≤ (totalSamples n : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos, hN_eq]
      have h0 : (0 : ℝ) ≤ (n 0 : ℝ) := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ (n 1 : ℝ) := Nat.cast_nonneg _
      fin_cases c
      · change (n 0 : ℝ) * (n 0 : ℝ) ≤ ((n 0 : ℝ) + (n 1 : ℝ)) * ((n 0 : ℝ) + (n 1 : ℝ))
        nlinarith
      · change (n 1 : ℝ) * (n 1 : ℝ) ≤ ((n 0 : ℝ) + (n 1 : ℝ)) * ((n 0 : ℝ) + (n 1 : ℝ))
        nlinarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hnsq (sq_nonneg _)
  have hW_le : kernelTraceWithin n linearDataKernel1D X ≤ (totalSamples n : ℝ) * M1sq := by
    rw [kernelTraceWithin_linearData_eq hn]
    calc ((n 0 : ℝ) / (totalSamples n : ℝ)) * (sampleMeanSq n X 0 - sampleMean n X 0 ^ 2) +
          ((n 1 : ℝ) / (totalSamples n : ℝ)) * (sampleMeanSq n X 1 - sampleMean n X 1 ^ 2)
        ≤ (totalSamples n : ℝ) * sampleMean n X 0 ^ 2 +
            (totalSamples n : ℝ) * sampleMean n X 1 ^ 2 :=
          add_le_add (hc_le 0 hm0_le) (hc_le 1 hm1_le)
      _ = (totalSamples n : ℝ) * M1sq := by dsimp only [M1sq]; ring
  have hmul :
      kernelTraceWithin n linearDataKernel1D X ≤
        4 * (totalSamples n : ℝ) * kernelTraceBetween n linearDataKernel1D X := by
    calc kernelTraceWithin n linearDataKernel1D X
        ≤ (totalSamples n : ℝ) * M1sq := hW_le
      _ = (4 * (totalSamples n : ℝ)) * ((1 / 4) * M1sq) := by ring
      _ ≤ (4 * (totalSamples n : ℝ)) * kernelTraceBetween n linearDataKernel1D X :=
          mul_le_mul_of_nonneg_left hB_ge (by positivity)
  refine ⟨by rw [kernelNc1_def]; exact div_nonneg hW_nn hB_nn, ?_⟩
  rw [kernelNc1_def]
  exact div_le_of_le_mul₀ hB_nn (by positivity) hmul

end Papers.arxiv_2406_02105
