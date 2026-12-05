module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Saber Jafarpour, Yongxin Chen,
   "Probabilistic Reachability of Discrete-Time Nonlinear Stochastic Systems", arXiv:2409.09334
   (v1), https://arxiv.org/abs/2409.09334v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2409_09334.Defs

import PaperLib.Probability.RademacherMenshov
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Expectation Bounds, Markov Tail Bounds, and Sub-Gaussian Norm Concentration

This module formalizes Section 3 of the paper:
1. Sub-Gaussian Euclidean norm concentration (`lemma: concentration`, `eq: concentration norm`)
   via volumetric unit-sphere $\varepsilon$-nets and one-sided Chernoff union bounds.
2. Second-moment coordinate bounds for sub-Gaussian random vectors and the nonlinear discrete-time
   mean-squared deviation bound $\mathbb{E}[\|X_t - x_t\|^2] \le n \Psi_t$ (`prop: bound of E`,
   `eq: thm E`), established via filtration independence and orthogonal cross-term cancellation.
3. Markov's inequality corollaries (`eq: Markov`, `eq: sq-root bound`) yielding the conservative
   $O(\sqrt{1 / \delta})$ deviation radius.
4. Linear system error unwinding (`eq: lin Xt-xt`), variance proxy accumulation, and sub-Gaussian
   norm concentration recovery (`eq: lin sv bound`).

## Main declarations

- `Papers.arxiv_2409_09334.subGaussian_norm_tail_le`,
  `Papers.arxiv_2409_09334.subGaussian_norm_concentration`: $\varepsilon$-net norm concentration
  for sub-Gaussian random vectors in $\mathbb{R}^n$ (`lemma: concentration`).
- `Papers.arxiv_2409_09334.IsSubGaussianVec.integrable_norm_sq`,
  `Papers.arxiv_2409_09334.IsSubGaussianVec.memLp_two`,
  `Papers.arxiv_2409_09334.IsSubGaussianVec.integral_norm_sq_le`: square-integrability and
  second-moment bound $\mathbb{E}[\|w\|^2] \le n \sigma^2$.
- `Papers.arxiv_2409_09334.stochDev_sq_integrable`,
  `Papers.arxiv_2409_09334.stochDev_sq_integral_le`: second-moment stochastic deviation bound
  (`prop: bound of E`).
- `Papers.arxiv_2409_09334.probReal_norm_le_of_sq_integral_le`,
  `Papers.arxiv_2409_09334.stochDev_markov_of_pos`,
  `Papers.arxiv_2409_09334.stochDev_markov_bound`: Markov probability bounds (`eq: Markov`,
  `eq: sq-root bound`).
- `Papers.arxiv_2409_09334.isDriftLipschitz_linear`,
  `Papers.arxiv_2409_09334.linear_stochDev_eq_sum`,
  `Papers.arxiv_2409_09334.linear_stochDev_eq_sum_reflect`,
  `Papers.arxiv_2409_09334.linear_stochDev_isSubGaussianVec`,
  `Papers.arxiv_2409_09334.linear_stochDev_prob_bound`: linear dynamics Lipschitz constant,
  sum representation, sub-Gaussianity, and $\sqrt{\log(1/\delta)}$ deviation bound.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.09334v1`, Section 3):
- `\label{prop: bound of E}`, `\eqref{eq: thm E}`: `stochDev_sq_integrable`,
  `stochDev_sq_integral_le`.
- `\eqref{eq: Markov}`, `\eqref{eq: sq-root bound}`: `stochDev_markov_of_pos`,
  `stochDev_markov_bound`.
- `\eqref{eq: lin Xt-xt}`, `\eqref{eq: cov lin Xt-xt}`, `\eqref{eq: lin sv bound}`:
  `isDriftLipschitz_linear`, `linear_stochDev_eq_sum`, `linear_stochDev_isSubGaussianVec`,
  `linear_stochDev_prob_bound`.
- `\label{lemma: concentration}`, `\eqref{eq: concentration norm}`:
  `subGaussian_norm_tail_le`, `subGaussian_norm_concentration`.

## Formalization Notes

- In `prop: bound of E` (`eq: thm E`), `stochDev_sq_integral_le` uses the division-free `capPsi`
  sum $\sum_{k=0}^{t-1} \sigma_k^2 \prod_{j=k+1}^{t-1} L_j^2$ so that zero Lipschitz constants
  ($L_k = 0$) are handled without dividing by zero (`README.md#formalization-notes` item E1).
-/

public section

namespace Papers.arxiv_2409_09334

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### 1. Sub-Gaussian Norm Concentration (`lemma: concentration`) -/

section NormConcentration

private theorem subGaussian_norm_tail_le_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {X : Ω → EuclideanSpace ℝ (Fin n)}
    {σ δ ε : ℝ} (hX : IsSubGaussianVec X σ P) (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    P.real {ω | √(σ ^ 2 * (eps1 ε * n + eps2 ε * Real.log (1 / δ))) ≤ ‖X ω‖} ≤ δ := by
  let η : ℝ≥0 := ⟨ε, hε0.le⟩
  have hη_ne : η ≠ 0 := NNReal.coe_ne_zero.mp hε0.ne'
  have hη_lt : η < 1 := by exact_mod_cast hε1
  obtain ⟨N, hNsub, hcover, hcard⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin n)) hη_ne
  have hNne : N.Nonempty := by
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by simp [e₀]
    exact Finset.coe_nonempty.mp (hcover.nonempty ⟨e₀, he₀⟩)
  have hcard_le : (N.card : ℝ) ≤ (1 + 2 / ε) ^ n := by
    rw [finrank_euclideanSpace_fin] at hcard
    exact hcard
  have hlogδ : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have heps1 : 0 ≤ eps1 ε := eps1_nonneg hε0
  have heps2 : 0 ≤ eps2 ε := eps2_nonneg ε
  have hrad_nonneg : 0 ≤ σ ^ 2 * (eps1 ε * n + eps2 ε * Real.log (1 / δ)) :=
    mul_nonneg (sq_nonneg _)
      (add_nonneg (mul_nonneg heps1 (Nat.cast_nonneg _)) (mul_nonneg heps2 hlogδ.le))
  set r : ℝ := √(σ ^ 2 * (eps1 ε * n + eps2 ε * Real.log (1 / δ)))
  have hc_pos : 0 < varProxy σ := by
    rw [← NNReal.coe_pos, coe_varProxy]
    positivity
  have htail := hX.to_isSubgaussianVec.measure_norm_ge_le_of_isCover_sphere hNne
    (hNsub.trans Metric.sphere_subset_closedBall) hη_lt hcover hc_pos
    (t := r) (Real.sqrt_nonneg _)
  have h1mε : 1 - ε ≠ 0 := sub_ne_zero.mpr hε1.ne'
  have hexp_arg :
      -((1 - (η : ℝ)) * r) ^ 2 / (2 * (varProxy σ : ℝ)) =
        -(n * Real.log (1 + 2 / ε) + Real.log (1 / δ)) := by
    rw [coe_varProxy]
    change -((1 - ε) * r) ^ 2 / (2 * σ ^ 2) = -(n * Real.log (1 + 2 / ε) + Real.log (1 / δ))
    rw [mul_pow, Real.sq_sqrt hrad_nonneg, eps1_def, eps2_def]
    field_simp [h1mε, hσ.ne']
  have h1e_pos : 0 < 1 + 2 / ε := by positivity
  have hexp_val :
      Real.exp (-((1 - (η : ℝ)) * r) ^ 2 / (2 * (varProxy σ : ℝ))) =
        ((1 + 2 / ε) ^ n)⁻¹ * δ := by
    rw [hexp_arg, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
      ← Real.log_pow (1 + 2 / ε) n, Real.exp_log (pow_pos h1e_pos n),
      Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv]
  exact calc
    P.real {ω | r ≤ ‖X ω‖}
        ≤ N.card * Real.exp (-((1 - (η : ℝ)) * r) ^ 2 / (2 * (varProxy σ : ℝ))) := htail
    _ = N.card * (((1 + 2 / ε) ^ n)⁻¹ * δ) := by rw [hexp_val]
    _ ≤ (1 + 2 / ε) ^ n * (((1 + 2 / ε) ^ n)⁻¹ * δ) :=
      mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = δ := mul_inv_cancel_left₀ (pow_pos h1e_pos n).ne' δ

/-- Tail upper bound for sub-Gaussian vectors: for every sub-Gaussian vector $X \in \mathbb{R}^n$
with variance proxy $\sigma^2$, $\delta \in (0, 1)$, and $\varepsilon \in (0, 1)$, the strict
exceedance event has probability at most $\delta$. -/
theorem subGaussian_norm_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)} {σ δ ε : ℝ}
    (hX : IsSubGaussianVec X σ P) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    P.real {ω | √(σ ^ 2 * (eps1 ε * n + eps2 ε * Real.log (1 / δ))) < ‖X ω‖} ≤ δ := by
  let r : ℝ := √(σ ^ 2 * (eps1 ε * n + eps2 ε * Real.log (1 / δ)))
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : {ω | r < ‖X ω‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hx0 : X ω = 0 := Subsingleton.elim _ _
      simpa [hx0] using hr_nonneg
    rw [hempty, measureReal_empty]
    exact hδ0.le
  rcases eq_or_lt_of_le hX.1 with hσ0 | hσpos
  · have hae_coord : ∀ j : Fin n, ∀ᵐ ω ∂P, X ω j = 0 := fun j ↦ by
      have hcoord := hX.to_isSubgaussianVec.hasSubgaussianMGF_coord_euclideanSpace j
      have hproxy : varProxy σ = 0 := NNReal.coe_injective (by simp [← hσ0])
      rw [hproxy] at hcoord
      exact hcoord.ae_eq_zero_of_hasSubgaussianMGF_zero
    have hae_zero : ∀ᵐ ω ∂P, X ω = 0 := by
      filter_upwards [ae_all_iff.mpr hae_coord] with ω hω
      ext j
      exact hω j
    have hnull : P {ω | r < ‖X ω‖} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae_zero] with ω hω
      simp only [not_lt]
      simpa [hω] using hr_nonneg
    rw [Measure.real, hnull, ENNReal.toReal_zero]
    exact hδ0.le
  · have hsub : {ω | r < ‖X ω‖} ⊆ {ω | r ≤ ‖X ω‖} := fun _ (hω : _ < _) ↦ hω.le
    exact (measureReal_mono hsub (measure_ne_top P _)).trans
      (subGaussian_norm_tail_le_of_pos hn hX hσpos hδ0 hδ1 hε0 hε1)

/-- Norm concentration for sub-Gaussian random vectors: if $X \in \mathbb{R}^n$ is sub-Gaussian
with variance proxy $\sigma^2$, then for every $\delta \in (0, 1)$ and $\varepsilon \in (0, 1)$,
$\mathbb{P}(\|X\| \le \sqrt{\sigma^2 (\varepsilon_1 n + \varepsilon_2 \log(1/\delta))}) \ge
1 - \delta$. -/
theorem subGaussian_norm_concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)} {σ δ ε : ℝ}
    (hX : IsSubGaussianVec X σ P) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - δ ≤ P.real {ω | ‖X ω‖ ≤ √(σ ^ 2 * (eps1 ε * n + eps2 ε * Real.log (1 / δ)))} := by
  let r : ℝ := √(σ ^ 2 * (eps1 ε * n + eps2 ε * Real.log (1 / δ)))
  have hmeas_norm : AEMeasurable (fun ω ↦ ‖X ω‖) P :=
    hX.to_isSubgaussianVec.integrable_norm_euclideanSpace.aestronglyMeasurable.aemeasurable
  have hnm : NullMeasurableSet {ω | r < ‖X ω‖} P :=
    hmeas_norm.nullMeasurable measurableSet_Ioi
  rw [show {ω | ‖X ω‖ ≤ r} = {ω | r < ‖X ω‖}ᶜ by ext ω; simp [not_lt],
    probReal_compl_eq_one_sub₀ hnm]
  linarith [subGaussian_norm_tail_le hX hδ0 hδ1 hε0 hε1]

end NormConcentration

/-! ### 2. Second-Moment Bounds & Expectation Bound (`prop: bound of E`) -/

section SecondMomentAndExpectation

/-- The squared Euclidean norm $\|w\|^2$ of a sub-Gaussian vector in $\mathbb{R}^n$ is
$P$-integrable. -/
theorem IsSubGaussianVec.integrable_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {w : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hw : IsSubGaussianVec w σ P) :
    Integrable (fun ω ↦ ‖w ω‖ ^ 2) P := by
  have hcoord := hw.to_isSubgaussianVec.hasSubgaussianMGF_coord_euclideanSpace
  have hsum : Integrable (fun ω ↦ ∑ j : Fin n, (w ω j) ^ 2) P :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hcoord j).memLp 2 |>.integrable_sq
  refine hsum.congr (ae_of_all P fun ω ↦ ?_)
  simp [EuclideanSpace.norm_sq_eq]

/-- Any sub-Gaussian random vector $w : \Omega \to \mathbb{R}^n$ on a probability space belongs to
$L^2(P)$. -/
theorem IsSubGaussianVec.memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {w : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hw : IsSubGaussianVec w σ P) :
    MemLp w 2 P := by
  have hcoord := hw.to_isSubgaussianVec.hasSubgaussianMGF_coord_euclideanSpace
  have haesm : AEStronglyMeasurable w P := by
    have hpi : AEMeasurable (fun ω ↦ (w ω).ofLp) P :=
      aemeasurable_pi_iff.mpr fun j ↦ (hcoord j).aemeasurable
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp_aemeasurable hpi).congr
      (.of_forall fun ω ↦ by simp) |>.aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm haesm).mpr hw.integrable_norm_sq

/-- Second-moment upper bound for sub-Gaussian vectors in $\mathbb{R}^n$:
$\mathbb{E}[\|w\|^2] \le n \sigma^2$. -/
theorem IsSubGaussianVec.integral_norm_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {w : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hw : IsSubGaussianVec w σ P) :
    ∫ ω, ‖w ω‖ ^ 2 ∂P ≤ n * σ ^ 2 := by
  have hcoord := hw.to_isSubgaussianVec.hasSubgaussianMGF_coord_euclideanSpace
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)), Integrable (fun ω ↦ (w ω j) ^ 2) P :=
    fun j _ ↦ (hcoord j).memLp 2 |>.integrable_sq
  calc
    ∫ ω, ‖w ω‖ ^ 2 ∂P
        = ∫ ω, ∑ j : Fin n, (w ω j) ^ 2 ∂P := by
          refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
          simp [EuclideanSpace.norm_sq_eq]
    _ = ∑ j : Fin n, ∫ ω, (w ω j) ^ 2 ∂P := integral_finsetSum Finset.univ hint
    _ ≤ ∑ _j : Fin n, (varProxy σ : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ (hcoord j).integral_sq_le
    _ = n * σ ^ 2 := by simp [coe_varProxy]

@[instance_reducible]
private def noiseFiltration {Ω E : Type*} [MeasurableSpace E]
    (w : ℕ → Ω → E) (t : ℕ) : MeasurableSpace Ω :=
  ⨆ k ∈ Set.Iio t, MeasurableSpace.comap (w k) inferInstance

private lemma noiseFiltration_le {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {w : ℕ → Ω → E} (hw : ∀ k, Measurable (w k)) (t : ℕ) :
    noiseFiltration w t ≤ mΩ :=
  iSup₂_le fun k _ ↦ (hw k).comap_le

private lemma noiseFiltration_mono {Ω E : Type*} [MeasurableSpace E]
    (w : ℕ → Ω → E) {s t : ℕ} (hst : s ≤ t) :
    noiseFiltration w s ≤ noiseFiltration w t :=
  biSup_mono fun _ hk ↦ lt_of_lt_of_le hk hst

private lemma indep_noiseFiltration {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {P : Measure Ω} {w : ℕ → Ω → E} (hw_meas : ∀ k, Measurable (w k))
    (hw_indep : iIndepFun w P) (t : ℕ) :
    Indep (noiseFiltration w t) (MeasurableSpace.comap (w t) inferInstance) P := by
  have hind := indep_iSup_of_disjoint (fun k ↦ (hw_meas k).comap_le) hw_indep
    (Set.disjoint_singleton_right.mpr (Set.mem_Iio.not.mpr (lt_irrefl t)))
  exact indep_of_indep_of_le_right hind
    (le_biSup (fun k ↦ MeasurableSpace.comap (w k) inferInstance) (Set.mem_singleton t))

private lemma isDriftLipschitz_continuous {E U : Type*} [PseudoMetricSpace E]
    {f : E → U → ℕ → E} {L : ℕ → ℝ} (hLip : IsDriftLipschitz f L) (u : U) (k : ℕ) :
    Continuous (fun x ↦ f x u k) := by
  have hK : LipschitzWith ⟨L k, hLip.nonneg k⟩ (fun x ↦ f x u k) :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ hLip.dist_le k x y u
  exact hK.continuous

private lemma measurable_stochTrajectory_noiseFiltration {Ω : Type*} {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)}
    {L : ℕ → ℝ} (hLip : IsDriftLipschitz f L) (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    Measurable[noiseFiltration w t] (stochTrajectory f w x₀ u t) := by
  induction t with
  | zero =>
    have h0 : stochTrajectory f w x₀ u 0 = fun _ ↦ x₀ := by
      ext ω j
      simp [stochTrajectory_zero]
    rw [h0]
    exact measurable_const
  | succ t ih =>
    have hsucc : stochTrajectory f w x₀ u (t + 1) =
        fun ω ↦ f (stochTrajectory f w x₀ u t ω) (u t) t + w t ω := by
      ext ω j
      simp [stochTrajectory_succ]
    rw [hsucc]
    have hprev : Measurable[noiseFiltration w (t + 1)] (stochTrajectory f w x₀ u t) :=
      ih.mono (noiseFiltration_mono w (Nat.le_succ t)) le_rfl
    have hf : Measurable[noiseFiltration w (t + 1)]
        (fun ω ↦ f (stochTrajectory f w x₀ u t ω) (u t) t) :=
      (isDriftLipschitz_continuous hLip (u t) t).measurable.comp hprev
    have hwt : Measurable[noiseFiltration w (t + 1)] (w t) :=
      (measurable_iff_comap_le.mpr le_rfl).mono
        (le_biSup (fun k ↦ MeasurableSpace.comap (w k) inferInstance) (Nat.lt_succ_self t)) le_rfl
    exact hf.add hwt

private lemma stochDev_sq_integrable_and_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)}
    {L σ : ℕ → ℝ} (hLip : IsDriftLipschitz f L)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_subG : ∀ k, IsSubGaussianVec (w k) (σ k) P) (hw_indep : iIndepFun w P)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    Integrable (fun ω ↦ ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖ ^ 2) P ∧
      ∫ ω, ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖ ^ 2 ∂P ≤
        n * capPsi L σ t := by
  induction t with
  | zero =>
    simp only [stochTrajectory_zero, detTrajectory_zero, sub_self, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, capPsi_zero, mul_zero]
    exact ⟨integrable_zero _ _ P, by simp⟩
  | succ t ih =>
    let v : Ω → EuclideanSpace ℝ (Fin n) :=
      fun ω ↦ stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t
    let β : Ω → EuclideanSpace ℝ (Fin n) :=
      fun ω ↦ f (stochTrajectory f w x₀ u t ω) (u t) t - f (detTrajectory f x₀ u t) (u t) t
    have ih_int : Integrable (fun ω ↦ ‖v ω‖ ^ 2) P := ih.1
    have ih_le : ∫ ω, ‖v ω‖ ^ 2 ∂P ≤ n * capPsi L σ t := ih.2
    have hv_succ : ∀ ω,
        stochTrajectory f w x₀ u (t + 1) ω - detTrajectory f x₀ u (t + 1) = β ω + w t ω :=
      fun ω ↦ by
        rw [stochTrajectory_succ, detTrajectory_succ]
        dsimp only [β]
        abel
    have hβ_bound : ∀ ω, ‖β ω‖ ≤ L t * ‖v ω‖ :=
      fun ω ↦ hLip.norm_sub_le t (stochTrajectory f w x₀ u t ω) (detTrajectory f x₀ u t) (u t)
    have hβ_filt : Measurable[noiseFiltration w t] β :=
      ((isDriftLipschitz_continuous hLip (u t) t).sub continuous_const).measurable.comp
        (measurable_stochTrajectory_noiseFiltration hLip w x₀ u t)
    have hβ_meas : Measurable β := hβ_filt.mono (noiseFiltration_le hw_meas t) le_rfl
    have hβ_sq_bound : ∀ ω, ‖β ω‖ ^ 2 ≤ L t ^ 2 * ‖v ω‖ ^ 2 := fun ω ↦ by
      have h1 : ‖β ω‖ ^ 2 ≤ (L t * ‖v ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hβ_bound ω) 2
      simpa [mul_pow] using h1
    have hβ_sq_int : Integrable (fun ω ↦ ‖β ω‖ ^ 2) P := by
      refine Integrable.mono' (ih_int.const_mul (L t ^ 2))
        (hβ_meas.norm.pow_const 2).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hβ_sq_bound ω
    have hβ_memLp : MemLp β 2 P :=
      (memLp_two_iff_integrable_sq_norm hβ_meas.aestronglyMeasurable).mpr hβ_sq_int
    have hw_memLp : MemLp (w t) 2 P := (hw_subG t).memLp_two
    have hind_βw : β ⟂ᵢ[P] w t :=
      indep_of_indep_of_le_left (indep_noiseFiltration hw_meas hw_indep t) hβ_filt.comap_le
    obtain ⟨h_inner_int, h_inner_zero⟩ :=
      hind_βw.integral_inner_eq_zero_right hβ_memLp hw_memLp (hw_subG t).2.1
    have hw_sq_int : Integrable (fun ω ↦ ‖w t ω‖ ^ 2) P := (hw_subG t).integrable_norm_sq
    have hexpand : ∀ ω,
        ‖stochTrajectory f w x₀ u (t + 1) ω - detTrajectory f x₀ u (t + 1)‖ ^ 2 =
          ‖β ω‖ ^ 2 + 2 * ⟪β ω, w t ω⟫ + ‖w t ω‖ ^ 2 := fun ω ↦ by
      rw [hv_succ ω, norm_add_sq_real]
    have hsum_int : Integrable (fun ω ↦ ‖β ω‖ ^ 2 + 2 * ⟪β ω, w t ω⟫ + ‖w t ω‖ ^ 2) P :=
      (hβ_sq_int.add (h_inner_int.const_mul 2)).add hw_sq_int
    refine ⟨hsum_int.congr (ae_of_all P fun ω ↦ (hexpand ω).symm), ?_⟩
    have hβ_int_le : ∫ ω, ‖β ω‖ ^ 2 ∂P ≤ L t ^ 2 * ∫ ω, ‖v ω‖ ^ 2 ∂P := by
      calc
        ∫ ω, ‖β ω‖ ^ 2 ∂P
            ≤ ∫ ω, L t ^ 2 * ‖v ω‖ ^ 2 ∂P :=
          integral_mono hβ_sq_int (ih_int.const_mul (L t ^ 2)) hβ_sq_bound
        _ = L t ^ 2 * ∫ ω, ‖v ω‖ ^ 2 ∂P := integral_const_mul _ _
    calc
      ∫ ω, ‖stochTrajectory f w x₀ u (t + 1) ω - detTrajectory f x₀ u (t + 1)‖ ^ 2 ∂P
          = ∫ ω, (‖β ω‖ ^ 2 + 2 * ⟪β ω, w t ω⟫ + ‖w t ω‖ ^ 2) ∂P :=
        integral_congr_ae (ae_of_all P hexpand)
      _ = ∫ ω, (‖β ω‖ ^ 2 + 2 * ⟪β ω, w t ω⟫) ∂P + ∫ ω, ‖w t ω‖ ^ 2 ∂P :=
        integral_add (hβ_sq_int.add (h_inner_int.const_mul 2)) hw_sq_int
      _ = (∫ ω, ‖β ω‖ ^ 2 ∂P + ∫ ω, 2 * ⟪β ω, w t ω⟫ ∂P) + ∫ ω, ‖w t ω‖ ^ 2 ∂P := by
        rw [integral_add hβ_sq_int (h_inner_int.const_mul 2)]
      _ = ∫ ω, ‖β ω‖ ^ 2 ∂P + ∫ ω, ‖w t ω‖ ^ 2 ∂P := by
        rw [integral_const_mul, h_inner_zero, mul_zero, add_zero]
      _ ≤ L t ^ 2 * ∫ ω, ‖v ω‖ ^ 2 ∂P + n * σ t ^ 2 :=
        add_le_add hβ_int_le (hw_subG t).integral_norm_sq_le
      _ ≤ L t ^ 2 * (n * capPsi L σ t) + n * σ t ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left ih_le (sq_nonneg _)) le_rfl
      _ = n * capPsi L σ (t + 1) := by
        rw [capPsi_succ]
        ring

/-- Square-integrability of the stochastic deviation $\|X_t - x_t\|^2$ under Lipschitz drift and
independent sub-Gaussian disturbances. -/
theorem stochDev_sq_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)}
    {L σ : ℕ → ℝ} (hLip : IsDriftLipschitz f L)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_subG : ∀ k, IsSubGaussianVec (w k) (σ k) P) (hw_indep : iIndepFun w P)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    Integrable (fun ω ↦ ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖ ^ 2) P :=
  (stochDev_sq_integrable_and_integral_le hLip hw_meas hw_subG hw_indep x₀ u t).1

/-- Expectation bound on stochastic deviation: $\mathbb{E}[\|X_t - x_t\|^2] \le n \Psi_t$. -/
theorem stochDev_sq_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)}
    {L σ : ℕ → ℝ} (hLip : IsDriftLipschitz f L)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_subG : ∀ k, IsSubGaussianVec (w k) (σ k) P) (hw_indep : iIndepFun w P)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    ∫ ω, ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖ ^ 2 ∂P ≤
      n * capPsi L σ t :=
  (stochDev_sq_integrable_and_integral_le hLip hw_meas hw_subG hw_indep x₀ u t).2

end SecondMomentAndExpectation

/-! ### 3. Markov Inequality Bounds (`eq: Markov`, `eq: sq-root bound`) -/

section MarkovBounds

/-- Second-moment Markov tail bound: for any square-integrable random vector $g : \Omega \to E$
and any $r > 0$, $\mathbb{P}(\|g\| \le r) \ge 1 - \mathbb{E}[\|g\|^2] / r^2$. -/
theorem probReal_norm_le_of_sq_integral_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] {g : Ω → E}
    (hg : AEStronglyMeasurable g P) (hg_sq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P)
    {r : ℝ} (hr : 0 < r) :
    1 - (∫ ω, ‖g ω‖ ^ 2 ∂P) / r ^ 2 ≤ P.real {ω | ‖g ω‖ ≤ r} := by
  have hnm : NullMeasurableSet {ω | r < ‖g ω‖} P :=
    hg.norm.aemeasurable.nullMeasurable measurableSet_Ioi
  have hsub : {ω | r < ‖g ω‖} ⊆ {ω | r ^ 2 ≤ ‖g ω‖ ^ 2} := fun ω (hω : r < ‖g ω‖) ↦
    pow_le_pow_left₀ hr.le hω.le 2
  have hmarkov :
      r ^ 2 * P.real {ω | r ^ 2 ≤ ‖g ω‖ ^ 2} ≤ ∫ ω, ‖g ω‖ ^ 2 ∂P :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ sq_nonneg ‖g ω‖) hg_sq (r ^ 2)
  have htail : P.real {ω | r < ‖g ω‖} ≤ (∫ ω, ‖g ω‖ ^ 2 ∂P) / r ^ 2 := by
    calc
      P.real {ω | r < ‖g ω‖}
          ≤ P.real {ω | r ^ 2 ≤ ‖g ω‖ ^ 2} := measureReal_mono hsub (measure_ne_top P _)
      _ ≤ (∫ ω, ‖g ω‖ ^ 2 ∂P) / r ^ 2 := (le_div_iff₀' (pow_pos hr 2)).mpr hmarkov
  rw [show {ω | ‖g ω‖ ≤ r} = {ω | r < ‖g ω‖}ᶜ by ext ω; simp [not_lt],
    probReal_compl_eq_one_sub₀ hnm]
  linarith

/-- Markov tail bound applied to the stochastic deviation $X_t - x_t$ for $r > 0$. -/
theorem stochDev_markov_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)}
    {L σ : ℕ → ℝ} (hLip : IsDriftLipschitz f L)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_subG : ∀ k, IsSubGaussianVec (w k) (σ k) P) (hw_indep : iIndepFun w P)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ)
    {r : ℝ} (hr : 0 < r) :
    1 - (∫ ω, ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖ ^ 2 ∂P) / r ^ 2 ≤
      P.real {ω | ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖ ≤ r} := by
  have hmeas : Measurable (fun ω ↦ stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t) :=
    ((measurable_stochTrajectory_noiseFiltration hLip w x₀ u t).mono
      (noiseFiltration_le hw_meas t) le_rfl).sub_const _
  exact probReal_norm_le_of_sq_integral_le hmeas.aestronglyMeasurable
    (stochDev_sq_integrable hLip hw_meas hw_subG hw_indep x₀ u t) hr

/-- Square-root Markov deviation bound: for every $\delta > 0$,
$\mathbb{P}(\|X_t - x_t\| \le \sqrt{n \Psi_t / \delta}) \ge 1 - \delta$. -/
theorem stochDev_markov_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)}
    {L σ : ℕ → ℝ} (hLip : IsDriftLipschitz f L)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_subG : ∀ k, IsSubGaussianVec (w k) (σ k) P) (hw_indep : iIndepFun w P)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤
      P.real {ω | ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖ ≤
        √(n * capPsi L σ t / δ)} := by
  have hint := stochDev_sq_integrable hLip hw_meas hw_subG hw_indep x₀ u t
  have hE := stochDev_sq_integral_le hLip hw_meas hw_subG hw_indep x₀ u t
  rcases eq_or_lt_of_le (mul_nonneg (Nat.cast_nonneg n) (capPsi_nonneg L σ t)) with h0 | hpos
  · have hE0 : ∫ ω, ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖ ^ 2 ∂P = 0 :=
      le_antisymm (hE.trans h0.symm.le) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hae_zero :
        ∀ᵐ ω ∂P, ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖ = 0 := by
      have hae_sq :
          ∀ᵐ ω ∂P, ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖ ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all P fun _ ↦ sq_nonneg _) hint).mp hE0
      filter_upwards [hae_sq] with ω hω
      exact sq_eq_zero_iff.mp hω
    have hnull :
        P {ω | 0 < ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae_zero] with ω hω
      simp [hω]
    have hmeas : Measurable (fun ω ↦ stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t) :=
      ((measurable_stochTrajectory_noiseFiltration hLip w x₀ u t).mono
        (noiseFiltration_le hw_meas t) le_rfl).sub_const _
    have hnm :
        NullMeasurableSet
          {ω | 0 < ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖} P :=
      (hmeas.norm measurableSet_Ioi).nullMeasurableSet
    have hset :
        {ω | ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖ ≤
            √(n * capPsi L σ t / δ)} =
          {ω | 0 < ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖}ᶜ := by
      ext ω
      simp [← h0]
    rw [hset, probReal_compl_eq_one_sub₀ hnm, Measure.real, hnull, ENNReal.toReal_zero, sub_zero]
    linarith
  · let r : ℝ := √(n * capPsi L σ t / δ)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hpos hδ)
    have hr_sq : r ^ 2 = n * capPsi L σ t / δ := Real.sq_sqrt (div_pos hpos hδ).le
    have hmark := stochDev_markov_of_pos hLip hw_meas hw_subG hw_indep x₀ u t hr_pos
    have hdiv :
        (∫ ω, ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖ ^ 2 ∂P) / r ^ 2 ≤ δ := by
      calc
        (∫ ω, ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖ ^ 2 ∂P) / r ^ 2
            ≤ (n * capPsi L σ t) / (n * capPsi L σ t / δ) := by
          rw [hr_sq]
          exact div_le_div_of_nonneg_right hE (div_pos hpos hδ).le
        _ = δ := by rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hpos.ne']
    linarith

end MarkovBounds

/-! ### 4. Linear System Deviation & Sub-Gaussian Recovery (`eq: lin Xt-xt`–`eq: lin sv bound`) -/

section LinearSystem

open scoped Matrix.Norms.L2Operator

private theorem isSubgaussianVec_comp_continuousLinearMap {Ω E F : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {P : Measure Ω} {Z : Ω → E} {c : ℝ≥0} (hZ : ProbabilityTheory.IsSubgaussianVec Z c P)
    (T : E →L[ℝ] F) :
    ProbabilityTheory.IsSubgaussianVec (fun ω ↦ T (Z ω)) (‖T‖₊ ^ 2 * c) P := by
  intro u
  have hadj : ‖T.adjoint u‖₊ ≤ ‖T‖₊ * ‖u‖₊ := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm, coe_nnNorm,
      ← ContinuousLinearMap.adjoint.norm_map T]
    exact (T.adjoint).le_opNorm u
  have hproxy : ‖T.adjoint u‖₊ ^ 2 * c ≤ ‖u‖₊ ^ 2 * (‖T‖₊ ^ 2 * c) := by
    have hsq : ‖T.adjoint u‖₊ ^ 2 ≤ (‖T‖₊ * ‖u‖₊) ^ 2 := pow_le_pow_left' hadj 2
    rw [mul_pow, mul_comm (‖T‖₊ ^ 2)] at hsq
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hsq (zero_le : (0 : ℝ≥0) ≤ c)
  exact ((hZ (T.adjoint u)).mono hproxy).congr
    (ae_of_all P fun ω ↦ ContinuousLinearMap.adjoint_inner_left T (Z ω) u)

private lemma opNorm_toEuclideanCLM_pow_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A ^ m)‖ ≤ ‖A‖ ^ m := by
  rw [map_pow]
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    calc
      ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A) ^ m * Matrix.toEuclideanCLM (𝕜 := ℝ) A‖
          ≤ ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A) ^ m‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖A‖ ^ m * ‖A‖ := by
        rw [Matrix.l2_opNorm_toEuclideanCLM]
        exact mul_le_mul_of_nonneg_right ih (norm_nonneg A)

/-- Lipschitz drift property for linear time-invariant dynamics $f(x, u, t) = A x + B u$ with
constant $L_t \equiv \|A\|$. -/
theorem isDriftLipschitz_linear {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    IsDriftLipschitz (fun x u _ ↦ A.toEuclideanLin x + B.toEuclideanLin u) (fun _ ↦ ‖A‖) := by
  rw [isDriftLipschitz_iff]
  intro _
  refine ⟨norm_nonneg A, fun x y u ↦ ?_⟩
  rw [dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub, dist_eq_norm]
  exact Matrix.l2_opNorm_mulVec A (x - y)

/-- Explicit sum expansion for linear stochastic deviation:
$X_t - x_t = \sum_{k=0}^{t-1} A^{t - 1 - k} w_k$. -/
theorem linear_stochDev_eq_sum {Ω : Type*} {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) (ω : Ω) :
    stochTrajectory (fun x u _ ↦ A.toEuclideanLin x + B.toEuclideanLin u) w x₀ u t ω -
        detTrajectory (fun x u _ ↦ A.toEuclideanLin x + B.toEuclideanLin u) x₀ u t =
      ∑ k ∈ Finset.range t, (A ^ (t - 1 - k)).toEuclideanLin (w k ω) := by
  induction t with
  | zero => simp [stochTrajectory_zero, detTrajectory_zero]
  | succ t ih =>
    rw [stochTrajectory_succ, detTrajectory_succ, Finset.sum_range_succ]
    have hstep :
        (A.toEuclideanLin (stochTrajectory
            (fun x u _ ↦ A.toEuclideanLin x + B.toEuclideanLin u) w x₀ u t ω) +
            B.toEuclideanLin (u t) + w t ω) -
          (A.toEuclideanLin (detTrajectory
            (fun x u _ ↦ A.toEuclideanLin x + B.toEuclideanLin u) x₀ u t) +
            B.toEuclideanLin (u t)) =
          A.toEuclideanLin (stochTrajectory
              (fun x u _ ↦ A.toEuclideanLin x + B.toEuclideanLin u) w x₀ u t ω -
            detTrajectory (fun x u _ ↦ A.toEuclideanLin x + B.toEuclideanLin u) x₀ u t) +
            w t ω := by
      rw [map_sub]
      abel
    rw [hstep, ih, map_sum, show (t + 1 - 1 - t) = 0 by omega, pow_zero,
      show (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (w t ω) = w t ω by
        rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, map_one]; rfl]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkt : k < t := Finset.mem_range.mp hk
    rw [show t + 1 - 1 - k = (t - 1 - k) + 1 by omega, pow_succ',
      ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, map_mul]
    rfl

/-- Reflected sum expansion for linear stochastic deviation:
$X_t - x_t = \sum_{k=0}^{t-1} A^k w_{t - 1 - k}$. -/
theorem linear_stochDev_eq_sum_reflect {Ω : Type*} {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) (ω : Ω) :
    stochTrajectory (fun x u _ ↦ A.toEuclideanLin x + B.toEuclideanLin u) w x₀ u t ω -
        detTrajectory (fun x u _ ↦ A.toEuclideanLin x + B.toEuclideanLin u) x₀ u t =
      ∑ k ∈ Finset.range t, (A ^ k).toEuclideanLin (w (t - 1 - k) ω) := by
  rw [linear_stochDev_eq_sum]
  exact (Finset.sum_range_reflect (fun k ↦ (A ^ (t - 1 - k)).toEuclideanLin (w k ω)) t).symm.trans
    (Finset.sum_congr rfl fun k hk ↦ by
      have hkt : k < t := Finset.mem_range.mp hk
      rw [show t - 1 - (t - 1 - k) = k by omega])

/-- Sub-Gaussianity of the linear stochastic deviation: $X_t - x_t$ is sub-Gaussian with variance
proxy $\Psi_t = \sum_{k=0}^{t-1} \sigma_k^2 \|A\|^{2(t-1-k)}$. -/
theorem linear_stochDev_isSubGaussianVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) {σ : ℕ → ℝ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_subG : ∀ k, IsSubGaussianVec (w k) (σ k) P)
    (hw_indep : iIndepFun w P) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    IsSubGaussianVec
      (fun ω ↦
        stochTrajectory (fun x u _ ↦ A.toEuclideanLin x + B.toEuclideanLin u) w x₀ u t ω -
          detTrajectory (fun x u _ ↦ A.toEuclideanLin x + B.toEuclideanLin u) x₀ u t)
      √(capPsi (fun _ ↦ ‖A‖) σ t) P := by
  let T : ℕ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A ^ (t - 1 - k))
  have heq :
      (fun ω ↦
        stochTrajectory (fun x u _ ↦ A.toEuclideanLin x + B.toEuclideanLin u) w x₀ u t ω -
          detTrajectory (fun x u _ ↦ A.toEuclideanLin x + B.toEuclideanLin u) x₀ u t) =
        fun ω ↦ ∑ k ∈ Finset.range t, T k (w k ω) := by
    funext ω
    rw [linear_stochDev_eq_sum]
    exact Finset.sum_congr rfl fun k _ ↦ rfl
  rw [heq]
  have hindep_T : iIndepFun (fun k ω ↦ T k (w k ω)) P :=
    hw_indep.comp (fun k z ↦ T k z) fun k ↦ (T k).continuous.measurable
  have hterm :
      ∀ k ∈ Finset.range t,
        ProbabilityTheory.IsSubgaussianVec (fun ω ↦ T k (w k ω))
          (‖T k‖₊ ^ 2 * varProxy (σ k)) P := fun k _ ↦
    isSubgaussianVec_comp_continuousLinearMap (hw_subG k).to_isSubgaussianVec (T k)
  have hsum := ProbabilityTheory.IsSubgaussianVec.sum_of_iIndepFun hindep_T hterm
  have hproxy :
      ∑ k ∈ Finset.range t, ‖T k‖₊ ^ 2 * varProxy (σ k) ≤
        varProxy √(capPsi (fun _ ↦ ‖A‖) σ t) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, coe_varProxy,
      Real.sq_sqrt (capPsi_nonneg (fun _ ↦ ‖A‖) σ t), capPsi_def]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkt : k < t := Finset.mem_range.mp hk
    rw [NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm, coe_varProxy, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hnorm : ‖T k‖ ≤ ‖A‖ ^ (t - 1 - k) := opNorm_toEuclideanCLM_pow_le A (t - 1 - k)
    calc
      ‖T k‖ ^ 2 ≤ (‖A‖ ^ (t - 1 - k)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (‖A‖ ^ 2) ^ (t - 1 - k) := by rw [← pow_mul, mul_comm, pow_mul]
      _ = psiFactor (fun _ ↦ ‖A‖) k t := by
        rw [psiFactor_def, Finset.prod_const, Nat.card_Ico,
          show t - (k + 1) = t - 1 - k by omega]
  exact isSubGaussianVec_of_isSubgaussianVec_euclidean (Real.sqrt_nonneg _) (hsum.mono hproxy)

/-- High-probability norm concentration bound for linear stochastic systems:
$\mathbb{P}(\|X_t - x_t\| \le r_{\delta, t}^{(\mathrm{lin})}) \ge 1 - \delta$. -/
theorem linear_stochDev_prob_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) {σ : ℕ → ℝ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_subG : ∀ k, IsSubGaussianVec (w k) (σ k) P)
    (hw_indep : iIndepFun w P) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - δ ≤
      P.real {ω |
        ‖stochTrajectory (fun x u _ ↦ A.toEuclideanLin x + B.toEuclideanLin u) w x₀ u t ω -
          detTrajectory (fun x u _ ↦ A.toEuclideanLin x + B.toEuclideanLin u) x₀ u t‖ ≤
          stochDevRadius n (fun _ ↦ ‖A‖) σ δ ε t} := by
  have hconc := subGaussian_norm_concentration
    (linear_stochDev_isSubGaussianVec A B hw_subG hw_indep x₀ u t) hδ0 hδ1 hε0 hε1
  simpa only [Real.sq_sqrt (capPsi_nonneg (fun _ ↦ ‖A‖) σ t), ← stochDevRadius_def] using hconc

end LinearSystem

end Papers.arxiv_2409_09334
