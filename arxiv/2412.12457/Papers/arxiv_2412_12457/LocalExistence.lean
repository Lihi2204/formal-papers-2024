module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, David M. Ambrose, "Local
   well-posedness of the Benjamin-Ono equation with spatially quasiperiodic data",
   arXiv:2412.12457, https://arxiv.org/abs/2412.12457. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_12457.CauchyLikeBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Local Existence and Section 4 Equation Passage for Quasiperiodic Benjamin-Ono

This module formalizes Section 4 existence (`L1597–1666`, `\eqref{ModelEq}`, `\eqref{LimitEq}`):

1. Canonical regularized solutions `regBOSol`, the Bona–Smith approximating sequence `boApprox`,
   uniform convergence on compact sets of initial data (`boApprox_uniform_cauchy_isCompact`,
   `tendsto_uniform_boApprox_sub_boSol_isCompact`), and the limit solution `boSol`.
2. Continuity of `boSol` in $H^s_{qp}$ (`continuousOn_boSol`), passage from `\eqref{ModelEq}` to
   `\eqref{LimitEq}` in $H^{s - 2}_{qp}$ (`boSol_integral_eq`), and `isBOSolution_boSol`.
3. Lower-regularity Bochner integral representation (`IsBOSolution.integral_eq_lower`), continuous
   evaluation `QPSobolev.evalCLM`, and pointwise PDE / integral equations
   (`isBOSolution_eval_hasDerivWithinAt`, `isBOSolution_eval_integral_eq`) when $s > N / 2 + 2$.

## Source correspondence

Formalizes Section 4 existence (first Proposition, `\eqref{ModelEq}`, `\eqref{LimitEq}`,
`\eqref{IntDifference}`, lines 1597–1666) of Aitzhan–Ambrose, `arXiv:2412.12457v1` (2024-12-16).
Single-axis periodic functions (`\eqref{FourierSeriesExpansion1}`, `L110–129`) are in
`AxisFunctions.lean`; distributional PDE (`L1667`), weak continuity (`L1670–1701`), and uniqueness
(`L1704–1728`) are in `LocalWellPosedness.lean`.

## Formalization Notes

In Section 4 (`L1639`), the printed norm in `\eqref{linearSolBound}` writes $H^{s - 2\gamma}_{qp}$
instead of $H^{s - 2 - \gamma}_{qp}$; the printed statement is refuted in `CauchyLikeBounds.lean`
(`exists_counterexample_linearSolBound`), and this module uses the sharp $H^{s - 2 - \gamma}_{qp}$
estimate `norm_chiHilbertDeriv2Op_sub_boLinear_le` to pass to the limit in `\eqref{LimitEq}`.
-/

public section

open Filter Metric Set MeasureTheory
open scoped InnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2412_12457

/-! ### Section 4: Local Existence and Integral Passage (`L1597–1666`) -/

section RegularizedSolAndExistence

variable {N : ℕ}

lemma uniformExistTime_anti (N : ℕ) (s : ℝ) (α : Fin N → ℝ) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    uniformExistTime N s α R₂ ≤ uniformExistTime N s α R₁ := by
  rw [uniformExistTime_def, uniformExistTime_def]
  have hC : 0 < riccatiConst N s α := riccatiConst_pos N s α
  have hmax : max R₁ 1 ≤ max R₂ 1 := max_le_max_right 1 hR
  have hden : 0 < 8 * riccatiConst N s α * max R₁ 1 := by
    positivity [lt_of_lt_of_le zero_lt_one (le_max_right R₁ 1)]
  exact one_div_le_one_div_of_le hden (mul_le_mul_of_nonneg_left hmax (by positivity))

/-- Canonical regularized solution `u_n` on `[0, uniformExistTime N s α ‖v₀‖]` with initial data
`v₀ : QPSobolev N s` (`s > N / 2 + 1`). -/
def regBOSol {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) (n : ℝ)
    (v₀ : QPSobolev N s) : ℝ → QPSobolev N s :=
  Classical.choose (exists_unique_isRegBOSolution_uniform hs α n (le_refl ‖v₀‖))

theorem isRegBOSolution_regBOSol {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ)
    (n : ℝ) (v₀ : QPSobolev N s) :
    IsRegBOSolution (lt_trans (lt_add_one _) hs) α n v₀
      (uniformExistTime N s α ‖v₀‖) (regBOSol hs α n v₀) :=
  (Classical.choose_spec (exists_unique_isRegBOSolution_uniform hs α n (le_refl ‖v₀‖))).1

theorem norm_regBOSol_le {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) (n : ℝ)
    (v₀ : QPSobolev N s) :
    ∀ t ∈ Icc 0 (uniformExistTime N s α ‖v₀‖),
      ‖regBOSol hs α n v₀ t‖ ≤ uniformHsBound s * ‖v₀‖ :=
  (Classical.choose_spec (exists_unique_isRegBOSolution_uniform hs α n (le_refl ‖v₀‖))).2.1

theorem regBOSol_unique {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) (n : ℝ)
    (v₀ : QPSobolev N s) {T : ℝ} (hT : T ≤ uniformExistTime N s α ‖v₀‖)
    {v : ℝ → QPSobolev N s} (hv : IsRegBOSolution (lt_trans (lt_add_one _) hs) α n v₀ T v) :
    EqOn v (regBOSol hs α n v₀) (Icc 0 T) :=
  isRegBOSolution_unique (lt_trans (lt_add_one _) hs) α n hv
    ((isRegBOSolution_regBOSol hs α n v₀).mono hT)

lemma isRegBOSolution_regBOSol_of_le {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ)
    (n : ℝ) {v₀ : QPSobolev N s} {R : ℝ} (hv₀ : ‖v₀‖ ≤ R) :
    IsRegBOSolution (lt_trans (lt_add_one _) hs) α n v₀
      (uniformExistTime N s α R) (regBOSol hs α n v₀) :=
  (isRegBOSolution_regBOSol hs α n v₀).mono (uniformExistTime_anti N s α hv₀)

/-- Bona–Smith regularized approximating family $u^\delta = u_{n_\delta, \delta}$ with
$n_\delta = n(s, \mathrm{defaultEps}(s), \delta)$ and initial data $(u_0)_\delta$. -/
def boApprox {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ)
    (u₀ : QPSobolev N s) (δ : ℝ) : ℝ → QPSobolev N s :=
  regBOSol hs α (nRegParam s (defaultEps s) δ) (QPSobolev.dataReg δ u₀)

lemma isRegBOSolution_boApprox {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ)
    (u₀ : QPSobolev N s) (δ : ℝ) :
    IsRegBOSolution (lt_trans (lt_add_one _) hs) α (nRegParam s (defaultEps s) δ)
      (QPSobolev.dataReg δ u₀) (uniformExistTime N s α ‖u₀‖) (boApprox hs α u₀ δ) :=
  isRegBOSolution_regBOSol_of_le hs α _ (QPSobolev.norm_dataReg_le δ u₀)

lemma norm_boApprox_le {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ)
    (u₀ : QPSobolev N s) (δ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 (uniformExistTime N s α ‖u₀‖)) :
    ‖boApprox hs α u₀ δ t‖ ≤ uniformHsBound s * ‖u₀‖ := by
  have hbd := norm_regBOSol_le hs α (nRegParam s (defaultEps s) δ) (QPSobolev.dataReg δ u₀) t
    ⟨ht.1, ht.2.trans (uniformExistTime_anti N s α (QPSobolev.norm_dataReg_le δ u₀))⟩
  exact hbd.trans (mul_le_mul_of_nonneg_left (QPSobolev.norm_dataReg_le δ u₀)
    (uniformHsBound_pos s).le)

lemma boApprox_uniform_cauchy_isCompact {s : ℝ} (hN : 2 ≤ N) (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) {K : Set (QPSobolev N s)} (hK : IsCompact K) {T : ℝ} (hT : 0 ≤ T)
    (hT_le : ∀ u₀ ∈ K, T ≤ uniformExistTime N s α ‖u₀‖) :
    ∀ η > 0, ∃ M > (1 : ℝ), ∀ δ₁ ≥ M, ∀ δ₂ ≥ M, ∀ u₀ ∈ K, ∀ t ∈ Icc 0 T,
      ‖boApprox hs α u₀ δ₁ t - boApprox hs α u₀ δ₂ t‖ < η := by
  obtain ⟨R_raw, hR_raw⟩ := hK.isBounded.subset_closedBall 0
  let B : ℝ := uniformHsBound s * max R_raw 0
  have hB : 0 ≤ B := mul_nonneg (uniformHsBound_pos s).le (le_max_right R_raw 0)
  have hs_two : 2 < s := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  obtain ⟨hε_low, hε_high⟩ := defaultEps_mem_Ioo hs_two
  intro η hη
  obtain ⟨M, hM1, hM⟩ := tendsto_uniform_regBOSolution_isCompact hN hs α hK hT hε_low hε_high hη
  refine ⟨M, hM1, fun δ₁ hδ₁ δ₂ hδ₂ u₀ hu₀ t ht ↦ ?_⟩
  have hu₀_le : ‖u₀‖ ≤ max R_raw 0 := by
    have hmem := hR_raw hu₀
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R_raw 0)
  have hT_u₀ : T ≤ uniformExistTime N s α ‖u₀‖ := hT_le u₀ hu₀
  have hbd : ∀ δ : ℝ, ∀ τ ∈ Icc 0 T, ‖boApprox hs α u₀ δ τ‖ ≤ B := fun δ τ hτ ↦
    (norm_boApprox_le hs α u₀ δ ⟨hτ.1, hτ.2.trans hT_u₀⟩).trans
      (mul_le_mul_of_nonneg_left hu₀_le (uniformHsBound_pos s).le)
  rcases le_total δ₁ δ₂ with h12 | h21
  · have h1_ge1 : 1 ≤ δ₁ := hM1.le.trans hδ₁
    have hn1 : 1 ≤ nRegParam s (defaultEps s) δ₁ := one_le_nRegParam hε_high h1_ge1
    have hnm : nRegParam s (defaultEps s) δ₁ ≤ nRegParam s (defaultEps s) δ₂ :=
      nRegParam_mono hε_high (zero_le_one.trans h1_ge1) h12
    have hsc : δ₁ ≤ nRegParam s (defaultEps s) δ₁ ^ ((s - 2) / s - defaultEps s) :=
      (nRegParam_rpow_eq hε_high (zero_le_one.trans h1_ge1)).symm.le
    exact hM δ₁ δ₂ (nRegParam s (defaultEps s) δ₁) (nRegParam s (defaultEps s) δ₂)
      hδ₁ h12 hn1 hnm hsc u₀ hu₀ (boApprox hs α u₀ δ₁) (boApprox hs α u₀ δ₂)
      ((isRegBOSolution_boApprox hs α u₀ δ₁).mono hT_u₀)
      ((isRegBOSolution_boApprox hs α u₀ δ₂).mono hT_u₀)
      (fun τ hτ ↦ ⟨hbd δ₁ τ hτ, hbd δ₂ τ hτ⟩) t ht
  · have h2_ge1 : 1 ≤ δ₂ := hM1.le.trans hδ₂
    have hn2 : 1 ≤ nRegParam s (defaultEps s) δ₂ := one_le_nRegParam hε_high h2_ge1
    have hmn : nRegParam s (defaultEps s) δ₂ ≤ nRegParam s (defaultEps s) δ₁ :=
      nRegParam_mono hε_high (zero_le_one.trans h2_ge1) h21
    have hsc : δ₂ ≤ nRegParam s (defaultEps s) δ₂ ^ ((s - 2) / s - defaultEps s) :=
      (nRegParam_rpow_eq hε_high (zero_le_one.trans h2_ge1)).symm.le
    rw [norm_sub_rev]
    exact hM δ₂ δ₁ (nRegParam s (defaultEps s) δ₂) (nRegParam s (defaultEps s) δ₁)
      hδ₂ h21 hn2 hmn hsc u₀ hu₀ (boApprox hs α u₀ δ₂) (boApprox hs α u₀ δ₁)
      ((isRegBOSolution_boApprox hs α u₀ δ₂).mono hT_u₀)
      ((isRegBOSolution_boApprox hs α u₀ δ₁).mono hT_u₀)
      (fun τ hτ ↦ ⟨hbd δ₂ τ hτ, hbd δ₁ τ hτ⟩) t ht

/-- Bona–Smith limit solution `boSol hs α u₀ : ℝ → QPSobolev N s` of the quasiperiodic
Benjamin–Ono equation on `[0, uniformExistTime N s α ‖u₀‖]`, constructed as
$\lim_{\delta \to \infty} u_{n_\delta, \delta}$. -/
def boSol {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) (u₀ : QPSobolev N s)
    (t : ℝ) : QPSobolev N s :=
  limUnder atTop (fun δ ↦ boApprox hs α u₀ δ t)

theorem tendsto_boSol_atTop (hN : 2 ≤ N) {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (u₀ : QPSobolev N s) {t : ℝ}
    (ht : t ∈ Icc 0 (uniformExistTime N s α ‖u₀‖)) :
    Tendsto (fun δ ↦ boApprox hs α u₀ δ t) atTop (𝓝 (boSol hs α u₀ t)) := by
  have hcauchy : CauchySeq (fun δ ↦ boApprox hs α u₀ δ t) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M, _, hM⟩ := boApprox_uniform_cauchy_isCompact hN hs α isCompact_singleton
      (uniformExistTime_pos N s α ‖u₀‖).le (fun _ hx ↦ by rw [mem_singleton_iff.mp hx]) ε hε
    refine ⟨M, fun δ₁ hδ₁ δ₂ hδ₂ ↦ ?_⟩
    rw [dist_eq_norm]
    exact hM δ₁ hδ₁ δ₂ hδ₂ u₀ (mem_singleton u₀) t ht
  exact hcauchy.tendsto_limUnder

/-- Compact-uniform convergence of `boApprox hs α u₀ δ` to `boSol hs α u₀` on `[0, T]`
(Remark `\ref{ContinuityInInitialDataForRegEquation}`, `L1773–1779`). -/
theorem tendsto_uniform_boApprox_sub_boSol_isCompact (hN : 2 ≤ N) {s : ℝ}
    (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) {K : Set (QPSobolev N s)} (hK : IsCompact K)
    {T : ℝ} (hT : 0 ≤ T) (hT_le : ∀ u₀ ∈ K, T ≤ uniformExistTime N s α ‖u₀‖) :
    ∀ η > 0, ∃ M > (1 : ℝ), ∀ δ ≥ M, ∀ u₀ ∈ K, ∀ t ∈ Icc 0 T,
      ‖boApprox hs α u₀ δ t - boSol hs α u₀ t‖ < η := by
  intro η hη
  obtain ⟨M, hM1, hM⟩ :=
    boApprox_uniform_cauchy_isCompact hN hs α hK hT hT_le (η / 2) (half_pos hη)
  refine ⟨M, hM1, fun δ hδ u₀ hu₀ t ht ↦ ?_⟩
  have ht_u₀ : t ∈ Icc 0 (uniformExistTime N s α ‖u₀‖) := ⟨ht.1, ht.2.trans (hT_le u₀ hu₀)⟩
  have hlim : Tendsto (fun δ₂ ↦ ‖boApprox hs α u₀ δ t - boApprox hs α u₀ δ₂ t‖)
      atTop (𝓝 ‖boApprox hs α u₀ δ t - boSol hs α u₀ t‖) :=
    (tendsto_const_nhds.sub (tendsto_boSol_atTop hN hs α u₀ ht_u₀)).norm
  have hle : ‖boApprox hs α u₀ δ t - boSol hs α u₀ t‖ ≤ η / 2 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop M] with δ₂ hδ₂
    exact (hM δ hδ δ₂ hδ₂ u₀ hu₀ t ht).le
  exact hle.trans_lt (half_lt_self hη)

theorem tendstoUniformlyOn_boApprox (hN : 2 ≤ N) {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (u₀ : QPSobolev N s) :
    TendstoUniformlyOn (boApprox hs α u₀) (boSol hs α u₀) atTop
      (Icc 0 (uniformExistTime N s α ‖u₀‖)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨M, _, hM⟩ := tendsto_uniform_boApprox_sub_boSol_isCompact hN hs α isCompact_singleton
    (uniformExistTime_pos N s α ‖u₀‖).le (fun _ hx ↦ by rw [mem_singleton_iff.mp hx]) ε hε
  filter_upwards [eventually_ge_atTop M] with δ hδ t ht
  rw [dist_eq_norm, norm_sub_rev]
  exact hM δ hδ u₀ (mem_singleton u₀) t ht

theorem norm_boSol_le (hN : 2 ≤ N) {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (u₀ : QPSobolev N s) :
    ∀ t ∈ Icc 0 (uniformExistTime N s α ‖u₀‖), ‖boSol hs α u₀ t‖ ≤ uniformHsBound s * ‖u₀‖ := by
  intro t ht
  refine le_of_tendsto (tendsto_boSol_atTop hN hs α u₀ ht).norm ?_
  filter_upwards with δ
  exact norm_boApprox_le hs α u₀ δ ht

theorem boSol_init (hN : 2 ≤ N) {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (u₀ : QPSobolev N s) : boSol hs α u₀ 0 = u₀ := by
  have h0 : (0 : ℝ) ∈ Icc 0 (uniformExistTime N s α ‖u₀‖) :=
    ⟨le_rfl, (uniformExistTime_pos N s α ‖u₀‖).le⟩
  have h1 := tendsto_boSol_atTop hN hs α u₀ h0
  have h2 : Tendsto (fun δ ↦ QPSobolev.dataReg δ u₀) atTop (𝓝 u₀) :=
    QPSobolev.tendsto_dataReg_self u₀
  have h1' : Tendsto (fun δ ↦ QPSobolev.dataReg δ u₀) atTop (𝓝 (boSol hs α u₀ 0)) := by
    refine h1.congr fun δ ↦ ?_
    exact (isRegBOSolution_boApprox hs α u₀ δ).init
  exact tendsto_nhds_unique h1' h2

/-- Strong continuity of the Bona–Smith limit `boSol hs α u₀` in $H^s_{qp}$ on
$[0, \mathrm{uniformExistTime}(N, s, \alpha, \|u_0\|)]$. -/
theorem continuousOn_boSol (hN : 2 ≤ N) {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (u₀ : QPSobolev N s) :
    ContinuousOn (boSol hs α u₀) (Icc 0 (uniformExistTime N s α ‖u₀‖)) :=
  (tendstoUniformlyOn_boApprox hN hs α u₀).continuousOn
    (Filter.Eventually.frequently (Filter.Eventually.of_forall fun δ ↦
      (isRegBOSolution_boApprox hs α u₀ δ).continuousOn))

/-- Passing `\eqref{ModelEq}` to `\eqref{LimitEq}` (`L1623–1664`) in $H^{s - 2}_{qp}$ for
`boSol hs α u₀` via `norm_regBONonlinear_sub_boNonlinear_le` and
`norm_chiHilbertDeriv2Op_sub_boLinear_le`. -/
theorem boSol_integral_eq (hN : 2 ≤ N) {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (u₀ : QPSobolev N s) {t : ℝ}
    (ht : t ∈ Icc 0 (uniformExistTime N s α ‖u₀‖)) :
    QPSobolev.castLE (by linarith : s - 2 ≤ s) (boSol hs α u₀ t) =
      QPSobolev.castLE (by linarith : s - 2 ≤ s) u₀ +
        ∫ τ in (0 : ℝ)..t, boVectorField hs α (boSol hs α u₀ τ) := by
  let T : ℝ := uniformExistTime N s α ‖u₀‖
  have hT_pos : 0 < T := uniformExistTime_pos N s α ‖u₀‖
  let hs_alg : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let γ : ℝ := min (s - 2) (s - 1 - (N : ℝ) / 2) / 2
  have hs2_pos : 0 < s - 2 := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hs1N_pos : 0 < s - 1 - (N : ℝ) / 2 := by linarith
  have hγ_pos : 0 < γ := half_pos (lt_min hs2_pos hs1N_pos)
  have hγ_s2 : γ < s - 2 :=
    (half_lt_self (lt_min hs2_pos hs1N_pos)).trans_le (min_le_left _ _)
  have hγ_alg : (N : ℝ) / 2 < s - 1 - γ := by
    have hlt : γ < s - 1 - (N : ℝ) / 2 :=
      (half_lt_self (lt_min hs2_pos hs1N_pos)).trans_le (min_le_right _ _)
    linarith
  have hle_s_sg : s - 2 - γ ≤ s := by linarith
  have hle_s2_sg : s - 2 - γ ≤ s - 2 := by linarith
  have hle_s1g_s : s - 1 - γ ≤ s := by linarith
  have hle_s1g_s1 : s - 1 - γ ≤ s - 1 := by linarith
  have hle_s2g_s1g : s - 2 - γ ≤ s - 1 - γ := by linarith
  have hcont_u : ContinuousOn (boSol hs α u₀) (Icc 0 T) := continuousOn_boSol hN hs α u₀
  have hcont_F : ContinuousOn (fun τ ↦ boVectorField hs α (boSol hs α u₀ τ)) (Icc 0 T) :=
    (continuous_boVectorField hs α).comp_continuousOn hcont_u
  have hsub : Icc 0 t ⊆ Icc 0 T := fun _ hτ ↦ ⟨hτ.1, hτ.2.trans ht.2⟩
  have hint_F : IntervalIntegrable (fun τ ↦ boVectorField hs α (boSol hs α u₀ τ)) volume 0 t :=
    (hcont_F.mono hsub).intervalIntegrable_of_Icc ht.1
  let B : ℝ := uniformHsBound s * ‖u₀‖
  have hB : 0 ≤ B := mul_nonneg (uniformHsBound_pos s).le (norm_nonneg _)
  let C : ℝ := nonlinApproxConst N s γ α B + linCauchyLikeConst N γ α B
  have hC : 0 ≤ C := add_nonneg (nonlinApproxConst_nonneg hB) linCauchyLikeConst_nonneg
  have hLHS : Tendsto (fun δ ↦ QPSobolev.castLE hle_s_sg (boApprox hs α u₀ δ t))
      atTop (𝓝 (QPSobolev.castLE hle_s_sg (boSol hs α u₀ t))) :=
    (QPSobolev.castLE (N := N) hle_s_sg).continuous.continuousAt.tendsto.comp
      (tendsto_boSol_atTop hN hs α u₀ ht)
  have hRHS_init : Tendsto (fun δ ↦ QPSobolev.castLE hle_s_sg (QPSobolev.dataReg δ u₀))
      atTop (𝓝 (QPSobolev.castLE hle_s_sg u₀)) :=
    (QPSobolev.castLE (N := N) hle_s_sg).continuous.continuousAt.tendsto.comp
      (QPSobolev.tendsto_dataReg_self u₀)
  have hs_two : 2 < s := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hε_lt : defaultEps s < (s - 2) / s := (defaultEps_mem_Ioo hs_two).2
  have hRHS_int : Tendsto (fun δ ↦
        QPSobolev.castLE hle_s_sg (∫ τ in (0 : ℝ)..t,
          regBOVectorField hs_alg α (nRegParam s (defaultEps s) δ) (boApprox hs α u₀ δ τ)))
      atTop (𝓝 (QPSobolev.castLE hle_s2_sg
        (∫ τ in (0 : ℝ)..t, boVectorField hs α (boSol hs α u₀ τ)))) := by
    rw [← (QPSobolev.castLE (N := N) hle_s2_sg).intervalIntegral_comp_comm hint_F]
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    let ε₁ : ℝ := ε / (2 * (T + 1) * (C + 1))
    have hε₁_pos : 0 < ε₁ := by positivity
    have hunif := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_boApprox hN hs α u₀)
      ε₁ hε₁_pos
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hunif
    let r_exp : ℝ := ((s - 2) / s - defaultEps s)⁻¹
    have hr_exp_pos : 0 < r_exp := inv_pos.mpr (sub_pos.mpr hε_lt)
    have htend_n : Tendsto (fun δ : ℝ ↦ (nRegParam s (defaultEps s) δ) ^ (-γ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun δ : ℝ ↦ δ ^ r_exp) atTop atTop := tendsto_rpow_atTop hr_exp_pos
      have h2 : Tendsto (fun δ : ℝ ↦ (δ ^ r_exp) ^ (-γ)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hγ_pos).comp h1
      refine h2.congr fun δ ↦ ?_
      simp only [nRegParam_def, r_exp]
    obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp htend_n ε₁ hε₁_pos
    refine ⟨max (max M₁ M₂) 1, fun δ hδ ↦ ?_⟩
    have hδ1 : 1 ≤ δ := (le_max_right _ _).trans hδ
    have hδM1 : M₁ ≤ δ := ((le_max_left _ _).trans (le_max_left _ _)).trans hδ
    have hδM2 : M₂ ≤ δ := ((le_max_right _ _).trans (le_max_left _ _)).trans hδ
    have hn1 : 1 ≤ nRegParam s (defaultEps s) δ := one_le_nRegParam hε_lt hδ1
    have hn_pos : 0 < nRegParam s (defaultEps s) δ := lt_of_lt_of_le zero_lt_one hn1
    have hn_pow : (nRegParam s (defaultEps s) δ) ^ (-γ) < ε₁ := by
      have hd := hM₂ δ hδM2
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hn_pos.le (-γ))] at hd
    have hreg_sol := isRegBOSolution_boApprox hs α u₀ δ
    have hcont_reg : ContinuousOn (fun τ ↦
        regBOVectorField hs_alg α (nRegParam s (defaultEps s) δ) (boApprox hs α u₀ δ τ))
        (Icc 0 T) :=
      (continuous_regBOVectorField hs_alg α _).comp_continuousOn hreg_sol.continuousOn
    have hint_reg : IntervalIntegrable (fun τ ↦
        regBOVectorField hs_alg α (nRegParam s (defaultEps s) δ) (boApprox hs α u₀ δ τ))
        volume 0 t :=
      (hcont_reg.mono hsub).intervalIntegrable_of_Icc ht.1
    have hcast_reg := (QPSobolev.castLE (N := N) hle_s_sg).intervalIntegral_comp_comm hint_reg
    have hint_reg_cast : IntervalIntegrable (fun τ ↦
        QPSobolev.castLE hle_s_sg
          (regBOVectorField hs_alg α (nRegParam s (defaultEps s) δ) (boApprox hs α u₀ δ τ)))
        volume 0 t :=
      ((QPSobolev.castLE (N := N) hle_s_sg).continuous.comp_continuousOn
        (hcont_reg.mono hsub)).intervalIntegrable_of_Icc ht.1
    have hint_F_cast : IntervalIntegrable (fun τ ↦
        QPSobolev.castLE hle_s2_sg (boVectorField hs α (boSol hs α u₀ τ))) volume 0 t :=
      ((QPSobolev.castLE (N := N) hle_s2_sg).continuous.comp_continuousOn
        (hcont_F.mono hsub)).intervalIntegrable_of_Icc ht.1
    have hint_diff :
        QPSobolev.castLE hle_s_sg (∫ τ in (0 : ℝ)..t,
          regBOVectorField hs_alg α (nRegParam s (defaultEps s) δ) (boApprox hs α u₀ δ τ)) -
          ∫ τ in (0 : ℝ)..t, QPSobolev.castLE hle_s2_sg (boVectorField hs α (boSol hs α u₀ τ)) =
        ∫ τ in (0 : ℝ)..t,
          (QPSobolev.castLE hle_s_sg
            (regBOVectorField hs_alg α (nRegParam s (defaultEps s) δ) (boApprox hs α u₀ δ τ)) -
           QPSobolev.castLE hle_s2_sg (boVectorField hs α (boSol hs α u₀ τ))) := by
      rw [← hcast_reg, ← intervalIntegral.integral_sub hint_reg_cast hint_F_cast]
    have hpt_bd : ∀ τ ∈ Icc (0 : ℝ) t,
        ‖QPSobolev.castLE hle_s_sg
            (regBOVectorField hs_alg α (nRegParam s (defaultEps s) δ) (boApprox hs α u₀ δ τ)) -
          QPSobolev.castLE hle_s2_sg (boVectorField hs α (boSol hs α u₀ τ))‖ ≤
          2 * C * ε₁ := by
      intro τ hτ
      have hτT : τ ∈ Icc 0 T := hsub hτ
      have happrox_bd : ‖boApprox hs α u₀ δ τ‖ ≤ B := norm_boApprox_le hs α u₀ δ hτT
      have hsol_bd : ‖boSol hs α u₀ τ‖ ≤ B := norm_boSol_le hN hs α u₀ τ hτT
      have hdiff_u : ‖boApprox hs α u₀ δ τ - boSol hs α u₀ τ‖ < ε₁ := by
        rw [norm_sub_rev, ← dist_eq_norm]
        exact hM₁ δ hδM1 τ hτT
      have hnl := norm_regBONonlinear_sub_boNonlinear_le hs hγ_pos hγ_alg α hn1 happrox_bd hsol_bd
      have hlin := norm_chiHilbertDeriv2Op_sub_boLinear_le hγ_pos.le α hn_pos
        (v := boApprox hs α u₀ δ τ) hsol_bd
      have hnl_cast :
          ‖QPSobolev.castLE hle_s_sg
              (regBONonlinear hs_alg α (nRegParam s (defaultEps s) δ) (boApprox hs α u₀ δ τ)) -
            QPSobolev.castLE hle_s2_sg (QPSobolev.castLE (by linarith : s - 2 ≤ s - 1)
              (boNonlinear hs α (boSol hs α u₀ τ)))‖ ≤
            nonlinApproxConst N s γ α B * (‖boApprox hs α u₀ δ τ - boSol hs α u₀ τ‖ +
              (nRegParam s (defaultEps s) δ) ^ (-γ)) := by
        have heq :
            QPSobolev.castLE hle_s_sg
                (regBONonlinear hs_alg α (nRegParam s (defaultEps s) δ) (boApprox hs α u₀ δ τ)) -
              QPSobolev.castLE hle_s2_sg (QPSobolev.castLE (by linarith : s - 2 ≤ s - 1)
                (boNonlinear hs α (boSol hs α u₀ τ))) =
            QPSobolev.castLE hle_s2g_s1g
              (QPSobolev.castLE hle_s1g_s
                (regBONonlinear hs_alg α (nRegParam s (defaultEps s) δ) (boApprox hs α u₀ δ τ)) -
              QPSobolev.castLE hle_s1g_s1 (boNonlinear hs α (boSol hs α u₀ τ))) := by
          ext k; simp
        rw [heq]
        exact (QPSobolev.norm_castLE_le hle_s2g_s1g _).trans hnl
      have hsplit :
          QPSobolev.castLE hle_s_sg
              (regBOVectorField hs_alg α (nRegParam s (defaultEps s) δ) (boApprox hs α u₀ δ τ)) -
            QPSobolev.castLE hle_s2_sg (boVectorField hs α (boSol hs α u₀ τ)) =
          (QPSobolev.castLE hle_s_sg
              (regBONonlinear hs_alg α (nRegParam s (defaultEps s) δ) (boApprox hs α u₀ δ τ)) -
            QPSobolev.castLE hle_s2_sg (QPSobolev.castLE (by linarith : s - 2 ≤ s - 1)
              (boNonlinear hs α (boSol hs α u₀ τ)))) +
          (QPSobolev.castLE hle_s_sg
              (QPSobolev.chiHilbertDeriv2Op α (nRegParam s (defaultEps s) δ)
                (boApprox hs α u₀ δ τ)) -
            QPSobolev.castLE hle_s2_sg (boLinear α (boSol hs α u₀ τ))) := by
        rw [regBOVectorField_def, boVectorField_def, map_add, map_add]
        abel
      rw [hsplit]
      have hsum_le : ‖boApprox hs α u₀ δ τ - boSol hs α u₀ τ‖ +
          (nRegParam s (defaultEps s) δ) ^ (-γ) ≤ 2 * ε₁ := by linarith
      calc ‖(QPSobolev.castLE hle_s_sg
              (regBONonlinear hs_alg α (nRegParam s (defaultEps s) δ) (boApprox hs α u₀ δ τ)) -
            QPSobolev.castLE hle_s2_sg (QPSobolev.castLE (by linarith : s - 2 ≤ s - 1)
              (boNonlinear hs α (boSol hs α u₀ τ)))) +
          (QPSobolev.castLE hle_s_sg
              (QPSobolev.chiHilbertDeriv2Op α (nRegParam s (defaultEps s) δ)
                (boApprox hs α u₀ δ τ)) -
            QPSobolev.castLE hle_s2_sg (boLinear α (boSol hs α u₀ τ)))‖
          ≤ ‖QPSobolev.castLE hle_s_sg
                (regBONonlinear hs_alg α (nRegParam s (defaultEps s) δ) (boApprox hs α u₀ δ τ)) -
              QPSobolev.castLE hle_s2_sg (QPSobolev.castLE (by linarith : s - 2 ≤ s - 1)
                (boNonlinear hs α (boSol hs α u₀ τ)))‖ +
            ‖QPSobolev.castLE hle_s_sg
                (QPSobolev.chiHilbertDeriv2Op α (nRegParam s (defaultEps s) δ)
                  (boApprox hs α u₀ δ τ)) -
              QPSobolev.castLE hle_s2_sg (boLinear α (boSol hs α u₀ τ))‖ := norm_add_le _ _
        _ ≤ nonlinApproxConst N s γ α B * (‖boApprox hs α u₀ δ τ - boSol hs α u₀ τ‖ +
              (nRegParam s (defaultEps s) δ) ^ (-γ)) +
            linCauchyLikeConst N γ α B * (‖boApprox hs α u₀ δ τ - boSol hs α u₀ τ‖ +
              (nRegParam s (defaultEps s) δ) ^ (-γ)) := add_le_add hnl_cast hlin
        _ = C * (‖boApprox hs α u₀ δ τ - boSol hs α u₀ τ‖ +
              (nRegParam s (defaultEps s) δ) ^ (-γ)) := by dsimp [C]; ring
        _ ≤ C * (2 * ε₁) := mul_le_mul_of_nonneg_left hsum_le hC
        _ = 2 * C * ε₁ := by ring
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := 2 * C * ε₁) (fun τ hτ ↦ by
        rw [Set.uIoc_of_le ht.1] at hτ
        exact hpt_bd τ ⟨hτ.1.le, hτ.2⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hint_diff]
    have hlen : |t - 0| ≤ T := by
      rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
    have hlt_eps : 2 * C * ε₁ * T < ε := by
      have hT_lt : T / (T + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have hC_le : C / (C + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have heq : 2 * C * ε₁ * T = ε * ((C / (C + 1)) * (T / (T + 1))) := by
        dsimp [ε₁]
        have hTne : T + 1 ≠ 0 := by linarith
        have hCne : C + 1 ≠ 0 := by linarith
        field_simp [hTne, hCne]
      rw [heq]
      have hprod_lt : C / (C + 1) * (T / (T + 1)) < 1 := by
        rcases eq_or_lt_of_le (div_nonneg hC (by positivity : 0 ≤ C + 1)) with h0 | hpos
        · rw [← h0, zero_mul]; exact zero_lt_one
        · exact (mul_lt_of_lt_one_right hpos hT_lt).trans_le hC_le
      exact mul_lt_of_lt_one_right hε hprod_lt
    exact hint_bd.trans_lt
      ((mul_le_mul_of_nonneg_left hlen (mul_nonneg (mul_nonneg zero_le_two hC) hε₁_pos.le)).trans_lt
        hlt_eps)
  have hmod : ∀ δ : ℝ,
      QPSobolev.castLE hle_s_sg (boApprox hs α u₀ δ t) =
        QPSobolev.castLE hle_s_sg (QPSobolev.dataReg δ u₀) +
        QPSobolev.castLE hle_s_sg (∫ τ in (0 : ℝ)..t,
          regBOVectorField hs_alg α (nRegParam s (defaultEps s) δ) (boApprox hs α u₀ δ τ)) := by
    intro δ
    have heq := (isRegBOSolution_boApprox hs α u₀ δ).integral_eq ht
    rw [heq, map_add]
  have hlim_eq : QPSobolev.castLE hle_s_sg (boSol hs α u₀ t) =
      QPSobolev.castLE hle_s_sg u₀ +
        QPSobolev.castLE hle_s2_sg
          (∫ τ in (0 : ℝ)..t, boVectorField hs α (boSol hs α u₀ τ)) := by
    have h1 := hLHS.congr fun δ ↦ hmod δ
    exact tendsto_nhds_unique h1 (hRHS_init.add hRHS_int)
  have hlim_eq' :
      QPSobolev.castLE hle_s2_sg (QPSobolev.castLE (by linarith : s - 2 ≤ s) (boSol hs α u₀ t)) =
      QPSobolev.castLE hle_s2_sg
        (QPSobolev.castLE (by linarith : s - 2 ≤ s) u₀ +
          ∫ τ in (0 : ℝ)..t, boVectorField hs α (boSol hs α u₀ τ)) := by
    rw [map_add, QPSobolev.castLE_castLE, QPSobolev.castLE_castLE]
    exact hlim_eq
  exact QPSobolev.castLE_injective hle_s2_sg hlim_eq'

/-- Section 4 Existence Proposition (`L1597–1606`): for $N \ge 2$, $s > N / 2 + 1$, and
$u_0 \in H^s_{qp}$, the Bona–Smith limit `boSol hs α u₀` is an `IsBOSolution` on
$[0, \mathrm{uniformExistTime}(N, s, \alpha, \|u_0\|)]$. -/
theorem isBOSolution_boSol (hN : 2 ≤ N) {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (u₀ : QPSobolev N s) :
    IsBOSolution hs α u₀ (uniformExistTime N s α ‖u₀‖) (boSol hs α u₀) := by
  let T : ℝ := uniformExistTime N s α ‖u₀‖
  have hcont_u : ContinuousOn (boSol hs α u₀) (Icc 0 T) := continuousOn_boSol hN hs α u₀
  have hcont_F : ContinuousOn (fun τ ↦ boVectorField hs α (boSol hs α u₀ τ)) (Icc 0 T) :=
    (continuous_boVectorField hs α).comp_continuousOn hcont_u
  refine IsBOSolution.mk (boSol_init hN hs α u₀)
    ⟨uniformHsBound s * ‖u₀‖, ?_⟩ (fun t ht ↦ ?_)
  · rintro _ ⟨τ, hτ, rfl⟩
    exact norm_boSol_le hN hs α u₀ τ hτ
  · have hsub : Icc 0 t ⊆ Icc 0 T := fun _ hτ ↦ ⟨hτ.1, hτ.2.trans ht.2⟩
    have hint : IntervalIntegrable (fun τ ↦ boVectorField hs α (boSol hs α u₀ τ)) volume 0 t :=
      (hcont_F.mono hsub).intervalIntegrable_of_Icc ht.1
    have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
    have hmeas : StronglyMeasurableAtFilter
        (fun τ ↦ boVectorField hs α (boSol hs α u₀ τ)) (𝓝[Icc 0 T] t) :=
      hcont_F.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    have hderiv : HasDerivWithinAt
        (fun r ↦ ∫ τ in (0 : ℝ)..r, boVectorField hs α (boSol hs α u₀ τ))
        (boVectorField hs α (boSol hs α u₀ t)) (Icc 0 T) t :=
      intervalIntegral.integral_hasDerivWithinAt_right hint hmeas
        (hcont_F.continuousWithinAt ht)
    have hderiv_add := hderiv.const_add (QPSobolev.castLE (by linarith : s - 2 ≤ s) u₀)
    refine hderiv_add.congr (fun τ hτ ↦ boSol_integral_eq hN hs α u₀ hτ) ?_
    exact boSol_integral_eq hN hs α u₀ ht

end RegularizedSolAndExistence

/-! ### Integral, Lower-Regularity, and Pointwise PDE Representations (`L1650–1666`) -/

section IntegralAndPointwisePDE

variable {N : ℕ}

lemma IsBOSolution.castLE {s₁ s₂ : ℝ} (hs₁ : (N : ℝ) / 2 + 1 < s₁)
    {hs₂ : (N : ℝ) / 2 + 1 < s₂} (h : s₁ ≤ s₂) {α : Fin N → ℝ} {u₀ : QPSobolev N s₂}
    {T : ℝ} {u : ℝ → QPSobolev N s₂} (hu : IsBOSolution hs₂ α u₀ T u) :
    IsBOSolution hs₁ α (QPSobolev.castLE h u₀) T (fun t ↦ QPSobolev.castLE h (u t)) := by
  obtain ⟨M, hM⟩ := hu.bddAbove
  refine IsBOSolution.mk (congrArg (QPSobolev.castLE h) hu.init) ⟨M, ?_⟩ (fun t ht ↦ ?_)
  · rintro _ ⟨τ, hτ, rfl⟩
    exact (QPSobolev.norm_castLE_le h (u τ)).trans (hM ⟨τ, hτ, rfl⟩)
  · have hclm := (QPSobolev.castLE (N := N) (by linarith : s₁ - 2 ≤ s₂ - 2)).hasFDerivAt
      (x := QPSobolev.castLE (by linarith : s₂ - 2 ≤ s₂) (u t))
    have hcomp := hclm.comp_hasDerivWithinAt t (hu.hasDerivWithinAt ht)
    have hfun : (QPSobolev.castLE (N := N) (by linarith : s₁ - 2 ≤ s₂ - 2) ∘
        fun τ ↦ QPSobolev.castLE (by linarith : s₂ - 2 ≤ s₂) (u τ)) =
        fun τ ↦ QPSobolev.castLE (by linarith : s₁ - 2 ≤ s₁) (QPSobolev.castLE h (u τ)) := by
      ext τ k; simp
    rw [hfun, castLE_boVectorField hs₁ hs₂ h α (u t)] at hcomp
    exact hcomp

/-- Bochner integral equation `\eqref{LimitEq}` in $H^{s - 2}_{qp}$ for any `IsBOSolution`
that is strongly continuous on `[0, T]`. -/
theorem IsBOSolution.integral_eq_of_continuousOn {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s}
    {α : Fin N → ℝ} {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) (hcont : ContinuousOn u (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    QPSobolev.castLE (by linarith : s - 2 ≤ s) (u t) =
      QPSobolev.castLE (by linarith : s - 2 ≤ s) u₀ +
        ∫ τ in (0 : ℝ)..t, boVectorField hs α (u τ) := by
  have hsub : Icc 0 t ⊆ Icc 0 T := fun _ hτ ↦ ⟨hτ.1, hτ.2.trans ht.2⟩
  have hcont_F : ContinuousOn (fun τ ↦ boVectorField hs α (u τ)) (Icc 0 T) :=
    (continuous_boVectorField hs α).comp_continuousOn hcont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hu.continuousOn_sub_two.mono hsub)
    (fun τ hτ ↦ (hu.hasDerivWithinAt (hsub ⟨hτ.1.le, hτ.2.le⟩)).hasDerivAt
      (Icc_mem_nhds hτ.1 (lt_of_lt_of_le hτ.2 ht.2)))
    ((hcont_F.mono hsub).intervalIntegrable_of_Icc ht.1)
  rw [hu.init] at hftc
  exact eq_add_of_sub_eq' hftc.symm

/-- Unconditional lower-regularity Bochner integral equation in $H^{p - 2}_{qp}$
($N / 2 + 1 < p < s$) for every `IsBOSolution`, obtained via Sobolev interpolation without
requiring strong continuity in $H^s_{qp}$. -/
theorem IsBOSolution.integral_eq_lower (hN : 2 ≤ N) {s p : ℝ} {hs : (N : ℝ) / 2 + 1 < s}
    (hp : (N : ℝ) / 2 + 1 < p) (hps : p < s) {α : Fin N → ℝ} {u₀ : QPSobolev N s} {T : ℝ}
    {u : ℝ → QPSobolev N s} (hu : IsBOSolution hs α u₀ T u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    QPSobolev.castLE (by linarith : p - 2 ≤ s) (u t) =
      QPSobolev.castLE (by linarith : p - 2 ≤ s) u₀ +
        ∫ τ in (0 : ℝ)..t, boVectorField hp α (QPSobolev.castLE hps.le (u τ)) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hs2 : 0 ≤ s - 2 := by linarith
  have hp_nn : 0 ≤ p := by linarith
  have hL2 : ContinuousOn (fun τ ↦ QPSobolev.toL2 (hp_nn.trans hps.le) (u τ)) (Icc 0 T) := by
    have hcomp := (QPSobolev.toL2 (N := N) hs2).continuous.comp_continuousOn hu.continuousOn_sub_two
    refine hcomp.congr fun τ _ ↦ ?_
    ext k; simp
  have hcont_p := continuousOn_castLE_of_bddAbove_of_continuousOn_toL2 hp_nn hps hu.bddAbove hL2
  have hint := (hu.castLE hp hps.le).integral_eq_of_continuousOn hcont_p ht
  rw [QPSobolev.castLE_castLE, QPSobolev.castLE_castLE] at hint
  exact hint

namespace QPSobolev

private lemma eval_add_aux {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ)
    (u v : QPSobolev N s) (x : ℝ) : (u + v).eval α x = u.eval α x + v.eval α x := by
  have hterm (w : QPSobolev N s) : Summable (fun k : Fin N → ℤ ↦
      w.coeff k * Complex.exp (Complex.I * (freqDot α k : ℂ) * (x : ℂ))) :=
    Summable.of_norm_bounded (summable_norm_coeff hs w) fun k ↦ by
      have hexp : Complex.I * (freqDot α k : ℂ) * (x : ℂ) =
          ((freqDot α k * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [eval_def, evalComplex_def, eval_def, evalComplex_def, eval_def, evalComplex_def,
    ← Complex.add_re, ← (hterm u).tsum_add (hterm v)]
  congr 1; exact tsum_congr fun k ↦ by rw [add_coeff, add_mul]

private lemma eval_smul_aux {s : ℝ} (α : Fin N → ℝ) (c : ℝ) (u : QPSobolev N s) (x : ℝ) :
    (c • u).eval α x = c * u.eval α x := by
  rw [eval_def, evalComplex_def, eval_def, evalComplex_def]
  simp_rw [smul_coeff, mul_assoc]
  rw [tsum_mul_left, Complex.re_ofReal_mul]

/-- Continuous real-linear evaluation functional `u ↦ u.eval α x` on `QPSobolev N s` for
`s > N / 2`. -/
def evalCLM {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (x : ℝ) :
    QPSobolev N s →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.eval α x
      map_add' := fun u v ↦ eval_add_aux hs α u v x
      map_smul' := fun c u ↦ by simpa using eval_smul_aux α c u x }
    (sobolevConst N s)
    (fun u ↦ by
      change |u.eval α x| ≤ sobolevConst N s * ‖u‖
      exact abs_eval_le hs α u x)

@[simp] lemma evalCLM_apply {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (x : ℝ)
    (u : QPSobolev N s) : evalCLM hs α x u = u.eval α x := by rfl

lemma norm_evalCLM_le {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (x : ℝ) :
    ‖evalCLM hs α x‖ ≤ sobolevConst N s :=
  LinearMap.mkContinuous_norm_le _ (sobolevConst_nonneg N s) _

end QPSobolev

private lemma eval_boVectorField {s : ℝ} (hs : (N : ℝ) / 2 + 2 < s) (α : Fin N → ℝ)
    (u : QPSobolev N s) (x : ℝ) :
    (boVectorField (by linarith : (N : ℝ) / 2 + 1 < s) α u).eval α x =
      u.eval α x * (QPSobolev.derivOp α u).eval α x + (boLinear α u).eval α x := by
  have hs_sub2 : (N : ℝ) / 2 < s - 2 := by linarith
  have hs_sub1 : (N : ℝ) / 2 < s - 1 := by linarith
  rw [boVectorField_def, QPSobolev.eval_add_aux hs_sub2]
  congr 1
  have hcast1 : (QPSobolev.castLE (by linarith : s - 2 ≤ s - 1)
      (boNonlinear (by linarith : (N : ℝ) / 2 + 1 < s) α u)).eval α x =
      (boNonlinear (by linarith : (N : ℝ) / 2 + 1 < s) α u).eval α x := by
    simp [QPSobolev.eval_def, QPSobolev.evalComplex_def]
  rw [hcast1, boNonlinear_def, QPSobolev.eval_algebraMul hs_sub1]
  have hcast2 : (QPSobolev.castLE (sub_le_self s zero_le_one) u).eval α x = u.eval α x := by
    simp [QPSobolev.eval_def, QPSobolev.evalComplex_def]
  rw [hcast2]

/-- Pointwise Benjamin–Ono PDE (`L1666`) for any `IsBOSolution` with $s > N / 2 + 2$: for every
$(t, x) \in [0, T] \times \mathbb{R}$,
$\partial_t u(t, x) = u(t, x) u_x(t, x) + (H u_{xx})(t, x)$. -/
theorem isBOSolution_eval_hasDerivWithinAt {s : ℝ} (hs2 : (N : ℝ) / 2 + 2 < s)
    {α : Fin N → ℝ} {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution (by linarith : (N : ℝ) / 2 + 1 < s) α u₀ T u)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivWithinAt (fun τ ↦ (u τ).eval α x)
      ((u t).eval α x * (QPSobolev.derivOp α (u t)).eval α x + (boLinear α (u t)).eval α x)
      (Icc 0 T) t := by
  have hs_sub2 : (N : ℝ) / 2 < s - 2 := by linarith
  let L := QPSobolev.evalCLM (N := N) hs_sub2 α x
  have hcomp := L.hasFDerivAt.comp_hasDerivWithinAt t (hu.hasDerivWithinAt ht)
  have hfun : (L ∘ fun τ ↦ QPSobolev.castLE (by linarith : s - 2 ≤ s) (u τ)) =
      fun τ ↦ (u τ).eval α x := by
    ext τ; simp [L, QPSobolev.eval_def, QPSobolev.evalComplex_def]
  rw [hfun] at hcomp
  simpa only [L, QPSobolev.evalCLM_apply, eval_boVectorField hs2] using hcomp

/-- Pointwise integral equation `\eqref{LimitEq}` (`L1650–1666`) for any `IsBOSolution` with
$s > N / 2 + 2$: for every $(t, x) \in [0, T] \times \mathbb{R}$,
$u(t, x) = u_0(x) + \int_0^t \bigl(u(\tau, x) u_x(\tau, x) + (H u_{xx})(\tau, x)\bigr)\, d\tau$. -/
theorem isBOSolution_eval_integral_eq {s : ℝ} (hs2 : (N : ℝ) / 2 + 2 < s)
    {α : Fin N → ℝ} {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution (by linarith : (N : ℝ) / 2 + 1 < s) α u₀ T u)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    (u t).eval α x = u₀.eval α x +
      ∫ τ in (0 : ℝ)..t,
        ((u τ).eval α x * (QPSobolev.derivOp α (u τ)).eval α x + (boLinear α (u τ)).eval α x) := by
  let p : ℝ := ((N : ℝ) / 2 + 2 + s) / 2
  have hp2 : (N : ℝ) / 2 + 2 < p := by dsimp only [p]; linarith
  have hps : p < s := by dsimp only [p]; linarith
  have hp1 : (N : ℝ) / 2 + 1 < p := by linarith
  have hp_sub2 : (N : ℝ) / 2 < p - 2 := by linarith
  have hN0 : (0 : ℝ) ≤ (N : ℝ) / 2 := by positivity
  have hs_2_nn : 0 ≤ s - 2 := by linarith
  have hp_nn : 0 ≤ p := by linarith
  have hL2 : ContinuousOn (fun τ ↦ QPSobolev.toL2 (hp_nn.trans hps.le) (u τ)) (Icc 0 T) := by
    have hcomp := (QPSobolev.toL2 (N := N) hs_2_nn).continuous.comp_continuousOn
      hu.continuousOn_sub_two
    refine hcomp.congr fun τ _ ↦ ?_
    ext k; simp
  have hcont_p := continuousOn_castLE_of_bddAbove_of_continuousOn_toL2 hp_nn hps hu.bddAbove hL2
  have hsub : Icc 0 t ⊆ Icc 0 T := fun _ hτ ↦ ⟨hτ.1, hτ.2.trans ht.2⟩
  have hint_eq := (hu.castLE hp1 hps.le).integral_eq_of_continuousOn hcont_p ht
  have hint_F : IntervalIntegrable
      (fun τ ↦ boVectorField hp1 α (QPSobolev.castLE hps.le (u τ))) volume 0 t :=
    (((continuous_boVectorField hp1 α).comp_continuousOn hcont_p).mono hsub
      ).intervalIntegrable_of_Icc ht.1
  let L := QPSobolev.evalCLM (N := N) hp_sub2 α x
  have hL_eq := congrArg L hint_eq
  rw [map_add, ← L.intervalIntegral_comp_comm hint_F] at hL_eq
  have hcast_ut : L (QPSobolev.castLE (by linarith : p - 2 ≤ p) (QPSobolev.castLE hps.le (u t))) =
      (u t).eval α x := by simp [L, QPSobolev.eval_def, QPSobolev.evalComplex_def]
  have hcast_u0 : L (QPSobolev.castLE (by linarith : p - 2 ≤ p) (QPSobolev.castLE hps.le u₀)) =
      u₀.eval α x := by simp [L, QPSobolev.eval_def, QPSobolev.evalComplex_def]
  have hint_congr :
      (∫ τ in (0 : ℝ)..t, L (boVectorField hp1 α (QPSobolev.castLE hps.le (u τ)))) =
      ∫ τ in (0 : ℝ)..t,
        ((u τ).eval α x * (QPSobolev.derivOp α (u τ)).eval α x + (boLinear α (u τ)).eval α x) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [QPSobolev.evalCLM_apply, eval_boVectorField hp2]
    have e1 : (QPSobolev.castLE hps.le (u τ)).eval α x = (u τ).eval α x := by
      simp [QPSobolev.eval_def, QPSobolev.evalComplex_def]
    have e2 : (QPSobolev.derivOp α (QPSobolev.castLE hps.le (u τ))).eval α x =
        (QPSobolev.derivOp α (u τ)).eval α x := by
      simp [QPSobolev.eval_def, QPSobolev.evalComplex_def]
    have e3 : (boLinear α (QPSobolev.castLE hps.le (u τ))).eval α x =
        (boLinear α (u τ)).eval α x := by
      simp [QPSobolev.eval_def, QPSobolev.evalComplex_def, boLinear_def]
    rw [e1, e2, e3]
  rwa [hcast_ut, hcast_u0, hint_congr] at hL_eq

theorem boSol_eval_integral_eq (hN : 2 ≤ N) {s : ℝ} (hs2 : (N : ℝ) / 2 + 2 < s)
    (α : Fin N → ℝ) (u₀ : QPSobolev N s) {t : ℝ}
    (ht : t ∈ Icc 0 (uniformExistTime N s α ‖u₀‖)) (x : ℝ) :
    (boSol (by linarith : (N : ℝ) / 2 + 1 < s) α u₀ t).eval α x = u₀.eval α x +
      ∫ τ in (0 : ℝ)..t,
        ((boSol (by linarith : (N : ℝ) / 2 + 1 < s) α u₀ τ).eval α x *
          (QPSobolev.derivOp α (boSol (by linarith : (N : ℝ) / 2 + 1 < s) α u₀ τ)).eval α x +
          (boLinear α (boSol (by linarith : (N : ℝ) / 2 + 1 < s) α u₀ τ)).eval α x) :=
  isBOSolution_eval_integral_eq hs2 (isBOSolution_boSol hN (by linarith) α u₀) ht x

end IntegralAndPointwisePDE

end Papers.arxiv_2412_12457

end
