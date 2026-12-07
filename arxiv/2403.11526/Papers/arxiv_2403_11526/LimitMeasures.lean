module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ancona, Mohamed Bentaibi, Francesco
   Rossi, "On the continuum limit of the Follow-the-Leader model and its stability",
   arXiv:2403.11526, https://arxiv.org/abs/2403.11526, DOI:
   https://doi.org/10.3934/dcds.2024132. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11526.EulerianCompactness

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf

/-!
# Limit Densities, Wasserstein Convergence, and Lagrangian Weak-Star Compactness

This module completes Section 3 of `arXiv:2403.11526v1`:

* `Papers.arxiv_2403_11526.not_tsupport_eulerianDensity_subset_supportSetKT_isFtLSolution`:
  full sequence-level Follow-the-Leader counterexample for Proposition 3.7(ii)
  with disconnected bounded initial support $K = [-1, 0] \cup [2, 3]$.
* `Papers.arxiv_2403_11526.limitDensity`,
  `Papers.arxiv_2403_11526.limitDensity_props`,
  `Papers.arxiv_2403_11526.exists_subsubseq_tendsto_wasserstein1_l1`,
  `Papers.arxiv_2403_11526.exists_subseq_tendsto_wasserstein1_l1`:
  spatial derivative $\rho(t, \xi) = \partial_\xi F(t, \xi)$ of the limit cumulative distribution,
  membership $\rho(t) \in \mathcal{P}_c(\mathbb{R})$, pointwise bounds $0 \le \rho \le 1$, and
  $L^1_{\mathrm{loc}}([0, +\infty); W_1(\mathcal{P}_c(\mathbb{R})))$ convergence of $\rho^{E,N}$
  and $\rho^{D,N}$ (Proposition 3.10).
* `Papers.arxiv_2403_11526.exists_const_ae_eq_sub_cumulDist_of_distributional_deriv`,
  `Papers.arxiv_2403_11526.cumulDist_ae_eq_of_distributional_deriv`:
  distributional identification $F_{\rho(t)} = F(t, \cdot)$ almost everywhere when
  $F(t, \cdot) : \mathbb{R} \to [0, 1]$ has distributional derivative
  $\rho(t) \in \mathcal{P}_c(\mathbb{R})$ (Remark 3.11).
* `Papers.arxiv_2403_11526.TendstoWeakStarLagrangian`,
  `Papers.arxiv_2403_11526.exists_subsubseq_tendstoWeakStar_lagrangianDensity`,
  `Papers.arxiv_2403_11526.exists_subseq_tendstoWeakStar_lagrangianDensity`:
  subsequence weak-star $L^\infty([0, +\infty) \times [0, 1])$ compactness of the Lagrangian
  discrete density $\rho^{L,N}$ (Lemma 3.12).

## Formalization Notes

* Proposition 3.7(ii): for disconnected bounded $K$ (e.g.
  $K = [-1, 0] \cup [2, 3]$), genuine FtL solutions satisfy
  $\mathrm{supp}(\rho^{E,N}(t)) \not\subseteq K_T$ across all $N > 0$ because the vehicle gap
  $[x_0^N(t), x_1^N(t))$ bridges the gap $(0, 2)$ between components of $K$.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11526

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff NNReal ENNReal Topology InnerProductSpace

/-! ### Full FtL-sequence counterexample for Proposition 3.7(ii) -/

/-- Sequence-level Follow-the-Leader counterexample for Proposition 3.7(ii):
for $v(\rho) = 1 - \rho$ (`IsVelocityV1 v 1`) and disconnected compact set
$K = [-1, 0] \cup [2, 3]$, there exists a family of genuine FtL solutions $x^N$ satisfying
`HasUniformBoundedInitialSupport x K` such that at $t = 0$ ($T = 0$),
$\mathrm{supp}(\rho^{E,N}(0, \cdot)) \not\subseteq K_0$ for every $N > 0$. -/
theorem not_tsupport_eulerianDensity_subset_supportSetKT_isFtLSolution :
    ∃ (v : ℝ → ℝ) (K : Set ℝ) (x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ),
      IsVelocityV1 v 1 ∧ IsCompact K ∧ HasUniformBoundedInitialSupport x K ∧
      (∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N)) ∧
      ∀ N, 0 < N → ¬ tsupport (eulerianDensity N (x N) 0) ⊆ supportSetKT v K 0 := by
  let v : ℝ → ℝ := fun ρ ↦ 1 - ρ
  have hv : IsVelocityV1 v 1 := by
    rw [isVelocityV1_iff]
    refine ⟨LipschitzWith.of_dist_le_mul (fun a b ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
        dsimp only [v]; rw [show 1 - a - (1 - b) = -(a - b) by ring, abs_neg]) |>.lipschitzOnWith,
      by simp [v], -1, by norm_num, Eventually.of_forall fun ρ ↦ ?_⟩
    have hd : HasDerivAt v (-1) ρ :=
      ((hasDerivAt_id' ρ).const_sub (1 : ℝ)).congr_deriv (by ring)
    rw [hd.deriv]
  let K : Set ℝ := Icc (-1 : ℝ) 0 ∪ Icc 2 3
  have hK_comp : IsCompact K := isCompact_Icc.union isCompact_Icc
  let xBar : (N : ℕ) → Fin (N + 1) → ℝ := fun N i ↦
    if i.val = 0 then 0 else 2 + (i.val : ℝ) / N
  have hxBar_cfg : ∀ N, 0 < N → IsInitialVehicleConfig N (xBar N) := fun N hN ↦ by
    rw [isInitialVehicleConfig_iff]; intro j
    have h1N : (1 : ℝ) / N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN) (Nat.cast_nonneg N)
    dsimp only [xBar]
    by_cases hj : j.val = 0
    · have hcs : j.castSucc.val = 0 := by simp [hj]
      have hsc : j.succ.val ≠ 0 := by simp
      rw [ite_eq_left hcs, ite_eq_right hsc]
      have hpos : (0 : ℝ) ≤ (j.succ.val : ℝ) / N := by positivity
      linarith
    · have hcs : j.castSucc.val ≠ 0 := by simp [hj]
      have hsc : j.succ.val ≠ 0 := by simp
      rw [ite_eq_right hcs, ite_eq_right hsc, Fin.val_succ, Fin.val_castSucc]
      push_cast; ring_nf; rfl
  let x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ := fun N ↦
    if hN : 0 < N then (exists_isFtLSolution hv hN (hxBar_cfg N hN)).choose else fun _ _ ↦ 0
  have hx_sol : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N) := fun N hN ↦ by
    have hspec : IsFtLSolution v N (xBar N) (x N) := by
      dsimp only [x]; rw [dite_eq_left hN]
      exact (exists_isFtLSolution hv hN (hxBar_cfg N hN)).choose_spec
    have hinit : x N 0 = xBar N := funext fun i ↦ hspec.init i
    rwa [hinit]
  have hx_init : ∀ N, 0 < N → ∀ i, x N 0 i = xBar N i := fun N hN i ↦ by
    dsimp only [x]; rw [dite_eq_left hN]
    exact (exists_isFtLSolution hv hN (hxBar_cfg N hN)).choose_spec.init i
  have hK_ubis : HasUniformBoundedInitialSupport x K := by
    rw [hasUniformBoundedInitialSupport_iff]
    refine ⟨hK_comp.isBounded, fun N hN i ↦ ?_⟩
    rw [hx_init N hN i]; dsimp only [xBar, K]
    split_ifs with hi
    · exact Or.inl ⟨by norm_num, le_rfl⟩
    · have hnn : (0 : ℝ) ≤ (i.val : ℝ) / (N : ℝ) := by positivity
      refine Or.inr ⟨by linarith, ?_⟩
      have hle : (i.val : ℝ) / N ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt) (Nat.cast_nonneg N)
      linarith
  refine ⟨v, K, x, hv, hK_comp, hK_ubis, hx_sol, fun N hN hsub ↦ ?_⟩
  have hmono := (hx_sol N hN).strictMono le_rfl
  let j0 : Fin N := ⟨0, hN⟩
  have h1_mem : (1 : ℝ) ∈ Ico (x N 0 j0.castSucc) (x N 0 j0.succ) := by
    rw [hx_init N hN j0.castSucc, hx_init N hN j0.succ]
    simp only [xBar, j0, Fin.val_castSucc, ↓reduceIte, Fin.val_succ, zero_add, Nat.one_ne_zero,
      Nat.cast_one]
    have hp1 : (0 : ℝ) < (1 : ℝ) / (N : ℝ) := by positivity
    exact ⟨by norm_num, by linarith⟩
  have h1_supp : (1 : ℝ) ∈ Function.support (eulerianDensity N (x N) 0) := by
    rw [Function.mem_support, eulerianDensity_of_mem_Ico hmono h1_mem]
    exact (discreteDensity_pos hN hmono j0).ne'
  obtain ⟨a, ha, z, hz, heq⟩ := mem_supportSetKT_iff.mp (hsub (subset_closure h1_supp))
  simp only [zero_mul, Icc_self, mem_singleton_iff] at hz
  rw [hz, add_zero] at heq
  rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> linarith

/-! ### Limit density and $L^1_{\mathrm{loc}}([0, +\infty); W_1)$ convergence (Prop. 3.10) -/

/-- Spatial derivative $\rho(t, \xi) := \partial_\xi F(t, \xi)$ (for $t \ge 0$, and $0$ for $t < 0$)
representing the limit density associated with a cumulative distribution $F$
(Proposition 3.10). -/
def limitDensity (F : ℝ → ℝ → ℝ) (t ξ : ℝ) : ℝ :=
  if 0 ≤ t then deriv (F t) ξ else 0

lemma limitDensity_def (F : ℝ → ℝ → ℝ) (t ξ : ℝ) :
    limitDensity F t ξ = if 0 ≤ t then deriv (F t) ξ else 0 := by rfl

@[simp, grind =]
lemma limitDensity_apply (F : ℝ → ℝ → ℝ) (t ξ : ℝ) :
    limitDensity F t ξ = if 0 ≤ t then deriv (F t) ξ else 0 := by rfl

private lemma continuous_limitCDF_max_zero {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {X : ℝ → ℝ → ℝ} (hF_lip : ∀ t ≥ 0, LipschitzWith 1 (limitCDF X t))
    (hX_time : ∀ t ≥ 0, ∀ s ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, |X t z - X s z| ≤ vmax v * |t - s|) :
    Continuous (fun p : ℝ × ℝ ↦ limitCDF X (max 0 p.1) p.2) := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ limitCDF X p.1 p.2) (Ici 0 ×ˢ univ) := by
    rw [Metric.continuousOn_iff]; intro p hp ε hε
    refine ⟨ε / (vmax v + 2), div_pos hε (by linarith [hv.vmax_pos]), fun q hq hd ↦ ?_⟩
    rw [Prod.dist_eq] at hd
    have hdt : |q.1 - p.1| < ε / (vmax v + 2) := (le_max_left _ _).trans_lt hd
    have hdx : |q.2 - p.2| < ε / (vmax v + 2) := (le_max_right _ _).trans_lt hd
    have hdiff : ∀ t₁ ≥ 0, ∀ t₂ ≥ 0, ∀ ξ₁ ξ₂ : ℝ,
        limitCDF X t₁ ξ₁ - limitCDF X t₂ ξ₂ ≤ vmax v * |t₁ - t₂| + |ξ₁ - ξ₂| :=
      fun t₁ ht₁ t₂ ht₂ ξ₁ ξ₂ ↦ by
      have hfin : volume {z ∈ Icc (0 : ℝ) 1 | X t₂ z ≤ ξ₁ + vmax v * |t₁ - t₂|} ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono fun _ hz ↦ hz.1)
      have hle1 : limitCDF X t₁ ξ₁ ≤ limitCDF X t₂ (ξ₁ + vmax v * |t₁ - t₂|) := by
        rw [limitCDF_apply, limitCDF_apply]
        exact ENNReal.toReal_mono hfin (measure_mono fun z
          (hz : z ∈ {z ∈ Icc (0 : ℝ) 1 | X t₁ z ≤ ξ₁}) ↦ ⟨hz.1, by
          have htm := (abs_le.mp (hX_time t₂ ht₂ t₁ ht₁ z hz.1)).2
          have hz1 : X t₁ z ≤ ξ₁ := hz.2
          rw [abs_sub_comm] at htm; linarith⟩)
      have hle2 := (hF_lip t₂ ht₂).dist_le_mul (ξ₁ + vmax v * |t₁ - t₂|) ξ₂
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hle2
      have hle3 : |(ξ₁ + vmax v * |t₁ - t₂|) - ξ₂| ≤ vmax v * |t₁ - t₂| + |ξ₁ - ξ₂| := by
        rw [show (ξ₁ + vmax v * |t₁ - t₂|) - ξ₂ = (ξ₁ - ξ₂) + vmax v * |t₁ - t₂| by ring]
        exact (abs_add_le _ _).trans_eq
          (by rw [abs_of_nonneg (mul_nonneg hv.vmax_pos.le (abs_nonneg _)), add_comm])
      linarith [(abs_le.mp hle2).2]
    have h1 := hdiff q.1 hq.1 p.1 hp.1 q.2 p.2; have h2 := hdiff p.1 hp.1 q.1 hq.1 p.2 q.2
    rw [abs_sub_comm p.1 q.1, abs_sub_comm p.2 q.2] at h2
    have hmul : vmax v * |q.1 - p.1| + |q.2 - p.2| < (vmax v + 1) * (ε / (vmax v + 2)) := by
      have := mul_le_mul_of_nonneg_left hdt.le hv.vmax_pos.le; nlinarith
    have hle_eps : (vmax v + 1) * (ε / (vmax v + 2)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith [hv.vmax_pos])]; nlinarith [hv.vmax_pos]
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  exact hcont.comp_continuous ((continuous_const.max continuous_fst).prodMk continuous_snd)
    fun p ↦ ⟨le_max_left 0 p.1, mem_univ _⟩

/-- Regularity, support, mass, and cumulative-distribution properties of
`limitDensity (limitCDF X)` (Proposition 3.10(i)--(ii)). -/
theorem limitDensity_props {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {K : Set ℝ} {X : ℝ → ℝ → ℝ}
    (hX_time : ∀ t ≥ 0, ∀ s ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, |X t z - X s z| ≤ vmax v * |t - s|)
    (hX_bd : ∀ T ≥ 0, ∀ t ∈ Icc 0 T, ∀ z ∈ Icc (0 : ℝ) 1,
      sInf K ≤ X t z ∧ X t z ≤ sSup K + T * vmax v)
    (hF_lip : ∀ t ≥ 0, LipschitzWith 1 (limitCDF X t))
    (hF_tail : ∀ T ≥ 0, ∀ t ∈ Icc 0 T,
      (∀ ξ < sInf K, limitCDF X t ξ = 0) ∧
      (∀ ξ ≥ sSup K + T * vmax v, limitCDF X t ξ = 1)) :
    let ρ := limitDensity (limitCDF X)
    Measurable (fun p : ℝ × ℝ ↦ ρ p.1 p.2) ∧
      (∀ t ξ, ρ t ξ ∈ Icc (0 : ℝ) 1) ∧
      MemLp (fun p : ℝ × ℝ ↦ ρ p.1 p.2) ∞ volume ∧
      (∀ T ≥ 0, ∀ t ∈ Icc 0 T,
        Integrable (ρ t) volume ∧
        ∫ ξ, ρ t ξ = 1 ∧
        (∀ ξ ∉ Icc (sInf K) (sSup K + T * vmax v), ρ t ξ = 0) ∧
        Measure.support (densityMeasure (ρ t)) ⊆ Icc (sInf K) (sSup K + T * vmax v) ∧
        IsCompactProbMeasure (densityMeasure (ρ t)) ∧
        ∀ ξ, ∫ y in Iic ξ, ρ t y = limitCDF X t ξ ∧
          cumulDist (densityMeasure (ρ t)) ξ = limitCDF X t ξ) := by
  intro ρ
  have hg_cont : Continuous (Function.uncurry fun t ξ : ℝ ↦ limitCDF X (max 0 t) ξ) :=
    continuous_limitCDF_max_zero hv hF_lip hX_time
  have hmeas_g : Measurable (fun p : ℝ × ℝ ↦ deriv (limitCDF X (max 0 p.1)) p.2) :=
    measurable_deriv_with_param (𝕜 := ℝ) (F := ℝ) hg_cont
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ ρ p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ ρ p.1 p.2) =
        fun p : ℝ × ℝ ↦ if p.1 ∈ Ici (0 : ℝ) then deriv (limitCDF X (max 0 p.1)) p.2 else 0 := by
      ext p; dsimp only [ρ]; rw [limitDensity_apply]
      by_cases hp : 0 ≤ p.1
      · have hp' : p.1 ∈ Ici (0 : ℝ) := hp
        rw [ite_eq_left hp, ite_eq_left hp', max_eq_right hp]
      · have hp' : p.1 ∉ Ici (0 : ℝ) := hp
        rw [ite_eq_right hp, ite_eq_right hp']
    rw [heq]
    exact Measurable.ite (measurable_fst measurableSet_Ici) hmeas_g measurable_zero
  have hbds : ∀ t ξ, ρ t ξ ∈ Icc (0 : ℝ) 1 := fun t ξ ↦ by
    dsimp only [ρ]; rw [limitDensity_apply]
    split_ifs with ht
    · refine ⟨(monotone_limitCDF X t).deriv_nonneg, ?_⟩
      have hn := norm_deriv_le_of_lipschitz (𝕜 := ℝ) (x₀ := ξ) (hF_lip t ht)
      rw [Real.norm_eq_abs, NNReal.coe_one] at hn
      exact (le_abs_self _).trans hn
    · exact ⟨le_rfl, zero_le_one⟩
  have hmemLp : MemLp (fun p : ℝ × ℝ ↦ ρ p.1 p.2) ∞ volume :=
    memLp_top_of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbds p.1 p.2).1]; exact (hbds p.1 p.2).2)
  refine ⟨hmeas, hbds, hmemLp, fun T hT t ht ↦ ?_⟩
  let a := sInf K
  let b := sSup K + T * vmax v
  have hab : a ≤ b := by
    have h0 := hX_bd T hT 0 ⟨le_rfl, hT⟩ 0 ⟨le_rfl, zero_le_one⟩
    exact h0.1.trans h0.2
  have hout : ∀ ξ ∉ Icc a b, ρ t ξ = 0 := fun ξ hξ ↦ by
    dsimp only [ρ]; rw [limitDensity_apply, ite_eq_left ht.1]
    rw [mem_Icc, not_and_or, not_le, not_le] at hξ
    rcases hξ with hlt | hgt
    · have hev : limitCDF X t =ᶠ[𝓝 ξ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        exact (hF_tail T hT t ht).1 y hy
      exact ((hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq hev).deriv
    · have hev : limitCDF X t =ᶠ[𝓝 ξ] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        exact (hF_tail T hT t ht).2 y (le_of_lt hy)
      exact ((hasDerivAt_const ξ (1 : ℝ)).congr_of_eventuallyEq hev).deriv
  have hmeas_t : Measurable (ρ t) := hmeas.comp (measurable_const.prodMk measurable_id)
  have hint : Integrable (ρ t) volume := by
    have hdom : Integrable (indicator (Icc a b) (fun _ : ℝ ↦ (1 : ℝ))) volume :=
      (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
    refine hdom.mono' hmeas_t.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hbds t ξ).1]
    by_cases hξ : ξ ∈ Icc a b
    · rw [indicator_of_mem hξ]; exact (hbds t ξ).2
    · rw [indicator_of_notMem hξ, hout ξ hξ]
  have hFa : limitCDF X t a = 0 := by
    have hcont_t := (hF_lip t ht.1).continuous
    have hseq : Tendsto (fun n : ℕ ↦ a - 1 / ((n : ℝ) + 1)) atTop (𝓝 a) := by
      simpa [sub_zero] using
        (tendsto_const_nhds (x := a)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_nhds_unique ((hcont_t.continuousAt (x := a)).tendsto.comp hseq) ?_
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ((hF_tail T hT t ht).1 _ (by linarith)).symm
  have hFb : limitCDF X t b = 1 := (hF_tail T hT t ht).2 b le_rfl
  have hFTC : ∀ ξ : ℝ, ∫ y in Iic ξ, ρ t y = limitCDF X t ξ := fun ξ ↦ by
    rcases lt_or_ge ξ a with hlt | hge
    · rw [(hF_tail T hT t ht).1 ξ hlt]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      exact hout y fun hmem ↦ not_lt_of_ge hmem.1 (hy.trans_lt hlt)
    · have hsplit : Iic ξ = Iio a ∪ Icc a ξ := by
        ext y; simp only [mem_Iic, mem_union, mem_Iio, mem_Icc]
        exact ⟨fun hy ↦ (lt_or_ge y a).imp id fun hay ↦ ⟨hay, hy⟩,
          fun h ↦ h.elim (fun hya ↦ hya.le.trans hge) And.right⟩
      have hdisj : Disjoint (Iio a) (Icc a ξ) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1
      rw [hsplit, setIntegral_union hdisj measurableSet_Icc hint.integrableOn hint.integrableOn]
      have h0 : ∫ y in Iio a, ρ t y = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
          hout y fun hm ↦ not_lt_of_ge hm.1 hy
      rw [h0, zero_add, ← setIntegral_congr_set Ioc_ae_eq_Icc]
      have heq_on : ∀ y ∈ Ioc a ξ, ρ t y = deriv (limitCDF X t) y := fun y _ ↦ by
        dsimp only [ρ]; rw [limitDensity_apply, ite_eq_left ht.1]
      rw [setIntegral_congr_fun measurableSet_Ioc heq_on,
        ← intervalIntegral.integral_of_le hge]
      have hac : AbsolutelyContinuousOnInterval (limitCDF X t) a ξ :=
        (hF_lip t ht.1).lipschitzOnWith.absolutelyContinuousOnInterval
      rw [hac.integral_deriv_eq_sub, hFa, sub_zero]
  have hmass : ∫ ξ, ρ t ξ = 1 := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := b),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn,
      hFTC b, hFb]
    have h0 : ∫ ξ in Ioi b, ρ t ξ = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
        hout y fun hm ↦ not_lt_of_ge hm.2 hy
    rw [h0, add_zero]
  have hprob : IsProbabilityMeasure (densityMeasure (ρ t)) := by
    refine ⟨?_⟩
    rw [densityMeasure_apply_set _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ξ ↦ (hbds t ξ).1),
      hmass, ENNReal.ofReal_one]
  have hsupp : Measure.support (densityMeasure (ρ t)) ⊆ Icc a b := by
    refine Measure.support_subset_of_isClosed isClosed_Icc ?_
    rw [mem_ae_iff, densityMeasure_apply_set _ isClosed_Icc.measurableSet.compl,
      setLIntegral_congr_fun isClosed_Icc.measurableSet.compl (g := fun _ ↦ 0) fun ξ hξ ↦ by
        rw [hout ξ hξ, ENNReal.ofReal_zero], lintegral_zero]
  have hcpm : IsCompactProbMeasure (densityMeasure (ρ t)) :=
    (isCompactProbMeasure_iff _).mpr ⟨hprob, (Metric.isBounded_Icc a b).subset hsupp⟩
  refine ⟨hint, hmass, hout, hsupp, hcpm, fun ξ ↦ ⟨hFTC ξ, ?_⟩⟩
  rw [cumulDist_eq_measureReal_Iic, measureReal_def, densityMeasure_apply_set _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (Eventually.of_forall fun y ↦ (hbds t y).1),
    hFTC ξ, ENNReal.toReal_ofReal (limitCDF_nonneg X t ξ)]

private lemma measurable_if_cumulDist_eulerian {v : ℝ → ℝ}
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    (N : ℕ) (hN : 0 < N) :
    Measurable (fun p : ℝ × ℝ ↦
      if 0 ≤ p.1 then cumulDist (eulerianMeasure N (x N) p.1) p.2 else 0) := by
  have hcoord : ∀ i : Fin (N + 1), Continuous (fun p : ℝ × ℝ ↦ x N (max 0 p.1) i) := fun i ↦
    ((hx N hN).continuousOn_coord i).comp_continuous (continuous_const.max continuous_fst)
      fun p ↦ le_max_left 0 p.1
  let expr : ℝ × ℝ → ℝ := fun p ↦
    (∑ j : Fin N, if p.2 ∈ Ico (x N (max 0 p.1) j.castSucc) (x N (max 0 p.1) j.succ) then
      (j.val : ℝ) / N + ((1 : ℝ) / N) /
        (x N (max 0 p.1) j.succ - x N (max 0 p.1) j.castSucc) *
        (p.2 - x N (max 0 p.1) j.castSucc) else 0) +
    if x N (max 0 p.1) (Fin.last N) ≤ p.2 then 1 else 0
  have hexpr_m : Measurable expr := by
    refine (Finset.measurable_sum Finset.univ fun j _ ↦ ?_).add
      (Measurable.ite (measurableSet_le (hcoord (.last N)).measurable measurable_snd)
        measurable_const measurable_zero)
    have hset : MeasurableSet {p : ℝ × ℝ |
        x N (max 0 p.1) j.castSucc ≤ p.2 ∧ p.2 < x N (max 0 p.1) j.succ} :=
      (measurableSet_le (hcoord j.castSucc).measurable measurable_snd).inter
        (measurableSet_lt measurable_snd (hcoord j.succ).measurable)
    refine Measurable.ite hset ?_ measurable_zero
    exact measurable_const.add ((measurable_const.div
      ((hcoord j.succ).measurable.sub (hcoord j.castSucc).measurable)).mul
      (measurable_snd.sub (hcoord j.castSucc).measurable))
  have heq : (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then
        cumulDist (eulerianMeasure N (x N) p.1) p.2 else 0) =
      fun p : ℝ × ℝ ↦ if p.1 ∈ Ici (0 : ℝ) then expr p else 0 := by
    ext p; by_cases hp : 0 ≤ p.1
    · have hp' : p.1 ∈ Ici (0 : ℝ) := hp
      rw [ite_eq_left hp, ite_eq_left hp',
        cumulDist_eulerianMeasure_apply hN ((hx N hN).strictMono hp) p.2]
      dsimp only [expr]; rw [max_eq_right hp]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hm : p.2 ∈ Ico (x N p.1 j.castSucc) (x N p.1 j.succ)
      · rw [indicator_of_mem hm, ite_eq_left hm, discreteDensity_apply]
      · rw [indicator_of_notMem hm, ite_eq_right hm]
    · have hp' : p.1 ∉ Ici (0 : ℝ) := hp
      rw [ite_eq_right hp, ite_eq_right hp']
  rw [heq]
  exact Measurable.ite (measurable_fst measurableSet_Ici) hexpr_m measurable_zero

private lemma measurable_if_cumulDist_empirical {v : ℝ → ℝ}
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    (N : ℕ) (hN : 0 < N) :
    Measurable (fun p : ℝ × ℝ ↦
      if 0 ≤ p.1 then cumulDist (empiricalMeasure N (x N) p.1) p.2 else 0) := by
  have hcoord : ∀ i : Fin (N + 1), Continuous (fun p : ℝ × ℝ ↦ x N (max 0 p.1) i) := fun i ↦
    ((hx N hN).continuousOn_coord i).comp_continuous (continuous_const.max continuous_fst)
      fun p ↦ le_max_left 0 p.1
  let expr : ℝ × ℝ → ℝ := fun p ↦
    (∑ j : Fin N, if p.2 ∈ Ico (x N (max 0 p.1) j.castSucc) (x N (max 0 p.1) j.succ) then
      ((j.val : ℝ) + 1) / N else 0) +
    if x N (max 0 p.1) (Fin.last N) ≤ p.2 then 1 else 0
  have hexpr_m : Measurable expr := by
    refine (Finset.measurable_sum Finset.univ fun j _ ↦ ?_).add
      (Measurable.ite (measurableSet_le (hcoord (.last N)).measurable measurable_snd)
        measurable_const measurable_zero)
    have hset : MeasurableSet {p : ℝ × ℝ |
        x N (max 0 p.1) j.castSucc ≤ p.2 ∧ p.2 < x N (max 0 p.1) j.succ} :=
      (measurableSet_le (hcoord j.castSucc).measurable measurable_snd).inter
        (measurableSet_lt measurable_snd (hcoord j.succ).measurable)
    exact Measurable.ite hset measurable_const measurable_zero
  have heq : (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then
        cumulDist (empiricalMeasure N (x N) p.1) p.2 else 0) =
      fun p : ℝ × ℝ ↦ if p.1 ∈ Ici (0 : ℝ) then expr p else 0 := by
    ext p; by_cases hp : 0 ≤ p.1
    · have hp' : p.1 ∈ Ici (0 : ℝ) := hp
      rw [ite_eq_left hp, ite_eq_left hp',
        cumulDist_empiricalMeasure_apply hN ((hx N hN).strictMono hp) p.2]
      dsimp only [expr]; rw [max_eq_right hp]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hm : p.2 ∈ Ico (x N p.1 j.castSucc) (x N p.1 j.succ)
      · rw [indicator_of_mem hm, ite_eq_left hm]
      · rw [indicator_of_notMem hm, ite_eq_right hm]
    · have hp' : p.1 ∉ Ici (0 : ℝ) := hp
      rw [ite_eq_right hp, ite_eq_right hp']
  rw [heq]
  exact Measurable.ite (measurable_fst measurableSet_Ici) hexpr_m measurable_zero

private lemma integrableOn_abs_cumulDist_sub_limitCDF {T a b : ℝ} {F₁ F₂ : ℝ → ℝ → ℝ}
    (hF₁_m : Measurable (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then F₁ p.1 p.2 else 0))
    (hF₂_m : Measurable (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then F₂ p.1 p.2 else 0))
    (hbd : ∀ t ∈ Icc 0 T, ∀ ξ, F₁ t ξ ∈ Icc (0 : ℝ) 1 ∧ F₂ t ξ ∈ Icc (0 : ℝ) 1)
    (htail : ∀ t ∈ Icc 0 T, (∀ ξ < a, F₁ t ξ = 0 ∧ F₂ t ξ = 0) ∧
      (∀ ξ ≥ b, F₁ t ξ = 1 ∧ F₂ t ξ = 1)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ |F₁ p.1 p.2 - F₂ p.1 p.2|)
      (Icc 0 T ×ˢ (univ : Set ℝ)) volume := by
  have hfin : volume (Icc 0 T ×ˢ Icc a b) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
  have hdom : Integrable ((Icc 0 T ×ˢ Icc a b).indicator (fun _ ↦ (1 : ℝ)))
      (volume.restrict (Icc 0 T ×ˢ (univ : Set ℝ))) :=
    (integrableOn_const hfin.ne).integrable_indicator
      (measurableSet_Icc.prod measurableSet_Icc) |>.restrict
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |F₁ p.1 p.2 - F₂ p.1 p.2|)
      (volume.restrict (Icc 0 T ×ˢ (univ : Set ℝ))) :=
    (continuous_abs.measurable.comp (hF₁_m.sub hF₂_m)).aestronglyMeasurable.congr
      ((ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono
        fun p hpS ↦ by simp [hpS.1.1])
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hpS
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  by_cases hpK : p ∈ Icc 0 T ×ˢ Icc a b
  · rw [indicator_of_mem hpK]; have h := hbd p.1 hpS.1 p.2
    exact abs_sub_le_iff.mpr ⟨by linarith [h.1.2, h.2.1], by linarith [h.1.1, h.2.2]⟩
  · rw [indicator_of_notMem hpK]; rcases lt_or_ge p.2 a with hlt | hge
    · have h0 := (htail p.1 hpS.1).1 p.2 hlt; simp [h0.1, h0.2]
    · have h1 := (htail p.1 hpS.1).2 p.2
        (by by_contra hlt'; exact hpK ⟨hpS.1, hge, le_of_not_ge hlt'⟩)
      simp [h1.1, h1.2]

/-- Subsequence compactness along an arbitrary strictly increasing positive index sequence
$\sigma$ yielding the limit density $\rho = \partial_\xi F$ and convergence in
$L^1_{\mathrm{loc}}([0, +\infty); W_1(\mathcal{P}_c(\mathbb{R})))$ of both $\rho^{E,N}$ and
$\rho^{D,N}$ (Propositions 3.8 and 3.10). -/
theorem exists_subsubseq_tendsto_wasserstein1_l1 {v : ℝ → ℝ} {L : ℝ≥0}
    (hv : IsVelocityV1 v L) {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {σ : ℕ → ℕ} (hσ_mono : StrictMono σ) (hσ_pos : ∀ k, 0 < σ k) :
    ∃ (τ : ℕ → ℕ) (X : ℝ → ℝ → ℝ),
      let φ : ℕ → ℕ := fun k ↦ σ (τ k)
      let ρ : ℝ → ℝ → ℝ := limitDensity (limitCDF X)
      StrictMono τ ∧
      Measurable (fun p : ℝ × ℝ ↦ ρ p.1 p.2) ∧
      (∀ t ξ, ρ t ξ ∈ Icc (0 : ℝ) 1) ∧
      MemLp (fun p : ℝ × ℝ ↦ ρ p.1 p.2) ∞ volume ∧
      (∀ T ≥ 0, ∀ t ∈ Icc 0 T,
        IsCompactProbMeasure (densityMeasure (ρ t)) ∧
        ∀ ξ, cumulDist (densityMeasure (ρ t)) ξ = limitCDF X t ξ) ∧
      (∀ T ≥ 0,
        Tendsto (fun k ↦ ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
          |cumulDist (eulerianMeasure (φ k) (x (φ k)) p.1) p.2 - limitCDF X p.1 p.2|)
          atTop (𝓝 0)) ∧
      (∀ T ≥ 0,
        Tendsto (fun k ↦ ∫ t in Icc 0 T,
          wasserstein1 (eulerianMeasure (φ k) (x (φ k)) t) (densityMeasure (ρ t)))
          atTop (𝓝 0)) ∧
      (∀ T ≥ 0,
        Tendsto (fun k ↦ ∫ t in Icc 0 T,
          wasserstein1 (empiricalMeasure (φ k) (x (φ k)) t) (densityMeasure (ρ t)))
          atTop (𝓝 0)) := by
  obtain ⟨τ, X, hτ, _, _, hX_time, hX_bd, hF_lip, hF_tail, _, _, hFE_conv, hFD_conv, _, _⟩ :=
    exists_subsubseq_tendsto_pseudoInverse_and_cumulDist hv hK hx hσ_mono hσ_pos
  let φ : ℕ → ℕ := fun k ↦ σ (τ k)
  have hφ_pos : ∀ k, 0 < φ k := fun k ↦ hσ_pos (τ k)
  obtain ⟨hρ_meas, hρ_bds, hρ_lp, hρ_T⟩ := limitDensity_props hv hX_time hX_bd hF_lip hF_tail
  have hF_meas : Measurable (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then limitCDF X p.1 p.2 else 0) := by
    have hg_cont := continuous_limitCDF_max_zero hv hF_lip hX_time
    have heq : (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then limitCDF X p.1 p.2 else 0) =
        fun p : ℝ × ℝ ↦ if p.1 ∈ Ici (0 : ℝ) then limitCDF X (max 0 p.1) p.2 else 0 := by
      ext p; by_cases hp : 0 ≤ p.1 <;> simp [hp]
    rw [heq]
    exact Measurable.ite (measurable_fst measurableSet_Ici) hg_cont.measurable measurable_zero
  have hprob : ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → ∀ ξ, cumulDist μ ξ ∈ Icc (0 : ℝ) 1 :=
    fun μ _ ξ ↦ ⟨cumulDist_apply μ ξ ▸ cdf_nonneg μ ξ, cumulDist_apply μ ξ ▸ cdf_le_one μ ξ⟩
  refine ⟨τ, X, hτ, hρ_meas, hρ_bds, hρ_lp,
    fun T hT t ht ↦ ⟨(hρ_T T hT t ht).2.2.2.2.1, fun ξ ↦ ((hρ_T T hT t ht).2.2.2.2.2 ξ).2⟩,
    hFE_conv, fun T hT ↦ ?_, fun T hT ↦ ?_⟩
  · refine (hFE_conv T hT).congr fun k ↦ ?_
    have hint_k : IntegrableOn (fun p : ℝ × ℝ ↦
        |cumulDist (eulerianMeasure (φ k) (x (φ k)) p.1) p.2 - limitCDF X p.1 p.2|)
        (Icc 0 T ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact integrableOn_abs_cumulDist_sub_limitCDF
        (measurable_if_cumulDist_eulerian hx (φ k) (hφ_pos k)) hF_meas
        (fun t ht ξ ↦ ⟨hprob _ (isProbabilityMeasure_eulerianMeasure (hφ_pos k) _ _
          ((hx (φ k) (hφ_pos k)).strictMono ht.1)) ξ,
          limitCDF_nonneg X t ξ, limitCDF_le_one X t ξ⟩)
        (fun t ht ↦ ⟨fun ξ hξ ↦ ⟨(hK.cumulDist_eq_zero_of_lt hv hx (hφ_pos k) ht hξ).1,
            (hF_tail T hT t ht).1 ξ hξ⟩,
          fun ξ hξ ↦ ⟨(hK.cumulDist_eq_one_of_le hv hx (hφ_pos k) ht hξ).1,
            (hF_tail T hT t ht).2 ξ hξ⟩⟩)
    rw [Measure.volume_eq_prod, setIntegral_prod _ hint_k]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    rw [setIntegral_univ, wasserstein1_eq_integral_abs_cumulDist_sub
      (isCompactProbMeasure_eulerianMeasure (hφ_pos k) _ _ ((hx (φ k) (hφ_pos k)).strictMono ht.1))
      (hρ_T T hT t ht).2.2.2.2.1]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [φ]
    rw [((hρ_T T hT t ht).2.2.2.2.2 ξ).2]
  · refine (hFD_conv T hT).congr fun k ↦ ?_
    have hint_k : IntegrableOn (fun p : ℝ × ℝ ↦
        |cumulDist (empiricalMeasure (φ k) (x (φ k)) p.1) p.2 - limitCDF X p.1 p.2|)
        (Icc 0 T ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact integrableOn_abs_cumulDist_sub_limitCDF
        (measurable_if_cumulDist_empirical hx (φ k) (hφ_pos k)) hF_meas
        (fun t _ ξ ↦ ⟨hprob _ (isProbabilityMeasure_empiricalMeasure (hφ_pos k) _ _) ξ,
          limitCDF_nonneg X t ξ, limitCDF_le_one X t ξ⟩)
        (fun t ht ↦ ⟨fun ξ hξ ↦ ⟨(hK.cumulDist_eq_zero_of_lt hv hx (hφ_pos k) ht hξ).2,
            (hF_tail T hT t ht).1 ξ hξ⟩,
          fun ξ hξ ↦ ⟨(hK.cumulDist_eq_one_of_le hv hx (hφ_pos k) ht hξ).2,
            (hF_tail T hT t ht).2 ξ hξ⟩⟩)
    rw [Measure.volume_eq_prod, setIntegral_prod _ hint_k]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    rw [setIntegral_univ, wasserstein1_eq_integral_abs_cumulDist_sub
      (isCompactProbMeasure_empiricalMeasure (hφ_pos k) _ _)
      (hρ_T T hT t ht).2.2.2.2.1]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [φ]
    rw [((hρ_T T hT t ht).2.2.2.2.2 ξ).2]

/-- Subsequence compactness for $\rho^{E,N}$ and $\rho^{D,N}$ in
$L^1_{\mathrm{loc}}([0, +\infty); W_1(\mathcal{P}_c(\mathbb{R})))$ towards `densityMeasure (ρ t)`
(Proposition 3.10). -/
theorem exists_subseq_tendsto_wasserstein1_l1 {v : ℝ → ℝ} {L : ℝ≥0}
    (hv : IsVelocityV1 v L) {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N)) :
    ∃ (φ : ℕ → ℕ) (X : ℝ → ℝ → ℝ),
      let ρ : ℝ → ℝ → ℝ := limitDensity (limitCDF X)
      StrictMono φ ∧ (∀ k, 0 < φ k) ∧
      Measurable (fun p : ℝ × ℝ ↦ ρ p.1 p.2) ∧
      (∀ t ξ, ρ t ξ ∈ Icc (0 : ℝ) 1) ∧
      MemLp (fun p : ℝ × ℝ ↦ ρ p.1 p.2) ∞ volume ∧
      (∀ T ≥ 0, ∀ t ∈ Icc 0 T,
        IsCompactProbMeasure (densityMeasure (ρ t)) ∧
        ∀ ξ, cumulDist (densityMeasure (ρ t)) ξ = limitCDF X t ξ) ∧
      (∀ T ≥ 0,
        Tendsto (fun k ↦ ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
          |cumulDist (eulerianMeasure (φ k) (x (φ k)) p.1) p.2 - limitCDF X p.1 p.2|)
          atTop (𝓝 0)) ∧
      (∀ T ≥ 0,
        Tendsto (fun k ↦ ∫ t in Icc 0 T,
          wasserstein1 (eulerianMeasure (φ k) (x (φ k)) t) (densityMeasure (ρ t)))
          atTop (𝓝 0)) ∧
      (∀ T ≥ 0,
        Tendsto (fun k ↦ ∫ t in Icc 0 T,
          wasserstein1 (empiricalMeasure (φ k) (x (φ k)) t) (densityMeasure (ρ t)))
          atTop (𝓝 0)) := by
  obtain ⟨τ, X, hτ, hrest⟩ := exists_subsubseq_tendsto_wasserstein1_l1 hv hK hx
    (σ := fun k ↦ k + 1) (fun _ _ hab ↦ Nat.add_lt_add_right hab 1) (fun _ ↦ Nat.succ_pos _)
  exact ⟨fun k ↦ τ k + 1, X, fun _ _ hab ↦ Nat.add_lt_add_right (hτ hab) 1,
    fun _ ↦ Nat.succ_pos _, hrest⟩

/-! ### Distributional derivative of `cumulDist` (Remark 3.11) -/

private lemma integral_cumulDist_mul_deriv_eq {μ : Measure ℝ} (hμ : IsCompactProbMeasure μ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) :
    ∫ ξ, cumulDist μ ξ * deriv φ ξ = - ∫ y, φ y ∂μ := by
  have : IsProbabilityMeasure μ := ((isCompactProbMeasure_iff μ).mp hμ).1
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hderiv_cont : Continuous (deriv φ) := hφ1.continuous_deriv le_rfl
  have hderiv_cs : HasCompactSupport (deriv φ) := hφ_cs.deriv
  have hderiv_int : Integrable (deriv φ) volume :=
    hderiv_cont.integrable_of_hasCompactSupport hderiv_cs
  obtain ⟨R₀, hR₀⟩ := hφ_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R₀ 0 + 1
  have hφ_zero_gt : ∀ x ≥ M, φ x = 0 := fun x hx ↦ by
    by_contra hne
    have hm := hR₀ (subset_tsupport φ (Function.mem_support.mpr hne))
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hm
    linarith [le_max_left R₀ 0, hm.2]
  have hderiv_zero_gt : ∀ x > M, deriv φ x = 0 := fun x hx ↦ by
    have hev : φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact hφ_zero_gt y (le_of_lt hy)
    exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).deriv
  let H : ℝ × ℝ → ℝ := fun p ↦ (if p.1 ≤ p.2 then (1 : ℝ) else 0) * deriv φ p.2
  have hH_meas : Measurable H :=
    (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      measurable_const measurable_zero).mul (hderiv_cont.measurable.comp measurable_snd)
  have hH_int : Integrable H (μ.prod volume) := by
    refine (hderiv_int.abs.comp_snd μ).mono' hH_meas.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [H]; split_ifs <;> simp [Real.norm_eq_abs]
  have lhs_eq : ∫ ξ, cumulDist μ ξ * deriv φ ξ = ∫ p, H p ∂(μ.prod volume) := by
    rw [integral_prod_symm H hH_int]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [H]
    rw [integral_mul_const]
    congr 1
    rw [cumulDist_eq_measureReal_Iic,
      show (fun x : ℝ ↦ if x ≤ ξ then (1 : ℝ) else 0) = indicator (Iic ξ) (fun _ ↦ (1 : ℝ)) from
        funext fun x ↦ by simp [Set.indicator_apply],
      integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
  rw [lhs_eq, integral_prod H hH_int, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [H, Pi.neg_apply]
  have hind : (fun ξ : ℝ ↦ (if y ≤ ξ then (1 : ℝ) else 0) * deriv φ ξ) =
      indicator (Ici y) (deriv φ) := by
    ext ξ; by_cases h : y ≤ ξ
    · have hm : ξ ∈ Ici y := h; rw [ite_eq_left h, indicator_of_mem hm, one_mul]
    · have hm : ξ ∉ Ici y := h; rw [ite_eq_right h, indicator_of_notMem hm, zero_mul]
  rw [hind, integral_indicator measurableSet_Ici]
  let B : ℝ := max y M
  have hyB : y ≤ B := le_max_left y M
  have hMB : M ≤ B := le_max_right y M
  have hsplit : Ici y = Icc y B ∪ Ioi B := by
    ext ξ; simp only [mem_Ici, mem_union, mem_Icc, mem_Ioi]
    exact ⟨fun h ↦ (le_or_gt ξ B).imp (fun hB ↦ ⟨h, hB⟩) id,
      fun h ↦ h.elim And.left fun hgt ↦ hyB.trans hgt.le⟩
  have hdisj : Disjoint (Icc y B) (Ioi B) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
    hderiv_int.integrableOn hderiv_int.integrableOn]
  have h0 : ∫ ξ in Ioi B, deriv φ ξ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ ↦ hderiv_zero_gt ξ (hMB.trans_lt hξ)
  rw [h0, add_zero, ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hyB]
  have hd_at : ∀ x ∈ uIcc y B, HasDerivAt φ (deriv φ x) x := fun x _ ↦
    (hφ1.differentiable one_ne_zero x).hasDerivAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_at hderiv_int.intervalIntegrable,
    hφ_zero_gt B hMB, zero_sub]

/-- Any locally integrable function $F : \mathbb{R} \to \mathbb{R}$ whose distributional derivative
is $\mu \in \mathcal{P}_c(\mathbb{R})$ agrees almost everywhere with `cumulDist μ` up to an additive
constant. -/
theorem exists_const_ae_eq_sub_cumulDist_of_distributional_deriv {μ : Measure ℝ}
    (hμ : IsCompactProbMeasure μ) {F : ℝ → ℝ} (hF_loc : LocallyIntegrable F volume)
    (hdist : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ ξ, F ξ * deriv φ ξ = - ∫ y, φ y ∂μ) :
    ∃ c : ℝ, F =ᵐ[volume] fun ξ ↦ cumulDist μ ξ + c := by
  have : IsProbabilityMeasure μ := ((isCompactProbMeasure_iff μ).mp hμ).1
  have hcdf_meas : Measurable (cumulDist μ) := by
    rw [show cumulDist μ = ProbabilityTheory.cdf μ from funext (cumulDist_apply μ)]
    exact (cdf μ).mono.measurable
  have hcdf_loc : LocallyIntegrable (cumulDist μ) volume :=
    (memLp_top_of_bound hcdf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, cumulDist_apply, abs_of_nonneg (cdf_nonneg μ ξ)]
      exact cdf_le_one μ ξ)).locallyIntegrable le_top
  let g : ℝ → ℝ := fun ξ ↦ F ξ - cumulDist μ ξ
  have hg_loc : LocallyIntegrable g volume := hF_loc.sub hcdf_loc
  let b₀ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ψ₀ : ℝ → ℝ := b₀.normed volume
  have hψ₀_smooth : ContDiff ℝ ∞ ψ₀ := b₀.contDiff_normed
  have hψ₀_cs : HasCompactSupport ψ₀ := b₀.hasCompactSupport_normed
  have hψ₀_int1 : ∫ x, ψ₀ x = 1 := b₀.integral_normed
  have hψ₀g_int : Integrable (fun x ↦ ψ₀ x * g x) volume :=
    hg_loc.integrable_smul_left_of_hasCompactSupport hψ₀_smooth.continuous hψ₀_cs
  let c : ℝ := ∫ x, ψ₀ x * g x
  have hgc_loc : LocallyIntegrable (fun ξ ↦ g ξ - c) volume :=
    hg_loc.sub (locallyIntegrable_const c)
  have hvanish : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ ξ, η ξ • (g ξ - c) = 0 := fun η hη hη_cs ↦ by
    let κ : ℝ → ℝ := fun x ↦ η x - (∫ z, η z) * ψ₀ x
    have hκ_smooth : ContDiff ℝ ∞ κ := hη.sub (contDiff_const.mul hψ₀_smooth)
    have hκ_cs : HasCompactSupport κ := hη_cs.sub (hψ₀_cs.mul_left)
    have hη_int : Integrable η volume := hη.continuous.integrable_of_hasCompactSupport hη_cs
    have hψ₀_int : Integrable ψ₀ volume := b₀.integrable_normed
    have hκ_int : Integrable κ volume := hη_int.sub (hψ₀_int.const_mul _)
    have hκ_zero : ∫ x, κ x = 0 := by
      dsimp only [κ]
      rw [integral_sub hη_int (hψ₀_int.const_mul _), integral_const_mul, hψ₀_int1, mul_one,
        sub_self]
    obtain ⟨R₁, hR₁⟩ := hκ_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
    let M : ℝ := max R₁ 0 + 1
    have hM1 : 1 ≤ M := by dsimp [M]; linarith [le_max_right R₁ 0]
    have hκ_out : ∀ x, |x| ≥ M → κ x = 0 := fun x hx ↦ by
      by_contra hne
      have hm := hR₁ (subset_tsupport κ (Function.mem_support.mpr hne))
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
      linarith [le_max_left R₁ 0]
    let Φ : ℝ → ℝ := fun x ↦ ∫ t in (-M - 1)..x, κ t
    have hΦ_deriv_at : ∀ x : ℝ, HasDerivAt Φ (κ x) x := fun x ↦
      intervalIntegral.integral_hasDerivAt_right (hκ_int.intervalIntegrable)
        (hκ_smooth.continuous.stronglyMeasurableAtFilter _ _)
        (hκ_smooth.continuous.continuousAt)
    have hΦ_diff : Differentiable ℝ Φ := fun x ↦ (hΦ_deriv_at x).differentiableAt
    have hΦ_deriv : deriv Φ = κ := funext fun x ↦ (hΦ_deriv_at x).deriv
    have hΦ_smooth : ContDiff ℝ ∞ Φ :=
      contDiff_infty.mpr fun n ↦ ((contDiff_succ_iff_deriv (n := (n : ℕ∞))).mpr
        ⟨hΦ_diff, by simp, hΦ_deriv ▸ hκ_smooth.of_le (by simp)⟩).of_le le_self_add
    have hΦ_cs : HasCompactSupport Φ := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M))
        fun x hx ↦ by_contra fun hni ↦ hx ?_
      rw [mem_Icc, not_and_or, not_le, not_le] at hni
      dsimp only [Φ]
      rcases hni with hlt | hgt
      · by_cases hxa : x ≤ -M - 1
        · rw [intervalIntegral.integral_of_ge hxa]
          have hz : ∫ t in Ioc x (-M - 1), κ t = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hκ_out t (by
              have ht_neg : t < 0 := by linarith [ht.2, hM1]
              rw [abs_of_neg ht_neg]; linarith [ht.2])
          rw [hz, neg_zero]
        · rw [intervalIntegral.integral_of_le (le_of_not_ge hxa)]
          exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hκ_out t (by
            have ht_neg : t < 0 := by linarith [ht.2, hlt, hM1]
            rw [abs_of_neg ht_neg]; linarith [ht.2, hlt])
      · have hle_a : -M - 1 ≤ x := by linarith
        have hcompl : ∫ t, κ t = ∫ t in Ioc (-M - 1) x, κ t := by
          rw [← setIntegral_univ]
          have huniv : (univ : Set ℝ) = Iic (-M - 1) ∪ (Ioc (-M - 1) x ∪ Ioi x) := by
            ext t; simp only [mem_univ, mem_union, mem_Iic, mem_Ioc, mem_Ioi, true_iff]
            rcases le_or_gt t (-M - 1) with h1 | h1
            · exact Or.inl h1
            · exact Or.inr ((le_or_gt t x).imp (fun h2 ↦ ⟨h1, h2⟩) id)
          have hd1 : Disjoint (Iic (-M - 1)) (Ioc (-M - 1) x ∪ Ioi x) :=
            Set.disjoint_left.mpr fun _ ha hb ↦
              hb.elim (fun h ↦ not_lt_of_ge ha h.1) (fun h ↦ not_lt_of_ge (ha.trans hle_a) h)
          have hd2 : Disjoint (Ioc (-M - 1) x) (Ioi x) :=
            Set.disjoint_left.mpr fun _ ha hb ↦ not_lt_of_ge ha.2 hb
          rw [huniv, setIntegral_union hd1 (measurableSet_Ioc.union measurableSet_Ioi)
              hκ_int.integrableOn hκ_int.integrableOn,
            setIntegral_union hd2 measurableSet_Ioi hκ_int.integrableOn hκ_int.integrableOn]
          have hz1 : ∫ t in Iic (-M - 1), κ t = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hκ_out t (by
              have ht_le : t ≤ -M - 1 := ht
              have ht_neg : t < 0 := by linarith
              rw [abs_of_neg ht_neg]; linarith)
          have hz2 : ∫ t in Ioi x, κ t = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hκ_out t (by
              have ht_gt : x < t := ht
              have ht_pos : 0 < t := by linarith
              rw [abs_of_pos ht_pos]; linarith)
          rw [hz1, hz2, zero_add, add_zero]
        rw [intervalIntegral.integral_of_le hle_a, ← hcompl, hκ_zero]
    have hFΦ_int : Integrable (fun ξ ↦ F ξ * deriv Φ ξ) volume := by
      have h := hF_loc.integrable_smul_left_of_hasCompactSupport
        (hΦ_deriv ▸ hκ_smooth.continuous) (hΦ_deriv ▸ hκ_cs)
      simpa [smul_eq_mul, mul_comm] using h
    have hCΦ_int : Integrable (fun ξ ↦ cumulDist μ ξ * deriv Φ ξ) volume := by
      have h := hcdf_loc.integrable_smul_left_of_hasCompactSupport
        (hΦ_deriv ▸ hκ_smooth.continuous) (hΦ_deriv ▸ hκ_cs)
      simpa [smul_eq_mul, mul_comm] using h
    have hgκ_zero : ∫ ξ, g ξ * κ ξ = 0 := by
      rw [← hΦ_deriv, show (fun ξ ↦ g ξ * deriv Φ ξ) =
          fun ξ ↦ F ξ * deriv Φ ξ - cumulDist μ ξ * deriv Φ ξ from funext fun _ ↦ sub_mul _ _ _,
        integral_sub hFΦ_int hCΦ_int, hdist Φ hΦ_smooth hΦ_cs,
        integral_cumulDist_mul_deriv_eq hμ hΦ_smooth hΦ_cs, sub_self]
    have hgc_κ : ∫ ξ, (g ξ - c) * κ ξ = 0 := by
      have h_sub : (fun ξ ↦ (g ξ - c) * κ ξ) = fun ξ ↦ g ξ * κ ξ - c * κ ξ :=
        funext fun _ ↦ sub_mul _ _ _
      have hgκ_int : Integrable (fun ξ ↦ g ξ * κ ξ) volume :=
        (hFΦ_int.sub hCΦ_int).congr (Eventually.of_forall fun ξ ↦ by
          dsimp only [Pi.sub_apply, g]; rw [hΦ_deriv, sub_mul])
      rw [h_sub, integral_sub hgκ_int (hκ_int.const_mul c), hgκ_zero, integral_const_mul,
        hκ_zero, mul_zero, sub_zero]
    have hi_η : Integrable (fun ξ ↦ (g ξ - c) * η ξ) volume := by
      simpa [smul_eq_mul, mul_comm] using
        hgc_loc.integrable_smul_left_of_hasCompactSupport hη.continuous hη_cs
    have hi_ψ : Integrable (fun ξ ↦ (g ξ - c) * ψ₀ ξ) volume := by
      simpa [smul_eq_mul, mul_comm] using
        hgc_loc.integrable_smul_left_of_hasCompactSupport hψ₀_smooth.continuous hψ₀_cs
    have hψ_gc : ∫ ξ, (g ξ - c) * ψ₀ ξ = 0 := by
      have heq_p : (fun ξ ↦ (g ξ - c) * ψ₀ ξ) = fun ξ ↦ ψ₀ ξ * g ξ - c * ψ₀ ξ :=
        funext fun _ ↦ by ring
      rw [heq_p, integral_sub hψ₀g_int (hψ₀_int.const_mul c), integral_const_mul, hψ₀_int1,
        mul_one]
      exact sub_self c
    have hsplit_κ : (fun ξ ↦ (g ξ - c) * κ ξ) =
        fun ξ ↦ (g ξ - c) * η ξ - (∫ z, η z) * ((g ξ - c) * ψ₀ ξ) :=
      funext fun ξ ↦ by dsimp only [κ]; ring
    rw [hsplit_κ, integral_sub hi_η (hi_ψ.const_mul _), integral_const_mul, hψ_gc, mul_zero,
      sub_zero] at hgc_κ
    simpa [smul_eq_mul, mul_comm] using hgc_κ
  have hae0 := ae_eq_zero_of_integral_contDiff_smul_eq_zero hgc_loc hvanish
  refine ⟨c, hae0.mono fun ξ hξ ↦ ?_⟩
  dsimp only [g] at hξ
  linarith

/-- Remark 3.11: if $F : \mathbb{R} \to \mathbb{R}$ is locally integrable,
takes values in $[0, 1]$ almost everywhere, and has distributional derivative
$\mu \in \mathcal{P}_c(\mathbb{R})$, then $F = F_\mu$ almost everywhere on $\mathbb{R}$. -/
theorem cumulDist_ae_eq_of_distributional_deriv {μ : Measure ℝ}
    (hμ : IsCompactProbMeasure μ) {F : ℝ → ℝ} (hF_loc : LocallyIntegrable F volume)
    (hF_bds : ∀ᵐ ξ ∂volume, F ξ ∈ Icc (0 : ℝ) 1)
    (hdist : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ ξ, F ξ * deriv φ ξ = - ∫ y, φ y ∂μ) :
    F =ᵐ[volume] cumulDist μ := by
  obtain ⟨c, hc_ae⟩ := exists_const_ae_eq_sub_cumulDist_of_distributional_deriv hμ hF_loc hdist
  obtain ⟨a_μ, b_μ, _, hμ0, hμ1⟩ := hμ.exists_cumulDist_eq_zero_and_one
  have hcomb : ∀ᵐ ξ ∂volume, F ξ ∈ Icc (0 : ℝ) 1 ∧ F ξ = cumulDist μ ξ + c := hF_bds.and hc_ae
  have hex_left : (Ioo (a_μ - 2) (a_μ - 1) ∩
      {ξ : ℝ | F ξ ∈ Icc (0 : ℝ) 1 ∧ F ξ = cumulDist μ ξ + c}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hpos : 0 < volume (Ioo (a_μ - 2) (a_μ - 1)) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    have hnull : volume (Ioo (a_μ - 2) (a_μ - 1)) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (mem_ae_iff.mp hcomb)
      intro hxs; exact Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hx, hxs⟩
    exact hpos.ne' hnull
  have hex_right : (Ioo (b_μ + 1) (b_μ + 2) ∩
      {ξ : ℝ | F ξ ∈ Icc (0 : ℝ) 1 ∧ F ξ = cumulDist μ ξ + c}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hpos : 0 < volume (Ioo (b_μ + 1) (b_μ + 2)) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    have hnull : volume (Ioo (b_μ + 1) (b_μ + 2)) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (mem_ae_iff.mp hcomb)
      intro hxs; exact Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hx, hxs⟩
    exact hpos.ne' hnull
  obtain ⟨ξ₁, hξ₁_oo, hξ₁_p⟩ := hex_left
  obtain ⟨ξ₂, hξ₂_oo, hξ₂_p⟩ := hex_right
  change F ξ₁ ∈ Icc (0 : ℝ) 1 ∧ F ξ₁ = cumulDist μ ξ₁ + c at hξ₁_p
  change F ξ₂ ∈ Icc (0 : ℝ) 1 ∧ F ξ₂ = cumulDist μ ξ₂ + c at hξ₂_p
  have h0_1 : cumulDist μ ξ₁ = 0 := hμ0 ξ₁ (by linarith [hξ₁_oo.2])
  have h1_2 : cumulDist μ ξ₂ = 1 := hμ1 ξ₂ (by linarith [hξ₂_oo.1])
  have hc_zero : c = 0 := by linarith [hξ₁_p.1.1, hξ₁_p.2, h0_1, hξ₂_p.1.2, hξ₂_p.2, h1_2]
  exact hc_ae.mono fun ξ hξ ↦ by dsimp only at hξ; linarith [hc_zero]

/-! ### Weak-star $L^\infty([0, +\infty) \times [0, 1])$ compactness of $\rho^{L,N}$ (Lem. 3.12) -/

/-- Weak-star convergence in $L^\infty([0, +\infty) \times [0, 1])$ of a sequence of space-time
functions $(u_n)$ to $u_{\mathrm{lim}}$ (Lemma 3.12). -/
def TendstoWeakStarLagrangian (u : ℕ → ℝ → ℝ → ℝ) (uLim : ℝ → ℝ → ℝ) : Prop :=
  (∀ᶠ n in atTop, MemLp (fun p : ℝ × ℝ ↦ u n p.1 p.2) ∞
    (volume.restrict (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))) ∧
    MemLp (fun p : ℝ × ℝ ↦ uLim p.1 p.2) ∞
      (volume.restrict (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)) ∧
    ∀ φ : ℝ × ℝ → ℝ, IntegrableOn φ (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) volume →
      Tendsto (fun n ↦ ∫ p in Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1, φ p * u n p.1 p.2)
        atTop (𝓝 (∫ p in Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1, φ p * uLim p.1 p.2))

lemma tendstoWeakStarLagrangian_def (u : ℕ → ℝ → ℝ → ℝ) (uLim : ℝ → ℝ → ℝ) :
    TendstoWeakStarLagrangian u uLim =
      ((∀ᶠ n in atTop, MemLp (fun p : ℝ × ℝ ↦ u n p.1 p.2) ∞
        (volume.restrict (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))) ∧
        MemLp (fun p : ℝ × ℝ ↦ uLim p.1 p.2) ∞
          (volume.restrict (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)) ∧
        ∀ φ : ℝ × ℝ → ℝ, IntegrableOn φ (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) volume →
          Tendsto (fun n ↦ ∫ p in Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1, φ p * u n p.1 p.2)
            atTop (𝓝 (∫ p in Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1, φ p * uLim p.1 p.2))) := by rfl

@[simp, grind =]
lemma tendstoWeakStarLagrangian_iff (u : ℕ → ℝ → ℝ → ℝ) (uLim : ℝ → ℝ → ℝ) :
    TendstoWeakStarLagrangian u uLim ↔
      (∀ᶠ n in atTop, MemLp (fun p : ℝ × ℝ ↦ u n p.1 p.2) ∞
        (volume.restrict (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))) ∧
        MemLp (fun p : ℝ × ℝ ↦ uLim p.1 p.2) ∞
          (volume.restrict (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)) ∧
        ∀ φ : ℝ × ℝ → ℝ, IntegrableOn φ (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) volume →
          Tendsto (fun n ↦ ∫ p in Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1, φ p * u n p.1 p.2)
            atTop (𝓝 (∫ p in Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1, φ p * uLim p.1 p.2)) := by rfl

private lemma measurable_if_lagrangianDensity {v : ℝ → ℝ}
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    (N : ℕ) (hN : 0 < N) :
    Measurable (fun p : ℝ × ℝ ↦
      if 0 ≤ p.1 then lagrangianDensity N (x N) p.1 p.2 else 0) := by
  have hcoord : ∀ i : Fin (N + 1), Continuous (fun p : ℝ × ℝ ↦ x N (max 0 p.1) i) := fun i ↦
    ((hx N hN).continuousOn_coord i).comp_continuous (continuous_const.max continuous_fst)
      fun p ↦ le_max_left 0 p.1
  let expr : ℝ × ℝ → ℝ := fun p ↦
    ∑ j : Fin N, indicator (Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N))
      (fun _ ↦ ((1 : ℝ) / N) / (x N (max 0 p.1) j.succ - x N (max 0 p.1) j.castSucc)) p.2
  have hexpr_m : Measurable expr := by
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have hset : MeasurableSet {p : ℝ × ℝ |
        p.2 ∈ Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N)} := measurable_snd measurableSet_Ico
    have heq_j : (fun p : ℝ × ℝ ↦ indicator (Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N))
          (fun _ ↦ ((1 : ℝ) / N) / (x N (max 0 p.1) j.succ - x N (max 0 p.1) j.castSucc)) p.2) =
        fun p : ℝ × ℝ ↦ if p.2 ∈ Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N) then
          ((1 : ℝ) / N) / (x N (max 0 p.1) j.succ - x N (max 0 p.1) j.castSucc) else 0 := by
      ext p; simp [Set.indicator_apply]
    rw [heq_j]
    exact Measurable.ite hset
      (measurable_const.div ((hcoord j.succ).measurable.sub (hcoord j.castSucc).measurable))
      measurable_zero
  have heq : (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then lagrangianDensity N (x N) p.1 p.2 else 0) =
      fun p : ℝ × ℝ ↦ if p.1 ∈ Ici (0 : ℝ) then expr p else 0 := by
    ext p; by_cases hp : 0 ≤ p.1
    · have hp' : p.1 ∈ Ici (0 : ℝ) := hp
      rw [ite_eq_left hp, ite_eq_left hp', lagrangianDensity_apply]
      dsimp only [expr]; rw [max_eq_right hp]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [discreteDensity_apply]
    · have hp' : p.1 ∉ Ici (0 : ℝ) := hp
      rw [ite_eq_right hp, ite_eq_right hp']
  rw [heq]
  exact Measurable.ite (measurable_fst measurableSet_Ici) hexpr_m measurable_zero

/-- Subsequence weak-star $L^\infty([0, +\infty) \times [0, 1])$ compactness of `lagrangianDensity`
along an arbitrary strictly increasing positive index sequence $\sigma$
(Lemma 3.12). -/
theorem exists_subsubseq_tendstoWeakStar_lagrangianDensity {v : ℝ → ℝ}
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {σ : ℕ → ℕ} (hσ_mono : StrictMono σ) (hσ_pos : ∀ k, 0 < σ k) :
    ∃ (τ : ℕ → ℕ) (ρL : ℝ → ℝ → ℝ),
      StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      Measurable (fun p : ℝ × ℝ ↦ ρL p.1 p.2) ∧
      (∀ t z, ρL t z ∈ Icc (0 : ℝ) 1) ∧
      TendstoWeakStarLagrangian
        (fun k t z ↦ lagrangianDensity (σ (τ k)) (x (σ (τ k))) t z) ρL := by
  let Ω : Set (ℝ × ℝ) := Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1
  have hΩ_meas : MeasurableSet Ω := measurableSet_Ici.prod measurableSet_Icc
  let μ : Measure (ℝ × ℝ) := volume.restrict Ω
  let w : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-p.1 / 2)
  have hw_cont : Continuous w := Real.continuous_exp.comp (continuous_fst.neg.div_const 2)
  have hw_lp : MemLp w 2 μ := by
    refine (memLp_two_iff_integrable_sq hw_cont.aestronglyMeasurable).mpr ?_
    have hexp_t : Integrable (fun t : ℝ ↦ Real.exp (-t)) (volume.restrict (Ici (0 : ℝ))) :=
      (integrableOn_exp_neg_Ioi 0).congr_set_ae Ioi_ae_eq_Ici.symm
    have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; simp [Real.volume_Icc]⟩
    have hprod := hexp_t.comp_fst (volume.restrict (Icc (0 : ℝ) 1))
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod
    refine hprod.congr (Eventually.of_forall fun p ↦ ?_)
    dsimp only [w]
    rw [sq, ← Real.exp_add]
    congr 1; ring
  let u : ℕ → ℝ × ℝ → ℝ := fun k p ↦
    if 0 ≤ p.1 then lagrangianDensity (σ k) (x (σ k)) p.1 p.2 else 0
  have hu_meas : ∀ k, Measurable (u k) := fun k ↦
    measurable_if_lagrangianDensity hx (σ k) (hσ_pos k)
  have hu_bd : ∀ k p, u k p ∈ Icc (0 : ℝ) 1 := fun k p ↦ by
    dsimp only [u]; split_ifs with hp
    · exact ⟨lagrangianDensity_nonneg (hσ_pos k) ((hx (σ k) (hσ_pos k)).strictMono hp) p.2,
        lagrangianDensity_le_one (hσ_pos k)
          ((isInitialVehicleConfig_iff _ _).mpr ((hx (σ k) (hσ_pos k)).gap_ge hp)) p.2⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hv_lp : ∀ k, MemLp (fun p ↦ w p * u k p) 2 μ := fun k ↦
    hw_lp.of_le_mul ((hw_cont.measurable.mul (hu_meas k)).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le,
          abs_of_nonneg (hu_bd k p).1, one_mul]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (hu_bd k p).2)
  let V : ℕ → Lp ℝ 2 μ := fun k ↦ (hv_lp k).toLp _
  let R : ℝ := ‖hw_lp.toLp w‖
  have hV_norm : ∀ k, ‖V k‖ ≤ R := fun k ↦ by
    dsimp only [V, R]
    rw [Lp.norm_toLp, Lp.norm_toLp]
    refine ENNReal.toReal_mono hw_lp.eLpNorm_lt_top.ne (eLpNorm_mono_ae
      ((hw_cont.measurable.mul (hu_meas k)).aestronglyMeasurable) (Eventually.of_forall fun p ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg (hu_bd k p).1]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (hu_bd k p).2
  let seqW : ℕ → WeakDual ℝ (Lp ℝ 2 μ) := fun k ↦
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) (V k))
  have hmem_ball : ∀ k,
      seqW k ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 2 μ)) R :=
    fun k ↦ by
      rw [mem_preimage, Metric.mem_closedBall, dist_zero_right]
      change ‖InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) (V k)‖ ≤ R
      rw [LinearIsometryEquiv.norm_map]
      exact hV_norm k
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  obtain ⟨Λ, _, τ, hτ_mono, hτ_lim⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 2 μ) 0 R) hmem_ball
  let vLim : Lp ℝ 2 μ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm Λ.toStrongDual
  have hL2_conv : ∀ ψ : Lp ℝ 2 μ,
      Tendsto (fun k ↦ ∫ p, ψ p * (w p * u (τ k) p) ∂μ) atTop (𝓝 (∫ p, ψ p * vLim p ∂μ)) :=
    fun ψ ↦ by
      have heval := ((WeakDual.eval_continuous ψ).tendsto Λ).comp hτ_lim
      have hlhs : ∀ k, (seqW (τ k)) ψ = ∫ p, ψ p * (w p * u (τ k) p) ∂μ := fun k ↦ by
        change InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) (V (τ k)) ψ = _
        rw [InnerProductSpace.toDual_apply_apply, L2.inner_def]
        refine integral_congr_ae (((hv_lp (τ k)).coeFn_toLp).mono fun p hp ↦ ?_)
        change ψ p * (V (τ k)) p = _
        rw [hp]
      have hrhs : Λ ψ = ∫ p, ψ p * vLim p ∂μ := by
        have hsym : ⟪vLim, ψ⟫_ℝ = Λ.toStrongDual ψ := InnerProductSpace.toDual_symm_apply
        rw [L2.inner_def] at hsym
        exact hsym.symm
      simpa only [Function.comp_def, hlhs, hrhs] using heval
  have hvLim_meas : Measurable vLim := (Lp.stronglyMeasurable vLim).measurable
  let rawRho : ℝ × ℝ → ℝ := fun p ↦ max 0 (min 1 (Real.exp (p.1 / 2) * vLim p))
  have hraw_meas : Measurable rawRho :=
    measurable_const.max (measurable_const.min
      ((Real.continuous_exp.comp (continuous_fst.div_const 2)).measurable.mul hvLim_meas))
  let ρL : ℝ → ℝ → ℝ := fun t z ↦ if (t, z) ∈ Ω then rawRho (t, z) else 0
  have hρL_meas : Measurable (fun p : ℝ × ℝ ↦ ρL p.1 p.2) :=
    Measurable.ite hΩ_meas hraw_meas measurable_zero
  have hρL_bds : ∀ t z, ρL t z ∈ Icc (0 : ℝ) 1 := fun t z ↦ by
    dsimp only [ρL, rawRho]
    split_ifs
    · exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hvLim_nonneg : ∀ᵐ p ∂μ, 0 ≤ vLim p := by
    let ψ_neg_fn : ℝ × ℝ → ℝ := fun p ↦ min (vLim p) 0
    have hψ_lp : MemLp ψ_neg_fn 2 μ :=
      (Lp.memLp vLim).of_le_mul (hvLim_meas.min measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          dsimp only [ψ_neg_fn]; rcases le_total (vLim p) 0 with h | h
          · rw [min_eq_left h, one_mul]
          · rw [min_eq_right h, norm_zero, one_mul]; exact norm_nonneg _)
    let ψ_neg : Lp ℝ 2 μ := hψ_lp.toLp ψ_neg_fn
    have hconv_neg := hL2_conv ψ_neg
    have hnonpos_k : ∀ k, ∫ p, ψ_neg p * (w p * u (τ k) p) ∂μ ≤ 0 := fun k ↦ by
      refine integral_nonpos_of_ae (hψ_lp.coeFn_toLp.mono fun p hp ↦ ?_)
      dsimp only [ψ_neg, Pi.zero_apply]; rw [hp]; dsimp only [ψ_neg_fn]
      exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ 0)
        (mul_nonneg (Real.exp_pos _).le (hu_bd (τ k) p).1)
    have hlim_le : ∫ p, ψ_neg p * vLim p ∂μ ≤ 0 := le_of_tendsto' hconv_neg hnonpos_k
    have hsq_eq : (fun p ↦ ψ_neg p * vLim p) =ᵐ[μ] fun p ↦ (ψ_neg_fn p) ^ 2 := by
      filter_upwards [hψ_lp.coeFn_toLp] with p hp
      rw [hp]; dsimp only [ψ_neg_fn]
      rcases le_total (vLim p) 0 with h | h
      · rw [min_eq_left h, sq]
      · rw [min_eq_right h]; ring
    have hint_sq : Integrable (fun p ↦ (ψ_neg_fn p) ^ 2) μ :=
      (memLp_two_iff_integrable_sq (hvLim_meas.min measurable_const).aestronglyMeasurable).mp hψ_lp
    have hsq_le : ∫ p, (ψ_neg_fn p) ^ 2 ∂μ ≤ 0 := by
      rwa [integral_congr_ae hsq_eq] at hlim_le
    have hsq_zero : ∫ p, (ψ_neg_fn p) ^ 2 ∂μ = 0 :=
      le_antisymm hsq_le (integral_nonneg fun _ ↦ sq_nonneg _)
    have hae_zero := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hsq_zero
    filter_upwards [hae_zero] with p hp
    have hmin0 : min (vLim p) 0 = 0 := sq_eq_zero_iff.mp hp
    by_contra hlt
    have : min (vLim p) 0 = vLim p := min_eq_left (le_of_not_ge hlt)
    linarith
  have hvLim_le_w : ∀ᵐ p ∂μ, vLim p ≤ w p := by
    let ψ_pos_fn : ℝ × ℝ → ℝ := fun p ↦ max (vLim p - w p) 0
    have hdiff_lp : MemLp (fun p ↦ vLim p - w p) 2 μ := (Lp.memLp vLim).sub hw_lp
    have hψ_lp : MemLp ψ_pos_fn 2 μ :=
      hdiff_lp.of_le_mul ((hvLim_meas.sub hw_cont.measurable).max
        measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          dsimp only [ψ_pos_fn]; rcases le_total 0 (vLim p - w p) with h | h
          · rw [max_eq_left h, one_mul]
          · rw [max_eq_right h, norm_zero, one_mul]; exact norm_nonneg _)
    let ψ_pos : Lp ℝ 2 μ := hψ_lp.toLp ψ_pos_fn
    have hconv_pos := (hL2_conv ψ_pos).sub
      (tendsto_const_nhds (x := ∫ p, ψ_pos p * w p ∂μ))
    have h_int_w : Integrable (fun p ↦ ψ_pos p * w p) μ := by
      simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial] using
        L2.integrable_inner (𝕜 := ℝ) (hw_lp.toLp w) ψ_pos |>.congr
          (hw_lp.coeFn_toLp.mono fun p hp ↦ by
            change ψ_pos p * _ = _; rw [hp, star_trivial])
    have hnonpos_k : ∀ k,
        (∫ p, ψ_pos p * (w p * u (τ k) p) ∂μ) - ∫ p, ψ_pos p * w p ∂μ ≤ 0 := fun k ↦ by
      have h_int_uk : Integrable (fun p ↦ ψ_pos p * (w p * u (τ k) p)) μ := by
        simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial] using
          L2.integrable_inner (𝕜 := ℝ) (V (τ k)) ψ_pos |>.congr
            ((hv_lp (τ k)).coeFn_toLp.mono fun p hp ↦ by
              change ψ_pos p * _ = _; rw [hp, star_trivial])
      rw [← integral_sub h_int_uk h_int_w]
      refine integral_nonpos_of_ae (hψ_lp.coeFn_toLp.mono fun p hp ↦ ?_)
      dsimp only [Pi.sub_apply, ψ_pos, Pi.zero_apply]; rw [hp]; dsimp only [ψ_pos_fn]
      have h1 : w p * u (τ k) p - w p ≤ 0 := by
        nlinarith [(Real.exp_pos (-p.1 / 2)).le, (hu_bd (τ k) p).2]
      rw [← mul_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ 0) h1
    have hlim_le : (∫ p, ψ_pos p * vLim p ∂μ) - ∫ p, ψ_pos p * w p ∂μ ≤ 0 :=
      le_of_tendsto' hconv_pos hnonpos_k
    have h_int_v : Integrable (fun p ↦ ψ_pos p * vLim p) μ := by
      simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial] using
        L2.integrable_inner (𝕜 := ℝ) vLim ψ_pos
    rw [← integral_sub h_int_v h_int_w] at hlim_le
    have hsq_eq : (fun p ↦ ψ_pos p * vLim p - ψ_pos p * w p) =ᵐ[μ]
        fun p ↦ (ψ_pos_fn p) ^ 2 := by
      filter_upwards [hψ_lp.coeFn_toLp] with p hp
      dsimp only [ψ_pos]; rw [← mul_sub, hp]; dsimp only [ψ_pos_fn]
      rcases le_total 0 (vLim p - w p) with h | h
      · rw [max_eq_left h, sq]
      · rw [max_eq_right h]; ring
    have hint_sq : Integrable (fun p ↦ (ψ_pos_fn p) ^ 2) μ :=
      (memLp_two_iff_integrable_sq ((hvLim_meas.sub hw_cont.measurable).max
        measurable_const).aestronglyMeasurable).mp hψ_lp
    have hsq_le : ∫ p, (ψ_pos_fn p) ^ 2 ∂μ ≤ 0 := by
      rwa [integral_congr_ae hsq_eq] at hlim_le
    have hsq_zero : ∫ p, (ψ_pos_fn p) ^ 2 ∂μ = 0 :=
      le_antisymm hsq_le (integral_nonneg fun _ ↦ sq_nonneg _)
    have hae_zero := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hsq_zero
    filter_upwards [hae_zero] with p hp
    have hmax0 : max (vLim p - w p) 0 = 0 := sq_eq_zero_iff.mp hp
    by_contra hgt
    have : max (vLim p - w p) 0 = vLim p - w p := max_eq_left (by linarith)
    linarith
  have hvLim_eq_w_ρL : vLim =ᵐ[μ] fun p ↦ w p * ρL p.1 p.2 := by
    filter_upwards [ae_restrict_mem hΩ_meas, hvLim_nonneg, hvLim_le_w] with p hpΩ h0 hle
    dsimp only [ρL, rawRho, w]
    rw [ite_eq_left hpΩ]
    have hprod_nn : 0 ≤ Real.exp (p.1 / 2) * vLim p := mul_nonneg (Real.exp_pos _).le h0
    have hexp_pos_neg : Real.exp (p.1 / 2) * Real.exp (-p.1 / 2) = 1 := by
      rw [← Real.exp_add, show p.1 / 2 + -p.1 / 2 = 0 by ring, Real.exp_zero]
    have hexp_neg_pos : Real.exp (-p.1 / 2) * Real.exp (p.1 / 2) = 1 := by
      rw [← Real.exp_add, show -p.1 / 2 + p.1 / 2 = 0 by ring, Real.exp_zero]
    have hprod_le1 : Real.exp (p.1 / 2) * vLim p ≤ 1 :=
      (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans_eq hexp_pos_neg
    rw [min_eq_right hprod_le1, max_eq_right hprod_nn, ← mul_assoc, hexp_neg_pos, one_mul]
  have hu_eq : ∀ (m : ℕ) (p : ℝ × ℝ), 0 ≤ p.1 →
      u m p = lagrangianDensity (σ m) (x (σ m)) p.1 p.2 := fun m p hp1 ↦ by
    dsimp only [u]; exact ite_eq_left hp1
  refine ⟨τ, ρL, hτ_mono, hσ_mono.comp hτ_mono, hρL_meas, hρL_bds, ?_⟩
  rw [tendstoWeakStarLagrangian_iff]
  refine ⟨Eventually.of_forall fun k ↦ ?_, ?_, fun φ hφ_int ↦ ?_⟩
  · refine memLp_top_of_bound ((hu_meas (τ k)).aestronglyMeasurable.restrict.congr
      ((ae_restrict_mem hΩ_meas).mono fun p hp ↦ hu_eq (τ k) p hp.1)) 1 ?_
    filter_upwards [ae_restrict_mem hΩ_meas] with p hp
    have hb := hu_bd (τ k) p; rw [hu_eq (τ k) p hp.1] at hb
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2
  · exact memLp_top_of_bound hρL_meas.aestronglyMeasurable.restrict 1
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hρL_bds p.1 p.2).1]; exact (hρL_bds p.1 p.2).2)
  · rw [Metric.tendsto_nhds]; intro ε hε
    let trunc : ℕ → ℝ × ℝ → ℝ := fun M p ↦
      indicator (Icc (0 : ℝ) M ×ˢ Icc (0 : ℝ) 1) (fun q ↦ max (-(M : ℝ)) (min M (φ q))) p
    have htrunc_aesm : ∀ M : ℕ, AEStronglyMeasurable (trunc M) μ := fun M ↦ by
      have hcl : Continuous (fun y : ℝ ↦ max (-(M : ℝ)) (min M y)) :=
        continuous_const.max (continuous_const.min continuous_id)
      exact (hcl.comp_aestronglyMeasurable hφ_int.aestronglyMeasurable).indicator
        (measurableSet_Icc.prod measurableSet_Icc)
    have htrunc_l1 : Tendsto (fun M : ℕ ↦ ∫ p, |φ p - trunc M p| ∂μ) atTop (𝓝 0) := by
      have hmeas_t : ∀ M, AEStronglyMeasurable (fun p ↦ |φ p - trunc M p|) μ := fun M ↦
        continuous_abs.comp_aestronglyMeasurable (hφ_int.aestronglyMeasurable.sub (htrunc_aesm M))
      have hbd_t : ∀ M, ∀ᵐ p ∂μ, ‖|φ p - trunc M p|‖ ≤ |φ p| := fun M ↦
        Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_abs]; dsimp only [trunc]
          by_cases hpM : p ∈ Icc (0 : ℝ) M ×ˢ Icc (0 : ℝ) 1
          · rw [indicator_of_mem hpM]
            rcases le_or_gt (φ p) (-(M : ℝ)) with h1 | h1
            · rw [min_eq_right (by linarith), max_eq_left h1,
                abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
            · rcases le_or_gt (φ p) (M : ℝ) with h2 | h2
              · rw [min_eq_right h2, max_eq_right h1.le, sub_self, abs_zero]
                exact abs_nonneg _
              · rw [min_eq_left h2.le, max_eq_right (by linarith),
                  abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [indicator_of_notMem hpM, sub_zero]
      have hlim_t : ∀ᵐ p ∂μ, Tendsto (fun M : ℕ ↦ |φ p - trunc M p|) atTop (𝓝 0) := by
        filter_upwards [ae_restrict_mem hΩ_meas] with p hpΩ
        obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max p.1 |φ p|)
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M₀, fun M hM ↦ ?_⟩)
        have hlt_M : max p.1 |φ p| < (M : ℝ) := hM₀.trans_le (by exact_mod_cast hM)
        have hpM : p ∈ Icc (0 : ℝ) M ×ˢ Icc (0 : ℝ) 1 :=
          ⟨⟨hpΩ.1, (le_max_left _ _).trans hlt_M.le⟩, hpΩ.2⟩
        have habs_le : |φ p| ≤ M := (le_max_right _ _).trans hlt_M.le
        dsimp only [trunc]; rw [indicator_of_mem hpM,
          min_eq_right (abs_le.mp habs_le).2, max_eq_right (abs_le.mp habs_le).1,
          sub_self, abs_zero]
      simpa using tendsto_integral_of_dominated_convergence (fun p ↦ |φ p|)
        hmeas_t hφ_int.abs hbd_t hlim_t
    obtain ⟨M, hM_dist⟩ := Metric.tendsto_atTop.mp htrunc_l1 (ε / 3) (by positivity)
    have hM_le : ∫ p, |φ p - trunc M p| ∂μ < ε / 3 := by
      have hd := hM_dist M le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hd
    let ψM_fn : ℝ × ℝ → ℝ := fun p ↦ trunc M p * Real.exp (p.1 / 2)
    have hψM_lp : MemLp ψM_fn 2 μ := by
      have hmeas_ψM : AEStronglyMeasurable ψM_fn μ :=
        (htrunc_aesm M).mul
          (Real.continuous_exp.comp (continuous_fst.div_const 2)).aestronglyMeasurable
      refine (hw_lp.of_le_mul (c := (M : ℝ) * Real.exp M) hmeas_ψM
        (Eventually.of_forall fun p ↦ ?_))
      dsimp only [ψM_fn, trunc, w]
      by_cases hpM : p ∈ Icc (0 : ℝ) M ×ˢ Icc (0 : ℝ) 1
      · rw [indicator_of_mem hpM, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), mul_assoc]
        refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (Nat.cast_nonneg M)
        · exact abs_le.mpr ⟨le_max_left _ _,
            max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩
        · rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [hpM.1.2])
      · rw [indicator_of_notMem hpM, zero_mul, norm_zero]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg M) (Real.exp_pos _).le) (norm_nonneg _)
    let ψM : Lp ℝ 2 μ := hψM_lp.toLp ψM_fn
    have hψM_lim := hL2_conv ψM
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hψM_lim (ε / 3) (by positivity)
    refine eventually_atTop.mpr ⟨K₀, fun k hk ↦ ?_⟩
    have hmid_lt := hK₀ k hk
    have hmid_lhs : ∫ p, ψM p * (w p * u (τ k) p) ∂μ =
        ∫ p, trunc M p * lagrangianDensity (σ (τ k)) (x (σ (τ k))) p.1 p.2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hΩ_meas, hψM_lp.coeFn_toLp] with p hpΩ hpψ
      dsimp only [ψM]
      rw [hpψ, hu_eq (τ k) p hpΩ.1]; dsimp only [ψM_fn, w]
      rw [mul_assoc (trunc M p), ← mul_assoc (Real.exp _), ← Real.exp_add,
        show p.1 / 2 + -p.1 / 2 = 0 by ring, Real.exp_zero, one_mul]
    have hmid_rhs : ∫ p, ψM p * vLim p ∂μ = ∫ p, trunc M p * ρL p.1 p.2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hψM_lp.coeFn_toLp, hvLim_eq_w_ρL] with p hpψ hpv
      dsimp only [ψM]
      rw [hpψ, hpv]; dsimp only [ψM_fn, w]
      rw [mul_assoc (trunc M p), ← mul_assoc (Real.exp _), ← Real.exp_add,
        show p.1 / 2 + -p.1 / 2 = 0 by ring, Real.exp_zero, one_mul]
    rw [hmid_lhs, hmid_rhs, Real.dist_eq] at hmid_lt
    have htrunc_int : Integrable (trunc M) μ := by
      have hd : Integrable (fun p ↦ φ p - trunc M p) μ :=
        hφ_int.abs.mono'
          (hφ_int.aestronglyMeasurable.sub (htrunc_aesm M))
          (Eventually.of_forall fun p ↦ by
            rw [Real.norm_eq_abs]; dsimp only [trunc]
            by_cases hpM : p ∈ Icc (0 : ℝ) M ×ˢ Icc (0 : ℝ) 1
            · rw [indicator_of_mem hpM]
              rcases le_or_gt (φ p) (-(M : ℝ)) with h1 | h1
              · rw [min_eq_right (by linarith), max_eq_left h1,
                  abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
              · rcases le_or_gt (φ p) (M : ℝ) with h2 | h2
                · rw [min_eq_right h2, max_eq_right h1.le, sub_self, abs_zero]
                  exact abs_nonneg _
                · rw [min_eq_left h2.le, max_eq_right (by linarith),
                    abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
            · rw [indicator_of_notMem hpM, sub_zero])
      have hφ_μ : Integrable φ μ := hφ_int
      exact (hφ_μ.sub hd).congr (Eventually.of_forall fun p ↦ sub_sub_cancel (φ p) (trunc M p))
    have hint_mul_μ : ∀ {f g : ℝ × ℝ → ℝ}, Integrable f μ → AEStronglyMeasurable g μ →
        (∀ᵐ p ∂μ, g p ∈ Icc (0 : ℝ) 1) → Integrable (fun p ↦ f p * g p) μ :=
      fun {f g} hf hg hgb ↦ hf.mono (hf.aestronglyMeasurable.mul hg)
        (hgb.mono fun p hp ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg hp.1]
          exact mul_le_of_le_one_right (abs_nonneg _) hp.2)
    have huk_aesm : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ lagrangianDensity (σ (τ k)) (x (σ (τ k))) p.1 p.2) μ :=
      (hu_meas (τ k)).aestronglyMeasurable.restrict.congr
        ((ae_restrict_mem hΩ_meas).mono fun p hp ↦ hu_eq (τ k) p hp.1)
    have huk_ae_b : ∀ᵐ p ∂μ, lagrangianDensity (σ (τ k)) (x (σ (τ k))) p.1 p.2 ∈ Icc (0 : ℝ) 1 :=
      (ae_restrict_mem hΩ_meas).mono fun p hp ↦ by
        have hb := hu_bd (τ k) p; rwa [hu_eq (τ k) p hp.1] at hb
    have hρL_aesm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ρL p.1 p.2) μ :=
      hρL_meas.aestronglyMeasurable.restrict
    have hρL_ae_b : ∀ᵐ p ∂μ, ρL p.1 p.2 ∈ Icc (0 : ℝ) 1 :=
      Eventually.of_forall fun p ↦ hρL_bds p.1 p.2
    have hi_φ_uk := hint_mul_μ hφ_int huk_aesm huk_ae_b
    have hi_t_uk := hint_mul_μ htrunc_int huk_aesm huk_ae_b
    have hi_φ_ρ := hint_mul_μ hφ_int hρL_aesm hρL_ae_b
    have hi_t_ρ := hint_mul_μ htrunc_int hρL_aesm hρL_ae_b
    have hi_diff : Integrable (fun p ↦ |φ p - trunc M p|) μ :=
      (hφ_int.sub htrunc_int).abs
    have herr1 : |(∫ p, φ p * lagrangianDensity (σ (τ k)) (x (σ (τ k))) p.1 p.2 ∂μ) -
        ∫ p, trunc M p * lagrangianDensity (σ (τ k)) (x (σ (τ k))) p.1 p.2 ∂μ| < ε / 3 := by
      rw [← integral_sub hi_φ_uk hi_t_uk]
      refine (abs_integral_le_integral_abs.trans ?_).trans_lt hM_le
      refine integral_mono_ae (hi_φ_uk.sub hi_t_uk).abs hi_diff
        (huk_ae_b.mono fun p hp ↦ ?_)
      dsimp only [Pi.sub_apply]; rw [← sub_mul, abs_mul, abs_of_nonneg hp.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hp.2
    have herr3 : |(∫ p, trunc M p * ρL p.1 p.2 ∂μ) - ∫ p, φ p * ρL p.1 p.2 ∂μ| < ε / 3 := by
      rw [← integral_sub hi_t_ρ hi_φ_ρ]
      refine (abs_integral_le_integral_abs.trans ?_).trans_lt hM_le
      refine integral_mono_ae (hi_t_ρ.sub hi_φ_ρ).abs hi_diff
        (hρL_ae_b.mono fun p hp ↦ ?_)
      dsimp only [Pi.sub_apply]; rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg hp.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hp.2
    rw [Real.dist_eq]
    have ht1 := abs_sub_le
      (∫ p, φ p * lagrangianDensity (σ (τ k)) (x (σ (τ k))) p.1 p.2 ∂μ)
      (∫ p, trunc M p * lagrangianDensity (σ (τ k)) (x (σ (τ k))) p.1 p.2 ∂μ)
      (∫ p, φ p * ρL p.1 p.2 ∂μ)
    have ht2 := abs_sub_le
      (∫ p, trunc M p * lagrangianDensity (σ (τ k)) (x (σ (τ k))) p.1 p.2 ∂μ)
      (∫ p, trunc M p * ρL p.1 p.2 ∂μ)
      (∫ p, φ p * ρL p.1 p.2 ∂μ)
    linarith

/-- Subsequence weak-star $L^\infty([0, +\infty) \times [0, 1])$ compactness of `lagrangianDensity`
(Lemma 3.12). -/
theorem exists_subseq_tendstoWeakStar_lagrangianDensity {v : ℝ → ℝ}
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N)) :
    ∃ (φ : ℕ → ℕ) (ρL : ℝ → ℝ → ℝ),
      StrictMono φ ∧ (∀ k, 0 < φ k) ∧
      Measurable (fun p : ℝ × ℝ ↦ ρL p.1 p.2) ∧
      (∀ t z, ρL t z ∈ Icc (0 : ℝ) 1) ∧
      TendstoWeakStarLagrangian
        (fun k t z ↦ lagrangianDensity (φ k) (x (φ k)) t z) ρL := by
  obtain ⟨τ, ρL, _, hστ, hrest⟩ := exists_subsubseq_tendstoWeakStar_lagrangianDensity hx
    (σ := fun k ↦ k + 1) (fun _ _ hab ↦ Nat.add_lt_add_right hab 1) (fun _ ↦ Nat.succ_pos _)
  exact ⟨fun k ↦ τ k + 1, ρL, hστ, fun _ ↦ Nat.succ_pos _, hrest⟩

end Papers.arxiv_2403_11526
