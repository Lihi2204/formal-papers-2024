module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedy Attouch, Jalal Fadili, and Vyacheslav
   Kungurtsev, "The stochastic Ravine accelerated gradient method with general extrapolation
   coefficients", arXiv:2403.04860 (v2), https://arxiv.org/abs/2403.04860. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2403_04860.ExtrapolationDefs

import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2403_04860.ParameterClasses
import Papers.arxiv_2403_04860.StochasticNesterov
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Convergence of the Stochastic Ravine Accelerated Gradient Method (`arxiv-2403.04860`)

Reverse extrapolation-weight inequalities, pathwise Nesterov-to-Ravine suboptimality and step-norm
transfer bounds, almost-sure iterate boundedness, thresholded (`K₀ ≥ 1`) convergence engines, and
almost-sure suboptimality rates and weak convergence of the stochastic Ravine accelerated gradient
method `(SRAG)_{\alpha_{k+1}}` (`sragIterY`) under standard Lean axioms from Section 4.1 of Hedy
Attouch, Jalal Fadili, and Vyacheslav Kungurtsev, *"The stochastic Ravine accelerated gradient
method with general extrapolation coefficients"* (`arXiv:2403.04860v2`).

## Main declarations

- **Reverse extrapolation-weight bounds**:
  - `Papers.«arxiv-2403.04860».extrapWeight_le_two_mul_succ`: reverse doubling bound
    `t_k ≤ 2 * t_{k+1}` when `α_k ≤ 1` and `1 ≤ t_{k+1}`.
  - `Papers.«arxiv-2403.04860».extrapWeight_sq_sub_three_mul_le`: quadratic comparison
    `t_k^2 - 3 * t_k ≤ t_{k+1} * (t_{k+1} - 1)` when `α_k ≤ 1` and `1 ≤ t_k, t_{k+1}`.
- **Almost-sure boundedness and thresholded `(SRAG)` convergence (`K₀ ≥ 1`)**:
  - `Papers.«arxiv-2403.04860».sragIterY_ae_bdd`: almost-sure boundedness of the `(SRAG)` trajectory
    under `SatisfiesK0From K₀ α`, `SatisfiesK1PlusFrom K₀ m α`, and
    `SatisfiesK2From K₀ ℱ μ s α e`.
  - `Papers.«arxiv-2403.04860».srag_convergence_from`: almost-sure summability and `o(...)` decay of
    suboptimality and consecutive iterate differences from threshold `K₀ ≥ 1`.
  - `Papers.«arxiv-2403.04860».srag_ae_tendsto_toWeakSpace_from`: almost-sure weak convergence of
    `(SRAG)` iterates to a Borel-measurable `argmin f`-valued random variable from threshold
    `K₀ ≥ 1`.
- **Unshifted `(SRAG)_{\alpha_{k+1}}` convergence (`K₀ = 1`)**:
  - `Papers.«arxiv-2403.04860».srag_summable_and_isLittleO`: almost-sure summability and
    `o(1 / (s_k t_k^2))` / `o(1 / t_k)` rates for `(SRAG)_{\alpha_{k+1}}`.
  - `Papers.«arxiv-2403.04860».srag_ae_tendsto_toWeakSpace`: almost-sure weak convergence of
    `(SRAG)_{\alpha_{k+1}}` to a Borel-measurable global minimizer when `0 < ⨅ k, s k`.

## Source correspondence

From `main.tex` (`arXiv:2403.04860v2`):
- Reverse weight inequalities (`t_k ≤ 2 t_{k+1}` and `t_k^2 - 3 t_k ≤ t_{k+1}(t_{k+1} - 1)`,
  lines 1195, 1344–1348): `Papers.«arxiv-2403.04860».extrapWeight_le_two_mul_succ`,
  `Papers.«arxiv-2403.04860».extrapWeight_sq_sub_three_mul_le`.
- Stochastic Ravine convergence (`\label{thm:SRAG}`, `\label{def:xk-c}`, `\label{NAG2-c}`,
  `\label{NAG22-c}`, lines 1137–1210):
  `Papers.«arxiv-2403.04860».sragIterY_ae_bdd`,
  `Papers.«arxiv-2403.04860».srag_convergence_from`,
  `Papers.«arxiv-2403.04860».srag_ae_tendsto_toWeakSpace_from`,
  `Papers.«arxiv-2403.04860».srag_summable_and_isLittleO`,
  `Papers.«arxiv-2403.04860».srag_ae_tendsto_toWeakSpace`.

-/

public section

noncomputable section

open Asymptotics Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2403_04860

/-! ### 1. Reverse extrapolation-weight inequalities -/

section ReverseWeightBounds

/-- Reverse doubling bound `extrapWeight α k ≤ 2 * extrapWeight α (k + 1)` for `k ≥ 1` whenever
`α k ≤ 1`, the `k + 1` product series is summable, and `1 ≤ extrapWeight α (k + 1)`. -/
theorem extrapWeight_le_two_mul_succ {α : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hα_le : α k ≤ 1)
    (hsum : Summable fun m : ℕ ↦ ∏ j ∈ Finset.Icc (k + 1) (k + 1 + m), α j)
    (htk1 : 1 ≤ extrapWeight α (k + 1)) :
    extrapWeight α k ≤ 2 * extrapWeight α (k + 1) := by
  have heq := extrapWeight_eq_one_add_mul hk hsum
  have hmul : α k * extrapWeight α (k + 1) ≤ extrapWeight α (k + 1) :=
    mul_le_of_le_one_left (zero_le_one.trans htk1) hα_le
  linarith

/-- Quadratic weight comparison `t_k^2 - 3 * t_k ≤ t_{k+1} * (t_{k+1} - 1)` for `k ≥ 1` whenever
`α k ≤ 1`, the `k + 1` product series is summable, and `1 ≤ t_k, t_{k+1}`. -/
theorem extrapWeight_sq_sub_three_mul_le {α : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hα_le : α k ≤ 1)
    (hsum : Summable fun m : ℕ ↦ ∏ j ∈ Finset.Icc (k + 1) (k + 1 + m), α j)
    (htk : 1 ≤ extrapWeight α k) (htk1 : 1 ≤ extrapWeight α (k + 1)) :
    extrapWeight α k ^ 2 - 3 * extrapWeight α k ≤
      extrapWeight α (k + 1) * (extrapWeight α (k + 1) - 1) := by
  have htk_le : extrapWeight α k ≤ 1 + extrapWeight α (k + 1) := by
    linarith [extrapWeight_eq_one_add_mul hk hsum,
      mul_le_of_le_one_left (zero_le_one.trans htk1) hα_le]
  rcases le_total (extrapWeight α k) 2 with hle2 | hge2
  · nlinarith
  · nlinarith

private lemma extrapWeight_two_sided_bounds {K₀ : ℕ} {m : ℝ} {α : ℕ → ℝ}
    (hK₀ : 1 ≤ K₀) (hα_mem : ∀ k ≥ K₀, α k ∈ Set.Icc 0 1)
    (hk0 : SatisfiesK0From K₀ α) (hk1p : SatisfiesK1PlusFrom K₀ m α) {k : ℕ} (hk : K₀ ≤ k) :
    1 ≤ extrapWeight α k ∧
      1 ≤ extrapWeight α (k + 1) ∧
      extrapWeight α (k + 1) ≤ 2 * extrapWeight α k ∧
      extrapWeight α k ≤ 2 * extrapWeight α (k + 1) := by
  have htk : 1 ≤ extrapWeight α k :=
    one_le_extrapWeight_of_nonneg fun j hj ↦ (hα_mem j (hk.trans hj)).1
  have htk1 : 1 ≤ extrapWeight α (k + 1) :=
    one_le_extrapWeight_of_nonneg fun j hj ↦ (hα_mem j (by omega)).1
  have hk1 : SatisfiesK1From K₀ α :=
    hk1p.satisfiesK1From fun j hj ↦
      zero_le_one.trans (one_le_extrapWeight_of_nonneg fun i hi ↦ (hα_mem i (by omega)).1)
  have hfwd : extrapWeight α (k + 1) ≤ 2 * extrapWeight α k :=
    extrapWeight_succ_le_two_mul htk (satisfiesK1From_iff.mp hk1 k hk)
  have hrev : extrapWeight α k ≤ 2 * extrapWeight α (k + 1) :=
    extrapWeight_le_two_mul_succ (hK₀.trans hk) (hα_mem k hk).2
      (satisfiesK0From_iff.mp hk0 (k + 1) (by omega)) htk1
  exact ⟨htk, htk1, hfwd, hrev⟩

private lemma tendsto_mul_zero_of_isLittleO_one_div {K₀ : ℕ} {u d : ℕ → ℝ}
    (hu : ∀ k ≥ K₀, 0 ≤ u k) (hd : ∀ k ≥ K₀, 0 < d k)
    (ho : u =o[atTop] (fun k ↦ 1 / d k)) :
    Tendsto (fun k ↦ d k * u k) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop K₀] with k hk
    exact hb.trans_le (mul_nonneg (hd k hk).le (hu k hk))
  · have hb2 : 0 < b / 2 := half_pos hb
    filter_upwards [eventually_ge_atTop K₀, ho.bound hb2] with k hk hbound
    rw [Real.norm_of_nonneg (hu k hk), Real.norm_of_nonneg (one_div_nonneg.mpr (hd k hk).le),
      mul_one_div, le_div_iff₀ (hd k hk), mul_comm] at hbound
    exact hbound.trans_lt (half_lt_self hb)

private lemma isLittleO_one_div_of_tendsto_mul_zero_local {K₀ : ℕ} {u d : ℕ → ℝ}
    (hu : ∀ k ≥ K₀, 0 ≤ u k) (hd : ∀ k ≥ K₀, 0 < d k)
    (hlim : Tendsto (fun k ↦ d k * u k) atTop (𝓝 0)) :
    u =o[atTop] (fun k ↦ 1 / d k) := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [eventually_ge_atTop K₀, (tendsto_order.mp hlim).2 c hc] with k hk hlt
  rw [Real.norm_of_nonneg (hu k hk), Real.norm_of_nonneg (one_div_nonneg.mpr (hd k hk).le),
    mul_one_div, le_div_iff₀ (hd k hk), mul_comm]
  exact hlt.le

end ReverseWeightBounds

/-! ### 2. Pathwise Nesterov–Ravine suboptimality and step-difference estimates -/

section PathwiseEstimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma sragIterY_sub_snagGenIter_eq (f : H → ℝ) (s α : ℕ → ℝ) (e : ℕ → H) (y₀ : H)
    {k : ℕ} (hk : 1 ≤ k) :
    sragIterY f s α e y₀ k - snagGenIter f s α e y₀ (sragIterW f s α e y₀ 0) k =
      α k • (snagGenIter f s α e y₀ (sragIterW f s α e y₀ 0) k -
        snagGenIter f s α e y₀ (sragIterW f s α e y₀ 0) (k - 1)) := by
  rw [sragIterY_eq_snagExtrap hk, snagExtrap_of_one_le _ _ hk, add_sub_cancel_left]

private lemma norm_sragIterY_sub_snagGenIter_le {f : H → ℝ} {s α : ℕ → ℝ} {e : ℕ → H} {y₀ : H}
    {k : ℕ} (hk : 1 ≤ k) (hα : α k ∈ Set.Icc 0 1) :
    ‖sragIterY f s α e y₀ k - snagGenIter f s α e y₀ (sragIterW f s α e y₀ 0) k‖ ≤
      ‖snagGenIter f s α e y₀ (sragIterW f s α e y₀ 0) k -
        snagGenIter f s α e y₀ (sragIterW f s α e y₀ 0) (k - 1)‖ := by
  rw [sragIterY_sub_snagGenIter_eq f s α e y₀ hk, norm_smul, Real.norm_of_nonneg hα.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hα.2

private lemma norm_sragIterY_step_le {f : H → ℝ} {s α : ℕ → ℝ} {e : ℕ → H} {y₀ : H}
    {k : ℕ} (hk : 2 ≤ k) (hα_prev : α (k - 1) ∈ Set.Icc 0 1) (hα_cur : α k ∈ Set.Icc 0 1) :
    let x := snagGenIter f s α e y₀ (sragIterW f s α e y₀ 0)
    ‖sragIterY f s α e y₀ k - sragIterY f s α e y₀ (k - 1)‖ ≤
      2 * ‖x k - x (k - 1)‖ + ‖x (k - 1) - x (k - 2)‖ := by
  intro x
  set y := sragIterY f s α e y₀
  have hk1 : 1 ≤ k := by omega
  have hk_prev1 : 1 ≤ k - 1 := by omega
  have h1 : ‖y k - x k‖ ≤ ‖x k - x (k - 1)‖ :=
    norm_sragIterY_sub_snagGenIter_le hk1 hα_cur
  have h2 : ‖y (k - 1) - x (k - 1)‖ ≤ ‖x (k - 1) - x (k - 2)‖ := by
    simpa only [Nat.sub_sub] using norm_sragIterY_sub_snagGenIter_le hk_prev1 hα_prev
  have hdecomp : y k - y (k - 1) = (y k - x k) + (x k - x (k - 1)) - (y (k - 1) - x (k - 1)) := by
    abel
  have htri : ‖y k - y (k - 1)‖ ≤
      ‖y k - x k‖ + ‖x k - x (k - 1)‖ + ‖y (k - 1) - x (k - 1)‖ := by
    rw [hdecomp]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

private lemma sragIterY_sub_iInf_le {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L)
    {s α : ℕ → ℝ} {e : ℕ → H} {y₀ : H} {k : ℕ} (hk : 1 ≤ k) (hs_pos : 0 < s k)
    (hα : α k ∈ Set.Icc 0 1) :
    let x := snagGenIter f s α e y₀ (sragIterW f s α e y₀ 0)
    f (sragIterY f s α e y₀ k) - ⨅ z, f z ≤
      (f (x k) - ⨅ z, f z) +
        (s k)⁻¹ * (‖x (k + 1) - x k‖ + ‖x k - x (k - 1)‖ + s k * ‖e k‖) *
          ‖x k - x (k - 1)‖ := by
  intro x
  set yk := sragIterY f s α e y₀ k
  have hx_succ : x (k + 1) = yk - s k • (gradient f yk + e k) := by
    dsimp only [x, yk]
    rw [srag_to_snagGenIter_succ, sragIterW_def]
  have hsgrad : s k • gradient f yk = (yk - x k) - (x (k + 1) - x k) - s k • e k := by
    rw [hx_succ, smul_add]
    abel
  have hy_diff : ‖yk - x k‖ ≤ ‖x k - x (k - 1)‖ :=
    norm_sragIterY_sub_snagGenIter_le hk hα
  have hnorm_sgrad : ‖s k • gradient f yk‖ ≤
      ‖x (k + 1) - x k‖ + ‖x k - x (k - 1)‖ + s k * ‖e k‖ := by
    rw [hsgrad]
    have htri1 := norm_sub_le ((yk - x k) - (x (k + 1) - x k)) (s k • e k)
    have htri2 := norm_sub_le (yk - x k) (x (k + 1) - x k)
    have hse : ‖s k • e k‖ = s k * ‖e k‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
    linarith
  have hconv : f yk - f (x k) ≤ ⟪gradient f yk, yk - x k⟫_ℝ := by
    have h := apply_add_inner_gradient_le hf.convexOn hf.differentiable (x k) yk
    rw [show x k - yk = -(yk - x k) by abel, inner_neg_right] at h
    linarith
  have hmul_conv : s k * (f yk - f (x k)) ≤
      (‖x (k + 1) - x k‖ + ‖x k - x (k - 1)‖ + s k * ‖e k‖) * ‖x k - x (k - 1)‖ := by
    calc s k * (f yk - f (x k))
        ≤ s k * ⟪gradient f yk, yk - x k⟫_ℝ := mul_le_mul_of_nonneg_left hconv hs_pos.le
      _ = ⟪s k • gradient f yk, yk - x k⟫_ℝ := (real_inner_smul_left _ _ _).symm
      _ ≤ ‖s k • gradient f yk‖ * ‖yk - x k‖ := real_inner_le_norm _ _
      _ ≤ (‖x (k + 1) - x k‖ + ‖x k - x (k - 1)‖ + s k * ‖e k‖) * ‖x k - x (k - 1)‖ :=
        mul_le_mul hnorm_sgrad hy_diff (norm_nonneg _)
          (by positivity)
  have hdiv : f yk - f (x k) ≤
      (s k)⁻¹ * (‖x (k + 1) - x k‖ + ‖x k - x (k - 1)‖ + s k * ‖e k‖) * ‖x k - x (k - 1)‖ := by
    rw [mul_assoc]
    exact (le_inv_mul_iff₀ hs_pos).mpr hmul_conv
  linarith

end PathwiseEstimates

/-! ### 3. Thresholded and unshifted stochastic Ravine convergence -/

section StochasticRavine

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma sragIterW_zero_sm_and_memLp {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L)
    (s α : ℕ → ℝ) {e : ℕ → Ω → H} {y₀ : Ω → H}
    (hy₀_sm : StronglyMeasurable[ℱ 0] y₀) (hy₀_L2 : MemLp y₀ 2 μ)
    (hmd : IsMartingaleDiffNoise ℱ μ e) :
    StronglyMeasurable[ℱ 1] (fun ω ↦ sragIterW f s α (fun n ↦ e n ω) (y₀ ω) 0) ∧
      MemLp (fun ω ↦ sragIterW f s α (fun n ↦ e n ω) (y₀ ω) 0) 2 μ := by
  obtain ⟨he_sm, he_L2, -⟩ := isMartingaleDiffNoise_iff.mp hmd
  have h01 : ℱ 0 ≤ ℱ 1 := ℱ.mono (Nat.zero_le 1)
  have hw_eq : (fun ω ↦ sragIterW f s α (fun n ↦ e n ω) (y₀ ω) 0) =
      fun ω ↦ y₀ ω - s 0 • (gradient f (y₀ ω) + e 0 ω) := by
    ext ω
    rw [sragIterW_def, sragIterY_zero]
  rw [hw_eq]
  refine ⟨?_, ?_⟩
  · exact (hy₀_sm.mono h01).sub
      ((((hf.continuous_gradient.comp_stronglyMeasurable hy₀_sm).mono h01).add
        (he_sm 0)).const_smul (s 0))
  · exact hy₀_L2.sub (((hf.memLp_gradient_comp hy₀_L2).add (he_L2 0)).const_smul (s 0))

/-- Almost-sure trajectory boundedness of `(SRAG)_{\alpha_{k+1}}` (`sragIterY`) from threshold
`K₀ ≥ 1` under `SatisfiesK0From K₀ α`, `SatisfiesK1PlusFrom K₀ m α`, and
`SatisfiesK2From K₀ ℱ μ s α e`. -/
theorem sragIterY_ae_bdd {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {s α : ℕ → ℝ} {e : ℕ → Ω → H}
    {y₀ : Ω → H} (hy₀_sm : StronglyMeasurable[ℱ 0] y₀) (hy₀_L2 : MemLp y₀ 2 μ)
    (hs_mem : ∀ k, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : Antitone s)
    {K₀ : ℕ} (hK₀ : 1 ≤ K₀) (hα_mem : ∀ k ≥ K₀, α k ∈ Set.Icc 0 1)
    (hk0 : SatisfiesK0From K₀ α) {m : ℝ} (hk1p : SatisfiesK1PlusFrom K₀ m α)
    (hk2 : SatisfiesK2From K₀ ℱ μ s α e) :
    ∀ᵐ ω ∂μ, Bornology.IsBounded
      (Set.range fun k ↦ sragIterY f s α (fun n ↦ e n ω) (y₀ ω) k) := by
  obtain ⟨hmd, -⟩ := satisfiesK2From_iff.mp hk2
  obtain ⟨hw₀_sm, hw₀_L2⟩ := sragIterW_zero_sm_and_memLp hf s α hy₀_sm hy₀_L2 hmd
  have hX_bdd := snagGenIter_ae_bdd hf hy₀_sm hw₀_sm hy₀_L2 hw₀_L2
    (fun k _ ↦ hs_mem k) (hs_anti.antitoneOn (Set.Ici 1)) hK₀
    (fun k hk ↦ (hα_mem k hk).1) hk0 hk1p hk2
  filter_upwards [hX_bdd] with ω hbddω
  let y := sragIterY f s α (fun n ↦ e n ω) (y₀ ω)
  let x := snagGenIter f s α (fun n ↦ e n ω) (y₀ ω) (sragIterW f s α (fun n ↦ e n ω) (y₀ ω) 0)
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.mp hbddω
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right C₀ 0
  have hx_le : ∀ j, ‖x j‖ ≤ C := fun j ↦
    (hC₀ (x j) (Set.mem_range_self j)).trans (le_max_left C₀ 0)
  let C_init : ℝ := ∑ j ∈ Finset.range K₀, ‖y j‖
  have hinit_nn : 0 ≤ C_init := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine isBounded_iff_forall_norm_le.mpr ⟨C_init + 3 * C, ?_⟩
  rintro _ ⟨k, rfl⟩
  rcases lt_or_ge k K₀ with hlt | hge
  · have hmem : ‖y k‖ ≤ C_init :=
      Finset.single_le_sum (f := fun j ↦ ‖y j‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr hlt)
    linarith
  · have hyx : ‖y k - x k‖ ≤ ‖x k - x (k - 1)‖ :=
      norm_sragIterY_sub_snagGenIter_le (hK₀.trans hge) (hα_mem k hge)
    have htri1 : ‖y k‖ ≤ ‖y k - x k‖ + ‖x k‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y k - x k) (x k)
    have htri2 : ‖x k - x (k - 1)‖ ≤ ‖x k‖ + ‖x (k - 1)‖ := norm_sub_le _ _
    linarith [hx_le k, hx_le (k - 1)]

/-- Thresholded `(SRAG)_{\alpha_{k+1}}` rate and summability engine (`K₀ ≥ 1`): under
`α_k ∈ [0, 1]` for `k ≥ K₀`, `SatisfiesK0From K₀ α`, `SatisfiesK1PlusFrom K₀ m α`, and
`SatisfiesK2PlusFrom K₀ ℱ μ s α e`, the Ravine iterates satisfy almost-sure summability of
weighted suboptimality and squared step differences together with `o(1 / (s_k t_k^2))` and
`o(1 / t_k)` decay rates. -/
theorem srag_convergence_from {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {s α : ℕ → ℝ} {e : ℕ → Ω → H}
    {y₀ : Ω → H} (hy₀_sm : StronglyMeasurable[ℱ 0] y₀) (hy₀_L2 : MemLp y₀ 2 μ)
    (hs_mem : ∀ k, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : Antitone s)
    {K₀ : ℕ} (hK₀ : 1 ≤ K₀) (hα_mem : ∀ k ≥ K₀, α k ∈ Set.Icc 0 1)
    (hk0 : SatisfiesK0From K₀ α) {m : ℝ} (hk1p : SatisfiesK1PlusFrom K₀ m α)
    (hk2p : SatisfiesK2PlusFrom K₀ ℱ μ s α e) :
    let Y := fun k ω ↦ sragIterY f s α (fun n ↦ e n ω) (y₀ ω) k
    (∀ᵐ ω ∂μ, Summable fun k ↦ s k * extrapWeight α (k + 1) * (f (Y k ω) - ⨅ z, f z)) ∧
      (∀ᵐ ω ∂μ, (fun k ↦ f (Y k ω) - ⨅ z, f z) =o[atTop]
        (fun k ↦ 1 / (s k * extrapWeight α k ^ 2))) ∧
      (∀ᵐ ω ∂μ, Summable fun k ↦ extrapWeight α k * ‖Y k ω - Y (k - 1) ω‖ ^ 2) ∧
      (∀ᵐ ω ∂μ, (fun k ↦ ‖Y k ω - Y (k - 1) ω‖) =o[atTop]
        (fun k ↦ 1 / extrapWeight α k)) := by
  intro Y
  have hk2 : SatisfiesK2From K₀ ℱ μ s α e := hk2p.satisfiesK2From
  obtain ⟨hmd, -⟩ := satisfiesK2From_iff.mp hk2
  obtain ⟨hw₀_sm, hw₀_L2⟩ := sragIterW_zero_sm_and_memLp hf s α hy₀_sm hy₀_L2 hmd
  have hα_nn : ∀ k ≥ K₀, 0 ≤ α k := fun k hk ↦ (hα_mem k hk).1
  have ht_ge_one : ∀ k ≥ K₀, 1 ≤ extrapWeight α k :=
    fun k hk ↦ (extrapWeight_two_sided_bounds hK₀ hα_mem hk0 hk1p hk).1
  have hk1 : SatisfiesK1From K₀ α :=
    hk1p.satisfiesK1From fun k hk ↦ zero_le_one.trans (ht_ge_one (k + 1) (by omega))
  have hdiv : ¬ Summable fun k : ℕ ↦ extrapWeight α (k + 1) / extrapWeight α k ^ 2 :=
    not_summable_extrapWeight_succ_div_sq_of_from ht_ge_one hk1
  obtain ⟨hX_sum_sub, hX_sum_diff, -, hX_o_imp⟩ :=
    snagGenIter_claim2_from hf hy₀_sm hw₀_sm hy₀_L2 hw₀_L2
      (fun k _ ↦ hs_mem k) (hs_anti.antitoneOn (Set.Ici 1)) hK₀ hα_nn hk0 hk1p hk2
  obtain ⟨hX_o_sub, hX_o_diff⟩ := hX_o_imp hdiv
  have hX_bdd := snagGenIter_ae_bdd hf hy₀_sm hw₀_sm hy₀_L2 hw₀_L2
    (fun k _ ↦ hs_mem k) (hs_anti.antitoneOn (Set.Ici 1)) hK₀ hα_nn hk0 hk1p hk2
  have hsum_noise := hk2p.ae_summable_mul_norm fun k hk ↦
    mul_nonneg (hs_mem k).1.le (zero_le_one.trans (ht_ge_one k hk))
  have h_all : ∀ᵐ ω ∂μ,
      (Summable fun k ↦ s k * extrapWeight α (k + 1) * (f (Y k ω) - ⨅ z, f z)) ∧
        ((fun k ↦ f (Y k ω) - ⨅ z, f z) =o[atTop]
          (fun k ↦ 1 / (s k * extrapWeight α k ^ 2))) ∧
        (Summable fun k ↦ extrapWeight α k * ‖Y k ω - Y (k - 1) ω‖ ^ 2) ∧
        ((fun k ↦ ‖Y k ω - Y (k - 1) ω‖) =o[atTop]
          (fun k ↦ 1 / extrapWeight α k)) := by
    filter_upwards [hX_sum_sub, hX_sum_diff, hX_o_sub, hX_o_diff, hX_bdd, hsum_noise] with ω
      hsubω hdiffω hosubω hodiffω hbddω hnoiseω
    let x := snagGenIter f s α (fun n ↦ e n ω) (y₀ ω) (sragIterW f s α (fun n ↦ e n ω) (y₀ ω) 0)
    have hden_sub_pos : ∀ k ≥ K₀, 0 < s k * extrapWeight α k ^ 2 := fun k hk ↦
      mul_pos (hs_mem k).1 (pow_pos (zero_lt_one.trans_le (ht_ge_one k hk)) 2)
    have ht_pos : ∀ k ≥ K₀, 0 < extrapWeight α k := fun k hk ↦
      zero_lt_one.trans_le (ht_ge_one k hk)
    -- Claim 1: Summable (s_k t_{k+1} (f(y_k) - inf f))
    have hY_sum_sub : Summable fun k ↦ s k * extrapWeight α (k + 1) * (f (Y k ω) - ⨅ z, f z) := by
      obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.mp hbddω
      let η : ℝ := max C₀ 0
      have hη_nn : 0 ≤ η := le_max_right C₀ 0
      have hx_le : ∀ j, ‖x j‖ ≤ η := fun j ↦
        (hC₀ (x j) (Set.mem_range_self j)).trans (le_max_left C₀ 0)
      let maj : ℕ → ℝ := fun n ↦
        s (n + K₀) * extrapWeight α (n + K₀ + 1) * (f (x (n + K₀)) - ⨅ z, f z) +
          (1 / 2 : ℝ) *
            (extrapWeight α (n + (K₀ + 1)) * ‖x (n + (K₀ + 1)) - x (n + (K₀ + 1) - 1)‖ ^ 2) +
          3 * (extrapWeight α (n + K₀) * ‖x (n + K₀) - x (n + K₀ - 1)‖ ^ 2) +
          4 * η * (s (n + K₀) * extrapWeight α (n + K₀) * ‖e (n + K₀) ω‖)
      have hmaj_sum : Summable maj :=
        ((((summable_nat_add_iff K₀).mpr hsubω).add
            (((summable_nat_add_iff (K₀ + 1)).mpr hdiffω).mul_left (1 / 2 : ℝ))).add
          (((summable_nat_add_iff K₀).mpr hdiffω).mul_left 3)).add
        (((summable_nat_add_iff K₀).mpr hnoiseω).mul_left (4 * η))
      refine (summable_nat_add_iff K₀).mp
        (Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hmaj_sum)
      · have htk1 := (extrapWeight_two_sided_bounds hK₀ hα_mem hk0 hk1p (Nat.le_add_left K₀ n)).2.1
        exact mul_nonneg (mul_nonneg (hs_mem _).1.le (zero_le_one.trans htk1))
          (hf.sub_iInf_nonneg _)
      · set k := n + K₀
        have hk : K₀ ≤ k := Nat.le_add_left K₀ n
        obtain ⟨htk, htk1, htk1_le, -⟩ := extrapWeight_two_sided_bounds hK₀ hα_mem hk0 hk1p hk
        have hs_pos : 0 < s k := (hs_mem k).1
        have hstep := sragIterY_sub_iInf_le hf (e := fun m ↦ e m ω) (y₀ := y₀ ω)
          (hK₀.trans hk) hs_pos (hα_mem k hk)
        have hmul := mul_le_mul_of_nonneg_left hstep
          (mul_nonneg hs_pos.le (zero_le_one.trans htk1))
        have hsk_ne : s k ≠ 0 := hs_pos.ne'
        have hrhs_eq : s k * extrapWeight α (k + 1) *
            ((f (x k) - ⨅ z, f z) +
              (s k)⁻¹ * (‖x (k + 1) - x k‖ + ‖x k - x (k - 1)‖ + s k * ‖e k ω‖) *
                ‖x k - x (k - 1)‖) =
            s k * extrapWeight α (k + 1) * (f (x k) - ⨅ z, f z) +
              extrapWeight α (k + 1) * ‖x (k + 1) - x k‖ * ‖x k - x (k - 1)‖ +
              extrapWeight α (k + 1) * ‖x k - x (k - 1)‖ ^ 2 +
              extrapWeight α (k + 1) * (s k * ‖e k ω‖) * ‖x k - x (k - 1)‖ := by
          field_simp
          ring
        rw [hrhs_eq] at hmul
        have hyoung : extrapWeight α (k + 1) * ‖x (k + 1) - x k‖ * ‖x k - x (k - 1)‖ ≤
            (1 / 2 : ℝ) * (extrapWeight α (k + 1) * ‖x (k + 1) - x k‖ ^ 2) +
              extrapWeight α k * ‖x k - x (k - 1)‖ ^ 2 := by
          nlinarith [sq_nonneg (‖x (k + 1) - x k‖ - ‖x k - x (k - 1)‖),
            sq_nonneg ‖x k - x (k - 1)‖]
        have hsq_le : extrapWeight α (k + 1) * ‖x k - x (k - 1)‖ ^ 2 ≤
            2 * (extrapWeight α k * ‖x k - x (k - 1)‖ ^ 2) := by
          nlinarith [sq_nonneg ‖x k - x (k - 1)‖]
        have hdx_le : ‖x k - x (k - 1)‖ ≤ 2 * η := by
          linarith [norm_sub_le (x k) (x (k - 1)), hx_le k, hx_le (k - 1)]
        have herr_le : extrapWeight α (k + 1) * (s k * ‖e k ω‖) * ‖x k - x (k - 1)‖ ≤
            4 * η * (s k * extrapWeight α k * ‖e k ω‖) := by
          have h1 := mul_le_mul htk1_le hdx_le (norm_nonneg _) (by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hs_pos.le (norm_nonneg (e k ω)))
          linarith
        have hk_idx : n + (K₀ + 1) = k + 1 := by omega
        have hk_sub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
        dsimp only [maj, Y]
        rw [hk_idx, hk_sub]
        linarith
    -- Shared step limit: t_k * ‖x_k - x_{k-1}‖ → 0
    have hΔ_zero : Tendsto (fun k ↦ extrapWeight α k * ‖x k - x (k - 1)‖) atTop (𝓝 0) :=
      tendsto_mul_zero_of_isLittleO_one_div (fun _ _ ↦ norm_nonneg _) ht_pos hodiffω
    -- Claim 2: f(y_k) - inf f = o(1 / (s_k t_k^2))
    have hY_o_sub : (fun k ↦ f (Y k ω) - ⨅ z, f z) =o[atTop]
        (fun k ↦ 1 / (s k * extrapWeight α k ^ 2)) := by
      have hx_sub_zero :
          Tendsto (fun k ↦ s k * extrapWeight α k ^ 2 * (f (x k) - ⨅ z, f z)) atTop (𝓝 0) :=
        tendsto_mul_zero_of_isLittleO_one_div (fun k _ ↦ hf.sub_iInf_nonneg (x k))
          hden_sub_pos hosubω
      have hΔ_succ_shift :
          Tendsto (fun k ↦ extrapWeight α (k + 1) * ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
        simpa only [Nat.add_sub_cancel] using (tendsto_add_atTop_iff_nat 1).mpr hΔ_zero
      have hΔ_succ_zero :
          Tendsto (fun k ↦ extrapWeight α k * ‖x (k + 1) - x k‖) atTop (𝓝 0) :=
        squeeze_zero' (g := fun k ↦ 2 * (extrapWeight α (k + 1) * ‖x (k + 1) - x k‖))
          (eventually_atTop.mpr ⟨K₀, fun k hk ↦ mul_nonneg (ht_pos k hk).le (norm_nonneg _)⟩)
          (eventually_atTop.mpr ⟨K₀, fun k hk ↦ by
            have hrev := (extrapWeight_two_sided_bounds hK₀ hα_mem hk0 hk1p hk).2.2.2
            exact (mul_le_mul_of_nonneg_right hrev (norm_nonneg _)).trans_eq (by ring)⟩)
          (by simpa only [mul_zero] using hΔ_succ_shift.const_mul 2)
      have hnoise_zero :
          Tendsto (fun k ↦ s k * extrapWeight α k * ‖e k ω‖) atTop (𝓝 0) :=
        hnoiseω.tendsto_atTop_zero
      have hrhs_zero : Tendsto (fun k ↦
          s k * extrapWeight α k ^ 2 * (f (x k) - ⨅ z, f z) +
            (extrapWeight α k * ‖x (k + 1) - x k‖ +
              extrapWeight α k * ‖x k - x (k - 1)‖ +
              s k * extrapWeight α k * ‖e k ω‖) *
              (extrapWeight α k * ‖x k - x (k - 1)‖)) atTop (𝓝 0) := by
        simpa using hx_sub_zero.add (((hΔ_succ_zero.add hΔ_zero).add hnoise_zero).mul hΔ_zero)
      refine isLittleO_one_div_of_tendsto_mul_zero_local
        (fun k _ ↦ hf.sub_iInf_nonneg (Y k ω)) hden_sub_pos
        (squeeze_zero'
          (eventually_atTop.mpr ⟨K₀, fun k hk ↦
            mul_nonneg (hden_sub_pos k hk).le (hf.sub_iInf_nonneg (Y k ω))⟩)
          (eventually_atTop.mpr ⟨K₀, fun k hk ↦ ?_⟩) hrhs_zero)
      have hs_pos : 0 < s k := (hs_mem k).1
      have hstep := sragIterY_sub_iInf_le hf (e := fun m ↦ e m ω) (y₀ := y₀ ω)
        (hK₀.trans hk) hs_pos (hα_mem k hk)
      have hmul := mul_le_mul_of_nonneg_left hstep (hden_sub_pos k hk).le
      have hsk_ne : s k ≠ 0 := hs_pos.ne'
      dsimp only [Y]
      refine hmul.trans_eq ?_
      field_simp
      ring
    -- Claim 3: Summable (t_k * ‖y_k - y_{k-1}‖^2)
    have hY_sum_diff : Summable fun k ↦ extrapWeight α k * ‖Y k ω - Y (k - 1) ω‖ ^ 2 := by
      let maj_diff : ℕ → ℝ := fun n ↦
        8 * (extrapWeight α (n + (K₀ + 1)) * ‖x (n + (K₀ + 1)) - x (n + (K₀ + 1) - 1)‖ ^ 2) +
          4 * (extrapWeight α (n + K₀) * ‖x (n + K₀) - x (n + K₀ - 1)‖ ^ 2)
      have hmaj_diff_sum : Summable maj_diff :=
        (((summable_nat_add_iff (K₀ + 1)).mpr hdiffω).mul_left 8).add
          (((summable_nat_add_iff K₀).mpr hdiffω).mul_left 4)
      refine (summable_nat_add_iff (K₀ + 1)).mp
        (Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hmaj_diff_sum)
      · have hk : K₀ ≤ n + (K₀ + 1) := by omega
        exact mul_nonneg (ht_pos _ hk).le (sq_nonneg _)
      · set k := n + (K₀ + 1)
        have hk_prev : K₀ ≤ n + K₀ := Nat.le_add_left K₀ n
        have hk : K₀ ≤ k := by omega
        have hk2_ge : 2 ≤ k := by omega
        have hstep_y := norm_sragIterY_step_le (f := f) (s := s) (α := α)
          (e := fun m ↦ e m ω) (y₀ := y₀ ω) hk2_ge
          (hα_mem (k - 1) (by omega)) (hα_mem k hk)
        have hsq_step : ‖Y k ω - Y (k - 1) ω‖ ^ 2 ≤
            8 * ‖x k - x (k - 1)‖ ^ 2 + 2 * ‖x (k - 1) - x (k - 2)‖ ^ 2 := by
          have h1 : ‖Y k ω - Y (k - 1) ω‖ ^ 2 ≤
              (2 * ‖x k - x (k - 1)‖ + ‖x (k - 1) - x (k - 2)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hstep_y 2
          nlinarith [sq_nonneg (2 * ‖x k - x (k - 1)‖ - ‖x (k - 1) - x (k - 2)‖)]
        have htk_le : extrapWeight α k ≤ 2 * extrapWeight α (n + K₀) := by
          simpa only [show n + K₀ + 1 = k by omega] using
            (extrapWeight_two_sided_bounds hK₀ hα_mem hk0 hk1p hk_prev).2.2.1
        have hmul := mul_le_mul_of_nonneg_left hsq_step (ht_pos k hk).le
        have hidx1 : k - 1 = n + K₀ := by omega
        have hidx2 : k - 2 = n + K₀ - 1 := by omega
        dsimp only [maj_diff]
        change extrapWeight α k * ‖Y k ω - Y (k - 1) ω‖ ^ 2 ≤
          8 * (extrapWeight α k * ‖x k - x (k - 1)‖ ^ 2) +
            4 * (extrapWeight α (n + K₀) * ‖x (n + K₀) - x (n + K₀ - 1)‖ ^ 2)
        rw [hidx2] at hmul
        rw [hidx1] at hmul ⊢
        nlinarith [sq_nonneg ‖x (n + K₀) - x (n + K₀ - 1)‖]
    -- Claim 4: ‖y_k - y_{k-1}‖ = o(1 / t_k)
    have hY_o_diff : (fun k ↦ ‖Y k ω - Y (k - 1) ω‖) =o[atTop]
        (fun k ↦ 1 / extrapWeight α k) := by
      have hΔ_prev_zero :
          Tendsto (fun k ↦ extrapWeight α (k - 1) * ‖x (k - 1) - x (k - 2)‖) atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat (f := fun k ↦
          extrapWeight α (k - 1) * ‖x (k - 1) - x (k - 2)‖) 1).mp
          (hΔ_zero.congr fun n ↦ by
            have hsub : n + 1 - 2 = n - 1 := by omega
            rw [Nat.add_sub_cancel, hsub])
      have hrhs_diff_zero : Tendsto (fun k ↦
          2 * (extrapWeight α k * ‖x k - x (k - 1)‖) +
            2 * (extrapWeight α (k - 1) * ‖x (k - 1) - x (k - 2)‖)) atTop (𝓝 0) := by
        simpa using (hΔ_zero.const_mul 2).add (hΔ_prev_zero.const_mul 2)
      refine isLittleO_one_div_of_tendsto_mul_zero_local (K₀ := K₀ + 1)
        (fun _ _ ↦ norm_nonneg _) (fun k hk ↦ ht_pos k (by omega))
        (squeeze_zero'
          (eventually_atTop.mpr ⟨K₀ + 1, fun k hk ↦
            mul_nonneg (ht_pos k (by omega)).le (norm_nonneg _)⟩)
          (eventually_atTop.mpr ⟨K₀ + 1, fun k hk ↦ ?_⟩) hrhs_diff_zero)
      have hk_prev : K₀ ≤ k - 1 := by omega
      have hstep_y := norm_sragIterY_step_le (f := f) (s := s) (α := α)
        (e := fun m ↦ e m ω) (y₀ := y₀ ω) (by omega : 2 ≤ k)
        (hα_mem (k - 1) hk_prev) (hα_mem k (by omega))
      have htk_le : extrapWeight α k ≤ 2 * extrapWeight α (k - 1) := by
        simpa only [show k - 1 + 1 = k by omega] using
          (extrapWeight_two_sided_bounds hK₀ hα_mem hk0 hk1p hk_prev).2.2.1
      have hmul := mul_le_mul_of_nonneg_left hstep_y (ht_pos k (by omega)).le
      nlinarith [norm_nonneg (x (k - 1) - x (k - 2))]
    exact ⟨hY_sum_sub, hY_o_sub, hY_sum_diff, hY_o_diff⟩
  exact ⟨h_all.mono fun _ h ↦ h.1, h_all.mono fun _ h ↦ h.2.1,
    h_all.mono fun _ h ↦ h.2.2.1, h_all.mono fun _ h ↦ h.2.2.2⟩

/-- Thresholded `(SRAG)_{\alpha_{k+1}}` weak-convergence engine (`K₀ ≥ 1`): on a separable Borel
real Hilbert space, under `0 < ⨅ k, s k`, `α_k ∈ [0, 1]` for `k ≥ K₀`, `SatisfiesK0From K₀ α`,
`SatisfiesK1PlusFrom K₀ m α`, and `SatisfiesK2PlusFrom K₀ ℱ μ s α e`, the Ravine iterates converge
weakly almost surely to a Borel-measurable `argmin f`-valued random variable. -/
theorem srag_ae_tendsto_toWeakSpace_from [SecondCountableTopology H] [MeasurableSpace H]
    [BorelSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {s α : ℕ → ℝ} {e : ℕ → Ω → H}
    {y₀ : Ω → H} (hy₀_sm : StronglyMeasurable[ℱ 0] y₀) (hy₀_L2 : MemLp y₀ 2 μ)
    (hs_mem : ∀ k, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : Antitone s)
    (hs_inf : 0 < ⨅ k, s k) {K₀ : ℕ} (hK₀ : 1 ≤ K₀)
    (hα_mem : ∀ k ≥ K₀, α k ∈ Set.Icc 0 1) (hk0 : SatisfiesK0From K₀ α)
    {m : ℝ} (hk1p : SatisfiesK1PlusFrom K₀ m α) (hk2p : SatisfiesK2PlusFrom K₀ ℱ μ s α e) :
    ∃ y_inf : Ω → H, Measurable y_inf ∧ (∀ ω, IsMinOn f Set.univ (y_inf ω)) ∧
      ∀ᵐ ω ∂μ, Tendsto
        (fun k ↦ toWeakSpace ℝ H (sragIterY f s α (fun n ↦ e n ω) (y₀ ω) k))
        atTop (𝓝 (toWeakSpace ℝ H (y_inf ω))) := by
  have hk2 : SatisfiesK2From K₀ ℱ μ s α e := hk2p.satisfiesK2From
  obtain ⟨hmd, -⟩ := satisfiesK2From_iff.mp hk2
  obtain ⟨hw₀_sm, hw₀_L2⟩ := sragIterW_zero_sm_and_memLp hf s α hy₀_sm hy₀_L2 hmd
  have : Nonempty {k : ℕ // 1 ≤ k} := ⟨⟨1, le_rfl⟩⟩
  have hs_inf' : 0 < ⨅ k : {k : ℕ // 1 ≤ k}, s k :=
    hs_inf.trans_le
      (le_ciInf fun ⟨k, _⟩ ↦ ciInf_le ⟨0, Set.forall_mem_range.mpr fun j ↦ (hs_mem j).1.le⟩ k)
  obtain ⟨y_inf, hy_meas, hy_min, hX_weak⟩ :=
    snagGenIter_claim3_from hf hy₀_sm hw₀_sm hy₀_L2 hw₀_L2
      (fun k _ ↦ hs_mem k) (hs_anti.antitoneOn (Set.Ici 1)) hs_inf' hK₀ hα_mem hk0 hk1p hk2p
  obtain ⟨-, hX_sum_diff, -⟩ :=
    snagGenIter_claim2_from hf hy₀_sm hw₀_sm hy₀_L2 hw₀_L2
      (fun k _ ↦ hs_mem k) (hs_anti.antitoneOn (Set.Ici 1)) hK₀
      (fun k hk ↦ (hα_mem k hk).1) hk0 hk1p hk2
  refine ⟨y_inf, hy_meas, hy_min, ?_⟩
  filter_upwards [hX_weak, hX_sum_diff] with ω hweakω hdiffω
  let y := sragIterY f s α (fun n ↦ e n ω) (y₀ ω)
  let x := snagGenIter f s α (fun n ↦ e n ω) (y₀ ω) (sragIterW f s α (fun n ↦ e n ω) (y₀ ω) 0)
  have hsq_zero : Tendsto (fun k ↦ ‖y k - x k‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (eventually_atTop.mpr ⟨K₀, fun k hk ↦ by
        have htk : 1 ≤ extrapWeight α k :=
          one_le_extrapWeight_of_nonneg fun j hj ↦ (hα_mem j (hk.trans hj)).1
        have hyx := pow_le_pow_left₀ (norm_nonneg _)
          (norm_sragIterY_sub_snagGenIter_le (f := f) (s := s) (α := α)
            (e := fun n ↦ e n ω) (y₀ := y₀ ω) (hK₀.trans hk) (hα_mem k hk)) 2
        exact hyx.trans (le_mul_of_one_le_left (sq_nonneg _) htk)⟩)
      hdiffω.tendsto_atTop_zero
  have hnorm_zero : Tendsto (fun k ↦ ‖y k - x k‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hdiff_zero : Tendsto (fun k ↦ y k - x k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hweakω ⊢
  intro φ
  have hφ_diff : Tendsto (fun k ↦ φ (y k - x k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using (φ.continuous.tendsto 0).comp hdiff_zero
  exact ((hweakω φ).add hφ_diff).congr' (Eventually.of_forall fun k ↦ by
    rw [← map_add, add_sub_cancel]) |> fun h ↦ by simpa only [add_zero] using h

/-- Almost-sure summability of `s_k t_{k+1} (f(y_k) - ⨅ z, f z)` and `t_k ‖y_k - y_{k-1}‖^2`
together with `o(1 / (s_k t_k^2))` suboptimality decay and `o(1 / t_k)` step-difference decay for
`(SRAG)_{\alpha_{k+1}}` (`sragIterY`) under `α_k ∈ [0, 1]`, `SatisfiesK0 α`, `SatisfiesK1Plus m α`,
and `SatisfiesK2Plus ℱ μ s α e`. Note that the divergence condition
`¬ Summable (fun k ↦ extrapWeight α (k + 1) / extrapWeight α k ^ 2)` holds automatically under
`α_k ≥ 0` and `SatisfiesK1Plus m α` via `not_summable_extrapWeight_succ_div_sq`. -/
theorem srag_summable_and_isLittleO {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L)
    {s α : ℕ → ℝ} {e : ℕ → Ω → H} {y₀ : Ω → H}
    (hy₀_sm : StronglyMeasurable[ℱ 0] y₀) (hy₀_L2 : MemLp y₀ 2 μ)
    (hs_mem : ∀ k, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : Antitone s)
    (hα_mem : ∀ k ≥ 1, α k ∈ Set.Icc 0 1) (hk0 : SatisfiesK0 α)
    {m : ℝ} (hk1p : SatisfiesK1Plus m α) (hk2p : SatisfiesK2Plus ℱ μ s α e) :
    let Y := fun k ω ↦ sragIterY f s α (fun n ↦ e n ω) (y₀ ω) k
    (∀ᵐ ω ∂μ, Summable fun k ↦ s k * extrapWeight α (k + 1) * (f (Y k ω) - ⨅ z, f z)) ∧
      (∀ᵐ ω ∂μ, (fun k ↦ f (Y k ω) - ⨅ z, f z) =o[atTop]
        (fun k ↦ 1 / (s k * extrapWeight α k ^ 2))) ∧
      (∀ᵐ ω ∂μ, Summable fun k ↦ extrapWeight α k * ‖Y k ω - Y (k - 1) ω‖ ^ 2) ∧
      (∀ᵐ ω ∂μ, (fun k ↦ ‖Y k ω - Y (k - 1) ω‖) =o[atTop]
        (fun k ↦ 1 / extrapWeight α k)) :=
  srag_convergence_from hf hy₀_sm hy₀_L2 hs_mem hs_anti le_rfl hα_mem
    (satisfiesK0From_iff.mpr (satisfiesK0_iff.mp hk0))
    (satisfiesK1PlusFrom_iff.mpr (satisfiesK1Plus_iff.mp hk1p)) (hk2p.satisfiesK2PlusFrom 1)

/-- Almost-sure weak convergence of `(SRAG)_{\alpha_{k+1}}` (`sragIterY`) to a Borel-measurable
`argmin f`-valued random variable on a separable Borel real Hilbert space under `0 < ⨅ k, s k`,
`α_k ∈ [0, 1]`, `SatisfiesK0 α`, `SatisfiesK1Plus m α`, and `SatisfiesK2Plus ℱ μ s α e`. -/
theorem srag_ae_tendsto_toWeakSpace [SecondCountableTopology H] [MeasurableSpace H]
    [BorelSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {s α : ℕ → ℝ} {e : ℕ → Ω → H}
    {y₀ : Ω → H} (hy₀_sm : StronglyMeasurable[ℱ 0] y₀) (hy₀_L2 : MemLp y₀ 2 μ)
    (hs_mem : ∀ k, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : Antitone s)
    (hs_inf : 0 < ⨅ k, s k) (hα_mem : ∀ k ≥ 1, α k ∈ Set.Icc 0 1)
    (hk0 : SatisfiesK0 α) {m : ℝ} (hk1p : SatisfiesK1Plus m α)
    (hk2p : SatisfiesK2Plus ℱ μ s α e) :
    ∃ y_inf : Ω → H, Measurable y_inf ∧ (∀ ω, IsMinOn f Set.univ (y_inf ω)) ∧
      ∀ᵐ ω ∂μ, Tendsto
        (fun k ↦ toWeakSpace ℝ H (sragIterY f s α (fun n ↦ e n ω) (y₀ ω) k))
        atTop (𝓝 (toWeakSpace ℝ H (y_inf ω))) :=
  srag_ae_tendsto_toWeakSpace_from hf hy₀_sm hy₀_L2 hs_mem hs_anti hs_inf le_rfl hα_mem
    (satisfiesK0From_iff.mpr (satisfiesK0_iff.mp hk0))
    (satisfiesK1PlusFrom_iff.mpr (satisfiesK1Plus_iff.mp hk1p)) (hk2p.satisfiesK2PlusFrom 1)

end StochasticRavine

end Papers.arxiv_2403_04860
