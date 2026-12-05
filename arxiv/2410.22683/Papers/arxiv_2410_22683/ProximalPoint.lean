module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng-Yi Liao, Lijun Ding, Yang Zheng,
   "Inexact Augmented Lagrangian Methods for Conic Programs: Quadratic Growth and Linear
   Convergence", arXiv:2410.22683v1, https://arxiv.org/abs/2410.22683v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition

import PaperLib.Optimization.MonotoneEquation.HalfspaceProjection
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Inexact Proximal Point Methods, Asymptotic Convergence, and Local Linear Convergence

This module formalizes the proximal-point foundations (`prop:property-proximal`, `eq:iPPM`,
`eq:stopping-1`, `eq:stopping-2`, `eq:QG`, `prop:convergence-ppm`, and the step-length estimate
analogous to `prop:consequence-stopping-b`) of Liao–Ding–Zheng (`arXiv:2410.22683v1`):

1. **Proximal step-length bound (`proximalMap_sub_norm_le_infDist`, `prop:property-proximal`)**:
   on any real Hilbert space `H`, for a proper lower semicontinuous convex functional
   `φ : H → EReal` with nonempty minimizer set `S = {z : H | IsMinOn φ Set.univ z}` and `α > 0`,
   `‖TauCeti.proximalMap φ α x - x‖ ≤ Metric.infDist x S`.
2. **Inexact stopping criteria and quadratic growth (`eq:stopping-1`, `eq:stopping-2`, `eq:QG`)**:
   `SatisfiesPPMStoppingA` (summable absolute errors `ε_k`), `SatisfiesPPMStoppingB` (summable
   relative errors `δ_k`), `norm_sub_le_div_infDist_of_stoppingB`, and `HasQuadraticGrowthOn`
   expressed directly in `EReal` arithmetic without `.toReal` truncation on `⊤`.
3. **Asymptotic convergence (`inexactPPM_asymptotic_convergence`, `prop:convergence-ppm`(a))**:
   under `SatisfiesPPMStoppingA` with step sizes bounded below by `c_inf > 0` in finite
   dimensions, the proximal residuals vanish (`tendsto_norm_sub_proximalMap_zero_of_stoppingA`) and
   the iterates converge to an optimal solution `x_inf ∈ S`.
4. **Local linear convergence (`inexactPPM_linear_convergence_at_limit`,
   `inexactPPM_linear_convergence`, `prop:convergence-ppm`(b))**: when `HasQuadraticGrowthOn φ U μq`
   holds on a neighborhood `U` of the limit `x_inf` (or of the entire solution set `S`), both
   stopping criteria together yield eventual linear contraction
   `dist(x_{k+1}, S) ≤ ((1 / √(c_k μq + 1) + 2 δ_k) / (1 - δ_k)) * dist(x_k, S)`.
5. **Counterexample to the single-point neighborhood condition
   (`inexactPPM_printed_neighborhood_counterexample`)**: the scalar functional
   `φ(t) = max(0, |t| - 1)^4` satisfies quadratic growth on `U = (-1/2, 1/2)` around `0 ∈ S`,
   while exact PPM from `x_0 = 2` converges sublinearly to `1 ∈ S` and violates the linear
   contraction bound for all `kHat`.

## Formalization Notes

In `arXiv:2410.22683v1`, `eq:QG` states quadratic growth on a neighborhood `U` of a single minimizer
`x★ ∈ S`, and `prop:convergence-ppm`(b) applies this condition without ensuring `x_inf ∈ U`.
`inexactPPM_printed_neighborhood_counterexample` exhibits a counterexample to that literal
statement, while `inexactPPM_linear_convergence_at_limit` and `inexactPPM_linear_convergence`
prove the repaired theorem when `U` is a neighborhood of `x_inf` or of `S`.
-/

@[expose] public section

namespace Papers.arxiv_2410_22683

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace NNReal

/-! ### Proximal Step-Length Bound (`prop:property-proximal`) -/

section ProximalStepBound

private lemma apply_mem_optSet_ne_top {H : Type*} {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) {z : H} (hz : z ∈ {w : H | IsMinOn φ Set.univ w}) :
    φ z ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hφ.exists_ne_top
  rw [Set.mem_ofPred_eq, isMinOn_univ_iff] at hz
  exact ne_top_of_le_ne_top hx₀ (hz x₀)

/-- **Proximal step-length bound** (`prop:property-proximal`): on a real Hilbert space `H`, for a
proper lower semicontinuous functional `φ : H → EReal` with convex epigraph and nonempty minimizer
set `S = {z : H | IsMinOn φ Set.univ z}`, every `α > 0` and `x : H` satisfy
`‖TauCeti.proximalMap φ α x - x‖ ≤ Metric.infDist x S`. -/
theorem proximalMap_sub_norm_le_infDist {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ)
    (hS : {z : H | IsMinOn φ Set.univ z}.Nonempty) {α : ℝ≥0} (hα : 0 < α) (x : H) :
    ‖TauCeti.proximalMap φ α x - x‖ ≤ Metric.infDist x {z : H | IsMinOn φ Set.univ z} := by
  refine (Metric.le_infDist hS).mpr fun z hz ↦ ?_
  have hz_top : φ z ≠ ⊤ := apply_mem_optSet_ne_top hφ hz
  have hp_top : φ (TauCeti.proximalMap φ α x) ≠ ⊤ :=
    TauCeti.apply_proximalMap_ne_top hφ hconv hlsc hα x
  have hmin_le : φ z ≤ φ (TauCeti.proximalMap φ α x) := by
    rw [Set.mem_ofPred_eq, isMinOn_univ_iff] at hz
    exact hz (TauCeti.proximalMap φ α x)
  have hreal_le : (φ z).toReal ≤ (φ (TauCeti.proximalMap φ α x)).toReal :=
    EReal.toReal_le_toReal hmin_le (hφ.ne_bot z) hp_top
  have henv_eq := TauCeti.moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hα x
  have henv_le := TauCeti.moreauEnvelope_add_div_le_toReal_add_div hφ hconv hlsc hα x hz_top
  have hα' : (0 : ℝ) < 2 * (α : ℝ) := mul_pos two_pos (NNReal.coe_pos.2 hα)
  have hdiv_le : ‖x - TauCeti.proximalMap φ α x‖ ^ 2 / (2 * (α : ℝ)) ≤
      ‖x - z‖ ^ 2 / (2 * (α : ℝ)) := by
    have hnn : 0 ≤ ‖z - TauCeti.proximalMap φ α x‖ ^ 2 / (2 * (α : ℝ)) := by positivity
    linarith
  have hsq_le : ‖x - TauCeti.proximalMap φ α x‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
    rwa [div_le_div_iff_of_pos_right hα'] at hdiv_le
  have hnorm_le : ‖x - TauCeti.proximalMap φ α x‖ ≤ ‖x - z‖ :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg ‖x - z‖]) (norm_nonneg _)).2
  simpa only [norm_sub_rev, dist_eq_norm] using hnorm_le

end ProximalStepBound

/-! ### Stopping Criteria and Quadratic Growth (`eq:stopping-1`, `eq:stopping-2`, `eq:QG`) -/

section Definitions

section StoppingCriteria

variable {H : Type*} [NormedAddCommGroup H]

/-- Summable absolute-error stopping criterion (`eq:stopping-1`) for the inexact proximal point
method `x (k + 1) ≈ proximalMap φ (c k) (x k)`: `ε k ≥ 0`, `Summable ε`, and
`‖x (k + 1) - proximalMap φ (c k) (x k)‖ ≤ ε k` for all `k`. -/
def SatisfiesPPMStoppingA (φ : H → EReal) (c : ℕ → ℝ≥0) (x : ℕ → H) (ε : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
    ∀ k, ‖x (k + 1) - TauCeti.proximalMap φ (c k) (x k)‖ ≤ ε k

/-- Unfolding identity for `SatisfiesPPMStoppingA`. -/
theorem satisfiesPPMStoppingA_def (φ : H → EReal) (c : ℕ → ℝ≥0) (x : ℕ → H) (ε : ℕ → ℝ) :
    SatisfiesPPMStoppingA φ c x ε =
      ((∀ k, 0 ≤ ε k) ∧ Summable ε ∧
        ∀ k, ‖x (k + 1) - TauCeti.proximalMap φ (c k) (x k)‖ ≤ ε k) :=
  rfl

/-- Characterization of `SatisfiesPPMStoppingA`. -/
@[simp]
theorem satisfiesPPMStoppingA_iff {φ : H → EReal} {c : ℕ → ℝ≥0} {x : ℕ → H} {ε : ℕ → ℝ} :
    SatisfiesPPMStoppingA φ c x ε ↔
      (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
        ∀ k, ‖x (k + 1) - TauCeti.proximalMap φ (c k) (x k)‖ ≤ ε k :=
  Iff.rfl

/-- Summable relative-error stopping criterion (`eq:stopping-2`) for the inexact proximal point
method: `δ k ≥ 0`, `Summable δ`, and
`‖x (k + 1) - proximalMap φ (c k) (x k)‖ ≤ δ k * ‖x (k + 1) - x k‖` for all `k`. -/
def SatisfiesPPMStoppingB (φ : H → EReal) (c : ℕ → ℝ≥0) (x : ℕ → H) (δ : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ δ k) ∧ Summable δ ∧
    ∀ k, ‖x (k + 1) - TauCeti.proximalMap φ (c k) (x k)‖ ≤ δ k * ‖x (k + 1) - x k‖

/-- Unfolding identity for `SatisfiesPPMStoppingB`. -/
theorem satisfiesPPMStoppingB_def (φ : H → EReal) (c : ℕ → ℝ≥0) (x : ℕ → H) (δ : ℕ → ℝ) :
    SatisfiesPPMStoppingB φ c x δ =
      ((∀ k, 0 ≤ δ k) ∧ Summable δ ∧
        ∀ k, ‖x (k + 1) - TauCeti.proximalMap φ (c k) (x k)‖ ≤ δ k * ‖x (k + 1) - x k‖) :=
  rfl

/-- Characterization of `SatisfiesPPMStoppingB`. -/
@[simp]
theorem satisfiesPPMStoppingB_iff {φ : H → EReal} {c : ℕ → ℝ≥0} {x : ℕ → H} {δ : ℕ → ℝ} :
    SatisfiesPPMStoppingB φ c x δ ↔
      (∀ k, 0 ≤ δ k) ∧ Summable δ ∧
        ∀ k, ‖x (k + 1) - TauCeti.proximalMap φ (c k) (x k)‖ ≤ δ k * ‖x (k + 1) - x k‖ :=
  Iff.rfl

end StoppingCriteria

section QuadraticGrowth

variable {H : Type*} [PseudoMetricSpace H]

/-- Quadratic growth (`eq:QG`) of `φ : H → EReal` on `U : Set H` with parameter `μq > 0`:
for every `z ∈ U` and every global minimizer `xStar` of `φ`,
`φ xStar + (μq / 2) * dist(z, S)^2 ≤ φ z` in `EReal`. -/
def HasQuadraticGrowthOn (φ : H → EReal) (U : Set H) (μq : ℝ) : Prop :=
  0 < μq ∧ ∀ z ∈ U, ∀ xStar ∈ {x : H | IsMinOn φ Set.univ x},
    φ xStar + ((μq / 2 * Metric.infDist z {x : H | IsMinOn φ Set.univ x} ^ 2 : ℝ) : EReal) ≤
      φ z

/-- Unfolding identity for `HasQuadraticGrowthOn`. -/
theorem hasQuadraticGrowthOn_def (φ : H → EReal) (U : Set H) (μq : ℝ) :
    HasQuadraticGrowthOn φ U μq =
      (0 < μq ∧ ∀ z ∈ U, ∀ xStar ∈ {x : H | IsMinOn φ Set.univ x},
        φ xStar + ((μq / 2 * Metric.infDist z {x : H | IsMinOn φ Set.univ x} ^ 2 : ℝ) : EReal) ≤
          φ z) :=
  rfl

/-- Characterization of `HasQuadraticGrowthOn`. -/
@[simp]
theorem hasQuadraticGrowthOn_iff {φ : H → EReal} {U : Set H} {μq : ℝ} :
    HasQuadraticGrowthOn φ U μq ↔
      0 < μq ∧ ∀ z ∈ U, ∀ xStar ∈ {x : H | IsMinOn φ Set.univ x},
        φ xStar + ((μq / 2 * Metric.infDist z {x : H | IsMinOn φ Set.univ x} ^ 2 : ℝ) : EReal) ≤
          φ z :=
  Iff.rfl

end QuadraticGrowth

/-- Step-length bound from relative stopping criterion (`prop:consequence-stopping-b`): when
`SatisfiesPPMStoppingB φ c x δ` holds and `δ k < 1`,
`‖x (k + 1) - x k‖ ≤ (1 / (1 - δ k)) * Metric.infDist (x k) S`. -/
theorem norm_sub_le_div_infDist_of_stoppingB {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (hS : {z : H | IsMinOn φ Set.univ z}.Nonempty)
    {c : ℕ → ℝ≥0} (hc : ∀ k, 0 < c k) {x : ℕ → H} {δ : ℕ → ℝ}
    (hB : SatisfiesPPMStoppingB φ c x δ) {k : ℕ} (hδ : δ k < 1) :
    ‖x (k + 1) - x k‖ ≤
      (1 / (1 - δ k)) * Metric.infDist (x k) {z : H | IsMinOn φ Set.univ z} := by
  set p := TauCeti.proximalMap φ (c k) (x k)
  have htri : ‖x (k + 1) - x k‖ ≤ ‖x (k + 1) - p‖ + ‖p - x k‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x (k + 1) - p) (p - x k)
  have hstop : ‖x (k + 1) - p‖ ≤ δ k * ‖x (k + 1) - x k‖ := hB.2.2 k
  have hprox : ‖p - x k‖ ≤ Metric.infDist (x k) {z : H | IsMinOn φ Set.univ z} :=
    proximalMap_sub_norm_le_infDist hφ hconv hlsc hS (hc k) (x k)
  have hpos : 0 < 1 - δ k := sub_pos.mpr hδ
  have hmul : (1 - δ k) * ‖x (k + 1) - x k‖ ≤
      Metric.infDist (x k) {z : H | IsMinOn φ Set.univ z} := by linarith
  calc ‖x (k + 1) - x k‖
      ≤ Metric.infDist (x k) {z : H | IsMinOn φ Set.univ z} / (1 - δ k) :=
          (le_div_iff₀ hpos).2 (by linarith)
    _ = (1 / (1 - δ k)) * Metric.infDist (x k) {z : H | IsMinOn φ Set.univ z} := by ring

end Definitions

/-! ### Asymptotic Convergence (`lemma:convergence-ppm`(a)) -/

section AsymptoticConvergence

private lemma norm_sub_le_add_sum_Ico_of_stoppingA {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {c : ℕ → ℝ≥0} (hc : ∀ k, 0 < c k)
    {x : ℕ → H} {ε : ℕ → ℝ} (hA : SatisfiesPPMStoppingA φ c x ε)
    {z : H} (hz : z ∈ {w : H | IsMinOn φ Set.univ w}) :
    ∀ {n m : ℕ}, n ≤ m → ‖x m - z‖ ≤ ‖x n - z‖ + ∑ j ∈ Finset.Ico n m, ε j := by
  have hstep (k : ℕ) : ‖x (k + 1) - z‖ ≤ ‖x k - z‖ + ε k := by
    have hpz : TauCeti.proximalMap φ (c k) z = z :=
      (TauCeti.proximalMap_eq_self_iff_isMinOn hφ hconv hlsc (hc k) z).2 hz
    have hfirm := TauCeti.norm_proximalMap_sub_sq_add_norm_sub_sq_le hφ hconv hlsc (hc k) (x k) z
    rw [hpz, sub_self, sub_zero] at hfirm
    have hprox_le : ‖TauCeti.proximalMap φ (c k) (x k) - z‖ ≤ ‖x k - z‖ :=
      (abs_le_of_sq_le_sq'
        (by nlinarith [sq_nonneg ‖x k - TauCeti.proximalMap φ (c k) (x k)‖])
        (norm_nonneg _)).2
    have htri : ‖x (k + 1) - z‖ ≤
        ‖x (k + 1) - TauCeti.proximalMap φ (c k) (x k)‖ +
          ‖TauCeti.proximalMap φ (c k) (x k) - z‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (x (k + 1) - TauCeti.proximalMap φ (c k) (x k))
          (TauCeti.proximalMap φ (c k) (x k) - z)
    linarith [hA.2.2 k]
  intro n m hnm
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm]
      linarith [hstep m]

/-- Under `SatisfiesPPMStoppingA` on a Hilbert space `H` with `0 < c k`, the proximal residual
`‖x k - TauCeti.proximalMap φ (c k) (x k)‖` converges to `0`. -/
theorem tendsto_norm_sub_proximalMap_zero_of_stoppingA {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (hS : {z : H | IsMinOn φ Set.univ z}.Nonempty)
    {c : ℕ → ℝ≥0} (hc : ∀ k, 0 < c k) {x : ℕ → H} {ε : ℕ → ℝ}
    (hA : SatisfiesPPMStoppingA φ c x ε) :
    Tendsto (fun k ↦ ‖x k - TauCeti.proximalMap φ (c k) (x k)‖) atTop (𝓝 0) := by
  obtain ⟨z, hz⟩ := hS
  let Esum : ℝ := ∑' j, ε j
  let M : ℝ := ‖x 0 - z‖ + Esum
  have hε_sum_le (N : ℕ) : ∑ j ∈ Finset.range N, ε j ≤ Esum :=
    hA.2.1.sum_le_tsum (Finset.range N) fun j _ ↦ hA.1 j
  have hx_bd (k : ℕ) : ‖x k - z‖ ≤ M := by
    have h0 := norm_sub_le_add_sum_Ico_of_stoppingA hφ hconv hlsc hc hA hz (Nat.zero_le k)
    rw [Nat.Ico_zero_eq_range] at h0
    linarith [hε_sum_le k]
  have hres_sq (k : ℕ) :
      ‖x k - TauCeti.proximalMap φ (c k) (x k)‖ ^ 2 ≤
        ‖x k - z‖ ^ 2 - ‖x (k + 1) - z‖ ^ 2 + (2 * M + Esum) * ε k := by
    have hpz : TauCeti.proximalMap φ (c k) z = z :=
      (TauCeti.proximalMap_eq_self_iff_isMinOn hφ hconv hlsc (hc k) z).2 hz
    have hfirm := TauCeti.norm_proximalMap_sub_sq_add_norm_sub_sq_le hφ hconv hlsc (hc k) (x k) z
    rw [hpz, sub_self, sub_zero] at hfirm
    have hp_bd : ‖TauCeti.proximalMap φ (c k) (x k) - z‖ ≤ M := by
      have hp_le : ‖TauCeti.proximalMap φ (c k) (x k) - z‖ ≤ ‖x k - z‖ :=
        (abs_le_of_sq_le_sq'
          (by nlinarith [sq_nonneg ‖x k - TauCeti.proximalMap φ (c k) (x k)‖])
          (norm_nonneg _)).2
      exact hp_le.trans (hx_bd k)
    have htri : ‖x (k + 1) - z‖ ≤
        ‖TauCeti.proximalMap φ (c k) (x k) - z‖ + ε k := by
      have h1 := norm_add_le (x (k + 1) - TauCeti.proximalMap φ (c k) (x k))
        (TauCeti.proximalMap φ (c k) (x k) - z)
      rw [sub_add_sub_cancel] at h1
      linarith [hA.2.2 k]
    have hsq_next : ‖x (k + 1) - z‖ ^ 2 ≤
        (‖TauCeti.proximalMap φ (c k) (x k) - z‖ + ε k) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hε_le_tsum : ε k ≤ Esum := hA.2.1.le_tsum k fun j _ ↦ hA.1 j
    have hε_sq : ε k ^ 2 ≤ Esum * ε k := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hε_le_tsum (hA.1 k)
    have hcross : 2 * ε k * ‖TauCeti.proximalMap φ (c k) (x k) - z‖ ≤ 2 * M * ε k := by
      nlinarith [hA.1 k]
    linarith [hfirm, hsq_next, hε_sq, hcross]
  have hrange_le (N : ℕ) :
      ∑ k ∈ Finset.range N, ‖x k - TauCeti.proximalMap φ (c k) (x k)‖ ^ 2 ≤
        ‖x 0 - z‖ ^ 2 + (2 * M + Esum) * Esum := by
    have htel : ∑ k ∈ Finset.range N, (‖x k - z‖ ^ 2 - ‖x (k + 1) - z‖ ^ 2) =
        ‖x 0 - z‖ ^ 2 - ‖x N - z‖ ^ 2 :=
      Finset.sum_range_sub' (fun k ↦ ‖x k - z‖ ^ 2) N
    have hsum_le :
        ∑ k ∈ Finset.range N, ‖x k - TauCeti.proximalMap φ (c k) (x k)‖ ^ 2 ≤
          ∑ k ∈ Finset.range N,
            ((‖x k - z‖ ^ 2 - ‖x (k + 1) - z‖ ^ 2) + (2 * M + Esum) * ε k) :=
      Finset.sum_le_sum fun k _ ↦ hres_sq k
    rw [Finset.sum_add_distrib, htel, ← Finset.mul_sum] at hsum_le
    have hME_nn : 0 ≤ 2 * M + Esum := by
      have h0 : 0 ≤ Esum := tsum_nonneg hA.1
      have hM : 0 ≤ M := by linarith [norm_nonneg (x 0 - z)]
      linarith
    have hterm : (2 * M + Esum) * ∑ j ∈ Finset.range N, ε j ≤ (2 * M + Esum) * Esum :=
      mul_le_mul_of_nonneg_left (hε_sum_le N) hME_nn
    linarith [sq_nonneg ‖x N - z‖]
  have hs_sq : Summable (fun k ↦ ‖x k - TauCeti.proximalMap φ (c k) (x k)‖ ^ 2) :=
    summable_of_sum_range_le (fun k ↦ sq_nonneg _) hrange_le
  have hlim_sq : Tendsto (fun k ↦ ‖x k - TauCeti.proximalMap φ (c k) (x k)‖ ^ 2) atTop (𝓝 0) :=
    hs_sq.tendsto_atTop_zero
  have hsqrt :
      Tendsto (fun k ↦ Real.sqrt (‖x k - TauCeti.proximalMap φ (c k) (x k)‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hlim_sq
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

private lemma mem_optSet_of_subseq_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {c : ℕ → ℝ≥0} (hc : ∀ k, 0 < c k)
    {x : ℕ → H} {ψ : ℕ → ℕ} {x_inf : H}
    (hp_lim : Tendsto (fun k ↦ TauCeti.proximalMap φ (c (ψ k)) (x (ψ k))) atTop (𝓝 x_inf))
    (hv_lim : Tendsto (fun k ↦ (c (ψ k) : ℝ)⁻¹ •
      (x (ψ k) - TauCeti.proximalMap φ (c (ψ k)) (x (ψ k)))) atTop (𝓝 0)) :
    x_inf ∈ {z : H | IsMinOn φ Set.univ z} := by
  rw [Set.mem_ofPred_eq, isMinOn_univ_iff]
  intro z
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hzr, hr_inf⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have hev_gt : ∀ᶠ k in atTop, (r : EReal) < φ (TauCeti.proximalMap φ (c (ψ k)) (x (ψ k))) :=
    hp_lim.eventually ((hlsc.isOpen_preimage (r : EReal)).mem_nhds hr_inf)
  have hz_top : φ z ≠ ⊤ := ne_top_of_lt (hlt.trans_le le_top)
  have hz_coe : ((φ z).toReal : EReal) = φ z := EReal.coe_toReal hz_top (hφ.ne_bot z)
  have hzr_real : (φ z).toReal < r := by rwa [← hz_coe, EReal.coe_lt_coe_iff] at hzr
  have hev_le : ∀ᶠ k in atTop,
      r + ⟪z - TauCeti.proximalMap φ (c (ψ k)) (x (ψ k)),
        (c (ψ k) : ℝ)⁻¹ • (x (ψ k) - TauCeti.proximalMap φ (c (ψ k)) (x (ψ k)))⟫_ℝ ≤
        (φ z).toReal := by
    refine hev_gt.mono fun k hk ↦ ?_
    have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc (hc (ψ k)) (x (ψ k))
    have hle := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hsub z
    rw [innerₗ_apply_apply] at hle
    have hchain : (r : EReal) +
        (⟪z - TauCeti.proximalMap φ (c (ψ k)) (x (ψ k)),
          (c (ψ k) : ℝ)⁻¹ • (x (ψ k) - TauCeti.proximalMap φ (c (ψ k)) (x (ψ k)))⟫_ℝ : EReal) ≤
        ((φ z).toReal : EReal) := by
      rw [hz_coe]
      exact (add_le_add hk.le le_rfl).trans hle
    rwa [← EReal.coe_add, EReal.coe_le_coe_iff] at hchain
  have hinner_lim : Tendsto (fun k ↦
      r + ⟪z - TauCeti.proximalMap φ (c (ψ k)) (x (ψ k)),
        (c (ψ k) : ℝ)⁻¹ • (x (ψ k) - TauCeti.proximalMap φ (c (ψ k)) (x (ψ k)))⟫_ℝ)
      atTop (𝓝 (r + ⟪z - x_inf, 0⟫_ℝ)) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.sub hp_lim).inner hv_lim)
  rw [inner_zero_right, add_zero] at hinner_lim
  exact absurd (le_of_tendsto hinner_lim hev_le) (not_le_of_gt hzr_real)

/-- **Asymptotic convergence of inexact PPM** (`lemma:convergence-ppm`(a)): in a finite-dimensional
real inner product space `H`, if `φ : H → EReal` is proper, lower semicontinuous, and convex with
nonempty minimizer set `S`, the step sizes satisfy `0 < c_inf ≤ c k`, and `x` satisfies
`SatisfiesPPMStoppingA φ c x ε`, then `x` converges to some optimal solution `x_inf ∈ S`. -/
theorem inexactPPM_asymptotic_convergence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (hS : {z : H | IsMinOn φ Set.univ z}.Nonempty)
    {c : ℕ → ℝ≥0} {c_inf : ℝ≥0} (hc_pos : 0 < c_inf) (hc_lb : ∀ k, c_inf ≤ c k)
    {x : ℕ → H} {ε : ℕ → ℝ} (hA : SatisfiesPPMStoppingA φ c x ε) :
    ∃ x_inf ∈ {z : H | IsMinOn φ Set.univ z}, Tendsto x atTop (𝓝 x_inf) := by
  have hc (k : ℕ) : 0 < c k := lt_of_lt_of_le hc_pos (hc_lb k)
  obtain ⟨z₀, hz₀⟩ := hS
  let R : ℝ := ‖x 0 - z₀‖ + ∑' j, ε j
  have hx_ball (k : ℕ) : x k ∈ Metric.closedBall z₀ R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h0 := norm_sub_le_add_sum_Ico_of_stoppingA hφ hconv hlsc hc hA hz₀ (Nat.zero_le k)
    rw [Nat.Ico_zero_eq_range] at h0
    linarith [hA.2.1.sum_le_tsum (Finset.range k) fun j _ ↦ hA.1 j]
  obtain ⟨x_inf, -, ψ, hψ_mono, hx_sub⟩ := (isCompact_closedBall z₀ R).tendsto_subseq hx_ball
  have hres_lim : Tendsto (fun k ↦ x k - TauCeti.proximalMap φ (c k) (x k)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2
      (tendsto_norm_sub_proximalMap_zero_of_stoppingA hφ hconv hlsc ⟨z₀, hz₀⟩ hc hA)
  have hp_sub : Tendsto (fun k ↦ TauCeti.proximalMap φ (c (ψ k)) (x (ψ k))) atTop (𝓝 x_inf) := by
    have hsub :
        Tendsto (fun k ↦ x (ψ k) - (x (ψ k) - TauCeti.proximalMap φ (c (ψ k)) (x (ψ k))))
          atTop (𝓝 (x_inf - 0)) :=
      hx_sub.sub (hres_lim.comp hψ_mono.tendsto_atTop)
    simpa only [sub_sub_cancel, sub_zero] using hsub
  have hv_norm_le (k : ℕ) :
      ‖(c k : ℝ)⁻¹ • (x k - TauCeti.proximalMap φ (c k) (x k))‖ ≤
        (c_inf : ℝ)⁻¹ * ‖x k - TauCeti.proximalMap φ (c k) (x k)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (NNReal.coe_nonneg _))]
    have hc_inf' : (0 : ℝ) < c_inf := NNReal.coe_pos.2 hc_pos
    have hc_le' : (c_inf : ℝ) ≤ (c k : ℝ) := NNReal.coe_le_coe.2 (hc_lb k)
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (NNReal.coe_pos.2 (hc k)) hc_inf').2 hc_le')
      (norm_nonneg _)
  have hv_lim : Tendsto (fun k ↦ (c (ψ k) : ℝ)⁻¹ •
      (x (ψ k) - TauCeti.proximalMap φ (c (ψ k)) (x (ψ k)))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ hv_norm_le (ψ k)) ?_
    have h0 := (tendsto_norm_sub_proximalMap_zero_of_stoppingA hφ hconv hlsc ⟨z₀, hz₀⟩ hc hA).comp
      hψ_mono.tendsto_atTop
    have hmul :
        Tendsto (fun k ↦ (c_inf : ℝ)⁻¹ *
          ‖x (ψ k) - TauCeti.proximalMap φ (c (ψ k)) (x (ψ k))‖)
          atTop (𝓝 ((c_inf : ℝ)⁻¹ * 0)) :=
      tendsto_const_nhds.mul h0
    simpa only [mul_zero] using hmul
  have hx_inf_mem : x_inf ∈ {z : H | IsMinOn φ Set.univ z} :=
    mem_optSet_of_subseq_tendsto hφ hconv hlsc hc hp_sub hv_lim
  refine ⟨x_inf, hx_inf_mem, Metric.tendsto_atTop.2 fun η hη ↦ ?_⟩
  have hη2 : 0 < η / 2 := half_pos hη
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hA.2.1.hasSum.tendsto_sum_nat (η / 2) hη2
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hx_sub (η / 2) hη2
  let k₀ : ℕ := max K N₁
  refine ⟨ψ k₀, fun m hm ↦ ?_⟩
  have hk₀_le_n : N₁ ≤ ψ k₀ := (le_max_right K N₁).trans (hψ_mono.id_le k₀)
  have hsum_tail : ∑ j ∈ Finset.Ico (ψ k₀) m, ε j < η / 2 := by
    rw [Finset.sum_Ico_eq_sub _ hm]
    have hm_le : ∑ j ∈ Finset.range m, ε j ≤ ∑' j, ε j :=
      hA.2.1.sum_le_tsum (Finset.range m) fun j _ ↦ hA.1 j
    have hdist_N₁ := hN₁ (ψ k₀) hk₀_le_n
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2
      (hA.2.1.sum_le_tsum (Finset.range (ψ k₀)) fun j _ ↦ hA.1 j))] at hdist_N₁
    linarith
  have hψ_close : ‖x (ψ k₀) - x_inf‖ < η / 2 := by
    simpa only [Function.comp_apply, dist_eq_norm] using hK k₀ (le_max_left K N₁)
  have hbound := norm_sub_le_add_sum_Ico_of_stoppingA hφ hconv hlsc hc hA hx_inf_mem hm
  rw [dist_eq_norm]
  linarith

end AsymptoticConvergence

/-! ### Local Linear Convergence (`lemma:convergence-ppm`(b), Repaired) -/

section LinearConvergence

private lemma isClosed_optSet {H : Type*} [TopologicalSpace H] {φ : H → EReal}
    (hlsc : LowerSemicontinuous φ) (hS : {z : H | IsMinOn φ Set.univ z}.Nonempty) :
    IsClosed {z : H | IsMinOn φ Set.univ z} := by
  obtain ⟨z₀, hz₀⟩ := hS
  have heq : {z : H | IsMinOn φ Set.univ z} = φ ⁻¹' Set.Iic (φ z₀) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, isMinOn_univ_iff] at hz₀ ⊢
    exact ⟨fun hz ↦ hz z₀, fun hle w ↦ hle.trans (hz₀ w)⟩
  rw [heq]
  exact (lowerSemicontinuous_iff_isClosed_preimage.1 hlsc) (φ z₀)

private lemma convex_optSet {H : Type*} [AddCommMonoid H] [SMul ℝ H] {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hS : {z : H | IsMinOn φ Set.univ z}.Nonempty) :
    Convex ℝ {z : H | IsMinOn φ Set.univ z} := by
  obtain ⟨z₀, hz₀⟩ := hS
  have hz₀_top : φ z₀ ≠ ⊤ := apply_mem_optSet_ne_top hφ hz₀
  have hz₀_coe : ((φ z₀).toReal : EReal) = φ z₀ := EReal.coe_toReal hz₀_top (hφ.ne_bot z₀)
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, isMinOn_univ_iff] at hx hy hz₀ ⊢
  have hx_epi : (x, (φ z₀).toReal) ∈ {p : H × ℝ | φ p.1 ≤ p.2} := by
    rw [Set.mem_ofPred_eq, hz₀_coe]; exact hx z₀
  have hy_epi : (y, (φ z₀).toReal) ∈ {p : H × ℝ | φ p.1 ≤ p.2} := by
    rw [Set.mem_ofPred_eq, hz₀_coe]; exact hy z₀
  have hcomb := hconv hx_epi hy_epi ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul] at hcomb
  have hrhs : a * (φ z₀).toReal + b * (φ z₀).toReal = (φ z₀).toReal := by
    rw [← add_mul, hab, one_mul]
  rw [hrhs, hz₀_coe] at hcomb
  intro w
  exact hcomb.trans (hz₀ w)

private lemma infDist_proximalMap_le_of_quadraticGrowth {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (hS : {z : H | IsMinOn φ Set.univ z}.Nonempty)
    {U : Set H} {μq : ℝ} (hQG : HasQuadraticGrowthOn φ U μq)
    {α : ℝ≥0} (hα : 0 < α) {x : H} (hpU : TauCeti.proximalMap φ α x ∈ U) :
    Metric.infDist (TauCeti.proximalMap φ α x) {z : H | IsMinOn φ Set.univ z} ≤
      (1 / Real.sqrt ((α : ℝ) * μq + 1)) *
        Metric.infDist x {z : H | IsMinOn φ Set.univ z} := by
  let S : Set H := {z : H | IsMinOn φ Set.univ z}
  let p : H := TauCeti.proximalMap φ α x
  let z := GameTheory.hilbertProjection S hS (isClosed_optSet hlsc hS).isComplete
    (convex_optSet hφ hconv hS) x
  have hzS : z ∈ S :=
    GameTheory.hilbertProjection_mem S hS (isClosed_optSet hlsc hS).isComplete
      (convex_optSet hφ hconv hS) x
  have hx_dist : Metric.infDist x S = ‖x - z‖ :=
    MonotoneEquation.infDist_eq_norm_sub_hilbertProjection hS
      (isClosed_optSet hlsc hS).isComplete (convex_optSet hφ hconv hS) x
  have hp_top : φ p ≠ ⊤ := TauCeti.apply_proximalMap_ne_top hφ hconv hlsc hα x
  have hz_top : φ z ≠ ⊤ := apply_mem_optSet_ne_top hφ hzS
  have hprox := TauCeti.apply_proximalMap_add_add_le_apply_add hφ hconv hlsc hα x z
  rw [← EReal.coe_toReal hp_top (hφ.ne_bot p), ← EReal.coe_toReal hz_top (hφ.ne_bot z),
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hprox
  have hqg := hQG.2 p hpU z hzS
  rw [← EReal.coe_toReal hz_top (hφ.ne_bot z), ← EReal.coe_toReal hp_top (hφ.ne_bot p),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hqg
  have hdist_p_le : Metric.infDist p S ≤ ‖z - p‖ := by
    simpa only [dist_eq_norm, norm_sub_rev] using Metric.infDist_le_dist_of_mem (x := p) hzS
  have hsq_p_le : Metric.infDist p S ^ 2 ≤ ‖z - p‖ ^ 2 :=
    pow_le_pow_left₀ Metric.infDist_nonneg hdist_p_le 2
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.2 hα
  have h2α : (0 : ℝ) < 2 * (α : ℝ) := mul_pos two_pos hα'
  have hdiv_sq : Metric.infDist p S ^ 2 / (2 * (α : ℝ)) ≤ ‖z - p‖ ^ 2 / (2 * (α : ℝ)) :=
    div_le_div_of_nonneg_right hsq_p_le h2α.le
  have hstep1 : μq / 2 * Metric.infDist p S ^ 2 + Metric.infDist p S ^ 2 / (2 * (α : ℝ)) ≤
      ‖x - z‖ ^ 2 / (2 * (α : ℝ)) := by
    have hxp_nn : 0 ≤ ‖x - p‖ ^ 2 / (2 * (α : ℝ)) := by positivity
    linarith
  have hstep2 : ((α : ℝ) * μq + 1) * Metric.infDist p S ^ 2 ≤ ‖x - z‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hstep1 h2α.le
    have hlhs : 2 * (α : ℝ) * (μq / 2 * Metric.infDist p S ^ 2 +
        Metric.infDist p S ^ 2 / (2 * (α : ℝ))) =
        ((α : ℝ) * μq + 1) * Metric.infDist p S ^ 2 := by field_simp
    have hrhs : 2 * (α : ℝ) * (‖x - z‖ ^ 2 / (2 * (α : ℝ))) = ‖x - z‖ ^ 2 := by field_simp
    linarith
  have hden_pos : 0 < (α : ℝ) * μq + 1 := by nlinarith [hQG.1, hα']
  have hdiv : Metric.infDist p S ^ 2 ≤
      ((1 / Real.sqrt ((α : ℝ) * μq + 1)) * Metric.infDist x S) ^ 2 := by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hden_pos.le, one_div, inv_mul_eq_div,
      le_div_iff₀ hden_pos, hx_dist]
    linarith
  exact (abs_le_of_sq_le_sq' (by linarith [sq_nonneg ((1 / Real.sqrt ((α : ℝ) * μq + 1)) *
    Metric.infDist x S)]) (mul_nonneg (one_div_nonneg.2 (Real.sqrt_nonneg _))
      Metric.infDist_nonneg)).2

/-- **Local linear convergence of inexact PPM at the limit** (`lemma:convergence-ppm`(b),
repaired neighborhood): on a real Hilbert space `H`, if `x` converges to `x_inf`, `U` is a
neighborhood of `x_inf` on which `φ` satisfies quadratic growth with constant `μq > 0`, and both
`SatisfiesPPMStoppingA` and `SatisfiesPPMStoppingB` hold with `0 < c k`, then eventually `δ k < 1`
and `dist(x_{k+1}, S) ≤ ((1 / √(c_k μq + 1) + 2 δ_k) / (1 - δ_k)) * dist(x_k, S)`. -/
theorem inexactPPM_linear_convergence_at_limit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (hS : {z : H | IsMinOn φ Set.univ z}.Nonempty)
    {c : ℕ → ℝ≥0} (hc : ∀ k, 0 < c k) {x : ℕ → H} {ε δ : ℕ → ℝ}
    (hA : SatisfiesPPMStoppingA φ c x ε) (hB : SatisfiesPPMStoppingB φ c x δ)
    {x_inf : H} (hx_lim : Tendsto x atTop (𝓝 x_inf)) {U : Set H} {μq : ℝ}
    (hU : U ∈ 𝓝 x_inf) (hQG : HasQuadraticGrowthOn φ U μq) :
    ∃ kHat > 0, ∀ k ≥ kHat, δ k < 1 ∧
      Metric.infDist (x (k + 1)) {z : H | IsMinOn φ Set.univ z} ≤
        ((1 / Real.sqrt ((c k : ℝ) * μq + 1) + 2 * δ k) / (1 - δ k)) *
          Metric.infDist (x k) {z : H | IsMinOn φ Set.univ z} := by
  have hres_lim : Tendsto (fun k ↦ x k - TauCeti.proximalMap φ (c k) (x k)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2
      (tendsto_norm_sub_proximalMap_zero_of_stoppingA hφ hconv hlsc hS hc hA)
  have hp_lim : Tendsto (fun k ↦ TauCeti.proximalMap φ (c k) (x k)) atTop (𝓝 x_inf) := by
    simpa only [sub_sub_cancel, sub_zero] using hx_lim.sub hres_lim
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (hp_lim.eventually hU)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.1
    (hB.2.1.tendsto_atTop_zero.eventually (Iio_mem_nhds zero_lt_one))
  refine ⟨max (max K₁ K₂) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun k hk ↦ ?_⟩
  have hpU : TauCeti.proximalMap φ (c k) (x k) ∈ U :=
    hK₁ k ((le_max_left K₁ K₂).trans ((le_max_left _ 1).trans hk))
  have hδ : δ k < 1 := hK₂ k ((le_max_right K₁ K₂).trans ((le_max_left _ 1).trans hk))
  refine ⟨hδ, ?_⟩
  let S : Set H := {z : H | IsMinOn φ Set.univ z}
  let p : H := TauCeti.proximalMap φ (c k) (x k)
  let θ : ℝ := 1 / Real.sqrt ((c k : ℝ) * μq + 1)
  have hpos : 0 < 1 - δ k := sub_pos.mpr hδ
  have hstep_B := norm_sub_le_div_infDist_of_stoppingB hφ hconv hlsc hS hc hB hδ
  have hxp : ‖x (k + 1) - p‖ ≤ (δ k / (1 - δ k)) * Metric.infDist (x k) S := by
    have hmul := mul_le_mul_of_nonneg_left hstep_B (hB.1 k)
    calc ‖x (k + 1) - p‖
        ≤ δ k * ‖x (k + 1) - x k‖ := hB.2.2 k
      _ ≤ δ k * ((1 / (1 - δ k)) * Metric.infDist (x k) S) := hmul
      _ = (δ k / (1 - δ k)) * Metric.infDist (x k) S := by ring
  have hp_dist : Metric.infDist p S ≤ θ * Metric.infDist (x k) S :=
    infDist_proximalMap_le_of_quadraticGrowth hφ hconv hlsc hS hQG (hc k) hpU
  have htri_dist : Metric.infDist (x (k + 1)) S ≤ ‖x (k + 1) - p‖ + Metric.infDist p S := by
    simpa only [dist_eq_norm, add_comm] using Metric.infDist_le_infDist_add_dist (x := x (k + 1))
      (y := p) (s := S)
  have hθ_pos : 0 < θ :=
    one_div_pos.2 (Real.sqrt_pos.2 (by nlinarith [hQG.1, NNReal.coe_nonneg (c k)]))
  have hcoeff : θ + δ k / (1 - δ k) ≤ (θ + 2 * δ k) / (1 - δ k) := by
    rw [le_div_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
    nlinarith [hB.1 k, hθ_pos]
  calc Metric.infDist (x (k + 1)) S
      ≤ (δ k / (1 - δ k)) * Metric.infDist (x k) S + θ * Metric.infDist (x k) S := by linarith
    _ = (θ + δ k / (1 - δ k)) * Metric.infDist (x k) S := by ring
    _ ≤ ((θ + 2 * δ k) / (1 - δ k)) * Metric.infDist (x k) S :=
        mul_le_mul_of_nonneg_right hcoeff Metric.infDist_nonneg

/-- **Local linear convergence of inexact PPM on a neighborhood of `S`**
(`lemma:convergence-ppm`(b)): in a finite-dimensional real inner product space `H`, if
`S = {z : H | IsMinOn φ Set.univ z}` is nonempty and contained in `interior U` where
`HasQuadraticGrowthOn φ U μq`, the step sizes satisfy `0 < c_inf ≤ c k`, and `x` satisfies both
`SatisfiesPPMStoppingA` and `SatisfiesPPMStoppingB`, then eventually `δ k < 1` and
`dist(x_{k+1}, S) ≤ ((1 / √(c_k μq + 1) + 2 δ_k) / (1 - δ_k)) * dist(x_k, S)`. -/
theorem inexactPPM_linear_convergence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (hS : {z : H | IsMinOn φ Set.univ z}.Nonempty)
    {c : ℕ → ℝ≥0} {c_inf : ℝ≥0} (hc_pos : 0 < c_inf) (hc_lb : ∀ k, c_inf ≤ c k)
    {x : ℕ → H} {ε δ : ℕ → ℝ} (hA : SatisfiesPPMStoppingA φ c x ε)
    (hB : SatisfiesPPMStoppingB φ c x δ) {U : Set H} {μq : ℝ}
    (hU : {z : H | IsMinOn φ Set.univ z} ⊆ interior U)
    (hQG : HasQuadraticGrowthOn φ U μq) :
    ∃ kHat > 0, ∀ k ≥ kHat, δ k < 1 ∧
      Metric.infDist (x (k + 1)) {z : H | IsMinOn φ Set.univ z} ≤
        ((1 / Real.sqrt ((c k : ℝ) * μq + 1) + 2 * δ k) / (1 - δ k)) *
          Metric.infDist (x k) {z : H | IsMinOn φ Set.univ z} := by
  obtain ⟨x_inf, hx_mem, hx_lim⟩ :=
    inexactPPM_asymptotic_convergence hφ hconv hlsc hS hc_pos hc_lb hA
  exact inexactPPM_linear_convergence_at_limit hφ hconv hlsc hS
    (fun k ↦ lt_of_lt_of_le hc_pos (hc_lb k)) hA hB hx_lim
    (mem_interior_iff_mem_nhds.mp (hU hx_mem)) hQG

end LinearConvergence

/-! ### Counterexample to the Single-Point Neighborhood Formulation -/

section Counterexample

private def quarticGap (t : ℝ) : ℝ := (max 0 (|t| - 1)) ^ 4

private lemma convex_epigraph_quarticGap :
    Convex ℝ {p : ℝ × ℝ | (quarticGap p.1 : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul, EReal.coe_le_coe_iff, quarticGap] at hp₁ hp₂ ⊢
  set g₁ := max (0 : ℝ) (|p₁.1| - 1)
  set g₂ := max (0 : ℝ) (|p₂.1| - 1)
  have hg₁ : 0 ≤ g₁ := le_max_left _ _
  have hg₂ : 0 ≤ g₂ := le_max_left _ _
  have habs : |a * p₁.1 + b * p₂.1| - 1 ≤ a * g₁ + b * g₂ := by
    have htri : |a * p₁.1 + b * p₂.1| ≤ a * |p₁.1| + b * |p₂.1| := by
      calc |a * p₁.1 + b * p₂.1|
          ≤ |a * p₁.1| + |b * p₂.1| := abs_add_le _ _
        _ = a * |p₁.1| + b * |p₂.1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have h1 : |p₁.1| - 1 ≤ g₁ := le_max_right _ _
    have h2 : |p₂.1| - 1 ≤ g₂ := le_max_right _ _
    nlinarith
  have hg_le : max (0 : ℝ) (|a * p₁.1 + b * p₂.1| - 1) ≤ a * g₁ + b * g₂ :=
    max_le (by positivity) habs
  have hsq2 {u v : ℝ} : (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
    have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
      calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
          = (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (u - v) ^ 2 := by ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (u - v)]
  calc (max (0 : ℝ) (|a * p₁.1 + b * p₂.1| - 1)) ^ 4
      ≤ (a * g₁ + b * g₂) ^ 4 := pow_le_pow_left₀ (le_max_left _ _) hg_le 4
    _ = ((a * g₁ + b * g₂) ^ 2) ^ 2 := by ring
    _ ≤ (a * g₁ ^ 2 + b * g₂ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq2 2
    _ ≤ a * (g₁ ^ 2) ^ 2 + b * (g₂ ^ 2) ^ 2 := hsq2
    _ = a * g₁ ^ 4 + b * g₂ ^ 4 := by ring
    _ ≤ a * p₁.2 + b * p₂.2 := by nlinarith

private lemma isMinOn_quarticGap_iff (z : ℝ) :
    IsMinOn (fun t : ℝ ↦ (quarticGap t : EReal)) Set.univ z ↔ z ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [isMinOn_univ_iff]
  constructor
  · intro hz
    have hz0 := hz 0
    have h0 : quarticGap 0 = 0 := by norm_num [quarticGap]
    rw [h0, EReal.coe_le_coe_iff] at hz0
    have hnonneg : 0 ≤ max (0 : ℝ) (|z| - 1) := le_max_left _ _
    have hpow0 : (max (0 : ℝ) (|z| - 1)) ^ 4 = 0 :=
      le_antisymm hz0 (pow_nonneg hnonneg 4)
    have hmax0 : max (0 : ℝ) (|z| - 1) = 0 := by
      by_contra hne
      have hpos : 0 < max (0 : ℝ) (|z| - 1) := lt_of_le_of_ne hnonneg (Ne.symm hne)
      exact (pow_pos hpos 4).ne' hpow0
    have habs : |z| ≤ 1 := by linarith [le_max_right (0 : ℝ) (|z| - 1)]
    exact Set.mem_Icc.2 (abs_le.1 habs)
  · intro hz w
    rw [Set.mem_Icc] at hz
    have hmax : max (0 : ℝ) (|z| - 1) = 0 := max_eq_left (by linarith [abs_le.2 hz])
    have hz0 : quarticGap z = 0 := by simp [quarticGap, hmax]
    rw [hz0, EReal.coe_zero, EReal.coe_nonneg]
    exact pow_nonneg (le_max_left _ _) 4

private lemma exists_quartic_prox_root {t : ℝ} (ht : 1 < t) :
    ∃ p : ℝ, 1 < p ∧ 4 * (p - 1) ^ 3 + (p - 1) = t - 1 := by
  let g : ℝ → ℝ := fun y ↦ 4 * (y - 1) ^ 3 + (y - 1)
  have hcont : ContinuousOn g (Set.Icc 1 t) :=
    (((continuous_id.sub continuous_const).pow 3).const_mul 4 |>.add
      (continuous_id.sub continuous_const)).continuousOn
  have hg1 : g 1 = 0 := by simp [g]
  have hgt : t - 1 ≤ g t := by
    have ht0 : 0 ≤ (t - 1) ^ 3 := pow_nonneg (sub_nonneg.2 ht.le) 3
    simp only [g]
    linarith
  have hmem : t - 1 ∈ Set.Icc (g 1) (g t) := ⟨by rw [hg1]; linarith, hgt⟩
  obtain ⟨p, hp_icc, hp_eq⟩ := intermediate_value_Icc ht.le hcont hmem
  have hp_gt : 1 < p := by
    by_contra hle
    push Not at hle
    have hp1 : p = 1 := le_antisymm hle hp_icc.1
    rw [hp1, hg1] at hp_eq
    linarith
  exact ⟨p, hp_gt, hp_eq⟩

private lemma proximalMap_quarticGap_eq {t : ℝ} (ht : 1 < t) :
    let p := TauCeti.proximalMap (fun y : ℝ ↦ (quarticGap y : EReal)) 1 t
    1 < p ∧ 4 * (p - 1) ^ 3 + (p - 1) = t - 1 := by
  have hφ : TauCeti.IsProper (fun y : ℝ ↦ (quarticGap y : EReal)) :=
    TauCeti.isProper_coe quarticGap
  have hconv : Convex ℝ {p : ℝ × ℝ | (quarticGap p.1 : EReal) ≤ p.2} :=
    convex_epigraph_quarticGap
  have hcont_g : Continuous quarticGap :=
    (continuous_const.max (continuous_abs.sub continuous_const)).pow 4
  have hlsc : LowerSemicontinuous (fun y : ℝ ↦ (quarticGap y : EReal)) :=
    (continuous_coe_real_ereal.comp hcont_g).lowerSemicontinuous
  obtain ⟨p, hp_gt, hp_eq⟩ := exists_quartic_prox_root ht
  have hsub : ((1 : ℝ≥0) : ℝ)⁻¹ • (t - p) ∈
      TauCeti.subdifferential (innerₗ ℝ) (fun y : ℝ ↦ (quarticGap y : EReal)) p := by
    rw [NNReal.coe_one, inv_one, one_smul, TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    set a := p - 1
    have ha : 0 < a := sub_pos.2 hp_gt
    have htp : t - p = 4 * a ^ 3 := by linarith
    have hp_val : quarticGap p = a ^ 4 := by
      have hmax : max (0 : ℝ) (|p| - 1) = a := by
        rw [abs_of_pos (by linarith : 0 < p)]
        exact max_eq_right (sub_nonneg.2 hp_gt.le)
      simp only [quarticGap, hmax, a]
    set b := max (0 : ℝ) (|z| - 1)
    have hb : 0 ≤ b := le_max_left _ _
    have hzp_le : z - p ≤ b - a := by
      have hz1 : z - 1 ≤ |z| - 1 := sub_le_sub_right (le_abs_self z) 1
      have hz2 : |z| - 1 ≤ b := le_max_right _ _
      linarith
    have hmul_le : (z - p) * (4 * a ^ 3) ≤ (b - a) * (4 * a ^ 3) :=
      mul_le_mul_of_nonneg_right hzp_le (by positivity)
    have hid : b ^ 4 - (a ^ 4 + (b - a) * (4 * a ^ 3)) =
        (b - a) ^ 2 * (b ^ 2 + 2 * a * b + 3 * a ^ 2) := by ring
    have hpoly_nn : 0 ≤ (b - a) ^ 2 * (b ^ 2 + 2 * a * b + 3 * a ^ 2) := by positivity
    rw [hp_val, htp]
    have hz_le : b ^ 4 ≤ quarticGap z := le_rfl
    linarith
  have hp_prox : p = TauCeti.proximalMap (fun y : ℝ ↦ (quarticGap y : EReal)) 1 t :=
    (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc zero_lt_one).2
      ((TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv zero_lt_one).2 hsub)
  rw [← hp_prox]
  exact ⟨hp_gt, hp_eq⟩

/-- **Erratum 1 counterexample (`prop:convergence-ppm`(b) / `eq:QG`)**: for
`φ(t) = max(0, |t| - 1)^4` on `ℝ`, the solution set is `S = [-1, 1]`, `φ` satisfies quadratic
growth on `U = (-1/2, 1/2)` around `0 ∈ S`, and the exact PPM sequence (`ε = δ = 0`, `c = 1`,
`x_0 = 2`) converges to `1 ∈ S`, yet the linear contraction inequality fails for every `kHat`. -/
theorem inexactPPM_printed_neighborhood_counterexample :
    ∃ (φ : ℝ → EReal) (U : Set ℝ) (x : ℕ → ℝ),
      φ = (fun t : ℝ ↦ (((max 0 (|t| - 1)) ^ 4 : ℝ) : EReal)) ∧
      TauCeti.IsProper φ ∧
      Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2} ∧
      LowerSemicontinuous φ ∧
      {z : ℝ | IsMinOn φ Set.univ z} = Set.Icc (-1 : ℝ) 1 ∧
      (0 : ℝ) ∈ {z : ℝ | IsMinOn φ Set.univ z} ∧
      U = Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ) ∧
      U ∈ 𝓝 (0 : ℝ) ∧
      HasQuadraticGrowthOn φ U 1 ∧
      SatisfiesPPMStoppingA φ (fun _ ↦ 1) x (fun _ ↦ 0) ∧
      SatisfiesPPMStoppingB φ (fun _ ↦ 1) x (fun _ ↦ 0) ∧
      x 0 = 2 ∧
      (∀ k, x (k + 1) = TauCeti.proximalMap φ 1 (x k)) ∧
      Tendsto x atTop (𝓝 1) ∧
      ¬ ∃ kHat : ℕ, ∀ k ≥ kHat,
        Metric.infDist (x (k + 1)) {z : ℝ | IsMinOn φ Set.univ z} ≤
          ((1 / Real.sqrt ((1 : ℝ) * 1 + 1) + 2 * 0) / (1 - 0)) *
            Metric.infDist (x k) {z : ℝ | IsMinOn φ Set.univ z} := by
  let φ : ℝ → EReal := fun t ↦ (quarticGap t : EReal)
  let U : Set ℝ := Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)
  let x : ℕ → ℝ := Nat.rec 2 (fun _ prev ↦ TauCeti.proximalMap φ 1 prev)
  have hφ : TauCeti.IsProper φ := TauCeti.isProper_coe quarticGap
  have hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2} := convex_epigraph_quarticGap
  have hcont_g : Continuous quarticGap :=
    (continuous_const.max (continuous_abs.sub continuous_const)).pow 4
  have hlsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp hcont_g).lowerSemicontinuous
  have hS_eq : {z : ℝ | IsMinOn φ Set.univ z} = Set.Icc (-1 : ℝ) 1 := by
    ext z; exact isMinOn_quarticGap_iff z
  have h0_mem : (0 : ℝ) ∈ {z : ℝ | IsMinOn φ Set.univ z} := by
    rw [hS_eq, Set.mem_Icc]; norm_num
  have hU_nhds : U ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds (by norm_num [U])
  have hQG : HasQuadraticGrowthOn φ U 1 := by
    refine ⟨zero_lt_one, fun z hzU xStar hxStar ↦ ?_⟩
    have hz_mem : z ∈ {w : ℝ | IsMinOn φ Set.univ w} := by
      rw [hS_eq, Set.mem_Icc]
      rw [Set.mem_Ioo] at hzU
      constructor <;> linarith
    have hz_dist0 : Metric.infDist z {w : ℝ | IsMinOn φ Set.univ w} = 0 :=
      Metric.infDist_zero_of_mem hz_mem
    have hxStar_le : φ xStar ≤ φ z := by
      rw [Set.mem_ofPred_eq, isMinOn_univ_iff] at hxStar
      exact hxStar z
    simpa only [hz_dist0, sq, mul_zero, zero_mul, EReal.coe_zero, add_zero] using hxStar_le
  have hx_succ (k : ℕ) : x (k + 1) = TauCeti.proximalMap φ 1 (x k) := rfl
  have hA : SatisfiesPPMStoppingA φ (fun _ ↦ 1) x (fun _ ↦ 0) :=
    ⟨fun _ ↦ le_rfl, summable_zero, fun k ↦ by rw [hx_succ k, sub_self, norm_zero]⟩
  have hB : SatisfiesPPMStoppingB φ (fun _ ↦ 1) x (fun _ ↦ 0) :=
    ⟨fun _ ↦ le_rfl, summable_zero, fun k ↦ by rw [hx_succ k, sub_self, norm_zero, zero_mul]⟩
  have hx_gt (k : ℕ) : 1 < x k ∧ 4 * (x (k + 1) - 1) ^ 3 + (x (k + 1) - 1) = x k - 1 := by
    induction k with
    | zero =>
        have hgt0 : (1 : ℝ) < x 0 := by norm_num [x]
        exact ⟨hgt0, (proximalMap_quarticGap_eq hgt0).2⟩
    | succ k ih =>
        have hgt_succ : 1 < x (k + 1) := (proximalMap_quarticGap_eq ih.1).1
        exact ⟨hgt_succ, (proximalMap_quarticGap_eq hgt_succ).2⟩
  have hx_lim : Tendsto x atTop (𝓝 1) := by
    obtain ⟨x_inf, hx_inf_mem, hx_inf_lim⟩ := inexactPPM_asymptotic_convergence
      hφ hconv hlsc ⟨0, h0_mem⟩ zero_lt_one (fun _ ↦ le_rfl) hA
    have hx_le : x_inf ≤ 1 := by
      rw [hS_eq, Set.mem_Icc] at hx_inf_mem
      exact hx_inf_mem.2
    have hx_ge : 1 ≤ x_inf :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hx_inf_lim
        (Eventually.of_forall fun k ↦ (hx_gt k).1.le)
    rwa [le_antisymm hx_le hx_ge] at hx_inf_lim
  have hdist_eq (k : ℕ) : Metric.infDist (x k) {z : ℝ | IsMinOn φ Set.univ z} = x k - 1 := by
    rw [hS_eq]
    refine le_antisymm ?_ ?_
    · have h1_mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
      have hle := Metric.infDist_le_dist_of_mem (x := x k) h1_mem
      rwa [Real.dist_eq, abs_of_pos (sub_pos.2 (hx_gt k).1)] at hle
    · refine (Metric.le_infDist ⟨1, by norm_num⟩).2 fun z hz ↦ ?_
      rw [Set.mem_Icc] at hz
      rw [Real.dist_eq, abs_of_pos (by linarith [(hx_gt k).1, hz.2])]
      linarith [hz.2]
  have hnot_lin : ¬ ∃ kHat : ℕ, ∀ k ≥ kHat,
      Metric.infDist (x (k + 1)) {z : ℝ | IsMinOn φ Set.univ z} ≤
        ((1 / Real.sqrt ((1 : ℝ) * 1 + 1) + 2 * 0) / (1 - 0)) *
          Metric.infDist (x k) {z : ℝ | IsMinOn φ Set.univ z} := by
    rintro ⟨kHat, hkHat⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx_lim (1 / 4 : ℝ) (by norm_num)
    let k := max kHat N
    have hhk := hkHat k (le_max_left kHat N)
    rw [hdist_eq (k + 1), hdist_eq k] at hhk
    have hk_succ_gt : 0 < x (k + 1) - 1 := sub_pos.2 (hx_gt (k + 1)).1
    have hk_succ_lt : x (k + 1) - 1 < 1 / 4 := by
      have hdist_k1 := hN (k + 1) (Nat.le_succ_of_le (le_max_right kHat N))
      rwa [Real.dist_eq, abs_of_pos hk_succ_gt] at hdist_k1
    have hsqrt_lt : (5 / 4 : ℝ) < Real.sqrt 2 := by
      have hsq : (5 / 4 : ℝ) ^ 2 < 2 := by norm_num
      exact (Real.lt_sqrt (by norm_num)).2 hsq
    have hpoly_lt : 4 * (x (k + 1) - 1) ^ 2 + 1 < Real.sqrt 2 := by nlinarith
    have hratio_lt : x k - 1 < Real.sqrt 2 * (x (k + 1) - 1) := by
      have heq_k : x k - 1 = (4 * (x (k + 1) - 1) ^ 2 + 1) * (x (k + 1) - 1) := by
        linarith [(hx_gt k).2]
      rw [heq_k]
      exact mul_lt_mul_of_pos_right hpoly_lt hk_succ_gt
    have hcoeff_simp : ((1 / Real.sqrt ((1 : ℝ) * 1 + 1) + 2 * 0) / (1 - 0)) =
        1 / Real.sqrt 2 := by
      norm_num
    rw [hcoeff_simp] at hhk
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hcontr : x k - 1 ≥ Real.sqrt 2 * (x (k + 1) - 1) := by
      have hmul := mul_le_mul_of_nonneg_left hhk hsqrt_pos.le
      have hcancel : Real.sqrt 2 * ((1 / Real.sqrt 2) * (x k - 1)) = x k - 1 := by
        field_simp
      linarith
    linarith
  exact ⟨φ, U, x, rfl, hφ, hconv, hlsc, hS_eq, h0_mem, rfl, hU_nhds, hQG, hA, hB, rfl,
    hx_succ, hx_lim, hnot_lin⟩

end Counterexample

end Papers.arxiv_2410_22683
