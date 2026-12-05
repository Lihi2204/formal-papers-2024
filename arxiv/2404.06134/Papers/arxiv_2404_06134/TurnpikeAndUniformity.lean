module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Gugat, Michael Herty, Jiehong Liu,
   Chiara Segala, "The turnpike property for high-dimensional interacting agent systems in
   discrete time", arXiv:2404.06134 (v1), https://arxiv.org/abs/2404.06134. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06134.DissipativityAndCheapControl
public import Papers.arxiv_2404_06134.DynamicProgramming

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.ContinuousOn

/-!
# Interior Turnpike Theorem and Uniformity in the Vanishing Step-Size Limit

Proof of the interior turnpike property for discrete-time interacting agent systems from strict
dissipativity, cheap controllability, and the discrete dynamic programming principle, followed by
uniformity of the cheap control and turnpike constants as `h → 0⁺`, and a non-degenerate
intended-domain instantiation.

For any horizon `T - t₀ ≥ τ₀ > 0` with `T - t₀ = M * h`, the interior turnpike bound splits into
`(1 - λ) M ≥ 2` (where `h ⌊(1 - λ) M⌋ ≥ (1 - λ)(T - t₀) / 2`) and `(1 - λ) M < 2` (where the
full-horizon bound `C₀ α(‖ψ⁰ - ψ̄‖_N)` applies directly); taking `τ₀ = h` yields
`HasInteriorTurnpikeDecay` across all `T > t₀`. For `h ∈ (0, 1 / β)`, `h ↦ 2 β - h β²` is
positive and strictly decreasing, so `C̃₀(h)` is strictly increasing and satisfies
`D̃₀ < C̃₀(h) ≤ 2 D̃₀`.

## Main declarations

- `Papers.arxiv_2404_06134.integral_bound_of_dissipative_cheap`,
  `Papers.arxiv_2404_06134.exists_small_interior_step`,
  `Papers.arxiv_2404_06134.interior_turnpike_bound_of_dissipative_cheap`,
  `Papers.arxiv_2404_06134.turnpike_bound_of_horizon_ge`: abstract interior turnpike bounds
  derived from strict dissipativity (`S = 0`), cheap controllability (`S = 0`, `ε₀ = 0`), and the
  dynamic programming principle.
- `Papers.arxiv_2404_06134.turnpikeConst`,
  `Papers.arxiv_2404_06134.turnpike_interior_bound`,
  `Papers.arxiv_2404_06134.turnpike_interior_bound_general`,
  `Papers.arxiv_2404_06134.turnpike_property`,
  `Papers.arxiv_2404_06134.hasInteriorTurnpikeDecay_of_turnpike_property`,
  `Papers.arxiv_2404_06134.hasInteriorTurnpikeDecay_general`: main interior turnpike theorems for
  discrete-time multi-agent optimal control.
- `Papers.arxiv_2404_06134.cheapControlConst_eq_inv_quad`,
  `Papers.arxiv_2404_06134.cheapControlLimitConst`,
  `Papers.arxiv_2404_06134.tendsto_cheapControlConst_nhdsWithin_zero`,
  `Papers.arxiv_2404_06134.strictMonoOn_cheapControlConst`,
  `Papers.arxiv_2404_06134.cheapControlLimitConst_lt_cheapControlConst`,
  `Papers.arxiv_2404_06134.cheapControlConst_le_two_mul_limit`,
  `Papers.arxiv_2404_06134.uniform_cheap_controllable_on_Ioo`,
  `Papers.arxiv_2404_06134.uniform_turnpike_on_Ioo`: asymptotics, strict monotonicity on
  `(0, 1 / β)`, uniform sandwiching `D̃₀ < C̃₀(h) ≤ 2 D̃₀`, and `h`-uniform turnpike estimates.
- `Papers.arxiv_2404_06134.intendedDomain_turnpike_witness`: non-vacuity witness on a
  3-agent system in `ℝ²` with nonlinear kernel `P(x, y) = sin ‖x - y‖`.

## Source correspondence

In `arXiv:2404.06134v1`:
- Section 2, Theorem 2.2 and Section 3.3, Eqs. (21)--(27):
  `integral_bound_of_dissipative_cheap`, `exists_small_interior_step`,
  `interior_turnpike_bound_of_dissipative_cheap`, `turnpike_interior_bound`, `turnpike_property`,
  `hasInteriorTurnpikeDecay_of_turnpike_property`, `hasInteriorTurnpikeDecay_general`.
- Section 4, Eq. (31):
  `cheapControlConst_eq_inv_quad`, `cheapControlLimitConst`,
  `tendsto_cheapControlConst_nhdsWithin_zero`, `strictMonoOn_cheapControlConst`,
  `cheapControlLimitConst_lt_cheapControlConst`, `cheapControlConst_le_two_mul_limit`,
  `uniform_cheap_controllable_on_Ioo`, `uniform_turnpike_on_Ioo`.
-/

public section

namespace Papers.arxiv_2404_06134

/-! ### 1. Abstract interior turnpike bounds from dissipativity and cheap control -/

section AbstractTurnpike

/-- Total horizon dissipation-plus-cheap-control bound (Eq. `(20)`):
`∑_{i=0}^{M-1} h α(‖ψ^{*,i} - \bar{ψ}‖_N + ‖u^{*,i}‖_N) ≤ C₀ α(‖ψ^0 - \bar{ψ}‖_N)`. -/
theorem integral_bound_of_dissipative_cheap {d N : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ} {ψBar : EuclideanSpace ℝ (Fin d)} {h C₀ : ℝ}
    {α : ℝ → ℝ} {t₀ T : ℝ} {M : ℕ}
    {ψ₀ : AgentState d N} {uOpt : ℕ → AgentState d N}
    (ht : t₀ < T) (hM : T - t₀ = (M : ℝ) * h)
    (hdiss : IsStrictlyDissipative P γ ψBar h (fun _ : AgentState d N ↦ (0 : ℝ)) α)
    (hcheap : IsCheaplyControllable P γ ψBar h C₀ 0 (fun _ : AgentState d N ↦ (0 : ℝ)) α)
    (hOpt : IsOptimalControl P γ ψBar h M ψ₀ uOpt) :
    ∑ i ∈ Finset.range M,
      h * α (agentNorm (eulerTrajectory P h ψ₀ uOpt i - constAgentState N ψBar) +
        agentNorm (uOpt i)) ≤
      C₀ * α (agentNorm (ψ₀ - constAgentState N ψBar)) := by
  rcases hdiss with ⟨_, _, _, _, _, hdiss_step⟩
  rcases hcheap with ⟨_, _, hcheap_bound⟩
  have hsum_le_cost :
      ∑ i ∈ Finset.range M,
        h * α (agentNorm (eulerTrajectory P h ψ₀ uOpt i - constAgentState N ψBar) +
          agentNorm (uOpt i)) ≤
        discreteCost P γ ψBar h M ψ₀ uOpt := by
    rw [discreteCost_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := hdiss_step (eulerTrajectory P h ψ₀ uOpt i) (uOpt i)
    simp only [zero_add, supplyRate_eq_runningCost] at hi
    exact hi
  have hval := hcheap_bound t₀ T M ψ₀ uOpt ht hM hOpt
  simp only [add_zero, sub_zero] at hval
  rw [isOptimalControl_iff] at hOpt
  exact hsum_le_cost.trans (hOpt.trans_le hval)

/-- Pigeonhole selection of an early step `r₁* < r₁` with small tracking-plus-control residual
(Eq. `(21)`). -/
theorem exists_small_interior_step {d N : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ} {ψBar : EuclideanSpace ℝ (Fin d)} {h C₀ : ℝ}
    {α : ℝ → ℝ} {t₀ T : ℝ} {M r₁ : ℕ}
    {ψ₀ : AgentState d N} {uOpt : ℕ → AgentState d N}
    (hh : 0 < h) (hr₁_pos : 1 ≤ r₁) (hr₁_le : r₁ ≤ M)
    (ht : t₀ < T) (hM : T - t₀ = (M : ℝ) * h)
    (hdiss : IsStrictlyDissipative P γ ψBar h (fun _ : AgentState d N ↦ (0 : ℝ)) α)
    (hcheap : IsCheaplyControllable P γ ψBar h C₀ 0 (fun _ : AgentState d N ↦ (0 : ℝ)) α)
    (hOpt : IsOptimalControl P γ ψBar h M ψ₀ uOpt) :
    ∃ r₁Star < r₁,
      h * α (agentNorm (eulerTrajectory P h ψ₀ uOpt r₁Star - constAgentState N ψBar) +
        agentNorm (uOpt r₁Star)) ≤
        (1 / (r₁ : ℝ)) * (C₀ * α (agentNorm (ψ₀ - constAgentState N ψBar))) := by
  have hα_nonneg := hdiss.2.2.2.1
  have htot := integral_bound_of_dissipative_cheap ht hM hdiss hcheap hOpt
  have hpart :
      ∑ i ∈ Finset.range r₁,
        h * α (agentNorm (eulerTrajectory P h ψ₀ uOpt i - constAgentState N ψBar) +
          agentNorm (uOpt i)) ≤
        C₀ * α (agentNorm (ψ₀ - constAgentState N ψBar)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr₁_le) ?_).trans htot
    intro i _ _
    exact mul_nonneg hh.le (hα_nonneg _ (add_nonneg (agentNorm_nonneg _) (agentNorm_nonneg _)))
  by_contra! hall
  have hr₁_cast_pos : (0 : ℝ) < (r₁ : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hr₁_pos)
  have hstrict :
      ∑ i ∈ Finset.range r₁,
        (1 / (r₁ : ℝ)) * (C₀ * α (agentNorm (ψ₀ - constAgentState N ψBar))) <
      ∑ i ∈ Finset.range r₁,
        h * α (agentNorm (eulerTrajectory P h ψ₀ uOpt i - constAgentState N ψBar) +
          agentNorm (uOpt i)) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun i hi ↦ ?_
    exact hall i (Finset.mem_range.mp hi)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    mul_one_div_cancel hr₁_cast_pos.ne', one_mul] at hstrict
  linarith

private lemma floor_mul_le_self {lam : ℝ} {M : ℕ} (hlam0 : 0 < lam) :
    ⌊(1 - lam) * (M : ℝ)⌋₊ ≤ M := by
  have hle : (1 - lam) * (M : ℝ) ≤ (M : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) M]
  exact Nat.floor_le_of_le hle

/-- Interior turnpike estimate on `[⌊(1 - λ) M⌋, M - 1]` with constant
`C̃₁ = (C₀² / (h r₁)) α(‖ψ⁰ - \bar{ψ}‖_N)` whenever `r₁ = ⌊(1 - λ) M⌋ ≥ 1`
(Eqs. `(22)`--`\label{c1h}`). -/
theorem interior_turnpike_bound_of_dissipative_cheap {d N : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ} {ψBar : EuclideanSpace ℝ (Fin d)} {h C₀ lam : ℝ}
    {α : ℝ → ℝ} {t₀ T : ℝ} {M : ℕ}
    {ψ₀ : AgentState d N} {uOpt : ℕ → AgentState d N}
    (hN : 0 < N) (hh : 0 < h) (hγ : 0 < γ) (hlam0 : 0 < lam)
    (ht : t₀ < T) (hM : T - t₀ = (M : ℝ) * h)
    (hdiss : IsStrictlyDissipative P γ ψBar h (fun _ : AgentState d N ↦ (0 : ℝ)) α)
    (hcheap : IsCheaplyControllable P γ ψBar h C₀ 0 (fun _ : AgentState d N ↦ (0 : ℝ)) α)
    (hOpt : IsOptimalControl P γ ψBar h M ψ₀ uOpt)
    (hr₁_pos : 1 ≤ ⌊(1 - lam) * (M : ℝ)⌋₊) :
    ∑ i ∈ Finset.Ico ⌊(1 - lam) * (M : ℝ)⌋₊ M,
      h * α (agentNorm (eulerTrajectory P h ψ₀ uOpt i - constAgentState N ψBar) +
        agentNorm (uOpt i)) ≤
      (C₀ ^ 2 / (h * (⌊(1 - lam) * (M : ℝ)⌋₊ : ℝ))) *
        α (agentNorm (ψ₀ - constAgentState N ψBar)) := by
  generalize hr₁_def : ⌊(1 - lam) * (M : ℝ)⌋₊ = r₁ at hr₁_pos ⊢
  have hr₁_le : r₁ ≤ M := hr₁_def ▸ floor_mul_le_self hlam0
  rcases exists_small_interior_step hh hr₁_pos hr₁_le ht hM hdiss hcheap hOpt with
    ⟨r₁Star, hr₁Star_lt, hr₁Star_bound⟩
  have hr₁Star_le_r₁ : r₁Star ≤ r₁ := hr₁Star_lt.le
  have hr₁Star_lt_M : r₁Star < M := lt_of_lt_of_le hr₁Star_lt hr₁_le
  have hr₁Star_le_M : r₁Star ≤ M := hr₁Star_lt_M.le
  have hα_mono := hdiss.2.2.1
  have hα_nonneg := hdiss.2.2.2.1
  have hdiss_step := hdiss.2.2.2.2.2
  have hC₀_pos := hcheap.1
  have hcheap_bound := hcheap.2.2
  have hterm_nonneg :
      ∀ i : ℕ, 0 ≤ h * α (agentNorm (eulerTrajectory P h ψ₀ uOpt i - constAgentState N ψBar) +
        agentNorm (uOpt i)) := fun i ↦
    mul_nonneg hh.le (hα_nonneg _ (add_nonneg (agentNorm_nonneg _) (agentNorm_nonneg _)))
  have hsub_ico :
      ∑ i ∈ Finset.Ico r₁ M,
        h * α (agentNorm (eulerTrajectory P h ψ₀ uOpt i - constAgentState N ψBar) +
          agentNorm (uOpt i)) ≤
      ∑ i ∈ Finset.Ico r₁Star M,
        h * α (agentNorm (eulerTrajectory P h ψ₀ uOpt i - constAgentState N ψBar) +
          agentNorm (uOpt i)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hr₁Star_le_r₁)
      fun i _ _ ↦ hterm_nonneg i
  let ψStar : AgentState d N := eulerTrajectory P h ψ₀ uOpt r₁Star
  let uShift : ℕ → AgentState d N := fun k ↦ uOpt (r₁Star + k)
  have hshift_sum :
      ∑ i ∈ Finset.Ico r₁Star M,
        h * α (agentNorm (eulerTrajectory P h ψ₀ uOpt i - constAgentState N ψBar) +
          agentNorm (uOpt i)) =
      ∑ k ∈ Finset.range (M - r₁Star),
        h * α (agentNorm (eulerTrajectory P h ψStar uShift k - constAgentState N ψBar) +
          agentNorm (uShift k)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eulerTrajectory_add]
  have hdiss_tail :
      ∑ k ∈ Finset.range (M - r₁Star),
        h * α (agentNorm (eulerTrajectory P h ψStar uShift k - constAgentState N ψBar) +
          agentNorm (uShift k)) ≤
      discreteCost P γ ψBar h (M - r₁Star) ψStar uShift := by
    rw [discreteCost_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := hdiss_step (eulerTrajectory P h ψStar uShift k) (uShift k)
    simp only [zero_add, supplyRate_eq_runningCost] at hk
    exact hk
  have hOpt_shift : IsOptimalControl P γ ψBar h (M - r₁Star) ψStar uShift :=
    isOptimalControl_shift hN hh.le hγ.le hr₁Star_le_M hOpt
  let tStart : ℝ := t₀ + (r₁Star : ℝ) * h
  have htStart : tStart < T := by
    have hlt_cast : (r₁Star : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hr₁Star_lt_M
    have : (r₁Star : ℝ) * h < (M : ℝ) * h := mul_lt_mul_of_pos_right hlt_cast hh
    dsimp only [tStart]
    linarith
  have hM_rem : T - tStart = ((M - r₁Star : ℕ) : ℝ) * h := by
    rw [Nat.cast_sub hr₁Star_le_M]
    dsimp only [tStart]
    linarith
  have hcheap_tail := hcheap_bound tStart T (M - r₁Star) ψStar uShift htStart hM_rem hOpt_shift
  simp only [add_zero, sub_zero] at hcheap_tail
  have hα_le :
      α (agentNorm (ψStar - constAgentState N ψBar)) ≤
        α (agentNorm (ψStar - constAgentState N ψBar) + agentNorm (uOpt r₁Star)) := by
    refine hα_mono (agentNorm_nonneg _)
      (add_nonneg (agentNorm_nonneg _) (agentNorm_nonneg _)) ?_
    linarith [agentNorm_nonneg (uOpt r₁Star)]
  have hr₁_cast_pos : (0 : ℝ) < (r₁ : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hr₁_pos)
  have hα_step :
      α (agentNorm (ψStar - constAgentState N ψBar) + agentNorm (uOpt r₁Star)) ≤
        (1 / (h * (r₁ : ℝ))) * (C₀ * α (agentNorm (ψ₀ - constAgentState N ψBar))) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (mul_pos hh hr₁_cast_pos)]
    have hmul :
        α (agentNorm (ψStar - constAgentState N ψBar) + agentNorm (uOpt r₁Star)) *
          (h * (r₁ : ℝ)) =
        (r₁ : ℝ) * (h * α (agentNorm (ψStar - constAgentState N ψBar) +
          agentNorm (uOpt r₁Star))) := by ring
    rw [hmul]
    calc
      (r₁ : ℝ) * (h * α (agentNorm (ψStar - constAgentState N ψBar) +
          agentNorm (uOpt r₁Star)))
        ≤ (r₁ : ℝ) * ((1 / (r₁ : ℝ)) * (C₀ * α (agentNorm (ψ₀ - constAgentState N ψBar)))) :=
          mul_le_mul_of_nonneg_left hr₁Star_bound hr₁_cast_pos.le
      _ = C₀ * α (agentNorm (ψ₀ - constAgentState N ψBar)) := by
          field_simp [hr₁_cast_pos.ne']
  have hchain :
      ∑ i ∈ Finset.Ico r₁ M,
        h * α (agentNorm (eulerTrajectory P h ψ₀ uOpt i - constAgentState N ψBar) +
          agentNorm (uOpt i)) ≤
      C₀ * α (agentNorm (ψStar - constAgentState N ψBar)) := by
    calc
      ∑ i ∈ Finset.Ico r₁ M,
          h * α (agentNorm (eulerTrajectory P h ψ₀ uOpt i - constAgentState N ψBar) +
            agentNorm (uOpt i))
        ≤ ∑ i ∈ Finset.Ico r₁Star M,
            h * α (agentNorm (eulerTrajectory P h ψ₀ uOpt i - constAgentState N ψBar) +
              agentNorm (uOpt i)) := hsub_ico
      _ = ∑ k ∈ Finset.range (M - r₁Star),
            h * α (agentNorm (eulerTrajectory P h ψStar uShift k - constAgentState N ψBar) +
              agentNorm (uShift k)) := hshift_sum
      _ ≤ discreteCost P γ ψBar h (M - r₁Star) ψStar uShift := hdiss_tail
      _ = optimalValue P γ ψBar h (M - r₁Star) ψStar := hOpt_shift
      _ ≤ C₀ * α (agentNorm (ψStar - constAgentState N ψBar)) := hcheap_tail
  calc
    ∑ i ∈ Finset.Ico r₁ M,
        h * α (agentNorm (eulerTrajectory P h ψ₀ uOpt i - constAgentState N ψBar) +
          agentNorm (uOpt i))
      ≤ C₀ * α (agentNorm (ψStar - constAgentState N ψBar)) := hchain
    _ ≤ C₀ * α (agentNorm (ψStar - constAgentState N ψBar) + agentNorm (uOpt r₁Star)) :=
        mul_le_mul_of_nonneg_left hα_le hC₀_pos.le
    _ ≤ C₀ * ((1 / (h * (r₁ : ℝ))) * (C₀ * α (agentNorm (ψ₀ - constAgentState N ψBar)))) :=
        mul_le_mul_of_nonneg_left hα_step hC₀_pos.le
    _ = (C₀ ^ 2 / (h * (r₁ : ℝ))) * α (agentNorm (ψ₀ - constAgentState N ψBar)) := by
        ring

/-- Uniform-in-horizon turnpike bound for all `t₀ < T` with `τ₀ ≤ T - t₀` and `T - t₀ = M * h`,
handling both `(1 - λ) M ≥ 2` and `(1 - λ) M < 2`. -/
theorem turnpike_bound_of_horizon_ge {d N : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ : ℝ} {ψBar : EuclideanSpace ℝ (Fin d)} {h C₀ lam τ₀ : ℝ}
    {α : ℝ → ℝ} {t₀ T : ℝ} {M : ℕ}
    {ψ₀ : AgentState d N} {uOpt : ℕ → AgentState d N}
    (hN : 0 < N) (hh : 0 < h) (hγ : 0 < γ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hτ₀ : 0 < τ₀) (hT_ge : τ₀ ≤ T - t₀) (hM : T - t₀ = (M : ℝ) * h)
    (hdiss : IsStrictlyDissipative P γ ψBar h (fun _ : AgentState d N ↦ (0 : ℝ)) α)
    (hcheap : IsCheaplyControllable P γ ψBar h C₀ 0 (fun _ : AgentState d N ↦ (0 : ℝ)) α)
    (hOpt : IsOptimalControl P γ ψBar h M ψ₀ uOpt) :
    ∑ i ∈ Finset.Ico ⌊(1 - lam) * (M : ℝ)⌋₊ M,
      h * α (agentNorm (eulerTrajectory P h ψ₀ uOpt i - constAgentState N ψBar) +
        agentNorm (uOpt i)) ≤
      max C₀ (2 * C₀ ^ 2 / ((1 - lam) * τ₀)) *
        α (agentNorm (ψ₀ - constAgentState N ψBar)) := by
  have ht : t₀ < T := by linarith
  have hα_nonneg := hdiss.2.2.2.1 (agentNorm (ψ₀ - constAgentState N ψBar)) (agentNorm_nonneg _)
  by_cases hx2 : 2 ≤ (1 - lam) * (M : ℝ)
  · have hr₁_ge_one : 1 ≤ ⌊(1 - lam) * (M : ℝ)⌋₊ :=
      Nat.le_floor (by norm_num; linarith)
    have hlt_floor : (1 - lam) * (M : ℝ) - 1 < (⌊(1 - lam) * (M : ℝ)⌋₊ : ℝ) :=
      Nat.sub_one_lt_floor _
    have hx_half : (1 - lam) * (M : ℝ) / 2 ≤ (⌊(1 - lam) * (M : ℝ)⌋₊ : ℝ) := by linarith
    have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
    have hdenom_lb : (1 - lam) * τ₀ / 2 ≤ h * (⌊(1 - lam) * (M : ℝ)⌋₊ : ℝ) := by
      calc
        (1 - lam) * τ₀ / 2 ≤ (1 - lam) * (T - t₀) / 2 := by nlinarith
        _ = (1 - lam) * ((M : ℝ) * h) / 2 := by rw [hM]
        _ = h * ((1 - lam) * (M : ℝ) / 2) := by ring
        _ ≤ h * (⌊(1 - lam) * (M : ℝ)⌋₊ : ℝ) := mul_le_mul_of_nonneg_left hx_half hh.le
    have hdenom_pos : 0 < (1 - lam) * τ₀ / 2 := by positivity
    have hquot :
        C₀ ^ 2 / (h * (⌊(1 - lam) * (M : ℝ)⌋₊ : ℝ)) ≤ 2 * C₀ ^ 2 / ((1 - lam) * τ₀) := by
      calc
        C₀ ^ 2 / (h * (⌊(1 - lam) * (M : ℝ)⌋₊ : ℝ)) ≤ C₀ ^ 2 / ((1 - lam) * τ₀ / 2) :=
          div_le_div_of_nonneg_left (sq_nonneg C₀) hdenom_pos hdenom_lb
        _ = 2 * C₀ ^ 2 / ((1 - lam) * τ₀) := by
          field_simp [h1lam.ne', hτ₀.ne']
    have hbound :=
      interior_turnpike_bound_of_dissipative_cheap hN hh hγ hlam0 ht hM hdiss hcheap hOpt
        hr₁_ge_one
    calc
      ∑ i ∈ Finset.Ico ⌊(1 - lam) * (M : ℝ)⌋₊ M,
          h * α (agentNorm (eulerTrajectory P h ψ₀ uOpt i - constAgentState N ψBar) +
            agentNorm (uOpt i))
        ≤ (C₀ ^ 2 / (h * (⌊(1 - lam) * (M : ℝ)⌋₊ : ℝ))) *
            α (agentNorm (ψ₀ - constAgentState N ψBar)) := hbound
      _ ≤ (2 * C₀ ^ 2 / ((1 - lam) * τ₀)) * α (agentNorm (ψ₀ - constAgentState N ψBar)) :=
          mul_le_mul_of_nonneg_right hquot hα_nonneg
      _ ≤ max C₀ (2 * C₀ ^ 2 / ((1 - lam) * τ₀)) *
            α (agentNorm (ψ₀ - constAgentState N ψBar)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hα_nonneg
  · have htot := integral_bound_of_dissipative_cheap ht hM hdiss hcheap hOpt
    have hsub :
        ∑ i ∈ Finset.Ico ⌊(1 - lam) * (M : ℝ)⌋₊ M,
          h * α (agentNorm (eulerTrajectory P h ψ₀ uOpt i - constAgentState N ψBar) +
            agentNorm (uOpt i)) ≤
        ∑ i ∈ Finset.range M,
          h * α (agentNorm (eulerTrajectory P h ψ₀ uOpt i - constAgentState N ψBar) +
            agentNorm (uOpt i)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
      · intro i _ _
        exact mul_nonneg hh.le
          (hdiss.2.2.2.1 _ (add_nonneg (agentNorm_nonneg _) (agentNorm_nonneg _)))
    calc
      ∑ i ∈ Finset.Ico ⌊(1 - lam) * (M : ℝ)⌋₊ M,
          h * α (agentNorm (eulerTrajectory P h ψ₀ uOpt i - constAgentState N ψBar) +
            agentNorm (uOpt i))
        ≤ C₀ * α (agentNorm (ψ₀ - constAgentState N ψBar)) := hsub.trans htot
      _ ≤ max C₀ (2 * C₀ ^ 2 / ((1 - lam) * τ₀)) *
            α (agentNorm (ψ₀ - constAgentState N ψBar)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hα_nonneg

end AbstractTurnpike

/-! ### 2. Main interior turnpike theorems (Theorem 2.2) -/

section MainTurnpike

/-- Explicit interior turnpike constant for horizon lower bound `τ₀ > 0`. -/
@[expose] noncomputable def turnpikeConst (C₀ lam τ₀ x₀ : ℝ) : ℝ :=
  max C₀ (2 * C₀ ^ 2 / ((1 - lam) * τ₀)) * x₀ + 1

/-- Definitional unfolding of `turnpikeConst`. -/
theorem turnpikeConst_def (C₀ lam τ₀ x₀ : ℝ) :
    turnpikeConst C₀ lam τ₀ x₀ = max C₀ (2 * C₀ ^ 2 / ((1 - lam) * τ₀)) * x₀ + 1 := rfl

/-- Positivity of `turnpikeConst` when `0 < C₀` and `0 ≤ x₀`. -/
theorem turnpikeConst_pos {C₀ lam τ₀ x₀ : ℝ}
    (hC₀ : 0 < C₀) (hx₀ : 0 ≤ x₀) :
    0 < turnpikeConst C₀ lam τ₀ x₀ := by
  have h1 : 0 ≤ max C₀ (2 * C₀ ^ 2 / ((1 - lam) * τ₀)) := le_trans hC₀.le (le_max_left _ _)
  rw [turnpikeConst_def]
  positivity

/-- Main interior turnpike estimate for `0 < γ ≤ 1` with `α(x) = (γ / (2 * N)) * x ^ 2`
and `C̃₁ = (C̃₀² / (h r₁)) α(‖ψ⁰ - \bar{ψ}‖_N)` when `r₁ ≥ 1`. -/
theorem turnpike_interior_bound {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) {h γ β C_P lam t₀ T : ℝ} {M : ℕ}
    {ψ₀ : AgentState d N} {uOpt : ℕ → AgentState d N}
    (hN : 0 < N) (hh : 0 < h) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ : 0 < β) (hhβ : h * β < 1) (hP : IsBoundedKernel P C_P)
    (hlam0 : 0 < lam)
    (ht : t₀ < T) (hM : T - t₀ = (M : ℝ) * h)
    (hOpt : IsOptimalControl P γ ψBar h M ψ₀ uOpt)
    (hr₁_pos : 1 ≤ ⌊(1 - lam) * (M : ℝ)⌋₊) :
    ∑ i ∈ Finset.Ico ⌊(1 - lam) * (M : ℝ)⌋₊ M,
      h * ((γ / (2 * (N : ℝ))) *
        (agentNorm (eulerTrajectory P h ψ₀ uOpt i - constAgentState N ψBar) +
          agentNorm (uOpt i)) ^ 2) ≤
      (cheapControlConst γ C_P β h ^ 2 / (h * (⌊(1 - lam) * (M : ℝ)⌋₊ : ℝ))) *
        ((γ / (2 * (N : ℝ))) * agentNorm (ψ₀ - constAgentState N ψBar) ^ 2) :=
  interior_turnpike_bound_of_dissipative_cheap hN hh hγ hlam0 ht hM
    (strict_dissipativity P ψBar hN hh hγ hγ1)
    (cheap_controllable P ψBar hN hh hγ hγ1 hβ hhβ hP)
    hOpt hr₁_pos

/-- General interior turnpike estimate for all `γ > 0` with comparison function
`α(x) = (min 1 γ / (2 * N)) * x ^ 2`. -/
theorem turnpike_interior_bound_general {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) {h γ β C_P lam t₀ T : ℝ} {M : ℕ}
    {ψ₀ : AgentState d N} {uOpt : ℕ → AgentState d N}
    (hN : 0 < N) (hh : 0 < h) (hγ : 0 < γ)
    (hβ : 0 < β) (hhβ : h * β < 1) (hP : IsBoundedKernel P C_P)
    (hlam0 : 0 < lam)
    (ht : t₀ < T) (hM : T - t₀ = (M : ℝ) * h)
    (hOpt : IsOptimalControl P γ ψBar h M ψ₀ uOpt)
    (hr₁_pos : 1 ≤ ⌊(1 - lam) * (M : ℝ)⌋₊) :
    ∑ i ∈ Finset.Ico ⌊(1 - lam) * (M : ℝ)⌋₊ M,
      h * ((min 1 γ / (2 * (N : ℝ))) *
        (agentNorm (eulerTrajectory P h ψ₀ uOpt i - constAgentState N ψBar) +
          agentNorm (uOpt i)) ^ 2) ≤
      (cheapControlConstGeneral γ C_P β h ^ 2 / (h * (⌊(1 - lam) * (M : ℝ)⌋₊ : ℝ))) *
        ((min 1 γ / (2 * (N : ℝ))) * agentNorm (ψ₀ - constAgentState N ψBar) ^ 2) :=
  interior_turnpike_bound_of_dissipative_cheap hN hh hγ hlam0 ht hM
    (strict_dissipativity_general P ψBar hN hh hγ)
    (cheap_controllable_general P ψBar hN hh hγ hβ hhβ hP)
    hOpt hr₁_pos

/-- Interior turnpike property across all horizons `T - t₀ ≥ τ₀ > 0` for `0 < γ ≤ 1`. -/
theorem turnpike_property {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) {h γ β C_P lam τ₀ : ℝ}
    (ψ₀ : AgentState d N)
    (hN : 0 < N) (hh : 0 < h) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ : 0 < β) (hhβ : h * β < 1) (hP : IsBoundedKernel P C_P)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hτ₀ : 0 < τ₀) :
    let α : ℝ → ℝ := fun x ↦ (γ / (2 * (N : ℝ))) * x ^ 2
    let C₁ : ℝ := turnpikeConst (cheapControlConst γ C_P β h) lam τ₀
      (α (agentNorm (ψ₀ - constAgentState N ψBar)))
    0 < C₁ ∧
      ∀ (t₀ T : ℝ) (M : ℕ) (uOpt : ℕ → AgentState d N),
        τ₀ ≤ T - t₀ → T - t₀ = (M : ℝ) * h → IsOptimalControl P γ ψBar h M ψ₀ uOpt →
        ∑ i ∈ Finset.Ico ⌊(1 - lam) * (M : ℝ)⌋₊ M,
          h * α (agentNorm (eulerTrajectory P h ψ₀ uOpt i - constAgentState N ψBar) +
            agentNorm (uOpt i)) ≤ C₁ := by
  dsimp only
  have hdiss := strict_dissipativity P ψBar hN hh hγ hγ1
  have hcheap := cheap_controllable P ψBar hN hh hγ hγ1 hβ hhβ hP
  have hx₀ : 0 ≤ (γ / (2 * (N : ℝ))) * agentNorm (ψ₀ - constAgentState N ψBar) ^ 2 := by
    positivity
  refine ⟨turnpikeConst_pos (cheapControlConst_pos hγ hP.1 hβ hh hhβ) hx₀, ?_⟩
  intro t₀ T M uOpt hT_ge hM hOpt
  have hb :=
    turnpike_bound_of_horizon_ge hN hh hγ hlam0 hlam1 hτ₀ hT_ge hM hdiss hcheap hOpt
  rw [turnpikeConst_def]
  linarith

/-- Instantiation of `HasInteriorTurnpikeDecay` (Definition 2.1 / Theorem 2.2) from
`turnpike_property` with horizon lower bound `τ₀ = h`, covering all `t₀ < T` with
`T - t₀ = M * h` for `0 < γ ≤ 1`. -/
theorem hasInteriorTurnpikeDecay_of_turnpike_property {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) {h γ β C_P lam : ℝ}
    (ψ₀ : AgentState d N)
    (hN : 0 < N) (hh : 0 < h) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ : 0 < β) (hhβ : h * β < 1) (hP : IsBoundedKernel P C_P)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    let α : ℝ → ℝ := fun x ↦ (γ / (2 * (N : ℝ))) * x ^ 2
    let C₁ : ℝ := turnpikeConst (cheapControlConst γ C_P β h) lam h
      (α (agentNorm (ψ₀ - constAgentState N ψBar)))
    HasInteriorTurnpikeDecay P γ ψBar h ψ₀ C₁ lam α := by
  dsimp only
  have htp := turnpike_property P ψBar ψ₀ hN hh hγ hγ1 hβ hhβ hP hlam0 hlam1 hh
  dsimp only at htp
  have hdiss := strict_dissipativity P ψBar hN hh hγ hγ1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨htp.1, hlam0, hlam1, hdiss.2.2.1, hdiss.2.2.2.1, ?_, hdiss.2.2.2.2.1, ?_⟩
  · intro x hx
    positivity
  · intro t₀ T M uOpt ht hM hOpt
    have hMpos : 0 < M := by
      have hMh : (0 : ℝ) < (M : ℝ) * h := hM ▸ sub_pos.mpr ht
      exact Nat.cast_pos.mp (pos_of_mul_pos_left hMh hh.le)
    have hT_ge : h ≤ T - t₀ := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
        simpa using (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_iff.mpr hMpos)
      calc
        h = 1 * h := (one_mul h).symm
        _ ≤ (M : ℝ) * h := mul_le_mul_of_nonneg_right hM1 hh.le
        _ = T - t₀ := hM.symm
    exact htp.2 t₀ T M uOpt hT_ge hM hOpt

/-- General instantiation of `HasInteriorTurnpikeDecay` for all `γ > 0` with comparison function
`α(x) = (min 1 γ / (2 * N)) * x ^ 2` and horizon lower bound `τ₀ = h`. -/
theorem hasInteriorTurnpikeDecay_general {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) {h γ β C_P lam : ℝ}
    (ψ₀ : AgentState d N)
    (hN : 0 < N) (hh : 0 < h) (hγ : 0 < γ)
    (hβ : 0 < β) (hhβ : h * β < 1) (hP : IsBoundedKernel P C_P)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    let α : ℝ → ℝ := fun x ↦ (min 1 γ / (2 * (N : ℝ))) * x ^ 2
    let C₁ : ℝ := turnpikeConst (cheapControlConstGeneral γ C_P β h) lam h
      (α (agentNorm (ψ₀ - constAgentState N ψBar)))
    HasInteriorTurnpikeDecay P γ ψBar h ψ₀ C₁ lam α := by
  dsimp only
  have hdiss := strict_dissipativity_general P ψBar hN hh hγ
  have hcheap := cheap_controllable_general P ψBar hN hh hγ hβ hhβ hP
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmin : 0 < min 1 γ := lt_min zero_lt_one hγ
  have hx₀ : 0 ≤ (min 1 γ / (2 * (N : ℝ))) * agentNorm (ψ₀ - constAgentState N ψBar) ^ 2 := by
    positivity
  refine ⟨turnpikeConst_pos (cheapControlConstGeneral_pos hγ hP.1 hβ hh hhβ) hx₀,
    hlam0, hlam1, hdiss.2.2.1, hdiss.2.2.2.1, ?_, hdiss.2.2.2.2.1, ?_⟩
  · intro x hx
    positivity
  · intro t₀ T M uOpt ht hM hOpt
    have hMpos : 0 < M := by
      have hMh : (0 : ℝ) < (M : ℝ) * h := hM ▸ sub_pos.mpr ht
      exact Nat.cast_pos.mp (pos_of_mul_pos_left hMh hh.le)
    have hT_ge : h ≤ T - t₀ := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
        simpa using (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_iff.mpr hMpos)
      calc
        h = 1 * h := (one_mul h).symm
        _ ≤ (M : ℝ) * h := mul_le_mul_of_nonneg_right hM1 hh.le
        _ = T - t₀ := hM.symm
    have hb :=
      turnpike_bound_of_horizon_ge hN hh hγ hlam0 hlam1 hh hT_ge hM hdiss hcheap hOpt
    rw [turnpikeConst_def]
    linarith

end MainTurnpike

/-! ### 3. Uniformity of the turnpike property for `h → 0⁺` (Section 4) -/

section StepSizeUniformity

/-- Algebraic identity `C̃₀(h) = (1 / (2 β - h β²)) (2 / γ + 4 (β² + 2 β C_P + 2 C_P²))` for
`h ≠ 0` (Section 4, Eq. `(434)`). -/
theorem cheapControlConst_eq_inv_quad {γ C_P β h : ℝ} (hh : h ≠ 0) :
    cheapControlConst γ C_P β h =
      (1 / (2 * β - h * β ^ 2)) * (2 / γ + 4 * (β ^ 2 + 2 * β * C_P + 2 * C_P ^ 2)) := by
  rw [cheapControlConst_def]
  congr 1
  have hpoly : 1 - (1 - h * β) ^ 2 = h * (2 * β - h * β ^ 2) := by ring
  rw [hpoly]
  by_cases hq : 2 * β - h * β ^ 2 = 0
  · simp [hq]
  · field_simp [hh, hq]

/-- Limiting cheap control constant `D̃₀ = (1 / β) (1 / γ + 2 (β² + 2 β C_P + 2 C_P²))` as
`h → 0⁺` (Section 4, Eq. `(443)`). -/
@[expose] noncomputable def cheapControlLimitConst (γ C_P β : ℝ) : ℝ :=
  (1 / β) * (1 / γ + 2 * (β ^ 2 + 2 * β * C_P + 2 * C_P ^ 2))

/-- Definitional unfolding of `cheapControlLimitConst`. -/
theorem cheapControlLimitConst_def (γ C_P β : ℝ) :
    cheapControlLimitConst γ C_P β =
      (1 / β) * (1 / γ + 2 * (β ^ 2 + 2 * β * C_P + 2 * C_P ^ 2)) := rfl

/-- Positivity of `cheapControlLimitConst` when `0 < γ`, `0 ≤ C_P`, and `0 < β`. -/
theorem cheapControlLimitConst_pos {γ C_P β : ℝ}
    (hγ : 0 < γ) (hCP : 0 ≤ C_P) (hβ : 0 < β) :
    0 < cheapControlLimitConst γ C_P β := by
  rw [cheapControlLimitConst_def]
  positivity

/-- Vanishing-stepsize limit `lim_{h → 0⁺} C̃₀(h) = D̃₀` (Section 4, Eq. `(439)`). -/
theorem tendsto_cheapControlConst_nhdsWithin_zero {γ C_P β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (cheapControlConst γ C_P β)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (cheapControlLimitConst γ C_P β)) := by
  let K : ℝ := 2 / γ + 4 * (β ^ 2 + 2 * β * C_P + 2 * C_P ^ 2)
  let g : ℝ → ℝ := fun h ↦ (1 / (2 * β - h * β ^ 2)) * K
  have hg_cont : ContinuousAt g 0 := by
    have hden_cont : ContinuousAt (fun h : ℝ ↦ 2 * β - h * β ^ 2) 0 :=
      continuousAt_const.sub (continuousAt_id.mul continuousAt_const)
    have hden_ne : 2 * β - (0 : ℝ) * β ^ 2 ≠ 0 := by
      simp [hβ.ne']
    exact (continuousAt_const.div hden_cont hden_ne).mul continuousAt_const
  have hg0 : g 0 = cheapControlLimitConst γ C_P β := by
    dsimp only [g, K]
    rw [cheapControlLimitConst_def]
    field_simp [hβ.ne']
    ring
  have hcongr : Set.EqOn g (cheapControlConst γ C_P β) (Set.Ioi 0) := by
    intro h hh
    exact (cheapControlConst_eq_inv_quad (ne_of_gt hh)).symm
  have hg_within :
      Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (cheapControlLimitConst γ C_P β)) := by
    rw [← hg0]
    exact hg_cont.continuousWithinAt
  exact hg_within.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hcongr)

/-- Strict monotonicity (increasing) of `C̃₀(h)` with respect to `h ∈ (0, 1 / β)`. -/
theorem strictMonoOn_cheapControlConst {γ C_P β : ℝ}
    (hγ : 0 < γ) (hCP : 0 ≤ C_P) (hβ : 0 < β) :
    StrictMonoOn (cheapControlConst γ C_P β) (Set.Ioo 0 (1 / β)) := by
  intro h₁ hh₁ h₂ hh₂ hlt
  have h1_pos : 0 < h₁ := hh₁.1
  have h2_pos : 0 < h₂ := hh₂.1
  have h2_lt : h₂ < 1 / β := hh₂.2
  have hden2 : 0 < 2 * β - h₂ * β ^ 2 := by
    have hprod : h₂ * β < 1 := (lt_div_iff₀ hβ).mp h2_lt
    nlinarith
  have hden_lt : 2 * β - h₂ * β ^ 2 < 2 * β - h₁ * β ^ 2 := by
    have hβ2 : 0 < β ^ 2 := sq_pos_of_pos hβ
    nlinarith
  have hK : 0 < 2 / γ + 4 * (β ^ 2 + 2 * β * C_P + 2 * C_P ^ 2) := by positivity
  rw [cheapControlConst_eq_inv_quad h1_pos.ne', cheapControlConst_eq_inv_quad h2_pos.ne']
  exact mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt hden2 hden_lt) hK

/-- Strict lower bound `D̃₀ < C̃₀(h)` for all `h ∈ (0, 1 / β)` (Section 4, Eq. `(452)`). -/
theorem cheapControlLimitConst_lt_cheapControlConst {γ C_P β h : ℝ}
    (hγ : 0 < γ) (hCP : 0 ≤ C_P) (hβ : 0 < β) (hh : h ∈ Set.Ioo 0 (1 / β)) :
    cheapControlLimitConst γ C_P β < cheapControlConst γ C_P β h := by
  have hh0 : 0 < h := hh.1
  have hprod : h * β < 1 := (lt_div_iff₀ hβ).mp hh.2
  have hden : 0 < 2 * β - h * β ^ 2 := by nlinarith
  have hK : 0 < 2 / γ + 4 * (β ^ 2 + 2 * β * C_P + 2 * C_P ^ 2) := by positivity
  have hlim_eq :
      cheapControlLimitConst γ C_P β =
        (1 / (2 * β)) * (2 / γ + 4 * (β ^ 2 + 2 * β * C_P + 2 * C_P ^ 2)) := by
    rw [cheapControlLimitConst_def]
    field_simp [hβ.ne']
    ring
  rw [hlim_eq, cheapControlConst_eq_inv_quad hh0.ne']
  refine mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt hden ?_) hK
  have hβ2 : 0 < β ^ 2 := sq_pos_of_pos hβ
  nlinarith

/-- Uniform upper bound `C̃₀(h) ≤ 2 D̃₀` for all `h ∈ (0, 1 / β)` (Section 4, Eq. `(452)`). -/
theorem cheapControlConst_le_two_mul_limit {γ C_P β h : ℝ}
    (hγ : 0 < γ) (hCP : 0 ≤ C_P) (hβ : 0 < β) (hh : h ∈ Set.Ioo 0 (1 / β)) :
    cheapControlConst γ C_P β h ≤ 2 * cheapControlLimitConst γ C_P β := by
  have hh0 : 0 < h := hh.1
  have hprod : h * β < 1 := (lt_div_iff₀ hβ).mp hh.2
  have hden_ge : β ≤ 2 * β - h * β ^ 2 := by nlinarith
  have hK : 0 < 2 / γ + 4 * (β ^ 2 + 2 * β * C_P + 2 * C_P ^ 2) := by positivity
  have htwo_eq :
      2 * cheapControlLimitConst γ C_P β =
        (1 / β) * (2 / γ + 4 * (β ^ 2 + 2 * β * C_P + 2 * C_P ^ 2)) := by
    rw [cheapControlLimitConst_def]
    ring
  rw [htwo_eq, cheapControlConst_eq_inv_quad hh0.ne']
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hβ hden_ge) hK.le

/-- Step-size-uniform cheap controllability with constant `2 D̃₀` across all `h ∈ (0, 1 / β)`
(Section 4, lines 453--458). -/
theorem uniform_cheap_controllable_on_Ioo {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) {γ β C_P h : ℝ}
    (hN : 0 < N) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hβ : 0 < β)
    (hP : IsBoundedKernel P C_P) (hh : h ∈ Set.Ioo 0 (1 / β)) :
    IsCheaplyControllable P γ ψBar h (2 * cheapControlLimitConst γ C_P β) 0
      (fun _ : AgentState d N ↦ (0 : ℝ)) (fun x ↦ (γ / (2 * (N : ℝ))) * x ^ 2) := by
  have hh0 : 0 < h := hh.1
  have hhβ : h * β < 1 := (lt_div_iff₀ hβ).mp hh.2
  have hcheap := cheap_controllable P ψBar hN hh0 hγ hγ1 hβ hhβ hP
  have hD₀_pos : 0 < 2 * cheapControlLimitConst γ C_P β := by
    have := cheapControlLimitConst_pos hγ hP.1 hβ
    linarith
  refine ⟨hD₀_pos, le_rfl, ?_⟩
  intro t₀ T M ψ₀ uOpt ht hM hOpt
  have hbound := hcheap.2.2 t₀ T M ψ₀ uOpt ht hM hOpt
  have hC₀_le := cheapControlConst_le_two_mul_limit hγ hP.1 hβ hh
  have hα_nonneg : 0 ≤ (γ / (2 * (N : ℝ))) * agentNorm (ψ₀ - constAgentState N ψBar) ^ 2 := by
    positivity
  have hmono :
      cheapControlConst γ C_P β h *
          ((γ / (2 * (N : ℝ))) * agentNorm (ψ₀ - constAgentState N ψBar) ^ 2) ≤
        (2 * cheapControlLimitConst γ C_P β) *
          ((γ / (2 * (N : ℝ))) * agentNorm (ψ₀ - constAgentState N ψBar) ^ 2) :=
    mul_le_mul_of_nonneg_right hC₀_le hα_nonneg
  linarith

/-- Step-size-uniform interior turnpike inequality across all `h ∈ (0, 1 / β)` and all horizons
`T - t₀ ≥ τ₀ > 0` (Section 4, lines 460--464). -/
theorem uniform_turnpike_on_Ioo {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψBar : EuclideanSpace ℝ (Fin d)) {γ β C_P lam τ₀ : ℝ}
    (ψ₀ : AgentState d N)
    (hN : 0 < N) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hβ : 0 < β)
    (hP : IsBoundedKernel P C_P) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hτ₀ : 0 < τ₀) :
    let α : ℝ → ℝ := fun x ↦ (γ / (2 * (N : ℝ))) * x ^ 2
    let C₁Unif : ℝ := turnpikeConst (2 * cheapControlLimitConst γ C_P β) lam τ₀
      (α (agentNorm (ψ₀ - constAgentState N ψBar)))
    0 < C₁Unif ∧
      ∀ {h t₀ T : ℝ} {M : ℕ} {uOpt : ℕ → AgentState d N},
        h ∈ Set.Ioo 0 (1 / β) → τ₀ ≤ T - t₀ → T - t₀ = (M : ℝ) * h →
        IsOptimalControl P γ ψBar h M ψ₀ uOpt →
        ∑ i ∈ Finset.Ico ⌊(1 - lam) * (M : ℝ)⌋₊ M,
          h * α (agentNorm (eulerTrajectory P h ψ₀ uOpt i - constAgentState N ψBar) +
            agentNorm (uOpt i)) ≤ C₁Unif := by
  dsimp only
  have hD₀_pos : 0 < 2 * cheapControlLimitConst γ C_P β := by
    have := cheapControlLimitConst_pos hγ hP.1 hβ
    linarith
  have hx₀ : 0 ≤ (γ / (2 * (N : ℝ))) * agentNorm (ψ₀ - constAgentState N ψBar) ^ 2 := by
    positivity
  refine ⟨turnpikeConst_pos hD₀_pos hx₀, ?_⟩
  intro h t₀ T M uOpt hh hT_ge hM hOpt
  have hdiss := strict_dissipativity P ψBar hN hh.1 hγ hγ1
  have hcheap := uniform_cheap_controllable_on_Ioo P ψBar hN hγ hγ1 hβ hP hh
  have hb :=
    turnpike_bound_of_horizon_ge hN hh.1 hγ hlam0 hlam1 hτ₀ hT_ge hM hdiss hcheap hOpt
  rw [turnpikeConst_def]
  linarith

end StepSizeUniformity

/-! ### 4. Intended-domain non-vacuity witness -/

section NonVacuityWitness

/-- Concrete intended-domain witness (`d = 2`, `N = 3`, `γ = 1 / 10`, `β = 3`,
`P(x, y) = sin ‖x - y‖`, `h = 1 / 100`, `M = 10`) demonstrating joint satisfiability of kernel
boundedness, optimal control existence, strict dissipativity, cheap controllability, interior
turnpike decay, and `h`-uniformity on a non-degenerate multi-agent system. -/
theorem intendedDomain_turnpike_witness :
    let P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x y ↦ Real.sin ‖x - y‖
    let ψBar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2)
    let ψ₀ : AgentState 2 3 := fun k ↦ EuclideanSpace.single 1 (k : ℝ)
    IsBoundedKernel P 1 ∧
      (∃ uOpt : ℕ → AgentState 2 3, IsOptimalControl P (1 / 10) ψBar (1 / 100) 10 ψ₀ uOpt) ∧
      (∀ (uOpt : ℕ → AgentState 2 3),
        IsOptimalControl P (1 / 10) ψBar (1 / 100) 10 ψ₀ uOpt →
        ∑ i ∈ Finset.Ico ⌊(1 - (1 / 2 : ℝ)) * (10 : ℝ)⌋₊ 10,
          (1 / 100 : ℝ) * (((1 / 10 : ℝ) / (2 * (3 : ℝ))) *
            (agentNorm (eulerTrajectory P (1 / 100) ψ₀ uOpt i - constAgentState 3 ψBar) +
              agentNorm (uOpt i)) ^ 2) ≤
          turnpikeConst (2 * cheapControlLimitConst (1 / 10) 1 3) (1 / 2) (1 / 10)
            (((1 / 10 : ℝ) / (2 * (3 : ℝ))) * agentNorm (ψ₀ - constAgentState 3 ψBar) ^ 2)) := by
  dsimp only
  let P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x y ↦ Real.sin ‖x - y‖
  let ψBar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2)
  let ψ₀ : AgentState 2 3 := fun k ↦ EuclideanSpace.single 1 (k : ℝ)
  have hP : IsBoundedKernel P 1 :=
    ⟨zero_le_one, fun x y ↦ Real.abs_sin_le_one _⟩
  have hP_cont : Continuous (Function.uncurry P) := by
    have hsub : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        p.1 - p.2) := continuous_fst.sub continuous_snd
    exact Real.continuous_sin.comp (continuous_norm.comp hsub)
  have hex : ∃ uOpt : ℕ → AgentState 2 3, IsOptimalControl P (1 / 10) ψBar (1 / 100) 10 ψ₀ uOpt :=
    exists_isOptimalControl hP_cont (by norm_num) (by norm_num) (by norm_num) 10 ψ₀
  have hunif :=
    uniform_turnpike_on_Ioo P ψBar ψ₀ (γ := 1 / 10) (β := 3) (C_P := 1)
      (lam := 1 / 2) (τ₀ := 1 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hP (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hP, hex, fun uOpt hOpt ↦ ?_⟩
  exact hunif.2 (h := 1 / 100) (t₀ := 0) (T := 1 / 10) (M := 10)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) hOpt

/-- Requiring `|P(x, y)| ≤ 0` for all `x, y` forces `P` to vanish identically. -/
theorem isBoundedKernel_zero_implies_eq_zero {d : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : IsBoundedKernel P 0) (x y : EuclideanSpace ℝ (Fin d)) :
    P x y = 0 :=
  abs_nonpos_iff.mp (hP.2 x y)

/-- Concrete counterexample (`t₀ = 0`, `T = 1`, `h = 1`, `M = 1`, `λ = 1 / 2`) where
`T - t₀ = M * h` holds, yet `r₁ = ⌊(1 - λ) M⌋₊ = 0`, so `h * r₁ = 0 < (1 - λ) * T`. -/
theorem floor_step_product_lt_target_example :
    let t₀ : ℝ := 0
    let T : ℝ := 1
    let h : ℝ := 1
    let M : ℕ := 1
    let lam : ℝ := 1 / 2
    t₀ < T ∧ T - t₀ = (M : ℝ) * h ∧
      h * (⌊(1 - lam) * (M : ℝ)⌋₊ : ℝ) < (1 - lam) * T := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hfl : ⌊(1 - (1 / 2 : ℝ)) * ((1 : ℕ) : ℝ)⌋₊ = 0 :=
    Nat.floor_eq_zero.mpr (by norm_num)
  rw [hfl]
  norm_num

end NonVacuityWitness

end Papers.arxiv_2404_06134
