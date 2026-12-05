

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Qi, Kaidi Huang, Zhiyuan Fan, Bolun
   Xu, "Long-Term Energy Management for Microgrid with Hybrid Hydrogen-Battery Energy Storage: A
   Prediction-Free Coordinated Optimization Framework", arXiv:2407.21698v2,
   https://arxiv.org/abs/2407.21698v2, DOI: https://doi.org/10.1016/j.apenergy.2024.124485.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.OnlineConvex.DynamicRegret
public import PaperLib.Optimization.OnlineConvex.VirtualQueue
public import Papers.arxiv_2407_21698.MicrogridDispatch
public import Papers.arxiv_2407_21698.ReferenceTracking

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# VQB-OCO Performance Theorem, Microgrid Instantiation, and Appendix B Errata Witnesses

Formalizes Section 4.4(3)–(4) (Algorithm 1, `\eqref{parameter}`–`\eqref{results}`, Theorem 1
`\label{performance}`) and Appendix B (`\label{proof1}`) of Qi–Huang–Fan–Xu (`arXiv:2407.21698`),
instantiates Theorem 1 on the concrete 10-dimensional online microgrid dispatch model coupled with
data-driven kernel-regression SoC reference tracking, and provides compiling counterexamples and
repaired statements for the Appendix B discrepancies.

## Main declarations

- **Finite-dimensional Theorem 1**:
  `Papers.arxiv_2407_21698.isCompact_of_isClosed_diam`,
  `Papers.arxiv_2407_21698.vqbOco_paper_theorem1_explicit`,
  `Papers.arxiv_2407_21698.vqbOco_paper_theorem1`,
  `Papers.arxiv_2407_21698.vqbOco_paper_theorem1_unrestricted_gamma`.
- **End-to-end microgrid dispatch instantiation**:
  `Papers.arxiv_2407_21698.microgridPeriodConstraintsSubgrad`,
  `Papers.arxiv_2407_21698.microgridPeriodConstraintsSubgrad_mem_hilbertSubdiff`,
  `Papers.arxiv_2407_21698.norm_microgridPeriodConstraintsSubgrad_le`,
  `Papers.arxiv_2407_21698.microgrid_online_dynamicRegret_witness`.
- **Appendix B counterexamples & repairs**:
  `Papers.arxiv_2407_21698.erratum_reg9_index_out_of_range`,
  `Papers.arxiv_2407_21698.repaired_reg9_index_in_range`,
  `Papers.arxiv_2407_21698.erratum_reg13_missing_add_two`,
  `Papers.arxiv_2407_21698.repaired_reg13_log_bound`.

## Source correspondence

From `LDES.tex`:

- Section 4.4(3)–(4) (Eqs. (18)–(27), Algorithm 1, Assumptions 1–3, Theorem 1):
  `Papers.arxiv_2407_21698.vqbOco_paper_theorem1_explicit`,
  `Papers.arxiv_2407_21698.vqbOco_paper_theorem1`.
- Appendix B:
  `Optimization.vqbOcoRollout_dynamicRegret_explicit_le`,
  `Optimization.vqbOcoRollout_dynamicRegret_le`,
  `Papers.arxiv_2407_21698.repaired_reg9_index_in_range`,
  `Papers.arxiv_2407_21698.repaired_reg13_log_bound`.

## Appendix B Repairs

Two Appendix B proof-step discrepancies in `arXiv:2407.21698v2` (`LDES.tex`) are refuted on
genuine bounded convex domains and repaired:

1. The target-expert index step in Appendix B selects `i_0 = ⌊(1/2) log₂(1 + P_x / d(X))⌋ + 1`
   instead of `κ`: for `κ = 1/4, T = 64, d = 2, P_x = 126` (`y_t = (-1)^t ∈ [-1, 1]`),
   `M = 2 < 4 = i_0` (`erratum_reg9_index_out_of_range`). Repair: replace `1/2` with `κ`
   (`repaired_reg9_index_in_range`).
2. The prior-logarithm bound in Appendix B omits `+ 2` inside `ln(⌊κ log₂(1 + P_x / d(X))⌋)`:
   for `κ = 1/2, T = 64` (`M = 4`), `P_x = 0` yields vanishing floor argument `0` (while
   `ln(8/5) > 0`), and `P_x = 14` yields positive floor `1 > 0` with `2 ln 1 = 0 < ln(24/5)`
   (`erratum_reg13_missing_add_two`). Repair: add `+ 2` inside the logarithm
   (`repaired_reg13_log_bound`); Theorem 1's big-$\mathcal{O}$ bound in Eq. (27) remains valid.
-/

@[expose] public section

open Optimization ProbabilityTheory Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2407_21698

/-! ### Finite-dimensional compactness and Paper Theorem 1 (`\label{performance}`) -/

section Theorem1

/-- On a finite-dimensional real normed space, any closed set with finite diameter bound `d` is
compact. -/
theorem isCompact_of_isClosed_diam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E} (hX_closed : IsClosed X) {d : ℝ}
    (hdiam : ∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d) :
    IsCompact X := by
  by_cases hne : X.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hsub : X ⊆ Metric.closedBall x₀ d := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hdiam x hx x₀ hx₀
    exact Metric.isCompact_of_isClosed_isBounded hX_closed
      (Metric.isBounded_closedBall.subset hsub)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isCompact_empty

/-- **Explicit adaptive VQB-OCO dynamic regret bound on finite-dimensional spaces**: on a
closed, nonempty, bounded-diameter (`d > 0`) convex set `X` in finite-dimensional `E`, under
convex constraints `g t`, uniformly `G`-bounded subgradients (`G > 0`) for `f t` and `g t` on
`t < T`, `α₀, β₀ > 0`, `γ₀ ∈ (0, 1 / √(2 G))`, `c ∈ (0, 1)`, `κ ≥ 0`, `1 ≤ T`, nonnegative
initial queues `0 ≤ st₀.queue i k`, `st₀.cumLoss = 0`, and `st₀.expert i ∈ X`, the canonical
VQB-OCO rollout (`Optimization.vqbOcoRollout`) satisfies the explicit adaptive dynamic regret bound.
-/
theorem vqbOco_paper_theorem1_explicit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E}
    (hX_closed : IsClosed X) (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    {d G α₀ β₀ γ₀ c κ : ℝ} (hd : 0 < d) (hdiam : ∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d)
    (hG : 0 < G) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hγ₀ : γ₀ ∈ Set.Ioo 0 (1 / Real.sqrt (2 * G)))
    (hc0 : 0 < c) (hc1 : c < 1) (hκ0 : 0 ≤ κ)
    {m T : ℕ} (hT : 1 ≤ T)
    (f : ℕ → E → ℝ) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    (hg_conv : ∀ t < T, ∀ k : Fin m, ConvexOn ℝ X (fun x ↦ g t x k))
    (hsub_f : ∀ t < T, ∀ x ∈ X, subgrad t x ∈ hilbertSubdiff (f t) x)
    (hsub_f_bd : ∀ t < T, ∀ x ∈ X, ‖subgrad t x‖ ≤ G)
    (hg_sub_bd : ∀ t < T, ∀ k : Fin m, ∀ x ∈ X, ∃ p ∈ hilbertSubdiff (fun z ↦ g t z k) x, ‖p‖ ≤ G)
    (st₀ : VqbOcoState E m (vqbNumExperts κ T))
    (hx₀ : ∀ i, st₀.expert i ∈ X) (hq₀ : ∀ i k, 0 ≤ st₀.queue i k) (hcum₀ : st₀.cumLoss = 0)
    (y : ℕ → E) (hy_mem : ∀ t < T, y t ∈ X) (hy_feas : ∀ t < T, ∀ k : Fin m, g t (y t) k ≤ 0) :
    let M := vqbNumExperts κ T
    let hM := vqbNumExperts_pos κ T
    let γ := vqbHedgeRate γ₀ c T
    let rollout := vqbOcoRollout X hM subgrad g α₀ β₀ γ c st₀
    let xAgg := fun t ↦ vqbOcoAggregate M hM γ (rollout t)
    let P_x := pathLength y T
    ∑ t ∈ Finset.range T, (f t (xAgg t) - f t (y t)) ≤
      4 * d ^ 2 / α₀ * (T : ℝ) ^ c * (1 + P_x / d) ^ (1 - κ) +
        G ^ 2 * α₀ / (2 * (1 - c)) * (T : ℝ) ^ (1 - c) * (1 + P_x / d) ^ κ +
        γ₀ * (G * d) ^ 2 / 2 * (T : ℝ) ^ (1 - c) +
        2 / γ₀ * (T : ℝ) ^ c *
          Real.log ((Nat.floor (κ * Real.logb 2 (1 + P_x / d)) : ℝ) + 2) := by
  have hX_comp : IsCompact X := isCompact_of_isClosed_diam hX_closed hdiam
  have hg_cont : ∀ t < T, ∀ k : Fin m, ContinuousOn (fun x ↦ g t x k) X := fun t ht k ↦
    continuousOn_of_hilbertSubdiff_bound hG.le (hg_sub_bd t ht k)
  exact vqbOcoRollout_dynamicRegret_explicit_le hX_comp hX_ne hX_conv hd hdiam hG.le hα₀ hβ₀.le
    hγ₀.1 hc0 hc1 hκ0 hT f subgrad g hg_conv hg_cont hsub_f hsub_f_bd st₀ hx₀ hq₀ hcum₀
    y hy_mem hy_feas

/-- Generalization of the finite-dimensional VQB-OCO dynamic regret theorem without the upper
restriction `γ₀ < 1 / √(2 G)`: any `γ₀ > 0`, `G ≥ 0`, and `β₀ ≥ 0` achieve the same dynamic
regret rate. -/
theorem vqbOco_paper_theorem1_unrestricted_gamma
    {d G α₀ γ₀ c κ : ℝ} (hd : 0 < d) (hG : 0 ≤ G) (hα₀ : 0 < α₀) (hγ₀ : 0 < γ₀)
    (hc0 : 0 < c) (hc1 : c < 1) (hκ0 : 0 ≤ κ) (hκc : κ ≤ c) :
    ∃ C > 0,
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        {X : Set E}, IsClosed X → X.Nonempty → Convex ℝ X → (∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d) →
        ∀ {β₀ : ℝ}, 0 ≤ β₀ → ∀ {m T : ℕ}, 1 ≤ T →
        ∀ (f : ℕ → E → ℝ) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ),
          (∀ t < T, ∀ k : Fin m, ConvexOn ℝ X (fun x ↦ g t x k)) →
          (∀ t < T, ∀ k : Fin m, ∀ x ∈ X, ∃ p ∈ hilbertSubdiff (fun z ↦ g t z k) x, ‖p‖ ≤ G) →
          (∀ t < T, ∀ x ∈ X, subgrad t x ∈ hilbertSubdiff (f t) x) →
          (∀ t < T, ∀ x ∈ X, ‖subgrad t x‖ ≤ G) →
          ∀ (st₀ : VqbOcoState E m (vqbNumExperts κ T)),
            (∀ i, st₀.expert i ∈ X) → (∀ i k, 0 ≤ st₀.queue i k) → st₀.cumLoss = 0 →
            ∀ (y : ℕ → E), (∀ t < T, y t ∈ X) → (∀ t < T, ∀ k : Fin m, g t (y t) k ≤ 0) →
              ∑ t ∈ Finset.range T,
                  (f t (vqbOcoAggregate (vqbNumExperts κ T) (vqbNumExperts_pos κ T)
                    (vqbHedgeRate γ₀ c T)
                    (vqbOcoRollout X (vqbNumExperts_pos κ T) subgrad g α₀ β₀
                      (vqbHedgeRate γ₀ c T) c st₀ t)) - f t (y t)) ≤
                C * ((T : ℝ) ^ c * (1 + pathLength y T) ^ (1 - κ) +
                  (T : ℝ) ^ (1 - c) * (1 + pathLength y T) ^ κ) := by
  obtain ⟨C, hC_pos, hbound⟩ :=
    vqbOcoRollout_dynamicRegret_le (d := d) (G := G) (α₀ := α₀) (γ₀ := γ₀) (c := c) (κ := κ)
      hd hG hα₀ hγ₀ hc0 hc1 hκ0 hκc
  refine ⟨C, hC_pos, fun hX_closed hX_ne hX_conv hdiam β₀ hβ₀ m T hT f subgrad g
    hg_conv hg_sub_bd hsub_f hsub_f_bd st₀ hx₀ hq₀ hcum₀ y hy_mem hy_feas ↦ ?_⟩
  exact hbound (isCompact_of_isClosed_diam hX_closed hdiam) hX_ne hX_conv hdiam hβ₀ hT f subgrad
    g hg_conv (fun t ht k ↦ continuousOn_of_hilbertSubdiff_bound hG (hg_sub_bd t ht k)) hsub_f
    hsub_f_bd st₀ hx₀ hq₀ hcum₀ y hy_mem hy_feas

/-- **Finite-dimensional VQB-OCO dynamic regret theorem**: there exists `C > 0` depending only on
`(α₀, γ₀, c, κ, G, d)` (independent of `T`, `m`, `f`, `g`, `y`, and `P_x`) such that the VQB-OCO
dynamic regret satisfies `Reg ≤ C * (T ^ c * (1 + P_x) ^ (1 - κ) + T ^ (1 - c) * (1 + P_x) ^ κ)`.
-/
theorem vqbOco_paper_theorem1
    {d G α₀ γ₀ c κ : ℝ} (hd : 0 < d) (hG : 0 < G) (hα₀ : 0 < α₀)
    (hγ₀ : γ₀ ∈ Set.Ioo 0 (1 / Real.sqrt (2 * G)))
    (hc0 : 0 < c) (hc1 : c < 1) (hκ0 : 0 ≤ κ) (hκc : κ ≤ c) :
    ∃ C > 0,
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        {X : Set E}, IsClosed X → X.Nonempty → Convex ℝ X → (∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d) →
        ∀ {β₀ : ℝ}, 0 < β₀ → ∀ {m T : ℕ}, 1 ≤ T →
        ∀ (f : ℕ → E → ℝ) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ),
          (∀ t < T, ∀ k : Fin m, ConvexOn ℝ X (fun x ↦ g t x k)) →
          (∀ t < T, ∀ k : Fin m, ∀ x ∈ X, ∃ p ∈ hilbertSubdiff (fun z ↦ g t z k) x, ‖p‖ ≤ G) →
          (∀ t < T, ∀ x ∈ X, subgrad t x ∈ hilbertSubdiff (f t) x) →
          (∀ t < T, ∀ x ∈ X, ‖subgrad t x‖ ≤ G) →
          ∀ (st₀ : VqbOcoState E m (vqbNumExperts κ T)),
            (∀ i, st₀.expert i ∈ X) → (∀ i k, 0 ≤ st₀.queue i k) → st₀.cumLoss = 0 →
            ∀ (y : ℕ → E), (∀ t < T, y t ∈ X) → (∀ t < T, ∀ k : Fin m, g t (y t) k ≤ 0) →
              ∑ t ∈ Finset.range T,
                  (f t (vqbOcoAggregate (vqbNumExperts κ T) (vqbNumExperts_pos κ T)
                    (vqbHedgeRate γ₀ c T)
                    (vqbOcoRollout X (vqbNumExperts_pos κ T) subgrad g α₀ β₀
                      (vqbHedgeRate γ₀ c T) c st₀ t)) - f t (y t)) ≤
                C * ((T : ℝ) ^ c * (1 + pathLength y T) ^ (1 - κ) +
                  (T : ℝ) ^ (1 - c) * (1 + pathLength y T) ^ κ) := by
  obtain ⟨C, hC_pos, hbound⟩ :=
    vqbOco_paper_theorem1_unrestricted_gamma hd hG.le hα₀ hγ₀.1 hc0 hc1 hκ0 hκc
  exact ⟨C, hC_pos, fun hX_closed hX_ne hX_conv hdiam β₀ hβ₀ ↦
    hbound hX_closed hX_ne hX_conv hdiam hβ₀.le⟩

end Theorem1

/-! ### Concrete 10-dimensional microgrid dispatch instantiation of Theorem 1 -/

section MicrogridInstantiation

/-- Constant Hilbert-space gradient of `microgridPeriodConstraints loadDemand resAvail · k`
for each `k : Fin 4`. -/
noncomputable def microgridPeriodConstraintsSubgrad (k : Fin 4) :
    EuclideanSpace ℝ (Fin 10) :=
  (WithLp.equiv 2 (Fin 10 → ℝ)).symm fun j ↦
    match k with
    | 0 => match j with
      | 0 | 2 | 3 | 5 | 7 => 1
      | 4 | 6 => -1
      | _ => 0
    | 1 => match j with
      | 0 | 2 | 3 | 5 | 7 => -1
      | 4 | 6 => 1
      | _ => 0
    | 2 => if j = 0 then 1 else 0
    | 3 => if j = 2 then 1 else 0

theorem microgridPeriodConstraintsSubgrad_apply (k : Fin 4) (j : Fin 10) :
    microgridPeriodConstraintsSubgrad k j =
      match k with
      | 0 => match j with
        | 0 | 2 | 3 | 5 | 7 => 1
        | 4 | 6 => -1
        | _ => 0
      | 1 => match j with
        | 0 | 2 | 3 | 5 | 7 => -1
        | 4 | 6 => 1
        | _ => 0
      | 2 => if j = 0 then 1 else 0
      | 3 => if j = 2 then 1 else 0 :=
  rfl

private lemma sum_fin_ten (f : Fin 10 → ℝ) :
    ∑ k : Fin 10, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) = _
  ring

/-- Exact Hilbert-space subgradient membership for `microgridPeriodConstraints`. -/
theorem microgridPeriodConstraintsSubgrad_mem_hilbertSubdiff (loadDemand resAvail : ℝ)
    (k : Fin 4) (x : EuclideanSpace ℝ (Fin 10)) :
    microgridPeriodConstraintsSubgrad k ∈
      hilbertSubdiff (fun z ↦ microgridPeriodConstraints loadDemand resAvail z k) x := by
  rw [mem_hilbertSubdiff_iff]
  intro y
  have hinner : ⟪microgridPeriodConstraintsSubgrad k, y - x⟫_ℝ =
      microgridPeriodConstraints loadDemand resAvail y k -
        microgridPeriodConstraints loadDemand resAvail x k := by
    rw [PiLp.inner_apply, sum_fin_ten]
    fin_cases k
    · simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
        microgridPeriodConstraintsSubgrad_apply, microgridPeriodConstraints_apply]
      ring
    · simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
        microgridPeriodConstraintsSubgrad_apply, microgridPeriodConstraints_apply]
      ring
    · simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
        microgridPeriodConstraintsSubgrad_apply, microgridPeriodConstraints_apply, Fin.ext_iff]
      norm_num
    · simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
        microgridPeriodConstraintsSubgrad_apply, microgridPeriodConstraints_apply, Fin.ext_iff]
      norm_num
  linarith

/-- Euclidean norm bound `‖microgridPeriodConstraintsSubgrad k‖ ≤ 3`. -/
theorem norm_microgridPeriodConstraintsSubgrad_le (k : Fin 4) :
    ‖microgridPeriodConstraintsSubgrad k‖ ≤ 3 := by
  have hsq : ‖microgridPeriodConstraintsSubgrad k‖ ^ 2 ≤ (3 : ℝ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, sum_fin_ten]
    fin_cases k <;>
      · simp only [Real.norm_eq_abs, sq_abs, microgridPeriodConstraintsSubgrad_apply]
        norm_num
  nlinarith [norm_nonneg (microgridPeriodConstraintsSubgrad k)]

/-- End-to-end instantiation of `vqbOco_paper_theorem1_explicit` on the 10-dimensional
benchmark-scale microgrid dispatch polytope `X` coupled with kernel-regression SoC references
`onlineSocRefTraj`, non-stationary feasible comparator `y`, and strictly admissible parameters
(`G = 25`, `d = 1000`, `γ₀ = 1 / 10`, `c = κ = 1 / 2`, `T = 4`, `pathLength y 4 = 30 > 0`). -/
theorem microgrid_online_dynamicRegret_witness :
    let l : Fin 10 → ℝ := ![0, 0, 0, 0, 0, 0, 0, 0, 10, 100]
    let u : Fin 10 → ℝ := ![60, 50, 50, 0, 50, 50, 50, 50, 100, 1000]
    let X : Set (EuclideanSpace ℝ (Fin 10)) := {x | ∀ j : Fin 10, l j ≤ x j ∧ x j ≤ u j}
    let ξ₀ : ℕ → UncertaintySlot := fun t ↦ if t % 2 = 0 then (0, 50, 80) else (0, 60, 70)
    let ξ₁ : ℕ → UncertaintySlot := fun t ↦ if t % 2 = 0 then (0, 90, 40) else (0, 80, 30)
    let ξObs : ℕ → UncertaintySlot := fun t ↦ if t % 2 = 0 then (0, 55, 75) else (0, 62, 68)
    let eHist : Fin 2 → ℝ := ![400, 700]
    let eRef : ℕ → ℝ := fun t ↦
      onlineSocRefTraj 2 t 0.1
        ![uncertaintyPrefixVec ξ₀ t, uncertaintyPrefixVec ξ₁ t]
        (uncertaintyPrefixVec ξObs t) (fun s _ ↦ eHist s) t
    let loadDemand : ℕ → ℝ := fun t ↦ if t % 2 = 0 then 40 else 30
    let resAvail : ℕ → ℝ := fun _ ↦ 50
    let f : ℕ → EuclideanSpace ℝ (Fin 10) → ℝ := fun t x ↦
      microgridOnlineVecObj microgridBenchmarkParams (eRef t) x
    let subgrad : ℕ → EuclideanSpace ℝ (Fin 10) → EuclideanSpace ℝ (Fin 10) := fun t x ↦
      microgridOnlineVecSubgrad microgridBenchmarkParams (eRef t) x
    let g : ℕ → EuclideanSpace ℝ (Fin 10) → Fin 4 → ℝ := fun t x k ↦
      microgridPeriodConstraints (loadDemand t) (resAvail t) x k
    let M := vqbNumExperts (1 / 2 : ℝ) 4
    let hM := vqbNumExperts_pos (1 / 2 : ℝ) 4
    let γ := vqbHedgeRate (1 / 10 : ℝ) (1 / 2 : ℝ) 4
    let x₀ : EuclideanSpace ℝ (Fin 10) :=
      (WithLp.equiv 2 (Fin 10 → ℝ)).symm ![0, 0, 30, 0, 0, 0, 0, 0, 50, 500]
    let st₀ : VqbOcoState (EuclideanSpace ℝ (Fin 10)) 4 M := ⟨fun _ ↦ x₀, 0, 0⟩
    let rollout := vqbOcoRollout X hM subgrad g 1 1 γ (1 / 2) st₀
    let xAgg := fun t ↦ vqbOcoAggregate M hM γ (rollout t)
    let y : ℕ → EuclideanSpace ℝ (Fin 10) := fun t ↦
      (WithLp.equiv 2 (Fin 10 → ℝ)).symm ![0, 0, loadDemand t, 0, 0, 0, 0, 0, 50, 500]
    let P_x := pathLength y 4
    P_x = 30 ∧
      ∑ t ∈ Finset.range 4, (f t (xAgg t) - f t (y t)) ≤
        4 * (1000 : ℝ) ^ 2 / 1 * (4 : ℝ) ^ (1 / 2 : ℝ) * (1 + P_x / 1000) ^ (1 - 1 / 2 : ℝ) +
          (25 : ℝ) ^ 2 * 1 / (2 * (1 - 1 / 2 : ℝ)) * (4 : ℝ) ^ (1 - 1 / 2 : ℝ) *
              (1 + P_x / 1000) ^ (1 / 2 : ℝ) +
            (1 / 10 : ℝ) * (25 * 1000) ^ 2 / 2 * (4 : ℝ) ^ (1 - 1 / 2 : ℝ) +
            2 / (1 / 10 : ℝ) * (4 : ℝ) ^ (1 / 2 : ℝ) *
              Real.log ((Nat.floor ((1 / 2 : ℝ) * Real.logb 2 (1 + P_x / 1000)) : ℝ) + 2) := by
  let l : Fin 10 → ℝ := ![0, 0, 0, 0, 0, 0, 0, 0, 10, 100]
  let u : Fin 10 → ℝ := ![60, 50, 50, 0, 50, 50, 50, 50, 100, 1000]
  let X : Set (EuclideanSpace ℝ (Fin 10)) := {x | ∀ j : Fin 10, l j ≤ x j ∧ x j ≤ u j}
  let ξ₀ : ℕ → UncertaintySlot := fun t ↦ if t % 2 = 0 then (0, 50, 80) else (0, 60, 70)
  let ξ₁ : ℕ → UncertaintySlot := fun t ↦ if t % 2 = 0 then (0, 90, 40) else (0, 80, 30)
  let ξObs : ℕ → UncertaintySlot := fun t ↦ if t % 2 = 0 then (0, 55, 75) else (0, 62, 68)
  let eHist : Fin 2 → ℝ := ![400, 700]
  let eRef : ℕ → ℝ := fun t ↦
    onlineSocRefTraj 2 t 0.1
      ![uncertaintyPrefixVec ξ₀ t, uncertaintyPrefixVec ξ₁ t]
      (uncertaintyPrefixVec ξObs t) (fun s _ ↦ eHist s) t
  let loadDemand : ℕ → ℝ := fun t ↦ if t % 2 = 0 then 40 else 30
  let resAvail : ℕ → ℝ := fun _ ↦ 50
  let f : ℕ → EuclideanSpace ℝ (Fin 10) → ℝ := fun t x ↦
    microgridOnlineVecObj microgridBenchmarkParams (eRef t) x
  let subgrad : ℕ → EuclideanSpace ℝ (Fin 10) → EuclideanSpace ℝ (Fin 10) := fun t x ↦
    microgridOnlineVecSubgrad microgridBenchmarkParams (eRef t) x
  let g : ℕ → EuclideanSpace ℝ (Fin 10) → Fin 4 → ℝ := fun t x k ↦
    microgridPeriodConstraints (loadDemand t) (resAvail t) x k
  let x₀ : EuclideanSpace ℝ (Fin 10) :=
    (WithLp.equiv 2 (Fin 10 → ℝ)).symm ![0, 0, 30, 0, 0, 0, 0, 0, 50, 500]
  let y : ℕ → EuclideanSpace ℝ (Fin 10) := fun t ↦
    (WithLp.equiv 2 (Fin 10 → ℝ)).symm ![0, 0, loadDemand t, 0, 0, 0, 0, 0, 50, 500]
  have hX_closed : IsClosed X := by
    have heq : X = ⋂ j : Fin 10,
        (fun x : EuclideanSpace ℝ (Fin 10) ↦ x j) ⁻¹' Set.Icc (l j) (u j) := by
      ext x; simp [X, Set.mem_iInter]
    rw [heq]
    exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)
  have hx₀_mem : x₀ ∈ X := fun j ↦ by
    fin_cases j <;> simp [x₀, l, u] <;> norm_num
  have hX_conv : Convex ℝ X := by
    intro x hx y hy s t hs ht hst j
    have hx_j := hx j
    have hy_j := hy j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hl : l j = s * l j + t * l j := by rw [← add_mul, hst, one_mul]
    have hu : u j = s * u j + t * u j := by rw [← add_mul, hst, one_mul]
    exact ⟨by nlinarith, by nlinarith⟩
  have hdiam : ∀ a ∈ X, ∀ b ∈ X, ‖a - b‖ ≤ (1000 : ℝ) := fun a ha b hb ↦ by
    have hsq : ‖a - b‖ ^ 2 ≤ (1000 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, sum_fin_ten]
      have hbd : ∀ j : Fin 10, (a j - b j) ^ 2 ≤ (u j - l j) ^ 2 := fun j ↦ by
        have haj := ha j; have hbj := hb j
        have habs : |a j - b j| ≤ u j - l j := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [← sq_abs (a j - b j)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hsum : ∑ j : Fin 10, (a j - b j) ^ 2 ≤ ∑ j : Fin 10, (u j - l j) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hbd j
      rw [sum_fin_ten, sum_fin_ten] at hsum
      have hul : (u 0 - l 0) ^ 2 + (u 1 - l 1) ^ 2 + (u 2 - l 2) ^ 2 + (u 3 - l 3) ^ 2 +
          (u 4 - l 4) ^ 2 + (u 5 - l 5) ^ 2 + (u 6 - l 6) ^ 2 + (u 7 - l 7) ^ 2 +
          (u 8 - l 8) ^ 2 + (u 9 - l 9) ^ 2 = (836700 : ℝ) := by
        simp only [l, u]; norm_num
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
      linarith
    nlinarith [norm_nonneg (a - b)]
  have hγ₀ : (1 / 10 : ℝ) ∈ Set.Ioo 0 (1 / Real.sqrt (2 * 25)) := by
    refine ⟨by norm_num, ?_⟩
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : Real.sqrt (2 * 25) < 10 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    calc
      (1 / 10 : ℝ) * Real.sqrt (2 * 25) < (1 / 10 : ℝ) * 10 :=
        mul_lt_mul_of_pos_left hsq (by norm_num)
      _ = 1 := by norm_num
  have heRef_bd : ∀ t, eRef t ∈ Set.Icc (100 : ℝ) 1000 := fun t ↦ by
    refine onlineSocReference_mem_Icc (by norm_num) t 0.1 _ _ fun s ↦ ?_
    fin_cases s <;> simp [eHist] <;> norm_num
  have hsub_f : ∀ t < 4, ∀ x ∈ X, subgrad t x ∈ hilbertSubdiff (f t) x := fun t _ x _ ↦
    microgridOnlineVecSubgrad_mem_hilbertSubdiff microgridBenchmarkParams (eRef t)
      (by simp; norm_num) x
  have hsub_f_bd : ∀ t < 4, ∀ x ∈ X, ‖subgrad t x‖ ≤ (25 : ℝ) := fun t _ x hx ↦ by
    have hx9 := hx 9
    have he9 := heRef_bd t
    have hspan : |x 9 - eRef t| ≤ 900 := abs_le.mpr
      ⟨by linarith [hx9.1, he9.2, show l 9 = 100 by rfl],
        by linarith [hx9.2, he9.1, show u 9 = 1000 by rfl]⟩
    have hle := norm_microgridOnlineVecSubgrad_le microgridBenchmarkParams (eRef t) hspan
    simp only [microgridBenchmarkParams_h2, hydrogenBenchmarkParams_dt,
      microgridBenchmarkParams_cL, microgridBenchmarkParams_cD, microgridBenchmarkParams_cB,
      microgridBenchmarkParams_cH, microgridBenchmarkParams_phi] at hle
    norm_num at hle
    linarith
  have hg_conv : ∀ t < 4, ∀ k : Fin 4, ConvexOn ℝ X (fun x ↦ g t x k) := fun t _ k ↦
    convexOn_microgridPeriodConstraints (loadDemand t) (resAvail t) hX_conv k
  have hg_sub_bd : ∀ t < 4, ∀ k : Fin 4, ∀ x ∈ X,
      ∃ p ∈ hilbertSubdiff (fun z ↦ g t z k) x, ‖p‖ ≤ (25 : ℝ) := fun t _ k x _ ↦
    ⟨microgridPeriodConstraintsSubgrad k,
      microgridPeriodConstraintsSubgrad_mem_hilbertSubdiff (loadDemand t) (resAvail t) k x,
      (norm_microgridPeriodConstraintsSubgrad_le k).trans (by norm_num)⟩
  have hy_mem : ∀ t < 4, y t ∈ X := fun t _ j ↦ by
    dsimp only [y, loadDemand]
    split_ifs <;> fin_cases j <;> simp [l, u] <;> norm_num
  have hy_feas : ∀ t < 4, ∀ k : Fin 4, g t (y t) k ≤ 0 := fun t _ k ↦ by
    refine (microgridPeriodConstraints_nonpos_iff (loadDemand t) (resAvail t) (y t)).mpr ?_ k
    refine ⟨?_, ?_, ?_⟩
    · simp [y]
    · dsimp only [y, loadDemand]; split_ifs <;> norm_num
    · dsimp only [y, loadDemand, resAvail]; split_ifs <;> norm_num
  have hpath : pathLength y 4 = 30 := by
    rw [pathLength_def, show (4 - 1 : ℕ) = 3 by rfl]
    have hstep : ∀ t, t ∈ ({0, 1, 2} : Finset ℕ) → ‖y (t + 1) - y t‖ = 10 := by
      intro t ht
      have hsq : ‖y (t + 1) - y t‖ ^ 2 = (10 : ℝ) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, sum_fin_ten]
        fin_cases ht <;>
          · simp only [PiLp.sub_apply, y, loadDemand, WithLp.equiv_symm_apply,
              Real.norm_eq_abs, sq_abs]
            norm_num
      nlinarith [norm_nonneg (y (t + 1) - y t)]
    have hcongr : ∑ t ∈ Finset.range 3, ‖y (t + 1) - y t‖ =
        ∑ _t ∈ Finset.range 3, (10 : ℝ) :=
      Finset.sum_congr rfl fun t ht ↦ hstep t (by
        have ht3 : t < 3 := Finset.mem_range.mp ht
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega)
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  refine ⟨hpath, ?_⟩
  exact vqbOco_paper_theorem1_explicit hX_closed ⟨x₀, hx₀_mem⟩ hX_conv (d := 1000) (G := 25)
    (α₀ := 1) (β₀ := 1) (γ₀ := 1 / 10) (c := 1 / 2) (κ := 1 / 2) (by norm_num) hdiam
    (by norm_num) (by norm_num) (by norm_num) hγ₀ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) f subgrad g hg_conv hsub_f hsub_f_bd hg_sub_bd ⟨fun _ ↦ x₀, 0, 0⟩
    (fun _ ↦ hx₀_mem) (fun _ _ ↦ le_rfl) rfl y hy_mem hy_feas

end MicrogridInstantiation

/-! ### Appendix B errata counterexamples and repairs
(`\eqref{reg9}`, `\eqref{reg13}`, `\eqref{reg15}`) -/

section AppendixBErrata

private lemma unitSign_linear_assumptions {y : ℕ → ℝ} (hy_pm : ∀ t, y t = 1 ∨ y t = -1) :
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1
    let f : ℕ → ℝ → ℝ := fun t x ↦ -(y t) * x
    let subgrad : ℕ → ℝ → ℝ := fun t _ ↦ -(y t)
    let g : ℕ → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ 0
    IsClosed X ∧ X.Nonempty ∧ Convex ℝ X ∧
      (∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ (2 : ℝ)) ∧
      (∀ t < 64, ConvexOn ℝ X (f t)) ∧
      (∀ t < 64, ∀ k : Fin 1, ConvexOn ℝ X (fun x ↦ g t x k)) ∧
      (∀ t < 64, ∀ u ∈ X, ∀ v ∈ X, |f t u - f t v| ≤ (2 : ℝ)) ∧
      (∀ t < 64, ∀ x ∈ X, ‖g t x‖ ≤ (2 : ℝ)) ∧
      (∀ t < 64, ∀ x ∈ X, subgrad t x ∈ hilbertSubdiff (f t) x ∧ ‖subgrad t x‖ ≤ (1 : ℝ)) ∧
      (∀ t < 64, ∀ k : Fin 1, ∀ x ∈ X,
        ∃ p ∈ hilbertSubdiff (fun z ↦ g t z k) x, ‖p‖ ≤ (2 : ℝ)) ∧
      (∀ t < 64, y t ∈ X ∧ (∀ k : Fin 1, g t (y t) k ≤ 0) ∧
        IsMinOn (f t) {x ∈ X | ∀ k : Fin 1, g t x k ≤ 0} (y t)) := by
  dsimp only
  have hy_abs : ∀ t, |y t| = 1 := fun t ↦ by
    rcases hy_pm t with h | h <;> simp [h]
  refine ⟨isClosed_Icc, ⟨0, by norm_num⟩, convex_Icc (-1) 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
  · refine fun t _ ↦ ⟨convex_Icc (-1) 1, fun x _ z _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  · exact fun _ _ _ ↦ convexOn_const 0 (convex_Icc (-1) 1)
  · intro t _ u hu v hv
    have hdiff : -(y t) * u - -(y t) * v = -(y t) * (u - v) := by ring
    rw [hdiff, abs_mul, abs_neg, hy_abs t, one_mul, abs_le]
    exact ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
  · intro t _ x _
    simp
  · intro t _ x _
    refine ⟨?_, ?_⟩
    · rw [mem_hilbertSubdiff_iff]
      intro z
      simp only [RCLike.inner_apply, conj_trivial]
      linarith
    · rw [Real.norm_eq_abs, abs_neg, hy_abs t]
  · intro t _ k x _
    refine ⟨0, ?_, by norm_num⟩
    rw [mem_hilbertSubdiff_iff]
    intro z
    simp
  · intro t _
    rcases hy_pm t with ht | ht
    · refine ⟨by rw [ht]; exact ⟨by norm_num, by norm_num⟩, fun _ ↦ by simp, ?_⟩
      intro x hx
      have hxX : -1 ≤ x ∧ x ≤ 1 := hx.1
      change -(y t) * y t ≤ -(y t) * x
      rw [ht]
      linarith [hxX.2]
    · refine ⟨by rw [ht]; exact ⟨by norm_num, by norm_num⟩, fun _ ↦ by simp, ?_⟩
      intro x hx
      have hxX : -1 ≤ x ∧ x ≤ 1 := hx.1
      change -(y t) * y t ≤ -(y t) * x
      rw [ht]
      linarith [hxX.1]

/-- **Expert-index sharpness counterexample**: on the genuine compact convex domain
`X = [-1, 1] ⊆ ℝ` (`d = 2`) with convex linear objectives `f t x = -(y t) * x`, subgradient
`subgrad t _ = -(y t)` (`‖subgrad t x‖ ≤ 1`), zero constraints `g t _ _ = 0` (`F = 2`, `G = 2`),
`κ = 1 / 4`, `c = 1 / 2`, `T = 64`, and globally optimal feasible alternating comparator
`y t = if t % 2 = 0 then 1 else -1` (`pathLength y 64 = 126`), the ensemble size is
`vqbNumExperts (1 / 4) 64 = 2`, whereas replacing `κ` by `1 / 2` selects
`⌊(1 / 2) * log₂(1 + P_x / d)⌋ = 3 ≥ 2` and violates `2 ^ 3 ≤ (1 + 126 / 2) ^ (1 / 4)`. -/
theorem erratum_reg9_index_out_of_range :
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1
    let y : ℕ → ℝ := fun t ↦ if t % 2 = 0 then 1 else -1
    let f : ℕ → ℝ → ℝ := fun t x ↦ -(y t) * x
    let subgrad : ℕ → ℝ → ℝ := fun t _ ↦ -(y t)
    let g : ℕ → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ 0
    IsClosed X ∧ X.Nonempty ∧ Convex ℝ X ∧
      (∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ (2 : ℝ)) ∧
      (∀ t < 64, ConvexOn ℝ X (f t)) ∧
      (∀ t < 64, ∀ k : Fin 1, ConvexOn ℝ X (fun x ↦ g t x k)) ∧
      (∀ t < 64, ∀ u ∈ X, ∀ v ∈ X, |f t u - f t v| ≤ (2 : ℝ)) ∧
      (∀ t < 64, ∀ x ∈ X, ‖g t x‖ ≤ (2 : ℝ)) ∧
      (∀ t < 64, ∀ x ∈ X, subgrad t x ∈ hilbertSubdiff (f t) x ∧ ‖subgrad t x‖ ≤ (1 : ℝ)) ∧
      (∀ t < 64, ∀ k : Fin 1, ∀ x ∈ X,
        ∃ p ∈ hilbertSubdiff (fun z ↦ g t z k) x, ‖p‖ ≤ (2 : ℝ)) ∧
      (∀ t < 64, y t ∈ X ∧ (∀ k : Fin 1, g t (y t) k ≤ 0) ∧
        IsMinOn (f t) {x ∈ X | ∀ k : Fin 1, g t x k ≤ 0} (y t)) ∧
      pathLength y 64 = 126 ∧
      vqbNumExperts (1 / 4 : ℝ) 64 = 2 ∧
      vqbNumExperts (1 / 4 : ℝ) 64 ≤
        Nat.floor ((1 / 2 : ℝ) * Real.logb 2 (1 + pathLength y 64 / 2)) ∧
      (1 + pathLength y 64 / 2 : ℝ) ^ (1 / 4 : ℝ) <
        (2 : ℝ) ^ Nat.floor ((1 / 2 : ℝ) * Real.logb 2 (1 + pathLength y 64 / 2)) := by
  let y : ℕ → ℝ := fun t ↦ if t % 2 = 0 then 1 else -1
  have hy_pm : ∀ t, y t = 1 ∨ y t = -1 := fun t ↦ by
    dsimp only [y]; split_ifs <;> simp
  obtain ⟨hXc, hXne, hXcv, hdiam, hf_cv, hg_cv, hf_bd, hg_bd, hsub_f, hsub_g, hy_opt⟩ :=
    unitSign_linear_assumptions hy_pm
  have hpath : pathLength y 64 = 126 := by
    rw [pathLength_def]
    have hstep : ∀ t : ℕ, ‖y (t + 1) - y t‖ = 2 := fun t ↦ by
      dsimp only [y]
      rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
      · have h0 : 2 * k % 2 = 0 := by omega
        simp [h0, Real.norm_eq_abs]; norm_num
      · have h1 : (2 * k + 1 + 1) % 2 = 0 := by omega
        simp [h1, Real.norm_eq_abs]; norm_num
    simp [hstep]
    norm_num
  have ⟨hM, hidx⟩ := exists_targetExpertIndex_ge_vqbNumExperts_of_half
  have hfl : Nat.floor ((1 / 2 : ℝ) * Real.logb 2 (1 + pathLength y 64 / 2)) = 3 := by
    rw [hpath]
    have hlog64 : Real.logb 2 (64 : ℝ) = 6 := by
      have h64 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
      rw [h64, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
      norm_num
    rw [show (1 : ℝ) + 126 / 2 = 64 by norm_num, hlog64]
    norm_num
  have hlt : (1 + pathLength y 64 / 2 : ℝ) ^ (1 / 4 : ℝ) <
      (2 : ℝ) ^ Nat.floor ((1 / 2 : ℝ) * Real.logb 2 (1 + pathLength y 64 / 2)) := by
    rw [hfl, hpath]
    have h64 : (1 + (126 : ℝ) / 2) ^ (1 / 4 : ℝ) < (2 : ℝ) ^ (3 : ℕ) := by
      rw [show (1 : ℝ) + 126 / 2 = (2 : ℝ) ^ (6 : ℝ) by norm_num,
        ← Real.rpow_mul zero_le_two]
      have h1 : (2 : ℝ) ^ (6 * (1 / 4 : ℝ)) < (2 : ℝ) ^ (3 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      simpa [Real.rpow_natCast] using h1
    simpa [one_div] using h64
  refine ⟨hXc, hXne, hXcv, hdiam, hf_cv, hg_cv, hf_bd, hg_bd, hsub_f, hsub_g, hy_opt,
    hpath, hM, ?_, hlt⟩
  rw [hpath]
  exact hidx

/-- **Repaired expert-index bound**: using exponent `κ` places
`i₀ = ⌊κ log₂(1 + P_x / d)⌋` strictly below `vqbNumExperts κ T` and establishes
`2 ^ i₀ ≤ (1 + P_x / d) ^ κ ≤ 2 ^ (i₀ + 1)`. -/
theorem repaired_reg9_index_in_range {E : Type*} [NormedAddCommGroup E] {X : Set E}
    {d κ : ℝ} (hd : 0 < d) (hκ : 0 ≤ κ) (hdiam : ∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d)
    {y : ℕ → E} {T : ℕ} (hy : ∀ t < T, y t ∈ X) :
    let i₀ := Nat.floor (κ * Real.logb 2 (1 + pathLength y T / d))
    i₀ < vqbNumExperts κ T ∧
      (2 : ℝ) ^ i₀ ≤ (1 + pathLength y T / d) ^ κ ∧
      (1 + pathLength y T / d) ^ κ ≤ (2 : ℝ) ^ (i₀ + 1) := by
  have hpx0 := pathLength_nonneg y T
  have hpxT := pathLength_le_mul_diam hd.le hdiam hy
  exact ⟨targetExpertIndex_lt_vqbNumExperts hκ hd hpx0 hpxT,
    two_pow_targetExpertIndex_le hκ hd hpx0,
    rpow_le_two_pow_targetExpertIndex_succ hd hpx0⟩

private lemma vqbNumExperts_half_64 : vqbNumExperts (1 / 2 : ℝ) 64 = 4 := by
  have hlog65_lt : Real.logb 2 (65 : ℝ) < 8 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : Real.log (65 : ℝ) < Real.log ((2 : ℝ) ^ (8 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have h2 : Real.log ((2 : ℝ) ^ (8 : ℕ)) = 8 * Real.log 2 := by rw [Real.log_pow]; norm_num
    rw [Real.logb, div_lt_iff₀ hlog2]; linarith
  have hlog65_gt : 6 ≤ Real.logb 2 (65 : ℝ) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : Real.log ((2 : ℝ) ^ (6 : ℕ)) ≤ Real.log (65 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    have h2 : Real.log ((2 : ℝ) ^ (6 : ℕ)) = 6 * Real.log 2 := by rw [Real.log_pow]; norm_num
    rw [Real.logb, le_div_iff₀ hlog2]; linarith
  have hnn : 0 ≤ (1 / 2 : ℝ) * Real.logb 2 (65 : ℝ) :=
    mul_nonneg (by norm_num) (Real.logb_nonneg one_lt_two (by norm_num))
  have hfl : Nat.floor ((1 / 2 : ℝ) * Real.logb 2 (65 : ℝ)) = 3 := by
    rw [Nat.floor_eq_iff hnn]
    norm_num
    constructor <;> linarith
  rw [vqbNumExperts_def]
  norm_num [hfl]

/-- **Prior-logarithm sharpness counterexample**: omitting `+ 2` inside
`ln(⌊κ log₂(1 + P_x / d)⌋)` fails on the bounded convex domain `X = [-1, 1] ⊆ ℝ` (`d = 2`),
`κ = 1 / 2`, `T = 64` (`M = 4`), under convex objectives (`f₀ t x = x ^ 2`, `f₁ t x = -(y₁ t) * x`)
and zero constraints (`g t _ _ = 0`) satisfying bounded subgradients (`≤ 2`) and oscillation
(`≤ 2`): for the globally optimal stationary comparator `y₀ ≡ 0` (`P_x = 0`), the floor argument
vanishes (`⌊(1 / 2) log₂(1)⌋ = 0`, outside the domain `(0, ∞)` of `ln`) while
`ln(1 / ρ_{0, 0}) > 0`; for the globally optimal non-stationary comparator `y₁` (`P_x = 14`), the
floor argument is strictly positive (`⌊(1 / 2) log₂(1 + 14 / 2)⌋ = 1`), yet
`2 * ln(1) = 0 < ln(24 / 5) = ln(1 / ρ_{1, 0})`. -/
theorem erratum_reg13_missing_add_two :
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1
    let y₀ : ℕ → ℝ := fun _ ↦ 0
    let y₁ : ℕ → ℝ := fun t ↦ if t < 7 ∧ t % 2 = 0 then -1 else 1
    let f₀ : ℕ → ℝ → ℝ := fun _ x ↦ x ^ 2
    let subgrad₀ : ℕ → ℝ → ℝ := fun _ x ↦ 2 * x
    let f₁ : ℕ → ℝ → ℝ := fun t x ↦ -(y₁ t) * x
    let subgrad₁ : ℕ → ℝ → ℝ := fun t _ ↦ -(y₁ t)
    let g : ℕ → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ 0
    let hM : 0 < vqbNumExperts (1 / 2 : ℝ) 64 := vqbNumExperts_pos (1 / 2 : ℝ) 64
    IsClosed X ∧ X.Nonempty ∧ Convex ℝ X ∧
      (∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ (2 : ℝ)) ∧
      (∀ t < 64, ConvexOn ℝ X (f₀ t)) ∧
      (∀ t < 64, ∀ u ∈ X, ∀ v ∈ X, |f₀ t u - f₀ t v| ≤ (2 : ℝ)) ∧
      (∀ t < 64, ∀ x ∈ X, subgrad₀ t x ∈ hilbertSubdiff (f₀ t) x ∧ ‖subgrad₀ t x‖ ≤ (2 : ℝ)) ∧
      (∀ t < 64, ConvexOn ℝ X (f₁ t)) ∧
      (∀ t < 64, ∀ u ∈ X, ∀ v ∈ X, |f₁ t u - f₁ t v| ≤ (2 : ℝ)) ∧
      (∀ t < 64, ∀ x ∈ X, subgrad₁ t x ∈ hilbertSubdiff (f₁ t) x ∧ ‖subgrad₁ t x‖ ≤ (1 : ℝ)) ∧
      (∀ t < 64, ∀ k : Fin 1, ConvexOn ℝ X (fun x ↦ g t x k)) ∧
      (∀ t < 64, ∀ x ∈ X, ‖g t x‖ ≤ (2 : ℝ)) ∧
      (∀ t < 64, ∀ k : Fin 1, ∀ x ∈ X,
        ∃ p ∈ hilbertSubdiff (fun z ↦ g t z k) x, ‖p‖ ≤ (2 : ℝ)) ∧
      (∀ t < 64, y₀ t ∈ X ∧ (∀ k : Fin 1, g t (y₀ t) k ≤ 0) ∧
        IsMinOn (f₀ t) {x ∈ X | ∀ k : Fin 1, g t x k ≤ 0} (y₀ t)) ∧
      (∀ t < 64, y₁ t ∈ X ∧ (∀ k : Fin 1, g t (y₁ t) k ≤ 0) ∧
        IsMinOn (f₁ t) {x ∈ X | ∀ k : Fin 1, g t x k ≤ 0} (y₁ t)) ∧
      pathLength y₀ 64 = 0 ∧ pathLength y₁ 64 = 14 ∧
      Nat.floor ((1 / 2 : ℝ) * Real.logb 2 (1 + pathLength y₀ 64 / 2)) = 0 ∧
      0 < Real.log (1 / (telescopingPriorPMF (vqbNumExperts (1 / 2 : ℝ) 64) hM
        ⟨0, vqbNumExperts_pos _ _⟩).toReal) ∧
      0 < Nat.floor ((1 / 2 : ℝ) * Real.logb 2 (1 + pathLength y₁ 64 / 2)) ∧
      2 * Real.log (Nat.floor ((1 / 2 : ℝ) * Real.logb 2 (1 + pathLength y₁ 64 / 2)) : ℝ) <
        Real.log (1 / (telescopingPriorPMF (vqbNumExperts (1 / 2 : ℝ) 64) hM
          ⟨1, by rw [vqbNumExperts_half_64]; norm_num⟩).toReal) := by
  let X : Set ℝ := Set.Icc (-1 : ℝ) 1
  let y₀ : ℕ → ℝ := fun _ ↦ 0
  let y₁ : ℕ → ℝ := fun t ↦ if t < 7 ∧ t % 2 = 0 then -1 else 1
  let f₀ : ℕ → ℝ → ℝ := fun _ x ↦ x ^ 2
  let subgrad₀ : ℕ → ℝ → ℝ := fun _ x ↦ 2 * x
  let g : ℕ → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ 0
  have hy1_pm : ∀ t, y₁ t = 1 ∨ y₁ t = -1 := fun t ↦ by
    dsimp only [y₁]; split_ifs <;> simp
  obtain ⟨hXc, hXne, hXcv, hdiam, hf1_cv, hg_cv, hf1_bd, hg_bd, hsub_f1, hsub_g, hy1_opt⟩ :=
    unitSign_linear_assumptions hy1_pm
  have hf0_cv : ∀ t < 64, ConvexOn ℝ X (f₀ t) := by
    refine fun _ _ ↦ ⟨convex_Icc (-1) 1, fun u _ v _ a b ha hb hab ↦ ?_⟩
    dsimp only [f₀]
    simp only [smul_eq_mul]
    have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
      calc
        a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
            = (a - a ^ 2) * u ^ 2 + (b - b ^ 2) * v ^ 2 - 2 * a * b * u * v := by ring
        _ = (a * (a + b) - a ^ 2) * u ^ 2 + (b * (a + b) - b ^ 2) * v ^ 2 -
              2 * a * b * u * v := by rw [hab, mul_one, mul_one]
        _ = a * b * (u - v) ^ 2 := by ring
    have hnn : 0 ≤ a * b * (u - v) ^ 2 := by positivity
    linarith
  have hf0_bd : ∀ t < 64, ∀ u ∈ X, ∀ v ∈ X, |f₀ t u - f₀ t v| ≤ (2 : ℝ) := by
    intro _ _ u hu v hv
    dsimp only [f₀]
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
    rw [abs_le]
    exact ⟨by nlinarith [sq_nonneg u, sq_nonneg v], by nlinarith [sq_nonneg u, sq_nonneg v]⟩
  have hsub_f0 : ∀ t < 64, ∀ x ∈ X,
      subgrad₀ t x ∈ hilbertSubdiff (f₀ t) x ∧ ‖subgrad₀ t x‖ ≤ (2 : ℝ) := by
    intro _ _ x hx
    refine ⟨?_, ?_⟩
    · rw [mem_hilbertSubdiff_iff]
      intro z
      dsimp only [f₀, subgrad₀]
      simp only [RCLike.inner_apply, conj_trivial]
      linarith [sq_nonneg (z - x)]
    · rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy0_opt : ∀ t < 64, y₀ t ∈ X ∧ (∀ k : Fin 1, g t (y₀ t) k ≤ 0) ∧
      IsMinOn (f₀ t) {x ∈ X | ∀ k : Fin 1, g t x k ≤ 0} (y₀ t) := by
    intro t _
    refine ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ by dsimp only [g]; simp, ?_⟩
    intro x _
    change (0 : ℝ) ^ 2 ≤ x ^ 2
    simpa using sq_nonneg x
  have hM_eq := vqbNumExperts_half_64
  have hpath0 : pathLength y₀ 64 = 0 := by simp [pathLength_def, y₀]
  have hpath1 : pathLength y₁ 64 = 14 := by
    rw [pathLength_def, show (64 - 1 : ℕ) = 63 by rfl]
    have hsplit : ∑ t ∈ Finset.range 63, ‖y₁ (t + 1) - y₁ t‖ =
        ∑ t ∈ Finset.range 7, ‖y₁ (t + 1) - y₁ t‖ +
          ∑ t ∈ Finset.Ico 7 63, ‖y₁ (t + 1) - y₁ t‖ := by
      have hico := (Finset.sum_Ico_consecutive (fun t ↦ ‖y₁ (t + 1) - y₁ t‖)
        (Nat.zero_le 7) (by norm_num : 7 ≤ 63)).symm
      simpa [Nat.Ico_zero_eq_range] using hico
    have h7 : ∑ t ∈ Finset.range 7, ‖y₁ (t + 1) - y₁ t‖ = 14 := by
      have hterm : ∀ t ∈ Finset.range 7, ‖y₁ (t + 1) - y₁ t‖ = 2 := by
        intro t ht
        have ht7 : t < 7 := Finset.mem_range.mp ht
        interval_cases t <;> simp [y₁, Real.norm_eq_abs] <;> norm_num
      have hconst := Finset.sum_congr rfl hterm
      rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_num
    have htail : ∑ t ∈ Finset.Ico 7 63, ‖y₁ (t + 1) - y₁ t‖ = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have ht7 : 7 ≤ t := (Finset.mem_Ico.mp ht).1
      have h1 : ¬ (t + 1 < 7 ∧ (t + 1) % 2 = 0) := by omega
      have h0 : ¬ (t < 7 ∧ t % 2 = 0) := by omega
      simp [y₁, h1, h0]
    rw [hsplit, h7, htail, add_zero]
  have hlog8 : Real.logb 2 (8 : ℝ) = 3 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  have hfl1 : Nat.floor ((1 / 2 : ℝ) * Real.logb 2 (1 + pathLength y₁ 64 / 2)) = 1 := by
    rw [hpath1, show (1 : ℝ) + 14 / 2 = 8 by norm_num, hlog8]
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hfl0 : Nat.floor ((1 / 2 : ℝ) * Real.logb 2 (1 + pathLength y₀ 64 / 2)) = 0 := by
    rw [hpath0]; norm_num
  have hw0 : 1 / (telescopingPriorPMF (vqbNumExperts (1 / 2 : ℝ) 64)
      (vqbNumExperts_pos _ _) ⟨0, vqbNumExperts_pos _ _⟩).toReal = 8 / 5 := by
    rw [toReal_telescopingPriorPMF_apply, telescopingPriorWeight_def]
    dsimp only
    rw [hM_eq]
    norm_num
  have hw1 : 1 / (telescopingPriorPMF (vqbNumExperts (1 / 2 : ℝ) 64)
      (vqbNumExperts_pos _ _) ⟨1, by rw [vqbNumExperts_half_64]; norm_num⟩).toReal = 24 / 5 := by
    rw [toReal_telescopingPriorPMF_apply, telescopingPriorWeight_def]
    dsimp only
    rw [hM_eq]
    norm_num
  refine ⟨hXc, hXne, hXcv, hdiam, hf0_cv, hf0_bd, hsub_f0, hf1_cv, hf1_bd, hsub_f1,
    hg_cv, hg_bd, hsub_g, hy0_opt, hy1_opt, hpath0, hpath1, hfl0, ?_, by rw [hfl1]; norm_num, ?_⟩
  · rw [hw0]; exact Real.log_pos (by norm_num)
  · rw [hfl1, Nat.cast_one, Real.log_one, mul_zero, hw1]
    exact Real.log_pos (by norm_num)

/-- **Repaired prior-logarithm bound**: restoring `+ 2` inside the logarithm gives the universally
valid bound `ln(1 / ρ_{i₀, 0}) ≤ 2 ln(⌊κ log₂(1 + P_x / d)⌋ + 2)`. -/
theorem repaired_reg13_log_bound {E : Type*} [NormedAddCommGroup E] {X : Set E}
    {d κ : ℝ} (hd : 0 < d) (hκ : 0 ≤ κ) (hdiam : ∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d)
    {y : ℕ → E} {T : ℕ} (hy : ∀ t < T, y t ∈ X) :
    let M := vqbNumExperts κ T
    let hM := vqbNumExperts_pos κ T
    let i₀ : Fin M := ⟨Nat.floor (κ * Real.logb 2 (1 + pathLength y T / d)),
      targetExpertIndex_lt_vqbNumExperts hκ hd (pathLength_nonneg y T)
        (pathLength_le_mul_diam hd.le hdiam hy)⟩
    Real.log (1 / (telescopingPriorPMF M hM i₀).toReal) ≤
      2 * Real.log ((Nat.floor (κ * Real.logb 2 (1 + pathLength y T / d)) : ℝ) + 2) := by
  exact log_inv_toReal_telescopingPriorPMF_le (vqbNumExperts_pos κ T) _

end AppendixBErrata

end Papers.arxiv_2407_21698
