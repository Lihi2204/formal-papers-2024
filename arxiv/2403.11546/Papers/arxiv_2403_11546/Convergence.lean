module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Göß, Alexander Martin, Sebastian
   Pokutta, Kartikey Sharma, "Norm-induced Cuts: Outer Approximation for Lipschitzian Constraint
   Functions", arXiv:2403.11546, https://arxiv.org/abs/2403.11546, DOI:
   https://doi.org/10.1007/s10898-025-01563-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11546.Preliminaries

import Mathlib.Analysis.Normed.Ring.Int

/-!
# Convergence and Optimality of the Norm-Induced Cut Method

This module formalizes Section 3 (`convergence.tex:1-333`) of
*Norm-induced Cuts: Outer Approximation for Lipschitzian Constraint Functions* (`arXiv:2403.11546`),
establishing cut-off and outer-approximation properties of the relaxed feasible sets `Q_k`, global
feasibility convergence, point-dependent and `Q_k`-relative Lipschitz extensions, global optimality
convergence, multi-component and product-subspace cut variants, local optimality preservation upon
finite return, and mixed-integer / pure-integer specializations.

## Main declarations

- **Cut-off and outer approximation**: `notMem_relaxedSet_succ_of_not_le_zero`,
  `ne_of_mem_relaxedSet_of_lt`, `injective_of_mem_relaxedSet_of_not_le_zero`,
  `feasibleSet_subset_relaxedSet`, `feasibleSet_subset_relaxedSet_of_forall_mem`,
  `feasibleSet_eq_empty_of_relaxedSet_eq_empty`, `feasibleSet_eq_empty_of_nicRun_infeasible`,
  `le_of_isMinOn_relaxedSet`.
- **Feasibility convergence**: `subseq_and_clusterPt_feasible_of_mem_relaxedSet`,
  `infinite_nic_subseq_and_clusterPt_feasible`, `nic_feasibility`.
- **Point-dependent and `Q_k`-relative Lipschitz constants**: `pointDepRelaxedSet`,
  `notMem_pointDepRelaxedSet_succ`, `feasibleSet_subset_pointDepRelaxedSet`,
  `feasibleSet_subset_pointDepRelaxedSet_of_mem`, `pointDepRelaxedSet_subset_relaxedSet`,
  `pointDep_infinite_clusterPt_feasible`.
- **Global optimality convergence**: `infinite_nic_subseq_and_clusterPt_isMinOn`,
  `nic_global_optimality`, `nic_global_optimality_globalMinOracle`.
- **Multi-component and product-subspace cuts**: `multiComponentFeasibleSet`,
  `maxComponentCutRadius`, `multiComponentRelaxedSet`, `notMem_multiComponentRelaxedSet_succ`,
  `multiComponentFeasibleSet_subset_multiComponentRelaxedSet`,
  `multiComponent_subseq_and_clusterPt_isMinOn`, `norm_sup_zero_fst_le_prodLp`,
  `norm_sup_zero_snd_le_prodLp`, `lipschitz_fst_and_snd_of_prodLp_lipschitz`,
  `norm_sup_zero_fst_le_prod`, `lipschitz_fst_of_prod_lipschitz`,
  `notMem_feasibleSet_prod_fst_of_not_le_zero`, `cutRadius_le_norm_fst_sub_of_mem_feasibleSet`.
- **Local optimality and integer specializations**:
  `isLocalMinOn_feasibleSet_of_nicRun_returned`, `nic_local_optimality`,
  `nic_local_optimality_of_oracle`, `nic_local_optimality_of_isCompact`,
  `nic_global_optimality_mixedInteger`, `nic_global_optimality_integer`.

## Source correspondence

- Lemma 3.2 (`convergence.tex:31-44`): `notMem_relaxedSet_succ_of_not_le_zero`,
  `ne_of_mem_relaxedSet_of_lt`, `injective_of_mem_relaxedSet_of_not_le_zero`.
- Lemma 3.3 (`convergence.tex:46-87`): `feasibleSet_subset_relaxedSet`,
  `feasibleSet_subset_relaxedSet_of_forall_mem`, `feasibleSet_eq_empty_of_relaxedSet_eq_empty`,
  `feasibleSet_eq_empty_of_nicRun_infeasible`, `le_of_isMinOn_relaxedSet`.
- Theorem 3.4 (`convergence.tex:90-140`):
  `subseq_and_clusterPt_feasible_of_mem_relaxedSet`, `infinite_nic_subseq_and_clusterPt_feasible`,
  `nic_feasibility`.
- Remark 3.5, Eq. (4) (`convergence.tex:149-168`):
  `pointDepRelaxedSet`, `pointDepRelaxedSet_def`, `mem_pointDepRelaxedSet_iff`,
  `pointDepRelaxedSet_zero`, `pointDepRelaxedSet_succ`, `pointDepRelaxedSet_subset`,
  `antitone_pointDepRelaxedSet`, `notMem_pointDepRelaxedSet_succ`,
  `feasibleSet_subset_pointDepRelaxedSet`, `feasibleSet_subset_pointDepRelaxedSet_of_mem`,
  `pointDepRelaxedSet_subset_relaxedSet`, `pointDep_infinite_clusterPt_feasible`.
- Theorem 3.6 (`convergence.tex:177-225`): `infinite_nic_subseq_and_clusterPt_isMinOn`,
  `nic_global_optimality`, `nic_global_optimality_globalMinOracle`.
- Remark 3.7, Problem `(P_R)` (`convergence.tex:233-278`):
  `multiComponentFeasibleSet`, `multiComponentFeasibleSet_def`,
  `mem_multiComponentFeasibleSet_iff`, `multiComponentFeasibleSet_subset`,
  `maxComponentCutRadius`, `maxComponentCutRadius_def`, `maxComponentCutRadius_nonneg`,
  `le_maxComponentCutRadius`, `maxComponentCutRadius_le_iff`, `maxComponentCutRadius_pos_iff`,
  `maxComponentCutRadius_eq_zero_iff`, `continuousOn_maxComponentCutRadius`,
  `multiComponentRelaxedSet`, `multiComponentRelaxedSet_def`, `mem_multiComponentRelaxedSet_iff`,
  `multiComponentRelaxedSet_zero`, `multiComponentRelaxedSet_succ`,
  `multiComponentRelaxedSet_subset`, `antitone_multiComponentRelaxedSet`,
  `isCompact_multiComponentRelaxedSet`, `notMem_multiComponentRelaxedSet_succ`,
  `multiComponentFeasibleSet_subset_multiComponentRelaxedSet`,
  `multiComponent_subseq_and_clusterPt_isMinOn`, `norm_sup_zero_fst_le_prodLp`,
  `norm_sup_zero_snd_le_prodLp`, `lipschitz_fst_and_snd_of_prodLp_lipschitz`,
  `norm_sup_zero_fst_le_prod`, `lipschitz_fst_of_prod_lipschitz`.
- Remark 3.8 (`convergence.tex:280-291`):
  `notMem_feasibleSet_prod_fst_of_not_le_zero`, `cutRadius_le_norm_fst_sub_of_mem_feasibleSet`.
- Theorem 3.9 (`convergence.tex:297-324`):
  `isLocalMinOn_feasibleSet_of_nicRun_returned`, `nic_local_optimality`,
  `nic_local_optimality_of_oracle`, `nic_local_optimality_of_isCompact`.
- Remark 3.10 (`convergence.tex:329-333`):
  `nic_global_optimality_mixedInteger`, `nic_global_optimality_integer`.

## Formalization notes

None.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2403_11546

/-! ### 1. Cut-Off and Outer-Approximation Lemmas -/

section CutOff

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [Lattice Y]

/-- If `0 < L` and `¬ r (x k) ≤ 0`, then `x k ∉ relaxedSet Ω L r x (k + 1)`. -/
theorem notMem_relaxedSet_succ_of_not_le_zero {Ω : Set X} {L : ℝ} {r : X → Y}
    {x : ℕ → X} {k : ℕ} (hL : 0 < L) (hx : ¬ r (x k) ≤ 0) :
    x k ∉ relaxedSet Ω L r x (k + 1) := by
  rw [relaxedSet_succ_eq_sep, Set.mem_sep_iff, not_and]
  exact fun _ ↦ not_isNormInducedCut_self hL hx

/-- If `0 < L`, `i < j`, `¬ r (x i) ≤ 0`, and `x j ∈ relaxedSet Ω L r x j`, then `x i ≠ x j`. -/
theorem ne_of_mem_relaxedSet_of_lt {Ω : Set X} {L : ℝ} {r : X → Y} {x : ℕ → X} {i j : ℕ}
    (hL : 0 < L) (hij : i < j) (hxi : ¬ r (x i) ≤ 0) (hxj : x j ∈ relaxedSet Ω L r x j) :
    x i ≠ x j := fun heq ↦
  notMem_relaxedSet_succ_of_not_le_zero hL hxi
    (heq.symm ▸ antitone_relaxedSet Ω L r x (Nat.succ_le_of_lt hij) hxj)

/-- An infinite infeasible sequence satisfying `x k ∈ relaxedSet Ω L r x k` (`0 < L`) is injective.
-/
theorem injective_of_mem_relaxedSet_of_not_le_zero {Ω : Set X} {L : ℝ} {r : X → Y} {x : ℕ → X}
    (hL : 0 < L) (hx_mem : ∀ k, x k ∈ relaxedSet Ω L r x k) (hx_infeas : ∀ k, ¬ r (x k) ≤ 0) :
    Function.Injective x := fun i j hij ↦ by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (ne_of_mem_relaxedSet_of_lt hL hlt (hx_infeas i) (hx_mem j))
  · rfl
  · exact absurd hij.symm (ne_of_mem_relaxedSet_of_lt hL hgt (hx_infeas j) (hx_mem i))

end CutOff

section OuterApproximation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [HasSolidNorm Y]

/-- Outer approximation: if `0 < L`, `r` is `L`-Lipschitz on `Ω`, and `x i ∈ Ω` for `i < k`, then
`feasibleSet Ω r ⊆ relaxedSet Ω L r x k`. -/
theorem feasibleSet_subset_relaxedSet {Ω : Set X} {L : ℝ} {r : X → Y} {x : ℕ → X} {k : ℕ}
    (hL : 0 < L) (hr : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖) (hx : ∀ i < k, x i ∈ Ω) :
    feasibleSet Ω r ⊆ relaxedSet Ω L r x k := fun z hz ↦ by
  rw [mem_feasibleSet_iff] at hz; rw [mem_relaxedSet_iff]
  exact ⟨hz.1, fun i hi ↦ isNormInducedCut_of_lipschitz hL hz.2 (hr z hz.1 (x i) (hx i hi))⟩

/-- Uniform-membership specialization of `feasibleSet_subset_relaxedSet` when `∀ i, x i ∈ Ω`. -/
theorem feasibleSet_subset_relaxedSet_of_forall_mem {Ω : Set X} {L : ℝ} {r : X → Y} {x : ℕ → X}
    (hL : 0 < L) (hr : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖) (hx : ∀ i, x i ∈ Ω) (k : ℕ) :
    feasibleSet Ω r ⊆ relaxedSet Ω L r x k :=
  feasibleSet_subset_relaxedSet hL hr fun i _ ↦ hx i

/-- If `relaxedSet Ω L r x k = ∅` for `x i ∈ Ω` (`i < k`) and `L`-Lipschitz `r` (`0 < L`), then
`feasibleSet Ω r = ∅`. -/
theorem feasibleSet_eq_empty_of_relaxedSet_eq_empty {Ω : Set X} {L : ℝ} {r : X → Y} {x : ℕ → X}
    {k : ℕ} (hL : 0 < L) (hr : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hx : ∀ i < k, x i ∈ Ω) (hemp : relaxedSet Ω L r x k = ∅) : feasibleSet Ω r = ∅ :=
  Set.eq_empty_of_subset (feasibleSet_subset_relaxedSet hL hr hx) hemp

/-- Soundness of `.infeasible k` in Method NIC: `nicRun Ω L r solve = .infeasible k` implies
`feasibleSet Ω r = ∅`. -/
theorem feasibleSet_eq_empty_of_nicRun_infeasible {Ω : Set X} {L : ℝ} {r : X → Y}
    {solve : Set X → X} {k : ℕ} (hL : 0 < L) (hr : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hsolve : ∀ S ⊆ Ω, S.Nonempty → solve S ∈ S) (hrun : nicRun Ω L r solve = .infeasible k) :
    feasibleSet Ω r = ∅ := by
  obtain ⟨hemp, hprior⟩ := nicRun_eq_infeasible_iff.mp hrun
  refine feasibleSet_eq_empty_of_relaxedSet_eq_empty hL hr (fun i hi ↦ ?_) hemp
  have hmem : nicSeq Ω L r solve i ∈ relaxedSet Ω L r (nicSeq Ω L r solve) i := by
    rw [nicSeq_apply]; exact hsolve _ (relaxedSet_subset Ω L r _ i) (hprior i hi).1
  exact relaxedSet_subset Ω L r _ i hmem

/-- Relaxation lower bound: if `x k` minimizes `f` on `relaxedSet Ω L r x k` (`x i ∈ Ω` for
`i < k`), then `f (x k) ≤ f z` for all `z ∈ feasibleSet Ω r`. -/
theorem le_of_isMinOn_relaxedSet {Ω : Set X} {L : ℝ} {r : X → Y} {f : X → ℝ} {x : ℕ → X} {k : ℕ}
    {z : X} (hL : 0 < L) (hr : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hx : ∀ i < k, x i ∈ Ω) (hmin : IsMinOn f (relaxedSet Ω L r x k) (x k))
    (hz : z ∈ feasibleSet Ω r) : f (x k) ≤ f z :=
  hmin (feasibleSet_subset_relaxedSet hL hr hx hz)

end OuterApproximation

/-! ### 2. Feasibility Convergence of Method NIC -/

section FeasibilityConvergence

private lemma lipschitz_continuousOn {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {Ω : Set X} {L : ℝ} {r : X → Y} (hL : 0 ≤ L)
    (hr : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖) : ContinuousOn r Ω :=
  (lipschitzOnWith_iff_norm_sub_le.mpr fun u hu v hv ↦ by
    rw [Real.coe_toNNReal L hL]; exact hr u hu v hv).continuousOn

private lemma tendsto_subseq_not_pos_of_cut {X : Type*} [NormedAddCommGroup X]
    {Ω : Set X} {ρ : X → ℝ} {x : ℕ → X} {φ : ℕ → ℕ} {xStar : X}
    (hΩ : IsCompact Ω) (hρ : ContinuousOn ρ Ω) (hxΩ : ∀ k, x k ∈ Ω)
    (hcut : ∀ k, ∀ i < k, ρ (x i) ≤ ‖x k - x i‖) (hφ : StrictMono φ)
    (htend : Tendsto (x ∘ φ) atTop (𝓝 xStar)) : xStar ∈ Ω ∧ ¬ 0 < ρ xStar := by
  have hxStarΩ := hΩ.isClosed.mem_of_tendsto htend (Eventually.of_forall fun n ↦ hxΩ (φ n))
  refine ⟨hxStarΩ, fun hpos ↦ ?_⟩
  have hρ_tend : Tendsto (fun n ↦ ρ (x (φ n))) atTop (𝓝 (ρ xStar)) :=
    (hρ xStar hxStarΩ).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (x ∘ φ) htend (Eventually.of_forall fun n ↦ hxΩ (φ n)))
  have hev := (hρ_tend.eventually (lt_mem_nhds (half_lt_self hpos))).and
    (htend.eventually (Metric.ball_mem_nhds xStar (ε := ρ xStar / 4) (by linarith)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hj₁ := hN N le_rfl; have hj₂ := hN (N + 1) (Nat.le_succ N)
  have hstep := hcut (φ (N + 1)) (φ N) (hφ (Nat.lt_succ_self N))
  have hb₁ : dist (x (φ N)) xStar < ρ xStar / 4 := Metric.mem_ball.mp hj₁.2
  have hb₂ : dist (x (φ (N + 1))) xStar < ρ xStar / 4 := Metric.mem_ball.mp hj₂.2
  have hdist : ‖x (φ (N + 1)) - x (φ N)‖ < ρ xStar / 2 := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right (x (φ (N + 1))) (x (φ N)) xStar]
  linarith

private lemma nicSeq_mem_relaxedSet_of_isCompact {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [Lattice Y] {Ω : Set X} {L : ℝ} {r : X → Y} {solve : Set X → X}
    (hΩ : IsCompact Ω) (hsolve : ∀ S ⊆ Ω, IsCompact S → S.Nonempty → solve S ∈ S) {k : ℕ}
    (hne : (relaxedSet Ω L r (nicSeq Ω L r solve) k).Nonempty) :
    nicSeq Ω L r solve k ∈ relaxedSet Ω L r (nicSeq Ω L r solve) k := by
  rw [nicSeq_apply]
  exact hsolve _ (relaxedSet_subset Ω L r _ k) (isCompact_relaxedSet L r _ k hΩ) hne

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [HasSolidNorm Y]

/-- Every sequence `x` in compact `Ω` satisfying `x k ∈ relaxedSet Ω L r x k` (`0 < L`, `r`
`L`-Lipschitz) has a convergent subsequence and cluster point, all lying in `feasibleSet Ω r`. -/
theorem subseq_and_clusterPt_feasible_of_mem_relaxedSet {Ω : Set X} {L : ℝ} {r : X → Y} {x : ℕ → X}
    (hΩ : IsCompact Ω) (hL : 0 < L) (hr : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hx_mem : ∀ k, x k ∈ relaxedSet Ω L r x k) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xStar, Tendsto (x ∘ φ) atTop (𝓝 xStar)) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ → ∀ xStar,
        Tendsto (x ∘ φ) atTop (𝓝 xStar) → xStar ∈ feasibleSet Ω r) ∧
      (∃ xStar, MapClusterPt xStar atTop x) ∧
      (∀ xStar, MapClusterPt xStar atTop x → xStar ∈ feasibleSet Ω r) := by
  have hxΩ : ∀ k, x k ∈ Ω := fun k ↦ relaxedSet_subset Ω L r x k (hx_mem k)
  obtain ⟨a, -, ha_cl⟩ := hΩ (show Tendsto x atTop (𝓟 Ω) from
    tendsto_principal.mpr (Eventually.of_forall hxΩ))
  obtain ⟨φ₀, hφ₀, htend₀⟩ := MapClusterPt.tendsto_subseq ha_cl
  have hsub_feas : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ xStar,
      Tendsto (x ∘ φ) atTop (𝓝 xStar) → xStar ∈ feasibleSet Ω r := fun φ hφ xStar htend ↦ by
    have hρ := continuousOn_cutRadius L (lipschitz_continuousOn hL.le hr)
    have hcut : ∀ k, ∀ i < k, cutRadius L r (x i) ≤ ‖x k - x i‖ := fun k i hi ↦
      isNormInducedCut_iff_cutRadius_le.mp ((mem_relaxedSet_iff.mp (hx_mem k)).2 i hi)
    obtain ⟨hxStarΩ, hnpos⟩ := tendsto_subseq_not_pos_of_cut hΩ hρ hxΩ hcut hφ htend
    rw [cutRadius_pos_iff hL, Classical.not_not] at hnpos
    exact mem_feasibleSet_iff.mpr ⟨hxStarΩ, hnpos⟩
  exact ⟨⟨φ₀, hφ₀, a, htend₀⟩, hsub_feas, ⟨a, ha_cl⟩, fun xStar hcl ↦
    let ⟨φ, hφ, htend⟩ := MapClusterPt.tendsto_subseq hcl; hsub_feas φ hφ xStar htend⟩

/-- Sequential and cluster-point feasibility (plus injectivity) of an infinite infeasible NIC
sequence `x` in compact `Ω`. -/
theorem infinite_nic_subseq_and_clusterPt_feasible {Ω : Set X} {L : ℝ} {r : X → Y} {x : ℕ → X}
    (hΩ : IsCompact Ω) (hL : 0 < L) (hr : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hx_mem : ∀ k, x k ∈ relaxedSet Ω L r x k) (hx_infeas : ∀ k, ¬ r (x k) ≤ 0) :
    Function.Injective x ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xStar, Tendsto (x ∘ φ) atTop (𝓝 xStar)) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ → ∀ xStar,
        Tendsto (x ∘ φ) atTop (𝓝 xStar) → xStar ∈ feasibleSet Ω r) ∧
      (∃ xStar, MapClusterPt xStar atTop x) ∧
      (∀ xStar, MapClusterPt xStar atTop x → xStar ∈ feasibleSet Ω r) :=
  ⟨injective_of_mem_relaxedSet_of_not_le_zero hL hx_mem hx_infeas,
    subseq_and_clusterPt_feasible_of_mem_relaxedSet hΩ hL hr hx_mem⟩

/-- Feasibility convergence of Method NIC: under compact `Ω`, `0 < L`, `L`-Lipschitz `r`, nonempty
`feasibleSet Ω r`, and compact-subset oracle `solve`, Method NIC never declares infeasibility and
either returns a feasible point finitely or generates an infinite sequence whose cluster points and
subsequential limits lie in `feasibleSet Ω r`. -/
theorem nic_feasibility {Ω : Set X} {L : ℝ} {r : X → Y} {solve : Set X → X}
    (hΩ : IsCompact Ω) (hL : 0 < L) (hr : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hQ : (feasibleSet Ω r).Nonempty) (hsolve : ∀ S ⊆ Ω, IsCompact S → S.Nonempty → solve S ∈ S) :
    (∀ k, nicRun Ω L r solve ≠ .infeasible k) ∧
      ((∃ k xStar, nicRun Ω L r solve = .returned k xStar ∧ xStar ∈ feasibleSet Ω r) ∨
        (∃ x, nicRun Ω L r solve = .infinite x ∧
          (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xStar, Tendsto (x ∘ φ) atTop (𝓝 xStar)) ∧
          (∀ φ : ℕ → ℕ, StrictMono φ → ∀ xStar,
            Tendsto (x ∘ φ) atTop (𝓝 xStar) → xStar ∈ feasibleSet Ω r) ∧
          (∃ xStar, MapClusterPt xStar atTop x) ∧
          (∀ xStar, MapClusterPt xStar atTop x → xStar ∈ feasibleSet Ω r))) := by
  have hno_inf : ∀ k, nicRun Ω L r solve ≠ .infeasible k := fun k hrun ↦ by
    obtain ⟨hemp, hprior⟩ := nicRun_eq_infeasible_iff.mp hrun
    have hx := fun i hi ↦
      relaxedSet_subset Ω L r _ i (nicSeq_mem_relaxedSet_of_isCompact hΩ hsolve (hprior i hi).1)
    exact hQ.ne_empty (feasibleSet_eq_empty_of_relaxedSet_eq_empty hL hr hx hemp)
  refine ⟨hno_inf, ?_⟩
  rcases hrun : nicRun Ω L r solve with k | ⟨k, xStar⟩ | x
  · exact False.elim (hno_inf k hrun)
  · obtain ⟨hne, hrk, rfl, -⟩ := nicRun_eq_returned_iff.mp hrun
    have hxΩ := relaxedSet_subset Ω L r _ k (nicSeq_mem_relaxedSet_of_isCompact hΩ hsolve hne)
    exact Or.inl ⟨k, _, rfl, mem_feasibleSet_iff.mpr ⟨hxΩ, hrk⟩⟩
  · obtain ⟨rfl, hall⟩ := nicRun_eq_infinite_iff.mp hrun
    have hx_mem := fun k ↦ nicSeq_mem_relaxedSet_of_isCompact hΩ hsolve (hall k).1
    exact Or.inr ⟨_, rfl, subseq_and_clusterPt_feasible_of_mem_relaxedSet hΩ hL hr hx_mem⟩

end FeasibilityConvergence

/-! ### 3. Point-Dependent and `Q_k`-Relative Lipschitz Constants -/

section PointDependentLipschitz

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [Lattice Y]

/-- The `k`-th relaxed feasible set built from point-dependent Lipschitz constants `Lpt : X → ℝ`
via cuts `cutRadius (Lpt (x i)) r (x i) ≤ ‖z - x i‖` for `i < k`. -/
def pointDepRelaxedSet (Ω : Set X) (Lpt : X → ℝ) (r : X → Y) (x : ℕ → X) (k : ℕ) : Set X :=
  {z ∈ Ω | ∀ i < k, cutRadius (Lpt (x i)) r (x i) ≤ ‖z - x i‖}

/-- Explicit equational unfolding of `pointDepRelaxedSet`. -/
theorem pointDepRelaxedSet_def (Ω : Set X) (Lpt : X → ℝ) (r : X → Y) (x : ℕ → X) (k : ℕ) :
    pointDepRelaxedSet Ω Lpt r x k =
      {z ∈ Ω | ∀ i < k, cutRadius (Lpt (x i)) r (x i) ≤ ‖z - x i‖} := by rfl

@[simp, grind =]
theorem mem_pointDepRelaxedSet_iff {Ω : Set X} {Lpt : X → ℝ} {r : X → Y}
    {x : ℕ → X} {k : ℕ} {z : X} :
    z ∈ pointDepRelaxedSet Ω Lpt r x k ↔
      z ∈ Ω ∧ ∀ i < k, cutRadius (Lpt (x i)) r (x i) ≤ ‖z - x i‖ := by rfl

@[simp, grind =]
theorem pointDepRelaxedSet_zero (Ω : Set X) (Lpt : X → ℝ) (r : X → Y) (x : ℕ → X) :
    pointDepRelaxedSet Ω Lpt r x 0 = Ω := by ext; simp

/-- Recursive step formula for `pointDepRelaxedSet` at `k + 1`. -/
theorem pointDepRelaxedSet_succ (Ω : Set X) (Lpt : X → ℝ) (r : X → Y) (x : ℕ → X) (k : ℕ) :
    pointDepRelaxedSet Ω Lpt r x (k + 1) =
      {z ∈ pointDepRelaxedSet Ω Lpt r x k | cutRadius (Lpt (x k)) r (x k) ≤ ‖z - x k‖} := by
  ext z
  simp only [mem_pointDepRelaxedSet_iff, Nat.lt_succ_iff_lt_or_eq]
  exact ⟨fun ⟨hzΩ, h⟩ ↦ ⟨⟨hzΩ, fun i hi ↦ h i (Or.inl hi)⟩, h k (Or.inr rfl)⟩,
    fun ⟨⟨hzΩ, h⟩, hk⟩ ↦ ⟨hzΩ, fun i hi ↦ hi.elim (h i) fun e ↦ e ▸ hk⟩⟩

/-- Every `pointDepRelaxedSet Ω Lpt r x k` is contained in `Ω`. -/
theorem pointDepRelaxedSet_subset (Ω : Set X) (Lpt : X → ℝ) (r : X → Y) (x : ℕ → X) (k : ℕ) :
    pointDepRelaxedSet Ω Lpt r x k ⊆ Ω := by rw [pointDepRelaxedSet_def]; exact Set.sep_subset Ω _

/-- Monotonicity (`Antitone`) of `k ↦ pointDepRelaxedSet Ω Lpt r x k`. -/
theorem antitone_pointDepRelaxedSet (Ω : Set X) (Lpt : X → ℝ) (r : X → Y) (x : ℕ → X) :
    Antitone (pointDepRelaxedSet Ω Lpt r x) :=
  fun _ _ hmn _ hz ↦ ⟨hz.1, fun i hi ↦ hz.2 i (hi.trans_le hmn)⟩

/-- Point-dependent cut-off: for `0 < Lpt (x k)` and `¬ r (x k) ≤ 0`, `x k ∉ Q_{k+1}`. -/
theorem notMem_pointDepRelaxedSet_succ {Ω : Set X} {Lpt : X → ℝ} {r : X → Y}
    {x : ℕ → X} {k : ℕ} (hL : 0 < Lpt (x k)) (hx : ¬ r (x k) ≤ 0) :
    x k ∉ pointDepRelaxedSet Ω Lpt r x (k + 1) := by
  rw [pointDepRelaxedSet_succ, Set.mem_sep_iff, sub_self, norm_zero, not_and, not_le]
  exact fun _ ↦ (cutRadius_pos_iff hL).mpr hx

/-- Stronger cuts when `0 < Lpt (x i) ≤ L`: `pointDepRelaxedSet Ω Lpt r x k ⊆ relaxedSet Ω L r x k`.
-/
theorem pointDepRelaxedSet_subset_relaxedSet {Ω : Set X} {L : ℝ} {Lpt : X → ℝ} {r : X → Y}
    {x : ℕ → X} {k : ℕ} (hLpt : ∀ i < k, 0 < Lpt (x i) ∧ Lpt (x i) ≤ L) :
    pointDepRelaxedSet Ω Lpt r x k ⊆ relaxedSet Ω L r x k := by
  intro z hz
  rw [mem_pointDepRelaxedSet_iff] at hz
  rw [mem_relaxedSet_iff]
  refine ⟨hz.1, fun i hi ↦ isNormInducedCut_iff.mpr ?_⟩
  have hrad := hz.2 i hi
  rw [cutRadius_def] at hrad
  exact (div_le_div_of_nonneg_left (norm_nonneg _) (hLpt i hi).1 (hLpt i hi).2).trans hrad

section SolidPointDep

variable [IsOrderedAddMonoid Y] [HasSolidNorm Y]

/-- Relative `Q_i`-Lipschitz outer approximation: if for each `i < k`, `0 < Lpt (x i)` and `r` is
`Lpt (x i)`-Lipschitz at `x i` relative to `pointDepRelaxedSet Ω Lpt r x i`, then
`feasibleSet Ω r ⊆ pointDepRelaxedSet Ω Lpt r x k`. -/
theorem feasibleSet_subset_pointDepRelaxedSet {Ω : Set X} {Lpt : X → ℝ} {r : X → Y}
    {x : ℕ → X} {k : ℕ}
    (hlip : ∀ i < k, 0 < Lpt (x i) ∧
      ∀ y ∈ pointDepRelaxedSet Ω Lpt r x i, ‖r y - r (x i)‖ ≤ Lpt (x i) * ‖y - x i‖) :
    feasibleSet Ω r ⊆ pointDepRelaxedSet Ω Lpt r x k := by
  induction k with
  | zero => rw [pointDepRelaxedSet_zero]; exact feasibleSet_subset Ω r
  | succ k ih =>
    intro y hy
    rw [pointDepRelaxedSet_succ, Set.mem_sep_iff]
    have hyk := ih (fun i hi ↦ hlip i (Nat.lt_succ_of_lt hi)) hy
    obtain ⟨hLk, hlip_k⟩ := hlip k (Nat.lt_succ_self k)
    have hcut := isNormInducedCut_of_lipschitz hLk (mem_feasibleSet_iff.mp hy).2 (hlip_k y hyk)
    exact ⟨hyk, isNormInducedCut_iff_cutRadius_le.mp hcut⟩

/-- Domain-wide pointwise Lipschitz specialization of `feasibleSet_subset_pointDepRelaxedSet`. -/
theorem feasibleSet_subset_pointDepRelaxedSet_of_mem {Ω : Set X} {Lpt : X → ℝ} {r : X → Y}
    {x : ℕ → X} {k : ℕ} (hx : ∀ i < k, x i ∈ Ω)
    (hlip : ∀ u ∈ Ω, 0 < Lpt u ∧ ∀ v ∈ Ω, ‖r v - r u‖ ≤ Lpt u * ‖v - u‖) :
    feasibleSet Ω r ⊆ pointDepRelaxedSet Ω Lpt r x k :=
  feasibleSet_subset_pointDepRelaxedSet fun i hi ↦
    ⟨(hlip (x i) (hx i hi)).1, fun y hy ↦
      (hlip (x i) (hx i hi)).2 y (pointDepRelaxedSet_subset Ω Lpt r x i hy)⟩

/-- Feasibility of cluster points and subsequential limits for infinite point-dependent NIC
trajectories when `0 < Lpt z ≤ L` on `Ω` and `r` is globally `L`-Lipschitz on compact `Ω`. -/
theorem pointDep_infinite_clusterPt_feasible {Ω : Set X} {L : ℝ} {Lpt : X → ℝ} {r : X → Y}
    {x : ℕ → X} (hΩ : IsCompact Ω) (hLpt : ∀ z ∈ Ω, 0 < Lpt z ∧ Lpt z ≤ L)
    (hr : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hx_mem : ∀ k, x k ∈ pointDepRelaxedSet Ω Lpt r x k)
    (hx_infeas : ∀ k, ¬ r (x k) ≤ 0) :
    Function.Injective x ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xStar, Tendsto (x ∘ φ) atTop (𝓝 xStar)) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ → ∀ xStar,
        Tendsto (x ∘ φ) atTop (𝓝 xStar) → xStar ∈ feasibleSet Ω r) ∧
      (∃ xStar, MapClusterPt xStar atTop x) ∧
      (∀ xStar, MapClusterPt xStar atTop x → xStar ∈ feasibleSet Ω r) := by
  have hxΩ : ∀ k, x k ∈ Ω := fun k ↦ pointDepRelaxedSet_subset Ω Lpt r x k (hx_mem k)
  have hL : 0 < L := (hLpt (x 0) (hxΩ 0)).1.trans_le (hLpt (x 0) (hxΩ 0)).2
  have hx_rel : ∀ k, x k ∈ relaxedSet Ω L r x k := fun k ↦
    pointDepRelaxedSet_subset_relaxedSet (fun i _ ↦ hLpt (x i) (hxΩ i)) (hx_mem k)
  exact infinite_nic_subseq_and_clusterPt_feasible hΩ hL hr hx_rel hx_infeas

end SolidPointDep

end PointDependentLipschitz

/-! ### 4. Global Optimality Convergence -/

section GlobalOptimality

private lemma isMinOn_of_tendsto_subseq_le {X : Type*} [TopologicalSpace X]
    {Ω Q : Set X} {f : X → ℝ} {x : ℕ → X} {φ : ℕ → ℕ} {xStar : X}
    (hf : ContinuousOn f Ω) (hxΩ : ∀ n, x (φ n) ∈ Ω) (hxStarΩ : xStar ∈ Ω)
    (hlow : ∀ n, ∀ z ∈ Q, f (x (φ n)) ≤ f z) (htend : Tendsto (x ∘ φ) atTop (𝓝 xStar)) :
    IsMinOn f Q xStar := fun z hz ↦
  le_of_tendsto' ((hf xStar hxStarΩ).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (x ∘ φ) htend
      (Eventually.of_forall hxΩ))) fun n ↦ hlow n z hz

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [HasSolidNorm Y]

/-- Every sequence `x` of global minimizers `IsMinOn f (relaxedSet Ω L r x k) (x k)` in compact `Ω`
(`0 < L`, `r` `L`-Lipschitz, `f` continuous) has a convergent subsequence and cluster point, all
globally optimal on `feasibleSet Ω r`. -/
theorem infinite_nic_subseq_and_clusterPt_isMinOn {Ω : Set X} {L : ℝ} {r : X → Y} {f : X → ℝ}
    {x : ℕ → X} (hΩ : IsCompact Ω) (hL : 0 < L)
    (hr : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖) (hf : ContinuousOn f Ω)
    (hx_mem : ∀ k, x k ∈ relaxedSet Ω L r x k)
    (hx_min : ∀ k, IsMinOn f (relaxedSet Ω L r x k) (x k)) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xStar, Tendsto (x ∘ φ) atTop (𝓝 xStar)) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ → ∀ xStar,
        Tendsto (x ∘ φ) atTop (𝓝 xStar) →
          xStar ∈ feasibleSet Ω r ∧ IsMinOn f (feasibleSet Ω r) xStar) ∧
      (∃ xStar, MapClusterPt xStar atTop x) ∧
      (∀ xStar, MapClusterPt xStar atTop x →
        xStar ∈ feasibleSet Ω r ∧ IsMinOn f (feasibleSet Ω r) xStar) := by
  obtain ⟨hex_sub, hsub_feas, hex_cl, -⟩ :=
    subseq_and_clusterPt_feasible_of_mem_relaxedSet hΩ hL hr hx_mem
  have hxΩ : ∀ k, x k ∈ Ω := fun k ↦ relaxedSet_subset Ω L r x k (hx_mem k)
  have hsub_opt : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ xStar,
      Tendsto (x ∘ φ) atTop (𝓝 xStar) →
        xStar ∈ feasibleSet Ω r ∧ IsMinOn f (feasibleSet Ω r) xStar := fun φ hφ xStar htend ↦ by
    have hfeas := hsub_feas φ hφ xStar htend
    exact ⟨hfeas, isMinOn_of_tendsto_subseq_le hf (fun n ↦ hxΩ (φ n))
      (feasibleSet_subset Ω r hfeas)
      (fun n _ hz ↦ le_of_isMinOn_relaxedSet hL hr (fun i _ ↦ hxΩ i) (hx_min (φ n)) hz) htend⟩
  exact ⟨hex_sub, hsub_opt, hex_cl, fun xStar hcl ↦
    let ⟨φ, hφ, htend⟩ := MapClusterPt.tendsto_subseq hcl; hsub_opt φ hφ xStar htend⟩

/-- Global optimality convergence of Method NIC: under compact `Ω`, `0 < L`, `L`-Lipschitz `r`,
continuous `f`, nonempty `feasibleSet Ω r`, and globally optimal subproblem oracle `solve`, Method
NIC never declares infeasibility and either returns a globally optimal point finitely or produces
an infinite sequence whose cluster points and subsequential limits are globally optimal. -/
theorem nic_global_optimality {Ω : Set X} {L : ℝ} {r : X → Y} {f : X → ℝ} {solve : Set X → X}
    (hΩ : IsCompact Ω) (hL : 0 < L) (hr : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hf : ContinuousOn f Ω) (hQ : (feasibleSet Ω r).Nonempty)
    (hsolve : ∀ S ⊆ Ω, IsCompact S → S.Nonempty → solve S ∈ S ∧ IsMinOn f S (solve S)) :
    (∀ k, nicRun Ω L r solve ≠ .infeasible k) ∧
      ((∃ k xStar, nicRun Ω L r solve = .returned k xStar ∧
          xStar ∈ feasibleSet Ω r ∧ IsMinOn f (feasibleSet Ω r) xStar) ∨
        (∃ x, nicRun Ω L r solve = .infinite x ∧
          (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xStar, Tendsto (x ∘ φ) atTop (𝓝 xStar)) ∧
          (∀ φ : ℕ → ℕ, StrictMono φ → ∀ xStar,
            Tendsto (x ∘ φ) atTop (𝓝 xStar) →
              xStar ∈ feasibleSet Ω r ∧ IsMinOn f (feasibleSet Ω r) xStar) ∧
          (∃ xStar, MapClusterPt xStar atTop x) ∧
          (∀ xStar, MapClusterPt xStar atTop x →
            xStar ∈ feasibleSet Ω r ∧ IsMinOn f (feasibleSet Ω r) xStar))) := by
  have hsolve_mem := fun S hSΩ hSc hSne ↦ (hsolve S hSΩ hSc hSne).1
  obtain ⟨hno_inf, hcases⟩ := nic_feasibility hΩ hL hr hQ hsolve_mem
  refine ⟨hno_inf, ?_⟩
  rcases hcases with ⟨k, xStar, hrun, hfeas⟩ | ⟨x, hrun, -⟩
  · obtain ⟨hne, -, rfl, hprior⟩ := nicRun_eq_returned_iff.mp hrun
    have hx_prior : ∀ i < k, nicSeq Ω L r solve i ∈ Ω := fun i hi ↦
      relaxedSet_subset Ω L r _ i (nicSeq_mem_relaxedSet_of_isCompact hΩ hsolve_mem (hprior i hi).1)
    have hmin_k : IsMinOn f (relaxedSet Ω L r (nicSeq Ω L r solve) k) (nicSeq Ω L r solve k) := by
      rw [nicSeq_apply]
      exact (hsolve _ (relaxedSet_subset Ω L r _ k) (isCompact_relaxedSet L r _ k hΩ) hne).2
    exact Or.inl ⟨k, _, hrun, hfeas, fun z hz ↦ le_of_isMinOn_relaxedSet hL hr hx_prior hmin_k hz⟩
  · obtain ⟨rfl, hall⟩ := nicRun_eq_infinite_iff.mp hrun
    have hx_mem := fun k ↦ nicSeq_mem_relaxedSet_of_isCompact hΩ hsolve_mem (hall k).1
    have hx_min : ∀ k,
        IsMinOn f (relaxedSet Ω L r (nicSeq Ω L r solve) k) (nicSeq Ω L r solve k) := fun k ↦ by
      rw [nicSeq_apply]
      exact (hsolve _ (relaxedSet_subset Ω L r _ k) (isCompact_relaxedSet L r _ k hΩ) (hall k).1).2
    exact Or.inr ⟨_, hrun, infinite_nic_subseq_and_clusterPt_isMinOn hΩ hL hr hf hx_mem hx_min⟩

/-- Oracle-free specialization of `nic_global_optimality` via `globalMinOracle f`. -/
theorem nic_global_optimality_globalMinOracle {Ω : Set X} {L : ℝ} {r : X → Y} {f : X → ℝ}
    (hΩ : IsCompact Ω) (hL : 0 < L) (hr : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hf : ContinuousOn f Ω) (hQ : (feasibleSet Ω r).Nonempty) :
    (∀ k, nicRun Ω L r (globalMinOracle f) ≠ .infeasible k) ∧
      ((∃ k xStar, nicRun Ω L r (globalMinOracle f) = .returned k xStar ∧
          xStar ∈ feasibleSet Ω r ∧ IsMinOn f (feasibleSet Ω r) xStar) ∨
        (∃ x, nicRun Ω L r (globalMinOracle f) = .infinite x ∧
          (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xStar, Tendsto (x ∘ φ) atTop (𝓝 xStar)) ∧
          (∀ φ : ℕ → ℕ, StrictMono φ → ∀ xStar,
            Tendsto (x ∘ φ) atTop (𝓝 xStar) →
              xStar ∈ feasibleSet Ω r ∧ IsMinOn f (feasibleSet Ω r) xStar) ∧
          (∃ xStar, MapClusterPt xStar atTop x) ∧
          (∀ xStar, MapClusterPt xStar atTop x →
            xStar ∈ feasibleSet Ω r ∧ IsMinOn f (feasibleSet Ω r) xStar))) :=
  nic_global_optimality hΩ hL hr hf hQ fun _ hSΩ hSc hSne ↦
    globalMinOracle_mem_and_isMinOn hSc hSne (hf.mono hSΩ)

end GlobalOptimality

/-! ### 5. Multi-Component Constraints and Product-Subspace Cuts -/

section MultiComponentCuts

section FeasibleSetDefs

variable {ι X : Type*} {Yp : ι → Type*} [∀ p, Zero (Yp p)] [∀ p, Preorder (Yp p)]

/-- Joint feasible set `{x ∈ Ω | ∀ p, rp p x ≤ 0}` of a multi-component inequality system `(P_R)`.
-/
def multiComponentFeasibleSet (Ω : Set X) (rp : ∀ p, X → Yp p) : Set X :=
  {x ∈ Ω | ∀ p, rp p x ≤ 0}

/-- Explicit equational unfolding of `multiComponentFeasibleSet`. -/
theorem multiComponentFeasibleSet_def (Ω : Set X) (rp : ∀ p, X → Yp p) :
    multiComponentFeasibleSet Ω rp = {x ∈ Ω | ∀ p, rp p x ≤ 0} := by rfl

@[simp, grind =]
theorem mem_multiComponentFeasibleSet_iff {Ω : Set X} {rp : ∀ p, X → Yp p} {x : X} :
    x ∈ multiComponentFeasibleSet Ω rp ↔ x ∈ Ω ∧ ∀ p, rp p x ≤ 0 := by rfl

/-- Inclusion `multiComponentFeasibleSet Ω rp ⊆ Ω`. -/
theorem multiComponentFeasibleSet_subset (Ω : Set X) (rp : ∀ p, X → Yp p) :
    multiComponentFeasibleSet Ω rp ⊆ Ω := by
  rw [multiComponentFeasibleSet_def]; exact Set.sep_subset Ω _

end FeasibleSetDefs

section MaxRadiusDefs

variable {ι X : Type*} [Fintype ι] {Yp : ι → Type*}
  [∀ p, NormedAddCommGroup (Yp p)] [∀ p, Lattice (Yp p)]

/-- Maximal componentwise norm-induced cut radius `sup_{p} max(‖rp p y ⊔ 0‖ / Lp p, 0)`. -/
noncomputable def maxComponentCutRadius (Lp : ι → ℝ) (rp : ∀ p, X → Yp p) (y : X) : ℝ :=
  ((Finset.univ.sup fun p : ι ↦ Real.toNNReal (cutRadius (Lp p) (rp p) y) : NNReal) : ℝ)

/-- Explicit equational unfolding of `maxComponentCutRadius`. -/
theorem maxComponentCutRadius_def (Lp : ι → ℝ) (rp : ∀ p, X → Yp p) (y : X) :
    maxComponentCutRadius Lp rp y =
      ((Finset.univ.sup fun p : ι ↦ Real.toNNReal (cutRadius (Lp p) (rp p) y) : NNReal) : ℝ) := by
  rfl

/-- Nonnegativity of `maxComponentCutRadius`. -/
theorem maxComponentCutRadius_nonneg (Lp : ι → ℝ) (rp : ∀ p, X → Yp p) (y : X) :
    0 ≤ maxComponentCutRadius Lp rp y := by
  rw [maxComponentCutRadius_def]; exact NNReal.coe_nonneg _

/-- Every component cut radius (`0 ≤ Lp p`) is at most `maxComponentCutRadius Lp rp y`. -/
theorem le_maxComponentCutRadius {Lp : ι → ℝ} (rp : ∀ p, X → Yp p) (y : X) {p : ι}
    (hLp : 0 ≤ Lp p) : cutRadius (Lp p) (rp p) y ≤ maxComponentCutRadius Lp rp y := by
  rw [maxComponentCutRadius_def, ← Real.coe_toNNReal _ (cutRadius_nonneg (rp p) y hLp)]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup
    (f := fun q : ι ↦ Real.toNNReal (cutRadius (Lp q) (rp q) y)) (Finset.mem_univ p))

/-- Upper-bound characterization of `maxComponentCutRadius` for `0 ≤ b` and `∀ p, 0 ≤ Lp p`. -/
theorem maxComponentCutRadius_le_iff {Lp : ι → ℝ} {rp : ∀ p, X → Yp p} {y : X} {b : ℝ}
    (hLp : ∀ p, 0 ≤ Lp p) (hb : 0 ≤ b) :
    maxComponentCutRadius Lp rp y ≤ b ↔ ∀ p, cutRadius (Lp p) (rp p) y ≤ b := by
  refine ⟨fun h p ↦ (le_maxComponentCutRadius rp y (hLp p)).trans h, fun h ↦ ?_⟩
  rw [maxComponentCutRadius_def, ← Real.coe_toNNReal b hb, NNReal.coe_le_coe]
  exact Finset.sup_le fun p _ ↦ Real.toNNReal_le_toNNReal (h p)

/-- For `∀ p, 0 < Lp p`, `maxComponentCutRadius Lp rp y = 0` iff `∀ p, rp p y ≤ 0`. -/
theorem maxComponentCutRadius_eq_zero_iff {Lp : ι → ℝ} {rp : ∀ p, X → Yp p} {y : X}
    (hLp : ∀ p, 0 < Lp p) : maxComponentCutRadius Lp rp y = 0 ↔ ∀ p, rp p y ≤ 0 := by
  have hle : maxComponentCutRadius Lp rp y = 0 ↔ maxComponentCutRadius Lp rp y ≤ 0 :=
    ⟨le_of_eq, fun h ↦ le_antisymm h (maxComponentCutRadius_nonneg Lp rp y)⟩
  rw [hle, maxComponentCutRadius_le_iff (fun p ↦ (hLp p).le) le_rfl]
  exact forall_congr' fun p ↦ ⟨fun h ↦ (cutRadius_eq_zero_iff (hLp p)).mp
    (le_antisymm h (cutRadius_nonneg (rp p) y (hLp p).le)),
    fun h ↦ (cutRadius_eq_zero_of_le_zero h).le⟩

/-- For `∀ p, 0 < Lp p`, `0 < maxComponentCutRadius Lp rp y` iff `∃ p, ¬ rp p y ≤ 0`. -/
theorem maxComponentCutRadius_pos_iff {Lp : ι → ℝ} {rp : ∀ p, X → Yp p} {y : X}
    (hLp : ∀ p, 0 < Lp p) : 0 < maxComponentCutRadius Lp rp y ↔ ∃ p, ¬ rp p y ≤ 0 := by
  rw [(maxComponentCutRadius_nonneg Lp rp y).lt_iff_ne', Ne,
    maxComponentCutRadius_eq_zero_iff hLp, not_forall]

end MaxRadiusDefs

section MultiComponentRelaxed

variable {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
  {Yp : ι → Type*} [∀ p, NormedAddCommGroup (Yp p)] [∀ p, Lattice (Yp p)]

/-- The `k`-th relaxed set formed by maximal-radius cuts `maxComponentCutRadius Lp rp (x i)`. -/
def multiComponentRelaxedSet (Ω : Set X) (Lp : ι → ℝ) (rp : ∀ p, X → Yp p)
    (x : ℕ → X) (k : ℕ) : Set X :=
  {z ∈ Ω | ∀ i < k, maxComponentCutRadius Lp rp (x i) ≤ ‖z - x i‖}

/-- Explicit equational unfolding of `multiComponentRelaxedSet`. -/
theorem multiComponentRelaxedSet_def (Ω : Set X) (Lp : ι → ℝ) (rp : ∀ p, X → Yp p)
    (x : ℕ → X) (k : ℕ) : multiComponentRelaxedSet Ω Lp rp x k =
      {z ∈ Ω | ∀ i < k, maxComponentCutRadius Lp rp (x i) ≤ ‖z - x i‖} := by rfl

@[simp, grind =]
theorem mem_multiComponentRelaxedSet_iff {Ω : Set X} {Lp : ι → ℝ} {rp : ∀ p, X → Yp p}
    {x : ℕ → X} {k : ℕ} {z : X} : z ∈ multiComponentRelaxedSet Ω Lp rp x k ↔
      z ∈ Ω ∧ ∀ i < k, maxComponentCutRadius Lp rp (x i) ≤ ‖z - x i‖ := by rfl

@[simp, grind =]
theorem multiComponentRelaxedSet_zero (Ω : Set X) (Lp : ι → ℝ) (rp : ∀ p, X → Yp p) (x : ℕ → X) :
    multiComponentRelaxedSet Ω Lp rp x 0 = Ω := by ext; simp

/-- Recursive separation formula for `multiComponentRelaxedSet` at step `k + 1`. -/
theorem multiComponentRelaxedSet_succ (Ω : Set X) (Lp : ι → ℝ) (rp : ∀ p, X → Yp p)
    (x : ℕ → X) (k : ℕ) : multiComponentRelaxedSet Ω Lp rp x (k + 1) =
      {z ∈ multiComponentRelaxedSet Ω Lp rp x k |
        maxComponentCutRadius Lp rp (x k) ≤ ‖z - x k‖} := by
  ext z; simp only [mem_multiComponentRelaxedSet_iff, Nat.lt_succ_iff_lt_or_eq]
  exact ⟨fun ⟨hzΩ, h⟩ ↦ ⟨⟨hzΩ, fun i hi ↦ h i (Or.inl hi)⟩, h k (Or.inr rfl)⟩,
    fun ⟨⟨hzΩ, h⟩, hk⟩ ↦ ⟨hzΩ, fun i hi ↦ hi.elim (h i) fun e ↦ e ▸ hk⟩⟩

/-- Inclusion `multiComponentRelaxedSet Ω Lp rp x k ⊆ Ω`. -/
theorem multiComponentRelaxedSet_subset (Ω : Set X) (Lp : ι → ℝ) (rp : ∀ p, X → Yp p)
    (x : ℕ → X) (k : ℕ) : multiComponentRelaxedSet Ω Lp rp x k ⊆ Ω := by
  rw [multiComponentRelaxedSet_def]; exact Set.sep_subset Ω _

/-- Monotonicity (`Antitone`) of `k ↦ multiComponentRelaxedSet Ω Lp rp x k`. -/
theorem antitone_multiComponentRelaxedSet (Ω : Set X) (Lp : ι → ℝ) (rp : ∀ p, X → Yp p)
    (x : ℕ → X) : Antitone (multiComponentRelaxedSet Ω Lp rp x) :=
  fun _ _ hmn _ hz ↦ ⟨hz.1, fun i hi ↦ hz.2 i (hi.trans_le hmn)⟩

/-- If `Ω` is compact, then every `multiComponentRelaxedSet Ω Lp rp x k` is compact. -/
theorem isCompact_multiComponentRelaxedSet {Ω : Set X} (Lp : ι → ℝ) (rp : ∀ p, X → Yp p)
    (x : ℕ → X) (k : ℕ) (hΩ : IsCompact Ω) : IsCompact (multiComponentRelaxedSet Ω Lp rp x k) := by
  induction k with
  | zero => simpa using hΩ
  | succ k ih =>
    rw [multiComponentRelaxedSet_succ]
    exact ih.inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)

/-- Multi-component cut-off: for `∀ p, 0 < Lp p` and `∃ p, ¬ rp p (x k) ≤ 0`, `x k ∉ Q_{k+1}`. -/
theorem notMem_multiComponentRelaxedSet_succ {Ω : Set X} {Lp : ι → ℝ} {rp : ∀ p, X → Yp p}
    {x : ℕ → X} {k : ℕ} (hLp : ∀ p, 0 < Lp p) (hx : ∃ p, ¬ rp p (x k) ≤ 0) :
    x k ∉ multiComponentRelaxedSet Ω Lp rp x (k + 1) := by
  rw [multiComponentRelaxedSet_succ, Set.mem_sep_iff, sub_self, norm_zero, not_and, not_le]
  exact fun _ ↦ (maxComponentCutRadius_pos_iff hLp).mpr hx

section SolidMultiComponent

variable [∀ p, IsOrderedAddMonoid (Yp p)] [∀ p, HasSolidNorm (Yp p)]

/-- Continuity of `maxComponentCutRadius Lp rp` on `Ω` when each `rp p` is continuous on `Ω`. -/
theorem continuousOn_maxComponentCutRadius {Ω : Set X} (Lp : ι → ℝ) {rp : ∀ p, X → Yp p}
    (hrp : ∀ p, ContinuousOn (rp p) Ω) : ContinuousOn (maxComponentCutRadius Lp rp) Ω := by
  classical
  have hsup : ∀ s : Finset ι, ContinuousOn
      (fun y : X ↦ s.sup fun p ↦ Real.toNNReal (cutRadius (Lp p) (rp p) y)) Ω := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using continuousOn_const
    | insert a s _ ih =>
      simp only [Finset.sup_insert]
      exact (continuous_real_toNNReal.comp_continuousOn (continuousOn_cutRadius (Lp a) (hrp a))).sup
        ih
  exact NNReal.continuous_coe.comp_continuousOn (hsup Finset.univ)

/-- Multi-component outer approximation when each `rp p` is `Lp p`-Lipschitz on `Ω` (`0 < Lp p`). -/
theorem multiComponentFeasibleSet_subset_multiComponentRelaxedSet {Ω : Set X} {Lp : ι → ℝ}
    {rp : ∀ p, X → Yp p} {x : ℕ → X} {k : ℕ} (hLp : ∀ p, 0 < Lp p)
    (hrp : ∀ p, ∀ u ∈ Ω, ∀ v ∈ Ω, ‖rp p u - rp p v‖ ≤ Lp p * ‖u - v‖) (hx : ∀ i < k, x i ∈ Ω) :
    multiComponentFeasibleSet Ω rp ⊆ multiComponentRelaxedSet Ω Lp rp x k := fun z hz ↦ by
  rw [mem_multiComponentFeasibleSet_iff] at hz; rw [mem_multiComponentRelaxedSet_iff]
  refine ⟨hz.1, fun i hi ↦ (maxComponentCutRadius_le_iff (fun p ↦ (hLp p).le)
    (norm_nonneg _)).mpr fun p ↦ isNormInducedCut_iff_cutRadius_le.mp
      (isNormInducedCut_of_lipschitz (hLp p) (hz.2 p) (hrp p z hz.1 (x i) (hx i hi)))⟩

/-- Subsequential and cluster-point global optimality for infinite multi-component NIC sequences. -/
theorem multiComponent_subseq_and_clusterPt_isMinOn {Ω : Set X} {Lp : ι → ℝ}
    {rp : ∀ p, X → Yp p} {f : X → ℝ} {x : ℕ → X} (hΩ : IsCompact Ω) (hLp : ∀ p, 0 < Lp p)
    (hrp : ∀ p, ∀ u ∈ Ω, ∀ v ∈ Ω, ‖rp p u - rp p v‖ ≤ Lp p * ‖u - v‖) (hf : ContinuousOn f Ω)
    (hx_mem : ∀ k, x k ∈ multiComponentRelaxedSet Ω Lp rp x k)
    (hx_min : ∀ k, IsMinOn f (multiComponentRelaxedSet Ω Lp rp x k) (x k)) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xStar, Tendsto (x ∘ φ) atTop (𝓝 xStar)) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ → ∀ xStar, Tendsto (x ∘ φ) atTop (𝓝 xStar) →
        xStar ∈ multiComponentFeasibleSet Ω rp ∧ IsMinOn f (multiComponentFeasibleSet Ω rp) xStar) ∧
      (∃ xStar, MapClusterPt xStar atTop x) ∧
      (∀ xStar, MapClusterPt xStar atTop x →
        xStar ∈ multiComponentFeasibleSet Ω rp ∧
          IsMinOn f (multiComponentFeasibleSet Ω rp) xStar) := by
  have hxΩ : ∀ k, x k ∈ Ω := fun k ↦ multiComponentRelaxedSet_subset Ω Lp rp x k (hx_mem k)
  obtain ⟨a, -, ha_cl⟩ := hΩ (show Tendsto x atTop (𝓟 Ω) from
    tendsto_principal.mpr (Eventually.of_forall hxΩ))
  obtain ⟨φ₀, hφ₀, htend₀⟩ := MapClusterPt.tendsto_subseq ha_cl
  have hρ := continuousOn_maxComponentCutRadius Lp fun p ↦ lipschitz_continuousOn (hLp p).le (hrp p)
  have hcut := fun k i hi ↦ (mem_multiComponentRelaxedSet_iff.mp (hx_mem k)).2 i hi
  have hsub_opt : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ xStar, Tendsto (x ∘ φ) atTop (𝓝 xStar) →
      xStar ∈ multiComponentFeasibleSet Ω rp ∧ IsMinOn f (multiComponentFeasibleSet Ω rp) xStar :=
    fun φ hφ xStar htend ↦ by
      obtain ⟨hxStarΩ, hnpos⟩ := tendsto_subseq_not_pos_of_cut hΩ hρ hxΩ hcut hφ htend
      rw [maxComponentCutRadius_pos_iff hLp] at hnpos; push Not at hnpos
      exact ⟨⟨hxStarΩ, hnpos⟩, isMinOn_of_tendsto_subseq_le hf (fun n ↦ hxΩ (φ n)) hxStarΩ
        (fun n _ hz ↦ hx_min (φ n) (multiComponentFeasibleSet_subset_multiComponentRelaxedSet
          hLp hrp (fun i _ ↦ hxΩ i) hz)) htend⟩
  exact ⟨⟨φ₀, hφ₀, a, htend₀⟩, hsub_opt, ⟨a, ha_cl⟩, fun xStar hcl ↦
    let ⟨φ, hφ, htend⟩ := MapClusterPt.tendsto_subseq hcl; hsub_opt φ hφ xStar htend⟩

end SolidMultiComponent
end MultiComponentRelaxed
end MultiComponentCuts

section BinaryProductComparison

private lemma prodLp_nnnorm_mono {q : ℝ≥0∞} [Fact (1 ≤ q)] {Y₁ Y₂ : Type*}
    [SeminormedAddCommGroup Y₁] [SeminormedAddCommGroup Y₂] {a b : WithLp q (Y₁ × Y₂)}
    (h1 : ‖a.fst‖₊ ≤ ‖b.fst‖₊) (h2 : ‖a.snd‖₊ ≤ ‖b.snd‖₊) : ‖a‖ ≤ ‖b‖ :=
  mod_cast show ‖a‖₊ ≤ ‖b‖₊ from by
    rcases eq_or_ne q ∞ with rfl | hq
    · rw [WithLp.prod_nnNorm_eq_sup, WithLp.prod_nnNorm_eq_sup]; exact sup_le_sup h1 h2
    · rw [WithLp.prod_nnNorm_eq_add hq, WithLp.prod_nnNorm_eq_add hq]; gcongr

private lemma prodLp_fst_norm_le {q : ℝ≥0∞} [Fact (1 ≤ q)] {Y₁ Y₂ : Type*}
    [SeminormedAddCommGroup Y₁] [SeminormedAddCommGroup Y₂] (x : WithLp q (Y₁ × Y₂)) :
    ‖x.fst‖ ≤ ‖x‖ :=
  (WithLp.norm_toLp_fst q Y₁ Y₂ x.fst).symm.trans_le (prodLp_nnnorm_mono le_rfl (by simp))

private lemma prodLp_snd_norm_le {q : ℝ≥0∞} [Fact (1 ≤ q)] {Y₁ Y₂ : Type*}
    [SeminormedAddCommGroup Y₁] [SeminormedAddCommGroup Y₂] (x : WithLp q (Y₁ × Y₂)) :
    ‖x.snd‖ ≤ ‖x‖ :=
  (WithLp.norm_toLp_snd q Y₁ Y₂ x.snd).symm.trans_le (prodLp_nnnorm_mono (by simp) le_rfl)

section SupZeroBounds

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] {Y₁ Y₂ : Type*}
  [NormedAddCommGroup Y₁] [Lattice Y₁] [NormedAddCommGroup Y₂] [Lattice Y₂]

/-- On `WithLp q (Y₁ × Y₂)` (`1 ≤ q ≤ ∞`), `‖u₁ ⊔ 0‖ ≤ ‖(u₁, u₂) ⊔ 0‖`. -/
theorem norm_sup_zero_fst_le_prodLp (u₁ : Y₁) (u₂ : Y₂) :
    ‖u₁ ⊔ 0‖ ≤ ‖WithLp.toLp q (u₁, u₂) ⊔ 0‖ :=
  prodLp_fst_norm_le (WithLp.toLp q (u₁, u₂) ⊔ 0)

/-- On `WithLp q (Y₁ × Y₂)` (`1 ≤ q ≤ ∞`), `‖u₂ ⊔ 0‖ ≤ ‖(u₁, u₂) ⊔ 0‖`. -/
theorem norm_sup_zero_snd_le_prodLp (u₁ : Y₁) (u₂ : Y₂) :
    ‖u₂ ⊔ 0‖ ≤ ‖WithLp.toLp q (u₁, u₂) ⊔ 0‖ :=
  prodLp_snd_norm_le (WithLp.toLp q (u₁, u₂) ⊔ 0)

/-- Supremum-norm (`Y₁ × Y₂`) positive-part bound `‖u₁ ⊔ 0‖ ≤ ‖(u₁, u₂) ⊔ 0‖`. -/
theorem norm_sup_zero_fst_le_prod (u₁ : Y₁) (u₂ : Y₂) : ‖u₁ ⊔ 0‖ ≤ ‖(u₁, u₂) ⊔ 0‖ :=
  le_max_left ‖u₁ ⊔ 0‖ ‖u₂ ⊔ 0‖

end SupZeroBounds

section LipschitzComparison

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] {X Y₁ Y₂ : Type*} [NormedAddCommGroup X]
  [NormedAddCommGroup Y₁] [Lattice Y₁] [NormedAddCommGroup Y₂] [Lattice Y₂]

/-- Binary product comparison on `WithLp q (Y₁ × Y₂)`: if `(r₁, r₂)` is `L`-Lipschitz on `Ω`, then
both `r₁` and `r₂` are `L`-Lipschitz on `Ω` and satisfy `‖rᵢ y ⊔ 0‖ ≤ ‖(r₁ y, r₂ y) ⊔ 0‖`. -/
theorem lipschitz_fst_and_snd_of_prodLp_lipschitz {Ω : Set X} {L : ℝ} {r₁ : X → Y₁} {r₂ : X → Y₂}
    (hr : ∀ u ∈ Ω, ∀ v ∈ Ω,
      ‖WithLp.toLp q (r₁ u, r₂ u) - WithLp.toLp q (r₁ v, r₂ v)‖ ≤ L * ‖u - v‖) :
    (∀ u ∈ Ω, ∀ v ∈ Ω, ‖r₁ u - r₁ v‖ ≤ L * ‖u - v‖) ∧
      (∀ u ∈ Ω, ∀ v ∈ Ω, ‖r₂ u - r₂ v‖ ≤ L * ‖u - v‖) ∧
      (∀ y, ‖r₁ y ⊔ 0‖ ≤ ‖WithLp.toLp q (r₁ y, r₂ y) ⊔ 0‖) ∧
      (∀ y, ‖r₂ y ⊔ 0‖ ≤ ‖WithLp.toLp q (r₁ y, r₂ y) ⊔ 0‖) :=
  ⟨fun u hu v hv ↦ (prodLp_fst_norm_le _).trans (hr u hu v hv),
   fun u hu v hv ↦ (prodLp_snd_norm_le _).trans (hr u hu v hv),
   fun y ↦ norm_sup_zero_fst_le_prodLp (q := q) (r₁ y) (r₂ y),
   fun y ↦ norm_sup_zero_snd_le_prodLp (q := q) (r₁ y) (r₂ y)⟩

/-- Supremum-norm (`Y₁ × Y₂`) binary product Lipschitz and positive-part comparison. -/
theorem lipschitz_fst_of_prod_lipschitz {Ω : Set X} {L : ℝ} {r₁ : X → Y₁} {r₂ : X → Y₂}
    (hr : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖(r₁ u, r₂ u) - (r₁ v, r₂ v)‖ ≤ L * ‖u - v‖) :
    (∀ u ∈ Ω, ∀ v ∈ Ω, ‖r₁ u - r₁ v‖ ≤ L * ‖u - v‖) ∧ ∀ y, ‖r₁ y ⊔ 0‖ ≤ ‖(r₁ y, r₂ y) ⊔ 0‖ :=
  ⟨fun u hu v hv ↦ (le_max_left _ _).trans (hr u hu v hv),
    fun y ↦ norm_sup_zero_fst_le_prod (r₁ y) (r₂ y)⟩

end LipschitzComparison
end BinaryProductComparison

section ProductSubspaceCuts

/-- Fiberwise infeasibility when a constraint depends only on the first factor of `X₁ × X₂`: if
`¬ r₁ y.1 ≤ 0`, then `(y.1, x₂)` is infeasible for every `x₂ : X₂`. -/
theorem notMem_feasibleSet_prod_fst_of_not_le_zero {X₁ X₂ Y : Type*}
    [NormedAddCommGroup Y] [Lattice Y] {Ω : Set (X₁ × X₂)} {r₁ : X₁ → Y}
    {y : X₁ × X₂} (hy : ¬ r₁ y.1 ≤ 0) (x₂ : X₂) :
    (y.1, x₂) ∉ feasibleSet Ω (fun z ↦ r₁ z.1) := by
  rw [mem_feasibleSet_iff, not_and]; exact fun _ ↦ hy

/-- Subspace norm-induced cut validity: when `Ω ⊆ X₁ × X₂` and `r₁ : X₁ → Y` is `L`-Lipschitz on
`Prod.fst '' Ω` (`0 < L`), every `(x₁, x₂) ∈ feasibleSet Ω (fun z ↦ r₁ z.1)` and `y ∈ Ω` satisfy
`cutRadius L r₁ y.1 ≤ ‖x₁ - y.1‖` in `X₁`. -/
theorem cutRadius_le_norm_fst_sub_of_mem_feasibleSet {X₁ X₂ Y : Type*} [NormedAddCommGroup X₁]
    [NormedAddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [HasSolidNorm Y]
    {Ω : Set (X₁ × X₂)} {L : ℝ} {r₁ : X₁ → Y} {x₁ : X₁} {x₂ : X₂} {y : X₁ × X₂} (hL : 0 < L)
    (hr₁ : ∀ u ∈ Prod.fst '' Ω, ∀ v ∈ Prod.fst '' Ω, ‖r₁ u - r₁ v‖ ≤ L * ‖u - v‖)
    (hx : (x₁, x₂) ∈ feasibleSet Ω (fun z ↦ r₁ z.1)) (hy : y ∈ Ω) :
    cutRadius L r₁ y.1 ≤ ‖x₁ - y.1‖ := by
  rw [mem_feasibleSet_iff] at hx
  have hlip := hr₁ x₁ ⟨(x₁, x₂), hx.1, rfl⟩ y.1 (Set.mem_image_of_mem Prod.fst hy)
  exact isNormInducedCut_iff_cutRadius_le.mp (isNormInducedCut_of_lipschitz hL hx.2 hlip)

end ProductSubspaceCuts

/-! ### 6. Local Optimality Upon Finite Return and Mixed-Integer Specializations -/

section LocalOptimality

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [HasSolidNorm Y]

/-- If each nonempty relaxed subproblem `(P_j)` is solved to local optimality and Method NIC stops
at step `k` returning `xStar`, then `xStar` is feasible and locally optimal for `feasibleSet Ω r`
with an explicit open-ball witness `Metric.ball xStar ε`. -/
theorem isLocalMinOn_feasibleSet_of_nicRun_returned {Ω : Set X} {L : ℝ} {r : X → Y}
    {f : X → ℝ} {solve : Set X → X} {k : ℕ} {xStar : X} (hL : 0 < L)
    (hr : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hlocal : ∀ j, (relaxedSet Ω L r (nicSeq Ω L r solve) j).Nonempty →
      nicSeq Ω L r solve j ∈ relaxedSet Ω L r (nicSeq Ω L r solve) j ∧
        IsLocalMinOn f (relaxedSet Ω L r (nicSeq Ω L r solve) j) (nicSeq Ω L r solve j))
    (hrun : nicRun Ω L r solve = .returned k xStar) :
    xStar ∈ feasibleSet Ω r ∧ IsLocalMinOn f (feasibleSet Ω r) xStar ∧
      ∃ ε > 0, ∀ z ∈ feasibleSet Ω r ∩ Metric.ball xStar ε, f xStar ≤ f z := by
  obtain ⟨hne_k, hrk, rfl, hprior⟩ := nicRun_eq_returned_iff.mp hrun
  obtain ⟨hmem_k, hloc_k⟩ := hlocal k hne_k
  have hx_prior : ∀ i < k, nicSeq Ω L r solve i ∈ Ω := fun i hi ↦
    relaxedSet_subset Ω L r _ i (hlocal i (hprior i hi).1).1
  have hsub : feasibleSet Ω r ⊆ relaxedSet Ω L r (nicSeq Ω L r solve) k :=
    feasibleSet_subset_relaxedSet hL hr hx_prior
  have hfeas : nicSeq Ω L r solve k ∈ feasibleSet Ω r :=
    mem_feasibleSet_iff.mpr ⟨relaxedSet_subset Ω L r _ k hmem_k, hrk⟩
  have hloc_Q : IsLocalMinOn f (feasibleSet Ω r) (nicSeq Ω L r solve k) := hloc_k.mono hsub
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hloc_Q
  exact ⟨hfeas, hloc_Q, ε, hε, fun z hz ↦ hball ⟨hz.2, hz.1⟩⟩

/-- Local optimality preservation of Method NIC: when `feasibleSet Ω r` is nonempty, `0 < L`, `r`
is `L`-Lipschitz on `Ω`, and each nonempty relaxed subproblem produces a local minimizer on `Q_k`,
Method NIC never declares infeasibility and any returned point is feasible and locally optimal. -/
theorem nic_local_optimality {Ω : Set X} {L : ℝ} {r : X → Y} {f : X → ℝ} {solve : Set X → X}
    (hL : 0 < L) (hr : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hQ : (feasibleSet Ω r).Nonempty)
    (hlocal : ∀ k, (relaxedSet Ω L r (nicSeq Ω L r solve) k).Nonempty →
      nicSeq Ω L r solve k ∈ relaxedSet Ω L r (nicSeq Ω L r solve) k ∧
        IsLocalMinOn f (relaxedSet Ω L r (nicSeq Ω L r solve) k) (nicSeq Ω L r solve k)) :
    (∀ j, nicRun Ω L r solve ≠ .infeasible j) ∧
      ∀ k xStar, nicRun Ω L r solve = .returned k xStar →
        xStar ∈ feasibleSet Ω r ∧ IsLocalMinOn f (feasibleSet Ω r) xStar ∧
          ∃ ε > 0, ∀ z ∈ feasibleSet Ω r ∩ Metric.ball xStar ε, f xStar ≤ f z := by
  refine ⟨fun j hrun ↦ ?_, fun _ _ hrun ↦
    isLocalMinOn_feasibleSet_of_nicRun_returned hL hr hlocal hrun⟩
  obtain ⟨hemp, hprior⟩ := nicRun_eq_infeasible_iff.mp hrun
  have hx : ∀ i < j, nicSeq Ω L r solve i ∈ Ω := fun i hi ↦
    relaxedSet_subset Ω L r _ i (hlocal i (hprior i hi).1).1
  exact hQ.ne_empty (feasibleSet_eq_empty_of_relaxedSet_eq_empty hL hr hx hemp)

/-- Oracle-level formulation of `nic_local_optimality` when `solve S` returns a local minimizer of
`f` on every nonempty subset `S ⊆ Ω`. -/
theorem nic_local_optimality_of_oracle {Ω : Set X} {L : ℝ} {r : X → Y} {f : X → ℝ}
    {solve : Set X → X} (hL : 0 < L) (hr : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hQ : (feasibleSet Ω r).Nonempty)
    (hsolve : ∀ S ⊆ Ω, S.Nonempty → solve S ∈ S ∧ IsLocalMinOn f S (solve S)) :
    (∀ j, nicRun Ω L r solve ≠ .infeasible j) ∧
      ∀ k xStar, nicRun Ω L r solve = .returned k xStar →
        xStar ∈ feasibleSet Ω r ∧ IsLocalMinOn f (feasibleSet Ω r) xStar ∧
          ∃ ε > 0, ∀ z ∈ feasibleSet Ω r ∩ Metric.ball xStar ε, f xStar ≤ f z :=
  nic_local_optimality hL hr hQ fun k hne ↦ by
    rw [nicSeq_apply]; exact hsolve _ (relaxedSet_subset Ω L r _ k) hne

/-- Compact-oracle formulation of `nic_local_optimality` when `Ω` is compact and `solve S` returns
a local minimizer of `f` on every nonempty compact subset `S ⊆ Ω`. -/
theorem nic_local_optimality_of_isCompact {Ω : Set X} {L : ℝ} {r : X → Y} {f : X → ℝ}
    {solve : Set X → X} (hΩ : IsCompact Ω) (hL : 0 < L)
    (hr : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖) (hQ : (feasibleSet Ω r).Nonempty)
    (hsolve : ∀ S ⊆ Ω, IsCompact S → S.Nonempty → solve S ∈ S ∧ IsLocalMinOn f S (solve S)) :
    (∀ j, nicRun Ω L r solve ≠ .infeasible j) ∧
      ∀ k xStar, nicRun Ω L r solve = .returned k xStar →
        xStar ∈ feasibleSet Ω r ∧ IsLocalMinOn f (feasibleSet Ω r) xStar ∧
          ∃ ε > 0, ∀ z ∈ feasibleSet Ω r ∩ Metric.ball xStar ε, f xStar ≤ f z :=
  nic_local_optimality hL hr hQ fun k hne ↦ by
    rw [nicSeq_apply]
    exact hsolve _ (relaxedSet_subset Ω L r _ k) (isCompact_relaxedSet L r _ k hΩ) hne

end LocalOptimality

section MixedIntegerSpecializations

variable {Y : Type*} [NormedAddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [HasSolidNorm Y]

/-- Mixed-integer specialization of `nic_global_optimality` on `Ω ⊆ (Fin n₁ → ℝ) × (Fin n₂ → ℤ)`.
-/
theorem nic_global_optimality_mixedInteger {n₁ n₂ : ℕ} {Ω : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℤ))}
    {L : ℝ} {r : (Fin n₁ → ℝ) × (Fin n₂ → ℤ) → Y} {f : (Fin n₁ → ℝ) × (Fin n₂ → ℤ) → ℝ}
    {solve : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℤ)) → (Fin n₁ → ℝ) × (Fin n₂ → ℤ)}
    (hΩ : IsCompact Ω) (hL : 0 < L) (hr : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hf : ContinuousOn f Ω) (hQ : (feasibleSet Ω r).Nonempty)
    (hsolve : ∀ S ⊆ Ω, IsCompact S → S.Nonempty → solve S ∈ S ∧ IsMinOn f S (solve S)) :
    (∀ k, nicRun Ω L r solve ≠ .infeasible k) ∧
      ((∃ k xStar, nicRun Ω L r solve = .returned k xStar ∧
          xStar ∈ feasibleSet Ω r ∧ IsMinOn f (feasibleSet Ω r) xStar) ∨
        (∃ x, nicRun Ω L r solve = .infinite x ∧
          (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xStar, Tendsto (x ∘ φ) atTop (𝓝 xStar)) ∧
          (∀ φ : ℕ → ℕ, StrictMono φ → ∀ xStar, Tendsto (x ∘ φ) atTop (𝓝 xStar) →
            xStar ∈ feasibleSet Ω r ∧ IsMinOn f (feasibleSet Ω r) xStar) ∧
          (∃ xStar, MapClusterPt xStar atTop x) ∧
          (∀ xStar, MapClusterPt xStar atTop x →
            xStar ∈ feasibleSet Ω r ∧ IsMinOn f (feasibleSet Ω r) xStar))) :=
  nic_global_optimality hΩ hL hr hf hQ hsolve

/-- Pure-integer specialization of `nic_global_optimality` on `Ω ⊆ Fin n → ℤ`. -/
theorem nic_global_optimality_integer {n : ℕ} {Ω : Set (Fin n → ℤ)} {L : ℝ}
    {r : (Fin n → ℤ) → Y} {f : (Fin n → ℤ) → ℝ} {solve : Set (Fin n → ℤ) → Fin n → ℤ}
    (hΩ : IsCompact Ω) (hL : 0 < L) (hr : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hQ : (feasibleSet Ω r).Nonempty)
    (hsolve : ∀ S ⊆ Ω, IsCompact S → S.Nonempty → solve S ∈ S ∧ IsMinOn f S (solve S)) :
    (∀ k, nicRun Ω L r solve ≠ .infeasible k) ∧
      ((∃ k xStar, nicRun Ω L r solve = .returned k xStar ∧
          xStar ∈ feasibleSet Ω r ∧ IsMinOn f (feasibleSet Ω r) xStar) ∨
        (∃ x, nicRun Ω L r solve = .infinite x ∧
          (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xStar, Tendsto (x ∘ φ) atTop (𝓝 xStar)) ∧
          (∀ φ : ℕ → ℕ, StrictMono φ → ∀ xStar, Tendsto (x ∘ φ) atTop (𝓝 xStar) →
            xStar ∈ feasibleSet Ω r ∧ IsMinOn f (feasibleSet Ω r) xStar) ∧
          (∃ xStar, MapClusterPt xStar atTop x) ∧
          (∀ xStar, MapClusterPt xStar atTop x →
            xStar ∈ feasibleSet Ω r ∧ IsMinOn f (feasibleSet Ω r) xStar))) :=
  nic_global_optimality hΩ hL hr continuous_of_discreteTopology.continuousOn hQ hsolve

end MixedIntegerSpecializations

end Papers.arxiv_2403_11546

end
