module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rayan Harfouche, Giovanni Piccioli, and Lenka Zdeborová, "Integer Traffic Assignment Problem:
Algorithms and Insights on Random Graphs", arXiv:2405.10763 (v1), https://arxiv.org/abs/2405.10763,
DOI 10.1103/PhysRevE.111.014316 (Physical Review E 111.1, 2025: 014316). Original paper copyright
(c) 2024 the authors, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_10763.Defs
public import Mathlib.Order.WithBot

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Simulated Annealing and Self-Avoiding Walk MCMC Sampler for ITAP

This module formalizes the simulated annealing schedule, weighted self-avoiding walk (SAW) target
Gibbs measure, autoregressive SAW proposal process, Metropolis-Hastings SAW sampler, high-`β`
asymptotic expansion, and Gibbs sampling stationarity for ITAP (`arXiv:2405.10763v1`, Sec. 2.3,
App. C–D).

## Main declarations
- **Annealing schedule (`\eqref{eq:annealing_schedule}`)**:
  `Papers.arxiv_2405_10763.annealingSchedule`, `annealingSchedule_pos`, `annealingSchedule_mono`.
- **Weighted SAW Gibbs measure (`\eqref{eq:path_prob_fixed_W}`)**:
  `Papers.arxiv_2405_10763.walkWeight`, `sawPathWeight`, `sawPartition`, `sawGibbsProb`,
  `walkSawGibbsProb`, `sum_sawGibbsProb_eq_one`, `sawGibbsProb_zero_beta_uniform`.
- **Autoregressive SAW proposal (`\eqref{eq:proposal_saw_joint}`)**:
  `Papers.arxiv_2405_10763.ValidSawSuffix`, `remMinCost`, `sawStepProb`, `sawProposalProb`,
  `sawProposalProb_eq_prod`, `sum_sawProposalProb_eq_one`, `boltzmannWeights_shift`.
- **Metropolis-Hastings SAW sampler**:
  `Papers.arxiv_2405_10763.mhAcceptProb`, `mhKernel`, `saw_mhAcceptProb_eq_min_exp`,
  `saw_mh_detailed_balance`, `saw_mh_stationary`.
- **High-`β` expansion (`\label{sec:high_beta_expansion}`, `\eqref{eq:high_beta_exp}`)**:
  `Papers.arxiv_2405_10763.sawConditional`, `highBetaFactorization`,
  `tendsto_highBetaRemainder_atTop`, `tendsto_inv_mul_log_sawConditional_atTop`,
  `tendsto_inv_mul_log_sawStepProb_atTop`.
- **Gibbs sampling**:
  `Papers.arxiv_2405_10763.gibbsSingleSiteKernel`, `gibbsSweepKernel`,
  `gibbsSingleSiteKernel_stationary`, `gibbsSweepKernel_stationary`.

## Source correspondence

From `main.tex` (`arXiv:2405.10763v1`, Section 2.3 & Appendices C–D):
- `\eqref{eq:annealing_schedule}`: `annealingSchedule`, `annealingSchedule_pos`,
  `annealingSchedule_mono`
- `\eqref{eq:path_prob_fixed_W}`: `walkWeight`, `sawGibbsProb`, `walkSawGibbsProb`,
  `sum_sawGibbsProb_eq_one`, `sawGibbsProb_zero_beta_uniform`
- `\eqref{eq:proposal_saw_joint}`, `\eqref{eq:proposal_saw_conditional}`,
  `\label{alg:proposal_sampler}`: `sawStepProb`, `sawProposalProb`, `sawProposalProb_eq_prod`,
  `sum_sawProposalProb_eq_one`, `boltzmannWeights_shift`
- `\label{alg:SAW_sampler}`: `mhAcceptProb`, `mhKernel`, `saw_mh_detailed_balance`,
  `saw_mh_stationary`
- `\label{sec:high_beta_expansion}`, `\eqref{eq:high_beta_exp}`: `sawConditional`,
  `highBetaFactorization`, `tendsto_highBetaRemainder_atTop`,
  `tendsto_inv_mul_log_sawConditional_atTop`, `tendsto_inv_mul_log_sawStepProb_atTop`
- Section 2.3 & `\label{alg:simulated_annealing}`: `gibbsSingleSiteKernel`, `gibbsSweepKernel`,
  `gibbsSingleSiteKernel_stationary`, `gibbsSweepKernel_stationary`

## Formalization Notes
None.
-/

@[expose] public section

open Finset

/-! ### Annealing schedule -/

/-- Inverse temperature schedule `β(t)` for simulated annealing (`\eqref{eq:annealing_schedule}`),
given by `βmin * Tann / (Tann - t)` for `t < Tann` and `⊤` (`∞`) for `Tann ≤ t`. -/
noncomputable def Papers.arxiv_2405_10763.annealingSchedule (βmin : ℝ) (Tann t : ℕ) : WithTop ℝ :=
  if t < Tann then ((βmin * (Tann : ℝ) / ((Tann : ℝ) - (t : ℝ)) : ℝ) : WithTop ℝ) else ⊤

open Papers.arxiv_2405_10763

theorem Papers.arxiv_2405_10763.annealingSchedule_def (βmin : ℝ) (Tann t : ℕ) :
    annealingSchedule βmin Tann t =
      if t < Tann then ((βmin * (Tann : ℝ) / ((Tann : ℝ) - (t : ℝ)) : ℝ) : WithTop ℝ)
      else ⊤ := rfl

@[simp] theorem Papers.arxiv_2405_10763.annealingSchedule_lt (βmin : ℝ) {Tann t : ℕ}
    (ht : t < Tann) : annealingSchedule βmin Tann t =
      ((βmin * (Tann : ℝ) / ((Tann : ℝ) - (t : ℝ)) : ℝ) : WithTop ℝ) := by
  rw [annealingSchedule_def]; split_ifs; rfl

@[simp] theorem Papers.arxiv_2405_10763.annealingSchedule_ge (βmin : ℝ) {Tann t : ℕ}
    (ht : Tann ≤ t) : annealingSchedule βmin Tann t = ⊤ := by
  rw [annealingSchedule_def]; split_ifs with h
  · exact False.elim ((not_lt_of_ge ht) h)
  · rfl

/-- Whenever `0 < βmin`, `annealingSchedule βmin Tann t` is strictly positive for all `t : ℕ`. -/
theorem Papers.arxiv_2405_10763.annealingSchedule_pos {βmin : ℝ} (hβ : 0 < βmin) (Tann t : ℕ) :
    (0 : WithTop ℝ) < annealingSchedule βmin Tann t := by
  by_cases ht : t < Tann
  · rw [annealingSchedule_lt βmin ht, WithTop.coe_pos]
    exact div_pos (mul_pos hβ (Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le t) ht)))
      (sub_pos.mpr (Nat.cast_lt.mpr ht))
  · rw [annealingSchedule_ge βmin (le_of_not_gt ht)]; exact WithTop.coe_lt_top 0

/-- For `0 ≤ βmin`, `annealingSchedule βmin Tann` is monotone nondecreasing in `t`. -/
theorem Papers.arxiv_2405_10763.annealingSchedule_mono {βmin : ℝ} (hβ : 0 ≤ βmin) (Tann : ℕ)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    annealingSchedule βmin Tann t₁ ≤ annealingSchedule βmin Tann t₂ := by
  by_cases ht₂ : t₂ < Tann
  · rw [annealingSchedule_lt βmin (lt_of_le_of_lt ht ht₂), annealingSchedule_lt βmin ht₂,
      WithTop.coe_le_coe]
    exact div_le_div_of_nonneg_left (mul_nonneg hβ (Nat.cast_nonneg Tann))
      (sub_pos.mpr (Nat.cast_lt.mpr ht₂)) (sub_le_sub_left (Nat.cast_le.mpr ht) _)
  · rw [annealingSchedule_ge βmin (le_of_not_gt ht₂)]; exact le_top

/-! ### Weighted SAW target Gibbs measure -/

/-- Total edge weight `E_W(w) = ∑ k, W(w_k, w_{k+1})` along a graph walk `w : G.Walk u v`. -/
def Papers.arxiv_2405_10763.walkWeight
    {V : Type*} {G : SimpleGraph V} (W : V → V → ℝ) {u v : V} (w : G.Walk u v) : ℝ :=
  (w.darts.map (fun d ↦ W d.fst d.snd)).sum

theorem Papers.arxiv_2405_10763.walkWeight_def {V : Type*} {G : SimpleGraph V} (W : V → V → ℝ)
    {u v : V} (w : G.Walk u v) : walkWeight W w = (w.darts.map (fun d ↦ W d.fst d.snd)).sum := rfl

@[simp] theorem Papers.arxiv_2405_10763.walkWeight_nil {V : Type*} {G : SimpleGraph V}
    (W : V → V → ℝ) (u : V) : walkWeight W (SimpleGraph.Walk.nil : G.Walk u u) = 0 := rfl

@[simp] theorem Papers.arxiv_2405_10763.walkWeight_cons {V : Type*} {G : SimpleGraph V}
    (W : V → V → ℝ) {u v t : V} (hadj : G.Adj u v) (w : G.Walk v t) :
    walkWeight W (SimpleGraph.Walk.cons hadj w) = W u v + walkWeight W w := rfl

@[simp] theorem Papers.arxiv_2405_10763.walkWeight_append {V : Type*} {G : SimpleGraph V}
    (W : V → V → ℝ) {u v t : V} (w₁ : G.Walk u v) (w₂ : G.Walk v t) :
    walkWeight W (w₁.append w₂) = walkWeight W w₁ + walkWeight W w₂ := by
  rw [walkWeight_def, SimpleGraph.Walk.darts_append, List.map_append, List.sum_append]; rfl

theorem Papers.arxiv_2405_10763.walkWeight_nonneg {V : Type*} {G : SimpleGraph V} {W : V → V → ℝ}
    (hW : ∀ u v : V, G.Adj u v → 0 ≤ W u v) {u v : V} (w : G.Walk u v) : 0 ≤ walkWeight W w := by
  rw [walkWeight_def]; refine List.sum_nonneg fun x hx ↦ ?_
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx; exact hW d.fst d.snd d.adj

/-- Unnormalized Gibbs weight `exp (-β * E_W(π))` of a simple path `π : G.Path s t`. -/
noncomputable def Papers.arxiv_2405_10763.sawPathWeight
    {V : Type*} {G : SimpleGraph V} (W : V → V → ℝ) (β : ℝ) {s t : V} (π : G.Path s t) : ℝ :=
  Real.exp (-β * walkWeight W (π : G.Walk s t))

theorem Papers.arxiv_2405_10763.sawPathWeight_def {V : Type*} {G : SimpleGraph V}
    (W : V → V → ℝ) (β : ℝ) {s t : V} (π : G.Path s t) :
    sawPathWeight W β π = Real.exp (-β * walkWeight W (π : G.Walk s t)) := rfl

@[simp] theorem Papers.arxiv_2405_10763.sawPathWeight_zero {V : Type*} {G : SimpleGraph V}
    (W : V → V → ℝ) {s t : V} (π : G.Path s t) : sawPathWeight W 0 π = 1 := by
  simp [sawPathWeight_def]

/-- Partition function `Z(s, t) = ∑ π : G.Path s t, exp (-β * E_W(π))`. -/
noncomputable def Papers.arxiv_2405_10763.sawPartition
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (β : ℝ) (s t : V) : ℝ :=
  ∑ π : G.Path s t, sawPathWeight W β π

theorem Papers.arxiv_2405_10763.sawPartition_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (β : ℝ) (s t : V) :
    sawPartition G W β s t = ∑ π : G.Path s t, sawPathWeight W β π := rfl

theorem Papers.arxiv_2405_10763.sawPartition_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (β : ℝ) {s t : V} (hconn : Nonempty (G.Path s t)) :
    0 < sawPartition G W β s t :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨Classical.choice hconn, Finset.mem_univ _⟩

/-- Target weighted SAW Gibbs probability `P_β(π | s, t) = exp (-β * E_W(π)) / Z(s, t)` on
simple paths `π : G.Path s t` (`\eqref{eq:path_prob_fixed_W}`). -/
noncomputable def Papers.arxiv_2405_10763.sawGibbsProb {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (β : ℝ) {s t : V}
    (π : G.Path s t) : ℝ :=
  sawPathWeight W β π / sawPartition G W β s t

theorem Papers.arxiv_2405_10763.sawGibbsProb_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (β : ℝ) {s t : V} (π : G.Path s t) :
    sawGibbsProb G W β π = sawPathWeight W β π / sawPartition G W β s t := rfl

theorem Papers.arxiv_2405_10763.sawGibbsProb_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (β : ℝ) {s t : V} (π : G.Path s t) :
    0 < sawGibbsProb G W β π := div_pos (Real.exp_pos _) (sawPartition_pos G W β ⟨π⟩)

theorem Papers.arxiv_2405_10763.sum_sawGibbsProb_eq_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (β : ℝ) {s t : V}
    (hconn : Nonempty (G.Path s t)) : ∑ π : G.Path s t, sawGibbsProb G W β π = 1 := by
  simp_rw [sawGibbsProb_def]; rw [← Finset.sum_div, ← sawPartition_def]
  exact div_self (sawPartition_pos G W β hconn).ne'

/-- At `β = 0`, `sawGibbsProb` is the uniform distribution over all simple paths from `s` to `t`. -/
theorem Papers.arxiv_2405_10763.sawGibbsProb_zero_beta_uniform {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) {s t : V} (π : G.Path s t) :
    sawGibbsProb G W 0 π = 1 / (Fintype.card (G.Path s t) : ℝ) := by
  rw [sawGibbsProb_def, sawPathWeight_zero, sawPartition_def]; simp

/-- Weighted SAW target Gibbs measure on general walks `w : G.Walk s t`, enforcing the
self-avoiding constraint via an explicit `if w.IsPath then ... else 0` indicator
(`\eqref{eq:path_prob_fixed_W}`). -/
noncomputable def Papers.arxiv_2405_10763.walkSawGibbsProb {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (β : ℝ) {s t : V}
    (w : G.Walk s t) : ℝ := by
  classical
  exact if w.IsPath then Real.exp (-β * walkWeight W w) / sawPartition G W β s t else 0

theorem Papers.arxiv_2405_10763.walkSawGibbsProb_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (β : ℝ) {s t : V}
    (w : G.Walk s t) : 0 ≤ walkSawGibbsProb G W β w := by
  classical unfold walkSawGibbsProb; split_ifs
  · exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  · exact le_rfl

theorem Papers.arxiv_2405_10763.walkSawGibbsProb_of_isPath {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (β : ℝ) {s t : V}
    (w : G.Walk s t) (hw : w.IsPath) :
    walkSawGibbsProb G W β w = sawGibbsProb G W β ⟨w, hw⟩ := by
  classical unfold walkSawGibbsProb; split_ifs; rfl

theorem Papers.arxiv_2405_10763.walkSawGibbsProb_of_not_isPath {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (β : ℝ) {s t : V}
    (w : G.Walk s t) (hw : ¬ w.IsPath) : walkSawGibbsProb G W β w = 0 := by
  classical unfold walkSawGibbsProb; split_ifs; rfl

/-! ### Autoregressive SAW proposal process -/

/-- Admissible self-avoiding continuations from current vertex `x` to target `t` given previously
visited vertices `visited`: simple paths `R : G.Path x t` whose tail vertices all lie outside
`visited`. -/
abbrev Papers.arxiv_2405_10763.ValidSawSuffix {V : Type*} (G : SimpleGraph V)
    (visited : Finset V) (x t : V) : Type _ :=
  { R : G.Path x t // ∀ v ∈ (R : G.Walk x t).support.tail, v ∉ visited }

@[instance 10] noncomputable scoped instance Papers.arxiv_2405_10763.instFintypeValidSawSuffix
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (visited : Finset V)
    (x t : V) : Fintype (ValidSawSuffix G visited x t) := by classical exact inferInstance

private lemma Papers.arxiv_2405_10763.sum_validSawSuffix_congr_fintype {V : Type*}
    {G : SimpleGraph V} (visited : Finset V) (x t : V) {M : Type*} [AddCommMonoid M]
    (inst₁ inst₂ : Fintype (ValidSawSuffix G visited x t)) (f : ValidSawSuffix G visited x t → M) :
    @Finset.sum _ _ _ (@Finset.univ _ inst₁) f = @Finset.sum _ _ _ (@Finset.univ _ inst₂) f := by
  obtain rfl := Subsingleton.elim inst₁ inst₂; rfl

@[instance 10] noncomputable scoped instance Papers.arxiv_2405_10763.instFintypeValidFrom
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (visited : Finset V)
    (y t : V) : Fintype { R : G.Path y t // ∀ v ∈ (R : G.Walk y t).support, v ∉ visited } := by
  classical exact inferInstance

private lemma Papers.arxiv_2405_10763.sum_validFrom_congr_fintype {V : Type*}
    {G : SimpleGraph V} (visited : Finset V) (y t : V) {M : Type*} [AddCommMonoid M]
    (inst₁ inst₂ : Fintype { R : G.Path y t // ∀ v ∈ (R : G.Walk y t).support, v ∉ visited })
    (f : { R : G.Path y t // ∀ v ∈ (R : G.Walk y t).support, v ∉ visited } → M) :
    @Finset.sum _ _ _ (@Finset.univ _ inst₁) f = @Finset.sum _ _ _ (@Finset.univ _ inst₂) f := by
  obtain rfl := Subsingleton.elim inst₁ inst₂; rfl

private lemma Papers.arxiv_2405_10763.mem_classicalInsert {V : Type*} (x y : V) (s : Finset V) :
    y ∈ @insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) x s ↔ y = x ∨ y ∈ s := by
  classical simp

private lemma Papers.arxiv_2405_10763.classicalInsert_eq_insert {V : Type*} [DecidableEq V]
    (x : V) (s : Finset V) :
    @insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) x s = insert x s :=
  Finset.ext fun y ↦ by simp

/-- Remaining minimum path cost `V_t(y, visited)` from `y` to `t` in `G \ visited`: returns `⊤`
if no simple path from `y` to `t` has all vertices outside `visited`, and otherwise the minimum
`walkWeight W R` over all such paths. -/
noncomputable def Papers.arxiv_2405_10763.remMinCost
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (visited : Finset V) (y t : V) : WithTop ℝ := by
  classical
  exact if h : Nonempty { R : G.Path y t // ∀ v ∈ (R : G.Walk y t).support, v ∉ visited } then
    ((Finset.univ.image (fun R : { R : G.Path y t //
      ∀ v ∈ (R : G.Walk y t).support, v ∉ visited } ↦
        walkWeight W R.1.1)).min' ((Finset.univ_nonempty_iff.mpr h).image _) : ℝ)
  else ⊤

theorem Papers.arxiv_2405_10763.remMinCost_eq_top_iff
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (visited : Finset V) (y t : V) :
    remMinCost G W visited y t = ⊤ ↔
      ¬ ∃ R : G.Path y t, ∀ v ∈ (R : G.Walk y t).support, v ∉ visited := by
  classical unfold remMinCost; split_ifs with h
  · obtain ⟨R, hR⟩ := h; exact iff_of_false WithTop.coe_ne_top (not_not.mpr ⟨R, hR⟩)
  · exact iff_of_true rfl fun ⟨R, hR⟩ ↦ h ⟨R, hR⟩

theorem Papers.arxiv_2405_10763.remMinCost_ne_top_iff
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (visited : Finset V) (y t : V) :
    remMinCost G W visited y t ≠ ⊤ ↔
      ∃ R : G.Path y t, ∀ v ∈ (R : G.Walk y t).support, v ∉ visited := by
  rw [ne_eq, remMinCost_eq_top_iff, not_not]

theorem Papers.arxiv_2405_10763.remMinCost_le_of_mem
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (visited : Finset V) {y t : V} (R : G.Path y t)
    (hR : ∀ v ∈ (R : G.Walk y t).support, v ∉ visited) :
    remMinCost G W visited y t ≤ (walkWeight W R.1 : WithTop ℝ) := by
  classical unfold remMinCost; split_ifs with h
  · rw [WithTop.coe_le_coe]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ
      (⟨R, hR⟩ : { Q : G.Path y t // ∀ v ∈ (Q : G.Walk y t).support, v ∉ visited })))
  · exact False.elim (h ⟨R, hR⟩)

theorem Papers.arxiv_2405_10763.exists_walkWeight_eq_remMinCost
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (visited : Finset V) {y t : V} {Vmin : ℝ} (hV : remMinCost G W visited y t = (Vmin : ℝ)) :
    ∃ R : G.Path y t,
      (∀ v ∈ (R : G.Walk y t).support, v ∉ visited) ∧ walkWeight W R.1 = Vmin := by
  classical unfold remMinCost at hV; split_ifs at hV with hne
  · have hmem : Vmin ∈ Finset.univ.image (fun R : { R : G.Path y t //
        ∀ v ∈ (R : G.Walk y t).support, v ∉ visited } ↦ walkWeight W R.1.1) := by
      rw [← WithTop.coe_eq_coe.mp hV]; exact Finset.min'_mem _ _
    obtain ⟨⟨R, hR⟩, _, hwt⟩ := Finset.mem_image.mp hmem; exact ⟨R, hR, hwt⟩
  · exact False.elim (WithTop.top_ne_coe hV)

theorem Papers.arxiv_2405_10763.remMinCost_le_real
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (visited : Finset V) {y t : V} {Vmin : ℝ} (hV : remMinCost G W visited y t = (Vmin : ℝ))
    (R : G.Path y t) (hR : ∀ v ∈ (R : G.Walk y t).support, v ∉ visited) :
    Vmin ≤ walkWeight W R.1 := by
  have hle := remMinCost_le_of_mem G W visited R hR; rw [hV, WithTop.coe_le_coe] at hle; exact hle

/-- Unnormalized one-step transition weight for the autoregressive SAW proposal sampler:
`exp (-β * (W x y + V_t(y, visited)))` when `G.Adj x y`, `y ∉ visited`, and `V_t(y, visited) < ⊤`,
and `0` otherwise. -/
noncomputable def Papers.arxiv_2405_10763.sawStepWeight
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (β : ℝ) (visited : Finset V) (x y t : V) : ℝ := by
  classical
  exact if G.Adj x y ∧ y ∉ visited then
    match remMinCost G W visited y t with | ⊤ => 0 | (v : ℝ) => Real.exp (-β * (W x y + v))
  else 0

theorem Papers.arxiv_2405_10763.sawStepWeight_nonneg
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (β : ℝ) (visited : Finset V) (x y t : V) : 0 ≤ sawStepWeight G W β visited x y t := by
  classical unfold sawStepWeight; split_ifs
  · cases remMinCost G W visited y t <;> [exact le_rfl; exact (Real.exp_pos _).le]
  · exact le_rfl

theorem Papers.arxiv_2405_10763.sawStepWeight_of_remMinCost
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (β : ℝ) (visited : Finset V) {x y t : V} (hadj : G.Adj x y) (hy : y ∉ visited) {Vmin : ℝ}
    (hV : remMinCost G W visited y t = (Vmin : ℝ)) :
    sawStepWeight G W β visited x y t = Real.exp (-β * (W x y + Vmin)) := by
  classical unfold sawStepWeight; split_ifs with h
  · rw [hV]
  · exact False.elim (h ⟨hadj, hy⟩)

theorem Papers.arxiv_2405_10763.sawStepWeight_eq_zero_of_not
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (β : ℝ) (visited : Finset V) {x y t : V}
    (h : ¬ (G.Adj x y ∧ y ∉ visited ∧ remMinCost G W visited y t ≠ ⊤)) :
    sawStepWeight G W β visited x y t = 0 := by
  classical unfold sawStepWeight; split_ifs with h1
  · have htop : remMinCost G W visited y t = ⊤ := by by_contra hne; exact h ⟨h1.1, h1.2, hne⟩
    rw [htop]
  · rfl

/-- One-step normalization constant `Z(visited, x, t)` of the autoregressive SAW proposal. -/
noncomputable def Papers.arxiv_2405_10763.sawStepPartition
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (β : ℝ) (visited : Finset V) (x t : V) : ℝ :=
  ∑ y : V, sawStepWeight G W β visited x y t

theorem Papers.arxiv_2405_10763.sawStepPartition_pos
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (β : ℝ) (visited : Finset V) {x y t : V} (hadj : G.Adj x y) (hy : y ∉ visited)
    (hrem : remMinCost G W visited y t ≠ ⊤) : 0 < sawStepPartition G W β visited x t := by
  obtain ⟨Vmin, hV⟩ := WithTop.ne_top_iff_exists.mp hrem
  refine Finset.sum_pos' (fun z _ ↦ sawStepWeight_nonneg G W β visited x z t)
    ⟨y, Finset.mem_univ y, ?_⟩
  rw [sawStepWeight_of_remMinCost G W β visited hadj hy hV.symm]; exact Real.exp_pos _

/-- One-step conditional transition probability `q_β(y | visited, x, t)` of the autoregressive
SAW proposal sampler. -/
noncomputable def Papers.arxiv_2405_10763.sawStepProb
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (β : ℝ) (visited : Finset V) (x y t : V) : ℝ :=
  sawStepWeight G W β visited x y t / sawStepPartition G W β visited x t

theorem Papers.arxiv_2405_10763.sawStepProb_def
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (β : ℝ) (visited : Finset V) (x y t : V) :
    sawStepProb G W β visited x y t =
      sawStepWeight G W β visited x y t / sawStepPartition G W β visited x t := rfl

theorem Papers.arxiv_2405_10763.sawStepProb_pos
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (β : ℝ) (visited : Finset V) {x y t : V} (hadj : G.Adj x y) (hy : y ∉ visited)
    (hrem : remMinCost G W visited y t ≠ ⊤) : 0 < sawStepProb G W β visited x y t := by
  obtain ⟨Vmin, hV⟩ := WithTop.ne_top_iff_exists.mp hrem
  have hwt : 0 < sawStepWeight G W β visited x y t := by
    rw [sawStepWeight_of_remMinCost G W β visited hadj hy hV.symm]; exact Real.exp_pos _
  exact div_pos hwt (sawStepPartition_pos G W β visited hadj hy hrem)

theorem Papers.arxiv_2405_10763.sum_sawStepProb_eq_one
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (β : ℝ) (visited : Finset V) {x y t : V} (hadj : G.Adj x y) (hy : y ∉ visited)
    (hrem : remMinCost G W visited y t ≠ ⊤) : ∑ z : V, sawStepProb G W β visited x z t = 1 := by
  simp_rw [sawStepProb_def]; rw [← Finset.sum_div]
  exact div_self (sawStepPartition_pos G W β visited hadj hy hrem).ne'

private noncomputable def Papers.arxiv_2405_10763.validSawSuffixStepEquiv
    {V : Type*} (G : SimpleGraph V) {visited : Finset V} {x t : V}
    (hx : x ∈ visited) (hxt : x ≠ t) :
    ValidSawSuffix G visited x t ≃
      (y : { y : V // G.Adj x y ∧ y ∉ visited }) ×
        ValidSawSuffix G (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V))
          y.1 visited) y.1 t where
  toFun R := match R with
    | ⟨⟨p, hp⟩, hvis⟩ => match p with
      | .nil => False.elim (hxt rfl)
      | .cons (v := y) hadj w =>
        have hw_vis : ∀ v ∈ w.support, v ∉ visited := fun v hv ↦ hvis v (by
          rw [SimpleGraph.Walk.support_cons, List.tail_cons]; exact hv)
        have hy : y ∉ visited := hw_vis y (SimpleGraph.Walk.start_mem_support w)
        have hw_ins : ∀ v ∈ w.support.tail,
            v ∉ @insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) y visited := by
          intro v hv hmem; rw [mem_classicalInsert] at hmem
          rcases hmem with rfl | hmem
          · have hnodup : (v :: w.support.tail).Nodup := by
              rw [SimpleGraph.Walk.cons_tail_support]; exact hp.of_cons.support_nodup
            exact (List.nodup_cons.mp hnodup).1 hv
          · exact hw_vis v (List.mem_of_mem_tail hv) hmem
        ⟨⟨y, hadj, hy⟩, ⟨⟨w, hp.of_cons⟩, hw_ins⟩⟩
  invFun
    | ⟨⟨y, hadj, hy⟩, R'⟩ =>
      have hx_not : x ∉ (R'.1 : G.Walk y t).support := by
        intro hx_mem; rw [SimpleGraph.Walk.mem_support_iff] at hx_mem
        rcases hx_mem with rfl | hx_tail
        · exact hy hx
        · exact R'.2 x hx_tail ((mem_classicalInsert y x visited).mpr (Or.inr hx))
      have hpath : (SimpleGraph.Walk.cons hadj R'.1.1).IsPath :=
        (SimpleGraph.Walk.cons_isPath_iff hadj R'.1.1).mpr ⟨R'.1.2, hx_not⟩
      have hvis : ∀ v ∈ (SimpleGraph.Walk.cons hadj R'.1.1).support.tail, v ∉ visited := by
        intro v hv
        rw [SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.mem_support_iff] at hv
        rcases hv with rfl | hv_tail
        · exact hy
        · exact fun hmem ↦ R'.2 v hv_tail ((mem_classicalInsert y v visited).mpr (Or.inr hmem))
      ⟨⟨SimpleGraph.Walk.cons hadj R'.1.1, hpath⟩, hvis⟩
  left_inv R := by
    rcases R with ⟨⟨p, hp⟩, hvis⟩
    cases p with | nil => exact False.elim (hxt rfl) | cons => rfl
  right_inv := by rintro ⟨⟨_, _, _⟩, ⟨⟨_, _⟩, _⟩⟩; rfl

private def Papers.arxiv_2405_10763.pathEquivValidSawSuffix
    {V : Type*} (G : SimpleGraph V) (s t : V) :
    G.Path s t ≃ ValidSawSuffix G {s} s t where
  toFun π := ⟨π, fun v hv hmem ↦ by
    rw [Finset.mem_singleton] at hmem; rcases hmem with rfl
    have hnodup : (v :: (π : G.Walk v t).support.tail).Nodup := by
      rw [SimpleGraph.Walk.cons_tail_support]; exact π.nodup_support
    exact (List.nodup_cons.mp hnodup).1 hv⟩
  invFun R := R.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- Auxiliary structural recursion computing the autoregressive joint proposal probability along
a walk `w : G.Walk u t` starting with visited vertex set `visited`. -/
noncomputable def Papers.arxiv_2405_10763.walkProposalProb
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (β : ℝ) (visited : Finset V) :
    {u t : V} → G.Walk u t → ℝ
  | _, _, .nil => 1
  | u, t, .cons (v := y) _ w =>
      sawStepProb G W β visited u y t * walkProposalProb G W β
        (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) y visited) w

/-- Autoregressive joint proposal probability `Q_β(π | s, t)` of sampling simple path
`π : G.Path s t`, defined by structural recursion along `π`. -/
noncomputable def Papers.arxiv_2405_10763.sawProposalProb
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (β : ℝ) {s t : V} (π : G.Path s t) : ℝ :=
  walkProposalProb G W β {s} (π : G.Walk s t)

@[simp] theorem Papers.arxiv_2405_10763.sawProposalProb_nil
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (β : ℝ) (t : V) :
    sawProposalProb G W β (SimpleGraph.Path.nil : G.Path t t) = 1 := rfl

theorem Papers.arxiv_2405_10763.sawProposalProb_cons
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (β : ℝ) {s y t : V}
    (hadj : G.Adj s y) (w : G.Walk y t) (hw : (SimpleGraph.Walk.cons hadj w).IsPath) :
    sawProposalProb G W β ⟨SimpleGraph.Walk.cons hadj w, hw⟩ =
      sawStepProb G W β {s} s y t * walkProposalProb G W β (insert y {s}) w := by
  rw [sawProposalProb, walkProposalProb, classicalInsert_eq_insert]

private lemma Papers.arxiv_2405_10763.walkProposalProb_eq_prod
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (β : ℝ) :
    ∀ {u t : V} (visited : Finset V), u ∈ visited → ∀ (w : G.Walk u t),
      walkProposalProb G W β visited w =
        ∏ k : Fin w.length,
          sawStepProb G W β (visited ∪ (w.support.take (k.1 + 1)).toFinset)
            (w.getVert k.1) (w.getVert (k.1 + 1)) t
  | _, _, _, _, .nil => by rw [walkProposalProb, SimpleGraph.Walk.length_nil, Fin.prod_univ_zero]
  | u, t, visited, hu, .cons (v := y) hadj w' => by
      rw [walkProposalProb, classicalInsert_eq_insert,
        walkProposalProb_eq_prod G W β (insert y visited) (Finset.mem_insert_self y visited) w',
        SimpleGraph.Walk.length_cons, Fin.prod_univ_succ]
      simp only [Fin.val_zero, zero_add, Fin.val_succ]
      have htake0 : ((SimpleGraph.Walk.cons hadj w').support.take 1).toFinset = {u} := by
        rw [SimpleGraph.Walk.support_cons, ← SimpleGraph.Walk.cons_tail_support w',
          List.take_succ_cons, List.take_zero]; simp
      have hvis0 :
          visited ∪ ((SimpleGraph.Walk.cons hadj w').support.take 1).toFinset = visited := by
        rw [htake0]; exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hu)
      rw [hvis0, SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ,
        SimpleGraph.Walk.getVert_zero]
      refine congrArg (sawStepProb G W β visited u y t * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
      have hy_mem : y ∈ (w'.support.take (j.1 + 1)).toFinset := by
        rw [← SimpleGraph.Walk.cons_tail_support w', List.take_succ_cons, List.mem_toFinset]
        exact List.mem_cons_self
      have hvis_j :
          insert y visited ∪ (w'.support.take (j.1 + 1)).toFinset =
            visited ∪ ((SimpleGraph.Walk.cons hadj w').support.take (j.1 + 2)).toFinset := by
        rw [SimpleGraph.Walk.support_cons, List.take_succ_cons, List.toFinset_cons]
        ext z; simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ((rfl | hz) | hz) <;> [exact Or.inr (Or.inr hy_mem); exact Or.inl hz;
            exact Or.inr (Or.inr hz)]
        · rintro (hz | rfl | hz) <;> [exact Or.inl (Or.inr hz); exact Or.inl (Or.inr hu);
            exact Or.inr hz]
      rw [hvis_j]; simp [SimpleGraph.Walk.getVert_cons_succ]

/-- Product-over-steps characterization of `sawProposalProb`: `sawProposalProb G W β π` equals the
product over steps `k : Fin π.1.length` of `sawStepProb` conditioned on the prefix vertex set
`(π.1.support.take (k + 1)).toFinset`. -/
theorem Papers.arxiv_2405_10763.sawProposalProb_eq_prod
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (β : ℝ) {s t : V} (π : G.Path s t) :
    sawProposalProb G W β π =
      ∏ k : Fin (π : G.Walk s t).length,
        sawStepProb G W β ((π : G.Walk s t).support.take (k.1 + 1)).toFinset
          ((π : G.Walk s t).getVert k.1) ((π : G.Walk s t).getVert (k.1 + 1)) t := by
  rw [sawProposalProb, walkProposalProb_eq_prod G W β {s} (Finset.mem_singleton_self s) π.1]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hs_mem : s ∈ ((π : G.Walk s t).support.take (k.1 + 1)).toFinset := by
    rw [← SimpleGraph.Walk.cons_tail_support (π : G.Walk s t), List.take_succ_cons,
      List.mem_toFinset]
    exact List.mem_cons_self
  rw [Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hs_mem)]

private lemma Papers.arxiv_2405_10763.walkProposalProb_pos
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (β : ℝ) :
    ∀ {u t : V} (visited : Finset V) (w : G.Walk u t), w.IsPath →
      (∀ v ∈ w.support.tail, v ∉ visited) → 0 < walkProposalProb G W β visited w
  | _, _, _, .nil, _, _ => by simp [walkProposalProb]
  | u, t, visited, .cons (v := y) hadj w', hw, hvis => by
      rw [walkProposalProb]
      have hw'_vis : ∀ v ∈ w'.support, v ∉ visited := by
        simpa [SimpleGraph.Walk.support_cons] using hvis
      have hy : y ∉ visited := hw'_vis y (SimpleGraph.Walk.start_mem_support w')
      have hrem : remMinCost G W visited y t ≠ ⊤ :=
        (remMinCost_ne_top_iff G W visited y t).mpr ⟨⟨w', hw.of_cons⟩, hw'_vis⟩
      have htail_ins : ∀ v ∈ w'.support.tail,
          v ∉ @insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) y visited := by
        intro v hv hmem; rw [mem_classicalInsert] at hmem
        rcases hmem with rfl | hmem
        · have hnodup : (v :: w'.support.tail).Nodup := by
            rw [SimpleGraph.Walk.cons_tail_support]; exact hw.of_cons.support_nodup
          exact (List.nodup_cons.mp hnodup).1 hv
        · exact hw'_vis v (List.mem_of_mem_tail hv) hmem
      exact mul_pos (sawStepProb_pos G W β visited hadj hy hrem)
        (walkProposalProb_pos G W β
          (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) y visited)
          w' hw.of_cons htail_ins)

/-- Every simple path `π : G.Path s t` has strictly positive proposal probability under
`sawProposalProb` (there are zero dead ends along any simple path). -/
theorem Papers.arxiv_2405_10763.sawProposalProb_pos
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (β : ℝ) {s t : V} (π : G.Path s t) : 0 < sawProposalProb G W β π := by
  rw [sawProposalProb]
  refine walkProposalProb_pos G W β {s} π.1 π.2 fun v hv hmem ↦ ?_
  rw [Finset.mem_singleton] at hmem; rcases hmem with rfl
  have hnodup : (v :: (π : G.Walk v t).support.tail).Nodup := by
    rw [SimpleGraph.Walk.cons_tail_support]; exact π.nodup_support
  exact (List.nodup_cons.mp hnodup).1 hv

private lemma Papers.arxiv_2405_10763.sum_walkProposalProb_eq_one
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (β : ℝ) :
    ∀ (n : ℕ) (visited : Finset V) (x t : V),
      Fintype.card V - visited.card ≤ n → x ∈ visited →
      Nonempty (ValidSawSuffix G visited x t) →
      ∑ R : ValidSawSuffix G visited x t, walkProposalProb G W β visited R.1.1 = 1 := by
  classical intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro visited x t hn hx hne
    by_cases hxt : x = t
    · subst hxt; obtain ⟨R₀⟩ := hne
      have hsub : ∀ R : ValidSawSuffix G visited x x, R = R₀ := fun R ↦
        Subtype.ext ((SimpleGraph.Path.loop_eq R.1).trans (SimpleGraph.Path.loop_eq R₀.1).symm)
      have huniv : (Finset.univ : Finset (ValidSawSuffix G visited x x)) = {R₀} := by
        ext R; simp [hsub R]
      rw [sum_validSawSuffix_congr_fintype visited x x _ inferInstance, huniv,
        Finset.sum_singleton, SimpleGraph.Path.loop_eq R₀.1]; rfl
    · let e := validSawSuffixStepEquiv G hx hxt
      let ins : V → Finset V → Finset V :=
        @insert V (Finset V) (@Finset.instInsert V (Classical.decEq V))
      let instY : Fintype { y : V // G.Adj x y ∧ y ∉ visited } := Fintype.ofFinite _
      let instP : Fintype ((y : { y : V // G.Adj x y ∧ y ∉ visited }) ×
        ValidSawSuffix G (ins y.1 visited) y.1 t) :=
        @Sigma.instFintype _ _
          (fun y ↦ instFintypeValidSawSuffix G (ins y.1 visited) y.1 t) instY
      have hsum_sigma :
          (∑ R : ValidSawSuffix G visited x t, walkProposalProb G W β visited R.1.1) =
            ∑ y : { y : V // G.Adj x y ∧ y ∉ visited },
              sawStepProb G W β visited x y.1 t *
                ∑ R' : ValidSawSuffix G (ins y.1 visited) y.1 t,
                  walkProposalProb G W β (ins y.1 visited) R'.1.1 := by
        rw [sum_validSawSuffix_congr_fintype visited x t _ inferInstance,
          @Fintype.sum_equiv _ _ ℝ inferInstance instP _ e
            (fun R ↦ walkProposalProb G W β visited R.1.1)
            (fun p ↦ sawStepProb G W β visited x p.1.1 t *
              walkProposalProb G W β (ins p.1.1 visited) p.2.1.1)
            (by rintro ⟨⟨p, hp⟩, hvis⟩; cases p with
              | nil => exact False.elim (hxt rfl) | cons => rfl),
          @Fintype.sum_sigma { y : V // G.Adj x y ∧ y ∉ visited }
            (fun y ↦ ValidSawSuffix G (ins y.1 visited) y.1 t) ℝ
            instY (fun y ↦ instFintypeValidSawSuffix G (ins y.1 visited) y.1 t)
            inferInstance _]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        dsimp only; rw [← Finset.mul_sum]
      have hinner : ∀ y : { y : V // G.Adj x y ∧ y ∉ visited },
          sawStepProb G W β visited x y.1 t *
            (∑ R' : ValidSawSuffix G (ins y.1 visited) y.1 t,
              walkProposalProb G W β (ins y.1 visited) R'.1.1) =
            sawStepProb G W β visited x y.1 t := by
        rintro ⟨y, hadj, hy⟩
        by_cases hne_y : Nonempty (ValidSawSuffix G (ins y visited) y t)
        · have hcard_lt : Fintype.card V - (ins y visited).card < n := by
            have hle : (ins y visited).card ≤ Fintype.card V := Finset.card_le_univ _
            rw [@Finset.card_insert_of_notMem V visited y (Classical.decEq V) hy] at hle ⊢
            omega
          have h1 := ih _ hcard_lt (ins y visited) y t le_rfl
            ((mem_classicalInsert y y visited).mpr (Or.inl rfl)) hne_y
          rw [sum_validSawSuffix_congr_fintype (ins y visited) y t _ inferInstance, h1, mul_one]
        · have htop : remMinCost G W visited y t = ⊤ := by
            rw [remMinCost_eq_top_iff]; rintro ⟨Q, hQ⟩
            refine hne_y ⟨⟨Q, fun v hv hmem ↦ ?_⟩⟩
            rw [mem_classicalInsert] at hmem; rcases hmem with rfl | hmem
            · have hnodup : (v :: (Q : G.Walk v t).support.tail).Nodup := by
                rw [SimpleGraph.Walk.cons_tail_support]; exact Q.nodup_support
              exact (List.nodup_cons.mp hnodup).1 hv
            · exact hQ v (List.mem_of_mem_tail hv) hmem
          rw [sawStepProb_def, sawStepWeight_eq_zero_of_not G W β visited (fun h ↦ h.2.2 htop),
            zero_div, zero_mul]
      rw [hsum_sigma]; simp_rw [hinner]
      obtain ⟨R₀⟩ := hne; obtain ⟨⟨y₀, hadj₀, hy₀⟩, R'₀⟩ := e R₀
      have hrem₀ : remMinCost G W visited y₀ t ≠ ⊤ := by
        rw [remMinCost_ne_top_iff]; refine ⟨R'₀.1, fun v hv ↦ ?_⟩
        rw [SimpleGraph.Walk.mem_support_iff] at hv; rcases hv with rfl | hv
        · exact hy₀
        · exact fun hmem ↦ R'₀.2 v hv ((mem_classicalInsert y₀ v visited).mpr (Or.inr hmem))
      have hstep_zero : ∀ z : V, ¬ (G.Adj x z ∧ z ∉ visited) →
          sawStepProb G W β visited x z t = 0 := fun z hz ↦ by
        rw [sawStepProb_def,
          sawStepWeight_eq_zero_of_not G W β visited (fun h ↦ hz ⟨h.1, h.2.1⟩), zero_div]
      let decP : DecidablePred (fun z : V ↦ G.Adj x z ∧ z ∉ visited) :=
        fun _ ↦ Classical.propDecidable _
      let S := @Finset.filter V (fun z : V ↦ G.Adj x z ∧ z ∉ visited) decP Finset.univ
      calc
        (@Finset.sum _ _ _ (@Finset.univ _ instY)
            (fun y : { y : V // G.Adj x y ∧ y ∉ visited } ↦ sawStepProb G W β visited x y.1 t))
          = ∑ y ∈ S, sawStepProb G W β visited x y t := by
              symm
              exact @Finset.sum_subtype V ℝ inferInstance
                (fun z : V ↦ G.Adj x z ∧ z ∉ visited) instY S
                (fun z ↦ (@Finset.mem_filter V _ decP Finset.univ z).trans
                  (and_iff_right (@Finset.mem_univ V inferInstance z)))
                (fun z ↦ sawStepProb G W β visited x z t)
        _ = ∑ z : V, sawStepProb G W β visited x z t :=
              @Finset.sum_filter_of_ne V ℝ Finset.univ inferInstance
                (fun z ↦ sawStepProb G W β visited x z t)
                (fun z : V ↦ G.Adj x z ∧ z ∉ visited) decP
                (fun z _ hne_z ↦ by_contra fun hz ↦ hne_z (hstep_zero z hz))
        _ = 1 := sum_sawStepProb_eq_one G W β visited hadj₀ hy₀ hrem₀

/-- Exact normalization of the autoregressive SAW proposal distribution: whenever `s` and `t` are
connected by at least one simple path, `∑ π : G.Path s t, sawProposalProb G W β π = 1`. -/
theorem Papers.arxiv_2405_10763.sum_sawProposalProb_eq_one
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (β : ℝ) {s t : V} (hconn : Nonempty (G.Path s t)) :
    ∑ π : G.Path s t, sawProposalProb G W β π = 1 := by
  classical
  let e := pathEquivValidSawSuffix G s t
  have hne : Nonempty (ValidSawSuffix G {s} s t) := ⟨e (Classical.choice hconn)⟩
  have hsum :
      (∑ π : G.Path s t, sawProposalProb G W β π) =
        ∑ R : ValidSawSuffix G {s} s t, walkProposalProb G W β {s} R.1.1 :=
    Fintype.sum_equiv e (fun π ↦ sawProposalProb G W β π)
      (fun R ↦ walkProposalProb G W β {s} R.1.1) (fun _ ↦ rfl)
  rw [hsum]
  exact sum_walkProposalProb_eq_one G W β (Fintype.card V - ({s} : Finset V).card)
    {s} s t le_rfl (Finset.mem_singleton_self s) hne

/-- Numerical log-sum-exp shift invariance: shifting all energies by an arbitrary constant `c`
leaves normalized Boltzmann weights unchanged. -/
theorem Papers.arxiv_2405_10763.boltzmannWeights_shift {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (c : ℝ) (i : ι) : Real.exp (-f i) / ∑ j ∈ s, Real.exp (-f j) =
      Real.exp (-(f i - c)) / ∑ j ∈ s, Real.exp (-(f j - c)) := by
  have hterm : ∀ j : ι, Real.exp (-(f j - c)) = Real.exp c * Real.exp (-f j) := fun j ↦ by
    rw [show -(f j - c) = c + -f j by ring, Real.exp_add]
  simp_rw [hterm, ← Finset.mul_sum]; rw [mul_div_mul_left _ _ (Real.exp_pos c).ne']

/-- Log-sum-exp normalization splitting off a reference element `i₀ ∈ s`. -/
theorem Papers.arxiv_2405_10763.boltzmannWeights_shift_min {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) {i₀ : ι} (hi₀ : i₀ ∈ s) (i : ι) :
    Real.exp (-f i) / ∑ j ∈ s, Real.exp (-f j) =
      Real.exp (-(f i - f i₀)) / (1 + ∑ j ∈ s.erase i₀, Real.exp (-(f j - f i₀))) := by
  rw [boltzmannWeights_shift s f (f i₀) i, ← Finset.add_sum_erase _ _ hi₀]; simp

/-! ### Metropolis-Hastings SAW sampler detailed balance and stationarity -/

/-- Metropolis-Hastings acceptance probability `min 1 ((p y * q x) / (p x * q y))` for
proposing `y` from state `x` under target distribution `p` and independent proposal `q`. -/
noncomputable def Papers.arxiv_2405_10763.mhAcceptProb {α : Type*} (p q : α → ℝ) (x y : α) : ℝ :=
  min 1 ((p y * q x) / (p x * q y))

theorem Papers.arxiv_2405_10763.mhAcceptProb_nonneg {α : Type*} {p q : α → ℝ}
    (hp : ∀ z : α, 0 ≤ p z) (hq : ∀ z : α, 0 ≤ q z) (x y : α) : 0 ≤ mhAcceptProb p q x y :=
  le_min zero_le_one (div_nonneg (mul_nonneg (hp y) (hq x)) (mul_nonneg (hp x) (hq y)))

/-- Metropolis-Hastings transition kernel `K(x, y)` for target weights `p` and independent
proposal distribution `q` on a finite state space `α`. -/
noncomputable def Papers.arxiv_2405_10763.mhKernel
    {α : Type*} [Fintype α] (p q : α → ℝ) (x y : α) : ℝ := by
  classical
  exact q y * mhAcceptProb p q x y +
    if y = x then ∑ z : α, q z * (1 - mhAcceptProb p q x z) else 0

theorem Papers.arxiv_2405_10763.mhKernel_nonneg
    {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ z : α, 0 ≤ p z) (hq : ∀ z : α, 0 ≤ q z) (x y : α) : 0 ≤ mhKernel p q x y := by
  classical unfold mhKernel
  refine add_nonneg (mul_nonneg (hq y) (mhAcceptProb_nonneg hp hq x y)) ?_
  split_ifs
  · exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (hq z) (sub_nonneg.mpr (min_le_left _ _))
  · exact le_rfl

theorem Papers.arxiv_2405_10763.sum_mhKernel_eq_one
    {α : Type*} [Fintype α] (p : α → ℝ) {q : α → ℝ} (hq_sum : ∑ z : α, q z = 1) (x : α) :
    ∑ y : α, mhKernel p q x y = 1 := by
  classical simp_rw [mhKernel, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)
    (fun y _ hyx ↦ (@ite_eq_right_iff ℝ (y = x) (Classical.propDecidable _) _ 0).mpr
      fun h ↦ False.elim (hyx h)),
    (@ite_eq_left_iff ℝ (x = x) (Classical.propDecidable _) _ 0).mpr
      fun h ↦ False.elim (h rfl),
    ← Finset.sum_add_distrib]
  simp_rw [show ∀ y : α, q y * mhAcceptProb p q x y + q y * (1 - mhAcceptProb p q x y) = q y
    from fun y ↦ by ring, hq_sum]

private lemma Papers.arxiv_2405_10763.mul_min_one_div_eq_min
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a * min 1 (b / a) = min a b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [hb]
  · by_cases hba : b ≤ a
    · have hle1 : b / a ≤ 1 := (div_le_one ha_pos).mpr hba
      rw [min_eq_right hle1, min_eq_right hba, mul_div_cancel₀ _ ha_pos.ne']
    · have hab : a ≤ b := le_of_not_ge hba
      rw [min_eq_left ((one_le_div ha_pos).mpr hab), min_eq_left hab, mul_one]

theorem Papers.arxiv_2405_10763.mhKernel_detailed_balance
    {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ z : α, 0 ≤ p z) (hq : ∀ z : α, 0 ≤ q z) (x y : α) :
    p x * mhKernel p q x y = p y * mhKernel p q y x := by
  classical
  by_cases hxy : x = y
  · subst hxy; rfl
  · have hyx : y ≠ x := fun h ↦ hxy h.symm
    unfold mhKernel; split_ifs with h2
    · exact False.elim (hyx h2)
    · rw [add_zero, add_zero, ← mul_assoc, ← mul_assoc, mhAcceptProb, mhAcceptProb,
        mul_min_one_div_eq_min (mul_nonneg (hp x) (hq y)) (mul_nonneg (hp y) (hq x)),
        mul_min_one_div_eq_min (mul_nonneg (hp y) (hq x)) (mul_nonneg (hp x) (hq y)), min_comm]

theorem Papers.arxiv_2405_10763.mhKernel_stationary
    {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ z : α, 0 ≤ p z) (hq : ∀ z : α, 0 ≤ q z) (hq_sum : ∑ z : α, q z = 1) (y : α) :
    ∑ x : α, p x * mhKernel p q x y = p y := by
  rw [Finset.sum_congr rfl fun x _ ↦ mhKernel_detailed_balance hp hq x y,
    ← Finset.mul_sum, sum_mhKernel_eq_one p hq_sum y, mul_one]

/-- Equivalence between `mhAcceptProb (sawGibbsProb G W β) (sawProposalProb G W β) π π'` and
`min 1 (exp (log Q(π) - log Q(π') - β * (E_W(π') - E_W(π))))`. -/
theorem Papers.arxiv_2405_10763.saw_mhAcceptProb_eq_min_exp
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (β : ℝ) {s t : V} (π π' : G.Path s t) :
    mhAcceptProb (sawGibbsProb G W β) (sawProposalProb G W β) π π' =
      min 1 (Real.exp (Real.log (sawProposalProb G W β π) -
        Real.log (sawProposalProb G W β π') -
        β * (walkWeight W (π' : G.Walk s t) - walkWeight W (π : G.Walk s t)))) := by
  unfold mhAcceptProb; congr 1
  have hq : 0 < sawProposalProb G W β π := sawProposalProb_pos G W β π
  have hq' : 0 < sawProposalProb G W β π' := sawProposalProb_pos G W β π'
  have hZ : sawPartition G W β s t ≠ 0 := (sawPartition_pos G W β ⟨π⟩).ne'
  rw [sawGibbsProb_def, sawGibbsProb_def, sawPathWeight_def, sawPathWeight_def]
  rw [show Real.log (sawProposalProb G W β π) - Real.log (sawProposalProb G W β π') -
      β * (walkWeight W (π' : G.Walk s t) - walkWeight W (π : G.Walk s t)) =
      (Real.log (sawProposalProb G W β π) + -β * walkWeight W (π' : G.Walk s t)) -
        (Real.log (sawProposalProb G W β π') + -β * walkWeight W (π : G.Walk s t)) by ring]
  rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hq, Real.exp_log hq']
  field_simp [hZ]

/-- Detailed balance of the Metropolis-Hastings SAW sampler with respect to
`sawGibbsProb G W β`. -/
theorem Papers.arxiv_2405_10763.saw_mh_detailed_balance {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (β : ℝ) {s t : V}
    (π π' : G.Path s t) :
    sawGibbsProb G W β π * mhKernel (sawGibbsProb G W β) (sawProposalProb G W β) π π' =
      sawGibbsProb G W β π' * mhKernel (sawGibbsProb G W β) (sawProposalProb G W β) π' π :=
  mhKernel_detailed_balance
    (fun p ↦ (sawGibbsProb_pos G W β p).le) (fun p ↦ (sawProposalProb_pos G W β p).le) π π'

/-- Stationarity of `sawGibbsProb G W β` under the Metropolis-Hastings SAW transition kernel. -/
theorem Papers.arxiv_2405_10763.saw_mh_stationary {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (β : ℝ) {s t : V} (π' : G.Path s t) :
    ∑ π : G.Path s t,
      sawGibbsProb G W β π * mhKernel (sawGibbsProb G W β) (sawProposalProb G W β) π π' =
      sawGibbsProb G W β π' :=
  mhKernel_stationary (fun p ↦ (sawGibbsProb_pos G W β p).le)
    (fun p ↦ (sawProposalProb_pos G W β p).le) (sum_sawProposalProb_eq_one G W β ⟨π'⟩) π'

/-! ### High-`β` expansion and `β → ∞` limit -/

/-- Unnormalized target Gibbs weight of all self-avoiding continuations from `x` to `t` whose
next vertex is `y`, given visited vertex set `visited`. -/
noncomputable def Papers.arxiv_2405_10763.sawCondWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (β : ℝ) (visited : Finset V)
    (x y t : V) : ℝ := by
  classical
  exact if G.Adj x y ∧ y ∉ visited then
    ∑ R : { R : G.Path y t // ∀ v ∈ (R : G.Walk y t).support, v ∉ visited },
      Real.exp (-β * (W x y + walkWeight W R.1.1))
  else 0

/-- Conditional partition function `Z(visited, x, t)` normalizing the next-step conditional Gibbs
distribution of the target weighted SAW measure. -/
noncomputable def Papers.arxiv_2405_10763.sawCondPartition {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (β : ℝ) (visited : Finset V)
    (x t : V) : ℝ :=
  ∑ y : V, sawCondWeight G W β visited x y t

/-- Exact conditional next-step probability `P_β(π_{k+1} = y | π_{:k}, s, t)` under the target
weighted SAW Gibbs measure. -/
noncomputable def Papers.arxiv_2405_10763.sawConditional {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (β : ℝ) (visited : Finset V)
    (x y t : V) : ℝ :=
  sawCondWeight G W β visited x y t / sawCondPartition G W β visited x t

theorem Papers.arxiv_2405_10763.sawConditional_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (β : ℝ) (visited : Finset V) (x y t : V) :
    sawConditional G W β visited x y t =
      sawCondWeight G W β visited x y t / sawCondPartition G W β visited x t := rfl

private lemma Papers.arxiv_2405_10763.walk_append_left_cancel {V : Type*} {G : SimpleGraph V}
    {u v w : V} {p : G.Walk u v} {q₁ q₂ : G.Walk v w} (h : p.append q₁ = p.append q₂) :
    q₁ = q₂ := by
  induction p with
  | nil => exact h
  | cons _ _ ih =>
      simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.cons.injEq,
        heq_eq_eq, true_and] at h
      exact ih h

/-- Concatenation of a prefix path `P : G.Path s x` with a valid suffix `R`. -/
def Papers.arxiv_2405_10763.prefixExtensionPath {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s x : V} (t : V) (P : G.Path s x)
    (R : ValidSawSuffix G (P : G.Walk s x).support.toFinset x t) : G.Path s t where
  val := (P : G.Walk s x).append (R.1 : G.Walk x t)
  property := by
    rw [SimpleGraph.Walk.isPath_append]
    exact ⟨P.2, R.1.2.tail, fun v hvP hvR ↦ R.2 v hvR (List.mem_toFinset.mpr hvP)⟩

private lemma Papers.arxiv_2405_10763.prefixExtensionPath_injective {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {s x : V} (t : V) (P : G.Path s x) :
    Function.Injective (prefixExtensionPath t P) := fun R₁ R₂ h ↦
  Subtype.ext (Subtype.ext
    (@walk_append_left_cancel V G s x t P.1 R₁.1.1 R₂.1.1 (congrArg Subtype.val h)))

/-- Concatenation of a prefix path `P : G.Path s x`, edge `x ~ y`, and suffix avoiding `P`. -/
def Papers.arxiv_2405_10763.prefixStepExtensionPath
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s x y : V} (t : V)
    (P : G.Path s x) (hadj : G.Adj x y)
    (R : { R : G.Path y t //
      ∀ v ∈ (R : G.Walk y t).support, v ∉ (P : G.Walk s x).support.toFinset }) :
    G.Path s t where
  val := (P : G.Walk s x).append (SimpleGraph.Walk.cons hadj (R.1 : G.Walk y t))
  property := by
    rw [SimpleGraph.Walk.isPath_append]
    refine ⟨P.2, by simp, fun v hvP hvR ↦ ?_⟩
    rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hvR
    exact R.2 v hvR (List.mem_toFinset.mpr hvP)

private lemma Papers.arxiv_2405_10763.prefixStepExtensionPath_injective
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s x y : V} (t : V)
    (P : G.Path s x) (hadj : G.Adj x y) :
    Function.Injective (prefixStepExtensionPath t P hadj) := by
  intro R₁ R₂ h
  have hw := @walk_append_left_cancel V G s x t P.1
    (SimpleGraph.Walk.cons hadj R₁.1.1) (SimpleGraph.Walk.cons hadj R₂.1.1)
    (congrArg Subtype.val h)
  simp only [SimpleGraph.Walk.cons.injEq, heq_eq_eq, true_and] at hw
  exact Subtype.ext (Subtype.ext hw)

/-- Bridge identity connecting `sawConditional` to the Bayesian conditional probability under
`sawGibbsProb` given a prefix `P : G.Path s x` (`x ≠ t`). -/
theorem Papers.arxiv_2405_10763.sawConditional_eq_gibbs_ratio
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (β : ℝ) {s x y t : V} (P : G.Path s x) (hxt : x ≠ t)
    (hadj : G.Adj x y) (hy : y ∉ (P : G.Walk s x).support.toFinset) :
    (∑ π ∈ Finset.univ.filter (fun π : G.Path s t ↦
        ∃ R : { R : G.Path y t //
          ∀ v ∈ (R : G.Walk y t).support, v ∉ (P : G.Walk s x).support.toFinset },
          prefixStepExtensionPath t P hadj R = π), sawGibbsProb G W β π) /
      (∑ π ∈ Finset.univ.filter (fun π : G.Path s t ↦
        ∃ R : ValidSawSuffix G (P : G.Walk s x).support.toFinset x t,
          prefixExtensionPath t P R = π), sawGibbsProb G W β π) =
      sawConditional G W β (P : G.Walk s x).support.toFinset x y t := by
  by_cases hconn : Nonempty (G.Path s t)
  · set visited := (P : G.Walk s x).support.toFinset
    have hx : x ∈ visited := List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support P.1)
    let c : ℝ := Real.exp (-β * walkWeight W P.1) / sawPartition G W β s t
    have hc_ne : c ≠ 0 := (div_pos (Real.exp_pos _) (sawPartition_pos G W β hconn)).ne'
    have hstep_wt : ∀ (z : V) (hadj_z : G.Adj x z) (R : G.Path z t)
        (hp : (P.1.append (SimpleGraph.Walk.cons hadj_z R.1)).IsPath),
        sawGibbsProb G W β ⟨P.1.append (SimpleGraph.Walk.cons hadj_z R.1), hp⟩ =
          c * Real.exp (-β * (W x z + walkWeight W R.1)) := by
      intro z hadj_z R hp; rw [sawGibbsProb_def, sawPathWeight_def]
      change Real.exp (-β * walkWeight W (P.1.append (SimpleGraph.Walk.cons hadj_z R.1))) /
          sawPartition G W β s t =
        (Real.exp (-β * walkWeight W P.1) / sawPartition G W β s t) *
          Real.exp (-β * (W x z + walkWeight W R.1))
      rw [walkWeight_append, walkWeight_cons, mul_add, Real.exp_add]; ring
    have hnum :
        (∑ π ∈ Finset.univ.image (prefixStepExtensionPath t P hadj), sawGibbsProb G W β π) =
          c * sawCondWeight G W β visited x y t := by
      rw [Finset.sum_image (fun R₁ _ R₂ _ h ↦ prefixStepExtensionPath_injective t P hadj h)]
      unfold sawCondWeight; split_ifs with h
      · rw [sum_validFrom_congr_fintype visited y t _ inferInstance, Finset.mul_sum]
        exact Finset.sum_congr rfl fun R _ ↦ hstep_wt y hadj R.1 _
      · exact False.elim (h ⟨hadj, hy⟩)
    let e := validSawSuffixStepEquiv G hx hxt
    have hden :
        (∑ π ∈ Finset.univ.image (prefixExtensionPath t P), sawGibbsProb G W β π) =
          c * sawCondPartition G W β visited x t := by
      rw [Finset.sum_image (fun R₁ _ R₂ _ h ↦ prefixExtensionPath_injective t P h),
        sum_validSawSuffix_congr_fintype visited x t _ inferInstance,
        Fintype.sum_equiv e _ (fun p ↦ sawGibbsProb G W β (prefixExtensionPath t P (e.symm p)))
          (fun R ↦ congrArg (fun X ↦ sawGibbsProb G W β (prefixExtensionPath t P X))
            (e.left_inv R).symm),
        Fintype.sum_sigma, sawCondPartition, Finset.mul_sum]
      have hterm_zero : ∀ z : V, ¬ (G.Adj x z ∧ z ∉ visited) →
          c * sawCondWeight G W β visited x z t = 0 := fun z hz ↦ by
        unfold sawCondWeight; split_ifs; exact mul_zero _
      rw [← Finset.sum_filter_of_ne fun z _ hne_z ↦ by_contra fun hz ↦ hne_z (hterm_zero z hz),
        Finset.sum_subtype (Finset.univ.filter (fun z : V ↦ G.Adj x z ∧ z ∉ visited))
          (p := fun z : V ↦ G.Adj x z ∧ z ∉ visited) (fun z ↦ by simp)
          (fun z ↦ c * sawCondWeight G W β visited x z t)]
      refine Finset.sum_congr rfl fun ⟨z, hadj_z, hz⟩ _ ↦ ?_
      dsimp only; unfold sawCondWeight; split_ifs with h
      · rw [sum_validFrom_congr_fintype visited z t _ inferInstance, Finset.mul_sum]
        let fz : ValidSawSuffix G (@insert V (Finset V)
              (@Finset.instInsert V (Classical.decEq V)) z visited) z t →
            { R : G.Path z t // ∀ v ∈ (R : G.Walk z t).support, v ∉ visited } :=
          fun R' ↦ ⟨R'.1, fun v hv ↦ by
            rw [SimpleGraph.Walk.mem_support_iff] at hv; rcases hv with rfl | hv
            · exact hz
            · exact fun hmem ↦ R'.2 v hv ((mem_classicalInsert z v visited).mpr (Or.inr hmem))⟩
        have hfz_bij : Function.Bijective fz := by
          refine ⟨fun R₁ R₂ h ↦ Subtype.ext (Subtype.ext (congrArg (fun X ↦ X.1.1) h)),
            fun R ↦ ⟨⟨R.1, ?_⟩, rfl⟩⟩
          intro v hv hmem; rw [mem_classicalInsert] at hmem; rcases hmem with rfl | hmem
          · have hnodup : (v :: (R.1 : G.Walk v t).support.tail).Nodup := by
              rw [SimpleGraph.Walk.cons_tail_support]; exact R.1.nodup_support
            exact (List.nodup_cons.mp hnodup).1 hv
          · exact R.2 v (List.mem_of_mem_tail hv) hmem
        exact Fintype.sum_equiv (Equiv.ofBijective fz hfz_bij)
          (fun R' ↦ sawGibbsProb G W β (prefixExtensionPath t P (e.symm ⟨⟨z, hadj_z, hz⟩, R'⟩)))
          (fun R ↦ c * Real.exp (-β * (W x z + walkWeight W R.1.1)))
          (fun R' ↦ hstep_wt z hadj_z R'.1 _)
      · exact False.elim (h ⟨hadj_z, hz⟩)
    rw [show Finset.univ.filter (fun π : G.Path s t ↦
        ∃ R : { R : G.Path y t // ∀ v ∈ (R : G.Walk y t).support, v ∉ visited },
          prefixStepExtensionPath t P hadj R = π) =
        Finset.univ.image (prefixStepExtensionPath t P hadj) from by ext π; simp [visited],
      show Finset.univ.filter (fun π : G.Path s t ↦
        ∃ R : ValidSawSuffix G visited x t, prefixExtensionPath t P R = π) =
        Finset.univ.image (prefixExtensionPath t P) from by ext π; simp [visited],
      hnum, hden, sawConditional_def]
    exact mul_div_mul_left _ _ hc_ne
  · have hemp : (Finset.univ : Finset (G.Path s t)) = ∅ :=
      Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hconn)
    have hwt0 : sawCondWeight G W β (P : G.Walk s x).support.toFinset x y t = 0 := by
      unfold sawCondWeight; split_ifs
      · exact Finset.sum_eq_zero fun R _ ↦ False.elim (hconn ⟨prefixStepExtensionPath t P hadj R⟩)
      · rfl
    simp [hemp, sawConditional_def, hwt0]

/-- High-`β` factorization of the unnormalized conditional weight, factoring out
`exp (-β * (W x y + Vmin))` for any reference remaining cost `Vmin` (such as `V_t(y, visited)`). -/
theorem Papers.arxiv_2405_10763.sawCondWeight_eq_exp_mul_remainder
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (β : ℝ) (visited : Finset V) {x y t : V}
    (hadj : G.Adj x y) (hy : y ∉ visited) (Vmin : ℝ) :
    sawCondWeight G W β visited x y t =
      Real.exp (-β * (W x y + Vmin)) *
        ∑ R : { R : G.Path y t // ∀ v ∈ (R : G.Walk y t).support, v ∉ visited },
          Real.exp (-β * (walkWeight W R.1.1 - Vmin)) := by
  classical unfold sawCondWeight; split_ifs with h
  · rw [sum_validFrom_congr_fintype visited y t _ inferInstance, Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ ↦ ?_; rw [← Real.exp_add]; congr 1; ring
  · exact False.elim (h ⟨hadj, hy⟩)

/-- High-`β` factorization of `sawConditional`, factoring out
`exp (-β * (W x y + Vmin)) / Z(visited, x, t)` for any reference cost `Vmin`. -/
theorem Papers.arxiv_2405_10763.highBetaFactorization
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (β : ℝ) (visited : Finset V) {x y t : V}
    (hadj : G.Adj x y) (hy : y ∉ visited) (Vmin : ℝ) :
    sawConditional G W β visited x y t =
      (Real.exp (-β * (W x y + Vmin)) / sawCondPartition G W β visited x t) *
        ∑ R : { R : G.Path y t // ∀ v ∈ (R : G.Walk y t).support, v ∉ visited },
          Real.exp (-β * (walkWeight W R.1.1 - Vmin)) := by
  rw [sawConditional_def, sawCondWeight_eq_exp_mul_remainder G W β visited hadj hy Vmin]; ring

/-- Zero-temperature (`β → ∞`) limit of the high-`β` remainder sum:
`∑ R, exp (-β * (E_W(R) - Vmin))` converges to the degeneracy count `#{R | E_W(R) = Vmin}`. -/
theorem Papers.arxiv_2405_10763.tendsto_highBetaRemainder_atTop
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (visited : Finset V) {y t : V} {Vmin : ℝ}
    (hV : remMinCost G W visited y t = (Vmin : ℝ)) :
    Filter.Tendsto
      (fun β : ℝ ↦
        ∑ R : { R : G.Path y t // ∀ v ∈ (R : G.Walk y t).support, v ∉ visited },
          Real.exp (-β * (walkWeight W R.1.1 - Vmin)))
      Filter.atTop
      (nhds (#{R : { R : G.Path y t // ∀ v ∈ (R : G.Walk y t).support, v ∉ visited } |
        walkWeight W R.1.1 = Vmin} : ℝ)) := by
  classical
  rw [show (#{R : { R : G.Path y t // ∀ v ∈ (R : G.Walk y t).support, v ∉ visited } |
      walkWeight W R.1.1 = Vmin} : ℝ) =
      ∑ R : { R : G.Path y t // ∀ v ∈ (R : G.Walk y t).support, v ∉ visited },
        if walkWeight W R.1.1 = Vmin then (1 : ℝ) else 0 by simp [Finset.sum_boole]]
  refine tendsto_finsetSum Finset.univ fun R _ ↦ ?_
  by_cases hmin : walkWeight W R.1.1 = Vmin
  · simp only [hmin, sub_self, mul_zero, Real.exp_zero, ↓reduceIte]; exact tendsto_const_nhds
  · simp only [hmin, ↓reduceIte]
    have hpos : 0 < walkWeight W R.1.1 - Vmin :=
      sub_pos.mpr (lt_of_le_of_ne (remMinCost_le_real G W visited hV R.1 R.2) (Ne.symm hmin))
    exact Real.tendsto_exp_atBot.comp
      ((Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos)).congr
        fun β ↦ show -(walkWeight W R.1.1 - Vmin) * β = -β * (walkWeight W R.1.1 - Vmin) by ring)

/-- Minimum one-step lookahead cost `min_{y'} (W x y' + V_t(y', visited))` over adjacent unvisited
vertices `y'` of `x` that admit a self-avoiding continuation to `t`, or `⊤` if none exists. -/
noncomputable def Papers.arxiv_2405_10763.lookaheadMinCost {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (visited : Finset V) (x t : V) :
    WithTop ℝ := by
  classical
  exact if h : (Finset.univ.filter (fun p : Σ y' : V,
      { R : G.Path y' t // ∀ v ∈ (R : G.Walk y' t).support, v ∉ visited } ↦
      G.Adj x p.1 ∧ p.1 ∉ visited)).Nonempty then
    (((Finset.univ.filter (fun p : Σ y' : V,
      { R : G.Path y' t // ∀ v ∈ (R : G.Walk y' t).support, v ∉ visited } ↦
      G.Adj x p.1 ∧ p.1 ∉ visited)).image
      (fun p ↦ W x p.1 + walkWeight W p.2.1.1)).min' (h.image _) : ℝ)
  else ⊤

theorem Papers.arxiv_2405_10763.lookaheadMinCost_le_of_remMinCost {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (visited : Finset V) {x y' t : V}
    (hadj' : G.Adj x y') (hy' : y' ∉ visited) {Vy' Emin : ℝ}
    (hVy' : remMinCost G W visited y' t = (Vy' : ℝ))
    (hE : lookaheadMinCost G W visited x t = (Emin : ℝ)) : Emin ≤ W x y' + Vy' := by
  classical
  obtain ⟨R', hR'_vis, hR'_wt⟩ := exists_walkWeight_eq_remMinCost G W visited hVy'
  unfold lookaheadMinCost at hE
  let p₀ : Σ z : V, { R : G.Path z t // ∀ v ∈ (R : G.Walk z t).support, v ∉ visited } :=
    ⟨y', ⟨R', hR'_vis⟩⟩
  have hp₀ : p₀ ∈ Finset.univ.filter (fun p : Σ z : V,
      { R : G.Path z t // ∀ v ∈ (R : G.Walk z t).support, v ∉ visited } ↦
      G.Adj x p.1 ∧ p.1 ∉ visited) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj', hy'⟩
  split_ifs at hE with hne
  · rw [WithTop.coe_eq_coe] at hE; rw [← hE, ← hR'_wt]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp₀)
  · exact False.elim (hne ⟨p₀, hp₀⟩)

theorem Papers.arxiv_2405_10763.exists_lookaheadMinCost_of_remMinCost {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (visited : Finset V) {x y t : V}
    (hadj : G.Adj x y) (hy : y ∉ visited) {Vy : ℝ}
    (hVy : remMinCost G W visited y t = (Vy : ℝ)) :
    ∃ Emin : ℝ, lookaheadMinCost G W visited x t = (Emin : ℝ) ∧
      ∃ ymin : V, ∃ Vymin : ℝ, G.Adj x ymin ∧ ymin ∉ visited ∧
        remMinCost G W visited ymin t = (Vymin : ℝ) ∧ W x ymin + Vymin = Emin := by
  classical
  obtain ⟨R₀, hR₀_vis, _⟩ := exists_walkWeight_eq_remMinCost G W visited hVy
  unfold lookaheadMinCost
  set S : Finset (Σ z : V,
      { R : G.Path z t // ∀ v ∈ (R : G.Walk z t).support, v ∉ visited }) :=
    Finset.univ.filter (fun p ↦ G.Adj x p.1 ∧ p.1 ∉ visited)
  have hne : S.Nonempty := ⟨⟨y, ⟨R₀, hR₀_vis⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hy⟩⟩
  split_ifs with h
  · set Emin : ℝ := (S.image (fun p ↦ W x p.1 + walkWeight W p.2.1.1)).min' (h.image _)
    refine ⟨Emin, rfl, ?_⟩
    obtain ⟨⟨ymin, Rmin⟩, hp_mem, hp_eq⟩ :=
      Finset.mem_image.mp (Finset.min'_mem _ (h.image (fun p ↦ W x p.1 + walkWeight W p.2.1.1)))
    obtain ⟨_, hadjmin, hymin⟩ := Finset.mem_filter.mp hp_mem
    obtain ⟨Vymin, hVymin⟩ := WithTop.ne_top_iff_exists.mp
      ((remMinCost_ne_top_iff G W visited ymin t).mpr ⟨Rmin.1, Rmin.2⟩)
    have hle₁ := remMinCost_le_real G W visited hVymin.symm Rmin.1 Rmin.2
    have hE_eq : lookaheadMinCost G W visited x t = (Emin : ℝ) := by
      unfold lookaheadMinCost; split_ifs; rfl
    have hle₂ := lookaheadMinCost_le_of_remMinCost G W visited hadjmin hymin hVymin.symm hE_eq
    refine ⟨ymin, walkWeight W Rmin.1.1, hadjmin, hymin, ?_, hp_eq⟩
    rw [← hVymin, show Vymin = walkWeight W Rmin.1.1 by linarith]
  · exact False.elim (h hne)

private lemma Papers.arxiv_2405_10763.tendsto_inv_mul_log_boltzmann_step_atTop
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (visited : Finset V) {x y t : V}
    (hadj : G.Adj x y) (hy : y ∉ visited) {Vy Emin : ℝ}
    (hVy : remMinCost G W visited y t = (Vy : ℝ))
    (hE : lookaheadMinCost G W visited x t = (Emin : ℝ))
    (w g : V → ℝ → ℝ) (Lg : V → ℝ)
    (hg_pos : ∀ z : V, ∀ β : ℝ, 0 < g z β) (hLg_pos : ∀ z : V, 0 < Lg z)
    (hg_tendsto : ∀ z : V, Filter.Tendsto (g z) Filter.atTop (nhds (Lg z)))
    (hw_pos : ∀ z : V, G.Adj x z → z ∉ visited → ∀ Vz : ℝ,
      remMinCost G W visited z t = (Vz : ℝ) → ∀ β : ℝ,
        w z β = Real.exp (-β * (W x z + Vz)) * g z β)
    (hw_zero : ∀ z : V, ¬ (G.Adj x z ∧ z ∉ visited ∧ remMinCost G W visited z t ≠ ⊤) →
      ∀ β : ℝ, w z β = 0) :
    Filter.Tendsto (fun β : ℝ ↦ β⁻¹ * Real.log (w y β / ∑ z : V, w z β))
      Filter.atTop (nhds (-(W x y + Vy - Emin))) := by
  classical
  let den : ℝ → ℝ := fun β ↦ ∑ z : V,
    if G.Adj x z ∧ z ∉ visited then
      match remMinCost G W visited z t with
      | ⊤ => 0 | (Vz : ℝ) => Real.exp (-β * ((W x z + Vz) - Emin)) * g z β
    else 0
  let denLim : V → ℝ := fun z ↦
    if G.Adj x z ∧ z ∉ visited then
      match remMinCost G W visited z t with
      | ⊤ => 0 | (Vz : ℝ) => if W x z + Vz = Emin then Lg z else 0
    else 0
  have hden_pos : ∀ β : ℝ, 0 < den β := fun β ↦ by
    refine Finset.sum_pos' (fun z _ ↦ ?_) ⟨y, Finset.mem_univ y, ?_⟩
    · split_ifs
      · cases remMinCost G W visited z t <;>
          [exact le_rfl; exact mul_nonneg (Real.exp_pos _).le (hg_pos z β).le]
      · exact le_rfl
    · split_ifs with h
      · rw [hVy]; exact mul_pos (Real.exp_pos _) (hg_pos y β)
      · exact False.elim (h ⟨hadj, hy⟩)
  obtain ⟨Emin', hE', ymin, Vymin, hadjmin, hymin, hVymin, _⟩ :=
    exists_lookaheadMinCost_of_remMinCost G W visited hadj hy hVy
  have hE_eq : Emin' = Emin := WithTop.coe_eq_coe.mp (hE'.symm.trans hE)
  subst hE_eq
  have hLden_pos : 0 < ∑ z : V, denLim z := by
    refine Finset.sum_pos' (fun z _ ↦ ?_) ⟨ymin, Finset.mem_univ ymin, ?_⟩
    · dsimp only [denLim]; split_ifs
      · cases remMinCost G W visited z t with
        | top => exact le_rfl
        | coe Vz =>
          dsimp only; split_ifs
          · exact (hLg_pos z).le
          · exact le_rfl
      · exact le_rfl
    · dsimp only [denLim]; split_ifs with h
      · rw [hVymin]; dsimp only; split_ifs; exact hLg_pos ymin
      · exact False.elim (h ⟨hadjmin, hymin⟩)
  have hden_tendsto : Filter.Tendsto den Filter.atTop (nhds (∑ z : V, denLim z)) := by
    refine tendsto_finsetSum Finset.univ fun z _ ↦ ?_
    dsimp only [denLim]; split_ifs with hz
    · cases hVz : remMinCost G W visited z t with
      | top => exact tendsto_const_nhds
      | coe Vz =>
        by_cases heq : W x z + Vz = Emin'
        · simp only [heq, sub_self, mul_zero, Real.exp_zero, one_mul, ↓reduceIte]
          exact hg_tendsto z
        · simp only [heq, ↓reduceIte]
          have hpos : 0 < (W x z + Vz) - Emin' := sub_pos.mpr (lt_of_le_of_ne
            (lookaheadMinCost_le_of_remMinCost G W visited hz.1 hz.2 hVz hE) (Ne.symm heq))
          have hexp : Filter.Tendsto (fun β : ℝ ↦ Real.exp (-β * ((W x z + Vz) - Emin')))
              Filter.atTop (nhds 0) := Real.tendsto_exp_atBot.comp
            ((Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos)).congr
              fun β : ℝ ↦ show -((W x z + Vz) - Emin') * β = -β * ((W x z + Vz) - Emin') by ring)
          simpa using hexp.mul (hg_tendsto z)
    · exact tendsto_const_nhds
  have hratio : ∀ β : ℝ,
      w y β / ∑ z : V, w z β = Real.exp (-β * (W x y + Vy - Emin')) * g y β / den β := fun β ↦ by
    have hnum : w y β =
        Real.exp (-β * Emin') * (Real.exp (-β * (W x y + Vy - Emin')) * g y β) := by
      rw [hw_pos y hadj hy Vy hVy β, ← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hpart : (∑ z : V, w z β) = Real.exp (-β * Emin') * den β := by
      dsimp only [den]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs with hz
      · cases hVz : remMinCost G W visited z t with
        | top => rw [hw_zero z (fun h ↦ h.2.2 hVz) β, mul_zero]
        | coe Vz => rw [hw_pos z hz.1 hz.2 Vz hVz β, ← mul_assoc, ← Real.exp_add]; congr 2; ring
      · rw [hw_zero z (fun h ↦ hz ⟨h.1, h.2.1⟩) β, mul_zero]
    rw [hnum, hpart, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  simp_rw [hratio]
  have hlim : Filter.Tendsto
      (fun β : ℝ ↦ -(W x y + Vy - Emin') + β⁻¹ * Real.log (g y β) - β⁻¹ * Real.log (den β))
      Filter.atTop (nhds (-(W x y + Vy - Emin'))) := by
    simpa using (tendsto_const_nhds.add (tendsto_inv_atTop_zero.mul
      ((Real.continuousAt_log (hLg_pos y).ne').tendsto.comp (hg_tendsto y)))).sub
      (tendsto_inv_atTop_zero.mul
        ((Real.continuousAt_log hLden_pos.ne').tendsto.comp hden_tendsto))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with β hβ
  rw [Real.log_div (mul_pos (Real.exp_pos _) (hg_pos y β)).ne' (hden_pos β).ne',
    Real.log_mul (Real.exp_pos _).ne' (hg_pos y β).ne', Real.log_exp]
  field_simp [hβ]

/-- Leading-order zero-temperature (`β → ∞`) logarithmic asymptotics of `sawConditional`:
`β⁻¹ * log P_β(next = y | visited, x, t)` converges to `-(W x y + Vy - Emin)`. -/
theorem Papers.arxiv_2405_10763.tendsto_inv_mul_log_sawConditional_atTop
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (visited : Finset V) {x y t : V}
    (hadj : G.Adj x y) (hy : y ∉ visited) {Vy Emin : ℝ}
    (hVy : remMinCost G W visited y t = (Vy : ℝ))
    (hE : lookaheadMinCost G W visited x t = (Emin : ℝ)) :
    Filter.Tendsto
      (fun β : ℝ ↦ β⁻¹ * Real.log (sawConditional G W β visited x y t))
      Filter.atTop (nhds (-(W x y + Vy - Emin))) := by
  classical
  let g : V → ℝ → ℝ := fun z β ↦ match remMinCost G W visited z t with
    | ⊤ => 1
    | (Vz : ℝ) => ∑ R : { R : G.Path z t // ∀ v ∈ (R : G.Walk z t).support, v ∉ visited },
        Real.exp (-β * (walkWeight W R.1.1 - Vz))
  let Lg : V → ℝ := fun z ↦ match remMinCost G W visited z t with
    | ⊤ => 1
    | (Vz : ℝ) => (#{R : { R : G.Path z t // ∀ v ∈ (R : G.Walk z t).support, v ∉ visited } |
        walkWeight W R.1.1 = Vz} : ℝ)
  refine tendsto_inv_mul_log_boltzmann_step_atTop G W visited hadj hy hVy hE
    (fun z β ↦ sawCondWeight G W β visited x z t) g Lg
    (fun z β ↦ by dsimp only [g]; cases hVz : remMinCost G W visited z t with
      | top => exact zero_lt_one
      | coe Vz =>
        obtain ⟨R₀, hR₀, _⟩ := exists_walkWeight_eq_remMinCost G W visited hVz
        exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨R₀, hR₀⟩, Finset.mem_univ _⟩)
    (fun z ↦ by dsimp only [Lg]; cases hVz : remMinCost G W visited z t with
      | top => exact zero_lt_one
      | coe Vz =>
        obtain ⟨R₀, hR₀, hwt⟩ := exists_walkWeight_eq_remMinCost G W visited hVz
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr
          ⟨⟨R₀, hR₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩⟩))
    (fun z ↦ by dsimp only [g, Lg]; cases hVz : remMinCost G W visited z t with
      | top => exact tendsto_const_nhds
      | coe Vz => exact tendsto_highBetaRemainder_atTop G W visited hVz)
    (fun z hadj_z hz Vz hVz β ↦ by
      rw [sawCondWeight_eq_exp_mul_remainder G W β visited hadj_z hz Vz]
      dsimp only [g]; rw [hVz])
    (fun z hz β ↦ by
      unfold sawCondWeight; split_ifs with h
      · exact Finset.sum_eq_zero fun R _ ↦ False.elim (hz ⟨h.1, h.2,
          (remMinCost_ne_top_iff G W visited z t).mpr ⟨R.1, R.2⟩⟩)
      · rfl)

/-- Leading-order zero-temperature (`β → ∞`) logarithmic asymptotics of `sawStepProb`:
`β⁻¹ * log q_β(y | visited, x, t)` converges to `-(W x y + Vy - Emin)`. -/
theorem Papers.arxiv_2405_10763.tendsto_inv_mul_log_sawStepProb_atTop
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (visited : Finset V) {x y t : V}
    (hadj : G.Adj x y) (hy : y ∉ visited) {Vy Emin : ℝ}
    (hVy : remMinCost G W visited y t = (Vy : ℝ))
    (hE : lookaheadMinCost G W visited x t = (Emin : ℝ)) :
    Filter.Tendsto
      (fun β : ℝ ↦ β⁻¹ * Real.log (sawStepProb G W β visited x y t))
      Filter.atTop (nhds (-(W x y + Vy - Emin))) :=
  tendsto_inv_mul_log_boltzmann_step_atTop G W visited hadj hy hVy hE
    (fun z β ↦ sawStepWeight G W β visited x z t) (fun _ _ ↦ 1) (fun _ ↦ 1)
    (fun _ _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) (fun _ ↦ tendsto_const_nhds)
    (fun z hadj_z hz Vz hVz β ↦ by
      rw [sawStepWeight_of_remMinCost G W β visited hadj_z hz hVz, mul_one])
    (fun z hz β ↦ sawStepWeight_eq_zero_of_not G W β visited hz)

/-! ### Gibbs sampling stationarity for simulated annealing -/

private lemma Papers.arxiv_2405_10763.sum_filter_eqOn_ne_eq_sum_update
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : ℕ} {od : Fin M → V × V} (ν : Fin M)
    (π₀ : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2)
    (F : (∀ μ : Fin M, G.Path (od μ).1 (od μ).2) → ℝ) :
    (∑ π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2,
      by classical exact if ∀ μ : Fin M, μ ≠ ν → π μ = π₀ μ then F π else 0) =
      ∑ p : G.Path (od ν).1 (od ν).2, F (Function.update π₀ ν p) := by
  classical
  have hfilt :
      Finset.univ.filter (fun π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2 ↦
        ∀ μ : Fin M, μ ≠ ν → π μ = π₀ μ) =
        Finset.univ.image (Function.update π₀ ν) := by
    ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun h ↦ ⟨π ν, funext fun μ ↦ ?_⟩, fun ⟨p, hp⟩ μ hμ ↦ ?_⟩
    · by_cases hμ : μ = ν
      · subst hμ; simp
      · simp [Function.update_of_ne hμ, h μ hμ]
    · rw [← hp, Function.update_of_ne hμ]
  rw [← Finset.sum_filter, hfilt,
    Finset.sum_image (fun p₁ _ p₂ _ h ↦ Function.update_injective π₀ ν h)]

/-- Single-site Gibbs sampling transition kernel at commuter index `ν : Fin M`: keeps all other
paths `μ ≠ ν` fixed and resamples path `ν` from `condGibbsProb G φ β (leaveOneOutFlow π ν)`. -/
noncomputable def Papers.arxiv_2405_10763.gibbsSingleSiteKernel
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) {M : ℕ} {od : Fin M → V × V} (ν : Fin M)
    (π π' : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) : ℝ := by
  classical
  exact if ∀ μ : Fin M, μ ≠ ν → π' μ = π μ then
    condGibbsProb G φ β (leaveOneOutFlow π ν) (π' ν)
  else 0

theorem Papers.arxiv_2405_10763.gibbsSingleSiteKernel_nonneg
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (φ : ℝ → ℝ) (β : ℝ)
    {M : ℕ} {od : Fin M → V × V} (ν : Fin M) (π π' : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    0 ≤ gibbsSingleSiteKernel G φ β ν π π' := by
  classical unfold gibbsSingleSiteKernel; split_ifs
  · exact (condGibbsProb_pos G φ β (leaveOneOutFlow π ν) (π' ν)).le
  · exact le_rfl

theorem Papers.arxiv_2405_10763.sum_gibbsSingleSiteKernel_eq_one
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (φ : ℝ → ℝ) (β : ℝ)
    {M : ℕ} {od : Fin M → V × V} (ν : Fin M) (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    ∑ π' : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2, gibbsSingleSiteKernel G φ β ν π π' = 1 := by
  classical simp_rw [gibbsSingleSiteKernel]
  rw [sum_filter_eqOn_ne_eq_sum_update G ν π
    (fun π' ↦ condGibbsProb G φ β (leaveOneOutFlow π ν) (π' ν))]
  simp_rw [Function.update_self]
  exact sum_condGibbsProb_eq_one G φ β (leaveOneOutFlow π ν) (od ν).1 (od ν).2 ⟨π ν⟩

/-- Stationarity of the joint Gibbs measure `gibbsProb G φ β` under any single-site Gibbs update
`gibbsSingleSiteKernel G φ β ν`. -/
theorem Papers.arxiv_2405_10763.gibbsSingleSiteKernel_stationary
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (φ : ℝ → ℝ) (β : ℝ)
    {M : ℕ} {od : Fin M → V × V} (ν : Fin M) (π' : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    ∑ π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2,
      gibbsProb G φ β π * gibbsSingleSiteKernel G φ β ν π π' = gibbsProb G φ β π' := by
  classical
  have hterm : ∀ π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2,
      gibbsProb G φ β π * gibbsSingleSiteKernel G φ β ν π π' =
        if ∀ μ : Fin M, μ ≠ ν → π μ = π' μ then
          gibbsProb G φ β π * condGibbsProb G φ β (leaveOneOutFlow π ν) (π' ν)
        else 0 := by
    intro π; unfold gibbsSingleSiteKernel; split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 fun μ hμ ↦ (h1 μ hμ).symm)
    · exact False.elim (h1 fun μ hμ ↦ (h2 μ hμ).symm)
    · exact mul_zero _
  simp_rw [hterm]
  rw [sum_filter_eqOn_ne_eq_sum_update G ν π'
    (fun π ↦ gibbsProb G φ β π * condGibbsProb G φ β (leaveOneOutFlow π ν) (π' ν))]
  simp_rw [leaveOneOutFlow_update]; rw [← Finset.sum_mul]
  exact (gibbsProb_eq_marginal_mul_condGibbsProb G φ β π' ν).symm

/-- Sequential partial Gibbs sweep kernel updating coordinates `0, ..., k - 1`. -/
noncomputable def Papers.arxiv_2405_10763.gibbsPartialSweepKernel
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) {M : ℕ} (od : Fin M → V × V) :
    ℕ → (∀ μ : Fin M, G.Path (od μ).1 (od μ).2) →
      (∀ μ : Fin M, G.Path (od μ).1 (od μ).2) → ℝ
  | 0, π, π' => by classical exact if π = π' then 1 else 0
  | k + 1, π, π' =>
      if hk : k < M then
        ∑ πmid : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2,
          gibbsPartialSweepKernel G φ β od k π πmid *
            gibbsSingleSiteKernel G φ β ⟨k, hk⟩ πmid π'
      else gibbsPartialSweepKernel G φ β od k π π'

/-- Full sequential Gibbs sweep kernel over all `M` commuter paths `ν = 0, ..., M - 1`,
composing `gibbsSingleSiteKernel G φ β ν` in sequence. -/
noncomputable def Papers.arxiv_2405_10763.gibbsSweepKernel
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) {M : ℕ} (od : Fin M → V × V)
    (π π' : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) : ℝ :=
  gibbsPartialSweepKernel G φ β od M π π'

private lemma Papers.arxiv_2405_10763.gibbsPartialSweepKernel_props
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) {M : ℕ} (od : Fin M → V × V) (k : ℕ) :
    (∀ π π', 0 ≤ gibbsPartialSweepKernel G φ β od k π π') ∧
    (∀ π, ∑ π', gibbsPartialSweepKernel G φ β od k π π' = 1) ∧
    (∀ π', ∑ π, gibbsProb G φ β π * gibbsPartialSweepKernel G φ β od k π π' =
      gibbsProb G φ β π') := by
  classical induction k with
  | zero =>
    refine ⟨fun π π' ↦ by rw [gibbsPartialSweepKernel]; split_ifs <;> norm_num,
      fun π ↦ by simp [gibbsPartialSweepKernel], fun π' ↦ by simp [gibbsPartialSweepKernel]⟩
  | succ k ih =>
    rcases ih with ⟨hnn, hsum, hstat⟩
    refine ⟨fun π π' ↦ ?_, fun π ↦ ?_, fun π' ↦ ?_⟩
    · rw [gibbsPartialSweepKernel]; split_ifs with hk
      · exact Finset.sum_nonneg fun πmid _ ↦
          mul_nonneg (hnn π πmid) (gibbsSingleSiteKernel_nonneg G φ β ⟨k, hk⟩ πmid π')
      · exact hnn π π'
    · simp_rw [gibbsPartialSweepKernel]; split_ifs with hk
      · rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, sum_gibbsSingleSiteKernel_eq_one, mul_one]
        exact hsum π
      · exact hsum π
    · simp_rw [gibbsPartialSweepKernel]; split_ifs with hk
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl fun πmid _ ↦ by
          simp_rw [← mul_assoc]; rw [← Finset.sum_mul, hstat]]
        exact gibbsSingleSiteKernel_stationary G φ β ⟨k, hk⟩ π'
      · exact hstat π'

theorem Papers.arxiv_2405_10763.gibbsSweepKernel_nonneg
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (φ : ℝ → ℝ) (β : ℝ)
    {M : ℕ} (od : Fin M → V × V) (π π' : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    0 ≤ gibbsSweepKernel G φ β od π π' := (gibbsPartialSweepKernel_props G φ β od M).1 π π'

theorem Papers.arxiv_2405_10763.sum_gibbsSweepKernel_eq_one
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (φ : ℝ → ℝ) (β : ℝ)
    {M : ℕ} (od : Fin M → V × V) (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    ∑ π' : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2, gibbsSweepKernel G φ β od π π' = 1 :=
  (gibbsPartialSweepKernel_props G φ β od M).2.1 π

/-- Stationarity of the joint Gibbs measure `gibbsProb G φ β` under a full sequential Gibbs
sweep `gibbsSweepKernel G φ β od`. -/
theorem Papers.arxiv_2405_10763.gibbsSweepKernel_stationary
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (φ : ℝ → ℝ) (β : ℝ)
    {M : ℕ} (od : Fin M → V × V) (π' : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    ∑ π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2,
      gibbsProb G φ β π * gibbsSweepKernel G φ β od π π' = gibbsProb G φ β π' :=
  (gibbsPartialSweepKernel_props G φ β od M).2.2 π'

private lemma Papers.arxiv_2405_10763.walkWeight_marginalEnergy_eq_aux
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (Iminus : Sym2 V → ℝ) :
    ∀ {u v : V} (w : G.Walk u v) (hw : w.IsPath),
      walkWeight (fun i j ↦ φ (Iminus s(i, j) + 1) - φ (Iminus s(i, j))) w =
        marginalEnergy G φ Iminus ⟨w, hw⟩
  | _, _, .nil, hw => by
      rw [walkWeight_nil, marginalEnergy_def]
      exact (Finset.sum_eq_zero fun e _ ↦ by
        rw [pathEdgeIndicator_of_notMem (by simp), zero_mul]).symm
  | u, _, .cons (v := y) hadj w', hw => by
      let decSym : DecidableEq (Sym2 V) := Classical.decEq (Sym2 V)
      have hnot_mem : s(u, y) ∉ w'.edges := (List.nodup_cons.mp hw.isTrail.edges_nodup).1
      have hedge : s(u, y) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
      rw [walkWeight_cons, walkWeight_marginalEnergy_eq_aux G φ Iminus w' hw.of_cons,
        marginalEnergy_def, marginalEnergy_def,
        ← @Finset.add_sum_erase (Sym2 V) ℝ inferInstance decSym G.edgeFinset _ s(u, y) hedge,
        ← @Finset.add_sum_erase (Sym2 V) ℝ inferInstance decSym G.edgeFinset _ s(u, y) hedge,
        pathEdgeIndicator_of_notMem hnot_mem, zero_mul, zero_add,
        pathEdgeIndicator_of_mem (by simp), one_mul]
      refine congrArg ((φ (Iminus s(u, y) + 1) - φ (Iminus s(u, y))) + ·)
        (Finset.sum_congr rfl fun e he ↦ ?_)
      have hne : e ≠ s(u, y) := @Finset.ne_of_mem_erase (Sym2 V) decSym G.edgeFinset s(u, y) e he
      by_cases hw'e : e ∈ w'.edges
      · rw [pathEdgeIndicator_of_mem hw'e, pathEdgeIndicator_of_mem (by simp [hw'e])]
      · rw [pathEdgeIndicator_of_notMem hw'e, pathEdgeIndicator_of_notMem (by simp [hw'e, hne])]

/-- When edge weights `W` equal marginal energy costs `φ(Iminus(s(i, j)) + 1) - φ(Iminus(s(i, j)))`,
`walkWeight W p.1` coincides with `marginalEnergy G φ Iminus p`. -/
theorem Papers.arxiv_2405_10763.walkWeight_marginalEnergy_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : ℝ → ℝ) (Iminus : Sym2 V → ℝ) {u v : V}
    (p : G.Path u v) :
    walkWeight (fun i j ↦ φ (Iminus s(i, j) + 1) - φ (Iminus s(i, j))) (p : G.Walk u v) =
      marginalEnergy G φ Iminus p := walkWeight_marginalEnergy_eq_aux G φ Iminus p.1 p.2

/-- With marginal-energy edge weights `W i j = φ(Iminus(s(i, j)) + 1) - φ(Iminus(s(i, j)))`, the
target weighted SAW distribution `sawGibbsProb G W β` equals the conditional Gibbs distribution
`condGibbsProb G φ β Iminus`. -/
theorem Papers.arxiv_2405_10763.sawGibbsProb_eq_condGibbsProb {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : ℝ → ℝ) (β : ℝ) (Iminus : Sym2 V → ℝ)
    {u v : V} (p : G.Path u v) :
    sawGibbsProb G (fun i j ↦ φ (Iminus s(i, j) + 1) - φ (Iminus s(i, j))) β p =
      condGibbsProb G φ β Iminus p := by
  have hwt : ∀ q : G.Path u v,
      sawPathWeight (fun i j ↦ φ (Iminus s(i, j) + 1) - φ (Iminus s(i, j))) β q =
        condGibbsWeight G φ β Iminus q := fun q ↦ by
    rw [sawPathWeight_def, condGibbsWeight_def, walkWeight_marginalEnergy_eq]
  rw [sawGibbsProb_def, condGibbsProb_def, sawPartition_def, condGibbsPartition_def, hwt p]
  simp_rw [hwt]

end
