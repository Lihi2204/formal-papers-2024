module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhui Zhu, Samik Basu, A Pavan, "Improved
   Evolutionary Algorithms for Submodular Maximization with Cost Constraints", arXiv:2405.05942,
   https://arxiv.org/abs/2405.05942, DOI: https://doi.org/10.24963/ijcai.2024/783. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.Probability.Chernoff
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Submodular Maximization with Cost Constraints (SMC)

This module formalizes Section 2 (`sec:prelim`) and the core combinatorial ingredients of
*Improved Evolutionary Algorithms for Submodular Maximization with Cost Constraints*
(Yanhui Zhu, Samik Basu, and A Pavan, `arXiv:2405.05942`, compiled `main.tex`).

## Main definitions

* `Papers.arxiv_2405_05942.SMCInstance`: an instance of Problem 1 (`pro:smk`), consisting of a
  normalized monotone submodular objective `f : Finset V → ℝ` (reusing
  `Cslib.Algorithms.Lean.Submodular.IsSubmodular`), a strictly positive element cost function
  `c : V → ℝ` inducing modular set cost `Cslib.Algorithms.Lean.Submodular.modularSum c`, and a
  positive budget `β`.
* `Papers.arxiv_2405_05942.SMCInstance.IsFeasible`, `.IsOptimal`, `.maxFeasibleCard`:
  feasibility, optimality (`OPT_β`), and maximum feasible cardinality (`K_β`).
* `Papers.arxiv_2405_05942.SMCInstance.density`, `.surrogate`: element marginal density and
  the surrogate objective `g(X)` (Definition 1, `def:g`).
* `Papers.arxiv_2405_05942.directedVertexCover`: weighted directed vertex cover objective
  (Section 5, `main.tex:1164-1166`) via `Cslib.Algorithms.Lean.Submodular.weightedCoverage`.

## Main results

* `Papers.arxiv_2405_05942.chernoff_lower_tail`: Lemma 1 (`lem:chernoff`), multiplicative
  lower-tail Chernoff bound via `Cslib.Probability.PMF.pi_sum_le_one_sub_mul`.
* `Papers.arxiv_2405_05942.SMCInstance.greedy_marginalGain_ge`: Lemma 2 (`lem:greedy`),
  density-maximizing marginal gain lower bound relative to `OPT_β`.
* `Papers.arxiv_2405_05942.isSubmodular_directedVertexCover`,
  `Papers.arxiv_2405_05942.monotone_directedVertexCover`,
  `Papers.arxiv_2405_05942.smcInstance_nonvacuous_witness`: monotonicity, submodularity, and a
  concrete non-degenerate intended-domain witness for `SMCInstance`.
-/

public section

namespace Papers.arxiv_2405_05942

open Cslib.Algorithms.Lean.Submodular

/-! ## Problem 1: Submodular Maximization with Cost Constraints (`pro:smk`) -/

/-- An instance of **Submodular Maximization with Cost constraints (SMC)** (`pro:smk`,
`main.tex:725-738`) over a finite ground set `V`: a normalized monotone submodular set function
`f : Finset V → ℝ`, a strictly positive element cost function `c : V → ℝ` (giving modular set
costs `c(S) = ∑ x ∈ S, c(x)`), and a positive cost budget `β`. -/
@[ext]
structure SMCInstance (V : Type*) [DecidableEq V] where
  /-- Objective set function `f : 2^V → ℝ`. -/
  f : Finset V → ℝ
  /-- Per-element cost function `c : V → ℝ`. -/
  c : V → ℝ
  /-- Cost budget `β > 0`. -/
  β : ℝ
  /-- Monotonicity of `f`: `S ⊆ T → f S ≤ f T`. -/
  monotone : Monotone f
  /-- Submodularity of `f` (diminishing returns, `eq:marginal-gain`). -/
  submodular : IsSubmodular f
  /-- Normalization of `f`: `f ∅ = 0`. -/
  empty_eq_zero : f ∅ = 0
  /-- Strict positivity of element costs so `c(X) > 0` for every nonempty `X` and density
  `f(e | S) / c(e)` is well-defined (`main.tex:732, 1025`). -/
  cost_pos : ∀ x : V, 0 < c x
  /-- Positivity of the budget `β`. -/
  budget_pos : 0 < β

namespace SMCInstance

variable {V : Type*} [DecidableEq V] (inst : SMCInstance V)

/-- Modular set cost `c(S) = ∑ x ∈ S, c(x)` (`main.tex:732`), reusing
`Cslib.Algorithms.Lean.Submodular.modularSum`. -/
def cost (S : Finset V) : ℝ :=
  modularSum inst.c S

/-- A subset `S ⊆ V` is **feasible** when `c(S) ≤ β` (`pro:smk`, `main.tex:735-736`). -/
def IsFeasible (S : Finset V) : Prop :=
  inst.cost S ≤ inst.β

/-- A subset `O ⊆ V` is **optimal** (`OPT_β`) when it is feasible and maximizes `f` among all
feasible subsets (`pro:smk`, `main.tex:736, 797`). -/
def IsOptimal (O : Finset V) : Prop :=
  inst.IsFeasible O ∧ ∀ X : Finset V, inst.IsFeasible X → inst.f X ≤ inst.f O

/-- Marginal density `f(e | S) / c(e)` of adding element `e` to `S` (`main.tex:732`). -/
noncomputable def density (S : Finset V) (e : V) : ℝ :=
  marginalGain inst.f S e / inst.c e

/-- Surrogate function `g(X)` (Definition 1, `def:g`, `main.tex:754-762`):
`f(X) / c(X)` when `|X| ≥ 1`, and `f(X)` when `|X| = 0`. -/
noncomputable def surrogate (X : Finset V) : ℝ :=
  if X.Nonempty then inst.f X / inst.cost X else inst.f X

/-- Cost of the empty set is `0`. -/
@[simp]
theorem cost_empty : inst.cost ∅ = 0 :=
  modularSum_empty inst.c

/-- Cost of inserting an element not in `S`. -/
theorem cost_insert {S : Finset V} {x : V} (hx : x ∉ S) :
    inst.cost (insert x S) = inst.c x + inst.cost S :=
  Finset.sum_insert hx

/-- Cost of a singleton `{x}` is `c x`. -/
@[simp]
theorem cost_singleton (x : V) : inst.cost {x} = inst.c x :=
  Finset.sum_singleton inst.c x

/-- Element costs are nonnegative. -/
theorem cost_elem_nonneg (x : V) : 0 ≤ inst.c x :=
  (inst.cost_pos x).le

/-- Set cost is monotone with respect to subset inclusion. -/
theorem cost_mono : Monotone inst.cost :=
  monotone_modularSum inst.cost_elem_nonneg

/-- Set cost is nonnegative on every subset. -/
theorem cost_nonneg (S : Finset V) : 0 ≤ inst.cost S := by
  simpa only [cost_empty] using inst.cost_mono (Finset.empty_subset S)

/-- Set cost is strictly positive on every nonempty subset. -/
theorem cost_pos_of_nonempty {S : Finset V} (hS : S.Nonempty) : 0 < inst.cost S := by
  obtain ⟨x, hx⟩ := hS
  have hsub : {x} ⊆ S := Finset.singleton_subset_iff.mpr hx
  have hle : inst.c x ≤ inst.cost S := by
    simpa only [cost_singleton] using inst.cost_mono hsub
  exact (inst.cost_pos x).trans_le hle

/-- Set cost of a subset difference `A \ B` when `B ⊆ A`. -/
theorem cost_sdiff_of_subset {A B : Finset V} (hBA : B ⊆ A) :
    inst.cost (A \ B) = inst.cost A - inst.cost B := by
  have h := Finset.sum_sdiff hBA (f := inst.c)
  dsimp only [cost, modularSum]
  linarith

/-- Objective `f` is nonnegative on every subset. -/
theorem f_nonneg (S : Finset V) : 0 ≤ inst.f S :=
  nonneg_of_empty_nonneg_of_monotone inst.empty_eq_zero.ge inst.monotone S

/-- Marginal gain `f(e | S)` is nonnegative. -/
theorem marginalGain_nonneg (S : Finset V) (e : V) : 0 ≤ marginalGain inst.f S e :=
  marginalGain_nonneg_of_monotone inst.monotone S e

/-- Feasibility characterization: `S` is feasible iff `c(S) ≤ β`. -/
theorem isFeasible_iff (S : Finset V) : inst.IsFeasible S ↔ inst.cost S ≤ inst.β :=
  Iff.rfl

/-- Set cost equals the sum of element costs over `S`. -/
theorem cost_eq_sum (S : Finset V) : inst.cost S = ∑ e ∈ S, inst.c e := by
  rfl

/-- Optimality characterization: `O` is optimal iff it is feasible and maximizes `f` over all
feasible subsets. -/
theorem isOptimal_iff {O : Finset V} :
    inst.IsOptimal O ↔
      inst.IsFeasible O ∧ ∀ S : Finset V, inst.IsFeasible S → inst.f S ≤ inst.f O :=
  Iff.rfl

/-- An optimal subset is feasible. -/
theorem IsOptimal.feasible {O : Finset V} (hO : inst.IsOptimal O) : inst.IsFeasible O :=
  hO.1

/-- Every feasible subset has objective value at most that of an optimal subset. -/
theorem IsOptimal.le_f {O X : Finset V} (hO : inst.IsOptimal O) (hX : inst.IsFeasible X) :
    inst.f X ≤ inst.f O :=
  hO.2 X hX

/-- Set cost of erasing an element `o ∈ O`. -/
theorem cost_erase {O : Finset V} {o : V} (ho : o ∈ O) :
    inst.cost (O.erase o) = inst.cost O - inst.c o := by
  have hsum := Finset.add_sum_erase O inst.c ho
  dsimp only [cost, modularSum]
  linarith

/-- If `o ∈ O` and `O ≠ {o}`, then `c(O) - c(o) > 0`. -/
theorem cost_sub_pos_of_ne_singleton {O : Finset V} {o : V} (ho : o ∈ O) (hne : O ≠ {o}) :
    0 < inst.cost O - inst.c o := by
  rw [← inst.cost_erase ho]
  refine inst.cost_pos_of_nonempty ?_
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply hne
  ext x
  rw [Finset.mem_singleton]
  constructor
  · intro hx
    by_contra hxo
    have : x ∈ O.erase o := Finset.mem_erase.mpr ⟨hxo, hx⟩
    rw [hemp] at this
    exact Finset.notMem_empty x this
  · rintro rfl; exact ho

/-- The empty set is always feasible since `0 < β`. -/
theorem isFeasible_empty : inst.IsFeasible ∅ := by
  simp only [IsFeasible, cost_empty]
  exact inst.budget_pos.le

/-- Any subset of a feasible set is feasible. -/
theorem isFeasible_subset {S T : Finset V} (hT : inst.IsFeasible T) (hST : S ⊆ T) :
    inst.IsFeasible S :=
  (inst.cost_mono hST).trans hT

/-- The surrogate value of the empty set is `0`. -/
@[simp]
theorem surrogate_empty : inst.surrogate ∅ = 0 := by
  simp [surrogate, inst.empty_eq_zero]

/-- On a nonempty set, `surrogate X = f X / cost X`. -/
theorem surrogate_of_nonempty {X : Finset V} (hX : X.Nonempty) :
    inst.surrogate X = inst.f X / inst.cost X :=
  ite_eq_left hX

/-- The surrogate function is always nonnegative. -/
theorem surrogate_nonneg (X : Finset V) : 0 ≤ inst.surrogate X := by
  unfold surrogate
  split_ifs with hX
  · exact div_nonneg (inst.f_nonneg X) (inst.cost_nonneg X)
  · exact inst.f_nonneg X

/-- Positive surrogate value implies the set is nonempty. -/
theorem nonempty_of_surrogate_pos {X : Finset V} (h : 0 < inst.surrogate X) : X.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  rw [hne, surrogate_empty] at h
  exact lt_irrefl 0 h

/-- Density is nonnegative for every set `S` and element `e`. -/
theorem density_nonneg (S : Finset V) (e : V) : 0 ≤ inst.density S e :=
  div_nonneg (inst.marginalGain_nonneg S e) (inst.cost_elem_nonneg e)

/-- Density formula `(f(S ∪ {e}) - f(S)) / c(e)`. -/
theorem density_eq_sub_div (S : Finset V) (e : V) :
    inst.density S e = (inst.f (insert e S) - inst.f S) / inst.c e := by
  rfl

/-- If `g(X) ≥ g(Y)` for nonempty `X, Y`, then `f(X) ≥ (c(X) / c(Y)) * f(Y)`. -/
theorem f_ge_of_surrogate_le {X Y : Finset V} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hg : inst.surrogate Y ≤ inst.surrogate X) :
    inst.cost X / inst.cost Y * inst.f Y ≤ inst.f X := by
  rw [inst.surrogate_of_nonempty hX, inst.surrogate_of_nonempty hY] at hg
  have hcX : 0 < inst.cost X := inst.cost_pos_of_nonempty hX
  have hcY : 0 < inst.cost Y := inst.cost_pos_of_nonempty hY
  have hmul := mul_le_mul_of_nonneg_left hg hcX.le
  have hEq : inst.cost X * (inst.f X / inst.cost X) = inst.f X :=
    mul_div_cancel₀ (inst.f X) hcX.ne'
  rw [hEq] at hmul
  calc
    inst.cost X / inst.cost Y * inst.f Y = inst.cost X * (inst.f Y / inst.cost Y) := by ring
    _ ≤ inst.f X := hmul

/-- Equivalent ratio-preserving form of `surrogate`: if `f(Y) ≥ r * c(Y)` for nonempty `Y` and
`g(Y) ≤ g(X)`, then `f(X) ≥ r * c(X)`. -/
theorem f_ge_mul_cost_of_surrogate_le {X Y : Finset V} {r : ℝ} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hYbound : r * inst.cost Y ≤ inst.f Y) (hg : inst.surrogate Y ≤ inst.surrogate X) :
    r * inst.cost X ≤ inst.f X := by
  have hcX : 0 < inst.cost X := inst.cost_pos_of_nonempty hX
  have hcY : 0 < inst.cost Y := inst.cost_pos_of_nonempty hY
  have h1 : r ≤ inst.f Y / inst.cost Y := (le_div_iff₀ hcY).mpr hYbound
  rw [inst.surrogate_of_nonempty hX, inst.surrogate_of_nonempty hY] at hg
  exact (le_div_iff₀ hcX).mp (h1.trans hg)

/-- Every finite SMC instance admits an optimal feasible subset (`pro:smk`). -/
theorem exists_optimal [Finite V] : ∃ O : Finset V, inst.IsOptimal O := by
  classical
  let _ := Fintype.ofFinite V
  let feas : Finset (Finset V) := Finset.univ.filter fun X ↦ inst.IsFeasible X
  have hne : feas.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inst.isFeasible_empty⟩⟩
  obtain ⟨O, hOmem, hOmax⟩ := feas.exists_max_image inst.f hne
  refine ⟨O, (Finset.mem_filter.mp hOmem).2, fun X hX ↦ ?_⟩
  exact hOmax X (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX⟩)

/-- Canonical optimal subset `OPT_β` for a finite SMC instance. -/
noncomputable def optSet [Finite V] : Finset V :=
  inst.exists_optimal.choose

/-- `optSet` satisfies `IsOptimal`. -/
theorem isOptimal_optSet [Finite V] : inst.IsOptimal inst.optSet :=
  inst.exists_optimal.choose_spec

/-- The maximum cardinality `K_β = max { |X| : X ⊆ V ∧ c(X) ≤ β }` of a feasible set
(`main.tex:732`). -/
noncomputable def maxFeasibleCard [Fintype V] : ℕ := by
  classical
  exact (Finset.univ.filter fun X : Finset V ↦ inst.IsFeasible X).sup Finset.card

/-- Every feasible set has cardinality at most `K_β = inst.maxFeasibleCard`. -/
theorem card_le_maxFeasibleCard [Fintype V] {X : Finset V} (hX : inst.IsFeasible X) :
    X.card ≤ inst.maxFeasibleCard := by
  classical
  unfold maxFeasibleCard
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX⟩)

/-- `K_β ≤ |V|`. -/
theorem maxFeasibleCard_le_card [Fintype V] : inst.maxFeasibleCard ≤ Fintype.card V := by
  classical
  unfold maxFeasibleCard
  exact Finset.sup_le fun X _ ↦ Finset.card_le_univ X

/-- If every feasible set has cardinality at most `k`, then `K_β ≤ k`. -/
theorem maxFeasibleCard_le [Fintype V] {k : ℕ}
    (h : ∀ X : Finset V, inst.IsFeasible X → X.card ≤ k) :
    inst.maxFeasibleCard ≤ k := by
  classical
  unfold maxFeasibleCard
  exact Finset.sup_le fun X hX ↦ h X (Finset.mem_filter.mp hX).2

/-- There exists a feasible set achieving cardinality `K_β`. -/
theorem exists_feasible_card_eq_maxFeasibleCard [Fintype V] :
    ∃ X : Finset V, inst.IsFeasible X ∧ X.card = inst.maxFeasibleCard := by
  classical
  let feas : Finset (Finset V) := Finset.univ.filter fun X ↦ inst.IsFeasible X
  have hne : feas.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inst.isFeasible_empty⟩⟩
  obtain ⟨X, hXmem, hXmax⟩ := feas.exists_max_image Finset.card hne
  refine ⟨X, (Finset.mem_filter.mp hXmem).2, le_antisymm (inst.card_le_maxFeasibleCard
    (Finset.mem_filter.mp hXmem).2) ?_⟩
  unfold maxFeasibleCard
  exact Finset.sup_le fun Y hY ↦ hXmax Y hY

/-- Every nonempty set `O` has a cost-maximizing element `o* ∈ O`. -/
theorem exists_maxCostElem {O : Finset V} (hO : O.Nonempty) :
    ∃ o ∈ O, ∀ e ∈ O, inst.c e ≤ inst.c o :=
  O.exists_max_image inst.c hO

/-- If `c(S) < c(O) - c(o*)` with `o* ∈ O`, then `O \ (S ∪ {o*})` is nonempty. -/
theorem sdiff_insert_nonempty_of_cost_lt {O S : Finset V} {o : V} (ho : o ∈ O)
    (hS : inst.cost S < inst.cost O - inst.c o) :
    (O \ insert o S).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
  have hsub : O.erase o ⊆ S := by
    intro x hx
    have hxO : x ∈ O := Finset.mem_of_mem_erase hx
    have hxne : x ≠ o := Finset.ne_of_mem_erase hx
    exact (Finset.mem_insert.mp (hemp hxO)).resolve_left hxne
  have hcost : inst.cost (O.erase o) ≤ inst.cost S := inst.cost_mono hsub
  have herase : inst.cost (O.erase o) = inst.cost O - inst.c o := by
    have hsum := Finset.add_sum_erase O inst.c ho
    dsimp only [cost, modularSum]
    linarith
  linarith

/-- No feasible set of cardinality `K_β` can have cost strictly less than `c(O) - c(o*)`, where
`O` is feasible and `o* ∈ O` maximizes cost in `O`. -/
theorem cost_ge_of_card_eq_maxFeasibleCard [Fintype V] {O S : Finset V} {o : V}
    (hO : inst.IsFeasible O) (ho : o ∈ O) (homax : ∀ e ∈ O, inst.c e ≤ inst.c o)
    (hcard : S.card = inst.maxFeasibleCard) :
    inst.cost O - inst.c o ≤ inst.cost S := by
  by_contra hlt
  push Not at hlt
  obtain ⟨v, hv⟩ := inst.sdiff_insert_nonempty_of_cost_lt ho hlt
  have hvO : v ∈ O := (Finset.mem_sdiff.mp hv).1
  have hvNot : v ∉ insert o S := (Finset.mem_sdiff.mp hv).2
  have hvS : v ∉ S := fun h ↦ hvNot (Finset.mem_insert_of_mem h)
  have hfeas : inst.IsFeasible (insert v S) := by
    unfold IsFeasible
    rw [inst.cost_insert hvS]
    have hvo : inst.c v ≤ inst.c o := homax v hvO
    have hOβ : inst.cost O ≤ inst.β := hO
    linarith
  have hle := inst.card_le_maxFeasibleCard hfeas
  rw [Finset.card_insert_of_notMem hvS, hcard] at hle
  omega

/-! ## Lemma 2: Density-Maximizing Marginal Gain Bound (`lem:greedy`) -/

/-- **Lemma 2** (`lem:greedy`, `main.tex:822-849`): if `o* ∈ O` and `v ∈ O \ (S ∪ {o*})` maximizes
the marginal density `f(e | S) / c(e)` over `O \ (S ∪ {o*})`, then
`f(v | S) ≥ (c(v) / (c(O) - c(o*))) * (f(O) - f(S ∪ {o*}))`.

The proof follows `main.tex:832-849` line by line via monotonicity, submodularity
(`IsSubmodular.sub_le_sum_marginalGain_sdiff` and `IsSubmodular.marginalGain_le`), and modularity
of `c`. Note that the inequality holds without even needing `c(S) ≤ c(O) - c(o*)` once
`v ∈ O \ (S ∪ {o*})` exists (in particular `c(O) - c(o*) ≥ c(v) > 0`). -/
theorem greedy_marginalGain_ge {O S : Finset V} {o v : V}
    (ho : o ∈ O) (hv : v ∈ O \ insert o S)
    (hvmax : ∀ u ∈ O \ insert o S, inst.density S u ≤ inst.density S v) :
    inst.c v / (inst.cost O - inst.c o) * (inst.f O - inst.f (insert o S)) ≤
      marginalGain inst.f S v := by
  have hcv_pos : 0 < inst.c v := inst.cost_pos v
  have hvO : v ∈ O := (Finset.mem_sdiff.mp hv).1
  have hvne : v ≠ o := fun h ↦ (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_insert_self o S)
  have hsub_erase : O \ insert o S ⊆ O.erase o := by
    intro u hu
    rw [Finset.mem_erase]
    exact ⟨fun h ↦ (Finset.mem_sdiff.mp hu).2 (h ▸ Finset.mem_insert_self o S),
      (Finset.mem_sdiff.mp hu).1⟩
  have herase_cost : inst.cost (O.erase o) = inst.cost O - inst.c o := by
    have hsum := Finset.add_sum_erase O inst.c ho
    dsimp only [cost, modularSum]
    linarith
  have hden_pos : 0 < inst.cost O - inst.c o := by
    rw [← herase_cost]
    exact inst.cost_pos_of_nonempty ⟨v, Finset.mem_erase.mpr ⟨hvne, hvO⟩⟩
  have hsum_le : inst.f O - inst.f (insert o S) ≤
      inst.density S v * (inst.cost O - inst.c o) := by
    calc
      inst.f O - inst.f (insert o S)
          ≤ inst.f (insert o S ∪ O) - inst.f (insert o S) := by
            gcongr
            exact inst.monotone Finset.subset_union_right
      _ ≤ ∑ u ∈ O \ insert o S, marginalGain inst.f (insert o S) u :=
            inst.submodular.sub_le_sum_marginalGain_sdiff (insert o S) O
      _ ≤ ∑ u ∈ O \ insert o S, marginalGain inst.f S u := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            exact inst.submodular.marginalGain_le u (Finset.subset_insert o S)
              (Finset.mem_sdiff.mp hu).2
      _ ≤ ∑ u ∈ O \ insert o S, inst.density S v * inst.c u := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            have hdu : inst.density S u ≤ inst.density S v := hvmax u hu
            unfold density at hdu
            exact (div_le_iff₀ (inst.cost_pos u)).mp hdu
      _ = inst.density S v * inst.cost (O \ insert o S) := by
            rw [← Finset.mul_sum]
            rfl
      _ ≤ inst.density S v * inst.cost (O.erase o) := by
            exact mul_le_mul_of_nonneg_left (inst.cost_mono hsub_erase) (inst.density_nonneg S v)
      _ = inst.density S v * (inst.cost O - inst.c o) := by
            rw [herase_cost]
  unfold density at hsum_le
  have hmul := mul_le_mul_of_nonneg_left hsum_le (div_nonneg hcv_pos.le hden_pos.le)
  refine hmul.trans_eq ?_
  have hcv_ne : inst.c v ≠ 0 := hcv_pos.ne'
  have hden_ne : inst.cost O - inst.c o ≠ 0 := hden_pos.ne'
  field_simp

end SMCInstance

/-! ## Lemma 1: Multiplicative Chernoff Lower Tail (`lem:chernoff`) -/

/-- **Lemma 1 (Chernoff Bound)** (`lem:chernoff`, `main.tex:741-745`): for `T` independent
`{0, 1}`-valued random variables `Y_1, ..., Y_T` with identical distribution `p : PMF Bool` and
expected sum `μ = T * Pr[Y_1 = 1]`, for every `η ≥ 0` (in particular every `η ∈ (0, 1)`),
`Pr[∑ i, Y_i ≤ (1 - η) * μ] ≤ exp (-η² * μ / 2)`.

Directly instantiates `Cslib.Probability.PMF.pi_sum_le_one_sub_mul`. -/
theorem chernoff_lower_tail (T : ℕ) (p : PMF Bool) {η : ℝ} (hη : 0 ≤ η) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin T ↦ p)).toOuterMeasure
      {outcome | (∑ i : Fin T, if outcome i then (1 : ℝ) else 0) ≤
        (1 - η) * ((T : ℝ) * (p true).toReal)}).toReal ≤
      Real.exp (-(η ^ 2 * ((T : ℝ) * (p true).toReal) / 2)) := by
  let score : Fin T → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  have hscore : ∀ (i : Fin T) (b : Bool), b ∈ p.support → score i b ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ b _
    cases b <;> simp [score]
  have hmean : ∑ _i : Fin T, ∑ b : Bool, (p b).toReal * score _i b =
      (T : ℝ) * (p true).toReal := by
    simp [score]
  exact Cslib.Probability.PMF.pi_sum_le_one_sub_mul (fun _ : Fin T ↦ p) score hscore
    (μ := (T : ℝ) * (p true).toReal) (δ := η) hmean.ge hη

/-! ## Section 5 Application: Weighted Directed Vertex Cover & Non-Vacuity Witness -/

/-- Closed out-neighborhood `N(S) ∪ S` coverage objective of a directed graph with adjacency
relation `edge : V → V → Prop` and nonnegative vertex weights `w : V → ℝ`
(`main.tex:1164-1166`), instantiated via `Cslib.Algorithms.Lean.Submodular.weightedCoverage`. -/
def directedVertexCover {V : Type*} [Fintype V] [DecidableEq V]
    (edge : V → V → Prop) [DecidableRel edge] (w : V → ℝ) (S : Finset V) : ℝ :=
  weightedCoverage (fun u : V ↦ insert u (Finset.univ.filter fun v ↦ edge u v)) w S

/-- Weighted directed vertex cover with nonnegative weights is normalized: `f ∅ = 0`. -/
@[simp]
theorem directedVertexCover_empty {V : Type*} [Fintype V] [DecidableEq V]
    (edge : V → V → Prop) [DecidableRel edge] (w : V → ℝ) :
    directedVertexCover edge w ∅ = 0 :=
  weightedCoverage_empty _ w

/-- Weighted directed vertex cover with nonnegative weights is monotone (`main.tex:1166`). -/
theorem monotone_directedVertexCover {V : Type*} [Fintype V] [DecidableEq V]
    (edge : V → V → Prop) [DecidableRel edge] {w : V → ℝ} (hw : ∀ u, 0 ≤ w u) :
    Monotone (directedVertexCover edge w) :=
  monotone_weightedCoverage
    (fun u : V ↦ insert u (Finset.univ.filter fun v ↦ edge u v)) hw

/-- Weighted directed vertex cover with nonnegative weights is submodular (`main.tex:1166`). -/
theorem isSubmodular_directedVertexCover {V : Type*} [Fintype V] [DecidableEq V]
    (edge : V → V → Prop) [DecidableRel edge] {w : V → ℝ} (hw : ∀ u, 0 ≤ w u) :
    IsSubmodular (directedVertexCover edge w) :=
  isSubmodular_weightedCoverage
    (fun u : V ↦ insert u (Finset.univ.filter fun v ↦ edge u v)) hw

/-- Non-degenerate intended-domain witness for `SMCInstance`: a 3-vertex directed path
`0 → 1 → 2` with unit vertex weights, unit positive costs, and a strictly submodular
(non-modular) directed vertex cover objective under budget `β = 2`. -/
theorem smcInstance_nonvacuous_witness :
    ∃ inst : SMCInstance (Fin 3),
      inst.maxFeasibleCard = 2 ∧
      inst.f {0, 1} < inst.f {0} + inst.f {1} ∧
      ∃ O : Finset (Fin 3), inst.IsOptimal O ∧ inst.f O = 3 := by
  let edge : Fin 3 → Fin 3 → Prop := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)
  let w : Fin 3 → ℝ := fun _ ↦ 1
  let inst : SMCInstance (Fin 3) :=
    { f := directedVertexCover edge w
      c := fun _ ↦ 1
      β := 2
      monotone := monotone_directedVertexCover edge (fun _ ↦ by norm_num)
      submodular := isSubmodular_directedVertexCover edge (fun _ ↦ by norm_num)
      empty_eq_zero := directedVertexCover_empty edge w
      cost_pos := fun _ ↦ by norm_num
      budget_pos := by norm_num }
  have hf0 : inst.f {0} = 2 := by
    have hcov : ({0} : Finset (Fin 3)).biUnion
        (fun u ↦ insert u (Finset.univ.filter fun v ↦ edge u v)) = {0, 1} := by
      ext v
      fin_cases v <;> simp [edge]
    unfold inst directedVertexCover weightedCoverage
    dsimp only
    rw [hcov]
    norm_num [w]
  have hf1 : inst.f {1} = 2 := by
    have hcov : ({1} : Finset (Fin 3)).biUnion
        (fun u ↦ insert u (Finset.univ.filter fun v ↦ edge u v)) = {1, 2} := by
      ext v
      fin_cases v <;> simp [edge]
    unfold inst directedVertexCover weightedCoverage
    dsimp only
    rw [hcov]
    norm_num [w]
  have hf01 : inst.f {0, 1} = 3 := by
    have hcov : ({0, 1} : Finset (Fin 3)).biUnion
        (fun u ↦ insert u (Finset.univ.filter fun v ↦ edge u v)) = Finset.univ := by
      ext v
      fin_cases v <;> simp [edge]
    unfold inst directedVertexCover weightedCoverage
    dsimp only
    rw [hcov]
    norm_num [w]
  have hfeas01 : inst.IsFeasible {0, 1} := by
    unfold SMCInstance.IsFeasible SMCInstance.cost modularSum
    norm_num [inst]
  have hK : inst.maxFeasibleCard = 2 := by
    refine le_antisymm ?_ ?_
    · classical
      unfold SMCInstance.maxFeasibleCard
      refine Finset.sup_le fun X hX ↦ ?_
      have hfeasX : inst.IsFeasible X := (Finset.mem_filter.mp hX).2
      have hcost : inst.cost X = (X.card : ℝ) := by
        simp [SMCInstance.cost, modularSum, inst]
      have hle : (X.card : ℝ) ≤ 2 := by
        simpa only [SMCInstance.IsFeasible, hcost] using hfeasX
      exact_mod_cast hle
    · simpa using inst.card_le_maxFeasibleCard hfeas01
  refine ⟨inst, hK, by linarith, {0, 1}, ⟨hfeas01, fun X _ ↦ ?_⟩, hf01⟩
  calc
    inst.f X ≤ inst.f Finset.univ := inst.monotone (Finset.subset_univ X)
    _ ≤ 3 := by
      unfold inst directedVertexCover weightedCoverage
      dsimp only
      calc
        ∑ u ∈ (Finset.univ : Finset (Fin 3)).biUnion
            (fun u ↦ insert u (Finset.univ.filter fun v ↦ edge u v)), w u
            ≤ ∑ u : Fin 3, w u :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by
                norm_num [w]
        _ = 3 := by norm_num [w]
    _ = inst.f {0, 1} := hf01.symm

end Papers.arxiv_2405_05942
