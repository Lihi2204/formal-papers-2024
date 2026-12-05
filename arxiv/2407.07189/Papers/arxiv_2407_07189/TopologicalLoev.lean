module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ivanov, D. Kamburova, N. Zlateva, "On
   Long Orbit Empty Value (LOEV) principle", arXiv:2407.07189, https://arxiv.org/abs/2407.07189,
   DOI: https://doi.org/10.1080/02331934.2026.2661838. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07189.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Sequences

/-!
# LOEV Principle in a Topological Framework (Section 2)

This module formalizes, under standard Lean axioms, Section 2 (`\label{sec:topology}`) of
M. Ivanov, D. Kamburova, and N. Zlateva, *On Long Orbit Empty Value (LOEV) principle*
(`arXiv:2407.07189`):

- **Inductive orbit construction (`\label{lem:loev-induction}`)**: `loev_induction`.
- **Vanishing-step empty value (`\label{lem:to0-empty}`)**: `empty_of_tendsto_orbitStepSup_zero`.
- **Topological LOEV principle (`\label{thm:loev-topo}`)**: `loev_topological`.
- **Topology characterization of $h$-spaces (`\label{prop:h-def-top}`)**: `IsHSpace.tendsto_iff`.
- **Neighbournets and characterization of $h$-spaces (`\label{pro:char-h-space}`)**:
  `hLevelSet`, `IsNeighbournet`, `IsDefiningNestedNeighbournets`, and `exists_isHSpace_iff`.
- **LOEV under $(\ast_2)$ (`\label{pro:loev-topo}`)**: `loev_topological_star2`.
- **Idempotency reformulation**:
  `IsIdempotentMap.exists_orbitEndingAt_not_mem_domSet_of_closure_not_subset`
  and `IsIdempotentMap.exists_orbitEndingAt_not_mem_domSet_iff`.
- **Intended-domain witnesses on `(ℝ, dist)`**: `ekelandDescentMap` (convergent Ekeland-type
  orbit ending at `0 ∉ domSet`) and `upwardJumpMap` (divergent discrete orbit), establishing
  joint non-vacuity of `loev_topological` and `loev_topological_star2`.

## Main declarations

- `Papers.«arxiv-2407.07189».loev_induction`
- `Papers.«arxiv-2407.07189».empty_of_tendsto_orbitStepSup_zero`
- `Papers.«arxiv-2407.07189».loev_topological`
- `Papers.«arxiv-2407.07189».IsHSpace.tendsto_iff`
- `Papers.«arxiv-2407.07189».hLevelSet`, `Papers.«arxiv-2407.07189».IsNeighbournet`,
  `Papers.«arxiv-2407.07189».IsDefiningNestedNeighbournets`,
  `Papers.«arxiv-2407.07189».exists_isHSpace_iff`
- `Papers.«arxiv-2407.07189».loev_topological_star2`
- `Papers.«arxiv-2407.07189».IsIdempotentMap` reformulations:
  `exists_orbitEndingAt_not_mem_domSet_of_closure_not_subset` and
  `exists_orbitEndingAt_not_mem_domSet_iff`
- `Papers.«arxiv-2407.07189».ekelandDescentMap`,
  `Papers.«arxiv-2407.07189».loev_topological_ekelandDescentMap_witness`,
  `Papers.«arxiv-2407.07189».loev_topological_star2_ekelandDescentMap_witness`,
  `Papers.«arxiv-2407.07189».upwardJumpMap`,
  `Papers.«arxiv-2407.07189».loev_topological_upwardJumpMap_witness`

## Source correspondence

- `LOEV-arxive.tex`, Section 2, Lemma 2.4 (`\label{lem:loev-induction}`, lines 129–152):
  `loev_induction`.
- `LOEV-arxive.tex`, Section 2, Lemma 2.5 (`\label{lem:to0-empty}`, lines 153–166):
  `empty_of_tendsto_orbitStepSup_zero`.
- `LOEV-arxive.tex`, Section 2, Theorem 2.3 (`\label{thm:loev-topo}`, lines 120–127, 168–170):
  `loev_topological`.
- `LOEV-arxive.tex`, Section 2, Proposition 2.6 (`\label{prop:h-def-top}`, lines 173–187):
  `IsHSpace.tendsto_iff`.
- `LOEV-arxive.tex`, Section 2, Proposition 2.7 (`\label{pro:char-h-space}`, lines 189–233):
  `hLevelSet`, `IsNeighbournet`, `IsDefiningNestedNeighbournets`, `exists_isHSpace_iff`.
- `LOEV-arxive.tex`, Section 2, Proposition 2.9 (`\label{pro:loev-topo}`, lines 249–274):
  `loev_topological_star2`.
- `LOEV-arxive.tex`, Section 2, lines 287–289:
  `IsIdempotentMap.exists_orbitEndingAt_not_mem_domSet_of_closure_not_subset`,
  `IsIdempotentMap.exists_orbitEndingAt_not_mem_domSet_iff`.

-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2407_07189

/-! ### Topological LOEV Principle -/

section TopologicalLoevCore

/-- Given a non-stationary map `S : X → Set X`, a nonnegative function `h : X → X → ℝ`
vanishing only on the diagonal, and `x₀ : X`, either there is a finite `S`-orbit starting at
`x₀` whose endpoint `u (Fin.last n)` satisfies `S (u (Fin.last n)) = ∅`, or there is an infinite
`S`-orbit `u` starting at `x₀` with
`min 1 (orbitStepSup h S (u i)) / 2 < ENNReal.ofReal (h (u (i + 1)) (u i))` for all `i`. -/
theorem loev_induction {X : Type*} {S : X → Set X} {h : X → X → ℝ}
    (hns : IsNonStationary S) (hnn : ∀ x y, 0 ≤ h x y) (h0 : ∀ x y, h x y = 0 ↔ x = y)
    (x₀ : X) :
    (∃ n : ℕ, ∃ u : Fin (n + 1) → X, IsFiniteOrbit S x₀ n u ∧ S (u (Fin.last n)) = ∅) ∨
      (∃ u : ℕ → X, IsInfiniteOrbit S x₀ u ∧
        ∀ i : ℕ, min 1 (orbitStepSup h S (u i)) / 2 < ENNReal.ofReal (h (u (i + 1)) (u i))) := by
  classical
  by_cases hfin : ∃ n : ℕ, ∃ u : Fin (n + 1) → X,
      IsFiniteOrbit S x₀ n u ∧ S (u (Fin.last n)) = ∅
  · exact Or.inl hfin
  · right
    have hchoice : ∀ x : X, (S x).Nonempty →
        ∃ y ∈ S x, min 1 (orbitStepSup h S x) / 2 < ENNReal.ofReal (h y x) :=
      fun x hx ↦ exists_half_min_lt_ofReal_of_nonempty hns hnn h0 hx
    let next : X → X := fun x ↦ if hx : (S x).Nonempty then Classical.choose (hchoice x hx) else x
    let u : ℕ → X := Nat.rec x₀ (fun _ prev ↦ next prev)
    have hu_succ (n : ℕ) : u (n + 1) = next (u n) := rfl
    have hprop : ∀ n : ℕ, (∀ k < n, u (k + 1) ∈ S (u k)) ∧ (S (u n)).Nonempty ∧
        u (n + 1) ∈ S (u n) ∧
        min 1 (orbitStepSup h S (u n)) / 2 < ENNReal.ofReal (h (u (n + 1)) (u n)) := by
      intro n
      induction n with
      | zero =>
        have hfin0 : IsFiniteOrbit S x₀ 0 (fun i : Fin 1 ↦ u i.val) := by
          rw [isFiniteOrbit_iff]
          exact ⟨rfl, fun i ↦ Fin.elim0 i⟩
        have hne : (S (u 0)).Nonempty := by
          rw [Set.nonempty_iff_ne_empty]
          intro hempty
          exact hfin ⟨0, fun i : Fin 1 ↦ u i.val, hfin0, by simpa using hempty⟩
        have hspec := Classical.choose_spec (hchoice (u 0) hne)
        have hu1 : u 1 = Classical.choose (hchoice (u 0) hne) := by
          change next (u 0) = _
          dsimp [next]
          simp [hne]
        refine ⟨fun k hk ↦ absurd hk (Nat.not_lt_zero k), hne, ?_, ?_⟩
        · simpa [hu1] using hspec.1
        · simpa [hu1] using hspec.2
      | succ n ih =>
        obtain ⟨hk_lt, _, hstep_n, _⟩ := ih
        have hk_le : ∀ k < n + 1, u (k + 1) ∈ S (u k) := fun k hk ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
          · exact hk_lt k hlt
          · exact hstep_n
        have hfin_n : IsFiniteOrbit S x₀ (n + 1) (fun i : Fin (n + 2) ↦ u i.val) := by
          rw [isFiniteOrbit_iff]
          exact ⟨rfl, fun i ↦ hk_le i.val i.isLt⟩
        have hne : (S (u (n + 1))).Nonempty := by
          rw [Set.nonempty_iff_ne_empty]
          intro hempty
          exact hfin ⟨n + 1, fun i : Fin (n + 2) ↦ u i.val, hfin_n, by simpa using hempty⟩
        have hspec := Classical.choose_spec (hchoice (u (n + 1)) hne)
        have hu_next : u (n + 2) = Classical.choose (hchoice (u (n + 1)) hne) := by
          rw [hu_succ (n + 1)]; dsimp [next]; simp [hne]
        refine ⟨hk_le, hne, ?_, ?_⟩
        · simpa [hu_next] using hspec.1
        · simpa [hu_next] using hspec.2
    refine ⟨u, ?_, fun i ↦ (hprop i).2.2.2⟩
    rw [isInfiniteOrbit_iff]
    exact ⟨rfl, fun i ↦ (hprop i).2.2.1⟩

/-- On any Hausdorff space `X` equipped with `h : X → X → ℝ` satisfying `IsHSpace h` (in
particular on any $h$-space), if `S` satisfies $(\ast_1)$ at `x₀` and `u` is a convergent
infinite `S`-orbit starting at `x₀` with limit `xbar` and `orbitStepSup h S (u i) → 0`, then
`S xbar = ∅`. -/
theorem empty_of_tendsto_orbitStepSup_zero {X : Type*} [TopologicalSpace X] [T2Space X]
    {h : X → X → ℝ} (hh : IsHSpace h) {S : X → Set X} {x₀ : X} (hS : SatisfiesStar1 S x₀)
    {u : ℕ → X} (hu_orb : IsInfiniteOrbit S x₀ u) {xbar : X}
    (hu_lim : Filter.Tendsto u Filter.atTop (nhds xbar))
    (hsup : Filter.Tendsto (fun i ↦ orbitStepSup h S (u i)) Filter.atTop (nhds 0)) :
    S xbar = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  rw [satisfiesStar1_iff] at hS
  obtain ⟨hns, hstar1⟩ := hS
  obtain ⟨φ, hφ_mono, hyφ⟩ := hstar1 u hu_orb xbar hu_lim y hy
  have hsup_sub : Filter.Tendsto (fun k ↦ orbitStepSup h S (u (φ k))) Filter.atTop (nhds 0) :=
    hsup.comp hφ_mono.tendsto_atTop
  have hhy_zero : Filter.Tendsto (fun k ↦ h y (u (φ k))) Filter.atTop (nhds 0) :=
    tendsto_of_orbitStepSup_tendsto_zero hh.nonneg hyφ hsup_sub
  have huφ_y : Filter.Tendsto (u ∘ φ) Filter.atTop (nhds y) :=
    hh.tendsto_of_tendsto_zero y (u ∘ φ) hhy_zero
  have huφ_xbar : Filter.Tendsto (u ∘ φ) Filter.atTop (nhds xbar) :=
    hu_lim.comp hφ_mono.tendsto_atTop
  have hy_eq : y = xbar := tendsto_nhds_unique huφ_y huφ_xbar
  exact hns.not_mem_self xbar (hy_eq ▸ hy)

/-- Topological LOEV principle: on any Hausdorff space `X` equipped with `h : X → X → ℝ`
satisfying `IsHSpace h` (in particular on any $h$-space), if `S : X → Set X` satisfies
$(\ast_1)$ at `x₀`, then either there is a divergent `S`-orbit starting at `x₀`, or there is an
`S`-orbit starting at `x₀` and ending at a point `xbar` with `S xbar = ∅`. -/
theorem loev_topological {X : Type*} [TopologicalSpace X] [T2Space X]
    {h : X → X → ℝ} (hh : IsHSpace h) {S : X → Set X} {x₀ : X}
    (hS : SatisfiesStar1 S x₀) :
    (∃ u : ℕ → X, IsDivergentOrbit S x₀ u) ∨
      (∃ xbar : X, IsOrbitEndingAt S x₀ xbar ∧ S xbar = ∅) := by
  by_cases ha : ∃ u : ℕ → X, IsDivergentOrbit S x₀ u
  · exact Or.inl ha
  · right
    rcases loev_induction hS.isNonStationary hh.nonneg hh.eq_zero_iff x₀ with
      ⟨n, u, hu_fin, hu_empty⟩ | ⟨u, hu_inf, hu_jump⟩
    · exact ⟨u (Fin.last n), hu_fin.isOrbitEndingAt, hu_empty⟩
    · have hconv : ∃ xbar : X, Filter.Tendsto u Filter.atTop (nhds xbar) := by
        by_contra! hdiv
        exact ha ⟨u, isDivergentOrbit_iff.2 ⟨hu_inf, hdiv⟩⟩
      obtain ⟨xbar, hlim⟩ := hconv
      have hsucc : Filter.Tendsto (fun i ↦ h (u (i + 1)) (u i)) Filter.atTop (nhds 0) :=
        hh.tendsto_succ_zero xbar u hlim
      have hsup : Filter.Tendsto (fun i ↦ orbitStepSup h S (u i)) Filter.atTop (nhds 0) :=
        tendsto_orbitStepSup_zero_of_lt hu_jump hsucc
      have hempty : S xbar = ∅ := empty_of_tendsto_orbitStepSup_zero hh hS hu_inf hlim hsup
      exact ⟨xbar, hu_inf.isOrbitEndingAt hlim, hempty⟩

end TopologicalLoevCore

/-! ### Convergence and Neighbournet Characterization of $h$-Spaces -/

section HSpaceCharacterization

/-- On any topological space `X` equipped with `h : X → X → ℝ` satisfying `IsHSpace h`, a
sequence `u` converges to `x` if and only if `h x (u n) → 0`. -/
theorem IsHSpace.tendsto_iff {X : Type*} [TopologicalSpace X] {h : X → X → ℝ}
    (hh : IsHSpace h) {x : X} {u : ℕ → X} :
    Filter.Tendsto u Filter.atTop (nhds x) ↔
      Filter.Tendsto (fun n ↦ h x (u n)) Filter.atTop (nhds 0) := by
  classical
  constructor
  · intro hu
    let v : ℕ → X := fun k ↦ if Even k then u (k / 2) else x
    have hv : Filter.Tendsto v Filter.atTop (nhds x) := by
      rw [tendsto_nhds]
      intro U hU hxU
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((tendsto_nhds.1 hu) U hU hxU)
      refine Filter.eventually_atTop.2 ⟨2 * N, fun k hk ↦ ?_⟩
      dsimp [v]
      split_ifs with hev
      · exact hN (k / 2) (by omega)
      · exact hxU
    have hsucc := hh.tendsto_succ_zero x v hv
    have hdouble : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop :=
      (strictMono_nat_of_lt_succ fun n ↦ by omega).tendsto_atTop
    refine (hsucc.comp hdouble).congr fun n ↦ ?_
    have hev : Even (2 * n) := ⟨n, by ring⟩
    have hodd : ¬ Even (2 * n + 1) := by
      rintro ⟨m, hm⟩
      omega
    simp [v, hev, hodd]
  · exact hh.tendsto_of_tendsto_zero x u

/-- Level set `{y | h x y < 1 / ((n : ℝ) + 1)}` associated with `h : X → X → ℝ` at `x : X`. -/
def hLevelSet {X : Type*} (h : X → X → ℝ) (n : ℕ) (x : X) : Set X :=
  {y | h x y < 1 / ((n : ℝ) + 1)}

theorem hLevelSet_def {X : Type*} (h : X → X → ℝ) (n : ℕ) (x : X) :
    hLevelSet h n x = {y | h x y < 1 / ((n : ℝ) + 1)} := rfl

@[simp, grind =]
theorem mem_hLevelSet_iff {X : Type*} {h : X → X → ℝ} {n : ℕ} {x y : X} :
    y ∈ hLevelSet h n x ↔ h x y < 1 / ((n : ℝ) + 1) := Iff.rfl

/-- Nesting (monotonicity) of `hLevelSet`: `hLevelSet h (n + 1) x ⊆ hLevelSet h n x`. -/
theorem hLevelSet_succ_subset {X : Type*} (h : X → X → ℝ) (n : ℕ) (x : X) :
    hLevelSet h (n + 1) x ⊆ hLevelSet h n x := by
  intro y hy
  rw [mem_hLevelSet_iff] at hy ⊢
  have hle : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  exact hy.trans_le hle

/-- A set-valued map `V : X → Set X` on a topological space `X` is a neighbournet if `V x` is a
neighborhood of `x` for every `x`. -/
def IsNeighbournet {X : Type*} [TopologicalSpace X] (V : X → Set X) : Prop :=
  ∀ x, V x ∈ nhds x

theorem isNeighbournet_def {X : Type*} [TopologicalSpace X] (V : X → Set X) :
    IsNeighbournet V = (∀ x, V x ∈ nhds x) := rfl

@[simp, grind =]
theorem isNeighbournet_iff {X : Type*} [TopologicalSpace X] {V : X → Set X} :
    IsNeighbournet V ↔ ∀ x, V x ∈ nhds x := Iff.rfl

/-- A countable nested family of neighbournets `V : ℕ → X → Set X` on a topological space `X`
that defines the topology `τ` via the neighborhood-basis openness characterization
`IsOpen U ↔ ∀ x ∈ U, ∃ n, V n x ⊆ U`, alongside singleton intersection `(⋂ n, V n x) = {x}` and
sequential divergence (`i n → ∞` whenever `u n → x` and `u n ∉ V (i n) (u (n + 1))` for all
`n`). -/
def IsDefiningNestedNeighbournets {X : Type*} [TopologicalSpace X] (V : ℕ → X → Set X) : Prop :=
  (∀ n, IsNeighbournet (V n)) ∧
    (∀ n x, V (n + 1) x ⊆ V n x) ∧
    (∀ U : Set X, IsOpen U ↔ ∀ x ∈ U, ∃ n, V n x ⊆ U) ∧
    (∀ x, (⋂ n, V n x) = {x}) ∧
    (∀ (x : X) (u : ℕ → X) (i : ℕ → ℕ),
      Filter.Tendsto u Filter.atTop (nhds x) →
      (∀ n, u n ∉ V (i n) (u (n + 1))) →
      Filter.Tendsto i Filter.atTop Filter.atTop)

theorem isDefiningNestedNeighbournets_def {X : Type*} [TopologicalSpace X]
    (V : ℕ → X → Set X) :
    IsDefiningNestedNeighbournets V =
      ((∀ n, IsNeighbournet (V n)) ∧
        (∀ n x, V (n + 1) x ⊆ V n x) ∧
        (∀ U : Set X, IsOpen U ↔ ∀ x ∈ U, ∃ n, V n x ⊆ U) ∧
        (∀ x, (⋂ n, V n x) = {x}) ∧
        (∀ (x : X) (u : ℕ → X) (i : ℕ → ℕ),
          Filter.Tendsto u Filter.atTop (nhds x) →
          (∀ n, u n ∉ V (i n) (u (n + 1))) →
          Filter.Tendsto i Filter.atTop Filter.atTop)) := rfl

@[simp, grind =]
theorem isDefiningNestedNeighbournets_iff {X : Type*} [TopologicalSpace X]
    {V : ℕ → X → Set X} :
    IsDefiningNestedNeighbournets V ↔
      (∀ n, IsNeighbournet (V n)) ∧
        (∀ n x, V (n + 1) x ⊆ V n x) ∧
        (∀ U : Set X, IsOpen U ↔ ∀ x ∈ U, ∃ n, V n x ⊆ U) ∧
        (∀ x, (⋂ n, V n x) = {x}) ∧
        (∀ (x : X) (u : ℕ → X) (i : ℕ → ℕ),
          Filter.Tendsto u Filter.atTop (nhds x) →
          (∀ n, u n ∉ V (i n) (u (n + 1))) →
          Filter.Tendsto i Filter.atTop Filter.atTop) := Iff.rfl

private theorem antitone_of_succ_subset {X : Type*} {V : ℕ → X → Set X}
    (hstep : ∀ n x, V (n + 1) x ⊆ V n x) {m n : ℕ} (hmn : m ≤ n) (x : X) :
    V n x ⊆ V m x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact (hstep (m + k) x).trans ih

/-- On any first countable topological space `X` equipped with `h : X → X → ℝ` satisfying
`IsHSpace h`, every level-set map `hLevelSet h n` is a neighbournet. -/
theorem IsHSpace.isNeighbournet_hLevelSet {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {h : X → X → ℝ} (hh : IsHSpace h) (n : ℕ) :
    IsNeighbournet (hLevelSet h n) := by
  rw [isNeighbournet_iff]
  intro x
  by_contra hnhds
  obtain ⟨u, hu_basis⟩ := (nhds x).exists_antitone_basis
  have hnot_sub : ∀ k : ℕ, ∃ y ∈ u k, y ∉ hLevelSet h n x := by
    intro k
    by_contra! hsub
    exact hnhds (Filter.mem_of_superset (hu_basis.mem k) hsub)
  choose y hy_mem hy_not using hnot_sub
  have hy_lim : Filter.Tendsto y Filter.atTop (nhds x) := hu_basis.tendsto hy_mem
  have hh_lim : Filter.Tendsto (fun k ↦ h x (y k)) Filter.atTop (nhds 0) :=
    hh.tendsto_iff.1 hy_lim
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 hh_lim _ hpos)
  have hlt : h x (y k) < 1 / ((n : ℝ) + 1) := by
    have := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hh.nonneg x (y k))] at this
    exact this
  exact hy_not k (mem_hLevelSet_iff.2 hlt)

/-- On any first countable topological space `X` equipped with `h : X → X → ℝ` satisfying
`IsHSpace h`, a set `U` is open if and only if every `x ∈ U` admits some `n` with
`hLevelSet h n x ⊆ U`. -/
theorem IsHSpace.isOpen_iff_hLevelSet {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {h : X → X → ℝ} (hh : IsHSpace h) (U : Set X) :
    IsOpen U ↔ ∀ x ∈ U, ∃ n, hLevelSet h n x ⊆ U := by
  constructor
  · intro hU x hx
    by_contra! hno
    choose y hy_mem hy_nmem using fun n ↦ Set.not_subset.1 (hno n)
    have hh_lim : Filter.Tendsto (fun n ↦ h x (y n)) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
      have hn_lt : h x (y n) < 1 / ((n : ℝ) + 1) := mem_hLevelSet_iff.1 (hy_mem n)
      have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hh.nonneg x (y n))]
      exact lt_trans hn_lt (hdiv.trans_lt hN)
    have hy_lim : Filter.Tendsto y Filter.atTop (nhds x) := hh.tendsto_of_tendsto_zero x y hh_lim
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (hy_lim (hU.mem_nhds hx))
    exact hy_nmem n (hn n le_rfl)
  · intro hsub
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨n, hn⟩ := hsub x hx
    exact Filter.mem_of_superset (hh.isNeighbournet_hLevelSet n x) hn

/-- A first countable topological space `X` (including any first countable Hausdorff space)
admits a generalized distance function `h : X → X → ℝ` satisfying `IsHSpace h` if and only if it
admits a countable defining nested family of neighbournets `IsDefiningNestedNeighbournets V`. -/
theorem exists_isHSpace_iff {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] :
    (∃ h : X → X → ℝ, IsHSpace h) ↔
      ∃ V : ℕ → X → Set X, IsDefiningNestedNeighbournets V := by
  classical
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨hLevelSet h, ?_⟩
    rw [isDefiningNestedNeighbournets_iff]
    refine ⟨hh.isNeighbournet_hLevelSet, hLevelSet_succ_subset h,
      hh.isOpen_iff_hLevelSet, fun x ↦ ?_, fun x u i hu hnot ↦ ?_⟩
    · ext y
      simp only [Set.mem_iInter, mem_hLevelSet_iff, Set.mem_singleton_iff]
      constructor
      · intro hy
        have hzero : h x y = 0 := by
          refine le_antisymm ?_ (hh.nonneg x y)
          by_contra! hpos
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
          exact absurd (hy N) (not_lt_of_ge hN.le)
        exact (hh.eq_of_eq_zero hzero).symm
      · rintro rfl n
        rw [hh.self]
        positivity
    · rw [Filter.tendsto_atTop_atTop]
      intro K
      have hsucc : Filter.Tendsto (fun n ↦ h (u (n + 1)) (u n)) Filter.atTop (nhds 0) :=
        hh.tendsto_succ_zero x u hu
      have hpos : (0 : ℝ) < 1 / ((K : ℝ) + 1) := by positivity
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 hsucc _ hpos)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hle : 1 / ((i n : ℝ) + 1) ≤ h (u (n + 1)) (u n) := by
        have hmem := hnot n
        rw [mem_hLevelSet_iff, not_lt] at hmem
        exact hmem
      have hlt : h (u (n + 1)) (u n) < 1 / ((K : ℝ) + 1) := by
        have := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hh.nonneg _ _)] at this
        exact this
      have hdiv_lt : (1 : ℝ) / ((i n : ℝ) + 1) < 1 / ((K : ℝ) + 1) := hle.trans_lt hlt
      have hcast : (K : ℝ) + 1 < (i n : ℝ) + 1 := (one_div_lt_one_div (by positivity)
        (by positivity)).1 hdiv_lt
      have hK_lt : K < i n := by exact_mod_cast (by linarith : (K : ℝ) < (i n : ℝ))
      exact Nat.le_of_lt hK_lt
  · rintro ⟨V, hV⟩
    rw [isDefiningNestedNeighbournets_iff] at hV
    obtain ⟨hneigh, hnest, hopen, hinter, hseq⟩ := hV
    let h : X → X → ℝ := fun x y ↦
      if hxy : ∃ n : ℕ, y ∉ V n x then 1 / ((Nat.find hxy : ℝ) + 1) else 0
    have hnonneg : ∀ x y, 0 ≤ h x y := fun x y ↦ by
      dsimp [h]
      split_ifs <;> positivity
    have heq_zero : ∀ x y, h x y = 0 ↔ x = y := fun x y ↦ by
      dsimp [h]
      split_ifs with hxy
      · constructor
        · intro hz
          have hpos : (0 : ℝ) < 1 / ((Nat.find hxy : ℝ) + 1) := by positivity
          exact absurd hz hpos.ne'
        · rintro rfl
          obtain ⟨n, hn⟩ := hxy
          exact absurd (mem_of_mem_nhds (hneigh n x)) hn
      · constructor
        · intro _
          push Not at hxy
          have hy_mem : y ∈ ⋂ n, V n x := Set.mem_iInter.2 hxy
          rw [hinter x, Set.mem_singleton_iff] at hy_mem
          exact hy_mem.symm
        · intro _
          rfl
    have hlt_iff : ∀ (k : ℕ) (x y : X), h x y < 1 / ((k : ℝ) + 1) ↔ y ∈ V k x := by
      intro k x y
      dsimp [h]
      split_ifs with hxy
      · constructor
        · intro hlt
          have hk_lt : k < Nat.find hxy := by
            have hcast : (k : ℝ) + 1 < (Nat.find hxy : ℝ) + 1 :=
              (one_div_lt_one_div (by positivity) (by positivity)).1 hlt
            exact_mod_cast (by linarith : (k : ℝ) < (Nat.find hxy : ℝ))
          by_contra hk_not
          exact absurd (Nat.find_le hk_not) hk_lt.not_ge
        · intro hyk
          have hspec := Nat.find_spec hxy
          have hk_lt : k < Nat.find hxy := by
            by_contra! hle
            exact hspec (antitone_of_succ_subset hnest hle x hyk)
          have hcast : (k : ℝ) + 1 < (Nat.find hxy : ℝ) + 1 := by
            exact_mod_cast Nat.add_lt_add_right hk_lt 1
          exact (one_div_lt_one_div (by positivity) (by positivity)).2 hcast
      · push Not at hxy
        exact ⟨fun _ ↦ hxy k, fun _ ↦ by positivity⟩
    refine ⟨h, isHSpace_iff.2 ⟨hnonneg, heq_zero, fun x u hu ↦ ?_, fun x u hu ↦ ?_⟩⟩
    · rw [tendsto_nhds]
      intro U hU hxU
      obtain ⟨k, hk⟩ := (hopen U).1 hU x hxU
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      filter_upwards [Metric.tendsto_nhds.1 hu (1 / ((k : ℝ) + 1)) hpos] with n hn
      have hlt : h x (u n) < 1 / ((k : ℝ) + 1) := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg x (u n))] at hn
        exact hn
      exact hk ((hlt_iff k x (u n)).1 hlt)
    · let A : Set ℕ := {n | u n ≠ u (n + 1)}
      by_cases hinf : A.Infinite
      · let φ : ℕ → ℕ := Nat.nth (· ∈ A)
        have hφ_mono : StrictMono φ := Nat.nth_strictMono hinf
        have hφ_mem : ∀ k, φ k ∈ A := fun k ↦ Nat.nth_mem_of_infinite hinf k
        have hu_const : ∀ k d : ℕ, φ k + 1 + d ≤ φ (k + 1) → u (φ k + 1 + d) = u (φ k + 1) := by
          intro k d
          induction d with
          | zero => intro _; rfl
          | succ d ih =>
            intro hle
            have hprev : u (φ k + 1 + d) = u (φ k + 1) := ih (by omega)
            have hnot_mem : φ k + 1 + d ∉ A := by
              intro hmem
              have heq_nth : φ (Nat.count (· ∈ A) (φ k + 1 + d)) = φ k + 1 + d :=
                Nat.nth_count hmem
              have hlt1 : k < Nat.count (· ∈ A) (φ k + 1 + d) :=
                hφ_mono.lt_iff_lt.1 (by rw [heq_nth]; omega)
              have hlt2 : Nat.count (· ∈ A) (φ k + 1 + d) < k + 1 :=
                hφ_mono.lt_iff_lt.1 (by rw [heq_nth]; omega)
              omega
            have heq_step : u (φ k + 1 + d) = u (φ k + 1 + d + 1) := by
              simpa [A] using hnot_mem
            rw [← add_assoc, ← heq_step, hprev]
        have hu_bridge : ∀ k : ℕ, u (φ (k + 1)) = u (φ k + 1) := fun k ↦ by
          have hlt : φ k < φ (k + 1) := hφ_mono (Nat.lt_add_one k)
          have hdiff : φ k + 1 + (φ (k + 1) - (φ k + 1)) = φ (k + 1) := by omega
          simpa [hdiff] using hu_const k (φ (k + 1) - (φ k + 1)) hdiff.le
        let v : ℕ → X := u ∘ φ
        have hv_ne : ∀ k : ℕ, v k ≠ v (k + 1) := fun k ↦ by
          dsimp [v]
          rw [hu_bridge k]
          exact hφ_mem k
        have hex_not : ∀ k : ℕ, ∃ m : ℕ, v k ∉ V m (v (k + 1)) := fun k ↦ by
          by_contra! hall
          have hmem : v k ∈ ⋂ m, V m (v (k + 1)) := Set.mem_iInter.2 hall
          rw [hinter (v (k + 1)), Set.mem_singleton_iff] at hmem
          exact hv_ne k hmem
        let idx : ℕ → ℕ := fun k ↦ Nat.find (hex_not k)
        have hidx_lim : Filter.Tendsto idx Filter.atTop Filter.atTop :=
          hseq x v idx (hu.comp hφ_mono.tendsto_atTop) fun k ↦ Nat.find_spec (hex_not k)
        have hsub_zero : Filter.Tendsto (fun k ↦ h (u (φ k + 1)) (u (φ k)))
            Filter.atTop (nhds 0) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
          obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.1 hidx_lim M
          refine Filter.eventually_atTop.2 ⟨K, fun k hk ↦ ?_⟩
          have hval : h (u (φ k + 1)) (u (φ k)) = 1 / ((idx k : ℝ) + 1) := by
            have h1 : h (v (k + 1)) (v k) = 1 / ((idx k : ℝ) + 1) := by
              dsimp [h, idx]
              simp only [hex_not k, ↓reduceDIte]
            simpa [v, hu_bridge k] using h1
          have hdiv : (1 : ℝ) / ((idx k : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right (hK k hk) 1)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg _ _), hval]
          exact hdiv.trans_lt hM
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 hsub_zero ε hε)
        refine Filter.eventually_atTop.2 ⟨φ K, fun n hn ↦ ?_⟩
        by_cases hnA : n ∈ A
        · have hcnt : φ (Nat.count (· ∈ A) n) = n := Nat.nth_count hnA
          have hKle : K ≤ Nat.count (· ∈ A) n :=
            hφ_mono.le_iff_le.1 (hcnt.symm ▸ hn)
          have hdist := hK (Nat.count (· ∈ A) n) hKle
          simpa [hcnt] using hdist
        · have heq_n : u n = u (n + 1) := by simpa [A] using hnA
          have hzero : h (u (n + 1)) (u n) = 0 := (heq_zero _ _).2 heq_n.symm
          simpa [Real.dist_eq, hzero] using hε
      · rw [Set.not_infinite] at hinf
        have hev : ∀ᶠ n in Filter.atTop, u n = u (n + 1) := by
          by_cases hne : A.Nonempty
          · obtain ⟨N, hN⟩ := hinf.bddAbove
            refine Filter.eventually_atTop.2 ⟨N + 1, fun n hn ↦ ?_⟩
            by_contra hne_step
            exact absurd (hN hne_step) (by omega)
          · rw [Set.not_nonempty_iff_eq_empty] at hne
            refine Filter.Eventually.of_forall fun n ↦ ?_
            by_contra hne_step
            have hnA : n ∈ A := hne_step
            rw [hne] at hnA
            exact hnA
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with n hn
        exact ((heq_zero _ _).2 hn.symm).symm

end HSpaceCharacterization

/-! ### LOEV Principle Under $(\ast_2)$ and Idempotency -/

section LoevStar2

/-- In a first countable Hausdorff space `X` equipped with `h : X → X → ℝ` satisfying
`IsHSpace h` (that is, an $h$-space), if `S : X → Set X` satisfies $(\ast_2)$ at `x₀`, then at
least one of the following holds:
(a) there is a finite or infinite `S`-orbit starting at `x₀` whose closure is not contained in
`domSet S`;
(b) there is a divergent `S`-orbit `u` starting at `x₀` with
`0 < limsup_i ENNReal.ofReal (h (u (i + 1)) (u i))`;
(c) there is an infinite `S`-orbit starting at `x₀` whose range is discrete. -/
theorem loev_topological_star2 {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [T2Space X] {h : X → X → ℝ} (hh : IsHSpace h) {S : X → Set X} {x₀ : X}
    (hS : SatisfiesStar2 S x₀) :
    ((∃ n : ℕ, ∃ u : Fin (n + 1) → X,
      IsFiniteOrbit S x₀ n u ∧ ¬ closure (Set.range u) ⊆ domSet S) ∨
      (∃ u : ℕ → X, IsInfiniteOrbit S x₀ u ∧ ¬ closure (Set.range u) ⊆ domSet S)) ∨
    (∃ u : ℕ → X, IsDivergentOrbit S x₀ u ∧
      0 < Filter.limsup (fun i ↦ ENNReal.ofReal (h (u (i + 1)) (u i))) Filter.atTop) ∨
    (∃ u : ℕ → X, IsInfiniteOrbit S x₀ u ∧ IsDiscreteSet (Set.range u)) := by
  by_contra! hnot
  rcases hnot with ⟨⟨hfin_cl, hinf_cl⟩, hb_not, hc_not⟩
  rcases loev_induction hS.isNonStationary hh.nonneg hh.eq_zero_iff x₀ with
    ⟨n, u, hu_fin, hu_empty⟩ | ⟨u, hu_inf, hu_jump⟩
  · have hsub : closure (Set.range u) ⊆ domSet S := hfin_cl n u hu_fin
    have hmem : u (Fin.last n) ∈ closure (Set.range u) :=
      subset_closure (Set.mem_range_self (Fin.last n))
    have hdom : (S (u (Fin.last n))).Nonempty := mem_domSet_iff.1 (hsub hmem)
    rw [hu_empty] at hdom
    exact Set.not_nonempty_empty hdom
  · have hsubseq : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : X,
        Filter.Tendsto (u ∘ φ) Filter.atTop (nhds x) := by
      by_contra hno_sub
      exact hc_not u hu_inf (isDiscreteSet_range_of_not_exists_convergent_subseq hno_sub)
    obtain ⟨φ, hφ_mono, x, huφ_lim⟩ := hsubseq
    have hx_cl : x ∈ closure (Set.range u) :=
      mem_closure_of_tendsto huφ_lim (Filter.Eventually.of_forall fun k ↦ Set.mem_range_self (φ k))
    have hx_dom : x ∈ domSet S := hinf_cl u hu_inf hx_cl
    obtain ⟨y, hy⟩ := mem_domSet_iff.1 hx_dom
    rw [satisfiesStar2_iff] at hS
    obtain ⟨hns, hstar2⟩ := hS
    obtain ⟨ψ, hψ_mono, hyψ⟩ := hstar2 u hu_inf φ hφ_mono x huφ_lim y hy
    have hstep_zero :
        Filter.Tendsto (fun i ↦ ENNReal.ofReal (h (u (i + 1)) (u i))) Filter.atTop (nhds 0) := by
      by_cases hconv : ∃ z : X, Filter.Tendsto u Filter.atTop (nhds z)
      · obtain ⟨z, hz⟩ := hconv
        simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hh.tendsto_succ_zero z u hz)
      · push Not at hconv
        have hdiv : IsDivergentOrbit S x₀ u := isDivergentOrbit_iff.2 ⟨hu_inf, hconv⟩
        have hls_zero :
            Filter.limsup (fun i ↦ ENNReal.ofReal (h (u (i + 1)) (u i))) Filter.atTop ≤ 0 :=
          hb_not u hdiv
        exact tendsto_of_le_liminf_of_limsup_le bot_le hls_zero
    have hcomp_zero :
        Filter.Tendsto (fun j ↦ ENNReal.ofReal (h (u (φ (ψ j) + 1)) (u (φ (ψ j)))))
          Filter.atTop (nhds 0) :=
      hstep_zero.comp (hφ_mono.comp hψ_mono).tendsto_atTop
    have hmin_le : ∀ j : ℕ,
        min 1 (ENNReal.ofReal (h y (u (φ (ψ j))))) / 2 ≤
          ENNReal.ofReal (h (u (φ (ψ j) + 1)) (u (φ (ψ j)))) := by
      intro j
      have h1 : ENNReal.ofReal (h y (u (φ (ψ j)))) ≤ orbitStepSup h S (u (φ (ψ j))) :=
        le_orbitStepSup (hyψ j)
      have h2 : min 1 (ENNReal.ofReal (h y (u (φ (ψ j))))) / 2 ≤
          min 1 (orbitStepSup h S (u (φ (ψ j)))) / 2 := by
        gcongr
      exact h2.trans (hu_jump (φ (ψ j))).le
    have hy_ofReal_zero :
        Filter.Tendsto (fun j ↦ ENNReal.ofReal (h y (u (φ (ψ j))))) Filter.atTop (nhds 0) :=
      tendsto_zero_of_min_one_div_two_le hmin_le hcomp_zero
    have hy_zero :
        Filter.Tendsto (fun j ↦ h y (u (φ (ψ j)))) Filter.atTop (nhds 0) :=
      tendsto_of_ofReal_tendsto_zero (fun j ↦ hh.nonneg y _) hy_ofReal_zero
    have huφψ_y : Filter.Tendsto (u ∘ φ ∘ ψ) Filter.atTop (nhds y) :=
      hh.tendsto_of_tendsto_zero y (u ∘ φ ∘ ψ) hy_zero
    have huφψ_x : Filter.Tendsto (u ∘ φ ∘ ψ) Filter.atTop (nhds x) :=
      huφ_lim.comp hψ_mono.tendsto_atTop
    have hy_eq : y = x := tendsto_nhds_unique huφψ_y huφψ_x
    exact hns.not_mem_self x (hy_eq ▸ hy)

/-- In a first countable `T₁` space `X`, for an idempotent map `S : X → Set X`, if there is a
finite or infinite `S`-orbit starting at `x₀` whose closure is not contained in `domSet S`, then
there is an `S`-orbit starting at `x₀` and ending at a point outside `domSet S`. -/
theorem IsIdempotentMap.exists_orbitEndingAt_not_mem_domSet_of_closure_not_subset
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [T1Space X]
    {S : X → Set X} (hid : IsIdempotentMap S) {x₀ : X}
    (h : (∃ n : ℕ, ∃ u : Fin (n + 1) → X,
      IsFiniteOrbit S x₀ n u ∧ ¬ closure (Set.range u) ⊆ domSet S) ∨
      (∃ u : ℕ → X, IsInfiniteOrbit S x₀ u ∧ ¬ closure (Set.range u) ⊆ domSet S)) :
    ∃ xbar : X, IsOrbitEndingAt S x₀ xbar ∧ xbar ∉ domSet S := by
  classical
  rcases h with ⟨n, u, hu_fin, hu_cl⟩ | ⟨u, hu_inf, hu_cl⟩
  · have hclosed : IsClosed (Set.range u) := (Set.finite_range u).isClosed
    rw [hclosed.closure_eq, Set.not_subset] at hu_cl
    obtain ⟨xbar, ⟨k, rfl⟩, hxbar_ndom⟩ := hu_cl
    exact ⟨u k, (hu_fin.truncate k).isOrbitEndingAt, hxbar_ndom⟩
  · rw [Set.not_subset] at hu_cl
    obtain ⟨xbar, hxbar_cl, hxbar_ndom⟩ := hu_cl
    by_cases hxbar_mem : xbar ∈ Set.range u
    · obtain ⟨k, rfl⟩ := hxbar_mem
      exact ⟨u k, (hu_inf.take k).isOrbitEndingAt, hxbar_ndom⟩
    · obtain ⟨v, hv_mem, hv_lim⟩ := mem_closure_iff_seq_limit.1 hxbar_cl
      choose m hm using hv_mem
      have hm_atTop : Filter.Tendsto m Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro N
        by_contra! hfreq
        have hinf : ∃ n < N, ∀ M : ℕ, ∃ k ≥ M, m k = n := by
          by_contra! hfin
          choose B hB using hfin
          let M : ℕ := Finset.sup (Finset.range N) fun n ↦ if h : n < N then B n h else 0
          obtain ⟨k, hkM, hmk⟩ := hfreq M
          have hkB : k ≥ B (m k) hmk := hkM.trans' (by
            have hmem : m k ∈ Finset.range N := Finset.mem_range.2 hmk
            have := Finset.le_sup (f := fun n ↦ if h : n < N then B n h else 0) hmem
            simpa [hmk] using this)
          exact hB (m k) hmk k hkB rfl
        obtain ⟨n, _, hn_inf⟩ := hinf
        obtain ⟨ψ, hψ_mono, hψ_eq⟩ :=
          Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.2 hn_inf)
        have hconst : Filter.Tendsto (fun _ : ℕ ↦ u n) Filter.atTop (nhds xbar) :=
          (hv_lim.comp hψ_mono.tendsto_atTop).congr fun j ↦ by simp [← hm (ψ j), hψ_eq j]
        rw [tendsto_const_nhds_iff] at hconst
        exact hxbar_mem ⟨n, hconst⟩
      have hstep : ∀ k : ℕ, ∃ j > k, m j > m k := fun k ↦ by
        obtain ⟨j, hj⟩ := (Filter.tendsto_atTop_atTop.1 hm_atTop) (m k + 1)
        exact ⟨max j (k + 1), by omega, by have := hj (max j (k + 1)) (le_max_left _ _); omega⟩
      let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ Classical.choose (hstep prev))
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
        (Classical.choose_spec (hstep (φ k))).1
      have hmφ_mono : StrictMono (m ∘ φ) := strictMono_nat_of_lt_succ fun k ↦
        (Classical.choose_spec (hstep (φ k))).2
      let ψ : ℕ → ℕ := fun j ↦ if j = 0 then 0 else m (φ j)
      let w : ℕ → X := u ∘ ψ
      have hw_orb : IsInfiniteOrbit S x₀ w := by
        rw [isInfiniteOrbit_iff]
        refine ⟨by simp [w, ψ, hu_inf.head], fun j ↦ ?_⟩
        cases j with
        | zero =>
          have h01 : 0 < m (φ 1) := lt_of_le_of_lt (Nat.zero_le (m (φ 0))) (hmφ_mono zero_lt_one)
          simpa [w, ψ] using hid.mem_of_lt_infiniteOrbit hu_inf h01
        | succ j =>
          have hjj : m (φ (j + 1)) < m (φ (j + 2)) := hmφ_mono (Nat.lt_succ_self (j + 1))
          simpa [w, ψ] using hid.mem_of_lt_infiniteOrbit hu_inf hjj
      have hw_lim : Filter.Tendsto w Filter.atTop (nhds xbar) := by
        have hvφ : Filter.Tendsto (v ∘ φ) Filter.atTop (nhds xbar) :=
          hv_lim.comp hφ_mono.tendsto_atTop
        refine hvφ.congr' (Filter.eventually_atTop.2 ⟨1, fun j hj ↦ ?_⟩)
        simp [w, ψ, Nat.ne_of_gt hj, hm (φ j)]
      exact ⟨xbar, hw_orb.isOrbitEndingAt hw_lim, hxbar_ndom⟩

/-- In a first countable `T₁` space `X`, for an idempotent map `S : X → Set X`, the existence
of a finite or infinite `S`-orbit starting at `x₀` whose closure is not contained in `domSet S`
is equivalent to the existence of an `S`-orbit starting at `x₀` and ending outside `domSet S`. -/
theorem IsIdempotentMap.exists_orbitEndingAt_not_mem_domSet_iff
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [T1Space X]
    {S : X → Set X} (hid : IsIdempotentMap S) (x₀ : X) :
    ((∃ n : ℕ, ∃ u : Fin (n + 1) → X,
      IsFiniteOrbit S x₀ n u ∧ ¬ closure (Set.range u) ⊆ domSet S) ∨
      (∃ u : ℕ → X, IsInfiniteOrbit S x₀ u ∧ ¬ closure (Set.range u) ⊆ domSet S)) ↔
      ∃ xbar : X, IsOrbitEndingAt S x₀ xbar ∧ xbar ∉ domSet S := by
  constructor
  · exact hid.exists_orbitEndingAt_not_mem_domSet_of_closure_not_subset
  · rintro ⟨xbar, horb, hndom⟩
    rw [isOrbitEndingAt_iff] at horb
    rcases horb with ⟨n, u, hu_fin, rfl⟩ | ⟨u, hu_inf, hu_lim⟩
    · refine Or.inl ⟨n, u, hu_fin, fun hsub ↦ ?_⟩
      exact hndom (hsub (subset_closure (Set.mem_range_self (Fin.last n))))
    · refine Or.inr ⟨u, hu_inf, fun hsub ↦ ?_⟩
      have hx_cl : xbar ∈ closure (Set.range u) :=
        mem_closure_of_tendsto hu_lim (Filter.Eventually.of_forall fun k ↦ Set.mem_range_self k)
      exact hndom (hsub hx_cl)

end LoevStar2

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses on `(ℝ, dist)` -/

section Witnesses

/-- Ekeland-type variational descent map on `ℝ`: `y ∈ ekelandDescentMap x` iff
`|y| + dist y x / 2 < |x|`. -/
def ekelandDescentMap (x : ℝ) : Set ℝ :=
  {y | |y| + dist y x / 2 < |x|}

theorem ekelandDescentMap_def (x : ℝ) :
    ekelandDescentMap x = {y | |y| + dist y x / 2 < |x|} := rfl

@[simp, grind =]
theorem mem_ekelandDescentMap_iff {x y : ℝ} :
    y ∈ ekelandDescentMap x ↔ |y| + dist y x / 2 < |x| := Iff.rfl

/-- `ekelandDescentMap` is non-stationary. -/
theorem isNonStationary_ekelandDescentMap : IsNonStationary ekelandDescentMap := by
  rw [isNonStationary_iff]
  intro x hx
  rw [mem_ekelandDescentMap_iff, dist_self, zero_div, add_zero] at hx
  exact lt_irrefl _ hx

/-- `ekelandDescentMap` is idempotent (by the triangle inequality). -/
theorem isIdempotentMap_ekelandDescentMap : IsIdempotentMap ekelandDescentMap := by
  rw [isIdempotentMap_iff]
  intro x y z hy hz
  rw [mem_ekelandDescentMap_iff] at hy hz ⊢
  have htri : dist z x ≤ dist z y + dist y x := dist_triangle z y x
  linarith

/-- `ekelandDescentMap` satisfies $(\ast)$ on `ℝ`. -/
theorem satisfiesStar_ekelandDescentMap : SatisfiesStar ekelandDescentMap := by
  rw [satisfiesStar_iff]
  refine ⟨isNonStationary_ekelandDescentMap, fun x y hy u hu ↦ ?_⟩
  rw [mem_ekelandDescentMap_iff] at hy
  have hcont : Continuous (fun z : ℝ ↦ |z| - dist y z / 2) :=
    continuous_abs.sub ((continuous_const.dist continuous_id).div_const 2)
  have hlim : Filter.Tendsto (fun n ↦ |u n| - dist y (u n) / 2) Filter.atTop
      (nhds (|x| - dist y x / 2)) := (hcont.tendsto x).comp hu
  have hlt : |y| < |x| - dist y x / 2 := by linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (hlim (Ioi_mem_nhds hlt))
  refine ⟨fun k ↦ k + N, fun a b hab ↦ Nat.add_lt_add_right hab N, fun k ↦ ?_⟩
  have hk := hN (k + N) (Nat.le_add_left N k)
  rw [mem_ekelandDescentMap_iff]
  linarith [hk.out]

/-- `ekelandDescentMap` vanishes at `0`: `ekelandDescentMap 0 = ∅`. -/
theorem ekelandDescentMap_zero : ekelandDescentMap 0 = ∅ := by
  ext y
  simp only [mem_ekelandDescentMap_iff, abs_zero, Set.mem_empty_iff_false, iff_false, not_lt]
  positivity

/-- The geometric sequence `n ↦ (1 / 2 : ℝ) ^ n` is an infinite `ekelandDescentMap`-orbit
starting at `1` and converging to `0`. -/
theorem isInfiniteOrbit_ekelandDescentMap_halfPow :
    IsInfiniteOrbit ekelandDescentMap 1 (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) ∧
      Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
  refine ⟨isInfiniteOrbit_iff.2 ⟨pow_zero _, fun i ↦ ?_⟩, ?_⟩
  · rw [mem_ekelandDescentMap_iff, Real.dist_eq]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ i := by positivity
    have hpos1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (i + 1) := by positivity
    rw [abs_of_pos hpos, abs_of_pos hpos1, pow_succ]
    have hsub : |(1 / 2 : ℝ) ^ i * (1 / 2) - (1 / 2 : ℝ) ^ i| = (1 / 2 : ℝ) ^ i / 2 := by
      have hneg : (1 / 2 : ℝ) ^ i * (1 / 2) - (1 / 2 : ℝ) ^ i = -((1 / 2 : ℝ) ^ i / 2) := by
        ring
      rw [hneg, abs_neg, abs_of_pos (half_pos hpos)]
    rw [hsub]
    linarith
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Witness for `loev_topological` on `(ℝ, dist)` via `ekelandDescentMap` at `x₀ = 1`: both
hypotheses hold and the empty-value endpoint alternative is realized at `0`. -/
theorem loev_topological_ekelandDescentMap_witness :
    IsHSpace (dist : ℝ → ℝ → ℝ) ∧ SatisfiesStar1 ekelandDescentMap 1 ∧
      ((∃ u : ℕ → ℝ, IsDivergentOrbit ekelandDescentMap 1 u) ∨
        (∃ xbar : ℝ, IsOrbitEndingAt ekelandDescentMap 1 xbar ∧
          ekelandDescentMap xbar = ∅)) ∧
      (IsOrbitEndingAt ekelandDescentMap 1 0 ∧ ekelandDescentMap 0 = ∅) := by
  have hh : IsHSpace (dist : ℝ → ℝ → ℝ) := isHSpace_dist
  have hS1 : SatisfiesStar1 ekelandDescentMap 1 :=
    satisfiesStar_ekelandDescentMap.satisfiesStar1 1
  have hloev := loev_topological hh hS1
  have horb := isInfiniteOrbit_ekelandDescentMap_halfPow
  exact ⟨hh, hS1, hloev, horb.1.isOrbitEndingAt horb.2, ekelandDescentMap_zero⟩

/-- Witness for `loev_topological_star2` on `(ℝ, dist)` via `ekelandDescentMap` at `x₀ = 1`:
`ekelandDescentMap` is idempotent, satisfies $(\ast_2)$ at `1`, and admits an infinite orbit
whose closure is not contained in `domSet ekelandDescentMap`. -/
theorem loev_topological_star2_ekelandDescentMap_witness :
    IsHSpace (dist : ℝ → ℝ → ℝ) ∧ SatisfiesStar2 ekelandDescentMap 1 ∧
      IsIdempotentMap ekelandDescentMap ∧
      (∃ u : ℕ → ℝ, IsInfiniteOrbit ekelandDescentMap 1 u ∧
        ¬ closure (Set.range u) ⊆ domSet ekelandDescentMap) := by
  have hh : IsHSpace (dist : ℝ → ℝ → ℝ) := isHSpace_dist
  have hS2 : SatisfiesStar2 ekelandDescentMap 1 :=
    satisfiesStar_ekelandDescentMap.satisfiesStar2 1
  obtain ⟨horb, hlim⟩ := isInfiniteOrbit_ekelandDescentMap_halfPow
  refine ⟨hh, hS2, isIdempotentMap_ekelandDescentMap, fun n ↦ (1 / 2 : ℝ) ^ n, horb, ?_⟩
  intro hsub
  have h0_cl : (0 : ℝ) ∈ closure (Set.range (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)) :=
    mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ Set.mem_range_self k)
  have h0_dom : (0 : ℝ) ∈ domSet ekelandDescentMap := hsub h0_cl
  rw [mem_domSet_iff, ekelandDescentMap_zero] at h0_dom
  exact Set.not_nonempty_empty h0_dom

/-- Non-empty-everywhere jump map on `ℝ`: `y ∈ upwardJumpMap x` iff `x + 1 / 2 < y`. -/
def upwardJumpMap (x : ℝ) : Set ℝ := {y | x + 1 / 2 < y}

theorem upwardJumpMap_def (x : ℝ) : upwardJumpMap x = {y | x + 1 / 2 < y} := rfl

@[simp, grind =]
theorem mem_upwardJumpMap_iff {x y : ℝ} : y ∈ upwardJumpMap x ↔ x + 1 / 2 < y := Iff.rfl

/-- `upwardJumpMap` satisfies $(\ast)$ on `ℝ` and has nonempty values everywhere. -/
theorem satisfiesStar_upwardJumpMap :
    SatisfiesStar upwardJumpMap ∧ ∀ x : ℝ, (upwardJumpMap x).Nonempty := by
  refine ⟨satisfiesStar_iff.2 ⟨isNonStationary_iff.2 fun x hx ↦ ?_, fun x y hy u hu ↦ ?_⟩,
    fun x ↦ ⟨x + 1, ?_⟩⟩
  · rw [mem_upwardJumpMap_iff] at hx
    linarith
  · rw [mem_upwardJumpMap_iff] at hy
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hu (Iio_mem_nhds (by linarith : x < y - 1 / 2)))
    refine ⟨fun k ↦ k + N, fun a b hab ↦ Nat.add_lt_add_right hab N, fun k ↦ ?_⟩
    rw [mem_upwardJumpMap_iff]
    linarith [(hN (k + N) (Nat.le_add_left N k)).out]
  · rw [mem_upwardJumpMap_iff]
    linarith

/-- Witness on `(ℝ, dist)` via `upwardJumpMap` at `x₀ = 0`: `upwardJumpMap` satisfies
$(\ast_2)$ at `0`, and `n ↦ (n : ℝ)` is a divergent orbit with positive step `limsup` and
discrete range. -/
theorem loev_topological_upwardJumpMap_witness :
    IsHSpace (dist : ℝ → ℝ → ℝ) ∧ SatisfiesStar2 upwardJumpMap 0 ∧
      IsDivergentOrbit upwardJumpMap 0 (fun n : ℕ ↦ (n : ℝ)) ∧
      (0 < Filter.limsup (fun i : ℕ ↦
        ENNReal.ofReal (dist (((i + 1 : ℕ) : ℝ)) (i : ℝ))) Filter.atTop) ∧
      IsDiscreteSet (Set.range (fun n : ℕ ↦ (n : ℝ))) := by
  have hh : IsHSpace (dist : ℝ → ℝ → ℝ) := isHSpace_dist
  have hS2 : SatisfiesStar2 upwardJumpMap 0 :=
    satisfiesStar_upwardJumpMap.1.satisfiesStar2 0
  have horb : IsInfiniteOrbit upwardJumpMap 0 (fun n : ℕ ↦ (n : ℝ)) := by
    rw [isInfiniteOrbit_iff]
    refine ⟨Nat.cast_zero, fun i ↦ ?_⟩
    rw [mem_upwardJumpMap_iff]
    push_cast
    linarith
  have hno_sub : ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : ℝ,
      Filter.Tendsto ((fun n : ℕ ↦ (n : ℝ)) ∘ φ) Filter.atTop (nhds x) := by
    rintro ⟨φ, hφ_mono, x, hlim⟩
    have hnat : Filter.Tendsto (fun k ↦ ((φ k : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
    exact not_tendsto_atTop_of_tendsto_nhds hlim hnat
  have hdiv : IsDivergentOrbit upwardJumpMap 0 (fun n : ℕ ↦ (n : ℝ)) := by
    rw [isDivergentOrbit_iff]
    exact ⟨horb, fun x hx ↦ hno_sub ⟨id, strictMono_id, x, hx⟩⟩
  have hlimsup : 0 < Filter.limsup (fun i : ℕ ↦
      ENNReal.ofReal (dist (((i + 1 : ℕ) : ℝ)) (i : ℝ))) Filter.atTop := by
    have hconst : (fun i : ℕ ↦ ENNReal.ofReal (dist (((i + 1 : ℕ) : ℝ)) (i : ℝ))) =
        fun _ ↦ 1 := by
      ext i
      rw [Real.dist_eq]
      push_cast
      have : (i : ℝ) + 1 - (i : ℝ) = 1 := by ring
      rw [this, abs_one, ENNReal.ofReal_one]
    rw [hconst, Filter.limsup_const]
    exact one_pos
  exact ⟨hh, hS2, hdiv, hlimsup, isDiscreteSet_range_of_not_exists_convergent_subseq hno_sub⟩

end Witnesses

end Papers.arxiv_2407_07189
