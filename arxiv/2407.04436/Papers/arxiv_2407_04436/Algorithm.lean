module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bikram Adhikary and Md Abu Talhamainuddin Ansary, "A Tunneling Method for Nonlinear Multi-objective
Optimization Problems", arXiv:2407.04436 (2025-10-03 revision; formatted for Annals of Mathematical
Sciences and Applications, 2026), https://arxiv.org/abs/2407.04436. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_04436.Tunneling
public import Mathlib.Data.Finset.Card

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multi-Objective Tunneling Algorithm and Pareto Front Filtering

This module formalizes Section 3.1 (Algorithm 1) and the reference-front construction of Bikram
Adhikary and Md Abu Talhamainuddin Ansary, *A Tunneling Method for Nonlinear Multi-objective
Optimization Problems* (`arXiv:2407.04436`, `2025-10-03` revision `tunnel_amsa_final.tex`,
formatted for *Annals of Mathematical Sciences and Applications*, 2026):

- **Nondominated filtering (`Papers.arxiv_2407_04436.Dominates`,
  `Papers.arxiv_2407_04436.filterNondominated`, `Papers.arxiv_2407_04436.pooledFront`,
  `Papers.arxiv_2407_04436.referenceFront`)**: constructs `PF` from `WPF`, `PFT` from `WPFT`, and
  the multi-solver reference front `F_p` from `⋃_s F_{p,s}` by removing all dominated objective
  vectors, proving idempotence, pairwise nondomination, coincidence with
  `Multiobjective.IsEfficient`
  on the finite set, and external stability
  (`Papers.arxiv_2407_04436.exists_le_mem_filterNondominated`).
- **Tunneling loop and MOTM front construction (`Papers.arxiv_2407_04436.tunnelingStep`,
  `Papers.arxiv_2407_04436.tunnelingLoop`, `Papers.arxiv_2407_04436.wpfBefore`,
  `Papers.arxiv_2407_04436.pfBefore`, `Papers.arxiv_2407_04436.wpfAfter`,
  `Papers.arxiv_2407_04436.pfAfter`)**: formalizes Phase 1, Phase 2, and the Output filtering of
  Algorithm 1 with explicit attempt cap `aMax : ℕ`, convergence tolerance `ε`, and the stationary
  global-optimum fallback `solveTP z = z` when `tunnelingFeasibleSet` is empty
  (`Papers.arxiv_2407_04436.tunnelingStep_stationary_of_empty`), proving monotone coordinatewise
  objective non-increase (`Papers.arxiv_2407_04436.tunnelingLoop_mono_obj`), dominance improvement
  of `pfAfter` over converged Phase 1 points
  (`Papers.arxiv_2407_04436.exists_le_mem_pfAfter_of_converged`), and a concrete smooth non-convex
  bi-objective escape witness (`Papers.arxiv_2407_04436.exists_nontrivial_tunnelingLoop_witness`).

## Main declarations

- `Papers.arxiv_2407_04436.Dominates`, `Papers.arxiv_2407_04436.filterNondominated`,
  `Papers.arxiv_2407_04436.pooledFront`, `Papers.arxiv_2407_04436.referenceFront`,
  `Papers.arxiv_2407_04436.filterNondominated_subset`,
  `Papers.arxiv_2407_04436.not_dominates_of_mem_filterNondominated`,
  `Papers.arxiv_2407_04436.exists_le_mem_filterNondominated`,
  `Papers.arxiv_2407_04436.filterNondominated_idem`,
  `Papers.arxiv_2407_04436.mem_filterNondominated_iff_isEfficient`,
  `Papers.arxiv_2407_04436.referenceFront_nonempty`.
- `Papers.arxiv_2407_04436.tunnelingStep`, `Papers.arxiv_2407_04436.tunnelingLoop`,
  `Papers.arxiv_2407_04436.tunnelingStep_stationary_of_empty`,
  `Papers.arxiv_2407_04436.tunnelingLoop_mono_obj`, `Papers.arxiv_2407_04436.wpfBefore`,
  `Papers.arxiv_2407_04436.pfBefore`, `Papers.arxiv_2407_04436.wpfAfter`,
  `Papers.arxiv_2407_04436.pfAfter`,
  `Papers.arxiv_2407_04436.exists_le_mem_pfAfter_of_converged`,
  `Papers.arxiv_2407_04436.exists_nontrivial_tunnelingLoop_witness`.

## Source correspondence

Anchored to `tunnel_amsa_final.tex`:

- Section 3, item (III) (line 198) and Section 3.1 (Algorithm 1, lines 315–367):
  `Papers.arxiv_2407_04436.Dominates`, `Papers.arxiv_2407_04436.filterNondominated`,
  `Papers.arxiv_2407_04436.tunnelingStep`,
  `Papers.arxiv_2407_04436.tunnelingStep_stationary_of_empty`,
  `Papers.arxiv_2407_04436.tunnelingLoop`, `Papers.arxiv_2407_04436.tunnelingLoop_mono_obj`,
  `Papers.arxiv_2407_04436.wpfBefore`, `Papers.arxiv_2407_04436.pfBefore`,
  `Papers.arxiv_2407_04436.wpfAfter`, `Papers.arxiv_2407_04436.pfAfter`,
  `Papers.arxiv_2407_04436.exists_le_mem_pfAfter_of_converged`,
  `Papers.arxiv_2407_04436.exists_nontrivial_tunnelingLoop_witness`.
- Section 4 (pooled reference front `F_p`, lines 454–455, 470):
  `Papers.arxiv_2407_04436.pooledFront`, `Papers.arxiv_2407_04436.referenceFront`,
  `Papers.arxiv_2407_04436.referenceFront_nonempty`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2407_04436

/-! ### Pareto dominance and finite nondominated filtering -/

section Filtering

variable {m : ℕ}

/-- Componentwise Pareto dominance on objective space `Fin m → ℝ`: `y` dominates `z` iff
`y ≤ z` componentwise and `y ≠ z`. -/
def Dominates (y z : Fin m → ℝ) : Prop :=
  (∀ k : Fin m, y k ≤ z k) ∧ y ≠ z

/-- Definitional unfolding of `Papers.arxiv_2407_04436.Dominates`. -/
theorem dominates_def (y z : Fin m → ℝ) :
    Dominates y z = ((∀ k : Fin m, y k ≤ z k) ∧ y ≠ z) := rfl

/-- Characterization of `Papers.arxiv_2407_04436.Dominates`. -/
@[simp, grind =]
theorem dominates_iff {y z : Fin m → ℝ} :
    Dominates y z ↔ (∀ k : Fin m, y k ≤ z k) ∧ y ≠ z := Iff.rfl

/-- `Dominates` coincides with strict inequality `<` in the product partial order on `Fin m → ℝ`. -/
theorem dominates_iff_lt {y z : Fin m → ℝ} : Dominates y z ↔ y < z := by
  rw [dominates_iff, lt_iff_le_and_ne]
  rfl

/-- `Dominates` is irreflexive. -/
theorem Dominates.irrefl (y : Fin m → ℝ) : ¬ Dominates y y := fun h ↦ h.2 rfl

/-- `Dominates` is transitive. -/
theorem Dominates.trans {x y z : Fin m → ℝ} (hxy : Dominates x y) (hyz : Dominates y z) :
    Dominates x z :=
  dominates_iff_lt.mpr ((dominates_iff_lt.mp hxy).trans (dominates_iff_lt.mp hyz))

/-- `Dominates` is asymmetric. -/
theorem Dominates.asymm {y z : Fin m → ℝ} (hyz : Dominates y z) : ¬ Dominates z y :=
  fun hzy ↦ Dominates.irrefl y (hyz.trans hzy)

/-- Finite nondominated filtering: retains all objective vectors `z ∈ S` not dominated by any
`y ∈ S`. -/
noncomputable def filterNondominated (S : Finset (Fin m → ℝ)) : Finset (Fin m → ℝ) := by
  classical exact S.filter fun z ↦ ∀ y ∈ S, ¬ Dominates y z

/-- Definitional unfolding of `Papers.arxiv_2407_04436.filterNondominated`. -/
theorem filterNondominated_def (S : Finset (Fin m → ℝ)) :
    filterNondominated S =
      by classical exact S.filter fun z ↦ ∀ y ∈ S, ¬ Dominates y z := rfl

/-- Membership characterization for `Papers.arxiv_2407_04436.filterNondominated`. -/
@[simp, grind =]
theorem mem_filterNondominated_iff {S : Finset (Fin m → ℝ)} {z : Fin m → ℝ} :
    z ∈ filterNondominated S ↔ z ∈ S ∧ ∀ y ∈ S, ¬ Dominates y z := by
  classical
  simp [filterNondominated]

/-- `filterNondominated S` is a subset of `S`. -/
theorem filterNondominated_subset (S : Finset (Fin m → ℝ)) : filterNondominated S ⊆ S :=
  fun _ hz ↦ (mem_filterNondominated_iff.mp hz).1

/-- No element of `filterNondominated S` dominates another element of `filterNondominated S`. -/
theorem not_dominates_of_mem_filterNondominated {S : Finset (Fin m → ℝ)} {y z : Fin m → ℝ}
    (hy : y ∈ filterNondominated S) (hz : z ∈ filterNondominated S) : ¬ Dominates y z :=
  (mem_filterNondominated_iff.mp hz).2 y (filterNondominated_subset S hy)

/-- Membership in `filterNondominated S` coincides with Pareto efficiency
(`Multiobjective.IsEfficient`) of the identity map on `(S : Set (Fin m → ℝ))`. -/
theorem mem_filterNondominated_iff_isEfficient {S : Finset (Fin m → ℝ)} {z : Fin m → ℝ} :
    z ∈ filterNondominated S ↔ Multiobjective.IsEfficient (S : Set (Fin m → ℝ)) id z := by
  rw [mem_filterNondominated_iff, Multiobjective.isEfficient_iff]
  refine and_congr Iff.rfl (forall₂_congr fun y _ ↦ ?_)
  rw [dominates_iff_lt]
  rfl

/-- Every point `z` of a finite candidate set `S` is weakly dominated (`y ≤ z`) by some point
`y ∈ filterNondominated S` (external stability of finite Pareto fronts). -/
theorem exists_le_mem_filterNondominated {S : Finset (Fin m → ℝ)} {z : Fin m → ℝ} (hz : z ∈ S) :
    ∃ y ∈ filterNondominated S, ∀ k : Fin m, y k ≤ z k := by
  classical
  let D : Finset (Fin m → ℝ) := S.filter fun w ↦ ∀ k : Fin m, w k ≤ z k
  have hzD : z ∈ D := Finset.mem_filter.mpr ⟨hz, fun _ ↦ le_rfl⟩
  have hD_ne : D.Nonempty := ⟨z, hzD⟩
  obtain ⟨y, hyD, hymin⟩ := Finset.exists_min_image D (fun w ↦ ∑ k : Fin m, w k) hD_ne
  obtain ⟨hyS, hy_le⟩ := Finset.mem_filter.mp hyD
  refine ⟨y, mem_filterNondominated_iff.mpr ⟨hyS, fun w hwS hdom ↦ ?_⟩, hy_le⟩
  have hwD : w ∈ D := Finset.mem_filter.mpr ⟨hwS, fun k ↦ (hdom.1 k).trans (hy_le k)⟩
  have hsum_le : ∑ k : Fin m, y k ≤ ∑ k : Fin m, w k := hymin w hwD
  have hex_lt : ∃ k₀ : Fin m, w k₀ < y k₀ := by
    by_contra hall
    push Not at hall
    apply hdom.2
    ext k
    exact le_antisymm (hdom.1 k) (hall k)
  obtain ⟨k₀, hk₀⟩ := hex_lt
  have hsum_lt : ∑ k : Fin m, w k < ∑ k : Fin m, y k :=
    Finset.sum_lt_sum (fun k _ ↦ hdom.1 k) ⟨k₀, Finset.mem_univ k₀, hk₀⟩
  linarith

/-- `filterNondominated` is idempotent. -/
@[simp]
theorem filterNondominated_idem (S : Finset (Fin m → ℝ)) :
    filterNondominated (filterNondominated S) = filterNondominated S := by
  ext z
  simp only [mem_filterNondominated_iff]
  constructor
  · exact fun h ↦ h.1
  · intro hz
    exact ⟨hz, fun y hy ↦ hz.2 y hy.1⟩

/-- If `S` is nonempty, then `filterNondominated S` is nonempty. -/
theorem filterNondominated_nonempty {S : Finset (Fin m → ℝ)} (hS : S.Nonempty) :
    (filterNondominated S).Nonempty := by
  obtain ⟨z, hz⟩ := hS
  obtain ⟨y, hy, _⟩ := exists_le_mem_filterNondominated hz
  exact ⟨y, hy⟩

/-- Pooled union `⋃_{s ∈ solvers} approxFront s` of all solvers' approximate Pareto fronts. -/
noncomputable def pooledFront {σ : Type*} (solvers : Finset σ)
    (approxFront : σ → Finset (Fin m → ℝ)) : Finset (Fin m → ℝ) := by
  classical exact solvers.biUnion approxFront

/-- Definitional unfolding of `Papers.arxiv_2407_04436.pooledFront`. -/
theorem pooledFront_def {σ : Type*} (solvers : Finset σ)
    (approxFront : σ → Finset (Fin m → ℝ)) :
    pooledFront solvers approxFront =
      by classical exact solvers.biUnion approxFront := rfl

/-- Membership characterization for `Papers.arxiv_2407_04436.pooledFront`. -/
@[simp, grind =]
theorem mem_pooledFront_iff {σ : Type*} {solvers : Finset σ}
    {approxFront : σ → Finset (Fin m → ℝ)} {z : Fin m → ℝ} :
    z ∈ pooledFront solvers approxFront ↔ ∃ s ∈ solvers, z ∈ approxFront s := by
  classical
  simp [pooledFront]

/-- Reference Pareto front constructed from a family of approximate fronts `approxFront s` across
a finite set of solvers `solvers` by taking their union and filtering out dominated points. -/
noncomputable def referenceFront {σ : Type*} (solvers : Finset σ)
    (approxFront : σ → Finset (Fin m → ℝ)) : Finset (Fin m → ℝ) :=
  filterNondominated (pooledFront solvers approxFront)

/-- Definitional unfolding of `Papers.arxiv_2407_04436.referenceFront`. -/
theorem referenceFront_def {σ : Type*} (solvers : Finset σ)
    (approxFront : σ → Finset (Fin m → ℝ)) :
    referenceFront solvers approxFront =
      filterNondominated (pooledFront solvers approxFront) := rfl

/-- Membership characterization for `Papers.arxiv_2407_04436.referenceFront`. -/
@[simp, grind =]
theorem mem_referenceFront_iff {σ : Type*} {solvers : Finset σ}
    {approxFront : σ → Finset (Fin m → ℝ)} {z : Fin m → ℝ} :
    z ∈ referenceFront solvers approxFront ↔
      (∃ s ∈ solvers, z ∈ approxFront s) ∧
        ∀ s ∈ solvers, ∀ y ∈ approxFront s, ¬ Dominates y z := by
  rw [referenceFront_def, mem_filterNondominated_iff, mem_pooledFront_iff]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h s hs y hy
    exact h y (mem_pooledFront_iff.mpr ⟨s, hs, hy⟩)
  · intro h y hy
    obtain ⟨s, hs, hy'⟩ := mem_pooledFront_iff.mp hy
    exact h s hs y hy'

/-- If at least one solver `s ∈ solvers` produces a nonempty approximate front, the pooled
`referenceFront` is nonempty. -/
theorem referenceFront_nonempty {σ : Type*} {solvers : Finset σ}
    {approxFront : σ → Finset (Fin m → ℝ)} {s : σ} (hs : s ∈ solvers)
    (hne : (approxFront s).Nonempty) :
    (referenceFront solvers approxFront).Nonempty := by
  obtain ⟨y, hy⟩ := hne
  exact filterNondominated_nonempty ⟨y, mem_pooledFront_iff.mpr ⟨s, hs, hy⟩⟩

end Filtering

/-! ### Tunneling loop and MOTM front construction -/

section TunnelingLoop

variable {n m : ℕ}

/-- Single two-solve tunneling attempt: given a subproblem solver `solveTP` mapping an anchor to a
tunneling candidate, computes `zBar1 = solveTP zAnc` and `zBar2 = solveTP zBar1`, returning
`(zBar2, true)` if the Euclidean objective discrepancy `‖ψ zBar1 - ψ zBar2‖₂` is strictly below `ε`
and `(zBar2, false)` otherwise. -/
noncomputable def tunnelingStep (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (solveTP : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (zAnc : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) × Bool := by
  classical
  let zBar1 := solveTP zAnc
  let zBar2 := solveTP zBar1
  let diff : EuclideanSpace ℝ (Fin m) := (WithLp.equiv 2 (Fin m → ℝ)).symm (ψ zBar1 - ψ zBar2)
  exact (zBar2, decide (‖diff‖ < ε))

/-- Definitional unfolding of `Papers.arxiv_2407_04436.tunnelingStep`. -/
theorem tunnelingStep_def (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (solveTP : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (zAnc : EuclideanSpace ℝ (Fin n)) :
    tunnelingStep ψ solveTP ε zAnc = by
      classical
      exact (solveTP (solveTP zAnc),
        decide (‖(WithLp.equiv 2 (Fin m → ℝ)).symm
          (ψ (solveTP zAnc) - ψ (solveTP (solveTP zAnc)))‖ < ε)) := rfl

/-- First projection of `Papers.arxiv_2407_04436.tunnelingStep`. -/
@[simp, grind =]
theorem tunnelingStep_fst (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (solveTP : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (zAnc : EuclideanSpace ℝ (Fin n)) :
    (tunnelingStep ψ solveTP ε zAnc).1 = solveTP (solveTP zAnc) := rfl

/-- Convergence flag of `Papers.arxiv_2407_04436.tunnelingStep`. -/
@[simp, grind =]
theorem tunnelingStep_snd_eq_true_iff (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (solveTP : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (zAnc : EuclideanSpace ℝ (Fin n)) :
    (tunnelingStep ψ solveTP ε zAnc).2 = true ↔
      ‖(WithLp.equiv 2 (Fin m → ℝ)).symm
        (ψ (solveTP zAnc) - ψ (solveTP (solveTP zAnc)))‖ < ε := by
  classical
  exact decide_eq_true_iff

/-- When `solveTP` satisfies the global-optimum stationary fallback (`solveTP z = z` whenever
`tunnelingFeasibleSet lb ub ψ z η = ∅`), reaching a point `zBar1 = solveTP zAnc` with empty
tunneling feasible set immediately triggers convergence `(tunnelingStep ψ solveTP ε zAnc).2 = true`
for every positive tolerance `ε > 0`. -/
theorem tunnelingStep_stationary_of_empty {lb ub zAnc : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {η ε : ℝ}
    {solveTP : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hε : 0 < ε)
    (hemp : tunnelingFeasibleSet lb ub ψ (solveTP zAnc) η = ∅)
    (hstat : ∀ z, tunnelingFeasibleSet lb ub ψ z η = ∅ → solveTP z = z) :
    (tunnelingStep ψ solveTP ε zAnc).2 = true := by
  rw [tunnelingStep_snd_eq_true_iff, hstat (solveTP zAnc) hemp, sub_self]
  have hzero : ((WithLp.equiv 2 (Fin m → ℝ)).symm (0 : Fin m → ℝ)) = 0 := rfl
  rw [hzero, norm_zero]
  exact hε

/-- Iterated tunneling phase executed for up to `aMax` attempts starting from anchor `zAnc`,
halting early as soon as `tunnelingStep` reports convergence. -/
noncomputable def tunnelingLoop (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (solveTP : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × Bool
  | 0, zAnc => (zAnc, false)
  | a + 1, zAnc =>
    let step := tunnelingStep ψ solveTP ε zAnc
    if step.2 then step else tunnelingLoop ψ solveTP ε a step.1

/-- Zero-attempt base case for `Papers.arxiv_2407_04436.tunnelingLoop`. -/
@[simp]
theorem tunnelingLoop_zero (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (solveTP : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (zAnc : EuclideanSpace ℝ (Fin n)) :
    tunnelingLoop ψ solveTP ε 0 zAnc = (zAnc, false) := rfl

/-- Successor-attempt step equation for `Papers.arxiv_2407_04436.tunnelingLoop`. -/
theorem tunnelingLoop_succ (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (solveTP : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (a : ℕ) (zAnc : EuclideanSpace ℝ (Fin n)) :
    tunnelingLoop ψ solveTP ε (a + 1) zAnc =
      if (tunnelingStep ψ solveTP ε zAnc).2 then tunnelingStep ψ solveTP ε zAnc
      else tunnelingLoop ψ solveTP ε a (tunnelingStep ψ solveTP ε zAnc).1 := rfl

/-- Monotone objective non-increase across the tunneling loop: if for every box-feasible anchor
`z`, `solveTP z` either lies in `tunnelingFeasibleSet lb ub ψ z η` (`m ≥ 1`) or equals `z` (the
stationary fallback when `(TP)` is infeasible at a global efficient point), then for every attempt
cap `aMax` and box-feasible anchor `zAnc`, the output point stays in `boxSet lb ub` and satisfies
`ψ zOut k ≤ ψ zAnc k` for all `k : Fin m`. -/
theorem tunnelingLoop_mono_obj [NeZero m] {lb ub : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {η ε : ℝ}
    {solveTP : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsolve : ∀ z ∈ boxSet lb ub,
      solveTP z ∈ tunnelingFeasibleSet lb ub ψ z η ∨ solveTP z = z) :
    ∀ (aMax : ℕ) (zAnc : EuclideanSpace ℝ (Fin n)), zAnc ∈ boxSet lb ub →
      (tunnelingLoop ψ solveTP ε aMax zAnc).1 ∈ boxSet lb ub ∧
      ∀ k : Fin m, ψ (tunnelingLoop ψ solveTP ε aMax zAnc).1 k ≤ ψ zAnc k := by
  have hmono_one : ∀ z ∈ boxSet lb ub,
      solveTP z ∈ boxSet lb ub ∧ ∀ k : Fin m, ψ (solveTP z) k ≤ ψ z k := fun z hz ↦ by
    rcases hsolve z hz with hmem | heq
    · obtain ⟨hbox, -, hle⟩ := mem_tunnelingFeasibleSet_iff.mp hmem
      exact ⟨hbox, hle⟩
    · rw [heq]
      exact ⟨hz, fun _ ↦ le_rfl⟩
  intro aMax
  induction aMax with
  | zero =>
    intro zAnc hz
    exact ⟨hz, fun _ ↦ le_rfl⟩
  | succ a ih =>
    intro zAnc hz
    obtain ⟨hb1, hle1⟩ := hmono_one zAnc hz
    obtain ⟨hb2, hle2⟩ := hmono_one (solveTP zAnc) hb1
    have hstep_box : (tunnelingStep ψ solveTP ε zAnc).1 ∈ boxSet lb ub := hb2
    have hstep_le : ∀ k : Fin m, ψ (tunnelingStep ψ solveTP ε zAnc).1 k ≤ ψ zAnc k :=
      fun k ↦ (hle2 k).trans (hle1 k)
    rw [tunnelingLoop_succ]
    split_ifs with hconv
    · exact ⟨hstep_box, hstep_le⟩
    · obtain ⟨hbox', hle'⟩ := ih (tunnelingStep ψ solveTP ε zAnc).1 hstep_box
      exact ⟨hbox', fun k ↦ (hle' k).trans (hstep_le k)⟩

/-- Weak Pareto front approximation `WPF` prior to tunneling, obtained by applying the minimization
solver `solveMOP` to each initial point in `zInit`. -/
noncomputable def wpfBefore (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (zInit : Finset (EuclideanSpace ℝ (Fin n)))
    (solveMOP : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Finset (Fin m → ℝ) := by
  classical exact zInit.image fun z0 ↦ ψ (solveMOP z0)

/-- Definitional unfolding of `Papers.arxiv_2407_04436.wpfBefore`. -/
theorem wpfBefore_def (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (zInit : Finset (EuclideanSpace ℝ (Fin n)))
    (solveMOP : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    wpfBefore ψ zInit solveMOP = by classical exact zInit.image fun z0 ↦ ψ (solveMOP z0) := rfl

/-- Membership characterization for `Papers.arxiv_2407_04436.wpfBefore`. -/
@[simp, grind =]
theorem mem_wpfBefore_iff {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zInit : Finset (EuclideanSpace ℝ (Fin n))}
    {solveMOP : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ} :
    y ∈ wpfBefore ψ zInit solveMOP ↔ ∃ z0 ∈ zInit, ψ (solveMOP z0) = y := by
  classical
  simp [wpfBefore]

/-- Pareto front approximation `PF` prior to tunneling (`filterNondominated WPF`). -/
noncomputable def pfBefore (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (zInit : Finset (EuclideanSpace ℝ (Fin n)))
    (solveMOP : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Finset (Fin m → ℝ) :=
  filterNondominated (wpfBefore ψ zInit solveMOP)

/-- Definitional unfolding of `Papers.arxiv_2407_04436.pfBefore`. -/
theorem pfBefore_def (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (zInit : Finset (EuclideanSpace ℝ (Fin n)))
    (solveMOP : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    pfBefore ψ zInit solveMOP = filterNondominated (wpfBefore ψ zInit solveMOP) := rfl

/-- Membership characterization for `Papers.arxiv_2407_04436.pfBefore`. -/
@[simp, grind =]
theorem mem_pfBefore_iff {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zInit : Finset (EuclideanSpace ℝ (Fin n))}
    {solveMOP : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ} :
    y ∈ pfBefore ψ zInit solveMOP ↔
      (∃ z0 ∈ zInit, ψ (solveMOP z0) = y) ∧
        ∀ z0 ∈ zInit, ¬ Dominates (ψ (solveMOP z0)) y := by
  rw [pfBefore_def, mem_filterNondominated_iff, mem_wpfBefore_iff]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h z0 hz0
    exact h (ψ (solveMOP z0)) (mem_wpfBefore_iff.mpr ⟨z0, hz0, rfl⟩)
  · intro h w hw
    obtain ⟨z0, hz0, rfl⟩ := mem_wpfBefore_iff.mp hw
    exact h z0 hz0

/-- Weak Pareto front approximation `WPFT` after tunneling, collecting objective vectors from all
initial points in `zInit` whose `tunnelingLoop` converges within `aMax` attempts. -/
noncomputable def wpfAfter (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (zInit : Finset (EuclideanSpace ℝ (Fin n)))
    (solveMOP solveTP : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ε : ℝ) (aMax : ℕ) : Finset (Fin m → ℝ) := by
  classical
  exact (zInit.filter fun z0 ↦ (tunnelingLoop ψ solveTP ε aMax (solveMOP z0)).2).image
    fun z0 ↦ ψ (tunnelingLoop ψ solveTP ε aMax (solveMOP z0)).1

/-- Definitional unfolding of `Papers.arxiv_2407_04436.wpfAfter`. -/
theorem wpfAfter_def (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (zInit : Finset (EuclideanSpace ℝ (Fin n)))
    (solveMOP solveTP : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ε : ℝ) (aMax : ℕ) :
    wpfAfter ψ zInit solveMOP solveTP ε aMax = by
      classical
      exact (zInit.filter fun z0 ↦ (tunnelingLoop ψ solveTP ε aMax (solveMOP z0)).2).image
        fun z0 ↦ ψ (tunnelingLoop ψ solveTP ε aMax (solveMOP z0)).1 := rfl

/-- Membership characterization for `Papers.arxiv_2407_04436.wpfAfter`. -/
@[simp, grind =]
theorem mem_wpfAfter_iff {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zInit : Finset (EuclideanSpace ℝ (Fin n))}
    {solveMOP solveTP : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ε : ℝ} {aMax : ℕ} {y : Fin m → ℝ} :
    y ∈ wpfAfter ψ zInit solveMOP solveTP ε aMax ↔
      ∃ z0 ∈ zInit,
        (tunnelingLoop ψ solveTP ε aMax (solveMOP z0)).2 = true ∧
          ψ (tunnelingLoop ψ solveTP ε aMax (solveMOP z0)).1 = y := by
  classical
  rw [wpfAfter_def, Finset.mem_image]
  constructor
  · rintro ⟨z0, hz0, hy⟩
    obtain ⟨hzInit, hconv⟩ := Finset.mem_filter.mp hz0
    exact ⟨z0, hzInit, hconv, hy⟩
  · rintro ⟨z0, hzInit, hconv, hy⟩
    exact ⟨z0, Finset.mem_filter.mpr ⟨hzInit, hconv⟩, hy⟩

/-- Pareto front approximation `PFT` after tunneling (`filterNondominated WPFT`). -/
noncomputable def pfAfter (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (zInit : Finset (EuclideanSpace ℝ (Fin n)))
    (solveMOP solveTP : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ε : ℝ) (aMax : ℕ) : Finset (Fin m → ℝ) :=
  filterNondominated (wpfAfter ψ zInit solveMOP solveTP ε aMax)

/-- Definitional unfolding of `Papers.arxiv_2407_04436.pfAfter`. -/
theorem pfAfter_def (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (zInit : Finset (EuclideanSpace ℝ (Fin n)))
    (solveMOP solveTP : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ε : ℝ) (aMax : ℕ) :
    pfAfter ψ zInit solveMOP solveTP ε aMax =
      filterNondominated (wpfAfter ψ zInit solveMOP solveTP ε aMax) := rfl

/-- Membership characterization for `Papers.arxiv_2407_04436.pfAfter`. -/
@[simp, grind =]
theorem mem_pfAfter_iff {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zInit : Finset (EuclideanSpace ℝ (Fin n))}
    {solveMOP solveTP : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ε : ℝ} {aMax : ℕ} {y : Fin m → ℝ} :
    y ∈ pfAfter ψ zInit solveMOP solveTP ε aMax ↔
      y ∈ wpfAfter ψ zInit solveMOP solveTP ε aMax ∧
        ∀ w ∈ wpfAfter ψ zInit solveMOP solveTP ε aMax, ¬ Dominates w y :=
  mem_filterNondominated_iff

/-- For every initial seed `z0 ∈ zInit` whose tunneling loop converges from a box-feasible Phase 1
point `solveMOP z0` under a `(TP)` subproblem solver `solveTP` with stationary fallback (`m ≥ 1`),
the filtered post-tunneling Pareto front `pfAfter` contains a nondominated objective vector `y`
satisfying `y k ≤ ψ (solveMOP z0) k` for every `k : Fin m`. -/
theorem exists_le_mem_pfAfter_of_converged [NeZero m] {lb ub : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {η ε : ℝ} {aMax : ℕ}
    {zInit : Finset (EuclideanSpace ℝ (Fin n))}
    {solveMOP solveTP : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsolve : ∀ z ∈ boxSet lb ub,
      solveTP z ∈ tunnelingFeasibleSet lb ub ψ z η ∨ solveTP z = z)
    {z0 : EuclideanSpace ℝ (Fin n)} (hz0 : z0 ∈ zInit)
    (hmop : solveMOP z0 ∈ boxSet lb ub)
    (hconv : (tunnelingLoop ψ solveTP ε aMax (solveMOP z0)).2 = true) :
    ∃ y ∈ pfAfter ψ zInit solveMOP solveTP ε aMax,
      ∀ k : Fin m, y k ≤ ψ (solveMOP z0) k := by
  have hmem_wpft : ψ (tunnelingLoop ψ solveTP ε aMax (solveMOP z0)).1 ∈
      wpfAfter ψ zInit solveMOP solveTP ε aMax :=
    mem_wpfAfter_iff.mpr ⟨z0, hz0, hconv, rfl⟩
  obtain ⟨y, hy_pft, hy_le⟩ := exists_le_mem_filterNondominated hmem_wpft
  have hmono := (tunnelingLoop_mono_obj (ε := ε) hsolve aMax (solveMOP z0) hmop).2
  exact ⟨y, hy_pft, fun k ↦ (hy_le k).trans (hmono k)⟩

/-- Smooth non-convex bi-objective witness on `[0, 3]²` (`g(t) = 2 t² - t³`,
`ψ₀(x, y) = g(x) + (1/2) g(y)`, `ψ₁(x, y) = (1/2) g(x) + g(y)`) verifying joint satisfiability of
`exists_le_mem_pfAfter_of_converged` and strict Pareto improvement of `pfAfter` over `pfBefore`:
Phase 1 stops at the strict local Pareto-efficient point `zStar = (0, 0)`, while Phase 2 escapes
to the global Pareto-efficient point `(3, 3)` and converges with `pfAfter` strictly dominating
every vector in `pfBefore`. -/
theorem exists_nontrivial_tunnelingLoop_witness :
    ∃ (lb ub : EuclideanSpace ℝ (Fin 2))
      (ψ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
      (zInit : Finset (EuclideanSpace ℝ (Fin 2)))
      (solveMOP solveTP : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (η ε : ℝ) (aMax : ℕ) (z0 : EuclideanSpace ℝ (Fin 2)),
      0 < η ∧ 0 < ε ∧ 0 < aMax ∧
      (∀ i, lb i < ub i) ∧
      (∀ k, Differentiable ℝ (fun z ↦ ψ z k)) ∧
      z0 ∈ zInit ∧
      solveMOP z0 ∈ boxSet lb ub ∧
      Multiobjective.IsLocallyEfficient (boxSet lb ub) ψ (solveMOP z0) ∧
      (∀ z ∈ boxSet lb ub, solveTP z ∈ tunnelingFeasibleSet lb ub ψ z η ∨ solveTP z = z) ∧
      (tunnelingLoop ψ solveTP ε aMax (solveMOP z0)).2 = true ∧
      ∃ y ∈ pfAfter ψ zInit solveMOP solveTP ε aMax,
        ∀ x ∈ pfBefore ψ zInit solveMOP, Dominates y x := by
  classical
  let lb : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0]
  let ub : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 3]
  let zStar : EuclideanSpace ℝ (Fin 2) := 0
  let zGlob : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 3]
  let g : ℝ → ℝ := fun t ↦ 2 * t ^ 2 - t ^ 3
  let ψ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun z k ↦
    if k = 0 then g (z 0) + (1 / 2) * g (z 1) else (1 / 2) * g (z 0) + g (z 1)
  let solveMOP : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ zStar
  let solveTP : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ zGlob
  have hbounds : ∀ i : Fin 2, lb i < ub i := fun i ↦ by fin_cases i <;> simp [lb, ub]
  have hproj_diff : ∀ i : Fin 2, Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable
  have hg_diff : ∀ i : Fin 2, Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z i)) :=
    fun i ↦ (((hproj_diff i).pow 2).const_mul 2).sub ((hproj_diff i).pow 3)
  have hdiff : ∀ k : Fin 2, Differentiable ℝ (fun z ↦ ψ z k) := fun k ↦ by
    fin_cases k
    · change Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z 0) + (1 / 2) * g (z 1))
      exact (hg_diff 0).add ((hg_diff 1).const_mul (1 / 2))
    · change Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2) * g (z 0) + g (z 1))
      exact ((hg_diff 0).const_mul (1 / 2)).add (hg_diff 1)
  have hzStar_box : zStar ∈ boxSet lb ub := fun i ↦ by fin_cases i <;> simp [lb, ub, zStar]
  have hzGlob_box : zGlob ∈ boxSet lb ub := fun i ↦ by fin_cases i <;> simp [lb, ub, zGlob]
  have hloc_eff : Multiobjective.IsLocallyEfficient (boxSet lb ub) ψ zStar := by
    rw [Multiobjective.isLocallyEfficient_iff_exists_ball_pos]
    refine ⟨hzStar_box, 1, zero_lt_one, ⟨hzStar_box, Metric.mem_ball_self zero_lt_one⟩, ?_⟩
    intro z ⟨_, hzball⟩ hle
    have hdist : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm, zStar] using hzball
    have hg_nn : ∀ i : Fin 2, 0 ≤ g (z i) := fun i ↦ by
      have hcoord : |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i
      have hzi_le : z i ≤ 1 := by linarith [le_abs_self (z i)]
      have hfac : g (z i) = (z i) ^ 2 * (2 - z i) := by dsimp [g]; ring
      rw [hfac]; exact mul_nonneg (sq_nonneg _) (by linarith)
    have hψ0_star : ψ zStar 0 = 0 := by simp [ψ, g, zStar]
    have hψ1_star : ψ zStar 1 = 0 := by simp [ψ, g, zStar]
    have hψ0_ge : 0 ≤ ψ z 0 := by
      change 0 ≤ g (z 0) + (1 / 2) * g (z 1); linarith [hg_nn 0, hg_nn 1]
    have hψ1_ge : 0 ≤ ψ z 1 := by
      change 0 ≤ (1 / 2) * g (z 0) + g (z 1); linarith [hg_nn 0, hg_nn 1]
    have hle0 : ψ z 0 ≤ 0 := hψ0_star ▸ hle.le 0
    have hle1 : ψ z 1 ≤ 0 := hψ1_star ▸ hle.le 1
    have heq : ψ z = ψ zStar := by
      ext k; fin_cases k
      · change ψ z 0 = ψ zStar 0; rw [hψ0_star]; linarith
      · change ψ z 1 = ψ zStar 1; rw [hψ1_star]; linarith
    exact ne_of_lt hle heq
  have hg_min : ∀ z ∈ boxSet lb ub, ∀ i : Fin 2, g 3 ≤ g (z i) := fun z hz i ↦ by
    have h3 : z i ≤ 3 := by
      have hubi : ub i = 3 := by fin_cases i <;> simp [ub]
      linarith [(hz i).2]
    have hfac : g (z i) - g 3 = (3 - z i) * ((z i) ^ 2 + z i + 3) := by dsimp [g]; ring
    have hquad_pos : 0 ≤ (z i) ^ 2 + z i + 3 := by nlinarith [sq_nonneg (z i + 1 / 2)]
    nlinarith
  have hsolve : ∀ z ∈ boxSet lb ub, solveTP z ∈ tunnelingFeasibleSet lb ub ψ z 1 ∨ solveTP z = z :=
    fun z hz ↦ by
      dsimp [solveTP]
      by_cases hne : zGlob = z
      · exact Or.inr hne
      · refine Or.inl (mem_tunnelingFeasibleSet_iff.mpr ⟨hzGlob_box, hne, fun k ↦ ?_⟩)
        have hg0 := hg_min z hz 0
        have hg1 := hg_min z hz 1
        fin_cases k
        · change g 3 + (1 / 2) * g 3 ≤ g (z 0) + (1 / 2) * g (z 1); linarith
        · change (1 / 2) * g 3 + g 3 ≤ (1 / 2) * g (z 0) + g (z 1); linarith
  have hconv : (tunnelingLoop ψ solveTP 1 1 (solveMOP zStar)).2 = true := by
    simp [tunnelingLoop, tunnelingStep, solveTP]
  have hout : (tunnelingLoop ψ solveTP 1 1 (solveMOP zStar)).1 = zGlob := by
    simp [tunnelingLoop, tunnelingStep, solveTP]
  have hy_pfa : ψ zGlob ∈ pfAfter ψ {zStar} solveMOP solveTP 1 1 := by
    rw [mem_pfAfter_iff]
    refine ⟨mem_wpfAfter_iff.mpr ⟨zStar, Finset.mem_singleton_self _, hconv, ?_⟩, ?_⟩
    · rw [hout]
    · intro w hw
      obtain ⟨z0, hz0, _, rfl⟩ := mem_wpfAfter_iff.mp hw
      rw [Finset.mem_singleton] at hz0
      subst hz0
      rw [hout]
      exact Dominates.irrefl _
  refine ⟨lb, ub, ψ, {zStar}, solveMOP, solveTP, 1, 1, 1, zStar,
    zero_lt_one, zero_lt_one, zero_lt_one, hbounds, hdiff, Finset.mem_singleton_self _,
    hzStar_box, hloc_eff, hsolve, hconv, ψ zGlob, hy_pfa, ?_⟩
  intro x hx
  obtain ⟨⟨z0, hz0, rfl⟩, _⟩ := mem_pfBefore_iff.mp hx
  rw [Finset.mem_singleton] at hz0
  subst hz0
  dsimp [solveMOP]
  refine ⟨fun k ↦ ?_, ?_⟩
  · fin_cases k <;> simp [ψ, g, zGlob, zStar] <;> norm_num
  · intro heq
    have h0 := congr_fun heq 0
    simp [ψ, g, zGlob, zStar] at h0
    norm_num at h0

end TunnelingLoop

end Papers.arxiv_2407_04436
