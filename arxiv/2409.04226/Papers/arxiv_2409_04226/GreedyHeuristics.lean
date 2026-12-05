module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Dijkstra, Andrei Gagarin, Padraig
   Corcoran, Rhyd Lewis, "Greedy and randomized heuristics for optimization of k-domination
   models in digraphs and road networks", arXiv:2409.04226 (v1),
   https://arxiv.org/abs/2409.04226v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.KDomination.Basic
public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Greedy Heuristics for Directed $k$-Domination (`arXiv:2409.04226v1`)

This module formalizes the deterministic and randomized greedy heuristics for finding small
minimal $k$-dominating sets in finite directed graphs (`Digraph V`, permitting self-loops) from
Section 3.1 of Dijkstra, Gagarin, Corcoran, and Lewis (`arXiv:2409.04226v1`):

1. **Redundancy non-hereditariness and Minimal $k$-Dominating Subset (`MDS`)**:
   explicit witness `redundancyNonHereditaryWitness` on `Digraph.cycleFinThree` showing that a
   $1$-dominating set can have $|R| = 3 \ge 2$ individually redundant vertices whose simultaneous
   removal destroys $1$-domination; together with `mdsWithChoice` and `minimalKDominatingSubset`,
   which precompute $|N^+(v) \setminus X|$ once for $v \in X$ and greedily prune redundant
   vertices in increasing score order, returning a minimal $k$-dominating subset of any
   $k$-dominating finset (`isMinimalKDominatingFinset_mdsWithChoice`,
   `isMinimalKDominatingFinset_minimalKDominatingSubset`).
2. **Basic Greedy (`BG`)**:
   closed out-neighborhood uncovered gain `bgGain`, positivity `bgGain_pos_of_not_mem` on
   uncovered vertices, greedy construction `basicGreedyBuild`, and post-processed output
   `basicGreedy`, proved to yield a minimal $k$-dominating finset for all $k \ge 1$
   (`isMinimalKDominatingFinset_basicGreedy`, `kDominationNumber_le_card_basicGreedy`).
3. **Deficiency, slot coverage number, and Deficiency Coverage Greedy (`DCG`)**:
   vertex deficiency `deficiency`, slot coverage number `slotCoverage`, and total deficiency
   `totalDeficiency`, establishing `totalDeficiency_empty`, `totalDeficiency_eq_zero_iff`, the
   loopless marginal decrease identity `totalDeficiency_sdiff_insert`, and the $k = 1$ identity
   `slotCoverage_eq_bgGain_of_one`; together with both the uniform-choice probability mass
   function `dcgPMF` (`mem_support_dcgPMF_isMinimalKDominatingFinset`) and the general
   tie-breaking selector version `dcgWithChoice` (`isMinimalKDominatingFinset_dcgWithChoice`).
4. **Out-neighbourhood importance factor and Two-Criteria Greedy (`TCG`)**:
   out-neighbourhood importance factor `outImportance`, double-counting identity
   `sum_outImportance_eq_sum_inDegree_sq`, directed degree-sum complexity identity
   `sum_outDegree_eq_sum_inDegree_greedy`, general-initialization construction
   `twoCriteriaGreedyBuildFrom` and post-processed `twoCriteriaGreedyFrom` / `twoCriteriaGreedy`
   (`isMinimalKDominatingFinset_twoCriteriaGreedyFrom`,
   `isMinimalKDominatingFinset_twoCriteriaGreedy`, `kDominationNumber_le_card_twoCriteriaGreedy`),
   and a concrete loopless `Fin 6` witness `greedyComparisonWitness` where `twoCriteriaGreedy`
   strictly outperforms `basicGreedy` and `minimalKDominatingSubset` prunes a non-minimal
   $1$-dominating set.

## Main declarations

- `redundancyNonHereditaryWitness`, `mdsWithChoice`, `isMinimalKDominatingFinset_mdsWithChoice`,
  `minimalKDominatingSubset`, `minimalKDominatingSubset_subset`,
  `isMinimalKDominatingFinset_minimalKDominatingSubset`
- `bgGain`, `bgGain_pos_of_not_mem`, `basicGreedyBuild`, `basicGreedy`,
  `isKDominatingFinset_basicGreedyBuild`, `isMinimalKDominatingFinset_basicGreedy`,
  `kDominationNumber_le_card_basicGreedy`
- `deficiency`, `slotCoverage`, `totalDeficiency`, `totalDeficiency_empty`,
  `totalDeficiency_eq_zero_iff`, `totalDeficiency_sdiff_insert`, `slotCoverage_eq_bgGain_of_one`,
  `dcgPMF`, `mem_support_dcgPMF_isMinimalKDominatingFinset`, `dcgWithChoice`,
  `dcgWithChoice_mem_support_dcgPMF`, `isMinimalKDominatingFinset_dcgWithChoice`
- `outImportance`, `sum_outImportance_eq_sum_inDegree_sq`,
  `sum_outDegree_eq_sum_inDegree_greedy`, `twoCriteriaGreedyBuildFrom`, `twoCriteriaGreedyFrom`,
  `twoCriteriaGreedy`, `isKDominatingFinset_twoCriteriaGreedyBuildFrom`,
  `isMinimalKDominatingFinset_twoCriteriaGreedyFrom`,
  `isMinimalKDominatingFinset_twoCriteriaGreedy`, `kDominationNumber_le_card_twoCriteriaGreedy`,
  `greedyComparisonWitness`

## Source correspondence

- `DiGraphs_v14a_arXiv.tex`:
  - Section 3.1, Algorithm 1 (*Basic Greedy*): `bgGain`, `bgGain_pos_of_not_mem`,
    `basicGreedyBuild`, `basicGreedy`, `isKDominatingFinset_basicGreedyBuild`,
    `isMinimalKDominatingFinset_basicGreedy`, `kDominationNumber_le_card_basicGreedy`.
  - Section 3.1, Redundancy discussion and Algorithm 2 (*Minimal $k$-Dominating Subset*):
    `redundancyNonHereditaryWitness`, `mdsWithChoice`, `isMinimalKDominatingFinset_mdsWithChoice`,
    `minimalKDominatingSubset`, `minimalKDominatingSubset_subset`,
    `isMinimalKDominatingFinset_minimalKDominatingSubset`.
  - Section 3.1, Deficiency, slot coverage, and Algorithm 3 (*Deficiency Coverage Greedy*):
    `deficiency`, `slotCoverage`, `totalDeficiency`, `totalDeficiency_empty`,
    `totalDeficiency_eq_zero_iff`, `totalDeficiency_sdiff_insert`,
    `slotCoverage_eq_bgGain_of_one`, `dcgPMF`,
    `mem_support_dcgPMF_isMinimalKDominatingFinset`, `dcgWithChoice`,
    `dcgWithChoice_mem_support_dcgPMF`, `isMinimalKDominatingFinset_dcgWithChoice`.
  - Section 3.1, Out-neighbourhood importance, Algorithm 4 (*Two-Criteria Greedy*), and
    complexity degree-sum accounting: `outImportance`, `sum_outImportance_eq_sum_inDegree_sq`,
    `sum_outDegree_eq_sum_inDegree_greedy`, `twoCriteriaGreedyBuildFrom`,
    `twoCriteriaGreedyFrom`, `twoCriteriaGreedy`, `isKDominatingFinset_twoCriteriaGreedyBuildFrom`,
    `isMinimalKDominatingFinset_twoCriteriaGreedyFrom`,
    `isMinimalKDominatingFinset_twoCriteriaGreedy`, `kDominationNumber_le_card_twoCriteriaGreedy`,
    `greedyComparisonWitness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_04226

open scoped ENNReal

/-! ### 1. Shared Extremal Selection and Core Loop Primitives -/

section CorePrimitives

/-- Classical Boolean decision for an arbitrary proposition without typeclass resolution. -/
noncomputable def propDecide (p : Prop) : Bool :=
  @decide p (Classical.propDecidable p)

private lemma propDecide_eq_true_iff (p : Prop) : propDecide p = true ↔ p :=
  @decide_eq_true_iff p (Classical.propDecidable p)

/-- Subfinset of elements in `W` achieving the minimum value of `score : V → ℕ`. -/
def argminBy {V : Type*} (W : Finset V) (score : V → ℕ) : Finset V :=
  W.filter fun u ↦ ∀ w ∈ W, score u ≤ score w

/-- Nonemptiness of `argminBy W score` whenever `W` is nonempty. -/
lemma argminBy_nonempty {V : Type*} (W : Finset V) (hW : W.Nonempty)
    (score : V → ℕ) : (argminBy W score).Nonempty := by
  obtain ⟨u, huW, hu⟩ := Finset.exists_min_image W score hW
  exact ⟨u, Finset.mem_filter.mpr ⟨huW, hu⟩⟩

/-- Inclusion `argminBy W score ⊆ W`. -/
lemma argminBy_subset {V : Type*} (W : Finset V) (score : V → ℕ) :
    argminBy W score ⊆ W :=
  Finset.filter_subset _ W

/-- Subfinset of elements in `W` achieving the maximum value of `score : V → ℕ`. -/
def argmaxBy {V : Type*} (W : Finset V) (score : V → ℕ) : Finset V :=
  W.filter fun u ↦ ∀ w ∈ W, score w ≤ score u

/-- Nonemptiness of `argmaxBy W score` whenever `W` is nonempty. -/
lemma argmaxBy_nonempty {V : Type*} (W : Finset V) (hW : W.Nonempty)
    (score : V → ℕ) : (argmaxBy W score).Nonempty := by
  obtain ⟨u, huW, hu⟩ := Finset.exists_max_image W score hW
  exact ⟨u, Finset.mem_filter.mpr ⟨huW, hu⟩⟩

/-- Inclusion `argmaxBy W score ⊆ W`. -/
lemma argmaxBy_subset {V : Type*} (W : Finset V) (score : V → ℕ) :
    argmaxBy W score ⊆ W :=
  Finset.filter_subset _ W

/-- Uniform probability mass function supported on a nonempty finset `s`. -/
noncomputable def uniformPMFOfFinset {α : Type*} (s : Finset α) (hs : s.Nonempty) : PMF α := by
  classical
  refine PMF.ofFinset (fun a ↦ if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s ?_ ?_
  · rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne')
      (ENNReal.natCast_ne_top s.card)
  · intro a ha
    exact ite_eq_right ha

private lemma mem_support_uniformPMFOfFinset {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (a : α) : a ∈ (uniformPMFOfFinset s hs).support ↔ a ∈ s := by
  classical
  rw [uniformPMFOfFinset, PMF.mem_support_ofFinset_iff]
  refine ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, ?_⟩⟩
  rw [ite_eq_left ha, ne_eq, ENNReal.inv_eq_zero]
  exact ENNReal.natCast_ne_top s.card

private lemma sdiff_univ_eq_empty {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V) :
    s \ Finset.univ = ∅ := by
  ext x
  simp

private lemma sdiff_insert_eq_erase {V : Type*} [Fintype V] [DecidableEq V] (X : Finset V)
    (v : V) : Finset.univ \ insert v X = (Finset.univ \ X).erase v := by
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_and,
    not_or]

private lemma kCoveredFinset_zero {V : Type*} [Fintype V] (D : Digraph V) (X : Finset V) :
    D.kCoveredFinset 0 X = Finset.univ := by
  rw [← Finset.coe_inj, D.coe_kCoveredFinset, D.kCoveredSet_zero, Finset.coe_univ]

/-- Nonemptiness of `Finset.univ \ X` whenever `D.kCoveredFinset k X ≠ Finset.univ`. -/
lemma sdiff_univ_nonempty_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {k : ℕ} {X : Finset V} (hcov : D.kCoveredFinset k X ≠ Finset.univ) :
    (Finset.univ \ X).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset,
    Finset.univ_subset_iff] at hempty
  exact hcov (hempty ▸ D.kCoveredFinset_univ k)

/-- Tie-breaking selector choosing the minimum element of a nonempty finset with respect to a
linear order. -/
def linearMinSelect {V : Type*} [LinearOrder V] (S : Finset V) (hS : S.Nonempty) :
    {v : V // v ∈ S} :=
  ⟨S.min' hS, Finset.min'_mem S hS⟩

private lemma linearMinSelect_congr {V : Type*} [LinearOrder V] {S₁ S₂ : Finset V}
    (hS : S₁ = S₂) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) :
    (linearMinSelect S₁ h₁).1 = (linearMinSelect S₂ h₂).1 := by
  subst hS
  rfl

private lemma mdsStep_invariant {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (k : ℕ)
    {W Y : Finset V} {v : V} (hvW : v ∈ W) (b : Bool)
    (hb : b = true ↔ D.IsKDominatingFinset k (Y.erase v))
    (hY : D.IsKDominatingFinset k Y)
    (hmin : ∀ u ∈ Y \ W, ¬ D.IsKDominatingFinset k (Y.erase u)) :
    let Y' := if b then Y.erase v else Y
    Y' ⊆ Y ∧ D.IsKDominatingFinset k Y' ∧
      ∀ u ∈ Y' \ W.erase v, ¬ D.IsKDominatingFinset k (Y'.erase u) := by
  dsimp only
  by_cases hdel : b = true
  · rw [ite_eq_left hdel]
    have hdomV : D.IsKDominatingFinset k (Y.erase v) := hb.mp hdel
    refine ⟨Finset.erase_subset v Y, hdomV, fun u hu ↦ ?_⟩
    simp only [Finset.mem_sdiff, Finset.mem_erase, not_and_or, not_not] at hu
    have huW : u ∉ W := hu.2.resolve_left hu.1.1
    have huY : u ∈ Y \ W := Finset.mem_sdiff.mpr ⟨hu.1.2, huW⟩
    exact fun hdom ↦
      hmin u huY (hdom.mono (Finset.erase_subset_erase u (Finset.erase_subset v Y)))
  · rw [ite_eq_right hdel]
    have hnotV : ¬ D.IsKDominatingFinset k (Y.erase v) := fun hd ↦ hdel (hb.mpr hd)
    refine ⟨Finset.Subset.rfl, hY, fun u hu ↦ ?_⟩
    simp only [Finset.mem_sdiff, Finset.mem_erase, not_and_or, not_not] at hu
    rcases hu.2 with rfl | huW
    · exact hnotV
    · exact hmin u (Finset.mem_sdiff.mpr ⟨hu.1, huW⟩)

/-- Fuel-bounded core loop for the Minimal $k$-Dominating Subset (`MDS`) pruning procedure. -/
def mdsFuel {V : Type*} [DecidableEq V] (score : V → ℕ) (isDom : Finset V → Bool)
    (choose : (S : Finset V) → S.Nonempty → {v : V // v ∈ S}) :
    ℕ → Finset V → Finset V → Finset V
  | 0, _, Y => Y
  | fuel + 1, W, Y =>
    if hW : W.Nonempty then
      let U := argminBy W score
      let v := choose U (argminBy_nonempty W hW score)
      let Y' := if isDom (Y.erase v.1) then Y.erase v.1 else Y
      mdsFuel score isDom choose fuel (W.erase v.1) Y'
    else
      Y

private lemma mdsFuel_subset {V : Type*} [DecidableEq V] (score : V → ℕ) (isDom : Finset V → Bool)
    (choose : (S : Finset V) → S.Nonempty → {v : V // v ∈ S})
    (fuel : ℕ) (W Y : Finset V) : mdsFuel score isDom choose fuel W Y ⊆ Y := by
  induction fuel generalizing W Y with
  | zero => exact Finset.Subset.rfl
  | succ fuel ih =>
    dsimp only [mdsFuel]
    by_cases hW : W.Nonempty
    · rw [dite_eq_left hW]
      set U := argminBy W score
      set v := choose U (argminBy_nonempty W hW score)
      by_cases hdel : isDom (Y.erase v.1) = true
      · rw [ite_eq_left hdel]
        exact (ih (W.erase v.1) (Y.erase v.1)).trans (Finset.erase_subset v.1 Y)
      · rw [ite_eq_right hdel]
        exact ih (W.erase v.1) Y
    · rw [dite_eq_right hW]

private lemma isMinimalKDominatingFinset_mdsFuel {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (k : ℕ) (score : V → ℕ) (isDom : Finset V → Bool)
    (hisDom : ∀ Z, isDom Z = true ↔ D.IsKDominatingFinset k Z)
    (choose : (S : Finset V) → S.Nonempty → {v : V // v ∈ S}) :
    ∀ (fuel : ℕ) {W Y : Finset V}, W.card ≤ fuel →
      D.IsKDominatingFinset k Y →
      (∀ u ∈ Y \ W, ¬ D.IsKDominatingFinset k (Y.erase u)) →
      D.IsMinimalKDominatingFinset k (mdsFuel score isDom choose fuel W Y)
  | 0, W, Y, hle, hY, hmin => by
    rw [Nat.le_zero, Finset.card_eq_zero] at hle
    subst hle
    rw [mdsFuel, Finset.sdiff_empty] at *
    exact (D.isMinimalKDominatingFinset_iff k Y).mpr ⟨hY, hmin⟩
  | fuel + 1, W, Y, hle, hY, hmin => by
    dsimp only [mdsFuel]
    by_cases hW : W.Nonempty
    · rw [dite_eq_left hW]
      set U := argminBy W score
      set v := choose U (argminBy_nonempty W hW score)
      have hvW : v.1 ∈ W := argminBy_subset W score v.2
      have hcard_erase : (W.erase v.1).card ≤ fuel := by
        have hlt := Finset.card_erase_lt_of_mem hvW
        omega
      obtain ⟨-, hY', hmin'⟩ :=
        mdsStep_invariant D k hvW (isDom (Y.erase v.1)) (hisDom _) hY hmin
      exact isMinimalKDominatingFinset_mdsFuel D k score isDom hisDom choose
        fuel hcard_erase hY' hmin'
    · rw [dite_eq_right hW]
      rw [Finset.not_nonempty_iff_eq_empty] at hW
      subst hW
      rw [Finset.sdiff_empty] at hmin
      exact (D.isMinimalKDominatingFinset_iff k Y).mpr ⟨hY, hmin⟩

/-- Fuel-bounded greedy construction loop iteratively adding vertices selected from `V \ X` until
all vertices are `k`-covered. -/
def greedyBuildFuel {V : Type*} [Fintype V] [DecidableEq V]
    (isAllCov : Finset V → Bool)
    (select : (X W : Finset V) → W.Nonempty → {v : V // v ∈ W}) :
    ℕ → Finset V → Finset V
  | 0, X => X
  | fuel + 1, X =>
    if isAllCov X then X
    else
      if hW : (Finset.univ \ X).Nonempty then
        let v := select X (Finset.univ \ X) hW
        greedyBuildFuel isAllCov select fuel (insert v.1 X)
      else X

private lemma isKDominatingFinset_greedyBuildFuel {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (k : ℕ) (isAllCov : Finset V → Bool)
    (hisAllCov : ∀ Z, isAllCov Z = true ↔ D.IsKDominatingFinset k Z)
    (select : (X W : Finset V) → W.Nonempty → {v : V // v ∈ W}) :
    ∀ (fuel : ℕ) (X : Finset V), (Finset.univ \ X).card ≤ fuel →
      D.IsKDominatingFinset k (greedyBuildFuel isAllCov select fuel X)
  | 0, X, hle => by
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset,
      Finset.univ_subset_iff] at hle
    subst hle
    exact D.isKDominatingFinset_univ k
  | fuel + 1, X, hle => by
    dsimp only [greedyBuildFuel]
    by_cases hcov : isAllCov X = true
    · rw [ite_eq_left hcov]
      exact (hisAllCov X).mp hcov
    · rw [ite_eq_right hcov]
      by_cases hW : (Finset.univ \ X).Nonempty
      · rw [dite_eq_left hW]
        set v := select X (Finset.univ \ X) hW
        have hcard_ins : (Finset.univ \ insert v.1 X).card ≤ fuel := by
          rw [sdiff_insert_eq_erase]
          have hlt := Finset.card_erase_lt_of_mem v.2
          omega
        exact isKDominatingFinset_greedyBuildFuel D k isAllCov hisAllCov select
          fuel (insert v.1 X) hcard_ins
      · rw [dite_eq_right hW]
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset,
          Finset.univ_subset_iff] at hW
        exact hW ▸ D.isKDominatingFinset_univ k

private lemma greedyBuildFuel_eq_of_congr {V : Type*} [Fintype V] [DecidableEq V]
    (isAllCov₁ isAllCov₂ : Finset V → Bool)
    (select₁ select₂ : (X W : Finset V) → W.Nonempty → {v : V // v ∈ W})
    (hcov : ∀ X, isAllCov₁ X = isAllCov₂ X)
    (hsel : ∀ X W hW, (select₁ X W hW).1 = (select₂ X W hW).1) :
    ∀ (fuel : ℕ) (X : Finset V),
      greedyBuildFuel isAllCov₁ select₁ fuel X = greedyBuildFuel isAllCov₂ select₂ fuel X
  | 0, _ => rfl
  | fuel + 1, X => by
    dsimp only [greedyBuildFuel]
    rw [hcov X]
    by_cases hc : isAllCov₂ X = true
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc]
      by_cases hW : (Finset.univ \ X).Nonempty
      · rw [dite_eq_left hW, dite_eq_left hW, hsel X (Finset.univ \ X) hW]
        exact greedyBuildFuel_eq_of_congr isAllCov₁ isAllCov₂ select₁ select₂ hcov hsel fuel _
      · rw [dite_eq_right hW, dite_eq_right hW]

end CorePrimitives

/-! ### 2. Redundancy and Minimal $k$-Dominating Subset (`MDS`) -/

section MinimalSubset

variable {V : Type*}

private lemma cycleFinThree_erase_isKDominating (v : Fin 3) :
    Digraph.cycleFinThree.IsKDominatingFinset 1 ((Finset.univ : Finset (Fin 3)).erase v) := by
  rw [Digraph.isKDominatingFinset_iff]
  intro u
  by_cases huv : u = v
  · subst huv
    refine .inr ?_
    fin_cases u
    · refine Finset.card_pos.mpr ⟨2, Finset.mem_inter.mpr ⟨?_, by decide⟩⟩
      rw [Digraph.mem_inNbrFinset_iff, Digraph.cycleFinThree_adj]
      exact .inr (.inr ⟨rfl, rfl⟩)
    · refine Finset.card_pos.mpr ⟨0, Finset.mem_inter.mpr ⟨?_, by decide⟩⟩
      rw [Digraph.mem_inNbrFinset_iff, Digraph.cycleFinThree_adj]
      exact .inl ⟨rfl, rfl⟩
    · refine Finset.card_pos.mpr ⟨1, Finset.mem_inter.mpr ⟨?_, by decide⟩⟩
      rw [Digraph.mem_inNbrFinset_iff, Digraph.cycleFinThree_adj]
      exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inl (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)

/-- Concrete witness on `Digraph.cycleFinThree` demonstrating that $1$-redundancy is not jointly
hereditary: `X = Finset.univ` is $1$-dominating with $3 \ge 2$ individually $1$-redundant vertices,
yet removing two distinct redundant vertices destroys $1$-domination. -/
theorem redundancyNonHereditaryWitness :
    ∃ (X R : Finset (Fin 3)),
      Digraph.cycleFinThree.IsKDominatingFinset 1 X ∧
      (∀ v, v ∈ R ↔ v ∈ X ∧ Digraph.cycleFinThree.IsKDominatingFinset 1 (X.erase v)) ∧
      R.card = 3 ∧ 2 ≤ R.card ∧
      ∃ v ∈ R, ∃ w ∈ R, v ≠ w ∧
        Digraph.cycleFinThree.IsKDominatingFinset 1 (X.erase v) ∧
        Digraph.cycleFinThree.IsKDominatingFinset 1 (X.erase w) ∧
        ¬ Digraph.cycleFinThree.IsKDominatingFinset 1 ((X.erase v).erase w) := by
  let X : Finset (Fin 3) := Finset.univ
  let R : Finset (Fin 3) := Finset.univ
  refine ⟨X, R, Digraph.cycleFinThree.isKDominatingFinset_univ 1,
    fun v ↦ ⟨fun _ ↦ ⟨Finset.mem_univ v, cycleFinThree_erase_isKDominating v⟩,
      fun _ ↦ Finset.mem_univ v⟩,
    by decide, by decide, 0, Finset.mem_univ 0, 1, Finset.mem_univ 1, by decide,
    cycleFinThree_erase_isKDominating 0, cycleFinThree_erase_isKDominating 1, ?_⟩
  rw [Digraph.isKDominatingFinset_iff]
  push Not
  refine ⟨1, by simp [X], ?_⟩
  rw [Nat.lt_one_iff, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [Finset.mem_inter, Digraph.mem_inNbrFinset_iff, Digraph.cycleFinThree_adj] at hu
  fin_cases u <;> simp_all [X]

/-- The Minimal $k$-Dominating Subset (`MDS`) pruning procedure parameterized by an arbitrary
tie-breaking selector `choose` on nonempty candidate finsets. Precomputes `|N^+(v) \ X|` once for
all `v ∈ X`, iteratively picks a minimum-score candidate via `choose`, and removes it from `Y`
whenever `Y \ {v}` remains `k`-dominating. -/
noncomputable def mdsWithChoice [Fintype V] (D : Digraph V) (k : ℕ)
    (choose : (S : Finset V) → S.Nonempty → {v : V // v ∈ S}) (X : Finset V) : Finset V := by
  classical
  exact mdsFuel (fun v ↦ (D.outNbrFinset v \ X).card)
    (fun Y ↦ propDecide (D.IsKDominatingFinset k Y)) choose X.card X X

/-- Definitional unfolding of `mdsWithChoice`. -/
lemma mdsWithChoice_def [Fintype V] [DecidableEq V] (D : Digraph V) (k : ℕ)
    (choose : (S : Finset V) → S.Nonempty → {v : V // v ∈ S}) (X : Finset V) :
    mdsWithChoice D k choose X =
      mdsFuel (fun v ↦ (D.outNbrFinset v \ X).card)
        (fun Y ↦ propDecide (D.IsKDominatingFinset k Y)) choose X.card X X := by
  classical
  simp only [mdsWithChoice]
  congr!

/-- Applying `mdsWithChoice` to the empty finset returns `∅`. -/
@[simp] theorem mdsWithChoice_empty [Fintype V] (D : Digraph V) (k : ℕ)
    (choose : (S : Finset V) → S.Nonempty → {v : V // v ∈ S}) :
    mdsWithChoice D k choose ∅ = ∅ := by
  classical
  rw [mdsWithChoice_def, Finset.card_empty]
  dsimp only [mdsFuel]

/-- The output of `mdsWithChoice D k choose X` is a subfinset of `X`. -/
theorem mdsWithChoice_subset [Fintype V] (D : Digraph V) (k : ℕ)
    (choose : (S : Finset V) → S.Nonempty → {v : V // v ∈ S}) (X : Finset V) :
    mdsWithChoice D k choose X ⊆ X := by
  classical
  rw [mdsWithChoice_def]
  exact mdsFuel_subset _ _ choose X.card X X

/-- For any tie-breaking selector `choose`, if `X` is `k`-dominating in `D`, then
`mdsWithChoice D k choose X` is a minimal `k`-dominating finset of `D`. -/
theorem isMinimalKDominatingFinset_mdsWithChoice [Fintype V] (D : Digraph V) (k : ℕ)
    (choose : (S : Finset V) → S.Nonempty → {v : V // v ∈ S})
    {X : Finset V} (hX : D.IsKDominatingFinset k X) :
    D.IsMinimalKDominatingFinset k (mdsWithChoice D k choose X) := by
  classical
  rw [mdsWithChoice_def]
  exact isMinimalKDominatingFinset_mdsFuel D k _ _ (fun Z ↦ propDecide_eq_true_iff _) choose
    X.card le_rfl hX (fun u hu ↦ absurd hu (by rw [Finset.sdiff_self]; exact Finset.notMem_empty u))

/-- Deterministic Minimal $k$-Dominating Subset (`MDS`) heuristic breaking ties by `LinearOrder V`.
Precomputes `|N^+(v) \ X|` once for `v ∈ X` and iteratively tests minimum-score vertices for
removal while preserving `k`-domination. -/
noncomputable def minimalKDominatingSubset [Fintype V] (D : Digraph V) [LinearOrder V]
    (k : ℕ) (X : Finset V) : Finset V :=
  mdsWithChoice D k linearMinSelect X

/-- Definitional unfolding of `minimalKDominatingSubset`. -/
lemma minimalKDominatingSubset_def [Fintype V] (D : Digraph V) [LinearOrder V]
    (k : ℕ) (X : Finset V) :
    minimalKDominatingSubset D k X = mdsWithChoice D k linearMinSelect X := rfl

/-- Applying `minimalKDominatingSubset` to `∅` returns `∅`. -/
@[simp] theorem minimalKDominatingSubset_empty [Fintype V] (D : Digraph V) [LinearOrder V]
    (k : ℕ) : minimalKDominatingSubset D k ∅ = ∅ :=
  mdsWithChoice_empty D k linearMinSelect

/-- `minimalKDominatingSubset D k X` is always a subfinset of `X`. -/
theorem minimalKDominatingSubset_subset [Fintype V] (D : Digraph V) [LinearOrder V]
    (k : ℕ) (X : Finset V) : minimalKDominatingSubset D k X ⊆ X :=
  mdsWithChoice_subset D k linearMinSelect X

/-- If `X` is a `k`-dominating finset of `D`, then `minimalKDominatingSubset D k X` is a minimal
`k`-dominating finset of `D`. -/
theorem isMinimalKDominatingFinset_minimalKDominatingSubset [Fintype V] (D : Digraph V)
    [LinearOrder V] (k : ℕ) {X : Finset V} (hX : D.IsKDominatingFinset k X) :
    D.IsMinimalKDominatingFinset k (minimalKDominatingSubset D k X) :=
  isMinimalKDominatingFinset_mdsWithChoice D k linearMinSelect hX

end MinimalSubset

/-! ### 3. Basic Greedy (`BG`) -/

section BasicGreedy

variable {V : Type*}

/-- The Basic Greedy (`BG`) marginal coverage gain of a vertex `u` with respect to `X`: the number
of vertices in the closed out-neighborhood `N^+[u]` not yet `k`-covered by `X`. -/
noncomputable def bgGain [Fintype V] (D : Digraph V) (k : ℕ) (X : Finset V) (u : V) : ℕ := by
  classical
  exact (D.closedOutNbrFinset u \ D.kCoveredFinset k X).card

/-- Definitional unfolding of `bgGain`. -/
lemma bgGain_def [Fintype V] [DecidableEq V] (D : Digraph V) (k : ℕ) (X : Finset V) (u : V) :
    bgGain D k X u = (D.closedOutNbrFinset u \ D.kCoveredFinset k X).card := by
  classical
  simp only [bgGain]
  congr!

/-- Every vertex has `bgGain` equal to `0` once `X = Finset.univ`. -/
@[simp] theorem bgGain_univ [Fintype V] (D : Digraph V) (k : ℕ) (u : V) :
    bgGain D k Finset.univ u = 0 := by
  classical
  rw [bgGain_def, D.kCoveredFinset_univ k, sdiff_univ_eq_empty, Finset.card_empty]

/-- Every vertex `u` not yet `k`-covered by `X` lies outside `X` and has positive Basic Greedy
gain `1 ≤ bgGain D k X u`. -/
theorem bgGain_pos_of_not_mem [Fintype V] [DecidableEq V] {D : Digraph V} {k : ℕ}
    {X : Finset V} {u : V} (hu : u ∉ D.kCoveredFinset k X) :
    1 ≤ bgGain D k X u ∧ u ∈ Finset.univ \ X := by
  refine ⟨?_,
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huX ↦ hu (D.subset_kCoveredFinset k X huX)⟩⟩
  rw [bgGain_def, Nat.succ_le_iff, Finset.card_pos]
  exact ⟨u, Finset.mem_sdiff.mpr ⟨D.mem_closedOutNbrFinset_iff.mpr (.inl rfl), hu⟩⟩

/-- Candidate selector for Basic Greedy (`BG`): maximizes `bgGain D k X` over `W` and breaks ties
using `LinearOrder V`. -/
noncomputable def bgSelect [Fintype V] [LinearOrder V] (D : Digraph V) (k : ℕ)
    (X W : Finset V) (hW : W.Nonempty) : {v : V // v ∈ W} :=
  let U := argmaxBy W (bgGain D k X)
  let v := linearMinSelect U (argmaxBy_nonempty W hW (bgGain D k X))
  ⟨v.1, argmaxBy_subset W (bgGain D k X) v.2⟩

/-- Construction phase of the Basic Greedy (`BG`) heuristic starting from `∅`: iteratively adds a
vertex in `V \ X` maximizing `bgGain D k X u` (breaking ties by `LinearOrder V`) until all
vertices of `D` are `k`-covered. -/
noncomputable def basicGreedyBuild [Fintype V] (D : Digraph V) [LinearOrder V] (k : ℕ) :
    Finset V :=
  greedyBuildFuel (fun X ↦ propDecide (D.IsKDominatingFinset k X)) (bgSelect D k)
    (Fintype.card V) ∅

/-- Definitional unfolding of `basicGreedyBuild`. -/
lemma basicGreedyBuild_def [Fintype V] (D : Digraph V) [LinearOrder V] (k : ℕ) :
    basicGreedyBuild D k =
      greedyBuildFuel (fun X ↦ propDecide (D.IsKDominatingFinset k X)) (bgSelect D k)
        (Fintype.card V) ∅ := rfl

private lemma greedyBuildFuel_zero_k {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (isAllCov : Finset V → Bool)
    (hisAllCov : ∀ Z, isAllCov Z = true ↔ D.IsKDominatingFinset 0 Z)
    (select : (X W : Finset V) → W.Nonempty → {v : V // v ∈ W}) :
    ∀ (fuel : ℕ) (X : Finset V), greedyBuildFuel isAllCov select fuel X = X
  | 0, _ => rfl
  | _ + 1, X => ite_eq_left ((hisAllCov X).mpr ((D.isKDominatingFinset_def 0 X).mpr
      (kCoveredFinset_zero D X)))

/-- At `k = 0`, `basicGreedyBuild` terminates immediately at `∅`. -/
@[simp] theorem basicGreedyBuild_zero [Fintype V] (D : Digraph V) [LinearOrder V] :
    basicGreedyBuild D 0 = ∅ := by
  rw [basicGreedyBuild_def]
  exact greedyBuildFuel_zero_k D _ (fun Z ↦ propDecide_eq_true_iff _) (bgSelect D 0)
    (Fintype.card V) ∅

/-- The Basic Greedy (`BG`) heuristic: constructs a `k`-dominating finset via `basicGreedyBuild`
and extracts a minimal `k`-dominating subset via `minimalKDominatingSubset`. -/
noncomputable def basicGreedy [Fintype V] (D : Digraph V) [LinearOrder V] (k : ℕ) : Finset V :=
  minimalKDominatingSubset D k (basicGreedyBuild D k)

/-- Definitional unfolding of `basicGreedy`. -/
lemma basicGreedy_def [Fintype V] (D : Digraph V) [LinearOrder V] (k : ℕ) :
    basicGreedy D k = minimalKDominatingSubset D k (basicGreedyBuild D k) := rfl

/-- At `k = 0`, `basicGreedy` returns `∅`. -/
@[simp] theorem basicGreedy_zero [Fintype V] (D : Digraph V) [LinearOrder V] :
    basicGreedy D 0 = ∅ := by
  rw [basicGreedy_def, basicGreedyBuild_zero, minimalKDominatingSubset_empty]

/-- For every `1 ≤ k`, `basicGreedyBuild D k` produces a `k`-dominating finset of `D`. -/
theorem isKDominatingFinset_basicGreedyBuild [Fintype V] (D : Digraph V) [LinearOrder V]
    {k : ℕ} (_hk : 1 ≤ k) : D.IsKDominatingFinset k (basicGreedyBuild D k) := by
  rw [basicGreedyBuild_def]
  exact isKDominatingFinset_greedyBuildFuel D k _ (fun Z ↦ propDecide_eq_true_iff _)
    (bgSelect D k) (Fintype.card V) ∅ (by simp)

/-- For every `1 ≤ k`, `basicGreedy D k` produces a minimal `k`-dominating finset of `D`. -/
theorem isMinimalKDominatingFinset_basicGreedy [Fintype V] (D : Digraph V) [LinearOrder V]
    {k : ℕ} (hk : 1 ≤ k) : D.IsMinimalKDominatingFinset k (basicGreedy D k) :=
  isMinimalKDominatingFinset_minimalKDominatingSubset D k
    (isKDominatingFinset_basicGreedyBuild D hk)

/-- The `k`-domination number of `D` is bounded above by `(basicGreedy D k).card` for all
`1 ≤ k`. -/
theorem kDominationNumber_le_card_basicGreedy [Fintype V] (D : Digraph V) [LinearOrder V]
    {k : ℕ} (hk : 1 ≤ k) : D.kDominationNumber k ≤ (basicGreedy D k).card :=
  D.kDominationNumber_le_of_isKDominatingFinset
    (isMinimalKDominatingFinset_basicGreedy D hk).isKDominatingFinset

end BasicGreedy

/-! ### 4. Deficiency, Slot Coverage Number, and Deficiency Coverage Greedy (`DCG`) -/

section DeficiencyCoverageGreedy

variable {V : Type*}

/-- The `k`-deficiency `l_k(v, X) = max(0, k - |N^-(v) ∩ X|)` of a vertex `v` with respect to
`X` in `D`. -/
noncomputable def deficiency [Fintype V] (D : Digraph V) (k : ℕ) (X : Finset V) (v : V) : ℕ := by
  classical
  exact k - (D.inNbrFinset v ∩ X).card

/-- Definitional unfolding of `deficiency`. -/
lemma deficiency_def [Fintype V] [DecidableEq V] (D : Digraph V) (k : ℕ) (X : Finset V)
    (v : V) : deficiency D k X v = k - (D.inNbrFinset v ∩ X).card := by
  classical
  simp only [deficiency]
  congr!

/-- At `k = 0`, every vertex has deficiency `0`. -/
@[simp] theorem deficiency_zero [Fintype V] (D : Digraph V) (X : Finset V) (v : V) :
    deficiency D 0 X v = 0 := by
  classical
  rw [deficiency_def, Nat.zero_sub]

/-- Relative to the empty set, every vertex has deficiency `k`. -/
@[simp] theorem deficiency_empty [Fintype V] (D : Digraph V) (k : ℕ) (v : V) :
    deficiency D k ∅ v = k := by
  classical
  rw [deficiency_def, Finset.inter_empty, Finset.card_empty, Nat.sub_zero]

/-- The slot coverage number `|N^+(v) \ C_k(X)| + l_k(v, X)` of a vertex `v` with respect to
`X` in `D`. -/
noncomputable def slotCoverage [Fintype V] (D : Digraph V) (k : ℕ) (X : Finset V) (v : V) :
    ℕ := by
  classical
  exact (D.outNbrFinset v \ D.kCoveredFinset k X).card + deficiency D k X v

/-- Definitional unfolding of `slotCoverage`. -/
lemma slotCoverage_def [Fintype V] [DecidableEq V] (D : Digraph V) (k : ℕ) (X : Finset V)
    (v : V) :
    slotCoverage D k X v =
      (D.outNbrFinset v \ D.kCoveredFinset k X).card + deficiency D k X v := by
  classical
  simp only [slotCoverage]
  congr!

/-- At `k = 0`, every vertex has slot coverage number `0`. -/
@[simp] theorem slotCoverage_zero [Fintype V] (D : Digraph V) (X : Finset V) (v : V) :
    slotCoverage D 0 X v = 0 := by
  classical
  rw [slotCoverage_def, kCoveredFinset_zero, sdiff_univ_eq_empty, Finset.card_empty,
    deficiency_zero]

/-- Once `X = Finset.univ`, the slot coverage number of `v` reduces to `k - D.inDegree v`. -/
@[simp] theorem slotCoverage_univ [Fintype V] (D : Digraph V) (k : ℕ) (v : V) :
    slotCoverage D k Finset.univ v = k - D.inDegree v := by
  classical
  rw [slotCoverage_def, D.kCoveredFinset_univ k, sdiff_univ_eq_empty, Finset.card_empty, zero_add,
    deficiency_def, Finset.inter_univ, D.card_inNbrFinset_eq]

/-- The total deficiency `∑ u ∈ V \ X, l_k(u, X)` across all vertices outside `X`. -/
noncomputable def totalDeficiency [Fintype V] (D : Digraph V) (k : ℕ) (X : Finset V) : ℕ := by
  classical
  exact ∑ u ∈ Finset.univ \ X, deficiency D k X u

/-- Definitional unfolding of `totalDeficiency`. -/
lemma totalDeficiency_def [Fintype V] [DecidableEq V] (D : Digraph V) (k : ℕ) (X : Finset V) :
    totalDeficiency D k X = ∑ u ∈ Finset.univ \ X, deficiency D k X u := by
  classical
  simp only [totalDeficiency]
  congr!

/-- At `k = 0`, total deficiency is `0`. -/
@[simp] theorem totalDeficiency_zero [Fintype V] (D : Digraph V) (X : Finset V) :
    totalDeficiency D 0 X = 0 := by
  classical
  rw [totalDeficiency_def]
  simp

/-- At `X = Finset.univ`, total deficiency is `0`. -/
@[simp] theorem totalDeficiency_univ [Fintype V] (D : Digraph V) (k : ℕ) :
    totalDeficiency D k Finset.univ = 0 := by
  classical
  rw [totalDeficiency_def, Finset.sdiff_self, Finset.sum_empty]

/-- At `X = ∅`, total deficiency equals `k * Fintype.card V` (the total number of slots). -/
@[simp] theorem totalDeficiency_empty [Fintype V] (D : Digraph V) (k : ℕ) :
    totalDeficiency D k ∅ = k * Fintype.card V := by
  classical
  rw [totalDeficiency_def, Finset.sdiff_empty]
  simp [Finset.sum_const, mul_comm]

/-- For `1 ≤ k`, `totalDeficiency D k X = 0` if and only if `X` is a `k`-dominating finset of
`D`. -/
theorem totalDeficiency_eq_zero_iff [Fintype V] (D : Digraph V) {k : ℕ} (_hk : 1 ≤ k)
    (X : Finset V) : totalDeficiency D k X = 0 ↔ D.IsKDominatingFinset k X := by
  classical
  rw [totalDeficiency_def, Finset.sum_eq_zero_iff, D.isKDominatingFinset_iff]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, deficiency_def, Nat.sub_eq_zero_iff_le,
    or_iff_not_imp_left]

/-- In any loopless digraph `D`, inserting a vertex `v ∉ X` reduces `totalDeficiency D k X` by
precisely `slotCoverage D k X v`. -/
theorem totalDeficiency_sdiff_insert [Fintype V] [DecidableEq V] {D : Digraph V}
    (hloop : D.IsLoopless) (k : ℕ) {X : Finset V} {v : V} (hv : v ∉ X) :
    totalDeficiency D k X - totalDeficiency D k (insert v X) = slotCoverage D k X v := by
  have hsdiff : Finset.univ \ X = insert v (Finset.univ \ insert v X) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and]
    by_cases huv : u = v <;> simp [huv, hv]
  have hv_not : v ∉ Finset.univ \ insert v X := by simp
  have hpoint : ∀ u ∈ Finset.univ \ insert v X,
      deficiency D k X u = deficiency D k (insert v X) u +
        if u ∈ D.outNbrFinset v \ D.kCoveredFinset k X then 1 else 0 := by
    intro u hu
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or] at hu
    rcases hu with ⟨huv, huX⟩
    rw [deficiency_def, deficiency_def]
    by_cases hvu : u ∈ D.outNbrFinset v
    · have hadj : D.Adj v u := D.mem_outNbrFinset_iff.mp hvu
      have hinter : D.inNbrFinset u ∩ insert v X = insert v (D.inNbrFinset u ∩ X) := by
        ext w
        simp only [Finset.mem_inter, Finset.mem_insert, D.mem_inNbrFinset_iff]
        exact ⟨fun ⟨hwu, hw⟩ ↦ hw.elim (.inl ·) fun hwX ↦ .inr ⟨hwu, hwX⟩,
          fun hw ↦ hw.elim (fun hwv ↦ ⟨hwv ▸ hadj, .inl hwv⟩) fun ⟨hwu, hwX⟩ ↦ ⟨hwu, .inr hwX⟩⟩
      have hv_inter : v ∉ D.inNbrFinset u ∩ X := fun h ↦ hv (Finset.mem_inter.mp h).2
      rw [hinter, Finset.card_insert_of_notMem hv_inter]
      by_cases hcov : u ∈ D.kCoveredFinset k X
      · have hnot : u ∉ D.outNbrFinset v \ D.kCoveredFinset k X := fun h ↦
          (Finset.mem_sdiff.mp h).2 hcov
        rw [ite_eq_right hnot, add_zero]
        have hle : k ≤ (D.inNbrFinset u ∩ X).card :=
          (D.mem_kCoveredFinset_iff.mp hcov).resolve_left huX
        omega
      · have hmem : u ∈ D.outNbrFinset v \ D.kCoveredFinset k X :=
          Finset.mem_sdiff.mpr ⟨hvu, hcov⟩
        rw [ite_eq_left hmem]
        have hlt : (D.inNbrFinset u ∩ X).card < k := by
          by_contra hge
          exact hcov (D.mem_kCoveredFinset_iff.mpr (.inr (Nat.le_of_not_lt hge)))
        omega
    · have hinter : D.inNbrFinset u ∩ insert v X = D.inNbrFinset u ∩ X := by
        ext w
        simp only [Finset.mem_inter, Finset.mem_insert, D.mem_inNbrFinset_iff]
        refine ⟨fun ⟨hwu, hw⟩ ↦ ⟨hwu, hw.resolve_left ?_⟩, fun ⟨hwu, hwX⟩ ↦ ⟨hwu, .inr hwX⟩⟩
        rintro rfl
        exact hvu (D.mem_outNbrFinset_iff.mpr hwu)
      have hnot : u ∉ D.outNbrFinset v \ D.kCoveredFinset k X := fun h ↦
        hvu (Finset.mem_sdiff.mp h).1
      rw [hinter, ite_eq_right hnot, add_zero]
  have hsub : D.outNbrFinset v \ D.kCoveredFinset k X ⊆ Finset.univ \ insert v X := by
    intro u hu
    rw [Finset.mem_sdiff] at hu
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
    exact ⟨(hloop.ne_of_adj (D.mem_outNbrFinset_iff.mp hu.1)).symm,
      fun huX ↦ hu.2 (D.subset_kCoveredFinset k X huX)⟩
  have hsum : totalDeficiency D k X = totalDeficiency D k (insert v X) + slotCoverage D k X v := by
    rw [totalDeficiency_def, totalDeficiency_def, slotCoverage_def, hsdiff,
      Finset.sum_insert hv_not, Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]
    simp only [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hsub]
    omega
  omega

/-- For `k = 1` on any loopless digraph `D`, the slot coverage number of `v ∉ X` coincides with
the Basic Greedy gain `bgGain D 1 X v`. -/
theorem slotCoverage_eq_bgGain_of_one [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    {X : Finset V} {v : V} (hv : v ∉ X) : slotCoverage D 1 X v = bgGain D 1 X v := by
  classical
  rw [slotCoverage_def, bgGain_def, deficiency_def, D.closedOutNbrFinset_def v]
  by_cases hcov : v ∈ D.kCoveredFinset 1 X
  · have hle : 1 ≤ (D.inNbrFinset v ∩ X).card :=
      (D.mem_kCoveredFinset_iff.mp hcov).resolve_left hv
    have hsub0 : 1 - (D.inNbrFinset v ∩ X).card = 0 := Nat.sub_eq_zero_of_le hle
    rw [hsub0, add_zero, Finset.insert_sdiff_of_mem _ hcov]
  · have hcard0 : (D.inNbrFinset v ∩ X).card = 0 := by
      by_contra hne
      exact hcov (D.mem_kCoveredFinset_iff.mpr (.inr (Nat.pos_of_ne_zero hne)))
    have hv_not : v ∉ D.outNbrFinset v \ D.kCoveredFinset 1 X := fun h ↦
      hloop v (D.mem_outNbrFinset_iff.mp (Finset.mem_sdiff.mp h).1)
    rw [hcard0, Nat.sub_zero, Finset.insert_sdiff_of_notMem _ hcov,
      Finset.card_insert_of_notMem hv_not]

/-- Fuel-bounded randomized Minimal $k$-Dominating Subset (`MDS`) loop sampling uniformly among
minimum-score candidates at each step. -/
noncomputable def mdsPMFFuel {V : Type*} [DecidableEq V] (score : V → ℕ)
    (isDom : Finset V → Bool) : ℕ → Finset V → Finset V → PMF (Finset V)
  | 0, _, Y => PMF.pure Y
  | fuel + 1, W, Y =>
    if hW : W.Nonempty then
      let U := argminBy W score
      have hU : U.Nonempty := argminBy_nonempty W hW score
      (uniformPMFOfFinset U.attach hU.attach).bind fun v ↦
        let Y' := if isDom (Y.erase v.1) then Y.erase v.1 else Y
        mdsPMFFuel score isDom fuel (W.erase v.1) Y'
    else
      PMF.pure Y

private lemma isMinimalKDominatingFinset_of_mem_support_mdsPMFFuel {V : Type*} [Fintype V]
    [DecidableEq V] (D : Digraph V) (k : ℕ) (score : V → ℕ) (isDom : Finset V → Bool)
    (hisDom : ∀ Z, isDom Z = true ↔ D.IsKDominatingFinset k Z) :
    ∀ (fuel : ℕ) (W Y Z : Finset V), W.card ≤ fuel →
      D.IsKDominatingFinset k Y →
      (∀ u ∈ Y \ W, ¬ D.IsKDominatingFinset k (Y.erase u)) →
      Z ∈ (mdsPMFFuel score isDom fuel W Y).support →
      D.IsMinimalKDominatingFinset k Z
  | 0, W, Y, Z, hle, hY, hmin, hZ => by
    rw [Nat.le_zero, Finset.card_eq_zero] at hle
    subst hle
    rw [mdsPMFFuel, PMF.mem_support_pure_iff] at hZ
    rcases hZ with rfl
    rw [Finset.sdiff_empty] at hmin
    exact (D.isMinimalKDominatingFinset_iff k Z).mpr ⟨hY, hmin⟩
  | fuel + 1, W, Y, Z, hle, hY, hmin, hZ => by
    dsimp only [mdsPMFFuel] at hZ
    by_cases hW : W.Nonempty
    · rw [dite_eq_left hW, PMF.mem_support_bind_iff] at hZ
      obtain ⟨v, -, hZv⟩ := hZ
      have hvW : v.1 ∈ W := argminBy_subset W score v.2
      have hcard_erase : (W.erase v.1).card ≤ fuel := by
        have hlt := Finset.card_erase_lt_of_mem hvW
        omega
      obtain ⟨-, hY', hmin'⟩ :=
        mdsStep_invariant D k hvW (isDom (Y.erase v.1)) (hisDom _) hY hmin
      exact isMinimalKDominatingFinset_of_mem_support_mdsPMFFuel D k score isDom hisDom
        fuel (W.erase v.1) _ Z hcard_erase hY' hmin' hZv
    · rw [dite_eq_right hW, PMF.mem_support_pure_iff] at hZ
      rcases hZ with rfl
      rw [Finset.not_nonempty_iff_eq_empty] at hW
      subst hW
      rw [Finset.sdiff_empty] at hmin
      exact (D.isMinimalKDominatingFinset_iff k Z).mpr ⟨hY, hmin⟩

/-- Fuel-bounded randomized construction phase of Deficiency Coverage Greedy (`DCG`), sampling
uniformly at random from `argmax_{u ∈ V \ X} slotCoverage D k X u` at each iteration. -/
noncomputable def dcgBuildPMFFuel {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (k : ℕ) : ℕ → Finset V → PMF (Finset V)
  | 0, X => PMF.pure X
  | fuel + 1, X =>
    if hcov : D.kCoveredFinset k X = Finset.univ then
      PMF.pure X
    else
      have hW : (Finset.univ \ X).Nonempty := sdiff_univ_nonempty_of_ne hcov
      let U := argmaxBy (Finset.univ \ X) (slotCoverage D k X)
      have hU : U.Nonempty := argmaxBy_nonempty _ hW _
      (uniformPMFOfFinset U.attach hU.attach).bind fun v ↦
        dcgBuildPMFFuel D k fuel (insert v.1 X)

private lemma isKDominatingFinset_of_mem_support_dcgBuildPMFFuel {V : Type*} [Fintype V]
    [DecidableEq V] (D : Digraph V) (k : ℕ) :
    ∀ (fuel : ℕ) (X₀ X : Finset V), (Finset.univ \ X₀).card ≤ fuel →
      X ∈ (dcgBuildPMFFuel D k fuel X₀).support → D.IsKDominatingFinset k X
  | 0, X₀, X, hle, hX => by
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset,
      Finset.univ_subset_iff] at hle
    subst hle
    rw [dcgBuildPMFFuel, PMF.mem_support_pure_iff] at hX
    subst hX
    exact D.isKDominatingFinset_univ k
  | fuel + 1, X₀, X, hle, hX => by
    dsimp only [dcgBuildPMFFuel] at hX
    by_cases hcov : D.kCoveredFinset k X₀ = Finset.univ
    · rw [dite_eq_left hcov, PMF.mem_support_pure_iff] at hX
      rcases hX with rfl
      exact (D.isKDominatingFinset_def k X).mpr hcov
    · rw [dite_eq_right hcov, PMF.mem_support_bind_iff] at hX
      obtain ⟨v, -, hXv⟩ := hX
      have hW : (Finset.univ \ X₀).Nonempty := sdiff_univ_nonempty_of_ne hcov
      have hvW : v.1 ∈ Finset.univ \ X₀ := argmaxBy_subset _ _ v.2
      have hcard_ins : (Finset.univ \ insert v.1 X₀).card ≤ fuel := by
        rw [sdiff_insert_eq_erase]
        have hlt := Finset.card_erase_lt_of_mem hvW
        omega
      exact isKDominatingFinset_of_mem_support_dcgBuildPMFFuel D k fuel (insert v.1 X₀) X
        hcard_ins hXv

/-- The Deficiency Coverage Greedy (`DCG`) probability mass function on `Finset V`: starting from
`∅`, iteratively selects a vertex `v ∈ argmax_{u ∈ V \ X} slotCoverage D k X u` uniformly at
random until all vertices are `k`-covered, and then extracts a minimal `k`-dominating subset via
`MDS`. -/
noncomputable def dcgPMF [Fintype V] (D : Digraph V) (k : ℕ) : PMF (Finset V) := by
  classical
  exact (dcgBuildPMFFuel D k (Fintype.card V) ∅).bind fun X ↦
    mdsPMFFuel (fun v ↦ (D.outNbrFinset v \ X).card)
      (fun Y ↦ propDecide (D.IsKDominatingFinset k Y)) X.card X X

/-- Definitional unfolding of `dcgPMF`. -/
lemma dcgPMF_def [Fintype V] [DecidableEq V] (D : Digraph V) (k : ℕ) :
    dcgPMF D k = (dcgBuildPMFFuel D k (Fintype.card V) ∅).bind fun X ↦
      mdsPMFFuel (fun v ↦ (D.outNbrFinset v \ X).card)
        (fun Y ↦ propDecide (D.IsKDominatingFinset k Y)) X.card X X := by
  classical
  simp only [dcgPMF]
  congr!

private lemma dcgBuildPMFFuel_zero_k {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    ∀ (fuel : ℕ) (X : Finset V), dcgBuildPMFFuel D 0 fuel X = PMF.pure X
  | 0, _ => rfl
  | _ + 1, X => dite_eq_left (kCoveredFinset_zero D X)

/-- At `k = 0`, `dcgPMF` is concentrated at `∅`. -/
@[simp] theorem dcgPMF_zero [Fintype V] (D : Digraph V) :
    dcgPMF D 0 = PMF.pure ∅ := by
  classical
  rw [dcgPMF_def, dcgBuildPMFFuel_zero_k, PMF.pure_bind, Finset.card_empty]
  dsimp only [mdsPMFFuel]

/-- Every finset `Y` in the support of `dcgPMF D k` (for `1 ≤ k`) is a minimal `k`-dominating
finset of `D`. -/
theorem mem_support_dcgPMF_isMinimalKDominatingFinset [Fintype V] (D : Digraph V) {k : ℕ}
    (_hk : 1 ≤ k) {Y : Finset V} (hY : Y ∈ (dcgPMF D k).support) :
    D.IsMinimalKDominatingFinset k Y := by
  classical
  rw [dcgPMF_def, PMF.mem_support_bind_iff] at hY
  obtain ⟨X, hX, hYX⟩ := hY
  exact isMinimalKDominatingFinset_of_mem_support_mdsPMFFuel D k _ _
    (fun Z ↦ propDecide_eq_true_iff _) X.card X X Y le_rfl
    (isKDominatingFinset_of_mem_support_dcgBuildPMFFuel D k (Fintype.card V) ∅ X (by simp) hX)
    (fun u hu ↦ absurd hu (by rw [Finset.sdiff_self]; exact Finset.notMem_empty u)) hYX

/-- Candidate selector for Deficiency Coverage Greedy (`DCG`) parameterized by `choose`. -/
noncomputable def dcgSelect [Fintype V] (D : Digraph V) (k : ℕ)
    (choose : (S : Finset V) → S.Nonempty → {v : V // v ∈ S})
    (X W : Finset V) (hW : W.Nonempty) : {v : V // v ∈ W} :=
  let U := argmaxBy W (slotCoverage D k X)
  let v := choose U (argmaxBy_nonempty W hW (slotCoverage D k X))
  ⟨v.1, argmaxBy_subset W (slotCoverage D k X) v.2⟩

/-- Deterministic Deficiency Coverage Greedy (`DCG`) heuristic parameterized by an arbitrary
tie-breaking selector `choose` on nonempty candidate finsets. -/
noncomputable def dcgWithChoice [Fintype V] (D : Digraph V) (k : ℕ)
    (choose : (S : Finset V) → S.Nonempty → {v : V // v ∈ S}) : Finset V := by
  classical
  exact mdsWithChoice D k choose
    (greedyBuildFuel (fun X ↦ propDecide (D.IsKDominatingFinset k X)) (dcgSelect D k choose)
      (Fintype.card V) ∅)

/-- Definitional unfolding of `dcgWithChoice`. -/
lemma dcgWithChoice_def [Fintype V] [DecidableEq V] (D : Digraph V) (k : ℕ)
    (choose : (S : Finset V) → S.Nonempty → {v : V // v ∈ S}) :
    dcgWithChoice D k choose = mdsWithChoice D k choose
      (greedyBuildFuel (fun X ↦ propDecide (D.IsKDominatingFinset k X)) (dcgSelect D k choose)
        (Fintype.card V) ∅) := by
  classical
  simp only [dcgWithChoice]
  congr!

/-- At `k = 0`, `dcgWithChoice` returns `∅`. -/
@[simp] theorem dcgWithChoice_zero [Fintype V] (D : Digraph V)
    (choose : (S : Finset V) → S.Nonempty → {v : V // v ∈ S}) :
    dcgWithChoice D 0 choose = ∅ := by
  classical
  rw [dcgWithChoice_def, greedyBuildFuel_zero_k D _ (fun Z ↦ propDecide_eq_true_iff _),
    mdsWithChoice_empty]

private lemma greedyBuildFuel_dcgSelect_mem_support [Fintype V] [DecidableEq V]
    (D : Digraph V) (k : ℕ) (choose : (S : Finset V) → S.Nonempty → {v : V // v ∈ S}) :
    ∀ (fuel : ℕ) (X₀ : Finset V),
      greedyBuildFuel (fun X ↦ propDecide (D.IsKDominatingFinset k X))
        (dcgSelect D k choose) fuel X₀ ∈ (dcgBuildPMFFuel D k fuel X₀).support
  | 0, X₀ => (PMF.mem_support_pure_iff _ _).mpr rfl
  | fuel + 1, X₀ => by
    dsimp only [greedyBuildFuel, dcgBuildPMFFuel]
    by_cases hcov : D.kCoveredFinset k X₀ = Finset.univ
    · have hc : propDecide (D.IsKDominatingFinset k X₀) = true :=
        (propDecide_eq_true_iff _).mpr ((D.isKDominatingFinset_def k X₀).mpr hcov)
      rw [ite_eq_left hc, dite_eq_left hcov, PMF.mem_support_pure_iff]
    · have hc : ¬ propDecide (D.IsKDominatingFinset k X₀) = true := fun h ↦
        hcov ((D.isKDominatingFinset_def k X₀).mp ((propDecide_eq_true_iff _).mp h))
      have hW : (Finset.univ \ X₀).Nonempty := sdiff_univ_nonempty_of_ne hcov
      rw [ite_eq_right hc, dite_eq_left hW, dite_eq_right hcov, PMF.mem_support_bind_iff]
      set U := argmaxBy (Finset.univ \ X₀) (slotCoverage D k X₀)
      have hU : U.Nonempty := argmaxBy_nonempty _ hW _
      set v := choose U hU
      have hv_supp : v ∈ (uniformPMFOfFinset U.attach hU.attach).support :=
        (mem_support_uniformPMFOfFinset U.attach hU.attach v).mpr (Finset.mem_attach U v)
      exact ⟨v, hv_supp, greedyBuildFuel_dcgSelect_mem_support D k choose fuel (insert v.1 X₀)⟩

private lemma mdsFuel_mem_support_mdsPMFFuel [Fintype V] [DecidableEq V]
    (D : Digraph V) (k : ℕ) (score : V → ℕ)
    (choose : (S : Finset V) → S.Nonempty → {v : V // v ∈ S}) :
    ∀ (fuel : ℕ) (W Y : Finset V),
      mdsFuel score (fun Z ↦ propDecide (D.IsKDominatingFinset k Z)) choose fuel W Y ∈
        (mdsPMFFuel score (fun Z ↦ propDecide (D.IsKDominatingFinset k Z))
          fuel W Y).support
  | 0, _, Y => (PMF.mem_support_pure_iff _ _).mpr rfl
  | fuel + 1, W, Y => by
    dsimp only [mdsFuel, mdsPMFFuel]
    by_cases hW : W.Nonempty
    · rw [dite_eq_left hW, dite_eq_left hW, PMF.mem_support_bind_iff]
      set U := argminBy W score
      have hU : U.Nonempty := argminBy_nonempty W hW score
      set v := choose U hU
      have hv_supp : v ∈ (uniformPMFOfFinset U.attach hU.attach).support :=
        (mem_support_uniformPMFOfFinset U.attach hU.attach v).mpr (Finset.mem_attach U v)
      exact ⟨v, hv_supp, mdsFuel_mem_support_mdsPMFFuel D k score choose fuel _ _⟩
    · rw [dite_eq_right hW, dite_eq_right hW]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl

/-- For every tie-breaking selector `choose`, `dcgWithChoice D k choose` belongs to the support
of `dcgPMF D k`. -/
theorem dcgWithChoice_mem_support_dcgPMF [Fintype V] (D : Digraph V) (k : ℕ)
    (choose : (S : Finset V) → S.Nonempty → {v : V // v ∈ S}) :
    dcgWithChoice D k choose ∈ (dcgPMF D k).support := by
  classical
  rw [dcgWithChoice_def, dcgPMF_def, PMF.mem_support_bind_iff]
  set X := greedyBuildFuel (fun Z ↦ propDecide (D.IsKDominatingFinset k Z))
    (dcgSelect D k choose) (Fintype.card V) ∅
  refine ⟨X, greedyBuildFuel_dcgSelect_mem_support D k choose (Fintype.card V) ∅, ?_⟩
  rw [mdsWithChoice_def]
  exact mdsFuel_mem_support_mdsPMFFuel D k _ choose X.card X X

/-- For every `1 ≤ k` and every tie-breaking selector `choose`, `dcgWithChoice D k choose` is a
minimal `k`-dominating finset of `D`. -/
theorem isMinimalKDominatingFinset_dcgWithChoice [Fintype V] (D : Digraph V) {k : ℕ}
    (hk : 1 ≤ k) (choose : (S : Finset V) → S.Nonempty → {v : V // v ∈ S}) :
    D.IsMinimalKDominatingFinset k (dcgWithChoice D k choose) :=
  mem_support_dcgPMF_isMinimalKDominatingFinset D hk (dcgWithChoice_mem_support_dcgPMF D k choose)

end DeficiencyCoverageGreedy

/-! ### 5. Out-Neighbourhood Importance Factor, Two-Criteria Greedy (`TCG`), and Witness -/

section TwoCriteriaGreedy

variable {V : Type*}

/-- The out-neighbourhood importance factor `f_D(v) = ∑ u ∈ N^+(v), d^-(u)` of a vertex `v` in a
finite digraph `D`. -/
noncomputable def outImportance [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  ∑ u ∈ D.outNbrFinset v, D.inDegree u

/-- Definitional unfolding of `outImportance`. -/
lemma outImportance_def [Fintype V] (D : Digraph V) (v : V) :
    outImportance D v = ∑ u ∈ D.outNbrFinset v, D.inDegree u := rfl

/-- In the empty digraph `⊥`, every vertex has out-neighbourhood importance `0`. -/
@[simp] theorem outImportance_bot [Fintype V] (v : V) :
    outImportance (⊥ : Digraph V) v = 0 := by
  rw [outImportance_def]
  simp

/-- Double-counting identity: summing `outImportance D v` over all `v : V` equals the sum of
squared in-degrees `∑ u : V, (D.inDegree u) ^ 2`. -/
theorem sum_outImportance_eq_sum_inDegree_sq [Fintype V] (D : Digraph V) :
    ∑ v : V, outImportance D v = ∑ u : V, (D.inDegree u) ^ 2 := by
  classical
  have hrow : ∀ v : V, outImportance D v =
      ∑ u : V, if u ∈ D.outNbrFinset v then D.inDegree u else 0 := fun v ↦ by
    rw [outImportance_def, Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [hrow, D.mem_outNbrFinset_iff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hfilter : Finset.univ.filter (fun v ↦ D.Adj v u) = D.inNbrFinset u := by
    ext v
    simp
  rw [← Finset.sum_filter, hfilter, Finset.sum_const, smul_eq_mul,
    D.card_inNbrFinset_eq u, sq]

/-- Directed handshaking balance used in the worst-case time complexity accounting of Two-Criteria
Greedy: the sum of out-degrees equals the sum of in-degrees across all vertices of `D`. -/
theorem sum_outDegree_eq_sum_inDegree_greedy [Fintype V] (D : Digraph V) :
    ∑ v : V, D.outDegree v = ∑ v : V, D.inDegree v :=
  D.sum_outDegree_eq_sum_inDegree

/-- Candidate selector for Two-Criteria Greedy (`TCG`): first maximizes `slotCoverage D k X` over
`W`, then breaks ties by maximizing `outImportance D`, and finally breaks ties by `LinearOrder V`.
-/
noncomputable def tcgSelect [Fintype V] [LinearOrder V] (D : Digraph V) (k : ℕ)
    (X W : Finset V) (hW : W.Nonempty) : {v : V // v ∈ W} :=
  let U := argmaxBy W (slotCoverage D k X)
  have hU : U.Nonempty := argmaxBy_nonempty W hW (slotCoverage D k X)
  let U' := argmaxBy U (outImportance D)
  let v := linearMinSelect U' (argmaxBy_nonempty U hU (outImportance D))
  ⟨v.1, argmaxBy_subset W (slotCoverage D k X) (argmaxBy_subset U (outImportance D) v.2)⟩

/-- Construction phase of Two-Criteria Greedy (`TCG`) starting from an arbitrary initial subset
`X₀ : Finset V`: iteratively maximizes `slotCoverage D k X u` over `V \ X`, breaks ties by
maximizing `outImportance D u` (and finally by `LinearOrder V`), and inserts the chosen vertex
until `D.kCoveredFinset k X = Finset.univ`. -/
noncomputable def twoCriteriaGreedyBuildFrom [Fintype V] (D : Digraph V) [LinearOrder V]
    (k : ℕ) (X₀ : Finset V) : Finset V :=
  greedyBuildFuel (fun X ↦ propDecide (D.IsKDominatingFinset k X)) (tcgSelect D k)
    (Fintype.card V) X₀

/-- Definitional unfolding of `twoCriteriaGreedyBuildFrom`. -/
lemma twoCriteriaGreedyBuildFrom_def [Fintype V] (D : Digraph V) [LinearOrder V]
    (k : ℕ) (X₀ : Finset V) :
    twoCriteriaGreedyBuildFrom D k X₀ =
      greedyBuildFuel (fun X ↦ propDecide (D.IsKDominatingFinset k X)) (tcgSelect D k)
        (Fintype.card V) X₀ := rfl

private lemma greedyBuildFuel_univ {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (k : ℕ) (isAllCov : Finset V → Bool)
    (hisAllCov : ∀ Z, isAllCov Z = true ↔ D.IsKDominatingFinset k Z)
    (select : (X W : Finset V) → W.Nonempty → {v : V // v ∈ W}) :
    ∀ fuel : ℕ, greedyBuildFuel isAllCov select fuel Finset.univ = Finset.univ
  | 0 => rfl
  | _ + 1 => ite_eq_left ((hisAllCov Finset.univ).mpr (D.isKDominatingFinset_univ k))

/-- Starting `twoCriteriaGreedyBuildFrom` at `Finset.univ` returns `Finset.univ`. -/
@[simp] theorem twoCriteriaGreedyBuildFrom_univ [Fintype V] (D : Digraph V) [LinearOrder V]
    (k : ℕ) : twoCriteriaGreedyBuildFrom D k Finset.univ = Finset.univ := by
  rw [twoCriteriaGreedyBuildFrom_def]
  exact greedyBuildFuel_univ D k _ (fun Z ↦ propDecide_eq_true_iff _) (tcgSelect D k)
    (Fintype.card V)

/-- At `k = 0`, `twoCriteriaGreedyBuildFrom` immediately returns `X₀`. -/
@[simp] theorem twoCriteriaGreedyBuildFrom_zero [Fintype V] (D : Digraph V) [LinearOrder V]
    (X₀ : Finset V) : twoCriteriaGreedyBuildFrom D 0 X₀ = X₀ := by
  rw [twoCriteriaGreedyBuildFrom_def]
  exact greedyBuildFuel_zero_k D _ (fun Z ↦ propDecide_eq_true_iff _) (tcgSelect D 0)
    (Fintype.card V) X₀

/-- Two-Criteria Greedy (`TCG`) starting from an arbitrary initial subset `X₀ : Finset V`,
followed by `minimalKDominatingSubset`. -/
noncomputable def twoCriteriaGreedyFrom [Fintype V] (D : Digraph V) [LinearOrder V]
    (k : ℕ) (X₀ : Finset V) : Finset V :=
  minimalKDominatingSubset D k (twoCriteriaGreedyBuildFrom D k X₀)

/-- Definitional unfolding of `twoCriteriaGreedyFrom`. -/
lemma twoCriteriaGreedyFrom_def [Fintype V] (D : Digraph V) [LinearOrder V]
    (k : ℕ) (X₀ : Finset V) :
    twoCriteriaGreedyFrom D k X₀ =
      minimalKDominatingSubset D k (twoCriteriaGreedyBuildFrom D k X₀) := rfl

/-- At `k = 0`, `twoCriteriaGreedyFrom` returns `∅`. -/
@[simp] theorem twoCriteriaGreedyFrom_zero [Fintype V] (D : Digraph V) [LinearOrder V]
    (X₀ : Finset V) : twoCriteriaGreedyFrom D 0 X₀ = ∅ := by
  rw [twoCriteriaGreedyFrom_def, twoCriteriaGreedyBuildFrom_zero]
  classical
  rw [minimalKDominatingSubset_def, mdsWithChoice_def]
  have hsub : mdsFuel (fun v ↦ (D.outNbrFinset v \ X₀).card)
      (fun Y ↦ propDecide (D.IsKDominatingFinset 0 Y)) linearMinSelect X₀.card X₀ X₀ ⊆ ∅ := by
    have hmin := isMinimalKDominatingFinset_mdsFuel D 0
      (fun v ↦ (D.outNbrFinset v \ X₀).card)
      (fun Y ↦ propDecide (D.IsKDominatingFinset 0 Y))
      (fun Z ↦ propDecide_eq_true_iff _) linearMinSelect X₀.card le_rfl
      ((D.isKDominatingFinset_def 0 X₀).mpr (kCoveredFinset_zero D X₀))
      (fun u hu ↦ absurd hu (by rw [Finset.sdiff_self]; exact Finset.notMem_empty u))
    intro u hu
    exfalso
    exact (D.isMinimalKDominatingFinset_iff 0 _).mp hmin |>.2 u hu
      ((D.isKDominatingFinset_def 0 _).mpr (kCoveredFinset_zero D _))
  exact Finset.subset_empty.mp hsub

/-- Standard Two-Criteria Greedy (`TCG`) initialized from `∅`. -/
noncomputable def twoCriteriaGreedy [Fintype V] (D : Digraph V) [LinearOrder V] (k : ℕ) :
    Finset V :=
  twoCriteriaGreedyFrom D k ∅

/-- Definitional unfolding of `twoCriteriaGreedy`. -/
lemma twoCriteriaGreedy_def [Fintype V] (D : Digraph V) [LinearOrder V] (k : ℕ) :
    twoCriteriaGreedy D k = twoCriteriaGreedyFrom D k ∅ := rfl

/-- At `k = 0`, `twoCriteriaGreedy` returns `∅`. -/
@[simp] theorem twoCriteriaGreedy_zero [Fintype V] (D : Digraph V) [LinearOrder V] :
    twoCriteriaGreedy D 0 = ∅ :=
  twoCriteriaGreedyFrom_zero D ∅

/-- For every `1 ≤ k` and arbitrary initial subset `X₀ : Finset V`,
`twoCriteriaGreedyBuildFrom D k X₀` produces a `k`-dominating finset of `D`. -/
theorem isKDominatingFinset_twoCriteriaGreedyBuildFrom [Fintype V] (D : Digraph V) [LinearOrder V]
    {k : ℕ} (_hk : 1 ≤ k) (X₀ : Finset V) :
    D.IsKDominatingFinset k (twoCriteriaGreedyBuildFrom D k X₀) := by
  rw [twoCriteriaGreedyBuildFrom_def]
  exact isKDominatingFinset_greedyBuildFuel D k _ (fun Z ↦ propDecide_eq_true_iff _)
    (tcgSelect D k) (Fintype.card V) X₀ (Finset.card_le_univ _)

/-- For every `1 ≤ k` and arbitrary initial subset `X₀ : Finset V`, `twoCriteriaGreedyFrom D k X₀`
produces a minimal `k`-dominating finset of `D`. -/
theorem isMinimalKDominatingFinset_twoCriteriaGreedyFrom [Fintype V] (D : Digraph V) [LinearOrder V]
    {k : ℕ} (hk : 1 ≤ k) (X₀ : Finset V) :
    D.IsMinimalKDominatingFinset k (twoCriteriaGreedyFrom D k X₀) :=
  isMinimalKDominatingFinset_minimalKDominatingSubset D k
    (isKDominatingFinset_twoCriteriaGreedyBuildFrom D hk X₀)

/-- For every `1 ≤ k`, `twoCriteriaGreedy D k` produces a minimal `k`-dominating finset of `D`.
-/
theorem isMinimalKDominatingFinset_twoCriteriaGreedy [Fintype V] (D : Digraph V) [LinearOrder V]
    {k : ℕ} (hk : 1 ≤ k) : D.IsMinimalKDominatingFinset k (twoCriteriaGreedy D k) :=
  isMinimalKDominatingFinset_twoCriteriaGreedyFrom D hk ∅

/-- The `k`-domination number of `D` is bounded above by `(twoCriteriaGreedy D k).card` for all
`1 ≤ k`. -/
theorem kDominationNumber_le_card_twoCriteriaGreedy [Fintype V] (D : Digraph V) [LinearOrder V]
    {k : ℕ} (hk : 1 ≤ k) : D.kDominationNumber k ≤ (twoCriteriaGreedy D k).card :=
  D.kDominationNumber_le_of_isKDominatingFinset
    (isMinimalKDominatingFinset_twoCriteriaGreedy D hk).isKDominatingFinset

private def compOutNbrs {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) :
    Finset V :=
  Finset.univ.filter fun w ↦ D.Adj v w

private def compInNbrs {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) :
    Finset V :=
  Finset.univ.filter fun u ↦ D.Adj u v

private def compKCovered {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (k : ℕ) (X : Finset V) : Finset V :=
  Finset.univ.filter fun v ↦ v ∈ X ∨ k ≤ (compInNbrs D v ∩ X).card

private lemma kCoveredFinset_eq_compKCovered {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (k : ℕ) (X : Finset V) :
    D.kCoveredFinset k X = compKCovered D k X := by
  ext v
  rw [D.kCoveredFinset_def k X, compKCovered, Finset.mem_filter, Finset.mem_filter,
    D.inNbrFinset_def v, compInNbrs]

private def compIsDom {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (k : ℕ) (X : Finset V) : Bool :=
  decide (∀ v : V, v ∈ X ∨ k ≤ (compInNbrs D v ∩ X).card)

private lemma compIsDom_eq_propDecide {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (k : ℕ) (X : Finset V) :
    propDecide (D.IsKDominatingFinset k X) = compIsDom D k X := by
  rw [Bool.eq_iff_iff, propDecide_eq_true_iff, compIsDom, decide_eq_true_iff,
    D.isKDominatingFinset_iff]
  simp only [D.inNbrFinset_def, compInNbrs]

private def compBgSelect {V : Type*} [Fintype V] [LinearOrder V] (D : Digraph V)
    [DecidableRel D.Adj] (k : ℕ) (X W : Finset V) (hW : W.Nonempty) : {v : V // v ∈ W} :=
  let gain := fun u ↦ (insert u (compOutNbrs D u) \ compKCovered D k X).card
  let U := argmaxBy W gain
  let v := linearMinSelect U (argmaxBy_nonempty W hW gain)
  ⟨v.1, argmaxBy_subset W gain v.2⟩

private def compTcgSelect {V : Type*} [Fintype V] [LinearOrder V] (D : Digraph V)
    [DecidableRel D.Adj] (k : ℕ) (X W : Finset V) (hW : W.Nonempty) : {v : V // v ∈ W} :=
  let slot := fun u ↦
    (compOutNbrs D u \ compKCovered D k X).card + (k - (compInNbrs D u ∩ X).card)
  let imp := fun u ↦ ∑ w ∈ compOutNbrs D u, (compInNbrs D w).card
  let U := argmaxBy W slot
  have hU : U.Nonempty := argmaxBy_nonempty W hW slot
  let U' := argmaxBy U imp
  let v := linearMinSelect U' (argmaxBy_nonempty U hU imp)
  ⟨v.1, argmaxBy_subset W slot (argmaxBy_subset U imp v.2)⟩

private def compMDS {V : Type*} [Fintype V] [LinearOrder V] (D : Digraph V) [DecidableRel D.Adj]
    (k : ℕ) (X : Finset V) : Finset V :=
  mdsFuel (fun v ↦ (compOutNbrs D v \ X).card) (compIsDom D k) linearMinSelect X.card X X

private lemma minimalKDominatingSubset_eq_compMDS {V : Type*} [Fintype V] [LinearOrder V]
    (D : Digraph V) [DecidableRel D.Adj] (k : ℕ) (X : Finset V) :
    minimalKDominatingSubset D k X = compMDS D k X := by
  rw [minimalKDominatingSubset_def, mdsWithChoice_def, compMDS]
  have hsc : (fun v ↦ (D.outNbrFinset v \ X).card) =
      (fun v ↦ (compOutNbrs D v \ X).card) := by
    ext v
    rw [D.outNbrFinset_def v, compOutNbrs]
  have hdom : (fun Y ↦ propDecide (D.IsKDominatingFinset k Y)) = compIsDom D k :=
    funext (compIsDom_eq_propDecide D k)
  rw [hsc, hdom]

private lemma basicGreedy_eq_comp {V : Type*} [Fintype V] [LinearOrder V]
    (D : Digraph V) [DecidableRel D.Adj] (k : ℕ) :
    basicGreedy D k =
      compMDS D k (greedyBuildFuel (compIsDom D k) (compBgSelect D k) (Fintype.card V) ∅) := by
  rw [basicGreedy_def, minimalKDominatingSubset_eq_compMDS, basicGreedyBuild_def]
  congr 1
  refine greedyBuildFuel_eq_of_congr _ _ _ _ (compIsDom_eq_propDecide D k) (fun X W hW ↦ ?_)
    (Fintype.card V) ∅
  have hgain : bgGain D k X =
      fun u ↦ (insert u (compOutNbrs D u) \ compKCovered D k X).card := by
    ext u
    rw [bgGain_def, D.closedOutNbrFinset_def u, D.outNbrFinset_def u,
      kCoveredFinset_eq_compKCovered D k X, compOutNbrs]
  dsimp only [bgSelect, compBgSelect]
  exact linearMinSelect_congr (by rw [hgain])
    (argmaxBy_nonempty W hW _) (argmaxBy_nonempty W hW _)

private lemma twoCriteriaGreedy_eq_comp {V : Type*} [Fintype V] [LinearOrder V]
    (D : Digraph V) [DecidableRel D.Adj] (k : ℕ) :
    twoCriteriaGreedy D k =
      compMDS D k (greedyBuildFuel (compIsDom D k) (compTcgSelect D k) (Fintype.card V) ∅) := by
  rw [twoCriteriaGreedy_def, twoCriteriaGreedyFrom_def, minimalKDominatingSubset_eq_compMDS,
    twoCriteriaGreedyBuildFrom_def]
  congr 1
  refine greedyBuildFuel_eq_of_congr _ _ _ _ (compIsDom_eq_propDecide D k) (fun X W hW ↦ ?_)
    (Fintype.card V) ∅
  have hslot : slotCoverage D k X =
      fun u ↦ (compOutNbrs D u \ compKCovered D k X).card + (k - (compInNbrs D u ∩ X).card) := by
    ext u
    rw [slotCoverage_def, deficiency_def, D.outNbrFinset_def u, D.inNbrFinset_def u,
      kCoveredFinset_eq_compKCovered D k X, compOutNbrs, compInNbrs]
  have himp : outImportance D =
      fun u ↦ ∑ w ∈ compOutNbrs D u, (compInNbrs D w).card := by
    ext u
    rw [outImportance_def, D.outNbrFinset_def u]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [D.inDegree_eq_card_filter w, compInNbrs]
  dsimp only [tcgSelect, compTcgSelect]
  exact linearMinSelect_congr (by rw [hslot, himp])
    (argmaxBy_nonempty _ (argmaxBy_nonempty W hW _) _)
    (argmaxBy_nonempty _ (argmaxBy_nonempty W hW _) _)

private def witnessAdj (u v : Fin 6) : Prop :=
  (u = 0 ∧ (v = 2 ∨ v = 3)) ∨
  (u = 2 ∧ v = 1) ∨
  (u = 3 ∧ (v = 1 ∨ v = 2)) ∨
  (u = 4 ∧ (v = 0 ∨ v = 5)) ∨
  (u = 5 ∧ v = 1)

private instance : DecidableRel witnessAdj := fun u v ↦ by
  unfold witnessAdj
  infer_instance

/-- Concrete comparison witness on a loopless `6`-vertex digraph demonstrating `basicGreedy`,
`twoCriteriaGreedy`, and `minimalKDominatingSubset` in action: `basicGreedy D 1` returns
`{0, 1, 4}` of size `3`, `twoCriteriaGreedy D 1` breaks the initial tie via `outImportance` and
returns `{3, 4}` of size `2 < 3` (achieving `D.kDominationNumber 1 = 2`), and
`minimalKDominatingSubset D 1 {0, 1, 3, 4}` prunes the non-minimal $1$-dominating set
`{0, 1, 3, 4}` of size `4` down to `{3, 4}` of size `2`. -/
theorem greedyComparisonWitness :
    ∃ (D : Digraph (Fin 6)) (X₀ : Finset (Fin 6)),
      D.IsLoopless ∧
      D.IsKDominatingFinset 1 X₀ ∧
      X₀.card = 4 ∧
      minimalKDominatingSubset D 1 X₀ = {3, 4} ∧
      basicGreedy D 1 = {0, 1, 4} ∧
      twoCriteriaGreedy D 1 = {3, 4} ∧
      (twoCriteriaGreedy D 1).card < (basicGreedy D 1).card ∧
      D.kDominationNumber 1 = 2 := by
  let D : Digraph (Fin 6) := ⟨witnessAdj⟩
  have hloop : D.IsLoopless := by
    rw [D.isLoopless_iff]
    intro v
    fin_cases v <;> decide
  have hX0 : D.IsKDominatingFinset 1 ({0, 1, 3, 4} : Finset (Fin 6)) := by decide
  have hmds : minimalKDominatingSubset D 1 ({0, 1, 3, 4} : Finset (Fin 6)) = {3, 4} := by
    rw [minimalKDominatingSubset_eq_compMDS, Finset.ext_iff]
    decide
  have hbg : basicGreedy D 1 = {0, 1, 4} := by
    rw [basicGreedy_eq_comp, Finset.ext_iff]
    decide
  have htcg : twoCriteriaGreedy D 1 = {3, 4} := by
    rw [twoCriteriaGreedy_eq_comp, Finset.ext_iff]
    decide
  have hlt : (twoCriteriaGreedy D 1).card < (basicGreedy D 1).card := by
    rw [htcg, hbg]
    decide
  have hdomNum : D.kDominationNumber 1 = 2 := by
    refine le_antisymm ?_ ?_
    · exact (kDominationNumber_le_card_twoCriteriaGreedy D (by decide)).trans_eq
        (by rw [htcg]; decide)
    · obtain ⟨Y, hY, hcard⟩ := D.exists_isKDominatingFinset_card_eq_kDominationNumber 1
      rw [← hcard]
      by_contra hlt1
      have hle1 : Y.card ≤ 1 := Nat.lt_succ_iff.mp (Nat.not_le.mp hlt1)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · obtain rfl := Finset.card_eq_zero.mp h0
        have hbad : ¬ D.IsKDominatingFinset 1 (∅ : Finset (Fin 6)) := by decide
        exact hbad hY
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        fin_cases a
        · exact absurd hY (by decide)
        · exact absurd hY (by decide)
        · exact absurd hY (by decide)
        · exact absurd hY (by decide)
        · exact absurd hY (by decide)
        · exact absurd hY (by decide)
  exact ⟨D, {0, 1, 3, 4}, hloop, hX0, by decide, hmds, hbg, htcg, hlt, hdomNum⟩

end TwoCriteriaGreedy

end Papers.arxiv_2409_04226
