module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hans Colonius,
"A technical note on finite best-worst random utility model representations",
arXiv:2408.08165 (v2), https://arxiv.org/abs/2408.08165. Original paper copyright (c) 2024
Hans Colonius, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv-2408.08165/README.md.
-/

public import Papers.arxiv_2408_08165.BlockMarschak
public import Papers.arxiv_2408_08165.RankingPartition
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fixed-Pair Ranking Weights, Four-Alternative Construction, and Uniform-Cell Repair

Formalization (under standard Lean axioms) of Section 2 and Subsection 2.1 of Hans Colonius,
*A technical note on finite best-worst random utility model representations* (`arXiv:2408.08165v2`,
https://arxiv.org/abs/2408.08165).

Given a best-worst choice probability assignment `bw : BestWorstChoiceProb A` on a finite set of
alternatives `A` and a fixed pair of distinct alternatives `i ≠ j`, every ranking `π : Ranking A`
lies in a unique outer best-worst cell `outerBestWorstRankingSet B i j` or
`outerBestWorstRankingSet B j i` for a subset `B ⊆ A \ {i, j}` of elements ranked strictly outside
the interval between `i` and `j`. Assigning each such ranking the uniform cell weight
$K_{ij, B} / |S_{\mathrm{outer}}(i~A \setminus B~j)|$ (or its $(j, i)$ swap) yields a real-valued
weight function `BestWorstChoiceProb.fixedPairWeight` whose total mass over `Ranking A` equals `1`
unconditionally, and whose sums over `bestWorstRankingSet D i j` and `bestWorstRankingSet D j i`
recover `bw D i j` and `bw D j i` for all menus `D` containing `i` and `j`.

When the fixed-pair Block–Marschak polynomials $K_{ij, B}$ and $K_{ji, B}$ are nonnegative for all
`B ⊆ A \ {i, j}`, these weights define a genuine probability measure
`BestWorstChoiceProb.fixedPairMeasure` on `Ranking A`. Across all pairs simultaneously, a
probability measure satisfying the uniform-cell weight formula on every outer cell exists if and
only if all Block–Marschak polynomials are nonnegative and the cross-pair consistency condition
`BestWorstChoiceProb.IsUniformCellConsistent` holds; every such measure represents `bw` on all
menus `D` of size at least `2` and all distinct pairs `a, b ∈ D`.

## Main declarations

- **Fixed-pair uniform cell weights**:
  - `Papers.arxiv_2408_08165.BestWorstChoiceProb.fixedPairWeight`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.fixedPairWeight_def`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.fixedPairWeight_eq_of_mem_outer`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.fixedPairWeight_eq_of_mem_outer_swap`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.fixedPairWeight_swap`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.fixedPairWeight_nonneg`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.sum_outerBestWorstRankingSet_fixedPairWeight`.
- **Signed identities and fixed-pair probability measure**:
  - `BestWorstChoiceProb.sum_blockMarschak_four_alternatives_eq_one`: explicit
    four-alternative cancellation identity over `{∅, {k}, {l}, {k, l}}`.
  - `Papers.arxiv_2408_08165.BestWorstChoiceProb.sum_fixedPairWeight_eq_one`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.sum_fixedPairWeight_four_alternatives_eq_one`:
    unconditional unit-sum identities over `Ranking A`.
  - `Papers.arxiv_2408_08165.BestWorstChoiceProb.sum_bestWorstRankingSet_fixedPairWeight`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.sum_bestWorstRankingSet_fixedPairWeight_swap`:
    signed recovery of `bw D i j` and `bw D j i` for all `D` containing `i, j`.
  - `Papers.arxiv_2408_08165.BestWorstChoiceProb.fixedPairMeasure`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.isProbabilityMeasure_fixedPairMeasure`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.fixedPairMeasure_real_singleton`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.fixedPairMeasure_real_univ`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.fixedPairMeasure_univ`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.fixedPairMeasure_real_bestWorstRankingSet`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.fixedPair_prop_four_alternatives`: fixed-pair
    probability measure and its four-alternative specialization.
- **Sharp all-pairs uniform-cell characterization**:
  - `Papers.arxiv_2408_08165.BestWorstChoiceProb.IsUniformCellConsistent`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.isUniformCellConsistent_def`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.exists_uniform_cell_measure_iff`,
    `Papers.arxiv_2408_08165.BestWorstChoiceProb.uniform_cell_measure_represents_all_pairs`.
- **Counterexamples and `Fin 4` non-vacuity witnesses**:
  - `Papers.arxiv_2408_08165.exists_fixedPairWeight_negBMChoiceProb_lt_zero`: negative weight on
    `negBMChoiceProb` when Block–Marschak nonnegativity is omitted.
  - `canonicalFin4Ranking`, `deterministicFin4ChoiceProb`,
    `Papers.arxiv_2408_08165.blockMarschak_deterministicFin4ChoiceProb_eq`,
    `Papers.arxiv_2408_08165.blockMarschak_deterministicFin4ChoiceProb_nonneg`,
    `Papers.arxiv_2408_08165.fixedPairMeasure_deterministicFin4_other_pair_eq`,
    `Papers.arxiv_2408_08165.deterministicFin4ChoiceProb_pair_two_one`,
    `Papers.arxiv_2408_08165.fixedPairMeasure_deterministicFin4_ne_other_pair`,
    `not_isUniformCellConsistent_deterministicFin4ChoiceProb`: genuine `Fin 4`
    deterministic RUM with nonnegative Block–Marschak polynomials where the fixed-pair measure
    disagrees on other pairs and fails cross-pair uniform-cell consistency.
  - `Papers.arxiv_2408_08165.blockMarschak_uniformBestWorstChoiceProb`,
    `Papers.arxiv_2408_08165.isUniformCellConsistent_uniformBestWorstChoiceProb`,
    `Papers.arxiv_2408_08165.blockMarschak_uniformBestWorstChoiceProb_pos`,
    `uniformBestWorstChoiceProb_fin4_nonvacuous`: intended-domain non-vacuity on
    `uniformBestWorstChoiceProb` and `Fin 4`.

## Source correspondence

Anchored to the compiled source of `arXiv:2408.08165v2` (Section 2 & Subsection 2.1, lines
387–533 of `Colonius_Technical_Note_on_BestWorstRUM_Rev_10-09-2024.tex`):

- Section 2, Definition 8 (Eq. (5), lines 389–395):
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.fixedPairWeight`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.fixedPairWeight_eq_of_mem_outer`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.sum_outerBestWorstRankingSet_fixedPairWeight`.
- Subsection 2.1, Equations (7)–(11) (lines 475–503):
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.sum_blockMarschak_four_alternatives_eq_one`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.sum_fixedPairWeight_four_alternatives_eq_one`.
- Subsection 2.1, Proposition 10 (lines 441–532):
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.fixedPairMeasure`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.fixedPairMeasure_real_univ`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.fixedPairMeasure_real_bestWorstRankingSet`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.fixedPair_prop_four_alternatives`.
- Sharp all-pairs uniform-cell characterization and `Fin 4` counterexamples/witnesses:
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.IsUniformCellConsistent`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.exists_uniform_cell_measure_iff`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.uniform_cell_measure_represents_all_pairs`,
  `Papers.arxiv_2408_08165.exists_fixedPairWeight_negBMChoiceProb_lt_zero`,
  `Papers.arxiv_2408_08165.fixedPairMeasure_deterministicFin4_ne_other_pair`,
  `Papers.arxiv_2408_08165.not_isUniformCellConsistent_deterministicFin4ChoiceProb`,
  `Papers.arxiv_2408_08165.uniformBestWorstChoiceProb_fin4_nonvacuous`.
-/

@[expose] public section

namespace Papers.arxiv_2408_08165

namespace BestWorstChoiceProb

/-! ### Fixed-pair uniform cell weights -/

section FixedPairWeight

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Fixed-pair uniform cell weight on `Ranking A` associated with `bw : BestWorstChoiceProb A`
and alternatives `i, j : A`. Letting `B` be the set of alternatives ranked strictly outside the
interval between `i` and `j`, this assigns
`bw.blockMarschak i j B / (outerBestWorstRankingSet B i j).card` when `π j < π i`, the swapped
ratio when `π i < π j`, and `0` otherwise. -/
noncomputable def fixedPairWeight (bw : BestWorstChoiceProb A) (i j : A) (π : Ranking A) : ℝ :=
  let B := Finset.univ.filter (fun x ↦ max (π i) (π j) < π x ∨ π x < min (π i) (π j))
  if π j < π i then bw.blockMarschak i j B / (outerBestWorstRankingSet B i j).card
  else if π i < π j then bw.blockMarschak j i B / (outerBestWorstRankingSet B j i).card
  else 0

/-- Unfolding identity for `BestWorstChoiceProb.fixedPairWeight`. -/
theorem fixedPairWeight_def (bw : BestWorstChoiceProb A) (i j : A) (π : Ranking A) :
    bw.fixedPairWeight i j π =
      let B := Finset.univ.filter (fun x ↦ max (π i) (π j) < π x ∨ π x < min (π i) (π j))
      if π j < π i then bw.blockMarschak i j B / (outerBestWorstRankingSet B i j).card
      else if π i < π j then bw.blockMarschak j i B / (outerBestWorstRankingSet B j i).card
      else 0 :=
  rfl

/-- Evaluation of `fixedPairWeight` on an outer best-worst cell `outerBestWorstRankingSet B i j`
for distinct `i ≠ j` and `B ∈ (Finset.univ \ {i, j}).powerset`. -/
theorem fixedPairWeight_eq_of_mem_outer (bw : BestWorstChoiceProb A) {i j : A} (hij : i ≠ j)
    {B : Finset A} (hB : B ∈ (Finset.univ \ {i, j}).powerset) {π : Ranking A}
    (hπ : π ∈ outerBestWorstRankingSet B i j) :
    bw.fixedPairWeight i j π =
      bw.blockMarschak i j B / (outerBestWorstRankingSet B i j).card := by
  have hcell := (mem_outerBestWorstRankingSet_pair_iff hij π B false).mp ⟨hB, hπ⟩
  have hlt : π j < π i := (mem_outerBestWorstRankingSet.mp hπ).2.2.1
  rw [fixedPairWeight_def, ← hcell.1]
  exact ite_eq_left hlt

/-- Evaluation of `fixedPairWeight` on the swapped outer best-worst cell
`outerBestWorstRankingSet B j i` for distinct `i ≠ j` and `B ∈ (Finset.univ \ {i, j}).powerset`. -/
theorem fixedPairWeight_eq_of_mem_outer_swap (bw : BestWorstChoiceProb A) {i j : A} (hij : i ≠ j)
    {B : Finset A} (hB : B ∈ (Finset.univ \ {i, j}).powerset) {π : Ranking A}
    (hπ : π ∈ outerBestWorstRankingSet B j i) :
    bw.fixedPairWeight i j π =
      bw.blockMarschak j i B / (outerBestWorstRankingSet B j i).card := by
  have hcell := (mem_outerBestWorstRankingSet_pair_iff hij π B true).mp ⟨hB, hπ⟩
  have hlt : π i < π j := (mem_outerBestWorstRankingSet.mp hπ).2.2.1
  rw [fixedPairWeight_def, ← hcell.1, ite_eq_right (lt_asymm hlt), ite_eq_left hlt]

/-- Symmetry of `fixedPairWeight` under swapping the fixed pair `(i, j)`. -/
theorem fixedPairWeight_swap (bw : BestWorstChoiceProb A) (i j : A) (π : Ranking A) :
    bw.fixedPairWeight j i π = bw.fixedPairWeight i j π := by
  have hB :
      Finset.univ.filter (fun x ↦ max (π j) (π i) < π x ∨ π x < min (π j) (π i)) =
        Finset.univ.filter (fun x ↦ max (π i) (π j) < π x ∨ π x < min (π i) (π j)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, max_comm, min_comm]
  rw [fixedPairWeight_def, fixedPairWeight_def, hB]
  rcases lt_trichotomy (π i) (π j) with hij | heq | hji
  · rw [ite_eq_left hij, ite_eq_right (lt_asymm hij), ite_eq_left hij]
  · rw [heq, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _),
      ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
  · rw [ite_eq_right (lt_asymm hji), ite_eq_left hji, ite_eq_left hji]

private lemma mem_sdiff_pair_of_mem_powerset {B : Finset A} {i j : A}
    (hB : B ∈ (Finset.univ \ {i, j}).powerset) :
    i ∈ Finset.univ \ B ∧ j ∈ Finset.univ \ B := by
  have hsub := Finset.mem_powerset.mp hB
  refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hi ↦ ?_⟩,
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hj ↦ ?_⟩⟩
  · exact (Finset.mem_sdiff.mp (hsub hi)).2 (by simp)
  · exact (Finset.mem_sdiff.mp (hsub hj)).2 (by simp)

/-- Summing `bw.fixedPairWeight i j` over `outerBestWorstRankingSet B i j` recovers the
Block–Marschak polynomial `bw.blockMarschak i j B`. -/
theorem sum_outerBestWorstRankingSet_fixedPairWeight (bw : BestWorstChoiceProb A)
    {i j : A} (hij : i ≠ j) {B : Finset A} (hB : B ∈ (Finset.univ \ {i, j}).powerset) :
    ∑ π ∈ outerBestWorstRankingSet B i j, bw.fixedPairWeight i j π = bw.blockMarschak i j B := by
  have ⟨hi, hj⟩ := mem_sdiff_pair_of_mem_powerset hB
  have hpos : 0 < (outerBestWorstRankingSet B i j).card :=
    card_outerBestWorstRankingSet_pos hi hj hij
  have hne : ((outerBestWorstRankingSet B i j).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hpos.ne'
  have hcongr :
      (∑ π ∈ outerBestWorstRankingSet B i j, bw.fixedPairWeight i j π) =
        ∑ _π ∈ outerBestWorstRankingSet B i j,
          bw.blockMarschak i j B / (outerBestWorstRankingSet B i j).card :=
    Finset.sum_congr rfl fun π hπ ↦ bw.fixedPairWeight_eq_of_mem_outer hij hB hπ
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hne]

/-- Nonnegativity of `bw.fixedPairWeight i j` at every ranking when all fixed-pair Block–Marschak
polynomials `bw.blockMarschak i j B` and `bw.blockMarschak j i B` (`B ⊆ A \ {i, j}`) are
nonnegative. -/
theorem fixedPairWeight_nonneg (bw : BestWorstChoiceProb A) {i j : A} (hij : i ≠ j)
    (hK : ∀ B ∈ (Finset.univ \ {i, j}).powerset,
      0 ≤ bw.blockMarschak i j B ∧ 0 ≤ bw.blockMarschak j i B)
    (π : Ranking A) :
    0 ≤ bw.fixedPairWeight i j π := by
  obtain ⟨⟨B, swap⟩, ⟨hB, hπ⟩, _⟩ := existsUnique_outerBestWorstRankingSet_pair hij π
  cases swap
  · rw [bw.fixedPairWeight_eq_of_mem_outer hij hB hπ]
    exact div_nonneg (hK B hB).1 (Nat.cast_nonneg _)
  · rw [bw.fixedPairWeight_eq_of_mem_outer_swap hij hB hπ]
    exact div_nonneg (hK B hB).2 (Nat.cast_nonneg _)

end FixedPairWeight

/-! ### Signed four-alternative cancellation, total sums, and fixed-pair measure -/

section FixedPairMeasure

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Explicit four-alternative cancellation identity for fixed-pair Block–Marschak polynomials over
`{∅, {k}, {l}, {k, l}}` when `A = {i, j, k, l}` with pairwise distinct elements. -/
theorem sum_blockMarschak_four_alternatives_eq_one (bw : BestWorstChoiceProb A)
    {i j k l : A} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (huniv : Finset.univ = ({i, j, k, l} : Finset A)) :
    (bw.blockMarschak i j ∅ + bw.blockMarschak j i ∅) +
      (bw.blockMarschak i j {k} + bw.blockMarschak j i {k}) +
      (bw.blockMarschak i j {l} + bw.blockMarschak j i {l}) +
      (bw.blockMarschak i j {k, l} + bw.blockMarschak j i {k, l}) = 1 := by
  have hsdiff : Finset.univ \ ({k, l} : Finset A) = {i, j} := by
    ext x
    rw [Finset.mem_sdiff, huniv]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr rfl) hnot
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, fun h ↦ by rcases h with rfl | rfl <;> contradiction⟩
      · exact ⟨Or.inr (Or.inl rfl), fun h ↦ by rcases h with rfl | rfl <;> contradiction⟩
  rw [bw.blockMarschak_empty i j, bw.blockMarschak_empty j i,
    bw.blockMarschak_singleton i j k, bw.blockMarschak_singleton j i k,
    bw.blockMarschak_singleton i j l, bw.blockMarschak_singleton j i l,
    bw.blockMarschak_pair i j hkl, bw.blockMarschak_pair j i hkl, hsdiff]
  have hcancel :
      (bw Finset.univ i j + bw Finset.univ j i) +
        (bw (Finset.univ \ {k}) i j - bw Finset.univ i j +
          (bw (Finset.univ \ {k}) j i - bw Finset.univ j i)) +
        (bw (Finset.univ \ {l}) i j - bw Finset.univ i j +
          (bw (Finset.univ \ {l}) j i - bw Finset.univ j i)) +
        (bw {i, j} i j - (bw (Finset.univ \ {k}) i j + bw (Finset.univ \ {l}) i j) +
          bw Finset.univ i j +
          (bw {i, j} j i - (bw (Finset.univ \ {k}) j i + bw (Finset.univ \ {l}) j i) +
            bw Finset.univ j i)) =
        bw {i, j} i j + bw {i, j} j i := by
    ring
  rw [hcancel, bw.apply_pair_add_swap_eq_one hij]

/-- Unconditional unit-sum identity for `bw.fixedPairWeight i j` over all rankings of any finite
type `A` (`i ≠ j`). -/
theorem sum_fixedPairWeight_eq_one (bw : BestWorstChoiceProb A) {i j : A} (hij : i ≠ j) :
    ∑ π : Ranking A, bw.fixedPairWeight i j π = 1 := by
  have hbi :
      (∑ π : Ranking A, bw.fixedPairWeight i j π) =
        ∑ B ∈ (Finset.univ \ {i, j}).powerset,
          ∑ π ∈ outerBestWorstRankingSet B i j ∪ outerBestWorstRankingSet B j i,
            bw.fixedPairWeight i j π := by
    calc
      (∑ π : Ranking A, bw.fixedPairWeight i j π) =
          ∑ π ∈ (Finset.univ : Finset (Ranking A)), bw.fixedPairWeight i j π := rfl
      _ = ∑ B ∈ (Finset.univ \ {i, j}).powerset,
            ∑ π ∈ outerBestWorstRankingSet B i j ∪ outerBestWorstRankingSet B j i,
              bw.fixedPairWeight i j π := by
        rw [univ_eq_biUnion_outerBestWorstRankingSet hij,
          Finset.sum_biUnion (pairwiseDisjoint_outerBestWorstRankingSet_union_swap i j)]
  rw [hbi]
  have hterm :
      (∑ B ∈ (Finset.univ \ {i, j}).powerset,
          ∑ π ∈ outerBestWorstRankingSet B i j ∪ outerBestWorstRankingSet B j i,
            bw.fixedPairWeight i j π) =
        ∑ B ∈ (Finset.univ \ {i, j}).powerset,
          (bw.blockMarschak i j B + bw.blockMarschak j i B) := by
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [Finset.sum_union (disjoint_outerBestWorstRankingSet_swap B i j),
      bw.sum_outerBestWorstRankingSet_fixedPairWeight hij hB]
    have hB' : B ∈ (Finset.univ \ {j, i}).powerset := by
      rwa [Finset.pair_comm]
    have hswap :
        (∑ π ∈ outerBestWorstRankingSet B j i, bw.fixedPairWeight i j π) =
          ∑ π ∈ outerBestWorstRankingSet B j i, bw.fixedPairWeight j i π :=
      Finset.sum_congr rfl fun π _ ↦ (bw.fixedPairWeight_swap i j π).symm
    rw [hswap, bw.sum_outerBestWorstRankingSet_fixedPairWeight hij.symm hB']
  rw [hterm, Finset.sum_add_distrib,
    ← bw.apply_sdiff_eq_sum_blockMarschak (Finset.univ \ {i, j}) i j,
    ← bw.apply_sdiff_eq_sum_blockMarschak (Finset.univ \ {i, j}) j i,
    Finset.sdiff_sdiff_eq_self (Finset.subset_univ {i, j}), bw.apply_pair_add_swap_eq_one hij]

private lemma sum_outerPair_fixedPairWeight (bw : BestWorstChoiceProb A)
    {i j : A} (hij : i ≠ j) {B : Finset A} (hB : B ∈ (Finset.univ \ {i, j}).powerset) :
    ∑ π ∈ outerBestWorstRankingSet B i j ∪ outerBestWorstRankingSet B j i,
        bw.fixedPairWeight i j π =
      bw.blockMarschak i j B + bw.blockMarschak j i B := by
  rw [Finset.sum_union (disjoint_outerBestWorstRankingSet_swap B i j),
    bw.sum_outerBestWorstRankingSet_fixedPairWeight hij hB]
  have hB' : B ∈ (Finset.univ \ {j, i}).powerset := by rwa [Finset.pair_comm]
  have hswap :
      (∑ π ∈ outerBestWorstRankingSet B j i, bw.fixedPairWeight i j π) =
        ∑ π ∈ outerBestWorstRankingSet B j i, bw.fixedPairWeight j i π :=
    Finset.sum_congr rfl fun π _ ↦ (bw.fixedPairWeight_swap i j π).symm
  rw [hswap, bw.sum_outerBestWorstRankingSet_fixedPairWeight hij.symm hB']

/-- Four-alternative proof of the unit-sum identity for `bw.fixedPairWeight i j` via explicit
cancellation over `{∅, {k}, {l}, {k, l}}` when `|A| = 4`. -/
theorem sum_fixedPairWeight_four_alternatives_eq_one (bw : BestWorstChoiceProb A)
    (hcard : Fintype.card A = 4) {i j : A} (hij : i ≠ j) :
    ∑ π : Ranking A, bw.fixedPairWeight i j π = 1 := by
  have hpair_sub : ({i, j} : Finset A) ⊆ Finset.univ := Finset.subset_univ _
  have hrem_card : (Finset.univ \ ({i, j} : Finset A)).card = 2 := by
    rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_univ, hcard, Finset.card_pair hij]
  obtain ⟨k, l, hkl, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
  have hk_sdiff : k ∈ Finset.univ \ ({i, j} : Finset A) := hrem_eq ▸ by simp
  have hl_sdiff : l ∈ Finset.univ \ ({i, j} : Finset A) := hrem_eq ▸ by simp
  have hik : i ≠ k := fun h ↦ (Finset.mem_sdiff.mp hk_sdiff).2 (by simp [h])
  have hil : i ≠ l := fun h ↦ (Finset.mem_sdiff.mp hl_sdiff).2 (by simp [h])
  have hjk : j ≠ k := fun h ↦ (Finset.mem_sdiff.mp hk_sdiff).2 (by simp [h])
  have hjl : j ≠ l := fun h ↦ (Finset.mem_sdiff.mp hl_sdiff).2 (by simp [h])
  have huniv : Finset.univ = ({i, j, k, l} : Finset A) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases hxij : x ∈ ({i, j} : Finset A)
    · rcases Finset.mem_insert.mp hxij with rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Finset.mem_singleton.mp hx'))
    · have hxs : x ∈ ({k, l} : Finset A) :=
        hrem_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxij⟩
      rcases Finset.mem_insert.mp hxs with rfl | hx'
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hx')))
  have hbi :
      (∑ π : Ranking A, bw.fixedPairWeight i j π) =
        ∑ B ∈ ({k, l} : Finset A).powerset,
          (bw.blockMarschak i j B + bw.blockMarschak j i B) := by
    calc
      (∑ π : Ranking A, bw.fixedPairWeight i j π) =
          ∑ π ∈ (Finset.univ : Finset (Ranking A)), bw.fixedPairWeight i j π := rfl
      _ = ∑ B ∈ (Finset.univ \ {i, j}).powerset,
            ∑ π ∈ outerBestWorstRankingSet B i j ∪ outerBestWorstRankingSet B j i,
              bw.fixedPairWeight i j π := by
        rw [univ_eq_biUnion_outerBestWorstRankingSet hij,
          Finset.sum_biUnion (pairwiseDisjoint_outerBestWorstRankingSet_union_swap i j)]
      _ = ∑ B ∈ (Finset.univ \ {i, j}).powerset,
            (bw.blockMarschak i j B + bw.blockMarschak j i B) :=
        Finset.sum_congr rfl fun B hB ↦ sum_outerPair_fixedPairWeight bw hij hB
      _ = ∑ B ∈ ({k, l} : Finset A).powerset,
            (bw.blockMarschak i j B + bw.blockMarschak j i B) := by rw [hrem_eq]
  rw [hbi]
  have hk_not : k ∉ ({l} : Finset A) := by simp [hkl]
  have hl_not : l ∉ (∅ : Finset A) := Finset.notMem_empty l
  have hrew : ({l} : Finset A).powerset = (insert l (∅ : Finset A)).powerset := rfl
  rw [Finset.sum_powerset_insert hk_not, hrew, Finset.sum_powerset_insert hl_not,
    Finset.sum_powerset_insert hl_not, Finset.powerset_empty]
  simp only [Finset.sum_singleton, Finset.insert_empty]
  have hadd :
      (bw.blockMarschak i j ∅ + bw.blockMarschak j i ∅) +
          (bw.blockMarschak i j {l} + bw.blockMarschak j i {l}) +
          ((bw.blockMarschak i j {k} + bw.blockMarschak j i {k}) +
            (bw.blockMarschak i j {k, l} + bw.blockMarschak j i {k, l})) =
        (bw.blockMarschak i j ∅ + bw.blockMarschak j i ∅) +
          (bw.blockMarschak i j {k} + bw.blockMarschak j i {k}) +
          (bw.blockMarschak i j {l} + bw.blockMarschak j i {l}) +
          (bw.blockMarschak i j {k, l} + bw.blockMarschak j i {k, l}) := by
    ring
  rw [hadd]
  exact bw.sum_blockMarschak_four_alternatives_eq_one hij hik hil hjk hjl hkl huniv

private lemma mem_powerset_sdiff_pair_of_mem_sdiff {D C : Finset A} {i j : A}
    (hi : i ∈ D) (hj : j ∈ D) (hC : C ∈ (Finset.univ \ D).powerset) :
    C ∈ (Finset.univ \ {i, j}).powerset := by
  rw [Finset.mem_powerset] at hC ⊢
  intro x hx
  have hxnot : x ∉ D := (Finset.mem_sdiff.mp (hC hx)).2
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro (rfl | rfl)
  · exact hxnot hi
  · exact hxnot hj

/-- Unconditional signed recovery of `bw D i j` as the sum of `bw.fixedPairWeight i j` over
`bestWorstRankingSet D i j` for every subset `D` containing `i` and `j` (`i ≠ j`). -/
theorem sum_bestWorstRankingSet_fixedPairWeight (bw : BestWorstChoiceProb A)
    (D : Finset A) {i j : A} (hi : i ∈ D) (hj : j ∈ D) (hij : i ≠ j) :
    ∑ π ∈ bestWorstRankingSet D i j, bw.fixedPairWeight i j π = bw D i j := by
  have hiB : i ∈ Finset.univ \ (Finset.univ \ D) := by
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ D)]
    exact hi
  have hjB : j ∈ Finset.univ \ (Finset.univ \ D) := by
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ D)]
    exact hj
  have hD : D = Finset.univ \ (Finset.univ \ D) :=
    (Finset.sdiff_sdiff_eq_self (Finset.subset_univ D)).symm
  calc
    (∑ π ∈ bestWorstRankingSet D i j, bw.fixedPairWeight i j π) =
        ∑ π ∈ bestWorstRankingSet (Finset.univ \ (Finset.univ \ D)) i j,
          bw.fixedPairWeight i j π := by rw [← hD]
    _ = ∑ C ∈ (Finset.univ \ D).powerset,
          ∑ π ∈ outerBestWorstRankingSet C i j, bw.fixedPairWeight i j π := by
        rw [bestWorstRankingSet_sdiff_eq_biUnion_outerBestWorstRankingSet hiB hjB hij,
          Finset.sum_biUnion (pairwiseDisjoint_outerBestWorstRankingSet (Finset.univ \ D) i j)]
    _ = ∑ C ∈ (Finset.univ \ D).powerset, bw.blockMarschak i j C := by
        refine Finset.sum_congr rfl fun C hC ↦ ?_
        exact bw.sum_outerBestWorstRankingSet_fixedPairWeight hij
          (mem_powerset_sdiff_pair_of_mem_sdiff hi hj hC)
    _ = bw D i j := (bw.apply_eq_sum_blockMarschak_sdiff D i j).symm

/-- Symmetric recovery of `bw D j i` as the sum of `bw.fixedPairWeight i j` over
`bestWorstRankingSet D j i` for every subset `D` containing `i` and `j` (`i ≠ j`). -/
theorem sum_bestWorstRankingSet_fixedPairWeight_swap (bw : BestWorstChoiceProb A)
    (D : Finset A) {i j : A} (hi : i ∈ D) (hj : j ∈ D) (hij : i ≠ j) :
    ∑ π ∈ bestWorstRankingSet D j i, bw.fixedPairWeight i j π = bw D j i := by
  have hswap :
      (∑ π ∈ bestWorstRankingSet D j i, bw.fixedPairWeight i j π) =
        ∑ π ∈ bestWorstRankingSet D j i, bw.fixedPairWeight j i π :=
    Finset.sum_congr rfl fun π _ ↦ (bw.fixedPairWeight_swap i j π).symm
  rw [hswap]
  exact bw.sum_bestWorstRankingSet_fixedPairWeight D hj hi hij.symm

/-- Genuine `MeasureTheory.Measure (Ranking A)` constructed from the fixed-pair uniform cell
weights `bw.fixedPairWeight i j` whenever the fixed-pair Block–Marschak polynomials
`bw.blockMarschak i j B` and `bw.blockMarschak j i B` are nonnegative on
`(Finset.univ \ {i, j}).powerset`. -/
noncomputable def fixedPairMeasure (bw : BestWorstChoiceProb A) {i j : A} (hij : i ≠ j)
    (hK : ∀ B ∈ (Finset.univ \ {i, j}).powerset,
      0 ≤ bw.blockMarschak i j B ∧ 0 ≤ bw.blockMarschak j i B) :
    MeasureTheory.Measure (Ranking A) :=
  (PMF.ofFintype (fun π ↦ ENNReal.ofReal (bw.fixedPairWeight i j π))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun π _ ↦ bw.fixedPairWeight_nonneg hij hK π,
        bw.sum_fixedPairWeight_eq_one hij, ENNReal.ofReal_one])).toMeasure

/-- `bw.fixedPairMeasure hij hK` is a probability measure on `Ranking A`. -/
instance isProbabilityMeasure_fixedPairMeasure (bw : BestWorstChoiceProb A) {i j : A}
    (hij : i ≠ j)
    (hK : ∀ B ∈ (Finset.univ \ {i, j}).powerset,
      0 ≤ bw.blockMarschak i j B ∧ 0 ≤ bw.blockMarschak j i B) :
    MeasureTheory.IsProbabilityMeasure (bw.fixedPairMeasure hij hK) := by
  dsimp only [fixedPairMeasure]
  infer_instance

/-- Real singleton mass of `bw.fixedPairMeasure hij hK` at a ranking `π` equals
`bw.fixedPairWeight i j π`. -/
@[simp]
theorem fixedPairMeasure_real_singleton (bw : BestWorstChoiceProb A) {i j : A} (hij : i ≠ j)
    (hK : ∀ B ∈ (Finset.univ \ {i, j}).powerset,
      0 ≤ bw.blockMarschak i j B ∧ 0 ≤ bw.blockMarschak j i B)
    (π : Ranking A) :
    (bw.fixedPairMeasure hij hK).real {π} = bw.fixedPairWeight i j π := by
  dsimp only [fixedPairMeasure]
  rw [MeasureTheory.measureReal_def,
    PMF.toMeasure_apply_singleton _ π (measurableSet_singleton π), PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (bw.fixedPairWeight_nonneg hij hK π)]

/-- The total real measure of `Set.univ` under `bw.fixedPairMeasure hij hK` equals `1`. -/
theorem fixedPairMeasure_real_univ (bw : BestWorstChoiceProb A) {i j : A} (hij : i ≠ j)
    (hK : ∀ B ∈ (Finset.univ \ {i, j}).powerset,
      0 ≤ bw.blockMarschak i j B ∧ 0 ≤ bw.blockMarschak j i B) :
    (bw.fixedPairMeasure hij hK).real Set.univ = 1 :=
  MeasureTheory.probReal_univ

/-- The total `ℝ≥0∞` measure of `Set.univ` under `bw.fixedPairMeasure hij hK` equals `1`. -/
theorem fixedPairMeasure_univ (bw : BestWorstChoiceProb A) {i j : A} (hij : i ≠ j)
    (hK : ∀ B ∈ (Finset.univ \ {i, j}).powerset,
      0 ≤ bw.blockMarschak i j B ∧ 0 ≤ bw.blockMarschak j i B) :
    bw.fixedPairMeasure hij hK Set.univ = 1 :=
  MeasureTheory.measure_univ

/-- For every subset `D : Finset A` containing both `i` and `j` (`i ≠ j`),
`bw.fixedPairMeasure hij hK` represents both `bw D i j` and `bw D j i` on
`bestWorstRankingSet D i j` and `bestWorstRankingSet D j i`. -/
theorem fixedPairMeasure_real_bestWorstRankingSet (bw : BestWorstChoiceProb A) {i j : A}
    (hij : i ≠ j)
    (hK : ∀ B ∈ (Finset.univ \ {i, j}).powerset,
      0 ≤ bw.blockMarschak i j B ∧ 0 ≤ bw.blockMarschak j i B)
    {D : Finset A} (hi : i ∈ D) (hj : j ∈ D) :
    bw D i j = (bw.fixedPairMeasure hij hK).real (bestWorstRankingSet D i j : Set (Ranking A)) ∧
      bw D j i =
        (bw.fixedPairMeasure hij hK).real (bestWorstRankingSet D j i : Set (Ranking A)) := by
  rw [← MeasureTheory.sum_measureReal_singleton, ← MeasureTheory.sum_measureReal_singleton]
  simp_rw [bw.fixedPairMeasure_real_singleton hij hK]
  exact ⟨(bw.sum_bestWorstRankingSet_fixedPairWeight D hi hj hij).symm,
    (bw.sum_bestWorstRankingSet_fixedPairWeight_swap D hi hj hij).symm⟩

private lemma sum_bestWorstRankingSet_sdiff_fixedPairWeight_of_card_le_two
    (bw : BestWorstChoiceProb A) {i j : A} (hij : i ≠ j) {B : Finset A} (hBle : B.card ≤ 2)
    (hi : i ∈ Finset.univ \ B) (hj : j ∈ Finset.univ \ B) :
    ∑ π ∈ bestWorstRankingSet (Finset.univ \ B) i j, bw.fixedPairWeight i j π =
      bw (Finset.univ \ B) i j := by
  have hi_mem : i ∈ Finset.univ \ B := hi
  have hj_mem : j ∈ Finset.univ \ B := hj
  have sum_outer_part :
      (∑ π ∈ bestWorstRankingSet (Finset.univ \ B) i j, bw.fixedPairWeight i j π) =
        ∑ C ∈ B.powerset, bw.blockMarschak i j C := by
    rw [bestWorstRankingSet_sdiff_eq_biUnion_outerBestWorstRankingSet hi_mem hj_mem hij,
      Finset.sum_biUnion (pairwiseDisjoint_outerBestWorstRankingSet B i j)]
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    have hCB := Finset.mem_powerset.mp hC
    have hC_pair : C ∈ (Finset.univ \ {i, j}).powerset := by
      rw [Finset.mem_powerset]
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact (Finset.mem_sdiff.mp hi).2 (hCB hx)
      · exact (Finset.mem_sdiff.mp hj).2 (hCB hx)
    exact bw.sum_outerBestWorstRankingSet_fixedPairWeight hij hC_pair
  rw [sum_outer_part]
  have hcases : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · obtain rfl := Finset.card_eq_zero.mp h0
    rw [Finset.powerset_empty, Finset.sum_singleton, bw.blockMarschak_empty i j, Finset.sdiff_empty]
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp h1
    have hc : c ∉ (∅ : Finset A) := Finset.notMem_empty c
    have hrew : ({c} : Finset A).powerset = (insert c (∅ : Finset A)).powerset := rfl
    rw [hrew, Finset.sum_powerset_insert hc, Finset.powerset_empty]
    simp only [Finset.sum_singleton, Finset.insert_empty]
    rw [bw.blockMarschak_empty i j, bw.blockMarschak_singleton i j c]
    ring
  · obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp h2
    have hc : c ∉ ({d} : Finset A) := by simp [hcd]
    have hd : d ∉ (∅ : Finset A) := Finset.notMem_empty d
    have hrew : ({d} : Finset A).powerset = (insert d (∅ : Finset A)).powerset := rfl
    rw [Finset.sum_powerset_insert hc, hrew, Finset.sum_powerset_insert hd,
      Finset.sum_powerset_insert hd, Finset.powerset_empty]
    simp only [Finset.sum_singleton, Finset.insert_empty]
    rw [bw.blockMarschak_empty i j, bw.blockMarschak_singleton i j c,
      bw.blockMarschak_singleton i j d, bw.blockMarschak_pair i j hcd]
    ring

/-- Explicit four-alternative specialization of the fixed-pair construction: for `|A| = 4`, distinct
`i ≠ j`, nonnegative fixed-pair Block–Marschak polynomials, and `B ∈ subsetsLe A 2` with
`i, j ∈ Finset.univ \ B`, `bw.fixedPairMeasure hij hK` assigns total mass `1` to `Set.univ` and
recovers `bw (Finset.univ \ B) i j` and `bw (Finset.univ \ B) j i`. -/
theorem fixedPair_prop_four_alternatives (bw : BestWorstChoiceProb A)
    (hcard : Fintype.card A = 4) {i j : A} (hij : i ≠ j)
    (hK : ∀ C ∈ (Finset.univ \ {i, j}).powerset,
      0 ≤ bw.blockMarschak i j C ∧ 0 ≤ bw.blockMarschak j i C)
    {B : Finset A} (hB : B ∈ subsetsLe A 2)
    (hi : i ∈ Finset.univ \ B) (hj : j ∈ Finset.univ \ B) :
    (bw.fixedPairMeasure hij hK).real Set.univ = 1 ∧
      bw (Finset.univ \ B) i j =
        (bw.fixedPairMeasure hij hK).real
          (bestWorstRankingSet (Finset.univ \ B) i j : Set (Ranking A)) ∧
      bw (Finset.univ \ B) j i =
        (bw.fixedPairMeasure hij hK).real
          (bestWorstRankingSet (Finset.univ \ B) j i : Set (Ranking A)) := by
  have hBle : B.card ≤ 2 := mem_subsetsLe.mp hB
  have h_univ : (bw.fixedPairMeasure hij hK).real Set.univ = 1 := by
    rw [← Finset.coe_univ, ← MeasureTheory.sum_measureReal_singleton]
    simp_rw [bw.fixedPairMeasure_real_singleton hij hK]
    exact bw.sum_fixedPairWeight_four_alternatives_eq_one hcard hij
  have h_ij :
      bw (Finset.univ \ B) i j =
        (bw.fixedPairMeasure hij hK).real
          (bestWorstRankingSet (Finset.univ \ B) i j : Set (Ranking A)) := by
    rw [← MeasureTheory.sum_measureReal_singleton]
    simp_rw [bw.fixedPairMeasure_real_singleton hij hK]
    exact (sum_bestWorstRankingSet_sdiff_fixedPairWeight_of_card_le_two bw hij hBle hi hj).symm
  have h_ji :
      bw (Finset.univ \ B) j i =
        (bw.fixedPairMeasure hij hK).real
          (bestWorstRankingSet (Finset.univ \ B) j i : Set (Ranking A)) := by
    rw [← MeasureTheory.sum_measureReal_singleton]
    simp_rw [bw.fixedPairMeasure_real_singleton hij hK]
    have hswap :
        (∑ π ∈ bestWorstRankingSet (Finset.univ \ B) j i, bw.fixedPairWeight i j π) =
          ∑ π ∈ bestWorstRankingSet (Finset.univ \ B) j i, bw.fixedPairWeight j i π :=
      Finset.sum_congr rfl fun π _ ↦ (bw.fixedPairWeight_swap i j π).symm
    rw [hswap]
    exact (sum_bestWorstRankingSet_sdiff_fixedPairWeight_of_card_le_two bw hij.symm hBle hj hi).symm
  exact ⟨h_univ, h_ij, h_ji⟩

end FixedPairMeasure

/-! ### Sharp all-pairs uniform-cell consistency and representation -/

section UniformCellConsistent

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Cross-pair consistency condition requiring that whenever a ranking `π` belongs to two outer
best-worst cells `outerBestWorstRankingSet B₁ a₁ b₁` and `outerBestWorstRankingSet B₂ a₂ b₂`,
the corresponding uniform cell ratios agree. -/
def IsUniformCellConsistent (bw : BestWorstChoiceProb A) : Prop :=
  ∀ (B₁ : Finset A) (a₁ : A), a₁ ∈ Finset.univ \ B₁ → ∀ (b₁ : A), b₁ ∈ Finset.univ \ B₁ →
    a₁ ≠ b₁ →
  ∀ (B₂ : Finset A) (a₂ : A), a₂ ∈ Finset.univ \ B₂ → ∀ (b₂ : A), b₂ ∈ Finset.univ \ B₂ →
    a₂ ≠ b₂ →
  ∀ π : Ranking A, π ∈ outerBestWorstRankingSet B₁ a₁ b₁ →
    π ∈ outerBestWorstRankingSet B₂ a₂ b₂ →
    bw.blockMarschak a₁ b₁ B₁ / (outerBestWorstRankingSet B₁ a₁ b₁).card =
      bw.blockMarschak a₂ b₂ B₂ / (outerBestWorstRankingSet B₂ a₂ b₂).card

/-- Unfolding identity for `BestWorstChoiceProb.IsUniformCellConsistent`. -/
theorem isUniformCellConsistent_def (bw : BestWorstChoiceProb A) :
    bw.IsUniformCellConsistent ↔
      ∀ (B₁ : Finset A) (a₁ : A), a₁ ∈ Finset.univ \ B₁ → ∀ (b₁ : A), b₁ ∈ Finset.univ \ B₁ →
        a₁ ≠ b₁ →
      ∀ (B₂ : Finset A) (a₂ : A), a₂ ∈ Finset.univ \ B₂ → ∀ (b₂ : A), b₂ ∈ Finset.univ \ B₂ →
        a₂ ≠ b₂ →
      ∀ π : Ranking A, π ∈ outerBestWorstRankingSet B₁ a₁ b₁ →
        π ∈ outerBestWorstRankingSet B₂ a₂ b₂ →
        bw.blockMarschak a₁ b₁ B₁ / (outerBestWorstRankingSet B₁ a₁ b₁).card =
          bw.blockMarschak a₂ b₂ B₂ / (outerBestWorstRankingSet B₂ a₂ b₂).card :=
  Iff.rfl

/-- Sharp characterization of when uniform outer-cell weights across all subsets and pairs define a
probability measure on `Ranking A`: such a probability measure exists (for `Nontrivial A`) if and
only if all Block–Marschak polynomials are nonnegative and `bw.IsUniformCellConsistent` holds. -/
theorem exists_uniform_cell_measure_iff [Nontrivial A] (bw : BestWorstChoiceProb A) :
    (∃ P : MeasureTheory.Measure (Ranking A),
      MeasureTheory.IsProbabilityMeasure P ∧
      ∀ B : Finset A, ∀ a ∈ Finset.univ \ B, ∀ b ∈ Finset.univ \ B, a ≠ b →
        ∀ π ∈ outerBestWorstRankingSet B a b,
          P.real {π} = bw.blockMarschak a b B / (outerBestWorstRankingSet B a b).card) ↔
      (∀ B : Finset A, ∀ a ∈ Finset.univ \ B, ∀ b ∈ Finset.univ \ B, a ≠ b →
        0 ≤ bw.blockMarschak a b B) ∧ bw.IsUniformCellConsistent := by
  constructor
  · rintro ⟨P, _hP, hcell⟩
    refine ⟨fun B a ha b hb hab ↦ ?_, ?_⟩
    · have hpos : 0 < (outerBestWorstRankingSet B a b).card :=
        card_outerBestWorstRankingSet_pos ha hb hab
      obtain ⟨π, hπ⟩ := Finset.card_pos.mp hpos
      have hnonneg : 0 ≤ bw.blockMarschak a b B / (outerBestWorstRankingSet B a b).card := by
        rw [← hcell B a ha b hb hab π hπ]
        exact MeasureTheory.measureReal_nonneg
      have hcard_pos : (0 : ℝ) < (outerBestWorstRankingSet B a b).card := by
        exact_mod_cast hpos
      exact (div_nonneg_iff.mp hnonneg).elim (fun h ↦ h.1)
        (fun h ↦ absurd h.2 (not_le_of_gt hcard_pos))
    · rw [isUniformCellConsistent_def]
      intro B₁ a₁ ha₁ b₁ hb₁ hab₁ B₂ a₂ ha₂ b₂ hb₂ hab₂ π hπ₁ hπ₂
      rw [← hcell B₁ a₁ ha₁ b₁ hb₁ hab₁ π hπ₁, ← hcell B₂ a₂ ha₂ b₂ hb₂ hab₂ π hπ₂]
  · rintro ⟨hK_all, hcons⟩
    obtain ⟨i, j, hij⟩ := exists_pair_ne A
    have hK :
        ∀ B ∈ (Finset.univ \ {i, j}).powerset,
          0 ≤ bw.blockMarschak i j B ∧ 0 ≤ bw.blockMarschak j i B := by
      intro B hB
      have ⟨hi, hj⟩ := mem_sdiff_pair_of_mem_powerset hB
      exact ⟨hK_all B i hi j hj hij, hK_all B j hj i hi hij.symm⟩
    refine ⟨bw.fixedPairMeasure hij hK, bw.isProbabilityMeasure_fixedPairMeasure hij hK, ?_⟩
    intro B a ha b hb hab π hπ
    rw [bw.fixedPairMeasure_real_singleton hij hK π]
    obtain ⟨⟨B₀, swap⟩, ⟨hB₀, hπ₀⟩, _⟩ := existsUnique_outerBestWorstRankingSet_pair hij π
    have ⟨hi₀, hj₀⟩ := mem_sdiff_pair_of_mem_powerset hB₀
    cases swap
    · rw [bw.fixedPairWeight_eq_of_mem_outer hij hB₀ hπ₀]
      exact (isUniformCellConsistent_def bw).mp hcons B₀ i hi₀ j hj₀ hij B a ha b hb hab π hπ₀ hπ
    · rw [bw.fixedPairWeight_eq_of_mem_outer_swap hij hB₀ hπ₀]
      exact (isUniformCellConsistent_def bw).mp hcons
        B₀ j hj₀ i hi₀ hij.symm B a ha b hb hab π hπ₀ hπ

/-- Any probability measure `P` satisfying the uniform-cell weight condition on every outer cell
represents `bw` across all menus `D ∈ subsetsGe A 2` and all distinct pairs `a, b ∈ D`. -/
theorem uniform_cell_measure_represents_all_pairs (bw : BestWorstChoiceProb A)
    (P : MeasureTheory.Measure (Ranking A)) [MeasureTheory.IsProbabilityMeasure P]
    (hcell : ∀ B : Finset A, ∀ a ∈ Finset.univ \ B, ∀ b ∈ Finset.univ \ B, a ≠ b →
      ∀ π ∈ outerBestWorstRankingSet B a b,
        P.real {π} = bw.blockMarschak a b B / (outerBestWorstRankingSet B a b).card) :
    P.real Set.univ = 1 ∧
      ∀ D ∈ subsetsGe A 2, ∀ a ∈ D, ∀ b ∈ D, a ≠ b →
        bw D a b = P.real (bestWorstRankingSet D a b : Set (Ranking A)) := by
  refine ⟨MeasureTheory.probReal_univ, fun D _hD a ha b hb hab ↦ ?_⟩
  have hD : D = Finset.univ \ (Finset.univ \ D) :=
    (Finset.sdiff_sdiff_eq_self (Finset.subset_univ D)).symm
  have haB : a ∈ Finset.univ \ (Finset.univ \ D) := by rwa [← hD]
  have hbB : b ∈ Finset.univ \ (Finset.univ \ D) := by rwa [← hD]
  rw [← MeasureTheory.sum_measureReal_singleton]
  have hpart :
      (∑ π ∈ bestWorstRankingSet D a b, P.real {π}) =
        ∑ C ∈ (Finset.univ \ D).powerset,
          ∑ π ∈ outerBestWorstRankingSet C a b, P.real {π} := by
    calc
      (∑ π ∈ bestWorstRankingSet D a b, P.real {π}) =
          ∑ π ∈ bestWorstRankingSet (Finset.univ \ (Finset.univ \ D)) a b, P.real {π} := by
        rw [← hD]
      _ = ∑ C ∈ (Finset.univ \ D).powerset,
            ∑ π ∈ outerBestWorstRankingSet C a b, P.real {π} := by
        rw [bestWorstRankingSet_sdiff_eq_biUnion_outerBestWorstRankingSet haB hbB hab,
          Finset.sum_biUnion (pairwiseDisjoint_outerBestWorstRankingSet (Finset.univ \ D) a b)]
  rw [hpart]
  have hsum_cells :
      (∑ C ∈ (Finset.univ \ D).powerset, ∑ π ∈ outerBestWorstRankingSet C a b, P.real {π}) =
        ∑ C ∈ (Finset.univ \ D).powerset, bw.blockMarschak a b C := by
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    have hCsub : C ⊆ Finset.univ \ D := Finset.mem_powerset.mp hC
    have haC : a ∈ Finset.univ \ C :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun h ↦ (Finset.mem_sdiff.mp (hCsub h)).2 ha⟩
    have hbC : b ∈ Finset.univ \ C :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, fun h ↦ (Finset.mem_sdiff.mp (hCsub h)).2 hb⟩
    have hpos : 0 < (outerBestWorstRankingSet C a b).card :=
      card_outerBestWorstRankingSet_pos haC hbC hab
    have hne : ((outerBestWorstRankingSet C a b).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hpos.ne'
    have hcongr :
        (∑ π ∈ outerBestWorstRankingSet C a b, P.real {π}) =
          ∑ _π ∈ outerBestWorstRankingSet C a b,
            bw.blockMarschak a b C / (outerBestWorstRankingSet C a b).card :=
      Finset.sum_congr rfl fun π hπ ↦ hcell C a haC b hbC hab π hπ
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hne]
  rw [hsum_cells, ← bw.apply_eq_sum_blockMarschak_sdiff D a b]

end UniformCellConsistent

end BestWorstChoiceProb

/-! ### Counterexamples and `Fin 4` non-vacuity witnesses -/

section Counterexamples

/-- Without nonnegativity of Block–Marschak polynomials, `BestWorstChoiceProb.fixedPairWeight` can
take strictly negative values, as witnessed on `negBMChoiceProb` at `{2}` and `(0, 1)`. -/
theorem exists_fixedPairWeight_negBMChoiceProb_lt_zero :
    ∃ π ∈ outerBestWorstRankingSet ({2} : Finset (Fin 4)) 0 1,
      negBMChoiceProb.fixedPairWeight 0 1 π < 0 := by
  have ha : (0 : Fin 4) ∈ Finset.univ \ ({2} : Finset (Fin 4)) := by decide
  have hb : (1 : Fin 4) ∈ Finset.univ \ ({2} : Finset (Fin 4)) := by decide
  have hab : (0 : Fin 4) ≠ 1 := by decide
  have hpos : 0 < (outerBestWorstRankingSet ({2} : Finset (Fin 4)) 0 1).card :=
    card_outerBestWorstRankingSet_pos ha hb hab
  obtain ⟨π, hπ⟩ := Finset.card_pos.mp hpos
  refine ⟨π, hπ, ?_⟩
  have hB : ({2} : Finset (Fin 4)) ∈ (Finset.univ \ ({0, 1} : Finset (Fin 4))).powerset := by
    decide
  rw [negBMChoiceProb.fixedPairWeight_eq_of_mem_outer hab hB hπ]
  have hcard_pos : (0 : ℝ) < (outerBestWorstRankingSet ({2} : Finset (Fin 4)) 0 1).card := by
    exact_mod_cast hpos
  exact div_neg_of_neg_of_pos blockMarschak_negBMChoiceProb_lt_zero hcard_pos

/-- The canonical strict ranking `0 < 1 < 2 < 3` on `Fin 4` (with `3` best and `0` worst). -/
def canonicalFin4Ranking : Ranking (Fin 4) :=
  ⟨Equiv.refl (Fin 4)⟩

/-- Unfolding identity for `canonicalFin4Ranking`. -/
theorem canonicalFin4Ranking_def :
    canonicalFin4Ranking = ⟨Equiv.refl (Fin 4)⟩ :=
  rfl

/-- Evaluation of `canonicalFin4Ranking` at any alternative `x : Fin 4`. -/
@[simp, grind =]
theorem canonicalFin4Ranking_apply (x : Fin 4) :
    canonicalFin4Ranking x = x :=
  rfl

/-- Deterministic best-worst choice probability assignment on `Fin 4` induced by the canonical
ranking `canonicalFin4Ranking`. -/
noncomputable def deterministicFin4ChoiceProb : BestWorstChoiceProb (Fin 4) where
  toFun D a b :=
    by
      classical
      exact if 2 ≤ D.card ∧ a ∈ D ∧ b ∈ D ∧ a ≠ b then
        if canonicalFin4Ranking ∈ bestWorstRankingSet D a b then 1 else 0
      else 0
  nonneg' := by
    intro D _hD a _ha b _hb _hab
    split_ifs <;> norm_num
  sum_offDiag_eq_one' := by
    classical
    intro D hD
    have hDne : D.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) hD)
    obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image D canonicalFin4Ranking hDne
    obtain ⟨b₀, hb₀, hmin⟩ := Finset.exists_min_image D canonicalFin4Ranking hDne
    have hab₀ : a₀ ≠ b₀ := by
      intro heq
      subst heq
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hD
      by_cases hxa : x = a₀
      · subst hxa
        exact hxy.symm (canonicalFin4Ranking.injective (le_antisymm (hmax y hy) (hmin y hy)))
      · exact hxa (canonicalFin4Ranking.injective (le_antisymm (hmax x hx) (hmin x hx)))
    have hmem_can : canonicalFin4Ranking ∈ bestWorstRankingSet D a₀ b₀ :=
      mem_bestWorstRankingSet.mpr ⟨ha₀, hb₀, fun c hc ↦ ⟨hmin c hc, hmax c hc⟩⟩
    have hmem_off : (a₀, b₀) ∈ D.offDiag := Finset.mem_offDiag.mpr ⟨ha₀, hb₀, hab₀⟩
    rw [Finset.sum_eq_single (a₀, b₀)]
    · rw [ite_eq_left ⟨hD, ha₀, hb₀, hab₀⟩, ite_eq_left hmem_can]
    · rintro ⟨a, b⟩ hx hne
      rcases Finset.mem_offDiag.mp hx with ⟨ha, hb, hab⟩
      rw [ite_eq_left ⟨hD, ha, hb, hab⟩]
      have hnot : canonicalFin4Ranking ∉ bestWorstRankingSet D a b :=
        Finset.disjoint_right.mp (disjoint_bestWorstRankingSet_of_ne hne) hmem_can
      exact ite_eq_right hnot
    · intro hnot
      exact absurd hmem_off hnot

/-- Unfolding identity for `deterministicFin4ChoiceProb`. -/
theorem deterministicFin4ChoiceProb_def (D : Finset (Fin 4)) (a b : Fin 4) :
    deterministicFin4ChoiceProb D a b =
      by
        classical
        exact if 2 ≤ D.card ∧ a ∈ D ∧ b ∈ D ∧ a ≠ b then
          if canonicalFin4Ranking ∈ bestWorstRankingSet D a b then 1 else 0
        else 0 :=
  rfl

/-- Pointwise evaluation of `deterministicFin4ChoiceProb`. -/
@[simp, grind =]
theorem deterministicFin4ChoiceProb_apply (D : Finset (Fin 4)) (a b : Fin 4) :
    deterministicFin4ChoiceProb D a b =
      by
        classical
        exact if 2 ≤ D.card ∧ a ∈ D ∧ b ∈ D ∧ a ≠ b then
          if canonicalFin4Ranking ∈ bestWorstRankingSet D a b then 1 else 0
        else 0 :=
  rfl

/-- Exact Block–Marschak indicator formula for `deterministicFin4ChoiceProb`: for every
`B : Finset (Fin 4)` and distinct `a, b ∈ Finset.univ \ B`, `blockMarschak a b B` equals `1` if
`canonicalFin4Ranking ∈ outerBestWorstRankingSet B a b` and `0` otherwise. -/
theorem blockMarschak_deterministicFin4ChoiceProb_eq {B : Finset (Fin 4)}
    {a : Fin 4} (ha : a ∈ Finset.univ \ B)
    {b : Fin 4} (hb : b ∈ Finset.univ \ B) (hab : a ≠ b) :
    deterministicFin4ChoiceProb.blockMarschak a b B =
      by
        classical
        exact if canonicalFin4Ranking ∈ outerBestWorstRankingSet B a b then 1 else 0 := by
  classical
  let f : Finset (Fin 4) → ℝ := fun C ↦
    if canonicalFin4Ranking ∈ outerBestWorstRankingSet C a b then 1 else 0
  have hf :
      ∀ C ∈ B.powerset,
        ∑ E ∈ C.powerset, f E = deterministicFin4ChoiceProb (Finset.univ \ C) a b := by
    intro C hC
    have hCB : C ⊆ B := Finset.mem_powerset.mp hC
    have haC : a ∈ Finset.univ \ C :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun h ↦ (Finset.mem_sdiff.mp ha).2 (hCB h)⟩
    have hbC : b ∈ Finset.univ \ C :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, fun h ↦ (Finset.mem_sdiff.mp hb).2 (hCB h)⟩
    have h2 : 2 ≤ (Finset.univ \ C).card := two_le_card_sdiff haC hbC hab
    rw [deterministicFin4ChoiceProb_apply, ite_eq_left ⟨h2, haC, hbC, hab⟩]
    by_cases hmem : canonicalFin4Ranking ∈ bestWorstRankingSet (Finset.univ \ C) a b
    · rw [ite_eq_left hmem]
      have hbi := hmem
      rw [bestWorstRankingSet_sdiff_eq_biUnion_outerBestWorstRankingSet haC hbC hab,
        Finset.mem_biUnion] at hbi
      obtain ⟨E₀, hE₀, hcanE₀⟩ := hbi
      rw [Finset.sum_eq_single E₀]
      · exact ite_eq_left hcanE₀
      · intro E hE hne
        have hdisj : Disjoint (outerBestWorstRankingSet E a b) (outerBestWorstRankingSet E₀ a b) :=
          pairwiseDisjoint_outerBestWorstRankingSet C a b hE hE₀ hne
        exact ite_eq_right (Finset.disjoint_right.mp hdisj hcanE₀)
      · intro hnot
        exact absurd hE₀ hnot
    · rw [ite_eq_right hmem]
      refine Finset.sum_eq_zero fun E hE ↦ ?_
      have hnot : canonicalFin4Ranking ∉ outerBestWorstRankingSet E a b := by
        intro hcanE
        apply hmem
        rw [bestWorstRankingSet_sdiff_eq_biUnion_outerBestWorstRankingSet haC hbC hab,
          Finset.mem_biUnion]
        exact ⟨E, hE, hcanE⟩
      exact ite_eq_right hnot
  exact (deterministicFin4ChoiceProb.eq_blockMarschak_of_forall_sum_powerset_eq
    (U := B) hf (Finset.mem_powerset.mpr (Finset.Subset.refl B))).symm

/-- Every valid Block–Marschak polynomial of `deterministicFin4ChoiceProb` is nonnegative. -/
theorem blockMarschak_deterministicFin4ChoiceProb_nonneg (B : Finset (Fin 4))
    (a : Fin 4) (ha : a ∈ Finset.univ \ B)
    (b : Fin 4) (hb : b ∈ Finset.univ \ B) (hab : a ≠ b) :
    0 ≤ deterministicFin4ChoiceProb.blockMarschak a b B := by
  classical
  rw [blockMarschak_deterministicFin4ChoiceProb_eq ha hb hab]
  split_ifs <;> norm_num

/-- On `deterministicFin4ChoiceProb`, all fixed-pair Block–Marschak polynomials for `(3, 0)` and
`(0, 3)` are nonnegative. -/
theorem deterministicFin4_fixedPair_three_zero_nonneg :
    ∀ B ∈ (Finset.univ \ ({3, 0} : Finset (Fin 4))).powerset,
      0 ≤ deterministicFin4ChoiceProb.blockMarschak 3 0 B ∧
        0 ≤ deterministicFin4ChoiceProb.blockMarschak 0 3 B := by
  intro B hB
  have hsub := Finset.mem_powerset.mp hB
  have h3 : (3 : Fin 4) ∈ Finset.univ \ B :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ 3, fun h ↦ (Finset.mem_sdiff.mp (hsub h)).2 (by simp)⟩
  have h0 : (0 : Fin 4) ∈ Finset.univ \ B :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ 0, fun h ↦ (Finset.mem_sdiff.mp (hsub h)).2 (by simp)⟩
  exact ⟨blockMarschak_deterministicFin4ChoiceProb_nonneg B 3 h3 0 h0 (by decide),
    blockMarschak_deterministicFin4ChoiceProb_nonneg B 0 h0 3 h3 (by decide)⟩

private lemma canonical_mem_outer_empty_three_zero :
    canonicalFin4Ranking ∈ outerBestWorstRankingSet (∅ : Finset (Fin 4)) 3 0 := by
  rw [mem_outerBestWorstRankingSet]
  refine ⟨by decide, by decide, by simp, fun c hc ↦ ?_, fun d hd ↦ ?_⟩
  · have hcases : c = 1 ∨ c = 2 := by
      revert c hc
      decide
    rcases hcases with rfl | rfl <;> simp
  · exact absurd hd (Finset.notMem_empty d)

private lemma canonical_mem_bestWorst_one_two :
    canonicalFin4Ranking ∈ bestWorstRankingSet ({1, 2} : Finset (Fin 4)) 2 1 := by
  rw [mem_bestWorstRankingSet]
  refine ⟨by decide, by decide, fun c hc ↦ ?_⟩
  rcases Finset.mem_insert.mp hc with rfl | hc'
  · simp
  · rw [Finset.mem_singleton.mp hc']
    simp

private lemma canonical_mem_outer_zero_three_two_one :
    canonicalFin4Ranking ∈ outerBestWorstRankingSet ({0, 3} : Finset (Fin 4)) 2 1 := by
  rw [mem_outerBestWorstRankingSet]
  refine ⟨by decide, by decide, by simp, fun c hc ↦ ?_, fun d hd ↦ ?_⟩
  · exfalso
    revert c hc
    decide
  · rcases Finset.mem_insert.mp hd with rfl | hd'
    · exact Or.inr (by simp)
    · rw [Finset.mem_singleton.mp hd']
      exact Or.inl (by simp)

/-- On `deterministicFin4ChoiceProb` with fixed pair `(3, 0)`, the probability measure
`fixedPairMeasure` assigns mass `1 / 2` to `bestWorstRankingSet {1, 2} 2 1`. -/
theorem fixedPairMeasure_deterministicFin4_other_pair_eq :
    (deterministicFin4ChoiceProb.fixedPairMeasure (by decide : (3 : Fin 4) ≠ 0)
        deterministicFin4_fixedPair_three_zero_nonneg).real
      (bestWorstRankingSet ({1, 2} : Finset (Fin 4)) 2 1 : Set (Ranking (Fin 4))) = 1 / 2 := by
  have hij : (3 : Fin 4) ≠ 0 := by decide
  rw [← MeasureTheory.sum_measureReal_singleton]
  simp_rw [deterministicFin4ChoiceProb.fixedPairMeasure_real_singleton hij
    deterministicFin4_fixedPair_three_zero_nonneg]
  have hsingle :
      (∑ π ∈ bestWorstRankingSet ({1, 2} : Finset (Fin 4)) 2 1,
          deterministicFin4ChoiceProb.fixedPairWeight 3 0 π) =
        deterministicFin4ChoiceProb.fixedPairWeight 3 0 canonicalFin4Ranking := by
    rw [Finset.sum_eq_single canonicalFin4Ranking]
    · intro π hπ_bw hne
      obtain ⟨⟨B, swap⟩, ⟨hB, hπ_cell⟩, _⟩ := existsUnique_outerBestWorstRankingSet_pair hij π
      cases swap
      · rw [deterministicFin4ChoiceProb.fixedPairWeight_eq_of_mem_outer hij hB hπ_cell]
        have h3B : (3 : Fin 4) ∈ Finset.univ \ B :=
          (mem_outerBestWorstRankingSet.mp hπ_cell).1
        have h0B : (0 : Fin 4) ∈ Finset.univ \ B :=
          (mem_outerBestWorstRankingSet.mp hπ_cell).2.1
        rw [blockMarschak_deterministicFin4ChoiceProb_eq h3B h0B hij]
        have hnot_can : canonicalFin4Ranking ∉ outerBestWorstRankingSet B 3 0 := by
          intro hcan
          have hB_emp : B = ∅ := by
            have hdisj :
                Disjoint (outerBestWorstRankingSet B 3 0)
                  (outerBestWorstRankingSet (∅ : Finset (Fin 4)) 3 0) →
                  False :=
              fun hd ↦ Finset.disjoint_left.mp hd hcan canonical_mem_outer_empty_three_zero
            by_contra hne_emp
            exact hdisj (disjoint_outerBestWorstRankingSet_of_ne hne_emp 3 0)
          subst hB_emp
          apply hne
          symm
          apply Ranking.eq_of_le_imp_le
          intro x y hxy
          have h03 := mem_outerBestWorstRankingSet.mp hπ_cell
          have h12 := mem_bestWorstRankingSet.mp hπ_bw
          have h01 : π 0 ≤ π 1 := (h03.2.2.2.1 1 (by decide)).1.le
          have h12_le : π 1 ≤ π 2 := (h12.2.2 2 (by decide)).1
          have h23 : π 2 ≤ π 3 := (h03.2.2.2.1 2 (by decide)).2.le
          have hxy' : (x : ℕ) ≤ (y : ℕ) := hxy
          fin_cases x <;> fin_cases y
          all_goals
            first
            | exact le_rfl
            | exact h01
            | exact h12_le
            | exact h23
            | exact h01.trans h12_le
            | exact h12_le.trans h23
            | exact (h01.trans h12_le).trans h23
            | (exfalso; dsimp at hxy'; omega)
        simp [hnot_can]
      · rw [deterministicFin4ChoiceProb.fixedPairWeight_eq_of_mem_outer_swap hij hB hπ_cell]
        have h0B : (0 : Fin 4) ∈ Finset.univ \ B :=
          (mem_outerBestWorstRankingSet.mp hπ_cell).1
        have h3B : (3 : Fin 4) ∈ Finset.univ \ B :=
          (mem_outerBestWorstRankingSet.mp hπ_cell).2.1
        rw [blockMarschak_deterministicFin4ChoiceProb_eq h0B h3B hij.symm]
        have hnot_can : canonicalFin4Ranking ∉ outerBestWorstRankingSet B 0 3 := by
          intro hcan
          have h30 := (mem_outerBestWorstRankingSet.mp hcan).2.2.1
          simp at h30
        simp [hnot_can]
    · intro hnot
      exact absurd canonical_mem_bestWorst_one_two hnot
  rw [hsingle,
    deterministicFin4ChoiceProb.fixedPairWeight_eq_of_mem_outer hij (by decide)
      canonical_mem_outer_empty_three_zero,
    blockMarschak_deterministicFin4ChoiceProb_eq (by decide) (by decide) hij,
    ite_eq_left canonical_mem_outer_empty_three_zero,
    card_outerBestWorstRankingSet (by decide) (by decide) hij]
  norm_num [Nat.factorial]

/-- Under `deterministicFin4ChoiceProb`, the choice probability of `(2, 1)` on `{1, 2}` is `1`. -/
theorem deterministicFin4ChoiceProb_pair_two_one :
    deterministicFin4ChoiceProb ({1, 2} : Finset (Fin 4)) 2 1 = 1 := by
  classical
  have h2 : 2 ≤ ({1, 2} : Finset (Fin 4)).card := by decide
  rw [deterministicFin4ChoiceProb_apply,
    ite_eq_left ⟨h2, by decide, by decide, by decide⟩,
    ite_eq_left canonical_mem_bestWorst_one_two]

/-- Discrepancy witness for `deterministicFin4ChoiceProb`: the fixed-pair probability measure at
`(3, 0)` evaluates `bestWorstRankingSet {1, 2} 2 1` to
`1 / 2 ≠ 1 = deterministicFin4ChoiceProb {1, 2} 2 1`. -/
theorem fixedPairMeasure_deterministicFin4_ne_other_pair :
    (deterministicFin4ChoiceProb.fixedPairMeasure (by decide : (3 : Fin 4) ≠ 0)
        deterministicFin4_fixedPair_three_zero_nonneg).real
      (bestWorstRankingSet ({1, 2} : Finset (Fin 4)) 2 1 : Set (Ranking (Fin 4))) ≠
      deterministicFin4ChoiceProb ({1, 2} : Finset (Fin 4)) 2 1 := by
  rw [fixedPairMeasure_deterministicFin4_other_pair_eq, deterministicFin4ChoiceProb_pair_two_one]
  norm_num

/-- `deterministicFin4ChoiceProb` fails cross-pair uniform-cell consistency, witnessing a
`1 / 2 ≠ 1 / 6` conflict at `canonicalFin4Ranking` on the intersection of
`outerBestWorstRankingSet ∅ 3 0` and `outerBestWorstRankingSet {0, 3} 2 1`. -/
theorem not_isUniformCellConsistent_deterministicFin4ChoiceProb :
    ¬ deterministicFin4ChoiceProb.IsUniformCellConsistent := by
  rw [BestWorstChoiceProb.isUniformCellConsistent_def]
  intro hcons
  have heq :=
    hcons ∅ 3 (by decide) 0 (by decide) (by decide)
      {0, 3} 2 (by decide) 1 (by decide) (by decide)
      canonicalFin4Ranking canonical_mem_outer_empty_three_zero
      canonical_mem_outer_zero_three_two_one
  rw [blockMarschak_deterministicFin4ChoiceProb_eq (by decide) (by decide)
      (by decide : (3 : Fin 4) ≠ 0),
    ite_eq_left canonical_mem_outer_empty_three_zero,
    card_outerBestWorstRankingSet (by decide) (by decide) (by decide : (3 : Fin 4) ≠ 0),
    blockMarschak_deterministicFin4ChoiceProb_eq (by decide) (by decide)
      (by decide : (2 : Fin 4) ≠ 1),
    ite_eq_left canonical_mem_outer_zero_three_two_one,
    card_outerBestWorstRankingSet (by decide) (by decide) (by decide : (2 : Fin 4) ≠ 1)] at heq
  have h1 : (Finset.univ \ (∅ : Finset (Fin 4))).card = 4 := by decide
  have h2 : (Finset.univ \ ({0, 3} : Finset (Fin 4))).card = 2 := by decide
  have h3 : ({0, 3} : Finset (Fin 4)).card = 2 := by decide
  rw [h1, h2, h3, Finset.card_empty] at heq
  norm_num [Nat.factorial] at heq

/-! ### Exact Block–Marschak formula and non-vacuity for the uniform model -/

/-- Exact Block–Marschak formula for `uniformBestWorstChoiceProb A`: for any `B : Finset A` and
distinct `a, b ∈ Finset.univ \ B`, `(uniformBestWorstChoiceProb A).blockMarschak a b B` equals
`(outerBestWorstRankingSet B a b).card / (Fintype.card A).factorial`. -/
theorem blockMarschak_uniformBestWorstChoiceProb {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset A} {a : A} (ha : a ∈ Finset.univ \ B)
    {b : A} (hb : b ∈ Finset.univ \ B) (hab : a ≠ b) :
    (uniformBestWorstChoiceProb A).blockMarschak a b B =
      ((outerBestWorstRankingSet B a b).card : ℝ) / (Fintype.card A).factorial := by
  let f : Finset A → ℝ :=
    fun C ↦ ((outerBestWorstRankingSet C a b).card : ℝ) / (Fintype.card A).factorial
  have hf :
      ∀ C ∈ B.powerset,
        ∑ E ∈ C.powerset, f E = uniformBestWorstChoiceProb A (Finset.univ \ C) a b := by
    intro C hC
    have hCB : C ⊆ B := Finset.mem_powerset.mp hC
    have haC : a ∈ Finset.univ \ C :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun h ↦ (Finset.mem_sdiff.mp ha).2 (hCB h)⟩
    have hbC : b ∈ Finset.univ \ C :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, fun h ↦ (Finset.mem_sdiff.mp hb).2 (hCB h)⟩
    have hsum_card :
        ∑ E ∈ C.powerset, (outerBestWorstRankingSet E a b).card =
          (bestWorstRankingSet (Finset.univ \ C) a b).card := by
      rw [bestWorstRankingSet_sdiff_eq_biUnion_outerBestWorstRankingSet haC hbC hab,
        Finset.card_biUnion (pairwiseDisjoint_outerBestWorstRankingSet C a b)]
    rw [← Finset.sum_div, ← Nat.cast_sum, hsum_card]
    have hmul :
        ((bestWorstRankingSet (Finset.univ \ C) a b).card : ℝ) *
            ((Finset.univ \ C).card * ((Finset.univ \ C).card - 1)) =
          ((Fintype.card A).factorial : ℝ) := by
      have h2 := two_le_card_sdiff haC hbC hab
      have hmul_nat := card_bestWorstRankingSet_mul haC hbC hab
      have hmul_real :
          (((bestWorstRankingSet (Finset.univ \ C) a b).card *
              ((Finset.univ \ C).card * ((Finset.univ \ C).card - 1)) : ℕ) : ℝ) =
            ((Fintype.card A).factorial : ℝ) := by
        exact_mod_cast hmul_nat
      push_cast [Nat.cast_sub (le_trans (by decide : 1 ≤ 2) h2)] at hmul_real
      exact hmul_real
    have h2 : (2 : ℝ) ≤ (Finset.univ \ C).card := by
      exact_mod_cast two_le_card_sdiff haC hbC hab
    have hsub : (0 : ℝ) < (Finset.univ \ C).card - 1 := by linarith
    have hden_ne : ((Finset.univ \ C).card : ℝ) * ((Finset.univ \ C).card - 1) ≠ 0 :=
      mul_ne_zero (by linarith) hsub.ne'
    have hfact_ne : ((Fintype.card A).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [uniformBestWorstChoiceProb_apply, ite_eq_left ⟨haC, hbC, hab⟩]
    rw [div_eq_div_iff hfact_ne hden_ne, one_mul]
    exact hmul
  exact ((uniformBestWorstChoiceProb A).eq_blockMarschak_of_forall_sum_powerset_eq
    (U := B) hf (Finset.mem_powerset.mpr (Finset.Subset.refl B))).symm

/-- `uniformBestWorstChoiceProb A` satisfies `IsUniformCellConsistent` on every finite type `A`. -/
theorem isUniformCellConsistent_uniformBestWorstChoiceProb (A : Type*) [Fintype A] [DecidableEq A] :
    (uniformBestWorstChoiceProb A).IsUniformCellConsistent := by
  rw [BestWorstChoiceProb.isUniformCellConsistent_def]
  intro B₁ a₁ ha₁ b₁ hb₁ hab₁ B₂ a₂ ha₂ b₂ hb₂ hab₂ _π _hπ₁ _hπ₂
  have h1 : ((outerBestWorstRankingSet B₁ a₁ b₁).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_outerBestWorstRankingSet_pos ha₁ hb₁ hab₁).ne'
  have h2 : ((outerBestWorstRankingSet B₂ a₂ b₂).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_outerBestWorstRankingSet_pos ha₂ hb₂ hab₂).ne'
  rw [blockMarschak_uniformBestWorstChoiceProb ha₁ hb₁ hab₁,
    blockMarschak_uniformBestWorstChoiceProb ha₂ hb₂ hab₂,
    div_div_cancel_left₀ h1, div_div_cancel_left₀ h2]

/-- Every valid Block–Marschak polynomial of `uniformBestWorstChoiceProb A` is strictly positive. -/
theorem blockMarschak_uniformBestWorstChoiceProb_pos {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset A} {a : A} (ha : a ∈ Finset.univ \ B)
    {b : A} (hb : b ∈ Finset.univ \ B) (hab : a ≠ b) :
    0 < (uniformBestWorstChoiceProb A).blockMarschak a b B := by
  rw [blockMarschak_uniformBestWorstChoiceProb ha hb hab]
  exact div_pos (by exact_mod_cast card_outerBestWorstRankingSet_pos ha hb hab)
    (by exact_mod_cast Nat.factorial_pos _)

/-- Explicit intended-domain non-vacuity witness on `Fin 4`: `uniformBestWorstChoiceProb (Fin 4)`
has strictly positive Block–Marschak polynomials, satisfies `IsUniformCellConsistent`, and admits a
uniform probability measure `P` on `Ranking (Fin 4)` with `P.real {π} = 1 / 24` representing all
menus `D ∈ subsetsGe (Fin 4) 2` and distinct pairs `a, b ∈ D`. -/
theorem uniformBestWorstChoiceProb_fin4_nonvacuous :
    (∀ B : Finset (Fin 4), ∀ a ∈ Finset.univ \ B, ∀ b ∈ Finset.univ \ B, a ≠ b →
        0 < (uniformBestWorstChoiceProb (Fin 4)).blockMarschak a b B) ∧
      (uniformBestWorstChoiceProb (Fin 4)).IsUniformCellConsistent ∧
      ∃ P : MeasureTheory.Measure (Ranking (Fin 4)),
        MeasureTheory.IsProbabilityMeasure P ∧
        (∀ π : Ranking (Fin 4), P.real {π} = 1 / 24) ∧
        (∀ D ∈ subsetsGe (Fin 4) 2, ∀ a ∈ D, ∀ b ∈ D, a ≠ b →
          uniformBestWorstChoiceProb (Fin 4) D a b =
            P.real (bestWorstRankingSet D a b : Set (Ranking (Fin 4)))) := by
  have hpos :
      ∀ B : Finset (Fin 4), ∀ a ∈ Finset.univ \ B, ∀ b ∈ Finset.univ \ B, a ≠ b →
        0 < (uniformBestWorstChoiceProb (Fin 4)).blockMarschak a b B :=
    fun B a ha b hb hab ↦ blockMarschak_uniformBestWorstChoiceProb_pos ha hb hab
  have hcons := isUniformCellConsistent_uniformBestWorstChoiceProb (Fin 4)
  have hnonneg :
      ∀ B : Finset (Fin 4), ∀ a ∈ Finset.univ \ B, ∀ b ∈ Finset.univ \ B, a ≠ b →
        0 ≤ (uniformBestWorstChoiceProb (Fin 4)).blockMarschak a b B :=
    fun B a ha b hb hab ↦ (hpos B a ha b hb hab).le
  obtain ⟨P, hP, hcell⟩ :=
    ((uniformBestWorstChoiceProb (Fin 4)).exists_uniform_cell_measure_iff).mpr ⟨hnonneg, hcons⟩
  have hrep :=
    ((uniformBestWorstChoiceProb (Fin 4)).uniform_cell_measure_represents_all_pairs P hcell).2
  refine ⟨hpos, hcons, P, hP, fun π ↦ ?_, hrep⟩
  obtain ⟨⟨B, swap⟩, ⟨hB, hπ⟩, _⟩ :=
    existsUnique_outerBestWorstRankingSet_pair (by decide : (0 : Fin 4) ≠ 1) π
  have hpair :
      ∀ {u v : Fin 4}, u ∈ Finset.univ \ B → v ∈ Finset.univ \ B → u ≠ v →
        π ∈ outerBestWorstRankingSet B u v → P.real {π} = 1 / 24 := by
    intro u v hu hv huv hπ'
    rw [hcell B u hu v hv huv π hπ', blockMarschak_uniformBestWorstChoiceProb hu hv huv]
    have hcard_ne : ((outerBestWorstRankingSet B u v).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_outerBestWorstRankingSet_pos hu hv huv).ne'
    rw [div_div_cancel_left₀ hcard_ne, Fintype.card_fin]
    norm_num [Nat.factorial]
  have ⟨h0B, h1B⟩ : (0 : Fin 4) ∈ Finset.univ \ B ∧ (1 : Fin 4) ∈ Finset.univ \ B := by
    have hsub := Finset.mem_powerset.mp hB
    exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ 0,
        fun h ↦ (Finset.mem_sdiff.mp (hsub h)).2 (by simp)⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ 1,
        fun h ↦ (Finset.mem_sdiff.mp (hsub h)).2 (by simp)⟩⟩
  cases swap
  · exact hpair h0B h1B (by decide) hπ
  · exact hpair h1B h0B (by decide) hπ

end Counterexamples

end Papers.arxiv_2408_08165
