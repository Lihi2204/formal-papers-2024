module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Eslava, Sergio I. López, Marco L.
   Ortiz, "A degree-biased cutting process for random recursive trees", arXiv:2408.05168,
   https://arxiv.org/abs/2408.05168. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2408_05168.Defs
public import Papers.arxiv_2408_05168.SplittingAndSize

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Relations

/-!
# Degree-Biased Coalescent Process and Non-Consistency

Continuous-time coalescent representation of the first degree-biased cut on a random recursive
tree from Laura Eslava, Sergio I. López, and Marco L. Ortiz, *A degree-biased cutting process
for random recursive trees*, `arXiv:2408.05168v2` (`arXiv:2408.05168`), Section 4 and Section 4.1:

1. Single-merge partitions `singleMergePartition` on `Finpartition (Finset.univ : Finset [n])`,
   explicit coalesced block `coalescentMergedBlock` associated with cutting an edge `e` in an
   increasing tree `t`, and exact combinatorial fiber counts via `pointedIncreasingTreeEquiv` and
   Proposition 1.3 (`oneCutMeasure_cutSubtreeSize_eq`).
2. Genuine continuous-time `Exp(1)` clock space `CoalescentSpace n` with product measure
   `coalescentMeasure n = (rrtMeasure n).prod (Measure.pi fun _ ↦ expMeasure 1)`, first jump
   time `firstCoalescentTime`, minimum-clock edge index `firstCoalescentIndex`, merged partition
   `firstCoalescentPartition`, and continuous-time step `firstStepCoalescentAt`.
3. Competing-exponential tail law, almost-sure positivity and distinctness of edge clocks,
   exchangeability under clock permutations, and right-derivative transition rates via
   `HasDerivWithinAt` at `s = 0⁺`.
4. Proposition 4.1 (`\eqref{eq1}` and `\eqref{eq2}`) for `degreeBiasedCoalescentRate`, total exit
   rate conservation, Bolthausen–Sznitman reference rates `\eqref{eq: BS rates}` satisfying
   `IsLambdaConsistent`, and the exact $\Lambda$-coalescent consistency defect `1 / (n - 2)`
   (`Arxive2.tex:598-607`) showing non-extendability to a coalescent on `ℕ`.

## Main declarations

- Partitions and blocks: `singleMergePartition`, `singleMergePartition_eq_iff`,
  `coalescentMergedBlock`, `three_le_card_coalescentMergedBlock`,
  `coalescentMergedBlock_eq_univ_iff`, `coalescentMergedBlock_eq_iff_of_lt`,
  `oneCutMeasure_coalescentMergedBlock_eq_of_lt`, `oneCutMeasure_coalescentMergedBlock_univ`.
- Continuous-time coalescent: `CoalescentSpace`, `coalescentMeasure`,
  `isProbabilityMeasure_coalescentMeasure`, `firstCoalescentTime`, `firstCoalescentIndex`,
  `firstCoalescentCut`, `firstCoalescentPartition`, `firstStepCoalescentAt`,
  `ae_pos_coalescentClocks`, `ae_injective_coalescentClocks`,
  `coalescentMeasure_real_lt_firstCoalescentTime`,
  `coalescentMeasure_real_firstStepCoalescentAt_eq`,
  `hasDerivWithinAt_firstStepCoalescentAt_subset`.
- Rates and Proposition 4.1: `coalescentBlockRate`, `degreeBiasedCoalescentRate`,
  `coalescentBlockRate_eq_degreeBiasedCoalescentRate`, `hasDerivWithinAt_coalescent_subset_of_lt`,
  `degreeBiasedCoalescentRate_eq_of_lt`, `hasDerivWithinAt_coalescent_univ`,
  `degreeBiasedCoalescentRate_self`, `sum_coalescentBlockRate_eq`,
  `sum_degreeBiasedCoalescentRate_eq`.
- Consistency and Bolthausen–Sznitman check: `IsLambdaConsistent`, `bolthausenSznitmanRate`,
  `isLambdaConsistent_bolthausenSznitmanRate`, `sum_bolthausenSznitmanRate_eq`,
  `degreeBiasedCoalescentRate_consistency_defect`,
  `not_isLambdaConsistent_degreeBiasedCoalescentRate`.

## Source correspondence

- Section 4 and 4.1 (`\label{sec: Related}` in `Arxive2.tex`):
  `singleMergePartition`, `coalescentMergedBlock`, `CoalescentSpace`, `coalescentMeasure`,
  `firstCoalescentTime`, `firstCoalescentPartition`, `firstStepCoalescentAt`.
- `\eqref{eq: BS rates}` in `Arxive2.tex`:
  `bolthausenSznitmanRate`, `IsLambdaConsistent`, `isLambdaConsistent_bolthausenSznitmanRate`.
- `\label{prop: rate}`, `\eqref{eq1}`, `\eqref{eq2}` in
  `Arxive2.tex`: `coalescentBlockRate`,
  `degreeBiasedCoalescentRate`, `hasDerivWithinAt_coalescent_subset_of_lt`,
  `degreeBiasedCoalescentRate_eq_of_lt`, `hasDerivWithinAt_coalescent_univ`,
  `degreeBiasedCoalescentRate_self`.
- `Arxive2.tex:598-607`: `degreeBiasedCoalescentRate_consistency_defect`,
  `degreeBiasedCoalescentRate_consistency_defect_pos`,
  `not_isLambdaConsistent_degreeBiasedCoalescentRate`.
-/

public section

namespace Papers.arxiv_2408_05168

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Nat Topology

/-! ### 1. Single-Merge Partitions and Coalesced Vertex Blocks -/

/-- Partition of `[n]` formed by merging a nonempty subset `L` into one block while leaving all
elements outside `L` as singletons. -/
noncomputable def singleMergePartition (n : ℕ) (L : Finset (Set.Icc 1 n))
    (hL : L.Nonempty) : Finpartition (Finset.univ : Finset (Set.Icc 1 n)) := by
  classical
  refine Finpartition.ofExistsUnique (insert L ((Finset.univ \ L).image singleton))
    (fun _ _ ↦ Finset.subset_univ _) ?_ ?_
  · intro a _
    by_cases ha : a ∈ L
    · refine ⟨L, ⟨Finset.mem_insert_self _ _, ha⟩, ?_⟩
      rintro B ⟨hB, haB⟩
      rcases Finset.mem_insert.mp hB with rfl | hBs
      · rfl
      · rcases Finset.mem_image.mp hBs with ⟨x, hx, rfl⟩
        exact ((Finset.mem_sdiff.mp hx).2 (Finset.mem_singleton.mp haB ▸ ha)).elim
    · have hmem : ({a} : Finset (Set.Icc 1 n)) ∈
          insert L ((Finset.univ \ L).image singleton) :=
        Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)
      refine ⟨{a}, ⟨hmem, Finset.mem_singleton_self _⟩, ?_⟩
      rintro B ⟨hB, haB⟩
      rcases Finset.mem_insert.mp hB with rfl | hBs
      · exact (ha haB).elim
      · rcases Finset.mem_image.mp hBs with ⟨x, _, rfl⟩
        rw [Finset.mem_singleton.mp haB]
  · intro hemp
    rcases Finset.mem_insert.mp hemp with hL0 | hs0
    · exact hL.ne_empty hL0.symm
    · rcases Finset.mem_image.mp hs0 with ⟨x, _, hx⟩
      exact Finset.singleton_ne_empty x hx

lemma singleMergePartition_parts (n : ℕ) (L : Finset (Set.Icc 1 n)) (hL : L.Nonempty) :
    (singleMergePartition n L hL).parts =
      by classical exact insert L ((Finset.univ \ L).image singleton) := by
  classical rfl

/-- Membership characterization for parts of `singleMergePartition`. -/
theorem mem_singleMergePartition_parts {n : ℕ} {L A : Finset (Set.Icc 1 n)}
    (hL : L.Nonempty) :
    A ∈ (singleMergePartition n L hL).parts ↔ A = L ∨ ∃ x ∉ L, A = {x} := by
  classical
  rw [singleMergePartition_parts, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨x, (Finset.mem_sdiff.mp hx).2, rfl⟩
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

/-- Merging all of `[n]` produces the indiscrete top partition `⊤`. -/
@[simp] theorem singleMergePartition_univ {n : ℕ} (hn : 1 ≤ n) :
    singleMergePartition n Finset.univ ⟨rootVertex n hn, Finset.mem_univ _⟩ = ⊤ := by
  refine le_antisymm le_top fun A hA ↦ ?_
  have hsub := Finpartition.parts_top_subset (Finset.univ : Finset (Set.Icc 1 n)) hA
  rw [Finset.mem_singleton] at hsub
  subst hsub
  exact ⟨Finset.univ, (mem_singleMergePartition_parts _).mpr (Or.inl rfl), le_rfl⟩

/-- Merging a block of size at least `2` produces a partition strictly coarser than `⊥`. -/
theorem singleMergePartition_ne_bot {n : ℕ} {L : Finset (Set.Icc 1 n)}
    (hL : L.Nonempty) (hL2 : 2 ≤ L.card) :
    singleMergePartition n L hL ≠ ⊥ := by
  intro heq
  have hmem : L ∈ (⊥ : Finpartition (Finset.univ : Finset (Set.Icc 1 n))).parts := by
    rw [← heq]
    exact (mem_singleMergePartition_parts hL).mpr (Or.inl rfl)
  rcases Finpartition.mem_bot_iff.mp hmem with ⟨a, _, rfl⟩
  simp at hL2

/-- Injectivity of `singleMergePartition` when the merged block has cardinality at least `2`. -/
theorem singleMergePartition_eq_iff {n : ℕ} {L₁ L₂ : Finset (Set.Icc 1 n)}
    (h₁ : L₁.Nonempty) (h₂ : L₂.Nonempty) (hc₁ : 2 ≤ L₁.card) :
    singleMergePartition n L₁ h₁ = singleMergePartition n L₂ h₂ ↔ L₁ = L₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hmem : L₁ ∈ (singleMergePartition n L₂ h₂).parts := by
    rw [← heq]
    exact (mem_singleMergePartition_parts h₁).mpr (Or.inl rfl)
  rcases (mem_singleMergePartition_parts h₂).mp hmem with rfl | ⟨_, _, hsing⟩
  · rfl
  · rw [hsing, Finset.card_singleton] at hc₁
    omega

/-- Block of `[n]` coalesced when cutting edge `e` of an increasing tree `t` (`1 ≤ n`):
if `cutLowerVertex e` is the root `1` (instant erasure), all of `Finset.univ` coalesces;
otherwise, the parent `v₀` of `v₁ = cutLowerVertex e` merges with `cutSubtreeFinset t e`. -/
noncomputable def coalescentMergedBlock (n : ℕ) (hn : 1 ≤ n) (t : RecursiveTree n)
    (e : Sym2 (Set.Icc 1 n)) : Finset (Set.Icc 1 n) :=
  let _inst : Nonempty (Set.Icc 1 n) := nonempty_vertexSet hn
  if cutLowerVertex e = rootVertex n hn then Finset.univ
  else insert (t.2.isTree.rootParent (rootVertex n hn) (cutLowerVertex e))
    (cutSubtreeFinset t e)

lemma coalescentMergedBlock_def (n : ℕ) (hn : 1 ≤ n) [Nonempty (Set.Icc 1 n)]
    (t : RecursiveTree n) (e : Sym2 (Set.Icc 1 n)) :
    coalescentMergedBlock n hn t e =
      if cutLowerVertex e = rootVertex n hn then Finset.univ
      else insert (t.2.isTree.rootParent (rootVertex n hn) (cutLowerVertex e))
        (cutSubtreeFinset t e) := by
  rfl

private lemma rootParent_notMem_cutSubtreeFinset {n : ℕ} (hn : 1 ≤ n) [Nonempty (Set.Icc 1 n)]
    (t : RecursiveTree n) {e : Sym2 (Set.Icc 1 n)} (hv : cutLowerVertex e ≠ rootVertex n hn) :
    t.2.isTree.rootParent (rootVertex n hn) (cutLowerVertex e) ∉ cutSubtreeFinset t e := by
  rw [mem_cutSubtreeFinset, cutSubtreeSet_def, minVertex_vertexSet_eq_rootVertex n hn]
  exact t.2.isTree.rootParent_mem_compl_sector hv

private lemma cutSubtreeSize_eq_n_iff {n : ℕ} (hn : 1 ≤ n) [Nonempty (Set.Icc 1 n)]
    (t : RecursiveTree n) (e : Sym2 (Set.Icc 1 n)) :
    cutSubtreeSize t e = n ↔ cutLowerVertex e = rootVertex n hn := by
  have h := cutSubtreeSize_eq_card_iff t e
  rwa [card_vertexSet, minVertex_vertexSet_eq_rootVertex] at h

/-- `coalescentMergedBlock` is always nonempty (`1 ≤ n`). -/
theorem coalescentMergedBlock_nonempty {n : ℕ} (hn : 1 ≤ n) (t : RecursiveTree n)
    (e : Sym2 (Set.Icc 1 n)) : (coalescentMergedBlock n hn t e).Nonempty := by
  let _inst : Nonempty (Set.Icc 1 n) := nonempty_vertexSet hn
  rw [coalescentMergedBlock_def]
  split_ifs
  · exact ⟨rootVertex n hn, Finset.mem_univ _⟩
  · exact Finset.insert_nonempty _ _

/-- When `3 ≤ n`, every degree-biased edge cut coalesces at least `3` vertices. -/
theorem three_le_card_coalescentMergedBlock {n : ℕ} (hn : 3 ≤ n) {t : RecursiveTree n}
    {e : Sym2 (Set.Icc 1 n)} (he : e ∈ treeEdgeFinset t) :
    3 ≤ (coalescentMergedBlock n (by omega) t e).card := by
  let _inst : Nonempty (Set.Icc 1 n) := nonempty_vertexSet (by omega)
  rw [coalescentMergedBlock_def]
  split_ifs with hv
  · rw [Finset.card_univ, card_vertexSet]; exact hn
  · have hnot := rootParent_notMem_cutSubtreeFinset (by omega) t hv
    rw [Finset.card_insert_of_notMem hnot, card_cutSubtreeFinset]
    have h2 := two_le_cutSubtreeSize ((mem_treeEdgeFinset t).mp he)
    omega

/-- When `n = 2`, every edge cut merges both vertices, so the coalesced block has size `2`. -/
theorem coalescentMergedBlock_card_two {t : RecursiveTree 2} {e : Sym2 (Set.Icc 1 2)}
    (he : e ∈ treeEdgeFinset t) :
    (coalescentMergedBlock 2 (by decide) t e).card = 2 := by
  let _inst : Nonempty (Set.Icc 1 2) := nonempty_vertexSet (by decide)
  have hlt := cutLowerVertex_lt_cutUpperVertex ((mem_treeEdgeFinset t).mp he)
  have hv1 : (cutLowerVertex e).1 = 1 := by
    have h1 := (cutLowerVertex e).2.1
    have h2 := (cutUpperVertex e).2.2
    have hlt_val : (cutLowerVertex e).1 < (cutUpperVertex e).1 := hlt
    omega
  have hr : cutLowerVertex e = rootVertex 2 (by decide) := by
    rw [Subtype.ext_iff, rootVertex_val]; exact hv1
  rw [coalescentMergedBlock_def, ite_eq_left hr, Finset.card_univ, card_vertexSet]

/-- Every degree-biased edge cut coalesces at least `2` vertices (`2 ≤ n`). -/
theorem two_le_card_coalescentMergedBlock {n : ℕ} (hn : 2 ≤ n) {t : RecursiveTree n}
    {e : Sym2 (Set.Icc 1 n)} (he : e ∈ treeEdgeFinset t) :
    2 ≤ (coalescentMergedBlock n (by omega) t e).card := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · exact (coalescentMergedBlock_card_two he).ge
  · exact le_trans (by decide : 2 ≤ 3) (three_le_card_coalescentMergedBlock hn3 he)

/-- Complete coagulation characterization: all `[n]` labels merge in one cut iff
`cutSubtreeSize t e ∈ {n - 1, n}`. -/
theorem coalescentMergedBlock_eq_univ_iff {n : ℕ} (hn : 2 ≤ n) [Nonempty (Set.Icc 1 n)]
    (t : RecursiveTree n) (e : Sym2 (Set.Icc 1 n)) :
    coalescentMergedBlock n (by omega) t e = Finset.univ ↔
      cutSubtreeSize t e ∈ ({n - 1, n} : Set ℕ) := by
  rw [coalescentMergedBlock_def, Set.mem_insert_iff, Set.mem_singleton_iff]
  split_ifs with hv
  · have hsz : cutSubtreeSize t e = n := (cutSubtreeSize_eq_n_iff (by omega) t e).mpr hv
    exact ⟨fun _ ↦ Or.inr hsz, fun _ ↦ rfl⟩
  · have hnot := rootParent_notMem_cutSubtreeFinset (by omega) t hv
    have hlt : cutSubtreeSize t e < n := by
      have hle : cutSubtreeSize t e ≤ n := by
        simpa [card_vertexSet] using cutSubtreeSize_le_card t e
      have hne : cutSubtreeSize t e ≠ n := mt (cutSubtreeSize_eq_n_iff (by omega) t e).mp hv
      omega
    have heq_univ :
        insert (t.2.isTree.rootParent (rootVertex n (by omega)) (cutLowerVertex e))
          (cutSubtreeFinset t e) = Finset.univ ↔
          (insert (t.2.isTree.rootParent (rootVertex n (by omega)) (cutLowerVertex e))
            (cutSubtreeFinset t e)).card = n := by
      refine ⟨fun h ↦ by rw [h, Finset.card_univ, card_vertexSet], fun h ↦ ?_⟩
      exact Finset.eq_univ_of_card _ (by rwa [card_vertexSet])
    rw [heq_univ, Finset.card_insert_of_notMem hnot, card_cutSubtreeFinset]
    omega

/-- Proper-block characterization (`2 ≤ L.card < n`): `coalescentMergedBlock n _ t e = L` iff the
lower endpoint is the second-smallest element `v₁` of `L`, its parent in `t` is the minimum `v₀` of
`L`, and `cutSubtreeFinset t e = L.erase v₀`. -/
theorem coalescentMergedBlock_eq_iff_of_lt {n : ℕ} (hn : 2 ≤ n) [Nonempty (Set.Icc 1 n)]
    (t : RecursiveTree n) (e : Sym2 (Set.Icc 1 n)) {L : Finset (Set.Icc 1 n)}
    (hL2 : 2 ≤ L.card) (hLn : L.card < n) :
    let v₀ : Set.Icc 1 n := L.min' (Finset.card_pos.mp (by omega))
    let v₁ : Set.Icc 1 n :=
      (L.erase v₀).min' (Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.min'_mem _ _)]; omega))
    coalescentMergedBlock n (by omega) t e = L ↔
      cutLowerVertex e = v₁ ∧
        t.2.isTree.rootParent (rootVertex n (by omega)) v₁ = v₀ ∧
        cutSubtreeFinset t e = L.erase v₀ := by
  intro v₀ v₁
  have hv₀_mem : v₀ ∈ L := Finset.min'_mem _ _
  have hv₁_mem_er : v₁ ∈ L.erase v₀ := Finset.min'_mem _ _
  have hv₀_lt_v₁ : v₀ < v₁ := by
    have hne : v₁ ≠ v₀ := (Finset.mem_erase.mp hv₁_mem_er).1
    have hle : v₀ ≤ v₁ := Finset.min'_le L v₁ (Finset.mem_of_mem_erase hv₁_mem_er)
    exact lt_of_le_of_ne hle hne.symm
  constructor
  · intro heq
    have hv_ne : cutLowerVertex e ≠ rootVertex n (by omega) := by
      intro hv
      rw [coalescentMergedBlock_def, ite_eq_left hv] at heq
      have hcard := congrArg Finset.card heq
      rw [Finset.card_univ, card_vertexSet] at hcard
      omega
    rw [coalescentMergedBlock_def, ite_eq_right hv_ne] at heq
    set u₁ := cutLowerVertex e
    set u₀ := t.2.isTree.rootParent (rootVertex n (by omega)) u₁
    have hu_lt : u₀ < u₁ := by
      have hv_min : u₁ ≠ SimpleGraph.minVertex (Set.Icc 1 n) := by
        rwa [minVertex_vertexSet_eq_rootVertex n (by omega)]
      have hlt' := t.2.rootParent_lt_of_ne t.2.isTree SimpleGraph.minVertex_le hv_min
      rwa [minVertex_vertexSet_eq_rootVertex n (by omega)] at hlt'
    have hu₀_not := rootParent_notMem_cutSubtreeFinset (by omega) t hv_ne
    have hu₀_eq : u₀ = v₀ := by
      refine le_antisymm ?_ (Finset.min'_le L u₀ (heq ▸ Finset.mem_insert_self _ _))
      refine Finset.le_min' L _ _ fun x hx ↦ ?_
      rw [← heq, Finset.mem_insert] at hx
      rcases hx with rfl | hxS
      · exact le_rfl
      · rw [mem_cutSubtreeFinset, cutSubtreeSet_def] at hxS
        exact hu_lt.le.trans (t.le_of_mem_sector hxS)
    have hS_eq : cutSubtreeFinset t e = L.erase v₀ := by
      rw [← heq, ← hu₀_eq, Finset.erase_insert hu₀_not]
    have hu₁_eq : u₁ = v₁ := by
      have hu₁_mem : u₁ ∈ L.erase v₀ := by
        rw [← hS_eq, mem_cutSubtreeFinset, cutSubtreeSet_def]
        exact t.2.isTree.self_mem_sector _ _
      refine le_antisymm (Finset.le_min' (L.erase v₀) _ _ fun x hx ↦ ?_)
        (Finset.min'_le (L.erase v₀) u₁ hu₁_mem)
      rw [← hS_eq, mem_cutSubtreeFinset, cutSubtreeSet_def] at hx
      exact t.le_of_mem_sector hx
    exact ⟨hu₁_eq, hu₁_eq ▸ hu₀_eq, hS_eq⟩
  · rintro ⟨hv₁, hv₀, hS⟩
    have hv₁_ne : cutLowerVertex e ≠ rootVertex n (by omega) := by
      rw [hv₁]
      exact ne_of_gt (lt_of_le_of_lt
        (by rw [← minVertex_vertexSet_eq_rootVertex n (by omega)]; exact SimpleGraph.minVertex_le _)
        hv₀_lt_v₁)
    rw [coalescentMergedBlock_def, ite_eq_right hv₁_ne, hv₁, hv₀, hS, Finset.insert_erase hv₀_mem]

private lemma oneCutMeasure_real_eq_ncard_div {n : ℕ} (hn : 2 ≤ n) (A : Set (OneCutSpace n)) :
    (oneCutMeasure n).real A = (A.ncard : ℝ) / (((n - 1)! * (n - 1) : ℕ) : ℝ) := by
  classical
  let _instD : DiscreteMeasurableSpace (OneCutSpace n) := ⟨measurableSet_oneCutSpace⟩
  have hfin : A = ((Finset.univ.filter (· ∈ A)) : Set (OneCutSpace n)) := by ext ω; simp
  rw [Measure.real, oneCutMeasure_def, ProbabilityTheory.uniformOn_univ, hfin,
    Measure.count_apply_finset, Set.ncard_coe_finset, card_oneCutSpace (by omega),
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma pointed_symm_eq_v1 {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (L : {S : Finset (Set.Icc 1 n) // S.card = m + 1})
    (t' : RecursiveTree m) (t'' : RecursiveTree (n - m)) :
    let q := (pointedIncreasingTreeEquiv hm hmn).symm (L, t', t'')
    let v₀ : Set.Icc 1 n := L.1.min' (Finset.card_pos.mp (by rw [L.2]; omega))
    let v₁ : Set.Icc 1 n := (L.1.erase v₀).min' (Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), L.2]; omega))
    q.1.2 = v₁ ∧
      q.1.1.2.isTree.rootParent (rootVertex n (by omega)) v₁ = v₀ ∧
      cutSubtreeFinsetOfVertex q.1.1 v₁ = L.1.erase v₀ := by
  let _inst : Nonempty (Set.Icc 1 n) := nonempty_vertexSet (by omega)
  intro q v₀ v₁
  set u₁ := q.1.2
  set u₀ := q.1.1.2.isTree.rootParent (rootVertex n (by omega)) u₁
  have hins : insert u₀ (cutSubtreeFinsetOfVertex q.1.1 u₁) = L.1 :=
    pointedIncreasingTreeEquiv_symm_insert_sector hm hmn L t' t''
  have hu_lt : u₀ < u₁ := by
    have hu_min : u₁ ≠ SimpleGraph.minVertex (Set.Icc 1 n) := by
      rw [minVertex_vertexSet_eq_rootVertex n (by omega)]; exact q.2.1
    have hlt' := q.1.1.2.rootParent_lt_of_ne q.1.1.2.isTree SimpleGraph.minVertex_le hu_min
    rwa [minVertex_vertexSet_eq_rootVertex n (by omega)] at hlt'
  have hu₀_not : u₀ ∉ cutSubtreeFinsetOfVertex q.1.1 u₁ := by
    rw [mem_cutSubtreeFinsetOfVertex, minVertex_vertexSet_eq_rootVertex n (by omega)]
    exact q.1.1.2.isTree.rootParent_mem_compl_sector q.2.1
  have hu₀_eq : u₀ = v₀ := by
    refine le_antisymm ?_ (Finset.min'_le L.1 u₀ (hins ▸ Finset.mem_insert_self _ _))
    refine Finset.le_min' L.1 _ _ fun x hx ↦ ?_
    rw [← hins, Finset.mem_insert] at hx
    rcases hx with rfl | hxS
    · exact le_rfl
    · rw [mem_cutSubtreeFinsetOfVertex] at hxS
      exact hu_lt.le.trans (q.1.1.le_of_mem_sector hxS)
  have hS_eq : cutSubtreeFinsetOfVertex q.1.1 u₁ = L.1.erase v₀ := by
    rw [← hins, ← hu₀_eq, Finset.erase_insert hu₀_not]
  have hu₁_eq : u₁ = v₁ := by
    have hu₁_mem : u₁ ∈ L.1.erase v₀ := by
      rw [← hS_eq, mem_cutSubtreeFinsetOfVertex]; exact q.1.1.2.isTree.self_mem_sector _ _
    refine le_antisymm (Finset.le_min' (L.1.erase v₀) _ _ fun x hx ↦ ?_)
      (Finset.min'_le (L.1.erase v₀) u₁ hu₁_mem)
    rw [← hS_eq, mem_cutSubtreeFinsetOfVertex] at hx
    exact q.1.1.le_of_mem_sector hx
  exact ⟨hu₁_eq, hu₁_eq ▸ hu₀_eq, hu₁_eq ▸ hS_eq⟩

/-- Under `oneCutMeasure n`, for `3 ≤ k < n` and any `k`-element subset `L ⊆ [n]`, the probability
that cutting a random edge coalesces `L` equals
`\frac{(n - k)! (k - 2)!}{(n - 1) (n - 1)!} H_{k - 2}`. -/
theorem oneCutMeasure_coalescentMergedBlock_eq_of_lt {n k : ℕ} (hk : 3 ≤ k) (hkn : k < n)
    {L : Finset (Set.Icc 1 n)} (hL : L.card = k) :
    (oneCutMeasure n).real {p : OneCutSpace n |
      coalescentMergedBlock n (by omega) p.1.1 p.1.2 = L} =
      ((n - k)! : ℝ) * ((k - 2)! : ℝ) / (((n : ℝ) - 1) * ((n - 1)! : ℝ)) *
        (harmonic (k - 2) : ℝ) := by
  classical
  let _inst : Nonempty (Set.Icc 1 n) := nonempty_vertexSet (by omega)
  let _instP : IsProbabilityMeasure (oneCutMeasure n) :=
    isProbabilityMeasure_oneCutMeasure (by omega)
  have hm : 1 ≤ k - 1 := by omega
  have hmn : k - 1 < n := by omega
  have hL2 : 2 ≤ L.card := by omega
  have hLn : L.card < n := by omega
  let Lsub : {S : Finset (Set.Icc 1 n) // S.card = (k - 1) + 1} := ⟨L, by omega⟩
  have hevent : {p : OneCutSpace n | coalescentMergedBlock n (by omega) p.1.1 p.1.2 = L} =
      ⋃ q ∈ (Finset.univ : Finset (RecursiveTree (k - 1) × RecursiveTree (n - (k - 1)))),
        {p : OneCutSpace n | (p.1.1, cutLowerVertex p.1.2) =
          ((pointedIncreasingTreeEquiv hm hmn).symm (Lsub, q.1, q.2)).1} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and,
      Prod.exists]
    have hiff := coalescentMergedBlock_eq_iff_of_lt (by omega) p.1.1 p.1.2 hL2 hLn
    dsimp only at hiff
    rw [hiff]
    constructor
    · rintro ⟨hv₁, hv₀, hS⟩
      have hcard_sec : (cutSubtreeFinsetOfVertex p.1.1 (cutLowerVertex p.1.2)).card = k - 1 := by
        rw [← cutSubtreeFinset_eq_ofVertex, hS, Finset.card_erase_of_mem (Finset.min'_mem _ _), hL]
      have hv_root : cutLowerVertex p.1.2 ≠ rootVertex n (by omega) := by
        rw [hv₁]
        have hlt : L.min' (Finset.card_pos.mp (by omega)) <
            (L.erase (L.min' (Finset.card_pos.mp (by omega)))).min'
              (Finset.card_pos.mp (by
                rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), hL]; omega)) := by
          have hmem := Finset.min'_mem (L.erase (L.min' (Finset.card_pos.mp (by omega))))
            (Finset.card_pos.mp (by
              rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), hL]; omega))
          exact lt_of_le_of_ne (Finset.min'_le L _ (Finset.mem_of_mem_erase hmem))
            (Finset.mem_erase.mp hmem).1.symm
        exact ne_of_gt (lt_of_le_of_lt (by
          rw [← minVertex_vertexSet_eq_rootVertex n (by omega)]
          exact SimpleGraph.minVertex_le _) hlt)
      let x : {p : RecursiveTree n × Set.Icc 1 n //
          p.2 ≠ rootVertex n (by omega) ∧ (cutSubtreeFinsetOfVertex p.1 p.2).card = k - 1} :=
        ⟨(p.1.1, cutLowerVertex p.1.2), hv_root, hcard_sec⟩
      refine ⟨(pointedIncreasingTreeEquiv hm hmn x).2.1,
        (pointedIncreasingTreeEquiv hm hmn x).2.2, ?_⟩
      have hfst : (pointedIncreasingTreeEquiv hm hmn x).1 = Lsub := by
        apply Subtype.ext
        rw [pointedIncreasingTreeEquiv_fst_val]
        change insert (p.1.1.2.isTree.rootParent (rootVertex n (by omega)) (cutLowerVertex p.1.2))
          (cutSubtreeFinsetOfVertex p.1.1 (cutLowerVertex p.1.2)) = L
        rw [← cutSubtreeFinset_eq_ofVertex, hv₁, hv₀, hS]
        exact Finset.insert_erase (Finset.min'_mem _ _)
      have heq : (Lsub, (pointedIncreasingTreeEquiv hm hmn x).2.1,
          (pointedIncreasingTreeEquiv hm hmn x).2.2) = pointedIncreasingTreeEquiv hm hmn x := by
        rw [← hfst]
      rw [heq, (pointedIncreasingTreeEquiv hm hmn).symm_apply_apply x]
    · rintro ⟨t', t'', hpair⟩
      have ht : p.1.1 = ((pointedIncreasingTreeEquiv hm hmn).symm (Lsub, t', t'')).1.1 :=
        congrArg Prod.fst hpair
      have hv : cutLowerVertex p.1.2 =
          ((pointedIncreasingTreeEquiv hm hmn).symm (Lsub, t', t'')).1.2 :=
        congrArg Prod.snd hpair
      have hspec := pointed_symm_eq_v1 hm hmn Lsub t' t''
      dsimp only at hspec
      refine ⟨hv.trans hspec.1, ?_, ?_⟩
      · rw [ht]; exact hspec.2.1
      · rw [cutSubtreeFinset_eq_ofVertex, ht, hv, hspec.1]; exact hspec.2.2
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (RecursiveTree (k - 1) × RecursiveTree (n - (k - 1)))) :
        Set (RecursiveTree (k - 1) × RecursiveTree (n - (k - 1))))
      (fun q ↦ {p : OneCutSpace n | (p.1.1, cutLowerVertex p.1.2) =
        ((pointedIncreasingTreeEquiv hm hmn).symm (Lsub, q.1, q.2)).1}) := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p h1 h2
    have hq : (pointedIncreasingTreeEquiv hm hmn).symm (Lsub, q₁.1, q₁.2) =
        (pointedIncreasingTreeEquiv hm hmn).symm (Lsub, q₂.1, q₂.2) :=
      Subtype.ext (h1.symm.trans h2)
    have hinv := (pointedIncreasingTreeEquiv hm hmn).symm.injective hq
    exact hne (Prod.ext (congrArg (fun x ↦ x.2.1) hinv) (congrArg (fun x ↦ x.2.2) hinv))
  rw [hevent, measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_oneCutSpace _)]
  simp_rw [oneCutMeasure_real_eq_ncard_div (by omega : 2 ≤ n),
    ncard_oneCutSpace_pointedTriple hm hmn Lsub]
  rw [← Finset.sum_div, Fintype.sum_prod_type]
  dsimp only
  simp_rw [Finset.sum_const, Finset.card_univ,
    SimpleGraph.fintypeCard_increasingTree_Icc (n - (k - 1)) (by omega), nsmul_eq_mul]
  have hdeg_sum : ∑ t' : RecursiveTree (k - 1),
      (SimpleGraph.childDeg t'.1 (rootVertex (k - 1) hm) : ℝ) =
      ((k - 2)! : ℝ) * (harmonic (k - 2) : ℝ) := by
    have hexp := expected_root_childDeg_eq_harmonic hm
    rw [integral_rrtMeasure hm, show k - 1 - 1 = k - 2 by omega] at hexp
    exact (inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mp hexp
  push_cast
  rw [← Finset.mul_sum, show n - (k - 1) - 1 = n - k by omega, hdeg_sum,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  ring

/-- Under `oneCutMeasure n`, for `2 ≤ n`, the probability of coalescing all `[n]` labels into one
block equals `\frac{H_{n - 1}}{n - 1} + \frac{H_{n - 2}}{(n - 1)^2}`. -/
theorem oneCutMeasure_coalescentMergedBlock_univ {n : ℕ} (hn : 2 ≤ n) :
    (oneCutMeasure n).real {p : OneCutSpace n |
      coalescentMergedBlock n (by omega) p.1.1 p.1.2 = Finset.univ} =
      (harmonic (n - 1) : ℝ) / ((n : ℝ) - 1) +
        (harmonic (n - 2) : ℝ) / (((n : ℝ) - 1) ^ 2) := by
  let _inst : Nonempty (Set.Icc 1 n) := nonempty_vertexSet (by omega)
  let _instP : IsProbabilityMeasure (oneCutMeasure n) := isProbabilityMeasure_oneCutMeasure hn
  have hev : {p : OneCutSpace n | coalescentMergedBlock n (by omega) p.1.1 p.1.2 = Finset.univ} =
      {p : OneCutSpace n | oneCutSubtreeSize p = n - 1} ∪
        {p : OneCutSpace n | oneCutSubtreeSize p = n} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union, coalescentMergedBlock_eq_univ_iff hn,
      Set.mem_insert_iff, Set.mem_singleton_iff, oneCutSubtreeSize_eq]
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have huniv : {p : OneCutSpace 2 | oneCutSubtreeSize p = 1} ∪
        {p : OneCutSpace 2 | oneCutSubtreeSize p = 2} = Set.univ := by
      ext p; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have h2 := two_le_oneCutSubtreeSize p
      have hle := oneCutSubtreeSize_le p
      omega
    rw [hev, huniv, probReal_univ]
    norm_num [harmonic]
  · have hdisj : Disjoint {p : OneCutSpace n | oneCutSubtreeSize p = n - 1}
        {p : OneCutSpace n | oneCutSubtreeSize p = n} := by
      rw [Set.disjoint_left]; intro p h1 h2
      change oneCutSubtreeSize p = n - 1 at h1; change oneCutSubtreeSize p = n at h2; omega
    rw [hev, measureReal_union hdisj (measurableSet_oneCutSpace _),
      oneCutMeasure_cutSubtreeSize_eq hn (n - 1),
      ite_eq_left (show 2 ≤ n - 1 ∧ n - 1 < n by omega),
      oneCutMeasure_cutSubtreeSize_eq hn n, ite_eq_right (show ¬ (2 ≤ n ∧ n < n) by omega),
      ite_eq_left rfl]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [show n - 1 - 1 = n - 2 by omega, hn_sub, show (n : ℝ) - 1 + 1 = (n : ℝ) by ring]
    field_simp
    ring

/-! ### 2. Continuous-Time `Exp(1)` Clock Coalescent and Transition Probabilities -/

/-- Sample space of the continuous-time first-step degree-biased coalescent: an increasing tree on
`[n]` paired with `n - 1` edge clock realizations in `ℝ`. -/
abbrev CoalescentSpace (n : ℕ) : Type := RecursiveTree n × (Fin (n - 1) → ℝ)

/-- Canonical probability measure `(rrtMeasure n).prod (Measure.pi fun _ ↦ expMeasure 1)` on
`CoalescentSpace n`, attaching i.i.d. `Exp(1)` clocks to the `n - 1` edges of `T_n`. -/
noncomputable def coalescentMeasure (n : ℕ) : Measure (CoalescentSpace n) :=
  (rrtMeasure n).prod (Measure.pi fun _ : Fin (n - 1) ↦ ProbabilityTheory.expMeasure 1)

lemma coalescentMeasure_def (n : ℕ) :
    coalescentMeasure n =
      (rrtMeasure n).prod (Measure.pi fun _ : Fin (n - 1) ↦ ProbabilityTheory.expMeasure 1) := by
  rfl

/-- For `1 ≤ n`, `coalescentMeasure n` is a probability measure. -/
theorem isProbabilityMeasure_coalescentMeasure {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (coalescentMeasure n) := by
  let _instR : IsProbabilityMeasure (rrtMeasure n) := isProbabilityMeasure_rrtMeasure hn
  let _instE : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  rw [coalescentMeasure_def]
  infer_instance

private def clockMin (m : ℕ) (hm : 1 ≤ m) (c : Fin m → ℝ) : ℝ :=
  let _inst : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  Finset.univ.inf' Finset.univ_nonempty c

private lemma exists_clock_min (m : ℕ) (hm : 1 ≤ m) (c : Fin m → ℝ) :
    (Finset.univ.filter fun j : Fin m ↦ ∀ i : Fin m, c j ≤ c i).Nonempty := by
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image c ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ hj i (Finset.mem_univ _)⟩⟩

private noncomputable def clockArgmin (m : ℕ) (hm : 1 ≤ m) (c : Fin m → ℝ) : Fin m :=
  (Finset.univ.filter fun j : Fin m ↦ ∀ i : Fin m, c j ≤ c i).min' (exists_clock_min m hm c)

private lemma clockArgmin_le (m : ℕ) (hm : 1 ≤ m) (c : Fin m → ℝ) (i : Fin m) :
    c (clockArgmin m hm c) ≤ c i :=
  (Finset.mem_filter.mp ((Finset.univ.filter fun j : Fin m ↦
    ∀ k : Fin m, c j ≤ c k).min'_mem (exists_clock_min m hm c))).2 i

private lemma clockArgmin_eq_of_strict {m : ℕ} (hm : 1 ≤ m) {c : Fin m → ℝ} {j : Fin m}
    (hj : ∀ i ≠ j, c j < c i) : clockArgmin m hm c = j := by
  have hj_mem : j ∈ Finset.univ.filter fun k : Fin m ↦ ∀ i : Fin m, c k ≤ c i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦
      if h : i = j then h ▸ le_rfl else (hj i h).le⟩
  have hsub : (Finset.univ.filter fun k : Fin m ↦ ∀ i : Fin m, c k ≤ c i) = {j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hk ↦ ?_, fun hk ↦ hk ▸ (Finset.mem_filter.mp hj_mem).2⟩
    by_contra hkj
    exact not_lt_of_ge (hk j) (hj k hkj)
  rw [clockArgmin]
  simp [hsub]

private lemma measurable_clockMin (m : ℕ) (hm : 1 ≤ m) : Measurable (clockMin m hm) := by
  let _inst : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hfun : clockMin m hm = fun c ↦ ⨅ i : Fin m, c i := by
    ext c
    exact Finset.inf'_univ_eq_ciInf c
  rw [hfun]
  exact Measurable.iInf fun i ↦ measurable_pi_apply i

private lemma measurable_clockArgmin (m : ℕ) (hm : 1 ≤ m) : Measurable (clockArgmin m hm) := by
  refine measurable_to_countable' fun j ↦ ?_
  have hset : clockArgmin m hm ⁻¹' ({j} : Set (Fin m)) =
      (⋂ i : Fin m, {c : Fin m → ℝ | c j ≤ c i}) ∩
        (⋂ i ∈ Finset.univ.filter (· < j), ⋃ k : Fin m, {c : Fin m → ℝ | c k < c i}) := by
    ext c
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iUnion]
    constructor
    · intro h
      have hmem := Finset.min'_mem
        (Finset.univ.filter fun a : Fin m ↦ ∀ b : Fin m, c a ≤ c b) (exists_clock_min m hm c)
      rw [show (Finset.univ.filter fun a : Fin m ↦ ∀ b : Fin m, c a ≤ c b).min' _ = j from h]
        at hmem
      refine ⟨(Finset.mem_filter.mp hmem).2, fun i hij ↦ ?_⟩
      by_contra! hall
      have hi_mem : i ∈ Finset.univ.filter fun a : Fin m ↦ ∀ b : Fin m, c a ≤ c b :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩
      have hle := Finset.min'_le _ i hi_mem
      change clockArgmin m hm c ≤ i at hle
      rw [h] at hle
      exact not_lt_of_ge hle hij
    · rintro ⟨hj_min, hlt⟩
      refine le_antisymm (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_min⟩))
        ?_
      by_contra! hlt_min
      have hmem := (Finset.mem_filter.mp (Finset.min'_mem
        (Finset.univ.filter fun a : Fin m ↦ ∀ b : Fin m, c a ≤ c b)
        (exists_clock_min m hm c))).2
      rcases hlt (clockArgmin m hm c) hlt_min with ⟨k, hk⟩
      exact not_lt_of_ge (hmem k) hk
  rw [hset]
  refine (MeasurableSet.iInter fun i ↦
    measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)).inter ?_
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iUnion fun k ↦ measurableSet_lt (measurable_pi_apply k) (measurable_pi_apply i)

private lemma ae_pos_pi_expMeasure (m : ℕ) :
    ∀ᵐ c ∂(Measure.pi fun _ : Fin m ↦ ProbabilityTheory.expMeasure 1), ∀ i : Fin m, 0 < c i := by
  let _instE : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have hpre : {c : Fin m → ℝ | ¬ 0 < c i} = (Function.eval i) ⁻¹' (Set.Ioi (0 : ℝ))ᶜ := rfl
  rw [hpre, (measurePreserving_eval _ i).measure_preimage
    measurableSet_Ioi.compl.nullMeasurableSet]
  have hcompl : (Set.Ioi (0 : ℝ))ᶜ = {x : ℝ | ¬ 0 < x} := rfl
  rw [hcompl, ← ae_iff]
  exact TauCeti.Probability.ae_pos_expMeasure 1

private lemma ae_injective_pi_expMeasure (m : ℕ) :
    ∀ᵐ c ∂(Measure.pi fun _ : Fin m ↦ ProbabilityTheory.expMeasure 1),
      Function.Injective c := by
  let ν : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ ProbabilityTheory.expMeasure 1
  let _instE : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  rw [ae_iff]
  have hsub : {c : Fin m → ℝ | ¬ Function.Injective c} =
      ⋃ i : Fin m, ⋃ j ∈ ((Finset.univ.erase i : Finset (Fin m)) : Set (Fin m)),
        {c : Fin m → ℝ | c i = c j} := by
    ext c
    simp only [Set.mem_ofPred_eq, Function.Injective, not_forall, Set.mem_iUnion,
      Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true, exists_prop]
    exact ⟨fun ⟨i, j, hij, hne⟩ ↦ ⟨i, j, Ne.symm hne, hij⟩,
      fun ⟨i, j, hji, hij⟩ ↦ ⟨i, j, hij, Ne.symm hji⟩⟩
  rw [hsub, measure_iUnion_null_iff]
  intro i
  rw [measure_biUnion_null_iff (Finset.countable_toSet _)]
  intro j hj
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hmp : MeasurePreserving (fun c : Fin m → ℝ ↦ (c i, c j)) ν
      ((ProbabilityTheory.expMeasure 1).prod (ProbabilityTheory.expMeasure 1)) :=
    TauCeti.measurePreserving_eval_pair _ hij
  have hm_eq : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hpre : {c : Fin m → ℝ | c i = c j} =
      (fun c : Fin m → ℝ ↦ (c i, c j)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
  rw [hpre, hmp.measure_preimage hm_eq.nullMeasurableSet, Measure.prod_apply hm_eq]
  have hzero : ∀ x : ℝ,
      ProbabilityTheory.expMeasure 1 (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x ↦ by
    have hs : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
    rw [hs, measure_singleton]
  simp_rw [hzero]
  simp

private lemma hasLaw_clockMin {m : ℕ} (hm : 1 ≤ m) :
    HasLaw (clockMin m hm) (ProbabilityTheory.expMeasure (m : ℝ))
      (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.expMeasure 1) := by
  let _inst : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let _instE : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have hindep : iIndepFun (fun (i : Fin m) (c : Fin m → ℝ) ↦ c i)
      (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hlaw : ∀ i : Fin m, HasLaw (fun c : Fin m → ℝ ↦ c i)
      (ProbabilityTheory.expMeasure 1)
      (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.expMeasure 1) :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hmin := TauCeti.Probability.hasLaw_min_iid_expMeasure zero_lt_one hindep hlaw
  rw [Fintype.card_fin, mul_one] at hmin
  change HasLaw (fun c ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ c i)
    (ProbabilityTheory.expMeasure (m : ℝ))
    (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.expMeasure 1)
  exact hmin

private lemma pi_expMeasure_clockMin_le_and_argmin {m : ℕ} (hm : 1 ≤ m) (j : Fin m) {s : ℝ}
    (hs : 0 ≤ s) :
    (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.expMeasure 1).real
      {c : Fin m → ℝ | clockMin m hm c ≤ s ∧ clockArgmin m hm c = j} =
      (m : ℝ)⁻¹ * (1 - Real.exp (-((m : ℝ) * s))) := by
  let ν : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ ProbabilityTheory.expMeasure 1
  let _instE : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have heq_idx : ∀ k : Fin m,
      ν {c : Fin m → ℝ | clockMin m hm c ≤ s ∧ clockArgmin m hm c = k} =
        ν {c : Fin m → ℝ | clockMin m hm c ≤ s ∧ clockArgmin m hm c = j} := fun k ↦ by
    let σ : Equiv.Perm (Fin m) := Equiv.swap j k
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) σ
    have he_app : ∀ (c : Fin m → ℝ) (i : Fin m), e c (σ i) = c i := fun c i ↦
      MeasurableEquiv.piCongrLeft_apply_apply σ (β := fun _ : Fin m ↦ ℝ) c i
    have he_symm : ∀ (c : Fin m → ℝ) (i : Fin m), e c i = c (σ.symm i) := fun c i ↦ by
      simpa using he_app c (σ.symm i)
    have hmp : MeasurePreserving e ν ν :=
      MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin m ↦ ProbabilityTheory.expMeasure 1) σ
    have hmin_e : ∀ c : Fin m → ℝ, clockMin m hm (e c) = clockMin m hm c := fun c ↦ by
      let _instF : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      refine le_antisymm ?_ ?_
      · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
        rw [← he_app c i]
        exact Finset.inf'_le (e c) (Finset.mem_univ (σ i))
      · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
        rw [he_symm c i]
        exact Finset.inf'_le c (Finset.mem_univ (σ.symm i))
    have hinj_e : ∀ c : Fin m → ℝ, Function.Injective (e c) ↔ Function.Injective c := fun c ↦ by
      constructor
      · intro he a b hab
        exact σ.injective (he (by rw [he_app, he_app]; exact hab))
      · intro hc a b hab
        rw [he_symm, he_symm] at hab
        exact σ.symm.injective (hc hab)
    have harg_e : ∀ {c : Fin m → ℝ}, Function.Injective c →
        (clockArgmin m hm (e c) = j ↔ clockArgmin m hm c = k) := by
      intro c hc
      have he_inj : Function.Injective (e c) := (hinj_e c).mpr hc
      have hjk : e c j = c k := by simpa [σ] using he_app c k
      constructor
      · intro hj_eq
        refine clockArgmin_eq_of_strict hm fun i hik ↦ ?_
        have hne : σ i ≠ j := fun h ↦ hik (by simpa [σ] using congrArg σ.symm h)
        have hlt : e c j < e c (σ i) := lt_of_le_of_ne
          (hj_eq ▸ clockArgmin_le m hm (e c) (σ i)) fun h ↦ hne (he_inj h).symm
        rwa [hjk, he_app] at hlt
      · intro hk_eq
        refine clockArgmin_eq_of_strict hm fun i hij ↦ ?_
        have hne : σ.symm i ≠ k := fun h ↦ hij (by simpa [σ] using congrArg σ h)
        have hlt : c k < c (σ.symm i) := lt_of_le_of_ne
          (hk_eq ▸ clockArgmin_le m hm c (σ.symm i)) fun h ↦ hne (hc h).symm
        rwa [← hjk, ← he_symm c i] at hlt
    have hset_k : {c : Fin m → ℝ | clockMin m hm c ≤ s ∧ clockArgmin m hm c = k} =ᵐ[ν]
        {c : Fin m → ℝ | Function.Injective c ∧ clockMin m hm c ≤ s ∧ clockArgmin m hm c = k} :=
      by filter_upwards [ae_injective_pi_expMeasure m] with c hc; simp [hc]
    have hset_j : {c : Fin m → ℝ | clockMin m hm c ≤ s ∧ clockArgmin m hm c = j} =ᵐ[ν]
        {c : Fin m → ℝ | Function.Injective c ∧ clockMin m hm c ≤ s ∧ clockArgmin m hm c = j} :=
      by filter_upwards [ae_injective_pi_expMeasure m] with c hc; simp [hc]
    have hpre : {c : Fin m → ℝ |
        Function.Injective c ∧ clockMin m hm c ≤ s ∧ clockArgmin m hm c = k} =
        e ⁻¹' {c : Fin m → ℝ |
          Function.Injective c ∧ clockMin m hm c ≤ s ∧ clockArgmin m hm c = j} := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hinj_e, hmin_e]
      exact ⟨fun ⟨hc, hle, hk'⟩ ↦ ⟨hc, hle, (harg_e hc).mpr hk'⟩,
        fun ⟨hc, hle, hj'⟩ ↦ ⟨hc, hle, (harg_e hc).mp hj'⟩⟩
    have hm_j : MeasurableSet {c : Fin m → ℝ | clockMin m hm c ≤ s ∧ clockArgmin m hm c = j} :=
      (measurableSet_le (measurable_clockMin m hm) measurable_const).inter
        ((measurable_clockArgmin m hm) (measurableSet_singleton j))
    have hnull_j : NullMeasurableSet {c : Fin m → ℝ |
        Function.Injective c ∧ clockMin m hm c ≤ s ∧ clockArgmin m hm c = j} ν :=
      hm_j.nullMeasurableSet.congr hset_j
    rw [measure_congr hset_k, measure_congr hset_j, hpre, hmp.measure_preimage hnull_j]
  have hpart : {c : Fin m → ℝ | clockMin m hm c ≤ s} =
      ⋃ k ∈ (Finset.univ : Finset (Fin m)),
        {c : Fin m → ℝ | clockMin m hm c ≤ s ∧ clockArgmin m hm c = k} := by
    ext c; simp
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m))
      (fun k ↦ {c : Fin m → ℝ | clockMin m hm c ≤ s ∧ clockArgmin m hm c = k}) := by
    intro k₁ _ k₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    exact fun c h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hmeas_piece : ∀ k : Fin m,
      MeasurableSet {c : Fin m → ℝ | clockMin m hm c ≤ s ∧ clockArgmin m hm c = k} := fun k ↦
    (measurableSet_le (measurable_clockMin m hm) measurable_const).inter
      ((measurable_clockArgmin m hm) (measurableSet_singleton k))
  have hsum : ν.real {c : Fin m → ℝ | clockMin m hm c ≤ s} =
      (m : ℝ) * ν.real {c : Fin m → ℝ | clockMin m hm c ≤ s ∧ clockArgmin m hm c = j} := by
    rw [hpart, measureReal_biUnion_finset hdisj (fun k _ ↦ hmeas_piece k)]
    have hcongr : ∀ k ∈ (Finset.univ : Finset (Fin m)),
        ν.real {c : Fin m → ℝ | clockMin m hm c ≤ s ∧ clockArgmin m hm c = k} =
          ν.real {c : Fin m → ℝ | clockMin m hm c ≤ s ∧ clockArgmin m hm c = j} :=
      fun k _ ↦ congrArg ENNReal.toReal (heq_idx k)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hmin_law := hasLaw_clockMin hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let _instEm : IsProbabilityMeasure (ProbabilityTheory.expMeasure (m : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hm_pos
  have hcdf : ν.real {c : Fin m → ℝ | clockMin m hm c ≤ s} = 1 - Real.exp (-((m : ℝ) * s)) := by
    change (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.expMeasure 1).real
      {c : Fin m → ℝ | clockMin m hm c ≤ s} = _
    rw [Measure.real_def, hmin_law.measure_eq (p := (· ≤ s)) measurableSet_Iic, ← Measure.real_def]
    change (ProbabilityTheory.expMeasure (m : ℝ)).real (Set.Iic s) = _
    rw [← ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_expMeasure_eq hm_pos s,
      ite_eq_left hs]
  rw [hcdf] at hsum
  exact eq_inv_mul_iff_mul_eq₀ hm_pos.ne' |>.mpr hsum.symm

/-- First coalescence time `\tau_1 = \min_i \omega.2(i)` on `CoalescentSpace n` (`2 ≤ n`). -/
noncomputable def firstCoalescentTime (n : ℕ) (hn : 2 ≤ n) (ω : CoalescentSpace n) : ℝ :=
  clockMin (n - 1) (by omega) ω.2

/-- Edge index achieving the minimum clock time on `CoalescentSpace n` (`2 ≤ n`). -/
noncomputable def firstCoalescentIndex (n : ℕ) (hn : 2 ≤ n) (ω : CoalescentSpace n) :
    Fin (n - 1) :=
  clockArgmin (n - 1) (by omega) ω.2

/-- Selected tree-edge pair in `OneCutSpace n` corresponding to `firstCoalescentIndex n hn ω`. -/
noncomputable def firstCoalescentCut (n : ℕ) (hn : 2 ≤ n) (ω : CoalescentSpace n) :
    OneCutSpace n :=
  (oneCutEquivProdFin (by omega)).symm (ω.1, firstCoalescentIndex n hn ω)

/-- Partition of `[n]` immediately after the first coalescing event (`2 ≤ n`). -/
noncomputable def firstCoalescentPartition (n : ℕ) (hn : 2 ≤ n) (ω : CoalescentSpace n) :
    Finpartition (Finset.univ : Finset (Set.Icc 1 n)) :=
  let cut := firstCoalescentCut n hn ω
  singleMergePartition n (coalescentMergedBlock n (by omega) cut.1.1 cut.1.2)
    (coalescentMergedBlock_nonempty (by omega) cut.1.1 cut.1.2)

/-- Continuous-time partition state at time `s` after at most one coalescence (`2 ≤ n`):
`⊥` before `firstCoalescentTime` and `firstCoalescentPartition` thereafter. -/
noncomputable def firstStepCoalescentAt (n : ℕ) (hn : 2 ≤ n) (s : ℝ) (ω : CoalescentSpace n) :
    Finpartition (Finset.univ : Finset (Set.Icc 1 n)) :=
  if s < firstCoalescentTime n hn ω then ⊥ else firstCoalescentPartition n hn ω

/-- `firstCoalescentTime n hn` is measurable on `CoalescentSpace n`. -/
theorem measurable_firstCoalescentTime {n : ℕ} (hn : 2 ≤ n) :
    Measurable (firstCoalescentTime n hn) :=
  (measurable_clockMin (n - 1) (by omega)).comp measurable_snd

/-- `firstCoalescentIndex n hn` is measurable on `CoalescentSpace n`. -/
theorem measurable_firstCoalescentIndex {n : ℕ} (hn : 2 ≤ n) :
    Measurable (firstCoalescentIndex n hn) :=
  (measurable_clockArgmin (n - 1) (by omega)).comp measurable_snd

private lemma ae_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {P : β → Prop} (hP : ∀ᵐ y ∂ν, P y) : ∀ᵐ p ∂(μ.prod ν), P p.2 := by
  rw [ae_iff] at hP ⊢
  have hset : {p : α × β | ¬ P p.2} = Set.univ ×ˢ {y : β | ¬ P y} := by
    ext ⟨a, b⟩; simp
  rw [hset, Measure.prod_prod, hP, mul_zero]

/-- Almost surely under `coalescentMeasure n`, all `n - 1` edge clocks are positive. -/
theorem ae_pos_coalescentClocks (n : ℕ) :
    ∀ᵐ ω ∂coalescentMeasure n, ∀ i : Fin (n - 1), 0 < ω.2 i := by
  let _instE : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  rw [coalescentMeasure_def]
  exact ae_snd_prod (ae_pos_pi_expMeasure (n - 1))

/-- Almost surely under `coalescentMeasure n`, all `n - 1` edge clocks are distinct. -/
theorem ae_injective_coalescentClocks (n : ℕ) :
    ∀ᵐ ω ∂coalescentMeasure n, Function.Injective ω.2 := by
  let _instE : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  rw [coalescentMeasure_def]
  exact ae_snd_prod (ae_injective_pi_expMeasure (n - 1))

/-- Almost surely under `coalescentMeasure n` (`2 ≤ n`), `0 < firstCoalescentTime n hn ω`. -/
theorem ae_pos_firstCoalescentTime {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ ω ∂coalescentMeasure n, 0 < firstCoalescentTime n hn ω := by
  filter_upwards [ae_pos_coalescentClocks n] with ω hpos
  rw [firstCoalescentTime, clockMin, Finset.lt_inf'_iff]
  exact fun i _ ↦ hpos i

/-- Survival probability of the first coalescent event: for `2 ≤ n` and `s ≥ 0`,
`P(firstCoalescentTime > s) = exp(-(n - 1) * s)`. -/
theorem coalescentMeasure_real_lt_firstCoalescentTime {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    (coalescentMeasure n).real {ω : CoalescentSpace n | s < firstCoalescentTime n hn ω} =
      Real.exp (-(((n : ℝ) - 1) * s)) := by
  let _instR : IsProbabilityMeasure (rrtMeasure n) := isProbabilityMeasure_rrtMeasure (by omega)
  let _instE : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have hprod : {ω : CoalescentSpace n | s < firstCoalescentTime n hn ω} =
      Set.univ ×ˢ {c : Fin (n - 1) → ℝ | s < clockMin (n - 1) (by omega) c} := by
    ext ⟨t, c⟩; simp [firstCoalescentTime]
  rw [hprod, coalescentMeasure_def, Measure.real_def, Measure.prod_prod, measure_univ, one_mul,
    ← Measure.real_def]
  have hmin_law := hasLaw_clockMin (m := n - 1) (by omega)
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Measure.real_def, hmin_law.measure_eq (p := (s < ·)) measurableSet_Ioi, ← Measure.real_def]
  change (ProbabilityTheory.expMeasure ((n - 1 : ℕ) : ℝ)).real (Set.Ioi s) = _
  rw [TauCeti.Probability.measureReal_Ioi_expMeasure hm_pos s, ite_eq_left hs,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

/-- Probability of no coalescence by time `s ≥ 0`:
`P(firstStepCoalescentAt s = ⊥) = exp(-(n - 1) * s)`. -/
theorem coalescentMeasure_real_firstStepCoalescentAt_eq_bot {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs : 0 ≤ s) :
    (coalescentMeasure n).real {ω : CoalescentSpace n | firstStepCoalescentAt n hn s ω = ⊥} =
      Real.exp (-(((n : ℝ) - 1) * s)) := by
  have hev : {ω : CoalescentSpace n | firstStepCoalescentAt n hn s ω = ⊥} =
      {ω : CoalescentSpace n | s < firstCoalescentTime n hn ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, firstStepCoalescentAt]
    split_ifs with hlt
    · simp [hlt]
    · simp only [hlt]
      exact iff_of_false
        (singleMergePartition_ne_bot (coalescentMergedBlock_nonempty (by omega) _ _)
          (two_le_card_coalescentMergedBlock hn (firstCoalescentCut n hn ω).2)) id
  rw [hev, coalescentMeasure_real_lt_firstCoalescentTime hn hs]

/-- Joint probability that the first coalescence occurs by time `s ≥ 0` and merges `L`
(`2 ≤ L.card`): `(1 - exp(-(n - 1) * s)) * P_{oneCut}(coalescentMergedBlock = L)`. -/
theorem coalescentMeasure_real_firstCoalescentPartition_eq {n : ℕ} (hn : 2 ≤ n)
    {L : Finset (Set.Icc 1 n)} (hL : L.Nonempty) (hL2 : 2 ≤ L.card) {s : ℝ} (hs : 0 ≤ s) :
    (coalescentMeasure n).real {ω : CoalescentSpace n |
      firstCoalescentTime n hn ω ≤ s ∧
        firstCoalescentPartition n hn ω = singleMergePartition n L hL} =
      (1 - Real.exp (-(((n : ℝ) - 1) * s))) *
        (oneCutMeasure n).real {p : OneCutSpace n |
          coalescentMergedBlock n (by omega) p.1.1 p.1.2 = L} := by
  classical
  let _instR : IsProbabilityMeasure (rrtMeasure n) := isProbabilityMeasure_rrtMeasure (by omega)
  let _instE : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  let _instP : IsProbabilityMeasure (coalescentMeasure n) :=
    isProbabilityMeasure_coalescentMeasure (by omega)
  let F : Finset (RecursiveTree n × Fin (n - 1)) :=
    Finset.univ.filter fun q ↦
      coalescentMergedBlock n (by omega)
        ((oneCutEquivProdFin (by omega)).symm q).1.1
        ((oneCutEquivProdFin (by omega)).symm q).1.2 = L
  have hevent : {ω : CoalescentSpace n |
      firstCoalescentTime n hn ω ≤ s ∧
        firstCoalescentPartition n hn ω = singleMergePartition n L hL} =
      ⋃ q ∈ F, ({q.1} : Set (RecursiveTree n)) ×ˢ
        {c : Fin (n - 1) → ℝ | clockMin (n - 1) (by omega) c ≤ s ∧
          clockArgmin (n - 1) (by omega) c = q.2} := by
    ext ⟨t, c⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff,
      exists_prop, Prod.exists]
    rw [eq_comm, firstCoalescentPartition, singleMergePartition_eq_iff hL _ hL2]
    constructor
    · rintro ⟨hle, hblk⟩
      have hmem : (t, clockArgmin (n - 1) (by omega) c) ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblk.symm⟩
      exact ⟨t, clockArgmin (n - 1) (by omega) c, hmem, rfl, hle, rfl⟩
    · rintro ⟨t', j, hmem, rfl, hle, hj⟩
      refine ⟨hle, ?_⟩
      have hblk := (Finset.mem_filter.mp hmem).2
      change L = coalescentMergedBlock n (by omega) (firstCoalescentCut n hn (t, c)).1.1
        (firstCoalescentCut n hn (t, c)).1.2
      simpa [firstCoalescentCut, firstCoalescentIndex, hj] using hblk.symm
  have hdisj : Set.PairwiseDisjoint (F : Set (RecursiveTree n × Fin (n - 1)))
      (fun q ↦ ({q.1} : Set (RecursiveTree n)) ×ˢ
        {c : Fin (n - 1) → ℝ | clockMin (n - 1) (by omega) c ≤ s ∧
          clockArgmin (n - 1) (by omega) c = q.2}) := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨t, c⟩ ⟨ht1, _, hc1⟩ ⟨ht2, _, hc2⟩
    exact hne (Prod.ext (ht1.symm.trans ht2) (hc1.symm.trans hc2))
  have hmeas_piece : ∀ q ∈ F, MeasurableSet
      (({q.1} : Set (RecursiveTree n)) ×ˢ
        {c : Fin (n - 1) → ℝ | clockMin (n - 1) (by omega) c ≤ s ∧
          clockArgmin (n - 1) (by omega) c = q.2}) := fun q _ ↦
    (measurableSet_singleton q.1).prod
      ((measurableSet_le (measurable_clockMin (n - 1) (by omega)) measurable_const).inter
        ((measurable_clockArgmin (n - 1) (by omega)) (measurableSet_singleton q.2)))
  rw [hevent, measureReal_biUnion_finset hdisj hmeas_piece]
  have hterm : ∀ q ∈ F,
      (coalescentMeasure n).real
        (({q.1} : Set (RecursiveTree n)) ×ˢ
          {c : Fin (n - 1) → ℝ | clockMin (n - 1) (by omega) c ≤ s ∧
            clockArgmin (n - 1) (by omega) c = q.2}) =
        ((n - 1)! : ℝ)⁻¹ * (((n : ℝ) - 1)⁻¹ * (1 - Real.exp (-(((n : ℝ) - 1) * s)))) := by
    intro q _
    rw [coalescentMeasure_def, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← Measure.real_def, ← Measure.real_def, rrtMeasure_singleton (by omega) q.1,
      pi_expMeasure_clockMin_le_and_argmin (by omega) q.2 hs,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard_eq : F.card =
      {p : OneCutSpace n | coalescentMergedBlock n (by omega) p.1.1 p.1.2 = L}.ncard := by
    have hfin : {p : OneCutSpace n | coalescentMergedBlock n (by omega) p.1.1 p.1.2 = L} =
        ((Finset.univ.filter fun p : OneCutSpace n ↦
          coalescentMergedBlock n (by omega) p.1.1 p.1.2 = L) : Set (OneCutSpace n)) := by
      ext p; simp
    rw [hfin, Set.ncard_coe_finset]
    refine Finset.card_bij (fun q _ ↦ (oneCutEquivProdFin (by omega)).symm q) ?_ ?_ ?_
    · intro q hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
    · intro _ _ _ _ h; exact (oneCutEquivProdFin (by omega)).symm.injective h
    · intro p hp
      refine ⟨oneCutEquivProdFin (by omega) p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (oneCutEquivProdFin (by omega)).symm_apply_apply p⟩
      simpa using (Finset.mem_filter.mp hp).2
  have hfac : ((n - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [hcard_eq, oneCutMeasure_real_eq_ncard_div hn]
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  field_simp

/-- Transition probability by time `s ≥ 0` for `firstStepCoalescentAt n hn s`:
`P(firstStepCoalescentAt s = singleMergePartition n L hL) =
(1 - exp(-(n - 1) * s)) * P(block = L)`. -/
theorem coalescentMeasure_real_firstStepCoalescentAt_eq {n : ℕ} (hn : 2 ≤ n)
    {L : Finset (Set.Icc 1 n)} (hL : L.Nonempty) (hL2 : 2 ≤ L.card) {s : ℝ} (hs : 0 ≤ s) :
    (coalescentMeasure n).real
      {ω : CoalescentSpace n | firstStepCoalescentAt n hn s ω = singleMergePartition n L hL} =
      (1 - Real.exp (-(((n : ℝ) - 1) * s))) *
        (oneCutMeasure n).real {p : OneCutSpace n |
          coalescentMergedBlock n (by omega) p.1.1 p.1.2 = L} := by
  have hev :
      {ω : CoalescentSpace n | firstStepCoalescentAt n hn s ω = singleMergePartition n L hL} =
        {ω : CoalescentSpace n |
          firstCoalescentTime n hn ω ≤ s ∧
            firstCoalescentPartition n hn ω = singleMergePartition n L hL} := by
    ext ω
    simp only [Set.mem_ofPred_eq, firstStepCoalescentAt]
    split_ifs with hlt
    · have hne : (⊥ : Finpartition (Finset.univ : Finset (Set.Icc 1 n))) ≠
          singleMergePartition n L hL :=
        (singleMergePartition_ne_bot hL hL2).symm
      simp [hne, not_le_of_gt hlt]
    · simp [le_of_not_gt hlt]
  rw [hev, coalescentMeasure_real_firstCoalescentPartition_eq hn hL hL2 hs]

private lemma hasDerivWithinAt_one_sub_exp_mul (a c : ℝ) :
    HasDerivWithinAt (fun s : ℝ ↦ (1 - Real.exp (-(a * s))) * c) (a * c) (Set.Ici 0) 0 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -(a * s)) (-a) 0 := by
    have hmul : HasDerivAt (fun s : ℝ ↦ (-a) * s) (-a) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-a)
    refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by ring)
  have hform : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-(a * s))) * c) (a * c) 0 := by
    simpa [sub_mul] using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hlin.exp).mul_const c
  exact hform.hasDerivWithinAt

/-- Right derivative at `s = 0⁺` of the joint coalescence probability up to time `s`. -/
theorem hasDerivWithinAt_firstCoalescent_subset {n : ℕ} (hn : 2 ≤ n)
    {L : Finset (Set.Icc 1 n)} (hL : L.Nonempty) (hL2 : 2 ≤ L.card) :
    HasDerivWithinAt
      (fun s : ℝ ↦ (coalescentMeasure n).real {ω : CoalescentSpace n |
        firstCoalescentTime n hn ω ≤ s ∧
          firstCoalescentPartition n hn ω = singleMergePartition n L hL})
      (((n : ℝ) - 1) * (oneCutMeasure n).real {p : OneCutSpace n |
        coalescentMergedBlock n (by omega) p.1.1 p.1.2 = L})
      (Set.Ici 0) 0 := by
  refine (hasDerivWithinAt_one_sub_exp_mul ((n : ℝ) - 1) _).congr (fun s hs ↦ ?_) ?_
  · exact coalescentMeasure_real_firstCoalescentPartition_eq hn hL hL2 hs
  · exact coalescentMeasure_real_firstCoalescentPartition_eq hn hL hL2 le_rfl

/-- Right derivative at `s = 0⁺` of the continuous-time coalescent transition probability
`s ↦ P(firstStepCoalescentAt n hn s = singleMergePartition n L hL)`. -/
theorem hasDerivWithinAt_firstStepCoalescentAt_subset {n : ℕ} (hn : 2 ≤ n)
    {L : Finset (Set.Icc 1 n)} (hL : L.Nonempty) (hL2 : 2 ≤ L.card) :
    HasDerivWithinAt
      (fun s : ℝ ↦ (coalescentMeasure n).real
        {ω : CoalescentSpace n | firstStepCoalescentAt n hn s ω = singleMergePartition n L hL})
      (((n : ℝ) - 1) * (oneCutMeasure n).real {p : OneCutSpace n |
        coalescentMergedBlock n (by omega) p.1.1 p.1.2 = L})
      (Set.Ici 0) 0 := by
  refine (hasDerivWithinAt_one_sub_exp_mul ((n : ℝ) - 1) _).congr (fun s hs ↦ ?_) ?_
  · exact coalescentMeasure_real_firstStepCoalescentAt_eq hn hL hL2 hs
  · exact coalescentMeasure_real_firstStepCoalescentAt_eq hn hL hL2 le_rfl

/-! ### 3. Transition Rates and Proposition 4.1 (`\eqref{eq1}` & `\eqref{eq2}`) -/

/-- Instantaneous right-derivative transition rate at `s = 0⁺` for merging the subset `L ⊆ [n]`
in the continuous-time degree-biased coalescent (`2 ≤ n`, `L.Nonempty`). -/
noncomputable def coalescentBlockRate (n : ℕ) (L : Finset (Set.Icc 1 n)) : ℝ :=
  if h : 2 ≤ n ∧ L.Nonempty then
    derivWithin (fun s : ℝ ↦ (coalescentMeasure n).real
      {ω : CoalescentSpace n | firstStepCoalescentAt n h.1 s ω = singleMergePartition n L h.2})
      (Set.Ici 0) 0
  else 0

/-- Exact formula for `coalescentBlockRate n L` in terms of `oneCutMeasure n` (`2 ≤ n`,
`2 ≤ L.card`). -/
theorem coalescentBlockRate_eq_mul_oneCutMeasure {n : ℕ} (hn : 2 ≤ n)
    {L : Finset (Set.Icc 1 n)} (hL2 : 2 ≤ L.card) :
    coalescentBlockRate n L =
      ((n : ℝ) - 1) * (oneCutMeasure n).real {p : OneCutSpace n |
        coalescentMergedBlock n (by omega) p.1.1 p.1.2 = L} := by
  have hL : L.Nonempty := Finset.card_pos.mp (by omega)
  rw [coalescentBlockRate, dite_eq_left ⟨hn, hL⟩]
  exact (hasDerivWithinAt_firstStepCoalescentAt_subset hn hL hL2).derivWithin
    (uniqueDiffWithinAt_Ici 0)

/-- Instantaneous coalescent rate `\lambda'_{n,k}` extracted at `s = 0⁺` on the canonical
`k`-element block `{1, …, k} ⊆ [n]` (`2 ≤ k ≤ n`). -/
noncomputable def degreeBiasedCoalescentRate (n k : ℕ) : ℝ :=
  if 2 ≤ n ∧ 2 ≤ k ∧ k ≤ n then
    coalescentBlockRate n (Finset.univ.filter fun x : Set.Icc 1 n ↦ x.1 ≤ k)
  else 0

private lemma card_canonicalSubset {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun x : Set.Icc 1 n ↦ x.1 ≤ k).card = k := by
  have hcard : (Finset.Icc 1 k).card = k := by simp
  conv_rhs => rw [← hcard]
  refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_Icc.mpr ⟨x.2.1, (Finset.mem_filter.mp hx).2⟩
  · intro x₁ _ x₂ _ h
    exact Subtype.ext h
  · intro a ha
    have ha' := Finset.mem_Icc.mp ha
    exact ⟨⟨a, Set.mem_Icc.mpr ⟨ha'.1, ha'.2.trans hk⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'.2⟩, rfl⟩

/-- Every `2`-subset merges with rate `0` when `3 ≤ n` (every degree-biased cut merges at least `3`
vertices). -/
theorem coalescentBlockRate_eq_zero_of_card_two {n : ℕ} (hn : 3 ≤ n)
    {L : Finset (Set.Icc 1 n)} (hL : L.card = 2) : coalescentBlockRate n L = 0 := by
  rw [coalescentBlockRate_eq_mul_oneCutMeasure (by omega) (by omega)]
  have hemp : {p : OneCutSpace n | coalescentMergedBlock n (by omega) p.1.1 p.1.2 = L} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro heq
    have h3 := three_le_card_coalescentMergedBlock hn p.2
    rw [heq, hL] at h3
    omega
  rw [hemp, measureReal_empty, mul_zero]

/-- In particular, `\lambda'_{n, 2} = 0` for `3 ≤ n`. -/
@[simp] theorem degreeBiasedCoalescentRate_two {n : ℕ} (hn : 3 ≤ n) :
    degreeBiasedCoalescentRate n 2 = 0 := by
  rw [degreeBiasedCoalescentRate, ite_eq_left ⟨by omega, le_rfl, by omega⟩]
  exact coalescentBlockRate_eq_zero_of_card_two hn (card_canonicalSubset (by omega))

/-- Proposition 4.1 (`\eqref{eq1}`): for `3 ≤ k < n` and EVERY `k`-element subset `L ⊆ [n]`, the
right derivative at `s = 0⁺` of the probability that `firstStepCoalescentAt` merges `L` equals
`\frac{(n - k)! (k - 2)!}{(n - 1)!} H_{k - 2}`, independent of `L`. -/
theorem hasDerivWithinAt_coalescent_subset_of_lt {n k : ℕ} (hk : 3 ≤ k) (hkn : k < n)
    {L : Finset (Set.Icc 1 n)} (hL : L.card = k) (hL_ne : L.Nonempty) :
    HasDerivWithinAt
      (fun s : ℝ ↦ (coalescentMeasure n).real
        {ω : CoalescentSpace n | firstStepCoalescentAt n (by omega) s ω =
          singleMergePartition n L hL_ne})
      (((n - k)! : ℝ) * ((k - 2)! : ℝ) / ((n - 1)! : ℝ) * (harmonic (k - 2) : ℝ))
      (Set.Ici 0) 0 := by
  have hder := hasDerivWithinAt_firstStepCoalescentAt_subset (by omega : 2 ≤ n) hL_ne (by omega)
  rw [oneCutMeasure_coalescentMergedBlock_eq_of_lt hk hkn hL] at hder
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
    linarith
  have hfac : ((n - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  convert hder using 1
  field_simp

/-- Proposition 4.1 (`\eqref{eq1}`): closed-form formula for `\lambda'_{n,k}` when `3 ≤ k < n`. -/
theorem degreeBiasedCoalescentRate_eq_of_lt {n k : ℕ} (hk : 3 ≤ k) (hkn : k < n) :
    degreeBiasedCoalescentRate n k =
      ((n - k)! : ℝ) * ((k - 2)! : ℝ) / ((n - 1)! : ℝ) * (harmonic (k - 2) : ℝ) := by
  have hk_card := card_canonicalSubset (n := n) (k := k) (by omega)
  have hne : (Finset.univ.filter fun x : Set.Icc 1 n ↦ x.1 ≤ k).Nonempty :=
    Finset.card_pos.mp (by rw [hk_card]; omega)
  rw [degreeBiasedCoalescentRate, ite_eq_left ⟨by omega, by omega, by omega⟩, coalescentBlockRate,
    dite_eq_left ⟨by omega, hne⟩]
  exact (hasDerivWithinAt_coalescent_subset_of_lt hk hkn hk_card hne).derivWithin
    (uniqueDiffWithinAt_Ici 0)

/-- Proposition 4.1 (`\eqref{eq2}`): for `2 ≤ n`, the right derivative at `s = 0⁺` of the
complete-coagulation probability `s ↦ P(firstStepCoalescentAt s = ⊤)` equals
`H_{n - 1} + \frac{H_{n - 2}}{n - 1}`. -/
theorem hasDerivWithinAt_coalescent_univ {n : ℕ} (hn : 2 ≤ n) :
    HasDerivWithinAt
      (fun s : ℝ ↦ (coalescentMeasure n).real
        {ω : CoalescentSpace n | firstStepCoalescentAt n hn s ω = ⊤})
      ((harmonic (n - 1) : ℝ) + (harmonic (n - 2) : ℝ) / ((n : ℝ) - 1))
      (Set.Ici 0) 0 := by
  let hU : (Finset.univ : Finset (Set.Icc 1 n)).Nonempty :=
    ⟨rootVertex n (by omega), Finset.mem_univ _⟩
  have hU2 : 2 ≤ (Finset.univ : Finset (Set.Icc 1 n)).card := by
    rw [Finset.card_univ, card_vertexSet]; exact hn
  have hder := hasDerivWithinAt_firstStepCoalescentAt_subset hn hU hU2
  have hfun : (fun s : ℝ ↦ (coalescentMeasure n).real
      {ω : CoalescentSpace n | firstStepCoalescentAt n hn s ω =
        singleMergePartition n Finset.univ hU}) =
      fun s : ℝ ↦ (coalescentMeasure n).real
        {ω : CoalescentSpace n | firstStepCoalescentAt n hn s ω = ⊤} := by
    funext s; congr 3; ext ω; simp [singleMergePartition_univ (by omega : 1 ≤ n)]
  rw [hfun, oneCutMeasure_coalescentMergedBlock_univ hn] at hder
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  convert hder using 1
  field_simp

/-- Proposition 4.1 (`\eqref{eq2}`): closed-form formula for `\lambda'_{n,n}` (`2 ≤ n`). -/
theorem degreeBiasedCoalescentRate_self {n : ℕ} (hn : 2 ≤ n) :
    degreeBiasedCoalescentRate n n =
      (harmonic (n - 1) : ℝ) + (harmonic (n - 2) : ℝ) / ((n : ℝ) - 1) := by
  have huniv : (Finset.univ.filter fun x : Set.Icc 1 n ↦ x.1 ≤ n) = Finset.univ := by
    ext x; simp [x.2.2]
  have hU : (Finset.univ : Finset (Set.Icc 1 n)).Nonempty :=
    ⟨rootVertex n (by omega), Finset.mem_univ _⟩
  rw [degreeBiasedCoalescentRate, ite_eq_left ⟨hn, hn, le_rfl⟩, huniv, coalescentBlockRate,
    dite_eq_left ⟨hn, hU⟩]
  have hder := hasDerivWithinAt_coalescent_univ hn
  have hfun : (fun s : ℝ ↦ (coalescentMeasure n).real
      {ω : CoalescentSpace n | firstStepCoalescentAt n hn s ω =
        singleMergePartition n Finset.univ hU}) =
      fun s : ℝ ↦ (coalescentMeasure n).real
        {ω : CoalescentSpace n | firstStepCoalescentAt n hn s ω = ⊤} := by
    funext s; congr 3; ext ω; simp [singleMergePartition_univ (by omega : 1 ≤ n)]
  rw [hfun]
  exact hder.derivWithin (uniqueDiffWithinAt_Ici 0)

/-- Exchangeability of block coalescence rates: for `2 ≤ n`, `2 ≤ k ≤ n`, and any `k`-subset `L`,
`coalescentBlockRate n L = degreeBiasedCoalescentRate n k`. -/
theorem coalescentBlockRate_eq_degreeBiasedCoalescentRate {n k : ℕ} (hn : 2 ≤ n) (hk2 : 2 ≤ k)
    (hkn : k ≤ n) {L : Finset (Set.Icc 1 n)} (hL : L.card = k) :
    coalescentBlockRate n L = degreeBiasedCoalescentRate n k := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · have hLu : L = Finset.univ := Finset.eq_univ_of_card L (by rwa [card_vertexSet])
    have huniv : (Finset.univ.filter fun x : Set.Icc 1 k ↦ x.1 ≤ k) = Finset.univ := by
      ext x; simp [x.2.2]
    rw [degreeBiasedCoalescentRate, ite_eq_left ⟨hn, hk2, le_rfl⟩, hLu, huniv]
  · rcases eq_or_lt_of_le hk2 with rfl | hk3
    · rw [coalescentBlockRate_eq_zero_of_card_two (by omega) hL,
        degreeBiasedCoalescentRate_two (by omega)]
    · have hL_ne : L.Nonempty := Finset.card_pos.mp (by omega)
      rw [coalescentBlockRate, dite_eq_left ⟨hn, hL_ne⟩,
        (hasDerivWithinAt_coalescent_subset_of_lt hk3 hlt hL hL_ne).derivWithin
          (uniqueDiffWithinAt_Ici 0),
        degreeBiasedCoalescentRate_eq_of_lt hk3 hlt]

/-- Total exit rate conservation (`3 ≤ n`): the coalescence rates over all subsets `L` of size at
least `3` sum to `n - 1`. -/
theorem sum_coalescentBlockRate_eq {n : ℕ} (hn : 3 ≤ n) :
    ∑ L ∈ Finset.univ.filter (fun L : Finset (Set.Icc 1 n) ↦ 3 ≤ L.card),
      coalescentBlockRate n L = (n : ℝ) - 1 := by
  let _instP : IsProbabilityMeasure (oneCutMeasure n) :=
    isProbabilityMeasure_oneCutMeasure (by omega)
  have hcongr : ∀ L ∈ Finset.univ.filter (fun L : Finset (Set.Icc 1 n) ↦ 3 ≤ L.card),
      coalescentBlockRate n L =
        ((n : ℝ) - 1) * (oneCutMeasure n).real {p : OneCutSpace n |
          coalescentMergedBlock n (by omega) p.1.1 p.1.2 = L} := fun L hL ↦
    coalescentBlockRate_eq_mul_oneCutMeasure (by omega)
      (le_trans (by decide : 2 ≤ 3) (Finset.mem_filter.mp hL).2)
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ.filter fun L : Finset (Set.Icc 1 n) ↦ 3 ≤ L.card) : Set (Finset (Set.Icc 1 n)))
      (fun L ↦ {p : OneCutSpace n | coalescentMergedBlock n (by omega) p.1.1 p.1.2 = L}) := by
    intro L₁ _ L₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    exact fun p h1 h2 ↦ hne (h1.symm.trans h2)
  rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_oneCutSpace _)]
  have huniv : (⋃ L ∈ Finset.univ.filter (fun L : Finset (Set.Icc 1 n) ↦ 3 ≤ L.card),
      {p : OneCutSpace n | coalescentMergedBlock n (by omega) p.1.1 p.1.2 = L}) = Set.univ := by
    ext p
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      exists_prop, Set.mem_univ, iff_true]
    exact ⟨coalescentMergedBlock n (by omega) p.1.1 p.1.2,
      three_le_card_coalescentMergedBlock hn p.2, rfl⟩
  rw [huniv, probReal_univ, mul_one]

/-- Total exit rate conservation by block size (`3 ≤ n`):
`\sum_{k=3}^n \binom{n}{k} \lambda'_{n,k} = n - 1`. -/
theorem sum_degreeBiasedCoalescentRate_eq {n : ℕ} (hn : 3 ≤ n) :
    ∑ k ∈ Finset.Icc 3 n, (n.choose k : ℝ) * degreeBiasedCoalescentRate n k = (n : ℝ) - 1 := by
  have hpart :
      (Finset.univ.filter fun L : Finset (Set.Icc 1 n) ↦ 3 ≤ L.card) =
        (Finset.Icc 3 n).biUnion fun k ↦
          Finset.univ.filter fun L : Finset (Set.Icc 1 n) ↦ L.card = k := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    exact ⟨fun h ↦ ⟨L.card, ⟨h, by simpa [card_vertexSet] using Finset.card_le_univ L⟩, rfl⟩,
      fun ⟨k, hk, hLk⟩ ↦ hLk ▸ hk.1⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 3 n : Set ℕ)
      (fun k ↦ Finset.univ.filter fun L : Finset (Set.Icc 1 n) ↦ L.card = k) := by
    intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
    intro L h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsum := sum_coalescentBlockRate_eq hn
  rw [hpart, Finset.sum_biUnion hdisj] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_bounds := Finset.mem_Icc.mp hk
  have hcongr : ∀ L ∈ (Finset.univ.filter fun L : Finset (Set.Icc 1 n) ↦ L.card = k),
      coalescentBlockRate n L = degreeBiasedCoalescentRate n k := fun L hL ↦
    coalescentBlockRate_eq_degreeBiasedCoalescentRate (by omega) (by omega) hk_bounds.2
      (Finset.mem_filter.mp hL).2
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have heqv : (Finset.univ.filter fun L : Finset (Set.Icc 1 n) ↦ L.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Set.Icc 1 n)) := by
    ext L; simp [Finset.mem_powersetCard]
  rw [heqv, Finset.card_powersetCard, Finset.card_univ, card_vertexSet]

/-! ### 4. Bolthausen–Sznitman Rates and $\Lambda$-Coalescent Consistency Failure -/

/-- Consistency equations for the merger rates of a $\Lambda$-coalescent on `ℕ`:
`\lambda_{n,k} = \lambda_{n+1,k} + \lambda_{n+1,k+1}` for all `2 ≤ k ≤ n`. -/
def IsLambdaConsistent (rate : ℕ → ℕ → ℝ) : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k ≤ n → rate n k = rate (n + 1) k + rate (n + 1) (k + 1)

/-- Canonical `b`-block merger rate of the Bolthausen–Sznitman coalescent (`\eqref{eq: BS rates}`):
`\frac{(b - k)! (k - 2)!}{(b - 1)!}` for `2 ≤ k ≤ b` (and `0` otherwise). -/
noncomputable def bolthausenSznitmanRate (b k : ℕ) : ℝ :=
  if 2 ≤ k ∧ k ≤ b then (((b - k)! : ℝ) * ((k - 2)! : ℝ)) / ((b - 1)! : ℝ) else 0

lemma bolthausenSznitmanRate_of_le {b k : ℕ} (hk : 2 ≤ k) (hkb : k ≤ b) :
    bolthausenSznitmanRate b k = (((b - k)! : ℝ) * ((k - 2)! : ℝ)) / ((b - 1)! : ℝ) := by
  rw [bolthausenSznitmanRate, ite_eq_left ⟨hk, hkb⟩]

/-- Positive sanity check: the Bolthausen–Sznitman coalescent rates satisfy `IsLambdaConsistent`. -/
theorem isLambdaConsistent_bolthausenSznitmanRate :
    IsLambdaConsistent bolthausenSznitmanRate := by
  intro n k hk hkn
  rw [bolthausenSznitmanRate_of_le hk hkn, bolthausenSznitmanRate_of_le hk (by omega),
    bolthausenSznitmanRate_of_le (by omega) (by omega)]
  have hbk : (n + 1 - k)! = (n + 1 - k) * (n - k)! := by
    rw [show n + 1 - k = (n - k) + 1 by omega, Nat.factorial_succ]
  have hk1 : (k + 1 - 2)! = (k - 1) * (k - 2)! := by
    rw [show k + 1 - 2 = (k - 2) + 1 by omega, Nat.factorial_succ]
    congr 1; omega
  have hbn : (n + 1 - 1)! = n * (n - 1)! := by
    rw [show n + 1 - 1 = n by omega]; exact (Nat.mul_factorial_pred (by omega)).symm
  have hsub_add : n + 1 - (k + 1) = n - k := by omega
  rw [hsub_add, hbk, hk1, hbn]
  push_cast
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : ((n - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hadd : (n : ℝ) = ((n + 1 - k : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n = (n + 1 - k) + (k - 1))
  field_simp
  rw [hadd]

/-- Total exit rate check for the Bolthausen–Sznitman coalescent (`2 ≤ b`):
`\sum_{k=2}^b \binom{b}{k} \lambda^{\mathrm{BS}}_{b,k} = b - 1`. -/
theorem sum_bolthausenSznitmanRate_eq {b : ℕ} (hb : 2 ≤ b) :
    ∑ k ∈ Finset.Icc 2 b, (b.choose k : ℝ) * bolthausenSznitmanRate b k = (b : ℝ) - 1 := by
  have htel : ∑ k ∈ Finset.Icc 2 b, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 - 1 / (b : ℝ) := by
    induction b, hb using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ih]
      push_cast; ring
  have hterm : ∀ k ∈ Finset.Icc 2 b,
      (b.choose k : ℝ) * bolthausenSznitmanRate b k =
        (b : ℝ) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := fun k hk ↦ by
    have hkb := Finset.mem_Icc.mp hk
    rw [bolthausenSznitmanRate_of_le hkb.1 hkb.2]
    have hchoose : (b.choose k : ℝ) * (((k ! : ℕ) : ℝ) * ((b - k)! : ℝ)) = ((b ! : ℕ) : ℝ) := by
      exact_mod_cast (by simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hkb.2)
    have hfac_b : ((b ! : ℕ) : ℝ) = (b : ℝ) * ((b - 1)! : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : b ≠ 0)).symm
    have hfac_k : ((k ! : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k - 2)! : ℝ) := by
      have hk_nat : k ! = k * ((k - 1) * (k - 2)!) := by
        rw [show k - 2 = (k - 1) - 1 by omega, Nat.mul_factorial_pred (by omega : k - 1 ≠ 0),
          Nat.mul_factorial_pred (by omega : k ≠ 0)]
      rw [hk_nat]; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
    have hf1 : ((b - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((k ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf3 : ((b - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf4 : ((k - 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkm1 : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkb.1
      linarith
    have hch_eq : (b.choose k : ℝ) =
        ((b : ℝ) * ((b - 1)! : ℝ)) /
          (((k : ℝ) * ((k : ℝ) - 1) * ((k - 2)! : ℝ)) * ((b - k)! : ℝ)) := by
      rw [← hfac_b, ← hfac_k]; exact eq_div_of_mul_eq (mul_ne_zero hf2 hf3) hchoose
    rw [hch_eq]; field_simp; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, htel, mul_sub, mul_one,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega : b ≠ 0))]

/-- Exact $\Lambda$-coalescent consistency defect (`Arxive2.tex:598-607`): for every `n ≥ 4`,
`\lambda'_{n,n} + \lambda'_{n,n-1} - \lambda'_{n-1,n-1} = \frac{1}{n - 2}`. -/
theorem degreeBiasedCoalescentRate_consistency_defect {n : ℕ} (hn : 4 ≤ n) :
    degreeBiasedCoalescentRate n n + degreeBiasedCoalescentRate n (n - 1) -
      degreeBiasedCoalescentRate (n - 1) (n - 1) = 1 / ((n : ℝ) - 2) := by
  rw [degreeBiasedCoalescentRate_self (by omega),
    degreeBiasedCoalescentRate_eq_of_lt (by omega : 3 ≤ n - 1) (by omega : n - 1 < n),
    degreeBiasedCoalescentRate_self (by omega : 2 ≤ n - 1),
    show n - (n - 1) = 1 by omega, show n - 1 - 1 = n - 2 by omega,
    show n - 1 - 2 = n - 3 by omega, Nat.factorial_one]
  have hfac : ((n - 1)! : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n - 3)! : ℝ) := by
    have hnat : (n - 1)! = (n - 1) * ((n - 2) * (n - 3)!) := by
      rw [show n - 3 = (n - 2) - 1 by omega, Nat.mul_factorial_pred (by omega : n - 2 ≠ 0),
        show n - 2 = (n - 1) - 1 by omega, Nat.mul_factorial_pred (by omega : n - 1 ≠ 0)]
    rw [hnat]; push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
    norm_num; ring
  have hharm1 : (harmonic (n - 1) : ℝ) = (harmonic (n - 2) : ℝ) + 1 / ((n : ℝ) - 1) := by
    rw [show n - 1 = (n - 2) + 1 by omega, harmonic_succ]; push_cast
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_two]; ring
  have hharm2 : (harmonic (n - 2) : ℝ) = (harmonic (n - 3) : ℝ) + 1 / ((n : ℝ) - 2) := by
    rw [show n - 2 = (n - 3) + 1 by omega, harmonic_succ]; push_cast
    rw [Nat.cast_sub (by omega : 3 ≤ n)]; norm_num; ring
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hf3 : ((n - 3)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac, hharm1, hharm2, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    show (n : ℝ) - 1 - 1 = (n : ℝ) - 2 by ring]
  field_simp; ring

/-- The consistency defect is strictly positive for every `n ≥ 4`. -/
theorem degreeBiasedCoalescentRate_consistency_defect_pos {n : ℕ} (hn : 4 ≤ n) :
    0 < degreeBiasedCoalescentRate n n + degreeBiasedCoalescentRate n (n - 1) -
      degreeBiasedCoalescentRate (n - 1) (n - 1) := by
  rw [degreeBiasedCoalescentRate_consistency_defect hn]
  have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  positivity

/-- The degree-biased coalescent rates fail `IsLambdaConsistent` and therefore cannot arise from a
$\Lambda$-coalescent on `ℕ`. -/
theorem not_isLambdaConsistent_degreeBiasedCoalescentRate :
    ¬ IsLambdaConsistent degreeBiasedCoalescentRate := by
  intro hcons
  have h33 := hcons 3 3 (by decide) le_rfl
  have hpos := degreeBiasedCoalescentRate_consistency_defect_pos (n := 4) (by decide)
  change 0 < degreeBiasedCoalescentRate 4 4 + degreeBiasedCoalescentRate 4 3 -
    degreeBiasedCoalescentRate 3 3 at hpos
  linarith

/-- Even restricted to block sizes `3 ≤ k ≤ n`, `degreeBiasedCoalescentRate` fails consistency. -/
theorem not_isLambdaConsistent_ge_three_degreeBiasedCoalescentRate :
    ¬ ∀ n k : ℕ, 3 ≤ k → k ≤ n →
      degreeBiasedCoalescentRate n k =
        degreeBiasedCoalescentRate (n + 1) k + degreeBiasedCoalescentRate (n + 1) (k + 1) := by
  intro hcons
  have h33 := hcons 3 3 le_rfl le_rfl
  have hpos := degreeBiasedCoalescentRate_consistency_defect_pos (n := 4) (by decide)
  change 0 < degreeBiasedCoalescentRate 4 4 + degreeBiasedCoalescentRate 4 3 -
    degreeBiasedCoalescentRate 3 3 at hpos
  linarith

end Papers.arxiv_2408_05168
