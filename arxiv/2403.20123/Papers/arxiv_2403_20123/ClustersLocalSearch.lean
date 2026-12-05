module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Yan Gerard,
   "Shadoks Approach to Knapsack Polygonal Packing", arXiv:2403.20123,
   https://arxiv.org/abs/2403.20123, DOI: https://doi.org/10.4230/LIPIcs.SoCG.2024.84. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2403_20123.PushHeuristic

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Cluster Preprocessing, Compatibility Graphs, Local Search, and Score Monotonicity (§2.3, §2.4, §3)

This module formalizes Sections 2.3, 2.4, and the competition score remark in Section 3 of
da Fonseca and Gerard (`arXiv:2403.20123`, `main.tex:155-253`):

1. **Cluster unpacking soundness (`main.tex:159,231`)**: a cluster is a nonempty set of items at
   fixed relative integer offsets with pairwise disjoint interiors. Shifting a valid cluster into
   an obstacle-free region of the container within remaining item multiplicities preserves packing
   feasibility and adds `clusterValue`.
2. **Cluster utility and the `10 × (10 × 1)` rectangle example (`main.tex:177,185`)**: assembling
   ten `10 × 1` axis-parallel rectangles into a `100 × 1` bar versus a `10 × 10` square produces
   the exact same total value and convex-hull area `100`, hence identical unpenalized cluster
   utility; applying `penalty < 1` strictly penalizes the skinny bar.
3. **Inductive generation-`k` clusters in compatibility graphs (`main.tex:196-209`)**: every
   generation-`k` cluster has cardinality `k` and induces a **connected subgraph** of the
   compatibility graph (and conversely every nonempty connected induced subgraph of size `k` is
   constructible). We also prove via the clique `K_3` (`main.tex:200`) that a generation-`k`
   cluster need not be a full connected component of the compatibility graph, clarifying the
   informal wording at `main.tex:197`. For partition-clique compatibility graphs (`Rand`
   `main.tex:202`, `Shear` `main.tex:209`), every cluster stays inside a single partition block.
4. **Vertex-based assembly (`main.tex:223-226`)**: translating by `q - p` aligns item vertex `p`
   with cluster vertex `q`, yielding an integer shift for integer vertices.
5. **Local search: fill and dig (`main.tex:237-249`)**:
   - Pushing a packed item with centroid `c` in direction `c - v` (any displacement `w` with
     `(c - v) · w > 0`) strictly increases Euclidean distance `dist (c + w) v > dist c v`.
   - Replacing all conflicting items `Conf(S, p)` by an unpacked placement `p` with non-negative
     benefit preserves feasibility and monotonically preserves/improves `totalValue`.
6. **Competition score (`main.tex:253`)**: `(val / best)²` is bounded in `[0, 1]` and monotone on
   `[0, best]`.

## Main definitions

- `Papers.arxiv_2403_20123.IsValidCluster`, `shiftCluster`, `clusterUtility`, `rectBox`
- `Papers.arxiv_2403_20123.IsGenerationCluster`, `partitionCliqueGraph`
- `Papers.arxiv_2403_20123.conflictingItems`, `digReplace`, `competitionScore`

## Main results

- `Papers.arxiv_2403_20123.unpackCluster_feasible`
- `Papers.arxiv_2403_20123.ten_rectangles_bar_vs_square_utility`
- `Papers.arxiv_2403_20123.isGenerationCluster_connected_induce`
- `Papers.arxiv_2403_20123.isGenerationCluster_of_connected_induce`
- `Papers.arxiv_2403_20123.generationCluster_not_necessarily_connectedComponent`
- `Papers.arxiv_2403_20123.generationCluster_subset_single_block`
- `Papers.arxiv_2403_20123.dig_push_increases_dist`
- `Papers.arxiv_2403_20123.digReplace_feasible`, `digReplace_value_ge`
-/

public section

namespace Papers.arxiv_2403_20123

open Finset MeasureTheory Set

/-! ### Cluster Representation and Unpacking Soundness (`main.tex:159,231`) -/

/-- A valid cluster consists of a nonempty finite set of item placements at fixed relative integer
offsets whose open interiors are pairwise disjoint (`main.tex:159`). -/
public def IsValidCluster {ι : Type*} (I : PackingInstance ι) (K : Finset (Placement ι)) : Prop :=
  K.Nonempty ∧ (K : Set (Placement ι)).Pairwise (fun p q ↦ ¬ ItemsOverlap I p q)

/-- Shift a placement by an integer translation vector `t : ℤ × ℤ`. -/
@[expose]
public def shiftPlacement {ι : Type*} (t : ℤ × ℤ) (p : Placement ι) : Placement ι :=
  ⟨p.item, p.shift + t⟩

/-- Shifting placements by `t` is injective. -/
public theorem shiftPlacement_injective {ι : Type*} (t : ℤ × ℤ) :
    Function.Injective (shiftPlacement (ι := ι) t) := by
  intro p q h
  have hitem : p.item = q.item := by simpa [shiftPlacement] using congrArg Placement.item h
  have hshift : p.shift + t = q.shift + t := by
    simpa [shiftPlacement] using congrArg Placement.shift h
  exact Placement.ext hitem (Prod.ext (add_right_cancel (congrArg Prod.fst hshift))
    (add_right_cancel (congrArg Prod.snd hshift)))

/-- Translate an entire cluster `K` rigidly by integer vector `t : ℤ × ℤ` (`main.tex:159,231`). -/
public def shiftCluster {ι : Type*} [DecidableEq ι] (t : ℤ × ℤ) (K : Finset (Placement ι)) :
    Finset (Placement ι) :=
  K.image (shiftPlacement t)

/-- Total value of a cluster (`main.tex:181`). -/
public def clusterValue {ι : Type*} (I : PackingInstance ι) (K : Finset (Placement ι)) : ℤ :=
  totalValue I K

/-- Shifting preserves non-overlap between two placements. -/
public theorem itemsOverlap_shiftPlacement_iff {ι : Type*} (I : PackingInstance ι) (t : ℤ × ℤ)
    (p q : Placement ι) :
    ItemsOverlap I (shiftPlacement t p) (shiftPlacement t q) ↔ ItemsOverlap I p q := by
  rw [itemsOverlap_iff, itemsOverlap_iff]
  simp only [shiftPlacement, translatedInterior_eq]
  have h1 : translateSet (p.shift + t) (polyInterior (I.shape p.item)) =
      translateSet t (translateSet p.shift (polyInterior (I.shape p.item))) := by
    rw [translateSet_add, add_comm]
  have h2 : translateSet (q.shift + t) (polyInterior (I.shape q.item)) =
      translateSet t (translateSet q.shift (polyInterior (I.shape q.item))) := by
    rw [translateSet_add, add_comm]
  rw [h1, h2, disjoint_translateSet_iff]

/-- Shifting a cluster preserves item counts per item type. -/
public theorem itemCount_shiftCluster {ι : Type*} [DecidableEq ι] (t : ℤ × ℤ)
    (K : Finset (Placement ι)) (i : ι) :
    itemCount (shiftCluster t K) i = itemCount K i := by
  rw [itemCount_eq_card_filter, itemCount_eq_card_filter, shiftCluster, Finset.filter_image]
  rw [Finset.card_image_of_injective _ (shiftPlacement_injective t)]
  rfl

/-- Shifting a cluster preserves its total value. -/
public theorem totalValue_shiftCluster {ι : Type*} [DecidableEq ι] (I : PackingInstance ι)
    (t : ℤ × ℤ) (K : Finset (Placement ι)) :
    totalValue I (shiftCluster t K) = clusterValue I K := by
  rw [totalValue_eq_sum, clusterValue, totalValue_eq_sum, shiftCluster,
    Finset.sum_image (fun _ _ _ _ h ↦ shiftPlacement_injective t h)]
  rfl

/-- Cluster unpacking soundness (`main.tex:159,231`): placing a valid cluster `K` at shift `t` so
that all shifted members fit in the container, do not overlap an existing feasible packing `S`, and
respect remaining item multiplicities yields a feasible packing `S ∪ shiftCluster t K` whose total
value increases by `clusterValue I K`. -/
public theorem unpackCluster_feasible {ι : Type*} [DecidableEq ι] (I : PackingInstance ι)
    {S K : Finset (Placement ι)} {t : ℤ × ℤ}
    (hS : IsFeasiblePacking I S)
    (hK : IsValidCluster I K)
    (hfit : ∀ q ∈ shiftCluster t K, FitsInContainer I q)
    (hdisj : ∀ p ∈ S, ∀ q ∈ shiftCluster t K, ¬ ItemsOverlap I p q)
    (hqty : ∀ i : ι, itemCount S i + itemCount K i ≤ I.quantity i) :
    Disjoint S (shiftCluster t K) ∧
      IsFeasiblePacking I (S ∪ shiftCluster t K) ∧
      totalValue I (S ∪ shiftCluster t K) = totalValue I S + clusterValue I K := by
  have hS' := isFeasiblePacking_iff.mp hS
  have hdisj_fin : Disjoint S (shiftCluster t K) := by
    rw [Finset.disjoint_left]
    intro p hpS hpK
    exact hdisj p hpS p hpK (itemsOverlap_self I p)
  have hpair_K : (shiftCluster t K : Set (Placement ι)).Pairwise
      (fun p q ↦ ¬ ItemsOverlap I p q) := by
    intro p hp q hq hpq
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨p₀, hp₀, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hq) with ⟨q₀, hq₀, rfl⟩
    have hne : p₀ ≠ q₀ := fun h ↦ hpq (congrArg (shiftPlacement t) h)
    rw [itemsOverlap_shiftPlacement_iff]
    exact hK.2 hp₀ hq₀ hne
  have hfeas : IsFeasiblePacking I (S ∪ shiftCluster t K) := by
    rw [isFeasiblePacking_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hpS | hpK
      · exact hS'.1 p hpS
      · exact hfit p hpK
    · intro p hp q hq hpq
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hp) with hpS | hpK
      · rcases Finset.mem_union.mp (Finset.mem_coe.mp hq) with hqS | hqK
        · exact hS'.2.1 hpS hqS hpq
        · exact hdisj p hpS q hqK
      · rcases Finset.mem_union.mp (Finset.mem_coe.mp hq) with hqS | hqK
        · exact fun hover ↦ hdisj q hqS p hpK (itemsOverlap_symm hover)
        · exact hpair_K hpK hqK hpq
    · intro i
      rw [itemCount_eq_card_filter, Finset.filter_union,
        Finset.card_union_of_disjoint
          (hdisj_fin.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      rw [← itemCount_eq_card_filter, ← itemCount_eq_card_filter, itemCount_shiftCluster]
      exact hqty i
  have hval : totalValue I (S ∪ shiftCluster t K) = totalValue I S + clusterValue I K := by
    rw [totalValue_eq_sum, Finset.sum_union hdisj_fin, ← totalValue_eq_sum, ← totalValue_eq_sum,
      totalValue_shiftCluster]
  exact ⟨hdisj_fin, hfeas, hval⟩

/-! ### Cluster Utility Formula and the `10 × (10 × 1)` Rectangle Example (`main.tex:177,185`) -/

/-- Superlinear cluster utility formula (`main.tex:177`):
`clusterUtility gauss val α penalty area = gauss * val ^ α * penalty / area`. -/
public noncomputable def clusterUtility (gauss val α penalty area : ℝ) : ℝ :=
  gauss * (val ^ α) * penalty / area

/-- Strictly reducing the penalty below `1` strictly lowers cluster utility when `gauss`, `val`, and
`area` are positive (`main.tex:185`). -/
public theorem clusterUtility_lt_of_penalty_lt_one {gauss val α penalty area : ℝ}
    (hgauss : 0 < gauss) (hval : 0 < val) (harea : 0 < area) (hpen : penalty < 1) :
    clusterUtility gauss val α penalty area < clusterUtility gauss val α 1 area := by
  unfold clusterUtility
  have hpow : 0 < val ^ α := Real.rpow_pos_of_pos hval α
  have hmul : 0 < gauss * val ^ α := mul_pos hgauss hpow
  exact div_lt_div_of_pos_right (by nlinarith) harea

/-- Closed axis-parallel rectangle `[x₀, x₁] × [y₀, y₁]` in `ℂ`. -/
public def rectBox (x₀ x₁ y₀ y₁ : ℝ) : Set ℂ :=
  { z : ℂ | x₀ ≤ z.re ∧ z.re ≤ x₁ ∧ y₀ ≤ z.im ∧ z.im ≤ y₁ }

/-- Open interior `(x₀, x₁) × (y₀, y₁)` of an axis-parallel rectangle in `ℂ`. -/
public def rectOpen (x₀ x₁ y₀ y₁ : ℝ) : Set ℂ :=
  { z : ℂ | x₀ < z.re ∧ z.re < x₁ ∧ y₀ < z.im ∧ z.im < y₁ }

/-- Membership characterization for `rectBox`. -/
public theorem mem_rectBox_iff {x₀ x₁ y₀ y₁ : ℝ} {z : ℂ} :
    z ∈ rectBox x₀ x₁ y₀ y₁ ↔ x₀ ≤ z.re ∧ z.re ≤ x₁ ∧ y₀ ≤ z.im ∧ z.im ≤ y₁ := by
  rfl

/-- Membership characterization for `rectOpen`. -/
public theorem mem_rectOpen_iff {x₀ x₁ y₀ y₁ : ℝ} {z : ℂ} :
    z ∈ rectOpen x₀ x₁ y₀ y₁ ↔ x₀ < z.re ∧ z.re < x₁ ∧ y₀ < z.im ∧ z.im < y₁ := by
  rfl

/-- Every closed axis-parallel rectangle is convex. -/
public theorem convex_rectBox (x₀ x₁ y₀ y₁ : ℝ) : Convex ℝ (rectBox x₀ x₁ y₀ y₁) := by
  intro z hz w hw a b ha hb hab
  rcases hz with ⟨hz1, hz2, hz3, hz4⟩
  rcases hw with ⟨hw1, hw2, hw3, hw4⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  · have h1 := mul_le_mul_of_nonneg_left hz1 ha
    have h2 := mul_le_mul_of_nonneg_left hw1 hb
    have h3 : a * x₀ + b * x₀ = x₀ := by rw [← add_mul, hab, one_mul]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hz2 ha
    have h2 := mul_le_mul_of_nonneg_left hw2 hb
    have h3 : a * x₁ + b * x₁ = x₁ := by rw [← add_mul, hab, one_mul]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hz3 ha
    have h2 := mul_le_mul_of_nonneg_left hw3 hb
    have h3 : a * y₀ + b * y₀ = y₀ := by rw [← add_mul, hab, one_mul]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hz4 ha
    have h2 := mul_le_mul_of_nonneg_left hw4 hb
    have h3 : a * y₁ + b * y₁ = y₁ := by rw [← add_mul, hab, one_mul]
    linarith

/-- Exact Lebesgue area of a closed axis-parallel rectangle `[x₀, x₁] × [y₀, y₁]` in `ℂ`. -/
public theorem volume_real_rectBox {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) :
    volume.real (rectBox x₀ x₁ y₀ y₁) = (x₁ - x₀) * (y₁ - y₀) := by
  have hpre : rectBox x₀ x₁ y₀ y₁ =
      Complex.measurableEquivRealProd ⁻¹' (Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁) := by
    ext z
    simp only [rectBox, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_Icc,
      Complex.measurableEquivRealProd_apply]
    tauto
  have hmeas : MeasurableSet (Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hvol : volume (rectBox x₀ x₁ y₀ y₁) =
      ENNReal.ofReal (x₁ - x₀) * ENNReal.ofReal (y₁ - y₀) := by
    rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage hmeas.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hx),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hy)]

/-- The `10 × (10 × 1)` rectangle bar-vs-square example (`main.tex:185`): assembling ten copies of
a `10 × 1` rectangle into a `100 × 1` bar versus a `10 × 10` square produces pairwise
interior-disjoint assemblies whose convex hulls both have area `100`, giving equal unpenalized
cluster utility and strictly lower utility for the bar under any penalty `< 1`. -/
public theorem ten_rectangles_bar_vs_square_utility {gauss val α penalty : ℝ}
    (hgauss : 0 < gauss) (hval : 0 < val) (hpen : penalty < 1) :
    let barPieces : Fin 10 → Set ℂ := fun j ↦ rectBox (10 * j.1) (10 * (j.1 + 1)) 0 1
    let sqPieces : Fin 10 → Set ℂ := fun j ↦ rectBox 0 10 j.1 (j.1 + 1)
    let barOpen : Fin 10 → Set ℂ := fun j ↦ rectOpen (10 * j.1) (10 * (j.1 + 1)) 0 1
    let sqOpen : Fin 10 → Set ℂ := fun j ↦ rectOpen 0 10 j.1 (j.1 + 1)
    (Pairwise fun i j : Fin 10 ↦ Disjoint (barOpen i) (barOpen j)) ∧
    (Pairwise fun i j : Fin 10 ↦ Disjoint (sqOpen i) (sqOpen j)) ∧
    convexHull ℝ (⋃ j : Fin 10, barPieces j) = rectBox 0 100 0 1 ∧
    convexHull ℝ (⋃ j : Fin 10, sqPieces j) = rectBox 0 10 0 10 ∧
    volume.real (convexHull ℝ (⋃ j : Fin 10, barPieces j)) = 100 ∧
    volume.real (convexHull ℝ (⋃ j : Fin 10, sqPieces j)) = 100 ∧
    clusterUtility gauss (10 * val) α 1 (volume.real (convexHull ℝ (⋃ j : Fin 10, barPieces j))) =
      clusterUtility gauss (10 * val) α 1 (volume.real (convexHull ℝ (⋃ j : Fin 10, sqPieces j))) ∧
    clusterUtility gauss (10 * val) α penalty
        (volume.real (convexHull ℝ (⋃ j : Fin 10, barPieces j))) <
      clusterUtility gauss (10 * val) α 1
        (volume.real (convexHull ℝ (⋃ j : Fin 10, sqPieces j))) := by
  intro barPieces sqPieces barOpen sqOpen
  have hbar_disj : Pairwise fun i j : Fin 10 ↦ Disjoint (barOpen i) (barOpen j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    rcases hzi with ⟨hi1, hi2, _, _⟩
    rcases hzj with ⟨hj1, hj2, _, _⟩
    have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((i.1 + 1 : ℕ) : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hlt
      push_cast at hle
      linarith
    · have hle : ((j.1 + 1 : ℕ) : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hgt
      push_cast at hle
      linarith
  have hsq_disj : Pairwise fun i j : Fin 10 ↦ Disjoint (sqOpen i) (sqOpen j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    rcases hzi with ⟨_, _, hi1, hi2⟩
    rcases hzj with ⟨_, _, hj1, hj2⟩
    have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((i.1 + 1 : ℕ) : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hlt
      push_cast at hle
      linarith
    · have hle : ((j.1 + 1 : ℕ) : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hgt
      push_cast at hle
      linarith
  have hbar_union : (⋃ j : Fin 10, barPieces j) = rectBox 0 100 0 1 := by
    ext z
    simp only [Set.mem_iUnion, barPieces, rectBox, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, h1, h2, h3, h4⟩
      have hj0 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
      have hj9 : (j.1 : ℝ) + 1 ≤ 10 := by exact_mod_cast j.2
      exact ⟨by linarith, by linarith, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      by_cases h100 : z.re = 100
      · refine ⟨⟨9, by omega⟩, ?_, ?_, h3, h4⟩ <;> norm_num [h100]
      · have hlt : z.re < 100 := lt_of_le_of_ne h2 h100
        let k : ℕ := Nat.floor (z.re / 10)
        have hklt : k < 10 := by
          rw [Nat.floor_lt (div_nonneg h1 (by norm_num))]
          norm_num
          linarith
        refine ⟨⟨k, hklt⟩, ?_, ?_, h3, h4⟩
        · have hle : (k : ℝ) ≤ z.re / 10 := Nat.floor_le (div_nonneg h1 (by norm_num))
          linarith
        · have hlt' : z.re / 10 < (k : ℝ) + 1 := Nat.lt_floor_add_one (z.re / 10)
          linarith
  have hsq_union : (⋃ j : Fin 10, sqPieces j) = rectBox 0 10 0 10 := by
    ext z
    simp only [Set.mem_iUnion, sqPieces, rectBox, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, h1, h2, h3, h4⟩
      have hj0 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
      have hj9 : (j.1 : ℝ) + 1 ≤ 10 := by exact_mod_cast j.2
      exact ⟨h1, h2, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩
      by_cases h10 : z.im = 10
      · refine ⟨⟨9, by omega⟩, h1, h2, ?_, ?_⟩ <;> norm_num [h10]
      · have hlt : z.im < 10 := lt_of_le_of_ne h4 h10
        let k : ℕ := Nat.floor z.im
        have hklt : k < 10 := (Nat.floor_lt h3).mpr (by exact_mod_cast hlt)
        refine ⟨⟨k, hklt⟩, h1, h2, ?_, ?_⟩
        · exact Nat.floor_le h3
        · exact le_of_lt (Nat.lt_floor_add_one z.im)
  have hbar_hull : convexHull ℝ (⋃ j : Fin 10, barPieces j) = rectBox 0 100 0 1 := by
    rw [hbar_union, (convex_rectBox 0 100 0 1).convexHull_eq]
  have hsq_hull : convexHull ℝ (⋃ j : Fin 10, sqPieces j) = rectBox 0 10 0 10 := by
    rw [hsq_union, (convex_rectBox 0 10 0 10).convexHull_eq]
  have hbar_area : volume.real (convexHull ℝ (⋃ j : Fin 10, barPieces j)) = 100 := by
    rw [hbar_hull, volume_real_rectBox (by norm_num) (by norm_num)]
    norm_num
  have hsq_area : volume.real (convexHull ℝ (⋃ j : Fin 10, sqPieces j)) = 100 := by
    rw [hsq_hull, volume_real_rectBox (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hbar_disj, hsq_disj, hbar_hull, hsq_hull, hbar_area, hsq_area, ?_, ?_⟩
  · rw [hbar_area, hsq_area]
  · rw [hbar_area, hsq_area]
    exact clusterUtility_lt_of_penalty_lt_one hgauss (by linarith) (by norm_num) hpen

/-! ### Generation-`k` Clusters and Compatibility Graphs (`main.tex:196-209`) -/

/-- Inductive definition of generation-`k` item sets built from a compatibility graph `H`
(`main.tex:196`): generation `1` consists of single items, and generation `k + 1` adds a fresh item
adjacent in `H` to at least one item already in a generation-`k` cluster. -/
public inductive IsGenerationCluster {V : Type*} [DecidableEq V] (H : SimpleGraph V) :
    ℕ → Finset V → Prop
  | gen_one (v : V) : IsGenerationCluster H 1 {v}
  | gen_succ {k : ℕ} {S : Finset V} {v : V} :
      IsGenerationCluster H k S → v ∉ S → (∃ u ∈ S, H.Adj u v) →
      IsGenerationCluster H (k + 1) (insert v S)

/-- Every generation-`k` cluster has cardinality `k` and is nonempty (`main.tex:196`). -/
public theorem isGenerationCluster_card {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {k : ℕ} {S : Finset V} (h : IsGenerationCluster H k S) :
    S.card = k ∧ 1 ≤ k ∧ S.Nonempty := by
  induction h with
  | gen_one v => exact ⟨by simp, le_rfl, Finset.singleton_nonempty v⟩
  | gen_succ _ hv _ ih =>
    exact ⟨by rw [Finset.card_insert_of_notMem hv, ih.1], by omega, Finset.insert_nonempty _ _⟩

/-- Every generation-`k` cluster induces a **connected subgraph** `(H.induce S).Connected` of the
compatibility graph `H` (sharp formalization of `main.tex:196-197`). -/
public theorem isGenerationCluster_connected_induce {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {k : ℕ} {S : Finset V} (h : IsGenerationCluster H k S) :
    (H.induce (S : Set V)).Connected := by
  induction h with
  | gen_one v =>
    refine { preconnected := ?_, nonempty := ⟨⟨v, Finset.mem_singleton_self v⟩⟩ }
    intro a b
    have ha : a.1 = v := Finset.mem_singleton.mp a.2
    have hb : b.1 = v := Finset.mem_singleton.mp b.2
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    rw [hab]
  | @gen_succ k S v _ hv hadj ih =>
    rcases hadj with ⟨u₀, hu₀S, hu₀v⟩
    have hsub : (S : Set V) ⊆ ((insert v S : Finset V) : Set V) := by
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx))
    have hreach_S : ∀ x y : ((insert v S : Finset V) : Set V), x.1 ∈ S → y.1 ∈ S →
        (H.induce ((insert v S : Finset V) : Set V)).Reachable x y := by
      intro x y hxS hyS
      have hxy := ih.preconnected ⟨x.1, hxS⟩ ⟨y.1, hyS⟩
      exact hxy.map (SimpleGraph.induceHomOfLE H hsub).toHom
    have hu₀_in : u₀ ∈ ((insert v S : Finset V) : Set V) :=
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem hu₀S)
    have hv_in : v ∈ ((insert v S : Finset V) : Set V) :=
      Finset.mem_coe.mpr (Finset.mem_insert_self v S)
    have hreach_v : ∀ x : ((insert v S : Finset V) : Set V),
        (H.induce ((insert v S : Finset V) : Set V)).Reachable x ⟨v, hv_in⟩ := by
      intro x
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp x.2) with hxv | hxS
      · have hxeq : x = ⟨v, hv_in⟩ := Subtype.ext hxv
        rw [hxeq]
      · have hxu : (H.induce ((insert v S : Finset V) : Set V)).Reachable x ⟨u₀, hu₀_in⟩ :=
          hreach_S x ⟨u₀, hu₀_in⟩ hxS hu₀S
        have huv : (H.induce ((insert v S : Finset V) : Set V)).Adj ⟨u₀, hu₀_in⟩ ⟨v, hv_in⟩ :=
          hu₀v
        exact hxu.trans huv.reachable
    exact { preconnected := fun x y ↦ (hreach_v x).trans (hreach_v y).symm,
            nonempty := ⟨⟨v, hv_in⟩⟩ }

/-- Converse: every finite nonempty vertex set `S` whose induced subgraph `(H.induce S)` is
connected is constructible as a generation-`S.card` cluster (`main.tex:196-197`). -/
public theorem isGenerationCluster_of_connected_induce {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {S : Finset V} (hconn : (H.induce (S : Set V)).Connected) :
    IsGenerationCluster H S.card S := by
  classical
  have hmain : ∀ n : ℕ, ∀ T : Finset V, T.card = n →
      (H.induce (T : Set V)).Connected → IsGenerationCluster H n T := by
    intro n
    induction n with
    | zero =>
      intro T hcard hT
      rcases hT.nonempty with ⟨x⟩
      have hpos : 0 < T.card := Finset.card_pos.mpr ⟨x.1, x.2⟩
      omega
    | succ m ih =>
      intro T hcard hT
      by_cases hm : m = 0
      · subst hm
        rcases Finset.card_eq_one.mp hcard with ⟨v, rfl⟩
        exact IsGenerationCluster.gen_one v
      · rcases hT.nonempty with ⟨r⟩
        let G : SimpleGraph (T : Set V) := H.induce (T : Set V)
        obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image (Finset.univ : Finset (T : Set V))
          (fun x ↦ G.dist r x) ⟨r, Finset.mem_univ r⟩
        have hvr : v ≠ r := by
          intro heq
          have htwo : 1 < T.card := by omega
          obtain ⟨a, haT, b, hbT, hab⟩ := Finset.one_lt_card.mp htwo
          have hex_ne : ∃ w ∈ T, w ≠ r.1 := by
            by_cases har : a = r.1
            · exact ⟨b, hbT, fun hbr ↦ hab (har.trans hbr.symm)⟩
            · exact ⟨a, haT, har⟩
          rcases hex_ne with ⟨w, hwT, hwr⟩
          have hne : (⟨w, hwT⟩ : (T : Set V)) ≠ r := fun h ↦ hwr (congrArg Subtype.val h)
          have hpos : 0 < G.dist r ⟨w, hwT⟩ := by
            by_contra h0
            have hzero : G.dist r ⟨w, hwT⟩ = 0 := by omega
            obtain ⟨pw, hpw⟩ := (hT.preconnected r ⟨w, hwT⟩).exists_walk_length_eq_dist
            have hpw0 : pw.length = 0 := hpw.trans hzero
            exact hne.symm (SimpleGraph.Walk.eq_of_length_eq_zero hpw0)
          have hle := hvmax ⟨w, hwT⟩ (Finset.mem_univ _)
          rw [heq, SimpleGraph.dist_self] at hle
          omega
        let T' : Finset V := T.erase v.1
        have hT'_card : T'.card = m := by
          rw [Finset.card_erase_of_mem v.2, hcard]
          omega
        have hr_in_T' : r.1 ∈ T' := Finset.mem_erase.mpr ⟨fun h ↦ hvr (Subtype.ext h.symm), r.2⟩
        have hreach_T' : ∀ x : (T' : Set V),
            (H.induce (T' : Set V)).Reachable ⟨r.1, hr_in_T'⟩ x := by
          intro x
          have hxT : x.1 ∈ T := Finset.mem_of_mem_erase x.2
          obtain ⟨p, hp_len⟩ := (hT.preconnected r ⟨x.1, hxT⟩).exists_walk_length_eq_dist
          change p.length = G.dist r ⟨x.1, hxT⟩ at hp_len
          have hv_not_mem : v ∉ p.support := by
            intro hvsup
            have hlt : G.dist r v < p.length := by
              let p₁ := p.takeUntil v hvsup
              have hlen_lt : p₁.length < p.length := by
                have hlen_add : p₁.length + (p.dropUntil v hvsup).length = p.length := by
                  rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
                have hdrop_pos : 0 < (p.dropUntil v hvsup).length := by
                  by_contra h0
                  have hzero : (p.dropUntil v hvsup).length = 0 := by omega
                  have heq_vx : v = ⟨x.1, hxT⟩ := SimpleGraph.Walk.eq_of_length_eq_zero hzero
                  have hvx : v.1 = x.1 := congrArg Subtype.val heq_vx
                  exact (Finset.mem_erase.mp x.2).1 hvx.symm
                omega
              exact lt_of_le_of_lt (SimpleGraph.dist_le p₁) hlen_lt
            have hle := hvmax ⟨x.1, hxT⟩ (Finset.mem_univ _)
            omega
          have hlift : ∀ {a b : (T : Set V)} (q : G.Walk a b),
              v ∉ q.support → ∀ (ha : a.1 ∈ T') (hb : b.1 ∈ T'),
              (H.induce (T' : Set V)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
            intro a b q
            induction q with
            | nil =>
              intro _ ha hb
              exact SimpleGraph.Reachable.refl _
            | @cons a b c hab q' ihq =>
              intro hnot ha hc
              have hb : b.1 ∈ T' := by
                refine Finset.mem_erase.mpr ⟨fun hbv ↦ hnot ?_, b.2⟩
                have hbeq : b = v := Subtype.ext hbv
                have hmem_b : b ∈ (SimpleGraph.Walk.cons hab q').support := by
                  simp [SimpleGraph.Walk.support_cons]
                exact Eq.subst (motive := fun u ↦ u ∈ (SimpleGraph.Walk.cons hab q').support)
                  hbeq hmem_b
              have hnot' : v ∉ q'.support := fun hmem ↦
                hnot (List.mem_cons_of_mem a hmem)
              have hadj' : (H.induce (T' : Set V)).Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ := hab
              exact hadj'.reachable.trans (ihq hnot' hb hc)
          exact hlift p hv_not_mem hr_in_T' x.2
        have hT'_conn : (H.induce (T' : Set V)).Connected :=
          { preconnected := fun a b ↦ (hreach_T' a).symm.trans (hreach_T' b),
            nonempty := ⟨⟨r.1, hr_in_T'⟩⟩ }
        have hgen' : IsGenerationCluster H m T' := ih T' hT'_card hT'_conn
        have hex_adj : ∃ u ∈ T', H.Adj u v.1 := by
          obtain ⟨p⟩ := hT.preconnected r v
          cases p with
          | nil => exact (hvr rfl).elim
          | @cons a b c hab q =>
            have hex_step : ∀ {a b : (T : Set V)} (w : G.Walk a b), a ≠ b →
                ∃ u : (T : Set V), u ≠ b ∧ G.Adj u b := by
              intro a b w
              induction w with
              | nil => intro h; exact (h rfl).elim
              | @cons x y z hxy w' ihw =>
                intro _
                by_cases hyz : y = z
                · subst hyz
                  exact ⟨x, hxy.ne, hxy⟩
                · exact ihw hyz
            obtain ⟨u, huv, hadju⟩ := hex_step (.cons hab q) hvr.symm
            exact ⟨u.1, Finset.mem_erase.mpr ⟨fun h ↦ huv (Subtype.ext h), u.2⟩, hadju⟩
        have hins : insert v.1 T' = T := Finset.insert_erase v.2
        rw [← hins]
        exact IsGenerationCluster.gen_succ hgen' (Finset.notMem_erase v.1 T) hex_adj
  exact hmain S.card S rfl hconn

/-- Case-1 formalization note witness (`main.tex:197,200`): in the complete compatibility graph
`⊤ : SimpleGraph (Fin 3)` on 3 items (`main.tex:200`), `{0, 1}` is a generation-`2` cluster and
induces a connected subgraph of size `2`, yet it is NOT a full connected component of `⊤` (whose
unique connected component is all of `Fin 3`). -/
public theorem generationCluster_not_necessarily_connectedComponent :
    let H : SimpleGraph (Fin 3) := ⊤
    let S : Finset (Fin 3) := {0, 1}
    IsGenerationCluster H 2 S ∧
    (H.induce (S : Set (Fin 3))).Connected ∧
    ¬ ∃ c : H.ConnectedComponent, c.supp = (S : Set (Fin 3)) := by
  intro H S
  have h1 : IsGenerationCluster H 1 {0} := IsGenerationCluster.gen_one 0
  have h2 : IsGenerationCluster H 2 {1, 0} :=
    IsGenerationCluster.gen_succ h1 (by decide) ⟨0, by decide, by decide⟩
  have hS_eq : ({1, 0} : Finset (Fin 3)) = S := by decide
  rw [hS_eq] at h2
  refine ⟨h2, isGenerationCluster_connected_induce h2, ?_⟩
  rintro ⟨c, hc⟩
  have h0S : (0 : Fin 3) ∈ c.supp := by
    rw [hc]
    decide
  have h2S : (2 : Fin 3) ∈ c.supp :=
    c.mem_supp_of_adj_mem_supp h0S (by decide : H.Adj 0 2)
  rw [hc] at h2S
  have hnot : (2 : Fin 3) ∉ (S : Set (Fin 3)) := by decide
  exact hnot h2S

/-- Partition-clique compatibility graph (`Rand` `main.tex:202`, `Shear` `main.tex:209`): two
distinct items are compatible iff they belong to the same partition block. -/
public def partitionCliqueGraph {V B : Type*} (block : V → B) : SimpleGraph V where
  Adj u v := u ≠ v ∧ block u = block v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Any generation-`k` cluster in a partition-clique compatibility graph (`Rand` or `Shear`)
contains items from a single partition block (`main.tex:202,209`). -/
public theorem generationCluster_subset_single_block {V B : Type*} [DecidableEq V]
    (block : V → B) {k : ℕ} {S : Finset V}
    (h : IsGenerationCluster (partitionCliqueGraph block) k S) :
    ∀ u ∈ S, ∀ w ∈ S, block u = block w := by
  induction h with
  | gen_one v =>
    intro u hu w hw
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw]
  | @gen_succ k S v _ _ hadj ih =>
    rcases hadj with ⟨u₀, hu₀S, _, hblock⟩
    intro u hu w hw
    rcases Finset.mem_insert.mp hu with rfl | huS
    · rcases Finset.mem_insert.mp hw with rfl | hwS
      · rfl
      · exact hblock.symm.trans (ih u₀ hu₀S w hwS)
    · rcases Finset.mem_insert.mp hw with rfl | hwS
      · exact (ih u huS u₀ hu₀S).trans hblock
      · exact ih u huS w hwS

/-! ### Vertex-Based Assembly Translation (`main.tex:223-226`) -/

/-- Translating an item with integer vertex `a` by `b - a` maps vertex `a` exactly onto cluster
vertex `b` (`main.tex:223-226`). -/
public theorem vertex_assembly_aligns (a b : ℤ × ℤ) :
    translateHomeomorph (b - a) (gridVecToComplex a) = gridVecToComplex b := by
  simp only [translateHomeomorph_apply, gridVecToComplex_sub]
  ring

/-! ### Local Search: Dig Push, Conflict Replacement, and Fill/Dig Invariant (`main.tex:237-249`) -/

/-- Pushing an item whose centroid is `c` in direction `c - v` (by any displacement `w` having
strictly positive inner product with `c - v`) strictly increases the Euclidean distance from `v`
(`main.tex:242-244`). -/
public theorem dig_push_increases_dist {c v w : ℂ}
    (hdot : 0 < (c - v).re * w.re + (c - v).im * w.im) :
    dist c v < dist (c + w) v := by
  have hsq : ‖c - v‖ ^ 2 < ‖c + w - v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] at hdot ⊢
    have hw_nonneg : 0 ≤ w.re * w.re + w.im * w.im :=
      add_nonneg (mul_self_nonneg w.re) (mul_self_nonneg w.im)
    nlinarith
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (c - v), norm_nonneg (c + w - v)]

/-- Set of packed items in `S` whose open interiors overlap a candidate placement `p`
(`main.tex:246`). -/
public noncomputable def conflictingItems {ι : Type*} (I : PackingInstance ι)
    (S : Finset (Placement ι)) (p : Placement ι) : Finset (Placement ι) := by
  classical
  exact S.filter (fun q ↦ ItemsOverlap I p q)

/-- The dig conflict-replacement operation (`main.tex:246`): remove all packed items overlapping
`p` and insert `p`. -/
public noncomputable def digReplace {ι : Type*} [DecidableEq ι] (I : PackingInstance ι)
    (S : Finset (Placement ι)) (p : Placement ι) : Finset (Placement ι) :=
  insert p (S \ conflictingItems I S p)

/-- Membership characterization for `conflictingItems`. -/
public theorem mem_conflictingItems_iff {ι : Type*} {I : PackingInstance ι}
    {S : Finset (Placement ι)} {p q : Placement ι} :
    q ∈ conflictingItems I S p ↔ q ∈ S ∧ ItemsOverlap I p q := by
  classical
  simp [conflictingItems]

/-- `conflictingItems I S p` is a subset of `S`. -/
public theorem conflictingItems_subset {ι : Type*} (I : PackingInstance ι)
    (S : Finset (Placement ι)) (p : Placement ι) :
    conflictingItems I S p ⊆ S := by
  intro q hq
  exact (mem_conflictingItems_iff.mp hq).1

/-- Dig conflict-replacement feasibility (`main.tex:246`): replacing all conflicting items by a
container-valid placement `p` whose item type has remaining multiplicity (in particular, any
unpacked item) produces a feasible packing. -/
public theorem digReplace_feasible {ι : Type*} [DecidableEq ι] (I : PackingInstance ι)
    {S : Finset (Placement ι)} {p : Placement ι}
    (hS : IsFeasiblePacking I S) (hfit : FitsInContainer I p)
    (hqty : itemCount (S \ conflictingItems I S p) p.item < I.quantity p.item) :
    IsFeasiblePacking I (digReplace I S p) := by
  have hS' : IsFeasiblePacking I (S \ conflictingItems I S p) :=
    isFeasiblePacking_subset hS Finset.sdiff_subset
  have hcan : CanPlaceItem I (S \ conflictingItems I S p) p := by
    rw [canPlaceItem_iff]
    refine ⟨hfit, ?_, hqty⟩
    intro q hq
    rcases Finset.mem_sdiff.mp hq with ⟨hqS, hqnot⟩
    intro hover
    exact hqnot (mem_conflictingItems_iff.mpr ⟨hqS, hover⟩)
  exact greedyInsert_feasible hS' hcan

/-- Corollary for unpacked items (`main.tex:246`): if `itemCount S p.item < I.quantity p.item`,
dig replacement automatically preserves feasibility. -/
public theorem digReplace_feasible_of_unpacked {ι : Type*} [DecidableEq ι] (I : PackingInstance ι)
    {S : Finset (Placement ι)} {p : Placement ι}
    (hS : IsFeasiblePacking I S) (hfit : FitsInContainer I p)
    (hunpacked : itemCount S p.item < I.quantity p.item) :
    IsFeasiblePacking I (digReplace I S p) :=
  digReplace_feasible I hS hfit (lt_of_le_of_lt (itemCount_mono Finset.sdiff_subset _) hunpacked)

/-- Exact value change of dig replacement (`main.tex:246`):
`totalValue (digReplace S p) = totalValue S + (value p - totalValue (conflictingItems S p))`. -/
public theorem digReplace_totalValue {ι : Type*} [DecidableEq ι] (I : PackingInstance ι)
    (S : Finset (Placement ι)) (p : Placement ι) :
    totalValue I (digReplace I S p) =
      totalValue I S + (I.value p.item - totalValue I (conflictingItems I S p)) := by
  have hpnot : p ∉ S \ conflictingItems I S p := by
    intro hmem
    rcases Finset.mem_sdiff.mp hmem with ⟨hpS, hpnot⟩
    exact hpnot (mem_conflictingItems_iff.mpr ⟨hpS, itemsOverlap_self I p⟩)
  unfold digReplace
  rw [totalValue_insert_of_notMem I hpnot]
  have hsplit := totalValue_sdiff_add I (conflictingItems_subset I S p)
  omega

/-- Value monotonicity of dig replacement (`main.tex:246`): when the benefit
`value p - totalValue (conflictingItems S p)` is non-negative, `totalValue` does not decrease. -/
public theorem digReplace_value_ge {ι : Type*} [DecidableEq ι] (I : PackingInstance ι)
    (S : Finset (Placement ι)) (p : Placement ι)
    (hbenefit : 0 ≤ I.value p.item - totalValue I (conflictingItems I S p)) :
    totalValue I S ≤ totalValue I (digReplace I S p) := by
  rw [digReplace_totalValue]
  omega

/-! ### Competition Score (`main.tex:253`) -/

/-- Competition score `(val / best)²` defined as the square of the value ratio (`main.tex:253`). -/
public noncomputable def competitionScore (val best : ℝ) : ℝ :=
  (val / best) ^ 2

/-- For `0 < best` and `0 ≤ v₁ ≤ v₂ ≤ best`, the competition score lies in `[0, 1]` and is
monotonically non-decreasing (`main.tex:253`). -/
public theorem competitionScore_mono_and_bounds {v₁ v₂ best : ℝ}
    (hbest : 0 < best) (hv₁ : 0 ≤ v₁) (h12 : v₁ ≤ v₂) (hv₂ : v₂ ≤ best) :
    0 ≤ competitionScore v₁ best ∧
    competitionScore v₁ best ≤ competitionScore v₂ best ∧
    competitionScore v₂ best ≤ 1 := by
  unfold competitionScore
  have hr₁ : 0 ≤ v₁ / best := div_nonneg hv₁ hbest.le
  have hr₁₂ : v₁ / best ≤ v₂ / best := div_le_div_of_nonneg_right h12 hbest.le
  have hr₂ : v₂ / best ≤ 1 := (div_le_one hbest).mpr hv₂
  refine ⟨sq_nonneg _, ?_, ?_⟩
  · nlinarith
  · nlinarith

end Papers.arxiv_2403_20123
