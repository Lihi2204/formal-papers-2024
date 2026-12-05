module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nóra Frankl, Attila Jung, István Tomon,
   "The quantitative fractional Helly theorem", arXiv:2402.12268,
   https://arxiv.org/abs/2402.12268, DOI: https://doi.org/10.1007/s11856-025-2862-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.PartiteRamsey
public import PaperLib.Geometry.Convex.MinCircumSimplex
public import PaperLib.Geometry.Convex.QuantitativeHelly
public import PaperLib.Geometry.HyperplaneArrangement.Regions

import PaperLib.Geometry.Convex.Tverberg
import Mathlib.Data.Nat.Factorial.BigOperators
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Section 2: Preliminaries on Helly Theorems, Ellipsoids, Hyperplanes, and Hypergraphs

This module formalizes Section 2 ("Preliminaries") of Nóra Frankl, Attila Jung, and István Tomon,
*The quantitative fractional Helly theorem* (`arXiv:2402.12268`), collecting the convex-geometric
and extremal-hypergraph results used throughout the paper inside
`namespace Papers.arxiv_2402_12268`:

1. **Colorful Helly theorem** (`colorful_helly_finset`): finite families of convex sets in
   `EuclideanSpace ℝ (Fin d)` whose rainbow selections always intersect admit a color class with
   nonempty common intersection.
2. **Quantitative Helly theorem for volume** (`quantitative_helly_finset`,
   `exists_const_quantitative_helly_finset`): if every `2 * d`-tuple in a finite family of
   convex sets in `ℝ^d` (`d ≥ 1`) has intersection volume at least `1`, then the entire family
   intersects in volume at least `d ^ (-c * d)` with explicit absolute constant `c = 4`.
3. **Bounded-volume circumscribing simplex** (`exists_simplex_containing_of_isBounded_volume_le`):
   every bounded convex subset `K ⊆ ℝ^d` (`d ≥ 1`) of volume at most `ε` (`ε > 0`) is contained in
   a `d`-simplex of volume at most `d ^ d * ε`.
4. **Centered John ellipsoid outer inclusion and inscribed-ellipsoid volume bound**
   (`centered_iff_neg_eq`, `subset_smul_of_isJohnEllipsoid_centered`,
   `subset_smul_of_maximal_volume_ellipsoid_centered`,
   `volume_le_pow_mul_of_isJohnEllipsoid`,
   `exists_isEllipsoid_subset_of_isConvexBody_volume_ge`): if the largest-volume ellipsoid
   `E` in a convex body `K ⊆ ℝ^d` is centered at the origin (`-E = E`), then `K ⊆ d • E`, and any
   convex body of volume at least `v'` contains an ellipsoid of volume `v' * d ^ (-d)`.
5. **Hyperplane cutting bounds, attainment, and region geometry**
   (`momentArrangement`, `card_regions_le_sum_choose`, `card_momentArrangement_regions`,
   `exists_arrangement_card_regions_eq_sum_choose`, `sum_choose_le_add_one_pow`,
   `card_regions_le_add_one_pow`, `sum_choose_le_pow_iff`,
   `card_regions_le_pow_of_two_le`, `momentArrangement_finOne_card_regions_gt_pow`,
   `isOpen_coe_faceOfDim_top`, `convex_coe_faceOfDim_top`,
   `disjoint_hyperplane_of_faceOfDim_top`, `volume_compl_iUnion_faceOfDim_top`): the maximum
   number of full-dimensional regions determined by `n` affine hyperplanes in `ℝ^d` is
   `∑_{k=0}^d n.choose k` (bounded above by `(n + 1) ^ d` for all `n, d`, and by `n ^ d` iff
   `d = 0 ∨ (2 ≤ d ∧ 2 ≤ n)`).
6. **`h`-partite Ramsey and hypergraph supersaturation**
   (`exists_monochromatic_complete_partite_of_card_le`, `exists_supersaturation_fin`):
   finite-color-set `h`-partite Ramsey existence of monochromatic `L_h(m)` and
   Erdős–Simonovits supersaturation on `Fin n`.

## Main declarations

- `Papers.arxiv_2402_12268.colorful_helly_finset`,
  `Papers.arxiv_2402_12268.colorful_helly_finset_witness_finTwo`
- `Papers.arxiv_2402_12268.quantitative_helly_finset`,
  `Papers.arxiv_2402_12268.exists_const_quantitative_helly_finset`
- `Papers.arxiv_2402_12268.exists_simplex_containing_of_isBounded_volume_le`
- `Papers.arxiv_2402_12268.centered_iff_neg_eq`,
  `Papers.arxiv_2402_12268.subset_smul_of_isJohnEllipsoid_centered`,
  `Papers.arxiv_2402_12268.subset_smul_of_maximal_volume_ellipsoid_centered`,
  `Papers.arxiv_2402_12268.volume_le_pow_mul_of_isJohnEllipsoid`,
  `Papers.arxiv_2402_12268.exists_isEllipsoid_subset_of_isConvexBody_volume_ge`,
  `Papers.arxiv_2402_12268.subset_smul_johnEllipsoid_witness_finTwo`
- `Papers.arxiv_2402_12268.momentArrangement`,
  `Papers.arxiv_2402_12268.momentArrangement_def`,
  `Papers.arxiv_2402_12268.momentArrangement_apply`,
  `Papers.arxiv_2402_12268.momentArrangement_normal_ne_zero`,
  `Papers.arxiv_2402_12268.momentArrangement_hyperplanes_ne`,
  `Papers.arxiv_2402_12268.card_regions_le_sum_choose`,
  `Papers.arxiv_2402_12268.card_momentArrangement_regions`,
  `Papers.arxiv_2402_12268.exists_arrangement_card_regions_eq_sum_choose`,
  `Papers.arxiv_2402_12268.sum_choose_le_add_one_pow`,
  `Papers.arxiv_2402_12268.card_regions_le_add_one_pow`,
  `Papers.arxiv_2402_12268.sum_choose_le_pow_iff`,
  `Papers.arxiv_2402_12268.card_regions_le_pow_of_two_le`,
  `Papers.arxiv_2402_12268.momentArrangement_finOne_card_regions_gt_pow`,
  `Papers.arxiv_2402_12268.isOpen_coe_faceOfDim_top`,
  `Papers.arxiv_2402_12268.convex_coe_faceOfDim_top`,
  `Papers.arxiv_2402_12268.disjoint_hyperplane_of_faceOfDim_top`,
  `Papers.arxiv_2402_12268.volume_compl_iUnion_faceOfDim_top`
- `Papers.arxiv_2402_12268.exists_monochromatic_complete_partite_of_card_le`,
  `Papers.arxiv_2402_12268.exists_supersaturation_fin`

## Source correspondence

Source file: `main.tex` (`arXiv:2402.12268`), Section 2:
- Lemma 2.1 (`\label{lemma:colorful}`, lines 136–138): `colorful_helly_finset`.
- Lemma 2.2 (`\label{lemma:quantitative}`, lines 144–146): `quantitative_helly_finset`,
  `exists_const_quantitative_helly_finset`.
- Lemma 2.3 (`\label{lemma:smallest_simplex}`, weak `O_d(vol(K))` form noted on lines 148–152):
  `exists_simplex_containing_of_isBounded_volume_le`.
- Lemma 2.4 (`\label{lemma:ellipsoid}`, lines 156–158) and Section 5 inscribed-ellipsoid corollary
  (line 268): `subset_smul_of_isJohnEllipsoid_centered`,
  `subset_smul_of_maximal_volume_ellipsoid_centered`,
  `exists_isEllipsoid_subset_of_isConvexBody_volume_ge`.
- Lemma 2.5 (`\label{lemma:hyperplane_cutting}`, lines 162–164):
  `card_regions_le_sum_choose`, `exists_arrangement_card_regions_eq_sum_choose`,
  `card_regions_le_add_one_pow`, `card_regions_le_pow_of_two_le`,
  `sum_choose_le_pow_iff`, `momentArrangement_finOne_card_regions_gt_pow`.
- Lemma 2.6 (`\label{lemma:Ramsey}`, lines 168–170):
  `exists_monochromatic_complete_partite_of_card_le`.
- Lemma 2.7 (`\label{lemma:saturation}`, lines 174–176):
  `exists_supersaturation_fin`.

## Formalization Notes

In Lemma 2.5 (`\label{lemma:hyperplane_cutting}`, line 163 of `arXiv:2402.12268`), the exact
maximum region count `∑_{k=0}^d n.choose k` holds for all `n, d ≥ 0`, whereas the secondary
comparison `∑_{k=0}^d n.choose k ≤ n ^ d` holds if and only if `d = 0 ∨ (2 ≤ d ∧ 2 ≤ n)`
(`sum_choose_le_pow_iff`); in particular, for `d = 1` and every `n`, `n` distinct points on `ℝ^1`
determine `n + 1 > n ^ 1` intervals (`momentArrangement_finOne_card_regions_gt_pow`), while
`(n + 1) ^ d` holds for all `n, d ≥ 0` (`card_regions_le_add_one_pow`).
-/

@[expose] public section

namespace TauCeti.UniformHypergraph

/-- Compatibility alias for `PaperLib.UniformHypergraph.completePartiteSpanFinset` enabling
dot notation on `TauCeti.UniformHypergraph`. -/
noncomputable abbrev completePartiteSpanFinset {h : ℕ} {V : Type*} [DecidableEq V] [Fintype V]
    (H : TauCeti.UniformHypergraph h V) (m : ℕ) : Finset (Finset V) :=
  PaperLib.UniformHypergraph.completePartiteSpanFinset H m

end TauCeti.UniformHypergraph

namespace Papers.arxiv_2402_12268

open Convex Filter HyperplaneArrangement MeasureTheory Metric Module Set
open TauCeti.UniformHypergraph Topology
open scoped ENNReal Finset Pointwise

/-! ### 1. Colorful Helly and Quantitative Volume Helly Theorems -/

/-- **Colorful Helly theorem (`Finset` form).** Let `ℱ 0, …, ℱ d` be `d + 1` finite families of
convex subsets of `EuclideanSpace ℝ (Fin d)`. If every rainbow choice `A` with `A i ∈ ℱ i` has
nonempty intersection `⋂ i, A i`, then there exists an index `i : Fin (d + 1)` such that
`⋂ A ∈ ℱ i, A` is nonempty. -/
theorem colorful_helly_finset {d : ℕ}
    {ℱ : Fin (d + 1) → Finset (Set (EuclideanSpace ℝ (Fin d)))}
    (hconv : ∀ i, ∀ A ∈ ℱ i, Convex ℝ A)
    (hrainbow : ∀ A : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin d)),
      (∀ i, A i ∈ ℱ i) → (⋂ i, A i).Nonempty) :
    ∃ i : Fin (d + 1), (⋂ A ∈ ℱ i, A).Nonempty := by
  by_cases hemp : ∃ i, ℱ i = ∅
  · obtain ⟨i, hi⟩ := hemp
    exact ⟨i, 0, by simp [hi]⟩
  · push Not at hemp
    have hne : ∀ i, Nonempty {A // A ∈ ℱ i} := fun i ↦ by
      obtain ⟨A, hA⟩ := hemp i
      exact ⟨⟨A, hA⟩⟩
    let e : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1) ≃ Fin (d + 1) :=
      finCongr (by rw [finrank_euclideanSpace_fin])
    let I : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1) → Type _ :=
      fun k ↦ {A // A ∈ ℱ (e k)}
    have _ : ∀ k, Finite (I k) := fun k ↦ Finite.of_fintype (I k)
    have _ : ∀ k, Nonempty (I k) := fun k ↦ hne (e k)
    obtain ⟨k, x, hx⟩ := colorful_helly (I := I)
      (C := fun k (a : I k) ↦ a.1)
      (fun k a ↦ hconv (e k) a.1 a.2)
      (fun sel ↦ by
        obtain ⟨y, hy⟩ := hrainbow (fun i ↦ (sel (e.symm i)).1) (fun i ↦ by
          simpa using (sel (e.symm i)).2)
        refine ⟨y, mem_iInter.mpr fun j ↦ ?_⟩
        have hyj := mem_iInter.mp hy (e j)
        rw [Equiv.symm_apply_apply] at hyj
        exact hyj)
    refine ⟨e k, x, mem_iInter₂.mpr fun A hA ↦ ?_⟩
    exact mem_iInter.mp hx ⟨A, hA⟩

/-- Concrete non-vacuity witness for `colorful_helly_finset` in `ℝ²`: three two-element families
of copies of `symmUnitCube 2` satisfy all hypotheses and intersect at `0`. -/
theorem colorful_helly_finset_witness_finTwo :
    let ℱ : Fin 3 → Finset (Set (EuclideanSpace ℝ (Fin 2))) :=
      fun _ ↦ {symmUnitCube 2, closedBall 0 2}
    (∀ i, ∀ A ∈ ℱ i, Convex ℝ A) ∧
    (∀ A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)), (∀ i, A i ∈ ℱ i) → (⋂ i, A i).Nonempty) ∧
    ∃ i : Fin 3, (⋂ A ∈ ℱ i, A).Nonempty := by
  intro ℱ
  have hconv : ∀ i : Fin 3, ∀ A ∈ ℱ i, Convex ℝ A := by
    intro _ A hA
    rcases Finset.mem_insert.mp hA with rfl | hA'
    · exact (isConvexBody_symmUnitCube 2).convex
    · rw [Finset.mem_singleton.mp hA']
      exact convex_closedBall 0 2
  have h0 : ∀ i : Fin 3, ∀ A ∈ ℱ i, (0 : EuclideanSpace ℝ (Fin 2)) ∈ A := by
    intro _ A hA
    rcases Finset.mem_insert.mp hA with rfl | hA'
    · exact zero_mem_symmUnitCube 2
    · rw [Finset.mem_singleton.mp hA']
      exact mem_closedBall_self (by norm_num)
  have hrainbow : ∀ A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, A i ∈ ℱ i) → (⋂ i, A i).Nonempty :=
    fun A hA ↦ ⟨0, mem_iInter.mpr fun i ↦ h0 i (A i) (hA i)⟩
  exact ⟨hconv, hrainbow, colorful_helly_finset hconv hrainbow⟩

/-- **Quantitative Helly theorem for volume (`Finset` form).** For `1 ≤ d` and any finite family `ℱ`
of convex sets in `EuclideanSpace ℝ (Fin d)`, if every `2 * d`-tuple of members of `ℱ` has
intersection volume at least `1`, then `volume (⋂ A ∈ ℱ, A) ≥ d ^ (-4 * d)`. -/
theorem quantitative_helly_finset {d : ℕ} (hd : 1 ≤ d)
    {ℱ : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    (hconv : ∀ A ∈ ℱ, Convex ℝ A)
    (hsub : ∀ A : Fin (2 * d) → Set (EuclideanSpace ℝ (Fin d)),
      (∀ j, A j ∈ ℱ) → 1 ≤ volume (⋂ j, A j)) :
    ENNReal.ofReal ((d : ℝ) ^ (-(4 : ℝ) * d)) ≤ volume (⋂ A ∈ ℱ, A) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hpow_le : (d : ℝ) ^ (-(4 : ℝ) * d) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hd1 (by nlinarith)
    have hcube_vol : (1 : ℝ≥0∞) ≤ volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := by
      calc (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ d := one_le_pow₀ (by norm_num)
        _ = volume (symmUnitCube d) := (volume_symmUnitCube d).symm
        _ ≤ volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := measure_mono (subset_univ _)
    exact (ENNReal.ofReal_le_one.mpr hpow_le).trans hcube_vol
  · have h := quantitative_helly_volume_finset hd hne hconv
      (fun f ↦ hsub (fun j ↦ (f j).1) (fun j ↦ (f j).2))
    rwa [Set.sInter_eq_biInter] at h

/-- **Quantitative Helly theorem for volume (existential absolute-constant form).** There exists an
absolute constant `c > 0` (specifically `c = 4`) such that for every `d ≥ 1` and every finite
family `ℱ` of convex sets in `EuclideanSpace ℝ (Fin d)` whose `2 * d`-tuples each intersect in
volume at least `1`, `volume (⋂ A ∈ ℱ, A) ≥ d ^ (-c * d)`. -/
theorem exists_const_quantitative_helly_finset :
    ∃ c : ℝ, 0 < c ∧
      ∀ {d : ℕ}, 1 ≤ d →
        ∀ {ℱ : Finset (Set (EuclideanSpace ℝ (Fin d)))},
          (∀ A ∈ ℱ, Convex ℝ A) →
          (∀ A : Fin (2 * d) → Set (EuclideanSpace ℝ (Fin d)),
            (∀ j, A j ∈ ℱ) → 1 ≤ volume (⋂ j, A j)) →
          ENNReal.ofReal ((d : ℝ) ^ (-c * (d : ℝ))) ≤ volume (⋂ A ∈ ℱ, A) :=
  ⟨4, by norm_num, fun {d} hd {ℱ} hconv hsub ↦ quantitative_helly_finset hd hconv hsub⟩

/-! ### 2. Circumscribing Simplex for Bounded Convex Sets of Small Volume -/

/-- For `1 ≤ d`, `0 < ε`, and any bounded convex set `K ⊆ EuclideanSpace ℝ (Fin d)` with
`volume K ≤ ENNReal.ofReal ε` (including empty or lower-dimensional convex sets), there exists a
nondegenerate `d`-simplex `S` containing `K` whose volume is at most `d ^ d * ε`. -/
theorem exists_simplex_containing_of_isBounded_volume_le {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K)
    (hK_bdd : Bornology.IsBounded K) {ε : ℝ} (hε : 0 < ε)
    (hK_vol : volume K ≤ ENNReal.ofReal ε) :
    ∃ S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K ⊆ convexHull ℝ (Set.range S.points) ∧
        volume (convexHull ℝ (Set.range S.points)) ≤ ENNReal.ofReal ((d : ℝ) ^ d * ε) := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  suffices hex_thick : ∃ K' : Set (EuclideanSpace ℝ (Fin d)),
      K ⊆ K' ∧ Convex ℝ K' ∧ Bornology.IsBounded K' ∧ (interior K').Nonempty ∧
        volume K' ≤ ENNReal.ofReal ε by
    obtain ⟨K', hKK', hK'_conv, hK'_bdd, hK'_int, hK'_vol⟩ := hex_thick
    obtain ⟨S, hSK', hS_vol⟩ := exists_simplex_containing_volume_le_pow hd hK'_conv hK'_bdd hK'_int
    refine ⟨S, hKK'.trans hSK', hS_vol.trans ?_⟩
    calc ENNReal.ofReal ((d : ℝ) ^ d) * volume K'
        ≤ ENNReal.ofReal ((d : ℝ) ^ d) * ENNReal.ofReal ε := by gcongr
      _ = ENNReal.ofReal ((d : ℝ) ^ d * ε) :=
          (ENNReal.ofReal_mul (pow_nonneg hd_pos.le d)).symm
  by_cases hpos : 0 < volume K
  · exact ⟨K, Subset.rfl, hK_conv, hK_bdd,
      (Convex.addHaar_pos_iff_interior_nonempty hK_conv (μ := volume)).mp hpos, hK_vol⟩
  · have hvol0 : volume K = 0 := le_antisymm (not_lt.mp hpos) bot_le
    set C : Set (EuclideanSpace ℝ (Fin d)) := if K.Nonempty then closure K else {0}
    have hKC : K ⊆ C := by
      dsimp only [C]
      by_cases hne : K.Nonempty
      · simp [hne, subset_closure]
      · simp only [hne, ↓reduceIte]
        rw [Set.not_nonempty_iff_eq_empty.mp hne]
        exact empty_subset _
    have hC_conv : Convex ℝ C := by
      dsimp only [C]
      by_cases hne : K.Nonempty
      · simp [hne, hK_conv.closure]
      · simp only [hne, ↓reduceIte]
        exact convex_singleton 0
    have hC_comp : IsCompact C := by
      dsimp only [C]
      by_cases hne : K.Nonempty
      · simp [hne, hK_bdd.isCompact_closure]
      · simp only [hne, ↓reduceIte]
        exact isCompact_singleton
    have hC_ne : C.Nonempty := by
      dsimp only [C]
      by_cases hne : K.Nonempty
      · simp [hne, hne.closure]
      · simp only [hne, ↓reduceIte]
        exact singleton_nonempty 0
    have hC_vol : volume C = 0 := by
      dsimp only [C]
      by_cases hne : K.Nonempty
      · simp only [hne, ↓reduceIte]
        rw [measure_congr (closure_ae_eq_of_null_frontier (hK_conv.addHaar_frontier volume))]
        exact hvol0
      · simp only [hne, ↓reduceIte]
        have : NeZero d := ⟨Nat.ne_of_gt hd⟩
        have hint0 : interior ({0} : Set (EuclideanSpace ℝ (Fin d))) = ∅ := by
          by_contra hne_int
          exact not_isConvexBody_singleton_zero_euclideanSpace d
            ⟨convex_singleton 0, isCompact_singleton, Set.nonempty_iff_ne_empty.mpr hne_int⟩
        exact (Convex.addHaar_eq_zero_iff_interior_eq_empty
          (convex_singleton (0 : EuclideanSpace ℝ (Fin d))) (μ := volume)).mpr hint0
    let T : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
      fun m ↦ C + closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m + 1 : ℝ)⁻¹)
    have hT_inter : (⋂ m : ℕ, T m) = C := by
      refine subset_antisymm ?_ (subset_iInter fun m x hx ↦
        ⟨x, hx, 0, mem_closedBall_self (by positivity), add_zero x⟩)
      intro y hy
      have hym : ∀ m : ℕ, ∃ z ∈ C, dist y z ≤ (m + 1 : ℝ)⁻¹ := fun m ↦ by
        obtain ⟨z, hz, w, hw, rfl⟩ := mem_iInter.mp hy m
        refine ⟨z, hz, ?_⟩
        rw [dist_eq_norm, add_sub_cancel_left]
        exact mem_closedBall_zero_iff.mp hw
      choose z hz hdist using hym
      have htend : Tendsto z atTop (𝓝 y) := Metric.tendsto_atTop.mpr fun δ hδ ↦ by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
        refine ⟨N, fun m hm ↦ ?_⟩
        rw [dist_comm]
        calc dist y (z m) ≤ (m + 1 : ℝ)⁻¹ := hdist m
          _ ≤ (N + 1 : ℝ)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
          _ < δ := by simpa [one_div] using hN
      exact hC_comp.isClosed.mem_of_tendsto htend (Eventually.of_forall hz)
    have hT0_fin : volume (T 0) ≠ ⊤ :=
      (hC_comp.add (isCompact_closedBall 0 _)).measure_lt_top.ne
    have htend_vol : Tendsto (fun m : ℕ ↦ volume (T m)) atTop (𝓝 (volume C)) := by
      rw [← hT_inter]
      exact tendsto_measure_iInter_atTop
        (fun m ↦ (hC_comp.add (isCompact_closedBall 0 _)).isClosed.measurableSet.nullMeasurableSet)
        (fun a b hab ↦ add_subset_add Subset.rfl
          (closedBall_subset_closedBall (inv_anti₀ (by positivity) (by gcongr))))
        ⟨0, hT0_fin⟩
    rw [hC_vol] at htend_vol
    have hlt_eps : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
    obtain ⟨m, hm⟩ := (htend_vol.eventually (Iio_mem_nhds hlt_eps)).exists
    obtain ⟨x₀, hx₀⟩ := hC_ne
    have hr_pos : (0 : ℝ) < (m + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    refine ⟨T m, hKC.trans (fun x hx ↦ ⟨x, hx, 0, mem_closedBall_self hr_pos.le, add_zero x⟩),
      hC_conv.add (convex_closedBall 0 _),
      (hC_comp.add (isCompact_closedBall 0 _)).isBounded,
      ⟨x₀, mem_interior.mpr ⟨ball x₀ ((m + 1 : ℝ)⁻¹), fun y hy ↦ ⟨x₀, hx₀, y - x₀,
        by rw [mem_closedBall_zero_iff, ← dist_eq_norm]; exact (mem_ball.mp hy).le,
        add_sub_cancel x₀ y⟩, isOpen_ball, mem_ball_self hr_pos⟩⟩,
      hm.le⟩

/-! ### 3. Centered John Ellipsoid Inclusion and Inscribed Ellipsoids -/

private lemma smul_closedBall_one_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) :
    r • closedBall (0 : E) 1 = closedBall (0 : E) r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hne : (closedBall (0 : E) 1).Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
    rw [zero_smul_set hne, closedBall_zero]
    rfl
  · ext x
    simp only [mem_smul_set, mem_closedBall_zero_iff]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ by
        rw [← hyx, norm_smul, Real.norm_of_nonneg hr_pos.le]
        exact mul_le_of_le_one_right hr_pos.le hy,
      fun hx ↦ ⟨r⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]⟩⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    exact (inv_mul_le_one₀ hr_pos).mpr hx

private lemma volume_image_affineEquiv {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    volume (e '' S) = ENNReal.ofReal |LinearMap.det e.linear.toLinearMap| * volume S := by
  have himg : e '' S = e 0 +ᵥ (e.linear.toLinearMap '' S) := by
    ext y
    simp only [mem_image, mem_vadd_set, vadd_eq_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨e.linear x, ⟨x, hx, rfl⟩, ?_⟩
      have hmap := e.map_vadd 0 x
      simp only [vadd_eq_add] at hmap
      rw [add_zero] at hmap
      rw [hmap, add_comm]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      have hmap := e.map_vadd 0 x
      simp only [vadd_eq_add] at hmap
      rw [add_zero] at hmap
      rw [hmap, add_comm]
      rfl
  rw [himg, measure_vadd, Measure.addHaar_image_linearMap]

/-- An ellipsoid `E` in a real normed space `V` is the linear image of `closedBall 0 1` (centered
at the origin) if and only if `-E = E`. -/
theorem centered_iff_neg_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : Set V} (hE : IsEllipsoid E) :
    (∃ T : V ≃ₗ[ℝ] V, E = T '' closedBall (0 : V) 1) ↔ -E = E := by
  constructor
  · rintro ⟨T, rfl⟩
    ext y
    simp only [Set.mem_neg, mem_image, mem_closedBall_zero_iff]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨-x, by simpa using hx, by rw [map_neg, hxy, neg_neg]⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨-x, by simpa using hx, by rw [map_neg, hxy]⟩⟩
  · intro hneg
    obtain ⟨T, c, hEc⟩ := isEllipsoid_iff_exists_linearEquiv_add.mp hE
    let negT : V ≃ₗ[ℝ] V := T.trans (LinearEquiv.neg ℝ)
    have hneg_img : (fun x ↦ negT x + (-c)) '' closedBall (0 : V) 1 =
        (fun x ↦ T x + c) '' closedBall (0 : V) 1 := by
      rw [← hEc, ← hneg, hEc]
      ext y
      simp only [mem_image, mem_closedBall_zero_iff, Set.mem_neg]
      have h1 (x : V) : negT x + -c = -(T x + c) := by
        change -(T x) + -c = -(T x + c); abel
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by rw [← hxy, h1, neg_neg]⟩,
        fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by rw [h1, hxy, neg_neg]⟩⟩
    have hc0 : c = 0 := by
      have heq := IsEllipsoid.center_unique hneg_img
      have h2 : (2 : ℝ) • c = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr heq.symm
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    exact ⟨T, by simpa [hc0] using hEc⟩

/-- **Outer John ellipsoid inclusion (`IsJohnEllipsoid` form).** Let `K ⊆ EuclideanSpace ℝ (Fin d)`
be a convex body and `E` be its John ellipsoid (`IsJohnEllipsoid K E`). If `E` is centered at the
origin (`-E = E`), then `K ⊆ (d : ℝ) • E`. -/
theorem subset_smul_of_isJohnEllipsoid_centered {d : ℕ}
    {K E : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    (hJE : IsJohnEllipsoid K E) (hcent : -E = E) :
    K ⊆ (d : ℝ) • E := by
  obtain ⟨T, rfl⟩ := (centered_iff_neg_eq hJE.isEllipsoid).mpr hcent
  let f : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) := T.symm.toAffineEquiv
  have hfE : f '' (T '' closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) =
      closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    ext x
    simp only [f, mem_image, LinearEquiv.coe_toAffineEquiv]
    exact ⟨fun ⟨_, ⟨y, hy, hTy⟩, hfx⟩ ↦ by
        rw [← hfx, ← hTy, T.symm_apply_apply]; exact hy,
      fun hx ↦ ⟨T x, ⟨x, hx, rfl⟩, T.symm_apply_apply x⟩⟩
  have hpos : IsAffineJohnPosition (f '' K) := by
    rw [← isJohnEllipsoid_closedBall_one_iff, ← hfE, isJohnEllipsoid_image_affineEquiv_iff]
    exact hJE
  have hK' := hK.image_affineEquiv f
  have hsub := hpos.subset_closedBall_finrank hK'.convex hK'.isCompact
  rw [finrank_euclideanSpace_fin, ← smul_closedBall_one_nonneg (Nat.cast_nonneg d)] at hsub
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hsub ⟨x, hx, rfl⟩
  refine ⟨T y, ⟨y, hy, rfl⟩, ?_⟩
  have h1 : T.symm x = (d : ℝ) • y := hyx.symm
  have h2 : x = T ((d : ℝ) • y) := by rw [← h1, T.apply_symm_apply]
  rw [h2, map_smul]

/-- **Outer John ellipsoid inclusion (largest-volume ellipsoid form).** Let
`K ⊆ EuclideanSpace ℝ (Fin d)` be a convex body and `E ⊆ K` be a largest-volume ellipsoid in `K`.
If `E` is centered at the origin (`-E = E`), then `K ⊆ (d : ℝ) • E`. -/
theorem subset_smul_of_maximal_volume_ellipsoid_centered {d : ℕ}
    {K E : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    (hE : IsEllipsoid E) (hEK : E ⊆ K)
    (hmax : ∀ E', IsEllipsoid E' → E' ⊆ K → volume.real E' ≤ volume.real E)
    (hcent : -E = E) :
    K ⊆ (d : ℝ) • E :=
  subset_smul_of_isJohnEllipsoid_centered hK
    ((isJohnEllipsoid_iff_maximal_volume volume K E).mpr ⟨hE, hEK, hmax⟩) hcent

/-- For any convex body `K ⊆ EuclideanSpace ℝ (Fin d)` and its John ellipsoid `E`,
`volume K ≤ d ^ d * volume E`. -/
theorem volume_le_pow_mul_of_isJohnEllipsoid {d : ℕ}
    {K E : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    (hJE : IsJohnEllipsoid K E) :
    volume K ≤ ENNReal.ofReal ((d : ℝ) ^ d) * volume E := by
  obtain ⟨T, c, hEc⟩ := isEllipsoid_iff_exists_linearEquiv_add.mp hJE.isEllipsoid
  let tr : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (-c)
  have htrE : tr '' E = T '' closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [hEc]
    ext y
    simp only [tr, AffineEquiv.constVAdd_apply, mem_image, vadd_eq_add]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, by rw [← hy]; abel⟩,
      fun ⟨x, hx, hy⟩ ↦ ⟨T x + c, ⟨x, hx, rfl⟩, by rw [← hy]; abel⟩⟩
  have hcent : -(tr '' E) = tr '' E :=
    (centered_iff_neg_eq (hJE.isEllipsoid.image_affineEquiv tr)).mp ⟨T, htrE⟩
  have hsub := subset_smul_of_isJohnEllipsoid_centered (hK.image_affineEquiv tr)
    (hJE.image_affineEquiv tr) hcent
  have hvol_K : volume (tr '' K) = volume K := by
    have himg : tr '' K = (-c) +ᵥ K := by
      ext y; simp only [tr, AffineEquiv.constVAdd_apply, mem_image, mem_vadd_set]
    rw [himg, measure_vadd]
  have hvol_E : volume (tr '' E) = volume E := by
    have himg : tr '' E = (-c) +ᵥ E := by
      ext y; simp only [tr, AffineEquiv.constVAdd_apply, mem_image, mem_vadd_set]
    rw [himg, measure_vadd]
  rw [← hvol_K, ← hvol_E]
  exact (measure_mono hsub).trans_eq <| by
    rw [Measure.addHaar_smul_of_nonneg volume (Nat.cast_nonneg d), finrank_euclideanSpace_fin]

/-- Every convex body `K ⊆ EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) with `volume K ≥ ENNReal.ofReal v'`
(`0 < v'`) contains an ellipsoid `E ⊆ K` of exact volume `v' * d ^ (-d)`. -/
theorem exists_isEllipsoid_subset_of_isConvexBody_volume_ge {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K) {v' : ℝ} (hv' : 0 < v')
    (hvol : ENNReal.ofReal v' ≤ volume K) :
    ∃ E ⊆ K, IsEllipsoid E ∧ volume E = ENNReal.ofReal (v' * (d : ℝ) ^ (-(d : ℤ))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨E₀, hJE₀⟩ := exists_isJohnEllipsoid hK.isCompact hK.nonempty_interior
  have hvol_le := volume_le_pow_mul_of_isJohnEllipsoid hK hJE₀
  have hE₀_fin : volume E₀ ≠ ⊤ := hJE₀.isEllipsoid.measure_ne_top volume
  have hE₀_pos : 0 < (volume E₀).toReal := hJE₀.isEllipsoid.measureReal_pos volume
  have htarget_pos : 0 < v' * (d : ℝ) ^ (-(d : ℤ)) :=
    mul_pos hv' (zpow_pos hd_pos _)
  have hv'_le : v' * (d : ℝ) ^ (-(d : ℤ)) ≤ (volume E₀).toReal := by
    have h1 := ENNReal.toReal_mono (by finiteness) (hvol.trans hvol_le)
    rw [ENNReal.toReal_ofReal hv'.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hd_pos.le d)] at h1
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    exact (div_le_iff₀' (pow_pos hd_pos d)).mpr h1
  obtain ⟨e, rfl⟩ := isEllipsoid_iff.mp hJE₀.isEllipsoid
  set t : ℝ := (v' * (d : ℝ) ^ (-(d : ℤ))) / (volume (e '' closedBall 0 1)).toReal
  have ht_pos : 0 < t := div_pos htarget_pos hE₀_pos
  set r : ℝ := t ^ ((d : ℝ)⁻¹)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos ht_pos _
  have hr_le : r ≤ 1 :=
    Real.rpow_le_one ht_pos.le ((div_le_one hE₀_pos).mpr hv'_le) (inv_nonneg.mpr hd_pos.le)
  refine ⟨e '' closedBall 0 r,
    (image_mono (closedBall_subset_closedBall hr_le)).trans hJE₀.subset,
    (isEllipsoid_closedBall 0 hr_pos).image_affineEquiv e, ?_⟩
  have h1 : volume (e '' closedBall 0 r) =
      ENNReal.ofReal (r ^ d) * volume (e '' closedBall 0 1) := by
    rw [volume_image_affineEquiv e, ← smul_closedBall_one_nonneg hr_pos.le,
      Measure.addHaar_smul_of_nonneg volume hr_pos.le, finrank_euclideanSpace_fin,
      volume_image_affineEquiv e]
    ring
  rw [h1, show r ^ d = t by rw [← Real.rpow_natCast, Real.rpow_inv_rpow ht_pos.le hd_pos.ne'],
    ← ENNReal.ofReal_toReal hE₀_fin, ← ENNReal.ofReal_mul ht_pos.le]
  exact congrArg ENNReal.ofReal (div_mul_cancel₀ _ hE₀_pos.ne')

/-- Concrete non-vacuity witness for `subset_smul_of_isJohnEllipsoid_centered` on the closed unit
disk in `ℝ²` (`d = 2`). -/
theorem subset_smul_johnEllipsoid_witness_finTwo :
    let E : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
    IsConvexBody E ∧ IsJohnEllipsoid E E ∧ -E = E ∧ E ⊆ (2 : ℝ) • E := by
  intro E
  have hbody : IsConvexBody E := isConvexBody_closedBall 0 one_pos
  have hjohn : IsJohnEllipsoid E E := isJohnEllipsoid_closedBall_one
  have hcent : -E = E :=
    (centered_iff_neg_eq isEllipsoid_closedBall_one).mp ⟨LinearEquiv.refl ℝ _, by ext x; simp⟩
  exact ⟨hbody, hjohn, hcent, subset_smul_of_isJohnEllipsoid_centered hbody hjohn hcent⟩

/-! ### 4. Hyperplane Cutting Bounds, Attainment, and Region Geometry -/

private lemma exists_monic_coeffs_prod_sub :
    ∀ (d : ℕ) (r : Fin d → ℝ),
      ∃ a : Fin d → ℝ, ∀ t : ℝ, (∑ j : Fin d, a j * t ^ (j : ℕ)) + t ^ d = ∏ m : Fin d, (t - r m)
  | 0, _ => ⟨Fin.elim0, fun _ ↦ by simp⟩
  | d + 1, r => by
    obtain ⟨a', ha'⟩ := exists_monic_coeffs_prod_sub d (fun m ↦ r m.castSucc)
    let rl : ℝ := r (Fin.last d)
    let f₀ : Fin (d + 1) → ℝ := Fin.cons 0 a'
    let f₁ : Fin (d + 1) → ℝ := Fin.snoc a' 1
    refine ⟨fun k ↦ f₀ k - rl * f₁ k, fun t ↦ ?_⟩
    rw [Fin.prod_univ_castSucc, ← ha' t]
    have h1 : ∑ k : Fin (d + 1), f₀ k * t ^ (k : ℕ) =
        t * ∑ j : Fin d, a' j * t ^ (j : ℕ) := by
      rw [Fin.sum_univ_succ]
      simp only [f₀, Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, Fin.val_succ]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
    have h2 : ∑ k : Fin (d + 1), (rl * f₁ k) * t ^ (k : ℕ) =
        rl * ((∑ j : Fin d, a' j * t ^ (j : ℕ)) + t ^ d) := by
      rw [Fin.sum_univ_castSucc]
      simp only [f₁, Fin.snoc_last, Fin.val_last, Fin.snoc_castSucc, Fin.val_castSucc]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
      · ring
    have hsub : ∑ k : Fin (d + 1), (f₀ k - rl * f₁ k) * t ^ (k : ℕ) =
        (∑ k : Fin (d + 1), f₀ k * t ^ (k : ℕ)) -
          ∑ k : Fin (d + 1), (rl * f₁ k) * t ^ (k : ℕ) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hsub, h1, h2, pow_succ]
    ring

/-- The canonical moment-curve affine hyperplane arrangement of `n` hyperplanes in
`EuclideanSpace ℝ (Fin d)`, whose `i`-th hyperplane has evaluation
`(∑ j : Fin d, (i : ℝ) ^ (j : ℕ) * x j) + (i : ℝ) ^ d`. -/
noncomputable def momentArrangement (n d : ℕ) :
    Fin n → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ :=
  fun i ↦
    (∑ j : Fin d, ((i : ℝ) ^ (j : ℕ)) • (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap,
      -((i : ℝ) ^ d))

/-- Definitional unfolding of `momentArrangement`. -/
theorem momentArrangement_def (n d : ℕ) :
    momentArrangement n d =
      fun i : Fin n ↦
        (∑ j : Fin d, ((i : ℝ) ^ (j : ℕ)) • (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap,
          -((i : ℝ) ^ d)) :=
  rfl

/-- Evaluation of `momentArrangement n d` at `i : Fin n` and `x : EuclideanSpace ℝ (Fin d)`. -/
@[simp, grind =]
theorem momentArrangement_apply (n d : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    eval (momentArrangement n d i) x =
      (∑ j : Fin d, (i : ℝ) ^ (j : ℕ) * x j) + (i : ℝ) ^ d := by
  simp only [momentArrangement, eval_mk, LinearMap.sum_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul,
    sub_neg_eq_add]

/-- For `1 ≤ d`, every hyperplane in `momentArrangement n d` has a nonzero normal functional. -/
theorem momentArrangement_normal_ne_zero {n d : ℕ} (hd : 1 ≤ d) (i : Fin n) :
    (momentArrangement n d i).1 ≠ 0 := by
  intro h0
  have hval := LinearMap.congr_fun h0 (EuclideanSpace.single ⟨0, hd⟩ 1)
  simp only [momentArrangement, LinearMap.sum_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul,
    LinearMap.zero_apply] at hval
  rw [Finset.sum_eq_single ⟨0, hd⟩] at hval
  · simp at hval
  · intro j _ hj0
    have hsingle :
        (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d)).ofLp j = 0 := by
      simp [EuclideanSpace.single, hj0]
    rw [hsingle, mul_zero]
  · simp

/-- For `1 ≤ d`, the `n` zero-hyperplanes of `momentArrangement n d` are pairwise distinct subsets
of `EuclideanSpace ℝ (Fin d)`. -/
theorem momentArrangement_hyperplanes_ne {n d : ℕ} (hd : 1 ≤ d) :
    Pairwise fun i₁ i₂ : Fin n ↦
      {x | eval (momentArrangement n d i₁) x = 0} ≠
        {x | eval (momentArrangement n d i₂) x = 0} := by
  intro i₁ i₂ hne hEq
  let r : Fin d → ℝ := fun m ↦ if (m : ℕ) = 0 then (i₁ : ℝ) else -1
  obtain ⟨a, ha⟩ := exists_monic_coeffs_prod_sub d r
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 a
  have hev (k : Fin n) : eval (momentArrangement n d k) x = ∏ m : Fin d, ((k : ℝ) - r m) := by
    rw [momentArrangement_apply]
    simpa [x, mul_comm] using ha (k : ℝ)
  have hx₁ : x ∈ {y | eval (momentArrangement n d i₁) y = 0} := by
    rw [Set.mem_ofPred_eq, hev i₁]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) (by simp [r])
  have hx₂ : eval (momentArrangement n d i₂) x = 0 := by
    have : x ∈ {y | eval (momentArrangement n d i₂) y = 0} := hEq ▸ hx₁
    exact this
  rw [hev i₂, Finset.prod_eq_zero_iff] at hx₂
  obtain ⟨m, -, hm0⟩ := hx₂
  by_cases hm : (m : ℕ) = 0
  · simp only [r, hm, ↓reduceIte, sub_eq_zero, Nat.cast_inj] at hm0
    exact hne (Fin.ext hm0.symm)
  · simp only [r, hm, ↓reduceIte] at hm0
    linarith [show (0 : ℝ) ≤ (i₂ : ℝ) from Nat.cast_nonneg i₂]

/-- Any open subset `U` of `EuclideanSpace ℝ (Fin d)` containing `x` has `affineSpan ℝ U = ⊤`. -/
private lemma affineSpan_eq_top_of_isOpen_mem {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    affineSpan ℝ U = ⊤ := by
  rw [eq_top_iff]
  intro y _
  rcases eq_or_ne y x with rfl | hyx
  · exact subset_affineSpan ℝ U hx
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
    have hnorm_pos : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hyx
    set t : ℝ := r / (2 * ‖y - x‖)
    have ht_pos : 0 < t := by positivity
    set z : EuclideanSpace ℝ (Fin d) := x + t • (y - x)
    have hzU : z ∈ U := by
      refine hball ?_
      rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have heq : t * ‖y - x‖ = r / 2 := by dsimp [t]; field_simp [hnorm_pos.ne']
      linarith
    have hy_eq : y = t⁻¹ • (z -ᵥ x) +ᵥ x := by
      rw [vsub_eq_sub, vadd_eq_add]
      have hzx : z - x = t • (y - x) := add_sub_cancel_left x _
      rw [hzx, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul, sub_add_cancel]
    rw [hy_eq]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ U hzU)
        (subset_affineSpan ℝ U hx)))
      (subset_affineSpan ℝ U hx)

/-- If a point `x : EuclideanSpace ℝ (Fin d)` avoids every hyperplane `{y | eval (A i) y = 0}` of a
finite arrangement `A`, then `(faceAt A x).1` is open and has full affine dimension `d`. -/
private lemma isOpen_and_faceDim_eq_of_forall_eval_ne_zero {ι : Type*} [Finite ι] {d : ℕ}
    (A : ι → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, eval (A i) x ≠ 0) :
    IsOpen (faceAt A x).1 ∧ faceDim (faceAt A x).1 = d := by
  have _ : Fintype ι := Fintype.ofFinite ι
  have heq : (faceAt A x).1 =
      ⋂ i : ι, if 0 < eval (A i) x then {y | 0 < eval (A i) y} else {y | eval (A i) y < 0} := by
    ext y
    rw [coe_faceAt, mem_faceOfPoint_iff, funext_iff, mem_iInter]
    refine forall_congr' fun i ↦ ?_
    rw [signVector_apply, signVector_apply]
    rcases lt_or_gt_of_ne (hx i) with hneg | hpos
    · simp only [not_lt_of_gt hneg, ↓reduceIte, Set.mem_ofPred_eq, sign_neg hneg,
        sign_eq_neg_one_iff]
    · simp only [hpos, ↓reduceIte, Set.mem_ofPred_eq, sign_pos hpos, sign_eq_one_iff]
  have hopen : IsOpen (faceAt A x).1 := by
    rw [heq]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ eval (A i) y) :=
      (A i).1.continuous_of_finiteDimensional.sub continuous_const
    split_ifs
    · exact isOpen_lt continuous_const hcont
    · exact isOpen_lt hcont continuous_const
  refine ⟨hopen, ?_⟩
  rw [faceDim_def]
  have hspan_top : affineSpan ℝ (faceAt A x).1 = ⊤ :=
    affineSpan_eq_top_of_isOpen_mem hopen (self_mem_faceOfPoint A x)
  have hvspan_top : vectorSpan ℝ (faceAt A x).1 = ⊤ := by
    rw [← direction_affineSpan, hspan_top, AffineSubspace.direction_top]
  rw [hvspan_top, finrank_top, finrank_euclideanSpace_fin]

/-- Every full-dimensional region `R : FaceOfDim A d` of an arrangement `A` of hyperplanes
with nonzero normals `(A i).1 ≠ 0` in `EuclideanSpace ℝ (Fin d)` is disjoint from every hyperplane
`{x | eval (A i) x = 0}`. -/
theorem disjoint_hyperplane_of_faceOfDim_top {ι : Type*} {d : ℕ}
    {A : ι → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ} (hA : ∀ i, (A i).1 ≠ 0)
    (R : FaceOfDim A d) (i : ι) :
    Disjoint R.1.1 {x | eval (A i) x = 0} := by
  rw [Set.disjoint_left]
  intro x hxR hx0
  have hσ0 : signOfFace A R.1 i = 0 := by
    rw [signOfFace_eq_signVector hxR, signVector_apply, hx0, sign_zero]
  have hle : vectorSpan ℝ R.1.1 ≤ LinearMap.ker (A i).1 := fun v hv ↦ by
    change (A i).1 v = 0
    have hv' : v ∈ vectorSpan ℝ (faceOfSign A (signOfFace A R.1)) := by
      rwa [faceOfSign_signOfFace A R.1]
    exact map_eq_zero_of_mem_vectorSpan_faceOfSign A (signOfFace A R.1) hσ0 hv'
  have hker_ne : LinearMap.ker (A i).1 ≠ ⊤ := fun htop ↦ hA i (LinearMap.ker_eq_top.mp htop)
  have hlt : finrank ℝ (vectorSpan ℝ R.1.1) < d :=
    (Submodule.finrank_mono hle).trans_lt
      ((Submodule.finrank_lt hker_ne).trans_eq finrank_euclideanSpace_fin)
  have hdim : finrank ℝ (vectorSpan ℝ R.1.1) = d := by
    rw [← faceDim_def]; exact R.2
  omega

/-- Every full-dimensional region `R : FaceOfDim A d` of a finite arrangement `A` with nonzero
normals `(A i).1 ≠ 0` in `EuclideanSpace ℝ (Fin d)` is an open subset of
`EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_coe_faceOfDim_top {ι : Type*} [Finite ι] {d : ℕ}
    {A : ι → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ} (hA : ∀ i, (A i).1 ≠ 0)
    (R : FaceOfDim A d) : IsOpen R.1.1 := by
  obtain ⟨x, hx⟩ := R.1.2.1
  have hne : ∀ i, eval (A i) x ≠ 0 := fun i h0 ↦
    Set.disjoint_left.mp (disjoint_hyperplane_of_faceOfDim_top hA R i) hx h0
  have hface : (faceAt A x).1 = R.1.1 := congrArg Subtype.val (faceAt_eq_of_mem hx)
  rw [← hface]
  exact (isOpen_and_faceDim_eq_of_forall_eval_ne_zero A hne).1

/-- Every full-dimensional region `R : FaceOfDim A d` is convex. -/
theorem convex_coe_faceOfDim_top {ι : Type*} {d : ℕ}
    {A : ι → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ} (R : FaceOfDim A d) :
    Convex ℝ R.1.1 :=
  R.1.2.convex

/-- For any finite arrangement `A` of hyperplanes with nonzero normals `(A i).1 ≠ 0` in
`EuclideanSpace ℝ (Fin d)`, the complement of the union of full-dimensional regions `FaceOfDim A d`
has Lebesgue measure zero. -/
theorem volume_compl_iUnion_faceOfDim_top {ι : Type*} [Finite ι] {d : ℕ}
    {A : ι → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ} (hA : ∀ i, (A i).1 ≠ 0) :
    volume ((⋃ R : FaceOfDim A d, R.1.1)ᶜ) = 0 := by
  have _ : Countable ι := Finite.to_countable
  have hsub : (⋃ R : FaceOfDim A d, R.1.1)ᶜ ⊆ ⋃ i : ι, {x | eval (A i) x = 0} := by
    intro x hx
    by_contra hx_not
    rw [mem_iUnion, not_exists] at hx_not
    obtain ⟨_, hdim⟩ := isOpen_and_faceDim_eq_of_forall_eval_ne_zero A hx_not
    exact hx (mem_iUnion.mpr ⟨⟨faceAt A x, hdim⟩, self_mem_faceOfPoint A x⟩)
  have hzero : ∀ i : ι, volume {x : EuclideanSpace ℝ (Fin d) | eval (A i) x = 0} = 0 := fun i ↦ by
    have hconv_H : Convex ℝ {x : EuclideanSpace ℝ (Fin d) | eval (A i) x = 0} := by
      intro x hx y hy a b _ _ hab
      rw [Set.mem_ofPred_eq] at hx hy ⊢
      rw [eval_convex_combo (A i) hab, hx, hy, mul_zero, mul_zero, add_zero]
    rw [Convex.addHaar_eq_zero_iff_interior_eq_empty hconv_H (μ := volume)]
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin d), (A i).1 v ≠ 0 := by
      by_contra hall; push Not at hall; exact hA i (LinearMap.ext hall)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h0 ↦ hv (by rw [h0, map_zero])
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hy_mem : x + (r / (2 * ‖v‖)) • v ∈ ball x r := by
      rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      have heq : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [hv_pos.ne']
      linarith
    have hy0 : eval (A i) (x + (r / (2 * ‖v‖)) • v) = 0 := interior_subset (hball hy_mem)
    have hx0 : eval (A i) x = 0 := interior_subset hx
    rw [eval_add_smul, hx0, zero_add] at hy0
    exact (mul_eq_zero.mp hy0).elim (div_pos hr (by positivity)).ne' hv
  have hunion0 : volume (⋃ i : ι, {x : EuclideanSpace ℝ (Fin d) | eval (A i) x = 0}) = 0 := by
    refine le_antisymm ?_ bot_le
    calc volume (⋃ i : ι, {x : EuclideanSpace ℝ (Fin d) | eval (A i) x = 0})
        ≤ ∑' i : ι, volume {x : EuclideanSpace ℝ (Fin d) | eval (A i) x = 0} :=
          measure_iUnion_le _
      _ = 0 := by simp [hzero]
  exact measure_mono_null hsub hunion0

/-- **Hyperplane cutting upper bound.** Any `n` affine hyperplanes in `EuclideanSpace ℝ (Fin d)` cut
`ℝ^d` into at most `∑ k ∈ Finset.range (d + 1), n.choose k` full-dimensional regions. -/
theorem card_regions_le_sum_choose {n d : ℕ}
    (A : Fin n → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ) :
    Fintype.card (FaceOfDim A d) ≤ ∑ k ∈ Finset.range (d + 1), n.choose k := by
  have h := card_faceOfDim_top_le A
  dsimp only at h
  have hcard : @Fintype.card (Fin n) (Fintype.ofFinite (Fin n)) = n := by
    rw [Fintype.card_eq_nat_card, Nat.card_fin]
  rw [finrank_euclideanSpace_fin, hcard] at h
  exact h

/-- **Attainment of the hyperplane cutting bound.** For every `n : ℕ` and `d : ℕ`, the moment-curve
arrangement `momentArrangement n d` cuts `EuclideanSpace ℝ (Fin d)` into exactly
`∑ k ∈ Finset.range (d + 1), n.choose k` full-dimensional regions. -/
theorem card_momentArrangement_regions (n d : ℕ) :
    Fintype.card (FaceOfDim (momentArrangement n d) d) =
      ∑ k ∈ Finset.range (d + 1), n.choose k := by
  classical
  refine le_antisymm (card_regions_le_sum_choose (momentArrangement n d)) ?_
  let Dom : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powerset.filter fun S ↦ #S ≤ d
  have hDom_card : #Dom = ∑ k ∈ Finset.range (d + 1), n.choose k := by
    have hpart : Dom = (Finset.range (d + 1)).biUnion
        (fun k ↦ (Finset.univ : Finset (Fin n)).powersetCard k) := by
      ext S
      simp only [Dom, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨fun h ↦ ⟨#S, Nat.lt_succ_of_le h, rfl⟩, fun ⟨k, hk, hcard⟩ ↦ by omega⟩
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · intro k₁ _ k₂ _ hne
      change Disjoint ((Finset.univ : Finset (Fin n)).powersetCard k₁)
        ((Finset.univ : Finset (Fin n)).powersetCard k₂)
      rw [Finset.disjoint_left]
      intro S hS₁ hS₂
      exact hne ((Finset.mem_powersetCard.mp hS₁).2.symm.trans (Finset.mem_powersetCard.mp hS₂).2)
  have hpt : ∀ S : Dom, ∃ x : EuclideanSpace ℝ (Fin d),
      (∀ i : Fin n, eval (momentArrangement n d i) x ≠ 0) ∧
      (∀ i : Fin n,
        (eval (momentArrangement n d i) x < 0 ↔ Odd #(S.1.filter (fun s ↦ i ≤ s)))) := by
    intro S
    have hS_le : #S.1 ≤ d := (Finset.mem_filter.mp S.2).2
    let eS : Fin #S.1 ≃ S.1 := S.1.equivFin.symm
    let r : Fin d → ℝ := fun m ↦
      if h : (m : ℕ) < #S.1 then ((eS ⟨m, h⟩).1 : ℝ) + 1 / 2 else -((m : ℝ) + 1)
    obtain ⟨a, ha⟩ := exists_monic_coeffs_prod_sub d r
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 a
    have hev (i : Fin n) : eval (momentArrangement n d i) x = ∏ m : Fin d, ((i : ℝ) - r m) := by
      rw [momentArrangement_apply]
      simpa [x, mul_comm] using ha (i : ℝ)
    have hsplit (i : Fin n) :
        ∏ m : Fin d, ((i : ℝ) - r m) =
          (∏ s ∈ S.1, ((i : ℝ) - ((s : ℝ) + 1 / 2))) *
            ∏ m ∈ Finset.univ.filter (fun m : Fin d ↦ ¬ (m : ℕ) < #S.1),
              ((i : ℝ) + ((m : ℝ) + 1)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun m : Fin d ↦ (m : ℕ) < #S.1)]
      congr 1
      · refine Finset.prod_bij (fun m hm ↦ (eS ⟨m, (Finset.mem_filter.mp hm).2⟩).1) ?_ ?_ ?_ ?_
        · intro m hm; exact (eS ⟨m, (Finset.mem_filter.mp hm).2⟩).2
        · intro m₁ hm₁ m₂ hm₂ hEq
          have hsub_eq : eS ⟨m₁, (Finset.mem_filter.mp hm₁).2⟩ =
              eS ⟨m₂, (Finset.mem_filter.mp hm₂).2⟩ := Subtype.ext hEq
          have hfin_eq : (⟨m₁, (Finset.mem_filter.mp hm₁).2⟩ : Fin #S.1) =
              ⟨m₂, (Finset.mem_filter.mp hm₂).2⟩ := eS.injective hsub_eq
          exact Fin.ext (congrArg (Fin.val : Fin #S.1 → ℕ) hfin_eq)
        · intro s hs
          let idx := eS.symm ⟨s, hs⟩
          exact ⟨⟨idx.1, idx.2.trans_le hS_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.2⟩, by simp [idx]⟩
        · intro m hm
          have hlt := (Finset.mem_filter.mp hm).2
          simp [r, hlt]
      · refine Finset.prod_congr rfl fun m hm ↦ ?_
        have hnlt := (Finset.mem_filter.mp hm).2
        simp only [r, hnlt, ↓reduceDIte]
        ring
    have hpos_tail (i : Fin n) :
        0 < ∏ m ∈ Finset.univ.filter (fun m : Fin d ↦ ¬ (m : ℕ) < #S.1),
            ((i : ℝ) + ((m : ℝ) + 1)) :=
      Finset.prod_pos fun m _ ↦ by positivity
    have hprod_S (i : Fin n) :
        (∏ s ∈ S.1, ((i : ℝ) - ((s : ℝ) + 1 / 2)) ≠ 0) ∧
          (∏ s ∈ S.1, ((i : ℝ) - ((s : ℝ) + 1 / 2)) < 0 ↔
            Odd #(S.1.filter (fun s ↦ i ≤ s))) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S.1 (fun s ↦ i ≤ s)]
      have hpos_gt : 0 < ∏ s ∈ S.1.filter (fun s ↦ ¬ i ≤ s), ((i : ℝ) - ((s : ℝ) + 1 / 2)) := by
        refine Finset.prod_pos fun s hs ↦ ?_
        have hgt : s < i := not_le.mp (Finset.mem_filter.mp hs).2
        have hle1 : (s : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith
      have hneg_le : ∀ T : Finset (Fin n), (∀ s ∈ T, i ≤ s) →
          (∏ s ∈ T, ((i : ℝ) - ((s : ℝ) + 1 / 2)) ≠ 0) ∧
            (∏ s ∈ T, ((i : ℝ) - ((s : ℝ) + 1 / 2)) < 0 ↔ Odd #T) := by
        intro T
        refine Finset.induction_on T (by simp) fun a U haU ih hle_all ↦ ?_
        have ha_le : (i : ℝ) ≤ (a : ℝ) := by exact_mod_cast hle_all a (Finset.mem_insert_self a U)
        have ha_neg : (i : ℝ) - ((a : ℝ) + 1 / 2) < 0 := by linarith
        obtain ⟨hU_ne, hU_odd⟩ := ih (fun s hs ↦ hle_all s (Finset.mem_insert_of_mem hs))
        rw [Finset.prod_insert haU, Finset.card_insert_of_notMem haU, Nat.odd_add_one, ← hU_odd]
        refine ⟨mul_ne_zero ha_neg.ne hU_ne, ?_⟩
        rcases lt_or_gt_of_ne hU_ne with hU_lt | hU_gt
        · constructor
          · intro hmul
            exact False.elim (not_lt_of_gt (mul_pos_of_neg_of_neg ha_neg hU_lt) hmul)
          · intro hnot
            exact False.elim (hnot hU_lt)
        · constructor
          · intro _
            exact not_lt_of_gt hU_gt
          · intro _
            exact mul_neg_of_neg_of_pos ha_neg hU_gt
      obtain ⟨hne1, hlt1⟩ := hneg_le (S.1.filter (fun s ↦ i ≤ s))
        (fun _ hs ↦ (Finset.mem_filter.mp hs).2)
      refine ⟨mul_ne_zero hne1 hpos_gt.ne', ?_⟩
      rw [← hlt1]
      exact ⟨fun h ↦ (mul_neg_iff.mp h).elim
          (fun ⟨_, hp⟩ ↦ absurd hp (not_lt_of_gt hpos_gt)) And.left,
        fun h ↦ mul_neg_of_neg_of_pos h hpos_gt⟩
    refine ⟨x, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hev, hsplit]
      exact mul_ne_zero (hprod_S i).1 (hpos_tail i).ne'
    · rw [hev, hsplit, ← (hprod_S i).2]
      exact ⟨fun h ↦ (mul_neg_iff.mp h).elim
          (fun ⟨_, hp⟩ ↦ absurd hp (not_lt_of_gt (hpos_tail i))) And.left,
        fun h ↦ mul_neg_of_neg_of_pos h (hpos_tail i)⟩
  choose xpt hx_ne hx_neg using hpt
  let φ : Dom → FaceOfDim (momentArrangement n d) d := fun S ↦
    ⟨faceAt (momentArrangement n d) (xpt S),
      (isOpen_and_faceDim_eq_of_forall_eval_ne_zero _ (hx_ne S)).2⟩
  have hφ_inj : Function.Injective φ := by
    intro S₁ S₂ hEq
    have hface : faceAt (momentArrangement n d) (xpt S₁) =
        faceAt (momentArrangement n d) (xpt S₂) := congrArg Subtype.val hEq
    have hs := (faceAt_eq_iff _ _ _).mp hface
    have hodd_eq : ∀ i : Fin n,
        (Odd #(S₁.1.filter (fun s ↦ i ≤ s)) ↔ Odd #(S₂.1.filter (fun s ↦ i ≤ s))) := fun i ↦ by
      have hi := congrFun hs i
      rw [signVector_apply, signVector_apply] at hi
      rw [← hx_neg S₁ i, ← hx_neg S₂ i]
      rcases lt_or_gt_of_ne (hx_ne S₁ i) with h₁ | h₁ <;>
        rcases lt_or_gt_of_ne (hx_ne S₂ i) with h₂ | h₂
      · exact ⟨fun _ ↦ h₂, fun _ ↦ h₁⟩
      · rw [sign_neg h₁, sign_pos h₂] at hi; cases hi
      · rw [sign_pos h₁, sign_neg h₂] at hi; cases hi
      · exact ⟨fun h ↦ absurd h (not_lt_of_gt h₁), fun h ↦ absurd h (not_lt_of_gt h₂)⟩
    apply Subtype.ext; ext i
    have hstep : ∀ (T : Finset (Fin n)),
        #(T.filter (fun s ↦ i ≤ s)) =
          (if i ∈ T then 1 else 0) + #(T.filter (fun s ↦ i < s)) := fun T ↦ by
      have heq_f : T.filter (fun s ↦ i ≤ s) =
          (if i ∈ T then {i} else ∅) ∪ T.filter (fun s ↦ i < s) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_union]
        by_cases hsi : s = i
        · subst hsi; split_ifs with hiT <;> simp [hiT]
        · have hiff : i ≤ s ↔ i < s := ⟨fun h ↦ lt_of_le_of_ne h (Ne.symm hsi), le_of_lt⟩
          split_ifs with hiT <;> simp [hsi, hiff]
      have hdisj : Disjoint (if i ∈ T then ({i} : Finset (Fin n)) else ∅)
          (T.filter (fun s ↦ i < s)) := by
        split_ifs <;> simp
      rw [heq_f, Finset.card_union_of_disjoint hdisj]
      split_ifs <;> simp
    have hlt_odd : Odd #(S₁.1.filter (fun s ↦ i < s)) ↔ Odd #(S₂.1.filter (fun s ↦ i < s)) := by
      by_cases hi1 : (i : ℕ) + 1 < n
      · let i' : Fin n := ⟨(i : ℕ) + 1, hi1⟩
        have hfilt_eq (T : Finset (Fin n)) :
            T.filter (fun s ↦ i < s) = T.filter (fun s ↦ i' ≤ s) := by
          ext s
          simp only [Finset.mem_filter, Fin.lt_def, Fin.le_def, i']
          exact ⟨fun ⟨hs, h⟩ ↦ ⟨hs, Nat.succ_le_of_lt h⟩, fun ⟨hs, h⟩ ↦ ⟨hs, Nat.lt_of_succ_le h⟩⟩
        rw [hfilt_eq S₁.1, hfilt_eq S₂.1]
        exact hodd_eq i'
      · have hemp (T : Finset (Fin n)) : T.filter (fun s ↦ i < s) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro s _; rw [Fin.lt_def]; have := s.2; omega
        rw [hemp S₁.1, hemp S₂.1]
    have h1 := hodd_eq i
    rw [hstep S₁.1, hstep S₂.1] at h1
    by_cases hm1 : i ∈ S₁.1 <;> by_cases hm2 : i ∈ S₂.1
    · simp [hm1, hm2]
    · simp only [hm1, hm2, ↓reduceIte, zero_add, add_comm 1, Nat.odd_add_one] at h1
      exfalso
      rcases Decidable.em (Odd #(S₁.1.filter (fun s ↦ i < s))) with ho | ho
      · exact h1.mpr (hlt_odd.mp ho) ho
      · exact ho (hlt_odd.mpr (h1.mp ho))
    · simp only [hm1, hm2, ↓reduceIte, zero_add, add_comm 1, Nat.odd_add_one] at h1
      exfalso
      rcases Decidable.em (Odd #(S₂.1.filter (fun s ↦ i < s))) with ho | ho
      · exact h1.mp (hlt_odd.mpr ho) ho
      · exact ho (hlt_odd.mp (h1.mpr ho))
    · simp [hm1, hm2]
  calc ∑ k ∈ Finset.range (d + 1), n.choose k
      = #Dom := hDom_card.symm
    _ = Fintype.card Dom := (Fintype.card_coe Dom).symm
    _ ≤ Fintype.card (FaceOfDim (momentArrangement n d) d) :=
        Fintype.card_le_of_injective φ hφ_inj

/-- **Existential maximum-region theorem.** For every `n : ℕ` and `1 ≤ d`, there exists an
arrangement `A` of `n` pairwise distinct affine hyperplanes with nonzero normals in
`EuclideanSpace ℝ (Fin d)` cutting `ℝ^d` into `∑ k ∈ Finset.range (d + 1), n.choose k`
full-dimensional regions. -/
theorem exists_arrangement_card_regions_eq_sum_choose (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ∃ A : Fin n → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ,
      (∀ i, (A i).1 ≠ 0) ∧
      (Pairwise fun i₁ i₂ ↦ {x | eval (A i₁) x = 0} ≠ {x | eval (A i₂) x = 0}) ∧
      Fintype.card (FaceOfDim A d) = ∑ k ∈ Finset.range (d + 1), n.choose k :=
  ⟨momentArrangement n d, momentArrangement_normal_ne_zero hd,
    momentArrangement_hyperplanes_ne hd, card_momentArrangement_regions n d⟩

/-- Universal polynomial bound `∑_{k=0}^d n.choose k ≤ (n + 1) ^ d` valid for all `n, d : ℕ`. -/
theorem sum_choose_le_add_one_pow (n d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), n.choose k ≤ (n + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hchoose : n.choose (d + 1) ≤ n ^ (d + 1) :=
      (Nat.le_mul_of_pos_left _ (Nat.factorial_pos (d + 1))).trans
        (Nat.descFactorial_eq_factorial_mul_choose n (d + 1) ▸ Nat.descFactorial_le_pow n (d + 1))
    have hpow : n ^ (d + 1) ≤ n * (n + 1) ^ d := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left n (Nat.pow_le_pow_left (Nat.le_succ n) d)
    calc ∑ k ∈ Finset.range (d + 1), n.choose k + n.choose (d + 1)
        ≤ (n + 1) ^ d + n * (n + 1) ^ d := Nat.add_le_add ih (hchoose.trans hpow)
      _ = (n + 1) ^ d * (n + 1) := by ring

/-- Universal polynomial region bound: any `n` affine hyperplanes in `EuclideanSpace ℝ (Fin d)`
determine at most `(n + 1) ^ d` full-dimensional regions. -/
theorem card_regions_le_add_one_pow {n d : ℕ}
    (A : Fin n → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ) :
    Fintype.card (FaceOfDim A d) ≤ (n + 1) ^ d :=
  (card_regions_le_sum_choose A).trans (sum_choose_le_add_one_pow n d)

/-- Exact characterization of the inequality `∑_{k=0}^d n.choose k ≤ n ^ d`: it holds if and only
if `d = 0` or `2 ≤ d ∧ 2 ≤ n`. -/
theorem sum_choose_le_pow_iff (n d : ℕ) :
    (∑ k ∈ Finset.range (d + 1), n.choose k ≤ n ^ d) ↔ d = 0 ∨ (2 ≤ d ∧ 2 ≤ n) := by
  constructor
  · intro hle
    rcases d with _ | _ | d
    · exact Or.inl rfl
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.choose_zero_right, Nat.choose_one_right, pow_one] at hle
      omega
    · right
      refine ⟨by omega, ?_⟩
      rcases n with _ | _ | n
      · have hpos : 1 ≤ ∑ k ∈ Finset.range (d + 3), (0 : ℕ).choose k := by
          rw [Finset.sum_range_succ']; simp
        have hz : (0 : ℕ) ^ (d + 2) = 0 := zero_pow (by omega)
        rw [hz] at hle
        exact absurd (hpos.trans hle) (by decide)
      · have hge2 : 2 ≤ ∑ k ∈ Finset.range (d + 3), (1 : ℕ).choose k := by
          have hsub : Finset.range 2 ⊆ Finset.range (d + 3) := Finset.range_mono (by omega)
          calc 2 = ∑ k ∈ Finset.range 2, (1 : ℕ).choose k := by simp [Finset.sum_range_succ]
            _ ≤ ∑ k ∈ Finset.range (d + 3), (1 : ℕ).choose k := Finset.sum_le_sum_of_subset hsub
        have hone : (1 : ℕ) ^ (d + 2) = 1 := one_pow _
        rw [hone] at hle
        exact absurd (hge2.trans hle) (by decide)
      · omega
  · rintro (rfl | ⟨hd, hn⟩)
    · simp
    · obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
      induction m with
      | zero =>
        simp only [zero_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_two_right]
        have hmul : 2 * (1 + n + n * (n - 1) / 2) ≤ 2 * n ^ 2 := by
          have hdiv : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
            Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
          have hexp : n * (n - 1) + 2 * n = n ^ 2 + n := by
            cases n with
            | zero => omega
            | succ k => simp only [Nat.add_sub_cancel]; ring
          have hn2 : n + 2 ≤ n ^ 2 := by nlinarith
          omega
        omega
      | succ m ih =>
        set p := m + 2
        have hp_ih : ∑ k ∈ Finset.range (p + 1), n.choose k ≤ n ^ p := ih (by omega)
        rw [show m + 1 + 2 = p + 1 from by omega, Finset.sum_range_succ]
        have h1 : 2 * ∑ k ∈ Finset.range (p + 1), n.choose k ≤ n ^ (p + 1) := by
          calc 2 * ∑ k ∈ Finset.range (p + 1), n.choose k
              ≤ 2 * n ^ p := Nat.mul_le_mul_left 2 hp_ih
            _ ≤ n * n ^ p := Nat.mul_le_mul_right (n ^ p) hn
            _ = n ^ (p + 1) := (pow_succ' n p).symm
        have h2 : 2 * n.choose (p + 1) ≤ n ^ (p + 1) := by
          have hfac : 2 ≤ (p + 1).factorial := by
            have : 2 ≤ p + 1 := by omega
            exact (Nat.self_le_factorial (p + 1)).trans' this
          calc 2 * n.choose (p + 1)
              ≤ (p + 1).factorial * n.choose (p + 1) := Nat.mul_le_mul_right _ hfac
            _ = n.descFactorial (p + 1) :=
                (Nat.descFactorial_eq_factorial_mul_choose n (p + 1)).symm
            _ ≤ n ^ (p + 1) := Nat.descFactorial_le_pow n (p + 1)
        omega

/-- **Hyperplane cutting `n ^ d` bound (for `2 ≤ d` and `2 ≤ n`).** Whenever `2 ≤ d` and `2 ≤ n`,
any `n` affine hyperplanes in `EuclideanSpace ℝ (Fin d)` determine at most `n ^ d`
full-dimensional regions. -/
theorem card_regions_le_pow_of_two_le {n d : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (A : Fin n → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ) :
    Fintype.card (FaceOfDim A d) ≤ n ^ d :=
  (card_regions_le_sum_choose A).trans ((sum_choose_le_pow_iff n d).mpr (Or.inr ⟨hd, hn⟩))

/-- **One-dimensional counterexample to the secondary `n ^ d` inequality.** For every `n : ℕ`, the
`n` distinct affine hyperplanes `momentArrangement n 1` in `EuclideanSpace ℝ (Fin 1)` determine
`n + 1` full-dimensional intervals, strictly exceeding `n ^ 1 = n`. -/
theorem momentArrangement_finOne_card_regions_gt_pow (n : ℕ) :
    (∀ i, (momentArrangement n 1 i).1 ≠ 0) ∧
    (Pairwise fun i₁ i₂ ↦
      {x | eval (momentArrangement n 1 i₁) x = 0} ≠
        {x | eval (momentArrangement n 1 i₂) x = 0}) ∧
    Fintype.card (FaceOfDim (momentArrangement n 1) 1) = n + 1 ∧
    n ^ 1 < Fintype.card (FaceOfDim (momentArrangement n 1) 1) := by
  have hcard : Fintype.card (FaceOfDim (momentArrangement n 1) 1) = n + 1 := by
    rw [card_momentArrangement_regions]
    simp [Finset.sum_range_succ, add_comm]
  exact ⟨momentArrangement_normal_ne_zero le_rfl, momentArrangement_hyperplanes_ne le_rfl,
    hcard, by rw [hcard, pow_one]; omega⟩

/-! ### 5. `h`-Partite Ramsey and Hypergraph Supersaturation Interfaces -/

/-- **`h`-partite Ramsey theorem for arbitrary finite color types of bounded cardinality.**
Given `1 ≤ h`, `1 ≤ m`, and `1 ≤ q`, there exists `M ≥ 1` such that for any vertex type `V`, any
finite nonempty color type `C` with `Fintype.card C ≤ q`, any `h`-tuple of finite vertex sets
`A : Fin h → Finset V` with `∀ i, M ≤ #(A i)`, and any coloring `col : (Fin h → V) → C`, there
exist a color `c : C` and subsets `B i ⊆ A i` of size `m` on whose product `col` is constantly
equal to `c`. -/
theorem exists_monochromatic_complete_partite_of_card_le.{u, v} {h m q : ℕ}
    (hh : 1 ≤ h) (hm : 1 ≤ m) (hq : 1 ≤ q) :
    ∃ M : ℕ, 1 ≤ M ∧
      ∀ {V : Type u} [DecidableEq V] {C : Type v} [Fintype C] [Nonempty C],
        Fintype.card C ≤ q →
        ∀ (A : Fin h → Finset V) (col : (Fin h → V) → C),
          (∀ i, M ≤ #(A i)) →
          ∃ (c : C) (B : Fin h → Finset V),
            (∀ i, B i ⊆ A i) ∧
            (∀ i, #(B i) = m) ∧
            (∀ f : Fin h → V, (∀ i, f i ∈ B i) → col f = c) := by
  obtain ⟨M, hM, hRam⟩ :=
    PaperLib.UniformHypergraph.exists_monochromatic_complete_partite.{u} hh hm hq
  refine ⟨M, hM, fun {V} _ {C} _ _ hC A col hA ↦ ?_⟩
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card C ≤ Fintype.card (Fin q) by rw [Fintype.card_fin]; exact hC)
  obtain ⟨c_fin, B, hBA, hBcard, hmono⟩ := hRam A (fun f ↦ emb (col f)) hA
  have hBne : ∀ i : Fin h, (B i).Nonempty := fun i ↦
    Finset.card_pos.mp (by rw [hBcard i]; omega)
  let f₀ : Fin h → V := fun i ↦ (hBne i).choose
  have hf₀ : ∀ i, f₀ i ∈ B i := fun i ↦ (hBne i).choose_spec
  refine ⟨col f₀, B, hBA, hBcard, fun f hf ↦ emb.injective ?_⟩
  rw [hmono f hf, hmono f₀ hf₀]

/-- **Hypergraph supersaturation on `Fin n`.** For positive integers `h, m` and `α > 0`, there
exist `γ > 0` and `N₀ ≥ h * m` such that for every `n ≥ N₀` and every `h`-uniform hypergraph `H`
on `Fin n` with at least `α * n.choose h` edges, `H` contains at least `γ * n ^ (h * m)` copies of
`L_h(m)` (`#(H.completePartiteSpanFinset m) ≥ γ * n ^ (h * m)`). -/
theorem exists_supersaturation_fin {h m : ℕ} (hh : 1 ≤ h) (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α) :
    ∃ (γ : ℝ) (N₀ : ℕ), 0 < γ ∧ h * m ≤ N₀ ∧
      ∀ {n : ℕ}, N₀ ≤ n →
        ∀ (H : TauCeti.UniformHypergraph h (Fin n)),
          α * (n.choose h : ℝ) ≤ (#H.edges : ℝ) →
          γ * ((n : ℝ) ^ (h * m)) ≤ (#(H.completePartiteSpanFinset m) : ℝ) := by
  obtain ⟨γ, N₀, hγ, hN₀, hsat⟩ :=
    PaperLib.UniformHypergraph.exists_supersaturation_complete_partite.{0} hh hm hα
  refine ⟨γ, N₀, hγ, hN₀, fun {n} hn H hdens ↦ ?_⟩
  simpa [Fintype.card_fin] using hsat H (by simpa [Fintype.card_fin] using hn)
    (by simpa [Fintype.card_fin] using hdens)

end Papers.arxiv_2402_12268

end
