module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Wouter Meulemans,
   Bettina Speckmann, "Greedy Monochromatic Island Partitions", arXiv:2402.13340,
   https://arxiv.org/abs/2402.13340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13340.IslandArrangement

import CslibFrontier.Algorithms.Lean.SetCover.Greedy
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Bold Overlap-Greedy Upper Bound and Literal Arrangement Counterexample (Section 3.1)

Formalizes the remainder of Section 3.1 of *Greedy Monochromatic Island Partitions*
(`arXiv:2402.13340`):

1. **Counterexample to literal `def:island-arrangement` (`main.tex:498-505`)**: 12-point 4-color
   hollow-frame configuration (`not_exists_literalIslandArrangement_fourFrame`) plus the `i = 1`
   boundary witness for `lemma:bold:augmentation`.
2. **Compatible island partition extraction** (`extract_compatible_islandPartition`).
3. **Overlap-greedy length bound** (`exists_isOverlapGreedyRun`, `overlapGreedy_length_le`) via
   `Cslib.Algorithms.Lean.SetCover.greedy` and `sum_greedy_le_one_add_log_mul`.
4. **Corollary `boldOverlapGreedy`** (`boldOverlapGreedy_approxRatio`, `main.tex:623-625`):
   `O(Opt_P ^ 2 * log ^ 2 n)` approximation ratio with non-vacuity witness.

## Main definitions

* `Papers.arxiv_2402_13340.IsLiteralIslandArrangement`: literal planar-subdivision formulation
  of Definition `def:island-arrangement` (`main.tex:498-505`).

## Main results

* `Papers.arxiv_2402_13340.not_exists_literalIslandArrangement_fourFrame`: 12-point general-
  position counterexample to literal Definition `def:island-arrangement`.
* `Papers.arxiv_2402_13340.extract_compatible_islandPartition`: compatible partition extraction.
* `Papers.arxiv_2402_13340.overlapGreedy_length_le`: logarithmic overlap-greedy cover bound.
* `Papers.arxiv_2402_13340.boldOverlapGreedy_approxRatio`: **Corollary `boldOverlapGreedy`**
  (`main.tex:623-625`).
-/

public section

namespace Papers.arxiv_2402_13340


/-- The literal planar-subdivision requirements of Definition `def:island-arrangement`
(`main.tex:498-505`): a finite straight-line skeleton `Skel = (V : Set Point) ∪ ⋃_{(u,v) ∈ E} [u,v]`
such that:
1. every bounded connected component (face) of `ℝ² \ Skel` is convex,
2. every bounded feature (the skeleton and every bounded face) is contained in `CH(I_j)` for some
   `I_j` in `L`, and
3. every `CH(I_j)` is covered by bounded features (equivalently, disjoint from every unbounded
   connected component of `ℝ² \ Skel`). -/
def IsLiteralIslandArrangement (L : List (Finset Point))
    (V : Finset Point) (E : Finset (Point × Point)) : Prop :=
  let Skel : Set Point :=
    (V : Set Point) ∪ ⋃ e ∈ E, segment ℝ e.1 e.2
  (∀ x ∈ Skelᶜ, Bornology.IsBounded (connectedComponentIn Skelᶜ x) →
    Convex ℝ (connectedComponentIn Skelᶜ x)) ∧
  (Skel ⊆ ⋃ I ∈ L, convexHull ℝ (I : Set Point)) ∧
  (∀ x ∈ Skelᶜ, Bornology.IsBounded (connectedComponentIn Skelᶜ x) →
    ∃ I ∈ L, connectedComponentIn Skelᶜ x ⊆ convexHull ℝ (I : Set Point)) ∧
  (∀ x ∈ Skelᶜ, ¬ Bornology.IsBounded (connectedComponentIn Skelᶜ x) →
    Disjoint (connectedComponentIn Skelᶜ x) (⋃ I ∈ L, convexHull ℝ (I : Set Point)))

theorem isLiteralIslandArrangement_iff {L : List (Finset Point)}
    {V : Finset Point} {E : Finset (Point × Point)} :
    IsLiteralIslandArrangement L V E ↔
      let Skel : Set Point := (V : Set Point) ∪ ⋃ e ∈ E, segment ℝ e.1 e.2
      (∀ x ∈ Skelᶜ, Bornology.IsBounded (connectedComponentIn Skelᶜ x) →
        Convex ℝ (connectedComponentIn Skelᶜ x)) ∧
      (Skel ⊆ ⋃ I ∈ L, convexHull ℝ (I : Set Point)) ∧
      (∀ x ∈ Skelᶜ, Bornology.IsBounded (connectedComponentIn Skelᶜ x) →
        ∃ I ∈ L, connectedComponentIn Skelᶜ x ⊆ convexHull ℝ (I : Set Point)) ∧
      (∀ x ∈ Skelᶜ, ¬ Bornology.IsBounded (connectedComponentIn Skelᶜ x) →
        Disjoint (connectedComponentIn Skelᶜ x) (⋃ I ∈ L, convexHull ℝ (I : Set Point))) :=
  Iff.rfl

/-- Four monochromatic triangles forming a hollow frame around `(0, 0)`. -/
noncomputable def fourFrameTri : Fin 4 → Finset Point
  | ⟨0, _⟩ => {pt (-6) 1, pt 6 2, pt 1 5}
  | ⟨1, _⟩ => {pt 1 6, pt 2 (-6), pt 5 (-1)}
  | ⟨2, _⟩ => {pt 6 (-1), pt (-6) (-2), pt (-1) (-5)}
  | ⟨3, _⟩ => {pt (-1) (-6), pt (-2) 6, pt (-5) 1}

/-- The 12-point hollow-frame point set. -/
noncomputable def fourFramePoints : Finset Point :=
  Finset.univ.biUnion fourFrameTri

/-- Four-coloring assigning color `k` to points of `fourFrameTri k`. -/
noncomputable def fourFrameColor (p : Point) : Fin 4 :=
  if p ∈ fourFrameTri 0 then 0
  else if p ∈ fourFrameTri 1 then 1
  else if p ∈ fourFrameTri 2 then 2
  else 3

private lemma fourFrameTri_disjoint :
    Pairwise fun i j : Fin 4 ↦ Disjoint (fourFrameTri i) (fourFrameTri j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro p hpi hpj
  fin_cases i <;> fin_cases j <;>
    first
    | exact hij rfl
    | (simp only [fourFrameTri, Finset.mem_insert, Finset.mem_singleton] at hpi hpj
       rcases hpi with rfl | rfl | rfl <;> rcases hpj with h | h | h <;>
         (rw [pt_inj] at h; norm_num at h))

private lemma fourFrameColor_eq {k : Fin 4} {p : Point} (hp : p ∈ fourFrameTri k) :
    fourFrameColor p = k := by
  have hdisj : ∀ j : Fin 4, j ≠ k → p ∉ fourFrameTri j := fun j hjk hmem ↦
    Finset.disjoint_left.mp (fourFrameTri_disjoint hjk) hmem hp
  fin_cases k
  · have h0 : p ∈ fourFrameTri 0 := hp
    simp [fourFrameColor, h0]
  · have h1 : p ∈ fourFrameTri 1 := hp
    have h0 : p ∉ fourFrameTri 0 := hdisj 0 (by decide)
    simp [fourFrameColor, h0, h1]
  · have h2 : p ∈ fourFrameTri 2 := hp
    have h0 : p ∉ fourFrameTri 0 := hdisj 0 (by decide)
    have h1 : p ∉ fourFrameTri 1 := hdisj 1 (by decide)
    simp [fourFrameColor, h0, h1, h2]
  · have h0 : p ∉ fourFrameTri 0 := hdisj 0 (by decide)
    have h1 : p ∉ fourFrameTri 1 := hdisj 1 (by decide)
    have h2 : p ∉ fourFrameTri 2 := hdisj 2 (by decide)
    simp [fourFrameColor, h0, h1, h2]

private lemma fourFrameTri_bounds (k : Fin 4) {x : Point}
    (hx : x ∈ convexHull ℝ (fourFrameTri k : Set Point)) :
    (k = 0 → 1 ≤ x 1) ∧ (k = 1 → 1 ≤ x 0) ∧ (k = 2 → x 1 ≤ -1) ∧ (k = 3 → x 0 ≤ -1) := by
  have hconv_ge1 : Convex ℝ {p : Point | (1 : ℝ) ≤ p 1} := fun a ha b hb u v hu hv huv ↦ by
    change 1 ≤ u * a 1 + v * b 1
    have ha' : 1 ≤ a 1 := ha; have hb' : 1 ≤ b 1 := hb; nlinarith
  have hconv_ge0 : Convex ℝ {p : Point | (1 : ℝ) ≤ p 0} := fun a ha b hb u v hu hv huv ↦ by
    change 1 ≤ u * a 0 + v * b 0
    have ha' : 1 ≤ a 0 := ha; have hb' : 1 ≤ b 0 := hb; nlinarith
  have hconv_le1 : Convex ℝ {p : Point | p 1 ≤ (-1 : ℝ)} := fun a ha b hb u v hu hv huv ↦ by
    change u * a 1 + v * b 1 ≤ -1
    have ha' : a 1 ≤ -1 := ha; have hb' : b 1 ≤ -1 := hb; nlinarith
  have hconv_le0 : Convex ℝ {p : Point | p 0 ≤ (-1 : ℝ)} := fun a ha b hb u v hu hv huv ↦ by
    change u * a 0 + v * b 0 ≤ -1
    have ha' : a 0 ≤ -1 := ha; have hb' : b 0 ≤ -1 := hb; nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    exact convexHull_min (fun p hp ↦ by
      simp only [fourFrameTri, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;> change 1 ≤ _ <;> simp) hconv_ge1 hx
  · rintro rfl
    exact convexHull_min (fun p hp ↦ by
      simp only [fourFrameTri, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;> change 1 ≤ _ <;> simp) hconv_ge0 hx
  · rintro rfl
    exact convexHull_min (fun p hp ↦ by
      simp only [fourFrameTri, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;> change _ ≤ -1 <;> simp) hconv_le1 hx
  · rintro rfl
    exact convexHull_min (fun p hp ↦ by
      simp only [fourFrameTri, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;> change _ ≤ -1 <;> simp) hconv_le0 hx

private lemma fourFrameTri_card (k : Fin 4) : (fourFrameTri k).card = 3 := by
  fin_cases k <;>
    simp [fourFrameTri, Finset.card_insert_of_notMem, pt_inj]

private lemma mem_convexHull_triple {a b c x : Point} {u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hsum : u + v + w = 1)
    (hx : x = u • a + v • b + w • c) :
    x ∈ convexHull ℝ ({a, b, c} : Set Point) := by
  rw [hx]
  by_cases h1 : u + v = 0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    have hw1 : w = 1 := by linarith
    rw [hu0, hv0, hw1]; simp only [zero_smul, add_zero, zero_add, one_smul]
    exact subset_convexHull ℝ _ (by simp)
  · have huv_pos : 0 < u + v := lt_of_le_of_ne (by linarith) (Ne.symm h1)
    have hab : (u / (u + v)) • a + (v / (u + v)) • b ∈ convexHull ℝ ({a, b, c} : Set Point) :=
      (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (div_nonneg hu huv_pos.le) (div_nonneg hv huv_pos.le)
        (by rw [← add_div, div_self huv_pos.ne'])
    have hcomb := (convex_convexHull ℝ _) hab
      (subset_convexHull ℝ ({a, b, c} : Set Point) (by simp : c ∈ ({a, b, c} : Set Point)))
      huv_pos.le hw hsum
    have heq : (u + v) • ((u / (u + v)) • a + (v / (u + v)) • b) + w • c =
        u • a + v • b + w • c := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ huv_pos.ne',
        mul_div_cancel₀ _ huv_pos.ne']
    rwa [heq] at hcomb

private def fourFrameCoords : Fin 12 → ℤ × ℤ
  | 0 => (-6, 1)  | 1 => (6, 2)   | 2 => (1, 5)
  | 3 => (1, 6)   | 4 => (2, -6)  | 5 => (5, -1)
  | 6 => (6, -1)  | 7 => (-6, -2) | 8 => (-1, -5)
  | 9 => (-1, -6) | 10 => (-2, 6) | 11 => (-5, 1)

private def detInt (p q r : ℤ × ℤ) : ℤ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

private lemma fourFrameCoords_det_ne_zero_ord :
    ∀ i : Fin 12, ∀ j : Fin 12, i < j → ∀ k : Fin 12, j < k →
      detInt (fourFrameCoords i) (fourFrameCoords j) (fourFrameCoords k) ≠ 0 := by
  decide

private lemma fourFrameCoords_det_ne_zero {i j k : Fin 12}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    detInt (fourFrameCoords i) (fourFrameCoords j) (fourFrameCoords k) ≠ 0 := by
  have hswap12 : ∀ a b c : ℤ × ℤ, detInt b a c = -detInt a b c := fun a b c ↦ by
    simp only [detInt]; ring
  have hswap23 : ∀ a b c : ℤ × ℤ, detInt a c b = -detInt a b c := fun a b c ↦ by
    simp only [detInt]; ring
  rcases lt_or_gt_of_ne hij with h1 | h1 <;>
  rcases lt_or_gt_of_ne hik with h2 | h2 <;>
  rcases lt_or_gt_of_ne hjk with h3 | h3
  · exact fourFrameCoords_det_ne_zero_ord i j h1 k h3
  · rw [hswap23]; exact neg_ne_zero.mpr (fourFrameCoords_det_ne_zero_ord i k h2 j h3)
  · omega
  · rw [hswap23, hswap12]; simp only [neg_neg]
    exact fourFrameCoords_det_ne_zero_ord k i h2 j h1
  · rw [hswap12]; exact neg_ne_zero.mpr (fourFrameCoords_det_ne_zero_ord j i h1 k h2)
  · omega
  · rw [hswap12, hswap23]; simp only [neg_neg]
    exact fourFrameCoords_det_ne_zero_ord j k h3 i h2
  · rw [hswap12, hswap23, hswap12]; simp only [neg_neg, neg_ne_zero]
    exact fourFrameCoords_det_ne_zero_ord k j h3 i h1

private lemma mem_fourFramePoints_exists_coord {p : Point} (hp : p ∈ fourFramePoints) :
    ∃ i : Fin 12, p = pt (fourFrameCoords i).1 (fourFrameCoords i).2 := by
  simp only [fourFramePoints, Finset.mem_biUnion, Finset.mem_univ, true_and] at hp
  rcases hp with ⟨k, hk⟩
  fin_cases k <;>
    simp only [fourFrameTri, Finset.mem_insert, Finset.mem_singleton] at hk <;>
    rcases hk with rfl | rfl | rfl
  · exact ⟨0, by simp [fourFrameCoords]⟩
  · exact ⟨1, by simp [fourFrameCoords]⟩
  · exact ⟨2, by simp [fourFrameCoords]⟩
  · exact ⟨3, by simp [fourFrameCoords]⟩
  · exact ⟨4, by simp [fourFrameCoords]⟩
  · exact ⟨5, by simp [fourFrameCoords]⟩
  · exact ⟨6, by simp [fourFrameCoords]⟩
  · exact ⟨7, by simp [fourFrameCoords]⟩
  · exact ⟨8, by simp [fourFrameCoords]⟩
  · exact ⟨9, by simp [fourFrameCoords]⟩
  · exact ⟨10, by simp [fourFrameCoords]⟩
  · exact ⟨11, by simp [fourFrameCoords]⟩

private lemma fourFramePoints_inGeneralPosition : InGeneralPosition fourFramePoints := by
  rw [inGeneralPosition_iff]
  intro p hp q hq r hr hpq hpr hqr hcol
  have hdet0 : det2 (q - p) (r - p) = 0 := by
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    rcases hcol with ⟨p₀, v, hv⟩
    obtain ⟨tp, htp⟩ := hv p (by simp)
    obtain ⟨tq, htq⟩ := hv q (by simp)
    obtain ⟨tr, htr⟩ := hv r (by simp)
    rw [vadd_eq_add] at htp htq htr
    have hqp : q - p = (tq - tp) • v := by rw [htq, htp, sub_smul]; abel
    have hrp : r - p = (tr - tp) • v := by rw [htr, htp, sub_smul]; abel
    rw [hqp, hrp]; simp only [det2_apply, PiLp.smul_apply, smul_eq_mul]; ring
  obtain ⟨ip, rfl⟩ := mem_fourFramePoints_exists_coord hp
  obtain ⟨iq, rfl⟩ := mem_fourFramePoints_exists_coord hq
  obtain ⟨ir, rfl⟩ := mem_fourFramePoints_exists_coord hr
  have hij : ip ≠ iq := fun h ↦ hpq (by rw [h])
  have hik : ip ≠ ir := fun h ↦ hpr (by rw [h])
  have hjk : iq ≠ ir := fun h ↦ hqr (by rw [h])
  have hcast : det2 (pt (fourFrameCoords iq).1 (fourFrameCoords iq).2 -
      pt (fourFrameCoords ip).1 (fourFrameCoords ip).2)
      (pt (fourFrameCoords ir).1 (fourFrameCoords ir).2 -
      pt (fourFrameCoords ip).1 (fourFrameCoords ip).2) =
      (detInt (fourFrameCoords ip) (fourFrameCoords iq) (fourFrameCoords ir) : ℝ) := by
    simp only [det2_apply, detInt, PiLp.sub_apply, pt_zero, pt_one]
    push_cast; ring
  rw [hcast] at hdet0
  exact fourFrameCoords_det_ne_zero hij hik hjk (Int.cast_eq_zero.mp hdet0)

private lemma fourFrameTri_isMonochromaticIsland (k : Fin 4) :
    IsMonochromaticIsland fourFramePoints fourFrameColor (fourFrameTri k) := by
  rw [isMonochromaticIsland_iff]
  refine ⟨?_, ?_, isMonochromatic_iff.mpr fun p hp q hq ↦ by
    rw [fourFrameColor_eq hp, fourFrameColor_eq hq]⟩
  · rw [EuclideanGeometry.isIslandIn_iff_subset]
    refine ⟨fun p hp ↦ Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hp⟩, fun q hqS hqH ↦ ?_⟩
    have hle_hull : ∀ {p : Point}, p ∈ convexHull ℝ (fourFrameTri k : Set Point) →
        (k = 0 → 1 * p 0 + (-12) * p 1 ≤ -18 ∧ 2 * p 0 + 5 * p 1 ≤ 27 ∧
          (-4) * p 0 + 7 * p 1 ≤ 31) ∧
        (k = 1 → (-12) * p 0 + (-1) * p 1 ≤ -18 ∧ 5 * p 0 + (-2) * p 1 ≤ 27 ∧
          7 * p 0 + 4 * p 1 ≤ 31) ∧
        (k = 2 → (-1) * p 0 + 12 * p 1 ≤ -18 ∧ (-2) * p 0 + (-5) * p 1 ≤ 27 ∧
          4 * p 0 + (-7) * p 1 ≤ 31) ∧
        (k = 3 → 12 * p 0 + 1 * p 1 ≤ -18 ∧ (-5) * p 0 + 2 * p 1 ≤ 27 ∧
          (-7) * p 0 + (-4) * p 1 ≤ 31) := by
      intro p hp
      have hlin : ∀ (a b c : ℝ), (∀ v ∈ fourFrameTri k, a * v 0 + b * v 1 ≤ c) →
          a * p 0 + b * p 1 ≤ c := fun a b c hall ↦
        convexHull_min (t := {x : Point | a * x 0 + b * x 1 ≤ c})
          (fun v hv ↦ hall v (Finset.mem_coe.mp hv))
          (fun x hx y hy u w hu hw huw ↦ by
            change a * (u * x 0 + w * y 0) + b * (u * x 1 + w * y 1) ≤ c
            have hx' : a * x 0 + b * x 1 ≤ c := hx
            have hy' : a * y 0 + b * y 1 ≤ c := hy
            calc a * (u * x 0 + w * y 0) + b * (u * x 1 + w * y 1)
                = u * (a * x 0 + b * x 1) + w * (a * y 0 + b * y 1) := by ring
              _ ≤ u * c + w * c := add_le_add (mul_le_mul_of_nonneg_left hx' hu)
                    (mul_le_mul_of_nonneg_left hy' hw)
              _ = c := by linear_combination c * huw) hp
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro rfl
        refine ⟨hlin 1 (-12) (-18) ?_, hlin 2 5 27 ?_, hlin (-4) 7 31 ?_⟩ <;>
          (intro v hv; simp only [fourFrameTri, Finset.mem_insert, Finset.mem_singleton] at hv
           rcases hv with rfl | rfl | rfl <;> simp <;> norm_num)
      · rintro rfl
        refine ⟨hlin (-12) (-1) (-18) ?_, hlin 5 (-2) 27 ?_, hlin 7 4 31 ?_⟩ <;>
          (intro v hv; simp only [fourFrameTri, Finset.mem_insert, Finset.mem_singleton] at hv
           rcases hv with rfl | rfl | rfl <;> simp <;> norm_num)
      · rintro rfl
        refine ⟨hlin (-1) 12 (-18) ?_, hlin (-2) (-5) 27 ?_, hlin 4 (-7) 31 ?_⟩ <;>
          (intro v hv; simp only [fourFrameTri, Finset.mem_insert, Finset.mem_singleton] at hv
           rcases hv with rfl | rfl | rfl <;> simp <;> norm_num)
      · rintro rfl
        refine ⟨hlin 12 1 (-18) ?_, hlin (-5) 2 27 ?_, hlin (-7) (-4) 31 ?_⟩ <;>
          (intro v hv; simp only [fourFrameTri, Finset.mem_insert, Finset.mem_singleton] at hv
           rcases hv with rfl | rfl | rfl <;> simp <;> norm_num)
    obtain ⟨j, _, hqj⟩ := Finset.mem_biUnion.mp hqS
    by_cases hjk : j = k
    · exact hjk ▸ hqj
    · exfalso
      have hb := hle_hull hqH
      fin_cases k <;> fin_cases j <;>
        first
        | exact hjk rfl
        | (simp only [fourFrameTri, Finset.mem_insert, Finset.mem_singleton] at hqj
           rcases hqj with rfl | rfl | rfl <;> simp at hb <;> norm_num at hb)
  · rw [← Finset.card_pos, fourFrameTri_card]; omega

/-- The four hollow-frame triangles are in general position, form a valid overlap-greedy run,
and admit NO literal island arrangement (`def:island-arrangement`, `main.tex:498-505`). -/
theorem not_exists_literalIslandArrangement_fourFrame :
    InGeneralPosition fourFramePoints ∧
    IsOverlapGreedyRun fourFramePoints fourFrameColor
      [fourFrameTri 0, fourFrameTri 1, fourFrameTri 2, fourFrameTri 3] ∧
    ∀ V E, ¬ IsLiteralIslandArrangement
      [fourFrameTri 0, fourFrameTri 1, fourFrameTri 2, fourFrameTri 3] V E := by
  let L := [fourFrameTri 0, fourFrameTri 1, fourFrameTri 2, fourFrameTri 3]
  have hgp : InGeneralPosition fourFramePoints := fourFramePoints_inGeneralPosition
  have hisl : ∀ k : Fin 4,
    IsMonochromaticIsland fourFramePoints fourFrameColor (fourFrameTri k) :=
    fourFrameTri_isMonochromaticIsland
  have hrun : IsOverlapGreedyRun fourFramePoints fourFrameColor L := by
    rw [isOverlapGreedyRun_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro I hI
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hI
      rcases hI with rfl | rfl | rfl | rfl
      · exact hisl 0
      · exact hisl 1
      · exact hisl 2
      · exact hisl 3
    · ext p
      simp only [L, Finset.mem_biUnion, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
        or_false, id_eq, fourFramePoints, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, rfl | rfl | rfl | rfl, hp⟩
        · exact ⟨0, hp⟩
        · exact ⟨1, hp⟩
        · exact ⟨2, hp⟩
        · exact ⟨3, hp⟩
      · rintro ⟨k, hp⟩
        fin_cases k
        · exact ⟨fourFrameTri 0, Or.inl rfl, hp⟩
        · exact ⟨fourFrameTri 1, Or.inr (Or.inl rfl), hp⟩
        · exact ⟨fourFrameTri 2, Or.inr (Or.inr (Or.inl rfl)), hp⟩
        · exact ⟨fourFrameTri 3, Or.inr (Or.inr (Or.inr rfl)), hp⟩
    · intro t ht
      have hcard_le3 : ∀ J : Finset Point, IsMonochromaticIsland fourFramePoints fourFrameColor J →
          J.card ≤ 3 := by
        intro J hJ
        obtain ⟨p₀, hp₀⟩ := hJ.nonempty
        let c := fourFrameColor p₀
        have hsub : J ⊆ fourFrameTri c := by
          intro q hq
          have hqS := hJ.subset hq
          obtain ⟨j, _, hqj⟩ := Finset.mem_biUnion.mp hqS
          have hcj : j = c := by
            rw [← fourFrameColor_eq hqj]
            exact (isMonochromatic_iff.mp hJ.isMonochromatic) q hq p₀ hp₀
          exact hcj ▸ hqj
        exact (Finset.card_le_card hsub).trans (fourFrameTri_card c).le
      have hdisj_t : Disjoint L[t] (coveredBefore L t) := by
        rw [Finset.disjoint_left]
        intro p hp hcov
        obtain ⟨j, hj, hpj⟩ := mem_coveredBefore_iff.mp hcov
        have hjt : j < t := lt_of_lt_of_le hj (min_le_left _ _)
        have htl : t < 4 := by simpa [L] using ht
        have hjl : j < 4 := lt_trans hjt htl
        have hLt : L[t] = fourFrameTri ⟨t, htl⟩ := by
          interval_cases t <;> rfl
        have hLj : L[j] = fourFrameTri ⟨j, hjl⟩ := by
          interval_cases j <;> rfl
        rw [hLt] at hp; rw [hLj] at hpj
        exact Finset.disjoint_left.mp
          (fourFrameTri_disjoint (show (⟨t, htl⟩ : Fin 4) ≠ ⟨j, hjl⟩ by
            intro h; have := congr_arg Fin.val h; dsimp at this; omega)) hp hpj
      have hU_eq : L[t] ∩ (fourFramePoints \ coveredBefore L t) = L[t] := by
        ext p
        simp only [Finset.mem_inter, Finset.mem_sdiff, and_iff_left_iff_imp]
        intro hp
        have hI : IsMonochromaticIsland fourFramePoints fourFrameColor L[t] := by
          have htl : t < 4 := by simpa [L] using ht
          have hLt : L[t] = fourFrameTri ⟨t, htl⟩ := by interval_cases t <;> rfl
          rw [hLt]; exact hisl ⟨t, htl⟩
        exact ⟨hI.subset hp, Finset.disjoint_left.mp hdisj_t hp⟩
      have hcard_t : (L[t] ∩ (fourFramePoints \ coveredBefore L t)).card = 3 := by
        rw [hU_eq]
        have htl : t < 4 := by simpa [L] using ht
        have hLt : L[t] = fourFrameTri ⟨t, htl⟩ := by interval_cases t <;> rfl
        rw [hLt, fourFrameTri_card]
      refine ⟨Finset.card_pos.mp (by omega), fun J hJ ↦ ⟨?_, fun _ ↦ ?_⟩⟩
      · exact (Finset.card_le_card Finset.inter_subset_left).trans
          ((hcard_le3 J hJ).trans (by omega))
      · have h0 : (L[t] ∩ coveredBefore L t).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj_t)
        omega
  refine ⟨hgp, hrun, fun V E hlit ↦ ?_⟩
  let Skel : Set Point := (V : Set Point) ∪ ⋃ e ∈ E, segment ℝ e.1 e.2
  let U : Set Point := ⋃ I ∈ L, convexHull ℝ (I : Set Point)
  have hzero_not_U : (0 : Point) ∉ U := by
    intro h0
    simp only [U, L, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false] at h0
    rcases h0 with ⟨_, rfl | rfl | rfl | rfl, hmem⟩
    · have := (fourFrameTri_bounds 0 hmem).1 rfl; simp at this; linarith
    · have := (fourFrameTri_bounds 1 hmem).2.1 rfl; simp at this; linarith
    · have := (fourFrameTri_bounds 2 hmem).2.2.1 rfl; simp at this; linarith
    · have := (fourFrameTri_bounds 3 hmem).2.2.2 rfl; simp at this; linarith
  have hbox_sub_U : ∀ z : Point, max |z 0| |z 1| = 2 → z ∈ U := by
    intro z hz
    have h0le : |z 0| ≤ 2 := by linarith [le_max_left |z 0| |z 1|]
    have h1le : |z 1| ≤ 2 := by linarith [le_max_right |z 0| |z 1|]
    have h0b := abs_le.mp h0le
    have h1b := abs_le.mp h1le
    simp only [U, L, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false]
    rcases max_choice |z 0| |z 1| with hmax | hmax
    · have h0eq : |z 0| = 2 := by linarith
      rcases eq_or_eq_neg_of_abs_eq h0eq with hx | hx
      · refine ⟨fourFrameTri 1, Or.inr (Or.inl rfl), ?_⟩
        simp only [fourFrameTri, Finset.coe_insert, Finset.coe_singleton]
        refine mem_convexHull_triple (u := (18 + 3 * z 1) / 41) (v := (17 - 4 * z 1) / 41)
          (w := (6 + z 1) / 41) (by linarith) (by linarith) (by linarith) (by ring) ?_
        ext c; fin_cases c
        · change z 0 = ((18 + 3 * z 1) / 41 * 1 + (17 - 4 * z 1) / 41 * 2) +
              (6 + z 1) / 41 * 5
          linarith
        · change z 1 = ((18 + 3 * z 1) / 41 * 6 + (17 - 4 * z 1) / 41 * (-6)) +
              (6 + z 1) / 41 * (-1)
          ring
      · refine ⟨fourFrameTri 3, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
        simp only [fourFrameTri, Finset.coe_insert, Finset.coe_singleton]
        refine mem_convexHull_triple (u := (18 - 3 * z 1) / 41) (v := (17 + 4 * z 1) / 41)
          (w := (6 - z 1) / 41) (by linarith) (by linarith) (by linarith) (by ring) ?_
        ext c; fin_cases c
        · change z 0 = ((18 - 3 * z 1) / 41 * (-1) + (17 + 4 * z 1) / 41 * (-2)) +
              (6 - z 1) / 41 * (-5)
          linarith
        · change z 1 = ((18 - 3 * z 1) / 41 * (-6) + (17 + 4 * z 1) / 41 * 6) +
              (6 - z 1) / 41 * 1
          ring
    · have h1eq : |z 1| = 2 := by linarith
      rcases eq_or_eq_neg_of_abs_eq h1eq with hy | hy
      · refine ⟨fourFrameTri 0, Or.inl rfl, ?_⟩
        simp only [fourFrameTri, Finset.coe_insert, Finset.coe_singleton]
        refine mem_convexHull_triple (u := (18 - 3 * z 0) / 41) (v := (17 + 4 * z 0) / 41)
          (w := (6 - z 0) / 41) (by linarith) (by linarith) (by linarith) (by ring) ?_
        ext c; fin_cases c
        · change z 0 = ((18 - 3 * z 0) / 41 * (-6) + (17 + 4 * z 0) / 41 * 6) +
              (6 - z 0) / 41 * 1
          ring
        · change z 1 = ((18 - 3 * z 0) / 41 * 1 + (17 + 4 * z 0) / 41 * 2) +
              (6 - z 0) / 41 * 5
          linarith
      · refine ⟨fourFrameTri 2, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
        simp only [fourFrameTri, Finset.coe_insert, Finset.coe_singleton]
        refine mem_convexHull_triple (u := (18 + 3 * z 0) / 41) (v := (17 - 4 * z 0) / 41)
          (w := (6 + z 0) / 41) (by linarith) (by linarith) (by linarith) (by ring) ?_
        ext c; fin_cases c
        · change z 0 = ((18 + 3 * z 0) / 41 * 6 + (17 - 4 * z 0) / 41 * (-6)) +
              (6 + z 0) / 41 * (-1)
          ring
        · change z 1 = ((18 + 3 * z 0) / 41 * (-1) + (17 - 4 * z 0) / 41 * (-2)) +
              (6 + z 0) / 41 * (-5)
          linarith
  have hzero_comp : (0 : Point) ∈ Skelᶜ := fun hmem ↦ hzero_not_U (hlit.2.1 hmem)
  let C : Set Point := connectedComponentIn Skelᶜ 0
  by_cases hbdd : Bornology.IsBounded C
  · obtain ⟨I, hIL, hsub⟩ := hlit.2.2.1 0 hzero_comp hbdd
    have h0C : (0 : Point) ∈ C := mem_connectedComponentIn hzero_comp
    exact hzero_not_U (Set.mem_iUnion.mpr ⟨I, Set.mem_iUnion.mpr ⟨hIL, hsub h0C⟩⟩)
  · have hdisj_U : Disjoint C U := hlit.2.2.2 0 hzero_comp hbdd
    let f : Point → ℝ := fun z ↦ max |z 0| |z 1|
    have hf_cont : Continuous f := by
      have h0 : Continuous fun z : Point ↦ |z 0| :=
        continuous_abs.comp (PiLp.continuous_apply 2 _ 0)
      have h1 : Continuous fun z : Point ↦ |z 1| :=
        continuous_abs.comp (PiLp.continuous_apply 2 _ 1)
      exact h0.max h1
    let A : Set Point := {z | f z < 2}
    let B : Set Point := {z | 2 < f z}
    have hA_open : IsOpen A := isOpen_lt hf_cont continuous_const
    have hB_open : IsOpen B := isOpen_lt continuous_const hf_cont
    have hC_sub : C ⊆ A ∪ B := by
      intro z hz
      rcases lt_trichotomy (f z) 2 with hlt | heq | hgt
      · exact Or.inl hlt
      · exact absurd (hbox_sub_U z heq) (Set.disjoint_left.mp hdisj_U hz)
      · exact Or.inr hgt
    have hCA : (C ∩ A).Nonempty := ⟨0, mem_connectedComponentIn hzero_comp, by
      change max |(0 : Point) 0| |(0 : Point) 1| < 2; simp⟩
    have hCB : (C ∩ B).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      apply hbdd
      rw [Metric.isBounded_iff_subset_closedBall (0 : Point)]
      refine ⟨4, fun z hz ↦ ?_⟩
      have hnotB : z ∉ B := fun hzB ↦ by
        have : z ∈ C ∩ B := ⟨hz, hzB⟩; rw [hne] at this; exact this
      have hle2 : f z ≤ 2 := not_lt.mp hnotB
      have h0le : |z 0| ≤ 2 := (le_max_left _ _).trans hle2
      have h1le : |z 1| ≤ 2 := (le_max_right _ _).trans hle2
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs]
      have h0sq : (z 0) ^ 2 ≤ 4 := by nlinarith [sq_abs (z 0), abs_nonneg (z 0)]
      have h1sq : (z 1) ^ 2 ≤ 4 := by nlinarith [sq_abs (z 1), abs_nonneg (z 1)]
      nlinarith [norm_nonneg z]
    have hconn : IsPreconnected C := isPreconnected_connectedComponentIn
    obtain ⟨z, _, hzA, hzB⟩ := hconn A B hA_open hB_open hC_sub hCA hCB
    exact lt_asymm (show f z < 2 from hzA) (show 2 < f z from hzB)

/-- Witness for the `i = 1` boundary case of Lemma `lemma:bold:augmentation` (`main.tex:584-586`):
starting from `f = 0` bounded faces for `0` islands, adding the first island `I_1` produces `1`
bounded face, which exceeds `f + 2 * Opt_P * (1 - 1) = 0`. -/
theorem bold_augmentation_i_eq_one_witness :
    let f := (0 : ℕ)
    let optP := (1 : ℕ)
    let i := (1 : ℕ)
    f + 2 * optP * (i - 1) < 1 := by
  omega

/-! ### Section 3: Compatible Island Partition Extraction from an Island Arrangement -/

/-- Under general position, disjoint subsets of `S` contained in the closures of two disjoint
nonempty open convex sets have disjoint convex hulls (Hahn–Banach separation + no 3 collinear). -/
private lemma disjoint_convexHull_of_disjoint_open_convex {S : Finset Point}
    (hgp : InGeneralPosition S) {F₁ F₂ : Set Point}
    (h1 : IsOpen F₁ ∧ F₁.Nonempty ∧ Convex ℝ F₁)
    (h2 : IsOpen F₂ ∧ F₂.Nonempty ∧ Convex ℝ F₂)
    (hdisj : Disjoint F₁ F₂)
    {A B : Finset Point} (hAS : A ⊆ S) (hBS : B ⊆ S)
    (hAF : (A : Set Point) ⊆ closure F₁) (hBF : (B : Set Point) ⊆ closure F₂)
    (hAB : Disjoint A B) :
    Disjoint (convexHull ℝ (A : Set Point)) (convexHull ℝ (B : Set Point)) := by
  obtain ⟨f, c, hf1, hf2⟩ := geometric_hahn_banach_open_open h1.2.2 h1.1 h2.2.2 h2.1 hdisj
  have hcl1 : ∀ x ∈ closure F₁, f x ≤ c :=
    closure_minimal (fun x hx ↦ (hf1 x hx).le) (isClosed_le f.continuous continuous_const)
  have hcl2 : ∀ x ∈ closure F₂, c ≤ f x :=
    closure_minimal (fun x hx ↦ (hf2 x hx).le) (isClosed_le continuous_const f.continuous)
  have hf_ne0 : f ≠ 0 := by
    intro h0
    obtain ⟨x₁, hx₁⟩ := h1.2.1; obtain ⟨x₂, hx₂⟩ := h2.2.1
    have hlt := lt_trans (hf1 x₁ hx₁) (hf2 x₂ hx₂)
    rw [h0] at hlt; simp at hlt
  -- The hyperplane `{x | f x = c}` is a line in `ℝ²` (hence collinear!).
  have hker_col : Collinear ℝ {x : Point | f x = c} := by
    let e0 : Point := pt 1 0
    let e1 : Point := pt 0 1
    have hfe : ∀ x : Point, f x = f e0 * x 0 + f e1 * x 1 := by
      intro x
      have hx : x = x 0 • e0 + x 1 • e1 := by
        ext i; fin_cases i <;> simp [e0, e1]
      conv_lhs => rw [hx]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (x 0), mul_comm (x 1)]
    have hne : f e0 ≠ 0 ∨ f e1 ≠ 0 := by
      by_contra h; push Not at h
      apply hf_ne0; ext x; simp [hfe x, h.1, h.2]
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    rcases hne with h0 | h1'
    · refine ⟨pt (c / f e0) 0, pt (-f e1) (f e0), fun x hx ↦ ⟨x 1 / f e0, ?_⟩⟩
      have hfx : f e0 * x 0 + f e1 * x 1 = c := by rw [← hfe x]; exact hx
      rw [vadd_eq_add]; ext i; fin_cases i
      · change x 0 = x 1 / f e0 * (-f e1) + c / f e0
        field_simp [h0]; linarith
      · change x 1 = x 1 / f e0 * f e0 + 0
        field_simp [h0]; ring
    · refine ⟨pt 0 (c / f e1), pt (f e1) (-f e0), fun x hx ↦ ⟨x 0 / f e1, ?_⟩⟩
      have hfx : f e0 * x 0 + f e1 * x 1 = c := by rw [← hfe x]; exact hx
      rw [vadd_eq_add]; ext i; fin_cases i
      · change x 0 = x 0 / f e1 * f e1 + 0
        field_simp [h1']; ring
      · change x 1 = x 0 / f e1 * (-f e0) + c / f e1
        field_simp [h1']; linarith
  -- Any point in `convexHull ℝ A ∩ convexHull ℝ B` has `f x = c`, so it lies in both
  -- `convexHull ℝ (A ∩ {f = c})` and `convexHull ℝ (B ∩ {f = c})`.
  rw [Set.disjoint_left]
  intro x hxA hxB
  have hfx_le : f x ≤ c :=
    convexHull_min (t := {p : Point | f p ≤ c}) (fun p hp ↦ hcl1 p (hAF hp))
      (fun a ha b hb u v hu hv huv ↦ by
        change f (u • a + v • b) ≤ c; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have ha' : f a ≤ c := ha; have hb' : f b ≤ c := hb
        calc u * f a + v * f b ≤ u * c + v * c :=
              add_le_add (mul_le_mul_of_nonneg_left ha' hu) (mul_le_mul_of_nonneg_left hb' hv)
          _ = c := by linear_combination c * huv) hxA
  have hfx_ge : c ≤ f x :=
    convexHull_min (t := {p : Point | c ≤ f p}) (fun p hp ↦ hcl2 p (hBF hp))
      (fun a ha b hb u v hu hv huv ↦ by
        change c ≤ f (u • a + v • b); rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have ha' : c ≤ f a := ha; have hb' : c ≤ f b := hb
        calc c = u * c + v * c := by linear_combination -c * huv
          _ ≤ u * f a + v * f b :=
              add_le_add (mul_le_mul_of_nonneg_left ha' hu) (mul_le_mul_of_nonneg_left hb' hv)) hxB
  have hfx : f x = c := le_antisymm hfx_le hfx_ge
  let A₀ := A.filter fun p ↦ f p = c
  let B₀ := B.filter fun p ↦ f p = c
  have hxA₀ : x ∈ convexHull ℝ (A₀ : Set Point) := by
    rw [Finset.convexHull_eq] at hxA ⊢
    obtain ⟨w, hw0, hw1, hcm⟩ := hxA
    have hzero : ∀ p ∈ A, f p ≠ c → w p = 0 := by
      intro p hp hne
      have hlt : f p < c := lt_of_le_of_ne (hcl1 p (hAF (Finset.mem_coe.mpr hp))) hne
      by_contra hw_ne
      have hwp : 0 < w p := lt_of_le_of_ne (hw0 p hp) (Ne.symm hw_ne)
      have hsum_lt : ∑ q ∈ A, w q * f q < ∑ q ∈ A, w q * c :=
        Finset.sum_lt_sum (fun q hq ↦ mul_le_mul_of_nonneg_left
            (hcl1 q (hAF (Finset.mem_coe.mpr hq))) (hw0 q hq))
          ⟨p, hp, mul_lt_mul_of_pos_left hlt hwp⟩
      have hfx_sum : f x = ∑ q ∈ A, w q * f q := by
        rw [← hcm, Finset.centerMass, hw1, inv_one, one_smul, map_sum]
        apply Finset.sum_congr rfl; intro q _; rw [map_smul, id_eq, smul_eq_mul]
      rw [← Finset.sum_mul, hw1, one_mul] at hsum_lt
      linarith
    refine ⟨w, fun p hp ↦ hw0 p (Finset.mem_filter.mp hp).1, ?_, ?_⟩
    · rw [← hw1]; apply Finset.sum_subset (Finset.filter_subset _ A)
      intro p hp hnot
      exact hzero p hp (fun hEq ↦ hnot (Finset.mem_filter.mpr ⟨hp, hEq⟩))
    · rw [← hcm]; simp only [Finset.centerMass, hw1, inv_one, one_smul]
      have hsum_w : ∑ p ∈ A₀, w p = 1 := by
        rw [← hw1]; apply Finset.sum_subset (Finset.filter_subset _ A)
        intro p hp hnot; exact hzero p hp (fun hEq ↦ hnot (Finset.mem_filter.mpr ⟨hp, hEq⟩))
      rw [hsum_w, inv_one, one_smul]
      apply Finset.sum_subset (Finset.filter_subset _ A)
      intro p hp hnot
      rw [hzero p hp (fun hEq ↦ hnot (Finset.mem_filter.mpr ⟨hp, hEq⟩)), zero_smul]
  have hxB₀ : x ∈ convexHull ℝ (B₀ : Set Point) := by
    rw [Finset.convexHull_eq] at hxB ⊢
    obtain ⟨w, hw0, hw1, hcm⟩ := hxB
    have hzero : ∀ p ∈ B, f p ≠ c → w p = 0 := by
      intro p hp hne
      have hgt : c < f p := lt_of_le_of_ne (hcl2 p (hBF (Finset.mem_coe.mpr hp))) (Ne.symm hne)
      by_contra hw_ne
      have hwp : 0 < w p := lt_of_le_of_ne (hw0 p hp) (Ne.symm hw_ne)
      have hsum_gt : ∑ q ∈ B, w q * c < ∑ q ∈ B, w q * f q :=
        Finset.sum_lt_sum (fun q hq ↦ mul_le_mul_of_nonneg_left
            (hcl2 q (hBF (Finset.mem_coe.mpr hq))) (hw0 q hq))
          ⟨p, hp, mul_lt_mul_of_pos_left hgt hwp⟩
      have hfx_sum : f x = ∑ q ∈ B, w q * f q := by
        rw [← hcm, Finset.centerMass, hw1, inv_one, one_smul, map_sum]
        apply Finset.sum_congr rfl; intro q _; rw [map_smul, id_eq, smul_eq_mul]
      rw [← Finset.sum_mul, hw1, one_mul] at hsum_gt
      linarith
    refine ⟨w, fun p hp ↦ hw0 p (Finset.mem_filter.mp hp).1, ?_, ?_⟩
    · rw [← hw1]; apply Finset.sum_subset (Finset.filter_subset _ B)
      intro p hp hnot
      exact hzero p hp (fun hEq ↦ hnot (Finset.mem_filter.mpr ⟨hp, hEq⟩))
    · rw [← hcm]; simp only [Finset.centerMass, hw1, inv_one, one_smul]
      have hsum_w : ∑ p ∈ B₀, w p = 1 := by
        rw [← hw1]; apply Finset.sum_subset (Finset.filter_subset _ B)
        intro p hp hnot; exact hzero p hp (fun hEq ↦ hnot (Finset.mem_filter.mpr ⟨hp, hEq⟩))
      rw [hsum_w, inv_one, one_smul]
      apply Finset.sum_subset (Finset.filter_subset _ B)
      intro p hp hnot
      rw [hzero p hp (fun hEq ↦ hnot (Finset.mem_filter.mpr ⟨hp, hEq⟩)), zero_smul]
  have hA₀_ne : A₀.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he] at hxA₀
    simp at hxA₀
  have hB₀_ne : B₀.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he] at hxB₀
    simp at hxB₀
  have hAB₀_disj : Disjoint A₀ B₀ :=
    hAB.mono (Finset.filter_subset _ A) (Finset.filter_subset _ B)
  have hunion_le2 : (A₀ ∪ B₀).card ≤ 2 := by
    by_contra hgt
    obtain ⟨T, hTsub, hT3⟩ := Finset.exists_subset_card_eq (show 3 ≤ (A₀ ∪ B₀).card by omega)
    obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp hT3
    have hmemS : ∀ u ∈ ({p, q, r} : Finset Point), u ∈ S := fun u hu ↦ by
      rcases Finset.mem_union.mp (hTsub hu) with huA | huB
      · exact hAS (Finset.mem_filter.mp huA).1
      · exact hBS (Finset.mem_filter.mp huB).1
    have hcol : Collinear ℝ ({p, q, r} : Set Point) := hker_col.subset fun u hu ↦ by
      have hu' : u ∈ ({p, q, r} : Finset Point) := by simpa using hu
      rcases Finset.mem_union.mp (hTsub hu') with huA | huB
      · exact (Finset.mem_filter.mp huA).2
      · exact (Finset.mem_filter.mp huB).2
    exact inGeneralPosition_iff.mp hgp p (hmemS p (by simp)) q (hmemS q (by simp))
      r (hmemS r (by simp)) hpq hpr hqr hcol
  have hcard_sum : A₀.card + B₀.card ≤ 2 := by
    rwa [← Finset.card_union_of_disjoint hAB₀_disj]
  have hA₀_1 : A₀.card = 1 := by have := hA₀_ne.card_pos; have := hB₀_ne.card_pos; omega
  have hB₀_1 : B₀.card = 1 := by have := hA₀_ne.card_pos; have := hB₀_ne.card_pos; omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hA₀_1
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hB₀_1
  rw [hp, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxA₀
  rw [hq, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxB₀
  have hpq : p = q := hxA₀.symm.trans hxB₀
  exact Finset.disjoint_left.mp hAB₀_disj (hp ▸ Finset.mem_singleton_self p)
    (hq ▸ hpq ▸ Finset.mem_singleton_self p)

private lemma smallRem_card_le {L : List (Finset Point)} {smallRem : Finset Point}
    (hsmall_ex : ∀ p ∈ smallRem, ∃ i : Fin L.length, L[i.val].card < 3 ∧ p ∈ L[i.val]) :
    smallRem.card ≤ 2 * L.length := by
  classical
  let idxSet : Finset (Fin L.length) := Finset.univ.filter fun i ↦ L[i.val].card < 3
  have hsub : smallRem ⊆ idxSet.biUnion fun i ↦ L[i.val] := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := hsmall_ex p hp
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hpi⟩
  calc smallRem.card
      ≤ (idxSet.biUnion fun i ↦ L[i.val]).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ idxSet, L[i.val].card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ idxSet, 2 :=
          Finset.sum_le_sum fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; omega
    _ ≤ L.length * 2 := by
          simp only [Finset.sum_const, smul_eq_mul]
          have hle : idxSet.card ≤ L.length := by
            have hcf := Finset.card_filter_le (Finset.univ : Finset (Fin L.length))
              (fun i ↦ L[i.val].card < 3)
            simpa [Fintype.card_fin] using hcf
          exact Nat.mul_le_mul_right 2 hle
    _ = 2 * L.length := mul_comm _ _

/-- Extract a compatible monochromatic island partition `P'` from an island arrangement `ℱ` of
an overlap-greedy run `L` on a general-position colored point set `(S, col)`, with
`P'.card ≤ ℱ.card + 2 * L.length`. -/
theorem extract_compatible_islandPartition {α : Type*}
    {S : Finset Point} {col : Point → α} (hgp : InGeneralPosition S)
    {L : List (Finset Point)} (hL : IsOverlapGreedyRun S col L)
    {ℱ : Finset (Set Point)} (hℱ : IsIslandArrangement L L.length ℱ) :
    ∃ P' : Finset (Finset Point),
      IsIslandPartition S col P' ∧
      AreCompatibleIslands (fun i : Fin L.length ↦ L[i.val]) P' ∧
      P'.card ≤ ℱ.card + 2 * L.length := by
  classical
  obtain ⟨hℱ_open, hℱ_disj, hℱ_sub, hℱ_cov, _⟩ := isIslandArrangement_iff.mp hℱ
  let m := L.length
  let bigCovered : Finset Point :=
    ((Finset.univ : Finset (Fin m)).filter fun i ↦ 3 ≤ L[i.val].card).biUnion fun i ↦ L[i.val]
  let smallRem : Finset Point := S \ bigCovered
  -- Every point `p ∈ bigCovered` belongs to `closure F` for some `F ∈ ℱ`.
  have hbig_ex : ∀ p ∈ bigCovered, ∃ F ∈ ℱ, p ∈ closure F := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hpi⟩
    have h3i : 3 ≤ L[i.val].card := (Finset.mem_filter.mp hi).2
    have hpU : p ∈ ⋃ F ∈ ℱ, closure F := by
      rw [hℱ_cov]
      exact Set.mem_iUnion.mpr ⟨i.val, Set.mem_iUnion.mpr
        ⟨lt_min i.isLt i.isLt, Set.mem_iUnion.mpr ⟨h3i, subset_convexHull ℝ _ hpi⟩⟩⟩
    simpa only [Set.mem_iUnion, exists_prop] using hpU
  -- Assign each `p ∈ bigCovered` to a single face `assignFace p ∈ ℱ` with `p ∈ closure (assignFace
  -- p)`.
  choose assignFace hassign_mem hassign_cl using fun p : {x // x ∈ bigCovered} ↦ hbig_ex p.1 p.2
  -- For each `F ∈ ℱ`, let `facePts F` be the points of `bigCovered` assigned to `F`.
  let facePts (F : Set Point) : Finset Point :=
    bigCovered.filter fun p ↦ ∃ hp : p ∈ bigCovered, assignFace ⟨p, hp⟩ = F
  -- Each `F ∈ ℱ` comes from some island `idxOfFace F : Fin m` with `F ⊆ interior (CH(L[idx]))`.
  have hface_idx_ex : ∀ F ∈ ℱ, ∃ i : Fin m, 3 ≤ L[i.val].card ∧
      F ⊆ interior (convexHull ℝ (L[i.val] : Set Point)) := fun F hF ↦ by
    obtain ⟨j, hj, h3j, hsub⟩ := hℱ_sub F hF
    exact ⟨⟨j, lt_of_lt_of_le hj (min_le_right _ _)⟩, h3j, hsub⟩
  choose idxOfFace hidx_3 hidx_sub using fun F : {F // F ∈ ℱ} ↦ hface_idx_ex F.1 F.2
  -- Each `p ∈ smallRem` comes from some `L[smallIdx p]` with `|L[smallIdx p]| ≤ 2`.
  have hsmall_ex : ∀ p ∈ smallRem, ∃ i : Fin m, L[i.val].card < 3 ∧ p ∈ L[i.val] := by
    intro p hp
    have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
    have hpNot : p ∉ bigCovered := (Finset.mem_sdiff.mp hp).2
    rw [← (isOverlapGreedyRun_iff.mp hL).2.1] at hpS
    rcases Finset.mem_biUnion.mp hpS with ⟨I, hI, hpI⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hI)
    have hlt3 : L[j].card < 3 := by
      by_contra hge3; push Not at hge3
      exact hpNot (Finset.mem_biUnion.mpr ⟨⟨j, hj⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge3⟩, hpI⟩)
    exact ⟨⟨j, hj⟩, hlt3, hpI⟩
  choose smallIdx hsmall_lt3 hsmall_mem using fun p : {x // x ∈ smallRem} ↦ hsmall_ex p.1 p.2
  -- Key properties of `facePts F` (`F ∈ ℱ`):
  have hfacePts_sub_cl : ∀ F ∈ ℱ, (facePts F : Set Point) ⊆ closure F := by
    intro F _ p hp
    rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2 with ⟨hpB, rfl⟩
    exact hassign_cl ⟨p, hpB⟩
  have hfacePts_sub_S : ∀ F ∈ ℱ, facePts F ⊆ S := by
    intro F _ p hp
    have hpB := (Finset.mem_filter.mp hp).1
    rcases Finset.mem_biUnion.mp hpB with ⟨i, _, hpi⟩
    exact ((isOverlapGreedyRun_iff.mp hL).1 _ (List.getElem_mem i.isLt)).subset hpi
  have hfacePts_sub_island : ∀ (F : {F // F ∈ ℱ}), facePts F.1 ⊆ L[(idxOfFace F).val] := by
    intro F p hp
    have hpS := hfacePts_sub_S F.1 F.2 hp
    have hp_cl := hfacePts_sub_cl F.1 F.2 (Finset.mem_coe.mpr hp)
    have hcl_j : IsClosed (convexHull ℝ (L[(idxOfFace F).val] : Set Point)) :=
      (L[(idxOfFace F).val].finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    have hp_hull : p ∈ convexHull ℝ (L[(idxOfFace F).val] : Set Point) :=
      closure_minimal ((hidx_sub F).trans interior_subset) hcl_j hp_cl
    exact ((isOverlapGreedyRun_iff.mp hL).1 _
      (List.getElem_mem (idxOfFace F).isLt)).mem_of_mem_convexHull
      hpS hp_hull
  have hfacePts_disj : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → Disjoint (facePts F₁) (facePts F₂) := by
    intro F₁ _ F₂ _ hne
    rw [Finset.disjoint_left]
    intro p h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨hp1, heq1⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨hp2, heq2⟩
    exact hne (heq1.symm.trans heq2)
  have hfacePts_hull_disj : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ →
      Disjoint (convexHull ℝ (facePts F₁ : Set Point)) (convexHull ℝ (facePts F₂ : Set Point)) :=
    fun F₁ hF₁ F₂ hF₂ hne ↦
      disjoint_convexHull_of_disjoint_open_convex hgp
        ⟨(hℱ_open F₁ hF₁).1, (hℱ_open F₁ hF₁).2.1, (hℱ_open F₁ hF₁).2.2.1⟩
        ⟨(hℱ_open F₂ hF₂).1, (hℱ_open F₂ hF₂).2.1, (hℱ_open F₂ hF₂).2.2.1⟩
        (hℱ_disj hF₁ hF₂ hne) (hfacePts_sub_S F₁ hF₁) (hfacePts_sub_S F₂ hF₂)
        (hfacePts_sub_cl F₁ hF₁) (hfacePts_sub_cl F₂ hF₂) (hfacePts_disj F₁ hF₁ F₂ hF₂ hne)
  -- No point of `smallRem` lies in `convexHull ℝ (facePts F)` for any `F ∈ ℱ`!
  have hsmall_not_faceHull : ∀ p ∈ smallRem, ∀ F ∈ ℱ,
      p ∉ convexHull ℝ (facePts F : Set Point) := by
    intro p hp F hF hpH
    have hpS := (Finset.mem_sdiff.mp hp).1
    have hsub := hfacePts_sub_island ⟨F, hF⟩
    have hp_hull : p ∈ convexHull ℝ (L[(idxOfFace ⟨F, hF⟩).val] : Set Point) :=
      convexHull_mono (Finset.coe_subset.mpr hsub) hpH
    have hp_in := ((isOverlapGreedyRun_iff.mp hL).1 _
      (List.getElem_mem (idxOfFace ⟨F, hF⟩).isLt)).mem_of_mem_convexHull hpS hp_hull
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_biUnion.mpr ⟨idxOfFace ⟨F, hF⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_3 ⟨F, hF⟩⟩, hp_in⟩)
  -- Build the non-empty face islands and singleton islands, partitioned by island index `i : Fin
  -- m`!
  let nonemptyFaces : Finset {F // F ∈ ℱ} := ℱ.attach.filter fun F ↦ (facePts F.1).Nonempty
  let ℱ_compat (i : Fin m) : Finset (Finset Point) :=
    ((nonemptyFaces.filter fun F ↦ idxOfFace F = i).image fun F ↦ facePts F.1) ∪
    ((smallRem.attach.filter fun p ↦ smallIdx p = i).image fun p ↦ {p.1})
  let P' : Finset (Finset Point) := Finset.univ.biUnion ℱ_compat
  -- Check that `facePts F.1` is distinct from `{p.1}` and pairwise distinct across `nonemptyFaces`.
  have hface_ne_small : ∀ F ∈ nonemptyFaces, ∀ p : {x // x ∈ smallRem}, facePts F.1 ≠ {p.1} := by
    intro F _ p heq
    have hp_in : p.1 ∈ facePts F.1 := heq ▸ Finset.mem_singleton_self p.1
    exact (Finset.mem_sdiff.mp p.2).2 (Finset.mem_filter.mp hp_in).1
  have hface_inj : ∀ F₁ ∈ nonemptyFaces, ∀ F₂ ∈ nonemptyFaces,
      facePts F₁.1 = facePts F₂.1 → F₁ = F₂ := by
    intro F₁ h1 F₂ h2 heq
    by_contra hne
    have hFne : F₁.1 ≠ F₂.1 := fun h ↦ hne (Subtype.ext h)
    obtain ⟨q, hq⟩ := (Finset.mem_filter.mp h1).2
    exact Finset.disjoint_left.mp (hfacePts_disj F₁.1 F₁.2 F₂.1 F₂.2 hFne) hq (heq ▸ hq)
  -- Disjointness of `ℱ_compat i` across `i : Fin m`:
  have hcompat_disj : Pairwise fun i j : Fin m ↦ Disjoint (ℱ_compat i) (ℱ_compat j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro A hAi hAj
    rcases Finset.mem_union.mp hAi with h1 | h1 <;>
    rcases Finset.mem_union.mp hAj with h2 | h2
    · rcases Finset.mem_image.mp h1 with ⟨F₁, hF₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨F₂, hF₂, hEq⟩
      have h12 := hface_inj F₁ (Finset.mem_filter.mp hF₁).1 F₂ (Finset.mem_filter.mp hF₂).1 hEq.symm
      exact hij ((Finset.mem_filter.mp hF₁).2.symm.trans (h12 ▸ (Finset.mem_filter.mp hF₂).2))
    · rcases Finset.mem_image.mp h1 with ⟨F₁, hF₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨p₂, _, hEq⟩
      exact hface_ne_small F₁ (Finset.mem_filter.mp hF₁).1 p₂ hEq.symm
    · rcases Finset.mem_image.mp h1 with ⟨p₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨F₂, hF₂, hEq⟩
      exact hface_ne_small F₂ (Finset.mem_filter.mp hF₂).1 p₁ hEq
    · rcases Finset.mem_image.mp h1 with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨p₂, hp₂, hEq⟩
      have hp12 : p₁ = p₂ := Subtype.ext (Finset.singleton_injective hEq.symm)
      exact hij ((Finset.mem_filter.mp hp₁).2.symm.trans (hp12 ▸ (Finset.mem_filter.mp hp₂).2))
  -- Pairwise disjoint convex hulls in `P'`:
  have hP'_disj : (P' : Set (Finset Point)).Pairwise fun A B ↦
      Disjoint (convexHull ℝ (A : Set Point)) (convexHull ℝ (B : Set Point)) := by
    intro A hA B hB hne
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hA) with ⟨i, _, hAi⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hB) with ⟨j, _, hBj⟩
    rcases Finset.mem_union.mp hAi with h1 | h1 <;>
    rcases Finset.mem_union.mp hBj with h2 | h2
    · rcases Finset.mem_image.mp h1 with ⟨F₁, hF₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨F₂, hF₂, rfl⟩
      have hFne : F₁.1 ≠ F₂.1 := fun h ↦ hne (by rw [h])
      exact hfacePts_hull_disj F₁.1 F₁.2 F₂.1 F₂.2 hFne
    · rcases Finset.mem_image.mp h1 with ⟨F₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨p₂, _, rfl⟩
      rw [Finset.coe_singleton, convexHull_singleton, Set.disjoint_singleton_right]
      exact hsmall_not_faceHull p₂.1 p₂.2 F₁.1 F₁.2
    · rcases Finset.mem_image.mp h1 with ⟨p₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨F₂, _, rfl⟩
      rw [Finset.coe_singleton, convexHull_singleton, Set.disjoint_singleton_left]
      exact hsmall_not_faceHull p₁.1 p₁.2 F₂.1 F₂.2
    · rcases Finset.mem_image.mp h1 with ⟨p₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨p₂, _, rfl⟩
      have hpne : p₁.1 ≠ p₂.1 := fun h ↦ hne (by rw [h])
      simp [hpne]
  -- Every member of `P'` is a monochromatic island in `S`, and `P'.biUnion id = S`!
  have hP'_cov : P'.biUnion id = S := by
    ext p
    simp only [P', Finset.mem_biUnion, Finset.mem_univ, true_and, id_eq]
    constructor
    · rintro ⟨A, ⟨i, hAi⟩, hpA⟩
      rcases Finset.mem_union.mp hAi with h1 | h1
      · rcases Finset.mem_image.mp h1 with ⟨F, _, rfl⟩
        exact hfacePts_sub_S F.1 F.2 hpA
      · rcases Finset.mem_image.mp h1 with ⟨q, _, rfl⟩
        rw [Finset.mem_singleton.mp hpA]; exact (Finset.mem_sdiff.mp q.2).1
    · intro hpS
      by_cases hpB : p ∈ bigCovered
      · let F : {F // F ∈ ℱ} := ⟨assignFace ⟨p, hpB⟩, hassign_mem ⟨p, hpB⟩⟩
        have hp_in : p ∈ facePts F.1 := Finset.mem_filter.mpr ⟨hpB, hpB, rfl⟩
        refine ⟨facePts F.1, ⟨idxOfFace F, Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ⟨p, hp_in⟩⟩,
            rfl⟩,
            rfl⟩)⟩, hp_in⟩
      · have hpRem : p ∈ smallRem := Finset.mem_sdiff.mpr ⟨hpS, hpB⟩
        let q : {x // x ∈ smallRem} := ⟨p, hpRem⟩
        refine ⟨{p}, ⟨smallIdx q, Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩)⟩,
          Finset.mem_singleton_self p⟩
  have hP'_isl : ∀ A ∈ P', IsMonochromaticIsland S col A := by
    intro A hA
    rcases Finset.mem_biUnion.mp hA with ⟨i, _, hAi⟩
    rcases Finset.mem_union.mp hAi with h1 | h1
    · rcases Finset.mem_image.mp h1 with ⟨F, hF, rfl⟩
      have hneF : (facePts F.1).Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp hF).1).2
      have hsubI : facePts F.1 ⊆ L[(idxOfFace F).val] := hfacePts_sub_island F
      have hI := (isOverlapGreedyRun_iff.mp hL).1 _ (List.getElem_mem (idxOfFace F).isLt)
      rw [isMonochromaticIsland_iff]
      refine ⟨?_, hneF, hI.isMonochromatic.subset hsubI⟩
      rw [EuclideanGeometry.isIslandIn_iff_subset]
      refine ⟨hsubI.trans hI.subset, fun q hqS hqH ↦ ?_⟩
      -- Since `q ∈ S = P'.biUnion id`, `q ∈ B` for some `B ∈ P'`; if `B ≠ facePts F.1`,
      -- `q ∈ CH(facePts F.1) ∩ CH(B)`, contradicting `hP'_disj`!
      rw [← hP'_cov] at hqS
      rcases Finset.mem_biUnion.mp hqS with ⟨B, hB, hqB⟩
      by_cases hBA : B = facePts F.1
      · exact hBA ▸ hqB
      · exfalso
        exact Set.disjoint_left.mp (hP'_disj (Finset.mem_coe.mpr hA) (Finset.mem_coe.mpr hB)
          (Ne.symm hBA)) hqH (subset_convexHull ℝ _ hqB)
    · rcases Finset.mem_image.mp h1 with ⟨q, _, rfl⟩
      exact isMonochromaticIsland_singleton (Finset.mem_sdiff.mp q.2).1
  -- Compatibility of `ℱ_compat` with `fun i : Fin m ↦ L[i.val]`:
  have hU_L : (Finset.univ : Finset (Fin m)).biUnion (fun i ↦ L[i.val]) = S := by
    rw [← (isOverlapGreedyRun_iff.mp hL).2.1]
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset, id_eq]
    constructor
    · rintro ⟨i, hpi⟩; exact ⟨L[i.val], List.getElem_mem i.isLt, hpi⟩
    · rintro ⟨I, hI, hpI⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hI
      exact ⟨⟨j, hj⟩, hpI⟩
  have hcompat : AreCompatibleIslands (fun i : Fin m ↦ L[i.val]) P' := by
    rw [areCompatibleIslands_iff]
    refine ⟨ℱ_compat, rfl, hcompat_disj, areCompatibleFamilies_iff.mpr ⟨?_, ?_, hP'_disj⟩⟩
    · rw [hU_L, ← hP'_cov]
      ext p
      simp only [P', Finset.mem_biUnion, Finset.mem_univ, true_and, id_eq]
      exact ⟨fun ⟨i, A, hAi, hpA⟩ ↦ ⟨A, ⟨i, hAi⟩, hpA⟩,
        fun ⟨A, ⟨i, hAi⟩, hpA⟩ ↦ ⟨i, A, hAi, hpA⟩⟩
    · intro i p hp
      rcases Finset.mem_biUnion.mp hp with ⟨A, hAi, hpA⟩
      rcases Finset.mem_union.mp hAi with h1 | h1
      · rcases Finset.mem_image.mp h1 with ⟨F, hF, rfl⟩
        rw [← (Finset.mem_filter.mp hF).2]; exact hfacePts_sub_island F hpA
      · rcases Finset.mem_image.mp h1 with ⟨q, hq, rfl⟩
        rw [Finset.mem_singleton.mp hpA, ← (Finset.mem_filter.mp hq).2]
        exact hsmall_mem q
  -- Cardinality bound: `P'.card ≤ ℱ.card + 2 * m`!
  have hsmall_card : smallRem.card ≤ 2 * m := smallRem_card_le hsmall_ex
  have hP'_card : P'.card ≤ ℱ.card + 2 * m := by
    have hsub : P' ⊆ (ℱ.image facePts) ∪ (smallRem.image fun p ↦ ({p} : Finset Point)) := by
      intro A hA
      rcases Finset.mem_biUnion.mp hA with ⟨i, _, hAi⟩
      rcases Finset.mem_union.mp hAi with h1 | h1
      · rcases Finset.mem_image.mp h1 with ⟨F, _, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨F.1, F.2, rfl⟩)
      · rcases Finset.mem_image.mp h1 with ⟨q, _, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q.1, q.2, rfl⟩)
    calc P'.card ≤ ((ℱ.image facePts) ∪ (smallRem.image fun p ↦ ({p} : Finset Point))).card :=
            Finset.card_le_card hsub
      _ ≤ (ℱ.image facePts).card + (smallRem.image fun p ↦ ({p} : Finset Point)).card :=
            Finset.card_union_le _ _
      _ ≤ ℱ.card + smallRem.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ ℱ.card + 2 * m := Nat.add_le_add_left hsmall_card _
  exact ⟨P', isIslandPartition_iff.mpr ⟨hP'_isl, hP'_cov, hP'_disj⟩, hcompat, hP'_card⟩

/-! ### Section 4: Overlap-Greedy Length Bound via `Cslib.Algorithms.Lean.SetCover.greedy` -/

/-- Existence of a valid overlap-greedy run for every finite colored point set `(S, col)`,
constructed directly via `Cslib.Algorithms.Lean.SetCover.greedy` over monochromatic islands sorted
by increasing total cardinality. -/
theorem exists_isOverlapGreedyRun {α : Type*}
    (S : Finset Point) (col : Point → α) :
    ∃ L : List (Finset Point), IsOverlapGreedyRun S col L := by
  classical
  let allIsl : Finset (Finset Point) := S.powerset.filter (IsMonochromaticIsland S col)
  let J : List (Finset Point) := allIsl.toList.mergeSort (fun A B ↦ decide (A.card ≤ B.card))
  have hJ_mem : ∀ I : Finset Point, I ∈ J ↔ IsMonochromaticIsland S col I := fun I ↦ by
    simp only [J, List.mem_mergeSort, Finset.mem_toList, allIsl, Finset.mem_filter,
      Finset.mem_powerset, and_iff_right_iff_imp]
    exact fun h ↦ h.subset
  have hJ_sorted : J.Pairwise (fun A B ↦ A.card ≤ B.card) := by
    have h := List.pairwise_mergeSort (le := fun A B : Finset Point ↦ decide (A.card ≤ B.card))
      (fun a b c hab hbc ↦
        decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b ↦ by
        rcases le_total a.card b.card with h | h
        · simp [decide_eq_true h]
        · simp [decide_eq_true h]) allIsl.toList
    exact h.imp fun hle ↦ of_decide_eq_true hle
  let w : Finset Point → ℝ := fun _ ↦ 1
  let L := Cslib.Algorithms.Lean.SetCover.greedy id w J S
  have hcov_S : ∀ a ∈ S, ∃ I ∈ J, a ∈ id I := fun a ha ↦
    ⟨{a}, (hJ_mem {a}).mpr (isMonochromaticIsland_singleton ha), Finset.mem_singleton_self a⟩
  have hL_isl : ∀ I ∈ L, IsMonochromaticIsland S col I := fun I hI ↦
    (hJ_mem I).mp (Cslib.Algorithms.Lean.SetCover.greedy_subset hI)
  have hL_cov : L.toFinset.biUnion id = S := by
    ext p
    simp only [Finset.mem_biUnion, List.mem_toFinset, id_eq]
    constructor
    · rintro ⟨I, hI, hpI⟩; exact (hL_isl I hI).subset hpI
    · intro hpS
      obtain ⟨I, hI, hpI⟩ := Cslib.Algorithms.Lean.SetCover.greedy_covers (w := w) hcov_S p hpS
      exact ⟨I, hI, hpI⟩
  -- Induction on `greedyLoop` to verify the step-by-step greedy + tie-breaking property!
  have hloop : ∀ (k : ℕ) (R : Finset Point) (pref : List (Finset Point)),
      R = S \ pref.toFinset.biUnion id →
      (∀ t (ht : t < (Cslib.Algorithms.Lean.SetCover.greedyLoop id w J k R).length),
        let L' := pref ++ Cslib.Algorithms.Lean.SetCover.greedyLoop id w J k R
        let U := S \ coveredBefore L' (pref.length + t)
        (L'[pref.length + t]'(by simp [L']; omega) ∩ U).Nonempty ∧
        ∀ I : Finset Point, IsMonochromaticIsland S col I →
          (I ∩ U).card ≤ (L'[pref.length + t]'(by simp [L']; omega) ∩ U).card ∧
          ((I ∩ U).card = (L'[pref.length + t]'(by simp [L']; omega) ∩ U).card →
            (L'[pref.length + t]'(by simp [L']; omega) ∩ coveredBefore L' (pref.length + t)).card ≤
            (I ∩ coveredBefore L' (pref.length + t)).card)) := by
    intro k
    induction k with
    | zero => intro _ _ _ t ht; simp [Cslib.Algorithms.Lean.SetCover.greedyLoop] at ht
    | succ k ih =>
      intro R pref hR t ht
      generalize hLs : Cslib.Algorithms.Lean.SetCover.greedyLoop id w J (k + 1) R = Ls at ht ⊢
      simp only [Cslib.Algorithms.Lean.SetCover.greedyLoop] at hLs
      cases hbest : Cslib.Algorithms.Lean.SetCover.bestSet id w J R with
      | none => rw [hbest] at hLs; subst hLs; simp at ht
      | some I₀ =>
        rw [hbest] at hLs; subst hLs
        simp only [id_eq] at ht ⊢
        obtain ⟨hI₀J, hI₀_ne, hI₀_min⟩ := Cslib.Algorithms.Lean.SetCover.bestSet_spec hbest
        cases t with
        | zero =>
          have hcov_eq : coveredBefore
              (pref ++ I₀ :: Cslib.Algorithms.Lean.SetCover.greedyLoop id w J k (R \ I₀))
              (pref.length + 0) = pref.toFinset.biUnion id := by
            ext p
            simp only [mem_coveredBefore_iff, Finset.mem_biUnion, List.mem_toFinset, id_eq]
            constructor
            · rintro ⟨j, hj, hpj⟩
              have hjp : j < pref.length := by
                have := lt_of_lt_of_le hj (min_le_left _ _); omega
              rw [List.getElem_append_left hjp] at hpj
              exact ⟨pref[j], List.getElem_mem hjp, hpj⟩
            · rintro ⟨I, hI, hpI⟩
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hI
              have hlt' : j < min (pref.length + 0)
                  (pref ++ I₀ :: Cslib.Algorithms.Lean.SetCover.greedyLoop id w J k (R \ I₀)).length
                  := by simp; omega
              exact ⟨j, hlt', by rwa [List.getElem_append_left hj]⟩
          have hget : (pref ++ I₀ ::
              Cslib.Algorithms.Lean.SetCover.greedyLoop id w J k (R \ I₀))[pref.length + 0]'(by
                simp) = I₀ := by simp
          rw [hcov_eq, ← hR, hget]
          refine ⟨hI₀_ne, fun I hI ↦ ?_⟩
          have hIJ : I ∈ J := (hJ_mem I).mpr hI
          have hle : (I ∩ R).card ≤ (I₀ ∩ R).card := by
            by_cases hne : (I ∩ R).Nonempty
            · have hcost := hI₀_min I hIJ hne
              simp only [Cslib.Algorithms.Lean.SetCover.costPerUncovered, id_eq, w] at hcost
              have hp1 : (0 : ℝ) < (I₀ ∩ R).card := by exact_mod_cast hI₀_ne.card_pos
              have hp2 : (0 : ℝ) < (I ∩ R).card := by exact_mod_cast hne.card_pos
              have hle_r : ((I ∩ R).card : ℝ) ≤ ((I₀ ∩ R).card : ℝ) := by
                rwa [one_div_le_one_div hp1 hp2] at hcost
              exact_mod_cast hle_r
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
          refine ⟨hle, fun heq ↦ ?_⟩
          -- Tie-breaking: `I₀` came no later than `I` in `J.filter ...`, hence `I₀.card ≤ I.card`!
          have hI_ne : (I ∩ R).Nonempty := Finset.card_pos.mp (by rw [heq]; exact hI₀_ne.card_pos)
          have hcost_eq : Cslib.Algorithms.Lean.SetCover.costPerUncovered id w R I =
              Cslib.Algorithms.Lean.SetCover.costPerUncovered id w R I₀ := by
            simp [Cslib.Algorithms.Lean.SetCover.costPerUncovered, w, heq]
          let F := J.filter fun A ↦ decide (A ∩ R).Nonempty
          have hidx_le : F.idxOf I₀ ≤ F.idxOf I :=
            List.index_of_argmin (a := I) (f :=
              Cslib.Algorithms.Lean.SetCover.costPerUncovered id w R)
              hbest hcost_eq.le
          have hF_sorted : F.Pairwise (fun A B ↦ A.card ≤ B.card) := hJ_sorted.filter _
          have hI₀F : I₀ ∈ F := List.mem_filter.mpr ⟨hI₀J, decide_eq_true hI₀_ne⟩
          have hIF : I ∈ F := List.mem_filter.mpr ⟨hIJ, decide_eq_true hI_ne⟩
          have hcard_le : I₀.card ≤ I.card := by
            rcases eq_or_lt_of_le hidx_le with hidx_eq | hidx_lt
            · have : I₀ = I := by
                have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hI₀F)
                have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hIF)
                rw [← h1, ← h2]; congr 1
              rw [this]
            · have hget1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hI₀F)
              have hget2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hIF)
              have hpw := List.pairwise_iff_getElem.mp hF_sorted (F.idxOf I₀) (F.idxOf I)
                (List.idxOf_lt_length_iff.mpr hI₀F) (List.idxOf_lt_length_iff.mpr hIF) hidx_lt
              rwa [hget1, hget2] at hpw
          have hpart : ∀ A : Finset Point, A ⊆ S →
              (A ∩ R).card + (A ∩ pref.toFinset.biUnion id).card = A.card := fun A hAS ↦ by
            have hdisj : Disjoint (A ∩ R) (A ∩ pref.toFinset.biUnion id) := by
              rw [Finset.disjoint_left]; intro x h1 h2
              exact (Finset.mem_sdiff.mp (hR ▸ (Finset.mem_inter.mp h1).2)).2
                (Finset.mem_inter.mp h2).2
            rw [← Finset.card_union_of_disjoint hdisj]
            congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, hR, Finset.mem_sdiff]
            constructor
            · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
            · intro hx
              by_cases hxc : x ∈ pref.toFinset.biUnion id
              · exact Or.inr ⟨hx, hxc⟩
              · exact Or.inl ⟨hx, hAS hx, hxc⟩
          have h1 := hpart I₀ ((hJ_mem I₀).mp hI₀J).subset
          have h2 := hpart I hI.subset
          omega
        | succ t =>
          have hR' : R \ I₀ = S \ (pref ++ [I₀]).toFinset.biUnion id := by
            rw [hR]; ext x; simp [Finset.mem_sdiff, Finset.mem_biUnion, not_or]
            tauto
          have hrec := ih (R \ I₀) (pref ++ [I₀]) hR' t (by simp at ht; omega)
          have hEqList : pref ++ I₀ :: Cslib.Algorithms.Lean.SetCover.greedyLoop id w J k (R \ I₀) =
              (pref ++ [I₀]) ++ Cslib.Algorithms.Lean.SetCover.greedyLoop id w J k (R \ I₀) := by
            simp
          have hEqIdx : pref.length + (t + 1) = (pref ++ [I₀]).length + t := by simp; omega
          simpa only [hEqList, hEqIdx] using hrec
  refine ⟨L, isOverlapGreedyRun_iff.mpr ⟨hL_isl, hL_cov, fun t ht ↦ ?_⟩⟩
  simpa only [L, Cslib.Algorithms.Lean.SetCover.greedy, List.nil_append, List.length_nil,
    zero_add] using hloop S.card S [] (by simp) t ht

/-- **Logarithmic length bound for EVERY overlap-greedy run**: using
`Cslib.Algorithms.Lean.SetCover.sum_greedy_le_one_add_log_mul`, every overlap-greedy run `L` on
`(S, col)` satisfies `(L.length : ℝ) ≤ (1 + Real.log S.card) * optCover S col` and hence
`(L.length : ℝ) ≤ (1 + Real.log S.card) * optPartition S col`. -/
theorem overlapGreedy_length_le {α : Type*}
    {S : Finset Point} {col : Point → α}
    {L : List (Finset Point)} (hL : IsOverlapGreedyRun S col L) :
    (L.length : ℝ) ≤ (1 + Real.log S.card) * (optCover S col : ℝ) ∧
    (L.length : ℝ) ≤ (1 + Real.log S.card) * (optPartition S col : ℝ) := by
  classical
  let allIsl : Finset (Finset Point) := S.powerset.filter (IsMonochromaticIsland S col)
  let J : List (Finset Point) := L ++ allIsl.toList
  let w : Finset Point → ℝ := fun _ ↦ 1
  -- Show `Cslib.Algorithms.Lean.SetCover.greedy id w J S = L`!
  have hJ_isl : ∀ I ∈ J, IsMonochromaticIsland S col I := by
    intro I hI
    rcases List.mem_append.mp hI with hIL | hIa
    · exact (isOverlapGreedyRun_iff.mp hL).1 I hIL
    · exact (Finset.mem_filter.mp (Finset.mem_toList.mp hIa)).2
  have hgreedy_eq : ∀ (t : ℕ) (ht : t ≤ L.length) (k : ℕ) (hk : (S \ coveredBefore L t).card ≤ k),
      Cslib.Algorithms.Lean.SetCover.greedyLoop id w J k (S \ coveredBefore L t) = L.drop t := by
    intro t ht k hk
    induction k generalizing t with
    | zero =>
      have hR0 : S \ coveredBefore L t = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      have ht_eq : t = L.length := by
        by_contra hne
        have hlt : t < L.length := lt_of_le_of_ne ht hne
        obtain ⟨p, hp⟩ := ((isOverlapGreedyRun_iff.mp hL).2.2 t hlt).1
        rw [hR0] at hp; simp at hp
      subst ht_eq
      simp [Cslib.Algorithms.Lean.SetCover.greedyLoop]
    | succ k ih =>
      by_cases hteq : t = L.length
      · subst hteq
        have hR0 : S \ coveredBefore L L.length = ∅ := by
          rw [Finset.sdiff_eq_empty_iff_subset]
          have hcov : coveredBefore L L.length = S := by
            rw [← (isOverlapGreedyRun_iff.mp hL).2.1]
            ext p
            simp only [mem_coveredBefore_iff, Finset.mem_biUnion, List.mem_toFinset, id_eq,
              min_self]
            constructor
            · rintro ⟨j, hj, hpj⟩; exact ⟨L[j], List.getElem_mem hj, hpj⟩
            · rintro ⟨I, hI, hpI⟩
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hI
              exact ⟨j, hj, hpI⟩
          rw [hcov]
        simp only [Cslib.Algorithms.Lean.SetCover.greedyLoop, List.drop_length]
        have hnone : Cslib.Algorithms.Lean.SetCover.bestSet id w J (S \ coveredBefore L L.length) =
            none := by
          rw [Cslib.Algorithms.Lean.SetCover.bestSet_eq_none_iff]
          intro I _; rw [hR0]; simp
        rw [hnone]
      · have hlt : t < L.length := lt_of_le_of_ne ht hteq
        let R := S \ coveredBefore L t
        have hstep := (isOverlapGreedyRun_iff.mp hL).2.2 t hlt
        -- Show `bestSet id w J R = some L[t]`!
        have hbest : Cslib.Algorithms.Lean.SetCover.bestSet id w J R = some L[t] := by
          unfold Cslib.Algorithms.Lean.SetCover.bestSet
          have hsplit : J = L.take t ++ (L[t] :: (L.drop (t + 1) ++ allIsl.toList)) := by
            rw [← List.cons_append, ← List.append_assoc, List.cons_getElem_drop_succ (h := hlt),
              List.take_append_drop]
          have hfilt_take : (L.take t).filter (fun I ↦ decide (id I ∩ R).Nonempty) = [] := by
            rw [List.filter_eq_nil_iff]
            intro I hI
            simp only [id_eq, decide_eq_true_eq, Finset.not_nonempty_iff_eq_empty]
            ext p
            simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
            intro hpI hpR
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hI
            simp only [List.length_take] at hj
            rw [List.getElem_take] at hpI
            exact (Finset.mem_sdiff.mp hpR).2 (mem_coveredBefore_iff.mpr ⟨j, hj, hpI⟩)
          have hfilt_eq : J.filter (fun I ↦ decide (id I ∩ R).Nonempty) =
              L[t] :: (L.drop (t + 1) ++ allIsl.toList).filter
                (fun I ↦ decide (id I ∩ R).Nonempty) := by
            rw [hsplit, List.filter_append, hfilt_take, List.nil_append, List.filter_cons]
            have hne_t : (id L[t] ∩ R).Nonempty := hstep.1
            simp only [hne_t, decide_true, ↓reduceIte]
          rw [hfilt_eq, List.argmin_cons]
          cases hrest : ((L.drop (t + 1) ++ allIsl.toList).filter
              (fun I ↦ decide (id I ∩ R).Nonempty)).argmin
              (Cslib.Algorithms.Lean.SetCover.costPerUncovered id w R) with
          | none => rfl
          | some c =>
            dsimp only
            have hc_mem := List.mem_filter.mp (List.argmin_mem hrest)
            have hc_J : c ∈ J := by
              rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hc_mem.1)
            have hc_isl : IsMonochromaticIsland S col c := hJ_isl c hc_J
            have hc_ne : (c ∩ R).Nonempty := of_decide_eq_true hc_mem.2
            have hle_card : (c ∩ R).card ≤ (L[t] ∩ R).card := (hstep.2 c hc_isl).1
            have hle_cost : Cslib.Algorithms.Lean.SetCover.costPerUncovered id w R L[t] ≤
                Cslib.Algorithms.Lean.SetCover.costPerUncovered id w R c := by
              simp only [Cslib.Algorithms.Lean.SetCover.costPerUncovered, id_eq, w]
              have hp1 : (0 : ℝ) < (L[t] ∩ R).card := by exact_mod_cast hstep.1.card_pos
              have hp2 : (0 : ℝ) < (c ∩ R).card := by exact_mod_cast hc_ne.card_pos
              rw [one_div_le_one_div hp1 hp2]
              exact_mod_cast hle_card
            simp only [not_lt.mpr hle_cost, ↓reduceIte]
        have hR_next : R \ L[t] = S \ coveredBefore L (t + 1) := by
          ext p
          simp only [R, Finset.mem_sdiff, mem_coveredBefore_iff]
          constructor
          · rintro ⟨⟨hpS, hnot⟩, hpLt⟩
            refine ⟨hpS, ?_⟩
            rintro ⟨j, hj, hpj⟩
            have hj_le : j ≤ t := by have := lt_of_lt_of_le hj (min_le_left _ _); omega
            rcases eq_or_lt_of_le hj_le with rfl | hjt
            · exact hpLt hpj
            · exact hnot ⟨j, lt_min hjt (lt_of_lt_of_le hj (min_le_right _ _)), hpj⟩
          · rintro ⟨hpS, hnot⟩
            refine ⟨⟨hpS, ?_⟩, ?_⟩
            · rintro ⟨j, hj, hpj⟩
              exact hnot ⟨j,
                lt_min ((lt_of_lt_of_le hj (min_le_left _ _)).trans (Nat.lt_succ_self t))
                (lt_of_lt_of_le hj (min_le_right _ _)), hpj⟩
            · intro hpLt
              exact hnot ⟨t, lt_min (Nat.lt_succ_self t) hlt, hpLt⟩
        have hk_next : (S \ coveredBefore L (t + 1)).card ≤ k := by
          rw [← hR_next]
          have hRcard : R.card ≤ k + 1 := hk
          have h1 := Finset.card_sdiff_add_card_inter R L[t]
          have h2 := (Finset.inter_comm R L[t] ▸ hstep.1).card_pos
          omega
        change Cslib.Algorithms.Lean.SetCover.greedyLoop id w J (k + 1) R = L.drop t
        simp only [Cslib.Algorithms.Lean.SetCover.greedyLoop, hbest, id_eq]
        rw [hR_next, ih (t + 1) hlt hk_next, List.cons_getElem_drop_succ]
  have hgreedy_L : Cslib.Algorithms.Lean.SetCover.greedy id w J S = L := by
    have hcov0 : coveredBefore L 0 = ∅ := by ext p; simp [mem_coveredBefore_iff]
    have h := hgreedy_eq 0 (Nat.zero_le _) S.card (by simp [hcov0])
    simpa [Cslib.Algorithms.Lean.SetCover.greedy, hcov0] using h
  obtain ⟨C, hC, hC_card⟩ := exists_optCover S col
  obtain ⟨hC_isl, hC_cov⟩ := isIslandCover_iff.mp hC
  have hbound := Cslib.Algorithms.Lean.SetCover.sum_greedy_le_one_add_log_mul
    (S := id) (w := w) (J := J) (U := S) (C := C) (d := S.card)
    (fun _ _ ↦ zero_le_one)
    (fun I hI ↦ List.mem_append_right _ (Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hC_isl I hI).subset, hC_isl I hI⟩)))
    (fun p hp ↦ by
      rw [← hC_cov] at hp
      rcases Finset.mem_biUnion.mp hp with ⟨I, hI, hpI⟩
      exact ⟨I, hI, hpI⟩)
    (fun _ _ ↦ Finset.card_le_card Finset.inter_subset_right)
  rw [hgreedy_L] at hbound
  have hsum_L : (L.map w).sum = (L.length : ℝ) := by
    simp [w, List.sum_replicate]
  have hsum_C : ∑ _I ∈ C, w _I = (optCover S col : ℝ) := by
    simp [w, hC_card]
  rw [hsum_L, hsum_C] at hbound
  refine ⟨hbound, hbound.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (optCover_le_optPartition S col)) ?_)⟩
  by_cases hS0 : S.card = 0
  · simp [hS0]
  · have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hS0)
    linarith [Real.log_nonneg h1]

/-! ### Section 5: Corollary `boldOverlapGreedy` (`main.tex:623-625`) -/

/-- **Corollary `boldOverlapGreedy`** (`main.tex:623-625`):
For every nonempty general-position colored point set `(S, col)` and every overlap-greedy run `L`,
bold augmentation produces an island partition `P'` compatible with `L` of cardinality at most
`3 * Opt_P ^ 3 * (1 + log n) ^ 2`, giving approximation ratio
`≤ 3 * Opt_P ^ 2 * (1 + log n) ^ 2 = O(Opt_P ^ 2 * log ^ 2 n)`. -/
theorem boldOverlapGreedy_approxRatio {α : Type*}
    {S : Finset Point} {col : Point → α} (hne : S.Nonempty) (hgp : InGeneralPosition S)
    {L : List (Finset Point)} (hL : IsOverlapGreedyRun S col L) :
    ∃ P' : Finset (Finset Point),
      IsIslandPartition S col P' ∧
      AreCompatibleIslands (fun i : Fin L.length ↦ L[i.val]) P' ∧
      (P'.card : ℝ) ≤
        (3 * (optPartition S col : ℝ) ^ 2 * (1 + Real.log S.card) ^ 2) *
          (optPartition S col : ℝ) := by
  obtain ⟨ℱ, hℱ, hℱ_card⟩ := exists_islandArrangement_all hgp hL L.length le_rfl
  obtain ⟨P', hP'_part, hP'_compat, hP'_card⟩ := extract_compatible_islandPartition hgp hL hℱ
  refine ⟨P', hP'_part, hP'_compat, ?_⟩
  have hm_pos : 1 ≤ L.length := by
    by_contra h0
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hS0 : S = ∅ := by rw [← (isOverlapGreedyRun_iff.mp hL).2.1, hnil]; simp
    exact hne.ne_empty hS0
  have hOpt_pos : 1 ≤ optPartition S col := optPartition_pos_of_nonempty hne
  have hm_ne0 : L.length ≠ 0 := by omega
  simp only [hm_ne0, ↓reduceIte] at hℱ_card
  have hP'_nat : P'.card ≤ 3 * optPartition S col * L.length * L.length := by
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
    rw [hm'] at hℱ_card hP'_card ⊢
    have hsub_eq : m' + 1 - 1 = m' := by omega
    rw [Nat.succ_eq_add_one, hsub_eq] at hℱ_card
    rw [Nat.succ_eq_add_one] at hP'_card ⊢
    have h1 : 1 ≤ optPartition S col * (m' + 1) :=
      Nat.mul_le_mul hOpt_pos (Nat.succ_pos m')
    have h2 : 1 + optPartition S col * (m' + 1) * m' ≤
        optPartition S col * (m' + 1) * (m' + 1) := by
      have heq : optPartition S col * (m' + 1) * (m' + 1) =
          optPartition S col * (m' + 1) * m' + optPartition S col * (m' + 1) := by ring
      omega
    have h3 : m' + 1 ≤ optPartition S col * (m' + 1) * (m' + 1) := by
      calc m' + 1 = 1 * (m' + 1) * 1 := by ring
        _ ≤ optPartition S col * (m' + 1) * (m' + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul hOpt_pos le_rfl) (Nat.succ_pos m')
    have hring3 : 3 * optPartition S col * (m' + 1) * (m' + 1) =
        3 * (optPartition S col * (m' + 1) * (m' + 1)) := by ring
    omega
  have hlen_le : (L.length : ℝ) ≤ (1 + Real.log S.card) * (optPartition S col : ℝ) :=
    (overlapGreedy_length_le hL).2
  have hm_nn : (0 : ℝ) ≤ (L.length : ℝ) := Nat.cast_nonneg _
  have hOpt_nn : (0 : ℝ) ≤ (optPartition S col : ℝ) := Nat.cast_nonneg _
  have hP'_r : (P'.card : ℝ) ≤ 3 * (optPartition S col : ℝ) * (L.length : ℝ) ^ 2 := by
    have hcast : (P'.card : ℝ) ≤ (3 * optPartition S col * L.length * L.length : ℕ) :=
      Nat.cast_le.mpr hP'_nat
    push_cast at hcast
    linarith [show (3 : ℝ) * optPartition S col * L.length * L.length =
      3 * optPartition S col * (L.length : ℝ) ^ 2 by ring]
  have hsq : (L.length : ℝ) ^ 2 ≤ ((1 + Real.log S.card) * (optPartition S col : ℝ)) ^ 2 :=
    sq_le_sq' (by
      have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hne.card_pos
      have hlog : 0 ≤ Real.log S.card := Real.log_nonneg h1
      nlinarith) hlen_le
  have hmul : 3 * (optPartition S col : ℝ) * (L.length : ℝ) ^ 2 ≤
      3 * (optPartition S col : ℝ) * ((1 + Real.log S.card) * (optPartition S col : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have hring : 3 * (optPartition S col : ℝ) * ((1 +
    Real.log S.card) * (optPartition S col : ℝ)) ^ 2 =
      (3 * (optPartition S col : ℝ) ^ 2 * (1 +
        Real.log S.card) ^ 2) * (optPartition S col : ℝ) := by
    ring
  linarith

/-- Non-vacuity witness for `boldOverlapGreedy_approxRatio` on the 12-point general-position
hollow-frame instance. -/
theorem boldOverlapGreedy_nonvacuity_witness :
    ∃ (S : Finset Point) (col : Point → Fin 4) (L : List (Finset Point)),
      S.Nonempty ∧ InGeneralPosition S ∧ IsOverlapGreedyRun S col L ∧ L.length = 4 := by
  refine ⟨fourFramePoints, fourFrameColor,
    [fourFrameTri 0, fourFrameTri 1, fourFrameTri 2, fourFrameTri 3],
    ?_, not_exists_literalIslandArrangement_fourFrame.1,
    not_exists_literalIslandArrangement_fourFrame.2.1, rfl⟩
  exact ⟨pt (-6) 1, Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, by simp [fourFrameTri]⟩⟩

end Papers.arxiv_2402_13340
