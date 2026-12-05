module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kristian Haugland, "A generalization of
   the hexastix arrangement to higher dimensions", arXiv:2408.07112 (v1),
   https://arxiv.org/abs/2408.07112. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07112.PrismFivePolytope

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Polyhedral Cone and Simplicial Decomposition of the Five-Dimensional Voronoi Cross-Section

Formalization of the simplicial fan decomposition of the four-dimensional Voronoi cross-section
polytope `prismFivePolytope` in $H_4$ from Section 4 ("Generalized prisms"), Example 4.2 ($n = 5$)
of Jan Kristian Haugland, *"A generalization of the hexastix arrangement to higher dimensions"*,
`arXiv:2408.07112v1`, verified under standard Lean axioms:

1. **Active 2D faces of `F_0` and rational duality certificates**: `prismFiveActiveNormal`,
   `prismFiveActiveFace`, `prismFiveFoot_mem_facet0`, inactive-facet Farkas certificates, and
   positive spanning relations on `F_0` and each of its 11 active 2D faces.
2. **Fan triangulation of `F_0`**: `prismFiveFacet0_eq_iUnion_simplices`, expressing
   `prismFiveFacet0` as the union of the 32 fan tetrahedra `prismFiveFacet0Simplex s`.
3. **Conic decomposition, convex hull, and extreme points**:
   `prismFivePolytope_eq_iUnion_faceSimplices`, `prismFivePolytope_eq_convexHull_vertices`, and
   `extremePoints_prismFivePolytope_eq`.
4. **Almost-everywhere disjointness**: `pairwise_aedisjoint_prismFiveFaceSimplex_orbits`, showing
   the 640 4-simplices across the 20 facets and 32 fan tetrahedra are pairwise `AEDisjoint` for
   Lebesgue volume on $H_4$.

## Main declarations

* `Papers.arxiv_2408_07112.prismFiveActiveNormal`,
  `Papers.arxiv_2408_07112.prismFiveActiveFace`,
  `Papers.arxiv_2408_07112.prismFiveFoot_mem_facet0`
* `Papers.arxiv_2408_07112.prismFiveFacet0_eq_iUnion_simplices`
* `Papers.arxiv_2408_07112.prismFivePolytope_eq_iUnion_faceSimplices`,
  `Papers.arxiv_2408_07112.prismFivePolytope_eq_convexHull_vertices`,
  `Papers.arxiv_2408_07112.extremePoints_prismFivePolytope_eq`
* `Papers.arxiv_2408_07112.pairwise_aedisjoint_prismFiveFaceSimplex_orbits`

## Source correspondence

* `main.tex` (`arXiv:2408.07112v1`), Section 4 ("Generalized
  prisms"), Example 4.2 ($n = 5$):
  - Convex-hull equivalence between the halfspace polytope `prismFivePolytope` and the 90
    extended-cyclic vertices `prismFiveVertices`: `prismFivePolytope_eq_convexHull_vertices`,
    `extremePoints_prismFivePolytope_eq`.
  - Conic triangulation into 640 almost-everywhere disjoint 4-simplices:
    `prismFivePolytope_eq_iUnion_faceSimplices`,
    `pairwise_aedisjoint_prismFiveFaceSimplex_orbits`.
-/

public section

namespace Papers.arxiv_2408_07112

open Finset MeasureTheory Submodule
open scoped EuclideanSpace

/-! ### 1. Active 2D faces, Farkas certificates, and `F_0` fan certificates -/

/-- Real normal vector of the `r`-th active 2D face of `prismFiveFacet0`. -/
def prismFiveActiveNormal (r : Fin 11) (k : Fin 5) : ℝ :=
  (prismFiveActiveNormalInt r k : ℝ)

/-- Definitional unfolding of `prismFiveActiveNormal`. -/
theorem prismFiveActiveNormal_def (r : Fin 11) (k : Fin 5) :
    prismFiveActiveNormal r k = (prismFiveActiveNormalInt r k : ℝ) := by rfl

/-- The `r`-th active 2D boundary face of `prismFiveFacet0`. -/
def prismFiveActiveFace (r : Fin 11) : Set (Euclidean.zeroSumHyperplane 4) :=
  {y ∈ prismFiveFacet0 |
    ∑ k : Fin 5, prismFiveActiveNormal r k * (y : EuclideanSpace ℝ (Fin 5)) k = 5 / 4}

/-- Definitional unfolding of `prismFiveActiveFace`. -/
theorem prismFiveActiveFace_def (r : Fin 11) :
    prismFiveActiveFace r = {y ∈ prismFiveFacet0 |
      ∑ k : Fin 5, prismFiveActiveNormal r k * (y : EuclideanSpace ℝ (Fin 5)) k = 5 / 4} := by rfl

/-- Membership characterization for `prismFiveActiveFace`. -/
@[simp, grind =]
theorem mem_prismFiveActiveFace_iff {r : Fin 11} {y : Euclidean.zeroSumHyperplane 4} :
    y ∈ prismFiveActiveFace r ↔ y ∈ prismFiveFacet0 ∧
      ∑ k : Fin 5, prismFiveActiveNormal r k * (y : EuclideanSpace ℝ (Fin 5)) k = 5 / 4 := by rfl

private def inactiveData : Fin 8 → (ℤ × ℤ) × ℤ × ℤ × (Fin 11 → ℤ)
  | 0 => ((1, 2), 43, -39, ![0, 0, 0, 7, 0, 19, 0, 0, 0, 0, 17])
  | 1 => ((1, 3), 39, -43, ![0, 0, 0, 0, 7, 0, 0, 19, 0, 17, 0])
  | 2 => ((2, 3), 129, -95, ![0, 0, 0, 0, 15, 0, 87, 0, 0, 37, 0])
  | 3 => ((2, 4), 95, -131, ![0, 0, 0, 0, 0, 24, 0, 0, 132, 0, 20])
  | 4 => ((3, 1), 95, -129, ![0, 15, 37, 0, 0, 0, 0, 0, 87, 0, 0])
  | 5 => ((3, 3), 129, -105, ![0, 0, 0, 0, 128, 0, 0, 20, 0, 0, 36])
  | 6 => ((4, 2), 129, -131, ![0, 0, 72, 0, 0, 0, 0, 48, 0, 40, 0])
  | _ => ((4, 3), 95, -100, ![24, 0, 0, 0, 13, 0, 0, 0, 0, 0, 28])

private lemma inactiveFacetData_ok_list :
    (List.finRange 8).all (fun j ↦
      let (ab, D, B, c) := inactiveData j
      (0 < D) && (B + ∑ r : Fin 11, c r ≤ D) &&
      ((List.finRange 11).all fun r ↦ 0 ≤ c r) &&
      ((List.finRange 5).all fun k ↦
        D * prismFivePermBaseInt ab k ==
          B * prismFiveBaseNormalInt k + ∑ r : Fin 11, c r * prismFiveActiveNormalInt r k)) =
      true := by
  decide

private lemma inactive_farkas_cert (j : Fin 8) :
    let (ab, D, B, c) := inactiveData j
    0 < D ∧ B + ∑ r : Fin 11, c r ≤ D ∧ (∀ r : Fin 11, 0 ≤ c r) ∧
      ∀ k : Fin 5, D * prismFivePermBaseInt ab k =
        B * prismFiveBaseNormalInt k + ∑ r : Fin 11, c r * prismFiveActiveNormalInt r k := by
  have h := inactiveFacetData_ok_list
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨hD, hsum⟩, hc⟩, hk⟩ := h j
  exact ⟨hD, hsum, hc, hk⟩

private lemma unit_classify_cert :
    ∀ g : (ZMod 5)ˣ × ZMod 5,
      (g.1.val.val : ℤ) = 1 ∧ (g.2.val : ℤ) = 0 ∨
      (∃ r : Fin 11, (g.1.val.val : ℤ) = (prismFiveActiveFaceAB r).1 ∧
        (g.2.val : ℤ) = (prismFiveActiveFaceAB r).2) ∨
      (∃ j : Fin 8, (g.1.val.val : ℤ) = (inactiveData j).1.1 ∧
        (g.2.val : ℤ) = (inactiveData j).1.2) := by decide

private lemma foot_dot_base_int :
    ∑ k : Fin 5, prismFiveBaseNormalInt k * prismFiveFootInt k = 1911780 := by decide

private lemma foot_dot_active_lt_int :
    ∀ r : Fin 11, ∑ k : Fin 5, prismFiveActiveNormalInt r k * prismFiveFootInt k < 1911780 := by
  decide

private def f0PosRelW : Fin 11 → ℤ :=
  ![112, 104, 115, 104, 104, 104, 145, 104, 104, 104, 104]

private lemma f0_pos_rel_cert :
    (∀ r : Fin 11, 0 < f0PosRelW r) ∧
    ∀ k : Fin 5, -344 * prismFiveBaseNormalInt k +
      ∑ r : Fin 11, f0PosRelW r * prismFiveActiveNormalInt r k = 0 := by decide

private lemma f0_invertible_cert :
    let M : Fin 5 → Fin 5 → ℤ :=
      Fin.cons (fun _ ↦ 1) (Fin.cons prismFiveBaseNormalInt
        (fun j ↦ prismFiveActiveNormalInt ⟨j.val, by omega⟩))
    prismFiveDet5Int M ≠ 0 ∧
    ∀ i k : Fin 5, ∑ l : Fin 5, prismFiveAdj5Int M i l * M l k =
      if i = k then prismFiveDet5Int M else 0 := by decide

private lemma mem_prismFiveFacet0_of_active_le {y : Euclidean.zeroSumHyperplane 4}
    (hbase : ∑ k : Fin 5, prismFiveBaseNormal k * (y : EuclideanSpace ℝ (Fin 5)) k = 5 / 4)
    (hact : ∀ r : Fin 11, ∑ k : Fin 5, prismFiveActiveNormal r k *
      (y : EuclideanSpace ℝ (Fin 5)) k ≤ 5 / 4) : y ∈ prismFiveFacet0 := by
  refine mem_prismFiveFacet0_iff.2 ⟨mem_prismFivePolytope_iff_units.2 fun g ↦ ?_, hbase⟩
  simp_rw [← coe_prismFiveBaseNormalInt, prismFiveBaseNormalInt_unitPerm]
  rcases unit_classify_cert g with ⟨h1, h0⟩ | ⟨r, hr1, hr2⟩ | ⟨j, hj1, hj2⟩
  · have hperm : ∀ k : Fin 5, prismFivePermBaseInt ((g.1.val.val : ℤ), (g.2.val : ℤ)) k =
        prismFiveBaseNormalInt k := fun k ↦ by rw [h1, h0]; fin_cases k <;> rfl
    simp_rw [hperm, coe_prismFiveBaseNormalInt]; exact hbase.le
  · have hperm : ∀ k : Fin 5, prismFivePermBaseInt ((g.1.val.val : ℤ), (g.2.val : ℤ)) k =
        prismFiveActiveNormalInt r k := fun k ↦ by rw [hr1, hr2]; rfl
    simp_rw [hperm]; exact hact r
  · obtain ⟨hD, hsum, hc, hlin⟩ := inactive_farkas_cert j
    set D := (inactiveData j).2.1
    set B := (inactiveData j).2.2.1
    set c := (inactiveData j).2.2.2
    have hperm : ∀ k : Fin 5, prismFivePermBaseInt ((g.1.val.val : ℤ), (g.2.val : ℤ)) k =
        prismFivePermBaseInt (inactiveData j).1 k := fun k ↦ by rw [hj1, hj2]
    simp_rw [hperm]
    have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
    have hdot : (D : ℝ) * (∑ k : Fin 5, (prismFivePermBaseInt (inactiveData j).1 k : ℝ) *
        (y : EuclideanSpace ℝ (Fin 5)) k) =
        (B : ℝ) * (∑ k : Fin 5, prismFiveBaseNormal k * (y : EuclideanSpace ℝ (Fin 5)) k) +
        ∑ r : Fin 11, (c r : ℝ) * (∑ k : Fin 5, prismFiveActiveNormal r k *
          (y : EuclideanSpace ℝ (Fin 5)) k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      have hsr : ∑ r : Fin 11, (c r : ℝ) * (∑ k : Fin 5, prismFiveActiveNormal r k *
          (y : EuclideanSpace ℝ (Fin 5)) k) =
          ∑ k : Fin 5, (∑ r : Fin 11, (c r : ℝ) * prismFiveActiveNormal r k) *
            (y : EuclideanSpace ℝ (Fin 5)) k := by
        simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_mul]
      rw [hsr, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hkR : (D : ℝ) * (prismFivePermBaseInt (inactiveData j).1 k : ℝ) =
          (B : ℝ) * prismFiveBaseNormal k +
            ∑ r : Fin 11, (c r : ℝ) * prismFiveActiveNormal r k := by
        simp only [← coe_prismFiveBaseNormalInt, prismFiveActiveNormal_def]
        exact_mod_cast hlin k
      rw [← mul_assoc, ← mul_assoc, hkR, add_mul]
    have hbd : (B : ℝ) * (5 / 4) + ∑ r : Fin 11, (c r : ℝ) * (5 / 4) ≤ (D : ℝ) * (5 / 4) := by
      rw [← Finset.sum_mul, ← add_mul]
      have hsR : (B : ℝ) + ∑ r : Fin 11, (c r : ℝ) ≤ D := by exact_mod_cast hsum
      nlinarith
    have hterms : ∑ r : Fin 11, (c r : ℝ) * (∑ k : Fin 5, prismFiveActiveNormal r k *
        (y : EuclideanSpace ℝ (Fin 5)) k) ≤ ∑ r : Fin 11, (c r : ℝ) * (5 / 4) :=
      Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hact r) (by exact_mod_cast hc r)
    rw [hbase] at hdot
    nlinarith

/-- `prismFiveFoot` belongs to `prismFiveFacet0` and lies strictly inside all 11 active faces. -/
theorem prismFiveFoot_mem_facet0 :
    prismFiveFoot ∈ prismFiveFacet0 ∧
      ∀ r : Fin 11, ∑ k : Fin 5, prismFiveActiveNormal r k *
        (prismFiveFoot : EuclideanSpace ℝ (Fin 5)) k < 5 / 4 := by
  have hscale : (prismFiveScale : ℝ) = 1529424 := by rw [prismFiveScale_def]; norm_num
  have hbase : ∑ k : Fin 5, prismFiveBaseNormal k *
      (prismFiveFoot : EuclideanSpace ℝ (Fin 5)) k = 5 / 4 := by
    simp_rw [← coe_prismFiveBaseNormalInt]
    rw [prismFiveScaleDotEq _ _ coe_prismFiveFoot_eq_div, foot_dot_base_int, hscale]
    norm_num
  have hact : ∀ r : Fin 11, ∑ k : Fin 5, prismFiveActiveNormal r k *
      (prismFiveFoot : EuclideanSpace ℝ (Fin 5)) k < 5 / 4 := fun r ↦ by
    simp_rw [prismFiveActiveNormal_def]
    rw [prismFiveScaleDotEq _ _ coe_prismFiveFoot_eq_div]
    have hint : ((∑ k : Fin 5, prismFiveActiveNormalInt r k * prismFiveFootInt k : ℤ) : ℝ) <
        1911780 := by exact_mod_cast foot_dot_active_lt_int r
    rw [hscale]; linarith
  exact ⟨mem_prismFiveFacet0_of_active_le hbase fun r ↦ (hact r).le, hact⟩

private lemma active_le_of_mem_facet0 {y : Euclidean.zeroSumHyperplane 4}
    (hy : y ∈ prismFiveFacet0) (r : Fin 11) :
    ∑ k : Fin 5, prismFiveActiveNormal r k * (y : EuclideanSpace ℝ (Fin 5)) k ≤ 5 / 4 := by
  have hcop : Nat.Coprime (prismFiveActiveFaceAB r).1.natAbs 5 := by fin_cases r <;> decide
  have h := (mem_prismFivePolytope_iff.1 (mem_prismFiveFacet0_iff.1 hy).1)
    (prismFiveActiveFaceAB r).1 (prismFiveActiveFaceAB r).2 hcop
  have hperm : ∀ k : Fin 5, prismFiveActiveNormal r k =
      prismFiveBaseNormal (extendedCyclicPerm 5 (prismFiveActiveFaceAB r).1
        (prismFiveActiveFaceAB r).2 hcop k) := fun k ↦ by
    rw [prismFiveActiveNormal_def, prismFiveActiveNormalInt_def, prismFivePermBaseInt_def,
      coe_prismFiveBaseNormalInt, extendedCyclicPerm_apply]; rfl
  simp_rw [hperm]; exact h

private lemma prismFiveFacet0Vert_mem_facet0_and_active {v : Fin 18} (r : Fin 11)
    (h1 : ∑ k : Fin 5, prismFiveBaseNormalInt k * prismFiveFacet0Int v k = 1911780)
    (h2 : ∑ k : Fin 5, prismFiveActiveNormalInt r k * prismFiveFacet0Int v k = 1911780) :
    prismFiveFacet0Vert v ∈ prismFiveFacet0 ∧
      ∑ k : Fin 5, prismFiveActiveNormal r k *
        (prismFiveFacet0Vert v : EuclideanSpace ℝ (Fin 5)) k = 5 / 4 := by
  have hscale : (prismFiveScale : ℝ) = 1529424 := by rw [prismFiveScale_def]; norm_num
  have hmem := prismFiveVertices_subset_polytope (prismFiveFacet0Vert_mem_vertices v)
  have hbase : ∑ k : Fin 5, prismFiveBaseNormal k *
      (prismFiveFacet0Vert v : EuclideanSpace ℝ (Fin 5)) k = 5 / 4 := by
    simp_rw [← coe_prismFiveBaseNormalInt]
    rw [prismFiveScaleDotEq _ _ (coe_prismFiveFacet0Vert_eq_div v), h1, hscale]; norm_num
  have hact : ∑ k : Fin 5, prismFiveActiveNormal r k *
      (prismFiveFacet0Vert v : EuclideanSpace ℝ (Fin 5)) k = 5 / 4 := by
    simp_rw [prismFiveActiveNormal_def]
    rw [prismFiveScaleDotEq _ _ (coe_prismFiveFacet0Vert_eq_div v), h2, hscale]; norm_num
  exact ⟨mem_prismFiveFacet0_iff.2 ⟨hmem, hbase⟩, hact⟩

private def faceV0 : Fin 11 → Fin 18
  | 0 => 11 | 1 => 5 | 2 => 13 | 3 => 17 | 4 => 12 | 5 => 14
  | 6 => 3 | 7 => 16 | 8 => 14 | 9 => 8 | _ => 17

private def facePrev : Fin 11 → Fin 11
  | 0 => 8 | 1 => 9 | 2 => 5 | 3 => 10 | 4 => 7 | 5 => 8
  | 6 => 8 | 7 => 3 | 8 => 10 | 9 => 2 | _ => 3

private def faceNext : Fin 11 → Fin 11
  | 0 => 10 | 1 => 2 | 2 => 7 | 3 => 5 | 4 => 10 | 5 => 10
  | 6 => 4 | 7 => 5 | 8 => 5 | 9 => 7 | _ => 5

private def facePosCoeff : Fin 11 → ℤ × ℤ × (Fin 11 → ℤ)
  | 0 => (-3507, -2839, ![0, 0, 0, 0, 1503, 0, 0, 0, 3173, 0, 2505])
  | 1 => (-17, -21, ![0, 0, 9, 0, 0, 0, 0, 0, 15, 19, 0])
  | 2 => (-520, -868, ![0, 300, 0, 0, 0, 884, 0, 315, 299, 300, 0])
  | 3 => (-81, -131, ![0, 0, 0, 0, 0, 13, 0, 129, 0, 0, 75])
  | 4 => (-28, -16, ![13, 0, 0, 0, 0, 0, 13, 29, 13, 15, 13])
  | 5 => (-868, -520, ![0, 0, 299, 300, 0, 0, 0, 300, 884, 0, 315])
  | 6 => (-75587, -46737, ![0, 0, 0, 0, 43275, 0, 0, 0, 74433, 7501, 0])
  | 7 => (-1631, -2745, ![0, 0, 1300, 1246, 1495, 1300, 0, 0, 0, 2899, 1333])
  | 8 => (-6, -6, ![5, 5, 6, 0, 5, 6, 5, 0, 0, 5, 5])
  | 9 => (-3001, -3013, ![0, 1512, 1497, 0, 2505, 0, 1500, 2505, 1500, 0, 0])
  | _ => (-2604, -2604, ![2171, 0, 0, 1303, 1300, 1300, 0, 1303, 2171, 0, 0])

private lemma face_certs_ok_list :
    (List.finRange 11).all (fun r ↦
      let v0 := faceV0 r; let ep := facePrev r; let en := faceNext r
      let (b0, br, w) := facePosCoeff r
      let M0 : Fin 5 → Fin 5 → ℤ :=
        Fin.cons (fun _ ↦ 1) (Fin.cons prismFiveBaseNormalInt
          (Fin.cons (prismFiveActiveNormalInt r)
            (Fin.cons (prismFiveActiveNormalInt ep)
              (fun _ ↦ prismFiveActiveNormalInt en))))
      (∑ k : Fin 5, prismFiveBaseNormalInt k * prismFiveFacet0Int v0 k == 1911780) &&
      (∑ k : Fin 5, prismFiveActiveNormalInt r k * prismFiveFacet0Int v0 k == 1911780) &&
      (∑ k : Fin 5, prismFiveActiveNormalInt ep k * prismFiveFacet0Int v0 k == 1911780) &&
      (∑ k : Fin 5, prismFiveActiveNormalInt en k * prismFiveFacet0Int v0 k == 1911780) &&
      (0 < w ep) && (0 < w en) &&
      ((List.finRange 11).all fun j ↦
        (0 ≤ w j) && (w j == 0 || j == ep || j == en ||
          (List.finRange 32).any fun s ↦
            (prismFiveTriSpec s).1 == r && (prismFiveTriSpec s).2.2.2.2.1 == j)) &&
      ((List.finRange 5).all fun k ↦
        b0 * prismFiveBaseNormalInt k + br * prismFiveActiveNormalInt r k +
          ∑ j : Fin 11, w j * prismFiveActiveNormalInt j k == 0) &&
      (prismFiveDet5Int M0 != 0) &&
      ((List.finRange 5).all fun i ↦ (List.finRange 5).all fun k ↦
        ∑ l : Fin 5, prismFiveAdj5Int M0 i l * M0 l k ==
          if i == k then prismFiveDet5Int M0 else 0)) = true := by decide

private lemma tri_certs_ok_list :
    (List.finRange 32).all (fun s ↦
      let t := prismFiveTriSpec s
      let r := t.1; let v1 := t.2.1; let v2 := t.2.2.1; let v3 := t.2.2.2.1
      let opp := t.2.2.2.2.1; let prev := t.2.2.2.2.2.1; let nxt := t.2.2.2.2.2.2
      let Ms : Fin 5 → Fin 5 → ℤ :=
        Fin.cons (fun _ ↦ 1) (Fin.cons prismFiveBaseNormalInt
          (Fin.cons (prismFiveActiveNormalInt r)
            (Fin.cons (prismFiveActiveNormalInt opp)
              (fun _ ↦ prismFiveActiveNormalInt prev))))
      (v1 == faceV0 r) &&
      (∑ k : Fin 5, prismFiveBaseNormalInt k * prismFiveFacet0Int v2 k == 1911780) &&
      (∑ k : Fin 5, prismFiveActiveNormalInt r k * prismFiveFacet0Int v2 k == 1911780) &&
      (∑ k : Fin 5, prismFiveBaseNormalInt k * prismFiveFacet0Int v3 k == 1911780) &&
      (∑ k : Fin 5, prismFiveActiveNormalInt r k * prismFiveFacet0Int v3 k == 1911780) &&
      (∑ k : Fin 5, prismFiveActiveNormalInt opp k * prismFiveFacet0Int v1 k < 1911780) &&
      (∑ k : Fin 5, prismFiveActiveNormalInt opp k * prismFiveFacet0Int v2 k == 1911780) &&
      (∑ k : Fin 5, prismFiveActiveNormalInt opp k * prismFiveFacet0Int v3 k == 1911780) &&
      (∑ k : Fin 5, prismFiveActiveNormalInt prev k * prismFiveFacet0Int v2 k == 1911780) &&
      (∑ k : Fin 5, prismFiveActiveNormalInt prev k * prismFiveFacet0Int v3 k < 1911780) &&
      (∑ k : Fin 5, prismFiveActiveNormalInt nxt k * prismFiveFacet0Int v2 k < 1911780) &&
      (∑ k : Fin 5, prismFiveActiveNormalInt nxt k * prismFiveFacet0Int v3 k == 1911780) &&
      (prev == facePrev r || (List.finRange 32).any fun s' ↦
        (prismFiveTriSpec s').1 == r && (prismFiveTriSpec s').2.2.2.2.1 == prev) &&
      (nxt == faceNext r || (List.finRange 32).any fun s' ↦
        (prismFiveTriSpec s').1 == r && (prismFiveTriSpec s').2.2.2.2.1 == nxt) &&
      (prismFiveDet5Int Ms != 0) &&
      ((List.finRange 5).all fun i ↦ (List.finRange 5).all fun k ↦
        ∑ l : Fin 5, prismFiveAdj5Int Ms i l * Ms l k ==
          if i == k then prismFiveDet5Int Ms else 0)) = true := by decide

private lemma face_exists_tri_cert :
    ∀ r : Fin 11, ∃ s : Fin 32, (prismFiveTriSpec s).1 = r := by decide

/-! ### 2. Simplicial fan decomposition of `prismFiveFacet0` -/

private lemma tri_edge_segment_lemma (s : Fin 32) {y' : Euclidean.zeroSumHyperplane 4}
    (hbase : ∑ k : Fin 5, prismFiveBaseNormal k * (y' : EuclideanSpace ℝ (Fin 5)) k = 5 / 4)
    (hr : ∑ k : Fin 5, prismFiveActiveNormal (prismFiveTriSpec s).1 k *
      (y' : EuclideanSpace ℝ (Fin 5)) k = 5 / 4)
    (hopp : ∑ k : Fin 5, prismFiveActiveNormal (prismFiveTriSpec s).2.2.2.2.1 k *
      (y' : EuclideanSpace ℝ (Fin 5)) k = 5 / 4)
    (hprev : ∑ k : Fin 5, prismFiveActiveNormal (prismFiveTriSpec s).2.2.2.2.2.1 k *
      (y' : EuclideanSpace ℝ (Fin 5)) k ≤ 5 / 4)
    (hnxt : ∑ k : Fin 5, prismFiveActiveNormal (prismFiveTriSpec s).2.2.2.2.2.2 k *
      (y' : EuclideanSpace ℝ (Fin 5)) k ≤ 5 / 4) :
    y' ∈ segment ℝ (prismFiveFacet0Vert (prismFiveTriSpec s).2.2.1)
      (prismFiveFacet0Vert (prismFiveTriSpec s).2.2.2.1) := by
  have hc := tri_certs_ok_list
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true, bne_iff_ne] at hc
  rcases hc s with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hbv2⟩, hrv2⟩, hbv3⟩, hrv3⟩, _⟩, hoppv2⟩, hoppv3⟩,
    hprevv2⟩, hprevv3⟩, hnxtv2⟩, hnxtv3⟩, _⟩, _⟩, hdet⟩, hmul⟩
  let t := prismFiveTriSpec s
  let v2 := prismFiveFacet0Vert t.2.2.1
  let v3 := prismFiveFacet0Vert t.2.2.2.1
  let r := t.1; let opp := t.2.2.2.2.1; let prev := t.2.2.2.2.2.1; let nxt := t.2.2.2.2.2.2
  have hscale : (prismFiveScale : ℝ) = 1529424 := by rw [prismFiveScale_def]; norm_num
  have dotEq (f : Fin 11) (v : Fin 18) (val : ℤ)
      (h : ∑ k : Fin 5, prismFiveActiveNormalInt f k * prismFiveFacet0Int v k = val) :
      ∑ k : Fin 5, prismFiveActiveNormal f k *
        (prismFiveFacet0Vert v : EuclideanSpace ℝ (Fin 5)) k = (val : ℝ) / 1529424 := by
    simp_rw [prismFiveActiveNormal_def]
    rw [prismFiveScaleDotEq _ _ (coe_prismFiveFacet0Vert_eq_div v), h, hscale]
  have baseEq (v : Fin 18) (h : ∑ k : Fin 5, prismFiveBaseNormalInt k * prismFiveFacet0Int v k =
      1911780) : ∑ k : Fin 5, prismFiveBaseNormal k *
        (prismFiveFacet0Vert v : EuclideanSpace ℝ (Fin 5)) k = 5 / 4 := by
    simp_rw [← coe_prismFiveBaseNormalInt]
    rw [prismFiveScaleDotEq _ _ (coe_prismFiveFacet0Vert_eq_div v), h, hscale]; norm_num
  have h_prev_v2 : ∑ k : Fin 5, prismFiveActiveNormal prev k *
      (v2 : EuclideanSpace ℝ (Fin 5)) k = 5 / 4 := by
    rw [dotEq prev t.2.2.1 1911780 hprevv2]; norm_num
  have h_prev_v3 : ∑ k : Fin 5, prismFiveActiveNormal prev k *
      (v3 : EuclideanSpace ℝ (Fin 5)) k < 5 / 4 := by
    simp_rw [prismFiveActiveNormal_def]
    rw [prismFiveScaleDotEq _ _ (coe_prismFiveFacet0Vert_eq_div t.2.2.2.1), hscale]
    have : ((∑ k : Fin 5, prismFiveActiveNormalInt prev k *
        prismFiveFacet0Int t.2.2.2.1 k : ℤ) : ℝ) < 1911780 := by exact_mod_cast hprevv3
    linarith
  have h_nxt_v2 : ∑ k : Fin 5, prismFiveActiveNormal nxt k *
      (v2 : EuclideanSpace ℝ (Fin 5)) k < 5 / 4 := by
    simp_rw [prismFiveActiveNormal_def]
    rw [prismFiveScaleDotEq _ _ (coe_prismFiveFacet0Vert_eq_div t.2.2.1), hscale]
    have : ((∑ k : Fin 5, prismFiveActiveNormalInt nxt k *
        prismFiveFacet0Int t.2.2.1 k : ℤ) : ℝ) < 1911780 := by exact_mod_cast hnxtv2
    linarith
  have h_nxt_v3 : ∑ k : Fin 5, prismFiveActiveNormal nxt k *
      (v3 : EuclideanSpace ℝ (Fin 5)) k = 5 / 4 := by
    rw [dotEq nxt t.2.2.2.1 1911780 hnxtv3]; norm_num
  let l : ℝ := (5 / 4 - ∑ k : Fin 5, prismFiveActiveNormal prev k *
      (y' : EuclideanSpace ℝ (Fin 5)) k) /
    (5 / 4 - ∑ k : Fin 5, prismFiveActiveNormal prev k * (v3 : EuclideanSpace ℝ (Fin 5)) k)
  let w' : Euclidean.zeroSumHyperplane 4 := (1 - l) • v2 + l • v3
  have hw'_eq : y' = w' := by
    let Ms : Fin 5 → Fin 5 → ℤ :=
      Fin.cons (fun _ ↦ 1) (Fin.cons prismFiveBaseNormalInt
        (Fin.cons (prismFiveActiveNormalInt r)
          (Fin.cons (prismFiveActiveNormalInt opp)
            (fun _ ↦ prismFiveActiveNormalInt prev))))
    have hsys : ∀ i : Fin 5, ∑ k : Fin 5, (Ms i k : ℝ) *
        ((y' : EuclideanSpace ℝ (Fin 5)) k - (w' : EuclideanSpace ℝ (Fin 5)) k) = 0 := by
      refine Fin.cases (by simp [Ms, Finset.sum_sub_distrib, Euclidean.sum_coe_zeroSumHyperplane])
        (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun _ ↦ ?_))))
      · simp_rw [Ms, w', v2, v3, Fin.cons_succ, Fin.cons_zero, coe_prismFiveBaseNormalInt, mul_sub,
          Finset.sum_sub_distrib, prismFiveLinDotComb, baseEq t.2.2.1 hbv2,
          baseEq t.2.2.2.1 hbv3, hbase]; ring
      · simp_rw [Ms, w', v2, v3, r, Fin.cons_succ, Fin.cons_zero, ← prismFiveActiveNormal_def,
          mul_sub, Finset.sum_sub_distrib, prismFiveLinDotComb,
          dotEq t.1 t.2.2.1 1911780 hrv2, dotEq t.1 t.2.2.2.1 1911780 hrv3, t, hr]; ring
      · simp_rw [Ms, w', v2, v3, opp, Fin.cons_succ, Fin.cons_zero, ← prismFiveActiveNormal_def,
          mul_sub, Finset.sum_sub_distrib, prismFiveLinDotComb,
          dotEq t.2.2.2.2.1 t.2.2.1 1911780 hoppv2,
          dotEq t.2.2.2.2.1 t.2.2.2.1 1911780 hoppv3, t, hopp]; ring
      · simp_rw [Ms, w', Fin.cons_succ, ← prismFiveActiveNormal_def, mul_sub,
          Finset.sum_sub_distrib, prismFiveLinDotComb, h_prev_v2]
        have hd_ne : 5 / 4 - ∑ k : Fin 5, prismFiveActiveNormal prev k *
            (v3 : EuclideanSpace ℝ (Fin 5)) k ≠ 0 := sub_ne_zero.2 h_prev_v3.ne'
        have hl_mul : l * (5 / 4 - ∑ k : Fin 5, prismFiveActiveNormal prev k *
            (v3 : EuclideanSpace ℝ (Fin 5)) k) =
            5 / 4 - ∑ k : Fin 5, prismFiveActiveNormal prev k *
              (y' : EuclideanSpace ℝ (Fin 5)) k := div_mul_cancel₀ _ hd_ne
        linarith [hl_mul]
    ext k; exact sub_eq_zero.1 (prismFiveEqZeroOfInvertible hdet hmul hsys k)
  have hl0 : 0 ≤ l := div_nonneg (sub_nonneg.2 hprev) (sub_pos.2 h_prev_v3).le
  have hnxt_w' : ∑ k : Fin 5, prismFiveActiveNormal nxt k * (y' : EuclideanSpace ℝ (Fin 5)) k =
      5 / 4 - (1 - l) * (5 / 4 - ∑ k : Fin 5, prismFiveActiveNormal nxt k *
        (v2 : EuclideanSpace ℝ (Fin 5)) k) := by
    rw [hw'_eq, prismFiveLinDotComb, h_nxt_v3]; ring
  have hl1 : l ≤ 1 := by
    have h1l : 0 ≤ (1 - l) * (5 / 4 - ∑ k : Fin 5, prismFiveActiveNormal nxt k *
        (v2 : EuclideanSpace ℝ (Fin 5)) k) := by linarith
    have := nonneg_of_mul_nonneg_left h1l (sub_pos.2 h_nxt_v2)
    linarith
  exact ⟨1 - l, l, sub_nonneg.2 hl1, hl0, by ring, hw'_eq.symm⟩

private lemma mem_facet0Simplex_of_activeFace {r : Fin 11} {y : Euclidean.zeroSumHyperplane 4}
    (hy : y ∈ prismFiveActiveFace r) :
    ∃ s : Fin 32, (prismFiveTriSpec s).1 = r ∧ y ∈ prismFiveFacet0Simplex s := by
  have hc := face_certs_ok_list
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true, bne_iff_ne] at hc
  rcases hc r with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hbv0, hrv0⟩, hepv0⟩, henv0⟩, hwp⟩, hwn⟩, hwj⟩, hrel⟩, hdet0⟩, hmul0⟩
  have hscale : (prismFiveScale : ℝ) = 1529424 := by rw [prismFiveScale_def]; norm_num
  let v0 := prismFiveFacet0Vert (faceV0 r)
  have hbv0R : ∑ k : Fin 5, prismFiveBaseNormal k * (v0 : EuclideanSpace ℝ (Fin 5)) k = 5 / 4 := by
    simp_rw [← coe_prismFiveBaseNormalInt]
    rw [prismFiveScaleDotEq _ _ (coe_prismFiveFacet0Vert_eq_div (faceV0 r)), hbv0, hscale]; norm_num
  have hactv0R (f : Fin 11) (hf : ∑ k : Fin 5, prismFiveActiveNormalInt f k *
      prismFiveFacet0Int (faceV0 r) k = 1911780) :
      ∑ k : Fin 5, prismFiveActiveNormal f k * (v0 : EuclideanSpace ℝ (Fin 5)) k = 5 / 4 := by
    simp_rw [prismFiveActiveNormal_def]
    rw [prismFiveScaleDotEq _ _ (coe_prismFiveFacet0Vert_eq_div (faceV0 r)), hf, hscale]; norm_num
  have hrv0R := hactv0R r hrv0
  have hepv0R := hactv0R (facePrev r) hepv0
  have henv0R := hactv0R (faceNext r) henv0
  by_cases hyv0 : y = v0
  · obtain ⟨s0, hs0⟩ := face_exists_tri_cert r
    have ht := tri_certs_ok_list
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
      beq_iff_eq] at ht
    have hv1 : (prismFiveTriSpec s0).2.1 = faceV0 r := by
      have h0 := (ht s0).1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
      rwa [hs0] at h0
    refine ⟨s0, hs0, ?_⟩
    rw [hyv0, prismFiveFacet0Simplex_def, hv1]
    exact subset_convexHull ℝ _ (by simp [v0])
  · let opps := Finset.univ.filter fun s : Fin 32 ↦ (prismFiveTriSpec s).1 = r
    have hopps_ne : opps.Nonempty := let ⟨s0, hs0⟩ := face_exists_tri_cert r
      ⟨s0, Finset.mem_filter.2 ⟨Finset.mem_univ s0, hs0⟩⟩
    have htri_lt : ∀ s ∈ opps, ∑ k : Fin 5, prismFiveActiveNormal (prismFiveTriSpec s).2.2.2.2.1 k *
        (v0 : EuclideanSpace ℝ (Fin 5)) k < 5 / 4 := fun s hs ↦ by
      have hsr := (Finset.mem_filter.1 hs).2
      have ht := tri_certs_ok_list
      simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq] at ht
      have hv1 := ht s
      have hv1' : (prismFiveTriSpec s).2.1 = faceV0 r := by
        rw [← hsr]; exact hv1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
      have hltZ := hv1.1.1.1.1.1.1.1.1.1.1.2
      simp_rw [prismFiveActiveNormal_def]
      dsimp only [v0]
      rw [← hv1', prismFiveScaleDotEq _ _ (coe_prismFiveFacet0Vert_eq_div (prismFiveTriSpec s).2.1),
        hscale]
      have : ((∑ k : Fin 5, prismFiveActiveNormalInt (prismFiveTriSpec s).2.2.2.2.1 k *
          prismFiveFacet0Int (prismFiveTriSpec s).2.1 k : ℤ) : ℝ) < 1911780 := by
        exact_mod_cast hltZ
      linarith
    let ratio (s : Fin 32) : ℝ :=
      (∑ k : Fin 5, prismFiveActiveNormal (prismFiveTriSpec s).2.2.2.2.1 k *
        ((y : EuclideanSpace ℝ (Fin 5)) k - (v0 : EuclideanSpace ℝ (Fin 5)) k)) /
      (5 / 4 - ∑ k : Fin 5, prismFiveActiveNormal (prismFiveTriSpec s).2.2.2.2.1 k *
        (v0 : EuclideanSpace ℝ (Fin 5)) k)
    obtain ⟨s, hs_mem, hs_max⟩ := Finset.exists_max_image opps ratio hopps_ne
    have hsr : (prismFiveTriSpec s).1 = r := (Finset.mem_filter.1 hs_mem).2
    have h_pos : 0 < ratio s := by
      by_contra! hle
      have hopp_le : ∀ s' ∈ opps, ∑ k : Fin 5, prismFiveActiveNormal
          (prismFiveTriSpec s').2.2.2.2.1 k *
          ((y : EuclideanSpace ℝ (Fin 5)) k - (v0 : EuclideanSpace ℝ (Fin 5)) k) ≤ 0 :=
        fun s' hs' ↦ by
          have hr_le : ratio s' ≤ 0 := (hs_max s' hs').trans hle
          have hden : 0 < 5 / 4 - ∑ k : Fin 5, prismFiveActiveNormal
              (prismFiveTriSpec s').2.2.2.2.1 k * (v0 : EuclideanSpace ℝ (Fin 5)) k :=
            sub_pos.2 (htri_lt s' hs')
          exact (div_nonpos_iff.1 hr_le).elim (fun h ↦ absurd hden h.2.not_gt) (fun h ↦ h.1)
      have hy_facet := (mem_prismFiveActiveFace_iff.1 hy).1
      have hy_base := (mem_prismFiveFacet0_iff.1 hy_facet).2
      have hy_act := (mem_prismFiveActiveFace_iff.1 hy).2
      have hep_le : ∑ k : Fin 5, prismFiveActiveNormal (facePrev r) k *
          ((y : EuclideanSpace ℝ (Fin 5)) k - (v0 : EuclideanSpace ℝ (Fin 5)) k) ≤ 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hepv0R]
        linarith [active_le_of_mem_facet0 hy_facet (facePrev r)]
      have hen_le : ∑ k : Fin 5, prismFiveActiveNormal (faceNext r) k *
          ((y : EuclideanSpace ℝ (Fin 5)) k - (v0 : EuclideanSpace ℝ (Fin 5)) k) ≤ 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, henv0R]
        linarith [active_le_of_mem_facet0 hy_facet (faceNext r)]
      let w := (facePosCoeff r).2.2
      have h_all_le : ∀ j : Fin 11, (w j : ℝ) * ∑ k : Fin 5, prismFiveActiveNormal j k *
          ((y : EuclideanSpace ℝ (Fin 5)) k - (v0 : EuclideanSpace ℝ (Fin 5)) k) ≤ 0 := by
        intro j
        dsimp only [w]
        rcases hwj j with ⟨hwj0, hwj_or⟩
        rcases hwj_or with ((hj0 | hje) | hjx) | ⟨s', -, hs'r, hs'o⟩
        · simp [hj0]
        · subst hje; exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hwj0) hep_le
        · subst hjx; exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hwj0) hen_le
        · rw [← hs'o] at hwj0 ⊢
          exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hwj0)
            (hopp_le s' (Finset.mem_filter.2 ⟨Finset.mem_univ s', hs'r⟩))
      have h_sum_zero : ∑ j : Fin 11, (w j : ℝ) * ∑ k : Fin 5, prismFiveActiveNormal j k *
          ((y : EuclideanSpace ℝ (Fin 5)) k - (v0 : EuclideanSpace ℝ (Fin 5)) k) = 0 := by
        have hsum_d : ∑ k : Fin 5, ((y : EuclideanSpace ℝ (Fin 5)) k -
            (v0 : EuclideanSpace ℝ (Fin 5)) k) = 0 := by
          rw [Finset.sum_sub_distrib, Euclidean.sum_coe_zeroSumHyperplane y,
            Euclidean.sum_coe_zeroSumHyperplane v0, sub_zero]
        have hb0 : ∑ k : Fin 5, prismFiveBaseNormal k * ((y : EuclideanSpace ℝ (Fin 5)) k -
            (v0 : EuclideanSpace ℝ (Fin 5)) k) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, hy_base, hbv0R, sub_self]
        have hr0 : ∑ k : Fin 5, prismFiveActiveNormal r k * ((y : EuclideanSpace ℝ (Fin 5)) k -
            (v0 : EuclideanSpace ℝ (Fin 5)) k) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, hy_act, hrv0R, sub_self]
        have hswap : ∑ j : Fin 11, (w j : ℝ) * ∑ k : Fin 5, prismFiveActiveNormal j k *
            ((y : EuclideanSpace ℝ (Fin 5)) k - (v0 : EuclideanSpace ℝ (Fin 5)) k) =
            ∑ k : Fin 5, (∑ j : Fin 11, (w j : ℝ) * prismFiveActiveNormal j k) *
              ((y : EuclideanSpace ℝ (Fin 5)) k - (v0 : EuclideanSpace ℝ (Fin 5)) k) := by
          simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_mul]
        rw [hswap]
        have hk : ∀ k : Fin 5, ∑ j : Fin 11, (w j : ℝ) * prismFiveActiveNormal j k =
            -((facePosCoeff r).1 : ℝ) * prismFiveBaseNormal k -
              ((facePosCoeff r).2.1 : ℝ) * prismFiveActiveNormal r k := fun k ↦ by
          have hkR : ((facePosCoeff r).1 : ℝ) * prismFiveBaseNormal k +
              ((facePosCoeff r).2.1 : ℝ) * prismFiveActiveNormal r k +
              ∑ j : Fin 11, (w j : ℝ) * prismFiveActiveNormal j k = 0 := by
            simpa [coe_prismFiveBaseNormalInt, prismFiveActiveNormal_def] using
              congrArg (Int.cast : ℤ → ℝ) (hrel k)
          linarith
        simp_rw [hk, sub_mul, neg_mul, mul_assoc, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
          ← Finset.mul_sum, hb0, hr0]; ring
      have hep0 : ∑ k : Fin 5, prismFiveActiveNormal (facePrev r) k *
          ((y : EuclideanSpace ℝ (Fin 5)) k - (v0 : EuclideanSpace ℝ (Fin 5)) k) = 0 := by
        have hmem := (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦ h_all_le j).1 h_sum_zero
          (facePrev r) (Finset.mem_univ _)
        exact (mul_eq_zero.1 hmem).resolve_left (by exact_mod_cast hwp.ne')
      have hen0 : ∑ k : Fin 5, prismFiveActiveNormal (faceNext r) k *
          ((y : EuclideanSpace ℝ (Fin 5)) k - (v0 : EuclideanSpace ℝ (Fin 5)) k) = 0 := by
        have hmem := (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦ h_all_le j).1 h_sum_zero
          (faceNext r) (Finset.mem_univ _)
        exact (mul_eq_zero.1 hmem).resolve_left (by exact_mod_cast hwn.ne')
      let M0 : Fin 5 → Fin 5 → ℤ :=
        Fin.cons (fun _ ↦ 1) (Fin.cons prismFiveBaseNormalInt
          (Fin.cons (prismFiveActiveNormalInt r)
            (Fin.cons (prismFiveActiveNormalInt (facePrev r))
              (fun _ ↦ prismFiveActiveNormalInt (faceNext r)))))
      have hsys : ∀ i : Fin 5, ∑ k : Fin 5, (M0 i k : ℝ) *
          ((y : EuclideanSpace ℝ (Fin 5)) k - (v0 : EuclideanSpace ℝ (Fin 5)) k) = 0 := by
        refine Fin.cases (by simp [M0, Finset.sum_sub_distrib, Euclidean.sum_coe_zeroSumHyperplane])
          (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun _ ↦ ?_))))
        · simp_rw [M0, Fin.cons_succ, Fin.cons_zero, coe_prismFiveBaseNormalInt, mul_sub,
            Finset.sum_sub_distrib, hy_base, hbv0R, sub_self]
        · simp_rw [M0, Fin.cons_succ, Fin.cons_zero, ← prismFiveActiveNormal_def, mul_sub,
            Finset.sum_sub_distrib, hy_act, hrv0R, sub_self]
        · simp_rw [M0, Fin.cons_succ, Fin.cons_zero, ← prismFiveActiveNormal_def]; exact hep0
        · simp_rw [M0, Fin.cons_succ, ← prismFiveActiveNormal_def]; exact hen0
      exact hyv0 (Subtype.ext (by
        ext k
        exact sub_eq_zero.1 (prismFiveEqZeroOfInvertible hdet0 hmul0 hsys k)))
    have hy_facet := (mem_prismFiveActiveFace_iff.1 hy).1
    have hy_base := (mem_prismFiveFacet0_iff.1 hy_facet).2
    have hy_act := (mem_prismFiveActiveFace_iff.1 hy).2
    let tmax : ℝ := ratio s
    have ht_le_one : tmax ≤ 1 := by
      have hden : 0 < 5 / 4 - ∑ k : Fin 5, prismFiveActiveNormal
          (prismFiveTriSpec s).2.2.2.2.1 k * (v0 : EuclideanSpace ℝ (Fin 5)) k :=
        sub_pos.2 (htri_lt s hs_mem)
      rw [show tmax = ratio s from rfl, div_le_one hden]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith [active_le_of_mem_facet0 hy_facet (prismFiveTriSpec s).2.2.2.2.1]
    let y' : Euclidean.zeroSumHyperplane 4 := v0 + tmax⁻¹ • (y - v0)
    have hy'_dot (f : Fin 11) : ∑ k : Fin 5, prismFiveActiveNormal f k *
        (y' : EuclideanSpace ℝ (Fin 5)) k =
        ∑ k : Fin 5, prismFiveActiveNormal f k * (v0 : EuclideanSpace ℝ (Fin 5)) k +
        tmax⁻¹ * ∑ k : Fin 5, prismFiveActiveNormal f k *
          ((y : EuclideanSpace ℝ (Fin 5)) k - (v0 : EuclideanSpace ℝ (Fin 5)) k) := by
      simp_rw [y', Submodule.coe_add, SetLike.val_smul, Submodule.coe_sub, PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        mul_left_comm _ tmax⁻¹, ← Finset.mul_sum]
    have hbase' :
        ∑ k : Fin 5, prismFiveBaseNormal k * (y' : EuclideanSpace ℝ (Fin 5)) k = 5 / 4 := by
      have hlin := prismFiveLinDotComb prismFiveBaseNormal 1 tmax⁻¹ v0 (y - v0)
      have hsub : ∑ k : Fin 5, prismFiveBaseNormal k * ((y - v0 : Euclidean.zeroSumHyperplane 4) :
          EuclideanSpace ℝ (Fin 5)) k = 0 := by
        simp_rw [Submodule.coe_sub, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib, hy_base,
          hbv0R, sub_self]
      have hy'eq : y' = (1 : ℝ) • v0 + tmax⁻¹ • (y - v0) := by simp [y']
      rw [hy'eq, hlin, hbv0R, hsub]; ring
    have hr' :
        ∑ k : Fin 5, prismFiveActiveNormal r k * (y' : EuclideanSpace ℝ (Fin 5)) k = 5 / 4 := by
      rw [hy'_dot, hrv0R]
      simp_rw [mul_sub, Finset.sum_sub_distrib, hy_act, hrv0R, sub_self]; ring
    have hopp' : ∑ k : Fin 5, prismFiveActiveNormal (prismFiveTriSpec s).2.2.2.2.1 k *
        (y' : EuclideanSpace ℝ (Fin 5)) k = 5 / 4 := by
      rw [hy'_dot]
      have hne : 5 / 4 - ∑ k : Fin 5, prismFiveActiveNormal (prismFiveTriSpec s).2.2.2.2.1 k *
          (v0 : EuclideanSpace ℝ (Fin 5)) k ≠ 0 := (sub_pos.2 (htri_lt s hs_mem)).ne'
      have hnum : ∑ k : Fin 5, prismFiveActiveNormal (prismFiveTriSpec s).2.2.2.2.1 k *
            ((y : EuclideanSpace ℝ (Fin 5)) k - (v0 : EuclideanSpace ℝ (Fin 5)) k) =
          tmax * (5 / 4 - ∑ k : Fin 5, prismFiveActiveNormal
            (prismFiveTriSpec s).2.2.2.2.1 k * (v0 : EuclideanSpace ℝ (Fin 5)) k) :=
        (div_eq_iff hne).1 (rfl : ratio s = tmax)
      rw [hnum, ← mul_assoc, inv_mul_cancel₀ h_pos.ne', one_mul]; ring
    have hopps'_le : ∀ s' ∈ opps, ∑ k : Fin 5, prismFiveActiveNormal
        (prismFiveTriSpec s').2.2.2.2.1 k * (y' : EuclideanSpace ℝ (Fin 5)) k ≤ 5 / 4 :=
      fun s' hs' ↦ by
        rw [hy'_dot]
        have hden : 0 < 5 / 4 - ∑ k : Fin 5, prismFiveActiveNormal
            (prismFiveTriSpec s').2.2.2.2.1 k * (v0 : EuclideanSpace ℝ (Fin 5)) k :=
          sub_pos.2 (htri_lt s' hs')
        have hnum : ∑ k : Fin 5, prismFiveActiveNormal (prismFiveTriSpec s').2.2.2.2.1 k *
            ((y : EuclideanSpace ℝ (Fin 5)) k - (v0 : EuclideanSpace ℝ (Fin 5)) k) ≤
            tmax * (5 / 4 - ∑ k : Fin 5, prismFiveActiveNormal
              (prismFiveTriSpec s').2.2.2.2.1 k * (v0 : EuclideanSpace ℝ (Fin 5)) k) :=
          (div_le_iff₀ hden).1 (hs_max s' hs')
        have hinv := mul_le_mul_of_nonneg_left hnum (inv_nonneg.2 h_pos.le)
        rw [← mul_assoc, inv_mul_cancel₀ h_pos.ne', one_mul] at hinv
        linarith
    have ht_all := tri_certs_ok_list
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
      Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at ht_all
    have hv1_eq : (prismFiveTriSpec s).2.1 = faceV0 r := by
      have h0 := (ht_all s).1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
      rwa [hsr] at h0
    have hprev_or := (ht_all s).1.1.1.2
    have hnxt_or := (ht_all s).1.1.2
    have hprev' : ∑ k : Fin 5, prismFiveActiveNormal (prismFiveTriSpec s).2.2.2.2.2.1 k *
        (y' : EuclideanSpace ℝ (Fin 5)) k ≤ 5 / 4 := by
      rcases hprev_or with hp | ⟨s', -, hs'r, hs'o⟩
      · rw [hp, hsr, hy'_dot, hepv0R]
        have hle0 : ∑ k : Fin 5, prismFiveActiveNormal (facePrev r) k *
            ((y : EuclideanSpace ℝ (Fin 5)) k - (v0 : EuclideanSpace ℝ (Fin 5)) k) ≤ 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, hepv0R]
          linarith [active_le_of_mem_facet0 hy_facet (facePrev r)]
        linarith [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 h_pos.le) hle0]
      · rw [← hs'o]
        exact hopps'_le s' (Finset.mem_filter.2 ⟨Finset.mem_univ s', hs'r.trans hsr⟩)
    have hnxt' : ∑ k : Fin 5, prismFiveActiveNormal (prismFiveTriSpec s).2.2.2.2.2.2 k *
        (y' : EuclideanSpace ℝ (Fin 5)) k ≤ 5 / 4 := by
      rcases hnxt_or with hn | ⟨s', -, hs'r, hs'o⟩
      · rw [hn, hsr, hy'_dot, henv0R]
        have hle0 : ∑ k : Fin 5, prismFiveActiveNormal (faceNext r) k *
            ((y : EuclideanSpace ℝ (Fin 5)) k - (v0 : EuclideanSpace ℝ (Fin 5)) k) ≤ 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, henv0R]
          linarith [active_le_of_mem_facet0 hy_facet (faceNext r)]
        linarith [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 h_pos.le) hle0]
      · rw [← hs'o]
        exact hopps'_le s' (Finset.mem_filter.2 ⟨Finset.mem_univ s', hs'r.trans hsr⟩)
    have hy'_seg := tri_edge_segment_lemma s hbase' (hsr ▸ hr') hopp' hprev' hnxt'
    have hy_conv : y = (1 - tmax) • v0 + tmax • y' := by
      dsimp only [y']; rw [smul_add, smul_smul, mul_inv_cancel₀ h_pos.ne', one_smul]; module
    have hseg_sub : segment ℝ (prismFiveFacet0Vert (prismFiveTriSpec s).2.2.1)
        (prismFiveFacet0Vert (prismFiveTriSpec s).2.2.2.1) ⊆ prismFiveFacet0Simplex s := by
      rw [segment_eq_image', prismFiveFacet0Simplex_def]
      refine Set.image_subset_iff.2 fun t ht ↦ ?_
      have hv2 : prismFiveFacet0Vert (prismFiveTriSpec s).2.2.1 ∈
          convexHull ℝ ({prismFiveFoot, prismFiveFacet0Vert (prismFiveTriSpec s).2.1,
            prismFiveFacet0Vert (prismFiveTriSpec s).2.2.1,
            prismFiveFacet0Vert (prismFiveTriSpec s).2.2.2.1} :
            Set (Euclidean.zeroSumHyperplane 4)) := subset_convexHull ℝ _ (by simp)
      have hv3 : prismFiveFacet0Vert (prismFiveTriSpec s).2.2.2.1 ∈
          convexHull ℝ ({prismFiveFoot, prismFiveFacet0Vert (prismFiveTriSpec s).2.1,
            prismFiveFacet0Vert (prismFiveTriSpec s).2.2.1,
            prismFiveFacet0Vert (prismFiveTriSpec s).2.2.2.1} :
            Set (Euclidean.zeroSumHyperplane 4)) := subset_convexHull ℝ _ (by simp)
      exact (convex_convexHull ℝ _).segment_subset hv2 hv3
        ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, by ring, by module⟩
    refine ⟨s, hsr, ?_⟩
    have hv0_mem : v0 ∈ prismFiveFacet0Simplex s := by
      rw [prismFiveFacet0Simplex_def, hv1_eq]; exact subset_convexHull ℝ _ (by simp [v0])
    have hy'_hull : y' ∈ prismFiveFacet0Simplex s := hseg_sub hy'_seg
    rw [prismFiveFacet0Simplex_def] at hv0_mem hy'_hull ⊢
    rw [hy_conv]
    exact (convex_convexHull ℝ _).segment_subset hv0_mem hy'_hull
      ⟨1 - tmax, tmax, sub_nonneg.2 ht_le_one, h_pos.le, by ring, rfl⟩

/-- `prismFiveFacet0` equals the union of the 32 fan 3-simplices `prismFiveFacet0Simplex s`. -/
theorem prismFiveFacet0_eq_iUnion_simplices :
    prismFiveFacet0 = ⋃ s : Fin 32, prismFiveFacet0Simplex s := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun s ↦ ?_)
  · intro z hz
    by_cases hzc : z = prismFiveFoot
    · rw [hzc]; refine Set.mem_iUnion.2 ⟨0, ?_⟩
      rw [prismFiveFacet0Simplex_def]; exact subset_convexHull ℝ _ (by simp)
    · have hlt := prismFiveFoot_mem_facet0.2
      have h_pos : ∃ r : Fin 11, 0 < ∑ k : Fin 5, prismFiveActiveNormal r k *
          ((z : EuclideanSpace ℝ (Fin 5)) k -
            (prismFiveFoot : EuclideanSpace ℝ (Fin 5)) k) := by
        by_contra! hle
        have hbase_d : ∑ k : Fin 5, prismFiveBaseNormal k *
            ((z : EuclideanSpace ℝ (Fin 5)) k -
              (prismFiveFoot : EuclideanSpace ℝ (Fin 5)) k) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, (mem_prismFiveFacet0_iff.1 hz).2,
            (mem_prismFiveFacet0_iff.1 prismFiveFoot_mem_facet0.1).2, sub_self]
        have hsum_d : ∑ k : Fin 5, ((z : EuclideanSpace ℝ (Fin 5)) k -
            (prismFiveFoot : EuclideanSpace ℝ (Fin 5)) k) = 0 := by
          rw [Finset.sum_sub_distrib, Euclidean.sum_coe_zeroSumHyperplane z,
            Euclidean.sum_coe_zeroSumHyperplane prismFiveFoot, sub_zero]
        have h_swap : ∑ r : Fin 11, (f0PosRelW r : ℝ) * ∑ k : Fin 5, prismFiveActiveNormal r k *
            ((z : EuclideanSpace ℝ (Fin 5)) k -
              (prismFiveFoot : EuclideanSpace ℝ (Fin 5)) k) =
            344 * ∑ k : Fin 5, prismFiveBaseNormal k * ((z : EuclideanSpace ℝ (Fin 5)) k -
              (prismFiveFoot : EuclideanSpace ℝ (Fin 5)) k) := by
          have hs1 : ∑ r : Fin 11, (f0PosRelW r : ℝ) * ∑ k : Fin 5, prismFiveActiveNormal r k *
              ((z : EuclideanSpace ℝ (Fin 5)) k -
                (prismFiveFoot : EuclideanSpace ℝ (Fin 5)) k) =
              ∑ k : Fin 5, (∑ r : Fin 11, (f0PosRelW r : ℝ) * prismFiveActiveNormal r k) *
                ((z : EuclideanSpace ℝ (Fin 5)) k -
                  (prismFiveFoot : EuclideanSpace ℝ (Fin 5)) k) := by
            simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_mul]
          rw [hs1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hkR : -344 * prismFiveBaseNormal k +
              ∑ r : Fin 11, (f0PosRelW r : ℝ) * prismFiveActiveNormal r k = 0 := by
            simpa [coe_prismFiveBaseNormalInt, prismFiveActiveNormal_def] using
              congrArg (Int.cast : ℤ → ℝ) (f0_pos_rel_cert.2 k)
          have hsum_k : ∑ r : Fin 11, (f0PosRelW r : ℝ) * prismFiveActiveNormal r k =
              344 * prismFiveBaseNormal k := by linarith
          rw [hsum_k, mul_assoc]
        rw [hbase_d, mul_zero] at h_swap
        have h_terms : ∀ r : Fin 11, (f0PosRelW r : ℝ) * ∑ k : Fin 5, prismFiveActiveNormal r k *
            ((z : EuclideanSpace ℝ (Fin 5)) k -
              (prismFiveFoot : EuclideanSpace ℝ (Fin 5)) k) ≤ 0 := fun r ↦
          mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast (f0_pos_rel_cert.1 r).le) (hle r)
        have h_eq0 (r : Fin 11) : ∑ k : Fin 5, prismFiveActiveNormal r k *
            ((z : EuclideanSpace ℝ (Fin 5)) k -
              (prismFiveFoot : EuclideanSpace ℝ (Fin 5)) k) = 0 :=
          (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦ h_terms j).1
            h_swap r (Finset.mem_univ r))).resolve_left
            (by exact_mod_cast (f0_pos_rel_cert.1 r).ne')
        let M : Fin 5 → Fin 5 → ℤ :=
          Fin.cons (fun _ ↦ 1) (Fin.cons prismFiveBaseNormalInt
            (fun j ↦ prismFiveActiveNormalInt ⟨j.val, by omega⟩))
        have hsys : ∀ l : Fin 5, ∑ k : Fin 5, (M l k : ℝ) *
            ((z : EuclideanSpace ℝ (Fin 5)) k -
              (prismFiveFoot : EuclideanSpace ℝ (Fin 5)) k) = 0 :=
          Fin.cases (by simp [M, hsum_d])
            (Fin.cases (by simpa [M, coe_prismFiveBaseNormalInt] using hbase_d)
              (fun j ↦ by simpa [M, ← prismFiveActiveNormal_def] using h_eq0 ⟨j.val, by omega⟩))
        exact hzc (Subtype.ext (by
          ext k
          exact sub_eq_zero.1
            (prismFiveEqZeroOfInvertible f0_invertible_cert.1 f0_invertible_cert.2 hsys k)))
      let ratio (r : Fin 11) : ℝ :=
        (∑ k : Fin 5, prismFiveActiveNormal r k * ((z : EuclideanSpace ℝ (Fin 5)) k -
          (prismFiveFoot : EuclideanSpace ℝ (Fin 5)) k)) /
        (5 / 4 - ∑ k : Fin 5, prismFiveActiveNormal r k *
          (prismFiveFoot : EuclideanSpace ℝ (Fin 5)) k)
      obtain ⟨r, -, hr_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 11)) ratio
        Finset.univ_nonempty
      have hr_pos : 0 < ratio r := by
        obtain ⟨r₀, hr₀⟩ := h_pos
        exact lt_of_lt_of_le (div_pos hr₀ (sub_pos.2 (hlt r₀))) (hr_max r₀ (Finset.mem_univ _))
      have hr_le_one : ratio r ≤ 1 := by
        rw [div_le_one (sub_pos.2 (hlt r))]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        linarith [active_le_of_mem_facet0 hz r]
      let t : ℝ := ratio r
      let y : Euclidean.zeroSumHyperplane 4 := prismFiveFoot + t⁻¹ • (z - prismFiveFoot)
      have hy_dot (j : Fin 11) : ∑ k : Fin 5, prismFiveActiveNormal j k *
          (y : EuclideanSpace ℝ (Fin 5)) k =
          ∑ k : Fin 5, prismFiveActiveNormal j k *
            (prismFiveFoot : EuclideanSpace ℝ (Fin 5)) k +
          t⁻¹ * ∑ k : Fin 5, prismFiveActiveNormal j k *
            ((z : EuclideanSpace ℝ (Fin 5)) k -
              (prismFiveFoot : EuclideanSpace ℝ (Fin 5)) k) := by
        simp_rw [y, Submodule.coe_add, SetLike.val_smul, Submodule.coe_sub, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          mul_left_comm _ t⁻¹, ← Finset.mul_sum]
      have hy_base : ∑ k : Fin 5, prismFiveBaseNormal k * (y : EuclideanSpace ℝ (Fin 5)) k =
          5 / 4 := by
        have hlin := prismFiveLinDotComb prismFiveBaseNormal 1 t⁻¹ prismFiveFoot (z - prismFiveFoot)
        have hsub : ∑ k : Fin 5, prismFiveBaseNormal k *
            ((z - prismFiveFoot : Euclidean.zeroSumHyperplane 4) :
              EuclideanSpace ℝ (Fin 5)) k = 0 := by
          simp_rw [Submodule.coe_sub, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib,
            (mem_prismFiveFacet0_iff.1 hz).2,
            (mem_prismFiveFacet0_iff.1 prismFiveFoot_mem_facet0.1).2, sub_self]
        have hyeq : y = (1 : ℝ) • prismFiveFoot + t⁻¹ • (z - prismFiveFoot) := by simp [y]
        rw [hyeq, hlin, (mem_prismFiveFacet0_iff.1 prismFiveFoot_mem_facet0.1).2, hsub]; ring
      have hy_act_le : ∀ j : Fin 11, ∑ k : Fin 5, prismFiveActiveNormal j k *
          (y : EuclideanSpace ℝ (Fin 5)) k ≤ 5 / 4 := fun j ↦ by
        rw [hy_dot]
        have hden : 0 < 5 / 4 - ∑ k : Fin 5, prismFiveActiveNormal j k *
            (prismFiveFoot : EuclideanSpace ℝ (Fin 5)) k := sub_pos.2 (hlt j)
        have hnum := (div_le_iff₀ hden).1 (hr_max j (Finset.mem_univ j))
        have hinv := mul_le_mul_of_nonneg_left hnum (inv_nonneg.2 hr_pos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul] at hinv
        linarith
      have hy_act_eq : ∑ k : Fin 5, prismFiveActiveNormal r k *
          (y : EuclideanSpace ℝ (Fin 5)) k = 5 / 4 := by
        rw [hy_dot]
        have hne : 5 / 4 - ∑ k : Fin 5, prismFiveActiveNormal r k *
            (prismFiveFoot : EuclideanSpace ℝ (Fin 5)) k ≠ 0 := (sub_pos.2 (hlt r)).ne'
        have hnum : ∑ k : Fin 5, prismFiveActiveNormal r k * ((z : EuclideanSpace ℝ (Fin 5)) k -
            (prismFiveFoot : EuclideanSpace ℝ (Fin 5)) k) =
            t * (5 / 4 - ∑ k : Fin 5, prismFiveActiveNormal r k *
              (prismFiveFoot : EuclideanSpace ℝ (Fin 5)) k) :=
          (div_eq_iff hne).1 (rfl : ratio r = t)
        rw [hnum, ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]; ring
      obtain ⟨s, -, hys⟩ := mem_facet0Simplex_of_activeFace
        ⟨mem_prismFiveFacet0_of_active_le hy_base hy_act_le, hy_act_eq⟩
      have hz_eq : z = (1 - t) • prismFiveFoot + t • y := by
        dsimp only [y]; rw [smul_add, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]; module
      refine Set.mem_iUnion.2 ⟨s, ?_⟩
      have hfoot_mem : prismFiveFoot ∈ prismFiveFacet0Simplex s := by
        rw [prismFiveFacet0Simplex_def]; exact subset_convexHull ℝ _ (by simp)
      rw [prismFiveFacet0Simplex_def] at hfoot_mem hys ⊢
      rw [hz_eq]
      exact (convex_convexHull ℝ _).segment_subset hfoot_mem hys
        ⟨1 - t, t, sub_nonneg.2 hr_le_one, hr_pos.le, by ring, rfl⟩
  · rw [prismFiveFacet0Simplex_def]
    refine convexHull_min ?_ convex_prismFiveFacet0
    intro v hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact prismFiveFoot_mem_facet0.1
    all_goals
      have ht := tri_certs_ok_list
      simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
        beq_iff_eq] at ht
      have h_all := ht s
      let t := prismFiveTriSpec s
      first
        | exact (prismFiveFacet0Vert_mem_facet0_and_active t.1 (by
            have hc := face_certs_ok_list
            simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
              beq_iff_eq] at hc
            have hv1 : t.2.1 = faceV0 t.1 := h_all.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
            rw [hv1]; exact (hc t.1).1.1.1.1.1.1.1.1.1) (by
            have hc := face_certs_ok_list
            simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
              beq_iff_eq] at hc
            have hv1 : t.2.1 = faceV0 t.1 := h_all.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
            rw [hv1]; exact (hc t.1).1.1.1.1.1.1.1.1.2)).1
        | exact (prismFiveFacet0Vert_mem_facet0_and_active t.1
            h_all.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
            h_all.1.1.1.1.1.1.1.1.1.1.1.1.1.2).1
        | exact (prismFiveFacet0Vert_mem_facet0_and_active t.1
            h_all.1.1.1.1.1.1.1.1.1.1.1.1.2
            h_all.1.1.1.1.1.1.1.1.1.1.1.2).1

/-! ### 3. Conic decomposition, convex hull, and extreme points of `prismFivePolytope` -/

private lemma prismFiveFaceSimplex_subset_polytope (s : Fin 32) :
    prismFiveFaceSimplex s ⊆ prismFivePolytope := by
  rw [prismFiveFaceSimplex_def]
  refine convexHull_min ?_ convex_prismFivePolytope
  intro v hv
  have hf0 : prismFiveFacet0Simplex s ⊆ prismFivePolytope := fun w hw ↦
    (mem_prismFiveFacet0_iff.1 (prismFiveFacet0_eq_iUnion_simplices ▸
      Set.mem_iUnion.2 ⟨s, hw⟩)).1
  rcases hv with rfl | hv'
  · exact zero_mem_prismFivePolytope
  · exact hf0 (by rw [prismFiveFacet0Simplex_def]; exact subset_convexHull ℝ _ hv')

private lemma dot_unitPerm_symm_eq (g : (ZMod 5)ˣ × ZMod 5) (x : Euclidean.zeroSumHyperplane 4) :
    ∑ k : Fin 5, prismFiveBaseNormal k *
        ((extendedCyclicIsometry (g.1.val.val : ℤ) (g.2.val : ℤ)
          (ZMod.val_coe_unit_coprime g.1)).symm x : EuclideanSpace ℝ (Fin 5)) k =
      ∑ j : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g j) *
        (x : EuclideanSpace ℝ (Fin 5)) j := by
  let σ := prismFiveUnitPerm g
  have h1 : ∀ j : Fin 5, ((extendedCyclicIsometry (g.1.val.val : ℤ) (g.2.val : ℤ)
      (ZMod.val_coe_unit_coprime g.1)).symm x : EuclideanSpace ℝ (Fin 5)) (σ j) =
      (x : EuclideanSpace ℝ (Fin 5)) j := fun j ↦ by
    have h := congrArg (fun v : Euclidean.zeroSumHyperplane 4 ↦
      (v : EuclideanSpace ℝ (Fin 5)) j) ((extendedCyclicIsometry (g.1.val.val : ℤ)
      (g.2.val : ℤ) (ZMod.val_coe_unit_coprime g.1)).apply_symm_apply x)
    simp only [coe_extendedCyclicIsometry_apply] at h
    dsimp only [σ]; rw [prismFiveUnitPerm_def]; exact h
  rw [← Equiv.sum_comp σ (fun k ↦ prismFiveBaseNormal k *
    ((extendedCyclicIsometry (g.1.val.val : ℤ) (g.2.val : ℤ)
      (ZMod.val_coe_unit_coprime g.1)).symm x : EuclideanSpace ℝ (Fin 5)) k)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h1 j]

private lemma dot_unitPerm_comp_symm_eq (g g' : (ZMod 5)ˣ × ZMod 5)
    (x : Euclidean.zeroSumHyperplane 4) :
    ∃ g'' : (ZMod 5)ˣ × ZMod 5,
      ∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g' k) *
          ((extendedCyclicIsometry (g.1.val.val : ℤ) (g.2.val : ℤ)
            (ZMod.val_coe_unit_coprime g.1)).symm x : EuclideanSpace ℝ (Fin 5)) k =
        ∑ j : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g'' j) *
          (x : EuclideanSpace ℝ (Fin 5)) j := by
  let a' : ℤ := (g'.1.val.val : ℤ); let b' : ℤ := (g'.2.val : ℤ)
  let a : ℤ := (g.1.val.val : ℤ); let b : ℤ := (g.2.val : ℤ)
  have ha' := ZMod.val_coe_unit_coprime g'.1
  have ha := ZMod.val_coe_unit_coprime g.1
  have hmul_cop : Nat.Coprime (a' * a).natAbs 5 := Int.natAbs_mul a' a ▸ ha'.mul_left ha
  obtain ⟨g'', hg''⟩ := exists_prismFiveUnitPerm_eq (a' * a) (a' * b + b') hmul_cop
  refine ⟨g'', ?_⟩
  let σ := prismFiveUnitPerm g
  have h1 : ∀ j : Fin 5, ((extendedCyclicIsometry a b ha).symm x :
      EuclideanSpace ℝ (Fin 5)) (σ j) = (x : EuclideanSpace ℝ (Fin 5)) j := fun j ↦ by
    have h := congrArg (fun v : Euclidean.zeroSumHyperplane 4 ↦
      (v : EuclideanSpace ℝ (Fin 5)) j) ((extendedCyclicIsometry a b ha).apply_symm_apply x)
    simp only [coe_extendedCyclicIsometry_apply] at h
    dsimp only [σ]; rw [prismFiveUnitPerm_def]; exact h
  rw [← Equiv.sum_comp σ (fun k ↦ prismFiveBaseNormal (prismFiveUnitPerm g' k) *
    ((extendedCyclicIsometry a b ha).symm x : EuclideanSpace ℝ (Fin 5)) k)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h1 j]
  have hperm : prismFiveUnitPerm g' (σ j) = prismFiveUnitPerm g'' j := by
    dsimp only [σ]
    rw [prismFiveUnitPerm_def, prismFiveUnitPerm_def, ← Equiv.Perm.mul_apply,
      extendedCyclicPerm_mul, hg'']
  rw [hperm]

/-- `prismFivePolytope` decomposes into the union of the 640 4-simplices across the 20 facets and
32 fan tetrahedra. -/
theorem prismFivePolytope_eq_iUnion_faceSimplices :
    prismFivePolytope =
      ⋃ (g : (ZMod 5)ˣ × ZMod 5) (s : Fin 32),
        extendedCyclicIsometry (g.1.val.val : ℤ) (g.2.val : ℤ)
          (ZMod.val_coe_unit_coprime g.1) '' prismFiveFaceSimplex s := by
  refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun g s x ⟨y, hy, hx_eq⟩ ↦ by
    subst hx_eq
    rw [extendedCyclicIsometry_mem_prismFivePolytope_iff]
    exact prismFiveFaceSimplex_subset_polytope s hy)
  intro x hx
  by_cases hx0 : x = 0
  · refine Set.mem_iUnion₂.2 ⟨(1, 0), 0, 0, ?_, by rw [hx0, map_zero]⟩
    rw [prismFiveFaceSimplex_def]
    exact subset_convexHull ℝ _ (by simp)
  · let val (g : (ZMod 5)ˣ × ZMod 5) : ℝ :=
      ∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g k) *
        (x : EuclideanSpace ℝ (Fin 5)) k
    obtain ⟨g, -, hg_max⟩ := Finset.exists_max_image (Finset.univ :
      Finset ((ZMod 5)ˣ × ZMod 5)) val Finset.univ_nonempty
    have hM_pos : 0 < val g := by
      by_contra! hle
      exact hx0 (prismFiveEqZeroOfAllFacetsNonpos fun g' ↦ (hg_max g' (Finset.mem_univ _)).trans
        hle)
    have hM_le : val g ≤ 5 / 4 := (mem_prismFivePolytope_iff_units.1 hx) g
    let U := extendedCyclicIsometry (g.1.val.val : ℤ) (g.2.val : ℤ)
      (ZMod.val_coe_unit_coprime g.1)
    let t : ℝ := val g / (5 / 4)
    have ht_pos : 0 < t := div_pos hM_pos (by norm_num)
    have ht_le_one : t ≤ 1 := (div_le_one (by norm_num)).2 hM_le
    let z : Euclidean.zeroSumHyperplane 4 := t⁻¹ • U.symm x
    have hz_facet0 : z ∈ prismFiveFacet0 := by
      have hM_ne : val g ≠ 0 := hM_pos.ne'
      refine mem_prismFiveFacet0_iff.2 ⟨mem_prismFivePolytope_iff_units.2 fun g' ↦ ?_, ?_⟩
      · obtain ⟨g'', hg''⟩ := dot_unitPerm_comp_symm_eq g g' x
        have hlin := prismFiveLinDotComb (fun k ↦ prismFiveBaseNormal (prismFiveUnitPerm g' k))
          t⁻¹ 0 (U.symm x) 0
        simp only [zero_smul, add_zero, zero_mul] at hlin
        change ∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g' k) *
            (z : EuclideanSpace ℝ (Fin 5)) k ≤ 5 / 4
        rw [show z = t⁻¹ • U.symm x from rfl, hlin, hg'']
        have hle := hg_max g'' (Finset.mem_univ g'')
        have hinv := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 ht_pos.le)
        have h_eq : t⁻¹ * val g = 5 / 4 := by
          dsimp only [t]; rw [inv_div, div_mul_cancel₀ _ hM_ne]
        exact hinv.trans_eq h_eq
      · have hlin := prismFiveLinDotComb prismFiveBaseNormal t⁻¹ 0 (U.symm x) 0
        simp only [zero_smul, add_zero, zero_mul] at hlin
        change ∑ k : Fin 5, prismFiveBaseNormal k * (z : EuclideanSpace ℝ (Fin 5)) k = 5 / 4
        rw [show z = t⁻¹ • U.symm x from rfl, hlin, dot_unitPerm_symm_eq]
        dsimp only [t]; rw [inv_div, div_mul_cancel₀ _ hM_ne]
    rw [prismFiveFacet0_eq_iUnion_simplices] at hz_facet0
    obtain ⟨s, hzs⟩ := Set.mem_iUnion.1 hz_facet0
    have hsub : prismFiveFacet0Simplex s ⊆ prismFiveFaceSimplex s := by
      rw [prismFiveFacet0Simplex_def, prismFiveFaceSimplex_def]
      exact convexHull_mono (by intro w hw; simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff] at hw ⊢; tauto)
    refine Set.mem_iUnion₂.2 ⟨g, s, t • z, ?_, ?_⟩
    · have h0 : (0 : Euclidean.zeroSumHyperplane 4) ∈ prismFiveFaceSimplex s := by
        rw [prismFiveFaceSimplex_def]
        exact subset_convexHull ℝ _ (by simp)
      have hzs' := hsub hzs
      rw [prismFiveFaceSimplex_def] at h0 hzs' ⊢
      rw [show t • z = (1 - t) • 0 + t • z by simp]
      exact (convex_convexHull ℝ _).segment_subset h0 hzs'
        ⟨1 - t, t, sub_nonneg.2 ht_le_one, ht_pos.le, by ring, rfl⟩
    · change U (t • z) = x
      rw [show z = t⁻¹ • U.symm x from rfl, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul,
        U.apply_symm_apply]

/-- `prismFivePolytope` equals the convex hull of its 90 vertices `prismFiveVertices`. -/
theorem prismFivePolytope_eq_convexHull_vertices :
    prismFivePolytope =
      convexHull ℝ (prismFiveVertices : Set (Euclidean.zeroSumHyperplane 4)) := by
  refine Set.Subset.antisymm ?_ (convexHull_min prismFiveVertices_subset_polytope
    convex_prismFivePolytope)
  rw [prismFivePolytope_eq_iUnion_faceSimplices]
  refine Set.iUnion₂_subset fun g s x ⟨y, hy, hx_eq⟩ ↦ ?_
  subst hx_eq
  have hy_hull : prismFiveFaceSimplex s ⊆
      convexHull ℝ (prismFiveVertices : Set (Euclidean.zeroSumHyperplane 4)) := by
    rw [prismFiveFaceSimplex_def]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro w hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · have hp : prismFiveVertexGen 0 ∈ prismFiveVertices := mem_prismFiveVertices_iff.2
        ⟨0, 1, 0, by decide, (extendedCyclicIsometry_one_zero _).symm⟩
      have hn : prismFiveVertexGen 1 ∈ prismFiveVertices := mem_prismFiveVertices_iff.2
        ⟨1, 1, 0, by decide, (extendedCyclicIsometry_one_zero _).symm⟩
      have hmid := (convex_convexHull ℝ
        (prismFiveVertices : Set (Euclidean.zeroSumHyperplane 4))).midpoint_mem
        (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hn)
      have h01 : ∀ k : Fin 5, prismFiveGenInt 0 k + prismFiveGenInt 1 k = 0 := by decide
      have heq : midpoint ℝ (prismFiveVertexGen 0) (prismFiveVertexGen 1) = 0 := by
        ext k
        simp only [midpoint_eq_smul_add, SetLike.val_smul, Submodule.coe_add,
          PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ZeroMemClass.coe_zero, PiLp.zero_apply,
          coe_prismFiveVertexGen_eq_div]
        have hk : (prismFiveGenInt 0 k : ℝ) + prismFiveGenInt 1 k = 0 := by exact_mod_cast h01 k
        rw [← add_div, hk, zero_div, mul_zero]
      rwa [heq] at hmid
    · exact prismFiveFoot_mem_convexHull_vertices
    · exact subset_convexHull ℝ _ (prismFiveFacet0Vert_mem_vertices _)
    · exact subset_convexHull ℝ _ (prismFiveFacet0Vert_mem_vertices _)
    · exact subset_convexHull ℝ _ (prismFiveFacet0Vert_mem_vertices _)
  let U := extendedCyclicIsometry (g.1.val.val : ℤ) (g.2.val : ℤ) (ZMod.val_coe_unit_coprime g.1)
  have him : U y ∈ (U.toLinearMap '' convexHull ℝ
      (prismFiveVertices : Set (Euclidean.zeroSumHyperplane 4))) := ⟨y, hy_hull hy, rfl⟩
  rw [LinearMap.image_convexHull] at him
  refine convexHull_mono (fun v hv ↦ ?_) him
  rcases hv with ⟨u, hu, hu_eq⟩
  have hu_eq' : U u = v := hu_eq
  subst hu_eq'
  rcases mem_prismFiveVertices_iff.1 (Finset.mem_coe.1 hu) with ⟨r, a, b, ha, rfl⟩
  refine Finset.mem_coe.2 (mem_prismFiveVertices_iff.2 ⟨r, a * (g.1.val.val : ℤ),
    a * (g.2.val : ℤ) + b, Int.natAbs_mul a (g.1.val.val : ℤ) ▸
      ha.mul_left (ZMod.val_coe_unit_coprime g.1), ?_⟩)
  dsimp only [U]
  exact extendedCyclicIsometry_apply_apply (g.1.val.val : ℤ) (g.2.val : ℤ) a b
    (ZMod.val_coe_unit_coprime g.1) ha (prismFiveVertexGen r)

/-- The extreme points of `prismFivePolytope` are precisely the 90 vertices `prismFiveVertices`. -/
theorem extremePoints_prismFivePolytope_eq :
    Set.extremePoints ℝ prismFivePolytope =
      (prismFiveVertices : Set (Euclidean.zeroSumHyperplane 4)) := by
  refine Set.Subset.antisymm ?_ fun v hv ↦
    mem_extremePoints_prismFivePolytope_of_mem_vertices (Finset.mem_coe.1 hv)
  rw [prismFivePolytope_eq_convexHull_vertices]
  exact extremePoints_convexHull_subset

/-! ### 4. Almost-everywhere disjointness of the 640 face simplices -/

private lemma volume_eq_zero_of_zeroSum_int_dot_eq_zero (w : Fin 5 → ℤ)
    (hsum : ∑ k : Fin 5, w k = 0) (hne : ∃ k : Fin 5, w k ≠ 0) :
    volume {x : Euclidean.zeroSumHyperplane 4 |
      ∑ k : Fin 5, (w k : ℝ) * (x : EuclideanSpace ℝ (Fin 5)) k = 0} = 0 := by
  let L : Euclidean.zeroSumHyperplane 4 →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ k : Fin 5, (w k : ℝ) * (x : EuclideanSpace ℝ (Fin 5)) k
      map_add' := fun x y ↦ by
        simp only [Submodule.coe_add, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [SetLike.val_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_left_comm _ c, ← Finset.mul_sum] }
  have hker : LinearMap.ker L ≠ ⊤ := by
    intro htop
    let z : Euclidean.zeroSumHyperplane 4 := ⟨WithLp.toLp 2 (fun k ↦ (w k : ℝ)), by
      rw [Euclidean.mem_zeroSumHyperplane_iff]
      change ∑ k : Fin 5, (w k : ℝ) = 0; exact_mod_cast hsum⟩
    have hz : L z = 0 := LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top)
    obtain ⟨k₀, hk₀⟩ := hne
    have hpos : 0 < ∑ k : Fin 5, (w k : ℝ) ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero (Int.cast_ne_zero.2 hk₀))
        (Finset.single_le_sum (fun k _ ↦ sq_nonneg (w k : ℝ)) (Finset.mem_univ k₀))
    have hlz : L z = ∑ k : Fin 5, (w k : ℝ) ^ 2 := by
      change ∑ k : Fin 5, (w k : ℝ) * (w k : ℝ) = _; simp_rw [← sq]
    linarith
  exact Measure.addHaar_submodule volume (LinearMap.ker L) hker

private lemma aedisjoint_of_inter_subset_int_hyperplane
    {A B : Set (Euclidean.zeroSumHyperplane 4)} (w : Fin 5 → ℤ)
    (hsum : ∑ k : Fin 5, w k = 0) (hne : ∃ k : Fin 5, w k ≠ 0)
    (hsub : ∀ x ∈ A ∩ B, ∑ k : Fin 5, (w k : ℝ) * (x : EuclideanSpace ℝ (Fin 5)) k = 0) :
    AEDisjoint volume A B :=
  measure_mono_null
    (show A ∩ B ⊆ {x : Euclidean.zeroSumHyperplane 4 |
      ∑ k : Fin 5, (w k : ℝ) * (x : EuclideanSpace ℝ (Fin 5)) k = 0} from hsub)
    (volume_eq_zero_of_zeroSum_int_dot_eq_zero w hsum hne)

private lemma faceSimplex_int_dot_nonneg (w : Fin 5 → ℤ) {s : Fin 32}
    (hf : 0 ≤ ∑ k : Fin 5, w k * prismFiveFootInt k)
    (h1 : 0 ≤ ∑ k : Fin 5, w k * prismFiveFacet0Int (prismFiveTriSpec s).2.1 k)
    (h2 : 0 ≤ ∑ k : Fin 5, w k * prismFiveFacet0Int (prismFiveTriSpec s).2.2.1 k)
    (h3 : 0 ≤ ∑ k : Fin 5, w k * prismFiveFacet0Int (prismFiveTriSpec s).2.2.2.1 k)
    {y : Euclidean.zeroSumHyperplane 4} (hy : y ∈ prismFiveFaceSimplex s) :
    0 ≤ ∑ k : Fin 5, (w k : ℝ) * (y : EuclideanSpace ℝ (Fin 5)) k := by
  let S : Set (Euclidean.zeroSumHyperplane 4) :=
    {z | 0 ≤ ∑ k : Fin 5, (w k : ℝ) * (z : EuclideanSpace ℝ (Fin 5)) k}
  have hS_conv : Convex ℝ S := fun x₁ hx₁ x₂ hx₂ α β hα hβ _ ↦ by
    change 0 ≤ ∑ k : Fin 5, (w k : ℝ) *
      ((α • x₁ + β • x₂ : Euclidean.zeroSumHyperplane 4) : EuclideanSpace ℝ (Fin 5)) k
    rw [prismFiveLinDotComb]; exact add_nonneg (mul_nonneg hα hx₁) (mul_nonneg hβ hx₂)
  have hvert (v : Fin 5 → ℤ) (hv : 0 ≤ ∑ k : Fin 5, w k * v k) {z : Euclidean.zeroSumHyperplane 4}
      (hz : ∀ k, (z : EuclideanSpace ℝ (Fin 5)) k = (v k : ℝ) / (prismFiveScale : ℝ)) :
      z ∈ S := by
    change 0 ≤ ∑ k : Fin 5, (w k : ℝ) * (z : EuclideanSpace ℝ (Fin 5)) k
    rw [prismFiveScaleDotEq w v hz]; exact div_nonneg (by exact_mod_cast hv) (Nat.cast_nonneg _)
  have hsub : prismFiveFaceSimplex s ⊆ S := by
    rw [prismFiveFaceSimplex_def]; refine convexHull_min ?_ hS_conv
    intro v hv; rcases hv with rfl | rfl | rfl | rfl | rfl
    · simp [S]
    · exact hvert prismFiveFootInt hf coe_prismFiveFoot_eq_div
    · exact hvert _ h1 (coe_prismFiveFacet0Vert_eq_div _)
    · exact hvert _ h2 (coe_prismFiveFacet0Vert_eq_div _)
    · exact hvert _ h3 (coe_prismFiveFacet0Vert_eq_div _)
  exact hsub hy

private lemma unit_permBaseInt_sum_zero (g : (ZMod 5)ˣ × ZMod 5) :
    ∑ k : Fin 5, prismFivePermBaseInt ((g.1.val.val : ℤ), (g.2.val : ℤ)) k = 0 := by
  simp_rw [← prismFiveBaseNormalInt_unitPerm]
  rw [Equiv.sum_comp (prismFiveUnitPerm g) prismFiveBaseNormalInt]; decide

private lemma fin4_fin5_permBaseInt_ne_list :
    (List.finRange 4).all (fun a₁ ↦ (List.finRange 5).all fun b₁ ↦
      (List.finRange 4).all fun a₂ ↦ (List.finRange 5).all fun b₂ ↦
        (a₁ == a₂ && b₁ == b₂) || (List.finRange 5).any fun k ↦
          prismFivePermBaseInt (a₁.val + 1, b₁.val) k !=
            prismFivePermBaseInt (a₂.val + 1, b₂.val) k) = true := by decide

private lemma unit_permBaseInt_ne_of_ne {g₁ g₂ : (ZMod 5)ˣ × ZMod 5} (h : g₁ ≠ g₂) :
    ∃ k : Fin 5, prismFivePermBaseInt ((g₁.1.val.val : ℤ), (g₁.2.val : ℤ)) k ≠
      prismFivePermBaseInt ((g₂.1.val.val : ℤ), (g₂.2.val : ℤ)) k := by
  have hpos (u : (ZMod 5)ˣ) : 1 ≤ u.val.val ∧ u.val.val < 5 := by
    have h0 : u.val.val ≠ 0 := fun hz ↦ by
      have hc := ZMod.val_coe_unit_coprime u; rw [hz] at hc; revert hc; decide
    exact ⟨Nat.pos_of_ne_zero h0, ZMod.val_lt u.val⟩
  let a₁ : Fin 4 := ⟨g₁.1.val.val - 1, by have := hpos g₁.1; omega⟩
  let a₂ : Fin 4 := ⟨g₂.1.val.val - 1, by have := hpos g₂.1; omega⟩
  let b₁ : Fin 5 := ⟨g₁.2.val, ZMod.val_lt g₁.2⟩
  let b₂ : Fin 5 := ⟨g₂.2.val, ZMod.val_lt g₂.2⟩
  have hcert := fin4_fin5_permBaseInt_ne_list
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, List.any_eq_true, bne_iff_ne] at hcert
  rcases hcert a₁ b₁ a₂ b₂ with ⟨ha, hb⟩ | ⟨k, -, hk⟩
  · exfalso; apply h; ext1
    · exact Units.ext (ZMod.val_injective 5 (by
        have h1 := hpos g₁.1; have h2 := hpos g₂.1
        have hv : a₁.val = a₂.val := congrArg Fin.val ha; dsimp [a₁, a₂] at hv; omega))
    · exact ZMod.val_injective 5 (congrArg Fin.val hb)
  · have ha1 : ((a₁.val : ℤ) + 1) = (g₁.1.val.val : ℤ) := by
      have := (hpos g₁.1).1; dsimp [a₁]; omega
    have ha2 : ((a₂.val : ℤ) + 1) = (g₂.1.val.val : ℤ) := by
      have := (hpos g₂.1).1; dsimp [a₂]; omega
    exact ⟨k, by simpa [a₁, a₂, b₁, b₂, ha1, ha2] using hk⟩

private lemma prismFiveFaceSimplex_unit_dot_le (s : Fin 32)
    {y : Euclidean.zeroSumHyperplane 4} (hy : y ∈ prismFiveFaceSimplex s)
    (g' : (ZMod 5)ˣ × ZMod 5) :
    ∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g' k) *
      (y : EuclideanSpace ℝ (Fin 5)) k ≤
      ∑ k : Fin 5, prismFiveBaseNormal k * (y : EuclideanSpace ℝ (Fin 5)) k := by
  let S : Set (Euclidean.zeroSumHyperplane 4) :=
    {z | ∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g' k) *
        (z : EuclideanSpace ℝ (Fin 5)) k ≤
      ∑ k : Fin 5, prismFiveBaseNormal k * (z : EuclideanSpace ℝ (Fin 5)) k}
  have hS_conv : Convex ℝ S := fun x₁ hx₁ x₂ hx₂ α β hα hβ _ ↦ by
    change ∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g' k) *
        ((α • x₁ + β • x₂ : Euclidean.zeroSumHyperplane 4) : EuclideanSpace ℝ (Fin 5)) k ≤
      ∑ k : Fin 5, prismFiveBaseNormal k *
        ((α • x₁ + β • x₂ : Euclidean.zeroSumHyperplane 4) : EuclideanSpace ℝ (Fin 5)) k
    rw [prismFiveLinDotComb, prismFiveLinDotComb]
    nlinarith [show ∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g' k) *
      (x₁ : EuclideanSpace ℝ (Fin 5)) k ≤ _ from hx₁,
      show ∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g' k) *
      (x₂ : EuclideanSpace ℝ (Fin 5)) k ≤ _ from hx₂]
  have hsub : prismFiveFaceSimplex s ⊆ S := by
    rw [prismFiveFaceSimplex_def]; refine convexHull_min ?_ hS_conv
    intro v hv; rcases hv with rfl | hv'
    · simp [S]
    · have hvf : v ∈ prismFiveFacet0 := prismFiveFacet0_eq_iUnion_simplices ▸ Set.mem_iUnion.2
        ⟨s, by rw [prismFiveFacet0Simplex_def]; exact subset_convexHull ℝ _ hv'⟩
      exact (mem_prismFivePolytope_iff_units.1 (mem_prismFiveFacet0_iff.1 hvf).1 g').trans_eq
        (mem_prismFiveFacet0_iff.1 hvf).2.symm
  exact hsub hy

private lemma dot_unitPerm_le_of_mem_image {g₁ g₂ : (ZMod 5)ˣ × ZMod 5} {s : Fin 32}
    {x : Euclidean.zeroSumHyperplane 4}
    (hx : x ∈ extendedCyclicIsometry (g₁.1.val.val : ℤ) (g₁.2.val : ℤ)
      (ZMod.val_coe_unit_coprime g₁.1) '' prismFiveFaceSimplex s) :
    ∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g₂ k) *
        (x : EuclideanSpace ℝ (Fin 5)) k ≤
      ∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g₁ k) *
        (x : EuclideanSpace ℝ (Fin 5)) k := by
  let U₁ := extendedCyclicIsometry (g₁.1.val.val : ℤ) (g₁.2.val : ℤ)
    (ZMod.val_coe_unit_coprime g₁.1)
  obtain ⟨y, hy, rfl⟩ := hx
  let a₁ : ℤ := (g₁.1.val.val : ℤ); let b₁ : ℤ := (g₁.2.val : ℤ)
  let a₂ : ℤ := (g₂.1.val.val : ℤ); let b₂ : ℤ := (g₂.2.val : ℤ)
  have ha₁ := ZMod.val_coe_unit_coprime g₁.1; have ha₂ := ZMod.val_coe_unit_coprime g₂.1
  let a₁i : ℤ := (((a₁ : ZMod 5)⁻¹).val : ℤ); let b₁i : ℤ := -a₁i * b₁
  have ha₁i : Nat.Coprime a₁i.natAbs 5 := ZMod.val_coe_unit_coprime
    (ZMod.unitOfIsCoprime a₁ (Int.isCoprime_iff_gcd_eq_one.2 ha₁))⁻¹
  obtain ⟨g', hg'⟩ := exists_prismFiveUnitPerm_eq (a₂ * a₁i) (a₂ * b₁i + b₂)
    (Int.natAbs_mul a₂ a₁i ▸ ha₂.mul_left ha₁i)
  have hperm (j : Fin 5) : prismFiveUnitPerm g' (prismFiveUnitPerm g₁ j) =
      prismFiveUnitPerm g₂ j := by
    have hmul := extendedCyclicPerm_mul 5 a₂ b₂ a₁i b₁i ha₂ ha₁i
    have hinv := extendedCyclicPerm_inv 5 a₁ b₁ ha₁
    rw [← hg', prismFiveUnitPerm_def, prismFiveUnitPerm_def, ← Equiv.Perm.mul_apply]
    change (extendedCyclicPerm 5 (a₂ * a₁i) (a₂ * b₁i + b₂) _ *
      extendedCyclicPerm 5 a₁ b₁ ha₁) j = _
    rw [← hmul, show extendedCyclicPerm 5 a₁i b₁i ha₁i =
      (extendedCyclicPerm 5 a₁ b₁ ha₁)⁻¹ from hinv.symm, mul_assoc, inv_mul_cancel, mul_one]
  have h1 : ∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g₁ k) *
      (U₁ y : EuclideanSpace ℝ (Fin 5)) k =
      ∑ k : Fin 5, prismFiveBaseNormal k * (y : EuclideanSpace ℝ (Fin 5)) k := by
    have hdot := dot_unitPerm_symm_eq g₁ (U₁ y); rw [U₁.symm_apply_apply] at hdot; exact hdot.symm
  have h2 : ∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g₂ k) *
      (U₁ y : EuclideanSpace ℝ (Fin 5)) k =
      ∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g' k) *
        (y : EuclideanSpace ℝ (Fin 5)) k := by
    rw [← Equiv.sum_comp (prismFiveUnitPerm g₁) (fun k ↦
      prismFiveBaseNormal (prismFiveUnitPerm g' k) * (y : EuclideanSpace ℝ (Fin 5)) k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hperm j]; dsimp only [U₁]
    rw [coe_extendedCyclicIsometry_apply, ← prismFiveUnitPerm_apply]
  rw [h1, h2]; exact prismFiveFaceSimplex_unit_dot_le s hy g'

private def activeDiffInt (r : Fin 11) : ℤ :=
  1911780 - ∑ k : Fin 5, prismFiveActiveNormalInt r k * prismFiveFootInt k

private lemma activeDiffInt_pos (r : Fin 11) : 0 < activeDiffInt r :=
  sub_pos.2 (foot_dot_active_lt_int r)

private lemma active_dot_facet0_le_int_list :
    (List.finRange 11).all (fun r ↦ (List.finRange 18).all fun v ↦
      decide (∑ k : Fin 5, prismFiveActiveNormalInt r k * prismFiveFacet0Int v k ≤ 1911780)) =
      true := by decide

private lemma activeDiffInt_pairs_list :
    (List.finRange 11).all (fun r₁ ↦
      let d₁ := activeDiffInt r₁
      (List.finRange 11).all fun r₂ ↦
        let d₂ := activeDiffInt r₂
        let w (k : Fin 5) : ℤ :=
          d₂ * (prismFiveActiveNormalInt r₁ k - prismFiveBaseNormalInt k) -
          d₁ * (prismFiveActiveNormalInt r₂ k - prismFiveBaseNormalInt k)
        (r₁ == r₂) || ((∑ k : Fin 5, w k == 0) &&
          (∑ k : Fin 5, w k * prismFiveFootInt k == 0) &&
          ((List.finRange 5).any fun k ↦ w k != 0))) = true := by decide

private lemma dot_activeDiffInt_nonneg_of_mem_faceSimplex {s : Fin 32} (r₂ : Fin 11)
    (hf0 : ∑ k : Fin 5,
      (activeDiffInt r₂ * (prismFiveActiveNormalInt (prismFiveTriSpec s).1 k -
          prismFiveBaseNormalInt k) -
        activeDiffInt (prismFiveTriSpec s).1 *
          (prismFiveActiveNormalInt r₂ k - prismFiveBaseNormalInt k)) *
        prismFiveFootInt k = 0)
    {y : Euclidean.zeroSumHyperplane 4} (hy : y ∈ prismFiveFaceSimplex s) :
    0 ≤ ∑ k : Fin 5,
      ((activeDiffInt r₂ * (prismFiveActiveNormalInt (prismFiveTriSpec s).1 k -
          prismFiveBaseNormalInt k) -
        activeDiffInt (prismFiveTriSpec s).1 *
          (prismFiveActiveNormalInt r₂ k - prismFiveBaseNormalInt k) : ℤ) : ℝ) *
        (y : EuclideanSpace ℝ (Fin 5)) k := by
  let r₁ := (prismFiveTriSpec s).1
  let w (k : Fin 5) : ℤ :=
    activeDiffInt r₂ * (prismFiveActiveNormalInt r₁ k - prismFiveBaseNormalInt k) -
    activeDiffInt r₁ * (prismFiveActiveNormalInt r₂ k - prismFiveBaseNormalInt k)
  have hle_all := active_dot_facet0_le_int_list
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at hle_all
  have hvert {v : Fin 18}
      (hb : ∑ k : Fin 5, prismFiveBaseNormalInt k * prismFiveFacet0Int v k = 1911780)
      (ha : ∑ k : Fin 5, prismFiveActiveNormalInt r₁ k * prismFiveFacet0Int v k = 1911780) :
      0 ≤ ∑ k : Fin 5, w k * prismFiveFacet0Int v k := by
    have hexp : ∑ k : Fin 5, w k * prismFiveFacet0Int v k =
        activeDiffInt r₂ * (∑ k : Fin 5, prismFiveActiveNormalInt r₁ k * prismFiveFacet0Int v k -
          ∑ k : Fin 5, prismFiveBaseNormalInt k * prismFiveFacet0Int v k) -
        activeDiffInt r₁ * (∑ k : Fin 5, prismFiveActiveNormalInt r₂ k * prismFiveFacet0Int v k -
          ∑ k : Fin 5, prismFiveBaseNormalInt k * prismFiveFacet0Int v k) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [w]; ring
    rw [hexp, hb, ha, sub_self, mul_zero, zero_sub, neg_mul_eq_mul_neg, neg_sub]
    exact mul_nonneg (activeDiffInt_pos r₁).le (sub_nonneg.2 (hle_all r₂ v))
  have ht := tri_certs_ok_list
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, beq_iff_eq] at ht
  have hf := face_certs_ok_list
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, beq_iff_eq] at hf
  have hv1_eq : (prismFiveTriSpec s).2.1 = faceV0 r₁ := (ht s).1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  exact faceSimplex_int_dot_nonneg w (le_of_eq hf0.symm)
    (hvert (hv1_eq ▸ (hf r₁).1.1.1.1.1.1.1.1.1) (hv1_eq ▸ (hf r₁).1.1.1.1.1.1.1.1.2))
    (hvert (ht s).1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 (ht s).1.1.1.1.1.1.1.1.1.1.1.1.1.2)
    (hvert (ht s).1.1.1.1.1.1.1.1.1.1.1.1.2 (ht s).1.1.1.1.1.1.1.1.1.1.1.2) hy

private def faceSimplexMat (s : Fin 32) : Fin 5 → Fin 5 → ℤ :=
  let t := prismFiveTriSpec s
  Fin.cons (fun _ ↦ 1) (Fin.cons prismFiveFootInt
    (Fin.cons (prismFiveFacet0Int t.2.1)
      (Fin.cons (prismFiveFacet0Int t.2.2.1) (fun _ ↦ prismFiveFacet0Int t.2.2.2.1))))

private def fanWallTuple (s : Fin 32) (row : Fin 5) (vtest : Fin 18) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  let M := faceSimplexMat s
  let c0 := prismFiveCofactor5Int M row 0; let c1 := prismFiveCofactor5Int M row 1
  let c2 := prismFiveCofactor5Int M row 2; let c3 := prismFiveCofactor5Int M row 3
  let c4 := prismFiveCofactor5Int M row 4; let v := prismFiveFacet0Int vtest
  if 0 ≤ c0 * v 0 + c1 * v 1 + c2 * v 2 + c3 * v 3 + c4 * v 4 then (c0, c1, c2, c3, c4)
  else (-c0, -c1, -c2, -c3, -c4)

private def int5ToFun (w : ℤ × ℤ × ℤ × ℤ × ℤ) : Fin 5 → ℤ
  | 0 => w.1 | 1 => w.2.1 | 2 => w.2.2.1 | 3 => w.2.2.2.1 | _ => w.2.2.2.2

private def dot5IntTuple (w : ℤ × ℤ × ℤ × ℤ × ℤ) (v : Fin 5 → ℤ) : ℤ :=
  w.1 * v 0 + w.2.1 * v 1 + w.2.2.1 * v 2 + w.2.2.2.1 * v 3 + w.2.2.2.2 * v 4

private lemma sum_int5ToFun_eq (w : ℤ × ℤ × ℤ × ℤ × ℤ) :
    ∑ k : Fin 5, int5ToFun w k = w.1 + w.2.1 + w.2.2.1 + w.2.2.2.1 + w.2.2.2.2 := by
  rw [Fin.sum_univ_five]; simp [int5ToFun, add_assoc]

private lemma dot5IntTuple_eq_sum (w : ℤ × ℤ × ℤ × ℤ × ℤ) (v : Fin 5 → ℤ) :
    ∑ k : Fin 5, int5ToFun w k * v k = dot5IntTuple w v := by
  rw [Fin.sum_univ_five]; simp [int5ToFun, dot5IntTuple, add_assoc]

private lemma fan_wall_certs_ok_list :
    (List.finRange 32).all (fun s ↦
      let ts := prismFiveTriSpec s
      let hi := fanWallTuple s 3 ts.2.2.1
      let lo := fanWallTuple s 4 ts.2.2.2.1
      let okPos (w : ℤ × ℤ × ℤ × ℤ × ℤ) : Bool :=
        (w.1 + w.2.1 + w.2.2.1 + w.2.2.2.1 + w.2.2.2.2 == 0) &&
        (w.1 != 0 || w.2.1 != 0 || w.2.2.1 != 0 || w.2.2.2.1 != 0 || w.2.2.2.2 != 0) &&
        (0 ≤ dot5IntTuple w prismFiveFootInt) &&
        (0 ≤ dot5IntTuple w (prismFiveFacet0Int ts.2.1)) &&
        (0 ≤ dot5IntTuple w (prismFiveFacet0Int ts.2.2.1)) &&
        (0 ≤ dot5IntTuple w (prismFiveFacet0Int ts.2.2.2.1))
      let okNeg (w : ℤ × ℤ × ℤ × ℤ × ℤ) (s' : Fin 32) : Bool :=
        let ts' := prismFiveTriSpec s'
        (dot5IntTuple w prismFiveFootInt ≤ 0) &&
        (dot5IntTuple w (prismFiveFacet0Int ts'.2.1) ≤ 0) &&
        (dot5IntTuple w (prismFiveFacet0Int ts'.2.2.1) ≤ 0) &&
        (dot5IntTuple w (prismFiveFacet0Int ts'.2.2.2.1) ≤ 0)
      okPos hi && okPos lo &&
      ((List.finRange 32).all fun s' ↦
        (s == s') || (ts.1 != (prismFiveTriSpec s').1) ||
        okNeg hi s' || okNeg lo s')) = true := by decide

private lemma aedisjoint_prismFiveFaceSimplex_of_ne {s₁ s₂ : Fin 32} (hs : s₁ ≠ s₂) :
    AEDisjoint volume (prismFiveFaceSimplex s₁) (prismFiveFaceSimplex s₂) := by
  let r₁ := (prismFiveTriSpec s₁).1; let r₂ := (prismFiveTriSpec s₂).1
  by_cases hr : r₁ = r₂
  · have hc := fan_wall_certs_ok_list
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
    obtain ⟨⟨hhi, hlo⟩, hpair⟩ := hc s₁
    have sep_of_ok {w : ℤ × ℤ × ℤ × ℤ × ℤ}
        (hpos : (((((w.1 + w.2.1 + w.2.2.1 + w.2.2.2.1 + w.2.2.2.2 = 0) ∧
            ((((w.1 ≠ 0 ∨ w.2.1 ≠ 0) ∨ w.2.2.1 ≠ 0) ∨ w.2.2.2.1 ≠ 0) ∨ w.2.2.2.2 ≠ 0)) ∧
          0 ≤ dot5IntTuple w prismFiveFootInt) ∧
          0 ≤ dot5IntTuple w (prismFiveFacet0Int (prismFiveTriSpec s₁).2.1)) ∧
          0 ≤ dot5IntTuple w (prismFiveFacet0Int (prismFiveTriSpec s₁).2.2.1)) ∧
          0 ≤ dot5IntTuple w (prismFiveFacet0Int (prismFiveTriSpec s₁).2.2.2.1))
        (hneg : (((dot5IntTuple w prismFiveFootInt ≤ 0 ∧
          dot5IntTuple w (prismFiveFacet0Int (prismFiveTriSpec s₂).2.1) ≤ 0) ∧
          dot5IntTuple w (prismFiveFacet0Int (prismFiveTriSpec s₂).2.2.1) ≤ 0) ∧
          dot5IntTuple w (prismFiveFacet0Int (prismFiveTriSpec s₂).2.2.2.1) ≤ 0)) :
        AEDisjoint volume (prismFiveFaceSimplex s₁) (prismFiveFaceSimplex s₂) := by
      refine aedisjoint_of_inter_subset_int_hyperplane (int5ToFun w) ?_ ?_ fun y hy ↦ ?_
      · rw [sum_int5ToFun_eq]; exact hpos.1.1.1.1.1
      · rcases hpos.1.1.1.1.2 with (((h0 | h1) | h2) | h3) | h4 <;>
          [exact ⟨0, h0⟩; exact ⟨1, h1⟩; exact ⟨2, h2⟩; exact ⟨3, h3⟩; exact ⟨4, h4⟩]
      · have h_ge := faceSimplex_int_dot_nonneg (int5ToFun w)
          (dot5IntTuple_eq_sum w _ ▸ hpos.1.1.1.2) (dot5IntTuple_eq_sum w _ ▸ hpos.1.1.2)
          (dot5IntTuple_eq_sum w _ ▸ hpos.1.2) (dot5IntTuple_eq_sum w _ ▸ hpos.2) hy.1
        have hneg_dot (v : Fin 5 → ℤ) (hv : dot5IntTuple w v ≤ 0) :
            0 ≤ ∑ k : Fin 5, (-int5ToFun w k) * v k := by
          simp_rw [neg_mul, Finset.sum_neg_distrib, dot5IntTuple_eq_sum]; omega
        have h_le := faceSimplex_int_dot_nonneg (fun k ↦ -int5ToFun w k)
          (hneg_dot _ hneg.1.1.1) (hneg_dot _ hneg.1.1.2)
          (hneg_dot _ hneg.1.2) (hneg_dot _ hneg.2) hy.2
        simp_rw [Int.cast_neg, neg_mul, Finset.sum_neg_distrib] at h_le; linarith
    rcases hpair s₂ with ((heq | hne_r) | hsep_hi) | hsep_lo <;>
      first | exact absurd heq hs | exact absurd hr hne_r |
        exact sep_of_ok hhi hsep_hi | exact sep_of_ok hlo hsep_lo
  · have hcert := activeDiffInt_pairs_list
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, List.any_eq_true, bne_iff_ne] at hcert
    rcases hcert r₁ r₂ with h_eq | ⟨⟨hsum12, hfoot12⟩, ⟨k0, -, hk0⟩⟩
    · exact absurd h_eq hr
    · have hf21 : ∑ k : Fin 5, (activeDiffInt r₁ *
          (prismFiveActiveNormalInt r₂ k - prismFiveBaseNormalInt k) -
          activeDiffInt r₂ * (prismFiveActiveNormalInt r₁ k - prismFiveBaseNormalInt k)) *
          prismFiveFootInt k = 0 := by
        rcases hcert r₂ r₁ with h_eq | ⟨⟨_, hf⟩, -⟩
        · exact absurd h_eq (Ne.symm hr)
        · exact hf
      let w (k : Fin 5) : ℤ :=
        activeDiffInt r₂ * (prismFiveActiveNormalInt r₁ k - prismFiveBaseNormalInt k) -
        activeDiffInt r₁ * (prismFiveActiveNormalInt r₂ k - prismFiveBaseNormalInt k)
      refine aedisjoint_of_inter_subset_int_hyperplane w hsum12 ⟨k0, hk0⟩ fun y hy ↦ ?_
      have h_ge := dot_activeDiffInt_nonneg_of_mem_faceSimplex r₂ hfoot12 hy.1
      have h_le := dot_activeDiffInt_nonneg_of_mem_faceSimplex r₁ hf21 hy.2
      have hneg : ∑ k : Fin 5, ((activeDiffInt r₁ *
          (prismFiveActiveNormalInt r₂ k - prismFiveBaseNormalInt k) -
          activeDiffInt r₂ * (prismFiveActiveNormalInt r₁ k - prismFiveBaseNormalInt k) : ℤ) : ℝ) *
          (y : EuclideanSpace ℝ (Fin 5)) k =
          -(∑ k : Fin 5, (w k : ℝ) * (y : EuclideanSpace ℝ (Fin 5)) k) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [w, Int.cast_sub, Int.cast_mul]; ring
      rw [hneg] at h_le; linarith

/-- The 640 4-simplices across the 20 facets and 32 fan tetrahedra of `prismFivePolytope` are
pairwise almost-everywhere disjoint with respect to Lebesgue volume on `H_4`. -/
theorem pairwise_aedisjoint_prismFiveFaceSimplex_orbits :
    Pairwise (fun p q : ((ZMod 5)ˣ × ZMod 5) × Fin 32 ↦
      AEDisjoint volume
        (extendedCyclicIsometry (p.1.1.val.val : ℤ) (p.1.2.val : ℤ)
          (ZMod.val_coe_unit_coprime p.1.1) '' prismFiveFaceSimplex p.2)
        (extendedCyclicIsometry (q.1.1.val.val : ℤ) (q.1.2.val : ℤ)
          (ZMod.val_coe_unit_coprime q.1.1) '' prismFiveFaceSimplex q.2)) := by
  rintro ⟨g₁, s₁⟩ ⟨g₂, s₂⟩ hpq
  by_cases hg : g₁ = g₂
  · subst hg
    have hs : s₁ ≠ s₂ := fun h ↦ hpq (congrArg (g₁, ·) h)
    let U := extendedCyclicIsometry (g₁.1.val.val : ℤ) (g₁.2.val : ℤ)
      (ZMod.val_coe_unit_coprime g₁.1)
    change volume (U '' prismFiveFaceSimplex s₁ ∩ U '' prismFiveFaceSimplex s₂) = 0
    have hinter : U '' prismFiveFaceSimplex s₁ ∩ U '' prismFiveFaceSimplex s₂ =
        U.symm ⁻¹' (prismFiveFaceSimplex s₁ ∩ prismFiveFaceSimplex s₂) := by
      rw [← Set.image_inter U.injective]
      ext x
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, Set.mem_preimage, U.symm_apply_apply]; exact hy,
        fun hx ↦ ⟨U.symm x, hx, U.apply_symm_apply x⟩⟩
    rw [hinter, U.symm.measurePreserving.measure_preimage_emb
      U.symm.toHomeomorph.measurableEmbedding]
    exact aedisjoint_prismFiveFaceSimplex_of_ne hs
  · let w (k : Fin 5) : ℤ :=
      prismFivePermBaseInt ((g₁.1.val.val : ℤ), (g₁.2.val : ℤ)) k -
      prismFivePermBaseInt ((g₂.1.val.val : ℤ), (g₂.2.val : ℤ)) k
    have hsum : ∑ k : Fin 5, w k = 0 := by
      simp_rw [w, Finset.sum_sub_distrib, unit_permBaseInt_sum_zero, sub_zero]
    obtain ⟨k0, hk0⟩ := unit_permBaseInt_ne_of_ne hg
    refine aedisjoint_of_inter_subset_int_hyperplane w hsum ⟨k0, sub_ne_zero.2 hk0⟩ fun x hx ↦ ?_
    have h1 := dot_unitPerm_le_of_mem_image (g₂ := g₂) hx.1
    have h2 := dot_unitPerm_le_of_mem_image (g₂ := g₁) hx.2
    have hdiff : ∑ k : Fin 5, (w k : ℝ) * (x : EuclideanSpace ℝ (Fin 5)) k =
        (∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g₁ k) *
          (x : EuclideanSpace ℝ (Fin 5)) k) -
        (∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g₂ k) *
          (x : EuclideanSpace ℝ (Fin 5)) k) := by
      simp_rw [w, ← prismFiveBaseNormalInt_unitPerm, Int.cast_sub, coe_prismFiveBaseNormalInt,
        sub_mul, Finset.sum_sub_distrib]
    linarith

end Papers.arxiv_2408_07112

end
