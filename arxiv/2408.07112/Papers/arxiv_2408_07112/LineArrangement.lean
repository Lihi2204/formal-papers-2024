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

public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Basic
public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Voronoi
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt

/-!
# Permutohedral Lattice Line Arrangements and Skew-Line Distances

Formalization of the affine line families, projection identities, double coordinate deletion,
and minimal skew-line distance theory from Section 2 ("Preliminaries") of Jan Kristian Haugland,
*"A generalization of the hexastix arrangement to higher dimensions"*, `arXiv:2408.07112v1`,
verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_07112.prismLine`, `Papers.arxiv_2408_07112.lineFamily`,
  `Papers.arxiv_2408_07112.projectAlongShortestVec_image_lineFamily`,
  `Papers.arxiv_2408_07112.projectAlongShortestVec_image_lineFamily_of_coord_zero`
* `Papers.arxiv_2408_07112.doubleDeleteEmb`, `Papers.arxiv_2408_07112.doubleDeleteEquiv`,
  `Papers.arxiv_2408_07112.doubleDelete`, `Papers.arxiv_2408_07112.doubleDeleteProj`
* `Papers.arxiv_2408_07112.skewLineMinDist`, `Papers.arxiv_2408_07112.skewLineDist_mem_form`,
  `Papers.arxiv_2408_07112.skewLineMinDist_eq_sInf`,
  `Papers.arxiv_2408_07112.exists_mem_lineFamily_dist_eq_skewLineMinDist`
* `Papers.arxiv_2408_07112.skewLineMinDist_le`,
  `Papers.arxiv_2408_07112.skewLineMinDist_eq_iff`

## Source correspondence

* `main.tex` (`arXiv:2408.07112v1`), Section 2 ("Preliminaries"):
  - Line families & projection identity (`u^{(i)}_i = 0`): `prismLine`, `lineFamily`,
    `projectAlongShortestVec_image_lineFamily`,
    `projectAlongShortestVec_image_lineFamily_of_coord_zero`.
  - Double coordinate deletion, minimal skew distance, Lemma 2.1 & Corollary 2.1.1:
    `doubleDelete`, `doubleDeleteProj`, `skewLineMinDist`, `skewLineDist_mem_form`,
    `skewLineMinDist_le`, `skewLineMinDist_eq_iff`.
-/

public section

namespace Papers.arxiv_2408_07112

open Finset Module Submodule
open scoped EuclideanSpace Pointwise RealInnerProductSpace

private lemma coe_coe_permutohedralLatticeShortestVec_apply (d : ℕ) (i j : Fin (d + 1)) :
    ((Euclidean.permutohedralLatticeShortestVec d i : Euclidean.zeroSumHyperplane d) :
      EuclideanSpace ℝ (Fin (d + 1))) j = (if j = i then 1 else 0) - 1 / (d + 1 : ℝ) :=
  Euclidean.coe_permutohedralLatticeShortestVec_apply d i j

/-! ### 1. Line families along shortest vectors of $A^*_n$ -/

section LineFamilies

/-- The affine line `u + a + ℝ v^{(i)}` in `Euclidean.zeroSumHyperplane n` passing through
`u + a` in the direction of the `i`-th canonical shortest vector `v^{(i)}` of $A^*_n$. -/
noncomputable def prismLine (n : ℕ) (u : Euclidean.zeroSumHyperplane n) (i : Fin (n + 1))
    (a : Euclidean.rootLatticeA n) : Set (Euclidean.zeroSumHyperplane n) :=
  {y | ∃ t : ℝ, y = u + (a : Euclidean.zeroSumHyperplane n) +
    t • (Euclidean.permutohedralLatticeShortestVec n i : Euclidean.zeroSumHyperplane n)}

/-- Definitional unfolding of `prismLine`. -/
theorem prismLine_def (n : ℕ) (u : Euclidean.zeroSumHyperplane n) (i : Fin (n + 1))
    (a : Euclidean.rootLatticeA n) :
    prismLine n u i a = {y | ∃ t : ℝ, y = u + (a : Euclidean.zeroSumHyperplane n) +
      t • (Euclidean.permutohedralLatticeShortestVec n i :
        Euclidean.zeroSumHyperplane n)} := by rfl

/-- Membership characterization for `prismLine`. -/
@[simp, grind =]
theorem mem_prismLine_iff {n : ℕ} {u y : Euclidean.zeroSumHyperplane n} {i : Fin (n + 1)}
    {a : Euclidean.rootLatticeA n} :
    y ∈ prismLine n u i a ↔ ∃ t : ℝ, y = u + (a : Euclidean.zeroSumHyperplane n) +
      t • (Euclidean.permutohedralLatticeShortestVec n i :
        Euclidean.zeroSumHyperplane n) := by rfl

/-- Shifting the anchor of `prismLine` by `a` reduces to the zero lattice offset. -/
theorem prismLine_eq_zero_offset (n : ℕ) (u : Euclidean.zeroSumHyperplane n) (i : Fin (n + 1))
    (a : Euclidean.rootLatticeA n) :
    prismLine n u i a = prismLine n (u + (a : Euclidean.zeroSumHyperplane n)) i 0 := by
  ext y; simp only [mem_prismLine_iff, ZeroMemClass.coe_zero, add_zero, add_assoc]

/-- The `i`-th family `L_i = u^{(i)} + A_n + ℝ v^{(i)}` of parallel lines in
`Euclidean.zeroSumHyperplane n`. -/
noncomputable def lineFamily (n : ℕ) (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n)
    (i : Fin (n + 1)) : Set (Euclidean.zeroSumHyperplane n) :=
  ⋃ a : Euclidean.rootLatticeA n, prismLine n (u i) i a

/-- Definitional unfolding of `lineFamily`. -/
theorem lineFamily_def (n : ℕ) (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n)
    (i : Fin (n + 1)) :
    lineFamily n u i = ⋃ a : Euclidean.rootLatticeA n, prismLine n (u i) i a := by rfl

/-- Membership characterization for `lineFamily`. -/
@[simp, grind =]
theorem mem_lineFamily_iff {n : ℕ} {u : Fin (n + 1) → Euclidean.zeroSumHyperplane n}
    {i : Fin (n + 1)} {y : Euclidean.zeroSumHyperplane n} :
    y ∈ lineFamily n u i ↔ ∃ (a : Euclidean.rootLatticeA n) (t : ℝ),
      y = u i + (a : Euclidean.zeroSumHyperplane n) +
        t • (Euclidean.permutohedralLatticeShortestVec n i :
          Euclidean.zeroSumHyperplane n) := by
  simp only [lineFamily_def, Set.mem_iUnion, mem_prismLine_iff]

/-- Set-image form of `(T_n ∘ S^i_{n+1})(A_n) = A*_{n-1}` for positive `n`. -/
theorem projectAlongShortestVec_image_rootLatticeA (n : ℕ) [NeZero n] (i : Fin (n + 1)) :
    Euclidean.projectAlongShortestVec n i ''
        (Euclidean.rootLatticeA n : Set (Euclidean.zeroSumHyperplane n)) =
      (Euclidean.permutohedralLattice (n - 1) : Set (Euclidean.zeroSumHyperplane (n - 1))) := by
  ext z
  have h := SetLike.ext_iff.1 (Euclidean.map_rootLatticeA_projectAlongShortestVec n i) z
  simpa only [Submodule.mem_map, LinearMap.restrictScalars_apply, Set.mem_image,
    SetLike.mem_coe] using h

/-- Set-image form of `(T_n ∘ S^i_{n+1})(A*_n) = A*_{n-1}` for positive `n`. -/
theorem projectAlongShortestVec_image_permutohedralLattice (n : ℕ) [NeZero n]
    (i : Fin (n + 1)) :
    Euclidean.projectAlongShortestVec n i ''
        (Euclidean.permutohedralLattice n : Set (Euclidean.zeroSumHyperplane n)) =
      (Euclidean.permutohedralLattice (n - 1) : Set (Euclidean.zeroSumHyperplane (n - 1))) := by
  ext z
  have h := SetLike.ext_iff.1 (Euclidean.map_permutohedralLattice_projectAlongShortestVec n i) z
  simpa only [Submodule.mem_map, LinearMap.restrictScalars_apply, Set.mem_image,
    SetLike.mem_coe] using h

/-- For `n ≥ 1`, the orthogonal projection `T_n ∘ S^i_{n+1}` maps `lineFamily n u i` onto
`{(T_n ∘ S^i_{n+1})(u^{(i)})} + A*_{n-1}`. -/
theorem projectAlongShortestVec_image_lineFamily (n : ℕ) [NeZero n]
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i : Fin (n + 1)) :
    Euclidean.projectAlongShortestVec n i '' lineFamily n u i =
      {Euclidean.projectAlongShortestVec n i (u i)} +
        (Euclidean.permutohedralLattice (n - 1) : Set (Euclidean.zeroSumHyperplane (n - 1))) := by
  ext z
  simp only [Set.mem_image, mem_lineFamily_iff, Set.mem_add, Set.mem_singleton_iff,
    SetLike.mem_coe, exists_eq_left]
  constructor
  · rintro ⟨y, ⟨a, t, rfl⟩, rfl⟩
    refine ⟨Euclidean.projectAlongShortestVec n i a, ?_, ?_⟩
    · rw [← SetLike.mem_coe, ← projectAlongShortestVec_image_rootLatticeA n i]
      exact ⟨a, a.2, rfl⟩
    · rw [map_add, map_add, map_smul, Euclidean.projectAlongShortestVec_shortestVec, smul_zero,
        add_zero]
  · rintro ⟨w, hw, rfl⟩
    have hw' : w ∈ (Euclidean.permutohedralLattice (n - 1) :
        Set (Euclidean.zeroSumHyperplane (n - 1))) := hw
    rw [← projectAlongShortestVec_image_rootLatticeA n i] at hw'
    obtain ⟨a, ha, rfl⟩ := hw'
    refine ⟨u i + (a : Euclidean.zeroSumHyperplane n), ⟨⟨a, ha⟩, 0, by simp⟩, map_add _ _ _⟩

/-- When `(u)_i = 0`, the `j`-th coordinate of `(T_n ∘ S^i_{n+1})(u)` equals the `j`-th
coordinate of `S^i_{n+1}(u)`. -/
theorem coe_projectAlongShortestVec_of_coord_zero (n : ℕ) [NeZero n]
    (u : Euclidean.zeroSumHyperplane n) (i : Fin (n + 1))
    (hui : (u : EuclideanSpace ℝ (Fin (n + 1))) i = 0) (j : Fin (n - 1 + 1)) :
    (Euclidean.projectAlongShortestVec n i u : EuclideanSpace ℝ (Fin (n - 1 + 1))) j =
      Euclidean.deleteCoord n i (u : EuclideanSpace ℝ (Fin (n + 1)))
        (Fin.cast (Nat.sub_add_cancel (NeZero.pos n)) j) := by
  rw [Euclidean.coe_projectAlongShortestVec_apply, Euclidean.deleteCoord_apply, hui, zero_div,
    add_zero]

/-- When `u ∈ H_n` has `i`-th coordinate `0`, removing its `i`-th coordinate produces a vector in
the zero-sum hyperplane `H_{n-1}`. -/
theorem deleteCoord_mem_zeroSumHyperplane_of_coord_zero (n : ℕ) [NeZero n] (i : Fin (n + 1))
    (u : Euclidean.zeroSumHyperplane n) (hui : (u : EuclideanSpace ℝ (Fin (n + 1))) i = 0) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finCongr (Nat.sub_add_cancel (NeZero.pos n)).symm)
        (Euclidean.deleteCoord n i (u : EuclideanSpace ℝ (Fin (n + 1)))) ∈
      Euclidean.zeroSumHyperplane (n - 1) := by
  rw [Euclidean.mem_zeroSumHyperplane_iff]
  have heq :
      (∑ j : Fin (n - 1 + 1),
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (finCongr (Nat.sub_add_cancel (NeZero.pos n)).symm)
          (Euclidean.deleteCoord n i (u : EuclideanSpace ℝ (Fin (n + 1))))) j) =
        ∑ r : Fin n, Euclidean.deleteCoord n i (u : EuclideanSpace ℝ (Fin (n + 1))) r :=
    Fintype.sum_equiv (finCongr (Nat.sub_add_cancel (NeZero.pos n))) _ _ fun _ ↦ rfl
  rw [heq, Euclidean.sum_deleteCoord, Euclidean.sum_coe_zeroSumHyperplane, hui, sub_zero]

/-- When `u ∈ H_n` has `i`-th coordinate `0`, `(T_n ∘ S^i_{n+1})(u)` coincides as a vector with
`S^i_{n+1}(u)`. -/
theorem coe_projectAlongShortestVec_eq_deleteCoord (n : ℕ) [NeZero n] (i : Fin (n + 1))
    (u : Euclidean.zeroSumHyperplane n) (hui : (u : EuclideanSpace ℝ (Fin (n + 1))) i = 0) :
    (Euclidean.projectAlongShortestVec n i u : EuclideanSpace ℝ (Fin (n - 1 + 1))) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finCongr (Nat.sub_add_cancel (NeZero.pos n)).symm)
        (Euclidean.deleteCoord n i (u : EuclideanSpace ℝ (Fin (n + 1)))) := by
  ext j; exact coe_projectAlongShortestVec_of_coord_zero n u i hui j

/-- When `(u i)_i = 0`, the projection `(T_n ∘ S^i_{n+1})(L_i)` equals `S^i_{n+1}(u^{(i)}) +
A*_{n-1}` in `H_{n-1}`. -/
theorem projectAlongShortestVec_image_lineFamily_of_coord_zero (n : ℕ) [NeZero n]
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i : Fin (n + 1))
    (hui : (u i : EuclideanSpace ℝ (Fin (n + 1))) i = 0) :
    Euclidean.projectAlongShortestVec n i '' lineFamily n u i =
      {⟨LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (finCongr (Nat.sub_add_cancel (NeZero.pos n)).symm)
          (Euclidean.deleteCoord n i (u i : EuclideanSpace ℝ (Fin (n + 1)))),
        deleteCoord_mem_zeroSumHyperplane_of_coord_zero n i (u i) hui⟩} +
        (Euclidean.permutohedralLattice (n - 1) : Set (Euclidean.zeroSumHyperplane (n - 1))) := by
  rw [projectAlongShortestVec_image_lineFamily]
  congr 2
  exact Subtype.ext (coe_projectAlongShortestVec_eq_deleteCoord n i (u i) hui)

end LineFamilies

/-! ### 2. Double coordinate deletion and skew-line minimal distance -/

section SkewLineDistance

/-- Cardinality after erasing two distinct elements from `Fin (n + 1)`. -/
theorem card_erase_erase_eq {n : ℕ} (hn : 2 ≤ n) {i j : Fin (n + 1)} (hij : i ≠ j) :
    ((Finset.univ.erase i).erase j).card = n - 2 + 1 := by
  have hi : i ∈ (Finset.univ : Finset (Fin (n + 1))) := Finset.mem_univ i
  have hj : j ∈ (Finset.univ : Finset (Fin (n + 1))).erase i :=
    Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi, Finset.card_univ,
    Fintype.card_fin]
  omega

/-- Strictly increasing order embedding `Fin (n - 2 + 1) ↪o Fin (n + 1)` enumerating the
`n - 1` coordinates of `Fin (n + 1)` other than `i` and `j`. -/
def doubleDeleteEmb (n : ℕ) (hn : 2 ≤ n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    Fin (n - 2 + 1) ↪o Fin (n + 1) :=
  ((Finset.univ.erase i).erase j).orderEmbOfFin (card_erase_erase_eq hn hij)

/-- Definitional unfolding of `doubleDeleteEmb`. -/
theorem doubleDeleteEmb_def (n : ℕ) (hn : 2 ≤ n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    (doubleDeleteEmb n hn i j hij : Fin (n - 2 + 1) → Fin (n + 1)) =
      ((Finset.univ.erase i).erase j).orderEmbOfFin (card_erase_erase_eq hn hij) := by rfl

private lemma doubleDeleteEmb_mem {n : ℕ} (hn : 2 ≤ n) {i j : Fin (n + 1)} (hij : i ≠ j)
    (r : Fin (n - 2 + 1)) : doubleDeleteEmb n hn i j hij r ∈ (Finset.univ.erase i).erase j := by
  rw [doubleDeleteEmb_def]; exact Finset.orderEmbOfFin_mem _ (card_erase_erase_eq hn hij) r

/-- Every image index of `doubleDeleteEmb` is distinct from `i`. -/
theorem doubleDeleteEmb_ne_left {n : ℕ} (hn : 2 ≤ n) {i j : Fin (n + 1)} (hij : i ≠ j)
    (r : Fin (n - 2 + 1)) : doubleDeleteEmb n hn i j hij r ≠ i :=
  (Finset.mem_erase.1 (Finset.mem_erase.1 (doubleDeleteEmb_mem hn hij r)).2).1

/-- Every image index of `doubleDeleteEmb` is distinct from `j`. -/
theorem doubleDeleteEmb_ne_right {n : ℕ} (hn : 2 ≤ n) {i j : Fin (n + 1)} (hij : i ≠ j)
    (r : Fin (n - 2 + 1)) : doubleDeleteEmb n hn i j hij r ≠ j :=
  (Finset.mem_erase.1 (doubleDeleteEmb_mem hn hij r)).1

/-- Every index `k ∉ {i, j}` lies in the range of `doubleDeleteEmb`. -/
theorem exists_doubleDeleteEmb_eq {n : ℕ} (hn : 2 ≤ n) {i j k : Fin (n + 1)} (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) : ∃ r : Fin (n - 2 + 1), doubleDeleteEmb n hn i j hij r = k := by
  have hk : k ∈ (((Finset.univ.erase i).erase j : Finset (Fin (n + 1))) : Set (Fin (n + 1))) :=
    Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hkj, Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩⟩)
  rw [← Finset.range_orderEmbOfFin _ (card_erase_erase_eq hn hij), Set.mem_range] at hk
  obtain ⟨r, rfl⟩ := hk; exact ⟨r, by rw [doubleDeleteEmb_def]⟩

/-- Equivalence between `Fin (n - 2 + 1)` and `{k : Fin (n + 1) // k ≠ i ∧ k ≠ j}` induced by
`doubleDeleteEmb`. -/
noncomputable def doubleDeleteEquiv {n : ℕ} (hn : 2 ≤ n) {i j : Fin (n + 1)} (hij : i ≠ j) :
    Fin (n - 2 + 1) ≃ {k : Fin (n + 1) // k ≠ i ∧ k ≠ j} where
  toFun r := ⟨doubleDeleteEmb n hn i j hij r,
    ⟨doubleDeleteEmb_ne_left hn hij r, doubleDeleteEmb_ne_right hn hij r⟩⟩
  invFun k := Classical.choose (exists_doubleDeleteEmb_eq hn hij k.2.1 k.2.2)
  left_inv r := (doubleDeleteEmb n hn i j hij).injective
    (Classical.choose_spec (exists_doubleDeleteEmb_eq hn hij
      (doubleDeleteEmb_ne_left hn hij r) (doubleDeleteEmb_ne_right hn hij r)))
  right_inv k := by
    ext1; exact Classical.choose_spec (exists_doubleDeleteEmb_eq hn hij k.2.1 k.2.2)

/-- Underlying index of `doubleDeleteEquiv` equals `doubleDeleteEmb`. -/
@[simp, grind =]
theorem coe_doubleDeleteEquiv_apply {n : ℕ} (hn : 2 ≤ n) {i j : Fin (n + 1)} (hij : i ≠ j)
    (r : Fin (n - 2 + 1)) :
    (doubleDeleteEquiv hn hij r : Fin (n + 1)) = doubleDeleteEmb n hn i j hij r := by rfl

/-- Sum over `doubleDeleteEmb` equals the full sum minus the `i`-th and `j`-th entries. -/
theorem sum_doubleDeleteEmb {n : ℕ} (hn : 2 ≤ n) {i j : Fin (n + 1)} (hij : i ≠ j)
    (f : Fin (n + 1) → ℝ) :
    ∑ r : Fin (n - 2 + 1), f (doubleDeleteEmb n hn i j hij r) =
      (∑ k : Fin (n + 1), f k) - f i - f j := by
  have h1 : ∑ r : Fin (n - 2 + 1), f (doubleDeleteEmb n hn i j hij r) =
      ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
    rw [← Finset.sum_image (f := f) (g := doubleDeleteEmb n hn i j hij)
      (fun a _ b _ h ↦ (doubleDeleteEmb n hn i j hij).injective h)]
    congr 1; ext k; rw [Finset.mem_image]
    refine ⟨by rintro ⟨r, -, rfl⟩; exact doubleDeleteEmb_mem hn hij r, fun hk ↦ ?_⟩
    obtain ⟨r, rfl⟩ := exists_doubleDeleteEmb_eq hn hij
      (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1 (Finset.mem_erase.1 hk).1
    exact ⟨r, Finset.mem_univ r, rfl⟩
  have h2 := Finset.add_sum_erase ((Finset.univ : Finset (Fin (n + 1))).erase i) f
    (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)
  have h3 := Finset.add_sum_erase (Finset.univ : Finset (Fin (n + 1))) f (Finset.mem_univ i)
  linarith

/-- Linear coordinate-deletion map `S^{\min(i,j)}_n ∘ S^{\max(i,j)}_{n+1}` from
`EuclideanSpace ℝ (Fin (n + 1))` to `EuclideanSpace ℝ (Fin (n - 2 + 1))` removing the `i`-th and
`j`-th coordinates in relative order. -/
noncomputable def doubleDelete {n : ℕ} (hn : 2 ≤ n) {i j : Fin (n + 1)} (hij : i ≠ j) :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n - 2 + 1)) where
  toFun x := WithLp.toLp 2 fun r : Fin (n - 2 + 1) ↦ x (doubleDeleteEmb n hn i j hij r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `doubleDelete`. -/
theorem doubleDelete_def {n : ℕ} (hn : 2 ≤ n) {i j : Fin (n + 1)} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    doubleDelete hn hij x =
      WithLp.toLp 2 fun r : Fin (n - 2 + 1) ↦ x (doubleDeleteEmb n hn i j hij r) := by rfl

/-- Coordinate evaluation of `doubleDelete`. -/
@[simp, grind =]
theorem doubleDelete_apply {n : ℕ} (hn : 2 ≤ n) {i j : Fin (n + 1)} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (r : Fin (n - 2 + 1)) :
    doubleDelete hn hij x r = x (doubleDeleteEmb n hn i j hij r) := by rfl

/-- Linear projection `T_{n-1} ∘ S^{\min(i,j)}_n ∘ S^{\max(i,j)}_{n+1} : H_n →ₗ[ℝ] H_{n-2}`
removing the `i`-th and `j`-th coordinates and applying `T_{n-1}`. -/
noncomputable def doubleDeleteProj (n : ℕ) (hn : 2 ≤ n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    Euclidean.zeroSumHyperplane n →ₗ[ℝ] Euclidean.zeroSumHyperplane (n - 2) :=
  (Euclidean.meanCenterProj (n - 2)).comp
    ((doubleDelete hn hij).comp (Euclidean.zeroSumHyperplane n).subtype)

/-- Definitional unfolding of `doubleDeleteProj`. -/
theorem doubleDeleteProj_def (n : ℕ) (hn : 2 ≤ n) (i j : Fin (n + 1)) (hij : i ≠ j)
    (x : Euclidean.zeroSumHyperplane n) :
    doubleDeleteProj n hn i j hij x =
      Euclidean.meanCenterProj (n - 2)
        (WithLp.toLp 2 fun r : Fin (n - 2 + 1) ↦
          (x : EuclideanSpace ℝ (Fin (n + 1))) (doubleDeleteEmb n hn i j hij r)) := by rfl

/-- `doubleDeleteProj` equals `Euclidean.meanCenterProj (n - 2)` applied to `doubleDelete`. -/
theorem doubleDeleteProj_eq_meanCenterProj_doubleDelete (n : ℕ) (hn : 2 ≤ n)
    (i j : Fin (n + 1)) (hij : i ≠ j) (x : Euclidean.zeroSumHyperplane n) :
    doubleDeleteProj n hn i j hij x =
      Euclidean.meanCenterProj (n - 2)
        (doubleDelete hn hij (x : EuclideanSpace ℝ (Fin (n + 1)))) := by rfl

/-- Coordinate formula for `doubleDeleteProj`:
`(doubleDeleteProj n hn i j hij x)_r = x_{emb r} + (x_i + x_j) / (n - 1)`. -/
@[simp, grind =]
theorem coe_doubleDeleteProj_apply (n : ℕ) (hn : 2 ≤ n) (i j : Fin (n + 1)) (hij : i ≠ j)
    (x : Euclidean.zeroSumHyperplane n) (r : Fin (n - 2 + 1)) :
    (doubleDeleteProj n hn i j hij x : EuclideanSpace ℝ (Fin (n - 2 + 1))) r =
      (x : EuclideanSpace ℝ (Fin (n + 1))) (doubleDeleteEmb n hn i j hij r) +
        ((x : EuclideanSpace ℝ (Fin (n + 1))) i + (x : EuclideanSpace ℝ (Fin (n + 1))) j) /
          ((n : ℝ) - 1) := by
  rw [doubleDeleteProj_def, Euclidean.coe_meanCenterProj_apply]
  have hsum : ∑ s : Fin (n - 2 + 1),
      (WithLp.toLp 2 fun k : Fin (n - 2 + 1) ↦
        (x : EuclideanSpace ℝ (Fin (n + 1))) (doubleDeleteEmb n hn i j hij k)) s =
      -((x : EuclideanSpace ℝ (Fin (n + 1))) i + (x : EuclideanSpace ℝ (Fin (n + 1))) j) := by
    change ∑ s : Fin (n - 2 + 1),
      (x : EuclideanSpace ℝ (Fin (n + 1))) (doubleDeleteEmb n hn i j hij s) = _
    rw [sum_doubleDeleteEmb hn hij, Euclidean.sum_coe_zeroSumHyperplane]; ring
  have hden : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by
    have hn2R : ((n - 2 : ℕ) : ℝ) + 2 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
    linarith
  change (x : EuclideanSpace ℝ (Fin (n + 1))) (doubleDeleteEmb n hn i j hij r) -
    (∑ s : Fin (n - 2 + 1), (WithLp.toLp 2 fun k : Fin (n - 2 + 1) ↦
      (x : EuclideanSpace ℝ (Fin (n + 1))) (doubleDeleteEmb n hn i j hij k)) s) /
      (((n - 2 : ℕ) : ℝ) + 1) = _
  rw [hsum, hden]; ring

private lemma min_val_lt_max_val {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) :
    (min i j).val < (max i j).val := by
  have hlt : min i j < max i j := lt_of_le_of_ne min_le_max fun h ↦ hij (by
    rcases le_total i j with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at h; exact h
    · rw [min_eq_right hle, max_eq_left hle] at h; exact h.symm)
  exact hlt

/-- `doubleDeleteProj` coincides with iterated coordinate deletion
`S^{\min(i,j)}_n ∘ S^{\max(i,j)}_{n+1}` via `Euclidean.deleteCoord` followed by
`Euclidean.meanCenterProj (n - 2)`. -/
theorem doubleDeleteProj_eq_comp_deleteCoord (n : ℕ) (hn : 2 ≤ n) (i j : Fin (n + 1))
    (hij : i ≠ j) (x : Euclidean.zeroSumHyperplane n) :
    doubleDeleteProj n hn i j hij x =
      Euclidean.meanCenterProj (n - 2)
        (WithLp.toLp 2 fun r : Fin (n - 2 + 1) ↦
          Euclidean.deleteCoord (n - 1)
            ⟨(min i j).val, by have := min_val_lt_max_val hij; have := (max i j).isLt; omega⟩
            (WithLp.toLp 2 fun s : Fin ((n - 1) + 1) ↦
              Euclidean.deleteCoord n (max i j) (x : EuclideanSpace ℝ (Fin (n + 1)))
                ⟨s.val, by omega⟩)
            ⟨r.val, by omega⟩) := by
  have hmin_lt : (min i j).val < (max i j).val := min_val_lt_max_val hij
  have hmax_lt : (max i j).val < n + 1 := (max i j).isLt
  let i₀' : Fin ((n - 1) + 1) := ⟨(min i j).val, by omega⟩
  let g : Fin (n - 2 + 1) → Fin (n + 1) := fun r ↦
    (max i j).succAbove ⟨(i₀'.succAbove ⟨r.val, by omega⟩).val, by
      have := (i₀'.succAbove ⟨r.val, by omega⟩).isLt; omega⟩
  have hg_mono : StrictMono g := fun a b hab ↦ (max i j).strictMono_succAbove (by
    change (i₀'.succAbove ⟨a.val, by omega⟩).val < (i₀'.succAbove ⟨b.val, by omega⟩).val
    exact i₀'.strictMono_succAbove (Fin.mk_lt_mk.2 hab))
  have hg_mem : ∀ r : Fin (n - 2 + 1), g r ∈ (Finset.univ.erase i).erase j := by
    intro r
    have hne_max : g r ≠ max i j := Fin.succAbove_ne (max i j) _
    have hne_min : g r ≠ min i j := by
      intro heq; have hval := congrArg Fin.val heq; dsimp only [g] at hval
      let k : Fin ((n - 1) + 1) := i₀'.succAbove ⟨r.val, by omega⟩
      have hk_lt : k.val < n := by have := k.isLt; omega
      rcases lt_or_ge k.val (max i j).val with hlt | hge
      · rw [Fin.succAbove_of_castSucc_lt (max i j) ⟨k.val, hk_lt⟩ (Fin.mk_lt_mk.2 hlt)] at hval
        exact Fin.succAbove_ne i₀' _ (Fin.ext hval)
      · rw [Fin.succAbove_of_le_castSucc (max i j) ⟨k.val, hk_lt⟩ (Fin.mk_le_mk.2 hge),
          Fin.val_succ] at hval
        change k.val + 1 = (min i j).val at hval; omega
    rcases le_total i j with hij_le | hji_le
    · rw [min_eq_left hij_le] at hne_min; rw [max_eq_right hij_le] at hne_max
      exact Finset.mem_erase.2 ⟨hne_max, Finset.mem_erase.2 ⟨hne_min, Finset.mem_univ _⟩⟩
    · rw [min_eq_right hji_le] at hne_min; rw [max_eq_left hji_le] at hne_max
      exact Finset.mem_erase.2 ⟨hne_min, Finset.mem_erase.2 ⟨hne_max, Finset.mem_univ _⟩⟩
  have hg_emb : g = doubleDeleteEmb n hn i j hij := by
    rw [doubleDeleteEmb_def]
    exact Finset.orderEmbOfFin_unique (card_erase_erase_eq hn hij) hg_mem hg_mono
  rw [doubleDeleteProj_def]; congr 1; ext r; simp only [Euclidean.deleteCoord_apply]
  exact congrArg (fun k ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) k) (congrFun hg_emb r).symm

/-- `doubleDeleteProj` maps every point of `A_n` into `A*_{n-2}`. -/
theorem doubleDeleteProj_mem_permutohedralLattice (n : ℕ) (hn : 2 ≤ n) (i j : Fin (n + 1))
    (hij : i ≠ j) {a : Euclidean.zeroSumHyperplane n} (ha : a ∈ Euclidean.rootLatticeA n) :
    doubleDeleteProj n hn i j hij a ∈ Euclidean.permutohedralLattice (n - 2) := by
  rw [Euclidean.mem_permutohedralLattice_iff]
  choose m hm using (Euclidean.mem_rootLatticeA_iff).1 ha
  intro r₁ r₂
  refine ⟨m (doubleDeleteEmb n hn i j hij r₁) - m (doubleDeleteEmb n hn i j hij r₂), ?_⟩
  rw [coe_doubleDeleteProj_apply, coe_doubleDeleteProj_apply,
    hm (doubleDeleteEmb n hn i j hij r₁), hm (doubleDeleteEmb n hn i j hij r₂), Int.cast_sub]
  ring

/-- Every point of `A*_{n-2}` is the image under `doubleDeleteProj` of some element of `A_n`. -/
theorem exists_rootLatticeA_doubleDeleteProj_eq (n : ℕ) (hn : 2 ≤ n) (i j : Fin (n + 1))
    (hij : i ≠ j) {P : Euclidean.zeroSumHyperplane (n - 2)}
    (hP : P ∈ Euclidean.permutohedralLattice (n - 2)) :
    ∃ a : Euclidean.rootLatticeA n, doubleDeleteProj n hn i j hij a = P := by
  obtain ⟨m, hm⟩ := Euclidean.exists_mem_permutohedralLattice_coords_eq hP
  let S : ℤ := ∑ s : Fin (n - 2 + 1), m s
  let b : Fin (n + 1) → ℤ := fun k ↦
    if hki : k = i then -S else if hkj : k = j then 0 else
    m (Classical.choose (exists_doubleDeleteEmb_eq hn hij hki hkj))
  have hb_emb : ∀ r : Fin (n - 2 + 1), b (doubleDeleteEmb n hn i j hij r) = m r := fun r ↦ by
    have hri := doubleDeleteEmb_ne_left hn hij r; have hrj := doubleDeleteEmb_ne_right hn hij r
    simp only [b, hri, hrj, ↓reduceDIte]
    exact congrArg m ((doubleDeleteEmb n hn i j hij).injective
      (Classical.choose_spec (exists_doubleDeleteEmb_eq hn hij hri hrj)))
  have hbi : b i = -S := by simp [b]
  have hbj : b j = 0 := by simp [b, hij.symm]
  let a : Euclidean.zeroSumHyperplane n :=
    ⟨WithLp.toLp 2 fun k ↦ (b k : ℝ), by
      rw [Euclidean.mem_zeroSumHyperplane_iff]
      have h1 := sum_doubleDeleteEmb hn hij (fun k : Fin (n + 1) ↦ (b k : ℝ))
      have hsum_emb :
          ∑ r : Fin (n - 2 + 1), (b (doubleDeleteEmb n hn i j hij r) : ℝ) = (S : ℝ) := by
        simp_rw [hb_emb]; exact (Int.cast_sum _ _).symm
      rw [hsum_emb, hbi, hbj] at h1; simp only [Int.cast_neg, Int.cast_zero] at h1
      change ∑ k : Fin (n + 1), (b k : ℝ) = 0; linarith⟩
  refine ⟨⟨a, (Euclidean.mem_rootLatticeA_iff).2 fun k ↦ ⟨b k, rfl⟩⟩, ?_⟩
  ext r; rw [coe_doubleDeleteProj_apply, hm r]
  have har : (a : EuclideanSpace ℝ (Fin (n + 1))) (doubleDeleteEmb n hn i j hij r) = (m r : ℝ) :=
    congrArg Int.cast (hb_emb r)
  have hai : (a : EuclideanSpace ℝ (Fin (n + 1))) i = -(S : ℝ) := by simp [a, hbi]
  have haj : (a : EuclideanSpace ℝ (Fin (n + 1))) j = 0 := by simp [a, hbj]
  have hS : (S : ℝ) = ∑ s : Fin (n - 2 + 1), (m s : ℝ) := by dsimp only [S]; rw [Int.cast_sum]
  have hden : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by
    have : ((n - 2 : ℕ) : ℝ) + 2 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
    linarith
  rw [har, hai, haj, hS, hden]; ring

private theorem inner_eq_zero_of_min_sub_smul_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) (hv : v ≠ 0) (t₀ : ℝ)
    (hmin : ∀ t : ℝ, ‖u - t₀ • v‖ ≤ ‖u - t • v‖) : ⟪u - t₀ • v, v⟫ = 0 := by
  set w : E := u - t₀ • v; set c : ℝ := ⟪w, v⟫ / ‖v‖ ^ 2
  have hdiff : u - (t₀ + c) • v = w - c • v := by simp only [w]; module
  have hsq : ‖w‖ ^ 2 ≤ ‖w - c • v‖ ^ 2 :=
    hdiff ▸ (sq_le_sq₀ (norm_nonneg w) (norm_nonneg (u - (t₀ + c) • v))).2 (hmin (t₀ + c))
  rw [norm_sub_sq_real w (c • v), inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at hsq
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_iff.2 (norm_ne_zero_iff.2 hv)
  have hc_eq : 2 * (c * ⟪w, v⟫) - c ^ 2 * ‖v‖ ^ 2 = ⟪w, v⟫ ^ 2 / ‖v‖ ^ 2 := by
    dsimp only [c]; field_simp; ring
  have hzero : ⟪w, v⟫ ^ 2 / ‖v‖ ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
  exact sq_eq_zero_iff.1 ((div_eq_zero_iff.1 hzero).resolve_right hv2.ne')

/-- Points `p ∈ prismLine n x₁ i a₁` and `q ∈ prismLine n x₂ j a₂` (`i ≠ j`, `n ≥ 1`) minimize
`‖p - q‖` if and only if the `i`-th and `j`-th coordinates of `p - q` both vanish. -/
theorem prismLine_skew_min_iff (n : ℕ) [NeZero n]
    (x₁ x₂ : Euclidean.zeroSumHyperplane n) (i j : Fin (n + 1))
    (a₁ a₂ : Euclidean.rootLatticeA n) {p q : Euclidean.zeroSumHyperplane n}
    (hp : p ∈ prismLine n x₁ i a₁) (hq : q ∈ prismLine n x₂ j a₂) :
    (∀ p' ∈ prismLine n x₁ i a₁, ∀ q' ∈ prismLine n x₂ j a₂, ‖p - q‖ ≤ ‖p' - q'‖) ↔
      ((p - q : Euclidean.zeroSumHyperplane n) : EuclideanSpace ℝ (Fin (n + 1))) i = 0 ∧
        ((p - q : Euclidean.zeroSumHyperplane n) : EuclideanSpace ℝ (Fin (n + 1))) j = 0 := by
  obtain ⟨t₀, rfl⟩ := hp; obtain ⟨s₀, rfl⟩ := hq
  set p₀ := x₁ + (a₁ : Euclidean.zeroSumHyperplane n) +
    t₀ • (Euclidean.permutohedralLatticeShortestVec n i : Euclidean.zeroSumHyperplane n)
  set q₀ := x₂ + (a₂ : Euclidean.zeroSumHyperplane n) +
    s₀ • (Euclidean.permutohedralLatticeShortestVec n j : Euclidean.zeroSumHyperplane n)
  constructor
  · intro hmin; refine ⟨?_, ?_⟩
    · rw [← Euclidean.inner_permutohedralLatticeShortestVec n i (p₀ - q₀)]
      have hrew : p₀ - q₀ = (x₁ + (a₁ : Euclidean.zeroSumHyperplane n) - q₀) - (-t₀) •
          (Euclidean.permutohedralLatticeShortestVec n i : Euclidean.zeroSumHyperplane n) := by
        simp only [p₀]; module
      rw [hrew]
      refine inner_eq_zero_of_min_sub_smul_aux _ _
        (Euclidean.permutohedralLatticeShortestVec_ne_zero n i) (-t₀) fun t ↦ ?_
      rw [← hrew, show x₁ + (a₁ : Euclidean.zeroSumHyperplane n) - q₀ -
          t • (Euclidean.permutohedralLatticeShortestVec n i : Euclidean.zeroSumHyperplane n) =
        (x₁ + (a₁ : Euclidean.zeroSumHyperplane n) + (-t) •
          (Euclidean.permutohedralLatticeShortestVec n i : Euclidean.zeroSumHyperplane n)) -
          q₀ by module]
      exact hmin _ ⟨-t, rfl⟩ q₀ ⟨s₀, rfl⟩
    · rw [← Euclidean.inner_permutohedralLatticeShortestVec n j (p₀ - q₀)]
      have hrew : p₀ - q₀ = (p₀ - (x₂ + (a₂ : Euclidean.zeroSumHyperplane n))) - s₀ •
          (Euclidean.permutohedralLatticeShortestVec n j : Euclidean.zeroSumHyperplane n) := by
        simp only [q₀]; module
      rw [hrew]
      refine inner_eq_zero_of_min_sub_smul_aux _ _
        (Euclidean.permutohedralLatticeShortestVec_ne_zero n j) s₀ fun s ↦ ?_
      rw [← hrew, show p₀ - (x₂ + (a₂ : Euclidean.zeroSumHyperplane n)) -
          s • (Euclidean.permutohedralLatticeShortestVec n j : Euclidean.zeroSumHyperplane n) =
        p₀ - (x₂ + (a₂ : Euclidean.zeroSumHyperplane n) +
          s • (Euclidean.permutohedralLatticeShortestVec n j :
            Euclidean.zeroSumHyperplane n)) by module]
      exact hmin p₀ ⟨t₀, rfl⟩ _ ⟨s, rfl⟩
  · rintro ⟨hi_zero, hj_zero⟩ p' ⟨t, rfl⟩ q' ⟨s, rfl⟩
    set d : Euclidean.zeroSumHyperplane n :=
      (t - t₀) • (Euclidean.permutohedralLatticeShortestVec n i : Euclidean.zeroSumHyperplane n) -
        (s - s₀) • (Euclidean.permutohedralLatticeShortestVec n j : Euclidean.zeroSumHyperplane n)
    have horth : ⟪p₀ - q₀, d⟫ = 0 := by
      simp only [d, inner_sub_right, inner_smul_right,
        Euclidean.inner_permutohedralLatticeShortestVec, hi_zero, hj_zero, mul_zero, sub_zero]
    rw [show (x₁ + (a₁ : Euclidean.zeroSumHyperplane n) +
          t • (Euclidean.permutohedralLatticeShortestVec n i : Euclidean.zeroSumHyperplane n)) -
        (x₂ + (a₂ : Euclidean.zeroSumHyperplane n) +
          s • (Euclidean.permutohedralLatticeShortestVec n j : Euclidean.zeroSumHyperplane n)) =
        (p₀ - q₀) + d by simp only [p₀, q₀, d]; module,
      ← sq_le_sq₀ (norm_nonneg (p₀ - q₀)) (norm_nonneg ((p₀ - q₀) + d)),
      norm_add_sq_real, horth, mul_zero, add_zero]
    linarith [sq_nonneg ‖d‖]

/-- Existence and coordinate formula for nearest points between two skew lines
`prismLine n x₁ i 0` and `prismLine n x₂ j 0` (`i ≠ j`, `n ≥ 2`). -/
theorem prismLine_pair_min_dist (n : ℕ) (hn : 2 ≤ n)
    (x₁ x₂ : Euclidean.zeroSumHyperplane n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    ∃ p ∈ prismLine n x₁ i 0, ∃ q ∈ prismLine n x₂ j 0,
      ‖p - q‖ = ‖doubleDeleteProj n hn i j hij (x₁ - x₂)‖ ∧
      (∀ r : Fin (n - 2 + 1),
        ((p - q : Euclidean.zeroSumHyperplane n) : EuclideanSpace ℝ (Fin (n + 1)))
          (doubleDeleteEmb n hn i j hij r) =
        (doubleDeleteProj n hn i j hij (x₁ - x₂) : EuclideanSpace ℝ (Fin (n - 2 + 1))) r) ∧
      ∀ p' ∈ prismLine n x₁ i 0, ∀ q' ∈ prismLine n x₂ j 0, ‖p - q‖ ≤ ‖p' - q'‖ := by
  have instN : NeZero n := ⟨by omega⟩
  let x : Euclidean.zeroSumHyperplane n := x₁ - x₂
  let xi : ℝ := (x : EuclideanSpace ℝ (Fin (n + 1))) i
  let xj : ℝ := (x : EuclideanSpace ℝ (Fin (n + 1))) j
  let t₀ : ℝ := -(n * xi + xj) / ((n : ℝ) - 1)
  let s₀ : ℝ := (xi + n * xj) / ((n : ℝ) - 1)
  let p :=
    x₁ + t₀ • (Euclidean.permutohedralLatticeShortestVec n i : Euclidean.zeroSumHyperplane n)
  let q :=
    x₂ + s₀ • (Euclidean.permutohedralLatticeShortestVec n j : Euclidean.zeroSumHyperplane n)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.cast_le.2 hn; linarith
  have hn2 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hpq_coord : ∀ k : Fin (n + 1),
      ((p - q : Euclidean.zeroSumHyperplane n) : EuclideanSpace ℝ (Fin (n + 1))) k =
        (x : EuclideanSpace ℝ (Fin (n + 1))) k +
          t₀ * ((if k = i then (1 : ℝ) else 0) - 1 / ((n : ℝ) + 1)) -
          s₀ * ((if k = j then (1 : ℝ) else 0) - 1 / ((n : ℝ) + 1)) := fun k ↦ by
    rw [show p - q = x + t₀ • (Euclidean.permutohedralLatticeShortestVec n i :
      Euclidean.zeroSumHyperplane n) - s₀ • (Euclidean.permutohedralLatticeShortestVec n j :
        Euclidean.zeroSumHyperplane n) by simp only [p, q, x]; module]
    simp only [Submodule.coe_sub, Submodule.coe_add, SetLike.val_smul, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coe_coe_permutohedralLatticeShortestVec_apply]
  have hpq_i : ((p - q : Euclidean.zeroSumHyperplane n) :
      EuclideanSpace ℝ (Fin (n + 1))) i = 0 := by
    rw [hpq_coord i]; simp only [↓reduceIte, hij]; dsimp only [t₀, s₀]; field_simp; ring
  have hpq_j : ((p - q : Euclidean.zeroSumHyperplane n) :
      EuclideanSpace ℝ (Fin (n + 1))) j = 0 := by
    rw [hpq_coord j]; simp only [hij.symm, ↓reduceIte]; dsimp only [t₀, s₀]; field_simp; ring
  have hpq_emb : ∀ r : Fin (n - 2 + 1),
      ((p - q : Euclidean.zeroSumHyperplane n) : EuclideanSpace ℝ (Fin (n + 1)))
        (doubleDeleteEmb n hn i j hij r) =
      (doubleDeleteProj n hn i j hij x : EuclideanSpace ℝ (Fin (n - 2 + 1))) r := fun r ↦ by
    rw [hpq_coord, coe_doubleDeleteProj_apply]
    simp only [doubleDeleteEmb_ne_left hn hij r, ↓reduceIte, doubleDeleteEmb_ne_right hn hij r]
    dsimp only [t₀, s₀]; field_simp; ring
  have hnorm_eq : ‖p - q‖ = ‖doubleDeleteProj n hn i j hij (x₁ - x₂)‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    change ‖((p - q : Euclidean.zeroSumHyperplane n) : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 =
      ‖(doubleDeleteProj n hn i j hij x : EuclideanSpace ℝ (Fin (n - 2 + 1)))‖ ^ 2
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hsum := sum_doubleDeleteEmb hn hij (fun k : Fin (n + 1) ↦
      (((p - q : Euclidean.zeroSumHyperplane n) : EuclideanSpace ℝ (Fin (n + 1))) k) ^ 2)
    simp_rw [hpq_emb, hpq_i, hpq_j] at hsum; linarith
  have hp_mem : p ∈ prismLine n x₁ i 0 := ⟨t₀, by simp [p]⟩
  have hq_mem : q ∈ prismLine n x₂ j 0 := ⟨s₀, by simp [q]⟩
  exact ⟨p, hp_mem, q, hq_mem, hnorm_eq, hpq_emb,
    (prismLine_skew_min_iff n x₁ x₂ i j 0 0 hp_mem hq_mem).2 ⟨hpq_i, hpq_j⟩⟩

/-- Minimal Euclidean distance between skew line families `L_i` and `L_j` (`i ≠ j`) in `H_n`. -/
noncomputable def skewLineMinDist (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i j : Fin (n + 1)) (hij : i ≠ j) : ℝ :=
  Euclidean.permutohedralLatticeDist (n - 2) (doubleDeleteProj n hn i j hij (u i - u j))

/-- Definitional unfolding of `skewLineMinDist`. -/
theorem skewLineMinDist_def (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    skewLineMinDist n hn u i j hij =
      Euclidean.permutohedralLatticeDist (n - 2)
        (doubleDeleteProj n hn i j hij (u i - u j)) := by rfl

/-- For any `a₁, a₂ ∈ A_n`, the minimal distance between `prismLine n (u i) i a₁` and
`prismLine n (u j) j a₂` (`i ≠ j`) is attained and equals `‖w + P‖` for some `P ∈ A*_{n-2}`. -/
theorem skewLineDist_mem_form (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i j : Fin (n + 1)) (hij : i ≠ j)
    (a₁ a₂ : Euclidean.rootLatticeA n) :
    (∃ p ∈ prismLine n (u i) i a₁, ∃ q ∈ prismLine n (u j) j a₂,
      ‖p - q‖ = sInf {d : ℝ | ∃ p' ∈ prismLine n (u i) i a₁,
        ∃ q' ∈ prismLine n (u j) j a₂, d = ‖p' - q'‖}) ∧
    ∃ P ∈ Euclidean.permutohedralLattice (n - 2),
      sInf {d : ℝ | ∃ p' ∈ prismLine n (u i) i a₁,
        ∃ q' ∈ prismLine n (u j) j a₂, d = ‖p' - q'‖} =
        ‖doubleDeleteProj n hn i j hij (u i - u j) + P‖ := by
  rw [prismLine_eq_zero_offset n (u i) i a₁, prismLine_eq_zero_offset n (u j) j a₂]
  obtain ⟨p, hp, q, hq, hnorm, -, hmin⟩ :=
    prismLine_pair_min_dist n hn (u i + a₁) (u j + a₂) i j hij
  have hglb : IsGLB {d : ℝ | ∃ p' ∈ prismLine n (u i + a₁) i 0,
      ∃ q' ∈ prismLine n (u j + a₂) j 0, d = ‖p' - q'‖} ‖p - q‖ :=
    ⟨by rintro _ ⟨p', hp', q', hq', rfl⟩; exact hmin p' hp' q' hq',
      fun b hb ↦ hb ⟨p, hp, q, hq, rfl⟩⟩
  have hsInf : sInf {d : ℝ | ∃ p' ∈ prismLine n (u i + a₁) i 0,
      ∃ q' ∈ prismLine n (u j + a₂) j 0, d = ‖p' - q'‖} = ‖p - q‖ :=
    hglb.csInf_eq ⟨_, ⟨p, hp, q, hq, rfl⟩⟩
  refine ⟨⟨p, hp, q, hq, hsInf.symm⟩,
    doubleDeleteProj n hn i j hij ((a₁ : Euclidean.zeroSumHyperplane n) - a₂),
    doubleDeleteProj_mem_permutohedralLattice n hn i j hij
      ((Euclidean.rootLatticeA n).sub_mem a₁.2 a₂.2), ?_⟩
  rw [hsInf, hnorm, ← map_add]; congr 2; module

private lemma doubleDeleteProj_sub_anchor_neg (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i j : Fin (n + 1)) (hij : i ≠ j)
    (a₁ : Euclidean.rootLatticeA n) (y : Euclidean.zeroSumHyperplane (n - 2))
    (ha₁ : doubleDeleteProj n hn i j hij a₁ = -y) :
    doubleDeleteProj n hn i j hij ((u i + (a₁ : Euclidean.zeroSumHyperplane n)) -
      (u j + ((0 : Euclidean.rootLatticeA n) : Euclidean.zeroSumHyperplane n))) =
      doubleDeleteProj n hn i j hij (u i - u j) - y := by
  rw [show (u i + (a₁ : Euclidean.zeroSumHyperplane n)) -
    (u j + ((0 : Euclidean.rootLatticeA n) : Euclidean.zeroSumHyperplane n)) =
    (u i - u j) + (a₁ : Euclidean.zeroSumHyperplane n) by
      simp only [ZeroMemClass.coe_zero, add_zero]; module, map_add, ha₁]; abel

/-- `skewLineMinDist n hn u i j hij` is the greatest lower bound of Euclidean distances between
points of `lineFamily n u i` and `lineFamily n u j`. -/
theorem skewLineMinDist_isGlb (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    IsGLB {d : ℝ | ∃ p ∈ lineFamily n u i, ∃ q ∈ lineFamily n u j, d = ‖p - q‖}
      (skewLineMinDist n hn u i j hij) := by
  set w : Euclidean.zeroSumHyperplane (n - 2) := doubleDeleteProj n hn i j hij (u i - u j)
  refine ⟨?_, ?_⟩
  · rintro d ⟨p, hp, q, hq, rfl⟩
    obtain ⟨a₁, t₁, rfl⟩ := mem_lineFamily_iff.1 hp
    obtain ⟨a₂, t₂, rfl⟩ := mem_lineFamily_iff.1 hq
    obtain ⟨p₀, hp₀, q₀, hq₀, hnorm, -, hmin⟩ :=
      prismLine_pair_min_dist n hn (u i + a₁) (u j + a₂) i j hij
    have hle := hnorm.symm.trans_le (hmin
      (u i + (a₁ : Euclidean.zeroSumHyperplane n) +
        t₁ • (Euclidean.permutohedralLatticeShortestVec n i : Euclidean.zeroSumHyperplane n))
      ⟨t₁, by simp⟩
      (u j + (a₂ : Euclidean.zeroSumHyperplane n) +
        t₂ • (Euclidean.permutohedralLatticeShortestVec n j : Euclidean.zeroSumHyperplane n))
      ⟨t₂, by simp⟩)
    have hsub_eq : doubleDeleteProj n hn i j hij
        ((u i + (a₁ : Euclidean.zeroSumHyperplane n)) -
          (u j + (a₂ : Euclidean.zeroSumHyperplane n))) =
        w - doubleDeleteProj n hn i j hij ((a₂ : Euclidean.zeroSumHyperplane n) - a₁) := by
      rw [← map_sub]; congr 1; module
    have hlat := doubleDeleteProj_mem_permutohedralLattice n hn i j hij
      ((Euclidean.rootLatticeA n).sub_mem a₂.2 a₁.2)
    rw [skewLineMinDist_def]
    exact (Euclidean.permutohedralLatticeDist_le_norm_sub (n - 2) w ⟨_, hlat⟩).trans
      (hsub_eq ▸ hle)
  · intro b hb
    rw [skewLineMinDist_def, Euclidean.permutohedralLatticeDist_def]
    refine le_csInf ⟨‖w - ((0 : Euclidean.permutohedralLattice (n - 2)) :
        Euclidean.zeroSumHyperplane (n - 2))‖, 0, Set.mem_univ _, rfl⟩ ?_
    rintro _ ⟨y, -, rfl⟩
    obtain ⟨a₁, ha₁⟩ := exists_rootLatticeA_doubleDeleteProj_eq n hn i j hij
      ((Euclidean.permutohedralLattice (n - 2)).neg_mem y.2)
    obtain ⟨p, hp, q, hq, hnorm, -, _⟩ :=
      prismLine_pair_min_dist n hn (u i + a₁) (u j + (0 : Euclidean.rootLatticeA n)) i j hij
    rw [← prismLine_eq_zero_offset] at hp hq
    have hbpq := hb ⟨p, Set.mem_iUnion.2 ⟨a₁, hp⟩, q, Set.mem_iUnion.2 ⟨0, hq⟩, rfl⟩
    rwa [hnorm, doubleDeleteProj_sub_anchor_neg n hn u i j hij a₁ y ha₁] at hbpq

/-- The minimal distance between `lineFamily n u i` and `lineFamily n u j` (`i ≠ j`) equals
`skewLineMinDist n hn u i j hij`. -/
theorem skewLineMinDist_eq_sInf (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    skewLineMinDist n hn u i j hij =
      sInf {d : ℝ | ∃ p ∈ lineFamily n u i, ∃ q ∈ lineFamily n u j, d = ‖p - q‖} :=
  ((skewLineMinDist_isGlb n hn u i j hij).csInf_eq
    ⟨_, ⟨_, Set.mem_iUnion.2 ⟨0, ⟨0, rfl⟩⟩, _, Set.mem_iUnion.2 ⟨0, ⟨0, rfl⟩⟩, rfl⟩⟩).symm

/-- Attainment of `skewLineMinDist` by points in `lineFamily n u i` and `lineFamily n u j`. -/
theorem exists_mem_lineFamily_dist_eq_skewLineMinDist (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    ∃ p ∈ lineFamily n u i, ∃ q ∈ lineFamily n u j,
      ‖p - q‖ = skewLineMinDist n hn u i j hij := by
  set w : Euclidean.zeroSumHyperplane (n - 2) := doubleDeleteProj n hn i j hij (u i - u j)
  obtain ⟨y, hy⟩ := Euclidean.exists_mem_permutohedralLattice_norm_sub_eq (n - 2) w
  obtain ⟨a₁, ha₁⟩ := exists_rootLatticeA_doubleDeleteProj_eq n hn i j hij
    ((Euclidean.permutohedralLattice (n - 2)).neg_mem y.2)
  obtain ⟨p, hp, q, hq, hnorm, -, _⟩ :=
    prismLine_pair_min_dist n hn (u i + a₁) (u j + (0 : Euclidean.rootLatticeA n)) i j hij
  rw [← prismLine_eq_zero_offset] at hp hq
  refine ⟨p, Set.mem_iUnion.2 ⟨a₁, hp⟩, q, Set.mem_iUnion.2 ⟨0, hq⟩, ?_⟩
  rw [hnorm, doubleDeleteProj_sub_anchor_neg n hn u i j hij a₁ y ha₁, hy, skewLineMinDist_def]

/-! ### 3. Covering-radius bound and deep-hole optimality -/

private lemma dim_sub_two_mul_eq (n : ℕ) (hn : 2 ≤ n) :
    ((n - 2 : ℕ) : ℝ) * (((n - 2 : ℕ) : ℝ) + 2) / (12 * (((n - 2 : ℕ) : ℝ) + 1)) =
      (n : ℝ) * ((n : ℝ) - 2) / (12 * ((n : ℝ) - 1)) := by
  have hn2R : ((n - 2 : ℕ) : ℝ) + 2 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
  rw [show ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 by linarith]; ring

/-- For `i ≠ j` and `n ≥ 2`, `skewLineMinDist n hn u i j hij ≤ √(n(n - 2) / (12(n - 1)))`. -/
theorem skewLineMinDist_le (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    skewLineMinDist n hn u i j hij ≤ Real.sqrt ((n : ℝ) * (n - 2) / (12 * (n - 1))) := by
  rw [skewLineMinDist_def, ← dim_sub_two_mul_eq n hn]
  exact Euclidean.permutohedralLatticeDist_le (n - 2) _

/-- For `i ≠ j` and `n ≥ 2`, `skewLineMinDist n hn u i j hij = √(n(n - 2) / (12(n - 1)))` holds
iff the coordinates of `u^{(i)} - u^{(j)}` other than the `i`-th and `j`-th are uniform
modulo `1`. -/
theorem skewLineMinDist_eq_iff (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    skewLineMinDist n hn u i j hij = Real.sqrt ((n : ℝ) * (n - 2) / (12 * (n - 1))) ↔
      Euclidean.IsUniformModOne
        (fun k : {k : Fin (n + 1) // k ≠ i ∧ k ≠ j} ↦
          (u i : EuclideanSpace ℝ (Fin (n + 1))) k.1 -
            (u j : EuclideanSpace ℝ (Fin (n + 1))) k.1) := by
  rw [skewLineMinDist_def, ← dim_sub_two_mul_eq n hn, Euclidean.permutohedralLatticeDist_eq_iff]
  let c : ℝ :=
    (((u i - u j : Euclidean.zeroSumHyperplane n) : EuclideanSpace ℝ (Fin (n + 1))) i +
      ((u i - u j : Euclidean.zeroSumHyperplane n) : EuclideanSpace ℝ (Fin (n + 1))) j) /
      ((n : ℝ) - 1)
  let e := doubleDeleteEquiv hn hij
  let f : {k : Fin (n + 1) // k ≠ i ∧ k ≠ j} → ℝ := fun k ↦
    (u i : EuclideanSpace ℝ (Fin (n + 1))) k.1 - (u j : EuclideanSpace ℝ (Fin (n + 1))) k.1
  have hfun :
      (doubleDeleteProj n hn i j hij (u i - u j) : EuclideanSpace ℝ (Fin (n - 2 + 1))) =
        fun r ↦ (f ∘ e) r + c := by
    ext r; simp [f, e, c]; ring
  rw [hfun]
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comp_equiv e).add_const c⟩
  have hfeq : ((fun r ↦ (f ∘ e) r + c - c) ∘ e.symm) = f := by ext k; simp
  simpa only [hfeq] using (h.sub_const c).comp_equiv e.symm

end SkewLineDistance

end Papers.arxiv_2408_07112

end
