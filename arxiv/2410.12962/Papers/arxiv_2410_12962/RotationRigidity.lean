module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Gustavo Moreira, Jinghua Xi and
   Yiwei Zhang, "Graphs of continuous but non-affine functions are never self-similar",
   arXiv:2410.12962 (v1), https://arxiv.org/abs/2410.12962v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2410_12962.MinimalCover
public import Papers.arxiv_2410_12962.SelfSimilarDefs

import TauCeti.Geometry.Sphere.Circle

/-!
# Rotation Rigidity for Planar Self-Similar Function Graphs

Formalization of Section 2 (`cor:fullcircle`) and Section 3.2 (`prop:rigidrotation`,
`lem:containarc`, `completementofimage`, `equ:forward`, `equ:backward`) of
C. G. Moreira, J. Xi, and Y. Zhang,
*Graphs of continuous but non-affine functions are never self-similar* (`arXiv:2410.12962`),
together with the `O(2)` finite-rotation consequences for arbitrary linear isometries:

1. **Irrational circle arc covering (`cor_fullcircle`)**: forward iterates of any circle arc under
   an irrational clockwise rotation cover the full planar unit circle.
2. **Direction image `Φ(G \ {p*})` (`similitudeFixedPoint_mem_functionGraphOn`,
   `directionImage_subset_planeUnitCircle`, `northPole_not_mem_directionImage`,
   `southPole_not_mem_directionImage`, `ortho_image_directionImage_subset`,
   `ortho_symm_image_compl_directionImage_subset`)**: the direction map `p ↦ (p - p*) / ‖p - p*‖`
   from the similitude fixed point maps `G \ {p*}` into `S¹ \ {N, S}`, is forward invariant under
   `O`, and its complement in `S¹` is backward invariant under `O.symm`.
3. **Hemisphere homeomorphisms and arc extraction (`rightHemisphere`, `leftHemisphere`,
   `rightHemisphereHomeomorphIoo`, `leftHemisphereHomeomorphIoo`,
   `directionMap_leftBranch_subset_leftHemisphere`,
   `directionMap_rightBranch_subset_rightHemisphere`,
   `exists_isCircleArc_subset_of_isPreconnected_rightHemisphere`,
   `exists_isCircleArc_subset_of_isPreconnected_leftHemisphere`,
   `subsingleton_directionBranches_of_no_isCircleArc`)**: explicit homeomorphisms of the left and
   right open hemispheres of `S¹` with `(-1, 1)` yield arc extraction from any preconnected subset
   with two distinct points, forcing each branch of `Φ(G \ {p*})` to be a subsingleton when no
   circle arc is contained in the direction image.
4. **Erratum counterexample and repaired arc-containment lemma (`erratum_containarc_v_shape`,
   `lem_containarc_repaired`)**: disproof of the unguarded statement of `lem:containarc` via the
   V-shaped function `f x = |x - 1/2|` with identity rotation, and the repaired lemma assuming
   `planarClockRot θ ≠ .refl ℝ (EuclideanSpace ℝ (Fin 2))`.
5. **Rotation rigidity (`prop_rigidrotation`)**: any contracting rotation similitude mapping a
   continuous function graph on `[0, 1]` into itself has orthogonal part `.refl` or `.neg`.
6. **`O(2)` rigidity consequences (`eq_refl_or_neg_of_det_eq_one`,
   `exists_pair_ortho_covering_wordOrtho`)**: orientation-preserving similitudes preserving the
   graph are `±I`, and word orthogonal parts of an arbitrary `O(2)` graph IFS lie in at most four
   elements `{I, -I, R, R ∘ (-I)}`.

## Main declarations

* `Papers.arxiv_2410_12962.cor_fullcircle`
* `Papers.arxiv_2410_12962.similitudeFixedPoint_mem_functionGraphOn`
* `Papers.arxiv_2410_12962.directionImage_subset_planeUnitCircle`
* `Papers.arxiv_2410_12962.northPole_not_mem_directionImage`
* `Papers.arxiv_2410_12962.southPole_not_mem_directionImage`
* `Papers.arxiv_2410_12962.ortho_image_directionImage_subset`
* `Papers.arxiv_2410_12962.ortho_symm_image_compl_directionImage_subset`
* `Papers.arxiv_2410_12962.rightHemisphere`
* `Papers.arxiv_2410_12962.leftHemisphere`
* `Papers.arxiv_2410_12962.rightHemisphereHomeomorphIoo`
* `Papers.arxiv_2410_12962.leftHemisphereHomeomorphIoo`
* `Papers.arxiv_2410_12962.directionMap_leftBranch_subset_leftHemisphere`
* `Papers.arxiv_2410_12962.directionMap_rightBranch_subset_rightHemisphere`
* `Papers.arxiv_2410_12962.exists_isCircleArc_subset_of_isPreconnected_rightHemisphere`
* `Papers.arxiv_2410_12962.exists_isCircleArc_subset_of_isPreconnected_leftHemisphere`
* `Papers.arxiv_2410_12962.directionImage_eq_union_branches`
* `Papers.arxiv_2410_12962.subsingleton_directionBranches_of_no_isCircleArc`
* `Papers.arxiv_2410_12962.isCircleArc_infinite`
* `Papers.arxiv_2410_12962.erratum_containarc_v_shape`
* `Papers.arxiv_2410_12962.lem_containarc_repaired`
* `Papers.arxiv_2410_12962.prop_rigidrotation`
* `Papers.arxiv_2410_12962.eq_refl_or_neg_of_det_eq_one`
* `Papers.arxiv_2410_12962.exists_pair_ortho_covering_wordOrtho`

## Source correspondence

* `main.tex`:
  - `\label{cor:fullcircle}` (lines 957–962): `Papers.arxiv_2410_12962.cor_fullcircle`.
  - `\label{completementofimage}` (lines 1069–1071):
    `Papers.arxiv_2410_12962.directionImage_subset_planeUnitCircle`,
    `Papers.arxiv_2410_12962.northPole_not_mem_directionImage`,
    `Papers.arxiv_2410_12962.southPole_not_mem_directionImage`.
  - `\label{equ:forward}` (lines 1081–1083):
    `Papers.arxiv_2410_12962.ortho_image_directionImage_subset`.
  - `\label{equ:backward}` (lines 1330–1332):
    `Papers.arxiv_2410_12962.ortho_symm_image_compl_directionImage_subset`.
  - `\label{lem:containarc}` (lines 1088–1105):
    `Papers.arxiv_2410_12962.erratum_containarc_v_shape`,
    `Papers.arxiv_2410_12962.lem_containarc_repaired`.
  - `\label{prop:rigidrotation}` (lines 1054–1061):
    `Papers.arxiv_2410_12962.prop_rigidrotation`,
    `Papers.arxiv_2410_12962.eq_refl_or_neg_of_det_eq_one`,
    `Papers.arxiv_2410_12962.exists_pair_ortho_covering_wordOrtho`.
-/

public section

open Filter Set
open scoped Real

namespace Papers.arxiv_2410_12962

private lemma fin2_ext {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-! ### Section 1: Irrational Rotation Circle Covering (`cor:fullcircle`) -/

section FullCircle

/-- Forward iterates of any circle arc `J` under an irrational clockwise rotation
`planarClockRot θ` cover the entire planar unit circle `planeUnitCircle`. -/
theorem cor_fullcircle {θ : ℝ} (hθ : Irrational (θ / (2 * π)))
    {J : Set (EuclideanSpace ℝ (Fin 2))} (hJ : IsCircleArc J) :
    (⋃ i : ℕ, (planarClockRot θ)^[i] '' J) = planeUnitCircle := by
  rw [isCircleArc_iff, planeUnitCircle_def] at hJ
  rw [planeUnitCircle_def]
  simp_rw [planarClockRot_def]
  exact irrational_planarRot_iUnion_eq_sphere hθ hJ.1 hJ.2.1 hJ.2.2.nonempty

end FullCircle

/-! ### Section 2: Fixed Point and Direction Image API -/

section DirectionImage

/-- If a contracting similitude `S` maps the graph of a continuous function `f` on `[0, 1]` into
itself, then its unique fixed point lies on that graph. -/
theorem similitudeFixedPoint_mem_functionGraphOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1))
    {S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hS : IsContractingSimilitude S)
    (hSG : S '' functionGraphOn f (Set.Icc 0 1) ⊆ functionGraphOn f (Set.Icc 0 1)) :
    similitudeFixedPoint hS ∈ functionGraphOn f (Set.Icc 0 1) :=
  similitudeFixedPoint_mem_of_mapsTo hS (isClosed_functionGraphOn isClosed_Icc hf)
    (nonempty_functionGraphOn (nonempty_Icc.mpr zero_le_one))
    (Set.mapsTo_iff_image_subset.mpr hSG)

/-- The image of `K \ {p₀}` under `directionMap p₀` is contained in `planeUnitCircle`. -/
theorem directionImage_subset_planeUnitCircle {p₀ : EuclideanSpace ℝ (Fin 2)}
    {K : Set (EuclideanSpace ℝ (Fin 2))} :
    directionMap p₀ '' (K \ {p₀}) ⊆ planeUnitCircle := by
  rintro _ ⟨p, ⟨_, hpne⟩, rfl⟩
  exact directionMap_mem_planeUnitCircle (mem_singleton_iff.not.mp hpne)

/-- The north pole `northPole` never lies in the direction image of a function graph from a
graph base point `p₀`. -/
theorem northPole_not_mem_directionImage {f : ℝ → ℝ} {I : Set ℝ}
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ functionGraphOn f I) :
    northPole ∉ directionMap p₀ '' (functionGraphOn f I \ {p₀}) := by
  rintro ⟨p, ⟨hp, _⟩, hpeq⟩
  exact directionMap_ne_northPole_of_functionGraphOn hp₀ hp hpeq

/-- The south pole `southPole` never lies in the direction image of a function graph from a
graph base point `p₀`. -/
theorem southPole_not_mem_directionImage {f : ℝ → ℝ} {I : Set ℝ}
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ functionGraphOn f I) :
    southPole ∉ directionMap p₀ '' (functionGraphOn f I \ {p₀}) := by
  rintro ⟨p, ⟨hp, _⟩, hpeq⟩
  exact directionMap_ne_southPole_of_functionGraphOn hp₀ hp hpeq

/-- Forward invariance of `directionMap p₀ '' (K \ {p₀})` under `O` when
`contractingSimilitude r O b` fixes `p₀` and maps `K` into `K`. -/
theorem ortho_image_directionImage_subset {K : Set (EuclideanSpace ℝ (Fin 2))}
    {r : ℝ} (hr0 : 0 < r)
    {O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    {b p₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : contractingSimilitude r O b p₀ = p₀)
    (hSK : contractingSimilitude r O b '' K ⊆ K) :
    O '' (directionMap p₀ '' (K \ {p₀})) ⊆ directionMap p₀ '' (K \ {p₀}) := by
  rintro _ ⟨_, ⟨p, ⟨hpK, hpne⟩, rfl⟩, rfl⟩
  have hpne' : p ≠ p₀ := mem_singleton_iff.not.mp hpne
  have hSpK : contractingSimilitude r O b p ∈ K := hSK (mem_image_of_mem _ hpK)
  have hSpne : contractingSimilitude r O b p ≠ p₀ := fun heq ↦ by
    have hdist : |r| * dist p p₀ = 0 := by
      rw [← dist_contractingSimilitude r O b p p₀, heq, hp₀, dist_self]
    exact hpne' (dist_eq_zero.mp ((mul_eq_zero.mp hdist).resolve_left (abs_pos.mpr hr0.ne').ne'))
  refine ⟨contractingSimilitude r O b p, ⟨hSpK, mem_singleton_iff.not.mpr hSpne⟩, ?_⟩
  rw [← hp₀, directionMap_contractingSimilitude hr0 O b p₀ p, hp₀]

/-- Backward invariance of `planeUnitCircle \ directionMap p₀ '' (K \ {p₀})` under `O.symm`
when `contractingSimilitude r O b` fixes `p₀` and maps `K` into `K`. -/
theorem ortho_symm_image_compl_directionImage_subset {K : Set (EuclideanSpace ℝ (Fin 2))}
    {r : ℝ} (hr0 : 0 < r)
    {O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    {b p₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : contractingSimilitude r O b p₀ = p₀)
    (hSK : contractingSimilitude r O b '' K ⊆ K) :
    O.symm '' (planeUnitCircle \ directionMap p₀ '' (K \ {p₀})) ⊆
      planeUnitCircle \ directionMap p₀ '' (K \ {p₀}) := by
  rintro _ ⟨y, ⟨hy_circle, hy_not⟩, rfl⟩
  refine ⟨?_, fun hmem ↦ ?_⟩
  · rw [mem_planeUnitCircle_iff, O.symm.norm_map]
    exact mem_planeUnitCircle_iff.mp hy_circle
  · exact hy_not (ortho_image_directionImage_subset hr0 hp₀ hSK
      ⟨O.symm y, hmem, O.apply_symm_apply y⟩)

private lemma iterate_ortho_mem_directionImage {K : Set (EuclideanSpace ℝ (Fin 2))}
    {r : ℝ} (hr0 : 0 < r)
    {O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    {b p₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : contractingSimilitude r O b p₀ = p₀)
    (hSK : contractingSimilitude r O b '' K ⊆ K)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ directionMap p₀ '' (K \ {p₀})) (i : ℕ) :
    O^[i] u ∈ directionMap p₀ '' (K \ {p₀}) := by
  induction i with
  | zero => exact hu
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ortho_image_directionImage_subset hr0 hp₀ hSK (mem_image_of_mem O ih)

private lemma iterate_ortho_symm_mem_compl_directionImage {K : Set (EuclideanSpace ℝ (Fin 2))}
    {r : ℝ} (hr0 : 0 < r)
    {O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    {b p₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : contractingSimilitude r O b p₀ = p₀)
    (hSK : contractingSimilitude r O b '' K ⊆ K)
    {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ planeUnitCircle \ directionMap p₀ '' (K \ {p₀})) (i : ℕ) :
    O.symm^[i] u ∈ planeUnitCircle \ directionMap p₀ '' (K \ {p₀}) := by
  induction i with
  | zero => exact hu
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ortho_symm_image_compl_directionImage_subset hr0 hp₀ hSK (mem_image_of_mem O.symm ih)

private lemma directionImage_nonempty_of_Icc {f : ℝ → ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} :
    (directionMap p₀ '' (functionGraphOn f (Set.Icc 0 1) \ {p₀})).Nonempty := by
  let q₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, f 0]
  let q₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, f 1]
  have hq₀ : q₀ ∈ functionGraphOn f (Set.Icc 0 1) :=
    mem_functionGraphOn_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, by simp [q₀]⟩
  have hq₁ : q₁ ∈ functionGraphOn f (Set.Icc 0 1) :=
    mem_functionGraphOn_iff.mpr ⟨⟨zero_le_one, le_rfl⟩, by simp [q₁]⟩
  have hqne : q₀ ≠ q₁ := fun h ↦ by
    have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp [q₀, q₁] at h0
  by_cases h0 : q₀ = p₀
  · exact ⟨directionMap p₀ q₁, q₁, ⟨hq₁, mem_singleton_iff.not.mpr (h0 ▸ hqne.symm)⟩, rfl⟩
  · exact ⟨directionMap p₀ q₀, q₀, ⟨hq₀, mem_singleton_iff.not.mpr h0⟩, rfl⟩

end DirectionImage

/-! ### Section 3: Hemisphere Homeomorphisms and Arc Extraction -/

section Hemispheres

/-- The open right hemisphere `{u ∈ planeUnitCircle | 0 < u 0}` of `planeUnitCircle`. -/
def rightHemisphere : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | u ∈ planeUnitCircle ∧ 0 < u 0}

/-- Definitional unfolding of `Papers.arxiv_2410_12962.rightHemisphere`. -/
theorem rightHemisphere_def :
    rightHemisphere = {u : EuclideanSpace ℝ (Fin 2) | u ∈ planeUnitCircle ∧ 0 < u 0} := by rfl

@[simp, grind =]
theorem mem_rightHemisphere_iff {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ rightHemisphere ↔ u ∈ planeUnitCircle ∧ 0 < u 0 := by rfl

/-- The open left hemisphere `{u ∈ planeUnitCircle | u 0 < 0}` of `planeUnitCircle`. -/
def leftHemisphere : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | u ∈ planeUnitCircle ∧ u 0 < 0}

/-- Definitional unfolding of `Papers.arxiv_2410_12962.leftHemisphere`. -/
theorem leftHemisphere_def :
    leftHemisphere = {u : EuclideanSpace ℝ (Fin 2) | u ∈ planeUnitCircle ∧ u 0 < 0} := by rfl

@[simp, grind =]
theorem mem_leftHemisphere_iff {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ leftHemisphere ↔ u ∈ planeUnitCircle ∧ u 0 < 0 := by rfl

private lemma signed_sphere_coord_mem_Ioo (s : ℝ) {u : EuclideanSpace ℝ (Fin 2)}
    (hu_circle : u ∈ planeUnitCircle) (hu_sign : 0 < s * u 0) :
    u 1 ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hcoord : u 0 ^ 2 + u 1 ^ 2 = 1 := mem_planeUnitCircle_iff_coord.mp hu_circle
  have hu0_ne : u 0 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hu_sign; exact lt_irrefl 0 hu_sign
  have hsq_lt : u 1 ^ 2 < 1 := by nlinarith [sq_pos_iff.mpr hu0_ne]
  have habs : |u 1| < 1 := by
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt (u 1 ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
      _ = 1 := Real.sqrt_one
  exact abs_lt.mp habs

private lemma signed_sphere_fst_eq {s : ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (hs : s = 1 ∨ s = -1) (hu_circle : u ∈ planeUnitCircle) (hu_sign : 0 < s * u 0) :
    u 0 = s * Real.sqrt (1 - u 1 ^ 2) := by
  have hcoord : u 0 ^ 2 + u 1 ^ 2 = 1 := mem_planeUnitCircle_iff_coord.mp hu_circle
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsu_sq : (s * u 0) ^ 2 = 1 - u 1 ^ 2 := by
    calc (s * u 0) ^ 2 = s ^ 2 * u 0 ^ 2 := by ring
      _ = 1 - u 1 ^ 2 := by rw [hs_sq]; linarith
  have hsqrt : s * u 0 = Real.sqrt (1 - u 1 ^ 2) := by rw [← hsu_sq, Real.sqrt_sq hu_sign.le]
  calc u 0 = s ^ 2 * u 0 := by rw [hs_sq, one_mul]
    _ = s * (s * u 0) := by ring
    _ = s * Real.sqrt (1 - u 1 ^ 2) := by rw [hsqrt]

private lemma signed_vec_mem_circle {s y : ℝ} (hs : s = 1 ∨ s = -1)
    (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    (!₂[s * Real.sqrt (1 - y ^ 2), y] : EuclideanSpace ℝ (Fin 2)) ∈ planeUnitCircle ∧
      0 < s * (!₂[s * Real.sqrt (1 - y ^ 2), y] : EuclideanSpace ℝ (Fin 2)) 0 := by
  have hy2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [mem_planeUnitCircle_iff_coord]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (s * Real.sqrt (1 - y ^ 2)) ^ 2 + y ^ 2
        = s ^ 2 * (Real.sqrt (1 - y ^ 2)) ^ 2 + y ^ 2 := by ring
      _ = 1 * (1 - y ^ 2) + y ^ 2 := by rw [hs_sq, Real.sq_sqrt hy2.le]
      _ = 1 := by ring
  · simp only [Matrix.cons_val_zero]
    calc 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr hy2
      _ = s ^ 2 * Real.sqrt (1 - y ^ 2) := by rw [hs_sq, one_mul]
      _ = s * (s * Real.sqrt (1 - y ^ 2)) := by ring

private lemma toLp_fin2_eq_lincomb (x y : ℝ) :
    !₂[x, y] = x • !₂[(1 : ℝ), 0] + y • !₂[(0 : ℝ), 1] :=
  fin2_ext (by simp) (by simp)

private lemma continuous_signed_vec (s : ℝ) :
    Continuous (fun y : ℝ ↦ (!₂[s * Real.sqrt (1 - y ^ 2), y] : EuclideanSpace ℝ (Fin 2))) := by
  have hfun : (fun y : ℝ ↦ (!₂[s * Real.sqrt (1 - y ^ 2), y] : EuclideanSpace ℝ (Fin 2))) =
      fun y : ℝ ↦ (s * Real.sqrt (1 - y ^ 2)) • !₂[(1 : ℝ), 0] + y • !₂[(0 : ℝ), 1] :=
    funext fun y ↦ toLp_fin2_eq_lincomb (s * Real.sqrt (1 - y ^ 2)) y
  rw [hfun]
  have hsqrt : Continuous (fun y : ℝ ↦ s * Real.sqrt (1 - y ^ 2)) :=
    continuous_const.mul (continuous_const.sub (continuous_id.pow 2)).sqrt
  exact (hsqrt.smul continuous_const).add (continuous_id.smul continuous_const)

/-- Explicit homeomorphism between the open right hemisphere `rightHemisphere` and `(-1, 1)`
given by `u ↦ u 1` and `y ↦ !₂[√(1 - y ^ 2), y]`. -/
noncomputable def rightHemisphereHomeomorphIoo :
    rightHemisphere ≃ₜ Set.Ioo (-1 : ℝ) 1 where
  toFun u := ⟨u.1 1, signed_sphere_coord_mem_Ioo 1
    (mem_rightHemisphere_iff.mp u.2).1 (by simpa using (mem_rightHemisphere_iff.mp u.2).2)⟩
  invFun y := ⟨!₂[Real.sqrt (1 - y.1 ^ 2), y.1], by
    have hv := signed_vec_mem_circle (Or.inl rfl) y.2
    simp only [one_mul] at hv
    exact mem_rightHemisphere_iff.mpr hv⟩
  left_inv u := by
    apply Subtype.ext
    refine fin2_ext ?_ (by simp)
    have h := signed_sphere_fst_eq (Or.inl rfl) (mem_rightHemisphere_iff.mp u.2).1
      (by simpa using (mem_rightHemisphere_iff.mp u.2).2)
    simpa using h.symm
  right_inv y := by ext; simp
  continuous_toFun :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have hfn : (fun y : Set.Ioo (-1 : ℝ) 1 ↦
        (!₂[Real.sqrt (1 - y.1 ^ 2), y.1] : EuclideanSpace ℝ (Fin 2))) =
        (fun y : ℝ ↦ (!₂[1 * Real.sqrt (1 - y ^ 2), y] : EuclideanSpace ℝ (Fin 2))) ∘
          Subtype.val :=
      funext fun y ↦ by simp
    have hcont : Continuous (fun y : Set.Ioo (-1 : ℝ) 1 ↦
        (!₂[Real.sqrt (1 - y.1 ^ 2), y.1] : EuclideanSpace ℝ (Fin 2))) := by
      rw [hfn]
      exact (continuous_signed_vec 1).comp continuous_subtype_val
    exact hcont.subtype_mk _

@[simp]
theorem rightHemisphereHomeomorphIoo_apply (u : rightHemisphere) :
    (rightHemisphereHomeomorphIoo u : ℝ) = u.1 1 := by rfl

@[simp]
theorem rightHemisphereHomeomorphIoo_symm_apply (y : Set.Ioo (-1 : ℝ) 1) :
    ((rightHemisphereHomeomorphIoo.symm y : rightHemisphere) : EuclideanSpace ℝ (Fin 2)) =
      !₂[Real.sqrt (1 - y.1 ^ 2), y.1] := by rfl

/-- Explicit homeomorphism between the open left hemisphere `leftHemisphere` and `(-1, 1)`
given by `u ↦ u 1` and `y ↦ !₂[-√(1 - y ^ 2), y]`. -/
noncomputable def leftHemisphereHomeomorphIoo :
    leftHemisphere ≃ₜ Set.Ioo (-1 : ℝ) 1 where
  toFun u := ⟨u.1 1, signed_sphere_coord_mem_Ioo (-1)
    (mem_leftHemisphere_iff.mp u.2).1 (by linarith [(mem_leftHemisphere_iff.mp u.2).2])⟩
  invFun y := ⟨!₂[-Real.sqrt (1 - y.1 ^ 2), y.1], by
    have hv := signed_vec_mem_circle (Or.inr rfl) y.2
    simp only [neg_mul, one_mul, Matrix.cons_val_zero, Left.neg_pos_iff] at hv ⊢
    exact mem_leftHemisphere_iff.mpr hv⟩
  left_inv u := by
    apply Subtype.ext
    refine fin2_ext ?_ (by simp)
    have h := signed_sphere_fst_eq (Or.inr rfl) (mem_leftHemisphere_iff.mp u.2).1
      (by linarith [(mem_leftHemisphere_iff.mp u.2).2])
    simpa [neg_mul, one_mul] using h.symm
  right_inv y := by ext; simp
  continuous_toFun :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have hfn : (fun y : Set.Ioo (-1 : ℝ) 1 ↦
        (!₂[-Real.sqrt (1 - y.1 ^ 2), y.1] : EuclideanSpace ℝ (Fin 2))) =
        (fun y : ℝ ↦ (!₂[(-1) * Real.sqrt (1 - y ^ 2), y] : EuclideanSpace ℝ (Fin 2))) ∘
          Subtype.val :=
      funext fun y ↦ by simp
    have hcont : Continuous (fun y : Set.Ioo (-1 : ℝ) 1 ↦
        (!₂[-Real.sqrt (1 - y.1 ^ 2), y.1] : EuclideanSpace ℝ (Fin 2))) := by
      rw [hfn]
      exact (continuous_signed_vec (-1)).comp continuous_subtype_val
    exact hcont.subtype_mk _

@[simp]
theorem leftHemisphereHomeomorphIoo_apply (u : leftHemisphere) :
    (leftHemisphereHomeomorphIoo u : ℝ) = u.1 1 := by rfl

@[simp]
theorem leftHemisphereHomeomorphIoo_symm_apply (y : Set.Ioo (-1 : ℝ) 1) :
    ((leftHemisphereHomeomorphIoo.symm y : leftHemisphere) : EuclideanSpace ℝ (Fin 2)) =
      !₂[-Real.sqrt (1 - y.1 ^ 2), y.1] := by rfl

/-- Points on the left branch `[0, p₀ 0)` of the graph map into `leftHemisphere`. -/
theorem directionMap_leftBranch_subset_leftHemisphere {f : ℝ → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin 2)} :
    directionMap p₀ '' functionGraphOn f (Set.Ico 0 (p₀ 0)) ⊆ leftHemisphere := by
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_functionGraphOn_iff] at hp
  have hp0_lt : p 0 < p₀ 0 := hp.1.2
  have hpne : p ≠ p₀ := fun heq ↦ hp0_lt.ne (congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq)
  rw [mem_leftHemisphere_iff]
  refine ⟨directionMap_mem_planeUnitCircle hpne, ?_⟩
  rw [directionMap_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have hnorm_pos : 0 < ‖p - p₀‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hpne))
  exact mul_neg_of_pos_of_neg hnorm_pos (sub_neg.mpr hp0_lt)

/-- Points on the right branch `(p₀ 0, 1]` of the graph map into `rightHemisphere`. -/
theorem directionMap_rightBranch_subset_rightHemisphere {f : ℝ → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin 2)} :
    directionMap p₀ '' functionGraphOn f (Set.Ioc (p₀ 0) 1) ⊆ rightHemisphere := by
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_functionGraphOn_iff] at hp
  have hp0_gt : p₀ 0 < p 0 := hp.1.1
  have hpne : p ≠ p₀ :=
    fun heq ↦ hp0_gt.ne' (congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq)
  rw [mem_rightHemisphere_iff]
  refine ⟨directionMap_mem_planeUnitCircle hpne, ?_⟩
  rw [directionMap_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have hnorm_pos : 0 < ‖p - p₀‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hpne))
  exact mul_pos hnorm_pos (sub_pos.mpr hp0_gt)

private lemma exists_isCircleArc_subset_of_isPreconnected_signedHemisphere
    (s : ℝ) (hs : s = 1 ∨ s = -1) {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC_sub : C ⊆ {u | u ∈ planeUnitCircle ∧ 0 < s * u 0})
    (hC_pre : IsPreconnected C) {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v) :
    ∃ J : Set (EuclideanSpace ℝ (Fin 2)), IsCircleArc J ∧ J ⊆ C := by
  have hu_mem := hC_sub hu
  have hv_mem := hC_sub hv
  have huv1 : u 1 ≠ v 1 := fun h1 ↦ huv (fin2_ext
    (by rw [signed_sphere_fst_eq hs hu_mem.1 hu_mem.2,
      signed_sphere_fst_eq hs hv_mem.1 hv_mem.2, h1]) h1)
  let a : ℝ := min (u 1) (v 1)
  let b : ℝ := max (u 1) (v 1)
  have hab : a < b := min_lt_max.mpr huv1
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun y ↦ !₂[s * Real.sqrt (1 - y ^ 2), y]
  let J : Set (EuclideanSpace ℝ (Fin 2)) := γ '' Set.Ioo a b
  have hu_Ioo := signed_sphere_coord_mem_Ioo s hu_mem.1 hu_mem.2
  have hv_Ioo := signed_sphere_coord_mem_Ioo s hv_mem.1 hv_mem.2
  have hIoo_sub : Set.Ioo a b ⊆ Set.Ioo (-1 : ℝ) 1 := fun y hy ↦
    ⟨lt_of_le_of_lt (le_min hu_Ioo.1.le hv_Ioo.1.le) hy.1,
     lt_of_lt_of_le hy.2 (max_le hu_Ioo.2.le hv_Ioo.2.le)⟩
  have hproj_pre : IsPreconnected ((fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) '' C) :=
    hC_pre.image _ (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousOn
  have ha_mem : a ∈ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) '' C := by
    rcases le_total (u 1) (v 1) with hle | hle
    · rw [show a = u 1 from min_eq_left hle]; exact ⟨u, hu, rfl⟩
    · rw [show a = v 1 from min_eq_right hle]; exact ⟨v, hv, rfl⟩
  have hb_mem : b ∈ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) '' C := by
    rcases le_total (u 1) (v 1) with hle | hle
    · rw [show b = v 1 from max_eq_right hle]; exact ⟨v, hv, rfl⟩
    · rw [show b = u 1 from max_eq_left hle]; exact ⟨u, hu, rfl⟩
  have hIcc_sub := hproj_pre.Icc_subset ha_mem hb_mem
  have hJ_sub_hem : J ⊆ {w | w ∈ planeUnitCircle ∧ 0 < s * w 0} := by
    rintro _ ⟨y, hy, rfl⟩
    exact signed_vec_mem_circle hs (hIoo_sub hy)
  have hJ_sub_C : J ⊆ C := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨w, hwC, hw1⟩ := hIcc_sub (Ioo_subset_Icc_self hy)
    have hw_mem := hC_sub hwC
    have hw1' : w 1 = y := hw1
    have hγ_eq : γ y = w := fin2_ext
      (by simp only [γ, Matrix.cons_val_zero]; rw [signed_sphere_fst_eq hs hw_mem.1 hw_mem.2, hw1'])
      (by simp only [γ, Matrix.cons_val_one]; exact hw1'.symm)
    rwa [hγ_eq]
  refine ⟨J, ?_, hJ_sub_C⟩
  rw [isCircleArc_iff]
  refine ⟨fun w hw ↦ (hJ_sub_hem hw).1, ?_, ?_⟩
  · let U : Set (EuclideanSpace ℝ (Fin 2)) := {w | 0 < s * w 0 ∧ a < w 1 ∧ w 1 < b}
    have hU_open : IsOpen U :=
      (isOpen_Ioi.preimage (continuous_const.mul
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))).inter
        ((isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).inter
          (isOpen_Iio.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)))
    have hpre_eq : (Subtype.val : planeUnitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' J =
        Subtype.val ⁻¹' U := by
      ext ⟨w, hw⟩
      simp only [mem_preimage, U, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy, hyw⟩
        have hmem : γ y ∈ {u | u ∈ planeUnitCircle ∧ 0 < s * u 0} :=
          signed_vec_mem_circle hs (hIoo_sub hy)
        rw [hyw] at hmem
        have hw1 : w 1 = y := by
          have hcon := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hyw
          simpa [γ] using hcon.symm
        exact ⟨hmem.2, hw1 ▸ hy⟩
      · rintro ⟨hw_sign, hw_a, hw_b⟩
        refine ⟨w 1, ⟨hw_a, hw_b⟩, fin2_ext ?_ (by simp [γ])⟩
        simp only [γ, Matrix.cons_val_zero]
        exact (signed_sphere_fst_eq hs hw hw_sign).symm
    rw [hpre_eq]
    exact hU_open.preimage continuous_subtype_val
  · exact (isConnected_Ioo hab).image γ (continuous_signed_vec s).continuousOn

/-- Any preconnected subset of `rightHemisphere` containing two distinct points contains a
circle arc `IsCircleArc J`. -/
theorem exists_isCircleArc_subset_of_isPreconnected_rightHemisphere
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC_sub : C ⊆ rightHemisphere)
    (hC_pre : IsPreconnected C) {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v) :
    ∃ J : Set (EuclideanSpace ℝ (Fin 2)), IsCircleArc J ∧ J ⊆ C :=
  exists_isCircleArc_subset_of_isPreconnected_signedHemisphere 1 (Or.inl rfl)
    (fun w hw ↦ by simpa [one_mul] using mem_rightHemisphere_iff.mp (hC_sub hw))
    hC_pre hu hv huv

/-- Any preconnected subset of `leftHemisphere` containing two distinct points contains a
circle arc `IsCircleArc J`. -/
theorem exists_isCircleArc_subset_of_isPreconnected_leftHemisphere
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC_sub : C ⊆ leftHemisphere)
    (hC_pre : IsPreconnected C) {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v) :
    ∃ J : Set (EuclideanSpace ℝ (Fin 2)), IsCircleArc J ∧ J ⊆ C :=
  exists_isCircleArc_subset_of_isPreconnected_signedHemisphere (-1) (Or.inr rfl)
    (fun w hw ↦ by
      have h := mem_leftHemisphere_iff.mp (hC_sub hw)
      exact ⟨h.1, by linarith [h.2]⟩)
    hC_pre hu hv huv

/-- For any base point `p₀` on `functionGraphOn f (Set.Icc 0 1)`, the direction image
splits into the left branch on `[0, p₀ 0)` and the right branch on `(p₀ 0, 1]`. -/
theorem directionImage_eq_union_branches {f : ℝ → ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : p₀ ∈ functionGraphOn f (Set.Icc 0 1)) :
    directionMap p₀ '' (functionGraphOn f (Set.Icc 0 1) \ {p₀}) =
      directionMap p₀ '' functionGraphOn f (Set.Ico 0 (p₀ 0)) ∪
        directionMap p₀ '' functionGraphOn f (Set.Ioc (p₀ 0) 1) := by
  rw [mem_functionGraphOn_iff] at hp₀
  have hsplit : functionGraphOn f (Set.Icc 0 1) \ {p₀} =
      functionGraphOn f (Set.Ico 0 (p₀ 0)) ∪ functionGraphOn f (Set.Ioc (p₀ 0) 1) := by
    ext p
    simp only [Set.mem_sdiff, mem_functionGraphOn_iff, mem_singleton_iff, mem_union, mem_Icc,
      mem_Ico, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hp0_ge, hp0_le⟩, hp1⟩, hpne⟩
      have hp_mem : p ∈ functionGraphOn f (Set.Icc 0 1) :=
        mem_functionGraphOn_iff.mpr ⟨⟨hp0_ge, hp0_le⟩, hp1⟩
      have hp₀_mem : p₀ ∈ functionGraphOn f (Set.Icc 0 1) := mem_functionGraphOn_iff.mpr hp₀
      have hne0 : p 0 ≠ p₀ 0 := fun h0 ↦ hpne (eq_of_mem_functionGraphOn hp_mem hp₀_mem h0)
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact Or.inl ⟨⟨hp0_ge, hlt⟩, hp1⟩
      · exact Or.inr ⟨⟨hgt, hp0_le⟩, hp1⟩
    · rintro (⟨⟨hp0_ge, hlt⟩, hp1⟩ | ⟨⟨hgt, hp0_le⟩, hp1⟩)
      · exact ⟨⟨⟨hp0_ge, hlt.le.trans hp₀.1.2⟩, hp1⟩,
          fun heq ↦ hlt.ne (congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq)⟩
      · exact ⟨⟨⟨hp₀.1.1.trans hgt.le, hp0_le⟩, hp1⟩,
          fun heq ↦ hgt.ne' (congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq)⟩
  rw [hsplit, image_union]

private lemma isPreconnected_graph_branch {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {I : Set ℝ} (hI_sub : I ⊆ Set.Icc 0 1) (hI_pre : IsPreconnected I) :
    IsPreconnected (functionGraphOn f I) := by
  rw [functionGraphOn_eq_image]
  have hfun : (fun x : ℝ ↦ (!₂[x, f x] : EuclideanSpace ℝ (Fin 2))) =
      fun x : ℝ ↦ x • !₂[(1 : ℝ), 0] + f x • !₂[(0 : ℝ), 1] :=
    funext fun x ↦ toLp_fin2_eq_lincomb x (f x)
  rw [hfun]
  exact hI_pre.image _
    ((continuousOn_id.smul continuousOn_const).add ((hf.mono hI_sub).smul continuousOn_const))

private lemma isPreconnected_leftBranch {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ functionGraphOn f (Set.Icc 0 1)) :
    IsPreconnected (directionMap p₀ '' functionGraphOn f (Set.Ico 0 (p₀ 0))) := by
  rw [mem_functionGraphOn_iff] at hp₀
  have hI_sub : Set.Ico 0 (p₀ 0) ⊆ Set.Icc 0 1 := fun _ hx ↦ ⟨hx.1, hx.2.le.trans hp₀.1.2⟩
  have hpreG := isPreconnected_graph_branch hf hI_sub isPreconnected_Ico
  refine hpreG.image _ ((continuousOn_directionMap p₀).mono fun p hp ↦ ?_)
  rw [mem_functionGraphOn_iff] at hp
  exact fun heq ↦ hp.1.2.ne (congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq)

private lemma isPreconnected_rightBranch {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ functionGraphOn f (Set.Icc 0 1)) :
    IsPreconnected (directionMap p₀ '' functionGraphOn f (Set.Ioc (p₀ 0) 1)) := by
  rw [mem_functionGraphOn_iff] at hp₀
  have hI_sub : Set.Ioc (p₀ 0) 1 ⊆ Set.Icc 0 1 := fun _ hx ↦ ⟨hp₀.1.1.trans hx.1.le, hx.2⟩
  have hpreG := isPreconnected_graph_branch hf hI_sub isPreconnected_Ioc
  refine hpreG.image _ ((continuousOn_directionMap p₀).mono fun p hp ↦ ?_)
  rw [mem_functionGraphOn_iff] at hp
  exact fun heq ↦ hp.1.1.ne' (congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq)

/-- If the direction image `Φ(G \ {p₀})` contains no circle arc, then both the left branch on
`[0, p₀ 0)` and the right branch on `(p₀ 0, 1]` are subsingletons. -/
theorem subsingleton_directionBranches_of_no_isCircleArc {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : p₀ ∈ functionGraphOn f (Set.Icc 0 1))
    (hno : ¬ ∃ J : Set (EuclideanSpace ℝ (Fin 2)),
      IsCircleArc J ∧ J ⊆ directionMap p₀ '' (functionGraphOn f (Set.Icc 0 1) \ {p₀})) :
    (directionMap p₀ '' functionGraphOn f (Set.Ico 0 (p₀ 0))).Subsingleton ∧
      (directionMap p₀ '' functionGraphOn f (Set.Ioc (p₀ 0) 1)).Subsingleton := by
  have hunion := directionImage_eq_union_branches hp₀
  refine ⟨?_, ?_⟩
  · intro u hu v hv
    by_contra huv
    obtain ⟨J, hJ, hJC⟩ := exists_isCircleArc_subset_of_isPreconnected_leftHemisphere
      directionMap_leftBranch_subset_leftHemisphere (isPreconnected_leftBranch hf hp₀) hu hv huv
    exact hno ⟨J, hJ, hJC.trans (hunion ▸ Set.subset_union_left)⟩
  · intro u hu v hv
    by_contra huv
    obtain ⟨J, hJ, hJC⟩ := exists_isCircleArc_subset_of_isPreconnected_rightHemisphere
      directionMap_rightBranch_subset_rightHemisphere (isPreconnected_rightBranch hf hp₀) hu hv huv
    exact hno ⟨J, hJ, hJC.trans (hunion ▸ Set.subset_union_right)⟩

end Hemispheres

/-! ### Section 4: Circle Homeomorphism, Erratum Disproof, and Repaired Lemma -/

section ContainArc

private noncomputable def planeCircleHomeomorphAddCircle :
    planeUnitCircle ≃ₜ AddCircle (1 : ℝ) :=
  (Homeomorph.setCongr planeUnitCircle_def).trans
    (TauCeti.EuclideanSpace.sphereHomeomorphCircle.trans
      (AddCircle.homeomorphCircle one_ne_zero).symm)

private lemma planeCircleHomeomorphAddCircle_symm_mk (t : ℝ) :
    ((planeCircleHomeomorphAddCircle.symm (t : AddCircle (1 : ℝ)) : planeUnitCircle) :
        EuclideanSpace ℝ (Fin 2)) =
      !₂[Real.cos (2 * π * t), Real.sin (2 * π * t)] := by
  have h1 : (AddCircle.homeomorphCircle one_ne_zero) (t : AddCircle (1 : ℝ)) =
      Circle.exp (2 * π * t) := by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  change (TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm
      (AddCircle.homeomorphCircle one_ne_zero (t : AddCircle (1 : ℝ))) :
      EuclideanSpace ℝ (Fin 2)) = _
  rw [h1, TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_symm_exp]

private lemma planeCircleHomeomorphAddCircle_planarClockRot (φ : ℝ) (u : planeUnitCircle) :
    planeCircleHomeomorphAddCircle
        ⟨planarClockRot φ u.1, by
          rw [mem_planeUnitCircle_iff, LinearIsometryEquiv.norm_map]
          exact mem_planeUnitCircle_iff.mp u.2⟩ =
      planeCircleHomeomorphAddCircle u - ((φ / (2 * π) : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (planeCircleHomeomorphAddCircle u)
  have hu_eq : (u : EuclideanSpace ℝ (Fin 2)) =
      !₂[Real.cos (2 * π * t), Real.sin (2 * π * t)] := by
    have hsym := congr_arg (fun x : planeUnitCircle ↦ (x : EuclideanSpace ℝ (Fin 2)))
      (planeCircleHomeomorphAddCircle.symm_apply_apply u)
    rw [← ht, planeCircleHomeomorphAddCircle_symm_mk] at hsym
    exact hsym.symm
  have hrot_eq :
      (⟨planarClockRot φ u.1, by
          rw [mem_planeUnitCircle_iff, LinearIsometryEquiv.norm_map]
          exact mem_planeUnitCircle_iff.mp u.2⟩ : planeUnitCircle) =
        planeCircleHomeomorphAddCircle.symm ((t - φ / (2 * π) : ℝ) : AddCircle (1 : ℝ)) := by
    apply Subtype.ext
    have hangle : 2 * π * (t - φ / (2 * π)) = 2 * π * t - φ := by
      field_simp [Real.two_pi_pos.ne']
    refine fin2_ext ?_ ?_
    · conv_lhs => rw [planarClockRot_apply_zero, hu_eq]
      conv_rhs => rw [planeCircleHomeomorphAddCircle_symm_mk, hangle]
      simp [Real.cos_sub]; ring
    · conv_lhs => rw [planarClockRot_apply_one, hu_eq]
      conv_rhs => rw [planeCircleHomeomorphAddCircle_symm_mk, hangle]
      simp [Real.sin_sub]; ring
  rw [hrot_eq, Homeomorph.apply_symm_apply, ← ht, AddCircle.coe_sub]

private lemma planeCircleHomeomorphAddCircle_iterate_planarClockRot (φ : ℝ) (i : ℕ)
    (u : planeUnitCircle) :
    planeCircleHomeomorphAddCircle
        ⟨(planarClockRot φ)^[i] u.1, by
          rw [planarClockRot_iterate, mem_planeUnitCircle_iff, LinearIsometryEquiv.norm_map]
          exact mem_planeUnitCircle_iff.mp u.2⟩ =
      planeCircleHomeomorphAddCircle u - (((i : ℝ) * (φ / (2 * π)) : ℝ) : AddCircle (1 : ℝ)) := by
  have hstep :
      (⟨(planarClockRot φ)^[i] u.1, by
          rw [planarClockRot_iterate, mem_planeUnitCircle_iff, LinearIsometryEquiv.norm_map]
          exact mem_planeUnitCircle_iff.mp u.2⟩ : planeUnitCircle) =
        ⟨planarClockRot ((i : ℝ) * φ) u.1, by
          rw [mem_planeUnitCircle_iff, LinearIsometryEquiv.norm_map]
          exact mem_planeUnitCircle_iff.mp u.2⟩ :=
    Subtype.ext (by simp [planarClockRot_iterate])
  rw [hstep, planeCircleHomeomorphAddCircle_planarClockRot]
  congr 2
  ring

/-- Every circle arc `IsCircleArc J` is infinite. -/
theorem isCircleArc_infinite {J : Set (EuclideanSpace ℝ (Fin 2))} (hJ : IsCircleArc J) :
    J.Infinite := by
  let U : Set (AddCircle (1 : ℝ)) :=
    planeCircleHomeomorphAddCircle ''
      ((Subtype.val : planeUnitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' J)
  have hU_open : IsOpen U := planeCircleHomeomorphAddCircle.isOpen_image.mpr hJ.isOpen
  have hU_ne : U.Nonempty := by
    obtain ⟨p, hp⟩ := hJ.nonempty
    exact ⟨planeCircleHomeomorphAddCircle ⟨p, (isCircleArc_iff.mp hJ).1 hp⟩,
      mem_image_of_mem _ hp⟩
  let mk : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hV_open : IsOpen (mk ⁻¹' U) := hU_open.preimage (AddCircle.continuous_mk' 1)
  obtain ⟨u₀, hu₀⟩ := hU_ne
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective u₀
  have htV : t ∈ mk ⁻¹' U := by simpa [mk, ht] using hu₀
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open t htV
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (by norm_num)
  let seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
    ((planeCircleHomeomorphAddCircle.symm (mk (t + δ' / (n + 2))) : planeUnitCircle) :
      EuclideanSpace ℝ (Fin 2))
  have hseq_mem : ∀ n : ℕ, seq n ∈ J := fun n ↦ by
    have hdist : dist (t + δ' / (n + 2)) t < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      have h1 : δ' / (n + 2) ≤ δ' / 2 :=
        div_le_div_of_nonneg_left hδ'_pos.le (by norm_num) (by norm_cast; omega)
      linarith [min_le_left δ (1 / 2 : ℝ)]
    obtain ⟨w, hwJ, hw_eq⟩ := hball hdist
    have hsym : planeCircleHomeomorphAddCircle.symm (mk (t + δ' / (n + 2))) = w := by
      rw [← hw_eq, Homeomorph.symm_apply_apply]
    change (planeCircleHomeomorphAddCircle.symm (mk (t + δ' / (n + 2)))).1 ∈ J
    rw [hsym]
    exact hwJ
  have hseq_inj : Function.Injective seq := by
    intro m n hmn
    have hmk_eq : mk (t + δ' / (m + 2)) = mk (t + δ' / (n + 2)) :=
      planeCircleHomeomorphAddCircle.symm.injective (Subtype.ext hmn)
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hmk_eq)
    rw [zsmul_eq_mul, mul_one] at hk
    have hk_abs : |(k : ℝ)| < 1 := by
      have hm_lt : δ' / ((m : ℝ) + 2) ≤ 1 / 4 := by
        have h1 : δ' / ((m : ℝ) + 2) ≤ δ' / 2 :=
          div_le_div_of_nonneg_left hδ'_pos.le (by norm_num) (by linarith)
        linarith [min_le_right δ (1 / 2 : ℝ)]
      have hn_lt : δ' / ((n : ℝ) + 2) ≤ 1 / 4 := by
        have h1 : δ' / ((n : ℝ) + 2) ≤ δ' / 2 :=
          div_le_div_of_nonneg_left hδ'_pos.le (by norm_num) (by linarith)
        linarith [min_le_right δ (1 / 2 : ℝ)]
      have hm_pos : 0 < δ' / ((m : ℝ) + 2) := by positivity
      have hn_pos : 0 < δ' / ((n : ℝ) + 2) := by positivity
      rw [hk, abs_lt]
      constructor <;> linarith
    have hk_int : |k| < 1 := by exact_mod_cast hk_abs
    have hk0 : k = 0 := Int.abs_lt_one_iff.mp hk_int
    rw [hk0, Int.cast_zero] at hk
    have hdiv_eq : δ' / ((m : ℝ) + 2) = δ' / ((n : ℝ) + 2) := by linarith
    have hmul_eq : δ' * ((n : ℝ) + 2) = δ' * ((m : ℝ) + 2) :=
      (div_eq_div_iff (by positivity) (by positivity)).mp hdiv_eq
    have hmn_real : (m : ℝ) = n := by nlinarith [hδ'_pos]
    exact Nat.cast_injective hmn_real
  exact (Set.infinite_range_of_injective hseq_inj).mono (Set.range_subset_iff.mpr hseq_mem)

/-- Disproof of the unguarded claim of `\label{lem:containarc}`
(`main.tex:1088–1105`):
the V-shaped continuous non-affine function `f x = |x - 1 / 2|` on `[0, 1]` is preserved by the
identity-rotation similitude `S x = (1 / 2) • planarClockRot 0 x + !₂[1 / 4, 0]` with fixed point
`!₂[1 / 2, 0]`, yet its direction image consists of at most two non-antipodal points and contains
no circle arc. -/
theorem erratum_containarc_v_shape :
    ContinuousOn (fun x : ℝ ↦ |x - (1 / 2 : ℝ)|) (Set.Icc 0 1) ∧
      ¬ IsAffineOn (fun x : ℝ ↦ |x - (1 / 2 : ℝ)|) (Set.Icc 0 1) ∧
      contractingSimilitude (1 / 2) (planarClockRot 0) !₂[1 / 4, 0] ''
          functionGraphOn (fun x : ℝ ↦ |x - (1 / 2 : ℝ)|) (Set.Icc 0 1) ⊆
        functionGraphOn (fun x : ℝ ↦ |x - (1 / 2 : ℝ)|) (Set.Icc 0 1) ∧
      contractingSimilitude (1 / 2) (planarClockRot 0) !₂[1 / 4, 0] !₂[1 / 2, 0] =
        !₂[(1 / 2 : ℝ), 0] ∧
      !₂[(1 / 2 : ℝ), 0] ∈ functionGraphOn (fun x : ℝ ↦ |x - (1 / 2 : ℝ)|) (Set.Icc 0 1) ∧
      ¬ ∃ J : Set (EuclideanSpace ℝ (Fin 2)),
        IsCircleArc J ∧
          J ⊆ directionMap !₂[1 / 2, 0] ''
            (functionGraphOn (fun x : ℝ ↦ |x - (1 / 2 : ℝ)|) (Set.Icc 0 1) \
              {!₂[(1 / 2 : ℝ), 0]}) := by
  let f : ℝ → ℝ := fun x ↦ |x - (1 / 2 : ℝ)|
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ), 0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_id.sub continuous_const).abs.continuousOn
  · rw [isAffineOn_iff]
    rintro ⟨a, b, hab⟩
    have h0 := hab 0 ⟨le_rfl, zero_le_one⟩
    have hhalf := hab (1 / 2) ⟨by norm_num, by norm_num⟩
    have h1 := hab 1 ⟨zero_le_one, le_rfl⟩
    norm_num at h0 hhalf h1; linarith
  · rintro _ ⟨p, hp, rfl⟩
    rw [mem_functionGraphOn_iff] at hp ⊢
    simp only [contractingSimilitude_apply, planarClockRot_zero, LinearIsometryEquiv.coe_refl,
      id_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    refine ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ?_⟩
    have hp1 : p 1 = |p 0 - 1 / 2| := hp.2
    rw [hp1]
    have hlin : (1 / 2 : ℝ) * p 0 + 1 / 4 - 1 / 2 = (1 / 2 : ℝ) * (p 0 - 1 / 2) := by ring
    rw [add_zero, hlin, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  · refine fin2_ext
      (by simp [contractingSimilitude_apply, planarClockRot_zero]; norm_num)
      (by simp [contractingSimilitude_apply, planarClockRot_zero])
  · rw [mem_functionGraphOn_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, by simp⟩
  · let uL : EuclideanSpace ℝ (Fin 2) := !₂[-1 / Real.sqrt 2, 1 / Real.sqrt 2]
    let uR : EuclideanSpace ℝ (Fin 2) := !₂[1 / Real.sqrt 2, 1 / Real.sqrt 2]
    have himg_sub : directionMap p₀ '' (functionGraphOn f (Set.Icc 0 1) \ {p₀}) ⊆ {uL, uR} := by
      rintro _ ⟨p, ⟨hp, hpne⟩, rfl⟩
      rw [mem_functionGraphOn_iff] at hp
      have hp1 : p 1 = |p 0 - 1 / 2| := hp.2
      have hpne0 : p 0 ≠ 1 / 2 := fun h0 ↦
        mem_singleton_iff.not.mp hpne (fin2_ext (by simpa [p₀] using h0) (by simp [p₀, hp1, h0]))
      have hnorm : ‖p - p₀‖ = Real.sqrt 2 * |p 0 - 1 / 2| := by
        have hsq : ‖p - p₀‖ ^ 2 = (Real.sqrt 2 * |p 0 - 1 / 2|) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp only [PiLp.sub_apply, p₀, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, hp1]
          calc (p 0 - 1 / 2) ^ 2 + |p 0 - 1 / 2| ^ 2
              = 2 * |p 0 - 1 / 2| ^ 2 := by rw [sq_abs]; ring
            _ = Real.sqrt 2 ^ 2 * |p 0 - 1 / 2| ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
            _ = (Real.sqrt 2 * |p 0 - 1 / 2|) ^ 2 := by ring
        nlinarith [norm_nonneg (p - p₀), mul_nonneg (Real.sqrt_nonneg 2) (abs_nonneg (p 0 - 1 / 2))]
      have habs_ne : |p 0 - 1 / 2| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hpne0)
      have hsub_ne : p 0 - 1 / 2 ≠ 0 := sub_ne_zero.mpr hpne0
      have hc0 : (directionMap p₀ p) 0 = (Real.sqrt 2 * |p 0 - 1 / 2|)⁻¹ * (p 0 - 1 / 2) := by
        rw [directionMap_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hnorm]; rfl
      have hc1 : (directionMap p₀ p) 1 = 1 / Real.sqrt 2 := by
        rw [directionMap_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hnorm]
        have h1 : p 1 - p₀ 1 = |p 0 - 1 / 2| := by simp [p₀, hp1]
        rw [h1, mul_inv, mul_assoc, inv_mul_cancel₀ habs_ne, mul_one, one_div]
      rcases lt_or_gt_of_ne hpne0 with hlt | hgt
      · left
        refine fin2_ext ?_ hc1
        rw [hc0, abs_of_neg (sub_neg.mpr hlt)]
        change (Real.sqrt 2 * -(p 0 - 1 / 2))⁻¹ * (p 0 - 1 / 2) = -1 / Real.sqrt 2
        rw [mul_inv, inv_neg]
        calc (Real.sqrt 2)⁻¹ * -(p 0 - 1 / 2)⁻¹ * (p 0 - 1 / 2)
            = -(Real.sqrt 2)⁻¹ * ((p 0 - 1 / 2)⁻¹ * (p 0 - 1 / 2)) := by ring
          _ = -1 / Real.sqrt 2 := by rw [inv_mul_cancel₀ hsub_ne]; ring
      · right
        refine fin2_ext ?_ hc1
        rw [hc0, abs_of_pos (sub_pos.mpr hgt)]
        change (Real.sqrt 2 * (p 0 - 1 / 2))⁻¹ * (p 0 - 1 / 2) = 1 / Real.sqrt 2
        rw [mul_inv]
        calc (Real.sqrt 2)⁻¹ * (p 0 - 1 / 2)⁻¹ * (p 0 - 1 / 2)
            = (Real.sqrt 2)⁻¹ * ((p 0 - 1 / 2)⁻¹ * (p 0 - 1 / 2)) := by ring
          _ = 1 / Real.sqrt 2 := by rw [inv_mul_cancel₀ hsub_ne]; ring
    rintro ⟨J, hJ, hJsub⟩
    exact (isCircleArc_infinite hJ) (((Set.finite_singleton uR).insert uL).subset
      (hJsub.trans himg_sub))

private lemma planarClockRot_eq_refl_of_apply_eq {θ : ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (heq : planarClockRot θ u = u) :
    planarClockRot θ = .refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  rw [planarClockRot_apply_zero] at h0
  rw [planarClockRot_apply_one] at h1
  have hu_sq_pos : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    have hnorm : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [← hnorm]; exact sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hmul : (Real.cos θ - 1) * (u 0 ^ 2 + u 1 ^ 2) = 0 := by
    calc (Real.cos θ - 1) * (u 0 ^ 2 + u 1 ^ 2)
        = u 0 * ((Real.cos θ * u 0 + Real.sin θ * u 1) - u 0) +
            u 1 * ((-Real.sin θ * u 0 + Real.cos θ * u 1) - u 1) := by ring
      _ = u 0 * (u 0 - u 0) + u 1 * (u 1 - u 1) := by rw [h0, h1]
      _ = 0 := by ring
  have hcos : Real.cos θ = 1 := by linarith [(mul_eq_zero.mp hmul).resolve_right hu_sq_pos.ne']
  have hsin_sq : Real.sin θ ^ 2 = 0 := by
    have htrig := Real.sin_sq_add_cos_sq θ
    rw [hcos, one_pow] at htrig
    linarith
  have hsin : Real.sin θ = 0 := sq_eq_zero_iff.mp hsin_sq
  apply LinearIsometryEquiv.ext; intro v; refine fin2_ext ?_ ?_ <;> simp [hcos, hsin]

private lemma planarClockRot_eq_refl_or_neg_of_sq_eq_refl {θ : ℝ}
    (h2 : planarClockRot (2 * θ) = .refl ℝ (EuclideanSpace ℝ (Fin 2))) :
    planarClockRot θ = .refl ℝ (EuclideanSpace ℝ (Fin 2)) ∨ planarClockRot θ = .neg ℝ := by
  have hcos2 : Real.cos (2 * θ) = 1 := by
    have h0 := congr_arg (fun O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      O !₂[(1 : ℝ), 0] 0) h2
    simpa [planarClockRot_apply_zero] using h0
  rw [Real.cos_two_mul] at hcos2
  have hcos_sq : Real.cos θ ^ 2 = 1 := by linarith
  have hsin : Real.sin θ = 0 :=
    sq_eq_zero_iff.mp (by linarith [Real.sin_sq_add_cos_sq θ])
  rcases sq_eq_one_iff.mp hcos_sq with hcos | hcos
  · left; apply LinearIsometryEquiv.ext; intro v; refine fin2_ext ?_ ?_ <;> simp [hcos, hsin]
  · right; apply LinearIsometryEquiv.ext; intro v; refine fin2_ext ?_ ?_ <;> simp [hcos, hsin]

private lemma planarClockRot_eq_neg_of_apply_eq_neg {θ : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ≠ 0) (heq : planarClockRot θ w = -w) :
    planarClockRot θ = .neg ℝ := by
  have hpi : planarClockRot (θ + π) w = w := by
    simp [planarClockRot_add, planarClockRot_pi, heq]
  have hrefl := planarClockRot_eq_refl_of_apply_eq hw hpi
  apply LinearIsometryEquiv.ext; intro v
  calc planarClockRot θ v
      = planarClockRot ((θ + π) + (-π)) v := by ring_nf
    _ = planarClockRot (θ + π) (planarClockRot (-π) v) := planarClockRot_add _ _ _
    _ = planarClockRot (-π) v := by rw [hrefl]; rfl
    _ = (planarClockRot π).symm v := by rw [planarClockRot_symm]
    _ = -v := by simp

/-- Repaired arc-containment lemma (`\label{lem:containarc}`): if `f` is continuous and non-affine
on `[0, 1]` and `contractingSimilitude r (planarClockRot θ) b` maps its graph into itself with
nontrivial rotation `planarClockRot θ ≠ .refl ℝ (EuclideanSpace ℝ (Fin 2))`, then the direction
image `Φ(G \ {p*})` contains a circle arc `IsCircleArc J`. -/
theorem lem_containarc_repaired {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hnaff : ¬ IsAffineOn f (Set.Icc 0 1))
    {r θ : ℝ} {b : EuclideanSpace ℝ (Fin 2)}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hSG : contractingSimilitude r (planarClockRot θ) b ''
        functionGraphOn f (Set.Icc 0 1) ⊆ functionGraphOn f (Set.Icc 0 1))
    (hrot : planarClockRot θ ≠ .refl ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∃ J : Set (EuclideanSpace ℝ (Fin 2)),
      IsCircleArc J ∧
        J ⊆ directionMap
          (similitudeFixedPoint
            (isContractingSimilitude_contractingSimilitude hr0 hr1 (planarClockRot θ) b)) ''
          (functionGraphOn f (Set.Icc 0 1) \
            {similitudeFixedPoint
              (isContractingSimilitude_contractingSimilitude hr0 hr1 (planarClockRot θ) b)}) := by
  by_contra hno
  let hS := isContractingSimilitude_contractingSimilitude hr0 hr1 (planarClockRot θ) b
  let p₀ := similitudeFixedPoint hS
  have hp₀_mem := similitudeFixedPoint_mem_functionGraphOn hf hS hSG
  have hp₀_fix := similitudeFixedPoint_apply hS
  let Φ_L := directionMap p₀ '' functionGraphOn f (Set.Ico 0 (p₀ 0))
  let Φ_R := directionMap p₀ '' functionGraphOn f (Set.Ioc (p₀ 0) 1)
  obtain ⟨hL_sub, hR_sub⟩ := subsingleton_directionBranches_of_no_isCircleArc hf hp₀_mem hno
  have hunion := directionImage_eq_union_branches hp₀_mem
  have hinv : planarClockRot θ '' (Φ_L ∪ Φ_R) ⊆ Φ_L ∪ Φ_R := by
    rw [← hunion]
    exact ortho_image_directionImage_subset hr0 hp₀_fix hSG
  have hne_img : (Φ_L ∪ Φ_R).Nonempty := by
    rw [← hunion]
    exact directionImage_nonempty_of_Icc
  have hunit_ne : ∀ u ∈ Φ_L ∪ Φ_R, u ≠ 0 := fun u hu h0 ↦ by
    have hcircle := directionImage_subset_planeUnitCircle (hunion.symm ▸ hu)
    rw [mem_planeUnitCircle_iff, h0, norm_zero] at hcircle
    norm_num at hcircle
  by_cases hL_ne : Φ_L.Nonempty <;> by_cases hR_ne : Φ_R.Nonempty
  · obtain ⟨uL, huL⟩ := hL_ne
    obtain ⟨uR, huR⟩ := hR_ne
    have hL_eq : Φ_L = {uL} := hL_sub.eq_singleton_of_mem huL
    have hR_eq : Φ_R = {uR} := hR_sub.eq_singleton_of_mem huR
    have huL_ne0 : uL ≠ 0 := hunit_ne uL (Or.inl huL)
    have huR_ne0 : uR ≠ 0 := hunit_ne uR (Or.inr huR)
    have hrot_L : planarClockRot θ uL = uL ∨ planarClockRot θ uL = uR := by
      have hmem := hinv (mem_image_of_mem _ (Or.inl huL))
      rw [hL_eq, hR_eq] at hmem
      rcases hmem with h | h <;> simp_all
    have hrot_R : planarClockRot θ uR = uL ∨ planarClockRot θ uR = uR := by
      have hmem := hinv (mem_image_of_mem _ (Or.inr huR))
      rw [hL_eq, hR_eq] at hmem
      rcases hmem with h | h <;> simp_all
    have hLuR : planarClockRot θ uL = uR :=
      hrot_L.resolve_left fun h ↦ hrot (planarClockRot_eq_refl_of_apply_eq huL_ne0 h)
    have hRuL : planarClockRot θ uR = uL :=
      hrot_R.resolve_right fun h ↦ hrot (planarClockRot_eq_refl_of_apply_eq huR_ne0 h)
    have h2_iter : (planarClockRot θ)^[2] uL = uL := by
      rw [Function.iterate_succ_apply', Function.iterate_one, hLuR, hRuL]
    have h2 : planarClockRot (2 * θ) uL = uL := by
      rwa [planarClockRot_iterate, Nat.cast_ofNat] at h2_iter
    have hrefl2 := planarClockRot_eq_refl_of_apply_eq huL_ne0 h2
    have hneg : planarClockRot θ = .neg ℝ :=
      (planarClockRot_eq_refl_or_neg_of_sq_eq_refl hrefl2).resolve_left hrot
    have huR_neg : uR = -uL := by rw [← hLuR, hneg]; rfl
    have hcol_base : ∀ p ∈ functionGraphOn f (Set.Icc 0 1), ∃ c : ℝ, p - p₀ = c • uL := by
      intro p hp
      by_cases hpp0 : p = p₀
      · exact ⟨0, by rw [hpp0, sub_self, zero_smul]⟩
      · have hdir : directionMap p₀ p ∈ Φ_L ∪ Φ_R := by
          rw [← hunion]
          exact ⟨p, ⟨hp, mem_singleton_iff.not.mpr hpp0⟩, rfl⟩
        have hnorm_mul : ‖p - p₀‖ • directionMap p₀ p = p - p₀ := by
          rw [directionMap_apply, smul_smul, mul_inv_cancel₀
            (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpp0)), one_smul]
        rw [hL_eq, hR_eq] at hdir
        rcases hdir with hdirL | hdirR
        · have hdirL' : directionMap p₀ p = uL := by simpa using hdirL
          exact ⟨‖p - p₀‖, calc p - p₀ = ‖p - p₀‖ • directionMap p₀ p := hnorm_mul.symm
            _ = ‖p - p₀‖ • uL := by rw [hdirL']⟩
        · have hdirR' : directionMap p₀ p = uR := by simpa using hdirR
          exact ⟨-‖p - p₀‖, calc p - p₀ = ‖p - p₀‖ • directionMap p₀ p := hnorm_mul.symm
            _ = ‖p - p₀‖ • (-uL) := by rw [hdirR', huR_neg]
            _ = (-‖p - p₀‖) • uL := by rw [smul_neg, neg_smul]⟩
    apply hnaff
    refine isAffineOn_of_collinear fun p hp q hq s hs ↦ ?_
    obtain ⟨cp, hcp⟩ := hcol_base p hp
    obtain ⟨cq, hcq⟩ := hcol_base q hq
    obtain ⟨cs, hcs⟩ := hcol_base s hs
    have hqp : q - p = (cq - cp) • uL := by
      calc q - p = (q - p₀) - (p - p₀) := by abel
        _ = (cq - cp) • uL := by rw [hcq, hcp, sub_smul]
    have hsp : s - p = (cs - cp) • uL := by
      calc s - p = (s - p₀) - (p - p₀) := by abel
        _ = (cs - cp) • uL := by rw [hcs, hcp, sub_smul]
    rw [hqp, hsp, EuclideanGeometry.planarCross_smul_left,
      EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_self,
      mul_zero, mul_zero]
  · rw [not_nonempty_iff_eq_empty.mp hR_ne, union_empty] at hinv hne_img
    obtain ⟨uL, huL⟩ := hL_ne
    have hL_eq : Φ_L = {uL} := hL_sub.eq_singleton_of_mem huL
    have hrot_L : planarClockRot θ uL = uL := by
      have hmem := hinv (mem_image_of_mem _ huL)
      rwa [hL_eq, mem_singleton_iff] at hmem
    exact hrot (planarClockRot_eq_refl_of_apply_eq (hunit_ne uL (Or.inl huL)) hrot_L)
  · rw [not_nonempty_iff_eq_empty.mp hL_ne, empty_union] at hinv hne_img
    obtain ⟨uR, huR⟩ := hR_ne
    have hR_eq : Φ_R = {uR} := hR_sub.eq_singleton_of_mem huR
    have hrot_R : planarClockRot θ uR = uR := by
      have hmem := hinv (mem_image_of_mem _ huR)
      rwa [hR_eq, mem_singleton_iff] at hmem
    exact hrot (planarClockRot_eq_refl_of_apply_eq (hunit_ne uR (Or.inr huR)) hrot_R)
  · rw [not_nonempty_iff_eq_empty.mp hL_ne, not_nonempty_iff_eq_empty.mp hR_ne, union_empty]
      at hne_img
    exact absurd hne_img Set.not_nonempty_empty

end ContainArc

/-! ### Section 5: Rotation Rigidity (`prop:rigidrotation`) -/

section RigidRotation

private lemma not_isPreconnected_of_straddle {S : Set (AddCircle (1 : ℝ))}
    {t₁ t₂ v₁ v₂ : ℝ} (ht1_mem : (t₁ : AddCircle (1 : ℝ)) ∈ S)
    (ht2_mem : (t₂ : AddCircle (1 : ℝ)) ∈ S)
    (hv1_not : (v₁ : AddCircle (1 : ℝ)) ∉ S)
    (hv2_not : (v₂ : AddCircle (1 : ℝ)) ∉ S)
    (ht1_lt : t₁ < v₁) (hv1_lt : v₁ < t₂) (ht2_lt : t₂ < v₂) (hv2_lt : v₂ < t₁ + 1) :
    ¬ IsPreconnected S := by
  intro hpre
  let mk : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  let U₁ : Set (AddCircle (1 : ℝ)) := mk '' Set.Ioo v₁ v₂
  let U₂ : Set (AddCircle (1 : ℝ)) := mk '' Set.Ioo v₂ (v₁ + 1)
  have hU1_open : IsOpen U₁ := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hU2_open : IsOpen U₂ := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hS_sub : S ⊆ U₁ ∪ U₂ := by
    intro z hz
    have hcov : z ∈ mk '' Set.Ico v₁ (v₁ + 1) := by
      rw [AddCircle.coe_image_Ico_eq (1 : ℝ) v₁]
      exact mem_univ z
    obtain ⟨x, hx, rfl⟩ := hcov
    rcases eq_or_lt_of_le hx.1 with rfl | hv1_x
    · exact absurd hz hv1_not
    · rcases lt_trichotomy x v₂ with hx_v2 | rfl | hv2_x
      · left; exact ⟨x, ⟨hv1_x, hx_v2⟩, rfl⟩
      · exact absurd hz hv2_not
      · right; exact ⟨x, ⟨hv2_x, hx.2⟩, rfl⟩
  have hne1 : (S ∩ U₁).Nonempty :=
    ⟨(t₂ : AddCircle (1 : ℝ)), ht2_mem, t₂, ⟨hv1_lt, ht2_lt⟩, rfl⟩
  have hne2 : (S ∩ U₂).Nonempty :=
    ⟨(t₁ : AddCircle (1 : ℝ)), ht1_mem, t₁ + 1, ⟨hv2_lt, by linarith⟩,
      AddCircle.coe_add_period (1 : ℝ) t₁⟩
  obtain ⟨z, _, hz1, hz2⟩ := hpre U₁ U₂ hU1_open hU2_open hS_sub hne1 hne2
  obtain ⟨x₁, hx₁, hx₁_eq⟩ := hz1
  obtain ⟨x₂, hx₂, hx₂_eq⟩ := hz2
  have heq : (x₁ : AddCircle (1 : ℝ)) = (x₂ : AddCircle (1 : ℝ)) := hx₁_eq.trans hx₂_eq.symm
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp heq)
  rw [zsmul_eq_mul, mul_one] at hk
  have hk_gt : (0 : ℝ) < k := by linarith [hx₁.2, hx₂.1]
  have hk_lt : (k : ℝ) < ((1 : ℤ) : ℝ) := by norm_num; linarith [hx₁.1, hx₂.2]
  have hk_int_gt : 0 < k := Int.cast_pos.mp hk_gt
  have hk_int_lt : k < 1 := Int.cast_lt.mp hk_lt
  omega

private lemma exists_straddling_lattice_indices {n : ℕ} (hn : 0 < n) {s₁ s₂ : ℝ}
    (hs1_pos : 0 < s₁) (hs12 : s₁ < s₂) (hs2_lt : s₂ < 1)
    (hs1_not : ∀ k : ℤ, s₁ ≠ (k : ℝ) / n)
    (hdiff_int : ∃ q : ℤ, (n : ℝ) * (s₂ - s₁) = q) :
    ∃ k₁ k₂ : ℤ,
      s₁ < (k₁ : ℝ) / n ∧ (k₁ : ℝ) / n < s₂ ∧
        s₂ < (k₂ : ℝ) / n ∧ (k₂ : ℝ) / n < s₁ + 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨q, hq⟩ := hdiff_int
  have hq_pos : 0 < q := Int.cast_pos.mp (by rw [← hq]; exact mul_pos hn_pos (sub_pos.mpr hs12))
  have hq_lt : q < n := by
    have hqn : (q : ℝ) < (n : ℝ) := by rw [← hq]; nlinarith
    exact Int.cast_lt.mp hqn
  let k₁ : ℤ := ⌊(n : ℝ) * s₁⌋ + 1
  let k₂ : ℤ := ⌊(n : ℝ) * s₂⌋ + 1
  have hfl1_lt : (⌊(n : ℝ) * s₁⌋ : ℝ) < (n : ℝ) * s₁ :=
    lt_of_le_of_ne (Int.floor_le _) fun heq ↦
      hs1_not ⌊(n : ℝ) * s₁⌋ (eq_div_of_mul_eq hn_pos.ne' (by linarith))
  have hfl2_eq : ⌊(n : ℝ) * s₂⌋ = ⌊(n : ℝ) * s₁⌋ + q := by
    have hns2 : (n : ℝ) * s₂ = (n : ℝ) * s₁ + q := by linarith
    rw [hns2, Int.floor_add_intCast]
  refine ⟨k₁, k₂, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hn_pos, mul_comm]; exact_mod_cast Int.lt_floor_add_one ((n : ℝ) * s₁)
  · rw [div_lt_iff₀ hn_pos, mul_comm]
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq_pos
    dsimp only [k₁]; push_cast; linarith
  · rw [lt_div_iff₀ hn_pos, mul_comm]; exact_mod_cast Int.lt_floor_add_one ((n : ℝ) * s₂)
  · rw [div_lt_iff₀ hn_pos, mul_comm]
    have hqn : (q : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_iff.mpr hq_lt
    dsimp only [k₂]; rw [hfl2_eq]; push_cast; linarith

private lemma rigidrotation_affine_case {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {r θ : ℝ} {b : EuclideanSpace ℝ (Fin 2)} (hr0 : 0 < r) (hr1 : r < 1)
    (hSG : contractingSimilitude r (planarClockRot θ) b ''
        functionGraphOn f (Set.Icc 0 1) ⊆ functionGraphOn f (Set.Icc 0 1))
    (haff : IsAffineOn f (Set.Icc 0 1)) :
    planarClockRot θ = .refl ℝ (EuclideanSpace ℝ (Fin 2)) ∨ planarClockRot θ = .neg ℝ := by
  by_cases hrefl : planarClockRot θ = .refl ℝ (EuclideanSpace ℝ (Fin 2))
  · exact Or.inl hrefl
  · right
    let hS := isContractingSimilitude_contractingSimilitude hr0 hr1 (planarClockRot θ) b
    let p₀ := similitudeFixedPoint hS
    have hp₀_mem := similitudeFixedPoint_mem_functionGraphOn hf hS hSG
    have hp₀_fix := similitudeFixedPoint_apply hS
    rw [isAffineOn_iff] at haff
    obtain ⟨a, c, hfac⟩ := haff
    let dvec : EuclideanSpace ℝ (Fin 2) := !₂[1, a]
    have hdvec_ne : dvec ≠ 0 := fun h ↦ by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [dvec] at h0
    let u : EuclideanSpace ℝ (Fin 2) := ‖dvec‖⁻¹ • dvec
    have hu_ne : u ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hdvec_ne)) hdvec_ne
    have hp₀_mem' := mem_functionGraphOn_iff.mp hp₀_mem
    have hdir_sub :
        directionMap p₀ '' (functionGraphOn f (Set.Icc 0 1) \ {p₀}) ⊆ {u, -u} := by
      rintro _ ⟨p, ⟨hp, hpne⟩, rfl⟩
      have hp' := mem_functionGraphOn_iff.mp hp
      have hpne0 : p 0 ≠ p₀ 0 := fun h0 ↦
        mem_singleton_iff.not.mp hpne (eq_of_mem_functionGraphOn hp hp₀_mem h0)
      have hsub_eq : p - p₀ = (p 0 - p₀ 0) • dvec := by
        refine fin2_ext (by simp [dvec]) ?_
        have hp1 : p 1 = a * p 0 + c := hp'.2.trans (hfac (p 0) hp'.1)
        have hp₀1 : p₀ 1 = a * p₀ 0 + c := hp₀_mem'.2.trans (hfac (p₀ 0) hp₀_mem'.1)
        change p 1 - p₀ 1 = (p 0 - p₀ 0) * a
        rw [hp1, hp₀1]; ring
      have hnorm_eq : ‖p - p₀‖ = |p 0 - p₀ 0| * ‖dvec‖ := by
        rw [hsub_eq, norm_smul, Real.norm_eq_abs]
      have hdvec_norm_ne : ‖dvec‖ ≠ 0 := norm_ne_zero_iff.mpr hdvec_ne
      have hdiff_ne : p 0 - p₀ 0 ≠ 0 := sub_ne_zero.mpr hpne0
      rcases lt_or_gt_of_ne hpne0 with hlt | hgt
      · refine Or.inr (mem_singleton_iff.mpr ?_)
        rw [directionMap_apply, hnorm_eq, hsub_eq, abs_of_neg (sub_neg.mpr hlt), smul_smul]
        have hcoeff : (-(p 0 - p₀ 0) * ‖dvec‖)⁻¹ * (p 0 - p₀ 0) = -‖dvec‖⁻¹ := by
          field_simp [hdiff_ne, hdvec_norm_ne]
        rw [hcoeff, neg_smul]
      · refine Or.inl ?_
        rw [directionMap_apply, hnorm_eq, hsub_eq, abs_of_pos (sub_pos.mpr hgt), smul_smul]
        have hcoeff : ((p 0 - p₀ 0) * ‖dvec‖)⁻¹ * (p 0 - p₀ 0) = ‖dvec‖⁻¹ := by
          field_simp [hdiff_ne, hdvec_norm_ne]
        rw [hcoeff]
    obtain ⟨w, hw⟩ := directionImage_nonempty_of_Icc (f := f) (p₀ := p₀)
    have hw_ne : w ≠ 0 := by
      rcases hdir_sub hw with rfl | rfl
      · exact hu_ne
      · exact neg_ne_zero.mpr hu_ne
    have hw_rot : planarClockRot θ w ∈ ({u, -u} : Set (EuclideanSpace ℝ (Fin 2))) :=
      hdir_sub (ortho_image_directionImage_subset hr0 hp₀_fix hSG (mem_image_of_mem _ hw))
    have hpair_eq : ({u, -u} : Set (EuclideanSpace ℝ (Fin 2))) = {w, -w} := by
      rcases hdir_sub hw with rfl | rfl
      · rfl
      · ext x; simp only [mem_insert_iff, mem_singleton_iff, neg_neg]; tauto
    rw [hpair_eq] at hw_rot
    rcases hw_rot with heq | hneg
    · exact absurd (planarClockRot_eq_refl_of_apply_eq hw_ne heq) hrefl
    · exact planarClockRot_eq_neg_of_apply_eq_neg hw_ne hneg

/-- Rotation rigidity (`\label{prop:rigidrotation}`): any strict contracting rotation similitude
`S(x) = r • planarClockRot θ x + b` (`0 < r < 1`) mapping the graph of a continuous function `f`
on `[0, 1]` into itself must have `planarClockRot θ = .refl` or `planarClockRot θ = .neg`. -/
theorem prop_rigidrotation {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {r θ : ℝ} {b : EuclideanSpace ℝ (Fin 2)}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hS : S = contractingSimilitude r (planarClockRot θ) b)
    (hSG : S '' functionGraphOn f (Set.Icc 0 1) ⊆ functionGraphOn f (Set.Icc 0 1)) :
    planarClockRot θ = .refl ℝ (EuclideanSpace ℝ (Fin 2)) ∨
      planarClockRot θ = .neg ℝ := by
  subst hS
  by_cases hrefl : planarClockRot θ = .refl ℝ (EuclideanSpace ℝ (Fin 2))
  · exact Or.inl hrefl
  by_cases haff : IsAffineOn f (Set.Icc 0 1)
  · exact rigidrotation_affine_case hf hr0 hr1 hSG haff
  let hS := isContractingSimilitude_contractingSimilitude hr0 hr1 (planarClockRot θ) b
  let p₀ := similitudeFixedPoint hS
  have hp₀_mem := similitudeFixedPoint_mem_functionGraphOn hf hS hSG
  have hp₀_fix := similitudeFixedPoint_apply hS
  let D := directionMap p₀ '' (functionGraphOn f (Set.Icc 0 1) \ {p₀})
  obtain ⟨J, hJ_arc, hJ_sub⟩ := lem_containarc_repaired hf haff hr0 hr1 hSG hrefl
  by_cases hirr : Irrational (θ / (2 * π))
  · exfalso
    have hfull := cor_fullcircle hirr hJ_arc
    have huni_sub : (⋃ i : ℕ, (planarClockRot θ)^[i] '' J) ⊆ D :=
      iUnion_subset fun i _ ⟨u, huJ, hu_eq⟩ ↦
        hu_eq ▸ iterate_ortho_mem_directionImage hr0 hp₀_fix hSG (hJ_sub huJ) i
    rw [hfull] at huni_sub
    exact northPole_not_mem_directionImage hp₀_mem (huni_sub northPole_mem_planeUnitCircle)
  · rw [Irrational, not_not] at hirr
    obtain ⟨q, hq⟩ := hirr
    let m : ℤ := q.num
    let n : ℕ := q.den
    have hn_pos : 0 < n := q.pos
    have hcop : m.natAbs.Coprime n := q.reduced
    have hθ_eq : θ = 2 * π * ((m : ℝ) / n) := by
      have hdiv : θ / (2 * π) = (m : ℝ) / n := by rw [← hq, Rat.cast_def]
      field_simp [Real.two_pi_pos.ne'] at hdiv ⊢; linarith
    rcases lt_trichotomy n 2 with hn_lt2 | hn2 | hn_ge3
    · have hn1 : n = 1 := by omega
      left; rw [hθ_eq, hn1, Nat.cast_one, div_one]; exact planarClockRot_two_pi_mul_int m
    · right
      have hm_odd : m % 2 = 1 := by
        have hnot_dvd : ¬ (2 ∣ m.natAbs) := fun hdvd ↦ by
          have hg := Nat.dvd_gcd (dvd_refl 2) hdvd
          rw [hn2] at hcop; rw [Nat.gcd_comm, hcop.gcd_eq_one] at hg; omega
        rcases Int.emod_two_eq_zero_or_one m with hm0 | hm1
        · exact absurd (Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero hm0)) hnot_dvd
        · exact hm1
      let k : ℤ := m / 2
      have hm_eq : m = 2 * k + 1 := by omega
      have hθ_pi : θ = 2 * π * k + π := by rw [hθ_eq, hn2, hm_eq]; push_cast; ring
      apply LinearIsometryEquiv.ext; intro v
      rw [hθ_pi, planarClockRot_add, planarClockRot_pi, planarClockRot_two_pi_mul_int]; rfl
    · exfalso
      obtain ⟨p_init, hp_init_J⟩ := hJ_arc.nonempty
      have hp_init_D : p_init ∈ D := hJ_sub hp_init_J
      let Φ_L := directionMap p₀ '' functionGraphOn f (Set.Ico 0 (p₀ 0))
      let Φ_R := directionMap p₀ '' functionGraphOn f (Set.Ioc (p₀ 0) 1)
      have hunion : D = Φ_L ∪ Φ_R := directionImage_eq_union_branches hp₀_mem
      have hmem_D : ∀ i : ℕ, (planarClockRot θ)^[i] p_init ∈ Φ_L ∪ Φ_R := fun i ↦ by
        rw [← hunion]
        exact iterate_ortho_mem_directionImage hr0 hp₀_fix hSG hp_init_D i
      have hpig : ∃ C : Set (EuclideanSpace ℝ (Fin 2)),
          C ⊆ D ∧ IsPreconnected C ∧
          ∃ a b : ℕ, a < b ∧ b ≤ 2 ∧
            (planarClockRot θ)^[a] p_init ∈ C ∧ (planarClockRot θ)^[b] p_init ∈ C := by
        have hL := isPreconnected_leftBranch hf hp₀_mem
        have hR := isPreconnected_rightBranch hf hp₀_mem
        rcases hmem_D 0 with h0 | h0 <;> rcases hmem_D 1 with h1 | h1 <;>
          rcases hmem_D 2 with h2 | h2
        · exact ⟨Φ_L, hunion ▸ Set.subset_union_left, hL, 0, 1, by omega, by omega, h0, h1⟩
        · exact ⟨Φ_L, hunion ▸ Set.subset_union_left, hL, 0, 1, by omega, by omega, h0, h1⟩
        · exact ⟨Φ_L, hunion ▸ Set.subset_union_left, hL, 0, 2, by omega, by omega, h0, h2⟩
        · exact ⟨Φ_R, hunion ▸ Set.subset_union_right, hR, 1, 2, by omega, by omega, h1, h2⟩
        · exact ⟨Φ_L, hunion ▸ Set.subset_union_left, hL, 1, 2, by omega, by omega, h1, h2⟩
        · exact ⟨Φ_R, hunion ▸ Set.subset_union_right, hR, 0, 2, by omega, by omega, h0, h2⟩
        · exact ⟨Φ_R, hunion ▸ Set.subset_union_right, hR, 0, 1, by omega, by omega, h0, h1⟩
        · exact ⟨Φ_R, hunion ▸ Set.subset_union_right, hR, 0, 1, by omega, by omega, h0, h1⟩
      obtain ⟨C, hC_sub_D, hC_pre, a, b, hab, hb2, haC, hbC⟩ := hpig
      have hC_circle : C ⊆ planeUnitCircle :=
        hC_sub_D.trans directionImage_subset_planeUnitCircle
      let S_circ : Set (AddCircle (1 : ℝ)) :=
        planeCircleHomeomorphAddCircle ''
          ((Subtype.val : planeUnitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' C)
      have hS_pre : IsPreconnected S_circ := by
        have hpre_sub : IsPreconnected
            ((Subtype.val : planeUnitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' C) := by
          rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
            Subtype.image_preimage_val, inter_eq_self_of_subset_right hC_circle]
          exact hC_pre
        exact hpre_sub.image _ planeCircleHomeomorphAddCircle.continuous.continuousOn
      let p_init_circ : planeUnitCircle := ⟨p_init, directionImage_subset_planeUnitCircle hp_init_D⟩
      let north_circ : planeUnitCircle := ⟨northPole, northPole_mem_planeUnitCircle⟩
      obtain ⟨α₀, hα₀⟩ :=
        QuotientAddGroup.mk_surjective (planeCircleHomeomorphAddCircle p_init_circ)
      obtain ⟨β₀, hβ₀⟩ :=
        QuotientAddGroup.mk_surjective (planeCircleHomeomorphAddCircle north_circ)
      have hθ_div : θ / (2 * π) = (m : ℝ) / n := by
        rw [hθ_eq]; field_simp [Real.two_pi_pos.ne']
      have hp_iter_S : ∀ i : ℕ, (planarClockRot θ)^[i] p_init ∈ C →
          ((α₀ - (i : ℝ) * (m : ℝ) / n : ℝ) : AddCircle (1 : ℝ)) ∈ S_circ := by
        intro i hiC
        have hi_circle : (planarClockRot θ)^[i] p_init ∈ planeUnitCircle := hC_circle hiC
        have he_eq :
            planeCircleHomeomorphAddCircle ⟨(planarClockRot θ)^[i] p_init, hi_circle⟩ =
              ((α₀ - (i : ℝ) * (m : ℝ) / n : ℝ) : AddCircle (1 : ℝ)) := by
          have h1 := planeCircleHomeomorphAddCircle_iterate_planarClockRot θ i p_init_circ
          convert h1 using 1
          rw [← hα₀, AddCircle.coe_sub, hθ_div]; congr 1; ring_nf
        exact he_eq ▸ ⟨⟨(planarClockRot θ)^[i] p_init, hi_circle⟩, hiC, rfl⟩
      have hN_not_S : ∀ k : ℤ, ((β₀ + (k : ℝ) / n : ℝ) : AddCircle (1 : ℝ)) ∉ S_circ := by
        intro k hk_mem
        have hgcd_z : (Int.gcd m (n : ℤ) : ℤ) = 1 := by
          change (m.natAbs.gcd n : ℤ) = 1; rw [hcop, Int.ofNat_one]
        have hbez : (1 : ℤ) = m * Int.gcdA m (n : ℤ) + (n : ℤ) * Int.gcdB m (n : ℤ) := by
          rw [← hgcd_z]; exact Int.gcd_eq_gcd_ab m (n : ℤ)
        let u := Int.gcdA m (n : ℤ)
        let v := Int.gcdB m (n : ℤ)
        let j : ℕ := ((k * u) % (n : ℤ)).toNat
        have hj_eq : (j : ℤ) = (k * u) % (n : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hn_pos.ne'))
        obtain ⟨qz, hqz⟩ : ∃ qz : ℤ, (j : ℤ) = k * u + (n : ℤ) * qz :=
          ⟨-((k * u) / (n : ℤ)), by linarith [Int.mul_ediv_add_emod (k * u) (n : ℤ)]⟩
        have hjm_eq : (j : ℤ) * m = k + (n : ℤ) * (qz * m - k * v) := by
          calc (j : ℤ) * m = (k * u + (n : ℤ) * qz) * m := by rw [hqz]
            _ = k * (m * u) + (n : ℤ) * (qz * m) := by ring
            _ = k * (1 - (n : ℤ) * v) + (n : ℤ) * (qz * m) := by
                rw [show m * u = 1 - (n : ℤ) * v by linarith [hbez]]
            _ = k + (n : ℤ) * (qz * m - k * v) := by ring
        have hreal_eq : ((β₀ + (j : ℝ) * ((m : ℝ) / n) : ℝ) : AddCircle (1 : ℝ)) =
            ((β₀ + (k : ℝ) / n : ℝ) : AddCircle (1 : ℝ)) := by
          have hn_real_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
          have hdiff : (β₀ + (j : ℝ) * ((m : ℝ) / n)) - (β₀ + (k : ℝ) / n) =
              ((qz * m - k * v : ℤ) : ℝ) := by
            have hjm_r : ((j : ℤ) : ℝ) * (m : ℝ) =
                (k : ℝ) + (n : ℝ) * ((qz * m - k * v : ℤ) : ℝ) := by exact_mod_cast hjm_eq
            field_simp [hn_real_ne]; push_cast at hjm_r ⊢; linarith
          rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
          refine ⟨-(qz * m - k * v), ?_⟩
          rw [zsmul_eq_mul, mul_one]; push_cast at hdiff ⊢; linarith
        have hnorth_compl : northPole ∈ planeUnitCircle \ D :=
          ⟨northPole_mem_planeUnitCircle, northPole_not_mem_directionImage hp₀_mem⟩
        have hNj_compl : (planarClockRot (-θ))^[j] northPole ∈ planeUnitCircle \ D := by
          have hiter := iterate_ortho_symm_mem_compl_directionImage hr0 hp₀_fix hSG hnorth_compl j
          rwa [planarClockRot_symm] at hiter
        have he_Nj :
            planeCircleHomeomorphAddCircle ⟨(planarClockRot (-θ))^[j] northPole, hNj_compl.1⟩ =
              ((β₀ + (k : ℝ) / n : ℝ) : AddCircle (1 : ℝ)) := by
          have h1 := planeCircleHomeomorphAddCircle_iterate_planarClockRot (-θ) j north_circ
          rw [← hreal_eq]; convert h1 using 1
          rw [← hβ₀, ← AddCircle.coe_sub]; congr 1; rw [neg_div, hθ_div]; ring
        obtain ⟨w, hwC, hw_eq⟩ := hk_mem
        rw [← he_Nj] at hw_eq
        have hw_sub : w = ⟨(planarClockRot (-θ))^[j] northPole, hNj_compl.1⟩ :=
          planeCircleHomeomorphAddCircle.injective hw_eq
        have hNj_mem_C : (planarClockRot (-θ))^[j] northPole ∈ C := by
          have : w.1 ∈ C := hwC
          rwa [hw_sub] at this
        exact hNj_compl.2 (hC_sub_D hNj_mem_C)
      let sa : ℝ := Int.fract (α₀ - (a : ℝ) * (m : ℝ) / n - β₀)
      let sb : ℝ := Int.fract (α₀ - (b : ℝ) * (m : ℝ) / n - β₀)
      have ha_coe : ((β₀ + sa : ℝ) : AddCircle (1 : ℝ)) =
          ((α₀ - (a : ℝ) * (m : ℝ) / n : ℝ) : AddCircle (1 : ℝ)) := by
        rw [AddCircle.coe_add, AddCircle.coe_fract, ← AddCircle.coe_add]; congr 1; ring
      have hb_coe : ((β₀ + sb : ℝ) : AddCircle (1 : ℝ)) =
          ((α₀ - (b : ℝ) * (m : ℝ) / n : ℝ) : AddCircle (1 : ℝ)) := by
        rw [AddCircle.coe_add, AddCircle.coe_fract, ← AddCircle.coe_add]; congr 1; ring
      have hsa_mem : ((β₀ + sa : ℝ) : AddCircle (1 : ℝ)) ∈ S_circ := ha_coe ▸ hp_iter_S a haC
      have hsb_mem : ((β₀ + sb : ℝ) : AddCircle (1 : ℝ)) ∈ S_circ := hb_coe ▸ hp_iter_S b hbC
      have hsa_ne_sb : sa ≠ sb := fun heq ↦ by
        have hdiff_coe : ((α₀ - (a : ℝ) * (m : ℝ) / n : ℝ) : AddCircle (1 : ℝ)) =
            ((α₀ - (b : ℝ) * (m : ℝ) / n : ℝ) : AddCircle (1 : ℝ)) := by
          rw [← ha_coe, ← hb_coe, heq]
        obtain ⟨l, hl⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hdiff_coe.symm)
        rw [zsmul_eq_mul, mul_one] at hl
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        have hmul_r : ((b : ℝ) - a) * (m : ℝ) = (l : ℝ) * n := by
          have hsub : (α₀ - (a : ℝ) * (m : ℝ) / n) - (α₀ - (b : ℝ) * (m : ℝ) / n) = (l : ℝ) := by
            linarith
          field_simp [hn_ne] at hsub ⊢; linarith
        have hdvd_z : (n : ℤ) ∣ ((b : ℤ) - a) * m := ⟨l, by
          have : ((b : ℤ) - a) * m = l * (n : ℤ) := by exact_mod_cast hmul_r
          linarith⟩
        have hdvd_nat : n ∣ (b - a) * m.natAbs := by
          have h1 : n ∣ (((b : ℤ) - a) * m).natAbs := Int.natCast_dvd.mp hdvd_z
          have h2 : (((b : ℤ) - a) * m).natAbs = (b - a) * m.natAbs := by
            rw [Int.natAbs_mul, ← Int.ofNat_sub hab.le, Int.natAbs_natCast]
          rwa [h2] at h1
        have hle_ba : n ≤ b - a :=
          Nat.le_of_dvd (Nat.sub_pos_of_lt hab) (hcop.symm.dvd_of_dvd_mul_right hdvd_nat)
        omega
      have hsa_not : ∀ k : ℤ, sa ≠ (k : ℝ) / n := fun k hk ↦ hN_not_S k (hk ▸ hsa_mem)
      have hsb_not : ∀ k : ℤ, sb ≠ (k : ℝ) / n := fun k hk ↦ hN_not_S k (hk ▸ hsb_mem)
      have hsa_pos : 0 < sa :=
        lt_of_le_of_ne (Int.fract_nonneg _) fun h0 ↦ hsa_not 0 (by simp [← h0])
      have hsb_pos : 0 < sb :=
        lt_of_le_of_ne (Int.fract_nonneg _) fun h0 ↦ hsb_not 0 (by simp [← h0])
      have hsa_lt1 : sa < 1 := Int.fract_lt_one _
      have hsb_lt1 : sb < 1 := Int.fract_lt_one _
      have hdiff_int_ab : ∃ qz : ℤ, (n : ℝ) * (sb - sa) = qz := by
        let x₁ := α₀ - (a : ℝ) * (m : ℝ) / n - β₀
        let x₂ := α₀ - (b : ℝ) * (m : ℝ) / n - β₀
        refine ⟨((a : ℤ) - b) * m - (⌊x₂⌋ - ⌊x₁⌋) * n, ?_⟩
        change (n : ℝ) * ((x₂ - ⌊x₂⌋) - (x₁ - ⌊x₁⌋)) = _
        dsimp only [x₁, x₂]
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        field_simp [hn_ne]; push_cast; ring
      rcases lt_or_gt_of_ne hsa_ne_sb with hsab | hsba
      · obtain ⟨k₁, k₂, h1, h2, h3, h4⟩ := exists_straddling_lattice_indices hn_pos hsa_pos hsab
          hsb_lt1 hsa_not hdiff_int_ab
        exact not_isPreconnected_of_straddle hsa_mem hsb_mem (hN_not_S k₁) (hN_not_S k₂)
          (by linarith) (by linarith) (by linarith) (by linarith) hS_pre
      · have hdiff_int_ba : ∃ qz : ℤ, (n : ℝ) * (sa - sb) = qz := by
          obtain ⟨qz, hqz⟩ := hdiff_int_ab
          exact ⟨-qz, by push_cast; linarith⟩
        obtain ⟨k₁, k₂, h1, h2, h3, h4⟩ := exists_straddling_lattice_indices hn_pos hsb_pos hsba
          hsa_lt1 hsb_not hdiff_int_ba
        exact not_isPreconnected_of_straddle hsb_mem hsa_mem (hN_not_S k₁) (hN_not_S k₂)
          (by linarith) (by linarith) (by linarith) (by linarith) hS_pre

end RigidRotation

/-! ### Section 6: `O(2)` Rigidity Consequences -/

section O2Rigidity

/-- Any orientation-preserving linear isometry equivalence `O` (`LinearMap.det O.toLinearMap = 1`)
occurring in a contracting similitude mapping the graph of a continuous function `f` on `[0, 1]`
into itself must be `.refl ℝ _` or `.neg ℝ`. -/
theorem eq_refl_or_neg_of_det_eq_one {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {r : ℝ} {O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    {b : EuclideanSpace ℝ (Fin 2)} (hr0 : 0 < r) (hr1 : r < 1)
    (hdet : LinearMap.det O.toLinearMap = 1)
    (hSG : contractingSimilitude r O b '' functionGraphOn f (Set.Icc 0 1) ⊆
      functionGraphOn f (Set.Icc 0 1)) :
    O = .refl ℝ (EuclideanSpace ℝ (Fin 2)) ∨ O = .neg ℝ := by
  obtain ⟨θ, rfl⟩ := exists_planarRot_of_det_eq_one O hdet
  rw [← planarClockRot_def] at hSG ⊢
  exact prop_rigidrotation hf hr0 hr1 rfl hSG

private lemma det_wordOrtho_eq_one_of_forall_det_eq_one {k : ℕ}
    {O : Fin k → EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hdet : ∀ i, LinearMap.det (O i).toLinearMap = 1) (α : List (Fin k)) :
    LinearMap.det (wordOrtho O α).toLinearMap = 1 := by
  induction α with
  | nil =>
    rw [wordOrtho_nil]
    exact LinearMap.det_id
  | cons i β ih =>
    rw [wordOrtho_cons]
    have hcomp : ((O i).trans (wordOrtho O β)).toLinearMap =
        (wordOrtho O β).toLinearMap.comp (O i).toLinearMap := by ext v; rfl
    rw [hcomp, LinearMap.det_comp, ih, hdet i, one_mul]

/-- For an arbitrary `O(2)` IFS of contracting similitudes preserving the continuous function graph
`functionGraphOn f (Set.Icc 0 1)`, there exists an orthogonal map `R` such that every word
orthogonal part `wordOrtho O α` lies in `{.refl ℝ _, .neg ℝ, R, R.trans (.neg ℝ)}`. -/
theorem exists_pair_ortho_covering_wordOrtho {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {k : ℕ} {r : Fin k → ℝ}
    {O : Fin k → EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    {b : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hSG : ∀ i, contractingSimilitude (r i) (O i) (b i) '' functionGraphOn f (Set.Icc 0 1) ⊆
      functionGraphOn f (Set.Icc 0 1)) :
    ∃ R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ α : List (Fin k),
        wordOrtho O α = .refl ℝ (EuclideanSpace ℝ (Fin 2)) ∨
          wordOrtho O α = .neg ℝ ∨
          wordOrtho O α = R ∨
          wordOrtho O α = R.trans (.neg ℝ) := by
  let S := fun i ↦ contractingSimilitude (r i) (O i) (b i)
  have hS_mapsTo : ∀ i : Fin k, MapsTo (S i) (functionGraphOn f (Set.Icc 0 1))
      (functionGraphOn f (Set.Icc 0 1)) :=
    fun i ↦ Set.mapsTo_iff_image_subset.mpr (hSG i)
  have hword_refl_or_neg : ∀ α : List (Fin k), α ≠ [] →
      LinearMap.det (wordOrtho O α).toLinearMap = 1 →
      wordOrtho O α = .refl ℝ (EuclideanSpace ℝ (Fin 2)) ∨ wordOrtho O α = .neg ℝ := by
    intro α hα hdet
    obtain ⟨bα, hbα⟩ := wordMap_contractingSimilitude r O b α
    have hα_sub : contractingSimilitude (wordRatio r α) (wordOrtho O α) bα ''
        functionGraphOn f (Set.Icc 0 1) ⊆ functionGraphOn f (Set.Icc 0 1) := by
      rw [← hbα]
      exact wordMap_image_subset_of_mapsTo S hS_mapsTo α
    exact eq_refl_or_neg_of_det_eq_one hf (wordRatio_pos hr0 α)
      (wordRatio_lt_one_of_nonempty (fun i ↦ (hr0 i).le) hr1 hα) hdet hα_sub
  by_cases hall : ∀ i : Fin k, LinearMap.det (O i).toLinearMap = 1
  · refine ⟨.refl ℝ (EuclideanSpace ℝ (Fin 2)), fun α ↦ ?_⟩
    by_cases hα : α = []
    · subst hα; left; exact wordOrtho_nil O
    · rcases hword_refl_or_neg α hα (det_wordOrtho_eq_one_of_forall_det_eq_one hall α) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hi₀_neg : LinearMap.det (O i₀).toLinearMap = -1 :=
      (linearIsometryEquiv_det_eq_one_or_neg_one (O i₀)).resolve_left hi₀
    refine ⟨(O i₀).symm, fun α ↦ ?_⟩
    rcases linearIsometryEquiv_det_eq_one_or_neg_one (wordOrtho O α) with hdet1 | hdetm1
    · by_cases hα : α = []
      · subst hα; left; exact wordOrtho_nil O
      · rcases hword_refl_or_neg α hα hdet1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · have hne : α ++ [i₀] ≠ [] := List.append_ne_nil_of_right_ne_nil α (List.cons_ne_nil i₀ [])
      have hdet_app : LinearMap.det (wordOrtho O (α ++ [i₀])).toLinearMap = 1 := by
        rw [wordOrtho_append_singleton]
        exact det_trans_eq_one_of_det_eq_neg_one hdetm1 hi₀_neg
      rcases hword_refl_or_neg (α ++ [i₀]) hne hdet_app with h | h
      · rw [wordOrtho_append_singleton] at h
        refine Or.inr (Or.inr (Or.inl (LinearIsometryEquiv.ext fun v ↦ ?_)))
        simpa using congr_arg
          (fun L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) ↦ (O i₀).symm (L v)) h
      · rw [wordOrtho_append_singleton] at h
        refine Or.inr (Or.inr (Or.inr (LinearIsometryEquiv.ext fun v ↦ ?_)))
        simpa using congr_arg
          (fun L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) ↦ (O i₀).symm (L v)) h

end O2Rigidity

end Papers.arxiv_2410_12962
