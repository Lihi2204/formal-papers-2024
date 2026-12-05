module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Lis, "Zeros of Planar Ising Models
   via Flat SU(2) Connections", arXiv:2409.19639, https://arxiv.org/abs/2409.19639, DOI:
   https://doi.org/10.1007/s00220-025-05516-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.HemispherePolygonHolonomy
public import Papers.arxiv_2409_19639.OctahedronExample

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bow-Tie Octahedral Counterexample to the Unpatched Immersion Theorem

This module constructs an explicit counterexample to the unpatched immersion form of Theorem 1
(`thm:main`) in `arXiv:2409.19639` (*Zeros of Planar Ising Models via Flat SU(2) Connections* by
Marcin Lis) under standard Lean axioms.

On the regular octahedron triangulation `octahedronSurfaceEmbedding` (`K_{2,2,2}` with dual `Q₃`),
we define a vertex-injective, oriented, non-folding immersion `bowtieVertices` with unit face
normals `bowtieNormals` whose spherical vertex link around the north pole `0` is a self-crossing
bow-tie (`EuclideanGeometry.bowtieFan`). Consequently:

1. `bowtieVertices_injective`, `isOrientedImmersion_bowtie`, and `isNonFoldingImmersion_bowtie`
   hold on the consistently oriented planar triangulation `octahedronSurfaceEmbedding`.
2. `fanHolonomy_bowtie_north` shows the `SU(2)` fan holonomy around vertex `0` equals `+1` rather
   than `-1`, so `not_isHemisphereLinkEmbedding_bowtie` holds.
3. `evenSubgraphPartition_bowtie_ne_zero` proves that the Livine–Bonzom partition function on the
   dual 3-cube satisfies `(Z_{Q₃}(y)).re ≥ 881 / 1296 > 0`, and hence `Z_{Q₃}(y) ≠ 0`.
4. `exists_orientedNonFoldingImmersion_evenSubgraphPartition_ne_zero` packages this witness.

## Source correspondence

* `3d.tex`, lines 178–186 (`thm:main`) and lines 561–569:
  immersion generalization lacking a simple vertex-link (or `-1` spinor holonomy) hypothesis.
-/

public section

namespace Papers.arxiv_2409_19639

open Matrix Real SimpleGraph

/-! ### 1. Bow-Tie Octahedral Coordinates and Unit Face Normals -/

/-- Vertex coordinates in `ℝ³` of the bow-tie octahedral immersion on `Fin 6`:
north pole `0` at `(0, 0, 0)`, equatorial bow-tie vertices `1, 2, 3, 4` at `(±1, ±1, 1)`, and
south pole `5` at `(0, 0, 100)`. -/
def bowtieVertices : Fin 6 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![1, -1, 1], ![1, 1, 1], ![-1, -1, 1], ![-1, 1, 1], ![0, 0, 100]]

theorem bowtieVertices_def :
    bowtieVertices =
      ![![0, 0, 0], ![1, -1, 1], ![1, 1, 1], ![-1, -1, 1], ![-1, 1, 1], ![0, 0, 100]] := by rfl

@[simp, grind =]
theorem bowtieVertices_apply (v : Fin 6) :
    bowtieVertices v =
      ![![0, 0, 0], ![1, -1, 1], ![1, 1, 1], ![-1, -1, 1], ![-1, 1, 1], ![0, 0, 100]] v := by rfl

private def bwVertInt : Fin 6 → Fin 3 → ℤ
  | 0 => ![0, 0, 0] | 1 => ![1, -1, 1] | 2 => ![1, 1, 1]
  | 3 => ![-1, -1, 1] | 4 => ![-1, 1, 1] | 5 => ![0, 0, 100]

private lemma bwVert_eq_int (v : Fin 6) (j : Fin 3) :
    bowtieVertices v j = (bwVertInt v j : ℝ) := by
  fin_cases v <;> fin_cases j <;> simp [bowtieVertices, bwVertInt]

theorem bowtieVertices_injective : Function.Injective bowtieVertices := by
  intro u v huv
  have hint : ∀ a b : Fin 6, (∀ j : Fin 3, bwVertInt a j = bwVertInt b j) → a = b := by decide
  refine hint u v fun j ↦ Int.cast_injective (α := ℝ) ?_
  simpa only [bwVert_eq_int] using congrFun huv j

private def bwNormInt : Fin 8 → Fin 3 → ℤ
  | 0 => ![-1, 0, 1] | 1 => ![1, -1, 0] | 2 => ![-1, 0, -1] | 3 => ![1, 1, 0]
  | 4 => ![-99, 0, -1] | 5 => ![1, -1, 0] | 6 => ![-99, 0, 1] | 7 => ![1, 1, 0]

private def bwNormVec (u : Fin 8) (j : Fin 3) : ℝ := (bwNormInt u j : ℝ)

private def bwNormSqInt : Fin 8 → ℤ
  | 0 | 1 | 2 | 3 | 5 | 7 => 2
  | 4 | 6 => 9802

private def bwCrossScaleInt : Fin 8 → ℤ
  | 0 | 1 | 2 | 3 | 4 | 6 => 2
  | 5 | 7 => 198

private noncomputable def bwNormScale (u : Fin 8) : ℝ := (√(bwNormSqInt u : ℝ))⁻¹

private lemma bwNormScale_pos (u : Fin 8) : 0 < bwNormScale u :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by fin_cases u <;> simp [bwNormSqInt]))

/-- Unit face normals of the bow-tie octahedral immersion matching `IsOrientedImmersion` on every
face of `octahedronSurfaceEmbedding`. -/
noncomputable def bowtieNormals : octahedronSurfaceEmbedding.Face → Fin 3 → ℝ :=
  fun u ↦
    ![(√2)⁻¹ • ![-1, 0, 1], (√2)⁻¹ • ![1, -1, 0],
      (√2)⁻¹ • ![-1, 0, -1], (√2)⁻¹ • ![1, 1, 0],
      (√9802)⁻¹ • ![-99, 0, -1], (√2)⁻¹ • ![1, -1, 0],
      (√9802)⁻¹ • ![-99, 0, 1], (√2)⁻¹ • ![1, 1, 0]] (octahedronFaceEquiv u)

theorem bowtieNormals_def :
    bowtieNormals = fun u ↦
      ![(√2)⁻¹ • ![-1, 0, 1], (√2)⁻¹ • ![1, -1, 0],
        (√2)⁻¹ • ![-1, 0, -1], (√2)⁻¹ • ![1, 1, 0],
        (√9802)⁻¹ • ![-99, 0, -1], (√2)⁻¹ • ![1, -1, 0],
        (√9802)⁻¹ • ![-99, 0, 1], (√2)⁻¹ • ![1, 1, 0]] (octahedronFaceEquiv u) := by rfl

@[simp, grind =]
theorem bowtieNormals_apply (u : octahedronSurfaceEmbedding.Face) :
    bowtieNormals u =
      ![(√2)⁻¹ • ![-1, 0, 1], (√2)⁻¹ • ![1, -1, 0],
        (√2)⁻¹ • ![-1, 0, -1], (√2)⁻¹ • ![1, 1, 0],
        (√9802)⁻¹ • ![-99, 0, -1], (√2)⁻¹ • ![1, -1, 0],
        (√9802)⁻¹ • ![-99, 0, 1], (√2)⁻¹ • ![1, 1, 0]] (octahedronFaceEquiv u) := by rfl

theorem bowtieNormals_symm (u : Fin 8) :
    bowtieNormals (octahedronFaceEquiv.symm u) =
      ![(√2)⁻¹ • ![-1, 0, 1], (√2)⁻¹ • ![1, -1, 0],
        (√2)⁻¹ • ![-1, 0, -1], (√2)⁻¹ • ![1, 1, 0],
        (√9802)⁻¹ • ![-99, 0, -1], (√2)⁻¹ • ![1, -1, 0],
        (√9802)⁻¹ • ![-99, 0, 1], (√2)⁻¹ • ![1, 1, 0]] u := by
  rw [bowtieNormals_apply, Equiv.apply_symm_apply]

private lemma bwNorm_eq_scale (u : Fin 8) :
    bowtieNormals (octahedronFaceEquiv.symm u) = bwNormScale u • bwNormVec u := by
  rw [bowtieNormals_symm]; ext j
  fin_cases u <;> fin_cases j <;> simp [bwNormScale, bwNormSqInt, bwNormVec, bwNormInt]

/-! ### 2. Oriented Immersion, Non-Folding, and Bow-Tie Vertex Holonomy -/

private abbrev octaEmb := octahedronSurfaceEmbedding
private abbrev octaTri := isTriangulation_octahedron
private abbrev octaOri := isConsistentOrientation_octahedron
private abbrev octaSimp := isSimpleDual_octahedron
private abbrev octaStr := (octaEmb.isTriangulation_iff.mp octaTri).1
private noncomputable abbrev bwAngle :=
  oppositeFaceAngle octaEmb octaTri octaOri octaSimp bowtieVertices
private noncomputable abbrev bwAxis :=
  dualDartAxisVec octaEmb octaStr octaOri octaSimp bowtieVertices
private noncomputable abbrev bwDartW :=
  livineBonzomDartWeight octaEmb octaTri octaOri octaSimp bowtieVertices bowtieNormals
private noncomputable abbrev bwWeight :=
  livineBonzomWeight octaEmb octaTri octaOri octaSimp bowtieVertices bowtieNormals

private lemma bw_sides_eq (u : Fin 8) : octaEmb.sides (octahedronFaceEquiv.symm u) = 3 := rfl

private lemma bw_side_eq (u : Fin 8) (i : Fin 3) :
    octaEmb.side (octahedronFaceEquiv.symm u) (Fin.cast (bw_sides_eq u).symm i) =
      octaSideFn u i := rfl

private lemma bw_triVert_eq (u : Fin 8) (i : Fin 3) :
    triVert octaEmb octaTri (octahedronFaceEquiv.symm u) i = (octaSideFn u i).fst := by
  rw [triVert_def, SimpleGraph.SurfaceEmbedding.faceVertex_def]
  exact congrArg (fun d : octaGraph.Dart ↦ d.fst) (bw_side_eq u i)

private lemma bw_faceOfDart_eq (d : octaGraph.Dart) :
    octaEmb.faceOfDart octaOri d = octahedronFaceEquiv.symm (octaInvFn d).1 := by
  have hr : octaSideFn (octaInvFn d).1 (octaInvFn d).2 = d :=
    (show ∀ e : octaGraph.Dart, octaSideFn (octaInvFn e).1 (octaInvFn e).2 = e by decide) d
  conv_lhs => rw [← hr, ← bw_side_eq (octaInvFn d).1 (octaInvFn d).2]
  exact octaEmb.faceOfDart_side _ _ _

private lemma unitVecCrossNorm_of_cross_eq {e₁ e₂ v : Fin 3 → ℝ} {c s : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hcr : e₁ ⨯₃ e₂ = -(c • v)) (hv : v ⬝ᵥ v = s) :
    e₁ ⨯₃ e₂ ≠ 0 ∧ (√s)⁻¹ • v = EuclideanGeometry.unitVecCrossNorm e₁ e₂ := by
  have hrev : e₂ ⨯₃ e₁ = c • v := by rw [← cross_anticomm, hcr, neg_neg]
  have hdot : (e₂ ⨯₃ e₁) ⬝ᵥ (e₂ ⨯₃ e₁) = c ^ 2 * s := by
    rw [hrev, smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul]; ring
  have hne : e₁ ⨯₃ e₂ ≠ 0 := fun h0 ↦ by
    have h1 : (e₂ ⨯₃ e₁) ⬝ᵥ (e₂ ⨯₃ e₁) = 0 := by
      rw [← cross_anticomm, h0, neg_zero, zero_dotProduct]
    have : 0 < c ^ 2 * s := by positivity
    linarith
  have hinv : (c * √s)⁻¹ * c = (√s)⁻¹ := by
    have hs' : √s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    field_simp [hc.ne', hs']
  exact ⟨hne, by rw [EuclideanGeometry.unitVecCrossNorm_def, hdot, hrev,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, smul_smul, hinv]⟩

private def bwFaceCoord (a : Fin 8) (k c : Fin 3) : ℤ := bwVertInt (octaSideFn a k).fst c

theorem isOrientedImmersion_bowtie :
    IsOrientedImmersion octahedronSurfaceEmbedding isTriangulation_octahedron
      isConsistentOrientation_octahedron bowtieVertices bowtieNormals := by
  rw [isOrientedImmersion_iff]
  intro f
  obtain ⟨u, rfl⟩ := octahedronFaceEquiv.symm.surjective f
  rw [bwNorm_eq_scale, bwNormScale]
  have hc_pos : (0 : ℝ) < (bwCrossScaleInt u : ℝ) := by
    exact_mod_cast (show 0 < bwCrossScaleInt u by fin_cases u <;> decide)
  have hs_pos : (0 : ℝ) < (bwNormSqInt u : ℝ) := by
    exact_mod_cast (show 0 < bwNormSqInt u by fin_cases u <;> decide)
  have hcr : (bowtieVertices (triVert octaEmb octaTri (octahedronFaceEquiv.symm u) 1) -
      bowtieVertices (triVert octaEmb octaTri (octahedronFaceEquiv.symm u) 0)) ⨯₃
      (bowtieVertices (triVert octaEmb octaTri (octahedronFaceEquiv.symm u) 2) -
      bowtieVertices (triVert octaEmb octaTri (octahedronFaceEquiv.symm u) 0)) =
      -((bwCrossScaleInt u : ℝ) • bwNormVec u) := by
    have hint : ∀ a : Fin 8,
        ((bwFaceCoord a 1 1 - bwFaceCoord a 0 1) * (bwFaceCoord a 2 2 - bwFaceCoord a 0 2) -
         (bwFaceCoord a 1 2 - bwFaceCoord a 0 2) * (bwFaceCoord a 2 1 - bwFaceCoord a 0 1) =
          -(bwCrossScaleInt a * bwNormInt a 0)) ∧
        ((bwFaceCoord a 1 2 - bwFaceCoord a 0 2) * (bwFaceCoord a 2 0 - bwFaceCoord a 0 0) -
         (bwFaceCoord a 1 0 - bwFaceCoord a 0 0) * (bwFaceCoord a 2 2 - bwFaceCoord a 0 2) =
          -(bwCrossScaleInt a * bwNormInt a 1)) ∧
        ((bwFaceCoord a 1 0 - bwFaceCoord a 0 0) * (bwFaceCoord a 2 1 - bwFaceCoord a 0 1) -
         (bwFaceCoord a 1 1 - bwFaceCoord a 0 1) * (bwFaceCoord a 2 0 - bwFaceCoord a 0 0) =
          -(bwCrossScaleInt a * bwNormInt a 2)) := by decide
    ext j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp [Fin.ext_iff]
    rcases hj with rfl | rfl | rfl <;>
      simp only [bw_triVert_eq, cross_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, bwVert_eq_int, bwNormVec]
    · exact_mod_cast (hint u).1
    · exact_mod_cast (hint u).2.1
    · exact_mod_cast (hint u).2.2
  have hsq : bwNormVec u ⬝ᵥ bwNormVec u = (bwNormSqInt u : ℝ) := by
    simp only [dotProduct, bwNormVec]
    exact_mod_cast (show ∀ a : Fin 8,
      ∑ c : Fin 3, bwNormInt a c * bwNormInt a c = bwNormSqInt a by decide) u
  exact unitVecCrossNorm_of_cross_eq hc_pos hs_pos hcr hsq

theorem isNonFoldingImmersion_bowtie :
    IsNonFoldingImmersion octahedronSurfaceEmbedding isTriangulation_octahedron
      isConsistentOrientation_octahedron bowtieVertices bowtieNormals := by
  refine isNonFoldingImmersion_iff.mpr ⟨isOrientedImmersion_bowtie, fun d ↦ ?_⟩
  rw [bw_faceOfDart_eq d, bw_faceOfDart_eq d.symm, bwNorm_eq_scale, bwNorm_eq_scale]
  set u₁ : Fin 8 := (octaInvFn d).1; set u₂ : Fin 8 := (octaInvFn d.symm).1
  have hsep : 0 < bwNormInt u₁ 0 * bwNormInt u₂ 0 ∨
      (bwNormInt u₁ 2 ≠ 0 ∧ bwNormInt u₂ 2 = 0) ∨ (bwNormInt u₁ 2 = 0 ∧ bwNormInt u₂ 2 ≠ 0) :=
    (show ∀ e : octaGraph.Dart,
      0 < bwNormInt (octaInvFn e).1 0 * bwNormInt (octaInvFn e.symm).1 0 ∨
      (bwNormInt (octaInvFn e).1 2 ≠ 0 ∧ bwNormInt (octaInvFn e.symm).1 2 = 0) ∨
      (bwNormInt (octaInvFn e).1 2 = 0 ∧ bwNormInt (octaInvFn e.symm).1 2 ≠ 0) by decide) d
  intro heq
  have hs1 := bwNormScale_pos u₁; have hs2 := bwNormScale_pos u₂
  rcases hsep with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hc := congrFun heq 0
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, bwNormVec] at hc
    have hprod : (0 : ℝ) < (bwNormInt u₁ 0 : ℝ) * (bwNormInt u₂ 0 : ℝ) := by exact_mod_cast h0
    have hmul : (bwNormScale u₁ * (bwNormInt u₁ 0 : ℝ)) *
        (bwNormScale u₂ * (bwNormInt u₂ 0 : ℝ)) =
        -(bwNormScale u₂ * (bwNormInt u₂ 0 : ℝ)) ^ 2 := by rw [hc]; ring
    have hpos : 0 < (bwNormScale u₁ * bwNormScale u₂) *
        ((bwNormInt u₁ 0 : ℝ) * (bwNormInt u₂ 0 : ℝ)) := by positivity
    nlinarith [sq_nonneg (bwNormScale u₂ * (bwNormInt u₂ 0 : ℝ))]
  · have hc := congrFun heq 2
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, bwNormVec, h2,
      Int.cast_zero, mul_zero, neg_zero] at hc
    exact mul_ne_zero hs1.ne' (by exact_mod_cast h1) hc
  · have hc := congrFun heq 2
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, bwNormVec, h1,
      Int.cast_zero, mul_zero] at hc
    exact neg_ne_zero.mpr (mul_ne_zero hs2.ne' (by exact_mod_cast h2)) hc.symm

private lemma bw_north_link_shift :
    ∃ (hlen : octaEmb.linkLen 0 = 4) (s : Fin 4), ∀ m : Fin 4,
      vertexLinkRevDart octaEmb octaOri 0 (Fin.cast hlen.symm m) =
        octaRevCycle 0 ((finRotate 4)^[m.1] s) :=
  linkLen_and_revDart_shift octaOri octaRevCycle (by decide) (by decide) (by decide)
    (fun u m ↦ by
      obtain ⟨f, i, h1, h2⟩ := octa_rev_step u m
      exact ⟨octahedronFaceEquiv.symm f, i, h1, h2⟩) 0

theorem fanHolonomy_bowtie_north :
    EuclideanGeometry.fanHolonomy
      (vertexFan octahedronSurfaceEmbedding isConsistentOrientation_octahedron bowtieVertices 0) =
      1 := by
  obtain ⟨hlen, s, hshift⟩ := bw_north_link_shift
  have hsnd : ∀ k : Fin 4, (octaRevCycle 0 k).snd = ![2, 1, 4, 3] k := by decide
  have hdot : ∀ k : Fin 4,
      (bowtieVertices (octaRevCycle 0 k).snd - bowtieVertices 0) ⬝ᵥ
        (bowtieVertices (octaRevCycle 0 k).snd - bowtieVertices 0) = 3 := fun k ↦ by
    rw [hsnd]
    fin_cases k <;> simp [bowtieVertices, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hfan : (fun m : Fin 4 ↦ vertexFan octaEmb octaOri bowtieVertices 0
      (Fin.cast hlen.symm m)) =
      fun m : Fin 4 ↦ EuclideanGeometry.bowtieFan ((finRotate 4)^[s.1] m) := by
    funext m
    rw [vertexFan_def]; dsimp only
    have hcomm : (finRotate 4)^[m.1] s = (finRotate 4)^[s.1] m := by
      fin_cases s <;> fin_cases m <;> decide
    rw [hshift m, hcomm, hdot, hsnd]
    generalize (finRotate 4)^[s.1] m = k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp [Fin.ext_iff]
    rcases hk with rfl | rfl | rfl | rfl <;>
      · rw [EuclideanGeometry.bowtieFan_def]
        ext j; fin_cases j <;> simp [bowtieVertices]
  rw [fanHolonomy_cast hlen, hfan,
    fanHolonomy_comp_finRotate_iterate EuclideanGeometry.bowtieFan_isUnit
      EuclideanGeometry.bowtieFan_noncollinear s.1,
    EuclideanGeometry.fanHolonomy_bowtieFan]

theorem not_isHemisphereLinkEmbedding_bowtie :
    ¬ IsHemisphereLinkEmbedding octahedronSurfaceEmbedding isTriangulation_octahedron
      isConsistentOrientation_octahedron bowtieVertices bowtieNormals := by
  intro h
  obtain ⟨_, hhem⟩ := isHemisphereLinkEmbedding_iff.mp h
  obtain ⟨F, hz, hsimp⟩ := hhem 0
  obtain ⟨hlen, _, _⟩ := bw_north_link_shift
  have hsimple : EuclideanGeometry.IsSimpleHemisphereFan
      (vertexFan octaEmb octaOri bowtieVertices 0) := by
    refine EuclideanGeometry.isSimpleHemisphereFan_iff.mpr
      ⟨by omega, isOrientedImmersion_bowtie.vertexFan_dot_self 0, F, hz, ?_⟩
    rw [EuclideanGeometry.gnomonicPolygonZ_def]
    simpa only [EuclideanGeometry.gnomonicProjZ_def] using hsimp
  have hneg := EuclideanGeometry.fanHolonomy_eq_neg_one_of_isSimpleHemisphereFan hsimple
  rw [fanHolonomy_bowtie_north] at hneg
  have h1 : TauCeti.SU2.torusHom (1 : Circle) = TauCeti.SU2.torusHom (-1 : Circle) := by
    rw [map_one, hneg]
  have hc : (1 : ℂ) = -1 :=
    congrArg (fun z : Circle ↦ (z : ℂ)) (TauCeti.SU2.torusHom_injective h1)
  norm_num at hc

/-! ### 3. Edge-Weight Bounds, Bottom-Cycle Symmetry, and Nonvanishing Partition Function -/

private def bwEdgeSpec : Fin 12 → Fin 8 × Fin 8 × Fin 3 × Fin 3
  | 0 => (0, 1, 0, 2) | 1 => (1, 2, 0, 2) | 2 => (2, 3, 0, 2) | 3 => (3, 0, 0, 2)
  | 4 => (0, 4, 1, 1) | 5 => (1, 5, 1, 1) | 6 => (2, 6, 1, 1) | 7 => (3, 7, 1, 1)
  | 8 => (4, 5, 2, 0) | 9 => (5, 6, 2, 0) | 10 => (6, 7, 2, 0) | 11 => (7, 4, 2, 0)

private def bwCubeEdge (k : Fin 12) : Sym2 (Fin 8) := s((bwEdgeSpec k).1, (bwEdgeSpec k).2.1)

private def bwCornerSq1 (u : Fin 8) (i : Fin 3) : ℤ :=
  let v₃ := (octaSideFn u (finRotate 3 (finRotate 3 i))).fst
  ∑ c : Fin 3, (bwVertInt (octaSideFn u i).fst c - bwVertInt v₃ c) ^ 2

private def bwCornerSq2 (u : Fin 8) (i : Fin 3) : ℤ :=
  let v₃ := (octaSideFn u (finRotate 3 (finRotate 3 i))).fst
  ∑ c : Fin 3, (bwVertInt (octaSideFn u i).snd c - bwVertInt v₃ c) ^ 2

private def bwCornerDot (u : Fin 8) (i : Fin 3) : ℤ :=
  let v₃ := (octaSideFn u (finRotate 3 (finRotate 3 i))).fst
  ∑ c : Fin 3, (bwVertInt (octaSideFn u i).fst c - bwVertInt v₃ c) *
    (bwVertInt (octaSideFn u i).snd c - bwVertInt v₃ c)

private lemma dualDartEquiv_octaSide {u v : Fin 8} (h : cubeGraph.Adj u v) {i j : Fin 3}
    (hp : (octaSideFn u i).symm = octaSideFn v j) :
    octaEmb.dualDartEquiv octaStr octaOri octaSimp
      ⟨(octahedronFaceEquiv.symm u, octahedronFaceEquiv.symm v),
        (octa_dual_adj_iff u v).mpr h⟩ = octaSideFn u i := by
  have hsymm : (octaEmb.dualDartEquiv octaStr octaOri octaSimp).symm (octaSideFn u i) =
      ⟨(octahedronFaceEquiv.symm u, octahedronFaceEquiv.symm v),
        (octa_dual_adj_iff u v).mpr h⟩ :=
    SimpleGraph.Dart.ext _ _ (Prod.ext
      (by rw [octaEmb.dualDartEquiv_symm_fst, ← bw_side_eq u i, octaEmb.faceOfDart_side])
      (by rw [octaEmb.dualDartEquiv_symm_snd, hp, ← bw_side_eq v j, octaEmb.faceOfDart_side]))
  rw [← hsymm, Equiv.apply_symm_apply]

private lemma oppositeFaceAngle_octaSide {u v : Fin 8} (h : cubeGraph.Adj u v) {i j : Fin 3}
    (hp : (octaSideFn u i).symm = octaSideFn v j) :
    bwAngle ⟨(octahedronFaceEquiv.symm u, octahedronFaceEquiv.symm v),
      (octa_dual_adj_iff u v).mpr h⟩ =
      Real.arccos ((bwCornerDot u i : ℝ) /
        (√(bwCornerSq1 u i : ℝ) * √(bwCornerSq2 u i : ℝ))) := by
  rw [bwAngle, oppositeFaceAngle_def, dualDartEquiv_octaSide h hp]; dsimp only
  have hv₃ : oppositeVertex octaEmb octaTri octaOri (octaSideFn u i) =
      (octaSideFn u (finRotate 3 (finRotate 3 i))).fst := by
    rw [← bw_side_eq u i, oppositeVertex_side_cast, bw_triVert_eq]
  rw [hv₃]; set v₃ := (octaSideFn u (finRotate 3 (finRotate 3 i))).fst
  have h1 : (bowtieVertices (octaSideFn u i).fst - bowtieVertices v₃) ⬝ᵥ
      (bowtieVertices (octaSideFn u i).fst - bowtieVertices v₃) = (bwCornerSq1 u i : ℝ) := by
    simp only [dotProduct, Pi.sub_apply, bwVert_eq_int, bwCornerSq1, sq]; push_cast; rfl
  have h2 : (bowtieVertices (octaSideFn u i).snd - bowtieVertices v₃) ⬝ᵥ
      (bowtieVertices (octaSideFn u i).snd - bowtieVertices v₃) = (bwCornerSq2 u i : ℝ) := by
    simp only [dotProduct, Pi.sub_apply, bwVert_eq_int, bwCornerSq2, sq]; push_cast; rfl
  have h12 : (bowtieVertices (octaSideFn u i).fst - bowtieVertices v₃) ⬝ᵥ
      (bowtieVertices (octaSideFn u i).snd - bowtieVertices v₃) = (bwCornerDot u i : ℝ) := by
    simp only [dotProduct, Pi.sub_apply, bwVert_eq_int, bwCornerDot]; push_cast; rfl
  rw [smul_dotProduct, dotProduct_smul, h1, h2, h12, smul_eq_mul, smul_eq_mul]; congr 1; ring

private abbrev bwCornerOk (d s₁ s₂ p q : ℤ) : Prop :=
  0 < q ∧ 0 ≤ p ∧ 0 < s₁ ∧ 0 < s₂ ∧ d ^ 2 < s₁ * s₂ ∧
  ((0 ≤ q - p ∧ 0 ≤ d ∧ (q - p) ^ 2 * (s₁ * s₂) ≤ (q + p) ^ 2 * d ^ 2) ∨
   (q - p ≤ 0 ∧ d ≤ 0 ∧ (q + p) ^ 2 * d ^ 2 ≤ (q - p) ^ 2 * (s₁ * s₂)))

private lemma tan_half_arccos_div_sq_le_rat {d s₁ s₂ p q : ℤ} (hchk : bwCornerOk d s₁ s₂ p q) :
    Real.tan (Real.arccos ((d : ℝ) / (√(s₁ : ℝ) * √(s₂ : ℝ))) / 2) ^ 2 ≤ (p : ℝ) / q := by
  rcases hchk with ⟨hqz, hpz, hs1z, hs2z, hcsz, hcase⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast hqz
  have hp : (0 : ℝ) ≤ p := by exact_mod_cast hpz
  have hs1 : (0 : ℝ) < s₁ := by exact_mod_cast hs1z
  have hs2 : (0 : ℝ) < s₂ := by exact_mod_cast hs2z
  have hcs : (d : ℝ) ^ 2 < s₁ * s₂ := by exact_mod_cast hcsz
  have hden_pos : 0 < √(s₁ : ℝ) * √(s₂ : ℝ) := by positivity
  have hden_sq : (√(s₁ : ℝ) * √(s₂ : ℝ)) ^ 2 = s₁ * s₂ := by
    rw [mul_pow, Real.sq_sqrt hs1.le, Real.sq_sqrt hs2.le]
  have hlin : ((q : ℝ) - p) * (√(s₁ : ℝ) * √(s₂ : ℝ)) ≤ ((q : ℝ) + p) * d := by
    rcases hcase with ⟨h1, h2, hsq⟩ | ⟨h1, h2, hsq⟩
    · have h1r : (0 : ℝ) ≤ q - p := by exact_mod_cast h1
      have h2r : (0 : ℝ) ≤ d := by exact_mod_cast h2
      have hle2 : (((q : ℝ) - p) * (√(s₁ : ℝ) * √(s₂ : ℝ))) ^ 2 ≤ (((q : ℝ) + p) * d) ^ 2 := by
        rw [mul_pow, hden_sq, mul_pow]; exact_mod_cast hsq
      have : 0 ≤ ((q : ℝ) - p) * (√(s₁ : ℝ) * √(s₂ : ℝ)) := by positivity
      have : 0 ≤ ((q : ℝ) + p) * d := by positivity
      nlinarith [sq_nonneg (((q : ℝ) - p) * (√(s₁ : ℝ) * √(s₂ : ℝ)) - ((q : ℝ) + p) * d)]
    · have h1r : (q : ℝ) - p ≤ 0 := by exact_mod_cast h1
      have h2r : (d : ℝ) ≤ 0 := by exact_mod_cast h2
      have hsqr : ((q : ℝ) + p) ^ 2 * (d : ℝ) ^ 2 ≤ ((q : ℝ) - p) ^ 2 * (s₁ * s₂) := by
        exact_mod_cast hsq
      have hle2 : (((q : ℝ) + p) * (-d)) ^ 2 ≤ (((p : ℝ) - q) * (√(s₁ : ℝ) * √(s₂ : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, hden_sq]; linarith
      have : 0 ≤ ((p : ℝ) - q) * (√(s₁ : ℝ) * √(s₂ : ℝ)) := mul_nonneg (by linarith) hden_pos.le
      have : 0 ≤ ((q : ℝ) + p) * (-d) := mul_nonneg (by linarith) (by linarith)
      nlinarith [sq_nonneg (((p : ℝ) - q) * (√(s₁ : ℝ) * √(s₂ : ℝ)) - ((q : ℝ) + p) * (-d))]
  set c := (d : ℝ) / (√(s₁ : ℝ) * √(s₂ : ℝ))
  have hc_abs : c ^ 2 < 1 := by
    rw [show c = (d : ℝ) / (√(s₁ : ℝ) * √(s₂ : ℝ)) from rfl, div_pow, hden_sq,
      div_lt_one (by positivity)]; exact hcs
  have hc1 : -1 < c := by nlinarith [sq_nonneg (c + 1)]
  have hc2 : c < 1 := by nlinarith [sq_nonneg (c - 1)]
  have hnum : 0 ≤ (1 - c) / (1 + c) := div_nonneg (by linarith) (by linarith)
  have htan := tan_half_arccos_eq hc1 hc2 (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt hnum, mul_div_cancel₀ _ (by linarith : 1 + c ≠ 0)])
  rw [htan, Real.sq_sqrt hnum, div_le_iff₀ (by linarith)]
  have hA : (1 - (p : ℝ) / q) * (√(s₁ : ℝ) * √(s₂ : ℝ)) ≤ (1 + (p : ℝ) / q) * d := by
    rw [show (1 - (p : ℝ) / q) * (√(s₁ : ℝ) * √(s₂ : ℝ)) =
        ((q : ℝ) - p) * (√(s₁ : ℝ) * √(s₂ : ℝ)) / q by field_simp [hq.ne'],
      show (1 + (p : ℝ) / q) * d = ((q : ℝ) + p) * d / q by field_simp [hq.ne']]
    exact div_le_div_of_nonneg_right hlin hq.le
  have h1 : 1 - (p : ℝ) / q ≤ (1 + (p : ℝ) / q) * c := calc
    1 - (p : ℝ) / q ≤ ((1 + (p : ℝ) / q) * d) / (√(s₁ : ℝ) * √(s₂ : ℝ)) :=
      (le_div_iff₀ hden_pos).mpr hA
    _ = (1 + (p : ℝ) / q) * c := by rw [mul_div_assoc]
  linarith

private lemma norm_bwDartW_le {e : octaEmb.dualGraph.Dart} {A B M : ℝ} (hM : 0 ≤ M)
    (h1 : Real.tan (bwAngle e / 2) ^ 2 ≤ A) (h2 : Real.tan (bwAngle e.symm / 2) ^ 2 ≤ B)
    (hAB : A * B ≤ M ^ 4) : ‖bwDartW e‖ ≤ M := by
  rw [bwDartW, livineBonzomDartWeight_def, norm_mul]
  set ϑ := dihedralAngle octaEmb octaStr octaOri octaSimp bowtieVertices bowtieNormals e
  have hexp : ‖Complex.exp (Complex.I * (ϑ : ℂ) / 2)‖ = 1 := by
    rw [show Complex.I * (ϑ : ℂ) / 2 = ((ϑ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  set t₁ := Real.tan (bwAngle e / 2); set t₂ := Real.tan (bwAngle e.symm / 2)
  have ht1 : 0 < t₁ := isOrientedImmersion_bowtie.tan_half_oppositeFaceAngle_pos octaSimp e
  have ht2 : 0 < t₂ := isOrientedImmersion_bowtie.tan_half_oppositeFaceAngle_pos octaSimp e.symm
  rw [hexp, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : (t₁ * t₂) ^ 2 ≤ (M ^ 2) ^ 2 := calc
    (t₁ * t₂) ^ 2 = t₁ ^ 2 * t₂ ^ 2 := by ring
    _ ≤ A * B := mul_le_mul h1 h2 (sq_nonneg t₂) (le_trans (sq_nonneg t₁) h1)
    _ ≤ M ^ 4 := hAB
    _ = (M ^ 2) ^ 2 := by ring
  have hprod : t₁ * t₂ ≤ M ^ 2 := by
    nlinarith [sq_nonneg (t₁ * t₂ - M ^ 2), mul_pos ht1 ht2, sq_nonneg M]
  exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq hM)

private def bwBoundSpec : Fin 12 → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
  | 0 | 2 => (1, 3, 1, 9, 1, 2) | 1 | 3 => (1, 9, 1, 3, 1, 2)
  | 4 | 6 => (1, 2, 1, 9802, 1, 6) | 5 | 7 => (2, 1, 2, 9801, 1, 6)
  | 8 | 9 | 10 | 11 => (1, 1, 1, 1, 1, 1)

private noncomputable def bwEdgeBound (k : Fin 12) : ℝ :=
  ((bwBoundSpec k).2.2.2.2.1 : ℝ) / ((bwBoundSpec k).2.2.2.2.2 : ℝ)

private lemma bw_edge_norm_le (k : Fin 12) :
    ‖bwWeight s(octahedronFaceEquiv.symm (bwEdgeSpec k).1,
      octahedronFaceEquiv.symm (bwEdgeSpec k).2.1)‖ ≤ bwEdgeBound k := by
  have hadj : cubeGraph.Adj (bwEdgeSpec k).1 (bwEdgeSpec k).2.1 :=
    (show ∀ i : Fin 12, cubeGraph.Adj (bwEdgeSpec i).1 (bwEdgeSpec i).2.1 by decide) k
  have hp : (octaSideFn (bwEdgeSpec k).1 (bwEdgeSpec k).2.2.1).symm =
      octaSideFn (bwEdgeSpec k).2.1 (bwEdgeSpec k).2.2.2 :=
    (show ∀ i : Fin 12, (octaSideFn (bwEdgeSpec i).1 (bwEdgeSpec i).2.2.1).symm =
      octaSideFn (bwEdgeSpec i).2.1 (bwEdgeSpec i).2.2.2 by decide) k
  let e : octaEmb.dualGraph.Dart :=
    ⟨(octahedronFaceEquiv.symm (bwEdgeSpec k).1, octahedronFaceEquiv.symm (bwEdgeSpec k).2.1),
      (octa_dual_adj_iff _ _).mpr hadj⟩
  change ‖bwWeight e.edge‖ ≤ bwEdgeBound k
  rw [bwWeight, livineBonzomWeight_dart_edge]
  set p₁ := (bwBoundSpec k).1; set q₁ := (bwBoundSpec k).2.1
  set p₂ := (bwBoundSpec k).2.2.1; set q₂ := (bwBoundSpec k).2.2.2.1
  set mN := (bwBoundSpec k).2.2.2.2.1; set mD := (bwBoundSpec k).2.2.2.2.2
  have hdec : 0 ≤ mN ∧ 0 < mD ∧ 0 < q₁ ∧ 0 < q₂ ∧ p₁ * p₂ * mD ^ 4 ≤ mN ^ 4 * (q₁ * q₂) :=
    (show ∀ i : Fin 12, let s := bwBoundSpec i; 0 ≤ s.2.2.2.2.1 ∧ 0 < s.2.2.2.2.2 ∧
      0 < s.2.1 ∧ 0 < s.2.2.2.1 ∧
      s.1 * s.2.2.1 * s.2.2.2.2.2 ^ 4 ≤ s.2.2.2.2.1 ^ 4 * (s.2.1 * s.2.2.2.1) by decide) k
  have hmN : (0 : ℝ) ≤ mN := by exact_mod_cast hdec.1
  have hmD : (0 : ℝ) < mD := by exact_mod_cast hdec.2.1
  have hq1 : (0 : ℝ) < q₁ := by exact_mod_cast hdec.2.2.1
  have hq2 : (0 : ℝ) < q₂ := by exact_mod_cast hdec.2.2.2.1
  have hAB : ((p₁ : ℝ) / q₁) * ((p₂ : ℝ) / q₂) ≤ (bwEdgeBound k) ^ 4 := by
    rw [bwEdgeBound, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hdec.2.2.2.2
  refine norm_bwDartW_le (div_nonneg hmN hmD.le) ?_ ?_ hAB
  · rw [oppositeFaceAngle_octaSide hadj hp]
    exact tan_half_arccos_div_sq_le_rat ((show ∀ i : Fin 12,
      bwCornerOk (bwCornerDot (bwEdgeSpec i).1 (bwEdgeSpec i).2.2.1)
        (bwCornerSq1 (bwEdgeSpec i).1 (bwEdgeSpec i).2.2.1)
        (bwCornerSq2 (bwEdgeSpec i).1 (bwEdgeSpec i).2.2.1)
        (bwBoundSpec i).1 (bwBoundSpec i).2.1 by decide) k)
  · change Real.tan (bwAngle ⟨(octahedronFaceEquiv.symm (bwEdgeSpec k).2.1,
      octahedronFaceEquiv.symm (bwEdgeSpec k).1), _⟩ / 2) ^ 2 ≤ (p₂ : ℝ) / q₂
    rw [oppositeFaceAngle_octaSide hadj.symm (by rw [← hp, SimpleGraph.Dart.symm_symm])]
    exact tan_half_arccos_div_sq_le_rat ((show ∀ i : Fin 12,
      bwCornerOk (bwCornerDot (bwEdgeSpec i).2.1 (bwEdgeSpec i).2.2.2)
        (bwCornerSq1 (bwEdgeSpec i).2.1 (bwEdgeSpec i).2.2.2)
        (bwCornerSq2 (bwEdgeSpec i).2.1 (bwEdgeSpec i).2.2.2)
        (bwBoundSpec i).2.2.1 (bwBoundSpec i).2.2.2.1 by decide) k)

private def bwEdgeCrossInt (u v : Fin 8) : ℤ :=
  let d (c : Fin 3) := bwVertInt (octaSideFn u 2).fst c - bwVertInt (octaSideFn u 2).snd c
  (d 1 * bwNormInt u 2 - d 2 * bwNormInt u 1) * bwNormInt v 0 +
  (d 2 * bwNormInt u 0 - d 0 * bwNormInt u 2) * bwNormInt v 1 +
  (d 0 * bwNormInt u 1 - d 1 * bwNormInt u 0) * bwNormInt v 2

private lemma bw_axis_cross_eq {u v : Fin 8} (h : cubeGraph.Adj u v)
    (hp : (octaSideFn u 2).symm = octaSideFn v 0)
    (hsq : ∑ k : Fin 3,
      (bwVertInt (octaSideFn u 2).fst k - bwVertInt (octaSideFn u 2).snd k) ^ 2 = 9803) :
    (bwAxis ⟨(octahedronFaceEquiv.symm u, octahedronFaceEquiv.symm v),
        (octa_dual_adj_iff u v).mpr h⟩ ⨯₃ bowtieNormals (octahedronFaceEquiv.symm u)) ⬝ᵥ
      bowtieNormals (octahedronFaceEquiv.symm v) =
      (√(9803 : ℝ))⁻¹ * bwNormScale u * bwNormScale v * (bwEdgeCrossInt u v : ℝ) := by
  rw [bwAxis, dualDartAxisVec_def, dualDartEquiv_octaSide h hp]; dsimp only
  have hw : (bowtieVertices (octaSideFn u 2).fst - bowtieVertices (octaSideFn u 2).snd) ⬝ᵥ
      (bowtieVertices (octaSideFn u 2).fst - bowtieVertices (octaSideFn u 2).snd) = 9803 := by
    simp only [dotProduct, Pi.sub_apply, bwVert_eq_int, ← sq]; exact_mod_cast hsq
  have hcr' : ((bowtieVertices (octaSideFn u 2).fst - bowtieVertices (octaSideFn u 2).snd) ⨯₃
      bwNormVec u) ⬝ᵥ bwNormVec v = (bwEdgeCrossInt u v : ℝ) := by
    simp only [dotProduct, Fin.sum_univ_three, cross_apply, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      bwVert_eq_int, bwNormVec, bwEdgeCrossInt]; push_cast; rfl
  rw [hw, bwNorm_eq_scale u, bwNorm_eq_scale v, LinearMap.map_smul₂, map_smul, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcr']; ring

private lemma bw_bot_conj_pair {u₁ v₁ u₂ v₂ : Fin 8}
    (hchk : cubeGraph.Adj u₁ v₁ ∧ cubeGraph.Adj u₂ v₂ ∧
      (octaSideFn u₁ 2).symm = octaSideFn v₁ 0 ∧ (octaSideFn u₂ 2).symm = octaSideFn v₂ 0 ∧
      bwCornerDot u₁ 2 = bwCornerDot v₂ 0 ∧ bwCornerSq1 u₁ 2 = bwCornerSq2 v₂ 0 ∧
      bwCornerSq2 u₁ 2 = bwCornerSq1 v₂ 0 ∧ bwCornerDot v₁ 0 = bwCornerDot u₂ 2 ∧
      bwCornerSq1 v₁ 0 = bwCornerSq2 u₂ 2 ∧ bwCornerSq2 v₁ 0 = bwCornerSq1 u₂ 2 ∧
      bwNormSqInt u₂ * bwNormSqInt v₂ = bwNormSqInt u₁ * bwNormSqInt v₁ ∧
      (∑ k : Fin 3, bwNormInt u₂ k * bwNormInt v₂ k) =
        (∑ k : Fin 3, bwNormInt u₁ k * bwNormInt v₁ k) ∧
      (∑ k : Fin 3,
        (bwVertInt (octaSideFn u₁ 2).fst k - bwVertInt (octaSideFn u₁ 2).snd k) ^ 2 = 9803) ∧
      (∑ k : Fin 3,
        (bwVertInt (octaSideFn u₂ 2).fst k - bwVertInt (octaSideFn u₂ 2).snd k) ^ 2 = 9803) ∧
      bwEdgeCrossInt u₂ v₂ = -bwEdgeCrossInt u₁ v₁ ∧ bwEdgeCrossInt u₁ v₁ ≠ 0) :
    bwWeight s(octahedronFaceEquiv.symm u₂, octahedronFaceEquiv.symm v₂) =
      starRingEnd ℂ (bwWeight s(octahedronFaceEquiv.symm u₁, octahedronFaceEquiv.symm v₁)) := by
  rcases hchk with ⟨h1, h2, hp1, hp2, hd1, hs1a, hs1b, hd2, hs2a, hs2b, hnsq, hndot,
    hside1, hside2, hcr, hcr_ne⟩
  let e₁ : octaEmb.dualGraph.Dart :=
    ⟨(octahedronFaceEquiv.symm u₁, octahedronFaceEquiv.symm v₁), (octa_dual_adj_iff u₁ v₁).mpr h1⟩
  let e₂ : octaEmb.dualGraph.Dart :=
    ⟨(octahedronFaceEquiv.symm u₂, octahedronFaceEquiv.symm v₂), (octa_dual_adj_iff u₂ v₂).mpr h2⟩
  change bwWeight e₂.edge = starRingEnd ℂ (bwWeight e₁.edge)
  rw [bwWeight, livineBonzomWeight_dart_edge, livineBonzomWeight_dart_edge]
  have hsp : bwNormScale u₂ * bwNormScale v₂ = bwNormScale u₁ * bwNormScale v₁ := by
    have hpos : ∀ a : Fin 8, (0 : ℝ) ≤ (bwNormSqInt a : ℝ) := fun a ↦ by
      fin_cases a <;> simp [bwNormSqInt]
    simp only [bwNormScale, ← mul_inv, ← Real.sqrt_mul (hpos _)]; congr 2; exact_mod_cast hnsq
  have hphi1 : bwAngle e₁ = bwAngle e₂.symm := by
    change bwAngle ⟨(octahedronFaceEquiv.symm u₁, octahedronFaceEquiv.symm v₁), _⟩ =
      bwAngle ⟨(octahedronFaceEquiv.symm v₂, octahedronFaceEquiv.symm u₂), _⟩
    rw [oppositeFaceAngle_octaSide h1 hp1,
      oppositeFaceAngle_octaSide h2.symm (by rw [← hp2, SimpleGraph.Dart.symm_symm]),
      hd1, hs1a, hs1b, mul_comm (√_)]
  have hphi2 : bwAngle e₁.symm = bwAngle e₂ := by
    change bwAngle ⟨(octahedronFaceEquiv.symm v₁, octahedronFaceEquiv.symm u₁), _⟩ =
      bwAngle ⟨(octahedronFaceEquiv.symm u₂, octahedronFaceEquiv.symm v₂), _⟩
    rw [oppositeFaceAngle_octaSide h1.symm (by rw [← hp1, SimpleGraph.Dart.symm_symm]),
      oppositeFaceAngle_octaSide h2 hp2, hd2, hs2a, hs2b, mul_comm (√_)]
  have hnd : bowtieNormals e₂.fst ⬝ᵥ bowtieNormals e₂.snd =
      bowtieNormals e₁.fst ⬝ᵥ bowtieNormals e₁.snd := by
    change bowtieNormals (octahedronFaceEquiv.symm u₂) ⬝ᵥ
      bowtieNormals (octahedronFaceEquiv.symm v₂) =
      bowtieNormals (octahedronFaceEquiv.symm u₁) ⬝ᵥ bowtieNormals (octahedronFaceEquiv.symm v₁)
    rw [bwNorm_eq_scale, bwNorm_eq_scale, bwNorm_eq_scale, bwNorm_eq_scale,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hnd' : bwNormVec u₂ ⬝ᵥ bwNormVec v₂ = bwNormVec u₁ ⬝ᵥ bwNormVec v₁ := by
      simp only [dotProduct, bwNormVec]; exact_mod_cast hndot
    rw [hnd']; linear_combination (bwNormVec u₁ ⬝ᵥ bwNormVec v₁) * hsp
  have hcross : (bwAxis e₂ ⨯₃ bowtieNormals e₂.fst) ⬝ᵥ bowtieNormals e₂.snd =
      -((bwAxis e₁ ⨯₃ bowtieNormals e₁.fst) ⬝ᵥ bowtieNormals e₁.snd) := by
    change (bwAxis ⟨_, _⟩ ⨯₃ bowtieNormals (octahedronFaceEquiv.symm u₂)) ⬝ᵥ
      bowtieNormals (octahedronFaceEquiv.symm v₂) =
      -((bwAxis ⟨_, _⟩ ⨯₃ bowtieNormals (octahedronFaceEquiv.symm u₁)) ⬝ᵥ
        bowtieNormals (octahedronFaceEquiv.symm v₁))
    rw [bw_axis_cross_eq h2 hp2 hside2, bw_axis_cross_eq h1 hp1 hside1, hcr, Int.cast_neg]
    linear_combination -((√(9803 : ℝ))⁻¹ * (bwEdgeCrossInt u₁ v₁ : ℝ)) * hsp
  have him_ne : (bwAxis e₁ ⨯₃ bowtieNormals e₁.fst) ⬝ᵥ bowtieNormals e₁.snd ≠ 0 := by
    change (bwAxis ⟨_, _⟩ ⨯₃ bowtieNormals (octahedronFaceEquiv.symm u₁)) ⬝ᵥ
      bowtieNormals (octahedronFaceEquiv.symm v₁) ≠ 0
    rw [bw_axis_cross_eq h1 hp1 hside1]
    have h1' : (√(9803 : ℝ))⁻¹ ≠ 0 := by positivity
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1' (bwNormScale_pos u₁).ne')
      (bwNormScale_pos v₁).ne') (by exact_mod_cast hcr_ne)
  have hϑ : dihedralAngle octaEmb octaStr octaOri octaSimp bowtieVertices bowtieNormals e₂ =
      -dihedralAngle octaEmb octaStr octaOri octaSimp bowtieVertices bowtieNormals e₁ := by
    rw [dihedralAngle_def, dihedralAngle_def, EuclideanGeometry.orientedDihedralAngle_def,
      EuclideanGeometry.orientedDihedralAngle_def]
    set z₁ : ℂ := ⟨bowtieNormals e₁.fst ⬝ᵥ bowtieNormals e₁.snd,
      (bwAxis e₁ ⨯₃ bowtieNormals e₁.fst) ⬝ᵥ bowtieNormals e₁.snd⟩
    have hz₂ : (⟨bowtieNormals e₂.fst ⬝ᵥ bowtieNormals e₂.snd,
        (bwAxis e₂ ⨯₃ bowtieNormals e₂.fst) ⬝ᵥ bowtieNormals e₂.snd⟩ : ℂ) = starRingEnd ℂ z₁ :=
      Complex.ext (by simpa [z₁] using hnd) (by simpa [z₁] using hcross)
    have hne_pi : Complex.arg z₁ ≠ π := fun hpi ↦ him_ne (Complex.arg_eq_pi_iff.mp hpi).2
    rw [hz₂, Complex.arg_conj, ite_eq_right_iff.mpr fun h ↦ absurd h hne_pi]
  dsimp only [bwAngle] at hphi1 hphi2
  rw [livineBonzomDartWeight_def, livineBonzomDartWeight_def, hϑ, hphi1, hphi2,
    mul_comm (Real.tan (oppositeFaceAngle octaEmb octaTri octaOri octaSimp bowtieVertices
      e₂.symm / 2)), map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat,
    Complex.ofReal_neg]
  ring

private def bwCubeBit : Bool × Bool × Bool × Bool × Bool → Fin 12 → Bool
  | ⟨a, _, _, _, _⟩, 0 => a | ⟨_, b, _, _, _⟩, 1 => b
  | ⟨_, _, c, _, _⟩, 2 => c | ⟨_, _, _, d, _⟩, 3 => d
  | ⟨a, _, _, d, _⟩, 4 => xor a d | ⟨a, b, _, _, _⟩, 5 => xor a b
  | ⟨_, b, c, _, _⟩, 6 => xor b c | ⟨_, _, c, d, _⟩, 7 => xor c d
  | ⟨_, _, _, _, e⟩, 8 => e | ⟨a, b, _, _, e⟩, 9 => xor e (xor a b)
  | ⟨a, _, c, _, e⟩, 10 => xor e (xor a c) | ⟨a, _, _, d, e⟩, 11 => xor e (xor a d)

private def bwCubeSub (x : Bool × Bool × Bool × Bool × Bool) : Finset (Sym2 (Fin 8)) :=
  (Finset.univ.filter fun i : Fin 12 ↦ bwCubeBit x i = true).image bwCubeEdge

private def bwCubeProd {R : Type*} [CommSemiring R] (w : Fin 12 → R) :
    Bool × Bool × Bool × Bool × Bool → R
  | ⟨a, b, c, d, e⟩ =>
    (if a then w 0 else 1) * (if b then w 1 else 1) * (if c then w 2 else 1) *
    (if d then w 3 else 1) * (if xor a d then w 4 else 1) * (if xor a b then w 5 else 1) *
    (if xor b c then w 6 else 1) * (if xor c d then w 7 else 1) *
    (if e then w 8 else 1) * (if xor e (xor a b) then w 9 else 1) *
    (if xor e (xor a c) then w 10 else 1) * (if xor e (xor a d) then w 11 else 1)

private lemma bwCubeProd_eq_fin_prod {R : Type*} [CommSemiring R] (w : Fin 12 → R)
    (x : Bool × Bool × Bool × Bool × Bool) :
    bwCubeProd w x = ∏ i : Fin 12, if bwCubeBit x i then w i else 1 := by
  have hu : (Finset.univ : Finset (Fin 12)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
  rcases x with ⟨a, b, c, d, e⟩
  rw [hu]
  simp only [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, bwCubeBit, bwCubeProd, mul_assoc]
  rfl

private lemma bw_even_card_filter_triple {f : Fin 12 → Bool} {a b c : Fin 12}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Even (({a, b, c} : Finset (Fin 12)).filter (f · = true)).card ↔ f a = xor (f b) (f c) := by
  simp only [Finset.filter_insert, Finset.filter_singleton]
  cases ha : f a <;> cases hb : f b <;> cases hc : f c <;>
    simp [Finset.card_insert_of_notMem, hab, hbc, hac, Nat.even_iff]

private lemma bw_cube_evenSubgraphPartition_eq (w : Sym2 (Fin 8) → ℂ) :
    cubeGraph.evenSubgraphPartition w =
      ∑ x : Bool × Bool × Bool × Bool × Bool, bwCubeProd (fun i ↦ w (bwCubeEdge i)) x := by
  rw [evenSubgraphPartition_def]
  have hinjE : Function.Injective bwCubeEdge := by decide
  have hmem : ∀ x, bwCubeSub x ∈ cubeGraph.evenSubgraphs := fun x ↦ by
    rw [mem_evenSubgraphs_iff]
    exact ⟨by revert x; decide, fun v ↦ Nat.even_iff.mpr (by revert x v; decide)⟩
  have hbit : ∀ x i, bwCubeEdge i ∈ bwCubeSub x ↔ bwCubeBit x i = true := fun x i ↦ by
    simp [bwCubeSub, hinjE.eq_iff]
  have hinj : ∀ x₁ ∈ (Finset.univ : Finset (Bool × Bool × Bool × Bool × Bool)),
      ∀ x₂ ∈ Finset.univ, bwCubeSub x₁ = bwCubeSub x₂ → x₁ = x₂ := by
    rintro ⟨a₁, b₁, c₁, d₁, e₁⟩ _ ⟨a₂, b₂, c₂, d₂, e₂⟩ _ h
    have hb : ∀ i,
        bwCubeBit (a₁, b₁, c₁, d₁, e₁) i = bwCubeBit (a₂, b₂, c₂, d₂, e₂) i := fun i ↦ by
      have hi : bwCubeBit (a₁, b₁, c₁, d₁, e₁) i = true ↔
          bwCubeBit (a₂, b₂, c₂, d₂, e₂) i = true := by rw [← hbit, ← hbit, h]
      cases h1 : bwCubeBit (a₁, b₁, c₁, d₁, e₁) i <;>
        cases h2 : bwCubeBit (a₂, b₂, c₂, d₂, e₂) i <;> simp_all
    have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3; have h8 := hb 8
    dsimp only [bwCubeBit] at h0 h1 h2 h3 h8; subst h0 h1 h2 h3 h8; rfl
  have hprod : ∀ x ∈ (Finset.univ : Finset (Bool × Bool × Bool × Bool × Bool)),
      bwCubeProd (fun i ↦ w (bwCubeEdge i)) x = ∏ s ∈ bwCubeSub x, w s := fun x _ ↦ by
    rw [bwCubeProd_eq_fin_prod, bwCubeSub, Finset.prod_image (fun _ _ _ _ h ↦ hinjE h),
      Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine (Finset.sum_bij (fun x _ ↦ bwCubeSub x) (fun x _ ↦ hmem x) hinj ?_ hprod).symm
  intro ω hω; rw [mem_evenSubgraphs_iff] at hω
  let f : Fin 12 → Bool := fun i ↦ decide (bwCubeEdge i ∈ ω)
  refine ⟨(f 0, f 1, f 2, f 3, f 8), Finset.mem_univ _, ?_⟩
  have hedge : ∀ s ∈ cubeGraph.edgeFinset, ∃ i : Fin 12, bwCubeEdge i = s := fun s hs ↦ by
    rw [SimpleGraph.mem_edgeFinset] at hs
    induction s using Sym2.ind with | _ u v => revert u v hs; decide
  have hpar : ∀ (v : Fin 8) (a b c : Fin 12), a ≠ b → b ≠ c → a ≠ c →
      (∀ i : Fin 12, v ∈ bwCubeEdge i ↔ i ∈ ({a, b, c} : Finset (Fin 12))) →
      f a = xor (f b) (f c) := fun v a b c hab hbc hac hinc ↦ by
    have hfilt : ω.filter (v ∈ ·) =
        (({a, b, c} : Finset (Fin 12)).filter (f · = true)).image bwCubeEdge := by
      ext s; simp only [Finset.mem_filter, Finset.mem_image, f, decide_eq_true_eq]
      exact ⟨fun ⟨hs, hv⟩ ↦ by
          obtain ⟨i, rfl⟩ := hedge s (hω.1 hs); exact ⟨i, ⟨(hinc i).mp hv, hs⟩, rfl⟩,
        fun ⟨i, ⟨hi, hs⟩, h⟩ ↦ h ▸ ⟨hs, (hinc i).mpr hi⟩⟩
    have hev := hω.2 v; rw [hfilt, Finset.card_image_of_injective _ hinjE] at hev
    exact (bw_even_card_filter_triple hab hbc hac).mp hev
  have h4 : f 4 = xor (f 0) (f 3) := hpar 0 4 0 3 (by decide) (by decide) (by decide) (by decide)
  have h5 : f 5 = xor (f 0) (f 1) := hpar 1 5 0 1 (by decide) (by decide) (by decide) (by decide)
  have h6 : f 6 = xor (f 1) (f 2) := hpar 2 6 1 2 (by decide) (by decide) (by decide) (by decide)
  have h7 : f 7 = xor (f 2) (f 3) := hpar 3 7 2 3 (by decide) (by decide) (by decide) (by decide)
  have h9 : f 9 = xor (f 8) (xor (f 0) (f 1)) := by
    rw [← h5]; exact hpar 5 9 8 5 (by decide) (by decide) (by decide) (by decide)
  have h10 : f 10 = xor (f 8) (xor (f 0) (f 2)) := by
    have h := hpar 6 10 9 6 (by decide) (by decide) (by decide) (by decide)
    rw [h9, h6] at h; rw [h]; cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 8 <;> rfl
  have h11 : f 11 = xor (f 8) (xor (f 0) (f 3)) := by
    have h := hpar 7 11 10 7 (by decide) (by decide) (by decide) (by decide)
    rw [h10, h7] at h; rw [h]; cases f 0 <;> cases f 2 <;> cases f 3 <;> cases f 8 <;> rfl
  have hfeq : ∀ i : Fin 12, bwCubeBit (f 0, f 1, f 2, f 3, f 8) i = f i := fun i ↦ by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by fin_cases i <;> simp [Fin.ext_iff]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact h4.symm | exact h5.symm | exact h6.symm | exact h7.symm |
        exact h9.symm | exact h10.symm | exact h11.symm
  ext s
  simp only [bwCubeSub, hfeq, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, f,
    decide_eq_true_eq]
  exact ⟨fun ⟨_, hi, h⟩ ↦ h ▸ hi,
    fun hs ↦ by obtain ⟨i, rfl⟩ := hedge s (hω.1 hs); exact ⟨i, hs, rfl⟩⟩

theorem evenSubgraphPartition_bowtie_ne_zero :
    octahedronSurfaceEmbedding.dualGraph.evenSubgraphPartition
      (livineBonzomWeight octahedronSurfaceEmbedding isTriangulation_octahedron
        isConsistentOrientation_octahedron isSimpleDual_octahedron
        bowtieVertices bowtieNormals) ≠ 0 := by
  let iso : cubeGraph ≃g octaEmb.dualGraph :=
    { toEquiv := octahedronFaceEquiv.symm, map_rel_iff' := fun {a b} ↦ octa_dual_adj_iff a b }
  rw [evenSubgraphPartition_iso iso, bw_cube_evenSubgraphPartition_eq]
  set wf : Fin 12 → ℂ := fun i ↦ bwWeight (Sym2.map iso (bwCubeEdge i))
  have hwf : ∀ i : Fin 12, wf i = bwWeight s(octahedronFaceEquiv.symm (bwEdgeSpec i).1,
      octahedronFaceEquiv.symm (bwEdgeSpec i).2.1) := fun _ ↦ rfl
  have hnorm : ∀ x, ‖bwCubeProd wf x‖ ≤ bwCubeProd bwEdgeBound x := fun x ↦ by
    rw [bwCubeProd_eq_fin_prod, bwCubeProd_eq_fin_prod, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    cases bwCubeBit x i
    · simp
    · simp only [ite_true]; rw [hwf]; exact bw_edge_norm_le i
  have hbot_nonneg : 0 ≤ (bwCubeProd wf (false, false, false, false, true)).re := by
    have h456 : wf 9 = starRingEnd ℂ (wf 8) :=
      bw_bot_conj_pair (u₁ := 4) (v₁ := 5) (u₂ := 5) (v₂ := 6) (by decide)
    have h674 : wf 11 = starRingEnd ℂ (wf 10) :=
      bw_bot_conj_pair (u₁ := 6) (v₁ := 7) (u₂ := 7) (v₂ := 4) (by decide)
    have hprod : bwCubeProd wf (false, false, false, false, true) =
        (wf 8 * starRingEnd ℂ (wf 8)) * (wf 10 * starRingEnd ℂ (wf 10)) := by
      simp only [bwCubeProd, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.false_eq_true,
        ite_true, ite_false, one_mul, h456, h674]; ring
    rw [hprod, Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  let lb : Bool × Bool × Bool × Bool × Bool → ℝ := fun x ↦
    if x = (false, false, false, false, false) then 1
    else if x = (false, false, false, false, true) then 0
    else -bwCubeProd bwEdgeBound x
  have hle : ∀ x, lb x ≤ (bwCubeProd wf x).re := fun x ↦ by
    dsimp only [lb]; split_ifs with h0 h1
    · subst h0; simp [bwCubeProd]
    · subst h1; exact hbot_nonneg
    · linarith [neg_abs_le (bwCubeProd wf x).re,
        Complex.abs_re_le_norm (bwCubeProd wf x), hnorm x]
  have hsum_lb : (∑ x : Bool × Bool × Bool × Bool × Bool, lb x) = 881 / 1296 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, lb, bwCubeProd, bwEdgeBound, bwBoundSpec,
      Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      Prod.mk.injEq, and_true, and_false, true_and, ite_true, ite_false]
    norm_num
  have hre_pos : 0 < (∑ x : Bool × Bool × Bool × Bool × Bool, bwCubeProd wf x).re := by
    rw [Complex.re_sum]
    linarith [Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hle x]
  intro hZ; rw [hZ, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos

/-- Bundled counterexample to the unpatched immersion form of Theorem 1 (`thm:main`):
on the consistently oriented planar triangulation `octahedronSurfaceEmbedding` (`K_{2,2,2}`),
`bowtieVertices` and `bowtieNormals` define a vertex-injective, oriented, non-folding immersion
that fails `IsHemisphereLinkEmbedding` and has nonvanishing Livine–Bonzom partition function
`Z_{Q₃}(y) ≠ 0`. -/
theorem exists_orientedNonFoldingImmersion_evenSubgraphPartition_ne_zero :
    ∃ (x : Fin 6 → Fin 3 → ℝ) (n : octahedronSurfaceEmbedding.Face → Fin 3 → ℝ),
      Function.Injective x ∧
      IsOrientedImmersion octahedronSurfaceEmbedding isTriangulation_octahedron
        isConsistentOrientation_octahedron x n ∧
      IsNonFoldingImmersion octahedronSurfaceEmbedding isTriangulation_octahedron
        isConsistentOrientation_octahedron x n ∧
      ¬ IsHemisphereLinkEmbedding octahedronSurfaceEmbedding isTriangulation_octahedron
        isConsistentOrientation_octahedron x n ∧
      octahedronSurfaceEmbedding.dualGraph.evenSubgraphPartition
        (livineBonzomWeight octahedronSurfaceEmbedding isTriangulation_octahedron
          isConsistentOrientation_octahedron isSimpleDual_octahedron x n) ≠ 0 :=
  ⟨bowtieVertices, bowtieNormals, bowtieVertices_injective, isOrientedImmersion_bowtie,
    isNonFoldingImmersion_bowtie, not_isHemisphereLinkEmbedding_bowtie,
    evenSubgraphPartition_bowtie_ne_zero⟩

end Papers.arxiv_2409_19639
