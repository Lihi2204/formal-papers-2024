module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail G. Katz, "Mutually unbiased bases
   via complex projective trigonometry", arXiv:2405.20873, https://arxiv.org/abs/2405.20873,
   DOI: https://doi.org/10.1515/math-2024-0019. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MutuallyUnbiased
public import PaperLib.Geometry.Complex.ProjectiveGeodesicDistance
public import PaperLib.Geometry.Euclidean.Tetrahedron
public import PaperLib.Geometry.GeometricStructures.QuadricProjective
public import PaperLib.Geometry.Sphere.GreatSubsphere
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature

/-!
# Synthetic Complex Projective Geometry for Mutually Unbiased Bases

Formalization of Sections 1.1–1.2 of Mikhail G. Katz, *"Mutually unbiased bases via complex
projective trigonometry"* (`arXiv:2405.20873`, `2024-05-31`):

1. Projective mutually unbiased bases in `UnitCurvatureCP 2` (`mubDist`, `IsProjectiveBasis`,
   `IsProjectiveMUBPair`) and exact equivalence with `OrthonormalBasis.IsMutuallyUnbiased`.
2. Complex projective lines `cpLine` and isometric identification with the unit 2-sphere `S²(1)`
   of constant curvature `1` via the Hopf fibration (`unitCP1EquivSphereTwo`,
   `cpLineSpanEquivSphere`).
3. Regular inscribed spherical tetrahedra on a complex projective line
   (`IsRegularSphericalTetrahedron`, `regularTetrahedronPoints`) and orthogonal equivalence with
   `EuclideanGeometry.regularTetrahedronVertices`.

## Source correspondence

From `main.tex` (Section 1, `\label{s1}`):
* Lines 108–123: `mubDist`, `IsProjectiveBasis`, `IsProjectiveMUBPair`,
  `isProjectiveMUBPair_basisProjPoints_iff`, `exists_orthonormalBasis_basisProjPoints_eq`.
* Equation `\eqref{e11}` (lines 124–136): `cpLine`, `cpLineSpan`, `unitCP1EquivSphereTwo`,
  `dist_unitCP1_eq_sphericalDist`, `cpLineSpanEquivSphere`, `IsRegularSphericalTetrahedron`,
  `isRegularSphericalTetrahedron_sphere_iff_orthogonal_regularTetrahedron`,
  `regularTetrahedronPoints`.
-/

public section

namespace Papers.arxiv_2405_20873

noncomputable section

open ComplexProjective CovariantDerivative InnerProductGeometry Metric Module Projectivization Set
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization
open scoped Manifold Matrix MatrixGroups Real

private abbrev instFinDimRealFinComplexProj (d : ℕ) : FiniteDimensional ℝ (Fin d → ℂ) :=
  FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

attribute [local instance] instFinDimRealFinComplexProj

lemma ne_zero_of_norm_one {d : ℕ} {v : EuclideanSpace ℂ (Fin (d + 1))}
    (hv : ‖v‖ = 1) : v ≠ 0 := fun h ↦ by
  rw [h, norm_zero] at hv; norm_num at hv

/-! ### 1.1 Projective Mutually Unbiased Bases on `UnitCurvatureCP 2` -/

/-- The unbiased Fubini–Study distance `d = 2 * arccos (1 / √3) = arccos (-1 / 3)` between
basis points of two mutually unbiased bases in `ℂℙ²` (under holomorphic curvature `1`). -/
def mubDist : ℝ := 2 * Real.arccos (1 / Real.sqrt 3)

theorem mubDist_def : mubDist = 2 * Real.arccos (1 / Real.sqrt 3) := (rfl)

/-- Cosine of `mubDist / 2` equals `1 / √3`. -/
@[simp] theorem cos_mubDist_div_two : Real.cos (mubDist / 2) = 1 / Real.sqrt 3 := by
  rw [mubDist_def, mul_div_cancel_left₀ _ two_ne_zero]
  have hsq : (1 : ℝ) ≤ Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3, show (1 : ℝ) ^ 2 ≤ Real.sqrt 3 ^ 2 by norm_num]
  have hrpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact Real.cos_arccos (by linarith [div_nonneg zero_le_one hrpos.le])
    ((div_le_one hrpos).mpr hsq)

/-- Sine of `mubDist / 2` equals `√(2 / 3)`. -/
@[simp] theorem sin_mubDist_div_two : Real.sin (mubDist / 2) = Real.sqrt (2 / 3) := by
  have hhalf_nn : 0 ≤ mubDist / 2 := by
    rw [mubDist_def, mul_div_cancel_left₀ _ two_ne_zero]; exact Real.arccos_nonneg _
  have hhalf_le : mubDist / 2 ≤ Real.pi := by
    rw [mubDist_def, mul_div_cancel_left₀ _ two_ne_zero]; exact Real.arccos_le_pi _
  have hsin_nn : 0 ≤ Real.sin (mubDist / 2) := Real.sin_nonneg_of_mem_Icc ⟨hhalf_nn, hhalf_le⟩
  apply (sq_eq_sq₀ hsin_nn (Real.sqrt_nonneg _)).mp
  have hcos : Real.cos (mubDist / 2) ^ 2 = 1 / 3 := by
    rw [cos_mubDist_div_two, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have h1 := Real.cos_sq_add_sin_sq (mubDist / 2)
  rw [Real.sq_sqrt (by norm_num)]; linarith

/-- Cosine of `mubDist` equals `-1 / 3`. -/
@[simp]
theorem cos_mubDist : Real.cos mubDist = -1 / 3 := by
  have h : mubDist = 2 * (mubDist / 2) := by ring
  rw [h, Real.cos_two_mul, cos_mubDist_div_two, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- `0 < mubDist` and `mubDist < π`. -/
theorem mubDist_mem_Ioo : mubDist ∈ Set.Ioo 0 Real.pi := by
  have h1_lt : (1 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hlt1 : 1 / Real.sqrt 3 < 1 := (div_lt_one (by positivity)).mpr h1_lt
  have hpos : 0 < 1 / Real.sqrt 3 := by positivity
  rw [mubDist_def]
  exact ⟨by linarith [Real.arccos_pos.mpr hlt1],
    by linarith [Real.arccos_lt_pi_div_two.mpr hpos]⟩

/-- Characterization of `mubDist` as `arccos (-1 / 3)`. -/
theorem mubDist_eq_arccos_neg_one_div_three : mubDist = Real.arccos (-1 / 3) := by
  have hm := mubDist_mem_Ioo
  rw [← cos_mubDist, Real.arccos_cos hm.1.le hm.2.le]

/-- A `(d + 1)`-tuple of points in `UnitCurvatureCP d` forms a projective orthonormal basis if any
two distinct members lie at maximal geodesic distance `π`. -/
def IsProjectiveBasis {d : ℕ} (p : Fin (d + 1) → UnitCurvatureCP d) : Prop :=
  Pairwise fun i j ↦ dist (p i) (p j) = Real.pi

theorem isProjectiveBasis_def {d : ℕ} (p : Fin (d + 1) → UnitCurvatureCP d) :
    IsProjectiveBasis p ↔ Pairwise fun i j ↦ dist (p i) (p j) = Real.pi := Iff.rfl

@[simp] theorem isProjectiveBasis_iff {d : ℕ} (p : Fin (d + 1) → UnitCurvatureCP d) :
    IsProjectiveBasis p ↔ Pairwise fun i j ↦ dist (p i) (p j) = Real.pi := Iff.rfl

/-- Two projective triples in `UnitCurvatureCP 2` are mutually unbiased if every cross-pair lies
at distance `mubDist = 2 * arccos (1 / √3)`. -/
def IsProjectiveMUBPair (p q : Fin 3 → UnitCurvatureCP 2) : Prop :=
  ∀ i j : Fin 3, dist (p i) (q j) = mubDist

theorem isProjectiveMUBPair_def (p q : Fin 3 → UnitCurvatureCP 2) :
    IsProjectiveMUBPair p q ↔ ∀ i j : Fin 3, dist (p i) (q j) = mubDist := Iff.rfl

@[simp] theorem isProjectiveMUBPair_iff (p q : Fin 3 → UnitCurvatureCP 2) :
    IsProjectiveMUBPair p q ↔ ∀ i j : Fin 3, dist (p i) (q j) = mubDist := Iff.rfl

/-- The projective point family `[b 0], ..., [b d] ∈ UnitCurvatureCP d` associated to an
orthonormal basis `b` of `EuclideanSpace ℂ (Fin (d + 1))`. -/
def basisProjPoints {d : ℕ}
    (b : OrthonormalBasis (Fin (d + 1)) ℂ (EuclideanSpace ℂ (Fin (d + 1)))) :
    Fin (d + 1) → UnitCurvatureCP d :=
  fun k ↦ unitCPMk (b k) (ne_zero_of_norm_one (b.orthonormal.1 k))

theorem basisProjPoints_def {d : ℕ}
    (b : OrthonormalBasis (Fin (d + 1)) ℂ (EuclideanSpace ℂ (Fin (d + 1)))) :
    basisProjPoints b = fun k ↦ unitCPMk (b k) (ne_zero_of_norm_one (b.orthonormal.1 k)) := (rfl)

@[simp] theorem basisProjPoints_apply {d : ℕ}
    (b : OrthonormalBasis (Fin (d + 1)) ℂ (EuclideanSpace ℂ (Fin (d + 1)))) (k : Fin (d + 1)) :
    basisProjPoints b k = unitCPMk (b k) (ne_zero_of_norm_one (b.orthonormal.1 k)) := (rfl)

/-- Projective points of any orthonormal basis form an `IsProjectiveBasis`. -/
theorem isProjectiveBasis_basisProjPoints {d : ℕ}
    (b : OrthonormalBasis (Fin (d + 1)) ℂ (EuclideanSpace ℂ (Fin (d + 1)))) :
    IsProjectiveBasis (basisProjPoints b) := by
  intro i j hij
  rw [basisProjPoints_apply, basisProjPoints_apply,
    dist_unitCP_eq_pi_iff (b.orthonormal.1 i) (b.orthonormal.1 j)]
  exact b.orthonormal.2 hij

/-- Two orthonormal bases in `ℂ³` are mutually unbiased iff their projective triples satisfy
`IsProjectiveMUBPair`. -/
theorem isProjectiveMUBPair_basisProjPoints_iff
    (b₁ b₂ : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3))) :
    IsProjectiveMUBPair (basisProjPoints b₁) (basisProjPoints b₂) ↔
      b₁.IsMutuallyUnbiased b₂ := by
  rw [isProjectiveMUBPair_iff, OrthonormalBasis.isMutuallyUnbiased_iff_norm_inner_eq]
  simp only [Fintype.card_fin, Nat.cast_ofNat, basisProjPoints_apply]
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
  · have hc := cos_dist_unitCP_div_two (b₁.orthonormal.1 i) (b₂.orthonormal.1 j)
    rw [h i j, cos_mubDist_div_two] at hc; exact hc.symm
  · rw [dist_unitCP_eq (b₁.orthonormal.1 i) (b₂.orthonormal.1 j), h i j, mubDist_def]

/-- Lifting any `IsProjectiveBasis` in `UnitCurvatureCP d` to an `OrthonormalBasis` of
`ℂ^{d+1}`. -/
theorem exists_orthonormalBasis_basisProjPoints_eq {d : ℕ}
    {p : Fin (d + 1) → UnitCurvatureCP d} (hp : IsProjectiveBasis p) :
    ∃ b : OrthonormalBasis (Fin (d + 1)) ℂ (EuclideanSpace ℂ (Fin (d + 1))),
      basisProjPoints b = p := by
  classical
  have hex : ∀ k : Fin (d + 1), ∃ u : EuclideanSpace ℂ (Fin (d + 1)),
      ∃ hu : ‖u‖ = 1, unitCPMk u (ne_zero_of_norm_one hu) = p k := fun k ↦ by
    obtain ⟨u, hu, hmk⟩ := exists_unit_rep_unitCP (p k); exact ⟨u, hu, hmk⟩
  choose u hu hmk using hex
  have horth : Orthonormal ℂ u := ⟨hu, fun i j hij ↦ by
    have hdist : dist (unitCPMk (u i) (ne_zero_of_norm_one (hu i)))
        (unitCPMk (u j) (ne_zero_of_norm_one (hu j))) = Real.pi := by
      rw [hmk i, hmk j]; exact hp hij
    exact (dist_unitCP_eq_pi_iff (hu i) (hu j)).mp hdist⟩
  let b := (basisOfOrthonormalOfCardEqFinrank horth
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])).toOrthonormalBasis
    (by simpa using horth)
  refine ⟨b, funext fun k ↦ ?_⟩
  rw [basisProjPoints_apply, ← hmk k]; congr 1; simp [b]

/-! ### 1.2 Complex Projective Lines, Hopf Isometry `ℂℙ¹ ≃ S²(1)`, and Regular Tetrahedra -/

/-- The complex projective line (or general projective subspace) associated to a complex subspace
`L ⊆ ℂ^{d+1}`. -/
def cpLine {d : ℕ} (L : Submodule ℂ (EuclideanSpace ℂ (Fin (d + 1)))) :
    Set (UnitCurvatureCP d) :=
  {p | ∃ (v : EuclideanSpace ℂ (Fin (d + 1))) (hv : v ≠ 0), v ∈ L ∧ unitCPMk v hv = p}

theorem cpLine_def {d : ℕ} (L : Submodule ℂ (EuclideanSpace ℂ (Fin (d + 1)))) :
    cpLine L =
      {p | ∃ (v : EuclideanSpace ℂ (Fin (d + 1))) (hv : v ≠ 0), v ∈ L ∧ unitCPMk v hv = p} :=
  (rfl)

@[simp] theorem mem_cpLine_iff {d : ℕ} {L : Submodule ℂ (EuclideanSpace ℂ (Fin (d + 1)))}
    {p : UnitCurvatureCP d} :
    p ∈ cpLine L ↔
      ∃ (v : EuclideanSpace ℂ (Fin (d + 1))) (hv : v ≠ 0), v ∈ L ∧ unitCPMk v hv = p := Iff.rfl

/-- Complex projective line spanned by two vectors `u, v ∈ ℂ^{d+1}`. -/
def cpLineSpan {d : ℕ} (u v : EuclideanSpace ℂ (Fin (d + 1))) : Set (UnitCurvatureCP d) :=
  cpLine (Submodule.span ℂ ({u, v} : Set (EuclideanSpace ℂ (Fin (d + 1)))))

theorem cpLineSpan_def {d : ℕ} (u v : EuclideanSpace ℂ (Fin (d + 1))) :
    cpLineSpan u v =
      cpLine (Submodule.span ℂ ({u, v} : Set (EuclideanSpace ℂ (Fin (d + 1))))) := (rfl)

@[simp] theorem mem_cpLineSpan_iff {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    {p : UnitCurvatureCP d} :
    p ∈ cpLineSpan u v ↔
      ∃ (w : EuclideanSpace ℂ (Fin (d + 1))) (hw : w ≠ 0),
        w ∈ Submodule.span ℂ ({u, v} : Set (EuclideanSpace ℂ (Fin (d + 1)))) ∧
          unitCPMk w hw = p := Iff.rfl

/-- Points `[w]` with `w ∈ L` lie in `cpLine L`. -/
theorem unitCPMk_mem_cpLine {d : ℕ} {L : Submodule ℂ (EuclideanSpace ℂ (Fin (d + 1)))}
    {v : EuclideanSpace ℂ (Fin (d + 1))} (hv : v ≠ 0) (hvL : v ∈ L) :
    unitCPMk v hv ∈ cpLine L := ⟨v, hv, hvL, rfl⟩

/-- Every representative of a point in `cpLine L` belongs to `L`. -/
theorem rep_mem_of_mem_cpLine {d : ℕ} {L : Submodule ℂ (EuclideanSpace ℂ (Fin (d + 1)))}
    {w : EuclideanSpace ℂ (Fin (d + 1))} (hw : w ≠ 0) (h : unitCPMk w hw ∈ cpLine L) :
    w ∈ L := by
  rcases h with ⟨v, hv, hvL, hmk⟩
  obtain ⟨c, _, hcv⟩ := (unitCPMk_eq_iff hv hw).mp hmk
  rw [← hcv]
  exact L.smul_mem c hvL

/-- Homeomorphism identifying `ℙ ℂ (EuclideanSpace ℂ (Fin (d + 1)))` with `UnitCurvatureCP d`. -/
def projEuclideanHomeomorphUnitCP (d : ℕ) :
    ℙ ℂ (EuclideanSpace ℂ (Fin (d + 1))) ≃ₜ UnitCurvatureCP d :=
  let e := WithLp.linearEquiv 2 ℂ (Fin (d + 1) → ℂ)
  let fwd : ℙ ℂ (EuclideanSpace ℂ (Fin (d + 1))) → UnitCurvatureCP d := fun q ↦
    (TauCeti.WithMetric.homeomorph (fubiniStudyUnitMetric d)).symm
      (Projectivization.map e.toLinearMap e.injective q)
  let bwd : UnitCurvatureCP d → ℙ ℂ (EuclideanSpace ℂ (Fin (d + 1))) := fun p ↦
    Projectivization.map e.symm.toLinearMap e.symm.injective
      ((TauCeti.WithMetric.homeomorph (fubiniStudyUnitMetric d)) p)
  have hfwd_cont : Continuous fwd := by
    refine (TauCeti.WithMetric.homeomorph (fubiniStudyUnitMetric d)).symm.continuous.comp ?_
    rw [Projectivization.continuous_iff]
    exact Projectivization.continuous_mk
      ((continuous_pi fun j ↦ PiLp.continuous_apply 2 _ j).comp continuous_subtype_val)
      fun v ↦ (WithLp.ofLp_injective 2).ne v.2
  have hbwd_cont : Continuous bwd := by
    have hmap : Continuous (Projectivization.map e.symm.toLinearMap e.symm.injective) := by
      rw [Projectivization.continuous_iff]
      exact Projectivization.continuous_mk
        (e.symm.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val)
        fun v ↦ e.symm.injective.ne v.2
    exact hmap.comp (TauCeti.WithMetric.homeomorph (fubiniStudyUnitMetric d)).continuous
  have hleft : Function.LeftInverse bwd fwd := fun q ↦ by
    induction q using Projectivization.ind with | h v hv =>
    dsimp only [bwd, fwd]
    rw [Projectivization.map_mk, Homeomorph.apply_symm_apply, Projectivization.map_mk]
    rfl
  have hright : Function.RightInverse bwd fwd := fun p ↦ by
    apply (TauCeti.WithMetric.homeomorph (fubiniStudyUnitMetric d)).injective
    dsimp only [fwd, bwd]
    rw [Homeomorph.apply_symm_apply]
    generalize (TauCeti.WithMetric.homeomorph (fubiniStudyUnitMetric d)) p = q
    induction q using Projectivization.ind with | h v hv =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    rfl
  { toFun := fwd
    invFun := bwd
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hfwd_cont
    continuous_invFun := hbwd_cont }

@[simp]
theorem projEuclideanHomeomorphUnitCP_mk {d : ℕ}
    (v : EuclideanSpace ℂ (Fin (d + 1))) (hv : v ≠ 0) :
    projEuclideanHomeomorphUnitCP d (Projectivization.mk ℂ v hv) = unitCPMk v hv := by
  apply (TauCeti.WithMetric.homeomorph (fubiniStudyUnitMetric d)).injective
  change (TauCeti.WithMetric.homeomorph (fubiniStudyUnitMetric d))
    ((TauCeti.WithMetric.homeomorph (fubiniStudyUnitMetric d)).symm
      (Projectivization.map (WithLp.linearEquiv 2 ℂ (Fin (d + 1) → ℂ)).toLinearMap
        (WithLp.linearEquiv 2 ℂ (Fin (d + 1) → ℂ)).injective (Projectivization.mk ℂ v hv))) =
    (TauCeti.WithMetric.homeomorph (fubiniStudyUnitMetric d)) (unitCPMk v hv)
  rw [Homeomorph.apply_symm_apply, Projectivization.map_mk, TauCeti.WithMetric.coe_homeomorph,
    unitCPMk_def]
  rfl

@[simp]
theorem projEuclideanHomeomorphUnitCP_symm_mk {d : ℕ}
    (v : EuclideanSpace ℂ (Fin (d + 1))) (hv : v ≠ 0) :
    (projEuclideanHomeomorphUnitCP d).symm (unitCPMk v hv) = Projectivization.mk ℂ v hv := by
  apply (projEuclideanHomeomorphUnitCP d).injective
  rw [Homeomorph.apply_symm_apply, projEuclideanHomeomorphUnitCP_mk]

/-- Canonical bijection `UnitCurvatureCP 1 ≃ S²(1)` via the Hopf fibration. -/
def unitCP1EquivSphereTwo : UnitCurvatureCP 1 ≃ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (projEuclideanHomeomorphUnitCP 1).symm.toEquiv.trans
    Projectivization.cp1HomeomorphSphereTwo.toEquiv

theorem unitCP1EquivSphereTwo_apply (v : EuclideanSpace ℂ (Fin 2)) (hv : v ≠ 0) :
    (unitCP1EquivSphereTwo (unitCPMk v hv) : EuclideanSpace ℝ (Fin 3)) =
      Projectivization.hopfToSphereTwoVec v := by
  dsimp only [unitCP1EquivSphereTwo, Equiv.trans_apply, Equiv.coe_fn_mk]
  change (Projectivization.cp1HomeomorphSphereTwo
    ((projEuclideanHomeomorphUnitCP 1).symm (unitCPMk v hv)) : EuclideanSpace ℝ (Fin 3)) = _
  rw [projEuclideanHomeomorphUnitCP_symm_mk, Projectivization.cp1HomeomorphSphereTwo_apply]

/-- Key Hopf inner-product identity: for unit vectors `u, v ∈ ℂ²`,
`⟪hopfToSphereTwoVec u, hopfToSphereTwoVec v⟫_ℝ = 2 * ‖⟪u, v⟫_ℂ‖ ^ 2 - 1`. -/
theorem inner_hopfToSphereTwoVec {u v : EuclideanSpace ℂ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ⟪Projectivization.hopfToSphereTwoVec u, Projectivization.hopfToSphereTwoVec v⟫_ℝ =
      2 * ‖⟪u, v⟫_ℂ‖ ^ 2 - 1 := by
  have hnu : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
    rwa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at h1
  have hnv : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 1 := by
    have h1 : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
    rwa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at h1
  have hc (x : EuclideanSpace ℂ (Fin 2)) (hx : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1) :
      (Projectivization.hopfToSphereTwoVec x) 0 = 2 * (x 0 * conj (x 1)).re ∧
      (Projectivization.hopfToSphereTwoVec x) 1 = 2 * (x 0 * conj (x 1)).im ∧
      (Projectivization.hopfToSphereTwoVec x) 2 = ‖x 0‖ ^ 2 - ‖x 1‖ ^ 2 := by
    refine ⟨?_, ?_, ?_⟩
    · change 2 * (x 0 * star (x 1)).re / (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) = _
      rw [hx, div_one, Complex.star_def]
    · change 2 * (x 0 * star (x 1)).im / (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) = _
      rw [hx, div_one, Complex.star_def]
    · change (‖x 0‖ ^ 2 - ‖x 1‖ ^ 2) / (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) = _
      rw [hx, div_one]
  obtain ⟨hu0, hu1, hu2⟩ := hc u hnu
  obtain ⟨hv0, hv1, hv2⟩ := hc v hnv
  have hre : ⟪Projectivization.hopfToSphereTwoVec u,
      Projectivization.hopfToSphereTwoVec v⟫_ℝ =
      4 * (u 0 * conj (u 1)).re * (v 0 * conj (v 1)).re +
      4 * (u 0 * conj (u 1)).im * (v 0 * conj (v 1)).im +
      (‖u 0‖ ^ 2 - ‖u 1‖ ^ 2) * (‖v 0‖ ^ 2 - ‖v 1‖ ^ 2) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, hu0, hu1, hu2, hv0, hv1, hv2]
    ring
  have hic : ⟪u, v⟫_ℂ = conj (u 0) * v 0 + conj (u 1) * v 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply]
    ring
  have hin : ‖⟪u, v⟫_ℂ‖ ^ 2 =
      ((conj (u 0) * v 0 + conj (u 1) * v 1).re) ^ 2 +
      ((conj (u 0) * v 0 + conj (u 1) * v 1).im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hic, Complex.normSq_apply]
    ring
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hre, hin,
    show (1 : ℝ) = (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) by
      rw [hnu, hnv, mul_one],
    hnorm_sq (u 0), hnorm_sq (u 1), hnorm_sq (v 0), hnorm_sq (v 1)]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- **Equation `(1.1)` metric isometry**: `unitCP1EquivSphereTwo` is an exact geodesic-distance
isometry from `UnitCurvatureCP 1` onto `S²(1)` equipped with `sphericalDist 1`. -/
theorem dist_unitCP1_eq_sphericalDist (p q : UnitCurvatureCP 1) :
    dist p q = Metric.sphericalDist 1 (unitCP1EquivSphereTwo p) (unitCP1EquivSphereTwo q) := by
  obtain ⟨u, hu, rfl⟩ := exists_unit_rep_unitCP p
  obtain ⟨v, hv, rfl⟩ := exists_unit_rep_unitCP q
  have hu0 : u ≠ 0 := ne_zero_of_norm_one hu
  have hv0 : v ≠ 0 := ne_zero_of_norm_one hv
  have hcos : Real.cos (dist (unitCPMk u hu0) (unitCPMk v hv0)) =
      Real.cos (Metric.sphericalDist 1 (unitCP1EquivSphereTwo (unitCPMk u hu0))
        (unitCP1EquivSphereTwo (unitCPMk v hv0))) := by
    rw [cos_dist_unitCP hu hv, Metric.sphericalDist_one, InnerProductGeometry.cos_angle,
      mem_sphere_zero_iff_norm.mp (unitCP1EquivSphereTwo (unitCPMk u hu0)).2,
      mem_sphere_zero_iff_norm.mp (unitCP1EquivSphereTwo (unitCPMk v hv0)).2,
      one_mul, div_one, unitCP1EquivSphereTwo_apply u hu0,
      unitCP1EquivSphereTwo_apply v hv0, inner_hopfToSphereTwoVec hu hv]
  have hs_nn : 0 ≤ Metric.sphericalDist 1 (unitCP1EquivSphereTwo (unitCPMk u hu0))
      (unitCP1EquivSphereTwo (unitCPMk v hv0)) := Metric.sphericalDist_nonneg zero_le_one _ _
  have hs_le : Metric.sphericalDist 1 (unitCP1EquivSphereTwo (unitCPMk u hu0))
      (unitCP1EquivSphereTwo (unitCPMk v hv0)) ≤ Real.pi := by
    simpa using Metric.sphericalDist_le_mul_pi (R := 1) zero_le_one _ _
  exact Real.injOn_cos ⟨dist_nonneg, dist_unitCP_le_pi _ _⟩ ⟨hs_nn, hs_le⟩ hcos

theorem linearCombination_pair_ne_zero {d : ℕ}
    {u v : EuclideanSpace ℂ (Fin (d + 1))} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0)
    {z : EuclideanSpace ℂ (Fin 2)} (hz : z ≠ 0) :
    z 0 • u + z 1 • v ≠ 0 := fun h ↦ by
  have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, map_zero]
  have hi0 := congrArg (fun x ↦ ⟪u, x⟫_ℂ) h
  have hi1 := congrArg (fun x ↦ ⟪v, x⟫_ℂ) h
  simp only [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu, hv, huv, hvu,
    inner_zero_right, mul_zero, add_zero, zero_add] at hi0 hi1
  norm_num at hi0 hi1
  exact hz (PiLp.ext fun k ↦ by fin_cases k <;> assumption)

/-- Embedding of `UnitCurvatureCP 1` onto `cpLineSpan u v ⊆ UnitCurvatureCP d` associated to an
orthonormal pair `(u, v)` in `ℂ^{d+1}`. -/
def cpLineInclusion {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) :
    UnitCurvatureCP 1 → cpLineSpan u v := fun p ↦
  let w := ((projEuclideanHomeomorphUnitCP 1).symm p).rep
  ⟨unitCPMk (w 0 • u + w 1 • v)
      (linearCombination_pair_ne_zero hu hv huv (Projectivization.rep_ne_zero _)),
   ⟨_, _, Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
     (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))), rfl⟩⟩

theorem coe_cpLineInclusion_mk {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0)
    (z : EuclideanSpace ℂ (Fin 2)) (hz : z ≠ 0) :
    (cpLineInclusion hu hv huv (unitCPMk z hz) : UnitCurvatureCP d) =
      unitCPMk (z 0 • u + z 1 • v) (linearCombination_pair_ne_zero hu hv huv hz) := by
  dsimp only [cpLineInclusion]
  let q : ℙ ℂ (EuclideanSpace ℂ (Fin 2)) := (projEuclideanHomeomorphUnitCP 1).symm (unitCPMk z hz)
  have hmk : q = Projectivization.mk ℂ z hz := projEuclideanHomeomorphUnitCP_symm_mk z hz
  have hq := (Projectivization.mk_rep q).trans hmk
  rw [Projectivization.mk_eq_mk_iff'] at hq
  obtain ⟨c, hc⟩ := hq
  have hc_ne : c ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hc
    exact (Projectivization.rep_ne_zero q) hc.symm
  rw [unitCPMk_eq_iff]
  refine ⟨c⁻¹, inv_ne_zero hc_ne, ?_⟩
  rw [← hc, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_add, smul_smul,
    smul_smul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul, one_mul]

/-- `cpLineInclusion` preserves intrinsic distance `UnitCurvatureCP 1 → UnitCurvatureCP d`. -/
theorem dist_cpLineInclusion {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) (p q : UnitCurvatureCP 1) :
    dist (cpLineInclusion hu hv huv p : UnitCurvatureCP d)
      (cpLineInclusion hu hv huv q : UnitCurvatureCP d) = dist p q := by
  obtain ⟨z₁, hz₁, rfl⟩ := exists_unit_rep_unitCP p
  obtain ⟨z₂, hz₂, rfl⟩ := exists_unit_rep_unitCP q
  rw [coe_cpLineInclusion_mk hu hv huv z₁ (ne_zero_of_norm_one hz₁),
    coe_cpLineInclusion_mk hu hv huv z₂ (ne_zero_of_norm_one hz₂)]
  have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, map_zero]
  have hnorm : ∀ z : EuclideanSpace ℂ (Fin 2), ‖z‖ = 1 → ‖z 0 • u + z 1 • v‖ = 1 := fun z hz ↦ by
    have hsq : ∀ w : ℂ, conj w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w ↦ by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    have hi : ⟪z 0 • u + z 1 • v, z 0 • u + z 1 • v⟫_ℂ = 1 := by
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
        inner_smul_right, huv, hvu, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        hu, hv]
      have hzsq : ‖z‖ ^ 2 = 1 := by rw [hz, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hzsq
      simp only [mul_zero, add_zero, zero_add]
      norm_num
      rw [hsq, hsq, ← Complex.ofReal_add, hzsq, Complex.ofReal_one]
    rw [inner_self_eq_norm_sq_to_K] at hi
    have hre : ‖z 0 • u + z 1 • v‖ ^ 2 = 1 ^ 2 := by
      simpa [← Complex.ofReal_pow] using congrArg Complex.re hi
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hre
  have hin : ⟪z₁ 0 • u + z₁ 1 • v, z₂ 0 • u + z₂ 1 • v⟫_ℂ = ⟪z₁, z₂⟫_ℂ := by
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right, huv, hvu, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hu, hv,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp only [mul_zero, add_zero, zero_add, RCLike.inner_apply]
    norm_num
    ring
  rw [dist_unitCP_eq (hnorm z₁ hz₁) (hnorm z₂ hz₂), dist_unitCP_eq hz₁ hz₂, hin]

/-- `cpLineInclusion` is bijective onto `cpLineSpan u v`. -/
theorem bijective_cpLineInclusion {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) :
    Function.Bijective (cpLineInclusion hu hv huv) := by
  refine ⟨fun p q h ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
  · have hd : dist p q = 0 := by
      rw [← dist_cpLineInclusion hu hv huv p q, congrArg Subtype.val h, dist_self]
    exact dist_eq_zero.mp hd
  · obtain ⟨w, hw, hw_span, rfl⟩ := hp
    rw [Submodule.mem_span_pair] at hw_span
    rcases hw_span with ⟨a, b, rfl⟩
    let z : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![a, b]
    have hz : z ≠ 0 := fun h0 ↦ by
      have ha : a = 0 := by simpa [z] using congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h0
      have hb : b = 0 := by simpa [z] using congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 1) h0
      apply hw; rw [ha, hb, zero_smul, zero_smul, add_zero]
    refine ⟨unitCPMk z hz, Subtype.ext ?_⟩
    rw [coe_cpLineInclusion_mk hu hv huv z hz]; congr 1

/-- **Equation `(1.1)`**: any complex projective line `cpLineSpan u v ⊆ UnitCurvatureCP d`
determined by an orthonormal pair `(u, v)` is bijectively isometric to `S²(1)` (with constant
sectional curvature `1`, matching `unitCP_sectionalCurvature_holomorphic` and
`TauCeti.hasConstantSectionalCurvature_sphere`). -/
def cpLineSpanEquivSphere {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) :
    cpLineSpan u v ≃ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (Equiv.ofBijective _ (bijective_cpLineInclusion hu hv huv)).symm.trans unitCP1EquivSphereTwo

theorem dist_cpLineSpanEquivSphere {d : ℕ} {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) (p q : cpLineSpan u v) :
    dist (p : UnitCurvatureCP d) (q : UnitCurvatureCP d) =
      Metric.sphericalDist 1 (cpLineSpanEquivSphere hu hv huv p)
        (cpLineSpanEquivSphere hu hv huv q) := by
  let e := Equiv.ofBijective _ (bijective_cpLineInclusion hu hv huv)
  change dist (p : UnitCurvatureCP d) (q : UnitCurvatureCP d) =
    Metric.sphericalDist 1 (unitCP1EquivSphereTwo (e.symm p)) (unitCP1EquivSphereTwo (e.symm q))
  rw [← dist_unitCP1_eq_sphericalDist]
  have h1 := dist_cpLineInclusion hu hv huv (e.symm p) (e.symm q)
  have hp : (cpLineInclusion hu hv huv (e.symm p) : UnitCurvatureCP d) = p :=
    congrArg Subtype.val (e.apply_symm_apply p)
  have hq : (cpLineInclusion hu hv huv (e.symm q) : UnitCurvatureCP d) = q :=
    congrArg Subtype.val (e.apply_symm_apply q)
  rw [hp, hq] at h1
  exact h1

/-- Constant Gaussian/sectional curvature `1` of both `UnitCurvatureCP 1` (holomorphic plane) and
the unit 2-sphere `S²` (`TauCeti.hasConstantSectionalCurvature_sphere`). -/
theorem cp1_and_sphere_curvature_one (p : UnitCurvatureCP 1)
    {u : TangentSpace 𝓘(ℝ, Fin 1 → ℂ) p} (hu : u ≠ 0) :
    (leviCivitaConnection 𝓘(ℝ, Fin 1 → ℂ) (UnitCurvatureCP 1)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, Fin 1 → ℂ)) p u (unitCPJ p u) = 1 ∧
    HasConstantSectionalCurvature
      (leviCivitaConnection (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (isMetricCompatible_leviCivitaConnection (𝓡 2)) 1 := by
  have hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]⟩
  exact ⟨unitCP_sectionalCurvature_holomorphic p hu, TauCeti.hasConstantSectionalCurvature_sphere⟩

/-- An equidistant `4`-tuple of points in `UnitCurvatureCP d` at mutual distance `mubDist`
(forming the vertices of a regular inscribed tetrahedron on `S²` when lying in a projective
line). -/
def IsRegularSphericalTetrahedron {d : ℕ} (p : Fin 4 → UnitCurvatureCP d) : Prop :=
  Pairwise fun i j ↦ dist (p i) (p j) = mubDist

theorem isRegularSphericalTetrahedron_def {d : ℕ} (p : Fin 4 → UnitCurvatureCP d) :
    IsRegularSphericalTetrahedron p ↔ Pairwise fun i j ↦ dist (p i) (p j) = mubDist := Iff.rfl

@[simp] theorem isRegularSphericalTetrahedron_iff {d : ℕ} (p : Fin 4 → UnitCurvatureCP d) :
    IsRegularSphericalTetrahedron p ↔ Pairwise fun i j ↦ dist (p i) (p j) = mubDist := Iff.rfl

/-- An equidistant `4`-tuple on the unit sphere `S²` (with `sphericalDist 1 = mubDist`) is
orthogonally equivalent to `(1 / √3) • EuclideanGeometry.regularTetrahedronVertices`. -/
theorem isRegularSphericalTetrahedron_sphere_iff_orthogonal_regularTetrahedron
    (q : Fin 4 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (Pairwise fun i j ↦ Metric.sphericalDist 1 (q i) (q j) = mubDist) ↔
      ∃ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
        ∀ i : Fin 4,
          T ((1 / Real.sqrt 3) • EuclideanGeometry.regularTetrahedronVertices i) =
            (q i : EuclideanSpace ℝ (Fin 3)) := by
  have htet : ∀ i j : Fin 4, i ≠ j →
      ⟪(1 / Real.sqrt 3) • EuclideanGeometry.regularTetrahedronVertices i,
        (1 / Real.sqrt 3) • EuclideanGeometry.regularTetrahedronVertices j⟫_ℝ = (-1 / 3 : ℝ) := by
    intro i j hij
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    have hdot : ⟪EuclideanGeometry.regularTetrahedronVertices i,
        EuclideanGeometry.regularTetrahedronVertices j⟫_ℝ = -1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> simp
    rw [hdot, show (1 / Real.sqrt 3) * ((1 / Real.sqrt 3) * (-1)) =
      -(1 / (Real.sqrt 3 * Real.sqrt 3)) by ring, Real.mul_self_sqrt (by norm_num)]; ring
  have htet_self : ∀ i : Fin 4,
      ⟪(1 / Real.sqrt 3) • EuclideanGeometry.regularTetrahedronVertices i,
        (1 / Real.sqrt 3) • EuclideanGeometry.regularTetrahedronVertices i⟫_ℝ = 1 := by
    intro i
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    have hdot : ⟪EuclideanGeometry.regularTetrahedronVertices i,
        EuclideanGeometry.regularTetrahedronVertices i⟫_ℝ = 3 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases i <;> (simp; norm_num)
    rw [hdot, show (1 / Real.sqrt 3) * ((1 / Real.sqrt 3) * 3) =
      3 / (Real.sqrt 3 * Real.sqrt 3) by ring, Real.mul_self_sqrt (by norm_num)]; norm_num
  refine ⟨fun hpair ↦ ?_, ?_⟩
  · refine EuclideanGeometry.exists_linearIsometryEquiv_of_inner_eq _ _ fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      rw [htet_self, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (q i).2, one_pow]
    · rw [htet i j hij, ← cos_mubDist, ← hpair hij, Metric.sphericalDist_one,
        InnerProductGeometry.cos_angle, mem_sphere_zero_iff_norm.mp (q i).2,
        mem_sphere_zero_iff_norm.mp (q j).2, one_mul, div_one]
  · rintro ⟨T, hT⟩ i j hij
    have hm := mubDist_mem_Ioo; rw [Metric.sphericalDist_one]
    have hcos : Real.cos (InnerProductGeometry.angle (q i : EuclideanSpace ℝ (Fin 3))
        (q j : EuclideanSpace ℝ (Fin 3))) = Real.cos mubDist := by
      rw [InnerProductGeometry.cos_angle, mem_sphere_zero_iff_norm.mp (q i).2,
        mem_sphere_zero_iff_norm.mp (q j).2, one_mul, div_one, ← hT i, ← hT j,
        T.inner_map_map, htet i j hij, cos_mubDist]
    exact Real.injOn_cos
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      ⟨hm.1.le, hm.2.le⟩ hcos

/-- Primitive cube root of unity `ω = exp (2 π i / 3)` used to place the regular tetrahedron
vertices on `ℓ ≅ S²(1)` and to shift phases across MUBs in Sections 1 and 4. -/
def omegaCubeRoot : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem omegaCubeRoot_def : omegaCubeRoot = Complex.exp (2 * Real.pi * Complex.I / 3) := (rfl)

theorem norm_omegaCubeRoot : ‖omegaCubeRoot‖ = 1 := by
  rw [omegaCubeRoot_def, show (2 : ℂ) * Real.pi * Complex.I / 3 =
    ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem omegaCubeRoot_re : omegaCubeRoot.re = -1 / 2 := by
  rw [omegaCubeRoot_def, show (2 : ℂ) * Real.pi * Complex.I / 3 =
    ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]; ring

theorem omegaCubeRoot_im : omegaCubeRoot.im = Real.sqrt 3 / 2 := by
  rw [omegaCubeRoot_def, show (2 : ℂ) * Real.pi * Complex.I / 3 =
    ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im]
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

theorem omegaCubeRoot_pow_three : omegaCubeRoot ^ 3 = 1 := by
  rw [omegaCubeRoot_def, ← Complex.exp_nat_mul,
    show (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by push_cast; ring]
  exact Complex.exp_two_pi_mul_I

theorem one_add_omegaCubeRoot_add_sq : 1 + omegaCubeRoot + omegaCubeRoot ^ 2 = 0 := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.one_re, omegaCubeRoot_re, sq, Complex.mul_re,
      omegaCubeRoot_im, Complex.zero_re]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp only [Complex.add_im, Complex.one_im, omegaCubeRoot_im, sq, Complex.mul_im,
      omegaCubeRoot_re, Complex.zero_im]; ring

theorem conj_omegaCubeRoot : conj omegaCubeRoot = omegaCubeRoot ^ 2 := by
  apply Complex.ext
  · simp only [Complex.conj_re, omegaCubeRoot_re, sq, Complex.mul_re, omegaCubeRoot_im]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp only [Complex.conj_im, omegaCubeRoot_im, sq, Complex.mul_im, omegaCubeRoot_re]; ring

/-- Helper inner product for MUB-type vectors `(1/√3) u₀ + (√(2/3) ζ) v₁`. -/
theorem inner_mubCombination {d : ℕ} {u₀ v₁ : EuclideanSpace ℂ (Fin (d + 1))}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (h01 : ⟪u₀, v₁⟫_ℂ = 0) (ζ₁ ζ₂ : ℂ) :
    ⟪((1 / Real.sqrt 3 : ℝ) : ℂ) • u₀ + (((Real.sqrt (2 / 3) : ℝ) : ℂ) * ζ₁) • v₁,
      ((1 / Real.sqrt 3 : ℝ) : ℂ) • u₀ + (((Real.sqrt (2 / 3) : ℝ) : ℂ) * ζ₂) • v₁⟫_ℂ =
      (1 / 3 : ℂ) + (2 / 3 : ℂ) * (conj ζ₁ * ζ₂) := by
  have h10 : ⟪v₁, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  have hsq1 : ((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) = (1 / 3 : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsq2 : ((Real.sqrt (2 / 3) : ℝ) : ℂ) * ((Real.sqrt (2 / 3) : ℝ) : ℂ) = (2 / 3 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]; norm_num
  rw [inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    h01, h10, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hu₀, hv₁,
    RCLike.ofReal_one, one_pow]
  simp only [mul_one, mul_zero, add_zero, zero_add, map_mul, Complex.conj_ofReal]
  linear_combination hsq1 + (conj ζ₁ * ζ₂) * hsq2

/-- Standard unit vectors of the regular spherical tetrahedron on `cpLineSpan u₀ v₁`. -/
def regularTetrahedronVec {d : ℕ} (u₀ v₁ : EuclideanSpace ℂ (Fin (d + 1))) :
    Fin 4 → EuclideanSpace ℂ (Fin (d + 1)) :=
  ![u₀,
    ((1 / Real.sqrt 3 : ℝ) : ℂ) • u₀ + ((Real.sqrt (2 / 3) : ℝ) : ℂ) • v₁,
    ((1 / Real.sqrt 3 : ℝ) : ℂ) • u₀ + (((Real.sqrt (2 / 3) : ℝ) : ℂ) * omegaCubeRoot) • v₁,
    ((1 / Real.sqrt 3 : ℝ) : ℂ) • u₀ +
      (((Real.sqrt (2 / 3) : ℝ) : ℂ) * omegaCubeRoot ^ 2) • v₁]

theorem regularTetrahedronVec_def {d : ℕ} (u₀ v₁ : EuclideanSpace ℂ (Fin (d + 1))) :
    regularTetrahedronVec u₀ v₁ =
      ![u₀,
        ((1 / Real.sqrt 3 : ℝ) : ℂ) • u₀ + ((Real.sqrt (2 / 3) : ℝ) : ℂ) • v₁,
        ((1 / Real.sqrt 3 : ℝ) : ℂ) • u₀ + (((Real.sqrt (2 / 3) : ℝ) : ℂ) * omegaCubeRoot) • v₁,
        ((1 / Real.sqrt 3 : ℝ) : ℂ) • u₀ +
          (((Real.sqrt (2 / 3) : ℝ) : ℂ) * omegaCubeRoot ^ 2) • v₁] := (rfl)

theorem norm_smul_u0_add_v1 {d : ℕ} {u₀ v₁ : EuclideanSpace ℂ (Fin (d + 1))}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (h01 : ⟪u₀, v₁⟫_ℂ = 0) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    ‖((1 / Real.sqrt 3 : ℝ) : ℂ) • u₀ + (((Real.sqrt (2 / 3) : ℝ) : ℂ) * ζ) • v₁‖ = 1 := by
  have hζc : conj ζ * ζ = 1 := by rw [Complex.conj_mul', hζ, Complex.ofReal_one, one_pow]
  have hhi := inner_mubCombination hu₀ hv₁ h01 ζ ζ
  rw [hζc, show (1 / 3 : ℂ) + (2 / 3 : ℂ) * 1 = 1 by norm_num, inner_self_eq_norm_sq_to_K] at hhi
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by simpa [← Complex.ofReal_pow] using congrArg Complex.re hhi)

theorem norm_regularTetrahedronVec {d : ℕ} {u₀ v₁ : EuclideanSpace ℂ (Fin (d + 1))}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (h01 : ⟪u₀, v₁⟫_ℂ = 0) (i : Fin 4) :
    ‖regularTetrahedronVec u₀ v₁ i‖ = 1 := by
  fin_cases i
  · exact hu₀
  · simpa [regularTetrahedronVec] using norm_smul_u0_add_v1 hu₀ hv₁ h01 1 (by simp)
  · exact norm_smul_u0_add_v1 hu₀ hv₁ h01 omegaCubeRoot norm_omegaCubeRoot
  · exact norm_smul_u0_add_v1 hu₀ hv₁ h01 (omegaCubeRoot ^ 2)
      (by rw [norm_pow, norm_omegaCubeRoot, one_pow])

/-- Explicit regular spherical tetrahedron `A, B, C, D` lying on `cpLineSpan u₀ v₁`. -/
def regularTetrahedronPoints {d : ℕ} {u₀ v₁ : EuclideanSpace ℂ (Fin (d + 1))}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (h01 : ⟪u₀, v₁⟫_ℂ = 0) :
    Fin 4 → UnitCurvatureCP d :=
  fun i ↦ unitCPMk (regularTetrahedronVec u₀ v₁ i)
    (ne_zero_of_norm_one (norm_regularTetrahedronVec hu₀ hv₁ h01 i))

theorem regularTetrahedronPoints_apply {d : ℕ} {u₀ v₁ : EuclideanSpace ℂ (Fin (d + 1))}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (h01 : ⟪u₀, v₁⟫_ℂ = 0) (i : Fin 4) :
    regularTetrahedronPoints hu₀ hv₁ h01 i =
      unitCPMk (regularTetrahedronVec u₀ v₁ i)
        (ne_zero_of_norm_one (norm_regularTetrahedronVec hu₀ hv₁ h01 i)) := (rfl)

theorem regularTetrahedronPoints_mem_cpLineSpan {d : ℕ}
    {u₀ v₁ : EuclideanSpace ℂ (Fin (d + 1))} (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (i : Fin 4) :
    regularTetrahedronPoints hu₀ hv₁ h01 i ∈ cpLineSpan u₀ v₁ := by
  refine ⟨regularTetrahedronVec u₀ v₁ i,
    ne_zero_of_norm_one (norm_regularTetrahedronVec hu₀ hv₁ h01 i), ?_, rfl⟩
  have hu : u₀ ∈ Submodule.span ℂ ({u₀, v₁} : Set (EuclideanSpace ℂ (Fin (d + 1)))) :=
    Submodule.subset_span (by simp)
  have hv : v₁ ∈ Submodule.span ℂ ({u₀, v₁} : Set (EuclideanSpace ℂ (Fin (d + 1)))) :=
    Submodule.subset_span (by simp)
  fin_cases i
  · exact hu
  all_goals exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hv)

theorem isRegularSphericalTetrahedron_regularTetrahedronPoints {d : ℕ}
    {u₀ v₁ : EuclideanSpace ℂ (Fin (d + 1))} (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) :
    IsRegularSphericalTetrahedron (regularTetrahedronPoints hu₀ hv₁ h01) := by
  have hn3 : ‖((1 / Real.sqrt 3 : ℝ) : ℂ)‖ = 1 / Real.sqrt 3 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hmix1 : (1 / 3 : ℂ) + (2 / 3 : ℂ) * omegaCubeRoot = Complex.I / (Real.sqrt 3 : ℂ) := by
    apply Complex.ext
    · simp [omegaCubeRoot_re]; norm_num
    · simp only [Complex.add_im, Complex.mul_im, omegaCubeRoot_re, omegaCubeRoot_im,
        Complex.I_im, div_eq_mul_inv, one_mul]; norm_num; ring
  have hmix2 :
      (1 / 3 : ℂ) + (2 / 3 : ℂ) * omegaCubeRoot ^ 2 = -Complex.I / (Real.sqrt 3 : ℂ) := by
    have h := congrArg (starRingEnd ℂ) hmix1
    have h13c : conj (1 / 3 : ℂ) = 1 / 3 := by
      rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    have h23c : conj (2 / 3 : ℂ) = 2 / 3 := by
      rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    rwa [map_add, map_mul, h13c, h23c, conj_omegaCubeRoot, map_div₀, Complex.conj_I,
      Complex.conj_ofReal] at h
  have hnorm_p : ‖(1 / 3 : ℂ) + (2 / 3 : ℂ) * omegaCubeRoot‖ = 1 / Real.sqrt 3 := by
    rw [hmix1, norm_div, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
  have hnorm_m : ‖(1 / 3 : ℂ) + (2 / 3 : ℂ) * omegaCubeRoot ^ 2‖ = 1 / Real.sqrt 3 := by
    rw [hmix2, norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
  have hω3 : conj omegaCubeRoot * omegaCubeRoot ^ 2 = omegaCubeRoot := by
    rw [conj_omegaCubeRoot, ← pow_add, show (2 : ℕ) + 2 = 3 + 1 by norm_num, pow_add,
      omegaCubeRoot_pow_three, pow_one, one_mul]
  have hω3' : conj (omegaCubeRoot ^ 2) * omegaCubeRoot = omegaCubeRoot ^ 2 := by
    rw [map_pow, conj_omegaCubeRoot, ← pow_mul, ← pow_succ,
      show (2 : ℕ) * 2 + 1 = 3 + 2 by norm_num, pow_add, omegaCubeRoot_pow_three, one_mul]
  have hω4 : conj (omegaCubeRoot ^ 2) * 1 = omegaCubeRoot := by
    rw [mul_one, map_pow, conj_omegaCubeRoot, ← pow_mul,
      show (2 : ℕ) * 2 = 3 + 1 by norm_num, pow_add, omegaCubeRoot_pow_three, pow_one, one_mul]
  have hpair_0 (ζ : ℂ) : ‖⟪u₀, ((1 / Real.sqrt 3 : ℝ) : ℂ) • u₀ +
      (((Real.sqrt (2 / 3) : ℝ) : ℂ) * ζ) • v₁⟫_ℂ‖ = 1 / Real.sqrt 3 := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, h01, mul_zero, add_zero,
      inner_self_eq_norm_sq_to_K, hu₀, RCLike.ofReal_one, one_pow, mul_one]; exact hn3
  let c₀ : ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ)
  let c₁ : ℂ := ((Real.sqrt (2 / 3) : ℝ) : ℂ)
  have hv0 : regularTetrahedronVec u₀ v₁ ⟨0, by decide⟩ = u₀ := rfl
  have hv1 : regularTetrahedronVec u₀ v₁ ⟨1, by decide⟩ = c₀ • u₀ + (c₁ * 1) • v₁ := by
    simp [regularTetrahedronVec, c₀, c₁]
  have hv2 : regularTetrahedronVec u₀ v₁ ⟨2, by decide⟩ =
      c₀ • u₀ + (c₁ * omegaCubeRoot) • v₁ := rfl
  have hv3 : regularTetrahedronVec u₀ v₁ ⟨3, by decide⟩ =
      c₀ • u₀ + (c₁ * omegaCubeRoot ^ 2) • v₁ := rfl
  intro i j hij
  dsimp only [regularTetrahedronPoints]
  rw [dist_unitCP_eq (norm_regularTetrahedronVec hu₀ hv₁ h01 i)
      (norm_regularTetrahedronVec hu₀ hv₁ h01 j), mubDist_def]
  congr 2
  fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> dsimp only
  · rw [hv0, hv1]; exact hpair_0 1
  · rw [hv0, hv2]; exact hpair_0 omegaCubeRoot
  · rw [hv0, hv3]; exact hpair_0 (omegaCubeRoot ^ 2)
  · rw [norm_inner_symm, hv0, hv1]; exact hpair_0 1
  · rw [hv1, hv2, inner_mubCombination hu₀ hv₁ h01 1 omegaCubeRoot, map_one, one_mul, hnorm_p]
  · rw [hv1, hv3, inner_mubCombination hu₀ hv₁ h01 1 (omegaCubeRoot ^ 2), map_one, one_mul,
      hnorm_m]
  · rw [norm_inner_symm, hv0, hv2]; exact hpair_0 omegaCubeRoot
  · rw [hv2, hv1, inner_mubCombination hu₀ hv₁ h01 omegaCubeRoot 1, mul_one, conj_omegaCubeRoot,
      hnorm_m]
  · rw [hv2, hv3, inner_mubCombination hu₀ hv₁ h01 omegaCubeRoot (omegaCubeRoot ^ 2), hω3,
      hnorm_p]
  · rw [norm_inner_symm, hv0, hv3]; exact hpair_0 (omegaCubeRoot ^ 2)
  · rw [hv3, hv1, inner_mubCombination hu₀ hv₁ h01 (omegaCubeRoot ^ 2) 1, hω4, hnorm_p]
  · rw [hv3, hv2, inner_mubCombination hu₀ hv₁ h01 (omegaCubeRoot ^ 2) omegaCubeRoot, hω3',
      hnorm_m]

end

end Papers.arxiv_2405_20873
