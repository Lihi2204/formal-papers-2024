module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Marckert, Ludovic Morin, "The
   Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor", arXiv:2411.08456 (v2),
   https://arxiv.org/abs/2411.08456. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2411_08456.TetraReduction

/-!
# Three-Dimensional Tetrahedron Upper Bound (Theorem `theo:upp`)

This module proves Theorem `theo:upp` (`arkiv_version.tex:966-1043`) from Section 4.2 of
Marckert and Morin, *The Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor*
(`arXiv:2411.08456v2`):

- Shared linear-equivalence volume and integrability helpers for the standard tetrahedron
  (`volume_image_linearEquiv_stdTetra`, `det_linearMap_fin3`, `integrableOn_tetraCond_integrand`).
- The sub-tetrahedra `tetraT0`, `tetraT1`, `tetraT2` and floors `tetraF1`, `tetraF2` induced by
  the floor-to-top projection `π_t(x, y)`.
- **Theorem `theo:upp`** (`theo_tetra_upper_bound`): `Q stdTetra stdTetraFloor n ≤ uSeq n` for
  all `n : ℕ`.
-/

namespace Papers.arxiv_2411_08456

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators RealInnerProductSpace

public section

/-! ### Shared 3D linear-volume, integrability, and convex-position helpers -/

theorem mem_frontier_of_subset {E : Type*} [TopologicalSpace E]
    {C₁ C₂ : Set E} {x : E} (hsub : C₁ ⊆ C₂) (hx₁ : x ∈ C₁) (hfr₂ : x ∈ frontier C₂) :
    x ∈ frontier C₁ :=
  ⟨subset_closure hx₁, fun hx_int => hfr₂.2 (interior_mono hsub hx_int)⟩

theorem volume_image_linearEquiv_stdTetra
    (L : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    volume (L.toAffineEquiv '' stdTetra) =
      ENNReal.ofReal |LinearMap.det L.toLinearMap| := by
  have himg : (L.toAffineEquiv : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) '' stdTetra =
      L.toLinearMap '' stdTetra := rfl
  rw [himg, Measure.addHaar_image_linearMap, volume_stdTetra, mul_one]

theorem det_linearMap_fin3
    (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    LinearMap.det L =
      (Matrix.of fun i j : Fin 3 => L (WithLp.toLp 2 (Pi.single j (1 : ℝ))) i).det := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L]
  rfl

theorem Q_nonneg_stdTetra (n : ℕ) : 0 ≤ Q stdTetra stdTetraFloor n := by
  rw [Q_def, Measure.real]
  exact ENNReal.toReal_nonneg

theorem setIntegral_tetraBase2D_eq_interior (f : ℝ × ℝ → ℝ) :
    ∫ p in tetraBase2D, f p = ∫ p in tetraBase2DInterior, f p := by
  refine setIntegral_congr_set ?_
  rw [ae_eq_set]
  exact ⟨volume_tetraBase2D_sdiff_interior,
    by simp [Set.sdiff_eq_empty.mpr tetraBase2DInterior_subset]⟩

theorem setIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℝ}
    {A : Set (ℝ × ℝ)} (hf : ∀ i ∈ s, IntegrableOn (f i) A volume) :
    IntegrableOn (fun p => ∑ i ∈ s, f i p) A volume ∧
      ∫ p in A, (∑ i ∈ s, f i p) = ∑ i ∈ s, ∫ p in A, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ha_int : IntegrableOn (f a) A volume := hf a (Finset.mem_insert_self a t)
    have ht := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_insert ha]
      exact ha_int.add ht.1
    · simp_rw [Finset.sum_insert ha]
      rw [integral_add ha_int ht.1, ht.2]

theorem integrableOn_tetraCond_integrand (m : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ => tetraTopHeight p.1 p.2 *
      (Measure.pi (fun _ : Fin m => uniformMeasureOn stdTetra)).real
        {u | InConvexPositionWithFloor stdTetraFloor (Fin.cons (tetraTopProj p.1 p.2) u)})
      tetraBase2D volume := by
  have : IsProbabilityMeasure (uniformMeasureOn stdTetra) :=
    isProbabilityMeasure_uniformMeasureOn (by rw [volume_stdTetra]; exact one_ne_zero)
      (by rw [volume_stdTetra]; exact ENNReal.one_ne_top)
  have hE_meas : MeasurableSet {u : Fin (m + 1) → EuclideanSpace ℝ (Fin 3) |
      InConvexPositionWithFloor stdTetraFloor u} :=
    (isClosed_inConvexPositionWithFloor (by decide : 1 ≤ 3)
      isCompact_stdTetraFloor).measurableSet
  let F : (ℝ × ℝ) × (Fin m → EuclideanSpace ℝ (Fin 3)) →
      Fin (m + 1) → EuclideanSpace ℝ (Fin 3) :=
    fun p => Fin.cons (tetraTopProj p.1.1 p.1.2) p.2
  have hF_cont : Continuous F := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ ?_ i
    · have hproj : Continuous (fun p : ℝ × ℝ => tetraTopProj p.1 p.2) := by
        have h : (fun p : ℝ × ℝ => tetraTopProj p.1 p.2) =
            fun p => coord3Equiv.symm (p, tetraTopHeight p.1 p.2) := by
          funext p; rw [tetraTopProj_def, coord3Equiv_symm_apply]
        rw [h]
        refine coord3Equiv.symm.continuous.comp (continuous_id.prodMk ?_)
        simp_rw [tetraTopHeight_def]; fun_prop
      change Continuous (fun p : (ℝ × ℝ) × (Fin m → EuclideanSpace ℝ (Fin 3)) =>
        tetraTopProj p.1.1 p.1.2)
      exact hproj.comp continuous_fst
    · intro j
      change Continuous (fun p : (ℝ × ℝ) × (Fin m → EuclideanSpace ℝ (Fin 3)) => p.2 j)
      exact (continuous_apply j).comp continuous_snd
  have hφ_meas : Measurable (fun q : ℝ × ℝ =>
      (Measure.pi (fun _ : Fin m => uniformMeasureOn stdTetra)).real
        {u | InConvexPositionWithFloor stdTetraFloor (Fin.cons (tetraTopProj q.1 q.2) u)}) :=
    ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left (hF_cont.measurable hE_meas))
  have hdom : IntegrableOn (fun _ : ℝ × ℝ => (6 : ℝ)) tetraBase2D volume :=
    integrableOn_const isCompact_tetraBase2D.measure_lt_top.ne
  refine hdom.mono' ?_ ?_
  · have hm1 : Measurable fun p : ℝ × ℝ => tetraTopHeight p.1 p.2 := by
      simp_rw [tetraTopHeight_def]; fun_prop
    exact (hm1.mul hφ_meas).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_tetraBase2D).mpr (Filter.Eventually.of_forall ?_)
    intro p hp
    rw [mem_tetraBase2D_iff] at hp
    have hh0 : 0 ≤ tetraTopHeight p.1 p.2 := by rw [tetraTopHeight_def]; linarith [hp.2.2]
    have hh6 : tetraTopHeight p.1 p.2 ≤ 6 := by
      rw [tetraTopHeight_def]; linarith [hp.1, hp.2.1]
    have hpr0 : 0 ≤ (Measure.pi (fun _ : Fin m => uniformMeasureOn stdTetra)).real
        {u | InConvexPositionWithFloor stdTetraFloor (Fin.cons (tetraTopProj p.1 p.2) u)} :=
      ENNReal.toReal_nonneg
    have hpr1 : (Measure.pi (fun _ : Fin m => uniformMeasureOn stdTetra)).real
        {u | InConvexPositionWithFloor stdTetraFloor (Fin.cons (tetraTopProj p.1 p.2) u)} ≤ 1 := by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    rw [Real.norm_of_nonneg (mul_nonneg hh0 hpr0)]
    nlinarith only [hh0, hh6, hpr0, hpr1]

/-! ### Sub-tetrahedra `T0, T1, T2` and Theorem `theo:upp` (`arkiv_version.tex:966-1043`) -/

/-- Floor `F_1(x, y) = CH({A, B, π_t(x, y)})` of the sub-tetrahedra `T_1(q)` and `T'_1(q)`. -/
noncomputable def tetraF1 (x y : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ ({tetraA, tetraB, tetraTopProj x y} : Set (EuclideanSpace ℝ (Fin 3)))

theorem tetraF1_def (x y : ℝ) :
    tetraF1 x y =
      convexHull ℝ ({tetraA, tetraB, tetraTopProj x y} : Set (EuclideanSpace ℝ (Fin 3))) := by
  rfl

/-- Floor `F_2(x, y) = CH({A, C, π_t(x, y)})` of the sub-tetrahedra `T_2(q)` and `T'_2(q)`. -/
noncomputable def tetraF2 (x y : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ ({tetraA, tetraC, tetraTopProj x y} : Set (EuclideanSpace ℝ (Fin 3)))

theorem tetraF2_def (x y : ℝ) :
    tetraF2 x y =
      convexHull ℝ ({tetraA, tetraC, tetraTopProj x y} : Set (EuclideanSpace ℝ (Fin 3))) := by
  rfl

/-- Upper-bound sub-tetrahedron `T_1(q) = CH({A, B, π_t(q), D})`. -/
noncomputable def tetraT1 (x y : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ ({tetraA, tetraB, tetraTopProj x y, tetraD} : Set (EuclideanSpace ℝ (Fin 3)))

/-- Upper-bound sub-tetrahedron `T_2(q) = CH({A, C, π_t(q), D})`. -/
noncomputable def tetraT2 (x y : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ ({tetraA, tetraC, tetraTopProj x y, tetraD} : Set (EuclideanSpace ℝ (Fin 3)))

/-- Lower tetrahedron `T_0(q) = CH({A, B, C, π_t(q)})` beneath `π_t(q)`. -/
noncomputable def tetraT0 (x y : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ ({tetraA, tetraB, tetraC, tetraTopProj x y} : Set (EuclideanSpace ℝ (Fin 3)))

private noncomputable def linearEquivT1 {x y : ℝ} (hy : y ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.ofLinearMap
    { toFun := fun p =>
        WithLp.toLp 2 ![p 0 + x * p 1, y * p 1, tetraTopHeight x y * p 1 + p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring }
    { toFun := fun q =>
        WithLp.toLp 2
          ![q 0 - (x / y) * q 1, q 1 / y, q 2 - (tetraTopHeight x y / y) * q 1]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring }
    (by
      ext q i
      fin_cases i
      · change q 0 - x / y * q 1 + x * (q 1 / y) = q 0; field_simp [hy]; ring
      · change y * (q 1 / y) = q 1; exact mul_div_cancel₀ (q 1) hy
      · change tetraTopHeight x y * (q 1 / y) + (q 2 - tetraTopHeight x y / y * q 1) = q 2
        field_simp [hy]; ring)
    (by
      ext p i
      fin_cases i
      · change p 0 + x * p 1 - x / y * (y * p 1) = p 0; field_simp [hy]; ring
      · change y * p 1 / y = p 1; exact mul_div_cancel_left₀ (p 1) hy
      · change tetraTopHeight x y * p 1 + p 2 - tetraTopHeight x y / y * (y * p 1) = p 2
        field_simp [hy]; ring)

private noncomputable def linearEquivT2 {x y : ℝ} (hx : x ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.ofLinearMap
    { toFun := fun p =>
        WithLp.toLp 2 ![x * p 0, y * p 0 + p 1, tetraTopHeight x y * p 0 + p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring }
    { toFun := fun q =>
        WithLp.toLp 2
          ![q 0 / x, q 1 - (y / x) * q 0, q 2 - (tetraTopHeight x y / x) * q 0]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring }
    (by
      ext q i
      fin_cases i
      · change x * (q 0 / x) = q 0; exact mul_div_cancel₀ (q 0) hx
      · change y * (q 0 / x) + (q 1 - y / x * q 0) = q 1; field_simp [hx]; ring
      · change tetraTopHeight x y * (q 0 / x) + (q 2 - tetraTopHeight x y / x * q 0) = q 2
        field_simp [hx]; ring)
    (by
      ext p i
      fin_cases i
      · change x * p 0 / x = p 0; exact mul_div_cancel_left₀ (p 0) hx
      · change y * p 0 + p 1 - y / x * (x * p 0) = p 1; field_simp [hx]; ring
      · change tetraTopHeight x y * p 0 + p 2 - tetraTopHeight x y / x * (x * p 0) = p 2
        field_simp [hx]; ring)

private theorem linearEquivT1_apply {x y : ℝ} (hy : y ≠ 0) (p : EuclideanSpace ℝ (Fin 3)) :
    linearEquivT1 (x := x) hy p =
      WithLp.toLp 2 ![p 0 + x * p 1, y * p 1, tetraTopHeight x y * p 1 + p 2] := rfl

private theorem linearEquivT1_symm_apply {x y : ℝ} (hy : y ≠ 0) (q : EuclideanSpace ℝ (Fin 3)) :
    (linearEquivT1 (x := x) hy).symm q =
      WithLp.toLp 2
        ![q 0 - (x / y) * q 1, q 1 / y, q 2 - (tetraTopHeight x y / y) * q 1] := rfl

private theorem linearEquivT2_apply {x y : ℝ} (hx : x ≠ 0) (p : EuclideanSpace ℝ (Fin 3)) :
    linearEquivT2 (y := y) hx p =
      WithLp.toLp 2 ![x * p 0, y * p 0 + p 1, tetraTopHeight x y * p 0 + p 2] := rfl

private theorem linearEquivT2_symm_apply {x y : ℝ} (hx : x ≠ 0) (q : EuclideanSpace ℝ (Fin 3)) :
    (linearEquivT2 (y := y) hx).symm q =
      WithLp.toLp 2
        ![q 0 / x, q 1 - (y / x) * q 0, q 2 - (tetraTopHeight x y / x) * q 0] := rfl

private theorem linearEquivT1_images {x y : ℝ} (hy : y ≠ 0) :
    (linearEquivT1 (x := x) hy).toAffineEquiv '' stdTetra = tetraT1 x y ∧
    (linearEquivT1 (x := x) hy).toAffineEquiv '' stdTetraFloor = tetraF1 x y := by
  have hA : (linearEquivT1 (x := x) hy).toAffineEquiv tetraA = tetraA := by
    ext i; fin_cases i <;> simp [linearEquivT1_apply, tetraA_def]
  have hB : (linearEquivT1 (x := x) hy).toAffineEquiv tetraB = tetraB := by
    ext i; fin_cases i <;> simp [linearEquivT1_apply, tetraB_def]
  have hC : (linearEquivT1 (x := x) hy).toAffineEquiv tetraC = tetraTopProj x y := by
    ext i; fin_cases i <;> simp [linearEquivT1_apply, tetraC_def, tetraTopProj_def]
  have hD : (linearEquivT1 (x := x) hy).toAffineEquiv tetraD = tetraD := by
    ext i; fin_cases i <;> simp [linearEquivT1_apply, tetraD_def]
  constructor
  · rw [stdTetra_def, tetraT1]
    change (linearEquivT1 (x := x) hy).toAffineEquiv.toAffineMap '' convexHull ℝ _ = _
    rw [AffineMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton]
    change convexHull ℝ {(linearEquivT1 (x := x) hy).toAffineEquiv tetraA,
      (linearEquivT1 (x := x) hy).toAffineEquiv tetraB,
      (linearEquivT1 (x := x) hy).toAffineEquiv tetraC,
      (linearEquivT1 (x := x) hy).toAffineEquiv tetraD} = _
    rw [hA, hB, hC, hD]
  · rw [stdTetraFloor_def, tetraF1]
    change (linearEquivT1 (x := x) hy).toAffineEquiv.toAffineMap '' convexHull ℝ _ = _
    rw [AffineMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton]
    change convexHull ℝ {(linearEquivT1 (x := x) hy).toAffineEquiv tetraA,
      (linearEquivT1 (x := x) hy).toAffineEquiv tetraB,
      (linearEquivT1 (x := x) hy).toAffineEquiv tetraC} = _
    rw [hA, hB, hC]

private theorem linearEquivT2_images {x y : ℝ} (hx : x ≠ 0) :
    (linearEquivT2 (y := y) hx).toAffineEquiv '' stdTetra = tetraT2 x y ∧
    (linearEquivT2 (y := y) hx).toAffineEquiv '' stdTetraFloor = tetraF2 x y := by
  have hA : (linearEquivT2 (y := y) hx).toAffineEquiv tetraA = tetraA := by
    ext i; fin_cases i <;> simp [linearEquivT2_apply, tetraA_def]
  have hB : (linearEquivT2 (y := y) hx).toAffineEquiv tetraB = tetraTopProj x y := by
    ext i; fin_cases i <;> simp [linearEquivT2_apply, tetraB_def, tetraTopProj_def]
  have hC : (linearEquivT2 (y := y) hx).toAffineEquiv tetraC = tetraC := by
    ext i; fin_cases i <;> simp [linearEquivT2_apply, tetraC_def]
  have hD : (linearEquivT2 (y := y) hx).toAffineEquiv tetraD = tetraD := by
    ext i; fin_cases i <;> simp [linearEquivT2_apply, tetraD_def]
  constructor
  · rw [stdTetra_def, tetraT2]
    change (linearEquivT2 (y := y) hx).toAffineEquiv.toAffineMap '' convexHull ℝ _ = _
    rw [AffineMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton]
    change convexHull ℝ {(linearEquivT2 (y := y) hx).toAffineEquiv tetraA,
      (linearEquivT2 (y := y) hx).toAffineEquiv tetraB,
      (linearEquivT2 (y := y) hx).toAffineEquiv tetraC,
      (linearEquivT2 (y := y) hx).toAffineEquiv tetraD} = _
    rw [hA, hB, hC, hD]
    congr 1; ext p; simp; tauto
  · rw [stdTetraFloor_def, tetraF2]
    change (linearEquivT2 (y := y) hx).toAffineEquiv.toAffineMap '' convexHull ℝ _ = _
    rw [AffineMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton]
    change convexHull ℝ {(linearEquivT2 (y := y) hx).toAffineEquiv tetraA,
      (linearEquivT2 (y := y) hx).toAffineEquiv tetraB,
      (linearEquivT2 (y := y) hx).toAffineEquiv tetraC} = _
    rw [hA, hB, hC]
    congr 1; ext p; simp; tauto

private theorem volume_tetraT1 {x y : ℝ} (hy : 0 < y) :
    volume (tetraT1 x y) = ENNReal.ofReal y := by
  rw [← (linearEquivT1_images (x := x) (ne_of_gt hy)).1,
    volume_image_linearEquiv_stdTetra, det_linearMap_fin3, Matrix.det_fin_three]
  simp only [Matrix.of_apply, LinearEquiv.coe_toLinearMap, linearEquivT1_apply,
    Pi.single_apply, Fin.isValue]
  norm_num
  rw [abs_of_pos hy]

private theorem volume_tetraT2 {x y : ℝ} (hx : 0 < x) :
    volume (tetraT2 x y) = ENNReal.ofReal x := by
  rw [← (linearEquivT2_images (y := y) (ne_of_gt hx)).1,
    volume_image_linearEquiv_stdTetra, det_linearMap_fin3, Matrix.det_fin_three]
  simp only [Matrix.of_apply, LinearEquiv.coe_toLinearMap, linearEquivT2_apply,
    Pi.single_apply, Fin.isValue]
  norm_num
  rw [abs_of_pos hx]

private theorem Q_tetraT1 {x y : ℝ} (hy : 0 < y) (k : ℕ) :
    Q (tetraT1 x y) (tetraF1 x y) k = Q stdTetra stdTetraFloor k := by
  have himg := linearEquivT1_images (x := x) (ne_of_gt hy)
  rw [← himg.1, ← himg.2]
  exact Q_image_affineEquiv _ (by rw [volume_stdTetra]; exact one_ne_zero)
    (by rw [volume_stdTetra]; exact ENNReal.one_ne_top)

private theorem Q_tetraT2 {x y : ℝ} (hx : 0 < x) (k : ℕ) :
    Q (tetraT2 x y) (tetraF2 x y) k = Q stdTetra stdTetraFloor k := by
  have himg := linearEquivT2_images (y := y) (ne_of_gt hx)
  rw [← himg.1, ← himg.2]
  exact Q_image_affineEquiv _ (by rw [volume_stdTetra]; exact one_ne_zero)
    (by rw [volume_stdTetra]; exact ENNReal.one_ne_top)

private theorem tetraT1_subset_stdTetra {x y : ℝ} (hp : (x, y) ∈ tetraBase2D) :
    tetraT1 x y ⊆ stdTetra := by
  rw [tetraT1]
  refine convexHull_min ?_ (by rw [stdTetra_def]; exact convex_convexHull ℝ _)
  rintro p (rfl | rfl | rfl | rfl)
  · rw [stdTetra_def]; exact subset_convexHull ℝ _ (by simp)
  · rw [stdTetra_def]; exact subset_convexHull ℝ _ (by simp)
  · rw [stdTetra_eq_set]
    simp only [Set.mem_ofPred_eq, tetraTopProj_zero, tetraTopProj_one, tetraTopProj_two,
      tetraTopHeight_def]
    rw [mem_tetraBase2D_iff] at hp
    exact ⟨hp.1, hp.2.1, hp.2.2, by linarith [hp.2.2], le_rfl⟩
  · rw [stdTetra_def]; exact subset_convexHull ℝ _ (by simp)

private theorem tetraT2_subset_stdTetra {x y : ℝ} (hp : (x, y) ∈ tetraBase2D) :
    tetraT2 x y ⊆ stdTetra := by
  rw [tetraT2]
  refine convexHull_min ?_ (by rw [stdTetra_def]; exact convex_convexHull ℝ _)
  rintro p (rfl | rfl | rfl | rfl)
  · rw [stdTetra_def]; exact subset_convexHull ℝ _ (by simp)
  · rw [stdTetra_def]; exact subset_convexHull ℝ _ (by simp)
  · rw [stdTetra_eq_set]
    simp only [Set.mem_ofPred_eq, tetraTopProj_zero, tetraTopProj_one, tetraTopProj_two,
      tetraTopHeight_def]
    rw [mem_tetraBase2D_iff] at hp
    exact ⟨hp.1, hp.2.1, hp.2.2, by linarith [hp.2.2], le_rfl⟩
  · rw [stdTetra_def]; exact subset_convexHull ℝ _ (by simp)

private theorem stdTetra_subset_union_T0_T1_T2 {x y : ℝ} (hxy : (x, y) ∈ tetraBase2DInterior) :
    stdTetra ⊆ tetraT0 x y ∪ tetraT1 x y ∪ tetraT2 x y := by
  rw [mem_tetraBase2DInterior_iff] at hxy
  rcases hxy with ⟨hx, hy, hxy1⟩
  dsimp only at hx hy hxy1
  have hh_pos : 0 < tetraTopHeight x y := by rw [tetraTopHeight_def]; linarith
  intro p hp
  rw [stdTetra_eq_set] at hp
  simp only [Set.mem_ofPred_eq, tetraTopHeight_def] at hp
  rcases hp with ⟨hp0, hp1, hp01, hp2, hp2h⟩
  by_cases hT0 : y * p 2 ≤ tetraTopHeight x y * p 1 ∧ x * p 2 ≤ tetraTopHeight x y * p 0
  · left; left
    let wπ : ℝ := p 2 / tetraTopHeight x y
    let wB : ℝ := p 0 - x * wπ
    let wC : ℝ := p 1 - y * wπ
    let wA : ℝ := 1 - wB - wC - wπ
    have hwπ : 0 ≤ wπ := div_nonneg hp2 (le_of_lt hh_pos)
    have hwB : 0 ≤ wB := by
      dsimp only [wB, wπ]
      have h := div_le_div_of_nonneg_right hT0.2 (le_of_lt hh_pos)
      rw [mul_div_cancel_left₀ _ (ne_of_gt hh_pos)] at h
      linarith [mul_div_assoc x (p 2) (tetraTopHeight x y)]
    have hwC : 0 ≤ wC := by
      dsimp only [wC, wπ]
      have h := div_le_div_of_nonneg_right hT0.1 (le_of_lt hh_pos)
      rw [mul_div_cancel_left₀ _ (ne_of_gt hh_pos)] at h
      linarith [mul_div_assoc y (p 2) (tetraTopHeight x y)]
    have hwA : 0 ≤ wA := by
      dsimp only [wA, wB, wC, wπ]
      have h1 : (1 - x - y) * (p 2 / tetraTopHeight x y) = p 2 / 6 := by
        rw [tetraTopHeight_def]
        have h1xy : 1 - (x + y) ≠ 0 := by linarith
        field_simp [h1xy]
        ring
      linarith
    let w : Fin 4 → ℝ := ![wA, wB, wC, wπ]
    let pts : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![tetraA, tetraB, tetraC, tetraTopProj x y]
    have hmem := (convex_convexHull ℝ
        ({tetraA, tetraB, tetraC, tetraTopProj x y} : Set (EuclideanSpace ℝ (Fin 3)))).sum_mem
      (t := Finset.univ) (w := w) (z := pts)
      (fun i _ => by fin_cases i <;> simpa [w])
      (by simp [Fin.sum_univ_four, w, wA]; ring)
      (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp [pts]))
    have heq : ∑ i : Fin 4, w i • pts i = p := by
      ext i
      simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w, pts]
      fin_cases i
      · simp [tetraA_def, tetraB_def, tetraC_def, tetraTopProj_def, wB]; ring
      · simp [tetraA_def, tetraB_def, tetraC_def, tetraTopProj_def, wC]; ring
      · simp [tetraA_def, tetraB_def, tetraC_def, tetraTopProj_def, wπ,
          div_mul_cancel₀ _ (ne_of_gt hh_pos)]
    rw [heq] at hmem
    exact hmem
  · by_cases hside : x * p 1 ≤ y * p 0
    · left; right
      rw [← (linearEquivT1_images (x := x) (ne_of_gt hy)).1]
      refine ⟨(linearEquivT1 (x := x) (ne_of_gt hy)).symm p, ?_, by simp⟩
      rw [stdTetra_eq_set]
      have hnot1 : tetraTopHeight x y * p 1 ≤ y * p 2 := by
        by_contra hlt
        push Not at hlt
        apply hT0
        refine ⟨le_of_lt hlt, ?_⟩
        have h1 : y * (x * p 2) ≤ y * (tetraTopHeight x y * p 0) := by
          calc y * (x * p 2) = x * (y * p 2) := by ring
            _ ≤ x * (tetraTopHeight x y * p 1) :=
              mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt hx)
            _ = tetraTopHeight x y * (x * p 1) := by ring
            _ ≤ tetraTopHeight x y * (y * p 0) :=
              mul_le_mul_of_nonneg_left hside (le_of_lt hh_pos)
            _ = y * (tetraTopHeight x y * p 0) := by ring
        exact le_of_mul_le_mul_left h1 hy
      rw [linearEquivT1_symm_apply]
      simp only [Set.mem_ofPred_eq, tetraTopHeight_def, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      have hq0 : 0 ≤ p 0 - x / y * p 1 := by
        have h := div_le_div_of_nonneg_right hside (le_of_lt hy)
        rw [mul_div_cancel_left₀ _ (ne_of_gt hy), mul_div_right_comm] at h
        linarith
      have hq1 : 0 ≤ p 1 / y := div_nonneg hp1 (le_of_lt hy)
      have hq2 : 0 ≤ p 2 - 6 * (1 - (x + y)) / y * p 1 := by
        rw [tetraTopHeight_def] at hnot1
        have h := div_le_div_of_nonneg_right hnot1 (le_of_lt hy)
        rw [mul_div_cancel_left₀ _ (ne_of_gt hy), mul_div_right_comm] at h
        linarith
      have hqtop : p 2 - 6 * (1 - (x + y)) / y * p 1 ≤
          6 * (1 - (p 0 - x / y * p 1 + p 1 / y)) := by
        have hsimp : p 0 - x / y * p 1 + p 1 / y + (p 2 - 6 * (1 - (x + y)) / y * p 1) / 6 =
            p 0 + p 1 + p 2 / 6 := by
          field_simp [ne_of_gt hy]; ring
        linarith
      exact ⟨hq0, hq1, by linarith, hq2, hqtop⟩
    · right
      push Not at hside
      rw [← (linearEquivT2_images (y := y) (ne_of_gt hx)).1]
      refine ⟨(linearEquivT2 (y := y) (ne_of_gt hx)).symm p, ?_, by simp⟩
      rw [stdTetra_eq_set]
      have hnot2 : tetraTopHeight x y * p 0 ≤ x * p 2 := by
        by_contra hlt
        push Not at hlt
        apply hT0
        refine ⟨?_, le_of_lt hlt⟩
        have h1 : x * (y * p 2) ≤ x * (tetraTopHeight x y * p 1) := by
          calc x * (y * p 2) = y * (x * p 2) := by ring
            _ ≤ y * (tetraTopHeight x y * p 0) :=
              mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt hy)
            _ = tetraTopHeight x y * (y * p 0) := by ring
            _ ≤ tetraTopHeight x y * (x * p 1) :=
              mul_le_mul_of_nonneg_left (le_of_lt hside) (le_of_lt hh_pos)
            _ = x * (tetraTopHeight x y * p 1) := by ring
        exact le_of_mul_le_mul_left h1 hx
      rw [linearEquivT2_symm_apply]
      simp only [Set.mem_ofPred_eq, tetraTopHeight_def, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      have hq0 : 0 ≤ p 0 / x := div_nonneg hp0 (le_of_lt hx)
      have hq1 : 0 ≤ p 1 - y / x * p 0 := by
        have h := div_le_div_of_nonneg_right (le_of_lt hside) (le_of_lt hx)
        rw [mul_div_cancel_left₀ _ (ne_of_gt hx), mul_div_right_comm] at h
        linarith
      have hq2 : 0 ≤ p 2 - 6 * (1 - (x + y)) / x * p 0 := by
        rw [tetraTopHeight_def] at hnot2
        have h := div_le_div_of_nonneg_right hnot2 (le_of_lt hx)
        rw [mul_div_cancel_left₀ _ (ne_of_gt hx), mul_div_right_comm] at h
        linarith
      have hqtop : p 2 - 6 * (1 - (x + y)) / x * p 0 ≤
          6 * (1 - (p 0 / x + (p 1 - y / x * p 0))) := by
        have hsimp : p 0 / x + (p 1 - y / x * p 0) + (p 2 - 6 * (1 - (x + y)) / x * p 0) / 6 =
            p 0 + p 1 + p 2 / 6 := by
          field_simp [ne_of_gt hx]; ring
        linarith
      exact ⟨hq0, hq1, by linarith, hq2, hqtop⟩

private theorem upper_cond_pointwise (m : ℕ) {x y : ℝ} (hxy : (x, y) ∈ tetraBase2DInterior) :
    (Measure.pi (fun _ : Fin m => uniformMeasureOn stdTetra)).real
      {u | InConvexPositionWithFloor stdTetraFloor (Fin.cons (tetraTopProj x y) u)} ≤
      ∑ k ∈ Finset.range (m + 1),
        ((Nat.choose m k : ℝ) * y ^ k * x ^ (m - k)) *
          Q stdTetra stdTetraFloor k * Q stdTetra stdTetraFloor (m - k) := by
  classical
  have hxy_mem := hxy
  rw [mem_tetraBase2DInterior_iff] at hxy
  rcases hxy with ⟨hx, hy, hxy1⟩
  dsimp only at hx hy hxy1
  have hxy_base : (x, y) ∈ tetraBase2D := tetraBase2DInterior_subset hxy_mem
  have : IsProbabilityMeasure (uniformMeasureOn stdTetra) :=
    isProbabilityMeasure_uniformMeasureOn (by rw [volume_stdTetra]; exact one_ne_zero)
      (by rw [volume_stdTetra]; exact ENNReal.one_ne_top)
  let μT := uniformMeasureOn stdTetra
  let E_good : Set (Fin m → EuclideanSpace ℝ (Fin 3)) :=
    {u | InConvexPositionWithFloor stdTetraFloor (Fin.cons (tetraTopProj x y) u)}
  let GoodPts : Set (EuclideanSpace ℝ (Fin 3)) := stdTetra \ frontier (tetraT0 x y)
  have hGood_ae : μT GoodPtsᶜ = 0 := by
    rw [show μT = volume.restrict stdTetra from uniformMeasureOn_of_volume_eq_one volume_stdTetra]
    have hfr_meas : MeasurableSet (frontier (tetraT0 x y)) := isClosed_frontier.measurableSet
    rw [Measure.restrict_apply (measurableSet_stdTetra.diff hfr_meas).compl]
    have hsub : GoodPtsᶜ ∩ stdTetra ⊆ frontier (tetraT0 x y) := by
      intro p ⟨hp1, hp2⟩
      simp only [GoodPts, Set.mem_compl_iff, Set.mem_sdiff, not_and, not_not] at hp1
      exact hp1 hp2
    exact measure_mono_null hsub ((convex_convexHull ℝ _).addHaar_frontier volume)
  have hGood_pi_null :
      (Measure.pi (fun _ : Fin m => μT)) (Set.univ.pi fun _ : Fin m => GoodPts)ᶜ = 0 := by
    have hsub : (Set.univ.pi fun _ : Fin m => GoodPts)ᶜ ⊆
        ⋃ i : Fin m, (Function.eval i) ⁻¹' GoodPtsᶜ := by
      intro u hu
      simp only [Set.mem_compl_iff, Set.mem_univ_pi, not_forall] at hu
      obtain ⟨i, hi⟩ := hu
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
    have hmp := measurePreserving_eval (fun _ : Fin m => μT) i
    have hm_compl : MeasurableSet GoodPtsᶜ :=
      (measurableSet_stdTetra.diff isClosed_frontier.measurableSet).compl
    rw [hmp.measure_preimage hm_compl.nullMeasurableSet]
    exact hGood_ae
  let Ev : Finset (Fin m) → Set (Fin m → EuclideanSpace ℝ (Fin 3)) := fun J =>
    {u | (∀ i ∈ J, u i ∈ tetraT1 x y) ∧ (∀ i ∉ J, u i ∈ tetraT2 x y) ∧
      (∀ i ∈ J, u i ∈ frontier (convexHull ℝ ((u '' (J : Set (Fin m))) ∪ tetraF1 x y))) ∧
      (∀ i ∉ J, u i ∈ frontier
        (convexHull ℝ ((u '' ((Jᶜ : Finset (Fin m)) : Set (Fin m))) ∪ tetraF2 x y)))}
  have hsub_ae : E_good ∩ (Set.univ.pi fun _ : Fin m => GoodPts) ⊆
      ⋃ J ∈ (Finset.univ : Finset (Finset (Fin m))), Ev J := by
    intro u ⟨hu_cp, hu_good⟩
    change InConvexPositionWithFloor stdTetraFloor (Fin.cons (tetraTopProj x y) u) at hu_cp
    rw [inConvexPositionWithFloor_def] at hu_cp
    let J : Finset (Fin m) := Finset.univ.filter (fun i => u i ∈ tetraT1 x y)
    refine Set.mem_biUnion (Finset.mem_univ J) ?_
    let C := convexHull ℝ (Set.range (Fin.cons (tetraTopProj x y) u) ∪ stdTetraFloor)
    have hA_C : tetraA ∈ C := subset_convexHull ℝ _
      (Or.inr (by rw [stdTetraFloor_def]; exact subset_convexHull ℝ _ (by simp)))
    have hB_C : tetraB ∈ C := subset_convexHull ℝ _
      (Or.inr (by rw [stdTetraFloor_def]; exact subset_convexHull ℝ _ (by simp)))
    have hC_C : tetraC ∈ C := subset_convexHull ℝ _
      (Or.inr (by rw [stdTetraFloor_def]; exact subset_convexHull ℝ _ (by simp)))
    have hPt_C : tetraTopProj x y ∈ C := subset_convexHull ℝ _ (Or.inl ⟨0, by simp⟩)
    have hT0_sub : tetraT0 x y ⊆ C := by
      rw [tetraT0]
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro p (rfl | rfl | rfl | rfl) <;> assumption
    have hF1_sub : tetraF1 x y ⊆ C := by
      rw [tetraF1]
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro p (rfl | rfl | rfl) <;> assumption
    have hF2_sub : tetraF2 x y ⊆ C := by
      rw [tetraF2]
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro p (rfl | rfl | rfl) <;> assumption
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i hi
      have hnotT1 : u i ∉ tetraT1 x y := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have hgp := hu_good i (Set.mem_univ i)
      have hstd : u i ∈ stdTetra := hgp.1
      have hnotFr : u i ∉ frontier (tetraT0 x y) := hgp.2
      have hnotInt : u i ∉ interior (tetraT0 x y) := by
        intro hint
        have hfr : u i ∈ frontier C := by
          have := hu_cp i.succ
          simpa only [Fin.cons_succ] using this
        exact hfr.2 (interior_mono hT0_sub hint)
      have hnotT0 : u i ∉ tetraT0 x y := fun hmem => hnotFr ⟨subset_closure hmem, hnotInt⟩
      rcases stdTetra_subset_union_T0_T1_T2 hxy_mem hstd with (h0 | h1) | h2
      · exact absurd h0 hnotT0
      · exact absurd h1 hnotT1
      · exact h2
    · intro i hi
      have hC1_sub : convexHull ℝ ((u '' (J : Set (Fin m))) ∪ tetraF1 x y) ⊆ C := by
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro p (⟨j, _, rfl⟩ | hp)
        · exact subset_convexHull ℝ _ (Or.inl ⟨j.succ, by simp⟩)
        · exact hF1_sub hp
      have hui_C1 : u i ∈ convexHull ℝ ((u '' (J : Set (Fin m))) ∪ tetraF1 x y) :=
        subset_convexHull ℝ _ (Or.inl ⟨i, hi, rfl⟩)
      have hfr : u i ∈ frontier C := by
        have := hu_cp i.succ
        simpa only [Fin.cons_succ] using this
      exact mem_frontier_of_subset hC1_sub hui_C1 hfr
    · intro i hi
      have hC2_sub : convexHull ℝ
          ((u '' ((Jᶜ : Finset (Fin m)) : Set (Fin m))) ∪ tetraF2 x y) ⊆ C := by
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro p (⟨j, _, rfl⟩ | hp)
        · exact subset_convexHull ℝ _ (Or.inl ⟨j.succ, by simp⟩)
        · exact hF2_sub hp
      have hui_C2 : u i ∈ convexHull ℝ
          ((u '' ((Jᶜ : Finset (Fin m)) : Set (Fin m))) ∪ tetraF2 x y) :=
        subset_convexHull ℝ _ (Or.inl ⟨i, by simpa using hi, rfl⟩)
      have hfr : u i ∈ frontier C := by
        have := hu_cp i.succ
        simpa only [Fin.cons_succ] using this
      exact mem_frontier_of_subset hC2_sub hui_C2 hfr
  have hEv_val : ∀ J : Finset (Fin m),
      (Measure.pi (fun _ : Fin m => μT)).real (Ev J) =
        y ^ J.card * x ^ (m - J.card) *
          Q stdTetra stdTetraFloor J.card * Q stdTetra stdTetraFloor (m - J.card) := by
    intro J
    have hT1_comp : IsCompact (tetraT1 x y) := by
      rw [tetraT1]; exact isCompact_convexHull_of_isCompact (by simp)
    have hT2_comp : IsCompact (tetraT2 x y) := by
      rw [tetraT2]; exact isCompact_convexHull_of_isCompact (by simp)
    have hF1_comp : IsCompact (tetraF1 x y) := by
      rw [tetraF1]; exact isCompact_convexHull_of_isCompact (by simp)
    have hF2_comp : IsCompact (tetraF2 x y) := by
      rw [tetraF2]; exact isCompact_convexHull_of_isCompact (by simp)
    have hsplit := measure_pi_split_subregions J
      (tetraT1_subset_stdTetra hxy_base) (tetraT2_subset_stdTetra hxy_base)
      hT1_comp.isClosed.measurableSet hT2_comp.isClosed.measurableSet
      (by rw [volume_tetraT1 hy]; exact (ENNReal.ofReal_pos.mpr hy).ne')
      (by rw [volume_tetraT1 hy]; exact ENNReal.ofReal_ne_top)
      (by rw [volume_tetraT2 hx]; exact (ENNReal.ofReal_pos.mpr hx).ne')
      (by rw [volume_tetraT2 hx]; exact ENNReal.ofReal_ne_top)
      hF1_comp hF2_comp
    dsimp only at hsplit
    rw [hsplit.2, Measure.real, volume_tetraT1 hy, ENNReal.toReal_ofReal (le_of_lt hy),
      Measure.real, volume_tetraT2 hx, ENNReal.toReal_ofReal (le_of_lt hx),
      Q_tetraT1 hy, Q_tetraT2 hx]
  have hle_enn : (Measure.pi (fun _ : Fin m => μT)) E_good ≤
      ∑ J : Finset (Fin m), (Measure.pi (fun _ : Fin m => μT)) (Ev J) := by
    have h1 : (Measure.pi (fun _ : Fin m => μT)) E_good ≤
        (Measure.pi (fun _ : Fin m => μT))
          (E_good ∩ (Set.univ.pi fun _ : Fin m => GoodPts)) +
        (Measure.pi (fun _ : Fin m => μT)) (Set.univ.pi fun _ : Fin m => GoodPts)ᶜ := by
      calc (Measure.pi (fun _ : Fin m => μT)) E_good
          ≤ (Measure.pi (fun _ : Fin m => μT))
              ((E_good ∩ (Set.univ.pi fun _ : Fin m => GoodPts)) ∪
                (Set.univ.pi fun _ : Fin m => GoodPts)ᶜ) :=
            measure_mono (fun u hu => by
              by_cases hg : u ∈ Set.univ.pi fun _ : Fin m => GoodPts
              · exact Or.inl ⟨hu, hg⟩
              · exact Or.inr hg)
        _ ≤ _ := measure_union_le _ _
    rw [hGood_pi_null, add_zero] at h1
    exact le_trans h1 (le_trans (measure_mono hsub_ae) (measure_biUnion_finset_le _ _))
  have hle_real : (Measure.pi (fun _ : Fin m => μT)).real E_good ≤
      ∑ J : Finset (Fin m), (Measure.pi (fun _ : Fin m => μT)).real (Ev J) := by
    have hfin : ∑ J : Finset (Fin m), (Measure.pi (fun _ : Fin m => μT)) (Ev J) ≠ ∞ :=
      (ENNReal.sum_lt_top.mpr fun J _ => measure_lt_top _ _).ne
    have h := ENNReal.toReal_mono hfin hle_enn
    rw [ENNReal.toReal_sum fun J _ => measure_ne_top _ _] at h
    exact h
  calc (Measure.pi (fun _ : Fin m => μT)).real E_good
      ≤ ∑ J : Finset (Fin m), (Measure.pi (fun _ : Fin m => μT)).real (Ev J) := hle_real
    _ = ∑ J : Finset (Fin m),
          y ^ J.card * x ^ (m - J.card) *
            Q stdTetra stdTetraFloor J.card * Q stdTetra stdTetraFloor (m - J.card) := by
        refine Finset.sum_congr rfl fun J _ => hEv_val J
    _ = ∑ k ∈ Finset.range (m + 1),
          ∑ _J ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun J => J.card = k),
            y ^ k * x ^ (m - k) *
              Q stdTetra stdTetraFloor k * Q stdTetra stdTetraFloor (m - k) := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun J : Finset (Fin m) => J.card)
          (fun J _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
            simpa using Finset.card_le_univ J)))]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun J hJ => ?_
        rw [(Finset.mem_filter.mp hJ).2]
    _ = ∑ k ∈ Finset.range (m + 1),
          ((Nat.choose m k : ℝ) * y ^ k * x ^ (m - k)) *
            Q stdTetra stdTetraFloor k * Q stdTetra stdTetraFloor (m - k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.univ : Finset (Finset (Fin m))).filter (fun J => J.card = k)).card =
            Nat.choose m k := by
          have heq : (Finset.univ : Finset (Finset (Fin m))).filter (fun J => J.card = k) =
              Finset.powersetCard k (Finset.univ : Finset (Fin m)) := by
            ext J; simp [Finset.mem_powersetCard]
          rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        rw [hcard]
        ring

/-- Theorem `theo:upp` (`arkiv_version.tex:966-1043`): for every `n : ℕ`, `Q_T(n) ≤ u_n`. -/
theorem theo_tetra_upper_bound (n : ℕ) :
    Q stdTetra stdTetraFloor n ≤ uSeq n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [Q_zero (by rw [volume_stdTetra]; exact one_ne_zero)
        (by rw [volume_stdTetra]; exact ENNReal.one_ne_top), uSeq_zero]
    · rw [Q_stdTetra_eq_cond (Nat.succ_pos m), Q_tetra_cond_def, uSeq_succ]
      let f : ℝ × ℝ → ℝ := fun p => tetraTopHeight p.1 p.2 *
        (Measure.pi (fun _ : Fin m => uniformMeasureOn stdTetra)).real
          {u | InConvexPositionWithFloor stdTetraFloor (Fin.cons (tetraTopProj p.1 p.2) u)}
      let g : ℝ × ℝ → ℝ := fun p => tetraTopHeight p.1 p.2 *
        ∑ k ∈ Finset.range (m + 1),
          ((Nat.choose m k : ℝ) * p.2 ^ k * p.1 ^ (m - k)) *
            Q stdTetra stdTetraFloor k * Q stdTetra stdTetraFloor (m - k)
      have hf_int : IntegrableOn f tetraBase2D volume := integrableOn_tetraCond_integrand m
      have hg_cont : Continuous g := by
        dsimp only [g]
        simp_rw [tetraTopHeight_def]
        fun_prop
      have hg_int : IntegrableOn g tetraBase2D volume :=
        hg_cont.continuousOn.integrableOn_compact isCompact_tetraBase2D
      have hfg_le : ∫ p in tetraBase2D, f p ≤ ∫ p in tetraBase2D, g p := by
        rw [setIntegral_tetraBase2D_eq_interior f, setIntegral_tetraBase2D_eq_interior g]
        refine setIntegral_mono_on (hf_int.mono_set tetraBase2DInterior_subset)
          (hg_int.mono_set tetraBase2DInterior_subset)
          isOpen_tetraBase2DInterior.measurableSet fun p hp => ?_
        have hh0 : 0 ≤ tetraTopHeight p.1 p.2 := by
          rw [tetraTopHeight_def]
          rw [mem_tetraBase2DInterior_iff] at hp
          linarith [hp.2.2]
        exact mul_le_mul_of_nonneg_left (upper_cond_pointwise m hp) hh0
      have hg_eval : ∫ p in tetraBase2D, g p =
          (6 / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))) *
            ∑ k ∈ Finset.range (m + 1),
              Q stdTetra stdTetraFloor k * Q stdTetra stdTetraFloor (m - k) := by
        have hrew : g = fun p : ℝ × ℝ => ∑ k ∈ Finset.range (m + 1),
            (6 * (Nat.choose m k : ℝ) * Q stdTetra stdTetraFloor k *
              Q stdTetra stdTetraFloor (m - k)) *
              (p.1 ^ (m - k) * p.2 ^ k * (1 - p.1 - p.2) ^ 1) := by
          funext p
          dsimp only [g]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [tetraTopHeight_def]; ring
        have hterm_int : ∀ k ∈ Finset.range (m + 1),
            IntegrableOn (fun p : ℝ × ℝ =>
              (6 * (Nat.choose m k : ℝ) * Q stdTetra stdTetraFloor k *
                Q stdTetra stdTetraFloor (m - k)) *
                (p.1 ^ (m - k) * p.2 ^ k * (1 - p.1 - p.2) ^ 1))
              tetraBase2D volume := fun k _ => by
          have hc : Continuous (fun p : ℝ × ℝ =>
              (6 * (Nat.choose m k : ℝ) * Q stdTetra stdTetraFloor k *
                Q stdTetra stdTetraFloor (m - k)) *
                (p.1 ^ (m - k) * p.2 ^ k * (1 - p.1 - p.2) ^ 1)) := by fun_prop
          exact hc.continuousOn.integrableOn_compact isCompact_tetraBase2D
        rw [hrew, (setIntegral_finset_sum _ hterm_int).2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [integral_const_mul, setIntegral_tetraBase2D_pow (m - k) k 1]
        have hsum : m - k + k + 1 + 2 = m + 3 := by omega
        rw [hsum, Nat.factorial_one, Nat.cast_one, mul_one]
        have hchoose_r : (Nat.choose m k : ℝ) * (Nat.factorial k : ℝ) *
            (Nat.factorial (m - k) : ℝ) = (Nat.factorial m : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
        have hfac3 : (Nat.factorial (m + 3) : ℝ) =
            ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
              (Nat.factorial m : ℝ) := by
          rw [Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1), Nat.factorial_succ m]
          push_cast; ring
        have hm_fac : (Nat.factorial m : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hden : ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ≠ 0 := by
          positivity
        rw [hfac3]
        calc 6 * (Nat.choose m k : ℝ) * Q stdTetra stdTetraFloor k *
              Q stdTetra stdTetraFloor (m - k) *
              ((Nat.factorial (m - k) : ℝ) * (Nat.factorial k : ℝ) /
                (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
                  (Nat.factorial m : ℝ)))
            = 6 * ((Nat.choose m k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (m - k) : ℝ)) /
                (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
                  (Nat.factorial m : ℝ)) *
                (Q stdTetra stdTetraFloor k * Q stdTetra stdTetraFloor (m - k)) := by ring
          _ = 6 * (Nat.factorial m : ℝ) /
                (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
                  (Nat.factorial m : ℝ)) *
                (Q stdTetra stdTetraFloor k * Q stdTetra stdTetraFloor (m - k)) := by
              rw [hchoose_r]
          _ = 6 / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) *
                (Q stdTetra stdTetraFloor k * Q stdTetra stdTetraFloor (m - k)) := by
              field_simp [hm_fac, hden]
      calc ∫ p in tetraBase2D, f p
          ≤ ∫ p in tetraBase2D, g p := hfg_le
        _ = (6 / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))) *
              ∑ k ∈ Finset.range (m + 1),
                Q stdTetra stdTetraFloor k * Q stdTetra stdTetraFloor (m - k) := hg_eval
        _ ≤ (6 / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))) *
              ∑ k ∈ Finset.range (m + 1), uSeq k * uSeq (m - k) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by positivity)
            have hkm : k < m + 1 := Finset.mem_range.mp hk
            have hmk : m - k < m + 1 := by omega
            exact mul_le_mul (ih k hkm) (ih (m - k) hmk)
              (Q_nonneg_stdTetra (m - k)) (le_trans (Q_nonneg_stdTetra k) (ih k hkm))

end

end Papers.arxiv_2411_08456
