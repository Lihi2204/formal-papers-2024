module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yunhi Cho and Hyounggyu Choi, "Uniqueness of non-Euclidean Mass Center System and Generalized
Pappus' Centroid Theorems in Three Geometries", arXiv:2412.03080 (v1),
https://arxiv.org/abs/2412.03080. Original paper copyright (c) 2024 Yunhi Cho and Hyounggyu Choi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2412_03080/README.md.
-/

public import Papers.arxiv_2412_03080.RegularPolygonSector

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Papers.arxiv_2412_03080.BallSphereSymmetry

/-!
# Centered Area and Mass Center of Non-Euclidean Regular Polygonal Disks

Integrability, intrinsic `2`-dimensional Hausdorff measure, total mass, integral material vector,
centered area $m_{\mathrm{cen}}(P_m^{\mathbb{X}}(a))$, and mass center at `(0, 0, 1)` for the
spherical and hyperbolic regular $m$-gonal disks `regularPolygonDisk G hG m a` ($m \ge 3$), together
with specializations to every `ManifoldMassCenterSystem G 2 2` and isometric-image corollaries,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.integrableOn_one_regularPolygonDisk`,
  `Papers.arxiv_2412_03080.euclideanHausdorffMeasure_regularPolygonDisk_lt_top`,
  `Papers.arxiv_2412_03080.euclideanHausdorffMeasure_regularPolygonDisk_spherical`,
  `Papers.arxiv_2412_03080.euclideanHausdorffMeasure_regularPolygonDisk_hyperbolic`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_regularPolygonDisk_spherical`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_regularPolygonDisk_hyperbolic`:
  unit-density integrability, finite Hausdorff measure, and exact Gauss–Bonnet areas.
* `Papers.arxiv_2412_03080.manifoldIntegralVec_regularPolygonDisk_spherical`,
  `Papers.arxiv_2412_03080.manifoldIntegralVec_regularPolygonDisk_hyperbolic`,
  `Papers.arxiv_2412_03080.manifoldCenteredMass_regularPolygonDisk_spherical`,
  `Papers.arxiv_2412_03080.manifoldCenteredMass_regularPolygonDisk_hyperbolic`,
  `Papers.arxiv_2412_03080.manifoldMassVec_regularPolygonDisk_spherical_ne_zero`,
  `Papers.arxiv_2412_03080.manifoldMassVec_regularPolygonDisk_hyperbolic_ne_zero`,
  `Papers.arxiv_2412_03080.manifoldMassCenter_regularPolygonDisk_spherical`,
  `Papers.arxiv_2412_03080.manifoldMassCenter_regularPolygonDisk_hyperbolic`:
  exact integral material vectors, centered areas $\frac{ma}{2} \tan(a/2) / \tan(\pi/m)$ and
  $\frac{ma}{2} \tanh(a/2) / \tan(\pi/m)$, and mass center at `ModelSpace.basePoint G 2`.
* `Papers.arxiv_2412_03080.ManifoldMassCenterSystem.centeredMass_regularPolygonDisk_spherical`,
  `Papers.arxiv_2412_03080.ManifoldMassCenterSystem.centeredMass_regularPolygonDisk_hyperbolic`,
  `Papers.arxiv_2412_03080.ManifoldMassCenterSystem.massCenter_regularPolygonDisk_spherical`,
  `Papers.arxiv_2412_03080.ManifoldMassCenterSystem.massCenter_regularPolygonDisk_hyperbolic`:
  specializations to any axiomatic `ManifoldMassCenterSystem`.
* `Papers.arxiv_2412_03080.manifoldTotalMass_image_regularPolygonDisk_spherical`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_image_regularPolygonDisk_hyperbolic`,
  `Papers.arxiv_2412_03080.manifoldCenteredMass_image_regularPolygonDisk_spherical`,
  `Papers.arxiv_2412_03080.manifoldCenteredMass_image_regularPolygonDisk_hyperbolic`,
  `Papers.arxiv_2412_03080.manifoldMassVec_image_regularPolygonDisk_spherical_ne_zero`,
  `Papers.arxiv_2412_03080.manifoldMassVec_image_regularPolygonDisk_hyperbolic_ne_zero`,
  `Papers.arxiv_2412_03080.manifoldMassCenter_image_regularPolygonDisk_spherical`,
  `Papers.arxiv_2412_03080.manifoldMassCenter_image_regularPolygonDisk_hyperbolic`:
  isometric image formulas for `g '' regularPolygonDisk G hG m a`.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`,
  Subsection 4.2.3 (`\label{intint}`, lines 1471–1536).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_03080

open Bornology MeasureTheory Set
open scoped ENNReal

/-! ### 1. Integrability, Hausdorff Measure, and Total Mass -/

private lemma sph_centeredMass_pos {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a)
    (ha : a < 2 * Real.pi / m) :
    0 < (m : ℝ) * a / 2 * Real.tan (a / 2) / Real.tan (Real.pi / m) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθ := pi_div_mem_Ioo hm
  have hta := (sph_params_bounds hm ha0 ha).2.2.2.1
  have htθ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  positivity

private lemma hyp_centeredMass_pos {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a) :
    0 < (m : ℝ) * a / 2 * Real.tanh (a / 2) / Real.tan (Real.pi / m) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθ := pi_div_mem_Ioo hm
  have htanh : 0 < Real.tanh (a / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  have htθ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  positivity

/-- Unit-density integrability on a non-Euclidean regular $m$-gonal disk. -/
theorem integrableOn_one_regularPolygonDisk {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a)
    (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic) :
    IntegrableOn (1 : ModelSpace G 2 → ℝ) (regularPolygonDisk G hG m a) μHE[2] := by
  rw [regularPolygonDisk_eq_iUnion_sectorImage hG hm ha0 hGa]
  refine integrableOn_iUnion_of_finite fun p ↦ ?_
  rw [sectorImage_def, integrableOn_image_isometryEquiv_iff]
  exact integrableOn_baseSector_one hG hm ha0 hGa

/-- Finite `2`-dimensional Hausdorff measure of a non-Euclidean regular $m$-gonal disk. -/
theorem euclideanHausdorffMeasure_regularPolygonDisk_lt_top {G : GeometryKind}
    (hG : G ≠ .euclidean) {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a)
    (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic) :
    μHE[2] (regularPolygonDisk G hG m a) < ⊤ := by
  have hint := integrableOn_one_regularPolygonDisk hG hm ha0 hGa
  rw [show (1 : ModelSpace G 2 → ℝ) = fun _ ↦ (1 : ℝ) from rfl, integrableOn_const_iff] at hint
  exact hint.resolve_left (by simp)

private lemma euclideanHausdorffMeasure_regularPolygonDisk_eq {G : GeometryKind}
    (hG : G ≠ .euclidean) {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a)
    (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic) :
    μHE[2] (regularPolygonDisk G hG m a) =
      ENNReal.ofReal (2 * (m : ℝ) * ∫ _ in baseSector G hG m a, (1 : ℝ) ∂μHE[2]) := by
  have hfin_base := euclideanHausdorffMeasure_baseSector_lt_top hG hm ha0 hGa
  have hbase_eq : μHE[2] (baseSector G hG m a) =
      ENNReal.ofReal (∫ _ in baseSector G hG m a, (1 : ℝ) ∂μHE[2]) := by
    rw [← ENNReal.ofReal_toReal hfin_base.ne]
    congr 1
    simp [Measure.real_def]
  rw [regularPolygonDisk_eq_iUnion_sectorImage hG hm ha0 hGa,
    measure_iUnion₀ (fun _ _ hne ↦ aedisjoint_sectorImage hG hm ha0 hGa hne)
      (fun p ↦ (measurableSet_sectorImage hG hm ha0 hGa p.1 p.2).nullMeasurableSet),
    tsum_fintype]
  have hsec : ∀ p : Fin m × Bool,
      μHE[2] (sectorImage G hG m a p.1 p.2) = μHE[2] (baseSector G hG m a) := fun p ↦ by
    rw [sectorImage_def]
    exact (sectorIso G m p.1 p.2).isometry.euclideanHausdorffMeasure_image _
  simp_rw [hsec, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, hbase_eq, nsmul_eq_mul, ← ENNReal.ofReal_natCast (m * 2),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  push_cast
  ring

private lemma sph_area_formula_eq {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a)
    (ha : a < 2 * Real.pi / m) :
    2 * (m : ℝ) * (∫ _ in baseSector .spherical (by decide) m a, (1 : ℝ) ∂μHE[2]) =
      2 * Real.pi - 2 * (m : ℝ) * Real.arccos (Real.cos (Real.pi / m) / Real.cos (a / 2)) := by
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  rw [integral_baseSector_one_spherical hm ha0 ha]
  field_simp [hm_ne]

private lemma hyp_area_formula_eq {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a) :
    2 * (m : ℝ) * (∫ _ in baseSector .hyperbolic (by decide) m a, (1 : ℝ) ∂μHE[2]) =
      2 * (m : ℝ) * Real.arccos (Real.cos (Real.pi / m) / Real.cosh (a / 2)) - 2 * Real.pi := by
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  rw [integral_baseSector_one_hyperbolic hm ha0]
  field_simp [hm_ne]

/-- Intrinsic Hausdorff measure of a spherical regular $m$-gonal disk. -/
theorem euclideanHausdorffMeasure_regularPolygonDisk_spherical {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) (ha : a < 2 * Real.pi / m) :
    μHE[2] (regularPolygonDisk .spherical (by decide) m a) =
      ENNReal.ofReal (2 * Real.pi -
        2 * (m : ℝ) * Real.arccos (Real.cos (Real.pi / m) / Real.cos (a / 2))) := by
  rw [euclideanHausdorffMeasure_regularPolygonDisk_eq (by decide) hm ha0 (Or.inl ⟨rfl, ha⟩),
    sph_area_formula_eq hm ha0 ha]

/-- Intrinsic Hausdorff measure of a hyperbolic regular $m$-gonal disk. -/
theorem euclideanHausdorffMeasure_regularPolygonDisk_hyperbolic {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) :
    μHE[2] (regularPolygonDisk .hyperbolic (by decide) m a) =
      ENNReal.ofReal (2 * (m : ℝ) *
        Real.arccos (Real.cos (Real.pi / m) / Real.cosh (a / 2)) - 2 * Real.pi) := by
  rw [euclideanHausdorffMeasure_regularPolygonDisk_eq (by decide) hm ha0 (Or.inr rfl),
    hyp_area_formula_eq hm ha0]

/-- Total area of a unit-density spherical regular $m$-gonal disk. -/
theorem manifoldTotalMass_regularPolygonDisk_spherical {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) (ha : a < 2 * Real.pi / m) :
    manifoldTotalMass .spherical 2 (regularPolygonDisk .spherical (by decide) m a) 1 =
      2 * Real.pi - 2 * (m : ℝ) * Real.arccos (Real.cos (Real.pi / m) / Real.cos (a / 2)) := by
  refine manifoldTotalMass_one_of_measure ?_
    (euclideanHausdorffMeasure_regularPolygonDisk_spherical hm ha0 ha)
  rw [← sph_area_formula_eq hm ha0 ha]
  exact mul_nonneg (by positivity)
    (integral_baseSector_one_pos (by decide) hm ha0 (Or.inl ⟨rfl, ha⟩)).le

/-- Total area of a unit-density hyperbolic regular $m$-gonal disk. -/
theorem manifoldTotalMass_regularPolygonDisk_hyperbolic {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) :
    manifoldTotalMass .hyperbolic 2 (regularPolygonDisk .hyperbolic (by decide) m a) 1 =
      2 * (m : ℝ) * Real.arccos (Real.cos (Real.pi / m) / Real.cosh (a / 2)) - 2 * Real.pi := by
  refine manifoldTotalMass_one_of_measure ?_
    (euclideanHausdorffMeasure_regularPolygonDisk_hyperbolic hm ha0)
  rw [← hyp_area_formula_eq hm ha0]
  exact mul_nonneg (by positivity)
    (integral_baseSector_one_pos (by decide) hm ha0 (Or.inr rfl)).le

/-! ### 2. Integral Material Vector via Dihedral Symmetry -/

private lemma manifoldIntegralVec_regularPolygonDisk_eq_smul {G : GeometryKind}
    (hG : G ≠ .euclidean) {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha0 : 0 < a)
    (hGa : G = .spherical ∧ a < 2 * Real.pi / m ∨ G = .hyperbolic) :
    manifoldIntegralVec G 2 (regularPolygonDisk G hG m a) 1 =
      (2 * (m : ℝ) * ∫ x in baseSector G hG m a, x.val 2 ∂μHE[2]) •
        (ModelSpace.basePoint G 2).val := by
  have hm_pos : 0 < m := by omega
  set M := regularPolygonDisk G hG m a
  set v := manifoldIntegralVec G 2 M 1
  have hint_val : IntegrableOn (fun x : ModelSpace G 2 ↦ (1 : ℝ) • x.val) M μHE[2] :=
    integrableOn_smul_val_of_isBounded (isBounded_regularPolygonDisk hG hm ha0)
      (integrableOn_one_regularPolygonDisk hG hm ha0 hGa)
  have hv_coord : ∀ i : Fin 3, v i = ∫ x in M, x.val i ∂μHE[2] := fun i ↦ by
    change (EuclideanSpace.proj (𝕜 := ℝ) i) v = _
    dsimp only [v]
    rw [manifoldIntegralVec_def]
    simp only [Pi.one_apply]
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint_val]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp)
  have hint_coord : ∀ i : Fin 3, IntegrableOn (fun x : ModelSpace G 2 ↦ x.val i) M μHE[2] :=
    fun i ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hint_val).congr
      (Filter.Eventually.of_forall fun x ↦ by simp)
  set θ : ℝ := 2 * Real.pi / m
  set g := polyRotate G θ
  have hmp := g.measurePreserving_euclideanHausdorffMeasure 2
  have hemb := g.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hgM : g '' M = M := image_polyRotate_regularPolygonDisk hG hm_pos a
  have hv_rot : v = ∫ x in M, (1 : ℝ) • (g x).val ∂μHE[2] := by
    dsimp only [v]
    rw [manifoldIntegralVec_def]
    simp only [Pi.one_apply]
    conv_lhs => rw [← hgM]
    exact hmp.setIntegral_image_emb hemb (fun y ↦ (1 : ℝ) • y.val) M
  have hint_gval : IntegrableOn (fun x : ModelSpace G 2 ↦ (1 : ℝ) • (g x).val) M μHE[2] :=
    ((hmp.restrict_image_emb hemb M).integrable_comp_emb hemb
      (g := fun y : ModelSpace G 2 ↦ (1 : ℝ) • y.val)).mpr
      (by
        change IntegrableOn (fun y : ModelSpace G 2 ↦ (1 : ℝ) • y.val) (g '' M) μHE[2]
        rwa [hgM])
  have h0_eq : v 0 = v 0 * Real.cos θ + v 1 * Real.sin θ := by
    have h1 : (EuclideanSpace.proj (𝕜 := ℝ) 0) v =
        ∫ x in M, (x.val 0 * Real.cos θ + x.val 1 * Real.sin θ) ∂μHE[2] := by
      conv_lhs => rw [hv_rot]
      rw [← (EuclideanSpace.proj (𝕜 := ℝ) 0).integral_comp_comm hint_gval]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      change ((1 : ℝ) • (g x).val) 0 = _
      rw [one_smul, val_polyRotate, (rotAmbient_apply θ x.val).1]
    rw [integral_add ((hint_coord 0).mul_const _) ((hint_coord 1).mul_const _),
      integral_mul_const, integral_mul_const, ← hv_coord 0, ← hv_coord 1] at h1
    exact h1
  have h1_eq : v 1 = -v 0 * Real.sin θ + v 1 * Real.cos θ := by
    have h1 : (EuclideanSpace.proj (𝕜 := ℝ) 1) v =
        ∫ x in M, (x.val 1 * Real.cos θ - x.val 0 * Real.sin θ) ∂μHE[2] := by
      conv_lhs => rw [hv_rot]
      rw [← (EuclideanSpace.proj (𝕜 := ℝ) 1).integral_comp_comm hint_gval]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      change ((1 : ℝ) • (g x).val) 1 = _
      rw [one_smul, val_polyRotate, (rotAmbient_apply θ x.val).2.1]
      ring
    rw [integral_sub ((hint_coord 1).mul_const _) ((hint_coord 0).mul_const _),
      integral_mul_const, integral_mul_const, ← hv_coord 1, ← hv_coord 0] at h1
    change v 1 = _ at h1
    linarith
  have hcos_lt : Real.cos θ < 1 := by
    have hm_r : (2 : ℝ) < m := by exact_mod_cast (by omega : 2 < m)
    have hm_pos_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
    have hθ0 : 0 < θ := div_pos (by positivity) hm_pos_r
    have hθpi : θ < Real.pi := by
      dsimp only [θ]
      rw [div_lt_iff₀ hm_pos_r]
      nlinarith [Real.pi_pos]
    simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0.le, hθpi.le⟩ hθ0
  have hden_pos : 0 < 2 * (1 - Real.cos θ) := by linarith
  have hv0 : v 0 = 0 := by
    have hmul : 2 * (1 - Real.cos θ) * v 0 = 0 := by
      linear_combination (1 - Real.cos θ) * h0_eq + Real.sin θ * h1_eq -
        v 0 * Real.sin_sq_add_cos_sq θ
    exact (mul_eq_zero.mp hmul).resolve_left hden_pos.ne'
  have hv1 : v 1 = 0 := by
    have hmul : 2 * (1 - Real.cos θ) * v 1 = 0 := by
      linear_combination (1 - Real.cos θ) * h1_eq - Real.sin θ * h0_eq -
        v 1 * Real.sin_sq_add_cos_sq θ
    exact (mul_eq_zero.mp hmul).resolve_left hden_pos.ne'
  have hv2 : v 2 = 2 * (m : ℝ) * ∫ x in baseSector G hG m a, x.val 2 ∂μHE[2] := by
    rw [hv_coord 2]
    have hfi : IntegrableOn (fun x : ModelSpace G 2 ↦ x.val 2)
        (⋃ p : Fin m × Bool, sectorImage G hG m a p.1 p.2) μHE[2] := by
      rw [← regularPolygonDisk_eq_iUnion_sectorImage hG hm ha0 hGa]
      exact hint_coord 2
    have hunion := integral_iUnion_ae
      (fun p : Fin m × Bool ↦ (measurableSet_sectorImage hG hm ha0 hGa p.1 p.2).nullMeasurableSet)
      (fun _ _ hne ↦ aedisjoint_sectorImage hG hm ha0 hGa hne) hfi
    rw [show M = ⋃ p : Fin m × Bool, sectorImage G hG m a p.1 p.2 from
      regularPolygonDisk_eq_iUnion_sectorImage hG hm ha0 hGa, hunion, tsum_fintype]
    have hsec : ∀ p : Fin m × Bool,
        (∫ x in sectorImage G hG m a p.1 p.2, x.val 2 ∂μHE[2]) =
          ∫ x in baseSector G hG m a, x.val 2 ∂μHE[2] := fun p ↦ by
      let iso := sectorIso G m p.1 p.2
      rw [sectorImage_def,
        (iso.measurePreserving_euclideanHausdorffMeasure 2).setIntegral_image_emb
          iso.toHomeomorph.toMeasurableEquiv.measurableEmbedding
          (fun x : ModelSpace G 2 ↦ x.val 2) (baseSector G hG m a)]
      exact integral_congr_ae
        (Filter.Eventually.of_forall fun x ↦ val_sectorIso_last G m p.1 p.2 x)
    simp_rw [hsec, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  ext i
  fin_cases i
  · simpa [ModelSpace.val_basePoint] using hv0
  · simpa [ModelSpace.val_basePoint] using hv1
  · simpa [ModelSpace.val_basePoint] using hv2

/-- Ambient integral material vector of a unit-density spherical regular $m$-gonal disk. -/
theorem manifoldIntegralVec_regularPolygonDisk_spherical {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) (ha : a < 2 * Real.pi / m) :
    manifoldIntegralVec .spherical 2 (regularPolygonDisk .spherical (by decide) m a) 1 =
      ((m : ℝ) * a / 2 * Real.tan (a / 2) / Real.tan (Real.pi / m)) •
        (ModelSpace.basePoint .spherical 2).val := by
  rw [manifoldIntegralVec_regularPolygonDisk_eq_smul (by decide) hm ha0 (Or.inl ⟨rfl, ha⟩),
    integral_baseSector_last_spherical hm ha0 ha]

/-- Ambient integral material vector of a unit-density hyperbolic regular $m$-gonal disk. -/
theorem manifoldIntegralVec_regularPolygonDisk_hyperbolic {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) :
    manifoldIntegralVec .hyperbolic 2 (regularPolygonDisk .hyperbolic (by decide) m a) 1 =
      ((m : ℝ) * a / 2 * Real.tanh (a / 2) / Real.tan (Real.pi / m)) •
        (ModelSpace.basePoint .hyperbolic 2).val := by
  rw [manifoldIntegralVec_regularPolygonDisk_eq_smul (by decide) hm ha0 (Or.inr rfl),
    integral_baseSector_last_hyperbolic hm ha0]

/-! ### 3. Centered Area, Nonvanishing Material Vector, and Mass Center -/

/-- Centered area of a unit-density spherical regular $m$-gonal disk:
$m_{\mathrm{cen}}(P_m^{\mathbb{S}}(a)) = \frac{ma}{2}\tan(a/2)\cot(\pi/m)$. -/
theorem manifoldCenteredMass_regularPolygonDisk_spherical {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) (ha : a < 2 * Real.pi / m) :
    manifoldCenteredMass .spherical 2 (regularPolygonDisk .spherical (by decide) m a) 1
      (fun _ _ ↦ zero_le_one) =
      (m : ℝ) * a / 2 * Real.tan (a / 2) / Real.tan (Real.pi / m) :=
  manifoldCenteredMass_eq_of_integralVec_nonneg _ (sph_centeredMass_pos hm ha0 ha).le
    (manifoldIntegralVec_regularPolygonDisk_spherical hm ha0 ha)

/-- Centered area of a unit-density hyperbolic regular $m$-gonal disk:
$m_{\mathrm{cen}}(P_m^{\mathbb{H}}(a)) = \frac{ma}{2}\tanh(a/2)\cot(\pi/m)$. -/
theorem manifoldCenteredMass_regularPolygonDisk_hyperbolic {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) :
    manifoldCenteredMass .hyperbolic 2 (regularPolygonDisk .hyperbolic (by decide) m a) 1
      (fun _ _ ↦ zero_le_one) =
      (m : ℝ) * a / 2 * Real.tanh (a / 2) / Real.tan (Real.pi / m) :=
  manifoldCenteredMass_eq_of_integralVec_nonneg _ (hyp_centeredMass_pos hm ha0).le
    (manifoldIntegralVec_regularPolygonDisk_hyperbolic hm ha0)

/-- Nonvanishing of `manifoldMassVec` on a spherical regular $m$-gonal disk. -/
theorem manifoldMassVec_regularPolygonDisk_spherical_ne_zero {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) (ha : a < 2 * Real.pi / m) :
    manifoldMassVec .spherical 2 (regularPolygonDisk .spherical (by decide) m a) 1
      (fun _ _ ↦ zero_le_one) ≠ 0 :=
  manifoldMassVec_ne_zero_of_integralVec_pos _ (sph_centeredMass_pos hm ha0 ha)
    (manifoldIntegralVec_regularPolygonDisk_spherical hm ha0 ha)

/-- Nonvanishing of `manifoldMassVec` on a hyperbolic regular $m$-gonal disk. -/
theorem manifoldMassVec_regularPolygonDisk_hyperbolic_ne_zero {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) :
    manifoldMassVec .hyperbolic 2 (regularPolygonDisk .hyperbolic (by decide) m a) 1
      (fun _ _ ↦ zero_le_one) ≠ 0 :=
  manifoldMassVec_ne_zero_of_integralVec_pos _ (hyp_centeredMass_pos hm ha0)
    (manifoldIntegralVec_regularPolygonDisk_hyperbolic hm ha0)

/-- Mass center of a spherical regular $m$-gonal disk equals `ModelSpace.basePoint .spherical 2`. -/
theorem manifoldMassCenter_regularPolygonDisk_spherical {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) (ha : a < 2 * Real.pi / m) :
    (manifoldMassVec .spherical 2 (regularPolygonDisk .spherical (by decide) m a) 1
      (fun _ _ ↦ zero_le_one)).toModelSpace
      (manifoldMassVec_regularPolygonDisk_spherical_ne_zero hm ha0 ha) =
      ModelSpace.basePoint .spherical 2 :=
  toModelSpace_manifoldMassVec_eq_of_integralVec_pos _ (sph_centeredMass_pos hm ha0 ha)
    (manifoldIntegralVec_regularPolygonDisk_spherical hm ha0 ha) _

/-- Mass center of a hyperbolic regular $m$-gonal disk equals `ModelSpace.basePoint .hyperbolic 2`.
-/
theorem manifoldMassCenter_regularPolygonDisk_hyperbolic {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) :
    (manifoldMassVec .hyperbolic 2 (regularPolygonDisk .hyperbolic (by decide) m a) 1
      (fun _ _ ↦ zero_le_one)).toModelSpace
      (manifoldMassVec_regularPolygonDisk_hyperbolic_ne_zero hm ha0) =
      ModelSpace.basePoint .hyperbolic 2 :=
  toModelSpace_manifoldMassVec_eq_of_integralVec_pos _ (hyp_centeredMass_pos hm ha0)
    (manifoldIntegralVec_regularPolygonDisk_hyperbolic hm ha0) _

/-! ### 4. Specializations to Any `ManifoldMassCenterSystem` -/

/-- Any `ManifoldMassCenterSystem` assigns the spherical regular $m$-gonal disk the centered area
$\frac{ma}{2}\tan(a/2)\cot(\pi/m)$. -/
theorem ManifoldMassCenterSystem.centeredMass_regularPolygonDisk_spherical
    (F : ManifoldMassCenterSystem .spherical 2 2) {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) (ha : a < 2 * Real.pi / m)
    (hM : MeasurableSet (regularPolygonDisk .spherical (by decide) m a) :=
      measurableSet_regularPolygonDisk_nonEuclidean (by decide) m a)
    (hbdd : IsBounded (regularPolygonDisk .spherical (by decide) m a) :=
      isBounded_regularPolygonDisk (by decide) hm ha0)
    (hint : IntegrableOn (1 : ModelSpace .spherical 2 → ℝ)
      (regularPolygonDisk .spherical (by decide) m a) μHE[2] :=
      integrableOn_one_regularPolygonDisk (by decide) hm ha0 (Or.inl ⟨rfl, ha⟩)) :
    F.centeredMass (regularPolygonDisk .spherical (by decide) m a) 1 hM hbdd
      (fun _ _ ↦ zero_le_one) hint =
      (m : ℝ) * a / 2 * Real.tan (a / 2) / Real.tan (Real.pi / m) := by
  rw [F.centeredMass_eq_manifoldCenteredMass]
  exact manifoldCenteredMass_regularPolygonDisk_spherical hm ha0 ha

/-- Any `ManifoldMassCenterSystem` assigns the hyperbolic regular $m$-gonal disk the centered area
$\frac{ma}{2}\tanh(a/2)\cot(\pi/m)$. -/
theorem ManifoldMassCenterSystem.centeredMass_regularPolygonDisk_hyperbolic
    (F : ManifoldMassCenterSystem .hyperbolic 2 2) {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a)
    (hM : MeasurableSet (regularPolygonDisk .hyperbolic (by decide) m a) :=
      measurableSet_regularPolygonDisk_nonEuclidean (by decide) m a)
    (hbdd : IsBounded (regularPolygonDisk .hyperbolic (by decide) m a) :=
      isBounded_regularPolygonDisk (by decide) hm ha0)
    (hint : IntegrableOn (1 : ModelSpace .hyperbolic 2 → ℝ)
      (regularPolygonDisk .hyperbolic (by decide) m a) μHE[2] :=
      integrableOn_one_regularPolygonDisk (by decide) hm ha0 (Or.inr rfl)) :
    F.centeredMass (regularPolygonDisk .hyperbolic (by decide) m a) 1 hM hbdd
      (fun _ _ ↦ zero_le_one) hint =
      (m : ℝ) * a / 2 * Real.tanh (a / 2) / Real.tan (Real.pi / m) := by
  rw [F.centeredMass_eq_manifoldCenteredMass]
  exact manifoldCenteredMass_regularPolygonDisk_hyperbolic hm ha0

/-- Any `ManifoldMassCenterSystem` places the mass center of a spherical regular $m$-gonal disk at
`ModelSpace.basePoint .spherical 2`. -/
theorem ManifoldMassCenterSystem.massCenter_regularPolygonDisk_spherical
    (F : ManifoldMassCenterSystem .spherical 2 2) {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) (ha : a < 2 * Real.pi / m)
    (hM : MeasurableSet (regularPolygonDisk .spherical (by decide) m a) :=
      measurableSet_regularPolygonDisk_nonEuclidean (by decide) m a)
    (hbdd : IsBounded (regularPolygonDisk .spherical (by decide) m a) :=
      isBounded_regularPolygonDisk (by decide) hm ha0)
    (hint : IntegrableOn (1 : ModelSpace .spherical 2 → ℝ)
      (regularPolygonDisk .spherical (by decide) m a) μHE[2] :=
      integrableOn_one_regularPolygonDisk (by decide) hm ha0 (Or.inl ⟨rfl, ha⟩))
    (hne : F.eval (regularPolygonDisk .spherical (by decide) m a) 1 hM hbdd
      (fun _ _ ↦ zero_le_one) hint ≠ 0 := by
        rw [F.eval_eq_manifoldMassVec]
        exact manifoldMassVec_regularPolygonDisk_spherical_ne_zero hm ha0 ha) :
    F.massCenter (regularPolygonDisk .spherical (by decide) m a) 1 hM hbdd
      (fun _ _ ↦ zero_le_one) hint hne = ModelSpace.basePoint .spherical 2 := by
  apply ModelSpace.ext
  rw [ManifoldMassCenterSystem.val_massCenter, F.eval_eq_manifoldMassVec,
    ← MaterialVec.val_toModelSpace (manifoldMassVec_regularPolygonDisk_spherical_ne_zero hm ha0 ha),
    manifoldMassCenter_regularPolygonDisk_spherical hm ha0 ha]

/-- Any `ManifoldMassCenterSystem` places the mass center of a hyperbolic regular $m$-gonal disk at
`ModelSpace.basePoint .hyperbolic 2`. -/
theorem ManifoldMassCenterSystem.massCenter_regularPolygonDisk_hyperbolic
    (F : ManifoldMassCenterSystem .hyperbolic 2 2) {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a)
    (hM : MeasurableSet (regularPolygonDisk .hyperbolic (by decide) m a) :=
      measurableSet_regularPolygonDisk_nonEuclidean (by decide) m a)
    (hbdd : IsBounded (regularPolygonDisk .hyperbolic (by decide) m a) :=
      isBounded_regularPolygonDisk (by decide) hm ha0)
    (hint : IntegrableOn (1 : ModelSpace .hyperbolic 2 → ℝ)
      (regularPolygonDisk .hyperbolic (by decide) m a) μHE[2] :=
      integrableOn_one_regularPolygonDisk (by decide) hm ha0 (Or.inr rfl))
    (hne : F.eval (regularPolygonDisk .hyperbolic (by decide) m a) 1 hM hbdd
      (fun _ _ ↦ zero_le_one) hint ≠ 0 := by
        rw [F.eval_eq_manifoldMassVec]
        exact manifoldMassVec_regularPolygonDisk_hyperbolic_ne_zero hm ha0) :
    F.massCenter (regularPolygonDisk .hyperbolic (by decide) m a) 1 hM hbdd
      (fun _ _ ↦ zero_le_one) hint hne = ModelSpace.basePoint .hyperbolic 2 := by
  apply ModelSpace.ext
  rw [ManifoldMassCenterSystem.val_massCenter, F.eval_eq_manifoldMassVec,
    ← MaterialVec.val_toModelSpace (manifoldMassVec_regularPolygonDisk_hyperbolic_ne_zero hm ha0),
    manifoldMassCenter_regularPolygonDisk_hyperbolic hm ha0]

/-! ### 5. Isometric Image Corollaries -/

/-- Total area of any isometric image of a spherical regular $m$-gonal disk. -/
theorem manifoldTotalMass_image_regularPolygonDisk_spherical
    (g : ModelSpace .spherical 2 ≃ᵢ ModelSpace .spherical 2) {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) (ha : a < 2 * Real.pi / m) :
    manifoldTotalMass .spherical 2 (g '' regularPolygonDisk .spherical (by decide) m a) 1 =
      2 * Real.pi - 2 * (m : ℝ) * Real.arccos (Real.cos (Real.pi / m) / Real.cos (a / 2)) := by
  rw [manifoldTotalMass_image_isometryEquiv]
  exact manifoldTotalMass_regularPolygonDisk_spherical hm ha0 ha

/-- Total area of any isometric image of a hyperbolic regular $m$-gonal disk. -/
theorem manifoldTotalMass_image_regularPolygonDisk_hyperbolic
    (g : ModelSpace .hyperbolic 2 ≃ᵢ ModelSpace .hyperbolic 2) {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) :
    manifoldTotalMass .hyperbolic 2 (g '' regularPolygonDisk .hyperbolic (by decide) m a) 1 =
      2 * (m : ℝ) * Real.arccos (Real.cos (Real.pi / m) / Real.cosh (a / 2)) - 2 * Real.pi := by
  rw [manifoldTotalMass_image_isometryEquiv]
  exact manifoldTotalMass_regularPolygonDisk_hyperbolic hm ha0

/-- Centered area of any isometric image of a spherical regular $m$-gonal disk. -/
theorem manifoldCenteredMass_image_regularPolygonDisk_spherical
    (g : ModelSpace .spherical 2 ≃ᵢ ModelSpace .spherical 2) {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) (ha : a < 2 * Real.pi / m) :
    manifoldCenteredMass .spherical 2 (g '' regularPolygonDisk .spherical (by decide) m a) 1
      (fun _ _ ↦ zero_le_one) =
      (m : ℝ) * a / 2 * Real.tan (a / 2) / Real.tan (Real.pi / m) := by
  rw [manifoldCenteredMass_image_isometryEquiv]
  exact manifoldCenteredMass_regularPolygonDisk_spherical hm ha0 ha

/-- Centered area of any isometric image of a hyperbolic regular $m$-gonal disk. -/
theorem manifoldCenteredMass_image_regularPolygonDisk_hyperbolic
    (g : ModelSpace .hyperbolic 2 ≃ᵢ ModelSpace .hyperbolic 2) {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) :
    manifoldCenteredMass .hyperbolic 2 (g '' regularPolygonDisk .hyperbolic (by decide) m a) 1
      (fun _ _ ↦ zero_le_one) =
      (m : ℝ) * a / 2 * Real.tanh (a / 2) / Real.tan (Real.pi / m) := by
  rw [manifoldCenteredMass_image_isometryEquiv]
  exact manifoldCenteredMass_regularPolygonDisk_hyperbolic hm ha0

/-- Nonvanishing of `manifoldMassVec` on any isometric image of a spherical regular $m$-gonal disk.
-/
theorem manifoldMassVec_image_regularPolygonDisk_spherical_ne_zero
    (g : ModelSpace .spherical 2 ≃ᵢ ModelSpace .spherical 2) {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) (ha : a < 2 * Real.pi / m) :
    manifoldMassVec .spherical 2 (g '' regularPolygonDisk .spherical (by decide) m a) 1
      (fun _ _ ↦ zero_le_one) ≠ 0 := by
  rw [← MaterialVec.mass_pos_iff, ← manifoldCenteredMass_def,
    manifoldCenteredMass_image_regularPolygonDisk_spherical g hm ha0 ha]
  exact sph_centeredMass_pos hm ha0 ha

/-- Nonvanishing of `manifoldMassVec` on any isometric image of a hyperbolic regular $m$-gonal disk.
-/
theorem manifoldMassVec_image_regularPolygonDisk_hyperbolic_ne_zero
    (g : ModelSpace .hyperbolic 2 ≃ᵢ ModelSpace .hyperbolic 2) {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) :
    manifoldMassVec .hyperbolic 2 (g '' regularPolygonDisk .hyperbolic (by decide) m a) 1
      (fun _ _ ↦ zero_le_one) ≠ 0 := by
  rw [← MaterialVec.mass_pos_iff, ← manifoldCenteredMass_def,
    manifoldCenteredMass_image_regularPolygonDisk_hyperbolic g hm ha0]
  exact hyp_centeredMass_pos hm ha0

/-- Mass center of any isometric image of a spherical regular $m$-gonal disk equals
`g (ModelSpace.basePoint .spherical 2)`. -/
theorem manifoldMassCenter_image_regularPolygonDisk_spherical
    (g : ModelSpace .spherical 2 ≃ᵢ ModelSpace .spherical 2) {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) (ha : a < 2 * Real.pi / m) :
    (manifoldMassVec .spherical 2 (g '' regularPolygonDisk .spherical (by decide) m a) 1
      (fun _ _ ↦ zero_le_one)).toModelSpace
      (manifoldMassVec_image_regularPolygonDisk_spherical_ne_zero g hm ha0 ha) =
      g (ModelSpace.basePoint .spherical 2) :=
  toModelSpace_manifoldMassVec_eq_of_integralVec_pos _ (sph_centeredMass_pos hm ha0 ha)
    (manifoldIntegralVec_image_isometryEquiv_eq_smul g
      (manifoldIntegralVec_regularPolygonDisk_spherical hm ha0 ha)) _

/-- Mass center of any isometric image of a hyperbolic regular $m$-gonal disk equals
`g (ModelSpace.basePoint .hyperbolic 2)`. -/
theorem manifoldMassCenter_image_regularPolygonDisk_hyperbolic
    (g : ModelSpace .hyperbolic 2 ≃ᵢ ModelSpace .hyperbolic 2) {m : ℕ} (hm : 3 ≤ m) {a : ℝ}
    (ha0 : 0 < a) :
    (manifoldMassVec .hyperbolic 2 (g '' regularPolygonDisk .hyperbolic (by decide) m a) 1
      (fun _ _ ↦ zero_le_one)).toModelSpace
      (manifoldMassVec_image_regularPolygonDisk_hyperbolic_ne_zero g hm ha0) =
      g (ModelSpace.basePoint .hyperbolic 2) :=
  toModelSpace_manifoldMassVec_eq_of_integralVec_pos _ (hyp_centeredMass_pos hm ha0)
    (manifoldIntegralVec_image_isometryEquiv_eq_smul g
      (manifoldIntegralVec_regularPolygonDisk_hyperbolic hm ha0)) _

end Papers.arxiv_2412_03080
