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

public import Papers.arxiv_2412_03080.ManifoldMassCenter
public import Papers.arxiv_2412_03080.SpaceFormTrig

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Space-Form Symmetry, Polar Box Integration, and Spherical Surjectivity

Point-transitive intrinsic isometries of $\mathbb{E}^n, \mathbb{S}^n, \mathbb{H}^n$, linear
covariance and radial point-involution reduction of `manifoldIntegralVec`, spherical angular-box
surjectivity and open-box injectivity, null-boundary box area/integration lemmas, and shared
coordinate/mass-center helper lemmas under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.exists_isometryEquiv_basePoint_eq`,
  `Papers.arxiv_2412_03080.manifoldIntegralVec_image_isometryEquiv_eq_smul`,
  `Papers.arxiv_2412_03080.manifoldIntegralVec_eq_integral_cosX_smul_of_pointInvolution`:
  point-transitive isometries, ambient covariance, and radial-symmetry reduction.
* `Papers.arxiv_2412_03080.angularOpenBox`,
  `Papers.arxiv_2412_03080.exists_mem_angularBox_unitSphereParam_eq`,
  `Papers.arxiv_2412_03080.injOn_unitSphereParam_angularOpenBox`,
  `Papers.arxiv_2412_03080.box_measure_and_setIntegral_eq`,
  `Papers.arxiv_2412_03080.exists_mem_angularBox_stdParamModel_eq_of_ne_euclidean`:
  spherical coordinate surjectivity, open-box injectivity, and box area/Bochner pullback lemmas.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Subsections
  4.2.1–4.2.2 (`\label{narea}`, lines 1376–1470).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_03080

open Bornology Filter Function Matrix MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Point-Transitive Isometries, Covariance, and Radial-Symmetry Helpers -/

/-- Image of a closed ball under an `IsometryEquiv`. -/
theorem image_closedBall_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (g : X ≃ᵢ Y) (x : X) (r : ℝ) :
    g '' Metric.closedBall x r = Metric.closedBall (g x) r := by
  ext y; simp only [mem_image, mem_closedBall]
  exact ⟨by rintro ⟨z, hz, rfl⟩; rwa [g.dist_eq],
    fun hy ↦ ⟨g.symm y, by simpa [← g.dist_eq] using hy, g.apply_symm_apply y⟩⟩

/-- Image of a metric sphere under an `IsometryEquiv`. -/
theorem image_sphere_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (g : X ≃ᵢ Y) (x : X) (r : ℝ) :
    g '' Metric.sphere x r = Metric.sphere (g x) r := by
  ext y; simp only [mem_image, mem_sphere]
  exact ⟨by rintro ⟨z, hz, rfl⟩; rwa [g.dist_eq],
    fun hy ↦ ⟨g.symm y, by simpa [← g.dist_eq] using hy, g.apply_symm_apply y⟩⟩

/-- **Point transitivity of intrinsic isometries** sending `ModelSpace.basePoint G n` to `c`. -/
theorem exists_isometryEquiv_basePoint_eq {G : GeometryKind} {n : ℕ} (c : ModelSpace G n) :
    ∃ g : ModelSpace G n ≃ᵢ ModelSpace G n, g (ModelSpace.basePoint G n) = c := by
  cases G
  · refine ⟨(euclideanCoordEquiv n).trans ((IsometryEquiv.vaddConst (euclideanCoordEquiv n c)).trans
      (euclideanCoordEquiv n).symm), ?_⟩
    have h0 : euclideanCoordEquiv n (ModelSpace.basePoint .euclidean n) = 0 := by
      ext i; simp [euclideanCoordEquiv_apply, Fin.castSucc_ne_last i]
    simp only [IsometryEquiv.trans_apply, h0, IsometryEquiv.vaddConst_apply, zero_vadd,
      IsometryEquiv.symm_apply_apply]
  · obtain ⟨e₁, he₁⟩ := SpaceForm.SphereSpace.exists_isometry_to_northPole
      (sphereSpaceEquiv n (ModelSpace.basePoint .spherical n))
    obtain ⟨e₂, he₂⟩ := SpaceForm.SphereSpace.exists_isometry_to_northPole (sphereSpaceEquiv n c)
    refine ⟨(sphereSpaceEquiv n).trans ((SpaceForm.SphereSpace.ofLinearIsometryEquiv e₁).trans
      ((SpaceForm.SphereSpace.ofLinearIsometryEquiv e₂).symm.trans (sphereSpaceEquiv n).symm)), ?_⟩
    simp [IsometryEquiv.trans_apply, he₁, ← he₂]
  · obtain ⟨L, hq, hL, horigin⟩ :=
      SpaceForm.HyperbolicSpace.exists_isometry_to_origin (hyperbolicSpaceEquiv n c)
    refine ⟨(hyperbolicSpaceEquiv n).trans ((SpaceForm.HyperbolicSpace.ofLorentz L hq hL).symm.trans
      (hyperbolicSpaceEquiv n).symm), ?_⟩
    have hb : hyperbolicSpaceEquiv n (ModelSpace.basePoint .hyperbolic n) =
        SpaceForm.HyperbolicSpace.origin := by
      apply SpaceForm.HyperbolicSpace.ext
      apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
      rw [← SpaceForm.HyperbolicSpace.toHyperboloid_def,
        ← SpaceForm.HyperbolicSpace.toHyperboloid_def,
        coe_toHyperboloid_hyperbolicSpaceEquiv_apply,
        SpaceForm.HyperbolicSpace.coe_toHyperboloid_origin]
      refine Prod.ext (by simp) ?_; ext i; simp [Fin.castSucc_ne_last i]
    simp [IsometryEquiv.trans_apply, hb, ← horigin]

/-- Ambient linear covariance of `manifoldIntegralVec` along `g`. -/
theorem manifoldIntegralVec_image_isometryEquiv_eq_smul {G : GeometryKind} {n k : ℕ}
    (g : ModelSpace G n ≃ᵢ ModelSpace G n) {M : Set (ModelSpace G n)}
    {σ : ModelSpace G n → ℝ} {p : ModelSpace G n} {α : ℝ}
    (h : manifoldIntegralVec G k M (fun x ↦ σ (g x)) = α • p.val) :
    manifoldIntegralVec G k (g '' M) σ = α • (g p).val := by
  obtain ⟨e, hep, _⟩ := exists_continuousLinearEquiv_of_isometryEquiv g
  rw [manifoldIntegralVec_def,
    (g.measurePreserving_euclideanHausdorffMeasure k).setIntegral_image_emb
      g.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun y ↦ σ y • y.val) M,
    show (fun x : ModelSpace G n ↦ σ (g x) • (g x).val) = fun x ↦ e (σ (g x) • x.val) from
      funext fun x ↦ by ext i; rw [hep x, map_smul],
    e.integral_comp_comm, ← manifoldIntegralVec_def, h, map_smul, ← hep p]

private lemma add_val_pointInvolution {G : GeometryKind} {n : ℕ} (c q : ModelSpace G n) :
    q.val + (pointInvolution c q).val = (2 * cosX G (dist q c)) • c.val := by
  cases G
  · rw [val_pointInvolution_euclidean, cosX_euclidean, mul_one]; module
  · rw [val_pointInvolution_spherical, cosX_spherical, ModelSpace.cos_dist_spherical]; module
  · rw [val_pointInvolution_hyperbolic, cosX_hyperbolic, ModelSpace.cosh_dist_hyperbolic]; module

/-- **Radial-symmetry reduction** for `manifoldIntegralVec` under `pointInvolution c`. -/
theorem manifoldIntegralVec_eq_integral_cosX_smul_of_pointInvolution {G : GeometryKind} {n k : ℕ}
    {c : ModelSpace G n} {M : Set (ModelSpace G n)}
    (hinv : pointInvolution c '' M = M) (hbdd : IsBounded M) (hfin : μHE[k] M ≠ ⊤) :
    manifoldIntegralVec G k M 1 = (∫ x in M, cosX G (dist x c) ∂μHE[k]) • c.val := by
  have : Fact (μHE[k] M < ⊤) := ⟨lt_top_iff_ne_top.mpr hfin⟩
  have hint_one : IntegrableOn (1 : ModelSpace G n → ℝ) M μHE[k] := integrableOn_const
  have hint_val : IntegrableOn (fun x : ModelSpace G n ↦ x.val) M μHE[k] := by
    simpa using integrableOn_smul_val_of_isBounded hbdd hint_one
  let ι := pointInvolution c
  have hmp := ι.measurePreserving_euclideanHausdorffMeasure k
  have hemb := ι.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hv_eq : (∫ x in M, x.val ∂μHE[k]) = ∫ x in M, (ι x).val ∂μHE[k] := by
    conv_lhs => rw [← hinv]
    exact hmp.setIntegral_image_emb hemb ModelSpace.val M
  have hint_ι : IntegrableOn (fun x : ModelSpace G n ↦ (ι x).val) M μHE[k] :=
    ((hmp.restrict_image_emb hemb M).integrable_comp_emb hemb (g := ModelSpace.val)).mpr
      ((integrableOn_smul_val_of_isBounded (hinv.symm ▸ hbdd) (hinv.symm ▸ hint_one)).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp))
  have h2 : (2 : ℝ) • manifoldIntegralVec G k M 1 =
      ((2 : ℝ) * ∫ x in M, cosX G (dist x c) ∂μHE[k]) • c.val := by
    rw [show manifoldIntegralVec G k M 1 = ∫ x in M, x.val ∂μHE[k] by
        simp [manifoldIntegralVec_def],
      two_smul]
    conv_lhs => rhs; rw [hv_eq]
    rw [← integral_add hint_val hint_ι,
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ add_val_pointInvolution c x),
      integral_smul_const, integral_const_mul]
  exact smul_right_inj (two_ne_zero' ℝ) |>.mp (by simpa [mul_smul] using h2)

/-- Express `manifoldMassVec` as `MaterialVec.ofMassPoint α hα c` from its integral vector. -/
theorem manifoldMassVec_eq_ofMassPoint_of_integralVec {G : GeometryKind} {n k : ℕ}
    {M : Set (ModelSpace G n)} {ρ : ModelSpace G n → ℝ} (hρ : ∀ x ∈ M, 0 ≤ ρ x)
    {c : ModelSpace G n} {α : ℝ} (hα : 0 ≤ α) (h : manifoldIntegralVec G k M ρ = α • c.val) :
    manifoldMassVec G k M ρ hρ = MaterialVec.ofMassPoint α hα c :=
  MaterialVec.ext (by rw [vec_manifoldMassVec, h, MaterialVec.vec_ofMassPoint])

/-- Centered mass of `M` when `manifoldIntegralVec` is a nonnegative multiple `α • c.val`. -/
theorem manifoldCenteredMass_eq_of_integralVec_nonneg {G : GeometryKind} {n k : ℕ}
    {M : Set (ModelSpace G n)} {ρ : ModelSpace G n → ℝ} (hρ : ∀ x ∈ M, 0 ≤ ρ x)
    {c : ModelSpace G n} {α : ℝ} (hα : 0 ≤ α) (h : manifoldIntegralVec G k M ρ = α • c.val) :
    manifoldCenteredMass G k M ρ hρ = α := by
  rw [manifoldCenteredMass_def, manifoldMassVec_eq_ofMassPoint_of_integralVec hρ hα h,
    MaterialVec.mass_ofMassPoint]

/-- Nonvanishing of `manifoldMassVec` when `manifoldIntegralVec` is `α • c.val` with `0 < α`. -/
theorem manifoldMassVec_ne_zero_of_integralVec_pos {G : GeometryKind} {n k : ℕ}
    {M : Set (ModelSpace G n)} {ρ : ModelSpace G n → ℝ} (hρ : ∀ x ∈ M, 0 ≤ ρ x)
    {c : ModelSpace G n} {α : ℝ} (hα : 0 < α) (h : manifoldIntegralVec G k M ρ = α • c.val) :
    manifoldMassVec G k M ρ hρ ≠ 0 := by
  rw [← MaterialVec.mass_pos_iff, ← manifoldCenteredMass_def,
    manifoldCenteredMass_eq_of_integralVec_nonneg hρ hα.le h]; exact hα

/-- Mass center equals `c` when `manifoldIntegralVec` is `α • c.val` with `0 < α`. -/
theorem toModelSpace_manifoldMassVec_eq_of_integralVec_pos {G : GeometryKind} {n k : ℕ}
    {M : Set (ModelSpace G n)} {ρ : ModelSpace G n → ℝ} (hρ : ∀ x ∈ M, 0 ≤ ρ x)
    {c : ModelSpace G n} {α : ℝ} (hα : 0 < α) (h : manifoldIntegralVec G k M ρ = α • c.val)
    (hne : manifoldMassVec G k M ρ hρ ≠ 0) :
    (manifoldMassVec G k M ρ hρ).toModelSpace hne = c :=
  ModelSpace.ext (by rw [MaterialVec.val_toModelSpace,
    manifoldMassVec_eq_ofMassPoint_of_integralVec hρ hα.le h,
    MaterialVec.pointVec_ofMassPoint_of_pos hα])

/-- Spherical centered mass equals `|α|` when `manifoldIntegralVec` is `α • c.val`. -/
theorem manifoldCenteredMass_spherical_eq_abs_of_integralVec {n k : ℕ}
    {M : Set (ModelSpace .spherical n)} {ρ : ModelSpace .spherical n → ℝ}
    (hρ : ∀ x ∈ M, 0 ≤ ρ x) {c : ModelSpace .spherical n} {α : ℝ}
    (h : manifoldIntegralVec .spherical k M ρ = α • c.val) :
    manifoldCenteredMass .spherical k M ρ hρ = |α| := by
  rw [manifoldCenteredMass_def, MaterialVec.mass_spherical, vec_manifoldMassVec, h, norm_smul,
    Real.norm_eq_abs, c.norm_val_spherical, mul_one]

/-- Spherical mass center equals `antipodalIsometry n c` when `α < 0`. -/
theorem toModelSpace_manifoldMassVec_spherical_eq_antipodal_of_neg {n k : ℕ}
    {M : Set (ModelSpace .spherical n)} {ρ : ModelSpace .spherical n → ℝ}
    (hρ : ∀ x ∈ M, 0 ≤ ρ x) {c : ModelSpace .spherical n} {α : ℝ} (hα : α < 0)
    (h : manifoldIntegralVec .spherical k M ρ = α • c.val)
    (hne : manifoldMassVec .spherical k M ρ hρ ≠ 0) :
    (manifoldMassVec .spherical k M ρ hρ).toModelSpace hne = antipodalIsometry n c :=
  toModelSpace_manifoldMassVec_eq_of_integralVec_pos hρ (neg_pos.mpr hα)
    (by rw [h, val_antipodalIsometry, smul_neg, neg_smul, neg_neg]) hne

/-- Invariance of `Metric.closedBall c r` under `pointInvolution c`. -/
theorem pointInvolution_image_closedBall {G : GeometryKind} {n : ℕ}
    (c : ModelSpace G n) (r : ℝ) :
    pointInvolution c '' Metric.closedBall c r = Metric.closedBall c r := by
  rw [image_closedBall_isometryEquiv, pointInvolution_self]

/-- Invariance of `Metric.sphere c r` under `pointInvolution c`. -/
theorem pointInvolution_image_sphere {G : GeometryKind} {n : ℕ}
    (c : ModelSpace G n) (r : ℝ) :
    pointInvolution c '' Metric.sphere c r = Metric.sphere c r := by
  rw [image_sphere_isometryEquiv, pointInvolution_self]

/-- Origin of `EuclideanSpace ℝ (Fin n)` maps to `ModelSpace.basePoint .euclidean n`. -/
theorem euclideanCoordEquiv_symm_zero (n : ℕ) :
    (euclideanCoordEquiv n).symm 0 = ModelSpace.basePoint .euclidean n := by
  apply (euclideanCoordEquiv n).injective; rw [(euclideanCoordEquiv n).apply_symm_apply]
  ext i; simp [euclideanCoordEquiv_apply, Fin.castSucc_ne_last i]

/-- Unit-density `manifoldTotalMass` computed from `μHE[k] M = ENNReal.ofReal C`. -/
theorem manifoldTotalMass_one_of_measure {G : GeometryKind} {n k : ℕ}
    {M : Set (ModelSpace G n)} {C : ℝ} (hC : 0 ≤ C) (hμ : μHE[k] M = ENNReal.ofReal C) :
    manifoldTotalMass G k M 1 = C := by
  rw [manifoldTotalMass_def]; simp [Measure.real_def, hμ, ENNReal.toReal_ofReal hC]

/-! ### 2. Spherical Angular Surjectivity, Open-Box Injectivity, and Polar Box Helpers -/

private lemma volume_pi_Icc_diff_pi_Ioo {k : ℕ} (a b : Fin k → ℝ) :
    volume ((Set.univ.pi fun i ↦ Icc (a i) (b i)) \
      (Set.univ.pi fun i ↦ Ioo (a i) (b i))) = 0 := by
  have hvC : volume (Set.univ.pi fun i ↦ Icc (a i) (b i)) =
      ∏ i : Fin k, ENNReal.ofReal (b i - a i) := by
    rw [volume_pi, Measure.pi_pi]; simp [Real.volume_Icc]
  have hvO : volume (Set.univ.pi fun i ↦ Ioo (a i) (b i)) =
      ∏ i : Fin k, ENNReal.ofReal (b i - a i) := by
    rw [volume_pi, Measure.pi_pi]; simp [Real.volume_Ioo]
  rw [MeasureTheory.measure_sdiff (Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self)
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet
    (hvO ▸ (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top).ne), hvC, hvO, tsub_self]

private lemma injective_fderiv_of_paramVolumeElem_ne_zero {G : GeometryKind} {n k : ℕ}
    {r : (Fin k → ℝ) → ModelSpace G n} {u : Fin k → ℝ}
    (hd : DifferentiableAt ℝ (fun v ↦ (r v).val) u)
    (hpv : paramVolumeElem G (jacobianMatrix (fun v ↦ (r v).val) u) ≠ 0) :
    Injective (fderiv ℝ (fun v ↦ (r v).val) u) := by
  set f := fun v : Fin k → ℝ ↦ (r v).val; have htan := jacobianCol_mem_tangentSpaceAt hd
  have hdet_pos : 0 < (paramGramMatrix G (jacobianMatrix f u)).det :=
    lt_of_le_of_ne (det_paramGramMatrix_nonneg htan) fun h0 ↦
      hpv (by rw [paramVolumeElem_eq_sqrt_det htan, ← h0, Real.sqrt_zero])
  have hli : LinearIndependent ℝ (jacobianCol (jacobianMatrix f u)) := by
    simpa only [← jacobianCol_def] using
      (det_paramGramMatrix_pos_iff_linearIndependent htan).mp hdet_pos
  intro w₁ w₂ hw
  have hsum : ∑ j : Fin k, (w₁ - w₂) j • jacobianCol (jacobianMatrix f u) j = 0 := by
    have h0 : fderiv ℝ f u (w₁ - w₂) = 0 := by rw [map_sub, sub_eq_zero.mpr hw]
    rw [show w₁ - w₂ = ∑ j : Fin k, (w₁ - w₂) j • Pi.single j 1 by
      ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum] at h0
    simpa [map_smul, ← jacobianCol_jacobianMatrix_eq_fderiv_single] using h0
  ext j; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (w₁ - w₂) hsum j)

/-- Open interior $(0, \pi)^{m-1} \times (0, 2\pi)$ of `angularBox m`. -/
def angularOpenBox (m : ℕ) : Set (Fin m → ℝ) :=
  Set.univ.pi fun j ↦ Ioo 0 (angularUpper m j)

/-- Definitional unfolding of `angularOpenBox`. -/
theorem angularOpenBox_def (m : ℕ) :
    angularOpenBox m = Set.univ.pi fun j ↦ Ioo 0 (angularUpper m j) := by rfl

/-- Membership characterization for `angularOpenBox m`. -/
@[simp, grind =] theorem mem_angularOpenBox {m : ℕ} {ψ : Fin m → ℝ} :
    ψ ∈ angularOpenBox m ↔ ∀ j : Fin m, ψ j ∈ Ioo 0 (angularUpper m j) := by
  simp only [angularOpenBox_def, Set.mem_univ_pi]

private lemma angularUpper_succ_zero' (k : ℕ) : angularUpper (k + 2) 0 = Real.pi := by
  rw [angularUpper_def]; exact ite_eq_right_iff.mpr fun h ↦ by simp at h

private lemma angularUpper_succ_succ' {m : ℕ} (j : Fin m) :
    angularUpper (m + 1) j.succ = angularUpper m j := by
  simp only [angularUpper_def, Fin.val_succ]
  by_cases h : j.1 + 1 = m <;> simp [h]

/-- Nonnegativity of `angularUpper m j`. -/
theorem angularUpper_nonneg (m : ℕ) (j : Fin m) : 0 ≤ angularUpper m j := by
  rw [angularUpper_def]; split_ifs <;> positivity

/-- Nonnegativity of the spherical angular Jacobian product on `angularBox m`. -/
theorem prod_sin_angularBox_nonneg {m : ℕ} {ψ : Fin m → ℝ} (hψ : ψ ∈ angularBox m) :
    0 ≤ ∏ j : Fin m, Real.sin (ψ j) ^ (m - 1 - j.1) := by
  refine Finset.prod_nonneg fun j _ ↦ ?_
  by_cases hj : m - 1 - j.1 = 0
  · rw [hj, pow_zero]; exact zero_le_one
  · have hm := mem_angularBox.mp hψ j
    rw [angularUpper_def, ite_eq_right_iff.mpr fun h ↦ by omega] at hm
    exact pow_nonneg (Real.sin_nonneg_of_mem_Icc hm) _

/-- Strict positivity of the spherical angular Jacobian product on `angularOpenBox m`. -/
theorem prod_sin_angularOpenBox_pos {m : ℕ} {ψ : Fin m → ℝ} (hψ : ψ ∈ angularOpenBox m) :
    0 < ∏ j : Fin m, Real.sin (ψ j) ^ (m - 1 - j.1) := by
  refine Finset.prod_pos fun j _ ↦ ?_
  by_cases hj : m - 1 - j.1 = 0
  · rw [hj, pow_zero]; exact zero_lt_one
  · have hm : ψ j ∈ Ioo 0 (angularUpper m j) := mem_angularOpenBox.mp hψ j
    rw [angularUpper_def, ite_eq_right_iff.mpr fun h ↦ by omega] at hm
    exact pow_pos (Real.sin_pos_of_pos_of_lt_pi hm.1 hm.2) _

/-- Surjectivity of `unitSphereParam m` from `angularBox m` onto the unit sphere (`1 ≤ m`). -/
theorem exists_mem_angularBox_unitSphereParam_eq {m : ℕ} (hm : 1 ≤ m)
    {w : Fin (m + 1) → ℝ} (hw : ∑ i : Fin (m + 1), w i ^ 2 = 1) :
    ∃ ψ ∈ angularBox m, unitSphereParam m ψ = w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  induction k with
  | zero =>
      rw [Fin.sum_univ_two] at hw; set α := Real.arccos (w 1)
      have hα : α ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      have hcos_α : Real.cos α = w 1 := Real.cos_arccos (by nlinarith) (by nlinarith)
      have hsin_α : Real.sin α = |w 0| := by
        rw [Real.sin_arccos, show 1 - w 1 ^ 2 = w 0 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
      set θ : ℝ := if 0 ≤ w 0 then α else 2 * Real.pi - α
      refine ⟨fun _ ↦ θ, mem_angularBox_succ_iff.mpr ⟨fun j ↦ Fin.elim0 j, ?_⟩, ?_⟩
      · dsimp [θ]; split_ifs <;> exact ⟨by linarith [hα.1, hα.2], by linarith [hα.1, hα.2]⟩
      · ext i; fin_cases i
        · change unitSphereParam 1 (fun _ ↦ θ) (0 : Fin 1).castSucc = w 0
          simp only [unitSphereParam_succ_castSucc, unitSphereParam_zero, mul_one]; dsimp [θ]
          split_ifs with h0
          · rw [hsin_α, abs_of_nonneg h0]
          · push Not at h0
            rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi, zero_mul, one_mul, zero_sub,
              hsin_α, abs_of_neg h0, neg_neg]
        · change unitSphereParam 1 (fun _ ↦ θ) (Fin.last 1) = w 1
          simp only [unitSphereParam_succ_last]; dsimp [θ]; split_ifs
          · exact hcos_α
          · rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, one_mul, zero_mul, add_zero, hcos_α]
  | succ l ih =>
      rw [Fin.sum_univ_castSucc] at hw
      set s := ∑ i : Fin (l + 2), w i.castSucc ^ 2
      have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      set θ₀ := Real.arccos (w (Fin.last (l + 2)))
      have hθ₀ : θ₀ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      have hcos_θ₀ : Real.cos θ₀ = w (Fin.last (l + 2)) :=
        Real.cos_arccos (by nlinarith) (by nlinarith)
      have hsin_θ₀ : Real.sin θ₀ = Real.sqrt s := by
        rw [Real.sin_arccos, show 1 - w (Fin.last (l + 2)) ^ 2 = s by linarith]
      rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
      · have hw0 : ∀ i : Fin (l + 2), w i.castSucc = 0 := fun i ↦
          sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
            hs0.symm i (Finset.mem_univ i))
        refine ⟨Fin.cons θ₀ 0, mem_angularBox.mpr fun j ↦ Fin.cases
          (by simpa [angularUpper_succ_zero'] using hθ₀)
          (fun _ ↦ by simp [angularUpper_succ_succ', angularUpper_nonneg]) j, ?_⟩
        ext i; exact Fin.lastCases (by simp [hcos_θ₀]) (fun i' ↦ by simp [hsin_θ₀, ← hs0, hw0 i']) i
      · have hsin_pos : 0 < Real.sin θ₀ := hsin_θ₀ ▸ Real.sqrt_pos.mpr hs_pos
        obtain ⟨ψ', hψ'_mem, hψ'_eq⟩ := ih (w := fun i ↦ w i.castSucc / Real.sin θ₀) (by
          simp_rw [div_pow, ← Finset.sum_div]; rw [hsin_θ₀, Real.sq_sqrt hs_pos.le,
            div_self hs_pos.ne'])
        refine ⟨Fin.cons θ₀ ψ', mem_angularBox.mpr fun j ↦ Fin.cases
          (by simpa [angularUpper_succ_zero'] using hθ₀)
          (fun j' ↦ by simpa [angularUpper_succ_succ'] using mem_angularBox.mp hψ'_mem j') j, ?_⟩
        ext i; refine Fin.lastCases (by simp [hcos_θ₀]) (fun i' ↦ ?_) i
        simp only [unitSphereParam_succ_castSucc, Fin.cons_zero, Fin.cons_succ]
        rw [congrFun hψ'_eq i', mul_div_cancel₀ _ hsin_pos.ne']

/-- Injectivity of `unitSphereParam m` on the open angular box `angularOpenBox m` (`1 ≤ m`). -/
theorem injOn_unitSphereParam_angularOpenBox {m : ℕ} (hm : 1 ≤ m) :
    InjOn (unitSphereParam m) (angularOpenBox m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  induction k with
  | zero =>
      intro ψ₁ h₁ ψ₂ h₂ heq
      have hθ₁ : ψ₁ 0 ∈ Ioo 0 (2 * Real.pi) :=
        angularUpper_last 0 ▸ mem_angularOpenBox.mp h₁ (Fin.last 0)
      have hθ₂ : ψ₂ 0 ∈ Ioo 0 (2 * Real.pi) :=
        angularUpper_last 0 ▸ mem_angularOpenBox.mp h₂ (Fin.last 0)
      have hsin : Real.sin (ψ₁ 0) = Real.sin (ψ₂ 0) := by
        simpa only [unitSphereParam_succ_castSucc, unitSphereParam_zero, mul_one] using
          congrFun heq (0 : Fin 1).castSucc
      have hcos : Real.cos (ψ₁ 0) = Real.cos (ψ₂ 0) := by
        simpa only [unitSphereParam_succ_last] using congrFun heq (Fin.last 1)
      have hle_pi : ∀ t ∈ Ioo 0 (2 * Real.pi), 0 ≤ Real.sin t → t ≤ Real.pi := fun t ht hst ↦ by
        by_contra hgt; push Not at hgt
        have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < t - Real.pi)
          (by linarith [ht.2])
        rw [Real.sin_sub_pi] at hpos; linarith
      have h0 : ψ₁ 0 = ψ₂ 0 := by
        by_cases hs : 0 ≤ Real.sin (ψ₁ 0)
        · exact Real.injOn_cos ⟨hθ₁.1.le, hle_pi _ hθ₁ hs⟩ ⟨hθ₂.1.le, hle_pi _ hθ₂ (hsin ▸ hs)⟩ hcos
        · push Not at hs
          have hgt₁ : Real.pi < ψ₁ 0 := by
            by_contra hle; push Not at hle; linarith [Real.sin_nonneg_of_mem_Icc ⟨hθ₁.1.le, hle⟩]
          have hgt₂ : Real.pi < ψ₂ 0 := by
            by_contra hle; push Not at hle; linarith [Real.sin_nonneg_of_mem_Icc ⟨hθ₂.1.le, hle⟩]
          have hc_sub : ∀ t : ℝ, Real.cos (2 * Real.pi - t) = Real.cos t := fun t ↦ by
            rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, one_mul, zero_mul, add_zero]
          have heq_sub := Real.injOn_cos (x₁ := 2 * Real.pi - ψ₁ 0) (x₂ := 2 * Real.pi - ψ₂ 0)
            ⟨by linarith [hθ₁.2], by linarith⟩ ⟨by linarith [hθ₂.2], by linarith⟩
            (by rw [hc_sub, hc_sub, hcos])
          linarith
      ext j; fin_cases j; exact h0
  | succ l ih =>
      intro ψ₁ h₁ ψ₂ h₂ heq
      have h₁0 : ψ₁ 0 ∈ Ioo 0 Real.pi := by
        simpa only [angularUpper_succ_zero'] using mem_angularOpenBox.mp h₁ 0
      have h₂0 : ψ₂ 0 ∈ Ioo 0 Real.pi := by
        simpa only [angularUpper_succ_zero'] using mem_angularOpenBox.mp h₂ 0
      have h0 : ψ₁ 0 = ψ₂ 0 := Real.injOn_cos ⟨h₁0.1.le, h₁0.2.le⟩ ⟨h₂0.1.le, h₂0.2.le⟩
        (by simpa only [unitSphereParam_succ_last] using congrFun heq (Fin.last (l + 2)))
      have htail := ih
        (mem_angularOpenBox.mpr fun j ↦ by
          simpa only [angularUpper_succ_succ'] using mem_angularOpenBox.mp h₁ j.succ)
        (mem_angularOpenBox.mpr fun j ↦ by
          simpa only [angularUpper_succ_succ'] using mem_angularOpenBox.mp h₂ j.succ) <|
        funext fun i ↦ mul_left_cancel₀ (Real.sin_pos_of_pos_of_lt_pi h₁0.1 h₁0.2).ne' (by
          have hi := congrFun heq i.castSucc
          simp only [unitSphereParam_succ_castSucc] at hi; rwa [← h0] at hi)
      ext j; exact Fin.cases h0 (fun j' ↦ congrFun htail j') j

/-- Hausdorff measure and Bochner pullback on a closed coordinate box whose open interior is
regular and injective. -/
theorem box_measure_and_setIntegral_eq (G : GeometryKind) {n k : ℕ}
    (a b : Fin k → ℝ) {r : (Fin k → ℝ) → ModelSpace G n}
    (hcd : ContDiff ℝ ⊤ (fun v ↦ (r v).val))
    (hpv : ∀ u ∈ Set.univ.pi (fun i ↦ Ioo (a i) (b i)),
      paramVolumeElem G (jacobianMatrix (fun v ↦ (r v).val) u) ≠ 0)
    (hinj : InjOn r (Set.univ.pi fun i ↦ Ioo (a i) (b i))) :
    let D := Set.univ.pi fun i ↦ Icc (a i) (b i)
    μHE[k] (r '' D) =
        (∫⁻ u in D, ENNReal.ofReal (paramVolumeElem G (jacobianMatrix (fun v ↦ (r v).val) u))) ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ModelSpace G n → E),
        (∫ x in r '' D, g x ∂μHE[k]) =
          ∫ u in D, paramVolumeElem G (jacobianMatrix (fun v ↦ (r v).val) u) • g (r u) := by
  dsimp only; set D := Set.univ.pi fun i ↦ Icc (a i) (b i)
  set Z := D \ Set.univ.pi fun i ↦ Ioo (a i) (b i)
  have hD_meas : MeasurableSet D := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hZ_meas : MeasurableSet Z := hD_meas.diff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
  have hZ_vol : volume (D ∩ Z) = 0 :=
    (inter_eq_right.mpr sdiff_subset).symm ▸ volume_pi_Icc_diff_pi_Ioo a b
  have hZ_img : μHE[k] (r '' (D ∩ Z)) = 0 :=
    euclideanHausdorffMeasure_image_modelSpace_eq_zero_of_contDiff (hcd.of_le le_top) hZ_vol
  have hDO : D \ Z = Set.univ.pi fun i ↦ Ioo (a i) (b i) :=
    sdiff_sdiff_right_self.trans (inter_eq_right.mpr (Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self))
  have hd : ∀ u ∈ D \ Z, DifferentiableAt ℝ (fun v ↦ (r v).val) u :=
    fun u _ ↦ hcd.differentiable (by simp) u
  have hinj_d : ∀ u ∈ D \ Z, Injective (fderiv ℝ (fun v ↦ (r v).val) u) :=
    fun u hu ↦ injective_fderiv_of_paramVolumeElem_ne_zero (hd u hu) (hpv u (hDO ▸ hu))
  exact ⟨euclideanHausdorffMeasure_image_modelSpace_eq_of_null G hD_meas hZ_meas hd hinj_d
      (hDO.symm ▸ hinj) hZ_vol hZ_img,
    fun g ↦ setIntegral_image_modelSpace_eq_of_null G hD_meas hZ_meas hd hinj_d (hDO.symm ▸ hinj)
      hZ_vol hZ_img g⟩

/-- Finite Lebesgue measure of a closed coordinate box in `Fin k → ℝ`. -/
theorem volume_pi_Icc_lt_top {k : ℕ} (a b : Fin k → ℝ) :
    volume (Set.univ.pi fun i ↦ Icc (a i) (b i)) < ⊤ := by
  rw [volume_pi, Measure.pi_pi]
  exact ENNReal.prod_lt_top fun _ _ ↦ by simp [Real.volume_Icc]

/-- Finiteness of `∫⁻ x in D, ENNReal.ofReal (f x)` when `f ≤ C` on a finite-measure set `D`. -/
theorem setLIntegral_ofReal_ne_top_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {D : Set α} (hD : MeasurableSet D) (hμD : μ D < ⊤) {f : α → ℝ} {C : ℝ}
    (hf : ∀ x ∈ D, f x ≤ C) : (∫⁻ x in D, ENNReal.ofReal (f x) ∂μ) ≠ ⊤ := by
  have hle : (∫⁻ x in D, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C * μ D :=
    (setLIntegral_mono' hD fun x hx ↦ ENNReal.ofReal_le_ofReal (hf x hx)).trans_eq
      (by rw [setLIntegral_const])
  exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμD)).ne

/-- Spatial coordinates of `stdParam G (m + 1) φ` for non-Euclidean `G`. -/
theorem stdParam_ne_euclidean_castSucc {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    (φ : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    stdParam G (m + 1) φ i.castSucc =
      sinX G (φ 0) * unitSphereParam m (fun j ↦ φ j.succ) i := by
  cases G <;> first | exact False.elim (hG rfl) | simp [stdParam_def]

/-- Last coordinate of `stdParam G (m + 1) φ` equals `cosX G (φ 0)` for non-Euclidean `G`. -/
theorem stdParam_ne_euclidean_last {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    (φ : Fin (m + 1) → ℝ) : stdParam G (m + 1) φ (Fin.last (m + 1)) = cosX G (φ 0) := by
  cases G <;> first | exact False.elim (hG rfl) | simp [stdParam_def]

/-- For non-Euclidean `G`, `cosX G (dist q (basePoint G n))` equals `q.val (Fin.last n)`. -/
theorem cosX_dist_basePoint_eq_last {G : GeometryKind} (hG : G ≠ .euclidean) {n : ℕ}
    (q : ModelSpace G n) :
    cosX G (dist q (ModelSpace.basePoint G n)) = q.val (Fin.last n) := by
  have hc := ModelSpace.cosX_dist_of_ne_euclidean hG q (ModelSpace.basePoint G n)
  rw [ambientBilin_apply, Finset.sum_eq_zero fun i _ ↦ by simp [Fin.castSucc_ne_last i],
    zero_add] at hc
  simpa [← mul_assoc] using hc

/-- Cosine of distance from `stdParamModel G (m + 1) φ` to `basePoint` is `cosX G (φ 0)`. -/
theorem cosX_dist_stdParamModel_basePoint {G : GeometryKind} (hG : G ≠ .euclidean)
    {m : ℕ} (φ : Fin (m + 1) → ℝ) :
    cosX G (dist (stdParamModel G (m + 1) φ) (ModelSpace.basePoint G (m + 1))) =
      cosX G (φ 0) := by
  rw [cosX_dist_basePoint_eq_last hG, val_stdParamModel, stdParam_ne_euclidean_last hG]

/-- Distance from `stdParamModel G (m + 1) φ` to `basePoint` equals `φ 0` on the radial box. -/
theorem dist_stdParamModel_basePoint_of_ne_euclidean {G : GeometryKind}
    (hG : G ≠ .euclidean) {m : ℕ} {φ : Fin (m + 1) → ℝ}
    (hφ : (G = .spherical ∧ φ 0 ∈ Icc 0 Real.pi) ∨ (G = .hyperbolic ∧ 0 ≤ φ 0)) :
    dist (stdParamModel G (m + 1) φ) (ModelSpace.basePoint G (m + 1)) = φ 0 := by
  have hcos := cosX_dist_stdParamModel_basePoint hG φ
  rcases hφ with ⟨rfl, hI⟩ | ⟨rfl, h0⟩
  · exact Real.injOn_cos (ModelSpace.dist_spherical_mem_Icc _ _) hI (by simpa using hcos)
  · simp only [cosX_hyperbolic] at hcos
    rw [← Real.arcosh_cosh dist_nonneg, hcos, Real.arcosh_cosh h0]

/-- Evenness of `cosX G`: `cosX G |x| = cosX G x`. -/
theorem cosX_abs (G : GeometryKind) (x : ℝ) : cosX G |x| = cosX G x := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> [rw [h]; rw [h, cosX_neg]]

/-- One-dimensional non-Euclidean distance from `stdParamModel G 1 φ` to `basePoint` is `|φ 0|`. -/
theorem dist_stdParamModel_one_basePoint {G : GeometryKind} (hG : G ≠ .euclidean)
    {φ : Fin 1 → ℝ} (hφ : (G = .spherical ∧ |φ 0| ≤ Real.pi) ∨ (G = .hyperbolic ∧ True)) :
    dist (stdParamModel G 1 φ) (ModelSpace.basePoint G 1) = |φ 0| := by
  have hcos := (cosX_dist_stdParamModel_basePoint (m := 0) hG φ).trans (cosX_abs G (φ 0)).symm
  rcases hφ with ⟨rfl, hle⟩ | ⟨rfl, _⟩
  · exact Real.injOn_cos (ModelSpace.dist_spherical_mem_Icc _ _) ⟨abs_nonneg _, hle⟩
      (by simpa using hcos)
  · simp only [cosX_hyperbolic] at hcos
    rw [← Real.arcosh_cosh dist_nonneg, hcos, Real.arcosh_cosh (abs_nonneg _)]

/-- Nonnegativity of `sinX G (dist p q)` for non-Euclidean `G`. -/
theorem sinX_dist_nonneg {G : GeometryKind} (hG : G ≠ .euclidean) {n : ℕ}
    (p q : ModelSpace G n) : 0 ≤ sinX G (dist p q) := by
  cases G
  · exact False.elim (hG rfl)
  · rw [sinX_spherical]; exact Real.sin_nonneg_of_mem_Icc (ModelSpace.dist_spherical_mem_Icc p q)
  · rw [sinX_hyperbolic]; exact Real.sinh_nonneg_iff.mpr dist_nonneg

/-- Spatial sum-of-squares identity `∑ i, q_i^2 = sinX G d ^ 2` when `cosX G d = q_last`. -/
theorem pyth_nonEuclidean_coord_sq {G : GeometryKind} (hG : G ≠ .euclidean) {n : ℕ}
    (q : ModelSpace G n) {d : ℝ} (hcos : cosX G d = q.val (Fin.last n)) :
    ∑ i : Fin n, q.val i.castSucc ^ 2 = sinX G d ^ 2 := by
  have hprop := q.ambientBilin_val_self_of_ne_euclidean hG
  rw [ambientBilin_apply, ← hcos, show (∑ i : Fin n, q.val i.castSucc * q.val i.castSucc) =
    ∑ i : Fin n, q.val i.castSucc ^ 2 from Finset.sum_congr rfl fun _ _ ↦ (sq _).symm] at hprop
  have hpyth := cosX_sq_add_deltaSign_mul_sinX_sq hG d
  cases G
  · exact False.elim (hG rfl)
  · simp only [deltaSign_spherical] at hprop hpyth; linarith
  · simp only [deltaSign_hyperbolic] at hprop hpyth; linarith

/-- One-dimensional non-Euclidean coordinate surjectivity with signed parameter `t`. -/
theorem exists_abs_eq_dist_stdParamModel_one_eq {G : GeometryKind} (hG : G ≠ .euclidean)
    (q : ModelSpace G 1) :
    ∃ t : ℝ, |t| = dist q (ModelSpace.basePoint G 1) ∧ stdParamModel G 1 (fun _ ↦ t) = q := by
  set p₀ := ModelSpace.basePoint G 1; set d := dist q p₀
  have hcos_d : cosX G d = q.val (Fin.last 1) := cosX_dist_basePoint_eq_last hG q
  have hsq : q.val (0 : Fin 1).castSucc ^ 2 = sinX G d ^ 2 := by
    simpa [Fin.sum_univ_one] using pyth_nonEuclidean_coord_sq hG q hcos_d
  set q0 := q.val (0 : Fin 1).castSucc; set t : ℝ := if 0 ≤ q0 then d else -d
  have habs : |q0| = sinX G d := by
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (sinX_dist_nonneg hG q p₀)] at h1
  have hsin_t : sinX G t = q0 := by
    dsimp [t]; split_ifs with hq0
    · exact (abs_of_nonneg hq0 ▸ habs).symm
    · push Not at hq0; rw [sinX_neg, ← habs, abs_of_neg hq0, neg_neg]
  have hcos_t : cosX G t = q.val (Fin.last 1) := by dsimp [t]; split_ifs <;> simp [hcos_d]
  refine ⟨t, ?_, ModelSpace.ext ?_⟩
  · dsimp [t]; split_ifs
    · exact abs_of_nonneg dist_nonneg
    · rw [abs_neg, abs_of_nonneg dist_nonneg]
  · ext i; refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · rw [val_stdParamModel, stdParam_ne_euclidean_last (m := 0) hG, hcos_t]
    · rw [Subsingleton.elim a 0, val_stdParamModel, stdParam_ne_euclidean_castSucc (m := 0) hG]
      simp [unitSphereParam_zero, hsin_t, q0]

/-- Upper bound `∏ i ∈ s, sin (g i) ^ e i ≤ 1`. -/
theorem prod_sin_pow_le_one {ι : Type*} (s : Finset ι) (g : ι → ℝ) (e : ι → ℕ) :
    ∏ i ∈ s, Real.sin (g i) ^ e i ≤ 1 :=
  (le_abs_self _).trans <| Finset.prod_induction _ (fun x ↦ |x| ≤ 1)
    (fun _ _ ha hb ↦ by
      rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
    (by simp) fun _ _ ↦ by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)

/-- Surjectivity of `stdParamModel G (m + 1)` with fixed radius `dist q basePoint` and angle
`ψ ∈ angularBox m`. -/
theorem exists_mem_angularBox_stdParamModel_eq_of_ne_euclidean {G : GeometryKind}
    (hG : G ≠ .euclidean) {m : ℕ} (hm : 1 ≤ m) (q : ModelSpace G (m + 1)) :
    ∃ ψ ∈ angularBox m,
      stdParamModel G (m + 1) (Fin.cons (dist q (ModelSpace.basePoint G (m + 1))) ψ) = q := by
  set p₀ := ModelSpace.basePoint G (m + 1); set d := dist q p₀
  have hcos_d : cosX G d = q.val (Fin.last (m + 1)) := cosX_dist_basePoint_eq_last hG q
  have hsq : ∑ i : Fin (m + 1), q.val i.castSucc ^ 2 = sinX G d ^ 2 :=
    pyth_nonEuclidean_coord_sq hG q hcos_d
  rcases eq_or_lt_of_le (sinX_dist_nonneg hG q p₀) with hsin0 | hsin_pos
  · have hq_zero : ∀ i : Fin (m + 1), q.val i.castSucc = 0 := fun i ↦ by
      rw [← hsin0, zero_pow two_ne_zero] at hsq
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq i
        (Finset.mem_univ i))
    refine ⟨0, mem_angularBox.mpr fun j ↦ ⟨le_rfl, angularUpper_nonneg m j⟩, ModelSpace.ext ?_⟩
    ext i; refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · rw [val_stdParamModel, stdParam_ne_euclidean_last hG]; simpa using hcos_d
    · rw [val_stdParamModel, stdParam_ne_euclidean_castSucc hG]
      simp only [Fin.cons_zero]
      rw [hq_zero a, ← hsin0, zero_mul]
  · obtain ⟨ψ, hψ_mem, hψ_eq⟩ := exists_mem_angularBox_unitSphereParam_eq hm
      (w := fun i ↦ q.val i.castSucc / sinX G d) (by
        simp_rw [div_pow, ← Finset.sum_div]; rw [hsq, div_self (pow_ne_zero 2 hsin_pos.ne')])
    refine ⟨ψ, hψ_mem, ModelSpace.ext ?_⟩
    ext i; refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · rw [val_stdParamModel, stdParam_ne_euclidean_last hG]; simpa using hcos_d
    · rw [val_stdParamModel, stdParam_ne_euclidean_castSucc hG]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [congrFun hψ_eq a, mul_div_cancel₀ _ hsin_pos.ne']

end Papers.arxiv_2412_03080
