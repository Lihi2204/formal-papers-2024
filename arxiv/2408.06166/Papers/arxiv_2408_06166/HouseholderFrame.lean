module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov,
   "Detecting adversarial attacks on random samples", arXiv:2408.06166 (v2),
   https://arxiv.org/abs/2408.06166. Original paper copyright (c) 2024 Gleb Smirnov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Householder Frames and Orthogonal Sphere-Measure Invariance

This module develops the Householder frame, hyperplane embedding, spherical-cap parameterization,
and orthogonal uniqueness machinery for `TauCeti.Probability.uniformSphereMeasure` used in the
stationary sphere-intersection coupling of Gleb Smirnov, *Detecting adversarial attacks on random
samples* (`arXiv:2408.06166v2`).

Specifically, in dimension `2 ≤ n`:
* We prove that any probability measure on the unit sphere in `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`)
  invariant under all linear isometries coincides with
  `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))` by averaging over the
  normalized Haar measure on the orthogonal group.
* Using the canonical first basis vector `sphereBaseVec`, the isometric hyperplane embedding
  `embedPerp : EuclideanSpace ℝ (Fin (n - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)`, and the
  Householder reflection `householderEquiv` exchanging `sphereBaseVec` with any unit vector `u`, we
  parameterize spherical caps `(u, w) ↦ householderEquiv hn u (α • e₀ + β • embedPerp hn w)` via
  `capMap` whenever `α ^ 2 + β ^ 2 = 1`.
* Combining equivariance under orthogonal transformations fixing `u` with skew-product invariance
  and uniqueness under linear isometries, we show that pushing `uniformSphereMeasure` on
  `S^{n-1} × S^{n-2}` forward along `capMap` recovers `uniformSphereMeasure` on `S^{n-1}`.

## Main declarations

* `Papers.«arxiv-2408.06166».nontrivial_euclideanSpace_of_pos`: nontriviality of
  `EuclideanSpace ℝ (Fin m)` for `1 ≤ m`.
* `Papers.«arxiv-2408.06166».measurable_vecAdd`, `Papers.«arxiv-2408.06166».measurable_vecSub`,
  `Papers.«arxiv-2408.06166».measurable_vecNeg`, `Papers.«arxiv-2408.06166».measurable_realSMul`,
  and `Papers.«arxiv-2408.06166».measurable_toSphere`: Borel measurability helpers for vector
  operations and subtype maps into spheres.
* `Papers.«arxiv-2408.06166».uniformSphereMeasure_eq_of_isometry_invariant`: uniqueness of the
  isometry-invariant probability measure on the unit sphere in `EuclideanSpace ℝ (Fin n)`.
* `Papers.«arxiv-2408.06166».sphereBaseVec` (`sphereBaseVec_def`, `norm_sphereBaseVec`) and
  `Papers.«arxiv-2408.06166».sphereBasePoint`: canonical first unit basis vector and base point
  on the unit sphere in `EuclideanSpace ℝ (Fin n)` for `2 ≤ n`.
* `Papers.«arxiv-2408.06166».embedPerp` (`embedPerp_apply`, `measurable_embedPerp_comp`,
  `inner_sphereBaseVec_embedPerp`): isometric embedding of `EuclideanSpace ℝ (Fin (n - 1))` into
  the orthogonal complement of `sphereBaseVec`.
* `Papers.«arxiv-2408.06166».householderEquiv` (`householderEquiv_def`,
  `householderEquiv_involutive`, `householderEquiv_sphereBaseVec`,
  `householderEquiv_self_of_norm_eq_one`, `measurable_householderEquiv_comp`,
  `measurable_householderEquiv_uncurry`, `norm_smul_sphereBaseVec_add_embedPerp_sq`): Householder
  reflection exchanging `sphereBaseVec` and any unit vector, measurability, and orthogonal
  norm-squared identity.
* `Papers.«arxiv-2408.06166».capVec` (`capVec_def`), `Papers.«arxiv-2408.06166».capMap`
  (`capMap_coe`, `measurable_capMap`, `map_capMap_prod_uniformSphereMeasure`),
  `Papers.«arxiv-2408.06166».capCos` (`capCos_def`), `Papers.«arxiv-2408.06166».capSin`
  (`capSin_def`), and `Papers.«arxiv-2408.06166».capCos_sq_add_capSin_sq`: spherical-cap
  parameterization, sphere-measure invariance under `capMap`, and radial-angle trigonometric
  coefficients for the sphere-intersection coupling.

## Source correspondence

Corresponds to the geometric sphere-intersection construction and directional uniformity proof in
Section 2 (`\label{ell2}`, lines 357–361) of `arXiv:2408.06166v2`.
-/

public section

namespace Papers.arxiv_2408_06166

open MeasureTheory Metric Set Topology
open ProbabilityTheory
open scoped ENNReal NNReal Pointwise ProbabilityTheory RealInnerProductSpace

/-! ### Pointwise Measurability Helpers & Orthogonal Sphere Uniqueness -/

section Helpers

/-- `EuclideanSpace ℝ (Fin m)` is nontrivial whenever `1 ≤ m`. -/
theorem nontrivial_euclideanSpace_of_pos {m : ℕ} (hm : 1 ≤ m) :
    Nontrivial (EuclideanSpace ℝ (Fin m)) :=
  ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, fun h0 ↦ by
    have h1 : ‖(EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin m))‖ = 1 := by
      simp
    simp [h0] at h1⟩⟩

/-- Pointwise sum of measurable maps into a separable seminormed Borel group is measurable. -/
theorem measurable_vecAdd {α V : Type*} [MeasurableSpace α] [SeminormedAddCommGroup V]
    [TopologicalSpace.SeparableSpace V] [MeasurableSpace V] [BorelSpace V]
    {f g : α → V} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ f a + g a) := by
  exact continuous_add.measurable.comp (hf.prodMk hg)

/-- Pointwise difference of measurable maps into a separable seminormed Borel group is
measurable. -/
theorem measurable_vecSub {α V : Type*} [MeasurableSpace α] [SeminormedAddCommGroup V]
    [TopologicalSpace.SeparableSpace V] [MeasurableSpace V] [BorelSpace V]
    {f g : α → V} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ f a - g a) := by
  exact continuous_sub.measurable.comp (hf.prodMk hg)

/-- Pointwise negation of a measurable map into a seminormed Borel group is measurable. -/
theorem measurable_vecNeg {α V : Type*} [MeasurableSpace α] [SeminormedAddCommGroup V]
    [MeasurableSpace V] [BorelSpace V] {f : α → V} (hf : Measurable f) :
    Measurable (fun a ↦ -f a) := by
  exact continuous_neg.measurable.comp hf

/-- Pointwise real scalar multiplication of measurable maps into a separable seminormed Borel
space is measurable. -/
theorem measurable_realSMul {α V : Type*} [MeasurableSpace α] [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [TopologicalSpace.SeparableSpace V] [MeasurableSpace V] [BorelSpace V]
    {c : α → ℝ} {f : α → V} (hc : Measurable c) (hf : Measurable f) :
    Measurable (fun a ↦ c a • f a) := by
  exact continuous_smul.measurable.comp (hc.prodMk hf)

/-- A map into a unit sphere is measurable whenever its coercion into the ambient normed space is
measurable. -/
theorem measurable_toSphere {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [MeasurableSpace V] [BorelSpace V] {f : α → sphere (0 : V) 1}
    (hf : Measurable (fun a ↦ (f a : V))) : Measurable f := by
  exact (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurable_comp_iff.mp hf

/-- Any probability measure on the unit sphere in `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) that is
invariant under all linear isometries equals `TauCeti.Probability.uniformSphereMeasure`. -/
theorem uniformSphereMeasure_eq_of_isometry_invariant {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsProbabilityMeasure μ]
    (hμ : ∀ Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      μ.map (Subtype.map Q fun x hx ↦ by simpa using hx) = μ) :
    μ = TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let G := Matrix.orthogonalGroup (Fin (m + 1)) ℝ
  let ν : Measure G := TauCeti.orthogonalGroupMeasure (m + 1)
  have hR : ν.IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure ν
  have hvol_pos : 0 < TauCeti.orthogonalGroupVolume (m + 1) :=
    TauCeti.orthogonalGroupVolume_pos (m + 1)
  rw [TauCeti.orthogonalGroupVolume_def, measureReal_def] at hvol_pos
  have hν0 : ν univ ≠ 0 := fun h0 ↦ by
    change (ν univ).toReal > 0 at hvol_pos; rw [h0, ENNReal.toReal_zero] at hvol_pos
    exact lt_irrefl 0 hvol_pos
  have hν_top : ν univ ≠ ∞ := measure_ne_top ν univ
  let P : Measure G := (ν univ)⁻¹ • ν
  have hP_prob : IsProbabilityMeasure P := ⟨by
    dsimp only [P]; rw [_root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hν0 hν_top]⟩
  let act : G → sphere (0 : E) 1 → sphere (0 : E) 1 :=
    fun g ↦ Subtype.map (Matrix.UnitaryGroup.toLinearIsometryEquiv g) fun x hx ↦ by
      rwa [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, ← mem_sphere_zero_iff_norm]
  have hact_cont : Continuous (fun p : G × sphere (0 : E) 1 ↦ act p.1 p.2) :=
    Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere.congr fun p ↦
      Subtype.ext (by rw [LinearIsometryEquiv.coe_smul_unitSphere, Subtype.map_coe])
  have hact_meas_g : ∀ g : G, Measurable (act g) :=
    fun g ↦ (Matrix.UnitaryGroup.toLinearIsometryEquiv g).continuous.measurable.subtype_map _
  have hact_meas_z : ∀ z : sphere (0 : E) 1, Measurable (fun g : G ↦ act g z) :=
    fun z ↦ (hact_cont.comp (continuous_id.prodMk continuous_const)).measurable
  have hcol_meas : Measurable (TauCeti.orthogonalGroupLastColumn m) :=
    (TauCeti.continuous_orthogonalGroupLastColumn m).measurable
  have hP_col : P.map (TauCeti.orthogonalGroupLastColumn m) =
      TauCeti.Probability.uniformSphereMeasure E := by
    have huniv_map : (P.map (TauCeti.orthogonalGroupLastColumn m)) univ = 1 := by
      rw [Measure.map_apply hcol_meas MeasurableSet.univ, preimage_univ, measure_univ]
    have hsmul : P.map (TauCeti.orthogonalGroupLastColumn m) =
        ((ν univ)⁻¹ * TauCeti.orthogonalGroupMeasure m univ) • (volume : Measure E).toSphere := by
      dsimp only [P]
      rw [Measure.map_smul, TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure, smul_smul]
      exact hcol_meas.aemeasurable
    have huniv : ((ν univ)⁻¹ * TauCeti.orthogonalGroupMeasure m univ) *
        (volume : Measure E).toSphere univ = 1 := by
      rwa [hsmul, _root_.smul_apply, smul_eq_mul] at huniv_map
    have hsph0 : (volume : Measure E).toSphere univ ≠ 0 := fun h0 ↦ by simp [h0] at huniv
    have hsph_top : (volume : Measure E).toSphere univ ≠ ∞ := measure_ne_top _ _
    have hscalar : (ν univ)⁻¹ * TauCeti.orthogonalGroupMeasure m univ =
        ((volume : Measure E).toSphere univ)⁻¹ := by
      calc (ν univ)⁻¹ * TauCeti.orthogonalGroupMeasure m univ
        _ = (((ν univ)⁻¹ * TauCeti.orthogonalGroupMeasure m univ) *
              (volume : Measure E).toSphere univ) * ((volume : Measure E).toSphere univ)⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hsph0 hsph_top, mul_one]
        _ = ((volume : Measure E).toSphere univ)⁻¹ := by rw [huniv, one_mul]
    rw [hsmul, hscalar, TauCeti.Probability.uniformSphereMeasure_def]
  have horbit : ∀ z : sphere (0 : E) 1,
      P.map (fun g : G ↦ act g z) = TauCeti.Probability.uniformSphereMeasure E := fun z ↦ by
    obtain ⟨h, rfl⟩ := TauCeti.orthogonalGroupLastColumn_surjective m z
    have hcomp : (fun g : G ↦ act g (TauCeti.orthogonalGroupLastColumn m h)) =
        TauCeti.orthogonalGroupLastColumn m ∘ (· * h) := by
      ext g : 1; apply Subtype.ext
      rw [Function.comp_apply, Subtype.map_coe, TauCeti.coe_orthogonalGroupLastColumn,
        TauCeti.coe_orthogonalGroupLastColumn, Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]
    have hright : P.map (· * h) = P := by
      dsimp only [P]; rw [Measure.map_smul, map_mul_right_eq_self ν h]
      exact (measurable_mul_const h).aemeasurable
    rw [hcomp, ← Measure.map_map hcol_meas (measurable_mul_const h), hright, hP_col]
  ext s hs
  calc μ s
    _ = ∫⁻ _ : G, μ s ∂P := by simp
    _ = ∫⁻ g : G, (μ.map (act g)) s ∂P :=
        lintegral_congr fun g ↦ by rw [hμ (Matrix.UnitaryGroup.toLinearIsometryEquiv g)]
    _ = ∫⁻ g : G, ∫⁻ z : sphere (0 : E) 1, s.indicator 1 (act g z) ∂μ ∂P := by
        refine lintegral_congr fun g ↦ ?_
        rw [Measure.map_apply (hact_meas_g g) hs, ← lintegral_indicator_one (hact_meas_g g hs)]
        rfl
    _ = ∫⁻ z : sphere (0 : E) 1, ∫⁻ g : G, s.indicator 1 (act g z) ∂P ∂μ :=
        lintegral_lintegral_swap
          ((measurable_one.indicator hs).comp hact_cont.measurable).aemeasurable
    _ = ∫⁻ z : sphere (0 : E) 1, (P.map (fun g : G ↦ act g z)) s ∂μ := by
        refine lintegral_congr fun z ↦ ?_
        rw [Measure.map_apply (hact_meas_z z) hs, ← lintegral_indicator_one (hact_meas_z z hs)]
        rfl
    _ = ∫⁻ _ : sphere (0 : E) 1, TauCeti.Probability.uniformSphereMeasure E s ∂μ := by
        simp_rw [horbit]
    _ = TauCeti.Probability.uniformSphereMeasure E s := by simp

end Helpers

/-! ### Householder Frames & Spherical-Cap Invariance -/

section HouseholderFrame

/-- The first standard unit basis vector `e₀` in `EuclideanSpace ℝ (Fin n)` for `2 ≤ n`. -/
noncomputable def sphereBaseVec {n : ℕ} (hn : 2 ≤ n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single ⟨0, by omega⟩ 1

/-- Unfolding identity for `sphereBaseVec`. -/
theorem sphereBaseVec_def {n : ℕ} (hn : 2 ≤ n) :
    sphereBaseVec hn = EuclideanSpace.single ⟨0, by omega⟩ 1 := by rfl

/-- The canonical first basis vector `sphereBaseVec hn` has Euclidean norm `1`. -/
@[simp, grind =]
theorem norm_sphereBaseVec {n : ℕ} (hn : 2 ≤ n) : ‖sphereBaseVec hn‖ = 1 := by
  simp [sphereBaseVec_def]

/-- The canonical first basis vector viewed as a point on the unit sphere in
`EuclideanSpace ℝ (Fin n)` for `2 ≤ n`. -/
noncomputable def sphereBasePoint {n : ℕ} (hn : 2 ≤ n) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨sphereBaseVec hn, by simp⟩

/-- Isometric embedding of `EuclideanSpace ℝ (Fin (n - 1))` into the orthogonal complement of
`sphereBaseVec` in `EuclideanSpace ℝ (Fin n)` by inserting `0` at coordinate `0`. -/
noncomputable def embedPerp {n : ℕ} (hn : 2 ≤ n) :
    EuclideanSpace ℝ (Fin (n - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearMap :=
    { toFun := fun w ↦
        WithLp.toLp 2 (fun j : Fin n ↦ if hj : j.1 = 0 then 0 else w ⟨j.1 - 1, by omega⟩)
      map_add' := fun w₁ w₂ ↦ by ext j; dsimp; split_ifs <;> simp
      map_smul' := fun c w ↦ by ext j; dsimp; split_ifs <;> simp }
  norm_map' w := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hfilter :
        (∑ j : Fin n, (if hj : j.1 = 0 then (0 : ℝ) else w ⟨j.1 - 1, by omega⟩) ^ 2) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0),
            (w ⟨j.1 - 1, by omega⟩) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.1 = 0 <;> simp [hj]
    change (∑ j : Fin n, (if hj : j.1 = 0 then (0 : ℝ) else w ⟨j.1 - 1, by omega⟩) ^ 2) = _
    rw [hfilter]
    symm
    refine Finset.sum_bij (fun (i : Fin (n - 1)) _ ↦ (⟨i.1 + 1, by omega⟩ : Fin n))
      (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ Fin.ext (by simpa using Fin.mk.inj h))
      (fun j hj ↦ ⟨⟨j.1 - 1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩,
        Finset.mem_univ _, Fin.ext (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; dsimp; omega)⟩)
      fun _ _ ↦ congrArg (fun k ↦ (w k) ^ 2) (Fin.ext rfl)

/-- Coordinate evaluation formula for `embedPerp`. -/
theorem embedPerp_apply {n : ℕ} (hn : 2 ≤ n) (w : EuclideanSpace ℝ (Fin (n - 1))) (j : Fin n) :
    embedPerp hn w j = if hj : j.1 = 0 then 0 else w ⟨j.1 - 1, by omega⟩ := by rfl

/-- Composition with `embedPerp hn` preserves measurability. -/
theorem measurable_embedPerp_comp {α : Type*} [MeasurableSpace α] {n : ℕ} (hn : 2 ≤ n)
    {f : α → EuclideanSpace ℝ (Fin (n - 1))} (hf : Measurable f) :
    Measurable (fun a ↦ embedPerp hn (f a)) := by
  exact (embedPerp hn).continuous.measurable.comp hf

/-- Every vector in the image of `embedPerp hn` is orthogonal to `sphereBaseVec hn`. -/
@[simp, grind =]
theorem inner_sphereBaseVec_embedPerp {n : ℕ} (hn : 2 ≤ n)
    (w : EuclideanSpace ℝ (Fin (n - 1))) :
    ⟪sphereBaseVec hn, embedPerp hn w⟫ = 0 := by
  rw [sphereBaseVec_def, EuclideanSpace.inner_single_left]
  simp [embedPerp_apply]

private noncomputable def projPerp {n : ℕ} (hn : 2 ≤ n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) where
  toFun y := WithLp.toLp 2 (fun i : Fin (n - 1) ↦ y ⟨i.1 + 1, by omega⟩)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

private lemma measurable_projPerp_comp {α : Type*} [MeasurableSpace α] {n : ℕ} (hn : 2 ≤ n)
    {f : α → EuclideanSpace ℝ (Fin n)} (hf : Measurable f) :
    Measurable (fun a ↦ projPerp hn (f a)) := by
  exact (LinearMap.continuous_of_finiteDimensional (projPerp hn)).measurable.comp hf

private lemma projPerp_embedPerp {n : ℕ} (hn : 2 ≤ n)
    (w : EuclideanSpace ℝ (Fin (n - 1))) :
    projPerp hn (embedPerp hn w) = w := by
  ext i
  change embedPerp hn w ⟨i.1 + 1, by omega⟩ = w i
  have hne : ¬ ((⟨i.1 + 1, by omega⟩ : Fin n).1 = 0) := by dsimp; omega
  rw [embedPerp_apply, dite_eq_right hne]
  exact congrArg w (Fin.ext rfl)

private lemma embedPerp_projPerp_of_inner_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ⟪sphereBaseVec hn, y⟫ = 0) :
    embedPerp hn (projPerp hn y) = y := by
  have hy0 : y ⟨0, by omega⟩ = 0 := by
    rw [sphereBaseVec_def, EuclideanSpace.inner_single_left] at hy
    simpa using hy
  ext j
  rw [embedPerp_apply]
  by_cases hj : j.1 = 0
  · rw [dite_eq_left hj, ← hy0]
    exact congrArg y (Fin.ext hj.symm)
  · rw [dite_eq_right hj]
    exact congrArg y (Fin.ext (by dsimp [projPerp]; omega))

private lemma embedPerp_projPerp_map {n : ℕ} (hn : 2 ≤ n)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : L (sphereBaseVec hn) = sphereBaseVec hn)
    (w : EuclideanSpace ℝ (Fin (n - 1))) :
    embedPerp hn (projPerp hn (L (embedPerp hn w))) = L (embedPerp hn w) := by
  apply embedPerp_projPerp_of_inner_eq_zero hn
  rw [← hL, L.inner_map_map, inner_sphereBaseVec_embedPerp]

private noncomputable def restrictPerpEquiv {n : ℕ} (hn : 2 ≤ n)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : L (sphereBaseVec hn) = sphereBaseVec hn) :
    EuclideanSpace ℝ (Fin (n - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) where
  toFun w := projPerp hn (L (embedPerp hn w))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  invFun w := projPerp hn (L.symm (embedPerp hn w))
  left_inv w := by
    dsimp only
    rw [embedPerp_projPerp_map hn L hL w, L.symm_apply_apply, projPerp_embedPerp]
  right_inv w := by
    dsimp only
    have hL_symm : L.symm (sphereBaseVec hn) = sphereBaseVec hn := L.symm_apply_eq.2 hL.symm
    rw [embedPerp_projPerp_map hn L.symm hL_symm w, L.apply_symm_apply, projPerp_embedPerp]
  norm_map' w := by
    calc
      ‖projPerp hn (L (embedPerp hn w))‖ =
          ‖embedPerp hn (projPerp hn (L (embedPerp hn w)))‖ :=
        (embedPerp hn).norm_map _ |>.symm
      _ = ‖L (embedPerp hn w)‖ := by rw [embedPerp_projPerp_map hn L hL w]
      _ = ‖w‖ := by simp

private lemma embedPerp_restrictPerpEquiv {n : ℕ} (hn : 2 ≤ n)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : L (sphereBaseVec hn) = sphereBaseVec hn)
    (w : EuclideanSpace ℝ (Fin (n - 1))) :
    embedPerp hn (restrictPerpEquiv hn L hL w) = L (embedPerp hn w) :=
  embedPerp_projPerp_map hn L hL w

/-- Householder reflection in the hyperplane orthogonal to `sphereBaseVec hn - u`. For every unit
vector `u`, this linear isometric involution exchanges `sphereBaseVec hn` and `u`. -/
noncomputable def householderEquiv {n : ℕ} (hn : 2 ≤ n)
    (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ℝ ∙ (sphereBaseVec hn - u))ᗮ.reflection

/-- Unfolding identity for `householderEquiv`. -/
theorem householderEquiv_def {n : ℕ} (hn : 2 ≤ n) (u : EuclideanSpace ℝ (Fin n)) :
    householderEquiv hn u = (ℝ ∙ (sphereBaseVec hn - u))ᗮ.reflection := by rfl

/-- `householderEquiv hn u` is an involution. -/
@[simp, grind =]
theorem householderEquiv_involutive {n : ℕ} (hn : 2 ≤ n)
    (u y : EuclideanSpace ℝ (Fin n)) :
    householderEquiv hn u (householderEquiv hn u y) = y := by
  rw [householderEquiv_def]
  exact Submodule.reflection_reflection _ y

/-- For every unit vector `u`, `householderEquiv hn u` maps `sphereBaseVec hn` to `u`. -/
@[simp, grind =]
theorem householderEquiv_sphereBaseVec {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    householderEquiv hn u (sphereBaseVec hn) = u := by
  rw [householderEquiv_def]
  exact Submodule.reflection_sub (by simp [hu])

/-- For every unit vector `u`, `householderEquiv hn u` maps `u` back to `sphereBaseVec hn`. -/
@[simp, grind =]
theorem householderEquiv_self_of_norm_eq_one {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    householderEquiv hn u u = sphereBaseVec hn := by
  calc
    householderEquiv hn u u =
        householderEquiv hn u (householderEquiv hn u (sphereBaseVec hn)) := by
      rw [householderEquiv_sphereBaseVec hn hu]
    _ = sphereBaseVec hn := householderEquiv_involutive hn u (sphereBaseVec hn)

/-- Pointwise application of `householderEquiv` to measurable vector-valued maps is measurable. -/
theorem measurable_householderEquiv_comp {α : Type*} [MeasurableSpace α] {n : ℕ}
    (hn : 2 ≤ n) {f g : α → EuclideanSpace ℝ (Fin n)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ householderEquiv hn (f a) (g a)) := by
  let d : α → EuclideanSpace ℝ (Fin n) := fun a ↦ sphereBaseVec hn - f a
  have hd : Measurable d := measurable_vecSub measurable_const hf
  have hinner : Measurable fun a ↦ ⟪d a, g a⟫ :=
    (continuous_fst.inner continuous_snd).measurable.comp (hd.prodMk hg)
  have hnorm2 : Measurable fun a ↦ ‖d a‖ ^ 2 := (measurable_norm.comp hd).pow_const 2
  have hproj : Measurable fun a ↦ (⟪d a, g a⟫ / ‖d a‖ ^ 2) • d a :=
    measurable_realSMul (hinner.div hnorm2) hd
  have heq :
      (fun a ↦ householderEquiv hn (f a) (g a)) =
        fun a ↦ -(((⟪d a, g a⟫ / ‖d a‖ ^ 2) • d a + (⟪d a, g a⟫ / ‖d a‖ ^ 2) • d a) - g a) := by
    ext a : 1
    rw [householderEquiv_def, Submodule.reflection_orthogonal_apply,
      Submodule.reflection_singleton_apply, two_smul]
    rfl
  rw [heq]
  exact measurable_vecNeg (measurable_vecSub (measurable_vecAdd hproj hproj) hg)

/-- Joint Borel measurability of `(u, y) ↦ householderEquiv hn u y`. -/
theorem measurable_householderEquiv_uncurry {n : ℕ} (hn : 2 ≤ n) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      householderEquiv hn p.1 p.2) := by
  exact measurable_householderEquiv_comp hn measurable_fst measurable_snd

/-- Squared Euclidean norm of the orthogonal sum `a • sphereBaseVec hn + b • embedPerp hn w`. -/
theorem norm_smul_sphereBaseVec_add_embedPerp_sq {n : ℕ} (hn : 2 ≤ n) (a b : ℝ)
    (w : EuclideanSpace ℝ (Fin (n - 1))) :
    ‖a • sphereBaseVec hn + b • embedPerp hn w‖ ^ 2 = a ^ 2 + b ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_left, inner_smul_right, inner_sphereBaseVec_embedPerp,
    norm_smul, norm_smul, norm_sphereBaseVec, (embedPerp hn).norm_map, Real.norm_eq_abs,
    Real.norm_eq_abs]
  ring_nf
  simp [sq_abs]
  ring

/-- Ambient vector parameterization of the spherical cap with axial coordinate `α` and transverse
radius `β` around `p.1` in direction `p.2`. -/
noncomputable def capVec {n : ℕ} (hn : 2 ≤ n) (α β : ℝ)
    (p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) :
    EuclideanSpace ℝ (Fin n) :=
  householderEquiv hn (p.1 : EuclideanSpace ℝ (Fin n))
    (α • sphereBaseVec hn + β • embedPerp hn (p.2 : EuclideanSpace ℝ (Fin (n - 1))))

/-- Unfolding identity for `capVec`. -/
theorem capVec_def {n : ℕ} (hn : 2 ≤ n) (α β : ℝ)
    (p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) :
    capVec hn α β p =
      householderEquiv hn (p.1 : EuclideanSpace ℝ (Fin n))
        (α • sphereBaseVec hn +
          β • embedPerp hn (p.2 : EuclideanSpace ℝ (Fin (n - 1)))) := by
  rfl

private lemma capVec_mem_sphere {n : ℕ} (hn : 2 ≤ n) {α β : ℝ} (hαβ : α ^ 2 + β ^ 2 = 1)
    (p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) :
    capVec hn α β p ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [mem_sphere_zero_iff_norm, capVec, LinearIsometryEquiv.norm_map,
    ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    norm_smul_sphereBaseVec_add_embedPerp_sq, norm_eq_of_mem_sphere p.2, one_pow, mul_one]
  exact hαβ

/-- Spherical-cap map on `S^{n-1} × S^{n-2}` sending `(u, w)` to the point on `S^{n-1}` at axial
coordinate `α` along `u` and transverse coordinate `β` along
`householderEquiv hn u (embedPerp hn w)` whenever `α ^ 2 + β ^ 2 = 1`. -/
noncomputable def capMap {n : ℕ} (hn : 2 ≤ n) {α β : ℝ} (hαβ : α ^ 2 + β ^ 2 = 1)
    (p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨capVec hn α β p, capVec_mem_sphere hn hαβ p⟩

/-- Coercion of `capMap hn hαβ p` into `EuclideanSpace ℝ (Fin n)` equals `capVec hn α β p`. -/
@[simp, grind =]
theorem capMap_coe {n : ℕ} (hn : 2 ≤ n) {α β : ℝ} (hαβ : α ^ 2 + β ^ 2 = 1)
    (p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) :
    (capMap hn hαβ p : EuclideanSpace ℝ (Fin n)) = capVec hn α β p := by
  rfl

private lemma measurable_capVec {n : ℕ} (hn : 2 ≤ n) (α β : ℝ) : Measurable (capVec hn α β) := by
  refine measurable_householderEquiv_comp hn (measurable_subtype_coe.comp measurable_fst) ?_
  exact measurable_vecAdd measurable_const
    (measurable_realSMul measurable_const
      (measurable_embedPerp_comp hn (measurable_subtype_coe.comp measurable_snd)))

/-- Borel measurability of `capMap hn hαβ`. -/
theorem measurable_capMap {n : ℕ} (hn : 2 ≤ n) {α β : ℝ} (hαβ : α ^ 2 + β ^ 2 = 1) :
    Measurable (capMap hn hαβ) := by
  exact measurable_toSphere (measurable_capVec hn α β)

/-- Pushing the product of uniform sphere measures on `S^{n-1} × S^{n-2}` forward along
`capMap hn hαβ` yields the uniform sphere measure on `S^{n-1}`. -/
theorem map_capMap_prod_uniformSphereMeasure {n : ℕ} (hn : 2 ≤ n) {α β : ℝ}
    (hαβ : α ^ 2 + β ^ 2 = 1) :
    ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))))).map
      (capMap hn hαβ) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let E' := EuclideanSpace ℝ (Fin (n - 1))
  have hE : Nontrivial E := nontrivial_euclideanSpace_of_pos (by omega)
  have hE' : Nontrivial E' := nontrivial_euclideanSpace_of_pos (by omega)
  let σ := TauCeti.Probability.uniformSphereMeasure E
  let σ' := TauCeti.Probability.uniformSphereMeasure E'
  have hcap_meas : Measurable (capMap hn hαβ) := measurable_capMap hn hαβ
  have hprob : IsProbabilityMeasure ((σ.prod σ').map (capMap hn hαβ)) :=
    ⟨by rw [Measure.map_apply hcap_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine uniformSphereMeasure_eq_of_isometry_invariant (by omega) fun Q ↦ ?_
  let qMap : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map Q fun x hx ↦ by simpa using hx
  have hqMap_meas : Measurable qMap := Q.continuous.measurable.subtype_map _
  let L : sphere (0 : E) 1 → (E ≃ₗᵢ[ℝ] E) := fun u ↦
    ((householderEquiv hn (u : E)).trans Q).trans (householderEquiv hn (Q (u : E)))
  have hL : ∀ u : sphere (0 : E) 1, L u (sphereBaseVec hn) = sphereBaseVec hn := fun u ↦ by
    simp only [L, LinearIsometryEquiv.trans_apply]
    rw [householderEquiv_sphereBaseVec hn (norm_eq_of_mem_sphere u),
      householderEquiv_self_of_norm_eq_one hn (by simp [norm_eq_of_mem_sphere u])]
  let g : sphere (0 : E) 1 → sphere (0 : E') 1 → sphere (0 : E') 1 :=
    fun u ↦ Subtype.map (restrictPerpEquiv hn (L u) (hL u)) fun x hx ↦ by simpa using hx
  have hg_meas : Measurable (Function.uncurry g) := by
    refine measurable_toSphere ?_
    have heq :
        (fun a : sphere (0 : E) 1 × sphere (0 : E') 1 ↦ ((Function.uncurry g a : _) : E')) =
          fun p ↦ projPerp hn (householderEquiv hn (Q (p.1 : E))
            (Q (householderEquiv hn (p.1 : E) (embedPerp hn (p.2 : E'))))) := by
      ext p : 1
      simp only [Function.uncurry, g, restrictPerpEquiv, L, LinearIsometryEquiv.trans_apply]
      rfl
    rw [heq]
    have hu : Measurable fun p : sphere (0 : E) 1 × sphere (0 : E') 1 ↦ (p.1 : E) :=
      measurable_subtype_coe.comp measurable_fst
    have hw : Measurable fun p : sphere (0 : E) 1 × sphere (0 : E') 1 ↦ embedPerp hn (p.2 : E') :=
      measurable_embedPerp_comp hn (measurable_subtype_coe.comp measurable_snd)
    have h1 := measurable_householderEquiv_comp hn hu hw
    exact measurable_projPerp_comp hn
      (measurable_householderEquiv_comp hn (Q.continuous.measurable.comp hu)
        (Q.continuous.measurable.comp h1))
  have hQ_mp : MeasurePreserving qMap σ σ := ⟨hqMap_meas, Q.map_uniformSphereMeasure⟩
  have hskew := hQ_mp.skew_product hg_meas (Filter.Eventually.of_forall fun u ↦
    (restrictPerpEquiv hn (L u) (hL u)).map_uniformSphereMeasure)
  have hintertwine :
      qMap ∘ capMap hn hαβ = capMap hn hαβ ∘ fun p ↦ (qMap p.1, g p.1 p.2) := by
    ext p : 1; apply Subtype.ext
    simp only [Function.comp_apply, qMap, g, Subtype.map_coe, capMap, capVec]
    rw [embedPerp_restrictPerpEquiv]
    have hLin : L p.1 (α • sphereBaseVec hn + β • embedPerp hn (p.2 : E')) =
        α • sphereBaseVec hn + β • L p.1 (embedPerp hn (p.2 : E')) := by
      rw [map_add, map_smul, map_smul, hL p.1]
    rw [← hLin]
    simp only [L, LinearIsometryEquiv.trans_apply]
    exact (householderEquiv_involutive hn (Q (p.1 : E)) _).symm
  rw [Measure.map_map hqMap_meas hcap_meas, hintertwine,
    ← Measure.map_map hcap_meas hskew.measurable, hskew.map_eq]

/-- Axial cosine coefficient `1 - R ^ 2 / (2 * r ^ 2)` for `R / 2 < r` and `1` for `r ≤ R / 2` in
the spherical-cap representation of `S_r(0) ∩ S_R(x)`. -/
noncomputable def capCos (R r : ℝ) : ℝ :=
  if R / 2 < r then 1 - R ^ 2 / (2 * r ^ 2) else 1

/-- Unfolding identity for `capCos`. -/
theorem capCos_def (R r : ℝ) :
    capCos R r = if R / 2 < r then 1 - R ^ 2 / (2 * r ^ 2) else 1 := by
  rfl

/-- Transverse sine coefficient `(R / r) * √(1 - R ^ 2 / (4 * r ^ 2))` for `R / 2 < r` and `0`
for `r ≤ R / 2` in the spherical-cap representation of `S_r(0) ∩ S_R(x)`. -/
noncomputable def capSin (R r : ℝ) : ℝ :=
  if R / 2 < r then (R / r) * Real.sqrt (1 - R ^ 2 / (4 * r ^ 2)) else 0

/-- Unfolding identity for `capSin`. -/
theorem capSin_def (R r : ℝ) :
    capSin R r = if R / 2 < r then (R / r) * Real.sqrt (1 - R ^ 2 / (4 * r ^ 2)) else 0 := by
  rfl

/-- Pythagorean identity `capCos R r ^ 2 + capSin R r ^ 2 = 1` for `0 ≤ R`. -/
theorem capCos_sq_add_capSin_sq {R : ℝ} (hR : 0 ≤ R) (r : ℝ) :
    capCos R r ^ 2 + capSin R r ^ 2 = 1 := by
  rw [capCos_def, capSin_def]
  split_ifs with hr
  · have hr_pos : 0 < r := by linarith
    have hsub : 0 ≤ 1 - R ^ 2 / (4 * r ^ 2) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      nlinarith
    rw [mul_pow, Real.sq_sqrt hsub]
    field_simp
    ring
  · norm_num

end HouseholderFrame

end Papers.arxiv_2408_06166

end
