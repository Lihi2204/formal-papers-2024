module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio del Amo, George Datseris, Mark
   Holland, "Limitations of the Generalized Pareto Distribution-based estimators for the local
   dimension", arXiv:2411.14297 (v2), https://arxiv.org/abs/2411.14297v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14297.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Hénon Map: Jacobian Area Contraction, Parallel-Branch Zooming, and Orbit Coupling

Formalizes Section 3.3 (`Hénon Map`, `MAIN.tex` lines 324–361, and `Figures/Henon_zooms.png`)
of Ignacio del Amo, George Datseris, and Mark Holland, *"Limitations of the Generalized Pareto
Distribution-based estimators for the local dimension"* (`arXiv:2411.14297v2`).

## Main declarations
- `henonMap`, `henonDefaultA`, `henonDefaultB`, `contDiff_henonMap`, `henonInv`,
  `henonInv_leftInverse`, `henonInv_rightInverse`, `henonHomeomorph`: map and inverse (`b ≠ 0`).
- `henonFDeriv`, `hasFDerivAt_henonMap`, `det_henonFDeriv`, `volume_image_henonMap`,
  `volume_iterate_image_henonMap`, `volume_iInter_iterate_image_eq_zero`,
  `henonMap_invariantMeasure_singular`: Jacobian `-b`, area scaling `|b|`, and singularity.
- `parallelLinesMeasure`, `parallelLinesMeasure_ball_of_le`, `parallelLinesMeasure_ball_of_gt`,
  `hasLocalDimensionAt_parallelLinesMeasure`, `parallelLinesMeasure_ball_ratio_sqrtTwo_mul`,
  `tendsto_parallelLinesMeasure_ball_ratio_atTop`: two-branch zooming oscillation model.
- `hittingObservable_stationary_law`, `selfOrbit_ball_prob_nonstationary`,
  `henonMap_fixed_points_finite`, `selfOrbit_empirical_floor`: independent vs. single-orbit EBD.

## Source correspondence
- `MAIN.tex` Section 3.3 (`Hénon Map`, lines 324–361) and `Figures/Henon_zooms.png`.

## Formalization Notes
None.
-/

namespace Papers.arxiv_2411_14297

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Topology

public section

/-! ### Hénon map, parameters, smoothness, and inverse -/

/-- Classical Benedicks--Carleson parameter $a = 1.4 = 7/5$. -/
@[expose] noncomputable def henonDefaultA : ℝ := 7 / 5
/-- Classical Benedicks--Carleson parameter $b = 0.3 = 3/10$. -/
@[expose] noncomputable def henonDefaultB : ℝ := 3 / 10
lemma henonDefaultA_def : henonDefaultA = 7 / 5 := rfl
lemma henonDefaultB_def : henonDefaultB = 3 / 10 := rfl

/-- The planar Hénon map $f_H(x_0, x_1) = (1 - a x_0^2 + x_1, b x_0)$. -/
@[expose]
def henonMap (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 - a * x 0 ^ 2 + x 1, b * x 0]

lemma henonMap_def (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    henonMap a b x = WithLp.toLp 2 ![1 - a * x 0 ^ 2 + x 1, b * x 0] := rfl
@[simp] lemma henonMap_apply_zero (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    henonMap a b x 0 = 1 - a * x 0 ^ 2 + x 1 := rfl
@[simp] lemma henonMap_apply_one (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    henonMap a b x 1 = b * x 0 := rfl

private lemma contDiff_coord_fin2 (k : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.of_le le_top

/-- The Hénon map is $C^\infty$ on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_henonMap (a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (henonMap a b) := by
  rw [contDiff_euclidean]; intro i; fin_cases i
  · exact (contDiff_const.sub (contDiff_const.mul ((contDiff_coord_fin2 0).pow 2))).add
      (contDiff_coord_fin2 1)
  · exact contDiff_const.mul (contDiff_coord_fin2 0)

theorem continuous_henonMap (a b : ℝ) : Continuous (henonMap a b) :=
  (contDiff_henonMap a b).continuous
theorem measurable_henonMap (a b : ℝ) : Measurable (henonMap a b) :=
  (continuous_henonMap a b).measurable

/-- Explicit inverse $f_H^{-1}(y_0, y_1) = (y_1 / b,\, y_0 - 1 + a (y_1 / b)^2)$ for $b \ne 0$. -/
@[expose]
noncomputable def henonInv (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![y 1 / b, y 0 - 1 + a * (y 1 / b) ^ 2]

lemma henonInv_def (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    henonInv a b y = WithLp.toLp 2 ![y 1 / b, y 0 - 1 + a * (y 1 / b) ^ 2] := rfl
@[simp] lemma henonInv_apply_zero (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    henonInv a b y 0 = y 1 / b := rfl
@[simp] lemma henonInv_apply_one (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    henonInv a b y 1 = y 0 - 1 + a * (y 1 / b) ^ 2 := rfl

/-- `henonInv` is $C^\infty$ on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_henonInv (a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (henonInv a b) := by
  rw [contDiff_euclidean]; intro i; fin_cases i
  · exact (contDiff_coord_fin2 1).div_const b
  · exact ((contDiff_coord_fin2 0).sub contDiff_const).add
      (contDiff_const.mul (((contDiff_coord_fin2 1).div_const b).pow 2))

theorem continuous_henonInv (a b : ℝ) : Continuous (henonInv a b) :=
  (contDiff_henonInv a b).continuous

/-- For `b ≠ 0`, `henonInv a b` is a left inverse to `henonMap a b`. -/
theorem henonInv_leftInverse {a b : ℝ} (hb : b ≠ 0) :
    Function.LeftInverse (henonInv a b) (henonMap a b) := fun x ↦ by
  ext i; fin_cases i <;> simp [mul_div_cancel_left₀ _ hb]; ring

/-- For `b ≠ 0`, `henonInv a b` is a right inverse to `henonMap a b`. -/
theorem henonInv_rightInverse {a b : ℝ} (hb : b ≠ 0) :
    Function.RightInverse (henonInv a b) (henonMap a b) := fun y ↦ by
  ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hb]

theorem henonMap_bijective {a b : ℝ} (hb : b ≠ 0) : Function.Bijective (henonMap a b) :=
  ⟨(henonInv_leftInverse hb).injective, (henonInv_rightInverse hb).surjective⟩

/-- Global homeomorphism `EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)` for `b ≠ 0`. -/
@[expose]
noncomputable def henonHomeomorph (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun := henonMap a b; invFun := henonInv a b
  left_inv := henonInv_leftInverse hb; right_inv := henonInv_rightInverse hb
  continuous_toFun := continuous_henonMap a b; continuous_invFun := continuous_henonInv a b

@[simp] lemma henonHomeomorph_apply (a : ℝ) {b : ℝ} (hb : b ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) : henonHomeomorph a hb x = henonMap a b x := rfl
@[simp] lemma henonHomeomorph_symm_apply (a : ℝ) {b : ℝ} (hb : b ≠ 0)
    (y : EuclideanSpace ℝ (Fin 2)) : (henonHomeomorph a hb).symm y = henonInv a b y := rfl

/-! ### Fréchet derivative, Jacobian determinant `-b`, and Lebesgue area contraction -/

/-- Explicit Fréchet derivative $Df_H(x)(h_0, h_1) = (-2 a x_0 h_0 + h_1,\, b h_0)$. -/
@[expose]
noncomputable def henonFDeriv (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let p := fun i : Fin 2 ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![(-2 * a * x 0) • p 0 + p 1, b • p 0])

lemma henonFDeriv_def (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    henonFDeriv a b x =
      let p := fun i : Fin 2 ↦ EuclideanSpace.proj (𝕜 := ℝ) i
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![(-2 * a * x 0) • p 0 + p 1, b • p 0]) := rfl
@[simp] lemma henonFDeriv_apply_zero (a b : ℝ) (x h : EuclideanSpace ℝ (Fin 2)) :
    henonFDeriv a b x h 0 = -2 * a * x 0 * h 0 + h 1 := rfl
@[simp] lemma henonFDeriv_apply_one (a b : ℝ) (x h : EuclideanSpace ℝ (Fin 2)) :
    henonFDeriv a b x h 1 = b * h 0 := rfl

/-- Fréchet differentiability of `henonMap` with explicit derivative `henonFDeriv`. -/
theorem hasFDerivAt_henonMap (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (henonMap a b) (henonFDeriv a b x) x := by
  let p := fun i : Fin 2 ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  have hp (i : Fin 2) := (p i).hasFDerivAt (x := x)
  have hpi : HasFDerivAt (fun y ↦ EuclideanSpace.equiv (Fin 2) ℝ (henonMap a b y))
      (ContinuousLinearMap.pi ![(-2 * a * x 0) • p 0 + p 1, b • p 0]) x := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact (((hasFDerivAt_const (1 : ℝ) x).sub (((hp 0).pow 2).const_mul a)).add
        (hp 1)).congr_fderiv (by ext h; simp [p]; ring)
    · exact ((hp 0).const_mul b).congr_fderiv (by ext h; simp [p])
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x
    hpi).congr_fderiv rfl

private lemma det_fin2_euclidean
    (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det L = L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 1 1) 1 -
      L (EuclideanSpace.single 1 1) 0 * L (EuclideanSpace.single 0 1) 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- Exact Jacobian determinant $\det Df_H(x) = -b$. -/
theorem det_henonFDeriv (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det (henonFDeriv a b x).toLinearMap = -b := by
  rw [det_fin2_euclidean]; simp

/-- For `henonDefaultB = 3/10`, `|det Df_H| = 3/10 < 1`. -/
theorem abs_det_henonFDeriv_default (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    |LinearMap.det (henonFDeriv a henonDefaultB x).toLinearMap| = 3 / 10 ∧
      |LinearMap.det (henonFDeriv a henonDefaultB x).toLinearMap| < 1 := by
  rw [det_henonFDeriv, henonDefaultB_def, abs_neg]; norm_num

private noncomputable def planarEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
private lemma volume_preserving_planarEquiv :
    MeasurePreserving planarEquiv volume (volume.prod volume) :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
private noncomputable def prodShear (a : ℝ) : (ℝ × ℝ) ≃ᵐ ℝ × ℝ where
  toFun q := (q.1, q.2 + (1 - a * q.1 ^ 2)); invFun q := (q.1, q.2 - (1 - a * q.1 ^ 2))
  left_inv q := by ext <;> ring
  right_inv q := by ext <;> ring
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop
private lemma measurePreserving_prodShear (a : ℝ) :
    MeasurePreserving (prodShear a) (volume.prod volume) (volume.prod volume) := by
  refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun v u : ℝ ↦ u + (1 - a * v ^ 2)) (by fun_prop) ?_
  filter_upwards with v; exact (measurePreserving_add_right volume (1 - a * v ^ 2)).map_eq
private noncomputable def henonUnit (a : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  planarEquiv.trans ((prodShear a).trans (MeasurableEquiv.prodComm.trans planarEquiv.symm))
private lemma measurePreserving_henonUnit (a : ℝ) :
    MeasurePreserving (henonUnit a) volume volume :=
  volume_preserving_planarEquiv.symm.comp (Measure.measurePreserving_swap.comp
    ((measurePreserving_prodShear a).comp volume_preserving_planarEquiv))
private noncomputable def henonScaleLin (b : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 0, b * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by ext i; fin_cases i <;> simp [smul_eq_mul]; ring
private lemma det_henonScaleLin (b : ℝ) : LinearMap.det (henonScaleLin b) = b := by
  rw [det_fin2_euclidean]; simp [henonScaleLin]
private lemma henonMap_eq_comp (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    henonMap a b x = henonScaleLin b (henonUnit a x) := by
  ext i; fin_cases i <;> [ (change 1 - a * x 0 ^ 2 + x 1 = x 1 + (1 - a * x 0 ^ 2); ring) ; rfl ]
private lemma measurableSet_iterate_image_henonMap {a b : ℝ} (hb : b ≠ 0)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : MeasurableSet K) (n : ℕ) :
    MeasurableSet ((henonMap a b)^[n] '' K) := by
  induction n with
  | zero => simpa using hK
  | succ n ih =>
    rw [Function.iterate_succ', Set.image_comp]
    exact (henonHomeomorph a hb).toMeasurableEquiv.measurableSet_image.mpr ih

/-- Exact planar Lebesgue area scaling: $\mathrm{Leb}(f_H(S)) = |b|\,\mathrm{Leb}(S)$. -/
theorem volume_image_henonMap {a b : ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) :
    volume (henonMap a b '' S) = ENNReal.ofReal |b| * volume S := by
  rw [show henonMap a b '' S = henonScaleLin b '' (henonUnit a '' S) from by
      rw [← Set.image_comp, show (henonMap a b : _ → _) = ⇑(henonScaleLin b) ∘ ⇑(henonUnit a)
        from funext (henonMap_eq_comp a b)],
    Measure.addHaar_image_linearMap volume (henonScaleLin b), det_henonScaleLin,
    (henonUnit a).image_eq_preimage_symm S,
    (measurePreserving_henonUnit a).symm.measure_preimage hS.nullMeasurableSet]

/-- Iterated area scaling: $\mathrm{Leb}(f_H^n(K)) = |b|^n\,\mathrm{Leb}(K)$ for `b ≠ 0`. -/
theorem volume_iterate_image_henonMap {a b : ℝ} (hb : b ≠ 0)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : MeasurableSet K) (n : ℕ) :
    volume ((henonMap a b)^[n] '' K) = ENNReal.ofReal (|b| ^ n) * volume K := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', Set.image_comp,
      volume_image_henonMap (measurableSet_iterate_image_henonMap hb hK n), ih, ← mul_assoc,
      ← ENNReal.ofReal_mul (abs_nonneg b), pow_succ']

/-- For `|b| < 1`, the nested intersection of iterates of a finite-volume set has measure `0`. -/
theorem volume_iInter_iterate_image_eq_zero {a b : ℝ} (hb1 : |b| < 1)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : MeasurableSet K) (hfin : volume K ≠ ⊤) :
    volume (⋂ n : ℕ, (henonMap a b)^[n] '' K) = 0 := by
  by_cases hb0 : b = 0
  · subst hb0
    exact measure_mono_null (iInter_subset _ 1)
      (by rw [Function.iterate_one, volume_image_henonMap hK]; simp)
  · have hle (n : ℕ) : volume (⋂ k : ℕ, (henonMap a b)^[k] '' K) ≤
        ENNReal.ofReal (|b| ^ n) * volume K := by
      rw [← volume_iterate_image_henonMap hb0 hK n]; exact measure_mono (iInter_subset _ n)
    have hof : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (|b| ^ n)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]; exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg b) hb1)
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.mul_const hof (Or.inr hfin)) hle) bot_le

/-- Any `henonMap a b`-invariant measure `μ` concentrated on a finite-volume measurable set `K`
with `|b| < 1` is mutually singular with Lebesgue measure (`μ ⟂ₘ volume`). -/
theorem henonMap_invariantMeasure_singular {a b : ℝ} (hb1 : |b| < 1)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} (hμ : MeasurePreserving (henonMap a b) μ μ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : MeasurableSet K) (hfin : volume K ≠ ⊤)
    (hsupp : μ Kᶜ = 0) :
    μ ⟂ₘ volume := by
  by_cases hb0 : b = 0
  · subst hb0
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}
    have hA_vol : volume A = 0 := by
      rw [show A = planarEquiv ⁻¹' (Set.univ ×ˢ ({0} : Set ℝ)) by ext x; simp [A, planarEquiv],
        volume_preserving_planarEquiv.measure_preimage
          (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
        Measure.prod_prod, Real.volume_singleton, mul_zero]
    have hA_compl : μ Aᶜ = 0 := by
      have hA_meas : MeasurableSet A := (isClosed_eq
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const).measurableSet
      rw [← hμ.measure_preimage hA_meas.compl.nullMeasurableSet,
        show henonMap a 0 ⁻¹' Aᶜ = ∅ from by ext x; simp [A], measure_empty]
    exact Measure.MutuallySingular.mk hA_compl hA_vol (fun x _ ↦ (em (x ∈ A)).symm)
  · let A : Set (EuclideanSpace ℝ (Fin 2)) := ⋂ n : ℕ, (henonMap a b)^[n] '' K
    have hA_compl : μ Aᶜ = 0 := by
      rw [show Aᶜ = ⋃ n : ℕ, ((henonMap a b)^[n] '' K)ᶜ from compl_iInter _]
      refine measure_iUnion_null fun n ↦ ?_
      rw [← (hμ.iterate n).measure_preimage
        (measurableSet_iterate_image_henonMap hb0 hK n).compl.nullMeasurableSet]
      exact measure_mono_null (show ((henonMap a b)^[n] ⁻¹' ((henonMap a b)^[n] '' K)ᶜ) ⊆ Kᶜ
        from fun x hx hxk ↦ hx ⟨x, hxk, rfl⟩) hsupp
    exact Measure.MutuallySingular.mk hA_compl (volume_iInter_iterate_image_eq_zero hb1 hK hfin)
      (fun x _ ↦ (em (x ∈ A)).symm)

/-! ### Parallel-branch zooming oscillation model (`Figures/Henon_zooms.png`) -/

/-- Embedding of `ℝ` onto the horizontal line `y = c` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def parallelLineBranch (c t : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, c]
lemma parallelLineBranch_def (c t : ℝ) : parallelLineBranch c t = WithLp.toLp 2 ![t, c] := rfl
@[simp] lemma parallelLineBranch_apply_zero (c t : ℝ) : parallelLineBranch c t 0 = t := rfl
@[simp] lemma parallelLineBranch_apply_one (c t : ℝ) : parallelLineBranch c t 1 = c := rfl

lemma continuous_parallelLineBranch (c : ℝ) : Continuous (parallelLineBranch c) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const])

/-- Two-branch parallel-line measure at separation `δ`: pushforward of 1D Lebesgue measure along
`t ↦ (t, 0)` plus `t ↦ (t, δ)`. -/
@[expose]
noncomputable def parallelLinesMeasure (δ : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.map (parallelLineBranch 0) + volume.map (parallelLineBranch δ)

lemma parallelLinesMeasure_def (δ : ℝ) :
    parallelLinesMeasure δ =
      volume.map (parallelLineBranch 0) + volume.map (parallelLineBranch δ) := rfl

private lemma parallelLineBranch_map_ball (c r : ℝ) (hr : 0 ≤ r) :
    (volume.map (parallelLineBranch c)) (Metric.ball 0 r) =
      if |c| < r then ENNReal.ofReal (2 * Real.sqrt (r ^ 2 - c ^ 2)) else 0 := by
  rw [Measure.map_apply (continuous_parallelLineBranch c).measurable measurableSet_ball,
    EuclideanSpace.ball_zero_eq r hr,
    show parallelLineBranch c ⁻¹' {x | ∑ i, x i ^ 2 < r ^ 2} =
      {t : ℝ | t ^ 2 + c ^ 2 < r ^ 2} from by ext t; simp [Fin.sum_univ_two]]
  split_ifs with hc
  · rw [show {t : ℝ | t ^ 2 + c ^ 2 < r ^ 2} = Metric.ball (0 : ℝ) (Real.sqrt (r ^ 2 - c ^ 2))
      from by ext t; simp [Real.lt_sqrt (abs_nonneg t), lt_sub_iff_add_lt], Real.volume_ball]
  · have hsq : r ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs c]; exact sq_le_sq' (by linarith [abs_nonneg c, not_lt.mp hc]) (not_lt.mp hc)
    rw [show {t : ℝ | t ^ 2 + c ^ 2 < r ^ 2} = ∅ from by
      ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      nlinarith [sq_nonneg t], measure_empty]

/-- For `0 < r ≤ δ`, `Metric.ball 0 r` meets only the `y = 0` branch, giving mass `2r`. -/
theorem parallelLinesMeasure_ball_of_le {δ r : ℝ} (hr0 : 0 < r) (hrδ : r ≤ δ) :
    parallelLinesMeasure δ (Metric.ball 0 r) = ENNReal.ofReal (2 * r) := by
  rw [parallelLinesMeasure_def, add_apply,
    parallelLineBranch_map_ball 0 r hr0.le, parallelLineBranch_map_ball δ r hr0.le,
    ite_eq_left_iff.mpr (fun h ↦ (h (by simpa using hr0)).elim),
    ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr (hrδ.trans (le_abs_self δ)) h).elim),
    add_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.sqrt_sq hr0.le]

/-- Real-valued ball mass for `0 < r ≤ δ`. -/
theorem parallelLinesMeasure_real_ball_of_le {δ r : ℝ} (hr0 : 0 < r) (hrδ : r ≤ δ) :
    (parallelLinesMeasure δ).real (Metric.ball 0 r) = 2 * r := by
  rw [Measure.real, parallelLinesMeasure_ball_of_le hr0 hrδ, ENNReal.toReal_ofReal (by positivity)]

/-- For all `0 < r ≤ δ`, the half-radius ball ratio `R(r)` equals `1/2`. -/
theorem parallelLinesMeasure_ball_ratio_of_le {δ r : ℝ} (hr0 : 0 < r) (hrδ : r ≤ δ) :
    (parallelLinesMeasure δ).real (Metric.ball 0 (r / 2)) /
      (parallelLinesMeasure δ).real (Metric.ball 0 r) = 1 / 2 := by
  rw [parallelLinesMeasure_real_ball_of_le (half_pos hr0) (by linarith),
    parallelLinesMeasure_real_ball_of_le hr0 hrδ]
  field_simp [hr0.ne']

/-- Around `0`, `parallelLinesMeasure δ` (`δ > 0`) has asymptotic local dimension `1`. -/
theorem hasLocalDimensionAt_parallelLinesMeasure {δ : ℝ} (hδ : 0 < δ) :
    HasLocalDimensionAt (parallelLinesMeasure δ) 0 1 := by
  rw [hasLocalDimensionAt_def]
  refine ⟨?_, (by simpa using (tendsto_const_nhds.div_atBot
    Real.tendsto_log_nhdsGT_zero).add tendsto_const_nhds :
      Tendsto (fun r : ℝ ↦ Real.log 2 / Real.log r + 1) (𝓝[>] (0 : ℝ)) (𝓝 1)).congr' ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT hδ] with r ⟨hr0, hrδ⟩
    rw [parallelLinesMeasure_real_ball_of_le hr0 hrδ]
    positivity
  · filter_upwards [Ioo_mem_nhdsGT (lt_min hδ zero_lt_one)] with r ⟨hr0, hr1⟩
    have hlog_ne : Real.log r ≠ 0 := (Real.log_neg hr0 (hr1.trans_le (min_le_right δ 1))).ne
    rw [parallelLinesMeasure_real_ball_of_le hr0 (hr1.le.trans (min_le_left δ 1)),
      Real.log_mul (by norm_num) hr0.ne']
    field_simp [hlog_ne]

/-- Around `0`, `parallelLinesMeasure δ` (`δ > 0`) is regularly varying with index `1`. -/
theorem isRegularlyVaryingMeasureAt_parallelLinesMeasure {δ : ℝ} (hδ : 0 < δ) :
    IsRegularlyVaryingMeasureAt (parallelLinesMeasure δ) 0 1 := by
  rw [isRegularlyVaryingMeasureAt_def]
  refine ⟨?_, fun b hb0 hb1 ↦ (tendsto_const_nhds (x := b ^ (1 : ℝ))).congr' ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT hδ] with r ⟨hr0, hrδ⟩
    rw [parallelLinesMeasure_real_ball_of_le hr0 hrδ]; positivity
  · filter_upwards [Ioc_mem_nhdsGT hδ] with r ⟨hr0, hrδ⟩
    rw [parallelLinesMeasure_real_ball_of_le (mul_pos hb0 hr0)
      ((mul_le_of_le_one_left hr0.le hb1).trans hrδ),
      parallelLinesMeasure_real_ball_of_le hr0 hrδ, Real.rpow_one]
    field_simp [hr0.ne']

private lemma parallelLinesMeasure_ball_of_abs_lt {δ r : ℝ} (hr : |δ| < r) :
    parallelLinesMeasure δ (Metric.ball 0 r) =
      ENNReal.ofReal (2 * r + 2 * Real.sqrt (r ^ 2 - δ ^ 2)) := by
  have hr0 : 0 < r := (abs_nonneg δ).trans_lt hr
  rw [parallelLinesMeasure_def, add_apply,
    parallelLineBranch_map_ball 0 r hr0.le, parallelLineBranch_map_ball δ r hr0.le,
    ite_eq_left_iff.mpr (fun h ↦ (h (by simpa using hr0)).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h hr).elim),
    zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.sqrt_sq hr0.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- For `0 ≤ δ < r`, both branches meet `Metric.ball 0 r`, giving `2r + 2√(r² - δ²)`. -/
theorem parallelLinesMeasure_ball_of_gt {δ r : ℝ} (hδ : 0 ≤ δ) (hr : δ < r) :
    parallelLinesMeasure δ (Metric.ball 0 r) =
      ENNReal.ofReal (2 * r + 2 * Real.sqrt (r ^ 2 - δ ^ 2)) :=
  parallelLinesMeasure_ball_of_abs_lt (by simpa [abs_of_nonneg hδ] using hr)

/-- Real-valued ball mass for `0 ≤ δ < r`. -/
theorem parallelLinesMeasure_real_ball_of_gt {δ r : ℝ} (hδ : 0 ≤ δ) (hr : δ < r) :
    (parallelLinesMeasure δ).real (Metric.ball 0 r) = 2 * r + 2 * Real.sqrt (r ^ 2 - δ ^ 2) := by
  have hr0 : 0 < r := hδ.trans_lt hr
  rw [Measure.real, parallelLinesMeasure_ball_of_gt hδ hr, ENNReal.toReal_ofReal (by positivity)]

/-- Exact oscillation dip in the two-branch model: at `r = √2 * δ`, the dyadic ball-measure ratio
equals `1 - 1/√2`. -/
theorem parallelLinesMeasure_ball_ratio_sqrtTwo_mul {δ : ℝ} (hδ : 0 < δ) :
    (parallelLinesMeasure δ).real (Metric.ball 0 (Real.sqrt 2 * δ / 2)) /
      (parallelLinesMeasure δ).real (Metric.ball 0 (Real.sqrt 2 * δ)) = 1 - 1 / Real.sqrt 2 := by
  have hsqrt_gt1 : 1 < Real.sqrt 2 := (Real.lt_sqrt (by positivity)).mpr (by norm_num)
  have hsqrt_lt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [parallelLinesMeasure_real_ball_of_le (by positivity) (by nlinarith [hδ.le]),
    parallelLinesMeasure_real_ball_of_gt hδ.le (lt_mul_of_one_lt_left hδ hsqrt_gt1),
    show (Real.sqrt 2 * δ) ^ 2 - δ ^ 2 = δ ^ 2 by rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring,
    Real.sqrt_sq hδ.le]
  have hne1 : Real.sqrt 2 + 1 ≠ 0 := by positivity
  have hne2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [hδ.ne', hne1, hne2]; nlinarith [hsq]

/-- The oscillation dip at `r = √2 * δ` drops strictly below `1 / 3` (and hence `< 1 / 2`). -/
theorem parallelLinesMeasure_ball_ratio_sqrtTwo_mul_lt_one_third {δ : ℝ} (hδ : 0 < δ) :
    (parallelLinesMeasure δ).real (Metric.ball 0 (Real.sqrt 2 * δ / 2)) /
      (parallelLinesMeasure δ).real (Metric.ball 0 (Real.sqrt 2 * δ)) < 1 / 3 := by
  rw [parallelLinesMeasure_ball_ratio_sqrtTwo_mul hδ]
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)
  have hinv : 2 / 3 < 1 / Real.sqrt 2 := by
    rw [div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]; linarith
  linarith

/-- At large scales `r → ∞`, both parallel branches contribute equally and `R(r) → 1 / 2`. -/
theorem tendsto_parallelLinesMeasure_ball_ratio_atTop (δ : ℝ) :
    Tendsto (fun r : ℝ ↦ (parallelLinesMeasure δ).real (Metric.ball 0 (r / 2)) /
      (parallelLinesMeasure δ).real (Metric.ball 0 r)) atTop (𝓝 (1 / 2)) := by
  have hsqrt (k : ℝ) : Tendsto (fun r : ℝ ↦ Real.sqrt (1 - (k / r) ^ 2)) atTop (𝓝 1) := by
    have ht : Tendsto (fun r : ℝ ↦ 1 - (k / r) ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (((tendsto_const_nhds (x := k)).div_atTop tendsto_id).pow 2)
    have hs := (Real.continuous_sqrt.tendsto 1).comp ht; rwa [Real.sqrt_one] at hs
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add (hsqrt (2 * |δ|))).div
    ((tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add (hsqrt |δ|))) (by norm_num)
  rw [show (1 + 1 : ℝ) / (2 * (1 + 1)) = 1 / 2 by norm_num] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * |δ|)] with r hr
  have hr_pos : 0 < r := lt_of_le_of_lt (by positivity) hr
  have hball_eq {u : ℝ} (hu : |δ| < u) : (parallelLinesMeasure δ).real (Metric.ball 0 u) =
      2 * u + 2 * Real.sqrt (u ^ 2 - δ ^ 2) := by
    have hu0 : 0 < u := (abs_nonneg δ).trans_lt hu
    rw [Measure.real, parallelLinesMeasure_ball_of_abs_lt hu, ENNReal.toReal_ofReal (by positivity)]
  rw [hball_eq (by linarith),
    hball_eq (lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg δ) (by norm_num)) hr),
    show (r / 2) ^ 2 - δ ^ 2 = (r / 2) ^ 2 * (1 - (2 * |δ| / r) ^ 2) by
      simp only [div_pow, mul_pow, sq_abs]; field_simp [hr_pos.ne'],
    show r ^ 2 - δ ^ 2 = r ^ 2 * (1 - (|δ| / r) ^ 2) by
      simp only [div_pow, sq_abs]; field_simp [hr_pos.ne'],
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr_pos.le,
    show 2 * (r / 2) + 2 * ((r / 2) * Real.sqrt (1 - (2 * |δ| / r) ^ 2)) =
      r * (1 + Real.sqrt (1 - (2 * |δ| / r) ^ 2)) by ring,
    show 2 * r + 2 * (r * Real.sqrt (1 - (|δ| / r) ^ 2)) =
      r * (2 * (1 + Real.sqrt (1 - (|δ| / r) ^ 2))) by ring,
    mul_div_mul_left _ _ hr_pos.ne']; rfl

/-! ### Independent-point vs. single-orbit EBD contrast (`MAIN.tex:360`) -/

/-- For any `T`-invariant measure `μ` and fixed independent reference `ζ`, the hitting process
`x ↦ (k ↦ hittingObservable T x ζ k)` is strictly stationary under index shifts. -/
theorem hittingObservable_stationary_law {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : X → X} {μ : Measure X} (hT : MeasurePreserving T μ μ)
    (ζ : X) (m : ℕ) :
    Measure.map (fun x k ↦ hittingObservable T x ζ (k + m)) μ =
      Measure.map (fun x k ↦ hittingObservable T x ζ k) μ := by
  rw [show (fun x k ↦ hittingObservable T x ζ (k + m)) =
      (fun x k ↦ hittingObservable T x ζ k) ∘ (T^[m]) from by
      ext x k; simp [hittingObservable_def, Function.iterate_add_apply],
    ← Measure.map_map (Measurable.of_eval fun k ↦ measurable_hittingObservable hT.measurable ζ k)
      (hT.measurable.iterate m), (hT.iterate m).map_eq]

/-- Marginal exceedance probabilities of `hittingObservable` with independent `ζ` are constant
in time `i` for any `T`-invariant measure `μ`. -/
theorem measure_hittingObservable_gt_eq {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : X → X} {μ : Measure X} (hT : MeasurePreserving T μ μ)
    (ζ : X) (g : ℝ) (i : ℕ) :
    μ {x | g < hittingObservable T x ζ i} = μ {x | g < hittingObservable T x ζ 0} := by
  rw [show {x | g < hittingObservable T x ζ i} =
      (T^[i]) ⁻¹' {x | g < hittingObservable T x ζ 0} from by ext x; simp [hittingObservable_def],
    (hT.iterate i).measure_preimage (measurableSet_lt measurable_const
      (measurable_hittingObservable hT.measurable ζ 0)).nullMeasurableSet]

/-- `selfOrbitObservable` is invariant under simultaneous shifts `(i, j) ↦ (i + m, j + m)`. -/
lemma selfOrbitObservable_shift_both {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X)
    (i j m : ℕ) :
    selfOrbitObservable T x (i + m) (j + m) = selfOrbitObservable T ((T^[m]) x) i j := by
  simp [selfOrbitObservable_def, Function.iterate_add_apply]

/-- Non-stationarity of the single-orbit exceedance event when `μ {x | T x = x} < 1`. -/
theorem selfOrbit_ball_prob_nonstationary {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : X → X} (hT : Continuous T) {μ : Measure X}
    [IsProbabilityMeasure μ] (hne : μ {x | T x = x} < 1) :
    ∃ r : ℝ, 0 < r ∧
      μ {x | dist ((T^[1]) x) ((T^[0]) x) < r} <
        μ {x | dist ((T^[0]) x) ((T^[0]) x) < r} := by
  let S : ℕ → Set X := fun n ↦ {x | dist (T x) x < 1 / ((n : ℝ) + 1)}
  have hanti : Antitone S := fun m n hmn x hx ↦ lt_of_lt_of_le hx (one_div_le_one_div_of_le
    (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1))
  have hinter : (⋂ n : ℕ, S n) = {x | T x = x} := by
    ext x; simp only [mem_iInter, mem_ofPred_eq, S]
    refine ⟨fun hx ↦ dist_eq_zero.mp (le_antisymm ?_ dist_nonneg), fun hx n ↦ by
      rw [hx, dist_self]; positivity⟩
    by_contra hpos; push Not at hpos
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact absurd (hx n) (not_lt.mpr (by simpa using hn.le))
  have hlim : Tendsto (fun n : ℕ ↦ μ (S n)) atTop (𝓝 (μ {x | T x = x})) := by
    rw [← hinter]; exact tendsto_measure_iInter_atTop (fun n ↦ (isOpen_lt (continuous_dist.comp
      (hT.prodMk continuous_id)) continuous_const).measurableSet.nullMeasurableSet)
      hanti ⟨0, measure_ne_top μ _⟩
  obtain ⟨n, hn⟩ := (hlim.eventually (eventually_lt_nhds hne)).exists
  refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
  rw [show {x : X | dist ((T^[0]) x) ((T^[0]) x) < 1 / ((n : ℝ) + 1)} = Set.univ from
    Set.eq_univ_of_forall fun x ↦ by simpa using (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)),
    measure_univ]
  exact hn

/-- For `a ≠ 0`, the Hénon map has at most two fixed points on `EuclideanSpace ℝ (Fin 2)`. -/
theorem henonMap_fixed_points_finite {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Set.Finite {x : EuclideanSpace ℝ (Fin 2) | henonMap a b x = x} := by
  let c : ℝ := Real.sqrt ((1 - b) ^ 2 + 4 * a)
  let r₁ : ℝ := (c - (1 - b)) / (2 * a); let r₂ : ℝ := (-c - (1 - b)) / (2 * a)
  refine ((Set.finite_singleton (WithLp.toLp 2 ![r₂, b * r₂])).insert
    (WithLp.toLp 2 ![r₁, b * r₁])).subset fun x hx ↦ ?_
  have h0 : 1 - a * x 0 ^ 2 + x 1 = x 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx
  have h1 : b * x 0 = x 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hx
  have hsq : (2 * a * x 0 + (1 - b)) ^ 2 = (1 - b) ^ 2 + 4 * a := by
    have hz : a * x 0 ^ 2 + (1 - b) * x 0 - 1 = 0 := by linarith
    linear_combination 4 * a * hz
  have hnonneg : 0 ≤ (1 - b) ^ 2 + 4 * a := hsq ▸ sq_nonneg _
  rw [← Real.sq_sqrt hnonneg] at hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · left; have hx0 : x 0 = r₁ := by dsimp [r₁, c]; field_simp [ha]; linarith
    ext i; fin_cases i <;> simp [hx0, ← h1]
  · right; have hx0 : x 0 = r₂ := by dsimp [r₂, c]; field_simp [ha]; linarith
    ext i; fin_cases i <;> simp [hx0, ← h1]

/-- For `a ≠ 0`, any non-atomic probability measure gives strict non-stationarity for Hénon
self-orbit exceedances. -/
theorem henonMap_selfOrbit_nonstationary {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃ r : ℝ, 0 < r ∧
      μ {x | dist (((henonMap a b)^[1]) x) (((henonMap a b)^[0]) x) < r} <
        μ {x | dist (((henonMap a b)^[0]) x) (((henonMap a b)^[0]) x) < r} := by
  refine selfOrbit_ball_prob_nonstationary (continuous_henonMap a b) ?_
  rw [(henonMap_fixed_points_finite ha b).measure_zero μ]; exact zero_lt_one

/-- Single-orbit correlation-sum diagonal floor: using `ζ = T^[j] x₀` (`j < N`) always gives
an artificial diagonal contribution `≥ 1 / N` at every scale `r > 0`. -/
theorem selfOrbit_empirical_floor {X : Type*} [PseudoMetricSpace X] (T : X → X) (x₀ : X)
    {N j : ℕ} (hj : j < N) {r : ℝ} (hr : 0 < r) :
    (N : ℝ)⁻¹ ≤ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
      if dist ((T^[i]) x₀) ((T^[j]) x₀) < r then (1 : ℝ) else 0 := by
  simpa using mul_le_mul_of_nonneg_left ((by simp [hr] :
      (1 : ℝ) ≤ if dist ((T^[j]) x₀) ((T^[j]) x₀) < r then 1 else 0).trans
    (Finset.single_le_sum
      (f := fun i ↦ if dist ((T^[i]) x₀) ((T^[j]) x₀) < r then (1 : ℝ) else 0)
      (fun i _ ↦ by split_ifs <;> norm_num) (Finset.mem_range.mpr hj)))
    (inv_nonneg.mpr (Nat.cast_nonneg N))
end
end Papers.arxiv_2411_14297
