module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommariva, "Numerical cubature and
   hyperinterpolation over Spherical Polygons", arXiv:2403.05733,
   https://arxiv.org/abs/2403.05733. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05733.GnomonicGeometry
public import TauCeti.Analysis.Normed.Lp.GraphDomain
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.MeasureTheory.Function.AreaFormula.Basic

/-!
# Upper-Hemisphere Surface Integral Pullback

Formalization of the upper-hemisphere surface integral pullback from Section 2 of Alvise Sommariva,
"Numerical cubature and hyperinterpolation over Spherical Polygons" (`arXiv:2403.05733`,
`sphpoly.tex`):

* Parametrization `upperHemiMap` (`E2 → E3`) and totalized continuous sphere lift
  `upperHemiSphereMap` with graph height `hemiHeight w = √(1 - ‖w‖²)`.
* Fréchet derivative and Jacobian factor `√(1 + ‖D(hemiHeight)‖²) = (hemiHeight w)⁻¹` on the open
  unit disc `Metric.ball (0 : E2) 1`.
* Equivalence of `volume.toSphere`-integrability and Bochner integrals over any measurable
  open-upper-hemisphere region `S` with planar Lebesgue integrals over `projXY '' ((↑) '' S)`
  and over `ℝ × ℝ` coordinates.

## Main declarations

* `Papers.arxiv_2403_05733.E2`,
  `Papers.arxiv_2403_05733.hemiHeight`, `Papers.arxiv_2403_05733.hemiHeight_def`,
  `Papers.arxiv_2403_05733.hemiHeight_apply`, `Papers.arxiv_2403_05733.upperHemiMap`,
  `Papers.arxiv_2403_05733.upperHemiMap_def`, `Papers.arxiv_2403_05733.upperHemiSphereMap`,
  `Papers.arxiv_2403_05733.projXY`, `Papers.arxiv_2403_05733.projXY_def`,
  `Papers.arxiv_2403_05733.projXYLinear`.
* `Papers.arxiv_2403_05733.hasFDerivAt_hemiHeight`,
  `Papers.arxiv_2403_05733.differentiableAt_hemiHeight`,
  `Papers.arxiv_2403_05733.norm_sq_fderiv_hemiHeight`,
  `Papers.arxiv_2403_05733.sqrt_one_add_norm_sq_fderiv_hemiHeight`,
  `Papers.arxiv_2403_05733.graphToE3Iso`,
  `Papers.arxiv_2403_05733.euclideanHausdorffMeasure_upperHemiMap_image`,
  `Papers.arxiv_2403_05733.toSphere_volume_eq_lintegral_inv_hemiHeight`,
  `Papers.arxiv_2403_05733.integrableOn_toSphere_iff_integrableOn_projXY`,
  `Papers.arxiv_2403_05733.integrableOn_euclideanHausdorffMeasure_iff_toSphere`,
  `Papers.arxiv_2403_05733.setIntegral_toSphere_eq_setIntegral_projXY`,
  `Papers.arxiv_2403_05733.setIntegral_toSphere_eq_setIntegral_prod_coords`.

## Source correspondence

* `sphpoly.tex` (Section 2, lines 164–166):
  upper-hemisphere surface integral pullback `setIntegral_toSphere_eq_setIntegral_projXY` and
  `setIntegral_toSphere_eq_setIntegral_prod_coords`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure Metric Set Real
open scoped ENNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2403_05733

/-! ### 1. Upper-hemisphere graph parametrization and surface integral pullback -/

section Pullback

/-- Two-dimensional Euclidean plane `ℝ²`. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private lemma norm_sq_e2 (w : E2) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma norm_sq_e3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private lemma eq_of_sq_eq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by nlinarith

/-- Upper-hemisphere height function `g(x, y) = √(1 - x² - y²)` on `E2`. -/
def hemiHeight (w : E2) : ℝ := Real.sqrt (1 - ‖w‖ ^ 2)

/-- Definitional unfolding of `hemiHeight`. -/
theorem hemiHeight_def : hemiHeight = fun w : E2 ↦ Real.sqrt (1 - ‖w‖ ^ 2) := rfl

/-- Evaluation formula for `hemiHeight`. -/
@[simp, grind =]
theorem hemiHeight_apply (w : E2) : hemiHeight w = Real.sqrt (1 - ‖w‖ ^ 2) := rfl

/-- Coordinate expression `hemiHeight w = √(1 - w 0 ^ 2 - w 1 ^ 2)`. -/
theorem hemiHeight_eq_sqrt_coords (w : E2) :
    hemiHeight w = Real.sqrt (1 - w 0 ^ 2 - w 1 ^ 2) := by
  rw [hemiHeight_apply, norm_sq_e2]; congr 1; ring

/-- `hemiHeight` is everywhere nonnegative. -/
theorem hemiHeight_nonneg (w : E2) : 0 ≤ hemiHeight w :=
  Real.sqrt_nonneg _

/-- `hemiHeight w` is strictly positive on the open unit disc `Metric.ball (0 : E2) 1`. -/
theorem hemiHeight_pos_of_mem_ball {w : E2} (hw : w ∈ Metric.ball (0 : E2) 1) :
    0 < hemiHeight w := by
  rw [mem_ball_zero_iff] at hw
  have hsq : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  exact Real.sqrt_pos.mpr (sub_pos.mpr hsq)

/-- On `Metric.closedBall (0 : E2) 1`, `hemiHeight w ^ 2 = 1 - ‖w‖ ^ 2`. -/
theorem hemiHeight_sq_of_mem_closedBall {w : E2} (hw : w ∈ Metric.closedBall (0 : E2) 1) :
    hemiHeight w ^ 2 = 1 - ‖w‖ ^ 2 := by
  rw [mem_closedBall_zero_iff] at hw
  exact Real.sq_sqrt (sub_nonneg.mpr (by nlinarith [norm_nonneg w]))

/-- `hemiHeight w ≤ 1` for every `w : E2`. -/
theorem hemiHeight_le_one (w : E2) : hemiHeight w ≤ 1 := by
  rw [hemiHeight_apply]
  exact (Real.sqrt_le_sqrt (sub_le_self 1 (sq_nonneg _))).trans_eq Real.sqrt_one

/-- `hemiHeight` is continuous on `E2`. -/
@[fun_prop]
theorem continuous_hemiHeight : Continuous hemiHeight := by
  rw [hemiHeight_def]
  exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))

/-- Upper-hemisphere graph parametrization `w ↦ (w 0, w 1, √(1 - ‖w‖²))` from `E2` into `E3`. -/
def upperHemiMap (w : E2) : E3 := WithLp.toLp 2 ![w 0, w 1, hemiHeight w]

/-- Definitional unfolding of `upperHemiMap`. -/
theorem upperHemiMap_def (w : E2) :
    upperHemiMap w = WithLp.toLp 2 ![w 0, w 1, hemiHeight w] := rfl

@[simp, grind =]
theorem upperHemiMap_apply_zero (w : E2) : upperHemiMap w 0 = w 0 := rfl

@[simp, grind =]
theorem upperHemiMap_apply_one (w : E2) : upperHemiMap w 1 = w 1 := rfl

@[simp, grind =]
theorem upperHemiMap_apply_two (w : E2) : upperHemiMap w 2 = hemiHeight w := rfl

/-- On `Metric.closedBall (0 : E2) 1`, `upperHemiMap` lands on `Metric.sphere (0 : E3) 1`. -/
theorem upperHemiMap_mem_sphere {w : E2} (hw : w ∈ Metric.closedBall (0 : E2) 1) :
    upperHemiMap w ∈ Metric.sphere (0 : E3) 1 := by
  rw [mem_sphere_zero_iff_norm]
  refine eq_of_sq_eq_nonneg (norm_nonneg _) zero_le_one ?_
  rw [norm_sq_e3, upperHemiMap_apply_zero, upperHemiMap_apply_one, upperHemiMap_apply_two,
    hemiHeight_sq_of_mem_closedBall hw, norm_sq_e2]
  ring

/-- On `Metric.ball (0 : E2) 1`, `upperHemiMap w` has strictly positive third coordinate. -/
theorem upperHemiMap_apply_two_pos {w : E2} (hw : w ∈ Metric.ball (0 : E2) 1) :
    0 < upperHemiMap w 2 :=
  hemiHeight_pos_of_mem_ball hw

/-- `upperHemiMap` is continuous on `E2`. -/
@[fun_prop]
theorem continuous_upperHemiMap : Continuous upperHemiMap := by
  have hpi : Continuous (fun w : E2 ↦ (![w 0, w 1, hemiHeight w] : Fin 3 → ℝ)) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact PiLp.continuous_apply 2 _ 0
    · exact PiLp.continuous_apply 2 _ 1
    · exact continuous_hemiHeight
  exact (PiLp.continuous_toLp 2 _).comp hpi

/-- Orthogonal projection `(x₀, x₁, x₂) ↦ (x₀, x₁)` from `E3` onto the `xy`-plane `E2`. -/
def projXY (x : E3) : E2 := WithLp.toLp 2 ![x 0, x 1]

/-- Definitional unfolding of `projXY`. -/
theorem projXY_def (x : E3) : projXY x = WithLp.toLp 2 ![x 0, x 1] := rfl

@[simp, grind =]
theorem projXY_apply_zero (x : E3) : projXY x 0 = x 0 := rfl

@[simp, grind =]
theorem projXY_apply_one (x : E3) : projXY x 1 = x 1 := rfl

/-- Squared norm decomposition `‖projXY x‖ ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2`. -/
theorem norm_sq_projXY_add_sq_apply_two (x : E3) :
    ‖projXY x‖ ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_sq_e2, norm_sq_e3, projXY_apply_zero, projXY_apply_one]

/-- Any unit vector with `0 < x 2` projects into the open unit disc `Metric.ball (0 : E2) 1`. -/
theorem projXY_mem_ball_of_apply_two_pos {u : Metric.sphere (0 : E3) 1} (hu : 0 < u.1 2) :
    projXY u.1 ∈ Metric.ball (0 : E2) 1 := by
  rw [mem_ball_zero_iff]
  have hnorm : ‖projXY u.1‖ ^ 2 + u.1 2 ^ 2 = 1 := by
    rw [norm_sq_projXY_add_sq_apply_two, mem_sphere_zero_iff_norm.mp u.2, one_pow]
  have hsq : ‖projXY u.1‖ ^ 2 < 1 := by nlinarith [sq_pos_of_pos hu]
  nlinarith [norm_nonneg (projXY u.1)]

/-- Any unit vector projects into `Metric.closedBall (0 : E2) 1`. -/
theorem projXY_mem_closedBall (u : Metric.sphere (0 : E3) 1) :
    projXY u.1 ∈ Metric.closedBall (0 : E2) 1 := by
  rw [mem_closedBall_zero_iff]
  have hnorm : ‖projXY u.1‖ ^ 2 + u.1 2 ^ 2 = 1 := by
    rw [norm_sq_projXY_add_sq_apply_two, mem_sphere_zero_iff_norm.mp u.2, one_pow]
  have hsq : ‖projXY u.1‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u.1 2)]
  nlinarith [norm_nonneg (projXY u.1)]

/-- `projXY` is a left inverse to `upperHemiMap`. -/
@[simp]
theorem projXY_upperHemiMap (w : E2) : projXY (upperHemiMap w) = w := by
  ext i; fin_cases i <;> rfl

/-- `upperHemiMap (projXY u.1) = u.1` for every `u ∈ sphere (0 : E3) 1` with `0 ≤ u.1 2`. -/
theorem upperHemiMap_projXY_of_apply_two_nonneg {u : Metric.sphere (0 : E3) 1} (hu : 0 ≤ u.1 2) :
    upperHemiMap (projXY u.1) = u.1 := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · change hemiHeight (projXY u.1) = u.1 2
    rw [hemiHeight_apply]
    have hnorm : ‖projXY u.1‖ ^ 2 + u.1 2 ^ 2 = 1 := by
      rw [norm_sq_projXY_add_sq_apply_two, mem_sphere_zero_iff_norm.mp u.2, one_pow]
    rw [show 1 - ‖projXY u.1‖ ^ 2 = u.1 2 ^ 2 by linarith, Real.sqrt_sq hu]

/-- `projXY` is continuous on `E3`. -/
@[fun_prop]
theorem continuous_projXY : Continuous projXY := by
  have hpi : Continuous (fun x : E3 ↦ (![x 0, x 1] : Fin 2 → ℝ)) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact PiLp.continuous_apply 2 _ 0
    · exact PiLp.continuous_apply 2 _ 1
  exact (PiLp.continuous_toLp 2 _).comp hpi

/-- Linear map realizing the orthogonal projection `projXY : E3 → E2`. -/
def projXYLinear : E3 →ₗ[ℝ] E2 where
  toFun := projXY
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem projXYLinear_apply (x : E3) : projXYLinear x = projXY x := rfl

/-- On `Metric.ball (0 : E2) 1`, `hemiHeight` has Fréchet derivative
`-(hemiHeight w)⁻¹ • innerSL ℝ w`. -/
theorem hasFDerivAt_hemiHeight {w : E2} (hw : w ∈ Metric.ball (0 : E2) 1) :
    HasFDerivAt hemiHeight (-(hemiHeight w)⁻¹ • innerSL ℝ w) w := by
  have hpos : 0 < 1 - ‖w‖ ^ 2 := by
    rw [mem_ball_zero_iff] at hw
    nlinarith [norm_nonneg w]
  have hsub' := ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.neg).const_add (1 : ℝ)
  have hsub : HasFDerivAt (fun x : E2 ↦ 1 - ‖x‖ ^ 2) (-(2 • innerSL ℝ w)) w := by
    convert hsub' using 1
  have hsqrt := hsub.sqrt hpos.ne'
  refine hsqrt.congr_fderiv ?_
  ext v
  simp only [hemiHeight_apply, smul_apply, _root_.neg_apply, smul_eq_mul, innerSL_apply_apply,
    nsmul_eq_mul, Nat.cast_ofNat]
  have hne : Real.sqrt (1 - ‖w‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp

/-- `hemiHeight` is differentiable at every point of `Metric.ball (0 : E2) 1`. -/
theorem differentiableAt_hemiHeight {w : E2} (hw : w ∈ Metric.ball (0 : E2) 1) :
    DifferentiableAt ℝ hemiHeight w :=
  (hasFDerivAt_hemiHeight hw).differentiableAt

/-- Squared norm of the Fréchet derivative of `hemiHeight` on `Metric.ball (0 : E2) 1`. -/
theorem norm_sq_fderiv_hemiHeight {w : E2} (hw : w ∈ Metric.ball (0 : E2) 1) :
    ‖fderiv ℝ hemiHeight w‖ ^ 2 = ‖w‖ ^ 2 / (1 - ‖w‖ ^ 2) := by
  rw [(hasFDerivAt_hemiHeight hw).fderiv, norm_smul, norm_neg, Real.norm_of_nonneg
      (inv_nonneg.mpr (hemiHeight_nonneg w)), innerSL_apply_norm, mul_pow, inv_pow,
    hemiHeight_sq_of_mem_closedBall (ball_subset_closedBall hw), div_eq_inv_mul]

/-- Surface area Jacobian factor `√(1 + ‖fderiv ℝ hemiHeight w‖²) = (hemiHeight w)⁻¹`. -/
theorem sqrt_one_add_norm_sq_fderiv_hemiHeight {w : E2} (hw : w ∈ Metric.ball (0 : E2) 1) :
    Real.sqrt (1 + ‖fderiv ℝ hemiHeight w‖ ^ 2) = (hemiHeight w)⁻¹ := by
  have hpos : 0 < 1 - ‖w‖ ^ 2 := by
    rw [mem_ball_zero_iff] at hw
    nlinarith [norm_nonneg w]
  rw [norm_sq_fderiv_hemiHeight hw]
  have hid : 1 + ‖w‖ ^ 2 / (1 - ‖w‖ ^ 2) = (1 - ‖w‖ ^ 2)⁻¹ := by
    have hne : 1 - ‖w‖ ^ 2 ≠ 0 := hpos.ne'
    field_simp
    ring
  rw [hid, Real.sqrt_inv, hemiHeight_apply]

/-- Linear isometry equivalence `WithLp 2 (ℝ × E2) ≃ₗᵢ[ℝ] E3` identifying `(z, (x, y))` with
`(x, y, z)`. -/
def graphToE3Iso : WithLp 2 (ℝ × E2) ≃ₗᵢ[ℝ] E3 where
  toFun p := WithLp.toLp 2 ![p.snd 0, p.snd 1, p.fst]
  invFun y := WithLp.toLp 2 (y 2, WithLp.toLp 2 ![y 0, y 1])
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  left_inv p := by
    apply WithLp.ofLp_injective 2
    ext1
    · rfl
    · ext i; fin_cases i <;> rfl
  right_inv y := by ext i; fin_cases i <;> rfl
  norm_map' p := by
    change ‖WithLp.toLp 2 ![p.snd 0, p.snd 1, p.fst]‖ = ‖p‖
    refine eq_of_sq_eq_nonneg (norm_nonneg _) (norm_nonneg _) ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, norm_sq_e3, norm_sq_e2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
    ring

/-- Composing `TauCeti.normalGraphEmbedding hemiHeight` with `graphToE3Iso` gives `upperHemiMap`. -/
@[simp]
theorem graphToE3Iso_normalGraphEmbedding (w : E2) :
    graphToE3Iso (TauCeti.normalGraphEmbedding hemiHeight w) = upperHemiMap w := by
  ext i; fin_cases i <;> simp [graphToE3Iso, upperHemiMap]

/-- On any measurable subset `B ⊆ Metric.ball (0 : E2) 1`, the `2`-dimensional Euclidean Hausdorff
measure of `upperHemiMap '' B` is `∫⁻ w in B, ENNReal.ofReal (hemiHeight w)⁻¹`. -/
theorem euclideanHausdorffMeasure_upperHemiMap_image {B : Set E2} (hB_meas : MeasurableSet B)
    (hB_sub : B ⊆ Metric.ball (0 : E2) 1) :
    (μHE[2] : Measure E3) (upperHemiMap '' B) =
      ∫⁻ w in B, ENNReal.ofReal (hemiHeight w)⁻¹ ∂volume := by
  have himg : upperHemiMap '' B =
      graphToE3Iso '' (TauCeti.normalGraphEmbedding hemiHeight '' B) := by
    rw [Set.image_image]
    exact Set.image_congr fun w _ ↦ (graphToE3Iso_normalGraphEmbedding w).symm
  have harea := MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image hB_meas
    (fun w hw ↦ (differentiableAt_hemiHeight (hB_sub hw)).hasFDerivAt.normalGraphEmbedding
      |>.differentiableAt)
    (fun w hw ↦ (differentiableAt_hemiHeight (hB_sub hw))
      |>.injective_fderiv_normalGraphEmbedding)
    (TauCeti.injective_normalGraphEmbedding hemiHeight).injOn
  rw [finrank_euclideanSpace_fin] at harea
  rw [himg, graphToE3Iso.isometry.euclideanHausdorffMeasure_image, ← harea]
  refine setLIntegral_congr_fun hB_meas fun w hw ↦ ?_
  rw [(differentiableAt_hemiHeight (hB_sub hw)).normDet_fderiv_normalGraphEmbedding,
    sqrt_one_add_norm_sq_fderiv_hemiHeight (hB_sub hw)]

private lemma projXY_image_mem_ball {S : Set (Metric.sphere (0 : E3) 1)}
    (hS_sub : S ⊆ {u | 0 < u.1 2}) :
    projXY '' ((↑) '' S) ⊆ Metric.ball (0 : E2) 1 := by
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  exact projXY_mem_ball_of_apply_two_pos (hS_sub hu)

private lemma upperHemiMap_image_projXY {S : Set (Metric.sphere (0 : E3) 1)}
    (hS_sub : S ⊆ {u | 0 < u.1 2}) :
    upperHemiMap '' (projXY '' ((↑) '' S)) = (↑) '' S := by
  rw [Set.image_image]
  ext x
  simp only [Set.mem_image, Subtype.exists, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨_, ⟨u, hu, huS, rfl⟩, rfl⟩
    have hpos : 0 < u 2 := hS_sub huS
    exact ⟨u, hu, huS, (upperHemiMap_projXY_of_apply_two_nonneg (u := ⟨u, by simpa using hu⟩)
      hpos.le).symm⟩
  · rintro ⟨u, hu, huS, rfl⟩
    have hpos : 0 < u 2 := hS_sub huS
    exact ⟨u, ⟨u, hu, huS, rfl⟩,
      upperHemiMap_projXY_of_apply_two_nonneg (u := ⟨u, by simpa using hu⟩) hpos.le⟩

private lemma projXY_image_eq_preimage_ball {S : Set (Metric.sphere (0 : E3) 1)}
    (hS_sub : S ⊆ {u | 0 < u.1 2}) :
    projXY '' ((↑) '' S) = Metric.ball (0 : E2) 1 ∩ upperHemiMap ⁻¹' ((↑) '' S) := by
  ext w
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨projXY_mem_ball_of_apply_two_pos (hS_sub hu), u, hu, ?_⟩
    exact (upperHemiMap_projXY_of_apply_two_nonneg (hS_sub hu).le).symm
  · rintro ⟨_, u, hu, hwu⟩
    refine ⟨u.1, ⟨u, hu, rfl⟩, ?_⟩
    rw [hwu, projXY_upperHemiMap]

private lemma measurableSet_projXY_image {S : Set (Metric.sphere (0 : E3) 1)}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ {u | 0 < u.1 2}) :
    MeasurableSet (projXY '' ((↑) '' S)) := by
  rw [projXY_image_eq_preimage_ball hS_sub]
  have hS_img : MeasurableSet (((↑) : Metric.sphere (0 : E3) 1 → E3) '' S) :=
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurableSet_image.mpr hS_meas
  exact measurableSet_ball.inter (hS_img.preimage continuous_upperHemiMap.measurable)

/-- Surface measure of any measurable open-upper-hemisphere set `S` equals the planar integral of
`(hemiHeight w)⁻¹` over its `xy`-projection `projXY '' ((↑) '' S)`. -/
theorem toSphere_volume_eq_lintegral_inv_hemiHeight {S : Set (Metric.sphere (0 : E3) 1)}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ {u | 0 < u.1 2}) :
    (volume : Measure E3).toSphere S =
      ∫⁻ w in projXY '' ((↑) '' S), ENNReal.ofReal (hemiHeight w)⁻¹ ∂volume := by
  rw [TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure, finrank_euclideanSpace_fin,
    show (3 : ℕ) - 1 = 2 by rfl,
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).comap_apply]
  conv_lhs => rw [← upperHemiMap_image_projXY hS_sub]
  exact euclideanHausdorffMeasure_upperHemiMap_image (measurableSet_projXY_image hS_meas hS_sub)
    (projXY_image_mem_ball hS_sub)

private noncomputable def ballToUpperSphere (w : Metric.ball (0 : E2) 1) :
    Metric.sphere (0 : E3) 1 :=
  ⟨upperHemiMap w.1, upperHemiMap_mem_sphere (ball_subset_closedBall w.2)⟩

private lemma continuous_ballToUpperSphere : Continuous ballToUpperSphere :=
  (continuous_upperHemiMap.comp continuous_subtype_val).subtype_mk _

private lemma measurableEmbedding_ballToUpperSphere : MeasurableEmbedding ballToUpperSphere := by
  have hopen : IsOpen {u : Metric.sphere (0 : E3) 1 | 0 < u.1 2} :=
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
  let hHomeo : Metric.ball (0 : E2) 1 ≃ₜ {u : Metric.sphere (0 : E3) 1 | 0 < u.1 2} :=
    { toFun := fun w ↦ ⟨ballToUpperSphere w, upperHemiMap_apply_two_pos w.2⟩
      invFun := fun u ↦ ⟨projXY u.1.1, projXY_mem_ball_of_apply_two_pos u.2⟩
      left_inv := fun w ↦ Subtype.ext (projXY_upperHemiMap w.1)
      right_inv := fun u ↦
        Subtype.ext (Subtype.ext (upperHemiMap_projXY_of_apply_two_nonneg u.2.le))
      continuous_toFun := continuous_ballToUpperSphere.subtype_mk _
      continuous_invFun :=
        (continuous_projXY.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _ }
  have hcomp : ballToUpperSphere = Subtype.val ∘ hHomeo := rfl
  rw [hcomp]
  exact hopen.isOpenEmbedding_subtypeVal.measurableEmbedding.comp
    hHomeo.measurableEmbedding

private lemma range_ballToUpperSphere :
    Set.range ballToUpperSphere = {u : Metric.sphere (0 : E3) 1 | 0 < u.1 2} := by
  ext u
  constructor
  · rintro ⟨w, rfl⟩
    exact upperHemiMap_apply_two_pos w.2
  · intro hu
    refine ⟨⟨projXY u.1, projXY_mem_ball_of_apply_two_pos hu⟩, Subtype.ext ?_⟩
    exact upperHemiMap_projXY_of_apply_two_nonneg (le_of_lt hu)

private noncomputable def invHemiBallNNReal (w : Metric.ball (0 : E2) 1) : NNReal :=
  ⟨(hemiHeight w.1)⁻¹, inv_nonneg.mpr (hemiHeight_nonneg w.1)⟩

private lemma measurable_invHemiBallNNReal : Measurable invHemiBallNNReal := by
  refine Continuous.measurable ?_
  refine Continuous.subtype_mk ?_ _
  exact continuous_iff_continuousAt.mpr fun w ↦
    (continuous_hemiHeight.comp continuous_subtype_val).continuousAt.inv₀
      (hemiHeight_pos_of_mem_ball w.2).ne'

private lemma comap_toSphere_eq_withDensity_ball :
    (volume : Measure E3).toSphere.comap ballToUpperSphere =
      ((volume : Measure E2).comap ((↑) : Metric.ball (0 : E2) 1 → E2)).withDensity
        (fun w ↦ (invHemiBallNNReal w : ℝ≥0∞)) := by
  ext B₀ hB₀
  have hemb_ball : MeasurableEmbedding ((↑) : Metric.ball (0 : E2) 1 → E2) :=
    MeasurableEmbedding.subtype_coe measurableSet_ball
  let B : Set E2 := (↑) '' B₀
  have hB_meas : MeasurableSet B := hemb_ball.measurableSet_image.mpr hB₀
  have hB_sub : B ⊆ Metric.ball (0 : E2) 1 := by
    rintro _ ⟨w, _, rfl⟩; exact w.2
  have hS_sub : ballToUpperSphere '' B₀ ⊆ {u : Metric.sphere (0 : E3) 1 | 0 < u.1 2} := by
    rintro _ ⟨w, _, rfl⟩
    exact upperHemiMap_apply_two_pos w.2
  have hS_meas : MeasurableSet (ballToUpperSphere '' B₀) :=
    measurableEmbedding_ballToUpperSphere.measurableSet_image.mpr hB₀
  have hproj_eq : projXY '' ((↑) '' (ballToUpperSphere '' B₀)) = B := by
    rw [Set.image_image, Set.image_image]
    ext x
    simp only [Set.mem_image, ballToUpperSphere, projXY_upperHemiMap, B]
  rw [measurableEmbedding_ballToUpperSphere.comap_apply,
    toSphere_volume_eq_lintegral_inv_hemiHeight hS_meas hS_sub, hproj_eq,
    withDensity_apply _ hB₀]
  have hpre : ((↑) : Metric.ball (0 : E2) 1 → E2) ⁻¹' B = B₀ :=
    Subtype.coe_injective.preimage_image B₀
  have hrestrict : (volume : Measure E2).restrict B =
      (((volume : Measure E2).comap ((↑) : Metric.ball (0 : E2) 1 → E2)).map
        ((↑) : Metric.ball (0 : E2) 1 → E2)).restrict B := by
    rw [hemb_ball.map_comap, Subtype.range_coe_subtype]
    exact (Measure.restrict_restrict_of_subset hB_sub).symm
  have hm_fn : Measurable fun w : E2 ↦ ENNReal.ofReal (hemiHeight w)⁻¹ :=
    (continuous_hemiHeight.measurable.inv).ennreal_ofReal
  calc ∫⁻ w in B, ENNReal.ofReal (hemiHeight w)⁻¹ ∂volume
      = ∫⁻ w in B, ENNReal.ofReal (hemiHeight w)⁻¹
          ∂(((volume : Measure E2).comap ((↑) : Metric.ball (0 : E2) 1 → E2)).map
            ((↑) : Metric.ball (0 : E2) 1 → E2)) := by
        rw [hrestrict]
    _ = ∫⁻ w in B₀, ENNReal.ofReal (hemiHeight w.1)⁻¹
          ∂((volume : Measure E2).comap ((↑) : Metric.ball (0 : E2) 1 → E2)) := by
        rw [setLIntegral_map hB_meas hm_fn hemb_ball.measurable, hpre]
    _ = ∫⁻ w in B₀, (invHemiBallNNReal w : ℝ≥0∞)
          ∂((volume : Measure E2).comap ((↑) : Metric.ball (0 : E2) 1 → E2)) := by
        refine setLIntegral_congr_fun hB₀ fun w _ ↦ ?_
        rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (hemiHeight_nonneg w.1))]
        rfl

private lemma pullback_helper {S : Set (Metric.sphere (0 : E3) 1)}
    (hS_sub : S ⊆ {u | 0 < u.1 2}) :
    let B₀ : Set (Metric.ball (0 : E2) 1) := ballToUpperSphere ⁻¹' S
    let B : Set E2 := projXY '' ((↑) '' S)
    B ⊆ Metric.ball (0 : E2) 1 ∧ ((↑) : Metric.ball (0 : E2) 1 → E2) '' B₀ = B ∧
      ((↑) : Metric.ball (0 : E2) 1 → E2) ⁻¹' B = B₀ := by
  intro B₀ B
  have hB_sub : B ⊆ Metric.ball (0 : E2) 1 := projXY_image_mem_ball hS_sub
  have himg : ((↑) : Metric.ball (0 : E2) 1 → E2) '' B₀ = B := by
    ext w
    simp only [B₀, B, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨w₀, hw₀, rfl⟩
      refine ⟨(ballToUpperSphere w₀ : E3), ⟨ballToUpperSphere w₀, hw₀, rfl⟩,
        projXY_upperHemiMap w₀.1⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hu_pos : 0 < u.1 2 := hS_sub hu
      refine ⟨⟨projXY u.1, projXY_mem_ball_of_apply_two_pos hu_pos⟩, ?_, rfl⟩
      have hbu : ballToUpperSphere ⟨projXY u.1, projXY_mem_ball_of_apply_two_pos hu_pos⟩ = u :=
        Subtype.ext (upperHemiMap_projXY_of_apply_two_nonneg hu_pos.le)
      rwa [hbu]
  refine ⟨hB_sub, himg, ?_⟩
  rw [← himg]
  exact Subtype.coe_injective.preimage_image B₀

/-- Radial clamping `(max 1 ‖w‖)⁻¹ • w` always lands in `Metric.closedBall (0 : E2) 1`. -/
theorem radialClampClosedBall_mem (w : E2) :
    (max (1 : ℝ) ‖w‖)⁻¹ • w ∈ Metric.closedBall (0 : E2) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (le_trans zero_le_one (le_max_left 1 ‖w‖)))]
  have hpos : 0 < max (1 : ℝ) ‖w‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖w‖)
  calc (max (1 : ℝ) ‖w‖)⁻¹ * ‖w‖
      ≤ (max (1 : ℝ) ‖w‖)⁻¹ * max (1 : ℝ) ‖w‖ :=
        mul_le_mul_of_nonneg_left (le_max_right 1 ‖w‖) (inv_nonneg.mpr hpos.le)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

private lemma radialClampClosedBall_of_mem {w : E2} (hw : w ∈ Metric.closedBall (0 : E2) 1) :
    (max (1 : ℝ) ‖w‖)⁻¹ • w = w := by
  rw [mem_closedBall_zero_iff] at hw
  rw [max_eq_left hw, inv_one, one_smul]

/-- Totalized upper-hemisphere map `E2 → sphere (0 : E3) 1`, agreeing with `upperHemiMap` on
`Metric.closedBall (0 : E2) 1` via continuous radial clamping `(max 1 ‖w‖)⁻¹ • w`. -/
def upperHemiSphereMap (w : E2) : Metric.sphere (0 : E3) 1 :=
  ⟨upperHemiMap ((max (1 : ℝ) ‖w‖)⁻¹ • w), upperHemiMap_mem_sphere (radialClampClosedBall_mem w)⟩

/-- Definitional unfolding of `upperHemiSphereMap`. -/
theorem upperHemiSphereMap_def (w : E2) :
    upperHemiSphereMap w =
      ⟨upperHemiMap ((max (1 : ℝ) ‖w‖)⁻¹ • w),
        upperHemiMap_mem_sphere (radialClampClosedBall_mem w)⟩ := rfl

/-- Evaluation of `upperHemiSphereMap` on `Metric.closedBall (0 : E2) 1`. -/
@[simp]
theorem upperHemiSphereMap_of_mem_closedBall {w : E2} (hw : w ∈ Metric.closedBall (0 : E2) 1) :
    upperHemiSphereMap w = ⟨upperHemiMap w, upperHemiMap_mem_sphere hw⟩ := by
  apply Subtype.ext
  change upperHemiMap ((max (1 : ℝ) ‖w‖)⁻¹ • w) = upperHemiMap w
  rw [radialClampClosedBall_of_mem hw]

/-- Ambient `E3` coordinates of `upperHemiSphereMap` on `Metric.closedBall (0 : E2) 1`. -/
@[grind =]
theorem coe_upperHemiSphereMap_of_mem_closedBall {w : E2} (hw : w ∈ Metric.closedBall (0 : E2) 1) :
    (upperHemiSphereMap w : E3) = upperHemiMap w := by
  rw [upperHemiSphereMap_of_mem_closedBall hw]

/-- `upperHemiSphereMap` is a left inverse to `projXY` on the closed upper hemisphere. -/
@[simp]
theorem upperHemiSphereMap_projXY_of_apply_two_nonneg {u : Metric.sphere (0 : E3) 1}
    (hu : 0 ≤ u.1 2) : upperHemiSphereMap (projXY u.1) = u := by
  apply Subtype.ext
  rw [coe_upperHemiSphereMap_of_mem_closedBall (projXY_mem_closedBall u)]
  exact upperHemiMap_projXY_of_apply_two_nonneg hu

private lemma upperHemiSphereMap_eq_ballToUpperSphere (w : Metric.ball (0 : E2) 1) :
    upperHemiSphereMap w.1 = ballToUpperSphere w := by
  rw [upperHemiSphereMap_of_mem_closedBall (ball_subset_closedBall w.2)]
  rfl

/-- Continuity of `upperHemiSphereMap` on `E2`. -/
@[fun_prop]
theorem continuous_upperHemiSphereMap : Continuous upperHemiSphereMap := by
  have hmax : Continuous fun w : E2 ↦ max (1 : ℝ) ‖w‖ :=
    continuous_const.max continuous_norm
  have hne : ∀ w : E2, max (1 : ℝ) ‖w‖ ≠ 0 := fun w ↦
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖w‖)).ne'
  have hclamp : Continuous fun w : E2 ↦ (max (1 : ℝ) ‖w‖)⁻¹ • w :=
    (hmax.inv₀ hne).smul continuous_id
  exact (continuous_upperHemiMap.comp hclamp).subtype_mk _

/-- Continuity of `upperHemiSphereMap` on `Metric.closedBall (0 : E2) 1`. -/
theorem continuousOn_upperHemiSphereMap :
    ContinuousOn upperHemiSphereMap (Metric.closedBall (0 : E2) 1) :=
  continuous_upperHemiSphereMap.continuousOn

/-- Equivalence of `volume.toSphere`-integrability over an open-upper-hemisphere measurable set
`S` and planar Lebesgue integrability over its `xy`-projection `projXY '' ((↑) '' S)`. -/
theorem integrableOn_toSphere_iff_integrableOn_projXY {S : Set (Metric.sphere (0 : E3) 1)}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ {u | 0 < u.1 2})
    (f : Metric.sphere (0 : E3) 1 → ℝ) :
    IntegrableOn f S (volume : Measure E3).toSphere ↔
      IntegrableOn (fun w ↦ (hemiHeight w)⁻¹ * f (upperHemiSphereMap w))
        (projXY '' ((↑) '' S)) volume := by
  let B₀ : Set (Metric.ball (0 : E2) 1) := ballToUpperSphere ⁻¹' S
  let B : Set E2 := projXY '' ((↑) '' S)
  have hhelper := pullback_helper hS_sub
  have hB_sub : B ⊆ Metric.ball (0 : E2) 1 := hhelper.1
  have hpre : ((↑) : Metric.ball (0 : E2) 1 → E2) ⁻¹' B = B₀ := hhelper.2.2
  have hemb_sph := measurableEmbedding_ballToUpperSphere
  have hemb_ball : MeasurableEmbedding ((↑) : Metric.ball (0 : E2) 1 → E2) :=
    MeasurableEmbedding.subtype_coe measurableSet_ball
  have hB₀_meas : MeasurableSet B₀ := hS_meas.preimage hemb_sph.measurable
  have hS_range : S ⊆ Set.range ballToUpperSphere := by
    rwa [range_ballToUpperSphere]
  have hstep1 : IntegrableOn f S (volume : Measure E3).toSphere ↔
      IntegrableOn (f ∘ ballToUpperSphere) B₀
        ((volume : Measure E3).toSphere.comap ballToUpperSphere) := by
    rw [IntegrableOn, ← Measure.restrict_restrict_of_subset hS_range, ← hemb_sph.map_comap]
    exact hemb_sph.integrableOn_map_iff
  have hstep2 :
      IntegrableOn (f ∘ ballToUpperSphere) B₀
          ((volume : Measure E3).toSphere.comap ballToUpperSphere) ↔
        IntegrableOn (fun w ↦ (hemiHeight w.1)⁻¹ * f (upperHemiSphereMap w.1)) B₀
          ((volume : Measure E2).comap ((↑) : Metric.ball (0 : E2) 1 → E2)) := by
    rw [comap_toSphere_eq_withDensity_ball, IntegrableOn, restrict_withDensity hB₀_meas]
    rw [integrable_withDensity_iff_integrable_smul₀ measurable_invHemiBallNNReal.aemeasurable]
    refine integrableOn_congr_fun (fun w _ ↦ ?_) hB₀_meas
    dsimp only [Function.comp_def]
    rw [NNReal.smul_def, smul_eq_mul, upperHemiSphereMap_eq_ballToUpperSphere]
    rfl
  have hstep3 :
      IntegrableOn (fun w ↦ (hemiHeight w.1)⁻¹ * f (upperHemiSphereMap w.1)) B₀
          ((volume : Measure E2).comap ((↑) : Metric.ball (0 : E2) 1 → E2)) ↔
        IntegrableOn (fun w ↦ (hemiHeight w)⁻¹ * f (upperHemiSphereMap w)) B volume := by
    have hcomp := hemb_ball.integrableOn_map_iff
      (f := fun w ↦ (hemiHeight w)⁻¹ * f (upperHemiSphereMap w))
      (μ := (volume : Measure E2).comap ((↑) : Metric.ball (0 : E2) 1 → E2)) (s := B)
    have hmap : Measure.map ((↑) : Metric.ball (0 : E2) 1 → E2)
        ((volume : Measure E2).comap ((↑) : Metric.ball (0 : E2) 1 → E2)) =
        (volume : Measure E2).restrict (Metric.ball (0 : E2) 1) := by
      rw [hemb_ball.map_comap, Subtype.range_coe_subtype]
      rfl
    rw [IntegrableOn, hmap, Measure.restrict_restrict_of_subset hB_sub, hpre] at hcomp
    exact hcomp.symm
  exact hstep1.trans (hstep2.trans hstep3)

/-- Equivalence of `2`-dimensional Euclidean Hausdorff integrability on `((↑) '' S) ⊆ E3` and
`volume.toSphere`-integrability on `S ⊆ S²`. -/
theorem integrableOn_euclideanHausdorffMeasure_iff_toSphere
    (S : Set (Metric.sphere (0 : E3) 1)) (f : E3 → ℝ) :
    IntegrableOn f (((↑) : Metric.sphere (0 : E3) 1 → E3) '' S) (μHE[2] : Measure E3) ↔
      IntegrableOn (fun u : Metric.sphere (0 : E3) 1 ↦ f u.1) S
        (volume : Measure E3).toSphere := by
  have hemb : MeasurableEmbedding ((↑) : Metric.sphere (0 : E3) 1 → E3) :=
    MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  have hsub : ((↑) : Metric.sphere (0 : E3) 1 → E3) '' S ⊆ Metric.sphere (0 : E3) 1 := by
    rintro _ ⟨u, _, rfl⟩; exact u.2
  have hsph : (μHE[2] : Measure E3).restrict (Metric.sphere (0 : E3) 1) =
      (volume : Measure E3).toSphere.map (↑) := by
    simpa [finrank_euclideanSpace_fin] using
      (TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := E3))
  rw [IntegrableOn, ← Measure.restrict_restrict_of_subset hsub, hsph]
  simpa [IntegrableOn, Function.comp_def, Subtype.coe_injective.preimage_image] using
    hemb.integrableOn_map_iff (μ := (volume : Measure E3).toSphere)
      (f := f) (s := ((↑) : Metric.sphere (0 : E3) 1 → E3) '' S)

/-- Equality between the `2`-dimensional Euclidean Hausdorff set integral on `((↑) '' S)` and the
`volume.toSphere` set integral on `S`. -/
theorem setIntegral_euclideanHausdorffMeasure_eq_toSphere
    (S : Set (Metric.sphere (0 : E3) 1)) (f : E3 → ℝ) :
    ∫ x in ((↑) : Metric.sphere (0 : E3) 1 → E3) '' S, f x ∂(μHE[2] : Measure E3) =
      ∫ u in S, f u.1 ∂(volume : Measure E3).toSphere := by
  have hemb : MeasurableEmbedding ((↑) : Metric.sphere (0 : E3) 1 → E3) :=
    MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  have hsub : ((↑) : Metric.sphere (0 : E3) 1 → E3) '' S ⊆ Metric.sphere (0 : E3) 1 := by
    rintro _ ⟨u, _, rfl⟩; exact u.2
  have hsph : (μHE[2] : Measure E3).restrict (Metric.sphere (0 : E3) 1) =
      (volume : Measure E3).toSphere.map (↑) := by
    simpa [finrank_euclideanSpace_fin] using
      (TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := E3))
  rw [← Measure.restrict_restrict_of_subset hsub, hsph]
  change ∫ x in ((↑) : Metric.sphere (0 : E3) 1 → E3) '' S, f x
      ∂((volume : Measure E3).toSphere.map (↑)) = _
  rw [hemb.setIntegral_map, Subtype.coe_injective.preimage_image]

/-- **Upper-hemisphere surface integral pullback**: for any measurable open-upper-hemisphere subset
`S ⊆ {u | 0 < u.1 2}`, the spherical surface integral of `f` over `S` equals the planar Lebesgue
integral of `(hemiHeight w)⁻¹ * f (upperHemiSphereMap w)` over `projXY '' ((↑) '' S)`. -/
theorem setIntegral_toSphere_eq_setIntegral_projXY {S : Set (Metric.sphere (0 : E3) 1)}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ {u | 0 < u.1 2})
    (f : Metric.sphere (0 : E3) 1 → ℝ) :
    ∫ u in S, f u ∂(volume : Measure E3).toSphere =
      ∫ w in projXY '' ((↑) '' S), (hemiHeight w)⁻¹ * f (upperHemiSphereMap w) ∂volume := by
  let B₀ : Set (Metric.ball (0 : E2) 1) := ballToUpperSphere ⁻¹' S
  let B : Set E2 := projXY '' ((↑) '' S)
  have hhelper := pullback_helper hS_sub
  have hB_sub : B ⊆ Metric.ball (0 : E2) 1 := hhelper.1
  have hpre : ((↑) : Metric.ball (0 : E2) 1 → E2) ⁻¹' B = B₀ := hhelper.2.2
  have hemb_sph := measurableEmbedding_ballToUpperSphere
  have hemb_ball : MeasurableEmbedding ((↑) : Metric.ball (0 : E2) 1 → E2) :=
    MeasurableEmbedding.subtype_coe measurableSet_ball
  have hB₀_meas : MeasurableSet B₀ := hS_meas.preimage hemb_sph.measurable
  have hS_range : S ⊆ Set.range ballToUpperSphere := by
    rwa [range_ballToUpperSphere]
  calc ∫ u in S, f u ∂(volume : Measure E3).toSphere
      = ∫ u in S, f u ∂((volume : Measure E3).toSphere.restrict (Set.range ballToUpperSphere)) := by
        rw [← Measure.restrict_restrict_of_subset hS_range]
    _ = ∫ u in S, f u ∂(Measure.map ballToUpperSphere
          ((volume : Measure E3).toSphere.comap ballToUpperSphere)) := by
        rw [hemb_sph.map_comap]
    _ = ∫ w in B₀, f (ballToUpperSphere w)
          ∂((volume : Measure E3).toSphere.comap ballToUpperSphere) := by
        exact hemb_sph.setIntegral_map f S
    _ = ∫ w in B₀, f (ballToUpperSphere w)
          ∂(((volume : Measure E2).comap ((↑) : Metric.ball (0 : E2) 1 → E2)).withDensity
            (fun w ↦ (invHemiBallNNReal w : ℝ≥0∞))) := by
        rw [comap_toSphere_eq_withDensity_ball]
    _ = ∫ w in B₀, (invHemiBallNNReal w : ℝ) • f (ballToUpperSphere w)
          ∂((volume : Measure E2).comap ((↑) : Metric.ball (0 : E2) 1 → E2)) := by
        exact setIntegral_withDensity_eq_setIntegral_smul
          measurable_invHemiBallNNReal (f ∘ ballToUpperSphere) hB₀_meas
    _ = ∫ w in B₀, (hemiHeight w.1)⁻¹ * f (upperHemiSphereMap w.1)
          ∂((volume : Measure E2).comap ((↑) : Metric.ball (0 : E2) 1 → E2)) := by
        refine setIntegral_congr_fun hB₀_meas fun w _ ↦ ?_
        rw [smul_eq_mul, upperHemiSphereMap_eq_ballToUpperSphere]
        rfl
    _ = ∫ w in B, (hemiHeight w)⁻¹ * f (upperHemiSphereMap w)
          ∂(Measure.map ((↑) : Metric.ball (0 : E2) 1 → E2)
            ((volume : Measure E2).comap ((↑) : Metric.ball (0 : E2) 1 → E2))) := by
        rw [hemb_ball.setIntegral_map, hpre]
    _ = ∫ w in B, (hemiHeight w)⁻¹ * f (upperHemiSphereMap w) ∂volume := by
        have hmap : Measure.map ((↑) : Metric.ball (0 : E2) 1 → E2)
            ((volume : Measure E2).comap ((↑) : Metric.ball (0 : E2) 1 → E2)) =
            (volume : Measure E2).restrict (Metric.ball (0 : E2) 1) := by
          rw [hemb_ball.map_comap, Subtype.range_coe_subtype]
          rfl
        change ∫ w, _ ∂((Measure.map _ _).restrict B) = _
        rw [hmap, Measure.restrict_restrict_of_subset hB_sub]

private noncomputable def e2EquivProd : E2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma e2EquivProd_apply (w : E2) : e2EquivProd w = (w 0, w 1) := rfl

private lemma e2EquivProd_symm_apply (p : ℝ × ℝ) :
    e2EquivProd.symm p = WithLp.toLp 2 ![p.1, p.2] := by
  ext i
  fin_cases i <;> rfl

private lemma measurePreserving_e2EquivProd :
    MeasurePreserving e2EquivProd (volume : Measure E2) (volume : Measure (ℝ × ℝ)) :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

/-- Coordinate `(x, y) ∈ ℝ × ℝ` version of the upper-hemisphere surface integral pullback:
`∫ u in S, f u ∂toSphere = ∫ p in (x ↦ (x 0, x 1)) '' ((↑) '' S), (√(1 - x² - y²))⁻¹ * f (...)`.
-/
theorem setIntegral_toSphere_eq_setIntegral_prod_coords {S : Set (Metric.sphere (0 : E3) 1)}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ {u | 0 < u.1 2})
    (f : Metric.sphere (0 : E3) 1 → ℝ) :
    ∫ u in S, f u ∂(volume : Measure E3).toSphere =
      ∫ p in (fun x : E3 ↦ (x 0, x 1)) '' ((↑) '' S),
        (Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2))⁻¹ *
          f (upperHemiSphereMap (WithLp.toLp 2 ![p.1, p.2])) ∂volume := by
  rw [setIntegral_toSphere_eq_setIntegral_projXY hS_meas hS_sub]
  let P : Set (ℝ × ℝ) := (fun x : E3 ↦ (x 0, x 1)) '' ((↑) '' S)
  have hpre : e2EquivProd ⁻¹' P = projXY '' ((↑) '' S) := by
    ext w
    simp only [P, Set.mem_preimage, Set.mem_image, e2EquivProd_apply, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨u, hu, huS, rfl⟩, hcoord⟩
      refine ⟨u, ⟨u, hu, huS, rfl⟩, ?_⟩
      ext i
      fin_cases i
      · exact congrArg Prod.fst hcoord
      · exact congrArg Prod.snd hcoord
    · rintro ⟨_, ⟨u, hu, huS, rfl⟩, rfl⟩
      exact ⟨u, ⟨u, hu, huS, rfl⟩, rfl⟩
  have hP_meas : MeasurableSet P := by
    have hB_meas : MeasurableSet (projXY '' ((↑) '' S)) :=
      measurableSet_projXY_image hS_meas hS_sub
    have himg : e2EquivProd '' (projXY '' ((↑) '' S)) = P := by
      rw [← hpre, e2EquivProd.image_preimage]
    rw [← himg]
    exact e2EquivProd.measurableEmbedding.measurableSet_image.mpr hB_meas
  have heq_map := measurePreserving_e2EquivProd.setIntegral_preimage_emb
    e2EquivProd.measurableEmbedding
    (fun p : ℝ × ℝ ↦ (Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2))⁻¹ *
      f (upperHemiSphereMap (WithLp.toLp 2 ![p.1, p.2]))) P
  rw [hpre] at heq_map
  rw [← heq_map]
  refine setIntegral_congr_fun (measurableSet_projXY_image hS_meas hS_sub) fun w _ ↦ ?_
  rw [e2EquivProd_apply, hemiHeight_eq_sqrt_coords]
  have hw_eq : WithLp.toLp 2 ![w 0, w 1] = w := by ext i; fin_cases i <;> rfl
  rw [hw_eq]

/-- Ambient `E3 → ℝ` version of `setIntegral_toSphere_eq_setIntegral_prod_coords` displaying
`f (x, y, √(1 - x² - y²)) / √(1 - x² - y²)` explicitly. -/
theorem setIntegral_toSphere_eq_setIntegral_prod_coords_ambient
    {S : Set (Metric.sphere (0 : E3) 1)} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ {u | 0 < u.1 2}) (f : E3 → ℝ) :
    ∫ u in S, f u.1 ∂(volume : Measure E3).toSphere =
      ∫ p in (fun x : E3 ↦ (x 0, x 1)) '' ((↑) '' S),
        (Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2))⁻¹ *
          f (WithLp.toLp 2 ![p.1, p.2, Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)]) ∂volume := by
  rw [setIntegral_toSphere_eq_setIntegral_prod_coords hS_meas hS_sub fun u ↦ f u.1]
  have hP_meas : MeasurableSet ((fun x : E3 ↦ (x 0, x 1)) '' ((↑) '' S)) := by
    have himg : e2EquivProd '' (projXY '' ((↑) '' S)) =
        (fun x : E3 ↦ (x 0, x 1)) '' ((↑) '' S) := by
      ext p
      simp only [Set.mem_image, e2EquivProd_apply]
      constructor
      · rintro ⟨w, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
        exact ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨projXY u.1, ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
    rw [← himg]
    exact e2EquivProd.measurableEmbedding.measurableSet_image.mpr
      (measurableSet_projXY_image hS_meas hS_sub)
  refine setIntegral_congr_fun hP_meas fun p hp ↦ ?_
  rcases hp with ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  have hball : WithLp.toLp 2 ![u.1 0, u.1 1] ∈ Metric.closedBall (0 : E2) 1 := by
    have hp_eq : WithLp.toLp 2 ![u.1 0, u.1 1] = projXY u.1 := by ext i; fin_cases i <;> rfl
    rw [hp_eq]
    exact projXY_mem_closedBall u
  rw [coe_upperHemiSphereMap_of_mem_closedBall hball, upperHemiMap_def]
  have hsqrt : hemiHeight (WithLp.toLp 2 ![u.1 0, u.1 1]) = Real.sqrt (1 - u.1 0 ^ 2 - u.1 1 ^ 2) :=
    hemiHeight_eq_sqrt_coords _
  rw [hsqrt]
  rfl

end Pullback

end Papers.arxiv_2403_05733

end
