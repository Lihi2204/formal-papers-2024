module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Francisco J.
   Cruz-Zamorano, Luis Rodríguez-Piazza, "Examples in Discrete Iteration of Arbitrary Intervals
   of Slopes", arXiv:2411.11975, https://arxiv.org/abs/2411.11975v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11975.Basic
public import Papers.arxiv_2411_11975.SeriesConstruction

import Papers.arxiv_2411_11975.FullInterval
import Papers.arxiv_2411_11975.OrbitSlopes
import Papers.arxiv_2411_11975.ParabolicCriteria

/-!
# Explicit Arbitrary-Slope Examples and Main Realizability Theorem

Sections 1 and 2 main results:

1. **Conjugated Self-Map**:
   `conjugatedSlopeMap a b P z = ξ * perturbedIdMap P (conj ξ * z)` where
   `θ = (b - a) / 2`, `φ = a + θ`, and `ξ = exp (i * φ)`.
2. **Boundary Continuity, Boundedness, and Parabolicity**:
   - `differentiableOn_conjugatedSlopeMap_sub_id_open` and
     `continuousOn_conjugatedSlopeMap_sub_id`,
   - `norm_conjugatedSlopeMap_sub_id_le`,
   - `isUHPParabolic_conjugatedSlopeMap` and `hasDenjoyWolffInfty_conjugatedSlopeMap`.
3. **Explicit Examples with Arbitrary Non-Degenerate Slope Interval**::
   `conjugatedSlopeMap_properties` and `exists_arbitrary_slope_example`, proving that for every
   `0 ≤ a < b ≤ π` with `[a, b] ≠ [0, π]`, the map `conjugatedSlopeMap a b P` is a parabolic
   self-map of `ℍ` of zero hyperbolic step with Denjoy–Wolff point `∞` and `Slope[f, z] = [a, b]`
   for all `z ∈ ℍ`.
4. **Full Realizability Theorem**:
   `exists_parabolic_zeroStep_slopeSet_Icc`, proving that every compact subinterval
   `[a, b] ⊆ [0, π]` (`0 ≤ a ≤ b ≤ π`) is realized as `Slope[f, z]` for a parabolic self-map
   `f : ℍ → ℍ` of zero hyperbolic step with Denjoy–Wolff point `∞`.

## Main declarations

* `Papers.arxiv_2411_11975.conjugatedSlopeMap`,
  `Papers.arxiv_2411_11975.conjugatedSlopeMap_def`,
  `Papers.arxiv_2411_11975.conjugatedSlopeMap_sub_id`,
  `Papers.arxiv_2411_11975.iterate_conjugatedSlopeMap`.
* `Papers.arxiv_2411_11975.isUHPSelfMap_conjugatedSlopeMap`,
  `Papers.arxiv_2411_11975.continuousOn_conjugatedSlopeMap_sub_id`,
  `Papers.arxiv_2411_11975.norm_conjugatedSlopeMap_sub_id_le`,
  `Papers.arxiv_2411_11975.im_conjugatedSlopeMap_sub_id_pos`,
  `Papers.arxiv_2411_11975.isUHPParabolic_conjugatedSlopeMap`,
  `Papers.arxiv_2411_11975.hasDenjoyWolffInfty_conjugatedSlopeMap`.
* `Papers.arxiv_2411_11975.conjugatedSlopeMap_properties`,
  `Papers.arxiv_2411_11975.exists_arbitrary_slope_example`.
* `Papers.arxiv_2411_11975.exists_parabolic_zeroStep_slopeSet_Icc`.

## Source correspondence

* Section 1 (`arXiv:2411.11975v1`): `\label{thm:arbitrary-slope}`.
* Section 2 (`arXiv:2411.11975v1`): `\label{eq:p-is-bounded}`, and
  `\label{thm:arbitrary-slope-examples}`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate Real UpperHalfPlane

namespace Papers.arxiv_2411_11975

/-! ### Conjugated Self-Map and Algebraic Identities -/

/-- The conjugated self-map `f(z) = ξ * F(conj ξ * z)` on `ℍ` associated to parameters
`P : SlopeSeriesParams θ` (typically `θ = (b - a) / 2`), where `ξ = exp (i * (a + (b - a) / 2))`. -/
def conjugatedSlopeMap (a b : ℝ) {θ : ℝ} (P : SlopeSeriesParams θ) (z : ℂ) : ℂ :=
  let ξ : ℂ := Complex.exp (Complex.I * (((a + (b - a) / 2 : ℝ) : ℂ)))
  ξ * perturbedIdMap P (starRingEnd ℂ ξ * z)

/-- Unfolding lemma for `conjugatedSlopeMap`. -/
theorem conjugatedSlopeMap_def (a b : ℝ) {θ : ℝ} (P : SlopeSeriesParams θ) (z : ℂ) :
    conjugatedSlopeMap a b P z =
      let ξ : ℂ := Complex.exp (Complex.I * (((a + (b - a) / 2 : ℝ) : ℂ)))
      ξ * perturbedIdMap P (starRingEnd ℂ ξ * z) := by rfl

/-- Step identity `f(z) - z = ξ * p(conj ξ * z)` for `conjugatedSlopeMap`. -/
theorem conjugatedSlopeMap_sub_id (a b : ℝ) {θ : ℝ} (P : SlopeSeriesParams θ) (z : ℂ) :
    conjugatedSlopeMap a b P z - z =
      let ξ : ℂ := Complex.exp (Complex.I * (((a + (b - a) / 2 : ℝ) : ℂ)))
      ξ * seriesMap P (starRingEnd ℂ ξ * z) := by
  dsimp only [conjugatedSlopeMap]
  set ξ : ℂ := Complex.exp (Complex.I * (((a + (b - a) / 2 : ℝ) : ℂ)))
  have hξ : ξ * starRingEnd ℂ ξ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal]
    norm_num
  rw [perturbedIdMap_def, mul_add, ← mul_assoc, hξ, one_mul]
  ring

/-- Iteration compatibility `f^[n](z) = ξ * F^[n](conj ξ * z)` for `conjugatedSlopeMap`. -/
theorem iterate_conjugatedSlopeMap (a b : ℝ) {θ : ℝ} (P : SlopeSeriesParams θ) (n : ℕ) (z : ℂ) :
    (conjugatedSlopeMap a b P)^[n] z =
      let ξ : ℂ := Complex.exp (Complex.I * (((a + (b - a) / 2 : ℝ) : ℂ)))
      ξ * (perturbedIdMap P)^[n] (starRingEnd ℂ ξ * z) := by
  dsimp only
  set ξ : ℂ := Complex.exp (Complex.I * (((a + (b - a) / 2 : ℝ) : ℂ)))
  have hξ1 : ξ * starRingEnd ℂ ξ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal]
    norm_num
  have hξ2 : starRingEnd ℂ ξ * ξ = 1 := by
    rw [Complex.conj_mul', Complex.norm_exp_I_mul_ofReal]
    norm_num
  induction n with
  | zero =>
      change z = ξ * (starRingEnd ℂ ξ * z)
      rw [← mul_assoc, hξ1, one_mul]
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, conjugatedSlopeMap_def]
      dsimp only
      rw [← mul_assoc (starRingEnd ℂ ξ) ξ, hξ2, one_mul]

/-! ### Angle Bounds, Boundary Continuity, and Parabolicity -/

private lemma half_sub_mem_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi)
    (hne : ¬(a = 0 ∧ b = Real.pi)) :
    (b - a) / 2 ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
  refine ⟨by linarith, ?_⟩
  have hlt : b - a < Real.pi := by
    by_contra hge
    push Not at hge
    exact hne ⟨by linarith, by linarith⟩
  linarith

private lemma add_half_sub_mem_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) :
    a + (b - a) / 2 ∈ Ioo (0 : ℝ) Real.pi :=
  ⟨by linarith, by linarith⟩

private lemma closure_upperHalfPlaneSet_subset_im_nonneg :
    closure UpperHalfPlane.upperHalfPlaneSet ⊆ {z : ℂ | 0 ≤ z.im} :=
  closure_minimal (fun _ hz ↦ (le_of_lt hz : (0 : ℝ) ≤ _))
    (isClosed_le continuous_const Complex.continuous_im)

/-- `conjugatedSlopeMap a b P z - z` is holomorphic on an open neighborhood of `closure ℍ`. -/
theorem differentiableOn_conjugatedSlopeMap_sub_id_open {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) (hne : ¬(a = 0 ∧ b = Real.pi))
    (P : SlopeSeriesParams ((b - a) / 2)) :
    ∃ U : Set ℂ, IsOpen U ∧ closure UpperHalfPlane.upperHalfPlaneSet ⊆ U ∧
      DifferentiableOn ℂ (fun z ↦ conjugatedSlopeMap a b P z - z) U := by
  have hθ := half_sub_mem_Ioo ha hab hb hne
  have hφ := add_half_sub_mem_Ioo ha hab hb
  set φ : ℝ := a + (b - a) / 2
  set ξ : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  let U : Set ℂ := {z : ℂ | starRingEnd ℂ ξ * z + (P.γ 0 : ℂ) ∈ Complex.slitPlane}
  refine ⟨U, ?_, ?_, ?_⟩
  · exact Complex.isOpen_slitPlane.preimage
      ((continuous_const.mul continuous_id).add continuous_const)
  · intro z hz
    have hzim : 0 ≤ z.im := closure_upperHalfPlaneSet_subset_im_nonneg hz
    apply rotatedHalfPlane_subset_slitPlane hφ
    rw [mem_rotatedHalfPlane_iff]
    have hξ : ξ * starRingEnd ℂ ξ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal]
      norm_num
    have hexp_im : (ξ * (P.γ 0 : ℂ)).im = P.γ 0 * Real.sin φ := by
      have h1 : ξ = Complex.exp ((φ : ℂ) * Complex.I) := by
        dsimp only [ξ]; rw [mul_comm]
      rw [h1, mul_comm, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
    have hrew : ξ * (starRingEnd ℂ ξ * z + (P.γ 0 : ℂ)) = z + ξ * (P.γ 0 : ℂ) := by
      rw [mul_add, ← mul_assoc, hξ, one_mul]
    rw [hrew, add_im, hexp_im]
    have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
    have hγ0 : 0 < P.γ 0 := P.γ_pos 0
    positivity
  · have hfn : (fun z ↦ conjugatedSlopeMap a b P z - z) =
        fun z ↦ ξ * seriesMap P (starRingEnd ℂ ξ * z) := by
      ext z; exact conjugatedSlopeMap_sub_id a b P z
    rw [hfn]
    refine (differentiableOn_const ξ).mul ?_
    exact (differentiableOn_seriesMap_slitPlane_shifted hθ P).comp
      ((differentiableOn_const (starRingEnd ℂ ξ)).mul differentiableOn_id)
      (fun z hz ↦ hz)

/-- `conjugatedSlopeMap a b P z - z` is continuous on `closure ℍ`. -/
theorem continuousOn_conjugatedSlopeMap_sub_id {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) (hne : ¬(a = 0 ∧ b = Real.pi))
    (P : SlopeSeriesParams ((b - a) / 2)) :
    ContinuousOn (fun z ↦ conjugatedSlopeMap a b P z - z)
      (closure UpperHalfPlane.upperHalfPlaneSet) := by
  obtain ⟨U, _, hsub, hdiff⟩ := differentiableOn_conjugatedSlopeMap_sub_id_open ha hab hb hne P
  exact hdiff.continuousOn.mono hsub

/-- On `ℍ`, `(conjugatedSlopeMap a b P z - z).im > 0`. -/
theorem im_conjugatedSlopeMap_sub_id_pos {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) (hne : ¬(a = 0 ∧ b = Real.pi))
    (P : SlopeSeriesParams ((b - a) / 2))
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    0 < (conjugatedSlopeMap a b P z - z).im := by
  have hθ := half_sub_mem_Ioo ha hab hb hne
  have hφ := add_half_sub_mem_Ioo ha hab hb
  have hsub := openCone_subset_rotatedHalfPlane ha hab hb hθ.2
  set φ : ℝ := a + (b - a) / 2
  set ξ : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have hξ : ξ * starRingEnd ℂ ξ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal]
    norm_num
  have hw_rot : starRingEnd ℂ ξ * z ∈ rotatedHalfPlane φ := by
    rw [mem_rotatedHalfPlane_iff, ← mul_assoc, hξ, one_mul]
    exact hz
  have hw_slit : starRingEnd ℂ ξ * z ∈ Complex.slitPlane :=
    rotatedHalfPlane_subset_slitPlane hφ hw_rot
  have hp_cone : seriesMap P (starRingEnd ℂ ξ * z) ∈ openCone ((b - a) / 2) :=
    seriesMap_mapsTo_openCone hθ P hw_slit
  have hp_rot : seriesMap P (starRingEnd ℂ ξ * z) ∈ rotatedHalfPlane φ := hsub hp_cone
  rw [conjugatedSlopeMap_sub_id]
  exact mem_rotatedHalfPlane_iff.mp hp_rot

/-- Uniform bound on `‖conjugatedSlopeMap a b P z - z‖` on `closure ℍ`. -/
theorem norm_conjugatedSlopeMap_sub_id_le {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) (hne : ¬(a = 0 ∧ b = Real.pi))
    (P : SlopeSeriesParams ((b - a) / 2))
    {z : ℂ} (hz : z ∈ closure UpperHalfPlane.upperHalfPlaneSet) :
    ‖conjugatedSlopeMap a b P z - z‖ ≤
      (Real.sin (a + (b - a) / 2))⁻¹ * ∑' k, P.a k / P.γ k ^ P.ε k := by
  have hθ := half_sub_mem_Ioo ha hab hb hne
  have hφ := add_half_sub_mem_Ioo ha hab hb
  set φ : ℝ := a + (b - a) / 2
  set ξ : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have hξ : ξ * starRingEnd ℂ ξ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal]
    norm_num
  have him : 0 ≤ (ξ * (starRingEnd ℂ ξ * z)).im := by
    rw [← mul_assoc, hξ, one_mul]
    exact closure_upperHalfPlaneSet_subset_im_nonneg hz
  rw [conjugatedSlopeMap_sub_id]
  dsimp only
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact norm_seriesMap_le_of_im_rot_nonneg hθ hφ P him

/-- `conjugatedSlopeMap a b P` is a holomorphic self-map of `ℍ`. -/
theorem isUHPSelfMap_conjugatedSlopeMap {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) (hne : ¬(a = 0 ∧ b = Real.pi))
    (P : SlopeSeriesParams ((b - a) / 2)) :
    IsUHPSelfMap (conjugatedSlopeMap a b P) := by
  obtain ⟨U, _, hsub, hdiff⟩ := differentiableOn_conjugatedSlopeMap_sub_id_open ha hab hb hne P
  rw [isUHPSelfMap_iff]
  refine ⟨?_, ?_⟩
  · have hfn : conjugatedSlopeMap a b P =
        fun z ↦ z + (conjugatedSlopeMap a b P z - z) := by
      ext z; ring
    rw [hfn]
    exact differentiableOn_id.add (hdiff.mono (subset_closure.trans hsub))
  · intro z hz
    change 0 < (conjugatedSlopeMap a b P z).im
    have him := im_conjugatedSlopeMap_sub_id_pos ha hab hb hne P hz
    rw [sub_im] at him
    linarith [show 0 < z.im from hz]

/-- `conjugatedSlopeMap a b P` is parabolic with Denjoy–Wolff point `∞`. -/
theorem isUHPParabolic_conjugatedSlopeMap {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) (hne : ¬(a = 0 ∧ b = Real.pi))
    (P : SlopeSeriesParams ((b - a) / 2)) :
    IsUHPParabolic (conjugatedSlopeMap a b P) := by
  refine isUHPParabolic_of_bounded_im_pos
    (isUHPSelfMap_conjugatedSlopeMap ha hab hb hne P)
    (fun z hz ↦ im_conjugatedSlopeMap_sub_id_pos ha hab hb hne P hz)
    ⟨(Real.sin (a + (b - a) / 2))⁻¹ * ∑' k, P.a k / P.γ k ^ P.ε k, fun z hz ↦
      norm_conjugatedSlopeMap_sub_id_le ha hab hb hne P (subset_closure hz)⟩

/-- `conjugatedSlopeMap a b P` has Denjoy–Wolff point `∞`. -/
theorem hasDenjoyWolffInfty_conjugatedSlopeMap {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) (hne : ¬(a = 0 ∧ b = Real.pi))
    (P : SlopeSeriesParams ((b - a) / 2)) :
    HasDenjoyWolffInfty (conjugatedSlopeMap a b P) :=
  hasDenjoyWolffInfty_of_isUHPParabolic (isUHPParabolic_conjugatedSlopeMap ha hab hb hne P)

/-! ### Slope Set Computation and Theorem 2.6 -/

private lemma arg_exp_I_mul_mul_of_mem_openCone {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi)
    {w : ℂ} (hw : w ∈ openCone ((b - a) / 2)) :
    Complex.arg (Complex.exp (Complex.I * (((a + (b - a) / 2 : ℝ) : ℂ))) * w) =
      (a + (b - a) / 2) + Complex.arg w := by
  set θ : ℝ := (b - a) / 2
  set φ : ℝ := a + θ
  set ξ : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have hφ : φ ∈ Ioo (0 : ℝ) Real.pi := add_half_sub_mem_Ioo ha hab hb
  rw [mem_openCone_iff] at hw
  have hξ_arg : Complex.arg ξ = φ := by
    have h1 : ξ = Complex.exp ((φ : ℂ) * Complex.I) := by
      dsimp only [ξ]; rw [mul_comm]
    rw [h1, Complex.arg_exp_mul_I]
    exact Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr ⟨by linarith [hφ.1, Real.pi_pos], hφ.2.le⟩
  have hsum_Ioo : φ + Complex.arg w ∈ Ioo a b := by
    have h1 := hw.2.1
    have h2 := hw.2.2
    constructor <;> dsimp only [φ, θ] at * <;> linarith
  have hsum_Ioc : φ + Complex.arg w ∈ Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [hsum_Ioo.1, ha, Real.pi_pos], by linarith [hsum_Ioo.2, hb]⟩
  have hangle : ((Complex.arg (ξ * w) : ℝ) : Real.Angle) =
      (((φ + Complex.arg w : ℝ) : Real.Angle)) := by
    rw [Complex.arg_mul_coe_angle (Complex.exp_ne_zero _) hw.1, hξ_arg, ← Real.Angle.coe_add]
  have htoReal := congrArg Real.Angle.toReal hangle
  rwa [Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr (Complex.arg_mem_Ioc _),
    Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hsum_Ioc] at htoReal

/-- Full dynamical characterization of `conjugatedSlopeMap a b P` for any parameter sequence `P`
satisfying `HasSmallArgCond P`: it is a parabolic self-map of `ℍ` of zero hyperbolic step with
Denjoy–Wolff point `∞` and `Slope[f, z] = [a, b]` for all `z ∈ ℍ`. -/
theorem conjugatedSlopeMap_properties {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) (hne : ¬(a = 0 ∧ b = Real.pi))
    (P : SlopeSeriesParams ((b - a) / 2)) (hsmall : HasSmallArgCond P) :
    HasDenjoyWolffInfty (conjugatedSlopeMap a b P) ∧
      IsUHPParabolic (conjugatedSlopeMap a b P) ∧
      IsZeroHyperbolicStep (conjugatedSlopeMap a b P) ∧
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
        slopeSet (conjugatedSlopeMap a b P) z = Icc a b := by
  have hθ := half_sub_mem_Ioo ha hab hb hne
  have hφ := add_half_sub_mem_Ioo ha hab hb
  have hself := isUHPSelfMap_conjugatedSlopeMap ha hab hb hne P
  have hpar := isUHPParabolic_conjugatedSlopeMap ha hab hb hne P
  have hdw := hasDenjoyWolffInfty_conjugatedSlopeMap ha hab hb hne P
  have hbdd : ∃ M : ℝ, ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      ‖conjugatedSlopeMap a b P z - z‖ ≤ M :=
    ⟨(Real.sin (a + (b - a) / 2))⁻¹ * ∑' k, P.a k / P.γ k ^ P.ε k, fun z hz ↦
      norm_conjugatedSlopeMap_sub_id_le ha hab hb hne P (subset_closure hz)⟩
  set φ : ℝ := a + (b - a) / 2
  set ξ : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have hξ : starRingEnd ℂ ξ * ξ = 1 := by
    rw [Complex.conj_mul', Complex.norm_exp_I_mul_ofReal]
    norm_num
  let z₀ : ℂ := ξ * ((P.γ 0 / 2 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < z₀.im
    have h1 : ξ = Complex.exp ((φ : ℂ) * Complex.I) := by
      dsimp only [ξ]; rw [mul_comm]
    dsimp only [z₀]
    rw [h1, mul_comm, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
    have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
    have hγ0 : 0 < P.γ 0 := P.γ_pos 0
    positivity
  let w : ℕ → ℂ := fun n ↦ (perturbedIdMap P)^[n] ((P.γ 0 / 2 : ℝ) : ℂ)
  have hw_cone : ∀ n : ℕ, w n ∈ openCone ((b - a) / 2) := orbit_mem_openCone hθ P
  have hf_it : ∀ n : ℕ, (conjugatedSlopeMap a b P)^[n] z₀ = ξ * w n := by
    intro n
    rw [iterate_conjugatedSlopeMap]
    dsimp only [z₀, w]
    rw [← mul_assoc (starRingEnd ℂ ξ) ξ, hξ, one_mul]
  have harg_it : ∀ n : ℕ,
      Complex.arg ((conjugatedSlopeMap a b P)^[n] z₀) = φ + Complex.arg (w n) := by
    intro n
    rw [hf_it n]
    exact arg_exp_I_mul_mul_of_mem_openCone ha hab hb (hw_cone n)
  have harg_mem_Icc : ∀ n : ℕ, Complex.arg ((conjugatedSlopeMap a b P)^[n] z₀) ∈ Icc a b := by
    intro n
    rw [harg_it n]
    have hw := (mem_openCone_iff.mp (hw_cone n)).2
    constructor <;> dsimp only [φ] <;> linarith [hw.1, hw.2]
  obtain ⟨⟨nseq, hnseq_mono, hnseq_lim⟩, ⟨mseq, hmseq_mono, hmseq_lim⟩⟩ :=
    exists_subseq_arg_tendsto_pm_theta hθ P hsmall
  have hb_lim : Tendsto (fun k ↦ Complex.arg ((conjugatedSlopeMap a b P)^[nseq k] z₀))
      atTop (𝓝 b) := by
    have h1 : Tendsto (fun k ↦ φ + Complex.arg (w (nseq k))) atTop (𝓝 (φ + (b - a) / 2)) :=
      tendsto_const_nhds.add hnseq_lim
    have h2 : φ + (b - a) / 2 = b := by dsimp only [φ]; ring
    rw [h2] at h1
    exact h1.congr fun k ↦ (harg_it (nseq k)).symm
  have ha_lim : Tendsto (fun k ↦ Complex.arg ((conjugatedSlopeMap a b P)^[mseq k] z₀))
      atTop (𝓝 a) := by
    have h1 : Tendsto (fun k ↦ φ + Complex.arg (w (mseq k))) atTop (𝓝 (φ + -((b - a) / 2))) :=
      tendsto_const_nhds.add hmseq_lim
    have h2 : φ + -((b - a) / 2) = a := by dsimp only [φ]; ring
    rw [h2] at h1
    exact h1.congr fun k ↦ (harg_it (mseq k)).symm
  have hre_top : Tendsto (fun n ↦ (w n).re) atTop atTop := orbit_re_tendsto_atTop hθ P
  have hsub_im_top : ∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧
      Tendsto (fun k ↦ ((conjugatedSlopeMap a b P)^[ψ k] z₀).im) atTop atTop := by
    by_cases hb_lt : b < Real.pi
    · refine ⟨nseq, hnseq_mono.tendsto_atTop, ?_⟩
      have hsin_pos : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith) hb_lt
      have hsin_lim : Tendsto (fun k ↦
          Real.sin (Complex.arg ((conjugatedSlopeMap a b P)^[nseq k] z₀))) atTop (𝓝 (Real.sin b)) :=
        (Real.continuous_sin.tendsto b).comp hb_lim
      have hre_sub : Tendsto (fun k ↦ (w (nseq k)).re * (Real.sin b / 2)) atTop atTop :=
        (hre_top.comp hnseq_mono.tendsto_atTop).atTop_mul_const (half_pos hsin_pos)
      refine tendsto_atTop_mono' atTop ?_ hre_sub
      filter_upwards [hsin_lim.eventually (Ici_mem_nhds (half_lt_self hsin_pos))] with k hk
      have hnorm_ge : (w (nseq k)).re ≤ ‖(conjugatedSlopeMap a b P)^[nseq k] z₀‖ := by
        rw [hf_it (nseq k), norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
        exact (le_abs_self _).trans (abs_re_le_norm _)
      have hz_mem : (conjugatedSlopeMap a b P)^[nseq k] z₀ ∈ UpperHalfPlane.upperHalfPlaneSet :=
        hself.mapsTo.iterate (nseq k) hz₀
      have hz_ne : (conjugatedSlopeMap a b P)^[nseq k] z₀ ≠ 0 := fun h0 ↦ by
        simp [h0] at hz_mem
      have him_eq : ((conjugatedSlopeMap a b P)^[nseq k] z₀).im =
          ‖(conjugatedSlopeMap a b P)^[nseq k] z₀‖ *
            Real.sin (Complex.arg ((conjugatedSlopeMap a b P)^[nseq k] z₀)) := by
        have h := Complex.sin_arg ((conjugatedSlopeMap a b P)^[nseq k] z₀)
        field_simp [(norm_pos_iff.mpr hz_ne).ne'] at h
        linarith
      rw [him_eq]
      exact mul_le_mul hnorm_ge hk (by positivity) (norm_nonneg _)
    · have hb_eq : b = Real.pi := le_antisymm hb (not_lt.mp hb_lt)
      have ha_pos : 0 < a := lt_of_le_of_ne ha fun h0 ↦ hne ⟨h0.symm, hb_eq⟩
      refine ⟨mseq, hmseq_mono.tendsto_atTop, ?_⟩
      have hsin_pos : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha_pos (by linarith)
      have hsin_lim : Tendsto (fun k ↦
          Real.sin (Complex.arg ((conjugatedSlopeMap a b P)^[mseq k] z₀))) atTop (𝓝 (Real.sin a)) :=
        (Real.continuous_sin.tendsto a).comp ha_lim
      have hre_sub : Tendsto (fun k ↦ (w (mseq k)).re * (Real.sin a / 2)) atTop atTop :=
        (hre_top.comp hmseq_mono.tendsto_atTop).atTop_mul_const (half_pos hsin_pos)
      refine tendsto_atTop_mono' atTop ?_ hre_sub
      filter_upwards [hsin_lim.eventually (Ici_mem_nhds (half_lt_self hsin_pos))] with k hk
      have hnorm_ge : (w (mseq k)).re ≤ ‖(conjugatedSlopeMap a b P)^[mseq k] z₀‖ := by
        rw [hf_it (mseq k), norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
        exact (le_abs_self _).trans (abs_re_le_norm _)
      have hz_mem : (conjugatedSlopeMap a b P)^[mseq k] z₀ ∈ UpperHalfPlane.upperHalfPlaneSet :=
        hself.mapsTo.iterate (mseq k) hz₀
      have hz_ne : (conjugatedSlopeMap a b P)^[mseq k] z₀ ≠ 0 := fun h0 ↦ by
        simp [h0] at hz_mem
      have him_eq : ((conjugatedSlopeMap a b P)^[mseq k] z₀).im =
          ‖(conjugatedSlopeMap a b P)^[mseq k] z₀‖ *
            Real.sin (Complex.arg ((conjugatedSlopeMap a b P)^[mseq k] z₀)) := by
        have h := Complex.sin_arg ((conjugatedSlopeMap a b P)^[mseq k] z₀)
        field_simp [(norm_pos_iff.mpr hz_ne).ne'] at h
        linarith
      rw [him_eq]
      exact mul_le_mul hnorm_ge hk (by positivity) (norm_nonneg _)
  obtain ⟨ψ, hψ_top, hψ_im⟩ := hsub_im_top
  have h0 : IsZeroHyperbolicStep (conjugatedSlopeMap a b P) :=
    isZeroHyperbolicStep_of_exists_step_eq_zero hpar hz₀
      (uhpHyperbolicStep_eq_zero_of_subseq_im_atTop hself hbdd hz₀ hψ_top hψ_im)
  obtain ⟨u, v, _, _, _, hIcc⟩ := slopeSet_eq_Icc_of_isUHPParabolic_isZeroHyperbolicStep hpar h0
  have ha_mem : a ∈ slopeSet (conjugatedSlopeMap a b P) z₀ := by
    rw [mem_slopeSet_iff]
    exact ⟨⟨ha, by linarith⟩, mseq, hmseq_mono, ha_lim⟩
  have hb_mem : b ∈ slopeSet (conjugatedSlopeMap a b P) z₀ := by
    rw [mem_slopeSet_iff]
    exact ⟨⟨by linarith, hb⟩, nseq, hnseq_mono, hb_lim⟩
  have hsub_left : Icc a b ⊆ slopeSet (conjugatedSlopeMap a b P) z₀ := by
    rw [hIcc z₀ hz₀]
    rw [hIcc z₀ hz₀] at ha_mem hb_mem
    exact Icc_subset_Icc ha_mem.1 hb_mem.2
  have hsub_right : slopeSet (conjugatedSlopeMap a b P) z₀ ⊆ Icc a b := by
    intro s hs
    rw [mem_slopeSet_iff] at hs
    rcases hs with ⟨_, φ_s, _, hφ_lim⟩
    exact isClosed_Icc.mem_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ harg_mem_Icc (φ_s k))
  have hIcc_eq : Icc u v = Icc a b :=
    (hIcc z₀ hz₀).symm.trans (Subset.antisymm hsub_right hsub_left)
  exact ⟨hdw, hpar, h0, fun z hz ↦ (hIcc z hz).trans hIcc_eq⟩

/-- **Theorem 2.6**: Given `0 ≤ a < b ≤ π` with
`[a, b] ≠ [0, π]`, there exists a parabolic self-map `f : ℍ → ℍ` of zero hyperbolic step with
Denjoy–Wolff point `∞` such that `Slope[f, z] = [a, b]` for all `z ∈ ℍ`. -/
theorem exists_arbitrary_slope_example {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) (hne : ¬(a = 0 ∧ b = Real.pi)) :
    ∃ f : ℂ → ℂ, HasDenjoyWolffInfty f ∧ IsUHPParabolic f ∧ IsZeroHyperbolicStep f ∧
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, slopeSet f z = Icc a b := by
  obtain ⟨_, _, P, _, _, _, _, _, hsmall, _⟩ :=
    exists_slopeSeriesParams_example (half_sub_mem_Ioo ha hab hb hne)
  exact ⟨conjugatedSlopeMap a b P, conjugatedSlopeMap_properties ha hab hb hne P hsmall⟩

/-- **Theorem 1.4**: Given `0 ≤ a ≤ b ≤ π`, there exists a
parabolic self-map `f : ℍ → ℍ` of zero hyperbolic step with Denjoy–Wolff point `∞` such that
`Slope[f, z] = [a, b]` for all `z ∈ ℍ`. -/
theorem exists_parabolic_zeroStep_slopeSet_Icc {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    ∃ f : ℂ → ℂ, HasDenjoyWolffInfty f ∧ IsUHPParabolic f ∧ IsZeroHyperbolicStep f ∧
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, slopeSet f z = Icc a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simpa only [Icc_self] using exists_parabolic_zeroStep_slopeSet_singleton ⟨ha, hb⟩
  · by_cases hfull : a = 0 ∧ b = Real.pi
    · rcases hfull with ⟨rfl, rfl⟩
      exact exists_parabolic_zeroStep_slopeSet_full
    · exact exists_arbitrary_slope_example ha hlt hb hfull

end Papers.arxiv_2411_11975
