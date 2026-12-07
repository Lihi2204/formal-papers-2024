module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Chen Zhao, "Note on Dirac monopole
   theory and Berry geometric phase", arXiv:2409.02144 (v2), https://arxiv.org/abs/2409.02144.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.VectorCalculus
public import PaperLib.Geometry.Sphere.GeographicChart
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2409_02144.BerryConnection
public import Papers.arxiv_2409_02144.Defs
public import Papers.arxiv_2409_02144.PhaseSingularityAndStokes

import PaperLib.Analysis.Electromagnetism.ParametricStokes
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff
import Papers.arxiv_2409_02144.BerryCurvatureAndGauge
import Papers.arxiv_2409_02144.DiracStringEigenstates

/-!
# Geometric Phase Circuits, Non-Integrability, Regularized Paths, and Multi-Monopoles

Formalization of Section 4 and Figs. 1, 3, and 4 of Li-Chen Zhao, *Note on Dirac monopole theory
and Berry geometric phase* (`arXiv:2409.02144v2`), under standard Lean axioms.

## Main results

* **Path protocol & non-integrability**: `lineSeg`, `segPhaseIntegral`, `pathProtocolPhasePos`,
  `pathProtocol_not_mem_diracStringPos`, `pathProtocolPhasePos_eq`,
  `pathProtocolPhasePos_eq_of_pos`, `pathProtocolPhasePos_eq_of_neg`,
  `directAndDiamondPaths_not_mem_diracStringPos`, `nonintegrable_phase_two_paths`,
  `liftedPath_not_mem_diracStringPos`, `liftedPath_strict_gt_direct`, and
  `berryConnPos_ne_berryConnNeg`.
* **Spherical circuits & Eq. (5) limits (Figs. 1 & 3)**: `unitSphereCircuit_norm`,
  `unitSphereCircuit_eq_spherePoint`, `unitSphereCircuit_not_mem_diracStringPos`,
  `unitSphereCircuit_not_mem_diracStringNeg`, `circuitPhasePos_eq`, `circuitPhaseNeg_eq`,
  `circuitPhasePos_zero`, `circuitPhasePos_pos98`, `circuitPhasePos_pos50`,
  `circuitPhasePos_neg50`, `circuitPhasePos_neg98`,
  `circuitPhasePos_ne_circuitPhaseNeg_half`, `circuitPhasePos_eq_sphericalCapUpperFlux`,
  `circuitPhasePos_eq_sphericalCapUpper_stokes`, `circuitPhasePos_eq_stokes_lower`,
  `circuitPhaseNeg_eq_sphericalCapLowerFlux`, `circuitPhaseNeg_eq_sphericalCapLower_stokes`,
  `circuitPhaseNeg_eq_stokes_upper`, `tendsto_circuitPhasePos_neg_one`,
  `tendsto_circuitPhaseNeg_one`, `monopole_unitSphere_flux_branches`,
  `dirac_quantization_via_spherical_stokes_berryConnPos`, and
  `dirac_quantization_via_spherical_stokes_berryConnNeg`.
* **Degeneracy-point regularization (Eq. (10))**: `segPhaseIntegral_degenRegularized_eq`,
  `degenRegularizedIntegral_zero`, `degenRegularizedIntegral_zero_ne_pi_div_two`,
  `degenRegularizedIntegral_eq`, `tendsto_degenRegularizedIntegral_pos`,
  `tendsto_degenRegularizedIntegral_neg`, `tendsto_degenRegularizedIntegrand_zero`,
  `intervalIntegral_limUnder_degenRegularized_eq_zero`, and
  `intervalIntegral_limUnder_degenRegularized_ne`.
* **Multi-monopole pullbacks, curls, & Jacobians (Fig. 4)**: `doubleMonopoleConnPos`,
  `doubleMonopoleConnPos_pullback`, `doubleMonopoleConnPos_eq_pullbackOneForm3D`,
  `complexBerryConn_doubleMonopole_re`, `doubleMonopole_horizontalCircle_phase`,
  `tendsto_doubleMonopole_horizontalCircle_phase_inside`,
  `tendsto_doubleMonopole_horizontalCircle_phase_outside`, `curl3D_doubleMonopoleConnPos`,
  `curl3D_doubleMonopoleConnPos_eq_pullbackTwoForm3D`,
  `curl3D_doubleMonopoleConnPos_sign_reversal`, `jacobianMat3D_doubleMonopoleMap`,
  `det_jacobianMat3D_doubleMonopoleMap`, `det_jacobianMat3D_doubleMonopoleMap_sign_reversal`,
  `tripleMonopoleConnPos`, `tripleMonopoleConnPos_eq`, `tripleMonopoleConnPos_pullback`,
  `complexBerryConn_tripleMonopole_re`, `curl3D_tripleMonopoleConnPos`,
  `curl3D_tripleMonopoleConnPos_eq_pullbackTwoForm3D`,
  `curl3D_tripleMonopoleConnPos_alternating`, `jacobianMat3D_tripleMonopoleMap`,
  `det_jacobianMat3D_tripleMonopoleMap`, `det_jacobianMat3D_tripleMonopoleMap_alternating`,
  and `det_jacobianMat3D_tripleMonopoleMap_benchmark`.
* **Adiabatic path-integral witness**: `unitSphereCircuit_adiabaticPathState`.

## Source correspondence

Corresponds to `Dirac_and_Berry_MS.tex` (`arXiv:2409.02144v2`):
* Sec. 4 (line 132): three-segment path protocol (`pathProtocolPhasePos*`) and two-path
  non-integrability (`nonintegrable_phase_two_paths`, `liftedPath_strict_gt_direct`).
* Sec. 4 & Fig. 1 (`\label{Fig1}`, lines 134–136, 145): five $S^2$ latitude circuits
  ($Z_j = 0, \pm 0.5, \pm 0.98$) and Eq. (5) solid-angle decompositions.
* Sec. 4 & Fig. 3 (`\label{Fig2}`, line 144): string flux limits as $z \to \mp 1$.
* Sec. 4, Eq. (10) (lines 148–152): regularized degeneracy-point integral and limit-vs-integral
  ordering.
* Sec. 4 & Fig. 4 (`\label{Fig3}`, lines 154–156): double- and triple-monopole pullback
  connections, curls, and alternating Jacobian signs.

## Formalization notes

Source-discrepancy counterexamples for the $E_-$ denominator (`berryConnPos_ne_berryConnNeg`,
`circuitPhasePos_ne_circuitPhaseNeg_half`) and for Eq. (10) limit-integral ordering
(`degenRegularizedIntegral_zero_ne_pi_div_two`,
`intervalIntegral_limUnder_degenRegularized_eq_zero`,
`intervalIntegral_limUnder_degenRegularized_ne`) are proved directly under standard Lean axioms;
see `Papers/arxiv-2409.02144/README.md` (`## Formalization Notes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2409_02144

open Complex EuclideanSpace InnerProductSpace Matrix TauCeti VectorCalculus3D
open scoped Manifold RealInnerProductSpace

/-! ### 1. Path Protocol, Straight-Line Integrals, and Non-Integrability -/

/-- Straight-line path $t \mapsto \mathbf{p} + t (\mathbf{q} - \mathbf{p})$. -/
def lineSeg (p q : ParamVec) (t : ℝ) : ParamVec := p + t • (q - p)
lemma lineSeg_def (p q : ParamVec) (t : ℝ) : lineSeg p q t = p + t • (q - p) := (rfl)
@[simp, grind =] lemma lineSeg_apply (p q : ParamVec) (t : ℝ) (i : Fin 3) :
    lineSeg p q t i = p i + t * (q i - p i) := by rw [lineSeg_def]; rfl
@[simp] lemma lineSeg_zero (p q : ParamVec) : lineSeg p q 0 = p := by ext i; simp
@[simp] lemma lineSeg_one (p q : ParamVec) : lineSeg p q 1 = q := by ext i; simp

/-- Derivative of `lineSeg p q` equals `q - p`. -/
theorem hasDerivAt_lineSeg (p q : ParamVec) (t : ℝ) : HasDerivAt (lineSeg p q) (q - p) t := by
  rw [show lineSeg p q = fun s ↦ p + s • (q - p) from funext (lineSeg_def p q)]
  simpa using (hasDerivAt_const t p).fun_add ((hasDerivAt_id t).smul_const (q - p))
@[simp] theorem deriv_lineSeg (p q : ParamVec) (t : ℝ) : deriv (lineSeg p q) t = q - p :=
  (hasDerivAt_lineSeg p q t).deriv

/-- Phase line integral of `berryConnOneForm A` along the straight segment from `p` to `q`. -/
def segPhaseIntegral (A : ParamVec → ParamVec) (p q : ParamVec) : ℝ :=
  TauCeti.pathIntegral (berryConnOneForm A) (lineSeg p q) 0 1
lemma segPhaseIntegral_def (A : ParamVec → ParamVec) (p q : ParamVec) :
    segPhaseIntegral A p q = TauCeti.pathIntegral (berryConnOneForm A) (lineSeg p q) 0 1 := (rfl)

/-- Three-segment path protocol $(0, -1, 0) \to (X, -1, 0) \to (X, Y, 0) \to (X, Y, Z)$. -/
def pathProtocolPhasePos (R : ParamVec) : ℝ :=
  segPhaseIntegral berryConnPos (WithLp.toLp 2 ![0, -1, 0]) (WithLp.toLp 2 ![R 0, -1, 0]) +
    segPhaseIntegral berryConnPos (WithLp.toLp 2 ![R 0, -1, 0]) (WithLp.toLp 2 ![R 0, R 1, 0]) +
    segPhaseIntegral berryConnPos (WithLp.toLp 2 ![R 0, R 1, 0]) R
lemma pathProtocolPhasePos_def (R : ParamVec) : pathProtocolPhasePos R =
    segPhaseIntegral berryConnPos (WithLp.toLp 2 ![0, -1, 0]) (WithLp.toLp 2 ![R 0, -1, 0]) +
      segPhaseIntegral berryConnPos (WithLp.toLp 2 ![R 0, -1, 0]) (WithLp.toLp 2 ![R 0, R 1, 0]) +
      segPhaseIntegral berryConnPos (WithLp.toLp 2 ![R 0, R 1, 0]) R := (rfl)

private lemma berryConnOneForm_eval_vel (A : ParamVec → ParamVec) (γ : ℝ → ParamVec) (t : ℝ) :
    berryConnOneForm A (γ t) (fun _ ↦ Manifold.curveVelocity 𝓘(ℝ, ParamVec) γ t) =
      ⟪A (γ t), deriv γ t⟫_ℝ := by
  rw [show (fun _ : Fin 1 ↦ Manifold.curveVelocity 𝓘(ℝ, ParamVec) γ t) =
    ![(deriv γ t : TangentSpace 𝓘(ℝ, ParamVec) (γ t))] from by
      ext i; fin_cases i; exact TauCeti.Manifold.curveVelocity_eq_deriv]
  erw [berryConnOneForm_apply]; rfl
private lemma segPhaseIntegral_eq (A : ParamVec → ParamVec) (p q : ParamVec) :
    segPhaseIntegral A p q = ∫ t in (0 : ℝ)..1, ⟪A (lineSeg p q t), q - p⟫_ℝ := by
  rw [segPhaseIntegral_def, TauCeti.pathIntegral_def]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [berryConnOneForm_eval_vel, deriv_lineSeg]
private lemma segPhaseIntegral_berryConnPos_vertical {p q : ParamVec} (h0 : p 0 = q 0)
    (h1 : p 1 = q 1) : segPhaseIntegral berryConnPos p q = 0 := by
  rw [segPhaseIntegral_eq, intervalIntegral.integral_congr fun t _ ↦ ?_,
    intervalIntegral.integral_zero]
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [RCLike.inner_apply, h0, h1, berryConnPos_two]
private lemma berryConnPos_inner_of_z_eq_zero {R v : ParamVec} (hZ : R 2 = 0) :
    ⟪berryConnPos R, v⟫_ℝ = (R 1 * v 0 - R 0 * v 1) / (2 * (R 0 ^ 2 + R 1 ^ 2)) := by
  have hsq := paramRadius_sq_eq R; rw [paramRadius_apply, hZ] at hsq
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, berryConnPos_zero, berryConnPos_one, berryConnPos_two, hZ,
    show 2 * ‖R‖ * ‖R‖ = 2 * (R 0 ^ 2 + R 1 ^ 2) by nlinarith [hsq]]; ring
private lemma integral_linear_arctan {c a b p q : ℝ} {g : ℝ → ℝ}
    (hg : ∀ t ∈ Set.uIcc p q, g t = c * a / (1 + (a * t + b) ^ 2)) :
    (∫ t in p..q, g t) = c * Real.arctan (a * q + b) - c * Real.arctan (a * p + b) := by
  have hd : ∀ t ∈ Set.uIcc p q, HasDerivAt (fun s : ℝ ↦ c * Real.arctan (a * s + b))
      (c * a / (1 + (a * t + b) ^ 2)) t := fun t _ ↦ by
    refine (((Real.hasDerivAt_arctan (a * t + b)).comp t
      (((hasDerivAt_id t).const_mul a).add_const b)).const_mul c).congr_deriv ?_; ring
  rw [intervalIntegral.integral_congr hg]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop (disch := intro _; positivity)) p q)
private lemma segPhaseIntegral_berryConnPos_planar {p q : ParamVec} (hp : p 2 = 0) (hq : q 2 = 0)
    {c a b : ℝ} (h : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ((p 1 + t * (q 1 - p 1)) * (q 0 - p 0) -
      (p 0 + t * (q 0 - p 0)) * (q 1 - p 1)) / (2 * ((p 0 + t * (q 0 - p 0)) ^ 2 +
        (p 1 + t * (q 1 - p 1)) ^ 2)) = c * a / (1 + (a * t + b) ^ 2)) :
    segPhaseIntegral berryConnPos p q = c * Real.arctan (a + b) - c * Real.arctan b := by
  rw [segPhaseIntegral_eq]
  simpa using integral_linear_arctan (p := 0) (q := 1) fun t ht ↦ by
    rw [berryConnPos_inner_of_z_eq_zero (by rw [lineSeg_apply, hp, hq]; ring)]
    simpa [lineSeg_apply] using h t ht

/-- First segment $(0, -1, 0) \to (X, -1, 0)$ gives $-\frac{1}{2}\arctan X$. -/
theorem segPhaseIntegral_protocol_seg1 (R : ParamVec) :
    segPhaseIntegral berryConnPos (WithLp.toLp 2 ![0, -1, 0]) (WithLp.toLp 2 ![R 0, -1, 0]) =
      -(1 / 2) * Real.arctan (R 0) := by
  simpa using segPhaseIntegral_berryConnPos_planar (p := WithLp.toLp 2 ![0, -1, 0])
    (q := WithLp.toLp 2 ![R 0, -1, 0]) (by simp) (by simp) (c := -(1 / 2)) (a := R 0) (b := 0)
    fun t _ ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (0 + t * (R 0 - 0)) ^ 2 + (-1 + t * (-1 - -1)) ^ 2 = (t * R 0) ^ 2 + 1 by ring,
        show (R 0 * t + 0) ^ 2 = (t * R 0) ^ 2 by ring]; field_simp; ring

/-- Second segment $(X, -1, 0) \to (X, Y, 0)$ gives
$-\frac{1}{2}(\arctan(Y/X) + \arctan(1/X))$ whenever $X \neq 0$. -/
theorem segPhaseIntegral_protocol_seg2 {R : ParamVec} (hX : R 0 ≠ 0) :
    segPhaseIntegral berryConnPos (WithLp.toLp 2 ![R 0, -1, 0]) (WithLp.toLp 2 ![R 0, R 1, 0]) =
      -(1 / 2) * (Real.arctan (R 1 / R 0) + Real.arctan (1 / R 0)) := by
  have h := segPhaseIntegral_berryConnPos_planar (p := WithLp.toLp 2 ![R 0, -1, 0])
    (q := WithLp.toLp 2 ![R 0, R 1, 0]) (by simp) (by simp) (c := -(1 / 2))
    (a := (R 1 + 1) / R 0) (b := -(1 / R 0)) fun t _ ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : R 0 ^ 2 + (t * (R 1 + 1) - 1) ^ 2 ≠ 0 :=
        ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hX) (sq_nonneg _))
      have h2 : 1 + ((R 1 + 1) / R 0 * t + -(1 / R 0)) ^ 2 ≠ 0 := by positivity
      rw [show (R 0 + t * (R 0 - R 0)) ^ 2 + (-1 + t * (R 1 - -1)) ^ 2 =
        R 0 ^ 2 + (t * (R 1 + 1) - 1) ^ 2 by ring]
      field_simp [hX, h1, h2]; ring
  rw [h, show (R 1 + 1) / R 0 + -(1 / R 0) = R 1 / R 0 by ring, Real.arctan_neg]; ring

/-- Third segment $(X, Y, 0) \to (X, Y, Z)$ vanishes identically. -/
theorem segPhaseIntegral_protocol_seg3 (R : ParamVec) :
    segPhaseIntegral berryConnPos (WithLp.toLp 2 ![R 0, R 1, 0]) R = 0 :=
  segPhaseIntegral_berryConnPos_vertical (by simp) (by simp)

/-- Combined phase formula along the three-segment path protocol whenever $X \neq 0$. -/
theorem pathProtocolPhasePos_eq {R : ParamVec} (hX : R 0 ≠ 0) : pathProtocolPhasePos R =
    -(1 / 2) * (Real.arctan (R 0) + Real.arctan (R 1 / R 0) + Real.arctan (1 / R 0)) := by
  rw [pathProtocolPhasePos_def, segPhaseIntegral_protocol_seg1, segPhaseIntegral_protocol_seg2 hX,
    segPhaseIntegral_protocol_seg3]; ring

/-- Path-protocol phase in $X > 0$: $-\frac{\pi}{4} - \frac{1}{2}\arctan(Y / X)$. -/
theorem pathProtocolPhasePos_eq_of_pos {R : ParamVec} (hX : 0 < R 0) :
    pathProtocolPhasePos R = -Real.pi / 4 - (1 / 2) * Real.arctan (R 1 / R 0) := by
  rw [pathProtocolPhasePos_eq hX.ne', one_div (R 0), Real.arctan_inv_of_pos hX]; ring

/-- Path-protocol phase in $X < 0$: $\frac{\pi}{4} - \frac{1}{2}\arctan(Y / X)$. -/
theorem pathProtocolPhasePos_eq_of_neg {R : ParamVec} (hX : R 0 < 0) :
    pathProtocolPhasePos R = Real.pi / 4 - (1 / 2) * Real.arctan (R 1 / R 0) := by
  rw [pathProtocolPhasePos_eq hX.ne, one_div (R 0), Real.arctan_inv_of_neg hX]; ring

/-- All three straight-line segments of `pathProtocolPhasePos` avoid `diracStringPos` when
$X \neq 0$. -/
theorem pathProtocol_not_mem_diracStringPos {R : ParamVec} (hX : R 0 ≠ 0) (t : ℝ) :
    lineSeg (WithLp.toLp 2 ![0, -1, 0]) (WithLp.toLp 2 ![R 0, -1, 0]) t ∉ diracStringPos ∧
      lineSeg (WithLp.toLp 2 ![R 0, -1, 0]) (WithLp.toLp 2 ![R 0, R 1, 0]) t ∉
        diracStringPos ∧
      lineSeg (WithLp.toLp 2 ![R 0, R 1, 0]) R t ∉ diracStringPos := by
  simp only [mem_diracStringPos_iff, lineSeg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun h ↦ by linarith [h.2.1], fun h ↦ hX (by linarith [h.1]),
    fun h ↦ hX (by linarith [h.1])⟩

private lemma segPhaseIntegral_unitQuarter {a b c d : ℝ} (ha : a ^ 2 + b ^ 2 = 1)
    (hc : c ^ 2 + d ^ 2 = 1) (hac : a * c + b * d = 0) :
    segPhaseIntegral berryConnPos (WithLp.toLp 2 ![a, b, 0]) (WithLp.toLp 2 ![c, d, 0]) =
      (b * c - a * d) / 2 * (Real.pi / 2) := by
  have h := segPhaseIntegral_berryConnPos_planar (p := WithLp.toLp 2 ![a, b, 0])
    (q := WithLp.toLp 2 ![c, d, 0]) (by simp) (by simp) (c := (b * c - a * d) / 2)
    (a := 2) (b := -1) fun t _ ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show 2 * ((a + t * (c - a)) ^ 2 + (b + t * (d - b)) ^ 2) = 1 + (2 * t + -1) ^ 2 by
        linear_combination 2 * (1 - t) ^ 2 * ha + 4 * t * (1 - t) * hac + 2 * t ^ 2 * hc]; ring
  rw [h]; norm_num [Real.arctan_neg, Real.arctan_one]; ring

/-- Direct straight-line phase integral from $(0, -1, 0)$ to $(1, 0, 0)$ equals $-\pi/4$. -/
theorem segPhaseIntegral_direct_eq :
    segPhaseIntegral berryConnPos (WithLp.toLp 2 ![0, -1, 0]) (WithLp.toLp 2 ![1, 0, 0]) =
      -Real.pi / 4 := by
  rw [segPhaseIntegral_unitQuarter (by norm_num) (by norm_num) (by norm_num)]; ring

/-- Direct and diamond paths between $(0, -1, 0)$ and $(1, 0, 0)$ avoid `diracStringPos`. -/
theorem directAndDiamondPaths_not_mem_diracStringPos (t : ℝ) :
    lineSeg (WithLp.toLp 2 ![0, -1, 0]) (WithLp.toLp 2 ![1, 0, 0]) t ∉ diracStringPos ∧
      lineSeg (WithLp.toLp 2 ![0, -1, 0]) (WithLp.toLp 2 ![-1, 0, 0]) t ∉ diracStringPos ∧
      lineSeg (WithLp.toLp 2 ![-1, 0, 0]) (WithLp.toLp 2 ![0, 1, 0]) t ∉ diracStringPos ∧
      lineSeg (WithLp.toLp 2 ![0, 1, 0]) (WithLp.toLp 2 ![1, 0, 0]) t ∉ diracStringPos := by
  simp only [mem_diracStringPos_iff, lineSeg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨hx, hy, _⟩ <;> nlinarith [sq_nonneg (t - 1 / 2)]

/-- The diamond path $(0, -1, 0) \to (-1, 0, 0) \to (0, 1, 0) \to (1, 0, 0)$ gives $3\pi/4$. -/
theorem diamondPathPhasePos_eq :
    segPhaseIntegral berryConnPos (WithLp.toLp 2 ![0, -1, 0]) (WithLp.toLp 2 ![-1, 0, 0]) +
        segPhaseIntegral berryConnPos (WithLp.toLp 2 ![-1, 0, 0]) (WithLp.toLp 2 ![0, 1, 0]) +
        segPhaseIntegral berryConnPos (WithLp.toLp 2 ![0, 1, 0]) (WithLp.toLp 2 ![1, 0, 0]) =
      3 * Real.pi / 4 := by
  rw [segPhaseIntegral_unitQuarter (by norm_num) (by norm_num) (by norm_num),
    segPhaseIntegral_unitQuarter (by norm_num) (by norm_num) (by norm_num),
    segPhaseIntegral_unitQuarter (by norm_num) (by norm_num) (by norm_num)]; ring

/-- Non-integrability: direct path gives $-\pi/4$, diamond gives $3\pi/4$, diff is $-\pi$. -/
theorem nonintegrable_phase_two_paths :
    segPhaseIntegral berryConnPos (WithLp.toLp 2 ![0, -1, 0]) (WithLp.toLp 2 ![1, 0, 0]) ≠
        segPhaseIntegral berryConnPos (WithLp.toLp 2 ![0, -1, 0]) (WithLp.toLp 2 ![-1, 0, 0]) +
          segPhaseIntegral berryConnPos (WithLp.toLp 2 ![-1, 0, 0]) (WithLp.toLp 2 ![0, 1, 0]) +
          segPhaseIntegral berryConnPos (WithLp.toLp 2 ![0, 1, 0]) (WithLp.toLp 2 ![1, 0, 0]) ∧
      segPhaseIntegral berryConnPos (WithLp.toLp 2 ![0, -1, 0]) (WithLp.toLp 2 ![1, 0, 0]) -
        (segPhaseIntegral berryConnPos (WithLp.toLp 2 ![0, -1, 0]) (WithLp.toLp 2 ![-1, 0, 0]) +
          segPhaseIntegral berryConnPos (WithLp.toLp 2 ![-1, 0, 0]) (WithLp.toLp 2 ![0, 1, 0]) +
          segPhaseIntegral berryConnPos (WithLp.toLp 2 ![0, 1, 0]) (WithLp.toLp 2 ![1, 0, 0])) =
        -Real.pi := by
  rw [segPhaseIntegral_direct_eq, diamondPathPhasePos_eq]
  exact ⟨by linarith [Real.pi_pos], by ring⟩

/-- Lifted path $(0, -1, 0) \to (0, -1, 1) \to (1, 0, 1) \to (1, 0, 0)$ avoids `diracStringPos`. -/
theorem liftedPath_not_mem_diracStringPos (t : ℝ) :
    lineSeg (WithLp.toLp 2 ![0, -1, 0]) (WithLp.toLp 2 ![0, -1, 1]) t ∉ diracStringPos ∧
      lineSeg (WithLp.toLp 2 ![0, -1, 1]) (WithLp.toLp 2 ![1, 0, 1]) t ∉ diracStringPos ∧
      lineSeg (WithLp.toLp 2 ![1, 0, 1]) (WithLp.toLp 2 ![1, 0, 0]) t ∉ diracStringPos := by
  simp only [mem_diracStringPos_iff, lineSeg_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  exact ⟨fun h ↦ by linarith [h.2.1], fun h ↦ by linarith [h.2.2], fun h ↦ by linarith [h.1]⟩

/-- Homotopic path $(0, -1, 0) \to (0, -1, 1) \to (1, 0, 1) \to (1, 0, 0)$ beats $-\pi/4$. -/
theorem liftedPath_strict_gt_direct :
    -Real.pi / 4 <
      segPhaseIntegral berryConnPos (WithLp.toLp 2 ![0, -1, 0]) (WithLp.toLp 2 ![0, -1, 1]) +
        segPhaseIntegral berryConnPos (WithLp.toLp 2 ![0, -1, 1]) (WithLp.toLp 2 ![1, 0, 1]) +
        segPhaseIntegral berryConnPos (WithLp.toLp 2 ![1, 0, 1]) (WithLp.toLp 2 ![1, 0, 0]) := by
  rw [segPhaseIntegral_berryConnPos_vertical (p := WithLp.toLp 2 ![0, -1, 0]) (by simp)
    (by simp), segPhaseIntegral_berryConnPos_vertical (p := WithLp.toLp 2 ![1, 0, 1]) (by simp)
    (by simp), zero_add, add_zero, segPhaseIntegral_eq]
  let r : ℝ → ℝ := fun t ↦ ‖lineSeg (WithLp.toLp 2 ![0, -1, 1]) (WithLp.toLp 2 ![1, 0, 1]) t‖
  have hr : ∀ t, 1 ≤ r t := fun t ↦ by
    have hsq : r t ^ 2 = t ^ 2 + (t - 1) ^ 2 + 1 := by
      dsimp only [r]; rw [← paramRadius_apply, paramRadius_sq_eq]; simp [lineSeg_apply]; ring
    nlinarith [norm_nonneg (lineSeg (WithLp.toLp 2 ![0, -1, 1]) (WithLp.toLp 2 ![1, 0, 1]) t)]
  have hrc : Continuous r := (continuous_const.add (continuous_id.smul continuous_const)).norm
  have hle : (-1 / 4 : ℝ) ≤ ∫ t in (0 : ℝ)..1, -1 / (2 * r t * (r t + 1)) := by
    have h := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const (μ := MeasureTheory.volume) (c := (-1 / 4 : ℝ)))
      ((by fun_prop (disch := intro t; have := hr t; positivity) :
        Continuous fun t : ℝ ↦ -1 / (2 * r t * (r t + 1))).intervalIntegrable 0 1) fun t _ ↦ by
        have := hr t; rw [le_div_iff₀ (by positivity)]; nlinarith
    rw [intervalIntegral.integral_const (-1 / 4 : ℝ)] at h; simpa using h
  rw [intervalIntegral.integral_congr (g := fun t ↦ -1 / (2 * r t * (r t + 1))) fun t _ ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [r, RCLike.inner_apply, berryConnPos_zero, berryConnPos_one, berryConnPos_two,
      lineSeg_apply]; ring]
  linarith [Real.two_le_pi]

/-- Source-discrepancy counterexample: at $(0, 1, 1)$, `berryConnPos ≠ berryConnNeg`
($R + Z \neq R - Z$). -/
theorem berryConnPos_ne_berryConnNeg :
    berryConnPos (WithLp.toLp 2 ![0, 1, 1]) ≠ berryConnNeg (WithLp.toLp 2 ![0, 1, 1]) := by
  let R : ParamVec := WithLp.toLp 2 ![0, 1, 1]
  have hsq : ‖R‖ ^ 2 = 2 := by rw [← paramRadius_apply, paramRadius_sq_eq]; simp [R]; norm_num
  intro h; have h0 : 1 / (2 * ‖R‖ * (‖R‖ + 1)) = 1 / (2 * ‖R‖ * (‖R‖ - 1)) := by
    simpa [R, berryConnPos_zero, berryConnNeg_zero] using congr_fun (congr_arg WithLp.ofLp h) 0
  have hnn := norm_nonneg R; field_simp [(by nlinarith : ‖R‖ ≠ 0), (by linarith : ‖R‖ + 1 ≠ 0),
    (by nlinarith : ‖R‖ - 1 ≠ 0)] at h0; linarith

/-! ### 2. Five Spherical Circuits, Solid Angle Eq. (5), and String Flux Limits (Figs. 1 & 3) -/

/-- Every latitude circuit `unitSphereCircuit z θ` with $z \in [-1, 1]$ lies on $S^2$. -/
theorem unitSphereCircuit_norm {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) (θ : ℝ) :
    ‖unitSphereCircuit z θ‖ = 1 := by
  have hz1 : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have hsq : ‖unitSphereCircuit z θ‖ ^ 2 = 1 := by
    rw [← paramRadius_apply, paramRadius_sq_eq]; simp [mul_pow, Real.sq_sqrt hz1]
    linear_combination (1 - z ^ 2) * Real.sin_sq_add_cos_sq θ
  nlinarith [norm_nonneg (unitSphereCircuit z θ)]

/-- Latitude circuit `unitSphereCircuit z` matches the geographic unit-sphere chart
`Geometry.Sphere.spherePoint 1 (Real.arcsin z)`. -/
theorem unitSphereCircuit_eq_spherePoint {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) (θ : ℝ) :
    unitSphereCircuit z θ = WithLp.toLp 2 (Geometry.Sphere.spherePoint 1 (Real.arcsin z) θ) := by
  ext i
  fin_cases i <;>
    simp [unitSphereCircuit_def, Geometry.Sphere.spherePoint_def,
      Geometry.Sphere.unitNormal_def, Real.cos_arcsin, Real.sin_arcsin' hz]

private lemma unitSphereCircuit_z_sq_eq_one {z θ : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1)
    (hx : unitSphereCircuit z θ 0 = 0) (hy : unitSphereCircuit z θ 1 = 0) : z = 1 ∨ z = -1 := by
  have hsq : ‖unitSphereCircuit z θ‖ ^ 2 = z ^ 2 := by
    rw [← paramRadius_apply, paramRadius_sq_eq, hx, hy, unitSphereCircuit_two]; ring
  rw [unitSphereCircuit_norm hz θ, one_pow] at hsq; exact sq_eq_one_iff.mp hsq.symm

/-- Every circuit `unitSphereCircuit z` with $z \in (-1, 1]$ avoids `diracStringPos`. -/
theorem unitSphereCircuit_not_mem_diracStringPos {z : ℝ} (hz : z ∈ Set.Ioc (-1 : ℝ) 1) (θ : ℝ) :
    unitSphereCircuit z θ ∉ diracStringPos := by
  intro hm; rw [mem_diracStringPos_iff] at hm; have h2 : z ≤ 0 := by simpa using hm.2.2
  rcases unitSphereCircuit_z_sq_eq_one ⟨hz.1.le, hz.2⟩ hm.1 hm.2.1 with rfl | rfl <;>
    linarith [h2, hz.1]

/-- Every circuit `unitSphereCircuit z` with $z \in [-1, 1)$ avoids `diracStringNeg`. -/
theorem unitSphereCircuit_not_mem_diracStringNeg {z : ℝ} (hz : z ∈ Set.Ico (-1 : ℝ) 1) (θ : ℝ) :
    unitSphereCircuit z θ ∉ diracStringNeg := by
  intro hm; rw [mem_diracStringNeg_iff] at hm; have h2 : 0 ≤ z := by simpa using hm.2.2
  rcases unitSphereCircuit_z_sq_eq_one ⟨hz.1, hz.2.le⟩ hm.1 hm.2.1 with rfl | rfl <;>
    linarith [h2, hz.2]

/-- Derivative of `unitSphereCircuit z` with respect to the azimuth angle $\theta$. -/
theorem hasDerivAt_unitSphereCircuit (z θ : ℝ) :
    HasDerivAt (unitSphereCircuit z) (WithLp.toLp 2 ![-(Real.sqrt (1 - z ^ 2) * Real.sin θ),
      Real.sqrt (1 - z ^ 2) * Real.cos θ, 0]) θ := by
  let r := Real.sqrt (1 - z ^ 2)
  have h1 := ((Real.hasDerivAt_cos θ).const_mul r).smul_const (WithLp.toLp 2 ![(1 : ℝ), 0, 0])
  have h2 := ((Real.hasDerivAt_sin θ).const_mul r).smul_const (WithLp.toLp 2 ![(0 : ℝ), 1, 0])
  convert (h1.fun_add h2).add_const (WithLp.toLp 2 ![0, 0, z]) using 1
  · ext θ' i; fin_cases i <;> simp [unitSphereCircuit_def, r]
  · ext i; fin_cases i <;> simp [r, mul_neg]

private lemma circuitPhase_calc {A : ParamVec → ParamVec} {z s : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1)
    (hs1 : s = 1 ∨ s = -1) (hs : 1 + s * z ≠ 0)
    (hA : ∀ θ, A (unitSphereCircuit z θ) 0 = unitSphereCircuit z θ 1 / (2 * (1 + s * z)) ∧
      A (unitSphereCircuit z θ) 1 = -unitSphereCircuit z θ 0 / (2 * (1 + s * z))) :
    TauCeti.pathIntegral (berryConnOneForm A) (unitSphereCircuit z) 0 (2 * Real.pi) =
      -Real.pi * (1 - s * z) := by
  rw [TauCeti.pathIntegral_def, intervalIntegral.integral_congr
    (g := fun _ ↦ -(1 - s * z) / 2) fun θ _ ↦ ?_, intervalIntegral.integral_const]
  · simp only [sub_zero, smul_eq_mul]; ring
  · rw [berryConnOneForm_eval_vel, (hasDerivAt_unitSphereCircuit z θ).deriv, PiLp.inner_apply,
      Fin.sum_univ_three]
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_mul,
      add_zero, (hA θ).1, (hA θ).2, unitSphereCircuit_zero, unitSphereCircuit_one]
    have hsc : Real.sqrt (1 - z ^ 2) ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) =
        (1 - s * z) * (1 + s * z) := by
      rw [Real.sq_sqrt (by nlinarith [hz.1, hz.2]), Real.sin_sq_add_cos_sq]
      linear_combination z ^ 2 * (by rcases hs1 with rfl | rfl <;> norm_num : s ^ 2 = 1)
    field_simp [show 1 + z * s ≠ 0 by rwa [mul_comm]]; linear_combination -hsc

/-- Closed-circuit $E_+$ phase around `unitSphereCircuit z`: $-\pi(1 - z)$ for $z \in (-1, 1]$. -/
theorem circuitPhasePos_eq {z : ℝ} (hz : z ∈ Set.Ioc (-1 : ℝ) 1) :
    circuitPhasePos z = -Real.pi * (1 - z) := by
  rw [circuitPhasePos_def]
  simpa using circuitPhase_calc ⟨hz.1.le, hz.2⟩ (Or.inl rfl) (by linarith [hz.1]) fun θ ↦ by
    simp [berryConnPos_zero, berryConnPos_one, unitSphereCircuit_norm ⟨hz.1.le, hz.2⟩ θ]

/-- Closed-circuit $E_-$ phase around `unitSphereCircuit z`: $-\pi(1 + z)$ for $z \in [-1, 1)$. -/
theorem circuitPhaseNeg_eq {z : ℝ} (hz : z ∈ Set.Ico (-1 : ℝ) 1) :
    circuitPhaseNeg z = -Real.pi * (1 + z) := by
  rw [circuitPhaseNeg_def]; simpa [sub_eq_add_neg] using
    circuitPhase_calc ⟨hz.1, hz.2.le⟩ (Or.inr rfl) (by linarith [hz.2]) fun θ ↦ by
      simp [berryConnNeg_zero, berryConnNeg_one, unitSphereCircuit_norm ⟨hz.1, hz.2.le⟩ θ,
        sub_eq_add_neg]

/-- Benchmark circuit at $Z_j = 0$ (equator, Fig. 1): $\Delta\gamma_+(0) = -\pi$. -/
theorem circuitPhasePos_zero : circuitPhasePos 0 = -Real.pi := by
  rw [circuitPhasePos_eq ⟨by norm_num, by norm_num⟩]; ring
/-- Benchmark circuit at $Z_j = 0.98$ (Fig. 1): $\Delta\gamma_+(0.98) = -0.02\pi$. -/
theorem circuitPhasePos_pos98 : circuitPhasePos (98 / 100) = -(2 / 100) * Real.pi := by
  rw [circuitPhasePos_eq ⟨by norm_num, by norm_num⟩]; ring
/-- Benchmark circuit at $Z_j = 0.5$ (Fig. 1): $\Delta\gamma_+(0.5) = -\pi/2$. -/
theorem circuitPhasePos_pos50 : circuitPhasePos (1 / 2) = -Real.pi / 2 := by
  rw [circuitPhasePos_eq ⟨by norm_num, by norm_num⟩]; ring
/-- Benchmark circuit at $Z_j = -0.5$ (Fig. 1): $\Delta\gamma_+(-0.5) = -3\pi/2$. -/
theorem circuitPhasePos_neg50 : circuitPhasePos (-(1 / 2)) = -(3 / 2) * Real.pi := by
  rw [circuitPhasePos_eq ⟨by norm_num, by norm_num⟩]; ring
/-- Benchmark circuit at $Z_j = -0.98$ (Fig. 1): $\Delta\gamma_+(-0.98) = -1.98\pi$. -/
theorem circuitPhasePos_neg98 : circuitPhasePos (-(98 / 100)) = -(198 / 100) * Real.pi := by
  rw [circuitPhasePos_eq ⟨by norm_num, by norm_num⟩]; ring

/-- Source-discrepancy counterexample:
$\Delta\gamma_+(1/2) = -\pi/2 \neq -3\pi/2 = \Delta\gamma_-(1/2)$. -/
theorem circuitPhasePos_ne_circuitPhaseNeg_half :
    circuitPhasePos (1 / 2) ≠ circuitPhaseNeg (1 / 2) := by
  rw [circuitPhasePos_pos50, circuitPhaseNeg_eq ⟨by norm_num, by norm_num⟩]; linarith [Real.pi_pos]

/-- Solid-angle agreement on the upper cap ($E_+$ branch, Eq. (5)). -/
theorem circuitPhasePos_eq_sphericalCapUpperFlux {z : ℝ} (hz : z ∈ Set.Ioc (-1 : ℝ) 1) :
    circuitPhasePos z = sphericalCapUpperFlux (-1 / 2) z := by
  rw [circuitPhasePos_eq hz, (stokes_eq15_upper_vs_lower ⟨hz.1.le, hz.2⟩).1]
/-- Eq. (5) Stokes identity on the lower cap ($E_+$ branch, string integer $m = -1$). -/
theorem circuitPhasePos_eq_stokes_lower {z : ℝ} (hz : z ∈ Set.Ioc (-1 : ℝ) 1) :
    circuitPhasePos z = -sphericalCapLowerFlux (-1 / 2) z + 2 * Real.pi * (-1 : ℤ) := by
  rw [circuitPhasePos_eq hz, (stokes_eq15_upper_vs_lower ⟨hz.1.le, hz.2⟩).2]
/-- Solid-angle agreement on the lower cap ($E_-$ branch, Eq. (5)). -/
theorem circuitPhaseNeg_eq_sphericalCapLowerFlux {z : ℝ} (hz : z ∈ Set.Ico (-1 : ℝ) 1) :
    circuitPhaseNeg z = -sphericalCapLowerFlux (1 / 2) z := by
  rw [circuitPhaseNeg_eq hz, sphericalCapLowerFlux_eq (1 / 2) ⟨hz.1, hz.2.le⟩]; ring
/-- Eq. (5) Stokes identity on the upper cap ($E_-$ branch, string integer $m = -1$). -/
theorem circuitPhaseNeg_eq_stokes_upper {z : ℝ} (hz : z ∈ Set.Ico (-1 : ℝ) 1) :
    circuitPhaseNeg z = sphericalCapUpperFlux (1 / 2) z + 2 * Real.pi * (-1 : ℤ) := by
  rw [circuitPhaseNeg_eq hz, sphericalCapUpperFlux_eq (1 / 2) ⟨hz.1, hz.2.le⟩]; norm_num; ring

private lemma tendsto_circuitPhase_end {f : ℝ → ℝ} {a c : ℝ} {s : Set ℝ}
    (hs : nhdsWithin a s ≤ nhds a) (heq : (fun z ↦ -Real.pi * (1 + c * z)) =ᶠ[nhdsWithin a s] f) :
    Filter.Tendsto f (nhdsWithin a s) (nhds (-Real.pi * (1 + c * a))) :=
  ((Continuous.tendsto (by fun_prop) a).mono_left hs).congr' heq

/-- String-flux limit for $E_+$ (Fig. 3, left): $\Delta\gamma_+(z) \to -2\pi$ as $z \to -1^+$. -/
theorem tendsto_circuitPhasePos_neg_one :
    Filter.Tendsto circuitPhasePos (nhdsWithin (-1) (Set.Ioi (-1))) (nhds (-(2 * Real.pi))) := by
  rw [show -(2 * Real.pi) = -Real.pi * (1 + (-1 : ℝ) * (-1)) by ring]
  refine tendsto_circuitPhase_end nhdsWithin_le_nhds (Filter.eventuallyEq_of_mem (Filter.inter_mem
    self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1))))
    fun _ hz ↦ by rw [circuitPhasePos_eq ⟨hz.1, hz.2.le⟩]; ring)

/-- String-flux limit for $E_-$ (Fig. 3, right): $\Delta\gamma_-(z) \to -2\pi$ as $z \to 1^-$. -/
theorem tendsto_circuitPhaseNeg_one :
    Filter.Tendsto circuitPhaseNeg (nhdsWithin 1 (Set.Iio 1)) (nhds (-(2 * Real.pi))) := by
  rw [show -(2 * Real.pi) = -Real.pi * (1 + (1 : ℝ) * 1) by ring]
  refine tendsto_circuitPhase_end nhdsWithin_le_nhds (Filter.eventuallyEq_of_mem
    (Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (a := (-1 : ℝ)) (by norm_num)))
      self_mem_nhdsWithin) fun _ hz ↦ by rw [circuitPhaseNeg_eq ⟨hz.1.le, hz.2⟩]; ring)

/-- Total unit-sphere monopole fluxes (Fig. 3): $-2\pi$ for $E_+$ and $+2\pi$ for $E_-$. -/
theorem monopole_unitSphere_flux_branches :
    sphericalFlux (-1 / 2) 1 = -(2 * Real.pi) ∧ sphericalFlux (1 / 2) 1 = 2 * Real.pi := by
  rw [sphericalFlux_eq (-1 / 2) zero_lt_one, sphericalFlux_eq (1 / 2) zero_lt_one]
  exact ⟨by ring, by ring⟩

private lemma berryConnPos_punctured_sphere_hypotheses :
    IsOpen (diracStringPosᶜ : Set ParamVec) ∧
      {x : ParamVec | ‖x‖ = 1} \ {WithLp.toLp 2 ![0, 0, -1]} ⊆ diracStringPosᶜ ∧
      ContDiffOn ℝ 1 berryConnPos diracStringPosᶜ ∧
      ∀ x ∈ {x : ParamVec | ‖x‖ = 1} ∩ diracStringPosᶜ,
        curl3D berryConnPos x = monopoleField (-1 / 2) x := by
  refine ⟨isClosed_diracStringPos.isOpen_compl, ?_, contDiffOn_berryConnPos,
    fun x hx ↦ vecCurl_berryConnPos hx.2⟩
  rintro x ⟨hxnorm, hxne⟩ hxstr
  apply hxne
  rw [mem_diracStringPos_iff] at hxstr
  have hsq : ‖x‖ ^ 2 = x 2 ^ 2 := by
    rw [← paramRadius_apply, paramRadius_sq_eq, hxstr.1, hxstr.2.1]; ring
  rw [hxnorm, one_pow] at hsq
  have hx2 : x 2 = -1 := by
    rcases sq_eq_one_iff.mp hsq.symm with h1 | h1
    · linarith [hxstr.2.2]
    · exact h1
  ext i; fin_cases i <;> simp [hxstr.1, hxstr.2.1, hx2]

/-- Direct Kelvin–Stokes proof of `circuitPhasePos z = sphericalCapUpperFlux (-1 / 2) z` for
$z \in (-1, 1)$ via `unitSphereCircuit_eq_spherePoint` and
`sphericalCapUpper_circulation_eq_monopole_flux`. -/
theorem circuitPhasePos_eq_sphericalCapUpper_stokes {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    circuitPhasePos z = sphericalCapUpperFlux (-1 / 2) z := by
  obtain ⟨hU, hU_sub, hA, hcurl⟩ := berryConnPos_punctured_sphere_hypotheses
  have hθ : Real.arcsin z ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
    rw [neg_div]
    exact ⟨Real.neg_pi_div_two_lt_arcsin.mpr hz.1, Real.arcsin_lt_pi_div_two.mpr hz.2⟩
  have hcirc : unitSphereCircuit z =
      fun φ ↦ WithLp.toLp 2 (Geometry.Sphere.spherePoint 1 (Real.arcsin z) φ) :=
    funext fun φ ↦ unitSphereCircuit_eq_spherePoint ⟨hz.1.le, hz.2.le⟩ φ
  rw [circuitPhasePos_def, hcirc,
    sphericalCapUpper_circulation_eq_monopole_flux zero_lt_one hθ hU hU_sub hA hcurl,
    sphericalCapUpperFlux_def]
  refine intervalIntegral.integral_congr fun θ _ ↦ intervalIntegral.integral_congr fun φ _ ↦ ?_
  simp [Geometry.Sphere.spherePoint_def]

private lemma sin_mem_Ioo {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    Real.sin θ₁ ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h1 := Real.strictMonoOn_sin ⟨le_rfl, by linarith [Real.pi_pos]⟩
    ⟨by linarith [hθ₁.1], hθ₁.2.le⟩ (by linarith [hθ₁.1])
  have h2 := Real.strictMonoOn_sin ⟨by linarith [hθ₁.1], hθ₁.2.le⟩
    ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ₁.2
  simp only [Real.sin_neg, Real.sin_pi_div_two] at h1 h2; exact ⟨h1, h2⟩

/-- Joint non-vacuity and Stokes-theorem derivation of Dirac quantization ($\mu = -1/2$,
string integer $m = -1$) for `berryConnPos` on $S^2 \setminus \{(0, 0, -1)\}$ via
`dirac_quantization_via_spherical_stokes`. -/
theorem dirac_quantization_via_spherical_stokes_berryConnPos :
    sphericalFlux (-1 / 2) 1 = 2 * Real.pi * ((-1 : ℤ) : ℝ) ∧
      (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2 ∧ 2 * (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) := by
  obtain ⟨hU, hU_sub, hA, hcurl⟩ := berryConnPos_punctured_sphere_hypotheses
  have hmem : Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∈
      nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)) :=
    Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : (-Real.pi / 2) < Real.pi / 2)
  have hev : (fun θ₁ ↦ TauCeti.pathIntegral (berryConnOneForm berryConnPos)
        (fun φ ↦ WithLp.toLp 2 (Geometry.Sphere.spherePoint 1 θ₁ φ)) 0 (2 * Real.pi)) =ᶠ[
      nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2))]
      fun θ₁ ↦ circuitPhasePos (Real.sin θ₁) := by
    filter_upwards [hmem] with θ₁ hθ₁
    have hsin := sin_mem_Ioo hθ₁
    have harc : Real.arcsin (Real.sin θ₁) = θ₁ :=
      Real.arcsin_sin (by linarith [hθ₁.1]) hθ₁.2.le
    have hcirc : unitSphereCircuit (Real.sin θ₁) =
        fun φ ↦ WithLp.toLp 2 (Geometry.Sphere.spherePoint 1 θ₁ φ) := by
      funext φ
      rw [unitSphereCircuit_eq_spherePoint ⟨hsin.1.le, hsin.2.le⟩, harc]
    rw [circuitPhasePos_def, hcirc]
  have hsin_tendsto : Filter.Tendsto Real.sin
      (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)))
      (nhdsWithin (-1) (Set.Ioi (-1))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hval : Real.sin (-Real.pi / 2) = -1 := by
        rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
      rw [← hval]
      exact Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [hmem] with θ₁ hθ₁
      exact (sin_mem_Ioo hθ₁).1
  have hlim : Filter.Tendsto (fun θ₁ ↦ TauCeti.pathIntegral (berryConnOneForm berryConnPos)
        (fun φ ↦ WithLp.toLp 2 (Geometry.Sphere.spherePoint 1 θ₁ φ)) 0 (2 * Real.pi))
      (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)))
      (nhds (2 * Real.pi * ((-1 : ℤ) : ℝ))) := by
    rw [show (2 * Real.pi * ((-1 : ℤ) : ℝ)) = -(2 * Real.pi) by norm_num]
    exact (tendsto_circuitPhasePos_neg_one.comp hsin_tendsto).congr' hev.symm
  exact dirac_quantization_via_spherical_stokes zero_lt_one hU hU_sub hA hcurl hlim

private lemma norm_toLp_spherePoint_one (θ φ : ℝ) :
    ‖WithLp.toLp 2 (Geometry.Sphere.spherePoint 1 θ φ)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (Geometry.Sphere.spherePoint 1 θ φ)‖ ^ 2 = 1 := by
    rw [← paramRadius_apply, paramRadius_sq_eq]
    simp only [Geometry.Sphere.spherePoint_def, Geometry.Sphere.unitNormal_def, Pi.smul_apply,
      smul_eq_mul, one_mul, Matrix.cons_val]
    linear_combination Real.cos θ ^ 2 * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ
  nlinarith [norm_nonneg (WithLp.toLp 2 (Geometry.Sphere.spherePoint 1 θ φ))]

private lemma spherePoint_mem_punctured_north {θ : ℝ} (φ : ℝ)
    (hθ : θ ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2)) :
    WithLp.toLp 2 (Geometry.Sphere.spherePoint 1 θ φ) ∈
      {x : ParamVec | ‖x‖ = 1} \ {WithLp.toLp 2 ![0, 0, 1]} := by
  refine ⟨norm_toLp_spherePoint_one θ φ, fun heq ↦ ?_⟩
  have h2 := congr_arg (fun v : ParamVec ↦ v 2) heq
  simp only [Geometry.Sphere.spherePoint_def, Geometry.Sphere.unitNormal_def, Pi.smul_apply,
    smul_eq_mul, one_mul, Matrix.cons_val] at h2
  have hsin := Real.strictMonoOn_sin ⟨by linarith [hθ.1], hθ.2.le⟩
    ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ.2
  rw [Real.sin_pi_div_two] at hsin; linarith

private lemma berryConnNeg_punctured_sphere_hypotheses :
    IsOpen (diracStringNegᶜ : Set ParamVec) ∧
      {x : ParamVec | ‖x‖ = 1} \ {WithLp.toLp 2 ![0, 0, 1]} ⊆ diracStringNegᶜ ∧
      ContDiffOn ℝ 1 berryConnNeg diracStringNegᶜ ∧
      ∀ x ∈ {x : ParamVec | ‖x‖ = 1} ∩ diracStringNegᶜ,
        curl3D berryConnNeg x = monopoleField (1 / 2) x := by
  refine ⟨isClosed_diracStringNeg.isOpen_compl, ?_, contDiffOn_berryConnNeg,
    fun x hx ↦ vecCurl_berryConnNeg hx.2⟩
  rintro x ⟨hxnorm, hxne⟩ hxstr; apply hxne; rw [mem_diracStringNeg_iff] at hxstr
  have hsq : ‖x‖ ^ 2 = x 2 ^ 2 := by
    rw [← paramRadius_apply, paramRadius_sq_eq, hxstr.1, hxstr.2.1]; ring
  rw [hxnorm, one_pow] at hsq
  have hx2 : x 2 = 1 := by
    rcases sq_eq_one_iff.mp hsq.symm with h1 | h1 <;> [exact h1; linarith [hxstr.2.2]]
  ext i; fin_cases i <;> simp [hxstr.1, hxstr.2.1, hx2]

/-- Direct Kelvin–Stokes theorem for the lower-branch circuit phase along a unit-sphere
latitude circle via `Electromagnetism.sphericalCapLower_stokes`. -/
theorem circuitPhaseNeg_eq_sphericalCapLower_stokes {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    circuitPhaseNeg z = -sphericalCapLowerFlux (1 / 2) z := by
  obtain ⟨hU, hU_sub, hA, hcurl⟩ := berryConnNeg_punctured_sphere_hypotheses
  have harc_lt : Real.arcsin z < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hz.2
  have harc_gt : -Real.pi / 2 < Real.arcsin z := by
    rw [neg_div]; exact Real.neg_pi_div_two_lt_arcsin.mpr hz.1
  have hcap : ∀ θ ∈ Set.Icc (-Real.pi / 2) (Real.arcsin z),
      ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        WithLp.toLp 2 (Geometry.Sphere.spherePoint 1 θ φ) ∈ diracStringNegᶜ :=
    fun θ hθ φ _ ↦ hU_sub (spherePoint_mem_punctured_north φ ⟨hθ.1, hθ.2.trans_lt harc_lt⟩)
  have hcirc : unitSphereCircuit z =
      fun φ ↦ WithLp.toLp 2 (Geometry.Sphere.spherePoint 1 (Real.arcsin z) φ) :=
    funext fun φ ↦ unitSphereCircuit_eq_spherePoint ⟨hz.1.le, hz.2.le⟩ φ
  rw [circuitPhaseNeg_def, hcirc, berryConnOneForm_def,
    Electromagnetism.sphericalCapLower_stokes hz hU hA hcap, sphericalCapLowerFlux_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ hθ ↦ intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [Set.uIcc_of_le harc_gt.le] at hθ
  have hmem := spherePoint_mem_punctured_north φ ⟨hθ.1, hθ.2.trans_lt harc_lt⟩
  rw [hcurl _ ⟨hmem.1, hU_sub hmem⟩]
  simp only [Geometry.Sphere.spherePoint_def, one_smul, one_pow, one_mul]
  rw [PiLp.inner_apply, Matrix.vec3_dotProduct, Fin.sum_univ_three]
  simp only [Fin.isValue, RCLike.inner_apply, conj_trivial]; ring

/-- Joint non-vacuity and Stokes-theorem derivation of Dirac quantization for `berryConnNeg` on
the sphere punctured at $(0, 0, 1)$ via `Electromagnetism.sphericalCapLower_stokes`,
`unitSphereCircuit_eq_spherePoint`, `tendsto_circuitPhaseNeg_one`, and
`dirac_quantization_of_flux`. -/
theorem dirac_quantization_via_spherical_stokes_berryConnNeg :
    sphericalFlux (1 / 2) 1 = 2 * Real.pi * ((1 : ℤ) : ℝ) ∧
      (1 / 2 : ℝ) = ((1 : ℤ) : ℝ) / 2 ∧ 2 * (1 / 2 : ℝ) = ((1 : ℤ) : ℝ) := by
  obtain ⟨hU, hU_sub, hA, hcurl⟩ := berryConnNeg_punctured_sphere_hypotheses
  have hmem : Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∈
      nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)) :=
    Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : (-Real.pi / 2) < Real.pi / 2)
  have hev : (fun θ₁ ↦ circuitPhaseNeg (Real.sin θ₁)) =ᶠ[
      nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))]
      fun θ₁ ↦ -(Real.pi * (Real.sin θ₁ + 1)) := by
    filter_upwards [hmem] with θ₁ hθ₁
    have hsin := sin_mem_Ioo hθ₁
    have harc : Real.arcsin (Real.sin θ₁) = θ₁ := Real.arcsin_sin (by linarith [hθ₁.1]) hθ₁.2.le
    have hcap : ∀ θ ∈ Set.Icc (-Real.pi / 2) (Real.arcsin (Real.sin θ₁)),
        ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          WithLp.toLp 2 (Geometry.Sphere.spherePoint 1 θ φ) ∈ diracStringNegᶜ := fun θ hθ φ _ ↦
      hU_sub (spherePoint_mem_punctured_north φ ⟨hθ.1, (harc ▸ hθ.2).trans_lt hθ₁.2⟩)
    have hcirc : unitSphereCircuit (Real.sin θ₁) =
        fun φ ↦ WithLp.toLp 2 (Geometry.Sphere.spherePoint 1 (Real.arcsin (Real.sin θ₁)) φ) :=
      funext fun φ ↦ unitSphereCircuit_eq_spherePoint ⟨hsin.1.le, hsin.2.le⟩ φ
    rw [circuitPhaseNeg_def, hcirc, berryConnOneForm_def,
      Electromagnetism.sphericalCapLower_stokes hsin hU hA hcap, harc]
    congr 1
    have hinner : ∀ θ ∈ Set.uIcc (-Real.pi / 2) θ₁,
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          ⟪curl3D berryConnNeg (WithLp.toLp 2 (Geometry.Sphere.spherePoint 1 θ φ)),
            WithLp.toLp 2 (Geometry.Sphere.unitNormal θ φ)⟫_ℝ * (1 ^ 2 * Real.cos θ)) =
          Real.pi * Real.cos θ := fun θ hθ ↦ by
      rw [Set.uIcc_of_le hθ₁.1.le] at hθ
      have hcongr : (fun φ ↦ ⟪curl3D berryConnNeg
            (WithLp.toLp 2 (Geometry.Sphere.spherePoint 1 θ φ)),
            WithLp.toLp 2 (Geometry.Sphere.unitNormal θ φ)⟫_ℝ * (1 ^ 2 * Real.cos θ)) =
          fun _ ↦ (1 / 2 : ℝ) * Real.cos θ := funext fun φ ↦ by
        have hp := spherePoint_mem_punctured_north φ ⟨hθ.1, hθ.2.trans_lt hθ₁.2⟩
        have hs : Geometry.Sphere.spherePoint 1 θ φ = Geometry.Sphere.unitNormal θ φ := by
          rw [Geometry.Sphere.spherePoint_def, one_smul]
        rw [hcurl _ ⟨hp.1, hU_sub hp⟩, monopoleField_def, norm_toLp_spherePoint_one, one_pow,
          div_one, real_inner_smul_left, hs, real_inner_self_eq_norm_sq, ← hs,
          norm_toLp_spherePoint_one, one_pow, mul_one, one_mul]
      rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ Real.hasDerivAt_sin θ)
        (Real.continuous_cos.intervalIntegrable _ _), neg_div, Real.sin_neg, Real.sin_pi_div_two]
    ring
  have hsin_tendsto : Filter.Tendsto Real.sin
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhdsWithin 1 (Set.Iio 1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      rw [← Real.sin_pi_div_two]
      exact Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem hmem fun θ₁ hθ₁ ↦ (sin_mem_Ioo hθ₁).2⟩
  have hrhs_lim : Filter.Tendsto (fun θ₁ ↦ -(Real.pi * (Real.sin θ₁ + 1)))
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds (-sphericalFlux (1 / 2) 1)) := by
    have hcont : Continuous fun θ₁ : ℝ ↦ -(Real.pi * (Real.sin θ₁ + 1)) := by fun_prop
    have hval : -(Real.pi * (Real.sin (Real.pi / 2) + 1)) = -sphericalFlux (1 / 2) 1 := by
      rw [Real.sin_pi_div_two, sphericalFlux_eq (1 / 2) zero_lt_one]; ring
    exact (hval ▸ hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hflux : sphericalFlux (1 / 2) 1 = 2 * Real.pi * ((1 : ℤ) : ℝ) := by
    have hneg := tendsto_nhds_unique hrhs_lim
      ((tendsto_circuitPhaseNeg_one.comp hsin_tendsto).congr' hev)
    norm_num; linarith
  exact ⟨hflux, dirac_quantization_of_flux zero_lt_one hflux⟩

/-! ### 3. Regularized Path Through the Degeneracy Point (Eq. (10)) -/

/-- Links the shifted segment $(-1, y, 0) \to (1, y, 0)$ to `degenRegularizedIntegral y`. -/
theorem segPhaseIntegral_degenRegularized_eq (y : ℝ) :
    segPhaseIntegral berryConnPos (WithLp.toLp 2 ![-1, y, 0]) (WithLp.toLp 2 ![1, y, 0]) =
      degenRegularizedIntegral y := by
  rw [segPhaseIntegral_eq, degenRegularizedIntegral_def, intervalIntegral.integral_congr
    (g := fun t ↦ 2 * (y / (2 * ((-1 + 2 * t) ^ 2 + y ^ 2)))) fun t _ ↦ by
      rw [berryConnPos_inner_of_z_eq_zero (by simp)]; simp [lineSeg_apply]; ring]
  have hsub := intervalIntegral.smul_integral_comp_mul_left
    (f := fun u : ℝ ↦ y / (2 * ((-1 + u) ^ 2 + y ^ 2))) (a := (0 : ℝ)) (b := 1) 2
  have hshift := intervalIntegral.integral_comp_add_left
    (f := fun x : ℝ ↦ y / (2 * (x ^ 2 + y ^ 2))) (a := (0 : ℝ)) (b := 2) (-1)
  norm_num at hsub hshift; simpa [intervalIntegral.integral_const_mul, hshift] using hsub

/-- Direct evaluation at $y = 0$ vanishes identically. -/
theorem degenRegularizedIntegral_zero : degenRegularizedIntegral 0 = 0 := by
  simp [degenRegularizedIntegral_def]

/-- Source-discrepancy witness: direct evaluation at $Y = 0$ vanishes and therefore differs from
$\pm \pi / 2$. -/
theorem degenRegularizedIntegral_zero_ne_pi_div_two :
    degenRegularizedIntegral 0 ≠ Real.pi / 2 ∧ degenRegularizedIntegral 0 ≠ -(Real.pi / 2) := by
  rw [degenRegularizedIntegral_zero]
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Exact evaluation of `degenRegularizedIntegral y` for $y \neq 0$: $\arctan(1/y)$. -/
theorem degenRegularizedIntegral_eq {y : ℝ} (hy : y ≠ 0) :
    degenRegularizedIntegral y = Real.arctan (1 / y) := by
  rw [degenRegularizedIntegral_def, integral_linear_arctan (p := (-1 : ℝ)) (q := 1) (c := 1 / 2)
    (a := 1 / y) (b := 0) (g := fun x ↦ y / (2 * (x ^ 2 + y ^ 2)))
    fun x _ ↦ by field_simp [hy]; ring]
  simp only [mul_one, mul_neg_one, add_zero, Real.arctan_neg]; ring

/-- Upper regularized limit in Eq. (10): `degenRegularizedIntegral y → π / 2` as $y \to 0^+$. -/
theorem tendsto_degenRegularizedIntegral_pos :
    Filter.Tendsto degenRegularizedIntegral (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) :=
  ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_inv_nhdsGT_zero).congr'
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hy ↦ by
      simp [degenRegularizedIntegral_eq hy.ne'])

/-- Lower regularized limit in Eq. (10): `degenRegularizedIntegral y → -π / 2` as $y \to 0^-$. -/
theorem tendsto_degenRegularizedIntegral_neg :
    Filter.Tendsto degenRegularizedIntegral (nhdsWithin 0 (Set.Iio 0)) (nhds (-(Real.pi / 2))) :=
  ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp tendsto_inv_nhdsLT_zero).congr'
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hy ↦ by
      simp [degenRegularizedIntegral_eq hy.ne])

/-- Away from $X = 0$, Eq. (10)'s integrand tends to $0$ as $Y \to 0$ (limit outside integral). -/
theorem tendsto_degenRegularizedIntegrand_zero {x : ℝ} (hx : x ≠ 0) :
    Filter.Tendsto (fun y ↦ y / (2 * (x ^ 2 + y ^ 2))) (nhds 0) (nhds 0) := by
  simpa using (by fun_prop (disch := intro y; positivity) :
    Continuous fun y : ℝ ↦ y / (2 * (x ^ 2 + y ^ 2))).tendsto 0

private lemma intervalIntegral_limUnder_degenRegularized_eq_zero_of_neBot {s : Set ℝ}
    (hs : (nhdsWithin (0 : ℝ) s).NeBot) :
    (∫ x in (-1 : ℝ)..1,
      Filter.limUnder (nhdsWithin 0 s) (fun y ↦ y / (2 * (x ^ 2 + y ^ 2)))) = 0 := by
  have hae : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ≠ 0 :=
    MeasureTheory.measure_eq_zero_iff_ae_notMem.mp (Real.volume_singleton (a := (0 : ℝ)))
  rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_,
    intervalIntegral.integral_zero]
  filter_upwards [hae] with x hx _
  exact ((tendsto_degenRegularizedIntegrand_zero hx).mono_left nhdsWithin_le_nhds).limUnder_eq

/-- Source-discrepancy witness (Eq. (10), `Dirac_and_Berry_MS.tex:150-151`): taking the one-sided
limit $Y \to 0^\pm$ inside the Lebesgue integral $\int_{-1}^1 \cdots\,dX$ yields $0$ a.e. -/
theorem intervalIntegral_limUnder_degenRegularized_eq_zero :
    (∫ x in (-1 : ℝ)..1,
        Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) (fun y ↦ y / (2 * (x ^ 2 + y ^ 2)))) = 0 ∧
      (∫ x in (-1 : ℝ)..1,
        Filter.limUnder (nhdsWithin 0 (Set.Iio 0)) (fun y ↦ y / (2 * (x ^ 2 + y ^ 2)))) = 0 :=
  ⟨intervalIntegral_limUnder_degenRegularized_eq_zero_of_neBot (nhdsWithin_Ioi_neBot le_rfl),
    intervalIntegral_limUnder_degenRegularized_eq_zero_of_neBot
      (mem_closure_iff_nhdsWithin_neBot.mp (by simp))⟩

/-- Source-discrepancy counterexample (Eq. (10)): taking the one-sided limit $Y \to 0^\pm$ inside
the Lebesgue integral does not equal $\pm \pi / 2$. -/
theorem intervalIntegral_limUnder_degenRegularized_ne :
    (∫ x in (-1 : ℝ)..1,
        Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) (fun y ↦ y / (2 * (x ^ 2 + y ^ 2)))) ≠
        Real.pi / 2 ∧
      (∫ x in (-1 : ℝ)..1,
        Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) (fun y ↦ y / (2 * (x ^ 2 + y ^ 2)))) ≠
        -(Real.pi / 2) ∧
      (∫ x in (-1 : ℝ)..1,
        Filter.limUnder (nhdsWithin 0 (Set.Iio 0)) (fun y ↦ y / (2 * (x ^ 2 + y ^ 2)))) ≠
        Real.pi / 2 ∧
      (∫ x in (-1 : ℝ)..1,
        Filter.limUnder (nhdsWithin 0 (Set.Iio 0)) (fun y ↦ y / (2 * (x ^ 2 + y ^ 2)))) ≠
        -(Real.pi / 2) := by
  rcases intervalIntegral_limUnder_degenRegularized_eq_zero with ⟨hpos, hneg⟩
  rw [hpos, hneg]
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-! ### 4. Multi-Monopole Pullback Connection, Curl, and Jacobian Signs (Fig. 4) -/

/-- Pulled-back $E_+$ Berry connection `berryConnPos ∘ doubleMonopoleMap z₀`. -/
def doubleMonopoleConnPos (z₀ : ℝ) (R : ParamVec) : ParamVec :=
  berryConnPos (doubleMonopoleMap z₀ R)
lemma doubleMonopoleConnPos_def (z₀ : ℝ) (R : ParamVec) :
    doubleMonopoleConnPos z₀ R = berryConnPos (doubleMonopoleMap z₀ R) := (rfl)
@[simp, grind =] lemma doubleMonopoleConnPos_apply (z₀ : ℝ) (R : ParamVec) (i : Fin 3) :
    doubleMonopoleConnPos z₀ R i = berryConnPos (doubleMonopoleMap z₀ R) i := (rfl)

private noncomputable abbrev coordCLM (i : Fin 3) : ParamVec →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
private lemma coordCLM_single (i j : Fin 3) :
    coordCLM i (EuclideanSpace.single j 1) = if i = j then 1 else 0 := by
  change (EuclideanSpace.single j (1 : ℝ)) i = _
  rw [show EuclideanSpace.single j (1 : ℝ) = PiLp.single 2 j (1 : ℝ) from rfl, PiLp.single_apply]
private def diagCLM (d : Fin 3 → ℝ) : ParamVec →L[ℝ] ParamVec :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ d i • coordCLM i)
private lemma diagCLM_single (d : Fin 3 → ℝ) (j : Fin 3) :
    diagCLM d (EuclideanSpace.single j 1) = d j • EuclideanSpace.single j 1 := by
  ext i; change d i * coordCLM i (EuclideanSpace.single j 1) =
    d j * coordCLM i (EuclideanSpace.single j 1)
  rw [coordCLM_single]; split_ifs with h <;> simp [h]
private lemma hasFDerivAt_diag {f : ParamVec → ParamVec} {d : Fin 3 → ℝ} {R : ParamVec}
    (hf : ∀ i : Fin 3, HasFDerivAt (fun y ↦ f y i) (d i • coordCLM i) R) :
    HasFDerivAt f (diagCLM d) R :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp R
    (hasFDerivAt_pi.mpr hf)
private lemma jacobianMat3D_eq_diagonal_of_hasFDerivAt {f : ParamVec → ParamVec} {d : Fin 3 → ℝ}
    {R : ParamVec} (hf : HasFDerivAt f (diagCLM d) R) :
    jacobianMat3D f R = Matrix.diagonal d := by
  ext i j
  have hi : HasFDerivAt (fun y ↦ f y i) ((coordCLM i).comp (diagCLM d)) R :=
    (coordCLM i).hasFDerivAt.comp R hf
  rw [jacobianMat3D_apply, partialDeriv3D_apply, basisVec3D_def, hi.fderiv,
    ContinuousLinearMap.comp_apply, diagCLM_single, ContinuousLinearMap.map_smul, coordCLM_single,
    Matrix.diagonal_apply]
  split_ifs with h <;> simp [h]

private lemma hasFDerivAt_doubleMonopoleMap (z₀ : ℝ) (R : ParamVec) :
    HasFDerivAt (doubleMonopoleMap z₀) (diagCLM ![1, 1, 2 * R 2]) R :=
  hasFDerivAt_diag fun i ↦ by
    fin_cases i
    · simpa [doubleMonopoleMap_zero] using (coordCLM 0).hasFDerivAt (x := R)
    · simpa [doubleMonopoleMap_one] using (coordCLM 1).hasFDerivAt (x := R)
    · simpa [doubleMonopoleMap_two] using
        (((coordCLM 2).hasFDerivAt (x := R).pow 2).sub_const (z₀ ^ 2)).congr_fderiv
          (by ext v; simp [coordCLM])

/-- Differentiability of `doubleMonopoleMap z₀` at every `R`. -/
theorem differentiableAt_doubleMonopoleMap (z₀ : ℝ) (R : ParamVec) :
    DifferentiableAt ℝ (doubleMonopoleMap z₀) R :=
  (hasFDerivAt_doubleMonopoleMap z₀ R).differentiableAt

/-- Explicit Fréchet derivative action of `doubleMonopoleMap z₀`. -/
theorem fderiv_doubleMonopoleMap_apply (z₀ : ℝ) (R v : ParamVec) :
    fderiv ℝ (doubleMonopoleMap z₀) R v = WithLp.toLp 2 ![v 0, v 1, 2 * R 2 * v 2] := by
  rw [(hasFDerivAt_doubleMonopoleMap z₀ R).fderiv]
  ext i; fin_cases i <;> simp [diagCLM, coordCLM]

/-- Jacobian matrix of `doubleMonopoleMap z₀` equals `Matrix.diagonal ![1, 1, 2 * R 2]`. -/
theorem jacobianMat3D_doubleMonopoleMap (z₀ : ℝ) (R : ParamVec) :
    jacobianMat3D (doubleMonopoleMap z₀) R = Matrix.diagonal ![1, 1, 2 * R 2] :=
  jacobianMat3D_eq_diagonal_of_hasFDerivAt (hasFDerivAt_doubleMonopoleMap z₀ R)

/-- Jacobian determinant of `doubleMonopoleMap z₀` at `R` equals `2 * R 2`. -/
theorem det_jacobianMat3D_doubleMonopoleMap (z₀ : ℝ) (R : ParamVec) :
    (jacobianMat3D (doubleMonopoleMap z₀) R).det = 2 * R 2 := by
  rw [jacobianMat3D_doubleMonopoleMap, Matrix.det_diagonal, Fin.prod_univ_three]; norm_num

/-- Jacobian determinant sign reversal at $(0, 0, \pm Z_0)$ for $Z_0 > 0$ (Fig. 4(a)). -/
theorem det_jacobianMat3D_doubleMonopoleMap_sign_reversal {z₀ : ℝ} (hz : 0 < z₀) :
    0 < (jacobianMat3D (doubleMonopoleMap z₀) (WithLp.toLp 2 ![0, 0, z₀])).det ∧
      (jacobianMat3D (doubleMonopoleMap z₀) (WithLp.toLp 2 ![0, 0, -z₀])).det < 0 := by
  simpa [det_jacobianMat3D_doubleMonopoleMap] using hz

/-- `doubleMonopoleConnPos z₀` pulls back `berryConnOneForm berryConnPos`. -/
theorem doubleMonopoleConnPos_pullback (z₀ : ℝ) (R v : ParamVec) :
    ⟪doubleMonopoleConnPos z₀ R, v⟫_ℝ =
      berryConnOneForm berryConnPos (doubleMonopoleMap z₀ R)
        ![fderiv ℝ (doubleMonopoleMap z₀) R v] := by
  rw [berryConnOneForm_apply, fderiv_doubleMonopoleMap_apply, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp [RCLike.inner_apply, doubleMonopoleConnPos_apply, berryConnPos_two]

/-- `doubleMonopoleConnPos z₀` agrees with the 3D 1-form pullback
`VectorCalculus3D.pullbackOneForm3D (doubleMonopoleMap z₀) berryConnPos`. -/
theorem doubleMonopoleConnPos_eq_pullbackOneForm3D (z₀ : ℝ) (R : ParamVec) :
    doubleMonopoleConnPos z₀ R =
      VectorCalculus3D.pullbackOneForm3D (doubleMonopoleMap z₀) berryConnPos R := by
  rw [pullbackOneForm3D_apply, jacobianMat3D_doubleMonopoleMap]
  ext i
  fin_cases i <;>
    simp [matAct3D_apply, Fin.sum_univ_three, doubleMonopoleConnPos_apply, berryConnPos_two]

private lemma hasFDerivAt_fun_div_param {g h : ParamVec → ℝ} {g' h' : ParamVec →L[ℝ] ℝ}
    {u : ParamVec} (hg : HasFDerivAt g g' u) (hh : HasFDerivAt h h' u) (hu : h u ≠ 0) :
    HasFDerivAt (fun y ↦ g y / h y) ((h u)⁻¹ • g' - (g u / h u ^ 2) • h') u := by
  refine ((hg.fun_mul ((hasDerivAt_inv hu).comp_hasFDerivAt u hh)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ div_eq_mul_inv (g y) (h y))).congr_fderiv ?_
  ext v; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
  field_simp [hu]; ring

private lemma pullbackTwoForm3D_diag {Ψ F : ParamVec → ParamVec} {d : Fin 3 → ℝ} {R : ParamVec}
    (hJ : jacobianMat3D Ψ R = Matrix.diagonal d) (hd : ∀ i : Fin 3, d i ≠ 0) :
    pullbackTwoForm3D Ψ F R = WithLp.toLp 2
      ![d 1 * d 2 * F (Ψ R) 0, d 0 * d 2 * F (Ψ R) 1, d 0 * d 1 * F (Ψ R) 2] := by
  have hdi : ∀ j : Fin 3, d j * Ring.inverse d j = 1 :=
    congr_fun (Ring.mul_inverse_cancel d (Pi.isUnit_iff.mpr fun j ↦ (hd j).isUnit))
  rw [pullbackTwoForm3D_apply, pullbackVec3D_apply, hJ, Matrix.det_diagonal, Fin.prod_univ_three,
    Matrix.inv_diagonal]
  ext i
  fin_cases i <;> simp [matAct3D_apply, Fin.sum_univ_three]
  · linear_combination d 1 * d 2 * F (Ψ R) 0 * hdi 0
  · linear_combination d 0 * d 2 * F (Ψ R) 1 * hdi 1
  · linear_combination d 0 * d 1 * F (Ψ R) 2 * hdi 2

private lemma curl3D_berryConnPos_diag {A f : ParamVec → ParamVec} {d₀ : ParamVec → ℝ} {d₂ : ℝ}
    {R : ParamVec} (hf : HasFDerivAt f (diagCLM ![d₀ R, 1, d₂]) R) (hd₀ : DifferentiableAt ℝ d₀ R)
    (hd₀1 : fderiv ℝ d₀ R (basisVec3D 1) = 0) (hd₀2 : fderiv ℝ d₀ R (basisVec3D 2) = 0)
    (hA0 : ∀ y, A y 0 = d₀ y * berryConnPos (f y) 0)
    (hA1 : ∀ y, A y 1 = berryConnPos (f y) 1) (hA2 : ∀ y, A y 2 = 0)
    (hR : f R ∉ diracStringPos) :
    curl3D A R = WithLp.toLp 2 ![-(d₂ * f R 0) / (2 * ‖f R‖ ^ 3),
      -(d₀ R * d₂ * f R 1) / (2 * ‖f R‖ ^ 3), -(d₀ R * f R 2) / (2 * ‖f R‖ ^ 3)] := by
  have hnorm_ne : ‖f R‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ hR (h0 ▸ zero_mem_diracStringPos)
  have hadd : 0 < ‖f R‖ + f R 2 := by simpa using paramRadius_add_z_pos (by simpa using hR)
  have hx : f R 0 ^ 2 = ‖f R‖ ^ 2 - f R 1 ^ 2 - f R 2 ^ 2 := by
    have h := paramRadius_sq_eq (f R); rw [paramRadius_apply] at h; linarith
  let D := 2 * ‖f R‖ * (‖f R‖ + f R 2)
  have hD_ne : D ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hnorm_ne) hadd.ne'
  let r' : ParamVec →L[ℝ] ℝ := (‖f R‖⁻¹) • innerSL ℝ (f R)
  let D' : ParamVec →L[ℝ] ℝ := (2 : ℝ) • ((‖f R‖ + f R 2) • r' + ‖f R‖ • (r' + coordCLM 2))
  have hR_norm : HasFDerivAt (fun y : ParamVec ↦ ‖y‖) r' (f R) := by
    have h := (hasStrictFDerivAt_norm_sq (f R)).hasFDerivAt.sqrt (pow_ne_zero 2 hnorm_ne)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    exact h.congr_fderiv (by ext v; simp [r', innerSL_apply_apply]; field_simp [hnorm_ne])
  have hD_deriv : HasFDerivAt (fun y : ParamVec ↦ 2 * ‖y‖ * (‖y‖ + y 2)) D' (f R) :=
    ((hR_norm.const_mul 2).fun_mul (hR_norm.fun_add (coordCLM 2).hasFDerivAt)).congr_fderiv
      (by ext v; simp [D', coordCLM]; ring)
  have hb0 : HasFDerivAt (fun y ↦ berryConnPos (f y) 0)
      ((D⁻¹ • coordCLM 1 - (f R 1 / D ^ 2) • D').comp (diagCLM ![d₀ R, 1, d₂])) R :=
    ((hasFDerivAt_fun_div_param (coordCLM 1).hasFDerivAt hD_deriv hD_ne).comp R hf)
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ berryConnPos_zero (f y))
  have hd0 : HasFDerivAt (fun y ↦ A y 0) (d₀ R •
      ((D⁻¹ • coordCLM 1 - (f R 1 / D ^ 2) • D').comp (diagCLM ![d₀ R, 1, d₂])) +
      (berryConnPos (f R) 0) • fderiv ℝ d₀ R) R :=
    (hd₀.hasFDerivAt.fun_mul hb0).congr_of_eventuallyEq (Filter.Eventually.of_forall hA0)
  have hd1 : HasFDerivAt (fun y ↦ A y 1)
      ((D⁻¹ • -coordCLM 0 - (-f R 0 / D ^ 2) • D').comp (diagCLM ![d₀ R, 1, d₂])) R :=
    ((hasFDerivAt_fun_div_param (coordCLM 0).hasFDerivAt.neg hD_deriv hD_ne).comp R hf)
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        simpa [coordCLM] using hA1 y)
  have hd2 : HasFDerivAt (fun y ↦ A y 2) (0 : ParamVec →L[ℝ] ℝ) R :=
    (hasFDerivAt_const (0 : ℝ) R).congr_of_eventuallyEq (Filter.Eventually.of_forall hA2)
  have he : ∀ j i : Fin 3, (EuclideanSpace.single j (1 : ℝ)) i = if i = j then 1 else 0 :=
    fun j i ↦ coordCLM_single i j
  have hL : ∀ (L : ParamVec →L[ℝ] ℝ) (j : Fin 3), (L.comp (diagCLM ![d₀ R, 1, d₂]))
      (EuclideanSpace.single j 1) = ![d₀ R, 1, d₂] j * L (EuclideanSpace.single j 1) :=
    fun L j ↦ by simp [diagCLM_single]
  ext m
  fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [curl3D_apply_zero, partialDeriv3D_apply, partialDeriv3D_apply, hd2.fderiv, hd1.fderiv,
      zero_apply, basisVec3D_def, hL]
    simp only [sub_apply, add_apply, smul_apply, neg_apply, r', D', innerSL_apply_apply,
      PiLp.inner_apply, Fin.sum_univ_three, Fin.isValue, RCLike.inner_apply, conj_trivial,
      smul_eq_mul, he, D, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    norm_num [coordCLM]; field_simp [hnorm_ne, hadd.ne']; ring
  · rw [curl3D_apply_one, partialDeriv3D_apply, partialDeriv3D_apply, hd0.fderiv, hd2.fderiv,
      zero_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hd₀2, mul_zero,
      add_zero, basisVec3D_def, hL]
    simp only [sub_apply, add_apply, smul_apply, r', D', innerSL_apply_apply, PiLp.inner_apply,
      Fin.sum_univ_three, Fin.isValue, RCLike.inner_apply, conj_trivial, smul_eq_mul, he, D,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    norm_num [coordCLM]; field_simp [hnorm_ne, hadd.ne']; ring
  · rw [curl3D_apply_two, partialDeriv3D_apply, partialDeriv3D_apply, hd1.fderiv, hd0.fderiv,
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hd₀1, mul_zero, add_zero,
      basisVec3D_def, basisVec3D_def, hL, hL]
    simp only [sub_apply, add_apply, smul_apply, neg_apply, r', D', innerSL_apply_apply,
      PiLp.inner_apply, Fin.sum_univ_three, Fin.isValue, RCLike.inner_apply, conj_trivial,
      smul_eq_mul, he, D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    norm_num [coordCLM]; field_simp [hnorm_ne, hadd.ne']; simp only [hx]; ring

/-- 3D curl of `doubleMonopoleConnPos z₀` off `doubleMonopoleMap z₀ ⁻¹' diracStringPos`. -/
theorem curl3D_doubleMonopoleConnPos {z₀ : ℝ} {R : ParamVec}
    (hR : doubleMonopoleMap z₀ R ∉ diracStringPos) :
    curl3D (doubleMonopoleConnPos z₀) R = WithLp.toLp 2
      ![-(R 2 * R 0) / ‖doubleMonopoleMap z₀ R‖ ^ 3,
        -(R 2 * R 1) / ‖doubleMonopoleMap z₀ R‖ ^ 3,
        -(R 2 ^ 2 - z₀ ^ 2) / (2 * ‖doubleMonopoleMap z₀ R‖ ^ 3)] := by
  have h := curl3D_berryConnPos_diag (A := doubleMonopoleConnPos z₀)
    (f := doubleMonopoleMap z₀) (d₀ := fun _ ↦ 1) (d₂ := 2 * R 2)
    (hasFDerivAt_doubleMonopoleMap z₀ R) (differentiableAt_const 1)
    (by simp) (by simp) (fun y ↦ by simp [doubleMonopoleConnPos_apply])
    (fun y ↦ by simp [doubleMonopoleConnPos_apply])
    (fun y ↦ by simp [doubleMonopoleConnPos_apply, berryConnPos_two]) hR
  rw [h]
  ext m; fin_cases m <;> simp [doubleMonopoleMap_two] <;> ring

/-- Away from $Z = 0$ and `doubleMonopoleMap z₀ ⁻¹' diracStringPos`, `curl3D` of
`doubleMonopoleConnPos z₀` equals the 3D 2-form pullback of `monopoleField (-1 / 2)`. -/
theorem curl3D_doubleMonopoleConnPos_eq_pullbackTwoForm3D {z₀ : ℝ} {R : ParamVec}
    (hR : doubleMonopoleMap z₀ R ∉ diracStringPos) (hZ : R 2 ≠ 0) :
    curl3D (doubleMonopoleConnPos z₀) R =
      VectorCalculus3D.pullbackTwoForm3D (doubleMonopoleMap z₀) (monopoleField (-1 / 2)) R := by
  rw [curl3D_doubleMonopoleConnPos hR,
    pullbackTwoForm3D_diag (jacobianMat3D_doubleMonopoleMap z₀ R)
      (fun i ↦ by fin_cases i <;> simp [hZ])]
  ext m; fin_cases m <;> simp [monopoleField_apply, doubleMonopoleMap_two] <;> ring

/-- Sign reversal of `curl3D (doubleMonopoleConnPos z₀)` between $(0, 0, \pm Z_0)$ (Fig. 4(a)). -/
theorem curl3D_doubleMonopoleConnPos_sign_reversal {z₀ ε : ℝ} (hz : 0 < z₀) (hε : 0 < ε) :
    curl3D (doubleMonopoleConnPos z₀) (WithLp.toLp 2 ![ε, 0, z₀]) 0 < 0 ∧
      0 < curl3D (doubleMonopoleConnPos z₀) (WithLp.toLp 2 ![ε, 0, -z₀]) 0 := by
  have hne : ∀ s, doubleMonopoleMap z₀ (WithLp.toLp 2 ![ε, 0, s]) ∉ diracStringPos :=
    fun s h ↦ by rw [mem_diracStringPos_iff] at h; linarith [show ε = 0 by simpa using h.1]
  have hn : ∀ s, 0 < ‖doubleMonopoleMap z₀ (WithLp.toLp 2 ![ε, 0, s])‖ :=
    fun s ↦ norm_pos_iff.mpr fun h0 ↦ hne s (h0 ▸ zero_mem_diracStringPos)
  rw [curl3D_doubleMonopoleConnPos (hne z₀), curl3D_doubleMonopoleConnPos (hne (-z₀))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  exact ⟨div_neg_of_neg_of_pos (by nlinarith) (pow_pos (hn z₀) 3),
    div_pos (by nlinarith) (pow_pos (hn (-z₀)) 3)⟩

private lemma hasFDerivAt_tripleMonopoleMap (x₁ x₂ x₃ : ℝ) (R : ParamVec) :
    HasFDerivAt (tripleMonopoleMap x₁ x₂ x₃) (diagCLM ![(R 0 - x₂) * (R 0 - x₃) +
      (R 0 - x₁) * (R 0 - x₃) + (R 0 - x₁) * (R 0 - x₂), 1, 1]) R :=
  hasFDerivAt_diag fun i ↦ by
    fin_cases i
    · have hp0 := (coordCLM 0).hasFDerivAt (x := R)
      simpa [tripleMonopoleMap_zero] using (((hp0.sub_const x₁).fun_mul
        (hp0.sub_const x₂)).fun_mul (hp0.sub_const x₃)).congr_fderiv
          (by ext v; simp [coordCLM]; ring)
    · simpa [tripleMonopoleMap_one] using (coordCLM 1).hasFDerivAt (x := R)
    · simpa [tripleMonopoleMap_two] using (coordCLM 2).hasFDerivAt (x := R)

/-- Differentiability of `tripleMonopoleMap x₁ x₂ x₃` at every `R`. -/
theorem differentiableAt_tripleMonopoleMap (x₁ x₂ x₃ : ℝ) (R : ParamVec) :
    DifferentiableAt ℝ (tripleMonopoleMap x₁ x₂ x₃) R :=
  (hasFDerivAt_tripleMonopoleMap x₁ x₂ x₃ R).differentiableAt

/-- Explicit Fréchet derivative action of `tripleMonopoleMap x₁ x₂ x₃`. -/
theorem fderiv_tripleMonopoleMap_apply (x₁ x₂ x₃ : ℝ) (R v : ParamVec) :
    fderiv ℝ (tripleMonopoleMap x₁ x₂ x₃) R v = WithLp.toLp 2 ![((R 0 - x₂) * (R 0 - x₃) +
      (R 0 - x₁) * (R 0 - x₃) + (R 0 - x₁) * (R 0 - x₂)) * v 0, v 1, v 2] := by
  rw [(hasFDerivAt_tripleMonopoleMap x₁ x₂ x₃ R).fderiv]
  ext i; fin_cases i <;> simp [diagCLM, coordCLM]

/-- Jacobian matrix of `tripleMonopoleMap x₁ x₂ x₃` equals `Matrix.diagonal ![p'(R 0), 1, 1]`. -/
theorem jacobianMat3D_tripleMonopoleMap (x₁ x₂ x₃ : ℝ) (R : ParamVec) :
    jacobianMat3D (tripleMonopoleMap x₁ x₂ x₃) R = Matrix.diagonal ![(R 0 - x₂) * (R 0 - x₃) +
      (R 0 - x₁) * (R 0 - x₃) + (R 0 - x₁) * (R 0 - x₂), 1, 1] :=
  jacobianMat3D_eq_diagonal_of_hasFDerivAt (hasFDerivAt_tripleMonopoleMap x₁ x₂ x₃ R)

/-- Jacobian determinant of `tripleMonopoleMap x₁ x₂ x₃` equals $p'(X)$. -/
theorem det_jacobianMat3D_tripleMonopoleMap (x₁ x₂ x₃ : ℝ) (R : ParamVec) :
    (jacobianMat3D (tripleMonopoleMap x₁ x₂ x₃) R).det =
      (R 0 - x₂) * (R 0 - x₃) + (R 0 - x₁) * (R 0 - x₃) + (R 0 - x₁) * (R 0 - x₂) := by
  rw [jacobianMat3D_tripleMonopoleMap, Matrix.det_diagonal, Fin.prod_univ_three]; norm_num

/-- Alternating Jacobian determinant signs $(+, -, +)$ at $(X_k, 0, 0)$ for $X_1 < X_2 < X_3$. -/
theorem det_jacobianMat3D_tripleMonopoleMap_alternating {x₁ x₂ x₃ : ℝ}
    (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    0 < (jacobianMat3D (tripleMonopoleMap x₁ x₂ x₃) (WithLp.toLp 2 ![x₁, 0, 0])).det ∧
      (jacobianMat3D (tripleMonopoleMap x₁ x₂ x₃) (WithLp.toLp 2 ![x₂, 0, 0])).det < 0 ∧
      0 < (jacobianMat3D (tripleMonopoleMap x₁ x₂ x₃) (WithLp.toLp 2 ![x₃, 0, 0])).det := by
  simp only [det_jacobianMat3D_tripleMonopoleMap, Matrix.cons_val_zero, sub_self, mul_zero,
    zero_mul, add_zero, zero_add]
  exact ⟨mul_pos_of_neg_of_neg (sub_neg.mpr h12) (sub_neg.mpr (h12.trans h23)),
    mul_neg_of_pos_of_neg (sub_pos.mpr h12) (sub_neg.mpr h23),
    mul_pos (sub_pos.mpr (h12.trans h23)) (sub_pos.mpr h23)⟩

/-- Fig. 4(b) benchmark Jacobian determinants at $-1/2, 1/5, 4/5$: $91/100, -21/50, 39/50$. -/
theorem det_jacobianMat3D_tripleMonopoleMap_benchmark :
    (jacobianMat3D (tripleMonopoleMap (-(1 / 2)) (1 / 5) (4 / 5))
        (WithLp.toLp 2 ![-(1 / 2), 0, 0])).det = 91 / 100 ∧
      (jacobianMat3D (tripleMonopoleMap (-(1 / 2)) (1 / 5) (4 / 5))
        (WithLp.toLp 2 ![1 / 5, 0, 0])).det = -(21 / 50) ∧
      (jacobianMat3D (tripleMonopoleMap (-(1 / 2)) (1 / 5) (4 / 5))
        (WithLp.toLp 2 ![4 / 5, 0, 0])).det = 39 / 50 := by
  simp only [det_jacobianMat3D_tripleMonopoleMap, Matrix.cons_val_zero]; norm_num

/-- Pulled-back $E_+$ Berry connection along `tripleMonopoleMap x₁ x₂ x₃` via
`VectorCalculus3D.pullbackOneForm3D`. -/
def tripleMonopoleConnPos (x₁ x₂ x₃ : ℝ) (R : ParamVec) : ParamVec :=
  VectorCalculus3D.pullbackOneForm3D (tripleMonopoleMap x₁ x₂ x₃) berryConnPos R

lemma tripleMonopoleConnPos_def (x₁ x₂ x₃ : ℝ) (R : ParamVec) :
    tripleMonopoleConnPos x₁ x₂ x₃ R =
      VectorCalculus3D.pullbackOneForm3D (tripleMonopoleMap x₁ x₂ x₃) berryConnPos R := (rfl)

@[simp, grind =] lemma tripleMonopoleConnPos_apply (x₁ x₂ x₃ : ℝ) (R : ParamVec) (i : Fin 3) :
    tripleMonopoleConnPos x₁ x₂ x₃ R i =
      ![(R 0 - x₂) * (R 0 - x₃) + (R 0 - x₁) * (R 0 - x₃) + (R 0 - x₁) * (R 0 - x₂), 1, 1] i *
        berryConnPos (tripleMonopoleMap x₁ x₂ x₃ R) i := by
  rw [tripleMonopoleConnPos_def, pullbackOneForm3D_apply, jacobianMat3D_tripleMonopoleMap]
  fin_cases i <;> simp [matAct3D_apply, Fin.sum_univ_three]

/-- Explicit coordinate formula for `tripleMonopoleConnPos`. -/
theorem tripleMonopoleConnPos_eq (x₁ x₂ x₃ : ℝ) (R : ParamVec) :
    tripleMonopoleConnPos x₁ x₂ x₃ R = WithLp.toLp 2
      ![((R 0 - x₂) * (R 0 - x₃) + (R 0 - x₁) * (R 0 - x₃) + (R 0 - x₁) * (R 0 - x₂)) *
          berryConnPos (tripleMonopoleMap x₁ x₂ x₃ R) 0,
        berryConnPos (tripleMonopoleMap x₁ x₂ x₃ R) 1, 0] := by
  ext i; fin_cases i <;> simp [berryConnPos_two]

/-- `tripleMonopoleConnPos x₁ x₂ x₃` pulls back `berryConnOneForm berryConnPos`. -/
theorem tripleMonopoleConnPos_pullback (x₁ x₂ x₃ : ℝ) (R v : ParamVec) :
    ⟪tripleMonopoleConnPos x₁ x₂ x₃ R, v⟫_ℝ =
      berryConnOneForm berryConnPos (tripleMonopoleMap x₁ x₂ x₃ R)
        ![fderiv ℝ (tripleMonopoleMap x₁ x₂ x₃) R v] := by
  rw [tripleMonopoleConnPos_eq, berryConnOneForm_apply, fderiv_tripleMonopoleMap_apply,
    PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [RCLike.inner_apply, berryConnPos_two]; ring

private lemma hasFDerivAt_triplePolyDeriv (x₁ x₂ x₃ : ℝ) (R : ParamVec) :
    ∃ c : ℝ, HasFDerivAt (fun y : ParamVec ↦ (y 0 - x₂) * (y 0 - x₃) +
      (y 0 - x₁) * (y 0 - x₃) + (y 0 - x₁) * (y 0 - x₂)) (c • coordCLM 0) R := by
  have h0 := (coordCLM 0).hasFDerivAt (x := R)
  refine ⟨(R 0 - x₃) + (R 0 - x₂) + ((R 0 - x₃) + (R 0 - x₁)) + ((R 0 - x₂) + (R 0 - x₁)),
    ((((h0.sub_const x₂).fun_mul (h0.sub_const x₃)).fun_add
      ((h0.sub_const x₁).fun_mul (h0.sub_const x₃))).fun_add
      ((h0.sub_const x₁).fun_mul (h0.sub_const x₂))).congr_fderiv ?_⟩
  ext v; simp [coordCLM]; ring

/-- 3D curl of `tripleMonopoleConnPos x₁ x₂ x₃` off `tripleMonopoleMap x₁ x₂ x₃ ⁻¹' diracStringPos`.
-/
theorem curl3D_tripleMonopoleConnPos {x₁ x₂ x₃ : ℝ} {R : ParamVec}
    (hR : tripleMonopoleMap x₁ x₂ x₃ R ∉ diracStringPos) :
    curl3D (tripleMonopoleConnPos x₁ x₂ x₃) R = WithLp.toLp 2
      ![-((R 0 - x₁) * (R 0 - x₂) * (R 0 - x₃)) / (2 * ‖tripleMonopoleMap x₁ x₂ x₃ R‖ ^ 3),
        -(((R 0 - x₂) * (R 0 - x₃) + (R 0 - x₁) * (R 0 - x₃) +
            (R 0 - x₁) * (R 0 - x₂)) * R 1) / (2 * ‖tripleMonopoleMap x₁ x₂ x₃ R‖ ^ 3),
        -(((R 0 - x₂) * (R 0 - x₃) + (R 0 - x₁) * (R 0 - x₃) +
            (R 0 - x₁) * (R 0 - x₂)) * R 2) / (2 * ‖tripleMonopoleMap x₁ x₂ x₃ R‖ ^ 3)] := by
  obtain ⟨c, hdc⟩ := hasFDerivAt_triplePolyDeriv x₁ x₂ x₃ R
  have hd01 : fderiv ℝ (fun y : ParamVec ↦ (y 0 - x₂) * (y 0 - x₃) +
      (y 0 - x₁) * (y 0 - x₃) + (y 0 - x₁) * (y 0 - x₂)) R (basisVec3D 1) = 0 := by
    rw [hdc.fderiv, basisVec3D_def, smul_apply, coordCLM_single]; simp
  have hd02 : fderiv ℝ (fun y : ParamVec ↦ (y 0 - x₂) * (y 0 - x₃) +
      (y 0 - x₁) * (y 0 - x₃) + (y 0 - x₁) * (y 0 - x₂)) R (basisVec3D 2) = 0 := by
    rw [hdc.fderiv, basisVec3D_def, smul_apply, coordCLM_single]; simp
  have h := curl3D_berryConnPos_diag (A := tripleMonopoleConnPos x₁ x₂ x₃)
    (f := tripleMonopoleMap x₁ x₂ x₃) (d₀ := fun y ↦ (y 0 - x₂) * (y 0 - x₃) +
      (y 0 - x₁) * (y 0 - x₃) + (y 0 - x₁) * (y 0 - x₂)) (d₂ := 1)
    (hasFDerivAt_tripleMonopoleMap x₁ x₂ x₃ R) hdc.differentiableAt hd01 hd02
    (fun y ↦ by simp) (fun y ↦ by simp) (fun y ↦ by simp [berryConnPos_two]) hR
  rw [h]
  ext m; fin_cases m <;> simp [tripleMonopoleMap_zero, tripleMonopoleMap_one,
    tripleMonopoleMap_two]

/-- Wherever $p'(X) \neq 0$ and off `tripleMonopoleMap x₁ x₂ x₃ ⁻¹' diracStringPos`, `curl3D` of
`tripleMonopoleConnPos x₁ x₂ x₃` equals the 3D 2-form pullback of `monopoleField (-1 / 2)`. -/
theorem curl3D_tripleMonopoleConnPos_eq_pullbackTwoForm3D {x₁ x₂ x₃ : ℝ} {R : ParamVec}
    (hR : tripleMonopoleMap x₁ x₂ x₃ R ∉ diracStringPos)
    (hp : (R 0 - x₂) * (R 0 - x₃) + (R 0 - x₁) * (R 0 - x₃) + (R 0 - x₁) * (R 0 - x₂) ≠ 0) :
    curl3D (tripleMonopoleConnPos x₁ x₂ x₃) R =
      VectorCalculus3D.pullbackTwoForm3D (tripleMonopoleMap x₁ x₂ x₃)
        (monopoleField (-1 / 2)) R := by
  rw [curl3D_tripleMonopoleConnPos hR,
    pullbackTwoForm3D_diag (jacobianMat3D_tripleMonopoleMap x₁ x₂ x₃ R)
      (fun i ↦ by fin_cases i <;> simp [hp])]
  ext m
  fin_cases m <;>
    simp [monopoleField_apply, tripleMonopoleMap_zero, tripleMonopoleMap_one,
      tripleMonopoleMap_two] <;> ring

/-- Alternating sign $(-, +, -)$ of the Z-component of `curl3D (tripleMonopoleConnPos x₁ x₂ x₃)`
above $(X_k, 0, 0)$ at $(X_k, 0, \varepsilon)$ ($\varepsilon > 0$) when $X_1 < X_2 < X_3$
(Fig. 4(b)). -/
theorem curl3D_tripleMonopoleConnPos_alternating {x₁ x₂ x₃ ε : ℝ}
    (h12 : x₁ < x₂) (h23 : x₂ < x₃) (hε : 0 < ε) :
    curl3D (tripleMonopoleConnPos x₁ x₂ x₃) (WithLp.toLp 2 ![x₁, 0, ε]) 2 < 0 ∧
      0 < curl3D (tripleMonopoleConnPos x₁ x₂ x₃) (WithLp.toLp 2 ![x₂, 0, ε]) 2 ∧
      curl3D (tripleMonopoleConnPos x₁ x₂ x₃) (WithLp.toLp 2 ![x₃, 0, ε]) 2 < 0 := by
  have hne : ∀ x : ℝ, tripleMonopoleMap x₁ x₂ x₃ (WithLp.toLp 2 ![x, 0, ε]) ∉ diracStringPos :=
    fun x h ↦ by rw [mem_diracStringPos_iff] at h; linarith [show ε ≤ 0 by simpa using h.2.2]
  have hn : ∀ x : ℝ, 0 < ‖tripleMonopoleMap x₁ x₂ x₃ (WithLp.toLp 2 ![x, 0, ε])‖ :=
    fun x ↦ norm_pos_iff.mpr fun h0 ↦ hne x (h0 ▸ zero_mem_diracStringPos)
  rw [curl3D_tripleMonopoleConnPos (hne x₁), curl3D_tripleMonopoleConnPos (hne x₂),
    curl3D_tripleMonopoleConnPos (hne x₃)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    sub_self, mul_zero, zero_mul, add_zero, zero_add]
  have hp1 : 0 < (x₁ - x₂) * (x₁ - x₃) :=
    mul_pos_of_neg_of_neg (sub_neg.mpr h12) (sub_neg.mpr (h12.trans h23))
  have hp2 : (x₂ - x₁) * (x₂ - x₃) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr h12) (sub_neg.mpr h23)
  have hp3 : 0 < (x₃ - x₁) * (x₃ - x₂) :=
    mul_pos (sub_pos.mpr (h12.trans h23)) (sub_pos.mpr h23)
  exact ⟨div_neg_of_neg_of_pos (by nlinarith) (mul_pos two_pos (pow_pos (hn x₁) 3)),
    div_pos (by nlinarith) (mul_pos two_pos (pow_pos (hn x₂) 3)),
    div_neg_of_neg_of_pos (by nlinarith) (mul_pos two_pos (pow_pos (hn x₃) 3))⟩

/-- Real part of `complexBerryConn (eigenStatePos ∘ doubleMonopoleMap z₀)` equals
`doubleMonopoleConnPos z₀` off `doubleMonopoleMap z₀ ⁻¹' diracStringPos`. -/
theorem complexBerryConn_doubleMonopole_re {z₀ : ℝ} {R : ParamVec}
    (hR : doubleMonopoleMap z₀ R ∉ diracStringPos) (k : Fin 3) :
    (complexBerryConn (eigenStatePos ∘ doubleMonopoleMap z₀) R
      (EuclideanSpace.single k 1)).re = doubleMonopoleConnPos z₀ R k := by
  rw [complexBerryConn_comp (differentiableAt_doubleMonopoleMap z₀ R)
    (hasFDerivAt_eigenStatePos (not_mem_diracStringPos_ne_zero hR)).differentiableAt,
    (hasFDerivAt_doubleMonopoleMap z₀ R).fderiv, diagCLM_single, map_smul, Complex.real_smul,
    Complex.re_ofReal_mul, complexBerryConn_eigenStatePos_re hR]
  fin_cases k <;> simp [doubleMonopoleConnPos_apply, berryConnPos_two]

/-- Real part of `complexBerryConn (eigenStatePos ∘ tripleMonopoleMap x₁ x₂ x₃)` equals
`tripleMonopoleConnPos x₁ x₂ x₃` off `tripleMonopoleMap x₁ x₂ x₃ ⁻¹' diracStringPos`. -/
theorem complexBerryConn_tripleMonopole_re {x₁ x₂ x₃ : ℝ} {R : ParamVec}
    (hR : tripleMonopoleMap x₁ x₂ x₃ R ∉ diracStringPos) (k : Fin 3) :
    (complexBerryConn (eigenStatePos ∘ tripleMonopoleMap x₁ x₂ x₃) R
      (EuclideanSpace.single k 1)).re = tripleMonopoleConnPos x₁ x₂ x₃ R k := by
  rw [complexBerryConn_comp (differentiableAt_tripleMonopoleMap x₁ x₂ x₃ R)
    (hasFDerivAt_eigenStatePos (not_mem_diracStringPos_ne_zero hR)).differentiableAt,
    (hasFDerivAt_tripleMonopoleMap x₁ x₂ x₃ R).fderiv, diagCLM_single, map_smul, Complex.real_smul,
    Complex.re_ofReal_mul, complexBerryConn_eigenStatePos_re hR]
  fin_cases k <;> simp [tripleMonopoleConnPos_apply, berryConnPos_two]

/-- Geometric phase along a horizontal circle of radius `r > 0` at height `z` in
double-monopole parameter space. -/
theorem doubleMonopole_horizontalCircle_phase {z₀ r z : ℝ} (hr : 0 < r) :
    TauCeti.pathIntegral (berryConnOneForm (doubleMonopoleConnPos z₀))
        (fun θ ↦ WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ, z]) 0 (2 * Real.pi) =
      -Real.pi * (1 - (z ^ 2 - z₀ ^ 2) / Real.sqrt (r ^ 2 + (z ^ 2 - z₀ ^ 2) ^ 2)) := by
  let γ : ℝ → ParamVec := fun θ ↦ WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ, z]
  let w : ℝ := z ^ 2 - z₀ ^ 2
  let R₀ : ℝ := Real.sqrt (r ^ 2 + w ^ 2)
  have hR₀_pos : 0 < R₀ := Real.sqrt_pos.mpr (by positivity)
  have hR₀_sq : R₀ ^ 2 = r ^ 2 + w ^ 2 := Real.sq_sqrt (by positivity)
  have hnorm : ∀ θ : ℝ, ‖doubleMonopoleMap z₀ (γ θ)‖ = R₀ := fun θ ↦ by
    have hsq : ‖doubleMonopoleMap z₀ (γ θ)‖ ^ 2 = R₀ ^ 2 := by
      rw [← paramRadius_apply, paramRadius_sq_eq, hR₀_sq]; simp [γ, w]
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
    nlinarith [norm_nonneg (doubleMonopoleMap z₀ (γ θ))]
  have hγ : ∀ θ, HasDerivAt γ (WithLp.toLp 2 ![-(r * Real.sin θ), r * Real.cos θ, 0]) θ :=
    fun θ ↦ by
    have h1 := ((Real.hasDerivAt_cos θ).const_mul r).smul_const (WithLp.toLp 2 ![(1 : ℝ), 0, 0])
    have h2 := ((Real.hasDerivAt_sin θ).const_mul r).smul_const (WithLp.toLp 2 ![(0 : ℝ), 1, 0])
    convert (h1.fun_add h2).add_const (WithLp.toLp 2 ![0, 0, z]) using 1
    · ext θ' i; fin_cases i <;> simp [γ]
    · ext i; fin_cases i <;> simp [mul_neg]
  rw [show (fun θ ↦ WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ, z]) = γ from rfl,
    TauCeti.pathIntegral_def, intervalIntegral.integral_congr
      (g := fun _ ↦ -(1 - w / R₀) / 2) fun θ _ ↦ ?_, intervalIntegral.integral_const]
  · simp only [sub_zero, smul_eq_mul, w, R₀]; ring
  · rw [berryConnOneForm_eval_vel, (hγ θ).deriv, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, doubleMonopoleConnPos_apply,
      berryConnPos_zero, berryConnPos_one, berryConnPos_two, hnorm, doubleMonopoleMap_zero,
      doubleMonopoleMap_one, doubleMonopoleMap_two, γ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
    have hadd : R₀ + (z ^ 2 - z₀ ^ 2) ≠ 0 := by dsimp only [w] at hR₀_sq; nlinarith [pow_pos hr 2]
    have hsc : r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) = (R₀ - w) * (R₀ + w) := by
      rw [Real.sin_sq_add_cos_sq]; linarith
    field_simp [hR₀_pos.ne', hadd]; dsimp only [w] at hsc ⊢; linear_combination -hsc

private lemma tendsto_doubleMonopole_horizontalCircle_phase_aux {z₀ z : ℝ}
    (hw : z ^ 2 - z₀ ^ 2 ≠ 0) : Filter.Tendsto
      (fun r ↦ TauCeti.pathIntegral (berryConnOneForm (doubleMonopoleConnPos z₀))
        (fun θ ↦ WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ, z]) 0 (2 * Real.pi))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-Real.pi * (1 - (z ^ 2 - z₀ ^ 2) / |z ^ 2 - z₀ ^ 2|))) := by
  have hcont : Continuous fun r : ℝ ↦
      -Real.pi * (1 - (z ^ 2 - z₀ ^ 2) / Real.sqrt (r ^ 2 + (z ^ 2 - z₀ ^ 2) ^ 2)) := by
    fun_prop (disch := intro r; exact ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  have hval : -Real.pi * (1 - (z ^ 2 - z₀ ^ 2) / Real.sqrt ((0 : ℝ) ^ 2 + (z ^ 2 - z₀ ^ 2) ^ 2)) =
      -Real.pi * (1 - (z ^ 2 - z₀ ^ 2) / |z ^ 2 - z₀ ^ 2|) := by
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
  exact ((hval ▸ hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr'
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hr ↦
      (doubleMonopole_horizontalCircle_phase hr).symm)

/-- Small-radius limit of `doubleMonopole_horizontalCircle_phase` between the two monopoles
($z^2 < z_0^2$): the geometric phase approaches $-2\pi$. -/
theorem tendsto_doubleMonopole_horizontalCircle_phase_inside {z₀ z : ℝ} (hz : z ^ 2 < z₀ ^ 2) :
    Filter.Tendsto
      (fun r ↦ TauCeti.pathIntegral (berryConnOneForm (doubleMonopoleConnPos z₀))
        (fun θ ↦ WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ, z]) 0 (2 * Real.pi))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(2 * Real.pi))) := by
  have hw : z ^ 2 - z₀ ^ 2 < 0 := sub_neg.mpr hz
  have hval : -Real.pi * (1 - (z ^ 2 - z₀ ^ 2) / |z ^ 2 - z₀ ^ 2|) = -(2 * Real.pi) := by
    rw [abs_of_neg hw]; field_simp [hw.ne]; ring
  exact hval ▸ tendsto_doubleMonopole_horizontalCircle_phase_aux hw.ne

/-- Small-radius limit of `doubleMonopole_horizontalCircle_phase` outside the two monopoles
($z_0^2 < z^2$): the geometric phase approaches $0$. -/
theorem tendsto_doubleMonopole_horizontalCircle_phase_outside {z₀ z : ℝ} (hz : z₀ ^ 2 < z ^ 2) :
    Filter.Tendsto
      (fun r ↦ TauCeti.pathIntegral (berryConnOneForm (doubleMonopoleConnPos z₀))
        (fun θ ↦ WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ, z]) 0 (2 * Real.pi))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hw : 0 < z ^ 2 - z₀ ^ 2 := sub_pos.mpr hz
  simpa [abs_of_pos hw, div_self hw.ne'] using
    tendsto_doubleMonopole_horizontalCircle_phase_aux hw.ne'

/-! ### 5. Adiabatic Path-Integral Witness on Spherical Circuits -/

/-- Joint non-vacuity witness for `adiabaticPathState_projected_schrodinger` and
`adiabaticPathState_norm_eq` along any latitude circuit `unitSphereCircuit z` with
$z \in (-1, 1]$. -/
theorem unitSphereCircuit_adiabaticPathState {z : ℝ} (hz : z ∈ Set.Ioc (-1 : ℝ) 1) (t : ℝ) :
    ⟪eigenStatePos (unitSphereCircuit z t),
        Complex.I • deriv (adiabaticPathState eigenStatePos eigenEnergyPos
            (unitSphereCircuit z)) t -
          actSpinor (diracHam (unitSphereCircuit z t))
            (adiabaticPathState eigenStatePos eigenEnergyPos (unitSphereCircuit z) t)⟫_ℂ = 0 ∧
      ‖adiabaticPathState eigenStatePos eigenEnergyPos (unitSphereCircuit z) t‖ =
        ‖eigenStatePos (unitSphereCircuit z 0)‖ := by
  have hR : ContDiff ℝ 1 (unitSphereCircuit z) := by
    rw [show unitSphereCircuit z = (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm ∘
        fun θ : ℝ ↦ ![Real.sqrt (1 - z ^ 2) * Real.cos θ,
          Real.sqrt (1 - z ^ 2) * Real.sin θ, z] from by
      ext θ i; fin_cases i <;> simp [unitSphereCircuit_def]]
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp <|
      contDiff_pi.mpr fun i ↦ by
        fin_cases i <;> [exact contDiff_const.mul Real.contDiff_cos;
          exact contDiff_const.mul Real.contDiff_sin; exact contDiff_const]
  have hV : ∀ s, ContDiffAt ℝ 1 eigenStatePos (unitSphereCircuit z s) := fun s ↦
    contDiffAt_eigenStatePos fun h0 ↦ by
      have hn := unitSphereCircuit_norm ⟨hz.1.le, hz.2⟩ s; rw [h0, norm_zero] at hn; norm_num at hn
  have hVne : ∀ s, eigenStatePos (unitSphereCircuit z s) ≠ 0 :=
    fun s ↦ eigenStatePos_ne_zero_of_notMem (unitSphereCircuit_not_mem_diracStringPos hz s)
  have hcontE : Continuous fun s ↦ eigenEnergyPos (unitSphereCircuit z s) := by
    simp only [eigenEnergyPos_apply]; exact hR.continuous.norm
  exact ⟨adiabaticPathState_projected_schrodinger diracHam eigenEnergyPos eigenStatePos
      (unitSphereCircuit z) hR hV hVne hcontE (diracHam_mulVec_eigenStatePos _),
    adiabaticPathState_norm_eq eigenStatePos eigenEnergyPos (unitSphereCircuit z)
      (fun s _ ↦ (hV s).differentiableAt one_ne_zero) (fun s _ ↦ hVne s)
      (fun s _ ↦ hR.differentiable one_ne_zero s)
      (continuous_complexBerryConn_along hR hV hVne).continuousOn⟩

end Papers.arxiv_2409_02144
