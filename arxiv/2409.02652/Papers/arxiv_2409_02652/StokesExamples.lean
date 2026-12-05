module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Badahmane, A. Ratnani, H. Sadok, "Novel
   Approach for solving the discrete Stokes problems based on Augmented Lagrangian and Global
   Techniques: Application to Saddle-Point Linear Systems from Incompressible flow",
   arXiv:2409.02652, https://arxiv.org/abs/2409.02652. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2409.02652/README.md.
-/

public import Papers.arxiv_2409_02652.AugmentedLagrangian2x2
public import Papers.arxiv_2409_02652.AugmentedLagrangian3x3
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Numerical Benchmark Geometry, Mixed Finite-Element Nodal Sets, and Taylor–Hood Witness

Formalization of Section 4 (`\section{Numerical results}\label{Numerical}`, lines 563–1165)
and concrete Taylor–Hood finite-element instantiation of Sections 1–3 for A. Badahmane,
A. Ratnani, and H. Sadok, *Novel Approach for solving the discrete Stokes problems based on
Augmented Lagrangian and Global Techniques with applications for Stokes problems*
(`arXiv:2409.02652v1`, `CC0 1.0`), `Novel.tex`.

## Main declarations

* **GMRES stopping criterion & error metrics (`\label{Numerical}`, lines 565–578)**:
  `Papers.«arxiv-2409.02652».relativeError`,
  `Papers.«arxiv-2409.02652».relativeResidual`,
  `Papers.«arxiv-2409.02652».SatisfiesGmresStopTol`,
  `Papers.«arxiv-2409.02652».relativeError_eq_zero_of_eq`,
  `Papers.«arxiv-2409.02652».relativeResidual_eq_zero_of_mulVec_eq`.
* **Backward-facing step domain & TikZ nodal positions (Examples 4.1–4.2, Figs. `\ref{nodal}`,
  `\ref{nodal2}`)**:
  `Papers.«arxiv-2409.02652».backwardFacingStepOmega`,
  `Papers.«arxiv-2409.02652».backwardFacingStepInflow`,
  `Papers.«arxiv-2409.02652».backwardFacingStepOutflow`,
  `Papers.«arxiv-2409.02652».backwardFacingStepInflowProfile`,
  `Papers.«arxiv-2409.02652».referenceElementRect`,
  `Papers.«arxiv-2409.02652».q2VelocityNodes`,
  `Papers.«arxiv-2409.02652».q2p1PressureNodes`,
  `Papers.«arxiv-2409.02652».q2q1PressureNodes`,
  `Papers.«arxiv-2409.02652».refToUnitSquare`.
* **Concrete `(0, 1)²` Taylor–Hood witness & end-to-end instantiation**:
  `Papers.«arxiv-2409.02652».unitSquareOmega`,
  `Papers.«arxiv-2409.02652».witnessVelScalar`,
  `Papers.«arxiv-2409.02652».witnessPressScalar`,
  `Papers.«arxiv-2409.02652».witnessMassMatrix`,
  `Papers.«arxiv-2409.02652».posDef_witnessStiffness`,
  `Papers.«arxiv-2409.02652».posDef_witnessMass`,
  `Papers.«arxiv-2409.02652».hasFullRowRank_witnessDiv`,
  `Papers.«arxiv-2409.02652».isUnit_saddle3x3_witness`,
  `Papers.«arxiv-2409.02652».existsUnique_witness_discreteStokesWeak`,
  `Papers.«arxiv-2409.02652».isUnit_gradDivSaddle3x3_witness`,
  `Papers.«arxiv-2409.02652».alPrecond3x3X_witness_exact_solve`,
  `Papers.«arxiv-2409.02652».globalCGIterate_witness_exact_two_steps`,
  `Papers.«arxiv-2409.02652».gmresIterate_alPrecond2x2_witness_exact_six_steps`.

## Source correspondence

Corresponds to `Novel.tex`, Section 4 (lines 563–1165):
- GMRES stopping criterion `\|b - \mathcal{A} x_k\|_2 \le 10^{-7} \|b\|_2`, `\mathrm{Err}`, and
  `\mathrm{Res}` (lines 565–578)
- Example 4.1 (`\label{ex3}`, lines 579–620): domain
  `\Omega_{\rightangle} = (-1, 5) \times (-1, 1)`, inflow `(x = -1; 0 \le y \le 1)`,
  outflow `(x = 5; -1 < y < 1)`, and Fig. `\ref{nodal}` (`Q_2 - P_1` nodal positions)
- Example 4.2 (lines 870–918): Taylor–Hood `Q_2 - Q_1` nodal positions in Fig. `\ref{nodal2}`.
-/

@[expose] public section

namespace Papers.arxiv_2409_02652

open MeasureTheory PaperLib.FiniteElement.TaylorHood
open scoped Matrix InnerProductSpace

private lemma partialX_eq (φ : Vec2 → ℝ) (x : Vec2) :
    partialX φ x = deriv (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 :=
  rfl
private lemma partialY_eq (φ : Vec2 → ℝ) (x : Vec2) :
    partialY φ x = deriv (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 :=
  rfl
private lemma grad2D_eq (φ : Vec2 → ℝ) (x : Vec2) :
    grad2D φ x = vec2 (partialX φ x) (partialY φ x) := rfl
private lemma div2D_eq (u : Vec2 → Vec2) (x : Vec2) :
    div2D u x = partialX (fun y ↦ u y 0) x + partialY (fun y ↦ u y 1) x := rfl
private lemma gradColon2D_eq (u v : Vec2 → Vec2) (x : Vec2) :
    gradColon2D u v x = ⟪grad2D (fun y ↦ u y 0) x, grad2D (fun y ↦ v y 0) x⟫_ℝ +
      ⟪grad2D (fun y ↦ u y 1) x, grad2D (fun y ↦ v y 1) x⟫_ℝ := rfl
private lemma grad2D_const_zero (x : Vec2) : grad2D (fun _ ↦ (0 : ℝ)) x = 0 := by
  rw [grad2D_eq, partialX_const, partialY_const, vec2_zero_zero]

/-! ### 1. GMRES Stopping Criterion, Relative Error, and Relative Residual -/

section GmresMetrics

variable {ι : Type*} [Fintype ι]

/-- Relative Euclidean error `\mathrm{Err} := \|x_k - x^*\|_2 / \|x^*\|_2`. -/
noncomputable def relativeError (x_k x_star : ι → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (x_k - x_star)‖ / ‖WithLp.toLp 2 x_star‖

/-- Relative Euclidean residual `\mathrm{Res} := \|b - \mathcal{A} x_k\|_2 / \|b\|_2`. -/
noncomputable def relativeResidual (A : Matrix ι ι ℝ) (b x_k : ι → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (b - A *ᵥ x_k)‖ / ‖WithLp.toLp 2 b‖

/-- Outer GMRES relative-residual stopping criterion
`\|b - \mathcal{A} x_k\|_2 \le \mathrm{tol} \cdot \|b\|_2` (typically `\mathrm{tol} = 10^{-7}`). -/
def SatisfiesGmresStopTol (A : Matrix ι ι ℝ) (b x_k : ι → ℝ) (tol : ℝ) : Prop :=
  ‖WithLp.toLp 2 (b - A *ᵥ x_k)‖ ≤ tol * ‖WithLp.toLp 2 b‖

/-- At the exact solution `x_k = x^*`, the relative error vanishes. -/
theorem relativeError_eq_zero_of_eq {x_k x_star : ι → ℝ} (h : x_k = x_star) :
    relativeError x_k x_star = 0 := by
  simp [relativeError, h]

/-- At any exact solution `A *ᵥ x_k = b`, the relative residual vanishes and the `10^{-7}`
GMRES stopping criterion holds. -/
theorem relativeResidual_eq_zero_of_mulVec_eq {A : Matrix ι ι ℝ} {b x_k : ι → ℝ}
    (h : A *ᵥ x_k = b) :
    relativeResidual A b x_k = 0 ∧ SatisfiesGmresStopTol A b x_k ((10 : ℝ) ^ (-7 : ℤ)) := by
  have hzero : b - A *ᵥ x_k = 0 := sub_eq_zero.mpr h.symm
  refine ⟨by simp [relativeResidual, hzero], ?_⟩
  rw [SatisfiesGmresStopTol, hzero]
  simp only [WithLp.toLp_zero, norm_zero]
  positivity

end GmresMetrics

/-! ### 2. Backward-Facing Step Geometry and TikZ Mixed-Element Nodal Positions -/

section BenchmarkGeometry

/-- Backward-facing step duct `\Omega_{\rightangle} = (-1, 5) \times (-1, 1)`. -/
def backwardFacingStepOmega : Set Vec2 :=
  {x | x 0 ∈ Set.Ioo (-1) 5 ∧ x 1 ∈ Set.Ioo (-1) 1}

/-- Inflow boundary segment `\{(-1, y) : 0 \le y \le 1\}` of `\Omega_{\rightangle}`. -/
def backwardFacingStepInflow : Set Vec2 :=
  {x | x 0 = -1 ∧ x 1 ∈ Set.Icc 0 1}

/-- Outflow boundary segment `\{(5, y) : -1 < y < 1\}` of `\Omega_{\rightangle}`. -/
def backwardFacingStepOutflow : Set Vec2 :=
  {x | x 0 = 5 ∧ x 1 ∈ Set.Ioo (-1) 1}

/-- Parabolic Poiseuille inflow profile `u_{\mathrm{in}}(x, y) = (y(1 - y), 0)` supported on
`0 \le y \le 1`. -/
noncomputable def backwardFacingStepInflowProfile (x : Vec2) : Vec2 :=
  vec2 (x 1 * (1 - x 1)) 0

/-- The parabolic inflow profile vanishes at the upper and lower channel walls `y = 0` and
`y = 1`. -/
theorem backwardFacingStepInflowProfile_walls_zero {x : Vec2} (hy : x 1 = 0 ∨ x 1 = 1) :
    backwardFacingStepInflowProfile x = 0 := by
  ext i
  rcases hy with hy0 | hy1
  · fin_cases i <;> simp [backwardFacingStepInflowProfile, hy0]
  · fin_cases i <;> simp [backwardFacingStepInflowProfile, hy1]

/-- The parabolic inflow profile is divergence-free everywhere on `\mathbb{R}^2`. -/
theorem div2D_backwardFacingStepInflowProfile (x : Vec2) :
    div2D backwardFacingStepInflowProfile x = 0 := by
  rw [div2D_eq]
  simp only [backwardFacingStepInflowProfile, vec2_zero, vec2_one, partialY_const, add_zero]
  rw [partialX_eq]
  have hfun : (fun s : ℝ ↦ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 *
      (1 - (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1)) =
      fun _ : ℝ ↦ x 1 * (1 - x 1) := by
    ext s; simp
  rw [hfun]; simp

/-- Reference rectangle `[-4, 0] \times [1, 4]` in local coordinates
`(\mathcal{L}_1, \mathcal{L}_2)`. -/
def referenceElementRect : Set Vec2 :=
  {x | x 0 ∈ Set.Icc (-4) 0 ∧ x 1 ∈ Set.Icc 1 4}

/-- The 9 biquadratic `Q_2` velocity nodes `(E, A, Z, W, P, O, X, I, J)` on the reference
rectangle `[-4, 0] \times [1, 4]`. -/
noncomputable def q2VelocityNodes : Fin 9 → Vec2
  | 0 => vec2 0 4
  | 1 => vec2 (-2) 4
  | 2 => vec2 (-4) 4
  | 3 => vec2 (-4) 1
  | 4 => vec2 (-2) 1
  | 5 => vec2 0 1
  | 6 => vec2 0 (5 / 2)
  | 7 => vec2 (-2) (5 / 2)
  | 8 => vec2 (-4) (5 / 2)

/-- The 3 interior `P_1` pressure nodes `(H, K, Y)` of the `Q_2 - P_1` element on
`[-4, 0] \times [1, 4]`. -/
noncomputable def q2p1PressureNodes : Fin 3 → Vec2
  | 0 => vec2 (-2) (16 / 5)
  | 1 => vec2 (-11 / 10) (9 / 5)
  | 2 => vec2 (-27 / 10) (9 / 5)

/-- The 4 corner `Q_1` pressure nodes `(E, Z, W, O)` of the Taylor–Hood `Q_2 - Q_1` element on
`[-4, 0] \times [1, 4]`. -/
noncomputable def q2q1PressureNodes : Fin 4 → Vec2
  | 0 => vec2 0 4
  | 1 => vec2 (-4) 4
  | 2 => vec2 (-4) 1
  | 3 => vec2 0 1

/-- Affine reference-to-physical transformation mapping the TikZ reference rectangle
`[-4, 0] \times [1, 4]` onto `[0, 1]^2`. -/
noncomputable def refToUnitSquare (x : Vec2) : Vec2 :=
  vec2 ((x 0 + 4) / 4) ((x 1 - 1) / 3)

/-- All 9 `Q_2` velocity nodes lie in the reference rectangle `[-4, 0] \times [1, 4]`. -/
theorem q2VelocityNodes_mem_referenceElementRect (i : Fin 9) :
    q2VelocityNodes i ∈ referenceElementRect := by
  fin_cases i <;> simp [q2VelocityNodes, referenceElementRect] <;> norm_num

/-- All 3 `Q_2 - P_1` pressure nodes lie strictly in the interior `(-4, 0) \times (1, 4)` of the
reference element. -/
theorem q2p1PressureNodes_mem_interior (j : Fin 3) :
    (q2p1PressureNodes j) 0 ∈ Set.Ioo (-4) 0 ∧ (q2p1PressureNodes j) 1 ∈ Set.Ioo 1 4 := by
  fin_cases j <;> simp [q2p1PressureNodes] <;> norm_num

/-- All 4 Taylor–Hood `Q_2 - Q_1` pressure nodes lie in `[-4, 0] \times [1, 4]` and coincide with
the 4 corner vertices of `q2VelocityNodes`. -/
theorem q2q1PressureNodes_mem_and_corners (j : Fin 4) :
    q2q1PressureNodes j ∈ referenceElementRect ∧
      ∃ i : Fin 9, q2VelocityNodes i = q2q1PressureNodes j := by
  fin_cases j
  · exact ⟨by simp [q2q1PressureNodes, referenceElementRect], ⟨0, rfl⟩⟩
  · exact ⟨by simp [q2q1PressureNodes, referenceElementRect], ⟨2, rfl⟩⟩
  · exact ⟨by simp [q2q1PressureNodes, referenceElementRect], ⟨3, rfl⟩⟩
  · exact ⟨by simp [q2q1PressureNodes, referenceElementRect], ⟨5, rfl⟩⟩

/-- `refToUnitSquare` maps every point of `referenceElementRect` into `[0, 1]^2`. -/
theorem refToUnitSquare_maps_to_unitSquare {x : Vec2} (hx : x ∈ referenceElementRect) :
    (refToUnitSquare x) 0 ∈ Set.Icc 0 1 ∧ (refToUnitSquare x) 1 ∈ Set.Icc 0 1 := by
  rcases hx with ⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩
  simp only [refToUnitSquare, vec2_zero, vec2_one, Set.mem_Icc]
  constructor <;> constructor <;> linarith

end BenchmarkGeometry

/-! ### 3. Concrete `(0, 1)²` Taylor–Hood Witness & End-to-End Instantiation -/

section TaylorHoodWitness

/-- Open unit square domain `\Omega = (0, 1)^2 \subset \mathrm{Vec2}`. -/
def unitSquareOmega : Set Vec2 := {x | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1}

/-- Left Dirichlet boundary `\Gamma_D = \{x \in \mathrm{Vec2} \mid x_0 = 0\}` of the unit square. -/
def unitSquareDirichlet : Set Vec2 := {x | x 0 = 0}

/-- Scalar bilinear velocity basis functions on `(0, 1)^2` vanishing at `x = 0`:
`\phi_0(x, y) = x (1 - y)` and `\phi_1(x, y) = x y`. -/
def witnessVelScalar : Fin 2 → Vec2 → ℝ
  | 0 => fun x ↦ x 0 * (1 - x 1)
  | 1 => fun x ↦ x 0 * x 1

/-- Linear pressure basis functions on `(0, 1)^2`: `\psi_0(x, y) = 1` and `\psi_1(x, y) = y`. -/
def witnessPressScalar : Fin 2 → Vec2 → ℝ
  | 0 => fun _ ↦ 1
  | 1 => fun x ↦ x 1

/-- Pressure `L^2((0, 1)^2)` mass matrix `(Q)_{ij} = \int_{(0, 1)^2} \psi_j \psi_i`. -/
noncomputable def witnessMassMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    ∫ x in unitSquareOmega, witnessPressScalar j x * witnessPressScalar i x ∂volume

private def pairToVec2 : ℝ × ℝ ≃ᵐ Vec2 :=
  (MeasurableEquiv.finTwoArrow.symm).trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma pairToVec2_apply (p : ℝ × ℝ) : pairToVec2 p = vec2 p.1 p.2 := by
  ext i; fin_cases i <;> rfl

private lemma continuous_pairToVec2 : Continuous (pairToVec2 : ℝ × ℝ → Vec2) := by
  rw [show (pairToVec2 : ℝ × ℝ → Vec2) = fun p ↦ WithLp.toLp 2 ![p.1, p.2] from
    funext pairToVec2_apply]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <| continuous_pi fun i ↦ by
    fin_cases i <;> [exact continuous_fst; exact continuous_snd]

private lemma volume_preserving_pairToVec2 :
    MeasurePreserving pairToVec2 (volume : Measure (ℝ × ℝ)) (volume : Measure Vec2) :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm).comp
    (volume_preserving_finTwoArrow ℝ).symm

/-- Fubini bridge reducing integrals over `unitSquareOmega = (0, 1)^2` to iterated 1D integrals
over `[0, 1]`. -/
theorem integral_unitSquareOmega {F : Vec2 → ℝ} (hF : Continuous F) :
    ∫ x in unitSquareOmega, F x ∂volume =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F (vec2 x y) := by
  have hpre : pairToVec2 ⁻¹' unitSquareOmega = Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
    ext ⟨x, y⟩; simp [pairToVec2_apply, unitSquareOmega]
  rw [← volume_preserving_pairToVec2.setIntegral_preimage_emb
    pairToVec2.measurableEmbedding F unitSquareOmega, hpre]
  have hres : (volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) =
      (volume : Measure (ℝ × ℝ)).restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  change ∫ z, F (pairToVec2 z) ∂((volume : Measure (ℝ × ℝ)).restrict
    (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) = _
  rw [hres]
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ F (pairToVec2 p))
      (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) (volume.prod volume) :=
    ((hF.comp continuous_pairToVec2).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
  simp_rw [pairToVec2_apply, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]

private lemma integrableOn_unitSquareOmega_of_continuous {F : Vec2 → ℝ} (hF : Continuous F) :
    IntegrableOn F unitSquareOmega volume := by
  have hpre : pairToVec2 ⁻¹' unitSquareOmega = Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
    ext ⟨x, y⟩; simp [pairToVec2_apply, unitSquareOmega]
  rw [← volume_preserving_pairToVec2.integrableOn_comp_preimage pairToVec2.measurableEmbedding,
    hpre]
  exact ((hF.comp continuous_pairToVec2).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)

private lemma integral_quad_unit (a b c : ℝ) :
    ∫ t in (0 : ℝ)..1, (a + b * t + c * t ^ 2) = a + b / 2 + c / 3 := by
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ a) volume 0 1 := intervalIntegrable_const
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ b * t) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ c * t ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hi0.add hi1) hi2,
    intervalIntegral.integral_add hi0 hi1, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    show (fun t : ℝ ↦ t) = fun t : ℝ ↦ t ^ 1 from funext fun t ↦ (pow_one t).symm,
    integral_pow 1, integral_pow 2]; norm_num; ring

private lemma int_unitSquare_quad {f : Vec2 → ℝ} (a b c d e f0 v : ℝ)
    (hf : ∀ x, f x = a + b * x 0 + c * x 0 ^ 2 + d * x 1 + e * x 1 ^ 2 + f0 * x 0 * x 1)
    (hv : a + b / 2 + c / 3 + d / 2 + e / 3 + f0 / 4 = v) :
    ∫ x in unitSquareOmega, f x ∂volume = v := by
  have h0 : Continuous (fun x : Vec2 ↦ x 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun x : Vec2 ↦ x 1) := PiLp.continuous_apply 2 _ 1
  rw [show f = fun x ↦ a + b * x 0 + c * x 0 ^ 2 + d * x 1 + e * x 1 ^ 2 + f0 * x 0 * x 1
      from funext hf, integral_unitSquareOmega (by fun_prop)]
  simp_rw [show ∀ x : ℝ, (∫ y in (0 : ℝ)..1, (a + b * vec2 x y 0 + c * vec2 x y 0 ^ 2 +
      d * vec2 x y 1 + e * vec2 x y 1 ^ 2 + f0 * vec2 x y 0 * vec2 x y 1)) =
      (a + b * x + c * x ^ 2) + (d + f0 * x) / 2 + e / 3 from fun x ↦ by
    rw [show (fun y : ℝ ↦ a + b * vec2 x y 0 + c * vec2 x y 0 ^ 2 +
        d * vec2 x y 1 + e * vec2 x y 1 ^ 2 + f0 * vec2 x y 0 * vec2 x y 1) =
        fun y : ℝ ↦ (a + b * x + c * x ^ 2) + (d + f0 * x) * y + e * y ^ 2 from
      funext fun y ↦ by simp only [vec2_zero, vec2_one]; ring, integral_quad_unit]]
  rw [show (fun x : ℝ ↦ (a + b * x + c * x ^ 2) + (d + f0 * x) / 2 + e / 3) =
      fun x : ℝ ↦ (a + d / 2 + e / 3) + (b + f0 / 2) * x + c * x ^ 2 from funext fun x ↦ by ring,
    integral_quad_unit]; linarith

private lemma add_single0_eq (x : Vec2) (s : ℝ) :
    x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = vec2 (x 0 + s) (x 1) := by
  ext i; fin_cases i <;> simp

private lemma add_single1_eq (x : Vec2) (s : ℝ) :
    x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = vec2 (x 0) (x 1 + s) := by
  ext i; fin_cases i <;> simp

private lemma partialX_eq_of_hasDerivAt {φ : Vec2 → ℝ} {x : Vec2} {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ φ (vec2 (x 0 + s) (x 1))) d 0) : partialX φ x = d := by
  rw [partialX_eq]
  simp_rw [add_single0_eq]
  exact hd.deriv

private lemma partialY_eq_of_hasDerivAt {φ : Vec2 → ℝ} {x : Vec2} {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ φ (vec2 (x 0) (x 1 + s))) d 0) : partialY φ x = d := by
  rw [partialY_eq]
  simp_rw [add_single1_eq]
  exact hd.deriv

private lemma hasDerivAt_witnessVel_x (i : Fin 2) (x : Vec2) :
    HasDerivAt (fun s : ℝ ↦ witnessVelScalar i (vec2 (x 0 + s) (x 1)))
      (if i = 0 then 1 - x 1 else x 1) 0 := by
  have hid : HasDerivAt (fun s : ℝ ↦ x 0 + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [show (fun s : ℝ ↦ witnessVelScalar 0 (vec2 (x 0 + s) (x 1))) =
      fun s ↦ (x 0 + s) * (1 - x 1) from funext fun _ ↦ by simp [witnessVelScalar]]
    simpa using hid.mul_const (1 - x 1)
  · rw [show (fun s : ℝ ↦ witnessVelScalar 1 (vec2 (x 0 + s) (x 1))) =
      fun s ↦ (x 0 + s) * x 1 from funext fun _ ↦ by simp [witnessVelScalar]]
    simpa using hid.mul_const (x 1)

private lemma hasDerivAt_witnessVel_y (i : Fin 2) (x : Vec2) :
    HasDerivAt (fun s : ℝ ↦ witnessVelScalar i (vec2 (x 0) (x 1 + s)))
      (if i = 0 then -x 0 else x 0) 0 := by
  have hid : HasDerivAt (fun s : ℝ ↦ x 1 + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [show (fun s : ℝ ↦ witnessVelScalar 0 (vec2 (x 0) (x 1 + s))) =
      fun s ↦ x 0 * (1 - (x 1 + s)) from funext fun _ ↦ by simp [witnessVelScalar]]
    simpa using (hid.const_sub 1).const_mul (x 0)
  · rw [show (fun s : ℝ ↦ witnessVelScalar 1 (vec2 (x 0) (x 1 + s))) =
      fun s ↦ x 0 * (x 1 + s) from funext fun _ ↦ by simp [witnessVelScalar]]
    simpa using hid.const_mul (x 0)

/-- Coordinate partial regularity of the scalar witness basis `witnessVelScalar`. -/
theorem hasScalarPartialsAt2D_witnessVelScalar (i : Fin 2) (x : Vec2) :
    HasScalarPartialsAt2D (witnessVelScalar i) x :=
  ⟨by simpa only [add_single0_eq] using (hasDerivAt_witnessVel_x i x).differentiableAt,
    by simpa only [add_single1_eq] using (hasDerivAt_witnessVel_y i x).differentiableAt⟩

private lemma grad2D_witnessVel (i : Fin 2) (x : Vec2) : grad2D (witnessVelScalar i) x =
    vec2 (if i = 0 then 1 - x 1 else x 1) (if i = 0 then -x 0 else x 0) := by
  rw [grad2D_eq, partialX_eq_of_hasDerivAt (hasDerivAt_witnessVel_x i x),
    partialY_eq_of_hasDerivAt (hasDerivAt_witnessVel_y i x)]

/-- Every `witnessVelScalar i` belongs to the `P^2` Lagrange finite element submodule on
`unitSquareOmega`. -/
theorem witnessVelScalar_mem_lagrangeFESubmodule (cells : Set (Set Vec2)) (i : Fin 2) :
    witnessVelScalar i ∈ lagrangeFESubmodule unitSquareOmega cells 2 := by
  refine polyFunSubmodule_le_lagrangeFESubmodule unitSquareOmega cells 2 ?_
  rw [Module.mem_polyFunSubmodule_euclidean_iff]
  have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_X 0).le.trans (by decide)
  have h01 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (MvPolynomial.totalDegree_X 0).le (MvPolynomial.totalDegree_X 1).le)
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · refine ⟨MvPolynomial.X 0 - MvPolynomial.X 0 * MvPolynomial.X 1, Submodule.sub_mem _
      ((MvPolynomial.mem_restrictTotalDegree (Fin 2) 2 _).mpr h0)
      ((MvPolynomial.mem_restrictTotalDegree (Fin 2) 2 _).mpr h01), fun x ↦ ?_⟩
    simp only [witnessVelScalar, map_sub, map_mul, MvPolynomial.eval_X]; ring
  · refine ⟨MvPolynomial.X 0 * MvPolynomial.X 1,
      (MvPolynomial.mem_restrictTotalDegree (Fin 2) 2 _).mpr h01,
      fun x ↦ by simp [witnessVelScalar]⟩

/-- Every split vector basis function `velBasisSplit witnessVelScalar k` belongs to the
homogeneous Dirichlet Taylor–Hood velocity subspace `taylorHoodZeroBoundarySubmodule`. -/
theorem velBasisSplit_witnessVelScalar_mem_taylorHoodZeroBoundary (cells : Set (Set Vec2))
    (k : Fin 2 ⊕ Fin 2) :
    velBasisSplit witnessVelScalar k ∈
      taylorHoodZeroBoundarySubmodule unitSquareOmega unitSquareDirichlet cells := by
  rw [mem_taylorHoodZeroBoundarySubmodule_iff, mem_taylorHoodVelocitySubmodule_iff]
  rcases k with i | i
  · refine ⟨⟨witnessVelScalar_mem_lagrangeFESubmodule cells i, Submodule.zero_mem _⟩, fun x hx ↦ ?_⟩
    have hx0 : x 0 = 0 := hx; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp [witnessVelScalar, hx0]
  · refine ⟨⟨Submodule.zero_mem _, witnessVelScalar_mem_lagrangeFESubmodule cells i⟩, fun x hx ↦ ?_⟩
    have hx0 : x 0 = 0 := hx; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp [witnessVelScalar, hx0]

/-- Every `witnessPressScalar j` belongs to the `P^1` Taylor–Hood pressure submodule on
`unitSquareOmega`. -/
theorem witnessPressScalar_mem_taylorHoodPressureSubmodule (cells : Set (Set Vec2)) (j : Fin 2) :
    witnessPressScalar j ∈ taylorHoodPressureSubmodule unitSquareOmega cells := by
  rw [mem_taylorHoodPressureSubmodule_iff]
  refine polyFunSubmodule_le_lagrangeFESubmodule unitSquareOmega cells 1 ?_
  rw [Module.mem_polyFunSubmodule_euclidean_iff]
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · refine ⟨MvPolynomial.C 1, (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 _).mpr
      (by simp), fun _ ↦ by simp [witnessPressScalar]⟩
  · refine ⟨MvPolynomial.X 1,
      (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 _).mpr (MvPolynomial.totalDegree_X 1).le,
      fun _ ↦ by simp [witnessPressScalar]⟩

/-- Exact scalar Laplacian stiffness matrix on `(0, 1)^2` for `witnessVelScalar`:
`(2/3, -1/6; -1/6, 2/3)`. -/
theorem scalarLaplacianMatrix_witness_eq :
    scalarLaplacianMatrix unitSquareOmega volume witnessVelScalar =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then (2 / 3 : ℝ) else -(1 / 6))
        else (if j = 0 then -(1 / 6) else 2 / 3) := by
  ext i j; simp only [scalarLaplacianMatrix_apply, Matrix.of_apply]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp only [grad2D_witnessVel, inner_vec2, ↓reduceIte, one_ne_zero]
  · exact int_unitSquare_quad 1 0 1 (-2) 1 0 _ (fun _ ↦ by ring) (by norm_num)
  · exact int_unitSquare_quad 0 0 (-1) 1 (-1) 0 _ (fun _ ↦ by ring) (by norm_num)
  · exact int_unitSquare_quad 0 0 (-1) 1 (-1) 0 _ (fun _ ↦ by ring) (by norm_num)
  · exact int_unitSquare_quad 0 0 1 0 1 0 _ (fun _ ↦ by ring) (by norm_num)

/-- Exact weak `x`-derivative matrix on `(0, 1)^2` for `(witnessPressScalar, witnessVelScalar)`:
`(-1/2, -1/2; -1/6, -1/3)`. -/
theorem scalarDivXMatrix_witness_eq :
    scalarDivXMatrix unitSquareOmega volume witnessPressScalar witnessVelScalar =
      Matrix.of fun k i ↦
        if k = 0 then (if i = 0 then -(1 / 2 : ℝ) else -(1 / 2))
        else (if i = 0 then -(1 / 6) else -(1 / 3)) := by
  ext k i; simp only [scalarDivXMatrix_apply, Matrix.of_apply]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp only [witnessPressScalar, partialX_eq_of_hasDerivAt (hasDerivAt_witnessVel_x _ _),
      ↓reduceIte, one_ne_zero]
  · rw [int_unitSquare_quad 1 0 0 (-1) 0 0 (1 / 2 : ℝ) (fun _ ↦ by ring) (by norm_num)]
  · rw [int_unitSquare_quad 0 0 0 1 0 0 (1 / 2 : ℝ) (fun _ ↦ by ring) (by norm_num)]
  · rw [int_unitSquare_quad 0 0 0 1 (-1) 0 (1 / 6 : ℝ) (fun _ ↦ by ring) (by norm_num)]
  · rw [int_unitSquare_quad 0 0 0 0 1 0 (1 / 3 : ℝ) (fun _ ↦ by ring) (by norm_num)]

/-- Exact weak `y`-derivative matrix on `(0, 1)^2` for `(witnessPressScalar, witnessVelScalar)`:
`(1/2, -1/2; 1/4, -1/4)`. -/
theorem scalarDivYMatrix_witness_eq :
    scalarDivYMatrix unitSquareOmega volume witnessPressScalar witnessVelScalar =
      Matrix.of fun k j ↦
        if k = 0 then (if j = 0 then (1 / 2 : ℝ) else -(1 / 2))
        else (if j = 0 then 1 / 4 else -(1 / 4)) := by
  ext k j; simp only [scalarDivYMatrix_apply, Matrix.of_apply]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp only [witnessPressScalar, partialY_eq_of_hasDerivAt (hasDerivAt_witnessVel_y _ _),
      ↓reduceIte, one_ne_zero]
  · rw [int_unitSquare_quad 0 (-1) 0 0 0 0 (-(1 / 2 : ℝ)) (fun _ ↦ by ring) (by norm_num)]; norm_num
  · rw [int_unitSquare_quad 0 1 0 0 0 0 (1 / 2 : ℝ) (fun _ ↦ by ring) (by norm_num)]
  · rw [int_unitSquare_quad 0 0 0 0 0 (-1) (-(1 / 4 : ℝ)) (fun _ ↦ by ring) (by norm_num)]; norm_num
  · rw [int_unitSquare_quad 0 0 0 0 0 1 (1 / 4 : ℝ) (fun _ ↦ by ring) (by norm_num)]

/-- Exact pressure `L^2((0, 1)^2)` mass matrix for `witnessPressScalar`: `(1, 1/2; 1/2, 1/3)`. -/
theorem witnessMassMatrix_eq :
    witnessMassMatrix =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then (1 : ℝ) else 1 / 2)
        else (if j = 0 then 1 / 2 else 1 / 3) := by
  ext i j; simp only [witnessMassMatrix, Matrix.of_apply]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp only [↓reduceIte, one_ne_zero]
  · exact int_unitSquare_quad 1 0 0 0 0 0 (1 : ℝ) (fun _ ↦ by simp [witnessPressScalar])
      (by norm_num)
  · exact int_unitSquare_quad 0 0 0 1 0 0 (1 / 2 : ℝ) (fun _ ↦ by simp [witnessPressScalar])
      (by norm_num)
  · exact int_unitSquare_quad 0 0 0 1 0 0 (1 / 2 : ℝ) (fun _ ↦ by simp [witnessPressScalar])
      (by norm_num)
  · exact int_unitSquare_quad 0 0 0 0 1 0 (1 / 3 : ℝ)
      (fun _ ↦ by simp [witnessPressScalar]; ring) (by norm_num)

/-- Positive definiteness of the concrete witness scalar Laplacian stiffness matrix. -/
theorem posDef_witnessStiffness :
    (scalarLaplacianMatrix unitSquareOmega volume witnessVelScalar).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_scalarLaplacianMatrix unitSquareOmega volume witnessVelScalar)) fun c hc ↦ ?_
  rw [star_trivial, scalarLaplacianMatrix_witness_eq]
  have hquad : dotProduct c ((Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (2 / 3 : ℝ) else -(1 / 6))
        else (if j = 0 then -(1 / 6) else 2 / 3)) *ᵥ c) =
      (1 / 2 : ℝ) * (c 0 ^ 2 + c 1 ^ 2) + (1 / 6 : ℝ) * (c 0 - c 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, one_ne_zero]; ring
  rw [hquad]
  have hc_pos : 0 < c 0 ^ 2 + c 1 ^ 2 := by
    by_contra hle; push Not at hle
    exact hc (by ext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]))
  linarith [sq_nonneg (c 0 - c 1)]

/-- Positive definiteness of the concrete witness pressure mass matrix. -/
theorem posDef_witnessMass : witnessMassMatrix.PosDef := by
  have hsymm : witnessMassMatrix.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, witnessMassMatrix_eq]
    ext i j; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [↓reduceIte, one_ne_zero]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun c hc ↦ ?_
  rw [star_trivial, witnessMassMatrix_eq]
  have hquad : dotProduct c ((Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (1 : ℝ) else 1 / 2)
        else (if j = 0 then 1 / 2 else 1 / 3)) *ᵥ c) =
      (c 0 + (1 / 2 : ℝ) * c 1) ^ 2 + (1 / 12 : ℝ) * c 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, one_ne_zero]; ring
  rw [hquad]; refine lt_of_le_of_ne (by positivity) fun h0 ↦ hc ?_
  have hc1 : c 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (c 0 + (1 / 2 : ℝ) * c 1)])
  have hc0 : c 0 = 0 := by nlinarith [sq_nonneg (c 1), sq_nonneg (c 0 + (1 / 2 : ℝ) * c 1)]
  ext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> assumption

/-- Full row rank of the weak `x`-derivative block on the Taylor–Hood witness. -/
theorem hasFullRowRank_witnessDivX :
    (scalarDivXMatrix unitSquareOmega volume
      witnessPressScalar witnessVelScalar).HasFullRowRank := by
  rw [Matrix.hasFullRowRank_iff_surjective_mulVec, scalarDivXMatrix_witness_eq]; intro y
  refine ⟨fun i ↦ if i = 0 then -4 * y 0 + 6 * y 1 else 2 * y 0 - 6 * y 1, ?_⟩
  ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Full row rank of the combined `2×4` divergence block on the split Taylor–Hood witness. -/
theorem hasFullRowRank_witnessDiv : (divMatrix unitSquareOmega volume witnessPressScalar
    (velBasisSplit witnessVelScalar)).HasFullRowRank := by
  rw [divMatrix_velBasisSplit_eq_fromCols]; exact hasFullRowRank_witnessDivX.fromCols_left _

/-- Invertibility of the `6×6` (`3×3` block) Stokes saddle-point matrix for the `(0, 1)^2`
Taylor–Hood witness. -/
theorem isUnit_saddle3x3_witness : IsUnit (saddle3x3
    (scalarLaplacianMatrix unitSquareOmega volume witnessVelScalar)
    (scalarDivXMatrix unitSquareOmega volume witnessPressScalar witnessVelScalar)
    (scalarDivYMatrix unitSquareOmega volume witnessPressScalar witnessVelScalar)) :=
  isUnit_saddle3x3 posDef_witnessStiffness (hasFullRowRank_witnessDivX.fromCols_left _)

private lemma witness_card_pressure_lt_velocity :
    Fintype.card (Fin 2) < Fintype.card (Fin 2 ⊕ Fin 2) := by decide

private lemma div2D_velBasisSplit_witness (j : Fin 2 ⊕ Fin 2) :
    div2D (velBasisSplit witnessVelScalar j) = match j with
      | Sum.inl 0 => fun x ↦ 1 - x 1 | Sum.inl 1 => fun x ↦ x 1
      | Sum.inr 0 => fun x ↦ -x 0    | Sum.inr 1 => fun x ↦ x 0 := by
  ext x; rcases j with i | i <;> rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [div2D_eq, partialX_eq_of_hasDerivAt (hasDerivAt_witnessVel_x _ _),
      partialY_eq_of_hasDerivAt (hasDerivAt_witnessVel_y _ _)]

private lemma posDef_witnessViscous :
    (viscousMatrix unitSquareOmega volume (velBasisSplit witnessVelScalar)).PosDef := by
  rw [viscousMatrix_velBasisSplit_eq_fromBlocks]
  have hA := posDef_witnessStiffness
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (by
      rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
        hA.isHermitian.isSymm.eq])) fun x hx ↦ ?_
  have hx' : x = Sum.elim (fun i ↦ x (Sum.inl i)) (fun i ↦ x (Sum.inr i)) := by
    ext (i | i) <;> rfl
  have hdot : Sum.elim (fun i ↦ x (Sum.inl i)) (fun i ↦ x (Sum.inr i)) ⬝ᵥ
      Sum.elim (scalarLaplacianMatrix unitSquareOmega volume witnessVelScalar *ᵥ
        fun i ↦ x (Sum.inl i))
        (scalarLaplacianMatrix unitSquareOmega volume witnessVelScalar *ᵥ
        fun i ↦ x (Sum.inr i)) =
      (fun i ↦ x (Sum.inl i)) ⬝ᵥ
        (scalarLaplacianMatrix unitSquareOmega volume witnessVelScalar *ᵥ fun i ↦ x (Sum.inl i)) +
      (fun i ↦ x (Sum.inr i)) ⬝ᵥ
        (scalarLaplacianMatrix unitSquareOmega volume witnessVelScalar *ᵥ
        fun i ↦ x (Sum.inr i)) := by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [star_trivial, hx', Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [hdot]
  have h1_nn : 0 ≤ (fun i ↦ x (Sum.inl i)) ⬝ᵥ
      (scalarLaplacianMatrix unitSquareOmega volume witnessVelScalar *ᵥ fun i ↦ x (Sum.inl i)) := by
    simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ x (Sum.inl i))
  have h2_nn : 0 ≤ (fun i ↦ x (Sum.inr i)) ⬝ᵥ
      (scalarLaplacianMatrix unitSquareOmega volume witnessVelScalar *ᵥ fun i ↦ x (Sum.inr i)) := by
    simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ x (Sum.inr i))
  by_cases h1 : (fun i ↦ x (Sum.inl i)) = 0
  · have h2 : (fun i ↦ x (Sum.inr i)) ≠ 0 :=
      fun h2 ↦ hx <| by ext (i | i) <;> [exact congrFun h1 i; exact congrFun h2 i]
    linarith [show 0 < (fun i ↦ x (Sum.inr i)) ⬝ᵥ
      (scalarLaplacianMatrix unitSquareOmega volume witnessVelScalar *ᵥ fun i ↦ x (Sum.inr i)) by
      simpa [star_trivial] using hA.dotProduct_mulVec_pos h2]
  · linarith [show 0 < (fun i ↦ x (Sum.inl i)) ⬝ᵥ
      (scalarLaplacianMatrix unitSquareOmega volume witnessVelScalar *ᵥ fun i ↦ x (Sum.inl i)) by
      simpa [star_trivial] using hA.dotProduct_mulVec_pos h1]

/-- Complete end-to-end discrete Stokes well-posedness on `(0, 1)^2` for the split Taylor–Hood
witness: for every load functional `\ell` and Dirichlet lift `u_{\mathrm{lift}}` with coordinate
partials, there is a unique weak discrete solution in `(u_{\mathrm{lift}} + V_0) \times Q`. -/
theorem existsUnique_witness_discreteStokesWeak (u_lift : Vec2 → Vec2)
    (hu_lift : ∀ x ∈ unitSquareOmega, HasCoordPartialsAt2D u_lift x)
    (h_int_lift : ∀ j : Fin 2 ⊕ Fin 2,
      IntegrableOn (fun x ↦ gradColon2D u_lift (velBasisSplit witnessVelScalar j) x)
        unitSquareOmega volume)
    (h_int_div_lift : ∀ k : Fin 2,
      IntegrableOn (fun x ↦ witnessPressScalar k x * div2D u_lift x) unitSquareOmega volume)
    (ℓ : (Vec2 → Vec2) →ₗ[ℝ] ℝ) :
    ∃! up : (Vec2 → Vec2) × (Vec2 → ℝ),
      IsContinuousStokesWeak unitSquareOmega volume
        (Submodule.span ℝ (Set.range (velBasisSplit witnessVelScalar)))
        (Submodule.span ℝ (Set.range witnessPressScalar)) u_lift ℓ up.1 up.2 := by
  have hΩ : MeasurableSet unitSquareOmega :=
    (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
      (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 1).measurable)
  have hφ : ∀ j : Fin 2 ⊕ Fin 2, ∀ x ∈ unitSquareOmega,
      HasCoordPartialsAt2D (velBasisSplit witnessVelScalar j) x := fun j x _ ↦
    hasCoordPartialsAt2D_velBasisSplit (fun i ↦ hasScalarPartialsAt2D_witnessVelScalar i x) j
  have hgrad_cont : ∀ i : Fin 2, Continuous (grad2D (witnessVelScalar i)) := fun i ↦ by
    have hvec : Continuous (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) := by
      rw [show (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) = pairToVec2 from
        funext fun p ↦ (pairToVec2_apply p).symm]; exact continuous_pairToVec2
    rw [show grad2D (witnessVelScalar i) = fun x : Vec2 ↦
        vec2 (if i = 0 then 1 - x 1 else x 1) (if i = 0 then -x 0 else x 0) from
      funext (grad2D_witnessVel i)]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact hvec.comp ((continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).prodMk
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).neg)
    · exact hvec.comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).prodMk
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))
  have h_int_visc : ∀ i j : Fin 2 ⊕ Fin 2, IntegrableOn (fun x ↦ gradColon2D
      (velBasisSplit witnessVelScalar j) (velBasisSplit witnessVelScalar i) x)
      unitSquareOmega volume := by
    rintro (i | i) (j | j)
    · rw [show (fun x ↦ gradColon2D (velBasisSplit witnessVelScalar (Sum.inl j))
          (velBasisSplit witnessVelScalar (Sum.inl i)) x) = fun x ↦ ⟪grad2D (witnessVelScalar j) x,
          grad2D (witnessVelScalar i) x⟫_ℝ from funext fun _ ↦ by
        simp [gradColon2D_eq, grad2D_const_zero]]
      exact integrableOn_unitSquareOmega_of_continuous ((hgrad_cont j).inner (hgrad_cont i))
    · simp [gradColon2D_eq, grad2D_const_zero]
    · simp [gradColon2D_eq, grad2D_const_zero]
    · rw [show (fun x ↦ gradColon2D (velBasisSplit witnessVelScalar (Sum.inr j))
          (velBasisSplit witnessVelScalar (Sum.inr i)) x) = fun x ↦ ⟪grad2D (witnessVelScalar j) x,
          grad2D (witnessVelScalar i) x⟫_ℝ from funext fun _ ↦ by
        simp [gradColon2D_eq, grad2D_const_zero]]
      exact integrableOn_unitSquareOmega_of_continuous ((hgrad_cont j).inner (hgrad_cont i))
  have h_int_div : ∀ (k : Fin 2) (j : Fin 2 ⊕ Fin 2), IntegrableOn (fun x ↦
      witnessPressScalar k x * div2D (velBasisSplit witnessVelScalar j) x)
      unitSquareOmega volume := fun k j ↦ integrableOn_unitSquareOmega_of_continuous <|
    Continuous.mul (by rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
      [exact continuous_const; exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1]) <| by
      rw [div2D_velBasisSplit_witness]
      rcases j with i | i <;> rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
      · exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).neg
      · exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  exact existsUnique_discreteStokesWeak hΩ u_lift hφ hu_lift h_int_visc h_int_lift h_int_div
    h_int_div_lift posDef_witnessViscous hasFullRowRank_witnessDiv ℓ

/-- Invertibility of the grad-div augmented `3×3` matrix `gradDivSaddle3x3 A B_x B_y Q γ` on the
concrete Taylor–Hood witness for every `γ > 0`. -/
theorem isUnit_gradDivSaddle3x3_witness {γ : ℝ} (hγ : 0 < γ) :
    IsUnit (gradDivSaddle3x3
      (scalarLaplacianMatrix unitSquareOmega volume witnessVelScalar)
      (scalarDivXMatrix unitSquareOmega volume witnessPressScalar witnessVelScalar)
      (scalarDivYMatrix unitSquareOmega volume witnessPressScalar witnessVelScalar)
      witnessMassMatrix γ) :=
  isUnit_gradDivSaddle3x3 posDef_witnessStiffness (hasFullRowRank_witnessDivX.fromCols_left _)
    posDef_witnessMass hγ

/-- On the concrete Taylor–Hood witness, both single-RHS (`applyAlPrecond3x3XInv`) and coupled
multiple-RHS (`applyAlPrecond3x3XGlobalInv`) solvers invert `\mathcal{P}_{\gamma,\alpha,x}`
identically for all `γ ≥ 0`, `α ≠ 0`. -/
theorem alPrecond3x3X_witness_exact_solve {γ α : ℝ} (hγ : 0 ≤ γ) (hα : α ≠ 0)
    (r_1 r_2 r_3 : Fin 2 → ℝ) :
    let A := scalarLaplacianMatrix unitSquareOmega volume witnessVelScalar
    let B_x := scalarDivXMatrix unitSquareOmega volume witnessPressScalar witnessVelScalar
    let B_y := scalarDivYMatrix unitSquareOmega volume witnessPressScalar witnessVelScalar
    let Q := witnessMassMatrix
    alPrecond3x3X A B_x B_y Q γ α *ᵥ
      applyAlPrecond3x3XGlobalInv A B_x B_y Q γ α r_1 r_2 r_3 = Matrix.vec3 r_1 r_2 r_3 := by
  dsimp only
  rw [applyAlPrecond3x3XGlobalInv_eq_applyAlPrecond3x3XInv]
  exact alPrecond3x3X_mulVec_applyAlPrecond3x3XInv posDef_witnessStiffness posDef_witnessMass hγ hα
    _ _ r_1 r_2 r_3

/-- On the `2 × 2` directional SPD block `alDirBlock A B_x Q γ` of the Taylor–Hood witness
(`γ ≥ 0`), Global CG converges to the exact multiple-RHS inverse `M⁻¹ * H` in `k = 2`
iterations. -/
theorem globalCGIterate_witness_exact_two_steps {γ : ℝ} (hγ : 0 ≤ γ)
    (H X₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    let M := alDirBlock
      (scalarLaplacianMatrix unitSquareOmega volume witnessVelScalar)
      (scalarDivXMatrix unitSquareOmega volume witnessPressScalar witnessVelScalar)
      witnessMassMatrix γ
    globalCGIterate M H X₀ 2 = M⁻¹ * H :=
  globalCGIterate_eq_inv_mul_of_card_le
    (posDef_alDirBlock posDef_witnessStiffness posDef_witnessMass hγ _) H X₀ (by decide)

/-- On the `6 × 6` Taylor–Hood Stokes system (`4` velocity DOFs + `2` pressure DOFs), `2 × 2`
AL-preconditioned GMRES terminates in at most `6` iterations with exact inverse solution and zero
relative residual (`\mathrm{Res} = 0`). -/
theorem gmresIterate_alPrecond2x2_witness_exact_six_steps {γ α : ℝ} (hγ : 0 < γ) (hα : α ≠ 0)
    (rhs x₀ : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → ℝ) :
    let A := viscousMatrix unitSquareOmega volume (velBasisSplit witnessVelScalar)
    let B := divMatrix unitSquareOmega volume witnessPressScalar (velBasisSplit witnessVelScalar)
    let Q := witnessMassMatrix
    let M := (alPrecond2x2 A B Q γ α)⁻¹ * Matrix.alSaddleMatrix A B Q γ
    (Matrix.gmresIterate M (WithLp.toLp 2 rhs) (WithLp.toLp 2 x₀) 6).ofLp = M⁻¹ *ᵥ rhs :=
  gmresIterate_alPrecond2x2_eq_inv_of_card_le posDef_witnessViscous hasFullRowRank_witnessDiv
    posDef_witnessMass hγ hα rhs x₀ (by decide)

end TaylorHoodWitness

end Papers.arxiv_2409_02652

end
