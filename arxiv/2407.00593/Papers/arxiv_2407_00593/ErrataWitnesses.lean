module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Zhao, Shing-Tung Yau, Lars Andersson,
   "A proposal of quasi-local mass for 2-surfaces of timelike mean curvature", arXiv:2407.00593
   (v1), https://arxiv.org/abs/2407.00593. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2407.00593/README.md.
-/

public import PaperLib.Geometry.Riemannian.SphereLaplacian
public import Papers.arxiv_2407_00593.CanonicalGauge
public import Papers.arxiv_2407_00593.HorizonLogRewrite
public import Papers.arxiv_2407_00593.SphericalBlackHoles
public import Papers.arxiv_2407_00593.TimelikeQLE
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.Geometry.Riemannian.SphereMoments
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2407_00593.TimelikeVariation
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology

/-!
# Geometric and Manifold Counterexamples for Typographical Slips in `Main.tex`

This module formalizes four explicit counterexamples on genuine geometric carriers (the round unit
2-sphere `S² ⊂ ℝ³` and the Reissner–Nordström spacetime) establishing that the literal printed
expressions on lines 161, 311, 316, and 365 of `Main.tex`
(`arXiv:2407.00593v1`) fail under the paper's standing assumptions, while the repaired statements in
`CanonicalGauge.lean`, `HorizonLogRewrite.lean`, and `SphericalBlackHoles.lean` hold:

1. `erratum_line161_linear_vs_quadratic_laplacian` (`Main.tex:161`): on `S²` with
   `τ(q) = (1/2) q₀`, `|H₀| ≡ 2`, `|H| ≡ 1` at `p = e₀`, both linear radicands are nonnegative yet
   the printed linear-`Δτ` expression evaluates to `√3`, whereas `spacelikeMassDensity` is
   `√5 - √2`.
2. `erratum_line311_sign_check` (`Main.tex:311`, `\label{eq:QLE_trouble_term}`): on `S²` with
   `τ(x) = (1/2) x₀`, future-trapped expansions `Θ_+ ≡ -1`, `Θ_-(x) = -(2 + x₀)`, and
   `α_J = -(1/2) ∇ln(2 + x₀) - ∇x₀`, the literal printed RHS disagrees with
   `8π · timelikeQLE`.
3. `erratum_line316_missing_connection_terms` (`Main.tex:316`): on `S²` with `τ ≡ 0`, `|H₀| ≡ 1`,
   `|H|(x) = exp(x₀)`, and `α_{H₀} = α_J = 0`, `div j^{new} = 0` holds everywhere yet
   `Δy(e₀) = -2 ≠ 0 = div(ρ̃₁ ∇τ - α_{H₀} - ∇θ₀)(e₀)`.
4. `erratum_line365_interval_direction` (`Main.tex:365`): in Reissner–Nordström (`M = 1, Q = 1/2`),
   `r = 1 ∈ [r_-, r_+]` is trapped (`f_{RN}(1) = -3/4`) yet fails `r_- ≤ r ∧ r_+ ≤ r`.

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2407.00593v1`), lines 161, 311,
316, and 365; see `README.md#formalization-notes`.
-/

public section

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2407_00593

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private lemma s2_point_zero_mem :
    EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs, abs_one]

private lemma s2_point_one_mem :
    EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs, abs_one]

private lemma s2_coord0_sq_le_one (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 ≤ 1 := by
  have hnorm : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [norm_eq_of_mem_sphere x, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hnorm
  nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 1),
    sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 2)]

private lemma s2_coord0_contMDiff :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (q : EuclideanSpace ℝ (Fin 3)) 0) := by
  have heq : (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (q : EuclideanSpace ℝ (Fin 3)) 0) =
      (MvPolynomial.sphereEval (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) := by
    funext q; simp [MvPolynomial.sphereEval_apply]
  rw [heq]
  exact MvPolynomial.contMDiff_sphereEval _

private lemma s2_mvfderiv_coord0_mgradient_half
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    let τ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun q ↦ (1 / 2 : ℝ) * (q : EuclideanSpace ℝ (Fin 3)) 0
    mvfderiv (𝓡 2) (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (z : EuclideanSpace ℝ (Fin 3)) 0) x (TauCeti.Manifold.mgradient (𝓡 2) τ x) =
      (1 / 2 : ℝ) * (1 - ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2) := by
  intro τ
  have hτ_eq : τ = (1 / 2 : ℝ) •
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (q : EuclideanSpace ℝ (Fin 3)) 0) := rfl
  rw [← TauCeti.Manifold.inner_mgradient, hτ_eq, TauCeti.Manifold.mgradient_smul (1 / 2 : ℝ),
    Pi.smul_apply, real_inner_smul_right,
    PaperLib.Geometry.Riemannian.inner_mgradient_coord_sphere 0 0 x]
  simp
  ring

private lemma s2_mvfderiv_log_two_add_coord0
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (Y : TangentSpace (𝓡 2) x) :
    mvfderiv (𝓡 2) (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        Real.log (2 + (z : EuclideanSpace ℝ (Fin 3)) 0)) x Y =
      (2 + (x : EuclideanSpace ℝ (Fin 3)) 0)⁻¹ *
        mvfderiv (𝓡 2) (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          (z : EuclideanSpace ℝ (Fin 3)) 0) x Y := by
  have hpos : 0 < 2 + (x : EuclideanSpace ℝ (Fin 3)) 0 := by
    nlinarith [s2_coord0_sq_le_one x, sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0)]
  have hcoord : MDifferentiableAt (𝓡 2) 𝓘(ℝ)
      (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (z : EuclideanSpace ℝ (Fin 3)) 0) x :=
    (s2_coord0_contMDiff.of_le (by norm_num)).mdifferentiable one_ne_zero x
  have hadd : MDifferentiableAt (𝓡 2) 𝓘(ℝ)
      (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        2 + (z : EuclideanSpace ℝ (Fin 3)) 0) x :=
    (mdifferentiableAt_const (I := 𝓡 2) (I' := 𝓘(ℝ))).add hcoord
  have hcomp := TauCeti.mvfderiv_scalar_comp (I := 𝓡 2) hadd
    (Real.hasDerivAt_log hpos.ne').differentiableAt
  change mvfderiv (𝓡 2) (Real.log ∘
      (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        2 + (z : EuclideanSpace ℝ (Fin 3)) 0)) x Y = _
  rw [hcomp, smul_apply, smul_eq_mul,
    (Real.hasDerivAt_log hpos.ne').deriv]
  have hfun : (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      2 + (z : EuclideanSpace ℝ (Fin 3)) 0) =
      (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (2 : ℝ)) +
        (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          (z : EuclideanSpace ℝ (Fin 3)) 0) := by
    funext z; rfl
  rw [hfun, mvfderiv_add (I := 𝓡 2) (mdifferentiableAt_const (I := 𝓡 2) (I' := 𝓘(ℝ))) hcoord,
    add_apply, mvfderiv_const, zero_apply, zero_add]

/-- **Erratum witness (`Main.tex:161`):** on the unit 2-sphere `S²` with `τ(q) = (1/2) q₀`,
`|H₀| ≡ 2`, `|H| ≡ 1`, at `p = e₀` both printed radicands (`3 ≥ 0` and `0 ≥ 0`) are nonnegative,
yet the literal printed expression (linear `Δτ` inside each square root) evaluates to `√3`, while
`spacelikeMassDensity (𝓡 2) normH₀ normH τ p = √5 - √2`. -/
theorem erratum_line161_linear_vs_quadratic_laplacian :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let τ : S → ℝ := fun q ↦ (1 / 2 : ℝ) * (q : EuclideanSpace ℝ (Fin 3)) 0
    let normH₀ : S → ℝ := fun _ ↦ 2
    let normH : S → ℝ := fun _ ↦ 1
    let p : S := ⟨EuclideanSpace.single (0 : Fin 3) 1, by
      rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs, abs_one]⟩
    let gradSq := inner ℝ (TauCeti.Manifold.mgradient (𝓡 2) τ p)
      (TauCeti.Manifold.mgradient (𝓡 2) τ p)
    let lap := TauCeti.Manifold.laplaceBeltrami (𝓡 2) τ p
    let printed :=
      (Real.sqrt (normH₀ p ^ 2 + lap / (1 + gradSq)) -
        Real.sqrt (normH p ^ 2 + lap / (1 + gradSq))) /
        Real.sqrt (1 + gradSq)
    0 ≤ normH₀ p ^ 2 + lap / (1 + gradSq) ∧
      0 ≤ normH p ^ 2 + lap / (1 + gradSq) ∧
      printed = Real.sqrt 3 ∧
      spacelikeMassDensity (𝓡 2) normH₀ normH τ p = Real.sqrt 5 - Real.sqrt 2 ∧
      printed ≠ spacelikeMassDensity (𝓡 2) normH₀ normH τ p := by
  intro S τ normH₀ normH p gradSq lap printed
  have hp0 : (p : EuclideanSpace ℝ (Fin 3)) 0 = 1 := by simp [p]
  have hlap : lap = -1 := by
    dsimp only [lap]
    rw [laplaceBeltrami_sphere_two_half_coord_zero p, hp0]
    norm_num
  have hgradSq : gradSq = 0 := by
    dsimp only [gradSq]
    rw [real_inner_self_eq_norm_sq, norm_sq_mgradient_sphere_two_half_coord_zero p, hp0]
    norm_num
  have hprinted : printed = Real.sqrt 3 := by
    dsimp only [printed, normH₀, normH]
    rw [hlap, hgradSq]
    norm_num
  have htrue : spacelikeMassDensity (𝓡 2) normH₀ normH τ p = Real.sqrt 5 - Real.sqrt 2 := by
    rw [spacelikeMassDensity_def]
    change (Real.sqrt (normH₀ p ^ 2 + lap ^ 2 / (1 + gradSq)) -
        Real.sqrt (normH p ^ 2 + lap ^ 2 / (1 + gradSq))) /
      Real.sqrt (1 + gradSq) = _
    dsimp only [normH₀, normH]
    rw [hlap, hgradSq]
    norm_num
  refine ⟨?_, ?_, hprinted, htrue, ?_⟩
  · dsimp only [normH₀]; rw [hlap, hgradSq]; norm_num
  · dsimp only [normH]; rw [hlap, hgradSq]; norm_num
  · rw [hprinted, htrue]
    intro h
    have hadd : Real.sqrt 3 + Real.sqrt 2 = Real.sqrt 5 := by linarith
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hadd
    rw [add_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)] at hsq
    have hpos : 0 < Real.sqrt 3 * Real.sqrt 2 :=
      mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))
    linarith

private def w311Tau (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  (1 / 2 : ℝ) * (x : EuclideanSpace ℝ (Fin 3)) 0

private def w311AbsH0 (_ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ := 1

private def w311AlphaH0 (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    TangentSpace (𝓡 2) x := 0

private def w311ThetaPlus (_ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ := -1

private def w311ThetaMinus (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  -(2 + (x : EuclideanSpace ℝ (Fin 3)) 0)

private def w311AbsH (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  Real.sqrt (w311ThetaPlus x * w311ThetaMinus x)

private def w311ConnNull (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (Y : TangentSpace (𝓡 2) x) : ℝ :=
  2 * mvfderiv (𝓡 2)
    (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (z : EuclideanSpace ℝ (Fin 3)) 0)
    x Y

private def w311AlphaJ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    TangentSpace (𝓡 2) x :=
  -(1 / 2 : ℝ) • TauCeti.Manifold.mgradient (𝓡 2)
    (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      Real.log (2 + (z : EuclideanSpace ℝ (Fin 3)) 0)) x -
  TauCeti.Manifold.mgradient (𝓡 2)
    (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (z : EuclideanSpace ℝ (Fin 3)) 0) x

private def w311Y (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  timelikeHorizonLogMinus (w311AbsH x) (‖TauCeti.Manifold.mgradient (𝓡 2) w311Tau x‖ ^ 2)
    (TauCeti.Manifold.laplaceBeltrami (𝓡 2) w311Tau x)

private def w311Common (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  Real.sqrt (1 + ‖TauCeti.Manifold.mgradient (𝓡 2) w311Tau x‖ ^ 2) *
      Real.cosh (referenceGaugeAngle (𝓡 2) w311AbsH0 w311Tau x) * w311AbsH0 x +
    referenceGaugeAngle (𝓡 2) w311AbsH0 w311Tau x *
      TauCeti.Manifold.laplaceBeltrami (𝓡 2) w311Tau x -
    inner ℝ (w311AlphaH0 x) (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x) +
    Real.sqrt (TauCeti.Manifold.laplaceBeltrami (𝓡 2) w311Tau x ^ 2 +
      w311AbsH x ^ 2 * (1 - ‖TauCeti.Manifold.mgradient (𝓡 2) w311Tau x‖ ^ 2)) +
    w311Tau x * TauCeti.Manifold.laplaceBeltrami (𝓡 2) w311Y x

private def w311Printed (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  w311Common x +
    (mvfderiv (𝓡 2) (fun z ↦ Real.log |w311ThetaMinus z|) x
        (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x) +
      (1 / 2 : ℝ) * w311ConnNull x (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x))

private def w311TrueIntegrand (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  w311Common x +
    (2 * mvfderiv (𝓡 2) (fun z ↦ Real.log (w311AbsH z)) x
        (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x) -
      mvfderiv (𝓡 2) (fun z ↦ Real.log |w311ThetaMinus z|) x
        (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x) -
      (1 / 2 : ℝ) * w311ConnNull x (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x))

private lemma w311_two_add_pos (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    0 < 2 + (x : EuclideanSpace ℝ (Fin 3)) 0 := by
  nlinarith [s2_coord0_sq_le_one x, sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0)]

private lemma w311_norm_sq_grad (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖TauCeti.Manifold.mgradient (𝓡 2) w311Tau x‖ ^ 2 =
      (1 / 4 : ℝ) * (1 - ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2) :=
  norm_sq_mgradient_sphere_two_half_coord_zero x

private lemma w311_grad_lt_one (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖TauCeti.Manifold.mgradient (𝓡 2) w311Tau x‖ < 1 := by
  have hle : ‖TauCeti.Manifold.mgradient (𝓡 2) w311Tau x‖ ^ 2 ≤ 1 / 4 := by
    rw [w311_norm_sq_grad x]; nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0)]
  nlinarith [norm_nonneg (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x)]

private lemma w311_tau_contMDiff : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ w311Tau :=
  contMDiff_const.mul s2_coord0_contMDiff

private lemma w311_absH_contMDiff : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ w311AbsH := fun x ↦
  have hp : w311ThetaPlus x < 0 := by norm_num [w311ThetaPlus]
  have hm : w311ThetaMinus x < 0 := neg_lt_zero.mpr (w311_two_add_pos x)
  ((Real.contDiffAt_sqrt (mul_pos_of_neg_of_neg hp hm).ne').contMDiffAt).comp x
    (((contMDiff_const : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ w311ThetaPlus).mul
      (contMDiff_const.add s2_coord0_contMDiff).neg) x)

private lemma w311_absH_pos (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    0 < w311AbsH x := by
  have hp : w311ThetaPlus x < 0 := by norm_num [w311ThetaPlus]
  have hm : w311ThetaMinus x < 0 := neg_lt_zero.mpr (w311_two_add_pos x)
  exact Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg hp hm)

private lemma w311_logH_eq :
    (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ Real.log (w311AbsH z)) =
      fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (1 / 2 : ℝ) * Real.log (2 + (z : EuclideanSpace ℝ (Fin 3)) 0) := by
  funext z
  dsimp only [w311AbsH, w311ThetaPlus, w311ThetaMinus]
  rw [show (-1 : ℝ) * -(2 + (z : EuclideanSpace ℝ (Fin 3)) 0) =
      2 + (z : EuclideanSpace ℝ (Fin 3)) 0 by ring,
    Real.log_sqrt (w311_two_add_pos z).le]
  ring

private lemma w311_logM_eq :
    (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ Real.log |w311ThetaMinus z|) =
      fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        Real.log (2 + (z : EuclideanSpace ℝ (Fin 3)) 0) := by
  funext z
  dsimp only [w311ThetaMinus]
  rw [abs_neg, abs_of_pos (w311_two_add_pos z)]

private lemma w311_logH_deriv (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (Y : TangentSpace (𝓡 2) x) :
    mvfderiv (𝓡 2) (fun z ↦ Real.log (w311AbsH z)) x Y =
      (1 / 2 : ℝ) * mvfderiv (𝓡 2)
        (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          Real.log (2 + (z : EuclideanSpace ℝ (Fin 3)) 0)) x Y := by
  have hlog_md : MDifferentiableAt (𝓡 2) 𝓘(ℝ)
      (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        Real.log (2 + (z : EuclideanSpace ℝ (Fin 3)) 0)) x :=
    ((((Real.contDiffAt_log.mpr (w311_two_add_pos x).ne').contMDiffAt).comp x
      ((contMDiff_const.add s2_coord0_contMDiff) x)).of_le
        (by norm_num)).mdifferentiableAt one_ne_zero
  rw [w311_logH_eq]
  change mvfderiv (𝓡 2) (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (1 / 2 : ℝ) •
    Real.log (2 + (z : EuclideanSpace ℝ (Fin 3)) 0)) x Y = _
  rw [TauCeti.mvfderiv_const_smul (I := 𝓡 2) hlog_md (1 / 2 : ℝ), smul_apply, smul_eq_mul]

private lemma w311_alphaJ_eq (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (Y : TangentSpace (𝓡 2) x) :
    inner ℝ (w311AlphaJ x) Y =
      mvfderiv (𝓡 2) (fun z ↦ Real.log (w311AbsH z)) x Y -
        mvfderiv (𝓡 2) (fun z ↦ Real.log |w311ThetaMinus z|) x Y -
        (1 / 2 : ℝ) * w311ConnNull x Y := by
  rw [w311_logH_deriv x Y, w311_logM_eq]
  dsimp only [w311AlphaJ, w311ConnNull]
  rw [inner_sub_left, real_inner_smul_left, TauCeti.Manifold.inner_mgradient,
    TauCeti.Manifold.inner_mgradient]
  ring

private lemma w311_conn_eq :
    (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        w311ConnNull x (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x)) =
      fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        1 - ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 := by
  funext x
  dsimp only [w311ConnNull]
  rw [show w311Tau = fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (1 / 2 : ℝ) * (q : EuclideanSpace ℝ (Fin 3)) 0 from rfl,
    s2_mvfderiv_coord0_mgradient_half x]
  ring

private lemma w311_conn_cont :
    Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      w311ConnNull x (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x)) := by
  rw [w311_conn_eq]
  exact continuous_const.sub (s2_coord0_contMDiff.continuous.pow 2)

private lemma w311_trueIntegrand_eq :
    8 * Real.pi * timelikeQLE (𝓡 2) w311AbsH0 w311AbsH w311AlphaH0 w311AlphaJ w311Tau =
      ∫ x, w311TrueIntegrand x
        ∂TauCeti.riemannianVolume (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le le_top
  have hαH0 : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% w311AlphaH0) :=
    Bundle.contMDiff_zeroSection ℝ (fun x : S ↦ TangentSpace (𝓡 2) x)
  have hdecomp := timelikeQLE_horizon_logMinus_decomposition (I := 𝓡 2)
    w311AbsH0 w311AlphaH0 w311ThetaPlus w311ThetaMinus w311Tau w311ConnNull w311AlphaJ
    contMDiff_const (fun _ ↦ zero_lt_one) hαH0 contMDiff_const
    (contMDiff_const.add s2_coord0_contMDiff).neg (fun _ ↦ by norm_num [w311ThetaPlus])
    (fun x ↦ neg_lt_zero.mpr (w311_two_add_pos x)) w311_conn_cont w311_alphaJ_eq
    w311_tau_contMDiff w311_grad_lt_one
  dsimp only at hdecomp
  have habsH_pt : ∀ z : S, Real.sqrt (w311ThetaPlus z * w311ThetaMinus z) = w311AbsH z :=
    fun _ ↦ rfl
  have hlog_pt : (fun z : S ↦ Real.log (Real.sqrt (w311ThetaPlus z * w311ThetaMinus z))) =
      fun z : S ↦ Real.log (w311AbsH z) := rfl
  have hy_pt : (fun x : S ↦ timelikeHorizonLogMinus
      (Real.sqrt (w311ThetaPlus x * w311ThetaMinus x))
      (‖TauCeti.Manifold.mgradient (𝓡 2) w311Tau x‖ ^ 2)
      (TauCeti.Manifold.laplaceBeltrami (𝓡 2) w311Tau x)) = w311Y := rfl
  change 8 * Real.pi * timelikeQLE (𝓡 2) w311AbsH0
      (fun x ↦ Real.sqrt (w311ThetaPlus x * w311ThetaMinus x)) w311AlphaH0 w311AlphaJ w311Tau = _
  rw [hdecomp]
  congr 1
  funext x
  rw [habsH_pt x, hlog_pt, hy_pt]
  dsimp only [w311TrueIntegrand, w311Common]
  ring

private lemma w311_theta0_contMDiff :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (referenceGaugeAngle (𝓡 2) w311AbsH0 w311Tau) := by
  have : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le le_top
  exact contMDiff_referenceGaugeAngle contMDiff_const (fun _ ↦ zero_lt_one) w311_tau_contMDiff

private lemma w311_y_contMDiff : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ w311Y := by
  have : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le le_top
  have hy_eq : w311Y = fun x ↦
      Real.log (w311AbsH x) - timelikeSurfaceAngle (𝓡 2) w311AbsH w311Tau x := by
    funext x
    have hgrad_sq : ‖TauCeti.Manifold.mgradient (𝓡 2) w311Tau x‖ ^ 2 < 1 := by
      nlinarith [w311_grad_lt_one x, norm_nonneg (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x)]
    exact timelikeHorizonLogMinus_eq_log_sub_angle (w311_absH_pos x) hgrad_sq
  rw [hy_eq]
  have hlogH : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun x ↦ Real.log (w311AbsH x)) := fun x ↦
    ((Real.contDiffAt_log.mpr (w311_absH_pos x).ne').contMDiffAt).comp x (w311_absH_contMDiff x)
  exact hlogH.sub (contMDiff_timelikeSurfaceAngle w311_absH_contMDiff w311_absH_pos
    w311_tau_contMDiff w311_grad_lt_one)

private lemma w311_laplace_y_continuous :
    Continuous (TauCeti.Manifold.laplaceBeltrami (𝓡 2) w311Y) := by
  have : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le le_top
  exact (contMDiff_laplaceBeltrami_inf w311_y_contMDiff).continuous

private lemma w311_common_continuous : Continuous w311Common := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hθ₀ := w311_theta0_contMDiff
  have hΔτ_eq : TauCeti.Manifold.laplaceBeltrami (𝓡 2) w311Tau =
      fun x : S ↦ -((x : EuclideanSpace ℝ (Fin 3)) 0) := by
    funext x
    rw [show w311Tau = fun q : S ↦ (1 / 2 : ℝ) * (q : EuclideanSpace ℝ (Fin 3)) 0 from rfl,
      laplaceBeltrami_sphere_two_half_coord_zero x]
    ring
  have hΔτ : Continuous (TauCeti.Manifold.laplaceBeltrami (𝓡 2) w311Tau) := by
    rw [hΔτ_eq]
    exact s2_coord0_contMDiff.continuous.neg
  have hΔy := w311_laplace_y_continuous
  have hgn_c : Continuous (fun x : S ↦ ‖TauCeti.Manifold.mgradient (𝓡 2) w311Tau x‖ ^ 2) := by
    simp_rw [w311_norm_sq_grad]
    exact continuous_const.mul (continuous_const.sub (s2_coord0_contMDiff.continuous.pow 2))
  have hzero_inner : ∀ x : S,
      inner ℝ (w311AlphaH0 x) (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x) = 0 := fun x ↦ by
    simp [w311AlphaH0]
  change Continuous (fun x : S ↦ w311Common x)
  dsimp only [w311Common]
  simp_rw [hzero_inner]
  exact ((((((continuous_const.add hgn_c).sqrt.mul
    (Real.continuous_cosh.comp hθ₀.continuous)).mul
    (contMDiff_const : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ w311AbsH0).continuous).add
    (hθ₀.continuous.mul hΔτ)).sub continuous_const).add
    ((hΔτ.pow 2).add ((w311_absH_contMDiff.continuous.pow 2).mul
      (continuous_const.sub hgn_c))).sqrt).add
    (w311_tau_contMDiff.continuous.mul hΔy)

private lemma w311_logM_val (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    mvfderiv (𝓡 2) (fun z ↦ Real.log |w311ThetaMinus z|) x
        (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x) =
      (1 - ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2) /
        (2 * (2 + (x : EuclideanSpace ℝ (Fin 3)) 0)) := by
  rw [w311_logM_eq, s2_mvfderiv_log_two_add_coord0 x (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x),
    show w311Tau = fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (1 / 2 : ℝ) * (q : EuclideanSpace ℝ (Fin 3)) 0 from rfl,
    s2_mvfderiv_coord0_mgradient_half x]
  field_simp [(w311_two_add_pos x).ne']

private lemma w311_logH_val (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    mvfderiv (𝓡 2) (fun z ↦ Real.log (w311AbsH z)) x
        (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x) =
      (1 - ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2) /
        (4 * (2 + (x : EuclideanSpace ℝ (Fin 3)) 0)) := by
  rw [w311_logH_deriv x,
    s2_mvfderiv_log_two_add_coord0 x (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x),
    show w311Tau = fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (1 / 2 : ℝ) * (q : EuclideanSpace ℝ (Fin 3)) 0 from rfl,
    s2_mvfderiv_coord0_mgradient_half x]
  field_simp [(w311_two_add_pos x).ne']
  ring

private lemma w311_integral_ne :
    ∫ x, w311Printed x
        ∂TauCeti.riemannianVolume (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≠
      8 * Real.pi * timelikeQLE (𝓡 2) w311AbsH0 w311AbsH w311AlphaH0 w311AlphaJ w311Tau := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let μ := TauCeti.riemannianVolume (𝓡 2) S
  have hc_logM : Continuous (fun x : S ↦
      mvfderiv (𝓡 2) (fun z ↦ Real.log |w311ThetaMinus z|) x
        (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x)) := by
    simp_rw [w311_logM_val]
    exact (continuous_const.sub (s2_coord0_contMDiff.continuous.pow 2)).div
      (continuous_const.mul (continuous_const.add s2_coord0_contMDiff.continuous))
      fun x ↦ mul_ne_zero two_ne_zero (w311_two_add_pos x).ne'
  have hc_logH : Continuous (fun x : S ↦
      mvfderiv (𝓡 2) (fun z ↦ Real.log (w311AbsH z)) x
        (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x)) := by
    simp_rw [w311_logH_val]
    exact (continuous_const.sub (s2_coord0_contMDiff.continuous.pow 2)).div
      (continuous_const.mul (continuous_const.add s2_coord0_contMDiff.continuous))
      fun x ↦ mul_ne_zero (by norm_num) (w311_two_add_pos x).ne'
  have hi_printed : Integrable w311Printed μ := by
    change Integrable (fun x : S ↦ w311Common x +
      (mvfderiv (𝓡 2) (fun z ↦ Real.log |w311ThetaMinus z|) x
          (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x) +
        (1 / 2 : ℝ) * w311ConnNull x (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x))) μ
    exact (w311_common_continuous.add (hc_logM.add (continuous_const.mul
      w311_conn_cont))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_true : Integrable w311TrueIntegrand μ := by
    change Integrable (fun x : S ↦ w311Common x +
      (2 * mvfderiv (𝓡 2) (fun z ↦ Real.log (w311AbsH z)) x
          (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x) -
        mvfderiv (𝓡 2) (fun z ↦ Real.log |w311ThetaMinus z|) x
          (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x) -
        (1 / 2 : ℝ) * w311ConnNull x (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x))) μ
    exact (w311_common_continuous.add (((continuous_const.mul hc_logH).sub hc_logM).sub
      (continuous_const.mul w311_conn_cont))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let diff : S → ℝ := fun x ↦
    (1 - ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2) *
      (1 / (2 * (2 + (x : EuclideanSpace ℝ (Fin 3)) 0)) + 1)
  have hdiff_cont : Continuous diff :=
    (continuous_const.sub (s2_coord0_contMDiff.continuous.pow 2)).mul
      ((continuous_const.div
        (continuous_const.mul (continuous_const.add s2_coord0_contMDiff.continuous))
        fun x ↦ mul_ne_zero two_ne_zero (w311_two_add_pos x).ne').add continuous_const)
  have hdiff_nonneg : ∀ x : S, 0 ≤ diff x := fun x ↦
    mul_nonneg (sub_nonneg.mpr (s2_coord0_sq_le_one x))
      (add_nonneg (div_nonneg zero_le_one (by linarith [w311_two_add_pos x])) zero_le_one)
  have hdiff_pt : (fun x : S ↦ w311Printed x - w311TrueIntegrand x) = diff := by
    funext x
    dsimp only [w311Printed, w311TrueIntegrand, diff]
    have hc := congrFun w311_conn_eq x
    dsimp only at hc
    rw [w311_logM_val x, w311_logH_val x, hc]
    field_simp [(w311_two_add_pos x).ne']
    ring
  have hp1_pos : 0 < diff ⟨EuclideanSpace.single (1 : Fin 3) 1, s2_point_one_mem⟩ := by
    have h0 : (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = 0 := by simp
    dsimp only [diff]
    rw [h0]
    norm_num
  have hlint_pos : 0 < ∫⁻ x : S, ENNReal.ofReal (diff x) ∂μ :=
    TauCeti.lintegral_riemannianVolume_pos hdiff_cont ⟨_, hp1_pos⟩
  have hint_pos : 0 < ∫ x : S, diff x ∂μ := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hdiff_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ hdiff_nonneg), ENNReal.ofReal_pos] at hlint_pos
    exact hlint_pos
  have hsub_pos : 0 < ∫ x : S, w311Printed x ∂μ - ∫ x : S, w311TrueIntegrand x ∂μ := by
    rw [← integral_sub hi_printed hi_true, hdiff_pt]
    exact hint_pos
  rw [w311_trueIntegrand_eq]
  exact ne_of_gt (sub_pos.mp hsub_pos)

/-- **Erratum witness (`Main.tex:311`):** on the unit 2-sphere `S²` with `τ(x) = (1/2) x₀`,
`|H₀| ≡ 1`, `α_{H₀} ≡ 0`, future-trapped expansions `Θ_+ ≡ -1`, `Θ_-(x) = -(2 + x₀)`,
`B(∇_Y l^-, l^+) = 2 Y(x₀)`, and `α_J = -(1/2) ∇ln(2 + x₀) - ∇x₀` satisfying the null-frame
connection formula, the literal printed RHS of `Main.tex:311` (`\label{eq:QLE_trouble_term}`)
exceeds `8π · timelikeQLE` everywhere pointwise (and strictly at `e₁`), so their integrals
disagree. -/
theorem erratum_line311_sign_check :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let τ : S → ℝ := fun x ↦ (1 / 2 : ℝ) * (x : EuclideanSpace ℝ (Fin 3)) 0
    let absH0 : S → ℝ := fun _ ↦ 1
    let αH0 : (x : S) → TangentSpace (𝓡 2) x := 0
    let θPlus : S → ℝ := fun _ ↦ -1
    let θMinus : S → ℝ := fun x ↦ -(2 + (x : EuclideanSpace ℝ (Fin 3)) 0)
    let absH : S → ℝ := fun x ↦ Real.sqrt (θPlus x * θMinus x)
    let connNull : (x : S) → TangentSpace (𝓡 2) x → ℝ := fun x Y ↦
      2 * mvfderiv (𝓡 2) (fun z : S ↦ (z : EuclideanSpace ℝ (Fin 3)) 0) x Y
    let αJ : (x : S) → TangentSpace (𝓡 2) x := fun x ↦
      -(1 / 2 : ℝ) • TauCeti.Manifold.mgradient (𝓡 2)
        (fun z : S ↦ Real.log (2 + (z : EuclideanSpace ℝ (Fin 3)) 0)) x -
      TauCeti.Manifold.mgradient (𝓡 2)
        (fun z : S ↦ (z : EuclideanSpace ℝ (Fin 3)) 0) x
    let y : S → ℝ := fun x ↦
      timelikeHorizonLogMinus (absH x) (‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2)
        (TauCeti.Manifold.laplaceBeltrami (𝓡 2) τ x)
    let printed : S → ℝ := fun x ↦
      Real.sqrt (1 + ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2) *
          Real.cosh (referenceGaugeAngle (𝓡 2) absH0 τ x) * absH0 x +
        referenceGaugeAngle (𝓡 2) absH0 τ x * TauCeti.Manifold.laplaceBeltrami (𝓡 2) τ x -
        inner ℝ (αH0 x) (TauCeti.Manifold.mgradient (𝓡 2) τ x) +
        Real.sqrt (TauCeti.Manifold.laplaceBeltrami (𝓡 2) τ x ^ 2 +
          absH x ^ 2 * (1 - ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2)) +
        mvfderiv (𝓡 2) (fun z ↦ Real.log |θMinus z|) x (TauCeti.Manifold.mgradient (𝓡 2) τ x) +
        (1 / 2 : ℝ) * connNull x (TauCeti.Manifold.mgradient (𝓡 2) τ x) +
        τ x * TauCeti.Manifold.laplaceBeltrami (𝓡 2) y x
    (∀ x, 0 < absH0 x ∧ θPlus x < 0 ∧ θMinus x < 0 ∧
        ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ < 1) ∧
      (∀ x (Y : TangentSpace (𝓡 2) x), inner ℝ (αJ x) Y =
        mvfderiv (𝓡 2) (fun z ↦ Real.log (absH z)) x Y -
          mvfderiv (𝓡 2) (fun z ↦ Real.log |θMinus z|) x Y -
          (1 / 2 : ℝ) * connNull x Y) ∧
      ∫ x, printed x ∂TauCeti.riemannianVolume (𝓡 2) S ≠
        8 * Real.pi * timelikeQLE (𝓡 2) absH0 absH αH0 αJ τ := by
  intro S τ absH0 αH0 θPlus θMinus absH connNull αJ y printed
  refine ⟨fun x ↦ ⟨zero_lt_one, by norm_num [θPlus],
      neg_lt_zero.mpr (w311_two_add_pos x), w311_grad_lt_one x⟩,
    w311_alphaJ_eq, ?_⟩
  change ∫ x, printed x ∂TauCeti.riemannianVolume (𝓡 2) S ≠
    8 * Real.pi * timelikeQLE (𝓡 2) w311AbsH0 w311AbsH w311AlphaH0 w311AlphaJ w311Tau
  have hpr : printed = w311Printed := by
    funext x
    change Real.sqrt (1 + ‖TauCeti.Manifold.mgradient (𝓡 2) w311Tau x‖ ^ 2) *
          Real.cosh (referenceGaugeAngle (𝓡 2) w311AbsH0 w311Tau x) * w311AbsH0 x +
        referenceGaugeAngle (𝓡 2) w311AbsH0 w311Tau x *
          TauCeti.Manifold.laplaceBeltrami (𝓡 2) w311Tau x -
        inner ℝ (w311AlphaH0 x) (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x) +
        Real.sqrt (TauCeti.Manifold.laplaceBeltrami (𝓡 2) w311Tau x ^ 2 +
          w311AbsH x ^ 2 * (1 - ‖TauCeti.Manifold.mgradient (𝓡 2) w311Tau x‖ ^ 2)) +
        mvfderiv (𝓡 2) (fun z ↦ Real.log |w311ThetaMinus z|) x
          (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x) +
        (1 / 2 : ℝ) * w311ConnNull x (TauCeti.Manifold.mgradient (𝓡 2) w311Tau x) +
        w311Tau x * TauCeti.Manifold.laplaceBeltrami (𝓡 2) w311Y x = w311Printed x
    dsimp only [w311Printed, w311Common]
    ring
  rw [hpr]
  exact w311_integral_ne

/-- **Erratum witness (`Main.tex:316`):** on the unit 2-sphere `S²` with `τ ≡ 0`, `|H₀| ≡ 1`,
`|H|(x) = exp(x₀)`, and `α_{H₀} = α_J = 0`, the optimal embedding equation `div j^{new} = 0` holds
everywhere, yet at `p = e₀` we have `Δy(p) = -2` while the literal RHS
`div(ρ̃₁ ∇τ - α_{H₀} - ∇θ₀)(p) = 0` of `Main.tex:316` vanishes. -/
theorem erratum_line316_missing_connection_terms :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let absH0 : S → ℝ := fun _ ↦ 1
    let absH : S → ℝ := fun z ↦ Real.exp ((z : EuclideanSpace ℝ (Fin 3)) 0)
    let αH0 : (x : S) → TangentSpace (𝓡 2) x := 0
    let αJ : (x : S) → TangentSpace (𝓡 2) x := 0
    let τ : S → ℝ := fun _ ↦ 0
    let p : S := ⟨EuclideanSpace.single (0 : Fin 3) 1, by
      rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs, abs_one]⟩
    let y : S → ℝ := fun z ↦
      timelikeHorizonLogMinus (absH z) (‖TauCeti.Manifold.mgradient (𝓡 2) τ z‖ ^ 2)
        (TauCeti.Manifold.laplaceBeltrami (𝓡 2) τ z)
    (∀ x, 0 < absH0 x ∧ 0 < absH x ∧ ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ < 1) ∧
      (∀ x, TauCeti.Manifold.divergence (𝓡 2)
        (timelikeCurrent (𝓡 2) absH0 absH αH0 αJ τ) x = 0) ∧
      TauCeti.Manifold.laplaceBeltrami (𝓡 2) y p = -2 ∧
      TauCeti.Manifold.divergence (𝓡 2)
        (fun z ↦ tildeRho1 (𝓡 2) absH0 absH τ z • TauCeti.Manifold.mgradient (𝓡 2) τ z -
          αH0 z - TauCeti.Manifold.mgradient (𝓡 2) (referenceGaugeAngle (𝓡 2) absH0 τ) z) p = 0 ∧
      TauCeti.Manifold.laplaceBeltrami (𝓡 2) y p ≠
        TauCeti.Manifold.divergence (𝓡 2)
          (fun z ↦ tildeRho1 (𝓡 2) absH0 absH τ z • TauCeti.Manifold.mgradient (𝓡 2) τ z -
            αH0 z -
            TauCeti.Manifold.mgradient (𝓡 2) (referenceGaugeAngle (𝓡 2) absH0 τ) z) p := by
  intro S absH0 absH αH0 αJ τ p y
  have hθ₀ : referenceGaugeAngle (𝓡 2) absH0 τ = fun _ ↦ 0 := by
    funext x
    rw [referenceGaugeAngle_def, show τ = fun _ : S ↦ (0 : ℝ) from rfl,
      TauCeti.Manifold.laplaceBeltrami_const]
    simp
  have hθ : timelikeSurfaceAngle (𝓡 2) absH τ = fun _ ↦ 0 := by
    funext x
    rw [timelikeSurfaceAngle_def, timelikeGaugeAngle_def,
      show τ = fun _ : S ↦ (0 : ℝ) from rfl, TauCeti.Manifold.laplaceBeltrami_const]
    simp
  have hj_zero : timelikeCurrent (𝓡 2) absH0 absH αH0 αJ τ = 0 := by
    funext x
    rw [timelikeCurrent_def, show τ = fun _ : S ↦ (0 : ℝ) from rfl,
      TauCeti.Manifold.mgradient_const, hθ₀, hθ]
    simp [αH0, αJ, TauCeti.Manifold.mgradient_const]
  have hrhs_zero : (fun z : S ↦
      tildeRho1 (𝓡 2) absH0 absH τ z • TauCeti.Manifold.mgradient (𝓡 2) τ z -
        αH0 z - TauCeti.Manifold.mgradient (𝓡 2) (referenceGaugeAngle (𝓡 2) absH0 τ) z) = 0 := by
    funext z
    rw [show τ = fun _ : S ↦ (0 : ℝ) from rfl, TauCeti.Manifold.mgradient_const, hθ₀]
    simp [αH0, TauCeti.Manifold.mgradient_const]
  have hy_eq : y = fun z : S ↦ (z : EuclideanSpace ℝ (Fin 3)) 0 := by
    funext z
    dsimp only [y, absH]
    rw [show τ = fun _ : S ↦ (0 : ℝ) from rfl,
      TauCeti.Manifold.mgradient_const, TauCeti.Manifold.laplaceBeltrami_const]
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [timelikeHorizonLogMinus_eq_log_sub_angle (Real.exp_pos _) (by norm_num),
      timelikeGaugeAngle_def]
    simp
  have hΔy : TauCeti.Manifold.laplaceBeltrami (𝓡 2) y p = -2 := by
    have heval : (fun z : S ↦ (z : EuclideanSpace ℝ (Fin 3)) 0) =
        (MvPolynomial.sphereEval (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) : S → ℝ) := by
      funext z; simp [MvPolynomial.sphereEval_apply]
    have hp0 : (p : EuclideanSpace ℝ (Fin 3)) 0 = 1 := by simp [p]
    rw [hy_eq, heval, MvPolynomial.laplaceBeltrami_sphereEval_X_zero_fin_three p,
      MvPolynomial.sphereEval_apply, MvPolynomial.eval_X, hp0]
    norm_num
  have hdiv_j : ∀ x : S,
      TauCeti.Manifold.divergence (𝓡 2) (timelikeCurrent (𝓡 2) absH0 absH αH0 αJ τ) x = 0 := by
    intro x
    rw [hj_zero, TauCeti.Manifold.divergence_zero]
  have hdiv_rhs : TauCeti.Manifold.divergence (𝓡 2)
      (fun z ↦ tildeRho1 (𝓡 2) absH0 absH τ z • TauCeti.Manifold.mgradient (𝓡 2) τ z -
        αH0 z - TauCeti.Manifold.mgradient (𝓡 2) (referenceGaugeAngle (𝓡 2) absH0 τ) z) p = 0 := by
    rw [hrhs_zero, TauCeti.Manifold.divergence_zero]
  refine ⟨fun x ↦ ⟨zero_lt_one, Real.exp_pos _, ?_⟩, hdiv_j, hΔy, hdiv_rhs, ?_⟩
  · rw [show τ = fun _ : S ↦ (0 : ℝ) from rfl, TauCeti.Manifold.mgradient_const]
    simp
  · rw [hΔy, hdiv_rhs]
    norm_num

/-- **Erratum witness (`Main.tex:365`):** in the Reissner–Nordström spacetime with `M = 1` and
`Q = 1/2`, radius `r = 1` lies strictly between `r_- = 1 - √(3/4)` and `r_+ = 1 + √(3/4)`, has
negative lapse `f_{RN}(1) = -3/4 < 0` and quasi-local mass `rnQLM 1 (1/2) 1 = 1 + √(3/4)`, yet does
not lie in `{r : ℝ | r_- ≤ r ∧ r_+ ≤ r}`. -/
theorem erratum_line365_interval_direction :
    (1 : ℝ) ∈ Set.Icc (rnInnerHorizon 1 (1 / 2)) (rnOuterHorizon 1 (1 / 2)) ∧
      rnLapse 1 (1 / 2) 1 = -3 / 4 ∧
      rnQLM 1 (1 / 2) 1 = 1 + Real.sqrt (3 / 4) ∧
      (1 : ℝ) ∉ {r : ℝ | rnInnerHorizon 1 (1 / 2) ≤ r ∧ rnOuterHorizon 1 (1 / 2) ≤ r} ∧
      {r : ℝ | rnInnerHorizon 1 (1 / 2) ≤ r ∧ rnOuterHorizon 1 (1 / 2) ≤ r} ≠
        Set.Icc (rnInnerHorizon 1 (1 / 2)) (rnOuterHorizon 1 (1 / 2)) := by
  have hsqrt_pos : 0 < Real.sqrt (3 / 4 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hrm : rnInnerHorizon 1 (1 / 2) = 1 - Real.sqrt (3 / 4) := by
    rw [rnInnerHorizon_def]; norm_num
  have hrp : rnOuterHorizon 1 (1 / 2) = 1 + Real.sqrt (3 / 4) := by
    rw [rnOuterHorizon_def]; norm_num
  have hlapse : rnLapse 1 (1 / 2) 1 = -3 / 4 := by
    rw [rnLapse_def]; norm_num
  have hmem : (1 : ℝ) ∈ Set.Icc (rnInnerHorizon 1 (1 / 2)) (rnOuterHorizon 1 (1 / 2)) := by
    rw [hrm, hrp]; exact ⟨by linarith, by linarith⟩
  have hnot : (1 : ℝ) ∉
      {r : ℝ | rnInnerHorizon 1 (1 / 2) ≤ r ∧ rnOuterHorizon 1 (1 / 2) ≤ r} := by
    rw [Set.mem_ofPred_eq, hrp]
    rintro ⟨_, h⟩
    linarith
  have hqlm : rnQLM 1 (1 / 2) 1 = 1 + Real.sqrt (3 / 4) := by
    rw [rnQLM_eq_add_abs_of_between_horizons (by norm_num) zero_lt_one hmem.1 hmem.2, hlapse]
    norm_num
  refine ⟨hmem, hlapse, hqlm, hnot, ?_⟩
  intro heq
  apply hnot
  rw [heq]
  exact hmem

end Papers.arxiv_2407_00593
end
