module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Kirisits, Kemal Raik, Otmar
   Scherzer, Christina Strohmenger, Jikai Yan, "Using the Transport of Intensity and the
   Transport of Phase Equation for Phase Retrieval", arXiv:2406.14143,
   https://arxiv.org/abs/2406.14143. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14143.Basic
public import Papers.arxiv_2406_14143.CharacteristicTPE
public import Papers.arxiv_2406_14143.GaussianBeam

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Papers.arxiv_2406_14143.Derivation

/-!
# Explicit Characteristic ODE Solutions: Constant Transverse Intensity & Gaussian Beam

Formalization of the two explicit characteristic examples in Section 4.1
(`\label{eq:charauniforsolution}` and `\label{eq:gaussianbeamcharac}`) of `arXiv:2406.14143`:

1. **Constant transverse intensity**: explicit linear
   characteristic curves (`uniformIntensityChar_solves`) and global affine solution
   `affineUniformPhase` (`affineUniformPhase_solvesTPE`).
2. **Gaussian beam characteristic ODEs**: closed-form
   derivatives `gaussianBeamCharRHS_p`, `gaussianBeamCharRHS_q`, `gaussianBeamCharRHS_r`,
   matching $-\hat{I}_x, -\hat{I}_y, -\hat{I}_z$ (`gaussianBeam_characteristic_rhs_eq`), and
   characteristic ODE satisfaction along Gaussian beam rays
   (`gaussianBeam_satisfies_characteristic`).

## Main declarations

* `Papers.arxiv_2406_14143.uniformIntensityCharX`,
  `Papers.arxiv_2406_14143.uniformIntensityCharY`,
  `Papers.arxiv_2406_14143.uniformIntensityCharZ`,
  `Papers.arxiv_2406_14143.uniformIntensityCharS`,
  `Papers.arxiv_2406_14143.uniformIntensityChar_solves`,
  `Papers.arxiv_2406_14143.affineUniformPhase`,
  `Papers.arxiv_2406_14143.affineUniformPhase_solvesTPE`
* `Papers.arxiv_2406_14143.gaussianBeamCharRHS_p`,
  `Papers.arxiv_2406_14143.gaussianBeamCharRHS_q`,
  `Papers.arxiv_2406_14143.gaussianBeamCharRHS_r`,
  `Papers.arxiv_2406_14143.gaussianBeam_characteristic_rhs_eq`,
  `Papers.arxiv_2406_14143.gaussianBeam_satisfies_characteristic`

## Source correspondence

- `\label{eq:charauniforsolution}`: `uniformIntensityCharX`, `uniformIntensityCharY`,
  `uniformIntensityCharZ`, `uniformIntensityCharS`, `uniformIntensityChar_solves`,
  `affineUniformPhase`, `affineUniformPhase_solvesTPE`
- `\label{eq:gaussianbeamcharac}`: `gaussianBeamCharRHS_p`, `gaussianBeamCharRHS_q`,
  `gaussianBeamCharRHS_r`, `gaussianBeam_characteristic_rhs_eq`,
  `gaussianBeam_satisfies_characteristic`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_14143

open InnerProductSpace Laplacian Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### 1. Constant Transverse Intensity -/

section ConstantTransverseIntensity

/-- Explicit $x(\tau) = -2 p_0 \tau + x_0$ characteristic coordinate for constant transverse
intensity $I_x = I_y = 0$. -/
def uniformIntensityCharX (x₀ p₀ τ : ℝ) : ℝ := -2 * p₀ * τ + x₀

/-- Explicit $y(\tau) = -2 q_0 \tau + y_0$ characteristic coordinate for constant transverse
intensity $I_x = I_y = 0$. -/
def uniformIntensityCharY (y₀ q₀ τ : ℝ) : ℝ := -2 * q₀ * τ + y₀

/-- Explicit $z(\tau) = 2 k \tau$ characteristic coordinate for constant transverse intensity
$I_x = I_y = 0$. -/
def uniformIntensityCharZ (k τ : ℝ) : ℝ := 2 * k * τ

/-- Explicit $s(\tau) = -(p_0^2 + q_0^2)\tau + s_0$ characteristic coordinate for constant
transverse intensity $I_x = I_y = 0$. -/
def uniformIntensityCharS (s₀ p₀ q₀ τ : ℝ) : ℝ := -(p₀ ^ 2 + q₀ ^ 2) * τ + s₀

/-- Verification that the explicit straight-line trajectories
solve the full 7-component characteristic ODE system and initial conditions globally on $\mathbb{R}$
whenever $I(\vx, z)$ is constant in $\vx$ ($I(\vx, z) = I_0(z)$) and $k \neq 0$. -/
theorem uniformIntensityChar_solves {k x₀ y₀ : ℝ} (hk : k ≠ 0)
    (I₀ : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    let I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ z ↦ I₀ z;
    let s₀ := g (joinXY x₀ y₀);
    let p₀ := partialXY 0 g (joinXY x₀ y₀);
    let q₀ := partialXY 1 g (joinXY x₀ y₀);
    let r₀ := (p₀ ^ 2 + q₀ ^ 2) / (2 * k);
    IsTPECharacteristic k I Set.univ
      (uniformIntensityCharX x₀ p₀) (uniformIntensityCharY y₀ q₀) (uniformIntensityCharZ k)
      (uniformIntensityCharS s₀ p₀ q₀) (fun _ ↦ p₀) (fun _ ↦ q₀) (fun _ ↦ r₀) ∧
    IsTPECharacteristicInitial k I g x₀ y₀
      (uniformIntensityCharX x₀ p₀) (uniformIntensityCharY y₀ q₀) (uniformIntensityCharZ k)
      (uniformIntensityCharS s₀ p₀ q₀) (fun _ ↦ p₀) (fun _ ↦ q₀) (fun _ ↦ r₀) := by
  intro I s₀ p₀ q₀ r₀
  have hIhat : ∀ v z, intensityHat I v z = 0 := fun v z ↦ by
    rw [intensityHat_def]
    change Δ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (I₀ z)) v / Real.sqrt (I₀ z) = 0
    rw [InnerProductSpace.laplacian_const, Pi.zero_apply, zero_div]
  refine ⟨fun τ _ ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · convert ((hasDerivAt_id τ).const_mul (-2 * p₀)).add_const x₀ using 1
    · ext t; simp [uniformIntensityCharX]
    · ring
  · convert ((hasDerivAt_id τ).const_mul (-2 * q₀)).add_const y₀ using 1
    · ext t; simp [uniformIntensityCharY]
    · ring
  · convert (hasDerivAt_id τ).const_mul (2 * k) using 1
    · ext t; simp [uniformIntensityCharZ]
    · ring
  · have h2k : 2 * k ≠ 0 := mul_ne_zero two_ne_zero hk
    have hcoeff : -2 * p₀ ^ 2 - 2 * q₀ ^ 2 + 2 * k * r₀ = -(p₀ ^ 2 + q₀ ^ 2) := by
      dsimp [r₀]; field_simp [h2k]; ring
    rw [hcoeff]
    convert ((hasDerivAt_id τ).const_mul (-(p₀ ^ 2 + q₀ ^ 2))).add_const s₀ using 1
    · ext t; simp [uniformIntensityCharS]
    · ring
  · have hfn : (fun v ↦ intensityHat I v (uniformIntensityCharZ k τ)) = fun _ ↦ 0 :=
      funext fun v ↦ hIhat v _
    rw [hfn, partialXY_const, neg_zero]
    exact hasDerivAt_const τ p₀
  · have hfn : (fun v ↦ intensityHat I v (uniformIntensityCharZ k τ)) = fun _ ↦ 0 :=
      funext fun v ↦ hIhat v _
    rw [hfn, partialXY_const, neg_zero]
    exact hasDerivAt_const τ q₀
  · have hfn : intensityHat I (joinXY (uniformIntensityCharX x₀ p₀ τ)
        (uniformIntensityCharY y₀ q₀ τ)) = fun _ ↦ 0 := funext fun t ↦ hIhat _ t
    rw [derivZ_apply, hfn, deriv_const, neg_zero]
    exact hasDerivAt_const τ r₀
  · rw [isTPECharacteristicInitial_iff]
    simp [uniformIntensityCharX, uniformIntensityCharY, uniformIntensityCharZ,
      uniformIntensityCharS, s₀, p₀, q₀, r₀, hIhat]

/-- Global TPE solution
$\phi(x, y, z) = \alpha x + \beta y + \gamma + z \frac{\alpha^2 + \beta^2}{2k}$
for affine initial data $g(x, y) = \alpha x + \beta y + \gamma$ and constant transverse intensity
$I(\vx, z) = I_0(z)$. -/
def affineUniformPhase (k α β γ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℝ :=
  α * v 0 + β * v 1 + γ + z * (α ^ 2 + β ^ 2) / (2 * k)

theorem affineUniformPhase_def (k α β γ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    affineUniformPhase k α β γ v z = α * v 0 + β * v 1 + γ + z * (α ^ 2 + β ^ 2) / (2 * k) := rfl

@[simp]
theorem affineUniformPhase_at_zero (k α β γ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    affineUniformPhase k α β γ v 0 = α * v 0 + β * v 1 + γ := by
  simp [affineUniformPhase_def]

/-- `affineUniformPhase k α β γ` solves the TPE globally on $\mathbb{R}^2 \times \mathbb{R}$ for
any $k \neq 0$ and any transversely constant intensity $I(\vx, z) = I_0(z)$. -/
theorem affineUniformPhase_solvesTPE {k : ℝ} (hk : k ≠ 0) (α β γ : ℝ) (I₀ : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    SolvesTPEAt k (fun _ s ↦ I₀ s) (affineUniformPhase k α β γ) v z := by
  let ξ : EuclideanSpace ℝ (Fin 2) := joinXY α β
  have hfun_xy : (fun y ↦ affineUniformPhase k α β γ y z) =
      fun y ↦ (innerSL ℝ ξ) y + (γ + z * (α ^ 2 + β ^ 2) / (2 * k)) := by
    ext y
    rw [affineUniformPhase_def, innerSL_apply_apply, real_inner_comm, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp [ξ]
    ring
  have hgrad : ∇ (fun y ↦ affineUniformPhase k α β γ y z) v = ξ := by
    rw [hfun_xy, (((innerSL ℝ ξ).hasFDerivAt.add_const _).hasGradientAt).gradient]
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    ext y
    simp
  have hnorm : ‖ξ‖ ^ 2 = α ^ 2 + β ^ 2 := norm_sq_joinXY α β
  have hdz : derivZ (affineUniformPhase k α β γ) v z = (α ^ 2 + β ^ 2) / (2 * k) := by
    rw [derivZ_apply]
    have hfun : affineUniformPhase k α β γ v =
        fun s ↦ ((α ^ 2 + β ^ 2) / (2 * k)) * s + (α * v 0 + β * v 1 + γ) := by
      ext s; rw [affineUniformPhase_def]; ring
    simp [hfun]
  have hIhat : intensityHat (fun _ s ↦ I₀ s) v z = 0 := by
    rw [intensityHat_def]
    change Δ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (I₀ z)) v / Real.sqrt (I₀ z) = 0
    rw [InnerProductSpace.laplacian_const, Pi.zero_apply, zero_div]
  rw [solvesTPEAt_iff, hdz, hgrad, hnorm, hIhat]
  have h2k : 2 * k ≠ 0 := mul_ne_zero two_ne_zero hk
  field_simp [h2k]
  ring

end ConstantTransverseIntensity

/-! ### 2. Gaussian Beam Characteristic ODEs -/

section GaussianBeamCharacteristics

/-- Right-hand side for $p' = -\hat{I}_x = -8 x w^{-4}(z)$ in the Gaussian beam characteristic
system. -/
def gaussianBeamCharRHS_p (k zR x z : ℝ) : ℝ :=
  -8 * x / (gaussianBeamWaist k zR z) ^ 4

/-- Right-hand side for $q' = -\hat{I}_y = -8 y w^{-4}(z)$ in the Gaussian beam characteristic
system. -/
def gaussianBeamCharRHS_q (k zR y z : ℝ) : ℝ :=
  -8 * y / (gaussianBeamWaist k zR z) ^ 4

/-- Right-hand side for $r' = -\hat{I}_z$ in the Gaussian beam characteristic system:
$$r' = -\frac{8 z z_R^2 (-2 (x^2 + y^2) z_R^2 + w_0^2 (z^2 + z_R^2))}{w_0^4 (z^2 + z_R^2)^3}.$$ -/
def gaussianBeamCharRHS_r (k zR x y z : ℝ) : ℝ :=
  -(8 * z * zR ^ 2 * (-2 * (x ^ 2 + y ^ 2) * zR ^ 2 +
    (gaussianBeamWaistZero k zR) ^ 2 * (z ^ 2 + zR ^ 2))) /
    ((gaussianBeamWaistZero k zR) ^ 4 * (z ^ 2 + zR ^ 2) ^ 3)

/-- Exact identification of $-\hat{I}_x$, $-\hat{I}_y$, and $-\hat{I}_z$ for the Gaussian beam
intensity (`gaussianBeamIntensity` and `gaussianBeamIntensityNorm`) with the closed-form
characteristic ODE right-hand sides. -/
theorem gaussianBeam_characteristic_rhs_eq {k zR : ℝ} (hk : 0 < k) (hzR : 0 < zR)
    (x y z : ℝ) :
    (-partialXY 0 (fun v ↦ intensityHat (gaussianBeamIntensity k zR) v z) (joinXY x y) =
      gaussianBeamCharRHS_p k zR x z) ∧
    (-partialXY 1 (fun v ↦ intensityHat (gaussianBeamIntensity k zR) v z) (joinXY x y) =
      gaussianBeamCharRHS_q k zR y z) ∧
    (-derivZ (intensityHat (gaussianBeamIntensity k zR)) (joinXY x y) z =
      gaussianBeamCharRHS_r k zR x y z) ∧
    (-partialXY 0 (fun v ↦ intensityHat (gaussianBeamIntensityNorm k zR) v z) (joinXY x y) =
      gaussianBeamCharRHS_p k zR x z) ∧
    (-partialXY 1 (fun v ↦ intensityHat (gaussianBeamIntensityNorm k zR) v z) (joinXY x y) =
      gaussianBeamCharRHS_q k zR y z) ∧
    (-derivZ (intensityHat (gaussianBeamIntensityNorm k zR)) (joinXY x y) z =
      gaussianBeamCharRHS_r k zR x y z) := by
  have hfun_hat : (fun v ↦ intensityHat (gaussianBeamIntensity k zR) v z) =
      fun v ↦ (4 / (gaussianBeamWaist k zR z) ^ 4) * ‖v‖ ^ 2 -
        4 / (gaussianBeamWaist k zR z) ^ 2 := by
    ext v
    rw [intensityHat_gaussianBeam hk hzR v z]
    ring
  have hfun_hat_norm : (fun v ↦ intensityHat (gaussianBeamIntensityNorm k zR) v z) =
      (fun v ↦ intensityHat (gaussianBeamIntensity k zR) v z) := by
    ext v
    rw [intensityHat_gaussianBeamNorm hk hzR, intensityHat_gaussianBeam hk hzR]
  have hgrad_hat : ∇ (fun v ↦ intensityHat (gaussianBeamIntensity k zR) v z) (joinXY x y) =
      (8 / (gaussianBeamWaist k zR z) ^ 4) • joinXY x y := by
    rw [hfun_hat]
    have hsub : (fun v : EuclideanSpace ℝ (Fin 2) ↦
        (4 / (gaussianBeamWaist k zR z) ^ 4) * ‖v‖ ^ 2 - 4 / (gaussianBeamWaist k zR z) ^ 2) =
        fun v ↦ (2 * (4 / (gaussianBeamWaist k zR z) ^ 4)) / 2 * ‖v‖ ^ 2 +
          (-4 / (gaussianBeamWaist k zR z) ^ 2) := by
      ext v; ring
    rw [hsub, TauCeti.gradient_mul_norm_sq_add]
    congr 1; ring
  have hpx : -partialXY 0 (fun v ↦ intensityHat (gaussianBeamIntensity k zR) v z) (joinXY x y) =
      gaussianBeamCharRHS_p k zR x z := by
    rw [partialXY_apply, ← inner_gradient_left, hgrad_hat, inner_smul_left]
    simp [EuclideanSpace.inner_single_right, gaussianBeamCharRHS_p]
    ring
  have hpy : -partialXY 1 (fun v ↦ intensityHat (gaussianBeamIntensity k zR) v z) (joinXY x y) =
      gaussianBeamCharRHS_q k zR y z := by
    rw [partialXY_apply, ← inner_gradient_left, hgrad_hat, inner_smul_left]
    simp [EuclideanSpace.inner_single_right, gaussianBeamCharRHS_q]
    ring
  have hpz : -derivZ (intensityHat (gaussianBeamIntensity k zR)) (joinXY x y) z =
      gaussianBeamCharRHS_r k zR x y z := by
    have hw : ∀ s, gaussianBeamWaist k zR s ^ 2 =
        (gaussianBeamWaistZero k zR) ^ 2 * (s ^ 2 + zR ^ 2) / zR ^ 2 := fun s ↦ by
      rw [gaussianBeamWaist_def, mul_pow, Real.sq_sqrt (by positivity)]
      have hzR0 : zR ≠ 0 := hzR.ne'
      field_simp [hzR0]; ring
    have hw0_pos : 0 < gaussianBeamWaistZero k zR := gaussianBeamWaistZero_pos hk hzR
    have hw0_ne : gaussianBeamWaistZero k zR ≠ 0 := hw0_pos.ne'
    have hzR0 : zR ≠ 0 := hzR.ne'
    have hD : z ^ 2 + zR ^ 2 ≠ 0 := by positivity
    have hfun_s : intensityHat (gaussianBeamIntensity k zR) (joinXY x y) =
        fun s ↦ (4 * (x ^ 2 + y ^ 2) * zR ^ 4 / (gaussianBeamWaistZero k zR) ^ 4) *
          (s ^ 2 + zR ^ 2)⁻¹ ^ 2 -
          (4 * zR ^ 2 / (gaussianBeamWaistZero k zR) ^ 2) * (s ^ 2 + zR ^ 2)⁻¹ := by
      ext s
      rw [intensityHat_gaussianBeam hk hzR (joinXY x y) s, norm_sq_joinXY]
      have hw4 : gaussianBeamWaist k zR s ^ 4 = (gaussianBeamWaist k zR s ^ 2) ^ 2 := by ring
      rw [hw4, hw s]
      have hDs : s ^ 2 + zR ^ 2 ≠ 0 := by positivity
      field_simp [hw0_ne, hzR0, hDs]
    have hD_der : HasDerivAt (fun s : ℝ ↦ s ^ 2 + zR ^ 2) (2 * z) z := by
      simpa using ((hasDerivAt_pow 2 z).add_const (zR ^ 2))
    have hinv : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + zR ^ 2)⁻¹)
        (-(2 * z) / (z ^ 2 + zR ^ 2) ^ 2) z := hD_der.inv hD
    have hinv2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + zR ^ 2)⁻¹ ^ 2)
        (2 * (z ^ 2 + zR ^ 2)⁻¹ * (-(2 * z) / (z ^ 2 + zR ^ 2) ^ 2)) z := by
      convert hinv.pow 2 using 1; ring
    have htot := (hinv2.const_mul (4 * (x ^ 2 + y ^ 2) * zR ^ 4 /
        (gaussianBeamWaistZero k zR) ^ 4)).sub
      (hinv.const_mul (4 * zR ^ 2 / (gaussianBeamWaistZero k zR) ^ 2))
    rw [derivZ_apply, hfun_s]
    convert congrArg Neg.neg htot.deriv using 1
    rw [gaussianBeamCharRHS_r]
    field_simp [hw0_ne, hzR0, hD]
    ring
  refine ⟨hpx, hpy, hpz, ?_, ?_, ?_⟩
  · rw [hfun_hat_norm]; exact hpx
  · rw [hfun_hat_norm]; exact hpy
  · have hfn : intensityHat (gaussianBeamIntensityNorm k zR) (joinXY x y) =
        intensityHat (gaussianBeamIntensity k zR) (joinXY x y) := by
      ext s
      rw [intensityHat_gaussianBeamNorm hk hzR, intensityHat_gaussianBeam hk hzR]
    rw [derivZ_apply, hfn, ← derivZ_apply]; exact hpz

/-- Along any projected characteristic curve $(x(\tau), y(\tau), z(\tau))$ of the Gaussian beam
phase `gaussianBeamPhase k zR`, the lifted functions $(x, y, z, s, p, q, r)$ solve the explicit
Gaussian beam characteristic ODE system. -/
theorem gaussianBeam_satisfies_characteristic {k zR : ℝ} (hk : 0 < k) (hzR : 0 < zR)
    {J : Set ℝ} {x y z : ℝ → ℝ}
    (hx : ∀ τ ∈ J, HasDerivAt x
      (-2 * partialXY 0 (fun v ↦ gaussianBeamPhase k zR v (z τ)) (joinXY (x τ) (y τ))) τ)
    (hy : ∀ τ ∈ J, HasDerivAt y
      (-2 * partialXY 1 (fun v ↦ gaussianBeamPhase k zR v (z τ)) (joinXY (x τ) (y τ))) τ)
    (hz : ∀ τ ∈ J, HasDerivAt z (2 * k) τ) :
    let s := fun τ ↦ gaussianBeamPhase k zR (joinXY (x τ) (y τ)) (z τ);
    let p := fun τ ↦ partialXY 0 (fun v ↦ gaussianBeamPhase k zR v (z τ)) (joinXY (x τ) (y τ));
    let q := fun τ ↦ partialXY 1 (fun v ↦ gaussianBeamPhase k zR v (z τ)) (joinXY (x τ) (y τ));
    let r := fun τ ↦ derivZ (gaussianBeamPhase k zR) (joinXY (x τ) (y τ)) (z τ);
    ∀ τ ∈ J,
      HasDerivAt x (-2 * p τ) τ ∧
      HasDerivAt y (-2 * q τ) τ ∧
      HasDerivAt z (2 * k) τ ∧
      HasDerivAt s (-2 * p τ ^ 2 - 2 * q τ ^ 2 + 2 * k * r τ) τ ∧
      HasDerivAt p (gaussianBeamCharRHS_p k zR (x τ) (z τ)) τ ∧
      HasDerivAt q (gaussianBeamCharRHS_q k zR (y τ) (z τ)) τ ∧
      HasDerivAt r (gaussianBeamCharRHS_r k zR (x τ) (y τ) (z τ)) τ := by
  intro s p q r
  have hφ_c2 : ∀ (v : EuclideanSpace ℝ (Fin 2)) (t : ℝ), ContDiffAt ℝ 2
      (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ gaussianBeamPhase k zR u.1 u.2) (v, t) := by
    intro v t
    have hfun : (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ gaussianBeamPhase k zR u.1 u.2) =
        fun u ↦ (-k) * ‖u.1‖ ^ 2 * u.2 / (2 * (u.2 ^ 2 + zR ^ 2)) +
          Real.arctan (u.2 / zR) + 3 * Real.pi / 2 := by
      ext u; rw [gaussianBeamPhase_def]
    rw [hfun]
    have hden : 2 * (t ^ 2 + zR ^ 2) ≠ 0 := by positivity
    have hnum : ContDiffAt ℝ 2
        (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (-k) * ‖u.1‖ ^ 2 * u.2) (v, t) :=
      ((contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_fst)).mul contDiff_snd).contDiffAt
    have hden_c : ContDiffAt ℝ 2
        (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ 2 * (u.2 ^ 2 + zR ^ 2)) (v, t) :=
      (contDiff_const.mul ((contDiff_snd.pow 2).add contDiff_const)).contDiffAt
    have harc_c : ContDiffAt ℝ 2
        (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Real.arctan (u.2 / zR)) (v, t) :=
      (Real.contDiff_arctan.comp (contDiff_snd.div_const zR)).contDiffAt
    exact ((hnum.div hden_c hden).add harc_c).add contDiffAt_const
  have hIhat_c1 : ∀ (v : EuclideanSpace ℝ (Fin 2)) (t : ℝ), ContDiffAt ℝ 1
      (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        intensityHat (gaussianBeamIntensity k zR) u.1 u.2) (v, t) := by
    intro v t
    have hfun : (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        intensityHat (gaussianBeamIntensity k zR) u.1 u.2) =
        fun u ↦ 4 * ‖u.1‖ ^ 2 / (gaussianBeamWaist k zR u.2) ^ 4 -
          4 / (gaussianBeamWaist k zR u.2) ^ 2 := by
      ext u; exact intensityHat_gaussianBeam hk hzR u.1 u.2
    rw [hfun]
    have hw2 : ∀ t', gaussianBeamWaist k zR t' ^ 2 =
        2 * (t' ^ 2 + zR ^ 2) / (k * zR) := gaussianBeamWaist_sq hk hzR
    have hfun2 : (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        4 * ‖u.1‖ ^ 2 / (gaussianBeamWaist k zR u.2) ^ 4 -
          4 / (gaussianBeamWaist k zR u.2) ^ 2) =
        fun u ↦ 4 * ‖u.1‖ ^ 2 / (2 * (u.2 ^ 2 + zR ^ 2) / (k * zR)) ^ 2 -
          4 / (2 * (u.2 ^ 2 + zR ^ 2) / (k * zR)) := by
      ext u
      have hw4 : gaussianBeamWaist k zR u.2 ^ 4 = (gaussianBeamWaist k zR u.2 ^ 2) ^ 2 := by ring
      rw [hw4, hw2]
    rw [hfun2]
    have hden_ne : 2 * (t ^ 2 + zR ^ 2) / (k * zR) ≠ 0 := by positivity
    have hden_c : ContDiffAt ℝ 1
        (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ 2 * (u.2 ^ 2 + zR ^ 2) / (k * zR)) (v, t) :=
      ((contDiff_const.mul ((contDiff_snd.pow 2).add contDiff_const)).div_const (k * zR)).contDiffAt
    have hnum_c : ContDiffAt ℝ 1
        (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ 4 * ‖u.1‖ ^ 2) (v, t) :=
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_fst)).contDiffAt
    exact (hnum_c.div (hden_c.pow 2) (pow_ne_zero 2 hden_ne)).sub
      (contDiffAt_const.div hden_c hden_ne)
  have hchar := characteristic_of_solvesTPE
    (fun τ _ ↦ hφ_c2 _ _)
    (fun τ _ ↦ hIhat_c1 _ _)
    (fun τ _ ↦ Filter.Eventually.of_forall fun u ↦ gaussianBeam_solvesTPE hk hzR u.1 u.2)
    hx hy hz
  intro τ hτ
  rcases hchar τ hτ with ⟨hdx, hdy, hdz, hds, hdp, hdq, hdr⟩
  obtain ⟨hrhs_p, hrhs_q, hrhs_r, _, _, _⟩ :=
    gaussianBeam_characteristic_rhs_eq hk hzR (x τ) (y τ) (z τ)
  rw [hrhs_p] at hdp
  rw [hrhs_q] at hdq
  rw [hrhs_r] at hdr
  exact ⟨hdx, hdy, hdz, hds, hdp, hdq, hdr⟩

end GaussianBeamCharacteristics

end Papers.arxiv_2406_14143
