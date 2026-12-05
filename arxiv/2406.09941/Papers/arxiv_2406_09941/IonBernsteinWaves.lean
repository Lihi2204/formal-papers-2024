module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Schild, Mario Räth, Klaus Hallatschek,
   Katharina Kormann, "Convergence of Splitting Methods on Rotating Grids for the Magnetized
   Vlasov Equation", arXiv:2406.09941, https://arxiv.org/abs/2406.09941, DOI:
   https://doi.org/10.1137/24m1659327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2406_09941.Benchmarks
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Neutralized Ion Bernstein Waves and Gradient-Driven Vlasov PDE (`arXiv:2406.09941`)

Formalizes the Section 4.3 stable neutralized ion Bernstein wave (nIBW) Bessel-mode initial
distribution (`Real.besselJ`, `Real.besselI`) and the unstable density- and temperature-gradient
destabilized Vlasov PDE (`IsGradientDrivenVlasovOn`), proving exact equivalence with its
rotating-velocity-frame formulation (`isGradientDrivenVlasovOn_zAxis_iff`).

## Main declarations

- `perpSpeed`, `perpGyroAngle`, `exp_neg_sq_mul_besselI_pos`, `nibwModeWeight`, `nibwInitialDist`,
  `abs_nibwModeTerm_le`.
- `stdMaxwellian3D`, `gradientSourceVel`, `paperKappaN`, `paperKappaT`, `IsGradientDrivenVlasovOn`,
  `IsGradientDrivenRotatingVlasovOn`, `isGradientDrivenVlasovOn_zAxis_iff`,
  `isGradientDrivenVlasovOn_zAxis_stdMaxwellian3D_iff`,
  `isGradientDrivenVlasovOn_repairedConstBgPhysSol`.

## Source correspondence

- `Paper.tex` (`arXiv:2406.09941`): Section 4.3
  (`\label{subsec:NonlinearVlasovExamples}`, `\label{num:equ:gradient_parameter}`,
  lines 1185–1295).

-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2406_09941

private noncomputable def benchCoord (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i


private lemma hasDerivAt_comp3_bench {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H : E₁ × E₂ × ℝ → ℝ} {X : ℝ → E₁} {V : ℝ → E₂} {T : ℝ → ℝ} {dx : E₁} {dv : E₂} {dt s : ℝ}
    (hH : DifferentiableAt ℝ H (X s, V s, T s))
    (hX : HasDerivAt X dx s) (hV : HasDerivAt V dv s) (hT : HasDerivAt T dt s) :
    HasDerivAt (fun r ↦ H (X r, V r, T r))
      (fderiv ℝ (fun y ↦ H (y, V s, T s)) (X s) dx +
        fderiv ℝ (fun w ↦ H (X s, w, T s)) (V s) dv +
        dt * deriv (fun r ↦ H (X s, V s, r)) (T s)) s := by
  have hcomp := hH.hasFDerivAt.comp_hasDerivAt s (hX.prodMk (hV.prodMk hT))
  have hx_hd := hH.hasFDerivAt.comp (X s) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (X s) (V s, T s))
  have hvt := hH.hasFDerivAt.comp (V s, T s) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (X s) (V s, T s))
  have hv_hd := hvt.comp (V s) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (V s) (T s))
  have ht_hd := hvt.comp_hasDerivAt (T s)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (V s) (T s)).hasDerivAt
  have hx : fderiv ℝ (fun y ↦ H (y, V s, T s)) (X s) =
      fderiv ℝ H (X s, V s, T s) ∘SL ContinuousLinearMap.inl ℝ E₁ (E₂ × ℝ) := hx_hd.fderiv
  have hv : fderiv ℝ (fun w ↦ H (X s, w, T s)) (V s) =
      (fderiv ℝ H (X s, V s, T s) ∘SL ContinuousLinearMap.inr ℝ E₁ (E₂ × ℝ)).comp
        (ContinuousLinearMap.inl ℝ E₂ ℝ) := hv_hd.fderiv
  have ht : deriv (fun r ↦ H (X s, V s, r)) (T s) =
      (fderiv ℝ H (X s, V s, T s) ∘SL ContinuousLinearMap.inr ℝ E₁ (E₂ × ℝ)) (0, 1) := ht_hd.deriv
  refine hcomp.congr_deriv ?_
  have hsplit : (dx, dv, dt) =
      (dx, (0 : E₂), (0 : ℝ)) + ((0 : E₁), dv, (0 : ℝ)) + dt • ((0 : E₁), (0 : E₂), (1 : ℝ)) := by
    ext <;> simp
  rw [hx, hv, ht, hsplit, map_add, map_add, map_smul, smul_eq_mul]; rfl


/-! ### 3. Section 4.3: Neutralized Ion Bernstein Waves and Gradient-Driven Vlasov PDE -/

section IonBernsteinWaves

/-- Perpendicular velocity speed `v_⊥ = √(v_x² + v_y²)` relative to the `z`-aligned magnetic
field. -/
noncomputable def perpSpeed (v : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2)

theorem perpSpeed_def (v : EuclideanSpace ℝ (Fin 3)) :
    perpSpeed v = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := rfl

@[simp, grind =] theorem perpSpeed_zero : perpSpeed 0 = 0 := by simp [perpSpeed_def]

theorem perpSpeed_nonneg (v : EuclideanSpace ℝ (Fin 3)) : 0 ≤ perpSpeed v := Real.sqrt_nonneg _

@[simp, grind =] theorem sq_perpSpeed (v : EuclideanSpace ℝ (Fin 3)) :
    perpSpeed v ^ 2 = v 0 ^ 2 + v 1 ^ 2 := Real.sq_sqrt (by positivity)

/-- Decomposition `‖v‖² = v_⊥² + v_z²` of the squared 3D velocity norm (`line 1261`). -/
theorem norm_sq_eq_perpSpeed_sq_add_sq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = perpSpeed v ^ 2 + v 2 ^ 2 := by
  rw [sq_perpSpeed, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp

/-- Exact invariance of `perpSpeed` under axial cyclotron rotation `cyclotronRotEquiv`. -/
@[simp, grind =] theorem perpSpeed_cyclotronRotEquiv (ω t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    perpSpeed (cyclotronRotEquiv ω t v) = perpSpeed v := by
  have hsq : perpSpeed (cyclotronRotEquiv ω t v) ^ 2 = perpSpeed v ^ 2 := by
    rw [sq_perpSpeed, sq_perpSpeed, cyclotronRotEquiv_apply_zero, cyclotronRotEquiv_apply_one]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq (ω * t)
  exact (sq_eq_sq₀ (perpSpeed_nonneg _) (perpSpeed_nonneg _)).mp hsq

/-- Signed perpendicular gyro-angle `γ = ∠((0, 1), (v_x, v_y)) = arg(v_y - i v_x)` between the
$y$-axis wavevector direction and the perpendicular velocity (`line 1208`). -/
noncomputable def perpGyroAngle (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Complex.arg ((v 1 : ℂ) - (v 0 : ℂ) * Complex.I)

theorem perpGyroAngle_def (v : EuclideanSpace ℝ (Fin 3)) :
    perpGyroAngle v = Complex.arg ((v 1 : ℂ) - (v 0 : ℂ) * Complex.I) := rfl

private lemma norm_perpComplex_eq_perpSpeed (v : EuclideanSpace ℝ (Fin 3)) :
    ‖((v 1 : ℂ) - (v 0 : ℂ) * Complex.I)‖ = perpSpeed v := by
  have hz : ((v 1 : ℂ) - (v 0 : ℂ) * Complex.I) = ⟨v 1, -v 0⟩ := by apply Complex.ext <;> simp
  rw [hz, Complex.norm_def, Complex.normSq_mk, perpSpeed_def]; congr 1; ring

/-- Polar cosine projection `v_⊥ cos γ(v) = v_y` along the $y$-direction wavevector. -/
theorem perpSpeed_mul_cos_perpGyroAngle (v : EuclideanSpace ℝ (Fin 3)) :
    perpSpeed v * Real.cos (perpGyroAngle v) = v 1 := by
  rw [← norm_perpComplex_eq_perpSpeed, perpGyroAngle_def, Complex.norm_mul_cos_arg]; simp

/-- Polar sine projection `v_⊥ sin γ(v) = -v_x`, so `v_⊥ k_y sin γ(v) + k_y y = k_y (y - v_x)` is
the exact guiding-center $y$-phase. -/
theorem perpSpeed_mul_sin_perpGyroAngle (v : EuclideanSpace ℝ (Fin 3)) :
    perpSpeed v * Real.sin (perpGyroAngle v) = -v 0 := by
  rw [← norm_perpComplex_eq_perpSpeed, perpGyroAngle_def, Complex.norm_mul_sin_arg]; simp

/-- Strict positivity of the modified-Bessel denominator `exp(-k_y²) I_p(k_y²)` in the nIBW
initialization for every harmonic `p : ℕ` and nonzero wave number `ky ≠ 0`. -/
theorem exp_neg_sq_mul_besselI_pos (p : ℕ) {ky : ℝ} (hky : ky ≠ 0) :
    0 < Real.exp (-ky ^ 2) * Real.besselI (p : ℝ) (ky ^ 2) :=
  mul_pos (Real.exp_pos _)
    (Real.besselI_pos (by linarith [p.cast_nonneg (α := ℝ)]) (sq_pos_of_ne_zero hky))

/-- Regularized harmonic weight `min (1 / (exp(-k_y²) I_p(k_y²))) (0.01 * (p + 1)^{1/3})` in the
nIBW initialization (`line 1202`). -/
noncomputable def nibwModeWeight (ky : ℝ) (p : ℕ) : ℝ :=
  min (1 / (Real.exp (-ky ^ 2) * Real.besselI (p : ℝ) (ky ^ 2)))
    ((1 / 100 : ℝ) * ((p : ℝ) + 1) ^ (1 / 3 : ℝ))

theorem nibwModeWeight_def (ky : ℝ) (p : ℕ) :
    nibwModeWeight ky p =
      min (1 / (Real.exp (-ky ^ 2) * Real.besselI (p : ℝ) (ky ^ 2)))
        ((1 / 100 : ℝ) * ((p : ℝ) + 1) ^ (1 / 3 : ℝ)) := rfl

/-- Strict positivity of `nibwModeWeight ky p` for `p : ℕ` and nonzero wave number `ky ≠ 0`. -/
theorem nibwModeWeight_pos {ky : ℝ} (hky : ky ≠ 0) (p : ℕ) : 0 < nibwModeWeight ky p := by
  rw [nibwModeWeight_def, lt_min_iff]
  exact ⟨one_div_pos.mpr (exp_neg_sq_mul_besselI_pos p hky),
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)⟩

/-- Uniform upper bound `nibwModeWeight ky p ≤ 0.01 * (p + 1)^{1/3}`. -/
theorem nibwModeWeight_le_cap (ky : ℝ) (p : ℕ) :
    nibwModeWeight ky p ≤ (1 / 100 : ℝ) * ((p : ℝ) + 1) ^ (1 / 3 : ℝ) := min_le_right _ _

/-- Multi-harmonic Bessel-mode initial phase-space distribution exciting neutralized ion Bernstein
waves along the $y$-direction (`lines 1202–1204`). -/
noncomputable def nibwInitialDist (f₀Vel : EuclideanSpace ℝ (Fin 3) → ℝ)
    (α ky0 : ℝ) (mMax pMax : ℕ) (x v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  f₀Vel v * (1 + α * ∑ m ∈ Finset.Icc 1 mMax, ∑ p ∈ Finset.range (pMax + 1),
    let ky := (m : ℝ) * ky0
    Real.besselJ (p : ℝ) (ky * perpSpeed v) * nibwModeWeight ky p *
      Real.cos (perpSpeed v * ky * Real.sin (perpGyroAngle v) -
        (p : ℝ) * perpGyroAngle v + ky * x 1))

theorem nibwInitialDist_def (f₀Vel : EuclideanSpace ℝ (Fin 3) → ℝ)
    (α ky0 : ℝ) (mMax pMax : ℕ) (x v : EuclideanSpace ℝ (Fin 3)) :
    nibwInitialDist f₀Vel α ky0 mMax pMax x v =
      f₀Vel v * (1 + α * ∑ m ∈ Finset.Icc 1 mMax, ∑ p ∈ Finset.range (pMax + 1),
        let ky := (m : ℝ) * ky0
        Real.besselJ (p : ℝ) (ky * perpSpeed v) * nibwModeWeight ky p *
          Real.cos (perpSpeed v * ky * Real.sin (perpGyroAngle v) -
            (p : ℝ) * perpGyroAngle v + ky * x 1)) := rfl

@[simp, grind =] theorem nibwInitialDist_zero_amp (f₀Vel : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ky0 : ℝ) (mMax pMax : ℕ) (x v : EuclideanSpace ℝ (Fin 3)) :
    nibwInitialDist f₀Vel 0 ky0 mMax pMax x v = f₀Vel v := by simp [nibwInitialDist_def]

/-- Every Bessel-harmonic summand in `nibwInitialDist` is uniformly bounded in magnitude by
`0.01 * (p + 1)^{1/3}` for `ky ≠ 0`. -/
theorem abs_nibwModeTerm_le {ky : ℝ} (hky : ky ≠ 0) (p : ℕ) (x v : EuclideanSpace ℝ (Fin 3)) :
    |Real.besselJ (p : ℝ) (ky * perpSpeed v) * nibwModeWeight ky p *
        Real.cos (perpSpeed v * ky * Real.sin (perpGyroAngle v) -
          (p : ℝ) * perpGyroAngle v + ky * x 1)| ≤
      (1 / 100 : ℝ) * ((p : ℝ) + 1) ^ (1 / 3 : ℝ) := by
  have hw_nonneg : 0 ≤ nibwModeWeight ky p := (nibwModeWeight_pos hky p).le
  have hJ : |Real.besselJ (p : ℝ) (ky * perpSpeed v)| ≤ 1 := by
    simpa using Real.abs_besselJ_int_le_one (p : ℤ) (ky * perpSpeed v)
  rw [abs_mul, abs_mul, abs_of_nonneg hw_nonneg]
  calc |Real.besselJ (p : ℝ) (ky * perpSpeed v)| * nibwModeWeight ky p *
        |Real.cos (perpSpeed v * ky * Real.sin (perpGyroAngle v) -
          (p : ℝ) * perpGyroAngle v + ky * x 1)|
      ≤ 1 * ((1 / 100 : ℝ) * ((p : ℝ) + 1) ^ (1 / 3 : ℝ)) * 1 := by
        gcongr
        · exact nibwModeWeight_le_cap ky p
        · exact Real.abs_cos_le_one _
    _ = (1 / 100 : ℝ) * ((p : ℝ) + 1) ^ (1 / 3 : ℝ) := by ring

/-- Standard unit-mass, unit-temperature normalized 3D Maxwellian background distribution
`f_M(v) = (2π)^{-3/2} exp(-‖v‖² / 2)`. -/
noncomputable def stdMaxwellian3D (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖v‖ ^ 2 / 2)

theorem stdMaxwellian3D_def (v : EuclideanSpace ℝ (Fin 3)) :
    stdMaxwellian3D v = (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖v‖ ^ 2 / 2) := rfl

/-- Strict positivity of `stdMaxwellian3D` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem stdMaxwellian3D_pos (v : EuclideanSpace ℝ (Fin 3)) : 0 < stdMaxwellian3D v :=
  mul_pos (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _) (Real.exp_pos _)

/-- `C^n` smoothness of `stdMaxwellian3D`. -/
theorem contDiff_stdMaxwellian3D {n : WithTop ℕ∞} : ContDiff ℝ n stdMaxwellian3D :=
  contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_norm_sq ℝ).neg.div_const 2))

/-- Lebesgue integrability of `stdMaxwellian3D` over `EuclideanSpace ℝ (Fin 3)`. -/
theorem integrable_stdMaxwellian3D : Integrable stdMaxwellian3D := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have heq : stdMaxwellian3D = fun v : EuclideanSpace ℝ (Fin 3) ↦
      (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * (fun r : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * r ^ 2)) ‖v‖ := by
    ext v; rw [stdMaxwellian3D_def]; ring_nf
  rw [heq]; refine Integrable.const_mul ?_ _
  rw [integrable_fun_norm_addHaar volume (f := fun r : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * r ^ 2)), hfin]
  refine (integrableOn_rpow_mul_exp_neg_mul_sq
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (-1 : ℝ) < 2)).congr_fun
    (fun y hy ↦ ?_) measurableSet_Ioi
  rw [mem_Ioi] at hy
  simp only [smul_eq_mul, Real.rpow_two, show (3 : ℕ) - 1 = 2 by rfl]

/-- Exact rotational invariance `f_M(D_ω(t) v) = f_M(v)` of `stdMaxwellian3D`. -/
@[simp, grind =] theorem stdMaxwellian3D_cyclotronRotEquiv (ω t : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    stdMaxwellian3D (cyclotronRotEquiv ω t v) = stdMaxwellian3D v := by simp [stdMaxwellian3D_def]

/-- Diamagnetic density- and temperature-gradient drift velocity
`v*(v) = B₀ × (∇n / n) - ((3 - ‖v‖²) / 2) • (B₀ × (∇T / T))`. -/
noncomputable def gradientSourceVel (B₀ gradLogN gradLogT v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  euclidCross B₀ gradLogN - ((3 - ‖v‖ ^ 2) / 2) • euclidCross B₀ gradLogT

theorem gradientSourceVel_def (B₀ gradLogN gradLogT v : EuclideanSpace ℝ (Fin 3)) :
    gradientSourceVel B₀ gradLogN gradLogT v =
      euclidCross B₀ gradLogN - ((3 - ‖v‖ ^ 2) / 2) • euclidCross B₀ gradLogT := rfl

/-- Equivalence of `gradientSourceVel` with the perpendicular-parallel decomposition
`v_⊥² + v_z²` written in line 1261. -/
theorem gradientSourceVel_eq_perp_par (B₀ gradLogN gradLogT v : EuclideanSpace ℝ (Fin 3)) :
    gradientSourceVel B₀ gradLogN gradLogT v =
      euclidCross B₀ gradLogN -
        ((3 - (perpSpeed v ^ 2 + v 2 ^ 2)) / 2) • euclidCross B₀ gradLogT := by
  rw [gradientSourceVel_def, norm_sq_eq_perpSpeed_sq_add_sq]

/-- Normalized logarithmic density-gradient benchmark parameter `κ_n = 44 / 100`. -/
noncomputable def paperKappaN : ℝ := 44 / 100

/-- Normalized logarithmic temperature-gradient benchmark parameter `κ_T = 36 / 100`. -/
noncomputable def paperKappaT : ℝ := 36 / 100

theorem paperKappaN_def : paperKappaN = 44 / 100 := rfl
theorem paperKappaT_def : paperKappaT = 36 / 100 := rfl

/-- Orthogonality `⟪v*(v), B₀⟫ = 0` of `gradientSourceVel` to the background magnetic field `B₀`. -/
@[simp] theorem inner_gradientSourceVel_self (B₀ gradLogN gradLogT v : EuclideanSpace ℝ (Fin 3)) :
    ⟪gradientSourceVel B₀ gradLogN gradLogT v, B₀⟫_ℝ = 0 := by
  rw [gradientSourceVel_def, inner_sub_left, real_inner_smul_left,
    real_inner_comm B₀ (euclidCross B₀ gradLogN), real_inner_comm B₀ (euclidCross B₀ gradLogT),
    inner_self_euclidCross, inner_self_euclidCross]
  simp

/-- When `∇n / n`, `∇T / T`, and a vector `c • d` are all collinear with `d` (e.g. pointing along
`e_x`), `gradientSourceVel` is orthogonal to `c • d`. -/
theorem inner_gradientSourceVel_same_dir (B₀ d v : EuclideanSpace ℝ (Fin 3)) (κN κT c : ℝ) :
    ⟪gradientSourceVel B₀ (κN • d) (κT • d) v, c • d⟫_ℝ = 0 := by
  rw [gradientSourceVel_def, euclidCross_smul_right, euclidCross_smul_right, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm d (euclidCross B₀ d), inner_euclidCross_self]
  simp

/-- Explicit Cartesian evaluation of `gradientSourceVel` for axial `B₀ = (0, 0, ω)` and
$x$-directed gradients `(κ_n, 0, 0)` and `(κ_T, 0, 0)`: `v*` points purely along the $y$-axis. -/
theorem gradientSourceVel_zAxis_xGrad (ω κN κT : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    gradientSourceVel (zAxisVec ω) (euclidVec3 κN 0 0) (euclidVec3 κT 0 0) v =
      euclidVec3 0 (ω * (κN - ((3 - ‖v‖ ^ 2) / 2) * κT)) 0 := by
  rw [gradientSourceVel_def, ← euclidCross_anticomm (euclidVec3 κN 0 0),
    ← euclidCross_anticomm (euclidVec3 κT 0 0), euclidCross_zAxisVec, euclidCross_zAxisVec]
  ext i; fin_cases i
  · simp
  · simp; ring
  · simp

/-- Exact rotational invariance `v*(D_ω(t) v) = v*(v)` of `gradientSourceVel` under
`cyclotronRotEquiv`. -/
@[simp, grind =] theorem gradientSourceVel_cyclotronRotEquiv
    (B₀ gradLogN gradLogT : EuclideanSpace ℝ (Fin 3)) (ω t : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    gradientSourceVel B₀ gradLogN gradLogT (cyclotronRotEquiv ω t v) =
      gradientSourceVel B₀ gradLogN gradLogT v := by simp [gradientSourceVel_def]

/-- Inhomogeneous gradient-destabilized magnetized Vlasov equation (`line 1255`):
`∂_t f + v · ∇_x f + (-∇_x φ + v × B₀) · ∇_v f = (v*(v) · ∇_x φ) f_M(v)`,
guarded by spatial differentiability of `φ` and ambient joint differentiability of `f`. -/
def IsGradientDrivenVlasovOn (B₀ gradLogN gradLogT : EuclideanSpace ℝ (Fin 3))
    (fM : EuclideanSpace ℝ (Fin 3) → ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (I : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop :=
  ∀ x v, ∀ t ∈ I,
    DifferentiableAt ℝ (fun y ↦ φ y t) x ∧
    DifferentiableAt ℝ
      (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
        f xvt.1 xvt.2.1 xvt.2.2) (x, v, t) ∧
    deriv (f x v) t + fderiv ℝ (fun y ↦ f y v t) x v +
      fderiv ℝ (fun w ↦ f x w t) v (-gradient (fun y ↦ φ y t) x + euclidCross v B₀) =
        ⟪gradientSourceVel B₀ gradLogN gradLogT v, gradient (fun y ↦ φ y t) x⟫_ℝ * fM v

theorem isGradientDrivenVlasovOn_def (B₀ gradLogN gradLogT : EuclideanSpace ℝ (Fin 3))
    (fM : EuclideanSpace ℝ (Fin 3) → ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (I : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    IsGradientDrivenVlasovOn B₀ gradLogN gradLogT fM φ I f ↔
      ∀ x v, ∀ t ∈ I,
        DifferentiableAt ℝ (fun y ↦ φ y t) x ∧
        DifferentiableAt ℝ
          (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
            f xvt.1 xvt.2.1 xvt.2.2) (x, v, t) ∧
        deriv (f x v) t + fderiv ℝ (fun y ↦ f y v t) x v +
          fderiv ℝ (fun w ↦ f x w t) v (-gradient (fun y ↦ φ y t) x + euclidCross v B₀) =
            ⟪gradientSourceVel B₀ gradLogN gradLogT v, gradient (fun y ↦ φ y t) x⟫_ℝ * fM v :=
  Iff.rfl

/-- Rotating-velocity-frame counterpart of `IsGradientDrivenVlasovOn` at cyclotron frequency
`ω`, with the Lorentz gyration term eliminated and the inhomogeneous drift term evaluated at
`vTilde`. -/
def IsGradientDrivenRotatingVlasovOn (ω : ℝ) (gradLogN gradLogT : EuclideanSpace ℝ (Fin 3))
    (fM : EuclideanSpace ℝ (Fin 3) → ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (I : Set ℝ)
    (fRot : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop :=
  ∀ x vTilde, ∀ t ∈ I,
    DifferentiableAt ℝ (fun y ↦ φ y t) x ∧
    DifferentiableAt ℝ
      (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
        fRot xvt.1 xvt.2.1 xvt.2.2) (x, vTilde, t) ∧
    deriv (fRot x vTilde) t +
      fderiv ℝ (fun y ↦ fRot y vTilde t) x ((cyclotronRotEquiv ω t).symm vTilde) +
      fderiv ℝ (fun w ↦ fRot x w t) vTilde
        (cyclotronRotEquiv ω t (-gradient (fun y ↦ φ y t) x)) =
        ⟪gradientSourceVel (zAxisVec ω) gradLogN gradLogT vTilde,
          gradient (fun y ↦ φ y t) x⟫_ℝ * fM vTilde

theorem isGradientDrivenRotatingVlasovOn_def (ω : ℝ)
    (gradLogN gradLogT : EuclideanSpace ℝ (Fin 3))
    (fM : EuclideanSpace ℝ (Fin 3) → ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (I : Set ℝ)
    (fRot : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    IsGradientDrivenRotatingVlasovOn ω gradLogN gradLogT fM φ I fRot ↔
      ∀ x vTilde, ∀ t ∈ I,
        DifferentiableAt ℝ (fun y ↦ φ y t) x ∧
        DifferentiableAt ℝ
          (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
            fRot xvt.1 xvt.2.1 xvt.2.2) (x, vTilde, t) ∧
        deriv (fRot x vTilde) t +
          fderiv ℝ (fun y ↦ fRot y vTilde t) x ((cyclotronRotEquiv ω t).symm vTilde) +
          fderiv ℝ (fun w ↦ fRot x w t) vTilde
            (cyclotronRotEquiv ω t (-gradient (fun y ↦ φ y t) x)) =
            ⟪gradientSourceVel (zAxisVec ω) gradLogN gradLogT vTilde,
              gradient (fun y ↦ φ y t) x⟫_ℝ * fM vTilde :=
  Iff.rfl

private lemma differentiable_phaseFrameMap_bench (ω : ℝ) : Differentiable ℝ
    (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
      (xvt.1, cyclotronRotEquiv ω xvt.2.2 xvt.2.1, xvt.2.2)) :=
  differentiable_fst.prodMk ((((contDiff_cyclotronRotEquiv (n := 1) ω).comp
    ((contDiff_snd.comp contDiff_snd).prodMk
      (contDiff_fst.comp contDiff_snd))).differentiable one_ne_zero).prodMk
    (differentiable_snd.comp differentiable_snd))

private lemma gradientDriven_lhs_eq (ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (fRot : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hfRot : DifferentiableAt ℝ
      (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
        fRot xvt.1 xvt.2.1 xvt.2.2) (x, cyclotronRotEquiv ω t v, t)) :
    deriv (fromRotatingDist ω fRot x v) t +
        fderiv ℝ (fun y ↦ fromRotatingDist ω fRot y v t) x v +
        fderiv ℝ (fun w ↦ fromRotatingDist ω fRot x w t) v (E x t + euclidCross v (zAxisVec ω)) =
      deriv (fRot x (cyclotronRotEquiv ω t v)) t +
        fderiv ℝ (fun y ↦ fRot y (cyclotronRotEquiv ω t v) t) x
          ((cyclotronRotEquiv ω t).symm (cyclotronRotEquiv ω t v)) +
        fderiv ℝ (fun w ↦ fRot x w t) (cyclotronRotEquiv ω t v)
          (cyclotronRotEquiv ω t (E x t)) := by
  have htime_hd := hasDerivAt_comp3_bench
    (H := fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
      fRot xvt.1 xvt.2.1 xvt.2.2)
    (X := fun _ : ℝ ↦ x) (V := fun s ↦ cyclotronRotEquiv ω s v) (T := id)
    hfRot (hasDerivAt_const t x) (hasDerivAt_cyclotronRotEquiv ω t v) (hasDerivAt_id t)
  have htime : deriv (fromRotatingDist ω fRot x v) t =
      deriv (fRot x (cyclotronRotEquiv ω t v)) t -
        fderiv ℝ (fun w ↦ fRot x w t) (cyclotronRotEquiv ω t v)
          (cyclotronRotEquiv ω t (euclidCross v (zAxisVec ω))) := by
    change HasDerivAt (fromRotatingDist ω fRot x v)
      (fderiv ℝ (fun y ↦ fRot y (cyclotronRotEquiv ω t v) t) x 0 +
        fderiv ℝ (fun w ↦ fRot x w t) (cyclotronRotEquiv ω t v)
          (-cyclotronRotEquiv ω t (euclidCross v (zAxisVec ω))) +
        1 * deriv (fRot x (cyclotronRotEquiv ω t v)) t) t at htime_hd
    rw [htime_hd.deriv, map_zero, map_neg, one_mul]; ring
  have hx : fderiv ℝ (fun y ↦ fromRotatingDist ω fRot y v t) x v =
      fderiv ℝ (fun y ↦ fRot y (cyclotronRotEquiv ω t v) t) x
        ((cyclotronRotEquiv ω t).symm (cyclotronRotEquiv ω t v)) := by
    simp [fromRotatingDist_def]
  have hf_vel_diff : DifferentiableAt ℝ (fun u ↦ fRot x u t) (cyclotronRotEquiv ω t v) := by
    have hvt := hfRot.hasFDerivAt.comp (cyclotronRotEquiv ω t v, t)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (cyclotronRotEquiv ω t v, t))
    have hf_vel_hd := hvt.comp (cyclotronRotEquiv ω t v)
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (cyclotronRotEquiv ω t v) t)
    exact hf_vel_hd.differentiableAt
  have hvel_hd : HasFDerivAt (fun w ↦ fromRotatingDist ω fRot x w t)
      ((fderiv ℝ (fun u ↦ fRot x u t) (cyclotronRotEquiv ω t v)).comp
        (cyclotronRotEquiv ω t).toLinearIsometry.toContinuousLinearMap) v := by
    have heq : (fun w ↦ fromRotatingDist ω fRot x w t) =
        (fun u ↦ fRot x u t) ∘ ⇑(cyclotronRotEquiv ω t) :=
      funext fun w ↦ fromRotatingDist_def ω fRot x w t
    rw [heq]
    exact hf_vel_diff.hasFDerivAt.comp v
      (cyclotronRotEquiv ω t).toLinearIsometry.toContinuousLinearMap.hasFDerivAt
  have hvel : fderiv ℝ (fun w ↦ fromRotatingDist ω fRot x w t) v
        (E x t + euclidCross v (zAxisVec ω)) =
      fderiv ℝ (fun u ↦ fRot x u t) (cyclotronRotEquiv ω t v) (cyclotronRotEquiv ω t (E x t)) +
        fderiv ℝ (fun u ↦ fRot x u t) (cyclotronRotEquiv ω t v)
          (cyclotronRotEquiv ω t (euclidCross v (zAxisVec ω))) := by
    rw [hvel_hd.fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ (fun u ↦ fRot x u t) (cyclotronRotEquiv ω t v)
      (cyclotronRotEquiv ω t (E x t + euclidCross v (zAxisVec ω))) = _
    rw [map_add, map_add]
  rw [htime, hx, hvel]; ring

/-- For any rotationally invariant background distribution `fM`
(`∀ t v, fM (D_{B₀}(t) v) = fM v`), `f` satisfies `IsGradientDrivenVlasovOn (zAxisVec B₀)` if and
only if `toRotatingDist B₀ f` satisfies `IsGradientDrivenRotatingVlasovOn B₀`. -/
theorem isGradientDrivenVlasovOn_zAxis_iff (B₀ : ℝ)
    (gradLogN gradLogT : EuclideanSpace ℝ (Fin 3))
    {fM : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hfM : ∀ t v, fM (cyclotronRotEquiv B₀ t v) = fM v)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (I : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    IsGradientDrivenVlasovOn (zAxisVec B₀) gradLogN gradLogT fM φ I f ↔
      IsGradientDrivenRotatingVlasovOn B₀ gradLogN gradLogT fM φ I (toRotatingDist B₀ f) := by
  refine ⟨fun hf x vTilde t ht ↦ ?_, fun hfRot x v t ht ↦ ?_⟩
  · have hvT : cyclotronRotEquiv B₀ t ((cyclotronRotEquiv B₀ t).symm vTilde) = vTilde :=
      (cyclotronRotEquiv B₀ t).apply_symm_apply vTilde
    obtain ⟨hφ, hdiff, hpde⟩ := hf x ((cyclotronRotEquiv B₀ t).symm vTilde) t ht
    have hdiffRot : DifferentiableAt ℝ
        (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
          toRotatingDist B₀ f xvt.1 xvt.2.1 xvt.2.2) (x, vTilde, t) := by
      have hcomp : (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
          toRotatingDist B₀ f xvt.1 xvt.2.1 xvt.2.2) =
          (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
            f xvt.1 xvt.2.1 xvt.2.2) ∘
          (fun xvt ↦ (xvt.1, cyclotronRotEquiv (-B₀) xvt.2.2 xvt.2.1, xvt.2.2)) := by
        funext xvt; rw [Function.comp_apply, toRotatingDist_def, cyclotronRotEquiv_symm,
          cyclotronRotEquiv_neg_freq]
      have hpt : (x, cyclotronRotEquiv (-B₀) t vTilde, t) =
          (x, (cyclotronRotEquiv B₀ t).symm vTilde, t) := by
        rw [cyclotronRotEquiv_symm, cyclotronRotEquiv_neg_freq]
      rw [hcomp]
      exact (hpt ▸ hdiff).comp (x, vTilde, t)
        (differentiable_phaseFrameMap_bench (-B₀) (x, vTilde, t))
    refine ⟨hφ, hdiffRot, ?_⟩
    have hlhs := gradientDriven_lhs_eq B₀ (fun y s ↦ -gradient (fun z ↦ φ z s) y)
      (toRotatingDist B₀ f) x ((cyclotronRotEquiv B₀ t).symm vTilde) t
      (by simpa [hvT] using hdiffRot)
    rw [fromRotatingDist_toRotatingDist] at hlhs
    have hrhs : ⟪gradientSourceVel (zAxisVec B₀) gradLogN gradLogT
        ((cyclotronRotEquiv B₀ t).symm vTilde), gradient (fun y ↦ φ y t) x⟫_ℝ *
        fM ((cyclotronRotEquiv B₀ t).symm vTilde) =
        ⟪gradientSourceVel (zAxisVec B₀) gradLogN gradLogT vTilde,
          gradient (fun y ↦ φ y t) x⟫_ℝ * fM vTilde := by
      conv_rhs => rw [← hvT]
      rw [gradientSourceVel_cyclotronRotEquiv, hfM]
    simpa only [hvT] using hlhs.symm.trans (hpde.trans hrhs)
  · obtain ⟨hφ, hdiffRot, hpdeRot⟩ := hfRot x (cyclotronRotEquiv B₀ t v) t ht
    have hdiff : DifferentiableAt ℝ
        (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
          f xvt.1 xvt.2.1 xvt.2.2) (x, v, t) := by
      have hcomp : (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
          f xvt.1 xvt.2.1 xvt.2.2) =
          (fun xvt : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
            toRotatingDist B₀ f xvt.1 xvt.2.1 xvt.2.2) ∘
          (fun xvt ↦ (xvt.1, cyclotronRotEquiv B₀ xvt.2.2 xvt.2.1, xvt.2.2)) := by
        funext xvt; rw [Function.comp_apply, toRotatingDist_def,
          LinearIsometryEquiv.symm_apply_apply]
      rw [hcomp]
      exact hdiffRot.comp (x, v, t) (differentiable_phaseFrameMap_bench B₀ (x, v, t))
    refine ⟨hφ, hdiff, ?_⟩
    have hlhs := gradientDriven_lhs_eq B₀ (fun y s ↦ -gradient (fun z ↦ φ z s) y)
      (toRotatingDist B₀ f) x v t hdiffRot
    rw [fromRotatingDist_toRotatingDist] at hlhs
    have hrhs : ⟪gradientSourceVel (zAxisVec B₀) gradLogN gradLogT (cyclotronRotEquiv B₀ t v),
        gradient (fun y ↦ φ y t) x⟫_ℝ * fM (cyclotronRotEquiv B₀ t v) =
        ⟪gradientSourceVel (zAxisVec B₀) gradLogN gradLogT v,
          gradient (fun y ↦ φ y t) x⟫_ℝ * fM v := by
      rw [gradientSourceVel_cyclotronRotEquiv, hfM t v]
    exact hlhs.trans (hpdeRot.trans hrhs)

/-- Specialization of `isGradientDrivenVlasovOn_zAxis_iff` to the canonical 3D Maxwellian
background `stdMaxwellian3D`. -/
theorem isGradientDrivenVlasovOn_zAxis_stdMaxwellian3D_iff (B₀ : ℝ)
    (gradLogN gradLogT : EuclideanSpace ℝ (Fin 3))
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (I : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    IsGradientDrivenVlasovOn (zAxisVec B₀) gradLogN gradLogT stdMaxwellian3D φ I f ↔
      IsGradientDrivenRotatingVlasovOn B₀ gradLogN gradLogT stdMaxwellian3D φ I
        (toRotatingDist B₀ f) :=
  isGradientDrivenVlasovOn_zAxis_iff B₀ gradLogN gradLogT
    (fun t v ↦ stdMaxwellian3D_cyclotronRotEquiv B₀ t v) φ I f

/-- Non-stationary phase-space benchmark witness for `IsGradientDrivenVlasovOn`: under $x$-aligned
density and temperature gradients `(κ_n, 0, 0)` and `(κ_T, 0, 0)` and linear electrostatic potential
`φ(x, t) = -Ex * x₀`, `repairedConstBgPhysSol` solves `IsGradientDrivenVlasovOn` globally on
`Set.univ`. -/
theorem isGradientDrivenVlasovOn_repairedConstBgPhysSol {ω : ℝ} (hω : ω ≠ 0)
    (κN κT Ex : ℝ) (fM : EuclideanSpace ℝ (Fin 3) → ℝ)
    {f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf₀ : Differentiable ℝ (Function.uncurry f₀)) :
    IsGradientDrivenVlasovOn (zAxisVec ω) (euclidVec3 κN 0 0) (euclidVec3 κT 0 0) fM
      (fun x _ ↦ -Ex * x 0) univ (repairedConstBgPhysSol ω (euclidVec3 Ex 0 0) f₀) := by
  have hmag := isMagnetizedVlasovOn_repairedConstBgPhysSol hω (euclidVec3 Ex 0 0) hf₀
  rw [isMagnetizedVlasovOn_iff, isSpeciesVlasovOn_def] at hmag
  intro x v t ht
  obtain ⟨hdiff, hpde⟩ := hmag x v t ht
  have hφ_hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ -Ex * y 0)
      ((-Ex) • benchCoord 0) x :=
    ((benchCoord 0).hasFDerivAt.const_mul (-Ex)).congr_fderiv (by ext u; simp)
  have hgrad : gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ -Ex * y 0) x =
      euclidVec3 (-Ex) 0 0 := by
    apply ext_inner_right ℝ; intro u
    rw [inner_gradient_left, hφ_hd.fderiv, PiLp.inner_apply, Fin.sum_univ_three]
    simp [benchCoord, mul_comm]
  refine ⟨hφ_hd.differentiableAt, hdiff, ?_⟩
  have hneg_grad : -gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ -Ex * y 0) x =
      euclidVec3 Ex 0 0 := by rw [hgrad, ← euclidVec3_neg, neg_neg, neg_zero]
  have hrhs : ⟪gradientSourceVel (zAxisVec ω) (euclidVec3 κN 0 0) (euclidVec3 κT 0 0) v,
      gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ -Ex * y 0) x⟫_ℝ * fM v = 0 := by
    rw [hgrad, gradientSourceVel_zAxis_xGrad, inner_euclidVec3]; ring
  rw [hneg_grad, hrhs]
  simpa only [one_smul] using hpde

end IonBernsteinWaves

end Papers.arxiv_2406_09941
