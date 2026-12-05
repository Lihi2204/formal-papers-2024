module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huda Mahdi, Jan Sieber, Krasimira
   Tsaneva-Atanasova, "Alpha-Delta Transitions in Cortical Rhythms as grazing bifurcations",
   arXiv:2411.16449, https://arxiv.org/abs/2411.16449. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PiecewiseGluing
public import PaperLib.Analysis.ODE.DampedOscillator
public import Papers.arxiv_2411_16449.PiecewiseSmoothGeometry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Piecewise-Exponential Alpha Periodic Orbits and Grazing Bifurcation

This module formalizes Section 3.4 (Part 2) of Mahdi, Sieber, and Tsaneva-Atanasova
(`arXiv:2411.16449`), constructing the piecewise-exponential alpha-type periodic orbits in the
singular limit `\epsilon = 0`, establishing their four-equation crossing characterization
(Eq. (20)), and proving quadratic tangency and global minimality at the grazing boundary (Eq. (21)).
The periodic-orbit and grazing theorems are stated conditionally on `IsAlphaPeriodicOrbit` and
`IsGrazingAlphaOrbit` (i.e., given a solution of the transcendental crossing system
`AlphaCrossingSystem`), rather than constructively exhibiting crossing-system inhabitants,
matching the numerical root-finding approach of the source paper.

## Main declarations

* `Papers.arxiv_2411_16449.expMb`,
  `Papers.arxiv_2411_16449.yAdv`,
  `Papers.arxiv_2411_16449.yAdv_fst_eq_dampedModeMotion`: critically damped fundamental matrix
  `\e^{M_b t}`, affine initial-value propagator (Eq. (19)), semigroup/cocycle laws,
  and identification with `TauCeti.dampedModeMotion b b`.
* `Papers.arxiv_2411_16449.invOneSubExpMb`,
  `Papers.arxiv_2411_16449.det_one_sub_expMb`,
  `Papers.arxiv_2411_16449.yPer`,
  `Papers.arxiv_2411_16449.yAdv_period_switch_iff_yPer`: closed-form inverse
  `[I_2 - \e^{M_b T}]^{-1}` with `\det(I_2 - \e^{M_b T}) = (1 - \e^{-b T})^2 > 0` and exact
  periodic boundary operator `Y_{\mathrm{per}}(T, \delta_t; b)`.
* `Papers.arxiv_2411_16449.AlphaSwitchTimes`,
  `Papers.arxiv_2411_16449.AlphaCrossingSystem`,
  `Papers.arxiv_2411_16449.alphaY1`,
  `Papers.arxiv_2411_16449.alphaY2`,
  `Papers.arxiv_2411_16449.IsAlphaPeriodicOrbit`,
* `Papers.arxiv_2411_16449.alphaPeriodicOrbit_solves_reducedFeedbackODE`,
  `Papers.arxiv_2411_16449.alphaPeriodicOrbit_solves_sixDim_singularODE`: four-equation
  algebraic crossing system (Eq. (20)), global `T`-periodic `C¹` trajectory
  gluing via `PaperLib.Analysis.ODE.PiecewiseGluing`, and conditional verification of both
  Eqs. (16)–(17) and the six-dimensional singular ODE off switching hyperplanes under
  `IsAlphaPeriodicOrbit`.
* `Papers.arxiv_2411_16449.AlphaGrazingData`,
  `Papers.arxiv_2411_16449.IsGrazingAlphaOrbit`,
  `Papers.arxiv_2411_16449.alphaGrazing_quadratic_tangency`,
  `Papers.arxiv_2411_16449.isGrazingAlphaOrbit_global_min`: grazing minimum system
  (Eq. (21)), membership in `D_3'`, strictly positive curvature
  `\ddot y_1(t_{1,\min}) = 2/G - y_{0,3} > 0`, and global minimum on `ℝ` conditional on
  `IsGrazingAlphaOrbit`.

## Source correspondence

* `main.tex`, Section 3.4 ("Periodic orbits in the small-ε limit"):
  - Switching times (Eq. (18)): `AlphaSwitchTimes`, `AlphaSwitchTimes.IsOrdered`.
  - Affine second-order propagator (Eq. (19)): `expMb`, `yAdv`, `hasDerivAt_yAdv_fst`,
    `hasDerivAt_yAdv_snd`, `yAdv_fst_eq_dampedModeMotion`.
  - Periodic boundary operator `Y_{\mathrm{per}}`: `invOneSubExpMb`, `yPer`,
    `yAdv_period_switch_iff_yPer`.
  - Four-equation crossing system (Eq. (20)) and global periodic orbit:
    `AlphaCrossingSystem`, `alphaY1`, `alphaY2`, `alphaPeriodicOrbit_solves_reducedFeedbackODE`,
    `alphaPeriodicOrbit_solves_sixDim_singularODE`.
  - Grazing condition (Eq. (21)) and quadratic tangency on `D_3`:
    `AlphaGrazingData`, `IsGrazingAlphaOrbit`, `alphaGrazing_quadratic_tangency`,
    `isGrazingAlphaOrbit_global_min`.
-/

@[expose] public section

open Filter Matrix Set Topology

namespace Papers.arxiv_2411_16449

/-! ### 1. Critically Damped Propagator `Y_adv` and Bridge to `TauCeti.dampedModeMotion` -/

/-- Critically damped fundamental matrix `\exp(M_b t)` on `ℝ²` for
`\ddot y = -2 b \dot y - b^2 y`. -/
noncomputable def expMb (b t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.exp (-b * t) • !![1 + b * t, t; -(b ^ 2 * t), 1 - b * t]

theorem expMb_def (b t : ℝ) :
    expMb b t = Real.exp (-b * t) • !![1 + b * t, t; -(b ^ 2 * t), 1 - b * t] := rfl

@[simp]
theorem expMb_zero (b : ℝ) : expMb b 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [expMb_def]

/-- Exact one-parameter semigroup law `\exp(M_b (s + t)) = \exp(M_b s) \exp(M_b t)`. -/
theorem expMb_add (b s t : ℝ) : expMb b (s + t) = expMb b s * expMb b t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [expMb_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    rw [show -b * (s + t) = -b * s + -b * t by ring, Real.exp_add] <;>
    ring

/-- Affine initial-value propagator `Y_adv(t; b, c, z₀)` for
`\ddot y = b^2 c - 2 b \dot y - b^2 y`. -/
noncomputable def yAdv (t b c : ℝ) (z0 : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (expMb b t).mulVec z0 + ((1 - expMb b t).mulVec ![c, 0])

theorem yAdv_def (t b c : ℝ) (z0 : Fin 2 → ℝ) :
    yAdv t b c z0 = (expMb b t).mulVec z0 + ((1 - expMb b t).mulVec ![c, 0]) := rfl

/-- Shifted homogeneous representation of `yAdv` around the steady state `(c, 0)`. -/
theorem yAdv_eq_shifted (t b c : ℝ) (z0 : Fin 2 → ℝ) :
    yAdv t b c z0 = ![c, 0] + (expMb b t).mulVec ![z0 0 - c, z0 1] := by
  ext i
  fin_cases i <;>
    simp [yAdv_def, expMb_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

@[simp]
theorem yAdv_zero (b c : ℝ) (z0 : Fin 2 → ℝ) : yAdv 0 b c z0 = z0 := by
  rw [yAdv_eq_shifted, expMb_zero, Matrix.one_mulVec]
  ext i
  fin_cases i <;> simp

/-- Cocycle (flow) composition law `Y_adv(s + t; b, c, z₀) = Y_adv(s; b, c, Y_adv(t; b, c, z₀))`. -/
theorem yAdv_add (s t b c : ℝ) (z0 : Fin 2 → ℝ) :
    yAdv (s + t) b c z0 = yAdv s b c (yAdv t b c z0) := by
  rw [yAdv_eq_shifted (s + t), yAdv_eq_shifted s, yAdv_eq_shifted t]
  have hsub : ![c + (expMb b t).mulVec ![z0 0 - c, z0 1] 0 - c,
      0 + (expMb b t).mulVec ![z0 0 - c, z0 1] 1] =
      (expMb b t).mulVec ![z0 0 - c, z0 1] := by
    ext i
    fin_cases i <;> simp
  simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hsub,
    Matrix.mulVec_mulVec, expMb_add]

/-- Bridge to `PaperLib.Analysis.SpringSystem.DampedOscillator`: the position component of
`yAdv t b c z₀` is `c + TauCeti.dampedModeMotion b b (z₀ 0 - c) (z₀ 1) t`. -/
theorem yAdv_fst_eq_dampedModeMotion (t b c : ℝ) (z0 : Fin 2 → ℝ) :
    yAdv t b c z0 0 = c + PaperLib.ODE.dampedModeMotion b b (z0 0 - c) (z0 1) t := by
  rw [PaperLib.ODE.dampedModeMotion_critical rfl]
  simp only [yAdv_eq_shifted, expMb_def, Pi.add_apply, Matrix.cons_val_zero, Matrix.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_one]
  ring

/-- Time derivative of the position component of `yAdv` equals its velocity component. -/
theorem hasDerivAt_yAdv_fst (b c : ℝ) (z0 : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ yAdv s b c z0 0) (yAdv t b c z0 1) t := by
  have hfn : (fun s ↦ yAdv s b c z0 0) = fun s ↦
      c + Real.exp (-b * s) * ((1 + b * s) * (z0 0 - c) + s * z0 1) := by
    ext s
    simp only [yAdv_eq_shifted, expMb_def, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_one]
    ring
  rw [hfn]
  have hexp : HasDerivAt (fun s ↦ Real.exp (-b * s)) (-b * Real.exp (-b * t)) t :=
    (((hasDerivAt_id' t).const_mul (-b)).exp).congr_deriv (by ring)
  have hlin : HasDerivAt (fun s ↦ (1 + b * s) * (z0 0 - c) + s * z0 1)
      (b * (z0 0 - c) + z0 1) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + b * s) b t := by
      simpa using ((hasDerivAt_id' t).const_mul b).const_add 1
    exact ((h1.mul_const (z0 0 - c)).add ((hasDerivAt_id' t).mul_const (z0 1))).congr_deriv
      (by ring)
  refine ((hexp.mul hlin).const_add c).congr_deriv ?_
  simp only [yAdv_eq_shifted, expMb_def, Pi.add_apply, Matrix.cons_val_one, Matrix.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero]
  ring

/-- Time derivative of the velocity component of `yAdv` solves
`\ddot y = b^2 c - 2 b \dot y - b^2 y`. -/
theorem hasDerivAt_yAdv_snd (b c : ℝ) (z0 : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ yAdv s b c z0 1)
      (b ^ 2 * c - 2 * b * yAdv t b c z0 1 - b ^ 2 * yAdv t b c z0 0) t := by
  have hfn : (fun s ↦ yAdv s b c z0 1) = fun s ↦
      Real.exp (-b * s) * (-(b ^ 2 * s) * (z0 0 - c) + (1 - b * s) * z0 1) := by
    ext s
    simp only [yAdv_eq_shifted, expMb_def, Pi.add_apply, Matrix.cons_val_one, Matrix.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero]
    ring
  rw [hfn]
  have hexp : HasDerivAt (fun s ↦ Real.exp (-b * s)) (-b * Real.exp (-b * t)) t :=
    (((hasDerivAt_id' t).const_mul (-b)).exp).congr_deriv (by ring)
  have hlin : HasDerivAt (fun s ↦ -(b ^ 2 * s) * (z0 0 - c) + (1 - b * s) * z0 1)
      (-b ^ 2 * (z0 0 - c) - b * z0 1) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(b ^ 2 * s)) (-b ^ 2) t := by
      have h1' : HasDerivAt (fun s : ℝ ↦ (-b ^ 2) * s) (-b ^ 2) t := by
        simpa using (hasDerivAt_id' t).const_mul (-b ^ 2)
      convert h1' using 1
      ext s
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - b * s) (-b) t := by
      simpa using ((hasDerivAt_id' t).const_mul b).const_sub 1
    exact ((h1.mul_const (z0 0 - c)).add (h2.mul_const (z0 1))).congr_deriv (by ring)
  refine (hexp.mul hlin).congr_deriv ?_
  simp only [yAdv_eq_shifted, expMb_def, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
  ring

/-- Global `C¹` regularity of any affine propagator orbit `t ↦ yAdv t b c z₀ 0`. -/
theorem contDiff_one_yAdv_fst (b c : ℝ) (z0 : Fin 2 → ℝ) :
    ContDiff ℝ 1 (fun s ↦ yAdv s b c z0 0) := by
  refine contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hasDerivAt_yAdv_fst b c z0 t).differentiableAt, ?_⟩
  have hderiv : deriv (fun s ↦ yAdv s b c z0 0) = fun t ↦ yAdv t b c z0 1 :=
    funext fun t ↦ (hasDerivAt_yAdv_fst b c z0 t).deriv
  rw [hderiv]
  exact continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_yAdv_snd b c z0 t).continuousAt

/-! ### 2. Explicit Inverse `[I₂ - \exp(M_b T)]⁻¹` and Periodic Operator `Y_per` -/

/-- Closed-form inverse `[I₂ - \exp(M_b T)]⁻¹` on `ℝ²` for `b > 0` and `T > 0`. -/
noncomputable def invOneSubExpMb (b T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let e := Real.exp (-b * T)
  ((1 - e) ^ 2)⁻¹ •
    !![1 - (1 - b * T) * e, T * e;
       -(b ^ 2 * T * e), 1 - (1 + b * T) * e]

theorem invOneSubExpMb_def (b T : ℝ) :
    invOneSubExpMb b T =
      let e := Real.exp (-b * T)
      ((1 - e) ^ 2)⁻¹ •
        !![1 - (1 - b * T) * e, T * e;
           -(b ^ 2 * T * e), 1 - (1 + b * T) * e] := rfl

/-- Exact determinant formula `\det(I₂ - \exp(M_b T)) = (1 - \exp(-b T))²`. -/
theorem det_one_sub_expMb (b T : ℝ) :
    (1 - expMb b T).det = (1 - Real.exp (-b * T)) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply, expMb_def, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  ring

/-- Left inverse identity `invOneSubExpMb b T * (1 - expMb b T) = 1` for `b > 0` and `T > 0`. -/
theorem invOneSubExpMb_mul_left {b T : ℝ} (hb : 0 < b) (hT : 0 < T) :
    invOneSubExpMb b T * (1 - expMb b T) = 1 := by
  have hne : 1 - Real.exp (-b * T) ≠ 0 := by
    have hlt : Real.exp (-b * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hden : (1 - Real.exp (-b * T)) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [invOneSubExpMb_def, expMb_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, ite_true, ite_false]
  · calc _ = ((1 - Real.exp (-b * T)) ^ 2) * ((1 - Real.exp (-b * T)) ^ 2)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hden
  · ring
  · ring
  · calc _ = ((1 - Real.exp (-b * T)) ^ 2) * ((1 - Real.exp (-b * T)) ^ 2)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hden

/-- Right inverse identity `(1 - expMb b T) * invOneSubExpMb b T = 1` for `b > 0` and `T > 0`. -/
theorem invOneSubExpMb_mul_right {b T : ℝ} (hb : 0 < b) (hT : 0 < T) :
    (1 - expMb b T) * invOneSubExpMb b T = 1 := by
  have hne : 1 - Real.exp (-b * T) ≠ 0 := by
    have hlt : Real.exp (-b * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hden : (1 - Real.exp (-b * T)) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [invOneSubExpMb_def, expMb_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, ite_true, ite_false]
  · calc _ = ((1 - Real.exp (-b * T)) ^ 2) * ((1 - Real.exp (-b * T)) ^ 2)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hden
  · ring
  · ring
  · calc _ = ((1 - Real.exp (-b * T)) ^ 2) * ((1 - Real.exp (-b * T)) ^ 2)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hden

/-- Identification `(1 - expMb b T)⁻¹ = invOneSubExpMb b T` for `b > 0` and `T > 0`. -/
theorem one_sub_expMb_inv_eq {b T : ℝ} (hb : 0 < b) (hT : 0 < T) :
    (1 - expMb b T)⁻¹ = invOneSubExpMb b T :=
  Matrix.inv_eq_left_inv (invOneSubExpMb_mul_left hb hT)

/-- Normalized periodic boundary operator
`Y_per(T, δ_t; b) = [I₂ - \e^{M_b T}]⁻¹ [I₂ - \e^{M_b(T - δ_t)}] e₁`. -/
noncomputable def yPer (T dt b : ℝ) : Fin 2 → ℝ :=
  (invOneSubExpMb b T).mulVec ((1 - expMb b (T - dt)).mulVec ![1, 0])

theorem yPer_def (T dt b : ℝ) :
    yPer T dt b = (invOneSubExpMb b T).mulVec ((1 - expMb b (T - dt)).mulVec ![1, 0]) := rfl

/-- **Periodic boundary characterization**: for `b > 0` and `T > 0`, evolving `z₀` by `dt` under
input `0` and then by `T - dt` under input `A` returns to `z₀` iff `z₀ = A • Y_per(T, dt; b)`. -/
theorem yAdv_period_switch_iff_yPer {b T dt : ℝ} (hb : 0 < b) (hT : 0 < T)
    (A : ℝ) (z0 : Fin 2 → ℝ) :
    yAdv (T - dt) b A (yAdv dt b 0 z0) = z0 ↔ z0 = A • yPer T dt b := by
  have hL : invOneSubExpMb b T * (1 - expMb b T) = 1 := invOneSubExpMb_mul_left hb hT
  have hR : (1 - expMb b T) * invOneSubExpMb b T = 1 := invOneSubExpMb_mul_right hb hT
  have hlhs : yAdv (T - dt) b A (yAdv dt b 0 z0) =
      (expMb b T).mulVec z0 + A • ((1 - expMb b (T - dt)).mulVec ![1, 0]) := by
    have h0 : ![(0 : ℝ), 0] = 0 := by
      ext i
      fin_cases i <;> rfl
    have h1 : yAdv dt b 0 z0 = (expMb b dt).mulVec z0 := by
      simp [yAdv_def, h0]
    rw [h1, yAdv_def, Matrix.mulVec_mulVec, ← expMb_add]
    have hadd : T - dt + dt = T := by ring
    have hA : ![A, (0 : ℝ)] = A • ![(1 : ℝ), 0] := by
      ext i
      fin_cases i <;> simp
    rw [hadd, hA, Matrix.mulVec_smul]
  have heq_iff : (expMb b T).mulVec z0 + A • ((1 - expMb b (T - dt)).mulVec ![1, 0]) = z0 ↔
      (1 - expMb b T).mulVec z0 = A • ((1 - expMb b (T - dt)).mulVec ![1, 0]) := by
    have hsub : (1 - expMb b T).mulVec z0 = z0 - (expMb b T).mulVec z0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [hsub]
    conv_rhs => rw [eq_comm, eq_sub_iff_add_eq']
  rw [hlhs, heq_iff, yPer_def]
  constructor
  · intro h
    have hmul := congrArg (invOneSubExpMb b T).mulVec h
    rwa [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec, Matrix.mulVec_smul] at hmul
  · intro h
    rw [h, ← Matrix.mulVec_smul, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]

/-- Backward half-branch identity for `A • Y_per(T, dt; b)` on `[dt, T]`. -/
theorem yAdv_neg_period_sub_eq {b T dt A : ℝ} (hb : 0 < b) (hT : 0 < T) (t : ℝ) :
    yAdv (t - T) b A (A • yPer T dt b) =
      yAdv (t - dt) b A (yAdv dt b 0 (A • yPer T dt b)) := by
  have hper : yAdv (T - dt) b A (yAdv dt b 0 (A • yPer T dt b)) = A • yPer T dt b :=
    (yAdv_period_switch_iff_yPer hb hT A (A • yPer T dt b)).mpr rfl
  conv_lhs => rw [← hper]
  rw [← yAdv_add]
  have htime : t - T + (T - dt) = t - dt := by ring
  rw [htime]

/-! ### 3. Switching Times, Crossing System `\eqref{pworbit:crossing}`, and `C¹` Gluing -/

/-- Switching instants `0 = t_{s₁,off} < t_{s₂,off} < t_{s₁,on} < t_{s₂,on} < T`
(`\eqref{def:t_switch}`). -/
@[ext]
structure AlphaSwitchTimes where
  /-- Time `t_{s₂,off}` where `y₁` crosses `y_{0,2}` downward (`u₂ : 1 → 0`). -/
  tS2Off : ℝ
  /-- Time `t_{s₁,on}` where `y₂` crosses `2α₂/G - y_{0,1}` downward (`u₁ : 0 → 1`). -/
  tS1On : ℝ
  /-- Time `t_{s₂,on}` where `y₁` crosses `y_{0,2}` upward (`u₂ : 0 → 1`). -/
  tS2On : ℝ
  /-- Fundamental oscillation period `T`. -/
  period : ℝ

/-- Strict chronological ordering `\eqref{def:t_switch}` of switching instants in `[0, T]`. -/
def AlphaSwitchTimes.IsOrdered (τ : AlphaSwitchTimes) : Prop :=
  0 < τ.tS2Off ∧ τ.tS2Off < τ.tS1On ∧ τ.tS1On < τ.tS2On ∧ τ.tS2On < τ.period

/-- Periodic initial state `(y₁(0), ẏ₁(0)) = (2/G) Y_per(T, t_{s₁,on}; 1)`. -/
noncomputable def alphaInitY1 (Q : NondimParams) (τ : AlphaSwitchTimes) : Fin 2 → ℝ :=
  (2 / Q.G) • yPer τ.period τ.tS1On 1

/-- Periodic initial state
`(y₂(t_{s₂,off}), ẏ₂(t_{s₂,off})) = (2α₄/b*) Y_per(T, t_{s₂,on} - t_{s₂,off}; b*)`. -/
noncomputable def alphaInitY2 (Q : NondimParams) (τ : AlphaSwitchTimes) : Fin 2 → ℝ :=
  (2 * Q.alpha4 / Q.bStar) • yPer τ.period (τ.tS2On - τ.tS2Off) Q.bStar

/-- Four-equation algebraic crossing system `\eqref{pworbit:crossing}` determining
`(t_{s₂,off}, t_{s₁,on}, t_{s₂,on}, T)`. -/
def AlphaCrossingSystem (Q : NondimParams) (τ : AlphaSwitchTimes) : Prop :=
  yAdv τ.tS2Off 1 0 (alphaInitY1 Q τ) 0 = Q.y02 ∧
  yAdv (τ.tS2On - τ.period) 1 (2 / Q.G) (alphaInitY1 Q τ) 0 = Q.y02 ∧
  yAdv (τ.tS1On - τ.tS2Off) Q.bStar 0 (alphaInitY2 Q τ) 0 = 2 * Q.alpha2 / Q.G - Q.y01 ∧
  yAdv (-τ.tS2Off) Q.bStar (2 * Q.alpha4 / Q.bStar) (alphaInitY2 Q τ) 0 =
    2 * Q.alpha2 / Q.G - Q.y01

/-- Fundamental-cell `[0, T]` piecewise-exponential wave glued from two `yAdv` branches at `dt`. -/
noncomputable def periodicTwoPieceCell (T dt b A : ℝ) : ℝ → ℝ :=
  ODE.glueTwoPiece dt
    (fun s ↦ yAdv s b 0 (A • yPer T dt b) 0)
    (fun s ↦ yAdv (s - T) b A (A • yPer T dt b) 0)

/-- Global `T`-periodic `C¹` wave obtained by periodic extension of
`periodicTwoPieceCell T dt b A`. -/
noncomputable def periodicTwoPiece (T dt b A : ℝ) : ℝ → ℝ :=
  ODE.periodicExtendIco T (periodicTwoPieceCell T dt b A)

/-- Global `T`-periodic pyramidal firing activity `y₁(t)` for an alpha-type oscillation. -/
noncomputable def alphaY1 (Q : NondimParams) (τ : AlphaSwitchTimes) (t : ℝ) : ℝ :=
  periodicTwoPiece τ.period τ.tS1On 1 (2 / Q.G) t

/-- Global `T`-periodic inhibitory firing activity `y₂(t)` for an alpha-type oscillation. -/
noncomputable def alphaY2 (Q : NondimParams) (τ : AlphaSwitchTimes) (t : ℝ) : ℝ :=
  periodicTwoPiece τ.period (τ.tS2On - τ.tS2Off) Q.bStar (2 * Q.alpha4 / Q.bStar)
    (t - τ.tS2Off)

private theorem periodicTwoPiece_glue_eq {T dt b A : ℝ} (hb : 0 < b) (hT : 0 < T) :
    yAdv dt b 0 (A • yPer T dt b) = yAdv (dt - T) b A (A • yPer T dt b) := by
  have h1 : yAdv (dt - T) b A (A • yPer T dt b) =
      yAdv 0 b A (yAdv dt b 0 (A • yPer T dt b)) := by
    simpa only [sub_self] using
      yAdv_neg_period_sub_eq (b := b) (T := T) (dt := dt) (A := A) hb hT dt
  rw [h1, yAdv_zero]

private theorem periodicTwoPieceCell_match_endpoints {T dt b A : ℝ} (hb : 0 < b) (hT : 0 < T)
    (h0 : 0 ≤ dt) (hdt : dt ≤ T) :
    periodicTwoPieceCell T dt b A 0 = periodicTwoPieceCell T dt b A T := by
  have hglue := congrFun (periodicTwoPiece_glue_eq (T := T) (dt := dt) (b := b) (A := A) hb hT) 0
  rw [periodicTwoPieceCell, ODE.glueTwoPiece_of_le hglue h0, ODE.glueTwoPiece_of_ge hdt]
  simp only [sub_self, yAdv_zero]

/-- `periodicTwoPiece T dt b A` is globally `C¹` on `ℝ` and strictly `T`-periodic for `b, T > 0`
and `0 ≤ dt ≤ T`. -/
theorem periodicTwoPiece_contDiff_and_periodic {T dt b A : ℝ} (hb : 0 < b) (hT : 0 < T)
    (h0 : 0 ≤ dt) (hdt : dt ≤ T) :
    ContDiff ℝ 1 (periodicTwoPiece T dt b A) ∧
      Function.Periodic (periodicTwoPiece T dt b A) T := by
  let z0 : Fin 2 → ℝ := A • yPer T dt b
  let uL : ℝ → ℝ := fun s ↦ yAdv s b 0 z0 0
  let uR : ℝ → ℝ := fun s ↦ yAdv (s - T) b A z0 0
  have huL : ContDiff ℝ 1 uL := contDiff_one_yAdv_fst b 0 z0
  have huR : ContDiff ℝ 1 uR :=
    (contDiff_one_yAdv_fst b A z0).comp (contDiff_id.sub contDiff_const)
  have hglue := periodicTwoPiece_glue_eq (T := T) (dt := dt) (b := b) (A := A) hb hT
  have hval_dt : uL dt = uR dt := congrFun hglue 0
  have hduL : ∀ s, deriv uL s = yAdv s b 0 z0 1 :=
    fun s ↦ (hasDerivAt_yAdv_fst b 0 z0 s).deriv
  have hduR : ∀ s, deriv uR s = yAdv (s - T) b A z0 1 := fun s ↦ by
    have hcomp := (hasDerivAt_yAdv_fst b A z0 (s - T)).comp s ((hasDerivAt_id' s).sub_const T)
    simpa [uR, Function.comp_def] using hcomp.deriv
  have hder_dt : deriv uL dt = deriv uR dt := by
    rw [hduL dt, hduR dt]
    exact congrFun hglue 1
  have hcell_c1 : ContDiff ℝ 1 (periodicTwoPieceCell T dt b A) :=
    ODE.contDiff_one_glueTwoPiece huL huR hval_dt hder_dt
  have hval_0 : periodicTwoPieceCell T dt b A 0 = periodicTwoPieceCell T dt b A T :=
    periodicTwoPieceCell_match_endpoints hb hT h0 hdt
  have hder_0 : deriv (periodicTwoPieceCell T dt b A) 0 =
      deriv (periodicTwoPieceCell T dt b A) T := by
    rw [periodicTwoPieceCell, ODE.deriv_glueTwoPiece huL huR hval_dt hder_dt,
      ODE.glueTwoPiece_of_le hder_dt h0, ODE.glueTwoPiece_of_ge hdt,
      hduL 0, hduR T, sub_self, yAdv_zero, yAdv_zero]
  have hder_within : derivWithin (periodicTwoPieceCell T dt b A) (Ici 0) 0 =
      derivWithin (periodicTwoPieceCell T dt b A) (Iic T) T := by
    rw [((hcell_c1.differentiable one_ne_zero 0).hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffWithinAt_Ici 0)),
        ((hcell_c1.differentiable one_ne_zero T).hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffWithinAt_Iic T)),
        hder_0]
  exact ⟨ODE.contDiff_one_periodicExtendIco hT hcell_c1.contDiffOn hval_0 hder_within,
    ODE.periodic_periodicExtendIco hT _⟩

/-- Evaluation of `periodicTwoPiece T dt b A` on `[0, dt]` (for `0 ≤ dt ≤ T`). -/
theorem periodicTwoPiece_eq_left {T dt b A s : ℝ} (hb : 0 < b) (hT : 0 < T)
    (h0 : 0 ≤ dt) (hdt : dt ≤ T) (hs : s ∈ Icc 0 dt) :
    periodicTwoPiece T dt b A s = yAdv s b 0 (A • yPer T dt b) 0 := by
  have hglue := congrFun (periodicTwoPiece_glue_eq (T := T) (dt := dt) (b := b) (A := A) hb hT) 0
  have hmatch := periodicTwoPieceCell_match_endpoints (T := T) (dt := dt) (b := b) (A := A)
    hb hT h0 hdt
  rw [periodicTwoPiece, ODE.periodicExtendIco_eq_of_mem_Icc hT hmatch ⟨hs.1, hs.2.trans hdt⟩]
  exact ODE.glueTwoPiece_of_le hglue hs.2

/-- Evaluation of `periodicTwoPiece T dt b A` on `[dt, T]` (for `0 ≤ dt ≤ T`). -/
theorem periodicTwoPiece_eq_right {T dt b A s : ℝ} (hb : 0 < b) (hT : 0 < T)
    (h0 : 0 ≤ dt) (hdt : dt ≤ T) (hs : s ∈ Icc dt T) :
    periodicTwoPiece T dt b A s = yAdv (s - T) b A (A • yPer T dt b) 0 := by
  have hmatch := periodicTwoPieceCell_match_endpoints (T := T) (dt := dt) (b := b) (A := A)
    hb hT h0 hdt
  rw [periodicTwoPiece, ODE.periodicExtendIco_eq_of_mem_Icc hT hmatch ⟨h0.trans hs.1, hs.2⟩]
  exact ODE.glueTwoPiece_of_ge hs.1 _ _

/-- Evaluation of `periodicTwoPiece T dt b A` on `[dt - T, 0]` (for `0 ≤ dt ≤ T`). -/
theorem periodicTwoPiece_eq_neg_cell {T dt b A s : ℝ} (hb : 0 < b) (hT : 0 < T)
    (h0 : 0 ≤ dt) (hdt : dt ≤ T) (hs : s ∈ Icc (dt - T) 0) :
    periodicTwoPiece T dt b A s = yAdv s b A (A • yPer T dt b) 0 := by
  have hper := (periodicTwoPiece_contDiff_and_periodic (T := T) (dt := dt) (b := b) (A := A)
    hb hT h0 hdt).2 s
  rw [← hper, periodicTwoPiece_eq_right hb hT h0 hdt ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  have hadd : s + T - T = s := by ring
  rw [hadd]

/-- Global `C¹` regularity and strict `T`-periodicity of `alphaY1 Q τ` and `alphaY2 Q τ`. -/
theorem alphaY1_alphaY2_contDiff_and_periodic {Q : NondimParams} (hQ : Q.IsValid)
    {τ : AlphaSwitchTimes} (hτ : τ.IsOrdered) :
    ContDiff ℝ 1 (alphaY1 Q τ) ∧ Function.Periodic (alphaY1 Q τ) τ.period ∧
    ContDiff ℝ 1 (alphaY2 Q τ) ∧ Function.Periodic (alphaY2 Q τ) τ.period := by
  have hb := hQ.bStar_pos
  have hT : 0 < τ.period := by linarith [hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2]
  have h1 := periodicTwoPiece_contDiff_and_periodic (T := τ.period) (dt := τ.tS1On)
    (b := 1) (A := 2 / Q.G) zero_lt_one hT (by linarith [hτ.1, hτ.2.1])
    (by linarith [hτ.2.2.1, hτ.2.2.2])
  have h2 := periodicTwoPiece_contDiff_and_periodic (T := τ.period) (dt := τ.tS2On - τ.tS2Off)
    (b := Q.bStar) (A := 2 * Q.alpha4 / Q.bStar) hb hT (by linarith [hτ.2.1, hτ.2.2.1])
    (by linarith [hτ.1, hτ.2.2.2])
  refine ⟨h1.1, h1.2, h2.1.comp (contDiff_id.sub contDiff_const), fun t ↦ ?_⟩
  simp only [alphaY2, show t + τ.period - τ.tS2Off = (t - τ.tS2Off) + τ.period by ring]
  exact h2.2 (t - τ.tS2Off)

/-- Exact second-order ODE satisfied by `periodicTwoPiece T dt b A` on `(0, dt)` (`u = 0`) and
on `(dt - T, 0)` (`u = A`). -/
theorem hasDerivAt_deriv_periodicTwoPiece {T dt b A : ℝ} (hb : 0 < b) (hT : 0 < T)
    (h0 : 0 < dt) (hdt : dt < T) :
    (∀ s ∈ Ioo 0 dt,
      HasDerivAt (deriv (periodicTwoPiece T dt b A))
        (-2 * b * deriv (periodicTwoPiece T dt b A) s - b ^ 2 * periodicTwoPiece T dt b A s) s) ∧
    (∀ s ∈ Ioo (dt - T) 0,
      HasDerivAt (deriv (periodicTwoPiece T dt b A))
        (b ^ 2 * A - 2 * b * deriv (periodicTwoPiece T dt b A) s -
          b ^ 2 * periodicTwoPiece T dt b A s) s) := by
  let z0 : Fin 2 → ℝ := A • yPer T dt b
  have hevL : ∀ s ∈ Ioo 0 dt,
      periodicTwoPiece T dt b A =ᶠ[𝓝 s] fun r ↦ yAdv r b 0 z0 0 := fun s hs ↦
    Eventually.mono (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦
      periodicTwoPiece_eq_left hb hT h0.le hdt.le ⟨hr.1.le, hr.2.le⟩
  have hevR : ∀ s ∈ Ioo (dt - T) 0,
      periodicTwoPiece T dt b A =ᶠ[𝓝 s] fun r ↦ yAdv r b A z0 0 := fun s hs ↦
    Eventually.mono (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦
      periodicTwoPiece_eq_neg_cell hb hT h0.le hdt.le ⟨hr.1.le, hr.2.le⟩
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hEq := hevL s hs
    have hd : deriv (periodicTwoPiece T dt b A) =ᶠ[𝓝 s] fun r ↦ yAdv r b 0 z0 1 :=
      hEq.deriv.trans (Eventually.of_forall fun r ↦ (hasDerivAt_yAdv_fst b 0 z0 r).deriv)
    have hdd := (hasDerivAt_yAdv_snd b 0 z0 s).congr_of_eventuallyEq hd
    rw [hEq.eq_of_nhds, hd.eq_of_nhds]
    convert hdd using 1
    ring
  · have hEq := hevR s hs
    have hd : deriv (periodicTwoPiece T dt b A) =ᶠ[𝓝 s] fun r ↦ yAdv r b A z0 1 :=
      hEq.deriv.trans (Eventually.of_forall fun r ↦ (hasDerivAt_yAdv_fst b A z0 r).deriv)
    have hdd := (hasDerivAt_yAdv_snd b A z0 s).congr_of_eventuallyEq hd
    rw [hEq.eq_of_nhds, hd.eq_of_nhds]
    convert hdd using 1

/-- Full alpha-type piecewise-linear periodic orbit predicate combining chronological switching
`\eqref{def:t_switch}`, the four-equation crossing system `\eqref{pworbit:crossing}`, threshold
separation on all four open segments, and uniform excitatory activity `y₁(t) > y_{0,3}`. -/
def IsAlphaPeriodicOrbit (Q : NondimParams) (τ : AlphaSwitchTimes) : Prop :=
  τ.IsOrdered ∧
  AlphaCrossingSystem Q τ ∧
  (∀ t ∈ Ioo 0 τ.tS1On, 2 * Q.alpha2 / Q.G - Q.y01 < alphaY2 Q τ t) ∧
  (∀ t ∈ Ioo (τ.tS1On - τ.period) 0, alphaY2 Q τ t < 2 * Q.alpha2 / Q.G - Q.y01) ∧
  (∀ t ∈ Ioo τ.tS2Off τ.tS2On, alphaY1 Q τ t < Q.y02) ∧
  (∀ t ∈ Ioo (τ.tS2On - τ.period) τ.tS2Off, Q.y02 < alphaY1 Q τ t) ∧
  (∀ t, Q.y03 < alphaY1 Q τ t)

/-- **Four-dimensional reduced ODE theorem for alpha periodic orbits**: if `Q.IsValid` and
`IsAlphaPeriodicOrbit Q τ`, then `(alphaY1 Q τ, alphaY2 Q τ)` is globally `C¹`, `T`-periodic,
hits all four threshold crossings, and solves `\eqref{y1dot}`–`\eqref{y2dot}` on all open
inter-switching intervals. -/
theorem alphaPeriodicOrbit_solves_reducedFeedbackODE {Q : NondimParams} (hQ : Q.IsValid)
    {τ : AlphaSwitchTimes} (horb : IsAlphaPeriodicOrbit Q τ) :
    let y1 := alphaY1 Q τ
    let y2 := alphaY2 Q τ
    ContDiff ℝ 1 y1 ∧ Function.Periodic y1 τ.period ∧
    ContDiff ℝ 1 y2 ∧ Function.Periodic y2 τ.period ∧
    y1 τ.tS2Off = Q.y02 ∧ y1 τ.tS2On = Q.y02 ∧
    y2 τ.tS1On = 2 * Q.alpha2 / Q.G - Q.y01 ∧ y2 0 = 2 * Q.alpha2 / Q.G - Q.y01 ∧
    (∀ t ∈ Ioo (τ.tS1On - τ.period) τ.tS1On, t ≠ 0 →
      let u1 : ℝ := if y2 t < 2 * Q.alpha2 / Q.G - Q.y01 then 1 else 0
      HasDerivAt (deriv y1) ((2 / Q.G) * u1 - 2 * deriv y1 t - y1 t) t) ∧
    (∀ t ∈ Ioo (τ.tS2On - τ.period) τ.tS2On, t ≠ τ.tS2Off →
      let u2 : ℝ := if y1 t < Q.y02 then 0 else 1
      HasDerivAt (deriv y2)
        (2 * Q.bStar * Q.alpha4 * u2 - 2 * Q.bStar * deriv y2 t - Q.bStar ^ 2 * y2 t) t) := by
  intro y1 y2
  rcases horb with ⟨hτ, hcross, hy2_gt, hy2_lt, hy1_lt, hy1_gt, _⟩
  have hb := hQ.bStar_pos
  have hT : 0 < τ.period := by linarith [hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2]
  have hdt1_0 : 0 ≤ τ.tS1On := by linarith [hτ.1, hτ.2.1]
  have hdt1_T : τ.tS1On ≤ τ.period := by linarith [hτ.2.2.1, hτ.2.2.2]
  have hdt2_0 : 0 ≤ τ.tS2On - τ.tS2Off := by linarith [hτ.2.1, hτ.2.2.1]
  have hdt2_T : τ.tS2On - τ.tS2Off ≤ τ.period := by linarith [hτ.1, hτ.2.2.2]
  have hc1 := alphaY1_alphaY2_contDiff_and_periodic hQ hτ
  have hy1_s2off : y1 τ.tS2Off = Q.y02 := by
    have heq := periodicTwoPiece_eq_left (T := τ.period) (dt := τ.tS1On) (b := 1)
      (A := 2 / Q.G) zero_lt_one hT hdt1_0 hdt1_T ⟨hτ.1.le, hτ.2.1.le⟩
    exact heq.trans hcross.1
  have hy1_s2on : y1 τ.tS2On = Q.y02 := by
    have heq := periodicTwoPiece_eq_right (T := τ.period) (dt := τ.tS1On) (b := 1)
      (A := 2 / Q.G) zero_lt_one hT hdt1_0 hdt1_T ⟨hτ.2.2.1.le, hτ.2.2.2.le⟩
    exact heq.trans hcross.2.1
  have hy2_s1on : y2 τ.tS1On = 2 * Q.alpha2 / Q.G - Q.y01 := by
    have heq := periodicTwoPiece_eq_left (T := τ.period) (dt := τ.tS2On - τ.tS2Off)
      (b := Q.bStar) (A := 2 * Q.alpha4 / Q.bStar) (s := τ.tS1On - τ.tS2Off) hb hT hdt2_0 hdt2_T
      ⟨by linarith [hτ.2.1], by linarith [hτ.2.2.1]⟩
    exact heq.trans hcross.2.2.1
  have hy2_zero : y2 0 = 2 * Q.alpha2 / Q.G - Q.y01 := by
    have heq := periodicTwoPiece_eq_neg_cell (T := τ.period) (dt := τ.tS2On - τ.tS2Off)
      (b := Q.bStar) (A := 2 * Q.alpha4 / Q.bStar) (s := -τ.tS2Off) hb hT hdt2_0 hdt2_T
      ⟨by linarith [hτ.2.2.1, hτ.2.2.2], by linarith [hτ.1]⟩
    simpa [y2, alphaY2] using heq.trans hcross.2.2.2
  refine ⟨hc1.1, hc1.2.1, hc1.2.2.1, hc1.2.2.2, hy1_s2off, hy1_s2on, hy2_s1on, hy2_zero, ?_, ?_⟩
  · intro t ht hne
    have hy1_eq : alphaY1 Q τ = periodicTwoPiece τ.period τ.tS1On 1 (2 / Q.G) := by ext s; rfl
    have hode1 := hasDerivAt_deriv_periodicTwoPiece (T := τ.period) (dt := τ.tS1On) (b := 1)
      (A := 2 / Q.G) zero_lt_one hT (by linarith [hτ.1, hτ.2.1])
      (by linarith [hτ.2.2.1, hτ.2.2.2])
    rcases lt_or_gt_of_ne hne with hlt0 | hgt0
    · have hmem : t ∈ Ioo (τ.tS1On - τ.period) 0 := ⟨ht.1, hlt0⟩
      have hu1 : (if y2 t < 2 * Q.alpha2 / Q.G - Q.y01 then (1 : ℝ) else 0) = 1 :=
        ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hy2_lt t hmem))
      dsimp only
      rw [hu1]
      refine (hode1.2 t hmem).congr_deriv ?_
      dsimp only [y1]
      rw [hy1_eq]
      ring
    · have hmem : t ∈ Ioo 0 τ.tS1On := ⟨hgt0, ht.2⟩
      have hu1 : (if y2 t < 2 * Q.alpha2 / Q.G - Q.y01 then (1 : ℝ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun hlt ↦ False.elim (lt_asymm hlt (hy2_gt t hmem))
      dsimp only
      rw [hu1]
      refine (hode1.1 t hmem).congr_deriv ?_
      dsimp only [y1]
      rw [hy1_eq]
      ring
  · intro t ht hne
    have hode2 := hasDerivAt_deriv_periodicTwoPiece (T := τ.period) (dt := τ.tS2On - τ.tS2Off)
      (b := Q.bStar) (A := 2 * Q.alpha4 / Q.bStar) hb hT (by linarith [hτ.2.1, hτ.2.2.1])
      (by linarith [hτ.1, hτ.2.2.2])
    have hc_base : ContDiff ℝ 1 (periodicTwoPiece τ.period (τ.tS2On - τ.tS2Off) Q.bStar
        (2 * Q.alpha4 / Q.bStar)) :=
      (periodicTwoPiece_contDiff_and_periodic (T := τ.period) (dt := τ.tS2On - τ.tS2Off)
        (b := Q.bStar) (A := 2 * Q.alpha4 / Q.bStar) hb hT hdt2_0 hdt2_T).1
    have hd_shift : deriv y2 = fun s ↦
        deriv (periodicTwoPiece τ.period (τ.tS2On - τ.tS2Off) Q.bStar
          (2 * Q.alpha4 / Q.bStar)) (s - τ.tS2Off) := by
      ext s
      have hcomp := ((hc_base.differentiable one_ne_zero (s - τ.tS2Off)).hasDerivAt.comp s
        ((hasDerivAt_id' s).sub_const τ.tS2Off))
      exact hcomp.deriv.trans (mul_one _)
    rcases lt_or_gt_of_ne hne with hltoff | hgtoff
    · have hmem : t ∈ Ioo (τ.tS2On - τ.period) τ.tS2Off := ⟨ht.1, hltoff⟩
      have hu2 : (if y1 t < Q.y02 then (0 : ℝ) else 1) = 1 :=
        ite_eq_right_iff.mpr fun hlt ↦ False.elim (lt_asymm hlt (hy1_gt t hmem))
      dsimp only
      rw [hu2, hd_shift]
      have hsub_mem : t - τ.tS2Off ∈ Ioo ((τ.tS2On - τ.tS2Off) - τ.period) 0 :=
        ⟨by linarith [ht.1], by linarith⟩
      have hcomp := (hode2.2 (t - τ.tS2Off) hsub_mem).comp t
        ((hasDerivAt_id' t).sub_const τ.tS2Off)
      refine hcomp.congr_deriv ?_
      dsimp only [y2, alphaY2]
      field_simp [hb.ne']
    · have hmem : t ∈ Ioo τ.tS2Off τ.tS2On := ⟨hgtoff, ht.2⟩
      have hu2 : (if y1 t < Q.y02 then (0 : ℝ) else 1) = 0 :=
        ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hy1_lt t hmem))
      dsimp only
      rw [hu2, hd_shift]
      have hsub_mem : t - τ.tS2Off ∈ Ioo 0 (τ.tS2On - τ.tS2Off) :=
        ⟨by linarith, by linarith [ht.2]⟩
      have hcomp := (hode2.1 (t - τ.tS2Off) hsub_mem).comp t
        ((hasDerivAt_id' t).sub_const τ.tS2Off)
      refine hcomp.congr_deriv ?_
      dsimp only [y2, alphaY2]
      ring

private lemma hasDerivAt_fin6 {f : ℝ → Fin 6 → ℝ} {v : Fin 6 → ℝ} {t : ℝ} :
    HasDerivAt f v t ↔ ∀ i, HasDerivAt (fun s ↦ f s i) (v i) t := by
  have hpi : ContinuousLinearMap.toSpanSingleton ℝ v =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (v i) := by
    ext x
    simp
  rw [hasDerivAt_iff_hasFDerivAt, hpi, hasFDerivAt_pi]
  refine forall_congr' fun i ↦ ?_
  rw [hasDerivAt_iff_hasFDerivAt]

/-- **Six-dimensional singular-limit ODE lift for alpha periodic orbits**: along any orbit
`IsAlphaPeriodicOrbit Q τ`, the lifted trajectory
`x(t) = (y₁(t), y₂(t), 2α₂/G, ẏ₁(t), ẏ₂(t), 0)` is continuous, `T`-periodic, avoids all three
discontinuity surfaces `D₁ ∪ D₂ ∪ D₃` on every open subinterval between switching events, and
solves the full six-dimensional singular-limit ODE `ẋ(t) = singularPhaseField Q (x(t))`. -/
theorem alphaPeriodicOrbit_solves_sixDim_singularODE {Q : NondimParams} (hQ : Q.IsValid)
    {τ : AlphaSwitchTimes} (horb : IsAlphaPeriodicOrbit Q τ) :
    let y1 := alphaY1 Q τ
    let y2 := alphaY2 Q τ
    let x : ℝ → Fin 6 → ℝ := fun t ↦ ![y1 t, y2 t, y3Eq Q, deriv y1 t, deriv y2 t, 0]
    Function.Periodic x τ.period ∧
    ∀ t ∈ Ioo 0 τ.period, t ≠ τ.tS2Off → t ≠ τ.tS1On → t ≠ τ.tS2On →
      x t ∉ discontPlane1 Q ∧ x t ∉ discontPlane2 Q ∧ x t ∉ discontPlane3 Q ∧
      HasDerivAt x (singularPhaseField Q (x t)) t := by
  intro y1 y2 x
  rcases horb with ⟨hτ, hcross, hy2_gt, hy2_lt, hy1_lt, hy1_gt, hy3_gt⟩
  have hred := alphaPeriodicOrbit_solves_reducedFeedbackODE hQ
    ⟨hτ, hcross, hy2_gt, hy2_lt, hy1_lt, hy1_gt, hy3_gt⟩
  rcases hred with ⟨hc1, hper1, hc2, hper2, _, _, _, _, hode1, hode2⟩
  have hper_deriv : ∀ {f : ℝ → ℝ} {P : ℝ}, ContDiff ℝ 1 f → Function.Periodic f P →
      ∀ s, deriv f (s + P) = deriv f s := by
    intro f P hf hper s
    have hcomp : HasDerivAt f (deriv f (s + P) * 1) s := by
      simpa [Function.comp_def, hper _] using
        ((hf.differentiable one_ne_zero (s + P)).hasDerivAt.comp s ((hasDerivAt_id' s).add_const P))
    exact (mul_one _).symm.trans (hcomp.unique (hf.differentiable one_ne_zero s).hasDerivAt)
  refine ⟨fun t ↦ ?_, fun t ht hne_off1 hne_on1 hne_on2 ↦ ?_⟩
  · ext i
    fin_cases i
    · exact hper1 t
    · exact hper2 t
    · rfl
    · exact hper_deriv hc1 hper1 t
    · exact hper_deriv hc2 hper2 t
    · rfl
  · have hy2_neq : y2 t ≠ 2 * Q.alpha2 / Q.G - Q.y01 := by
      rcases lt_or_gt_of_ne hne_on1 with hlt | hgt
      · exact (hy2_gt t ⟨ht.1, hlt⟩).ne'
      · have hsub : t - τ.period ∈ Ioo (τ.tS1On - τ.period) 0 := ⟨by linarith, by linarith [ht.2]⟩
        have hlt2 := hy2_lt (t - τ.period) hsub
        have hp : alphaY2 Q τ (t - τ.period) = y2 t := by
          simpa [sub_add_cancel] using (hper2 (t - τ.period)).symm
        rw [hp] at hlt2
        exact hlt2.ne
    have hy1_neq2 : y1 t ≠ Q.y02 := by
      rcases lt_or_gt_of_ne hne_off1 with hlt | hgt
      · exact (hy1_gt t ⟨by linarith [ht.1, hτ.2.2.2], hlt⟩).ne'
      · rcases lt_or_gt_of_ne hne_on2 with hlt2 | hgt2
        · exact (hy1_lt t ⟨hgt, hlt2⟩).ne
        · have hsub : t - τ.period ∈ Ioo (τ.tS2On - τ.period) τ.tS2Off :=
            ⟨by linarith, by linarith [ht.2, hτ.1]⟩
          have hgt1 := hy1_gt (t - τ.period) hsub
          have hp : alphaY1 Q τ (t - τ.period) = y1 t := by
            simpa [sub_add_cancel] using (hper1 (t - τ.period)).symm
          rw [hp] at hgt1
          exact hgt1.ne'
    have hy1_neq3 : y1 t ≠ Q.y03 := (hy3_gt t).ne'
    have hx0 : x t 0 = y1 t := rfl
    have hx1 : x t 1 = y2 t := rfl
    have hx2 : x t 2 = 2 * Q.alpha2 / Q.G := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_discontPlane1_iff, hx2, hx1]
      intro h
      apply hy2_neq
      linarith
    · rw [mem_discontPlane2_iff]
      exact hy1_neq2
    · rw [mem_discontPlane3_iff]
      exact hy1_neq3
    · have hu1 : heaviside (x t 2 - x t 1 - Q.y01) =
          if y2 t < 2 * Q.alpha2 / Q.G - Q.y01 then 1 else 0 := by
        rw [hx2, hx1]
        rcases lt_or_gt_of_ne hy2_neq with hlt | hgt
        · rw [heaviside_of_pos (by linarith),
            ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hlt)]
        · rw [heaviside_of_nonpos (by linarith),
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le)]
      have hu2 : heaviside (x t 0 - Q.y02) = if y1 t < Q.y02 then 0 else 1 := by
        rw [hx0]
        rcases lt_or_gt_of_ne hy1_neq2 with hlt | hgt
        · rw [heaviside_of_nonpos (by linarith),
            ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hlt)]
        · rw [heaviside_of_pos (by linarith),
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le)]
      have hu3 : heaviside (x t 0 - Q.y03) = 1 := by
        rw [hx0]
        exact heaviside_of_pos (sub_pos.mpr (hy3_gt t))
      have hs_eq : singularPhaseField Q (x t) =
          branchPhaseField Q
            (if y2 t < 2 * Q.alpha2 / Q.G - Q.y01 then 1 else 0)
            (if y1 t < Q.y02 then 0 else 1) 1 (x t) := by
        rw [singularPhaseField_def, hu1, hu2, hu3]
      have hlift : x t = reducedLift Q ![y1 t, y2 t, deriv y1 t, deriv y2 t] := by
        ext i
        fin_cases i <;> rfl
      rw [hs_eq, hlift, branchPhaseField_reducedLift, hasDerivAt_fin6]
      have hdd1 : HasDerivAt (deriv y1)
          ((2 / Q.G) * (if y2 t < 2 * Q.alpha2 / Q.G - Q.y01 then 1 else 0) -
            2 * deriv y1 t - y1 t) t := by
        rcases lt_or_gt_of_ne hne_on1 with hlt | hgt
        · exact hode1 t ⟨by linarith [ht.1, hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2], hlt⟩ ht.1.ne'
        · have hsub : t - τ.period ∈ Ioo (τ.tS1On - τ.period) τ.tS1On :=
            ⟨by linarith, by linarith [ht.2, hτ.1, hτ.2.1]⟩
          have hne0 : t - τ.period ≠ 0 := by linarith [ht.2]
          have h := hode1 (t - τ.period) hsub hne0
          have hp2 : alphaY2 Q τ (t - τ.period) = y2 t := by
            simpa [sub_add_cancel] using (hper2 (t - τ.period)).symm
          have hp1 : alphaY1 Q τ (t - τ.period) = y1 t := by
            simpa [sub_add_cancel] using (hper1 (t - τ.period)).symm
          have hdp1 : deriv (alphaY1 Q τ) (t - τ.period) = deriv y1 t := by
            simpa [sub_add_cancel] using (hper_deriv hc1 hper1 (t - τ.period)).symm
          have hcomp := h.comp t ((hasDerivAt_id' t).sub_const τ.period)
          have hfn : (deriv (alphaY1 Q τ) ∘ fun s ↦ s - τ.period) = deriv y1 := funext fun s ↦ by
            simpa [Function.comp_def, sub_add_cancel] using
              (hper_deriv hc1 hper1 (s - τ.period)).symm
          change HasDerivAt (deriv (alphaY1 Q τ) ∘ fun s ↦ s - τ.period) _ t at hcomp
          rw [hfn, mul_one, hp2, hp1, hdp1] at hcomp
          exact hcomp
      have hdd2 : HasDerivAt (deriv y2)
          (2 * Q.bStar * Q.alpha4 * (if y1 t < Q.y02 then 0 else 1) -
            2 * Q.bStar * deriv y2 t - Q.bStar ^ 2 * y2 t) t := by
        rcases lt_or_gt_of_ne hne_on2 with hlt | hgt
        · exact hode2 t ⟨by linarith [ht.1, hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2], hlt⟩ hne_off1
        · have hsub : t - τ.period ∈ Ioo (τ.tS2On - τ.period) τ.tS2On :=
            ⟨by linarith, by linarith [ht.2, hτ.1, hτ.2.1, hτ.2.2.1]⟩
          have hne_off : t - τ.period ≠ τ.tS2Off := by linarith [ht.2, hτ.1]
          have h := hode2 (t - τ.period) hsub hne_off
          have hp2 : alphaY2 Q τ (t - τ.period) = y2 t := by
            simpa [sub_add_cancel] using (hper2 (t - τ.period)).symm
          have hp1 : alphaY1 Q τ (t - τ.period) = y1 t := by
            simpa [sub_add_cancel] using (hper1 (t - τ.period)).symm
          have hdp2 : deriv (alphaY2 Q τ) (t - τ.period) = deriv y2 t := by
            simpa [sub_add_cancel] using (hper_deriv hc2 hper2 (t - τ.period)).symm
          have hcomp := h.comp t ((hasDerivAt_id' t).sub_const τ.period)
          have hfn : (deriv (alphaY2 Q τ) ∘ fun s ↦ s - τ.period) = deriv y2 := funext fun s ↦ by
            simpa [Function.comp_def, sub_add_cancel] using
              (hper_deriv hc2 hper2 (s - τ.period)).symm
          change HasDerivAt (deriv (alphaY2 Q τ) ∘ fun s ↦ s - τ.period) _ t at hcomp
          rw [hfn, mul_one, hp2, hp1, hdp2] at hcomp
          exact hcomp
      intro i
      fin_cases i
      · simpa [x, reducedPhaseField_def] using (hc1.differentiable one_ne_zero t).hasDerivAt
      · simpa [x, reducedPhaseField_def] using (hc2.differentiable one_ne_zero t).hasDerivAt
      · simpa [x, reducedPhaseField_def] using hasDerivAt_const t (y3Eq Q)
      · simpa [x, reducedPhaseField_def] using hdd1
      · simpa [x, reducedPhaseField_def] using hdd2
      · simpa [x, reducedPhaseField_def] using hasDerivAt_const t (0 : ℝ)

/-! ### 4. Grazing Minimum `\eqref{pworbit:y1mindef}` and Quadratic Tangency on `D₃` -/

/-- Grazing minimum equations `\eqref{pworbit:y1mindef}` characterizing `(t_{1,\min}, y_{1,\min})`
on `(t_{s₁,on}, t_{s₂,on})`. -/
def AlphaGrazingData (Q : NondimParams) (τ : AlphaSwitchTimes) (tMin yMin : ℝ) : Prop :=
  τ.tS1On < tMin ∧ tMin < τ.tS2On ∧
  yAdv (tMin - τ.tS1On) 1 (2 / Q.G) (yAdv τ.tS1On 1 0 (alphaInitY1 Q τ)) = ![yMin, 0]

/-- Grazing alpha periodic orbit predicate (`y_{1,\min} = y_{0,3}`). -/
def IsGrazingAlphaOrbit (Q : NondimParams) (τ : AlphaSwitchTimes) (tMin : ℝ) : Prop :=
  τ.IsOrdered ∧
  AlphaCrossingSystem Q τ ∧
  AlphaGrazingData Q τ tMin Q.y03 ∧
  (∀ t ∈ Ioo 0 τ.tS1On, 2 * Q.alpha2 / Q.G - Q.y01 < alphaY2 Q τ t) ∧
  (∀ t ∈ Ioo (τ.tS1On - τ.period) 0, alphaY2 Q τ t < 2 * Q.alpha2 / Q.G - Q.y01) ∧
  (∀ t ∈ Ioo τ.tS2Off τ.tS2On, alphaY1 Q τ t < Q.y02) ∧
  (∀ t ∈ Ioo (τ.tS2On - τ.period) τ.tS2Off, Q.y02 < alphaY1 Q τ t)

private lemma one_sub_exp_neg_mul_one_add_pos {s : ℝ} (hs : s ≠ 0) :
    0 < 1 - Real.exp (-s) * (1 + s) := by
  have h1 : 1 + s < Real.exp s := by
    simpa [add_comm] using Real.add_one_lt_exp hs
  have h2 : Real.exp (-s) * (1 + s) < Real.exp (-s) * Real.exp s :=
    mul_lt_mul_of_pos_left h1 (Real.exp_pos (-s))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

private lemma yAdv_one_at_zero_vel (s A y0 : ℝ) :
    yAdv s 1 A ![y0, 0] 0 = y0 + (A - y0) * (1 - Real.exp (-s) * (1 + s)) := by
  simp only [yAdv_eq_shifted, expMb_def, Pi.add_apply, Matrix.cons_val_zero,
    Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_one, neg_one_mul]
  ring

/-- **Grazing bifurcation quadratic tangency theorem (`\eqref{pworbit:y1mindef}`)**:
whenever `Q.IsValid`, `τ.IsOrdered`, `AlphaCrossingSystem Q τ`, and
`AlphaGrazingData Q τ tMin Q.y03`:
1. `y₁(t_{1,\min}) = y_{0,3}` and `ẏ₁(t_{1,\min}) = 0`;
2. the six-dimensional phase state at `t_{1,\min}` lies in `D₃'`;
3. `y₁` is twice differentiable at `t_{1,\min}` with strictly positive curvature
   `\ddot y₁(t_{1,\min}) = 2 / G - y_{0,3} > 0` (quadratic tangency with `D₃`);
4. `y₁(t) > y_{0,3}` everywhere on `[0, t_{s₁,on}]` and away from `t_{1,\min}` (resp.
   `t_{1,\min} - T`) on both active pieces `[t_{s₁,on}, T]` and `[t_{s₁,on} - T, 0]`. -/
theorem alphaGrazing_quadratic_tangency {Q : NondimParams} (hQ : Q.IsValid)
    {τ : AlphaSwitchTimes} (hτ : τ.IsOrdered) (hcross : AlphaCrossingSystem Q τ)
    {tMin : ℝ} (hgraz : AlphaGrazingData Q τ tMin Q.y03) :
    let y1 := alphaY1 Q τ
    let y2 := alphaY2 Q τ
    y1 tMin = Q.y03 ∧ deriv y1 tMin = 0 ∧
    ![y1 tMin, y2 tMin, y3Eq Q, deriv y1 tMin, deriv y2 tMin, 0] ∈ tangentPlane3 Q ∧
    HasDerivAt (deriv y1) (2 / Q.G - Q.y03) tMin ∧
    0 < 2 / Q.G - Q.y03 ∧
    (∀ t ∈ Icc τ.tS1On τ.period, t ≠ tMin → Q.y03 < y1 t) ∧
    (∀ t ∈ Icc (τ.tS1On - τ.period) 0, t ≠ tMin - τ.period → Q.y03 < y1 t) ∧
    (∀ t ∈ Icc 0 τ.tS1On, Q.y03 < y1 t) := by
  intro y1 y2
  rcases hgraz with ⟨ht_lo, ht_hi, hzmin⟩
  have hT : 0 < τ.period := by linarith [hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2]
  have h0_s1 : 0 ≤ τ.tS1On := by linarith [hτ.1, hτ.2.1]
  have hs1_T : τ.tS1On ≤ τ.period := by linarith [hτ.2.2.1, hτ.2.2.2]
  have hrecenter : ∀ t, yAdv (t - τ.period) 1 (2 / Q.G) ((2 / Q.G) • yPer τ.period τ.tS1On 1) =
      yAdv (t - tMin) 1 (2 / Q.G) ![Q.y03, 0] := fun t ↦ by
    have hneg := yAdv_neg_period_sub_eq (b := 1) (T := τ.period) (dt := τ.tS1On)
      (A := 2 / Q.G) zero_lt_one hT t
    have hsplit : t - τ.tS1On = (t - tMin) + (tMin - τ.tS1On) := by ring
    rw [hneg, hsplit, yAdv_add]
    exact congrArg _ hzmin
  have hy1_right : ∀ t ∈ Icc τ.tS1On τ.period,
      y1 t = Q.y03 + (2 / Q.G - Q.y03) * (1 - Real.exp (-(t - tMin)) * (1 + (t - tMin))) := by
    intro t ht
    dsimp [y1]
    rw [alphaY1, periodicTwoPiece_eq_right zero_lt_one hT h0_s1 hs1_T ht,
      hrecenter t, yAdv_one_at_zero_vel]
  have hy1_min : y1 tMin = Q.y03 := by
    rw [hy1_right tMin ⟨ht_lo.le, ht_hi.le.trans hτ.2.2.2.le⟩, sub_self, neg_zero, Real.exp_zero]
    ring
  have hcurv_pos : 0 < 2 / Q.G - Q.y03 := by
    have hy1_s2on := hy1_right τ.tS2On ⟨ht_lo.le.trans ht_hi.le, hτ.2.2.2.le⟩
    have hcross21 : y1 τ.tS2On = Q.y02 := by
      dsimp [y1]
      rw [alphaY1, periodicTwoPiece_eq_right zero_lt_one hT h0_s1 hs1_T
        ⟨ht_lo.le.trans ht_hi.le, hτ.2.2.2.le⟩]
      exact hcross.2.1
    have hs_pos : 0 < 1 - Real.exp (-(τ.tS2On - tMin)) * (1 + (τ.tS2On - tMin)) :=
      one_sub_exp_neg_mul_one_add_pos (sub_ne_zero.mpr ht_hi.ne')
    have hprod : (2 / Q.G - Q.y03) *
        (1 - Real.exp (-(τ.tS2On - tMin)) * (1 + (τ.tS2On - tMin))) = Q.y02 - Q.y03 := by
      linarith
    have hdiff_pos : 0 < Q.y02 - Q.y03 := sub_pos.mpr hQ.y03_lt_y02
    exact (mul_pos_iff_of_pos_right hs_pos).mp (hprod ▸ hdiff_pos)
  have hstrict_right : ∀ t ∈ Icc τ.tS1On τ.period, t ≠ tMin → Q.y03 < y1 t := by
    intro t ht hne
    rw [hy1_right t ht]
    have hs_pos := one_sub_exp_neg_mul_one_add_pos (sub_ne_zero.mpr hne)
    linarith [mul_pos hcurv_pos hs_pos]
  have hper1 := (alphaY1_alphaY2_contDiff_and_periodic hQ hτ).2.1
  have hstrict_neg : ∀ t ∈ Icc (τ.tS1On - τ.period) 0, t ≠ tMin - τ.period → Q.y03 < y1 t := by
    intro t ht hne
    have hmem : t + τ.period ∈ Icc τ.tS1On τ.period := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hne' : t + τ.period ≠ tMin := fun h ↦ hne (by linarith)
    simpa [y1, hper1 t] using hstrict_right (t + τ.period) hmem hne'
  have hstrict_left : ∀ t ∈ Icc 0 τ.tS1On, Q.y03 < y1 t := by
    have hy0_gt : Q.y03 < y1 0 := by
      have hmem : τ.period ∈ Icc τ.tS1On τ.period := ⟨hs1_T, le_rfl⟩
      have hne' : τ.period ≠ tMin := by linarith [ht_hi, hτ.2.2.2]
      have hT_gt := hstrict_right τ.period hmem hne'
      have hp0 := hper1 0
      rw [zero_add] at hp0
      dsimp [y1] at hT_gt ⊢
      rwa [hp0] at hT_gt
    have hys1_gt : Q.y03 < y1 τ.tS1On :=
      hstrict_right τ.tS1On ⟨le_rfl, hs1_T⟩ ht_lo.ne
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hy0_gt
    · rcases eq_or_lt_of_le ht.2 with rfl | hts1
      · exact hys1_gt
      · have hs1_pos : 0 < τ.tS1On := ht0.trans hts1
        have hleft_eq : ∀ s ∈ Icc 0 τ.tS1On,
            y1 s = yAdv s 1 0 (alphaInitY1 Q τ) 0 := fun s hs ↦
          periodicTwoPiece_eq_left zero_lt_one hT h0_s1 hs1_T hs
        set z0 := alphaInitY1 Q τ
        have hlin : ∀ s, Real.exp s * yAdv s 1 0 z0 0 = z0 0 + (z0 0 + z0 1) * s := fun s ↦ by
          simp only [yAdv_eq_shifted, expMb_def, Pi.add_apply, Matrix.cons_val_zero,
            Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val_one, sub_zero, zero_add]
          calc Real.exp s * (Real.exp (-1 * s) * (1 + 1 * s) * z0 0 + Real.exp (-1 * s) * s * z0 1)
              = (Real.exp s * Real.exp (-s)) * ((1 + s) * z0 0 + s * z0 1) := by
                ring_nf
            _ = 1 * ((1 + s) * z0 0 + s * z0 1) := by
                rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            _ = z0 0 + (z0 0 + z0 1) * s := by ring
        have hz00 : Q.y03 < z0 0 := by
          have h0 := hleft_eq 0 ⟨le_rfl, hs1_pos.le⟩
          rw [yAdv_zero] at h0
          linarith
        have hzs1 : Q.y03 * Real.exp τ.tS1On < z0 0 + (z0 0 + z0 1) * τ.tS1On := by
          have h1 := hleft_eq τ.tS1On ⟨hs1_pos.le, le_rfl⟩
          rw [← hlin τ.tS1On, ← h1, mul_comm (Real.exp τ.tS1On)]
          exact mul_lt_mul_of_pos_right hys1_gt (Real.exp_pos τ.tS1On)
        set lam : ℝ := t / τ.tS1On
        have hlam0 : 0 < lam := div_pos ht0 hs1_pos
        have hlam1 : 0 < 1 - lam := sub_pos.mpr ((div_lt_one hs1_pos).mpr hts1)
        have hlam_sum : (1 - lam) + lam = 1 := by ring
        have hcomb_t : (1 - lam) * (0 : ℝ) + lam * τ.tS1On = t := by
          dsimp [lam]
          field_simp [hs1_pos.ne']
          ring
        have hexp_conv : Real.exp t <
            (1 - lam) * Real.exp 0 + lam * Real.exp τ.tS1On := by
          rw [← hcomb_t]
          exact strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ τ.tS1On)
            hs1_pos.ne hlam1 hlam0 hlam_sum
        have hlin_t : Real.exp t * y1 t =
            (1 - lam) * z0 0 + lam * (z0 0 + (z0 0 + z0 1) * τ.tS1On) := by
          rw [hleft_eq t ht, hlin t]
          dsimp [lam]
          field_simp [hs1_pos.ne']
          ring
        have hgt_mul : Q.y03 * Real.exp t < Real.exp t * y1 t := by
          have h1 : (1 - lam) * Q.y03 < (1 - lam) * z0 0 :=
            mul_lt_mul_of_pos_left hz00 hlam1
          have h2 : lam * (Q.y03 * Real.exp τ.tS1On) <
              lam * (z0 0 + (z0 0 + z0 1) * τ.tS1On) :=
            mul_lt_mul_of_pos_left hzs1 hlam0
          have h3 : Q.y03 * ((1 - lam) * Real.exp 0 + lam * Real.exp τ.tS1On) =
              (1 - lam) * Q.y03 + lam * (Q.y03 * Real.exp τ.tS1On) := by
            rw [Real.exp_zero]
            ring
          have h4 : Q.y03 * Real.exp t <
              Q.y03 * ((1 - lam) * Real.exp 0 + lam * Real.exp τ.tS1On) :=
            mul_lt_mul_of_pos_left hexp_conv hQ.y03_pos
          linarith
        rw [mul_comm (Real.exp t) (y1 t)] at hgt_mul
        exact lt_of_mul_lt_mul_right hgt_mul (Real.exp_pos t).le
  have hev_nhds : y1 =ᶠ[𝓝 tMin] fun t ↦ yAdv (t - tMin) 1 (2 / Q.G) ![Q.y03, 0] 0 := by
    refine Eventually.mono (Ioo_mem_nhds ht_lo (ht_hi.trans hτ.2.2.2)) fun t ht ↦ ?_
    dsimp [y1]
    rw [alphaY1, periodicTwoPiece_eq_right zero_lt_one hT h0_s1 hs1_T ⟨ht.1.le, ht.2.le⟩,
      hrecenter t]
  have hd_eq : deriv y1 =ᶠ[𝓝 tMin] fun t ↦ yAdv (t - tMin) 1 (2 / Q.G) ![Q.y03, 0] 1 :=
    hev_nhds.deriv.trans (Eventually.of_forall fun t ↦ by
      have hcomp := (hasDerivAt_yAdv_fst 1 (2 / Q.G) ![Q.y03, 0] (t - tMin)).comp t
        ((hasDerivAt_id' t).sub_const tMin)
      exact hcomp.deriv.trans (mul_one _))
  have hderiv_min : deriv y1 tMin = 0 := by
    rw [hd_eq.eq_of_nhds, sub_self, yAdv_zero]
    rfl
  have hmem_D3 : ![y1 tMin, y2 tMin, y3Eq Q, deriv y1 tMin, deriv y2 tMin, 0] ∈
      tangentPlane3 Q := by
    rw [mem_tangentPlane3_iff]
    exact ⟨hy1_min, hderiv_min⟩
  have hdd_min : HasDerivAt (deriv y1) (2 / Q.G - Q.y03) tMin := by
    have hshift : HasDerivAt (fun x : ℝ ↦ x - tMin) 1 tMin :=
      (hasDerivAt_id' tMin).sub_const tMin
    have houter : HasDerivAt (fun s : ℝ ↦ yAdv s 1 (2 / Q.G) ![Q.y03, 0] 1)
        (1 ^ 2 * (2 / Q.G) - 2 * 1 * yAdv (tMin - tMin) 1 (2 / Q.G) ![Q.y03, 0] 1 -
          1 ^ 2 * yAdv (tMin - tMin) 1 (2 / Q.G) ![Q.y03, 0] 0) (tMin - tMin) :=
      hasDerivAt_yAdv_snd 1 (2 / Q.G) ![Q.y03, 0] (tMin - tMin)
    have hcomp : HasDerivAt (fun x : ℝ ↦ yAdv (x - tMin) 1 (2 / Q.G) ![Q.y03, 0] 1)
        ((1 ^ 2 * (2 / Q.G) - 2 * 1 * yAdv (tMin - tMin) 1 (2 / Q.G) ![Q.y03, 0] 1 -
          1 ^ 2 * yAdv (tMin - tMin) 1 (2 / Q.G) ![Q.y03, 0] 0) * 1) tMin :=
      HasDerivAt.comp (h := fun x : ℝ ↦ x - tMin) tMin houter hshift
    have hdd := hcomp.congr_of_eventuallyEq hd_eq
    rw [sub_self, yAdv_zero] at hdd
    refine hdd.congr_deriv ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  exact ⟨hy1_min, hderiv_min, hmem_D3, hdd_min, hcurv_pos,
    hstrict_right, hstrict_neg, hstrict_left⟩

/-- **Global minimum of `y₁(t)` along a grazing alpha periodic orbit**: for any
`IsGrazingAlphaOrbit Q τ tMin`, `y_{0,3} ≤ alphaY1 Q τ t` for all `t : ℝ`, with strict
inequality `y_{0,3} < alphaY1 Q τ t` everywhere outside the discrete tangency lattice
`{t_{1,\min} + k T : k ∈ ℤ}`. -/
theorem isGrazingAlphaOrbit_global_min {Q : NondimParams} (hQ : Q.IsValid)
    {τ : AlphaSwitchTimes} {tMin : ℝ} (hgraz : IsGrazingAlphaOrbit Q τ tMin) :
    (∀ t : ℝ, Q.y03 ≤ alphaY1 Q τ t) ∧
    (∀ t : ℝ, (∀ k : ℤ, t ≠ tMin + k * τ.period) → Q.y03 < alphaY1 Q τ t) := by
  rcases hgraz with ⟨hτ, hcross, hgdata, _⟩
  have hT : 0 < τ.period := by linarith [hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2]
  have htang := alphaGrazing_quadratic_tangency hQ hτ hcross hgdata
  rcases htang with ⟨hy1_min, _, _, _, _, hstrict_right, _, hstrict_left⟩
  have hper1 := (alphaY1_alphaY2_contDiff_and_periodic hQ hτ).2.1
  have hshift : ∀ t : ℝ, ∃ k : ℤ, t - k * τ.period ∈ Ico 0 τ.period := fun t ↦ by
    refine ⟨⌊t / τ.period⌋, ?_, ?_⟩
    · have h1 := Int.floor_le (t / τ.period)
      have h2 : (⌊t / τ.period⌋ : ℝ) * τ.period ≤ t := (le_div_iff₀ hT).mp h1
      linarith
    · have h1 := Int.lt_floor_add_one (t / τ.period)
      have h2 : t < ((⌊t / τ.period⌋ : ℝ) + 1) * τ.period := (div_lt_iff₀ hT).mp h1
      linarith
  have hstrict : ∀ t : ℝ, (∀ k : ℤ, t ≠ tMin + k * τ.period) → Q.y03 < alphaY1 Q τ t := by
    intro t hne
    obtain ⟨k, hk⟩ := hshift t
    set s : ℝ := t - k * τ.period
    have hp : alphaY1 Q τ t = alphaY1 Q τ s := by
      have h := hper1.int_mul k s
      rw [show s + (k : ℝ) * τ.period = t by dsimp [s]; ring] at h
      exact h
    rw [hp]
    rcases le_or_gt s τ.tS1On with hs_le | hs_gt
    · exact hstrict_left s ⟨hk.1, hs_le⟩
    · have hne_min : s ≠ tMin := fun h ↦ hne k (by linarith)
      exact hstrict_right s ⟨hs_gt.le, hk.2.le⟩ hne_min
  refine ⟨fun t ↦ ?_, hstrict⟩
  by_cases hlat : ∃ k : ℤ, t = tMin + k * τ.period
  · rcases hlat with ⟨k, rfl⟩
    have hp : alphaY1 Q τ (tMin + k * τ.period) = alphaY1 Q τ tMin :=
      hper1.int_mul k tMin
    rw [hp, hy1_min]
  · push Not at hlat
    exact (hstrict t hlat).le

end Papers.arxiv_2411_16449
