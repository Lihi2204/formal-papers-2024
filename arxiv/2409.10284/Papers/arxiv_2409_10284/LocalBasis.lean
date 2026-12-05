module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ting Du, Xianliang Xu, Wang Kong, Ye Li, and Zhongyi Huang, "Physics-Informed Tailored Finite
Point Operator Network for Parametric Interface Problems", arXiv:2409.10284 (2024-09-16),
https://arxiv.org/abs/2409.10284. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import PaperLib.Analysis.SpecialFunctions.Airy
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import TauCeti.Analysis.ODE.Wronskian
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Local Basis Functions, Green's Functions, and Reconstructions for PI-TFPONet

This module formalizes the local tailored finite point basis functions, Green's function
particular solutions, and local solution reconstructions in one and two spatial dimensions from
the preliminary section of Du–Xu–Kong–Li–Huang, *Physics-Informed Tailored Finite Point Operator
Network for Parametric Interface Problems* (`arXiv:2409.10284`).

## Main declarations

- **Real cube root**: `realCbrt`, `realCbrt_pow_three`, `realCbrt_eq_zero_iff`,
  `realCbrt_ne_zero_iff`.
- **1D local basis (`\eqref{eq3-4}`)**: `localBasis1`, `localBasis2`, `localWronskianConst`,
  `contDiff_localBasis1`, `contDiff_localBasis2`, `deriv_deriv_localBasis1`,
  `deriv_deriv_localBasis2`, `wronskian_localBasis`, `wronskian_localBasis_ne_zero`,
  `linearIndependent_localBasis`, `existsUnique_localBasis_of_deriv_deriv_eq_on_Ioo`.
- **1D local Green's function and reconstruction (`\eqref{eq3-3}`)**:
  `leftFundSol`, `rightFundSol`, `leftFundSol_right_pos`, `localGreensFn`,
  `localGreensFn_symm`, `localGreensFn_left`, `localGreensFn_right`, `localParticular`,
  `localReconstruct1D`, `continuousOn_localParticular`, `hasDerivAt_localParticular`,
  `contDiffOn_localParticular_two`, `ode_localParticular`, `ode_localReconstruct1D`,
  `exists_wkp_localReconstruct1D`, `eq_localReconstruct1D_of_ode`.
- **2D local reconstruction (`\eqref{eq3-5}`)**:
  `localReconstruct2D`, `contDiff_localReconstruct2D`, `laplacian_localReconstruct2D`.

## Source correspondence

- `anonymous-submission-latex-2025.tex`:
  - Eq. `\eqref{eq3-4}` (lines 217–233): `localBasis1`, `localBasis2`,
    `deriv_deriv_localBasis1`, `deriv_deriv_localBasis2`, `wronskian_localBasis`,
    `linearIndependent_localBasis`, `existsUnique_localBasis_of_deriv_deriv_eq_on_Ioo`.
  - Eq. `\eqref{eq3-3}` (lines 213–215): `leftFundSol`, `rightFundSol`, `localGreensFn`,
    `localParticular`, `localReconstruct1D`, `ode_localParticular`, `ode_localReconstruct1D`,
    `exists_wkp_localReconstruct1D`, `eq_localReconstruct1D_of_ode`.
  - Eq. `\eqref{eq3-5}` (lines 240–243): `localReconstruct2D`, `contDiff_localReconstruct2D`,
    `laplacian_localReconstruct2D`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace Papers.arxiv_2409_10284

/-! ### 1. Real Cube Root -/

/-- Sign-preserving real cube root on `ℝ`, defined via `p ^ (1 / 3 : ℝ)` for `p ≥ 0` and
`-((-p) ^ (1 / 3 : ℝ))` for `p < 0`. -/
def realCbrt (p : ℝ) : ℝ :=
  if 0 ≤ p then p ^ (1 / 3 : ℝ) else -((-p) ^ (1 / 3 : ℝ))

/-- Definitional unfolding of `realCbrt`. -/
theorem realCbrt_def (p : ℝ) :
    realCbrt p = if 0 ≤ p then p ^ (1 / 3 : ℝ) else -((-p) ^ (1 / 3 : ℝ)) := rfl

@[simp]
theorem realCbrt_zero : realCbrt 0 = 0 := by
  simp [realCbrt_def]

@[simp]
theorem realCbrt_one : realCbrt 1 = 1 := by
  simp [realCbrt_def]

@[simp]
theorem realCbrt_neg (p : ℝ) : realCbrt (-p) = -realCbrt p := by
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · have hpos : 0 ≤ -p := by linarith
    have hnot : ¬ 0 ≤ p := not_le.mpr hp
    simp [realCbrt_def, hpos, hnot]
  · simp
  · have hnot : ¬ 0 ≤ -p := not_le.mpr (neg_lt_zero.mpr hp)
    simp [realCbrt_def, hp.le, hnot]

/-- Cubing `realCbrt p` recovers `p` for every real number `p`. -/
@[simp]
theorem realCbrt_pow_three (p : ℝ) : realCbrt p ^ 3 = p := by
  have hrpow : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / 3 : ℝ)) ^ 3 = x := fun x hx ↦ by
    rw [← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hx]
    norm_num
  by_cases hp : 0 ≤ p
  · simpa [realCbrt_def, hp] using hrpow p hp
  · have hneg : 0 ≤ -p := by linarith
    rw [realCbrt_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp]
    have hpow := hrpow (-p) hneg
    calc
      (-((-p) ^ (1 / 3 : ℝ))) ^ 3 = -(((-p) ^ (1 / 3 : ℝ)) ^ 3) := by ring
      _ = -(-p) := by rw [hpow]
      _ = p := neg_neg p

/-- `realCbrt p` vanishes if and only if `p = 0`. -/
@[simp]
theorem realCbrt_eq_zero_iff (p : ℝ) : realCbrt p = 0 ↔ p = 0 := by
  constructor
  · intro h
    calc
      p = realCbrt p ^ 3 := (realCbrt_pow_three p).symm
      _ = 0 ^ 3 := by rw [h]
      _ = 0 := by norm_num
  · intro hp
    rw [hp, realCbrt_zero]

/-- `realCbrt p` is nonzero if and only if `p` is nonzero. -/
theorem realCbrt_ne_zero_iff (p : ℝ) : realCbrt p ≠ 0 ↔ p ≠ 0 :=
  not_congr (realCbrt_eq_zero_iff p)

/-- Dividing `p ≠ 0` by `(realCbrt p) ^ 2` gives `realCbrt p`. -/
theorem div_realCbrt_sq {p : ℝ} (hp : p ≠ 0) : p / realCbrt p ^ 2 = realCbrt p := by
  have hne : realCbrt p ≠ 0 := (realCbrt_ne_zero_iff p).mpr hp
  rw [div_eq_iff (pow_ne_zero 2 hne), ← pow_succ', realCbrt_pow_three]

/-! ### 2. One-Dimensional Local Basis -/

/-- First local basis function `A₁(y)` for `-u'' + (p * y + q) * u = 0`, covering `p = q = 0`,
`p = 0 ∧ 0 < q`, `p = 0 ∧ q < 0`, and `p ≠ 0` (via `Real.airyAi`). -/
def localBasis1 (p q y : ℝ) : ℝ :=
  if p = 0 then
    if q = 0 then 1
    else if 0 < q then Real.exp (y * Real.sqrt q)
    else Real.cos (y * Real.sqrt (-q))
  else Real.airyAi ((p * y + q) / realCbrt p ^ 2)

/-- Definitional unfolding of `localBasis1`. -/
theorem localBasis1_def (p q y : ℝ) :
    localBasis1 p q y =
      if p = 0 then
        if q = 0 then 1
        else if 0 < q then Real.exp (y * Real.sqrt q)
        else Real.cos (y * Real.sqrt (-q))
      else Real.airyAi ((p * y + q) / realCbrt p ^ 2) := rfl

/-- Second local basis function `A₂(y)` for `-u'' + (p * y + q) * u = 0`, covering `p = q = 0`,
`p = 0 ∧ 0 < q`, `p = 0 ∧ q < 0`, and `p ≠ 0` (via `Real.airyBi`). -/
def localBasis2 (p q y : ℝ) : ℝ :=
  if p = 0 then
    if q = 0 then y
    else if 0 < q then Real.exp (-y * Real.sqrt q)
    else Real.sin (y * Real.sqrt (-q))
  else Real.airyBi ((p * y + q) / realCbrt p ^ 2)

/-- Definitional unfolding of `localBasis2`. -/
theorem localBasis2_def (p q y : ℝ) :
    localBasis2 p q y =
      if p = 0 then
        if q = 0 then y
        else if 0 < q then Real.exp (-y * Real.sqrt q)
        else Real.sin (y * Real.sqrt (-q))
      else Real.airyBi ((p * y + q) / realCbrt p ^ 2) := rfl

/-- Constant Wronskian `A₁ A₂' - A₁' A₂` of `(localBasis1 p q, localBasis2 p q)`. -/
def localWronskianConst (p q : ℝ) : ℝ :=
  if p = 0 then
    if q = 0 then 1
    else if 0 < q then -(2 * Real.sqrt q)
    else Real.sqrt (-q)
  else realCbrt p / Real.pi

/-- Definitional unfolding of `localWronskianConst`. -/
theorem localWronskianConst_def (p q : ℝ) :
    localWronskianConst p q =
      if p = 0 then
        if q = 0 then 1
        else if 0 < q then -(2 * Real.sqrt q)
        else Real.sqrt (-q)
      else realCbrt p / Real.pi := rfl

@[simp]
theorem localBasis1_zero_zero (y : ℝ) : localBasis1 0 0 y = 1 := by
  simp [localBasis1_def]

@[simp]
theorem localBasis2_zero_zero (y : ℝ) : localBasis2 0 0 y = y := by
  simp [localBasis2_def]

/-- Evaluation of `localBasis1` in the hyperbolic branch `p = 0`, `0 < q`. -/
theorem localBasis1_zero_pos {q : ℝ} (hq : 0 < q) (y : ℝ) :
    localBasis1 0 q y = Real.exp (y * Real.sqrt q) := by
  simp [localBasis1_def, hq.ne', hq]

/-- Evaluation of `localBasis2` in the hyperbolic branch `p = 0`, `0 < q`. -/
theorem localBasis2_zero_pos {q : ℝ} (hq : 0 < q) (y : ℝ) :
    localBasis2 0 q y = Real.exp (-y * Real.sqrt q) := by
  simp [localBasis2_def, hq.ne', hq]

/-- Evaluation of `localBasis1` in the trigonometric branch `p = 0`, `q < 0`. -/
theorem localBasis1_zero_neg {q : ℝ} (hq : q < 0) (y : ℝ) :
    localBasis1 0 q y = Real.cos (y * Real.sqrt (-q)) := by
  simp [localBasis1_def, hq.ne, not_lt.mpr hq.le]

/-- Evaluation of `localBasis2` in the trigonometric branch `p = 0`, `q < 0`. -/
theorem localBasis2_zero_neg {q : ℝ} (hq : q < 0) (y : ℝ) :
    localBasis2 0 q y = Real.sin (y * Real.sqrt (-q)) := by
  simp [localBasis2_def, hq.ne, not_lt.mpr hq.le]

/-- Evaluation of `localBasis1` in the Airy branch `p ≠ 0`. -/
theorem localBasis1_ne_zero {p : ℝ} (hp : p ≠ 0) (q y : ℝ) :
    localBasis1 p q y = Real.airyAi ((p * y + q) / realCbrt p ^ 2) := by
  simp [localBasis1_def, hp]

/-- Evaluation of `localBasis2` in the Airy branch `p ≠ 0`. -/
theorem localBasis2_ne_zero {p : ℝ} (hp : p ≠ 0) (q y : ℝ) :
    localBasis2 p q y = Real.airyBi ((p * y + q) / realCbrt p ^ 2) := by
  simp [localBasis2_def, hp]

/-- The Wronskian constant `localWronskianConst p q` is always nonzero. -/
theorem localWronskianConst_ne_zero (p q : ℝ) : localWronskianConst p q ≠ 0 := by
  by_cases hp : p = 0
  · subst hp
    rcases lt_trichotomy q 0 with hq | rfl | hq
    · have hsq : 0 < Real.sqrt (-q) := Real.sqrt_pos.mpr (neg_pos.mpr hq)
      simp [localWronskianConst_def, hq.ne, not_lt.mpr hq.le, hsq.ne']
    · simp [localWronskianConst_def]
    · have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
      simp [localWronskianConst_def, hq.ne', hq, hsq.ne']
  · simp only [localWronskianConst_def, hp, ↓reduceIte]
    exact div_ne_zero ((realCbrt_ne_zero_iff p).mpr hp) Real.pi_ne_zero

private lemma contDiff_airyAi_top : ContDiff ℝ ⊤ Real.airyAi := by
  have hc : ContDiff ℝ ⊤ (fun x : ℝ ↦ (TauCeti.airyAi (x : ℂ)).re) :=
    (TauCeti.analyticOnNhd_airyAi.contDiff (n := ⊤)).real_of_complex
  rwa [show (fun x : ℝ ↦ (TauCeti.airyAi (x : ℂ)).re) = Real.airyAi from
    funext fun x ↦ (Real.airyAi_def x).symm] at hc

private lemma contDiff_airyBi_top : ContDiff ℝ ⊤ Real.airyBi := by
  have hc : ContDiff ℝ ⊤ (fun x : ℝ ↦ (TauCeti.airyBi (x : ℂ)).re) :=
    (TauCeti.analyticOnNhd_airyBi.contDiff (n := ⊤)).real_of_complex
  rwa [show (fun x : ℝ ↦ (TauCeti.airyBi (x : ℂ)).re) = Real.airyBi from
    funext fun x ↦ (Real.airyBi_def x).symm] at hc

/-- `localBasis1 p q` is real-analytic (`ContDiff ℝ ⊤`) on `ℝ`. -/
theorem contDiff_localBasis1 (p q : ℝ) : ContDiff ℝ ⊤ (localBasis1 p q) := by
  by_cases hp : p = 0
  · subst hp
    rcases lt_trichotomy q 0 with hq | rfl | hq
    · have heq : localBasis1 0 q = fun y ↦ Real.cos (y * Real.sqrt (-q)) :=
        funext (localBasis1_zero_neg hq)
      rw [heq]
      exact Real.contDiff_cos.comp (contDiff_id.mul contDiff_const)
    · have heq : localBasis1 0 0 = fun _ ↦ (1 : ℝ) := funext localBasis1_zero_zero
      rw [heq]
      exact contDiff_const
    · have heq : localBasis1 0 q = fun y ↦ Real.exp (y * Real.sqrt q) :=
        funext (localBasis1_zero_pos hq)
      rw [heq]
      exact Real.contDiff_exp.comp (contDiff_id.mul contDiff_const)
  · have heq : localBasis1 p q = fun y ↦ Real.airyAi ((p * y + q) / realCbrt p ^ 2) :=
      funext (localBasis1_ne_zero hp q)
    rw [heq]
    exact contDiff_airyAi_top.comp
      (((contDiff_const.mul contDiff_id).add contDiff_const).div_const _)

/-- `localBasis2 p q` is real-analytic (`ContDiff ℝ ⊤`) on `ℝ`. -/
theorem contDiff_localBasis2 (p q : ℝ) : ContDiff ℝ ⊤ (localBasis2 p q) := by
  by_cases hp : p = 0
  · subst hp
    rcases lt_trichotomy q 0 with hq | rfl | hq
    · have heq : localBasis2 0 q = fun y ↦ Real.sin (y * Real.sqrt (-q)) :=
        funext (localBasis2_zero_neg hq)
      rw [heq]
      exact Real.contDiff_sin.comp (contDiff_id.mul contDiff_const)
    · have heq : localBasis2 0 0 = id := funext localBasis2_zero_zero
      rw [heq]
      exact contDiff_id
    · have heq : localBasis2 0 q = fun y ↦ Real.exp (-y * Real.sqrt q) :=
        funext (localBasis2_zero_pos hq)
      rw [heq]
      exact Real.contDiff_exp.comp (contDiff_id.neg.mul contDiff_const)
  · have heq : localBasis2 p q = fun y ↦ Real.airyBi ((p * y + q) / realCbrt p ^ 2) :=
      funext (localBasis2_ne_zero hp q)
    rw [heq]
    exact contDiff_airyBi_top.comp
      (((contDiff_const.mul contDiff_id).add contDiff_const).div_const _)

private lemma differentiable_deriv_airyAi : Differentiable ℝ (deriv Real.airyAi) :=
  (contDiff_airyAi_top.of_le le_top).differentiable_deriv_two

private lemma differentiable_deriv_airyBi : Differentiable ℝ (deriv Real.airyBi) :=
  (contDiff_airyBi_top.of_le le_top).differentiable_deriv_two

private lemma deriv_comp_affine {f : ℝ → ℝ} (hf : Differentiable ℝ f) (a b x : ℝ) :
    HasDerivAt (fun t ↦ f (a * t + b)) (a * deriv f (a * x + b)) x := by
  have haff : HasDerivAt (fun t : ℝ ↦ a * t + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have hcomp : HasDerivAt (fun t ↦ f (a * t + b)) (deriv f (a * x + b) * a) x :=
    (hf (a * x + b)).hasDerivAt.comp x haff
  exact hcomp.congr_deriv (mul_comm _ _)

private lemma deriv_deriv_comp_airy {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (hode : ∀ z, deriv (deriv f) z = z * f z)
    {p : ℝ} (hp : p ≠ 0) (q y : ℝ) :
    deriv (deriv (fun t ↦ f ((p * t + q) / realCbrt p ^ 2))) y =
      (p * y + q) * f ((p * y + q) / realCbrt p ^ 2) := by
  set r : ℝ := realCbrt p
  have hr : r ≠ 0 := (realCbrt_ne_zero_iff p).mpr hp
  have hslope : p / r ^ 2 = r := div_realCbrt_sq hp
  have hlin (t : ℝ) : (p * t + q) / r ^ 2 = r * t + q / r ^ 2 := by
    rw [add_div, mul_div_right_comm, hslope]
  have hd1 (t : ℝ) :
      deriv (fun s ↦ f ((p * s + q) / r ^ 2)) t =
        r * deriv f (r * t + q / r ^ 2) := by
    have hfn : (fun s ↦ f ((p * s + q) / r ^ 2)) = fun s ↦ f (r * s + q / r ^ 2) :=
      funext fun s ↦ congrArg f (hlin s)
    rw [hfn]
    exact (deriv_comp_affine hf r (q / r ^ 2) t).deriv
  have hd2 : deriv (deriv (fun s ↦ f ((p * s + q) / r ^ 2))) y =
      r * (r * deriv (deriv f) (r * y + q / r ^ 2)) := by
    rw [funext hd1]
    exact ((deriv_comp_affine hf' r (q / r ^ 2) y).const_mul r).deriv
  rw [hd2, hode, ← hlin y]
  have hr2 : r * r * ((p * y + q) / r ^ 2) = p * y + q := by
    rw [← pow_two, mul_div_cancel₀ _ (pow_ne_zero 2 hr)]
  rw [← mul_assoc, ← mul_assoc, hr2]

private lemma hasDerivAt_cos_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (s * c)) (-c * Real.sin (t * c)) t :=
  ((Real.hasDerivAt_cos _).comp t
    (((hasDerivAt_id t).mul_const c).congr_deriv (one_mul c))).congr_deriv
    (by simp only [id_eq, mul_comm]; ring)

private lemma hasDerivAt_sin_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (s * c)) (c * Real.cos (t * c)) t :=
  ((Real.hasDerivAt_sin _).comp t
    (((hasDerivAt_id t).mul_const c).congr_deriv (one_mul c))).congr_deriv
    (by simp only [id_eq, mul_comm])

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (s * c)) (c * Real.exp (t * c)) t :=
  ((Real.hasDerivAt_exp _).comp t
    (((hasDerivAt_id t).mul_const c).congr_deriv (one_mul c))).congr_deriv
    (by simp only [id_eq, mul_comm])

private lemma hasDerivAt_exp_neg_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s * c)) (-c * Real.exp (-t * c)) t :=
  ((Real.hasDerivAt_exp _).comp t
    (((hasDerivAt_id t).neg.mul_const c).congr_deriv (neg_one_mul c))).congr_deriv
    (by simp only [Pi.neg_apply, id_eq, neg_mul]; ring)

/-- `localBasis1 p q` solves `u''(y) = (p * y + q) * u(y)` everywhere on `ℝ`. -/
theorem deriv_deriv_localBasis1 (p q y : ℝ) :
    deriv (deriv (localBasis1 p q)) y = (p * y + q) * localBasis1 p q y := by
  by_cases hp : p = 0
  · subst hp
    rcases lt_trichotomy q 0 with hq | rfl | hq
    · have heq : localBasis1 0 q = fun t ↦ Real.cos (t * Real.sqrt (-q)) :=
        funext (localBasis1_zero_neg hq)
      have hd1 : deriv (localBasis1 0 q) =
          fun t ↦ -Real.sqrt (-q) * Real.sin (t * Real.sqrt (-q)) :=
        funext fun t ↦ by rw [heq]; exact (hasDerivAt_cos_mul (Real.sqrt (-q)) t).deriv
      have hd2 := ((hasDerivAt_sin_mul (Real.sqrt (-q)) y).const_mul (-Real.sqrt (-q))).deriv
      rw [hd1, hd2, localBasis1_zero_neg hq]
      have hsq : Real.sqrt (-q) * Real.sqrt (-q) = -q := Real.mul_self_sqrt (by linarith)
      calc
        -Real.sqrt (-q) * (Real.sqrt (-q) * Real.cos (y * Real.sqrt (-q)))
            = -(Real.sqrt (-q) * Real.sqrt (-q)) * Real.cos (y * Real.sqrt (-q)) := by ring
        _ = (0 * y + q) * Real.cos (y * Real.sqrt (-q)) := by rw [hsq]; ring
    · rw [show localBasis1 0 0 = fun _ ↦ (1 : ℝ) from funext localBasis1_zero_zero]
      simp
    · have heq : localBasis1 0 q = fun t ↦ Real.exp (t * Real.sqrt q) :=
        funext (localBasis1_zero_pos hq)
      have hd1 : deriv (localBasis1 0 q) = fun t ↦ Real.sqrt q * Real.exp (t * Real.sqrt q) :=
        funext fun t ↦ by rw [heq]; exact (hasDerivAt_exp_mul (Real.sqrt q) t).deriv
      have hd2 := ((hasDerivAt_exp_mul (Real.sqrt q) y).const_mul (Real.sqrt q)).deriv
      rw [hd1, hd2, localBasis1_zero_pos hq]
      have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq.le
      calc
        Real.sqrt q * (Real.sqrt q * Real.exp (y * Real.sqrt q))
            = Real.sqrt q * Real.sqrt q * Real.exp (y * Real.sqrt q) := by ring
        _ = (0 * y + q) * Real.exp (y * Real.sqrt q) := by rw [hsq]; ring
  · rw [show localBasis1 p q = fun t ↦ Real.airyAi ((p * t + q) / realCbrt p ^ 2) from
      funext (localBasis1_ne_zero hp q)]
    exact deriv_deriv_comp_airy Real.differentiable_airyAi differentiable_deriv_airyAi
      Real.deriv_deriv_airyAi hp q y

/-- `localBasis2 p q` solves `u''(y) = (p * y + q) * u(y)` everywhere on `ℝ`. -/
theorem deriv_deriv_localBasis2 (p q y : ℝ) :
    deriv (deriv (localBasis2 p q)) y = (p * y + q) * localBasis2 p q y := by
  by_cases hp : p = 0
  · subst hp
    rcases lt_trichotomy q 0 with hq | rfl | hq
    · have heq : localBasis2 0 q = fun t ↦ Real.sin (t * Real.sqrt (-q)) :=
        funext (localBasis2_zero_neg hq)
      have hd1 : deriv (localBasis2 0 q) =
          fun t ↦ Real.sqrt (-q) * Real.cos (t * Real.sqrt (-q)) :=
        funext fun t ↦ by rw [heq]; exact (hasDerivAt_sin_mul (Real.sqrt (-q)) t).deriv
      have hd2 := ((hasDerivAt_cos_mul (Real.sqrt (-q)) y).const_mul (Real.sqrt (-q))).deriv
      rw [hd1, hd2, localBasis2_zero_neg hq]
      have hsq : Real.sqrt (-q) * Real.sqrt (-q) = -q := Real.mul_self_sqrt (by linarith)
      calc
        Real.sqrt (-q) * (-Real.sqrt (-q) * Real.sin (y * Real.sqrt (-q)))
            = -(Real.sqrt (-q) * Real.sqrt (-q)) * Real.sin (y * Real.sqrt (-q)) := by ring
        _ = (0 * y + q) * Real.sin (y * Real.sqrt (-q)) := by rw [hsq]; ring
    · rw [show localBasis2 0 0 = id from funext localBasis2_zero_zero]
      simp
    · have heq : localBasis2 0 q = fun t ↦ Real.exp (-t * Real.sqrt q) :=
        funext (localBasis2_zero_pos hq)
      have hd1 : deriv (localBasis2 0 q) = fun t ↦ -Real.sqrt q * Real.exp (-t * Real.sqrt q) :=
        funext fun t ↦ by rw [heq]; exact (hasDerivAt_exp_neg_mul (Real.sqrt q) t).deriv
      have hd2 := ((hasDerivAt_exp_neg_mul (Real.sqrt q) y).const_mul (-Real.sqrt q)).deriv
      rw [hd1, hd2, localBasis2_zero_pos hq]
      have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq.le
      calc
        -Real.sqrt q * (-Real.sqrt q * Real.exp (-y * Real.sqrt q))
            = Real.sqrt q * Real.sqrt q * Real.exp (-y * Real.sqrt q) := by ring
        _ = (0 * y + q) * Real.exp (-y * Real.sqrt q) := by rw [hsq]; ring
  · rw [show localBasis2 p q = fun t ↦ Real.airyBi ((p * t + q) / realCbrt p ^ 2) from
      funext (localBasis2_ne_zero hp q)]
    exact deriv_deriv_comp_airy Real.differentiable_airyBi differentiable_deriv_airyBi
      Real.deriv_deriv_airyBi hp q y

private lemma differentiable_localBasis1 (p q : ℝ) : Differentiable ℝ (localBasis1 p q) :=
  (contDiff_localBasis1 p q).differentiable (by simp)

private lemma differentiable_deriv_localBasis1 (p q : ℝ) :
    Differentiable ℝ (deriv (localBasis1 p q)) :=
  ((contDiff_localBasis1 p q).of_le le_top).differentiable_deriv_two

private lemma differentiable_localBasis2 (p q : ℝ) : Differentiable ℝ (localBasis2 p q) :=
  (contDiff_localBasis2 p q).differentiable (by simp)

private lemma differentiable_deriv_localBasis2 (p q : ℝ) :
    Differentiable ℝ (deriv (localBasis2 p q)) :=
  ((contDiff_localBasis2 p q).of_le le_top).differentiable_deriv_two

/-- The Wronskian `localBasis1 p q y * deriv (localBasis2 p q) y - deriv (localBasis1 p q) y *
localBasis2 p q y` equals the nonzero constant `localWronskianConst p q` for all `y : ℝ`. -/
theorem wronskian_localBasis (p q y : ℝ) :
    localBasis1 p q y * deriv (localBasis2 p q) y -
        deriv (localBasis1 p q) y * localBasis2 p q y =
      localWronskianConst p q := by
  have hconst := TauCeti.wronskian_eq_of_hasDerivAt
    (q := fun t ↦ p * t + q)
    (fun t ↦ (differentiable_localBasis2 p q t).hasDerivAt)
    (fun t ↦ by
      rw [← deriv_deriv_localBasis2 p q t]
      exact (differentiable_deriv_localBasis2 p q t).hasDerivAt)
    (fun t ↦ (differentiable_localBasis1 p q t).hasDerivAt)
    (fun t ↦ by
      rw [← deriv_deriv_localBasis1 p q t]
      exact (differentiable_deriv_localBasis1 p q t).hasDerivAt) y 0
  rw [mul_comm (localBasis2 p q y) _, mul_comm (localBasis2 p q 0) _] at hconst
  rw [hconst]
  by_cases hp : p = 0
  · subst hp
    rcases lt_trichotomy q 0 with hq | rfl | hq
    · have h1 : localBasis1 0 q = fun t ↦ Real.cos (t * Real.sqrt (-q)) :=
        funext (localBasis1_zero_neg hq)
      have h2 : localBasis2 0 q = fun t ↦ Real.sin (t * Real.sqrt (-q)) :=
        funext (localBasis2_zero_neg hq)
      have hd1 : deriv (localBasis1 0 q) 0 = 0 := by
        rw [h1, (hasDerivAt_cos_mul (Real.sqrt (-q)) 0).deriv]; simp
      have hd2 : deriv (localBasis2 0 q) 0 = Real.sqrt (-q) := by
        rw [h2, (hasDerivAt_sin_mul (Real.sqrt (-q)) 0).deriv]; simp
      rw [localBasis1_zero_neg hq, localBasis2_zero_neg hq, hd1, hd2]
      simp [localWronskianConst_def, hq.ne, not_lt.mpr hq.le]
    · rw [show localBasis1 0 0 = fun _ ↦ (1 : ℝ) from funext localBasis1_zero_zero,
        show localBasis2 0 0 = id from funext localBasis2_zero_zero]
      simp [localWronskianConst_def]
    · have h1 : localBasis1 0 q = fun t ↦ Real.exp (t * Real.sqrt q) :=
        funext (localBasis1_zero_pos hq)
      have h2 : localBasis2 0 q = fun t ↦ Real.exp (-t * Real.sqrt q) :=
        funext (localBasis2_zero_pos hq)
      have hd1 : deriv (localBasis1 0 q) 0 = Real.sqrt q := by
        rw [h1, (hasDerivAt_exp_mul (Real.sqrt q) 0).deriv]; simp
      have hd2 : deriv (localBasis2 0 q) 0 = -Real.sqrt q := by
        rw [h2, (hasDerivAt_exp_neg_mul (Real.sqrt q) 0).deriv]; simp
      rw [localBasis1_zero_pos hq, localBasis2_zero_pos hq, hd1, hd2]
      simp only [zero_mul, Real.exp_zero, neg_zero, localWronskianConst_def, ↓reduceIte, hq.ne',
        hq]
      ring
  · set r : ℝ := realCbrt p
    have hslope : p / r ^ 2 = r := div_realCbrt_sq hp
    have h1 : localBasis1 p q = fun t ↦ Real.airyAi (r * t + q / r ^ 2) := by
      ext t; rw [localBasis1_ne_zero hp, add_div, mul_div_right_comm, hslope]
    have h2 : localBasis2 p q = fun t ↦ Real.airyBi (r * t + q / r ^ 2) := by
      ext t; rw [localBasis2_ne_zero hp, add_div, mul_div_right_comm, hslope]
    have hd1 : deriv (localBasis1 p q) 0 = r * deriv Real.airyAi (q / r ^ 2) := by
      rw [h1]; simpa using (deriv_comp_affine Real.differentiable_airyAi r (q / r ^ 2) 0).deriv
    have hd2 : deriv (localBasis2 p q) 0 = r * deriv Real.airyBi (q / r ^ 2) := by
      rw [h2]; simpa using (deriv_comp_affine Real.differentiable_airyBi r (q / r ^ 2) 0).deriv
    rw [hd1, hd2, h1, h2]
    simp only [mul_zero, zero_add]
    have hW := Real.wronskian_airyAi_airyBi (q / r ^ 2)
    have hEq : Real.airyAi (q / r ^ 2) * (r * deriv Real.airyBi (q / r ^ 2)) -
        r * deriv Real.airyAi (q / r ^ 2) * Real.airyBi (q / r ^ 2) =
        r * (Real.airyAi (q / r ^ 2) * deriv Real.airyBi (q / r ^ 2) -
          deriv Real.airyAi (q / r ^ 2) * Real.airyBi (q / r ^ 2)) := by ring
    rw [hEq, hW, localWronskianConst_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h hp, div_eq_mul_inv]

/-- The Wronskian of `localBasis1 p q` and `localBasis2 p q` is nonzero at every point `y`. -/
theorem wronskian_localBasis_ne_zero (p q y : ℝ) :
    localBasis1 p q y * deriv (localBasis2 p q) y -
        deriv (localBasis1 p q) y * localBasis2 p q y ≠ 0 := by
  rw [wronskian_localBasis]
  exact localWronskianConst_ne_zero p q

private lemma eq_zero_of_mul_localBasis_add_eq_zero_at {p q a c₁ c₂ : ℝ}
    (h : (fun y ↦ c₁ * localBasis1 p q y + c₂ * localBasis2 p q y) =ᶠ[𝓝 a] 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have h0 : c₁ * localBasis1 p q a + c₂ * localBasis2 p q a = 0 := h.self_of_nhds
  have hder : c₁ * deriv (localBasis1 p q) a + c₂ * deriv (localBasis2 p q) a = 0 := by
    have hd := ((((differentiable_localBasis1 p q a).hasDerivAt.const_mul c₁).add
      ((differentiable_localBasis2 p q a).hasDerivAt.const_mul c₂))).deriv
    change deriv (fun y ↦ c₁ * localBasis1 p q y + c₂ * localBasis2 p q y) a = _ at hd
    rw [h.deriv_eq, Pi.zero_def, deriv_const] at hd
    exact hd.symm
  have hW := wronskian_localBasis_ne_zero p q a
  have hc1 : c₁ * (localBasis1 p q a * deriv (localBasis2 p q) a -
      deriv (localBasis1 p q) a * localBasis2 p q a) = 0 := by
    linear_combination deriv (localBasis2 p q) a * h0 - localBasis2 p q a * hder
  have hc2 : c₂ * (localBasis1 p q a * deriv (localBasis2 p q) a -
      deriv (localBasis1 p q) a * localBasis2 p q a) = 0 := by
    linear_combination localBasis1 p q a * hder - deriv (localBasis1 p q) a * h0
  exact ⟨(mul_eq_zero.mp hc1).resolve_right hW, (mul_eq_zero.mp hc2).resolve_right hW⟩

/-- `localBasis1 p q` and `localBasis2 p q` are `ℝ`-linearly independent in `ℝ → ℝ`. -/
theorem linearIndependent_localBasis (p q : ℝ) :
    LinearIndependent ℝ ![localBasis1 p q, localBasis2 p q] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨hc0, hc1⟩ := eq_zero_of_mul_localBasis_add_eq_zero_at (p := p) (q := q) (a := 0)
    (Eventually.of_forall fun y ↦ by simpa [Fin.sum_univ_two] using congr_fun hc y)
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

/-- **1D local basis completeness on `(y₀, y₁)`**: every twice-differentiable solution `u` of
`u''(y) = (p * y + q) * u(y)` on `(y₀, y₁)` has a unique coordinate representation
`u y = c.1 * localBasis1 p q y + c.2 * localBasis2 p q y` on `(y₀, y₁)`. -/
theorem existsUnique_localBasis_of_deriv_deriv_eq_on_Ioo {y₀ y₁ p q : ℝ} {u : ℝ → ℝ}
    (hy : y₀ < y₁)
    (hode : ∀ y ∈ Set.Ioo y₀ y₁,
      DifferentiableAt ℝ u y ∧ DifferentiableAt ℝ (deriv u) y ∧
        deriv (deriv u) y = (p * y + q) * u y) :
    ∃! c : ℝ × ℝ, ∀ y ∈ Set.Ioo y₀ y₁,
      u y = c.1 * localBasis1 p q y + c.2 * localBasis2 p q y := by
  set a : ℝ := (y₀ + y₁) / 2
  have ha : a ∈ Set.Ioo y₀ y₁ := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  let u₁ := localBasis1 p q
  let u₂ := localBasis2 p q
  let W₀ := localWronskianConst p q
  have hW₀ : W₀ ≠ 0 := localWronskianConst_ne_zero p q
  let W₁ : ℝ → ℝ := fun y ↦ u y * deriv u₂ y - deriv u y * u₂ y
  let W₂ : ℝ → ℝ := fun y ↦ u₁ y * deriv u y - deriv u₁ y * u y
  have hW₁_const : ∀ y ∈ Set.Ioo y₀ y₁, W₁ y = W₁ a := fun y hy_mem ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (((hode t ht).1.mul (differentiable_deriv_localBasis2 p q t)).sub
        ((hode t ht).2.1.mul (differentiable_localBasis2 p q t))).differentiableWithinAt)
      (fun t ht ↦ (((hode t ht).1.hasDerivAt.mul
          (differentiable_deriv_localBasis2 p q t).hasDerivAt).sub
        ((hode t ht).2.1.hasDerivAt.mul
          (differentiable_localBasis2 p q t).hasDerivAt)).congr_deriv (by
        change deriv u t * deriv u₂ t + u t * deriv (deriv u₂) t -
          (deriv (deriv u) t * u₂ t + deriv u t * deriv u₂ t) = 0
        rw [(hode t ht).2.2, deriv_deriv_localBasis2 p q t]
        ring) |>.deriv)
      hy_mem ha
  have hW₂_const : ∀ y ∈ Set.Ioo y₀ y₁, W₂ y = W₂ a := fun y hy_mem ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (((differentiable_localBasis1 p q t).mul (hode t ht).2.1).sub
        ((differentiable_deriv_localBasis1 p q t).mul (hode t ht).1)).differentiableWithinAt)
      (fun t ht ↦ (((differentiable_localBasis1 p q t).hasDerivAt.mul
          (hode t ht).2.1.hasDerivAt).sub
        ((differentiable_deriv_localBasis1 p q t).hasDerivAt.mul
          (hode t ht).1.hasDerivAt)).congr_deriv (by
        change deriv u₁ t * deriv u t + u₁ t * deriv (deriv u) t -
          (deriv (deriv u₁) t * u t + deriv u₁ t * deriv u t) = 0
        rw [(hode t ht).2.2, deriv_deriv_localBasis1 p q t]
        ring) |>.deriv)
      hy_mem ha
  have hu_rep : ∀ y ∈ Set.Ioo y₀ y₁, u y = (W₁ a / W₀) * u₁ y + (W₂ a / W₀) * u₂ y :=
    fun y hy_mem ↦ by
      have h1 := hW₁_const y hy_mem
      have h2 := hW₂_const y hy_mem
      have hW := wronskian_localBasis p q y
      change u₁ y * deriv u₂ y - deriv u₁ y * u₂ y = W₀ at hW
      rw [← h1, ← h2]
      dsimp only [W₁, W₂, u₁, u₂, W₀] at *
      field_simp [hW₀]
      linear_combination -u y * hW
  refine ⟨(W₁ a / W₀, W₂ a / W₀), hu_rep, fun ⟨c₁, c₂⟩ hc ↦ ?_⟩
  have hnhds : (fun y ↦ (c₁ - W₁ a / W₀) * u₁ y + (c₂ - W₂ a / W₀) * u₂ y) =ᶠ[𝓝 a] 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with y hy_mem
    have h1 := hu_rep y hy_mem
    have hc_eq := hc y hy_mem
    change (c₁ - W₁ a / W₀) * u₁ y + (c₂ - W₂ a / W₀) * u₂ y = 0
    linarith
  obtain ⟨h1, h2⟩ := eq_zero_of_mul_localBasis_add_eq_zero_at hnhds
  exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)

/-! ### 3. One-Dimensional Local Green's Function and Reconstruction -/

/-- Fundamental solution vanishing at the left endpoint `y₀` with unit slope `deriv = 1` at `y₀`.
-/
def leftFundSol (y₀ p q y : ℝ) : ℝ :=
  (localBasis1 p q y₀ * localBasis2 p q y - localBasis2 p q y₀ * localBasis1 p q y) /
    localWronskianConst p q

/-- Definitional unfolding of `leftFundSol`. -/
theorem leftFundSol_def (y₀ p q y : ℝ) :
    leftFundSol y₀ p q y =
      (localBasis1 p q y₀ * localBasis2 p q y - localBasis2 p q y₀ * localBasis1 p q y) /
        localWronskianConst p q := rfl

/-- Fundamental solution vanishing at the right endpoint `y₁` with unit slope `deriv = 1` at `y₁`.
-/
def rightFundSol (y₁ p q y : ℝ) : ℝ :=
  (localBasis1 p q y₁ * localBasis2 p q y - localBasis2 p q y₁ * localBasis1 p q y) /
    localWronskianConst p q

/-- Definitional unfolding of `rightFundSol`. -/
theorem rightFundSol_def (y₁ p q y : ℝ) :
    rightFundSol y₁ p q y =
      (localBasis1 p q y₁ * localBasis2 p q y - localBasis2 p q y₁ * localBasis1 p q y) /
        localWronskianConst p q := rfl

private lemma rightFundSol_eq_leftFundSol (y₁ p q : ℝ) :
    rightFundSol y₁ p q = leftFundSol y₁ p q := rfl

@[simp]
theorem leftFundSol_left (y₀ p q : ℝ) : leftFundSol y₀ p q y₀ = 0 := by
  simp [leftFundSol_def, mul_comm]

@[simp]
theorem rightFundSol_right (y₁ p q : ℝ) : rightFundSol y₁ p q y₁ = 0 := by
  simp [rightFundSol_def, mul_comm]

/-- `leftFundSol y₀ p q` is smooth (`ContDiff ℝ ⊤`) on `ℝ`. -/
theorem contDiff_leftFundSol (y₀ p q : ℝ) : ContDiff ℝ ⊤ (leftFundSol y₀ p q) :=
  (((contDiff_const.mul (contDiff_localBasis2 p q)).sub
    (contDiff_const.mul (contDiff_localBasis1 p q))).div_const _)

/-- `rightFundSol y₁ p q` is smooth (`ContDiff ℝ ⊤`) on `ℝ`. -/
theorem contDiff_rightFundSol (y₁ p q : ℝ) : ContDiff ℝ ⊤ (rightFundSol y₁ p q) :=
  contDiff_leftFundSol y₁ p q

private lemma hasDerivAt_leftFundSol (y₀ p q y : ℝ) :
    HasDerivAt (leftFundSol y₀ p q)
      ((localBasis1 p q y₀ * deriv (localBasis2 p q) y -
          localBasis2 p q y₀ * deriv (localBasis1 p q) y) /
        localWronskianConst p q) y :=
  ((((differentiable_localBasis2 p q y).hasDerivAt.const_mul _).sub
    ((differentiable_localBasis1 p q y).hasDerivAt.const_mul _)).div_const _)

@[simp]
theorem deriv_leftFundSol_left (y₀ p q : ℝ) : deriv (leftFundSol y₀ p q) y₀ = 1 := by
  rw [(hasDerivAt_leftFundSol y₀ p q y₀).deriv]
  have hW := wronskian_localBasis p q y₀
  have hWne : localWronskianConst p q ≠ 0 := localWronskianConst_ne_zero p q
  rw [show localBasis1 p q y₀ * deriv (localBasis2 p q) y₀ -
      localBasis2 p q y₀ * deriv (localBasis1 p q) y₀ =
      localBasis1 p q y₀ * deriv (localBasis2 p q) y₀ -
      deriv (localBasis1 p q) y₀ * localBasis2 p q y₀ by ring, hW, div_self hWne]

@[simp]
theorem deriv_rightFundSol_right (y₁ p q : ℝ) : deriv (rightFundSol y₁ p q) y₁ = 1 := by
  rw [rightFundSol_eq_leftFundSol]
  exact deriv_leftFundSol_left y₁ p q

/-- `leftFundSol y₀ p q` satisfies `u''(y) = (p * y + q) * u(y)` everywhere on `ℝ`. -/
theorem deriv_deriv_leftFundSol (y₀ p q y : ℝ) :
    deriv (deriv (leftFundSol y₀ p q)) y = (p * y + q) * leftFundSol y₀ p q y := by
  have hd1 : deriv (leftFundSol y₀ p q) = fun t ↦
      (localBasis1 p q y₀ * deriv (localBasis2 p q) t -
        localBasis2 p q y₀ * deriv (localBasis1 p q) t) /
      localWronskianConst p q :=
    funext fun t ↦ (hasDerivAt_leftFundSol y₀ p q t).deriv
  have hd2 : HasDerivAt (fun t ↦
      (localBasis1 p q y₀ * deriv (localBasis2 p q) t -
        localBasis2 p q y₀ * deriv (localBasis1 p q) t) /
      localWronskianConst p q)
      ((localBasis1 p q y₀ * deriv (deriv (localBasis2 p q)) y -
        localBasis2 p q y₀ * deriv (deriv (localBasis1 p q)) y) /
      localWronskianConst p q) y :=
    (((differentiable_deriv_localBasis2 p q y).hasDerivAt.const_mul
      (localBasis1 p q y₀)).sub
      ((differentiable_deriv_localBasis1 p q y).hasDerivAt.const_mul
        (localBasis2 p q y₀))).div_const (localWronskianConst p q)
  rw [hd1, hd2.deriv, deriv_deriv_localBasis1, deriv_deriv_localBasis2, leftFundSol_def]
  ring

/-- `rightFundSol y₁ p q` satisfies `u''(y) = (p * y + q) * u(y)` everywhere on `ℝ`. -/
theorem deriv_deriv_rightFundSol (y₁ p q y : ℝ) :
    deriv (deriv (rightFundSol y₁ p q)) y = (p * y + q) * rightFundSol y₁ p q y := by
  rw [rightFundSol_eq_leftFundSol]
  exact deriv_deriv_leftFundSol y₁ p q y

private lemma differentiable_leftFundSol (y₀ p q : ℝ) : Differentiable ℝ (leftFundSol y₀ p q) :=
  (contDiff_leftFundSol y₀ p q).differentiable (by simp)

private lemma differentiable_deriv_leftFundSol (y₀ p q : ℝ) :
    Differentiable ℝ (deriv (leftFundSol y₀ p q)) :=
  ((contDiff_leftFundSol y₀ p q).of_le le_top).differentiable_deriv_two

private lemma differentiable_rightFundSol (y₁ p q : ℝ) : Differentiable ℝ (rightFundSol y₁ p q) :=
  differentiable_leftFundSol y₁ p q

private lemma differentiable_deriv_rightFundSol (y₁ p q : ℝ) :
    Differentiable ℝ (deriv (rightFundSol y₁ p q)) :=
  differentiable_deriv_leftFundSol y₁ p q

/-- The Wronskian of `leftFundSol y₀ p q` and `rightFundSol y₁ p q` is identically equal to
`leftFundSol y₀ p q y₁`. -/
theorem wronskian_leftFundSol_rightFundSol (y₀ y₁ p q y : ℝ) :
    leftFundSol y₀ p q y * deriv (rightFundSol y₁ p q) y -
        deriv (leftFundSol y₀ p q) y * rightFundSol y₁ p q y =
      leftFundSol y₀ p q y₁ := by
  have hconst := TauCeti.wronskian_eq_of_hasDerivAt
    (q := fun t ↦ p * t + q)
    (fun t ↦ (differentiable_rightFundSol y₁ p q t).hasDerivAt)
    (fun t ↦ by
      rw [← deriv_deriv_rightFundSol y₁ p q t]
      exact (differentiable_deriv_rightFundSol y₁ p q t).hasDerivAt)
    (fun t ↦ (differentiable_leftFundSol y₀ p q t).hasDerivAt)
    (fun t ↦ by
      rw [← deriv_deriv_leftFundSol y₀ p q t]
      exact (differentiable_deriv_leftFundSol y₀ p q t).hasDerivAt) y y₁
  rw [mul_comm (rightFundSol y₁ p q y) _, mul_comm (rightFundSol y₁ p q y₁) _] at hconst
  rw [hconst, rightFundSol_right, deriv_rightFundSol_right]
  ring

/-- **Positivity of `leftFundSol y₀ p q y₁` via energy integration**: when `y₀ < y₁` and
`p * y + q ≥ 0` on `[y₀, y₁]`, the Dirichlet denominator `leftFundSol y₀ p q y₁` is strictly
positive. -/
theorem leftFundSol_right_pos {y₀ y₁ p q : ℝ} (hy : y₀ < y₁)
    (hc : ∀ y ∈ Set.Icc y₀ y₁, 0 ≤ p * y + q) : 0 < leftFundSol y₀ p q y₁ := by
  let φ : ℝ → ℝ := leftFundSol y₀ p q
  let φ' : ℝ → ℝ := deriv φ
  let E : ℝ → ℝ := fun t ↦ φ t * φ' t
  let g : ℝ → ℝ := fun t ↦ φ' t ^ 2 + (p * t + q) * φ t ^ 2
  have hφ : Differentiable ℝ φ := differentiable_leftFundSol y₀ p q
  have hφ' : Differentiable ℝ φ' := differentiable_deriv_leftFundSol y₀ p q
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (g t) t := fun t ↦ by
    have hd := (hφ t).hasDerivAt.mul (hφ' t).hasDerivAt
    exact hd.congr_deriv (by
      change φ' t * φ' t + φ t * deriv (deriv φ) t = g t
      rw [deriv_deriv_leftFundSol]
      dsimp only [g]
      ring)
  have hg_cont : Continuous g :=
    (hφ'.continuous.pow 2).add
      (((continuous_const.mul continuous_id).add continuous_const).mul (hφ.continuous.pow 2))
  have hE_pos : ∀ y ∈ Set.Ioc y₀ y₁, 0 < E y := fun y hy_mem ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y₀) (b := y)
      (fun t _ ↦ hE_deriv t) (hg_cont.intervalIntegrable y₀ y)
    have hE0 : E y₀ = 0 := by simp [E, φ]
    rw [hE0, sub_zero] at hftc
    rw [← hftc]
    refine intervalIntegral.integral_pos hy_mem.1 hg_cont.continuousOn (fun t ht ↦ ?_)
      ⟨y₀, left_mem_Icc.mpr hy_mem.1.le, ?_⟩
    · have htc : 0 ≤ p * t + q := hc t ⟨ht.1.le, ht.2.trans hy_mem.2⟩
      have hsq1 : 0 ≤ φ' t ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ φ t ^ 2 := sq_nonneg _
      nlinarith
    · have hφ0' : φ' y₀ = 1 := deriv_leftFundSol_left y₀ p q
      have hφ0 : φ y₀ = 0 := leftFundSol_left y₀ p q
      simp [g, hφ0', hφ0]
  have hslope : Tendsto (fun t ↦ (t - y₀)⁻¹ * (φ t - φ y₀)) (𝓝[>] y₀) (𝓝 1) := by
    have hd : HasDerivAt φ 1 y₀ := by
      rw [← deriv_leftFundSol_left y₀ p q]
      exact (hφ y₀).hasDerivAt
    exact (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono _ (fun t ht ↦ ne_of_gt ht))
  have hpos_ev : ∀ᶠ t in 𝓝[>] y₀, 0 < φ t := by
    have hhalf : ∀ᶠ t in 𝓝[>] y₀, (1 / 2 : ℝ) < (t - y₀)⁻¹ * (φ t - φ y₀) :=
      hslope.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hhalf, self_mem_nhdsWithin] with t ht_lt ht_gt
    have ht0 : 0 < t - y₀ := sub_pos.mpr ht_gt
    have hφ0 : φ y₀ = 0 := leftFundSol_left y₀ p q
    rw [hφ0, sub_zero] at ht_lt
    have hmul := mul_pos ht0 (lt_trans (by norm_num) ht_lt)
    rwa [mul_inv_cancel_left₀ ht0.ne'] at hmul
  obtain ⟨y_star, hy_pos, hy_mem⟩ := (hpos_ev.and (Ioc_mem_nhdsGT hy)).exists
  by_contra hle
  push Not at hle
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (φ y₁) (φ y_star) := ⟨hle, hy_pos.le⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hy_mem.2
    (hφ.continuous.continuousOn) hzero_mem
  have hc_pos := hE_pos c ⟨lt_of_lt_of_le hy_mem.1 hc_mem.1, hc_mem.2⟩
  simp [E, hc_eq] at hc_pos

/-- Local Green's function `G(y, s)` on `[y₀, y₁]` for the 1D operator `-u'' + (p * y + q) * u`:
`leftFundSol y₀ p q s * rightFundSol y₁ p q y / (-(leftFundSol y₀ p q y₁))` for `s ≤ y`, and
`leftFundSol y₀ p q y * rightFundSol y₁ p q s / (-(leftFundSol y₀ p q y₁))` for `y < s`. -/
def localGreensFn (y₀ y₁ p q y s : ℝ) : ℝ :=
  (if s ≤ y then leftFundSol y₀ p q s * rightFundSol y₁ p q y
    else leftFundSol y₀ p q y * rightFundSol y₁ p q s) / (-(leftFundSol y₀ p q y₁))

/-- Definitional unfolding of `localGreensFn`. -/
theorem localGreensFn_def (y₀ y₁ p q y s : ℝ) :
    localGreensFn y₀ y₁ p q y s =
      (if s ≤ y then leftFundSol y₀ p q s * rightFundSol y₁ p q y
        else leftFundSol y₀ p q y * rightFundSol y₁ p q s) / (-(leftFundSol y₀ p q y₁)) := rfl

/-- Symmetry of the 1D local Green's function: `G(y, s) = G(s, y)`. -/
theorem localGreensFn_symm (y₀ y₁ p q y s : ℝ) :
    localGreensFn y₀ y₁ p q y s = localGreensFn y₀ y₁ p q s y := by
  simp only [localGreensFn_def]
  rcases lt_trichotomy s y with hlt | rfl | hgt
  · simp [hlt.le, not_le.mpr hlt]
  · simp
  · simp [not_le.mpr hgt, hgt.le]

/-- Boundary vanishing of `localGreensFn` at `y = y₀` for all `s ≥ y₀`. -/
theorem localGreensFn_left {y₀ y₁ p q s : ℝ} (hs : y₀ ≤ s) :
    localGreensFn y₀ y₁ p q y₀ s = 0 := by
  simp only [localGreensFn_def]
  rcases eq_or_lt_of_le hs with rfl | hlt
  · simp
  · simp [not_le.mpr hlt]

/-- Boundary vanishing of `localGreensFn` at `y = y₁` for all `s ≤ y₁`. -/
theorem localGreensFn_right {y₀ y₁ p q s : ℝ} (hs : s ≤ y₁) :
    localGreensFn y₀ y₁ p q y₁ s = 0 := by
  simp [localGreensFn_def, hs]

/-- Particular Green-integral solution `∫ s in y₀..y₁, F s * localGreensFn y₀ y₁ p q y s` on
`[y₀, y₁]`. -/
def localParticular (y₀ y₁ p q : ℝ) (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ s in y₀..y₁, F s * localGreensFn y₀ y₁ p q y s

/-- Definitional unfolding of `localParticular`. -/
theorem localParticular_def (y₀ y₁ p q : ℝ) (F : ℝ → ℝ) (y : ℝ) :
    localParticular y₀ y₁ p q F y = ∫ s in y₀..y₁, F s * localGreensFn y₀ y₁ p q y s := rfl

/-- 1D local solution reconstruction via local basis functions and Green-integral particular
solution: `α * localBasis1 p q y + β * localBasis2 p q y + localParticular y₀ y₁ p q F y`. -/
def localReconstruct1D (y₀ y₁ p q α β : ℝ) (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  α * localBasis1 p q y + β * localBasis2 p q y + localParticular y₀ y₁ p q F y

/-- Definitional unfolding of `localReconstruct1D`. -/
theorem localReconstruct1D_def (y₀ y₁ p q α β : ℝ) (F : ℝ → ℝ) (y : ℝ) :
    localReconstruct1D y₀ y₁ p q α β F y =
      α * localBasis1 p q y + β * localBasis2 p q y + localParticular y₀ y₁ p q F y := rfl

/-- `localParticular` vanishes at the left endpoint `y₀` whenever `y₀ ≤ y₁`. -/
theorem localParticular_left {y₀ y₁ p q : ℝ} {F : ℝ → ℝ} (hy : y₀ ≤ y₁) :
    localParticular y₀ y₁ p q F y₀ = 0 := by
  rw [localParticular_def]
  have hzero : ∫ s in y₀..y₁, F s * localGreensFn y₀ y₁ p q y₀ s = ∫ _ in y₀..y₁, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hy] at hs
    rw [localGreensFn_left hs.1, mul_zero]
  rw [hzero, intervalIntegral.integral_zero]

/-- `localParticular` vanishes at the right endpoint `y₁` whenever `y₀ ≤ y₁`. -/
theorem localParticular_right {y₀ y₁ p q : ℝ} {F : ℝ → ℝ} (hy : y₀ ≤ y₁) :
    localParticular y₀ y₁ p q F y₁ = 0 := by
  rw [localParticular_def]
  have hzero : ∫ s in y₀..y₁, F s * localGreensFn y₀ y₁ p q y₁ s = ∫ _ in y₀..y₁, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hy] at hs
    rw [localGreensFn_right hs.2, mul_zero]
  rw [hzero, intervalIntegral.integral_zero]

private lemma continuous_localGreensFn_snd (y₀ y₁ p q y : ℝ) :
    Continuous (fun s ↦ localGreensFn y₀ y₁ p q y s) := by
  simp_rw [localGreensFn_def]
  refine Continuous.div_const ?_ _
  refine Continuous.if_le ?_ ?_ continuous_id continuous_const fun s hs ↦ ?_
  · exact (differentiable_leftFundSol y₀ p q).continuous.mul continuous_const
  · exact continuous_const.mul (differentiable_rightFundSol y₁ p q).continuous
  · rw [hs]

private lemma localParticular_eq_split {y₀ y₁ p q : ℝ} {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc y₀ y₁)) {y : ℝ} (hy_mem : y ∈ Set.Icc y₀ y₁) :
    localParticular y₀ y₁ p q F y =
      (-(rightFundSol y₁ p q y * ∫ s in y₀..y, F s * leftFundSol y₀ p q s) -
        leftFundSol y₀ p q y * ∫ s in y..y₁, F s * rightFundSol y₁ p q s) /
        leftFundSol y₀ p q y₁ := by
  let φ := leftFundSol y₀ p q
  let ψ := rightFundSol y₁ p q
  let D := φ y₁
  let g : ℝ → ℝ := fun s ↦ F s * localGreensFn y₀ y₁ p q y s
  have hg_cont : ContinuousOn g (Set.Icc y₀ y₁) :=
    hF.mul (continuous_localGreensFn_snd y₀ y₁ p q y).continuousOn
  have hg₁ : IntervalIntegrable g volume y₀ y :=
    (hg_cont.mono (uIcc_of_le hy_mem.1 ▸ Set.Icc_subset_Icc_right hy_mem.2)).intervalIntegrable
  have hg₂ : IntervalIntegrable g volume y y₁ :=
    (hg_cont.mono (uIcc_of_le hy_mem.2 ▸ Set.Icc_subset_Icc_left hy_mem.1)).intervalIntegrable
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hg₁ hg₂).symm
  have hleft : ∫ s in y₀..y, g s = -(ψ y / D) * ∫ s in y₀..y, F s * φ s := by
    calc
      ∫ s in y₀..y, g s = ∫ s in y₀..y, -(ψ y / D) * (F s * φ s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hy_mem.1] at hs
        dsimp only [g]
        rw [localGreensFn_def, ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]
        ring
      _ = -(ψ y / D) * ∫ s in y₀..y, F s * φ s :=
        intervalIntegral.integral_const_mul _ _
  have hright : ∫ s in y..y₁, g s = -(φ y / D) * ∫ s in y..y₁, F s * ψ s := by
    calc
      ∫ s in y..y₁, g s = ∫ s in y..y₁, -(φ y / D) * (F s * ψ s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hy_mem.2] at hs
        dsimp only [g]
        rw [localGreensFn_def]
        rcases eq_or_lt_of_le hs.1 with rfl | hlt
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
          change F y * (φ y * ψ y / -D) = -(φ y / D) * (F y * ψ y)
          ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]
          ring
      _ = -(φ y / D) * ∫ s in y..y₁, F s * ψ s :=
        intervalIntegral.integral_const_mul _ _
  rw [localParticular_def]
  change ∫ s in y₀..y₁, g s = _
  rw [hsplit, hleft, hright]
  ring

private lemma continuousOn_leftIntegral {y₀ y₁ p q : ℝ} {F : ℝ → ℝ} (hy : y₀ ≤ y₁)
    (hF : ContinuousOn F (Set.Icc y₀ y₁)) :
    ContinuousOn (fun y ↦ ∫ s in y₀..y, F s * leftFundSol y₀ p q s) (Set.Icc y₀ y₁) := by
  have hint : IntegrableOn (fun s ↦ F s * leftFundSol y₀ p q s) (Set.uIcc y₀ y₁) volume := by
    rw [uIcc_of_le hy]
    exact (hF.mul (differentiable_leftFundSol y₀ p q).continuous.continuousOn).integrableOn_Icc
  exact uIcc_of_le hy ▸ intervalIntegral.continuousOn_primitive_interval hint

private lemma continuousOn_rightIntegral {y₀ y₁ p q : ℝ} {F : ℝ → ℝ} (hy : y₀ ≤ y₁)
    (hF : ContinuousOn F (Set.Icc y₀ y₁)) :
    ContinuousOn (fun y ↦ ∫ s in y..y₁, F s * rightFundSol y₁ p q s) (Set.Icc y₀ y₁) := by
  have hint : IntegrableOn (fun s ↦ F s * rightFundSol y₁ p q s) (Set.uIcc y₀ y₁) volume := by
    rw [uIcc_of_le hy]
    exact (hF.mul (differentiable_rightFundSol y₁ p q).continuous.continuousOn).integrableOn_Icc
  exact uIcc_of_le hy ▸ intervalIntegral.continuousOn_primitive_interval_left hint

/-- Continuity of `localParticular y₀ y₁ p q F` on `[y₀, y₁]`. -/
theorem continuousOn_localParticular {y₀ y₁ p q : ℝ} {F : ℝ → ℝ} (hy : y₀ ≤ y₁)
    (hF : ContinuousOn F (Set.Icc y₀ y₁)) :
    ContinuousOn (localParticular y₀ y₁ p q F) (Set.Icc y₀ y₁) := by
  have hI₁ := continuousOn_leftIntegral (p := p) (q := q) hy hF
  have hI₂ := continuousOn_rightIntegral (p := p) (q := q) hy hF
  have hcomb : ContinuousOn (fun y ↦
      (-(rightFundSol y₁ p q y * ∫ s in y₀..y, F s * leftFundSol y₀ p q s) -
        leftFundSol y₀ p q y * ∫ s in y..y₁, F s * rightFundSol y₁ p q s) /
        leftFundSol y₀ p q y₁) (Set.Icc y₀ y₁) :=
    (((((differentiable_rightFundSol y₁ p q).continuous.continuousOn.mul hI₁).neg).sub
      ((differentiable_leftFundSol y₀ p q).continuous.continuousOn.mul hI₂)).div_const _)
  exact hcomb.congr fun y hy_mem ↦ localParticular_eq_split hF hy_mem

private lemma hasDerivAt_leftIntegral {y₀ y₁ p q : ℝ} {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc y₀ y₁)) {y : ℝ} (hy_mem : y ∈ Set.Ioo y₀ y₁) :
    HasDerivAt (fun t ↦ ∫ s in y₀..t, F s * leftFundSol y₀ p q s)
      (F y * leftFundSol y₀ p q y) y := by
  have hg : ContinuousOn (fun s ↦ F s * leftFundSol y₀ p q s) (Set.Icc y₀ y₁) :=
    hF.mul (differentiable_leftFundSol y₀ p q).continuous.continuousOn
  exact intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (uIcc_of_le hy_mem.1.le ▸ Set.Icc_subset_Icc_right hy_mem.2.le)).intervalIntegrable)
    ((hg.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy_mem)
    (hg.continuousAt (Icc_mem_nhds hy_mem.1 hy_mem.2))

private lemma hasDerivAt_rightIntegral {y₀ y₁ p q : ℝ} {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc y₀ y₁)) {y : ℝ} (hy_mem : y ∈ Set.Ioo y₀ y₁) :
    HasDerivAt (fun t ↦ ∫ s in t..y₁, F s * rightFundSol y₁ p q s)
      (-(F y * rightFundSol y₁ p q y)) y := by
  have hg : ContinuousOn (fun s ↦ F s * rightFundSol y₁ p q s) (Set.Icc y₀ y₁) :=
    hF.mul (differentiable_rightFundSol y₁ p q).continuous.continuousOn
  exact intervalIntegral.integral_hasDerivAt_left
    ((hg.mono (uIcc_of_le hy_mem.2.le ▸ Set.Icc_subset_Icc_left hy_mem.1.le)).intervalIntegrable)
    ((hg.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy_mem)
    (hg.continuousAt (Icc_mem_nhds hy_mem.1 hy_mem.2))

/-- First derivative formula for `localParticular y₀ y₁ p q F` at every interior point
`y ∈ (y₀, y₁)`. -/
theorem hasDerivAt_localParticular {y₀ y₁ p q : ℝ} {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc y₀ y₁)) {y : ℝ} (hy_mem : y ∈ Set.Ioo y₀ y₁) :
    HasDerivAt (localParticular y₀ y₁ p q F)
      ((-(deriv (rightFundSol y₁ p q) y * ∫ s in y₀..y, F s * leftFundSol y₀ p q s) -
          deriv (leftFundSol y₀ p q) y * ∫ s in y..y₁, F s * rightFundSol y₁ p q s) /
        leftFundSol y₀ p q y₁) y := by
  let φ := leftFundSol y₀ p q
  let ψ := rightFundSol y₁ p q
  let I₁ : ℝ → ℝ := fun t ↦ ∫ s in y₀..t, F s * φ s
  let I₂ : ℝ → ℝ := fun t ↦ ∫ s in t..y₁, F s * ψ s
  have hI₁ : HasDerivAt I₁ (F y * φ y) y := hasDerivAt_leftIntegral hF hy_mem
  have hI₂ : HasDerivAt I₂ (-(F y * ψ y)) y := hasDerivAt_rightIntegral hF hy_mem
  have hψ : HasDerivAt ψ (deriv ψ y) y := (differentiable_rightFundSol y₁ p q y).hasDerivAt
  have hφ : HasDerivAt φ (deriv φ y) y := (differentiable_leftFundSol y₀ p q y).hasDerivAt
  have hsplit : HasDerivAt (fun t ↦ (-(ψ t * I₁ t) - φ t * I₂ t) / φ y₁)
      ((-(deriv ψ y * I₁ y) - deriv φ y * I₂ y) / φ y₁) y := by
    refine (((hψ.mul hI₁).neg.sub (hφ.mul hI₂)).div_const (φ y₁)).congr_deriv ?_
    ring
  refine hsplit.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hy_mem] with t ht
  exact localParticular_eq_split hF (Set.Ioo_subset_Icc_self ht)

private lemma hasDerivAt_localParticularDeriv {y₀ y₁ p q : ℝ} {F : ℝ → ℝ} (hy : y₀ < y₁)
    (hc : ∀ y ∈ Set.Icc y₀ y₁, 0 ≤ p * y + q) (hF : ContinuousOn F (Set.Icc y₀ y₁))
    {y : ℝ} (hy_mem : y ∈ Set.Ioo y₀ y₁) :
    HasDerivAt (fun t ↦
        (-(deriv (rightFundSol y₁ p q) t * ∫ s in y₀..t, F s * leftFundSol y₀ p q s) -
          deriv (leftFundSol y₀ p q) t * ∫ s in t..y₁, F s * rightFundSol y₁ p q s) /
        leftFundSol y₀ p q y₁)
      ((p * y + q) * localParticular y₀ y₁ p q F y - F y) y := by
  let φ := leftFundSol y₀ p q
  let ψ := rightFundSol y₁ p q
  let I₁ : ℝ → ℝ := fun t ↦ ∫ s in y₀..t, F s * φ s
  let I₂ : ℝ → ℝ := fun t ↦ ∫ s in t..y₁, F s * ψ s
  have hI₁ : HasDerivAt I₁ (F y * φ y) y := hasDerivAt_leftIntegral hF hy_mem
  have hI₂ : HasDerivAt I₂ (-(F y * ψ y)) y := hasDerivAt_rightIntegral hF hy_mem
  have hψ' : HasDerivAt (deriv ψ) ((p * y + q) * ψ y) y := by
    rw [← deriv_deriv_rightFundSol y₁ p q y]
    exact (differentiable_deriv_rightFundSol y₁ p q y).hasDerivAt
  have hφ' : HasDerivAt (deriv φ) ((p * y + q) * φ y) y := by
    rw [← deriv_deriv_leftFundSol y₀ p q y]
    exact (differentiable_deriv_leftFundSol y₀ p q y).hasDerivAt
  have hD : φ y₁ ≠ 0 := (leftFundSol_right_pos hy hc).ne'
  have hW : φ y * deriv ψ y - deriv φ y * ψ y = φ y₁ :=
    wronskian_leftFundSol_rightFundSol y₀ y₁ p q y
  have hsp : localParticular y₀ y₁ p q F y = (-(ψ y * I₁ y) - φ y * I₂ y) / φ y₁ :=
    localParticular_eq_split hF (Set.Ioo_subset_Icc_self hy_mem)
  refine (((hψ'.mul hI₁).neg.sub (hφ'.mul hI₂)).div_const (φ y₁)).congr_deriv ?_
  rw [hsp]
  field_simp [hD]
  linear_combination -F y * hW

/-- Second-order regularity `ContDiffOn ℝ 2` of `localParticular y₀ y₁ p q F` on `(y₀, y₁)`. -/
theorem contDiffOn_localParticular_two {y₀ y₁ p q : ℝ} {F : ℝ → ℝ} (hy : y₀ < y₁)
    (hc : ∀ y ∈ Set.Icc y₀ y₁, 0 ≤ p * y + q) (hF : ContinuousOn F (Set.Icc y₀ y₁)) :
    ContDiffOn ℝ 2 (localParticular y₀ y₁ p q F) (Set.Ioo y₀ y₁) := by
  let g₁ : ℝ → ℝ := fun t ↦
    (-(deriv (rightFundSol y₁ p q) t * ∫ s in y₀..t, F s * leftFundSol y₀ p q s) -
      deriv (leftFundSol y₀ p q) t * ∫ s in t..y₁, F s * rightFundSol y₁ p q s) /
    leftFundSol y₀ p q y₁
  have hg₁_cont : ContDiffOn ℝ 1 g₁ (Set.Ioo y₀ y₁) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun y hy_mem ↦
      (hasDerivAt_localParticularDeriv hy hc hF hy_mem).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
    have hcont : ContinuousOn (fun y ↦ (p * y + q) * localParticular y₀ y₁ p q F y - F y)
        (Set.Ioo y₀ y₁) :=
      (((continuousOn_const.mul continuousOn_id).add continuousOn_const).mul
        ((continuousOn_localParticular hy.le hF).mono Set.Ioo_subset_Icc_self)).sub
        (hF.mono Set.Ioo_subset_Icc_self)
    exact hcont.congr fun y hy_mem ↦ (hasDerivAt_localParticularDeriv hy hc hF hy_mem).deriv
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun y hy_mem ↦
    (hasDerivAt_localParticular hF hy_mem).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  exact hg₁_cont.congr fun y hy_mem ↦ (hasDerivAt_localParticular hF hy_mem).deriv

/-- `localParticular y₀ y₁ p q F` solves `-u''(y) + (p * y + q) * u(y) = F(y)` on `(y₀, y₁)`. -/
theorem ode_localParticular {y₀ y₁ p q : ℝ} {F : ℝ → ℝ} (hy : y₀ < y₁)
    (hc : ∀ y ∈ Set.Icc y₀ y₁, 0 ≤ p * y + q) (hF : ContinuousOn F (Set.Icc y₀ y₁)) :
    ∀ y ∈ Set.Ioo y₀ y₁,
      -deriv (deriv (localParticular y₀ y₁ p q F)) y +
        (p * y + q) * localParticular y₀ y₁ p q F y = F y := by
  intro y hy_mem
  have hd_eq : deriv (localParticular y₀ y₁ p q F) =ᶠ[𝓝 y] fun t ↦
      (-(deriv (rightFundSol y₁ p q) t * ∫ s in y₀..t, F s * leftFundSol y₀ p q s) -
        deriv (leftFundSol y₀ p q) t * ∫ s in t..y₁, F s * rightFundSol y₁ p q s) /
      leftFundSol y₀ p q y₁ := by
    filter_upwards [isOpen_Ioo.mem_nhds hy_mem] with t ht
    exact (hasDerivAt_localParticular hF ht).deriv
  rw [hd_eq.deriv_eq, (hasDerivAt_localParticularDeriv hy hc hF hy_mem).deriv]
  ring

/-- Continuity of `localReconstruct1D y₀ y₁ p q α β F` on `[y₀, y₁]`. -/
theorem continuousOn_localReconstruct1D {y₀ y₁ p q : ℝ} (α β : ℝ) {F : ℝ → ℝ}
    (hy : y₀ ≤ y₁) (hF : ContinuousOn F (Set.Icc y₀ y₁)) :
    ContinuousOn (localReconstruct1D y₀ y₁ p q α β F) (Set.Icc y₀ y₁) := by
  have h1 : ContinuousOn (fun y ↦ α * localBasis1 p q y) (Set.Icc y₀ y₁) :=
    ((differentiable_localBasis1 p q).continuous.const_mul α).continuousOn
  have h2 : ContinuousOn (fun y ↦ β * localBasis2 p q y) (Set.Icc y₀ y₁) :=
    ((differentiable_localBasis2 p q).continuous.const_mul β).continuousOn
  have heq : localReconstruct1D y₀ y₁ p q α β F = fun y ↦
      α * localBasis1 p q y + β * localBasis2 p q y + localParticular y₀ y₁ p q F y :=
    funext (localReconstruct1D_def y₀ y₁ p q α β F)
  rw [heq]
  exact (h1.add h2).add (continuousOn_localParticular hy hF)

/-- Second-order regularity `ContDiffOn ℝ 2` of `localReconstruct1D y₀ y₁ p q α β F` on
`(y₀, y₁)`. -/
theorem contDiffOn_localReconstruct1D_two {y₀ y₁ p q : ℝ} (α β : ℝ) {F : ℝ → ℝ}
    (hy : y₀ < y₁) (hc : ∀ y ∈ Set.Icc y₀ y₁, 0 ≤ p * y + q)
    (hF : ContinuousOn F (Set.Icc y₀ y₁)) :
    ContDiffOn ℝ 2 (localReconstruct1D y₀ y₁ p q α β F) (Set.Ioo y₀ y₁) := by
  have h1 : ContDiff ℝ 2 (fun y ↦ α * localBasis1 p q y + β * localBasis2 p q y) :=
    (contDiff_const.mul ((contDiff_localBasis1 p q).of_le le_top)).add
      (contDiff_const.mul ((contDiff_localBasis2 p q).of_le le_top))
  have heq : localReconstruct1D y₀ y₁ p q α β F = fun y ↦
      α * localBasis1 p q y + β * localBasis2 p q y + localParticular y₀ y₁ p q F y :=
    funext (localReconstruct1D_def y₀ y₁ p q α β F)
  rw [heq]
  exact h1.contDiffOn.add (contDiffOn_localParticular_two hy hc hF)

/-- `localReconstruct1D y₀ y₁ p q α β F` solves `-u''(y) + (p * y + q) * u(y) = F(y)` on
`(y₀, y₁)` for arbitrary coefficients `α, β : ℝ`. -/
theorem ode_localReconstruct1D {y₀ y₁ p q : ℝ} (α β : ℝ) {F : ℝ → ℝ} (hy : y₀ < y₁)
    (hc : ∀ y ∈ Set.Icc y₀ y₁, 0 ≤ p * y + q) (hF : ContinuousOn F (Set.Icc y₀ y₁)) :
    ∀ y ∈ Set.Ioo y₀ y₁,
      -deriv (deriv (localReconstruct1D y₀ y₁ p q α β F)) y +
        (p * y + q) * localReconstruct1D y₀ y₁ p q α β F y = F y := by
  intro y hy_mem
  have h1 := differentiable_localBasis1 p q
  have h2 := differentiable_localBasis2 p q
  have h1' := differentiable_deriv_localBasis1 p q
  have h2' := differentiable_deriv_localBasis2 p q
  have hp_diff : ∀ t ∈ Set.Ioo y₀ y₁, DifferentiableAt ℝ (localParticular y₀ y₁ p q F) t :=
    fun t ht ↦ (hasDerivAt_localParticular hF ht).differentiableAt
  have hd_eq : deriv (localReconstruct1D y₀ y₁ p q α β F) =ᶠ[𝓝 y] fun t ↦
      α * deriv (localBasis1 p q) t + β * deriv (localBasis2 p q) t +
        deriv (localParticular y₀ y₁ p q F) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hy_mem] with t ht
    have hd := ((((h1 t).hasDerivAt.const_mul α).add
      ((h2 t).hasDerivAt.const_mul β)).add (hp_diff t ht).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (localReconstruct1D_def y₀ y₁ p q α β F s).symm)
    exact hd.deriv
  have hp'_diff : DifferentiableAt ℝ (deriv (localParticular y₀ y₁ p q F)) y := by
    have hp_c2 := contDiffOn_localParticular_two hy hc hF
    have hderiv_c1 : ContDiffOn ℝ 1 (deriv (localParticular y₀ y₁ p q F)) (Set.Ioo y₀ y₁) :=
      hp_c2.deriv_of_isOpen isOpen_Ioo (by norm_num)
    exact (hderiv_c1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hy_mem)
  have hd2 : deriv (deriv (localReconstruct1D y₀ y₁ p q α β F)) y =
      α * deriv (deriv (localBasis1 p q)) y + β * deriv (deriv (localBasis2 p q)) y +
        deriv (deriv (localParticular y₀ y₁ p q F)) y := by
    rw [hd_eq.deriv_eq]
    exact ((((h1' y).hasDerivAt.const_mul α).add
      ((h2' y).hasDerivAt.const_mul β)).add hp'_diff.hasDerivAt).deriv
  rw [hd2, deriv_deriv_localBasis1, deriv_deriv_localBasis2, localReconstruct1D_def]
  have hode_p := ode_localParticular hy hc hF y hy_mem
  linarith

/-- Sobolev `W^{2,2}(y₀, y₁)` realization of `localReconstruct1D y₀ y₁ p q α β F`: its value,
weak first derivative, and weak second derivative agree almost everywhere on `(y₀, y₁)` with
`localReconstruct1D`, `deriv (localReconstruct1D ...)`, and
`iteratedDeriv 2 (localReconstruct1D ...)`. -/
theorem exists_wkp_localReconstruct1D {y₀ y₁ p q : ℝ} (α β : ℝ) {F : ℝ → ℝ} (hy : y₀ < y₁)
    (hc : ∀ y ∈ Set.Icc y₀ y₁, 0 ≤ p * y + q) (hF : ContinuousOn F (Set.Icc y₀ y₁)) :
    ∃ w : TauCeti.Wkp MeasureTheory.volume ⟨Set.Ioo y₀ y₁, isOpen_Ioo⟩ 2 2,
      TauCeti.Wkp.value 2 w =ᵐ[MeasureTheory.volume.restrict (Set.Ioo y₀ y₁)]
        localReconstruct1D y₀ y₁ p q α β F ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo y₀ y₁)]
        deriv (localReconstruct1D y₀ y₁ p q α β F) ∧
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 w x 1) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo y₀ y₁)]
        iteratedDeriv 2 (localReconstruct1D y₀ y₁ p q α β F) := by
  let u := localReconstruct1D y₀ y₁ p q α β F
  have hu_c2 : ContDiffOn ℝ 2 u (Set.Ioo y₀ y₁) :=
    contDiffOn_localReconstruct1D_two α β hy hc hF
  have hu_cont : ContinuousOn u (Set.Icc y₀ y₁) :=
    continuousOn_localReconstruct1D α β hy.le hF
  have h0 : MemLp u 2 (volume.restrict (Set.Ioo y₀ y₁)) :=
    hu_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Set.Ioo_subset_Icc_self 2
  let u₁ : ℝ → ℝ := fun t ↦
    α * deriv (localBasis1 p q) t + β * deriv (localBasis2 p q) t +
      (-(deriv (rightFundSol y₁ p q) t * ∫ s in y₀..t, F s * leftFundSol y₀ p q s) -
        deriv (leftFundSol y₀ p q) t * ∫ s in t..y₁, F s * rightFundSol y₁ p q s) /
      leftFundSol y₀ p q y₁
  have hu₁_cont : ContinuousOn u₁ (Set.Icc y₀ y₁) := by
    have hI₁ := continuousOn_leftIntegral (p := p) (q := q) hy.le hF
    have hI₂ := continuousOn_rightIntegral (p := p) (q := q) hy.le hF
    have hlin := ((differentiable_deriv_localBasis1 p q).continuous.const_mul α).add
      ((differentiable_deriv_localBasis2 p q).continuous.const_mul β)
    have hpart : ContinuousOn (fun t ↦
        (-(deriv (rightFundSol y₁ p q) t * ∫ s in y₀..t, F s * leftFundSol y₀ p q s) -
          deriv (leftFundSol y₀ p q) t * ∫ s in t..y₁, F s * rightFundSol y₁ p q s) /
        leftFundSol y₀ p q y₁) (Set.Icc y₀ y₁) :=
      (((((differentiable_deriv_rightFundSol y₁ p q).continuous.continuousOn.mul hI₁).neg).sub
        ((differentiable_deriv_leftFundSol y₀ p q).continuous.continuousOn.mul hI₂)).div_const _)
    exact hlin.continuousOn.add hpart
  have hu₁_ae : deriv u =ᵐ[volume.restrict (Set.Ioo y₀ y₁)] u₁ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1 := differentiable_localBasis1 p q t
    have h2 := differentiable_localBasis2 p q t
    have hp := hasDerivAt_localParticular (p := p) (q := q) hF ht
    have hsum : HasDerivAt u (u₁ t) t :=
      (((h1.hasDerivAt.const_mul α).add (h2.hasDerivAt.const_mul β)).add hp).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (localReconstruct1D_def y₀ y₁ p q α β F s).symm)
    exact hsum.deriv
  have h1 : MemLp (deriv u) 2 (volume.restrict (Set.Ioo y₀ y₁)) :=
    (hu₁_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Set.Ioo_subset_Icc_self 2).ae_eq hu₁_ae.symm
  let u₂ : ℝ → ℝ := fun t ↦ (p * t + q) * u t - F t
  have hu₂_cont : ContinuousOn u₂ (Set.Icc y₀ y₁) :=
    (((continuousOn_const.mul continuousOn_id).add continuousOn_const).mul hu_cont).sub hF
  have hu₂_ae : iteratedDeriv 2 u =ᵐ[volume.restrict (Set.Ioo y₀ y₁)] u₂ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    linarith [ode_localReconstruct1D α β hy hc hF t ht]
  have h2 : MemLp (iteratedDeriv 2 u) 2 (volume.restrict (Set.Ioo y₀ y₁)) :=
    (hu₂_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Set.Ioo_subset_Icc_self 2).ae_eq hu₂_ae.symm
  exact TauCeti.Wkp.exists_two_of_contDiffOn hu_c2 h0 h1 h2

/-- **Uniqueness and completeness of 1D reconstruction**: any function `u` that is continuous on
`[y₀, y₁]`, `C²` on `(y₀, y₁)`, and satisfies `-u''(y) + (p * y + q) * u(y) = F(y)` on `(y₀, y₁)`
coincides with `localReconstruct1D y₀ y₁ p q c.1 c.2 F` on `[y₀, y₁]` for a unique pair of
coefficients `c : ℝ × ℝ`. -/
theorem eq_localReconstruct1D_of_ode {y₀ y₁ p q : ℝ} {F u : ℝ → ℝ} (hy : y₀ < y₁)
    (hc : ∀ y ∈ Set.Icc y₀ y₁, 0 ≤ p * y + q) (hF : ContinuousOn F (Set.Icc y₀ y₁))
    (hu_cont : ContinuousOn u (Set.Icc y₀ y₁)) (hu_c2 : ContDiffOn ℝ 2 u (Set.Ioo y₀ y₁))
    (hode : ∀ y ∈ Set.Ioo y₀ y₁, -deriv (deriv u) y + (p * y + q) * u y = F y) :
    ∃! c : ℝ × ℝ, ∀ y ∈ Set.Icc y₀ y₁,
      u y = localReconstruct1D y₀ y₁ p q c.1 c.2 F y := by
  let uₚ := localParticular y₀ y₁ p q F
  let v : ℝ → ℝ := fun y ↦ u y - uₚ y
  have hv_ode : ∀ y ∈ Set.Ioo y₀ y₁,
      DifferentiableAt ℝ v y ∧ DifferentiableAt ℝ (deriv v) y ∧
        deriv (deriv v) y = (p * y + q) * v y := by
    intro y hy_mem
    have hu_d : DifferentiableAt ℝ u y :=
      (hu_c2.differentiableOn (by decide)).differentiableAt (isOpen_Ioo.mem_nhds hy_mem)
    have hu_d' : DifferentiableAt ℝ (deriv u) y :=
      ((hu_c2.deriv_of_isOpen isOpen_Ioo (by norm_num)).differentiableOn
        one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hy_mem)
    have hp_d : DifferentiableAt ℝ uₚ y :=
      (hasDerivAt_localParticular hF hy_mem).differentiableAt
    have hp_d' : DifferentiableAt ℝ (deriv uₚ) y :=
      (((contDiffOn_localParticular_two hy hc hF).deriv_of_isOpen isOpen_Ioo
        (by norm_num)).differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hy_mem)
    have hv_d : DifferentiableAt ℝ v y := hu_d.sub hp_d
    have hd_eq : deriv v =ᶠ[𝓝 y] fun t ↦ deriv u t - deriv uₚ t := by
      filter_upwards [isOpen_Ioo.mem_nhds hy_mem] with t ht
      have hdtu : DifferentiableAt ℝ u t :=
        (hu_c2.differentiableOn (by decide)).differentiableAt (isOpen_Ioo.mem_nhds ht)
      have hdtp : DifferentiableAt ℝ uₚ t :=
        (hasDerivAt_localParticular hF ht).differentiableAt
      exact (hdtu.hasDerivAt.sub hdtp.hasDerivAt).deriv
    have hv_d' : DifferentiableAt ℝ (deriv v) y :=
      (hu_d'.hasDerivAt.sub hp_d'.hasDerivAt).differentiableAt.congr_of_eventuallyEq hd_eq
    have hd2 : deriv (deriv v) y = deriv (deriv u) y - deriv (deriv uₚ) y := by
      rw [hd_eq.deriv_eq]
      exact (hu_d'.hasDerivAt.sub hp_d'.hasDerivAt).deriv
    refine ⟨hv_d, hv_d', ?_⟩
    rw [hd2]
    have h1 := hode y hy_mem
    have h2 := ode_localParticular hy hc hF y hy_mem
    dsimp only [v, uₚ] at *
    linarith
  obtain ⟨c, hc_oo, hc_uniq⟩ := existsUnique_localBasis_of_deriv_deriv_eq_on_Ioo hy hv_ode
  refine ⟨c, fun y hy_mem ↦ ?_, fun c' hc' ↦ hc_uniq c' fun y hy_mem ↦ ?_⟩
  · have hdiff_cont : ContinuousOn (fun t ↦ u t - localReconstruct1D y₀ y₁ p q c.1 c.2 F t)
        (Set.Icc y₀ y₁) :=
      hu_cont.sub (continuousOn_localReconstruct1D c.1 c.2 hy.le hF)
    have hclosed : IsClosed (Set.Icc y₀ y₁ ∩
        (fun t ↦ u t - localReconstruct1D y₀ y₁ p q c.1 c.2 F t) ⁻¹' {0}) :=
      hdiff_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hsub : Set.Icc y₀ y₁ ⊆
        Set.Icc y₀ y₁ ∩ (fun t ↦ u t - localReconstruct1D y₀ y₁ p q c.1 c.2 F t) ⁻¹' {0} := by
      nth_rw 1 [← closure_Ioo hy.ne]
      refine closure_minimal (fun t ht ↦ ⟨Set.Ioo_subset_Icc_self ht, ?_⟩) hclosed
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      have hvt := hc_oo t ht
      dsimp only [v, uₚ] at hvt
      rw [localReconstruct1D_def]
      linarith
    exact sub_eq_zero.mp ((hsub hy_mem).2)
  · have hct := hc' y (Set.Ioo_subset_Icc_self hy_mem)
    rw [localReconstruct1D_def] at hct
    dsimp only [v, uₚ]
    linarith

/-! ### 4. Two-Dimensional Local Basis and Reconstruction -/

/-- 2D local solution reconstruction on `EuclideanSpace ℝ (Fin 2)`:
`F₀ / c₀ + c₁ * exp(√c₀ z₀) + c₂ * exp(-√c₀ z₀) + c₃ * exp(√c₀ z₁) + c₄ * exp(-√c₀ z₁)`. -/
def localReconstruct2D (c₀ F₀ c₁ c₂ c₃ c₄ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  F₀ / c₀ + c₁ * Real.exp (Real.sqrt c₀ * z 0) + c₂ * Real.exp (-Real.sqrt c₀ * z 0) +
    c₃ * Real.exp (Real.sqrt c₀ * z 1) + c₄ * Real.exp (-Real.sqrt c₀ * z 1)

/-- Definitional unfolding of `localReconstruct2D`. -/
theorem localReconstruct2D_def (c₀ F₀ c₁ c₂ c₃ c₄ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    localReconstruct2D c₀ F₀ c₁ c₂ c₃ c₄ z =
      F₀ / c₀ + c₁ * Real.exp (Real.sqrt c₀ * z 0) + c₂ * Real.exp (-Real.sqrt c₀ * z 0) +
        c₃ * Real.exp (Real.sqrt c₀ * z 1) + c₄ * Real.exp (-Real.sqrt c₀ * z 1) := rfl

/-- `localReconstruct2D` is smooth (`ContDiff ℝ ⊤`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_localReconstruct2D (c₀ F₀ c₁ c₂ c₃ c₄ : ℝ) :
    ContDiff ℝ ⊤ (localReconstruct2D c₀ F₀ c₁ c₂ c₃ c₄) := by
  have hp0 : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have hp1 : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  have heq : localReconstruct2D c₀ F₀ c₁ c₂ c₃ c₄ = fun z ↦
      F₀ / c₀ + c₁ * Real.exp (Real.sqrt c₀ * z 0) + c₂ * Real.exp (-Real.sqrt c₀ * z 0) +
        c₃ * Real.exp (Real.sqrt c₀ * z 1) + c₄ * Real.exp (-Real.sqrt c₀ * z 1) :=
    funext (localReconstruct2D_def c₀ F₀ c₁ c₂ c₃ c₄)
  rw [heq]
  exact (((contDiff_const.add
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul hp0)))).add
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul hp0)))).add
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul hp1)))).add
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul hp1)))

private lemma laplacian_exp_coord (a : ℝ) (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    Laplacian.laplacian (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (a * w i)) z =
      a ^ 2 * Real.exp (a * z i) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ Real.exp (a * w i)
  have hf1 : ∀ w, HasFDerivAt f ((a * Real.exp (a * w i)) • L) w := fun w ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ a * t) a (w i) := by
      simpa using (hasDerivAt_id (w i)).const_mul a
    have hinner : HasDerivAt (fun t : ℝ ↦ Real.exp (a * t)) (a * Real.exp (a * w i)) (w i) :=
      ((Real.hasDerivAt_exp (a * w i)).comp (w i) hlin).congr_deriv (mul_comm _ _)
    have hcomp : HasFDerivAt ((fun t : ℝ ↦ Real.exp (a * t)) ∘ L)
        ((a * Real.exp (a * w i)) • L) w :=
      hinner.comp_hasFDerivAt w L.hasFDerivAt
    exact hcomp
  have hfderiv : fderiv ℝ f = fun w ↦ (a * Real.exp (a * w i)) • L :=
    funext fun w ↦ (hf1 w).fderiv
  have hcoeff : HasFDerivAt (fun w ↦ a * Real.exp (a * w i))
      (a • ((a * Real.exp (a * z i)) • L)) z :=
    (hf1 z).const_mul a
  have hf2 : HasFDerivAt (fderiv ℝ f)
      ((a • ((a * Real.exp (a * z i)) • L)).smulRight L) z := by
    rw [hfderiv]
    exact hcoeff.smul_const L
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf2.differentiableAt]
  have hterm (j : Fin 2) :
      fderiv ℝ (fun w ↦ fderiv ℝ f w (b j)) z (b j) =
        a ^ 2 * Real.exp (a * z i) * (b j i) ^ 2 := by
    have heq : (fun w ↦ fderiv ℝ f w (b j)) =
        ⇑(ContinuousLinearMap.apply ℝ ℝ (b j)) ∘ fderiv ℝ f := rfl
    have hline := (ContinuousLinearMap.apply ℝ ℝ (b j)).hasFDerivAt.comp z hf2
    rw [heq, hline.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    have hLb : L (b j) = b j i := rfl
    rw [hLb]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum : ∑ j : Fin 2, (b j i) ^ 2 = 1 := by
    fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  rw [hsum, mul_one]

/-- Exact PDE verification for the 2D local reconstruction: for `0 < c₀`,
`-(Δ (localReconstruct2D c₀ F₀ c₁ c₂ c₃ c₄) z) + c₀ * localReconstruct2D c₀ F₀ c₁ c₂ c₃ c₄ z = F₀`.
-/
theorem laplacian_localReconstruct2D {c₀ : ℝ} (hc₀ : 0 < c₀) (F₀ c₁ c₂ c₃ c₄ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    -(Laplacian.laplacian (localReconstruct2D c₀ F₀ c₁ c₂ c₃ c₄) z) +
        c₀ * localReconstruct2D c₀ F₀ c₁ c₂ c₃ c₄ z = F₀ := by
  let μ : ℝ := Real.sqrt c₀
  have hμ2 : μ ^ 2 = c₀ := Real.sq_sqrt hc₀.le
  have hp0 : ContDiff ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have hp1 : ContDiff ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  let e0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ F₀ / c₀
  let e1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ Real.exp (μ * w 0)
  let e2 : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ Real.exp (-μ * w 0)
  let e3 : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ Real.exp (μ * w 1)
  let e4 : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ Real.exp (-μ * w 1)
  let s1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ c₁ * e1 w
  let s2 : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ c₂ * e2 w
  let s3 : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ c₃ * e3 w
  let s4 : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ c₄ * e4 w
  have he0 : ContDiffAt ℝ 2 e0 z := contDiffAt_const
  have he1 : ContDiffAt ℝ 2 e1 z :=
    (Real.contDiff_exp.comp (contDiff_const.mul hp0)).contDiffAt.of_le le_top
  have he2 : ContDiffAt ℝ 2 e2 z :=
    (Real.contDiff_exp.comp (contDiff_const.mul hp0)).contDiffAt.of_le le_top
  have he3 : ContDiffAt ℝ 2 e3 z :=
    (Real.contDiff_exp.comp (contDiff_const.mul hp1)).contDiffAt.of_le le_top
  have he4 : ContDiffAt ℝ 2 e4 z :=
    (Real.contDiff_exp.comp (contDiff_const.mul hp1)).contDiffAt.of_le le_top
  have hs1 : ContDiffAt ℝ 2 s1 z := he1.const_smul c₁
  have hs2 : ContDiffAt ℝ 2 s2 z := he2.const_smul c₂
  have hs3 : ContDiffAt ℝ 2 s3 z := he3.const_smul c₃
  have hs4 : ContDiffAt ℝ 2 s4 z := he4.const_smul c₄
  have h12 : ContDiffAt ℝ 2 (e0 + s1) z := he0.add hs1
  have h123 : ContDiffAt ℝ 2 ((e0 + s1) + s2) z := h12.add hs2
  have h1234 : ContDiffAt ℝ 2 (((e0 + s1) + s2) + s3) z := h123.add hs3
  have hfun : localReconstruct2D c₀ F₀ c₁ c₂ c₃ c₄ = (((e0 + s1) + s2) + s3) + s4 := by
    ext w
    simp [localReconstruct2D_def, e0, e1, e2, e3, e4, s1, s2, s3, s4, μ]
  have hlap : Laplacian.laplacian (localReconstruct2D c₀ F₀ c₁ c₂ c₃ c₄) z =
      c₁ * (c₀ * e1 z) + c₂ * (c₀ * e2 z) + c₃ * (c₀ * e3 z) + c₄ * (c₀ * e4 z) := by
    rw [hfun, h1234.laplacian_add hs4, h123.laplacian_add hs3, h12.laplacian_add hs2,
      he0.laplacian_add hs1]
    have hls1 : Laplacian.laplacian s1 z = c₁ * Laplacian.laplacian e1 z :=
      InnerProductSpace.laplacian_smul c₁ he1
    have hls2 : Laplacian.laplacian s2 z = c₂ * Laplacian.laplacian e2 z :=
      InnerProductSpace.laplacian_smul c₂ he2
    have hls3 : Laplacian.laplacian s3 z = c₃ * Laplacian.laplacian e3 z :=
      InnerProductSpace.laplacian_smul c₃ he3
    have hls4 : Laplacian.laplacian s4 z = c₄ * Laplacian.laplacian e4 z :=
      InnerProductSpace.laplacian_smul c₄ he4
    have hc : Laplacian.laplacian e0 z = 0 := by simp [e0, InnerProductSpace.laplacian_const]
    rw [hls1, hls2, hls3, hls4, hc, zero_add,
      laplacian_exp_coord μ 0 z, laplacian_exp_coord (-μ) 0 z,
      laplacian_exp_coord μ 1 z, laplacian_exp_coord (-μ) 1 z]
    simp only [neg_sq, hμ2]
    rfl
  rw [hlap, localReconstruct2D_def]
  change -(c₁ * (c₀ * e1 z) + c₂ * (c₀ * e2 z) + c₃ * (c₀ * e3 z) + c₄ * (c₀ * e4 z)) +
      c₀ * (F₀ / c₀ + c₁ * e1 z + c₂ * e2 z + c₃ * e3 z + c₄ * e4 z) = F₀
  have hdiv : c₀ * (F₀ / c₀) = F₀ := mul_div_cancel₀ F₀ hc₀.ne'
  linear_combination hdiv

end Papers.arxiv_2409_10284

end

end
