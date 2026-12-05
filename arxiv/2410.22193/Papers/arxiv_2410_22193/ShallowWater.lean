

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios G. Patsatzis, Mario di Bernardo,
   Lucia Russo, Constantinos Siettos, "GoRINNs: Godunov-Riemann Informed Neural Networks for
   Learning Hyperbolic Conservation Laws", arXiv:2410.22193v2, https://arxiv.org/abs/2410.22193v2,
   DOI: https://doi.org/10.1016/j.jcp.2025.114002. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22193.GoRINNsTheory
public import Papers.arxiv_2410_22193.RoeParameterVector

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Shallow Water Equations: Roe Solver, Parameter-Vector Derivation, and GoRINNs Pressure Closure

Formalization of the one-dimensional Shallow Water (SW) benchmark system, its Roe solver via
quadratic parameter-vector linearization, and the GoRINNs inverse problem for the hydrostatic
pressure closure from Section 4.3 (`\label{eq:unSW}`, `\label{eq:SWutRoe1}`, `\label{eq:Opt2_SW}`),
Appendix A.3 (`\label{sb:SW_FP}`, `\label{eq:SWcon}`, `\label{eq:SW_Roe1}`), and Appendix C.3
(`\label{app:RoeSW}`, `\label{eq:AmatSW}`, `\label{eq:SWroe1}`, `\label{eq:SWroe2}`,
`\label{eq:AmatSW1}`, `\label{eq:SWev}`) of Patsatzis, di Bernardo, Russo, and Siettos (*GoRINNs*,
`arXiv:2410.22193`).

1. **Shallow Water equations** (`\label{sb:SW_FP}`, `\label{eq:SWcon}`): strict wet domain
   `swDomain`, hydrostatic pressure `swPressure`, flux `swFlux`, `contDiffAt_swFlux`,
   `jacobianMatrix_swFlux`, `exists_eigenBasis_swFlux`, and `isHyperbolicOn_swFlux`.
2. **SW Roe solver, parameter vector, and eigenstructure** (`\label{app:RoeSW}`,
   `\label{eq:AmatSW}`, `\label{eq:SWroe1}`, `\label{eq:SWroe2}`, `\label{eq:AmatSW1}`,
   `\label{eq:SWev}`): `swRoeHBar`, `swRoeQBar`, `swRoeAvg`, `swRoeMatrix`, parameter-vector
   identities, `isRoeMatrixOn_sw`, `swRoeEigenvalue`, `swRoeRightEigvec`, `swRoeWaveStrength`,
   `swRoeWave`, `sum_swRoeWaveStrength_smul_rightEigvec`, `fluctNeg_add_fluctPos_swRoe`, and
   `sw_godunov_periodic_conservation`.
3. **GoRINNs pressure closure for SW** (`\label{eq:unSW}`, `\label{eq:SWutRoe1}`,
   `\label{eq:Opt2_SW}`): `swKnownFlux`, `swUnknownFlux`, `swTruePressureClosure`,
   `satisfiesKnownRoeCond_swKnownFlux`, `rhResidualVec`/`sumRH`/`gorinnVecRHLoss` reductions,
   `isRoeMatrixOn_gorinn_swTruePressureClosure`, 5-neuron `witnessParams` instantiations, and
   concrete transonic witness `sw_concrete_witness`.

## Main declarations

- **SW equations** (`Papers.«arxiv-2410.22193»`): `swDomain`, `swDomain_def`, `mem_swDomain`,
  `swPressure`, `swPressure_def`, `swFlux`, `swFlux_def`, `swFlux_apply`, `contDiffAt_swFlux`,
  `jacobianMatrix_swFlux`, `isHyperbolicOn_swFlux`, `exists_eigenBasis_swFlux`.
- **SW Roe solver & Prop C.3** (`Papers.«arxiv-2410.22193»`): `swRoeHBar`, `swRoeQBar`, `swRoeAvg`,
  `swRoeMatrix`, `swRoeMatrix_eq`, `swFlux_comp_quadParamInverse`,
  `jacobianMatrix_swFlux_comp_quadParamInverse`, `roeParamC_swFlux_quadParamInverse`,
  `roeParamMatrix_swFlux_eq_swRoeMatrix`, `isRoeConsistentOn_sw`, `isRoeHyperbolicOn_sw`,
  `satisfiesRankineHugoniotOn_sw`, `isRoeMatrixOn_sw`.
- **SW eigenstructure & waves** (`Papers.«arxiv-2410.22193»`): `swRoeEigenvalue`,
  `swRoeRightEigvec`, `swRoeRightEigvecMatrix`, `swRoeWaveStrength`, `swRoeWave`,
  `swRoeMatrix_mulVec_rightEigvec`, `det_swRoeRightEigvecMatrix`,
  `linearIndependent_swRoeRightEigvec`, `swRoeWaveStrength_eq_inv_mulVec`,
  `sum_swRoeWaveStrength_smul_rightEigvec`, `fluctNeg_add_fluctPos_swRoe`,
  `sw_godunov_periodic_conservation`.
- **Section 4.3 GoRINNs SW closure** (`Papers.«arxiv-2410.22193»`): `swKnownFlux`, `swUnknownFlux`,
  `swTruePressureClosure`, `satisfiesKnownRoeCond_swKnownFlux`,
  `satisfiesKnownRoeCond_swKnownFlux_swRoeAvg`, `rhResidualVec_swUnknownFlux_zero`,
  `rhResidualVec_swUnknownFlux_one`, `rhResidualVec_swUnknownFlux_swRoeAvg_one`,
  `sumRH_swUnknownFlux_swRoeAvg_one`, `gorinnVecRHLoss_swUnknownFlux`,
  `satisfiesUnknownRoeCond_swTruePressureClosure`, `gorinnRoeMatrix_swTruePressureClosure`,
  `gorinnVecRHLoss_swTruePressureClosure`, `isRoeMatrixOn_gorinn_swTruePressureClosure`,
  `swWitnessSecantClosure_isRoeMatrixOn`, `swWitnessGorinn_prop1_rankineHugoniot`,
  `sw_concrete_witness`.

## Source correspondence

- `template2.tex` (`arXiv:2410.22193`):
  - Section 4.3 (`\label{eq:unSW}`, `\label{eq:SWutRoe1}`, `\label{eq:Opt2_SW}`, lines 463–490):
    `swKnownFlux`, `swUnknownFlux`, `satisfiesKnownRoeCond_swKnownFlux`,
    `rhResidualVec_swUnknownFlux_zero`, `rhResidualVec_swUnknownFlux_swRoeAvg_one`,
    `sumRH_swUnknownFlux_swRoeAvg_one`, `gorinnVecRHLoss_swUnknownFlux`, `swTruePressureClosure`,
    `swWitnessSecantClosure_isRoeMatrixOn`, `swWitnessGorinn_prop1_rankineHugoniot`.
  - Appendix A.3 (`\label{sb:SW_FP}`, `\label{eq:SWcon}`, `\label{eq:SW_Roe1}`, lines 711–735):
    `swDomain`, `swPressure`, `swFlux`, `contDiffAt_swFlux`, `jacobianMatrix_swFlux`,
    `isHyperbolicOn_swFlux`, `swRoeHBar`, `swRoeQBar`, `swRoeAvg`, `swRoeMatrix`.
  - Appendix C.3 (`\label{app:RoeSW}`, `\label{eq:AmatSW}`, `\label{eq:SWroe1}`,
    `\label{eq:SWroe2}`, `\label{eq:AmatSW1}`, `\label{eq:SWev}`, lines 923–1007):
    `swFlux_comp_quadParamInverse`, `jacobianMatrix_swFlux_comp_quadParamInverse`,
    `roeParamC_swFlux_quadParamInverse`, `roeParamMatrix_swFlux_eq_swRoeMatrix`,
    `isRoeMatrixOn_sw`, `swRoeEigenvalue`, `swRoeRightEigvec`, `swRoeWaveStrength`, `swRoeWave`,
    `fluctNeg_add_fluctPos_swRoe`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2410_22193

/-! ### Helper Lemmas -/

private lemma finTwo_eq (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma contDiff_coord (k : Fin 2) : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ ↦ x k) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).contDiff

private lemma contDiffAt_sq_div {u : Fin 2 → ℝ} (hu : u 0 ≠ 0) :
    ContDiffAt ℝ ⊤ (fun x : Fin 2 → ℝ ↦ (x 1) ^ 2 / x 0) u :=
  ((contDiff_coord 1).contDiffAt.pow 2).div (contDiff_coord 0).contDiffAt hu

private lemma hasDerivAt_line_coord (x : ℝ) : HasDerivAt (fun τ : ℝ ↦ x + τ) 1 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).const_add x

private lemma jacobianMatrix_swConvectivePlus (p : ℝ → ℝ) (u : Fin 2 → ℝ) (hu : u 0 ≠ 0)
    (hp : HasDerivAt p (deriv p (u 0)) (u 0)) :
    jacobianMatrix (fun x : Fin 2 → ℝ ↦ fun i : Fin 2 ↦
        if i = 0 then x 1 else (x 1) ^ 2 / x 0 + p (x 0)) u =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => 1
        | 1, 0 => -(u 1) ^ 2 / (u 0) ^ 2 + deriv p (u 0)
        | 1, 1 => 2 * u 1 / u 0 := by
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ if i = 0 then x 1 else (x 1) ^ 2 / x 0 + p (x 0)
  have hp_diff : DifferentiableAt ℝ (fun x : Fin 2 → ℝ ↦ p (x 0)) u :=
    hp.differentiableAt.comp u
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt
  have hdiff : DifferentiableAt ℝ f u := by
    refine differentiableAt_pi.mpr fun i ↦ ?_
    rcases finTwo_eq i with rfl | rfl
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
    · exact ((contDiffAt_sq_div hu).differentiableAt (by simp)).fun_add hp_diff
  ext i j
  rw [jacobianMatrix_apply_eq_deriv hdiff i j, Matrix.of_apply]
  rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl
  · simp [f]
  · have hline : (fun τ : ℝ ↦ f (u + τ • Pi.single 1 (1 : ℝ)) 0) = fun τ : ℝ ↦ u 1 + τ := by
      ext τ; simp [f]
    rw [hline, (hasDerivAt_line_coord (u 1)).deriv]
  · have hline : (fun τ : ℝ ↦ f (u + τ • Pi.single 0 (1 : ℝ)) 1) =
        fun τ : ℝ ↦ (u 1) ^ 2 / (u 0 + τ) + p (u 0 + τ) := by ext τ; simp [f]
    have hc : HasDerivAt (fun τ : ℝ ↦ (u 1) ^ 2 / (u 0 + τ)) (-(u 1) ^ 2 / (u 0) ^ 2) 0 := by
      have hd := (hasDerivAt_const (0 : ℝ) ((u 1) ^ 2)).fun_div
        ((hasDerivAt_id (0 : ℝ)).const_add (u 0)) (by simpa using hu)
      simpa [add_zero, zero_mul, zero_sub] using hd
    have hpc : HasDerivAt (fun τ : ℝ ↦ p (u 0 + τ)) (deriv p (u 0)) 0 := by
      have hp0 : HasDerivAt p (deriv p (u 0)) (u 0 + 0) := by simpa using hp
      simpa only [Function.comp_def, mul_one] using hp0.comp 0 (hasDerivAt_line_coord (u 0))
    rw [hline, (hc.fun_add hpc).deriv]
  · have hline : (fun τ : ℝ ↦ f (u + τ • Pi.single 1 (1 : ℝ)) 1) =
        fun τ : ℝ ↦ (u 1 + τ) ^ 2 / u 0 + p (u 0) := by ext τ; simp [f]
    have hc : HasDerivAt (fun τ : ℝ ↦ (u 1 + τ) ^ 2 / u 0) (2 * u 1 / u 0) 0 := by
      simpa [pow_one, add_zero] using
        (((hasDerivAt_id (0 : ℝ)).const_add (u 1)).pow 2).div_const (u 0)
    rw [hline, (hc.add_const (p (u 0))).deriv]

private lemma seg_zero_pos {zl zr : Fin 2 → ℝ} (hzl : 0 < zl 0) (hzr : 0 < zr 0) {ξ : ℝ}
    (hξ : ξ ∈ Icc (0 : ℝ) 1) : 0 < (zl + ξ • (zr - zl)) 0 := by
  have hlin : (zl + ξ • (zr - zl)) 0 = (1 - ξ) * zl 0 + ξ * zr 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; ring
  rw [hlin]
  rcases eq_or_lt_of_le hξ.1 with rfl | hξ_pos
  · simpa using hzl
  · nlinarith [mul_nonneg (sub_nonneg.mpr hξ.2) hzl.le, mul_pos hξ_pos hzr]

private lemma swJacMatrix_mulVec_eigvec {g h q s : ℝ} (hh : h ≠ 0)
    (hs : s = q / h - Real.sqrt (g * h) ∨ s = q / h + Real.sqrt (g * h)) (hgh : 0 ≤ g * h) :
    (Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => (0 : ℝ)
      | 0, 1 => 1
      | 1, 0 => -q ^ 2 / h ^ 2 + g * h
      | 1, 1 => 2 * q / h) *ᵥ (fun i : Fin 2 ↦ if i = 0 then 1 else s) =
      s • (fun i : Fin 2 ↦ if i = 0 then 1 else s) := by
  have hsq : Real.sqrt (g * h) ^ 2 = g * h := Real.sq_sqrt hgh
  have hchar : s ^ 2 - 2 * (q / h) * s + (q / h) ^ 2 = g * h := by
    rcases hs with rfl | rfl <;> nlinarith [hsq]
  ext i
  rcases finTwo_eq i with rfl | rfl
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      one_ne_zero, ↓reduceIte, mul_one, Pi.smul_apply, smul_eq_mul]
    have hq : -q ^ 2 / h ^ 2 = -(q / h) ^ 2 := by field_simp [hh]
    have h2q : 2 * q / h = 2 * (q / h) := by ring
    rw [hq, h2q]
    nlinarith [hchar]

private lemma swConvective_roe_id (ql0 qr0 a b ql1 qr1 hBar : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a + b ≠ 0) (hh : hBar ≠ 0) (ha2 : a ^ 2 = ql0) (hb2 : b ^ 2 = qr0) :
    -(hBar * (ql1 / a + qr1 / b) / (a + b)) ^ 2 / hBar ^ 2 * (qr0 - ql0) +
        2 * (hBar * (ql1 / a + qr1 / b) / (a + b)) / hBar * (qr1 - ql1) =
      qr1 ^ 2 / qr0 - ql1 ^ 2 / ql0 := by
  subst ql0 qr0; field_simp [ha, hb, hab, hh]; ring

/-! ### 1. Shallow Water Equations (`\label{sb:SW_FP}`, `\label{eq:SWcon}`) -/

section ShallowWaterEquations

/-- Strict wet state domain `swDomain = {u : Fin 2 → ℝ | 0 < u 0}` ($h > 0$) for the Shallow Water
equations. -/
def swDomain : Set (Fin 2 → ℝ) := {u : Fin 2 → ℝ | 0 < u 0}

theorem swDomain_def : swDomain = {u : Fin 2 → ℝ | 0 < u 0} := rfl

@[simp, grind =]
theorem mem_swDomain {u : Fin 2 → ℝ} : u ∈ swDomain ↔ 0 < u 0 := Iff.rfl

/-- `swDomain` is an open half-plane in `Fin 2 → ℝ`. -/
theorem isOpen_swDomain : IsOpen swDomain :=
  isOpen_lt continuous_const (continuous_apply (0 : Fin 2))

/-- `swDomain` is convex in `Fin 2 → ℝ`. -/
theorem convex_swDomain : Convex ℝ swDomain := by
  intro x hx y hy a b ha hb hab; rw [mem_swDomain] at hx hy ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simp [hb1, hy]
  · nlinarith [mul_pos ha_pos hx, mul_nonneg hb hy.le]

/-- Hydrostatic Shallow Water pressure `P(h) = g * h ^ 2 / 2`. -/
def swPressure (g h : ℝ) : ℝ := g * h ^ 2 / 2

theorem swPressure_def (g h : ℝ) : swPressure g h = g * h ^ 2 / 2 := rfl

@[simp, grind =]
theorem swPressure_zero_depth (g : ℝ) : swPressure g 0 = 0 := by simp [swPressure_def]

@[simp, grind =]
theorem swPressure_zero_grav (h : ℝ) : swPressure 0 h = 0 := by simp [swPressure_def]

/-- Global analytic (`C^ω`) smoothness of `swPressure g`. -/
theorem contDiff_swPressure (g : ℝ) : ContDiff ℝ ⊤ (swPressure g) := by
  change ContDiff ℝ ⊤ (fun h : ℝ ↦ g * h ^ 2 / 2); fun_prop

/-- Exact derivative `g * h` of `swPressure g` at depth `h`. -/
theorem hasDerivAt_swPressure (g h : ℝ) : HasDerivAt (swPressure g) (g * h) h := by
  change HasDerivAt (fun x : ℝ ↦ g * x ^ 2 / 2) (g * h) h
  exact (((hasDerivAt_pow 2 h).const_mul g).div_const 2).congr_deriv (by ring)

@[simp, grind =]
theorem deriv_swPressure (g h : ℝ) : deriv (swPressure g) h = g * h :=
  (hasDerivAt_swPressure g h).deriv

/-- Shallow Water physical flux `swFlux g [h, q] = [q, q ^ 2 / h + swPressure g h]`. -/
def swFlux (g : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then u 1 else (u 1) ^ 2 / u 0 + swPressure g (u 0)

theorem swFlux_def (g : ℝ) (u : Fin 2 → ℝ) :
    swFlux g u = fun i ↦ if i = 0 then u 1 else (u 1) ^ 2 / u 0 + swPressure g (u 0) := rfl

@[simp, grind =]
theorem swFlux_apply (g : ℝ) (u : Fin 2 → ℝ) (i : Fin 2) :
    swFlux g u i = if i = 0 then u 1 else (u 1) ^ 2 / u 0 + swPressure g (u 0) := rfl

/-- `swFlux g` is `C^ω` (`ContDiffAt ℝ ⊤`) at every state `u ∈ swDomain`. -/
theorem contDiffAt_swFlux (g : ℝ) {u : Fin 2 → ℝ} (hu : u ∈ swDomain) :
    ContDiffAt ℝ ⊤ (swFlux g) u := by
  rw [mem_swDomain] at hu; refine contDiffAt_pi.mpr fun i ↦ ?_
  rcases finTwo_eq i with rfl | rfl
  · simpa [swFlux_def] using (contDiff_coord 1).contDiffAt
  · simpa [swFlux_def] using (contDiffAt_sq_div hu.ne').add
      ((contDiff_swPressure g).contDiffAt.comp u (contDiff_coord 0).contDiffAt)

/-- Differentiability of `swFlux g` at every state `u ∈ swDomain`. -/
theorem differentiableAt_swFlux (g : ℝ) {u : Fin 2 → ℝ} (hu : u ∈ swDomain) :
    DifferentiableAt ℝ (swFlux g) u := (contDiffAt_swFlux g hu).differentiableAt (by simp)

/-- Closed-form Jacobian matrix of `swFlux g` at `u ∈ swDomain`:
`[[0, 1], [-u₁² / u₀² + g * u₀, 2 * u₁ / u₀]]`. -/
theorem jacobianMatrix_swFlux (g : ℝ) {u : Fin 2 → ℝ} (hu : u ∈ swDomain) :
    jacobianMatrix (swFlux g) u =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => 1
        | 1, 0 => -(u 1) ^ 2 / (u 0) ^ 2 + g * u 0
        | 1, 1 => 2 * u 1 / u 0 := by
  rw [mem_swDomain] at hu
  have hp := (hasDerivAt_swPressure g (u 0)).congr_deriv (deriv_swPressure g (u 0)).symm
  have hfun : swFlux g = fun x : Fin 2 → ℝ ↦ fun i : Fin 2 ↦
      if i = 0 then x 1 else (x 1) ^ 2 / x 0 + swPressure g (x 0) := funext (swFlux_def g)
  rw [hfun, jacobianMatrix_swConvectivePlus (swPressure g) u hu.ne' hp]
  ext i j; rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl <;> simp

/-- Discriminant of `jacobianMatrix (swFlux g) u` equals `4 * g * u 0` for `u ∈ swDomain`. -/
theorem trace_sq_sub_four_det_jacobianMatrix_swFlux (g : ℝ) {u : Fin 2 → ℝ} (hu : u ∈ swDomain) :
    (jacobianMatrix (swFlux g) u).trace ^ 2 - 4 * (jacobianMatrix (swFlux g) u).det =
      4 * g * u 0 := by
  rw [mem_swDomain] at hu
  rw [jacobianMatrix_swFlux g hu, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply]; field_simp [hu.ne']; ring

/-- Exact eigenvector relation for `jacobianMatrix (swFlux g) u` at `u ∈ swDomain` (`0 ≤ g`) with
eigenvalues `u 1 / u 0 ± √(g * u 0)`. -/
theorem jacobianMatrix_swFlux_mulVec_eigvec {g : ℝ} (hg : 0 ≤ g) {u : Fin 2 → ℝ}
    (hu : u ∈ swDomain) {s : ℝ}
    (hs : s = u 1 / u 0 - Real.sqrt (g * u 0) ∨ s = u 1 / u 0 + Real.sqrt (g * u 0)) :
    jacobianMatrix (swFlux g) u *ᵥ (fun i : Fin 2 ↦ if i = 0 then 1 else s) =
      s • (fun i : Fin 2 ↦ if i = 0 then 1 else s) := by
  rw [jacobianMatrix_swFlux g hu]
  rw [mem_swDomain] at hu
  exact swJacMatrix_mulVec_eigvec hu.ne' hs (mul_nonneg hg hu.le)

/-- Hyperbolicity of the Shallow Water system on `swDomain` for `0 < g`. -/
theorem isHyperbolicOn_swFlux {g : ℝ} (hg : 0 < g) : IsHyperbolicOn (swFlux g) swDomain := by
  rw [isHyperbolicOn_iff]
  intro u hu
  refine isRealDiagonalizable_of_trace_sq_sub_four_det_pos ?_
  rw [trace_sq_sub_four_det_jacobianMatrix_swFlux g hu]
  rw [mem_swDomain] at hu; positivity

end ShallowWaterEquations

/-! ### 2. SW Roe Average, Roe Matrix, Parameter Vector, and Eigenstructure (`\label{app:RoeSW}`) -/

section ShallowWaterRoe

/-- Arithmetic depth average `swRoeHBar ql qr = (ql 0 + qr 0) / 2`. -/
def swRoeHBar (ql qr : Fin 2 → ℝ) : ℝ := (ql 0 + qr 0) / 2

theorem swRoeHBar_def (ql qr : Fin 2 → ℝ) : swRoeHBar ql qr = (ql 0 + qr 0) / 2 := rfl

@[simp, grind =]
theorem swRoeHBar_self (q : Fin 2 → ℝ) : swRoeHBar q q = q 0 := by rw [swRoeHBar_def]; ring

/-- Symmetry of `swRoeHBar`. -/
theorem swRoeHBar_comm (ql qr : Fin 2 → ℝ) : swRoeHBar ql qr = swRoeHBar qr ql := by
  rw [swRoeHBar_def, swRoeHBar_def, add_comm]

/-- Strict positivity of `swRoeHBar` when `ql, qr ∈ swDomain`. -/
theorem swRoeHBar_pos {ql qr : Fin 2 → ℝ} (hql : ql ∈ swDomain) (hqr : qr ∈ swDomain) :
    0 < swRoeHBar ql qr := by
  rw [mem_swDomain] at hql hqr; rw [swRoeHBar_def]; linarith

/-- Roe-averaged discharge
`swRoeQBar ql qr = hBar * (ql₁ / √ql₀ + qr₁ / √qr₀) / (√ql₀ + √qr₀)`. -/
def swRoeQBar (ql qr : Fin 2 → ℝ) : ℝ :=
  swRoeHBar ql qr * (ql 1 / Real.sqrt (ql 0) + qr 1 / Real.sqrt (qr 0)) /
    (Real.sqrt (ql 0) + Real.sqrt (qr 0))

theorem swRoeQBar_def (ql qr : Fin 2 → ℝ) :
    swRoeQBar ql qr =
      swRoeHBar ql qr * (ql 1 / Real.sqrt (ql 0) + qr 1 / Real.sqrt (qr 0)) /
        (Real.sqrt (ql 0) + Real.sqrt (qr 0)) := rfl

/-- Diagonal evaluation of `swRoeQBar` for `q ∈ swDomain`. -/
theorem swRoeQBar_self {q : Fin 2 → ℝ} (hq : q ∈ swDomain) : swRoeQBar q q = q 1 := by
  rw [mem_swDomain] at hq
  have hsq_pos : 0 < Real.sqrt (q 0) := Real.sqrt_pos.mpr hq
  have hden : Real.sqrt (q 0) + Real.sqrt (q 0) ≠ 0 := (add_pos hsq_pos hsq_pos).ne'
  rw [swRoeQBar_def, swRoeHBar_self]
  field_simp [hsq_pos.ne', hden]
  rw [Real.sq_sqrt hq.le]; ring

/-- Symmetry of `swRoeQBar`. -/
theorem swRoeQBar_comm (ql qr : Fin 2 → ℝ) : swRoeQBar ql qr = swRoeQBar qr ql := by
  rw [swRoeQBar_def, swRoeQBar_def, swRoeHBar_comm]; ring_nf

/-- Roe velocity ratio `swRoeQBar ql qr / swRoeHBar ql qr` on `swDomain`. -/
theorem swRoeQBar_div_swRoeHBar {ql qr : Fin 2 → ℝ} (hql : ql ∈ swDomain) (hqr : qr ∈ swDomain) :
    swRoeQBar ql qr / swRoeHBar ql qr =
      (ql 1 / Real.sqrt (ql 0) + qr 1 / Real.sqrt (qr 0)) /
        (Real.sqrt (ql 0) + Real.sqrt (qr 0)) := by
  have hh : swRoeHBar ql qr ≠ 0 := (swRoeHBar_pos hql hqr).ne'
  rw [swRoeQBar_def, div_div, mul_comm (Real.sqrt (ql 0) + Real.sqrt (qr 0)), ← div_div,
    mul_div_cancel_left₀ _ hh]

/-- Agreement between the SW Roe velocity ratio and `quadStateParam_avg_ratio`. -/
theorem swRoeQBar_div_swRoeHBar_eq_quadStateParam {ql qr : Fin 2 → ℝ}
    (hql : ql ∈ swDomain) (hqr : qr ∈ swDomain) :
    swRoeQBar ql qr / swRoeHBar ql qr =
      ((quadStateParam ql 1 + quadStateParam qr 1) / 2) /
        ((quadStateParam ql 0 + quadStateParam qr 0) / 2) := by
  rw [swRoeQBar_div_swRoeHBar hql hqr, ← quadStateParam_avg_ratio hql hqr]

/-- Shallow Water Roe average state `swRoeAvg ql qr = [swRoeHBar ql qr, swRoeQBar ql qr]`. -/
def swRoeAvg (ql qr : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then swRoeHBar ql qr else swRoeQBar ql qr

theorem swRoeAvg_def (ql qr : Fin 2 → ℝ) :
    swRoeAvg ql qr = fun i ↦ if i = 0 then swRoeHBar ql qr else swRoeQBar ql qr := rfl

@[simp, grind =]
theorem swRoeAvg_apply (ql qr : Fin 2 → ℝ) (i : Fin 2) :
    swRoeAvg ql qr i = if i = 0 then swRoeHBar ql qr else swRoeQBar ql qr := rfl

/-- `swRoeAvg ql qr` lies in `swDomain` whenever `ql, qr ∈ swDomain`. -/
theorem swRoeAvg_mem_swDomain {ql qr : Fin 2 → ℝ} (hql : ql ∈ swDomain) (hqr : qr ∈ swDomain) :
    swRoeAvg ql qr ∈ swDomain := swRoeHBar_pos hql hqr

/-- Diagonal idempotence `swRoeAvg q q = q` for `q ∈ swDomain`. -/
theorem swRoeAvg_self {q : Fin 2 → ℝ} (hq : q ∈ swDomain) : swRoeAvg q q = q := by
  ext i
  rcases finTwo_eq i with rfl | rfl
  · simp [swRoeAvg_apply]
  · simp [swRoeAvg_apply, swRoeQBar_self hq]

/-- Symmetry of `swRoeAvg`. -/
theorem swRoeAvg_comm (ql qr : Fin 2 → ℝ) : swRoeAvg ql qr = swRoeAvg qr ql := by
  ext i
  rcases finTwo_eq i with rfl | rfl
  · simp [swRoeAvg_apply, swRoeHBar_comm]
  · simp [swRoeAvg_apply, swRoeQBar_comm]

/-- Continuity of `swRoeAvg` at `(qHat, qHat)` for `qHat ∈ swDomain`. -/
theorem continuousAt_swRoeAvg {qHat : Fin 2 → ℝ} (hq : qHat ∈ swDomain) :
    ContinuousAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ swRoeAvg p.1 p.2) (qHat, qHat) := by
  rw [mem_swDomain] at hq
  have hsq_pos : 0 < Real.sqrt (qHat 0) := Real.sqrt_pos.mpr hq
  have hden_ne : Real.sqrt (qHat 0) + Real.sqrt (qHat 0) ≠ 0 := (add_pos hsq_pos hsq_pos).ne'
  refine continuousAt_pi.mpr fun i ↦ ?_
  have h0 : ContinuousAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (p.1 0 + p.2 0) / 2)
      (qHat, qHat) :=
    (((continuous_apply (0 : Fin 2)).comp continuous_fst).add
      ((continuous_apply (0 : Fin 2)).comp continuous_snd)).continuousAt.div_const 2
  rcases finTwo_eq i with rfl | rfl
  · exact h0
  · change ContinuousAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ swRoeQBar p.1 p.2) (qHat, qHat)
    have h1 : ContinuousAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 1 / Real.sqrt (p.1 0))
        (qHat, qHat) := ((continuous_apply (1 : Fin 2)).comp continuous_fst).continuousAt.div
      (((continuous_apply (0 : Fin 2)).comp continuous_fst).continuousAt.sqrt) hsq_pos.ne'
    have h2 : ContinuousAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2 1 / Real.sqrt (p.2 0))
        (qHat, qHat) := ((continuous_apply (1 : Fin 2)).comp continuous_snd).continuousAt.div
      (((continuous_apply (0 : Fin 2)).comp continuous_snd).continuousAt.sqrt) hsq_pos.ne'
    have h3 : ContinuousAt
        (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ Real.sqrt (p.1 0) + Real.sqrt (p.2 0))
        (qHat, qHat) := (((continuous_apply (0 : Fin 2)).comp continuous_fst).continuousAt.sqrt).add
      (((continuous_apply (0 : Fin 2)).comp continuous_snd).continuousAt.sqrt)
    have hd : ContinuousAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        (p.1 0 + p.2 0) / 2 * (p.1 1 / Real.sqrt (p.1 0) + p.2 1 / Real.sqrt (p.2 0)) /
          (Real.sqrt (p.1 0) + Real.sqrt (p.2 0))) (qHat, qHat) :=
      (h0.mul (h1.add h2)).div h3 hden_ne
    simpa only [swRoeQBar_def, swRoeHBar_def] using hd

/-- Diagonal limit `swRoeAvg p.1 p.2 → qHat` within `swDomain ×ˢ swDomain` for `qHat ∈ swDomain`. -/
theorem tendsto_swRoeAvg {qHat : Fin 2 → ℝ} (hq : qHat ∈ swDomain) :
    Tendsto (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ swRoeAvg p.1 p.2)
      (nhdsWithin (qHat, qHat) (swDomain ×ˢ swDomain)) (nhds qHat) := by
  have hlim := (continuousAt_swRoeAvg hq).tendsto.mono_left
    (nhdsWithin_le_nhds : nhdsWithin (qHat, qHat) (swDomain ×ˢ swDomain) ≤ nhds (qHat, qHat))
  simpa [swRoeAvg_self hq] using hlim

/-- Shallow Water Roe linearized matrix
`swRoeMatrix g ql qr = jacobianMatrix (swFlux g) (swRoeAvg ql qr)`. -/
def swRoeMatrix (g : ℝ) (ql qr : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  jacobianMatrix (swFlux g) (swRoeAvg ql qr)

theorem swRoeMatrix_def (g : ℝ) (ql qr : Fin 2 → ℝ) :
    swRoeMatrix g ql qr = jacobianMatrix (swFlux g) (swRoeAvg ql qr) := rfl

@[simp, grind =]
theorem swRoeMatrix_apply (g : ℝ) (ql qr : Fin 2 → ℝ) (i j : Fin 2) :
    swRoeMatrix g ql qr i j = jacobianMatrix (swFlux g) (swRoeAvg ql qr) i j := rfl

/-- Closed-form matrix expression for `swRoeMatrix g ql qr` on `swDomain`. -/
theorem swRoeMatrix_eq (g : ℝ) {ql qr : Fin 2 → ℝ} (hql : ql ∈ swDomain) (hqr : qr ∈ swDomain) :
    swRoeMatrix g ql qr =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => 1
        | 1, 0 => -(swRoeQBar ql qr) ^ 2 / (swRoeHBar ql qr) ^ 2 + g * swRoeHBar ql qr
        | 1, 1 => 2 * swRoeQBar ql qr / swRoeHBar ql qr := by
  rw [swRoeMatrix_def, jacobianMatrix_swFlux g (swRoeAvg_mem_swDomain hql hqr)]; rfl

/-- Diagonal evaluation `swRoeMatrix g q q = jacobianMatrix (swFlux g) q` for `q ∈ swDomain`. -/
theorem swRoeMatrix_self (g : ℝ) {q : Fin 2 → ℝ} (hq : q ∈ swDomain) :
    swRoeMatrix g q q = jacobianMatrix (swFlux g) q := by
  rw [swRoeMatrix_def, swRoeAvg_self hq]

/-- Discriminant of `swRoeMatrix g ql qr` equals `4 * g * swRoeHBar ql qr` on `swDomain`. -/
theorem trace_sq_sub_four_det_swRoeMatrix (g : ℝ) {ql qr : Fin 2 → ℝ}
    (hql : ql ∈ swDomain) (hqr : qr ∈ swDomain) :
    (swRoeMatrix g ql qr).trace ^ 2 - 4 * (swRoeMatrix g ql qr).det =
      4 * g * swRoeHBar ql qr := by
  rw [swRoeMatrix_def, trace_sq_sub_four_det_jacobianMatrix_swFlux g
    (swRoeAvg_mem_swDomain hql hqr)]; rfl

/-- Dry-bed non-diagonalizability witness: when $\bar{h} = 0$, any matrix of the form
$\bigl[\begin{smallmatrix} 0 & 1 \\ -u^2 & 2u \end{smallmatrix}\bigr]$ fails to be real
diagonalizable (`¬ IsRealDiagonalizable`). -/
theorem not_isRealDiagonalizable_swDryMatrix (u : ℝ) :
    ¬ IsRealDiagonalizable
      (Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => (0 : ℝ) | 0, 1 => 1 | 1, 0 => -u ^ 2 | 1, 1 => 2 * u) := by
  intro hss
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -u ^ 2 | 1, 1 => 2 * u
  rw [isRealDiagonalizable_iff_exists_basis] at hss
  obtain ⟨b, lam, hb⟩ := hss
  change ∀ p : Fin 2, M *ᵥ b p = lam p • b p at hb
  have hchar : ∀ p : Fin 2, lam p = u := fun p ↦ by
    have h0 := congr_fun (hb p) 0
    have h1 := congr_fun (hb p) 1
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      zero_mul, one_mul, zero_add, Pi.smul_apply, smul_eq_mul] at h0 h1
    by_cases hp0 : b p 0 = 0
    · exact absurd (funext fun k ↦ by rcases finTwo_eq k with rfl | rfl <;>
        [exact hp0; simpa [hp0] using h0]) (b.ne_zero p)
    · have hsq : (lam p - u) ^ 2 * b p 0 = 0 := by linear_combination -((lam p - 2 * u) * h0 + h1)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right hp0))
  have hvec : M *ᵥ (Pi.single 1 1) = u • (Pi.single 1 1) := by
    rw [← b.sum_repr (Pi.single 1 1), Fin.sum_univ_two, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hb 0, hb 1, hchar 0, hchar 1, smul_comm, smul_comm _ u, ← smul_add]
  have h01 := congr_fun hvec 0
  simp [M, Matrix.mulVec, dotProduct] at h01

/-! #### Parameter-Vector Derivation (`\label{eq:SWroe1}`, `\label{eq:SWroe2}`,
`\label{eq:AmatSW1}`) -/

private def swParamFlux (g : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then z 0 * z 1 else (z 1) ^ 2 + g * (z 0) ^ 4 / 2

private lemma swFlux_comp_quadParamInverse_eqOn (g : ℝ) :
    EqOn (swFlux g ∘ quadParamInverse) (swParamFlux g) {z : Fin 2 → ℝ | z 0 ≠ 0} := by
  intro z hz
  change z 0 ≠ 0 at hz
  ext i
  rcases finTwo_eq i with rfl | rfl
  · simp [swFlux_apply, quadParamInverse_apply, swParamFlux]
  · simp only [Function.comp_apply, swFlux_apply, quadParamInverse_apply, swPressure_def,
      swParamFlux, one_ne_zero, ↓reduceIte]
    field_simp [hz]

/-- Polynomial form of `swFlux g ∘ quadParamInverse` for `z 0 ≠ 0`:
`(z₀ z₁, z₁² + g z₀⁴ / 2)`. -/
theorem swFlux_comp_quadParamInverse (g : ℝ) {z : Fin 2 → ℝ} (hz : z 0 ≠ 0) :
    swFlux g (quadParamInverse z) =
      fun i ↦ if i = 0 then z 0 * z 1 else (z 1) ^ 2 + g * (z 0) ^ 4 / 2 :=
  swFlux_comp_quadParamInverse_eqOn g hz

private lemma contDiff_swParamFlux (g : ℝ) : ContDiff ℝ ⊤ (swParamFlux g) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  rcases finTwo_eq i with rfl | rfl
  · exact (contDiff_coord 0).mul (contDiff_coord 1)
  · have h1 := (contDiff_coord 1).pow 2
    have h0 := (((contDiff_coord 0).pow 4).const_smul g).div_const 2
    simpa [swParamFlux, smul_eq_mul] using h1.add h0

private lemma swFlux_comp_eventuallyEq (g : ℝ) {z : Fin 2 → ℝ} (hz : z 0 ≠ 0) :
    (swFlux g ∘ quadParamInverse) =ᶠ[nhds z] swParamFlux g :=
  Filter.eventuallyEq_of_mem
    ((isOpen_ne.preimage (continuous_apply (0 : Fin 2))).mem_nhds hz)
    (swFlux_comp_quadParamInverse_eqOn g)

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `swFlux g ∘ quadParamInverse` whenever `z 0 ≠ 0`. -/
theorem contDiffAt_swFlux_comp_quadParamInverse (g : ℝ) {z : Fin 2 → ℝ} (hz : z 0 ≠ 0) :
    ContDiffAt ℝ ⊤ (swFlux g ∘ quadParamInverse) z :=
  (contDiff_swParamFlux g).contDiffAt.congr_of_eventuallyEq (swFlux_comp_eventuallyEq g hz)

/-- Closed-form parameter Jacobian `jacobianMatrix (swFlux g ∘ quadParamInverse) z`:
`[[z₁, z₀], [2 g z₀³, 2 z₁]]` for `z 0 ≠ 0`. -/
theorem jacobianMatrix_swFlux_comp_quadParamInverse (g : ℝ) {z : Fin 2 → ℝ} (hz : z 0 ≠ 0) :
    jacobianMatrix (swFlux g ∘ quadParamInverse) z =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => z 1 | 0, 1 => z 0 | 1, 0 => 2 * g * (z 0) ^ 3 | 1, 1 => 2 * z 1 := by
  have hjac : jacobianMatrix (swFlux g ∘ quadParamInverse) z =
      jacobianMatrix (swParamFlux g) z := by
    ext i j
    rw [jacobianMatrix_apply, jacobianMatrix_apply, (swFlux_comp_eventuallyEq g hz).fderiv_eq]
  rw [hjac]
  ext i j
  rw [jacobianMatrix_apply_eq_deriv ((contDiff_swParamFlux g).contDiffAt.differentiableAt
    (by simp)) i j, Matrix.of_apply]
  rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl
  · rw [show (fun τ : ℝ ↦ swParamFlux g (z + τ • Pi.single 0 (1 : ℝ)) 0) =
        fun τ ↦ (z 0 + τ) * z 1 from funext fun τ ↦ by simp [swParamFlux],
      ((hasDerivAt_line_coord (z 0)).mul_const (z 1)).deriv]; simp
  · rw [show (fun τ : ℝ ↦ swParamFlux g (z + τ • Pi.single 1 (1 : ℝ)) 0) =
        fun τ ↦ z 0 * (z 1 + τ) from funext fun τ ↦ by simp [swParamFlux],
      ((hasDerivAt_line_coord (z 1)).const_mul (z 0)).deriv]; simp
  · rw [show (fun τ : ℝ ↦ swParamFlux g (z + τ • Pi.single 0 (1 : ℝ)) 1) =
        fun τ ↦ (z 1) ^ 2 + g * (z 0 + τ) ^ 4 / 2 from funext fun τ ↦ by simp [swParamFlux]]
    exact ((((((hasDerivAt_line_coord (z 0)).pow 4).const_mul g).div_const 2).const_add
      ((z 1) ^ 2)).congr_deriv (by ring)).deriv
  · rw [show (fun τ : ℝ ↦ swParamFlux g (z + τ • Pi.single 1 (1 : ℝ)) 1) =
        fun τ ↦ (z 1 + τ) ^ 2 + g * (z 0) ^ 4 / 2 from funext fun τ ↦ by simp [swParamFlux]]
    exact ((((hasDerivAt_line_coord (z 1)).pow 2).add_const (g * (z 0) ^ 4 / 2)).congr_deriv
      (by ring)).deriv

private lemma integral_affine_unit_sw (a b : ℝ) :
    ∫ ξ in (0 : ℝ)..1, (a + ξ * (b - a)) = (a + b) / 2 := by
  let F : ℝ → ℝ := fun ξ ↦ a * ξ + (b - a) * (ξ ^ 2 / 2)
  have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (a + ξ * (b - a)) ξ := fun ξ _ ↦
    (((hasDerivAt_id ξ).const_mul a).fun_add
      (((hasDerivAt_pow 2 ξ).div_const 2).const_mul (b - a))).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  dsimp only [F] at hftc; rw [hftc]; ring

private lemma integral_cube_affine_unit (a b : ℝ) :
    ∫ ξ in (0 : ℝ)..1, (a + ξ * (b - a)) ^ 3 = ((a + b) / 2) * ((a ^ 2 + b ^ 2) / 2) := by
  let d := b - a
  let F : ℝ → ℝ := fun ξ ↦
    a ^ 3 * ξ + (3 / 2 : ℝ) * a ^ 2 * d * ξ ^ 2 + a * d ^ 2 * ξ ^ 3 + (1 / 4 : ℝ) * d ^ 3 * ξ ^ 4
  have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((a + ξ * (b - a)) ^ 3) ξ := fun ξ _ ↦
    (((((hasDerivAt_id ξ).const_mul (a ^ 3)).fun_add
      ((hasDerivAt_pow 2 ξ).const_mul ((3 / 2 : ℝ) * a ^ 2 * d))).fun_add
      ((hasDerivAt_pow 3 ξ).const_mul (a * d ^ 2))).fun_add
      ((hasDerivAt_pow 4 ξ).const_mul ((1 / 4 : ℝ) * d ^ 3))).congr_deriv (by dsimp [d]; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  dsimp only [F, d] at hftc; rw [hftc]; ring

/-- Exact closed-form averaged parameter-to-flux matrix
`roeParamC (swFlux g) quadParamInverse zl zr` for `0 < zl 0` and `0 < zr 0`. -/
theorem roeParamC_swFlux_quadParamInverse (g : ℝ) {zl zr : Fin 2 → ℝ}
    (hzl : 0 < zl 0) (hzr : 0 < zr 0) :
    roeParamC (swFlux g) quadParamInverse zl zr =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (zl 1 + zr 1) / 2
        | 0, 1 => (zl 0 + zr 0) / 2
        | 1, 0 => 2 * g * ((zl 0 + zr 0) / 2) * ((zl 0 ^ 2 + zr 0 ^ 2) / 2)
        | 1, 1 => zl 1 + zr 1 := by
  ext i j
  rw [roeParamC_def, lineAvgJacobian_def, Matrix.of_apply]
  have hseg : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1,
      jacobianMatrix (swFlux g ∘ quadParamInverse) (zl + ξ • (zr - zl)) i j =
        match i, j with
        | 0, 0 => zl 1 + ξ * (zr 1 - zl 1)
        | 0, 1 => zl 0 + ξ * (zr 0 - zl 0)
        | 1, 0 => 2 * g * (zl 0 + ξ * (zr 0 - zl 0)) ^ 3
        | 1, 1 => 2 * (zl 1 + ξ * (zr 1 - zl 1)) := by
    intro ξ hξ
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hξ
    rw [jacobianMatrix_swFlux_comp_quadParamInverse g (seg_zero_pos hzl hzr hξ).ne']
    rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl <;> simp
  rw [intervalIntegral.integral_congr hseg]
  rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl <;>
    simp only [Matrix.of_apply]
  · exact integral_affine_unit_sw (zl 1) (zr 1)
  · exact integral_affine_unit_sw (zl 0) (zr 0)
  · rw [intervalIntegral.integral_const_mul, integral_cube_affine_unit]; ring
  · rw [intervalIntegral.integral_const_mul, integral_affine_unit_sw]; ring

/-- Parameter-to-flux matrix `roeParamC` evaluated at `(quadStateParam ql, quadStateParam qr)`
written in terms of `Z₀ = (√(ql₀) + √(qr₀)) / 2`, `Z₁ = (ql₁/√(ql₀) + qr₁/√(qr₀)) / 2`, and
`swRoeHBar ql qr`. -/
theorem roeParamC_swFlux_quadStateParam (g : ℝ) {ql qr : Fin 2 → ℝ}
    (hql : ql ∈ swDomain) (hqr : qr ∈ swDomain) :
    let Z0 := (Real.sqrt (ql 0) + Real.sqrt (qr 0)) / 2
    let Z1 := (ql 1 / Real.sqrt (ql 0) + qr 1 / Real.sqrt (qr 0)) / 2
    roeParamC (swFlux g) quadParamInverse (quadStateParam ql) (quadStateParam qr) =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => Z1
        | 0, 1 => Z0
        | 1, 0 => 2 * g * Z0 * swRoeHBar ql qr
        | 1, 1 => 2 * Z1 := by
  intro Z0 Z1
  rw [roeParamC_swFlux_quadParamInverse g (quadStateParam_zero_pos hql)
    (quadStateParam_zero_pos hqr)]
  ext i j
  rw [mem_swDomain] at hql hqr
  rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl
  · simp [Z1]
  · simp [Z0]
  · simp [Z0, swRoeHBar_def, Real.sq_sqrt hql.le, Real.sq_sqrt hqr.le]
  · simp [Z1]; ring

/-- Equivalence between Roe parameter-vector linearization `roeParamMatrix` and `swRoeMatrix`
on `swDomain`. -/
theorem roeParamMatrix_swFlux_eq_swRoeMatrix (g : ℝ) {ql qr : Fin 2 → ℝ}
    (hql : ql ∈ swDomain) (hqr : qr ∈ swDomain) :
    roeParamMatrix (swFlux g) quadParamInverse quadStateParam ql qr = swRoeMatrix g ql qr := by
  have hzl : 0 < quadStateParam ql 0 := quadStateParam_zero_pos hql
  have hzr : 0 < quadStateParam qr 0 := quadStateParam_zero_pos hqr
  have hsum_ne : quadStateParam ql 0 + quadStateParam qr 0 ≠ 0 := (add_pos hzl hzr).ne'
  rw [roeParamMatrix_def, roeParamC_swFlux_quadParamInverse g hzl hzr,
    inv_roeParamB_quadParamInverse hsum_ne, swRoeMatrix_eq g hql hqr]
  have hratio : swRoeQBar ql qr / swRoeHBar ql qr =
      (quadStateParam ql 1 + quadStateParam qr 1) /
        (quadStateParam ql 0 + quadStateParam qr 0) := by
    rw [swRoeQBar_div_swRoeHBar_eq_quadStateParam hql hqr]; field_simp [hsum_ne]
  have hbar_eq : swRoeHBar ql qr = (quadStateParam ql 0 ^ 2 + quadStateParam qr 0 ^ 2) / 2 := by
    rw [mem_swDomain] at hql hqr
    simp only [swRoeHBar_def, quadStateParam_zero, Real.sq_sqrt hql.le, Real.sq_sqrt hqr.le]
  ext i j
  rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
  · field_simp [hsum_ne]; ring
  · field_simp [hsum_ne]; ring
  · have hq_sq : -(swRoeQBar ql qr) ^ 2 / (swRoeHBar ql qr) ^ 2 =
        -(swRoeQBar ql qr / swRoeHBar ql qr) ^ 2 := by
      have hh := (swRoeHBar_pos hql hqr).ne'; field_simp [hh]
    rw [hq_sq, hratio, hbar_eq]; field_simp [hsum_ne]; ring
  · have h2q : 2 * swRoeQBar ql qr / swRoeHBar ql qr =
        2 * (swRoeQBar ql qr / swRoeHBar ql qr) := by ring
    rw [h2q, hratio]; field_simp [hsum_ne]; ring

/-! #### Proposition C.3: SW Roe Matrix Verification (`\label{app:RoeSW}`) -/

/-- Consistency property (i) for `swRoeMatrix g` on `swDomain`. -/
theorem isRoeConsistentOn_sw (g : ℝ) : IsRoeConsistentOn (swFlux g) swDomain (swRoeMatrix g) :=
  isRoeConsistentOn_jacobianMatrix_comp
    (fun _ hq ↦ (contDiffAt_swFlux g hq).of_le le_top)
    (fun _ hq ↦ tendsto_swRoeAvg hq)

/-- Hyperbolicity property (ii) for `swRoeMatrix g` on `swDomain` when `0 < g`. -/
theorem isRoeHyperbolicOn_sw {g : ℝ} (hg : 0 < g) : IsRoeHyperbolicOn swDomain (swRoeMatrix g) := by
  rw [isRoeHyperbolicOn_iff]
  intro ql hql qr hqr
  refine isRealDiagonalizable_of_trace_sq_sub_four_det_pos ?_
  rw [trace_sq_sub_four_det_swRoeMatrix g hql hqr]
  exact mul_pos (mul_pos (by norm_num) hg) (swRoeHBar_pos hql hqr)

/-- Pointwise Rankine–Hugoniot jump identity for `swRoeMatrix g` on `swDomain`. -/
theorem swRoeMatrix_mulVec (g : ℝ) {ql qr : Fin 2 → ℝ}
    (hql : ql ∈ swDomain) (hqr : qr ∈ swDomain) :
    swRoeMatrix g ql qr *ᵥ (qr - ql) = swFlux g qr - swFlux g ql := by
  rw [← roeParamMatrix_swFlux_eq_swRoeMatrix g hql hqr]
  have hzl : 0 < quadStateParam ql 0 := quadStateParam_zero_pos hql
  have hzr : 0 < quadStateParam qr 0 := quadStateParam_zero_pos hqr
  refine roeParamMatrix_mulVec (quadParamInverse_quadStateParam hql)
    (quadParamInverse_quadStateParam hqr)
    (fun ξ _ ↦ (contDiffAt_quadParamInverse 1 _))
    (fun ξ hξ ↦ (contDiffAt_swFlux_comp_quadParamInverse g (seg_zero_pos hzl hzr hξ).ne').of_le
      le_top)
    (isUnit_det_roeParamB_quadParamInverse (add_pos hzl hzr).ne')

/-- Rankine–Hugoniot property (iii) for `swRoeMatrix g` on `swDomain`. -/
theorem satisfiesRankineHugoniotOn_sw (g : ℝ) :
    SatisfiesRankineHugoniotOn (swFlux g) swDomain (swRoeMatrix g) :=
  fun _ hql _ hqr ↦ swRoeMatrix_mulVec g hql hqr

/-- Full Roe matrix theorem for the Shallow Water equations: for `0 < g`,
`swRoeMatrix g` satisfies consistency, hyperbolicity, and the Rankine–Hugoniot condition on
`swDomain`. -/
theorem isRoeMatrixOn_sw {g : ℝ} (hg : 0 < g) :
    IsRoeMatrixOn (swFlux g) swDomain (swRoeMatrix g) :=
  ⟨isRoeConsistentOn_sw g, isRoeHyperbolicOn_sw hg, satisfiesRankineHugoniotOn_sw g⟩

/-! #### Eigenvalues, Eigenvectors, and Wave Decomposition (`\label{eq:SWev}`) -/

/-- Shallow Water Roe characteristic eigenvalues `swRoeQBar / swRoeHBar ± √(g * swRoeHBar)`,
ordered with `p = 0` carrying `-` and `p = 1` carrying `+`. -/
def swRoeEigenvalue (g : ℝ) (ql qr : Fin 2 → ℝ) (p : Fin 2) : ℝ :=
  if p = 0 then swRoeQBar ql qr / swRoeHBar ql qr - Real.sqrt (g * swRoeHBar ql qr)
  else swRoeQBar ql qr / swRoeHBar ql qr + Real.sqrt (g * swRoeHBar ql qr)

theorem swRoeEigenvalue_def (g : ℝ) (ql qr : Fin 2 → ℝ) (p : Fin 2) :
    swRoeEigenvalue g ql qr p = if p = 0 then swRoeQBar ql qr / swRoeHBar ql qr -
      Real.sqrt (g * swRoeHBar ql qr) else swRoeQBar ql qr / swRoeHBar ql qr +
      Real.sqrt (g * swRoeHBar ql qr) := rfl

@[simp, grind =]
theorem swRoeEigenvalue_apply (g : ℝ) (ql qr : Fin 2 → ℝ) (p : Fin 2) :
    swRoeEigenvalue g ql qr p = if p = 0 then swRoeQBar ql qr / swRoeHBar ql qr -
      Real.sqrt (g * swRoeHBar ql qr) else swRoeQBar ql qr / swRoeHBar ql qr +
      Real.sqrt (g * swRoeHBar ql qr) := rfl

/-- Strict separation `swRoeEigenvalue g ql qr 0 < swRoeEigenvalue g ql qr 1` for `0 < g` and
`ql, qr ∈ swDomain`. -/
theorem swRoeEigenvalue_lt {g : ℝ} (hg : 0 < g) {ql qr : Fin 2 → ℝ}
    (hql : ql ∈ swDomain) (hqr : qr ∈ swDomain) :
    swRoeEigenvalue g ql qr 0 < swRoeEigenvalue g ql qr 1 := by
  have hc : 0 < Real.sqrt (g * swRoeHBar ql qr) :=
    Real.sqrt_pos.mpr (mul_pos hg (swRoeHBar_pos hql hqr))
  simp only [swRoeEigenvalue_apply, ↓reduceIte, one_ne_zero]; linarith

/-- Shallow Water Roe right eigenvectors `[1, swRoeEigenvalue g ql qr p]ᵀ`. -/
def swRoeRightEigvec (g : ℝ) (ql qr : Fin 2 → ℝ) (p : Fin 2) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 1 else swRoeEigenvalue g ql qr p

theorem swRoeRightEigvec_def (g : ℝ) (ql qr : Fin 2 → ℝ) (p : Fin 2) :
    swRoeRightEigvec g ql qr p = fun i ↦ if i = 0 then 1 else swRoeEigenvalue g ql qr p := rfl

@[simp, grind =]
theorem swRoeRightEigvec_apply (g : ℝ) (ql qr : Fin 2 → ℝ) (p i : Fin 2) :
    swRoeRightEigvec g ql qr p i = if i = 0 then 1 else swRoeEigenvalue g ql qr p := rfl

/-- Right-eigenvector matrix `[r¹ r²]` whose columns are `swRoeRightEigvec g ql qr 0` and
`swRoeRightEigvec g ql qr 1`. -/
def swRoeRightEigvecMatrix (g : ℝ) (ql qr : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i p : Fin 2 ↦ swRoeRightEigvec g ql qr p i

theorem swRoeRightEigvecMatrix_def (g : ℝ) (ql qr : Fin 2 → ℝ) :
    swRoeRightEigvecMatrix g ql qr = Matrix.of fun i p : Fin 2 ↦ swRoeRightEigvec g ql qr p i :=
  rfl

@[simp, grind =]
theorem swRoeRightEigvecMatrix_apply (g : ℝ) (ql qr : Fin 2 → ℝ) (i p : Fin 2) :
    swRoeRightEigvecMatrix g ql qr i p = swRoeRightEigvec g ql qr p i := rfl

/-- Explicit wave-strength coordinates `(a¹, a²) = [r¹, r²]⁻¹ (qr - ql)`. -/
def swRoeWaveStrength (g : ℝ) (ql qr : Fin 2 → ℝ) (p : Fin 2) : ℝ :=
  if p = 0 then (swRoeEigenvalue g ql qr 1 * (qr 0 - ql 0) - (qr 1 - ql 1)) /
    (2 * Real.sqrt (g * swRoeHBar ql qr))
  else ((qr 1 - ql 1) - swRoeEigenvalue g ql qr 0 * (qr 0 - ql 0)) /
    (2 * Real.sqrt (g * swRoeHBar ql qr))

theorem swRoeWaveStrength_def (g : ℝ) (ql qr : Fin 2 → ℝ) (p : Fin 2) :
    swRoeWaveStrength g ql qr p = if p = 0 then
      (swRoeEigenvalue g ql qr 1 * (qr 0 - ql 0) - (qr 1 - ql 1)) /
        (2 * Real.sqrt (g * swRoeHBar ql qr))
    else ((qr 1 - ql 1) - swRoeEigenvalue g ql qr 0 * (qr 0 - ql 0)) /
      (2 * Real.sqrt (g * swRoeHBar ql qr)) := rfl

@[simp, grind =]
theorem swRoeWaveStrength_apply (g : ℝ) (ql qr : Fin 2 → ℝ) (p : Fin 2) :
    swRoeWaveStrength g ql qr p = if p = 0 then
      (swRoeEigenvalue g ql qr 1 * (qr 0 - ql 0) - (qr 1 - ql 1)) /
        (2 * Real.sqrt (g * swRoeHBar ql qr))
    else ((qr 1 - ql 1) - swRoeEigenvalue g ql qr 0 * (qr 0 - ql 0)) /
      (2 * Real.sqrt (g * swRoeHBar ql qr)) := rfl

/-- Propagating Roe wave `W^p = a^p r^p`. -/
def swRoeWave (g : ℝ) (ql qr : Fin 2 → ℝ) (p : Fin 2) : Fin 2 → ℝ :=
  swRoeWaveStrength g ql qr p • swRoeRightEigvec g ql qr p

theorem swRoeWave_def (g : ℝ) (ql qr : Fin 2 → ℝ) (p : Fin 2) :
    swRoeWave g ql qr p = swRoeWaveStrength g ql qr p • swRoeRightEigvec g ql qr p := rfl

@[simp, grind =]
theorem swRoeWave_apply (g : ℝ) (ql qr : Fin 2 → ℝ) (p i : Fin 2) :
    swRoeWave g ql qr p i = swRoeWaveStrength g ql qr p * swRoeRightEigvec g ql qr p i := rfl

/-- Eigenvalue/eigenvector equation `swRoeMatrix g ql qr *ᵥ swRoeRightEigvec g ql qr p =
swRoeEigenvalue g ql qr p • swRoeRightEigvec g ql qr p` for `0 ≤ g` and `ql, qr ∈ swDomain`. -/
theorem swRoeMatrix_mulVec_rightEigvec {g : ℝ} (hg : 0 ≤ g) {ql qr : Fin 2 → ℝ}
    (hql : ql ∈ swDomain) (hqr : qr ∈ swDomain) (p : Fin 2) :
    swRoeMatrix g ql qr *ᵥ swRoeRightEigvec g ql qr p =
      swRoeEigenvalue g ql qr p • swRoeRightEigvec g ql qr p := by
  rw [swRoeMatrix_eq g hql hqr]
  have hh := swRoeHBar_pos hql hqr
  have hs : swRoeEigenvalue g ql qr p =
      swRoeQBar ql qr / swRoeHBar ql qr - Real.sqrt (g * swRoeHBar ql qr) ∨
      swRoeEigenvalue g ql qr p =
      swRoeQBar ql qr / swRoeHBar ql qr + Real.sqrt (g * swRoeHBar ql qr) := by
    rcases finTwo_eq p with rfl | rfl <;> simp [swRoeEigenvalue_apply]
  exact swJacMatrix_mulVec_eigvec hh.ne' hs (mul_nonneg hg hh.le)

/-- Matrix diagonalization `swRoeMatrix * R = R * diagonal swRoeEigenvalue` on `swDomain`. -/
theorem swRoeMatrix_mul_rightEigvecMatrix {g : ℝ} (hg : 0 ≤ g) {ql qr : Fin 2 → ℝ}
    (hql : ql ∈ swDomain) (hqr : qr ∈ swDomain) :
    swRoeMatrix g ql qr * swRoeRightEigvecMatrix g ql qr =
      swRoeRightEigvecMatrix g ql qr * Matrix.diagonal (swRoeEigenvalue g ql qr) := by
  ext i p
  have heig := congr_fun (swRoeMatrix_mulVec_rightEigvec hg hql hqr p) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, swRoeRightEigvecMatrix_apply,
    Matrix.diagonal_apply, mul_comm] using heig

/-- Exact determinant of the right-eigenvector matrix: `2 * √(g * swRoeHBar ql qr)`. -/
theorem det_swRoeRightEigvecMatrix (g : ℝ) (ql qr : Fin 2 → ℝ) :
    (swRoeRightEigvecMatrix g ql qr).det = 2 * Real.sqrt (g * swRoeHBar ql qr) := by
  rw [swRoeRightEigvecMatrix_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, swRoeRightEigvec_apply, swRoeEigenvalue_apply, ↓reduceIte,
    one_ne_zero, one_mul]
  ring

/-- Invertibility of `swRoeRightEigvecMatrix g ql qr` when `0 < g` and `ql, qr ∈ swDomain`. -/
theorem isUnit_det_swRoeRightEigvecMatrix {g : ℝ} (hg : 0 < g) {ql qr : Fin 2 → ℝ}
    (hql : ql ∈ swDomain) (hqr : qr ∈ swDomain) :
    IsUnit (swRoeRightEigvecMatrix g ql qr).det := by
  rw [det_swRoeRightEigvecMatrix]
  exact (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hg (swRoeHBar_pos hql hqr)))).ne'.isUnit

/-- Linear independence of the Shallow Water Roe right eigenvectors when `0 < g` and
`ql, qr ∈ swDomain`. -/
theorem linearIndependent_swRoeRightEigvec {g : ℝ} (hg : 0 < g) {ql qr : Fin 2 → ℝ}
    (hql : ql ∈ swDomain) (hqr : qr ∈ swDomain) :
    LinearIndependent ℝ (swRoeRightEigvec g ql qr) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : swRoeRightEigvecMatrix g ql qr *ᵥ c = 0 := by
    ext i; have hi := congr_fun hc i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, swRoeRightEigvecMatrix_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
  have hc0 : c = 0 := by
    calc c = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ c := (Matrix.one_mulVec c).symm
      _ = ((swRoeRightEigvecMatrix g ql qr)⁻¹ * swRoeRightEigvecMatrix g ql qr) *ᵥ c := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_det_swRoeRightEigvecMatrix hg hql hqr)]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
  exact fun p ↦ congr_fun hc0 p

/-- Explicit eigenvector basis of `jacobianMatrix (swFlux g) u` at `u ∈ swDomain` (`0 < g`) with
distinct eigenvalues `u 1 / u 0 ± √(g * u 0)` and eigenvectors `[1, u 1 / u 0 ± √(g * u 0)]`. -/
theorem exists_eigenBasis_swFlux {g : ℝ} (hg : 0 < g) {u : Fin 2 → ℝ} (hu : u ∈ swDomain) :
    ∃ b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ),
      b 0 = (fun i : Fin 2 ↦ if i = 0 then 1 else u 1 / u 0 - Real.sqrt (g * u 0)) ∧
      b 1 = (fun i : Fin 2 ↦ if i = 0 then 1 else u 1 / u 0 + Real.sqrt (g * u 0)) ∧
      jacobianMatrix (swFlux g) u *ᵥ b 0 = (u 1 / u 0 - Real.sqrt (g * u 0)) • b 0 ∧
      jacobianMatrix (swFlux g) u *ᵥ b 1 = (u 1 / u 0 + Real.sqrt (g * u 0)) • b 1 := by
  let R := swRoeRightEigvecMatrix g u u
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det R).mpr
    (isUnit_det_swRoeRightEigvecMatrix hg hu hu)
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ R *ᵥ v, map_add' := Matrix.mulVec_add R, map_smul' := Matrix.mulVec_smul R,
      invFun := fun v ↦ (U⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v,
      left_inv := fun x ↦ by dsimp only; rw [← hU, Matrix.mulVec_mulVec]; simp,
      right_inv := fun x ↦ by dsimp only; rw [← hU, Matrix.mulVec_mulVec]; simp }
  let b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := (Pi.basisFun ℝ (Fin 2)).map e
  have hbp : ∀ p : Fin 2, b p = swRoeRightEigvec g u u p := fun p ↦ by
    ext i; simp [b, e, R, Matrix.mulVec_single, swRoeRightEigvecMatrix_apply]
  have hb0 : b 0 = fun i : Fin 2 ↦ if i = 0 then 1 else u 1 / u 0 - Real.sqrt (g * u 0) := by
    rw [hbp 0]; ext i; simp [swRoeRightEigvec_apply, swRoeQBar_self hu]
  have hb1 : b 1 = fun i : Fin 2 ↦ if i = 0 then 1 else u 1 / u 0 + Real.sqrt (g * u 0) := by
    rw [hbp 1]; ext i; simp [swRoeRightEigvec_apply, swRoeQBar_self hu]
  exact ⟨b, hb0, hb1, hb0 ▸ jacobianMatrix_swFlux_mulVec_eigvec hg.le hu (Or.inl rfl),
    hb1 ▸ jacobianMatrix_swFlux_mulVec_eigvec hg.le hu (Or.inr rfl)⟩

private lemma swRoeRightEigvecMatrix_mulVec_waveStrength {g : ℝ} (hg : 0 < g) {ql qr : Fin 2 → ℝ}
    (hql : ql ∈ swDomain) (hqr : qr ∈ swDomain) :
    swRoeRightEigvecMatrix g ql qr *ᵥ swRoeWaveStrength g ql qr = qr - ql := by
  have hsq : Real.sqrt (g * swRoeHBar ql qr) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hg (swRoeHBar_pos hql hqr))).ne'
  have hdiff : swRoeEigenvalue g ql qr 1 - swRoeEigenvalue g ql qr 0 =
      2 * Real.sqrt (g * swRoeHBar ql qr) := by
    simp only [swRoeEigenvalue_apply, one_ne_zero, ↓reduceIte]; ring
  ext i; rcases finTwo_eq i with rfl | rfl <;> simp only [Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, swRoeRightEigvecMatrix_apply, swRoeRightEigvec_apply, swRoeWaveStrength_apply,
    ↓reduceIte, one_ne_zero, one_mul, Pi.sub_apply] <;> field_simp [hsq]
  · linear_combination (qr 0 - ql 0) * hdiff
  · linear_combination (qr 1 - ql 1) * hdiff

/-- Matrix-inverse formula `swRoeWaveStrength g ql qr = [r¹, r²]⁻¹ *ᵥ (qr - ql)`. -/
theorem swRoeWaveStrength_eq_inv_mulVec {g : ℝ} (hg : 0 < g) {ql qr : Fin 2 → ℝ}
    (hql : ql ∈ swDomain) (hqr : qr ∈ swDomain) :
    swRoeWaveStrength g ql qr = (swRoeRightEigvecMatrix g ql qr)⁻¹ *ᵥ (qr - ql) := by
  calc swRoeWaveStrength g ql qr
      = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ swRoeWaveStrength g ql qr := (Matrix.one_mulVec _).symm
    _ = ((swRoeRightEigvecMatrix g ql qr)⁻¹ * swRoeRightEigvecMatrix g ql qr) *ᵥ
          swRoeWaveStrength g ql qr := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_det_swRoeRightEigvecMatrix hg hql hqr)]
    _ = (swRoeRightEigvecMatrix g ql qr)⁻¹ *ᵥ (qr - ql) := by
        rw [← Matrix.mulVec_mulVec, swRoeRightEigvecMatrix_mulVec_waveStrength hg hql hqr]

/-- Exact wave decomposition `∑ p, a^p r^p = qr - ql`. -/
theorem sum_swRoeWaveStrength_smul_rightEigvec {g : ℝ} (hg : 0 < g) {ql qr : Fin 2 → ℝ}
    (hql : ql ∈ swDomain) (hqr : qr ∈ swDomain) :
    ∑ p : Fin 2, swRoeWaveStrength g ql qr p • swRoeRightEigvec g ql qr p = qr - ql := by
  ext i; have hi := congr_fun (swRoeRightEigvecMatrix_mulVec_waveStrength hg hql hqr) i
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, swRoeRightEigvecMatrix_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi

/-- Conservative fluctuation identity for the Shallow Water Roe solver:
`fluctNeg s W + fluctPos s W = swFlux g qr - swFlux g ql`. -/
theorem fluctNeg_add_fluctPos_swRoe {g : ℝ} (hg : 0 < g) {ql qr : Fin 2 → ℝ}
    (hql : ql ∈ swDomain) (hqr : qr ∈ swDomain) :
    fluctNeg (swRoeEigenvalue g ql qr) (swRoeWave g ql qr) +
        fluctPos (swRoeEigenvalue g ql qr) (swRoeWave g ql qr) =
      swFlux g qr - swFlux g ql := by
  refine fluctNeg_add_fluctPos_of_eigen (swRoeMatrix g ql qr) (swRoeEigenvalue g ql qr)
    (swRoeWave g ql qr) ql qr (swFlux g ql) (swFlux g qr) ?_ ?_ (swRoeMatrix_mulVec g hql hqr)
  · intro p; rw [swRoeWave_def, Matrix.mulVec_smul,
      swRoeMatrix_mulVec_rightEigvec hg.le hql hqr p, smul_comm]
  · simpa [swRoeWave_def] using sum_swRoeWaveStrength_smul_rightEigvec hg hql hqr

/-- Exact periodic discrete conservation of water depth and momentum under the high-resolution
Godunov update driven by the Shallow Water Roe solver. -/
theorem sw_godunov_periodic_conservation {g : ℝ} (hg : 0 < g) (dt dx : ℝ)
    {N : ℕ} (hN : 2 ≤ N) (Q₀ : Fin N → Fin 2 → ℝ) (hQ₀ : ∀ k : Fin N, Q₀ k ∈ swDomain)
    (corr : ℤ → Fin 2 → ℝ) (hcorr : ∀ j : ℤ, corr (j + N) = corr j) :
    let Q := periodicGhostExtend hN Q₀
    let s := fun j : ℤ ↦ swRoeEigenvalue g (Q j) (Q (j + 1))
    let W := fun j : ℤ ↦ swRoeWave g (Q j) (Q (j + 1))
    ∑ i ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        godunovHRStep dt dx (fluctPos (s (i - 1)) (W (i - 1))) (fluctNeg (s i) (W i))
          (corr (i - 1)) (corr i) (Q i) =
      ∑ k : Fin N, Q₀ k := by
  intro Q s W
  have hmem : ∀ j : ℤ, Q j ∈ swDomain := fun j ↦ by
    dsimp only [Q]; rw [periodicGhostExtend_def]; exact hQ₀ _
  have hQper : ∀ j : ℤ, Q (j + (N : ℤ)) = Q j := periodicGhostExtend_add_nat hN Q₀
  have hneg : ∀ j : ℤ, fluctNeg (s (j + N)) (W (j + N)) = fluctNeg (s j) (W j) := fun j ↦ by
    have hstep : Q (j + (N : ℤ) + 1) = Q (j + 1) := by
      rw [show j + (N : ℤ) + 1 = (j + 1) + (N : ℤ) by omega]; exact hQper (j + 1)
    dsimp only [s, W]; rw [hQper j, hstep]
  exact sum_periodicGhostExtend_godunovHRStep_eq dt dx (swFlux g) hN Q₀
    (fun j ↦ fluctPos (s j) (W j)) (fun j ↦ fluctNeg (s j) (W j)) corr hneg hcorr
    fun j ↦ fluctNeg_add_fluctPos_swRoe hg (hmem j) (hmem (j + 1))

end ShallowWaterRoe

/-! ### 3. Section 4.3 GoRINNs Shallow Water Pressure Closure (`\label{eq:unSW}`) -/

section GoRINNsSW

/-- Known Shallow Water convective flux `f_K([h, q]) = [q, q ^ 2 / h]`. -/
def swKnownFlux (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then u 1 else (u 1) ^ 2 / u 0

theorem swKnownFlux_def (u : Fin 2 → ℝ) :
    swKnownFlux u = fun i ↦ if i = 0 then u 1 else (u 1) ^ 2 / u 0 := rfl

@[simp, grind =]
theorem swKnownFlux_apply (u : Fin 2 → ℝ) (i : Fin 2) :
    swKnownFlux u i = if i = 0 then u 1 else (u 1) ^ 2 / u 0 := rfl

/-- Unknown Shallow Water pressure flux shell `f_U(u, n) = [0, n₀]`. -/
def swUnknownFlux (_ : Fin 2 → ℝ) (n : Fin 1 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 0 else n 0

theorem swUnknownFlux_def (u : Fin 2 → ℝ) (n : Fin 1 → ℝ) :
    swUnknownFlux u n = fun i ↦ if i = 0 then 0 else n 0 := rfl

@[simp, grind =]
theorem swUnknownFlux_apply (u : Fin 2 → ℝ) (n : Fin 1 → ℝ) (i : Fin 2) :
    swUnknownFlux u n i = if i = 0 then 0 else n 0 := rfl

/-- Analytic true hydrostatic pressure closure `N_true(u) = [swPressure g (u 0)]`. -/
def swTruePressureClosure (g : ℝ) (u : Fin 2 → ℝ) (_ : Fin 1) : ℝ := swPressure g (u 0)

theorem swTruePressureClosure_def (g : ℝ) (u : Fin 2 → ℝ) :
    swTruePressureClosure g u = fun _ ↦ swPressure g (u 0) := rfl

@[simp, grind =]
theorem swTruePressureClosure_apply (g : ℝ) (u : Fin 2 → ℝ) (m : Fin 1) :
    swTruePressureClosure g u m = swPressure g (u 0) := rfl

/-- Combining `swKnownFlux`, `swUnknownFlux`, and `swTruePressureClosure g` recovers `swFlux g`. -/
theorem partiallyKnownFlux_swTruePressureClosure (g : ℝ) :
    partiallyKnownFlux swKnownFlux swUnknownFlux (swTruePressureClosure g) = swFlux g := by
  ext u i
  rcases finTwo_eq i with rfl | rfl <;>
    simp [partiallyKnownFlux_apply, swKnownFlux_apply, swUnknownFlux_apply,
      swTruePressureClosure_apply, swFlux_apply]

/-- `C^ω` smoothness of `swKnownFlux` whenever `u 0 ≠ 0`. -/
theorem contDiffAt_swKnownFlux {u : Fin 2 → ℝ} (hu : u 0 ≠ 0) : ContDiffAt ℝ ⊤ swKnownFlux u := by
  refine contDiffAt_pi.mpr fun i ↦ ?_
  rcases finTwo_eq i with rfl | rfl
  · simpa [swKnownFlux_def] using (contDiff_coord 1).contDiffAt
  · simpa [swKnownFlux_def] using contDiffAt_sq_div hu

/-- Differentiability of `swKnownFlux` whenever `u 0 ≠ 0`. -/
theorem differentiableAt_swKnownFlux {u : Fin 2 → ℝ} (hu : u 0 ≠ 0) :
    DifferentiableAt ℝ swKnownFlux u :=
  (contDiffAt_swKnownFlux hu).differentiableAt (by simp)

/-- Closed-form Jacobian matrix of `swKnownFlux` whenever `u 0 ≠ 0`:
`[[0, 1], [-u₁² / u₀², 2 * u₁ / u₀]]`. -/
theorem jacobianMatrix_swKnownFlux {u : Fin 2 → ℝ} (hu : u 0 ≠ 0) :
    jacobianMatrix swKnownFlux u =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => 1
        | 1, 0 => -(u 1) ^ 2 / (u 0) ^ 2
        | 1, 1 => 2 * u 1 / u 0 := by
  have hp : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (deriv (fun _ : ℝ ↦ (0 : ℝ)) (u 0)) (u 0) := by
    rw [deriv_const]; exact hasDerivAt_const (u 0) (0 : ℝ)
  have hfun : swKnownFlux = fun x : Fin 2 → ℝ ↦ fun i : Fin 2 ↦
      if i = 0 then x 1 else (x 1) ^ 2 / x 0 + (0 : ℝ) := by
    ext x i; rcases finTwo_eq i with rfl | rfl <;> simp [swKnownFlux_apply]
  rw [hfun, jacobianMatrix_swConvectivePlus (fun _ ↦ 0) u hu hp]
  ext i j; rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl <;> simp

/-- Global `C^ω` smoothness of `Function.uncurry swUnknownFlux`. -/
theorem contDiff_swUnknownFlux : ContDiff ℝ ⊤ (Function.uncurry swUnknownFlux) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  rcases finTwo_eq i with rfl | rfl
  · change ContDiff ℝ ⊤ (fun _ : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ (0 : ℝ)); exact contDiff_const
  · change ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ p.2 0)
    exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp contDiff_snd

/-- Global differentiability of `Function.uncurry swUnknownFlux`. -/
theorem differentiableAt_swUnknownFlux (p : (Fin 2 → ℝ) × (Fin 1 → ℝ)) :
    DifferentiableAt ℝ (Function.uncurry swUnknownFlux) p :=
  contDiff_swUnknownFlux.contDiffAt.differentiableAt (by simp)

/-- Known-flux Rankine–Hugoniot condition for `swKnownFlux`: for any `ql, qr ∈ swDomain` and
any nonzero `hBar ≠ 0`, choosing `qBar = hBar * (ql₁/√ql₀ + qr₁/√qr₀) / (√ql₀ + √qr₀)` satisfies
`SatisfiesKnownRoeCond swKnownFlux (fun i ↦ if i = 0 then hBar else qBar) ql qr`. -/
theorem satisfiesKnownRoeCond_swKnownFlux {ql qr : Fin 2 → ℝ}
    (hql : ql ∈ swDomain) (hqr : qr ∈ swDomain) {hBar : ℝ} (hh : hBar ≠ 0) :
    let qBar := hBar * (ql 1 / Real.sqrt (ql 0) + qr 1 / Real.sqrt (qr 0)) /
      (Real.sqrt (ql 0) + Real.sqrt (qr 0))
    SatisfiesKnownRoeCond swKnownFlux (fun i : Fin 2 ↦ if i = 0 then hBar else qBar) ql qr := by
  intro qBar
  rw [satisfiesKnownRoeCond_iff, jacobianMatrix_swKnownFlux (by simp [hh])]
  rw [mem_swDomain] at hql hqr
  have ha_pos : 0 < Real.sqrt (ql 0) := Real.sqrt_pos.mpr hql
  have hb_pos : 0 < Real.sqrt (qr 0) := Real.sqrt_pos.mpr hqr
  ext i
  rcases finTwo_eq i with rfl | rfl
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, swKnownFlux_apply]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Pi.sub_apply,
      swKnownFlux_apply, one_ne_zero, ↓reduceIte]
    exact swConvective_roe_id (ql 0) (qr 0) (Real.sqrt (ql 0)) (Real.sqrt (qr 0))
      (ql 1) (qr 1) hBar ha_pos.ne' hb_pos.ne' (add_pos ha_pos hb_pos).ne' hh
      (Real.sq_sqrt hql.le) (Real.sq_sqrt hqr.le)

/-- Specialization of `satisfiesKnownRoeCond_swKnownFlux` to `swRoeAvg ql qr` on `swDomain`. -/
theorem satisfiesKnownRoeCond_swKnownFlux_swRoeAvg {ql qr : Fin 2 → ℝ}
    (hql : ql ∈ swDomain) (hqr : qr ∈ swDomain) :
    SatisfiesKnownRoeCond swKnownFlux (swRoeAvg ql qr) ql qr := by
  simpa [swRoeAvg_def, swRoeQBar_def] using
    satisfiesKnownRoeCond_swKnownFlux hql hqr (swRoeHBar_pos hql hqr).ne'

private lemma fderiv_swUnknownFlux_apply (qBar v : Fin 2 → ℝ) (n w : Fin 1 → ℝ) :
    fderiv ℝ (fun x ↦ swUnknownFlux x n) qBar v = 0 ∧
      fderiv ℝ (swUnknownFlux qBar) n w = fun i : Fin 2 ↦ if i = 0 then 0 else w 0 := by
  have hc : fderiv ℝ (fun _ : Fin 2 → ℝ ↦ swUnknownFlux qBar n) qBar = 0 :=
    fderiv_const_apply (swUnknownFlux qBar n)
  have hlin : HasFDerivAt (swUnknownFlux qBar)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then 0 else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) n :=
    hasFDerivAt_pi.mpr fun i ↦ by
      rcases finTwo_eq i with rfl | rfl
      · exact hasFDerivAt_const (0 : ℝ) n
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  refine ⟨by change fderiv ℝ (fun _ : Fin 2 → ℝ ↦ swUnknownFlux qBar n) qBar v = 0; rw [hc]; rfl,
    ?_⟩
  rw [hlin.fderiv]; ext i; rcases finTwo_eq i with rfl | rfl <;> simp

private lemma hasDerivAt_update_coord {qBar : Fin 2 → ℝ} (d : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ Function.update qBar d t) (Pi.single d (1 : ℝ)) (qBar d) := by
  rw [show (fun t : ℝ ↦ Function.update qBar d t) =
      fun t ↦ qBar + (t - qBar d) • Pi.single d (1 : ℝ) from funext fun t ↦ funext fun k ↦ by
        by_cases hk : k = d <;> simp [hk]]
  simpa using (((hasDerivAt_id (qBar d)).sub_const (qBar d)).smul_const
    (Pi.single d (1 : ℝ))).const_add qBar

private lemma fderiv_coord_eq_partial {N : (Fin 2 → ℝ) → (Fin 1 → ℝ)} {qBar : Fin 2 → ℝ}
    (hN : DifferentiableAt ℝ N qBar) (d : Fin 2) :
    fderiv ℝ N qBar (Pi.single d 1) 0 =
      deriv (fun t : ℝ ↦ N (Function.update qBar d t) 0) (qBar d) := by
  have hfd : HasFDerivAt N (fderiv ℝ N qBar) (Function.update qBar d (qBar d)) := by
    rw [Function.update_eq_self]; exact hN.hasFDerivAt
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt
    (qBar d) (hfd.comp_hasDerivAt (qBar d) (hasDerivAt_update_coord d))).deriv.symm

/-- The first coordinate of `rhResidualVec swUnknownFlux N qBar ql qr` vanishes identically. -/
@[grind =]
theorem rhResidualVec_swUnknownFlux_zero (N : (Fin 2 → ℝ) → (Fin 1 → ℝ))
    (qBar ql qr : Fin 2 → ℝ) : rhResidualVec swUnknownFlux N qBar ql qr 0 = 0 := by
  rw [rhResidualVec_eq_fderiv]
  obtain ⟨h0, h1⟩ := fderiv_swUnknownFlux_apply qBar (qr - ql) (N qBar) (fderiv ℝ N qBar (qr - ql))
  simp only [Pi.sub_apply, Pi.add_apply, swUnknownFlux_apply, ↓reduceIte, sub_self, sub_zero]
  rw [h0, h1]; simp

/-- Exact Fréchet-derivative formula for the second coordinate of `rhResidualVec swUnknownFlux`. -/
theorem rhResidualVec_swUnknownFlux_one (N : (Fin 2 → ℝ) → (Fin 1 → ℝ))
    (qBar ql qr : Fin 2 → ℝ) :
    rhResidualVec swUnknownFlux N qBar ql qr 1 =
      fderiv ℝ N qBar (Pi.single 0 1) 0 * (qr 0 - ql 0) +
        fderiv ℝ N qBar (Pi.single 1 1) 0 * (qr 1 - ql 1) - (N qr 0 - N ql 0) := by
  rw [rhResidualVec_eq_fderiv]
  obtain ⟨h0, h1⟩ := fderiv_swUnknownFlux_apply qBar (qr - ql) (N qBar) (fderiv ℝ N qBar (qr - ql))
  have hdecomp : qr - ql =
      (qr 0 - ql 0) • Pi.single 0 (1 : ℝ) + (qr 1 - ql 1) • Pi.single 1 (1 : ℝ) := by
    ext i; rcases finTwo_eq i with rfl | rfl <;> simp
  simp only [Pi.sub_apply, Pi.add_apply, swUnknownFlux_apply, one_ne_zero, ↓reduceIte]
  rw [h0, h1, hdecomp, map_add, map_smul, map_smul]; simp [smul_eq_mul, mul_comm]

/-- Partial-derivative reduction for `rhResidualVec swUnknownFlux` at a point `qBar` where `N`
is differentiable. -/
theorem rhResidualVec_swUnknownFlux_one_of_differentiableAt
    {N : (Fin 2 → ℝ) → (Fin 1 → ℝ)} {qBar : Fin 2 → ℝ} (hN : DifferentiableAt ℝ N qBar)
    (ql qr : Fin 2 → ℝ) :
    rhResidualVec swUnknownFlux N qBar ql qr 1 =
      deriv (fun h : ℝ ↦ N (Function.update qBar 0 h) 0) (qBar 0) * (qr 0 - ql 0) +
        deriv (fun q : ℝ ↦ N (Function.update qBar 1 q) 0) (qBar 1) * (qr 1 - ql 1) -
        (N qr 0 - N ql 0) := by
  rw [rhResidualVec_swUnknownFlux_one, fderiv_coord_eq_partial hN 0, fderiv_coord_eq_partial hN 1]

/-- Exact Shallow Water residual reduction at `swRoeAvg ql qr`:
`∂_h N(h̄, q̄) * (h_r - h_l) + ∂_q N(h̄, q̄) * (q_r - q_l) - (N(q_r) - N(q_l))`. -/
theorem rhResidualVec_swUnknownFlux_swRoeAvg_one
    {N : (Fin 2 → ℝ) → (Fin 1 → ℝ)} {ql qr : Fin 2 → ℝ}
    (hN : DifferentiableAt ℝ N (swRoeAvg ql qr)) :
    rhResidualVec swUnknownFlux N (swRoeAvg ql qr) ql qr 1 =
      deriv (fun h : ℝ ↦ N (Function.update (swRoeAvg ql qr) 0 h) 0) (swRoeHBar ql qr) *
          (qr 0 - ql 0) +
        deriv (fun q : ℝ ↦ N (Function.update (swRoeAvg ql qr) 1 q) 0) (swRoeQBar ql qr) *
          (qr 1 - ql 1) -
        (N qr 0 - N ql 0) := by
  simpa [swRoeAvg_apply] using rhResidualVec_swUnknownFlux_one_of_differentiableAt hN ql qr

/-- The first coordinate of `sumRH swUnknownFlux N Q qBar Nc n` vanishes identically. -/
@[grind =]
theorem sumRH_swUnknownFlux_zero {nt : ℕ} (N : (Fin 2 → ℝ) → (Fin 1 → ℝ))
    (Q qBar : Fin nt → ℤ → Fin 2 → ℝ) (Nc : ℕ) (n : Fin nt) :
    sumRH swUnknownFlux N Q qBar Nc n 0 = 0 := by
  rw [sumRH_apply]; exact Finset.sum_eq_zero fun i _ ↦ rhResidualVec_swUnknownFlux_zero N _ _ _

/-- Exact reduced formula for the summed Rankine–Hugoniot loss vector `sumRH swUnknownFlux`
along the Shallow Water Roe average state `swRoeAvg`. -/
theorem sumRH_swUnknownFlux_swRoeAvg_one {nt : ℕ} (N : (Fin 2 → ℝ) → (Fin 1 → ℝ))
    (Q : Fin nt → ℤ → Fin 2 → ℝ) (Nc : ℕ) (n : Fin nt)
    (hN : ∀ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ),
      DifferentiableAt ℝ N (swRoeAvg (Q n (i - 1)) (Q n i))) :
    sumRH swUnknownFlux N Q (fun m i ↦ swRoeAvg (Q m (i - 1)) (Q m i)) Nc n 1 =
      ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ),
        (deriv (fun h : ℝ ↦ N (Function.update (swRoeAvg (Q n (i - 1)) (Q n i)) 0 h) 0)
            (swRoeHBar (Q n (i - 1)) (Q n i)) * (Q n i 0 - Q n (i - 1) 0) +
          deriv (fun q : ℝ ↦ N (Function.update (swRoeAvg (Q n (i - 1)) (Q n i)) 1 q) 0)
            (swRoeQBar (Q n (i - 1)) (Q n i)) * (Q n i 1 - Q n (i - 1) 1) -
          (N (Q n i) 0 - N (Q n (i - 1)) 0)) := by
  rw [sumRH_apply]
  exact Finset.sum_congr rfl fun i hi ↦ rhResidualVec_swUnknownFlux_swRoeAvg_one (hN i hi)

/-- Cellwise least-squares Rankine–Hugoniot loss `gorinnVecRHLoss swUnknownFlux` reduces to the
sum of squares of the second residual coordinate. -/
theorem gorinnVecRHLoss_swUnknownFlux {nt : ℕ} (N : (Fin 2 → ℝ) → (Fin 1 → ℝ))
    (Q qBar : Fin nt → ℤ → Fin 2 → ℝ) (Nc : ℕ) :
    gorinnVecRHLoss swUnknownFlux N Q qBar Nc =
      ∑ n : Fin nt, ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ),
        (rhResidualVec swUnknownFlux N (qBar n i) (Q n (i - 1)) (Q n i) 1) ^ 2 := by
  rw [gorinnVecRHLoss_def]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, WithLp.ofLp_toLp,
    rhResidualVec_swUnknownFlux_zero, zero_pow two_ne_zero, zero_add]

private lemma fderiv_swTruePressureClosure (g : ℝ) (u : Fin 2 → ℝ) :
    fderiv ℝ (swTruePressureClosure g) u =
      ContinuousLinearMap.pi fun _ : Fin 1 ↦
        (g * u 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 :=
  (hasFDerivAt_pi.mpr fun _ ↦ (hasDerivAt_swPressure g (u 0)).comp_hasFDerivAt u
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt).fderiv

/-- `SatisfiesUnknownRoeCond` holds identically for the true hydrostatic pressure closure
`swTruePressureClosure g` at `swRoeAvg ql qr`. -/
theorem satisfiesUnknownRoeCond_swTruePressureClosure (g : ℝ) (ql qr : Fin 2 → ℝ) :
    SatisfiesUnknownRoeCond swUnknownFlux (swTruePressureClosure g) (swRoeAvg ql qr) ql qr := by
  rw [← rhResidualVec_eq_zero_iff]; ext i; rcases finTwo_eq i with rfl | rfl
  · rw [Pi.zero_apply, rhResidualVec_swUnknownFlux_zero]
  · rw [rhResidualVec_swUnknownFlux_one, Pi.zero_apply, fderiv_swTruePressureClosure]
    simp only [ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one, Pi.single_eq_of_ne zero_ne_one, mul_zero,
      swRoeAvg_apply, ↓reduceIte, swRoeHBar_def, swTruePressureClosure_apply, swPressure_def]; ring

/-- The GoRINNs Roe matrix evaluated with `swTruePressureClosure g` and `swRoeAvg` coincides
identically with `swRoeMatrix g`. -/
theorem gorinnRoeMatrix_swTruePressureClosure (g : ℝ) (ql qr : Fin 2 → ℝ) :
    gorinnRoeMatrix swKnownFlux swUnknownFlux (swTruePressureClosure g) swRoeAvg ql qr =
      swRoeMatrix g ql qr := by
  rw [gorinnRoeMatrix_def, partiallyKnownFlux_swTruePressureClosure, swRoeMatrix_def]

/-- Exact vanishing of the cellwise Rankine–Hugoniot loss `gorinnVecRHLoss` for the true
hydrostatic pressure closure `swTruePressureClosure g` along `swRoeAvg`. -/
theorem gorinnVecRHLoss_swTruePressureClosure (g : ℝ) {nt : ℕ}
    (Q : Fin nt → ℤ → Fin 2 → ℝ) (Nc : ℕ) :
    gorinnVecRHLoss swUnknownFlux (swTruePressureClosure g) Q
      (fun n i ↦ swRoeAvg (Q n (i - 1)) (Q n i)) Nc = 0 := by
  rw [gorinnVecRHLoss_eq_zero_iff]
  exact fun n i _ ↦ satisfiesUnknownRoeCond_swTruePressureClosure g (Q n (i - 1)) (Q n i)

/-- Full GoRINNs Roe-matrix certification (`gorinn_isRoeMatrixOn`) for the true SW pressure
closure `swTruePressureClosure g` on `swDomain` when `0 < g`. -/
theorem isRoeMatrixOn_gorinn_swTruePressureClosure {g : ℝ} (hg : 0 < g) :
    IsRoeMatrixOn (partiallyKnownFlux swKnownFlux swUnknownFlux (swTruePressureClosure g))
      swDomain (gorinnRoeMatrix swKnownFlux swUnknownFlux (swTruePressureClosure g) swRoeAvg) := by
  have hN_c1 : ContDiff ℝ 1 (swTruePressureClosure g) := contDiff_pi.mpr fun _ ↦
    ((contDiff_swPressure g).of_le le_top).comp ((contDiff_coord 0).of_le le_top)
  refine gorinn_isRoeMatrixOn (fun _ hq ↦ (contDiffAt_swKnownFlux hq.ne').of_le le_top)
    (fun _ _ ↦ contDiff_swUnknownFlux.contDiffAt.of_le le_top) (fun _ _ ↦ hN_c1.contDiffAt)
    (fun _ hq ↦ tendsto_swRoeAvg hq)
    (fun ql hql qr hqr ↦ differentiableAt_swKnownFlux (swRoeHBar_pos hql hqr).ne')
    (fun _ _ _ _ ↦ differentiableAt_swUnknownFlux _)
    (fun _ _ _ _ ↦ (hN_c1.differentiable one_ne_zero) _)
    (fun ql hql qr hqr ↦ by
      rw [gorinnRoeMatrix_swTruePressureClosure]; exact isRoeHyperbolicOn_sw hg ql hql qr hqr)
    (fun _ hql _ hqr ↦ satisfiesKnownRoeCond_swKnownFlux_swRoeAvg hql hqr)
    (fun ql _ qr _ ↦ satisfiesUnknownRoeCond_swTruePressureClosure g ql qr)

/-! #### 5-Neuron `witnessParams` Instantiations and Concrete SW Witness -/

private lemma witnessParams_coord0_deriv_pos (x : ℝ) :
    0 < deriv (fun t : ℝ ↦ gorinnNet witnessParams (fun i : Fin 2 ↦ if i = 0 then t else 0)) x := by
  let e0 : Fin 2 → ℝ := Pi.single 0 1
  have hfun : (fun t : ℝ ↦ gorinnNet witnessParams (fun i : Fin 2 ↦ if i = 0 then t else 0)) =
      fun t : ℝ ↦ gorinnNet witnessParams (t • e0) :=
    funext fun t ↦ congr_arg (gorinnNet witnessParams)
      (funext fun i ↦ by rcases finTwo_eq i with rfl | rfl <;> simp [e0])
  have hhas : HasDerivAt (fun t : ℝ ↦ gorinnNet witnessParams (t • e0))
      (fderiv ℝ (gorinnNet witnessParams) (x • e0) e0) x := by
    simpa only [Function.comp_def, id_eq, one_smul] using
      (differentiable_gorinnNet witnessParams _).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).smul_const e0)
  rw [hfun, hhas.deriv, fderiv_gorinnNet_apply]
  refine Finset.sum_pos (fun l _ ↦ ?_) Finset.univ_nonempty
  set z := (∑ d : Fin 2, (witnessParams.dirs l).ofLp d * (x • e0) d) + witnessParams.biases l
  have hw : 0 < witnessParams.weights l := by rw [witnessParams_weights]; positivity
  have hdot : ∑ d : Fin 2, (witnessParams.dirs l).ofLp d * e0 d = 1 := by
    rw [Fin.sum_univ_two]; simp [e0, witnessParams_dirs]
  rw [hdot, mul_one]
  exact mul_pos hw (mul_pos (logisticSigmoid_pos z) (sub_pos.mpr (logisticSigmoid_lt_one z)))

/-- Instantiation of `secantClosureRoeMatrix_isRoeMatrixOn` on the 5-neuron `witnessParams`
depth-only pressure closure `x ↦ gorinnNet witnessParams (fun i ↦ if i = 0 then x else 0)` over
`swDomain`. -/
theorem swWitnessSecantClosure_isRoeMatrixOn :
    let N1 : ℝ → ℝ := fun x ↦ gorinnNet witnessParams (fun i : Fin 2 ↦ if i = 0 then x else 0)
    IsRoeMatrixOn (secantClosureFlux swKnownFlux N1) swDomain
      (fun ql qr ↦ secantClosureRoeMatrix swKnownFlux N1 (swRoeAvg ql qr) ql qr) := by
  intro N1
  have hN_c1 : ContDiff ℝ 1 N1 := (contDiff_gorinnNet witnessParams).comp (contDiff_pi.mpr fun i ↦
    by rcases finTwo_eq i with rfl | rfl <;> [exact contDiff_id; exact contDiff_const])
  have hsec_pos : ∀ x y : ℝ, 0 < secantSlope N1 x y := fun x y ↦ by
    by_cases heq : x = y
    · subst heq; rw [secantSlope_self]; exact witnessParams_coord0_deriv_pos x
    · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope N1 (deriv N1) (min_lt_max.mpr heq)
        (fun _ _ ↦ hN_c1.continuous.continuousAt.continuousWithinAt)
        (fun z _ ↦ ((hN_c1.differentiable one_ne_zero) z).hasDerivAt)
      have hsec_eq : secantSlope N1 x y = deriv N1 c := by
        rw [secantSlope_of_ne heq, hslope]
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]
          field_simp [sub_ne_zero.mpr hgt.ne, sub_ne_zero.mpr hgt.ne']; ring
      rw [hsec_eq]; exact witnessParams_coord0_deriv_pos c
  have hHyp : IsRoeHyperbolicOn swDomain
      (fun ql qr ↦ secantClosureRoeMatrix swKnownFlux N1 (swRoeAvg ql qr) ql qr) := by
    intro ql hql qr hqr
    have hqBar0 : 0 < swRoeAvg ql qr 0 := swRoeHBar_pos hql hqr
    refine isRealDiagonalizable_of_trace_sq_sub_four_det_pos ?_; dsimp only
    rw [secantClosureRoeMatrix_def, jacobianMatrix_swKnownFlux hqBar0.ne',
      Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.of_apply, zero_ne_one, one_ne_zero, and_false, and_true,
      ↓reduceIte, add_zero, zero_add]
    have hdisc : (2 * swRoeAvg ql qr 1 / swRoeAvg ql qr 0) ^ 2 -
        4 * (0 * (2 * swRoeAvg ql qr 1 / swRoeAvg ql qr 0) -
          1 * (-(swRoeAvg ql qr 1) ^ 2 / (swRoeAvg ql qr 0) ^ 2 +
            secantSlope N1 (ql 0) (qr 0))) = 4 * secantSlope N1 (ql 0) (qr 0) := by
      field_simp [hqBar0.ne']; ring
    rw [hdisc]; exact mul_pos (by norm_num) (hsec_pos (ql 0) (qr 0))
  exact secantClosureRoeMatrix_isRoeMatrixOn
    (fun _ hq ↦ (contDiffAt_swKnownFlux hq.ne').of_le le_top) (fun _ _ ↦ hN_c1.contDiffAt)
    (fun _ hq ↦ tendsto_swRoeAvg hq) hHyp
    (fun _ hql _ hqr ↦ satisfiesKnownRoeCond_swKnownFlux_swRoeAvg hql hqr)

/-- Instantiation of `gorinnNet_prop1_rankineHugoniot` on the 5-neuron `witnessParams` network
`u ↦ gorinnNet witnessParams u` for `swKnownFlux` / `swUnknownFlux` at `ql = (1, 1)` and
`qr = (4, 4)` in `swDomain`, using `satisfiesKnownRoeCond_swKnownFlux` at `1 + 3 c`. -/
theorem swWitnessGorinn_prop1_rankineHugoniot :
    let N : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun u _ ↦ gorinnNet witnessParams u
    let ql : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 1
    let qr : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 4
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      let qMean : Fin 2 → ℝ := fun i ↦
        if i = 0 then 1 + 3 * c
        else (1 + 3 * c) * (ql 1 / Real.sqrt (ql 0) + qr 1 / Real.sqrt (qr 0)) /
          (Real.sqrt (ql 0) + Real.sqrt (qr 0))
      qMean ∈ swDomain ∧
        SatisfiesRankineHugoniotOn (partiallyKnownFlux swKnownFlux swUnknownFlux N) {ql, qr}
          (gorinnRoeMatrix swKnownFlux swUnknownFlux N (fun _ _ ↦ qMean)) ∧
        ql ≠ qr ∧
        partiallyKnownFlux swKnownFlux swUnknownFlux N qr ≠
          partiallyKnownFlux swKnownFlux swUnknownFlux N ql := by
  intro N ql qr
  let φ : ℝ → ℝ := fun t ↦ gorinnNet witnessParams (ql + t • (qr - ql))
  have hderiv_φ : ∀ t : ℝ,
      HasDerivAt φ (fderiv ℝ (gorinnNet witnessParams) (ql + t • (qr - ql)) (qr - ql)) t :=
    fun t ↦ (differentiable_gorinnNet witnessParams _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const (qr - ql)).const_add ql)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun t ↦ fderiv ℝ (gorinnNet witnessParams) (ql + t • (qr - ql)) (qr - ql)) zero_lt_one
    (fun t _ ↦ (hderiv_φ t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv_φ t)
  have hc_pos : 0 < 1 + 3 * c := by linarith [hc.1]
  let qMean : Fin 2 → ℝ := fun i ↦
    if i = 0 then 1 + 3 * c
    else (1 + 3 * c) * (ql 1 / Real.sqrt (ql 0) + qr 1 / Real.sqrt (qr 0)) /
      (Real.sqrt (ql 0) + Real.sqrt (qr 0))
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hqMean_eq : qMean = ql + c • (qr - ql) := by
    ext i; rcases finTwo_eq i with rfl | rfl
    · simp only [qMean, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, ql, qr]
      ring
    · simp only [qMean, one_ne_zero, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.sub_apply, ql, qr, Real.sqrt_one, h4]; ring
  have hgap : fderiv ℝ (gorinnNet witnessParams) qMean (qr - ql) =
      gorinnNet witnessParams qr - gorinnNet witnessParams ql := by
    have hφ0 : φ 0 = gorinnNet witnessParams ql := by simp [φ]
    have hφ1 : φ 1 = gorinnNet witnessParams qr := by simp [φ]
    rw [hqMean_eq, hslope, hφ0, hφ1, sub_zero, div_one]
  have hN_fderiv : ∀ u v : Fin 2 → ℝ,
      fderiv ℝ N u v = fun _ ↦ fderiv ℝ (gorinnNet witnessParams) u v := fun u v ↦ by
    rw [(hasFDerivAt_pi.mpr fun _ : Fin 1 ↦
      (differentiable_gorinnNet witnessParams u).hasFDerivAt).fderiv]; rfl
  have hRoe1 : SatisfiesKnownRoeCond swKnownFlux qMean ql qr :=
    satisfiesKnownRoeCond_swKnownFlux (by simp [ql]) (by simp [qr]) hc_pos.ne'
  have hRoe2_pair : SatisfiesUnknownRoeCond swUnknownFlux N qMean ql qr := by
    rw [← rhResidualVec_eq_zero_iff]; ext i; rcases finTwo_eq i with rfl | rfl
    · rw [Pi.zero_apply, rhResidualVec_swUnknownFlux_zero]
    · rw [rhResidualVec_eq_fderiv]
      obtain ⟨h0, h1⟩ := fderiv_swUnknownFlux_apply qMean (qr - ql) (N qMean)
        (fderiv ℝ N qMean (qr - ql))
      simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, swUnknownFlux_apply, one_ne_zero,
        ↓reduceIte]; rw [h0, h1]; simp [hN_fderiv, N, hgap]
  have hRoe2_swap : SatisfiesUnknownRoeCond swUnknownFlux N qMean qr ql := by
    rw [satisfiesUnknownRoeCond_iff, show ql - qr = -(qr - ql) by abel, Matrix.mulVec_neg,
      satisfiesUnknownRoeCond_iff.mp hRoe2_pair]; abel
  have hRoe1_swap : SatisfiesKnownRoeCond swKnownFlux qMean qr ql := by
    rw [satisfiesKnownRoeCond_iff, show ql - qr = -(qr - ql) by abel, Matrix.mulVec_neg,
      satisfiesKnownRoeCond_iff.mp hRoe1]; abel
  have hpair : ∀ x ∈ ({ql, qr} : Set (Fin 2 → ℝ)), x = ql ∨ x = qr := by simp
  refine ⟨c, hc, hc_pos, gorinnNet_prop1_rankineHugoniot witnessParams
      (fun _ _ _ _ ↦ differentiableAt_swKnownFlux hc_pos.ne')
      (fun _ _ _ _ ↦ differentiableAt_swUnknownFlux _)
      (fun x hx y hy ↦ ?_) (fun x hx y hy ↦ ?_),
    fun heq ↦ by have h0 := congr_fun heq 0; simp [ql, qr] at h0, fun heq ↦ ?_⟩
  · rcases hpair x hx with rfl | rfl <;> rcases hpair y hy with rfl | rfl <;>
      [exact satisfiesKnownRoeCond_self swKnownFlux _ _; exact hRoe1;
        exact hRoe1_swap; exact satisfiesKnownRoeCond_self swKnownFlux _ _]
  · rcases hpair x hx with rfl | rfl <;> rcases hpair y hy with rfl | rfl <;>
      [exact satisfiesUnknownRoeCond_self swUnknownFlux N _ _; exact hRoe2_pair;
        exact hRoe2_swap; exact satisfiesUnknownRoeCond_self swUnknownFlux N _ _]
  · have h0 := congr_fun heq 0
    simp only [partiallyKnownFlux_apply, Pi.add_apply, swKnownFlux_apply, swUnknownFlux_apply,
      ↓reduceIte, add_zero, ql, qr] at h0
    norm_num at h0

/-- Concrete non-vacuity witness for the Shallow Water equations at `g = 1`, `ql = (1, 0)`,
`qr = (4, 3)`: verifies `swRoeHBar = 5 / 2`, `swRoeQBar = 5 / 4`, `swRoeMatrix 1 ql qr`,
real diagonalizability, transonic eigenvalues `1 / 2 ± √(5 / 2)`, eigenvector matrix determinant
`2 * √(5 / 2)`, Rankine–Hugoniot jump `(3, 39 / 4)`, wave decomposition `∑ p, W^p = qr - ql`,
conservative fluctuation recombination, and zero residual for `swTruePressureClosure 1`. -/
theorem sw_concrete_witness :
    let ql : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let qr : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 3
    ql ∈ swDomain ∧ qr ∈ swDomain ∧ swRoeHBar ql qr = 5 / 2 ∧ swRoeQBar ql qr = 5 / 4 ∧
      swRoeMatrix 1 ql qr = (Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => (0 : ℝ) | 0, 1 => 1 | 1, 0 => 9 / 4 | 1, 1 => 1) ∧
      IsRealDiagonalizable (swRoeMatrix 1 ql qr) ∧
      swRoeEigenvalue 1 ql qr 0 = 1 / 2 - Real.sqrt (5 / 2) ∧
      swRoeEigenvalue 1 ql qr 1 = 1 / 2 + Real.sqrt (5 / 2) ∧
      swRoeEigenvalue 1 ql qr 0 < 0 ∧ 0 < swRoeEigenvalue 1 ql qr 1 ∧
      (swRoeRightEigvecMatrix 1 ql qr).det = 2 * Real.sqrt (5 / 2) ∧
      swRoeMatrix 1 ql qr *ᵥ (qr - ql) = swFlux 1 qr - swFlux 1 ql ∧
      swFlux 1 qr - swFlux 1 ql = (fun i : Fin 2 ↦ if i = 0 then 3 else 39 / 4) ∧
      ∑ p : Fin 2, swRoeWave 1 ql qr p = qr - ql ∧
      fluctNeg (swRoeEigenvalue 1 ql qr) (swRoeWave 1 ql qr) +
          fluctPos (swRoeEigenvalue 1 ql qr) (swRoeWave 1 ql qr) = swFlux 1 qr - swFlux 1 ql ∧
      gorinnRoeMatrix swKnownFlux swUnknownFlux (swTruePressureClosure 1) swRoeAvg ql qr =
        swRoeMatrix 1 ql qr ∧
      rhResidualVec swUnknownFlux (swTruePressureClosure 1) (swRoeAvg ql qr) ql qr = 0 := by
  intro ql qr
  have hql : ql ∈ swDomain := by simp [ql]
  have hqr : qr ∈ swDomain := by simp [qr]
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hhBar : swRoeHBar ql qr = 5 / 2 := by rw [swRoeHBar_def]; norm_num [ql, qr]
  have hqBar : swRoeQBar ql qr = 5 / 4 := by
    rw [swRoeQBar_def, hhBar]; simp only [ql, qr, ↓reduceIte, one_ne_zero, Real.sqrt_one, h4]
    norm_num
  have hmat : swRoeMatrix 1 ql qr =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => (0 : ℝ) | 0, 1 => 1 | 1, 0 => 9 / 4 | 1, 1 => 1 := by
    rw [swRoeMatrix_eq 1 hql hqr, hhBar, hqBar]
    ext i j; rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl <;>
      simp <;> norm_num
  have hev0 : swRoeEigenvalue 1 ql qr 0 = 1 / 2 - Real.sqrt (5 / 2) := by
    simp [swRoeEigenvalue_apply, hhBar, hqBar]; norm_num
  have hev1 : swRoeEigenvalue 1 ql qr 1 = 1 / 2 + Real.sqrt (5 / 2) := by
    simp [swRoeEigenvalue_apply, hhBar, hqBar]; norm_num
  have hlt0 : swRoeEigenvalue 1 ql qr 0 < 0 := by
    rw [hev0, sub_lt_zero]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 / 2 : ℝ) ^ 2 < 5 / 2)
  have hgt1 : 0 < swRoeEigenvalue 1 ql qr 1 := by
    rw [hev1]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5 / 2)]
  have hflux_diff : swFlux 1 qr - swFlux 1 ql = fun i : Fin 2 ↦ if i = 0 then 3 else 39 / 4 := by
    ext i; rcases finTwo_eq i with rfl | rfl
    · simp [swFlux_apply, ql, qr]
    · simp [swFlux_apply, swPressure_def, ql, qr]; norm_num
  exact ⟨hql, hqr, hhBar, hqBar, hmat, isRoeHyperbolicOn_sw zero_lt_one ql hql qr hqr, hev0, hev1,
    hlt0, hgt1, by rw [det_swRoeRightEigvecMatrix, hhBar, one_mul],
    swRoeMatrix_mulVec 1 hql hqr, hflux_diff,
    by simpa [swRoeWave_def] using sum_swRoeWaveStrength_smul_rightEigvec zero_lt_one hql hqr,
    fluctNeg_add_fluctPos_swRoe zero_lt_one hql hqr, gorinnRoeMatrix_swTruePressureClosure 1 ql qr,
    (rhResidualVec_eq_zero_iff swUnknownFlux (swTruePressureClosure 1) (swRoeAvg ql qr) ql qr).mpr
      (satisfiesUnknownRoeCond_swTruePressureClosure 1 ql qr)⟩

end GoRINNsSW

end Papers.arxiv_2410_22193
