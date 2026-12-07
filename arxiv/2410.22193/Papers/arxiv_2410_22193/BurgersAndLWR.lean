

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios G. Patsatzis, Mario di Bernardo,
   Lucia Russo, Constantinos Siettos, "GoRINNs: Godunov-Riemann Informed Neural Networks for
   Learning Hyperbolic Conservation Laws", arXiv:2410.22193v3, https://arxiv.org/abs/2410.22193v3,
   DOI: https://doi.org/10.1016/j.jcp.2025.114002. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22193.GoRINNsTheory

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Inviscid Burgers' and Lighthill–Whitham–Richards (LWR) Benchmarks for GoRINNs

Formalization of the scalar benchmark conservation laws — the inviscid Burgers' equation and the
Lighthill–Whitham–Richards (LWR) traffic-flow model — together with their Roe linearized Riemann
solvers, GoRINNs inverse-problem Rankine–Hugoniot residual reductions, Gaussian initial profiles,
and concrete periodic/CFL finite-volume witnesses from Patsatzis, di Bernardo, Russo, and Siettos
(*GoRINNs: Godunov-Riemann Informed Neural Networks for Learning Hyperbolic Conservation Laws*,
`arXiv:2410.22193`).

1. **Arithmetic state averaging & Gaussian initial data** (`\label{sb:B_FP}`, `\label{sb:LWR_FP}`):
   defines `arithAvg` with diagonal idempotence, continuity, and convergence, plus
   `gaussianProfile` with positivity, upper-bound, strict off-center decay, and `C^n` smoothness.
2. **Inviscid Burgers' equation & GoRINNs closure** (`\label{sb:B_FP}`, `\label{app:RoeBurg}`,
   `\label{eq:Burg}`, `\label{eq:BurgEv}`, `\label{eq:RHcBurg}`, `\label{eq:unBR}`,
   `\label{eq:Opt2_BR}`): lifts `TauCeti.PDE.burgersFlux` to `burgersVecFlux`, proves `C^∞`
   smoothness, Jacobian identity, global hyperbolicity, `IsRoeMatrixOn` certification for
   `burgersRoeMatrix`, uniqueness `burgers_roe_avg_unique` off the diagonal, conservative
   fluctuations, exact Rankine–Hugoniot residual reduction for `burgersUnknownFlux`, and zero loss
   for the true Burgers flux.
3. **LWR traffic-flow equation & GoRINNs velocity closure** (`\label{sb:LWR_FP}`,
   `\label{app:RoeLWR}`, `\label{eq:LWR}`, `\label{eq:LWREv}`, `\label{eq:RHcLWR}`,
   `\label{eq:unLWR}`, `\label{eq:Opt2_LWR}`): defines `lwrVelocity`, `lwrScalarFlux`, and
   `lwrVecFlux`, proves velocity invariant bounds, strict concavity of `lwrScalarFlux`, reversed
   Lax shock admissibility, `C^∞` smoothness, Jacobian identity, global hyperbolicity,
   `IsRoeMatrixOn` certification for `lwrRoeMatrix`, uniqueness `lwr_roe_avg_unique` off the
   diagonal, conservative fluctuations, exact product-rule Rankine–Hugoniot residual reduction for
   `lwrUnknownFlux`, and exact recovery for `lwrTrueVelocity`.
4. **Concrete non-vacuity & Godunov/CFL witnesses**: explicit Burgers 2-cell periodic Godunov
   conservation witness (`μ = 2, σ = 1/5`, `ul = 1, ur = 2`, `dt = 1/4, dx = 1`) and LWR CFL +
   stationary-shock witness (`vmax = 7/10`, `ρl = 1/4, ρr = 3/4`, `dt = 1/10, dx = 2/5`).

## Main declarations

- **Arithmetic averaging & Gaussian data**: `Papers.«arxiv-2410.22193».arithAvg`,
  `Papers.«arxiv-2410.22193».arithAvg_self`, `Papers.«arxiv-2410.22193».continuous_arithAvg`,
  `Papers.«arxiv-2410.22193».tendsto_arithAvg`,
  `Papers.«arxiv-2410.22193».tendsto_arithAvg_within`,
  `Papers.«arxiv-2410.22193».gaussianProfile`, `Papers.«arxiv-2410.22193».gaussianProfile_pos`,
  `Papers.«arxiv-2410.22193».gaussianProfile_le`,
  `Papers.«arxiv-2410.22193».contDiff_gaussianProfile`.
- **Inviscid Burgers' benchmark**: `Papers.«arxiv-2410.22193».burgersVecFlux`,
  `Papers.«arxiv-2410.22193».burgersVecFlux_apply`,
  `Papers.«arxiv-2410.22193».contDiff_burgersVecFlux`,
  `Papers.«arxiv-2410.22193».jacobianMatrix_burgersVecFlux`,
  `Papers.«arxiv-2410.22193».isHyperbolicOn_burgersVecFlux`,
  `Papers.«arxiv-2410.22193».burgersRoeMatrix`,
  `Papers.«arxiv-2410.22193».burgersRoeMatrix_eq_jacobian_arithAvg`,
  `Papers.«arxiv-2410.22193».isRoeMatrixOn_burgers`,
  `Papers.«arxiv-2410.22193».burgers_roe_avg_unique`,
  `Papers.«arxiv-2410.22193».burgers_jacobian_roe_avg_unique`,
  `Papers.«arxiv-2410.22193».burgers_fluctuation_sum`,
  `Papers.«arxiv-2410.22193».burgersUnknownFlux`,
  `Papers.«arxiv-2410.22193».rhResidualVec_burgersUnknownFlux`,
  `Papers.«arxiv-2410.22193».sumRH_burgersUnknownFlux`,
  `Papers.«arxiv-2410.22193».satisfiesUnknownRoeCond_burgersVecFlux`,
  `Papers.«arxiv-2410.22193».gorinnRoeMatrix_burgersVecFlux`,
  `Papers.«arxiv-2410.22193».gorinnVecRHLoss_burgersVecFlux`,
  `Papers.«arxiv-2410.22193».rhResidualVec_burgersUnknownFlux_gorinnNet`.
- **LWR benchmark**: `Papers.«arxiv-2410.22193».lwrVelocity`,
  `Papers.«arxiv-2410.22193».lwrScalarFlux`, `Papers.«arxiv-2410.22193».lwrVecFlux`,
  `Papers.«arxiv-2410.22193».lwrVelocity_mem_Icc`,
  `Papers.«arxiv-2410.22193».strictConcaveOn_lwrScalarFlux`,
  `Papers.«arxiv-2410.22193».isStrictLaxShock_lwrScalarFlux_iff`,
  `Papers.«arxiv-2410.22193».contDiff_lwrVecFlux`,
  `Papers.«arxiv-2410.22193».jacobianMatrix_lwrVecFlux`,
  `Papers.«arxiv-2410.22193».isHyperbolicOn_lwrVecFlux`,
  `Papers.«arxiv-2410.22193».lwrRoeMatrix`,
  `Papers.«arxiv-2410.22193».lwrRoeMatrix_eq_jacobian_arithAvg`,
  `Papers.«arxiv-2410.22193».isRoeMatrixOn_lwr`,
  `Papers.«arxiv-2410.22193».lwr_roe_avg_unique`,
  `Papers.«arxiv-2410.22193».lwr_fluctuation_sum`,
  `Papers.«arxiv-2410.22193».lwrUnknownFlux`,
  `Papers.«arxiv-2410.22193».rhResidualVec_lwrUnknownFlux`,
  `Papers.«arxiv-2410.22193».sumRH_lwrUnknownFlux`,
  `Papers.«arxiv-2410.22193».lwrTrueVelocity`,
  `Papers.«arxiv-2410.22193».partiallyKnownFlux_lwrTrueVelocity`,
  `Papers.«arxiv-2410.22193».satisfiesUnknownRoeCond_lwrTrueVelocity`,
  `Papers.«arxiv-2410.22193».gorinnRoeMatrix_lwrTrueVelocity`,
  `Papers.«arxiv-2410.22193».gorinnVecRHLoss_lwrTrueVelocity`,
  `Papers.«arxiv-2410.22193».rhResidualVec_lwrUnknownFlux_gorinnNet`.
- **Concrete non-vacuity witnesses**: `Papers.«arxiv-2410.22193».witness_burgers`,
  `Papers.«arxiv-2410.22193».witness_lwr`.

## Source correspondence

- `template2.tex` (`arXiv:2410.22193`):
  - Section 4.1 (`\label{eq:unBR}`, `\label{eq:Opt2_BR}`, lines 398–442): `burgersUnknownFlux`,
    `rhResidualVec_burgersUnknownFlux`, `sumRH_burgersUnknownFlux`,
    `satisfiesUnknownRoeCond_burgersVecFlux`, `gorinnRoeMatrix_burgersVecFlux`,
    `gorinnVecRHLoss_burgersVecFlux`.
  - Section 4.2 (`\label{eq:unLWR}`, `\label{eq:Opt2_LWR}`, lines 444–462): `lwrUnknownFlux`,
    `rhResidualVec_lwrUnknownFlux`, `sumRH_lwrUnknownFlux`, `lwrTrueVelocity`,
    `partiallyKnownFlux_lwrTrueVelocity`, `satisfiesUnknownRoeCond_lwrTrueVelocity`,
    `gorinnRoeMatrix_lwrTrueVelocity`, `gorinnVecRHLoss_lwrTrueVelocity`.
  - Appendix A.1 (`\label{sb:B_FP}`, `\label{eq:Burg}`, lines 672–692) & Appendix C.1
    (`\label{app:RoeBurg}`, `\label{eq:BurgEv}`, `\label{eq:RHcBurg}`, lines 870–892):
    `burgersVecFlux`, `burgersRoeMatrix`, `isRoeMatrixOn_burgers`, `burgers_roe_avg_unique`,
    `burgers_fluctuation_sum`, `gaussianProfile`.
  - Appendix A.2 (`\label{sb:LWR_FP}`, `\label{eq:LWR}`, lines 695–710) & Appendix C.2
    (`\label{app:RoeLWR}`, `\label{eq:LWREv}`, `\label{eq:RHcLWR}`, lines 894–921; line 918
    prints `\hat{a}_{i-1/2} \in \mathbb{R}^N` for the `1 × 1` scalar LWR Roe eigenvalue):
    `lwrVelocity`, `lwrScalarFlux`, `lwrVecFlux`, `lwrVelocity_mem_Icc`,
    `strictConcaveOn_lwrScalarFlux`, `lwrRoeMatrix`, `isRoeMatrixOn_lwr`, `lwr_roe_avg_unique`,
    `lwr_fluctuation_sum`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2410_22193

/-! ### 1. Arithmetic State Averaging and Gaussian Initial Profiles -/

section ArithAvgAndGaussian

/-- Simple arithmetic average `(1 / 2) • (ql + qr)` of two state vectors in `Fin D → ℝ`. -/
def arithAvg {D : ℕ} (ql qr : Fin D → ℝ) : Fin D → ℝ :=
  (1 / 2 : ℝ) • (ql + qr)

/-- Definitional unfolding of `arithAvg`. -/
theorem arithAvg_def {D : ℕ} (ql qr : Fin D → ℝ) :
    arithAvg ql qr = (1 / 2 : ℝ) • (ql + qr) :=
  rfl

/-- Componentwise evaluation of `arithAvg`. -/
@[simp, grind =]
theorem arithAvg_apply {D : ℕ} (ql qr : Fin D → ℝ) (i : Fin D) :
    arithAvg ql qr i = (ql i + qr i) / 2 := by
  simp only [arithAvg_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- Diagonal idempotence of `arithAvg`: `arithAvg q q = q`. -/
@[simp, grind =]
theorem arithAvg_self {D : ℕ} (q : Fin D → ℝ) : arithAvg q q = q := by
  ext i
  simp only [arithAvg_apply]
  ring

/-- Commutativity of `arithAvg`: `arithAvg ql qr = arithAvg qr ql`. -/
theorem arithAvg_comm {D : ℕ} (ql qr : Fin D → ℝ) : arithAvg ql qr = arithAvg qr ql := by
  ext i
  simp only [arithAvg_apply, add_comm]

/-- Joint continuity of `arithAvg` on `(Fin D → ℝ) × (Fin D → ℝ)`. -/
theorem continuous_arithAvg {D : ℕ} :
    Continuous (fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ arithAvg p.1 p.2) := by
  have heq : (fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ arithAvg p.1 p.2) =
      fun p ↦ (1 / 2 : ℝ) • (p.1 + p.2) :=
    funext fun p ↦ arithAvg_def p.1 p.2
  rw [heq]
  exact (continuous_const : Continuous fun _ : (Fin D → ℝ) × (Fin D → ℝ) ↦ (1 / 2 : ℝ)).smul
    (continuous_fst.add continuous_snd)

/-- Diagonal convergence of `arithAvg` at `(qHat, qHat)`. -/
theorem tendsto_arithAvg {D : ℕ} (qHat : Fin D → ℝ) :
    Tendsto (fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ arithAvg p.1 p.2)
      (nhds (qHat, qHat)) (nhds qHat) := by
  simpa only [arithAvg_self] using continuous_arithAvg.tendsto (qHat, qHat)

/-- Restricted diagonal convergence of `arithAvg` within `U ×ˢ U` at `(qHat, qHat)`. -/
theorem tendsto_arithAvg_within {D : ℕ} (U : Set (Fin D → ℝ)) (qHat : Fin D → ℝ) :
    Tendsto (fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ arithAvg p.1 p.2)
      (nhdsWithin (qHat, qHat) (U ×ˢ U)) (nhds qHat) :=
  (tendsto_arithAvg qHat).mono_left nhdsWithin_le_nhds

/-- Gaussian initial-condition profile `μ * exp(-((x - x0)^2) / (2 * σ^2))`. -/
def gaussianProfile (μ σ x0 x : ℝ) : ℝ :=
  μ * Real.exp (-((x - x0) ^ 2) / (2 * σ ^ 2))

/-- Definitional unfolding of `gaussianProfile`. -/
theorem gaussianProfile_def (μ σ x0 x : ℝ) :
    gaussianProfile μ σ x0 x = μ * Real.exp (-((x - x0) ^ 2) / (2 * σ ^ 2)) :=
  rfl

/-- Peak value of `gaussianProfile` at its center `x0`. -/
@[simp, grind =]
theorem gaussianProfile_at_center (μ σ x0 : ℝ) :
    gaussianProfile μ σ x0 x0 = μ := by
  simp [gaussianProfile_def]

/-- Vanishing of `gaussianProfile` when amplitude `μ = 0`. -/
@[simp, grind =]
theorem gaussianProfile_zero_amp (σ x0 x : ℝ) :
    gaussianProfile 0 σ x0 x = 0 := by
  simp [gaussianProfile_def]

/-- Strict positivity of `gaussianProfile` for strictly positive amplitude `0 < μ`. -/
theorem gaussianProfile_pos {μ : ℝ} (hμ : 0 < μ) (σ x0 x : ℝ) :
    0 < gaussianProfile μ σ x0 x := by
  rw [gaussianProfile_def]
  exact mul_pos hμ (Real.exp_pos _)

/-- Nonnegativity of `gaussianProfile` for nonnegative amplitude `0 ≤ μ`. -/
theorem gaussianProfile_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (σ x0 x : ℝ) :
    0 ≤ gaussianProfile μ σ x0 x := by
  rw [gaussianProfile_def]
  exact mul_nonneg hμ (Real.exp_pos _).le

/-- Upper bound `gaussianProfile μ σ x0 x ≤ μ` for nonnegative amplitude `0 ≤ μ`. -/
theorem gaussianProfile_le {μ : ℝ} (hμ : 0 ≤ μ) (σ x0 x : ℝ) :
    gaussianProfile μ σ x0 x ≤ μ := by
  rw [gaussianProfile_def]
  have hexp : Real.exp (-((x - x0) ^ 2) / (2 * σ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div]
    exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hμ

/-- Strict off-center decay `gaussianProfile μ σ x0 x < μ` when `0 < μ`, `σ ≠ 0`, and `x ≠ x0`. -/
theorem gaussianProfile_lt_of_ne {μ σ x0 x : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0) (hx : x ≠ x0) :
    gaussianProfile μ σ x0 x < μ := by
  rw [gaussianProfile_def]
  have hexp : Real.exp (-((x - x0) ^ 2) / (2 * σ ^ 2)) < 1 := by
    rw [Real.exp_lt_one_iff, neg_div, neg_lt_zero]
    exact div_pos (sq_pos_iff.mpr (sub_ne_zero.mpr hx)) (mul_pos two_pos (sq_pos_iff.mpr hσ))
  simpa only [mul_one] using mul_lt_mul_of_pos_left hexp hμ

/-- Range inclusion `gaussianProfile μ σ x0 x ∈ Set.Icc 0 μ` for `0 ≤ μ`. -/
theorem gaussianProfile_mem_Icc {μ : ℝ} (hμ : 0 ≤ μ) (σ x0 x : ℝ) :
    gaussianProfile μ σ x0 x ∈ Set.Icc 0 μ :=
  ⟨gaussianProfile_nonneg hμ σ x0 x, gaussianProfile_le hμ σ x0 x⟩

/-- Smoothness (`C^n` for any `n : WithTop ℕ∞`) of the Gaussian initial profile. -/
theorem contDiff_gaussianProfile (μ σ x0 : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (gaussianProfile μ σ x0) := by
  have heq : gaussianProfile μ σ x0 =
      fun x ↦ μ * Real.exp (-((x - x0) ^ 2) / (2 * σ ^ 2)) :=
    funext (gaussianProfile_def μ σ x0)
  rw [heq]
  exact contDiff_const.mul ((((contDiff_id.sub contDiff_const).pow 2).neg.div_const _).exp)

end ArithAvgAndGaussian

/-! ### 2. Scalar-to-Vector Calculus Helpers on `Fin 1 → ℝ` -/

section FinOneHelpers

private def finOneToVec : ℝ →L[ℝ] (Fin 1 → ℝ) :=
  ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ

private def finOneFromVec : (Fin 1 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0

@[simp]
private lemma finOneToVec_apply (t : ℝ) (i : Fin 1) : finOneToVec t i = t := rfl

@[simp]
private lemma finOneFromVec_apply (u : Fin 1 → ℝ) : finOneFromVec u = u 0 := rfl

private lemma finOneToVec_finOneFromVec (u : Fin 1 → ℝ) : finOneToVec (u 0) = u := by
  ext i
  obtain rfl : i = 0 := Fin.eq_zero i
  rfl

private lemma fderiv_finOne_apply_of_differentiableAt {N : (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    {q : Fin 1 → ℝ} (hN : DifferentiableAt ℝ N q) (v : Fin 1 → ℝ) :
    fderiv ℝ N q v 0 = deriv (fun t ↦ N (fun _ ↦ t) 0) (q 0) * v 0 := by
  let g : ℝ → ℝ := fun t ↦ N (fun _ ↦ t) 0
  have hline : HasDerivAt (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) (finOneToVec 1) (q 0) :=
    (finOneToVec.hasFDerivAt.comp_hasDerivAt (q 0) (hasDerivAt_id (q 0))).congr_deriv (by simp)
  have hcomp : HasDerivAt (fun t : ℝ ↦ N (fun _ ↦ t))
      (fderiv ℝ N q (finOneToVec 1)) (q 0) := by
    have hfq : HasFDerivAt N (fderiv ℝ N q) (finOneToVec (q 0)) := by
      rw [finOneToVec_finOneFromVec q]
      exact hN.hasFDerivAt
    exact hfq.comp_hasDerivAt (q 0) hline
  have hg : HasDerivAt g (fderiv ℝ N q (finOneToVec 1) 0) (q 0) :=
    (finOneFromVec.hasFDerivAt.comp_hasDerivAt (q 0) hcomp).congr_deriv rfl
  have hv : v = v 0 • finOneToVec 1 := by
    ext i
    obtain rfl : i = 0 := Fin.eq_zero i
    simp
  calc fderiv ℝ N q v 0
      = fderiv ℝ N q (v 0 • finOneToVec 1) 0 := by rw [← hv]
    _ = v 0 * fderiv ℝ N q (finOneToVec 1) 0 := by rw [map_smul, Pi.smul_apply, smul_eq_mul]
    _ = deriv g (q 0) * v 0 := by rw [hg.deriv, mul_comm]

/-- Exact conversion between the 1D Fréchet derivative `fderiv ℝ N q v 0` on `Fin 1 → ℝ` and the
scalar derivative `deriv (fun t ↦ N (fun _ ↦ t) 0) (q 0)`, valid at all points `q`. -/
private lemma fderiv_finOne_apply (N : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (q v : Fin 1 → ℝ) :
    fderiv ℝ N q v 0 = deriv (fun t ↦ N (fun _ ↦ t) 0) (q 0) * v 0 := by
  let g : ℝ → ℝ := fun t ↦ N (fun _ ↦ t) 0
  by_cases hN : DifferentiableAt ℝ N q
  · exact fderiv_finOne_apply_of_differentiableAt hN v
  · have hg_ndiff : ¬ DifferentiableAt ℝ g (q 0) := by
      intro hg
      apply hN
      have hN_eq : N = fun x ↦ finOneToVec (g (finOneFromVec x)) := by
        ext x i
        obtain rfl : i = 0 := Fin.eq_zero i
        change N x 0 = N (finOneToVec (x 0)) 0
        rw [finOneToVec_finOneFromVec x]
      rw [hN_eq]
      have hg1 : DifferentiableAt ℝ (g ∘ finOneFromVec) q :=
        hg.comp q finOneFromVec.differentiableAt
      exact finOneToVec.differentiableAt.comp q hg1
    rw [fderiv_zero_of_not_differentiableAt hN, deriv_zero_of_not_differentiableAt hg_ndiff]
    simp

end FinOneHelpers

/-! ### 3. Inviscid Burgers' Equation, Proposition C.1, and GoRINNs Section 4.1 -/

section BurgersBenchmark

/-- Vector-valued inviscid Burgers flux `u ↦ [u₀² / 2]` on `Fin 1 → ℝ`, defined directly in terms
of `TauCeti.PDE.burgersFlux`. -/
def burgersVecFlux (u : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ TauCeti.PDE.burgersFlux (u 0)

/-- Definitional unfolding of `burgersVecFlux`. -/
theorem burgersVecFlux_def (u : Fin 1 → ℝ) :
    burgersVecFlux u = fun _ ↦ TauCeti.PDE.burgersFlux (u 0) :=
  rfl

/-- Evaluation formula for the inviscid Burgers vector flux: `burgersVecFlux u 0 = (u 0) ^ 2 / 2`.
-/
@[simp, grind =]
theorem burgersVecFlux_apply (u : Fin 1 → ℝ) :
    burgersVecFlux u 0 = (u 0) ^ 2 / 2 := by
  rw [burgersVecFlux_def, TauCeti.PDE.burgersFlux_apply]
  ring

/-- Arbitrary-coordinate evaluation for `burgersVecFlux`. -/
theorem burgersVecFlux_apply_coord (u : Fin 1 → ℝ) (i : Fin 1) :
    burgersVecFlux u i = (u 0) ^ 2 / 2 := by
  obtain rfl : i = 0 := Fin.eq_zero i
  exact burgersVecFlux_apply u

/-- Smoothness (`C^∞`) of `burgersVecFlux` on `Fin 1 → ℝ`. -/
theorem contDiff_burgersVecFlux : ContDiff ℝ ⊤ burgersVecFlux := by
  have heq : burgersVecFlux = fun u _ ↦ (1 / 2 : ℝ) * (u 0) ^ 2 := by
    ext u i
    rw [burgersVecFlux_apply_coord]
    ring
  rw [heq]
  exact contDiff_pi.mpr fun _ ↦ contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).pow 2)

/-- Global differentiability of `burgersVecFlux`. -/
theorem differentiable_burgersVecFlux : Differentiable ℝ burgersVecFlux :=
  (contDiff_burgersVecFlux.of_le le_top).differentiable one_ne_zero

/-- Exact Jacobian matrix of `burgersVecFlux`: `[[u₀]]`. -/
@[simp, grind =]
theorem jacobianMatrix_burgersVecFlux (u : Fin 1 → ℝ) :
    jacobianMatrix burgersVecFlux u = Matrix.of fun _ _ ↦ u 0 := by
  ext i j
  obtain rfl : i = 0 := Fin.eq_zero i
  obtain rfl : j = 0 := Fin.eq_zero j
  rw [jacobianMatrix_apply_eq_deriv (differentiable_burgersVecFlux u) 0 0, Matrix.of_apply]
  have hline : (fun τ : ℝ ↦ burgersVecFlux (u + τ • Pi.single 0 (1 : ℝ)) 0) =
      fun τ ↦ (1 / 2 : ℝ) * (u 0 + τ) ^ 2 := by
    ext τ
    rw [burgersVecFlux_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    ring
  have hd : HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * (u 0 + τ) ^ 2)
      ((1 / 2 : ℝ) * (2 * (u 0 + 0) ^ 1 * 1)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_add (u 0)).pow 2).const_mul (1 / 2 : ℝ)
  rw [hline, hd.deriv]
  ring

/-- Global hyperbolicity of the inviscid Burgers vector flux on `Set.univ`. -/
theorem isHyperbolicOn_burgersVecFlux : IsHyperbolicOn burgersVecFlux Set.univ :=
  isHyperbolicOn_finOne burgersVecFlux Set.univ

/-- Equivalence between `IsClassicalSystemSolution burgersVecFlux 0` and scalar classical
solutions of `TauCeti.PDE.burgersFlux`. -/
theorem isClassicalSystemSolution_burgersVecFlux_iff {I Ω : Set ℝ} {u : ℝ × ℝ → ℝ} :
    IsClassicalSystemSolution burgersVecFlux 0 I Ω (fun p _ ↦ u p) ↔
      TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux I Ω u :=
  isClassicalSystemSolution_finOne_iff

/-- Roe matrix `[[ (q_l + q_r) / 2 ]]` for the inviscid Burgers equation. -/
def burgersRoeMatrix (ql qr : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ (ql 0 + qr 0) / 2

/-- Definitional unfolding of `burgersRoeMatrix`. -/
theorem burgersRoeMatrix_def (ql qr : Fin 1 → ℝ) :
    burgersRoeMatrix ql qr = Matrix.of fun _ _ ↦ (ql 0 + qr 0) / 2 :=
  rfl

/-- Entrywise evaluation of `burgersRoeMatrix`. -/
@[simp, grind =]
theorem burgersRoeMatrix_apply (ql qr : Fin 1 → ℝ) (i j : Fin 1) :
    burgersRoeMatrix ql qr i j = (ql 0 + qr 0) / 2 :=
  rfl

/-- `burgersRoeMatrix ql qr` equals the Jacobian of `burgersVecFlux` at `arithAvg ql qr`. -/
theorem burgersRoeMatrix_eq_jacobian_arithAvg (ql qr : Fin 1 → ℝ) :
    burgersRoeMatrix ql qr = jacobianMatrix burgersVecFlux (arithAvg ql qr) := by
  ext i j
  rw [burgersRoeMatrix_apply, jacobianMatrix_burgersVecFlux, Matrix.of_apply, arithAvg_apply]

/-- Diagonal equality `burgersRoeMatrix q q = jacobianMatrix burgersVecFlux q`. -/
theorem burgersRoeMatrix_self (q : Fin 1 → ℝ) :
    burgersRoeMatrix q q = jacobianMatrix burgersVecFlux q := by
  rw [burgersRoeMatrix_eq_jacobian_arithAvg, arithAvg_self]

/-- Consistency property (i) for `burgersRoeMatrix` on `Set.univ`. -/
theorem isRoeConsistentOn_burgers :
    IsRoeConsistentOn burgersVecFlux Set.univ burgersRoeMatrix := by
  have hfun : burgersRoeMatrix = fun ql qr ↦ jacobianMatrix burgersVecFlux (arithAvg ql qr) :=
    funext fun ql ↦ funext fun qr ↦ burgersRoeMatrix_eq_jacobian_arithAvg ql qr
  rw [hfun]
  exact isRoeConsistentOn_jacobianMatrix_comp
    (fun _ _ ↦ (contDiff_burgersVecFlux.of_le le_top).contDiffAt)
    (fun qHat _ ↦ tendsto_arithAvg_within Set.univ qHat)

/-- Hyperbolicity property (ii) for `burgersRoeMatrix` on `Set.univ`. -/
theorem isRoeHyperbolicOn_burgers :
    IsRoeHyperbolicOn Set.univ burgersRoeMatrix :=
  fun ql _ qr _ ↦ isRealDiagonalizable_finOne (burgersRoeMatrix ql qr)

/-- Rankine–Hugoniot property (iii) for `burgersRoeMatrix` on `Set.univ`. -/
theorem satisfiesRankineHugoniotOn_burgers :
    SatisfiesRankineHugoniotOn burgersVecFlux Set.univ burgersRoeMatrix := by
  intro ql _ qr _
  ext i
  obtain rfl : i = 0 := Fin.eq_zero i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, burgersRoeMatrix_apply,
    Pi.sub_apply, burgersVecFlux_apply]
  ring

/-- `burgersRoeMatrix` is a full Roe matrix for `burgersVecFlux` on `Set.univ`, satisfying
consistency, hyperbolicity, and the Rankine–Hugoniot jump condition. -/
theorem isRoeMatrixOn_burgers :
    IsRoeMatrixOn burgersVecFlux Set.univ burgersRoeMatrix :=
  ⟨isRoeConsistentOn_burgers, isRoeHyperbolicOn_burgers, satisfiesRankineHugoniotOn_burgers⟩

/-- Uniqueness of the scalar Burgers Roe average state off the diagonal: if `ul ≠ ur` and
`uBar * (ur - ul) = (ur ^ 2 - ul ^ 2) / 2`, then `uBar = (ul + ur) / 2`. -/
theorem burgers_roe_avg_unique {uBar ul ur : ℝ} (hne : ul ≠ ur)
    (h : uBar * (ur - ul) = (ur ^ 2 - ul ^ 2) / 2) :
    uBar = (ul + ur) / 2 := by
  have hsub : ur - ul ≠ 0 := sub_ne_zero.mpr hne.symm
  have hfac : (uBar - (ul + ur) / 2) * (ur - ul) = 0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsub)

/-- Vector uniqueness of the Burgers Roe average state: for `ql 0 ≠ qr 0`, any `qBar` satisfying
`jacobianMatrix burgersVecFlux qBar *ᵥ (qr - ql) = burgersVecFlux qr - burgersVecFlux ql`
equals `arithAvg ql qr`. -/
theorem burgers_jacobian_roe_avg_unique {qBar ql qr : Fin 1 → ℝ} (hne : ql 0 ≠ qr 0)
    (h : jacobianMatrix burgersVecFlux qBar *ᵥ (qr - ql) =
      burgersVecFlux qr - burgersVecFlux ql) :
    qBar = arithAvg ql qr := by
  have h0 := congr_fun h 0
  simp only [jacobianMatrix_burgersVecFlux, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.of_apply, Pi.sub_apply, burgersVecFlux_apply] at h0
  have hscalar : qBar 0 = (ql 0 + qr 0) / 2 := by
    refine burgers_roe_avg_unique hne ?_
    linarith [h0]
  ext i
  obtain rfl : i = 0 := Fin.eq_zero i
  simp [hscalar]

/-- Conservative fluctuation identity for the Burgers Roe wave `qr - ql` and wave speed
`(ql 0 + qr 0) / 2`: `fluctNeg s W + fluctPos s W = burgersVecFlux qr - burgersVecFlux ql`. -/
theorem burgers_fluctuation_sum (ql qr : Fin 1 → ℝ) :
    let s : Fin 1 → ℝ := fun _ ↦ burgersRoeMatrix ql qr 0 0
    let W : Fin 1 → Fin 1 → ℝ := fun _ ↦ qr - ql
    burgersRoeMatrix ql qr *ᵥ W 0 = s 0 • W 0 ∧
      (∑ p : Fin 1, W p = qr - ql) ∧
      fluctNeg s W + fluctPos s W = burgersVecFlux qr - burgersVecFlux ql := by
  intro s W
  have heig : ∀ p : Fin 1, burgersRoeMatrix ql qr *ᵥ W p = s p • W p := by
    intro p
    obtain rfl : p = 0 := Fin.eq_zero p
    ext i
    obtain rfl : i = 0 := Fin.eq_zero i
    simp [s, W, Matrix.mulVec, dotProduct]
  have hsumW : ∑ p : Fin 1, W p = qr - ql := Fin.sum_univ_one _
  exact ⟨heig 0, hsumW, fluctNeg_add_fluctPos_of_eigen (burgersRoeMatrix ql qr) s W ql qr
    (burgersVecFlux ql) (burgersVecFlux qr) heig hsumW
    (satisfiesRankineHugoniotOn_burgers ql (mem_univ _) qr (mem_univ _))⟩

/-- Unknown flux map `f_U(u, n) = n` for learning the completely unknown Burgers flux. -/
def burgersUnknownFlux (_ n : Fin 1 → ℝ) : Fin 1 → ℝ :=
  n

/-- Definitional unfolding of `burgersUnknownFlux`. -/
theorem burgersUnknownFlux_def (u n : Fin 1 → ℝ) :
    burgersUnknownFlux u n = n :=
  rfl

/-- Coordinate evaluation of `burgersUnknownFlux`. -/
@[simp, grind =]
theorem burgersUnknownFlux_apply (u n : Fin 1 → ℝ) (i : Fin 1) :
    burgersUnknownFlux u n i = n i :=
  rfl

/-- With zero known flux `f_K = 0`, `partiallyKnownFlux 0 burgersUnknownFlux N` reduces to `N`. -/
@[simp, grind =]
theorem partiallyKnownFlux_zero_burgersUnknownFlux (N : (Fin 1 → ℝ) → (Fin 1 → ℝ)) :
    partiallyKnownFlux 0 burgersUnknownFlux N = N := by
  ext u i
  simp [partiallyKnownFlux_apply]

/-- Exact Rankine–Hugoniot residual reduction for GoRINNs on the unknown Burgers equation with
arithmetic averaging:
`rhResidualVec burgersUnknownFlux N (arithAvg ql qr) ql qr 0 =`
`deriv (fun t ↦ N (fun _ ↦ t) 0) ((ql 0 + qr 0) / 2) * (qr 0 - ql 0) - (N qr 0 - N ql 0)`. -/
theorem rhResidualVec_burgersUnknownFlux (N : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (ql qr : Fin 1 → ℝ) :
    rhResidualVec burgersUnknownFlux N (arithAvg ql qr) ql qr 0 =
      deriv (fun t ↦ N (fun _ ↦ t) 0) ((ql 0 + qr 0) / 2) * (qr 0 - ql 0) -
        (N qr 0 - N ql 0) := by
  rw [rhResidualVec_eq_fderiv, Pi.sub_apply]
  have hconst : fderiv ℝ (fun x : Fin 1 → ℝ ↦ burgersUnknownFlux x (N (arithAvg ql qr)))
      (arithAvg ql qr) = 0 := by
    have heq : (fun x : Fin 1 → ℝ ↦ burgersUnknownFlux x (N (arithAvg ql qr))) =
        fun _ ↦ N (arithAvg ql qr) :=
      funext fun x ↦ burgersUnknownFlux_def x (N (arithAvg ql qr))
    rw [heq]
    exact fderiv_const_apply _
  have hid : fderiv ℝ (burgersUnknownFlux (arithAvg ql qr)) (N (arithAvg ql qr)) =
      ContinuousLinearMap.id ℝ (Fin 1 → ℝ) := by
    have heq : burgersUnknownFlux (arithAvg ql qr) = id :=
      funext fun n ↦ burgersUnknownFlux_def (arithAvg ql qr) n
    rw [heq]
    exact fderiv_fun_id
  rw [hconst, hid, Pi.sub_apply, Pi.add_apply, zero_apply,
    Pi.zero_apply, zero_add, ContinuousLinearMap.id_apply, fderiv_finOne_apply]
  simp [arithAvg_apply]

/-- Exact summed Rankine–Hugoniot loss expression for GoRINNs on the Burgers equation. -/
theorem sumRH_burgersUnknownFlux {nt : ℕ} (N : (Fin 1 → ℝ) → (Fin 1 → ℝ))
    (Q : Fin nt → ℤ → Fin 1 → ℝ) (Nc : ℕ) (n : Fin nt) :
    sumRH burgersUnknownFlux N Q (fun m i ↦ arithAvg (Q m (i - 1)) (Q m i)) Nc n 0 =
      ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ),
        (deriv (fun t ↦ N (fun _ ↦ t) 0) ((Q n (i - 1) 0 + Q n i 0) / 2) *
            (Q n i 0 - Q n (i - 1) 0) -
          (N (Q n i) 0 - N (Q n (i - 1)) 0)) := by
  rw [sumRH_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact rhResidualVec_burgersUnknownFlux N (Q n (i - 1)) (Q n i)

/-- The true Burgers flux `burgersVecFlux` satisfies `SatisfiesUnknownRoeCond` with
`burgersUnknownFlux` and arithmetic averaging for all left and right states. -/
theorem satisfiesUnknownRoeCond_burgersVecFlux (ql qr : Fin 1 → ℝ) :
    SatisfiesUnknownRoeCond burgersUnknownFlux burgersVecFlux (arithAvg ql qr) ql qr := by
  rw [← rhResidualVec_eq_zero_iff]
  ext i
  obtain rfl : i = 0 := Fin.eq_zero i
  rw [rhResidualVec_burgersUnknownFlux, Pi.zero_apply]
  have hderiv : deriv (fun t : ℝ ↦ burgersVecFlux (fun _ ↦ t) 0) ((ql 0 + qr 0) / 2) =
      (ql 0 + qr 0) / 2 := by
    have heq : (fun t : ℝ ↦ burgersVecFlux (fun _ ↦ t) 0) = TauCeti.PDE.burgersFlux := by
      ext t
      rw [burgersVecFlux_apply, TauCeti.PDE.burgersFlux_apply]
      ring
    rw [heq, TauCeti.PDE.deriv_burgersFlux]
  rw [hderiv, burgersVecFlux_apply, burgersVecFlux_apply]
  ring

/-- For the true Burgers closure `burgersVecFlux`, `gorinnRoeMatrix 0 burgersUnknownFlux
burgersVecFlux arithAvg` equals `burgersRoeMatrix`. -/
theorem gorinnRoeMatrix_burgersVecFlux :
    gorinnRoeMatrix 0 burgersUnknownFlux burgersVecFlux arithAvg = burgersRoeMatrix := by
  ext ql qr i j
  rw [gorinnRoeMatrix_apply, partiallyKnownFlux_zero_burgersUnknownFlux,
    ← burgersRoeMatrix_eq_jacobian_arithAvg]

/-- The cellwise Rankine–Hugoniot loss vanishes identically for the true Burgers closure
`burgersVecFlux` under arithmetic state averaging. -/
theorem gorinnVecRHLoss_burgersVecFlux {nt : ℕ} (Q : Fin nt → ℤ → Fin 1 → ℝ) (Nc : ℕ) :
    gorinnVecRHLoss burgersUnknownFlux burgersVecFlux Q
      (fun n i ↦ arithAvg (Q n (i - 1)) (Q n i)) Nc = 0 :=
  (gorinnVecRHLoss_eq_zero_iff _ _ _ _ _).mpr fun n i _ ↦
    satisfiesUnknownRoeCond_burgersVecFlux (Q n (i - 1)) (Q n i)

/-- Explicit `gorinnNet` shallow-network specialization of the GoRINNs Burgers Rankine–Hugoniot
residual. -/
theorem rhResidualVec_burgersUnknownFlux_gorinnNet {L : ℕ} (P : ShallowNetwork.Params 1 L)
    (ql qr : Fin 1 → ℝ) :
    rhResidualVec burgersUnknownFlux (fun u _ ↦ gorinnNet P u) (arithAvg ql qr) ql qr 0 =
      (∑ l : Fin L,
        P.weights l *
          (logisticSigmoid ((P.dirs l).ofLp 0 * ((ql 0 + qr 0) / 2) + P.biases l) *
            (1 - logisticSigmoid ((P.dirs l).ofLp 0 * ((ql 0 + qr 0) / 2) + P.biases l))) *
          (P.dirs l).ofLp 0) * (qr 0 - ql 0) -
        (gorinnNet P qr - gorinnNet P ql) := by
  rw [rhResidualVec_burgersUnknownFlux]
  have hfun : (fun t : ℝ ↦ gorinnNet P (fun _ : Fin 1 ↦ t)) =
      fun t ↦ gorinnNet P (Function.update (arithAvg ql qr) 0 t) := by
    ext t
    congr 1
    ext i
    obtain rfl : i = 0 := Fin.eq_zero i
    simp
  have hpart := partial_gorinnNet P 0 (arithAvg ql qr)
  rw [arithAvg_apply] at hpart
  simp only [Fin.sum_univ_one, arithAvg_apply] at hpart
  rw [hfun, hpart]

end BurgersBenchmark

/-! ### 4. Lighthill–Whitham–Richards (LWR) Equation, Proposition C.2, and GoRINNs Section 4.2 -/

section LWRBenchmark

/-- LWR traffic velocity `v(ρ) = v_max * (1 - ρ)`. -/
def lwrVelocity (vmax ρ : ℝ) : ℝ :=
  vmax * (1 - ρ)

/-- Definitional unfolding of `lwrVelocity`. -/
theorem lwrVelocity_def (vmax ρ : ℝ) :
    lwrVelocity vmax ρ = vmax * (1 - ρ) :=
  rfl

/-- Free-flow velocity at zero density: `lwrVelocity vmax 0 = vmax`. -/
@[simp, grind =]
theorem lwrVelocity_zero (vmax : ℝ) : lwrVelocity vmax 0 = vmax := by
  simp [lwrVelocity_def]

/-- Jam velocity at unit density: `lwrVelocity vmax 1 = 0`. -/
@[simp, grind =]
theorem lwrVelocity_one (vmax : ℝ) : lwrVelocity vmax 1 = 0 := by
  simp [lwrVelocity_def]

/-- Velocity bounds: for `0 ≤ vmax` and `ρ ∈ [0, 1]`, `lwrVelocity vmax ρ ∈ [0, vmax]`. -/
theorem lwrVelocity_mem_Icc {vmax ρ : ℝ} (hv : 0 ≤ vmax) (hρ : ρ ∈ Set.Icc 0 1) :
    lwrVelocity vmax ρ ∈ Set.Icc 0 vmax := by
  rw [lwrVelocity_def, Set.mem_Icc]
  obtain ⟨h0, h1⟩ := hρ
  constructor
  · exact mul_nonneg hv (sub_nonneg.mpr h1)
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left (sub_le_self 1 h0) hv

/-- Global differentiability of `lwrVelocity vmax`. -/
theorem differentiable_lwrVelocity (vmax : ℝ) : Differentiable ℝ (lwrVelocity vmax) := by
  have heq : lwrVelocity vmax = fun ρ ↦ vmax * (1 - ρ) := funext (lwrVelocity_def vmax)
  rw [heq]
  exact differentiable_const _ |>.mul ((differentiable_const _).sub differentiable_id)

/-- Exact derivative of the LWR velocity: `deriv (lwrVelocity vmax) ρ = -vmax`. -/
@[simp]
theorem deriv_lwrVelocity (vmax ρ : ℝ) : deriv (lwrVelocity vmax) ρ = -vmax := by
  have hd : HasDerivAt (lwrVelocity vmax) (vmax * (0 - 1)) ρ := by
    have heq : lwrVelocity vmax = fun r ↦ vmax * (1 - r) := funext (lwrVelocity_def vmax)
    rw [heq]
    exact ((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)).const_mul vmax
  rw [hd.deriv]
  ring

/-- Scalar LWR traffic flux `f(ρ) = ρ * v(ρ) = vmax * ρ * (1 - ρ)`. -/
def lwrScalarFlux (vmax ρ : ℝ) : ℝ :=
  ρ * lwrVelocity vmax ρ

/-- Definitional unfolding of `lwrScalarFlux`. -/
theorem lwrScalarFlux_def (vmax ρ : ℝ) :
    lwrScalarFlux vmax ρ = ρ * lwrVelocity vmax ρ :=
  rfl

/-- Expanded polynomial formula `lwrScalarFlux vmax ρ = vmax * ρ * (1 - ρ)`. -/
theorem lwrScalarFlux_eq (vmax ρ : ℝ) :
    lwrScalarFlux vmax ρ = vmax * ρ * (1 - ρ) := by
  rw [lwrScalarFlux_def, lwrVelocity_def]
  ring

/-- Vanishing of the LWR scalar flux at zero density. -/
@[simp, grind =]
theorem lwrScalarFlux_zero (vmax : ℝ) : lwrScalarFlux vmax 0 = 0 := by
  simp [lwrScalarFlux_def]

/-- Vanishing of the LWR scalar flux at unit jam density. -/
@[simp, grind =]
theorem lwrScalarFlux_one (vmax : ℝ) : lwrScalarFlux vmax 1 = 0 := by
  simp [lwrScalarFlux_def]

/-- Global differentiability of `lwrScalarFlux vmax`. -/
theorem differentiable_lwrScalarFlux (vmax : ℝ) : Differentiable ℝ (lwrScalarFlux vmax) := by
  have heq : lwrScalarFlux vmax = fun ρ ↦ ρ * lwrVelocity vmax ρ := funext (lwrScalarFlux_def vmax)
  rw [heq]
  exact differentiable_id.mul (differentiable_lwrVelocity vmax)

/-- Exact derivative of the LWR scalar flux: `deriv (lwrScalarFlux vmax) ρ = vmax * (1 - 2 * ρ)`. -/
@[simp]
theorem deriv_lwrScalarFlux (vmax ρ : ℝ) :
    deriv (lwrScalarFlux vmax) ρ = vmax * (1 - 2 * ρ) := by
  have heq : lwrScalarFlux vmax = fun r ↦ vmax * r * (1 - r) := funext (lwrScalarFlux_eq vmax)
  have hd : HasDerivAt (fun r : ℝ ↦ vmax * r * (1 - r))
      ((vmax * 1) * (1 - ρ) + vmax * ρ * (0 - 1)) ρ :=
    ((hasDerivAt_id ρ).const_mul vmax).mul ((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ))
  rw [heq, hd.deriv]
  ring

/-- Product-rule identity `deriv (lwrScalarFlux vmax) ρ = v(ρ) + ρ * v'(ρ)`. -/
theorem deriv_lwrScalarFlux_eq_vel_add (vmax ρ : ℝ) :
    deriv (lwrScalarFlux vmax) ρ = lwrVelocity vmax ρ + ρ * deriv (lwrVelocity vmax) ρ := by
  rw [deriv_lwrScalarFlux, lwrVelocity_def, deriv_lwrVelocity]
  ring

/-- Strict concavity of `lwrScalarFlux vmax` on `ℝ` for `0 < vmax`. -/
theorem strictConcaveOn_lwrScalarFlux {vmax : ℝ} (hv : 0 < vmax) :
    StrictConcaveOn ℝ Set.univ (lwrScalarFlux vmax) := by
  refine StrictAnti.strictConcaveOn_univ_of_deriv (differentiable_lwrScalarFlux vmax).continuous ?_
  intro a b hab
  rw [deriv_lwrScalarFlux, deriv_lwrScalarFlux]
  nlinarith

/-- Rankine–Hugoniot speed of `lwrScalarFlux vmax` for distinct densities `ρMinus ≠ ρPlus`. -/
theorem rankineHugoniotSpeed_lwrScalarFlux {vmax ρMinus ρPlus : ℝ} (hne : ρMinus ≠ ρPlus) :
    TauCeti.PDE.rankineHugoniotSpeed (lwrScalarFlux vmax) ρMinus ρPlus =
      vmax * (1 - ρMinus - ρPlus) := by
  rw [TauCeti.PDE.rankineHugoniotSpeed_apply, lwrScalarFlux_eq, lwrScalarFlux_eq]
  have hsub : ρPlus - ρMinus ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp
  ring

/-- Strict Lax shock admissibility for the strictly concave LWR flux (`0 < vmax`): `(ρMinus, ρPlus)`
is a strict Lax shock if and only if `ρMinus < ρPlus` (opposite to the strictly convex Burgers
flux). -/
theorem isStrictLaxShock_lwrScalarFlux_iff {vmax ρMinus ρPlus : ℝ} (hv : 0 < vmax) :
    TauCeti.PDE.IsStrictLaxShock (lwrScalarFlux vmax) ρMinus ρPlus ↔ ρMinus < ρPlus := by
  rw [TauCeti.PDE.isStrictLaxShock_iff]
  constructor
  · rintro ⟨hne, _, _, h1, h2⟩
    rw [deriv_lwrScalarFlux] at h1
    rw [deriv_lwrScalarFlux] at h2
    rw [rankineHugoniotSpeed_lwrScalarFlux hne] at h1 h2
    nlinarith
  · intro hlt
    refine ⟨hlt.ne, differentiable_lwrScalarFlux vmax ρMinus,
      differentiable_lwrScalarFlux vmax ρPlus, ?_, ?_⟩
    · rw [deriv_lwrScalarFlux, rankineHugoniotSpeed_lwrScalarFlux hlt.ne]
      nlinarith
    · rw [deriv_lwrScalarFlux, rankineHugoniotSpeed_lwrScalarFlux hlt.ne]
      nlinarith

/-- Vector-valued LWR flux `u ↦ [lwrScalarFlux vmax (u 0)]` on `Fin 1 → ℝ`. -/
def lwrVecFlux (vmax : ℝ) (u : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ lwrScalarFlux vmax (u 0)

/-- Definitional unfolding of `lwrVecFlux`. -/
theorem lwrVecFlux_def (vmax : ℝ) (u : Fin 1 → ℝ) :
    lwrVecFlux vmax u = fun _ ↦ lwrScalarFlux vmax (u 0) :=
  rfl

/-- Evaluation formula for `lwrVecFlux`. -/
@[simp, grind =]
theorem lwrVecFlux_apply (vmax : ℝ) (u : Fin 1 → ℝ) :
    lwrVecFlux vmax u 0 = lwrScalarFlux vmax (u 0) :=
  rfl

/-- Arbitrary-coordinate evaluation for `lwrVecFlux`. -/
theorem lwrVecFlux_apply_coord (vmax : ℝ) (u : Fin 1 → ℝ) (i : Fin 1) :
    lwrVecFlux vmax u i = lwrScalarFlux vmax (u 0) := by
  obtain rfl : i = 0 := Fin.eq_zero i
  rfl

/-- Smoothness (`C^∞`) of `lwrVecFlux vmax` on `Fin 1 → ℝ`. -/
theorem contDiff_lwrVecFlux (vmax : ℝ) : ContDiff ℝ ⊤ (lwrVecFlux vmax) := by
  have heq : lwrVecFlux vmax = fun u _ ↦ vmax * u 0 * (1 - u 0) := by
    ext u i
    rw [lwrVecFlux_apply_coord, lwrScalarFlux_eq]
  rw [heq]
  have h0 : ContDiff ℝ ⊤ (fun u : Fin 1 → ℝ ↦ u 0) :=
    contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0
  exact contDiff_pi.mpr fun _ ↦ (contDiff_const.mul h0).mul (contDiff_const.sub h0)

/-- Global differentiability of `lwrVecFlux vmax`. -/
theorem differentiable_lwrVecFlux (vmax : ℝ) : Differentiable ℝ (lwrVecFlux vmax) :=
  ((contDiff_lwrVecFlux vmax).of_le le_top).differentiable one_ne_zero

/-- Exact Jacobian matrix of `lwrVecFlux vmax`: `[[vmax * (1 - 2 * u₀)]]`. -/
@[simp, grind =]
theorem jacobianMatrix_lwrVecFlux (vmax : ℝ) (u : Fin 1 → ℝ) :
    jacobianMatrix (lwrVecFlux vmax) u = Matrix.of fun _ _ ↦ vmax * (1 - 2 * u 0) := by
  ext i j
  obtain rfl : i = 0 := Fin.eq_zero i
  obtain rfl : j = 0 := Fin.eq_zero j
  rw [jacobianMatrix_apply_eq_deriv (differentiable_lwrVecFlux vmax u) 0 0, Matrix.of_apply]
  have hline : (fun τ : ℝ ↦ lwrVecFlux vmax (u + τ • Pi.single 0 (1 : ℝ)) 0) =
      fun τ ↦ lwrScalarFlux vmax (u 0 + τ) := by
    ext τ
    rw [lwrVecFlux_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
  have hcomp : HasDerivAt (fun τ : ℝ ↦ lwrScalarFlux vmax (u 0 + τ))
      (deriv (lwrScalarFlux vmax) (u 0 + 0) * 1) 0 :=
    ((differentiable_lwrScalarFlux vmax (u 0 + 0)).hasDerivAt).comp 0
      ((hasDerivAt_id (0 : ℝ)).const_add (u 0))
  rw [hline, hcomp.deriv, add_zero, mul_one, deriv_lwrScalarFlux]

/-- Global hyperbolicity of `lwrVecFlux vmax` on `Set.univ`. -/
theorem isHyperbolicOn_lwrVecFlux (vmax : ℝ) : IsHyperbolicOn (lwrVecFlux vmax) Set.univ :=
  isHyperbolicOn_finOne (lwrVecFlux vmax) Set.univ

/-- Equivalence between `IsClassicalSystemSolution (lwrVecFlux vmax) 0` and scalar classical
solutions of `lwrScalarFlux vmax`. -/
theorem isClassicalSystemSolution_lwrVecFlux_iff {vmax : ℝ} {I Ω : Set ℝ} {u : ℝ × ℝ → ℝ} :
    IsClassicalSystemSolution (lwrVecFlux vmax) 0 I Ω (fun p _ ↦ u p) ↔
      TauCeti.PDE.IsClassicalConservationSolution (lwrScalarFlux vmax) I Ω u :=
  isClassicalSystemSolution_finOne_iff

/-- Roe matrix `[[vmax * (1 - q_r - q_l)]]` for the LWR traffic-flow equation. -/
def lwrRoeMatrix (vmax : ℝ) (ql qr : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ vmax * (1 - qr 0 - ql 0)

/-- Definitional unfolding of `lwrRoeMatrix`. -/
theorem lwrRoeMatrix_def (vmax : ℝ) (ql qr : Fin 1 → ℝ) :
    lwrRoeMatrix vmax ql qr = Matrix.of fun _ _ ↦ vmax * (1 - qr 0 - ql 0) :=
  rfl

/-- Entrywise evaluation of `lwrRoeMatrix`. -/
@[simp, grind =]
theorem lwrRoeMatrix_apply (vmax : ℝ) (ql qr : Fin 1 → ℝ) (i j : Fin 1) :
    lwrRoeMatrix vmax ql qr i j = vmax * (1 - qr 0 - ql 0) :=
  rfl

/-- `lwrRoeMatrix vmax ql qr` equals the Jacobian of `lwrVecFlux vmax` at `arithAvg ql qr`. -/
theorem lwrRoeMatrix_eq_jacobian_arithAvg (vmax : ℝ) (ql qr : Fin 1 → ℝ) :
    lwrRoeMatrix vmax ql qr = jacobianMatrix (lwrVecFlux vmax) (arithAvg ql qr) := by
  ext i j
  simp only [lwrRoeMatrix_apply, jacobianMatrix_lwrVecFlux, Matrix.of_apply, arithAvg_apply]
  ring

/-- Diagonal equality `lwrRoeMatrix vmax q q = jacobianMatrix (lwrVecFlux vmax) q`. -/
theorem lwrRoeMatrix_self (vmax : ℝ) (q : Fin 1 → ℝ) :
    lwrRoeMatrix vmax q q = jacobianMatrix (lwrVecFlux vmax) q := by
  rw [lwrRoeMatrix_eq_jacobian_arithAvg, arithAvg_self]

/-- Consistency property (i) for `lwrRoeMatrix vmax` on `Set.univ`. -/
theorem isRoeConsistentOn_lwr (vmax : ℝ) :
    IsRoeConsistentOn (lwrVecFlux vmax) Set.univ (lwrRoeMatrix vmax) := by
  have hfun : lwrRoeMatrix vmax =
      fun ql qr ↦ jacobianMatrix (lwrVecFlux vmax) (arithAvg ql qr) :=
    funext fun ql ↦ funext fun qr ↦ lwrRoeMatrix_eq_jacobian_arithAvg vmax ql qr
  rw [hfun]
  exact isRoeConsistentOn_jacobianMatrix_comp
    (fun _ _ ↦ ((contDiff_lwrVecFlux vmax).of_le le_top).contDiffAt)
    (fun qHat _ ↦ tendsto_arithAvg_within Set.univ qHat)

/-- Hyperbolicity property (ii) for `lwrRoeMatrix vmax` on `Set.univ`. -/
theorem isRoeHyperbolicOn_lwr (vmax : ℝ) :
    IsRoeHyperbolicOn Set.univ (lwrRoeMatrix vmax) :=
  fun ql _ qr _ ↦ isRealDiagonalizable_finOne (lwrRoeMatrix vmax ql qr)

/-- Rankine–Hugoniot property (iii) for `lwrRoeMatrix vmax` on `Set.univ`. -/
theorem satisfiesRankineHugoniotOn_lwr (vmax : ℝ) :
    SatisfiesRankineHugoniotOn (lwrVecFlux vmax) Set.univ (lwrRoeMatrix vmax) := by
  intro ql _ qr _
  ext i
  obtain rfl : i = 0 := Fin.eq_zero i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, lwrRoeMatrix_apply, Pi.sub_apply,
    lwrVecFlux_apply, lwrScalarFlux_eq]
  ring

/-- `lwrRoeMatrix vmax` is a full Roe matrix for `lwrVecFlux vmax` on `Set.univ`, satisfying
consistency, hyperbolicity, and the Rankine–Hugoniot jump condition. -/
theorem isRoeMatrixOn_lwr (vmax : ℝ) :
    IsRoeMatrixOn (lwrVecFlux vmax) Set.univ (lwrRoeMatrix vmax) :=
  ⟨isRoeConsistentOn_lwr vmax, isRoeHyperbolicOn_lwr vmax, satisfiesRankineHugoniotOn_lwr vmax⟩

/-- Uniqueness of the LWR Roe average state off the diagonal: whenever `vmax ≠ 0` and
`ql 0 ≠ qr 0`, any average state `qBar` satisfying
`jacobianMatrix (lwrVecFlux vmax) qBar *ᵥ (qr - ql) = lwrVecFlux vmax qr - lwrVecFlux vmax ql`
has `qBar 0 = (ql 0 + qr 0) / 2`. -/
theorem lwr_roe_avg_unique {vmax : ℝ} (hv : vmax ≠ 0) {qBar ql qr : Fin 1 → ℝ}
    (hne : ql 0 ≠ qr 0)
    (h : jacobianMatrix (lwrVecFlux vmax) qBar *ᵥ (qr - ql) =
      lwrVecFlux vmax qr - lwrVecFlux vmax ql) :
    qBar 0 = (ql 0 + qr 0) / 2 := by
  have h0 := congr_fun h 0
  simp only [jacobianMatrix_lwrVecFlux, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.of_apply, Pi.sub_apply, lwrVecFlux_apply, lwrScalarFlux_eq] at h0
  have hsub : qr 0 - ql 0 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hfac : vmax * (2 * qBar 0 - (ql 0 + qr 0)) * (qr 0 - ql 0) = 0 := by
    linear_combination -h0
  have hlin : 2 * qBar 0 - (ql 0 + qr 0) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsub)).resolve_left hv
  linarith

/-- Vector uniqueness of the LWR Roe average state: for `vmax ≠ 0` and `ql 0 ≠ qr 0`, any
Rankine–Hugoniot Jacobian average state `qBar` equals `arithAvg ql qr`. -/
theorem lwr_roe_avg_unique_vec {vmax : ℝ} (hv : vmax ≠ 0) {qBar ql qr : Fin 1 → ℝ}
    (hne : ql 0 ≠ qr 0)
    (h : jacobianMatrix (lwrVecFlux vmax) qBar *ᵥ (qr - ql) =
      lwrVecFlux vmax qr - lwrVecFlux vmax ql) :
    qBar = arithAvg ql qr := by
  ext i
  obtain rfl : i = 0 := Fin.eq_zero i
  simp [lwr_roe_avg_unique hv hne h]

/-- Conservative fluctuation identity for the LWR Roe wave `qr - ql` and wave speed
`vmax * (1 - qr 0 - ql 0)`: `fluctNeg s W + fluctPos s W = lwrVecFlux vmax qr - lwrVecFlux vmax ql`.
-/
theorem lwr_fluctuation_sum (vmax : ℝ) (ql qr : Fin 1 → ℝ) :
    let s : Fin 1 → ℝ := fun _ ↦ lwrRoeMatrix vmax ql qr 0 0
    let W : Fin 1 → Fin 1 → ℝ := fun _ ↦ qr - ql
    lwrRoeMatrix vmax ql qr *ᵥ W 0 = s 0 • W 0 ∧
      (∑ p : Fin 1, W p = qr - ql) ∧
      fluctNeg s W + fluctPos s W = lwrVecFlux vmax qr - lwrVecFlux vmax ql := by
  intro s W
  have heig : ∀ p : Fin 1, lwrRoeMatrix vmax ql qr *ᵥ W p = s p • W p := by
    intro p
    obtain rfl : p = 0 := Fin.eq_zero p
    ext i
    obtain rfl : i = 0 := Fin.eq_zero i
    simp [s, W, Matrix.mulVec, dotProduct]
  have hsumW : ∑ p : Fin 1, W p = qr - ql := Fin.sum_univ_one _
  exact ⟨heig 0, hsumW, fluctNeg_add_fluctPos_of_eigen (lwrRoeMatrix vmax ql qr) s W ql qr
    (lwrVecFlux vmax ql) (lwrVecFlux vmax qr) heig hsumW
    (satisfiesRankineHugoniotOn_lwr vmax ql (mem_univ _) qr (mem_univ _))⟩

/-- Wave-speed bound for the LWR Roe matrix: when `0 ≤ vmax` and `ql 0, qr 0 ∈ [0, 1]`,
`|lwrRoeMatrix vmax ql qr 0 0| ≤ vmax`. -/
theorem abs_lwrRoeMatrix_le {vmax : ℝ} (hv : 0 ≤ vmax) {ql qr : Fin 1 → ℝ}
    (hql : ql 0 ∈ Set.Icc 0 1) (hqr : qr 0 ∈ Set.Icc 0 1) :
    |lwrRoeMatrix vmax ql qr 0 0| ≤ vmax := by
  rw [lwrRoeMatrix_apply, abs_mul, abs_of_nonneg hv]
  have habs : |1 - qr 0 - ql 0| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hql.2, hqr.2], by linarith [hql.1, hqr.1]⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left habs hv

/-- Unknown flux map `f_U(ρ, n) = ρ * n` for learning the velocity closure of the LWR equation. -/
def lwrUnknownFlux (u n : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun i ↦ u i * n i

/-- Definitional unfolding of `lwrUnknownFlux`. -/
theorem lwrUnknownFlux_def (u n : Fin 1 → ℝ) :
    lwrUnknownFlux u n = fun i ↦ u i * n i :=
  rfl

/-- Coordinate evaluation of `lwrUnknownFlux`. -/
@[simp, grind =]
theorem lwrUnknownFlux_apply (u n : Fin 1 → ℝ) (i : Fin 1) :
    lwrUnknownFlux u n i = u i * n i :=
  rfl

/-- Exact product-rule Rankine–Hugoniot residual reduction for GoRINNs on the partially known LWR
equation with arithmetic averaging when `N` is differentiable at `arithAvg ql qr`:
`rhResidualVec lwrUnknownFlux N (arithAvg ql qr) ql qr 0` equals
`(N qBar 0 + qBar 0 * deriv (fun t ↦ N (fun _ ↦ t) 0) (qBar 0)) * (qr 0 - ql 0) -`
`(qr 0 * N qr 0 - ql 0 * N ql 0)` where `qBar = arithAvg ql qr`. -/
theorem rhResidualVec_lwrUnknownFlux (N : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (ql qr : Fin 1 → ℝ)
    (hN : DifferentiableAt ℝ N (arithAvg ql qr)) :
    rhResidualVec lwrUnknownFlux N (arithAvg ql qr) ql qr 0 =
      (N (arithAvg ql qr) 0 +
          (arithAvg ql qr) 0 * deriv (fun t ↦ N (fun _ ↦ t) 0) ((arithAvg ql qr) 0)) *
          (qr 0 - ql 0) -
        (qr 0 * N qr 0 - ql 0 * N ql 0) := by
  rw [rhResidualVec_eq_fderiv, Pi.sub_apply]
  let qBar := arithAvg ql qr
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hx : HasFDerivAt (fun x : Fin 1 → ℝ ↦ lwrUnknownFlux x (N qBar))
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ N qBar 0 • proj0) qBar := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    obtain rfl : i = 0 := Fin.eq_zero i
    have heq : (fun x : Fin 1 → ℝ ↦ lwrUnknownFlux x (N qBar) 0) =
        fun x ↦ N qBar 0 * proj0 x := by
      ext x
      simp [lwrUnknownFlux_apply, proj0, mul_comm]
    rw [heq]
    exact (proj0.hasFDerivAt.const_mul (N qBar 0)).congr_fderiv rfl
  have hn : HasFDerivAt (lwrUnknownFlux qBar)
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ qBar 0 • proj0) (N qBar) := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    obtain rfl : i = 0 := Fin.eq_zero i
    have heq : (fun n : Fin 1 → ℝ ↦ lwrUnknownFlux qBar n 0) =
        fun n ↦ qBar 0 * proj0 n := by
      ext n
      simp [lwrUnknownFlux_apply, proj0]
    rw [heq]
    exact (proj0.hasFDerivAt.const_mul (qBar 0)).congr_fderiv rfl
  rw [hx.fderiv, hn.fderiv, Pi.add_apply, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.pi_apply]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, proj0]
  rw [fderiv_finOne_apply_of_differentiableAt hN, Pi.sub_apply, Pi.sub_apply,
    lwrUnknownFlux_apply, lwrUnknownFlux_apply]
  dsimp only [qBar]
  ring

/-- Exact summed Rankine–Hugoniot loss expression for GoRINNs on the LWR equation. -/
theorem sumRH_lwrUnknownFlux {nt : ℕ} (N : (Fin 1 → ℝ) → (Fin 1 → ℝ))
    (Q : Fin nt → ℤ → Fin 1 → ℝ) (Nc : ℕ) (n : Fin nt)
    (hN : ∀ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ),
      DifferentiableAt ℝ N (arithAvg (Q n (i - 1)) (Q n i))) :
    sumRH lwrUnknownFlux N Q (fun m i ↦ arithAvg (Q m (i - 1)) (Q m i)) Nc n 0 =
      ∑ i ∈ Finset.Icc (1 : ℤ) (Nc : ℤ),
        ((N (arithAvg (Q n (i - 1)) (Q n i)) 0 +
            (arithAvg (Q n (i - 1)) (Q n i)) 0 *
              deriv (fun t ↦ N (fun _ ↦ t) 0) ((arithAvg (Q n (i - 1)) (Q n i)) 0)) *
            (Q n i 0 - Q n (i - 1) 0) -
          (Q n i 0 * N (Q n i) 0 - Q n (i - 1) 0 * N (Q n (i - 1)) 0)) := by
  rw [sumRH_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact rhResidualVec_lwrUnknownFlux N (Q n (i - 1)) (Q n i) (hN i hi)

/-- Exact LWR affine velocity closure `u ↦ [lwrVelocity vmax (u 0)]`. -/
def lwrTrueVelocity (vmax : ℝ) (u : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ lwrVelocity vmax (u 0)

/-- Definitional unfolding of `lwrTrueVelocity`. -/
theorem lwrTrueVelocity_def (vmax : ℝ) (u : Fin 1 → ℝ) :
    lwrTrueVelocity vmax u = fun _ ↦ lwrVelocity vmax (u 0) :=
  rfl

/-- Coordinate evaluation of `lwrTrueVelocity`. -/
@[simp, grind =]
theorem lwrTrueVelocity_apply (vmax : ℝ) (u : Fin 1 → ℝ) :
    lwrTrueVelocity vmax u 0 = lwrVelocity vmax (u 0) :=
  rfl

/-- Global differentiability of `lwrTrueVelocity vmax`. -/
theorem differentiable_lwrTrueVelocity (vmax : ℝ) :
    Differentiable ℝ (lwrTrueVelocity vmax) := by
  refine differentiable_pi.mpr fun _ ↦ ?_
  exact (differentiable_lwrVelocity vmax).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).differentiable

/-- Reconstructing the LWR flux: `partiallyKnownFlux 0 lwrUnknownFlux (lwrTrueVelocity vmax)`
coincides identically with `lwrVecFlux vmax`. -/
@[simp, grind =]
theorem partiallyKnownFlux_lwrTrueVelocity (vmax : ℝ) :
    partiallyKnownFlux 0 lwrUnknownFlux (lwrTrueVelocity vmax) = lwrVecFlux vmax := by
  ext u i
  obtain rfl : i = 0 := Fin.eq_zero i
  simp [partiallyKnownFlux_apply, lwrUnknownFlux_apply, lwrTrueVelocity_apply, lwrVecFlux_apply,
    lwrScalarFlux_def]

/-- The true LWR velocity closure `lwrTrueVelocity vmax` satisfies `SatisfiesUnknownRoeCond`
identically under arithmetic averaging for all states `ql, qr`. -/
theorem satisfiesUnknownRoeCond_lwrTrueVelocity (vmax : ℝ) (ql qr : Fin 1 → ℝ) :
    SatisfiesUnknownRoeCond lwrUnknownFlux (lwrTrueVelocity vmax) (arithAvg ql qr) ql qr := by
  rw [← rhResidualVec_eq_zero_iff]
  ext i
  obtain rfl : i = 0 := Fin.eq_zero i
  rw [rhResidualVec_lwrUnknownFlux _ ql qr (differentiable_lwrTrueVelocity vmax _), Pi.zero_apply]
  have hderiv : deriv (fun t : ℝ ↦ lwrTrueVelocity vmax (fun _ ↦ t) 0) ((arithAvg ql qr) 0) =
      -vmax := by
    have heq : (fun t : ℝ ↦ lwrTrueVelocity vmax (fun _ ↦ t) 0) = lwrVelocity vmax :=
      funext fun _ ↦ rfl
    rw [heq, deriv_lwrVelocity]
  rw [hderiv]
  simp only [lwrTrueVelocity_apply, lwrVelocity_def, arithAvg_apply]
  ring

/-- For the true LWR velocity closure `lwrTrueVelocity vmax`,
`gorinnRoeMatrix 0 lwrUnknownFlux (lwrTrueVelocity vmax) arithAvg` equals `lwrRoeMatrix vmax`. -/
theorem gorinnRoeMatrix_lwrTrueVelocity (vmax : ℝ) :
    gorinnRoeMatrix 0 lwrUnknownFlux (lwrTrueVelocity vmax) arithAvg = lwrRoeMatrix vmax := by
  ext ql qr i j
  rw [gorinnRoeMatrix_apply, partiallyKnownFlux_lwrTrueVelocity,
    ← lwrRoeMatrix_eq_jacobian_arithAvg]

/-- The cellwise Rankine–Hugoniot loss vanishes identically for the true LWR velocity closure
`lwrTrueVelocity vmax` under arithmetic state averaging. -/
theorem gorinnVecRHLoss_lwrTrueVelocity {nt : ℕ} (vmax : ℝ)
    (Q : Fin nt → ℤ → Fin 1 → ℝ) (Nc : ℕ) :
    gorinnVecRHLoss lwrUnknownFlux (lwrTrueVelocity vmax) Q
      (fun n i ↦ arithAvg (Q n (i - 1)) (Q n i)) Nc = 0 :=
  (gorinnVecRHLoss_eq_zero_iff _ _ _ _ _).mpr fun n i _ ↦
    satisfiesUnknownRoeCond_lwrTrueVelocity vmax (Q n (i - 1)) (Q n i)

/-- Explicit `gorinnNet` shallow-network specialization of the GoRINNs LWR Rankine–Hugoniot
residual. -/
theorem rhResidualVec_lwrUnknownFlux_gorinnNet {L : ℕ} (P : ShallowNetwork.Params 1 L)
    (ql qr : Fin 1 → ℝ) :
    rhResidualVec lwrUnknownFlux (fun u _ ↦ gorinnNet P u) (arithAvg ql qr) ql qr 0 =
      (gorinnNet P (arithAvg ql qr) + ((ql 0 + qr 0) / 2) *
        (∑ l : Fin L,
          P.weights l *
            (logisticSigmoid ((P.dirs l).ofLp 0 * ((ql 0 + qr 0) / 2) + P.biases l) *
              (1 - logisticSigmoid ((P.dirs l).ofLp 0 * ((ql 0 + qr 0) / 2) + P.biases l))) *
            (P.dirs l).ofLp 0)) * (qr 0 - ql 0) -
        (qr 0 * gorinnNet P qr - ql 0 * gorinnNet P ql) := by
  have hdiff : DifferentiableAt ℝ (fun (u : Fin 1 → ℝ) (_ : Fin 1) ↦ gorinnNet P u)
      (arithAvg ql qr) :=
    differentiable_gorinnNet_lift P (arithAvg ql qr)
  rw [rhResidualVec_lwrUnknownFlux _ ql qr hdiff]
  have hfun : (fun t : ℝ ↦ gorinnNet P (fun _ : Fin 1 ↦ t)) =
      fun t ↦ gorinnNet P (Function.update (arithAvg ql qr) 0 t) := by
    ext t
    congr 1
    ext i
    obtain rfl : i = 0 := Fin.eq_zero i
    simp
  have hpart := partial_gorinnNet P 0 (arithAvg ql qr)
  simp only [Fin.sum_univ_one, arithAvg_apply] at hpart
  change _ = _
  rw [show (fun t : ℝ ↦ ((fun u (_ : Fin 1) ↦ gorinnNet P u) (fun _ ↦ t)) 0) =
      fun t : ℝ ↦ gorinnNet P (fun _ : Fin 1 ↦ t) from rfl, hfun, arithAvg_apply, hpart]

end LWRBenchmark

/-! ### 5. Concrete Non-Vacuity & Periodic Godunov Witnesses -/

section ConcreteWitnesses

/-- Concrete non-vacuity witness for the inviscid Burgers benchmark: verifies the Gaussian initial
profile (`μ = 2`, `σ = 1/5`, `x0 = 0`), Roe matrix and Lax shock admissibility on `(1, 2)`,
CFL stability (`dt = 1/4`, `dx = 1`), conservative fluctuations, exact 2-cell periodic
high-resolution Godunov mass conservation with the van Leer flux limiter, nontrivial step
evolution (`11/8`, `13/8`), and zero GoRINNs Rankine–Hugoniot loss. -/
theorem witness_burgers :
    let h2 : 2 ≤ 2 := Nat.le_refl 2
    let ql : Fin 1 → ℝ := fun _ ↦ 1
    let qr : Fin 1 → ℝ := fun _ ↦ 2
    let Q₀ : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 1 else 2
    let Q : ℤ → Fin 1 → ℝ := periodicGhostExtend h2 Q₀
    let s : ℤ → Fin 1 → ℝ := fun j _ ↦ burgersRoeMatrix (Q j) (Q (j + 1)) 0 0
    let W : ℤ → Fin 1 → Fin 1 → ℝ := fun j _ ↦ Q (j + 1) - Q j
    let adjW : ℤ → Fin 1 → Fin 1 → ℝ := fun j p ↦
      if s j p < 0 then W (j + 1) p else if 0 < s j p then W (j - 1) p else W j p
    let Wtilde : ℤ → Fin 1 → Fin 1 → ℝ := fun j p ↦ limitedWave vanLeerLimiter (adjW j p) (W j p)
    let fNeg : ℤ → Fin 1 → ℝ := fun j ↦ fluctNeg (s j) (W j)
    let fPos : ℤ → Fin 1 → ℝ := fun j ↦ fluctPos (s j) (W j)
    let corr : ℤ → Fin 1 → ℝ := fun j ↦ hrCorrection (1 / 4) 1 (s j) (Wtilde j)
    let Qnext : ℤ → Fin 1 → ℝ := fun i ↦
      godunovHRStep (1 / 4) 1 (fPos (i - 1)) (fNeg i) (corr (i - 1)) (corr i) (Q i)
    gaussianProfile 2 (1 / 5) 0 0 = 2 ∧
      (∀ x : ℝ, 0 < gaussianProfile 2 (1 / 5) 0 x ∧ gaussianProfile 2 (1 / 5) 0 x ≤ 2) ∧
      gaussianProfile 2 (1 / 5) 0 (1 / 5) < 2 ∧
      IsRoeMatrixOn burgersVecFlux Set.univ burgersRoeMatrix ∧
      burgersRoeMatrix ql qr 0 0 = 3 / 2 ∧
      TauCeti.PDE.IsStrictLaxShock TauCeti.PDE.burgersFlux 2 1 ∧
      ¬ TauCeti.PDE.IsStrictLaxShock TauCeti.PDE.burgersFlux 1 2 ∧
      NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition (1 / 4) 1 (3 / 2) (1 / 2) ∧
      0 ≤ |(3 / 2 : ℝ)| * (1 - ((1 / 4 : ℝ) / 1) * |(3 / 2 : ℝ)|) ∧
      (∀ j : ℤ, fNeg j + fPos j = burgersVecFlux (Q (j + 1)) - burgersVecFlux (Q j)) ∧
      (∀ j : ℤ, corr j = 0) ∧
      (∑ i ∈ Finset.Icc (1 : ℤ) 2, Qnext i = ∑ k : Fin 2, Q₀ k) ∧
      Qnext 1 0 = 11 / 8 ∧
      Qnext 2 0 = 13 / 8 ∧
      Qnext 1 ≠ Q 1 ∧
      gorinnVecRHLoss burgersUnknownFlux burgersVecFlux
        (fun _ : Fin 1 ↦ Q) (fun _ i ↦ arithAvg (Q (i - 1)) (Q i)) 2 = 0 := by
  intro h2 ql qr Q₀ Q s W adjW Wtilde fNeg fPos corr Qnext
  have hQ_neg : ∀ j : ℤ, Q j = if j % 2 = 0 then (fun _ ↦ 2) else (fun _ ↦ 1) := by
    intro j
    dsimp only [Q]
    rw [periodicGhostExtend_def]
    have hmod : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have hm : (j - 1) % (2 : ℤ) = 1 := by omega
      ext d
      simp [h0, hm, Q₀]
    · have hm : (j - 1) % (2 : ℤ) = 0 := by omega
      have hne0 : j % 2 ≠ 0 := by omega
      ext d
      simp [hne0, hm, Q₀]
  have hs_val : ∀ j : ℤ, ∀ p : Fin 1, s j p = 3 / 2 := by
    intro j p
    dsimp only [s]
    rw [burgersRoeMatrix_apply, hQ_neg j, hQ_neg (j + 1)]
    have hmod : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have h1m : (j + 1) % 2 = 1 := by omega
      simp [h0, h1m]
      norm_num
    · have h0m : (j + 1) % 2 = 0 := by omega
      simp [h1, h0m]
      norm_num
  have hW_val : ∀ j : ℤ, ∀ p : Fin 1, W j p 0 = if j % 2 = 0 then -1 else 1 := by
    intro j p
    dsimp only [W]
    rw [Pi.sub_apply, hQ_neg (j + 1), hQ_neg j]
    have hmod : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have h1m : (j + 1) % 2 = 1 := by omega
      simp [h0, h1m]
      norm_num
    · have h0m : (j + 1) % 2 = 0 := by omega
      simp [h1, h0m]
      norm_num
  have hcorr_zero : ∀ j : ℤ, corr j = 0 := by
    intro j
    ext d
    obtain rfl : d = 0 := Fin.eq_zero d
    dsimp only [corr]
    rw [hrCorrection_def, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Fin.sum_univ_one]
    dsimp only [Wtilde]
    rw [limitedWave_def]
    have hsn : ¬ s j 0 < 0 := by rw [hs_val j 0]; norm_num
    have hsp : 0 < s j 0 := by rw [hs_val j 0]; norm_num
    have hθ : waveAngle (adjW j 0) (W j 0) = -1 := by
      dsimp only [adjW]
      simp only [hsn, hsp, ↓reduceIte, waveAngle_def, Fin.sum_univ_one, hW_val (j - 1) 0,
        hW_val j 0]
      have hmod : j % 2 = 0 ∨ j % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have hm : (j - 1) % 2 = 1 := by omega
        simp [h0, hm]
      · have hm : (j - 1) % 2 = 0 := by omega
        simp [h1, hm]
    rw [hθ, vanLeer_eq_zero_of_nonpos (by norm_num)]
    simp
  have hW_per : ∀ j : ℤ, W (j + (2 : ℕ)) = W j := by
    intro j
    ext p d
    obtain rfl : d = 0 := Fin.eq_zero d
    rw [hW_val (j + (2 : ℕ)) p, hW_val j p, show (j + (2 : ℕ)) % 2 = j % 2 by omega]
  have hs_per : ∀ j : ℤ, s (j + (2 : ℕ)) = s j := by
    intro j
    ext p
    rw [hs_val (j + (2 : ℕ)) p, hs_val j p]
  have hneg_per : ∀ j : ℤ, fNeg (j + (2 : ℕ)) = fNeg j := by
    intro j
    dsimp only [fNeg]
    rw [hs_per j, hW_per j]
  have hcorr_per : ∀ j : ℤ, corr (j + (2 : ℕ)) = corr j := by
    intro j
    rw [hcorr_zero, hcorr_zero]
  have hflux : ∀ j : ℤ, fNeg j + fPos j = burgersVecFlux (Q (j + 1)) - burgersVecFlux (Q j) := by
    intro j
    have heig : ∀ p : Fin 1, burgersRoeMatrix (Q j) (Q (j + 1)) *ᵥ W j p = s j p • W j p := by
      intro p
      obtain rfl : p = 0 := Fin.eq_zero p
      ext d
      obtain rfl : d = 0 := Fin.eq_zero d
      simp [s, W, Matrix.mulVec, dotProduct]
    exact fluctNeg_add_fluctPos_of_eigen (burgersRoeMatrix (Q j) (Q (j + 1))) (s j) (W j)
      (Q j) (Q (j + 1)) (burgersVecFlux (Q j)) (burgersVecFlux (Q (j + 1))) heig
      (Fin.sum_univ_one _) (satisfiesRankineHugoniotOn_burgers _ (mem_univ _) _ (mem_univ _))
  have hcons : ∑ i ∈ Finset.Icc (1 : ℤ) 2, Qnext i = ∑ k : Fin 2, Q₀ k := by
    change ∑ i ∈ Finset.Icc (1 : ℤ) ((2 : ℕ) : ℤ),
        godunovHRStep (1 / 4) 1 (fPos (i - 1)) (fNeg i) (corr (i - 1)) (corr i)
          (periodicGhostExtend h2 Q₀ i) =
      ∑ k : Fin 2, Q₀ k
    exact sum_periodicGhostExtend_godunovHRStep_eq (1 / 4) 1 burgersVecFlux h2 Q₀ fPos fNeg corr
      hneg_per hcorr_per hflux
  have hfNeg_val : ∀ j : ℤ, fNeg j = 0 := by
    intro j
    exact fluctNeg_of_nonneg (fun p ↦ by rw [hs_val j p]; norm_num) (W j)
  have hfPos_val : ∀ j : ℤ, fPos j 0 = if j % 2 = 0 then -(3 / 2) else 3 / 2 := by
    intro j
    dsimp only [fPos]
    rw [fluctPos_def, Finset.sum_apply, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul,
      speedPos_of_nonneg (by rw [hs_val j 0]; norm_num), hs_val j 0, hW_val j 0]
    split_ifs <;> ring
  have hQnext1 : Qnext 1 0 = 11 / 8 := by
    dsimp only [Qnext]
    rw [godunovHRStep_def, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply, smul_eq_mul, smul_eq_mul, hcorr_zero, hcorr_zero, hfNeg_val,
      hQ_neg 1, hfPos_val]
    norm_num
  have hQnext2 : Qnext 2 0 = 13 / 8 := by
    dsimp only [Qnext]
    rw [godunovHRStep_def, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply, smul_eq_mul, smul_eq_mul, hcorr_zero, hcorr_zero, hfNeg_val,
      hQ_neg 2, hfPos_val]
    norm_num
  have hne : Qnext 1 ≠ Q 1 := by
    intro hEq
    have h0 := congr_fun hEq 0
    rw [hQnext1, hQ_neg 1] at h0
    norm_num at h0
  have hCFL : NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition (1 / 4) 1 (3 / 2) (1 / 2) := by
    rw [NumericalAnalysis.FiniteVolume.satisfiesCFLCondition_iff]
    norm_num
  refine ⟨gaussianProfile_at_center 2 (1 / 5) 0,
    fun x ↦ ⟨gaussianProfile_pos (by norm_num) (1 / 5) 0 x,
      gaussianProfile_le (by norm_num) (1 / 5) 0 x⟩,
    gaussianProfile_lt_of_ne (by norm_num) (by norm_num) (by norm_num),
    isRoeMatrixOn_burgers, ?_, ?_, ?_, hCFL, ?_, hflux, hcorr_zero, hcons, hQnext1, hQnext2, hne,
    gorinnVecRHLoss_burgersVecFlux _ 2⟩
  · simp [ql, qr]
    norm_num
  · rw [TauCeti.PDE.isStrictLaxShock_burgersFlux_iff]
    norm_num
  · rw [TauCeti.PDE.isStrictLaxShock_burgersFlux_iff]
    norm_num
  · exact hrCorrection_cfl_coeff_nonneg_of_cfl hCFL (by norm_num)

/-- Concrete non-vacuity witness for the LWR traffic-flow benchmark: verifies `vmax = 7/10`,
`ρl = 1/4, ρr = 3/4`, `dt = 1/10, dx = 2/5`, Gaussian initial profile range in `[0, 1]`,
velocity range in `[0, vmax]`, CFL stability (`ν = 7/40`) across all states in `[0, 1]`, exact
`IsRoeMatrixOn` certification, stationary shock admissibility, and vanishing GoRINNs
Rankine–Hugoniot loss for `lwrTrueVelocity`. -/
theorem witness_lwr :
    let vmax : ℝ := 7 / 10
    let dt : ℝ := 1 / 10
    let dx : ℝ := 2 / 5
    let ql : Fin 1 → ℝ := fun _ ↦ 1 / 4
    let qr : Fin 1 → ℝ := fun _ ↦ 3 / 4
    let Q₀ : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 1 / 4 else 3 / 4
    let Q : ℤ → Fin 1 → ℝ := periodicGhostExtend (Nat.le_refl 2) Q₀
    (∀ x : ℝ, gaussianProfile 1 2 (-10) x ∈ Set.Icc 0 1) ∧
      (∀ x : ℝ, lwrVelocity vmax (gaussianProfile 1 2 (-10) x) ∈ Set.Icc 0 vmax) ∧
      lwrVelocity vmax (1 / 4) = 21 / 40 ∧
      lwrVelocity vmax (3 / 4) = 7 / 40 ∧
      lwrVelocity vmax (1 / 4) ∈ Set.Icc 0 vmax ∧
      lwrVelocity vmax (3 / 4) ∈ Set.Icc 0 vmax ∧
      NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition dt dx vmax (7 / 40) ∧
      (∀ u₁ u₂ : Fin 1 → ℝ, u₁ 0 ∈ Set.Icc 0 1 → u₂ 0 ∈ Set.Icc 0 1 →
        |lwrRoeMatrix vmax u₁ u₂ 0 0| ≤ vmax) ∧
      0 ≤ |lwrRoeMatrix vmax ql qr 0 0| *
        (1 - (dt / dx) * |lwrRoeMatrix vmax ql qr 0 0|) ∧
      IsRoeMatrixOn (lwrVecFlux vmax) Set.univ (lwrRoeMatrix vmax) ∧
      lwrRoeMatrix vmax ql qr 0 0 = 0 ∧
      lwrRoeMatrix vmax ql qr *ᵥ (qr - ql) = lwrVecFlux vmax qr - lwrVecFlux vmax ql ∧
      TauCeti.PDE.IsStrictLaxShock (lwrScalarFlux vmax) (1 / 4) (3 / 4) ∧
      SatisfiesUnknownRoeCond lwrUnknownFlux (lwrTrueVelocity vmax) (arithAvg ql qr) ql qr ∧
      gorinnVecRHLoss lwrUnknownFlux (lwrTrueVelocity vmax)
        (fun _ : Fin 1 ↦ Q) (fun _ i ↦ arithAvg (Q (i - 1)) (Q i)) 2 = 0 := by
  intro vmax dt dx ql qr Q₀ Q
  have hCFL : NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition dt dx vmax (7 / 40) := by
    rw [NumericalAnalysis.FiniteVolume.satisfiesCFLCondition_iff]
    norm_num [vmax, dt, dx]
  have hRoe := isRoeMatrixOn_lwr vmax
  refine ⟨fun x ↦ gaussianProfile_mem_Icc zero_le_one 2 (-10) x,
    fun x ↦ lwrVelocity_mem_Icc (by norm_num) (gaussianProfile_mem_Icc zero_le_one 2 (-10) x),
    by norm_num [lwrVelocity_def, vmax],
    by norm_num [lwrVelocity_def, vmax],
    lwrVelocity_mem_Icc (by norm_num) (by norm_num),
    lwrVelocity_mem_Icc (by norm_num) (by norm_num),
    hCFL,
    fun u₁ u₂ h1 h2 ↦ abs_lwrRoeMatrix_le (by norm_num) h1 h2,
    hrCorrection_cfl_coeff_nonneg_of_cfl hCFL
      (abs_lwrRoeMatrix_le (by norm_num) (by norm_num [ql]) (by norm_num [qr])),
    hRoe,
    by norm_num [lwrRoeMatrix_apply, ql, qr],
    hRoe.rankineHugoniot ql (mem_univ _) qr (mem_univ _),
    (isStrictLaxShock_lwrScalarFlux_iff (by norm_num)).mpr (by norm_num),
    satisfiesUnknownRoeCond_lwrTrueVelocity vmax ql qr,
    gorinnVecRHLoss_lwrTrueVelocity vmax _ 2⟩

end ConcreteWitnesses

end Papers.arxiv_2410_22193
