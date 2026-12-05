/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuwei Geng, Jasdeep Singh, Lili Ju, Boris
   Kramer, Zhu Wang, "Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models
   for Equations with Gradient Structure", arXiv:2401.12138, https://arxiv.org/abs/2401.12138,
   DOI: https://doi.org/10.1016/j.cma.2024.117033. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian
public import PaperLib.NumericalAnalysis.ModelReduction.LogLipschitz
public import Papers.arxiv_2401_12138.GPOpInfFramework

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dissipative 1D Allen–Cahn Gradient-Flow Model

Formalization of Section 5.3.1 (`\label{sec:1DAC}`, lines 1555–1666) of Yuwei Geng,
Jasdeep Singh, Lili Ju, Boris Kramer, and Zhu Wang, *Gradient Preserving Operator Inference:
Data-Driven Reduced-Order Models for Equations with Gradient Structure* (`arXiv:2401.12138`,
`manuscript_R1.tex`).

## Main declarations

- **General negative-definite identity & congruence**:
  `Papers.«arxiv-2401.12138».neg_neg_one_posDef`,
  `Papers.«arxiv-2401.12138».isNegDef_neg_one`,
  `Papers.«arxiv-2401.12138».reducedOperator_neg_one_of_isQOrthonormal`.
- **1D Allen–Cahn operator, Lyapunov functional, and gradient**:
  `Papers.«arxiv-2401.12138».ac1DMat`, `Papers.«arxiv-2401.12138».ac1DMat_mulVec`,
  `Papers.«arxiv-2401.12138».isSymm_ac1DMat`,
  `Papers.«arxiv-2401.12138».neg_ac1DMat_posSemidef`,
  `Papers.«arxiv-2401.12138».isNegSemidef_ac1DMat`,
  `Papers.«arxiv-2401.12138».dotProduct_neg_ac1DMat_mulVec`,
  `Papers.«arxiv-2401.12138».ac1DH`, `Papers.«arxiv-2401.12138».ac1DBarH`,
  `Papers.«arxiv-2401.12138».ac1DH_eq_quadratic_add_quartic`,
  `Papers.«arxiv-2401.12138».neg_card_div_four_le_ac1DH`,
  `Papers.«arxiv-2401.12138».neg_card_div_four_le_ac1D_reducedH`,
  `Papers.«arxiv-2401.12138».ac1DGradH`, `Papers.«arxiv-2401.12138».continuous_ac1DGradH`,
  `Papers.«arxiv-2401.12138».hasFDerivAt_ac1DH`,
  `Papers.«arxiv-2401.12138».fomRhs_neg_one_ac1DGradH`,
  `Papers.«arxiv-2401.12138».fomRhs_neg_one_ac1DGradH_apply`.
- **1D FOM, *SP-G*, and *GP-OpInf* dissipation laws & global log-Lipschitz bound**:
  `Papers.«arxiv-2401.12138».ac1D_hasDerivAt_H_comp_fomTrajectory`,
  `Papers.«arxiv-2401.12138».ac1D_H_antitoneOn_fom`,
  `Papers.«arxiv-2401.12138».ac1D_H_le_H_fom`,
  `Papers.«arxiv-2401.12138».ac1D_H_sub_H_eq_integral_fom`,
  `Papers.«arxiv-2401.12138».ac1D_H_lt_H_fom`,
  `Papers.«arxiv-2401.12138».ac1D_H_lt_H_fom_of_exists_ne_zero`,
  `Papers.«arxiv-2401.12138».ac1D_spg_H_le_H`,
  `Papers.«arxiv-2401.12138».ac1D_spg_H_sub_H_eq_integral_of_isQOrthonormal`,
  `Papers.«arxiv-2401.12138».ac1D_spg_H_lt_H_of_isQOrthonormal`,
  `Papers.«arxiv-2401.12138».ac1D_gpOpInf_H_le_H`,
  `Papers.«arxiv-2401.12138».ac1D_gpOpInf_H_lt_H`,
  `Papers.«arxiv-2401.12138».ac1D_fomRhs_one_sided_bound`,
  `Papers.«arxiv-2401.12138».ac1D_qLogLipschitzConst_fomRhs_le_one`,
  `Papers.«arxiv-2401.12138».ac1D_qLogLipschitzConst_spgRhs_le_one`.
- **1D parametric initial condition (L1578)**:
  `Papers.«arxiv-2401.12138».ac1DInitialU`,
  `Papers.«arxiv-2401.12138».ac1DInitialU_neg_one`,
  `Papers.«arxiv-2401.12138».ac1DInitialU_one`,
  `Papers.«arxiv-2401.12138».ac1DInitialU_endpoints_eq`,
  `Papers.«arxiv-2401.12138».hasDerivAt_ac1DInitialU`,
  `Papers.«arxiv-2401.12138».hasDerivAt_ac1DInitialU_neg_one`,
  `Papers.«arxiv-2401.12138».hasDerivAt_ac1DInitialU_one`.

## Source correspondence

- `manuscript_R1.tex`, Section `\label{sec:1DAC}`
  (lines 1555–1666, `arXiv:2401.12138`), strictly before `\end{document}`:
  - Semi-discrete gradient system `\eqref{eq:ac-r}` (L1568–1581):
    `ac1DMat`, `ac1DH`, `ac1DBarH`, `ac1DGradH`, `hasFDerivAt_ac1DH`,
    `fomRhs_neg_one_ac1DGradH`.
  - Parametric initial condition and periodic endpoint slopes (L1578): `ac1DInitialU`,
    `ac1DInitialU_endpoints_eq`, `hasDerivAt_ac1DInitialU_neg_one`,
    `hasDerivAt_ac1DInitialU_one` (in periodic BCs on $[-1, 1]$, matching spatial slopes
    $u_x(-1) = u_x(1) = 2\pi\mu$ correspond to $\partial u/\partial \mathbf{n}(-1) +
    \partial u/\partial \mathbf{n}(1) = 0$).
-/

public section

noncomputable section

open Matrix MeasureTheory intervalIntegral
open scoped Matrix

namespace Papers.arxiv_2401_12138

/-! ### 1. General Negative-Definite Identity and Algebraic Helpers -/

section GeneralHelpers

/-- `-(-1 : Matrix ι ι ℝ)` is symmetric positive definite for every index type `ι`. -/
theorem neg_neg_one_posDef (ι : Type*) [DecidableEq ι] :
    (-(-1 : Matrix ι ι ℝ)).PosDef := by
  rw [neg_neg]
  exact Matrix.PosDef.one

/-- `(-1 : Matrix ι ι ℝ)` is negative definite for every finite index type `ι`. -/
theorem isNegDef_neg_one (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsNegDef (-1 : Matrix ι ι ℝ) :=
  neg_posDef_imp_isNegDef (neg_neg_one_posDef ι)

/-- Under an orthonormal basis `Matrix.IsQOrthonormal 1 Phi`, the *SP-G* congruence reduction of
`-1` equals `-1` on the reduced space. -/
theorem reducedOperator_neg_one_of_isQOrthonormal {m r : Type*} [Fintype m] [DecidableEq m]
    [DecidableEq r] {Phi : Matrix m r ℝ} (hPhi : Matrix.IsQOrthonormal (1 : Matrix m m ℝ) Phi) :
    reducedOperator Phi (-1 : Matrix m m ℝ) = (-1 : Matrix r r ℝ) := by
  rw [reducedOperator_def, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul]
  have h1 : Phiᵀ * (1 : Matrix m m ℝ) * Phi = 1 :=
    (Matrix.isQOrthonormal_def (1 : Matrix m m ℝ) Phi).mp hPhi
  rw [Matrix.mul_one] at h1
  rw [h1]

private lemma quartic_sum_hasFDerivAt {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    HasFDerivAt (fun y : ι → ℝ ↦ (1 / 4 : ℝ) * ∑ j : ι, y j ^ 4)
      (Dynamics.dotProductCLM (fun j ↦ u j ^ 3)) u := by
  have hterm : ∀ j : ι, HasFDerivAt (fun y : ι → ℝ ↦ y j ^ 4)
      (((4 : ℝ) * u j ^ 3) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) u :=
    fun j ↦ by
      have hp :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).hasFDerivAt (x := u)).pow 4
      simpa only [ContinuousLinearMap.proj_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
        nsmul_eq_mul] using hp
  have hsum := HasFDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset ι)) ↦ hterm j
  refine (hsum.const_mul (1 / 4 : ℝ)).congr_fderiv ?_
  ext h
  simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, Dynamics.dotProductCLM_apply,
    smul_eq_mul, dotProduct]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma cubic_diff_mul_nonneg (a b : ℝ) : 0 ≤ (a - b) * (a ^ 3 - b ^ 3) := by
  have hfac : (a - b) * (a ^ 3 - b ^ 3) = (a - b) ^ 2 * (a ^ 2 + a * b + b ^ 2) := by ring
  have hquad : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
    nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
  rw [hfac]
  exact mul_nonneg (sq_nonneg _) hquad

private lemma double_well_term_ge (x : ℝ) :
    -(1 / 4 : ℝ) ≤ -(1 / 2 : ℝ) * x ^ 2 + (1 / 4 : ℝ) * x ^ 4 := by
  nlinarith [sq_nonneg (x ^ 2 - 1)]

private lemma qLogLipschitzConst_one_le_of_forall {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {F : (ι → ℝ) → (ι → ℝ)} {c : ℝ}
    (hbound : ∀ u v : ι → ℝ, dotProduct (u - v) (F u - F v) ≤ c * dotProduct (u - v) (u - v)) :
    Matrix.qLogLipschitzConst (1 : Matrix ι ι ℝ) F ≤ c := by
  rw [Matrix.qLogLipschitzConst_def]
  simp only [Matrix.qInner_one, Matrix.qNormSq_one]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let u₀ : ι → ℝ := fun _ ↦ 1
  have hu₀ : u₀ ≠ (0 : ι → ℝ) := fun h ↦ by
    have h0 := congrFun h i₀
    simp [u₀] at h0
  refine csSup_le ⟨_, u₀, 0, hu₀, rfl⟩ ?_
  rintro _ ⟨u, v, huv, rfl⟩
  have hpos : 0 < dotProduct (u - v) (u - v) := by
    simpa only [Matrix.qNormSq_one] using
      Matrix.qNormSq_pos Matrix.PosDef.one (sub_ne_zero.mpr huv)
  exact (div_le_iff₀ hpos).mpr (hbound u v)

end GeneralHelpers

/-! ### 2. One-Dimensional Allen–Cahn Equation -/

section AllenCahn1D

/-- Spatial finite-difference diffusion operator
`\mathbf{A} = (\epsilon^2 / \Delta x^2) \mathbf{L}_n` for the 1D periodic Allen–Cahn equation,
where `\mathbf{L}_n = -Matrix.periodicLaplacian n`. -/
def ac1DMat (eps dx : ℝ) (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℝ :=
  (eps ^ 2 / dx ^ 2) • (-Matrix.periodicLaplacian n)

/-- Definitional expansion of `Papers.«arxiv-2401.12138».ac1DMat`. -/
theorem ac1DMat_def (eps dx : ℝ) (n : ℕ) [NeZero n] :
    ac1DMat eps dx n = (eps ^ 2 / dx ^ 2) • (-Matrix.periodicLaplacian n) := by
  rfl

/-- Entrywise evaluation of `Papers.«arxiv-2401.12138».ac1DMat`. -/
@[simp, grind =] theorem ac1DMat_apply (eps dx : ℝ) (n : ℕ) [NeZero n] (i j : ZMod n) :
    ac1DMat eps dx n i j =
      (eps ^ 2 / dx ^ 2) *
        (-((if j = i then (2 : ℝ) else 0) - (if j = i + 1 then 1 else 0) -
          (if j = i - 1 then 1 else 0))) := by
  rw [ac1DMat_def, Matrix.smul_apply, Matrix.neg_apply, Matrix.periodicLaplacian_apply, smul_eq_mul]

/-- Three-point periodic stencil action of `ac1DMat`:
`(ac1DMat eps dx n *ᵥ u) j = (eps^2 / dx^2) * (u (j + 1) - 2 * u j + u (j - 1))`. -/
theorem ac1DMat_mulVec (eps dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) (j : ZMod n) :
    (ac1DMat eps dx n *ᵥ u) j = (eps ^ 2 / dx ^ 2) * (u (j + 1) - 2 * u j + u (j - 1)) := by
  rw [ac1DMat_def, Matrix.smul_mulVec, Matrix.neg_mulVec, Pi.smul_apply, Pi.neg_apply,
    Matrix.periodicLaplacian_mulVec, smul_eq_mul]
  ring

/-- Symmetry of the 1D Allen–Cahn spatial operator `ac1DMat`. -/
theorem isSymm_ac1DMat (eps dx : ℝ) (n : ℕ) [NeZero n] : (ac1DMat eps dx n).IsSymm := by
  rw [Matrix.IsSymm, ac1DMat_def, Matrix.transpose_smul, Matrix.transpose_neg,
    (Matrix.isSymm_periodicLaplacian n).eq]

/-- Positive semi-definiteness of `-ac1DMat eps dx n`. -/
theorem neg_ac1DMat_posSemidef (eps dx : ℝ) (n : ℕ) [NeZero n] :
    (-ac1DMat eps dx n).PosSemidef := by
  have hneg : -ac1DMat eps dx n = (eps ^ 2 / dx ^ 2) • Matrix.periodicLaplacian n := by
    rw [ac1DMat_def, smul_neg, neg_neg]
  rw [hneg]
  exact (Matrix.posSemidef_periodicLaplacian n).smul (by positivity)

/-- Negative semi-definiteness of `ac1DMat eps dx n`. -/
theorem isNegSemidef_ac1DMat (eps dx : ℝ) (n : ℕ) [NeZero n] :
    IsNegSemidef (ac1DMat eps dx n) :=
  neg_posSemidef_imp_isNegSemidef (neg_ac1DMat_posSemidef eps dx n)

/-- Dirichlet quadratic form identity for `-ac1DMat eps dx n`. -/
theorem dotProduct_neg_ac1DMat_mulVec (eps dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) :
    u ⬝ᵥ ((-ac1DMat eps dx n) *ᵥ u) =
      (eps ^ 2 / dx ^ 2) * ∑ j : ZMod n, (u (j + 1) - u j) ^ 2 := by
  have hneg : -ac1DMat eps dx n = (eps ^ 2 / dx ^ 2) • Matrix.periodicLaplacian n := by
    rw [ac1DMat_def, smul_neg, neg_neg]
  rw [hneg, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.dotProduct_periodicLaplacian_mulVec]

/-- Discrete 1D Allen–Cahn Lyapunov functional `H(u)` on `ZMod n → ℝ`. -/
def ac1DH (eps dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) : ℝ :=
  ∑ j : ZMod n,
    ((eps ^ 2 / (2 * dx ^ 2)) * (u (j + 1) - u j) ^ 2 - (1 / 2 : ℝ) * u j ^ 2 +
      (1 / 4 : ℝ) * u j ^ 4)

/-- Definitional expansion of `Papers.«arxiv-2401.12138».ac1DH`. -/
theorem ac1DH_def (eps dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) :
    ac1DH eps dx n u = ∑ j : ZMod n,
      ((eps ^ 2 / (2 * dx ^ 2)) * (u (j + 1) - u j) ^ 2 - (1 / 2 : ℝ) * u j ^ 2 +
        (1 / 4 : ℝ) * u j ^ 4) := by
  rfl

/-- Consistent scaled discrete Lyapunov functional `\overline{H}(u) = \Delta x \, H(u)`. -/
def ac1DBarH (eps dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) : ℝ :=
  dx * ac1DH eps dx n u

/-- Definitional expansion of `Papers.«arxiv-2401.12138».ac1DBarH`. -/
theorem ac1DBarH_def (eps dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) :
    ac1DBarH eps dx n u = dx * ac1DH eps dx n u := by
  rfl

/-- Quadratic-plus-quartic decomposition of `ac1DH`. -/
theorem ac1DH_eq_quadratic_add_quartic (eps dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) :
    ac1DH eps dx n u =
      (1 / 2 : ℝ) * (u ⬝ᵥ (-ac1DMat eps dx n) *ᵥ u) -
        (1 / 2 : ℝ) * (u ⬝ᵥ (1 : Matrix (ZMod n) (ZMod n) ℝ) *ᵥ u) +
        (1 / 4 : ℝ) * ∑ j : ZMod n, u j ^ 4 := by
  rw [ac1DH_def, dotProduct_neg_ac1DMat_mulVec, Matrix.one_mulVec]
  simp only [dotProduct, sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Coercive lower bound `-(n : ℝ) / 4 ≤ ac1DH eps dx n u` for every state `u : ZMod n → ℝ`. -/
theorem neg_card_div_four_le_ac1DH (eps dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) :
    -(n : ℝ) / 4 ≤ ac1DH eps dx n u := by
  rw [ac1DH_def]
  have hsum : ∑ _j : ZMod n, -(1 / 4 : ℝ) ≤ ∑ j : ZMod n,
      ((eps ^ 2 / (2 * dx ^ 2)) * (u (j + 1) - u j) ^ 2 - (1 / 2 : ℝ) * u j ^ 2 +
        (1 / 4 : ℝ) * u j ^ 4) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hdiff : 0 ≤ (eps ^ 2 / (2 * dx ^ 2)) * (u (j + 1) - u j) ^ 2 := by positivity
    linarith [double_well_term_ge (u j)]
  have hcard : ∑ _j : ZMod n, -(1 / 4 : ℝ) = -(n : ℝ) / 4 := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  linarith

/-- Coercive lower bound `-(n : ℝ) / 4 ≤ reducedH (ac1DH eps dx n) Phi ur` for any reduced state. -/
theorem neg_card_div_four_le_ac1D_reducedH {r : Type*} [Fintype r] (eps dx : ℝ) (n : ℕ) [NeZero n]
    (Phi : Matrix (ZMod n) r ℝ) (ur : r → ℝ) :
    -(n : ℝ) / 4 ≤ reducedH (ac1DH eps dx n) Phi ur := by
  rw [reducedH_def]
  exact neg_card_div_four_le_ac1DH eps dx n (Phi *ᵥ ur)

/-- Exact gradient of the 1D Allen–Cahn Lyapunov functional:
`\nabla_u H(u) = -A u - u + u^3`. -/
def ac1DGradH (eps dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) : ZMod n → ℝ :=
  -(ac1DMat eps dx n *ᵥ u) - u + fun j ↦ u j ^ 3

/-- Definitional expansion of `Papers.«arxiv-2401.12138».ac1DGradH`. -/
theorem ac1DGradH_def (eps dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) :
    ac1DGradH eps dx n u = -(ac1DMat eps dx n *ᵥ u) - u + fun j ↦ u j ^ 3 := by
  rfl

/-- Componentwise evaluation of `Papers.«arxiv-2401.12138».ac1DGradH`. -/
@[simp, grind =] theorem ac1DGradH_apply (eps dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ)
    (j : ZMod n) :
    ac1DGradH eps dx n u j = -(ac1DMat eps dx n *ᵥ u) j - u j + u j ^ 3 := by
  rfl

/-- Continuity of `ac1DGradH eps dx n` on `ZMod n → ℝ`. -/
theorem continuous_ac1DGradH (eps dx : ℝ) (n : ℕ) [NeZero n] :
    Continuous (ac1DGradH eps dx n) := by
  have hfun : ac1DGradH eps dx n =
      fun u ↦ -(Dynamics.mulVecCLM (ac1DMat eps dx n) u) - u + fun j ↦ u j ^ 3 := by
    ext u j
    rw [ac1DGradH_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Dynamics.mulVecCLM_apply]
  rw [hfun]
  refine (((Dynamics.mulVecCLM (ac1DMat eps dx n)).continuous.neg).sub continuous_id).add ?_
  exact continuous_pi fun j ↦ (continuous_apply j).pow 3

/-- Exact Fréchet derivative of `ac1DH eps dx n` everywhere on `ZMod n → ℝ`. -/
theorem hasFDerivAt_ac1DH (eps dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) :
    HasFDerivAt (ac1DH eps dx n) (Dynamics.dotProductCLM (ac1DGradH eps dx n u)) u := by
  have hfun : ac1DH eps dx n = fun y ↦
      (1 / 2 : ℝ) * (y ⬝ᵥ (-ac1DMat eps dx n) *ᵥ y) -
        (1 / 2 : ℝ) * (y ⬝ᵥ (1 : Matrix (ZMod n) (ZMod n) ℝ) *ᵥ y) +
        (1 / 4 : ℝ) * ∑ j : ZMod n, y j ^ 4 :=
    funext (ac1DH_eq_quadratic_add_quartic eps dx n)
  rw [hfun]
  have hneg_symm : (-ac1DMat eps dx n)ᵀ = -ac1DMat eps dx n := by
    rw [Matrix.transpose_neg, (isSymm_ac1DMat eps dx n).eq]
  have h1 := Dynamics.hasFDerivAt_quadraticForm hneg_symm u
  have h2 := Dynamics.hasFDerivAt_quadraticForm
    (Matrix.transpose_one : (1 : Matrix (ZMod n) (ZMod n) ℝ)ᵀ = 1) u
  have h3 := quartic_sum_hasFDerivAt u
  refine ((h1.sub h2).add h3).congr_fderiv ?_
  ext h
  simp only [add_apply, sub_apply, Dynamics.dotProductCLM_apply, Matrix.neg_mulVec,
    Matrix.one_mulVec, ac1DGradH_def]
  rw [← sub_dotProduct, ← add_dotProduct]

/-- FOM vector-field identity for the 1D Allen–Cahn system:
`fomRhs (-1) (ac1DGradH eps dx n) u = ac1DMat eps dx n *ᵥ u + u - fun j ↦ u j ^ 3`. -/
theorem fomRhs_neg_one_ac1DGradH (eps dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) :
    fomRhs (-1) (ac1DGradH eps dx n) u = ac1DMat eps dx n *ᵥ u + u - fun j ↦ u j ^ 3 := by
  rw [fomRhs_def, Matrix.neg_mulVec, Matrix.one_mulVec, ac1DGradH_def]
  ext j
  simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
  ring

/-- Componentwise finite-difference 1D Allen–Cahn FOM ODE right-hand side. -/
theorem fomRhs_neg_one_ac1DGradH_apply (eps dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ)
    (j : ZMod n) :
    fomRhs (-1) (ac1DGradH eps dx n) u j =
      (eps ^ 2 / dx ^ 2) * (u (j + 1) - 2 * u j + u (j - 1)) + u j - u j ^ 3 := by
  rw [fomRhs_neg_one_ac1DGradH, Pi.sub_apply, Pi.add_apply, ac1DMat_mulVec]

/-- Instantaneous dissipation rate along a 1D Allen–Cahn FOM trajectory:
`d/dt ac1DH eps dx n (u t) = - Matrix.qNormSq 1 (ac1DGradH eps dx n (u t)) ≤ 0`. -/
theorem ac1D_hasDerivAt_H_comp_fomTrajectory (eps dx : ℝ) (n : ℕ) [NeZero n]
    {u : ℝ → ZMod n → ℝ} {s : Set ℝ}
    (htraj : IsGradientFOMTrajectoryOn (-1) (ac1DGradH eps dx n) u s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ ac1DH eps dx n (u τ))
        (-Matrix.qNormSq (1 : Matrix (ZMod n) (ZMod n) ℝ) (ac1DGradH eps dx n (u t))) t ∧
      -Matrix.qNormSq (1 : Matrix (ZMod n) (ZMod n) ℝ) (ac1DGradH eps dx n (u t)) ≤ 0 := by
  have hd := hasDerivAt_H_comp_fomTrajectory (hasFDerivAt_ac1DH eps dx n) htraj ht
  rw [Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, ← Matrix.qNormSq_one] at hd
  exact ⟨hd, neg_nonpos.mpr (Matrix.qNormSq_nonneg Matrix.PosDef.one.posSemidef _)⟩

/-- Monotonicity of `ac1DH eps dx n ∘ u` along a 1D Allen–Cahn FOM trajectory on any convex
interval `s`. -/
theorem ac1D_H_antitoneOn_fom (eps dx : ℝ) (n : ℕ) [NeZero n] {u : ℝ → ZMod n → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (htraj : IsGradientFOMTrajectoryOn (-1) (ac1DGradH eps dx n) u s) :
    AntitoneOn (fun t ↦ ac1DH eps dx n (u t)) s :=
  H_antitoneOn_of_isNegSemidef (isNegDef_neg_one (ZMod n)).isNegSemidef hs
    (hasFDerivAt_ac1DH eps dx n) htraj

/-- Energy decay `ac1DH eps dx n (u t₂) ≤ ac1DH eps dx n (u t₁)` along a 1D Allen–Cahn FOM
trajectory on `[t₁, t₂]`. -/
theorem ac1D_H_le_H_fom (eps dx : ℝ) (n : ℕ) [NeZero n] {u : ℝ → ZMod n → ℝ} {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂)
    (htraj : IsGradientFOMTrajectoryOn (-1) (ac1DGradH eps dx n) u (Set.Icc t₁ t₂)) :
    ac1DH eps dx n (u t₂) ≤ ac1DH eps dx n (u t₁) :=
  H_le_H_of_isNegSemidef (isNegDef_neg_one (ZMod n)).isNegSemidef ht
    (hasFDerivAt_ac1DH eps dx n) htraj

/-- Exact integral energy dissipation balance for a 1D Allen–Cahn FOM trajectory on `[t₁, t₂]`. -/
theorem ac1D_H_sub_H_eq_integral_fom (eps dx : ℝ) (n : ℕ) [NeZero n] {u : ℝ → ZMod n → ℝ}
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (htraj : IsGradientFOMTrajectoryOn (-1) (ac1DGradH eps dx n) u (Set.Icc t₁ t₂)) :
    ac1DH eps dx n (u t₂) - ac1DH eps dx n (u t₁) =
      -∫ t in t₁..t₂,
        Matrix.qNormSq (1 : Matrix (ZMod n) (ZMod n) ℝ) (ac1DGradH eps dx n (u t)) := by
  have hcont : ContinuousOn (fun t ↦ ac1DGradH eps dx n (u t)) (Set.Icc t₁ t₂) :=
    (continuous_ac1DGradH eps dx n).comp_continuousOn htraj.continuousOn
  have hbal := (H_sub_H_eq_integral_nonpos_of_continuous (isNegDef_neg_one (ZMod n)).isNegSemidef
    ht (hasFDerivAt_ac1DH eps dx n) htraj hcont).1
  have hintegrand : (fun t ↦ ac1DGradH eps dx n (u t) ⬝ᵥ
      (-1 : Matrix (ZMod n) (ZMod n) ℝ) *ᵥ ac1DGradH eps dx n (u t)) =
      fun t ↦ -Matrix.qNormSq (1 : Matrix (ZMod n) (ZMod n) ℝ) (ac1DGradH eps dx n (u t)) := by
    ext t
    rw [Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, ← Matrix.qNormSq_one]
  rwa [hintegrand, intervalIntegral.integral_neg] at hbal

/-- Strict Lyapunov energy decrease for 1D Allen–Cahn FOM trajectories when `ac1DGradH` never
vanishes on `[t₁, t₂]`. -/
theorem ac1D_H_lt_H_fom (eps dx : ℝ) (n : ℕ) [NeZero n] {u : ℝ → ZMod n → ℝ} {t₁ t₂ : ℝ}
    (ht : t₁ < t₂)
    (htraj : IsGradientFOMTrajectoryOn (-1) (ac1DGradH eps dx n) u (Set.Icc t₁ t₂))
    (hgrad : ∀ t ∈ Set.Icc t₁ t₂, ac1DGradH eps dx n (u t) ≠ 0) :
    ac1DH eps dx n (u t₂) < ac1DH eps dx n (u t₁) :=
  H_lt_H_of_isNegDef (isNegDef_neg_one (ZMod n)) ht (hasFDerivAt_ac1DH eps dx n) htraj hgrad

/-- Sharp strict Lyapunov decrease for 1D Allen–Cahn FOM trajectories when `ac1DGradH ∘ u` is
nonzero at some point of `[t₁, t₂]`. -/
theorem ac1D_H_lt_H_fom_of_exists_ne_zero (eps dx : ℝ) (n : ℕ) [NeZero n]
    {u : ℝ → ZMod n → ℝ} {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (htraj : IsGradientFOMTrajectoryOn (-1) (ac1DGradH eps dx n) u (Set.Icc t₁ t₂))
    (hne : ∃ t ∈ Set.Icc t₁ t₂, ac1DGradH eps dx n (u t) ≠ 0) :
    ac1DH eps dx n (u t₂) < ac1DH eps dx n (u t₁) :=
  H_lt_H_of_isNegDef_of_continuous (isNegDef_neg_one (ZMod n)) ht (hasFDerivAt_ac1DH eps dx n)
    htraj ((continuous_ac1DGradH eps dx n).comp_continuousOn htraj.continuousOn) hne

/-- Intrusive *SP-G* ROM energy decay for 1D Allen–Cahn for any projection matrix `Phi`. -/
theorem ac1D_spg_H_le_H {r : Type*} [Fintype r] (eps dx : ℝ) (n : ℕ) [NeZero n]
    (Phi : Matrix (ZMod n) r ℝ) {ur : ℝ → r → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (htraj : IsGradientFOMTrajectoryOn (reducedOperator Phi (-1))
      (reducedGradH (ac1DGradH eps dx n) Phi) ur (Set.Icc t₁ t₂)) :
    reducedH (ac1DH eps dx n) Phi (ur t₂) ≤ reducedH (ac1DH eps dx n) Phi (ur t₁) :=
  spg_H_le_H_of_isNegSemidef (isNegDef_neg_one (ZMod n)).isNegSemidef Phi ht
    (hasFDerivAt_ac1DH eps dx n) htraj

/-- Integral dissipation balance for the *SP-G* ROM of 1D Allen–Cahn under orthonormal `Phi`. -/
theorem ac1D_spg_H_sub_H_eq_integral_of_isQOrthonormal {r : Type*} [Fintype r] [DecidableEq r]
    (eps dx : ℝ) (n : ℕ) [NeZero n] {Phi : Matrix (ZMod n) r ℝ}
    (hPhi : Matrix.IsQOrthonormal (1 : Matrix (ZMod n) (ZMod n) ℝ) Phi) {ur : ℝ → r → ℝ}
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (htraj : IsGradientFOMTrajectoryOn (reducedOperator Phi (-1))
      (reducedGradH (ac1DGradH eps dx n) Phi) ur (Set.Icc t₁ t₂)) :
    reducedH (ac1DH eps dx n) Phi (ur t₂) - reducedH (ac1DH eps dx n) Phi (ur t₁) =
      -∫ t in t₁..t₂, Matrix.qNormSq (1 : Matrix r r ℝ)
        (reducedGradH (ac1DGradH eps dx n) Phi (ur t)) := by
  have hcont : ContinuousOn (fun t ↦ reducedGradH (ac1DGradH eps dx n) Phi (ur t))
      (Set.Icc t₁ t₂) :=
    (continuous_reducedGradH (continuous_ac1DGradH eps dx n) Phi).comp_continuousOn
      htraj.continuousOn
  have hbal := (H_sub_H_eq_integral_nonpos_of_continuous
    (reducedOperator_isNegSemidef (isNegDef_neg_one (ZMod n)).isNegSemidef Phi) ht
    (fun z ↦ hasFDerivAt_reducedH Phi z (hasFDerivAt_ac1DH eps dx n (Phi *ᵥ z))) htraj hcont).1
  have hred : reducedOperator Phi (-1 : Matrix (ZMod n) (ZMod n) ℝ) = -1 :=
    reducedOperator_neg_one_of_isQOrthonormal hPhi
  have hintegrand : (fun t ↦ reducedGradH (ac1DGradH eps dx n) Phi (ur t) ⬝ᵥ
      reducedOperator Phi (-1) *ᵥ reducedGradH (ac1DGradH eps dx n) Phi (ur t)) =
      fun t ↦ -Matrix.qNormSq (1 : Matrix r r ℝ)
        (reducedGradH (ac1DGradH eps dx n) Phi (ur t)) := by
    ext t
    rw [hred, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, ← Matrix.qNormSq_one]
  rwa [hintegrand, intervalIntegral.integral_neg] at hbal

/-- Strict Lyapunov decrease for the 1D Allen–Cahn *SP-G* ROM under orthonormal `Phi`. -/
theorem ac1D_spg_H_lt_H_of_isQOrthonormal {r : Type*} [Fintype r] [DecidableEq r]
    (eps dx : ℝ) (n : ℕ) [NeZero n] {Phi : Matrix (ZMod n) r ℝ}
    (hPhi : Matrix.IsQOrthonormal (1 : Matrix (ZMod n) (ZMod n) ℝ) Phi)
    {ur : ℝ → r → ℝ} {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (htraj : IsGradientFOMTrajectoryOn (reducedOperator Phi (-1))
      (reducedGradH (ac1DGradH eps dx n) Phi) ur (Set.Icc t₁ t₂))
    (hne : ∃ t ∈ Set.Icc t₁ t₂, reducedGradH (ac1DGradH eps dx n) Phi (ur t) ≠ 0) :
    reducedH (ac1DH eps dx n) Phi (ur t₂) < reducedH (ac1DH eps dx n) Phi (ur t₁) :=
  spg_H_lt_H_of_isNegDef_of_continuous (isNegDef_neg_one (ZMod n)) hPhi.mulVec_injective ht
    (hasFDerivAt_ac1DH eps dx n) htraj
    ((continuous_reducedGradH (continuous_ac1DGradH eps dx n) Phi).comp_continuousOn
      htraj.continuousOn)
    hne

/-- Dissipative *GP-OpInf* ROM energy decay for 1D Allen–Cahn when `IsNegSemidef Dr`. -/
theorem ac1D_gpOpInf_H_le_H {r : Type*} [Fintype r] (eps dx : ℝ) (n : ℕ) [NeZero n]
    {Dr : Matrix r r ℝ} (hDr : IsNegSemidef Dr) (Phi : Matrix (ZMod n) r ℝ) {ur : ℝ → r → ℝ}
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (htraj : IsGPOpInfTrajectoryOn Dr (ac1DGradH eps dx n) Phi ur (Set.Icc t₁ t₂)) :
    reducedH (ac1DH eps dx n) Phi (ur t₂) ≤ reducedH (ac1DH eps dx n) Phi (ur t₁) :=
  gpOpInf_H_le_H_of_isNegSemidef hDr Phi ht (hasFDerivAt_ac1DH eps dx n) htraj

/-- Strict *GP-OpInf* ROM energy decrease for 1D Allen–Cahn when `IsNegDef Dr` and the reduced
gradient is nonzero at some point of `[t₁, t₂]`. -/
theorem ac1D_gpOpInf_H_lt_H {r : Type*} [Fintype r] (eps dx : ℝ) (n : ℕ) [NeZero n]
    {Dr : Matrix r r ℝ} (hDr : IsNegDef Dr) (Phi : Matrix (ZMod n) r ℝ) {ur : ℝ → r → ℝ}
    {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (htraj : IsGPOpInfTrajectoryOn Dr (ac1DGradH eps dx n) Phi ur (Set.Icc t₁ t₂))
    (hne : ∃ t ∈ Set.Icc t₁ t₂, reducedGradH (ac1DGradH eps dx n) Phi (ur t) ≠ 0) :
    reducedH (ac1DH eps dx n) Phi (ur t₂) < reducedH (ac1DH eps dx n) Phi (ur t₁) :=
  gpOpInf_H_lt_H_of_isNegDef_of_continuous hDr Phi ht (hasFDerivAt_ac1DH eps dx n) htraj
    ((continuous_reducedGradH (continuous_ac1DGradH eps dx n) Phi).comp_continuousOn
      ((isGPOpInfTrajectoryOn_iff_isGradientFOMTrajectoryOn.mp htraj).continuousOn))
    hne

/-- Global one-sided dissipativity inequality for the 1D Allen–Cahn FOM vector field:
`(u - v) ⬝ᵥ (fomRhs (-1) (ac1DGradH eps dx n) u - fomRhs (-1) (ac1DGradH eps dx n) v)
≤ (u - v) ⬝ᵥ (u - v)`. -/
theorem ac1D_fomRhs_one_sided_bound (eps dx : ℝ) (n : ℕ) [NeZero n] (u v : ZMod n → ℝ) :
    (u - v) ⬝ᵥ (fomRhs (-1) (ac1DGradH eps dx n) u - fomRhs (-1) (ac1DGradH eps dx n) v) ≤
      (u - v) ⬝ᵥ (u - v) := by
  have hdiff : fomRhs (-1) (ac1DGradH eps dx n) u - fomRhs (-1) (ac1DGradH eps dx n) v =
      ac1DMat eps dx n *ᵥ (u - v) + (u - v) - fun j ↦ u j ^ 3 - v j ^ 3 := by
    rw [fomRhs_neg_one_ac1DGradH, fomRhs_neg_one_ac1DGradH, Matrix.mulVec_sub]
    ext j
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [hdiff, dotProduct_sub, dotProduct_add]
  have hmat : (u - v) ⬝ᵥ (ac1DMat eps dx n *ᵥ (u - v)) ≤ 0 :=
    (isNegSemidef_iff.mp (isNegSemidef_ac1DMat eps dx n)) (u - v)
  have hcub : 0 ≤ (u - v) ⬝ᵥ (fun j ↦ u j ^ 3 - v j ^ 3) := by
    rw [dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ cubic_diff_mul_nonneg (u j) (v j)
  linarith

/-- Global logarithmic Lipschitz bound
`Matrix.qLogLipschitzConst 1 (fomRhs (-1) (ac1DGradH eps dx n)) ≤ 1` for the 1D Allen–Cahn FOM
vector field despite the cubic nonlinearity. -/
theorem ac1D_qLogLipschitzConst_fomRhs_le_one (eps dx : ℝ) (n : ℕ) [NeZero n] :
    Matrix.qLogLipschitzConst (1 : Matrix (ZMod n) (ZMod n) ℝ)
      (fomRhs (-1) (ac1DGradH eps dx n)) ≤ 1 :=
  qLogLipschitzConst_one_le_of_forall fun u v ↦ by
    simpa only [one_mul] using ac1D_fomRhs_one_sided_bound eps dx n u v

/-- Global logarithmic Lipschitz bound for the 1D Allen–Cahn *SP-G* ROM vector field under an
orthonormal basis `Phi`. -/
theorem ac1D_qLogLipschitzConst_spgRhs_le_one {r : Type*} [Fintype r] [DecidableEq r] [Nonempty r]
    (eps dx : ℝ) (n : ℕ) [NeZero n] {Phi : Matrix (ZMod n) r ℝ}
    (hPhi : Matrix.IsQOrthonormal (1 : Matrix (ZMod n) (ZMod n) ℝ) Phi) :
    Matrix.qLogLipschitzConst (1 : Matrix r r ℝ)
      (gpOpInfRhs (-1) (ac1DGradH eps dx n) Phi) ≤ 1 := by
  refine qLogLipschitzConst_one_le_of_forall fun yr₁ yr₂ ↦ ?_
  have hrhs : ∀ yr : r → ℝ,
      gpOpInfRhs (-1) (ac1DGradH eps dx n) Phi yr =
        Phiᵀ *ᵥ fomRhs (-1) (ac1DGradH eps dx n) (Phi *ᵥ yr) := fun yr ↦ by
    rw [gpOpInfRhs_def, reducedGradH_def, fomRhs_def, Matrix.neg_mulVec, Matrix.one_mulVec,
      Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg]
  rw [hrhs, hrhs, ← Matrix.mulVec_sub, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hnorm : dotProduct (yr₁ - yr₂) (yr₁ - yr₂) =
      dotProduct (Phi *ᵥ (yr₁ - yr₂)) (Phi *ᵥ (yr₁ - yr₂)) := by
    simpa only [Matrix.qNormSq_one] using (hPhi.qNormSq_mulVec (yr₁ - yr₂)).symm
  rw [one_mul, hnorm, Matrix.mulVec_sub]
  exact ac1D_fomRhs_one_sided_bound eps dx n (Phi *ᵥ yr₁) (Phi *ᵥ yr₂)

/-- Parametric initial condition `u_0(x; \mu) = \mu x^2 \sin(2 \pi x)` for the 1D Allen–Cahn
equation. -/
def ac1DInitialU (x mu : ℝ) : ℝ :=
  mu * x ^ 2 * Real.sin (2 * Real.pi * x)

/-- Definitional expansion of `Papers.«arxiv-2401.12138».ac1DInitialU`. -/
theorem ac1DInitialU_def (x mu : ℝ) :
    ac1DInitialU x mu = mu * x ^ 2 * Real.sin (2 * Real.pi * x) := by
  rfl

/-- Left periodic endpoint value `ac1DInitialU (-1) mu = 0`. -/
@[simp] theorem ac1DInitialU_neg_one (mu : ℝ) : ac1DInitialU (-1) mu = 0 := by
  rw [ac1DInitialU_def, mul_neg_one, Real.sin_neg, Real.sin_two_pi, neg_zero, mul_zero]

/-- Right periodic endpoint value `ac1DInitialU 1 mu = 0`. -/
@[simp] theorem ac1DInitialU_one (mu : ℝ) : ac1DInitialU 1 mu = 0 := by
  rw [ac1DInitialU_def, mul_one, Real.sin_two_pi, mul_zero]

/-- Periodic endpoint value matching `u_0(-1; \mu) = 0 = u_0(1; \mu)`. -/
theorem ac1DInitialU_endpoints_eq (mu : ℝ) : ac1DInitialU (-1) mu = ac1DInitialU 1 mu := by
  rw [ac1DInitialU_neg_one, ac1DInitialU_one]

/-- Spatial derivative of `x ↦ ac1DInitialU x mu` at any `x : ℝ`. -/
theorem hasDerivAt_ac1DInitialU (x mu : ℝ) :
    HasDerivAt (fun τ ↦ ac1DInitialU τ mu)
      (mu * (2 * x * Real.sin (2 * Real.pi * x) +
        x ^ 2 * (2 * Real.pi * Real.cos (2 * Real.pi * x)))) x := by
  have hfun : (fun τ ↦ ac1DInitialU τ mu) =
      fun τ ↦ mu * (τ ^ 2 * Real.sin (2 * Real.pi * τ)) := by
    ext τ
    rw [ac1DInitialU_def, mul_assoc]
  rw [hfun]
  have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have hsin : HasDerivAt (fun τ : ℝ ↦ Real.sin (2 * Real.pi * τ))
      (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) x :=
    (Real.hasDerivAt_sin (2 * Real.pi * x)).comp x
      (by simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 * Real.pi))
  refine ((hsq.mul hsin).const_mul mu).congr_deriv ?_
  ring

/-- Spatial derivative of `ac1DInitialU` at `x = -1` equals `2 * Real.pi * mu`. -/
theorem hasDerivAt_ac1DInitialU_neg_one (mu : ℝ) :
    HasDerivAt (fun τ ↦ ac1DInitialU τ mu) (2 * Real.pi * mu) (-1) := by
  refine (hasDerivAt_ac1DInitialU (-1) mu).congr_deriv ?_
  rw [show 2 * Real.pi * (-1 : ℝ) = -(2 * Real.pi) by ring, Real.sin_neg, Real.cos_neg,
    Real.sin_two_pi, Real.cos_two_pi]
  ring

/-- Spatial derivative of `ac1DInitialU` at `x = 1` equals `2 * Real.pi * mu`, matching
`hasDerivAt_ac1DInitialU_neg_one`. -/
theorem hasDerivAt_ac1DInitialU_one (mu : ℝ) :
    HasDerivAt (fun τ ↦ ac1DInitialU τ mu) (2 * Real.pi * mu) 1 := by
  refine (hasDerivAt_ac1DInitialU 1 mu).congr_deriv ?_
  simp only [mul_one, one_pow, Real.sin_two_pi, Real.cos_two_pi]
  ring

end AllenCahn1D

end Papers.arxiv_2401_12138
