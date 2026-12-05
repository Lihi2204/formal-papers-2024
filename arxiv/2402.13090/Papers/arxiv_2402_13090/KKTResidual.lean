module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Schmitz, Manuel Schaller, Matthias
   Voigt, Karl Worthmann, "Fast and memory-efficient optimization for large-scale data-driven
   predictive control", arXiv:2402.13090 (v1), https://arxiv.org/abs/2402.13090. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13090.AugmentedLagrangian

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Karush–Kuhn–Tucker Residual Optimality and Stopping-Tolerance Augmented Lagrangian

This module formalizes the Karush–Kuhn–Tucker (KKT) residual characterization, preconditioned
effective condition-number lower bounds, and the stopping-tolerance (`\delta > 0`) outer augmented
Lagrangian iteration from Section 4.1 (`\label{alg:al}`, `main.tex`, lines 313–330) and Section 5
(`main.tex`, lines 376–393) of Philipp Schmitz, Manuel Schaller, Matthias Voigt, and Karl
Worthmann, *"Fast and memory-efficient optimization for large-scale data-driven predictive
control"* (`arXiv:2402.13090v1`):

1. **Karush–Kuhn–Tucker residual and preconditioned effective conditioning**: `docpKKTResidual`,
   exact vanishing characterization (`docpKKTResidual_eq_zero_iff`), first-order DOCP optimality
   equivalence (`isDOCPOptimal_iff_exists_docpKKTResidual_eq_zero`), multiplier uniqueness under
   surjective `P` (`isDOCPOptimal_iff_existsUnique_docpKKTResidual_eq_zero`,
   `deePC_isDOCPOptimal_iff_existsUnique_docpKKTResidual_eq_zero`), and preconditioned effective
   conditioning (`one_le_effectiveCondNumber_preconditioned`).
2. **Outer-loop iterate, multiplier update, and `δ > 0` stopping-tolerance trajectory**:
   `AugLagIterate`, `augLagOuterUpdate`, stationarity transfer
   (`sub_transpose_mulVec_augLagOuterUpdate_lam`, `norm_stationarity_augLagOuterUpdate_le`), and
   `augLagInexactBFGSStep` / `augLagInexactBFGSSeq` establishing closed-form penalty growth
   (`augLagInexactBFGSSeq_mu`), inner stopping tolerance (`norm_grad_augLagInexactBFGSSeq_le`), and
   dual KKT stationarity (`norm_stationarity_augLagInexactBFGSSeq_le`).

## Main declarations

- `Papers.«arxiv-2402.13090».docpKKTResidual`,
  `Papers.«arxiv-2402.13090».docpKKTResidual_eq_zero_iff`,
  `Papers.«arxiv-2402.13090».isDOCPOptimal_iff_exists_docpKKTResidual_eq_zero`,
  `Papers.«arxiv-2402.13090».isDOCPOptimal_iff_existsUnique_docpKKTResidual_eq_zero`,
  `Papers.«arxiv-2402.13090».deePC_isDOCPOptimal_iff_existsUnique_docpKKTResidual_eq_zero`,
  `Papers.«arxiv-2402.13090».one_le_effectiveCondNumber_preconditioned`.
- `Papers.«arxiv-2402.13090».AugLagIterate`, `Papers.«arxiv-2402.13090».augLagOuterUpdate`,
  `Papers.«arxiv-2402.13090».sub_transpose_mulVec_augLagOuterUpdate_lam`,
  `Papers.«arxiv-2402.13090».norm_stationarity_augLagOuterUpdate_le`,
  `Papers.«arxiv-2402.13090».augLagInexactBFGSStep`,
  `Papers.«arxiv-2402.13090».augLagInexactBFGSSeq`,
  `Papers.«arxiv-2402.13090».augLagInexactBFGSSeq_mu`,
  `Papers.«arxiv-2402.13090».norm_grad_augLagInexactBFGSSeq_le`,
  `Papers.«arxiv-2402.13090».norm_stationarity_augLagInexactBFGSSeq_le`.

## Source correspondence

In `main.tex` (`arXiv:2402.13090v1`):
- Algorithm 1 (`\label{alg:al}`, `main.tex:313–330`): `AugLagIterate`, `augLagOuterUpdate`,
  `norm_stationarity_augLagOuterUpdate_le`, `augLagInexactBFGSStep`, `augLagInexactBFGSSeq`,
  `augLagInexactBFGSSeq_mu`, `norm_grad_augLagInexactBFGSSeq_le`,
  `norm_stationarity_augLagInexactBFGSSeq_le`.
- Section 5 KKT residual and preconditioned condition number (`main.tex:376–393`):
  `docpKKTResidual`, `docpKKTResidual_eq_zero_iff`,
  `isDOCPOptimal_iff_existsUnique_docpKKTResidual_eq_zero`,
  `deePC_isDOCPOptimal_iff_existsUnique_docpKKTResidual_eq_zero`,
  `one_le_effectiveCondNumber_preconditioned`.
-/

@[expose] public section

namespace Papers.arxiv_2402_13090

open Matrix
open scoped InnerProductSpace

/-! ### 1. Karush–Kuhn–Tucker residual and preconditioned effective conditioning -/

section KKTResidual

/-- Stacked first-order Karush–Kuhn–Tucker residual vector
`r = [S z - Pᵀ λ ; P z - x⁰] ∈ ℝ^{q + n}` for `min_z (1 / 2) zᵀ S z` subject to `P z = x⁰`. -/
def docpKKTResidual {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (z : Fin q → ℝ) (lam : Fin n → ℝ) : Fin (q + n) → ℝ :=
  Fin.append (S *ᵥ z - Pᵀ *ᵥ lam) (P *ᵥ z - xInit)

/-- Definitional unfolding of `docpKKTResidual`. -/
theorem docpKKTResidual_def {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (z : Fin q → ℝ) (lam : Fin n → ℝ) :
    docpKKTResidual S P xInit z lam =
      Fin.append (S *ᵥ z - Pᵀ *ᵥ lam) (P *ᵥ z - xInit) := rfl

@[simp, grind =]
theorem docpKKTResidual_castAdd {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (z : Fin q → ℝ) (lam : Fin n → ℝ) (j : Fin q) :
    docpKKTResidual S P xInit z lam (Fin.castAdd n j) = (S *ᵥ z - Pᵀ *ᵥ lam) j :=
  Fin.append_left _ _ j

@[simp, grind =]
theorem docpKKTResidual_natAdd {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (z : Fin q → ℝ) (lam : Fin n → ℝ) (i : Fin n) :
    docpKKTResidual S P xInit z lam (Fin.natAdd q i) = (P *ᵥ z - xInit) i :=
  Fin.append_right _ _ i

/-- Exact vanishing characterization of `docpKKTResidual`. -/
@[simp, grind =]
theorem docpKKTResidual_eq_zero_iff {n q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    {P : Matrix (Fin n) (Fin q) ℝ} {xInit : Fin n → ℝ}
    {z : Fin q → ℝ} {lam : Fin n → ℝ} :
    docpKKTResidual S P xInit z lam = 0 ↔
      S *ᵥ z - Pᵀ *ᵥ lam = 0 ∧ P *ᵥ z - xInit = 0 := by
  constructor
  · intro h0
    refine ⟨funext fun j ↦ ?_, funext fun i ↦ ?_⟩
    · have hj := congr_fun h0 (Fin.castAdd n j)
      rwa [docpKKTResidual_castAdd] at hj
    · have hi := congr_fun h0 (Fin.natAdd q i)
      rwa [docpKKTResidual_natAdd] at hi
  · rintro ⟨h1, h2⟩
    rw [docpKKTResidual_def, h1, h2]
    ext k
    exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k

private lemma injective_transpose_mulVec_of_surjective {n q : ℕ}
    {P : Matrix (Fin n) (Fin q) ℝ} (hP : Function.Surjective P.mulVec) :
    Function.Injective Pᵀ.mulVec := by
  intro u v huv
  have hdiff : Pᵀ *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
  obtain ⟨w, hw⟩ := hP (u - v)
  have hself : star (u - v) ⬝ᵥ (u - v) = 0 := by
    rw [star_trivial]
    calc (u - v) ⬝ᵥ (u - v) = (u - v) ⬝ᵥ (P *ᵥ w) := by conv_lhs => rhs; rw [← hw]
      _ = w ⬝ᵥ (Pᵀ *ᵥ (u - v)) := by rw [← dotProduct_transpose_mulVec]
      _ = 0 := by rw [hdiff, dotProduct_zero]
  exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hself)

/-- First-order KKT optimality equivalence for positive semidefinite equality-constrained QPs:
`IsDOCPOptimal S P xInit z` holds if and only if there exists a multiplier `lam` with
`docpKKTResidual S P xInit z lam = 0`. -/
theorem isDOCPOptimal_iff_exists_docpKKTResidual_eq_zero {n q : ℕ}
    {S : Matrix (Fin q) (Fin q) ℝ} (hS : S.PosSemidef)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ) (z : Fin q → ℝ) :
    IsDOCPOptimal S P xInit z ↔ ∃ lam : Fin n → ℝ, docpKKTResidual S P xInit z lam = 0 := by
  have hsym := hS.isHermitian.isSymm
  rw [isDOCPOptimal_iff]
  constructor
  · rintro ⟨hfeas, hmin⟩
    have horth_ker : ∀ d : Fin q → ℝ, P *ᵥ d = 0 → (S *ᵥ z) ⬝ᵥ d = 0 := by
      intro d hd
      by_contra hne
      set α : ℝ := (S *ᵥ z) ⬝ᵥ d
      have hdSd : 0 ≤ d ⬝ᵥ (S *ᵥ d) := by
        simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg d
      have hden : 0 < d ⬝ᵥ (S *ᵥ d) + 1 := by linarith
      set t : ℝ := -α / (d ⬝ᵥ (S *ᵥ d) + 1)
      have hfeas_t : P *ᵥ (z + t • d) = xInit := by
        rw [mulVec_add, mulVec_smul, hfeas, hd, smul_zero, add_zero]
      have hle := hmin (z + t • d) hfeas_t
      rw [docpCost_def, docpCost_def] at hle
      have hexp : (z + t • d) ⬝ᵥ (S *ᵥ (z + t • d)) =
          z ⬝ᵥ (S *ᵥ z) + 2 * t * α + t ^ 2 * (d ⬝ᵥ (S *ᵥ d)) := by
        have hcomm : z ⬝ᵥ (S *ᵥ d) = α := by
          rw [hsym.dotProduct_mulVec_comm, dotProduct_comm]
        simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, hcomm, show d ⬝ᵥ (S *ᵥ z) = α from dotProduct_comm _ _]
        ring
      rw [hexp] at hle
      have hneg : 2 * t * α + t ^ 2 * (d ⬝ᵥ (S *ᵥ d)) < 0 := by
        have hid : 2 * t * α + t ^ 2 * (d ⬝ᵥ (S *ᵥ d)) =
            -(α ^ 2 * (d ⬝ᵥ (S *ᵥ d) + 2) / (d ⬝ᵥ (S *ᵥ d) + 1) ^ 2) := by
          dsimp only [t]
          field_simp [hden.ne']
          ring
        rw [hid, neg_lt_zero]
        exact div_pos (mul_pos (sq_pos_of_ne_zero hne) (by linarith)) (sq_pos_of_pos hden)
      linarith
    let R_PT : Submodule ℝ (EuclideanSpace ℝ (Fin q)) := LinearMap.range (Matrix.toEuclideanLin Pᵀ)
    have hmem : WithLp.toLp 2 (S *ᵥ z) ∈ R_PTᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hPu : P *ᵥ u.ofLp = 0 := by
        have horth := (Submodule.mem_orthogonal R_PT u).mp hu
          (Matrix.toEuclideanLin Pᵀ (WithLp.toLp 2 (P *ᵥ u.ofLp)))
          ⟨WithLp.toLp 2 (P *ᵥ u.ofLp), rfl⟩
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at horth
        change u.ofLp ⬝ᵥ (Pᵀ *ᵥ (P *ᵥ u.ofLp)) = 0 at horth
        rw [dotProduct_transpose_mulVec] at horth
        exact dotProduct_star_self_eq_zero.mp (by simpa only [star_trivial] using horth)
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp]
      exact horth_ker u.ofLp hPu
    rw [Submodule.orthogonal_orthogonal] at hmem
    obtain ⟨lamE, hlamE⟩ := hmem
    refine ⟨lamE.ofLp, docpKKTResidual_eq_zero_iff.mpr ⟨?_, sub_eq_zero.mpr hfeas⟩⟩
    exact sub_eq_zero.mpr (congrArg WithLp.ofLp hlamE).symm
  · rintro ⟨lam, hres⟩
    obtain ⟨hstat, hfeas_sub⟩ := docpKKTResidual_eq_zero_iff.mp hres
    have hSz : S *ᵥ z = Pᵀ *ᵥ lam := sub_eq_zero.mp hstat
    have hfeas : P *ᵥ z = xInit := sub_eq_zero.mp hfeas_sub
    refine ⟨hfeas, fun z' hz' ↦ ?_⟩
    set d : Fin q → ℝ := z' - z
    have hz'_eq : z' = z + d := (add_sub_cancel z z').symm
    have hPd : P *ᵥ d = 0 := by
      dsimp only [d]
      rw [mulVec_sub, hz', hfeas, sub_self]
    have hzd : z ⬝ᵥ (S *ᵥ d) = 0 := by
      rw [hsym.dotProduct_mulVec_comm, dotProduct_comm, hSz, dotProduct_comm,
        dotProduct_transpose_mulVec, hPd, dotProduct_zero]
    have hdz : d ⬝ᵥ (S *ᵥ z) = 0 := by rw [← hsym.dotProduct_mulVec_comm, hzd]
    have hdSd : 0 ≤ d ⬝ᵥ (S *ᵥ d) := by
      simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg d
    rw [docpCost_def, docpCost_def, hz'_eq, mulVec_add, add_dotProduct, dotProduct_add,
      dotProduct_add, hzd, hdz]
    linarith

/-- Sharp KKT equivalence with **unique** Lagrange multiplier when `S.PosSemidef` and `P.mulVec` is
surjective: `IsDOCPOptimal S P xInit z ↔ ∃! lam, docpKKTResidual S P xInit z lam = 0`. -/
theorem isDOCPOptimal_iff_existsUnique_docpKKTResidual_eq_zero {n q : ℕ}
    {S : Matrix (Fin q) (Fin q) ℝ} {P : Matrix (Fin n) (Fin q) ℝ}
    (hS : S.PosSemidef) (hP : Function.Surjective P.mulVec)
    (xInit : Fin n → ℝ) (z : Fin q → ℝ) :
    IsDOCPOptimal S P xInit z ↔ ∃! lam : Fin n → ℝ, docpKKTResidual S P xInit z lam = 0 := by
  rw [isDOCPOptimal_iff_exists_docpKKTResidual_eq_zero hS]
  have hinj := injective_transpose_mulVec_of_surjective hP
  constructor
  · rintro ⟨lam, hlam⟩
    refine ⟨lam, hlam, fun lam' hlam' ↦ ?_⟩
    have h1 := (docpKKTResidual_eq_zero_iff.mp hlam).1
    have h2 := (docpKKTResidual_eq_zero_iff.mp hlam').1
    exact hinj (sub_eq_zero.mp h2 |>.symm.trans (sub_eq_zero.mp h1))
  · rintro ⟨lam, hlam, _⟩
    exact ⟨lam, hlam⟩

/-- Direct DeePC specialization of `isDOCPOptimal_iff_existsUnique_docpKKTResidual_eq_zero` for
controllable `(A, B)`, LTI data `(xTilde, uTilde)` with `uTilde` persistently exciting of order
`L + n` (`1 ≤ L`), and positive definite `Q`, `R`. -/
theorem deePC_isDOCPOptimal_iff_existsUnique_docpKKTResidual_eq_zero {n m N L : ℕ} (hL : 1 ≤ L)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B)
    {xTilde : Fin N → Fin n → ℝ} {uTilde : Fin N → Fin m → ℝ}
    (htraj : IsLTITrajectory A B xTilde uTilde)
    (hpe : IsPersistentlyExciting (L + n) uTilde)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef)
    (xInit : Fin n → ℝ) (z : Fin (N - L + 1) → ℝ) :
    IsDOCPOptimal (deePCMatrixS L Q R xTilde uTilde) (deePCMatrixP L xTilde) xInit z ↔
      ∃! lam : Fin n → ℝ,
        docpKKTResidual (deePCMatrixS L Q R xTilde uTilde) (deePCMatrixP L xTilde)
          xInit z lam = 0 :=
  isDOCPOptimal_iff_existsUnique_docpKKTResidual_eq_zero
    (posSemidef_deePCMatrixS L hQ hR xTilde uTilde)
    (surjective_deePCMatrixP_mulVec hL hctrl htraj hpe) xInit z

/-- For any positive definite BFGS inverse-Hessian preconditioner `B` (`B.PosDef`) and nonzero
matrix `S ≠ 0`, the preconditioned matrix `B * S` is nonzero and both `effectiveCondNumber S` and
`effectiveCondNumber (B * S)` lie in `[1, ∞)`. -/
theorem one_le_effectiveCondNumber_preconditioned {q : ℕ}
    {B S : Matrix (Fin q) (Fin q) ℝ} (hB : B.PosDef) (hS : S ≠ 0) :
    B * S ≠ 0 ∧ 1 ≤ effectiveCondNumber S ∧ 1 ≤ effectiveCondNumber (B * S) := by
  have hBS : B * S ≠ 0 := by
    intro h0
    have hinv : B⁻¹ * B = 1 := nonsing_inv_mul B ((isUnit_iff_isUnit_det B).mp hB.isUnit)
    have hS0 : S = 0 := by
      calc S = 1 * S := (Matrix.one_mul S).symm
        _ = (B⁻¹ * B) * S := by rw [hinv]
        _ = B⁻¹ * (B * S) := Matrix.mul_assoc _ _ _
        _ = 0 := by rw [h0, Matrix.mul_zero]
    exact hS hS0
  exact ⟨hBS, one_le_effectiveCondNumber hS, one_le_effectiveCondNumber hBS⟩

end KKTResidual

/-! ### 2. Outer-loop iterate and stopping-tolerance augmented Lagrangian BFGS -/

section InexactOuterLoop

/-- Outer-loop iterate `(z, lam, mu)` of the augmented Lagrangian method on `ℝ^q × ℝ^n × ℝ`. -/
@[ext]
structure AugLagIterate (n q : ℕ) where
  /-- Current primal iterate / warm-start vector `z ∈ ℝ^q`. -/
  z : Fin q → ℝ
  /-- Current Lagrange multiplier estimate `λ ∈ ℝ^n`. -/
  lam : Fin n → ℝ
  /-- Current quadratic penalty parameter `μ ∈ ℝ`. -/
  mu : ℝ

/-- Outer-loop multiplier and penalty update `(zNext, λ - μ (P zNext - x⁰), μ + μ_Δ)` given a new
primal iterate `zNext`. -/
def augLagOuterUpdate {n q : ℕ} (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (muDelta : ℝ) (st : AugLagIterate n q) (zNext : Fin q → ℝ) : AugLagIterate n q :=
  { z := zNext
    lam := st.lam - st.mu • (P *ᵥ zNext - xInit)
    mu := st.mu + muDelta }

/-- Definitional unfolding of `augLagOuterUpdate`. -/
theorem augLagOuterUpdate_def {n q : ℕ} (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (muDelta : ℝ) (st : AugLagIterate n q) (zNext : Fin q → ℝ) :
    augLagOuterUpdate P xInit muDelta st zNext =
      ⟨zNext, st.lam - st.mu • (P *ᵥ zNext - xInit), st.mu + muDelta⟩ := rfl

@[simp, grind =]
theorem augLagOuterUpdate_z {n q : ℕ} (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (muDelta : ℝ) (st : AugLagIterate n q) (zNext : Fin q → ℝ) :
    (augLagOuterUpdate P xInit muDelta st zNext).z = zNext := rfl

@[simp, grind =]
theorem augLagOuterUpdate_lam {n q : ℕ} (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (muDelta : ℝ) (st : AugLagIterate n q) (zNext : Fin q → ℝ) :
    (augLagOuterUpdate P xInit muDelta st zNext).lam =
      st.lam - st.mu • (P *ᵥ zNext - xInit) := rfl

@[simp, grind =]
theorem augLagOuterUpdate_mu {n q : ℕ} (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (muDelta : ℝ) (st : AugLagIterate n q) (zNext : Fin q → ℝ) :
    (augLagOuterUpdate P xInit muDelta st zNext).mu = st.mu + muDelta := rfl

/-- Exact algebraic identity linking the updated dual KKT stationarity residual
`S zNext - Pᵀ λ_{k+1}` to the inner-loop augmented Lagrangian gradient `∇_z L(zNext, λ_k; μ_k)`. -/
theorem sub_transpose_mulVec_augLagOuterUpdate_lam {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (muDelta : ℝ) (st : AugLagIterate n q) (zNext : Fin q → ℝ) :
    S *ᵥ zNext - Pᵀ *ᵥ (augLagOuterUpdate P xInit muDelta st zNext).lam =
      augLagrangianGrad S P xInit zNext st.lam st.mu := by
  rw [augLagOuterUpdate_lam, ← augLagrangianGrad_eq_mulVec_sub_transpose]

/-- Inexact inner-solve KKT stationarity transfer: any approximate subproblem solution `zNext`
satisfying `‖∇_z L(zNext, λ_k; μ_k)‖₂ ≤ δ` immediately satisfies the KKT stationarity bound
`‖S zNext - Pᵀ λ_{k+1}‖₂ ≤ δ` after the multiplier update. -/
theorem norm_stationarity_augLagOuterUpdate_le {n q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    {P : Matrix (Fin n) (Fin q) ℝ} {xInit : Fin n → ℝ}
    {muDelta δ : ℝ} {st : AugLagIterate n q} {zNext : Fin q → ℝ}
    (hδ : ‖WithLp.toLp 2 (augLagrangianGrad S P xInit zNext st.lam st.mu)‖ ≤ δ) :
    ‖WithLp.toLp 2 (S *ᵥ zNext - Pᵀ *ᵥ (augLagOuterUpdate P xInit muDelta st zNext).lam)‖ ≤ δ := by
  rwa [sub_transpose_mulVec_augLagOuterUpdate_lam]

/-- One outer iteration of the stopping-tolerance augmented Lagrangian BFGS method with inner
gradient tolerance `δ`: minimizes `z ↦ augLagrangian S P xInit z st.lam st.mu` from warm-start
`bfgsQuadInit st.z` via `bfgsQuadRun` up to `(augLagHessian S P st.mu).rank` steps, then updates
`(z, lam, mu)` via `augLagOuterUpdate`. -/
noncomputable def augLagInexactBFGSStep {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ) (muDelta δ : ℝ)
    (st : AugLagIterate n q) : AugLagIterate n q :=
  let H_AL := augLagHessian S P st.mu
  let b_AL := augLagLinearVec P xInit st.lam st.mu
  let zNext := (bfgsQuadRun H_AL b_AL δ (bfgsQuadInit st.z) H_AL.rank).z
  augLagOuterUpdate P xInit muDelta st zNext

/-- Definitional unfolding of `augLagInexactBFGSStep`. -/
theorem augLagInexactBFGSStep_def {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ) (muDelta δ : ℝ)
    (st : AugLagIterate n q) :
    augLagInexactBFGSStep S P xInit muDelta δ st =
      augLagOuterUpdate P xInit muDelta st
        (bfgsQuadRun (augLagHessian S P st.mu) (augLagLinearVec P xInit st.lam st.mu) δ
          (bfgsQuadInit st.z) (augLagHessian S P st.mu).rank).z := rfl

/-- Outer-loop iterate sequence with inner gradient tolerance `δ > 0`, iterating
`augLagInexactBFGSStep` from initial state `st₀`. -/
noncomputable def augLagInexactBFGSSeq {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ) (muDelta δ : ℝ)
    (st₀ : AugLagIterate n q) : ℕ → AugLagIterate n q
  | 0 => st₀
  | k + 1 =>
    augLagInexactBFGSStep S P xInit muDelta δ (augLagInexactBFGSSeq S P xInit muDelta δ st₀ k)

@[simp, grind =]
theorem augLagInexactBFGSSeq_zero {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ) (muDelta δ : ℝ)
    (st₀ : AugLagIterate n q) :
    augLagInexactBFGSSeq S P xInit muDelta δ st₀ 0 = st₀ := rfl

/-- One-step recurrence of `augLagInexactBFGSSeq`. -/
theorem augLagInexactBFGSSeq_succ {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ) (muDelta δ : ℝ)
    (st₀ : AugLagIterate n q) (k : ℕ) :
    augLagInexactBFGSSeq S P xInit muDelta δ st₀ (k + 1) =
      augLagInexactBFGSStep S P xInit muDelta δ
        (augLagInexactBFGSSeq S P xInit muDelta δ st₀ k) := rfl

/-- Closed-form penalty schedule `μ_k = μ_0 + k * μ_Δ` of `augLagInexactBFGSSeq`. -/
@[simp, grind =]
theorem augLagInexactBFGSSeq_mu {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ) (muDelta δ : ℝ)
    (st₀ : AugLagIterate n q) (k : ℕ) :
    (augLagInexactBFGSSeq S P xInit muDelta δ st₀ k).mu = st₀.mu + (k : ℝ) * muDelta := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [augLagInexactBFGSSeq_succ, augLagInexactBFGSStep_def, augLagOuterUpdate_mu, ih]
    push_cast
    ring

/-- At every outer step `k`, `augLagInexactBFGSSeq` with tolerance `0 < δ` produces an inner
primal iterate satisfying `‖∇_z L(z_{k+1}, λ_k; μ_k)‖₂ ≤ δ`. -/
theorem norm_grad_augLagInexactBFGSSeq_le {n q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    {P : Matrix (Fin n) (Fin q) ℝ} {xInit : Fin n → ℝ} {muDelta δ : ℝ}
    {st₀ : AugLagIterate n q}
    (hS : S.PosSemidef) (hker : LinearMap.ker S.mulVecLin ≤ LinearMap.ker P.mulVecLin)
    (hmu₀ : 0 < st₀.mu) (hmuD : 0 < muDelta) (hδ : 0 < δ) (k : ℕ) :
    let st := augLagInexactBFGSSeq S P xInit muDelta δ st₀
    ‖WithLp.toLp 2 (augLagrangianGrad S P xInit (st (k + 1)).z (st k).lam (st k).mu)‖ ≤ δ := by
  intro st
  have hmuk : 0 ≤ (st k).mu := by
    change 0 ≤ (augLagInexactBFGSSeq S P xInit muDelta δ st₀ k).mu
    rw [augLagInexactBFGSSeq_mu]
    positivity
  have hH_psd := posSemidef_augLagHessian hS P hmuk
  have hb_mem := augLagLinearVec_mem_range_augLagHessian hS hker hmuk xInit (st k).lam
  have hlt := norm_quadGrad_bfgsQuadRun_rank_lt hH_psd hb_mem (posDef_bfgsQuadInit_H (st k).z) hδ
  have hz : (st (k + 1)).z =
      (bfgsQuadRun (augLagHessian S P (st k).mu) (augLagLinearVec P xInit (st k).lam (st k).mu) δ
        (bfgsQuadInit (st k).z) (augLagHessian S P (st k).mu).rank).z := by
    dsimp only [st]
    rw [augLagInexactBFGSSeq_succ, augLagInexactBFGSStep_def, augLagOuterUpdate_z]
  rw [hz, augLagrangianGrad_eq_quadGrad]
  exact hlt.le

/-- At every outer step `k`, `augLagInexactBFGSSeq` with tolerance `0 < δ` satisfies the dual KKT
stationarity bound `‖S z_{k+1} - Pᵀ λ_{k+1}‖₂ ≤ δ`. -/
theorem norm_stationarity_augLagInexactBFGSSeq_le {n q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    {P : Matrix (Fin n) (Fin q) ℝ} {xInit : Fin n → ℝ} {muDelta δ : ℝ}
    {st₀ : AugLagIterate n q}
    (hS : S.PosSemidef) (hker : LinearMap.ker S.mulVecLin ≤ LinearMap.ker P.mulVecLin)
    (hmu₀ : 0 < st₀.mu) (hmuD : 0 < muDelta) (hδ : 0 < δ) (k : ℕ) :
    let st := augLagInexactBFGSSeq S P xInit muDelta δ st₀
    ‖WithLp.toLp 2 (S *ᵥ (st (k + 1)).z - Pᵀ *ᵥ (st (k + 1)).lam)‖ ≤ δ := by
  intro st
  have hg := norm_grad_augLagInexactBFGSSeq_le (xInit := xInit) hS hker hmu₀ hmuD hδ k
  dsimp only at hg
  have hst : st (k + 1) = augLagOuterUpdate P xInit muDelta (st k) (st (k + 1)).z := by
    dsimp only [st]
    rw [augLagInexactBFGSSeq_succ, augLagInexactBFGSStep_def]
    rfl
  rw [hst]
  exact norm_stationarity_augLagOuterUpdate_le hg

end InexactOuterLoop

end Papers.arxiv_2402_13090
