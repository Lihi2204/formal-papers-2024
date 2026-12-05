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

public import Papers.arxiv_2401_12138.GPOpInfOptimization

import PaperLib.Analysis.Matrix.RayleighBound

/-!
# Adaptive Spectral Regularization and Conservative Skew-Symmetrization

Formalization of the adaptive spectral regularization parameter `\eqref{eq:epsilon}` and the
unregularized *GP-OpInf* skew-symmetrization post-processing `\eqref{eq:case1-op-r1}`–
`\eqref{eq:case1-op5}` in Section 3.2 (`\label{ss:GPOPINF_conservative}`, lines 599–655) of
Yuwei Geng, Jasdeep Singh, Lili Ju, Boris Kramer, and Zhu Wang, *Gradient Preserving Operator
Inference: Data-Driven Reduced-Order Models for Equations with Gradient Structure*
(`arXiv:2401.12138`, `manuscript_R1.tex`). Concrete `Fin 2`
witnesses and errata counterexamples live in
`Papers.«arxiv-2401.12138».ConservativeOptWitnesses`.

## Main declarations

- **Adaptive regularization parameter `\eqref{eq:epsilon}` (`EpsilonReg`)**:
  `Papers.«arxiv-2401.12138».epsilonReg`, `Papers.«arxiv-2401.12138».epsilonReg_def`,
  `Papers.«arxiv-2401.12138».epsilonReg_nonneg`,
  `Papers.«arxiv-2401.12138».posDef_add_epsilonReg_of_posSemidef`,
  `Papers.«arxiv-2401.12138».posDef_add_epsilonReg_of_one_lt_alpha`,
  `Papers.«arxiv-2401.12138».not_posDef_add_epsilonReg_of_neg_eigenvalue`.
- **Unregularized `GP-OpInf` skew-symmetrization (`SkewSymmetrization`)**:
  `Papers.«arxiv-2401.12138».skewPart`, `Papers.«arxiv-2401.12138».skewPart_def`,
  `Papers.«arxiv-2401.12138».skewPart_apply`, `Papers.«arxiv-2401.12138».skewPart_transpose`,
  `Papers.«arxiv-2401.12138».skewPart_eq_self_of_skewSymm`,
  `Papers.«arxiv-2401.12138».lyapunov_neg_transpose_of_lyapunov`,
  `Papers.«arxiv-2401.12138».rhs_eq_zero_of_lyapunov_and_literal_neg_lyapunov`,
  `Papers.«arxiv-2401.12138».skewPart_lyapunov_sol`,
  `Papers.«arxiv-2401.12138».skewPart_isSkewSymmMinimizer`,
  `Papers.«arxiv-2401.12138».eq_skewPart_of_posDef_lyapunov`.

## Source correspondence

- `manuscript_R1.tex`, Section `\label{ss:GPOPINF_conservative}`
  (L599–655), strictly before `\end{document}`:
  - L600–607 (`\eqref{eq:epsilon}`): `Papers.«arxiv-2401.12138».epsilonReg`,
    `Papers.«arxiv-2401.12138».posDef_add_epsilonReg_of_posSemidef`,
    `Papers.«arxiv-2401.12138».posDef_add_epsilonReg_of_one_lt_alpha`,
    `Papers.«arxiv-2401.12138».not_posDef_add_epsilonReg_of_neg_eigenvalue`.
  - L631–655 (`\eqref{eq:case1-op-r1}`–`\eqref{eq:case1-op5}`):
    `Papers.«arxiv-2401.12138».skewPart`,
    `Papers.«arxiv-2401.12138».lyapunov_neg_transpose_of_lyapunov`,
    `Papers.«arxiv-2401.12138».skewPart_lyapunov_sol`,
    `Papers.«arxiv-2401.12138».skewPart_isSkewSymmMinimizer`,
    `Papers.«arxiv-2401.12138».eq_skewPart_of_posDef_lyapunov`.

## Formalization notes

- **Regularization parameter `\eqref{eq:epsilon}` (`manuscript_R1.tex`, L600–607)**:
  To prevent non-positive eigenvalues of a numerical approximation `M` of
  `\mathbf{F}_r \mathbf{F}_r^\intercal` that may carry small negative eigenvalues (`L569`),
  `\eqref{eq:epsilon}` defines `\varepsilon = \max(c_0, \alpha |\lambda_{\min}(M)|)` when
  `\lambda_{\min}(M) \le c_0` with merely `\alpha > 0`. Whenever `\lambda_{\min}(M) < 0`,
  `0 < \alpha \le 1`, and `0 \le c_0 \le \alpha |\lambda_{\min}(M)|`, we have
  `\lambda_{\min}(M) + \varepsilon \le 0`, so `M + \varepsilon \mathbf{I}` is not positive
  definite (`Papers.«arxiv-2401.12138».not_posDef_add_epsilonReg_of_neg_eigenvalue`). Positive
  definiteness holds unconditionally when `M` is positive semidefinite with `c_0 > 0`
  (`Papers.«arxiv-2401.12138».posDef_add_epsilonReg_of_posSemidef`), or for arbitrary Hermitian
  `M` when `c_0 > 0` and `\alpha > 1`
  (`Papers.«arxiv-2401.12138».posDef_add_epsilonReg_of_one_lt_alpha`).
- **Dropped transpose in `\eqref{eq:case1-op-r2}` (`manuscript_R1.tex`, L644–645)**:
  Transposing and negating `\eqref{eq:case1-op-r1}` gives
  `-(\mathbf{F}_r \mathbf{F}_r^\intercal)\widehat{\mathbf{D}}_r^\intercal -
  \widehat{\mathbf{D}}_r^\intercal (\mathbf{F}_r \mathbf{F}_r^\intercal) =
  \dot{\mathbf{Y}}_r \mathbf{F}_r^\intercal - \mathbf{F}_r \dot{\mathbf{Y}}_r^\intercal`
  (`Papers.«arxiv-2401.12138».lyapunov_neg_transpose_of_lyapunov`), whereas
  `\eqref{eq:case1-op-r2}` omits the transpose on `\widehat{\mathbf{D}}_r`. Combining literal
  `\eqref{eq:case1-op-r2}` with `\eqref{eq:case1-op-r1}` would force
  `\dot{\mathbf{Y}}_r \mathbf{F}_r^\intercal - \mathbf{F}_r \dot{\mathbf{Y}}_r^\intercal =
  \mathbf{0}` (`Papers.«arxiv-2401.12138».rhs_eq_zero_of_lyapunov_and_literal_neg_lyapunov`).
-/

public section

noncomputable section

open Matrix
open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2401_12138

/-! ### 1. Adaptive Spectral Regularization Shift `epsilonReg` -/

section EpsilonReg

/-- Adaptive spectral regularization shift: if `λ_min(M) ≤ c₀` then `max c₀ (α * |λ_min(M)|)`
else `0`. -/
def epsilonReg {r : Type*} [Fintype r] [DecidableEq r] [Nonempty r]
    (M : Matrix r r ℝ) (hM : M.IsHermitian) (alpha c0 : ℝ) : ℝ :=
  let lamMin := hM.eigenvalues₀ ⟨Fintype.card r - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  if lamMin ≤ c0 then max c0 (alpha * |lamMin|) else 0

/-- Definitional expansion of `Papers.«arxiv-2401.12138».epsilonReg`. -/
theorem epsilonReg_def {r : Type*} [Fintype r] [DecidableEq r] [Nonempty r]
    (M : Matrix r r ℝ) (hM : M.IsHermitian) (alpha c0 : ℝ) :
    epsilonReg M hM alpha c0 =
      let lamMin := hM.eigenvalues₀ ⟨Fintype.card r - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      if lamMin ≤ c0 then max c0 (alpha * |lamMin|) else 0 := by rfl

/-- Nonnegativity of `epsilonReg M hM alpha c0` whenever `0 ≤ c0`. -/
theorem epsilonReg_nonneg {r : Type*} [Fintype r] [DecidableEq r] [Nonempty r]
    (M : Matrix r r ℝ) (hM : M.IsHermitian) (alpha : ℝ) {c0 : ℝ} (hc0 : 0 ≤ c0) :
    0 ≤ epsilonReg M hM alpha c0 := by
  rw [epsilonReg_def]; dsimp only
  split_ifs
  · exact le_trans hc0 (le_max_left _ _)
  · exact le_rfl

private lemma isHermitian_add_smul_one {r : Type*} [DecidableEq r] {M : Matrix r r ℝ}
    (hM : M.IsHermitian) (eps : ℝ) :
    (M + eps • (1 : Matrix r r ℝ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hM.eq, star_trivial]

private lemma posDef_of_eigenvalues₀_last_add_pos {r : Type*} [Fintype r] [DecidableEq r]
    [Nonempty r] {M : Matrix r r ℝ} (hM : M.IsHermitian) {eps : ℝ}
    (hpos : 0 < hM.eigenvalues₀ ⟨Fintype.card r - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ +
      eps) :
    (M + eps • (1 : Matrix r r ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_add_smul_one hM eps) fun v hv ↦ ?_
  let x : EuclideanSpace ℝ r := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun h0 ↦ hv (by simpa [x] using congrArg WithLp.ofLp h0)
  have hx_sq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
  have hnorm_eq : ‖x‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [x, dotProduct, sq]
  have hray := hM.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin x
  have hinner : ⟪x, M.toEuclideanLin x⟫_ℝ = v ⬝ᵥ M *ᵥ v := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [x, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [hinner, hnorm_eq] at hray
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, star_trivial]
  have hvv_pos : 0 < v ⬝ᵥ v := hnorm_eq ▸ hx_sq
  nlinarith

/-- For positive-semidefinite `M` (e.g., exact `F_r * F_rᵀ`) and `0 < c0`,
`(M + epsilonReg M hM alpha c0 • 1).PosDef`. -/
theorem posDef_add_epsilonReg_of_posSemidef {r : Type*} [Fintype r] [DecidableEq r] [Nonempty r]
    {M : Matrix r r ℝ} (hM : M.PosSemidef) {alpha c0 : ℝ} (hc0 : 0 < c0) :
    (M + epsilonReg M hM.isHermitian alpha c0 • (1 : Matrix r r ℝ)).PosDef := by
  set idx : Fin (Fintype.card r) :=
    ⟨Fintype.card r - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set lamMin := hM.isHermitian.eigenvalues₀ idx
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card r))
  have hlam_nn : 0 ≤ lamMin := by
    have hnn := hM.eigenvalues_nonneg (e idx)
    dsimp only [Matrix.IsHermitian.eigenvalues] at hnn
    rwa [Equiv.symm_apply_apply] at hnn
  refine posDef_of_eigenvalues₀_last_add_pos hM.isHermitian ?_
  rw [epsilonReg_def]; dsimp only
  split_ifs with hle
  · have hc_le : c0 ≤ max c0 (alpha * |lamMin|) := le_max_left _ _; linarith
  · rw [not_le] at hle; linarith

/-- Spectral regularization threshold for general Hermitian `M` (which may carry negative
eigenvalues): whenever `0 < c0` and `1 < alpha`, `(M + epsilonReg M hM alpha c0 • 1).PosDef`. -/
theorem posDef_add_epsilonReg_of_one_lt_alpha {r : Type*} [Fintype r] [DecidableEq r] [Nonempty r]
    {M : Matrix r r ℝ} (hM : M.IsHermitian) {alpha c0 : ℝ} (hc0 : 0 < c0) (halpha : 1 < alpha) :
    (M + epsilonReg M hM alpha c0 • (1 : Matrix r r ℝ)).PosDef := by
  set lamMin :=
    hM.eigenvalues₀ ⟨Fintype.card r - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  refine posDef_of_eigenvalues₀_last_add_pos hM ?_
  rw [epsilonReg_def]; dsimp only
  split_ifs with hle
  · by_cases hneg : lamMin < 0
    · have habs : |lamMin| = -lamMin := abs_of_neg hneg
      have hgt : -lamMin < alpha * |lamMin| := by rw [habs]; nlinarith
      exact lt_of_lt_of_le (by linarith) (add_le_add_right (le_max_right _ _) lamMin)
    · rw [not_lt] at hneg
      have hc_le : c0 ≤ max c0 (alpha * |lamMin|) := le_max_left _ _; linarith
  · rw [not_le] at hle; linarith

/-- Sharp obstruction when `M` has a negative eigenvalue: whenever `lamMin < 0`, `alpha ≤ 1`,
and `0 ≤ c0 ≤ alpha * |lamMin|` (in particular at `alpha = 1`),
`lamMin + epsilonReg M hM alpha c0 ≤ 0`, so `M + epsilonReg M hM alpha c0 • 1` is NOT `PosDef`. -/
theorem not_posDef_add_epsilonReg_of_neg_eigenvalue {r : Type*} [Fintype r] [DecidableEq r]
    [Nonempty r] {M : Matrix r r ℝ} (hM : M.IsHermitian) {alpha c0 : ℝ}
    (hlam : hM.eigenvalues₀
      ⟨Fintype.card r - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0)
    (halpha_le : alpha ≤ 1) (hc0_nn : 0 ≤ c0)
    (hc0_le : c0 ≤ alpha * |hM.eigenvalues₀
      ⟨Fintype.card r - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩|) :
    ¬ (M + epsilonReg M hM alpha c0 • (1 : Matrix r r ℝ)).PosDef := by
  set idx : Fin (Fintype.card r) :=
    ⟨Fintype.card r - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set lamMin := hM.eigenvalues₀ idx
  have habs : |lamMin| = -lamMin := abs_of_neg hlam
  have heps_eq : epsilonReg M hM alpha c0 = alpha * (-lamMin) := by
    have hle : lamMin ≤ c0 := le_trans hlam.le hc0_nn
    rw [epsilonReg_def]; dsimp only
    split_ifs with h
    · rw [max_eq_right hc0_le, habs]
    · exact absurd hle h
  have hsum_le : lamMin + epsilonReg M hM alpha c0 ≤ 0 := by
    rw [heps_eq]; nlinarith
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card r))
  let v : r → ℝ := (hM.eigenvectorBasis (e idx) : r → ℝ)
  have hv_ne : v ≠ 0 := by
    intro h0
    have hnorm := hM.eigenvectorBasis.orthonormal.1 (e idx)
    have hzero : hM.eigenvectorBasis (e idx) = 0 := by ext j; exact congrFun h0 j
    rw [hzero, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hnorm_sq : v ⬝ᵥ v = 1 := by
    have h1 : ‖hM.eigenvectorBasis (e idx)‖ ^ 2 = 1 := by
      rw [hM.eigenvectorBasis.orthonormal.1 (e idx), one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at h1; simpa [v, dotProduct, sq] using h1
  have hvMv : v ⬝ᵥ M *ᵥ v = lamMin := by
    have heig := hM.eigenvalues_eq (e idx)
    rw [RCLike.re_to_real, star_trivial] at heig
    have happly : hM.eigenvalues (e idx) = lamMin := by
      dsimp only [lamMin, Matrix.IsHermitian.eigenvalues]
      rw [Equiv.symm_apply_apply]
    rw [← happly, heig]
  intro hpd
  have hpos := hpd.dotProduct_mulVec_pos hv_ne
  rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, hvMv, hnorm_sq, mul_one] at hpos
  linarith

end EpsilonReg

/-! ### 2. Unregularized GP-OpInf Skew-Symmetrization -/

section SkewSymmetrization

/-- Skew-symmetric part `skewPart A = (1/2) • (A - Aᵀ)`. -/
def skewPart {r : Type*} (A : Matrix r r ℝ) : Matrix r r ℝ := (1 / 2 : ℝ) • (A - Aᵀ)

/-- Definitional expansion of `Papers.«arxiv-2401.12138».skewPart`. -/
theorem skewPart_def {r : Type*} (A : Matrix r r ℝ) :
    skewPart A = (1 / 2 : ℝ) • (A - Aᵀ) := by rfl

@[simp, grind =] theorem skewPart_apply {r : Type*} (A : Matrix r r ℝ) (i j : r) :
    skewPart A i j = (1 / 2 : ℝ) * (A i j - A j i) := by
  rw [skewPart_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]

@[simp, grind =] theorem skewPart_transpose {r : Type*} (A : Matrix r r ℝ) :
    (skewPart A)ᵀ = -skewPart A := by
  rw [skewPart_def, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose,
    ← smul_neg, neg_sub]

/-- `skewPart` fixes skew-symmetric matrices. -/
theorem skewPart_eq_self_of_skewSymm {r : Type*} {A : Matrix r r ℝ} (hA : Aᵀ = -A) :
    skewPart A = A := by
  rw [skewPart_def, hA, sub_neg_eq_add, ← two_smul ℝ A, smul_smul]; norm_num

section SkewAveraging

variable {r s : Type*} [Fintype r] [Fintype s]

/-- **Transposed-negated Lyapunov identity**: transposing and negating
`(F_r F_rᵀ) Dhat + Dhat (F_r F_rᵀ) = Ẏ_r F_rᵀ - F_r Ẏ_rᵀ` yields
`-(F_r F_rᵀ) Dhatᵀ - Dhatᵀ (F_r F_rᵀ) = Ẏ_r F_rᵀ - F_r Ẏ_rᵀ`. -/
theorem lyapunov_neg_transpose_of_lyapunov {Ydotr Fr : Matrix r s ℝ} {Dhat : Matrix r r ℝ}
    (hlyap : (Fr * Frᵀ) * Dhat + Dhat * (Fr * Frᵀ) = Ydotr * Frᵀ - Fr * Ydotrᵀ) :
    -(Fr * Frᵀ) * Dhatᵀ - Dhatᵀ * (Fr * Frᵀ) = Ydotr * Frᵀ - Fr * Ydotrᵀ := by
  have ht := congrArg Matrix.transpose hlyap
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose] at ht
  have hneg := congrArg Neg.neg ht
  simp only [neg_add, neg_sub] at hneg
  rw [← hneg]
  simp only [Matrix.neg_mul]
  abel

/-- **Collapse when dropping the transpose on `Dhat`**: combining the Lyapunov equation
`(F_r F_rᵀ) Dhat + Dhat (F_r F_rᵀ) = C` with its untransposed negation
`-(F_r F_rᵀ) Dhat - Dhat (F_r F_rᵀ) = C` forces `Ẏ_r F_rᵀ - F_r Ẏ_rᵀ = 0`. -/
theorem rhs_eq_zero_of_lyapunov_and_literal_neg_lyapunov {Ydotr Fr : Matrix r s ℝ}
    {Dhat : Matrix r r ℝ}
    (h1 : (Fr * Frᵀ) * Dhat + Dhat * (Fr * Frᵀ) = Ydotr * Frᵀ - Fr * Ydotrᵀ)
    (h2 : -(Fr * Frᵀ) * Dhat - Dhat * (Fr * Frᵀ) = Ydotr * Frᵀ - Fr * Ydotrᵀ) :
    Ydotr * Frᵀ - Fr * Ydotrᵀ = 0 := by
  have hsum := congrArg₂ (· + ·) h1 h2
  have hzero : ((Fr * Frᵀ) * Dhat + Dhat * (Fr * Frᵀ)) +
      (-(Fr * Frᵀ) * Dhat - Dhat * (Fr * Frᵀ)) = 0 := by rw [Matrix.neg_mul]; abel
  rw [hzero, ← two_smul ℝ _] at hsum
  exact (smul_eq_zero.mp hsum.symm).resolve_left two_ne_zero

/-- **Unconditional skew-symmetrization**: for any solution `Dhat` of
`(Fr * Frᵀ) * Dhat + Dhat * (Fr * Frᵀ) = Ydotr * Frᵀ - Fr * Ydotrᵀ` (without requiring uniqueness),
`skewPart Dhat` solves the same Lyapunov equation. -/
theorem skewPart_lyapunov_sol {Ydotr Fr : Matrix r s ℝ} {Dhat : Matrix r r ℝ}
    (hlyap : (Fr * Frᵀ) * Dhat + Dhat * (Fr * Frᵀ) = Ydotr * Frᵀ - Fr * Ydotrᵀ) :
    (Fr * Frᵀ) * skewPart Dhat + skewPart Dhat * (Fr * Frᵀ) = Ydotr * Frᵀ - Fr * Ydotrᵀ := by
  have hneg := lyapunov_neg_transpose_of_lyapunov hlyap
  have hdiff : (Fr * Frᵀ) * (Dhat - Dhatᵀ) + (Dhat - Dhatᵀ) * (Fr * Frᵀ) =
      (2 : ℝ) • (Ydotr * Frᵀ - Fr * Ydotrᵀ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, two_smul]
    calc (Fr * Frᵀ * Dhat - Fr * Frᵀ * Dhatᵀ) + (Dhat * (Fr * Frᵀ) - Dhatᵀ * (Fr * Frᵀ))
        = (Fr * Frᵀ * Dhat + Dhat * (Fr * Frᵀ)) +
            (-(Fr * Frᵀ) * Dhatᵀ - Dhatᵀ * (Fr * Frᵀ)) := by rw [Matrix.neg_mul]; abel
      _ = (Ydotr * Frᵀ - Fr * Ydotrᵀ) + (Ydotr * Frᵀ - Fr * Ydotrᵀ) := by rw [hlyap, hneg]
  rw [skewPart_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hdiff, smul_smul]; norm_num

/-- **Global optimality of skew-symmetrization**: for any solution `Dhat` of
`(Fr * Frᵀ) * Dhat + Dhat * (Fr * Frᵀ) = Ydotr * Frᵀ - Fr * Ydotrᵀ`, `skewPart Dhat` is a
skew-symmetric global minimizer of `frobFitObj`. -/
theorem skewPart_isSkewSymmMinimizer {Ydotr Fr : Matrix r s ℝ} {Dhat : Matrix r r ℝ}
    (hlyap : (Fr * Frᵀ) * Dhat + Dhat * (Fr * Frᵀ) = Ydotr * Frᵀ - Fr * Ydotrᵀ) :
    IsSkewSymmMinimizer Ydotr Fr (skewPart Dhat) :=
  (isSkewSymmMinimizer_iff_lyapunov Ydotr Fr (skewPart Dhat)).mpr
    ⟨skewPart_transpose Dhat, skewPart_lyapunov_sol hlyap⟩

/-- **Uniqueness and automatic skew-symmetry when `(Fr * Frᵀ).PosDef`**: any solution `Dhat` of
the Lyapunov equation equals `Matrix.lyapunovSolve (Fr * Frᵀ) (Ydotr * Frᵀ - Fr * Ydotrᵀ)`, is
skew-symmetric, and satisfies `Dhat = skewPart Dhat`. -/
theorem eq_skewPart_of_posDef_lyapunov {Ydotr Fr : Matrix r s ℝ}
    (hgram : (Fr * Frᵀ).PosDef) {Dhat : Matrix r r ℝ}
    (hlyap : (Fr * Frᵀ) * Dhat + Dhat * (Fr * Frᵀ) = Ydotr * Frᵀ - Fr * Ydotrᵀ) :
    Dhat = Matrix.lyapunovSolve (Fr * Frᵀ) (Ydotr * Frᵀ - Fr * Ydotrᵀ) ∧
      Dhatᵀ = -Dhat ∧ Dhat = skewPart Dhat := by
  classical
  have hC : (Ydotr * Frᵀ - Fr * Ydotrᵀ)ᵀ = -(Ydotr * Frᵀ - Fr * Ydotrᵀ) := by
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]; abel
  have huniq : Dhat = Matrix.lyapunovSolve (Fr * Frᵀ) (Ydotr * Frᵀ - Fr * Ydotrᵀ) :=
    (hgram.lyapunovSolve_eq_of_eq hlyap).symm
  have hskew : Dhatᵀ = -Dhat := by rw [huniq]; exact hgram.transpose_lyapunovSolve_eq_neg_of_skew hC
  exact ⟨huniq, hskew, (skewPart_eq_self_of_skewSymm hskew).symm⟩

end SkewAveraging

end SkewSymmetrization

end Papers.arxiv_2401_12138
