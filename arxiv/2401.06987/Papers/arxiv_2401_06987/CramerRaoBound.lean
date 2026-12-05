module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Loutchko, Yuki Sughiyama, Tetsuya
   J. Kobayashi, "Cramer-Rao bound and absolute sensitivity in chemical reaction networks",
   arXiv:2401.06987 (v1), https://arxiv.org/abs/2401.06987v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06987.QuasiThermostatic
public import Mathlib.Algebra.Order.Star.Real

/-!
# Generalized Cramer-Rao Bound and Tightened Characterization of Absolute Sensitivities

This module formalizes Sections 4.3 and 4.4 and Supplementary Section S1 (together with the
corresponding preview statements in Section 1) of Loutchko, Sughiyama, and Kobayashi,
*Cramer-Rao bound and absolute sensitivity in chemical reaction networks* (`arXiv:2401.06987v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_06987.cramerRao_cauchy_schwarz`,
  `Papers.arxiv_2401_06987.cramerRao_quadratic_mul_ineq`,
  `Papers.arxiv_2401_06987.cramerRao_bound`,
  `Papers.arxiv_2401_06987.cramerRao_bound_absSensitivityMatrix`,
  `Papers.arxiv_2401_06987.cramerRao_bound_id`: the multivariate Cramer-Rao bound
  $\mathrm{Cov}(V) \ge V^T U g_\eta U^T V = V^T \mathrm{diag}(1/x) A V$ and its specialization
  $\mathrm{Cov}(I_n) \ge \mathrm{diag}(1/x) A$.
* `Papers.arxiv_2401_06987.quasiThermostaticAbsSensitivity_eq_mul_invXNormSq_projTangent`,
  `Papers.arxiv_2401_06987.quasiThermostaticAbsSensitivityMatrix_eq_diagX_mul_optimalCovId`,
  `Papers.arxiv_2401_06987.quasiThermostaticAbsCrossSensitivity_eq_mul_invXInner_projTangent`:
  linear-algebraic characterization $\alpha_i = x_i \|\pi(e_i)\|_{1/x}^2$,
  $A = \mathrm{diag}(x)\mathrm{Cov}(I_n)$, and
  $\alpha_{i \to j} = x_j \langle \pi(e_j), \pi(e_i) \rangle_{1/x}$.
* `Papers.arxiv_2401_06987.absCrossSensitivity_eq_weightedInner_inv_single`,
  `Papers.arxiv_2401_06987.absCrossSensitivity_eq_weightedInner_proj_inv_single`,
  `Papers.arxiv_2401_06987.quasiThermostaticAbsSensitivity_mem_Icc`,
  `Papers.arxiv_2401_06987.quasiThermostaticAbsCrossSensitivity_detailed_balance`: general
  Riemannian metric characterization $\alpha_{i \to j} = \langle g^{-1} e_j, \pi(e_i) \rangle_g =
  \langle \pi(g^{-1} e_j), \pi(e_i) \rangle_g$, the interval bound $\alpha_i \in [0, 1]$, and the
  detailed-balance symmetry $x_i \alpha_{i \to j} = x_j \alpha_{j \to i}$.

## Source correspondence

* Section 4.3 & Supplementary Section S1, The Cramer-Rao bound for quasi-thermostatic CRN
  (`\label{sec:CRB_derivation}`, lines 234–240, 540–594, and 939–959):
  `col_mem_imS_iff_invXInner_tangentSubspace_eq_zero`,
  `col_mem_imS_iff_transpose_mul_diagInvX_mul_diagX_mul_eq_zero`,
  `col_mem_imS_iff_transpose_mul_eq_zero`,
  `transpose_sub_mul_diagInvX_mul_diagX_mul_eq`, `cramerRao_cauchy_schwarz`,
  `cramerRao_quadratic_mul_ineq`, `cramerRao_quadratic_le`,
  `cramerRao_bound_of_transpose_mul_eq_zero`, `cramerRao_bound`,
  `diagInvX_mul_quasiThermostaticAbsSensitivityMatrix`, `cramerRao_bound_absSensitivityMatrix`,
  `cramerRao_bound_id`.
* Section 4.4, Tightening the bound and linear-algebraic characterization
  (`\label{sec:tightening}`, Lemma 1 `\label{lem:abs_sens2}`, Theorem 3
  `\label{thm:matrix_abs_sens}`, Remark 4 `\label{rmk:geom2}`, Corollary 1,
  Remark 5, and Summary Lemma/Theorem* lines 241–271 and 595–711):
  `projTangent_mem_tangentSubspace`, `sub_projTangent_mem_imS`, `projTangent_idem`,
  `projTangent_eq_self_of_mem_tangentSubspace`, `projTangent_eq_zero_of_mem_imS`,
  `invXInner_sub_projTangent_eq_zero`, `invXInner_projTangent_left`,
  `invXInner_projTangent_right`, `invXInner_projTangent_symm`, `eq_projTangent_iff`,
  `eq_projTangent_iff_sub_mem_imS`, `invXNormSq_sub_eq_add`, `invXNormSq_projTangent_le`,
  `invXNormSq_sub_eq_invXNormSq_projTangent_iff`,
  `quasiThermostaticAbsSensitivity_le_mul_invXNormSq_projTangent`,
  `quasiThermostaticAbsSensitivity_eq_mul_invXNormSq_projTangent`,
  `eq_zero_of_posSemidef_of_diag_eq_zero`,
  `optimalCovId_sub_diagInvX_mul_absSensitivityMatrix_eq_zero`,
  `quasiThermostaticAbsSensitivityMatrix_eq_diagX_mul_optimalCovId`,
  `quasiThermostaticAbsCrossSensitivity_eq_mul_invXInner_projTangent`,
  `quasiThermostaticSensitivityMatrix_mulVec_transpose_single_eq_projTangent`,
  `quasiThermostaticAbsCrossSensitivity_eq_projTangent_apply`,
  `projTangent_single_apply_eq_mul_invXInner`,
  `invXInner_single_projTangent_eq_invXInner_projTangent`,
  `absCrossSensitivity_eq_weightedInner_inv_single`,
  `absCrossSensitivity_eq_weightedInner_proj_inv_single`,
  `quasiThermostaticAbsSensitivity_nonneg`, `quasiThermostaticAbsSensitivity_le_one`,
  `quasiThermostaticAbsSensitivity_mem_Icc`,
  `quasiThermostaticAbsCrossSensitivity_detailed_balance`.
-/

@[expose] public section

namespace Papers.arxiv_2401_06987

open Matrix BigOperators

/-! ### Section 4.3 & Supplementary Section S1: The Cramer-Rao Bound for Quasi-Thermostatic CRN -/

/-- For $x \in X$, a vector $v \in \mathbb{R}^n$ lies in $\mathrm{Im}[S]$ if and only if it is
orthogonal to the tangent subspace $T_x \mathcal{V}^{ss} = \mathrm{diag}(x)\mathrm{Ker}[S^T]$ with
respect to the $\langle \cdot, \cdot \rangle_{1/x}$ inner product. -/
theorem mem_imS_iff_forall_tangentSubspace_invXInner_eq_zero {n r : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} (hx : x ∈ concentrationSpace n)
    (v : Fin n → ℝ) :
    v ∈ imS S ↔ ∀ w ∈ tangentSubspace S x, invXInner x v w = 0 := by
  have hxne : ∀ i, x i ≠ 0 := fun i ↦ (hx i).ne'
  rw [mem_imS_iff_forall_kerST_stdInner_eq_zero]
  constructor
  · rintro hv _ ⟨u, hu, rfl⟩
    change invXInner x v ((diagX x).mulVec u) = 0
    rw [invXInner_diagX_right hxne, stdInner_comm]
    exact hv u hu
  · intro h u hu
    have h0 := h ((diagX x).mulVec u) ⟨u, hu, rfl⟩
    rwa [invXInner_diagX_right hxne, stdInner_comm] at h0

/-- For $x \in X$, the columns of $\overline{V}$ lie in $\mathrm{Im}[S]$ if and only if every column
of $\overline{V}$ is $\langle \cdot, \cdot \rangle_{1/x}$-orthogonal to
$\mathrm{diag}(x)\mathrm{Ker}[S^T]$. -/
theorem col_mem_imS_iff_invXInner_tangentSubspace_eq_zero {n r : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} (hx : x ∈ concentrationSpace n)
    (Vbar : Matrix (Fin n) (Fin n) ℝ) :
    (∀ i, Vbar.col i ∈ imS S) ↔
      (∀ i, ∀ w ∈ tangentSubspace S x, invXInner x (Vbar.col i) w = 0) :=
  forall_congr' (fun i ↦ mem_imS_iff_forall_tangentSubspace_invXInner_eq_zero hx (Vbar.col i))

/-- For a conservation basis matrix $U$ of $\mathrm{Ker}[S^T]$, the columns of $\overline{V}$ lie in
$\mathrm{Im}[S]$ if and only if $\overline{V}^T U = 0$. -/
theorem col_mem_imS_iff_transpose_mul_eq_zero {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hU : IsConservationBasisMatrix S U) (Vbar : Matrix (Fin n) (Fin n) ℝ) :
    (∀ i, Vbar.col i ∈ imS S) ↔ Vbarᵀ * U = 0 := by
  simp only [← ker_transpose_eq_imS hU, LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro h; ext i k
    have hi := congr_fun (h i) k
    simpa [mulVec, dotProduct, Matrix.mul_apply, mul_comm] using hi
  · intro h i; ext k
    have hik : (Vbarᵀ * U) i k = 0 := by rw [h]; rfl
    simpa [mulVec, dotProduct, Matrix.mul_apply, mul_comm] using hik

/-- For $x \in X$ and a conservation basis matrix $U$ of $\mathrm{Ker}[S^T]$, the columns of
$\overline{V}$ lie in $\mathrm{Im}[S]$ if and only if
$\overline{V}^T \mathrm{diag}(1/x) \mathrm{diag}(x) U = 0$. -/
theorem col_mem_imS_iff_transpose_mul_diagInvX_mul_diagX_mul_eq_zero {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {U : Matrix (Fin n) (Fin q) ℝ} {x : Fin n → ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U)
    (Vbar : Matrix (Fin n) (Fin n) ℝ) :
    (∀ i, Vbar.col i ∈ imS S) ↔ Vbarᵀ * diagInvX x * diagX x * U = 0 := by
  rw [Matrix.mul_assoc (Vbarᵀ), diagInvX_mul_diagX (fun i ↦ (hx i).ne'), Matrix.mul_one]
  exact col_mem_imS_iff_transpose_mul_eq_zero hU Vbar

/-- Matrix orthogonality identity from Supplementary Section S1: when $\overline{V}^T U = 0$ and
$x \in X$, $(V - \overline{V})^T \mathrm{diag}(1/x) \mathrm{diag}(x) U = V^T U$. -/
theorem transpose_sub_mul_diagInvX_mul_diagX_mul_eq {n q : ℕ}
    {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ} {V Vbar : Matrix (Fin n) (Fin n) ℝ}
    (hx : x ∈ concentrationSpace n) (hVbar : Vbarᵀ * U = 0) :
    (V - Vbar)ᵀ * diagInvX x * diagX x * U = Vᵀ * U := by
  rw [Matrix.mul_assoc ((V - Vbar)ᵀ), diagInvX_mul_diagX (fun i ↦ (hx i).ne'),
    Matrix.mul_one, transpose_sub, Matrix.sub_mul, hVbar, sub_zero]

private theorem invXNormSq_sub_mulVec_eq_stdInner_covMatrix {n : ℕ}
    (x : Fin n → ℝ) (V Vbar : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    invXNormSq x ((V - Vbar).mulVec a) = stdInner a ((covMatrix x V Vbar).mulVec a) := by
  rw [invXNormSq_def, invXInner_eq_weightedInner_diagInvX, weightedInner_def,
    ← stdInner_def, stdInner_comm, stdInner_mulVec, stdInner_comm,
    mulVec_mulVec, mulVec_mulVec, ← covMatrix_def]

private theorem invXNormSq_diagX_mul_mulVec_eq_stdInner_fisherInverseMatrix {n q : ℕ}
    {x : Fin n → ℝ} (hx : x ∈ concentrationSpace n) (U : Matrix (Fin n) (Fin q) ℝ)
    (b : Fin q → ℝ) :
    invXNormSq x ((diagX x * U).mulVec b) = stdInner b ((fisherInverseMatrix x U).mulVec b) := by
  have hxne : ∀ i, x i ≠ 0 := fun i ↦ (hx i).ne'
  rw [invXNormSq_def, ← mulVec_mulVec, invXInner_diagX_left hxne, stdInner_comm,
    stdInner_mulVec, stdInner_comm, mulVec_mulVec, mulVec_mulVec, ← fisherInverseMatrix_def]

/-- Cauchy-Schwarz inequality in Supplementary Section S1: for $x \in X$ and $\overline{V}^T U = 0$,
$[a^T V^T U b]^2 \le [a^T \mathrm{Cov}(V) a] [b^T g_\eta^{-1} b]$ for all $a \in \mathbb{R}^n$ and
$b \in \mathbb{R}^q$. -/
theorem cramerRao_cauchy_schwarz {n q : ℕ}
    {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ} {V Vbar : Matrix (Fin n) (Fin n) ℝ}
    (hx : x ∈ concentrationSpace n) (hVbar : Vbarᵀ * U = 0)
    (a : Fin n → ℝ) (b : Fin q → ℝ) :
    (stdInner a ((Vᵀ * U).mulVec b)) ^ 2 ≤
      stdInner a ((covMatrix x V Vbar).mulVec a) *
        stdInner b ((fisherInverseMatrix x U).mulVec b) := by
  have hxne : ∀ i, x i ≠ 0 := fun i ↦ (hx i).ne'
  have hinner :
      invXInner x ((V - Vbar).mulVec a) ((diagX x * U).mulVec b) =
        stdInner a ((Vᵀ * U).mulVec b) := by
    rw [← mulVec_mulVec, invXInner_diagX_right hxne, stdInner_comm,
      stdInner_mulVec, stdInner_comm, mulVec_mulVec, transpose_sub,
      Matrix.sub_mul, hVbar, sub_zero]
  rw [← hinner, ← invXNormSq_sub_mulVec_eq_stdInner_covMatrix,
    ← invXNormSq_diagX_mul_mulVec_eq_stdInner_fisherInverseMatrix hx]
  exact sq_invXInner_le_mul_invXNormSq hx _ _

/-- Specialization of the Cauchy-Schwarz inequality to $b = g_\eta U^T V a$ in Supplementary Section
S1: $[a^T V^T U g_\eta U^T V a]^2 \le [a^T \mathrm{Cov}(V) a] [a^T V^T U g_\eta U^T V a]$. -/
theorem cramerRao_quadratic_mul_ineq {n q : ℕ}
    {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ} {V Vbar : Matrix (Fin n) (Fin n) ℝ}
    (hx : x ∈ concentrationSpace n) (hker : LinearMap.ker U.mulVecLin = ⊥)
    (hVbar : Vbarᵀ * U = 0) (a : Fin n → ℝ) :
    (stdInner a ((Vᵀ * U * gEta x U * Uᵀ * V).mulVec a)) ^ 2 ≤
      stdInner a ((covMatrix x V Vbar).mulVec a) *
        stdInner a ((Vᵀ * U * gEta x U * Uᵀ * V).mulVec a) := by
  let b : Fin q → ℝ := (gEta x U * Uᵀ * V).mulVec a
  have hcs := cramerRao_cauchy_schwarz (V := V) hx hVbar a b
  have hb1 : (Vᵀ * U).mulVec b = (Vᵀ * U * gEta x U * Uᵀ * V).mulVec a := by
    simp only [b, mulVec_mulVec, Matrix.mul_assoc]
  have hb2 :
      stdInner b ((fisherInverseMatrix x U).mulVec b) =
        stdInner a ((Vᵀ * U * gEta x U * Uᵀ * V).mulVec a) := by
    have hfb : (fisherInverseMatrix x U).mulVec b = (Uᵀ * V).mulVec a := by
      calc
        (fisherInverseMatrix x U).mulVec b =
            ((fisherInverseMatrix x U * gEta x U) * (Uᵀ * V)).mulVec a := by
          simp only [b, mulVec_mulVec, Matrix.mul_assoc]
        _ = (Uᵀ * V).mulVec a := by
          rw [fisherInverseMatrix_mul_gEta hx hker, Matrix.one_mul]
    rw [hfb]
    calc
      stdInner ((gEta x U * Uᵀ * V).mulVec a) ((Uᵀ * V).mulVec a) =
          stdInner ((Uᵀ * V).mulVec a) ((gEta x U * Uᵀ * V).mulVec a) :=
        stdInner_comm _ _
      _ = stdInner a (((Uᵀ * V)ᵀ * (gEta x U * Uᵀ * V)).mulVec a) := by
        rw [stdInner_comm, stdInner_mulVec, mulVec_mulVec, stdInner_comm]
      _ = stdInner a ((Vᵀ * U * gEta x U * Uᵀ * V).mulVec a) := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rwa [hb1, hb2] at hcs

/-- Quadratic-form Cramer-Rao inequality: for $x \in X$, $\mathrm{Ker}[U] = \{0\}$, and
$\overline{V}^T U = 0$, $a^T V^T U g_\eta U^T V a \le a^T \mathrm{Cov}(V) a$ for all
$a \in \mathbb{R}^n$. -/
theorem cramerRao_quadratic_le {n q : ℕ}
    {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ} {V Vbar : Matrix (Fin n) (Fin n) ℝ}
    (hx : x ∈ concentrationSpace n) (hker : LinearMap.ker U.mulVecLin = ⊥)
    (hVbar : Vbarᵀ * U = 0) (a : Fin n → ℝ) :
    stdInner a ((Vᵀ * U * gEta x U * Uᵀ * V).mulVec a) ≤
      stdInner a ((covMatrix x V Vbar).mulVec a) := by
  let t := stdInner a ((Vᵀ * U * gEta x U * Uᵀ * V).mulVec a)
  let s := stdInner a ((covMatrix x V Vbar).mulVec a)
  have hs_nonneg : 0 ≤ s := by
    dsimp only [s]
    rw [← invXNormSq_sub_mulVec_eq_stdInner_covMatrix]
    exact invXNormSq_nonneg hx _
  have ht_nonneg : 0 ≤ t := by
    let y : Fin q → ℝ := (Uᵀ * V).mulVec a
    have ht_eq : t = stdInner y ((gEta x U).mulVec y) := by
      calc
        t = stdInner ((Uᵀ * V).mulVec a) ((gEta x U * Uᵀ * V).mulVec a) := by
          dsimp only [t]
          rw [stdInner_comm, stdInner_mulVec]
          simp only [mulVec_mulVec, transpose_mul, transpose_transpose, gEta_transpose,
            Matrix.mul_assoc]
        _ = stdInner y ((gEta x U).mulVec y) := by
          simp only [y, mulVec_mulVec, Matrix.mul_assoc]
    rw [ht_eq]
    simpa [stdInner_def] using (gEta_posSemidef hx hker).dotProduct_mulVec_nonneg y
  rcases eq_or_lt_of_le ht_nonneg with ht0 | ht_pos
  · change t ≤ s; rw [← ht0]; exact hs_nonneg
  · have hmul := cramerRao_quadratic_mul_ineq (V := V) hx hker hVbar a
    change t ^ 2 ≤ s * t at hmul
    rw [sq] at hmul
    exact le_of_mul_le_mul_right hmul ht_pos

/-- Multivariate Cramer-Rao bound (under $\mathrm{Ker}[U] = \{0\}$ and $\overline{V}^T U = 0$):
$\mathrm{Cov}(V) - V^T U g_\eta U^T V$ is positive semidefinite. -/
theorem cramerRao_bound_of_transpose_mul_eq_zero {n q : ℕ}
    {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ} {V Vbar : Matrix (Fin n) (Fin n) ℝ}
    (hx : x ∈ concentrationSpace n) (hker : LinearMap.ker U.mulVecLin = ⊥)
    (hVbar : Vbarᵀ * U = 0) :
    (covMatrix x V Vbar - Vᵀ * U * gEta x U * Uᵀ * V).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun a ↦ ?_)
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [covMatrix_def, transpose_sub, transpose_mul, transpose_transpose,
      diagInvX_transpose, gEta_transpose, Matrix.mul_assoc]
  · change 0 ≤ stdInner a (((covMatrix x V Vbar - Vᵀ * U * gEta x U * Uᵀ * V)).mulVec a)
    rw [sub_mulVec, stdInner_sub_right, sub_nonneg]
    exact cramerRao_quadratic_le hx hker hVbar a

/-- Multivariate Cramer-Rao bound for a quasi-thermostatic CRN: for $x \in X$, a conservation basis
matrix $U$ of $\mathrm{Ker}[S^T]$, and any matrices $V, \overline{V} \in \mathbb{R}^{n \times n}$
with $\mathrm{Span}[\overline{V}] \subset \mathrm{Im}[S]$, the matrix difference
$\mathrm{Cov}(V) - V^T U g_\eta U^T V$ is positive semidefinite. -/
theorem cramerRao_bound {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    {V Vbar : Matrix (Fin n) (Fin n) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U)
    (hVbar : ∀ i, Vbar.col i ∈ imS S) :
    (covMatrix x V Vbar - Vᵀ * U * gEta x U * Uᵀ * V).PosSemidef :=
  cramerRao_bound_of_transpose_mul_eq_zero hx hU.1
    ((col_mem_imS_iff_transpose_mul_eq_zero hU Vbar).mp hVbar)

/-- For $x \in X$, $\mathrm{diag}(1/x) A(x) = U g_\eta U^T$. -/
theorem diagInvX_mul_quasiThermostaticAbsSensitivityMatrix {n q : ℕ}
    {x : Fin n → ℝ} (hx : x ∈ concentrationSpace n) (U : Matrix (Fin n) (Fin q) ℝ) :
    diagInvX x * quasiThermostaticAbsSensitivityMatrix x U = U * gEta x U * Uᵀ := by
  rw [quasiThermostaticAbsSensitivityMatrix_def, ← Matrix.mul_assoc (diagInvX x),
    ← Matrix.mul_assoc (diagInvX x), ← Matrix.mul_assoc (diagInvX x) (diagX x),
    diagInvX_mul_diagX (fun i ↦ (hx i).ne'), Matrix.one_mul]

/-- The matrix $\mathrm{diag}(1/x) A(x) = U g_\eta U^T$ is symmetric for $x \in X$. -/
theorem diagInvX_mul_quasiThermostaticAbsSensitivityMatrix_transpose {n q : ℕ}
    {x : Fin n → ℝ} (hx : x ∈ concentrationSpace n) (U : Matrix (Fin n) (Fin q) ℝ) :
    (diagInvX x * quasiThermostaticAbsSensitivityMatrix x U)ᵀ =
      diagInvX x * quasiThermostaticAbsSensitivityMatrix x U := by
  rw [diagInvX_mul_quasiThermostaticAbsSensitivityMatrix hx]
  simp [Matrix.mul_assoc]

/-- Multivariate Cramer-Rao bound in terms of the matrix of absolute sensitivities $A(x)$:
$\mathrm{Cov}(V) - V^T \mathrm{diag}(1/x) A(x) V$ is positive semidefinite. -/
theorem cramerRao_bound_absSensitivityMatrix {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    {V Vbar : Matrix (Fin n) (Fin n) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U)
    (hVbar : ∀ i, Vbar.col i ∈ imS S) :
    (covMatrix x V Vbar -
      Vᵀ * diagInvX x * quasiThermostaticAbsSensitivityMatrix x U * V).PosSemidef := by
  have heq :
      Vᵀ * diagInvX x * quasiThermostaticAbsSensitivityMatrix x U * V =
        Vᵀ * U * gEta x U * Uᵀ * V := by
    calc
      Vᵀ * diagInvX x * quasiThermostaticAbsSensitivityMatrix x U * V =
          Vᵀ * (diagInvX x * quasiThermostaticAbsSensitivityMatrix x U) * V := by
        simp only [Matrix.mul_assoc]
      _ = Vᵀ * U * gEta x U * Uᵀ * V := by
        rw [diagInvX_mul_quasiThermostaticAbsSensitivityMatrix hx]
        simp only [Matrix.mul_assoc]
  rw [heq]
  exact cramerRao_bound hx hU hVbar

/-- Identity-matrix specialization of the Cramer-Rao bound: for $x \in X$, a conservation basis
matrix $U$ of $\mathrm{Ker}[S^T]$, and any $\overline{V}$ whose columns lie in $\mathrm{Im}[S]$,
$\mathrm{Cov}(I_n) - \mathrm{diag}(1/x) A(x)$ is positive semidefinite. -/
theorem cramerRao_bound_id {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    {Vbar : Matrix (Fin n) (Fin n) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U)
    (hVbar : ∀ i, Vbar.col i ∈ imS S) :
    (covMatrix x 1 Vbar - diagInvX x * quasiThermostaticAbsSensitivityMatrix x U).PosSemidef := by
  simpa using cramerRao_bound_absSensitivityMatrix (V := 1) hx hU hVbar

/-! ### Section 4.4: Tightening the Bound and Linear-Algebraic Characterization -/

/-- For a conservation basis matrix $U$ of $\mathrm{Ker}[S^T]$, the projection
$\pi(v) = A(x) v$ lies in the tangent subspace
$T_x \mathcal{V}^{ss} = \mathrm{diag}(x)\mathrm{Ker}[S^T]$. -/
theorem projTangent_mem_tangentSubspace {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hU : IsConservationBasisMatrix S U) (v : Fin n → ℝ) :
    projTangent x U v ∈ tangentSubspace S x := by
  rw [mem_tangentSubspace_iff, ← hU.2]
  refine ⟨U.mulVec ((gEta x U * Uᵀ).mulVec v), ⟨(gEta x U * Uᵀ).mulVec v, rfl⟩, ?_⟩
  simp only [projTangent_def, quasiThermostaticAbsSensitivityMatrix_def, mulVec_mulVec,
    Matrix.mul_assoc]

/-- For $x \in X$ and $\mathrm{Ker}[U] = \{0\}$, $U^T \pi(v) = U^T v$. -/
theorem transpose_mulVec_projTangent {n q : ℕ}
    {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hker : LinearMap.ker U.mulVecLin = ⊥)
    (v : Fin n → ℝ) :
    Uᵀ.mulVec (projTangent x U v) = Uᵀ.mulVec v := by
  calc
    Uᵀ.mulVec (projTangent x U v) =
        ((Uᵀ * quasiThermostaticSensitivityMatrix x U) * Uᵀ).mulVec v := by
      simp only [projTangent_def, quasiThermostaticAbsSensitivityMatrix_def,
        quasiThermostaticSensitivityMatrix_def, mulVec_mulVec, Matrix.mul_assoc]
    _ = Uᵀ.mulVec v := by
      rw [transpose_mul_quasiThermostaticSensitivityMatrix hx hker, Matrix.one_mul]

/-- For $x \in X$ and a conservation basis matrix $U$ of $\mathrm{Ker}[S^T]$, the residual
$v - \pi(v)$ lies in the stoichiometric subspace $\mathrm{Im}[S]$. -/
theorem sub_projTangent_mem_imS {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U) (v : Fin n → ℝ) :
    v - projTangent x U v ∈ imS S := by
  rw [← ker_transpose_eq_imS hU, LinearMap.mem_ker, mulVecLin_apply, mulVec_sub,
    transpose_mulVec_projTangent hx hU.1, sub_self]

/-- The projection operator $\pi$ is linear: $\pi(u + v) = \pi(u) + \pi(v)$. -/
@[simp] theorem projTangent_add {n q : ℕ} (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin q) ℝ)
    (u v : Fin n → ℝ) :
    projTangent x U (u + v) = projTangent x U u + projTangent x U v :=
  mulVec_add _ u v

/-- The projection operator $\pi$ is homogeneous: $\pi(c v) = c \pi(v)$. -/
@[simp] theorem projTangent_smul {n q : ℕ} (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin q) ℝ)
    (c : ℝ) (v : Fin n → ℝ) :
    projTangent x U (c • v) = c • projTangent x U v :=
  mulVec_smul _ c v

/-- The projection operator $\pi$ is idempotent: $\pi(\pi(v)) = \pi(v)$ for $x \in X$ and
$\mathrm{Ker}[U] = \{0\}$. -/
theorem projTangent_idem {n q : ℕ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hker : LinearMap.ker U.mulVecLin = ⊥) (v : Fin n → ℝ) :
    projTangent x U (projTangent x U v) = projTangent x U v := by
  rw [projTangent_def, projTangent_def, mulVec_mulVec,
    quasiThermostaticAbsSensitivityMatrix_mul_self hx hker]

/-- The projection $\pi$ acts as the identity on the tangent subspace
$T_x \mathcal{V}^{ss} = \mathrm{diag}(x)\mathrm{Ker}[S^T]$. -/
theorem projTangent_eq_self_of_mem_tangentSubspace {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U)
    {w : Fin n → ℝ} (hw : w ∈ tangentSubspace S x) :
    projTangent x U w = w := by
  rcases hw with ⟨u, hu, rfl⟩
  rw [← hU.2] at hu
  rcases hu with ⟨c, rfl⟩
  calc
    projTangent x U ((diagX x).mulVec (U.mulVec c)) =
        (diagX x * U * (gEta x U * fisherInverseMatrix x U)).mulVec c := by
      simp only [projTangent_def, quasiThermostaticAbsSensitivityMatrix_def,
        fisherInverseMatrix_def, mulVec_mulVec, Matrix.mul_assoc]
    _ = (diagX x).mulVec (U.mulVec c) := by
      rw [gEta_mul_fisherInverseMatrix hx hU.1, Matrix.mul_one, mulVec_mulVec]

/-- The projection $\pi$ vanishes on the stoichiometric subspace $\mathrm{Im}[S]$. -/
theorem projTangent_eq_zero_of_mem_imS {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hU : IsConservationBasisMatrix S U) {w : Fin n → ℝ} (hw : w ∈ imS S) :
    projTangent x U w = 0 := by
  have hw0 : Uᵀ.mulVec w = 0 := by
    rwa [← ker_transpose_eq_imS hU, LinearMap.mem_ker, mulVecLin_apply] at hw
  calc
    projTangent x U w = (diagX x * U * gEta x U).mulVec (Uᵀ.mulVec w) := by
      simp only [projTangent_def, quasiThermostaticAbsSensitivityMatrix_def, mulVec_mulVec]
    _ = 0 := by rw [hw0, mulVec_zero]

/-- For $x \in X$ and a conservation basis matrix $U$ of $\mathrm{Ker}[S^T]$, the residual
$v - \pi(v)$ is $\langle \cdot, \cdot \rangle_{1/x}$-orthogonal to every vector in
$T_x \mathcal{V}^{ss} = \mathrm{diag}(x)\mathrm{Ker}[S^T]$. -/
theorem invXInner_sub_projTangent_eq_zero {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U)
    (v : Fin n → ℝ) {w : Fin n → ℝ} (hw : w ∈ tangentSubspace S x) :
    invXInner x (v - projTangent x U v) w = 0 :=
  (mem_imS_iff_forall_tangentSubspace_invXInner_eq_zero hx _).mp
    (sub_projTangent_mem_imS hx hU v) w hw

/-- Orthogonal projection identity $\langle \pi(v), w \rangle_{1/x} =
\langle \pi(v), \pi(w) \rangle_{1/x}$. -/
theorem invXInner_projTangent_left {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U)
    (v w : Fin n → ℝ) :
    invXInner x (projTangent x U v) w =
      invXInner x (projTangent x U v) (projTangent x U w) := by
  have h0 : invXInner x (w - projTangent x U w) (projTangent x U v) = 0 :=
    invXInner_sub_projTangent_eq_zero hx hU w (projTangent_mem_tangentSubspace hU v)
  rw [invXInner_comm, invXInner_sub_right, sub_eq_zero] at h0
  exact h0

/-- Orthogonal projection identity $\langle v, \pi(w) \rangle_{1/x} =
\langle \pi(v), \pi(w) \rangle_{1/x}$. -/
theorem invXInner_projTangent_right {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U)
    (v w : Fin n → ℝ) :
    invXInner x v (projTangent x U w) =
      invXInner x (projTangent x U v) (projTangent x U w) := by
  rw [invXInner_comm x v, invXInner_projTangent_left hx hU w v, invXInner_comm]

/-- Self-adjointness of $\pi$ with respect to $\langle \cdot, \cdot \rangle_{1/x}$:
$\langle \pi(v), w \rangle_{1/x} = \langle v, \pi(w) \rangle_{1/x}$. -/
theorem invXInner_projTangent_symm {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U)
    (v w : Fin n → ℝ) :
    invXInner x (projTangent x U v) w = invXInner x v (projTangent x U w) := by
  rw [invXInner_projTangent_left hx hU v w, ← invXInner_projTangent_right hx hU v w]

/-- Basis-free uniqueness of the $\langle \cdot, \cdot \rangle_{1/x}$-orthogonal projection
$\pi(v)$: a vector $p \in \mathbb{R}^n$ equals $\pi(v)$ if and only if
$p \in \mathrm{diag}(x)\mathrm{Ker}[S^T]$ and $v - p$ is
$\langle \cdot, \cdot \rangle_{1/x}$-orthogonal to $\mathrm{diag}(x)\mathrm{Ker}[S^T]$. -/
theorem eq_projTangent_iff {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U)
    (v p : Fin n → ℝ) :
    (p ∈ tangentSubspace S x ∧ ∀ w ∈ tangentSubspace S x, invXInner x (v - p) w = 0) ↔
      p = projTangent x U v := by
  constructor
  · rintro ⟨hp, horth⟩
    have hdiff_tan : p - projTangent x U v ∈ tangentSubspace S x :=
      Submodule.sub_mem (tangentSubspace S x) hp (projTangent_mem_tangentSubspace hU v)
    have h1 : invXInner x (v - projTangent x U v) (p - projTangent x U v) = 0 :=
      invXInner_sub_projTangent_eq_zero hx hU v hdiff_tan
    have h2 : invXInner x (v - p) (p - projTangent x U v) = 0 := horth _ hdiff_tan
    have hdiff_orth : invXInner x (p - projTangent x U v) (p - projTangent x U v) = 0 := by
      have hsub := sub_eq_zero_of_eq (h1.trans h2.symm)
      rw [← invXInner_sub_left] at hsub
      have heq : (v - projTangent x U v) - (v - p) = p - projTangent x U v := by abel
      rwa [heq] at hsub
    exact sub_eq_zero.mp ((invXNormSq_eq_zero_iff hx _).mp hdiff_orth)
  · rintro rfl
    exact ⟨projTangent_mem_tangentSubspace hU v,
      fun w hw ↦ invXInner_sub_projTangent_eq_zero hx hU v hw⟩

/-- Direct-sum characterization of $\pi(v)$: $p = \pi(v)$ if and only if
$p \in \mathrm{diag}(x)\mathrm{Ker}[S^T]$ and $v - p \in \mathrm{Im}[S]$. -/
theorem eq_projTangent_iff_sub_mem_imS {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U)
    (v p : Fin n → ℝ) :
    (p ∈ tangentSubspace S x ∧ v - p ∈ imS S) ↔ p = projTangent x U v := by
  rw [mem_imS_iff_forall_tangentSubspace_invXInner_eq_zero hx, eq_projTangent_iff hx hU]

/-- Pythagorean decomposition of $\|v - \bar{v}\|_{1/x}^2$ for any $\bar{v} \in \mathrm{Im}[S]$:
$\|v - \bar{v}\|_{1/x}^2 = \|\pi(v)\|_{1/x}^2 + \|(v - \pi(v)) - \bar{v}\|_{1/x}^2$. -/
theorem invXNormSq_sub_eq_add {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U)
    (v : Fin n → ℝ) {vbar : Fin n → ℝ} (hvbar : vbar ∈ imS S) :
    invXNormSq x (v - vbar) =
      invXNormSq x (projTangent x U v) + invXNormSq x (v - projTangent x U v - vbar) := by
  let p := projTangent x U v
  let z := v - p - vbar
  have hz_imS : z ∈ imS S :=
    Submodule.sub_mem (imS S) (sub_projTangent_mem_imS hx hU v) hvbar
  have horth : invXInner x z p = 0 :=
    (mem_imS_iff_forall_tangentSubspace_invXInner_eq_zero hx z).mp hz_imS p
      (projTangent_mem_tangentSubspace hU v)
  have hsplit : v - vbar = p + z := by dsimp only [p, z]; abel
  rw [hsplit, invXNormSq_def, invXInner_add_left, invXInner_add_right, invXInner_add_right,
    horth, invXInner_comm x p z, horth]
  ring_nf; rfl

/-- For any $\bar{v} \in \mathrm{Im}[S]$, $\|\pi(v)\|_{1/x}^2 \le \|v - \bar{v}\|_{1/x}^2$. -/
theorem invXNormSq_projTangent_le {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U)
    (v : Fin n → ℝ) {vbar : Fin n → ℝ} (hvbar : vbar ∈ imS S) :
    invXNormSq x (projTangent x U v) ≤ invXNormSq x (v - vbar) := by
  rw [invXNormSq_sub_eq_add hx hU v hvbar]
  linarith [invXNormSq_nonneg hx (v - projTangent x U v - vbar)]

/-- For $\bar{v} \in \mathrm{Im}[S]$, $\|v - \bar{v}\|_{1/x}^2$ attains its minimum
$\|\pi(v)\|_{1/x}^2$ if and only if $\bar{v} = v - \pi(v)$ is the
$\langle \cdot, \cdot \rangle_{1/x}$-orthogonal projection of $v$ to $\mathrm{Im}[S]$. -/
theorem invXNormSq_sub_eq_invXNormSq_projTangent_iff {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U)
    (v : Fin n → ℝ) {vbar : Fin n → ℝ} (hvbar : vbar ∈ imS S) :
    invXNormSq x (v - vbar) = invXNormSq x (projTangent x U v) ↔
      vbar = v - projTangent x U v := by
  rw [invXNormSq_sub_eq_add hx hU v hvbar, add_eq_left, invXNormSq_eq_zero_iff hx,
    sub_eq_zero, eq_comm]

/-- For $x \in X$ and a conservation basis matrix $U$ of $\mathrm{Ker}[S^T]$, every column of
$I_n - A(x)$ lies in $\mathrm{Im}[S]$. -/
theorem col_one_sub_quasiThermostaticAbsSensitivityMatrix_mem_imS {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U) (i : Fin n) :
    (1 - quasiThermostaticAbsSensitivityMatrix x U).col i ∈ imS S := by
  have hcol :
      (1 - quasiThermostaticAbsSensitivityMatrix x U).col i =
        Pi.single i 1 - projTangent x U (Pi.single i 1) := by
    ext k; simp [projTangent_def, Matrix.one_apply, Pi.single_apply]
  rw [hcol]
  exact sub_projTangent_mem_imS hx hU (Pi.single i 1)

/-- Choosing $\overline{I_n} = I_n - A(x)$ in $\mathrm{Cov}(I_n)$ yields the tightened identity
covariance matrix `optimalCovId x U` with entries $\langle \pi(e_i), \pi(e_j) \rangle_{1/x}$. -/
theorem covMatrix_one_sub_quasiThermostaticAbsSensitivityMatrix_eq_optimalCovId {n q : ℕ}
    (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin q) ℝ) :
    covMatrix x 1 (1 - quasiThermostaticAbsSensitivityMatrix x U) = optimalCovId x U := by
  ext i j
  rw [covMatrix_apply, optimalCovId_apply]
  congr 1 <;>
  · ext k; simp [projTangent_def]

/-- The tightened Cramer-Rao difference matrix $\mathrm{Cov}(I_n) - \mathrm{diag}(1/x) A(x)$ is
positive semidefinite. -/
theorem optimalCovId_sub_diagInvX_mul_absSensitivityMatrix_posSemidef {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U) :
    (optimalCovId x U - diagInvX x * quasiThermostaticAbsSensitivityMatrix x U).PosSemidef := by
  rw [← covMatrix_one_sub_quasiThermostaticAbsSensitivityMatrix_eq_optimalCovId]
  exact cramerRao_bound_id hx hU
    (col_one_sub_quasiThermostaticAbsSensitivityMatrix_mem_imS hx hU)

/-- Diagonal Cramer-Rao inequality for the tightened identity covariance matrix:
$\alpha_i \le x_i \|\pi(e_i)\|_{1/x}^2$. -/
theorem quasiThermostaticAbsSensitivity_le_mul_invXNormSq_projTangent {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U) (i : Fin n) :
    quasiThermostaticAbsSensitivity x U i ≤
      x i * invXNormSq x (projTangent x U (Pi.single i 1)) := by
  have hpsd := optimalCovId_sub_diagInvX_mul_absSensitivityMatrix_posSemidef hx hU
  have hdiag :
      0 ≤ (optimalCovId x U - diagInvX x * quasiThermostaticAbsSensitivityMatrix x U) i i :=
    hpsd.diag_nonneg
  simp only [Matrix.sub_apply, optimalCovId_apply, ← invXNormSq_def, diagInvX_def,
    Matrix.diagonal_mul, ← quasiThermostaticAbsSensitivity_def] at hdiag
  have hmul := mul_le_mul_of_nonneg_left hdiag (hx i).le
  rwa [mul_zero, mul_sub, ← mul_assoc, mul_inv_cancel₀ (hx i).ne', one_mul, sub_nonneg] at hmul

/-- Direct bilinear identity relating $\langle \pi(v), \pi(w) \rangle_{1/x}$ and the symmetric
matrix $\mathrm{diag}(1/x) A(x) = U g_\eta U^T$. -/
theorem invXInner_projTangent_eq_stdInner_diagInvX_mul_absSensitivityMatrix {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U)
    (v w : Fin n → ℝ) :
    invXInner x (projTangent x U v) (projTangent x U w) =
      stdInner ((diagInvX x * quasiThermostaticAbsSensitivityMatrix x U).mulVec v) w := by
  rw [← invXInner_projTangent_left hx hU v w,
    diagInvX_mul_quasiThermostaticAbsSensitivityMatrix hx]
  have hproj :
      projTangent x U v = (diagX x).mulVec ((U * gEta x U * Uᵀ).mulVec v) := by
    simp only [projTangent_def, quasiThermostaticAbsSensitivityMatrix_def, mulVec_mulVec,
      Matrix.mul_assoc]
  rw [hproj, invXInner_diagX_left (fun i ↦ (hx i).ne')]

/-- Exact equality of the tightened identity covariance matrix and $\mathrm{diag}(1/x) A(x)$:
$\mathrm{Cov}(I_n) = \mathrm{diag}(1/x) A(x)$. -/
theorem optimalCovId_eq_diagInvX_mul_quasiThermostaticAbsSensitivityMatrix {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U) :
    optimalCovId x U = diagInvX x * quasiThermostaticAbsSensitivityMatrix x U := by
  ext i j
  rw [optimalCovId_apply,
    invXInner_projTangent_eq_stdInner_diagInvX_mul_absSensitivityMatrix hx hU]
  have hsymm := diagInvX_mul_quasiThermostaticAbsSensitivityMatrix_transpose hx U
  have happly :
      stdInner ((diagInvX x * quasiThermostaticAbsSensitivityMatrix x U).mulVec (Pi.single i 1))
          (Pi.single j 1) =
        (diagInvX x * quasiThermostaticAbsSensitivityMatrix x U) j i := by
    simp [stdInner_eq_sum, Pi.single_apply]
  have hji :
      (diagInvX x * quasiThermostaticAbsSensitivityMatrix x U) j i =
        (diagInvX x * quasiThermostaticAbsSensitivityMatrix x U) i j := by
    have hcongr := congr_fun (congr_fun hsymm i) j
    simpa [transpose_apply] using hcongr
  rw [happly, hji]

/-- Linear-algebraic characterization of the diagonal absolute sensitivity for a quasi-thermostatic
CRN: $\alpha_i = x_i \|\pi(e_i)\|_{1/x}^2$. -/
theorem quasiThermostaticAbsSensitivity_eq_mul_invXNormSq_projTangent {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U) (i : Fin n) :
    quasiThermostaticAbsSensitivity x U i =
      x i * invXNormSq x (projTangent x U (Pi.single i 1)) := by
  have hii :=
    congr_fun (congr_fun
      (optimalCovId_eq_diagInvX_mul_quasiThermostaticAbsSensitivityMatrix hx hU) i) i
  simp only [optimalCovId_apply, ← invXNormSq_def, diagInvX_def, Matrix.diagonal_mul,
    ← quasiThermostaticAbsSensitivity_def] at hii
  rw [hii, ← mul_assoc, mul_inv_cancel₀ (hx i).ne', one_mul]

/-- Any positive semidefinite real matrix whose diagonal entries all vanish is identically zero. -/
theorem eq_zero_of_posSemidef_of_diag_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hdiag : ∀ i, M i i = 0) :
    M = 0 := by
  ext i j
  have hquad : star (Pi.single j (1 : ℝ)) ⬝ᵥ M.mulVec (Pi.single j 1) = 0 := by
    simpa [dotProduct, mulVec, Pi.single_apply] using hdiag j
  have hvec : M.mulVec (Pi.single j 1) = 0 := hM.dotProduct_mulVec_zero_iff.mp hquad
  have hij := congr_fun hvec i
  simpa [mulVec, dotProduct, Pi.single_apply] using hij

/-- The tightened Cramer-Rao difference matrix $\mathrm{Cov}(I_n) - \mathrm{diag}(1/x) A(x)$ is
identically zero. -/
theorem optimalCovId_sub_diagInvX_mul_absSensitivityMatrix_eq_zero {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U) :
    optimalCovId x U - diagInvX x * quasiThermostaticAbsSensitivityMatrix x U = 0 := by
  refine eq_zero_of_posSemidef_of_diag_eq_zero
    (optimalCovId_sub_diagInvX_mul_absSensitivityMatrix_posSemidef hx hU) (fun i ↦ ?_)
  have hi := quasiThermostaticAbsSensitivity_eq_mul_invXNormSq_projTangent hx hU i
  simp only [Matrix.sub_apply, optimalCovId_apply, ← invXNormSq_def, diagInvX_def,
    Matrix.diagonal_mul, ← quasiThermostaticAbsSensitivity_def, hi, ← mul_assoc,
    inv_mul_cancel₀ (hx i).ne', one_mul, sub_self]

/-- Linear-algebraic characterization of the matrix of absolute sensitivities for a
quasi-thermostatic CRN: $A(x) = \mathrm{diag}(x)\mathrm{Cov}(I_n)$ where
$\mathrm{Cov}(I_n)_{ij} = \langle \pi(e_i), \pi(e_j) \rangle_{1/x}$. -/
theorem quasiThermostaticAbsSensitivityMatrix_eq_diagX_mul_optimalCovId {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U) :
    quasiThermostaticAbsSensitivityMatrix x U = diagX x * optimalCovId x U := by
  rw [optimalCovId_eq_diagInvX_mul_quasiThermostaticAbsSensitivityMatrix hx hU,
    ← Matrix.mul_assoc, diagX_mul_diagInvX (fun i ↦ (hx i).ne'), Matrix.one_mul]

/-- Linear-algebraic characterization of the absolute cross-sensitivities for a quasi-thermostatic
CRN: $\alpha_{i \to j} = x_j \langle \pi(e_j), \pi(e_i) \rangle_{1/x}$. -/
theorem quasiThermostaticAbsCrossSensitivity_eq_mul_invXInner_projTangent {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U) (i j : Fin n) :
    quasiThermostaticAbsCrossSensitivity x U i j =
      x j * invXInner x (projTangent x U (Pi.single j 1)) (projTangent x U (Pi.single i 1)) := by
  rw [quasiThermostaticAbsCrossSensitivity_def,
    quasiThermostaticAbsSensitivityMatrix_eq_diagX_mul_optimalCovId hx hU,
    diagX_def, Matrix.diagonal_mul, optimalCovId_apply]

/-! ### Geometric Rederivation, General Metric Formula, Interval Bound, and Detailed Balance -/

/-- The induced steady-state tangent vector $D_\eta \beta (U^T e_i)$ coincides with the
$\langle \cdot, \cdot \rangle_{1/x}$-orthogonal projection $\pi(e_i)$. -/
theorem quasiThermostaticSensitivityMatrix_mulVec_transpose_single_eq_projTangent {n q : ℕ}
    (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin q) ℝ) (i : Fin n) :
    (quasiThermostaticSensitivityMatrix x U).mulVec (Uᵀ.mulVec (Pi.single i 1)) =
      projTangent x U (Pi.single i 1) := by
  simp only [projTangent_def, quasiThermostaticAbsSensitivityMatrix_def,
    quasiThermostaticSensitivityMatrix_def, mulVec_mulVec]

/-- The absolute cross-sensitivity $\alpha_{i \to j}$ is the $j$th coordinate of $\pi(e_i)$. -/
theorem quasiThermostaticAbsCrossSensitivity_eq_projTangent_apply {n q : ℕ}
    (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin q) ℝ) (i j : Fin n) :
    quasiThermostaticAbsCrossSensitivity x U i j =
      projTangent x U (Pi.single i 1) j := by
  simp [quasiThermostaticAbsCrossSensitivity_def, projTangent_def]

/-- For $x \in X$, the $j$th component of $\pi(e_i)$ equals
$x_j \langle e_j, \pi(e_i) \rangle_{1/x}$. -/
theorem projTangent_single_apply_eq_mul_invXInner {n q : ℕ}
    {x : Fin n → ℝ} (hx : x ∈ concentrationSpace n)
    (U : Matrix (Fin n) (Fin q) ℝ) (i j : Fin n) :
    projTangent x U (Pi.single i 1) j =
      x j * invXInner x (Pi.single j 1) (projTangent x U (Pi.single i 1)) := by
  rw [invXInner_single_left, ← mul_assoc, mul_inv_cancel₀ (hx j).ne', one_mul]

/-- Because $\langle \cdot, \pi(e_i) \rangle_{1/x}$ vanishes on $\mathrm{Im}[S]$,
$\langle e_j, \pi(e_i) \rangle_{1/x} = \langle \pi(e_j), \pi(e_i) \rangle_{1/x}$. -/
theorem invXInner_single_projTangent_eq_invXInner_projTangent {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U) (i j : Fin n) :
    invXInner x (Pi.single j 1) (projTangent x U (Pi.single i 1)) =
      invXInner x (projTangent x U (Pi.single j 1)) (projTangent x U (Pi.single i 1)) :=
  invXInner_projTangent_right hx hU (Pi.single j 1) (Pi.single i 1)

/-- For any symmetric invertible matrix $g \in \mathbb{R}^{n \times n}$ and vector
$w \in \mathbb{R}^n$, $\langle g^{-1} e_j, w \rangle_g = w_j$. -/
theorem weightedInner_inv_single_left {n : ℕ} {g : Matrix (Fin n) (Fin n) ℝ}
    (hg_symm : gᵀ = g) (hg_det : IsUnit g.det) (j : Fin n) (w : Fin n → ℝ) :
    weightedInner g (g⁻¹.mulVec (Pi.single j 1)) w = w j := by
  have hginv_symm : (g⁻¹)ᵀ = g⁻¹ := by rw [transpose_nonsing_inv, hg_symm]
  rw [weightedInner_def, ← stdInner_def, stdInner_comm, stdInner_mulVec, hginv_symm,
    mulVec_mulVec, nonsing_inv_mul g hg_det, one_mulVec]
  simp [stdInner_eq_sum, Pi.single_apply]

/-- General metric characterization of absolute cross-sensitivity (first equality): for any
symmetric invertible metric matrix $g \in \mathbb{R}^{n \times n}$,
$\alpha_{i \to j} = \langle g^{-1} e_j, A e_i \rangle_g$. -/
theorem absCrossSensitivity_eq_weightedInner_inv_single {n q : ℕ}
    (U : Matrix (Fin n) (Fin q) ℝ) (χ : Matrix (Fin n) (Fin q) ℝ)
    {g : Matrix (Fin n) (Fin n) ℝ} (hg_symm : gᵀ = g) (hg_det : IsUnit g.det)
    (i j : Fin n) :
    absCrossSensitivity U χ i j =
      weightedInner g (g⁻¹.mulVec (Pi.single j 1))
        ((absSensitivityMatrix U χ).mulVec (Pi.single i 1)) := by
  rw [weightedInner_inv_single_left hg_symm hg_det, absSensitivityMatrix_mulVec_single]

/-- General metric characterization of absolute cross-sensitivity (second equality): when $U$ is a
conservation basis matrix of $\mathrm{Ker}[S^T]$, $U^T \chi = I_q$, and $\mathrm{Im}[S]$ is
$\langle \cdot, \cdot \rangle_g$-orthogonal to $T_x \mathcal{V}^{ss} = \mathrm{Im}[\chi]$ for a
symmetric invertible metric matrix $g$,
$\alpha_{i \to j} = \langle \pi_g(g^{-1} e_j), \pi_g(e_i) \rangle_g$ where
$\pi_g = A = \chi U^T$. -/
theorem absCrossSensitivity_eq_weightedInner_proj_inv_single {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {U : Matrix (Fin n) (Fin q) ℝ} {χ : Matrix (Fin n) (Fin q) ℝ}
    {g : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsConservationBasisMatrix S U) (hsec : Uᵀ * χ = 1)
    (hg_symm : gᵀ = g) (hg_det : IsUnit g.det)
    (horth : ∀ v ∈ imS S, ∀ w ∈ LinearMap.range χ.mulVecLin, weightedInner g v w = 0)
    (i j : Fin n) :
    absCrossSensitivity U χ i j =
      weightedInner g
        ((absSensitivityMatrix U χ).mulVec (g⁻¹.mulVec (Pi.single j 1)))
        ((absSensitivityMatrix U χ).mulVec (Pi.single i 1)) := by
  rw [absCrossSensitivity_eq_weightedInner_inv_single U χ hg_symm hg_det]
  let u := g⁻¹.mulVec (Pi.single j 1)
  let w := (absSensitivityMatrix U χ).mulVec (Pi.single i 1)
  have hsub_imS : u - (absSensitivityMatrix U χ).mulVec u ∈ imS S := by
    rw [← ker_transpose_eq_imS hU, LinearMap.mem_ker, mulVecLin_apply]
    calc
      Uᵀ.mulVec (u - (absSensitivityMatrix U χ).mulVec u) =
          Uᵀ.mulVec u - ((Uᵀ * χ) * Uᵀ).mulVec u := by
        simp only [mulVec_sub, absSensitivityMatrix_eq_mul_transpose, mulVec_mulVec,
          Matrix.mul_assoc]
      _ = 0 := by rw [hsec, Matrix.one_mul, sub_self]
  have hw_range : w ∈ LinearMap.range χ.mulVecLin := by
    refine ⟨Uᵀ.mulVec (Pi.single i 1), ?_⟩
    simp only [w, absSensitivityMatrix_eq_mul_transpose, mulVecLin_apply, mulVec_mulVec]
  have h0 := horth (u - (absSensitivityMatrix U χ).mulVec u) hsub_imS w hw_range
  rw [weightedInner_def, sub_dotProduct, ← weightedInner_def, ← weightedInner_def,
    sub_eq_zero] at h0
  exact h0

/-- General metric characterization of absolute cross-sensitivity for a positive definite metric
matrix $g$: both equalities $\alpha_{i \to j} = \langle g^{-1} e_j, \pi_g(e_i) \rangle_g =
\langle \pi_g(g^{-1} e_j), \pi_g(e_i) \rangle_g$ hold. -/
theorem absCrossSensitivity_eq_weightedInner_of_posDef {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {U : Matrix (Fin n) (Fin q) ℝ} {χ : Matrix (Fin n) (Fin q) ℝ}
    {g : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsConservationBasisMatrix S U) (hsec : Uᵀ * χ = 1) (hg : g.PosDef)
    (horth : ∀ v ∈ imS S, ∀ w ∈ LinearMap.range χ.mulVecLin, weightedInner g v w = 0)
    (i j : Fin n) :
    absCrossSensitivity U χ i j =
      weightedInner g (g⁻¹.mulVec (Pi.single j 1))
        ((absSensitivityMatrix U χ).mulVec (Pi.single i 1)) ∧
    absCrossSensitivity U χ i j =
      weightedInner g
        ((absSensitivityMatrix U χ).mulVec (g⁻¹.mulVec (Pi.single j 1)))
        ((absSensitivityMatrix U χ).mulVec (Pi.single i 1)) := by
  have hg_symm : gᵀ = g := by simpa [Matrix.IsHermitian] using hg.1
  have hg_det : IsUnit g.det := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
  exact ⟨absCrossSensitivity_eq_weightedInner_inv_single U χ hg_symm hg_det i j,
    absCrossSensitivity_eq_weightedInner_proj_inv_single hU hsec hg_symm hg_det horth i j⟩

/-- For a quasi-thermostatic CRN, every diagonal absolute sensitivity is nonnegative:
$0 \le \alpha_i$. -/
theorem quasiThermostaticAbsSensitivity_nonneg {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U) (i : Fin n) :
    0 ≤ quasiThermostaticAbsSensitivity x U i := by
  rw [quasiThermostaticAbsSensitivity_eq_mul_invXNormSq_projTangent hx hU]
  exact mul_nonneg (hx i).le (invXNormSq_nonneg hx _)

/-- For a quasi-thermostatic CRN, every diagonal absolute sensitivity is bounded above by $1$:
$\alpha_i \le 1$. -/
theorem quasiThermostaticAbsSensitivity_le_one {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U) (i : Fin n) :
    quasiThermostaticAbsSensitivity x U i ≤ 1 := by
  have hpsd :
      (covMatrix x 1 0 - diagInvX x * quasiThermostaticAbsSensitivityMatrix x U).PosSemidef :=
    cramerRao_bound_id hx hU (fun _ ↦ Submodule.zero_mem (imS S))
  have hdiag :
      0 ≤ (covMatrix x 1 0 - diagInvX x * quasiThermostaticAbsSensitivityMatrix x U) i i :=
    hpsd.diag_nonneg
  have hcov0 : covMatrix x 1 0 i i = (x i)⁻¹ := by
    simp [covMatrix_def, diagInvX_def]
  simp only [Matrix.sub_apply, hcov0, diagInvX_def, Matrix.diagonal_mul,
    ← quasiThermostaticAbsSensitivity_def] at hdiag
  have hmul := mul_le_mul_of_nonneg_left hdiag (hx i).le
  rwa [mul_zero, mul_sub, mul_inv_cancel₀ (hx i).ne', ← mul_assoc,
    mul_inv_cancel₀ (hx i).ne', one_mul, sub_nonneg] at hmul

/-- For a quasi-thermostatic CRN, the absolute sensitivities satisfy $\alpha_i \in [0, 1]$. -/
theorem quasiThermostaticAbsSensitivity_mem_Icc {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U) (i : Fin n) :
    quasiThermostaticAbsSensitivity x U i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨quasiThermostaticAbsSensitivity_nonneg hx hU i,
    quasiThermostaticAbsSensitivity_le_one hx hU i⟩

/-- Detailed-balance symmetry of the absolute cross-sensitivities for a quasi-thermostatic CRN:
$x_i \alpha_{i \to j} = x_j \alpha_{j \to i}$. -/
theorem quasiThermostaticAbsCrossSensitivity_detailed_balance {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U) (i j : Fin n) :
    x i * quasiThermostaticAbsCrossSensitivity x U i j =
      x j * quasiThermostaticAbsCrossSensitivity x U j i := by
  rw [quasiThermostaticAbsCrossSensitivity_eq_mul_invXInner_projTangent hx hU i j,
    quasiThermostaticAbsCrossSensitivity_eq_mul_invXInner_projTangent hx hU j i,
    invXInner_comm x (projTangent x U (Pi.single j 1)) (projTangent x U (Pi.single i 1))]
  ring

end Papers.arxiv_2401_06987
