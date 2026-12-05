module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel A. Serino, Allen Alvarez Loya,
   Joshua W. Burby, Ioannis G. Kevrekidis, Qi Tang, "Fast-Slow Neural Networks for Learning
   Singularly Perturbed Dynamical Systems", arXiv:2402.15839, https://arxiv.org/abs/2402.15839.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ShallowNetwork.UniversalApproximation
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.RealSchurForm
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

import PaperLib.Analysis.Matrix.BlockTriangularHurwitz
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Negative Schur Form Network and Low-Rank Bilinear Map Network

This module formalizes Sections 3.2 and 3.3 of *Fast-Slow Neural Networks for Learning Singularly
Perturbed Dynamical Systems* (`arXiv:2402.15839`, May 2025 version):

1. **Hyperbolic tangent activation non-polynomiality**:
   - `not_polynomial_tanh`: `Real.tanh` does not coincide globally on $\mathbb{R}$ with any
     polynomial $P \in \mathbb{R}[X]$, unlocking single-hidden-layer $\tanh$-MLP universal
     approximation (`ShallowNetwork.exists_mlp_realize_sub_lt_of_continuous_not_polynomial`).
2. **Section 3.2 — The Negative Schur Form Network (`\label{sec:schur}`)**:
   - `blinnBlock`, `trace_blinnBlock`, `det_blinnBlock`, `blinnBlock_add_pi`,
     `isHurwitzStable_blinnBlock_iff`: $2 \times 2$ Blinn trace-skew/traceless-symmetric
     parameterization (eq. 3.9), $\pi$-shift symmetry (`main.tex:1112–1113`), and exact Hurwitz
     characterization $|r| < |R|$ for $R < 0, \theta \in (-\pi/2, \pi/2)$.
   - `paperUnconstrainedBlinnBlock`, `erratum_sec_schur_boundary_singular`: formalizes eq. (3.13)
     verbatim and proves that the boundary $|R| = |r|$ permitted by eqs. (3.10) and (3.13) produces
     singular matrices ($\det = 0$) violating Hurwitz stability.
   - `strictUnconstrainedBlinnBlock`, `exists_strictUnconstrainedBlinnBlock_of_isHurwitzStable`:
     smooth ($C^\infty$) unconstrained reparameterization $R = -\sqrt{\bar{r}^2 + e^{2\bar{R}}}$
     surjecting onto 100% of $2 \times 2$ Hurwitz matrices.
   - `NegativeSchurParams`, `NegativeSchurParams.toMatrix`,
     `negativeSchurMatrix_isCanonical_and_hurwitz`,
     `surjective_negativeSchurMatrix_canonicalHurwitz`,
     `erratum_thm_negativeSchur_fin3_block_order`,
     `exists_negativeSchur_mlp_approx`: Definition 3.8, Theorem 3.9, $N_y = 3$ block-order note, and
     state-dependent $\tanh$-MLP universal approximation.
3. **Section 3.3 — The Low-Rank Bilinear Map Network (`\label{sec:bilinear}`)**:
   - `LowRankBilinearNet`, `LowRankBilinearNet.eval`, `LowRankBilinearNet.sliceMatrix`,
     `LowRankBilinearNet.toCLM`: Definition 3.10 (eq. 3.14) via Hadamard product of matrix-vector
     factors.
   - `bilinearSliceMatrix`, `lowRankBilinearNet_svd_approx`, `lowRankBilinearNet_exact_of_min`,
     `exists_stateDependent_lowRankBilinear_mlp_approx`: Theorem 3.11 (eqs. 3.15–3.19), exact
     Euclidean spectral-norm error $\|B_i - \tilde{B}_i\|_2 = \sigma_i^{(R+1)}$, exactness at full
     rank $R = \min(N_x, N_y)$, and state-dependent $\tanh$-MLP universal approximation.

## Source correspondence

* Source file: `main.tex` (`arXiv:2402.15839`).
* Section 3.2 (`\label{sec:schur}`, `\label{eq:blockschur}`, `\label{eq:2x2}`,
  `\label{eq:2x2restrict}`, `main.tex:995–1167`): `blinnBlock`, `paperUnconstrainedBlinnBlock`,
  `strictUnconstrainedBlinnBlock`, `NegativeSchurParams`, `NegativeSchurParams.toMatrix`,
  `negativeSchurMatrix_isCanonical_and_hurwitz`, `surjective_negativeSchurMatrix_canonicalHurwitz`,
  `erratum_sec_schur_boundary_singular`, `erratum_thm_negativeSchur_fin3_block_order`,
  `exists_negativeSchur_mlp_approx`.
* Section 3.3 (`\label{sec:bilinear}`, `\label{eq:lowrank}`, `main.tex:1169–1260`):
  `LowRankBilinearNet`, `bilinearSliceMatrix`, `lowRankBilinearNet_svd_approx`,
  `lowRankBilinearNet_exact_of_min`, `exists_stateDependent_lowRankBilinear_mlp_approx`.

## Formalization notes

1. Equation (3.10) (`|R| \ge |r|, R < 0`) and eq. (3.13) ($R = -|\bar{r}| e^{|\bar{R}|}$) include
   the singular boundary $|R| = |r|$ (in particular $\bar{r} = 0$ or $\bar{R} = 0$), where
   $\det(\mathcal{M}) = R^2 - r^2 = 0$ so $0$ is an eigenvalue
   (`erratum_sec_schur_boundary_singular`). Enforcing strict inequality $|R| > |r|$ via the
   $C^\infty$ map $R = -\sqrt{\bar{r}^2 + e^{2\bar{R}}}$ (`strictUnconstrainedBlinnBlock`) surjects
   onto all $2 \times 2$ Hurwitz matrices.
2. For odd $N_y \ge 3$, eq. (3.8) places all $2 \times 2$ blocks before the trailing $1 \times 1$
   negative entry (`Matrix.IsCanonicalRealSchurForm`); general Hurwitz `Matrix.IsRealSchurForm`
   matrices with another block ordering (`erratum_thm_negativeSchur_fin3_block_order`) are covered
   up to orthogonal block permutation (`Matrix.exists_canonicalRealSchurForm`).
-/

@[expose] public section

namespace Papers.arxiv_2402_15839

open Filter Matrix Metric Set Topology
open scoped ContDiff Polynomial RealInnerProductSpace

/-! ### 1. Non-Polynomiality of `Real.tanh` -/

section TanhUniversalApproximation

/-- The hyperbolic tangent activation `Real.tanh` does not coincide globally on $\mathbb{R}$ with
any polynomial $P \in \mathbb{R}[X]$. -/
theorem not_polynomial_tanh : ∀ P : ℝ[X], ∃ t : ℝ, Real.tanh t ≠ P.eval t := by
  intro P
  by_cases hdeg : P.natDegree = 0
  · have hev : ∀ x : ℝ, P.eval x = P.coeff 0 := fun x ↦ by
      rw [Polynomial.eval_eq_sum_range, hdeg]
      simp
    by_contra h
    push Not at h
    have h01 : Real.tanh 0 = Real.tanh 1 := by
      have h0 := h 0
      have h1 := h 1
      rw [hev 0] at h0
      rw [hev 1] at h1
      exact h0.trans h1.symm
    have ht0 : Real.tanh 0 = 0 := Real.tanh_zero
    have ht1 : 0 < Real.tanh 1 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      refine div_pos ?_ (Real.cosh_pos 1)
      rw [Real.sinh_eq]
      have hlt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
      linarith
    linarith
  · have hn_pos : 0 < P.natDegree := Nat.pos_of_ne_zero hdeg
    have hP_ne : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
    have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    have hlc_pos : 0 < |P.leadingCoeff| := abs_pos.mpr hlc
    let n : ℕ := P.natDegree
    let M : ℝ := ∑ i ∈ Finset.range n, |P.coeff i|
    let x : ℝ := max 1 ((M + 1) / |P.leadingCoeff| + 1)
    have hx1 : 1 ≤ x := le_max_left _ _
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hx_big : (M + 1) / |P.leadingCoeff| + 1 ≤ x := le_max_right _ _
    have hsum_le : |∑ i ∈ Finset.range n, P.coeff i * x ^ i| ≤ M * x ^ (n - 1) := by
      calc |∑ i ∈ Finset.range n, P.coeff i * x ^ i|
          ≤ ∑ i ∈ Finset.range n, |P.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range n, |P.coeff i| * x ^ i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_pow, abs_of_pos hx_pos]
        _ ≤ ∑ i ∈ Finset.range n, |P.coeff i| * x ^ (n - 1) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_lt : i < n := Finset.mem_range.mp hi
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by omega)) (abs_nonneg _)
        _ = M * x ^ (n - 1) := by rw [← Finset.sum_mul]
    have heval : P.eval x = (∑ i ∈ Finset.range n, P.coeff i * x ^ i) + P.leadingCoeff * x ^ n := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
      rfl
    have htri : |P.leadingCoeff * x ^ n| ≤
        |P.eval x| + |∑ i ∈ Finset.range n, P.coeff i * x ^ i| := by
      calc |P.leadingCoeff * x ^ n|
          = |P.eval x - ∑ i ∈ Finset.range n, P.coeff i * x ^ i| := by
              rw [heval, add_sub_cancel_left]
        _ ≤ |P.eval x| + |∑ i ∈ Finset.range n, P.coeff i * x ^ i| := abs_sub _ _
    have hpow : x ^ n = x * x ^ (n - 1) := by
      have hn_pos' : 0 < n := hn_pos
      conv_lhs => rw [← Nat.sub_add_cancel hn_pos', pow_succ']
    have hlead : |P.leadingCoeff * x ^ n| = (|P.leadingCoeff| * x) * x ^ (n - 1) := by
      rw [abs_mul, abs_pow, abs_of_pos hx_pos, hpow, mul_assoc]
    have hcx : M + 1 ≤ |P.leadingCoeff| * x := by
      have hmul := mul_le_mul_of_nonneg_left hx_big hlc_pos.le
      rw [mul_add, mul_div_cancel₀ _ hlc_pos.ne'] at hmul
      linarith
    have hpow_ge : 1 ≤ x ^ (n - 1) := one_le_pow₀ hx1
    have heval_ge : 1 ≤ |P.eval x| := by
      have hdiff : (|P.leadingCoeff| * x - M) * x ^ (n - 1) ≤ |P.eval x| := by
        nlinarith [hsum_le, htri, hlead]
      have h1 : 1 * 1 ≤ (|P.leadingCoeff| * x - M) * x ^ (n - 1) :=
        mul_le_mul (by linarith) hpow_ge zero_le_one (by linarith)
      linarith
    have htanh_lt : |Real.tanh x| < 1 := Real.abs_tanh_lt_one x
    refine ⟨x, fun heq ↦ ?_⟩
    rw [heq] at htanh_lt
    linarith

end TanhUniversalApproximation

/-! ### 2. Section 3.2: The Negative Schur Form Network -/

section NegativeSchurNetwork

/-- Blinn's 4-parameter $2 \times 2$ matrix family (`\label{eq:2x2}`, eq. 3.9):
$\mathcal{M}(R, r, \theta, \phi) = R \begin{psmallmatrix} \cos\theta & \sin\theta \\
-\sin\theta & \cos\theta \end{psmallmatrix} + r \begin{psmallmatrix} \cos\phi & \sin\phi \\
\sin\phi & -\cos\phi \end{psmallmatrix}$. -/
noncomputable def blinnBlock (R r θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.blinnMatrix2 R r θ φ

/-- Trace identity $\mathrm{Tr}(\mathcal{M}(R, r, \theta, \phi)) = 2 R \cos\theta$
(`main.tex:1088`). -/
@[simp]
theorem trace_blinnBlock (R r θ φ : ℝ) :
    (blinnBlock R r θ φ).trace = 2 * R * Real.cos θ :=
  Matrix.trace_blinnMatrix2 R r θ φ

/-- Determinant identity $\det(\mathcal{M}(R, r, \theta, \phi)) = R^2 - r^2$ (`main.tex:1088`). -/
@[simp]
theorem det_blinnBlock (R r θ φ : ℝ) :
    (blinnBlock R r θ φ).det = R ^ 2 - r ^ 2 :=
  Matrix.det_blinnMatrix2 R r θ φ

/-- $\pi$-shift symmetry $\mathcal{M}(R, r, \theta + \pi, \phi) = \mathcal{M}(-R, r, \theta, \phi)$
(`main.tex:1112–1113`). -/
theorem blinnBlock_add_pi (R r θ φ : ℝ) :
    blinnBlock R r (θ + Real.pi) φ = blinnBlock (-R) r θ φ := by
  simp only [blinnBlock, Matrix.blinnMatrix2_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Exact Hurwitz criterion for `blinnBlock`: when $R < 0$ and $\theta \in (-\pi/2, \pi/2)$,
$\mathcal{M}(R, r, \theta, \phi)$ is Hurwitz stable if and only if $|r| < |R|$. -/
theorem isHurwitzStable_blinnBlock_iff {R r θ φ : ℝ} (hR : R < 0)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (blinnBlock R r θ φ).IsHurwitzStable ↔ |r| < |R| := by
  rw [blinnBlock, Matrix.isHurwitzStable_blinnMatrix2_iff]
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
  have htr : R * Real.cos θ < 0 := mul_neg_of_neg_of_pos hR hcos
  rw [and_iff_right htr, sq_lt_sq]

/-- The paper's literal unconstrained $2 \times 2$ block map (`main.tex:1148–1153`, eq. 3.13):
$R = -|\bar{r}| e^{|\bar{R}|}, r = \bar{r}, \theta = \frac{\pi}{2}\tanh(\bar{\theta}), \phi =
\bar{\phi}$. -/
noncomputable def paperUnconstrainedBlinnBlock (Rbar rbar θbar φbar : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  blinnBlock (-|rbar| * Real.exp |Rbar|) rbar ((Real.pi / 2) * Real.tanh θbar) φbar

/-- **Boundary Singularity Discrepancy in Equations (3.10) and (3.13)**: on the boundary $|R| = |r|$
permitted by eq. (3.10) (and attained by `paperUnconstrainedBlinnBlock` whenever $\bar{r} = 0$ or
$\bar{R} = 0$), $\det(\mathcal{M}) = 0$ and Hurwitz stability fails. -/
theorem erratum_sec_schur_boundary_singular :
    (∀ r θ φ : ℝ, r > 0 → (blinnBlock (-r) r θ φ).det = 0 ∧
      ¬ (blinnBlock (-r) r θ φ).IsHurwitzStable) ∧
    (∀ Rbar θbar φbar : ℝ,
      ¬ (paperUnconstrainedBlinnBlock Rbar 0 θbar φbar).IsHurwitzStable) ∧
    (∀ rbar θbar φbar : ℝ,
      (paperUnconstrainedBlinnBlock 0 rbar θbar φbar).det = 0 ∧
      ¬ (paperUnconstrainedBlinnBlock 0 rbar θbar φbar).IsHurwitzStable) := by
  refine ⟨fun r θ φ _ ↦ ?_, fun Rbar θbar φbar h ↦ ?_, fun rbar θbar φbar ↦ ?_⟩
  · have hd : (blinnBlock (-r) r θ φ).det = 0 := by simp
    refine ⟨hd, fun hh ↦ ?_⟩
    have hp := ((Matrix.isHurwitzStable_fin_two_iff _).mp hh).2
    linarith
  · have hp := ((Matrix.isHurwitzStable_fin_two_iff _).mp h).2
    simp [paperUnconstrainedBlinnBlock] at hp
  · have hd : (paperUnconstrainedBlinnBlock 0 rbar θbar φbar).det = 0 := by
      simp [paperUnconstrainedBlinnBlock, sq_abs]
    refine ⟨hd, fun hh ↦ ?_⟩
    have hp := ((Matrix.isHurwitzStable_fin_two_iff _).mp hh).2
    linarith

/-- Smooth ($C^\infty$) strict Hurwitz $2 \times 2$ Blinn reparameterization:
$R = -\sqrt{\bar{r}^2 + e^{2\bar{R}}}, r = \bar{r}, \theta = \frac{\pi}{2}\tanh(\bar{\theta}),
\phi = \bar{\phi}$. -/
noncomputable def strictUnconstrainedBlinnBlock (Rbar rbar θbar φbar : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  blinnBlock (-Real.sqrt (rbar ^ 2 + Real.exp (2 * Rbar))) rbar
    ((Real.pi / 2) * Real.tanh θbar) φbar

/-- Every `strictUnconstrainedBlinnBlock` output is Hurwitz stable with determinant
$e^{2\bar{R}} > 0$, and its entries depend $C^\infty$-smoothly on $(\bar{R}, \bar{r}, \bar{\theta},
\bar{\phi}) \in \mathbb{R}^4$. -/
theorem strictUnconstrainedBlinnBlock_isHurwitzStable_and_smooth :
    (∀ Rbar rbar θbar φbar : ℝ,
      (strictUnconstrainedBlinnBlock Rbar rbar θbar φbar).det = Real.exp (2 * Rbar) ∧
      (strictUnconstrainedBlinnBlock Rbar rbar θbar φbar).IsHurwitzStable) ∧
    (∀ i j : Fin 2, ContDiff ℝ ∞
      (fun p : Fin 4 → ℝ ↦ strictUnconstrainedBlinnBlock (p 0) (p 1) (p 2) (p 3) i j)) := by
  refine ⟨fun Rbar rbar θbar φbar ↦ ?_, fun i j ↦ ?_⟩
  · have hpos : 0 < rbar ^ 2 + Real.exp (2 * Rbar) :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (Real.exp_pos _)
    have hdet : (strictUnconstrainedBlinnBlock Rbar rbar θbar φbar).det = Real.exp (2 * Rbar) := by
      rw [strictUnconstrainedBlinnBlock, det_blinnBlock, neg_sq, Real.sq_sqrt hpos.le]
      ring
    have hθ : (Real.pi / 2) * Real.tanh θbar ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      have habs := Real.abs_tanh_lt_one θbar
      have hpi : 0 < Real.pi / 2 := by positivity
      rcases abs_lt.mp habs with ⟨hl, hr⟩
      exact ⟨by nlinarith, by nlinarith⟩
    have hR : -Real.sqrt (rbar ^ 2 + Real.exp (2 * Rbar)) < 0 :=
      neg_lt_zero.mpr (Real.sqrt_pos.mpr hpos)
    refine ⟨hdet, (isHurwitzStable_blinnBlock_iff hR hθ).mpr ?_⟩
    rw [abs_neg, abs_of_pos (Real.sqrt_pos.mpr hpos)]
    exact (Real.sqrt_sq_eq_abs rbar) ▸
      Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (Real.exp_pos _))
  · have hcoord : ∀ k : Fin 4, ContDiff ℝ ∞ (fun p : Fin 4 → ℝ ↦ p k) :=
      fun k ↦ contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) k
    have hR_cd : ContDiff ℝ ∞
        (fun p : Fin 4 → ℝ ↦ -Real.sqrt ((p 1) ^ 2 + Real.exp (2 * p 0))) := by
      have harg : ContDiff ℝ ∞ (fun p : Fin 4 → ℝ ↦ (p 1) ^ 2 + Real.exp (2 * p 0)) :=
        ((hcoord 1).pow 2).add ((contDiff_const.mul (hcoord 0)).exp)
      exact (harg.sqrt fun p ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (Real.exp_pos _)).ne').neg
    have hθ_cd : ContDiff ℝ ∞ (fun p : Fin 4 → ℝ ↦ (Real.pi / 2) * Real.tanh (p 2)) :=
      contDiff_const.mul (ShallowNetwork.contDiff_tanh.comp (hcoord 2))
    have hcθ := hθ_cd.cos
    have hsθ := hθ_cd.sin
    have hcφ := (hcoord 3).cos
    have hsφ := (hcoord 3).sin
    have hr := hcoord 1
    fin_cases i <;> fin_cases j <;>
      simp only [strictUnconstrainedBlinnBlock, blinnBlock, Matrix.blinnMatrix2_def, of_apply]
    · exact (hR_cd.mul hcθ).add (hr.mul hcφ)
    · exact (hR_cd.mul hsθ).add (hr.mul hsφ)
    · exact (hR_cd.neg.mul hsθ).add (hr.mul hsφ)
    · exact (hR_cd.mul hcθ).sub (hr.mul hcφ)

/-- **Surjectivity of `strictUnconstrainedBlinnBlock` onto $2 \times 2$ Hurwitz Matrices**:
every Hurwitz-stable $2 \times 2$ real matrix $A$ equals
`strictUnconstrainedBlinnBlock Rbar rbar θbar φbar` for some $(\bar{R}, \bar{r}, \bar{\theta},
\bar{\phi}) \in \mathbb{R}^4$. -/
theorem exists_strictUnconstrainedBlinnBlock_of_isHurwitzStable
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsHurwitzStable) :
    ∃ Rbar rbar θbar φbar : ℝ, strictUnconstrainedBlinnBlock Rbar rbar θbar φbar = A := by
  obtain ⟨R, r, θ, φ, hR, habs, hθ, _, hM⟩ := Matrix.exists_blinnMatrix2_of_isHurwitzStable hA
  have hgap : 0 < R ^ 2 - r ^ 2 := sub_pos.mpr (sq_lt_sq.mpr habs)
  let Rbar : ℝ := (1 / 2 : ℝ) * Real.log (R ^ 2 - r ^ 2)
  have hu_mem : θ / (Real.pi / 2) ∈ Set.Ioo (-1 : ℝ) 1 := by
    have hpi : 0 < Real.pi / 2 := by positivity
    rw [Set.mem_Ioo, lt_div_iff₀ hpi, div_lt_iff₀ hpi]
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  let θbar : ℝ := Real.artanh (θ / (Real.pi / 2))
  have hθbar : (Real.pi / 2) * Real.tanh θbar = θ := by
    rw [Real.tanh_artanh hu_mem, mul_div_cancel₀ _ (by positivity)]
  have hRbar : -Real.sqrt (r ^ 2 + Real.exp (2 * Rbar)) = R := by
    have hexp : Real.exp (2 * Rbar) = R ^ 2 - r ^ 2 := by
      dsimp [Rbar]
      rw [show 2 * ((1 / 2 : ℝ) * Real.log (R ^ 2 - r ^ 2)) =
        Real.log (R ^ 2 - r ^ 2) by ring, Real.exp_log hgap]
    rw [hexp, add_sub_cancel, Real.sqrt_sq_eq_abs, abs_of_neg hR, neg_neg]
  refine ⟨Rbar, r, θbar, φ, ?_⟩
  rw [strictUnconstrainedBlinnBlock, hRbar, hθbar, blinnBlock, hM]

/-- Unconstrained parameter record for an $N_y \times N_y$ negative Schur form matrix
(`main.tex:1012–1059, 1141–1166`). -/
structure NegativeSchurParams (Ny : ℕ) where
  /-- Unconstrained $(\bar{R}_b, \bar{r}_b, \bar{\theta}_b, \bar{\phi}_b)$ for each paired
  $2 \times 2$ diagonal block $b \in \{0, \dots, \lfloor N_y / 2 \rfloor - 1\}$. -/
  diagBlocks : Fin (Ny / 2) → Fin 4 → ℝ
  /-- Unconstrained log-magnitude parameter for the trailing $1 \times 1$ negative entry
  $-e^{\mathrm{tailParam}} < 0$ when $N_y$ is odd. -/
  tailParam : ℝ
  /-- Unrestricted strictly upper block entries (`i / 2 < j / 2`). -/
  upperEntries : Fin Ny → Fin Ny → ℝ

/-- Decodes `NegativeSchurParams Ny` into an $N_y \times N_y$ matrix (`\label{eq:blockschur}`,
eq. 3.8). -/
noncomputable def NegativeSchurParams.toMatrix {Ny : ℕ} (p : NegativeSchurParams Ny) :
    Matrix (Fin Ny) (Fin Ny) ℝ :=
  Matrix.of fun i j ↦
    if i.1 / 2 < j.1 / 2 then p.upperEntries i j
    else if i.1 / 2 = j.1 / 2 then
      if hpair : i.1 / 2 < Ny / 2 then
        let b : Fin (Ny / 2) := ⟨i.1 / 2, hpair⟩
        let r_loc : Fin 2 := ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩
        let c_loc : Fin 2 := ⟨j.1 % 2, Nat.mod_lt _ two_pos⟩
        strictUnconstrainedBlinnBlock (p.diagBlocks b 0) (p.diagBlocks b 1)
          (p.diagBlocks b 2) (p.diagBlocks b 3) r_loc c_loc
      else -Real.exp p.tailParam
    else 0

private lemma isHurwitzStable_iff_blocks_of_isCanonicalRealSchurForm {Ny : ℕ}
    {T : Matrix (Fin Ny) (Fin Ny) ℝ} (hcan : T.IsCanonicalRealSchurForm) :
    T.IsHurwitzStable ↔
      (∀ b : Fin (Ny / 2),
        (Matrix.of fun (r c : Fin 2) ↦
          T ⟨2 * b.1 + r.1, by omega⟩ ⟨2 * b.1 + c.1, by omega⟩).IsHurwitzStable) ∧
      (∀ _ : Ny % 2 = 1, T ⟨Ny - 1, by omega⟩ ⟨Ny - 1, by omega⟩ < 0) := by
  have hup := Matrix.isCanonicalRealSchurForm_iff.mp hcan
  rw [hup.isHurwitzStable_iff]
  have hpair_iff : ∀ (b : Fin (Ny / 2)),
      (T.diagFiberBlock (Matrix.schurPairBlock Ny) (Matrix.schurPairBlock Ny)
        ⟨b.1, by omega⟩).IsHurwitzStable ↔
      (Matrix.of fun (r c : Fin 2) ↦
        T ⟨2 * b.1 + r.1, by omega⟩ ⟨2 * b.1 + c.1, by omega⟩).IsHurwitzStable := by
    intro b
    let k : Fin ((Ny + 1) / 2) := ⟨b.1, by omega⟩
    let e : Fin 2 ≃ {i : Fin Ny // Matrix.schurPairBlock Ny i = k} :=
      { toFun := fun r ↦ ⟨⟨2 * b.1 + r.1, by omega⟩, by
          ext; simp [Matrix.schurPairBlock_val, k]; omega⟩
        invFun := fun i ↦ ⟨i.1.1 % 2, Nat.mod_lt _ two_pos⟩
        left_inv := fun r ↦ by ext; dsimp; omega
        right_inv := fun ⟨i, hi⟩ ↦ by
          have hi_div : i.1 / 2 = b.1 := by
            simpa [Fin.ext_iff, Matrix.schurPairBlock_val, k] using hi
          ext; dsimp; omega }
    have hre : Matrix.reindex e.symm e.symm
        (T.diagFiberBlock (Matrix.schurPairBlock Ny) (Matrix.schurPairBlock Ny) k) =
        Matrix.of fun (r c : Fin 2) ↦
          T ⟨2 * b.1 + r.1, by omega⟩ ⟨2 * b.1 + c.1, by omega⟩ := by
      ext r c
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagFiberBlock_apply, e]
    have hcp := Matrix.charpoly_reindex e.symm
      (T.diagFiberBlock (Matrix.schurPairBlock Ny) (Matrix.schurPairBlock Ny) k)
    rw [hre] at hcp
    dsimp only [k] at hcp
    rw [Matrix.isHurwitzStable_iff, Matrix.isHurwitzStable_iff, hcp]
  have htail_iff : ∀ (hodd : Ny % 2 = 1),
      (T.diagFiberBlock (Matrix.schurPairBlock Ny) (Matrix.schurPairBlock Ny)
        ⟨Ny / 2, by omega⟩).IsHurwitzStable ↔
      T ⟨Ny - 1, by omega⟩ ⟨Ny - 1, by omega⟩ < 0 := by
    intro hodd
    let k : Fin ((Ny + 1) / 2) := ⟨Ny / 2, by omega⟩
    let e1 : Fin 1 ≃ {i : Fin Ny // Matrix.schurPairBlock Ny i = k} :=
      { toFun := fun _ ↦ ⟨⟨Ny - 1, by omega⟩, by
          ext; simp [Matrix.schurPairBlock_val, k]; omega⟩
        invFun := fun _ ↦ 0
        left_inv := fun r ↦ (Fin.eq_zero r).symm
        right_inv := fun ⟨i, hi⟩ ↦ by
          have hi_div : i.1 / 2 = Ny / 2 := by
            simpa [Fin.ext_iff, Matrix.schurPairBlock_val, k] using hi
          have hi_lt := i.2
          ext; dsimp; omega }
    have hre : Matrix.reindex e1.symm e1.symm
        (T.diagFiberBlock (Matrix.schurPairBlock Ny) (Matrix.schurPairBlock Ny) k) =
        Matrix.diagonal (fun _ : Fin 1 ↦ T ⟨Ny - 1, by omega⟩ ⟨Ny - 1, by omega⟩) := by
      ext r c
      fin_cases r; fin_cases c
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagFiberBlock_apply, e1]
    have hcp := Matrix.charpoly_reindex e1.symm
      (T.diagFiberBlock (Matrix.schurPairBlock Ny) (Matrix.schurPairBlock Ny) k)
    rw [hre] at hcp
    have h1 : (T.diagFiberBlock (Matrix.schurPairBlock Ny) (Matrix.schurPairBlock Ny)
        k).IsHurwitzStable ↔
        (Matrix.diagonal (fun _ : Fin 1 ↦
          T ⟨Ny - 1, by omega⟩ ⟨Ny - 1, by omega⟩)).IsHurwitzStable := by
      simp only [Matrix.isHurwitzStable_iff, ← hcp]
    rw [h1, Matrix.isHurwitzStable_diagonal_iff]
    simp
  constructor
  · intro hall
    refine ⟨fun b ↦ (hpair_iff b).mp (hall ⟨b.1, by omega⟩),
      fun hodd ↦ (htail_iff hodd).mp (hall ⟨Ny / 2, by omega⟩)⟩
  · rintro ⟨hpairs, htail⟩ k
    by_cases hk : k.1 < Ny / 2
    · exact (hpair_iff ⟨k.1, hk⟩).mpr (hpairs ⟨k.1, hk⟩)
    · have hk_eq : k.1 = Ny / 2 ∧ Ny % 2 = 1 := by have := k.2; omega
      have hk_fin : k = ⟨Ny / 2, by omega⟩ := Fin.ext hk_eq.1
      rw [hk_fin]
      exact (htail_iff hk_eq.2).mpr (htail hk_eq.2)

/-- **Negative Schur Form Soundness (Theorem 3.9 Forward Direction)**: for every parameter tuple
`p : NegativeSchurParams Ny`, `p.toMatrix` lies in `Matrix.IsCanonicalRealSchurForm` (hence in
`Matrix.IsRealSchurForm`) and is Hurwitz stable (`Matrix.IsHurwitzStable`). -/
theorem negativeSchurMatrix_isCanonical_and_hurwitz {Ny : ℕ} (p : NegativeSchurParams Ny) :
    p.toMatrix.IsCanonicalRealSchurForm ∧ p.toMatrix.IsRealSchurForm ∧
      p.toMatrix.IsHurwitzStable := by
  have hcan : p.toMatrix.IsCanonicalRealSchurForm := by
    rw [Matrix.isCanonicalRealSchurForm_iff, Matrix.isUpperBlockTriangularBy_iff]
    intro i j hlt
    rw [Fin.lt_def, Matrix.schurPairBlock_val, Matrix.schurPairBlock_val] at hlt
    simp only [NegativeSchurParams.toMatrix, Matrix.of_apply]
    have hnot_lt : ¬ i.1 / 2 < j.1 / 2 := by omega
    have hnot_eq : ¬ i.1 / 2 = j.1 / 2 := by omega
    simp [hnot_lt, hnot_eq]
  refine ⟨hcan, hcan.isRealSchurForm,
    (isHurwitzStable_iff_blocks_of_isCanonicalRealSchurForm hcan).mpr ⟨fun b ↦ ?_, fun hodd ↦ ?_⟩⟩
  · have hblk : (Matrix.of fun (r c : Fin 2) ↦
        p.toMatrix ⟨2 * b.1 + r.1, by omega⟩ ⟨2 * b.1 + c.1, by omega⟩) =
        strictUnconstrainedBlinnBlock (p.diagBlocks b 0) (p.diagBlocks b 1)
          (p.diagBlocks b 2) (p.diagBlocks b 3) := by
      ext r c
      have hdiv_r : (2 * b.1 + r.1) / 2 = b.1 := by omega
      have hdiv_c : (2 * b.1 + c.1) / 2 = b.1 := by omega
      simp only [Matrix.of_apply, NegativeSchurParams.toMatrix, hdiv_r, hdiv_c, lt_irrefl,
        ↓reduceIte, b.2, ↓reduceDIte]
      have hr2 : (⟨(2 * b.1 + r.1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = r := by ext; dsimp; omega
      have hc2 : (⟨(2 * b.1 + c.1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = c := by ext; dsimp; omega
      rw [hr2, hc2]
    rw [hblk]
    exact (strictUnconstrainedBlinnBlock_isHurwitzStable_and_smooth.1 _ _ _ _).2
  · have hdiv : (Ny - 1) / 2 = Ny / 2 := by omega
    simp only [NegativeSchurParams.toMatrix, Matrix.of_apply, hdiv, lt_irrefl, ↓reduceIte,
      ↓reduceDIte]
    exact neg_lt_zero.mpr (Real.exp_pos _)

/-- **Surjectivity of `NegativeSchurParams.toMatrix` (Theorem 3.9 Converse Direction)**:
every Hurwitz-stable canonical real Schur matrix $T \in \mathrm{Matrix}\,(\mathrm{Fin}\,N_y)\,
(\mathrm{Fin}\,N_y)\,\mathbb{R}$ equals `p.toMatrix` for some unconstrained parameter tuple
`p : NegativeSchurParams Ny`. -/
theorem surjective_negativeSchurMatrix_canonicalHurwitz {Ny : ℕ}
    {T : Matrix (Fin Ny) (Fin Ny) ℝ} (hcan : T.IsCanonicalRealSchurForm)
    (hhurw : T.IsHurwitzStable) :
    ∃ p : NegativeSchurParams Ny, p.toMatrix = T := by
  obtain ⟨hpairs, htail⟩ :=
    (isHurwitzStable_iff_blocks_of_isCanonicalRealSchurForm hcan).mp hhurw
  have hpair_ex : ∀ b : Fin (Ny / 2),
      ∃ q : Fin 4 → ℝ, strictUnconstrainedBlinnBlock (q 0) (q 1) (q 2) (q 3) =
        Matrix.of fun (r c : Fin 2) ↦
          T ⟨2 * b.1 + r.1, by omega⟩ ⟨2 * b.1 + c.1, by omega⟩ := by
    intro b
    obtain ⟨Rbar, rbar, θbar, φbar, heq⟩ :=
      exists_strictUnconstrainedBlinnBlock_of_isHurwitzStable (hpairs b)
    exact ⟨![Rbar, rbar, θbar, φbar], heq⟩
  choose diagB hdiagB using hpair_ex
  let tailVal : ℝ :=
    if hodd : Ny % 2 = 1 then
      Real.log (-T ⟨Ny - 1, by omega⟩ ⟨Ny - 1, by omega⟩)
    else 0
  have htail_eq : ∀ (hodd : Ny % 2 = 1),
      -Real.exp tailVal = T ⟨Ny - 1, by omega⟩ ⟨Ny - 1, by omega⟩ := by
    intro hodd
    have hT_neg := htail hodd
    dsimp [tailVal]
    simp only [hodd, ↓reduceDIte]
    rw [Real.exp_log (neg_pos.mpr hT_neg), neg_neg]
  have hup := Matrix.isUpperBlockTriangularBy_iff.mp (Matrix.isCanonicalRealSchurForm_iff.mp hcan)
  refine ⟨⟨diagB, tailVal, fun i j ↦ T i j⟩, ?_⟩
  ext i j
  simp only [NegativeSchurParams.toMatrix, Matrix.of_apply]
  by_cases hlt : i.1 / 2 < j.1 / 2
  · rw [ite_eq_left hlt]
  · rw [ite_eq_right hlt]
    by_cases heq : i.1 / 2 = j.1 / 2
    · rw [ite_eq_left heq]
      by_cases hpair : i.1 / 2 < Ny / 2
      · rw [dite_eq_left hpair]
        let b : Fin (Ny / 2) := ⟨i.1 / 2, hpair⟩
        let r_loc : Fin 2 := ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩
        let c_loc : Fin 2 := ⟨j.1 % 2, Nat.mod_lt _ two_pos⟩
        have hb := congrFun (congrFun (hdiagB b) r_loc) c_loc
        simp only [Matrix.of_apply] at hb
        have hi_eq : (⟨2 * b.1 + r_loc.1, by omega⟩ : Fin Ny) = i := by
          ext; dsimp [b, r_loc]; omega
        have hj_eq : (⟨2 * b.1 + c_loc.1, by omega⟩ : Fin Ny) = j := by
          ext; dsimp [b, c_loc]; omega
        rw [hi_eq, hj_eq] at hb
        exact hb
      · rw [dite_eq_right hpair]
        have hi_lt := i.2; have hj_lt := j.2
        have hodd : Ny % 2 = 1 := by omega
        have hi_last : i = ⟨Ny - 1, by omega⟩ := by ext; dsimp; omega
        have hj_last : j = ⟨Ny - 1, by omega⟩ := by ext; dsimp; omega
        rw [hi_last, hj_last, htail_eq hodd]
    · rw [ite_eq_right heq]
      have hgt : Matrix.schurPairBlock Ny j < Matrix.schurPairBlock Ny i := by
        rw [Fin.lt_def, Matrix.schurPairBlock_val, Matrix.schurPairBlock_val]; omega
      exact (hup i j hgt).symm

/-- **$N_y = 3$ Block-Order Note**: $T = \mathrm{diag}(-1, \begin{psmallmatrix} -1 & 1 \\ -1 &
-1 \end{psmallmatrix})$ is Hurwitz stable and in `Matrix.IsRealSchurForm` (with block sizes $(1,
2)$), yet is not in the range of `NegativeSchurParams.toMatrix` (which fixes block sizes $(2, 1)$),
while still being orthogonally conjugate to the range of `NegativeSchurParams.toMatrix`. -/
theorem erratum_thm_negativeSchur_fin3_block_order :
    ∃ T : Matrix (Fin 3) (Fin 3) ℝ,
      T.IsRealSchurForm ∧ T.IsHurwitzStable ∧
      (∀ p : NegativeSchurParams 3, p.toMatrix ≠ T) ∧
      (∃ Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∃ p : NegativeSchurParams 3,
        Qᵀ * T * Q = p.toMatrix) := by
  let T : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![-1, 0, 0], ![0, -1, 1], ![0, -1, -1]]
  have hT_schur : T.IsRealSchurForm := by
    let blk : Fin 3 → Fin 2 := ![0, 1, 1]
    rw [Matrix.isRealSchurForm_iff]
    refine ⟨2, blk, Matrix.isRealSchurBlockGrouping_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [blk] at hij ⊢
    · intro a
      rw [Fintype.card_subtype]
      fin_cases a <;> decide
    · rw [Matrix.isUpperBlockTriangularBy_iff]
      intro i j hlt
      fin_cases i <;> fin_cases j <;> simp [T, blk] at hlt ⊢
  have hT_hurw : T.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_three_iff_entries]
    simp [T, Matrix.trace_fin_three, Matrix.det_fin_three]
    norm_num
  refine ⟨T, hT_schur, hT_hurw, fun p hp ↦ ?_, ?_⟩
  · have h21 : p.toMatrix 2 1 = 0 := by
      have hup := Matrix.isUpperBlockTriangularBy_iff.mp
        (Matrix.isCanonicalRealSchurForm_iff.mp
          (negativeSchurMatrix_isCanonical_and_hurwitz p).1)
      have hlt12 : Matrix.schurPairBlock 3 1 < Matrix.schurPairBlock 3 2 := by
        rw [Fin.lt_def, Matrix.schurPairBlock_val, Matrix.schurPairBlock_val]
        decide
      exact hup 2 1 hlt12
    have hT21 : T 2 1 = -1 := rfl
    rw [hp, hT21] at h21
    norm_num at h21
  · obtain ⟨Q, hQ, _, hcan, _, _⟩ := Matrix.exists_canonicalRealSchurForm T
    have hQ_mul : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
    have hchar : (Qᵀ * T * Q).charpoly = T.charpoly := by
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQ_mul, Matrix.one_mul]
    have hconj_hurw : (Qᵀ * T * Q).IsHurwitzStable := by
      rw [Matrix.isHurwitzStable_iff, hchar, ← Matrix.isHurwitzStable_iff]
      exact hT_hurw
    obtain ⟨p, hp⟩ := surjective_negativeSchurMatrix_canonicalHurwitz hcan hconj_hurw
    exact ⟨Q, hQ, p, hp.symm⟩

/-- Flattens a flat parameter vector $v \in \mathbb{R}^{(N_y/2)\cdot 4 + 1 + N_y^2}$ into
`NegativeSchurParams Ny`. -/
def NegativeSchurParams.ofFlatVec (Ny : ℕ)
    (v : EuclideanSpace ℝ (Fin ((Ny / 2) * 4 + 1 + Ny * Ny))) : NegativeSchurParams Ny where
  diagBlocks b r := v.ofLp ⟨b.1 * 4 + r.1, by omega⟩
  tailParam := v.ofLp ⟨(Ny / 2) * 4, by omega⟩
  upperEntries i j := v.ofLp ⟨(Ny / 2) * 4 + 1 + (i.1 * Ny + j.1), by
    have hi := i.2; have hj := j.2
    have h1 : i.1 * Ny + j.1 < (i.1 + 1) * Ny := by ring_nf; omega
    have h2 : (i.1 + 1) * Ny ≤ Ny * Ny := Nat.mul_le_mul_right Ny hi
    omega⟩

/-- Encodes `NegativeSchurParams Ny` into its canonical flat parameter vector in
$\mathbb{R}^{(N_y/2)\cdot 4 + 1 + N_y^2}$. -/
def NegativeSchurParams.toFlatVec {Ny : ℕ} (p : NegativeSchurParams Ny) :
    EuclideanSpace ℝ (Fin ((Ny / 2) * 4 + 1 + Ny * Ny)) :=
  WithLp.toLp 2 fun idx ↦
    if h1 : idx.1 < (Ny / 2) * 4 then
      p.diagBlocks ⟨idx.1 / 4, by omega⟩ ⟨idx.1 % 4, Nat.mod_lt _ (by decide)⟩
    else if idx.1 = (Ny / 2) * 4 then
      p.tailParam
    else
      let rem := idx.1 - ((Ny / 2) * 4 + 1)
      if hrem : rem / Ny < Ny ∧ rem % Ny < Ny then
        p.upperEntries ⟨rem / Ny, hrem.1⟩ ⟨rem % Ny, hrem.2⟩
      else 0

private lemma ofFlatVec_toFlatVec {Ny : ℕ} (p : NegativeSchurParams Ny) :
    (NegativeSchurParams.ofFlatVec Ny p.toFlatVec).toMatrix = p.toMatrix := by
  ext i j
  have hdiag : ∀ (b : Fin (Ny / 2)) (r : Fin 4),
      (NegativeSchurParams.ofFlatVec Ny p.toFlatVec).diagBlocks b r = p.diagBlocks b r := by
    intro b r
    simp only [NegativeSchurParams.ofFlatVec, NegativeSchurParams.toFlatVec, WithLp.ofLp_toLp]
    have hlt : b.1 * 4 + r.1 < (Ny / 2) * 4 := by omega
    simp only [hlt, ↓reduceDIte]
    have hdiv : (b.1 * 4 + r.1) / 4 = b.1 := by omega
    have hmod : (b.1 * 4 + r.1) % 4 = r.1 := by omega
    have hb_eq : (⟨(b.1 * 4 + r.1) / 4, by omega⟩ : Fin (Ny / 2)) = b :=
      Fin.ext (by dsimp only; exact hdiv)
    have hr_eq : (⟨(b.1 * 4 + r.1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = r :=
      Fin.ext (by dsimp only; exact hmod)
    rw [hb_eq, hr_eq]
  have htail : (NegativeSchurParams.ofFlatVec Ny p.toFlatVec).tailParam = p.tailParam := by
    simp [NegativeSchurParams.ofFlatVec, NegativeSchurParams.toFlatVec]
  have hup : ∀ a c : Fin Ny,
      (NegativeSchurParams.ofFlatVec Ny p.toFlatVec).upperEntries a c = p.upperEntries a c := by
    intro a c
    have hNy_pos : 0 < Ny := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 a
    simp only [NegativeSchurParams.ofFlatVec, NegativeSchurParams.toFlatVec, WithLp.ofLp_toLp]
    have hnot1 : ¬ (Ny / 2) * 4 + 1 + (a.1 * Ny + c.1) < (Ny / 2) * 4 := by omega
    have hnot2 : ¬ (Ny / 2) * 4 + 1 + (a.1 * Ny + c.1) = (Ny / 2) * 4 := by omega
    have hsub : (Ny / 2) * 4 + 1 + (a.1 * Ny + c.1) - ((Ny / 2) * 4 + 1) = a.1 * Ny + c.1 := by
      omega
    have hdiv : (a.1 * Ny + c.1) / Ny = a.1 := by
      rw [mul_comm a.1 Ny, Nat.mul_add_div hNy_pos, Nat.div_eq_of_lt c.2, add_zero]
    have hmod : (a.1 * Ny + c.1) % Ny = c.1 := by
      rw [mul_comm a.1 Ny, Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
    have hrem_ok : ((Ny / 2) * 4 + 1 + (a.1 * Ny + c.1) - ((Ny / 2) * 4 + 1)) / Ny < Ny ∧
        ((Ny / 2) * 4 + 1 + (a.1 * Ny + c.1) - ((Ny / 2) * 4 + 1)) % Ny < Ny := by
      rw [hsub, hdiv, hmod]
      exact ⟨a.2, c.2⟩
    rw [dite_eq_right hnot1, ite_eq_right hnot2, dite_eq_left hrem_ok]
    have ha_eq : (⟨((Ny / 2) * 4 + 1 + (a.1 * Ny + c.1) - ((Ny / 2) * 4 + 1)) / Ny,
        hrem_ok.1⟩ : Fin Ny) = a := Fin.ext (by dsimp only; rw [hsub, hdiv])
    have hc_eq : (⟨((Ny / 2) * 4 + 1 + (a.1 * Ny + c.1) - ((Ny / 2) * 4 + 1)) % Ny,
        hrem_ok.2⟩ : Fin Ny) = c := Fin.ext (by dsimp only; rw [hsub, hmod])
    rw [ha_eq, hc_eq]
  simp only [NegativeSchurParams.toMatrix, Matrix.of_apply, hdiag, htail, hup]

private lemma continuous_ofFlatVec_toMatrix_entry (Ny : ℕ) (i j : Fin Ny) :
    Continuous (fun v : EuclideanSpace ℝ (Fin ((Ny / 2) * 4 + 1 + Ny * Ny)) ↦
      (NegativeSchurParams.ofFlatVec Ny v).toMatrix i j) := by
  have coord_cont : ∀ k : Fin ((Ny / 2) * 4 + 1 + Ny * Ny),
      Continuous (fun v : EuclideanSpace ℝ (Fin ((Ny / 2) * 4 + 1 + Ny * Ny)) ↦ v.ofLp k) :=
    fun k ↦ (continuous_apply k).comp (PiLp.continuous_ofLp 2 _)
  simp only [NegativeSchurParams.toMatrix, Matrix.of_apply]
  split_ifs with hlt heq hpair
  · exact coord_cont _
  · let b : Fin (Ny / 2) := ⟨i.1 / 2, hpair⟩
    let r_loc : Fin 2 := ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩
    let c_loc : Fin 2 := ⟨j.1 % 2, Nat.mod_lt _ two_pos⟩
    have h4 : Continuous (fun v : EuclideanSpace ℝ (Fin ((Ny / 2) * 4 + 1 + Ny * Ny)) ↦
        fun r : Fin 4 ↦ (NegativeSchurParams.ofFlatVec Ny v).diagBlocks b r) :=
      continuous_pi fun r ↦ coord_cont _
    exact (strictUnconstrainedBlinnBlock_isHurwitzStable_and_smooth.2 r_loc c_loc).continuous.comp
      h4
  · exact (Real.continuous_exp.comp (coord_cont _)).neg
  · exact continuous_const

/-- **State-Dependent Negative Schur Form Network Universal Approximation**: for any compact slow
domain $K \subseteq \mathbb{R}^{N_x}$, tolerance $\varepsilon > 0$, and continuous parameter field
$p : \mathbb{R}^{N_x} \to \mathrm{NegativeSchurParams}\,N_y$ on $K$, there exist a positive hidden
width $M > 0$ and single-hidden-layer $\tanh$-MLP parameters $\theta$ such that the decoded negative
Schur network $T_{\mathrm{MLP}}(x)$ is in `Matrix.IsCanonicalRealSchurForm` and Hurwitz stable at
**every** $x \in \mathbb{R}^{N_x}$, and satisfies
$|T_{\mathrm{MLP}}(x)_{i,j} - (p(x).\mathrm{toMatrix})_{i,j}| < \varepsilon$ uniformly for all
$x \in K$ and $i, j \in \mathrm{Fin}\,N_y$. -/
theorem exists_negativeSchur_mlp_approx {Nx Ny : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin Nx))} (hK : IsCompact K)
    {p : EuclideanSpace ℝ (Fin Nx) → NegativeSchurParams Ny}
    (hp_cont : ContinuousOn (fun x ↦ (p x).toFlatVec) K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (_ : 0 < M)
      (θ : (ShallowNetwork.singleHiddenLayerSpec Nx M
        ((Ny / 2) * 4 + 1 + Ny * Ny) Real.tanh).Parameters),
      let T_mlp := fun x : EuclideanSpace ℝ (Fin Nx) ↦
        (NegativeSchurParams.ofFlatVec Ny
          (WithLp.toLp 2 ((ShallowNetwork.singleHiddenLayerSpec Nx M
            ((Ny / 2) * 4 + 1 + Ny * Ny) Real.tanh).realize θ x.ofLp))).toMatrix
      (∀ x : EuclideanSpace ℝ (Fin Nx),
        (T_mlp x).IsCanonicalRealSchurForm ∧ (T_mlp x).IsHurwitzStable) ∧
      (∀ x ∈ K, ∀ i j : Fin Ny, |T_mlp x i j - (p x).toMatrix i j| < ε) := by
  by_cases hKne : K.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨1, Nat.one_pos, 0, fun x ↦ ?_, fun x hx ↦ by rw [hKne] at hx; exact False.elim hx⟩
    have h := negativeSchurMatrix_isCanonical_and_hurwitz
      (NegativeSchurParams.ofFlatVec Ny (WithLp.toLp 2
        ((ShallowNetwork.singleHiddenLayerSpec Nx 1 _ Real.tanh).realize 0 x.ofLp)))
    exact ⟨h.1, h.2.2⟩
  let d_p := (Ny / 2) * 4 + 1 + Ny * Ny
  let imgK := (fun x ↦ (p x).toFlatVec) '' K
  have himg_comp : IsCompact imgK := hK.image_of_continuousOn hp_cont
  obtain ⟨R₀, himg_sub⟩ := himg_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d_p))
  let Bbig := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d_p)) (max R₀ 0 + 1)
  have hBbig_comp : IsCompact Bbig := ProperSpace.isCompact_closedBall 0 _
  have hunif : ∀ p_ij : Fin Ny × Fin Ny,
      UniformContinuousOn (fun v : EuclideanSpace ℝ (Fin d_p) ↦
        (NegativeSchurParams.ofFlatVec Ny v).toMatrix p_ij.1 p_ij.2) Bbig :=
    fun ⟨i, j⟩ ↦ hBbig_comp.uniformContinuousOn_of_continuous
      (continuous_ofFlatVec_toMatrix_entry Ny i j).continuousOn
  have hδ_ij : ∀ p_ij : Fin Ny × Fin Ny, ∃ δ > 0,
      ∀ u ∈ Bbig, ∀ v ∈ Bbig, dist u v < δ →
        |(NegativeSchurParams.ofFlatVec Ny u).toMatrix p_ij.1 p_ij.2 -
          (NegativeSchurParams.ofFlatVec Ny v).toMatrix p_ij.1 p_ij.2| < ε := by
    intro p_ij
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp (hunif p_ij) ε hε
    exact ⟨δ, hδ, fun u hu v hv huv ↦ by simpa [Real.dist_eq] using h u hu v hv huv⟩
  choose δ_fn hδ_pos hδ_spec using hδ_ij
  have hmin_ex : ∃ δ_all : ℝ, 0 < δ_all ∧ δ_all ≤ 1 ∧
      ∀ p_ij : Fin Ny × Fin Ny, δ_all ≤ δ_fn p_ij := by
    classical
    by_cases hemp : IsEmpty (Fin Ny × Fin Ny)
    · exact ⟨1 / 2, by norm_num, by norm_num, fun p_ij ↦ hemp.elim p_ij⟩
    · have _ : Nonempty (Fin Ny × Fin Ny) := not_isEmpty_iff.mp hemp
      have hne_univ : (Finset.univ : Finset (Fin Ny × Fin Ny)).Nonempty := Finset.univ_nonempty
      let m := Finset.univ.inf' hne_univ δ_fn
      have hm_pos : 0 < m := (Finset.lt_inf'_iff hne_univ).mpr fun q _ ↦ hδ_pos q
      exact ⟨min m 1, lt_min hm_pos one_pos, min_le_right _ _,
        fun q ↦ (min_le_left _ _).trans (Finset.inf'_le δ_fn (Finset.mem_univ q))⟩
  obtain ⟨δ_all, hδ_all_pos, hδ_le1, hδ_le_fn⟩ := hmin_ex
  let f_target : C(K, EuclideanSpace ℝ (Fin d_p)) :=
    ⟨fun x : K ↦ (p x.1).toFlatVec, hp_cont.comp_continuous continuous_subtype_val fun x ↦ x.2⟩
  obtain ⟨M, hM, θ, hpt, -, -⟩ :=
    ShallowNetwork.exists_mlp_realize_sub_lt_of_continuous_not_polynomial
      ShallowNetwork.contDiff_tanh.continuous not_polynomial_tanh hK f_target hδ_all_pos
  refine ⟨M, hM, θ, fun x ↦ ?_, fun x hx i j ↦ ?_⟩
  · have h := negativeSchurMatrix_isCanonical_and_hurwitz
      (NegativeSchurParams.ofFlatVec Ny (WithLp.toLp 2
        ((ShallowNetwork.singleHiddenLayerSpec Nx M d_p Real.tanh).realize θ x.ofLp)))
    exact ⟨h.1, h.2.2⟩
  · let v_mlp : EuclideanSpace ℝ (Fin d_p) := WithLp.toLp 2
      ((ShallowNetwork.singleHiddenLayerSpec Nx M d_p Real.tanh).realize θ x.ofLp)
    have herr : ‖v_mlp - (p x).toFlatVec‖ < δ_all := hpt ⟨x, hx⟩
    have hp_mem_R₀ : (p x).toFlatVec ∈ Metric.closedBall 0 R₀ := himg_sub ⟨x, hx, rfl⟩
    have hp_norm : ‖(p x).toFlatVec‖ ≤ max R₀ 0 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hp_mem_R₀
      exact hp_mem_R₀.trans (le_max_left _ _)
    have hp_Bbig : (p x).toFlatVec ∈ Bbig := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hv_Bbig : v_mlp ∈ Bbig := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri := norm_add_le (v_mlp - (p x).toFlatVec) (p x).toFlatVec
      rw [sub_add_cancel] at htri
      linarith
    rw [← ofFlatVec_toFlatVec (p x)]
    exact hδ_spec (i, j) v_mlp hv_Bbig (p x).toFlatVec hp_Bbig
      (by rw [dist_eq_norm]; exact herr.trans_le (hδ_le_fn (i, j)))

end NegativeSchurNetwork

/-! ### 3. Section 3.3: The Low-Rank Bilinear Map Network -/

section LowRankBilinearNetwork

/-- Rank-$R$ bilinear form network (`\label{eq:lowrank}`, Definition 3.10):
$B(x, y) = \sum_{r=1}^{R} (C^{(r)} x) \odot (D^{(r)} y)$ for factor matrices
$C^{(r)} \in \mathbb{R}^{N_z \times N_x}$ and $D^{(r)} \in \mathbb{R}^{N_z \times N_y}$. -/
structure LowRankBilinearNet (Nx Ny Nz R : ℕ) where
  /-- Left factor matrices $C^{(r)} \in \mathbb{R}^{N_z \times N_x}$. -/
  C : Fin R → Matrix (Fin Nz) (Fin Nx) ℝ
  /-- Right factor matrices $D^{(r)} \in \mathbb{R}^{N_z \times N_y}$. -/
  D : Fin R → Matrix (Fin Nz) (Fin Ny) ℝ

/-- Evaluates a `LowRankBilinearNet` via the Hadamard product $\sum_r (C^{(r)} x) \odot (D^{(r)}
y)$ (`\label{eq:lowrank}`, eq. 3.14). -/
def LowRankBilinearNet.eval {Nx Ny Nz R : ℕ} (net : LowRankBilinearNet Nx Ny Nz R)
    (x : EuclideanSpace ℝ (Fin Nx)) (y : EuclideanSpace ℝ (Fin Ny)) :
    EuclideanSpace ℝ (Fin Nz) :=
  WithLp.toLp 2 fun i ↦ ∑ r : Fin R, (net.C r *ᵥ x.ofLp) i * (net.D r *ᵥ y.ofLp) i

/-- The $i$-th coordinate slice matrix $B_i = \sum_{r=1}^R (C^{(r)}_{i,\cdot})^{\mathsf{T}}
D^{(r)}_{i,\cdot} \in \mathbb{R}^{N_x \times N_y}$ of `net`. -/
def LowRankBilinearNet.sliceMatrix {Nx Ny Nz R : ℕ} (net : LowRankBilinearNet Nx Ny Nz R)
    (i : Fin Nz) : Matrix (Fin Nx) (Fin Ny) ℝ :=
  Matrix.of fun j k ↦ ∑ r : Fin R, net.C r i j * net.D r i k

/-- Coordinate identity $(B(x, y))_i = x^{\mathsf{T}} B_i y$ (`main.tex:1236–1246`). -/
theorem LowRankBilinearNet.eval_apply_eq_dotProduct_sliceMatrix {Nx Ny Nz R : ℕ}
    (net : LowRankBilinearNet Nx Ny Nz R) (x : EuclideanSpace ℝ (Fin Nx))
    (y : EuclideanSpace ℝ (Fin Ny)) (i : Fin Nz) :
    (net.eval x y).ofLp i = dotProduct x.ofLp (net.sliceMatrix i *ᵥ y.ofLp) := by
  simp only [LowRankBilinearNet.eval, WithLp.ofLp_toLp, LowRankBilinearNet.sliceMatrix,
    Matrix.mulVec, dotProduct, Matrix.of_apply]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- Continuous bilinear map `EuclideanSpace ℝ (Fin Nx) →L[ℝ] EuclideanSpace ℝ (Fin Ny) →L[ℝ]
EuclideanSpace ℝ (Fin Nz)` realized by `net`. -/
noncomputable def LowRankBilinearNet.toCLM {Nx Ny Nz R : ℕ}
    (net : LowRankBilinearNet Nx Ny Nz R) :
    EuclideanSpace ℝ (Fin Nx) →L[ℝ] EuclideanSpace ℝ (Fin Ny) →L[ℝ]
      EuclideanSpace ℝ (Fin Nz) :=
  ∑ i : Fin Nz,
    (∑ j : Fin Nx,
      (∑ k : Fin Ny,
        ((net.sliceMatrix i j k) •
          ContinuousLinearMap.smulRight (EuclideanSpace.proj j)
            (ContinuousLinearMap.smulRight (EuclideanSpace.proj k)
              (EuclideanSpace.single i 1)) :
          EuclideanSpace ℝ (Fin Nx) →L[ℝ] EuclideanSpace ℝ (Fin Ny) →L[ℝ]
            EuclideanSpace ℝ (Fin Nz)) :
        EuclideanSpace ℝ (Fin Nx) →L[ℝ] EuclideanSpace ℝ (Fin Ny) →L[ℝ]
          EuclideanSpace ℝ (Fin Nz)))

/-- `net.toCLM x y` agrees identically with `net.eval x y`. -/
@[simp]
theorem LowRankBilinearNet.toCLM_apply {Nx Ny Nz R : ℕ}
    (net : LowRankBilinearNet Nx Ny Nz R)
    (x : EuclideanSpace ℝ (Fin Nx)) (y : EuclideanSpace ℝ (Fin Ny)) :
    net.toCLM x y = net.eval x y := by
  ext i
  rw [net.eval_apply_eq_dotProduct_sliceMatrix]
  simp only [LowRankBilinearNet.toCLM, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : (EuclideanSpace.single i (1 : ℝ)).ofLp i = 1 := by simp
    rw [h1]; simp [EuclideanSpace.proj]; ring
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    have h0 : (EuclideanSpace.single i' (1 : ℝ)).ofLp i = 0 := by simp [hi'.symm]
    rw [h0, mul_zero, mul_zero, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- Extracts the $i$-th tensor slice matrix $\tilde{B}_i \in \mathbb{R}^{N_x \times N_y}$ of a
continuous bilinear map $\tilde{B} : \mathbb{R}^{N_x} \to_L \mathbb{R}^{N_y} \to_L \mathbb{R}^{N_z}$
(`main.tex:1210–1212`). -/
noncomputable def bilinearSliceMatrix {Nx Ny Nz : ℕ}
    (Btilde : EuclideanSpace ℝ (Fin Nx) →L[ℝ] EuclideanSpace ℝ (Fin Ny) →L[ℝ]
      EuclideanSpace ℝ (Fin Nz))
    (i : Fin Nz) : Matrix (Fin Nx) (Fin Ny) ℝ :=
  Matrix.of fun j k ↦ (Btilde (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)).ofLp i

/-- Bilinear tensor slice expansion: $(\tilde{B}(x, y))_i = x^{\mathsf{T}} \tilde{B}_i y$. -/
theorem apply_eq_dotProduct_bilinearSliceMatrix {Nx Ny Nz : ℕ}
    (Btilde : EuclideanSpace ℝ (Fin Nx) →L[ℝ] EuclideanSpace ℝ (Fin Ny) →L[ℝ]
      EuclideanSpace ℝ (Fin Nz))
    (x : EuclideanSpace ℝ (Fin Nx)) (y : EuclideanSpace ℝ (Fin Ny)) (i : Fin Nz) :
    (Btilde x y).ofLp i = dotProduct x.ofLp (bilinearSliceMatrix Btilde i *ᵥ y.ofLp) := by
  have hx : x = ∑ j : Fin Nx, x.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext j; simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
  have hy : y = ∑ k : Fin Ny, y.ofLp k • EuclideanSpace.single k (1 : ℝ) := by
    ext k; simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
  conv_lhs => rw [hx, map_sum, sum_apply]
  simp only [map_smul, smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, dotProduct, mulVec, bilinearSliceMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [hy, map_sum]
  simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Low-Rank Bilinear Map SVD Approximation and Exact Spectral Error (Theorem 3.11)**:
for any continuous bilinear map $\tilde{B} : \mathbb{R}^{N_x} \to_L \mathbb{R}^{N_y} \to_L
\mathbb{R}^{N_z}$ and any rank $R \le \min(N_x, N_y)$, there exists `net : LowRankBilinearNet Nx Ny
Nz R` whose $i$-th slice matrix satisfies the exact Eckart–Young spectral error formula
$\|B_i - \tilde{B}_i\|_2 = \sigma_i^{(R+1)}$ (`(toEuclideanLin (bilinearSliceMatrix Btilde
i)).singularValues R`) and the pointwise bilinear error bound
$|(B(x, y))_i - (\tilde{B}(x, y))_i| \le \sigma_i^{(R+1)} \|x\| \|y\|$. -/
theorem lowRankBilinearNet_svd_approx {Nx Ny Nz R : ℕ} (hR : R ≤ min Nx Ny)
    (Btilde : EuclideanSpace ℝ (Fin Nx) →L[ℝ] EuclideanSpace ℝ (Fin Ny) →L[ℝ]
      EuclideanSpace ℝ (Fin Nz)) :
    ∃ net : LowRankBilinearNet Nx Ny Nz R,
      (∀ i : Fin Nz,
        (open scoped Matrix.Norms.L2Operator in
          ‖net.sliceMatrix i - bilinearSliceMatrix Btilde i‖ =
            (Matrix.toEuclideanLin (bilinearSliceMatrix Btilde i)).singularValues R)) ∧
      (∀ (x : EuclideanSpace ℝ (Fin Nx)) (y : EuclideanSpace ℝ (Fin Ny)) (i : Fin Nz),
        |(net.eval x y).ofLp i - (Btilde x y).ofLp i| ≤
          (Matrix.toEuclideanLin (bilinearSliceMatrix Btilde i)).singularValues R * ‖x‖ * ‖y‖) := by
  let M_trunc (i : Fin Nz) : Matrix (Fin Nx) (Fin Ny) ℝ :=
    (bilinearSliceMatrix Btilde i).truncatedSVD R
  let svd_trunc (i : Fin Nz) : Matrix.CompactSVD Nx Ny (min Nx Ny) :=
    Matrix.canonicalThinSVD (M_trunc i)
  have hs_zero : ∀ (i : Fin Nz) (k : Fin (min Nx Ny)), R ≤ k.1 → (svd_trunc i).s k = 0 := by
    intro i k hk
    have hord : (svd_trunc i).IsOrderedThinSVD (M_trunc i) :=
      Matrix.isOrderedThinSVD_canonicalThinSVD (M_trunc i)
    have hnn : 0 ≤ (svd_trunc i).s k := hord.1.2.2.1 k
    by_contra hne
    have hpos : 0 < (svd_trunc i).s k := lt_of_le_of_ne hnn (Ne.symm hne)
    have hlt_rk : k.1 < (M_trunc i).rank :=
      (hord.singularValues_pos_iff_lt_rank k).mp hpos
    have hrk_le : (M_trunc i).rank ≤ R := (bilinearSliceMatrix Btilde i).rank_truncatedSVD_le R
    omega
  let net : LowRankBilinearNet Nx Ny Nz R :=
    { C := fun r ↦ Matrix.of fun i j ↦
        (svd_trunc i).s (Fin.castLE hR r) * (svd_trunc i).U j (Fin.castLE hR r)
      D := fun r ↦ Matrix.of fun i k ↦
        (svd_trunc i).V k (Fin.castLE hR r) }
  have hslice_eq : ∀ i : Fin Nz, net.sliceMatrix i = M_trunc i := by
    intro i
    have hord := Matrix.isOrderedThinSVD_canonicalThinSVD (M_trunc i)
    rw [hord.1.2.2.2, Matrix.CompactSVD.eval_eq_sum_vecMulVec]
    ext j k
    simp only [LowRankBilinearNet.sliceMatrix, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, net, Matrix.of_apply]
    let emb : Fin R ↪ Fin (min Nx Ny) := ⟨Fin.castLE hR, Fin.castLE_injective hR⟩
    have hmap : ∑ r : Fin R, (svd_trunc i).s (emb r) * (svd_trunc i).U j (emb r) *
          (svd_trunc i).V k (emb r) =
        ∑ r ∈ Finset.univ.map emb,
          (svd_trunc i).s r * ((svd_trunc i).U j r * (svd_trunc i).V k r) := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    change ∑ r : Fin R, (svd_trunc i).s (emb r) * (svd_trunc i).U j (emb r) *
        (svd_trunc i).V k (emb r) = _
    rw [hmap]
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
    have hr_ge : R ≤ r.1 := by
      by_contra hlt
      push Not at hlt
      exact hr (Finset.mem_map.mpr ⟨⟨r.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [hs_zero i r hr_ge, zero_mul]
  refine ⟨net, fun i ↦ ?_, fun x y i ↦ ?_⟩
  · open scoped Matrix.Norms.L2Operator in
    rw [hslice_eq i, norm_sub_rev]
    exact (bilinearSliceMatrix Btilde i).l2_opNorm_sub_truncatedSVD R
  · open scoped Matrix.Norms.L2Operator in
    rw [net.eval_apply_eq_dotProduct_sliceMatrix, apply_eq_dotProduct_bilinearSliceMatrix,
      ← dotProduct_sub, ← sub_mulVec, hslice_eq i]
    let Diff := M_trunc i - bilinearSliceMatrix Btilde i
    have hop : ‖Diff‖ =
        (Matrix.toEuclideanLin (bilinearSliceMatrix Btilde i)).singularValues R := by
      dsimp [Diff]; rw [norm_sub_rev]
      exact (bilinearSliceMatrix Btilde i).l2_opNorm_sub_truncatedSVD R
    have hinner : dotProduct x.ofLp (Diff *ᵥ y.ofLp) =
        ⟪x, WithLp.toLp 2 (Diff *ᵥ y.ofLp)⟫ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hinner]
    calc |⟪x, WithLp.toLp 2 (Diff *ᵥ y.ofLp)⟫|
        ≤ ‖x‖ * ‖(WithLp.toLp 2 (Diff *ᵥ y.ofLp) : EuclideanSpace ℝ (Fin Nx))‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖Diff‖ * ‖y‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          simpa using Matrix.l2_opNorm_mulVec Diff y
      _ = (Matrix.toEuclideanLin (bilinearSliceMatrix Btilde i)).singularValues R * ‖x‖ * ‖y‖ := by
          rw [hop]; ring

/-- **Exact Full-Rank Representation at $R = \min(N_x, N_y)$**: every continuous bilinear map
$\tilde{B} : \mathbb{R}^{N_x} \to_L \mathbb{R}^{N_y} \to_L \mathbb{R}^{N_z}$ is represented
**identically** (`0` error) by a `LowRankBilinearNet Nx Ny Nz (min Nx Ny)`. -/
theorem lowRankBilinearNet_exact_of_min {Nx Ny Nz : ℕ}
    (Btilde : EuclideanSpace ℝ (Fin Nx) →L[ℝ] EuclideanSpace ℝ (Fin Ny) →L[ℝ]
      EuclideanSpace ℝ (Fin Nz)) :
    ∃ net : LowRankBilinearNet Nx Ny Nz (min Nx Ny),
      net.toCLM = Btilde ∧ ∀ x y, net.eval x y = Btilde x y := by
  obtain ⟨net, _, hpt⟩ := lowRankBilinearNet_svd_approx (le_refl (min Nx Ny)) Btilde
  have hzero : ∀ i : Fin Nz,
      (Matrix.toEuclideanLin (bilinearSliceMatrix Btilde i)).singularValues (min Nx Ny) = 0 := by
    intro i
    let L := Matrix.toEuclideanLin (bilinearSliceMatrix Btilde i)
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
    have hle_Nx : Module.finrank ℝ (LinearMap.range L) ≤ Nx := by
      simpa [finrank_euclideanSpace] using Submodule.finrank_le (LinearMap.range L)
    have hle_Ny : Module.finrank ℝ (LinearMap.range L) ≤ Ny := by
      simpa [finrank_euclideanSpace] using LinearMap.finrank_range_le L
    exact le_min hle_Nx hle_Ny
  have heval_eq : ∀ x y, net.eval x y = Btilde x y := by
    intro x y; ext i
    have h := hpt x y i
    rw [hzero i, zero_mul, zero_mul, abs_nonpos_iff, sub_eq_zero] at h
    exact h
  refine ⟨net, ?_, heval_eq⟩
  ext x y i
  rw [net.toCLM_apply, heval_eq]

/-- Decodes a flat parameter vector in $\mathbb{R}^{R N_z N_x + R N_z N_y}$ into a
`LowRankBilinearNet Nx Ny Nz R`. -/
def LowRankBilinearNet.ofFlatVec (Nx Ny Nz R : ℕ)
    (v : EuclideanSpace ℝ (Fin (R * Nz * Nx + R * Nz * Ny))) :
    LowRankBilinearNet Nx Ny Nz R where
  C r := Matrix.of fun i j ↦ v.ofLp ⟨(r.1 * Nz + i.1) * Nx + j.1, by
    have hr := r.2; have hi := i.2; have hj := j.2
    have h1 : r.1 * Nz + i.1 < R * Nz := by
      calc r.1 * Nz + i.1 < r.1 * Nz + Nz := by omega
        _ = (r.1 + 1) * Nz := by ring
        _ ≤ R * Nz := Nat.mul_le_mul_right Nz hr
    have h2 : (r.1 * Nz + i.1) * Nx + j.1 < R * Nz * Nx := by
      calc (r.1 * Nz + i.1) * Nx + j.1 < (r.1 * Nz + i.1) * Nx + Nx := by omega
        _ = (r.1 * Nz + i.1 + 1) * Nx := by ring
        _ ≤ (R * Nz) * Nx := Nat.mul_le_mul_right Nx h1
    omega⟩
  D r := Matrix.of fun i k ↦ v.ofLp ⟨R * Nz * Nx + ((r.1 * Nz + i.1) * Ny + k.1), by
    have hr := r.2; have hi := i.2; have hk := k.2
    have h1 : r.1 * Nz + i.1 < R * Nz := by
      calc r.1 * Nz + i.1 < r.1 * Nz + Nz := by omega
        _ = (r.1 + 1) * Nz := by ring
        _ ≤ R * Nz := Nat.mul_le_mul_right Nz hr
    have h2 : (r.1 * Nz + i.1) * Ny + k.1 < R * Nz * Ny := by
      calc (r.1 * Nz + i.1) * Ny + k.1 < (r.1 * Nz + i.1) * Ny + Ny := by omega
        _ = (r.1 * Nz + i.1 + 1) * Ny := by ring
        _ ≤ (R * Nz) * Ny := Nat.mul_le_mul_right Ny h1
    omega⟩

/-- Continuous canonical coordinate factorization of any bilinear map into flat parameters of rank
$R = \min(N_x, N_y)$, avoiding singular-vector discontinuities across repeated singular values. -/
private noncomputable def canonicalContinuousBilinearFlat {Nx Ny Nz : ℕ}
    (Btilde : EuclideanSpace ℝ (Fin Nx) →L[ℝ] EuclideanSpace ℝ (Fin Ny) →L[ℝ]
      EuclideanSpace ℝ (Fin Nz)) :
    EuclideanSpace ℝ (Fin (min Nx Ny * Nz * Nx + min Nx Ny * Nz * Ny)) :=
  WithLp.toLp 2 fun idx ↦
    let R := min Nx Ny
    if idx.1 < R * Nz * Nx then
      let j := idx.1 % Nx
      let ri := idx.1 / Nx
      let i := ri % Nz
      let r := ri / Nz
      if Nx ≤ Ny then
        if r = j then 1 else 0
      else if h : i < Nz ∧ j < Nx ∧ r < Ny then
        bilinearSliceMatrix Btilde ⟨i, h.1⟩ ⟨j, h.2.1⟩ ⟨r, h.2.2⟩
      else 0
    else
      let rem := idx.1 - R * Nz * Nx
      let k := rem % Ny
      let ri := rem / Ny
      let i := ri % Nz
      let r := ri / Nz
      if Nx ≤ Ny then
        if h : i < Nz ∧ r < Nx ∧ k < Ny then
          bilinearSliceMatrix Btilde ⟨i, h.1⟩ ⟨r, h.2.1⟩ ⟨k, h.2.2⟩
        else 0
      else
        if r = k then 1 else 0

private lemma ofFlatVec_canonicalContinuousBilinearFlat {Nx Ny Nz : ℕ}
    (Btilde : EuclideanSpace ℝ (Fin Nx) →L[ℝ] EuclideanSpace ℝ (Fin Ny) →L[ℝ]
      EuclideanSpace ℝ (Fin Nz)) :
    (LowRankBilinearNet.ofFlatVec Nx Ny Nz (min Nx Ny)
      (canonicalContinuousBilinearFlat Btilde)).toCLM = Btilde := by
  ext x y i
  rw [LowRankBilinearNet.toCLM_apply,
    LowRankBilinearNet.eval_apply_eq_dotProduct_sliceMatrix,
    apply_eq_dotProduct_bilinearSliceMatrix]
  congr 2
  ext j k
  have hNx_pos : 0 < Nx := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 j
  have hNy_pos : 0 < Ny := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 k
  have hNz_pos : 0 < Nz := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 i
  have hC : ∀ r : Fin (min Nx Ny),
      (LowRankBilinearNet.ofFlatVec Nx Ny Nz (min Nx Ny)
        (canonicalContinuousBilinearFlat Btilde)).C r i j =
      if Nx ≤ Ny then (if r.1 = j.1 then 1 else 0)
      else bilinearSliceMatrix Btilde i j ⟨r.1, r.2.trans_le (min_le_right Nx Ny)⟩ := by
    intro r
    dsimp only [LowRankBilinearNet.ofFlatVec, Matrix.of_apply, canonicalContinuousBilinearFlat,
      WithLp.ofLp_toLp]
    have hlt : (r.1 * Nz + i.1) * Nx + j.1 < min Nx Ny * Nz * Nx := by
      have h1 : r.1 * Nz + i.1 < min Nx Ny * Nz := by
        calc r.1 * Nz + i.1 < (r.1 + 1) * Nz := by ring_nf; omega
          _ ≤ min Nx Ny * Nz := Nat.mul_le_mul_right Nz r.2
      calc (r.1 * Nz + i.1) * Nx + j.1 < (r.1 * Nz + i.1 + 1) * Nx := by ring_nf; omega
        _ ≤ (min Nx Ny * Nz) * Nx := Nat.mul_le_mul_right Nx h1
    rw [ite_eq_left hlt]
    have hmod_j : ((r.1 * Nz + i.1) * Nx + j.1) % Nx = j.1 := by
      rw [mul_comm _ Nx, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    have hdiv_ri : ((r.1 * Nz + i.1) * Nx + j.1) / Nx = r.1 * Nz + i.1 := by
      rw [mul_comm _ Nx, Nat.mul_add_div hNx_pos, Nat.div_eq_of_lt j.2, add_zero]
    have hmod_i : (r.1 * Nz + i.1) % Nz = i.1 := by
      rw [mul_comm r.1 Nz, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
    have hdiv_r : (r.1 * Nz + i.1) / Nz = r.1 := by
      rw [mul_comm r.1 Nz, Nat.mul_add_div hNz_pos, Nat.div_eq_of_lt i.2, add_zero]
    by_cases hle : Nx ≤ Ny
    · rw [ite_eq_left hle, ite_eq_left hle, hdiv_ri, hdiv_r, hmod_j]
    · rw [ite_eq_right hle, ite_eq_right hle]
      have hok : (((r.1 * Nz + i.1) * Nx + j.1) / Nx) % Nz < Nz ∧
          ((r.1 * Nz + i.1) * Nx + j.1) % Nx < Nx ∧
          (((r.1 * Nz + i.1) * Nx + j.1) / Nx) / Nz < Ny := by
        rw [hdiv_ri, hmod_i, hmod_j, hdiv_r]
        exact ⟨i.2, j.2, r.2.trans_le (min_le_right Nx Ny)⟩
      rw [dite_eq_left hok]
      have hi_eq : (⟨(((r.1 * Nz + i.1) * Nx + j.1) / Nx) % Nz, hok.1⟩ : Fin Nz) = i :=
        Fin.ext (by dsimp only; rw [hdiv_ri, hmod_i])
      have hj_eq : (⟨((r.1 * Nz + i.1) * Nx + j.1) % Nx, hok.2.1⟩ : Fin Nx) = j :=
        Fin.ext (by dsimp only; exact hmod_j)
      have hr_eq : (⟨(((r.1 * Nz + i.1) * Nx + j.1) / Nx) / Nz, hok.2.2⟩ : Fin Ny) =
          ⟨r.1, r.2.trans_le (min_le_right Nx Ny)⟩ :=
        Fin.ext (by dsimp only; rw [hdiv_ri, hdiv_r])
      rw [hi_eq, hj_eq, hr_eq]
  have hD : ∀ r : Fin (min Nx Ny),
      (LowRankBilinearNet.ofFlatVec Nx Ny Nz (min Nx Ny)
        (canonicalContinuousBilinearFlat Btilde)).D r i k =
      if Nx ≤ Ny then bilinearSliceMatrix Btilde i ⟨r.1, r.2.trans_le (min_le_left Nx Ny)⟩ k
      else (if r.1 = k.1 then 1 else 0) := by
    intro r
    dsimp only [LowRankBilinearNet.ofFlatVec, Matrix.of_apply, canonicalContinuousBilinearFlat,
      WithLp.ofLp_toLp]
    have hnot : ¬ min Nx Ny * Nz * Nx + ((r.1 * Nz + i.1) * Ny + k.1) < min Nx Ny * Nz * Nx := by
      omega
    rw [ite_eq_right hnot]
    have hsub : min Nx Ny * Nz * Nx + ((r.1 * Nz + i.1) * Ny + k.1) - min Nx Ny * Nz * Nx =
        (r.1 * Nz + i.1) * Ny + k.1 := by omega
    have hmod_k : ((r.1 * Nz + i.1) * Ny + k.1) % Ny = k.1 := by
      rw [mul_comm _ Ny, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
    have hdiv_ri : ((r.1 * Nz + i.1) * Ny + k.1) / Ny = r.1 * Nz + i.1 := by
      rw [mul_comm _ Ny, Nat.mul_add_div hNy_pos, Nat.div_eq_of_lt k.2, add_zero]
    have hmod_i : (r.1 * Nz + i.1) % Nz = i.1 := by
      rw [mul_comm r.1 Nz, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
    have hdiv_r : (r.1 * Nz + i.1) / Nz = r.1 := by
      rw [mul_comm r.1 Nz, Nat.mul_add_div hNz_pos, Nat.div_eq_of_lt i.2, add_zero]
    by_cases hle : Nx ≤ Ny
    · rw [ite_eq_left hle, ite_eq_left hle]
      have hok : (((min Nx Ny * Nz * Nx + ((r.1 * Nz + i.1) * Ny + k.1) -
            min Nx Ny * Nz * Nx) / Ny) % Nz < Nz) ∧
          (((min Nx Ny * Nz * Nx + ((r.1 * Nz + i.1) * Ny + k.1) -
            min Nx Ny * Nz * Nx) / Ny) / Nz < Nx) ∧
          ((min Nx Ny * Nz * Nx + ((r.1 * Nz + i.1) * Ny + k.1) -
            min Nx Ny * Nz * Nx) % Ny < Ny) := by
        rw [hsub, hdiv_ri, hmod_i, hdiv_r, hmod_k]
        exact ⟨i.2, r.2.trans_le (min_le_left Nx Ny), k.2⟩
      rw [dite_eq_left hok]
      have hi_eq : (⟨((min Nx Ny * Nz * Nx + ((r.1 * Nz + i.1) * Ny + k.1) -
          min Nx Ny * Nz * Nx) / Ny) % Nz, hok.1⟩ : Fin Nz) = i :=
        Fin.ext (by dsimp only; rw [hsub, hdiv_ri, hmod_i])
      have hr_eq : (⟨((min Nx Ny * Nz * Nx + ((r.1 * Nz + i.1) * Ny + k.1) -
          min Nx Ny * Nz * Nx) / Ny) / Nz, hok.2.1⟩ : Fin Nx) =
          ⟨r.1, r.2.trans_le (min_le_left Nx Ny)⟩ :=
        Fin.ext (by dsimp only; rw [hsub, hdiv_ri, hdiv_r])
      have hk_eq : (⟨(min Nx Ny * Nz * Nx + ((r.1 * Nz + i.1) * Ny + k.1) -
          min Nx Ny * Nz * Nx) % Ny, hok.2.2⟩ : Fin Ny) = k :=
        Fin.ext (by dsimp only; rw [hsub, hmod_k])
      rw [hi_eq, hr_eq, hk_eq]
    · rw [ite_eq_right hle, ite_eq_right hle, hsub, hdiv_ri, hdiv_r, hmod_k]
  simp only [LowRankBilinearNet.sliceMatrix, Matrix.of_apply, hC, hD]
  by_cases hle : Nx ≤ Ny
  · simp only [hle, ↓reduceIte]
    have hj_min : j.1 < min Nx Ny := lt_min j.2 (j.2.trans_le hle)
    rw [Finset.sum_eq_single ⟨j.1, hj_min⟩]
    · simp
    · intro r _ hr
      have hne : r.1 ≠ j.1 := fun h ↦ hr (Fin.ext h)
      simp [hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · simp only [hle, ↓reduceIte]
    have hk_min : k.1 < min Nx Ny := lt_min (k.2.trans_le (le_of_not_ge hle)) k.2
    rw [Finset.sum_eq_single ⟨k.1, hk_min⟩]
    · simp
    · intro r _ hr
      have hne : r.1 ≠ k.1 := fun h ↦ hr (Fin.ext h)
      simp [hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma continuous_fin_sum {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] :
    ∀ {n : ℕ} {f : Fin n → α → β}, (∀ i, Continuous (f i)) → Continuous (fun x ↦ ∑ i : Fin n, f i x)
  | 0, _, _ => by simpa using continuous_const
  | _ + 1, f, hf =>
      ((hf 0).add (continuous_fin_sum fun i ↦ hf i.succ)).congr fun x ↦
        (Fin.sum_univ_succ fun i ↦ f i x).symm

/-- **State-Dependent Low-Rank Bilinear Network Universal Approximation (`main.tex:1254–1259`)**:
for any compact parameter/state domain $K \subseteq \mathbb{R}^{d_{\mathrm{in}}}$, continuous
family of bilinear maps $q \mapsto \tilde{B}(q)$ on $K$, and tolerance $\varepsilon > 0$, there
exist a positive hidden width $M > 0$ and single-hidden-layer $\tanh$-MLP parameters $\theta$
outputting the factor matrices of a rank-$\min(N_x, N_y)$ `LowRankBilinearNet` such that
$\|(B_{\mathrm{MLP}}(q)).\mathrm{toCLM} - \tilde{B}(q)\| < \varepsilon$ uniformly for all $q \in
K$. -/
theorem exists_stateDependent_lowRankBilinear_mlp_approx {d_in Nx Ny Nz : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d_in))} (hK : IsCompact K)
    {Btilde : EuclideanSpace ℝ (Fin d_in) →
      (EuclideanSpace ℝ (Fin Nx) →L[ℝ] EuclideanSpace ℝ (Fin Ny) →L[ℝ]
        EuclideanSpace ℝ (Fin Nz))}
    (hB_cont : ContinuousOn Btilde K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (_ : 0 < M)
      (θ : (ShallowNetwork.singleHiddenLayerSpec d_in M
        (min Nx Ny * Nz * Nx + min Nx Ny * Nz * Ny) Real.tanh).Parameters),
      ∀ q ∈ K,
        ‖(LowRankBilinearNet.ofFlatVec Nx Ny Nz (min Nx Ny)
          (WithLp.toLp 2 ((ShallowNetwork.singleHiddenLayerSpec d_in M
            (min Nx Ny * Nz * Nx + min Nx Ny * Nz * Ny) Real.tanh).realize θ q.ofLp))).toCLM -
          Btilde q‖ < ε := by
  by_cases hKne : K.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨1, Nat.one_pos, 0, fun q hq ↦ by rw [hKne] at hq; exact False.elim hq⟩
  let R := min Nx Ny
  let d_out := R * Nz * Nx + R * Nz * Ny
  have hflat_cont : ContinuousOn (fun q ↦ canonicalContinuousBilinearFlat (Btilde q)) K := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun idx ↦ ?_)
    have hslice_cont : ∀ (i : Fin Nz) (j : Fin Nx) (k : Fin Ny),
        ContinuousOn (fun q ↦ bilinearSliceMatrix (Btilde q) i j k) K := fun i j k ↦ by
      simp only [bilinearSliceMatrix, Matrix.of_apply]
      have h1 := hB_cont.clm_apply (continuousOn_const (c := EuclideanSpace.single j (1 : ℝ)))
      have h2 := h1.clm_apply (continuousOn_const (c := EuclideanSpace.single k (1 : ℝ)))
      exact ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn h2
    dsimp only [canonicalContinuousBilinearFlat]
    split_ifs <;> first | exact continuousOn_const | exact hslice_cont _ _ _
  have hdec_cont : Continuous (fun v : EuclideanSpace ℝ (Fin d_out) ↦
      (LowRankBilinearNet.ofFlatVec Nx Ny Nz R v).toCLM) := by
    have coord_cont : ∀ idx : Fin d_out, Continuous (fun v : EuclideanSpace ℝ (Fin d_out) ↦
        v.ofLp idx) := fun idx ↦ (continuous_apply idx).comp (PiLp.continuous_ofLp 2 _)
    simp only [LowRankBilinearNet.toCLM, LowRankBilinearNet.sliceMatrix,
      LowRankBilinearNet.ofFlatVec, Matrix.of_apply]
    refine continuous_fin_sum fun i ↦ continuous_fin_sum fun j ↦ continuous_fin_sum fun k ↦ ?_
    refine Continuous.smul (continuous_fin_sum (β := ℝ) fun r ↦ ?_) continuous_const
    exact (coord_cont _).mul (coord_cont _)
  let imgK := (fun q ↦ canonicalContinuousBilinearFlat (Btilde q)) '' K
  have himg_comp : IsCompact imgK := hK.image_of_continuousOn hflat_cont
  obtain ⟨R₀, himg_sub⟩ := himg_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d_out))
  let Bbig := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d_out)) (max R₀ 0 + 1)
  have hunif : UniformContinuousOn (fun v : EuclideanSpace ℝ (Fin d_out) ↦
      (LowRankBilinearNet.ofFlatVec Nx Ny Nz R v).toCLM) Bbig :=
    (ProperSpace.isCompact_closedBall 0 _).uniformContinuousOn_of_continuous hdec_cont.continuousOn
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
  let δ₁ := min δ 1
  have hδ₁_pos : 0 < δ₁ := lt_min hδ_pos one_pos
  let f_target : C(K, EuclideanSpace ℝ (Fin d_out)) :=
    ⟨fun q : K ↦ canonicalContinuousBilinearFlat (Btilde q.1),
      hflat_cont.comp_continuous continuous_subtype_val fun q ↦ q.2⟩
  obtain ⟨M, hM, θ, hpt, -, -⟩ :=
    ShallowNetwork.exists_mlp_realize_sub_lt_of_continuous_not_polynomial
      ShallowNetwork.contDiff_tanh.continuous not_polynomial_tanh hK f_target hδ₁_pos
  refine ⟨M, hM, θ, fun q hq ↦ ?_⟩
  let v_mlp : EuclideanSpace ℝ (Fin d_out) := WithLp.toLp 2
    ((ShallowNetwork.singleHiddenLayerSpec d_in M d_out Real.tanh).realize θ q.ofLp)
  have herr : ‖v_mlp - canonicalContinuousBilinearFlat (Btilde q)‖ < δ₁ := hpt ⟨q, hq⟩
  have hmem0 : canonicalContinuousBilinearFlat (Btilde q) ∈ Metric.closedBall 0 R₀ :=
    himg_sub ⟨q, hq, rfl⟩
  have hnorm0 : ‖canonicalContinuousBilinearFlat (Btilde q)‖ ≤ max R₀ 0 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hmem0
    exact hmem0.trans (le_max_left _ _)
  have hp_Bbig : canonicalContinuousBilinearFlat (Btilde q) ∈ Bbig := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith
  have hv_Bbig : v_mlp ∈ Bbig := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri := norm_add_le (v_mlp - canonicalContinuousBilinearFlat (Btilde q))
      (canonicalContinuousBilinearFlat (Btilde q))
    rw [sub_add_cancel] at htri
    linarith [min_le_right δ 1]
  rw [← ofFlatVec_canonicalContinuousBilinearFlat (Btilde q), ← dist_eq_norm]
  exact hδ_spec v_mlp hv_Bbig _ hp_Bbig
    (by rw [dist_eq_norm]; exact herr.trans_le (min_le_left δ 1))

end LowRankBilinearNetwork

end Papers.arxiv_2402_15839
