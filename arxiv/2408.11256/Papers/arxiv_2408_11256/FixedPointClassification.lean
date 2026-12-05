module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Broderius, Alastair Fletcher, "An
   analogue of Green's Functions for Quasiregular Maps", arXiv:2408.11256v1,
   https://arxiv.org/abs/2408.11256v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2408_11256.Prelims

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Classification of Fixed Points for Zero-Phase Quasiregular Quadratics

Formalization of Section 6 (`\label{sec:classify}`) of Broderius and Fletcher, *An analogue of
Green's functions for quasiregular maps* (`arXiv:2408.11256`), including Lemmas 6.1–6.4, the
sharp interior/closure version of Theorem 6.5 (`\label{thm:classify}`), and explicit boundary
counterexamples at $K = 2$, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_11256

open Set Filter Topology
open scoped ComplexConjugate

/-! ### 1. Zero-Phase Coordinate Formula and Jacobian Matrix -/

/-- Real part of $H_{K,0,c}(x + iy) = K^2 x^2 - y^2 + \mathrm{Re}(c) + i(2Kxy + \mathrm{Im}(c))$. -/
theorem qrQuad_zero_phase_re (K : ℝ) (c z : ℂ) :
    (qrQuad K 0 c z).re = K ^ 2 * z.re ^ 2 - z.im ^ 2 + c.re := by
  rw [qrQuad_apply, quadPoly_apply, stretchMap_zero_phase]
  simp [sq]; ring

/-- Imaginary part of $H_{K,0,c}(x + iy)$. -/
theorem qrQuad_zero_phase_im (K : ℝ) (c z : ℂ) :
    (qrQuad K 0 c z).im = 2 * K * z.re * z.im + c.im := by
  rw [qrQuad_apply, quadPoly_apply, stretchMap_zero_phase]
  simp [sq]; ring

/-- Real $2 \times 2$ Jacobian matrix $DH_{K,0,c}(x + iy) =
$\begin{bmatrix} 2K^2 x & -2y \\ 2Ky & 2Kx \end{bmatrix}$ (`BF_greens.tex` line 674). -/
@[expose] def qrQuadZeroPhaseJac (K : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * K ^ 2 * z.re, -2 * z.im;
     2 * K * z.im,     2 * K * z.re]

lemma qrQuadZeroPhaseJac_def (K : ℝ) (z : ℂ) :
    qrQuadZeroPhaseJac K z = !![2 * K ^ 2 * z.re, -2 * z.im; 2 * K * z.im, 2 * K * z.re] := rfl

@[simp] lemma qrQuadZeroPhaseJac_apply (K : ℝ) (z : ℂ) (i j : Fin 2) :
    qrQuadZeroPhaseJac K z i j =
      (!![2 * K ^ 2 * z.re, -2 * z.im; 2 * K * z.im, 2 * K * z.re] : Matrix (Fin 2) (Fin 2) ℝ)
        i j := rfl

/-- Trace of the Jacobian matrix: $\mathrm{tr}\, DH_{K,0,c}(z) = 2K^2 x + 2Kx$. -/
theorem trace_qrQuadZeroPhaseJac (K : ℝ) (z : ℂ) :
    Matrix.trace (qrQuadZeroPhaseJac K z) = 2 * K ^ 2 * z.re + 2 * K * z.re := by
  simp [qrQuadZeroPhaseJac, Matrix.trace]

/-- Determinant of the Jacobian matrix: $\det DH_{K,0,c}(z) = 4K^3 x^2 + 4Ky^2$. -/
theorem det_qrQuadZeroPhaseJac (K : ℝ) (z : ℂ) :
    Matrix.det (qrQuadZeroPhaseJac K z) = 4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2 := by
  simp [qrQuadZeroPhaseJac, Matrix.det_fin_two]; ring

private noncomputable def stretchZeroCLM (K : ℝ) : ℂ →L[ℝ] ℂ :=
  (((K + 1) / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ) +
    (((K - 1) / 2 : ℝ) • Complex.conjCLE.toContinuousLinearMap)

private lemma stretchMap_zero_eq_CLM (K : ℝ) : stretchMap K 0 = stretchZeroCLM K := by
  ext z
  simp [stretchZeroCLM, stretchMap_apply, Complex.real_smul]

private lemma fderiv_qrQuad_zero_phase_apply (K : ℝ) (c z w : ℂ) :
    fderiv ℝ (qrQuad K 0 c) z w =
      2 * ((K : ℂ) * z.re + Complex.I * z.im) * ((K : ℂ) * w.re + Complex.I * w.im) := by
  have hd : HasDerivAt (fun u : ℂ ↦ u ^ 2 + c) (2 * stretchMap K 0 z) (stretchMap K 0 z) := by
    simpa using (hasDerivAt_pow 2 (stretchMap K 0 z)).add_const c
  have h1 : HasFDerivAt (fun u : ℂ ↦ u ^ 2 + c)
      (ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.toSpanSingleton ℂ (2 * stretchMap K 0 z)))
      (stretchMap K 0 z) := hd.restrictScalars ℝ
  have h2 : HasFDerivAt (stretchMap K 0) (stretchZeroCLM K) z := by
    rw [stretchMap_zero_eq_CLM]; exact (stretchZeroCLM K).hasFDerivAt
  rw [qrQuad_def, quadPoly_def]
  change fderiv ℝ ((fun u : ℂ ↦ u ^ 2 + c) ∘ stretchMap K 0) z w = _
  rw [(h1.comp z h2).fderiv]
  have hclm : stretchZeroCLM K w = (K : ℂ) * w.re + Complex.I * w.im := by
    rw [← stretchMap_zero_eq_CLM, stretchMap_zero_phase]
  rw [stretchMap_zero_phase]
  simp [hclm]
  ring

/-- `qrQuadZeroPhaseJac K z` represents `fderiv ℝ (qrQuad K 0 c) z` in real coordinates
$(dx, dy) \mapsto dx + i\,dy$. -/
theorem fderiv_qrQuad_zero_phase_coord (K : ℝ) (c z : ℂ) (dx dy : ℝ) :
    fderiv ℝ (qrQuad K 0 c) z ((dx : ℂ) + Complex.I * (dy : ℂ)) =
      ((qrQuadZeroPhaseJac K z 0 0 * dx + qrQuadZeroPhaseJac K z 0 1 * dy : ℝ) : ℂ) +
        Complex.I *
          ((qrQuadZeroPhaseJac K z 1 0 * dx + qrQuadZeroPhaseJac K z 1 1 * dy : ℝ) : ℂ) := by
  rw [fderiv_qrQuad_zero_phase_apply]
  apply Complex.ext
  · simp [qrQuadZeroPhaseJac, sq]; ring
  · simp [qrQuadZeroPhaseJac, sq]; ring

/-- Matrix-to-linear-map representation of `fderiv ℝ (qrQuad K 0 c) z` on $\mathbb{R}^2$. -/
theorem fderiv_qrQuad_zero_phase_eq_toLin (K : ℝ) (c z : ℂ) (v : Fin 2 → ℝ) :
    fderiv ℝ (qrQuad K 0 c) z ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) =
      ((Matrix.toLin' (qrQuadZeroPhaseJac K z) v 0 : ℝ) : ℂ) +
        Complex.I * ((Matrix.toLin' (qrQuadZeroPhaseJac K z) v 1 : ℝ) : ℂ) := by
  simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
    fderiv_qrQuad_zero_phase_coord K c z (v 0) (v 1)

/-! ### 2. Characteristic Polynomial, Ordered Eigenvalues, and Real Scaling -/

/-- Characteristic polynomial $\lambda^2 - (2K^2 x + 2Kx)\lambda + (4K^3 x^2 + 4Ky^2)$
of `qrQuadZeroPhaseJac K z`. -/
@[expose] def jacCharPoly (K : ℝ) (z : ℂ) (lam : ℂ) : ℂ :=
  lam ^ 2 - ((2 * K ^ 2 * z.re + 2 * K * z.re : ℝ) : ℂ) * lam +
    ((4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2 : ℝ) : ℂ)

lemma jacCharPoly_def (K : ℝ) (z lam : ℂ) :
    jacCharPoly K z lam = lam ^ 2 - ((2 * K ^ 2 * z.re + 2 * K * z.re : ℝ) : ℂ) * lam +
      ((4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2 : ℝ) : ℂ) := rfl

@[simp] lemma jacCharPoly_apply (K : ℝ) (z lam : ℂ) :
    jacCharPoly K z lam = lam ^ 2 - ((2 * K ^ 2 * z.re + 2 * K * z.re : ℝ) : ℂ) * lam +
      ((4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2 : ℝ) : ℂ) := rfl

private def jacHalfTrace (K : ℝ) (z : ℂ) : ℝ := K ^ 2 * z.re + K * z.re

private def jacDisc (K : ℝ) (z : ℂ) : ℝ :=
  (K ^ 2 * z.re + K * z.re) ^ 2 - (4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2)

private noncomputable def jacDiscSqrt (K : ℝ) (z : ℂ) : ℂ :=
  let d := jacDisc K z
  if 0 ≤ d then (Real.sqrt d : ℂ) else Complex.I * (Real.sqrt (-d) : ℂ)

private lemma jacDiscSqrt_sq (K : ℝ) (z : ℂ) :
    jacDiscSqrt K z ^ 2 = (jacDisc K z : ℂ) := by
  unfold jacDiscSqrt
  dsimp only
  split_ifs with hd
  · rw [← Complex.ofReal_pow, Real.sq_sqrt hd]
  · push Not at hd
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast; ring

/-- First eigenvalue $\lambda_1$ of `qrQuadZeroPhaseJac K z`, ordered so that
$|\lambda_1| \le |\lambda_2|$ (`\eqref{eq:evals}`). -/
noncomputable def jacEig1 (K : ℝ) (z : ℂ) : ℂ :=
  if 0 ≤ jacHalfTrace K z then (jacHalfTrace K z : ℂ) - jacDiscSqrt K z
  else (jacHalfTrace K z : ℂ) + jacDiscSqrt K z

/-- Second eigenvalue $\lambda_2$ of `qrQuadZeroPhaseJac K z`, ordered so that
$|\lambda_1| \le |\lambda_2|$ (`\eqref{eq:evals}`). -/
noncomputable def jacEig2 (K : ℝ) (z : ℂ) : ℂ :=
  if 0 ≤ jacHalfTrace K z then (jacHalfTrace K z : ℂ) + jacDiscSqrt K z
  else (jacHalfTrace K z : ℂ) - jacDiscSqrt K z

/-- Explicit quadratic-formula expression for `jacEig1 K z` (`\eqref{eq:evals}`). -/
theorem jacEig1_def (K : ℝ) (z : ℂ) :
    let b := K ^ 2 * z.re + K * z.re
    let d := b ^ 2 - (4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2)
    let δ : ℂ := if 0 ≤ d then (Real.sqrt d : ℂ) else Complex.I * (Real.sqrt (-d) : ℂ)
    jacEig1 K z = if 0 ≤ b then (b : ℂ) - δ else (b : ℂ) + δ := by
  dsimp only; unfold jacEig1 jacHalfTrace jacDiscSqrt jacDisc; rfl

/-- Explicit quadratic-formula expression for `jacEig2 K z` (`\eqref{eq:evals}`). -/
theorem jacEig2_def (K : ℝ) (z : ℂ) :
    let b := K ^ 2 * z.re + K * z.re
    let d := b ^ 2 - (4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2)
    let δ : ℂ := if 0 ≤ d then (Real.sqrt d : ℂ) else Complex.I * (Real.sqrt (-d) : ℂ)
    jacEig2 K z = if 0 ≤ b then (b : ℂ) + δ else (b : ℂ) - δ := by
  dsimp only; unfold jacEig2 jacHalfTrace jacDiscSqrt jacDisc; rfl

/-- Sum of eigenvalues equals the trace $2K^2 x + 2Kx$. -/
theorem jacEig_add (K : ℝ) (z : ℂ) :
    jacEig1 K z + jacEig2 K z = ((2 * K ^ 2 * z.re + 2 * K * z.re : ℝ) : ℂ) := by
  unfold jacEig1 jacEig2 jacHalfTrace
  split_ifs <;> push_cast <;> ring

/-- Product of eigenvalues equals the determinant $4K^3 x^2 + 4Ky^2$. -/
theorem jacEig_mul (K : ℝ) (z : ℂ) :
    jacEig1 K z * jacEig2 K z = ((4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2 : ℝ) : ℂ) := by
  have hsq := jacDiscSqrt_sq K z
  unfold jacEig1 jacEig2 jacHalfTrace
  split_ifs
  · calc ((K ^ 2 * z.re + K * z.re : ℝ) - jacDiscSqrt K z) *
            ((K ^ 2 * z.re + K * z.re : ℝ) + jacDiscSqrt K z)
        = ((K ^ 2 * z.re + K * z.re : ℝ) : ℂ) ^ 2 - jacDiscSqrt K z ^ 2 := by ring
      _ = ((4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2 : ℝ) : ℂ) := by
        rw [hsq]; unfold jacDisc; push_cast; ring
  · calc ((K ^ 2 * z.re + K * z.re : ℝ) + jacDiscSqrt K z) *
            ((K ^ 2 * z.re + K * z.re : ℝ) - jacDiscSqrt K z)
        = ((K ^ 2 * z.re + K * z.re : ℝ) : ℂ) ^ 2 - jacDiscSqrt K z ^ 2 := by ring
      _ = ((4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2 : ℝ) : ℂ) := by
        rw [hsq]; unfold jacDisc; push_cast; ring

/-- `jacEig1 K z` is a root of `jacCharPoly K z`. -/
theorem jacCharPoly_jacEig1 (K : ℝ) (z : ℂ) : jacCharPoly K z (jacEig1 K z) = 0 := by
  rw [jacCharPoly_apply, ← jacEig_add K z, ← jacEig_mul K z]; ring

/-- `jacEig2 K z` is a root of `jacCharPoly K z`. -/
theorem jacCharPoly_jacEig2 (K : ℝ) (z : ℂ) : jacCharPoly K z (jacEig2 K z) = 0 := by
  rw [jacCharPoly_apply, ← jacEig_add K z, ← jacEig_mul K z]; ring

/-- Roots of `jacCharPoly K z` are precisely `jacEig1 K z` and `jacEig2 K z`. -/
theorem jacCharPoly_eq_zero_iff (K : ℝ) (z lam : ℂ) :
    jacCharPoly K z lam = 0 ↔ lam = jacEig1 K z ∨ lam = jacEig2 K z := by
  have hfac : jacCharPoly K z lam = (lam - jacEig1 K z) * (lam - jacEig2 K z) := by
    rw [jacCharPoly_apply, ← jacEig_add K z, ← jacEig_mul K z]; ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Eigenvalue modulus ordering $|\lambda_1| \le |\lambda_2|$. -/
theorem norm_jacEig1_le_norm_jacEig2 (K : ℝ) (z : ℂ) :
    ‖jacEig1 K z‖ ≤ ‖jacEig2 K z‖ := by
  unfold jacEig1 jacEig2 jacDiscSqrt
  set b := jacHalfTrace K z
  set d := jacDisc K z
  dsimp only
  split_ifs with hb hd hd
  · have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
    rw [← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b + Real.sqrt d),
      abs_le]
    exact ⟨by linarith, by linarith⟩
  · push Not at hd
    have hms := Real.mul_self_sqrt (by linarith : 0 ≤ -d)
    have h1 : ‖(b : ℂ) - Complex.I * (Real.sqrt (-d) : ℂ)‖ ^ 2 = b ^ 2 + (-d) := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]; linarith
    have h2 : ‖(b : ℂ) + Complex.I * (Real.sqrt (-d) : ℂ)‖ ^ 2 = b ^ 2 + (-d) := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]; linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2.symm).le
  · push Not at hb
    have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
    rw [← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (by linarith : b - Real.sqrt d ≤ 0),
      abs_le]
    exact ⟨by linarith, by linarith⟩
  · push Not at hd
    have hms := Real.mul_self_sqrt (by linarith : 0 ≤ -d)
    have h1 : ‖(b : ℂ) + Complex.I * (Real.sqrt (-d) : ℂ)‖ ^ 2 = b ^ 2 + (-d) := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]; linarith
    have h2 : ‖(b : ℂ) - Complex.I * (Real.sqrt (-d) : ℂ)‖ ^ 2 = b ^ 2 + (-d) := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]; linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2.symm).le

private lemma jacHalfTrace_smul_real (K : ℝ) (z : ℂ) (s : ℝ) :
    jacHalfTrace K (s • z) = s * jacHalfTrace K z := by
  simp [jacHalfTrace, Complex.real_smul]; ring

private lemma jacDisc_smul_real (K : ℝ) (z : ℂ) (s : ℝ) :
    jacDisc K (s • z) = s ^ 2 * jacDisc K z := by
  simp [jacDisc, Complex.real_smul]; ring

/-- Real scaling of eigenvalues for $s \ge 0$ (`\eqref{eq:scaleevals}`). -/
theorem jacEig_smul_real_of_nonneg (K : ℝ) (z : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    jacEig1 K (s • z) = s • jacEig1 K z ∧ jacEig2 K (s • z) = s • jacEig2 K z := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [jacEig1, jacEig2, jacHalfTrace, jacDiscSqrt, jacDisc]
  · have hsqrt : jacDiscSqrt K (s • z) = (s : ℂ) * jacDiscSqrt K z := by
      unfold jacDiscSqrt
      rw [jacDisc_smul_real]
      have hd_iff : 0 ≤ s ^ 2 * jacDisc K z ↔ 0 ≤ jacDisc K z :=
        mul_nonneg_iff_of_pos_left (sq_pos_of_pos hs_pos)
      dsimp only
      split_ifs with h1 h2 h2
      · rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs, Complex.ofReal_mul]
      · exact False.elim (h2 (hd_iff.mp h1))
      · exact False.elim (h1 (hd_iff.mpr h2))
      · have hneg : -(s ^ 2 * jacDisc K z) = s ^ 2 * (-jacDisc K z) := by ring
        rw [hneg, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs, Complex.ofReal_mul]
        ring
    have hb_iff : 0 ≤ s * jacHalfTrace K z ↔ 0 ≤ jacHalfTrace K z :=
      mul_nonneg_iff_of_pos_left hs_pos
    unfold jacEig1 jacEig2
    rw [jacHalfTrace_smul_real, hsqrt, Complex.real_smul, Complex.real_smul]
    split_ifs with h1 h2 h2
    · exact ⟨by push_cast; ring, by push_cast; ring⟩
    · exact False.elim (h2 (hb_iff.mp h1))
    · exact False.elim (h1 (hb_iff.mpr h2))
    · exact ⟨by push_cast; ring, by push_cast; ring⟩

/-- Real scaling of the unordered pair of eigenvalues for arbitrary $s \in \mathbb{R}$
(`\eqref{eq:scaleevals}`). -/
theorem jacEig_smul_real (K : ℝ) (z : ℂ) (s : ℝ) :
    (jacEig1 K (s • z) = s • jacEig1 K z ∧ jacEig2 K (s • z) = s • jacEig2 K z) ∨
      (jacEig1 K (s • z) = s • jacEig2 K z ∧ jacEig2 K (s • z) = s • jacEig1 K z) := by
  have h1 : jacCharPoly K (s • z) (s • jacEig1 K z) = 0 := by
    rw [jacCharPoly_apply, Complex.real_smul]
    have hroot := jacCharPoly_jacEig1 K z
    rw [jacCharPoly_apply] at hroot
    have hid : ((s : ℂ) * jacEig1 K z) ^ 2 -
        ((2 * K ^ 2 * (s • z).re + 2 * K * (s • z).re : ℝ) : ℂ) * ((s : ℂ) * jacEig1 K z) +
        ((4 * K ^ 3 * (s • z).re ^ 2 + 4 * K * (s • z).im ^ 2 : ℝ) : ℂ) =
        (s : ℂ) ^ 2 * (jacEig1 K z ^ 2 -
          ((2 * K ^ 2 * z.re + 2 * K * z.re : ℝ) : ℂ) * jacEig1 K z +
          ((4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2 : ℝ) : ℂ)) := by
      simp [Complex.real_smul]; ring
    rw [hid, hroot, mul_zero]
  have hsum : jacEig1 K (s • z) + jacEig2 K (s • z) = s • jacEig1 K z + s • jacEig2 K z := by
    rw [jacEig_add, ← smul_add, jacEig_add, Complex.real_smul]
    simp [Complex.real_smul]; ring
  rcases (jacCharPoly_eq_zero_iff K (s • z) (s • jacEig1 K z)).mp h1 with ha | hb
  · left
    refine ⟨ha.symm, ?_⟩
    linear_combination hsum - ha.symm
  · right
    refine ⟨?_, hb.symm⟩
    linear_combination hsum - hb.symm

/-- Real scaling of eigenvalue norms for arbitrary $s \in \mathbb{R}$. -/
theorem norm_jacEig_smul_real (K : ℝ) (z : ℂ) (s : ℝ) :
    ‖jacEig1 K (s • z)‖ = |s| * ‖jacEig1 K z‖ ∧ ‖jacEig2 K (s • z)‖ = |s| * ‖jacEig2 K z‖ := by
  rcases jacEig_smul_real K z s with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs]; exact ⟨rfl, rfl⟩
  · have hle1 := norm_jacEig1_le_norm_jacEig2 K (s • z)
    have hle2 := norm_jacEig1_le_norm_jacEig2 K z
    rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs] at hle1 ⊢
    have heq : |s| * ‖jacEig1 K z‖ = |s| * ‖jacEig2 K z‖ :=
      le_antisymm (mul_le_mul_of_nonneg_left hle2 (abs_nonneg s)) hle1
    exact ⟨heq.symm, heq⟩

/-! ### 3. Fixed-Point Classification Predicates -/

/-- Attracting fixed point of $H_{K,0,c}$:
$H_{K,0,c}(z) = z$ and $|\lambda_1| \le |\lambda_2| < 1$. -/
@[expose] def IsAttractingFixedPt (K : ℝ) (c z : ℂ) : Prop :=
  qrQuad K 0 c z = z ∧ ‖jacEig1 K z‖ ≤ ‖jacEig2 K z‖ ∧ ‖jacEig2 K z‖ < 1

lemma isAttractingFixedPt_def (K : ℝ) (c z : ℂ) :
    IsAttractingFixedPt K c z =
      (qrQuad K 0 c z = z ∧ ‖jacEig1 K z‖ ≤ ‖jacEig2 K z‖ ∧ ‖jacEig2 K z‖ < 1) := rfl

@[simp] lemma isAttractingFixedPt_iff (K : ℝ) (c z : ℂ) :
    IsAttractingFixedPt K c z ↔
      qrQuad K 0 c z = z ∧ ‖jacEig1 K z‖ ≤ ‖jacEig2 K z‖ ∧ ‖jacEig2 K z‖ < 1 := Iff.rfl

/-- Repelling fixed point of $H_{K,0,c}$:
$H_{K,0,c}(z) = z$ and $1 < |\lambda_1| \le |\lambda_2|$. -/
@[expose] def IsRepellingFixedPt (K : ℝ) (c z : ℂ) : Prop :=
  qrQuad K 0 c z = z ∧ 1 < ‖jacEig1 K z‖ ∧ ‖jacEig1 K z‖ ≤ ‖jacEig2 K z‖

lemma isRepellingFixedPt_def (K : ℝ) (c z : ℂ) :
    IsRepellingFixedPt K c z =
      (qrQuad K 0 c z = z ∧ 1 < ‖jacEig1 K z‖ ∧ ‖jacEig1 K z‖ ≤ ‖jacEig2 K z‖) := rfl

@[simp] lemma isRepellingFixedPt_iff (K : ℝ) (c z : ℂ) :
    IsRepellingFixedPt K c z ↔
      qrQuad K 0 c z = z ∧ 1 < ‖jacEig1 K z‖ ∧ ‖jacEig1 K z‖ ≤ ‖jacEig2 K z‖ := Iff.rfl

/-- Saddle fixed point of $H_{K,0,c}$: $H_{K,0,c}(z) = z$ and $|\lambda_1| < 1 < |\lambda_2|$. -/
@[expose] def IsSaddleFixedPt (K : ℝ) (c z : ℂ) : Prop :=
  qrQuad K 0 c z = z ∧ ‖jacEig1 K z‖ < 1 ∧ 1 < ‖jacEig2 K z‖

lemma isSaddleFixedPt_def (K : ℝ) (c z : ℂ) :
    IsSaddleFixedPt K c z =
      (qrQuad K 0 c z = z ∧ ‖jacEig1 K z‖ < 1 ∧ 1 < ‖jacEig2 K z‖) := rfl

@[simp] lemma isSaddleFixedPt_iff (K : ℝ) (c z : ℂ) :
    IsSaddleFixedPt K c z ↔
      qrQuad K 0 c z = z ∧ ‖jacEig1 K z‖ < 1 ∧ 1 < ‖jacEig2 K z‖ := Iff.rfl

/-! ### 4. Lemma 6.1: Sectors $S_K^\pm$ and Eigen-Lines $L_K^\pm$ -/

/-- Upper sector $S_K^+ = \{x + iy : y > \frac{\sqrt{K}(K-1)x}{2} \text{ and }
y > -\frac{\sqrt{K}(K-1)x}{2}\}$ (`\label{lem:fp1}`). -/
@[expose] def sectorPlus (K : ℝ) : Set ℂ :=
  {z : ℂ | Real.sqrt K * (K - 1) * z.re / 2 < z.im ∧ -(Real.sqrt K * (K - 1) * z.re / 2) < z.im}

lemma sectorPlus_def (K : ℝ) : sectorPlus K =
    {z : ℂ | Real.sqrt K * (K - 1) * z.re / 2 < z.im ∧
      -(Real.sqrt K * (K - 1) * z.re / 2) < z.im} := rfl

@[simp] lemma mem_sectorPlus_iff (K : ℝ) (z : ℂ) : z ∈ sectorPlus K ↔
    Real.sqrt K * (K - 1) * z.re / 2 < z.im ∧ -(Real.sqrt K * (K - 1) * z.re / 2) < z.im := Iff.rfl

/-- Lower sector $S_K^- = \{x + iy : y < \frac{\sqrt{K}(K-1)x}{2} \text{ and }
y < -\frac{\sqrt{K}(K-1)x}{2}\}$ (`\label{lem:fp1}`). -/
@[expose] def sectorMinus (K : ℝ) : Set ℂ :=
  {z : ℂ | z.im < Real.sqrt K * (K - 1) * z.re / 2 ∧ z.im < -(Real.sqrt K * (K - 1) * z.re / 2)}

lemma sectorMinus_def (K : ℝ) : sectorMinus K =
    {z : ℂ | z.im < Real.sqrt K * (K - 1) * z.re / 2 ∧
      z.im < -(Real.sqrt K * (K - 1) * z.re / 2)} := rfl

@[simp] lemma mem_sectorMinus_iff (K : ℝ) (z : ℂ) : z ∈ sectorMinus K ↔
    z.im < Real.sqrt K * (K - 1) * z.re / 2 ∧ z.im < -(Real.sqrt K * (K - 1) * z.re / 2) := Iff.rfl

/-- Positive eigen-line $L_K^+ = \{x + iy : y = \frac{\sqrt{K}(K-1)x}{2}\}$ (`\label{lem:fp1}`). -/
@[expose] def eigenLinePlus (K : ℝ) : Set ℂ :=
  {z : ℂ | z.im = Real.sqrt K * (K - 1) * z.re / 2}

lemma eigenLinePlus_def (K : ℝ) :
    eigenLinePlus K = {z : ℂ | z.im = Real.sqrt K * (K - 1) * z.re / 2} := rfl

@[simp] lemma mem_eigenLinePlus_iff (K : ℝ) (z : ℂ) :
    z ∈ eigenLinePlus K ↔ z.im = Real.sqrt K * (K - 1) * z.re / 2 := Iff.rfl

/-- Negative eigen-line $L_K^- = \{x + iy : y = -\frac{\sqrt{K}(K-1)x}{2}\}$ (`\label{lem:fp1}`). -/
@[expose] def eigenLineMinus (K : ℝ) : Set ℂ :=
  {z : ℂ | z.im = -(Real.sqrt K * (K - 1) * z.re / 2)}

lemma eigenLineMinus_def (K : ℝ) :
    eigenLineMinus K = {z : ℂ | z.im = -(Real.sqrt K * (K - 1) * z.re / 2)} := rfl

@[simp] lemma mem_eigenLineMinus_iff (K : ℝ) (z : ℂ) :
    z ∈ eigenLineMinus K ↔ z.im = -(Real.sqrt K * (K - 1) * z.re / 2) := Iff.rfl

private lemma jacDisc_factor {K : ℝ} (hK : 1 < K) (z : ℂ) :
    jacDisc K z = 4 * K *
      (Real.sqrt K * (K - 1) * z.re / 2 - z.im) *
      (Real.sqrt K * (K - 1) * z.re / 2 + z.im) := by
  have hsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt (by linarith)
  calc jacDisc K z
      = K ^ 2 * (K - 1) ^ 2 * z.re ^ 2 - 4 * K * z.im ^ 2 := by unfold jacDisc; ring
    _ = 4 * K * ((Real.sqrt K ^ 2) * (K - 1) ^ 2 * z.re ^ 2 / 4 - z.im ^ 2) := by
      rw [hsq]; ring
    _ = 4 * K * (Real.sqrt K * (K - 1) * z.re / 2 - z.im) *
          (Real.sqrt K * (K - 1) * z.re / 2 + z.im) := by ring

private lemma jacDisc_lt_zero_iff_mem_sectors {K : ℝ} (hK : 1 < K) (z : ℂ) :
    jacDisc K z < 0 ↔ z ∈ sectorPlus K ∪ sectorMinus K := by
  rw [jacDisc_factor hK, mul_assoc]
  have h4K : 0 < 4 * K := by linarith
  rw [mul_neg_iff]
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
    · rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; exact ⟨by linarith, by linarith⟩
      · left; exact ⟨by linarith, by linarith⟩
    · linarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; exact ⟨h4K, mul_neg_of_neg_of_pos (by linarith) (by linarith)⟩
    · left; exact ⟨h4K, mul_neg_of_pos_of_neg (by linarith) (by linarith)⟩

/-- **Lemma 6.1 (part 1)** (`\label{lem:fp1}`): For $K > 1$, $\lambda_1$ and $\lambda_2$ are
non-real complex conjugates if and only if $z \in S_K^+ \cup S_K^-$. -/
theorem jacEig_conj_iff_mem_sectors {K : ℝ} (hK : 1 < K) (z : ℂ) :
    (star (jacEig1 K z) = jacEig2 K z ∧ (jacEig1 K z).im ≠ 0) ↔
      z ∈ sectorPlus K ∪ sectorMinus K := by
  rw [← jacDisc_lt_zero_iff_mem_sectors hK]
  unfold jacEig1 jacEig2 jacDiscSqrt
  set b := jacHalfTrace K z
  set d := jacDisc K z
  dsimp only
  split_ifs with hb hd hd
  · constructor
    · rintro ⟨_, hne⟩; simp at hne
    · intro hlt; exact False.elim (not_lt.mpr hd hlt)
  · push Not at hd
    have hsd : Real.sqrt (-d) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    refine ⟨fun _ ↦ hd, fun _ ↦ ⟨?_, ?_⟩⟩
    · apply Complex.ext <;> simp
    · simp [hsd]
  · constructor
    · rintro ⟨_, hne⟩; simp at hne
    · intro hlt; exact False.elim (not_lt.mpr hd hlt)
  · push Not at hd
    have hsd : Real.sqrt (-d) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    refine ⟨fun _ ↦ hd, fun _ ↦ ⟨?_, ?_⟩⟩
    · apply Complex.ext <;> simp
    · simp [hsd]

/-- **Lemma 6.1 (part 2)** (`\label{lem:fp1}`): Outside $S_K^+ \cup S_K^-$, both eigenvalues
$\lambda_1$ and $\lambda_2$ are real. -/
theorem jacEig_real_of_not_mem_sectors {K : ℝ} (hK : 1 < K) {z : ℂ}
    (hz : z ∉ sectorPlus K ∪ sectorMinus K) :
    (jacEig1 K z).im = 0 ∧ (jacEig2 K z).im = 0 := by
  have hd : 0 ≤ jacDisc K z := not_lt.mp ((jacDisc_lt_zero_iff_mem_sectors hK z).not.mpr hz)
  unfold jacEig1 jacEig2 jacDiscSqrt
  dsimp only
  split_ifs <;> simp

/-- **Lemma 6.1 (part 3)** (`\label{lem:fp1}`): On $L_K^+ \cup L_K^-$, the two eigenvalues coincide
and are real. -/
theorem jacEig_eq_of_mem_eigenLines {K : ℝ} (hK : 1 < K) {z : ℂ}
    (hz : z ∈ eigenLinePlus K ∪ eigenLineMinus K) :
    jacEig1 K z = jacEig2 K z ∧ (jacEig1 K z).im = 0 := by
  have hd : jacDisc K z = 0 := by
    rw [jacDisc_factor hK]
    rcases hz with hp | hm
    · rw [mem_eigenLinePlus_iff] at hp; rw [hp, sub_self, mul_zero, zero_mul]
    · rw [mem_eigenLineMinus_iff] at hm; rw [hm, add_neg_cancel, mul_zero]
  unfold jacEig1 jacEig2 jacDiscSqrt
  dsimp only
  rw [hd]
  split_ifs <;> simp

/-! ### 5. Lemma 6.2: Neutral Ellipse $\gamma_K$ and Interior $A_K$ -/

/-- Neutral ellipse $\gamma_K = \{x + iy : 4K^3 x^2 + 4Ky^2 = 1\}$ (`\label{lem:fp2}`). -/
@[expose] def neutralEllipse (K : ℝ) : Set ℂ :=
  {z : ℂ | 4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2 = 1}

lemma neutralEllipse_def (K : ℝ) :
    neutralEllipse K = {z : ℂ | 4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2 = 1} := rfl

@[simp] lemma mem_neutralEllipse_iff (K : ℝ) (z : ℂ) :
    z ∈ neutralEllipse K ↔ 4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2 = 1 := Iff.rfl

/-- Bounded elliptic region $A_K = \{x + iy : 4K^3 x^2 + 4Ky^2 < 1\}$ (`\label{thm:classify}`). -/
@[expose] def neutralDisk (K : ℝ) : Set ℂ :=
  {z : ℂ | 4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2 < 1}

lemma neutralDisk_def (K : ℝ) :
    neutralDisk K = {z : ℂ | 4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2 < 1} := rfl

@[simp] lemma mem_neutralDisk_iff (K : ℝ) (z : ℂ) :
    z ∈ neutralDisk K ↔ 4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2 < 1 := Iff.rfl

private lemma norm_sq_jacEig_of_mem_sectors {K : ℝ} (hK : 1 < K) {z : ℂ}
    (hz : z ∈ sectorPlus K ∪ sectorMinus K) :
    ‖jacEig1 K z‖ ^ 2 = 4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2 ∧
      ‖jacEig2 K z‖ ^ 2 = 4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2 := by
  obtain ⟨hconj, _⟩ := (jacEig_conj_iff_mem_sectors hK z).mpr hz
  have hmul := congrArg Complex.re (jacEig_mul K z)
  rw [← hconj, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.ofReal_re] at hmul
  have hn1 : ‖jacEig1 K z‖ ^ 2 = 4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2 := by
    rw [Complex.sq_norm]; exact hmul
  have hn2 : ‖jacEig2 K z‖ ^ 2 = 4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2 := by
    rw [← hconj, norm_star]; exact hn1
  exact ⟨hn1, hn2⟩

/-- Scaled level-curve modulus identity (`BF_greens.tex` line 725): when $\lambda_1, \lambda_2$
are complex conjugates and $4K^3 x^2 + 4Ky^2 = r^2$ ($r \ge 0$), $|\lambda_1| = |\lambda_2| = r$. -/
theorem norm_jacEig_eq_of_conj_of_level {K : ℝ} (hK : 1 < K) {z : ℂ}
    (hz : z ∈ sectorPlus K ∪ sectorMinus K) {r : ℝ} (hr : 0 ≤ r)
    (hlevel : 4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2 = r ^ 2) :
    ‖jacEig1 K z‖ = r ∧ ‖jacEig2 K z‖ = r := by
  obtain ⟨hn1, hn2⟩ := norm_sq_jacEig_of_mem_sectors hK hz
  rw [hlevel] at hn1 hn2
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) hr).mp hn1, (sq_eq_sq₀ (norm_nonneg _) hr).mp hn2⟩

/-- **Lemma 6.2** (`\label{lem:fp2}`): When $\lambda_1$ and $\lambda_2$ are complex conjugates and
$z \in \gamma_K$, we have $|\lambda_1| = |\lambda_2| = 1$. -/
theorem norm_jacEig_eq_one_of_conj_of_mem_neutralEllipse {K : ℝ} (hK : 1 < K) {z : ℂ}
    (hz : z ∈ sectorPlus K ∪ sectorMinus K) (hell : z ∈ neutralEllipse K) :
    ‖jacEig1 K z‖ = 1 ∧ ‖jacEig2 K z‖ = 1 :=
  norm_jacEig_eq_of_conj_of_level hK hz zero_le_one (by simpa using hell)

/-! ### 6. Lemma 6.3: Saddle Ellipses $E_K^\pm$ and Open Interiors -/

/-- Right saddle ellipse $E_K^+$ (`\label{lem:fp3}`, `\eqref{eq:ellipses}`). -/
@[expose] def saddleEllipsePlus (K : ℝ) : Set ℂ :=
  {z : ℂ | (z.re - (K + 1) / (4 * K ^ 2)) ^ 2 / ((K - 1) / (4 * K ^ 2)) ^ 2 +
    z.im ^ 2 / ((K - 1) / (4 * K)) ^ 2 = 1}

lemma saddleEllipsePlus_def (K : ℝ) : saddleEllipsePlus K =
    {z : ℂ | (z.re - (K + 1) / (4 * K ^ 2)) ^ 2 / ((K - 1) / (4 * K ^ 2)) ^ 2 +
      z.im ^ 2 / ((K - 1) / (4 * K)) ^ 2 = 1} := rfl

@[simp] lemma mem_saddleEllipsePlus_iff (K : ℝ) (z : ℂ) : z ∈ saddleEllipsePlus K ↔
    (z.re - (K + 1) / (4 * K ^ 2)) ^ 2 / ((K - 1) / (4 * K ^ 2)) ^ 2 +
      z.im ^ 2 / ((K - 1) / (4 * K)) ^ 2 = 1 := Iff.rfl

/-- Left saddle ellipse $E_K^-$ (`\label{lem:fp3}`, `\eqref{eq:ellipses}`). -/
@[expose] def saddleEllipseMinus (K : ℝ) : Set ℂ :=
  {z : ℂ | (z.re + (K + 1) / (4 * K ^ 2)) ^ 2 / ((K - 1) / (4 * K ^ 2)) ^ 2 +
    z.im ^ 2 / ((K - 1) / (4 * K)) ^ 2 = 1}

lemma saddleEllipseMinus_def (K : ℝ) : saddleEllipseMinus K =
    {z : ℂ | (z.re + (K + 1) / (4 * K ^ 2)) ^ 2 / ((K - 1) / (4 * K ^ 2)) ^ 2 +
      z.im ^ 2 / ((K - 1) / (4 * K)) ^ 2 = 1} := rfl

@[simp] lemma mem_saddleEllipseMinus_iff (K : ℝ) (z : ℂ) : z ∈ saddleEllipseMinus K ↔
    (z.re + (K + 1) / (4 * K ^ 2)) ^ 2 / ((K - 1) / (4 * K ^ 2)) ^ 2 +
      z.im ^ 2 / ((K - 1) / (4 * K)) ^ 2 = 1 := Iff.rfl

/-- Open interior of $E_K^+$. -/
@[expose] def saddleDiskPlus (K : ℝ) : Set ℂ :=
  {z : ℂ | (z.re - (K + 1) / (4 * K ^ 2)) ^ 2 / ((K - 1) / (4 * K ^ 2)) ^ 2 +
    z.im ^ 2 / ((K - 1) / (4 * K)) ^ 2 < 1}

lemma saddleDiskPlus_def (K : ℝ) : saddleDiskPlus K =
    {z : ℂ | (z.re - (K + 1) / (4 * K ^ 2)) ^ 2 / ((K - 1) / (4 * K ^ 2)) ^ 2 +
      z.im ^ 2 / ((K - 1) / (4 * K)) ^ 2 < 1} := rfl

@[simp] lemma mem_saddleDiskPlus_iff (K : ℝ) (z : ℂ) : z ∈ saddleDiskPlus K ↔
    (z.re - (K + 1) / (4 * K ^ 2)) ^ 2 / ((K - 1) / (4 * K ^ 2)) ^ 2 +
      z.im ^ 2 / ((K - 1) / (4 * K)) ^ 2 < 1 := Iff.rfl

/-- Open interior of $E_K^-$. -/
@[expose] def saddleDiskMinus (K : ℝ) : Set ℂ :=
  {z : ℂ | (z.re + (K + 1) / (4 * K ^ 2)) ^ 2 / ((K - 1) / (4 * K ^ 2)) ^ 2 +
    z.im ^ 2 / ((K - 1) / (4 * K)) ^ 2 < 1}

lemma saddleDiskMinus_def (K : ℝ) : saddleDiskMinus K =
    {z : ℂ | (z.re + (K + 1) / (4 * K ^ 2)) ^ 2 / ((K - 1) / (4 * K ^ 2)) ^ 2 +
      z.im ^ 2 / ((K - 1) / (4 * K)) ^ 2 < 1} := rfl

@[simp] lemma mem_saddleDiskMinus_iff (K : ℝ) (z : ℂ) : z ∈ saddleDiskMinus K ↔
    (z.re + (K + 1) / (4 * K ^ 2)) ^ 2 / ((K - 1) / (4 * K ^ 2)) ^ 2 +
      z.im ^ 2 / ((K - 1) / (4 * K)) ^ 2 < 1 := Iff.rfl

private noncomputable def saddleQuadPlus (K : ℝ) (z : ℂ) : ℝ :=
  (z.re - (K + 1) / (4 * K ^ 2)) ^ 2 / ((K - 1) / (4 * K ^ 2)) ^ 2 +
    z.im ^ 2 / ((K - 1) / (4 * K)) ^ 2

private noncomputable def saddleQuadMinus (K : ℝ) (z : ℂ) : ℝ :=
  (z.re + (K + 1) / (4 * K ^ 2)) ^ 2 / ((K - 1) / (4 * K ^ 2)) ^ 2 +
    z.im ^ 2 / ((K - 1) / (4 * K)) ^ 2

private lemma charPoly_one_eq_saddleQuadPlus {K : ℝ} (hK : 1 < K) (z : ℂ) :
    1 - (2 * K ^ 2 * z.re + 2 * K * z.re) + (4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2) =
      ((K - 1) ^ 2 / (4 * K)) * (saddleQuadPlus K z - 1) := by
  have hK0 : K ≠ 0 := by linarith
  have hKm1 : K - 1 ≠ 0 := by linarith
  unfold saddleQuadPlus
  field_simp [hK0, hKm1]; ring

private lemma charPoly_neg_one_eq_saddleQuadMinus {K : ℝ} (hK : 1 < K) (z : ℂ) :
    1 + (2 * K ^ 2 * z.re + 2 * K * z.re) + (4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2) =
      ((K - 1) ^ 2 / (4 * K)) * (saddleQuadMinus K z - 1) := by
  have hK0 : K ≠ 0 := by linarith
  have hKm1 : K - 1 ≠ 0 := by linarith
  unfold saddleQuadMinus
  field_simp [hK0, hKm1]; ring

/-- **Lemma 6.3 (part 1)** (`\label{lem:fp3}`): One of the eigenvalues equals $1$ if and only if
$z \in E_K^+$. -/
theorem jacEig_eq_one_iff_mem_saddleEllipsePlus {K : ℝ} (hK : 1 < K) (z : ℂ) :
    (jacEig1 K z = 1 ∨ jacEig2 K z = 1) ↔ z ∈ saddleEllipsePlus K := by
  rw [@eq_comm _ _ 1, @eq_comm _ (jacEig2 K z) 1, ← jacCharPoly_eq_zero_iff]
  have hpoly : jacCharPoly K z 1 =
      (((1 - (2 * K ^ 2 * z.re + 2 * K * z.re) +
        (4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2) : ℝ) : ℂ)) := by
    rw [jacCharPoly_apply]; push_cast; ring
  rw [hpoly, Complex.ofReal_eq_zero, charPoly_one_eq_saddleQuadPlus hK, mul_eq_zero, sub_eq_zero]
  have hpos : (K - 1) ^ 2 / (4 * K) ≠ 0 := by positivity
  simp [hpos, mem_saddleEllipsePlus_iff, saddleQuadPlus]

/-- **Lemma 6.3 (part 2)** (`\label{lem:fp3}`): One of the eigenvalues equals $-1$ if and only if
$z \in E_K^-$. -/
theorem jacEig_eq_neg_one_iff_mem_saddleEllipseMinus {K : ℝ} (hK : 1 < K) (z : ℂ) :
    (jacEig1 K z = -1 ∨ jacEig2 K z = -1) ↔ z ∈ saddleEllipseMinus K := by
  rw [@eq_comm _ _ (-1), @eq_comm _ (jacEig2 K z) (-1), ← jacCharPoly_eq_zero_iff]
  have hpoly : jacCharPoly K z (-1) =
      (((1 + (2 * K ^ 2 * z.re + 2 * K * z.re) +
        (4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2) : ℝ) : ℂ)) := by
    rw [jacCharPoly_apply]; push_cast; ring
  rw [hpoly, Complex.ofReal_eq_zero, charPoly_neg_one_eq_saddleQuadMinus hK, mul_eq_zero,
    sub_eq_zero]
  have hpos : (K - 1) ^ 2 / (4 * K) ≠ 0 := by positivity
  simp [hpos, mem_saddleEllipseMinus_iff, saddleQuadMinus]

private lemma re_pos_of_saddleQuadPlus_le_one {K : ℝ} (hK : 1 < K) {z : ℂ}
    (hz : saddleQuadPlus K z ≤ 1) : 0 < z.re := by
  unfold saddleQuadPlus at hz
  have hy : 0 ≤ z.im ^ 2 / ((K - 1) / (4 * K)) ^ 2 := by positivity
  have hx : (z.re - (K + 1) / (4 * K ^ 2)) ^ 2 / ((K - 1) / (4 * K ^ 2)) ^ 2 ≤ 1 := by linarith
  have hx2 : (z.re - (K + 1) / (4 * K ^ 2)) ^ 2 ≤ ((K - 1) / (4 * K ^ 2)) ^ 2 :=
    (div_le_one (by positivity)).mp hx
  have habs := abs_le_of_sq_le_sq' hx2 (by positivity : 0 ≤ (K - 1) / (4 * K ^ 2))
  have h1 : (2 * K ^ 2)⁻¹ ≤ z.re := by
    have : (K + 1) / (4 * K ^ 2) - (K - 1) / (4 * K ^ 2) = (2 * K ^ 2)⁻¹ := by
      field_simp [show K ≠ 0 by linarith]; ring
    linarith [habs.1]
  exact lt_of_lt_of_le (by positivity) h1

private lemma re_neg_of_saddleQuadMinus_le_one {K : ℝ} (hK : 1 < K) {z : ℂ}
    (hz : saddleQuadMinus K z ≤ 1) : z.re < 0 := by
  unfold saddleQuadMinus at hz
  have hy : 0 ≤ z.im ^ 2 / ((K - 1) / (4 * K)) ^ 2 := by positivity
  have hx : (z.re + (K + 1) / (4 * K ^ 2)) ^ 2 / ((K - 1) / (4 * K ^ 2)) ^ 2 ≤ 1 := by linarith
  have hx2 : (z.re + (K + 1) / (4 * K ^ 2)) ^ 2 ≤ ((K - 1) / (4 * K ^ 2)) ^ 2 :=
    (div_le_one (by positivity)).mp hx
  have habs := abs_le_of_sq_le_sq' hx2 (by positivity : 0 ≤ (K - 1) / (4 * K ^ 2))
  have h1 : z.re ≤ -((2 * K ^ 2)⁻¹) := by
    have : (K - 1) / (4 * K ^ 2) - (K + 1) / (4 * K ^ 2) = -((2 * K ^ 2)⁻¹) := by
      field_simp [show K ≠ 0 by linarith]; ring
    linarith [habs.2]
  exact lt_of_le_of_lt h1 (neg_lt_zero.mpr (by positivity))

/-- $E_K^+$ lies in the open right half-plane $\mathrm{Re}(z) > 0$ (`BF_greens.tex` line 769). -/
theorem saddleEllipsePlus_subset_rightHalfPlane {K : ℝ} (hK : 1 < K) :
    saddleEllipsePlus K ⊆ {z : ℂ | 0 < z.re} := fun _ hz ↦
  re_pos_of_saddleQuadPlus_le_one hK (le_of_eq hz)

/-- $E_K^-$ lies in the open left half-plane $\mathrm{Re}(z) < 0$ (`BF_greens.tex` line 769). -/
theorem saddleEllipseMinus_subset_leftHalfPlane {K : ℝ} (hK : 1 < K) :
    saddleEllipseMinus K ⊆ {z : ℂ | z.re < 0} := fun _ hz ↦
  re_neg_of_saddleQuadMinus_le_one hK (le_of_eq hz)

/-! ### 7. Lemma 6.4: Four Tangency Points -/

/-- One of the four tangency points $\left(\frac{s_x}{K(K+1)},
\frac{s_y (K-1)}{2\sqrt{K}(K+1)}\right)$ (`\label{lem:fp4}`). -/
@[expose] noncomputable def tangencyPt (K sx sy : ℝ) : ℂ :=
  ((sx / (K * (K + 1)) : ℝ) : ℂ) +
    Complex.I * ((sy * (K - 1) / (2 * Real.sqrt K * (K + 1)) : ℝ) : ℂ)

lemma tangencyPt_def (K sx sy : ℝ) : tangencyPt K sx sy =
    ((sx / (K * (K + 1)) : ℝ) : ℂ) +
      Complex.I * ((sy * (K - 1) / (2 * Real.sqrt K * (K + 1)) : ℝ) : ℂ) := by
  rw [tangencyPt]

@[simp] lemma tangencyPt_re (K sx sy : ℝ) : (tangencyPt K sx sy).re = sx / (K * (K + 1)) := by
  unfold tangencyPt
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

@[simp] lemma tangencyPt_im (K sx sy : ℝ) :
    (tangencyPt K sx sy).im = sy * (K - 1) / (2 * Real.sqrt K * (K + 1)) := by
  unfold tangencyPt
  rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma tangencyPt_on_eigenLines {K : ℝ} (hK : 1 < K) (sx sy : ℝ) :
    (sy = sx → tangencyPt K sx sy ∈ eigenLinePlus K) ∧
      (sy = -sx → tangencyPt K sx sy ∈ eigenLineMinus K) := by
  have hK0 : K ≠ 0 := by linarith
  have hKp1 : K + 1 ≠ 0 := by linarith
  have hsk : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [mem_eigenLinePlus_iff, tangencyPt_im, tangencyPt_re, h]
    field_simp [hK0, hKp1, hsk]
    rw [Real.sq_sqrt (by linarith)]
  · simp only [mem_eigenLineMinus_iff, tangencyPt_im, tangencyPt_re, h]
    field_simp [hK0, hKp1, hsk]
    rw [Real.sq_sqrt (by linarith)]

private lemma tangencyPt_mem_saddleEllipsePlus {K : ℝ} (hK : 1 < K) (sy : ℝ) (hsy : sy ^ 2 = 1) :
    tangencyPt K 1 sy ∈ saddleEllipsePlus K := by
  rw [← jacEig_eq_one_iff_mem_saddleEllipsePlus hK, @eq_comm _ _ 1,
    @eq_comm _ (jacEig2 K (tangencyPt K 1 sy)) 1, ← jacCharPoly_eq_zero_iff, jacCharPoly_apply]
  have hpoly : (1 : ℂ) ^ 2 -
      ((2 * K ^ 2 * (tangencyPt K 1 sy).re + 2 * K * (tangencyPt K 1 sy).re : ℝ) : ℂ) * 1 +
      ((4 * K ^ 3 * (tangencyPt K 1 sy).re ^ 2 +
        4 * K * (tangencyPt K 1 sy).im ^ 2 : ℝ) : ℂ) =
      (((1 - (2 * K ^ 2 * (tangencyPt K 1 sy).re + 2 * K * (tangencyPt K 1 sy).re) +
        (4 * K ^ 3 * (tangencyPt K 1 sy).re ^ 2 +
          4 * K * (tangencyPt K 1 sy).im ^ 2) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hpoly, Complex.ofReal_eq_zero, tangencyPt_re, tangencyPt_im]
  have hsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt (by linarith)
  have hK0 : K ≠ 0 := by linarith
  have hKp1 : K + 1 ≠ 0 := by linarith
  have hsk : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  field_simp [hK0, hKp1, hsk]
  rw [hsy, hsq]; ring

private lemma tangencyPt_mem_saddleEllipseMinus {K : ℝ} (hK : 1 < K) (sy : ℝ) (hsy : sy ^ 2 = 1) :
    tangencyPt K (-1) sy ∈ saddleEllipseMinus K := by
  rw [← jacEig_eq_neg_one_iff_mem_saddleEllipseMinus hK, @eq_comm _ _ (-1),
    @eq_comm _ (jacEig2 K (tangencyPt K (-1) sy)) (-1), ← jacCharPoly_eq_zero_iff,
    jacCharPoly_apply]
  have hpoly : (-1 : ℂ) ^ 2 -
      ((2 * K ^ 2 * (tangencyPt K (-1) sy).re +
        2 * K * (tangencyPt K (-1) sy).re : ℝ) : ℂ) * (-1) +
      ((4 * K ^ 3 * (tangencyPt K (-1) sy).re ^ 2 +
        4 * K * (tangencyPt K (-1) sy).im ^ 2 : ℝ) : ℂ) =
      (((1 + (2 * K ^ 2 * (tangencyPt K (-1) sy).re +
        2 * K * (tangencyPt K (-1) sy).re) +
        (4 * K ^ 3 * (tangencyPt K (-1) sy).re ^ 2 +
          4 * K * (tangencyPt K (-1) sy).im ^ 2) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hpoly, Complex.ofReal_eq_zero, tangencyPt_re, tangencyPt_im]
  have hsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt (by linarith)
  have hK0 : K ≠ 0 := by linarith
  have hKp1 : K + 1 ≠ 0 := by linarith
  have hsk : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  field_simp [hK0, hKp1, hsk]
  rw [hsy, hsq]; ring

private lemma tangencyPt_mem_neutralEllipse {K : ℝ} (hK : 1 < K) (sx sy : ℝ)
    (hsx : sx ^ 2 = 1) (hsy : sy ^ 2 = 1) :
    tangencyPt K sx sy ∈ neutralEllipse K := by
  have hsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt (by linarith)
  have hK0 : K ≠ 0 := by linarith
  have hKp1 : K + 1 ≠ 0 := by linarith
  have hsk : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  simp only [mem_neutralEllipse_iff, tangencyPt_re, tangencyPt_im]
  field_simp [hK0, hKp1, hsk]
  rw [hsx, hsy, hsq]; ring

private lemma eigenLine_im_sq {K : ℝ} (hK : 1 < K) {z : ℂ}
    (hl : z.im = Real.sqrt K * (K - 1) * z.re / 2 ∨ z.im = -(Real.sqrt K * (K - 1) * z.re / 2)) :
    4 * K * z.im ^ 2 = K ^ 2 * (K - 1) ^ 2 * z.re ^ 2 := by
  have hsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt (by linarith)
  rcases hl with h1 | h2
  · rw [h1]; calc 4 * K * (Real.sqrt K * (K - 1) * z.re / 2) ^ 2
        = (Real.sqrt K ^ 2) * K * (K - 1) ^ 2 * z.re ^ 2 := by ring
      _ = K ^ 2 * (K - 1) ^ 2 * z.re ^ 2 := by rw [hsq]; ring
  · rw [h2]; calc 4 * K * (-(Real.sqrt K * (K - 1) * z.re / 2)) ^ 2
        = (Real.sqrt K ^ 2) * K * (K - 1) ^ 2 * z.re ^ 2 := by ring
      _ = K ^ 2 * (K - 1) ^ 2 * z.re ^ 2 := by rw [hsq]; ring

private lemma saddleEllipsePlus_inter_line_aux {K : ℝ} (hK : 1 < K) {z : ℂ}
    (he : z ∈ saddleEllipsePlus K)
    (hl : z.im = Real.sqrt K * (K - 1) * z.re / 2 ∨ z.im = -(Real.sqrt K * (K - 1) * z.re / 2)) :
    z.re = 1 / (K * (K + 1)) := by
  have hy2 := eigenLine_im_sq hK hl
  have hq : saddleQuadPlus K z - 1 = 0 := sub_eq_zero.mpr he
  have hpoly := charPoly_one_eq_saddleQuadPlus hK z
  rw [hq, mul_zero] at hpoly
  have hsq_eq : (K * (K + 1) * z.re - 1) ^ 2 = 0 := by linear_combination hpoly - hy2
  have hlin : K * (K + 1) * z.re - 1 = 0 := eq_zero_of_pow_eq_zero hsq_eq
  exact eq_div_of_mul_eq (mul_ne_zero (by linarith) (by linarith)) (by linear_combination hlin)

private lemma saddleEllipseMinus_inter_line_aux {K : ℝ} (hK : 1 < K) {z : ℂ}
    (he : z ∈ saddleEllipseMinus K)
    (hl : z.im = Real.sqrt K * (K - 1) * z.re / 2 ∨ z.im = -(Real.sqrt K * (K - 1) * z.re / 2)) :
    z.re = -1 / (K * (K + 1)) := by
  have hy2 := eigenLine_im_sq hK hl
  have hq : saddleQuadMinus K z - 1 = 0 := sub_eq_zero.mpr he
  have hpoly := charPoly_neg_one_eq_saddleQuadMinus hK z
  rw [hq, mul_zero] at hpoly
  have hsq_eq : (K * (K + 1) * z.re + 1) ^ 2 = 0 := by linear_combination hpoly - hy2
  have hlin : K * (K + 1) * z.re + 1 = 0 := eq_zero_of_pow_eq_zero hsq_eq
  exact eq_div_of_mul_eq (mul_ne_zero (by linarith) (by linarith)) (by linear_combination hlin)

/-- **Lemma 6.4** (`\label{lem:fp4}`): Unique intersection of $E_K^+$ and $L_K^+$. -/
theorem saddleEllipsePlus_inter_eigenLinePlus {K : ℝ} (hK : 1 < K) :
    saddleEllipsePlus K ∩ eigenLinePlus K = {tangencyPt K 1 1} := by
  ext z
  simp only [mem_inter_iff, mem_singleton_iff]
  refine ⟨fun ⟨he, hl⟩ ↦ ?_, fun h ↦ h ▸ ⟨tangencyPt_mem_saddleEllipsePlus hK 1 (by norm_num),
    (tangencyPt_on_eigenLines hK 1 1).1 rfl⟩⟩
  have hx := saddleEllipsePlus_inter_line_aux hK he (Or.inl hl)
  have hy : z.im = (tangencyPt K 1 1).im := by
    conv_lhs => rw [hl, hx]
    have hton := (tangencyPt_on_eigenLines hK 1 1).1 rfl
    rw [mem_eigenLinePlus_iff, tangencyPt_re] at hton
    exact hton.symm
  exact Complex.ext (hx.trans (tangencyPt_re K 1 1).symm) hy

/-- **Lemma 6.4** (`\label{lem:fp4}`): Unique intersection of $E_K^+$ and $L_K^-$. -/
theorem saddleEllipsePlus_inter_eigenLineMinus {K : ℝ} (hK : 1 < K) :
    saddleEllipsePlus K ∩ eigenLineMinus K = {tangencyPt K 1 (-1)} := by
  ext z
  simp only [mem_inter_iff, mem_singleton_iff]
  refine ⟨fun ⟨he, hl⟩ ↦ ?_, fun h ↦ h ▸ ⟨tangencyPt_mem_saddleEllipsePlus hK (-1) (by norm_num),
    (tangencyPt_on_eigenLines hK 1 (-1)).2 rfl⟩⟩
  have hx := saddleEllipsePlus_inter_line_aux hK he (Or.inr hl)
  have hy : z.im = (tangencyPt K 1 (-1)).im := by
    conv_lhs => rw [hl, hx]
    have hton := (tangencyPt_on_eigenLines hK 1 (-1)).2 rfl
    rw [mem_eigenLineMinus_iff, tangencyPt_re] at hton
    exact hton.symm
  exact Complex.ext (hx.trans (tangencyPt_re K 1 (-1)).symm) hy

/-- **Lemma 6.4** (`\label{lem:fp4}`): Unique intersection of $E_K^-$ and $L_K^+$. -/
theorem saddleEllipseMinus_inter_eigenLinePlus {K : ℝ} (hK : 1 < K) :
    saddleEllipseMinus K ∩ eigenLinePlus K = {tangencyPt K (-1) (-1)} := by
  ext z
  simp only [mem_inter_iff, mem_singleton_iff]
  refine ⟨fun ⟨he, hl⟩ ↦ ?_, fun h ↦ h ▸ ⟨tangencyPt_mem_saddleEllipseMinus hK (-1) (by norm_num),
    (tangencyPt_on_eigenLines hK (-1) (-1)).1 rfl⟩⟩
  have hx := saddleEllipseMinus_inter_line_aux hK he (Or.inl hl)
  have hy : z.im = (tangencyPt K (-1) (-1)).im := by
    conv_lhs => rw [hl, hx]
    have hton := (tangencyPt_on_eigenLines hK (-1) (-1)).1 rfl
    rw [mem_eigenLinePlus_iff, tangencyPt_re] at hton
    exact hton.symm
  exact Complex.ext (hx.trans (tangencyPt_re K (-1) (-1)).symm) hy

/-- **Lemma 6.4** (`\label{lem:fp4}`): Unique intersection of $E_K^-$ and $L_K^-$. -/
theorem saddleEllipseMinus_inter_eigenLineMinus {K : ℝ} (hK : 1 < K) :
    saddleEllipseMinus K ∩ eigenLineMinus K = {tangencyPt K (-1) 1} := by
  ext z
  simp only [mem_inter_iff, mem_singleton_iff]
  refine ⟨fun ⟨he, hl⟩ ↦ ?_, fun h ↦ h ▸ ⟨tangencyPt_mem_saddleEllipseMinus hK 1 (by norm_num),
    (tangencyPt_on_eigenLines hK (-1) 1).2 (by norm_num)⟩⟩
  have hx := saddleEllipseMinus_inter_line_aux hK he (Or.inr hl)
  have hy : z.im = (tangencyPt K (-1) 1).im := by
    conv_lhs => rw [hl, hx]
    have hton := (tangencyPt_on_eigenLines hK (-1) 1).2 (by norm_num)
    rw [mem_eigenLineMinus_iff, tangencyPt_re] at hton
    exact hton.symm
  exact Complex.ext (hx.trans (tangencyPt_re K (-1) 1).symm) hy

/-- **Lemma 6.4 (second part)** (`\label{lem:fp4}`): $\gamma_K \cap (L_K^+ \cup L_K^-)$ consists of
the exact same four tangency points. -/
theorem neutralEllipse_inter_eigenLines {K : ℝ} (hK : 1 < K) :
    neutralEllipse K ∩ (eigenLinePlus K ∪ eigenLineMinus K) =
      {tangencyPt K 1 1, tangencyPt K 1 (-1), tangencyPt K (-1) (-1), tangencyPt K (-1) 1} := by
  have hK0 : K ≠ 0 := by linarith
  have hKp1 : K + 1 ≠ 0 := by linarith
  ext z
  simp only [mem_inter_iff, mem_neutralEllipse_iff, mem_union, mem_eigenLinePlus_iff,
    mem_eigenLineMinus_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hg, hl⟩
    have hy2 := eigenLine_im_sq hK hl
    have hkx : (K * (K + 1) * z.re) ^ 2 = 1 ^ 2 := by linear_combination hg - hy2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hkx with hx1 | hx2
    · have hx : z.re = 1 / (K * (K + 1)) :=
        eq_div_of_mul_eq (mul_ne_zero hK0 hKp1) (by linear_combination hx1)
      rcases hl with hp | hm
      · left; refine Complex.ext (hx.trans (tangencyPt_re K 1 1).symm) ?_
        conv_lhs => rw [hp, hx]
        have hton := (tangencyPt_on_eigenLines hK 1 1).1 rfl
        rw [mem_eigenLinePlus_iff, tangencyPt_re] at hton
        exact hton.symm
      · right; left; refine Complex.ext (hx.trans (tangencyPt_re K 1 (-1)).symm) ?_
        conv_lhs => rw [hm, hx]
        have hton := (tangencyPt_on_eigenLines hK 1 (-1)).2 rfl
        rw [mem_eigenLineMinus_iff, tangencyPt_re] at hton
        exact hton.symm
    · have hx : z.re = -1 / (K * (K + 1)) :=
        eq_div_of_mul_eq (mul_ne_zero hK0 hKp1) (by linear_combination hx2)
      rcases hl with hp | hm
      · right; right; left; refine Complex.ext (hx.trans (tangencyPt_re K (-1) (-1)).symm) ?_
        conv_lhs => rw [hp, hx]
        have hton := (tangencyPt_on_eigenLines hK (-1) (-1)).1 rfl
        rw [mem_eigenLinePlus_iff, tangencyPt_re] at hton
        exact hton.symm
      · right; right; right; refine Complex.ext (hx.trans (tangencyPt_re K (-1) 1).symm) ?_
        conv_lhs => rw [hm, hx]
        have hton := (tangencyPt_on_eigenLines hK (-1) 1).2 (by norm_num)
        rw [mem_eigenLineMinus_iff, tangencyPt_re] at hton
        exact hton.symm
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨tangencyPt_mem_neutralEllipse hK 1 1 (by norm_num) (by norm_num),
        Or.inl ((tangencyPt_on_eigenLines hK 1 1).1 rfl)⟩
    · exact ⟨tangencyPt_mem_neutralEllipse hK 1 (-1) (by norm_num) (by norm_num),
        Or.inr ((tangencyPt_on_eigenLines hK 1 (-1)).2 rfl)⟩
    · exact ⟨tangencyPt_mem_neutralEllipse hK (-1) (-1) (by norm_num) (by norm_num),
        Or.inl ((tangencyPt_on_eigenLines hK (-1) (-1)).1 rfl)⟩
    · exact ⟨tangencyPt_mem_neutralEllipse hK (-1) 1 (by norm_num) (by norm_num),
        Or.inr ((tangencyPt_on_eigenLines hK (-1) 1).2 (by norm_num))⟩

/-! ### 8. Theorem 6.5 (Sharp Repaired) and Boundary Counterexamples -/

private lemma closure_sublevel_quad_eq {f : ℂ → ℝ} (hf : Continuous f) {w₀ : ℂ}
    (_hw₀ : f w₀ < 1)
    (hscale : ∀ (t : ℝ) (z : ℂ), 0 ≤ t → t < 1 → f z ≤ 1 →
      f (w₀ + t • (z - w₀)) < 1) :
    closure {z : ℂ | f z < 1} = {z : ℂ | f z ≤ 1} := by
  apply Subset.antisymm
  · exact (isClosed_le hf continuous_const).closure_subset_iff.mpr fun _ hz ↦ le_of_lt hz
  · intro z hz
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ w₀ + (1 - 1 / ((n : ℝ) + 2)) • (z - w₀), fun n ↦ ?_, ?_⟩
    · have ht0 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
        have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [sub_nonneg, div_le_one (by positivity)]; linarith
      have ht1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by rw [sub_lt_self_iff]; positivity
      exact hscale _ z ht0 ht1 hz
    · have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hdiv
      have hlim2 : Tendsto (fun n : ℕ ↦ w₀ + (1 - 1 / ((n : ℝ) + 2)) • (z - w₀)) atTop
          (𝓝 (w₀ + (1 : ℝ) • (z - w₀))) :=
        tendsto_const_nhds.add (hlim.smul tendsto_const_nhds)
      simpa using hlim2

private lemma closure_neutralDisk_eq {K : ℝ} (hK : 1 < K) :
    closure (neutralDisk K) = {z : ℂ | 4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2 ≤ 1} := by
  have hcont : Continuous (fun z : ℂ ↦ 4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2) := by fun_prop
  refine closure_sublevel_quad_eq hcont (w₀ := 0) (by simp) fun t z ht0 ht1 hz ↦ ?_
  have ht_sq : t ^ 2 < 1 := by nlinarith
  have hnonneg : 0 ≤ 4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2 := by positivity
  simp only [zero_add, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.mul_im, add_zero]
  have hid : 4 * K ^ 3 * (t * z.re) ^ 2 + 4 * K * (t * z.im) ^ 2 =
      t ^ 2 * (4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2) := by ring
  rw [hid]; nlinarith

private lemma closure_saddleDiskPlus_eq {K : ℝ} (hK : 1 < K) :
    closure (saddleDiskPlus K) = {z : ℂ | saddleQuadPlus K z ≤ 1} := by
  have hcont : Continuous (saddleQuadPlus K) := by unfold saddleQuadPlus; fun_prop
  let w₀ : ℂ := (((K + 1) / (4 * K ^ 2) : ℝ) : ℂ)
  have hw₀ : saddleQuadPlus K w₀ < 1 := by
    rw [saddleQuadPlus, Complex.ofReal_re, Complex.ofReal_im]; simp
  refine closure_sublevel_quad_eq hcont hw₀ fun t z ht0 ht1 hz ↦ ?_
  change saddleQuadPlus K z ≤ 1 at hz
  have ht_sq : t ^ 2 < 1 := by nlinarith
  have hnonneg : 0 ≤ saddleQuadPlus K z := by unfold saddleQuadPlus; positivity
  have hid : saddleQuadPlus K (w₀ + t • (z - w₀)) = t ^ 2 * saddleQuadPlus K z := by
    simp only [saddleQuadPlus, w₀, Complex.add_re, Complex.ofReal_re, Complex.real_smul,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, add_sub_cancel_left,
      Complex.add_im, zero_add, Complex.sub_im, Complex.mul_im]
    ring
  change saddleQuadPlus K (w₀ + t • (z - w₀)) < 1
  rw [hid]; nlinarith

private lemma closure_saddleDiskMinus_eq {K : ℝ} (hK : 1 < K) :
    closure (saddleDiskMinus K) = {z : ℂ | saddleQuadMinus K z ≤ 1} := by
  have hcont : Continuous (saddleQuadMinus K) := by unfold saddleQuadMinus; fun_prop
  let w₀ : ℂ := ((-((K + 1) / (4 * K ^ 2)) : ℝ) : ℂ)
  have hw₀ : saddleQuadMinus K w₀ < 1 := by
    rw [saddleQuadMinus, Complex.ofReal_re, Complex.ofReal_im]; simp
  refine closure_sublevel_quad_eq hcont hw₀ fun t z ht0 ht1 hz ↦ ?_
  change saddleQuadMinus K z ≤ 1 at hz
  have ht_sq : t ^ 2 < 1 := by nlinarith
  have hnonneg : 0 ≤ saddleQuadMinus K z := by unfold saddleQuadMinus; positivity
  have hid : saddleQuadMinus K (w₀ + t • (z - w₀)) = t ^ 2 * saddleQuadMinus K z := by
    simp only [saddleQuadMinus, w₀, Complex.add_re, Complex.ofReal_re, Complex.real_smul,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im,
      zero_add, Complex.sub_im, Complex.mul_im]
    have hre : -((K + 1) / (4 * K ^ 2)) + t * (z.re - -((K + 1) / (4 * K ^ 2))) +
        (K + 1) / (4 * K ^ 2) = t * (z.re + (K + 1) / (4 * K ^ 2)) := by ring
    rw [hre]; ring
  change saddleQuadMinus K (w₀ + t • (z - w₀)) < 1
  rw [hid]; nlinarith

private lemma real_eig_vieta {K : ℝ} {z : ℂ} (him1 : (jacEig1 K z).im = 0)
    (him2 : (jacEig2 K z).im = 0) :
    (jacEig1 K z).re + (jacEig2 K z).re = 2 * K ^ 2 * z.re + 2 * K * z.re ∧
      (jacEig1 K z).re * (jacEig2 K z).re = 4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2 ∧
      ‖jacEig1 K z‖ = |(jacEig1 K z).re| ∧ ‖jacEig2 K z‖ = |(jacEig2 K z).re| := by
  have hadd := congrArg Complex.re (jacEig_add K z)
  have hmul := congrArg Complex.re (jacEig_mul K z)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, him1, him2, mul_zero,
    sub_zero] at hadd hmul
  have hn1 : ‖jacEig1 K z‖ = |(jacEig1 K z).re| := by
    have hz1 : jacEig1 K z = ((jacEig1 K z).re : ℂ) := Complex.ext rfl him1
    rw [hz1, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
  have hn2 : ‖jacEig2 K z‖ = |(jacEig2 K z).re| := by
    have hz2 : jacEig2 K z = ((jacEig2 K z).re : ℂ) := Complex.ext rfl him2
    rw [hz2, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
  exact ⟨hadd, hmul, hn1, hn2⟩

/-- **Theorem 6.5 (a)** (`\label{thm:classify}`, sharp repaired): A fixed point in
$A_K \setminus \overline{(E_K^+ \cup E_K^-)}$ (where $E_K^\pm$ denote the open elliptic interiors)
is attracting. -/
theorem classify_fixedPt_attracting {K : ℝ} (hK : 1 < K) {c z : ℂ}
    (hfix : qrQuad K 0 c z = z)
    (hz : z ∈ neutralDisk K \ closure (saddleDiskPlus K ∪ saddleDiskMinus K)) :
    IsAttractingFixedPt K c z := by
  refine ⟨hfix, norm_jacEig1_le_norm_jacEig2 K z, ?_⟩
  rw [Set.mem_sdiff, closure_union, closure_saddleDiskPlus_eq hK, closure_saddleDiskMinus_eq hK,
    mem_union, not_or] at hz
  obtain ⟨hdisk, hnotp, hnotm⟩ := hz
  rw [mem_neutralDisk_iff] at hdisk
  by_cases hsec : z ∈ sectorPlus K ∪ sectorMinus K
  · obtain ⟨_, hn2⟩ := norm_sq_jacEig_of_mem_sectors hK hsec
    have : ‖jacEig2 K z‖ ^ 2 < 1 ^ 2 := by linarith
    exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp this
  · obtain ⟨him1, him2⟩ := jacEig_real_of_not_mem_sectors hK hsec
    obtain ⟨hadd, hmul, _, hn2⟩ := real_eig_vieta him1 him2
    have hqp : 0 < 1 - (2 * K ^ 2 * z.re + 2 * K * z.re) +
        (4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2) := by
      rw [charPoly_one_eq_saddleQuadPlus hK]
      exact mul_pos (by positivity) (sub_pos.mpr (not_le.mp hnotp))
    have hqm : 0 < 1 + (2 * K ^ 2 * z.re + 2 * K * z.re) +
        (4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2) := by
      rw [charPoly_neg_one_eq_saddleQuadMinus hK]
      exact mul_pos (by positivity) (sub_pos.mpr (not_le.mp hnotm))
    have hfac1 : 0 < (1 - (jacEig1 K z).re) * (1 - (jacEig2 K z).re) := by linarith
    have hfac2 : 0 < (1 + (jacEig1 K z).re) * (1 + (jacEig2 K z).re) := by linarith
    rw [hn2, abs_lt]
    constructor <;> nlinarith

/-- **Theorem 6.5 (b)** (`\label{thm:classify}`, sharp repaired): A fixed point in
$\mathbb{C} \setminus \overline{(A_K \cup E_K^+ \cup E_K^-)}$ is repelling. -/
theorem classify_fixedPt_repelling {K : ℝ} (hK : 1 < K) {c z : ℂ}
    (hfix : qrQuad K 0 c z = z)
    (hz : z ∈ (closure (neutralDisk K ∪ saddleDiskPlus K ∪ saddleDiskMinus K))ᶜ) :
    IsRepellingFixedPt K c z := by
  refine ⟨hfix, ?_, norm_jacEig1_le_norm_jacEig2 K z⟩
  rw [mem_compl_iff, closure_union, closure_union, closure_neutralDisk_eq hK,
    closure_saddleDiskPlus_eq hK, closure_saddleDiskMinus_eq hK, mem_union, mem_union,
    not_or, not_or] at hz
  obtain ⟨⟨hnotd, hnotp⟩, hnotm⟩ := hz
  have hgt : 1 < 4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2 := not_le.mp hnotd
  by_cases hsec : z ∈ sectorPlus K ∪ sectorMinus K
  · obtain ⟨hn1, _⟩ := norm_sq_jacEig_of_mem_sectors hK hsec
    have : 1 ^ 2 < ‖jacEig1 K z‖ ^ 2 := by linarith
    exact (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp this
  · obtain ⟨him1, him2⟩ := jacEig_real_of_not_mem_sectors hK hsec
    obtain ⟨hadd, hmul, hn1, _⟩ := real_eig_vieta him1 him2
    have hqp : 0 < 1 - (2 * K ^ 2 * z.re + 2 * K * z.re) +
        (4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2) := by
      rw [charPoly_one_eq_saddleQuadPlus hK]
      exact mul_pos (by positivity) (sub_pos.mpr (not_le.mp hnotp))
    have hqm : 0 < 1 + (2 * K ^ 2 * z.re + 2 * K * z.re) +
        (4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2) := by
      rw [charPoly_neg_one_eq_saddleQuadMinus hK]
      exact mul_pos (by positivity) (sub_pos.mpr (not_le.mp hnotm))
    have hfac1 : 0 < (1 - (jacEig1 K z).re) * (1 - (jacEig2 K z).re) := by linarith
    have hfac2 : 0 < (1 + (jacEig1 K z).re) * (1 + (jacEig2 K z).re) := by linarith
    rw [hn1]
    by_contra hle
    push Not at hle
    rw [abs_le] at hle
    have h2_lt : (jacEig2 K z).re < 1 := by
      rcases mul_pos_iff.mp hfac1 with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith [hle.2]
    have h2_gt : -1 < (jacEig2 K z).re := by
      rcases mul_pos_iff.mp hfac2 with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith [hle.1]
    nlinarith

/-- **Theorem 6.5 (c)** (`\label{thm:classify}`, sharp repaired): A fixed point in the open
elliptic union $\mathrm{Int}(E_K^+) \cup \mathrm{Int}(E_K^-)$ is a saddle point. -/
theorem classify_fixedPt_saddle {K : ℝ} (hK : 1 < K) {c z : ℂ}
    (hfix : qrQuad K 0 c z = z)
    (hz : z ∈ saddleDiskPlus K ∪ saddleDiskMinus K) :
    IsSaddleFixedPt K c z := by
  have hnotsec : z ∉ sectorPlus K ∪ sectorMinus K := by
    intro hsec
    obtain ⟨hn1, _⟩ := norm_sq_jacEig_of_mem_sectors hK hsec
    obtain ⟨hconj, _⟩ := (jacEig_conj_iff_mem_sectors hK z).mpr hsec
    have hadd := congrArg Complex.re (jacEig_add K z)
    simp only [Complex.add_re, Complex.ofReal_re, ← hconj, Complex.star_def,
      Complex.conj_re] at hadd
    have hnorm : ‖jacEig1 K z‖ ^ 2 = (jacEig1 K z).re ^ 2 + (jacEig1 K z).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rcases hz with hp | hm
    · have hqp : 1 - (2 * K ^ 2 * z.re + 2 * K * z.re) +
          (4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2) < 0 := by
        rw [charPoly_one_eq_saddleQuadPlus hK]
        exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hp)
      have hsq : 0 ≤ (1 - (jacEig1 K z).re) ^ 2 + (jacEig1 K z).im ^ 2 := by positivity
      have hid : (1 - (jacEig1 K z).re) ^ 2 + (jacEig1 K z).im ^ 2 =
          1 - ((jacEig1 K z).re + (jacEig1 K z).re) +
            ((jacEig1 K z).re ^ 2 + (jacEig1 K z).im ^ 2) := by ring
      linarith
    · have hqm : 1 + (2 * K ^ 2 * z.re + 2 * K * z.re) +
          (4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2) < 0 := by
        rw [charPoly_neg_one_eq_saddleQuadMinus hK]
        exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hm)
      have hsq : 0 ≤ (1 + (jacEig1 K z).re) ^ 2 + (jacEig1 K z).im ^ 2 := by positivity
      have hid : (1 + (jacEig1 K z).re) ^ 2 + (jacEig1 K z).im ^ 2 =
          1 + ((jacEig1 K z).re + (jacEig1 K z).re) +
            ((jacEig1 K z).re ^ 2 + (jacEig1 K z).im ^ 2) := by ring
      linarith
  obtain ⟨him1, him2⟩ := jacEig_real_of_not_mem_sectors hK hnotsec
  obtain ⟨hadd, hmul, hn1, hn2⟩ := real_eig_vieta him1 him2
  have hle := norm_jacEig1_le_norm_jacEig2 K z
  rw [hn1, hn2] at hle
  refine ⟨hfix, ?_⟩
  rw [hn1, hn2]
  rcases hz with hp | hm
  · have hxpos := re_pos_of_saddleQuadPlus_le_one hK (le_of_lt hp)
    have hsum_pos : 0 < (jacEig1 K z).re + (jacEig2 K z).re := by rw [hadd]; positivity
    have hprod_pos : 0 < (jacEig1 K z).re * (jacEig2 K z).re := by rw [hmul]; positivity
    have hqp : 1 - (2 * K ^ 2 * z.re + 2 * K * z.re) +
        (4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2) < 0 := by
      rw [charPoly_one_eq_saddleQuadPlus hK]
      exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hp)
    have hfac : (1 - (jacEig1 K z).re) * (1 - (jacEig2 K z).re) < 0 := by linarith
    have hpos1 : 0 < (jacEig1 K z).re := by nlinarith
    have hpos2 : 0 < (jacEig2 K z).re := by nlinarith
    rw [abs_of_pos hpos1, abs_of_pos hpos2] at hle ⊢
    constructor <;> nlinarith
  · have hxneg := re_neg_of_saddleQuadMinus_le_one hK (le_of_lt hm)
    have hsum_neg : (jacEig1 K z).re + (jacEig2 K z).re < 0 := by
      rw [hadd]
      have : 2 * K ^ 2 * z.re + 2 * K * z.re = (2 * K ^ 2 + 2 * K) * z.re := by ring
      rw [this]
      exact mul_neg_of_pos_of_neg (by positivity) hxneg
    have hprod_pos : 0 < (jacEig1 K z).re * (jacEig2 K z).re := by
      rw [hmul]
      have h1 : 0 < 4 * K ^ 3 * z.re ^ 2 := mul_pos (by positivity) (sq_pos_of_neg hxneg)
      have h2 : 0 ≤ 4 * K * z.im ^ 2 := by positivity
      linarith
    have hqm : 1 + (2 * K ^ 2 * z.re + 2 * K * z.re) +
        (4 * K ^ 3 * z.re ^ 2 + 4 * K * z.im ^ 2) < 0 := by
      rw [charPoly_neg_one_eq_saddleQuadMinus hK]
      exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hm)
    have hfac : (1 + (jacEig1 K z).re) * (1 + (jacEig2 K z).re) < 0 := by linarith
    have hneg1 : (jacEig1 K z).re < 0 := by nlinarith
    have hneg2 : (jacEig2 K z).re < 0 := by nlinarith
    rw [abs_of_neg hneg1, abs_of_neg hneg2] at hle ⊢
    constructor <;> nlinarith

/-- **Theorem 6.5** (`\label{thm:classify}`, sharp interior/closure classification): Combined
attracting, repelling, and saddle classification for fixed points of $H_{K,0,c}$ ($K > 1$). -/
theorem classify_fixedPt {K : ℝ} (hK : 1 < K) {c z : ℂ} (hfix : qrQuad K 0 c z = z) :
    (z ∈ neutralDisk K \ closure (saddleDiskPlus K ∪ saddleDiskMinus K) →
        IsAttractingFixedPt K c z) ∧
      (z ∈ (closure (neutralDisk K ∪ saddleDiskPlus K ∪ saddleDiskMinus K))ᶜ →
        IsRepellingFixedPt K c z) ∧
      (z ∈ saddleDiskPlus K ∪ saddleDiskMinus K → IsSaddleFixedPt K c z) :=
  ⟨classify_fixedPt_attracting hK hfix, classify_fixedPt_repelling hK hfix,
    classify_fixedPt_saddle hK hfix⟩

/-- Boundary counterexample 1 (`BF_greens.tex` line 810): at $K = 2$, $c = 0$, the fixed point
$z_0 = 1/4$ lies on the boundary ellipse $E_2^+$, with eigenvalues $1$ and $2$, so it is not a
saddle point. -/
theorem counterexample_literal_saddleEllipsePlus :
    qrQuad 2 0 0 (1 / 4 : ℂ) = (1 / 4 : ℂ) ∧
      (1 / 4 : ℂ) ∈ saddleEllipsePlus 2 ∧
      jacEig1 2 (1 / 4 : ℂ) = 1 ∧
      jacEig2 2 (1 / 4 : ℂ) = 2 ∧
      ¬ IsSaddleFixedPt 2 0 (1 / 4 : ℂ) := by
  have hfix : qrQuad 2 0 0 (1 / 4 : ℂ) = (1 / 4 : ℂ) := by
    apply Complex.ext <;> simp <;> norm_num
  have hell : (1 / 4 : ℂ) ∈ saddleEllipsePlus 2 := by
    simp only [mem_saddleEllipsePlus_iff]; norm_num
  have he1 : jacEig1 2 (1 / 4 : ℂ) = 1 := by
    have hd : jacDisc 2 (1 / 4 : ℂ) = (1 / 2 : ℝ) ^ 2 := by unfold jacDisc; norm_num
    have hsqrt : Real.sqrt ((1 / 2 : ℝ) ^ 2) = 1 / 2 := Real.sqrt_sq (by norm_num)
    unfold jacEig1 jacHalfTrace jacDiscSqrt
    simp only [hd, hsqrt]
    split_ifs <;> norm_num at *
  have he2 : jacEig2 2 (1 / 4 : ℂ) = 2 := by
    have hd : jacDisc 2 (1 / 4 : ℂ) = (1 / 2 : ℝ) ^ 2 := by unfold jacDisc; norm_num
    have hsqrt : Real.sqrt ((1 / 2 : ℝ) ^ 2) = 1 / 2 := Real.sqrt_sq (by norm_num)
    unfold jacEig2 jacHalfTrace jacDiscSqrt
    simp only [hd, hsqrt]
    split_ifs <;> norm_num at *
  refine ⟨hfix, hell, he1, he2, ?_⟩
  rw [isSaddleFixedPt_iff, he1]; norm_num

/-- Boundary counterexample 2 (`BF_greens.tex` lines 808–810): at $K = 2$, the tangency point
$z_1 = \frac{1}{6} + \frac{i}{6\sqrt{2}} \in \gamma_2 \cap E_2^+ \cap L_2^+$ (with
$c_1 = z_1 - H_{2,0,0}(z_1)$) is a fixed point with $\lambda_1 = \lambda_2 = 1$, so it is neither
attracting, repelling, nor a saddle point. -/
theorem counterexample_literal_tangencyPt :
    let z₁ := tangencyPt 2 1 1
    let c₁ := z₁ - qrQuad 2 0 0 z₁
    qrQuad 2 0 c₁ z₁ = z₁ ∧
      z₁ ∈ neutralEllipse 2 ∩ saddleEllipsePlus 2 ∩ eigenLinePlus 2 ∧
      jacEig1 2 z₁ = 1 ∧
      jacEig2 2 z₁ = 1 ∧
      ¬ IsAttractingFixedPt 2 c₁ z₁ ∧
      ¬ IsRepellingFixedPt 2 c₁ z₁ ∧
      ¬ IsSaddleFixedPt 2 c₁ z₁ := by
  intro z₁ c₁
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hfix : qrQuad 2 0 c₁ z₁ = z₁ := by
    simp only [c₁, qrQuad_apply, quadPoly_apply]; ring
  have hmem_se : z₁ ∈ saddleEllipsePlus 2 ∩ eigenLinePlus 2 := by
    rw [saddleEllipsePlus_inter_eigenLinePlus h12]; exact mem_singleton z₁
  have hmem_ne : z₁ ∈ neutralEllipse 2 := by
    have hsub : z₁ ∈ neutralEllipse 2 ∩ (eigenLinePlus 2 ∪ eigenLineMinus 2) := by
      rw [neutralEllipse_inter_eigenLines h12]; simp [z₁]
    exact hsub.1
  have heq : jacEig1 2 z₁ = jacEig2 2 z₁ :=
    (jacEig_eq_of_mem_eigenLines h12 (Or.inl hmem_se.2)).1
  have hor := (jacEig_eq_one_iff_mem_saddleEllipsePlus h12 z₁).mpr hmem_se.1
  have he1 : jacEig1 2 z₁ = 1 := by
    rcases hor with h | h
    · exact h
    · exact heq.trans h
  have he2 : jacEig2 2 z₁ = 1 := heq.symm.trans he1
  refine ⟨hfix, ⟨⟨hmem_ne, hmem_se.1⟩, hmem_se.2⟩, he1, he2, ?_, ?_, ?_⟩
  · simp [isAttractingFixedPt_iff, he2]
  · simp [isRepellingFixedPt_iff, he1]
  · simp [isSaddleFixedPt_iff, he1]

end Papers.arxiv_2408_11256
