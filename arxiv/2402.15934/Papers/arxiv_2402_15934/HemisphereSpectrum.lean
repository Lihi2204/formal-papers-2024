module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Cerjan, Vasile Lauric, Terry A.
   Loring, "Multivariable pseudospectrum in C⁎-algebras", arXiv:2402.15934,
   https://arxiv.org/abs/2402.15934, DOI: https://doi.org/10.1016/j.jmaa.2025.129241. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2402_15934.Hemisphere

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A Hemisphere as Clifford Spectrum: Transfer Matrix, Calculus Analysis, and Surface Equation

This module completes Section 7 (*A hemisphere as Clifford spectrum*, lines 1159–1176 and
1236–1420) and Appendix A (*Calculations for Example 7.2*, lines 1785–1837) of
`arXiv:2402.15934` (`multvariable_PS.tex`). All results in this
module are proved under standard Lean axioms:

1. **Block-diagonal $x = 0$ analysis and transfer-matrix characterization for $x > 0$**:
   characterization of nonzero $\ell^2(\mathbb{N}, \mathbb{C})$ null vectors of
   `interleavedLocalizer b x z` via the real symmetric $2 \times 2$ transfer matrix
   `hemisphereTransferMatrix x z` and initial vector `hemisphereInitVec b x z`, its trace,
   determinant, eigenvalues $0 < \lambda_- < 1 < \lambda_+$, and contraction eigenspace condition.
2. **The $b = 1$ curves $e(x, z) = 0$, $f(x, z)$, and Appendix A function $f_e(z)$**:
   exclusion of $(x, 0, 1)$ for $x > 0$, positivity of $\partial f / \partial z$, radical
   parameterization $x = |z - 1|^{1/2}(z^2 - z + 1)^{1/4}$ on $e(x, z) = 0$, sign inequalities
   for $f_e(z)$ on $[0, 1]$, $(-\infty, 0]$, and $[1, \infty)$, and the resulting proof of the
   Clifford spectrum surface at $b = 1$.
3. **Complete algebraic proof of the Toeplitz-type Clifford spectrum surface for all $b \ge 0$**:
   polynomial characterization `hemisphereSurfacePoly` of $\Lambda(H_1, H_2, H_3(b))$ for every
   $b \ge 0$, specialized to $0 \le b \le \tfrac{9}{4}$ and $b = 0$.

## Main declarations

- `exists_ne_zero_interleavedLocalizer_zero_iff`,
  `exists_ne_zero_interleavedLocalizer_one_zero_iff`: kernel characterization on the $z$-axis
  ($x = 0$).
- `hemisphereTransferMatrix`, `hemisphereInitVec`, `hemisphereEigenvalueMinus`,
  `hemisphereEigenvaluePlus`, `exists_ne_zero_interleavedLocalizer_pos_iff`: transfer-matrix
  spectral characterization of $\ell^2$ null vectors for $x > 0$, $(x, z) \ne (1, 0)$.
- `hemispherePolyE`, `hemispherePolyF`, `deriv_hemispherePolyF`, `hemisphereAppendixFe`,
  `hemisphereAppendixFe_nonneg_of_mem_Icc`, `hemisphereAppendixFe_nonpos_of_nonpos`,
  `hemisphereAppendixFe_nonneg_of_one_le`, `cliffordSpectrum_hemisphereTuple_one`: the $b = 1$
  polynomials, Appendix A sign analysis, and $b = 1$ Clifford spectrum surface.
- `hemisphereSurfacePoly`, `cliffordSpectrum_hemisphereTuple_zero`,
  `cliffordSpectrum_hemisphereTuple_of_nonneg`: complete algebraic characterization of
  $\Lambda(H_1, H_2, H_3(b))$ for all $b \ge 0$.

## Source correspondence

- `arXiv:2402.15934` (`multvariable_PS.tex`):
  - Example 7.2 (`\label{ex:Three_Toeplitz_type}`, lines 1159–1176):
    `hemisphereSurfacePoly`, `cliffordSpectrum_hemisphereTuple_of_nonneg`,
    `cliffordSpectrum_hemisphereTuple_zero`.
  - Section 7 transfer matrix and $b = 1$ reduction (lines 1236–1420):
    `exists_ne_zero_interleavedLocalizer_zero_iff`,
    `exists_ne_zero_interleavedLocalizer_one_zero_iff`, `hemisphereTransferMatrix`,
    `hemisphereInitVec`, `exists_ne_zero_interleavedLocalizer_pos_iff`,
    `not_mem_cliffordSpectrum_hemisphereTuple_one_of_pos_z_eq_one`,
    `hemispherePolyE`, `hemispherePolyF`, `deriv_hemispherePolyF`.
  - Appendix A (`\label{sec:Finish_Example_b_1}`, lines 1785–1837):
    `hemisphereAppendixFe`, `eq_rpow_of_hemispherePolyE_eq_zero`,
    `hemispherePolyF_eq_hemisphereAppendixFe`, `hemisphereAppendixFe_nonneg_of_mem_Icc`,
    `hemisphereAppendixFe_nonpos_of_nonpos`, `hemisphereAppendixFe_nonneg_of_one_le`,
    `cliffordSpectrum_hemisphereTuple_one`.
-/

public noncomputable section

namespace Papers.arxiv_2402_15934

open scoped ENNReal NNReal lp

/-! ### Block-Diagonal $x = 0$ Case and $2 \times 2$ Transfer-Matrix Eigenvalue Characterization -/

section TransferMatrix

private lemma interleavedLocalizer_eq_zero_iff (b x z : ℝ) (a : lp (fun _ : ℕ ↦ ℂ) 2) :
    interleavedLocalizer b x z a = 0 ↔
      interleavedLocalizer b x z a 0 = 0 ∧
        interleavedLocalizer b x z a 1 = 0 ∧
        (∀ k : ℕ, interleavedLocalizer b x z a (2 * k + 2) = 0) ∧
        (∀ k : ℕ, interleavedLocalizer b x z a (2 * k + 3) = 0) := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1, hev, hod⟩ ↦ ?_⟩
  · simp [h]
  · ext n
    rw [lp.coeFn_zero, Pi.zero_apply]
    rcases n with _ | _ | n
    · exact h0
    · exact h1
    · by_cases hpar : n % 2 = 0
      · have hn : n + 2 = 2 * (n / 2) + 2 := by omega
        rw [hn]; exact hev (n / 2)
      · have hn : n + 2 = 2 * (n / 2) + 3 := by omega
        rw [hn]; exact hod (n / 2)

/-- On the $z$-axis ($x = 0$), `interleavedLocalizer b 0 z` has a nonzero $\ell^2$ kernel vector
if and only if $z = b$ or $z^2 - b z + 1 = 0$. -/
theorem exists_ne_zero_interleavedLocalizer_zero_iff (b z : ℝ) :
    (∃ a : lp (fun _ : ℕ ↦ ℂ) 2, a ≠ 0 ∧ interleavedLocalizer b 0 z a = 0) ↔
      z = b ∨ z ^ 2 - b * z + 1 = 0 := by
  refine ⟨fun ⟨a, ha_ne, ha0⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [interleavedLocalizer_eq_zero_iff] at ha0
    rcases ha0 with ⟨hr0, hr1, hrev, hrod⟩
    simp only [interleavedLocalizer_apply_zero, Complex.ofReal_zero, zero_mul, sub_zero] at hr0
    simp only [interleavedLocalizer_apply_one, Complex.ofReal_zero, neg_zero, zero_mul,
      zero_add] at hr1
    have htail (m : ℕ) : a (2 * m + 3) = 0 ∧ a (2 * m + 4) = 0 := by
      have hm1 := hrod m
      have hm2 := hrev (m + 1)
      simp only [interleavedLocalizer_apply_odd_add_three, Complex.ofReal_zero, neg_zero,
        zero_mul, zero_add] at hm1
      have hidx1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      have hidx2 : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
      rw [interleavedLocalizer_apply_even_add_two] at hm2
      simp only [Complex.ofReal_zero, zero_mul, sub_zero, hidx1, hidx2] at hm2
      have ha3 : a (2 * m + 3) = (z : ℂ) * a (2 * m + 4) := sub_eq_zero.mp hm2
      rw [ha3] at hm1
      have hfac : (((z ^ 2 + 1 : ℝ) : ℂ)) * a (2 * m + 4) = 0 := by
        push_cast; linear_combination hm1
      have hnz : (((z ^ 2 + 1 : ℝ) : ℂ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      have ha4 : a (2 * m + 4) = 0 := (mul_eq_zero.mp hfac).resolve_left hnz
      exact ⟨by rw [ha3, ha4, mul_zero], ha4⟩
    have ha_ge3 (n : ℕ) : a (n + 3) = 0 := by
      by_cases hpar : n % 2 = 0
      · have hn : n + 3 = 2 * (n / 2) + 3 := by omega
        rw [hn]; exact (htail (n / 2)).1
      · have hn : n + 3 = 2 * (n / 2) + 4 := by omega
        rw [hn]; exact (htail (n / 2)).2
    have hr2 := hrev 0
    rw [interleavedLocalizer_apply_even_add_two] at hr2
    simp only [Nat.mul_zero, zero_add, Complex.ofReal_zero, zero_mul, sub_zero] at hr2
    have ha1 : a 1 = (z : ℂ) * a 2 := sub_eq_zero.mp hr2
    rw [ha1, Complex.ofReal_sub] at hr1
    have hquad : (((z ^ 2 - b * z + 1 : ℝ) : ℂ)) * a 2 = 0 := by
      push_cast; linear_combination hr1
    by_contra hnor
    push Not at hnor
    have hbz : (((b - z : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hnor.1))
    have hq_ne : (((z ^ 2 - b * z + 1 : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hnor.2
    have ha0_eq : a 0 = 0 := (mul_eq_zero.mp hr0).resolve_left hbz
    have ha2_eq : a 2 = 0 := (mul_eq_zero.mp hquad).resolve_left hq_ne
    have ha1_eq : a 1 = 0 := by rw [ha1, ha2_eq, mul_zero]
    apply ha_ne
    ext n
    rw [lp.coeFn_zero, Pi.zero_apply]
    rcases n with _ | _ | _ | n
    · exact ha0_eq
    · exact ha1_eq
    · exact ha2_eq
    · exact ha_ge3 n
  · rcases h with rfl | hquad
    · refine ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ), ?_, ?_⟩
      · intro h0
        have h10 := congr_arg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ (f : ℕ → ℂ) 0) h0
        simp at h10
      · rw [interleavedLocalizer_eq_zero_iff]
        refine ⟨by simp, by simp, fun k ↦ ?_, fun k ↦ ?_⟩
        · rw [interleavedLocalizer_apply_even_add_two]; simp [lp.single_apply]
        · rw [interleavedLocalizer_apply_odd_add_three]; simp [lp.single_apply]
    · let a : lp (fun _ : ℕ ↦ ℂ) 2 :=
        (z : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ) +
          lp.single (E := fun _ : ℕ ↦ ℂ) 2 2 (1 : ℂ)
      have ha_eval (n : ℕ) :
          a n = (if n = 1 then (z : ℂ) else 0) + (if n = 2 then 1 else 0) := by
        simp only [a, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          lp.single_apply]
        by_cases h1 : n = 1 <;> by_cases h2 : n = 2 <;> simp [h1, h2]
      refine ⟨a, ?_, ?_⟩
      · intro h0
        have h20 := congr_arg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ (f : ℕ → ℂ) 2) h0
        simp [ha_eval] at h20
      · rw [interleavedLocalizer_eq_zero_iff]
        refine ⟨?_, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
        · rw [interleavedLocalizer_apply_zero, ha_eval 0, ha_eval 1]; simp
        · rw [interleavedLocalizer_apply_one, ha_eval 0, ha_eval 1, ha_eval 2]
          simp only [ ↓reduceIte, Nat.reduceEqDiff, add_zero, zero_add, Complex.ofReal_zero,
            neg_zero, zero_mul, Complex.ofReal_sub]
          have hqC : (((z ^ 2 - b * z + 1 : ℝ) : ℂ)) = 0 := by rw [hquad]; simp
          push_cast at hqC; linear_combination hqC
        · rw [interleavedLocalizer_apply_even_add_two]
          simp only [Complex.ofReal_zero, zero_mul, sub_zero]
          rw [ha_eval, ha_eval]
          rcases k with _ | k
          · simp
          · have h2 : 2 * (k + 1) + 1 ≠ 2 := by omega
            have h3 : 2 * (k + 1) + 2 ≠ 1 := by omega
            simp [h2, h3]
        · rw [interleavedLocalizer_apply_odd_add_three]
          simp only [Complex.ofReal_zero, neg_zero, zero_mul, zero_add]
          rw [ha_eval, ha_eval]
          have h1 : 2 * k + 3 ≠ 1 := by omega
          have h2 : 2 * k + 3 ≠ 2 := by omega
          have h3 : 2 * k + 4 ≠ 1 := by omega
          have h4 : 2 * k + 4 ≠ 2 := by omega
          simp [h1, h2, h3, h4]

/-- At $b = 1$ and $x = 0$, `interleavedLocalizer 1 0 z` has a nonzero $\ell^2$ kernel vector if
and only if $z = 1$. -/
theorem exists_ne_zero_interleavedLocalizer_one_zero_iff (z : ℝ) :
    (∃ a : lp (fun _ : ℕ ↦ ℂ) 2, a ≠ 0 ∧ interleavedLocalizer 1 0 z a = 0) ↔ z = 1 := by
  rw [exists_ne_zero_interleavedLocalizer_zero_iff, one_mul]
  have hpos : z ^ 2 - z + 1 ≠ 0 := by
    have hsq : z ^ 2 - z + 1 = (z - 1 / 2) ^ 2 + 3 / 4 := by ring
    rw [hsq]; positivity
  exact ⟨fun h ↦ h.resolve_right hpos, Or.inl⟩

/-- The $2 \times 2$ real symmetric transfer matrix governing the recurrence of kernel vectors of
`interleavedLocalizer b x z` for $x \ne 0$. -/
def hemisphereTransferMatrix (x z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / x, -z / x], ![-z / x, (x ^ 2 + z ^ 2) / x]]

theorem hemisphereTransferMatrix_def (x z : ℝ) :
    hemisphereTransferMatrix x z =
      Matrix.of ![![1 / x, -z / x], ![-z / x, (x ^ 2 + z ^ 2) / x]] := by rfl

@[simp, grind =]
theorem hemisphereTransferMatrix_apply_zero_zero (x z : ℝ) :
    hemisphereTransferMatrix x z 0 0 = 1 / x := by rfl

@[simp, grind =]
theorem hemisphereTransferMatrix_apply_zero_one (x z : ℝ) :
    hemisphereTransferMatrix x z 0 1 = -z / x := by rfl

@[simp, grind =]
theorem hemisphereTransferMatrix_apply_one_zero (x z : ℝ) :
    hemisphereTransferMatrix x z 1 0 = -z / x := by rfl

@[simp, grind =]
theorem hemisphereTransferMatrix_apply_one_one (x z : ℝ) :
    hemisphereTransferMatrix x z 1 1 = (x ^ 2 + z ^ 2) / x := by rfl

/-- `hemisphereTransferMatrix x z` is a real symmetric $2 \times 2$ matrix. -/
theorem isSymm_hemisphereTransferMatrix (x z : ℝ) :
    (hemisphereTransferMatrix x z).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]

/-- Trace formula $\mathrm{Tr}(M) = \frac{x^2 + z^2 + 1}{x}$ for `hemisphereTransferMatrix x z`. -/
theorem trace_hemisphereTransferMatrix (x z : ℝ) :
    (hemisphereTransferMatrix x z).trace = (x ^ 2 + z ^ 2 + 1) / x := by
  rw [Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, hemisphereTransferMatrix_apply_zero_zero,
    hemisphereTransferMatrix_apply_one_one]
  ring

/-- Determinant formula $\det(M) = 1$ for `hemisphereTransferMatrix x z` when $x \ne 0$. -/
theorem det_hemisphereTransferMatrix {x : ℝ} (hx : x ≠ 0) (z : ℝ) :
    (hemisphereTransferMatrix x z).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [hemisphereTransferMatrix_apply_zero_zero, hemisphereTransferMatrix_apply_zero_one,
    hemisphereTransferMatrix_apply_one_zero, hemisphereTransferMatrix_apply_one_one]
  field_simp [hx]
  ring

/-- For $x > 0$ and $(x, z) \ne (1, 0)$, the trace of `hemisphereTransferMatrix x z` strictly
exceeds $2$. -/
theorem two_lt_trace_hemisphereTransferMatrix {x z : ℝ} (hx : 0 < x)
    (hne : ¬ (x = 1 ∧ z = 0)) :
    2 < (hemisphereTransferMatrix x z).trace := by
  rw [trace_hemisphereTransferMatrix]
  have hnum : 0 < (x - 1) ^ 2 + z ^ 2 := by
    by_contra hle
    push Not at hle
    exact hne ⟨by nlinarith [sq_nonneg (x - 1), sq_nonneg z],
      by nlinarith [sq_nonneg (x - 1), sq_nonneg z]⟩
  have hdiv : 0 < ((x - 1) ^ 2 + z ^ 2) / x := div_pos hnum hx
  have heq : (x ^ 2 + z ^ 2 + 1) / x - 2 = ((x - 1) ^ 2 + z ^ 2) / x := by
    field_simp [hx.ne']; ring
  linarith

/-- Initial vector $v_0 = \bigl[\frac{b - z}{x},\, x + \frac{(b - z)^2}{x}\bigr]^T$ for the
transfer-matrix recurrence of `interleavedLocalizer b x z`. -/
def hemisphereInitVec (b x z : ℝ) : Fin 2 → ℝ :=
  ![(b - z) / x, x + (b - z) ^ 2 / x]

theorem hemisphereInitVec_def (b x z : ℝ) :
    hemisphereInitVec b x z = ![(b - z) / x, x + (b - z) ^ 2 / x] := by rfl

@[simp, grind =]
theorem hemisphereInitVec_apply_zero (b x z : ℝ) :
    hemisphereInitVec b x z 0 = (b - z) / x := by rfl

@[simp, grind =]
theorem hemisphereInitVec_apply_one (b x z : ℝ) :
    hemisphereInitVec b x z 1 = x + (b - z) ^ 2 / x := by rfl

/-- Smaller real eigenvalue $\frac{1}{2}\bigl(\mathrm{Tr}(M) - \sqrt{\mathrm{Tr}(M)^2 - 4}\bigr)$
of `hemisphereTransferMatrix x z`. -/
def hemisphereEigenvalueMinus (x z : ℝ) : ℝ :=
  ((hemisphereTransferMatrix x z).trace -
    Real.sqrt ((hemisphereTransferMatrix x z).trace ^ 2 - 4)) / 2

theorem hemisphereEigenvalueMinus_def (x z : ℝ) :
    hemisphereEigenvalueMinus x z =
      ((hemisphereTransferMatrix x z).trace -
        Real.sqrt ((hemisphereTransferMatrix x z).trace ^ 2 - 4)) / 2 := by rfl

/-- Larger real eigenvalue $\frac{1}{2}\bigl(\mathrm{Tr}(M) + \sqrt{\mathrm{Tr}(M)^2 - 4}\bigr)$
of `hemisphereTransferMatrix x z`. -/
def hemisphereEigenvaluePlus (x z : ℝ) : ℝ :=
  ((hemisphereTransferMatrix x z).trace +
    Real.sqrt ((hemisphereTransferMatrix x z).trace ^ 2 - 4)) / 2

theorem hemisphereEigenvaluePlus_def (x z : ℝ) :
    hemisphereEigenvaluePlus x z =
      ((hemisphereTransferMatrix x z).trace +
        Real.sqrt ((hemisphereTransferMatrix x z).trace ^ 2 - 4)) / 2 := by rfl

/-- For $x > 0$ and $(x, z) \ne (1, 0)$, the eigenvalues of `hemisphereTransferMatrix x z` satisfy
$0 < \lambda_- < 1 < \lambda_+$ and $\lambda_- \lambda_+ = 1$. -/
theorem hemisphereEigenvalue_bounds {x z : ℝ} (hx : 0 < x) (hne : ¬ (x = 1 ∧ z = 0)) :
    0 < hemisphereEigenvalueMinus x z ∧
      hemisphereEigenvalueMinus x z < 1 ∧
      1 < hemisphereEigenvaluePlus x z ∧
      hemisphereEigenvalueMinus x z * hemisphereEigenvaluePlus x z = 1 := by
  have htr : 2 < (hemisphereTransferMatrix x z).trace :=
    two_lt_trace_hemisphereTransferMatrix hx hne
  let tr := (hemisphereTransferMatrix x z).trace
  let d := Real.sqrt (tr ^ 2 - 4)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by nlinarith)
  have hd_sq : d ^ 2 = tr ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hd_lt_tr : d < tr := by nlinarith
  have hd_gt_sub : tr - 2 < d := by nlinarith
  rw [hemisphereEigenvalueMinus_def, hemisphereEigenvaluePlus_def]
  change 0 < (tr - d) / 2 ∧ (tr - d) / 2 < 1 ∧ 1 < (tr + d) / 2 ∧
    ((tr - d) / 2) * ((tr + d) / 2) = 1
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  nlinarith [hd_sq]

private lemma exists_ortho_eigenbasis_transferMatrix {x z : ℝ} (hx : 0 < x)
    (hne : ¬ (x = 1 ∧ z = 0)) :
    ∃ (wMinus wPlus : Fin 2 → ℝ),
      0 < wMinus 0 ^ 2 + wMinus 1 ^ 2 ∧
      0 < wPlus 0 ^ 2 + wPlus 1 ^ 2 ∧
      wMinus 0 * wPlus 0 + wMinus 1 * wPlus 1 = 0 ∧
      (hemisphereTransferMatrix x z).mulVec wMinus =
        hemisphereEigenvalueMinus x z • wMinus ∧
      (hemisphereTransferMatrix x z).mulVec wPlus =
        hemisphereEigenvaluePlus x z • wPlus ∧
      ∀ v : Fin 2 → ℝ, ∃ cMinus cPlus : ℝ, v = cMinus • wMinus + cPlus • wPlus := by
  have htr : 2 < (hemisphereTransferMatrix x z).trace :=
    two_lt_trace_hemisphereTransferMatrix hx hne
  obtain ⟨hlm_pos, hlm_lt, hlp_gt, hprod⟩ := hemisphereEigenvalue_bounds hx hne
  let tr := (hemisphereTransferMatrix x z).trace
  let d := Real.sqrt (tr ^ 2 - 4)
  have hd_sq : d ^ 2 = tr ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hsum : hemisphereEigenvalueMinus x z + hemisphereEigenvaluePlus x z = tr := by
    rw [hemisphereEigenvalueMinus_def, hemisphereEigenvaluePlus_def]; ring
  by_cases hz : z = 0
  · subst hz
    have hx_ne : x ≠ 1 := fun hx1 ↦ hne ⟨hx1, rfl⟩
    have htr_x : tr = x + 1 / x := by
      change (hemisphereTransferMatrix x 0).trace = x + 1 / x
      rw [trace_hemisphereTransferMatrix]; field_simp [hx.ne']; ring
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · have h1x : 1 < 1 / x := (one_lt_div hx).mpr hlt
      have hd_eq : d = 1 / x - x := by
        have hnn : 0 ≤ 1 / x - x := by linarith
        have hsq : (1 / x - x) ^ 2 = tr ^ 2 - 4 := by
          rw [htr_x]; field_simp [hx.ne']; ring
        exact (Real.sqrt_eq_iff_eq_sq (by nlinarith) hnn).mpr hsq.symm
      have hlm_eq : hemisphereEigenvalueMinus x 0 = x := by
        rw [hemisphereEigenvalueMinus_def]; change (tr - d) / 2 = x
        rw [htr_x, hd_eq]; ring
      have hlp_eq : hemisphereEigenvaluePlus x 0 = 1 / x := by
        rw [hemisphereEigenvaluePlus_def]; change (tr + d) / 2 = 1 / x
        rw [htr_x, hd_eq]; ring
      refine ⟨![0, 1], ![1, 0], by norm_num, by norm_num, by norm_num, ?_, ?_, fun v ↦ ?_⟩
      · ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hlm_eq]; field_simp [hx.ne']
      · ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hlp_eq]
      · refine ⟨v 1, v 0, ?_⟩
        ext i; fin_cases i <;> simp
    · have h1x : 1 / x < 1 := (div_lt_one hx).mpr hgt
      have hd_eq : d = x - 1 / x := by
        have hnn : 0 ≤ x - 1 / x := by linarith
        have hsq : (x - 1 / x) ^ 2 = tr ^ 2 - 4 := by
          rw [htr_x]; field_simp [hx.ne']; ring
        exact (Real.sqrt_eq_iff_eq_sq (by nlinarith) hnn).mpr hsq.symm
      have hlm_eq : hemisphereEigenvalueMinus x 0 = 1 / x := by
        rw [hemisphereEigenvalueMinus_def]; change (tr - d) / 2 = 1 / x
        rw [htr_x, hd_eq]; ring
      have hlp_eq : hemisphereEigenvaluePlus x 0 = x := by
        rw [hemisphereEigenvaluePlus_def]; change (tr + d) / 2 = x
        rw [htr_x, hd_eq]; ring
      refine ⟨![1, 0], ![0, 1], by norm_num, by norm_num, by norm_num, ?_, ?_, fun v ↦ ?_⟩
      · ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hlm_eq]
      · ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hlp_eq]; field_simp [hx.ne']
      · refine ⟨v 0, v 1, ?_⟩
        ext i; fin_cases i <;> simp
  · let p : ℝ := 1 / x
    let q : ℝ := -z / x
    let s : ℝ := (x ^ 2 + z ^ 2) / x
    let lm := hemisphereEigenvalueMinus x z
    let lp_val := hemisphereEigenvaluePlus x z
    have hq_ne : q ≠ 0 := div_ne_zero (neg_ne_zero.mpr hz) hx.ne'
    have hps_sum : p + s = lm + lp_val := by
      rw [hsum]; change 1 / x + (x ^ 2 + z ^ 2) / x = (hemisphereTransferMatrix x z).trace
      rw [trace_hemisphereTransferMatrix]; ring
    have hps_det : p * s - q ^ 2 = lm * lp_val := by
      rw [hprod]; dsimp [p, q, s]; field_simp [hx.ne']; ring
    let wM : Fin 2 → ℝ := ![q, lm - p]
    let wP : Fin 2 → ℝ := ![q, lp_val - p]
    have hwM_pos : 0 < wM 0 ^ 2 + wM 1 ^ 2 := by
      have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq_ne
      dsimp [wM]; nlinarith [sq_nonneg (lm - p)]
    have hwP_pos : 0 < wP 0 ^ 2 + wP 1 ^ 2 := by
      have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq_ne
      dsimp [wP]; nlinarith [sq_nonneg (lp_val - p)]
    refine ⟨wM, wP, hwM_pos, hwP_pos, ?_, ?_, ?_, fun v ↦ ?_⟩
    · dsimp [wM, wP]; linear_combination -hps_det + p * hps_sum
    · ext i; fin_cases i <;> dsimp
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          hemisphereTransferMatrix_apply_zero_zero, hemisphereTransferMatrix_apply_zero_one, wM,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        change p * q + q * (lm - p) = lm * q; ring
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          hemisphereTransferMatrix_apply_one_zero, hemisphereTransferMatrix_apply_one_one, wM,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        change q * q + s * (lm - p) = lm * (lm - p); nlinarith [hps_sum, hps_det]
    · ext i; fin_cases i <;> dsimp
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          hemisphereTransferMatrix_apply_zero_zero, hemisphereTransferMatrix_apply_zero_one, wP,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        change p * q + q * (lp_val - p) = lp_val * q; ring
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          hemisphereTransferMatrix_apply_one_zero, hemisphereTransferMatrix_apply_one_one, wP,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        change q * q + s * (lp_val - p) = lp_val * (lp_val - p); nlinarith [hps_sum, hps_det]
    · have hdiff_ne : lp_val - lm ≠ 0 := by linarith
      refine ⟨(v 0 * (lp_val - p) - v 1 * q) / (q * (lp_val - lm)),
        (v 1 * q - v 0 * (lm - p)) / (q * (lp_val - lm)), ?_⟩
      ext i; fin_cases i <;> dsimp [wM, wP] <;> field_simp [hq_ne, hdiff_ne] <;> ring

private lemma transferMatrix_recurrence_of_ker {b x z : ℝ} (hx : x ≠ 0)
    {a : lp (fun _ : ℕ ↦ ℂ) 2} (ha : interleavedLocalizer b x z a = 0) (k : ℕ) :
    a (2 * k + 1) = a 0 * ((((hemisphereTransferMatrix x z ^ k).mulVec
        (hemisphereInitVec b x z)) 0 : ℝ) : ℂ) ∧
      a (2 * k + 2) = a 0 * ((((hemisphereTransferMatrix x z ^ k).mulVec
        (hemisphereInitVec b x z)) 1 : ℝ) : ℂ) := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  rw [interleavedLocalizer_eq_zero_iff] at ha
  rcases ha with ⟨hr0, hr1, hrev, hrod⟩
  induction k with
  | zero =>
    simp only [Nat.mul_zero, zero_add, pow_zero, Matrix.one_mulVec,
      hemisphereInitVec_apply_zero, hemisphereInitVec_apply_one]
    rw [interleavedLocalizer_apply_zero, Complex.ofReal_sub] at hr0
    rw [interleavedLocalizer_apply_one, Complex.ofReal_sub] at hr1
    have ha1 : a 1 = a 0 * (((b - z) / x : ℝ) : ℂ) := by
      push_cast; field_simp [hxC]; linear_combination -hr0
    refine ⟨ha1, ?_⟩
    rw [ha1] at hr1
    push_cast at hr1 ⊢
    field_simp [hxC] at hr1 ⊢
    linear_combination hr1
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hev := hrev k
    have hod := hrod k
    rw [interleavedLocalizer_apply_even_add_two] at hev
    rw [interleavedLocalizer_apply_odd_add_three] at hod
    let uk : Fin 2 → ℝ := (hemisphereTransferMatrix x z ^ k).mulVec (hemisphereInitVec b x z)
    have hpow : (hemisphereTransferMatrix x z ^ (k + 1)).mulVec (hemisphereInitVec b x z) =
        (hemisphereTransferMatrix x z).mulVec uk := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    have hidx1 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    have hidx2 : 2 * (k + 1) + 2 = 2 * k + 4 := by omega
    rw [hidx1, hidx2, hpow]
    have hm0 : ((hemisphereTransferMatrix x z).mulVec uk) 0 =
        (1 / x) * uk 0 + (-z / x) * uk 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hm1 : ((hemisphereTransferMatrix x z).mulVec uk) 1 =
        (-z / x) * uk 0 + ((x ^ 2 + z ^ 2) / x) * uk 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hm0, hm1]
    have ha3 : a (2 * k + 3) = a 0 * (((1 / x * uk 0 + -z / x * uk 1 : ℝ) : ℂ)) := by
      rw [ih1, ih2] at hev
      push_cast at hev ⊢
      field_simp [hxC] at hev ⊢
      linear_combination -hev
    refine ⟨ha3, ?_⟩
    rw [ih2, ha3] at hod
    push_cast at hod ⊢
    field_simp [hxC] at hod ⊢
    linear_combination hod

private lemma memℓp_geometric_real {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    Memℓp (fun k : ℕ ↦ ((α ^ k : ℝ) : ℂ)) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  have hfun : (fun k : ℕ ↦ ‖((α ^ k : ℝ) : ℂ)‖ ^ (2 : ℝ≥0∞).toReal) =
      fun k : ℕ ↦ (α ^ 2) ^ k := by
    ext k
    have hto : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [hto, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg h0 k), Real.rpow_two]
    ring
  rw [hfun]
  exact summable_geometric_of_lt_one (sq_nonneg α) (by nlinarith)

/-- For $x > 0$ and $(x, z) \ne (1, 0)$, `interleavedLocalizer b x z` has a nonzero $\ell^2$
kernel vector if and only if `hemisphereInitVec b x z` is an eigenvector of
`hemisphereTransferMatrix x z` with eigenvalue $\alpha \in (0, 1)$. -/
theorem exists_ne_zero_interleavedLocalizer_pos_iff {b x z : ℝ} (hx : 0 < x)
    (hne : ¬ (x = 1 ∧ z = 0)) :
    (∃ a : lp (fun _ : ℕ ↦ ℂ) 2, a ≠ 0 ∧ interleavedLocalizer b x z a = 0) ↔
      ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        (hemisphereTransferMatrix x z).mulVec (hemisphereInitVec b x z) =
          α • hemisphereInitVec b x z := by
  refine ⟨fun ⟨a, ha_ne, ha0⟩ ↦ ?_, fun ⟨α, hα0, hα1, heig⟩ ↦ ?_⟩
  · have hrec := transferMatrix_recurrence_of_ker hx.ne' ha0
    set M := hemisphereTransferMatrix x z
    set v0 := hemisphereInitVec b x z
    have ha0_ne : a 0 ≠ 0 := by
      intro h0
      apply ha_ne
      ext n
      rw [lp.coeFn_zero, Pi.zero_apply]
      rcases n with _ | n
      · exact h0
      · by_cases hpar : n % 2 = 0
        · have hn : n + 1 = 2 * (n / 2) + 1 := by omega
          rw [hn, (hrec (n / 2)).1, h0, zero_mul]
        · have hn : n + 1 = 2 * (n / 2) + 2 := by omega
          rw [hn, (hrec (n / 2)).2, h0, zero_mul]
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hto : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    let u1 : lp (fun _ : ℕ ↦ ℂ) 2 := interleaveEquiv.symm a 1
    let u2 : lp (fun _ : ℕ ↦ ℂ) 2 := star unilateralShift (interleaveEquiv.symm a 0)
    have hsum1 : Summable (fun k : ℕ ↦ ‖u1 k‖ ^ (2 : ℝ)) := by
      simpa [hto] using (memℓp_gen_iff hp).mp (lp.memℓp u1)
    have hsum2 : Summable (fun k : ℕ ↦ ‖u2 k‖ ^ (2 : ℝ)) := by
      simpa [hto] using (memℓp_gen_iff hp).mp (lp.memℓp u2)
    have hsum_vec : Summable (fun k : ℕ ↦ (((M ^ k).mulVec v0) 0) ^ 2 +
        (((M ^ k).mulVec v0) 1) ^ 2) := by
      have hsum_scaled : Summable (fun k : ℕ ↦ ‖a 0‖ ^ 2 *
          ((((M ^ k).mulVec v0) 0) ^ 2 + (((M ^ k).mulVec v0) 1) ^ 2)) := by
        refine (hsum1.add hsum2).congr fun k ↦ ?_
        have hk1 : u1 k = a 0 * ((((M ^ k).mulVec v0) 0 : ℝ) : ℂ) := by
          rw [show u1 k = a (2 * k + 1) from interleaveEquiv_symm_apply_one a k]
          exact (hrec k).1
        have hk2 : u2 k = a 0 * ((((M ^ k).mulVec v0) 1 : ℝ) : ℂ) := by
          change (star unilateralShift) (interleaveEquiv.symm a 0) k = _
          rw [star_unilateralShift_apply, interleaveEquiv_symm_apply_zero,
            show 2 * (k + 1) = 2 * k + 2 by omega]
          exact (hrec k).2
        rw [Real.rpow_two, Real.rpow_two, hk1, hk2, norm_mul, norm_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
          sq_abs]
        ring
      have hnorm_ne : ‖a 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha0_ne)
      exact (hsum_scaled.mul_left ((‖a 0‖ ^ 2)⁻¹)).congr fun k ↦ by
        rw [← mul_assoc, inv_mul_cancel₀ hnorm_ne, one_mul]
    obtain ⟨hlm0, hlm1, hlp1, _⟩ := hemisphereEigenvalue_bounds hx hne
    obtain ⟨wM, wP, hwM_pos, hwP_pos, hortho, heigM, heigP, hspan⟩ :=
      exists_ortho_eigenbasis_transferMatrix hx hne
    obtain ⟨cM, cP, hv0_eq⟩ := hspan v0
    set lm := hemisphereEigenvalueMinus x z
    set lp_val := hemisphereEigenvaluePlus x z
    have hpow_v0 (k : ℕ) :
        (M ^ k).mulVec v0 = (cM * lm ^ k) • wM + (cP * lp_val ^ k) • wP := by
      induction k with
      | zero => simp [hv0_eq]
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_smul,
          Matrix.mulVec_smul, heigM, heigP, smul_smul, smul_smul, pow_succ, pow_succ]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hcP_zero : cP = 0 := by
      by_contra hcP_ne
      let δ : ℝ := cP ^ 2 * (wP 0 ^ 2 + wP 1 ^ 2)
      have hδ_pos : 0 < δ := mul_pos (sq_pos_of_ne_zero hcP_ne) hwP_pos
      have hge (k : ℕ) : δ ≤ (((M ^ k).mulVec v0) 0) ^ 2 + (((M ^ k).mulVec v0) 1) ^ 2 := by
        have hnorm_k : (((M ^ k).mulVec v0) 0) ^ 2 + (((M ^ k).mulVec v0) 1) ^ 2 =
            cM ^ 2 * (wM 0 ^ 2 + wM 1 ^ 2) * (lm ^ k) ^ 2 + δ * (lp_val ^ k) ^ 2 := by
          rw [hpow_v0 k]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, δ]
          linear_combination 2 * cM * cP * lm ^ k * lp_val ^ k * hortho
        rw [hnorm_k]
        have h1 : 1 ≤ (lp_val ^ k) ^ 2 :=
          one_le_pow₀ (one_le_pow₀ (le_of_lt hlp1))
        have h2 : 0 ≤ cM ^ 2 * (wM 0 ^ 2 + wM 1 ^ 2) * (lm ^ k) ^ 2 := by positivity
        nlinarith
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum_vec.tendsto_atTop_zero δ hδ_pos
      have hlt := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      linarith [hge N]
    refine ⟨lm, hlm0, hlm1, ?_⟩
    rw [hv0_eq, hcP_zero, zero_smul, add_zero, Matrix.mulVec_smul, heigM, smul_comm]
  · let v0 := hemisphereInitVec b x z
    let geom : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun k ↦ ((α ^ k : ℝ) : ℂ),
      memℓp_geometric_real (le_of_lt hα0) hα1⟩
    have hgeom_apply (k : ℕ) : geom k = ((α ^ k : ℝ) : ℂ) := rfl
    let w1 : lp (fun _ : ℕ ↦ ℂ) 2 := (v0 0 : ℂ) • geom
    let w0 : lp (fun _ : ℕ ↦ ℂ) 2 :=
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) + unilateralShift ((v0 1 : ℂ) • geom)
    let a : lp (fun _ : ℕ ↦ ℂ) 2 := interleaveEquiv (WithLp.toLp 2 ![w0, w1])
    have ha0_val : a 0 = 1 := by
      change interleaveEquiv (WithLp.toLp 2 ![w0, w1]) (2 * 0) = 1
      rw [interleaveEquiv_apply_even]
      change w0 0 = 1
      rw [show w0 = lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) +
        unilateralShift ((v0 1 : ℂ) • geom) from rfl,
        lp.coeFn_add, Pi.add_apply, lp.single_apply_self, unilateralShift_apply_zero, add_zero]
    have ha_odd (k : ℕ) : a (2 * k + 1) = (v0 0 : ℂ) * ((α ^ k : ℝ) : ℂ) := by
      rw [interleaveEquiv_apply_odd]
      change w1 k = (v0 0 : ℂ) * ((α ^ k : ℝ) : ℂ)
      rw [show w1 = (v0 0 : ℂ) • geom from rfl, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        hgeom_apply]
    have ha_even (k : ℕ) : a (2 * k + 2) = (v0 1 : ℂ) * ((α ^ k : ℝ) : ℂ) := by
      have hidx : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [hidx, interleaveEquiv_apply_even]
      change w0 (k + 1) = (v0 1 : ℂ) * ((α ^ k : ℝ) : ℂ)
      rw [show w0 = lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) +
        unilateralShift ((v0 1 : ℂ) • geom) from rfl,
        lp.coeFn_add, Pi.add_apply, lp.single_apply, unilateralShift_apply_succ,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hgeom_apply]
      simp
    refine ⟨a, fun h0 ↦ ?_, ?_⟩
    · have h10 := congr_arg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ (f : ℕ → ℂ) 0) h0
      simp [ha0_val] at h10
    · have heig0 : (1 / x) * v0 0 + (-z / x) * v0 1 = α * v0 0 := by
        have h := congr_fun heig 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          hemisphereTransferMatrix_apply_zero_zero, hemisphereTransferMatrix_apply_zero_one,
          Pi.smul_apply, smul_eq_mul] at h
        exact h
      have heig1 : (-z / x) * v0 0 + ((x ^ 2 + z ^ 2) / x) * v0 1 = α * v0 1 := by
        have h := congr_fun heig 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          hemisphereTransferMatrix_apply_one_zero, hemisphereTransferMatrix_apply_one_one,
          Pi.smul_apply, smul_eq_mul] at h
        exact h
      have hrel1 : v0 0 - z * v0 1 - x * (α * v0 0) = 0 := by
        have h := congrArg (fun t ↦ x * t) heig0
        field_simp [hx.ne'] at h; linarith
      have hrel2 : -x * v0 1 + z * (α * v0 0) + α * v0 1 = 0 := by
        have h := congrArg (fun t ↦ x * t) heig1
        field_simp [hx.ne'] at h
        exact mul_left_cancel₀ hx.ne' (by linear_combination -z * hrel1 - h)
      have ha1_val : a 1 = (v0 0 : ℂ) := by simpa using ha_odd 0
      have ha2_val : a 2 = (v0 1 : ℂ) := by simpa using ha_even 0
      rw [interleavedLocalizer_eq_zero_iff]
      refine ⟨?_, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
      · rw [interleavedLocalizer_apply_zero, ha0_val, ha1_val]
        simp only [v0, hemisphereInitVec_apply_zero]
        have hr0 : (b - z) * 1 - x * ((b - z) / x) = 0 := by field_simp [hx.ne']; ring
        have hrC : (((b - z) * 1 - x * ((b - z) / x) : ℝ) : ℂ) = 0 := by rw [hr0]; simp
        push_cast at hrC ⊢; exact hrC
      · rw [interleavedLocalizer_apply_one, ha0_val, ha1_val, ha2_val]
        simp only [v0, hemisphereInitVec_apply_zero, hemisphereInitVec_apply_one]
        have hr0 : -x * 1 + (z - b) * ((b - z) / x) + (x + (b - z) ^ 2 / x) = 0 := by
          field_simp [hx.ne']; ring
        have hrC : ((-x * 1 + (z - b) * ((b - z) / x) +
            (x + (b - z) ^ 2 / x) : ℝ) : ℂ) = 0 := by rw [hr0]; simp
        push_cast at hrC ⊢; exact hrC
      · have ha_odd_succ : a (2 * k + 3) = (v0 0 : ℂ) * ((α ^ (k + 1) : ℝ) : ℂ) := by
          simpa [show 2 * (k + 1) + 1 = 2 * k + 3 by omega] using ha_odd (k + 1)
        rw [interleavedLocalizer_apply_even_add_two, ha_odd k, ha_even k, ha_odd_succ, pow_succ]
        have hr0 : v0 0 * α ^ k - z * (v0 1 * α ^ k) - x * (v0 0 * (α ^ k * α)) = 0 := by
          linear_combination α ^ k * hrel1
        have hrC : (((v0 0 * α ^ k - z * (v0 1 * α ^ k) -
            x * (v0 0 * (α ^ k * α)) : ℝ) : ℂ)) = 0 := by rw [hr0]; simp
        push_cast at hrC ⊢; exact hrC
      · have ha_odd_succ : a (2 * k + 3) = (v0 0 : ℂ) * ((α ^ (k + 1) : ℝ) : ℂ) := by
          simpa [show 2 * (k + 1) + 1 = 2 * k + 3 by omega] using ha_odd (k + 1)
        have ha_even_succ : a (2 * k + 4) = (v0 1 : ℂ) * ((α ^ (k + 1) : ℝ) : ℂ) := by
          simpa [show 2 * (k + 1) + 2 = 2 * k + 4 by omega] using ha_even (k + 1)
        rw [interleavedLocalizer_apply_odd_add_three, ha_even k, ha_odd_succ, ha_even_succ,
          pow_succ]
        have hr0 : -x * (v0 1 * α ^ k) + z * (v0 0 * (α ^ k * α)) + v0 1 * (α ^ k * α) = 0 := by
          linear_combination α ^ k * hrel2
        have hrC : (((-x * (v0 1 * α ^ k) + z * (v0 0 * (α ^ k * α)) +
            v0 1 * (α ^ k * α) : ℝ) : ℂ)) = 0 := by rw [hr0]; simp
        push_cast at hrC ⊢; exact hrC

end TransferMatrix

/-! ### The $b = 1$ Polynomials $e(x, z)$, $f(x, z)$, and Appendix Function $f_e(z)$ -/

section CaseBOneAndAppendix

/-- At $b = 1$ and $z = 1$, the initial vector `hemisphereInitVec 1 x 1` simplifies to
$[0, x]^T$. -/
@[simp]
theorem hemisphereInitVec_one_one (x : ℝ) :
    hemisphereInitVec 1 x 1 = ![0, x] := by
  ext i; fin_cases i <;> simp

/-- For $x > 0$, the point $(x, 0, 1)$ does not belong to $\Lambda(H_1, H_2, H_3(1))$. -/
theorem not_mem_cliffordSpectrum_hemisphereTuple_one_of_pos_z_eq_one {x : ℝ} (hx : 0 < x) :
    WithLp.toLp 2 ![x, 0, 1] ∉ cliffordSpectrum (hemisphereTuple 1) := by
  have hne : ¬ (x = 1 ∧ (1 : ℝ) = 0) := by simp
  rw [mem_cliffordSpectrum_hemisphereTuple_xz_iff (le_of_lt hx)]
  simp only [hne, false_or]
  rw [exists_ne_zero_interleavedLocalizer_pos_iff hx hne]
  rintro ⟨α, _, _, heig⟩
  have h0 := congr_fun heig 0
  simp only [hemisphereInitVec_one_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    hemisphereTransferMatrix_apply_zero_zero, hemisphereTransferMatrix_apply_zero_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, Pi.smul_apply,
    smul_eq_mul] at h0
  field_simp [hx.ne'] at h0
  linarith

/-- On the horizontal plane $z = 1$, the only point in $\Lambda(H_1, H_2, H_3(1))$ is
$(0, 0, 1)$. -/
theorem mem_cliffordSpectrum_hemisphereTuple_one_z_eq_one_iff
    (lam : EuclideanSpace ℝ (Fin 3)) (hz : lam.ofLp 2 = 1) :
    lam ∈ cliffordSpectrum (hemisphereTuple 1) ↔ lam = WithLp.toLp 2 ![0, 0, 1] := by
  rw [mem_cliffordSpectrum_hemisphereTuple_radial_iff]
  set r := Real.sqrt (lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  rw [hz]
  rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
  · have hsq0 : lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2 = 0 := by
      have h := congrArg (· ^ 2) hr0.symm
      rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at h
    have hx0 : lam.ofLp 0 = 0 := by nlinarith [sq_nonneg (lam.ofLp 0), sq_nonneg (lam.ofLp 1)]
    have hy0 : lam.ofLp 1 = 0 := by nlinarith [sq_nonneg (lam.ofLp 0), sq_nonneg (lam.ofLp 1)]
    have hlam : lam = WithLp.toLp 2 ![0, 0, 1] := by
      ext i; fin_cases i <;> simp [hx0, hy0, hz]
    rw [← hr0, hlam]
    simp only [iff_true]
    rw [mem_cliffordSpectrum_hemisphereTuple_xz_iff le_rfl,
      exists_ne_zero_interleavedLocalizer_one_zero_iff]
    exact Or.inr rfl
  · refine ⟨fun hmem ↦ False.elim
      (not_mem_cliffordSpectrum_hemisphereTuple_one_of_pos_z_eq_one hr_pos hmem), fun hlam ↦ ?_⟩
    have hx0 : lam.ofLp 0 = 0 := by simpa using congr_arg (fun v ↦ v.ofLp 0) hlam
    have hy0 : lam.ofLp 1 = 0 := by simpa using congr_arg (fun v ↦ v.ofLp 1) hlam
    simp [r, hx0, hy0] at hr_pos

/-- Polynomial $e(x, z) = x^4 - z^4 + 3 z^3 - 4 z^2 + 3 z - 1$ governing collinearity of
`hemisphereTransferMatrix x z * hemisphereInitVec 1 x z` and `hemisphereInitVec 1 x z`. -/
def hemispherePolyE (x z : ℝ) : ℝ :=
  x ^ 4 - z ^ 4 + 3 * z ^ 3 - 4 * z ^ 2 + 3 * z - 1

theorem hemispherePolyE_def (x z : ℝ) :
    hemispherePolyE x z = x ^ 4 - z ^ 4 + 3 * z ^ 3 - 4 * z ^ 2 + 3 * z - 1 := by rfl

/-- Polynomial $f(x, z) = x^2 z - x z + x + z^3 - 2 z^2 + 2 z - 1$ governing whether the
eigenvalue $\alpha$ at $b = 1$ satisfies $\alpha < 1$. -/
def hemispherePolyF (x z : ℝ) : ℝ :=
  x ^ 2 * z - x * z + x + z ^ 3 - 2 * z ^ 2 + 2 * z - 1

theorem hemispherePolyF_def (x z : ℝ) :
    hemispherePolyF x z = x ^ 2 * z - x * z + x + z ^ 3 - 2 * z ^ 2 + 2 * z - 1 := by rfl

/-- Partial derivative identity
$\frac{\partial f}{\partial z}(x, z) = (x - \tfrac{1}{2})^2 + 3(z - \tfrac{2}{3})^2 + \tfrac{5}{12}$
for `hemispherePolyF`. -/
theorem deriv_hemispherePolyF (x z : ℝ) :
    deriv (fun w ↦ hemispherePolyF x w) z =
      (x - 1 / 2) ^ 2 + 3 * (z - 2 / 3) ^ 2 + 5 / 12 := by
  have hd : HasDerivAt (fun w : ℝ ↦ hemispherePolyF x w)
      (x ^ 2 * 1 - x * 1 + 0 + (3 : ℕ) * z ^ (3 - 1) * 1 -
        2 * ((2 : ℕ) * z ^ (2 - 1) * 1) + 2 * 1 - 0) z := by
    simp only [hemispherePolyF_def]
    exact (((((((hasDerivAt_id z).const_mul (x ^ 2)).sub
      ((hasDerivAt_id z).const_mul x)).add
      (hasDerivAt_const z x)).add
      ((hasDerivAt_id z).pow 3)).sub
      (((hasDerivAt_id z).pow 2).const_mul 2)).add
      ((hasDerivAt_id z).const_mul 2)).sub
      (hasDerivAt_const z 1)
  rw [hd.deriv]
  push_cast
  ring

/-- The partial derivative $\frac{\partial f}{\partial z}(x, z)$ of `hemispherePolyF` is strictly
positive everywhere on $\mathbb{R}^2$. -/
theorem deriv_hemispherePolyF_pos (x z : ℝ) :
    0 < deriv (fun w ↦ hemispherePolyF x w) z := by
  rw [deriv_hemispherePolyF]; positivity

/-- For $x \ne 0$ and $z \ne 1$, `hemisphereInitVec 1 x z` is an eigenvector of
`hemisphereTransferMatrix x z` if and only if `hemispherePolyE x z = 0`, with eigenvalue
$\alpha = 1 - \frac{f(x, z)}{x (1 - z)}$. -/
theorem mulVec_hemisphereInitVec_one_eq_smul_iff {x z : ℝ} (hx : x ≠ 0) (hz : z ≠ 1) :
    (∃ α : ℝ, (hemisphereTransferMatrix x z).mulVec (hemisphereInitVec 1 x z) =
        α • hemisphereInitVec 1 x z) ↔ hemispherePolyE x z = 0 := by
  set M := hemisphereTransferMatrix x z
  set v0 := hemisphereInitVec 1 x z
  have hv00_ne : v0 0 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hz.symm) hx
  have hcross : x ^ 3 * ((M.mulVec v0) 0 * v0 1 - (M.mulVec v0) 1 * v0 0) =
      -hemispherePolyE x z := by
    simp only [M, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      hemisphereTransferMatrix_apply_zero_zero, hemisphereTransferMatrix_apply_zero_one,
      hemisphereTransferMatrix_apply_one_zero, hemisphereTransferMatrix_apply_one_one,
      hemisphereInitVec_apply_zero, hemisphereInitVec_apply_one, hemispherePolyE_def]
    field_simp [hx]; ring
  refine ⟨fun ⟨α, heig⟩ ↦ ?_, fun he0 ↦ ?_⟩
  · have h0 := congr_fun heig 0
    have h1 := congr_fun heig 1
    simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
    have hdet0 : (M.mulVec v0) 0 * v0 1 - (M.mulVec v0) 1 * v0 0 = 0 := by
      rw [h0, h1]; ring
    rw [hdet0, mul_zero] at hcross
    linarith
  · refine ⟨(M.mulVec v0) 0 / v0 0, ?_⟩
    have hdet0 : (M.mulVec v0) 0 * v0 1 - (M.mulVec v0) 1 * v0 0 = 0 := by
      have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
      apply mul_left_cancel₀ hx3
      rw [hcross, he0, neg_zero, mul_zero]
    ext i; fin_cases i <;> dsimp
    · exact (div_mul_cancel₀ _ hv00_ne).symm
    · rw [div_mul_eq_mul_div, eq_div_iff hv00_ne]
      linarith

/-- Single-variable radical function
$f_e(z) = z |z - 1| (z^2 - z + 1)^{1/2} - (z - 1) |z - 1|^{1/2} (z^2 - z + 1)^{1/4}
+ (z - 1)(z^2 - z + 1)$ obtained by substituting the $e(x, z) = 0$ curve into $f(x, z)$. -/
def hemisphereAppendixFe (z : ℝ) : ℝ :=
  z * |z - 1| * (z ^ 2 - z + 1) ^ (1 / 2 : ℝ) -
    (z - 1) * |z - 1| ^ (1 / 2 : ℝ) * (z ^ 2 - z + 1) ^ (1 / 4 : ℝ) +
    (z - 1) * (z ^ 2 - z + 1)

theorem hemisphereAppendixFe_def (z : ℝ) :
    hemisphereAppendixFe z =
      z * |z - 1| * (z ^ 2 - z + 1) ^ (1 / 2 : ℝ) -
        (z - 1) * |z - 1| ^ (1 / 2 : ℝ) * (z ^ 2 - z + 1) ^ (1 / 4 : ℝ) +
        (z - 1) * (z ^ 2 - z + 1) := by rfl

private lemma quad_z_pos (z : ℝ) : 0 < z ^ 2 - z + 1 := by
  have h : z ^ 2 - z + 1 = (z - 1 / 2) ^ 2 + 3 / 4 := by ring
  rw [h]; positivity

private lemma rpow_quarter_powers {q : ℝ} (hq : 0 ≤ q) :
    (q ^ (1 / 4 : ℝ)) ^ 2 = q ^ (1 / 2 : ℝ) ∧ (q ^ (1 / 4 : ℝ)) ^ 4 = q := by
  refine ⟨?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hq]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hq]; norm_num

/-- On the curve `hemispherePolyE x z = 0` with $x \ge 0$, $x$ is given explicitly by
$|z - 1|^{1/2} (z^2 - z + 1)^{1/4}$. -/
theorem eq_rpow_of_hemispherePolyE_eq_zero {x z : ℝ} (hx : 0 ≤ x)
    (he : hemispherePolyE x z = 0) :
    x = |z - 1| ^ (1 / 2 : ℝ) * (z ^ 2 - z + 1) ^ (1 / 4 : ℝ) := by
  let u := |z - 1| ^ (1 / 2 : ℝ)
  let s := (z ^ 2 - z + 1) ^ (1 / 4 : ℝ)
  have hq_nn : 0 ≤ z ^ 2 - z + 1 := le_of_lt (quad_z_pos z)
  have hu_nn : 0 ≤ u := Real.rpow_nonneg (abs_nonneg _) _
  have hs_nn : 0 ≤ s := Real.rpow_nonneg hq_nn _
  have hu_sq : u ^ 2 = |z - 1| := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
  have hs4 : s ^ 4 = z ^ 2 - z + 1 := (rpow_quarter_powers hq_nn).2
  have hx4 : x ^ 4 = (u * s) ^ 4 := by
    rw [hemispherePolyE_def] at he
    have hfac : x ^ 4 = (z - 1) ^ 2 * (z ^ 2 - z + 1) := by linarith
    have habs : (z - 1) ^ 2 = (u ^ 2) ^ 2 := by
      calc (z - 1) ^ 2 = |z - 1| ^ 2 := (sq_abs (z - 1)).symm
        _ = (u ^ 2) ^ 2 := by rw [hu_sq]
    calc x ^ 4 = (u ^ 2) ^ 2 * (z ^ 2 - z + 1) := by rw [hfac, habs]
      _ = (u ^ 2) ^ 2 * s ^ 4 := by rw [hs4]
      _ = (u * s) ^ 4 := by ring
  have hprod_nn : 0 ≤ u * s := mul_nonneg hu_nn hs_nn
  have hdiff : (x - u * s) * (x + u * s) * (x ^ 2 + (u * s) ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h12 | hsum_sq
  · rcases mul_eq_zero.mp h12 with hsub | hadd
    · linarith
    · linarith
  · have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg (u * s)]
    have hus0 : u * s = 0 := by nlinarith [sq_nonneg x, sq_nonneg (u * s)]
    linarith

/-- On `hemispherePolyE x z = 0` with $x \ge 0$, `hemispherePolyF x z` coincides with
`hemisphereAppendixFe z`. -/
theorem hemispherePolyF_eq_hemisphereAppendixFe {x z : ℝ} (hx : 0 ≤ x)
    (he : hemispherePolyE x z = 0) :
    hemispherePolyF x z = hemisphereAppendixFe z := by
  rw [eq_rpow_of_hemispherePolyE_eq_zero hx he, hemispherePolyF_def, hemisphereAppendixFe_def]
  have hq_nn : 0 ≤ z ^ 2 - z + 1 := le_of_lt (quad_z_pos z)
  have hu_sq : (|z - 1| ^ (1 / 2 : ℝ)) ^ 2 = |z - 1| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
  have hs_sq : ((z ^ 2 - z + 1) ^ (1 / 4 : ℝ)) ^ 2 = (z ^ 2 - z + 1) ^ (1 / 2 : ℝ) :=
    (rpow_quarter_powers hq_nn).1
  calc (|z - 1| ^ (1 / 2 : ℝ) * (z ^ 2 - z + 1) ^ (1 / 4 : ℝ)) ^ 2 * z -
        (|z - 1| ^ (1 / 2 : ℝ) * (z ^ 2 - z + 1) ^ (1 / 4 : ℝ)) * z +
        (|z - 1| ^ (1 / 2 : ℝ) * (z ^ 2 - z + 1) ^ (1 / 4 : ℝ)) +
        z ^ 3 - 2 * z ^ 2 + 2 * z - 1
      = (|z - 1| ^ (1 / 2 : ℝ)) ^ 2 * ((z ^ 2 - z + 1) ^ (1 / 4 : ℝ)) ^ 2 * z -
          (z - 1) * |z - 1| ^ (1 / 2 : ℝ) * (z ^ 2 - z + 1) ^ (1 / 4 : ℝ) +
          (z - 1) * (z ^ 2 - z + 1) := by ring
    _ = z * |z - 1| * (z ^ 2 - z + 1) ^ (1 / 2 : ℝ) -
          (z - 1) * |z - 1| ^ (1 / 2 : ℝ) * (z ^ 2 - z + 1) ^ (1 / 4 : ℝ) +
          (z - 1) * (z ^ 2 - z + 1) := by rw [hu_sq, hs_sq]; ring

/-- On the open interval $0 < z < 1$, `hemisphereAppendixFe z` is strictly positive. -/
theorem hemisphereAppendixFe_pos_of_mem_Ioo {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    0 < hemisphereAppendixFe z := by
  have hq_pos : 0 < z ^ 2 - z + 1 := quad_z_pos z
  let u := |z - 1| ^ (1 / 2 : ℝ)
  let s := (z ^ 2 - z + 1) ^ (1 / 4 : ℝ)
  have habs : |z - 1| = 1 - z := by rw [abs_of_neg (by linarith)]; ring
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by rw [habs]; linarith) _
  have hu_sq : u ^ 2 = 1 - z := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), habs]; norm_num
  have hu_lt1 : u < 1 := by nlinarith
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hq_pos _
  obtain ⟨hs_sq, hs4⟩ := rpow_quarter_powers (le_of_lt hq_pos)
  have hq_lt1 : z ^ 2 - z + 1 < 1 := by nlinarith
  have hs_lt1 : s < 1 := by
    have h4 : s ^ 4 < 1 := hs4.trans_lt hq_lt1
    by_contra hge; push Not at hge
    have h1 : 1 ≤ s ^ 4 := one_le_pow₀ hge
    linarith
  have hz_eq : z = 1 - u ^ 2 := by linarith
  have hfe : hemisphereAppendixFe z =
      u ^ 3 * (1 - u) * s ^ 2 + u ^ 3 * s * (1 - s) + u ^ 2 * s ^ 2 * (1 - s ^ 2) := by
    symm
    calc u ^ 3 * (1 - u) * s ^ 2 + u ^ 3 * s * (1 - s) + u ^ 2 * s ^ 2 * (1 - s ^ 2)
        = (1 - u ^ 2) * u ^ 2 * s ^ 2 - (1 - u ^ 2 - 1) * u * s +
            (1 - u ^ 2 - 1) * s ^ 4 := by ring
      _ = z * |z - 1| * (z ^ 2 - z + 1) ^ (1 / 2 : ℝ) -
            (z - 1) * u * s + (z - 1) * (z ^ 2 - z + 1) := by
          rw [← hz_eq, hu_sq, ← habs, hs_sq, hs4]
      _ = hemisphereAppendixFe z := (hemisphereAppendixFe_def z).symm
  rw [hfe]
  have h1s2 : 0 < 1 - s ^ 2 := by nlinarith
  have h1u : 0 < 1 - u := by linarith
  have h1s : 0 < 1 - s := by linarith
  positivity

/-- On the closed interval $0 \le z \le 1$, `hemisphereAppendixFe z` is nonnegative. -/
theorem hemisphereAppendixFe_nonneg_of_mem_Icc {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ hemisphereAppendixFe z := by
  rcases eq_or_lt_of_le hz0 with rfl | hz0_lt
  · rw [hemisphereAppendixFe_def]; norm_num
  · rcases eq_or_lt_of_le hz1 with rfl | hz1_lt
    · rw [hemisphereAppendixFe_def]
      norm_num [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    · exact le_of_lt (hemisphereAppendixFe_pos_of_mem_Ioo hz0_lt hz1_lt)

/-- For $z < 0$, `hemisphereAppendixFe z` is strictly negative. -/
theorem hemisphereAppendixFe_neg_of_neg {z : ℝ} (hz : z < 0) :
    hemisphereAppendixFe z < 0 := by
  have hq_pos : 0 < z ^ 2 - z + 1 := quad_z_pos z
  let u := |z - 1| ^ (1 / 2 : ℝ)
  let s := (z ^ 2 - z + 1) ^ (1 / 4 : ℝ)
  have habs : |z - 1| = 1 - z := by rw [abs_of_neg (by linarith)]; ring
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by rw [habs]; linarith) _
  have hu_sq : u ^ 2 = 1 - z := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), habs]; norm_num
  have hu_gt1 : 1 < u := by nlinarith
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hq_pos _
  obtain ⟨hs_sq, hs4⟩ := rpow_quarter_powers (le_of_lt hq_pos)
  have hq_gt1 : 1 < z ^ 2 - z + 1 := by nlinarith [sq_nonneg z]
  have hs_gt1 : 1 < s := by
    have h4 : 1 < s ^ 4 := hq_gt1.trans_eq hs4.symm
    by_contra hle; push Not at hle
    have h1 : s ^ 4 ≤ 1 := pow_le_one₀ (le_of_lt hs_pos) hle
    linarith
  have hz_eq : z = 1 - u ^ 2 := by linarith
  have hfe : hemisphereAppendixFe z =
      -(u ^ 2 * (u ^ 2 - 1) * s * (s - 1) + u ^ 2 * s * (u * (u - 1) + (s ^ 3 - 1))) := by
    symm
    calc -(u ^ 2 * (u ^ 2 - 1) * s * (s - 1) + u ^ 2 * s * (u * (u - 1) + (s ^ 3 - 1)))
        = (1 - u ^ 2) * u ^ 2 * s ^ 2 - (1 - u ^ 2 - 1) * u * s +
            (1 - u ^ 2 - 1) * s ^ 4 := by ring
      _ = z * |z - 1| * (z ^ 2 - z + 1) ^ (1 / 2 : ℝ) -
            (z - 1) * u * s + (z - 1) * (z ^ 2 - z + 1) := by
          rw [← hz_eq, hu_sq, ← habs, hs_sq, hs4]
      _ = hemisphereAppendixFe z := (hemisphereAppendixFe_def z).symm
  rw [hfe, Left.neg_neg_iff]
  have hu2_1 : 0 < u ^ 2 - 1 := by nlinarith
  have hs_1 : 0 < s - 1 := by linarith
  have hu_1 : 0 < u - 1 := by linarith
  have hs3_1 : 0 < s ^ 3 - 1 := by
    have h : 1 < s ^ 3 := one_lt_pow₀ hs_gt1 (by norm_num)
    linarith
  positivity

/-- For $z \le 0$, `hemisphereAppendixFe z` is nonpositive. -/
theorem hemisphereAppendixFe_nonpos_of_nonpos {z : ℝ} (hz : z ≤ 0) :
    hemisphereAppendixFe z ≤ 0 := by
  rcases eq_or_lt_of_le hz with rfl | hlt
  · rw [hemisphereAppendixFe_def]; norm_num
  · exact le_of_lt (hemisphereAppendixFe_neg_of_neg hlt)

/-- For $1 < z$, `hemisphereAppendixFe z` is strictly positive. -/
theorem hemisphereAppendixFe_pos_of_one_lt {z : ℝ} (hz : 1 < z) :
    0 < hemisphereAppendixFe z := by
  have hq_pos : 0 < z ^ 2 - z + 1 := quad_z_pos z
  let u := |z - 1| ^ (1 / 2 : ℝ)
  let s := (z ^ 2 - z + 1) ^ (1 / 4 : ℝ)
  have habs : |z - 1| = z - 1 := abs_of_pos (by linarith)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by rw [habs]; linarith) _
  have hu_sq : u ^ 2 = z - 1 := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), habs]; norm_num
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hq_pos _
  obtain ⟨hs_sq, hs4⟩ := rpow_quarter_powers (le_of_lt hq_pos)
  have hq_gt1 : 1 < z ^ 2 - z + 1 := by nlinarith
  have hs_gt1 : 1 < s := by
    have h4 : 1 < s ^ 4 := hq_gt1.trans_eq hs4.symm
    by_contra hle; push Not at hle
    have h1 : s ^ 4 ≤ 1 := pow_le_one₀ (le_of_lt hs_pos) hle
    linarith
  have hz_eq : z = 1 + u ^ 2 := by linarith
  have hfe : hemisphereAppendixFe z =
      u ^ 3 * s * (s - 1) + u ^ 2 * s ^ 2 * (s ^ 2 - 1) +
        u ^ 2 * s ^ 2 * ((u - 1 / 2) ^ 2 + 7 / 4) := by
    symm
    calc u ^ 3 * s * (s - 1) + u ^ 2 * s ^ 2 * (s ^ 2 - 1) +
          u ^ 2 * s ^ 2 * ((u - 1 / 2) ^ 2 + 7 / 4)
        = (1 + u ^ 2) * u ^ 2 * s ^ 2 - (1 + u ^ 2 - 1) * u * s +
            (1 + u ^ 2 - 1) * s ^ 4 := by ring
      _ = z * (z - 1) * (z ^ 2 - z + 1) ^ (1 / 2 : ℝ) -
            (z - 1) * u * s + (z - 1) * (z ^ 2 - z + 1) := by
          rw [← hz_eq, hu_sq, hs_sq, hs4]
      _ = hemisphereAppendixFe z := by dsimp only [u, s]; rw [hemisphereAppendixFe_def, habs]
  rw [hfe]
  have hs_1 : 0 < s - 1 := by linarith
  have hs2_1 : 0 < s ^ 2 - 1 := by nlinarith
  positivity

/-- For $1 \le z$, `hemisphereAppendixFe z` is nonnegative. -/
theorem hemisphereAppendixFe_nonneg_of_one_le {z : ℝ} (hz : 1 ≤ z) :
    0 ≤ hemisphereAppendixFe z := by
  rcases eq_or_lt_of_le hz with rfl | hlt
  · rw [hemisphereAppendixFe_def]
    norm_num [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  · exact le_of_lt (hemisphereAppendixFe_pos_of_one_lt hlt)

private lemma transferMatrix_quadForm_pos {x z : ℝ} (hx : 0 < x) {v : Fin 2 → ℝ}
    (hv : v ≠ 0) :
    0 < v 0 * ((hemisphereTransferMatrix x z).mulVec v) 0 +
      v 1 * ((hemisphereTransferMatrix x z).mulVec v) 1 := by
  have hqf : v 0 * ((hemisphereTransferMatrix x z).mulVec v) 0 +
      v 1 * ((hemisphereTransferMatrix x z).mulVec v) 1 =
      ((v 0 - z * v 1) ^ 2 + (x * v 1) ^ 2) / x := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      hemisphereTransferMatrix_apply_zero_zero, hemisphereTransferMatrix_apply_zero_one,
      hemisphereTransferMatrix_apply_one_zero, hemisphereTransferMatrix_apply_one_one]
    field_simp [hx.ne']; ring
  rw [hqf]
  refine div_pos ?_ hx
  by_contra hle; push Not at hle
  have hv1 : x * v 1 = 0 := by nlinarith [sq_nonneg (v 0 - z * v 1), sq_nonneg (x * v 1)]
  have hv1_0 : v 1 = 0 := (mul_eq_zero.mp hv1).resolve_left hx.ne'
  rw [hv1_0, mul_zero, mul_zero, sub_zero] at hle
  have hv0_0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0)]
  apply hv
  ext i; fin_cases i <;> dsimp <;> assumption

private lemma eigenvalue_pos_of_mulVec_eq_smul {x z α : ℝ} (hx : 0 < x) {v : Fin 2 → ℝ}
    (hv : v ≠ 0) (heig : (hemisphereTransferMatrix x z).mulVec v = α • v) :
    0 < α := by
  have hpos := transferMatrix_quadForm_pos (z := z) hx hv
  rw [heig] at hpos
  simp only [Pi.smul_apply, smul_eq_mul] at hpos
  have hv_sq : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_contra hle; push Not at hle
    apply hv; ext i; fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  nlinarith

private lemma cliffordSpectrum_hemisphereTuple_eq_of_radial (b : ℝ)
    (P : ℝ → ℝ → ℝ → Prop)
    (hxz : ∀ {x z : ℝ}, 0 ≤ x →
      (WithLp.toLp 2 ![x, 0, z] ∈ cliffordSpectrum (hemisphereTuple b) ↔ P x (x ^ 2) z)) :
    cliffordSpectrum (hemisphereTuple b) =
      {lam : EuclideanSpace ℝ (Fin 3) |
        P (Real.sqrt (lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2))
          (lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2) (lam.ofLp 2)} := by
  ext lam
  change lam ∈ cliffordSpectrum (hemisphereTuple b) ↔
    P (Real.sqrt (lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2))
      (lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2) (lam.ofLp 2)
  rw [mem_cliffordSpectrum_hemisphereTuple_radial_iff]
  exact (hxz (Real.sqrt_nonneg _)).trans
    (by rw [Real.sq_sqrt (by positivity)])

/-- Complete description of the Clifford spectrum $\Lambda(H_1, H_2, H_3(1))$ via the quartic
surface `hemispherePolyE` proved using the one-variable calculus analysis of
`hemisphereAppendixFe`. -/
theorem cliffordSpectrum_hemisphereTuple_one :
    cliffordSpectrum (hemisphereTuple 1) =
      {lam : EuclideanSpace ℝ (Fin 3) |
        hemispherePolyE (Real.sqrt (lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2)) (lam.ofLp 2) = 0 ∧
          0 ≤ lam.ofLp 2 ∧ lam.ofLp 2 ≤ 1 ∧ lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2 ≤ 1} := by
  refine cliffordSpectrum_hemisphereTuple_eq_of_radial 1
    (fun x rSq z ↦ hemispherePolyE x z = 0 ∧ 0 ≤ z ∧ z ≤ 1 ∧ rSq ≤ 1)
    fun {x z} hx_nn ↦ ?_
  rw [mem_cliffordSpectrum_hemisphereTuple_xz_iff hx_nn]
  by_cases hess : x = 1 ∧ z = 0
  · rcases hess with ⟨rfl, rfl⟩
    norm_num [hemispherePolyE_def]
  · simp only [hess, false_or]
    rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
    · rw [← hx0, exists_ne_zero_interleavedLocalizer_one_zero_iff]
      refine ⟨fun hz1 ↦ ?_, fun ⟨he, hz0, hz1, _⟩ ↦ ?_⟩
      · subst hz1; norm_num [hemispherePolyE_def]
      · rw [hemispherePolyE_def] at he
        have hfac : (z - 1) ^ 2 * (z ^ 2 - z + 1) = 0 := by linarith
        have hq_ne : z ^ 2 - z + 1 ≠ 0 := (quad_z_pos z).ne'
        have hz_sub : (z - 1) ^ 2 = 0 := (mul_eq_zero.mp hfac).resolve_right hq_ne
        nlinarith
    · rw [exists_ne_zero_interleavedLocalizer_pos_iff hx_pos hess]
      by_cases hz1 : z = 1
      · subst hz1
        refine ⟨fun ⟨α, _, _, heig⟩ ↦ ?_, fun ⟨he, _⟩ ↦ ?_⟩
        · have h0 := congr_fun heig 0
          simp only [hemisphereInitVec_one_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            Fin.isValue, hemisphereTransferMatrix_apply_zero_zero,
            hemisphereTransferMatrix_apply_zero_one, Matrix.cons_val_zero, Matrix.cons_val_one,
            mul_zero, zero_add, Pi.smul_apply, smul_eq_mul] at h0
          field_simp [hx_pos.ne'] at h0; linarith
        · rw [hemispherePolyE_def] at he
          have hx4 : 0 < x ^ 4 := by positivity
          linarith
      · let v0 := hemisphereInitVec 1 x z
        have hv0_ne : v0 ≠ 0 := fun h0 ↦ by
          have h1 := congr_fun h0 1
          simp only [v0, hemisphereInitVec_apply_one, Pi.zero_apply] at h1
          have hnn : 0 ≤ (1 - z) ^ 2 / x := div_nonneg (sq_nonneg _) (le_of_lt hx_pos)
          linarith
        have halpha_rel {α : ℝ} (heig : (hemisphereTransferMatrix x z).mulVec v0 = α • v0) :
            x * (1 - z) * (1 - α) = hemispherePolyF x z := by
          have h0 := congr_fun heig 0
          simp only [v0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
            hemisphereTransferMatrix_apply_zero_zero, hemisphereTransferMatrix_apply_zero_one,
            hemisphereInitVec_apply_zero, hemisphereInitVec_apply_one, Pi.smul_apply,
            smul_eq_mul] at h0
          rw [hemispherePolyF_def]
          field_simp [hx_pos.ne'] at h0
          linarith
        refine ⟨fun ⟨α, _, hα1, heig⟩ ↦ ?_, fun ⟨he, hz0, hzv1, hx2_le⟩ ↦ ?_⟩
        · have he0 : hemispherePolyE x z = 0 :=
            (mulVec_hemisphereInitVec_one_eq_smul_iff hx_pos.ne' hz1).mp ⟨α, heig⟩
          have hfe_eq : hemispherePolyF x z = hemisphereAppendixFe z :=
            hemispherePolyF_eq_hemisphereAppendixFe hx_nn he0
          have hf_rel := halpha_rel heig
          have hz_ge0 : 0 ≤ z := by
            by_contra hlt; push Not at hlt
            have hneg := hemisphereAppendixFe_neg_of_neg hlt
            rw [← hfe_eq, ← hf_rel] at hneg
            have hpos : 0 < x * (1 - z) * (1 - α) :=
              mul_pos (mul_pos hx_pos (by linarith)) (by linarith)
            linarith
          have hz_le1 : z ≤ 1 := by
            by_contra hgt; push Not at hgt
            have hpos := hemisphereAppendixFe_pos_of_one_lt hgt
            rw [← hfe_eq, ← hf_rel] at hpos
            have hneg : x * (1 - z) * (1 - α) < 0 :=
              mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hx_pos (by linarith)) (by linarith)
            linarith
          have hx2_le1 : x ^ 2 ≤ 1 := by
            have he_exp := he0; rw [hemispherePolyE_def] at he_exp
            have hx4 : x ^ 4 = (1 - z) ^ 2 * (1 - z * (1 - z)) := by linarith
            have h1z : (1 - z) ^ 2 ≤ 1 := by nlinarith
            have hqz : 1 - z * (1 - z) ≤ 1 := by nlinarith
            have hqz_nn : 0 ≤ 1 - z * (1 - z) := by nlinarith
            have hx4_le1 : x ^ 4 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg (x ^ 2)]
          exact ⟨he0, hz_ge0, hz_le1, hx2_le1⟩
        · obtain ⟨α, heig⟩ :=
            (mulVec_hemisphereInitVec_one_eq_smul_iff hx_pos.ne' hz1).mpr he
          have hα0 : 0 < α := eigenvalue_pos_of_mulVec_eq_smul hx_pos hv0_ne heig
          have hfe_eq : hemispherePolyF x z = hemisphereAppendixFe z :=
            hemispherePolyF_eq_hemisphereAppendixFe hx_nn he
          have hf_rel := halpha_rel heig
          have hz_lt1 : z < 1 := lt_of_le_of_ne hzv1 hz1
          have hz_pos : 0 < z := by
            rcases eq_or_lt_of_le hz0 with rfl | hpos
            · exfalso
              have he0 := he; rw [hemispherePolyE_def] at he0
              have hx4 : x ^ 4 = 1 := by linarith
              have hx1 : x = 1 := by
                have hdiff : (x - 1) * (x + 1) * (x ^ 2 + 1) = 0 := by linarith
                rcases mul_eq_zero.mp hdiff with h12 | h2
                · rcases mul_eq_zero.mp h12 with h1 | h1 <;> linarith
                · nlinarith [sq_nonneg x]
              exact hess ⟨hx1, rfl⟩
            · exact hpos
          have hf_pos : 0 < hemispherePolyF x z :=
            hfe_eq.symm ▸ hemisphereAppendixFe_pos_of_mem_Ioo hz_pos hz_lt1
          rw [← hf_rel] at hf_pos
          have hxz_pos : 0 < x * (1 - z) := mul_pos hx_pos (by linarith)
          have h1α : 0 < 1 - α := (mul_pos_iff_of_pos_left hxz_pos).mp hf_pos
          exact ⟨α, hα0, by linarith, heig⟩

end CaseBOneAndAppendix

/-! ### Complete Algebraic Surface Characterization of $\Lambda(H_1, H_2, H_3(b))$ for $b \ge 0$ -/

section GeneralBSurface

/-- Polynomial
$P(b, r^2, z) = b^4 z + b^3 r^2 - 3 b^3 z^2 - b^3 - b^2 r^2 z + 3 b^2 z^3 + 2 b^2 z
+ b r^4 - b r^2 - b z^4 - b z^2 + r^2 z$ defining the Clifford spectrum surface
$\Lambda(H_1, H_2, H_3(b))$ in terms of $r^2 = x^2 + y^2$ and $z$. -/
def hemisphereSurfacePoly (b rSq z : ℝ) : ℝ :=
  b ^ 4 * z + b ^ 3 * rSq - 3 * b ^ 3 * z ^ 2 - b ^ 3 - b ^ 2 * rSq * z +
    3 * b ^ 2 * z ^ 3 + 2 * b ^ 2 * z + b * rSq ^ 2 - b * rSq - b * z ^ 4 -
    b * z ^ 2 + rSq * z

theorem hemisphereSurfacePoly_def (b rSq z : ℝ) :
    hemisphereSurfacePoly b rSq z =
      b ^ 4 * z + b ^ 3 * rSq - 3 * b ^ 3 * z ^ 2 - b ^ 3 - b ^ 2 * rSq * z +
        3 * b ^ 2 * z ^ 3 + 2 * b ^ 2 * z + b * rSq ^ 2 - b * rSq - b * z ^ 4 -
        b * z ^ 2 + rSq * z := by rfl

/-- At $b = 1$, `hemisphereSurfacePoly 1 (x ^ 2) z` equals `hemispherePolyE x z`. -/
@[simp]
theorem hemisphereSurfacePoly_one_sq (x z : ℝ) :
    hemisphereSurfacePoly 1 (x ^ 2) z = hemispherePolyE x z := by
  rw [hemisphereSurfacePoly_def, hemispherePolyE_def]; ring

/-- At $b = 0$, the Clifford spectrum $\Lambda(H_1, H_2, H_3(0))$ is the closed unit disk in the
plane $z = 0$. -/
theorem cliffordSpectrum_hemisphereTuple_zero :
    cliffordSpectrum (hemisphereTuple 0) =
      {lam : EuclideanSpace ℝ (Fin 3) |
        lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2 ≤ 1 ∧ lam.ofLp 2 = 0} := by
  refine cliffordSpectrum_hemisphereTuple_eq_of_radial 0
    (fun _ rSq z ↦ rSq ≤ 1 ∧ z = 0)
    fun {x z} hx_nn ↦ ?_
  rw [mem_cliffordSpectrum_hemisphereTuple_xz_iff hx_nn]
  by_cases hess : x = 1 ∧ z = 0
  · rcases hess with ⟨hx1, hz0⟩; simp [hx1, hz0]
  · simp only [hess, false_or]
    rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
    · rw [← hx0, exists_ne_zero_interleavedLocalizer_zero_iff, zero_mul, sub_zero]
      have hpos : z ^ 2 + 1 ≠ 0 := by positivity
      simp [hpos]
    · rw [exists_ne_zero_interleavedLocalizer_pos_iff hx_pos hess]
      refine ⟨fun ⟨α, _, hα1, heig⟩ ↦ ?_, fun ⟨hx2, hz0⟩ ↦ ?_⟩
      · have h0 := congr_fun heig 0
        have h1 := congr_fun heig 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          hemisphereTransferMatrix_apply_zero_zero, hemisphereTransferMatrix_apply_zero_one,
          hemisphereTransferMatrix_apply_one_zero, hemisphereTransferMatrix_apply_one_one,
          hemisphereInitVec_apply_zero, hemisphereInitVec_apply_one, zero_sub, neg_sq,
          Pi.smul_apply, smul_eq_mul] at h0 h1
        have hcross : x ^ 2 * z = 0 := by
          field_simp [hx_pos.ne'] at h0 h1
          linear_combination -z * h1 - (x ^ 2 + z ^ 2) * h0
        have hz0 : z = 0 := (mul_eq_zero.mp hcross).resolve_left (pow_ne_zero 2 hx_pos.ne')
        rw [hz0] at h1
        field_simp [hx_pos.ne'] at h1
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h1
        have hα_eq : α = x :=
          mul_left_cancel₀ (pow_ne_zero 3 hx_pos.ne') (by linear_combination -h1)
        exact ⟨by nlinarith, hz0⟩
      · subst hz0
        have hx_ne1 : x ≠ 1 := fun hx1 ↦ hess ⟨hx1, rfl⟩
        have hx_lt1 : x < 1 := lt_of_le_of_ne (by nlinarith) hx_ne1
        refine ⟨x, hx_pos, hx_lt1, ?_⟩
        ext i; fin_cases i <;> dsimp
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
            hemisphereTransferMatrix_apply_one_zero, hemisphereTransferMatrix_apply_one_one,
            hemisphereInitVec_apply_zero, hemisphereInitVec_apply_one]
          field_simp [hx_pos.ne']; ring

/-- For every $b \ge 0$, the Clifford spectrum $\Lambda(H_1, H_2, H_3(b))$ equals the set of
points $(x_0, y_0, z_0) \in \mathbb{R}^3$ satisfying
`hemisphereSurfacePoly b (x₀^2 + y₀^2) z₀ = 0`, $0 \le z_0 \le b$, and $x_0^2 + y_0^2 \le 1$. -/
theorem cliffordSpectrum_hemisphereTuple_of_nonneg {b : ℝ} (hb : 0 ≤ b) :
    cliffordSpectrum (hemisphereTuple b) =
      {lam : EuclideanSpace ℝ (Fin 3) |
        hemisphereSurfacePoly b (lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2) (lam.ofLp 2) = 0 ∧
          0 ≤ lam.ofLp 2 ∧ lam.ofLp 2 ≤ b ∧ lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2 ≤ 1} := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [cliffordSpectrum_hemisphereTuple_zero]
    ext lam
    change (lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2 ≤ 1 ∧ lam.ofLp 2 = 0) ↔
      (hemisphereSurfacePoly 0 (lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2) (lam.ofLp 2) = 0 ∧
        0 ≤ lam.ofLp 2 ∧ lam.ofLp 2 ≤ 0 ∧ lam.ofLp 0 ^ 2 + lam.ofLp 1 ^ 2 ≤ 1)
    refine ⟨fun ⟨hr, hz⟩ ↦ ⟨by simp [hemisphereSurfacePoly_def, hz], by linarith, by linarith, hr⟩,
      fun ⟨_, hz0, hzb, hr⟩ ↦ ⟨hr, by linarith⟩⟩
  · refine cliffordSpectrum_hemisphereTuple_eq_of_radial b
      (fun _ rSq z ↦ hemisphereSurfacePoly b rSq z = 0 ∧ 0 ≤ z ∧ z ≤ b ∧ rSq ≤ 1)
      fun {x z} hx_nn ↦ ?_
    rw [mem_cliffordSpectrum_hemisphereTuple_xz_iff hx_nn]
    by_cases hess : x = 1 ∧ z = 0
    · rcases hess with ⟨rfl, rfl⟩
      refine ⟨fun _ ↦ ⟨by rw [hemisphereSurfacePoly_def]; ring, le_rfl, le_of_lt hb_pos,
        by norm_num⟩, fun _ ↦ Or.inl ⟨rfl, rfl⟩⟩
    · simp only [hess, false_or]
      rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
      · rw [← hx0, exists_ne_zero_interleavedLocalizer_zero_iff]
        have hP0 : hemisphereSurfacePoly b (0 ^ 2) z =
            -b * (z - b) ^ 2 * (z ^ 2 - b * z + 1) := by
          rw [hemisphereSurfacePoly_def]; ring
        rw [hP0]
        refine ⟨fun h ↦ ?_, fun ⟨hp, _, _, _⟩ ↦ ?_⟩
        · rcases h with rfl | hq
          · exact ⟨by ring, le_of_lt hb_pos, le_rfl, by norm_num⟩
          · have hbz_pos : 0 < b * z := by linarith [sq_nonneg z]
            have hz_pos : 0 < z := (mul_pos_iff_of_pos_left hb_pos).mp hbz_pos
            have hz_sub : z * (b - z) = 1 := by linarith
            have hbz_diff : 0 < b - z := (mul_pos_iff_of_pos_left hz_pos).mp (by linarith)
            exact ⟨by rw [hq]; ring, le_of_lt hz_pos, le_of_lt (by linarith), by norm_num⟩
        · rcases mul_eq_zero.mp hp with h1 | hq
          · have hzb2 : (z - b) ^ 2 = 0 :=
              (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr hb_pos.ne')
            exact Or.inl (by nlinarith)
          · exact Or.inr hq
      · rw [exists_ne_zero_interleavedLocalizer_pos_iff hx_pos hess]
        set M := hemisphereTransferMatrix x z
        set v0 := hemisphereInitVec b x z
        have hv0_ne : v0 ≠ 0 := fun h0 ↦ by
          have h1 := congr_fun h0 1
          simp only [v0, hemisphereInitVec_apply_one, Pi.zero_apply] at h1
          have hnn : 0 ≤ (b - z) ^ 2 / x := div_nonneg (sq_nonneg _) (le_of_lt hx_pos)
          linarith
        have hcross : x ^ 3 * ((M.mulVec v0) 0 * v0 1 - (M.mulVec v0) 1 * v0 0) =
            -hemisphereSurfacePoly b (x ^ 2) z := by
          simp only [M, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
            hemisphereTransferMatrix_apply_zero_zero, hemisphereTransferMatrix_apply_zero_one,
            hemisphereTransferMatrix_apply_one_zero, hemisphereTransferMatrix_apply_one_one,
            hemisphereInitVec_apply_zero, hemisphereInitVec_apply_one, hemisphereSurfacePoly_def]
          field_simp [hx_pos.ne']; ring
        let t := b - z
        let F := (t ^ 2 + x ^ 2) * z - t * (1 - x)
        have halpha_rel {α : ℝ} (heig : M.mulVec v0 = α • v0) :
            x * t * (1 - α) = F := by
          have h0 := congr_fun heig 0
          simp only [M, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
            hemisphereTransferMatrix_apply_zero_zero, hemisphereTransferMatrix_apply_zero_one,
            hemisphereInitVec_apply_zero, hemisphereInitVec_apply_one, Pi.smul_apply,
            smul_eq_mul] at h0
          dsimp [t, F]
          field_simp [hx_pos.ne'] at h0
          linarith
        have hid_a (d : ℝ) :
            hemisphereSurfacePoly (z + t) (1 + d) z =
              (z + t) * d ^ 2 + ((z + t) ^ 2 * t + 2 * z + t) * d +
                z * ((z + t) * t ^ 3 + (z + t) * t + 1) := by
          rw [hemisphereSurfacePoly_def]; ring
        let C1 := b * t * (t ^ 2 + x ^ 2) + x ^ 4
        let C2 := b * t * (t ^ 2 + x ^ 2) + x * (t ^ 2 * (x + 1) + x ^ 3)
        have hid_c : (t ^ 2 + x ^ 2) * hemisphereSurfacePoly (z + t) (x ^ 2) z - C1 * F =
            t * x * (x - 1) * C2 := by
          have hzt : z + t = b := by dsimp [t]; ring
          dsimp [C1, C2, F]
          rw [hzt, hemisphereSurfacePoly_def]; ring
        have hzt_b : z + t = b := by dsimp [t]; ring
        refine ⟨fun ⟨α, _, hα1, heig⟩ ↦ ?_, fun ⟨hp0, hz0, hzb, hx2_le1⟩ ↦ ?_⟩
        · have hp0 : hemisphereSurfacePoly b (x ^ 2) z = 0 := by
            have h0 := congr_fun heig 0
            have h1 := congr_fun heig 1
            simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
            have hdet0 : (M.mulVec v0) 0 * v0 1 - (M.mulVec v0) 1 * v0 0 = 0 := by
              rw [h0, h1]; ring
            have hcross' := hcross
            rw [hdet0, mul_zero] at hcross'
            linarith
          have hzb_ne : z ≠ b := fun hzb_eq ↦ by
            subst hzb_eq
            have hbx4 : hemisphereSurfacePoly z (x ^ 2) z = z * x ^ 4 := by
              rw [hemisphereSurfacePoly_def]; ring
            have hpos : 0 < z * x ^ 4 := by positivity
            linarith [hp0, hbx4, hpos]
          have hf_eq := halpha_rel heig
          have hzb_lt : z < b := by
            by_contra hge; push Not at hge
            have hgt : b < z := lt_of_le_of_ne hge hzb_ne.symm
            let s := z - b
            have hs_pos : 0 < s := by dsimp [s]; linarith
            have hid_b : F = b * (s ^ 2 + x ^ 2) + s ^ 3 +
                s * ((x - 1 / 2) ^ 2 + 3 / 4) := by
              dsimp [F, t, s]; ring
            have hF_pos : 0 < F := by rw [hid_b]; positivity
            have ht_neg : t < 0 := by dsimp [t]; linarith
            have hlhs_neg : x * t * (1 - α) < 0 :=
              mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hx_pos ht_neg) (by linarith)
            linarith
          have ht_pos : 0 < t := by dsimp [t]; linarith
          have hF_pos : 0 < F := by
            rw [← hf_eq]
            exact mul_pos (mul_pos hx_pos ht_pos) (by linarith)
          have hC1_pos : 0 < C1 := by dsimp [C1]; positivity
          have hC2_pos : 0 < C2 := by dsimp [C2]; positivity
          have hz_ge0 : 0 ≤ z := by
            by_contra hz_neg; push Not at hz_neg
            rcases le_or_gt x 1 with hx_le1 | hx_gt1
            · have h1 : (t ^ 2 + x ^ 2) * z < 0 :=
                mul_neg_of_pos_of_neg (by positivity) hz_neg
              have h2 : 0 ≤ t * (1 - x) := mul_nonneg (le_of_lt ht_pos) (by linarith)
              dsimp [F] at hF_pos
              linarith
            · have hc := hid_c
              rw [hzt_b, hp0, mul_zero, zero_sub] at hc
              have hrhs_pos : 0 < t * x * (x - 1) * C2 :=
                mul_pos (mul_pos (mul_pos ht_pos hx_pos) (by linarith)) hC2_pos
              nlinarith
          have hx2_le1 : x ^ 2 ≤ 1 := by
            by_contra hx2_gt; push Not at hx2_gt
            let d := x ^ 2 - 1
            have hd_pos : 0 < d := by dsimp [d]; linarith
            have ha := hid_a d
            have h1d : 1 + d = x ^ 2 := by dsimp [d]; ring
            rw [hzt_b, h1d, hp0] at ha
            have hrhs_pos : 0 < b * d ^ 2 + (b ^ 2 * t + 2 * z + t) * d +
                z * (b * t ^ 3 + b * t + 1) := by
              have h1 : 0 < b * d ^ 2 := by positivity
              have h2 : 0 < (b ^ 2 * t + 2 * z + t) * d :=
                mul_pos (by positivity) hd_pos
              have h3 : 0 ≤ z * (b * t ^ 3 + b * t + 1) :=
                mul_nonneg hz_ge0 (by positivity)
              linarith
            linarith
          exact ⟨hp0, hz_ge0, le_of_lt hzb_lt, hx2_le1⟩
        · have hzb_lt : z < b := by
            rcases eq_or_lt_of_le hzb with rfl | hlt
            · exfalso
              have hbx4 : hemisphereSurfacePoly z (x ^ 2) z = z * x ^ 4 := by
                rw [hemisphereSurfacePoly_def]; ring
              rw [hbx4] at hp0
              have hpos : 0 < z * x ^ 4 := by positivity
              linarith
            · exact hlt
          have ht_pos : 0 < t := by dsimp [t]; linarith
          have hx_le1 : x ≤ 1 := by nlinarith
          have hx_lt1 : x < 1 := by
            rcases eq_or_lt_of_le hx_le1 with rfl | hlt
            · exfalso
              have ha := hid_a 0
              rw [one_pow] at hp0
              rw [hzt_b, add_zero, hp0] at ha
              simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
                zero_add] at ha
              have hfac_pos : 0 < b * t ^ 3 + b * t + 1 := by positivity
              have hz0_eq : z = 0 := (mul_eq_zero.mp ha.symm).resolve_right hfac_pos.ne'
              exact hess ⟨rfl, hz0_eq⟩
            · exact hlt
          have hv00_pos : 0 < v0 0 := div_pos ht_pos hx_pos
          let α := (M.mulVec v0) 0 / v0 0
          have heig : M.mulVec v0 = α • v0 := by
            have hdet0 : (M.mulVec v0) 0 * v0 1 - (M.mulVec v0) 1 * v0 0 = 0 := by
              apply mul_left_cancel₀ (pow_ne_zero 3 hx_pos.ne')
              rw [hcross, hp0, neg_zero, mul_zero]
            ext i; fin_cases i <;> dsimp [α]
            · exact (div_mul_cancel₀ _ hv00_pos.ne').symm
            · rw [div_mul_eq_mul_div, eq_div_iff hv00_pos.ne']; linarith
          have hα0 : 0 < α := eigenvalue_pos_of_mulVec_eq_smul hx_pos hv0_ne heig
          have hC1_pos : 0 < C1 := by dsimp [C1]; positivity
          have hC2_pos : 0 < C2 := by dsimp [C2]; positivity
          have hc := hid_c
          rw [hzt_b, hp0, mul_zero, zero_sub] at hc
          have hCF_pos : 0 < C1 * F := by
            have hneg : t * x * (x - 1) * C2 < 0 :=
              mul_neg_of_neg_of_pos
                (mul_neg_of_pos_of_neg (mul_pos ht_pos hx_pos) (by linarith)) hC2_pos
            linarith
          have hF_pos : 0 < F := (mul_pos_iff_of_pos_left hC1_pos).mp hCF_pos
          have hf_eq := halpha_rel heig
          rw [← hf_eq] at hF_pos
          have h1α : 0 < 1 - α :=
            (mul_pos_iff_of_pos_left (mul_pos hx_pos ht_pos)).mp hF_pos
          exact ⟨α, hα0, by linarith, heig⟩

end GeneralBSurface

end Papers.arxiv_2402_15934
