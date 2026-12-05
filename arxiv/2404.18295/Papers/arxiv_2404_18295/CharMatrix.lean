module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Rachid Assel, Mouez Dimassi,
   "Spectral analysis and best decay rate of the wave propagator on the tadpole graph",
   arXiv:2404.18295 (v1), https://arxiv.org/abs/2404.18295. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18295.AdjointResolvent
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.MeanValue

/-! # Characteristic Matrices and First-Order Eigenvalue ODE Reduction
Sec. 3 (`main.tex` L596–722) of `arXiv:2404.18295v1`:
- Point-spectrum sets $\Sigma_p$ and $\Sigma_{p,\alpha}$ and decay rate $\omega_\alpha$.
- Characteristic matrices on $\overline{\mathbb{C}^+}$ and $\mathbb{C}^-$ (`\label{Matr}`), their
  determinants, and exact root characterizations.
- First-order exponential ODE uniqueness on $H^1(R_1)$ and $H^1(R_2)$ and reduction of
  $(\mathcal{A}_\alpha - z)U = 0$ to the $3 \times 3$ boundary systems.
Uses standard Lean axioms. Source discrepancies: None. -/

public noncomputable section
namespace Papers.arxiv_2404_18295
open MeasureTheory Set Filter TopologicalSpace intervalIntegral TauCeti
open scoped Topology

/-! ### 1. Spectrum Sets $\Sigma_p$, $\Sigma_{p,\alpha}$, and Decay Rate $\omega_\alpha$ -/

/-- Embedded eigenvalue $z_n = \frac{2\pi n}{L} i$ on $i\mathbb{R}$. -/
def zP (L : ℝ) (n : ℤ) : ℂ := ((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) * Complex.I

theorem zP_def (L : ℝ) (n : ℤ) :
    zP L n = ((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) * Complex.I := by
  unfold zP; rfl

@[simp] theorem zP_re (L : ℝ) (n : ℤ) : (zP L n).re = 0 := by simp [zP]

theorem zP_sq (L : ℝ) (n : ℤ) :
    zP L n ^ 2 = -(((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) ^ 2) := by
  rw [zP, mul_pow, Complex.I_sq]; ring

theorem exp_zP_mul_L {L : ℝ} (hL : 0 < L) (n : ℤ) : Complex.exp (zP L n * L) = 1 := by
  rw [zP]
  have hk : ((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) * Complex.I * L =
      (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hL.ne']
  rw [hk, Complex.exp_int_mul_two_pi_mul_I]

theorem zP_ne_zero {L : ℝ} (hL : 0 < L) {n : ℤ} (hn : n ≠ 0) : zP L n ≠ 0 := by
  dsimp only [zP]
  have hn_r : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) Complex.I_ne_zero
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hn_r) hL.ne'

/-- Set of embedded eigenvalues $\Sigma_p = \{\frac{2\pi n}{L} i : n \in \mathbb{Z}^*\}$. -/
def sigmaP (L : ℝ) : Set ℂ := { z | ∃ n : ℤ, n ≠ 0 ∧ z = zP L n }

theorem sigmaP_def (L : ℝ) : sigmaP L = { z | ∃ n : ℤ, n ≠ 0 ∧ z = zP L n } := by
  unfold sigmaP; rfl

@[simp] theorem mem_sigmaP_iff {L : ℝ} {z : ℂ} :
    z ∈ sigmaP L ↔ ∃ n : ℤ, n ≠ 0 ∧ z = zP L n := Iff.rfl

/-- Positive exponential decay rate $\omega_\alpha = \frac{1}{L}\ln\frac{1+\alpha}{|3-\alpha|}$
for $\alpha \in (1, 3) \cup (3, \infty)$. -/
def decayRate (α L : ℝ) : ℝ := (1 / L) * Real.log ((1 + α) / |3 - α|)

theorem decayRate_def (α L : ℝ) :
    decayRate α L = (1 / L) * Real.log ((1 + α) / |3 - α|) := by
  unfold decayRate; rfl

theorem decayRate_pos {α L : ℝ} (hL : 0 < L) (hα1 : 1 < α) (hα3 : α ≠ 3) :
    0 < decayRate α L := by
  have habs : 0 < |3 - α| := abs_pos.2 (sub_ne_zero.2 hα3.symm)
  have hgt : 1 < (1 + α) / |3 - α| := (one_lt_div habs).2 <| abs_lt.2 <| by
    constructor <;> linarith
  exact mul_pos (one_div_pos.2 hL) (Real.log_pos hgt)

/-- Discrete eigenvalue $z_n(\alpha) \in \mathbb{C}^-$ for $\alpha \in (1, 3) \cup (3, \infty)$. -/
def zPAlpha (α L : ℝ) (n : ℤ) : ℂ :=
  if α < 3 then
    -((decayRate α L : ℝ) : ℂ) + ((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) * Complex.I
  else
    -((decayRate α L : ℝ) : ℂ) + (((2 * (n : ℝ) + 1) * Real.pi / L : ℝ) : ℂ) * Complex.I

theorem zPAlpha_lt_three {α L : ℝ} (h3 : α < 3) (n : ℤ) :
    zPAlpha α L n =
      -((decayRate α L : ℝ) : ℂ) + ((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) * Complex.I := by
  rw [zPAlpha, ite_eq_left h3]

theorem zPAlpha_gt_three {α L : ℝ} (h3 : 3 < α) (n : ℤ) :
    zPAlpha α L n =
      -((decayRate α L : ℝ) : ℂ) + (((2 * (n : ℝ) + 1) * Real.pi / L : ℝ) : ℂ) * Complex.I := by
  rw [zPAlpha, ite_eq_right (not_lt.2 h3.le)]

/-- Discrete point spectrum $\Sigma_{p,\alpha} \subset \mathbb{C}^-$. -/
def sigmaPAlpha (α L : ℝ) : Set ℂ :=
  if 1 < α ∧ α ≠ 3 then Set.range (zPAlpha α L) else ∅

theorem sigmaPAlpha_def (α L : ℝ) :
    sigmaPAlpha α L = if 1 < α ∧ α ≠ 3 then Set.range (zPAlpha α L) else ∅ := by
  unfold sigmaPAlpha; rfl

@[simp] theorem mem_sigmaPAlpha_iff {α L : ℝ} {z : ℂ} :
    z ∈ sigmaPAlpha α L ↔ (1 < α ∧ α ≠ 3) ∧ ∃ n : ℤ, zPAlpha α L n = z := by
  rw [sigmaPAlpha]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem sigmaPAlpha_of_le_one {α L : ℝ} (hα : α ≤ 1) : sigmaPAlpha α L = ∅ := by
  simp [sigmaPAlpha, not_lt.2 hα]

theorem sigmaPAlpha_three (L : ℝ) : sigmaPAlpha 3 L = ∅ := by
  simp [sigmaPAlpha]

theorem sigmaPAlpha_Ioo {α L : ℝ} (h1 : 1 < α) (h3 : α < 3) :
    sigmaPAlpha α L =
      { z | ∃ n : ℤ, z = ((1 / L * Real.log ((3 - α) / (1 + α)) : ℝ) : ℂ) +
        ((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) * Complex.I } := by
  rw [sigmaPAlpha, ite_eq_left ⟨h1, h3.ne⟩]
  ext z; simp only [Set.mem_range, Set.mem_ofPred_eq, zPAlpha, ite_eq_left h3]
  refine exists_congr fun n ↦ ?_
  have hlog : -decayRate α L = 1 / L * Real.log ((3 - α) / (1 + α)) := by
    rw [decayRate, abs_of_pos (sub_pos.2 h3),
      Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
    ring
  rw [eq_comm, ← Complex.ofReal_neg, hlog]

theorem sigmaPAlpha_gt_three {α L : ℝ} (h3 : 3 < α) :
    sigmaPAlpha α L =
      { z | ∃ n : ℤ, z = ((1 / L * Real.log ((α - 3) / (1 + α)) : ℝ) : ℂ) +
        (((2 * (n : ℝ) + 1) * Real.pi / L : ℝ) : ℂ) * Complex.I } := by
  rw [sigmaPAlpha, ite_eq_left ⟨by linarith, h3.ne'⟩]
  ext z; simp only [Set.mem_range, Set.mem_ofPred_eq, zPAlpha, ite_eq_right (not_lt.2 h3.le)]
  refine exists_congr fun n ↦ ?_
  have hlog : -decayRate α L = 1 / L * Real.log ((α - 3) / (1 + α)) := by
    rw [decayRate, abs_of_neg (sub_neg.2 h3), neg_sub,
      Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
    ring
  rw [eq_comm, ← Complex.ofReal_neg, hlog]

theorem zPAlpha_re_eq {α L : ℝ} (n : ℤ) : (zPAlpha α L n).re = -decayRate α L := by
  rw [zPAlpha]; split_ifs <;> simp

theorem zPAlpha_re_neg {α L : ℝ} (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3) (n : ℤ) :
    (zPAlpha α L n).re < 0 := by
  rw [zPAlpha_re_eq]; exact neg_neg_iff_pos.2 (decayRate_pos hL hα.1 hα.2)

theorem zPAlpha_ne_zero {α L : ℝ} (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3) (n : ℤ) :
    zPAlpha α L n ≠ 0 := fun h ↦ by
  have hr := zPAlpha_re_neg hL hα n; rw [h, Complex.zero_re] at hr; exact lt_irrefl 0 hr

theorem exp_zPAlpha_mul_L {α L : ℝ} (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3) (n : ℤ) :
    Complex.exp (zPAlpha α L n * L) = (3 - (α : ℂ)) / (1 + (α : ℂ)) := by
  have h1a : (0 : ℝ) < 1 + α := by linarith
  by_cases h3 : α < 3
  · have h3a : 0 < 3 - α := by linarith
    have hlog : -decayRate α L * L = Real.log ((3 - α) / (1 + α)) := by
      rw [decayRate, abs_of_pos h3a, Real.log_div (by linarith) (by linarith),
        Real.log_div (by linarith) (by linarith)]
      field_simp [hL.ne']; ring
    rw [zPAlpha, ite_eq_left h3, add_mul, Complex.exp_add]
    have hre : -((decayRate α L : ℝ) : ℂ) * (L : ℂ) =
        ((Real.log ((3 - α) / (1 + α)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, hlog]
    have him : ((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) * Complex.I * (L : ℂ) =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hL.ne']
    rw [hre, him, ← Complex.ofReal_exp, Real.exp_log (div_pos h3a h1a),
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
    push_cast; rfl
  · have ha3 : 3 < α := lt_of_le_of_ne (not_lt.1 h3) hα.2.symm
    have ha3_pos : 0 < α - 3 := by linarith
    have hlog : -decayRate α L * L = Real.log ((α - 3) / (1 + α)) := by
      rw [decayRate, abs_of_neg (sub_neg.2 ha3), neg_sub, Real.log_div (by linarith) (by linarith),
        Real.log_div (by linarith) (by linarith)]
      field_simp [hL.ne']; ring
    rw [zPAlpha, ite_eq_right h3, add_mul, Complex.exp_add]
    have hre : -((decayRate α L : ℝ) : ℂ) * (L : ℂ) =
        ((Real.log ((α - 3) / (1 + α)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, hlog]
    have him : (((2 * (n : ℝ) + 1) * Real.pi / L : ℝ) : ℂ) * Complex.I * (L : ℂ) =
        Real.pi * Complex.I + (n : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hL.ne']; ring
    rw [hre, him, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I,
      mul_one, ← Complex.ofReal_exp, Real.exp_log (div_pos ha3_pos h1a)]
    push_cast; ring

/-! ### 2. Characteristic Matrices and Determinant Root Characterizations -/

/-- Characteristic matrix on $\overline{\mathbb{C}^+}$ from `(3.2)–(3.3)`. -/
def charMatrixPos (α L : ℝ) (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 1, -1;
     Complex.exp (-z * L), Complex.exp (z * L), -1;
     Complex.exp (-z * L) - 1, 1 - Complex.exp (z * L), -(1 + (α : ℂ))]

/-- Characteristic matrix $\mathcal{M}_\alpha(z)$ on $\mathbb{C}^-$ (`\label{Matr}`, `(3.5)`). -/
def charMatrixNeg (α L : ℝ) (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, -1, -1;
     1, -Complex.exp (z * L), -Complex.exp (-z * L);
     1 - (α : ℂ), 1 - Complex.exp (z * L), Complex.exp (-z * L) - 1]

theorem charMatrixPos_def (α L : ℝ) (z : ℂ) :
    charMatrixPos α L z =
      !![1, 1, -1;
         Complex.exp (-z * L), Complex.exp (z * L), -1;
         Complex.exp (-z * L) - 1, 1 - Complex.exp (z * L), -(1 + (α : ℂ))] := by
  unfold charMatrixPos; rfl

theorem charMatrixNeg_def (α L : ℝ) (z : ℂ) :
    charMatrixNeg α L z =
      !![1, -1, -1;
         1, -Complex.exp (z * L), -Complex.exp (-z * L);
         1 - (α : ℂ), 1 - Complex.exp (z * L), Complex.exp (-z * L) - 1] := by
  unfold charMatrixNeg; rfl

theorem charMatrixNeg_mulVec (α L : ℝ) (z : ℂ) (x₀ x₁ x₂ : ℂ) :
    (charMatrixNeg α L z).mulVec ![x₀, x₁, x₂] =
      ![x₀ - x₁ - x₂,
        x₀ - Complex.exp (z * L) * x₁ - Complex.exp (-z * L) * x₂,
        (1 - (α : ℂ)) * x₀ + (1 - Complex.exp (z * L)) * x₁ +
          (Complex.exp (-z * L) - 1) * x₂] := by
  ext i; fin_cases i
  · simp [charMatrixNeg, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · simp [charMatrixNeg, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · simp [charMatrixNeg, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem det_charMatrixPos (α L : ℝ) (z : ℂ) :
    (charMatrixPos α L z).det =
      -(Complex.exp (-z * L) * (Complex.exp (z * L) - 1) *
        (((α : ℂ) + 3) * Complex.exp (z * L) - (1 - (α : ℂ)))) := by
  rw [Matrix.det_fin_three]
  simp only [charMatrixPos, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one]
  rw [neg_mul, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero (z * L)]; ring

theorem det_charMatrixNeg (α L : ℝ) (z : ℂ) :
    (charMatrixNeg α L z).det =
      Complex.exp (-z * L) * (Complex.exp (z * L) - 1) *
        (((α : ℂ) + 1) * Complex.exp (z * L) - (3 - (α : ℂ))) := by
  rw [Matrix.det_fin_three]
  simp only [charMatrixNeg, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one]
  rw [neg_mul, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero (z * L)]; ring

theorem det_charMatrixPos_eq_zero_iff {α L : ℝ} (hL : 0 < L) (hα : 0 ≤ α) {z : ℂ}
    (hzre : 0 ≤ z.re) (hz : z ≠ 0) :
    (charMatrixPos α L z).det = 0 ↔ z ∈ sigmaP L := by
  have hC_ne : ((α : ℂ) + 3) * Complex.exp (z * L) - (1 - (α : ℂ)) ≠ 0 := by
    intro h0
    have heq : ((α : ℂ) + 3) * Complex.exp (z * L) = 1 - (α : ℂ) := sub_eq_zero.1 h0
    have hnorm := congrArg (‖·‖) heq
    rw [norm_mul, Complex.norm_exp, show (z * (L : ℂ)).re = z.re * L by simp [Complex.mul_re],
      show ((α : ℂ) + 3) = ((α + 3 : ℝ) : ℂ) by push_cast; rfl,
      show 1 - (α : ℂ) = ((1 - α : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith), Real.norm_eq_abs]
      at hnorm
    have hge : α + 3 ≤ (α + 3) * Real.exp (z.re * L) :=
      le_mul_of_one_le_right (by linarith) (Real.one_le_exp (mul_nonneg hzre hL.le))
    have hle : |1 - α| ≤ 1 + α := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  rw [det_charMatrixPos, neg_eq_zero, mul_eq_zero, mul_eq_zero, or_iff_left hC_ne,
    or_iff_right (Complex.exp_ne_zero _), sub_eq_zero, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, fun h0 ↦ hz ?_, ?_⟩
    · rw [h0, Int.cast_zero, zero_mul] at hn
      exact mul_eq_zero.1 hn |>.resolve_right (by exact_mod_cast hL.ne')
    · apply mul_right_cancel₀ (Complex.ofReal_ne_zero.2 hL.ne')
      rw [hn, zP]; push_cast; field_simp [hL.ne']
  · rintro ⟨n, _, rfl⟩
    exact ⟨n, by rw [zP]; push_cast; field_simp [hL.ne']⟩

theorem det_charMatrixNeg_eq_zero_iff {α L : ℝ} (hL : 0 < L) (hα : 0 ≤ α) {z : ℂ}
    (hzre : z.re < 0) :
    (charMatrixNeg α L z).det = 0 ↔ z ∈ sigmaPAlpha α L := by
  have hnorm_lt : ‖Complex.exp (z * L)‖ < 1 := by
    rw [Complex.norm_exp, show (z * (L : ℂ)).re = z.re * L by simp [Complex.mul_re]]
    exact Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos hzre hL)
  have hsub_ne : Complex.exp (z * L) - 1 ≠ 0 := fun h0 ↦ by
    rw [sub_eq_zero.1 h0, norm_one] at hnorm_lt; exact lt_irrefl 1 hnorm_lt
  rw [det_charMatrixNeg, mul_eq_zero, mul_eq_zero, or_iff_right (by
    rintro (h | h)
    · exact Complex.exp_ne_zero _ h
    · exact hsub_ne h)]
  by_cases h1 : 1 < α ∧ α ≠ 3
  · have ha_ne : ((α : ℂ) + 1) ≠ 0 := by exact_mod_cast (by linarith : α + 1 ≠ 0)
    have heq0 : ((α : ℂ) + 1) * Complex.exp (z * L) - (3 - (α : ℂ)) = 0 ↔
        Complex.exp (z * L) = (3 - (α : ℂ)) / (1 + (α : ℂ)) := by
      rw [sub_eq_zero, add_comm (1 : ℂ) (α : ℂ), eq_div_iff ha_ne, mul_comm]
    rw [heq0, ← exp_zPAlpha_mul_L hL h1 0, ← sub_eq_zero]
    have hdiv : (Complex.exp (z * L) - Complex.exp (zPAlpha α L 0 * L) = 0) ↔
        Complex.exp ((z - zPAlpha α L 0) * L) = 1 := by
      have hm : Complex.exp (z * L) =
          Complex.exp ((z - zPAlpha α L 0) * L) * Complex.exp (zPAlpha α L 0 * L) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hm, sub_eq_zero, mul_eq_right₀ (Complex.exp_ne_zero _)]
    rw [hdiv, Complex.exp_eq_one_iff, sigmaPAlpha, ite_eq_left h1]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      apply mul_right_cancel₀ (Complex.ofReal_ne_zero.2 hL.ne')
      have hz_eq : z * L = zPAlpha α L 0 * L + (n : ℂ) * (2 * Real.pi * Complex.I) := by
        linear_combination hn
      rw [hz_eq, zPAlpha, zPAlpha]
      split_ifs <;> · push_cast; field_simp [hL.ne']; ring
    · rintro ⟨n, rfl⟩
      refine ⟨n, ?_⟩
      rw [zPAlpha, zPAlpha]; split_ifs <;> · push_cast; field_simp [hL.ne']; ring
  · constructor
    · intro h0
      have heq : ((α : ℂ) + 1) * Complex.exp (z * L) = 3 - (α : ℂ) := sub_eq_zero.1 h0
      rcases le_or_gt α 1 with hle1 | hgt1
      · have hnorm := congrArg (‖·‖) heq
        rw [norm_mul, show (α : ℂ) + 1 = ((α + 1 : ℝ) : ℂ) by push_cast; rfl,
          show 3 - (α : ℂ) = ((3 - α : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg (by linarith)] at hnorm
        nlinarith
      · have ha3 : α = 3 := by by_contra hne; exact h1 ⟨hgt1, hne⟩
        subst ha3; norm_num at heq
    · intro hzmem; rw [sigmaPAlpha, ite_eq_right h1] at hzmem; simp at hzmem

/-! ### 3. First-Order Exponential ODE Uniqueness on $H^1(R_1)$ and $H^1(R_2)$ -/

private theorem hasDerivAt_cexp_mul (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (w * s)) (w * Complex.exp (w * t)) t :=
  ((Complex.hasDerivAt_exp (w * t)).comp t (Complex.ofRealCLM.hasDerivAt.const_mul w)).congr_deriv
    (by simp [mul_comm])

private theorem h1r1_hasDerivAt_exp_mul (u : H1R1) (μ : ℂ) (hd : u.deriv = μ • u.val)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (-μ * x) * u.contRep x) 0 t := by
  have hi : ∀ x : ℝ, 0 ≤ x → u.contRep x - u.contRep 0 = ∫ s in (0 : ℝ)..x, μ * u.contRep s := by
    intro x hx
    have hsub := (H1R1.toDotH1 u).contRep_sub_contRep le_rfl hx
    rw [H1R1.toDotH1_deriv] at hsub
    change u.contRep x - u.contRep 0 = ∫ s in (0 : ℝ)..x, u.deriv s at hsub
    rw [hsub, intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).1 ?_)
    have hae : (u.deriv : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] fun s ↦ μ * u.contRep s := by
      rw [hd]
      exact (Lp.coeFn_smul μ u.val).trans
        (u.ae_eq_contRep.mono fun _ hs ↦ by simp [hs, smul_eq_mul])
    exact ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hae
  have hcont : Continuous fun s ↦ μ * u.contRep (max s 0) :=
    continuous_const.mul
      (u.continuousOn_contRep.comp_continuous (continuous_id.max continuous_const)
        fun _ ↦ le_max_right _ _)
  have hint : IntervalIntegrable (fun s ↦ μ * u.contRep (max s 0)) volume 0 t :=
    hcont.intervalIntegrable 0 t
  have hd_int : HasDerivAt (fun x ↦ u.contRep 0 + ∫ s in (0 : ℝ)..x, μ * u.contRep (max s 0))
      (μ * u.contRep (max t 0)) t :=
    (intervalIntegral.integral_hasDerivAt_right hint (hcont.stronglyMeasurableAtFilter _ _)
      hcont.continuousAt).const_add (u.contRep 0)
  have hd_u : HasDerivAt u.contRep (μ * u.contRep t) t := by
    rw [max_eq_left ht.le] at hd_int
    refine hd_int.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun x hx ↦ ?_)
    have hx0 : (0 : ℝ) ≤ x := hx.le
    rw [← add_eq_of_eq_sub' (hi x hx0).symm]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hx0] at hs; rw [max_eq_left hs.1]
  exact ((hasDerivAt_cexp_mul (-μ) t).mul hd_u).congr_deriv (by ring)

theorem h1r1_eq_traceZero_mul_exp (u : H1R1) (μ : ℂ) (hd : u.deriv = μ • u.val) :
    ∀ x : ℝ, 0 ≤ x → u.contRep x = u.traceZero * Complex.exp (μ * x) := by
  let g : ℝ → ℂ := fun x ↦ Complex.exp (-μ * x) * u.contRep x
  have hg_cont : ContinuousOn g (Ici 0) :=
    (Continuous.continuousOn (by fun_prop)).mul u.continuousOn_contRep
  have hconst_pos : ∀ x ∈ Ioi (0 : ℝ), g x = g 1 := fun x hx ↦
    isPreconnected_Ioi.eq_of_hasDerivWithinAt_zero
      (fun t ht ↦ (h1r1_hasDerivAt_exp_mul u μ hd ht).hasDerivWithinAt) hx (by norm_num)
  have h01 : g 0 = g 1 := by
    have hlim1 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
      (hg_cont 0 self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hlim2 : Tendsto g (𝓝[>] 0) (𝓝 (g 1)) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun x hx ↦ (hconst_pos x hx).symm)
    exact tendsto_nhds_unique hlim1 hlim2
  intro x hx
  have hgx : g x = u.traceZero := by
    have hg0 : g 0 = u.traceZero := by simp [g, H1R1.traceZero_eq_contRep_zero]
    rcases eq_or_lt_of_le hx with rfl | hxt
    · exact hg0
    · exact (hconst_pos x hxt).trans (h01.symm.trans hg0)
  calc
    u.contRep x = Complex.exp (μ * x) * g x := by
      dsimp only [g]; rw [← mul_assoc, ← Complex.exp_add]; simp
    _ = u.traceZero * Complex.exp (μ * x) := by rw [hgx, mul_comm]

theorem h1r1_eq_zero_of_deriv_eq_smul_re_nonneg (u : H1R1) {μ : ℂ} (hre : 0 ≤ μ.re)
    (hd : u.deriv = μ • u.val) : u = 0 := by
  have hrep := h1r1_eq_traceZero_mul_exp u μ hd
  have htz : u.traceZero = 0 := by
    by_contra hne
    have hpos : 0 < ‖u.traceZero‖ := norm_pos_iff.2 hne
    have hge : ∀ x : ℝ, 0 ≤ x → ‖u.traceZero‖ ≤ ‖u.contRep x‖ := fun x hx ↦ by
      rw [hrep x hx, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg hre hx))
    have hlim := u.tendsto_contRep_atTop.norm
    rw [norm_zero] at hlim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (‖u.traceZero‖ / 2) (half_pos hpos)
    have hlt := hN (max N 0) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    linarith [hge (max N 0) (le_max_right _ _)]
  refine EdgeHm.ext_one ?_
  rw [EdgeHm.val_zero]
  refine Lp.ext ?_
  refine u.ae_eq_contRep.trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 (volume.restrict (edgeR1 : Set ℝ))).symm
  filter_upwards [ae_restrict_mem isOpen_Ioi.measurableSet] with x hx
  rw [hrep x hx.le, htz, zero_mul, Pi.zero_apply]

private theorem h1r2_hasDerivAt_exp_mul {L : ℝ} (hL : 0 < L) (u : H1R2 L) (μ : ℂ)
    (hd : u.deriv = μ • u.val) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (-μ * x) * u.contRep x) 0 t := by
  have hi : ∀ x ∈ Icc 0 L, u.contRep x - u.contRep 0 = ∫ s in (0 : ℝ)..x, μ * u.contRep s := by
    intro x hx
    have hsub := (H1R2.toDotH1 L u).contRep_sub_contRep hL (left_mem_Icc.2 hL.le) hx
    rw [H1R2.toDotH1_deriv] at hsub
    change u.contRep x - u.contRep 0 = ∫ s in (0 : ℝ)..x, u.deriv s at hsub
    rw [hsub, intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).1 ?_)
    have hae : (u.deriv : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)] fun s ↦ μ * u.contRep s := by
      rw [hd]
      exact (Lp.coeFn_smul μ u.val).trans
        ((u.ae_eq_contRep hL).mono fun _ hs ↦ by simp [hs, smul_eq_mul])
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2) hae
  let uc : ℝ → ℂ := fun s ↦ μ * u.contRep (min (max s 0) L)
  have huc_cont : Continuous uc :=
    continuous_const.mul ((u.continuousOn_contRep hL).comp_continuous
      ((continuous_id.max continuous_const).min continuous_const) fun s ↦
        ⟨le_min (le_max_right _ _) hL.le, min_le_right _ _⟩)
  have hd_int : HasDerivAt (fun x ↦ u.contRep 0 + ∫ s in (0 : ℝ)..x, uc s) (uc t) t :=
    (intervalIntegral.integral_hasDerivAt_right (huc_cont.intervalIntegrable 0 t)
      (huc_cont.stronglyMeasurableAtFilter _ _) huc_cont.continuousAt).const_add (u.contRep 0)
  have hd_u : HasDerivAt u.contRep (μ * u.contRep t) t := by
    have huc_t : uc t = μ * u.contRep t := by
      dsimp only [uc]; rw [max_eq_left ht.1.le, min_eq_left ht.2.le]
    rw [huc_t] at hd_int
    refine hd_int.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun x hx ↦ ?_)
    have hxc := Ioo_subset_Icc_self hx
    rw [← add_eq_of_eq_sub' (hi x hxc).symm]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hxc.1] at hs
    dsimp only [uc]; rw [max_eq_left hs.1, min_eq_left (hs.2.trans hxc.2)]
  exact ((hasDerivAt_cexp_mul (-μ) t).mul hd_u).congr_deriv (by ring)

theorem h1r2_eq_traceZero_mul_exp {L : ℝ} (hL : 0 < L) (u : H1R2 L) (μ : ℂ)
    (hd : u.deriv = μ • u.val) :
    ∀ x ∈ Icc 0 L, u.contRep x = u.traceZero * Complex.exp (μ * x) := by
  let g : ℝ → ℂ := fun x ↦ Complex.exp (-μ * x) * u.contRep x
  have hg_cont : ContinuousOn g (Icc 0 L) :=
    (Continuous.continuousOn (by fun_prop)).mul (u.continuousOn_contRep hL)
  have hmid : L / 2 ∈ Ioo 0 L := ⟨half_pos hL, half_lt_self hL⟩
  have hconst_ioo : ∀ x ∈ Ioo 0 L, g x = g (L / 2) := fun x hx ↦
    isPreconnected_Ioo.eq_of_hasDerivWithinAt_zero
      (fun t ht ↦ (h1r2_hasDerivAt_exp_mul hL u μ hd ht).hasDerivWithinAt) hx hmid
  have hg_mem_L2 : g (L / 2) = g 0 := by
    have hlim1 : Tendsto g (𝓝[Ioo 0 L] 0) (𝓝 (g 0)) :=
      (hg_cont 0 (left_mem_Icc.2 hL.le)).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    have hlim2 : Tendsto g (𝓝[Ioo 0 L] 0) (𝓝 (g (L / 2))) :=
      tendsto_const_nhds.congr'
        (eventually_mem_nhdsWithin.mono fun x hx ↦ (hconst_ioo x hx).symm)
    have : (𝓝[Ioo 0 L] 0).NeBot := by
      rw [mem_closure_iff_nhdsWithin_neBot.symm, closure_Ioo hL.ne]
      exact left_mem_Icc.2 hL.le
    exact (tendsto_nhds_unique hlim1 hlim2).symm
  have hg_L : g L = g 0 := by
    have hlim1 : Tendsto g (𝓝[Ioo 0 L] L) (𝓝 (g L)) :=
      (hg_cont L (right_mem_Icc.2 hL.le)).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    have hlim2 : Tendsto g (𝓝[Ioo 0 L] L) (𝓝 (g 0)) :=
      tendsto_const_nhds.congr'
        (eventually_mem_nhdsWithin.mono fun x hx ↦ hg_mem_L2.symm.trans (hconst_ioo x hx).symm)
    have : (𝓝[Ioo 0 L] L).NeBot := by
      rw [mem_closure_iff_nhdsWithin_neBot.symm, closure_Ioo hL.ne]
      exact right_mem_Icc.2 hL.le
    exact tendsto_nhds_unique hlim1 hlim2
  intro x hx
  have hg0 : g 0 = u.traceZero := by simp [g, H1R2.traceZero_eq_contRep_zero]
  have hgx : g x = u.traceZero := by
    rcases eq_or_lt_of_le hx.1 with rfl | hx1
    · exact hg0
    · rcases eq_or_lt_of_le hx.2 with rfl | hx2
      · exact hg_L.trans hg0
      · exact (hconst_ioo x ⟨hx1, hx2⟩).trans (hg_mem_L2.trans hg0)
  calc
    u.contRep x = Complex.exp (μ * x) * g x := by
      dsimp only [g]; rw [← mul_assoc, ← Complex.exp_add]; simp
    _ = u.traceZero * Complex.exp (μ * x) := by rw [hgx, mul_comm]

theorem h1r2_eq_zero_of_traceZero_zero {L : ℝ} (hL : 0 < L) (u : H1R2 L) (μ : ℂ)
    (hd : u.deriv = μ • u.val) (ht0 : u.traceZero = 0) : u = 0 := by
  have hrep := h1r2_eq_traceZero_mul_exp hL u μ hd
  refine EdgeHm.ext_one ?_
  rw [EdgeHm.val_zero]
  refine Lp.ext ?_
  refine (u.ae_eq_contRep hL).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 (volume.restrict (edgeR2 L : Set ℝ))).symm
  filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
  rw [hrep x (Ioo_subset_Icc_self hx), ht0, zero_mul, Pi.zero_apply]

end Papers.arxiv_2404_18295
