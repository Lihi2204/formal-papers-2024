module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Nonlinear Maccone-Pati
   Uncertainty Principle", arXiv:2402.08591, https://arxiv.org/abs/2402.08591. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzFree.LipZero
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2402_08591.HilbertUncertainty

/-!
# Counterexamples for Nonlinear Maccone–Pati Uncertainty Inequalities

This module formalizes concrete, machine-checked counterexamples for two mathematical discrepancies
in K. Mahesh Krishna, *Nonlinear Maccone-Pati Uncertainty Principle* (`arXiv:2402.08591v1`,
`MACCONE-PATI.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **`lipZero_sum_one_counterexample` (`MACCONE-PATI.tex`, Corollaries 2.3, 2.7, and 2.9, lines 215,
   253, and 286)**: The nonlinear pointed-Lipschitz corollaries assume only `a + b = 1` (together
   with `φ ∈ X^#`, `‖φ‖_{Lip_0} ≤ 1`, and `φ(x) = 0`), omitting the required condition `a = b` (or
   `a = b = 0`) needed for `φ((A - B)x) = φ((A - B)x - (a - b)x)`. Taking `X = ℂ` (or
   `EuclideanSpace ℂ (Fin 2)`), `f = 1`, `a = 2`, `b = -1` (so `a + b = 1`), constant maps
   `A _ = 2`, `B _ = -1`, and `φ(z) = min(‖z‖, ‖z - 1‖)` gives `‖φ‖_{Lip_0} ≤ 1`, `φ(0) = 0`,
   `φ(f) = 0`, and `Δ_f(A, a) = Δ_f(B, b) = 0`, whereas `‖φ((A - B)f)‖ = ‖φ(3)‖ = 2`, violating
   every claimed lower bound for every `p > 0` and `C > 0`.
2. **`maccone_pati_second_sign_counterexample` (`MACCONE-PATI.tex`, Section 1, line 123)**:
   The second Maccone–Pati inequality is printed with `-i ⟪[A, B] h, h⟫ + |⟪(A + i B) h, k⟫|^2`
   instead of pairing `-i ⟪[A, B] h, h⟫` with `|⟪(A - i B) h, k⟫|^2` (or `+i ⟪[A, B] h, h⟫` with
   `|⟪(A + i B) h, k⟫|^2`). On `EuclideanSpace ℂ (Fin 2)` with Pauli matrices `A = σ_x`, `B = σ_y`
   and orthonormal basis vectors `h = e₁`, `k = e₀`, we have `Δ_h(A)^2 + Δ_h(B)^2 = 2`, whereas
   `Re(-i ⟪[A, B] h, h⟫_ℂ) + ‖⟪(A + i B) h, k⟫_ℂ‖^2 = 2 + 4 = 6 > 2`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2402_08591

section PointedLipschitzErratum

/-- Helper Lipschitz bound on `ℂ`: `z ↦ ((min ‖z‖ ‖z - 1‖ : ℝ) : ℂ)` is `1`-Lipschitz. -/
private theorem lipschitzWith_coneC :
    LipschitzWith 1 (fun z : ℂ ↦ ((min ‖z‖ ‖z - 1‖ : ℝ) : ℂ)) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, Complex.dist_eq]
  have h0 : |‖z₁‖ - ‖z₂‖| ≤ ‖z₁ - z₂‖ := abs_norm_sub_norm_le z₁ z₂
  have h1 : |‖z₁ - 1‖ - ‖z₂ - 1‖| ≤ ‖z₁ - z₂‖ := by
    calc |‖z₁ - 1‖ - ‖z₂ - 1‖|
      _ ≤ ‖(z₁ - 1) - (z₂ - 1)‖ := abs_norm_sub_norm_le _ _
      _ = ‖z₁ - z₂‖ := by ring_nf
  rw [abs_le] at h0 h1 ⊢
  constructor
  · have hmin : -‖z₁ - z₂‖ + min ‖z₂‖ ‖z₂ - 1‖ ≤ min ‖z₁‖ ‖z₁ - 1‖ := by
      rw [le_min_iff]
      exact ⟨by linarith [min_le_left ‖z₂‖ ‖z₂ - 1‖], by linarith [min_le_right ‖z₂‖ ‖z₂ - 1‖]⟩
    linarith
  · have hmin : min ‖z₁‖ ‖z₁ - 1‖ ≤ ‖z₁ - z₂‖ + min ‖z₂‖ ‖z₂ - 1‖ := by
      rw [min_le_iff]
      by_cases hle : ‖z₂‖ ≤ ‖z₂ - 1‖
      · left; linarith [min_le_left ‖z₁‖ ‖z₁ - 1‖, min_eq_left hle]
      · right; linarith [min_le_right ‖z₁‖ ‖z₁ - 1‖, min_eq_right (le_of_not_ge hle)]
    linarith

/-- Test functional `φ(z) = min(‖z‖, ‖z - 1‖)` in `LipZeroMap ℂ 0 ℂ`, vanishing at both `0` and `1`
with pointed Lipschitz norm at most `1`. -/
private noncomputable def lipZeroConeC : LipZeroMap ℂ (0 : ℂ) ℂ :=
  LipZeroMap.mkOfLipschitzWith
    (fun z : ℂ ↦ ((min ‖z‖ ‖z - 1‖ : ℝ) : ℂ))
    lipschitzWith_coneC
    (by simp)

private theorem norm_lipZeroConeC_le_one : ‖lipZeroConeC‖ ≤ 1 :=
  (LipZeroMap.norm_le_one_iff_lipschitzWith lipZeroConeC).mpr lipschitzWith_coneC

private theorem lipZeroConeC_one : lipZeroConeC 1 = 0 := by
  simp [lipZeroConeC]

private theorem lipZeroConeC_three : lipZeroConeC 3 = 2 := by
  norm_num [lipZeroConeC]

/-- **Counterexample to `a + b = 1` in Corollaries 2.3, 2.7, and 2.9 (`MACCONE-PATI.tex`, lines 215,
253, and 286)**: on `ℂ`, with `f = 1`, `a = 2`, `b = -1` (so `a + b = 1`), constant maps
`A _ = 2`, `B _ = -1`, and `φ(z) = min(‖z‖, ‖z - 1‖)` satisfying `φ(0) = 0`, `‖φ‖_{Lip_0} ≤ 1`,
and `φ(f) = 0`, we have `‖A f - a • f‖ = 0` and `‖B f - b • f‖ = 0`, while for every `p > 0`
and `C > 0`, `‖A f - a • f‖^p + ‖B f - b • f‖^p = 0 < C * (‖φ(A f + B f)‖^p + ‖φ(A f - B f)‖^p)`. -/
theorem lipZero_sum_one_counterexample :
    ∃ (f a b : ℂ) (A B : ℂ → ℂ) (φ : LipZeroMap ℂ (0 : ℂ) ℂ),
      a + b = 1 ∧ ‖φ‖ ≤ 1 ∧ φ f = 0 ∧
      ‖A f - a • f‖ = 0 ∧ ‖B f - b • f‖ = 0 ∧
      ∀ {p C : ℝ}, 0 < p → 0 < C →
        ‖A f - a • f‖ ^ p + ‖B f - b • f‖ ^ p <
          C * (‖φ (A f + B f)‖ ^ p + ‖φ (A f - B f)‖ ^ p) := by
  refine ⟨1, 2, -1, fun _ ↦ 2, fun _ ↦ -1, lipZeroConeC, ?_, norm_lipZeroConeC_le_one,
    lipZeroConeC_one, ?_, ?_, ?_⟩
  · ring
  · simp
  · simp
  · intro p C hp hC
    have hsum : (fun _ : ℂ ↦ (2 : ℂ)) 1 + (fun _ : ℂ ↦ (-1 : ℂ)) 1 = (1 : ℂ) := by ring
    have hdiff : (fun _ : ℂ ↦ (2 : ℂ)) 1 - (fun _ : ℂ ↦ (-1 : ℂ)) 1 = (3 : ℂ) := by ring
    simp only [smul_eq_mul, mul_one, sub_self, norm_zero, Real.zero_rpow hp.ne', add_zero]
    rw [hsum, hdiff, lipZeroConeC_one, lipZeroConeC_three, norm_zero, Real.zero_rpow hp.ne',
      zero_add]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    exact mul_pos hC (Real.rpow_pos_of_pos zero_lt_two p)

/-- Weighted variant of `lipZero_sum_one_counterexample` directly refuting Corollary 2.7
(`MACCONE-PATI.tex`, line 253) for every `p > 0`, prefactor `C₁ > 0`, and LWP constant `C₂ > 0`. -/
theorem lipZero_sum_one_counterexample_weighted :
    ∃ (f a b : ℂ) (A B : ℂ → ℂ) (φ : LipZeroMap ℂ (0 : ℂ) ℂ),
      a + b = 1 ∧ ‖φ‖ ≤ 1 ∧ φ f = 0 ∧
      ‖A f - a • f‖ = 0 ∧ ‖B f - b • f‖ = 0 ∧
      ∀ {p C₁ C₂ : ℝ}, 0 < p → 0 < C₁ → 0 < C₂ →
        ‖A f - a • f‖ ^ p + ‖B f - b • f‖ ^ p <
          C₁ * (‖φ (A f + B f)‖ ^ p + C₂ * ‖φ (A f - B f)‖ ^ p) := by
  refine ⟨1, 2, -1, fun _ ↦ 2, fun _ ↦ -1, lipZeroConeC, ?_, norm_lipZeroConeC_le_one,
    lipZeroConeC_one, ?_, ?_, ?_⟩
  · ring
  · simp
  · simp
  · intro p C₁ C₂ hp hC₁ hC₂
    have hsum : (fun _ : ℂ ↦ (2 : ℂ)) 1 + (fun _ : ℂ ↦ (-1 : ℂ)) 1 = (1 : ℂ) := by ring
    have hdiff : (fun _ : ℂ ↦ (2 : ℂ)) 1 - (fun _ : ℂ ↦ (-1 : ℂ)) 1 = (3 : ℂ) := by ring
    simp only [smul_eq_mul, mul_one, sub_self, norm_zero, Real.zero_rpow hp.ne', add_zero]
    rw [hsum, hdiff, lipZeroConeC_one, lipZeroConeC_three, norm_zero, Real.zero_rpow hp.ne',
      zero_add]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    exact mul_pos hC₁ (mul_pos hC₂ (Real.rpow_pos_of_pos zero_lt_two p))

/-- Two-dimensional complex Hilbert space `ℂ² = EuclideanSpace ℂ (Fin 2)` realization of the
`a + b = 1` counterexample for Corollaries 2.3, 2.7, and 2.9. -/
theorem lipZero_sum_one_counterexample_euclideanSpace :
    ∃ (f : EuclideanSpace ℂ (Fin 2)) (a b : ℂ)
      (A B : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2))
      (φ : LipZeroMap (EuclideanSpace ℂ (Fin 2)) 0 ℂ),
      a + b = 1 ∧ ‖φ‖ ≤ 1 ∧ φ f = 0 ∧
      ‖A f - a • f‖ = 0 ∧ ‖B f - b • f‖ = 0 ∧
      ∀ {p C : ℝ}, 0 < p → 0 < C →
        ‖A f - a • f‖ ^ p + ‖B f - b • f‖ ^ p <
          C * (‖φ (A f + B f)‖ ^ p + ‖φ (A f - B f)‖ ^ p) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hlip : LipschitzWith 1
      (fun z : EuclideanSpace ℂ (Fin 2) ↦ ((min ‖z‖ ‖z - e₀‖ : ℝ) : ℂ)) := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, dist_eq_norm]
    have h0 : |‖z₁‖ - ‖z₂‖| ≤ ‖z₁ - z₂‖ := abs_norm_sub_norm_le z₁ z₂
    have h1 : |‖z₁ - e₀‖ - ‖z₂ - e₀‖| ≤ ‖z₁ - z₂‖ :=
      (abs_norm_sub_norm_le (z₁ - e₀) (z₂ - e₀)).trans_eq (by rw [sub_sub_sub_cancel_right])
    rw [abs_le] at h0 h1 ⊢
    constructor
    · have hmin : -‖z₁ - z₂‖ + min ‖z₂‖ ‖z₂ - e₀‖ ≤ min ‖z₁‖ ‖z₁ - e₀‖ := by
        rw [le_min_iff]
        exact ⟨by linarith [min_le_left ‖z₂‖ ‖z₂ - e₀‖], by linarith [min_le_right ‖z₂‖ ‖z₂ - e₀‖]⟩
      linarith
    · have hmin : min ‖z₁‖ ‖z₁ - e₀‖ ≤ ‖z₁ - z₂‖ + min ‖z₂‖ ‖z₂ - e₀‖ := by
        rw [min_le_iff]
        by_cases hle : ‖z₂‖ ≤ ‖z₂ - e₀‖
        · left; linarith [min_le_left ‖z₁‖ ‖z₁ - e₀‖, min_eq_left hle]
        · right; linarith [min_le_right ‖z₁‖ ‖z₁ - e₀‖, min_eq_right (le_of_not_ge hle)]
      linarith
  let φ : LipZeroMap (EuclideanSpace ℂ (Fin 2)) 0 ℂ :=
    LipZeroMap.mkOfLipschitzWith
      (fun z : EuclideanSpace ℂ (Fin 2) ↦ ((min ‖z‖ ‖z - e₀‖ : ℝ) : ℂ))
      hlip
      (by simp)
  refine ⟨e₀, 2, -1, fun _ ↦ (2 : ℂ) • e₀, fun _ ↦ (-1 : ℂ) • e₀, φ, ?_,
    (LipZeroMap.norm_le_one_iff_lipschitzWith φ).mpr hlip, by simp [φ], by simp, by simp, ?_⟩
  · ring
  · intro p C hp hC
    have hsum : (2 : ℂ) • e₀ + (-1 : ℂ) • e₀ = e₀ := by
      rw [← add_smul]
      norm_num
    have hdiff : (2 : ℂ) • e₀ - (-1 : ℂ) • e₀ = (3 : ℂ) • e₀ := by
      rw [← sub_smul]
      norm_num
    have hdiff_sub : (3 : ℂ) • e₀ - e₀ = (2 : ℂ) • e₀ := by
      calc (3 : ℂ) • e₀ - e₀
        _ = (3 : ℂ) • e₀ - (1 : ℂ) • e₀ := by rw [one_smul]
        _ = ((3 : ℂ) - 1) • e₀ := (sub_smul (3 : ℂ) 1 e₀).symm
        _ = (2 : ℂ) • e₀ := by norm_num
    have hφ_sum : φ ((2 : ℂ) • e₀ + (-1 : ℂ) • e₀) = 0 := by
      rw [hsum]
      simp [φ]
    have hφ_diff : φ ((2 : ℂ) • e₀ - (-1 : ℂ) • e₀) = 2 := by
      rw [hdiff]
      change ((min ‖(3 : ℂ) • e₀‖ ‖(3 : ℂ) • e₀ - e₀‖ : ℝ) : ℂ) = 2
      rw [hdiff_sub, norm_smul, norm_smul, he₀_norm, mul_one, mul_one]
      norm_num
    simp only [sub_self, norm_zero, Real.zero_rpow hp.ne', add_zero]
    rw [hφ_sum, hφ_diff, norm_zero, Real.zero_rpow hp.ne', zero_add]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    exact mul_pos hC (Real.rpow_pos_of_pos zero_lt_two p)

end PointedLipschitzErratum

section MacconePatiSignErratum

/-- First standard basis vector `e₀` of `EuclideanSpace ℂ (Fin 2)`. -/
private noncomputable def basisVec0 : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single 0 1

/-- Second standard basis vector `e₁` of `EuclideanSpace ℂ (Fin 2)`. -/
private noncomputable def basisVec1 : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single 1 1

private theorem norm_basisVec0 : ‖basisVec0‖ = 1 := by
  simp [basisVec0]

private theorem norm_basisVec1 : ‖basisVec1‖ = 1 := by
  simp [basisVec1]

private theorem inner_basisVec1_basisVec0 : ⟪basisVec1, basisVec0⟫_ℂ = 0 := by
  simp [basisVec0, basisVec1, EuclideanSpace.inner_single_left]

private theorem inner_basisVec0_basisVec1 : ⟪basisVec0, basisVec1⟫_ℂ = 0 := by
  simp [basisVec0, basisVec1, EuclideanSpace.inner_single_left]

/-- Pauli matrix `σ_x = !![0, 1; 1, 0]`. -/
private def pauliXMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- Pauli matrix `σ_y = !![0, -i; i, 0]`. -/
private def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

/-- Pauli operator `σ_x` acting on `⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))`. -/
private noncomputable def pauliXOp :
    (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  pauliXMat.toEuclideanLin.comp (Submodule.subtype ⊤)

/-- Pauli operator `σ_y` acting on `⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))`. -/
private noncomputable def pauliYOp :
    (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  pauliYMat.toEuclideanLin.comp (Submodule.subtype ⊤)

private theorem pauliXMat_mulVec (x : EuclideanSpace ℂ (Fin 2)) :
    pauliXMat.toEuclideanLin x = x 1 • basisVec0 + x 0 • basisVec1 := by
  ext i
  fin_cases i <;>
    simp [pauliXMat, basisVec0, basisVec1, Matrix.toEuclideanLin, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]

private theorem pauliYMat_mulVec (x : EuclideanSpace ℂ (Fin 2)) :
    pauliYMat.toEuclideanLin x =
      (-Complex.I * x 1) • basisVec0 + (Complex.I * x 0) • basisVec1 := by
  ext i
  fin_cases i <;>
    simp [pauliYMat, basisVec0, basisVec1, Matrix.toEuclideanLin, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]

private theorem isSymmetricOn_pauliXOp : IsSymmetricOn pauliXOp := by
  intro x y
  simp only [pauliXOp, LinearMap.comp_apply, Submodule.coe_subtype, pauliXMat_mulVec]
  have hy : (y : EuclideanSpace ℂ (Fin 2)) =
      (y : EuclideanSpace ℂ (Fin 2)) 0 • basisVec0 +
        (y : EuclideanSpace ℂ (Fin 2)) 1 • basisVec1 := by
    ext i; fin_cases i <;> simp [basisVec0, basisVec1]
  have hx : (x : EuclideanSpace ℂ (Fin 2)) =
      (x : EuclideanSpace ℂ (Fin 2)) 0 • basisVec0 +
        (x : EuclideanSpace ℂ (Fin 2)) 1 • basisVec1 := by
    ext i; fin_cases i <;> simp [basisVec0, basisVec1]
  conv_lhs => rw [hy]
  conv_rhs => rw [hx]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_basisVec1_basisVec0, inner_basisVec0_basisVec1]
  have h00 : ⟪basisVec0, basisVec0⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_basisVec0]; simp
  have h11 : ⟪basisVec1, basisVec1⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_basisVec1]; simp
  rw [h00, h11]
  ring

private theorem isSymmetricOn_pauliYOp : IsSymmetricOn pauliYOp := by
  intro x y
  simp only [pauliYOp, LinearMap.comp_apply, Submodule.coe_subtype, pauliYMat_mulVec]
  have hy : (y : EuclideanSpace ℂ (Fin 2)) =
      (y : EuclideanSpace ℂ (Fin 2)) 0 • basisVec0 +
        (y : EuclideanSpace ℂ (Fin 2)) 1 • basisVec1 := by
    ext i; fin_cases i <;> simp [basisVec0, basisVec1]
  have hx : (x : EuclideanSpace ℂ (Fin 2)) =
      (x : EuclideanSpace ℂ (Fin 2)) 0 • basisVec0 +
        (x : EuclideanSpace ℂ (Fin 2)) 1 • basisVec1 := by
    ext i; fin_cases i <;> simp [basisVec0, basisVec1]
  conv_lhs => rw [hy]
  conv_rhs => rw [hx]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_basisVec1_basisVec0, inner_basisVec0_basisVec1, map_mul, map_neg, Complex.conj_I]
  have h00 : ⟪basisVec0, basisVec0⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_basisVec0]; simp
  have h11 : ⟪basisVec1, basisVec1⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_basisVec1]; simp
  rw [h00, h11]
  ring

/-- **Counterexample to the sign pairing in `MACCONE-PATI.tex`, Section 1, line 123**:
on `EuclideanSpace ℂ (Fin 2)` with orthonormal basis vectors `h = e₁`, `k = e₀` (`‖h‖ = 1`,
`‖k‖ = 1`, `⟪h, k⟫_ℂ = 0`) and bounded symmetric Pauli operators `A = σ_x` (`!![0, 1; 1, 0]`) and
`B = σ_y` (`!![0, -i; i, 0]`), we have `Δ_h(A)^2 + Δ_h(B)^2 = 2`, whereas the mismatched sign
combination gives `(-i ⟪[A, B] h, h⟫_ℂ).re + ‖⟪(A + i B) h, k⟫_ℂ‖^2 = 2 + 4 = 6 > 2`. -/
theorem maccone_pati_second_sign_counterexample :
    ∃ (D_A D_B : Submodule ℂ (EuclideanSpace ℂ (Fin 2)))
      (A : D_A →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (B : D_B →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (h k : EuclideanSpace ℂ (Fin 2))
      (ha : h ∈ D_A) (hb : h ∈ D_B)
      (hab : A ⟨h, ha⟩ ∈ D_B) (hba : B ⟨h, hb⟩ ∈ D_A),
      IsSymmetricOn A ∧ IsSymmetricOn B ∧
      ‖h‖ = 1 ∧ ‖k‖ = 1 ∧ ⟪h, k⟫_ℂ = 0 ∧
      operatorUncertainty A ⟨h, ha⟩ ^ 2 + operatorUncertainty B ⟨h, hb⟩ ^ 2 = 2 ∧
      (-Complex.I * ⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ).re +
        ‖⟪A ⟨h, ha⟩ + Complex.I • B ⟨h, hb⟩, k⟫_ℂ‖ ^ 2 = 6 ∧
      operatorUncertainty A ⟨h, ha⟩ ^ 2 + operatorUncertainty B ⟨h, hb⟩ ^ 2 <
        (-Complex.I * ⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ).re +
          ‖⟪A ⟨h, ha⟩ + Complex.I • B ⟨h, hb⟩, k⟫_ℂ‖ ^ 2 := by
  have hAe1 : pauliXOp ⟨basisVec1, Submodule.mem_top⟩ = basisVec0 := by
    simp [pauliXOp, pauliXMat_mulVec, basisVec0, basisVec1]
  have hBe1 : pauliYOp ⟨basisVec1, Submodule.mem_top⟩ = (-Complex.I) • basisVec0 := by
    simp [pauliYOp, pauliYMat_mulVec, basisVec0, basisVec1]
  have hvar :
      operatorUncertainty pauliXOp ⟨basisVec1, Submodule.mem_top⟩ ^ 2 +
        operatorUncertainty pauliYOp ⟨basisVec1, Submodule.mem_top⟩ ^ 2 = 2 := by
    have hA_exp : ⟪pauliXOp ⟨basisVec1, Submodule.mem_top⟩, basisVec1⟫_ℂ = 0 := by
      rw [hAe1, inner_basisVec0_basisVec1]
    have hB_exp : ⟪pauliYOp ⟨basisVec1, Submodule.mem_top⟩, basisVec1⟫_ℂ = 0 := by
      rw [hBe1, inner_smul_left, inner_basisVec0_basisVec1, mul_zero]
    rw [operatorUncertainty_def, operatorUncertainty_def, hA_exp, hB_exp, hAe1, hBe1]
    simp only [zero_smul, sub_zero, norm_basisVec0, one_pow, norm_smul, norm_neg,
      Complex.norm_I, one_mul]
    norm_num
  have hrhs :
      (-Complex.I * ⟪commutatorAt pauliXOp pauliYOp basisVec1
          Submodule.mem_top Submodule.mem_top Submodule.mem_top Submodule.mem_top,
        basisVec1⟫_ℂ).re +
        ‖⟪pauliXOp ⟨basisVec1, Submodule.mem_top⟩ +
            Complex.I • pauliYOp ⟨basisVec1, Submodule.mem_top⟩,
          basisVec0⟫_ℂ‖ ^ 2 = 6 := by
    have hABe1 : pauliXOp ⟨pauliYOp ⟨basisVec1, Submodule.mem_top⟩, Submodule.mem_top⟩ =
        (-Complex.I) • basisVec1 := by
      rw [pauliXOp, LinearMap.comp_apply, Submodule.coe_subtype, hBe1, pauliXMat_mulVec]
      simp [basisVec0, basisVec1]
    have hBAe1 : pauliYOp ⟨pauliXOp ⟨basisVec1, Submodule.mem_top⟩, Submodule.mem_top⟩ =
        Complex.I • basisVec1 := by
      rw [pauliYOp, LinearMap.comp_apply, Submodule.coe_subtype, hAe1, pauliYMat_mulVec]
      simp [basisVec0, basisVec1]
    have hcomm :
        commutatorAt pauliXOp pauliYOp basisVec1
          Submodule.mem_top Submodule.mem_top Submodule.mem_top Submodule.mem_top =
        (-2 * Complex.I) • basisVec1 := by
      rw [commutatorAt_def, hABe1, hBAe1, ← sub_smul]
      congr 1
      ring
    have h11 : ⟪basisVec1, basisVec1⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, norm_basisVec1]; simp
    have h00 : ⟪basisVec0, basisVec0⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, norm_basisVec0]; simp
    have hcomm_inner :
        ⟪commutatorAt pauliXOp pauliYOp basisVec1
          Submodule.mem_top Submodule.mem_top Submodule.mem_top Submodule.mem_top, basisVec1⟫_ℂ =
        2 * Complex.I := by
      rw [hcomm, inner_smul_left, h11]
      simp [Complex.conj_I, map_ofNat]
    have hcomb :
        pauliXOp ⟨basisVec1, Submodule.mem_top⟩ +
          Complex.I • pauliYOp ⟨basisVec1, Submodule.mem_top⟩ =
        (2 : ℂ) • basisVec0 := by
      rw [hAe1, hBe1, smul_smul]
      have hII : Complex.I * -Complex.I = 1 := by
        calc Complex.I * -Complex.I = -(Complex.I * Complex.I) := by ring
          _ = 1 := by simp
      rw [hII, one_smul]
      conv_lhs => rw [← one_smul ℂ basisVec0, ← add_smul]
      norm_num
    have hcomb_inner :
        ⟪pauliXOp ⟨basisVec1, Submodule.mem_top⟩ +
          Complex.I • pauliYOp ⟨basisVec1, Submodule.mem_top⟩, basisVec0⟫_ℂ = 2 := by
      rw [hcomb, inner_smul_left, h00]
      simp [map_ofNat]
    rw [hcomm_inner, hcomb_inner]
    have hre : (-Complex.I * (2 * Complex.I)).re = 2 := by
      have heq : -Complex.I * (2 * Complex.I) = 2 := by
        calc -Complex.I * (2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
          _ = 2 := by simp
      rw [heq]
      simp
    rw [hre]
    norm_num
  exact ⟨⊤, ⊤, pauliXOp, pauliYOp, basisVec1, basisVec0,
    Submodule.mem_top, Submodule.mem_top, Submodule.mem_top, Submodule.mem_top,
    isSymmetricOn_pauliXOp, isSymmetricOn_pauliYOp,
    norm_basisVec1, norm_basisVec0, inner_basisVec1_basisVec0,
    hvar, hrhs, by linarith⟩

end MacconePatiSignErratum

end Papers.arxiv_2402_08591
