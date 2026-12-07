module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yuan Gao, Sebastian U.
   Stich, "Towards Faster Decentralized Stochastic Optimization with Communication Compression",
   arXiv:2405.20114 (v2), https://arxiv.org/abs/2405.20114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2405_20114.MotefLyapunov

/-!
# `MoTEF` Convergence under the Polyak–Łojasiewicz Condition

Formalization in Lean with standard Lean axioms of the Polyak–Łojasiewicz analysis of `MoTEF`
from `arXiv:2405.20114v2`: explicit rational stepsize and Lyapunov constants, sharpened
`(1 - γ ρ)^2` consensus and gradient-tracking contraction bounds, the verbatim one-step PŁ
Lyapunov contraction, multi-step geometric unrolling, general initialization convergence
(Remark 3), and mini-batch initialization convergence (Theorem 2).

## Main declarations

* `Papers.arxiv_2405_20114.motefPLConstCLmb`–`Papers.arxiv_2405_20114.motefPLConstB6`,
  `Papers.arxiv_2405_20114.motefPLStdLyapunov`: verbatim PŁ stepsize and Lyapunov constants
  and instantiated PŁ Lyapunov potential.
* `Papers.arxiv_2405_20114.IsMixingMatrix.frobenius_norm_mul_sub_replicateCol_avgCol_sq_le_sq`,
  `Papers.arxiv_2405_20114.descent_Omega3_sharp`,
  `Papers.arxiv_2405_20114.descent_Omega4_orthogonal_sharp`: sharpened `(1 - γ ρ)^2` spectral
  consensus and orthogonal tracking contraction bounds.
* `Papers.arxiv_2405_20114.two_mul_F_err_le_expectedGradSq`,
  `Papers.arxiv_2405_20114.descent_motefPLStdLyapunov`: integrated PŁ dominance and verbatim
  one-step PŁ Lyapunov contraction.
* `Papers.arxiv_2405_20114.motefPLRateB`–`Papers.arxiv_2405_20114.motefPLOptTau`,
  `Papers.arxiv_2405_20114.motefPLStdLyapunov_iter_le`: PŁ rate parameters, tuned stepsize
  multiplier, and `T`-step unrolled contraction bound.
* `Papers.arxiv_2405_20114.motefPLInitDelta0`,
  `Papers.arxiv_2405_20114.motefPLStdLyapunov_batchInitState_le`,
  `Papers.arxiv_2405_20114.motef_pl_convergence_general`,
  `Papers.arxiv_2405_20114.motef_pl_convergence_batchInit`: initial mini-batch Lyapunov bound,
  Remark 3, and repaired Theorem 2.

## Source correspondence

* Section 3.2:
  * Theorem 2 (`\label{thm:beerm-pl}`, lines 372–383): `motef_pl_convergence_batchInit`.
  * Remark 3 (lines 384–386): `motef_pl_convergence_general`.
* Appendix B.2 (lines 1258–1353):
  * Constants (lines 1297–1306): `motefPLConstCLmb`–`motefPLConstB6`, `motefPLStdLyapunov`.
  * One-step contraction (`\label{eq:bonofjwnef}`, lines 1309–1314):
    `descent_motefPLStdLyapunov`.
  * Multi-step unrolling and complexity (lines 1316–1350): `motefPLRateB`–`motefPLOptTau`,
    `motefPLStdLyapunov_iter_le`.

## Formalization Notes

* In Appendix B.2 (lines 1283–1306), the relaxed linear system replaces `(1 - γ ρ)^2` by
  `1 - γ ρ`, under which the printed constants violate the sixth inequality; retaining the exact
  `(1 - γ ρ)^2` contraction of `1 + γ (W - I)` makes `\label{eq:bonofjwnef}` hold verbatim for
  the printed constants (`descent_motefPLStdLyapunov`).
* In Theorem 2 (line 374), the initial batch condition is printed with an inverted fraction
  `B_init ≥ ⌈L F^0 / σ^2⌉` and without the initial tracking heterogeneity term; repaired in
  `motefPLInitDelta0`, `motefPLStdLyapunov_batchInitState_le`, and
  `motef_pl_convergence_batchInit` (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2405_20114

/-! ### 1. Verbatim PŁ constants and standard PŁ Lyapunov functional -/

section PLConstants

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Momentum stepsize constant `c_λ = 1 / 200000` for the PŁ regime. -/
def motefPLConstCLmb : ℝ := 1 / 200000
/-- Defining formula for `motefPLConstCLmb`. -/
theorem motefPLConstCLmb_def : motefPLConstCLmb = 1 / 200000 := by rfl
/-- Consensus stepsize constant `c_γ = 1 / 200000` for the PŁ regime. -/
def motefPLConstCGam : ℝ := 1 / 200000
/-- Defining formula for `motefPLConstCGam`. -/
theorem motefPLConstCGam_def : motefPLConstCGam = 1 / 200000 := by rfl
/-- Primal stepsize constant `c_η = 1 / 100000000` for the PŁ regime. -/
def motefPLConstCEta : ℝ := 1 / 100000000
/-- Defining formula for `motefPLConstCEta`. -/
theorem motefPLConstCEta_def : motefPLConstCEta = 1 / 100000000 := by rfl
/-- PŁ Lyapunov weight constant `b_1 = 1 / 250`. -/
def motefPLConstB1 : ℝ := 1 / 250
/-- Defining formula for `motefPLConstB1`. -/
theorem motefPLConstB1_def : motefPLConstB1 = 1 / 250 := by rfl
/-- PŁ Lyapunov weight constant `b_2 = 13 / 200000`. -/
def motefPLConstB2 : ℝ := 13 / 200000
/-- Defining formula for `motefPLConstB2`. -/
theorem motefPLConstB2_def : motefPLConstB2 = 13 / 200000 := by rfl
/-- PŁ Lyapunov weight constant `b_3 = 1 / 20`. -/
def motefPLConstB3 : ℝ := 1 / 20
/-- Defining formula for `motefPLConstB3`. -/
theorem motefPLConstB3_def : motefPLConstB3 = 1 / 20 := by rfl
/-- PŁ Lyapunov weight constant `b_4 = 1 / 400000`. -/
def motefPLConstB4 : ℝ := 1 / 400000
/-- Defining formula for `motefPLConstB4`. -/
theorem motefPLConstB4_def : motefPLConstB4 = 1 / 400000 := by rfl
/-- PŁ Lyapunov weight constant `b_5 = 2`. -/
def motefPLConstB5 : ℝ := 2
/-- Defining formula for `motefPLConstB5`. -/
theorem motefPLConstB5_def : motefPLConstB5 = 2 := by rfl
/-- PŁ Lyapunov weight constant `b_6 = 1 / 200000`. -/
def motefPLConstB6 : ℝ := 1 / 200000
/-- Defining formula for `motefPLConstB6`. -/
theorem motefPLConstB6_def : motefPLConstB6 = 1 / 200000 := by rfl

/-- Standard PŁ `MoTEF` Lyapunov functional instantiated with `motefPLConstB1`–`motefPLConstB6`. -/
def motefPLStdLyapunov (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L fStar ρ τ : ℝ) (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) : ℝ :=
  motefLyapunov f gradF L fStar ρ τ
    motefPLConstB1 motefPLConstB2 motefPLConstB3 motefPLConstB4 motefPLConstB5 motefPLConstB6 μ S t

/-- Defining formula for `motefPLStdLyapunov`. -/
theorem motefPLStdLyapunov_def (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L fStar ρ τ : ℝ) (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    motefPLStdLyapunov f gradF L fStar ρ τ μ S t =
      motefLyapunov f gradF L fStar ρ τ
        motefPLConstB1 motefPLConstB2 motefPLConstB3 motefPLConstB4 motefPLConstB5 motefPLConstB6
        μ S t := by rfl

/-- `F_err` is bounded above by `motefPLStdLyapunov` when `0 ≤ L, ρ, τ`. -/
theorem F_err_le_motefPLStdLyapunov (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {L fStar ρ τ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    F_err f fStar μ S t ≤ motefPLStdLyapunov f gradF L fStar ρ τ μ S t :=
  F_err_le_motefLyapunov f gradF hL hρ hτ (by norm_num [motefPLConstB1])
    (by norm_num [motefPLConstB2]) (by norm_num [motefPLConstB3]) (by norm_num [motefPLConstB4])
    (by norm_num [motefPLConstB5]) (by norm_num [motefPLConstB6]) μ S t

/-- Nonnegativity of `motefPLStdLyapunov` when `fStar` lower-bounds `globalObj f`. -/
theorem motefPLStdLyapunov_nonneg {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {L fStar ρ τ : ℝ} (hfStar : ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ globalObj f x)
    (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    0 ≤ motefPLStdLyapunov f gradF L fStar ρ τ μ S t :=
  (F_err_nonneg hfStar μ S t).trans (F_err_le_motefPLStdLyapunov f gradF hL hρ hτ μ S t)

end PLConstants

/-! ### 2. Sharpened `(1 - γ * ρ) ^ 2` consensus and tracking contraction -/

section SharpenedConsensus

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma euclidean_norm_sq_eq {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ‖v‖ ^ 2 = ∑ i : Fin m, (v i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]

private def rowVec (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin d) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ X j i)

private lemma frobenius_norm_sq_eq_sum_rowVec (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖X‖ ^ 2 = ∑ j : Fin d, ‖rowVec X j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [euclidean_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [rowVec, sq]

private lemma rowVec_mul_of_isSymm (X : Matrix (Fin d) (Fin n) ℝ)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (j : Fin d) :
    rowVec (X * W) j = WithLp.toLp 2 (W *ᵥ (rowVec X j).ofLp) := by
  ext i
  simp only [rowVec, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsymm : W k i = W i k := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hW i) k
  rw [hsymm, mul_comm]

/-- Sharp squared spectral consensus contraction
`‖X * W - replicateCol (avgCol X)‖ ^ 2 ≤ (1 - ρ) ^ 2 * ‖X - replicateCol (avgCol X)‖ ^ 2`. -/
theorem IsMixingMatrix.frobenius_norm_mul_sub_replicateCol_avgCol_sq_le_sq [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (hW : IsMixingMatrix W ρ)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖X * W - replicateCol (avgCol X)‖ ^ 2 ≤
      (1 - ρ) ^ 2 * ‖X - replicateCol (avgCol X)‖ ^ 2 := by
  set Y := X - replicateCol (avgCol X)
  have hYW : X * W - replicateCol (avgCol X) = Y * W := by
    simp [Y, Matrix.sub_mul, hW.replicateCol_mul]
  rw [hYW, frobenius_norm_sq_eq_sum_rowVec, frobenius_norm_sq_eq_sum_rowVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [rowVec_mul_of_isSymm Y hW.isSymm j]
  have hsum0 : ∑ i : Fin n, rowVec Y j i = 0 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j)
      (sumCols_sub_replicateCol_avgCol X)
    rwa [sumCols_apply] at h0
  exact (pow_le_pow_left₀ (norm_nonneg _) (hW.norm_mulVec_le hsum0) 2).trans_eq (by ring)

/-- Sharp squared damped gossip consensus contraction
`‖X * (1 + γ • (W - 1)) - replicateCol (avgCol X)‖ ^ 2 ≤ (1 - γ * ρ) ^ 2 * ‖X - x̄ 1ᵀ‖ ^ 2`. -/
theorem IsMixingMatrix.frobenius_norm_mul_affComb_sub_replicateCol_avgCol_sq_le_sq [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} {ρ γ : ℝ} (hW : IsMixingMatrix W ρ)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖X * (1 + γ • (W - 1)) - replicateCol (avgCol X)‖ ^ 2 ≤
      (1 - γ * ρ) ^ 2 * ‖X - replicateCol (avgCol X)‖ ^ 2 :=
  (hW.affComb hγ₀ hγ₁).frobenius_norm_mul_sub_replicateCol_avgCol_sq_le_sq X

private lemma frobenius_norm_add3_sq_le (a u v : Matrix (Fin d) (Fin n) ℝ)
    {t₀ t₁ t₂ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hsum : t₀ + t₁ + t₂ = 1) :
    ‖a + u + v‖ ^ 2 ≤ t₀⁻¹ * ‖a‖ ^ 2 + t₁⁻¹ * ‖u‖ ^ 2 + t₂⁻¹ * ‖v‖ ^ 2 := by
  have htri : ‖a + u + v‖ ≤ ‖a‖ + ‖u‖ + ‖v‖ :=
    (norm_add_le (a + u) v).trans (add_le_add (norm_add_le a u) le_rfl)
  have hsq : ‖a + u + v‖ ^ 2 ≤ (‖a‖ + ‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hrem : 0 ≤ t₀ * t₁ * (t₀⁻¹ * ‖a‖ - t₁⁻¹ * ‖u‖) ^ 2 +
      t₀ * t₂ * (t₀⁻¹ * ‖a‖ - t₂⁻¹ * ‖v‖) ^ 2 +
      t₁ * t₂ * (t₁⁻¹ * ‖u‖ - t₂⁻¹ * ‖v‖) ^ 2 := by positivity
  have hid : t₀⁻¹ * ‖a‖ ^ 2 + t₁⁻¹ * ‖u‖ ^ 2 + t₂⁻¹ * ‖v‖ ^ 2 - (‖a‖ + ‖u‖ + ‖v‖) ^ 2 =
      t₀ * t₁ * (t₀⁻¹ * ‖a‖ - t₁⁻¹ * ‖u‖) ^ 2 +
        t₀ * t₂ * (t₀⁻¹ * ‖a‖ - t₂⁻¹ * ‖v‖) ^ 2 +
        t₁ * t₂ * (t₁⁻¹ * ‖u‖ - t₂⁻¹ * ‖v‖) ^ 2 := by
    calc t₀⁻¹ * ‖a‖ ^ 2 + t₁⁻¹ * ‖u‖ ^ 2 + t₂⁻¹ * ‖v‖ ^ 2 - (‖a‖ + ‖u‖ + ‖v‖) ^ 2
        = (t₀⁻¹ * ‖a‖ ^ 2 + t₁⁻¹ * ‖u‖ ^ 2 + t₂⁻¹ * ‖v‖ ^ 2) * (t₀ + t₁ + t₂) -
            (‖a‖ + ‖u‖ + ‖v‖) ^ 2 := by rw [hsum, mul_one]
      _ = _ := by field_simp [ht₀.ne', ht₁.ne', ht₂.ne']; ring
  linarith

private lemma integral_mixing_sharp_perturbation_sq_le [NeZero n] {μ : Measure Ω}
    {W : Matrix (Fin n) (Fin n) ℝ} {ρ γ c₀ t₀ t₁ t₂ : ℝ} (hW : IsMixingMatrix W ρ)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hsum : t₀ + t₁ + t₂ = 1)
    (hc₀ : t₀⁻¹ * (1 - γ * ρ) ^ 2 ≤ c₀) {A B D : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hA : MatrixMemLp A μ) (hB : MatrixMemLp B μ) (hD : MatrixMemLp D μ) :
    (∫ ω, ‖(A ω * (1 + γ • (W - 1)) - replicateCol (avgCol (A ω))) +
        γ • ((B ω - A ω) * (W - 1)) + D ω‖ ^ 2 ∂μ) ≤
      c₀ * (∫ ω, ‖A ω - replicateCol (avgCol (A ω))‖ ^ 2 ∂μ) +
        (t₁⁻¹ * 4 * γ ^ 2) * (∫ ω, ‖B ω - A ω‖ ^ 2 ∂μ) + t₂⁻¹ * ∫ ω, ‖D ω‖ ^ 2 ∂μ := by
  have hpt (ω : Ω) :
      ‖(A ω * (1 + γ • (W - 1)) - replicateCol (avgCol (A ω))) +
          γ • ((B ω - A ω) * (W - 1)) + D ω‖ ^ 2 ≤
        (c₀ * ‖A ω - replicateCol (avgCol (A ω))‖ ^ 2 +
          (t₁⁻¹ * 4 * γ ^ 2) * ‖B ω - A ω‖ ^ 2) + t₂⁻¹ * ‖D ω‖ ^ 2 := by
    have hadd := frobenius_norm_add3_sq_le
      (A ω * (1 + γ • (W - 1)) - replicateCol (avgCol (A ω)))
      (γ • ((B ω - A ω) * (W - 1))) (D ω) ht₀ ht₁ ht₂ hsum
    have hcontr := hW.frobenius_norm_mul_affComb_sub_replicateCol_avgCol_sq_le_sq hγ₀ hγ₁ (A ω)
    have h0_le : t₀⁻¹ * ‖A ω * (1 + γ • (W - 1)) - replicateCol (avgCol (A ω))‖ ^ 2 ≤
        c₀ * ‖A ω - replicateCol (avgCol (A ω))‖ ^ 2 :=
      ((mul_le_mul_of_nonneg_left hcontr (inv_nonneg.2 ht₀.le)).trans_eq
        (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_right hc₀ (sq_nonneg _))
    have hspec := hW.frobenius_norm_mul_sub_one_sq_le (B ω - A ω)
    have h1_le : t₁⁻¹ * ‖γ • ((B ω - A ω) * (W - 1))‖ ^ 2 ≤
        (t₁⁻¹ * 4 * γ ^ 2) * ‖B ω - A ω‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hspec (sq_nonneg γ)) (inv_nonneg.2 ht₁.le)
      have heq : t₁⁻¹ * (γ ^ 2 * (4 * ‖B ω - A ω‖ ^ 2)) =
          (t₁⁻¹ * 4 * γ ^ 2) * ‖B ω - A ω‖ ^ 2 := by ring
      linarith
    linarith
  have hLHS : MatrixMemLp (fun ω ↦
      (A ω * (1 + γ • (W - 1)) - replicateCol (avgCol (A ω))) +
        γ • ((B ω - A ω) * (W - 1)) + D ω) μ :=
    (((hA.mul_const _).sub (MatrixMemLp.replicateCol hA.avgCol)).add
      (((hB.sub hA).mul_const _).smul γ)).add hD
  have hi_A : Integrable (fun ω ↦ c₀ * ‖A ω - replicateCol (avgCol (A ω))‖ ^ 2) μ :=
    (hA.sub (MatrixMemLp.replicateCol hA.avgCol)).integrable_frobenius_norm_sq.const_mul _
  have hi_B : Integrable (fun ω ↦ (t₁⁻¹ * 4 * γ ^ 2) * ‖B ω - A ω‖ ^ 2) μ :=
    (hB.sub hA).integrable_frobenius_norm_sq.const_mul _
  have hi_D : Integrable (fun ω ↦ t₂⁻¹ * ‖D ω‖ ^ 2) μ :=
    hD.integrable_frobenius_norm_sq.const_mul _
  have hi_AB : Integrable (fun ω ↦
      c₀ * ‖A ω - replicateCol (avgCol (A ω))‖ ^ 2 +
        (t₁⁻¹ * 4 * γ ^ 2) * ‖B ω - A ω‖ ^ 2) μ := hi_A.add hi_B
  have hi_rhs : Integrable (fun ω ↦
      (c₀ * ‖A ω - replicateCol (avgCol (A ω))‖ ^ 2 +
        (t₁⁻¹ * 4 * γ ^ 2) * ‖B ω - A ω‖ ^ 2) + t₂⁻¹ * ‖D ω‖ ^ 2) μ := hi_AB.add hi_D
  have hint := integral_mono hLHS.integrable_frobenius_norm_sq hi_rhs hpt
  rwa [integral_add hi_AB hi_D, integral_add hi_A hi_B,
    integral_const_mul, integral_const_mul, integral_const_mul] at hint

/-- Sharpened primal consensus contraction retaining `(1 - γ * ρ) ^ 2` when `γ * ρ ≤ 1 / 100`. -/
theorem descent_Omega3_sharp [NeZero n] {μ : Measure Ω}
    {W : Matrix (Fin n) (Fin n) ℝ} {ρ γ η : ℝ} (hW : IsMixingMatrix W ρ)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hγρ : γ * ρ ≤ 1 / 100)
    {S : ℕ → Ω → MotefState d n} (t : ℕ)
    (hS_t : StateMemLp (S t) μ) (hX : ∀ ω, (S (t + 1) ω).X = nextX γ η W (S t ω)) :
    Omega3_err μ S (t + 1) ≤
      (1 - (1 / 16) * γ * ρ) * Omega3_err μ S t +
        (32 * γ / ρ) * Omega1_err μ S t + (4 * η ^ 2 / (7 * γ * ρ)) * Omega4_err μ S t := by
  have hρ₀ := hW.rho_pos; have hr₀ : 0 < γ * ρ := mul_pos hγ₀ hρ₀
  let t₀ : ℝ := 1 - (15 / 8) * (γ * ρ)
  let t₁ : ℝ := (1 / 8) * (γ * ρ)
  let t₂ : ℝ := (7 / 4) * (γ * ρ)
  have ht₀ : 0 < t₀ := by dsimp [t₀]; linarith
  have ht₁ : 0 < t₁ := by dsimp [t₁]; positivity
  have ht₂ : 0 < t₂ := by dsimp [t₂]; positivity
  have hsum : t₀ + t₁ + t₂ = 1 := by dsimp [t₀, t₁, t₂]; ring
  have hc₀ : t₀⁻¹ * (1 - γ * ρ) ^ 2 ≤ 1 - (1 / 16) * γ * ρ := by
    rw [inv_mul_eq_div, div_le_iff₀ ht₀]; dsimp [t₀]
    nlinarith [mul_nonneg hr₀.le (show 0 ≤ 8 - 113 * (γ * ρ) by linarith)]
  let D : Ω → Matrix (Fin d) (Fin n) ℝ := fun ω ↦
    (-η) • ((S t ω).V - replicateCol (avgCol (S t ω).V))
  have hD : MatrixMemLp D μ := (hS_t.V.sub (MatrixMemLp.replicateCol hS_t.V.avgCol)).smul (-η)
  have hsplit (ω : Ω) :
      (S (t + 1) ω).X - replicateCol (avgCol (S (t + 1) ω).X) =
        ((S t ω).X * (1 + γ • (W - 1)) - replicateCol (avgCol (S t ω).X)) +
          γ • (((S t ω).H - (S t ω).X) * (W - 1)) + D ω := by
    simp only [D]
    rw [hX ω, avgCol_nextX hW, nextX_def, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      Matrix.sub_mul, smul_sub, replicateCol_sub, replicateCol_smul, smul_sub]
    simp_rw [neg_smul]; abel
  have hint := integral_mixing_sharp_perturbation_sq_le hW hγ₀ hγ₁ ht₀ ht₁ ht₂ hsum hc₀
    hS_t.X hS_t.H hD
  have hD_int : (∫ ω, ‖D ω‖ ^ 2 ∂μ) = η ^ 2 * Omega4_err μ S t := by
    have hpt (ω : Ω) : ‖D ω‖ ^ 2 = η ^ 2 * ‖(S t ω).V - replicateCol (avgCol (S t ω).V)‖ ^ 2 := by
      simp only [D, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
    simp_rw [hpt]; rw [integral_const_mul, ← Omega4_err_def]
  have hc1 : t₁⁻¹ * 4 * γ ^ 2 = 32 * γ / ρ := by
    dsimp [t₁]; field_simp [hγ₀.ne', hρ₀.ne']; ring
  have hc2 : t₂⁻¹ * (η ^ 2 * Omega4_err μ S t) =
      (4 * η ^ 2 / (7 * γ * ρ)) * Omega4_err μ S t := by
    dsimp [t₂]; field_simp [hγ₀.ne', hρ₀.ne']
  rw [Omega3_err_def]; simp_rw [hsplit]
  rw [← Omega3_err_def, ← Omega1_err_def, hD_int, hc1, hc2] at hint
  exact hint

/-- Sharpened orthogonal gradient-tracking consensus contraction retaining `(1 - γ * ρ) ^ 2` when
`γ * ρ ≤ 1 / 100`. -/
theorem descent_Omega4_orthogonal_sharp [NeZero n] {μ : Measure Ω}
    {W : Matrix (Fin n) (Fin n) ℝ} {ρ γ : ℝ} (hW : IsMixingMatrix W ρ)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hγρ : γ * ρ ≤ 1 / 100) {s₀ : Ω → MotefState d n}
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {S : ℕ → Ω → MotefState d n} (t : ℕ)
    (hS_t : StateMemLp (S t) μ) (hS_succ : StateMemLp (S (t + 1)) μ)
    (hV : ∀ ω, (S (t + 1) ω).V =
      (S t ω).V + γ • ((S t ω).G * (W - 1)) + (S (t + 1) ω).M - (S t ω).M)
    (Δ_det Δ_noise : Ω → Matrix (Fin d) (Fin n) ℝ)
    (hsplit : ∀ ω, (S (t + 1) ω).M - (S t ω).M = Δ_det ω + Δ_noise ω)
    (hdet : MatrixMemLp Δ_det μ) (hnoise : MatrixMemLp Δ_noise μ)
    (hdS : DependsOnHistory s₀ Ch Cg g t (S t))
    (hddet : DependsOnHistory s₀ Ch Cg g t Δ_det)
    (hortho : ∀ W_var, MatrixMemLp W_var μ → DependsOnHistory s₀ Ch Cg g t W_var →
      (∫ ω, ⟪W_var ω, Δ_noise ω⟫_ℝ ∂μ) = 0) :
    Omega4_err μ S (t + 1) ≤
      (1 - (23 / 16) * γ * ρ) * Omega4_err μ S t + (32 * γ / ρ) * Omega2_err μ S t +
        (8 / (3 * γ * ρ)) * (∫ ω, ‖Δ_det ω‖ ^ 2 ∂μ) + ∫ ω, ‖Δ_noise ω‖ ^ 2 ∂μ := by
  have hρ₀ := hW.rho_pos; have hr₀ : 0 < γ * ρ := mul_pos hγ₀ hρ₀
  let t₀ : ℝ := 1 - (1 / 2) * (γ * ρ)
  let t₁ : ℝ := (1 / 8) * (γ * ρ)
  let t₂ : ℝ := (3 / 8) * (γ * ρ)
  have ht₀ : 0 < t₀ := by dsimp [t₀]; linarith
  have ht₁ : 0 < t₁ := by dsimp [t₁]; positivity
  have ht₂ : 0 < t₂ := by dsimp [t₂]; positivity
  have hsum : t₀ + t₁ + t₂ = 1 := by dsimp [t₀, t₁, t₂]; ring
  have hc₀ : t₀⁻¹ * (1 - γ * ρ) ^ 2 ≤ 1 - (23 / 16) * γ * ρ := by
    rw [inv_mul_eq_div, div_le_iff₀ ht₀]; dsimp [t₀]
    nlinarith [mul_nonneg hr₀.le (show 0 ≤ 2 - 9 * (γ * ρ) by linarith)]
  let A : Ω → Matrix (Fin d) (Fin n) ℝ := fun ω ↦
    ((S t ω).V * (1 + γ • (W - 1)) - replicateCol (avgCol (S t ω).V)) +
      γ • (((S t ω).G - (S t ω).V) * (W - 1)) + Δ_det ω
  have hA : MatrixMemLp A μ :=
    (((hS_t.V.mul_const _).sub (MatrixMemLp.replicateCol hS_t.V.avgCol)).add
      (((hS_t.G.sub hS_t.V).mul_const _).smul γ)).add hdet
  have hdA : DependsOnHistory s₀ Ch Cg g t A :=
    hdS.comp₂ hddet fun s D ↦
      (s.V * (1 + γ • (W - 1)) - replicateCol (avgCol s.V)) + γ • ((s.G - s.V) * (W - 1)) + D
  have hV_eq (ω : Ω) : (S (t + 1) ω).V - replicateCol (avgCol (S t ω).V) = A ω + Δ_noise ω := by
    simp only [A]
    rw [hV ω, add_sub_assoc, hsplit ω, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      Matrix.sub_mul, smul_sub]
    abel
  have hi_succ :
      Integrable (fun ω ↦ ‖(S (t + 1) ω).V - replicateCol (avgCol (S (t + 1) ω).V)‖ ^ 2) μ :=
    (hS_succ.V.sub (MatrixMemLp.replicateCol hS_succ.V.avgCol)).integrable_frobenius_norm_sq
  have hi_vprev :
      Integrable (fun ω ↦ ‖(S (t + 1) ω).V - replicateCol (avgCol (S t ω).V)‖ ^ 2) μ :=
    (hS_succ.V.sub (MatrixMemLp.replicateCol hS_t.V.avgCol)).integrable_frobenius_norm_sq
  have hle_min : Omega4_err μ S (t + 1) ≤
      ∫ ω, ‖(S (t + 1) ω).V - replicateCol (avgCol (S t ω).V)‖ ^ 2 ∂μ := by
    rw [Omega4_err_def]
    exact integral_mono hi_succ hi_vprev
      fun ω ↦ frobenius_norm_sub_replicateCol_avgCol_le (S (t + 1) ω).V (avgCol (S t ω).V)
  have hpyth : (∫ ω, ‖(S (t + 1) ω).V - replicateCol (avgCol (S t ω).V)‖ ^ 2 ∂μ) =
      (∫ ω, ‖A ω‖ ^ 2 ∂μ) + ∫ ω, ‖Δ_noise ω‖ ^ 2 ∂μ := by
    simp_rw [hV_eq]; exact integral_frobenius_norm_add_sq_eq hA hnoise (hortho A hA hdA)
  have hint := integral_mixing_sharp_perturbation_sq_le hW hγ₀ hγ₁ ht₀ ht₁ ht₂ hsum hc₀
    hS_t.V hS_t.G hdet
  have hc1 : t₁⁻¹ * 4 * γ ^ 2 = 32 * γ / ρ := by
    dsimp [t₁]; field_simp [hγ₀.ne', hρ₀.ne']; ring
  have hc2 : t₂⁻¹ = 8 / (3 * γ * ρ) := by dsimp [t₂]; field_simp [hγ₀.ne', hρ₀.ne']
  rw [← Omega4_err_def, ← Omega2_err_def, hc1, hc2] at hint
  change (∫ ω, ‖A ω‖ ^ 2 ∂μ) ≤ _ at hint
  linarith

end SharpenedConsensus

/-! ### 3. Polyak–Łojasiewicz dominance and verbatim one-step contraction -/

section PLContraction

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Integrating the `μ`-Polyak–Łojasiewicz inequality yields `2 * μ * F^t ≤ 𝔼[‖∇f(x̄^t)‖^2]`. -/
theorem two_mul_F_err_le_expectedGradSq [NeZero n] {μ_prob : Measure Ω}
    [IsProbabilityMeasure μ_prob] {L μ fStar : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hL : IsLocalSmooth L f gradF)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (globalObj f) (globalGrad gradF))
    {S : ℕ → Ω → MotefState d n} (t : ℕ) (hS_t : StateMemLp (S t) μ_prob) :
    2 * μ * F_err f fStar μ_prob S t ≤ expectedGradSq gradF μ_prob S t := by
  have hi_F : Integrable (fun ω ↦ 2 * μ * (globalObj f (avgCol (S t ω).X) - fStar)) μ_prob :=
    (hL.integrable_globalObj_sub fStar hS_t.X.avgCol).const_mul (2 * μ)
  have hg_mem := hL.memLp_globalGrad hS_t.X.avgCol
  have hi_G : Integrable (fun ω ↦ ‖globalGrad gradF (avgCol (S t ω).X)‖ ^ 2) μ_prob :=
    (memLp_two_iff_integrable_sq_norm hg_mem.aestronglyMeasurable).1 hg_mem
  have hint := integral_mono hi_F hi_G fun ω ↦ hPL.two_mul_sub_le_norm_sq (avgCol (S t ω).X)
  rwa [integral_const_mul, ← F_err_def, ← expectedGradSq_def] at hint

private lemma frobenius_inner_smul_right (r : ℝ) (A B : Matrix (Fin d) (Fin n) ℝ) :
    ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma motef_pl_M_sub_ortho_bounds {μ_prob : Measure Ω} [IsFiniteMeasure μ_prob]
    {L σ γ η lmb : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hL : IsLocalSmooth L f gradF) {W : Matrix (Fin n) (Fin n) ℝ}
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s₀ : Ω → MotefState d n}
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ_prob σ)
    (t : ℕ) (hS_t : StateMemLp (motefIter γ η lmb W Ch Cg g s₀ t) μ_prob) :
    let S := motefIter γ η lmb W Ch Cg g s₀
    let Δ_det : Ω → Matrix (Fin d) (Fin n) ℝ := fun ω ↦
      lmb • (gradMatrix gradF (S (t + 1) ω).X - (S t ω).M)
    let Δ_noise : Ω → Matrix (Fin d) (Fin n) ℝ := fun ω ↦
      lmb • (stochGradMatrix (g t) ω (S (t + 1) ω).X - gradMatrix gradF (S (t + 1) ω).X)
    MatrixMemLp Δ_det μ_prob ∧ MatrixMemLp Δ_noise μ_prob ∧
      DependsOnHistory s₀ Ch Cg g t Δ_det ∧
      (∀ W_var, MatrixMemLp W_var μ_prob → DependsOnHistory s₀ Ch Cg g t W_var →
        (∫ ω, ⟪W_var ω, Δ_noise ω⟫_ℝ ∂μ_prob) = 0) ∧
      ((∫ ω, ‖Δ_det ω‖ ^ 2 ∂μ_prob) ≤
        2 * lmb ^ 2 * tildeG_err gradF μ_prob S t +
          2 * lmb ^ 2 * L ^ 2 * ∫ ω, ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ∂μ_prob) ∧
      ((∫ ω, ‖Δ_noise ω‖ ^ 2 ∂μ_prob) ≤ lmb ^ 2 * (n : ℝ) * σ ^ 2) := by
  intro S Δ_det Δ_noise
  have hdS := dependsOnHistory_motefIter γ η lmb W Ch Cg g s₀ t
  have hX'_eq (ω : Ω) : (S (t + 1) ω).X = nextX γ η W (S t ω) := by
    simp only [S, motefIter_succ, motefStep_def, trackingStep_X]
  have hX' : MatrixMemLp (fun ω ↦ (S (t + 1) ω).X) μ_prob := by
    simp_rw [hX'_eq]; exact hS_t.nextX γ η W
  have hdX' : DependsOnHistory s₀ Ch Cg g t (fun ω ↦ (S (t + 1) ω).X) := by
    simp_rw [hX'_eq]; exact hdS.comp (nextX γ η W)
  have hdet : MatrixMemLp Δ_det μ_prob := ((hL.matrixMemLp_gradMatrix hX').sub hS_t.M).smul lmb
  have hddet : DependsOnHistory s₀ Ch Cg g t Δ_det :=
    (hdX'.comp (gradMatrix gradF)).comp₂ (hdS.comp MotefState.M) (fun M₁ M₂ ↦ lmb • (M₁ - M₂))
  have hnoise : MatrixMemLp Δ_noise μ_prob :=
    ((hG.matrixMemLp_stochGradMatrix t hX' hdX').sub
      (hG.matrixMemLp_gradMatrix t hX' hdX')).smul lmb
  refine ⟨hdet, hnoise, hddet, ?_, ?_, ?_⟩
  · intro W_var hWvar hdWvar
    have h_eq (ω : Ω) : ⟪W_var ω, Δ_noise ω⟫_ℝ =
        lmb * ⟪W_var ω, stochGradMatrix (g t) ω (S (t + 1) ω).X -
          gradMatrix gradF (S (t + 1) ω).X⟫_ℝ := frobenius_inner_smul_right _ _ _
    simp_rw [h_eq]
    rw [integral_const_mul,
      hG.integral_frobenius_inner_stochGradMatrix_sub_eq_zero t hX' hWvar hdX' hdWvar, mul_zero]
  · have hdet_pt (ω : Ω) : ‖Δ_det ω‖ ^ 2 ≤
        2 * lmb ^ 2 * ‖gradMatrix gradF (S t ω).X - (S t ω).M‖ ^ 2 +
          2 * lmb ^ 2 * L ^ 2 * ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 := by
      have heq_sub : gradMatrix gradF (S (t + 1) ω).X - (S t ω).M =
          (gradMatrix gradF (S t ω).X - (S t ω).M) +
            (gradMatrix gradF (S (t + 1) ω).X - gradMatrix gradF (S t ω).X) := by abel
      have hnorm : ‖Δ_det ω‖ ^ 2 = lmb ^ 2 *
          ‖(gradMatrix gradF (S t ω).X - (S t ω).M) +
            (gradMatrix gradF (S (t + 1) ω).X - gradMatrix gradF (S t ω).X)‖ ^ 2 := by
        simp only [Δ_det, heq_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      set u := gradMatrix gradF (S t ω).X - (S t ω).M
      set v := gradMatrix gradF (S (t + 1) ω).X - gradMatrix gradF (S t ω).X
      have h1 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
      have hsq : 0 ≤ (‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
      have hsmo := hL.frobenius_norm_gradMatrix_sub_sq_le (S (t + 1) ω).X (S t ω).X
      rw [hnorm]; nlinarith only [h1, hsq, hsmo, sq_nonneg lmb]
    have hi_g :
        Integrable (fun ω ↦ 2 * lmb ^ 2 * ‖gradMatrix gradF (S t ω).X - (S t ω).M‖ ^ 2) μ_prob :=
      ((hL.matrixMemLp_gradMatrix hS_t.X).sub hS_t.M).integrable_frobenius_norm_sq.const_mul _
    have hi_x :
        Integrable (fun ω ↦ 2 * lmb ^ 2 * L ^ 2 * ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2) μ_prob :=
      (hX'.sub hS_t.X).integrable_frobenius_norm_sq.const_mul _
    have hi_gx : Integrable (fun ω ↦
        2 * lmb ^ 2 * ‖gradMatrix gradF (S t ω).X - (S t ω).M‖ ^ 2 +
          2 * lmb ^ 2 * L ^ 2 * ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2) μ_prob := hi_g.add hi_x
    have hint := integral_mono hdet.integrable_frobenius_norm_sq hi_gx hdet_pt
    rw [integral_add hi_g hi_x, integral_const_mul, integral_const_mul, ← tildeG_err_def] at hint
    exact hint
  · have hpt (ω : Ω) : ‖Δ_noise ω‖ ^ 2 =
        lmb ^ 2 * ‖stochGradMatrix (g t) ω (S (t + 1) ω).X -
          gradMatrix gradF (S (t + 1) ω).X‖ ^ 2 := by
      simp only [Δ_noise, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hpt]; rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left
      (hG.integral_frobenius_norm_stochGradMatrix_sub_sq_le t hX' hdX') (sq_nonneg lmb)).trans_eq
      (by ring)

private lemma motef_pl_step_algebra
    {L μ α ρ γ η lmb n w₁ w₂ w₃ w₄ w₅ w₆ : ℝ}
    {f0 f1 eG x₁ x₂ x₃ x₄ x₅ x₆ x₇ y₁ y₂ y₃ y₄ y₅ y₆ dX dM dV dN sigSq : ℝ}
    (hα₀ : 0 < α) (hρ₀ : 0 < ρ) (hγ₀ : 0 < γ)
    (hl₀ : 0 < lmb) (hl₁ : lmb ≤ 1) (hη : 0 ≤ η) (hn₀ : 0 < n)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hw₄ : 0 ≤ w₄) (hw₅ : 0 ≤ w₅) (hw₆ : 0 ≤ w₆)
    (hdX : 0 ≤ dX) (hdN : dN ≤ sigSq) (hPL_f : 2 * μ * f0 ≤ eG)
    (hFt : f1 ≤ f0 - (η / 2) * eG + (η / n ^ 2) * x₁ + (η * L ^ 2 / n) * x₅ -
      (η / 2 - η ^ 2 * L / 2) * x₇)
    (hHatG : y₁ ≤ (1 - lmb) * x₁ + ((1 - lmb) ^ 2 * n * L ^ 2 / lmb) * dX + sigSq)
    (hTildeG : y₂ ≤ (1 - lmb) * x₂ + ((1 - lmb) ^ 2 * L ^ 2 / lmb) * dX + sigSq)
    (hO1 : y₃ ≤ (1 - α / 2) * x₃ + (2 / α) * dX)
    (hO2 : y₄ ≤ (1 - α / 2) * x₄ + (2 / α) * dV)
    (hO3 : y₅ ≤ (1 - (1 / 16) * γ * ρ) * x₅ + (32 * γ / ρ) * x₃ + (4 * η ^ 2 / (7 * γ * ρ)) * x₆)
    (hO4 : y₆ ≤ (1 - (23 / 16) * γ * ρ) * x₆ + (32 * γ / ρ) * x₄ + (8 / (3 * γ * ρ)) * dM + dN)
    (hXd : dX ≤ 3 * γ ^ 2 * 4 * x₃ + 3 * γ ^ 2 * 4 * x₅ + 3 * η ^ 2 * x₆ + 3 * η ^ 2 * n * x₇)
    (hMd : dM ≤ 2 * lmb ^ 2 * x₂ + 2 * lmb ^ 2 * L ^ 2 * dX)
    (hVd : dV ≤ 3 * γ ^ 2 * 4 * x₄ + 3 * γ ^ 2 * 4 * x₆ + 3 * (dM + dN)) :
    f1 + w₁ * y₁ + w₂ * y₂ + w₃ * y₃ + w₄ * y₄ + w₅ * y₅ + w₆ * y₆ ≤
      (1 - μ * η) * f0 +
        (((1 - lmb) * w₁ + η / n ^ 2) * x₁ +
          ((1 - lmb) * w₂ + (12 * lmb ^ 2 / α) * w₄ + (16 * lmb ^ 2 / (3 * γ * ρ)) * w₆) * x₂ +
          ((12 * L ^ 2 * n * γ ^ 2 / lmb) * w₁ + (12 * L ^ 2 * γ ^ 2 / lmb) * w₂ +
            (1 - α / 2 + 24 * γ ^ 2 / α) * w₃ + (144 * lmb ^ 2 * γ ^ 2 * L ^ 2 / α) * w₄ +
            (32 * γ / ρ) * w₅ + (64 * γ * lmb ^ 2 * L ^ 2 / ρ) * w₆) * x₃ +
          ((1 - α / 2 + 24 * γ ^ 2 / α) * w₄ + (32 * γ / ρ) * w₆) * x₄ +
          ((12 * L ^ 2 * n * γ ^ 2 / lmb) * w₁ + (12 * L ^ 2 * γ ^ 2 / lmb) * w₂ +
            (24 * γ ^ 2 / α) * w₃ + (144 * lmb ^ 2 * γ ^ 2 * L ^ 2 / α) * w₄ +
            (1 - (1 / 16) * γ * ρ) * w₅ + (64 * γ * lmb ^ 2 * L ^ 2 / ρ) * w₆ +
            η * L ^ 2 / n) * x₅ +
          ((3 * L ^ 2 * n * η ^ 2 / lmb) * w₁ + (3 * L ^ 2 * η ^ 2 / lmb) * w₂ +
            (6 * η ^ 2 / α) * w₃ + (24 * γ ^ 2 / α + 36 * lmb ^ 2 * η ^ 2 * L ^ 2 / α) * w₄ +
            (4 * η ^ 2 / (7 * γ * ρ)) * w₅ +
            (1 - (23 / 16) * γ * ρ + 16 * lmb ^ 2 * η ^ 2 * L ^ 2 / (γ * ρ)) * w₆) * x₆ +
          ((3 * L ^ 2 * n ^ 2 * η ^ 2 / lmb) * w₁ + (3 * L ^ 2 * n * η ^ 2 / lmb) * w₂ +
            (6 * η ^ 2 * n / α) * w₃ + (36 * η ^ 2 * lmb ^ 2 * L ^ 2 * n / α) * w₄ +
            (16 * η ^ 2 * lmb ^ 2 * L ^ 2 * n / (γ * ρ)) * w₆ -
            (η / 2 - η ^ 2 * L / 2)) * x₇) +
        (w₁ + w₂ + (6 / α) * w₄ + w₆) * sigSq := by
  have hPL_mul := mul_le_mul_of_nonneg_left hPL_f (by positivity : 0 ≤ η / 2)
  have hFt' : f1 ≤ (1 - μ * η) * f0 + (η / n ^ 2) * x₁ + (η * L ^ 2 / n) * x₅ -
      (η / 2 - η ^ 2 * L / 2) * x₇ := by
    linarith [hFt, hPL_mul, show (η / 2) * (2 * μ * f0) = μ * η * f0 by ring]
  have h1sub : (1 - lmb) ^ 2 ≤ 1 := by nlinarith only [hl₀, hl₁]
  have hc1 : (1 - lmb) ^ 2 * n * L ^ 2 / lmb ≤ n * L ^ 2 / lmb :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1sub hn₀.le) (sq_nonneg L))
      hl₀.le).trans_eq (by ring)
  have hc2 : (1 - lmb) ^ 2 * L ^ 2 / lmb ≤ L ^ 2 / lmb :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1sub (sq_nonneg L))
      hl₀.le).trans_eq (by ring)
  have hHatG' : y₁ ≤ (1 - lmb) * x₁ + (n * L ^ 2 / lmb) * dX + sigSq := by
    linarith only [hHatG, mul_le_mul_of_nonneg_right hc1 hdX]
  have hTildeG' : y₂ ≤ (1 - lmb) * x₂ + (L ^ 2 / lmb) * dX + sigSq := by
    linarith only [hTildeG, mul_le_mul_of_nonneg_right hc2 hdX]
  have hO2' : y₄ ≤ (1 - α / 2 + 24 * γ ^ 2 / α) * x₄ + (24 * γ ^ 2 / α) * x₆ +
      (6 / α) * dM + (6 / α) * sigSq := by
    have hm := mul_le_mul_of_nonneg_left hVd (by positivity : 0 ≤ 2 / α)
    have hns := mul_le_mul_of_nonneg_left hdN (by positivity : 0 ≤ 6 / α)
    have heq : (2 / α) * (3 * γ ^ 2 * 4 * x₄ + 3 * γ ^ 2 * 4 * x₆ + 3 * (dM + dN)) =
        (24 * γ ^ 2 / α) * x₄ + (24 * γ ^ 2 / α) * x₆ + (6 / α) * dM + (6 / α) * dN := by
      field_simp [hα₀.ne']; ring
    linarith only [hO2, hm, hns, heq]
  have hO4' : y₆ ≤ (1 - (23 / 16) * γ * ρ) * x₆ + (32 * γ / ρ) * x₄ +
      (8 / (3 * γ * ρ)) * dM + sigSq := by linarith only [hO4, hdN]
  set kM := (6 / α) * w₄ + (8 / (3 * γ * ρ)) * w₆
  set kX := (n * L ^ 2 / lmb) * w₁ + (L ^ 2 / lmb) * w₂ + (2 / α) * w₃ + kM * (2 * lmb ^ 2 * L ^ 2)
  have hmM := mul_le_mul_of_nonneg_left hMd (by positivity : 0 ≤ kM)
  have hmX := mul_le_mul_of_nonneg_left hXd (by positivity : 0 ≤ kX)
  have hw1 := mul_le_mul_of_nonneg_left hHatG' hw₁
  have hw2 := mul_le_mul_of_nonneg_left hTildeG' hw₂
  have hw3 := mul_le_mul_of_nonneg_left hO1 hw₃
  have hw4 := mul_le_mul_of_nonneg_left hO2' hw₄
  have hw5 := mul_le_mul_of_nonneg_left hO3 hw₅
  have hw6 := mul_le_mul_of_nonneg_left hO4' hw₆
  have hcomb :
      f1 + w₁ * y₁ + w₂ * y₂ + w₃ * y₃ + w₄ * y₄ + w₅ * y₅ + w₆ * y₆ ≤
        (((1 - μ * η) * f0 + (η / n ^ 2) * x₁ + (η * L ^ 2 / n) * x₅ -
          (η / 2 - η ^ 2 * L / 2) * x₇) +
          w₁ * ((1 - lmb) * x₁ + (n * L ^ 2 / lmb) * dX + sigSq) +
          w₂ * ((1 - lmb) * x₂ + (L ^ 2 / lmb) * dX + sigSq) +
          w₃ * ((1 - α / 2) * x₃ + (2 / α) * dX) +
          w₄ * ((1 - α / 2 + 24 * γ ^ 2 / α) * x₄ + (24 * γ ^ 2 / α) * x₆ +
            (6 / α) * dM + (6 / α) * sigSq) +
          w₅ * ((1 - (1 / 16) * γ * ρ) * x₅ + (32 * γ / ρ) * x₃ +
            (4 * η ^ 2 / (7 * γ * ρ)) * x₆) +
          w₆ * ((1 - (23 / 16) * γ * ρ) * x₆ + (32 * γ / ρ) * x₄ +
            (8 / (3 * γ * ρ)) * dM + sigSq)) +
          kM * (2 * lmb ^ 2 * x₂ + 2 * lmb ^ 2 * L ^ 2 * dX - dM) +
          kX * (3 * γ ^ 2 * 4 * x₃ + 3 * γ ^ 2 * 4 * x₅ + 3 * η ^ 2 * x₆ +
            3 * η ^ 2 * n * x₇ - dX) := by
    linarith only [hFt', hw1, hw2, hw3, hw4, hw5, hw6, hmM, hmX]
  refine hcomb.trans_eq ?_
  simp only [kX, kM]; field_simp [hα₀.ne', hρ₀.ne', hγ₀.ne', hl₀.ne', hn₀.ne']; ring

private lemma mono4_le_one {α ρ τ q : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hq₀ : 0 < q) (hq₁ : q ≤ 1) (p r s u : ℕ) :
    α ^ p * ρ ^ r * τ ^ s * q ^ u ≤ 1 := by
  have h1 : α ^ p * ρ ^ r ≤ 1 :=
    (mul_le_mul (pow_le_one₀ hα₀.le hα₁) (pow_le_one₀ hρ₀.le hρ₁)
      (pow_nonneg hρ₀.le r) zero_le_one).trans_eq (one_mul 1)
  have h2 : α ^ p * ρ ^ r * τ ^ s ≤ 1 :=
    (mul_le_mul h1 (pow_le_one₀ hτ₀.le hτ₁) (pow_nonneg hτ₀.le s) zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_mul h2 (pow_le_one₀ hq₀.le hq₁) (pow_nonneg hq₀.le u) zero_le_one).trans_eq
    (one_mul 1)

/-- Verbatim one-step PŁ Lyapunov contraction for `MoTEF` under local `L`-smoothness, the
`μ`-Polyak–Łojasiewicz inequality (`μ ≤ L`), contractive compressors, and bounded-variance
stochastic gradient oracles. -/
theorem descent_motefPLStdLyapunov [NeZero n] {μ_prob : Measure Ω}
    [IsProbabilityMeasure μ_prob] {L μ α ρ σ τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W ρ)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {fStar : ℝ}
    (hL : IsLocalSmooth L f gradF)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (globalObj f) (globalGrad gradF))
    (hμL : μ ≤ L)
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s₀ : Ω → MotefState d n}
    (hCh : IsAdaptedContractiveCompressor Ch μ_prob (DependsOnHistory s₀ Ch Cg g) α)
    (hCg : IsAdaptedContractiveCompressor Cg μ_prob (DependsOnPostGradHistory s₀ Ch Cg g) α)
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ_prob σ)
    (hs₀ : StateMemLp s₀ μ_prob) (hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M) (t : ℕ) :
    let γ := motefPLConstCGam * α * ρ
    let lmb := motefPLConstCLmb * α * ρ ^ 3 * τ
    let η := motefPLConstCEta * α * ρ ^ 3 * τ / L
    let S := motefIter γ η lmb W Ch Cg g s₀
    motefPLStdLyapunov f gradF L fStar ρ τ μ_prob S (t + 1) ≤
      (1 - motefPLConstCEta * α * ρ ^ 3 * τ * μ / L) *
        motefPLStdLyapunov f gradF L fStar ρ τ μ_prob S t +
      (motefPLConstCLmb ^ 2 * motefPLConstB1 * α ^ 2 * ρ ^ 6 / ((n : ℝ) * L)) *
        τ ^ 2 * σ ^ 2 +
      (6 * motefPLConstCLmb ^ 2 * motefPLConstB4 * α * ρ ^ 5 / L +
        2 * motefPLConstCLmb ^ 2 * motefPLConstB2 * α ^ 2 * ρ ^ 6 / L +
        6 * motefPLConstB6 * motefPLConstCLmb ^ 2 * α * ρ ^ 4 / (motefPLConstCGam * L)) *
        τ ^ 3 * σ ^ 2 := by
  dsimp only
  have hα₀ := hCh.alpha_pos; have hα₁ := hCh.alpha_le_one
  have hρ₀ := hW.rho_pos; have hρ₁ := hW.rho_le_one
  have hL₀ := hL.pos; have hμ₀ := hPL.pos
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  let q := μ / L
  have hq₀ : 0 < q := div_pos hμ₀ hL₀; have hq₁ : q ≤ 1 := (div_le_one hL₀).2 hμL
  have hμ_eq : μ = q * L := (div_mul_cancel₀ μ hL₀.ne').symm
  let γ := motefPLConstCGam * α * ρ
  let lmb := motefPLConstCLmb * α * ρ ^ 3 * τ
  let η := motefPLConstCEta * α * ρ ^ 3 * τ / L
  let S := motefIter γ η lmb W Ch Cg g s₀
  have hm_gam := mono4_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ hq₀ hq₁ 1 1 0 0
  have hm_gam_rho := mono4_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ hq₀ hq₁ 1 2 0 0
  have hm_lmb := mono4_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ hq₀ hq₁ 1 3 1 0
  have hm_q := mono4_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ hq₀ hq₁ 0 0 0 1
  have hm_tau := mono4_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ hq₀ hq₁ 0 0 1 0
  have hm_r2 := mono4_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ hq₀ hq₁ 0 2 0 0
  have hm_r2t := mono4_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ hq₀ hq₁ 0 2 1 0
  have hm_rtq := mono4_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ hq₀ hq₁ 0 1 1 1
  have hm_r3tq := mono4_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ hq₀ hq₁ 0 3 1 1
  have hm_r4t2 := mono4_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ hq₀ hq₁ 0 4 2 0
  have hm_2640 := mono4_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ hq₀ hq₁ 2 6 4 0
  have hm_2840 := mono4_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ hq₀ hq₁ 2 8 4 0
  have hm_2104 := mono4_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ hq₀ hq₁ 2 10 4 0
  simp only [pow_zero, pow_one, one_mul, mul_one] at hm_gam hm_gam_rho hm_lmb hm_q hm_tau hm_r2
  simp only [pow_zero, pow_one, one_mul, mul_one] at hm_r2t hm_rtq hm_r3tq hm_r4t2 hm_2640
  simp only [pow_zero, mul_one] at hm_2840 hm_2104
  have hγ₀ : 0 < γ := by dsimp [γ]; rw [motefPLConstCGam]; positivity
  have hγ₁ : γ ≤ 1 := by dsimp [γ]; rw [motefPLConstCGam]; linarith only [hm_gam]
  have hγρ : γ * ρ ≤ 1 / 100 := by
    dsimp [γ]; rw [motefPLConstCGam]
    linarith only [hm_gam_rho, show (1 / 200000) * α * ρ * ρ = (1 / 200000) * (α * ρ ^ 2) by ring]
  have hl₀ : 0 < lmb := by dsimp [lmb]; rw [motefPLConstCLmb]; positivity
  have hl₁ : lmb ≤ 1 := by
    dsimp [lmb]; rw [motefPLConstCLmb]
    linarith only [hm_lmb,
      show (1 / 200000) * α * ρ ^ 3 * τ = (1 / 200000) * (α * ρ ^ 3 * τ) by ring]
  have hη : 0 ≤ η := by dsimp [η]; rw [motefPLConstCEta]; positivity
  have hS_t := stateMemLp_motefIter hCh hCg hG hs₀ γ η lmb W t
  have hS_succ := stateMemLp_motefIter hCh hCg hG hs₀ γ η lmb W (t + 1)
  have hdS := dependsOnHistory_motefIter γ η lmb W Ch Cg g s₀ t
  have hVM : ∀ ω, avgCol (S t ω).V = avgCol (S t ω).M :=
    fun ω ↦ avgCol_motefIter_V hW γ η lmb Ch Cg g hinit t ω
  have hXbar : ∀ ω, avgCol (S (t + 1) ω).X = avgCol (S t ω).X - η • avgCol (S t ω).V := by
    intro ω; rw [avgCol_motefIter_X_succ hW γ η lmb Ch Cg g hinit t ω, hVM ω]
  have hX : ∀ ω, (S (t + 1) ω).X = nextX γ η W (S t ω) := fun ω ↦ by
    simp only [S, motefIter_succ, motefStep_def, trackingStep_X]
  have hH : ∀ ω, (S (t + 1) ω).H =
      (S t ω).H + compressMatrix (Ch t) ω ((S (t + 1) ω).X - (S t ω).H) := fun ω ↦ by
    simp only [S, motefIter_succ, motefStep_def, trackingStep_H, trackingStep_X]
  have hV : ∀ ω, (S (t + 1) ω).V =
      (S t ω).V + γ • ((S t ω).G * (W - 1)) + (S (t + 1) ω).M - (S t ω).M := fun ω ↦ by
    simp only [S, motefIter_succ, motefStep_def, trackingStep_V, trackingStep_M]
  have hGupd : ∀ ω, (S (t + 1) ω).G =
      (S t ω).G + compressMatrix (Cg t) ω ((S (t + 1) ω).V - (S t ω).G) := fun ω ↦ by
    simp only [S, motefIter_succ, motefStep_def, trackingStep_G, trackingStep_V]
  have haH : ∀ i : Fin n, DependsOnHistory s₀ Ch Cg g t
      (fun ω ↦ colVec ((S (t + 1) ω).X - (S t ω).H) i) := fun i ↦ by
    simp_rw [hX]
    exact ((hdS.comp (nextX γ η W)).comp₂ (hdS.comp MotefState.H) (· - ·)).comp fun M ↦ colVec M i
  have haG : ∀ i : Fin n, DependsOnPostGradHistory s₀ Ch Cg g t
      (fun ω ↦ colVec ((S (t + 1) ω).V - (S t ω).G) i) := fun i ↦ by
    have hV_eq (ω : Ω) : (S (t + 1) ω).V - (S t ω).G =
        ((S t ω).V + γ • ((S t ω).G * (W - 1)) +
          ((1 - lmb) • (S t ω).M + lmb • stochGradMatrix (g t) ω (nextX γ η W (S t ω))) -
          (S t ω).M) - (S t ω).G := by
      simp only [S, motefIter_succ, motefStep_def, trackingStep_V]
    simp_rw [hV_eq]
    exact (dependsOnPostGradHistory_motefIter_V_succ_sub_G γ η lmb W Ch Cg g s₀ t).comp
      fun M ↦ colVec M i
  obtain ⟨hdet, hnoise, hddet, hortho, hMdet_le, hMnoise_le⟩ :=
    motef_pl_M_sub_ortho_bounds hL hG t hS_t
  let Δ_det : Ω → Matrix (Fin d) (Fin n) ℝ := fun ω ↦
    lmb • (gradMatrix gradF (S (t + 1) ω).X - (S t ω).M)
  let Δ_noise : Ω → Matrix (Fin d) (Fin n) ℝ := fun ω ↦
    lmb • (stochGradMatrix (g t) ω (S (t + 1) ω).X - gradMatrix gradF (S (t + 1) ω).X)
  have hdecomp (ω : Ω) : (S (t + 1) ω).M - (S t ω).M = Δ_det ω + Δ_noise ω :=
    motef_M_sub_decomp gradF γ η lmb W Ch Cg g s₀ t ω
  have hMpyth : (∫ ω, ‖(S (t + 1) ω).M - (S t ω).M‖ ^ 2 ∂μ_prob) =
      (∫ ω, ‖Δ_det ω‖ ^ 2 ∂μ_prob) + ∫ ω, ‖Δ_noise ω‖ ^ 2 ∂μ_prob := by
    simp_rw [hdecomp]; exact integral_frobenius_norm_add_sq_eq hdet hnoise (hortho Δ_det hdet hddet)
  have hPL_f := two_mul_F_err_le_expectedGradSq hL hPL t hS_t
  have hFt := descent_Ft hη fStar hL t hS_t hS_succ hVM hXbar
  have hO1 := descent_Omega1 hCh t hS_t hS_succ hH haH
  have hO2 := descent_Omega2 hCg t hS_t hS_succ hGupd haG
  have hO3 := descent_Omega3_sharp hW hγ₀ hγ₁ hγρ t hS_t hX
  have hO4 := descent_Omega4_orthogonal_sharp hW hγ₀ hγ₁ hγρ t hS_t hS_succ hV Δ_det Δ_noise
    hdecomp hdet hnoise hdS hddet hortho
  have hXd := integral_norm_nextX_sub_sq_le hW t hS_t hX
  have hVd := integral_norm_tracking_V_sub_sq_le hW t hS_t hS_succ hV
  rw [hMpyth] at hVd
  have hHatG := descent_hatG_motef hl₀ hl₁ hL hG t hS_t
  have hTildeG := descent_tildeG_motef hl₀ hl₁ hL hG t hS_t
  let w₁ := motefPLConstB1 / ((n : ℝ) ^ 2 * L); let w₂ := motefPLConstB2 * τ / ((n : ℝ) * L)
  let w₃ := motefPLConstB3 * L / (ρ ^ 3 * (n : ℝ) * τ)
  let w₄ := motefPLConstB4 * τ / (ρ * (n : ℝ) * L)
  let w₅ := motefPLConstB5 * L / (ρ ^ 3 * (n : ℝ) * τ)
  let w₆ := motefPLConstB6 * τ / (ρ * (n : ℝ) * L)
  have hw₁ : 0 ≤ w₁ := by dsimp [w₁]; rw [motefPLConstB1]; positivity
  have hw₂ : 0 ≤ w₂ := by dsimp [w₂]; rw [motefPLConstB2]; positivity
  have hw₃ : 0 ≤ w₃ := by dsimp [w₃]; rw [motefPLConstB3]; positivity
  have hw₄ : 0 ≤ w₄ := by dsimp [w₄]; rw [motefPLConstB4]; positivity
  have hw₅ : 0 ≤ w₅ := by dsimp [w₅]; rw [motefPLConstB5]; positivity
  have hw₆ : 0 ≤ w₆ := by dsimp [w₆]; rw [motefPLConstB6]; positivity
  have halg := motef_pl_step_algebra hα₀ hρ₀ hγ₀ hl₀ hl₁ hη hn₀ hw₁ hw₂ hw₃ hw₄ hw₅ hw₆
    (integral_nonneg fun ω ↦ sq_nonneg ‖(S (t + 1) ω).X - (S t ω).X‖) hMnoise_le hPL_f
    hFt hHatG hTildeG hO1 hO2 hO3 hO4 hXd hMdet_le hVd
  have hcol1 : (1 - lmb) * w₁ + η / (n : ℝ) ^ 2 ≤ (1 - μ * η) * w₁ := by
    rw [← sub_nonneg]; exact (mul_nonneg (by positivity : 0 ≤ α * ρ ^ 3 * τ / ((n : ℝ) ^ 2 * L))
      (by linarith only [hm_q] : 0 ≤ (250 - q) / 25000000000)).trans_eq (by
        rw [hμ_eq]; simp only [w₁, lmb, η, motefPLConstCLmb, motefPLConstB1, motefPLConstCEta]
        field_simp [hL₀.ne', hn₀.ne']; ring)
  have hcol2 : (1 - lmb) * w₂ + (12 * lmb ^ 2 / α) * w₄ + (16 * lmb ^ 2 / (3 * γ * ρ)) * w₆ ≤
      (1 - μ * η) * w₂ := by
    rw [← sub_nonneg]; exact (mul_nonneg (by positivity : 0 ≤ α * ρ ^ 3 * τ ^ 2 / ((n : ℝ) * L))
      (by linarith only [hm_q, hm_r2t, hm_tau] :
        0 ≤ (3900000 - 7800 * q - 9 * (ρ ^ 2 * τ) - 1600000 * τ) / 12000000000000000)).trans_eq (by
        rw [hμ_eq]; simp only [w₂, w₄, w₆, lmb, γ, η, motefPLConstCLmb, motefPLConstCGam,
          motefPLConstCEta, motefPLConstB2, motefPLConstB4, motefPLConstB6]
        field_simp [hα₀.ne', hρ₀.ne', hL₀.ne', hn₀.ne']; ring)
  have hcol3 : (12 * L ^ 2 * (n : ℝ) * γ ^ 2 / lmb) * w₁ + (12 * L ^ 2 * γ ^ 2 / lmb) * w₂ +
      (1 - α / 2 + 24 * γ ^ 2 / α) * w₃ + (144 * lmb ^ 2 * γ ^ 2 * L ^ 2 / α) * w₄ +
      (32 * γ / ρ) * w₅ + (64 * γ * lmb ^ 2 * L ^ 2 / ρ) * w₆ ≤ (1 - μ * η) * w₃ := by
    rw [← sub_nonneg]; exact (mul_nonneg (by positivity : 0 ≤ L * α / (ρ ^ 3 * (n : ℝ) * τ))
      (by linarith only [hm_2104, hm_2840, hm_r3tq, hm_r2t, hm_r2] :
        0 ≤ (987200000000000000000000 - 9 * (α ^ 2 * ρ ^ 10 * τ ^ 4) -
          1600000 * (α ^ 2 * ρ ^ 8 * τ ^ 4) - 20000000000000000 * (ρ ^ 3 * τ * q) -
          156000000000000000 * (ρ ^ 2 * τ) - 9601200000000000000 * ρ ^ 2) /
          40000000000000000000000000)).trans_eq (by
        rw [hμ_eq]; simp only [w₁, w₂, w₃, w₄, w₅, w₆, lmb, γ, η, motefPLConstCLmb,
          motefPLConstCGam, motefPLConstCEta, motefPLConstB1, motefPLConstB2, motefPLConstB3,
          motefPLConstB4, motefPLConstB5, motefPLConstB6]
        field_simp [hα₀.ne', hρ₀.ne', hτ₀.ne', hL₀.ne', hn₀.ne']; ring)
  have hcol4 : (1 - α / 2 + 24 * γ ^ 2 / α) * w₄ + (32 * γ / ρ) * w₆ ≤ (1 - μ * η) * w₄ := by
    rw [← sub_nonneg]; exact (mul_nonneg (by positivity : 0 ≤ α * τ / (ρ * (n : ℝ) * L))
      (by linarith only [hm_r3tq, hm_r2] :
        0 ≤ (2498400000 - 50 * (ρ ^ 3 * τ * q) - 3 * ρ ^ 2) / 2000000000000000)).trans_eq (by
        rw [hμ_eq]; simp only [w₄, w₆, γ, η, motefPLConstCGam, motefPLConstCEta,
          motefPLConstB4, motefPLConstB6]
        field_simp [hα₀.ne', hρ₀.ne', hL₀.ne', hn₀.ne']; ring)
  have hcol5 : (12 * L ^ 2 * (n : ℝ) * γ ^ 2 / lmb) * w₁ + (12 * L ^ 2 * γ ^ 2 / lmb) * w₂ +
      (24 * γ ^ 2 / α) * w₃ + (144 * lmb ^ 2 * γ ^ 2 * L ^ 2 / α) * w₄ +
      (1 - (1 / 16) * γ * ρ) * w₅ + (64 * γ * lmb ^ 2 * L ^ 2 / ρ) * w₆ +
      η * L ^ 2 / (n : ℝ) ≤ (1 - μ * η) * w₅ := by
    rw [← sub_nonneg]; exact (mul_nonneg (by positivity : 0 ≤ L * α / (ρ * (n : ℝ) * τ))
      (by linarith only [hm_2840, hm_2640, hm_rtq, hm_r4t2, hm_tau] :
        0 ≤ (15398800000000000000 - 9 * (α ^ 2 * ρ ^ 8 * τ ^ 4) -
          1600000 * (α ^ 2 * ρ ^ 6 * τ ^ 4) - 800000000000000000 * (ρ * τ * q) -
          400000000000000000 * (ρ ^ 4 * τ ^ 2) - 156000000000000000 * τ) /
          40000000000000000000000000)).trans_eq (by
        rw [hμ_eq]; simp only [w₁, w₂, w₃, w₄, w₅, w₆, lmb, γ, η, motefPLConstCLmb,
          motefPLConstCGam, motefPLConstCEta, motefPLConstB1, motefPLConstB2, motefPLConstB3,
          motefPLConstB4, motefPLConstB5, motefPLConstB6]
        field_simp [hα₀.ne', hρ₀.ne', hτ₀.ne', hL₀.ne', hn₀.ne']; ring)
  have hcol6 : (3 * L ^ 2 * (n : ℝ) * η ^ 2 / lmb) * w₁ + (3 * L ^ 2 * η ^ 2 / lmb) * w₂ +
      (6 * η ^ 2 / α) * w₃ + (24 * γ ^ 2 / α + 36 * lmb ^ 2 * η ^ 2 * L ^ 2 / α) * w₄ +
      (4 * η ^ 2 / (7 * γ * ρ)) * w₅ +
      (1 - (23 / 16) * γ * ρ + 16 * lmb ^ 2 * η ^ 2 * L ^ 2 / (γ * ρ)) * w₆ ≤
      (1 - μ * η) * w₆ := by
    rw [← sub_nonneg]; exact (mul_nonneg (by positivity : 0 ≤ α * ρ * τ / ((n : ℝ) * L))
      (by linarith only [hm_2104, hm_2840, hm_rtq, hm_r2t, hm_r2] :
        0 ≤ (3662080000000000000000 - 63 * (α ^ 2 * ρ ^ 10 * τ ^ 4) -
          11200000 * (α ^ 2 * ρ ^ 8 * τ ^ 4) - 14000000000000000000 * (ρ * τ * q) -
          1092000000000000000 * (ρ ^ 2 * τ) - 67208400000000000000 * ρ ^ 2) /
          280000000000000000000000000000000)).trans_eq (by
        rw [hμ_eq]; simp only [w₁, w₂, w₃, w₄, w₅, w₆, lmb, γ, η, motefPLConstCLmb,
          motefPLConstCGam, motefPLConstCEta, motefPLConstB1, motefPLConstB2, motefPLConstB3,
          motefPLConstB4, motefPLConstB5, motefPLConstB6]
        field_simp [hα₀.ne', hρ₀.ne', hτ₀.ne', hL₀.ne', hn₀.ne']; ring)
  have hcol7 : (3 * L ^ 2 * (n : ℝ) ^ 2 * η ^ 2 / lmb) * w₁ +
      (3 * L ^ 2 * (n : ℝ) * η ^ 2 / lmb) * w₂ + (6 * η ^ 2 * (n : ℝ) / α) * w₃ +
      (36 * η ^ 2 * lmb ^ 2 * L ^ 2 * (n : ℝ) / α) * w₄ +
      (16 * η ^ 2 * lmb ^ 2 * L ^ 2 * (n : ℝ) / (γ * ρ)) * w₆ ≤ η / 2 - η ^ 2 * L / 2 := by
    rw [← sub_nonneg]; exact (mul_nonneg (by positivity : 0 ≤ α * ρ ^ 3 * τ / L)
      (by linarith only [hm_2840, hm_2640, hm_lmb, hm_tau] :
        0 ≤ (199990398800000000000000 - 9 * (α ^ 2 * ρ ^ 8 * τ ^ 4) -
          1600000 * (α ^ 2 * ρ ^ 6 * τ ^ 4) - 2000000000000000 * (α * ρ ^ 3 * τ) -
          156000000000000000 * τ) / 40000000000000000000000000000000)).trans_eq (by
        simp only [w₁, w₂, w₃, w₄, w₆, lmb, γ, η, motefPLConstCLmb, motefPLConstCGam,
          motefPLConstCEta, motefPLConstB1, motefPLConstB2, motefPLConstB3, motefPLConstB4,
          motefPLConstB6]
        field_simp [hα₀.ne', hρ₀.ne', hτ₀.ne', hL₀.ne', hn₀.ne']; ring)
  have hc1 := mul_le_mul_of_nonneg_right hcol1 (hatG_err_nonneg gradF μ_prob S t)
  have hc2 := mul_le_mul_of_nonneg_right hcol2 (tildeG_err_nonneg gradF μ_prob S t)
  have hc3 := mul_le_mul_of_nonneg_right hcol3 (Omega1_err_nonneg μ_prob S t)
  have hc4 := mul_le_mul_of_nonneg_right hcol4 (Omega2_err_nonneg μ_prob S t)
  have hc5 := mul_le_mul_of_nonneg_right hcol5 (Omega3_err_nonneg μ_prob S t)
  have hc6 := mul_le_mul_of_nonneg_right hcol6 (Omega4_err_nonneg μ_prob S t)
  have hc7 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hcol7) (Omega5_err_nonneg μ_prob S t)
  have hnoise_le : (w₁ + w₂ + (6 / α) * w₄ + w₆) * (lmb ^ 2 * (n : ℝ) * σ ^ 2) ≤
      (motefPLConstCLmb ^ 2 * motefPLConstB1 * α ^ 2 * ρ ^ 6 / ((n : ℝ) * L)) * τ ^ 2 * σ ^ 2 +
        (6 * motefPLConstCLmb ^ 2 * motefPLConstB4 * α * ρ ^ 5 / L +
          2 * motefPLConstCLmb ^ 2 * motefPLConstB2 * α ^ 2 * ρ ^ 6 / L +
          6 * motefPLConstB6 * motefPLConstCLmb ^ 2 * α * ρ ^ 4 / (motefPLConstCGam * L)) *
          τ ^ 3 * σ ^ 2 := by
    rw [← sub_nonneg]
    have hm_ar : 0 ≤ α * ρ ^ 4 * σ ^ 2 * τ ^ 3 / L := by positivity
    have hrem : 0 ≤ (1200000 - α * ρ + 13 * α * ρ ^ 2) / 8000000000000000 := by
      linarith [hm_gam, (by positivity : 0 ≤ 13 * α * ρ ^ 2)]
    exact (mul_nonneg hm_ar hrem).trans_eq (by
      simp only [w₁, w₂, w₄, w₆, lmb, motefPLConstCGam, motefPLConstCLmb, motefPLConstB1,
        motefPLConstB2, motefPLConstB4, motefPLConstB6]
      field_simp [hα₀.ne', hρ₀.ne', hL₀.ne', hn₀.ne']; ring)
  have hphi_eq : (1 - μ * η) * F_err f fStar μ_prob S t +
      ((1 - μ * η) * w₁ * hatG_err gradF μ_prob S t +
        (1 - μ * η) * w₂ * tildeG_err gradF μ_prob S t +
        (1 - μ * η) * w₃ * Omega1_err μ_prob S t +
        (1 - μ * η) * w₄ * Omega2_err μ_prob S t +
        (1 - μ * η) * w₅ * Omega3_err μ_prob S t +
        (1 - μ * η) * w₆ * Omega4_err μ_prob S t) =
      (1 - motefPLConstCEta * α * ρ ^ 3 * τ * μ / L) *
        (F_err f fStar μ_prob S t + w₁ * hatG_err gradF μ_prob S t +
          w₂ * tildeG_err gradF μ_prob S t + w₃ * Omega1_err μ_prob S t +
          w₄ * Omega2_err μ_prob S t + w₅ * Omega3_err μ_prob S t +
          w₆ * Omega4_err μ_prob S t) := by dsimp only [η]; ring
  rw [motefPLStdLyapunov_def, motefLyapunov_def, motefPLStdLyapunov_def, motefLyapunov_def]
  dsimp only [γ, lmb, η, S, w₁, w₂, w₃, w₄, w₅, w₆] at halg hc1 hc2 hc3 hc4 hc5 hc6 hc7
  dsimp only [γ, lmb, η, S, w₁, w₂, w₃, w₄, w₅, w₆] at hnoise_le hphi_eq ⊢
  linarith only [halg, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hnoise_le, hphi_eq]

end PLContraction

/-! ### 4. Multi-step unrolling, Remark 3, and repaired Theorem 2 -/

section PLConvergence

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Linear contraction rate factor `B = c_η α ρ^3 μ / L` for PŁ `MoTEF`. -/
def motefPLRateB (α ρ μ L : ℝ) : ℝ := motefPLConstCEta * α * ρ ^ 3 * μ / L
/-- Defining formula for `motefPLRateB`. -/
theorem motefPLRateB_def (α ρ μ L : ℝ) :
    motefPLRateB α ρ μ L = motefPLConstCEta * α * ρ ^ 3 * μ / L := by rfl

/-- Quadratic-in-`τ` variance coefficient `C = c_λ^2 b_1 α^2 ρ^6 / (n L)` for PŁ `MoTEF`. -/
def motefPLRateC (α ρ : ℝ) (n : ℕ) (L : ℝ) : ℝ :=
  motefPLConstCLmb ^ 2 * motefPLConstB1 * α ^ 2 * ρ ^ 6 / ((n : ℝ) * L)
/-- Defining formula for `motefPLRateC`. -/
theorem motefPLRateC_def (α ρ : ℝ) (n : ℕ) (L : ℝ) :
    motefPLRateC α ρ n L =
      motefPLConstCLmb ^ 2 * motefPLConstB1 * α ^ 2 * ρ ^ 6 / ((n : ℝ) * L) := by rfl

/-- Cubic-in-`τ` variance coefficient `D` for PŁ `MoTEF`. -/
def motefPLRateD (α ρ L : ℝ) : ℝ :=
  6 * motefPLConstCLmb ^ 2 * motefPLConstB4 * α * ρ ^ 5 / L +
    2 * motefPLConstCLmb ^ 2 * motefPLConstB2 * α ^ 2 * ρ ^ 6 / L +
    6 * motefPLConstB6 * motefPLConstCLmb ^ 2 * α * ρ ^ 4 / (motefPLConstCGam * L)
/-- Defining formula for `motefPLRateD`. -/
theorem motefPLRateD_def (α ρ L : ℝ) :
    motefPLRateD α ρ L =
      6 * motefPLConstCLmb ^ 2 * motefPLConstB4 * α * ρ ^ 5 / L +
        2 * motefPLConstCLmb ^ 2 * motefPLConstB2 * α ^ 2 * ρ ^ 6 / L +
        6 * motefPLConstB6 * motefPLConstCLmb ^ 2 * α * ρ ^ 4 / (motefPLConstCGam * L) := by rfl

/-- Explicit complexity prefactor `10^8` for PŁ `MoTEF` iteration complexity bounds. -/
def motefPLRateConst : ℝ := 100000000
/-- Defining formula for `motefPLRateConst`. -/
theorem motefPLRateConst_def : motefPLRateConst = 100000000 := by rfl

/-- Tuned stepsize multiplier `τ ∈ (0, 1]` for PŁ `MoTEF` at target accuracy `ε`. -/
def motefPLOptTau (α ρ : ℝ) (n : ℕ) (μ L σ ε : ℝ) : ℝ :=
  if σ = 0 then 1
  else
    min 1
      (min (motefPLRateB α ρ μ L * ε / (3 * motefPLRateC α ρ n L * σ ^ 2))
        (Real.sqrt (motefPLRateB α ρ μ L * ε / (3 * motefPLRateD α ρ L * σ ^ 2))))

/-- Defining formula for `motefPLOptTau`. -/
theorem motefPLOptTau_def (α ρ : ℝ) (n : ℕ) (μ L σ ε : ℝ) :
    motefPLOptTau α ρ n μ L σ ε =
      if σ = 0 then 1
      else
        min 1
          (min (motefPLRateB α ρ μ L * ε / (3 * motefPLRateC α ρ n L * σ ^ 2))
            (Real.sqrt (motefPLRateB α ρ μ L * ε / (3 * motefPLRateD α ρ L * σ ^ 2)))) := by rfl

private lemma motefPLRateBCD_pos [NeZero n] {α ρ μ L : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hμ : 0 < μ) (hL : 0 < L) :
    0 < motefPLRateB α ρ μ L ∧ 0 < motefPLRateC α ρ n L ∧ 0 < motefPLRateD α ρ L := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  refine ⟨?_, ?_, ?_⟩
  · rw [motefPLRateB_def, motefPLConstCEta_def]; positivity
  · rw [motefPLRateC_def, motefPLConstCLmb_def, motefPLConstB1_def]; positivity
  · rw [motefPLRateD_def, motefPLConstCLmb_def, motefPLConstCGam_def,
      motefPLConstB2_def, motefPLConstB4_def, motefPLConstB6_def]; positivity

private lemma motefPLRateB_mul_le_one {α ρ τ μ L : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) (hμ₀ : 0 < μ) (hL₀ : 0 < L) (hμL : μ ≤ L) :
    motefPLRateB α ρ μ L * τ ≤ 1 := by
  rw [motefPLRateB_def, motefPLConstCEta_def]
  have hm := mono4_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ (div_pos hμ₀ hL₀) ((div_le_one hL₀).2 hμL) 1 3 1 1
  simp only [pow_one] at hm
  have heq : (1 / 100000000) * α * ρ ^ 3 * μ / L * τ =
      (1 / 100000000) * (α * ρ ^ 3 * τ * (μ / L)) := by ring
  linarith only [hm, heq]

/-- `motefPLOptTau` is strictly positive whenever `0 < α, ρ, μ, L, ε` and `0 ≤ σ`. -/
theorem motefPLOptTau_pos [NeZero n] {α ρ μ L σ ε : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hμ : 0 < μ) (hL : 0 < L) (hσ : 0 ≤ σ) (hε : 0 < ε) :
    0 < motefPLOptTau α ρ n μ L σ ε := by
  rw [motefPLOptTau_def]
  split_ifs with hσ0
  · exact zero_lt_one
  · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
    obtain ⟨hB, hC, hD⟩ := motefPLRateBCD_pos (n := n) hα hρ hμ hL
    exact lt_min zero_lt_one (lt_min (by positivity) (Real.sqrt_pos.2 (by positivity)))

/-- `motefPLOptTau` is bounded above by `1`. -/
theorem motefPLOptTau_le_one (α ρ : ℝ) (n : ℕ) (μ L σ ε : ℝ) :
    motefPLOptTau α ρ n μ L σ ε ≤ 1 := by
  rw [motefPLOptTau_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left 1 _

private lemma linear_rec_unroll {Φ : ℕ → ℝ} {r K : ℝ}
    (hr₀ : 0 < r) (hr₁ : r ≤ 1) (hK : 0 ≤ K)
    (hstep : ∀ t : ℕ, Φ (t + 1) ≤ (1 - r) * Φ t + K) (T : ℕ) :
    Φ T ≤ (1 - r) ^ T * Φ 0 + K / r := by
  have h1r : 0 ≤ 1 - r := sub_nonneg.2 hr₁
  have hexact : ∀ t : ℕ, Φ t ≤ (1 - r) ^ t * Φ 0 + (1 - (1 - r) ^ t) * (K / r) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hm := mul_le_mul_of_nonneg_left ih h1r
      have hid : (1 - r) * ((1 - r) ^ t * Φ 0 + (1 - (1 - r) ^ t) * (K / r)) + K =
          (1 - r) ^ (t + 1) * Φ 0 + (1 - (1 - r) ^ (t + 1)) * (K / r) := by
        field_simp [hr₀.ne']; ring
      linarith [hstep t, hm, hid]
  have hpow : 0 ≤ (1 - r) ^ T * (K / r) := mul_nonneg (pow_nonneg h1r T) (div_nonneg hK hr₀.le)
  linarith [hexact T, hpow]

/-- Multi-step unrolled contraction bound for `motefPLStdLyapunov` after `T` iterations. -/
theorem motefPLStdLyapunov_iter_le [NeZero n] {μ_prob : Measure Ω}
    [IsProbabilityMeasure μ_prob] {L μ α ρ σ τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W ρ)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {fStar : ℝ}
    (hL : IsLocalSmooth L f gradF)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (globalObj f) (globalGrad gradF))
    (hμL : μ ≤ L)
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s₀ : Ω → MotefState d n}
    (hCh : IsAdaptedContractiveCompressor Ch μ_prob (DependsOnHistory s₀ Ch Cg g) α)
    (hCg : IsAdaptedContractiveCompressor Cg μ_prob (DependsOnPostGradHistory s₀ Ch Cg g) α)
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ_prob σ)
    (hs₀ : StateMemLp s₀ μ_prob) (hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M) (T : ℕ) :
    let γ := motefPLConstCGam * α * ρ
    let lmb := motefPLConstCLmb * α * ρ ^ 3 * τ
    let η := motefPLConstCEta * α * ρ ^ 3 * τ / L
    let S := motefIter γ η lmb W Ch Cg g s₀
    motefPLStdLyapunov f gradF L fStar ρ τ μ_prob S T ≤
      (1 - motefPLRateB α ρ μ L * τ) ^ T * motefPLStdLyapunov f gradF L fStar ρ τ μ_prob S 0 +
        (motefPLRateC α ρ n L / motefPLRateB α ρ μ L) * τ * σ ^ 2 +
        (motefPLRateD α ρ L / motefPLRateB α ρ μ L) * τ ^ 2 * σ ^ 2 := by
  dsimp only
  have hα₀ := hCh.alpha_pos; have hα₁ := hCh.alpha_le_one
  have hρ₀ := hW.rho_pos; have hρ₁ := hW.rho_le_one
  have hL₀ := hL.pos; have hμ₀ := hPL.pos
  obtain ⟨hB, hC, hD⟩ := motefPLRateBCD_pos (n := n) hα₀ hρ₀ hμ₀ hL₀
  let r := motefPLRateB α ρ μ L * τ
  let K := motefPLRateC α ρ n L * τ ^ 2 * σ ^ 2 + motefPLRateD α ρ L * τ ^ 3 * σ ^ 2
  have hr₀ : 0 < r := mul_pos hB hτ₀
  have hr₁ : r ≤ 1 := motefPLRateB_mul_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ hμ₀ hL₀ hμL
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let γ := motefPLConstCGam * α * ρ
  let lmb := motefPLConstCLmb * α * ρ ^ 3 * τ
  let η := motefPLConstCEta * α * ρ ^ 3 * τ / L
  let S := motefIter γ η lmb W Ch Cg g s₀
  have hstep : ∀ t : ℕ, motefPLStdLyapunov f gradF L fStar ρ τ μ_prob S (t + 1) ≤
      (1 - r) * motefPLStdLyapunov f gradF L fStar ρ τ μ_prob S t + K := by
    intro t
    have hd := descent_motefPLStdLyapunov hτ₀ hτ₁ hW hL hPL hμL hCh hCg hG hs₀ hinit t
    dsimp only at hd
    have hr_eq : (1 - motefPLConstCEta * α * ρ ^ 3 * τ * μ / L) *
        motefPLStdLyapunov f gradF L fStar ρ τ μ_prob S t =
        (1 - r) * motefPLStdLyapunov f gradF L fStar ρ τ μ_prob S t := by
      dsimp only [r]; rw [motefPLRateB_def]; ring
    have hK_eq :
        (motefPLConstCLmb ^ 2 * motefPLConstB1 * α ^ 2 * ρ ^ 6 / ((n : ℝ) * L)) * τ ^ 2 * σ ^ 2 +
          (6 * motefPLConstCLmb ^ 2 * motefPLConstB4 * α * ρ ^ 5 / L +
            2 * motefPLConstCLmb ^ 2 * motefPLConstB2 * α ^ 2 * ρ ^ 6 / L +
            6 * motefPLConstB6 * motefPLConstCLmb ^ 2 * α * ρ ^ 4 / (motefPLConstCGam * L)) *
            τ ^ 3 * σ ^ 2 = K := by
      dsimp only [K]; rw [motefPLRateC_def, motefPLRateD_def]
    dsimp only [S, γ, lmb, η] at hr_eq ⊢
    linarith [hd, hr_eq, hK_eq]
  have hunroll := linear_rec_unroll hr₀ hr₁ hK hstep T
  have hdiv : K / r = (motefPLRateC α ρ n L / motefPLRateB α ρ μ L) * τ * σ ^ 2 +
      (motefPLRateD α ρ L / motefPLRateB α ρ μ L) * τ ^ 2 * σ ^ 2 := by
    dsimp [K, r]; field_simp [hB.ne', hτ₀.ne']
  linarith [hunroll, hdiv]

/-- At `t = 0`, `motefPLStdLyapunov` along `motefIter` depends only on the initial state `s₀`. -/
theorem motefPLStdLyapunov_zero_eq (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L fStar ρ τ γ η lmb : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s₀ : Ω → MotefState d n) (μ_prob : Measure Ω) :
    motefPLStdLyapunov f gradF L fStar ρ τ μ_prob (motefIter γ η lmb W Ch Cg g s₀) 0 =
      motefPLStdLyapunov f gradF L fStar ρ τ μ_prob (fun _ ↦ s₀) 0 := by
  simp only [motefPLStdLyapunov_def, motefLyapunov_def, F_err_def, hatG_err_def, tildeG_err_def,
    Omega1_err_def, Omega2_err_def, Omega3_err_def, Omega4_err_def, motefIter_zero]

/-- When `H^0 = X^0` and `X^0` is at consensus, `motefPLStdLyapunov` at `t = 0` is nondecreasing
in `τ ∈ (0, 1]`, hence bounded above by its value at `τ = 1`. -/
theorem motefPLStdLyapunov_zero_le_at_one (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {L fStar ρ τ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hτ : τ ≤ 1)
    {s₀ : Ω → MotefState d n} (μ_prob : Measure Ω)
    (hH0 : ∀ ω, (s₀ ω).H = (s₀ ω).X)
    (hX0 : ∀ ω, (s₀ ω).X = replicateCol (avgCol (s₀ ω).X)) :
    motefPLStdLyapunov f gradF L fStar ρ τ μ_prob (fun _ ↦ s₀) 0 ≤
      motefPLStdLyapunov f gradF L fStar ρ 1 μ_prob (fun _ ↦ s₀) 0 := by
  have hO1 : Omega1_err μ_prob (fun _ ↦ s₀) 0 = 0 := by simp [Omega1_err_def, hH0]
  have hO3 : Omega3_err μ_prob (fun _ ↦ s₀) 0 = 0 := by
    rw [Omega3_err_def]
    have hpt (ω : Ω) : (s₀ ω).X - replicateCol (avgCol (s₀ ω).X) = 0 := sub_eq_zero.2 (hX0 ω)
    simp [hpt]
  rw [motefPLStdLyapunov_def, motefLyapunov_def, motefPLStdLyapunov_def, motefLyapunov_def,
    hO1, hO3, mul_zero, mul_zero]
  have hc2 : motefPLConstB2 * τ / ((n : ℝ) * L) ≤ motefPLConstB2 * 1 / ((n : ℝ) * L) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτ (by norm_num [motefPLConstB2]))
      (by positivity)
  have hc4 : motefPLConstB4 * τ / (ρ * (n : ℝ) * L) ≤ motefPLConstB4 * 1 / (ρ * (n : ℝ) * L) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτ (by norm_num [motefPLConstB4]))
      (by positivity)
  have hc6 : motefPLConstB6 * τ / (ρ * (n : ℝ) * L) ≤ motefPLConstB6 * 1 / (ρ * (n : ℝ) * L) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτ (by norm_num [motefPLConstB6]))
      (by positivity)
  linarith [mul_le_mul_of_nonneg_right hc2 (tildeG_err_nonneg gradF μ_prob (fun _ ↦ s₀) 0),
    mul_le_mul_of_nonneg_right hc4 (Omega2_err_nonneg μ_prob (fun _ ↦ s₀) 0),
    mul_le_mul_of_nonneg_right hc6 (Omega4_err_nonneg μ_prob (fun _ ↦ s₀) 0)]

/-- Deterministic initial suboptimality-plus-heterogeneity quantity `Δ_0` for `MoTEF` in the PŁ
regime at initial point `x₀`. -/
def motefPLInitDelta0 (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L fStar ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (globalObj f x₀ - fStar) +
    (motefPLConstB6 / (ρ * (n : ℝ) * L)) *
      ‖gradMatrix gradF (replicateCol x₀) - replicateCol (globalGrad gradF x₀)‖ ^ 2

/-- Defining formula for `motefPLInitDelta0`. -/
theorem motefPLInitDelta0_def (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L fStar ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    motefPLInitDelta0 f gradF L fStar ρ x₀ =
      (globalObj f x₀ - fStar) +
        (motefPLConstB6 / (ρ * (n : ℝ) * L)) *
          ‖gradMatrix gradF (replicateCol x₀) - replicateCol (globalGrad gradF x₀)‖ ^ 2 := by rfl

/-- When all client gradients agree with the global gradient at `x₀`, `motefPLInitDelta0` reduces
to `globalObj f x₀ - fStar`. -/
theorem motefPLInitDelta0_eq_sub_of_grad_eq (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L fStar ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (hgrad : ∀ i : Fin n, gradF i x₀ = globalGrad gradF x₀) :
    motefPLInitDelta0 f gradF L fStar ρ x₀ = globalObj f x₀ - fStar := by
  have hzero : gradMatrix gradF (replicateCol x₀) - replicateCol (globalGrad gradF x₀) = 0 := by
    rw [← ofCols_colVec (gradMatrix gradF (replicateCol x₀) - replicateCol (globalGrad gradF x₀))]
    ext j i; simp [hgrad i]
  rw [motefPLInitDelta0_def, hzero, norm_zero, sq, mul_zero, mul_zero, add_zero]

/-- Sharp bound on `motefPLStdLyapunov` at `t = 0` for `batchInitState B_init g_init x₀`. -/
theorem motefPLStdLyapunov_batchInitState_sharp_le {B_init : ℕ} [NeZero B_init] [NeZero n]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob]
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (fStar : ℝ) {L ρ τ σ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hInit : IsInitBatchGradOracle B_init gradF g_init μ_prob σ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    motefPLStdLyapunov f gradF L fStar ρ τ μ_prob (fun _ ↦ batchInitState B_init g_init x₀) 0 ≤
      motefPLInitDelta0 f gradF L fStar ρ x₀ +
        (motefPLConstB1 / (n : ℝ) + motefPLConstB2 * τ + motefPLConstB6 * τ / ρ) *
          (σ ^ 2 / (L * (B_init : ℝ))) := by
  let S0 : ℕ → Ω → MotefState d n := fun _ ↦ batchInitState B_init g_init x₀
  have h0 : ∀ ω, S0 0 ω = batchInitState B_init g_init x₀ ω := fun _ ↦ rfl
  have hn : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hB : 0 < (B_init : ℝ) := Nat.cast_pos.2 (NeZero.pos B_init)
  have hF0 : F_err f fStar μ_prob S0 0 = globalObj f x₀ - fStar := by
    simp [S0, F_err_def, integral_const]
  have hO1 := Omega1_err_batchInitState_zero (S := S0) B_init g_init x₀ μ_prob h0
  have hO2 := Omega2_err_batchInitState_zero (S := S0) B_init g_init x₀ μ_prob h0
  have hO3 := Omega3_err_batchInitState_zero (S := S0) B_init g_init x₀ μ_prob h0
  have hHat := hatG_err_batchInitState_le (S := S0) hInit x₀ h0
  have hTilde := tildeG_err_batchInitState_le (S := S0) hInit x₀ h0
  have hO4 := Omega4_err_batchInitState_le (S := S0) hInit x₀ h0
  have hm1 := mul_le_mul_of_nonneg_left hHat
    (div_nonneg (by norm_num [motefPLConstB1]) (by positivity) :
      0 ≤ motefPLConstB1 / ((n : ℝ) ^ 2 * L))
  have hm2 := mul_le_mul_of_nonneg_left hTilde
    (div_nonneg (mul_nonneg (by norm_num [motefPLConstB2]) hτ₀) (by positivity) :
      0 ≤ motefPLConstB2 * τ / ((n : ℝ) * L))
  have hm6 := mul_le_mul_of_nonneg_left hO4
    (div_nonneg (mul_nonneg (by norm_num [motefPLConstB6]) hτ₀) (by positivity) :
      0 ≤ motefPLConstB6 * τ / (ρ * (n : ℝ) * L))
  have hhet_le : (motefPLConstB6 * τ / (ρ * (n : ℝ) * L)) *
        ‖gradMatrix gradF (replicateCol x₀) - replicateCol (globalGrad gradF x₀)‖ ^ 2 ≤
      (motefPLConstB6 / (ρ * (n : ℝ) * L)) *
        ‖gradMatrix gradF (replicateCol x₀) - replicateCol (globalGrad gradF x₀)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hτ₁ (by norm_num [motefPLConstB6])).trans_eq (mul_one _))
      (by positivity)) (sq_nonneg _)
  have halg : (motefPLConstB1 / ((n : ℝ) ^ 2 * L)) * ((n : ℝ) * σ ^ 2 / (B_init : ℝ)) +
      (motefPLConstB2 * τ / ((n : ℝ) * L)) * ((n : ℝ) * σ ^ 2 / (B_init : ℝ)) +
      (motefPLConstB6 * τ / (ρ * (n : ℝ) * L)) *
        (‖gradMatrix gradF (replicateCol x₀) - replicateCol (globalGrad gradF x₀)‖ ^ 2 +
          (n : ℝ) * σ ^ 2 / (B_init : ℝ)) =
      (motefPLConstB6 * τ / (ρ * (n : ℝ) * L)) *
        ‖gradMatrix gradF (replicateCol x₀) - replicateCol (globalGrad gradF x₀)‖ ^ 2 +
        (motefPLConstB1 / (n : ℝ) + motefPLConstB2 * τ + motefPLConstB6 * τ / ρ) *
          (σ ^ 2 / (L * (B_init : ℝ))) := by field_simp [hn.ne', hL.ne', hρ.ne', hB.ne']; ring
  change motefPLStdLyapunov f gradF L fStar ρ τ μ_prob S0 0 ≤ _
  rw [motefPLStdLyapunov_def, motefLyapunov_def, motefPLInitDelta0_def, hF0, hO1, hO2, hO3]
  linarith [hm1, hm2, hm6, hhet_le, halg]

/-- Under the repaired initial batch condition `σ ^ 2 ≤ B_init * ρ * L * Δ_0`, the initial PŁ
Lyapunov functional at `τ = 1` satisfies `Φ^0 ≤ 3 * Δ_0`. -/
theorem motefPLStdLyapunov_batchInitState_le {B_init : ℕ} [NeZero B_init] [NeZero n]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob]
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L fStar ρ σ : ℝ} (hL : 0 < L) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hInit : IsInitBatchGradOracle B_init gradF g_init μ_prob σ)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hbatch : σ ^ 2 ≤ (B_init : ℝ) * ρ * L * motefPLInitDelta0 f gradF L fStar ρ x₀) :
    motefPLStdLyapunov f gradF L fStar ρ 1 μ_prob (fun _ ↦ batchInitState B_init g_init x₀) 0 ≤
      3 * motefPLInitDelta0 f gradF L fStar ρ x₀ := by
  have hsharp :=
    motefPLStdLyapunov_batchInitState_sharp_le f fStar hL hρ₀ zero_le_one le_rfl hInit x₀
  have hB : 0 < (B_init : ℝ) := Nat.cast_pos.2 (NeZero.pos B_init)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  let Δ₀ := motefPLInitDelta0 f gradF L fStar ρ x₀
  have hΔ_nn : 0 ≤ Δ₀ := nonneg_of_mul_nonneg_right ((sq_nonneg σ).trans hbatch) (by positivity)
  have hmul_eq : ρ * Δ₀ * (L * (B_init : ℝ)) = (B_init : ℝ) * ρ * L * Δ₀ := by ring
  have hdiv : σ ^ 2 / (L * (B_init : ℝ)) ≤ ρ * Δ₀ :=
    (div_le_iff₀ (by positivity)).2 (by linarith [hmul_eq])
  have hc1_le : motefPLConstB1 / (n : ℝ) ≤ motefPLConstB1 :=
    div_le_self (by norm_num [motefPLConstB1]) hn1
  have hfac_nn : 0 ≤ motefPLConstB1 / (n : ℝ) + motefPLConstB2 * 1 + motefPLConstB6 * 1 / ρ := by
    rw [motefPLConstB1_def, motefPLConstB2_def, motefPLConstB6_def]; positivity
  have hm := mul_le_mul_of_nonneg_left hdiv hfac_nn
  have hcoeff : (motefPLConstB1 / (n : ℝ) + motefPLConstB2 * 1 + motefPLConstB6 * 1 / ρ) * ρ ≤
      (motefPLConstB1 + motefPLConstB2) * ρ + motefPLConstB6 := by
    have heq : (motefPLConstB1 / (n : ℝ) + motefPLConstB2 * 1 + motefPLConstB6 * 1 / ρ) * ρ =
        (motefPLConstB1 / (n : ℝ) + motefPLConstB2) * ρ + motefPLConstB6 := by
      field_simp [hρ₀.ne']
    rw [heq]; nlinarith [hc1_le, hρ₀]
  have hprod := (mul_assoc _ ρ Δ₀).symm.trans_le (mul_le_mul_of_nonneg_right hcoeff hΔ_nn)
  have hnum : ((motefPLConstB1 + motefPLConstB2) * ρ + motefPLConstB6) * Δ₀ ≤ 2 * Δ₀ :=
    mul_le_mul_of_nonneg_right
      (by rw [motefPLConstB1_def, motefPLConstB2_def, motefPLConstB6_def]; linarith) hΔ_nn
  linarith

private lemma max_one_log_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    max 1 (Real.log a) ≤ max 1 (Real.log b) := by
  by_cases ha1 : a ≤ 1
  · exact (max_eq_left ((Real.log_nonpos ha ha1).trans zero_le_one)).trans_le (le_max_left 1 _)
  · push Not at ha1
    exact max_le (le_max_left 1 _) ((Real.log_le_log (by linarith) hab).trans (le_max_right 1 _))

private lemma pow_one_sub_mul_le_div_three {r Φ₀ ε : ℝ} {T : ℕ}
    (hr₀ : 0 < r) (hr₁ : r ≤ 1) (hΦ : 0 ≤ Φ₀) (hε : 0 < ε)
    (hT : max 1 (Real.log (3 * Φ₀ / ε)) / r ≤ (T : ℝ)) :
    (1 - r) ^ T * Φ₀ ≤ ε / 3 := by
  have h1r_nn : 0 ≤ 1 - r := sub_nonneg.2 hr₁
  by_cases hsmall : 3 * Φ₀ ≤ ε
  · linarith [mul_le_mul_of_nonneg_right (pow_le_one₀ h1r_nn (by linarith) : (1 - r) ^ T ≤ 1) hΦ]
  · push Not at hsmall
    have hΦ_pos : 0 < Φ₀ := by linarith
    have hexp1 : 1 - r ≤ Real.exp (-r) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-r)
    have hexpT : (1 - r) ^ T ≤ Real.exp (-(T : ℝ) * r) :=
      ((pow_le_pow_left₀ h1r_nn hexp1 T).trans_eq (Real.exp_nat_mul (-r) T).symm).trans_eq
        (by ring_nf)
    have hlog_le : Real.log (3 * Φ₀ / ε) ≤ (T : ℝ) * r :=
      (le_max_right 1 (Real.log (3 * Φ₀ / ε))).trans ((div_le_iff₀ hr₀).1 hT)
    have hexp_bound : Real.exp (-(T : ℝ) * r) ≤ ε / (3 * Φ₀) := by
      calc Real.exp (-(T : ℝ) * r) ≤ Real.exp (-Real.log (3 * Φ₀ / ε)) :=
            Real.exp_le_exp.2 (by linarith)
        _ = (Real.exp (Real.log (3 * Φ₀ / ε)))⁻¹ := Real.exp_neg _
        _ = (3 * Φ₀ / ε)⁻¹ := by rw [Real.exp_log (by positivity)]
        _ = ε / (3 * Φ₀) := inv_div _ _
    have hm := mul_le_mul_of_nonneg_right (hexpT.trans hexp_bound) hΦ_pos.le
    have hcancel : (ε / (3 * Φ₀)) * Φ₀ = ε / 3 := by field_simp [hΦ_pos.ne']
    linarith

private lemma inv_motefPLRateB_mul_optTau_le [NeZero n]
    {α ρ μ L σ ε : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hμ₀ : 0 < μ) (hL₀ : 0 < L) (hσ : 0 ≤ σ) (hε : 0 < ε) :
    1 / (motefPLRateB α ρ μ L * motefPLOptTau α ρ n μ L σ ε) ≤
      motefPLRateConst *
        (L * σ ^ 2 / (μ ^ 2 * (n : ℝ) * ε) +
          L * σ / (α * ρ ^ ((5 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2) * ε ^ ((1 : ℝ) / 2)) +
          L / (μ * α * ρ ^ 3)) := by
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  obtain ⟨hB, hC, hD⟩ := motefPLRateBCD_pos (n := n) hα₀ hρ₀ hμ₀ hL₀
  let B' := motefPLRateB α ρ μ L; let C := motefPLRateC α ρ n L; let D := motefPLRateD α ρ L
  let t1 := L * σ ^ 2 / (μ ^ 2 * (n : ℝ) * ε)
  let t2 := L * σ / (α * ρ ^ ((5 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2) * ε ^ ((1 : ℝ) / 2))
  let t3 := L / (μ * α * ρ ^ 3)
  have ht1_nn : 0 ≤ t1 := by dsimp [t1]; positivity
  have ht2_nn : 0 ≤ t2 := div_nonneg (mul_nonneg hL₀.le hσ)
    (mul_pos (mul_pos (mul_pos hα₀ (Real.rpow_pos_of_pos hρ₀ _)) (Real.rpow_pos_of_pos hμ₀ _))
      (Real.rpow_pos_of_pos hε _)).le
  have ht3_nn : 0 ≤ t3 := by dsimp [t3]; positivity
  have hc_pos : 0 < motefPLRateConst := by norm_num [motefPLRateConst]
  have h1B : 1 / (B' * 1) ≤ motefPLRateConst * (t1 + t2 + t3) := by
    have heq : 1 / (B' * 1) = motefPLRateConst * t3 := by
      dsimp [B', t3]; rw [motefPLRateB_def, motefPLConstCEta_def, motefPLRateConst_def]
      field_simp [hα₀.ne', hρ₀.ne', hμ₀.ne', hL₀.ne']
    rw [heq]; nlinarith
  rw [motefPLOptTau_def]; split_ifs with hσ0
  · exact h1B
  · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
    let τ₁ := B' * ε / (3 * C * σ ^ 2); let τ₂ := Real.sqrt (B' * ε / (3 * D * σ ^ 2))
    rcases le_total 1 (min τ₁ τ₂) with hmin1 | hmin1
    · rw [min_eq_left hmin1]; exact h1B
    · rw [min_eq_right hmin1]
      rcases le_total τ₁ τ₂ with h12 | h21
      · rw [min_eq_left h12]
        have heq : 1 / (B' * τ₁) = 3000 * t1 := by
          dsimp [τ₁, B', C, t1]; rw [motefPLRateB_def, motefPLRateC_def, motefPLConstCEta_def,
            motefPLConstCLmb_def, motefPLConstB1_def]
          field_simp [hα₀.ne', hρ₀.ne', hμ₀.ne', hL₀.ne', hn₀.ne', hε.ne', hσ_pos.ne']; ring
        rw [motefPLRateConst_def] at *; nlinarith
      · rw [min_eq_right h21]
        have hτ2_pos : 0 < τ₂ := Real.sqrt_pos.2 (by dsimp [B', D]; positivity)
        have hτ2_sq : τ₂ ^ 2 = B' * ε / (3 * D * σ ^ 2) :=
          Real.sq_sqrt (by dsimp [B', D]; positivity)
        have hr_pow : (ρ ^ ((5 : ℝ) / 2)) ^ 2 = ρ ^ 5 := by
          rw [← Real.rpow_mul_natCast hρ₀.le]; norm_num
        have hm_pow : (μ ^ ((3 : ℝ) / 2)) ^ 2 = μ ^ 3 := by
          rw [← Real.rpow_mul_natCast hμ₀.le]; norm_num
        have he_pow : (ε ^ ((1 : ℝ) / 2)) ^ 2 = ε := by
          rw [← Real.rpow_mul_natCast hε.le]; norm_num
        have hsq_le : (1 / (B' * τ₂)) ^ 2 ≤ (motefPLRateConst * t2) ^ 2 := by
          have hlhs : (1 / (B' * τ₂)) ^ 2 = 375000000 * (26 * α * ρ ^ 2 + 3 * ρ + 1200000) *
              (L ^ 2 * σ ^ 2 / (α ^ 2 * ρ ^ 5 * μ ^ 3 * ε)) := by
            rw [div_pow, one_pow, mul_pow, hτ2_sq]; dsimp [B', D]
            rw [motefPLRateB_def, motefPLRateD_def, motefPLConstCEta_def,
              motefPLConstCLmb_def, motefPLConstCGam_def, motefPLConstB2_def,
              motefPLConstB4_def, motefPLConstB6_def]
            field_simp [hα₀.ne', hρ₀.ne', hμ₀.ne', hL₀.ne', hε.ne', hσ_pos.ne']; ring
          have hrhs : (motefPLRateConst * t2) ^ 2 =
              motefPLRateConst ^ 2 * (L ^ 2 * σ ^ 2 / (α ^ 2 * ρ ^ 5 * μ ^ 3 * ε)) := by
            dsimp [t2]
            rw [mul_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, hr_pow, hm_pow, he_pow]
          rw [hlhs, hrhs]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have har2 : α * ρ ^ 2 ≤ 1 :=
            (mul_le_mul hα₁ (pow_le_one₀ hρ₀.le hρ₁) (sq_nonneg ρ) zero_le_one).trans_eq (one_mul 1)
          rw [motefPLRateConst_def]; linarith
        have hτ2_bound : 1 / (B' * τ₂) ≤ motefPLRateConst * t2 :=
          (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).1 hsq_le
        nlinarith

/-- General initial-state PŁ convergence of `MoTEF`: without requiring a large initial mini-batch
or an explicit `μ ≤ L` assumption, `𝔼[f(x̄^T) - f^*] ≤ ε` holds for the tuned stepsize multiplier
`motefPLOptTau`. -/
theorem motef_pl_convergence_general [NeZero n] {μ_prob : Measure Ω}
    [IsProbabilityMeasure μ_prob] {L μ α ρ σ ε : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W ρ)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {fStar : ℝ}
    (hL : IsLocalSmooth L f gradF)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (globalObj f) (globalGrad gradF))
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s₀ : Ω → MotefState d n}
    (hCh : IsAdaptedContractiveCompressor Ch μ_prob (DependsOnHistory s₀ Ch Cg g) α)
    (hCg : IsAdaptedContractiveCompressor Cg μ_prob (DependsOnPostGradHistory s₀ Ch Cg g) α)
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ_prob σ)
    (hs₀ : StateMemLp s₀ μ_prob) (hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M)
    (hH0 : ∀ ω, (s₀ ω).H = (s₀ ω).X) (hX0 : ∀ ω, (s₀ ω).X = replicateCol (avgCol (s₀ ω).X))
    (hε : 0 < ε) (T : ℕ)
    (hT : motefPLRateConst *
      max 1 (Real.log (3 * motefPLStdLyapunov f gradF L fStar ρ 1 μ_prob (fun _ ↦ s₀) 0 / ε)) *
      (L * σ ^ 2 / (μ ^ 2 * (n : ℝ) * ε) +
        L * σ / (α * ρ ^ ((5 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2) * ε ^ ((1 : ℝ) / 2)) +
        L / (μ * α * ρ ^ 3)) ≤ (T : ℝ)) :
    let τ := motefPLOptTau α ρ n μ L σ ε
    let γ := motefPLConstCGam * α * ρ
    let lmb := motefPLConstCLmb * α * ρ ^ 3 * τ
    let η := motefPLConstCEta * α * ρ ^ 3 * τ / L
    let S := motefIter γ η lmb W Ch Cg g s₀
    F_err f fStar μ_prob S T ≤ ε := by
  dsimp only
  let τ := motefPLOptTau α ρ n μ L σ ε; let γ := motefPLConstCGam * α * ρ
  let lmb := motefPLConstCLmb * α * ρ ^ 3 * τ; let η := motefPLConstCEta * α * ρ ^ 3 * τ / L
  let S := motefIter γ η lmb W Ch Cg g s₀
  by_cases hne : ∃ x : EuclideanSpace ℝ (Fin d), globalObj f x ≠ fStar
  · have hμL : μ ≤ L := hL.mu_le_L_of_isPolyakLojasiewicz hPL hne
    have hα₀ := hCh.alpha_pos; have hα₁ := hCh.alpha_le_one
    have hρ₀ := hW.rho_pos; have hρ₁ := hW.rho_le_one
    have hL₀ := hL.pos; have hμ₀ := hPL.pos; have hσ := hG.sigma_nonneg
    have hτ₀ : 0 < τ := motefPLOptTau_pos hα₀ hρ₀ hμ₀ hL₀ hσ hε
    have hτ₁ : τ ≤ 1 := motefPLOptTau_le_one α ρ n μ L σ ε
    obtain ⟨hB, hC, hD⟩ := motefPLRateBCD_pos (n := n) hα₀ hρ₀ hμ₀ hL₀
    have hunroll := motefPLStdLyapunov_iter_le hτ₀ hτ₁ hW hL hPL hμL hCh hCg hG hs₀ hinit T
    dsimp only at hunroll
    let Φ₀ := motefPLStdLyapunov f gradF L fStar ρ 1 μ_prob (fun _ ↦ s₀) 0
    have hΦ₀_nn : 0 ≤ Φ₀ :=
      motefPLStdLyapunov_nonneg gradF hPL.le_apply hL₀.le hρ₀.le zero_le_one μ_prob _ 0
    have hΦ_init : motefPLStdLyapunov f gradF L fStar ρ τ μ_prob S 0 ≤ Φ₀ := by
      rw [motefPLStdLyapunov_zero_eq]
      exact motefPLStdLyapunov_zero_le_at_one f gradF hL₀.le hρ₀.le hτ₁ μ_prob hH0 hX0
    let r := motefPLRateB α ρ μ L * τ
    have hr₀ : 0 < r := mul_pos hB hτ₀
    have hr₁ : r ≤ 1 := motefPLRateB_mul_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ hμ₀ hL₀ hμL
    have h1r_nn : 0 ≤ (1 - r) ^ T := pow_nonneg (sub_nonneg.2 hr₁) T
    have hterm1 : (1 - r) ^ T * motefPLStdLyapunov f gradF L fStar ρ τ μ_prob S 0 ≤ ε / 3 := by
      refine (mul_le_mul_of_nonneg_left hΦ_init h1r_nn).trans
        (pow_one_sub_mul_le_div_three hr₀ hr₁ hΦ₀_nn hε ?_)
      have hinv := inv_motefPLRateB_mul_optTau_le (n := n) hα₀ hα₁ hρ₀ hρ₁ hμ₀ hL₀ hσ hε
      have hm := mul_le_mul_of_nonneg_left hinv
        (zero_le_one.trans (le_max_left 1 (Real.log (3 * Φ₀ / ε))))
      have heq1 : max 1 (Real.log (3 * Φ₀ / ε)) * (1 / r) =
          max 1 (Real.log (3 * Φ₀ / ε)) / r := (div_eq_mul_one_div _ _).symm
      have heq2 : max 1 (Real.log (3 * Φ₀ / ε)) * (motefPLRateConst *
            (L * σ ^ 2 / (μ ^ 2 * (n : ℝ) * ε) +
              L * σ / (α * ρ ^ ((5 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2) * ε ^ ((1 : ℝ) / 2)) +
              L / (μ * α * ρ ^ 3))) =
          motefPLRateConst * max 1 (Real.log (3 * Φ₀ / ε)) *
            (L * σ ^ 2 / (μ ^ 2 * (n : ℝ) * ε) +
              L * σ / (α * ρ ^ ((5 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2) * ε ^ ((1 : ℝ) / 2)) +
              L / (μ * α * ρ ^ 3)) := by ring
      dsimp only [r, τ] at heq1 ⊢; linarith [hm, heq1, heq2, hT]
    have hterm23 :
        (motefPLRateC α ρ n L / motefPLRateB α ρ μ L) * τ * σ ^ 2 +
          (motefPLRateD α ρ L / motefPLRateB α ρ μ L) * τ ^ 2 * σ ^ 2 ≤ ε / 3 + ε / 3 := by
      dsimp only [τ]; rw [motefPLOptTau_def]; split_ifs with hσ0
      · subst hσ0; simp; linarith
      · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
        set τ_val := min 1
          (min (motefPLRateB α ρ μ L * ε / (3 * motefPLRateC α ρ n L * σ ^ 2))
            (Real.sqrt (motefPLRateB α ρ μ L * ε / (3 * motefPLRateD α ρ L * σ ^ 2))))
        have hτ_nn : 0 ≤ τ_val :=
          (lt_min zero_lt_one (lt_min (by positivity) (Real.sqrt_pos.2 (by positivity)))).le
        have hle1 : τ_val ≤ motefPLRateB α ρ μ L * ε / (3 * motefPLRateC α ρ n L * σ ^ 2) :=
          (min_le_right 1 _).trans (min_le_left _ _)
        have hle2_sq : τ_val ^ 2 ≤
            motefPLRateB α ρ μ L * ε / (3 * motefPLRateD α ρ L * σ ^ 2) :=
          (pow_le_pow_left₀ hτ_nn ((min_le_right 1 _).trans (min_le_right _ _)) 2).trans_eq
            (Real.sq_sqrt (by positivity))
        have hmC := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle1 (div_nonneg hC.le hB.le)) (sq_nonneg σ)
        have hmD := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle2_sq (div_nonneg hD.le hB.le)) (sq_nonneg σ)
        have heqC : (motefPLRateC α ρ n L / motefPLRateB α ρ μ L) *
            (motefPLRateB α ρ μ L * ε / (3 * motefPLRateC α ρ n L * σ ^ 2)) * σ ^ 2 = ε / 3 := by
          field_simp [hB.ne', hC.ne', hσ_pos.ne']
        have heqD : (motefPLRateD α ρ L / motefPLRateB α ρ μ L) *
            (motefPLRateB α ρ μ L * ε / (3 * motefPLRateD α ρ L * σ ^ 2)) * σ ^ 2 = ε / 3 := by
          field_simp [hB.ne', hD.ne', hσ_pos.ne']
        linarith
    have hF_le := F_err_le_motefPLStdLyapunov (fStar := fStar) f gradF hL₀.le hρ₀.le hτ₀.le
      μ_prob S T
    linarith [hF_le, hunroll, hterm1, hterm23]
  · push Not at hne
    have hzero : F_err f fStar μ_prob S T = 0 := by rw [F_err_def]; simp [hne]
    linarith

/-- Convergence of `MoTEF` in the `μ`-Polyak–Łojasiewicz setting from `batchInitState` under the
initial mini-batch variance condition `σ ^ 2 ≤ B_init * ρ * L * Δ_0`. -/
theorem motef_pl_convergence_batchInit {B_init : ℕ} [NeZero B_init] [NeZero n]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {L μ α ρ σ ε : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W ρ)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {fStar : ℝ}
    (hL : IsLocalSmooth L f gradF)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (globalObj f) (globalGrad gradF))
    {g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hInit : IsInitBatchGradOracle B_init gradF g_init μ_prob σ)
    (x₀ : EuclideanSpace ℝ (Fin d))
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hCh : IsAdaptedContractiveCompressor Ch μ_prob
      (DependsOnHistory (batchInitState B_init g_init x₀) Ch Cg g) α)
    (hCg : IsAdaptedContractiveCompressor Cg μ_prob
      (DependsOnPostGradHistory (batchInitState B_init g_init x₀) Ch Cg g) α)
    (hG : IsAdaptedStochasticGradOracle gradF
      (batchInitState B_init g_init x₀) Ch Cg g μ_prob σ)
    (hbatch : σ ^ 2 ≤ (B_init : ℝ) * ρ * L * motefPLInitDelta0 f gradF L fStar ρ x₀)
    (hε : 0 < ε) (T : ℕ)
    (hT : motefPLRateConst *
      max 1 (Real.log (9 * motefPLInitDelta0 f gradF L fStar ρ x₀ / ε)) *
      (L * σ ^ 2 / (μ ^ 2 * (n : ℝ) * ε) +
        L * σ / (α * ρ ^ ((5 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2) * ε ^ ((1 : ℝ) / 2)) +
        L / (μ * α * ρ ^ 3)) ≤ (T : ℝ)) :
    let τ := motefPLOptTau α ρ n μ L σ ε
    let γ := motefPLConstCGam * α * ρ
    let lmb := motefPLConstCLmb * α * ρ ^ 3 * τ
    let η := motefPLConstCEta * α * ρ ^ 3 * τ / L
    let S := motefIter γ η lmb W Ch Cg g (batchInitState B_init g_init x₀)
    F_err f fStar μ_prob S T ≤ ε := by
  let s₀ := batchInitState B_init g_init x₀
  have hα₀ := hCh.alpha_pos; have hρ₀ := hW.rho_pos; have hρ₁ := hW.rho_le_one
  have hL₀ := hL.pos; have hμ₀ := hPL.pos; have hσ := hG.sigma_nonneg
  have hs₀ := stateMemLp_batchInitState hInit x₀
  have hinit := avgCol_batchInitState_V_eq_M B_init g_init x₀
  have hH0 : ∀ ω, (s₀ ω).H = (s₀ ω).X := fun ω ↦ by simp [s₀]
  have hX0 : ∀ ω, (s₀ ω).X = replicateCol (avgCol (s₀ ω).X) := fun ω ↦ by simp [s₀]
  let Φ₀ := motefPLStdLyapunov f gradF L fStar ρ 1 μ_prob (fun _ ↦ s₀) 0
  let Δ₀ := motefPLInitDelta0 f gradF L fStar ρ x₀
  have hΦ₀_nn : 0 ≤ Φ₀ :=
    motefPLStdLyapunov_nonneg gradF hPL.le_apply hL₀.le hρ₀.le zero_le_one μ_prob _ 0
  have hΦ₀_le : Φ₀ ≤ 3 * Δ₀ := motefPLStdLyapunov_batchInitState_le f hL₀ hρ₀ hρ₁ hInit x₀ hbatch
  have hlog_le : max 1 (Real.log (3 * Φ₀ / ε)) ≤ max 1 (Real.log (9 * Δ₀ / ε)) :=
    max_one_log_mono (by positivity) (div_le_div_of_nonneg_right (by linarith) hε.le)
  have hterms_nn : 0 ≤ L * σ ^ 2 / (μ ^ 2 * (n : ℝ) * ε) +
      L * σ / (α * ρ ^ ((5 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2) * ε ^ ((1 : ℝ) / 2)) +
      L / (μ * α * ρ ^ 3) :=
    add_nonneg (add_nonneg (by positivity) (div_nonneg (mul_nonneg hL₀.le hσ)
      (mul_pos (mul_pos (mul_pos hα₀ (Real.rpow_pos_of_pos hρ₀ _)) (Real.rpow_pos_of_pos hμ₀ _))
        (Real.rpow_pos_of_pos hε _)).le)) (by positivity)
  have hT_gen : motefPLRateConst * max 1 (Real.log (3 * Φ₀ / ε)) *
      (L * σ ^ 2 / (μ ^ 2 * (n : ℝ) * ε) +
        L * σ / (α * ρ ^ ((5 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2) * ε ^ ((1 : ℝ) / 2)) +
        L / (μ * α * ρ ^ 3)) ≤ (T : ℝ) :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog_le (by norm_num [motefPLRateConst])) hterms_nn).trans hT
  exact motef_pl_convergence_general hW hL hPL hCh hCg hG hs₀ hinit hH0 hX0 hε T hT_gen

end PLConvergence

end Papers.arxiv_2405_20114
