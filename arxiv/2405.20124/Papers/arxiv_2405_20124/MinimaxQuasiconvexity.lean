module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Man-Chung Yue, Yves Rychener, Daniel Kuhn,
   Viet Anh Nguyen, "A Geometric Unification of Distributionally Robust Covariance Estimators:
   Shrinking the Spectrum by Inflating the Ambiguity Set", arXiv:2405.20124 (v1),
   https://arxiv.org/abs/2405.20124. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20124.Divergences

import PaperLib.Analysis.Matrix.WeightedGeometricMean
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Failure of Euclidean Quasiconvexity for Fisher--Rao and Inverse Stein Divergences

This module formalizes Appendix D.1 of `arXiv:2405.20124v1` under standard Lean axioms, proving
explicit $3 \times 3$ counterexamples showing that the Fisher--Rao and inverse Stein matrix
divergences fail to be quasiconvex on the positive semidefinite cone for any positive definite
nominal covariance matrix.

## Main declarations

- `Papers.arxiv_2405_20124.IsQuasiconvexPSD`: quasiconvexity on the positive semidefinite cone
  for extended-real matrix functions.
- `Papers.arxiv_2405_20124.example_not_quasiconvex_fisherRao`: explicit $3 \times 3$
  counterexample showing the Fisher--Rao divergence is not quasiconvex for any positive definite
  nominal matrix.
- `Papers.arxiv_2405_20124.example_not_quasiconvex_inverseStein`: explicit $3 \times 3$
  counterexample showing the inverse Stein divergence is not quasiconvex for any positive definite
  nominal matrix.

## Source correspondence

- `main.tex`, Appendix D.1:
  `IsQuasiconvexPSD`, `example_not_quasiconvex_fisherRao`, and
  `example_not_quasiconvex_inverseStein`.

## Formalization Notes

- In `Example` `\label{example:quasi-convex:inverse-stein}` (`main.tex:1403-1406`), the paper
  lists `4.0427`, `4.3020`, `4.3262` for $D_{\mathrm{IS}}(\Sigma_1, I_3)$,
  $D_{\mathrm{IS}}(\Sigma_2, I_3)$, and $D_{\mathrm{IS}}(\tfrac{1}{2}\Sigma_1 +
  \tfrac{1}{2}\Sigma_2, I_3)$, which omit the $\frac{1}{2}$ factor and equal $2 D_{\mathrm{IS}}$
  (`2.0213`, `2.1510`, `2.1631`). The strict quasiconvexity violation holds with exact values;
  `example_not_quasiconvex_inverseStein` proves the true inequality directly.
-/

public section

namespace Papers.arxiv_2405_20124

noncomputable section

open Finset Filter Set Topology
open scoped BigOperators Matrix MatrixOrder

/-- Quasiconvexity of an extended-real function `ψ` on the positive semidefinite cone `PSD^p`. -/
def IsQuasiconvexPSD {p : ℕ} (ψ : Matrix (Fin p) (Fin p) ℝ → WithTop ℝ) : Prop :=
  ∀ ⦃S₁ S₂ : Matrix (Fin p) (Fin p) ℝ⦄, S₁.PosSemidef → S₂.PosSemidef →
    ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
      ψ (t • S₁ + (1 - t) • S₂) ≤ max (ψ S₁) (ψ S₂)

theorem isQuasiconvexPSD_def {p : ℕ} (ψ : Matrix (Fin p) (Fin p) ℝ → WithTop ℝ) :
    IsQuasiconvexPSD ψ =
      (∀ ⦃S₁ S₂ : Matrix (Fin p) (Fin p) ℝ⦄, S₁.PosSemidef → S₂.PosSemidef →
        ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
          ψ (t • S₁ + (1 - t) • S₂) ≤ max (ψ S₁) (ψ S₂)) := by rfl

theorem isQuasiconvexPSD_iff {p : ℕ} {ψ : Matrix (Fin p) (Fin p) ℝ → WithTop ℝ} :
    IsQuasiconvexPSD ψ ↔
      ∀ ⦃S₁ S₂ : Matrix (Fin p) (Fin p) ℝ⦄, S₁.PosSemidef → S₂.PosSemidef →
        ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
          ψ (t • S₁ + (1 - t) • S₂) ≤ max (ψ S₁) (ψ S₂) := by rfl

section CounterexampleMatrices

private def symMat3 (a00 a01 a02 a11 a12 a22 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a01 | 1, 1 => a11 | 1, 2 => a12
    | 2, 0 => a02 | 2, 1 => a12 | 2, 2 => a22

private lemma symMat3_isHermitian (a00 a01 a02 a11 a12 a22 : ℝ) :
    (symMat3 a00 a01 a02 a11 a12 a22).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma charpoly_eval_eq_prod_eigAsc_fin_three {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsHermitian) (t : ℝ) :
    A.charpoly.eval t = (t - eigAsc hA 0) * (t - eigAsc hA 1) * (t - eigAsc hA 2) := by
  obtain ⟨V, hV, hspec⟩ := exists_orthogonal_spectral_asc hA
  have hcp : A.charpoly = (Matrix.diagonal (eigAsc hA)).charpoly := by
    conv_lhs => rw [hspec]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hV, Matrix.one_mul]
  rw [hcp, Matrix.charpoly_diagonal, Polynomial.eval_prod]
  simp only [Fin.prod_univ_three, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mul_assoc]

private lemma eigAsc_bracket_fin_three {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    {u₀ u₁ u₂ u₃ : ℝ} (hu01 : u₀ < u₁) (hu12 : u₁ < u₂) (hu23 : u₂ < u₃)
    (hp0 : A.charpoly.eval u₀ < 0) (hp1 : 0 < A.charpoly.eval u₁)
    (hp2 : A.charpoly.eval u₂ < 0) (hp3 : 0 < A.charpoly.eval u₃) :
    u₀ < eigAsc hA 0 ∧ eigAsc hA 0 < u₁ ∧ u₁ < eigAsc hA 1 ∧
      eigAsc hA 1 < u₂ ∧ u₂ < eigAsc hA 2 ∧ eigAsc hA 2 < u₃ := by
  set l₀ := eigAsc hA 0
  set l₁ := eigAsc hA 1
  set l₂ := eigAsc hA 2
  have hm01 : l₀ ≤ l₁ := monotone_eigAsc hA (by decide : (0 : Fin 3) ≤ 1)
  have hm12 : l₁ ≤ l₂ := monotone_eigAsc hA (by decide : (1 : Fin 3) ≤ 2)
  rw [charpoly_eval_eq_prod_eigAsc_fin_three hA] at hp0 hp1 hp2 hp3
  have h0 : u₀ < l₀ := by
    by_contra! hl₀
    rcases le_or_gt l₁ u₀ with hl₁ | hl₁
    · have hl₂ : l₂ < u₁ := by
        by_contra! hl₂
        have hp1_nonpos : (u₁ - l₀) * (u₁ - l₁) * (u₁ - l₂) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (sub_nonneg.mpr (by linarith)) (sub_nonneg.mpr (by linarith)))
            (sub_nonpos.mpr hl₂)
        linarith
      have hp2_nonneg : 0 ≤ (u₂ - l₀) * (u₂ - l₁) * (u₂ - l₂) :=
        mul_nonneg
          (mul_nonneg (sub_nonneg.mpr (by linarith)) (sub_nonneg.mpr (by linarith)))
          (sub_nonneg.mpr (by linarith))
      linarith
    · have hp0_nonneg : 0 ≤ (u₀ - l₀) * (u₀ - l₁) * (u₀ - l₂) :=
        mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl₀) (sub_nonpos.mpr hl₁.le))
          (sub_nonpos.mpr (by linarith))
      linarith
  have hu2_gt_l₁ : l₁ < u₂ := by
    by_contra! hl₁
    have hp2_nonneg : 0 ≤ (u₂ - l₀) * (u₂ - l₁) * (u₂ - l₂) := by
      rcases le_or_gt l₀ u₂ with hl₀ | hl₀
      · exact mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl₀) (sub_nonpos.mpr hl₁))
          (sub_nonpos.mpr (by linarith))
      · have hp1_neg : (u₁ - l₀) * (u₁ - l₁) * (u₁ - l₂) < 0 :=
          mul_neg_of_pos_of_neg
            (mul_pos_of_neg_of_neg (sub_neg.mpr (by linarith)) (sub_neg.mpr (by linarith)))
            (sub_neg.mpr (by linarith))
        linarith
    linarith
  have hu2_lt_l₂ : u₂ < l₂ := by
    by_contra! hl₂
    have hp2_nonneg : 0 ≤ (u₂ - l₀) * (u₂ - l₁) * (u₂ - l₂) :=
      mul_nonneg
        (mul_nonneg (sub_nonneg.mpr (by linarith)) (sub_nonneg.mpr hu2_gt_l₁.le))
        (sub_nonneg.mpr hl₂)
    linarith
  have hl₀_lt_u₁ : l₀ < u₁ := by
    by_contra! hl₀
    have hp1_nonpos : (u₁ - l₀) * (u₁ - l₁) * (u₁ - l₂) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl₀) (sub_nonpos.mpr (by linarith)))
        (sub_nonpos.mpr (by linarith))
    linarith
  have hu1_lt_l₁ : u₁ < l₁ := by
    by_contra! hl₁
    have hp1_nonpos : (u₁ - l₀) * (u₁ - l₁) * (u₁ - l₂) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (sub_nonneg.mpr hl₀_lt_u₁.le) (sub_nonneg.mpr hl₁))
        (sub_nonpos.mpr (by linarith))
    linarith
  have hl₂_lt_u₃ : l₂ < u₃ := by
    by_contra! hl₂
    have hp3_nonpos : (u₃ - l₀) * (u₃ - l₁) * (u₃ - l₂) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (sub_nonneg.mpr (by linarith)) (sub_nonneg.mpr (by linarith)))
        (sub_nonpos.mpr hl₂)
    linarith
  exact ⟨h0, hl₀_lt_u₁, hu1_lt_l₁, hu2_gt_l₁, hu2_lt_l₂, hl₂_lt_u₃⟩

private lemma log_lt_div_ten {a : ℝ} (ha : 0 < a) (k : ℕ)
    (hpow : a ^ 10 < (2718 / 1000 : ℝ) ^ k) : Real.log a < (k : ℝ) / 10 := by
  have he : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp : a ^ 10 < Real.exp (k : ℝ) := by
    have h1 : (2718 / 1000 : ℝ) ^ k ≤ Real.exp 1 ^ k :=
      pow_le_pow_left₀ (by norm_num) he.le k
    rw [← Real.exp_nat_mul, mul_one] at h1
    exact hpow.trans_le h1
  have hlog := Real.log_lt_log (pow_pos ha 10) hexp
  rw [Real.log_pow, Real.log_exp, Nat.cast_ofNat] at hlog
  linarith

private lemma div_ten_lt_log {a : ℝ} (k : ℕ)
    (hpow : (2719 / 1000 : ℝ) ^ k < a ^ 10) : (k : ℝ) / 10 < Real.log a := by
  have he : Real.exp 1 < (2719 / 1000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hexp : Real.exp (k : ℝ) < a ^ 10 := by
    have h1 : Real.exp 1 ^ k ≤ (2719 / 1000 : ℝ) ^ k :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he.le k
    rw [← Real.exp_nat_mul, mul_one] at h1
    exact h1.trans_lt hpow
  have hlog := Real.log_lt_log (Real.exp_pos _) hexp
  rw [Real.log_pow, Real.log_exp, Nat.cast_ofNat] at hlog
  linarith

private lemma log_sq_lt_of_interval {x u : ℝ} {k : ℕ} (hx1 : 1 ≤ x) (hxu : x ≤ u)
    (hpow : u ^ 10 < (2718 / 1000 : ℝ) ^ k) : Real.log x ^ 2 < ((k : ℝ) / 10) ^ 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hu0 : 0 < u := lt_of_lt_of_le hx0 hxu
  have h1 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h2 : Real.log x < (k : ℝ) / 10 :=
    (Real.log_le_log hx0 hxu).trans_lt (log_lt_div_ten hu0 k hpow)
  nlinarith

private lemma log_sq_lt_of_sub_one {x l : ℝ} {k : ℕ} (hl0 : 0 < l) (hlx : l ≤ x) (hx1 : x ≤ 1)
    (hpow : l⁻¹ ^ 10 < (2718 / 1000 : ℝ) ^ k) : Real.log x ^ 2 < ((k : ℝ) / 10) ^ 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le hl0 hlx
  have hneg : 0 ≤ -Real.log x := by linarith [Real.log_nonpos hx0.le hx1]
  have hlt : -Real.log x < (k : ℝ) / 10 := by
    rw [← Real.log_inv]
    exact (Real.log_le_log (inv_pos.mpr hx0) ((inv_le_inv₀ hx0 hl0).mpr hlx)).trans_lt
      (log_lt_div_ten (inv_pos.mpr hl0) k hpow)
  rw [← neg_sq]
  nlinarith

private lemma div_ten_sq_lt_log_sq {x l : ℝ} {k : ℕ} (hl1 : 1 ≤ l) (hlx : l ≤ x)
    (hpow : (2719 / 1000 : ℝ) ^ k < l ^ 10) : ((k : ℝ) / 10) ^ 2 < Real.log x ^ 2 := by
  have hl0 : 0 < l := lt_of_lt_of_le zero_lt_one hl1
  have hk0 : 0 ≤ (k : ℝ) / 10 := by positivity
  have hlt : (k : ℝ) / 10 < Real.log x :=
    (div_ten_lt_log k hpow).trans_le (Real.log_le_log hl0 hlx)
  nlinarith

private lemma matrixDiv_fisherRao_one_right {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) :
    matrixDiv .fisherRao A 1 =
      ((∑ i : Fin p, Real.log (eigAsc hA.1 i) ^ 2 : ℝ) : WithTop ℝ) := by
  obtain ⟨V, hV, hspec⟩ := exists_orthogonal_spectral_asc hA.1
  have hV1 : V * (1 : Matrix (Fin p) (Fin p) ℝ) * Vᵀ = 1 := by
    rw [Matrix.mul_one, (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV]
  calc matrixDiv .fisherRao A 1
      = matrixDiv .fisherRao (V * Matrix.diagonal (eigAsc hA.1) * Vᵀ) (V * 1 * Vᵀ) := by
        rw [← hspec, hV1]
    _ = matrixDiv .fisherRao (Matrix.diagonal (eigAsc hA.1)) 1 :=
        matrixDiv_conj_orthogonal .fisherRao _ _ hV
    _ = ∑ i : Fin p, genDiv .fisherRao (eigAsc hA.1 i) 1 := by
        rw [← Matrix.diagonal_one, matrixDiv_diagonal]
    _ = ((∑ i : Fin p, Real.log (eigAsc hA.1 i) ^ 2 : ℝ) : WithTop ℝ) := by
        rw [WithTop.coe_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [genDiv_fisherRao (eigAsc_posDef_pos hA i) zero_lt_one, div_one]

private lemma posDef_conj_self_of_posDef {p : ℕ} {S A : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hA : A.PosDef) : (S * A * S).PosDef := by
  have hSt : Sᴴ = S := hS.isHermitian.eq
  have hinj : Function.Injective (Sᴴ *ᵥ ·) := by
    rw [hSt]; exact Matrix.mulVec_injective_of_isUnit hS.isUnit
  simpa only [hSt] using hA.conjTranspose_mul_mul_same hinj

private lemma matrixDiv_fisherRao_conj_sqrt {p : ℕ} {Shat F : Matrix (Fin p) (Fin p) ℝ}
    (hShat : Shat.PosDef) (hF : F.PosDef) :
    matrixDiv .fisherRao (CFC.sqrt Shat * F * CFC.sqrt Shat) Shat =
      matrixDiv .fisherRao F 1 := by
  have hS : (CFC.sqrt Shat).PosDef := by
    rw [CFC.sqrt_eq_rpow]; exact hShat.rpow_posDef (1 / 2)
  have hSS : CFC.sqrt Shat * CFC.sqrt Shat = Shat :=
    CFC.sqrt_mul_sqrt_self Shat hShat.posSemidef.nonneg
  have hSt : (CFC.sqrt Shat)ᴴ = CFC.sqrt Shat := hS.isHermitian.eq
  have hSFS : (CFC.sqrt Shat * F * CFC.sqrt Shat).PosDef := posDef_conj_self_of_posDef hS hF
  rw [matrixDiv_fisherRao hSFS hShat, matrixDiv_fisherRao hF Matrix.PosDef.one]
  congr 1
  calc Matrix.forstnerDistSq Shat (CFC.sqrt Shat * F * CFC.sqrt Shat)
      = Matrix.forstnerDistSq (CFC.sqrt Shat * 1 * (CFC.sqrt Shat)ᴴ)
          (CFC.sqrt Shat * F * (CFC.sqrt Shat)ᴴ) := by rw [hSt, Matrix.mul_one, hSS]
    _ = Matrix.forstnerDistSq 1 F :=
        Matrix.forstnerDistSq_conj_of_isUnit Matrix.PosDef.one hF hS.isUnit

private lemma matrixDiv_inverseStein_conj_sqrt {p : ℕ} {Shat G : Matrix (Fin p) (Fin p) ℝ}
    (hShat : Shat.PosDef) (hG : G.PosDef) :
    matrixDiv .inverseStein (CFC.sqrt Shat * G * CFC.sqrt Shat) Shat =
      matrixDiv .inverseStein G 1 := by
  have hS : (CFC.sqrt Shat).PosDef := by
    rw [CFC.sqrt_eq_rpow]; exact hShat.rpow_posDef (1 / 2)
  have hSS : CFC.sqrt Shat * CFC.sqrt Shat = Shat :=
    CFC.sqrt_mul_sqrt_self Shat hShat.posSemidef.nonneg
  have hSGS : (CFC.sqrt Shat * G * CFC.sqrt Shat).PosDef := posDef_conj_self_of_posDef hS hG
  have hSu : IsUnit (CFC.sqrt Shat) := hS.isUnit
  have hSinv_l : (CFC.sqrt Shat)⁻¹ * CFC.sqrt Shat = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hSu)
  have hSinv_r : CFC.sqrt Shat * (CFC.sqrt Shat)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hSu)
  have htr : ((CFC.sqrt Shat * G * CFC.sqrt Shat)⁻¹ * Shat).trace = (G⁻¹ * 1).trace := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_one]
    calc ((CFC.sqrt Shat)⁻¹ * (G⁻¹ * (CFC.sqrt Shat)⁻¹) * Shat).trace
        = ((CFC.sqrt Shat)⁻¹ * (G⁻¹ * (CFC.sqrt Shat)⁻¹) *
            (CFC.sqrt Shat * CFC.sqrt Shat)).trace := by
          conv_lhs => arg 1; arg 2; rw [← hSS]
      _ = ((CFC.sqrt Shat)⁻¹ * G⁻¹ * ((CFC.sqrt Shat)⁻¹ * CFC.sqrt Shat) * CFC.sqrt Shat).trace :=
          by simp only [Matrix.mul_assoc]
      _ = ((CFC.sqrt Shat)⁻¹ * G⁻¹ * CFC.sqrt Shat).trace := by rw [hSinv_l, Matrix.mul_one]
      _ = (CFC.sqrt Shat * ((CFC.sqrt Shat)⁻¹ * G⁻¹)).trace := Matrix.trace_mul_comm _ _
      _ = G⁻¹.trace := by rw [← Matrix.mul_assoc, hSinv_r, Matrix.one_mul]
  have hdet : ((CFC.sqrt Shat * G * CFC.sqrt Shat) * Shat⁻¹).det = (G * 1⁻¹).det := by
    have hSdet : (CFC.sqrt Shat).det ^ 2 = Shat.det := by
      rw [sq, ← Matrix.det_mul, hSS]
    have h1inv : (1 : Matrix (Fin p) (Fin p) ℝ)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (Matrix.mul_one 1)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv, h1inv, Matrix.mul_one]
    calc (CFC.sqrt Shat).det * G.det * (CFC.sqrt Shat).det * Shat.det⁻¹
        = ((CFC.sqrt Shat).det ^ 2 * Shat.det⁻¹) * G.det := by ring
      _ = G.det := by rw [hSdet, mul_inv_cancel₀ hShat.det_pos.ne', one_mul]
  rw [matrixDiv_inverseStein hSGS hShat, matrixDiv_inverseStein hG Matrix.PosDef.one, htr, hdet]

private lemma inv_fin_three_eq {A B : Matrix (Fin 3) (Fin 3) ℝ} (hAB : A * B = 1) : A⁻¹ = B :=
  Matrix.inv_eq_right_inv hAB

private lemma eval_charpoly_fin_three (A : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    A.charpoly.eval t = (Matrix.scalar (Fin 3) t - A).det := Matrix.eval_charpoly A t

end CounterexampleMatrices

/-- The Fisher--Rao divergence `S ↦ matrixDiv .fisherRao S Shat` fails to be quasiconvex on
`PSD^3` for every `Shat.PosDef`. -/
theorem example_not_quasiconvex_fisherRao :
    ∀ Shat : Matrix (Fin 3) (Fin 3) ℝ, Shat.PosDef →
      ¬ IsQuasiconvexPSD (fun S ↦ matrixDiv .fisherRao S Shat) := by
  intro Shat hShat hqc
  let F₁ : Matrix (Fin 3) (Fin 3) ℝ := symMat3 33 (-5) (-10) 6 3 4
  let F₂ : Matrix (Fin 3) (Fin 3) ℝ := symMat3 6 (-4) 5 11 (-2) 18
  let Fm : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • F₁ + (1 - (1 / 2 : ℝ)) • F₂
  have hF₁_herm : F₁.IsHermitian := symMat3_isHermitian _ _ _ _ _ _
  have hF₂_herm : F₂.IsHermitian := symMat3_isHermitian _ _ _ _ _ _
  have hF₁_pd : F₁.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hF₁_herm fun z hz ↦ by
    have hid : z ⬝ᵥ F₁ *ᵥ z =
        (19 / 3 : ℝ) * z 0 ^ 2 + (15 / 4 : ℝ) * (z 1 + 2 / 3 * z 0) ^ 2 +
          (2 * z 2 + 3 / 2 * z 1 - 5 * z 0) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, F₁, symMat3, Matrix.of_apply]
      ring
    simp only [star_trivial]
    by_contra! hle
    have h0 : z 0 = 0 := by
      nlinarith [sq_nonneg (z 1 + 2 / 3 * z 0), sq_nonneg (2 * z 2 + 3 / 2 * z 1 - 5 * z 0)]
    have h1 : z 1 + 2 / 3 * z 0 = 0 := by
      nlinarith [sq_nonneg (z 0), sq_nonneg (2 * z 2 + 3 / 2 * z 1 - 5 * z 0)]
    have h2 : 2 * z 2 + 3 / 2 * z 1 - 5 * z 0 = 0 := by
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1 + 2 / 3 * z 0)]
    have hz1 : z 1 = 0 := by linarith
    have hz2 : z 2 = 0 := by linarith
    apply hz; ext i; fin_cases i <;> first | exact h0 | exact hz1 | exact hz2
  have hF₂_pd : F₂.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hF₂_herm fun z hz ↦ by
    have hid : z ⬝ᵥ F₂ *ᵥ z =
        6 * (z 0 - 2 / 3 * z 1 + 5 / 6 * z 2) ^ 2 +
          (25 / 3 : ℝ) * (z 1 + 4 / 25 * z 2) ^ 2 + (681 / 50 : ℝ) * z 2 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, F₂, symMat3, Matrix.of_apply]
      ring
    simp only [star_trivial]
    by_contra! hle
    have h2 : z 2 = 0 := by
      nlinarith [sq_nonneg (z 0 - 2 / 3 * z 1 + 5 / 6 * z 2), sq_nonneg (z 1 + 4 / 25 * z 2)]
    have h1 : z 1 + 4 / 25 * z 2 = 0 := by
      nlinarith [sq_nonneg (z 0 - 2 / 3 * z 1 + 5 / 6 * z 2), sq_nonneg (z 2)]
    have h0 : z 0 - 2 / 3 * z 1 + 5 / 6 * z 2 = 0 := by
      nlinarith [sq_nonneg (z 1 + 4 / 25 * z 2), sq_nonneg (z 2)]
    have hz1 : z 1 = 0 := by linarith
    have hz0 : z 0 = 0 := by linarith
    apply hz; ext i; fin_cases i <;> first | exact hz0 | exact hz1 | exact h2
  have hFm_pd : Fm.PosDef := (hF₁_pd.smul (by norm_num)).add (hF₂_pd.smul (by norm_num))
  have hcp1 : ∀ t : ℝ, F₁.charpoly.eval t = t ^ 3 - 43 * t ^ 2 + 220 * t - 95 := fun t ↦ by
    rw [eval_charpoly_fin_three, Matrix.det_fin_three]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, F₁, symMat3,
      Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  have hcp2 : ∀ t : ℝ, F₂.charpoly.eval t = t ^ 3 - 35 * t ^ 2 + 327 * t - 681 := fun t ↦ by
    rw [eval_charpoly_fin_three, Matrix.det_fin_three]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, F₂, symMat3,
      Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  have hcpm : ∀ t : ℝ, Fm.charpoly.eval t = t ^ 3 - 39 * t ^ 2 + 447 * t - 1553.75 := fun t ↦ by
    rw [eval_charpoly_fin_three, Matrix.det_fin_three]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fm,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, F₁, F₂, symMat3, Matrix.of_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  obtain ⟨hl1_0, hu1_0, hl1_1, hu1_1, hl1_2, hu1_2⟩ := eigAsc_bracket_fin_three hF₁_herm
    (u₀ := 47 / 100) (u₁ := 1) (u₂ := 54 / 10) (u₃ := 375 / 10)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [hcp1]; norm_num) (by rw [hcp1]; norm_num)
    (by rw [hcp1]; norm_num) (by rw [hcp1]; norm_num)
  obtain ⟨hl2_0, hu2_0, hl2_1, hu2_1, hl2_2, hu2_2⟩ := eigAsc_bracket_fin_three hF₂_herm
    (u₀ := 2) (u₁ := 3) (u₂ := 12) (u₃ := 21)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [hcp2]; norm_num) (by rw [hcp2]; norm_num)
    (by rw [hcp2]; norm_num) (by rw [hcp2]; norm_num)
  obtain ⟨hlm_0, _, hlm_1, _, hlm_2, _⟩ := eigAsc_bracket_fin_three hFm_pd.1
    (u₀ := 65 / 10) (u₁ := 10) (u₂ := 215 / 10) (u₃ := 22)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [hcpm]; norm_num) (by rw [hcpm]; norm_num)
    (by rw [hcpm]; norm_num) (by rw [hcpm]; norm_num)
  have hD1_lt : matrixDiv .fisherRao F₁ 1 < ((173 / 10 : ℝ) : WithTop ℝ) := by
    rw [matrixDiv_fisherRao_one_right hF₁_pd, WithTop.coe_lt_coe, Fin.sum_univ_three]
    have b0 := log_sq_lt_of_sub_one (by norm_num) hl1_0.le hu1_0.le (k := 8) (by norm_num)
    have b1 := log_sq_lt_of_interval hl1_1.le hu1_1.le (k := 17) (by norm_num)
    have b2 := log_sq_lt_of_interval (by linarith) hu1_2.le (k := 37) (by norm_num)
    norm_num at b0 b1 b2; linarith
  have hD2_lt : matrixDiv .fisherRao F₂ 1 < ((173 / 10 : ℝ) : WithTop ℝ) := by
    rw [matrixDiv_fisherRao_one_right hF₂_pd, WithTop.coe_lt_coe, Fin.sum_univ_three]
    have b0 := log_sq_lt_of_interval (by linarith) hu2_0.le (k := 11) (by norm_num)
    have b1 := log_sq_lt_of_interval (by linarith) hu2_1.le (k := 25) (by norm_num)
    have b2 := log_sq_lt_of_interval (by linarith) hu2_2.le (k := 31) (by norm_num)
    norm_num at b0 b1 b2; linarith
  have hDm_gt : ((175 / 10 : ℝ) : WithTop ℝ) < matrixDiv .fisherRao Fm 1 := by
    rw [matrixDiv_fisherRao_one_right hFm_pd, WithTop.coe_lt_coe, Fin.sum_univ_three]
    have b0 := div_ten_sq_lt_log_sq (by norm_num) hlm_0.le (k := 18) (by norm_num)
    have b1 := div_ten_sq_lt_log_sq (by norm_num) hlm_1.le (k := 23) (by norm_num)
    have b2 := div_ten_sq_lt_log_sq (by norm_num) hlm_2.le (k := 30) (by norm_num)
    norm_num at b0 b1 b2; linarith
  let S := CFC.sqrt Shat
  let F₁' := S * F₁ * S
  let F₂' := S * F₂ * S
  have hS_pd : S.PosDef := by
    change (CFC.sqrt Shat).PosDef; rw [CFC.sqrt_eq_rpow]; exact hShat.rpow_posDef (1 / 2)
  have hFm' : (1 / 2 : ℝ) • F₁' + (1 - (1 / 2 : ℝ)) • F₂' = S * Fm * S := by
    simp only [F₁', F₂', Fm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hqc_m := hqc (posDef_conj_self_of_posDef hS_pd hF₁_pd).posSemidef
    (posDef_conj_self_of_posDef hS_pd hF₂_pd).posSemidef (t := 1 / 2) (by constructor <;> norm_num)
  dsimp only at hqc_m
  rw [hFm'] at hqc_m
  dsimp only [F₁', F₂', S] at hqc_m
  rw [matrixDiv_fisherRao_conj_sqrt hShat hFm_pd,
    matrixDiv_fisherRao_conj_sqrt hShat hF₁_pd,
    matrixDiv_fisherRao_conj_sqrt hShat hF₂_pd] at hqc_m
  have hmax_lt : max (matrixDiv .fisherRao F₁ 1) (matrixDiv .fisherRao F₂ 1) <
      matrixDiv .fisherRao Fm 1 :=
    (max_lt hD1_lt hD2_lt).trans (lt_trans (WithTop.coe_lt_coe.mpr (by norm_num)) hDm_gt)
  exact not_le_of_gt hmax_lt hqc_m

/-- The inverse Stein divergence `S ↦ matrixDiv .inverseStein S Shat` fails to be quasiconvex on
`PSD^3` for every `Shat.PosDef`. -/
theorem example_not_quasiconvex_inverseStein :
    ∀ Shat : Matrix (Fin 3) (Fin 3) ℝ, Shat.PosDef →
      ¬ IsQuasiconvexPSD (fun S ↦ matrixDiv .inverseStein S Shat) := by
  intro Shat hShat hqc
  let G₁ : Matrix (Fin 3) (Fin 3) ℝ := symMat3 30 13 23 12 9 20
  let G₂ : Matrix (Fin 3) (Fin 3) ℝ := symMat3 27 13 23 10 14 30
  let Gm : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • G₁ + (1 - (1 / 2 : ℝ)) • G₂
  have hG₁_herm : G₁.IsHermitian := symMat3_isHermitian _ _ _ _ _ _
  have hG₂_herm : G₂.IsHermitian := symMat3_isHermitian _ _ _ _ _ _
  have hG₁_pd : G₁.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hG₁_herm fun z hz ↦ by
    have hid : z ⬝ᵥ G₁ *ᵥ z =
        30 * (z 0 + 13 / 30 * z 1 + 23 / 30 * z 2) ^ 2 +
          (191 / 30 : ℝ) * (z 1 - 29 / 191 * z 2) ^ 2 + (424 / 191 : ℝ) * z 2 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, G₁, symMat3, Matrix.of_apply]
      ring
    simp only [star_trivial]
    by_contra! hle
    have h2 : z 2 = 0 := by
      nlinarith [sq_nonneg (z 0 + 13 / 30 * z 1 + 23 / 30 * z 2),
        sq_nonneg (z 1 - 29 / 191 * z 2)]
    have h1 : z 1 - 29 / 191 * z 2 = 0 := by
      nlinarith [sq_nonneg (z 0 + 13 / 30 * z 1 + 23 / 30 * z 2), sq_nonneg (z 2)]
    have h0 : z 0 + 13 / 30 * z 1 + 23 / 30 * z 2 = 0 := by
      nlinarith [sq_nonneg (z 1 - 29 / 191 * z 2), sq_nonneg (z 2)]
    have hz1 : z 1 = 0 := by linarith
    have hz0 : z 0 = 0 := by linarith
    apply hz; ext i; fin_cases i <;> first | exact hz0 | exact hz1 | exact h2
  have hG₂_pd : G₂.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hG₂_herm fun z hz ↦ by
    have hid : z ⬝ᵥ G₂ *ᵥ z =
        27 * (z 0 + 13 / 27 * z 1 + 23 / 27 * z 2) ^ 2 +
          (101 / 27 : ℝ) * (z 1 + 79 / 101 * z 2) ^ 2 + (820 / 101 : ℝ) * z 2 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, G₂, symMat3, Matrix.of_apply]
      ring
    simp only [star_trivial]
    by_contra! hle
    have h2 : z 2 = 0 := by
      nlinarith [sq_nonneg (z 0 + 13 / 27 * z 1 + 23 / 27 * z 2),
        sq_nonneg (z 1 + 79 / 101 * z 2)]
    have h1 : z 1 + 79 / 101 * z 2 = 0 := by
      nlinarith [sq_nonneg (z 0 + 13 / 27 * z 1 + 23 / 27 * z 2), sq_nonneg (z 2)]
    have h0 : z 0 + 13 / 27 * z 1 + 23 / 27 * z 2 = 0 := by
      nlinarith [sq_nonneg (z 1 + 79 / 101 * z 2), sq_nonneg (z 2)]
    have hz1 : z 1 = 0 := by linarith
    have hz0 : z 0 = 0 := by linarith
    apply hz; ext i; fin_cases i <;> first | exact hz0 | exact hz1 | exact h2
  have hGm_pd : Gm.PosDef := (hG₁_pd.smul (by norm_num)).add (hG₂_pd.smul (by norm_num))
  have hdet1 : G₁.det = 424 := by
    rw [Matrix.det_fin_three]; simp [G₁, symMat3]; norm_num
  have hdet2 : G₂.det = 820 := by
    rw [Matrix.det_fin_three]; simp [G₂, symMat3]; norm_num
  have hdetm : Gm.det = 7211 / 8 := by
    rw [Matrix.det_fin_three]
    simp only [Gm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, G₁, G₂, symMat3,
      Matrix.of_apply]; norm_num
  let N₁ : Matrix (Fin 3) (Fin 3) ℝ := (1 / 424 : ℝ) • symMat3 159 (-53) (-159) 71 29 191
  let N₂ : Matrix (Fin 3) (Fin 3) ℝ := (1 / 820 : ℝ) • symMat3 104 (-68) (-48) 281 (-79) 101
  let Nm : Matrix (Fin 3) (Fin 3) ℝ :=
    (1 / 7211 : ℝ) • symMat3 1142 (-484) (-828) 1468 (-230) 1156
  have hG₁_inv : G₁⁻¹ = N₁ := inv_fin_three_eq <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [G₁, N₁, symMat3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hG₂_inv : G₂⁻¹ = N₂ := inv_fin_three_eq <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [G₂, N₂, symMat3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hGm_inv : Gm⁻¹ = Nm := inv_fin_three_eq <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Gm, G₁, G₂, Nm, symMat3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have htr1 : G₁⁻¹.trace = 421 / 424 := by
    rw [hG₁_inv, Matrix.trace, Fin.sum_univ_three]; simp [N₁, symMat3]; norm_num
  have htr2 : G₂⁻¹.trace = 243 / 410 := by
    rw [hG₂_inv, Matrix.trace, Fin.sum_univ_three]; simp [N₂, symMat3]; norm_num
  have htrm : Gm⁻¹.trace = 3766 / 7211 := by
    rw [hGm_inv, Matrix.trace, Fin.sum_univ_three]; simp [Nm, symMat3]; norm_num
  have hlt1 : matrixDiv .inverseStein G₁ 1 < matrixDiv .inverseStein Gm 1 := by
    rw [matrixDiv_inverseStein_of_posDef hG₁_pd Matrix.PosDef.one,
      matrixDiv_inverseStein_of_posDef hGm_pd Matrix.PosDef.one, WithTop.coe_lt_coe,
      Matrix.mul_one, Matrix.mul_one, Matrix.det_one, Real.log_one, sub_zero,
      htr1, htrm, hdet1, hdetm]
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 424 / (7211 / 8))
    rw [Real.log_div (by norm_num) (by norm_num)] at hlog
    linarith
  have hlt2 : matrixDiv .inverseStein G₂ 1 < matrixDiv .inverseStein Gm 1 := by
    rw [matrixDiv_inverseStein_of_posDef hG₂_pd Matrix.PosDef.one,
      matrixDiv_inverseStein_of_posDef hGm_pd Matrix.PosDef.one, WithTop.coe_lt_coe,
      Matrix.mul_one, Matrix.mul_one, Matrix.det_one, Real.log_one, sub_zero,
      htr2, htrm, hdet2, hdetm]
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 820 / (7211 / 8))
    rw [Real.log_div (by norm_num) (by norm_num)] at hlog
    linarith
  let S := CFC.sqrt Shat
  let G₁' := S * G₁ * S
  let G₂' := S * G₂ * S
  have hS_pd : S.PosDef := by
    change (CFC.sqrt Shat).PosDef; rw [CFC.sqrt_eq_rpow]; exact hShat.rpow_posDef (1 / 2)
  have hGm' : (1 / 2 : ℝ) • G₁' + (1 - (1 / 2 : ℝ)) • G₂' = S * Gm * S := by
    simp only [G₁', G₂', Gm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hqc_m := hqc (posDef_conj_self_of_posDef hS_pd hG₁_pd).posSemidef
    (posDef_conj_self_of_posDef hS_pd hG₂_pd).posSemidef (t := 1 / 2) (by constructor <;> norm_num)
  dsimp only at hqc_m
  rw [hGm'] at hqc_m
  dsimp only [G₁', G₂', S] at hqc_m
  rw [matrixDiv_inverseStein_conj_sqrt hShat hGm_pd,
    matrixDiv_inverseStein_conj_sqrt hShat hG₁_pd,
    matrixDiv_inverseStein_conj_sqrt hShat hG₂_pd] at hqc_m
  exact not_le_of_gt (max_lt hlt1 hlt2) hqc_m

end

end Papers.arxiv_2405_20124
