module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v1), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2410_15187.AsympCov
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Independence.InfinitePi

/-!
# Null Bispectrum Linearity Test Setup and Rademacher Counterexample (`arXiv:2410.15187v1`)

Formalizes the bispectral linearity-test (BLT) objects from Section 4 of `arXiv:2410.15187v1`
under standard Lean axioms: `bltFreqGrid`, `bltPsi`, `bltWeight` (`\eqref{eq:linparam-def}`) with
regularity and `O(T⁻¹)` discretization rates, null-hypothesis vanishing
`polyspectralMean_bltWeight_eq_zero`, `bltStat` (`\eqref{eq:blt-stat}`) and `bltCovMatrix`
(`\eqref{cvblt}`) with reality and symmetry properties, and the Rademacher white-noise
counterexample (`rademacherWhiteNoise_counterexample`).
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Matrix

/-! ### 1. BLT Frequency Grid, Transfer Denominator, and Weight Regularity -/
section BLTWeights

/-- Nonzero frequency index grid `{(j, k) ∈ {0, ..., M}^2 : (j, k) ≠ (0, 0)}` of size
`(M + 1)^2 - 1`. -/
def bltFreqGrid (M : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (0 : ℤ) (M : ℤ) ×ˢ Finset.Icc (0 : ℤ) (M : ℤ)).erase (0, 0)

theorem bltFreqGrid_def (M : ℕ) :
    bltFreqGrid M = (Finset.Icc (0 : ℤ) (M : ℤ) ×ˢ Finset.Icc (0 : ℤ) (M : ℤ)).erase (0, 0) :=
  rfl

@[simp] theorem mem_bltFreqGrid_iff {M : ℕ} {v : ℤ × ℤ} :
    v ∈ bltFreqGrid M ↔ (0 ≤ v.1 ∧ v.1 ≤ (M : ℤ)) ∧ (0 ≤ v.2 ∧ v.2 ≤ (M : ℤ)) ∧ v ≠ (0, 0) := by
  simp only [bltFreqGrid_def, mem_erase, mem_product, Finset.mem_Icc, ne_eq]; tauto

@[simp] theorem card_bltFreqGrid (M : ℕ) : (bltFreqGrid M).card = (M + 1) ^ 2 - 1 := by
  have hmem : (0, 0) ∈ Finset.Icc (0 : ℤ) (M : ℤ) ×ˢ Finset.Icc (0 : ℤ) (M : ℤ) :=
    mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  rw [bltFreqGrid_def, card_erase_of_mem hmem, card_product, Int.card_Icc,
    show ((M : ℤ) + 1 - 0).toNat = M + 1 by omega, ← sq]

theorem ne_zero_of_mem_bltFreqGrid {M : ℕ} {v : ℤ × ℤ} (hv : v ∈ bltFreqGrid M) : v ≠ (0, 0) :=
  (mem_bltFreqGrid_iff.mp hv).2.2

/-- Bispectral transfer factor `Ψ(θ₀, θ₁) = ψ(e^{-iθ₀}) ψ(e^{-iθ₁}) ψ(e^{i(θ₀+θ₁)})`. -/
noncomputable def bltPsi (ψ : ℤ → ℝ) (θ : Fin 2 → ℝ) : ℂ :=
  filterTransferFun ψ (θ 0) * filterTransferFun ψ (θ 1) * filterTransferFun ψ (-(θ 0 + θ 1))

theorem bltPsi_def (ψ : ℤ → ℝ) :
    bltPsi ψ = fun θ : Fin 2 → ℝ ↦
      filterTransferFun ψ (θ 0) * filterTransferFun ψ (θ 1) *
        filterTransferFun ψ (-(θ 0 + θ 1)) := rfl

theorem bltPsi_apply (ψ : ℤ → ℝ) (θ : Fin 2 → ℝ) :
    bltPsi ψ θ =
      filterTransferFun ψ (θ 0) * filterTransferFun ψ (θ 1) *
        filterTransferFun ψ (-(θ 0 + θ 1)) := rfl

@[simp, grind =] theorem conj_bltPsi (ψ : ℤ → ℝ) (θ : Fin 2 → ℝ) :
    conj (bltPsi ψ θ) = bltPsi ψ (-θ) := by
  simp only [bltPsi_apply, map_mul, conj_filterTransferFun, Pi.neg_apply, neg_add, neg_neg]

theorem bltPsi_ne_zero {ψ : ℤ → ℝ} (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0)
    (θ : Fin 2 → ℝ) : bltPsi ψ θ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (hψ_ne _) (hψ_ne _)) (hψ_ne _)

theorem continuous_bltPsi {ψ : ℤ → ℝ} (hψ : Summable fun n : ℤ ↦ |ψ n|) :
    Continuous (bltPsi ψ) := by
  have hc := continuous_filterTransferFun hψ
  rw [bltPsi_def]
  exact ((hc.comp (continuous_apply 0)).mul (hc.comp (continuous_apply 1))).mul
    (hc.comp ((continuous_apply 0).add (continuous_apply 1)).neg)

/-- BLT bispectral weight `g_{j,k}(θ) = exp(i(j θ₀ + k θ₁)) / Ψ(θ)` (`\eqref{eq:linparam-def}`).
-/
noncomputable def bltWeight (ψ : ℤ → ℝ) (j k : ℤ) (θ : Fin 2 → ℝ) : ℂ :=
  cexp (I * ((j : ℂ) * (θ 0 : ℂ) + (k : ℂ) * (θ 1 : ℂ))) / bltPsi ψ θ

theorem bltWeight_def (ψ : ℤ → ℝ) (j k : ℤ) :
    bltWeight ψ j k = fun θ : Fin 2 → ℝ ↦
      cexp (I * ((j : ℂ) * (θ 0 : ℂ) + (k : ℂ) * (θ 1 : ℂ))) / bltPsi ψ θ := rfl

theorem bltWeight_apply (ψ : ℤ → ℝ) (j k : ℤ) (θ : Fin 2 → ℝ) :
    bltWeight ψ j k θ =
      cexp (I * ((j : ℂ) * (θ 0 : ℂ) + (k : ℂ) * (θ 1 : ℂ))) / bltPsi ψ θ := rfl

theorem continuous_bltWeight {ψ : ℤ → ℝ} (hψ : Summable fun n : ℤ ↦ |ψ n|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0) (j k : ℤ) :
    Continuous (bltWeight ψ j k) := by
  rw [bltWeight_def]; refine Continuous.div ?_ (continuous_bltPsi hψ) (bltPsi_ne_zero hψ_ne)
  fun_prop

theorem isHermitianWeight_bltWeight (ψ : ℤ → ℝ) (j k : ℤ) :
    IsHermitianWeight (bltWeight ψ j k) := by
  rw [isHermitianWeight_def]; intro θ
  rw [bltWeight_apply, bltWeight_apply, map_div₀, conj_bltPsi, neg_neg, ← Complex.exp_conj]
  congr 2
  simp only [Pi.neg_apply, ofReal_neg, map_mul, map_neg, conj_I, map_add, map_intCast,
    conj_ofReal]
  ring

theorem isBoundedOnTorus_bltWeight {ψ : ℤ → ℝ} (hψ : Summable fun n : ℤ ↦ |ψ n|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0) (j k : ℤ) :
    IsBoundedOnTorus (bltWeight ψ j k) := by
  rw [isBoundedOnTorus_def]
  have hcp : IsCompact (torusBox 2) := by
    rw [torusBox_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨B, hB⟩ := (hcp.image (continuous_bltWeight hψ hψ_ne j k).norm).bddAbove
  exact ⟨B, fun θ hθ ↦ hB ⟨θ, hθ, rfl⟩⟩

theorem isAEContinuousOnTorus_bltWeight {ψ : ℤ → ℝ} (hψ : Summable fun n : ℤ ↦ |ψ n|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0) (j k : ℤ) :
    IsAEContinuousOnTorus (bltWeight ψ j k) :=
  IsAEContinuousOnTorus.of_continuous (continuous_bltWeight hψ hψ_ne j k)

private lemma norm_cexp_I_sub_le (u v : ℝ) :
    ‖cexp (I * (u : ℂ)) - cexp (I * (v : ℂ))‖ ≤ |u - v| := by
  let d : ℝ := (u - v) / 2
  have hsin : cexp (I * (d : ℂ)) - cexp (-I * (d : ℂ)) = 2 * I * (Real.sin d : ℂ) := by
    rw [show I * (d : ℂ) = (d : ℂ) * I by ring,
      show -I * (d : ℂ) = ((-d : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, exp_mul_I]
    simp only [ofReal_neg, cos_neg, sin_neg, ofReal_sin]; ring
  rw [show cexp (I * (u : ℂ)) - cexp (I * (v : ℂ)) =
        cexp (I * ((v + d : ℝ) : ℂ)) * (2 * I * (Real.sin d : ℂ)) by
      rw [← hsin, mul_sub, ← exp_add, ← exp_add]
      congr 1 <;> (congr 1; dsimp [d]; push_cast; ring),
    norm_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, norm_ofNat, norm_I,
    mul_one, norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)).trans_eq
    (by dsimp [d]; rw [abs_div, Nat.abs_ofNat]; ring)

private lemma norm_filterTransferFun_sub_le {ψ : ℤ → ℝ}
    (hψ1 : Summable fun n : ℤ ↦ |(n : ℝ)| * |ψ n|) (u v : ℝ) :
    ‖filterTransferFun ψ u - filterTransferFun ψ v‖ ≤
      (∑' n : ℤ, |(n : ℝ)| * |ψ n|) * |u - v| := by
  have hψ := summable_abs_of_summable_int_abs_mul hψ1
  have hnorm (x : ℝ) (n : ℤ) : ‖(ψ n : ℂ) * cexp (-I * (n : ℂ) * (x : ℂ))‖ = |ψ n| := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, show -I * (n : ℂ) * (x : ℂ) =
      ((-(n : ℝ) * x : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, mul_one]
  have hterm (x : ℝ) : Summable fun n : ℤ ↦ (ψ n : ℂ) * cexp (-I * (n : ℂ) * (x : ℂ)) :=
    Summable.of_norm (by simpa only [hnorm x] using hψ)
  rw [filterTransferFun_def, filterTransferFun_def, ← (hterm u).tsum_sub (hterm v)]
  have hpt (n : ℤ) : ‖(ψ n : ℂ) * cexp (-I * (n : ℂ) * (u : ℂ)) -
        (ψ n : ℂ) * cexp (-I * (n : ℂ) * (v : ℂ))‖ ≤ (|(n : ℝ)| * |ψ n|) * |u - v| := by
    rw [← mul_sub, norm_mul, norm_real, Real.norm_eq_abs,
      show -I * (n : ℂ) * (u : ℂ) = I * ((-(n : ℝ) * u : ℝ) : ℂ) by push_cast; ring,
      show -I * (n : ℂ) * (v : ℂ) = I * ((-(n : ℝ) * v : ℝ) : ℂ) by push_cast; ring]
    refine (mul_le_mul_of_nonneg_left (norm_cexp_I_sub_le _ _) (abs_nonneg _)).trans_eq ?_
    rw [show -(n : ℝ) * u - -(n : ℝ) * v = -((n : ℝ) * (u - v)) by ring, abs_neg, abs_mul]; ring
  exact ((norm_tsum_le_tsum_norm ((hterm u).sub (hterm v)).norm).trans
    (Summable.tsum_le_tsum hpt ((hterm u).sub (hterm v)).norm
      (hψ1.mul_right |u - v|))).trans_eq tsum_mul_right

theorem hasDiscretizationRate_bltWeight {ψ : ℤ → ℝ}
    (hψ1 : Summable fun n : ℤ ↦ |(n : ℝ)| * |ψ n|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0) (j k : ℤ) :
    HasDiscretizationRate (bltWeight ψ j k) := by
  have hψ := summable_abs_of_summable_int_abs_mul hψ1
  have hcp : IsCompact (torusBox 2) := by
    rw [torusBox_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨θ₀, _, hθ₀_min⟩ := hcp.exists_isMinOn
    ⟨0, fun _ _ ↦ ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩⟩
    (continuous_bltPsi hψ).norm.continuousOn
  let δ := ‖bltPsi ψ θ₀‖; let C₀ := ∑' n : ℤ, |ψ n|; let C₁ := ∑' n : ℤ, |(n : ℝ)| * |ψ n|
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (bltPsi_ne_zero hψ_ne θ₀)
  have hC₀_nn : 0 ≤ C₀ := tsum_nonneg fun _ ↦ abs_nonneg _
  have hC₁_nn : 0 ≤ C₁ := tsum_nonneg fun _ ↦ by positivity
  have hden_bdd (θ : Fin 2 → ℝ) : ‖bltPsi ψ θ‖ ≤ C₀ ^ 3 := by
    rw [bltPsi_apply, norm_mul, norm_mul]
    exact (mul_le_mul (mul_le_mul (norm_filterTransferFun_le hψ _)
      (norm_filterTransferFun_le hψ _) (norm_nonneg _) hC₀_nn)
      (norm_filterTransferFun_le hψ _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  let Lden := 2 * C₀ ^ 2 * C₁; let Lnum := max |(j : ℝ)| |(k : ℝ)|
  have hden_lip (x y : Fin 2 → ℝ) :
      ‖bltPsi ψ x - bltPsi ψ y‖ ≤ Lden * ∑ i : Fin 2, |x i - y i| := by
    let a₀ := filterTransferFun ψ (x 0); let a₁ := filterTransferFun ψ (x 1)
    let a₂ := filterTransferFun ψ (-(x 0 + x 1))
    let b₀ := filterTransferFun ψ (y 0); let b₁ := filterTransferFun ψ (y 1)
    let b₂ := filterTransferFun ψ (-(y 0 + y 1))
    have hsplit : bltPsi ψ x - bltPsi ψ y =
        (a₀ - b₀) * (a₁ * a₂) + b₀ * (a₁ - b₁) * a₂ + (b₀ * b₁) * (a₂ - b₂) := by
      simp only [bltPsi_apply]; ring
    have hd2 : ‖a₂ - b₂‖ ≤ C₁ * (|x 0 - y 0| + |x 1 - y 1|) := by
      refine (norm_filterTransferFun_sub_le hψ1 _ _).trans (mul_le_mul_of_nonneg_left ?_ hC₁_nn)
      rw [show -(x 0 + x 1) - -(y 0 + y 1) = -((x 0 - y 0) + (x 1 - y 1)) by ring, abs_neg]
      exact abs_add_le _ _
    have ht1 := mul_le_mul (norm_filterTransferFun_sub_le hψ1 (x 0) (y 0))
      (mul_le_mul (norm_filterTransferFun_le hψ (x 1))
        (norm_filterTransferFun_le hψ (-(x 0 + x 1))) (norm_nonneg _) hC₀_nn)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hC₁_nn (abs_nonneg _))
    have ht2 := mul_le_mul (mul_le_mul (norm_filterTransferFun_le hψ (y 0))
        (norm_filterTransferFun_sub_le hψ1 (x 1) (y 1)) (norm_nonneg _) hC₀_nn)
      (norm_filterTransferFun_le hψ (-(x 0 + x 1))) (norm_nonneg _) (by positivity)
    have ht3 := mul_le_mul (mul_le_mul (norm_filterTransferFun_le hψ (y 0))
        (norm_filterTransferFun_le hψ (y 1)) (norm_nonneg _) hC₀_nn)
      hd2 (norm_nonneg _) (mul_nonneg hC₀_nn hC₀_nn)
    rw [hsplit, Fin.sum_univ_two]; simp only [← norm_mul] at ht1 ht2 ht3
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by dsimp [Lden]; ring))
  have hnum_lip (x y : Fin 2 → ℝ) :
      ‖cexp (I * ((j : ℂ) * (x 0 : ℂ) + (k : ℂ) * (x 1 : ℂ))) -
        cexp (I * ((j : ℂ) * (y 0 : ℂ) + (k : ℂ) * (y 1 : ℂ)))‖ ≤
        Lnum * ∑ i : Fin 2, |x i - y i| := by
    rw [show (j : ℂ) * (x 0 : ℂ) + (k : ℂ) * (x 1 : ℂ) = (((j : ℝ) * x 0 + (k : ℝ) * x 1 : ℝ) :
        ℂ) by push_cast; ring, show (j : ℂ) * (y 0 : ℂ) + (k : ℂ) * (y 1 : ℂ) =
        (((j : ℝ) * y 0 + (k : ℝ) * y 1 : ℝ) : ℂ) by push_cast; ring]
    refine (norm_cexp_I_sub_le _ _).trans ?_
    rw [show ((j : ℝ) * x 0 + (k : ℝ) * x 1) - ((j : ℝ) * y 0 + (k : ℝ) * y 1) =
        (j : ℝ) * (x 0 - y 0) + (k : ℝ) * (x 1 - y 1) by ring, Fin.sum_univ_two, mul_add]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hLnum : 0 ≤ Lnum := le_max_of_le_left (abs_nonneg _)
  have hLden : 0 ≤ Lden := by dsimp [Lden]; positivity
  let L := (Lnum * C₀ ^ 3 + Lden) / δ ^ 2
  refine (hasDiscretizationRate_of_lipschitz (B := 1 / δ) (L := L) (by dsimp [L]; positivity)
    (fun x hx ↦ ?_) (fun x y hx hy ↦ ?_)).2.2
  · rw [bltWeight_apply, norm_div, show I * ((j : ℂ) * (x 0 : ℂ) + (k : ℂ) * (x 1 : ℂ)) =
        (((j : ℝ) * x 0 + (k : ℝ) * x 1 : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
    exact div_le_div_of_nonneg_left zero_le_one hδ_pos (hθ₀_min hx)
  · let nx := cexp (I * ((j : ℂ) * (x 0 : ℂ) + (k : ℂ) * (x 1 : ℂ)))
    let ny := cexp (I * ((j : ℂ) * (y 0 : ℂ) + (k : ℂ) * (y 1 : ℂ)))
    rw [bltWeight_apply, bltWeight_apply, show nx / bltPsi ψ x - ny / bltPsi ψ y =
        ((nx - ny) * bltPsi ψ y + ny * (bltPsi ψ y - bltPsi ψ x)) / (bltPsi ψ x * bltPsi ψ y) by
      field_simp [bltPsi_ne_zero hψ_ne x, bltPsi_ne_zero hψ_ne y]; ring, norm_div, norm_mul]
    have hny : ‖ny‖ = 1 := by
      dsimp [ny]; rw [show I * ((j : ℂ) * (y 0 : ℂ) + (k : ℂ) * (y 1 : ℂ)) =
        (((j : ℝ) * y 0 + (k : ℝ) * y 1 : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
    have hnum_le : ‖(nx - ny) * bltPsi ψ y + ny * (bltPsi ψ y - bltPsi ψ x)‖ ≤
        (Lnum * C₀ ^ 3 + Lden) * ∑ i : Fin 2, |x i - y i| := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hny, one_mul, norm_sub_rev (bltPsi ψ y) (bltPsi ψ x)]
      exact (add_le_add (mul_le_mul (hnum_lip x y) (hden_bdd y) (norm_nonneg _) (by positivity))
        (hden_lip x y)).trans_eq (by ring)
    exact (div_le_div_of_nonneg_right hnum_le (by positivity)).trans
      ((div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ_pos)
        (by rw [sq]; exact mul_le_mul (hθ₀_min hx) (hθ₀_min hy) hδ_pos.le (norm_nonneg _))).trans_eq
        (by dsimp [L]; ring))

end BLTWeights

/-! ### 2. Null-Hypothesis Vanishing of BLT Polyspectral Means -/
section NullVanishing

private lemma setIntegral_torusBox_cexp_linear_ite {d : ℕ} (c : Fin d → ℤ) :
    ∫ θ in torusBox d, cexp (I * ∑ i : Fin d, (c i : ℂ) * (θ i : ℂ)) ∂(torusMeasure d) =
      if c = 0 then ((2 * Real.pi) ^ d : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc; simp [Complex.real_smul, torusMeasure_torusBox_real]
  · rw [ite_eq_right hc]
    have hint1 (m : ℤ) : ∫ x in Icc (-Real.pi) Real.pi, cexp (I * (m : ℂ) * (x : ℂ)) =
        if m = 0 then (2 * Real.pi : ℂ) else 0 := by
      by_cases hm : m = 0
      · subst hm
        simp [Real.volume_real_Icc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]; ring
      · rw [ite_eq_right hm, ← setIntegral_congr_set Ioc_ae_eq_Icc,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
        let c₀ : ℂ := I * (m : ℂ)
        have hc₀ : c₀ ≠ 0 := mul_ne_zero I_ne_zero (Int.cast_ne_zero.mpr hm)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun x : ℝ ↦ cexp (c₀ * (x : ℂ)))
            (fun x _ ↦ by simpa [div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ hc₀] using
              (((ofRealCLM.hasDerivAt (x := x)).const_mul c₀).cexp).div_const c₀)
            ((by fun_prop : Continuous fun x : ℝ ↦ cexp (c₀ * (x : ℂ))).intervalIntegrable _ _),
          show cexp (c₀ * (Real.pi : ℂ)) = cexp (c₀ * ((-Real.pi : ℝ) : ℂ)) by
            rw [show c₀ * (Real.pi : ℂ) = c₀ * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * I)
              by dsimp [c₀]; push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I, mul_one],
          sub_self]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
    have hi₀' : c i₀ ≠ 0 := hi₀
    rw [torusMeasure_def, torusBox_def, Measure.restrict_pi_pi (fun _ ↦ volume) _,
      show (fun θ : Fin d → ℝ ↦ cexp (I * ∑ i : Fin d, (c i : ℂ) * (θ i : ℂ))) =
        fun θ ↦ ∏ i : Fin d, cexp (I * (c i : ℂ) * (θ i : ℂ)) from funext fun θ ↦ by
          rw [mul_sum, exp_sum]; exact prod_congr rfl fun _ _ ↦ by ring_nf,
      integral_fintype_prod_eq_prod (f := fun i (x : ℝ) ↦ cexp (I * (c i : ℂ) * (x : ℂ)))]
    exact prod_eq_zero (mem_univ i₀) (by rw [hint1 (c i₀), ite_eq_right hi₀'])

/-- Under `H₀: X_t = ψ(B)ε_t` with nonvanishing transfer function, the BLT polyspectral mean
`M_{g_{j,k}}(f_2)` vanishes for every `(j, k) ≠ (0, 0)` (`\eqref{eq:linparam-def}`). -/
theorem polyspectralMean_bltWeight_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ψ : ℤ → ℝ} {ε : ℤ → Ω → ℝ}
    (hε : IsTwoSidedIID ε P) (hεLp : MemLp (ε 0) 3 P)
    (hψ : Summable fun n : ℤ ↦ |ψ n|) (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0)
    {j k : ℤ} (hjk : (j, k) ≠ (0, 0)) :
    polyspectralMean (twoSidedLinearProcess ψ ε) P (bltWeight ψ j k) = 0 := by
  rw [polyspectralMean_def]
  have heq (θ : Fin 2 → ℝ) :
      polyspectralDensity (twoSidedLinearProcess ψ ε) P θ * bltWeight ψ j k θ =
        (diagCumulant 3 (ε 0) P : ℂ) * cexp (I * ((j : ℂ) * (θ 0 : ℂ) + (k : ℂ) * (θ 1 : ℂ))) := by
    rw [polyspectralDensity_twoSidedLinearProcess hε (by simpa using hεLp) hψ θ,
      Fin.sum_univ_two, Fin.prod_univ_two, bltWeight_apply, bltPsi_apply,
      show (2 + 1 : ℕ) = 3 from rfl, mul_div_assoc', div_eq_iff]
    · ring
    · rw [← bltPsi_apply]; exact bltPsi_ne_zero hψ_ne θ
  simp_rw [heq, integral_const_mul]
  let c : Fin 2 → ℤ := ![j, k]
  have hc : c ≠ 0 := fun h0 ↦ hjk (Prod.ext (congrFun h0 0) (congrFun h0 1))
  have hint := setIntegral_torusBox_cexp_linear_ite c; rw [ite_eq_right hc] at hint
  rw [show (∫ θ in torusBox 2,
      cexp (I * ((j : ℂ) * (θ 0 : ℂ) + (k : ℂ) * (θ 1 : ℂ))) ∂(torusMeasure 2)) = 0 by
    simpa [c, Fin.sum_univ_two] using hint, mul_zero]

theorem polyspectralMean_bltWeight_eq_zero_of_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ψ : ℤ → ℝ} {ε : ℤ → Ω → ℝ}
    (hε : IsTwoSidedIID ε P) (hεLp : MemLp (ε 0) 3 P)
    (hψ : Summable fun n : ℤ ↦ |ψ n|) (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0)
    {M : ℕ} {v : ℤ × ℤ} (hv : v ∈ bltFreqGrid M) :
    polyspectralMean (twoSidedLinearProcess ψ ε) P (bltWeight ψ v.1 v.2) = 0 :=
  polyspectralMean_bltWeight_eq_zero hε hεLp hψ hψ_ne (ne_zero_of_mem_bltFreqGrid hv)

end NullVanishing

/-! ### 3. BLT Test Statistic and Covariance Matrix (`bltStat`, `bltCovMatrix`) -/
section BLTStatisticAndCovariance

/-- Bispectral linearity-test statistic `\mathcal{T}_{BLT}` (`\eqref{eq:blt-stat}`). -/
noncomputable def bltStat {Ω : Type*} [MeasurableSpace Ω] (M T : ℕ)
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (ψ : ℤ → ℝ) (ω : Ω) : ℝ :=
  ∑ v ∈ bltFreqGrid M, (T : ℝ) * ‖polyspectralMeanEst T X (bltWeight ψ v.1 v.2) ω‖ ^ 2 /
    asympVar X P (bltWeight ψ v.1 v.2)

theorem bltStat_def {Ω : Type*} [MeasurableSpace Ω] (M T : ℕ)
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (ψ : ℤ → ℝ) :
    bltStat M T X P ψ = fun ω ↦ ∑ v ∈ bltFreqGrid M,
      (T : ℝ) * ‖polyspectralMeanEst T X (bltWeight ψ v.1 v.2) ω‖ ^ 2 /
        asympVar X P (bltWeight ψ v.1 v.2) := rfl

theorem bltStat_apply {Ω : Type*} [MeasurableSpace Ω] (M T : ℕ)
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (ψ : ℤ → ℝ) (ω : Ω) :
    bltStat M T X P ψ ω = ∑ v ∈ bltFreqGrid M,
      (T : ℝ) * ‖polyspectralMeanEst T X (bltWeight ψ v.1 v.2) ω‖ ^ 2 /
        asympVar X P (bltWeight ψ v.1 v.2) := rfl

theorem bltStat_nonneg {Ω : Type*} [MeasurableSpace Ω] (M T : ℕ)
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (ψ : ℤ → ℝ)
    (hvar : ∀ v ∈ bltFreqGrid M, 0 ≤ asympVar X P (bltWeight ψ v.1 v.2)) (ω : Ω) :
    0 ≤ bltStat M T X P ψ ω := by
  rw [bltStat_apply]
  exact sum_nonneg fun v hv ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (hvar v hv)

/-- Normalized asymptotic covariance matrix `\mathbb{CV}_{BLT}^{(M)}` (`\eqref{cvblt}`). -/
noncomputable def bltCovMatrix {Ω : Type*} [MeasurableSpace Ω] (M : ℕ)
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (ψ : ℤ → ℝ) :
    Matrix (bltFreqGrid M) (bltFreqGrid M) ℝ :=
  Matrix.of fun u v ↦
    (asympCov X P (bltWeight ψ u.1.1 u.1.2) (bltWeight ψ v.1.1 v.1.2)).re /
      Real.sqrt (asympVar X P (bltWeight ψ u.1.1 u.1.2) *
        asympVar X P (bltWeight ψ v.1.1 v.1.2))

theorem bltCovMatrix_def {Ω : Type*} [MeasurableSpace Ω] (M : ℕ)
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (ψ : ℤ → ℝ) :
    bltCovMatrix M X P ψ = Matrix.of fun u v ↦
      (asympCov X P (bltWeight ψ u.1.1 u.1.2) (bltWeight ψ v.1.1 v.1.2)).re /
        Real.sqrt (asympVar X P (bltWeight ψ u.1.1 u.1.2) *
          asympVar X P (bltWeight ψ v.1.1 v.1.2)) := rfl

theorem bltCovMatrix_apply {Ω : Type*} [MeasurableSpace Ω] (M : ℕ)
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (ψ : ℤ → ℝ) (u v : bltFreqGrid M) :
    bltCovMatrix M X P ψ u v =
      (asympCov X P (bltWeight ψ u.1.1 u.1.2) (bltWeight ψ v.1.1 v.1.2)).re /
        Real.sqrt (asympVar X P (bltWeight ψ u.1.1 u.1.2) *
          asympVar X P (bltWeight ψ v.1.1 v.1.2)) := rfl

theorem diag_bltCovMatrix_eq_one {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {ψ : ℤ → ℝ} (v : bltFreqGrid M)
    (hv : 0 < asympVar X P (bltWeight ψ v.1.1 v.1.2)) :
    bltCovMatrix M X P ψ v v = 1 := by
  rw [bltCovMatrix_apply, ← asympVar_def, Real.sqrt_mul_self hv.le, div_self hv.ne']

theorem bltCovMatrix_apply_eq_ite {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {ψ : ℤ → ℝ}
    (hvar : ∀ v ∈ bltFreqGrid M, 0 < asympVar X P (bltWeight ψ v.1 v.2))
    (u v : bltFreqGrid M) :
    bltCovMatrix M X P ψ u v =
      if u = v then 1
      else (asympCov X P (bltWeight ψ u.1.1 u.1.2) (bltWeight ψ v.1.1 v.1.2)).re /
        Real.sqrt (asympVar X P (bltWeight ψ u.1.1 u.1.2) *
          asympVar X P (bltWeight ψ v.1.1 v.1.2)) := by
  split_ifs with huv
  · subst huv; exact diag_bltCovMatrix_eq_one u (hvar u.1 u.2)
  · rfl

private lemma neg_mem_angularFourierGrid_odd {T : ℕ} (hT : 1 ≤ T) (hodd : Odd T)
    {θ : ℝ} (hθ : θ ∈ angularFourierGrid T) : -θ ∈ angularFourierGrid T := by
  obtain ⟨hIoc, ℓ, rfl⟩ := (mem_angularFourierGrid_iff hT).mp hθ
  have hne : angularFourierFreq T ℓ ≠ Real.pi := fun hEq ↦ by
    have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [angularFourierFreq_def, div_eq_iff hT_ne] at hEq
    have h2l : (2 : ℤ) * ℓ = (T : ℤ) := Int.cast_injective (α := ℝ) <| by
      push_cast; exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    obtain ⟨k, rfl⟩ := hodd; omega
  exact (mem_angularFourierGrid_iff hT).mpr
    ⟨⟨by linarith [lt_of_le_of_ne hIoc.2 hne], by linarith [hIoc.1]⟩,
      -ℓ, (angularFourierFreq_neg T ℓ).symm⟩

private lemma blockFreqVec_neg {m k₁ k₂ : ℕ}
    (A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ) (B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ)
    (j : Fin m) (θ : Fin k₁ → ℝ) (ω : Fin k₂ → ℝ) :
    blockFreqVec A B j (-θ) (-ω) = -blockFreqVec A B j θ ω := by
  ext i; rw [blockFreqVec_def, Pi.neg_apply, blockFreqVec_def]
  rcases h : ((pairRowBlock A B j).equivFin.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1
      with c | d <;> simp [h, zeroSumAugment_neg]

private lemma tendsto_asympCov_riemannSum {m k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (hm : 1 ≤ m) (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (hh : ∀ r : ℕ, 1 ≤ r → r ≤ k₁ + k₂ + 1 → HasCumulantFirstMoment r X P)
    {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ} {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ}
    (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B)
    {g₁ : (Fin k₁ → ℝ) → ℂ} {g₂ : (Fin k₂ → ℝ) → ℂ}
    (hb₁ : IsBoundedOnTorus g₁) (hc₁ : IsAEContinuousOnTorus g₁)
    (hb₂ : IsBoundedOnTorus g₂) (hc₂ : IsAEContinuousOnTorus g₂) :
    Tendsto (fun T : ℕ ↦ ((2 * Real.pi / (T : ℝ)) ^ (k₁ + 1 - m + k₂) : ℂ) *
      ∑ p ∈ ((Fintype.piFinset fun _ : Fin k₁ ↦ angularFourierGrid T) ×ˢ
          (Fintype.piFinset fun _ : Fin k₂ ↦ angularFourierGrid T)).filter
          (fun p ↦ IsModRowCongruent A B p.1 p.2),
        blockPolyspectrumProd X P A B p.1 p.2 * g₁ p.1 * conj (g₂ p.2)) atTop
      (𝓝 (∫ z in torusBox (k₁ + 1 - m + k₂),
        g₁ (constrainedTheta hm hA B z) * conj (g₂ (constrainedOmega z)) *
          blockPolyspectrumProd X P A B (constrainedTheta hm hA B z) (constrainedOmega z)
        ∂(torusMeasure (k₁ + 1 - m + k₂)))) := by
  let Bf : ℝ := ∏ j : Fin m, cumulantZeroNorm ((pairRowBlock A B j).card - 1) X P
  obtain ⟨B₁, _, hB₁⟩ := hb₁.exists_nonneg; obtain ⟨B₂, _, hB₂⟩ := hb₂.exists_nonneg
  have h := tendsto_constrainedGrid_riemannSum hm hA hB (blockPolyspectrumProd X P A B)
    g₁ (fun ω ↦ conj (g₂ ω)) (B₁ := B₁) (B₂ := B₂) (BF := Bf)
    (fun θ ω _ _ ↦ norm_blockPolyspectrumProd_le hh A B hA hB θ ω)
    (fun θ hθ ↦ hB₁ θ fun j _ ↦ hθ j) (fun ω hω ↦ by simpa using hB₂ ω fun s _ ↦ hω s)
    (continuous_blockPolyspectrumProd hh A B hA hB)
    (by simpa [torusMeasure_def, torusBox_def] using (isAEContinuousOnTorus_def g₁).mp hc₁)
    (by simpa [torusMeasure_def, torusBox_def] using
      (isAEContinuousOnTorus_def (fun ω ↦ conj (g₂ ω))).mp hc₂.conj)
  have heq : (∫ z in Set.pi Set.univ (fun _ ↦ Icc (-Real.pi) Real.pi),
        blockPolyspectrumProd X P A B (constrainedTheta hm hA B z) (constrainedOmega z) *
          g₁ (constrainedTheta hm hA B z) * conj (g₂ (constrainedOmega z))
        ∂(Measure.pi fun _ ↦ (volume : Measure ℝ))) =
      ∫ z in torusBox (k₁ + 1 - m + k₂),
        g₁ (constrainedTheta hm hA B z) * conj (g₂ (constrainedOmega z)) *
          blockPolyspectrumProd X P A B (constrainedTheta hm hA B z) (constrainedOmega z)
        ∂(torusMeasure (k₁ + 1 - m + k₂)) := by
    rw [torusBox_def, torusMeasure_def]
    exact setIntegral_congr_fun (MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Icc)
      fun z _ ↦ by ring
  exact heq ▸ h

private lemma asympCov_im_eq_zero_of_isHermitian {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (hh : ∀ r : ℕ, 1 ≤ r → r ≤ k₁ + k₂ + 1 → HasCumulantFirstMoment r X P)
    {g₁ : (Fin k₁ → ℝ) → ℂ} {g₂ : (Fin k₂ → ℝ) → ℂ}
    (hg₁ : IsHermitianWeight g₁) (hg₂ : IsHermitianWeight g₂)
    (hb₁ : IsBoundedOnTorus g₁) (hc₁ : IsAEContinuousOnTorus g₁)
    (hb₂ : IsBoundedOnTorus g₂) (hc₂ : IsAEContinuousOnTorus g₂) :
    (asympCov X P g₁ g₂).im = 0 := by
  rw [← Complex.conj_eq_iff_im, asympCov_def, map_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  split_ifs with hm
  · rw [asympCovLayer_def, map_mul, Complex.conj_ofReal]; simp_rw [map_sum]; congr 1
    refine sum_congr rfl fun A hA ↦ sum_congr rfl fun B hB ↦ ?_
    have hAb := mem_validPartitionMatrices.mp hA; have hBb := mem_validPartitionMatrices.mp hB
    simp only [hAb, ↓reduceDIte]
    let d := k₁ + 1 - m + k₂
    let S (T : ℕ) : ℂ := ((2 * Real.pi / (T : ℝ)) ^ d : ℂ) *
      ∑ p ∈ ((Fintype.piFinset fun _ : Fin k₁ ↦ angularFourierGrid T) ×ˢ
          (Fintype.piFinset fun _ : Fin k₂ ↦ angularFourierGrid T)).filter
          (fun p ↦ IsModRowCongruent A B p.1 p.2),
        blockPolyspectrumProd X P A B p.1 p.2 * g₁ p.1 * conj (g₂ p.2)
    have hlim_odd : Tendsto (fun n : ℕ ↦ S (2 * n + 1)) atTop
        (𝓝 (∫ z in torusBox d, g₁ (constrainedTheta hm hAb B z) * conj (g₂ (constrainedOmega z)) *
          blockPolyspectrumProd X P A B (constrainedTheta hm hAb B z) (constrainedOmega z)
          ∂(torusMeasure d))) :=
      (tendsto_asympCov_riemannSum hm X P hh hAb hBb hb₁ hc₁ hb₂ hc₂).comp
        (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩)
    have hS_real (n : ℕ) : conj (S (2 * n + 1)) = S (2 * n + 1) := by
      let T := 2 * n + 1
      have hT : 1 ≤ T := by omega
      have hodd : Odd T := ⟨n, rfl⟩
      dsimp only [S]
      rw [map_mul, show conj ((2 * Real.pi / (T : ℝ)) ^ d : ℂ) = ((2 * Real.pi / (T : ℝ)) ^ d : ℂ)
        by simp [map_ofNat], map_sum]
      congr 1
      have hmem : ∀ p ∈ ((Fintype.piFinset fun _ : Fin k₁ ↦ angularFourierGrid T) ×ˢ
          (Fintype.piFinset fun _ : Fin k₂ ↦ angularFourierGrid T)).filter
          (fun p ↦ IsModRowCongruent A B p.1 p.2),
          (-p.1, -p.2) ∈ ((Fintype.piFinset fun _ : Fin k₁ ↦ angularFourierGrid T) ×ˢ
          (Fintype.piFinset fun _ : Fin k₂ ↦ angularFourierGrid T)).filter
          (fun p ↦ IsModRowCongruent A B p.1 p.2) := fun p hp ↦ by
        obtain ⟨hpG, hcong⟩ := mem_filter.mp hp; obtain ⟨hp1, hp2⟩ := mem_product.mp hpG
        refine mem_filter.mpr ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
            neg_mem_angularFourierGrid_odd hT hodd (Fintype.mem_piFinset.mp hp1 j),
          Fintype.mem_piFinset.mpr fun s ↦
            neg_mem_angularFourierGrid_odd hT hodd (Fintype.mem_piFinset.mp hp2 s)⟩,
          fun i ↦ ?_⟩
        obtain ⟨q, hq⟩ := hcong i
        exact ⟨-q, by simp only [zeroSumAugment_neg, Pi.neg_apply, mul_neg, sum_neg_distrib,
          neg_sub_neg]; push_cast; linarith⟩
      refine Finset.sum_nbij (fun p ↦ (-p.1, -p.2)) hmem
        (fun _ _ _ _ h ↦ Prod.ext (neg_injective (congrArg Prod.fst h))
          (neg_injective (congrArg Prod.snd h)))
        (fun p hp ↦ ⟨(-p.1, -p.2), mem_coe.mpr (hmem p hp), by ext <;> simp⟩) (fun p _ ↦ ?_)
      simp only [map_mul, Complex.conj_conj, hg₁.neg_eq_conj, hg₂.neg_eq_conj]; congr 2
      rw [blockPolyspectrumProd_def, blockPolyspectrumProd_def, map_prod]
      exact prod_congr rfl fun j _ ↦ by rw [conj_polyspectralDensity, blockFreqVec_neg]
    exact tendsto_nhds_unique ((Complex.continuous_conj.continuousAt.tendsto.comp hlim_odd).congr
      hS_real) hlim_odd
  · simp

private lemma polyspectralDensity_cast {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (hk : k₁ = k₂)
    (u : Fin k₁ → ℝ) (v : Fin k₂ → ℝ) (huv : ∀ i : Fin k₁, u i = v (Fin.cast hk i)) :
    polyspectralDensity X P u = polyspectralDensity X P v := by
  subst hk; exact congrArg _ (funext huv)

private lemma asympCov_conj_symm_of_bounded {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (hX : IsMomentStationaryUpTo (k₁ + k₂ + 2) X P)
    (hh : ∀ r : ℕ, 1 ≤ r → r ≤ k₁ + k₂ + 1 → HasCumulantFirstMoment r X P)
    {g₁ : (Fin k₁ → ℝ) → ℂ} {g₂ : (Fin k₂ → ℝ) → ℂ}
    (hb₁ : IsBoundedOnTorus g₁) (hc₁ : IsAEContinuousOnTorus g₁)
    (hb₂ : IsBoundedOnTorus g₂) (hc₂ : IsAEContinuousOnTorus g₂) :
    conj (asympCov X P g₁ g₂) = asympCov X P g₂ g₁ := by
  rw [asympCov_def, asympCov_def, map_sum, min_comm]
  refine sum_congr rfl fun m _ ↦ ?_
  split_ifs with hm
  · rw [asympCovLayer_def, asympCovLayer_def, map_mul, Complex.conj_ofReal]
    simp_rw [map_sum]; congr 1; rw [Finset.sum_comm]
    refine sum_congr rfl fun B hB ↦ sum_congr rfl fun A hA ↦ ?_
    have hAb := mem_validPartitionMatrices.mp hA; have hBb := mem_validPartitionMatrices.mp hB
    simp only [hAb, hBb, ↓reduceDIte]
    have hm1 := le_of_isBinaryPartitionMatrix hAb; have hm2 := le_of_isBinaryPartitionMatrix hBb
    have hd : k₁ + 1 - m + k₂ = k₂ + 1 - m + k₁ := by omega
    have hlim₁ := tendsto_asympCov_riemannSum hm X P hh hAb hBb hb₁ hc₁ hb₂ hc₂
    have hlim₂ := tendsto_asympCov_riemannSum hm X P
      (fun r hr₁ hr₂ ↦ hh r hr₁ (by omega)) hBb hAb hb₂ hc₂ hb₁ hc₁
    have hS_eq (T : ℕ) :
        conj (((2 * Real.pi / (T : ℝ)) ^ (k₁ + 1 - m + k₂) : ℂ) *
          ∑ p ∈ ((Fintype.piFinset fun _ : Fin k₁ ↦ angularFourierGrid T) ×ˢ
              (Fintype.piFinset fun _ : Fin k₂ ↦ angularFourierGrid T)).filter
              (fun p ↦ IsModRowCongruent A B p.1 p.2),
            blockPolyspectrumProd X P A B p.1 p.2 * g₁ p.1 * conj (g₂ p.2)) =
        ((2 * Real.pi / (T : ℝ)) ^ (k₂ + 1 - m + k₁) : ℂ) *
          ∑ p ∈ ((Fintype.piFinset fun _ : Fin k₂ ↦ angularFourierGrid T) ×ˢ
              (Fintype.piFinset fun _ : Fin k₁ ↦ angularFourierGrid T)).filter
              (fun p ↦ IsModRowCongruent B A p.1 p.2),
            blockPolyspectrumProd X P B A p.1 p.2 * g₂ p.1 * conj (g₁ p.2) := by
      have hc0 : conj ((2 * Real.pi / (T : ℝ)) ^ (k₁ + 1 - m + k₂) : ℂ) =
          ((2 * Real.pi / (T : ℝ)) ^ (k₂ + 1 - m + k₁) : ℂ) := by
        rw [← hd]; simp [map_ofNat]
      rw [map_mul, hc0, map_sum]
      congr 1
      have hswap_cong : ∀ θ ω, IsModRowCongruent A B θ ω → IsModRowCongruent B A ω θ :=
        fun θ ω h i ↦ let ⟨q, hq⟩ := h i; ⟨-q, by push_cast; linarith⟩
      refine Finset.sum_nbij Prod.swap
        (fun p hp ↦ mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).2,
          (mem_product.mp (mem_filter.mp hp).1).1⟩, hswap_cong _ _ (mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h ↦ Prod.swap_injective h)
        (fun p hp ↦ ⟨p.swap, mem_coe.mpr (mem_filter.mpr
          ⟨mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).2,
            (mem_product.mp (mem_filter.mp hp).1).1⟩, fun i ↦ by
            obtain ⟨q, hq⟩ := (mem_filter.mp hp).2 i
            exact ⟨-q, by simp only [Prod.fst_swap, Prod.snd_swap]; push_cast; linarith⟩⟩),
          Prod.swap_swap p⟩)
        (fun p hp ↦ ?_)
      have hcong' := hswap_cong _ _ (mem_filter.mp hp).2
      simp only [map_mul, Complex.conj_conj, Prod.fst_swap, Prod.snd_swap]
      rw [mul_assoc, mul_comm (conj (g₁ p.1)) (g₂ p.2), ← mul_assoc]; congr 2
      have hswap_mem (j : Fin m) (x : (Fin (k₂ + 1)) ⊕ (Fin (k₁ + 1))) :
          x ∈ pairRowBlock B A j ↔ Sum.swap x ∈ pairRowBlock A B j := by cases x <;> simp
      have hcard (j : Fin m) : (pairRowBlock B A j).card = (pairRowBlock A B j).card :=
        Finset.card_bij (fun x _ ↦ Sum.swap x) (fun x hx ↦ (hswap_mem j x).mp hx)
          (fun _ _ _ _ h ↦ (Equiv.sumComm _ _).injective h) fun y hy ↦
            ⟨Sum.swap y, (hswap_mem j (Sum.swap y)).mpr (by simp [hy]), by simp⟩
      let e (j : Fin m) : Fin ((pairRowBlock B A j).card) ≃ pairRowBlock B A j :=
        ⟨fun i ↦ let y := (pairRowBlock A B j).equivFin.symm ⟨i.1, hcard j ▸ i.2⟩
          ⟨Sum.swap y.1, (hswap_mem j (Sum.swap y.1)).mpr (by simp [y.2])⟩,
         fun x ↦ let i := (pairRowBlock A B j).equivFin ⟨Sum.swap x.1, (hswap_mem j x.1).mp x.2⟩
          ⟨i.1, (hcard j).symm ▸ i.2⟩,
         fun i ↦ Fin.ext <| by simp, fun x ↦ Subtype.ext <| by simp⟩
      rw [blockPolyspectrumProd_eq_prod_of_equiv X P hBb hAb hcong'
          (by rw [add_comm k₂ k₁]; exact hX) e,
        blockPolyspectrumProd_def, map_prod]
      refine prod_congr rfl fun j _ ↦ ?_
      rw [conj_polyspectralDensity]
      have hk : (pairRowBlock A B j).card - 1 = (pairRowBlock B A j).card - 1 := by
        rw [hcard j]
      refine polyspectralDensity_cast X P hk _ _ fun i ↦ ?_
      dsimp only [e]; rw [Pi.neg_apply, blockFreqVec_def]; dsimp only
      let x := (pairRowBlock A B j).equivFin.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩
      change -((Sum.elim (zeroSumAugment p.1) (-zeroSumAugment p.2)) x.1) =
        (Sum.elim (zeroSumAugment p.2) (-zeroSumAugment p.1)) (Sum.swap x.1)
      rcases x.1 with c | d <;> simp
    exact tendsto_nhds_unique ((Complex.continuous_conj.continuousAt.tendsto.comp hlim₁).congr
      hS_eq) hlim₂
  · simp

theorem asympCov_bltWeight_im_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (hh : ∀ r : ℕ, 1 ≤ r → r ≤ 5 → HasCumulantFirstMoment r X P)
    {ψ : ℤ → ℝ} (hψ : Summable fun n : ℤ ↦ |ψ n|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0) (j₁ k₁ j₂ k₂ : ℤ) :
    (asympCov X P (bltWeight ψ j₁ k₁) (bltWeight ψ j₂ k₂)).im = 0 :=
  asympCov_im_eq_zero_of_isHermitian X P hh
    (isHermitianWeight_bltWeight ψ j₁ k₁) (isHermitianWeight_bltWeight ψ j₂ k₂)
    (isBoundedOnTorus_bltWeight hψ hψ_ne j₁ k₁) (isAEContinuousOnTorus_bltWeight hψ hψ_ne j₁ k₁)
    (isBoundedOnTorus_bltWeight hψ hψ_ne j₂ k₂) (isAEContinuousOnTorus_bltWeight hψ hψ_ne j₂ k₂)

theorem asympCov_bltWeight_conj_symm {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (hX : IsMomentStationaryUpTo 6 X P)
    (hh : ∀ r : ℕ, 1 ≤ r → r ≤ 5 → HasCumulantFirstMoment r X P)
    {ψ : ℤ → ℝ} (hψ : Summable fun n : ℤ ↦ |ψ n|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0) (j₁ k₁ j₂ k₂ : ℤ) :
    conj (asympCov X P (bltWeight ψ j₁ k₁) (bltWeight ψ j₂ k₂)) =
      asympCov X P (bltWeight ψ j₂ k₂) (bltWeight ψ j₁ k₁) :=
  asympCov_conj_symm_of_bounded X P hX hh
    (isBoundedOnTorus_bltWeight hψ hψ_ne j₁ k₁) (isAEContinuousOnTorus_bltWeight hψ hψ_ne j₁ k₁)
    (isBoundedOnTorus_bltWeight hψ hψ_ne j₂ k₂) (isAEContinuousOnTorus_bltWeight hψ hψ_ne j₂ k₂)

theorem asympCov_bltWeight_symm {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (hX : IsMomentStationaryUpTo 6 X P)
    (hh : ∀ r : ℕ, 1 ≤ r → r ≤ 5 → HasCumulantFirstMoment r X P)
    {ψ : ℤ → ℝ} (hψ : Summable fun n : ℤ ↦ |ψ n|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0) (j₁ k₁ j₂ k₂ : ℤ) :
    asympCov X P (bltWeight ψ j₁ k₁) (bltWeight ψ j₂ k₂) =
      asympCov X P (bltWeight ψ j₂ k₂) (bltWeight ψ j₁ k₁) := by
  have him := asympCov_bltWeight_im_eq_zero X P hh hψ hψ_ne j₁ k₁ j₂ k₂
  have hconj := asympCov_bltWeight_conj_symm X P hX hh hψ hψ_ne j₁ k₁ j₂ k₂
  rwa [Complex.conj_eq_iff_im.mpr him] at hconj

theorem bltCovMatrix_symm {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    (X : ℤ → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (hX : IsMomentStationaryUpTo 6 X P)
    (hh : ∀ r : ℕ, 1 ≤ r → r ≤ 5 → HasCumulantFirstMoment r X P)
    {ψ : ℤ → ℝ} (hψ : Summable fun n : ℤ ↦ |ψ n|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0) :
    (bltCovMatrix M X P ψ)ᵀ = bltCovMatrix M X P ψ := by
  ext u v; rw [Matrix.transpose_apply, bltCovMatrix_apply, bltCovMatrix_apply, mul_comm]; congr 1
  exact congrArg Complex.re
    (asympCov_bltWeight_symm X P hX hh hψ hψ_ne v.1.1 v.1.2 u.1.1 u.1.2)

theorem isSymm_bltCovMatrix {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    (X : ℤ → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (hX : IsMomentStationaryUpTo 6 X P)
    (hh : ∀ r : ℕ, 1 ≤ r → r ≤ 5 → HasCumulantFirstMoment r X P)
    {ψ : ℤ → ℝ} (hψ : Summable fun n : ℤ ↦ |ψ n|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0) :
    (bltCovMatrix M X P ψ).IsSymm :=
  bltCovMatrix_symm X P hX hh hψ hψ_ne

theorem isHermitian_bltCovMatrix {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    (X : ℤ → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (hX : IsMomentStationaryUpTo 6 X P)
    (hh : ∀ r : ℕ, 1 ≤ r → r ≤ 5 → HasCumulantFirstMoment r X P)
    {ψ : ℤ → ℝ} (hψ : Summable fun n : ℤ ↦ |ψ n|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0) :
    (bltCovMatrix M X P ψ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_bltCovMatrix X P hX hh hψ hψ_ne)

theorem isHermitian_bltCovMatrix_twoSidedLinearProcess {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℤ → ℝ} {ε : ℤ → Ω → ℝ}
    (hε : IsTwoSidedIID ε P) (hεLp : MemLp (ε 0) 6 P)
    (hψ1 : Summable fun n : ℤ ↦ |(n : ℝ)| * |ψ n|)
    (hψ_ne : ∀ θ : ℝ, filterTransferFun ψ θ ≠ 0) :
    (bltCovMatrix M (twoSidedLinearProcess ψ ε) P ψ).IsHermitian := by
  have hψ := summable_abs_of_summable_int_abs_mul hψ1
  exact isHermitian_bltCovMatrix (twoSidedLinearProcess ψ ε) P
    (isMomentStationaryUpTo_twoSidedLinearProcess (by omega : 1 ≤ 6) hε hεLp hψ)
    (fun r _ hr5 ↦ hasCumulantFirstMoment_twoSidedLinearProcess hε
      (hεLp.mono_exponent (by exact_mod_cast (by omega : r + 1 ≤ 6))) hψ1)
    hψ hψ_ne

end BLTStatisticAndCovariance

/-! ### 4. Rademacher White-Noise Counterexample (Vanishing BLT Asymptotic Variance) -/
section RademacherCounterexample

/-- Identity filter `ψ_n = 1_{n = 0}` used in the Rademacher white-noise counterexample. -/
noncomputable def rademacherFilter : ℤ → ℝ := Pi.single (0 : ℤ) (1 : ℝ)

theorem rademacherFilter_def : rademacherFilter = Pi.single (0 : ℤ) (1 : ℝ) := rfl

theorem rademacherFilter_apply (n : ℤ) :
    rademacherFilter n = (Pi.single (0 : ℤ) (1 : ℝ) : ℤ → ℝ) n := rfl

private lemma rademacherFilter_ite (n : ℤ) :
    rademacherFilter n = if n = 0 then 1 else 0 := by
  simp [rademacherFilter_def, Pi.single_apply]

/-- Coordinate innovation process `ε_t(ω) = ω t` on `ℤ → ℝ`. -/
def rademacherInnov (t : ℤ) (ω : ℤ → ℝ) : ℝ := ω t

theorem rademacherInnov_def : rademacherInnov = fun (t : ℤ) (ω : ℤ → ℝ) ↦ ω t := rfl
theorem rademacherInnov_apply (t : ℤ) (ω : ℤ → ℝ) : rademacherInnov t ω = ω t := rfl

/-- Bi-infinite product Rademacher law on `ℤ → ℝ`. -/
noncomputable def rademacherSeqMeasure : Measure (ℤ → ℝ) :=
  Measure.infinitePi fun _ : ℤ ↦ TauCeti.Probability.rademacherMeasure

theorem rademacherSeqMeasure_def :
    rademacherSeqMeasure = Measure.infinitePi fun _ : ℤ ↦ TauCeti.Probability.rademacherMeasure :=
  rfl

/-- Bi-infinite Rademacher white-noise linear process `X = ψ(B)ε`. -/
noncomputable def rademacherWhiteNoise : ℤ → (ℤ → ℝ) → ℝ :=
  twoSidedLinearProcess rademacherFilter rademacherInnov

theorem rademacherWhiteNoise_def :
    rademacherWhiteNoise = twoSidedLinearProcess rademacherFilter rademacherInnov := rfl

theorem rademacherWhiteNoise_apply (t : ℤ) (ω : ℤ → ℝ) :
    rademacherWhiteNoise t ω = twoSidedLinearProcess rademacherFilter rademacherInnov t ω := rfl

theorem isProbabilityMeasure_rademacherSeqMeasure : IsProbabilityMeasure rademacherSeqMeasure := by
  rw [rademacherSeqMeasure_def]; infer_instance

theorem isTwoSidedIID_rademacherInnov : IsTwoSidedIID rademacherInnov rademacherSeqMeasure := by
  have := isProbabilityMeasure_rademacherSeqMeasure
  rw [isTwoSidedIID_iff, rademacherSeqMeasure_def]
  exact ⟨iIndepFun_infinitePi (X := fun _ : ℤ ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id,
    fun t ↦ Measure.identDistrib_eval_infinitePi TauCeti.Probability.rademacherMeasure t 0⟩

theorem integral_rademacherInnov_zero :
    ∫ ω, rademacherInnov 0 ω ∂rademacherSeqMeasure = 0 := by
  have hmap := Measure.infinitePi_map_eval
    (μ := fun _ : ℤ ↦ TauCeti.Probability.rademacherMeasure) 0
  have hint := integral_map (μ := rademacherSeqMeasure)
    (measurable_pi_apply 0).aemeasurable measurable_id.aestronglyMeasurable
  simp only [id_eq] at hint
  rw [rademacherSeqMeasure_def, hmap, TauCeti.Probability.integral_id_rademacherMeasure,
    ← rademacherSeqMeasure_def] at hint
  simpa [rademacherInnov_apply] using hint.symm

theorem memLp_rademacherInnov (p : ℝ≥0∞) :
    MemLp (rademacherInnov 0) p rademacherSeqMeasure := by
  have := isProbabilityMeasure_rademacherSeqMeasure
  have hae := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (Measure.infinitePi_map_eval (μ := fun _ : ℤ ↦ TauCeti.Probability.rademacherMeasure) 0)
  refine MemLp.of_bound (measurable_pi_apply 0).aestronglyMeasurable 1 (hae.mono fun ω hω ↦ ?_)
  rcases hω with h | h <;> simp [rademacherInnov_apply, h]

theorem summable_rademacherFilter_pow_seven :
    Summable fun n : ℤ ↦ |(n : ℝ)| ^ 7 * |rademacherFilter n| :=
  summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
    simp [rademacherFilter_ite, show n ≠ 0 from fun h ↦ hn (mem_singleton.mpr h)]

theorem summable_rademacherFilter_int_abs :
    Summable fun n : ℤ ↦ |(n : ℝ)| * |rademacherFilter n| :=
  summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
    simp [rademacherFilter_ite, show n ≠ 0 from fun h ↦ hn (mem_singleton.mpr h)]

theorem summable_abs_rademacherFilter : Summable fun n : ℤ ↦ |rademacherFilter n| :=
  summable_abs_of_summable_int_abs_mul summable_rademacherFilter_int_abs

theorem filterTransferFun_rademacherFilter (θ : ℝ) :
    filterTransferFun rademacherFilter θ = 1 := by
  rw [filterTransferFun_def, tsum_eq_single (0 : ℤ)]
  · simp [rademacherFilter_ite]
  · intro n hn; simp [rademacherFilter_ite, hn]

theorem bltWeight_rademacherFilter_one_one (θ : Fin 2 → ℝ) :
    bltWeight rademacherFilter 1 1 θ = cexp (I * ((θ 0 : ℂ) + (θ 1 : ℂ))) := by
  simp [bltWeight_apply, bltPsi_apply, filterTransferFun_rademacherFilter]

private lemma diagCumulant_rademacherInnov (r : ℕ) :
    diagCumulant r (rademacherInnov 0) rademacherSeqMeasure =
      diagCumulant r id TauCeti.Probability.rademacherMeasure := by
  rw [diagCumulant_def, diagCumulant_def, jointCumulant_eq_sum_finpartition,
    jointCumulant_eq_sum_finpartition]
  refine sum_congr rfl fun P _ ↦ congrArg _ <| prod_congr rfl fun I _ ↦ ?_
  have hint := integral_map (μ := rademacherSeqMeasure)
    (measurable_pi_apply 0).aemeasurable (measurable_id.pow_const I.card).aestronglyMeasurable
  rw [rademacherSeqMeasure_def, Measure.infinitePi_map_eval, ← rademacherSeqMeasure_def] at hint
  simpa [rademacherInnov_apply] using hint.symm

private lemma blockPolyspectrumProd_rademacher {m k₁ k₂ : ℕ}
    {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ} {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ}
    (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B)
    (θ : Fin k₁ → ℝ) (ω : Fin k₂ → ℝ) :
    blockPolyspectrumProd rademacherWhiteNoise rademacherSeqMeasure A B θ ω =
      ∏ j : Fin m, (diagCumulant ((rowSupport A j).card + (rowSupport B j).card) id
        TauCeti.Probability.rademacherMeasure : ℂ) := by
  have := isProbabilityMeasure_rademacherSeqMeasure
  rw [blockPolyspectrumProd_def]
  refine prod_congr rfl fun j _ ↦ ?_
  let e : (rowSupport A j) ⊕ (rowSupport B j) ≃ pairRowBlock A B j :=
    { toFun := Sum.elim (fun c ↦ ⟨Sum.inl c.1, inl_mem_pairRowBlock.mpr (mem_rowSupport.mp c.2)⟩)
        (fun d ↦ ⟨Sum.inr d.1, inr_mem_pairRowBlock.mpr (mem_rowSupport.mp d.2)⟩)
      invFun := fun x ↦ match x with
        | ⟨Sum.inl c, hx⟩ => Sum.inl ⟨c, mem_rowSupport.mpr (inl_mem_pairRowBlock.mp hx)⟩
        | ⟨Sum.inr d, hx⟩ => Sum.inr ⟨d, mem_rowSupport.mpr (inr_mem_pairRowBlock.mp hx)⟩
      left_inv := by rintro (⟨c, hc⟩ | ⟨d, hd⟩) <;> rfl
      right_inv := by rintro ⟨(c | d), hx⟩ <;> rfl }
  have hc : (pairRowBlock A B j).card = (rowSupport A j).card + (rowSupport B j).card := by
    simpa only [Fintype.card_sum, Fintype.card_coe] using Fintype.card_congr e.symm
  have h1 : 1 ≤ (rowSupport A j).card := one_le_card.mpr (rowSupport_nonempty hA j)
  have h2 : 1 ≤ (rowSupport B j).card := one_le_card.mpr (rowSupport_nonempty hB j)
  rw [rademacherWhiteNoise_def, polyspectralDensity_twoSidedLinearProcess
    isTwoSidedIID_rademacherInnov (memLp_rademacherInnov _) summable_abs_rademacherFilter]
  simp_rw [filterTransferFun_rademacherFilter, prod_const_one, mul_one,
    diagCumulant_rademacherInnov, hc]
  congr 2; omega

private lemma two_pi_int_torusMod2Pi_linear_two {d : ℕ} (a b : ℤ) (i₁ i₂ : Fin d)
    (z : Fin d → ℝ) :
    ∃ q : ℤ, ((a : ℝ) * torusMod2Pi (z i₁) + (b : ℝ) * torusMod2Pi (z i₂)) -
      ((a : ℝ) * z i₁ + (b : ℝ) * z i₂) = 2 * Real.pi * (q : ℝ) := by
  obtain ⟨q₁, hq₁⟩ := exists_int_sub_torusMod2Pi (z i₁)
  obtain ⟨q₂, hq₂⟩ := exists_int_sub_torusMod2Pi (z i₂)
  exact ⟨-(a * q₁ + b * q₂), by push_cast; linear_combination -(a : ℝ) * hq₁ - (b : ℝ) * hq₂⟩

private lemma setIntegral_rademacher_cexp_ite {m : ℕ} (hm : 1 ≤ m)
    {A B : Matrix (Fin m) (Fin 3) ℕ} (hA : IsBinaryPartitionMatrix A)
    (hB : IsBinaryPartitionMatrix B) (c : Fin (2 + 1 - m + 2) → ℤ)
    (hlin : ∀ z : Fin (2 + 1 - m + 2) → ℝ, ∃ q : ℤ,
      (constrainedTheta hm hA B z 0 + constrainedTheta hm hA B z 1) -
        (constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z 0 +
          constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z 1) -
        ∑ i : Fin (2 + 1 - m + 2), (c i : ℝ) * z i = 2 * Real.pi * (q : ℝ)) :
    (∫ z in torusBox (2 + 1 - m + 2),
      bltWeight rademacherFilter 1 1 (constrainedTheta hm hA B z) *
        conj (bltWeight rademacherFilter 1 1
          (constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z)) *
        blockPolyspectrumProd rademacherWhiteNoise rademacherSeqMeasure A B
          (constrainedTheta hm hA B z) (constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z)
      ∂(torusMeasure (2 + 1 - m + 2))) =
      if c = 0 then
        (∏ j : Fin m, (diagCumulant ((rowSupport A j).card + (rowSupport B j).card) id
          TauCeti.Probability.rademacherMeasure : ℂ)) * ((2 * Real.pi) ^ (2 + 1 - m + 2) : ℂ)
      else 0 := by
  have heq (z : Fin (2 + 1 - m + 2) → ℝ) :
      bltWeight rademacherFilter 1 1 (constrainedTheta hm hA B z) *
        conj (bltWeight rademacherFilter 1 1
          (constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z)) *
        blockPolyspectrumProd rademacherWhiteNoise rademacherSeqMeasure A B
          (constrainedTheta hm hA B z) (constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z) =
      (∏ j : Fin m, (diagCumulant ((rowSupport A j).card + (rowSupport B j).card) id
          TauCeti.Probability.rademacherMeasure : ℂ)) *
        cexp (I * ∑ i : Fin (2 + 1 - m + 2), (c i : ℂ) * (z i : ℂ)) := by
    rw [bltWeight_rademacherFilter_one_one, bltWeight_rademacherFilter_one_one,
      blockPolyspectrumProd_rademacher hA hB, ← Complex.exp_conj, map_mul, conj_I, map_add,
      conj_ofReal, conj_ofReal, mul_comm _ (∏ j : Fin m, _)]
    congr 1
    obtain ⟨q, hq⟩ := hlin z
    rw [show -I * ((constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z 0 : ℂ) +
        (constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z 1 : ℂ)) =
        I * (-(constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z 0 : ℂ) -
          (constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z 1 : ℂ)) by ring,
      ← exp_add, ← mul_add, show ((constrainedTheta hm hA B z 0 : ℂ) +
        (constrainedTheta hm hA B z 1 : ℂ)) +
        (-(constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z 0 : ℂ) -
          (constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z 1 : ℂ)) =
        ∑ i, (c i : ℂ) * (z i : ℂ) + (q : ℂ) * (2 * Real.pi) by
          exact_mod_cast (by linarith :
            (constrainedTheta hm hA B z 0 + constrainedTheta hm hA B z 1) +
              (-constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z 0 -
                constrainedOmega (m := m) (k₁ := 2) (k₂ := 2) z 1) =
              ∑ i, (c i : ℝ) * z i + (q : ℝ) * (2 * Real.pi)),
      mul_add, show I * ((q : ℂ) * (2 * Real.pi)) = (q : ℂ) * (2 * Real.pi * I) by ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rw [setIntegral_congr_fun (measurableSet_torusBox _) fun z _ ↦ heq z, integral_const_mul,
    setIntegral_torusBox_cexp_linear_ite c]
  split_ifs <;> simp

private lemma sum_three_zeroSumAugment_sub (w : Fin 3 → ℕ) (ω : Fin 2 → ℝ) :
    (∑ d : Fin 3, (w d : ℝ) * zeroSumAugment ω d) - (ω 0 + ω 1) =
      ((w 0 : ℝ) - (w 2 : ℝ) - 1) * ω 0 + ((w 1 : ℝ) - (w 2 : ℝ) - 1) * ω 1 := by
  rw [Fin.sum_univ_three, show (0 : Fin 3) = Fin.castSucc 0 from rfl,
    show (1 : Fin 3) = Fin.castSucc 1 from rfl, show (2 : Fin 3) = Fin.last 2 from rfl,
    zeroSumAugment_castSucc, zeroSumAugment_castSucc, zeroSumAugment_last, Fin.sum_univ_two]; ring

private lemma sum_three_zeroSumAugment_neg_sub (w : Fin 3 → ℕ) (ω : Fin 2 → ℝ) :
    -(∑ d : Fin 3, (w d : ℝ) * zeroSumAugment ω d) - (ω 0 + ω 1) =
      ((w 2 : ℝ) - (w 0 : ℝ) - 1) * ω 0 + ((w 2 : ℝ) - (w 1 : ℝ) - 1) * ω 1 := by
  rw [Fin.sum_univ_three, show (0 : Fin 3) = Fin.castSucc 0 from rfl,
    show (1 : Fin 3) = Fin.castSucc 1 from rfl, show (2 : Fin 3) = Fin.last 2 from rfl,
    zeroSumAugment_castSucc, zeroSumAugment_castSucc, zeroSumAugment_last, Fin.sum_univ_two]; ring

private lemma asympCovLayer_rademacher_one :
    asympCovLayer rademacherWhiteNoise rademacherSeqMeasure
      (bltWeight rademacherFilter 1 1) (bltWeight rademacherFilter 1 1) 1 le_rfl = 0 := by
  rw [asympCovLayer_def]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun A hA ↦ sum_eq_zero fun B hB ↦ ?_)
  have hAb := mem_validPartitionMatrices.mp hA; have hBb := mem_validPartitionMatrices.mp hB
  simp only [hAb, ↓reduceDIte]
  have hfree : freeCols hAb = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [card_freeCols le_rfl hAb])
  let c : Fin 4 → ℤ := ![1, 1, -1, -1]
  have hc : c ≠ 0 := fun h ↦ by have := congrFun h 0; simp [c] at this
  rw [setIntegral_rademacher_cexp_ite le_rfl hAb hBb c fun z ↦ ?_, ite_eq_right hc]
  have h0m : (0 : Fin 2) ∈ freeCols hAb := by rw [hfree]; exact Finset.mem_univ _
  have h1m : (1 : Fin 2) ∈ freeCols hAb := by rw [hfree]; exact Finset.mem_univ _
  let r₀ := (freeColIso le_rfl hAb).symm ⟨0, h0m⟩
  let r₁ := (freeColIso le_rfl hAb).symm ⟨1, h1m⟩
  have hne : r₀ ≠ r₁ := fun h ↦ absurd (congrArg (fun r ↦ (freeColIso le_rfl hAb r).1) h)
    (by simp only [r₀, r₁, OrderIso.apply_symm_apply]; decide)
  have hpair : ({r₀, r₁} : Finset (Fin (2 + 1 - 1))) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [card_pair hne, Fintype.card_fin])
  have hsum_r : z (Fin.castAdd 2 r₀) + z (Fin.castAdd 2 r₁) = z 0 + z 1 := by
    have hs := sum_pair (f := fun r : Fin (2 + 1 - 1) ↦ z (Fin.castAdd 2 r)) hne
    rw [hpair, Fin.sum_univ_two] at hs
    exact hs.symm
  obtain ⟨q₀, hq₀⟩ := exists_int_sub_torusMod2Pi (z (Fin.castAdd 2 r₀))
  obtain ⟨q₁, hq₁⟩ := exists_int_sub_torusMod2Pi (z (Fin.castAdd 2 r₁))
  obtain ⟨q₂, hq₂⟩ := exists_int_sub_torusMod2Pi (z 2)
  obtain ⟨q₃, hq₃⟩ := exists_int_sub_torusMod2Pi (z 3)
  refine ⟨-(q₀ + q₁ - (q₂ + q₃)), ?_⟩
  rw [constrainedTheta_of_mem_freeCols le_rfl hAb B z h0m,
    constrainedTheta_of_mem_freeCols le_rfl hAb B z h1m, constrainedOmega_def, constrainedOmega_def,
    show (Fin.natAdd (2 + 1 - 1) (0 : Fin 2) : Fin 4) = 2 from rfl,
    show (Fin.natAdd (2 + 1 - 1) (1 : Fin 2) : Fin 4) = 3 from rfl, Fin.sum_univ_four]
  simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_one,
    Int.cast_neg, one_mul, neg_mul]
  push_cast; linear_combination -hq₀ - hq₁ + hq₂ + hq₃ + hsum_r

private lemma fin2_univ_erase {i₀ r : Fin 2} (hr : r ≠ i₀) :
    (univ : Finset (Fin 2)).erase i₀ = {r} := by
  fin_cases i₀ <;> fin_cases r <;> first | exact absurd rfl hr | decide

private lemma fin2_sum_eq_add {α : Type*} [AddCommMonoid α] (f : Fin 2 → α) {a b : Fin 2}
    (hab : a ≠ b) : f 0 + f 1 = f a + f b := by
  fin_cases a <;> fin_cases b <;> simp_all [add_comm]

private def mat2 (i₀ : Fin 2) : Matrix (Fin 2) (Fin 3) ℕ :=
  Matrix.of fun i j ↦
    if i = i₀ then (if j = Fin.last 2 then 1 else 0)
    else (if j = Fin.last 2 then 0 else 1)

private lemma isBinaryPartitionMatrix_mat2 (i₀ : Fin 2) :
    IsBinaryPartitionMatrix (mat2 i₀) := by
  refine ⟨fun i j ↦ by dsimp [mat2]; split_ifs <;> simp, fun i ↦ ?_, fun j ↦ ?_⟩
  · by_cases hi : i = i₀
    · exact ⟨Fin.last 2, by simp [mat2, hi]⟩
    · exact ⟨0, by simp [mat2, hi]⟩
  · rw [Fin.sum_univ_two]; fin_cases i₀ <;> fin_cases j <;> simp [mat2]

private lemma rowSupport_mat2_card (i₀ : Fin 2) : (rowSupport (mat2 i₀) i₀).card = 1 := by
  rw [show rowSupport (mat2 i₀) i₀ = {Fin.last 2} by
    ext j; rw [mem_rowSupport, Finset.mem_singleton]; fin_cases j <;> simp [mat2],
    Finset.card_singleton]

private lemma row_card_one_eq_mat2 {A : Matrix (Fin 2) (Fin 3) ℕ} (hA : IsBinaryPartitionMatrix A)
    {i₀ : Fin 2} (hlast : A i₀ (Fin.last 2) = 1) (hcard : (rowSupport A i₀).card = 1) :
    A = mat2 i₀ := by
  have h0 (s : Fin 2) : A i₀ s.castSucc = 0 := by
    by_contra hnz
    rcases hA.1 i₀ s.castSucc with h | h
    · exact hnz h
    · have := Finset.card_le_card (Finset.insert_subset_iff.mpr
        ⟨mem_rowSupport.mpr h, Finset.singleton_subset_iff.mpr (mem_rowSupport.mpr hlast)⟩)
      rw [card_pair (Fin.castSucc_lt_last s).ne, hcard] at this; omega
  ext r s; refine Fin.lastCases ?_ (fun k ↦ ?_) s
  · by_cases hr : r = i₀
    · subst hr; rw [mat2, Matrix.of_apply, ite_eq_left rfl, ite_eq_left rfl, hlast]
    · have hc2 := hA.2.2 (Fin.last 2)
      rw [← add_sum_erase univ _ (mem_univ i₀), fin2_univ_erase hr, sum_singleton, hlast] at hc2
      rw [mat2, Matrix.of_apply, ite_eq_right hr, ite_eq_left rfl]; omega
  · by_cases hr : r = i₀
    · subst hr
      rw [mat2, Matrix.of_apply, ite_eq_left rfl, ite_eq_right (Fin.castSucc_lt_last k).ne, h0 k]
    · have hck := hA.2.2 k.castSucc
      rw [← add_sum_erase univ _ (mem_univ i₀), fin2_univ_erase hr, sum_singleton, h0 k,
        zero_add] at hck
      rw [mat2, Matrix.of_apply, ite_eq_right hr, ite_eq_right (Fin.castSucc_lt_last k).ne, hck]

private lemma rademacher_two_B_term {A B : Matrix (Fin 2) (Fin 3) ℕ}
    (hAb : IsBinaryPartitionMatrix A) (hBb : IsBinaryPartitionMatrix B)
    {i₀ i₁ : Fin 2} (hi₁ : i₁ ≠ i₀) (hA_eq : A = mat2 i₀) :
    (∫ z in torusBox 3,
      bltWeight rademacherFilter 1 1 (constrainedTheta (by omega : 1 ≤ 2) hAb B z) *
        conj (bltWeight rademacherFilter 1 1
          (constrainedOmega (m := 2) (k₁ := 2) (k₂ := 2) z)) *
        blockPolyspectrumProd rademacherWhiteNoise rademacherSeqMeasure A B
          (constrainedTheta (by omega : 1 ≤ 2) hAb B z)
          (constrainedOmega (m := 2) (k₁ := 2) (k₂ := 2) z) ∂(torusMeasure 3)) =
    if B = A then (-2 * (2 * Real.pi) ^ 3 : ℂ) else 0 := by
  have hcard0 : (rowSupport A i₀).card = 1 := hA_eq ▸ rowSupport_mat2_card i₀
  have hu_erase := fin2_univ_erase hi₁
  have hcardB_add : (rowSupport B i₀).card + (rowSupport B i₁).card = 3 := by
    have hs := sum_row_sum_eq hBb
    rw [← add_sum_erase univ _ (mem_univ i₀), hu_erase, sum_singleton, ← card_rowSupport hBb,
      ← card_rowSupport hBb] at hs
    exact hs
  have hcB0 := one_le_card.mpr (rowSupport_nonempty hBb i₀)
  have hcB1 := one_le_card.mpr (rowSupport_nonempty hBb i₁)
  by_cases hB0 : (rowSupport B i₀).card = 1
  · have hB1 : (rowSupport B i₁).card = 2 := by omega
    by_cases hB_last : B i₀ (Fin.last 2) = 1
    · have hBA : B = A := (row_card_one_eq_mat2 hBb hB_last hB0).trans hA_eq.symm
      subst hBA; rw [ite_eq_left rfl]
      rw [setIntegral_rademacher_cexp_ite (by omega : 1 ≤ 2) hAb hBb 0 fun z ↦ ?_,
        ite_eq_left rfl, ← mul_prod_erase univ _ (mem_univ i₀), hu_erase, Finset.prod_singleton,
        hcard0, hB1]
      · norm_num [diagCumulant_two_id_rademacherMeasure, diagCumulant_four_id_rademacherMeasure]
      · obtain ⟨q, hq⟩ := isModRowCongruent_constrained (by omega : 1 ≤ 2) hAb hBb z i₁
        have hB0' : B i₁ 0 = 1 := by rw [hA_eq]; simp [mat2, hi₁]
        have hB1' : B i₁ 1 = 1 := by rw [hA_eq]; simp [mat2, hi₁]
        have hB2' : B i₁ 2 = 0 := by rw [hA_eq]; simp [mat2, hi₁]
        rw [Fin.sum_univ_three, Fin.sum_univ_three] at hq
        simp_rw [hB0', hB1', hB2', Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero,
          show (0 : Fin 3) = Fin.castSucc 0 from rfl,
          show (1 : Fin 3) = Fin.castSucc 1 from rfl, zeroSumAugment_castSucc] at hq
        exact ⟨q, by simpa using hq⟩
    · have hB_last0 : B i₀ (Fin.last 2) = 0 := (hBb.1 i₀ (Fin.last 2)).resolve_right hB_last
      have hne_BA : B ≠ A := fun h ↦ by
        have : mat2 i₀ i₀ (Fin.last 2) = 1 := by simp [mat2]
        rw [h, hA_eq, this] at hB_last0; omega
      rw [ite_eq_right hne_BA]
      have hB_i1_2 : B i₁ (Fin.last 2) = 1 := by
        have hc2 := hBb.2.2 (Fin.last 2)
        rw [← add_sum_erase univ _ (mem_univ i₀), hu_erase, sum_singleton, hB_last0, zero_add]
          at hc2
        exact hc2
      let c : Fin 3 → ℤ :=
        ![0, (B i₁ 0 : ℤ) - (B i₁ 2 : ℤ) - 1, (B i₁ 1 : ℤ) - (B i₁ 2 : ℤ) - 1]
      have hc_ne : c ≠ 0 := fun h0 ↦ by
        have hc1 := congrFun h0 1
        simp only [c, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at hc1
        have hB10 : (B i₁ 0 : ℤ) ≤ 1 := by rcases hBb.1 i₁ 0 with h | h <;> simp [h]
        have hB12 : (B i₁ 2 : ℤ) = 1 := by exact_mod_cast hB_i1_2
        omega
      rw [setIntegral_rademacher_cexp_ite (by omega : 1 ≤ 2) hAb hBb c fun z ↦ ?_,
        ite_eq_right hc_ne]
      obtain ⟨q₀, hq₀⟩ := isModRowCongruent_constrained (by omega : 1 ≤ 2) hAb hBb z i₁
      have hA0' : A i₁ 0 = 1 := by rw [hA_eq]; simp [mat2, hi₁]
      have hA1' : A i₁ 1 = 1 := by rw [hA_eq]; simp [mat2, hi₁]
      have hA2' : A i₁ 2 = 0 := by rw [hA_eq]; simp [mat2, hi₁]
      rw [Fin.sum_univ_three, hA0', hA1', hA2', Nat.cast_one, Nat.cast_zero, one_mul, zero_mul,
        add_zero, show (0 : Fin 3) = Fin.castSucc 0 from rfl,
        show (1 : Fin 3) = Fin.castSucc 1 from rfl, zeroSumAugment_castSucc,
        zeroSumAugment_castSucc] at hq₀
      obtain ⟨q₁, hq₁⟩ := two_pi_int_torusMod2Pi_linear_two
        ((B i₁ 0 : ℤ) - (B i₁ 2 : ℤ) - 1) ((B i₁ 1 : ℤ) - (B i₁ 2 : ℤ) - 1)
        (1 : Fin 3) (2 : Fin 3) z
      refine ⟨q₀ + q₁, ?_⟩
      have hω_sub := sum_three_zeroSumAugment_sub (B i₁)
        (constrainedOmega (m := 2) (k₁ := 2) (k₂ := 2) z)
      rw [Fin.sum_univ_three]
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero,
        Int.cast_sub, Int.cast_natCast, Int.cast_one, zero_mul, zero_add]
      simp only [constrainedOmega_def,
        show (Fin.natAdd (2 + 1 - 2) (0 : Fin 2) : Fin 3) = 1 from rfl,
        show (Fin.natAdd (2 + 1 - 2) (1 : Fin 2) : Fin 3) = 2 from rfl] at hq₀ hω_sub ⊢
      push_cast at hq₁ ⊢; linear_combination hq₀ + hω_sub + hq₁
  · have hB0_eq2 : (rowSupport B i₀).card = 2 := by omega
    have hne_BA : B ≠ A := fun h ↦ by rw [h, hcard0] at hB0_eq2; omega
    rw [ite_eq_right hne_BA]
    refine setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦ ?_
    rw [blockPolyspectrumProd_rademacher hAb hBb, prod_eq_zero (mem_univ i₀)
      (by rw [hcard0, hB0_eq2, diagCumulant_three_id_rademacherMeasure, Complex.ofReal_zero]),
      mul_zero]

private lemma rademacher_two_A_other_zero {A B : Matrix (Fin 2) (Fin 3) ℕ}
    (hAb : IsBinaryPartitionMatrix A) (hBb : IsBinaryPartitionMatrix B)
    {i₁ : Fin 2} (hi₁ : i₁ ≠ lastRow hAb)
    (hA_other : A i₁ (Fin.last 2) = 0) (hA1 : (rowSupport A i₁).card = 1) :
    (∫ z in torusBox 3,
      bltWeight rademacherFilter 1 1 (constrainedTheta (by omega : 1 ≤ 2) hAb B z) *
        conj (bltWeight rademacherFilter 1 1
          (constrainedOmega (m := 2) (k₁ := 2) (k₂ := 2) z)) *
        blockPolyspectrumProd rademacherWhiteNoise rademacherSeqMeasure A B
          (constrainedTheta (by omega : 1 ≤ 2) hAb B z)
          (constrainedOmega (m := 2) (k₁ := 2) (k₂ := 2) z) ∂(torusMeasure 3)) = 0 := by
  let fcol : Fin 2 := (freeColIso (by omega : 1 ≤ 2) hAb 0).1
  have hfcol_mem : fcol ∈ freeCols hAb := (freeColIso (by omega : 1 ≤ 2) hAb 0).2
  let pcol : Fin 2 := rowPivot hAb i₁ hi₁
  have hpcol_eq : A i₁ pcol.castSucc = 1 := apply_rowPivot_eq_one hAb i₁ hi₁
  have hf_ne_p : fcol ≠ pcol := fun h ↦
    (mem_sdiff.mp hfcol_mem).2 (h ▸ mem_map.mpr ⟨⟨i₁, hi₁⟩, mem_univ _, rfl⟩)
  have hA_fcol_0 : A i₁ fcol.castSucc = 0 := by
    by_contra hnz
    rcases hAb.1 i₁ fcol.castSucc with h0 | h1
    · exact hnz h0
    · have := Finset.card_le_card (Finset.insert_subset_iff.mpr
        ⟨mem_rowSupport.mpr hpcol_eq, Finset.singleton_subset_iff.mpr (mem_rowSupport.mpr h1)⟩)
      rw [card_pair (fun h ↦ hf_ne_p (Fin.castSucc_injective 2 h).symm), hA1] at this; omega
  let c : Fin 3 → ℤ :=
    ![1, (B i₁ 0 : ℤ) - (B i₁ 2 : ℤ) - 1, (B i₁ 1 : ℤ) - (B i₁ 2 : ℤ) - 1]
  have hc_ne : c ≠ 0 := fun h0 ↦ by simpa [c] using congrFun h0 0
  rw [setIntegral_rademacher_cexp_ite (by omega : 1 ≤ 2) hAb hBb c fun z ↦ ?_, ite_eq_right hc_ne]
  obtain ⟨q₀, hq₀⟩ := isModRowCongruent_constrained (by omega : 1 ≤ 2) hAb hBb z i₁
  have hsum_θ : (∑ c : Fin 3, (A i₁ c : ℝ) *
      zeroSumAugment (constrainedTheta (by omega : 1 ≤ 2) hAb B z) c) =
      constrainedTheta (by omega : 1 ≤ 2) hAb B z pcol := by
    rw [Fin.sum_univ_three, show (0 : Fin 3) = Fin.castSucc 0 from rfl,
      show (1 : Fin 3) = Fin.castSucc 1 from rfl, show (2 : Fin 3) = Fin.last 2 from rfl,
      hA_other, Nat.cast_zero, zero_mul, add_zero, zeroSumAugment_castSucc,
      zeroSumAugment_castSucc, fin2_sum_eq_add (fun x : Fin 2 ↦
        (A i₁ x.castSucc : ℝ) * constrainedTheta (by omega : 1 ≤ 2) hAb B z x) hf_ne_p.symm,
      hpcol_eq, hA_fcol_0, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero]
  rw [hsum_θ] at hq₀
  have hθ_free := constrainedTheta_of_mem_freeCols (by omega : 1 ≤ 2) hAb B z hfcol_mem
  rw [(freeColIso (by omega : 1 ≤ 2) hAb).symm_apply_apply 0] at hθ_free
  have hθ_sum := fin2_sum_eq_add (constrainedTheta (by omega : 1 ≤ 2) hAb B z) hf_ne_p.symm
  obtain ⟨q₁, hq₁⟩ := exists_int_sub_torusMod2Pi (z 0)
  obtain ⟨q₂, hq₂⟩ := two_pi_int_torusMod2Pi_linear_two
    ((B i₁ 0 : ℤ) - (B i₁ 2 : ℤ) - 1) ((B i₁ 1 : ℤ) - (B i₁ 2 : ℤ) - 1) (1 : Fin 3) (2 : Fin 3) z
  refine ⟨q₀ - q₁ + q₂, ?_⟩
  have hω_sub := sum_three_zeroSumAugment_sub (B i₁)
    (constrainedOmega (m := 2) (k₁ := 2) (k₂ := 2) z)
  rw [hθ_free, show Fin.castAdd 2 (0 : Fin 1) = (0 : Fin 3) from rfl] at hθ_sum
  rw [Fin.sum_univ_three]
  simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_one,
    Int.cast_sub, Int.cast_natCast, one_mul]
  simp only [constrainedOmega_def,
    show (Fin.natAdd (2 + 1 - 2) (0 : Fin 2) : Fin 3) = 1 from rfl,
    show (Fin.natAdd (2 + 1 - 2) (1 : Fin 2) : Fin 3) = 2 from rfl] at hq₀ hω_sub ⊢
  push_cast at hq₁ hq₂ ⊢; linear_combination hθ_sum + hq₀ - hq₁ + hω_sub + hq₂

private lemma asympCovLayer_rademacher_two :
    asympCovLayer rademacherWhiteNoise rademacherSeqMeasure
      (bltWeight rademacherFilter 1 1) (bltWeight rademacherFilter 1 1) 2 (by omega) =
      (-2 * (2 * Real.pi) ^ 4 : ℂ) := by
  rw [asympCovLayer_def]
  have hmat2_ne : mat2 0 ≠ mat2 1 := fun h ↦ by
    have := congrFun (congrFun h 0) (Fin.last 2); simp [mat2] at this
  have hA_term (A : Matrix (Fin 2) (Fin 3) ℕ) (hA : A ∈ validPartitionMatrices 2 3) :
      (∑ B ∈ validPartitionMatrices 2 3,
        if hAb : IsBinaryPartitionMatrix A then
          ∫ z in torusBox 3,
            bltWeight rademacherFilter 1 1 (constrainedTheta (by omega : 1 ≤ 2) hAb B z) *
              conj (bltWeight rademacherFilter 1 1
                (constrainedOmega (m := 2) (k₁ := 2) (k₂ := 2) z)) *
              blockPolyspectrumProd rademacherWhiteNoise rademacherSeqMeasure A B
                (constrainedTheta (by omega : 1 ≤ 2) hAb B z)
                (constrainedOmega (m := 2) (k₁ := 2) (k₂ := 2) z) ∂(torusMeasure 3)
        else 0) =
      if A = mat2 0 ∨ A = mat2 1 then (-2 * (2 * Real.pi) ^ 3 : ℂ) else 0 := by
    have hAb := mem_validPartitionMatrices.mp hA; simp only [hAb, ↓reduceDIte]
    let i₀ := colOwner hAb (Fin.last 2)
    let i₁ : Fin 2 := if i₀ = 0 then 1 else 0
    have hi₁_ne : i₁ ≠ i₀ := by
      dsimp [i₁]; split_ifs with h
      · rw [h]; decide
      · exact Ne.symm h
    have hA_last : A i₀ (Fin.last 2) = 1 := apply_colOwner_eq_one hAb (Fin.last 2)
    have hA_other : A i₁ (Fin.last 2) = 0 := apply_eq_zero_of_ne_colOwner hAb hi₁_ne
    have hcard_add : (rowSupport A i₀).card + (rowSupport A i₁).card = 3 := by
      have hs := sum_row_sum_eq hAb
      rw [← add_sum_erase univ _ (mem_univ i₀), fin2_univ_erase hi₁_ne, sum_singleton,
        ← card_rowSupport hAb, ← card_rowSupport hAb] at hs
      exact hs
    have hcA0 := one_le_card.mpr (rowSupport_nonempty hAb i₀)
    have hcA1 := one_le_card.mpr (rowSupport_nonempty hAb i₁)
    by_cases hcard0 : (rowSupport A i₀).card = 1
    · have hA_eq : A = mat2 i₀ := row_card_one_eq_mat2 hAb hA_last hcard0
      have hA_or : A = mat2 0 ∨ A = mat2 1 := by
        rcases (by omega : i₀ = 0 ∨ i₀ = 1) with h | h <;> rw [h] at hA_eq <;>
          [exact Or.inl hA_eq; exact Or.inr hA_eq]
      rw [ite_eq_left hA_or, sum_congr rfl fun B hB ↦ rademacher_two_B_term hAb
          ((mem_validPartitionMatrices (m := 2) (n := 3)).mp hB) hi₁_ne hA_eq,
        Finset.sum_eq_single A (fun _ _ hBA ↦ ite_eq_right hBA) (fun hn ↦ absurd hA hn),
        ite_eq_left rfl]
    · have hA1_eq1 : (rowSupport A i₁).card = 1 := by omega
      have hA_or_not : ¬(A = mat2 0 ∨ A = mat2 1) := by
        rintro (rfl | rfl)
        · have h0 : i₀ = 0 := ((eq_colOwner_iff hAb).mpr (by simp [mat2])).symm
          rw [h0] at hcard0; exact hcard0 (rowSupport_mat2_card 0)
        · have h1 : i₀ = 1 := ((eq_colOwner_iff hAb).mpr (by simp [mat2])).symm
          rw [h1] at hcard0; exact hcard0 (rowSupport_mat2_card 1)
      rw [ite_eq_right hA_or_not]
      exact sum_eq_zero fun B hB ↦ rademacher_two_A_other_zero hAb
        ((mem_validPartitionMatrices (m := 2) (n := 3)).mp hB) hi₁_ne hA_other hA1_eq1
  rw [sum_congr rfl hA_term, ← sum_filter, show (validPartitionMatrices 2 3).filter
      (fun A ↦ A = mat2 0 ∨ A = mat2 1) = {mat2 0, mat2 1} by
    ext A; simp only [mem_filter, mem_validPartitionMatrices, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨And.right, fun h ↦ ⟨h.elim (fun h0 ↦ h0 ▸ isBinaryPartitionMatrix_mat2 0)
      (fun h1 ↦ h1 ▸ isBinaryPartitionMatrix_mat2 1), h⟩⟩, sum_pair hmat2_ne]
  norm_num [Nat.factorial]; ring

private lemma rowSupport_card_eq_one_of_three_three {A : Matrix (Fin 3) (Fin 3) ℕ}
    (hA : IsBinaryPartitionMatrix A) (i : Fin 3) : (rowSupport A i).card = 1 := by
  have hs := sum_row_sum_eq hA
  simp_rw [← card_rowSupport hA] at hs
  rw [Fin.sum_univ_three] at hs
  have hc0 := one_le_card.mpr (rowSupport_nonempty hA 0)
  have hc1 := one_le_card.mpr (rowSupport_nonempty hA 1)
  have hc2 := one_le_card.mpr (rowSupport_nonempty hA 2)
  fin_cases i
  · change (rowSupport A 0).card = 1; omega
  · change (rowSupport A 1).card = 1; omega
  · change (rowSupport A 2).card = 1; omega

private lemma col_zero_of_ne_three_three {A : Matrix (Fin 3) (Fin 3) ℕ}
    (hA : IsBinaryPartitionMatrix A) {i j₀ j : Fin 3} (hj₀ : A i j₀ = 1)
    (hj : j ≠ j₀) : A i j = 0 := by
  by_contra hnz
  rcases hA.1 i j with h0 | h1
  · exact hnz h0
  · have := Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨mem_rowSupport.mpr h1, Finset.singleton_subset_iff.mpr (mem_rowSupport.mpr hj₀)⟩)
    rw [card_pair hj, rowSupport_card_eq_one_of_three_three hA i] at this; omega

private def permMat (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦ if σ i = j then 1 else 0

private lemma rademacher_three_term {A B : Matrix (Fin 3) (Fin 3) ℕ}
    (hAb : IsBinaryPartitionMatrix A) (hBb : IsBinaryPartitionMatrix B) :
    (∫ z in torusBox 2,
      bltWeight rademacherFilter 1 1 (constrainedTheta (by omega : 1 ≤ 3) hAb B z) *
        conj (bltWeight rademacherFilter 1 1
          (constrainedOmega (m := 3) (k₁ := 2) (k₂ := 2) z)) *
        blockPolyspectrumProd rademacherWhiteNoise rademacherSeqMeasure A B
          (constrainedTheta (by omega : 1 ≤ 3) hAb B z)
          (constrainedOmega (m := 3) (k₁ := 2) (k₂ := 2) z) ∂(torusMeasure 2)) =
    if B (colOwner hAb (Fin.last 2)) 2 = 1 then ((2 * Real.pi) ^ 2 : ℂ) else 0 := by
  let i₀ := colOwner hAb (Fin.last 2)
  have hcong_i0 (z : Fin 2 → ℝ) :
      ∃ q : ℤ, (constrainedTheta (by omega : 1 ≤ 3) hAb B z 0 +
          constrainedTheta (by omega : 1 ≤ 3) hAb B z 1) +
          (∑ d : Fin 3, (B i₀ d : ℝ) *
            zeroSumAugment (constrainedOmega (m := 3) (k₁ := 2) (k₂ := 2) z) d) =
        2 * Real.pi * (q : ℝ) := by
    obtain ⟨q, hq⟩ := isModRowCongruent_constrained (by omega : 1 ≤ 3) hAb hBb z i₀
    have hAi0_2 : A i₀ 2 = 1 := apply_colOwner_eq_one hAb (Fin.last 2)
    rw [Fin.sum_univ_three, col_zero_of_ne_three_three hAb hAi0_2 (by decide : (0 : Fin 3) ≠ 2),
      col_zero_of_ne_three_three hAb hAi0_2 (by decide : (1 : Fin 3) ≠ 2), hAi0_2, Nat.cast_zero,
      Nat.cast_one, zero_mul, zero_mul, one_mul, zero_add, zero_add,
      show (2 : Fin 3) = Fin.last 2 from rfl, zeroSumAugment_last, Fin.sum_univ_two] at hq
    exact ⟨-q, by push_cast; linarith⟩
  by_cases hB2 : B i₀ 2 = 1
  · rw [ite_eq_left hB2, setIntegral_rademacher_cexp_ite (by omega : 1 ≤ 3) hAb hBb 0 fun z ↦ ?_,
      ite_eq_left rfl, prod_eq_one fun j _ ↦ by
        rw [rowSupport_card_eq_one_of_three_three hAb j,
          rowSupport_card_eq_one_of_three_three hBb j, diagCumulant_two_id_rademacherMeasure,
          Complex.ofReal_one],
      one_mul]
    obtain ⟨q, hq⟩ := hcong_i0 z
    rw [Fin.sum_univ_three, col_zero_of_ne_three_three hBb hB2 (by decide : (0 : Fin 3) ≠ 2),
      col_zero_of_ne_three_three hBb hB2 (by decide : (1 : Fin 3) ≠ 2), hB2, Nat.cast_zero,
      Nat.cast_one, zero_mul, zero_mul, one_mul, zero_add, zero_add,
      show (2 : Fin 3) = Fin.last 2 from rfl, zeroSumAugment_last, Fin.sum_univ_two] at hq
    refine ⟨q, ?_⟩
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, sub_zero]
    linarith
  · rw [ite_eq_right hB2]
    have hB2_0 : B i₀ 2 = 0 := (hBb.1 i₀ 2).resolve_right hB2
    let c : Fin 2 → ℤ :=
      ![(B i₀ 2 : ℤ) - (B i₀ 0 : ℤ) - 1, (B i₀ 2 : ℤ) - (B i₀ 1 : ℤ) - 1]
    have hc_ne : c ≠ 0 := fun h0 ↦ by
      have hc0 := congrFun h0 0
      simp only [c, Matrix.cons_val_zero, Pi.zero_apply, hB2_0, Nat.cast_zero, zero_sub] at hc0
      have : (0 : ℤ) ≤ B i₀ 0 := Int.natCast_nonneg _; omega
    rw [setIntegral_rademacher_cexp_ite (by omega : 1 ≤ 3) hAb hBb c fun z ↦ ?_,
      ite_eq_right hc_ne]
    obtain ⟨q₀, hq₀⟩ := hcong_i0 z
    obtain ⟨q₁, hq₁⟩ := two_pi_int_torusMod2Pi_linear_two
      ((B i₀ 2 : ℤ) - (B i₀ 0 : ℤ) - 1) ((B i₀ 2 : ℤ) - (B i₀ 1 : ℤ) - 1)
      (0 : Fin 2) (1 : Fin 2) z
    refine ⟨q₀ + q₁, ?_⟩
    have hω_sub := sum_three_zeroSumAugment_neg_sub (B i₀)
      (constrainedOmega (m := 3) (k₁ := 2) (k₂ := 2) z)
    rw [Fin.sum_univ_two]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub, Int.cast_natCast,
      Int.cast_one]
    simp only [constrainedOmega_def,
      show (Fin.natAdd (2 + 1 - 3) (0 : Fin 2) : Fin 2) = 0 from rfl,
      show (Fin.natAdd (2 + 1 - 3) (1 : Fin 2) : Fin 2) = 1 from rfl] at hq₀ hω_sub ⊢
    push_cast at hq₁ ⊢; linear_combination hq₀ + hω_sub + hq₁

private lemma sum_validPartitionMatrices_three_eq_perm {α : Type*} [AddCommMonoid α]
    (f : Matrix (Fin 3) (Fin 3) ℕ → α) :
    ∑ M ∈ validPartitionMatrices 3 3, f M = ∑ σ : Equiv.Perm (Fin 3), f (permMat σ) := by
  have hperm_mem (σ : Equiv.Perm (Fin 3)) : permMat σ ∈ validPartitionMatrices 3 3 := by
    rw [mem_validPartitionMatrices]
    refine ⟨fun i j ↦ by dsimp [permMat]; split_ifs <;> simp,
      fun i ↦ ⟨σ i, by simp [permMat]⟩, fun j ↦ ?_⟩
    simp only [permMat, Matrix.of_apply, show ∀ i, (σ i = j ↔ i = σ.symm j) from fun i ↦
      (Equiv.eq_symm_apply σ).symm, sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hperm_inj : Function.Injective permMat := fun σ₁ σ₂ h ↦ Equiv.ext fun i ↦ by
    have h1 := congrFun (congrFun h i) (σ₁ i)
    simp only [permMat, Matrix.of_apply, ↓reduceIte] at h1
    exact (by_contra fun hne ↦ by simp [hne] at h1 : σ₂ i = σ₁ i).symm
  have hperm_surj : ∀ A ∈ validPartitionMatrices 3 3, ∃ σ, permMat σ = A := fun A hA ↦ by
    have hAb := mem_validPartitionMatrices.mp hA
    let e := Equiv.ofBijective (colOwner hAb)
      ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨colOwner_surjective hAb, rfl⟩)
    refine ⟨e.symm, Matrix.ext fun i j ↦ ?_⟩
    have hij : e.symm i = j ↔ A i j = 1 := by
      rw [Equiv.symm_apply_eq]; exact eq_colOwner_iff hAb
    rcases hAb.1 i j with h0 | h1 <;> [simp [permMat, hij, h0]; simp [permMat, hij, h1]]
  exact (Finset.sum_nbij permMat (fun σ _ ↦ hperm_mem σ) (fun _ _ _ _ h ↦ hperm_inj h)
    (fun M hM ↦ let ⟨σ, hσ⟩ := hperm_surj M hM; ⟨σ, Finset.mem_univ _, hσ⟩)
    (fun _ _ ↦ rfl)).symm

private lemma card_perm_fin3_fix2 :
    (univ.filter fun τ : Equiv.Perm (Fin 3) ↦ τ 2 = 2).card = 2 := by
  have hlt (σ : Equiv.Perm (Fin 3)) (hσ : σ 2 = 2) (i : Fin 2) : (σ i.castSucc).1 < 2 :=
    Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ i.castSucc).2) fun h ↦
      (Fin.castSucc_lt_last i).ne (σ.injective (hσ.symm ▸ Fin.ext h))
  let extFun (τ : Equiv.Perm (Fin 2)) (i : Fin 3) : Fin 3 :=
    if h : i.1 < 2 then (τ ⟨i.1, h⟩).castSucc else 2
  have hext_inv (τ₁ τ₂ : Equiv.Perm (Fin 2)) (h : ∀ j, τ₁ (τ₂ j) = j) (i : Fin 3) :
      extFun τ₁ (extFun τ₂ i) = i := by
    by_cases hi : i.1 < 2
    · have h2 : ((τ₂ ⟨i.1, hi⟩).castSucc : Fin 3).1 < 2 := (τ₂ ⟨i.1, hi⟩).2
      simp only [extFun, dite_eq_left hi, Fin.val_castSucc, dite_eq_left h2, Fin.eta, h]
      exact Fin.ext rfl
    · have hi2 : i = 2 := Fin.ext (by omega)
      subst hi2; simp [extFun]
  let e : Equiv.Perm (Fin 2) ≃ {τ : Equiv.Perm (Fin 3) // τ 2 = 2} :=
    { toFun := fun τ ↦ ⟨⟨extFun τ, extFun τ.symm,
        hext_inv τ.symm τ (fun j ↦ τ.symm_apply_apply j),
        hext_inv τ τ.symm (fun j ↦ τ.apply_symm_apply j)⟩, by simp [extFun]⟩
      invFun := fun τ ↦ ⟨fun i ↦ ⟨(τ.1 i.castSucc).1, hlt τ.1 τ.2 i⟩,
        fun i ↦ ⟨(τ.1.symm i.castSucc).1, hlt τ.1.symm (τ.1.symm_apply_eq.mpr τ.2.symm) i⟩,
        fun i ↦ Fin.ext <| by simp, fun i ↦ Fin.ext <| by simp⟩
      left_inv := fun τ ↦ Equiv.ext fun i ↦ Fin.ext <| by
        simp only [Equiv.coe_fn_mk, Fin.val_castSucc, extFun, dite_eq_left i.2, Fin.eta]
      right_inv := fun τ ↦ Subtype.ext <| Equiv.ext fun x ↦ by
        by_cases hx : x.1 < 2
        · have hx' : (⟨x.1, hx⟩ : Fin 2).castSucc = x := Fin.ext rfl
          simp only [Equiv.coe_fn_mk, extFun, dite_eq_left hx, hx']
          exact Fin.ext rfl
        · have hx2 : x = 2 := Fin.ext (by omega)
          subst hx2
          simp only [Equiv.coe_fn_mk, extFun, show ¬((2 : Fin 3).1 < 2) by omega, ↓reduceDIte]
          exact τ.2.symm }
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]
  decide

private lemma asympCovLayer_rademacher_three_inner
    (A : Matrix (Fin 3) (Fin 3) ℕ) (hA : A ∈ validPartitionMatrices 3 3) :
    (∑ B ∈ validPartitionMatrices 3 3,
      if hAb : IsBinaryPartitionMatrix A then
        ∫ z in torusBox 2,
          bltWeight rademacherFilter 1 1 (constrainedTheta (by omega : 1 ≤ 3) hAb B z) *
            conj (bltWeight rademacherFilter 1 1
              (constrainedOmega (m := 3) (k₁ := 2) (k₂ := 2) z)) *
            blockPolyspectrumProd rademacherWhiteNoise rademacherSeqMeasure A B
              (constrainedTheta (by omega : 1 ≤ 3) hAb B z)
              (constrainedOmega (m := 3) (k₁ := 2) (k₂ := 2) z) ∂(torusMeasure 2)
      else 0) = 2 * ((2 * Real.pi) ^ 2 : ℂ) := by
  have hAb := (mem_validPartitionMatrices (m := 3) (n := 3)).mp hA
  simp only [hAb, ↓reduceDIte]
  have hsum_eq :
      (∑ B ∈ validPartitionMatrices 3 3,
        ∫ z in torusBox 2,
          bltWeight rademacherFilter 1 1 (constrainedTheta (by omega : 1 ≤ 3) hAb B z) *
            conj (bltWeight rademacherFilter 1 1
              (constrainedOmega (m := 3) (k₁ := 2) (k₂ := 2) z)) *
            blockPolyspectrumProd rademacherWhiteNoise rademacherSeqMeasure A B
              (constrainedTheta (by omega : 1 ≤ 3) hAb B z)
              (constrainedOmega (m := 3) (k₁ := 2) (k₂ := 2) z) ∂(torusMeasure 2)) =
      ∑ B ∈ validPartitionMatrices 3 3,
        if B (colOwner hAb (Fin.last 2)) 2 = 1 then ((2 * Real.pi) ^ 2 : ℂ) else 0 :=
    Finset.sum_congr rfl fun B hB ↦
      rademacher_three_term hAb ((mem_validPartitionMatrices (m := 3) (n := 3)).mp hB)
  rw [hsum_eq, sum_validPartitionMatrices_three_eq_perm]
  let i₀ := colOwner hAb (Fin.last 2)
  have hrew : (∑ σ : Equiv.Perm (Fin 3), if permMat σ i₀ 2 = 1 then ((2 * Real.pi) ^ 2 : ℂ)
      else 0) = ∑ τ : Equiv.Perm (Fin 3), if τ 2 = 2 then ((2 * Real.pi) ^ 2 : ℂ) else 0 :=
    (Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i₀ (2 : Fin 3))) _ _ fun τ ↦ by
      simp [permMat, Equiv.Perm.mul_apply, Equiv.swap_apply_left]).symm
  rw [hrew, ← sum_filter, sum_const, card_perm_fin3_fix2, nsmul_eq_mul]; norm_num

private lemma asympCovLayer_rademacher_three :
    asympCovLayer rademacherWhiteNoise rademacherSeqMeasure
      (bltWeight rademacherFilter 1 1) (bltWeight rademacherFilter 1 1) 3 (by omega) =
      (2 * (2 * Real.pi) ^ 4 : ℂ) := by
  rw [asympCovLayer_def, Finset.sum_congr rfl asympCovLayer_rademacher_three_inner,
    sum_validPartitionMatrices_three_eq_perm, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin]
  norm_num [Nat.factorial]; ring

theorem asympVar_rademacherWhiteNoise_bltWeight_one_one :
    asympVar rademacherWhiteNoise rademacherSeqMeasure (bltWeight rademacherFilter 1 1) = 0 := by
  rw [asympVar_def, asympCov_def, show min (2 + 1) (2 + 1) = 3 by decide,
    show Finset.Icc 1 3 = {1, 2, 3} by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.sum_insert, Finset.sum_singleton,
    Nat.reduceEqDiff, OfNat.one_ne_ofNat, or_self, not_false_eq_true]
  rw [dite_eq_left (by omega : 1 ≤ 1), dite_eq_left (by omega : 1 ≤ 2),
    dite_eq_left (by omega : 1 ≤ 3), asympCovLayer_rademacher_one, asympCovLayer_rademacher_two,
    asympCovLayer_rademacher_three]
  norm_num

/-- Bi-infinite Rademacher white noise satisfies all standing linear-process hypotheses
(`IsTwoSidedIID`, centered, `L^p`, weighted filter summability, nonvanishing transfer function)
yet has `asympVar X P (bltWeight ψ 1 1) = 0` at `(1, 1) ∈ bltFreqGrid 1`. -/
theorem rademacherWhiteNoise_counterexample :
    IsProbabilityMeasure rademacherSeqMeasure ∧
    IsTwoSidedIID rademacherInnov rademacherSeqMeasure ∧
    (∫ ω, rademacherInnov 0 ω ∂rademacherSeqMeasure = 0) ∧
    (∀ p : ℝ≥0∞, MemLp (rademacherInnov 0) p rademacherSeqMeasure) ∧
    Summable (fun n : ℤ ↦ |(n : ℝ)| ^ 7 * |rademacherFilter n|) ∧
    (∀ θ : ℝ, filterTransferFun rademacherFilter θ ≠ 0) ∧
    ((1, 1) ∈ bltFreqGrid 1) ∧
    asympVar rademacherWhiteNoise rademacherSeqMeasure (bltWeight rademacherFilter 1 1) = 0 :=
  ⟨isProbabilityMeasure_rademacherSeqMeasure, isTwoSidedIID_rademacherInnov,
    integral_rademacherInnov_zero, memLp_rademacherInnov, summable_rademacherFilter_pow_seven,
    fun θ ↦ by rw [filterTransferFun_rademacherFilter]; exact one_ne_zero,
    mem_bltFreqGrid_iff.mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by decide⟩,
    asympVar_rademacherWhiteNoise_bltWeight_one_one⟩

end RademacherCounterexample

end Papers.arxiv_2410_15187
