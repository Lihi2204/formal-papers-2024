module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinhao Fan, Shreesh P Mysore, "Quantifying
   information stored in synaptic connections rather than in firing activities of neural
   networks", arXiv:2411.17692 (v1), https://arxiv.org/abs/2411.17692v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2411_17692.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Exchangeable Covariance Spectra, Distributed Coding, and Synaptic Synergy

Simulation covariance spectra (Sets 1–3), single-synapse MI positivity and monotonicity in `N`,
disjoint additivity, shared-neuron synergy, and non-vacuity under standard Lean axioms
(`arXiv:2411.17692v1`, Sections 3.1–3.3, 4.1–4.3, and 5.1, `manuscript.tex` lines 371–509 and
553–601). Source discrepancies: None. -/

@[expose] public section
namespace Papers.arxiv_2411_17692
open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Matrix

/-! ### 1. Simulation covariance matrices, eigenvalues, and PSD/PD characterizations -/
/-- Exchangeable covariance matrix with diagonal `σ ^ 2` and off-diagonal `σ ^ 2 * ρ`. -/
noncomputable def exchangeableCov (ι : Type*) [DecidableEq ι] (σ ρ : ℝ) : Matrix ι ι ℝ :=
  σ ^ 2 • Matrix.equicorr ι ρ
/-- Definitional unfolding of `exchangeableCov`. -/
theorem exchangeableCov_def (ι : Type*) [DecidableEq ι] (σ ρ : ℝ) :
    exchangeableCov ι σ ρ = σ ^ 2 • Matrix.equicorr ι ρ := rfl
@[simp] theorem exchangeableCov_apply_diag {ι : Type*} [DecidableEq ι] (σ ρ : ℝ) (i : ι) :
    exchangeableCov ι σ ρ i i = σ ^ 2 := by simp [exchangeableCov_def]
@[simp] theorem exchangeableCov_apply_offDiag {ι : Type*} [DecidableEq ι] (σ ρ : ℝ) {i j : ι}
    (hij : i ≠ j) : exchangeableCov ι σ ρ i j = σ ^ 2 * ρ := by simp [exchangeableCov_def, hij]
/-- At `ρ = 0`, `exchangeableCov ι σ 0` equals `σ ^ 2 • 1`. -/
theorem exchangeableCov_zero_rho (ι : Type*) [DecidableEq ι] (σ : ℝ) :
    exchangeableCov ι σ 0 = σ ^ 2 • 1 := by ext i j; by_cases h : i = j <;> simp [h]
/-- Symmetry of `exchangeableCov`. -/
theorem isSymm_exchangeableCov (ι : Type*) [DecidableEq ι] (σ ρ : ℝ) :
    (exchangeableCov ι σ ρ).IsSymm := by ext i j; by_cases h : i = j <;> simp [h, eq_comm]
/-- Constant all-ones vector on `ι`. -/
def onesVec (ι : Type*) : ι → ℝ := fun _ ↦ 1
/-- Definitional unfolding of `onesVec`. -/
theorem onesVec_def (ι : Type*) : onesVec ι = fun _ ↦ 1 := rfl
@[simp, grind =] theorem onesVec_apply (ι : Type*) (i : ι) : onesVec ι i = 1 := rfl
/-- On a nonempty index type `ι`, `onesVec ι` is nonzero. -/
theorem onesVec_ne_zero (ι : Type*) [Nonempty ι] : onesVec ι ≠ 0 := fun h ↦ by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; simpa [onesVec_apply] using congrFun h i₀
/-- Zero-sum hyperplane `{v : ι → ℝ | ∑ i, v i = 0}` of codimension one. -/
def zeroSumHyperplane (ι : Type*) [Fintype ι] : Submodule ℝ (ι → ℝ) where
  carrier := {v | ∑ i, v i = 0}
  add_mem' ha hb := by simp_all [Set.mem_ofPred_eq, Finset.sum_add_distrib]
  zero_mem' := by simp
  smul_mem' _ _ hv := by simp_all [Set.mem_ofPred_eq, ← Finset.mul_sum]
@[simp, grind =] theorem mem_zeroSumHyperplane_iff {ι : Type*} [Fintype ι] {v : ι → ℝ} :
    v ∈ zeroSumHyperplane ι ↔ ∑ i, v i = 0 := Iff.rfl
/-- Dimension `Fintype.card ι - 1` of `zeroSumHyperplane ι`. -/
theorem finrank_zeroSumHyperplane (ι : Type*) [Fintype ι] :
    Module.finrank ℝ (zeroSumHyperplane ι) = Fintype.card ι - 1 := by
  classical
  by_cases hne : Nonempty ι
  · let f := Fintype.linearCombination ℝ (fun _ : ι ↦ (1 : ℝ))
    have hrk := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr fun r ↦ ⟨Pi.single hne.some r, by simp [f]⟩, finrank_top,
      Module.finrank_self, Module.finrank_fintype_fun_eq_card, show LinearMap.ker f =
        zeroSumHyperplane ι by ext v; simp [f, Fintype.linearCombination_apply]] at hrk; omega
  · have hemp := not_nonempty_iff.mp hne
    rw [show zeroSumHyperplane ι = ⊥ from eq_bot_iff.mpr fun x _ ↦ by ext i; exact hemp.elim i,
      finrank_bot, Fintype.card_eq_zero_iff.mpr hemp]
private lemma equicorr_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ℝ) (v : ι → ℝ)
    (i : ι) : (Matrix.equicorr ι ρ *ᵥ v) i = (1 - ρ) * v i + ρ * ∑ j, v j := by
  rw [Matrix.equicorr_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]; simp [Matrix.mulVec, dotProduct]
/-- All-ones eigenvector identity for `exchangeableCov`. -/
theorem exchangeableCov_mulVec_onesVec {ι : Type*} [Fintype ι] [DecidableEq ι] (σ ρ : ℝ) :
    exchangeableCov ι σ ρ *ᵥ onesVec ι =
      (σ ^ 2 * (1 + ((Fintype.card ι : ℝ) - 1) * ρ)) • onesVec ι := by
  ext i; rw [exchangeableCov_def, Matrix.smul_mulVec, Pi.smul_apply, equicorr_mulVec_apply]
  simp only [Pi.smul_apply, smul_eq_mul, onesVec_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]; ring
/-- Zero-sum hyperplane eigenspace identity for `exchangeableCov`. -/
theorem exchangeableCov_mulVec_of_sum_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (σ ρ : ℝ)
    {v : ι → ℝ} (hv : ∑ i, v i = 0) : exchangeableCov ι σ ρ *ᵥ v = (σ ^ 2 * (1 - ρ)) • v := by
  ext i; rw [exchangeableCov_def, Matrix.smul_mulVec, Pi.smul_apply, equicorr_mulVec_apply, hv]
  simp only [Pi.smul_apply, smul_eq_mul]; ring
private lemma equicorr_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (Matrix.equicorr ι ρ *ᵥ x) = (1 - ρ) * (∑ i, x i ^ 2) + ρ * (∑ i, x i) ^ 2 := by
  simp only [dotProduct, equicorr_mulVec_apply, mul_add, Finset.sum_add_distrib]
  simp_rw [mul_left_comm (x _), ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
/-- Exact positive-semidefiniteness characterization for `exchangeableCov`. -/
theorem posSemidef_exchangeableCov_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {σ : ℝ} (hσ : σ ≠ 0) (ρ : ℝ) :
    (exchangeableCov ι σ ρ).PosSemidef ↔ -1 / ((Fintype.card ι : ℝ) - 1) ≤ ρ ∧ ρ ≤ 1 := by
  have hs2 := sq_pos_of_ne_zero hσ; have hden : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ Fintype.card ι by exact_mod_cast hcard]
  rw [show (exchangeableCov ι σ ρ).PosSemidef ↔ (Matrix.equicorr ι ρ).PosSemidef from ⟨fun h ↦ by
    simpa [exchangeableCov_def, smul_smul, hs2.ne'] using h.smul (inv_pos.mpr hs2).le,
    fun h ↦ h.smul hs2.le⟩, ← show 0 ≤ 1 + ((Fintype.card ι : ℝ) - 1) * ρ ↔ -1 / ((Fintype.card ι
      : ℝ) - 1) ≤ ρ from by rw [div_le_iff₀ hden]; constructor <;> intro <;> linarith]
  refine ⟨fun hpsd ↦ ?_, fun ⟨hlow, hρ1⟩ ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_equicorr ι ρ) fun x ↦ ?_⟩
  · obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
    let x₁ : ι → ℝ := Pi.single a 1 - Pi.single b 1; have hq₁ := hpsd.dotProduct_mulVec_nonneg x₁
    have hsq (i : ι) : x₁ i ^ 2 = (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
      by_cases ha : i = a <;> by_cases hb : i = b <;> simp_all [x₁]
    rw [star_trivial, equicorr_quadForm, show ∑ i, x₁ i = 0 by simp [x₁], show ∑ i, x₁ i ^ 2 = 2
      by simp [hsq, Finset.sum_add_distrib]; norm_num] at hq₁
    have hq₂ := hpsd.dotProduct_mulVec_nonneg (onesVec ι)
    simp only [star_trivial, equicorr_quadForm, onesVec_apply, one_pow, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one] at hq₂
    exact ⟨by nlinarith, by linarith⟩
  · rw [star_trivial, equicorr_quadForm]
    have hS₂ := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (x i)
    by_cases hρ0 : 0 ≤ ρ
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hρ1) hS₂) (mul_nonneg hρ0 (sq_nonneg _))
    · have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
      simp only [Finset.card_univ] at hcs
      linarith [mul_le_mul_of_nonpos_left hcs (lt_of_not_ge hρ0).le, mul_nonneg hlow hS₂]
/-- Exact positive-definiteness characterization for `exchangeableCov`. -/
theorem posDef_exchangeableCov_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {σ : ℝ} (hσ : σ ≠ 0) (ρ : ℝ) :
    (exchangeableCov ι σ ρ).PosDef ↔ -1 / ((Fintype.card ι : ℝ) - 1) < ρ ∧ ρ < 1 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega); have hs2 := sq_pos_of_ne_zero hσ
  have hden : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ Fintype.card ι by exact_mod_cast hcard]
  rw [show (exchangeableCov ι σ ρ).PosDef ↔ (Matrix.equicorr ι ρ).PosDef from
    ⟨fun h ↦ by simpa [exchangeableCov_def, smul_smul, hs2.ne'] using h.smul (inv_pos.mpr hs2),
     fun h ↦ h.smul hs2⟩, Matrix.posDef_equicorr_iff, or_iff_right (by omega), and_comm]
  exact and_congr (by rw [div_lt_iff₀ hden]; constructor <;> intro <;> linarith) Iff.rfl
/-- Every uncorrelated exchangeable matrix (`ρ = 0`, `σ ≠ 0`) is positive definite. -/
theorem posDef_exchangeableCov_zero_rho {ι : Type*} [DecidableEq ι] {σ : ℝ} (hσ : σ ≠ 0) :
    (exchangeableCov ι σ 0).PosDef :=
  (exchangeableCov_zero_rho ι σ).symm ▸ Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)
private lemma posSemidef_allOnes {ι : Type*} [Finite ι] :
    (Matrix.of (fun _ _ : ι ↦ (1 : ℝ))).PosSemidef := by
  cases nonempty_fintype ι
  simpa [Matrix.vecMulVec] using Matrix.posSemidef_vecMulVec_self_star fun _ ↦ (1 : ℝ)
/-- Covariance validity (PSD) for Simulation Set 2. -/
theorem posSemidef_simSet2_cov {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]
    (A : Matrix m ι ℝ) {σ ρ : ℝ} (hEx : (exchangeableCov ι σ ρ).PosSemidef) :
    ((Fintype.card ι : ℝ)⁻¹ • (Aᵀ * A) + exchangeableCov ι σ ρ).PosSemidef :=
  ((A.conjTranspose_eq_transpose_of_trivial ▸ Matrix.posSemidef_conjTranspose_mul_self A).smul
    (by positivity)).add hEx
/-- Positive definiteness for Simulation Set 2 when the exchangeable component is PD. -/
theorem posDef_simSet2_cov {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]
    (A : Matrix m ι ℝ) {σ ρ : ℝ} (hEx : (exchangeableCov ι σ ρ).PosDef) :
    ((Fintype.card ι : ℝ)⁻¹ • (Aᵀ * A) + exchangeableCov ι σ ρ).PosDef :=
  hEx.posSemidef_add ((A.conjTranspose_eq_transpose_of_trivial ▸
    Matrix.posSemidef_conjTranspose_mul_self A).smul (by positivity))
/-- Covariance validity (PSD) for Simulation Set 3. -/
theorem posSemidef_simSet3_cov {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {r : ℝ} (hr : 0 ≤ r) :
    (Q * Matrix.diagonal lam * Qᵀ + r • Matrix.of (fun _ _ : ι ↦ (1 : ℝ))).PosSemidef :=
  (Q.conjTranspose_eq_transpose_of_trivial ▸ (Matrix.PosSemidef.diagonal
    hlam).mul_mul_conjTranspose_same Q).add (posSemidef_allOnes.smul hr)
/-- Positive definiteness for Simulation Set 3 when `Q` is orthogonal and `∀ i, 0 < lam i`. -/
theorem posDef_simSet3_cov {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {r : ℝ}
    (hr : 0 ≤ r) :
    (Q * Matrix.diagonal lam * Qᵀ + r • Matrix.of (fun _ _ : ι ↦ (1 : ℝ))).PosDef := by
  have hQQ := (Matrix.mem_orthogonalGroup_iff ι ℝ).mp hQ
  have hpd : (Q * Matrix.diagonal lam * Qᵀ).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosDef.diagonal hlam).mul_mul_conjTranspose_same fun _ _ hv ↦ by
        simpa [Matrix.vecMul_vecMul, hQQ] using congrArg (· ᵥ* Qᵀ) hv
  exact hpd.add_posSemidef (posSemidef_allOnes.smul hr)
/-! ### 2. Analytical distributed coding: positivity and strict decrease in pattern count `N` -/
/-- Closed-form single-synapse Fenton–Wilkinson mutual information in `a` and `N`. -/
noncomputable def isotropicSingleMI (a : ℝ) (N : ℕ) : ℝ :=
  2⁻¹ * (Real.log (((N : ℝ) / ((N : ℝ) - 1)) ^ 2 * (1 + a / ((N : ℝ) - 1)) / (1 + a / N)) +
    Real.log (Real.log (1 + a / N) / Real.log (1 + a / ((N : ℝ) - 1))))
/-- Definitional unfolding of `isotropicSingleMI`. -/
theorem isotropicSingleMI_def (a : ℝ) (N : ℕ) : isotropicSingleMI a N = 2⁻¹ *
    (Real.log (((N : ℝ) / ((N : ℝ) - 1)) ^ 2 * (1 + a / ((N : ℝ) - 1)) / (1 + a / N)) +
      Real.log (Real.log (1 + a / N) / Real.log (1 + a / ((N : ℝ) - 1)))) := rfl
/-- Logarithmic pair variance `pairLogVar (exchangeableCov ι σ ρ) i j` for `i ≠ j`. -/
theorem pairLogVar_exchangeableCov {ι : Type*} [DecidableEq ι] (σ ρ : ℝ) {i j : ι} (hij : i ≠ j) :
    pairLogVar (exchangeableCov ι σ ρ) i j = 2 * σ ^ 2 * (1 + ρ) := by
  rw [pairLogVar_def, exchangeableCov_apply_diag, exchangeableCov_apply_diag,
    exchangeableCov_apply_offDiag σ ρ hij]; ring
private lemma sum_const_erase_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hcard : 2 ≤ Fintype.card κ) (l : κ) (x : ℝ) :
    (∑ _ ∈ Finset.univ.erase l, x) = ((Fintype.card κ : ℝ) - 1) * x := by
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card κ), Nat.cast_one]
private lemma fwLogVar_const_exchangeable {κ ι : Type*} [Fintype κ] (hcard : 2 ≤ Fintype.card κ)
    (m₀ : EuclideanSpace ℝ ι) (S₀ : Matrix ι ι ℝ) (l : κ) (i j : ι) :
    let μ := fun _ : κ ↦ m₀; let S := fun _ : κ ↦ S₀; let a := Real.exp (pairLogVar S₀ i j) - 1
    let c := Real.exp (m₀ i + m₀ j + pairLogVar S₀ i j / 2); let N : ℝ := Fintype.card κ
    weightM1 μ S i j = N * c ∧ weightM1Except μ S l i j = (N - 1) * c ∧
      fwLogVar μ S i j = Real.log (1 + a / N) ∧ fwLogVarExcept μ S l i j =
        Real.log (1 + a / (N - 1)) ∧ fwLogMean μ S i j - fwLogMeanExcept μ S l i j =
        Real.log (N / (N - 1)) - 2⁻¹ * (Real.log (1 + a / N) - Real.log (1 + a / (N - 1))) := by
  classical
  intro μ S a c N; have hc : 0 < c := Real.exp_pos _
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast (by omega : 0 < Fintype.card κ)
  have hN1 : 0 < N - 1 := by linarith [show (2 : ℝ) ≤ N by dsimp only [N]; exact_mod_cast hcard]
  have hexp2 : Real.exp (2 * (m₀ i + m₀ j) + pairLogVar S₀ i j) = c ^ 2 := by
    dsimp only [c]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hM1 : weightM1 μ S i j = N * c := by simp [weightM1_def, μ, S, c, N]
  have hM1Ex := (weightM1Except_eq_sum_erase μ S l i j).trans (sum_const_erase_eq hcard l c)
  have hr : weightM2 μ S i j / (weightM1 μ S i j) ^ 2 = a / N := by rw [hM1, show weightM2 μ S
    i j = N * (a * c ^ 2) by simp [weightM2_def, μ, S, a, hexp2, N]]; field_simp [hc.ne', hN.ne']
  have hrEx : weightM2Except μ S l i j / (weightM1Except μ S l i j) ^ 2 = a / (N - 1) := by
    rw [hM1Ex, weightM2Except_eq_sum_erase, show (∑ k ∈ Finset.univ.erase l, _) = (N - 1) * (a *
      c ^ 2) by convert sum_const_erase_eq hcard l (a * c ^ 2) using 2; simp [μ, S, a, hexp2]]
    dsimp only [N] at hN1 ⊢; field_simp [hc.ne', hN1.ne']
  refine ⟨hM1, hM1Ex, by rw [fwLogVar_def, hr], by rw [fwLogVarExcept_def, hrEx], ?_⟩
  rw [fwLogMean_def, fwLogMeanExcept_def, hr, hrEx, hM1, hM1Ex, Real.log_mul hN.ne' hc.ne',
    Real.log_mul hN1.ne' hc.ne', Real.log_div hN.ne' hN1.ne']; ring
/-- Reduction of `fwMutualInfoSingle` on exchangeable patterns to `isotropicSingleMI`. -/
theorem fwMutualInfoSingle_eq_isotropicSingleMI {κ ι : Type*} [Fintype κ] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card κ) (m₀ : EuclideanSpace ℝ ι) {σ ρ : ℝ} (hσ : σ ≠ 0) (hρ : -1 < ρ)
    (l : κ) {i j : ι} (hij : i ≠ j) :
    fwMutualInfoSingle (fun _ : κ ↦ m₀) (fun _ : κ ↦ exchangeableCov ι σ ρ) l i j =
      isotropicSingleMI (Real.exp (2 * σ ^ 2 * (1 + ρ)) - 1) (Fintype.card κ) := by
  let a := Real.exp (2 * σ ^ 2 * (1 + ρ)) - 1; have ha : 0 < a := sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (mul_pos (mul_pos two_pos (sq_pos_of_ne_zero hσ)) (by linarith)))
  have hN : (0 : ℝ) < Fintype.card κ := by exact_mod_cast (by omega : 0 < Fintype.card κ)
  have hN1 : (0 : ℝ) < (Fintype.card κ : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ Fintype.card κ by exact_mod_cast hcard]
  have hv := Real.log_pos (lt_add_of_pos_right 1 (div_pos ha hN))
  have hvEx := Real.log_pos (lt_add_of_pos_right 1 (div_pos ha hN1))
  obtain ⟨_, _, hvar, hvarEx, hmean⟩ :=
    fwLogVar_const_exchangeable hcard m₀ (exchangeableCov ι σ ρ) l i j
  rw [pairLogVar_exchangeableCov σ ρ hij] at hvar hvarEx hmean
  rw [fwMutualInfoSingle_def, hmean, fwLogStd_def, fwLogStdExcept_def, hvar, hvarEx,
    Real.log_sqrt hv.le, Real.log_sqrt hvEx.le, isotropicSingleMI_def,
    Real.log_div (mul_pos (pow_pos (div_pos hN hN1) 2) (add_pos zero_lt_one (div_pos ha
      hN1))).ne' (add_pos zero_lt_one (div_pos ha hN)).ne', Real.log_mul (pow_pos (div_pos hN
      hN1) 2).ne' (add_pos zero_lt_one (div_pos ha hN1)).ne', Real.log_pow, Real.log_div
      hN.ne' hN1.ne', Real.log_div hv.ne' hvEx.ne']; push_cast; ring
private lemma strictMonoOn_Ioi {f f' : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (hp : ∀ x, 0 < x → 0 < f' x) : StrictMonoOn f (Ioi 0) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0) (fun x hx ↦ (hd x
    hx).continuousAt.continuousWithinAt) (fun x hx ↦ (hd x (by rwa [interior_Ioi] at
    hx)).hasDerivWithinAt) fun x hx ↦ hp x (by rwa [interior_Ioi] at hx)
private noncomputable def isoAuxG (s : ℝ) : ℝ :=
  3 * Real.log s - Real.log (s + 1) + Real.log (Real.log (1 + 1 / s))
private noncomputable def isoAuxGp (s : ℝ) : ℝ :=
  3 / s - (s + 1)⁻¹ - (s * (s + 1) * Real.log (1 + 1 / s))⁻¹
private lemma hasDerivAt_log_one_add_inv {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t ↦ Real.log (1 + 1 / t)) (-(s * (s + 1))⁻¹) s := by
  simp only [one_div]
  convert ((hasDerivAt_inv hs.ne').const_add 1).log (by positivity) using 1
  field_simp [hs.ne', (by linarith : s + 1 ≠ 0)]
private lemma hasDerivAt_isoAuxG {s : ℝ} (hs : 0 < s) : HasDerivAt isoAuxG (isoAuxGp s) s := by
  have hs1 : s + 1 ≠ 0 := by linarith
  have hL := Real.log_pos (lt_add_of_pos_right 1 (one_div_pos.mpr hs))
  change HasDerivAt (fun t ↦ 3 * Real.log t - Real.log (t + 1) + Real.log (Real.log (1 + 1 / t)))
    (isoAuxGp s) s
  convert (((Real.hasDerivAt_log hs.ne').const_mul 3).fun_sub (((hasDerivAt_id' s).add_const
    1).log hs1)).fun_add ((hasDerivAt_log_one_add_inv hs).log hL.ne') using 1
  dsimp only [isoAuxGp]; set L := Real.log (1 + 1 / s); field_simp [hs.ne', hs1, hL.ne']; ring
private lemma strictAntiOn_isoAuxGp : StrictAntiOn isoAuxGp (Ioi 0) := by
  let gpp (s : ℝ) : ℝ := -(1 / s) ^ 2 * ((3 * (1 / s) ^ 2 + 6 * (1 / s) + 2) *
      (Real.log (1 + 1 / s)) ^ 2 - ((1 / s) ^ 2 + 2 * (1 / s)) * Real.log (1 + 1 / s) +
      (1 / s) ^ 2) / ((1 + 1 / s) ^ 2 * (Real.log (1 + 1 / s)) ^ 2)
  have hd {s : ℝ} (hs : 0 < s) : HasDerivAt isoAuxGp (gpp s) s := by
    have hs1 : s + 1 ≠ 0 := by linarith
    have hL := Real.log_pos (lt_add_of_pos_right 1 (one_div_pos.mpr hs))
    have hd_p : HasDerivAt (fun t ↦ t * (t + 1) * Real.log (1 + 1 / t))
        ((2 * s + 1) * Real.log (1 + 1 / s) - 1) s := by
      convert ((hasDerivAt_id' s).fun_mul ((hasDerivAt_id' s).add_const 1)).fun_mul
        (hasDerivAt_log_one_add_inv hs) using 1; field_simp [hs.ne', hs1]; ring
    change HasDerivAt (fun t ↦ 3 / t - (t + 1)⁻¹ - (t * (t + 1) * Real.log (1 + 1 / t))⁻¹)
      (gpp s) s
    convert ((by simpa only [div_eq_mul_inv] using (hasDerivAt_inv hs.ne').const_mul 3 :
        HasDerivAt (fun t ↦ 3 / t) _ s).fun_sub (((hasDerivAt_id' s).add_const 1).inv
          hs1)).fun_sub (hd_p.inv (mul_ne_zero (mul_ne_zero hs.ne' hs1) hL.ne')) using 1
    dsimp only [gpp]; set L := Real.log (1 + 1 / s); field_simp [hs.ne', hs1, hL.ne']; ring
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0) (fun s hs ↦
    (hd hs).continuousAt.continuousWithinAt) (fun s hs ↦ (hd (by rwa [interior_Ioi] at
    hs)).hasDerivWithinAt) fun s hs ↦ ?_
  set x := 1 / s; set L := Real.log (1 + x)
  have hx : 0 < x := one_div_pos.mpr (by rwa [interior_Ioi] at hs)
  have hL : 0 < L := Real.log_pos (by linarith)
  have hpos : 0 < (3 * x ^ 2 + 6 * x + 2) * L ^ 2 - (x ^ 2 + 2 * x) * L + x ^ 2 := by
    rw [show (3 * x ^ 2 + 6 * x + 2) * L ^ 2 - (x ^ 2 + 2 * x) * L + x ^ 2 =
      ((x / 2 + 1) * L - x) ^ 2 + (11 / 4 * x ^ 2 + 5 * x + 1) * L ^ 2 by ring]; positivity
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hx)) hpos)
    (mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hL))
private lemma isotropicSingleMI_eq_isoAuxG {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N) :
    isotropicSingleMI a N = 2⁻¹ * (isoAuxG (N / a) - isoAuxG (((N : ℝ) - 1) / a)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN]
  let s := (N : ℝ) / a; let s' := ((N : ℝ) - 1) / a
  have hs : 0 < s := div_pos hN0 ha; have hs' : 0 < s' := div_pos hN1 ha
  have h1s : 1 + 1 / s = 1 + a / N := by dsimp only [s]; field_simp [ha.ne', hN0.ne']
  have h1s' : 1 + 1 / s' = 1 + a / ((N : ℝ) - 1) := by
    dsimp only [s']; field_simp [ha.ne', hN1.ne']
  have hL := Real.log_pos (lt_add_of_pos_right 1 (div_pos ha hN0))
  have hL' := Real.log_pos (lt_add_of_pos_right 1 (div_pos ha hN1))
  rw [isotropicSingleMI_def, show ((N : ℝ) / ((N : ℝ) - 1)) ^ 2 * (1 + a / ((N : ℝ) - 1)) /
      (1 + a / N) = (s ^ 3 / (s + 1)) / (s' ^ 3 / (s' + 1)) by
    rw [← h1s, ← h1s', show (N : ℝ) / ((N : ℝ) - 1) = s / s' by
      dsimp only [s, s']; field_simp [ha.ne', hN0.ne', hN1.ne']]
    field_simp [hs.ne', hs'.ne', (by linarith : s + 1 ≠ 0), (by linarith : s' + 1 ≠ 0)],
    Real.log_div (div_pos (pow_pos hs 3) (by linarith)).ne' (div_pos (pow_pos hs' 3)
      (by linarith)).ne', Real.log_div (pow_pos hs 3).ne' (by linarith : s + 1 ≠ 0),
    Real.log_div (pow_pos hs' 3).ne' (by linarith : s' + 1 ≠ 0), Real.log_pow, Real.log_pow,
    Real.log_div hL.ne' hL'.ne']; dsimp only [isoAuxG]; rw [h1s, h1s']; push_cast; ring
/-- Strict positivity of `isotropicSingleMI a N` for all `a > 0` and `N ≥ 2`. -/
theorem isotropicSingleMI_pos {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N) :
    0 < isotropicSingleMI a N := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN]
  have hlt := strictMonoOn_Ioi (fun _ ↦ hasDerivAt_isoAuxG) (fun s hs ↦ by
    have hs1 : 0 < s + 1 := by linarith
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hs hs1)
      (by rw [ne_eq, div_eq_one_iff_eq hs1.ne']; linarith)
    have hlog : (s + 1)⁻¹ < Real.log (1 + 1 / s) := by
      rw [show 1 + 1 / s = (s / (s + 1))⁻¹ by field_simp [hs.ne', hs1.ne'], Real.log_inv]
      linarith [show s / (s + 1) - 1 = -(s + 1)⁻¹ by field_simp [hs1.ne']; ring]
    have hprod : s < s * (s + 1) * Real.log (1 + 1 / s) := by
      simpa [mul_assoc, hs1.ne'] using mul_lt_mul_of_pos_left hlog (mul_pos hs hs1)
    dsimp only [isoAuxGp]; rw [div_eq_mul_inv]
    linarith [inv_pos.mpr hs, inv_strictAnti₀ hs (lt_add_one s), inv_strictAnti₀ hs hprod])
    (div_pos hN1 ha) (div_pos (by linarith) ha) (div_lt_div_of_pos_right (by linarith :
      (N : ℝ) - 1 < N) ha)
  rw [isotropicSingleMI_eq_isoAuxG ha hN]; linarith
/-- Strict decrease of `isotropicSingleMI a N` in pattern count `N` (`N ≥ 2`, `a > 0`). -/
theorem isotropicSingleMI_strictAnti {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N) :
    isotropicSingleMI a (N + 1) < isotropicSingleMI a N := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN]
  let s₀ := ((N : ℝ) - 1) / a; let s₁ := (N : ℝ) / a; let s₂ := ((N : ℝ) + 1) / a
  have hlt₁ : s₀ < s₁ := div_lt_div_of_pos_right (by linarith) ha
  have hslope {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
      ∃ c ∈ Ioo x y, isoAuxG y - isoAuxG x = isoAuxGp c * (y - x) :=
    let ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope isoAuxG isoAuxGp hxy (fun s hs ↦
      (hasDerivAt_isoAuxG (lt_of_lt_of_le hx hs.1)).continuousAt.continuousWithinAt)
      fun s hs ↦ hasDerivAt_isoAuxG (hx.trans hs.1)
    ⟨c, hc, by rw [hs, div_mul_cancel₀ _ (sub_pos.mpr hxy).ne']⟩
  obtain ⟨c₁, hc₁, hslope₁⟩ := hslope (div_pos hN1 ha) hlt₁
  obtain ⟨c₂, hc₂, hslope₂⟩ := hslope ((div_pos hN1 ha).trans hlt₁)
    (div_lt_div_of_pos_right (by linarith) ha : s₁ < s₂)
  have hg_lt : isoAuxG s₂ - isoAuxG s₁ < isoAuxG s₁ - isoAuxG s₀ := by
    rw [hslope₁, hslope₂, show s₂ - s₁ = s₁ - s₀ by dsimp only [s₀, s₁, s₂]; ring]
    exact mul_lt_mul_of_pos_right (strictAntiOn_isoAuxGp ((div_pos hN1 ha).trans hc₁.1)
      (((div_pos hN1 ha).trans hlt₁).trans hc₂.1) (hc₁.2.trans hc₂.1)) (sub_pos.mpr hlt₁)
  rw [isotropicSingleMI_eq_isoAuxG ha hN, isotropicSingleMI_eq_isoAuxG ha (by omega)]
  dsimp only [s₀, s₁, s₂] at hg_lt; push_cast; simp only [add_sub_cancel_right]; linarith
/-- Strict decrease of `isotropicSingleMI a` for arbitrary `2 ≤ N < M`. -/
theorem isotropicSingleMI_lt_of_lt {a : ℝ} (ha : 0 < a) {N M : ℕ} (hN : 2 ≤ N) (hNM : N < M) :
    isotropicSingleMI a M < isotropicSingleMI a N := by
  induction M, hNM using Nat.le_induction with
  | base => exact isotropicSingleMI_strictAnti ha hN
  | succ k _ ih => exact (isotropicSingleMI_strictAnti ha (by omega)).trans ih
/-- Increasing pattern count strictly decreases `fwMutualInfoSingle` on exchangeable patterns. -/
theorem fwMutualInfoSingle_exchangeable_strictAnti {κ₁ κ₂ ι : Type*} [Fintype κ₁] [Fintype κ₂]
    [DecidableEq ι] (hcard₁ : 2 ≤ Fintype.card κ₁) (hlt : Fintype.card κ₁ < Fintype.card κ₂)
    (m₁ m₂ : EuclideanSpace ℝ ι) {σ ρ : ℝ} (hσ : σ ≠ 0) (hρ : -1 < ρ) (l₁ : κ₁) (l₂ : κ₂)
    {i j : ι} (hij : i ≠ j) :
    fwMutualInfoSingle (fun _ : κ₂ ↦ m₂) (fun _ : κ₂ ↦ exchangeableCov ι σ ρ) l₂ i j <
      fwMutualInfoSingle (fun _ : κ₁ ↦ m₁) (fun _ : κ₁ ↦ exchangeableCov ι σ ρ) l₁ i j := by
  rw [fwMutualInfoSingle_eq_isotropicSingleMI hcard₁ m₁ hσ hρ l₁ hij,
    fwMutualInfoSingle_eq_isotropicSingleMI (hcard₁.trans hlt.le) m₂ hσ hρ l₂ hij]
  exact isotropicSingleMI_lt_of_lt (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (mul_pos
    two_pos (sq_pos_of_ne_zero hσ)) (by linarith)))) hcard₁ hlt

/-! ### 3. Synaptic synergy vs. additivity on network motifs & joint non-vacuity -/
private lemma fwLogVar_iso_pos {κ ι : Type*} [Fintype κ] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card κ) (μ : κ → EuclideanSpace ℝ ι) {σ : ℝ} (hσ : σ ≠ 0) (l : κ)
    (a b : ι) : 0 < fwLogVar μ (fun _ ↦ exchangeableCov ι σ 0) a b ∧
      0 < fwLogVarExcept μ (fun _ ↦ exchangeableCov ι σ 0) l a b := by
  classical
  let S : κ → Matrix ι ι ℝ := fun _ ↦ exchangeableCov ι σ 0
  have hpair : 0 < pairLogVar (exchangeableCov ι σ 0) a b := by
    by_cases hab : a = b
    · subst hab; simp only [pairLogVar_def, exchangeableCov_apply_diag]; positivity
    · rw [pairLogVar_exchangeableCov σ 0 hab]; positivity
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨k₀, hk₀⟩ := exists_ne l; have : Nonempty κ := ⟨l⟩
  have hmem := Finset.mem_erase.mpr ⟨hk₀, Finset.mem_univ _⟩
  have hpos (k : κ) := mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hpair))
    (Real.exp_pos (2 * (μ k a + μ k b) + pairLogVar (S k) a b))
  have hm1 : 0 < weightM1Except μ S l a b := weightM1Except_eq_sum_erase μ S l a b ▸
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨k₀, hmem⟩
  have hlog {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < Real.log (1 + x / y ^ 2) :=
    Real.log_pos (lt_add_of_pos_right 1 (div_pos hx (sq_pos_of_pos hy)))
  exact ⟨fwLogVar_def μ S a b ▸ hlog (weightM2_def μ S a b ▸ Finset.sum_pos (fun k _ ↦ hpos k)
    Finset.univ_nonempty) (weightM1_pos μ S a b), fwLogVarExcept_def μ S l a b ▸ hlog
    (weightM2Except_eq_sum_erase μ S l a b ▸ Finset.sum_pos (fun k _ ↦ hpos k) ⟨k₀, hmem⟩) hm1⟩
/-- Exact additivity and PD for disjoint motifs (`{i, j} ∩ {m, n} = ∅`), isotropic `ρ = 0`. -/
theorem fwMutualInfoPair_disjoint_eq_add {κ ι : Type*} [Fintype κ] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card κ) (μ : κ → EuclideanSpace ℝ ι) {σ : ℝ} (hσ : σ ≠ 0) (l : κ)
    {i j m n : ι} (hdisj : Disjoint ({i, j} : Finset ι) {m, n}) :
    let S : κ → Matrix ι ι ℝ := fun _ ↦ exchangeableCov ι σ 0
    (fwEnsembleCov μ S ![(i, j), (m, n)]).PosDef ∧
      (fwEnsembleCovExcept μ S l ![(i, j), (m, n)]).PosDef ∧
      fwMutualInfoPair μ S l i j m n =
        fwMutualInfoSingle μ S l i j + fwMutualInfoSingle μ S l m n := by
  classical
  intro S; have hsymm (k : κ) : (S k).IsSymm := isSymm_exchangeableCov ι σ 0
  have hne (x y : ι) (hx : x ∈ ({i, j} : Finset ι)) (hy : y ∈ ({m, n} : Finset ι)) : x ≠ y :=
    fun h ↦ Finset.disjoint_left.mp hdisj hx (h ▸ hy)
  have hcross (k : κ) : crossLogCov (S k) i j m n = 0 := by simp [S, crossLogCov_def, hne i m
    (by simp) (by simp), hne i n (by simp) (by simp), hne j m (by simp) (by simp), hne j n
    (by simp) (by simp)]
  have hcov0 : fwLogCov μ S i j m n = 0 := by simp [fwLogCov_def, weightCovParam_def, hcross]
  have hcovEx0 : fwLogCovExcept μ S l i j m n = 0 := by
    rw [fwLogCovExcept_eq_log_one_add_div]; simp [weightCovParamExcept_eq_sum_erase, hcross]
  obtain ⟨hv1, hv1Ex⟩ := fwLogVar_iso_pos hcard μ hσ l i j
  obtain ⟨hv2, hv2Ex⟩ := fwLogVar_iso_pos hcard μ hσ l m n
  have hmat : fwEnsembleCov μ S ![(i, j), (m, n)] =
      Matrix.diagonal ![fwLogVar μ S i j, fwLogVar μ S m n] := by ext p q; fin_cases p <;>
    fin_cases q <;> simp [fwLogCov_self μ hsymm, fwLogCov_symm μ hsymm m n i j, hcov0]
  have hmatEx : fwEnsembleCovExcept μ S l ![(i, j), (m, n)] =
      Matrix.diagonal ![fwLogVarExcept μ S l i j, fwLogVarExcept μ S l m n] := by
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [fwLogCovExcept_self μ hsymm, fwLogCovExcept_symm μ hsymm l m n i j, hcovEx0]
  refine ⟨hmat ▸ Matrix.PosDef.diagonal fun r ↦ by fin_cases r <;> assumption,
    hmatEx ▸ Matrix.PosDef.diagonal fun r ↦ by fin_cases r <;> assumption, ?_⟩
  rw [fwMutualInfoPair_def, fwMutualInfoSingle_def, fwMutualInfoSingle_def, hmat, hmatEx,
    Matrix.det_diagonal, Matrix.det_diagonal, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    fwLogStd_def, fwLogStdExcept_def]
  rw [Real.log_mul hv1.ne' hv2.ne', Real.log_mul hv1Ex.ne' hv2Ex.ne', Real.log_sqrt hv1.le,
    Real.log_sqrt hv2.le, Real.log_sqrt hv1Ex.le, Real.log_sqrt hv2Ex.le]; ring
private lemma sharedNeuron_cov_repr {κ ι : Type*} [Fintype κ] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card κ) (m₀ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : σ ≠ 0) (l : κ)
    {i j m : ι} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) :
    let μ := fun _ : κ ↦ m₀; let S := fun _ : κ ↦ exchangeableCov ι σ 0
    let a := Real.exp (2 * σ ^ 2) - 1; let b := Real.exp (σ ^ 2) - 1; let N : ℝ := Fintype.card κ
    let v := Real.log (1 + a / N); let vEx := Real.log (1 + a / (N - 1))
    let r := Real.log (1 + b / N) / v; let rEx := Real.log (1 + b / (N - 1)) / vEx
    (0 < b ∧ b < a ∧ 0 < N ∧ 0 < N - 1) ∧ (0 < v ∧ 0 < vEx ∧ r ∈ Ioo 0 1 ∧ rEx ∈ Ioo 0 1) ∧
      fwLogVar μ S i j = v ∧ fwLogVar μ S i m = v ∧
      fwLogVarExcept μ S l i j = vEx ∧ fwLogVarExcept μ S l i m = vEx ∧
      fwEnsembleCov μ S ![(i, j), (i, m)] = v • Matrix.equicorr (Fin 2) r ∧
      fwEnsembleCovExcept μ S l ![(i, j), (i, m)] = vEx • Matrix.equicorr (Fin 2) rEx := by
  classical
  intro μ S a b N v vEx r rEx
  have hb : 0 < b := sub_pos.mpr (Real.one_lt_exp_iff.mpr (sq_pos_of_ne_zero hσ))
  have ha_gt_b : b < a := by
    linarith [Real.exp_lt_exp.mpr (by linarith [sq_pos_of_ne_zero hσ] : σ ^ 2 < 2 * σ ^ 2)]
  have ha := hb.trans ha_gt_b
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast (by omega : 0 < Fintype.card κ)
  have hN1 : 0 < N - 1 := by linarith [show (2 : ℝ) ≤ N by dsimp only [N]; exact_mod_cast hcard]
  have hv := Real.log_pos (lt_add_of_pos_right 1 (div_pos ha hN))
  have hvEx := Real.log_pos (lt_add_of_pos_right 1 (div_pos ha hN1))
  have hr : r ∈ Ioo 0 1 := ⟨div_pos (Real.log_pos (lt_add_of_pos_right 1 (div_pos hb hN))) hv,
    (div_lt_one hv).mpr (Real.log_lt_log (by positivity) (by gcongr))⟩
  have hrEx : rEx ∈ Ioo 0 1 := ⟨div_pos (Real.log_pos (lt_add_of_pos_right 1 (div_pos hb hN1)))
    hvEx, (div_lt_one hvEx).mpr (Real.log_lt_log (by positivity) (by gcongr))⟩
  have hp {u w : ι} (huw : u ≠ w) : pairLogVar (exchangeableCov ι σ 0) u w = 2 * σ ^ 2 := by
    rw [pairLogVar_exchangeableCov σ 0 huw]; ring
  obtain ⟨hM1ij, hM1Exij, hv1, hv1Ex, _⟩ :=
    fwLogVar_const_exchangeable hcard m₀ (exchangeableCov ι σ 0) l i j
  obtain ⟨hM1im, hM1Exim, hv2, hv2Ex, _⟩ :=
    fwLogVar_const_exchangeable hcard m₀ (exchangeableCov ι σ 0) l i m
  rw [hp hij] at hM1ij hM1Exij hv1 hv1Ex; rw [hp him] at hM1im hM1Exim hv2 hv2Ex
  have hexp : Real.exp ((m₀ i + m₀ j + m₀ i + m₀ m) + (σ ^ 2 + σ ^ 2 + σ ^ 2 + σ ^ 2) / 2) =
      Real.exp (m₀ i + m₀ j + 2 * σ ^ 2 / 2) * Real.exp (m₀ i + m₀ m + 2 * σ ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hterm (k : κ) : Real.exp ((μ k i + μ k j + μ k i + μ k m) +
      ((S k) i i + (S k) j j + (S k) i i + (S k) m m) / 2 + ((S k) i j + (S k) i m)) *
      (Real.exp (crossLogCov (S k) i j i m) - 1) =
      Real.exp (m₀ i + m₀ j + 2 * σ ^ 2 / 2) * Real.exp (m₀ i + m₀ m + 2 * σ ^ 2 / 2) * b := by
    simp [μ, S, crossLogCov_def, hij, hij.symm, him, hjm, hexp, b]
  have hcov : fwLogCov μ S i j i m = Real.log (1 + b / N) := by
    rw [fwLogCov_eq_log_one_add_div, show weightCovParam μ S i j i m = N * (Real.exp (m₀ i +
      m₀ j + 2 * σ ^ 2 / 2) * Real.exp (m₀ i + m₀ m + 2 * σ ^ 2 / 2) * b) by
        simp_rw [weightCovParam_def, hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rfl, hM1ij, hM1im]
    dsimp only [N]; congr 2; field_simp [(Real.exp_pos _).ne', hN.ne']
  have hcovEx : fwLogCovExcept μ S l i j i m = Real.log (1 + b / (N - 1)) := by
    rw [fwLogCovExcept_eq_log_one_add_div, show weightCovParamExcept μ S l i j i m = (N - 1) *
      (Real.exp (m₀ i + m₀ j + 2 * σ ^ 2 / 2) * Real.exp (m₀ i + m₀ m + 2 * σ ^ 2 / 2) * b) by
        rw [weightCovParamExcept_eq_sum_erase]; simp_rw [hterm]
        exact sum_const_erase_eq hcard l _, hM1Exij, hM1Exim]
    dsimp only [N]; congr 2; field_simp [(Real.exp_pos _).ne', hN1.ne']
  have hsymm : ∀ k : κ, (S k).IsSymm := fun _ ↦ isSymm_exchangeableCov ι σ 0
  have mk_eq {M : Matrix (Fin 2) (Fin 2) ℝ} {w c : ℝ} (hw : w ≠ 0) (h00 : M 0 0 = w)
      (h01 : M 0 1 = c) (h10 : M 1 0 = c) (h11 : M 1 1 = w) :
      M = w • Matrix.equicorr (Fin 2) (c / w) := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [h00, h01, h10, h11, mul_div_cancel₀ _ hw]
  refine ⟨⟨hb, ha_gt_b, hN, hN1⟩, ⟨hv, hvEx, hr, hrEx⟩, hv1, hv2, hv1Ex, hv2Ex,
    mk_eq hv.ne' (by simpa [fwLogCov_self μ hsymm] using hv1) hcov
      ((fwLogCov_symm μ hsymm i m i j).trans hcov) (by simpa [fwLogCov_self μ hsymm] using hv2),
    mk_eq hvEx.ne' (by simpa [fwLogCovExcept_self μ hsymm] using hv1Ex) hcovEx
      ((fwLogCovExcept_symm μ hsymm l i m i j).trans hcovEx)
      (by simpa [fwLogCovExcept_self μ hsymm] using hv2Ex)⟩
/-- Positive definiteness of `fwEnsembleCov` and `fwEnsembleCovExcept` on a shared motif. -/
theorem fwEnsembleCov_and_except_sharedNeuron_posDef {κ ι : Type*} [Fintype κ] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card κ) (m₀ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : σ ≠ 0) (l : κ)
    {i j m : ι} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) :
    let μ := fun _ : κ ↦ m₀; let S := fun _ : κ ↦ exchangeableCov ι σ 0
    (fwEnsembleCov μ S ![(i, j), (i, m)]).PosDef ∧
      (fwEnsembleCovExcept μ S l ![(i, j), (i, m)]).PosDef := by
  obtain ⟨_, ⟨hv, hvEx, hr, hrEx⟩, _, _, _, _, hmat, hmatEx⟩ :=
    sharedNeuron_cov_repr hcard m₀ hσ l hij him hjm
  exact ⟨hmat ▸ (Matrix.posDef_equicorr_of_mem_Ioo (by simp) ⟨by simp; linarith [hr.1],
    hr.2⟩).smul hv, hmatEx ▸ (Matrix.posDef_equicorr_of_mem_Ioo (by simp)
    ⟨by simp; linarith [hrEx.1], hrEx.2⟩).smul hvEx⟩
/-- Positive definiteness of `fwEnsembleCov` on a shared-neuron 2-synapse motif. -/
theorem fwEnsembleCov_sharedNeuron_posDef {κ ι : Type*} [Fintype κ] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card κ) (m₀ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : σ ≠ 0) {i j m : ι}
    (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) : (fwEnsembleCov (fun _ : κ ↦ m₀)
      (fun _ : κ ↦ exchangeableCov ι σ 0) ![(i, j), (i, m)]).PosDef :=
  (fwEnsembleCov_and_except_sharedNeuron_posDef hcard m₀ hσ
    (Fintype.card_pos_iff.mp (by omega)).some hij him hjm).1
/-- Positive definiteness of `fwEnsembleCovExcept` on a shared-neuron 2-synapse motif. -/
theorem fwEnsembleCovExcept_sharedNeuron_posDef {κ ι : Type*} [Fintype κ] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card κ) (m₀ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : σ ≠ 0) (l : κ)
    {i j m : ι} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) : (fwEnsembleCovExcept
      (fun _ : κ ↦ m₀) (fun _ : κ ↦ exchangeableCov ι σ 0) l ![(i, j), (i, m)]).PosDef :=
  (fwEnsembleCov_and_except_sharedNeuron_posDef hcard m₀ hσ l hij him hjm).2
/-- Closed-form synaptic synergy gap on a shared-neuron motif `![(i, j), (i, m)]`. -/
theorem fwMutualInfoPair_sharedNeuron_sub_eq {κ ι : Type*} [Fintype κ] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card κ) (m₀ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : σ ≠ 0) (l : κ)
    {i j m : ι} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) :
    let μ := fun _ : κ ↦ m₀; let S := fun _ : κ ↦ exchangeableCov ι σ 0
    let a := Real.exp (2 * σ ^ 2) - 1; let b := Real.exp (σ ^ 2) - 1
    let r := Real.log (1 + b / Fintype.card κ) / Real.log (1 + a / Fintype.card κ)
    let rEx := Real.log (1 + b / ((Fintype.card κ : ℝ) - 1)) /
      Real.log (1 + a / ((Fintype.card κ : ℝ) - 1))
    fwMutualInfoPair μ S l i j i m - (fwMutualInfoSingle μ S l i j +
      fwMutualInfoSingle μ S l i m) = 2⁻¹ * (Real.log (1 - r ^ 2) - Real.log (1 - rEx ^ 2)) := by
  intro μ S a b r rEx
  obtain ⟨_, ⟨hv, hvEx, hr, hrEx⟩, hv1, hv2, hv1Ex, hv2Ex, hmat, hmatEx⟩ :=
    sharedNeuron_cov_repr hcard m₀ hσ l hij him hjm
  have hdet {M : Matrix (Fin 2) (Fin 2) ℝ} {w q : ℝ} (hM : M = w • Matrix.equicorr (Fin 2) q) :
      M.det = w ^ 2 * (1 - q ^ 2) := by
    rw [hM, Matrix.det_smul, Matrix.det_equicorr, Fintype.card_fin]
    simp only [Nat.reduceSub]; ring
  rw [fwMutualInfoPair_def, fwMutualInfoSingle_def, fwMutualInfoSingle_def, hdet hmat,
    hdet hmatEx, Real.log_mul (sq_pos_of_pos hv).ne' (by nlinarith [hr.1, hr.2]),
    Real.log_mul (sq_pos_of_pos hvEx).ne' (by nlinarith [hrEx.1, hrEx.2]), Real.log_pow,
    Real.log_pow, fwLogStd_def, fwLogStd_def, fwLogStdExcept_def, fwLogStdExcept_def, hv1, hv2,
    hv1Ex, hv2Ex, Real.log_sqrt hv.le, Real.log_sqrt hvEx.le]; push_cast; ring
private lemma strictMonoOn_log_ratio {b a : ℝ} (hb : 0 < b) (hba : b < a) :
    StrictMonoOn (fun x : ℝ ↦ Real.log (1 + b * x) / Real.log (1 + a * x)) (Ioi 0) := by
  have ha := hb.trans hba
  have hinc : StrictMonoOn (fun u : ℝ ↦ (1 + u) * Real.log (1 + u) / u) (Ioi 0) := by
    refine strictMonoOn_Ioi (f' := fun u ↦ (u - Real.log (1 + u)) / u ^ 2) (fun u hu ↦ ?_)
      fun u hu ↦ div_pos (by linarith [Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + u) (by
        linarith)]) (sq_pos_of_pos hu)
    have hd1 := (hasDerivAt_id' u).const_add 1
    convert ((hd1.fun_mul (hd1.log (by linarith))).fun_div (hasDerivAt_id' u) hu.ne') using 1
    field_simp [hu.ne', (by linarith : 1 + u ≠ 0)]; ring
  refine strictMonoOn_Ioi (f' := fun x ↦ (b * (1 + b * x)⁻¹ * Real.log (1 + a * x) -
      Real.log (1 + b * x) * (a * (1 + a * x)⁻¹)) / (Real.log (1 + a * x)) ^ 2)
    (fun x hx ↦ ?_) fun x hx ↦ ?_
  · have hdc (c : ℝ) (hc : 0 < c) : HasDerivAt (fun t ↦ Real.log (1 + c * t))
        (c * (1 + c * x)⁻¹) x := by
      convert (((hasDerivAt_id' x).const_mul c).const_add 1).log (by nlinarith) using 1; ring
    exact (hdc b hb).fun_div (hdc a ha) (Real.log_pos (by nlinarith)).ne'
  · have h1bx : 0 < 1 + b * x := by nlinarith
    have h1ax : 0 < 1 + a * x := by nlinarith
    have hdiv := (div_lt_div_iff₀ (mul_pos hb hx) (mul_pos ha hx)).mp
      (hinc (mul_pos hb hx) (mul_pos ha hx) (mul_lt_mul_of_pos_right hba hx))
    have hcross := lt_of_mul_lt_mul_right (by linarith :
      ((1 + b * x) * Real.log (1 + b * x) * a) * x <
        ((1 + a * x) * Real.log (1 + a * x) * b) * x) hx.le
    rw [show b * (1 + b * x)⁻¹ * Real.log (1 + a * x) - Real.log (1 + b * x) * (a * (1 + a *
      x)⁻¹) = ((1 + a * x) * Real.log (1 + a * x) * b - (1 + b * x) * Real.log (1 + b * x) * a) /
      ((1 + b * x) * (1 + a * x)) by field_simp [h1bx.ne', h1ax.ne']]
    exact div_pos (div_pos (by linarith) (mul_pos h1bx h1ax))
      (sq_pos_of_pos (Real.log_pos (by nlinarith)))
/-- Strict synaptic synergy on a shared-neuron motif `![(i, j), (i, m)]`. -/
theorem fwMutualInfoPair_sharedNeuron_synergy {κ ι : Type*} [Fintype κ] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card κ) (m₀ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : σ ≠ 0) (l : κ)
    {i j m : ι} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) :
    fwMutualInfoSingle (fun _ : κ ↦ m₀) (fun _ : κ ↦ exchangeableCov ι σ 0) l i j +
        fwMutualInfoSingle (fun _ : κ ↦ m₀) (fun _ : κ ↦ exchangeableCov ι σ 0) l i m <
      fwMutualInfoPair (fun _ : κ ↦ m₀) (fun _ : κ ↦ exchangeableCov ι σ 0) l i j i m := by
  obtain ⟨⟨hb, ha_gt_b, hN, hN1⟩, ⟨_, _, hr, hrEx⟩, _⟩ :=
    sharedNeuron_cov_repr hcard m₀ hσ l hij him hjm
  have hr_lt := strictMonoOn_log_ratio hb ha_gt_b (inv_pos.mpr hN) (inv_pos.mpr hN1)
    (inv_strictAnti₀ hN1 (by linarith)); simp only [← div_eq_mul_inv] at hr_lt
  let a := Real.exp (2 * σ ^ 2) - 1; let b := Real.exp (σ ^ 2) - 1
  linarith [fwMutualInfoPair_sharedNeuron_sub_eq hcard m₀ hσ l hij him hjm, Real.log_lt_log (by
    nlinarith [hrEx.1, hrEx.2]) (by nlinarith [hr.1, hr.2] : 1 - (Real.log (1 + b / ((Fintype.card
      κ : ℝ) - 1)) / Real.log (1 + a / ((Fintype.card κ : ℝ) - 1))) ^ 2 < 1 - (Real.log (1 + b /
      Fintype.card κ) / Real.log (1 + a / Fintype.card κ)) ^ 2)]
/-- Per-synapse information strictly increases in the shared-neuron two-synapse motif. -/
theorem fwMutualInfoSingle_lt_half_fwMutualInfoPair_sharedNeuron {κ ι : Type*} [Fintype κ]
    [DecidableEq ι] (hcard : 2 ≤ Fintype.card κ) (m₀ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : σ ≠ 0)
    (l : κ) {i j m : ι} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) :
    fwMutualInfoSingle (fun _ : κ ↦ m₀) (fun _ : κ ↦ exchangeableCov ι σ 0) l i j <
      fwMutualInfoPair (fun _ : κ ↦ m₀) (fun _ : κ ↦ exchangeableCov ι σ 0) l i j i m / 2 := by
  have hs_eq := (fwMutualInfoSingle_eq_isotropicSingleMI hcard m₀ hσ (ρ := 0) (by norm_num) l
    him).trans (fwMutualInfoSingle_eq_isotropicSingleMI hcard m₀ hσ (ρ := 0) (by norm_num) l
    hij).symm
  linarith [fwMutualInfoPair_sharedNeuron_synergy hcard m₀ hσ l hij him hjm]
/-- Joint intended-domain non-vacuity on `N ≥ 2` patterns and `d ≥ 3` neurons with
shared-neuron motif `conn = ![(0, 1), (0, 2)]`. -/
theorem exists_intendedDomain_synapticEnsemble {N d : ℕ} (hN : 2 ≤ N) (hd : 3 ≤ d)
    (m₀ : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ (P : Measure (Fin N → EuclideanSpace ℝ (Fin d)))
      (X : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
      (μ : Fin N → EuclideanSpace ℝ (Fin d)) (S : Fin N → Matrix (Fin d) (Fin d) ℝ),
      let conn : Fin 2 → Fin d × Fin d :=
        ![(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨0, by omega⟩, ⟨2, by omega⟩)]
      IsProbabilityMeasure P ∧ IsLogNormalPatternEnsemble P X μ S ∧ (∀ k, (S k).PosDef) ∧
        (fwEnsembleCov μ S conn).PosDef ∧
        (fwEnsembleCovExcept μ S ⟨0, by omega⟩ conn).PosDef := by
  have hpd : ∀ k : Fin N, (exchangeableCov (Fin d) σ 0).PosDef :=
    fun _ ↦ posDef_exchangeableCov_zero_rho hσ
  have hcard : 2 ≤ Fintype.card (Fin N) := by simpa using hN
  refine ⟨Measure.pi fun _ ↦ multivariateLogNormalMeasure m₀ (exchangeableCov (Fin d) σ 0),
    fun k ω ↦ ω k, fun _ ↦ m₀, fun _ ↦ exchangeableCov (Fin d) σ 0, inferInstance,
    ⟨iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id, fun k ↦ (hpd k).posSemidef,
      fun k ↦ ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval _ k).map_eq⟩⟩, hpd,
    fwEnsembleCov_sharedNeuron_posDef hcard m₀ hσ ?_ ?_ ?_,
    fwEnsembleCovExcept_sharedNeuron_posDef hcard m₀ hσ ⟨0, by omega⟩ ?_ ?_ ?_⟩ <;>
    simp [Fin.ext_iff]

end Papers.arxiv_2411_17692
