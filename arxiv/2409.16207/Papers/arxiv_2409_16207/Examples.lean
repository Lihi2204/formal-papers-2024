module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kirch, Alexander Meier, Renate
   Meyer, Yifu Tang, "Asymptotic considerations in a Bayesian linear model with
   nonparametrically modelled time series innovations", arXiv:2409.16207 (v1),
   https://arxiv.org/abs/2409.16207. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16207.SecondOrderCorrectness

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Section 2 Regression Examples and Second-Order Equivalence

Formalization of Section 2.1 (`\label{ex_mean_model}`, `\label{ex_linear}`,
`\label{example:sesonality}`) and the positive second-order equivalence examples in Section 2.3.1
of Kirch, Meier, Meyer, and Tang (`arXiv:2409.16207v1`), proved under standard Lean axioms. General
second-order correctness results live in `SecondOrderCorrectness.lean` and the AR(1)
counterexample lives in `AR1Counterexample.lean`.

## Source correspondence

- `BvM.tex` (`arXiv:2409.16207v1`):
  - L175–179 & L379–387 (`\label{ex_mean_model}`): L382 writes an extraneous factor `n` in front
    of `(γ(0) + 2 ∑ ((n - l)/n) γ(l))`; `(Σ̃_n)_{0,0} = γ(0) + 2 ∑ ((n - l)/n) γ(l)`
    (disproof counterexample: `exists_freqTrueCov_zero_zero_ne_natCast_mul`).
  - L181–201 & L393–409 (`\label{ex_linear}`), L204–222 (`\label{example:sesonality}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16207

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Example 1: Unknown Mean (`ex_mean_model`, `BvM.tex` L175–179 & L379–387) -/

section ExampleMean

private theorem fin_one_mul (A B : Matrix (Fin 1) (Fin 1) ℝ) : (A * B) 0 0 = A 0 0 * B 0 0 := by
  rw [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]

/-- Design matrix `X_n = (1, ..., 1)^T ∈ ℝ^{n × 1}` for the unknown-mean model (`ex_mean_model`). -/
def meanDesign (n : ℕ) : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

/-- Unfolding equation for `meanDesign`. -/
theorem meanDesign_def (n : ℕ) : meanDesign n = Matrix.of fun _ _ ↦ 1 := by rfl

/-- Entrywise evaluation of `meanDesign`. -/
@[simp, grind =]
theorem meanDesign_apply (n : ℕ) (t : Fin n) (j : Fin 1) : meanDesign n t j = 1 := by rfl

/-- Exact Gram matrix `X_nᵀ X_n = n` for `meanDesign`. -/
theorem meanDesign_gram (n : ℕ) :
    (meanDesign n)ᵀ * meanDesign n = Matrix.of fun _ _ ↦ (n : ℝ) := by
  ext i j; simp [Matrix.mul_apply]

/-- `meanDesign` satisfies `HasDesignGramLimit meanDesign 1`. -/
theorem hasDesignGramLimit_meanDesign :
    HasDesignGramLimit meanDesign (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  hasDesignGramLimit_iff.mpr ⟨Matrix.PosDef.one, tendsto_fin_one_matrix <|
    tendsto_const_nhds.congr' (eventually_gt_atTop 0 |>.mono fun n hn ↦ by
      simp [meanDesign_gram, Nat.cast_ne_zero.mpr hn.ne'])⟩

/-- `meanDesign` satisfies `IsDesignMatrixAssump`. -/
theorem isDesignMatrixAssump_meanDesign : IsDesignMatrixAssump meanDesign :=
  hasDesignGramLimit_meanDesign.isDesignMatrixAssump

private theorem realDFTMatrix_zero (n : ℕ) [NeZero n] (t : Fin n) :
    realDFTMatrix n 0 t = (Real.sqrt (n : ℝ))⁻¹ := by rw [realDFTMatrix_apply]; simp

private theorem whittleFreq_zero (n : ℕ) [NeZero n] : whittleFreq n 0 = zeroSpecDom := by
  ext; simp [whittleFreqIdx_def]

/-- Frequency-domain design vector `\tilde X_n = (√n, 0, ..., 0)^T` for `meanDesign`. -/
theorem freqDesign_meanDesign (n : ℕ) (k : Fin n) :
    freqDesign (meanDesign n) k 0 = if k.1 = 0 then Real.sqrt (n : ℝ) else 0 := by
  have hn : 0 < n := Nat.zero_lt_of_lt k.2; have : NeZero n := ⟨hn.ne'⟩
  have hrow0 : ∀ t : Fin n, meanDesign n t 0 = Real.sqrt (n : ℝ) * (realDFTMatrix n)ᵀ t 0 :=
    fun t ↦ by rw [meanDesign_apply, Matrix.transpose_apply, realDFTMatrix_zero,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne']
  rw [freqDesign_def, Matrix.mul_apply,
    show ∑ t : Fin n, realDFTMatrix n k t * meanDesign n t 0 =
        Real.sqrt (n : ℝ) * ∑ t : Fin n, realDFTMatrix n k t * (realDFTMatrix n)ᵀ t 0 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by rw [hrow0 t]; ring,
    ← Matrix.mul_apply, realDFTMatrix_mul_transpose]
  by_cases hk : k.1 = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, show k = 0 from Fin.ext hk,
      Matrix.one_apply_eq, mul_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk,
      Matrix.one_apply_ne (fun h ↦ hk (congrArg Fin.val h)), mul_zero]

private theorem freqDesign_meanDesign_mul_inv (n : ℕ) [NeZero n] {f : SpecFun}
    (hf : ∀ ω : SpecDom, 0 < f ω) :
    (freqDesign (meanDesign n))ᵀ * (whittleDiag n f)⁻¹ =
      Matrix.of fun _ k ↦
        if k.1 = 0 then Real.sqrt (n : ℝ) / (2 * Real.pi * f zeroSpecDom) else 0 := by
  ext i k; rw [whittleDiag_inv n hf, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply,
    Subsingleton.elim i 0, freqDesign_meanDesign]
  split_ifs with hk
  · rw [show k = 0 from Fin.ext hk, whittleFreq_zero, div_eq_mul_inv]
  · simp

/-- For `meanDesign`, the asymptotic Whittle variance is `2π f(0) / n`. -/
theorem whittleAsympCov_meanDesign (n : ℕ) [NeZero n] {f : SpecFun}
    (hf : ∀ ω : SpecDom, 0 < f ω) :
    whittleAsympCov (meanDesign n) f 0 0 = 2 * Real.pi * f zeroSpecDom / (n : ℝ) := by
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hrank : (meanDesign n).rank = 1 :=
    (Matrix.rank_eq_card_iff_mulVec_injective (meanDesign n)).mpr fun u v huv ↦ by
      have h0 := congrFun huv 0
      simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, meanDesign_apply, one_mul] at h0
      ext i; rw [Subsingleton.elim i 0]; exact h0
  have hprec : whittlePrecision (meanDesign n) f 0 0 = (n : ℝ) / (2 * Real.pi * f zeroSpecDom) := by
    rw [whittlePrecision_def, freqDesign_meanDesign_mul_inv n hf, Matrix.mul_apply,
      Finset.sum_eq_single 0 (fun k _ hk ↦ by
        simp only [Matrix.of_apply, Fin.val_eq_zero_iff.not.mpr hk, ↓reduceIte, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Matrix.of_apply, Fin.val_zero, ↓reduceIte, freqDesign_meanDesign]
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt hnr_pos.le]
  rw [whittleAsympCov_def, fin_one_inv (posDef_whittlePrecision hrank hf), hprec, inv_div]

/-- The Whittle pseudo-MLE for `meanDesign` equals the sample mean `(1 / n) ∑ z_t`. -/
theorem whittlePMLE_meanDesign (n : ℕ) [NeZero n] {f : SpecFun} (hf : ∀ ω : SpecDom, 0 < f ω)
    (z : EuclideanSpace ℝ (Fin n)) :
    whittlePMLE (meanDesign n) f z 0 = (n : ℝ)⁻¹ * ∑ t : Fin n, z t := by
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [whittlePMLE_apply, Matrix.mul_assoc, freqDesign_meanDesign_mul_inv n hf]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, whittleAsympCov_meanDesign n hf]
  rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by
      simp only [Fin.val_eq_zero_iff.not.mpr hk, ↓reduceIte, mul_zero, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hz0 : freqObs z 0 = (Real.sqrt (n : ℝ))⁻¹ * ∑ t : Fin n, z t := by
    simp only [freqObs_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, realDFTMatrix_zero, Finset.mul_sum]
  simp only [Fin.val_zero, ↓reduceIte, hz0]
  field_simp [hnr_pos.ne', (Real.sqrt_pos.mpr hnr_pos).ne', (hf zeroSpecDom).ne']

private theorem sum_even_toeplitz_eq (g : ℤ → ℝ) (hg : ∀ h : ℤ, g (-h) = g h) (n : ℕ) :
    (∑ s : Fin n, ∑ t : Fin n, g ((s : ℤ) - (t : ℤ))) =
      (n : ℝ) * g 0 + 2 * ∑ l ∈ Finset.Ico 1 n, ((n : ℝ) - (l : ℝ)) * g (l : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIco : (∑ t : Fin n, g ((n : ℤ) - (t : ℤ))) = ∑ l ∈ Finset.Ico 1 (n + 1), g (l : ℤ) := by
      rw [Fin.sum_univ_eq_sum_range (fun t ↦ g ((n : ℤ) - (t : ℤ))),
        ← Finset.sum_range_reflect (fun t ↦ g ((n : ℤ) - (t : ℤ))) n,
        Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hZ := congrArg (Nat.cast (R := ℤ)) (show n - 1 - k + (1 + k) = n by
        have := Finset.mem_range.mp hk; omega)
      congr 1; push_cast at hZ ⊢; linarith
    have hsplit : (∑ s : Fin (n + 1), ∑ t : Fin (n + 1), g ((s : ℤ) - (t : ℤ))) =
        (∑ s : Fin n, ∑ t : Fin n, g ((s : ℤ) - (t : ℤ))) + g 0 +
          2 * ∑ l ∈ Finset.Ico 1 (n + 1), g (l : ℤ) := by
      rw [Fin.sum_univ_castSucc]; simp_rw [Fin.sum_univ_castSucc, Fin.val_castSucc]
      rw [Fin.val_last, Finset.sum_add_distrib, sub_self,
        show (∑ s : Fin n, g ((s : ℤ) - (n : ℤ))) = ∑ t : Fin n, g ((n : ℤ) - (t : ℤ)) from
          Finset.sum_congr rfl fun t _ ↦ by rw [← hg ((t : ℤ) - (n : ℤ)), neg_sub], hIco]; ring
    have hIco_succ : ∑ l ∈ Finset.Ico 1 (n + 1), (((n + 1 : ℕ) : ℝ) - (l : ℝ)) * g (l : ℤ) =
        (∑ l ∈ Finset.Ico 1 n, ((n : ℝ) - (l : ℝ)) * g (l : ℤ)) +
          ∑ l ∈ Finset.Ico 1 (n + 1), g (l : ℤ) := by
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
      · simp
      · conv_lhs => rw [Finset.sum_Ico_succ_top hn_pos]; simp [Nat.cast_add, Nat.cast_one]
        conv_rhs => rhs; rw [Finset.sum_Ico_succ_top hn_pos]
        rw [← add_assoc, ← Finset.sum_add_distrib]
        exact congrArg (· + g (n : ℤ)) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [hsplit, ih, hIco_succ]; push_cast; ring

/-- Exact Cesàro autocovariance:
`(freqTrueCov n f₀) 0 0 = γ₀(0) + 2 ∑_{l=1}^{n-1} ((n-l)/n) γ₀(l)`. -/
theorem freqTrueCov_zero_zero_eq (n : ℕ) [NeZero n] (f₀ : SpecFun) :
    freqTrueCov n f₀ 0 0 = specAutocov f₀ 0 +
      2 * ∑ l ∈ Finset.Ico 1 n, (((n : ℝ) - (l : ℝ)) / (n : ℝ)) * specAutocov f₀ (l : ℤ) := by
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h00 : freqTrueCov n f₀ 0 0 =
      (n : ℝ)⁻¹ * ∑ s : Fin n, ∑ t : Fin n, specAutocov f₀ ((s : ℤ) - (t : ℤ)) := by
    rw [freqTrueCov_def, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, realDFTMatrix_zero,
      trueInnovationCov_apply]
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt hnr_pos.le]
  rw [h00, sum_even_toeplitz_eq (specAutocov f₀) (specAutocov_neg f₀) n, mul_add,
    ← mul_assoc, inv_mul_cancel₀ hnr_pos.ne', one_mul, mul_left_comm, Finset.mul_sum]
  congr 1; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Errata counterexample for `\label{ex_mean_model}` (`BvM.tex` L382): `BvM.tex` L382 inserts
an extraneous leading factor `n` on `(\tilde Σ_n)_{0,0}`. For white noise `f₀(ω) ≡ (2π)⁻¹`
(satisfying `IsSpectralModelAssump f₀ 2`) and every `n ≥ 2`,
`freqTrueCov n f₀ 0 0 = 1 ≠ n * (γ₀(0) + 2 ∑_{l=1}^{n-1} ((n-l)/n) γ₀(l))`. -/
theorem exists_freqTrueCov_zero_zero_ne_natCast_mul :
    ∃ f₀ : SpecFun, IsSpectralModelAssump f₀ 2 ∧ ∀ {n : ℕ} [NeZero n], 2 ≤ n →
      freqTrueCov n f₀ 0 0 ≠ (n : ℝ) * (specAutocov f₀ 0 +
        2 * ∑ l ∈ Finset.Ico 1 n,
          (((n : ℝ) - (l : ℝ)) / (n : ℝ)) * specAutocov f₀ (l : ℤ)) := by
  let f₀ : SpecFun := ContinuousMap.const SpecDom (2 * Real.pi)⁻¹
  have heven : ∀ ω : ℝ, evenExtendSpec f₀ ω = (2 * Real.pi)⁻¹ := fun _ ↦ by simp [f₀]
  have hcov0 : specAutocov f₀ 0 = 1 := by
    simp only [specAutocov_apply, heven, Int.cast_zero, zero_mul, Real.cos_zero, mul_one,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hcov_pos : ∀ h : ℕ, h ≠ 0 → specAutocov f₀ (h : ℤ) = 0 := fun h hh ↦ by
    have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh
    rw [specAutocov_apply]
    simp_rw [heven, Int.cast_natCast]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun ω : ℝ ↦ (2 * Real.pi)⁻¹ * (Real.sin ((h : ℝ) * ω) / (h : ℝ)))
          ((2 * Real.pi)⁻¹ * Real.cos ((h : ℝ) * x)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun ω : ℝ ↦ Real.sin ((h : ℝ) * ω))
          (Real.cos ((h : ℝ) * x) * (h : ℝ)) x :=
        (Real.hasDerivAt_sin ((h : ℝ) * x)).comp x
          (by simpa using (hasDerivAt_id x).const_mul (h : ℝ))
      convert (h1.div_const (h : ℝ)).const_mul (2 * Real.pi)⁻¹ using 1
      field_simp [hh_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun ω : ℝ ↦ (2 * Real.pi)⁻¹ * Real.cos ((h : ℝ) * ω)
        ).intervalIntegrable 0 (2 * Real.pi)),
      mul_zero, Real.sin_zero, zero_div, mul_zero, sub_zero,
      show (h : ℝ) * (2 * Real.pi) = ((2 * h : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi, zero_div, mul_zero]
  refine ⟨f₀, isSpectralModelAssump_iff.mpr ⟨⟨(2 * Real.pi)⁻¹, (2 * Real.pi)⁻¹, by positivity,
      fun _ ↦ ⟨le_rfl, le_rfl⟩⟩, by norm_num, le_rfl,
      summable_of_ne_finset_zero (s := {0}) fun h hh ↦ by
        rw [hcov_pos h (Finset.notMem_singleton.mp hh), abs_zero, zero_mul]⟩,
    fun {n} _ hn ↦ ?_⟩
  have hsum0 : ∑ l ∈ Finset.Ico 1 n,
      (((n : ℝ) - (l : ℝ)) / (n : ℝ)) * specAutocov f₀ (l : ℤ) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      rw [hcov_pos l (by have := (Finset.mem_Ico.mp hl).1; omega), mul_zero]
  rw [freqTrueCov_zero_zero_eq n f₀, hcov0, hsum0, mul_zero, add_zero, mul_one]
  exact_mod_cast (by omega : 1 ≠ n)

/-- Exact identity `n * truePMLECov (meanDesign n) f₀ 0 0 = freqTrueCov n f₀ 0 0`. -/
theorem natCast_mul_truePMLECov_meanDesign_eq (n : ℕ) [NeZero n] {f₀ : SpecFun}
    (hf₀ : ∀ ω : SpecDom, 0 < f₀ ω) :
    (n : ℝ) * truePMLECov (meanDesign n) f₀ 0 0 = freqTrueCov n f₀ 0 0 := by
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  set c : ℝ := Real.sqrt (n : ℝ) / (2 * Real.pi * f₀ zeroSpecDom)
  have hL : ∀ k : Fin n,
      ((freqDesign (meanDesign n))ᵀ * (whittleDiag n f₀)⁻¹ * freqTrueCov n f₀) 0 k =
        c * freqTrueCov n f₀ 0 k := fun k ↦ by
    rw [Matrix.mul_apply, freqDesign_meanDesign_mul_inv n hf₀, Finset.sum_eq_single 0
      (fun j _ hj ↦ by simp only [Matrix.of_apply, Fin.val_eq_zero_iff.not.mpr hj,
        ↓reduceIte, zero_mul]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Matrix.of_apply, Fin.val_zero, ↓reduceIte, c]
  have hR : ∀ k : Fin n, ((whittleDiag n f₀)⁻¹ * freqDesign (meanDesign n)) k 0 =
      if k.1 = 0 then c else 0 := fun k ↦ by
    rw [whittleDiag_inv n hf₀, Matrix.diagonal_mul, freqDesign_meanDesign]
    split_ifs with hk
    · rw [show k = 0 from Fin.ext hk, whittleFreq_zero]; simp only [c]; ring
    · simp
  have hmid : (((freqDesign (meanDesign n))ᵀ * (whittleDiag n f₀)⁻¹ * freqTrueCov n f₀) *
        ((whittleDiag n f₀)⁻¹ * freqDesign (meanDesign n))) 0 0 =
      c ^ 2 * freqTrueCov n f₀ 0 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun k _ hk ↦ by
        rw [hR k]; simp [Fin.val_eq_zero_iff.not.mpr hk])
      (fun h ↦ absurd (Finset.mem_univ _) h), hL, hR]
    simp only [Fin.val_zero, ↓reduceIte]; ring
  rw [show truePMLECov (meanDesign n) f₀ = whittleAsympCov (meanDesign n) f₀ *
      (((freqDesign (meanDesign n))ᵀ * (whittleDiag n f₀)⁻¹ * freqTrueCov n f₀) *
        ((whittleDiag n f₀)⁻¹ * freqDesign (meanDesign n))) *
      whittleAsympCov (meanDesign n) f₀ by rw [truePMLECov_def]; simp only [Matrix.mul_assoc],
    fin_one_mul, fin_one_mul, hmid, whittleAsympCov_meanDesign n hf₀]
  dsimp only [c]; field_simp [hnr_pos.ne', (hf₀ zeroSpecDom).ne', Real.pi_ne_zero]
  rw [Real.sq_sqrt hnr_pos.le]

/-- Convergence `n * truePMLECov (meanDesign n) f₀ 0 0 → 2π f₀(0)`. -/
theorem tendsto_n_mul_truePMLECov_meanDesign {f₀ : SpecFun} {a : ℝ}
    (hf₀ : IsSpectralModelAssump f₀ a) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * truePMLECov (meanDesign n) f₀ 0 0) atTop
      (𝓝 (2 * Real.pi * f₀ zeroSpecDom)) := by
  obtain ⟨⟨m, _, hm_pos, hmM⟩, _, _, _⟩ := isSpectralModelAssump_iff.mp hf₀
  obtain ⟨C, _, hC⟩ := exists_pos_abs_freqTrueCov_sub_whittleDiag_le hf₀
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn_pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  rw [Real.norm_eq_abs, natCast_mul_truePMLECov_meanDesign_eq n
    (fun ω ↦ hm_pos.trans_le (hmM ω).1)]
  simpa only [whittleDiag_apply_same, whittleFreq_zero] using hC n 0 0

/-- Example 1 (`ex_mean_model`) satisfies second-order total-variation equivalence. -/
theorem tendsto_secondOrder_meanDesign {f₀ : SpecFun} {a : ℝ} (hf₀ : IsSpectralModelAssump f₀ a)
    (θ₀ : EuclideanSpace ℝ (Fin 1)) :
    Tendsto (fun n : ℕ ↦ tvDistHalf
      (multivariateGaussian θ₀ (whittleAsympCov (meanDesign n) f₀))
      (multivariateGaussian θ₀ (truePMLECov (meanDesign n) f₀))) atTop (𝓝 0) := by
  refine tendsto_secondOrder_of_l1 isDesignMatrixAssump_meanDesign hf₀ ?_ θ₀
  refine (tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn_pos
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hsum : ∑ j : Fin n, |(freqDesign (meanDesign n)) j 0| = Real.sqrt (n : ℝ) := by
    simp_rw [freqDesign_meanDesign]
    rw [Finset.sum_eq_single ⟨0, hn_pos⟩ (fun k _ hk ↦ by
        simp only [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hk, abs_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
    field_simp [(Real.sqrt_pos.mpr hnr_pos).ne']; rw [Real.sq_sqrt hnr_pos.le]
  rw [Function.comp_apply, Function.comp_apply, hsum, div_eq_mul_inv, hsq]

end ExampleMean

/-! ### 3. Example 2: Unknown Linear Trend (`ex_linear`, `BvM.tex` L181–201 & L393–409) -/

section ExampleLinear

private theorem sum_nat_add_one_fin (n : ℕ) :
    ∑ t : Fin n, ((t.1 : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; simp_rw [Fin.val_castSucc]; rw [Fin.val_last, ih]; push_cast; ring

private theorem sum_nat_add_one_sq_fin (n : ℕ) :
    ∑ t : Fin n, ((t.1 : ℝ) + 1) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; simp_rw [Fin.val_castSucc]; rw [Fin.val_last, ih]; push_cast; ring

/-- Two-parameter linear-trend design matrix `X_n = ((1, t/n))_{t=1}^n` (`\label{ex_linear}`). -/
def linearTrendDesign (n : ℕ) : Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of fun t j ↦ if j.1 = 0 then 1 else ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ)

/-- Unfolding equation for `linearTrendDesign`. -/
theorem linearTrendDesign_def (n : ℕ) :
    linearTrendDesign n =
      Matrix.of fun t j ↦ if j.1 = 0 then 1 else ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ) := by rfl

/-- Entrywise evaluation of `linearTrendDesign`. -/
@[simp, grind =]
theorem linearTrendDesign_apply (n : ℕ) (t : Fin n) (j : Fin 2) :
    linearTrendDesign n t j = if j.1 = 0 then 1 else ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ) := by rfl

/-- Exact Gram matrix `X_nᵀ X_n` for `linearTrendDesign`. -/
theorem linearTrendDesign_gram (n : ℕ) [NeZero n] :
    (linearTrendDesign n)ᵀ * linearTrendDesign n =
      !![(n : ℝ), ((n : ℝ) + 1) / 2;
        ((n : ℝ) + 1) / 2, ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / (6 * (n : ℝ))] := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hlin : (∑ t : Fin n, ((t.1 : ℝ) + 1) / (n : ℝ)) = ((n : ℝ) + 1) / 2 := by
    rw [← Finset.sum_div, sum_nat_add_one_fin]; field_simp [hnr]
  have hsq : (∑ t : Fin n, (((t.1 : ℝ) + 1) / (n : ℝ)) ^ 2) =
      ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / (6 * (n : ℝ)) := by
    simp_rw [div_pow, ← Finset.sum_div, sum_nat_add_one_sq_fin]; field_simp [hnr]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, ← sq, hlin, hsq]

/-- Limit Gram matrix `[[1, 1/2], [1/2, 1/3]]` for `linearTrendDesign`. -/
def linearTrendGramLimit : Matrix (Fin 2) (Fin 2) ℝ := !![1, (2 : ℝ)⁻¹; (2 : ℝ)⁻¹, (3 : ℝ)⁻¹]

/-- Unfolding equation for `linearTrendGramLimit`. -/
theorem linearTrendGramLimit_def :
    linearTrendGramLimit = !![1, (2 : ℝ)⁻¹; (2 : ℝ)⁻¹, (3 : ℝ)⁻¹] := by rfl

/-- Positive definiteness of `linearTrendGramLimit`. -/
theorem posDef_linearTrendGramLimit : linearTrendGramLimit.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [linearTrendGramLimit_def]) fun v hv ↦ ?_
  have hquad : star v ⬝ᵥ linearTrendGramLimit *ᵥ v =
      (v 0 + v 1 / 2) ^ 2 + (1 / 12 : ℝ) * v 1 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
      linearTrendGramLimit_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  rw [hquad]; by_contra hle; push Not at hle
  have hv1 : v 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0 + v 1 / 2)])
  have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0 + v 1 / 2)]
  exact hv (funext fun i ↦ by fin_cases i <;> assumption)

private theorem tendsto_nat_add_one_div_two_mul :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (2 * (n : ℝ))) atTop (𝓝 ((2 : ℝ)⁻¹)) := by
  have heq : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) / (2 * (n : ℝ)) = 2⁻¹ + (2 * (n : ℝ))⁻¹ :=
    eventually_gt_atTop (0 : ℕ) |>.mono fun n hn ↦ by field_simp [Nat.cast_ne_zero.mpr hn.ne']
  simpa only [add_zero] using ((tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).const_add
    (2 : ℝ)⁻¹).congr' (heq.mono fun _ h ↦ h.symm)

private theorem tendsto_linear_quad_gram :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / (6 * (n : ℝ) ^ 2))
      atTop (𝓝 ((3 : ℝ)⁻¹)) := by
  have heq : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / (6 * (n : ℝ) ^ 2) =
      3⁻¹ + (2 * (n : ℝ))⁻¹ + (6 * (n : ℝ) ^ 2)⁻¹ :=
    eventually_gt_atTop (0 : ℕ) |>.mono fun n hn ↦ by
      field_simp [Nat.cast_ne_zero.mpr hn.ne']; ring
  have h1 : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have h2 : Tendsto (fun n : ℕ ↦ (6 * (n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop |>.const_mul_atTop (by norm_num : (0 : ℝ) < 6))
  simpa only [add_zero] using ((tendsto_const_nhds.add h1).add h2).congr'
    (heq.mono fun _ h ↦ h.symm)

/-- `linearTrendDesign` satisfies `HasDesignGramLimit linearTrendDesign linearTrendGramLimit`. -/
theorem hasDesignGramLimit_linearTrendDesign :
    HasDesignGramLimit linearTrendDesign linearTrendGramLimit := by
  refine hasDesignGramLimit_iff.mpr ⟨posDef_linearTrendGramLimit,
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_⟩
  have h01 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ •
      ((linearTrendDesign n)ᵀ * linearTrendDesign n)) 0 1) atTop (𝓝 (2 : ℝ)⁻¹) :=
    tendsto_nat_add_one_div_two_mul.congr' (eventually_gt_atTop 0 |>.mono fun n hn ↦ by
      have : NeZero n := ⟨hn.ne'⟩; simp [linearTrendDesign_gram]
      field_simp [Nat.cast_ne_zero.mpr hn.ne'])
  fin_cases i <;> fin_cases j
  · exact tendsto_const_nhds.congr' (eventually_gt_atTop 0 |>.mono fun n hn ↦ by
      have : NeZero n := ⟨hn.ne'⟩
      simp [linearTrendDesign_gram, linearTrendGramLimit_def, Nat.cast_ne_zero.mpr hn.ne'])
  · simpa [linearTrendGramLimit_def] using h01
  · simpa [linearTrendGramLimit_def, Matrix.smul_apply, linearTrendDesign_gram] using h01.congr'
      (eventually_gt_atTop 0 |>.mono fun n hn ↦ by
        have : NeZero n := ⟨hn.ne'⟩; simp [linearTrendDesign_gram])
  · exact tendsto_linear_quad_gram.congr' (eventually_gt_atTop 0 |>.mono fun n hn ↦ by
      have : NeZero n := ⟨hn.ne'⟩; simp [linearTrendDesign_gram]
      field_simp [Nat.cast_ne_zero.mpr hn.ne'])

/-- `linearTrendDesign` satisfies `IsDesignMatrixAssump`. -/
theorem isDesignMatrixAssump_linearTrendDesign : IsDesignMatrixAssump linearTrendDesign :=
  hasDesignGramLimit_linearTrendDesign.isDesignMatrixAssump

/-- One-parameter linear-slope design matrix `X_n = (1/n, ..., 1)^T ∈ ℝ^{n × 1}`. -/
def linearSlopeDesign (n : ℕ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun t _ ↦ ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ)

/-- Unfolding equation for `linearSlopeDesign`. -/
theorem linearSlopeDesign_def (n : ℕ) :
    linearSlopeDesign n = Matrix.of fun t _ ↦ ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ) := by rfl

/-- Entrywise evaluation of `linearSlopeDesign`. -/
@[simp, grind =]
theorem linearSlopeDesign_apply (n : ℕ) (t : Fin n) (j : Fin 1) :
    linearSlopeDesign n t j = ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ) := by rfl

/-- Exact Gram matrix `(1 × 1)` for `linearSlopeDesign`. -/
theorem linearSlopeDesign_gram (n : ℕ) [NeZero n] :
    ((linearSlopeDesign n)ᵀ * linearSlopeDesign n) 0 0 =
      ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / (6 * (n : ℝ)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, linearSlopeDesign_apply, ← sq, div_pow,
    ← Finset.sum_div, Nat.cast_add, Nat.cast_one, sum_nat_add_one_sq_fin]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne n)]

/-- `linearSlopeDesign` satisfies `HasDesignGramLimit` with limit `1 / 3`. -/
theorem hasDesignGramLimit_linearSlopeDesign :
    HasDesignGramLimit linearSlopeDesign (!![(3 : ℝ)⁻¹]) := by
  refine hasDesignGramLimit_iff.mpr ⟨posDef_fin_one (by norm_num), tendsto_fin_one_matrix ?_⟩
  refine tendsto_linear_quad_gram.congr' (eventually_gt_atTop (0 : ℕ) |>.mono fun n hn ↦ ?_)
  have : NeZero n := ⟨hn.ne'⟩; simp [linearSlopeDesign_gram]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- `linearSlopeDesign` satisfies `IsDesignMatrixAssump`. -/
theorem isDesignMatrixAssump_linearSlopeDesign : IsDesignMatrixAssump linearSlopeDesign :=
  hasDesignGramLimit_linearSlopeDesign.isDesignMatrixAssump

private theorem sum_alt_even (M : ℕ) :
    ∑ t : Fin (2 * M), (-1 : ℝ) ^ (t.1 + 1) * ((t.1 + 1 : ℕ) : ℝ) = (M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp_rw [Fin.val_castSucc]; rw [Fin.val_last, Fin.val_last, ih,
      show (-1 : ℝ) ^ (2 * M + 1) = -1 by rw [pow_add, pow_mul]; norm_num,
      show (-1 : ℝ) ^ (2 * M + 1 + 1) = 1 by
        rw [show 2 * M + 1 + 1 = 2 * (M + 1) by omega, pow_mul]; norm_num]
    push_cast; ring

private theorem sum_range_mul_pow_sub (ζ : ℂ) (n : ℕ) :
    (∑ t ∈ Finset.range n, ((t + 1 : ℕ) : ℂ) * ζ ^ (t + 1)) -
        ζ * (∑ t ∈ Finset.range n, ((t + 1 : ℕ) : ℂ) * ζ ^ (t + 1)) =
      (∑ t ∈ Finset.range n, ζ ^ (t + 1)) - (n : ℂ) * ζ ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]; push_cast at ih ⊢
    linear_combination ih

private theorem sum_add_one_mul_cos_sin {n j : ℕ} (hj0 : 1 ≤ j) (hj : 2 * j < n) :
    (∑ t : Fin n, ((t.1 + 1 : ℕ) : ℝ) *
        Real.cos (2 * Real.pi * (j : ℝ) * ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ)) = (n : ℝ) / 2) ∧
      (∑ t : Fin n, ((t.1 + 1 : ℕ) : ℝ) *
        Real.sin (2 * Real.pi * (j : ℝ) * ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ)) =
        -(n : ℝ) / 2 * (Real.cos (Real.pi * (j : ℝ) / (n : ℝ)) /
          Real.sin (Real.pi * (j : ℝ) / (n : ℝ)))) := by
  set θ : ℝ := 2 * Real.pi * (j : ℝ) / (n : ℝ); set ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hn_pos : 0 < n := by omega
  have hθ_lt : θ < Real.pi := by
    simp only [θ]; rw [div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)]
    nlinarith [Real.pi_pos, show (2 : ℝ) * (j : ℝ) < (n : ℝ) by exact_mod_cast hj]
  have hθ_pos : 0 < θ := by simp only [θ]; positivity
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hζ_ne1 : ζ ≠ 1 := fun h1 ↦ by
    have hre := congrArg Complex.re h1
    simp only [ζ, Complex.exp_mul_I, Complex.add_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      Complex.one_re] at hre
    have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, hθ_lt.le⟩ hθ_pos
    rw [Real.cos_zero] at hlt; linarith
  have hζn : ζ ^ n = 1 := by
    have hnr : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    rw [← Complex.exp_nat_mul, show (n : ℂ) * ((θ : ℂ) * Complex.I) =
        (j : ℂ) * (2 * Real.pi * Complex.I) by simp only [θ]; push_cast; field_simp]
    exact Complex.exp_nat_mul_two_pi_mul_I j
  have hgeom0 : ∑ t ∈ Finset.range n, ζ ^ (t + 1) = 0 := by
    rw [show (∑ t ∈ Finset.range n, ζ ^ (t + 1)) = ζ * ∑ t ∈ Finset.range n, ζ ^ t by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      geom_sum_eq hζ_ne1, hζn, sub_self, zero_div, mul_zero]
  set S : ℂ := ∑ t ∈ Finset.range n, ((t + 1 : ℕ) : ℂ) * ζ ^ (t + 1)
  have htele : (1 - ζ) * S = -(n : ℂ) * ζ := by
    rw [show (1 - ζ) * S = S - ζ * S by ring, sum_range_mul_pow_sub, hgeom0, zero_sub,
      pow_succ, hζn, one_mul]; ring
  set c : ℂ := ((Real.cos (θ / 2) : ℝ) : ℂ); set s : ℂ := ((Real.sin (θ / 2) : ℝ) : ℂ)
  set W : ℂ := (((n : ℝ) / 2 : ℝ) : ℂ) -
    (((n : ℝ) / 2 * (Real.cos (θ / 2) / Real.sin (θ / 2)) : ℝ) : ℂ) * Complex.I
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  have hW_mul : 2 * s * W = (n : ℂ) * (s - c * Complex.I) := by
    rw [show W = (n : ℂ) / 2 - (n : ℂ) / 2 * (c / s) * Complex.I by
      dsimp only [W, c, s]; simp only [← Complex.ofReal_div, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_natCast, ← Complex.ofReal_mul]]; field_simp [hs_ne]
  have hW : (1 - ζ) * W = -(n : ℂ) * ζ := by
    have hζ_eq : ζ = (c + s * Complex.I) ^ 2 := by
      dsimp only [ζ]; rw [show (θ : ℂ) = (2 : ℕ) * ((θ / 2 : ℝ) : ℂ) by push_cast; ring,
        mul_assoc, Complex.exp_nat_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp only [c, s]; norm_cast; exact Real.cos_sq_add_sin_sq (θ / 2)
    rw [hζ_eq, show 1 - (c + s * Complex.I) ^ 2 = 2 * s * (s - c * Complex.I) by
        rw [add_sq, mul_pow, Complex.I_sq]; linear_combination -hcs,
      show 2 * s * (s - c * Complex.I) * W = (s - c * Complex.I) * (2 * s * W) by ring, hW_mul]
    have hsq_eq : (s - c * Complex.I) ^ 2 = -(c + s * Complex.I) ^ 2 := by
      rw [sub_sq, add_sq, mul_pow, mul_pow, Complex.I_sq]; ring
    linear_combination (n : ℂ) * hsq_eq
  have hSW := mul_left_cancel₀ (sub_ne_zero.mpr hζ_ne1.symm) (htele.trans hW.symm)
  have hS_exp : S = ((∑ t : Fin n, ((t.1 + 1 : ℕ) : ℝ) *
        Real.cos (2 * Real.pi * (j : ℝ) * ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ) +
      ((∑ t : Fin n, ((t.1 + 1 : ℕ) : ℝ) *
        Real.sin (2 * Real.pi * (j : ℝ) * ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
        Complex.I := by
    simp only [Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    rw [show S = ∑ t : Fin n, ((t.1 + 1 : ℕ) : ℂ) * ζ ^ (t.1 + 1) from
      (Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ ((t + 1 : ℕ) : ℂ) * ζ ^ (t + 1)) n).symm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Complex.exp_nat_mul, show ((t.1 + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
        (((2 * Real.pi * (j : ℝ) * ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) by
        simp only [θ]; push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast]; ring
  rw [hS_exp] at hSW
  have hre := congrArg Complex.re hSW; have him := congrArg Complex.im hSW
  simp only [W, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
    Complex.sub_im, Complex.mul_im, mul_one, zero_add] at hre him
  rw [show Real.pi * (j : ℝ) / (n : ℝ) = θ / 2 by simp only [θ]; ring]
  exact ⟨hre, by linarith⟩

/-- **Exact frequency-domain linear-slope formula (`BvM.tex`)**: closed form for
`freqDesign (linearSlopeDesign n) k 0`. -/
theorem freqDesign_linearSlopeDesign (n : ℕ) (k : Fin n) :
    freqDesign (linearSlopeDesign n) k 0 =
      if k.1 = 0 then ((n : ℝ) + 1) / (2 * Real.sqrt (n : ℝ))
      else if Even n ∧ k.1 = n - 1 then 1 / (2 * Real.sqrt (n : ℝ))
      else if Odd k.1 then 1 / Real.sqrt (2 * (n : ℝ))
      else (1 / Real.sqrt (2 * (n : ℝ))) *
        (Real.cos (Real.pi * (((k.1 + 1) / 2 : ℕ) : ℝ) / (n : ℝ)) /
          Real.sin (Real.pi * (((k.1 + 1) / 2 : ℕ) : ℝ) / (n : ℝ))) := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt k.2
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnr_pos).ne'
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [freqDesign_def, Matrix.mul_apply]; simp only [linearSlopeDesign_apply]
  split_ifs with hk0 hev hodd
  · rw [show (∑ t : Fin n, realDFTMatrix n k t * (((t.1 + 1 : ℕ) : ℝ) / (n : ℝ))) =
        (Real.sqrt (n : ℝ))⁻¹ / (n : ℝ) * ∑ t : Fin n, ((t.1 : ℝ) + 1) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [realDFTMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hk0 h]; push_cast; ring,
      sum_nat_add_one_fin]; field_simp [hnr_pos.ne', hsq_ne]
  · rcases hev with ⟨⟨M, hM⟩, hkn⟩; have hn2M : n = 2 * M := by omega
    have hsum : (∑ t : Fin n, realDFTMatrix n k t * (((t.1 + 1 : ℕ) : ℝ) / (n : ℝ))) =
        (Real.sqrt (n : ℝ))⁻¹ / (n : ℝ) *
          ∑ t : Fin (2 * M), (-1 : ℝ) ^ (t.1 + 1) * ((t.1 + 1 : ℕ) : ℝ) := by
      subst hn2M; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [realDFTMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨⟨M, hM⟩, hkn⟩ h]; ring
    rw [hsum, sum_alt_even, show (M : ℝ) = (n : ℝ) / 2 by
      have : (n : ℝ) = 2 * (M : ℝ) := by exact_mod_cast hn2M
      linarith]
    field_simp [hnr_pos.ne', hsq_ne]
  · set j := (k.1 + 1) / 2
    have hj0 : 1 ≤ j := by rcases hodd with ⟨m, _⟩; dsimp only [j]; omega
    have hj : 2 * j < n := by
      rcases hodd with ⟨m, _⟩; have := k.2; by_contra hge; exact hev ⟨⟨m + 1, by omega⟩, by omega⟩
    have hsum : (∑ t : Fin n, realDFTMatrix n k t * (((t.1 + 1 : ℕ) : ℝ) / (n : ℝ))) =
        (Real.sqrt (2 / (n : ℝ)) / (n : ℝ)) * ∑ t : Fin n, ((t.1 + 1 : ℕ) : ℝ) *
          Real.cos (2 * Real.pi * (j : ℝ) * ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [realDFTMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
        ite_eq_right_iff.mpr fun h ↦ absurd h hev, ite_eq_left_iff.mpr fun h ↦ absurd hodd h]; ring
    rw [hsum, (sum_add_one_mul_cos_sin hj0 hj).1, Real.sqrt_div (by norm_num),
      Real.sqrt_mul (by norm_num)]
    field_simp [hnr_pos.ne', hsq_ne, hsq2_ne]; rw [Real.sq_sqrt (by norm_num)]
  · set j := (k.1 + 1) / 2; have hk_ev := Nat.not_odd_iff_even.mp hodd
    have hj0 : 1 ≤ j := by rcases hk_ev with ⟨m, _⟩; dsimp only [j]; omega
    have hj : 2 * j < n := by rcases hk_ev with ⟨m, _⟩; have := k.2; dsimp only [j]; omega
    have hsum : (∑ t : Fin n, realDFTMatrix n k t * (((t.1 + 1 : ℕ) : ℝ) / (n : ℝ))) =
        -(Real.sqrt (2 / (n : ℝ)) / (n : ℝ)) * ∑ t : Fin n, ((t.1 + 1 : ℕ) : ℝ) *
          Real.sin (2 * Real.pi * (j : ℝ) * ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [realDFTMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
        ite_eq_right_iff.mpr fun h ↦ absurd h hev, ite_eq_right_iff.mpr fun h ↦ absurd h hodd]; ring
    rw [hsum, (sum_add_one_mul_cos_sin hj0 hj).2, Real.sqrt_div (by norm_num),
      Real.sqrt_mul (by norm_num)]
    field_simp [hnr_pos.ne', hsq_ne, hsq2_ne]; rw [Real.sq_sqrt (by norm_num)]

private theorem harmonic_sum_le (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, (j : ℝ)⁻¹ ≤ 1 + Real.log (m : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 2)]
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (k + 1 : ℕ))
        (by positivity : (0 : ℝ) < (k + 2 : ℕ)))
      rw [Real.log_div (by positivity) (by positivity)] at h1
      have h2 : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 = -(((k + 2 : ℕ) : ℝ))⁻¹ := by
        push_cast; field_simp; ring
      rw [h2, show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring,
        show ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 1 + 1 by push_cast; ring] at h1
      push_cast at ih ⊢; linarith

/-- Explicit `O(√n log n)` bound on the `ℓ¹` norm of `freqDesign (linearSlopeDesign n)`. -/
theorem sum_abs_freqDesign_linearSlopeDesign_le (n : ℕ) [NeZero n] :
    ∑ k : Fin n, |freqDesign (linearSlopeDesign n) k 0| ≤
      Real.sqrt (n : ℝ) * (4 + Real.log (n : ℝ)) := by
  have hn_pos := NeZero.pos n; have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hsqrt_pos := Real.sqrt_pos.mpr hnr_pos
  have hsq_2n : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hsq2_ge : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsq2_le : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hterm : ∀ k : Fin n, |freqDesign (linearSlopeDesign n) k 0| ≤
      (if k.1 = 0 then Real.sqrt (n : ℝ) else 1 / Real.sqrt (2 * (n : ℝ))) +
      (if 1 ≤ k.1 ∧ Even k.1 ∧ ¬(Even n ∧ k.1 = n - 1) then
        (Real.sqrt (n : ℝ) / (2 * Real.sqrt 2)) * (((k.1 + 1) / 2 : ℕ) : ℝ)⁻¹ else 0) := by
    intro k; rw [freqDesign_linearSlopeDesign]
    by_cases hk0 : k.1 = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk0 h,
        ite_eq_left_iff.mpr fun h ↦ absurd hk0 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega), add_zero, abs_of_pos (by positivity)]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.mul_self_sqrt hnr_pos.le])
    · by_cases hev : Even n ∧ k.1 = n - 1
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
          ite_eq_left_iff.mpr fun h ↦ absurd hev h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
          ite_eq_right_iff.mpr fun h ↦ absurd hev h.2.2, add_zero,
          abs_of_pos (by positivity), Real.sqrt_mul (by norm_num)]
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_right hsq2_le hsqrt_pos.le)
      · by_cases hodd : Odd k.1
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hev,
            ite_eq_left_iff.mpr fun h ↦ absurd hodd h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
            ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 (Nat.not_even_iff_odd.mpr hodd), add_zero,
            abs_of_pos (by positivity)]
        · have hk1 : 1 ≤ k.1 := Nat.one_le_iff_ne_zero.mpr hk0
          have hk_ev := Nat.not_odd_iff_even.mp hodd
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hev,
            ite_eq_right_iff.mpr fun h ↦ absurd h hodd,
            ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk1, hk_ev, hev⟩ h]
          set j := (k.1 + 1) / 2
          have hj0 : 1 ≤ j := by rcases hk_ev with ⟨m, _⟩; dsimp only [j]; omega
          have hj : 2 * j < n := by rcases hk_ev with ⟨m, _⟩; have := k.2; dsimp only [j]; omega
          have hjord : 2 * (j : ℝ) / (n : ℝ) ≤ Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) := by
            have h2jn : Real.pi * (j : ℝ) * 2 ≤ Real.pi * (n : ℝ) := by
              rw [mul_assoc, mul_comm (j : ℝ) 2]
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj.le) Real.pi_pos.le
            have h1 := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * (j : ℝ) / (n : ℝ))
              ((div_le_div_iff₀ hnr_pos (by norm_num : (0 : ℝ) < 2)).mpr h2jn)
            rwa [show 2 / Real.pi * (Real.pi * (j : ℝ) / (n : ℝ)) = 2 * (j : ℝ) / (n : ℝ) by
              field_simp [Real.pi_ne_zero, hnr_pos.ne']] at h1
          have hsin_pos := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * (j : ℝ) / (n : ℝ)) hjord
          have hcot : |Real.cos (Real.pi * (j : ℝ) / (n : ℝ)) /
                Real.sin (Real.pi * (j : ℝ) / (n : ℝ))| ≤ (n : ℝ) / (2 * (j : ℝ)) := by
            rw [abs_div, abs_of_pos hsin_pos]
            refine (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hsin_pos.le).trans ?_
            have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 2 * (j : ℝ) / (n : ℝ)) hjord
            rwa [inv_div, ← one_div] at hinv
          have hbd : |1 / Real.sqrt (2 * (n : ℝ)) * (Real.cos (Real.pi * (j : ℝ) / (n : ℝ)) /
                Real.sin (Real.pi * (j : ℝ) / (n : ℝ)))| ≤
              Real.sqrt (n : ℝ) / (2 * Real.sqrt 2) * (j : ℝ)⁻¹ := by
            rw [abs_mul, abs_of_pos (one_div_pos.mpr hsq_2n), Real.sqrt_mul (by norm_num)]
            refine (mul_le_mul_of_nonneg_left hcot (by positivity)).trans_eq ?_
            have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hj_ne, hsqrt_pos.ne', hsq2_ne]; rw [Real.sq_sqrt hnr_pos.le]
          exact hbd.trans (le_add_of_nonneg_left (by positivity))
  have hs1 : (∑ k : Fin n, if k.1 = 0 then Real.sqrt (n : ℝ) else 1 / Real.sqrt (2 * (n : ℝ))) ≤
      2 * Real.sqrt (n : ℝ) := by
    have hsum0 : (∑ k : Fin n, if k.1 = 0 then Real.sqrt (n : ℝ) else 0) = Real.sqrt (n : ℝ) := by
      rw [Finset.sum_eq_single ⟨0, hn_pos⟩
        (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hk)
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    have ht2 : (n : ℝ) * (1 / Real.sqrt (2 * (n : ℝ))) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), one_div, mul_inv, mul_comm (Real.sqrt 2)⁻¹, ← mul_assoc,
        show (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ = Real.sqrt (n : ℝ) by
          nth_rw 1 [← Real.mul_self_sqrt hnr_pos.le]
          rw [mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', mul_one]]
      exact mul_le_of_le_one_right hsqrt_pos.le (inv_le_one_of_one_le₀ hsq2_ge)
    calc ∑ k : Fin n, (if k.1 = 0 then Real.sqrt (n : ℝ) else 1 / Real.sqrt (2 * (n : ℝ)))
        ≤ ∑ k : Fin n, ((if k.1 = 0 then Real.sqrt (n : ℝ) else 0) +
            1 / Real.sqrt (2 * (n : ℝ))) := Finset.sum_le_sum fun k _ ↦ by
          split_ifs <;> linarith [show (0 : ℝ) ≤ 1 / Real.sqrt (2 * (n : ℝ)) by positivity,
            hsqrt_pos.le]
      _ = Real.sqrt (n : ℝ) + (n : ℝ) * (1 / Real.sqrt (2 * (n : ℝ))) := by
          simp only [Finset.sum_add_distrib, hsum0, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ 2 * Real.sqrt (n : ℝ) := by linarith
  have hs3 : (∑ k : Fin n, if 1 ≤ k.1 ∧ Even k.1 ∧ ¬(Even n ∧ k.1 = n - 1) then
        (Real.sqrt (n : ℝ) / (2 * Real.sqrt 2)) * (((k.1 + 1) / 2 : ℕ) : ℝ)⁻¹ else 0) ≤
      Real.sqrt (n : ℝ) * (1 + Real.log (n : ℝ)) := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    set S := Finset.univ.filter fun k : Fin n ↦ 1 ≤ k.1 ∧ Even k.1 ∧ ¬(Even n ∧ k.1 = n - 1)
    have himg : S.image (fun k : Fin n ↦ (k.1 + 1) / 2) ⊆ Finset.Icc 1 n := fun j hj ↦ by
      rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
      have hk_lt := k.2; have := (Finset.mem_filter.mp hk).2.1; simp only [Finset.mem_Icc]; omega
    have hinj : ∀ a ∈ S, ∀ b ∈ S, (a.1 + 1) / 2 = (b.1 + 1) / 2 → a = b := fun a ha b hb hab ↦ by
      rcases (Finset.mem_filter.mp ha).2.2.1 with ⟨ma, _⟩
      rcases (Finset.mem_filter.mp hb).2.2.1 with ⟨mb, _⟩; exact Fin.ext (by omega)
    have hsum_j : ∑ k ∈ S, (((k.1 + 1) / 2 : ℕ) : ℝ)⁻¹ ≤ ∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹ := by
      rw [← Finset.sum_image (f := fun j : ℕ ↦ (j : ℝ)⁻¹) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity
    exact mul_le_mul (div_le_self hsqrt_pos.le (by linarith))
      (hsum_j.trans (harmonic_sum_le n)) (Finset.sum_nonneg fun _ _ ↦ by positivity) hsqrt_pos.le
  calc ∑ k : Fin n, |freqDesign (linearSlopeDesign n) k 0|
      ≤ _ := (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq (Finset.sum_add_distrib)
    _ ≤ 2 * Real.sqrt (n : ℝ) + Real.sqrt (n : ℝ) * (1 + Real.log (n : ℝ)) := add_le_add hs1 hs3
    _ ≤ Real.sqrt (n : ℝ) * (4 + Real.log (n : ℝ)) := by linarith [hsqrt_pos.le]

/-- Example 2 (`ex_linear`, `linearSlopeDesign`) satisfies second-order TV equivalence. -/
theorem tendsto_secondOrder_linearSlopeDesign {f₀ : SpecFun} {a : ℝ}
    (hf₀ : IsSpectralModelAssump f₀ a) (θ₀ : EuclideanSpace ℝ (Fin 1)) :
    Tendsto (fun n : ℕ ↦ tvDistHalf
      (multivariateGaussian θ₀ (whittleAsympCov (linearSlopeDesign n) f₀))
      (multivariateGaussian θ₀ (truePMLECov (linearSlopeDesign n) f₀))) atTop (𝓝 0) := by
  refine tendsto_secondOrder_of_l1 isDesignMatrixAssump_linearSlopeDesign hf₀ ?_ θ₀
  have h1 : Tendsto (fun n : ℕ ↦ 4 * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 4
  have h2 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2)).comp_tendsto
      tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using h1.add h2)
    (Eventually.of_forall fun _ ↦ div_nonneg
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn_pos
  have : NeZero n := ⟨hn_pos.ne'⟩; have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  refine (div_le_div_of_nonneg_right (sum_abs_freqDesign_linearSlopeDesign_le n)
    hnr_pos.le).trans_eq ?_
  rw [show Real.sqrt (n : ℝ) * (4 + Real.log (n : ℝ)) / (n : ℝ) =
      4 / Real.sqrt (n : ℝ) + Real.log (n : ℝ) / Real.sqrt (n : ℝ) by
    conv_lhs => rhs; rw [← Real.mul_self_sqrt hnr_pos.le]
    field_simp [(Real.sqrt_pos.mpr hnr_pos).ne'], Real.sqrt_eq_rpow, div_eq_mul_inv]

end ExampleLinear

/-! ### 4. Example 3: Linear Trend and Seasonality (`example:sesonality`, `BvM.tex` L204–222) -/

section ExampleSeasonality

/-- Design matrix for linear trend and period-`p` seasonality (`p ≥ 1`, `r = p + 1`). -/
def seasonalTrendDesign (p n : ℕ) : Matrix (Fin n) (Fin (p + 1)) ℝ :=
  Matrix.of fun t j ↦
    if j.1 = 0 then 1
    else if j.1 = 1 then ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ)
    else if (t.1 + 1) % p = j.1 - 1 then 1 else 0

/-- Unfolding equation for `seasonalTrendDesign`. -/
theorem seasonalTrendDesign_def (p n : ℕ) :
    seasonalTrendDesign p n = Matrix.of fun t j ↦
      if j.1 = 0 then 1
      else if j.1 = 1 then ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ)
      else if (t.1 + 1) % p = j.1 - 1 then 1 else 0 := by rfl

/-- Entrywise evaluation of `seasonalTrendDesign`. -/
@[simp, grind =]
theorem seasonalTrendDesign_apply (p n : ℕ) (t : Fin n) (j : Fin (p + 1)) :
    seasonalTrendDesign p n t j =
      if j.1 = 0 then 1
      else if j.1 = 1 then ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ)
      else if (t.1 + 1) % p = j.1 - 1 then 1 else 0 := by rfl

/-- When `p = 1`, `seasonalTrendDesign 1 n` agrees with `linearTrendDesign n`. -/
theorem seasonalTrendDesign_one_eq (n : ℕ) : seasonalTrendDesign 1 n = linearTrendDesign n := by
  ext t j; fin_cases j <;> simp

/-- Limit Gram matrix `Γ_p ∈ ℝ^{(p+1) × (p+1)}` for `seasonalTrendDesign`. -/
def seasonalTrendGramLimit (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then
      if j.1 = 0 then 1 else if j.1 = 1 then (2 : ℝ)⁻¹ else (p : ℝ)⁻¹
    else if i.1 = 1 then
      if j.1 = 0 then (2 : ℝ)⁻¹ else if j.1 = 1 then (3 : ℝ)⁻¹ else (2 * (p : ℝ))⁻¹
    else
      if j.1 = 0 then (p : ℝ)⁻¹ else if j.1 = 1 then (2 * (p : ℝ))⁻¹
      else if i = j then (p : ℝ)⁻¹ else 0

/-- Unfolding equation for `seasonalTrendGramLimit`. -/
theorem seasonalTrendGramLimit_def (p : ℕ) :
    seasonalTrendGramLimit p = Matrix.of fun i j ↦
      if i.1 = 0 then
        if j.1 = 0 then 1 else if j.1 = 1 then (2 : ℝ)⁻¹ else (p : ℝ)⁻¹
      else if i.1 = 1 then
        if j.1 = 0 then (2 : ℝ)⁻¹ else if j.1 = 1 then (3 : ℝ)⁻¹ else (2 * (p : ℝ))⁻¹
      else
        if j.1 = 0 then (p : ℝ)⁻¹ else if j.1 = 1 then (2 * (p : ℝ))⁻¹
        else if i = j then (p : ℝ)⁻¹ else 0 := by rfl

private theorem seasonalTrendGramLimit_symm (p : ℕ) (i j : Fin (p + 1)) :
    seasonalTrendGramLimit p i j = seasonalTrendGramLimit p j i := by
  simp only [seasonalTrendGramLimit_def, Matrix.of_apply]
  by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0 <;>
    by_cases hi1 : i.1 = 1 <;> by_cases hj1 : j.1 = 1 <;> simp [hi0, hj0, hi1, hj1, eq_comm]

private theorem sum_fin_add_two (q : ℕ) (f : Fin (q + 1 + 1) → ℝ) :
    (∑ i : Fin (q + 1 + 1), f i) =
      f 0 + f (0 : Fin (q + 1)).succ + ∑ k : Fin q, f k.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; exact (add_assoc _ _ _).symm

/-- Positive definiteness of `seasonalTrendGramLimit p` for `p ≥ 1`, via sum-of-squares. -/
theorem posDef_seasonalTrendGramLimit (p : ℕ) (hp : 1 ≤ p) :
    (seasonalTrendGramLimit p).PosDef := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hp_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; simp [seasonalTrendGramLimit_symm]) fun v hv ↦ ?_
  set a := v 0; set b := v (0 : Fin (q + 1)).succ; set w : Fin q → ℝ := fun k ↦ v k.succ.succ
  have h00 : seasonalTrendGramLimit (q + 1) 0 0 = 1 := by simp [seasonalTrendGramLimit_def]
  have h01 : seasonalTrendGramLimit (q + 1) 0 (0 : Fin (q + 1)).succ = 2⁻¹ := by
    simp [seasonalTrendGramLimit_def]
  have h10 : seasonalTrendGramLimit (q + 1) (0 : Fin (q + 1)).succ 0 = 2⁻¹ := by
    simp [seasonalTrendGramLimit_def]
  have h11 : seasonalTrendGramLimit (q + 1) (0 : Fin (q + 1)).succ (0 : Fin (q + 1)).succ =
      3⁻¹ := by
    simp [seasonalTrendGramLimit_def]
  have h0k : ∀ k : Fin q, seasonalTrendGramLimit (q + 1) 0 k.succ.succ = ((q + 1 : ℕ) : ℝ)⁻¹ :=
    fun k ↦ by simp [seasonalTrendGramLimit_def]
  have hk0 : ∀ k : Fin q, seasonalTrendGramLimit (q + 1) k.succ.succ 0 = ((q + 1 : ℕ) : ℝ)⁻¹ :=
    fun k ↦ by rw [seasonalTrendGramLimit_symm, h0k]
  have h1k : ∀ k : Fin q, seasonalTrendGramLimit (q + 1) (0 : Fin (q + 1)).succ k.succ.succ =
      (2 * ((q + 1 : ℕ) : ℝ))⁻¹ := fun k ↦ by simp [seasonalTrendGramLimit_def]
  have hk1 : ∀ k : Fin q, seasonalTrendGramLimit (q + 1) k.succ.succ (0 : Fin (q + 1)).succ =
      (2 * ((q + 1 : ℕ) : ℝ))⁻¹ := fun k ↦ by rw [seasonalTrendGramLimit_symm, h1k]
  have hkl : ∀ k l : Fin q, seasonalTrendGramLimit (q + 1) k.succ.succ l.succ.succ =
      if k = l then ((q + 1 : ℕ) : ℝ)⁻¹ else 0 := fun k l ↦ by
    simp [seasonalTrendGramLimit_def, Fin.succ_inj]
  have hdiag : ∑ k : Fin q, v k.succ.succ * ∑ l : Fin q,
      seasonalTrendGramLimit (q + 1) k.succ.succ l.succ.succ * v l.succ.succ =
      ((q + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin q, w k ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by
        rw [hkl k l, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hlk, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ k) h), hkl k k, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    dsimp only [w]; ring
  have hG_quad : star v ⬝ᵥ seasonalTrendGramLimit (q + 1) *ᵥ v =
      a ^ 2 + a * b + (3 : ℝ)⁻¹ * b ^ 2 +
      (2 * ((q + 1 : ℕ) : ℝ)⁻¹ * (a + b / 2)) * (∑ k : Fin q, w k) +
      ((q + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin q, w k ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec]
    rw [sum_fin_add_two]; simp_rw [sum_fin_add_two]
    simp only [h00, h01, h10, h11, h0k, hk0, h1k, hk1]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hdiag, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
    dsimp only [a, b, w]; ring
  have hsos : star v ⬝ᵥ seasonalTrendGramLimit (q + 1) *ᵥ v =
      (1 / 12 : ℝ) * b ^ 2 + ((q + 1 : ℕ) : ℝ)⁻¹ * (a + b / 2) ^ 2 +
      ((q + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin q, (a + b / 2 + w k) ^ 2 := by
    have hS : ∑ k : Fin q, (a + b / 2 + w k) ^ 2 = (q : ℝ) * (a + b / 2) ^ 2 +
        2 * (a + b / 2) * ∑ k : Fin q, w k + ∑ k : Fin q, w k ^ 2 := by
      simp only [show ∀ k : Fin q, (a + b / 2 + w k) ^ 2 =
          (a + b / 2) ^ 2 + 2 * (a + b / 2) * w k + w k ^ 2 by intro k; ring,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hG_quad, hS]; push_cast; field_simp [show (q : ℝ) + 1 ≠ 0 by positivity]; ring
  rw [hsos]; by_contra hle; push Not at hle
  have hnn1 : 0 ≤ (1 / 12 : ℝ) * b ^ 2 := by positivity
  have hnn2 : 0 ≤ ((q + 1 : ℕ) : ℝ)⁻¹ * (a + b / 2) ^ 2 := by positivity
  have hnn3 : 0 ≤ ((q + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin q, (a + b / 2 + w k) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hb0 : b = 0 := sq_eq_zero_iff.mp (by linarith)
  have hab0 : a + b / 2 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left (inv_ne_zero hp_pos.ne'))
  have ha0 : a = 0 := by linarith
  have hw0 : ∀ k : Fin q, w k = 0 := fun k ↦ by
    have h0 : ∑ l : Fin q, (a + b / 2 + w l) ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left (inv_ne_zero hp_pos.ne')
    linarith [sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp h0 k (Finset.mem_univ k))]
  exact hv (funext fun i ↦ Fin.cases ha0 (Fin.cases hb0 hw0) i)

private theorem sum_mod_block (p q l : ℕ) (hp : 1 ≤ p) (hl : l < p) :
    ∑ k ∈ Finset.range p, (if (q * p + k + 1) % p = l then (1 : ℝ) else 0) = 1 := by
  let f : Fin p → Fin p := fun k ↦ ⟨(q * p + k.1 + 1) % p, Nat.mod_lt _ hp⟩
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have h2 : (a.1 + 1) % p = (b.1 + 1) % p := by
      simpa only [f, Fin.mk.injEq, add_assoc, Nat.mul_add_mod_self_right] using congrArg Fin.val hab
    rcases le_or_gt p (a.1 + 1) with ha | ha <;> rcases le_or_gt p (b.1 + 1) with hb | hb
    · exact Fin.ext (by omega)
    · rw [show a.1 + 1 = p by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at h2; omega
    · rw [show b.1 + 1 = p by omega, Nat.mod_self, Nat.mod_eq_of_lt ha] at h2; omega
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2; exact Fin.ext (by omega)
  obtain ⟨k₀, hk₀⟩ := Finite.injective_iff_surjective.mp hf_inj ⟨l, hl⟩
  have hk₀_val : (q * p + k₀.1 + 1) % p = l := congrArg Fin.val hk₀
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ if (q * p + k + 1) % p = l then (1 : ℝ) else 0),
    Finset.sum_eq_single k₀ (fun k _ hne ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (hf_inj (Fin.ext (h.trans hk₀_val.symm))) hne)
      (fun h ↦ absurd (Finset.mem_univ k₀) h),
    ite_eq_left_iff.mpr fun h ↦ absurd hk₀_val h]

private theorem seasonal_prefix_bounds (p l : ℕ) (hp : 1 ≤ p) (hl : l < p) (m : ℕ) :
    |(∑ t ∈ Finset.range m, if (t + 1) % p = l then (1 : ℝ) else 0) - (m : ℝ) / (p : ℝ)| ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hblk : ∀ Q : ℕ, ∑ t ∈ Finset.range (Q * p),
      (if (t + 1) % p = l then (1 : ℝ) else 0) = (Q : ℝ) := fun Q ↦ by
    induction Q with
    | zero => simp
    | succ Q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, sum_mod_block p Q l hp hl]; push_cast; ring
  have hsplit := show m = (m / p) * p + m % p from (Nat.div_add_mod' m p).symm
  have hQ_lo : ((m / p : ℕ) : ℝ) ≤
      ∑ t ∈ Finset.range m, (if (t + 1) % p = l then (1 : ℝ) else 0) := by
    nth_rw 2 [hsplit]; rw [Finset.sum_range_add, hblk]
    linarith [Finset.sum_nonneg (s := Finset.range (m % p))
      (f := fun k ↦ if (m / p * p + k + 1) % p = l then (1 : ℝ) else 0) fun _ _ ↦ by
        split_ifs <;> positivity]
  have hQ_hi : ∑ t ∈ Finset.range m, (if (t + 1) % p = l then (1 : ℝ) else 0) ≤
      ((m / p : ℕ) : ℝ) + 1 := by
    nth_rw 1 [hsplit]; rw [Finset.sum_range_add, hblk]
    linarith [(Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset.mpr fun _ hx ↦
      Finset.mem_range.mpr (lt_trans hx (Nat.mod_lt m hp))) fun _ _ _ ↦ by
      split_ifs <;> positivity).trans_eq (sum_mod_block p (m / p) l hp hl)]
  have hR : (m : ℝ) = ((m / p : ℕ) : ℝ) * (p : ℝ) + ((m % p : ℕ) : ℝ) := by exact_mod_cast hsplit
  have h0 : (0 : ℝ) ≤ ((m % p : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : ((m % p : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mod_lt m hp).le
  have hdiv_lo : ((m / p : ℕ) : ℝ) ≤ (m : ℝ) / (p : ℝ) := (le_div_iff₀ hp_pos).mpr (by linarith)
  have hdiv_hi : (m : ℝ) / (p : ℝ) ≤ ((m / p : ℕ) : ℝ) + 1 := (div_le_iff₀ hp_pos).mpr (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem tendsto_seasonal_zero_col (p l : ℕ) (hp : 1 ≤ p) (hl : l < p) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t : Fin n, if (t.1 + 1) % p = l then (1 : ℝ) else 0)
      atTop (𝓝 ((p : ℝ)⁻¹)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.norm_eq_abs, Function.comp_apply,
    Fin.sum_univ_eq_sum_range (fun t ↦ if (t + 1) % p = l then (1 : ℝ) else 0),
    show (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (if (t + 1) % p = l then (1 : ℝ) else 0) -
        (p : ℝ)⁻¹ = (n : ℝ)⁻¹ * ((∑ t ∈ Finset.range n,
          if (t + 1) % p = l then (1 : ℝ) else 0) - (n : ℝ) / (p : ℝ)) by
      field_simp [hnr.ne'], abs_mul, abs_of_pos (inv_pos.mpr hnr)]
  exact mul_le_of_le_one_right (inv_nonneg.mpr hnr.le) (seasonal_prefix_bounds p l hp hl n)

private theorem abel_sum_add_one (c : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range n, ((t + 1 : ℕ) : ℝ) * c t =
      ((n : ℝ) + 1) * ∑ t ∈ Finset.range n, c t -
        ∑ m ∈ Finset.range (n + 1), ∑ t ∈ Finset.range m, c t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun t ↦ ((t + 1 : ℕ) : ℝ) * c t), ih,
      Finset.sum_range_succ (fun m ↦ ∑ t ∈ Finset.range m, c t) (n + 1),
      Finset.sum_range_succ c n]; push_cast; ring

private theorem tendsto_seasonal_one_col (p l : ℕ) (hp : 1 ≤ p) (hl : l < p) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t : Fin n,
      (((t.1 + 1 : ℕ) : ℝ) / (n : ℝ)) * if (t.1 + 1) % p = l then (1 : ℝ) else 0)
      atTop (𝓝 ((2 * (p : ℝ))⁻¹)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  let c : ℕ → ℝ := fun t ↦ if (t + 1) % p = l then 1 else 0
  let S : ℕ → ℝ := fun m ↦ ∑ t ∈ Finset.range m, c t
  have h1 : Tendsto (fun n : ℕ ↦ (2 + (2 * (p : ℝ))⁻¹) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 + (2 * (p : ℝ))⁻¹)
  have h2 : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)).const_mul
      (2 : ℝ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using h1.add h2) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrew : (n : ℝ)⁻¹ * ∑ t : Fin n, (((t.1 + 1 : ℕ) : ℝ) / (n : ℝ)) * c t.1 =
      ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ) + 1) * S n - ∑ m ∈ Finset.range (n + 1), S m) := by
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ (((t + 1 : ℕ) : ℝ) / (n : ℝ)) * c t),
      ← abel_sum_add_one c n, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hnr.ne']
  have hsum_id : ∑ m ∈ Finset.range (n + 1), (m : ℝ) / (p : ℝ) =
      ((n : ℝ) + 1) * (n : ℝ) / (2 * (p : ℝ)) := by
    rw [← Finset.sum_div, ← Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ (m : ℝ)) (n + 1),
      show ∑ m : Fin (n + 1), (m.1 : ℝ) = (∑ m : Fin (n + 1), ((m.1 : ℝ) + 1)) - ((n : ℝ) + 1) by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_one]; push_cast; ring, sum_nat_add_one_fin]
    push_cast; field_simp [hp_pos.ne']; ring
  have hdiff1 : |((n : ℝ) + 1) * S n - ((n : ℝ) + 1) * ((n : ℝ) / (p : ℝ))| ≤ (n : ℝ) + 1 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by linarith)]
    exact mul_le_of_le_one_right (by linarith) (seasonal_prefix_bounds p l hp hl n)
  have hdiff2 : |∑ m ∈ Finset.range (n + 1), S m - ((n : ℝ) + 1) * (n : ℝ) / (2 * (p : ℝ))| ≤
      (n : ℝ) + 1 := by
    rw [← hsum_id, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ ↦
      seasonal_prefix_bounds p l hp hl m).trans_eq (by simp [Finset.card_range]))
  have hdiff : |((n : ℝ) + 1) * S n - ∑ m ∈ Finset.range (n + 1), S m -
        ((n : ℝ) ^ 2 / (2 * (p : ℝ)) + (n : ℝ) / (2 * (p : ℝ)))| ≤ 2 * ((n : ℝ) + 1) := by
    rw [show ((n : ℝ) + 1) * S n - ∑ m ∈ Finset.range (n + 1), S m -
          ((n : ℝ) ^ 2 / (2 * (p : ℝ)) + (n : ℝ) / (2 * (p : ℝ))) =
        (((n : ℝ) + 1) * S n - ((n : ℝ) + 1) * ((n : ℝ) / (p : ℝ))) -
          (∑ m ∈ Finset.range (n + 1), S m - ((n : ℝ) + 1) * (n : ℝ) / (2 * (p : ℝ))) by
        field_simp [hp_pos.ne']; ring]
    exact (abs_sub _ _).trans (by linarith)
  have hsc := mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ ((n : ℝ) ^ 2)⁻¹)
  rw [← abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) ^ 2)⁻¹), ← abs_mul, mul_sub,
    abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) ^ 2)⁻¹),
    show ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) ^ 2 / (2 * (p : ℝ)) + (n : ℝ) / (2 * (p : ℝ))) =
      (2 * (p : ℝ))⁻¹ + (2 * (p : ℝ))⁻¹ * (n : ℝ)⁻¹ by field_simp [hnr.ne', hp_pos.ne']] at hsc
  rw [Real.norm_eq_abs, hrew]
  calc |((n : ℝ) ^ 2)⁻¹ * (((n : ℝ) + 1) * S n - ∑ m ∈ Finset.range (n + 1), S m) -
          (2 * (p : ℝ))⁻¹|
      = |(((n : ℝ) ^ 2)⁻¹ * (((n : ℝ) + 1) * S n - ∑ m ∈ Finset.range (n + 1), S m) -
            ((2 * (p : ℝ))⁻¹ + (2 * (p : ℝ))⁻¹ * (n : ℝ)⁻¹)) +
          (2 * (p : ℝ))⁻¹ * (n : ℝ)⁻¹| := by congr 1; ring
    _ ≤ ((n : ℝ) ^ 2)⁻¹ * (2 * ((n : ℝ) + 1)) + (2 * (p : ℝ))⁻¹ * (n : ℝ)⁻¹ := by
        refine (abs_add_le _ _).trans (add_le_add hsc ?_)
        rw [abs_of_pos (by positivity : 0 < (2 * (p : ℝ))⁻¹ * (n : ℝ)⁻¹)]
    _ = (2 + (2 * (p : ℝ))⁻¹) * (n : ℝ)⁻¹ + 2 * ((n : ℝ) ^ 2)⁻¹ := by
        field_simp [hnr.ne']; ring

/-- `seasonalTrendDesign p` satisfies `HasDesignGramLimit` for every `p ≥ 1`. -/
theorem hasDesignGramLimit_seasonalTrendDesign (p : ℕ) (hp : 1 ≤ p) :
    HasDesignGramLimit (seasonalTrendDesign p) (seasonalTrendGramLimit p) := by
  refine hasDesignGramLimit_iff.mpr ⟨posDef_seasonalTrendGramLimit p hp,
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_⟩
  simp_rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
  wlog hij_le : i.1 ≤ j.1 generalizing i j
  · rw [seasonalTrendGramLimit_symm]
    exact (this j i (by omega)).congr fun n ↦ by
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rcases lt_trichotomy i.1 1 with hi0 | hi1 | hi2 <;>
    rcases lt_trichotomy j.1 1 with hj0 | hj1 | hj2 <;> try omega
  · have hi0' : i.1 = 0 := by omega
    have hj0' : j.1 = 0 := by omega
    simp only [seasonalTrendGramLimit_def, Matrix.of_apply, hi0', hj0', ↓reduceIte]
    refine tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [seasonalTrendDesign_apply, hi0', hj0', ↓reduceIte, mul_one, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, inv_mul_cancel₀ hnr]
  · have hi0' : i.1 = 0 := by omega
    simp only [seasonalTrendGramLimit_def, Matrix.of_apply, hi0', hj1, ↓reduceIte, one_ne_zero]
    refine tendsto_nat_add_one_div_two_mul.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    simp [hi0', hj1, ← Finset.sum_div, sum_nat_add_one_fin]
    field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
  · have hi0' : i.1 = 0 := by omega
    simp only [seasonalTrendGramLimit_def, Matrix.of_apply, hi0', show j.1 ≠ 0 by omega,
      show j.1 ≠ 1 by omega, ↓reduceIte]
    exact (tendsto_seasonal_zero_col p (j.1 - 1) hp (by omega)).congr fun n ↦ by
      simp [hi0', show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega]
  · simp only [seasonalTrendGramLimit_def, Matrix.of_apply, hi1, hj1, ↓reduceIte, one_ne_zero]
    refine tendsto_linear_quad_gram.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    simp [hi1, hj1, ← sq, div_pow, ← Finset.sum_div, sum_nat_add_one_sq_fin]
    field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
  · simp only [seasonalTrendGramLimit_def, Matrix.of_apply, hi1, one_ne_zero,
      show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega, ↓reduceIte]
    exact (tendsto_seasonal_one_col p (j.1 - 1) hp (by omega)).congr fun n ↦ by
      simp [hi1, show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega]
  · by_cases hij : i = j
    · subst hij
      simp only [seasonalTrendGramLimit_def, Matrix.of_apply, show i.1 ≠ 0 by omega,
        show i.1 ≠ 1 by omega, ↓reduceIte]
      refine (tendsto_seasonal_zero_col p (i.1 - 1) hp (by omega)).congr fun n ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [seasonalTrendDesign_apply, show i.1 ≠ 0 by omega,
        show i.1 ≠ 1 by omega, ↓reduceIte]; split_ifs <;> ring
    · simp only [seasonalTrendGramLimit_def, Matrix.of_apply, show i.1 ≠ 0 by omega,
        show i.1 ≠ 1 by omega, show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega, hij, ↓reduceIte]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      have hne_sub : i.1 - 1 ≠ j.1 - 1 := fun h ↦ hij (Fin.ext (by omega))
      have hsum0 : ∑ t : Fin n, seasonalTrendDesign p n t i * seasonalTrendDesign p n t j = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by
          simp only [seasonalTrendDesign_apply, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega,
            show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega, ↓reduceIte]
          split_ifs with ha hb <;> first | exact absurd (ha.symm.trans hb) hne_sub | simp
      rw [hsum0, mul_zero]

/-- `seasonalTrendDesign p` satisfies `IsDesignMatrixAssump` for every `p ≥ 1`. -/
theorem isDesignMatrixAssump_seasonalTrendDesign (p : ℕ) (hp : 1 ≤ p) :
    IsDesignMatrixAssump (seasonalTrendDesign p) :=
  hasDesignGramLimit_seasonalTrendDesign p hp |>.isDesignMatrixAssump

end ExampleSeasonality

end Papers.arxiv_2409_16207
