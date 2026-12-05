module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tvrtko Tadić, Cassiano Becker, Jennifer
   Neville, "Node Similarities under Random Projections: Limits and Pathological Cases",
   arXiv:2404.10148 (v1), https://arxiv.org/abs/2404.10148. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.JohnsonLindenstrauss

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Papers.arxiv_2404_10148.Defs
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Counterexample and Repair for the Stated Original Johnson–Lindenstrauss Lemma

This module disproves the literal Johnson–Lindenstrauss lemma stated in Appendix A.4.5 of
*Node Similarities under Random Projections: Limits and Pathological Cases* (`arXiv:2404.10148v1`),
and proves the repaired version with Dasgupta–Gupta denominator `4 / (ε ^ 2 - 2 * ε ^ 3 / 3)`.

## Main declarations

* `Papers.«arxiv-2404.10148».originalJLLemma_counterexample`: refutation under standard Lean axioms
  (`ε = 99 / 100`, `δ = 1 / 2`, `k = n = 10 ^ 24`, `q = 460`, `p i = EuclideanSpace.single i 1`).
* `Papers.«arxiv-2404.10148».originalJLLemma_repaired`: repaired guarantee with
  `q ≥ 4 / (ε ^ 2 - 2 * ε ^ 3 / 3) * Real.log (k ^ 2 / δ)`.

## Source correspondence & errata

* `paper_appendix.tex` (Theorem `OriginalJLLemma`, lines 1103–1113):
  omits `- 2 * ε ^ 3 / 3` in `q ≥ (4 / ε ^ 2) * log (k ^ 2 / δ)`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_10148

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Repaired Johnson–Lindenstrauss lemma -/

section Repaired

private lemma measurableSet_badJL {k n q : ℕ} (ε : ℝ) (p : Fin k → EuclideanSpace ℝ (Fin n)) :
    MeasurableSet {Q : Fin q → Fin n → ℝ | ∃ i j : Fin k,
      ‖gaussianProjectionLinearMap Q (p i) - gaussianProjectionLinearMap Q (p j)‖ ^ 2 <
          (1 - ε) * ‖p i - p j‖ ^ 2 ∨ (1 + ε) * ‖p i - p j‖ ^ 2 <
          ‖gaussianProjectionLinearMap Q (p i) - gaussianProjectionLinearMap Q (p j)‖ ^ 2} := by
  let F : Fin k → Fin k → (Fin q → Fin n → ℝ) → ℝ := fun i j Q ↦
    ‖gaussianProjectionLinearMap Q (p i) - gaussianProjectionLinearMap Q (p j)‖ ^ 2
  have hF : ∀ i j, Measurable (F i j) := fun i j ↦
    ((measurable_gaussianProjectionLinearMap (p i)).sub
      (measurable_gaussianProjectionLinearMap (p j))).norm.pow_const 2
  rw [show {Q : Fin q → Fin n → ℝ | ∃ i j : Fin k, F i j Q < (1 - ε) * ‖p i - p j‖ ^ 2 ∨
        (1 + ε) * ‖p i - p j‖ ^ 2 < F i j Q} =
      ⋃ (i : Fin k) (j : Fin k), ({Q | F i j Q < (1 - ε) * ‖p i - p j‖ ^ 2} ∪
        {Q | (1 + ε) * ‖p i - p j‖ ^ 2 < F i j Q}) from (by ext Q; simp [F])]
  exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
    (measurableSet_lt (hF i j) measurable_const).union (measurableSet_lt measurable_const (hF i j))

/-- **Repaired Johnson–Lindenstrauss Lemma**: replacing `4 / ε ^ 2` in `OriginalJLLemma`
(`paper_appendix.tex`, lines 1103–1113) by `4 / (ε ^ 2 - 2 * ε ^ 3 / 3)` yields a valid
probabilistic guarantee for all `ε, δ ∈ (0, 1)` and `p : Fin k → EuclideanSpace ℝ (Fin n)`. -/
theorem originalJLLemma_repaired {ε δ : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1)
    {k n q : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin n))
    (hdim : 4 / (ε ^ 2 - 2 * ε ^ 3 / 3) * Real.log ((k : ℝ) ^ 2 / δ) ≤ (q : ℝ)) :
    1 - δ ≤ (jlGaussianMatrixMeasure q n).real
      {Q | ∀ i j : Fin k, i < j →
        (1 - ε) * ‖p i - p j‖ ^ 2 ≤
          ‖gaussianProjectionLinearMap Q (p i) - gaussianProjectionLinearMap Q (p j)‖ ^ 2 ∧
        ‖gaussianProjectionLinearMap Q (p i) - gaussianProjectionLinearMap Q (p j)‖ ^ 2 ≤
          (1 + ε) * ‖p i - p j‖ ^ 2} := by
  by_cases hk : k ≤ 1
  · rw [show {Q : Fin q → Fin n → ℝ | ∀ i j : Fin k, i < j →
        (1 - ε) * ‖p i - p j‖ ^ 2 ≤ ‖gaussianProjectionLinearMap Q (p i) -
          gaussianProjectionLinearMap Q (p j)‖ ^ 2 ∧ ‖gaussianProjectionLinearMap Q (p i) -
          gaussianProjectionLinearMap Q (p j)‖ ^ 2 ≤ (1 + ε) * ‖p i - p j‖ ^ 2} = Set.univ from
      (by ext Q; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro i j hij; omega),
      probReal_univ]; linarith [hδ.1]
  · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    let bad : Set (Fin q → Fin n → ℝ) := {Q | ∃ i j : Fin k,
      ‖gaussianProjectionLinearMap Q (p i) - gaussianProjectionLinearMap Q (p j)‖ ^ 2 <
          (1 - ε) * ‖p i - p j‖ ^ 2 ∨ (1 + ε) * ‖p i - p j‖ ^ 2 <
          ‖gaussianProjectionLinearMap Q (p i) - gaussianProjectionLinearMap Q (p j)‖ ^ 2}
    have hgood_ge : 1 - (jlGaussianMatrixMeasure q n).real bad ≤ (jlGaussianMatrixMeasure q n).real
        {Q | ∀ i j : Fin k, i < j → (1 - ε) * ‖p i - p j‖ ^ 2 ≤ ‖gaussianProjectionLinearMap Q
          (p i) - gaussianProjectionLinearMap Q (p j)‖ ^ 2 ∧ ‖gaussianProjectionLinearMap Q (p i) -
          gaussianProjectionLinearMap Q (p j)‖ ^ 2 ≤ (1 + ε) * ‖p i - p j‖ ^ 2} := by
      rw [← probReal_compl_eq_one_sub (measurableSet_badJL ε p)]
      refine measureReal_mono (fun Q hQ i j _ ↦ ?_) (measure_ne_top _ _)
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_or, not_lt] at hQ
      exact hQ i j
    have hden_pos : 0 < ε ^ 2 - 2 * ε ^ 3 / 3 := by
      have h1 := sq_pos_of_pos hε.1
      have h2 : 0 < 1 - 2 * ε / 3 := by linarith [hε.2]
      nlinarith
    have hq : 1 ≤ q := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      have hlog_pos : 0 < Real.log ((k : ℝ) ^ 2 / δ) :=
        Real.log_pos ((one_lt_div hδ.1).mpr (by nlinarith [hk2, hδ.2]))
      exact Nat.cast_pos.mp <| lt_of_lt_of_le
        (mul_pos (div_pos (by norm_num) hden_pos) hlog_pos) hdim
    have hlog_le : Real.log ((k : ℝ) ^ 2 / δ) ≤ (q : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2 := by
      linarith [(div_le_iff₀ hden_pos).mp (by simpa [div_mul_eq_mul_div] using hdim)]
    have hexp_le : Real.exp (-(q : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) ≤ δ / (k : ℝ) ^ 2 := by
      calc Real.exp (-(q : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2)
          ≤ Real.exp (-Real.log ((k : ℝ) ^ 2 / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = δ / (k : ℝ) ^ 2 := by
            rw [Real.exp_neg, Real.exp_log (div_pos (sq_pos_of_pos hkpos) hδ.1), inv_div]
    have hbad_le : (jlGaussianMatrixMeasure q n).real bad ≤ δ := by
      have hk1 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) :=
        mul_nonneg hkpos.le (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ k)))
      calc (jlGaussianMatrixMeasure q n).real bad
          ≤ (k : ℝ) * ((k : ℝ) - 1) * Real.exp (-(q : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) :=
            measureReal_bad_johnsonLindenstrauss_le (n := n) hq hε.1.le hε.2 p
        _ ≤ (k : ℝ) * ((k : ℝ) - 1) * (δ / (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hexp_le hk1
        _ ≤ (k : ℝ) ^ 2 * (δ / (k : ℝ) ^ 2) := by
            gcongr <;> [exact div_nonneg hδ.1.le (sq_nonneg _); linarith]
        _ = δ := by field_simp [hkpos.ne']
    linarith

end Repaired

/-! ### 2. Elementary factorial and chi-squared lower-tail bounds -/

section ChiSquaredLowerBound

private lemma factorial_pred_le_exp_mul (m : ℕ) (hm : 1 ≤ m) :
    ((m - 1).factorial : ℝ) ≤ Real.exp 1 * (m : ℝ) ^ m * Real.exp (-(m : ℝ)) := by
  induction m, hm using Nat.le_induction with
  | base => simp [← Real.exp_add]
  | succ m hm ih =>
    have hstep : (m : ℝ) / ((m : ℝ) + 1) ≤ Real.exp (-1 / ((m : ℝ) + 1)) := by
      have h := Real.add_one_le_exp (-1 / ((m : ℝ) + 1))
      rwa [show -1 / ((m : ℝ) + 1) + 1 = (m : ℝ) / ((m : ℝ) + 1) by field_simp; ring] at h
    have hpow : ((m : ℝ) / ((m : ℝ) + 1)) ^ (m + 1) ≤ Real.exp (-1) := by
      refine (pow_le_pow_left₀ (by positivity) hstep (m + 1)).trans_eq ?_
      rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
    have hmul : (m : ℝ) ^ (m + 1) * Real.exp (-(m : ℝ)) ≤
        ((m : ℝ) + 1) ^ (m + 1) * Real.exp (-((m : ℝ) + 1)) := by
      rw [show (m : ℝ) ^ (m + 1) = ((m : ℝ) / ((m : ℝ) + 1)) ^ (m + 1) * ((m : ℝ) + 1) ^ (m + 1)
        by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (by positivity : (m : ℝ) + 1 ≠ 0))]]
      calc ((m : ℝ) / ((m : ℝ) + 1)) ^ (m + 1) * ((m : ℝ) + 1) ^ (m + 1) * Real.exp (-(m : ℝ))
          ≤ Real.exp (-1) * ((m : ℝ) + 1) ^ (m + 1) * Real.exp (-(m : ℝ)) := by gcongr
        _ = ((m : ℝ) + 1) ^ (m + 1) * Real.exp (-((m : ℝ) + 1)) := by
            rw [mul_right_comm, ← Real.exp_add, mul_comm,
              show (-1 : ℝ) + -(m : ℝ) = -((m : ℝ) + 1) by ring]
    have hfac : ((m + 1 - 1).factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
      rw [show m + 1 - 1 = (m - 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        show ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) by exact_mod_cast (by omega : m - 1 + 1 = m)]
    rw [hfac, Nat.cast_succ]
    calc (m : ℝ) * ((m - 1).factorial : ℝ)
        ≤ (m : ℝ) * (Real.exp 1 * (m : ℝ) ^ m * Real.exp (-(m : ℝ))) := by gcongr
      _ = Real.exp 1 * ((m : ℝ) ^ (m + 1) * Real.exp (-(m : ℝ))) := by rw [pow_succ]; ring
      _ ≤ Real.exp 1 * (((m : ℝ) + 1) ^ (m + 1) * Real.exp (-((m : ℝ) + 1))) := by gcongr
      _ = Real.exp 1 * ((m : ℝ) + 1) ^ (m + 1) * Real.exp (-((m : ℝ) + 1)) := by ring

private lemma chiSquaredMeasure_Ioi_ge {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 ≤ ε) :
    (1 + ε) ^ (m - 1) * Real.exp (-(m : ℝ) * ε - 3 / 2) / (2 * (m : ℝ)) ≤
      (TauCeti.Probability.chiSquaredMeasure (2 * (m : ℝ))).real
        (Set.Ioi (2 * (m : ℝ) * (1 + ε))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  let a : ℝ := 2 * (m : ℝ) * (1 + ε); have ha_pos : 0 < a := by dsimp [a]; positivity
  let c : ℝ := (1 + ε) ^ (m - 1) * Real.exp (-(m : ℝ) * ε - 3 / 2) / (2 * (m : ℝ))
  have hpdf_ge : ∀ x ∈ Set.Ioc a (a + 1),
      c ≤ TauCeti.Probability.chiSquaredPDFReal (2 * (m : ℝ)) x := fun x hx ↦ by
    have hx0 : 0 ≤ x := ha_pos.le.trans hx.1.le
    rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hx0]
    have hk_half : (2 * (m : ℝ)) / 2 = (m : ℝ) := by ring
    have hgamma : Real.Gamma ((2 * (m : ℝ)) / 2) = ((m - 1).factorial : ℝ) := by
      rw [hk_half, show (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hm, Nat.cast_one]; ring,
        Real.Gamma_nat_eq_factorial]
    have hnum_ge : a ^ (m - 1) * Real.exp (-(m : ℝ) - (m : ℝ) * ε - 1 / 2) ≤
        x ^ (m - 1) * Real.exp (-x / 2) :=
      mul_le_mul (pow_le_pow_left₀ ha_pos.le hx.1.le _)
        (Real.exp_le_exp.mpr (by have := hx.2; dsimp [a] at this; linarith))
        (Real.exp_pos _).le (pow_nonneg hx0 (m - 1))
    have hden_le : (2 : ℝ) ^ m * ((m - 1).factorial : ℝ) ≤
        (2 : ℝ) ^ m * (Real.exp 1 * (m : ℝ) ^ m * Real.exp (-(m : ℝ))) := by
      gcongr; exact factorial_pred_le_exp_mul m hm
    have hc_eq : c = a ^ (m - 1) * Real.exp (-(m : ℝ) - (m : ℝ) * ε - 1 / 2) /
        ((2 : ℝ) ^ m * (Real.exp 1 * (m : ℝ) ^ m * Real.exp (-(m : ℝ)))) := by
      have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
      have hmm : (m : ℝ) ^ m = (m : ℝ) * (m : ℝ) ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hm]
      rw [show a ^ (m - 1) = (2 : ℝ) ^ (m - 1) * (m : ℝ) ^ (m - 1) * (1 + ε) ^ (m - 1) by
          dsimp [a]; rw [mul_pow, mul_pow], h2m, hmm,
        show Real.exp (-(m : ℝ) - (m : ℝ) * ε - 1 / 2) =
          Real.exp (-(m : ℝ)) * Real.exp 1 * Real.exp (-(m : ℝ) * ε - 3 / 2) by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]
      dsimp [c]; field_simp [pow_ne_zero (m - 1) (by norm_num : (2 : ℝ) ≠ 0),
        pow_ne_zero (m - 1) hm_pos.ne', Real.exp_ne_zero]
    rw [hgamma, hk_half, Real.rpow_natCast,
      show x ^ ((m : ℝ) - 1) = x ^ (m - 1) by rw [← Nat.cast_one, ← Nat.cast_sub hm,
        Real.rpow_natCast], hc_eq]
    exact div_le_div₀ (by positivity) hnum_ge (by positivity) hden_le
  have hmeas_s : ENNReal.ofReal c ≤
      (TauCeti.Probability.chiSquaredMeasure (2 * (m : ℝ))) (Set.Ioc a (a + 1)) := by
    rw [TauCeti.Probability.chiSquaredMeasure_eq_withDensity hk_pos,
      withDensity_apply _ measurableSet_Ioc]
    calc ENNReal.ofReal c = ∫⁻ _ in Set.Ioc a (a + 1), ENNReal.ofReal c := by
          rw [setLIntegral_const, Real.volume_Ioc, show a + 1 - a = 1 by ring,
            ENNReal.ofReal_one, mul_one]
      _ ≤ ∫⁻ x in Set.Ioc a (a + 1), TauCeti.Probability.chiSquaredPDF (2 * (m : ℝ)) x :=
          setLIntegral_mono' measurableSet_Ioc fun x hx ↦ by
            rw [TauCeti.Probability.chiSquaredPDF_eq_ofReal]
            exact ENNReal.ofReal_le_ofReal (hpdf_ge x hx)
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk_pos.le
  refine le_trans ?_
    (measureReal_mono (s₁ := Set.Ioc a (a + 1)) (fun _ hx ↦ hx.1) (measure_ne_top _ _))
  rw [measureReal_def]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hmeas_s

end ChiSquaredLowerBound

/-! ### 3. Basis vectors, matrix independence, and 3-vertex correlation bound -/

section CorrelationBound

private lemma norm_sq_single_sub_single {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 2 := by
  have hinner : @inner ℝ _ _ (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) = 0 := by
    rw [EuclideanSpace.inner_single_left]; simp [hij.symm]
  rw [norm_sub_sq_real, hinner]; simp; norm_num

private lemma sum_mul_single_sub_single {n : ℕ} (row : Fin n → ℝ) (i j : Fin n) :
    ∑ s : Fin n, row s * (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)) s =
      row i - row j := by
  have hterm : ∀ s : Fin n, row s *
      (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)) s =
        (if s = i then row s else 0) - (if s = j then row s else 0) := fun s ↦ by
    simp only [WithLp.ofLp_sub, Pi.sub_apply, PiLp.single_apply]; split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma hasLaw_entries_jlGaussianMatrixMeasure (q n : ℕ) :
    HasLaw (fun (Q : Fin q → Fin n → ℝ) (p : Fin q × Fin n) ↦ Q p.1 p.2)
      (Measure.pi fun _ : Fin q × Fin n ↦ gaussianReal (0 : ℝ) 1)
      (jlGaussianMatrixMeasure q n) := by
  let _ := isProbabilityMeasure_jlGaussianMatrixMeasure q n
  have hmeas : Measurable fun (Q : Fin q → Fin n → ℝ) (p : Fin q × Fin n) ↦ Q p.1 p.2 :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine ⟨hmeas.aemeasurable, ?_⟩; symm; refine Measure.pi_eq fun s hs ↦ ?_
  have hpre : (fun (Q : Fin q → Fin n → ℝ) (p : Fin q × Fin n) ↦ Q p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun r : Fin q ↦ Set.univ.pi fun c : Fin n ↦ s (r, c)) := by
    ext Q; simp [Set.mem_pi]
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs), hpre, jlGaussianMatrixMeasure_def,
    Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (f := fun p : Fin q × Fin n ↦ gaussianReal (0 : ℝ) 1 (s p))).symm

private lemma iIndepFun_entries_jlGaussianMatrixMeasure (q n : ℕ) :
    iIndepFun (fun (p : Fin q × Fin n) (Q : Fin q → Fin n → ℝ) ↦ Q p.1 p.2)
      (jlGaussianMatrixMeasure q n) := by
  let _ := isProbabilityMeasure_jlGaussianMatrixMeasure q n
  have hlaw := hasLaw_entries_jlGaussianMatrixMeasure q n
  rw [iIndepFun_iff_hasLaw_pi_pi]
  · simpa [Function.comp_def] using hlaw
  · intro p
    refine ⟨((measurable_pi_apply p.2).comp (measurable_pi_apply p.1)).aemeasurable, ?_⟩
    have hcoord := (measurePreserving_eval
      (fun _ : Fin q × Fin n ↦ gaussianReal (0 : ℝ) 1) p).map_eq
    have hcomp : Measure.map (Function.eval p) (Measure.map (fun (Q : Fin q → Fin n → ℝ)
          (p' : Fin q × Fin n) ↦ Q p'.1 p'.2) (jlGaussianMatrixMeasure q n)) =
        Measure.map (fun Q : Fin q → Fin n → ℝ ↦ Q p.1 p.2) (jlGaussianMatrixMeasure q n) :=
      Measure.map_map (measurable_pi_apply p) (measurable_pi_iff.mpr fun p' ↦
        (measurable_pi_apply p'.2).comp (measurable_pi_apply p'.1))
    rw [← hlaw.map_eq, hcomp] at hcoord; exact hcoord

private lemma hasLaw_pair_sq_diff_jlGaussianMatrixMeasure {q n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    HasLaw (fun Q : Fin q → Fin n → ℝ ↦ (∑ r : Fin q, (Q r i - Q r j) ^ 2) / 2)
      (TauCeti.Probability.chiSquaredMeasure q) (jlGaussianMatrixMeasure q n) := by
  let u : EuclideanSpace ℝ (Fin n) :=
    (1 / √2) • (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ))
  have hu_norm : ‖u‖ = 1 := by
    have hu_sq : ‖u‖ ^ 2 = 1 := by
      dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
        norm_sq_single_sub_single hij, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp (by simpa using hu_sq)
  have hdot : ∀ Q : Fin q → Fin n → ℝ,
      (∑ r : Fin q, (∑ s : Fin n, Q r s * u s) ^ 2) =
        (∑ r : Fin q, (Q r i - Q r j) ^ 2) / 2 := fun Q ↦ by
    have hrow : ∀ r : Fin q, (∑ s : Fin n, Q r s * u s) ^ 2 = (Q r i - Q r j) ^ 2 / 2 :=
      fun r ↦ by
        have hsum : ∑ s : Fin n, Q r s * u s = (1 / √2) * (Q r i - Q r j) := by
          have hterm : ∀ s : Fin n, Q r s * u s = (1 / √2) * (Q r s *
              (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)) s) :=
            fun s ↦ by
              change Q r s * ((1 / √2) * (EuclideanSpace.single i (1 : ℝ) -
                EuclideanSpace.single j (1 : ℝ)) s) = _; ring
          simp_rw [hterm, ← Finset.mul_sum, sum_mul_single_sub_single]
        rw [hsum, mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; ring
    simp_rw [hrow, ← Finset.sum_div]
  simpa only [hdot] using hasLaw_sum_sq_gaussianMatrixMeasure (k := q) hu_norm

private lemma row_transform_hasLaw_pi_gaussianReal {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    HasLaw (fun g : Fin n → ℝ ↦ ![√(2 / 3) * (g a - (g b + g c) / 2), (g b - g c) / √2])
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal (0 : ℝ) 1)
      (Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) := by
  let rowLaw : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1
  let v : Fin 3 → Fin n := ![a, b, c]
  have hv_inj : Function.Injective v := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [v]
  have hpi3 : HasLaw (fun (g : Fin n → ℝ) (j : Fin 3) ↦ g (v j))
      (Measure.pi fun _ : Fin 3 ↦ gaussianReal (0 : ℝ) 1) rowLaw :=
    (iIndepFun_iff_hasLaw_pi_pi fun j ↦ ⟨(measurable_pi_apply (v j)).aemeasurable,
      (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) (v j)).map_eq⟩).mp
      ((iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).precomp hv_inj)
  have hmg3 : HasLaw (fun g : Fin n → ℝ ↦ WithLp.toLp 2 fun j : Fin 3 ↦ g (v j))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) 1) rowLaw := by
    have hmap := HasLaw.comp ⟨(PiLp.continuous_toLp 2
      (fun _ : Fin 3 ↦ ℝ)).measurable.aemeasurable, rfl⟩ hpi3
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi, show (Measure.pi fun i : Fin 3 ↦
      gaussianReal (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 3)) i) 1) =
      Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1 by congr 1]
    exact hmap
  let L : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of ![![√(2 / 3), -√(2 / 3) / 2, -√(2 / 3) / 2], ![0, 1 / √2, -1 / √2]]
  have hcov : L * (1 : Matrix (Fin 3) (Fin 3) ℝ) * L.transpose = 1 := by
    ext i j; rw [Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [L] <;> ring_nf
    · norm_num
    · simp [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hmg2 : HasLaw (fun g : Fin n → ℝ ↦
      L.toEuclideanLin (WithLp.toLp 2 fun j : Fin 3 ↦ g (v j)) + 0)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1) rowLaw := by
    have hL : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ L.toEuclideanLin x + 0) :=
      (L.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const).measurable
    have hc := HasLaw.comp ⟨hL.aemeasurable, rfl⟩ hmg3
    rwa [TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L 0,
      map_zero, add_zero, hcov] at hc
  rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0] at hmg2
  have hpi2 : HasLaw (fun g : Fin n → ℝ ↦ WithLp.ofLp (L.toEuclideanLin
      (WithLp.toLp 2 fun j : Fin 3 ↦ g (v j)) + 0))
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal (0 : ℝ) 1) rowLaw := by
    have hc := HasLaw.comp ⟨(PiLp.continuous_ofLp 2
      (fun _ : Fin 2 ↦ ℝ)).measurable.aemeasurable, rfl⟩ hmg2
    rw [Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
      (PiLp.continuous_toLp 2 _).measurable] at hc
    simpa [Function.comp_def] using hc
  convert hpi2 using 1; funext g; ext i
  have happly := congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) L
    (WithLp.toLp 2 fun j : Fin 3 ↦ g (v j))) i
  fin_cases i <;> simp only [add_zero, Matrix.toLin'_apply] at * <;> rw [happly] <;>
    simp [L, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma triple_bad_prob_le {q n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {ε t : ℝ} (ht0 : 0 ≤ t) (ht6 : 6 * t < 1) :
    (jlGaussianMatrixMeasure q n).real
        ({Q | 2 * (q : ℝ) * (1 + ε) < ∑ r : Fin q, (Q r a - Q r b) ^ 2} ∩
          {Q | 2 * (q : ℝ) * (1 + ε) < ∑ r : Fin q, (Q r a - Q r c) ^ 2}) ≤
      Real.exp (-4 * (q : ℝ) * (1 + ε) * t) *
        ((1 - 6 * t) ^ (-1 / 2 : ℝ) * (1 - 2 * t) ^ (-1 / 2 : ℝ)) ^ q := by
  let P := jlGaussianMatrixMeasure q n; let _ := isProbabilityMeasure_jlGaussianMatrixMeasure q n
  let trans : (Fin n → ℝ) → Fin 2 → ℝ := fun g ↦
    ![√(2 / 3) * (g a - (g b + g c) / 2), (g b - g c) / √2]
  let w : Fin 2 → ℝ := ![3, 1]; let f : (Fin 2 → ℝ) → ℝ := fun z ↦ ∑ j : Fin 2, w j * z j ^ 2
  let W : Fin q → (Fin q → Fin n → ℝ) → ℝ := fun r Q ↦ (Q r a - Q r b) ^ 2 + (Q r a - Q r c) ^ 2
  have hW_eq : ∀ r Q, W r Q = f (trans (Q r)) := fun r Q ↦ by
    simp only [W, f, Fin.sum_univ_two, w, trans, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_pow, Real.sq_sqrt (by norm_num), div_pow, Real.sq_sqrt (by norm_num)]; ring
  have htrans_r : ∀ r : Fin q, HasLaw (fun Q : Fin q → Fin n → ℝ ↦ trans (Q r))
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal (0 : ℝ) 1) P := fun r ↦
    (row_transform_hasLaw_pi_gaussianReal hab hac hbc).comp (by
      dsimp [P]; rw [jlGaussianMatrixMeasure_def]
      exact ⟨(measurable_pi_apply r).aemeasurable, (measurePreserving_eval _ r).map_eq⟩)
  have hW_meas : ∀ r : Fin q, Measurable (W r) := fun r ↦ by dsimp [W]; fun_prop
  have hW_indep : iIndepFun W P := by
    have hrows : iIndepFun (fun (r : Fin q) (Q : Fin q → Fin n → ℝ) ↦ Q r) P := by
      dsimp [P]; rw [jlGaussianMatrixMeasure_def]
      exact iIndepFun_pi (X := fun _ ↦ (id : (Fin n → ℝ) → Fin n → ℝ)) fun _ ↦ aemeasurable_id
    let g : (Fin n → ℝ) → ℝ := fun row ↦ (row a - row b) ^ 2 + (row a - row c) ^ 2
    simpa [Function.comp_def, g, W] using hrows.comp (fun _ ↦ g) (fun _ ↦ by dsimp [g]; fun_prop)
  have ht_w : ∀ j : Fin 2, 2 * t * w j < 1 := fun j ↦ by fin_cases j <;> dsimp [w] <;> linarith
  have hsum_int : Integrable (fun Q ↦ Real.exp (t * ∑ r : Fin q, W r Q)) P := by
    simpa only [Finset.sum_apply] using
      hW_indep.integrable_exp_mul_sum hW_meas (s := Finset.univ) fun r _ ↦ by
        have heq : (fun Q ↦ Real.exp (t * W r Q)) =
            (fun z ↦ Real.exp (t * f z)) ∘ (fun Q ↦ trans (Q r)) :=
          funext fun Q ↦ by simp [hW_eq]
        rw [heq, ← integrable_map_measure (by fun_prop) (htrans_r r).aemeasurable,
          (htrans_r r).map_eq]
        exact (TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff w t).mpr ht_w
  have hmgf_r : ∀ r : Fin q,
      mgf (W r) P t = (1 - 6 * t) ^ (-1 / 2 : ℝ) * (1 - 2 * t) ^ (-1 / 2 : ℝ) := fun r ↦ by
    have hmgf_eq : mgf (W r) P t = mgf f (Measure.pi fun _ : Fin 2 ↦ gaussianReal (0 : ℝ) 1) t := by
      rw [mgf, mgf, ← (htrans_r r).map_eq, integral_map (htrans_r r).aemeasurable (by fun_prop)]
      exact integral_congr_ae (.of_forall fun Q ↦ by simp [hW_eq])
    rw [hmgf_eq, TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal ht_w, Fin.prod_univ_two]
    dsimp [w]; ring_nf
  have hmgf_sum : mgf (fun Q ↦ ∑ r : Fin q, W r Q) P t =
      ((1 - 6 * t) ^ (-1 / 2 : ℝ) * (1 - 2 * t) ^ (-1 / 2 : ℝ)) ^ q := by
    rw [show (fun Q ↦ ∑ r : Fin q, W r Q) = ∑ r : Fin q, W r from funext fun _ ↦ by simp,
      hW_indep.mgf_sum hW_meas (t := t) Finset.univ]
    simp_rw [hmgf_r, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsub : ({Q : Fin q → Fin n → ℝ | 2 * (q : ℝ) * (1 + ε) < ∑ r : Fin q, (Q r a - Q r b) ^ 2} ∩
        {Q | 2 * (q : ℝ) * (1 + ε) < ∑ r : Fin q, (Q r a - Q r c) ^ 2}) ⊆
      {Q | 4 * (q : ℝ) * (1 + ε) ≤ ∑ r : Fin q, W r Q} := fun Q ⟨h1, h2⟩ ↦ by
    simp only [Set.mem_ofPred_eq, W, Finset.sum_add_distrib] at *; linarith
  have hmarkov := measure_ge_le_exp_mul_mgf (μ := P) (X := fun Q ↦ ∑ r : Fin q, W r Q)
    (4 * (q : ℝ) * (1 + ε)) ht0 hsum_int
  rw [hmgf_sum] at hmarkov
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  simpa [show -t * (4 * (q : ℝ) * (1 + ε)) = -4 * (q : ℝ) * (1 + ε) * t by ring] using hmarkov

end CorrelationBound

/-! ### 4. Second-moment bound, Paley–Zygmund, and the counterexample -/

section Counterexample

private lemma card_filter_lt_eq (k : ℕ) :
    2 * (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2).card + k = k * k := by
  let Slt := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2
  let Sgt := Finset.univ.filter fun p : Fin k × Fin k ↦ p.2 < p.1
  let Sdiag := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 = p.2
  have hswap : Slt.card = Sgt.card := Finset.card_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ by simp_all [Slt, Sgt]) (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h)
      (congrArg Prod.fst h)) (fun q hq ↦ ⟨(q.2, q.1), by simp_all [Slt, Sgt], rfl⟩)
  have hdiag : Sdiag.card = k := by
    simpa [Fintype.card_fin] using Finset.card_bij (s := Sdiag) (t := Finset.univ)
      (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) (fun _ hp₁ _ hp₂ h ↦ by
        simp only [Sdiag, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))) (fun i _ ↦ ⟨(i, i), by simp [Sdiag], rfl⟩)
  have hd1 : Disjoint Slt Sgt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hd2 : Disjoint (Slt ∪ Sgt) Sdiag := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ ne_of_lt h1 h2,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ ne_of_gt h1 h2⟩
  have hcard : (Slt ∪ Sgt ∪ Sdiag).card = k * k := by
    rw [show Slt ∪ Sgt ∪ Sdiag = Finset.univ from (by
      ext ⟨i, j⟩; simp only [Slt, Sgt, Sdiag, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy i j with h | h | h <;> tauto), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    ← hswap, hdiag, ← two_mul] at hcard; exact hcard

private lemma paley_zygmund_indicator_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} (s : Finset ι) (A : ι → Set Ω)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    (∫ ω, (∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ)) ω) ∂P) ^ 2 ≤
      (∫ ω, (∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2 ∂P) *
        P.real {ω | 0 < ∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ)) ω} := by
  let S : Ω → ℝ := fun ω ↦ ∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ)) ω
  let E : Set Ω := {ω | 0 < S ω}; let indE : Ω → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hS_meas : Measurable S :=
    Finset.measurable_sum s fun i hi ↦ measurable_const.indicator (hA i hi)
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hS_meas
  have hS_nonneg : ∀ ω, 0 ≤ S ω := fun ω ↦
    Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hS_memLp : MemLp S 2 P :=
    MemLp.of_bound hS_meas.aestronglyMeasurable s.card (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hS_nonneg ω)]
      calc S ω ≤ ∑ _i ∈ s, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by by_cases h : ω ∈ A i <;> simp [h]
        _ = (s.card : ℝ) := by simp)
  have hindE_memLp : MemLp indE 2 P :=
    MemLp.of_bound (measurable_const.indicator hE_meas).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by by_cases h : ω ∈ E <;> simp [indE, h])
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hS_memLp hindE_memLp
  have hlhs : ∫ ω, S ω ∂P = ∫ ω, S ω * indE ω ∂P := integral_congr_ae (.of_forall fun ω ↦ by
    by_cases h : ω ∈ E <;> [simp [indE, h]; simp [le_antisymm (not_lt.mp h) (hS_nonneg ω)]])
  have hrhs : ∫ ω, indE ω ^ 2 ∂P = P.real E := by
    rw [show (fun ω ↦ indE ω ^ 2) = E.indicator (1 : Ω → ℝ) from
      funext fun ω ↦ by by_cases h : ω ∈ E <;> simp [indE, h], integral_indicator_one hE_meas]
  rwa [← hlhs, hrhs] at hcs

private lemma overlap_pair_triple {k : ℕ} {p₁ p₂ : Fin k × Fin k}
    (h1lt : p₁.1 < p₁.2) (h2lt : p₂.1 < p₂.2) (hneq : p₁ ≠ p₂)
    (hndisj : ¬ Disjoint ({p₁.1, p₁.2} : Finset (Fin k)) {p₂.1, p₂.2}) :
    ∃ a b c : Fin k, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      p₁ = (if a < b then (a, b) else (b, a)) ∧ p₂ = (if a < c then (a, c) else (c, a)) := by
  obtain ⟨a, ha1, ha2⟩ := Finset.not_disjoint_iff.mp hndisj
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2
  rcases ha1 with rfl | rfl <;> rcases ha2 with h2 | h2
  · refine ⟨p₁.1, p₁.2, p₂.2, h1lt.ne, by rw [h2]; exact h2lt.ne,
      fun h ↦ hneq (Prod.ext h2 h), by simp [h1lt], by rw [h2]; simp [h2lt]⟩
  · refine ⟨p₁.1, p₁.2, p₂.1, h1lt.ne, by rw [h2]; exact h2lt.ne.symm, ?_, by simp [h1lt],
      by rw [h2]; simp [h2lt.not_gt]⟩
    intro h; rw [← h, ← h2] at h2lt; exact lt_asymm h1lt h2lt
  · refine ⟨p₁.2, p₁.1, p₂.2, h1lt.ne.symm, by rw [h2]; exact h2lt.ne, ?_,
      by simp [h1lt.not_gt], by rw [h2]; simp [h2lt]⟩
    intro h; rw [h, h2] at h1lt; exact lt_asymm h1lt h2lt
  · refine ⟨p₁.2, p₁.1, p₂.1, h1lt.ne.symm, by rw [h2]; exact h2lt.ne.symm,
      fun h ↦ hneq (Prod.ext h h2), by simp [h1lt.not_gt], by rw [h2]; simp [h2lt.not_gt]⟩

private lemma second_moment_bad_events_le {k q : ℕ} (ε : ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht6 : 6 * t < 1) :
    let P := jlGaussianMatrixMeasure q k
    let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p ↦ p.1 < p.2
    let A : Fin k × Fin k → Set (Fin q → Fin k → ℝ) := fun p ↦
      {Q | 2 * (q : ℝ) * (1 + ε) < ∑ r : Fin q, (Q r p.1 - Q r p.2) ^ 2}
    let S : (Fin q → Fin k → ℝ) → ℝ := fun Q ↦ ∑ p ∈ pairs, (A p).indicator (fun _ ↦ (1 : ℝ)) Q
    let p₁ : ℝ := (TauCeti.Probability.chiSquaredMeasure q).real (Set.Ioi ((q : ℝ) * (1 + ε)))
    let p₃ : ℝ := Real.exp (-4 * (q : ℝ) * (1 + ε) * t) *
      ((1 - 6 * t) ^ (-1 / 2 : ℝ) * (1 - 2 * t) ^ (-1 / 2 : ℝ)) ^ q
    (∫ Q, S Q ∂P = (pairs.card : ℝ) * p₁) ∧
      (∫ Q, S Q ^ 2 ∂P ≤ (pairs.card : ℝ) * p₁ + (k : ℝ) ^ 3 * p₃ +
        ((pairs.card : ℝ) * p₁) ^ 2) ∧ (∀ p ∈ pairs, MeasurableSet (A p)) := by
  intro P pairs A S p₁ p₃; let _ := isProbabilityMeasure_jlGaussianMatrixMeasure q k
  have hA_meas : ∀ p : Fin k × Fin k, MeasurableSet (A p) := fun p ↦
    measurableSet_lt measurable_const (by fun_prop)
  have hA_prob : ∀ p ∈ pairs, P.real (A p) = p₁ := fun p hp ↦ by
    have hlaw := hasLaw_pair_sq_diff_jlGaussianMatrixMeasure (q := q)
      (Finset.mem_filter.mp hp).2.ne
    have hset : A p = (fun Q : Fin q → Fin k → ℝ ↦ (∑ r : Fin q,
        (Q r p.1 - Q r p.2) ^ 2) / 2) ⁻¹' Set.Ioi ((q : ℝ) * (1 + ε)) := by
      ext Q; simp only [A, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]; constructor <;>
        intro h <;> linarith
    dsimp [p₁]; rw [measureReal_def, measureReal_def, ← hlaw.map_eq,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi, ← hset]
  have hES : ∫ Q, S Q ∂P = (pairs.card : ℝ) * p₁ := by
    dsimp [S]; rw [integral_finsetSum _ fun p _ ↦ (integrable_const (1 : ℝ)).indicator (hA_meas p)]
    have hterm : ∀ p ∈ pairs, ∫ Q, (A p).indicator (fun _ ↦ (1 : ℝ)) Q ∂P = p₁ := fun p hp ↦ by
      change ∫ Q, (A p).indicator (1 : (Fin q → Fin k → ℝ) → ℝ) Q ∂P = p₁
      rw [integral_indicator_one (hA_meas p), hA_prob p hp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hES2_eq : ∫ Q, S Q ^ 2 ∂P = ∑ x ∈ pairs ×ˢ pairs, P.real (A x.1 ∩ A x.2) := by
    have hsq : ∀ Q, S Q ^ 2 = ∑ x ∈ pairs ×ˢ pairs,
        (A x.1 ∩ A x.2).indicator (fun _ ↦ (1 : ℝ)) Q := fun Q ↦ by
      dsimp [S]; rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      exact Finset.sum_congr rfl fun x _ ↦ by
        by_cases h1 : Q ∈ A x.1 <;> by_cases h2 : Q ∈ A x.2 <;> simp [h1, h2]
    simp_rw [hsq]; rw [integral_finsetSum _ fun x _ ↦
      (integrable_const (1 : ℝ)).indicator ((hA_meas x.1).inter (hA_meas x.2))]
    exact Finset.sum_congr rfl fun x _ ↦ integral_indicator_one ((hA_meas x.1).inter (hA_meas x.2))
  let diag := (pairs ×ˢ pairs).filter fun x ↦ x.1 = x.2
  let disj := (pairs ×ˢ pairs).filter fun x ↦
    Disjoint ({x.1.1, x.1.2} : Finset (Fin k)) {x.2.1, x.2.2}
  let over := (pairs ×ˢ pairs).filter fun x ↦
    x.1 ≠ x.2 ∧ ¬ Disjoint ({x.1.1, x.1.2} : Finset (Fin k)) {x.2.1, x.2.2}
  have hpart : pairs ×ˢ pairs = diag ∪ (over ∪ disj) := by
    ext x; simp only [diag, over, disj, Finset.mem_union, Finset.mem_filter]; tauto
  have hd1 : Disjoint diag (over ∪ disj) := Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1,
     Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ by
       rw [h1] at h2; exact absurd h2 (Finset.not_disjoint_iff.mpr ⟨x.2.1, by simp, by simp⟩)⟩
  have hd2 : Disjoint over disj := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.2 h2
  have hdiag_le : ∑ x ∈ diag, P.real (A x.1 ∩ A x.2) ≤ (pairs.card : ℝ) * p₁ := by
    have hdiag_eq : ∀ x ∈ diag, P.real (A x.1 ∩ A x.2) = p₁ := fun x hx ↦ by
      rw [(Finset.mem_filter.mp hx).2, Set.inter_self]
      exact hA_prob x.2 (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
    rw [Finset.sum_congr rfl hdiag_eq, Finset.sum_const, nsmul_eq_mul]
    have hsub : diag.card ≤ pairs.card := Finset.card_le_card_of_injOn Prod.fst
      (fun x hx ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1) (fun x hx y hy h ↦
        Prod.ext h ((Finset.mem_filter.mp hx).2.symm.trans (h.trans (Finset.mem_filter.mp hy).2)))
    gcongr
  have hdisj_le : ∑ x ∈ disj, P.real (A x.1 ∩ A x.2) ≤ ((pairs.card : ℝ) * p₁) ^ 2 := by
    have hdisj_eq : ∀ x ∈ disj, P.real (A x.1 ∩ A x.2) = p₁ * p₁ := fun x hx ↦ by
      have hx_mem := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
      let S₁ : Finset (Fin q × Fin k) := Finset.univ ×ˢ {x.1.1, x.1.2}
      let S₂ : Finset (Fin q × Fin k) := Finset.univ ×ˢ {x.2.1, x.2.2}
      have hST : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun ⟨_, c⟩ hc1 hc2 ↦
        Finset.disjoint_left.mp (Finset.mem_filter.mp hx).2
          (Finset.mem_product.mp hc1).2 (Finset.mem_product.mp hc2).2
      have hindep_blk := (iIndepFun_entries_jlGaussianMatrixMeasure q k).indepFun_finset S₁ S₂ hST
        fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
      let g₁ : (S₁ → ℝ) → ℝ := fun f ↦ ∑ r : Fin q,
        (f ⟨(r, x.1.1), by simp [S₁]⟩ - f ⟨(r, x.1.2), by simp [S₁]⟩) ^ 2
      let g₂ : (S₂ → ℝ) → ℝ := fun f ↦ ∑ r : Fin q,
        (f ⟨(r, x.2.1), by simp [S₂]⟩ - f ⟨(r, x.2.2), by simp [S₂]⟩) ^ 2
      have hg₁ : Measurable g₁ := Finset.measurable_sum Finset.univ fun r _ ↦
        ((measurable_pi_apply (⟨(r, x.1.1), by simp [S₁]⟩ : S₁)).sub
          (measurable_pi_apply (⟨(r, x.1.2), by simp [S₁]⟩ : S₁))).pow_const 2
      have hg₂ : Measurable g₂ := Finset.measurable_sum Finset.univ fun r _ ↦
        ((measurable_pi_apply (⟨(r, x.2.1), by simp [S₂]⟩ : S₂)).sub
          (measurable_pi_apply (⟨(r, x.2.2), by simp [S₂]⟩ : S₂))).pow_const 2
      have hinter := (hindep_blk.comp hg₁ hg₂).measure_inter_preimage_eq_mul
        (Set.Ioi (2 * (q : ℝ) * (1 + ε))) (Set.Ioi (2 * (q : ℝ) * (1 + ε)))
        measurableSet_Ioi measurableSet_Ioi
      rw [show (g₁ ∘ fun Q (p : S₁) ↦ Q p.1.1 p.1.2) ⁻¹' Set.Ioi _ = A x.1 from rfl,
        show (g₂ ∘ fun Q (p : S₂) ↦ Q p.1.1 p.1.2) ⁻¹' Set.Ioi _ = A x.2 from rfl] at hinter
      rw [measureReal_def, hinter, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        hA_prob x.1 hx_mem.1, hA_prob x.2 hx_mem.2]
    rw [Finset.sum_congr rfl hdisj_eq, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (disj.card : ℝ) ≤ (pairs.card : ℝ) ^ 2 := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
        ((Finset.card_product _ _).trans (sq _).symm)
    exact (mul_le_mul_of_nonneg_right hcard_le (mul_self_nonneg _)).trans_eq (by ring)
  have hover_le : ∑ x ∈ over, P.real (A x.1 ∩ A x.2) ≤ (k : ℝ) ^ 3 * p₃ := by
    have hA_eq : ∀ u v : Fin k, A (if u < v then (u, v) else (v, u)) =
        {Q | 2 * (q : ℝ) * (1 + ε) < ∑ r : Fin q, (Q r u - Q r v) ^ 2} := fun u v ↦ by
      ext Q; simp only [A, Set.mem_ofPred_eq]; split_ifs <;>
        refine iff_of_eq (congrArg (_ < ·) (Finset.sum_congr rfl fun r _ ↦ by ring))
    have hover_ex : ∀ x ∈ over, ∃ a b c : Fin k, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        x.1 = (if a < b then (a, b) else (b, a)) ∧
        x.2 = (if a < c then (a, c) else (c, a)) := fun x hx ↦ by
      have hm := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
      exact overlap_pair_triple (Finset.mem_filter.mp hm.1).2 (Finset.mem_filter.mp hm.2).2
        (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hx).2.2
    have hterm : ∀ x ∈ over, P.real (A x.1 ∩ A x.2) ≤ p₃ := fun x hx ↦ by
      obtain ⟨a, b, c, hab, hac, hbc, hp1, hp2⟩ := hover_ex x hx
      rw [hp1, hp2, hA_eq, hA_eq]; exact triple_bad_prob_le hab hac hbc ht0 ht6
    have hover_sub : over ⊆ (Finset.univ : Finset (Fin k × Fin k × Fin k)).image
        fun y ↦ (if y.1 < y.2.1 then (y.1, y.2.1) else (y.2.1, y.1),
          if y.1 < y.2.2 then (y.1, y.2.2) else (y.2.2, y.1)) := fun x hx ↦ by
      obtain ⟨a, b, c, _, _, _, hp1, hp2⟩ := hover_ex x hx
      exact Finset.mem_image.mpr ⟨(a, b, c), Finset.mem_univ _, Prod.ext hp1.symm hp2.symm⟩
    have hcard_over : over.card ≤ k ^ 3 := (Finset.card_le_card hover_sub).trans <|
      Finset.card_image_le.trans_eq (by simp [Finset.card_univ, Fintype.card_prod]; ring)
    have h16 : 0 ≤ 1 - 6 * t := (by linarith); have h12 : 0 ≤ 1 - 2 * t := (by linarith)
    have hp3_nonneg : 0 ≤ p₃ := by dsimp [p₃]; positivity
    exact (Finset.sum_le_sum hterm).trans <| by
      rw [Finset.sum_const, nsmul_eq_mul]; gcongr; exact_mod_cast hcard_over
  refine ⟨hES, ?_, fun p _ ↦ hA_meas p⟩
  rw [hES2_eq, hpart, Finset.sum_union hd1, Finset.sum_union hd2]; linarith

private lemma jl_counterexample_prob_lt {k m : ℕ} (hm : 1 ≤ m) {ε t : ℝ} (hε : 0 ≤ ε)
    (ht0 : 0 ≤ t) (ht6 : 6 * t < 1)
    (hES_gt : 4 < (k : ℝ) * ((k : ℝ) - 1) / 2 *
      ((1 + ε) ^ (m - 1) * Real.exp (-(m : ℝ) * ε - 3 / 2) / (2 * (m : ℝ))))
    (hratio_lt : (k : ℝ) ^ 3 * (Real.exp (-4 * ((2 * m : ℕ) : ℝ) * (1 + ε) * t) *
        ((1 - 6 * t) ^ (-1 / 2 : ℝ) * (1 - 2 * t) ^ (-1 / 2 : ℝ)) ^ (2 * m)) <
      1 / 4 * ((k : ℝ) * ((k : ℝ) - 1) / 2 *
        ((1 + ε) ^ (m - 1) * Real.exp (-(m : ℝ) * ε - 3 / 2) / (2 * (m : ℝ)))) ^ 2) :
    let q : ℕ := 2 * m
    let p : Fin k → EuclideanSpace ℝ (Fin k) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    (jlGaussianMatrixMeasure q k).real
      {Q | ∀ i j : Fin k, i < j →
        (1 - ε) * ‖p i - p j‖ ^ 2 ≤
          ‖gaussianProjectionLinearMap Q (p i) - gaussianProjectionLinearMap Q (p j)‖ ^ 2 ∧
        ‖gaussianProjectionLinearMap Q (p i) - gaussianProjectionLinearMap Q (p j)‖ ^ 2 ≤
          (1 + ε) * ‖p i - p j‖ ^ 2} < 1 / 2 := by
  intro q p; let P := jlGaussianMatrixMeasure q k
  let pairs := Finset.univ.filter fun x : Fin k × Fin k ↦ x.1 < x.2
  let A : Fin k × Fin k → Set (Fin q → Fin k → ℝ) := fun x ↦
    {Q | 2 * (q : ℝ) * (1 + ε) < ∑ r : Fin q, (Q r x.1 - Q r x.2) ^ 2}
  let S Q := ∑ x ∈ pairs, (A x).indicator (fun _ ↦ (1 : ℝ)) Q
  let p₁ := (TauCeti.Probability.chiSquaredMeasure q).real (Set.Ioi ((q : ℝ) * (1 + ε)))
  let p₃ := Real.exp (-4 * (q : ℝ) * (1 + ε) * t) *
    ((1 - 6 * t) ^ (-1 / 2 : ℝ) * (1 - 2 * t) ^ (-1 / 2 : ℝ)) ^ q
  obtain ⟨hES, hES2, hA_meas⟩ := second_moment_bad_events_le (k := k) (q := q) ε ht0 ht6
  have hpz := paley_zygmund_indicator_sum (P := P) pairs A hA_meas
  change (∫ Q, S Q ∂P) ^ 2 ≤ (∫ Q, S Q ^ 2 ∂P) * P.real {Q | 0 < S Q} at hpz
  have hcard_pairs : (pairs.card : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have : (2 * pairs.card + k : ℝ) = (k * k : ℝ) := (by exact_mod_cast card_filter_lt_eq k)
    nlinarith
  have hp1_lb : (1 + ε) ^ (m - 1) * Real.exp (-(m : ℝ) * ε - 3 / 2) / (2 * (m : ℝ)) ≤ p₁ := by
    dsimp [p₁, q]; push_cast; exact chiSquaredMeasure_Ioi_ge hm hε
  have hp1_lb_pos : 0 < (1 + ε) ^ (m - 1) * Real.exp (-(m : ℝ) * ε - 3 / 2) / (2 * (m : ℝ)) :=
    (by positivity)
  have hES_gt' : 4 < (pairs.card : ℝ) * p₁ := hES_gt.trans_le (by
    rw [hcard_pairs]; exact mul_le_mul_of_nonneg_left hp1_lb
      (pos_of_mul_pos_left (lt_trans (by norm_num) hES_gt) hp1_lb_pos.le).le)
  have hratio_lt' : (k : ℝ) ^ 3 * p₃ < 1 / 4 * ((pairs.card : ℝ) * p₁) ^ 2 := by
    refine hratio_lt.trans_le ?_; rw [hcard_pairs]
    have hk1 : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 :=
      div_nonneg (by rcases k with _ | k <;> [simp; nlinarith]) zero_le_two
    have h0 := mul_nonneg hk1 hp1_lb_pos.le; gcongr
  have hES2_strict : ∫ Q, S Q ^ 2 ∂P < 2 * (∫ Q, S Q ∂P) ^ 2 := by
    have h1 : (pairs.card : ℝ) * p₁ < 1 / 4 * ((pairs.card : ℝ) * p₁) ^ 2 := by nlinarith
    calc ∫ Q, S Q ^ 2 ∂P
        ≤ (pairs.card : ℝ) * p₁ + (k : ℝ) ^ 3 * p₃ + ((pairs.card : ℝ) * p₁) ^ 2 := hES2
      _ < 2 * ((pairs.card : ℝ) * p₁) ^ 2 := by linarith
      _ = 2 * (∫ Q, S Q ∂P) ^ 2 := by rw [hES]
  have hP_pos_gt : 1 / 2 < P.real {Q | 0 < S Q} := by
    by_contra hle; push Not at hle
    have h1 : (∫ Q, S Q ^ 2 ∂P) * P.real {Q | 0 < S Q} ≤ (∫ Q, S Q ^ 2 ∂P) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hle (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith [hES2_strict, hpz]
  let good : Set (Fin q → Fin k → ℝ) := {Q | ∀ i j : Fin k, i < j →
    (1 - ε) * ‖p i - p j‖ ^ 2 ≤
      ‖gaussianProjectionLinearMap Q (p i) - gaussianProjectionLinearMap Q (p j)‖ ^ 2 ∧
    ‖gaussianProjectionLinearMap Q (p i) - gaussianProjectionLinearMap Q (p j)‖ ^ 2 ≤
      (1 + ε) * ‖p i - p j‖ ^ 2}
  have hbad_sub : {Q : Fin q → Fin k → ℝ | 0 < S Q} ⊆ goodᶜ := fun Q hSQ hQgood ↦ by
    obtain ⟨x, hx, hAx⟩ : ∃ x ∈ pairs, (A x).indicator (fun _ ↦ (1 : ℝ)) Q ≠ 0 := by
      by_contra h; push Not at h; exact absurd (Finset.sum_eq_zero h) hSQ.ne'
    have hQAx : Q ∈ A x := by by_contra hnot; exact hAx (Set.indicator_of_notMem hnot _)
    have hxlt : x.1 < x.2 := (Finset.mem_filter.mp hx).2
    have hup := (hQgood x.1 x.2 hxlt).2; dsimp [p] at hup
    rw [norm_sq_single_sub_single hxlt.ne, ← map_sub,
      norm_sq_gaussianProjectionLinearMap] at hup
    simp_rw [sum_mul_single_sub_single] at hup
    have hup' := (div_le_iff₀ (by dsimp [q]; positivity : (0 : ℝ) < q)).mp hup
    dsimp [A] at hQAx; linarith
  have hgood_meas : MeasurableSet good := by
    let F : Fin k → Fin k → (Fin q → Fin k → ℝ) → ℝ := fun i j Q ↦
      ‖gaussianProjectionLinearMap Q (p i) - gaussianProjectionLinearMap Q (p j)‖ ^ 2
    have hF : ∀ i j, Measurable (F i j) := fun i j ↦
      ((measurable_gaussianProjectionLinearMap (p i)).sub
        (measurable_gaussianProjectionLinearMap (p j))).norm.pow_const 2
    rw [show good = ⋂ (i : Fin k) (j : Fin k) (_ : i < j),
        ({Q | (1 - ε) * ‖p i - p j‖ ^ 2 ≤ F i j Q} ∩
          {Q | F i j Q ≤ (1 + ε) * ‖p i - p j‖ ^ 2}) from (by ext Q; simp [good, F])]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ (measurableSet_le measurable_const (hF i j)).inter
        (measurableSet_le (hF i j) measurable_const)
  let _ := isProbabilityMeasure_jlGaussianMatrixMeasure q k
  have h1 := measureReal_mono hbad_sub (measure_ne_top P goodᶜ)
  rw [probReal_compl_eq_one_sub hgood_meas] at h1; linarith

/-- **Counterexample to the stated `OriginalJLLemma`**: Theorem `OriginalJLLemma` in
`paper_appendix.tex` (lines 1103–1113) is false as stated (`ε = 99 / 100`, `δ = 1 / 2`,
`k = n = 10 ^ 24`, `q = 460`, `p i = EuclideanSpace.single i 1`). -/
theorem originalJLLemma_counterexample :
    ¬ (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ k n q : ℕ, 1 ≤ q → ∀ p : Fin k → EuclideanSpace ℝ (Fin n),
        (∀ i, p i ≠ 0) → 4 / ε ^ 2 * Real.log ((k : ℝ) ^ 2 / δ) ≤ (q : ℝ) →
        1 - δ ≤ (jlGaussianMatrixMeasure q n).real
          {Q | ∀ i j : Fin k, i < j →
            (1 - ε) * ‖p i - p j‖ ^ 2 ≤
              ‖gaussianProjectionLinearMap Q (p i) - gaussianProjectionLinearMap Q (p j)‖ ^ 2 ∧
            ‖gaussianProjectionLinearMap Q (p i) - gaussianProjectionLinearMap Q (p j)‖ ^ 2 ≤
              (1 + ε) * ‖p i - p j‖ ^ 2}) := by
  intro hJL
  let k : ℕ := 10 ^ 24; let m : ℕ := 230; let q : ℕ := 2 * m
  let ε : ℝ := 99 / 100; let δ : ℝ := 1 / 2
  let p : Fin k → EuclideanSpace ℝ (Fin k) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hp_ne : ∀ i : Fin k, p i ≠ 0 := fun i h ↦ by have := congrArg norm h; simp [p] at this
  have hdim : 4 / ε ^ 2 * Real.log ((k : ℝ) ^ 2 / δ) ≤ (q : ℝ) := by
    have hlog10 : Real.log 10 < (10 / 3) * Real.log 2 := by
      have h1 : Real.log ((10 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 10) :=
        Real.log_lt_log (by positivity) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at h1; norm_num at h1; linarith
    have hlog_ub : Real.log ((k : ℝ) ^ 2 / δ) < 161 * Real.log 2 := by
      rw [show (k : ℝ) ^ 2 / δ = (2 : ℝ) * (10 : ℝ) ^ 48 by norm_num [k, δ],
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; linarith
    have hlog2 : Real.log 2 < 7 / 10 := Real.log_two_lt_d9.trans (by norm_num)
    calc 4 / ε ^ 2 * Real.log ((k : ℝ) ^ 2 / δ)
        ≤ 4 / ε ^ 2 * (161 * (7 / 10)) := by gcongr; linarith
      _ ≤ (q : ℝ) := by norm_num [ε, q, m]
  have hgood := hJL ε (by norm_num [ε]) δ (by norm_num [δ]) k k q (by norm_num [q, m]) p hp_ne hdim
  have hexp_1_lt_3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp_1_lt_68 : Real.exp 1 < 68 / 25 := Real.exp_one_lt_d9.trans (by norm_num)
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := (by norm_num [k])
  have hES_gt : 4 < (k : ℝ) * ((k : ℝ) - 1) / 2 *
      ((1 + ε) ^ (m - 1) * Real.exp (-(m : ℝ) * ε - 3 / 2) / (2 * (m : ℝ))) := by
    have hexp230 : Real.exp (230 : ℝ) ≤ 3 ^ 230 := by
      rw [show (230 : ℝ) = ((230 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le hexp_1_lt_3.le 230
    have hexp_ge : (3 ^ 230 : ℝ)⁻¹ ≤ Real.exp (-(m : ℝ) * ε - 3 / 2) :=
      (inv_anti₀ (Real.exp_pos 230) hexp230).trans <|
        by rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by norm_num [m, ε])
    have hcard_ge : (k : ℝ) ^ 2 / 4 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by nlinarith
    calc (4 : ℝ) < (k : ℝ) ^ 2 / 4 * ((1 + ε) ^ 229 * (3 ^ 230 : ℝ)⁻¹ / (2 * (m : ℝ))) := by
          norm_num [k, m, ε]
      _ ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 *
          ((1 + ε) ^ (m - 1) * Real.exp (-(m : ℝ) * ε - 3 / 2) / (2 * (m : ℝ))) := by
          rw [show m - 1 = 229 by norm_num [m]]; gcongr
  have hratio_lt : (k : ℝ) ^ 3 * (Real.exp (-4 * ((2 * m : ℕ) : ℝ) * (1 + ε) * (9 / 100)) *
        ((1 - 6 * (9 / 100 : ℝ)) ^ (-1 / 2 : ℝ) *
          (1 - 2 * (9 / 100 : ℝ)) ^ (-1 / 2 : ℝ)) ^ (2 * m)) <
      1 / 4 * ((k : ℝ) * ((k : ℝ) - 1) / 2 *
        ((1 + ε) ^ (m - 1) * Real.exp (-(m : ℝ) * ε - 3 / 2) / (2 * (m : ℝ)))) ^ 2 := by
    have hp3_eq : ((1 - 6 * (9 / 100 : ℝ)) ^ (-1 / 2 : ℝ) *
          (1 - 2 * (9 / 100 : ℝ)) ^ (-1 / 2 : ℝ)) ^ (2 * m) = (2500 / 943 : ℝ) ^ 230 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num),
        show (1 - 6 * (9 / 100 : ℝ)) * (1 - 2 * (9 / 100 : ℝ)) = 943 / 2500 by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show (-1 / 2 : ℝ) * ((2 * m : ℕ) : ℝ) = -((230 : ℕ) : ℝ) by norm_num [m],
        Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, inv_div]
    have hexp_diff : Real.exp (-4 * ((2 * m : ℕ) : ℝ) * (1 + ε) * (9 / 100)) /
          (Real.exp (-(m : ℝ) * ε - 3 / 2)) ^ 2 ≤ (68 / 25 : ℝ) ^ 129 := by
      rw [← Real.exp_nat_mul, ← Real.exp_sub]
      calc Real.exp (-4 * ((2 * m : ℕ) : ℝ) * (1 + ε) * (9 / 100) -
              (2 : ℕ) * (-(m : ℝ) * ε - 3 / 2))
          ≤ Real.exp 129 := Real.exp_le_exp.mpr (by norm_num [m, ε])
        _ = (Real.exp 1) ^ 129 := by
            rw [show (129 : ℝ) = ((129 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        _ ≤ (68 / 25 : ℝ) ^ 129 := pow_le_pow_left₀ (Real.exp_pos 1).le hexp_1_lt_68.le 129
    have hk3_le : (k : ℝ) ^ 3 ≤ 2 / (k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) ^ 2 :=
      (div_le_iff₀ (by positivity)).mp (by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
    have hexp_le : Real.exp (-4 * ((2 * m : ℕ) : ℝ) * (1 + ε) * (9 / 100)) ≤
        (68 / 25 : ℝ) ^ 129 * (Real.exp (-(m : ℝ) * ε - 3 / 2)) ^ 2 :=
      (div_le_iff₀ (by positivity)).mp hexp_diff
    let A : ℝ := ((k : ℝ) * ((k : ℝ) - 1)) ^ 2 * (Real.exp (-(m : ℝ) * ε - 3 / 2)) ^ 2
    have hA_pos : 0 < A := by dsimp [A]; positivity
    have hnum : (2 / (k : ℝ)) * (68 / 25 : ℝ) ^ 129 * (2500 / 943 : ℝ) ^ 230 <
        1 / 4 * (((1 + ε) ^ 2) ^ 229 / (4 * (2 * (m : ℝ)) ^ 2)) := by norm_num [k, m, ε]
    rw [hp3_eq, ← mul_assoc]
    calc (k : ℝ) ^ 3 * Real.exp (-4 * ((2 * m : ℕ) : ℝ) * (1 + ε) * (9 / 100)) *
          (2500 / 943 : ℝ) ^ 230
        ≤ (2 / (k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) ^ 2) *
            ((68 / 25 : ℝ) ^ 129 * (Real.exp (-(m : ℝ) * ε - 3 / 2)) ^ 2) *
            (2500 / 943 : ℝ) ^ 230 := by gcongr
      _ = ((2 / (k : ℝ)) * (68 / 25 : ℝ) ^ 129 * (2500 / 943 : ℝ) ^ 230) * A := by
            dsimp [A]; ring
      _ < (1 / 4 * (((1 + ε) ^ 2) ^ 229 / (4 * (2 * (m : ℝ)) ^ 2))) * A :=
            mul_lt_mul_of_pos_right hnum hA_pos
      _ = 1 / 4 * ((k : ℝ) * ((k : ℝ) - 1) / 2 *
            ((1 + ε) ^ (m - 1) * Real.exp (-(m : ℝ) * ε - 3 / 2) / (2 * (m : ℝ)))) ^ 2 := by
            rw [show m - 1 = 229 by norm_num [m]]; simp only [mul_pow, div_pow]
            rw [← pow_mul, show 229 * 2 = 2 * 229 by norm_num, pow_mul]; dsimp [A]; ring
  have hlt := jl_counterexample_prob_lt (k := k) (m := m) (by norm_num [m]) (by norm_num [ε])
    (t := 9 / 100) (by norm_num) (by norm_num) hES_gt hratio_lt
  change (jlGaussianMatrixMeasure q k).real _ < 1 / 2 at hlt; dsimp [δ] at hgood; linarith

end Counterexample

end Papers.arxiv_2404_10148
