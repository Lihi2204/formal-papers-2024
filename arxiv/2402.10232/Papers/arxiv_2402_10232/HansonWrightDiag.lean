module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, "Simple, unified analysis of
   Johnson-Lindenstrauss with applications", arXiv:2402.10232 (v4),
   https://arxiv.org/abs/2402.10232. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10232.HansonWright

import Papers.arxiv_2402_10232.Gaussianization
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Diagonal and Non-Negative Diagonal High-Dimensional Hanson-Wright Inequalities

Formalization of `appendix/nnd-hdhw.tex:2-29` in Yingru Li, *"Simple, unified analysis of
Johnson-Lindenstrauss with applications"* (`arXiv:2402.10232v4`):

1. `hasSubGammaMGF_diag_norm_sq_sub`: sub-gamma MGF bound for weighted squared norms.
2. `measureReal_diag_norm_sq_sub_ge_le` (`eq:hdhw-diag`): upper tail bound (`1 / 16`) for
   non-negatively weighted diagonal sums.
3. `measureReal_quadForm_ge_le_of_diag_nonneg` (repaired `thm:hdhw-diag`): shifted one-sided upper
   tail bound `2 * exp (-(1 / 256) * min ...)` for full quadratic forms with `0 ≤ A i i`.

## Source correspondence
* `appendix/nnd-hdhw.tex`: `\label{thm:hdhw-diag}`, `\label{eq:hdhw-diag}`.

## Formalization notes
* `thm:hdhw-diag` (`appendix/nnd-hdhw.tex:2-10`) omits the diagonal expectation shift
  `m * ∑ i, A i i * (K i) ^ 2` and prefactor `2` (one-sided upper tail; no two-sided lower tail
  holds without lower variance control). `measureReal_quadForm_ge_le_of_diag_nonneg` proves the
  repaired inequality.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace
open scoped InnerProductSpace

namespace Papers.arxiv_2402_10232

section NonnegDiagHDHW

private lemma exp_neg_bernstein_le_exp_neg_min {v c t : ℝ} (hv : 0 < v) (hc : 0 < c)
    (ht : 0 ≤ t) :
    Real.exp (-t ^ 2 / (2 * (4 * v + 4 * c * t))) ≤
      Real.exp (-(1 / 16 : ℝ) * min (t ^ 2 / v) (t / c)) := by
  refine Real.exp_le_exp.mpr ?_; rw [neg_div, neg_mul, neg_le_neg_iff]
  rcases le_total (c * t) v with hcv | hvc
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
      ((le_of_eq (show (1 / 16 : ℝ) * (t ^ 2 / v) = t ^ 2 / (16 * v) by ring)).trans
        (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)))
  · have ht_pos : 0 < t := by by_contra hle; push Not at hle; nlinarith [mul_pos hv hc]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
      ((le_of_eq (show (1 / 16 : ℝ) * (t / c) = t ^ 2 / (16 * c * t) by
        field_simp [ht_pos.ne'])).trans
        (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by nlinarith)))

/-- **Sub-gamma MGF bound for non-negative diagonal quadratic forms**. -/
theorem hasSubGammaMGF_diag_norm_sq_sub {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {K : Fin n → ℝ≥0} {Kmax : ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P)
    (hKmax : ∀ i, K i ≤ Kmax) {A : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ i, 0 ≤ A i i) :
    HasSubGammaMGF (fun ω ↦ ∑ i : Fin n, A i i * (‖X i ω‖ ^ 2 - (m : ℝ) * (K i : ℝ) ^ 2))
        (4 * m * Kmax ^ 4 * Real.toNNReal (∑ i : Fin n, A i i ^ 2))
        (4 * Kmax ^ 2 * Finset.univ.sup fun i : Fin n ↦ ‖A i i‖₊) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hcomp : iIndepFun
      (fun (i : Fin n) ω ↦ A i i * (‖X i ω‖ ^ 2 - (m : ℝ) * (K i : ℝ) ^ 2)) P :=
    hindep.comp (fun i v ↦ A i i * (‖v‖ ^ 2 - (m : ℝ) * (K i : ℝ) ^ 2)) (fun _ ↦ by fun_prop)
  have hterm (i : Fin n) : HasSubGammaMGF
      (fun ω ↦ A i i * (‖X i ω‖ ^ 2 - (m : ℝ) * (K i : ℝ) ^ 2))
      (‖A i i‖₊ ^ 2 * (4 * m * K i ^ 4)) (‖A i i‖₊ * (4 * K i ^ 2)) P := by
    have hcoe : (‖A i i‖₊ : ℝ) = A i i := by simp [Real.norm_of_nonneg (hdiag i)]
    simpa only [hcoe] using (hasSubGammaMGF_norm_sq_sub (hX i)).const_mul_nonneg ‖A i i‖₊
  refine (HasSubGammaMGF.sum_of_iIndepFun hcomp (s := Finset.univ) (fun i _ ↦ hterm i)).mono
    ?_ (Finset.sup_le fun i _ ↦ ?_)
  · rw [← NNReal.coe_le_coe]; push_cast
    rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_; simp only [Real.norm_eq_abs, sq_abs]
    have hK4 : (K i : ℝ) ^ 4 ≤ (Kmax : ℝ) ^ 4 := pow_le_pow_left₀ (K i).coe_nonneg (hKmax i) 4
    calc A i i ^ 2 * (4 * (m : ℝ) * (K i : ℝ) ^ 4)
        ≤ A i i ^ 2 * (4 * (m : ℝ) * (Kmax : ℝ) ^ 4) := by gcongr
      _ = 4 * (m : ℝ) * (Kmax : ℝ) ^ 4 * A i i ^ 2 := by ring
  · rw [mul_comm ‖A i i‖₊ (4 * K i ^ 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bot_le (hKmax i) 2) bot_le)
      (Finset.le_sup (f := fun j : Fin n ↦ ‖A j j‖₊) (Finset.mem_univ i)) bot_le bot_le

/-- **Diagonal Hanson-Wright inequality (`eq:hdhw-diag`, `appendix/nnd-hdhw.tex:13-17`)**. -/
theorem measureReal_diag_norm_sq_sub_ge_le {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {K : Fin n → ℝ≥0} {Kmax : ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P)
    (hKmax : ∀ i, K i ≤ Kmax) {A : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ i, 0 ≤ A i i)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (m : ℝ) * ∑ i : Fin n, A i i * (K i : ℝ) ^ 2 + t ≤
        ∑ i : Fin n, A i i * ‖X i ω‖ ^ 2} ≤
      Real.exp (-(1 / 16 : ℝ) *
        min (t ^ 2 / ((m : ℝ) * (Kmax : ℝ) ^ 4 * ∑ i : Fin n, A i i ^ 2))
          (t / ((Kmax : ℝ) ^ 2 * ((Finset.univ.sup fun i : Fin n ↦ ‖A i i‖₊ : ℝ≥0) : ℝ)))) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set a_max : ℝ := ((Finset.univ.sup fun i : Fin n ↦ ‖A i i‖₊ : ℝ≥0) : ℝ)
  set v₀ : ℝ := (m : ℝ) * (Kmax : ℝ) ^ 4 * ∑ i : Fin n, A i i ^ 2
  set c₀ : ℝ := (Kmax : ℝ) ^ 2 * a_max
  have hv₀ : 0 ≤ v₀ := by dsimp [v₀]; positivity
  have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; positivity
  have hprob_le_one : P.real {ω | (m : ℝ) * ∑ i : Fin n, A i i * (K i : ℝ) ^ 2 + t ≤
      ∑ i : Fin n, A i i * ‖X i ω‖ ^ 2} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rcases hv₀.eq_or_lt with hv_eq | hv_pos
  · simp only [← hv_eq, div_zero]
    rw [min_eq_left (div_nonneg ht hc₀), mul_zero, Real.exp_zero]; exact hprob_le_one
  rcases hc₀.eq_or_lt with hc_eq | hc_pos
  · simp only [← hc_eq, div_zero]
    rw [min_eq_right (div_nonneg (sq_nonneg t) hv_pos.le), mul_zero, Real.exp_zero]
    exact hprob_le_one
  have hset : {ω : Ω | (m : ℝ) * ∑ i : Fin n, A i i * (K i : ℝ) ^ 2 + t ≤
      ∑ i : Fin n, A i i * ‖X i ω‖ ^ 2} =
      {ω : Ω | t ≤ ∑ i : Fin n, A i i * (‖X i ω‖ ^ 2 - (m : ℝ) * (K i : ℝ) ^ 2)} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    have hrew : (m : ℝ) * ∑ i : Fin n, A i i * (K i : ℝ) ^ 2 +
        ∑ i : Fin n, A i i * (‖X i ω‖ ^ 2 - (m : ℝ) * (K i : ℝ) ^ 2) =
        ∑ i : Fin n, A i i * ‖X i ω‖ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    constructor <;> intro h <;> linarith
  rw [hset]
  have htail := (hasSubGammaMGF_diag_norm_sq_sub hindep hX hKmax hdiag).measureReal_ge_le ht
  refine htail.trans ?_
  have hcast : ((4 * m * Kmax ^ 4 * Real.toNNReal (∑ i : Fin n, A i i ^ 2) : ℝ≥0) : ℝ) +
      ((4 * Kmax ^ 2 * Finset.univ.sup fun i : Fin n ↦ ‖A i i‖₊ : ℝ≥0) : ℝ) * t =
      4 * v₀ + 4 * c₀ * t := by
    push_cast; rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    dsimp [v₀, c₀]; ring
  rw [hcast]; exact exp_neg_bernstein_le_exp_neg_min hv_pos hc_pos ht

/-- **Repaired High-Dimensional Hanson-Wright with non-negative diagonal (`thm:hdhw-diag`)**. -/
theorem measureReal_quadForm_ge_le_of_diag_nonneg {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {K : Fin n → ℝ≥0} {Kmax : ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, IsSubgaussianVecK (X i) (K i) P)
    (hKmax : ∀ i, K i ≤ Kmax) {A : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ i, 0 ≤ A i i)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (m : ℝ) * ∑ i : Fin n, A i i * (K i : ℝ) ^ 2 + t ≤
        ∑ i : Fin n, ∑ j : Fin n, A i j * ⟪X i ω, X j ω⟫_ℝ} ≤
      2 * Real.exp (-(1 / 256 : ℝ) *
        min (t ^ 2 / ((m : ℝ) * (Kmax : ℝ) ^ 4 * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2))
          (t / ((Kmax : ℝ) ^ 2 * ‖A‖))) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hle : P.real {ω | (m : ℝ) * ∑ i : Fin n, A i i * (K i : ℝ) ^ 2 + 0 ≤
        ∑ i : Fin n, ∑ j : Fin n, A i j * ⟪X i ω, X j ω⟫_ℝ} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    simp only [add_zero] at hle; simp; linarith
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.cast_zero, zero_mul, div_zero]
    rw [min_eq_left (div_nonneg ht (by positivity)), mul_zero, Real.exp_zero, mul_one]
    have hle : P.real {ω | 0 + t ≤ ∑ i : Fin n, ∑ j : Fin n, A i j * ⟪X i ω, X j ω⟫_ℝ} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    linarith
  rcases eq_or_lt_of_le Kmax.coe_nonneg with hK0 | hKpos
  · simp only [← hK0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, div_zero, min_self, Real.exp_zero, mul_one]
    have hle : P.real {ω | (m : ℝ) * ∑ i : Fin n, A i i * (K i : ℝ) ^ 2 + t ≤
        ∑ i : Fin n, ∑ j : Fin n, A i j * ⟪X i ω, X j ω⟫_ℝ} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    linarith
  have hsub : {ω | (m : ℝ) * ∑ i : Fin n, A i i * (K i : ℝ) ^ 2 + t ≤
        ∑ i : Fin n, ∑ j : Fin n, A i j * ⟪X i ω, X j ω⟫_ℝ} ⊆
      {ω | (m : ℝ) * ∑ i : Fin n, A i i * (K i : ℝ) ^ 2 + t / 2 ≤
          ∑ i : Fin n, A i i * ‖X i ω‖ ^ 2} ∪
        {ω | t / 2 ≤ vecQuadFormOffDiag A (fun i ↦ X i ω)} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rw [vecQuadForm_eq_diag_add_offDiag] at hω; by_contra hcon; push Not at hcon; linarith
  have hdiag_bd : P.real {ω | (m : ℝ) * ∑ i : Fin n, A i i * (K i : ℝ) ^ 2 + t / 2 ≤
      ∑ i : Fin n, A i i * ‖X i ω‖ ^ 2} ≤
      Real.exp (-(1 / 256 : ℝ) *
        min (t ^ 2 / ((m : ℝ) * (Kmax : ℝ) ^ 4 * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2))
          (t / ((Kmax : ℝ) ^ 2 * ‖A‖))) := by
    by_cases ha0 : (Finset.univ.sup fun i : Fin n ↦ ‖A i i‖₊ : ℝ≥0) = 0
    · have hAi : ∀ i : Fin n, A i i = 0 := fun i ↦ by
        have hle : ‖A i i‖₊ ≤ 0 := ha0 ▸
          Finset.le_sup (f := fun j : Fin n ↦ ‖A j j‖₊) (Finset.mem_univ i)
        simpa [Real.norm_of_nonneg (hdiag i)] using le_antisymm hle bot_le
      have hemp : {ω : Ω | (m : ℝ) * ∑ i : Fin n, A i i * (K i : ℝ) ^ 2 + t / 2 ≤
          ∑ i : Fin n, A i i * ‖X i ω‖ ^ 2} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hAi,
          zero_mul, Finset.sum_const_zero, mul_zero, zero_add]; linarith
      rw [hemp, measureReal_empty]; exact Real.exp_nonneg _
    have ha_pos : 0 < ((Finset.univ.sup fun i : Fin n ↦ ‖A i i‖₊ : ℝ≥0) : ℝ) :=
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha0)
    have hdiag_sum_pos : 0 < ∑ i : Fin n, A i i ^ 2 := by
      by_contra hle; push Not at hle
      have h0 := le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hAi : ∀ i : Fin n, A i i = 0 := fun i ↦
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 i
          (Finset.mem_univ i))
      exact ha0 (le_antisymm (Finset.sup_le fun i _ ↦ by simp [hAi i]) bot_le)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hdiag_frob : ∑ i : Fin n, A i i ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
      have hoff_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, A.offDiagPart i j ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [Matrix.sum_diag_sq_add_sum_offDiagPart_sq A]
    have hdiag_op : ((Finset.univ.sup fun i : Fin n ↦ ‖A i i‖₊ : ℝ≥0) : ℝ) ≤ ‖A‖ := by
      exact_mod_cast (Finset.sup_le fun i _ ↦ by
        change (‖A i i‖₊ : ℝ) ≤ (‖A‖₊ : ℝ)
        simpa [Real.norm_eq_abs] using Matrix.abs_diag_le_l2_opNorm A i :
          Finset.univ.sup (fun i : Fin n ↦ ‖A i i‖₊) ≤ ‖A‖₊)
    refine (measureReal_diag_norm_sq_sub_ge_le hindep hX hKmax hdiag (by positivity)).trans
      (Real.exp_le_exp.mpr ?_)
    rw [neg_mul, neg_mul, neg_le_neg_iff, mul_min_of_nonneg _ _ (by norm_num),
      mul_min_of_nonneg _ _ (by norm_num)]
    refine min_le_min ?_ ?_
    · rw [show (1 / 16 : ℝ) * ((t / 2) ^ 2 / ((m : ℝ) * (Kmax : ℝ) ^ 4 * ∑ i : Fin n, A i i ^ 2)) =
          (1 / 64 : ℝ) * (t ^ 2 / ((m : ℝ) * (Kmax : ℝ) ^ 4 * ∑ i : Fin n, A i i ^ 2)) by ring]
      exact mul_le_mul (by norm_num) (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
        (by gcongr)) (div_nonneg (sq_nonneg t) (by positivity)) (by norm_num)
    · rw [show (1 / 16 : ℝ) * ((t / 2) / ((Kmax : ℝ) ^ 2 *
          ((Finset.univ.sup fun i : Fin n ↦ ‖A i i‖₊ : ℝ≥0) : ℝ))) =
          (1 / 32 : ℝ) * (t / ((Kmax : ℝ) ^ 2 *
            ((Finset.univ.sup fun i : Fin n ↦ ‖A i i‖₊ : ℝ≥0) : ℝ))) by ring]
      exact mul_le_mul (by norm_num) (div_le_div_of_nonneg_left ht (by positivity) (by gcongr))
        (div_nonneg ht (by positivity)) (by norm_num)
  have hoff_bd : P.real {ω | t / 2 ≤ vecQuadFormOffDiag A (fun i ↦ X i ω)} ≤
      Real.exp (-(1 / 256 : ℝ) *
        min (t ^ 2 / ((m : ℝ) * (Kmax : ℝ) ^ 4 * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2))
          (t / ((Kmax : ℝ) ^ 2 * ‖A‖))) := by
    refine (measureReal_vecQuadFormOffDiag_ge_le hindep hX hKmax A (by positivity)).trans
      (Real.exp_le_exp.mpr ?_)
    rw [neg_mul, neg_le_neg_iff, mul_min_of_nonneg _ _ (by norm_num)]
    refine min_le_min ?_ ?_
    · rw [show (t / 2) ^ 2 / (64 * (m : ℝ) * (Kmax : ℝ) ^ 4 * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2) =
          (1 / 256 : ℝ) * (t ^ 2 / ((m : ℝ) * (Kmax : ℝ) ^ 4 *
            ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2)) by ring]
    · rw [show (t / 2) / (8 * (Kmax : ℝ) ^ 2 * ‖A‖) =
          (1 / 16 : ℝ) * (t / ((Kmax : ℝ) ^ 2 * ‖A‖)) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg ht (by positivity))
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    ((add_le_add hdiag_bd hoff_bd).trans_eq (by ring))

end NonnegDiagHDHW

end Papers.arxiv_2402_10232
