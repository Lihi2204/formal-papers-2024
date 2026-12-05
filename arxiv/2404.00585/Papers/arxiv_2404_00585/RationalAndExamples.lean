module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov, "Openness of the frame set
   on the hyperbolas", arXiv:2404.00585v1, https://arxiv.org/abs/2404.00585v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00585.HyperbolaOpenness
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Group.Integral

/-!
# Rational Windows (`Corollary 1.3`) and Compact-Support Non-Openness (`Section 1`)

Formalization of Corollary 1.3 (`main.tex:224-226`) and Section 1, Example 1 (`main.tex:231-233`,
failure of openness for `χ_{[a, b]}` in `{α β < 1}`) of Aleksei Kulikov, *Openness of the frame
set on the hyperbolas* (`arXiv:2404.00585v1`). Section 1, Example 2 and Theorem 1.4 are formalized
in `Papers.arxiv_2404_00585.TwoPoleReduction` and
`Papers.arxiv_2404_00585.TwoPoleCharacterization`.

## Main declarations

- `Papers.arxiv_2404_00585.corollary_rational`: Corollary 1.3 (`main.tex:224-226`), proving
  that for any complex polynomials `P, Q` with `deg(P) < deg(Q)` and no real roots of `Q`,
  `{α > 0 | (α, c / α) ∈ ℱ_{P/Q}}` is open for every `c > 0`.
- `Papers.arxiv_2404_00585.corollary_rational_real`: real-polynomial specialization of
  Corollary 1.3.
- `Papers.arxiv_2404_00585.compactSupport_memWienerAlgebra`: bounded measurable functions
  supported on `[a, b]` lie in `W` (`main.tex:233`).
- `Papers.arxiv_2404_00585.not_mem_gaborFrameSet_of_gt_width`: if `g` is supported on `[a, b]`
  and `α > b - a`, then `(α, β) ∉ ℱ_g` (`main.tex:233`).
- `Papers.arxiv_2404_00585.indicator_Icc_mem_gaborFrameSet`: for `a < b` and `0 < β ≤ (b - a)⁻¹`,
  `((b - a), β) ∈ ℱ_{χ_{[a, b]}}` (`main.tex:233`).
- `Papers.arxiv_2404_00585.not_isOpen_gaborFrameSet_indicator_Icc_subcritical`:
  `ℱ_{χ_{[a, b]}} ∩ {(α, β) | α β < 1}` is not open (`main.tex:231-233`).

## Source correspondence

From `main.tex`:
- Corollary 1.3 (`main.tex:224-226`): `corollary_rational`, `corollary_rational_real`.
- Section 1, Example 1 (`main.tex:233`): `compactSupport_memWienerAlgebra`,
  `not_mem_gaborFrameSet_of_gt_width`, `indicator_Icc_mem_gaborFrameSet`,
  `not_isOpen_gaborFrameSet_indicator_Icc_subcritical`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology Polynomial
open scoped ENNReal FourierTransform InnerProductSpace

namespace Papers.arxiv_2404_00585

/-! ### Helper: `O((1 + x²)⁻¹)` Functions Belong to `W` -/

private lemma memWienerAlgebra_of_inv_one_add_sq {f : ℝ → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x : ℝ, ‖f x‖ ≤ C / (1 + x ^ 2)) :
    MemWienerAlgebra f := by
  let w : ℤ → ℝ := fun n ↦
    if n = 0 ∨ n = -1 then C
    else if 0 < n then C / (n : ℝ) ^ 2
    else C / ((n + 1 : ℤ) : ℝ) ^ 2
  have hw0 : ∀ n : ℤ, 0 ≤ w n := fun n ↦ by
    dsimp only [w]
    split_ifs <;> positivity
  have hbase : Summable (fun m : ℕ ↦ C / (m : ℝ) ^ 2) := by
    have h1 := (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left C
    refine h1.congr fun m ↦ ?_
    ring
  have hw_pos_sum : Summable (fun k : ℕ ↦ w (k : ℤ)) := by
    rw [← summable_nat_add_iff 2]
    have hshift := (summable_nat_add_iff 2).mpr hbase
    refine hshift.congr fun m ↦ ?_
    simp only [w, Nat.cast_add, Nat.cast_ofNat]
    split_ifs with h1 h2
    · exfalso; omega
    · push_cast; rfl
    · exfalso; omega
  have hw_neg_sum : Summable (fun k : ℕ ↦ w (-(k : ℤ))) := by
    rw [← summable_nat_add_iff 2]
    have hshift := (summable_nat_add_iff 1).mpr hbase
    refine hshift.congr fun m ↦ ?_
    simp only [w, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    split_ifs with h1 h2
    · exfalso; omega
    · exfalso; omega
    · push_cast; ring_nf
  have hwsum : Summable w := summable_int_iff_summable_nat_and_neg.mpr ⟨hw_pos_sum, hw_neg_sum⟩
  refine (memWienerAlgebra_of_dom hf hw0 hwsum fun n x hx ↦ ?_).1
  refine (hbound x).trans ?_
  dsimp only [w]
  split_ifs with h1 h2
  · exact div_le_self hC (by nlinarith [sq_nonneg x])
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ n)
    have hsq : (n : ℝ) ^ 2 ≤ 1 + x ^ 2 := by nlinarith [hx.1]
    exact div_le_div_of_nonneg_left hC (by positivity) hsq
  · have hn2 : (n : ℤ) ≤ -2 := by omega
    have hn1 : ((n + 1 : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : n + 1 ≤ -1)
    have hx_le : x ≤ ((n + 1 : ℤ) : ℝ) := by push_cast; linarith [hx.2]
    have hsq : ((n + 1 : ℤ) : ℝ) ^ 2 ≤ 1 + x ^ 2 := by nlinarith
    have hsq_pos : 0 < ((n + 1 : ℤ) : ℝ) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left hC hsq_pos hsq

/-! ### Rational Functions (`Corollary 1.3`, `main.tex:224-226`) -/

private lemma poly_norm_le_one_add_abs_pow (R : Polynomial ℂ) (x : ℝ) :
    ‖R.eval (x : ℂ)‖ ≤ (∑ i ∈ Finset.range (R.natDegree + 1), ‖R.coeff i‖) *
      (1 + |x|) ^ R.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  calc ‖∑ i ∈ Finset.range (R.natDegree + 1), R.coeff i * (x : ℂ) ^ i‖
      ≤ ∑ i ∈ Finset.range (R.natDegree + 1), ‖R.coeff i * (x : ℂ) ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (R.natDegree + 1), ‖R.coeff i‖ * (1 + |x|) ^ R.natDegree := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        have hi_le : i ≤ R.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 : |x| ^ i ≤ (1 + |x|) ^ i :=
          pow_le_pow_left₀ (abs_nonneg x) (by linarith [abs_nonneg x]) i
        have h2 : (1 + |x|) ^ i ≤ (1 + |x|) ^ R.natDegree :=
          pow_le_pow_right₀ (by linarith [abs_nonneg x]) hi_le
        exact mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg _)
    _ = (∑ i ∈ Finset.range (R.natDegree + 1), ‖R.coeff i‖) * (1 + |x|) ^ R.natDegree := by
        rw [Finset.sum_mul]

private lemma poly_lower_bound_large_abs {Q : Polynomial ℂ} (hQ0 : Q ≠ 0) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ x : ℝ, R₀ ≤ |x| →
      (‖Q.leadingCoeff‖ / 2) * |x| ^ Q.natDegree ≤ ‖Q.eval (x : ℂ)‖ := by
  let n : ℕ := Q.natDegree
  let L : ℝ := ‖Q.leadingCoeff‖
  have hL : 0 < L := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ0)
  let S : ℝ := ∑ i ∈ Finset.range n, ‖Q.coeff i‖
  let R₀ : ℝ := max 2 (2 * S / L + 1)
  refine ⟨R₀, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ |x| := by linarith [le_max_left (2 : ℝ) (2 * S / L + 1)]
  have hsplit : Q.eval (x : ℂ) =
      Q.leadingCoeff * (x : ℂ) ^ n + ∑ i ∈ Finset.range n, Q.coeff i * (x : ℂ) ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    rfl
  have hrest : ‖∑ i ∈ Finset.range n, Q.coeff i * (x : ℂ) ^ i‖ ≤ S * |x| ^ (n - 1) := by
    calc ‖∑ i ∈ Finset.range n, Q.coeff i * (x : ℂ) ^ i‖
        ≤ ∑ i ∈ Finset.range n, ‖Q.coeff i * (x : ℂ) ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range n, ‖Q.coeff i‖ * |x| ^ (n - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          have hi_le : i ≤ n - 1 := by
            have := Finset.mem_range.mp hi; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hi_le) (norm_nonneg _)
      _ = S * |x| ^ (n - 1) := by rw [Finset.sum_mul]
  have hlead : ‖Q.leadingCoeff * (x : ℂ) ^ n‖ = L * |x| ^ n := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hS_le : S * |x| ^ (n - 1) ≤ (L / 2) * |x| ^ n := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · have hS0 : S = 0 := by simp [S, hn0]
      rw [hS0, zero_mul]
      positivity
    · have hpow : |x| ^ n = |x| ^ (n - 1) * |x| := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      have hx_ge : 2 * S / L ≤ |x| := by linarith [le_max_right (2 : ℝ) (2 * S / L + 1)]
      have hSL : S ≤ (L / 2) * |x| := by
        rw [div_le_iff₀ hL] at hx_ge; linarith
      rw [hpow]
      calc S * |x| ^ (n - 1) ≤ ((L / 2) * |x|) * |x| ^ (n - 1) :=
            mul_le_mul_of_nonneg_right hSL (pow_nonneg (abs_nonneg x) _)
        _ = (L / 2) * (|x| ^ (n - 1) * |x|) := by ring
  have htri : ‖Q.leadingCoeff * (x : ℂ) ^ n‖ -
      ‖∑ i ∈ Finset.range n, Q.coeff i * (x : ℂ) ^ i‖ ≤ ‖Q.eval (x : ℂ)‖ := by
    rw [hsplit]
    simpa [sub_eq_add_neg] using norm_sub_norm_le (Q.leadingCoeff * (x : ℂ) ^ n)
      (-∑ i ∈ Finset.range n, Q.coeff i * (x : ℂ) ^ i)
  linarith

/-- Corollary 1.3 (`main.tex:224-226`): for any complex polynomials `P` and `Q` with
`deg(P) < deg(Q)` and `Q(x) ≠ 0` for all `x ∈ ℝ`, and any `c > 0`, the set
`{α > 0 | (α, c / α) ∈ ℱ_{P/Q}}` is open. -/
theorem corollary_rational {P Q : Polynomial ℂ} (hdeg : P.degree < Q.degree)
    (hQ : ∀ x : ℝ, Q.eval (x : ℂ) ≠ 0) {c : ℝ} (hc : 0 < c) :
    IsOpen {α : ℝ | 0 < α ∧ (α, c / α) ∈
      Gabor.gaborFrameSet (fun x : ℝ ↦ P.eval (x : ℂ) / Q.eval (x : ℂ))} := by
  have hQ0 : Q ≠ 0 := by
    intro h0; rw [h0, Polynomial.degree_zero] at hdeg; exact not_lt_bot hdeg
  let n : ℕ := Q.natDegree
  let an : ℂ := Q.leadingCoeff
  have han : an ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
  let b : ℂ := P.coeff (n - 1)
  let r : ℂ := b / an
  let A : ℝ → ℂ := fun x ↦
    if x ≤ -2 then -r
    else if x ≤ -1 then r * ((x + 1 : ℝ) : ℂ)
    else if x ≤ 1 then 0
    else if x ≤ 2 then r * ((x - 1 : ℝ) : ℂ)
    else r
  have hcontA : Continuous A := by
    refine Continuous.if_le continuous_const
      (Continuous.if_le (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))
        (Continuous.if_le continuous_const
          (Continuous.if_le (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))
            continuous_const continuous_id continuous_const fun x hx ↦ by
              rw [hx]; norm_num)
          continuous_id continuous_const fun x hx ↦ by
            rw [hx]; norm_num)
        continuous_id continuous_const fun x hx ↦ by
          rw [hx]; norm_num)
      continuous_id continuous_const fun x hx ↦ by
        rw [hx]; norm_num
  have hA : IsClassC A := by
    rw [isClassC_def]
    refine ⟨hcontA, 1, 2, zero_lt_one, one_lt_two, -r, r, ?_, ?_, ?_⟩
    · intro x hx
      rw [abs_lt] at hx
      dsimp only [A]
      split_ifs <;> first | rfl | linarith
    · intro x hx
      dsimp only [A]
      split_ifs <;> first | rfl | linarith
    · intro x hx
      dsimp only [A]
      split_ifs <;> first | rfl | linarith
  let h : ℝ → ℂ := fun x ↦ P.eval (x : ℂ) / Q.eval (x : ℂ) - A x * ((|x| ^ (-1 : ℝ) : ℝ) : ℂ)
  have hcont_rat : Continuous (fun x : ℝ ↦ P.eval (x : ℂ) / Q.eval (x : ℂ)) :=
    (P.continuous.comp Complex.continuous_ofReal).div
      (Q.continuous.comp Complex.continuous_ofReal) hQ
  have hcont_sing : Continuous (fun x : ℝ ↦ A x * ((|x| ^ (-1 : ℝ) : ℝ) : ℂ)) := by
    have hzero_on : ContinuousOn (fun _ : ℝ ↦ (0 : ℂ)) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
      continuousOn_const
    have h1 : ContinuousOn (fun x : ℝ ↦ A x * ((|x| ^ (-1 : ℝ) : ℝ) : ℂ))
        (Icc (-1 / 2 : ℝ) (1 / 2)) := by
      refine hzero_on.congr fun x hx ↦ ?_
      have hA0 : A x = 0 := by
        dsimp only [A]; split_ifs <;> first | rfl | linarith [hx.1, hx.2]
      rw [hA0, zero_mul]
    have h2 : ContinuousOn (fun x : ℝ ↦ A x * ((|x| ^ (-1 : ℝ) : ℝ) : ℂ))
        {x : ℝ | 1 / 2 ≤ |x|} := by
      refine hcontA.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
      refine ContinuousOn.rpow_const continuous_abs.continuousOn fun x hx ↦ Or.inl ?_
      linarith [show (1 / 2 : ℝ) ≤ |x| from hx]
    have hcover : Icc (-1 / 2 : ℝ) (1 / 2) ∪ {x : ℝ | 1 / 2 ≤ |x|} = univ := by
      ext x; simp only [mem_union, mem_Icc, mem_ofPred_eq, mem_univ, iff_true]
      by_cases hle1 : x ≤ 1 / 2
      · by_cases hle2 : -1 / 2 ≤ x
        · exact Or.inl ⟨hle2, hle1⟩
        · exact Or.inr (by linarith [abs_of_neg (by linarith : x < 0)])
      · exact Or.inr (by linarith [abs_of_pos (by linarith : 0 < x)])
    have hglued :=
      h1.union_of_isClosed h2 isClosed_Icc (isClosed_le continuous_const continuous_abs)
    rwa [hcover, continuousOn_univ] at hglued
  have hcont_h : Continuous h := hcont_rat.sub hcont_sing
  let Rnum : Polynomial ℂ := C an * X * P - C b * Q
  have hRnum_deg : Rnum.natDegree ≤ n - 1 := by
    have hP_deg : P.natDegree ≤ n - 1 := by
      rcases eq_or_ne P 0 with rfl | hP0
      · simp
      · have hdeg' : P.degree < (Q.natDegree : WithBot ℕ) := by
          rwa [← Polynomial.degree_eq_natDegree hQ0]
        have hlt := (Polynomial.natDegree_lt_iff_degree_lt hP0).mpr hdeg'
        dsimp only [n]
        omega
    have h1 : (C an * X * P).natDegree ≤ n := by
      rcases eq_or_ne P 0 with rfl | hP0
      · simp
      · have hdeg' : P.degree < (Q.natDegree : WithBot ℕ) := by
          rwa [← Polynomial.degree_eq_natDegree hQ0]
        have hlt := (Polynomial.natDegree_lt_iff_degree_lt hP0).mpr hdeg'
        calc (C an * X * P).natDegree
            ≤ (C an * X).natDegree + P.natDegree := Polynomial.natDegree_mul_le
          _ ≤ 1 + P.natDegree := by
              have hcx : (C an * X).natDegree ≤ 1 :=
                (Polynomial.natDegree_mul_le).trans (by simp)
              omega
          _ ≤ n := by dsimp only [n]; omega
    have h2 : (C b * Q).natDegree ≤ n :=
      (Polynomial.natDegree_mul_le).trans (by simp [n])
    have hle : Rnum.natDegree ≤ n :=
      (Polynomial.natDegree_sub_le_of_le h1 h2).trans_eq (max_self n)
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · simpa [hn0] using hle
    · rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso
        have hcoeff : Rnum.coeff n = 0 := by
          simp only [Rnum, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          have hn_eq : n = (n - 1) + 1 := by dsimp only [n] at hn_pos ⊢; omega
          conv_lhs => rw [hn_eq]
          rw [mul_assoc (C an) X P, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
          rw [← hn_eq]
          dsimp only [b, an, n]
          rw [Polynomial.leadingCoeff]
          ring
        have hne := Polynomial.leadingCoeff_ne_zero.mpr (by
          intro h0
          have hdeg0 : Rnum.natDegree = 0 :=
            (congrArg Polynomial.natDegree h0).trans Polynomial.natDegree_zero
          have hn0 : (0 : ℕ) = n := hdeg0.symm.trans heq
          dsimp only [n] at hn0; omega)
        have hlc : Rnum.leadingCoeff = 0 :=
          (congrArg (fun k ↦ Rnum.coeff k) heq).trans hcoeff
        exact hne hlc
      · dsimp only [n] at hlt ⊢; omega
  obtain ⟨R₀, hR₀2, hQ_lo⟩ := poly_lower_bound_large_abs hQ0
  let C_num : ℝ := ∑ i ∈ Finset.range (Rnum.natDegree + 1), ‖Rnum.coeff i‖
  let L : ℝ := ‖an‖
  have hL : 0 < L := norm_pos_iff.mpr han
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -R₀) (b := R₀)).exists_bound_of_continuousOn
    hcont_h.continuousOn
  let C_big : ℝ := 2 * (C_num * (2 ^ (n - 1)) / (L * (L / 2)))
  let C_tot : ℝ := max (max (M₀ * (1 + R₀ ^ 2)) 0) C_big
  have hC_tot0 : 0 ≤ C_tot := (le_max_right _ _).trans (le_max_left _ _)
  have hh_bound : ∀ x : ℝ, ‖h x‖ ≤ C_tot / (1 + x ^ 2) := fun x ↦ by
    by_cases hx : |x| ≤ R₀
    · have hx_mem : x ∈ Icc (-R₀) R₀ := abs_le.mp hx
      have h1 : ‖h x‖ ≤ M₀ := hM₀ x hx_mem
      have h2 : 1 + x ^ 2 ≤ 1 + R₀ ^ 2 := by
        nlinarith [sq_abs x, sq_abs R₀, abs_nonneg x, abs_nonneg R₀]
      calc ‖h x‖ ≤ M₀ := h1
        _ = (M₀ * (1 + R₀ ^ 2)) / (1 + R₀ ^ 2) := by
            field_simp [show (1 + R₀ ^ 2 : ℝ) ≠ 0 by positivity]
        _ ≤ C_tot / (1 + R₀ ^ 2) :=
            div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)
        _ ≤ C_tot / (1 + x ^ 2) :=
            div_le_div_of_nonneg_left hC_tot0 (by positivity) h2
    · push Not at hx
      have hx2 : 2 < |x| := lt_of_le_of_lt hR₀2 hx
      have hx_ne : x ≠ 0 := by intro h0; rw [h0, abs_zero] at hx2; linarith
      have hAx_eq : A x * ((|x| ^ (-1 : ℝ) : ℝ) : ℂ) = r / (x : ℂ) := by
        rw [Real.rpow_neg_one]
        rcases lt_trichotomy x 0 with hneg | rfl | hpos
        · have hx_le : x ≤ -2 := by linarith [abs_of_neg hneg]
          have hA_val : A x = -r := by dsimp only [A]; simp [hx_le]
          rw [hA_val, abs_of_neg hneg, Complex.ofReal_inv, Complex.ofReal_neg]
          field_simp [Complex.ofReal_ne_zero.mpr hx_ne]
        · exact absurd rfl hx_ne
        · have hx_gt : 2 < x := by linarith [abs_of_pos hpos]
          have hA_val : A x = r := by dsimp only [A]; split_ifs <;> first | rfl | linarith
          rw [hA_val, abs_of_pos hpos, Complex.ofReal_inv]
          ring
      have hh_eq : h x = Rnum.eval (x : ℂ) / (an * (x : ℂ) * Q.eval (x : ℂ)) := by
        dsimp only [h]
        rw [hAx_eq]
        have hQx : Q.eval (x : ℂ) ≠ 0 := hQ x
        have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_ne
        simp only [Rnum, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, r]
        field_simp [han, hxc, hQx]
      rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
      · have hP0 : P = 0 := by
          by_contra hP0
          have hdeg' : P.degree < (Q.natDegree : WithBot ℕ) := by
            rwa [← Polynomial.degree_eq_natDegree hQ0]
          have hlt0 := (Polynomial.natDegree_lt_iff_degree_lt hP0).mpr hdeg'
          dsimp only [n] at hn0
          omega
        have hR0 : Rnum = 0 := by simp [Rnum, hP0, b, hn0]
        rw [hh_eq, hR0, Polynomial.eval_zero, zero_div, norm_zero]
        positivity
      · rw [hh_eq, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hnum_le : ‖Rnum.eval (x : ℂ)‖ ≤ C_num * (2 ^ (n - 1)) * |x| ^ (n - 1) := by
          have h1 := poly_norm_le_one_add_abs_pow Rnum x
          have hbase : 1 + |x| ≤ 2 * |x| := by linarith
          have hpow1 : (1 + |x|) ^ Rnum.natDegree ≤ (2 * |x|) ^ Rnum.natDegree :=
            pow_le_pow_left₀ (by positivity) hbase _
          have hpow2 : (2 * |x|) ^ Rnum.natDegree ≤ (2 * |x|) ^ (n - 1) :=
            pow_le_pow_right₀ (by linarith) hRnum_deg
          calc ‖Rnum.eval (x : ℂ)‖
              ≤ C_num * (1 + |x|) ^ Rnum.natDegree := h1
            _ ≤ C_num * (2 * |x|) ^ (n - 1) :=
                mul_le_mul_of_nonneg_left (hpow1.trans hpow2)
                  (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            _ = C_num * (2 ^ (n - 1)) * |x| ^ (n - 1) := by rw [mul_pow]; ring
        have hden_ge : (L * (L / 2)) * |x| ^ (n + 1) ≤ L * |x| * ‖Q.eval (x : ℂ)‖ := by
          have hQ1 := hQ_lo x hx.le
          calc (L * (L / 2)) * |x| ^ (n + 1)
              = L * |x| * ((L / 2) * |x| ^ n) := by rw [pow_succ]; ring
            _ ≤ L * |x| * ‖Q.eval (x : ℂ)‖ :=
                mul_le_mul_of_nonneg_left hQ1 (by positivity)
        have hx_pow_pos : 0 < (L * (L / 2)) * |x| ^ (n + 1) := by positivity
        calc ‖Rnum.eval (x : ℂ)‖ / (L * |x| * ‖Q.eval (x : ℂ)‖)
            ≤ (C_num * (2 ^ (n - 1)) * |x| ^ (n - 1)) / ((L * (L / 2)) * |x| ^ (n + 1)) :=
              div_le_div₀ (by positivity) hnum_le hx_pow_pos hden_ge
          _ = (C_num * (2 ^ (n - 1)) / (L * (L / 2))) / |x| ^ 2 := by
              have hpow_eq : |x| ^ (n + 1) = |x| ^ (n - 1) * |x| ^ 2 := by
                rw [← pow_add]; congr 1; dsimp only [n] at hn_pos ⊢; omega
              rw [hpow_eq]
              have hne1 : |x| ^ (n - 1) ≠ 0 := pow_ne_zero _ (abs_ne_zero.mpr hx_ne)
              have hne2 : |x| ^ 2 ≠ 0 := pow_ne_zero _ (abs_ne_zero.mpr hx_ne)
              field_simp [hL.ne', hne1, hne2]
          _ ≤ C_big / (1 + x ^ 2) := by
              have hsq : 1 + x ^ 2 ≤ 2 * |x| ^ 2 := by
                rw [sq_abs]; nlinarith [sq_abs x]
              dsimp only [C_big]
              calc (C_num * (2 ^ (n - 1)) / (L * (L / 2))) / |x| ^ 2
                  = (2 * (C_num * (2 ^ (n - 1)) / (L * (L / 2)))) / (2 * |x| ^ 2) := by
                      field_simp [pow_ne_zero 2 (abs_ne_zero.mpr hx_ne)]
                _ ≤ (2 * (C_num * (2 ^ (n - 1)) / (L * (L / 2)))) / (1 + x ^ 2) :=
                      div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
          _ ≤ C_tot / (1 + x ^ 2) :=
              div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  have hh : MemContinuousWienerAlgebra h :=
    memContinuousWienerAlgebra_iff.mpr
      ⟨memWienerAlgebra_of_inv_one_add_sq hcont_h.measurable hC_tot0 hh_bound, hcont_h⟩
  have hdecomp : (fun x : ℝ ↦ P.eval (x : ℂ) / Q.eval (x : ℂ)) =
      fun x : ℝ ↦ A x * ((|x| ^ (-1 : ℝ) : ℝ) : ℂ) + h x := by
    funext x; dsimp only [h]; ring
  rw [hdecomp]
  exact theorem_main hA (-1) hh hc

private lemma eval_map_ofReal (R : Polynomial ℝ) (x : ℝ) :
    (R.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((R.eval x : ℝ) : ℂ) := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Polynomial.coeff_map]

/-- Real-polynomial specialization of Corollary 1.3 (`main.tex:224-226`). -/
theorem corollary_rational_real {P Q : Polynomial ℝ} (hdeg : P.degree < Q.degree)
    (hQ : ∀ x : ℝ, Q.eval x ≠ 0) {c : ℝ} (hc : 0 < c) :
    IsOpen {α : ℝ | 0 < α ∧ (α, c / α) ∈
      Gabor.gaborFrameSet (fun x : ℝ ↦ ((P.eval x / Q.eval x : ℝ) : ℂ))} := by
  let Pc : Polynomial ℂ := P.map (algebraMap ℝ ℂ)
  let Qc : Polynomial ℂ := Q.map (algebraMap ℝ ℂ)
  have hdegc : Pc.degree < Qc.degree := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    exact hdeg
  have hQc : ∀ x : ℝ, Qc.eval (x : ℂ) ≠ 0 := fun x ↦ by
    dsimp only [Qc]
    rw [eval_map_ofReal, Complex.ofReal_ne_zero]
    exact hQ x
  have hfn : (fun x : ℝ ↦ ((P.eval x / Q.eval x : ℝ) : ℂ)) =
      fun x : ℝ ↦ Pc.eval (x : ℂ) / Qc.eval (x : ℂ) := by
    funext x
    dsimp only [Pc, Qc]
    rw [eval_map_ofReal, eval_map_ofReal, Complex.ofReal_div]
  rw [hfn]
  exact corollary_rational hdegc hQc hc

/-! ### Section 1, Example 1: Compactly Supported Windows & `χ_{[a, b]}` (`main.tex:233`) -/

/-- Section 1, Example 1 (`main.tex:233`): any bounded measurable function supported on a compact
interval `[a, b]` belongs to the Wiener algebra `W`. -/
theorem compactSupport_memWienerAlgebra {g : ℝ → ℂ} (hg : Measurable g) {a b M : ℝ}
    (hbound : ∀ x : ℝ, ‖g x‖ ≤ M) (hsupp : ∀ x : ℝ, x ∉ Icc a b → g x = 0) :
    MemWienerAlgebra g := by
  let S : Finset ℤ := Finset.Icc ⌊a⌋ ⌊b⌋
  let w : ℤ → ℝ := fun n ↦ if n ∈ S then max M 0 else 0
  have hw0 : ∀ n : ℤ, 0 ≤ w n := fun n ↦ by
    dsimp only [w]; split_ifs <;> positivity
  have hwsum : Summable w := by
    refine summable_of_ne_finset_zero (s := S) fun n hn ↦ ?_
    simp [w, hn]
  refine (memWienerAlgebra_of_dom hg hw0 hwsum fun n x hx ↦ ?_).1
  by_cases hn : n ∈ S
  · simp only [w, hn, ↓reduceIte]
    exact (hbound x).trans (le_max_left _ _)
  · simp only [w, hn, ↓reduceIte]
    have hx_out : x ∉ Icc a b := by
      intro hx_in
      apply hn
      rw [Finset.mem_Icc]
      refine ⟨?_, Int.le_floor.mpr (le_trans hx.1.le hx_in.2)⟩
      have hlt_cast : (⌊a⌋ : ℝ) < ((n + 1 : ℤ) : ℝ) := by
        push_cast
        linarith [Int.floor_le a, hx_in.1, hx.2]
      exact Int.lt_add_one_iff.mp (Int.cast_lt.mp hlt_cast)
    rw [hsupp x hx_out, norm_zero]

private lemma lp2_norm_sq_eq_integral' (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖f‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  have h := congrArg (RCLike.re (K := ℂ)) (L2.inner_def (f := f) (g := f))
  rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner f f)] at h
  simpa only [inner_self_eq_norm_sq] using h

/-- Section 1, Example 1 (`main.tex:233`): if `g` is supported on `[a, b]` and `α > b - a`, then
`(α, β) ∉ ℱ_g` for every `β ∈ ℝ` because the translates `g(x - α n)` do not cover `ℝ`. -/
theorem not_mem_gaborFrameSet_of_gt_width {g : ℝ → ℂ} {a b : ℝ}
    (hsupp : ∀ x : ℝ, x ∉ Icc a b → g x = 0) {α β : ℝ} (hα : b - a < α) :
    (α, β) ∉ Gabor.gaborFrameSet g := by
  intro hmem
  obtain ⟨_, _, hgf⟩ := Gabor.mem_gaborFrameSet_iff.mp hmem
  obtain ⟨hg_lp, hframe_lp⟩ := Gabor.isGaborFrame_iff.mp hgf
  obtain ⟨A, B, hframe⟩ := Gabor.isGaborFrameLp_iff.mp hframe_lp
  obtain ⟨hA0, _, hframe_prop⟩ := InnerProductSpace.isHilbertFrame_iff.mp hframe
  have hIoo_pos : 0 < a + α - b := by linarith
  have hf_lp : MemLp (Set.indicator (Ioo b (a + α)) (fun _ : ℝ ↦ (1 : ℂ))) 2 volume :=
    memLp_indicator_const (μ := volume) 2 measurableSet_Ioo.nullMeasurableSet (1 : ℂ)
      (by simp [Real.volume_Ioo])
  let f : Lp ℂ 2 (volume : Measure ℝ) :=
    hf_lp.toLp (Set.indicator (Ioo b (a + α)) (fun _ : ℝ ↦ (1 : ℂ)))
  have hfnorm : 0 < ‖f‖ ^ 2 := by
    have h1 : ‖f‖ ^ 2 = (a + α - b) := by
      rw [lp2_norm_sq_eq_integral' f]
      have hae : (fun x : ℝ ↦ ‖f x‖ ^ 2) =ᵐ[volume]
          Set.indicator (Ioo b (a + α)) (fun _ : ℝ ↦ (1 : ℝ)) := by
        filter_upwards [hf_lp.coeFn_toLp] with x hx
        rw [hx]
        by_cases hxm : x ∈ Ioo b (a + α) <;> simp [hxm]
      rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo, setIntegral_const,
        smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hIoo_pos.le]
    linarith
  have hinner_zero : ∀ nm : ℤ × ℤ,
      ⟪Gabor.gaborSystemLp (hg_lp.toLp g) α β nm, f⟫_ℂ = 0 := fun ⟨n, m⟩ ↦ by
    rw [Gabor.gaborSystemLp_apply, L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Gabor.coeFn_timeFreqShiftLp_toLp (α * (n : ℝ)) (β * (m : ℝ)) hg_lp,
      hf_lp.coeFn_toLp] with x h1 h3
    rw [h1, h3]
    simp only [Gabor.timeFreqShiftFun_apply, RCLike.inner_apply]
    by_cases hx : x ∈ Ioo b (a + α)
    · have hα0 : 0 < α := by linarith
      have hnot : x - α * (n : ℝ) ∉ Icc a b := by
        rw [mem_Icc, not_and_or]
        rcases le_or_gt n 0 with hn | hn
        · right
          have hn0 : (n : ℝ) ≤ 0 := Int.cast_nonpos.mpr hn
          nlinarith [hx.1]
        · left
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ n)
          nlinarith [hx.2]
      rw [hsupp _ hnot]
      simp
    · rw [Set.indicator_of_notMem hx]
      simp
  have hlo := (hframe_prop f).2.1
  simp_rw [hinner_zero] at hlo
  simp at hlo
  nlinarith

private lemma isGaborFrame_translateFun {g : ℝ → ℂ} {α β : ℝ} (hg : Gabor.IsGaborFrame g α β)
    (a : ℝ) : Gabor.IsGaborFrame (fun x : ℝ ↦ g (x - a)) α β := by
  obtain ⟨hglp, hframe_lp⟩ := Gabor.isGaborFrame_iff.mp hg
  obtain ⟨A, B, hframe⟩ := Gabor.isGaborFrameLp_iff.mp hframe_lp
  let T := Gabor.translateLp a
  have hae_tr : (⇑(T (hglp.toLp g)) : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ g (x - a) := by
    filter_upwards [Gabor.coeFn_translateLp_toLp a hglp] with x hx
    simpa [Gabor.translateFun_apply] using hx
  have hT_lp : MemLp (fun x : ℝ ↦ g (x - a)) 2 volume :=
    (Lp.memLp (T (hglp.toLp g))).ae_eq hae_tr
  have hTeq : hT_lp.toLp (fun x : ℝ ↦ g (x - a)) = T (hglp.toLp g) :=
    Lp.ext (hT_lp.coeFn_toLp.trans hae_tr.symm)
  obtain ⟨hA0, hAB, hframe_prop⟩ := InnerProductSpace.isHilbertFrame_iff.mp hframe
  refine Gabor.isGaborFrame_iff.mpr ⟨hT_lp, Gabor.isGaborFrameLp_iff.mpr
    ⟨A, B, InnerProductSpace.isHilbertFrame_iff.mpr ⟨hA0, hAB, fun f ↦ ?_⟩⟩⟩
  have hmap : ∀ nm : ℤ × ℤ,
      Gabor.gaborSystemLp (hT_lp.toLp (fun x : ℝ ↦ g (x - a))) α β nm =
        Complex.exp (2 * Real.pi * Complex.I * a * (β * (nm.2 : ℝ))) •
          T (Gabor.gaborSystemLp (hglp.toLp g) α β nm) := by
    intro nm
    rw [hTeq, Gabor.gaborSystemLp_apply, Gabor.gaborSystemLp_apply]
    dsimp only [T]
    rw [Gabor.timeFreqShiftLp_apply, Gabor.timeFreqShiftLp_apply,
      ← Gabor.translateLp_add, add_comm (α * (nm.1 : ℝ)) a,
      Gabor.translateLp_add, Gabor.translateLp_modulateLp_comm, Gabor.timeFreqShiftLp_apply,
      smul_smul, ← Complex.exp_add]
    have hexp0 : 2 * Real.pi * Complex.I * (a : ℂ) * ((β : ℂ) * ((nm.2 : ℝ) : ℂ)) +
        -2 * Real.pi * Complex.I * (a : ℂ) * ((β * (nm.2 : ℝ) : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [hexp0, Complex.exp_zero, one_smul]
  have hinner : ∀ nm : ℤ × ℤ,
      ‖⟪Gabor.gaborSystemLp (hT_lp.toLp (fun x : ℝ ↦ g (x - a))) α β nm, f⟫_ℂ‖ ^ 2 =
        ‖⟪Gabor.gaborSystemLp (hglp.toLp g) α β nm, T.symm f⟫_ℂ‖ ^ 2 := by
    intro nm
    rw [hmap nm, inner_smul_left, norm_mul, RCLike.norm_conj]
    have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * a * (β * (nm.2 : ℝ)))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [hexp, one_mul]
    congr 2
    calc ⟪T (Gabor.gaborSystemLp (hglp.toLp g) α β nm), f⟫_ℂ
        = ⟪T (Gabor.gaborSystemLp (hglp.toLp g) α β nm), T (T.symm f)⟫_ℂ := by
          rw [T.apply_symm_apply]
      _ = ⟪Gabor.gaborSystemLp (hglp.toLp g) α β nm, T.symm f⟫_ℂ := T.inner_map_map _ _
  simp_rw [hinner]
  have h1 := hframe_prop (T.symm f)
  rwa [T.symm.norm_map] at h1

private lemma isGaborFrame_indicator_Ico_zero_of_le_one {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Gabor.IsGaborFrame (Set.indicator (Ico (0 : ℝ) r) (fun _ : ℝ ↦ (1 : ℂ))) r 1 := by
  obtain ⟨h1_lp, hframe1_lp⟩ :=
    Gabor.isGaborFrame_iff.mp Gabor.isGaborFrame_indicator_Ico_one_one
  obtain ⟨A, B, hframe1⟩ := Gabor.isGaborFrameLp_iff.mp hframe1_lp
  obtain ⟨hA0, hAB, hframe1_prop⟩ := InnerProductSpace.isHilbertFrame_iff.mp hframe1
  have hr_lp : MemLp (Set.indicator (Ico (0 : ℝ) r) (fun _ : ℝ ↦ (1 : ℂ))) 2 volume :=
    memLp_indicator_const (μ := volume) 2 measurableSet_Ico.nullMeasurableSet (1 : ℂ)
      (by simp [Real.volume_Ico])
  refine Gabor.isGaborFrame_iff.mpr ⟨hr_lp, Gabor.isGaborFrameLp_iff.mpr
    ⟨A, B, InnerProductSpace.isHilbertFrame_iff.mpr ⟨hA0, hAB, fun f ↦ ?_⟩⟩⟩
  let fn_fun : ℤ → ℝ → ℂ := fun n x ↦
    Set.indicator (Ico (0 : ℝ) r) (fun _ : ℝ ↦ (1 : ℂ)) x * f (r * (n : ℝ) + x)
  have hfn_lp : ∀ n : ℤ, MemLp (fn_fun n) 2 volume := fun n ↦ by
    have hshift : MemLp (fun x : ℝ ↦ f (r * (n : ℝ) + x)) 2 volume := by
      have h1 := Lp.memLp (Gabor.translateLp (-(r * (n : ℝ))) f)
      refine h1.ae_eq ?_
      filter_upwards [Gabor.coeFn_translateLp (-(r * (n : ℝ))) f] with x hx
      rw [Gabor.translateFun_apply, sub_neg_eq_add, add_comm] at hx
      exact hx
    have hind : MemLp (Set.indicator (Ico (0 : ℝ) r) (fun x : ℝ ↦ f (r * (n : ℝ) + x))) 2 volume :=
      hshift.indicator measurableSet_Ico.nullMeasurableSet
    refine hind.ae_eq (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hxm : x ∈ Ico (0 : ℝ) r <;> simp [fn_fun, hxm]
  let fn : ℤ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦ (hfn_lp n).toLp (fn_fun n)
  have hfn_norm_sq : ∀ n : ℤ,
      ‖fn n‖ ^ 2 = ∫ x in Ico (r * (n : ℝ)) (r * ((n : ℝ) + 1)), ‖f x‖ ^ 2 := by
    intro n
    rw [lp2_norm_sq_eq_integral' (fn n)]
    have hae : (fun x : ℝ ↦ ‖(fn n) x‖ ^ 2) =ᵐ[volume]
        Set.indicator (Ico (0 : ℝ) r) (fun x : ℝ ↦ ‖f (r * (n : ℝ) + x)‖ ^ 2) := by
      filter_upwards [(hfn_lp n).coeFn_toLp] with x hx
      rw [hx]
      by_cases hxm : x ∈ Ico (0 : ℝ) r <;> simp [fn_fun, hxm]
    rw [integral_congr_ae hae]
    have htr := integral_add_left_eq_self (μ := volume)
      (fun y : ℝ ↦ Set.indicator (Ico (r * (n : ℝ)) (r * ((n : ℝ) + 1)))
        (fun z : ℝ ↦ ‖f z‖ ^ 2) y) (r * (n : ℝ))
    rw [← integral_indicator measurableSet_Ico, ← htr]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hxm : x ∈ Ico (0 : ℝ) r
    · have hxm' : r * (n : ℝ) + x ∈ Ico (r * (n : ℝ)) (r * ((n : ℝ) + 1)) :=
        ⟨by linarith [hxm.1], by linarith [hxm.2]⟩
      simp [hxm, hxm']
    · have hxm' : r * (n : ℝ) + x ∉ Ico (r * (n : ℝ)) (r * ((n : ℝ) + 1)) := fun h ↦
        hxm ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [hxm, hxm']
  have hinner_eq : ∀ (n m : ℤ),
      ⟪Gabor.gaborSystemLp (h1_lp.toLp (Set.indicator (Ico (0 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℂ))))
        1 1 (0, m), fn n⟫_ℂ =
        Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (r * (n : ℝ))) *
          ⟪Gabor.gaborSystemLp (hr_lp.toLp (Set.indicator (Ico (0 : ℝ) r) (fun _ : ℝ ↦ (1 : ℂ))))
            r 1 (n, m), f⟫_ℂ := by
    intro n m
    rw [Gabor.gaborSystemLp_apply, Gabor.gaborSystemLp_apply, L2.inner_def, L2.inner_def,
      ← integral_const_mul]
    have htr := integral_add_left_eq_self (μ := volume)
      (fun y : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (r * (n : ℝ))) *
        ⟪(Gabor.timeFreqShiftLp (r * (n : ℝ)) (1 * (m : ℝ))
          (hr_lp.toLp (Set.indicator (Ico (0 : ℝ) r) (fun _ : ℝ ↦ (1 : ℂ))))) y, f y⟫_ℂ)
      (r * (n : ℝ))
    rw [← htr]
    dsimp only [fn]
    refine integral_congr_ae ?_
    filter_upwards [Gabor.coeFn_timeFreqShiftLp_toLp (1 * (0 : ℤ)) (1 * (m : ℤ)) h1_lp,
      (hfn_lp n).coeFn_toLp,
      (measurePreserving_add_left volume (r * (n : ℝ))).quasiMeasurePreserving.ae_eq_comp
        (Gabor.coeFn_timeFreqShiftLp_toLp (r * (n : ℝ)) (1 * (m : ℤ)) hr_lp)] with
      x h1 h3 h4
    dsimp only [Function.comp] at h4
    rw [h1, h3, h4]
    simp only [Gabor.timeFreqShiftFun_apply, fn_fun, RCLike.inner_apply,
      Int.cast_zero, mul_zero, sub_zero, one_mul]
    by_cases hxr : x ∈ Ico (0 : ℝ) r
    · have hx1 : x ∈ Ico (0 : ℝ) 1 := ⟨hxr.1, lt_of_lt_of_le hxr.2 hr1⟩
      simp only [hxr, hx1, Set.indicator_of_mem, add_sub_cancel_left, mul_one]
      rw [← Complex.exp_conj, ← Complex.exp_conj, mul_left_comm (Complex.exp _), ← Complex.exp_add,
        one_mul, mul_comm (f _), mul_comm (f _)]
      refine congrArg (· * f (r * (n : ℝ) + x)) (congrArg Complex.exp ?_)
      apply Complex.ext <;> simp; ring
    · simp only [add_sub_cancel_left, hxr, Set.indicator_of_notMem, not_false_eq_true,
        zero_mul, mul_zero, map_zero]
  have hinner_zero : ∀ (n k m : ℤ), k ≠ 0 →
      ⟪Gabor.gaborSystemLp (h1_lp.toLp (Set.indicator (Ico (0 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℂ))))
        1 1 (k, m), fn n⟫_ℂ = 0 := fun n k m hk ↦ by
    rw [Gabor.gaborSystemLp_apply, L2.inner_def]
    dsimp only [fn]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Gabor.coeFn_timeFreqShiftLp_toLp (1 * (k : ℤ)) (1 * (m : ℤ)) h1_lp,
      (hfn_lp n).coeFn_toLp] with x h1 h3
    rw [h1, h3]
    simp only [Gabor.timeFreqShiftFun_apply, fn_fun, RCLike.inner_apply, one_mul]
    by_cases hxr : x ∈ Ico (0 : ℝ) r
    · have hxnot : x - (k : ℝ) ∉ Ico (0 : ℝ) 1 := by
        rw [mem_Ico, not_and_or]
        rcases lt_or_gt_of_ne hk with hneg | hpos
        · right
          have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
          linarith [hxr.1]
        · left
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
          linarith [hxr.2]
      simp [hxnot, hxr]
    · rw [Set.indicator_of_notMem hxr]
      simp
  have hslice : ∀ n : ℤ,
      Summable (fun m : ℤ ↦ ‖⟪Gabor.gaborSystemLp
        (hr_lp.toLp (Set.indicator (Ico (0 : ℝ) r) (fun _ : ℝ ↦ (1 : ℂ)))) r 1 (n, m), f⟫_ℂ‖ ^ 2) ∧
      A * ‖fn n‖ ^ 2 ≤
        (∑' m : ℤ, ‖⟪Gabor.gaborSystemLp
          (hr_lp.toLp (Set.indicator (Ico (0 : ℝ) r) (fun _ : ℝ ↦ (1 : ℂ))))
          r 1 (n, m), f⟫_ℂ‖ ^ 2) ∧
      (∑' m : ℤ, ‖⟪Gabor.gaborSystemLp
        (hr_lp.toLp (Set.indicator (Ico (0 : ℝ) r) (fun _ : ℝ ↦ (1 : ℂ)))) r 1 (n, m), f⟫_ℂ‖ ^ 2) ≤
        B * ‖fn n‖ ^ 2 := by
    intro n
    obtain ⟨hsum1, hlo1, hhi1⟩ := hframe1_prop (fn n)
    have hnorm_eq : ∀ m : ℤ,
        ‖⟪Gabor.gaborSystemLp (h1_lp.toLp (Set.indicator (Ico (0 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℂ))))
          1 1 (0, m), fn n⟫_ℂ‖ ^ 2 =
          ‖⟪Gabor.gaborSystemLp (hr_lp.toLp (Set.indicator (Ico (0 : ℝ) r) (fun _ : ℝ ↦ (1 : ℂ))))
            r 1 (n, m), f⟫_ℂ‖ ^ 2 := fun m ↦ by
      rw [hinner_eq n m, norm_mul]
      have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (r * (n : ℝ)))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [hexp, one_mul]
    have hsum0 : Summable (fun m : ℤ ↦
        ‖⟪Gabor.gaborSystemLp (hr_lp.toLp (Set.indicator (Ico (0 : ℝ) r) (fun _ : ℝ ↦ (1 : ℂ))))
          r 1 (n, m), f⟫_ℂ‖ ^ 2) := by
      have hcomp := hsum1.comp_injective (fun m₁ m₂ (h : (0, m₁) = (0, m₂)) ↦ (Prod.mk.inj h).2)
      exact hcomp.congr fun m ↦ hnorm_eq m
    have htsum_eq : ∑' nm : ℤ × ℤ,
        ‖⟪Gabor.gaborSystemLp (h1_lp.toLp (Set.indicator (Ico (0 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℂ))))
          1 1 nm, fn n⟫_ℂ‖ ^ 2 =
        ∑' m : ℤ, ‖⟪Gabor.gaborSystemLp
          (hr_lp.toLp (Set.indicator (Ico (0 : ℝ) r) (fun _ : ℝ ↦ (1 : ℂ))))
          r 1 (n, m), f⟫_ℂ‖ ^ 2 := by
      rw [hsum1.tsum_prod, tsum_eq_single (0 : ℤ)]
      · exact tsum_congr fun m ↦ hnorm_eq m
      · intro k hk
        simp_rw [hinner_zero n k _ hk]
        simp
    rw [htsum_eq] at hlo1 hhi1
    exact ⟨hsum0, hlo1, hhi1⟩
  have hpart_sum : Summable (fun n : ℤ ↦ ‖fn n‖ ^ 2) ∧ (∑' n : ℤ, ‖fn n‖ ^ 2) = ‖f‖ ^ 2 := by
    have hdisj : Pairwise (fun n₁ n₂ : ℤ ↦ Disjoint (Ico (r * (n₁ : ℝ)) (r * ((n₁ : ℝ) + 1)))
        (Ico (r * (n₂ : ℝ)) (r * ((n₂ : ℝ) + 1)))) := by
      intro n₁ n₂ hne
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hn : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast (by omega : n₁ + 1 ≤ n₂)
        nlinarith [hx1.2, hx2.1]
      · have hn : (n₂ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast (by omega : n₂ + 1 ≤ n₁)
        nlinarith [hx1.1, hx2.2]
    have hunion : (⋃ n : ℤ, Ico (r * (n : ℝ)) (r * ((n : ℝ) + 1))) = univ := by
      ext x
      simp only [mem_iUnion, mem_Ico, mem_univ, iff_true]
      refine ⟨⌊x / r⌋, ?_, ?_⟩
      · exact (le_div_iff₀' hr0).mp (Int.floor_le (x / r))
      · have hlt : x / r < (⌊x / r⌋ : ℝ) + 1 := Int.lt_floor_add_one (x / r)
        have h1 := (div_lt_iff₀' hr0).mp hlt
        linarith
    have hs := hasSum_integral_iUnion (fun _ : ℤ ↦ measurableSet_Ico) hdisj
      (Lp.memLp f).norm.integrable_sq.integrableOn
    rw [hunion, Measure.restrict_univ] at hs
    simp_rw [hfn_norm_sq]
    rw [lp2_norm_sq_eq_integral' f]
    exact ⟨hs.summable, hs.tsum_eq⟩
  have hB0 : 0 ≤ B := le_trans hA0.le hAB
  have hsum_outer : Summable (fun n : ℤ ↦ ∑' m : ℤ,
      ‖⟪Gabor.gaborSystemLp (hr_lp.toLp (Set.indicator (Ico (0 : ℝ) r) (fun _ : ℝ ↦ (1 : ℂ))))
        r 1 (n, m), f⟫_ℂ‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
      (fun n ↦ (hslice n).2.2) (hpart_sum.1.mul_left B)
  have hsum_all : Summable (fun nm : ℤ × ℤ ↦
      ‖⟪Gabor.gaborSystemLp (hr_lp.toLp (Set.indicator (Ico (0 : ℝ) r) (fun _ : ℝ ↦ (1 : ℂ))))
        r 1 nm, f⟫_ℂ‖ ^ 2) :=
    (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr ⟨fun n ↦ (hslice n).1, hsum_outer⟩
  refine ⟨hsum_all, ?_, ?_⟩
  · rw [hsum_all.tsum_prod, ← hpart_sum.2, ← tsum_mul_left]
    exact (hpart_sum.1.mul_left A).tsum_le_tsum (fun n ↦ (hslice n).2.1) hsum_outer
  · rw [hsum_all.tsum_prod, ← hpart_sum.2, ← tsum_mul_left]
    exact hsum_outer.tsum_le_tsum (fun n ↦ (hslice n).2.2) (hpart_sum.1.mul_left B)

/-- Section 1, Example 1 (`main.tex:233`): for any `a < b` and `0 < β ≤ (b - a)⁻¹`, the point
`(b - a, β)` belongs to the Gabor frame set of `χ_{[a, b]}`. -/
theorem indicator_Icc_mem_gaborFrameSet {a b β : ℝ} (hab : a < b) (hβ0 : 0 < β)
    (hβ : β ≤ (b - a)⁻¹) :
    (b - a, β) ∈ Gabor.gaborFrameSet (Set.indicator (Icc a b) (fun _ : ℝ ↦ (1 : ℂ))) := by
  refine Gabor.mem_gaborFrameSet_iff.mpr ⟨sub_pos.mpr hab, hβ0, ?_⟩
  have hae : Set.indicator (Icc a b) (fun _ : ℝ ↦ (1 : ℂ)) =ᵐ[volume]
      Set.indicator (Ico a b) (fun _ : ℝ ↦ (1 : ℂ)) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with x hx
    simp only [mem_compl_iff, mem_singleton_iff] at hx
    by_cases h1 : a ≤ x
    · by_cases h2 : x ≤ b
      · have hlt : x < b := lt_of_le_of_ne h2 hx
        simp [mem_Icc, mem_Ico, h1, h2, hlt]
      · have hnot1 : x ∉ Icc a b := fun h ↦ h2 h.2
        have hnot2 : x ∉ Ico a b := fun h ↦ h2 h.2.le
        simp [hnot1, hnot2]
    · have hnot1 : x ∉ Icc a b := fun h ↦ h1 h.1
      have hnot2 : x ∉ Ico a b := fun h ↦ h1 h.1
      simp [hnot1, hnot2]
  rw [Gabor.isGaborFrame_congr_ae hae]
  have htr : Set.indicator (Ico a b) (fun _ : ℝ ↦ (1 : ℂ)) =
      fun x : ℝ ↦ Set.indicator (Ico (0 : ℝ) (b - a)) (fun _ : ℝ ↦ (1 : ℂ)) (x - a) := by
    funext x
    by_cases hx : x ∈ Ico a b
    · have hx' : x - a ∈ Ico (0 : ℝ) (b - a) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp [hx, hx']
    · have hx' : x - a ∉ Ico (0 : ℝ) (b - a) := fun h ↦
        hx ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [hx, hx']
  rw [htr]
  refine isGaborFrame_translateFun ?_ a
  rw [Gabor.isGaborFrame_comp_div_iff hβ0]
  have hdil : (fun x : ℝ ↦ Set.indicator (Ico (0 : ℝ) (b - a)) (fun _ : ℝ ↦ (1 : ℂ)) (x / β)) =
      Set.indicator (Ico (0 : ℝ) ((b - a) * β)) (fun _ : ℝ ↦ (1 : ℂ)) := by
    funext x
    by_cases hx : x ∈ Ico (0 : ℝ) ((b - a) * β)
    · have hx' : x / β ∈ Ico (0 : ℝ) (b - a) :=
        ⟨div_nonneg hx.1 hβ0.le, (div_lt_iff₀ hβ0).mpr hx.2⟩
      simp [hx, hx']
    · have hx' : x / β ∉ Ico (0 : ℝ) (b - a) := fun h ↦ by
        have h1 : 0 ≤ x := by
          rcases div_nonneg_iff.mp h.1 with ⟨hx0, _⟩ | ⟨_, hβ_le⟩
          · exact hx0
          · linarith
        have h2 : x < (b - a) * β := (div_lt_iff₀ hβ0).mp h.2
        exact hx ⟨h1, h2⟩
      simp [hx, hx']
  rw [hdil]
  have hr0 : 0 < (b - a) * β := mul_pos (sub_pos.mpr hab) hβ0
  have hr1 : (b - a) * β ≤ 1 := by
    calc (b - a) * β ≤ (b - a) * (b - a)⁻¹ := mul_le_mul_of_nonneg_left hβ (sub_pos.mpr hab).le
      _ = 1 := mul_inv_cancel₀ (sub_pos.mpr hab).ne'
  exact isGaborFrame_indicator_Ico_zero_of_le_one hr0 hr1

/-- Section 1, Example 1 (`main.tex:231-233`): for any `a < b`, the intersection of the Gabor
frame set of `χ_{[a, b]}` with the subcritical region `{(α, β) | α β < 1}` is not open. -/
theorem not_isOpen_gaborFrameSet_indicator_Icc_subcritical {a b : ℝ} (hab : a < b) :
    ¬ IsOpen {p : ℝ × ℝ | p ∈ Gabor.gaborFrameSet
      (Set.indicator (Icc a b) (fun _ : ℝ ↦ (1 : ℂ))) ∧ p.1 * p.2 < 1} := by
  intro hopen
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  let p₀ : ℝ × ℝ := (L, (2 * L)⁻¹)
  have hp₀_mem : p₀ ∈ {p : ℝ × ℝ | p ∈ Gabor.gaborFrameSet
      (Set.indicator (Icc a b) (fun _ : ℝ ↦ (1 : ℂ))) ∧ p.1 * p.2 < 1} := by
    refine ⟨indicator_Icc_mem_gaborFrameSet hab (by positivity) ?_, ?_⟩
    · exact inv_anti₀ hL (by linarith)
    · dsimp only [p₀, L]
      field_simp [hL.ne']
      norm_num
  obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp hopen p₀ hp₀_mem
  let ε : ℝ := min (r / 2) (L / 2)
  have hε0 : 0 < ε := lt_min (half_pos hr0) (half_pos hL)
  let p₁ : ℝ × ℝ := (L + ε, (2 * L)⁻¹)
  have hp₁_ball : p₁ ∈ Metric.ball p₀ r := by
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [p₁, p₀, Real.dist_eq, add_sub_cancel_left, abs_of_pos hε0, sub_self, abs_zero,
      max_eq_left hε0.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hr0)
  have hp₁_sub : p₁.1 * p₁.2 < 1 := by
    dsimp only [p₁, L]
    have hεL : ε ≤ L / 2 := min_le_right _ _
    have hprod : (b - a + ε) * (2 * (b - a))⁻¹ = 1 / 2 + ε / (2 * (b - a)) := by
      field_simp [hL.ne']
    rw [hprod]
    have hdiv : ε / (2 * (b - a)) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [show ε ≤ (b - a) / 2 from hεL]
    linarith
  have hp₁_in := (hr hp₁_ball).1
  exact not_mem_gaborFrameSet_of_gt_width
    (fun x hx ↦ Set.indicator_of_notMem hx _) (by dsimp only [p₁, L]; linarith) hp₁_in

end Papers.arxiv_2404_00585
