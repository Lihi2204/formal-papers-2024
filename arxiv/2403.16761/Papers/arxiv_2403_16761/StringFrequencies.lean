module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Jin, Shreyas Singh, Zhuo Zhang, AJ
   Hildebrand, "On the Continued Fraction Expansion of Almost All Real Numbers",
   arXiv:2403.16761, https://arxiv.org/abs/2403.16761, DOI:
   https://doi.org/10.2140/involve.2025.18.583. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2403_16761.GaussKuzmin

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Continued Fraction String Frequencies, Asymptotics, and Two-Digit Blocks

This module formalizes the continued-fraction string frequency theorems of Alex Jin, Shreyas Singh,
Zhuo Zhang, and AJ Hildebrand, *On the Continued Fraction Expansion of Almost All Real Numbers*
(`arXiv:2403.16761`), under standard Lean axioms.

## Main declarations

- `genFib`, `constString`, `stringProb_constString`, `ae_tendsto_stringFreq_constString`,
  `stringProb_constString_one`, `ae_tendsto_stringFreq_constString_one`: generalized Fibonacci
  recurrence and exact frequencies for runs of `k` identical digits `a` (and `a = 1`).
- `abs_stringProb_constString_one_rel_err_le`, `stringProb_constString_one_isBigO`,
  `stringProb_constString_one_sub_isBigO`: explicit relative-error bound `≤ 1 / Φ^{2(k+2)}` and
  asymptotics in powers of `Real.goldenRatio`.
- `stringProb_constString_one_table`, `stringProb_constString_one_two_ne_sq`: exact evaluations
  for `k = 1, ..., 5` and non-independence witness `P((1, 1)) ≠ P(1)^2`.
- `twoDigitBlock`, `twoDigitF`, `twoDigitG`, `stringProb_twoDigitBlock`,
  `ae_tendsto_stringFreq_twoDigitBlock`, `erratum_twoDigitBlock_counterexample`: repaired two-digit
  block recurrence and counterexample to the sign of the initial values stated in Section 6.

## Source correspondence

- `cf-paper-arxiv.tex`: `genFib`, `constString`, `stringProb_constString`,
  `ae_tendsto_stringFreq_constString`, `stringProb_constString_one`,
  `ae_tendsto_stringFreq_constString_one`.
- `cf-paper-arxiv.tex`:
  `stringProb_constString_one_isBigO`, `stringProb_constString_one_sub_isBigO`.
- `cf-paper-arxiv.tex` (Remark 4.1, lines 964–978): `abs_stringProb_constString_one_rel_err_le`.
- `cf-paper-arxiv.tex`: `stringProb_constString_one_table`,
  `stringProb_constString_one_two_ne_sq`.
- `cf-paper-arxiv.tex` (`\label{eq:string-result-generalized}`, lines 1289–1303):
  `erratum_twoDigitBlock_counterexample`, `stringProb_twoDigitBlock`,
  `ae_tendsto_stringFreq_twoDigitBlock`.

## Formalization Notes

In `cf-paper-arxiv.tex` (`\label{eq:string-result-generalized}`, lines 1296–1303), the initial
values of the two-digit block recurrences are stated as `F^(ab)_1 = b - 1` and `G^(ab)_1 = a - 1`;
the exact recurrence requires `F^(ab)_1 = 1 - b` and `G^(ab)_1 = 1 - a` (see
`erratum_twoDigitBlock_counterexample`, `stringProb_twoDigitBlock`, and
`README.md#formalization-notes`).
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set Topology

namespace Papers.arxiv_2403_16761

/-! ### Generalized Fibonacci Recurrence and Constant Strings -/

/-- Generalized Fibonacci sequence `F^(a)_n` with `F^(a)_0 = 0`, `F^(a)_1 = F^(a)_2 = 1`, and
`F^(a)_{n+3} = a * F^(a)_{n+2} + F^(a)_{n+1}`. -/
def genFib (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 => a * genFib a (n + 2) + genFib a (n + 1)

/-- Base value `genFib a 0 = 0`. -/
@[simp] lemma genFib_zero (a : ℕ) : genFib a 0 = 0 := rfl

/-- Base value `genFib a 1 = 1`. -/
@[simp] lemma genFib_one (a : ℕ) : genFib a 1 = 1 := rfl

/-- Base value `genFib a 2 = 1`. -/
@[simp] lemma genFib_two (a : ℕ) : genFib a 2 = 1 := rfl

/-- Two-term recurrence `genFib a (n + 2) = a * genFib a (n + 1) + genFib a n` for `n ≥ 1`. -/
lemma genFib_add_two {a n : ℕ} (hn : 1 ≤ n) :
    genFib a (n + 2) = a * genFib a (n + 1) + genFib a n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- At `a = 1`, `genFib 1` agrees with the standard Fibonacci sequence `Nat.fib`. -/
lemma genFib_one_eq_fib : ∀ n : ℕ, genFib 1 n = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => by
    have hfib : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    rw [genFib, one_mul, genFib_one_eq_fib (n + 2), genFib_one_eq_fib (n + 1), hfib, add_comm]

/-- Positivity bound `1 ≤ genFib a n` whenever `a ≥ 1` and `n ≥ 1`. -/
lemma one_le_genFib {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) : 1 ≤ genFib a n := by
  match n with
  | 0 => omega
  | 1 => simp
  | 2 => simp
  | m + 3 =>
    rw [genFib]
    have hmul : 1 ≤ a * genFib a (m + 2) := Nat.mul_le_mul ha (one_le_genFib ha (by omega))
    omega

/-- Constant digit string of length `k` whose entries are all equal to `a`. -/
def constString (a k : ℕ) : Fin k → ℕ :=
  fun _ ↦ a

/-- Value of `stringSeq (constString a k)` on `1 ≤ i ≤ k`. -/
private lemma stringSeq_constString_eq {a k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    stringSeq (constString a k) i = a := by
  rw [stringSeq_apply_of_mem _ hi1 hik, constString]

/-! ### Theorem 3: Frequencies of Constant Digit Strings -/

/-- Recurrence identification for `r_n = q_n + q_{n-1}` along a constant digit string of length `k`:
`q_n + q_{n-1} = genFib a (n + 2)` for all `n ≤ k`. -/
private lemma cfDenSeq_add_cfDenPrev_constString (a k : ℕ) :
    ∀ n ≤ k,
      GenContFract.cfDenSeq (stringSeq (constString a k)) n +
        GenContFract.cfDenPrev (stringSeq (constString a k)) n = genFib a (n + 2)
  | 0, _ => by simp
  | 1, hk => by
    have hs1 : stringSeq (constString a k) 1 = a := stringSeq_constString_eq le_rfl hk
    simp [GenContFract.cfDenSeq_one, hs1, genFib]
  | n + 2, hn => by
    set s := stringSeq (constString a k)
    have hs1 : s (n + 1) = a := stringSeq_constString_eq (by omega) (by omega)
    have hs2 : s (n + 2) = a := stringSeq_constString_eq (by omega) hn
    have ih1 := cfDenSeq_add_cfDenPrev_constString a k (n + 1) (by omega)
    have ih0 := cfDenSeq_add_cfDenPrev_constString a k n (by omega)
    have hq2 : GenContFract.cfDenSeq s (n + 2) =
        a * GenContFract.cfDenSeq s (n + 1) + GenContFract.cfDenSeq s n := by
      rw [GenContFract.cfDenSeq_succ_eq_mul_add_prev, hs2, GenContFract.cfDenPrev_succ]
    have hq1 : GenContFract.cfDenPrev s (n + 2) =
        a * GenContFract.cfDenPrev s (n + 1) + GenContFract.cfDenPrev s n := by
      rw [GenContFract.cfDenPrev_succ, GenContFract.cfDenSeq_succ_eq_mul_add_prev, hs1,
        GenContFract.cfDenPrev_succ]
    rw [hq2, hq1, genFib_add_two (by omega : 1 ≤ n + 2), ← ih1, ← ih0]
    ring

/-- Recurrence identification for `s_n = p_n + q_n` along a constant digit string of length `k`:
`p_n + q_n = genFib a (n + 2)` for all `n ≤ k`. -/
private lemma cfNumSeqInt_add_cfDenSeq_constString (a k : ℕ) :
    ∀ n ≤ k,
      GenContFract.cfNumSeqInt 0 (stringSeq (constString a k)) n +
        (GenContFract.cfDenSeq (stringSeq (constString a k)) n : ℤ) = (genFib a (n + 2) : ℤ)
  | 0, _ => by simp
  | 1, hk => by
    have hs1 : stringSeq (constString a k) 1 = a := stringSeq_constString_eq le_rfl hk
    simp [GenContFract.cfNumSeqInt_one, GenContFract.cfDenSeq_one, hs1, genFib, add_comm]
  | n + 2, hn => by
    set s := stringSeq (constString a k)
    have hs2 : s (n + 2) = a := stringSeq_constString_eq (by omega) hn
    have ih1 := cfNumSeqInt_add_cfDenSeq_constString a k (n + 1) (by omega)
    have ih0 := cfNumSeqInt_add_cfDenSeq_constString a k n (by omega)
    have hp2 : GenContFract.cfNumSeqInt 0 s (n + 2) =
        (a : ℤ) * GenContFract.cfNumSeqInt 0 s (n + 1) + GenContFract.cfNumSeqInt 0 s n := by
      rw [GenContFract.cfNumSeqInt_zero_succ_eq_mul_add_prev, hs2, GenContFract.cfNumZeroPrev_succ]
    have hq2 : (GenContFract.cfDenSeq s (n + 2) : ℤ) =
        (a : ℤ) * (GenContFract.cfDenSeq s (n + 1) : ℤ) + (GenContFract.cfDenSeq s n : ℤ) := by
      have hnat : GenContFract.cfDenSeq s (n + 2) =
          a * GenContFract.cfDenSeq s (n + 1) + GenContFract.cfDenSeq s n := by
        rw [GenContFract.cfDenSeq_succ_eq_mul_add_prev, hs2, GenContFract.cfDenPrev_succ]
      exact_mod_cast hnat
    have hfib : (genFib a (n + 4) : ℤ) =
        (a : ℤ) * (genFib a (n + 3) : ℤ) + (genFib a (n + 2) : ℤ) := by
      exact_mod_cast genFib_add_two (a := a) (by omega : 1 ≤ n + 2)
    rw [hp2, hq2, hfib, ← ih1, ← ih0]
    ring

/-- Exact string probability for a run of `k` identical digits `a`:
`stringProb (constString a k) = |log₂(1 + (-1)^k / (genFib a (k + 2))^2)|`. -/
theorem stringProb_constString (a k : ℕ) :
    stringProb (constString a k) =
      |Real.logb 2 (1 + (-1 : ℝ) ^ k / ((genFib a (k + 2) : ℝ) ^ 2))| := by
  rw [stringProb_def]
  have hr : (GenContFract.cfDenSeq (stringSeq (constString a k)) k : ℝ) +
      (GenContFract.cfDenPrev (stringSeq (constString a k)) k : ℝ) = (genFib a (k + 2) : ℝ) := by
    exact_mod_cast cfDenSeq_add_cfDenPrev_constString a k k le_rfl
  have hs : (GenContFract.cfNumSeqInt 0 (stringSeq (constString a k)) k : ℝ) +
      (GenContFract.cfDenSeq (stringSeq (constString a k)) k : ℝ) = (genFib a (k + 2) : ℝ) := by
    exact_mod_cast cfNumSeqInt_add_cfDenSeq_constString a k k le_rfl
  rw [hr, hs, sq]

/-- Almost-everywhere asymptotic frequency of a run of `k` consecutive positive digits `a` in the
continued fraction expansion of a real number. -/
theorem ae_tendsto_stringFreq_constString {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (stringFreq (constString a k) x) atTop
        (𝓝 |Real.logb 2 (1 + (-1 : ℝ) ^ k / ((genFib a (k + 2) : ℝ) ^ 2))|) := by
  rw [← stringProb_constString a k]
  exact ae_tendsto_stringFreq (constString a k) (fun _ ↦ ha)

/-- Specialization of the constant-string probability formula to runs of `k` consecutive `1`s:
`stringProb (constString 1 k) = |log₂(1 + (-1)^k / (Nat.fib (k + 2))^2)|`. -/
theorem stringProb_constString_one (k : ℕ) :
    stringProb (constString 1 k) =
      |Real.logb 2 (1 + (-1 : ℝ) ^ k / ((Nat.fib (k + 2) : ℝ) ^ 2))| := by
  rw [stringProb_constString 1 k, genFib_one_eq_fib]

/-- Almost-everywhere asymptotic frequency of a run of `k` consecutive digits `1` in the
continued fraction expansion of a real number. -/
theorem ae_tendsto_stringFreq_constString_one (k : ℕ) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (stringFreq (constString 1 k) x) atTop
        (𝓝 |Real.logb 2 (1 + (-1 : ℝ) ^ k / ((Nat.fib (k + 2) : ℝ) ^ 2))|) := by
  rw [← stringProb_constString_one k]
  exact ae_tendsto_stringFreq (constString 1 k) (fun _ ↦ le_rfl)

/-! ### Binet-Square Identity, Elementary Logarithm Bounds, Remark 4.1, and Corollary 4 -/

/-- Exact Binet-square identity
`5 * F_{k+2}^2 = Φ^(2*(k+2)) - 2 * (-1)^k + (Φ^(2*(k+2)))⁻¹`. -/
lemma five_mul_fib_add_two_sq (k : ℕ) :
    5 * ((Nat.fib (k + 2) : ℝ) ^ 2) =
      Real.goldenRatio ^ (2 * (k + 2)) - 2 * (-1 : ℝ) ^ k +
        (Real.goldenRatio ^ (2 * (k + 2)))⁻¹ := by
  rw [Real.coe_fib_eq]
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi_pos : (0 : ℝ) < Real.goldenRatio := Real.goldenRatio_pos
  have hconj : Real.goldenConj = -(Real.goldenRatio)⁻¹ := by
    have hmul : Real.goldenRatio * Real.goldenConj = -1 := Real.goldenRatio_mul_goldenConj
    field_simp [hphi_pos.ne']; linarith
  have hprod : Real.goldenRatio ^ (k + 2) * Real.goldenConj ^ (k + 2) = (-1 : ℝ) ^ k := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj, pow_add]; norm_num
  have hpsi_sq : (Real.goldenConj ^ (k + 2)) ^ 2 = (Real.goldenRatio ^ (2 * (k + 2)))⁻¹ := by
    rw [hconj, ← pow_mul, show (k + 2) * 2 = 2 * (k + 2) by ring, neg_pow,
      show (-1 : ℝ) ^ (2 * (k + 2)) = 1 by rw [pow_mul]; norm_num, one_mul, inv_pow]
  have hphi_sq : (Real.goldenRatio ^ (k + 2)) ^ 2 = Real.goldenRatio ^ (2 * (k + 2)) := by
    rw [← pow_mul, mul_comm]
  rw [div_pow, h5, mul_div_cancel₀ _ (by norm_num : (5 : ℝ) ≠ 0)]
  calc
    (Real.goldenRatio ^ (k + 2) - Real.goldenConj ^ (k + 2)) ^ 2
        = (Real.goldenRatio ^ (k + 2)) ^ 2 -
            2 * (Real.goldenRatio ^ (k + 2) * Real.goldenConj ^ (k + 2)) +
            (Real.goldenConj ^ (k + 2)) ^ 2 := by ring
    _ = Real.goldenRatio ^ (2 * (k + 2)) - 2 * (-1 : ℝ) ^ k +
          (Real.goldenRatio ^ (2 * (k + 2)))⁻¹ := by rw [hphi_sq, hprod, hpsi_sq]

/-- Helper turning a nonnegative derivative on a convex set `D` with `0 ∈ D` and `f 0 = 0` into
`0 ≤ f x` for all `x ∈ D` with `0 ≤ x`. -/
private lemma nonneg_of_hasDerivAt_nonneg {D : Set ℝ} {f f' : ℝ → ℝ}
    (hD : Convex ℝ D) (h0D : (0 : ℝ) ∈ D) (hf0 : f 0 = 0)
    (hderiv : ∀ t ∈ D, HasDerivAt f (f' t) t) (hpos : ∀ t ∈ D, 0 ≤ f' t)
    {x : ℝ} (hxD : x ∈ D) (hx0 : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f D :=
    monotoneOn_of_deriv_nonneg hD
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).deriv ▸ hpos t (interior_subset ht))
  simpa [hf0] using hmono h0D hxD hx0

/-- Elementary lower bound `u - u^2 / 2 ≤ log (1 + u)` for `u ≥ 0`. -/
private lemma sub_sq_div_two_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  have h := nonneg_of_hasDerivAt_nonneg (D := Ici (0 : ℝ))
    (f := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)) (f' := fun t ↦ t ^ 2 / (1 + t))
    (convex_Ici 0) (Set.mem_Ici.mpr le_rfl) (by simp)
    (fun t ht ↦ by
      have h1 : (1 : ℝ) + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      have hlog := ((hasDerivAt_id t).const_add 1).log h1
      have hpoly := (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
      refine (hlog.sub hpoly).congr_deriv ?_
      dsimp only [id]; field_simp [h1]; ring)
    (fun t ht ↦ by have ht0 : 0 ≤ t := Set.mem_Ici.mp ht; positivity)
    hu hu
  linarith

/-- Elementary upper bound `log (1 + u) ≤ u - u^2 / 2 + u^3 / 3` for `u ≥ 0`. -/
private lemma log_one_add_le_cubic {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  have h := nonneg_of_hasDerivAt_nonneg (D := Ici (0 : ℝ))
    (f := fun t ↦ (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t)) (f' := fun t ↦ t ^ 3 / (1 + t))
    (convex_Ici 0) (Set.mem_Ici.mpr le_rfl) (by simp)
    (fun t ht ↦ by
      have h1 : (1 : ℝ) + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      have hlog := ((hasDerivAt_id t).const_add 1).log h1
      have hpoly := ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 3 t).div_const 3)
      refine (hpoly.sub hlog).congr_deriv ?_
      dsimp only [id]; field_simp [h1]; ring)
    (fun t ht ↦ by have ht0 : 0 ≤ t := Set.mem_Ici.mp ht; positivity)
    hu hu
  linarith

/-- Elementary lower bound `v + v^2 / 2 ≤ -log (1 - v)` for `0 ≤ v < 1`. -/
private lemma add_sq_div_two_le_neg_log_one_sub {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    v + v ^ 2 / 2 ≤ -Real.log (1 - v) := by
  have h := nonneg_of_hasDerivAt_nonneg (D := Ico (0 : ℝ) 1)
    (f := fun t ↦ -Real.log (1 - t) - (t + t ^ 2 / 2)) (f' := fun t ↦ t ^ 2 / (1 - t))
    (convex_Ico 0 1) ⟨le_rfl, zero_lt_one⟩ (by simp)
    (fun t ht ↦ by
      have h1 : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
      have hlog := ((hasDerivAt_id t).const_sub 1).log h1
      have hpoly := (hasDerivAt_id t).add ((hasDerivAt_pow 2 t).div_const 2)
      refine (hlog.neg.sub hpoly).congr_deriv ?_
      dsimp only [id]; field_simp [h1]; ring)
    (fun t ht ↦ by have hden : 0 < 1 - t := by linarith [ht.2]
                   positivity)
    ⟨hv0, hv1⟩ hv0
  linarith

/-- Elementary upper bound `-log (1 - v) ≤ v + v^2 / 2 + v^3 / 2` for `0 ≤ v ≤ 1 / 3`. -/
private lemma neg_log_one_sub_le_cubic {v : ℝ} (hv0 : 0 ≤ v) (hv3 : v ≤ 1 / 3) :
    -Real.log (1 - v) ≤ v + v ^ 2 / 2 + v ^ 3 / 2 := by
  have h := nonneg_of_hasDerivAt_nonneg (D := Icc (0 : ℝ) (1 / 3))
    (f := fun t ↦ (t + t ^ 2 / 2 + t ^ 3 / 2) + Real.log (1 - t))
    (f' := fun t ↦ t ^ 2 * (1 - 3 * t) / (2 * (1 - t)))
    (convex_Icc 0 (1 / 3)) ⟨le_rfl, by norm_num⟩ (by simp)
    (fun t ht ↦ by
      have h1 : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
      have hlog := ((hasDerivAt_id t).const_sub 1).log h1
      have hpoly := ((hasDerivAt_id t).add ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 3 t).div_const 2)
      refine (hpoly.add hlog).congr_deriv ?_
      dsimp only [id]; field_simp [h1]; ring)
    (fun t ht ↦ by
      have h1 : 0 ≤ 1 - 3 * t := by linarith [ht.2]
      have h2 : 0 < 1 - t := by linarith [ht.2]
      positivity)
    ⟨hv0, hv3⟩ hv0
  linarith

/-- Lower bounds `17 < Φ^6` and `46 < Φ^8`. -/
private lemma goldenRatio_pow_bounds :
    (17 : ℝ) < Real.goldenRatio ^ 6 ∧ (46 : ℝ) < Real.goldenRatio ^ 8 := by
  have h2 : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have h4 : Real.goldenRatio ^ 4 = 3 * Real.goldenRatio + 2 := by
    linear_combination (Real.goldenRatio ^ 2 + Real.goldenRatio + 2) * h2
  have h6 : Real.goldenRatio ^ 6 = 8 * Real.goldenRatio + 5 := by
    linear_combination Real.goldenRatio ^ 2 * h4 + (3 * Real.goldenRatio + 5) * h2
  have h8 : Real.goldenRatio ^ 8 = 21 * Real.goldenRatio + 13 := by
    linear_combination Real.goldenRatio ^ 2 * h6 + (8 * Real.goldenRatio + 13) * h2
  have hsqrt5 : (2.2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [h6, h8, Real.goldenRatio]
  constructor <;> linarith

/-- Explicit relative-error bound: the relative error in the golden-ratio approximation to the
frequency of `k` consecutive `1`s is bounded by `1 / Φ^(2*(k+2))` for every `k ≥ 1`. -/
theorem abs_stringProb_constString_one_rel_err_le {k : ℕ} (hk : 1 ≤ k) :
    |stringProb (constString 1 k) /
        (5 / (Real.goldenRatio ^ (2 * (k + 2)) * Real.log 2)) - 1| ≤
      1 / Real.goldenRatio ^ (2 * (k + 2)) := by
  set X : ℝ := Real.goldenRatio ^ (2 * (k + 2))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hphi_gt1 : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  have hX_gt17 : 17 < X := lt_of_lt_of_le goldenRatio_pow_bounds.1
    (pow_le_pow_right₀ hphi_gt1.le (by omega : 6 ≤ 2 * (k + 2)))
  have hX_pos : 0 < X := by linarith
  have hfib_ne : (Nat.fib (k + 2) : ℝ) ^ 2 ≠ 0 := by
    have hpos : 0 < Nat.fib (k + 2) := Nat.fib_pos.mpr (by omega)
    positivity
  have hbinet : 5 * ((Nat.fib (k + 2) : ℝ) ^ 2) = X - 2 * (-1 : ℝ) ^ k + X⁻¹ :=
    five_mul_fib_add_two_sq k
  have hratio_eq :
      stringProb (constString 1 k) / (5 / (X * Real.log 2)) =
        (X / 5) * |Real.log (1 + (-1 : ℝ) ^ k / ((Nat.fib (k + 2) : ℝ) ^ 2))| := by
    rw [stringProb_constString_one k, Real.logb, abs_div, abs_of_pos hlog2]
    field_simp [hlog2.ne']
  rw [hratio_eq, abs_le]
  rcases Nat.even_or_odd k with he | ho
  · have hge2 : 2 ≤ k := by rcases he with ⟨m, rfl⟩; omega
    have hX_gt46 : 46 < X := lt_of_lt_of_le goldenRatio_pow_bounds.2
      (pow_le_pow_right₀ hphi_gt1.le (by omega : 8 ≤ 2 * (k + 2)))
    have hsign : (-1 : ℝ) ^ k = 1 := he.neg_one_pow
    rw [hsign] at hbinet ⊢
    set t : ℝ := 5 * X / (X - 1) ^ 2
    have hX1 : 0 < X - 1 := by linarith
    have ht_eq : 1 / ((Nat.fib (k + 2) : ℝ) ^ 2) = t := by
      have h5f : 5 * ((Nat.fib (k + 2) : ℝ) ^ 2) * X = (X - 1) ^ 2 := by
        rw [hbinet]; field_simp [hX_pos.ne']; ring
      dsimp [t]; field_simp [hfib_ne, hX1.ne']; linarith
    have ht_pos : 0 < t := by positivity
    rw [ht_eq, abs_of_pos (Real.log_pos (by linarith))]
    have hlo_log := sub_sq_div_two_le_log_one_add ht_pos.le
    have hhi_log := log_one_add_le_cubic ht_pos.le
    constructor
    · suffices h : 1 - 1 / X ≤ (X / 5) * (t - t ^ 2 / 2) by
        have hmul := mul_le_mul_of_nonneg_left hlo_log (by positivity : 0 ≤ X / 5)
        linarith
      dsimp [t]; rw [← sub_nonneg]
      have hsimp : (X / 5) * (5 * X / (X - 1) ^ 2 - (5 * X / (X - 1) ^ 2) ^ 2 / 2) -
          (1 - 1 / X) =
          (X ^ 3 * (X - 18) + 20 * X ^ 2 - 10 * X + 2) / (2 * X * (X - 1) ^ 4) := by
        field_simp [hX_pos.ne', hX1.ne']; ring
      rw [hsimp]; exact div_nonneg (by nlinarith [pow_pos hX_pos 3]) (by positivity)
    · suffices h : (X / 5) * (t - t ^ 2 / 2 + t ^ 3 / 3) ≤ 1 + 1 / X by
        have hmul := mul_le_mul_of_nonneg_left hhi_log (by positivity : 0 ≤ X / 5)
        linarith
      dsimp [t]; rw [← sub_nonneg]
      have hsimp : (1 + 1 / X) -
          (X / 5) * (5 * X / (X - 1) ^ 2 - (5 * X / (X - 1) ^ 2) ^ 2 / 2 +
            (5 * X / (X - 1) ^ 2) ^ 3 / 3) =
          (X ^ 5 * (9 * X - 62) + X ^ 3 * (9 * X - 36) + 54 * X ^ 2 - 30 * X + 6) /
            (6 * X * (X - 1) ^ 6) := by
        field_simp [hX_pos.ne', hX1.ne']; ring
      rw [hsimp]
      exact div_nonneg (by nlinarith [pow_pos hX_pos 5, pow_pos hX_pos 3]) (by positivity)
  · have hsign : (-1 : ℝ) ^ k = -1 := ho.neg_one_pow
    rw [hsign] at hbinet ⊢
    set t : ℝ := 5 * X / (X + 1) ^ 2
    have hX1 : 0 < X + 1 := by linarith
    have ht_eq : 1 / ((Nat.fib (k + 2) : ℝ) ^ 2) = t := by
      have h5f : 5 * ((Nat.fib (k + 2) : ℝ) ^ 2) * X = (X + 1) ^ 2 := by
        rw [hbinet]; field_simp [hX_pos.ne']; ring
      dsimp [t]; field_simp [hfib_ne, hX1.ne']; linarith
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 1 / 3 := by
      dsimp [t]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have harg : 1 + (-1 : ℝ) / ((Nat.fib (k + 2) : ℝ) ^ 2) = 1 - t := by
      rw [neg_div, ← sub_eq_add_neg, ht_eq]
    rw [harg, abs_of_neg (Real.log_neg (by linarith) (by linarith))]
    have hlo_log := add_sq_div_two_le_neg_log_one_sub ht_pos.le (by linarith)
    have hhi_log := neg_log_one_sub_le_cubic ht_pos.le ht_le
    constructor
    · suffices h : 1 ≤ (X / 5) * (t + t ^ 2 / 2) by
        have hmul := mul_le_mul_of_nonneg_left hlo_log (by positivity : 0 ≤ X / 5)
        have hinv : 0 < 1 / X := by positivity
        linarith
      dsimp [t]; rw [← sub_nonneg]
      have hsimp : (X / 5) * (5 * X / (X + 1) ^ 2 + (5 * X / (X + 1) ^ 2) ^ 2 / 2) - 1 =
          (X ^ 2 * (X - 11) + X * (X - 8) - 2) / (2 * (X + 1) ^ 4) := by
        field_simp [hX1.ne']; ring
      rw [hsimp]; exact div_nonneg (by nlinarith) (by positivity)
    · suffices h : (X / 5) * (t + t ^ 2 / 2 + t ^ 3 / 2) ≤ 1 + 1 / X by
        have hmul := mul_le_mul_of_nonneg_left hhi_log (by positivity : 0 ≤ X / 5)
        linarith
      dsimp [t]; rw [← sub_nonneg]
      have hsimp : (1 + 1 / X) -
          (X / 5) * (5 * X / (X + 1) ^ 2 + (5 * X / (X + 1) ^ 2) ^ 2 / 2 +
            (5 * X / (X + 1) ^ 2) ^ 3 / 2) =
          (X ^ 5 * (X - 5) + 57 * X ^ 4 + 68 * X ^ 3 + 42 * X ^ 2 + 14 * X + 2) /
            (2 * X * (X + 1) ^ 6) := by
        field_simp [hX_pos.ne', hX1.ne']; ring
      rw [hsimp]
      exact div_nonneg (by nlinarith [pow_pos hX_pos 5, pow_pos hX_pos 4, pow_pos hX_pos 3])
        (by positivity)

/-- Relative asymptotic approximation for runs of `k` consecutive `1`s: as `k → ∞`,
`stringProb (constString 1 k) / (5 / (Φ^(2*(k+2)) * log 2)) - 1 = O(1 / Φ^(2*(k+2)))`. -/
theorem stringProb_constString_one_isBigO :
    (fun k : ℕ ↦
      stringProb (constString 1 k) /
        (5 / (Real.goldenRatio ^ (2 * (k + 2)) * Real.log 2)) - 1) =O[atTop]
      (fun k : ℕ ↦ 1 / Real.goldenRatio ^ (2 * (k + 2))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hpos : 0 < 1 / Real.goldenRatio ^ (2 * (k + 2)) := by
    have := Real.goldenRatio_pos; positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, one_mul]
  exact abs_stringProb_constString_one_rel_err_le hk

/-- Additive asymptotic approximation for runs of `k` consecutive `1`s: as `k → ∞`,
`stringProb (constString 1 k) - 5 / (Φ^(2*(k+2)) * log 2) = O(1 / Φ^(4*(k+2)))`. -/
theorem stringProb_constString_one_sub_isBigO :
    (fun k : ℕ ↦
      stringProb (constString 1 k) -
        5 / (Real.goldenRatio ^ (2 * (k + 2)) * Real.log 2)) =O[atTop]
      (fun k : ℕ ↦ 1 / Real.goldenRatio ^ (4 * (k + 2))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨5 / Real.log 2, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hphi : 0 < Real.goldenRatio := Real.goldenRatio_pos
  set X : ℝ := Real.goldenRatio ^ (2 * (k + 2))
  set M : ℝ := 5 / (X * Real.log 2)
  have hX : 0 < X := by positivity
  have hM : 0 < M := by positivity
  have hfact : stringProb (constString 1 k) - M = M * (stringProb (constString 1 k) / M - 1) := by
    field_simp [hM.ne']
  have hX2 : X * X = Real.goldenRatio ^ (4 * (k + 2)) := by
    dsimp [X]; rw [← pow_add, show 2 * (k + 2) + 2 * (k + 2) = 4 * (k + 2) by ring]
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1 / Real.goldenRatio ^ (4 * (k + 2)))]
  calc
    |stringProb (constString 1 k) - M|
        = M * |stringProb (constString 1 k) / M - 1| := by rw [hfact, abs_mul, abs_of_pos hM]
    _ ≤ M * (1 / X) :=
        mul_le_mul_of_nonneg_left (abs_stringProb_constString_one_rel_err_le hk) hM.le
    _ = (5 / Real.log 2) * (1 / Real.goldenRatio ^ (4 * (k + 2))) := by
        rw [← hX2]; dsimp [M]; field_simp [hX.ne', hlog2.ne']

/-! ### Concrete Evaluations and Non-Independence Witness -/

/-- Exact evaluations of `stringProb (constString 1 k)` for `k = 1, 2, 3, 4, 5`. -/
theorem stringProb_constString_one_table :
    stringProb (constString 1 1) = Real.logb 2 (4 / 3) ∧
    stringProb (constString 1 2) = Real.logb 2 (10 / 9) ∧
    stringProb (constString 1 3) = Real.logb 2 (25 / 24) ∧
    stringProb (constString 1 4) = Real.logb 2 (65 / 64) ∧
    stringProb (constString 1 5) = Real.logb 2 (169 / 168) := by
  have heval_odd : ∀ {k : ℕ} {f q : ℝ}, (Nat.fib (k + 2) : ℝ) = f →
      1 + (-1 : ℝ) ^ k / f ^ 2 = q⁻¹ → 1 < q → stringProb (constString 1 k) = Real.logb 2 q := by
    intro k f q hf harg hq
    rw [stringProb_constString_one k, hf, harg, Real.logb_inv, abs_neg,
      abs_of_pos (Real.logb_pos one_lt_two hq)]
  have heval_even : ∀ {k : ℕ} {f q : ℝ}, (Nat.fib (k + 2) : ℝ) = f →
      1 + (-1 : ℝ) ^ k / f ^ 2 = q → 1 < q → stringProb (constString 1 k) = Real.logb 2 q := by
    intro k f q hf harg hq
    rw [stringProb_constString_one k, hf, harg, abs_of_pos (Real.logb_pos one_lt_two hq)]
  exact
    ⟨heval_odd (f := 2) (by norm_num [Nat.fib]) (by norm_num) (by norm_num),
     heval_even (f := 3) (by norm_num [Nat.fib]) (by norm_num) (by norm_num),
     heval_odd (f := 5) (by norm_num [Nat.fib]) (by norm_num) (by norm_num),
     heval_even (f := 8) (by norm_num [Nat.fib]) (by norm_num) (by norm_num),
     heval_odd (f := 13) (by norm_num [Nat.fib]) (by norm_num) (by norm_num)⟩

/-- Non-independence of continued-fraction digits: `P((1, 1)) ≠ P(1)^2`. -/
theorem stringProb_constString_one_two_ne_sq :
    stringProb (constString 1 2) ≠ gaussKuzminProb 1 ^ 2 := by
  have h11 : stringProb (constString 1 2) = Real.logb 2 (10 / 9) :=
    stringProb_constString_one_table.2.1
  have h1 : gaussKuzminProb 1 = Real.logb 2 (4 / 3) := by rw [gaussKuzminProb_def]; norm_num
  rw [h11, h1, Real.logb, Real.logb]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h43_lo : (5 / 18 : ℝ) ≤ Real.log (4 / 3) := by
    have h := sub_sq_div_two_le_log_one_add (u := 1 / 3) (by norm_num); norm_num at h; linarith
  have h43_hi : Real.log (4 / 3) ≤ 47 / 162 := by
    have h := log_one_add_le_cubic (u := 1 / 3) (by norm_num); norm_num at h; linarith
  have h32_hi : Real.log (3 / 2) ≤ 5 / 12 := by
    have h := log_one_add_le_cubic (u := 1 / 2) (by norm_num); norm_num at h; linarith
  have hlog2_hi : Real.log 2 ≤ 229 / 324 := by
    have hmul : Real.log 2 = Real.log (4 / 3) + Real.log (3 / 2) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith
  have h109_hi : Real.log (10 / 9) ≤ 461 / 4374 := by
    have h := log_one_add_le_cubic (u := 1 / 9) (by norm_num); norm_num at h; linarith
  have hstrict : Real.log (10 / 9) * Real.log 2 < Real.log (4 / 3) ^ 2 := by
    have hprod := mul_le_mul h109_hi hlog2_hi hlog2_pos.le (by norm_num)
    nlinarith
  intro heq
  have hmul_eq : Real.log (10 / 9) * Real.log 2 = Real.log (4 / 3) ^ 2 := by
    have := congrArg (fun y ↦ y * (Real.log 2) ^ 2) heq
    field_simp [hlog2_pos.ne'] at this; linarith
  linarith

/-! ### Two-Digit Block Generalization, Counterexample, and Repaired Formula -/

/-- Alternating two-digit block string `(a, b, a, b, ..., a, b)` of length `2 * k`. -/
def twoDigitBlock (a b k : ℕ) : Fin (2 * k) → ℕ :=
  fun j ↦ if j.1 % 2 = 0 then a else b

/-- Two-digit block recurrence `F^(a,b)_n` with initial value `F^(a,b)_1 = b - 1` (the opposite sign
from `twoDigitF` at `n = 1`). -/
def twoDigitPaperF (a b : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => (b : ℤ) - 1
  | 2 => 1
  | n + 3 => ((a * b + 2 : ℕ) : ℤ) * twoDigitPaperF a b (n + 2) - twoDigitPaperF a b (n + 1)

/-- Two-digit block recurrence `G^(a,b)_n` with initial value `G^(a,b)_1 = a - 1` (the opposite sign
from `twoDigitG` at `n = 1`). -/
def twoDigitPaperG (a b : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => (a : ℤ) - 1
  | 2 => 1
  | n + 3 => ((a * b + 2 : ℕ) : ℤ) * twoDigitPaperG a b (n + 2) - twoDigitPaperG a b (n + 1)

/-- Repaired recurrence `F^(a,b)_n` with initial value `F^(a,b)_1 = 1 - b`, `F^(a,b)_2 = 1`, and
`F^(a,b)_{n+3} = (a * b + 2) * F^(a,b)_{n+2} - F^(a,b)_{n+1}`. -/
def twoDigitF (a b : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1 - (b : ℤ)
  | 2 => 1
  | n + 3 => ((a * b + 2 : ℕ) : ℤ) * twoDigitF a b (n + 2) - twoDigitF a b (n + 1)

/-- Repaired recurrence `G^(a,b)_n` with initial value `G^(a,b)_1 = 1 - a`, `G^(a,b)_2 = 1`, and
`G^(a,b)_{n+3} = (a * b + 2) * G^(a,b)_{n+2} - G^(a,b)_{n+1}`. -/
def twoDigitG (a b : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1 - (a : ℤ)
  | 2 => 1
  | n + 3 => ((a * b + 2 : ℕ) : ℤ) * twoDigitG a b (n + 2) - twoDigitG a b (n + 1)

/-- Value of `stringSeq (twoDigitBlock a b k)` at odd indices `2 * m + 1` with `m < k`. -/
private lemma stringSeq_twoDigitBlock_odd {a b k m : ℕ} (hm : m < k) :
    stringSeq (twoDigitBlock a b k) (2 * m + 1) = a := by
  rw [stringSeq_apply_of_mem _ (by omega) (by omega), twoDigitBlock]; simp

/-- Value of `stringSeq (twoDigitBlock a b k)` at even indices `2 * m + 2` with `m < k`. -/
private lemma stringSeq_twoDigitBlock_even {a b k m : ℕ} (hm : m < k) :
    stringSeq (twoDigitBlock a b k) (2 * m + 2) = b := by
  rw [stringSeq_apply_of_mem _ (by omega) (by omega), twoDigitBlock]; simp

/-- General 3-step algebraic elimination for a sequence with alternating recurrence coefficients
`d, c, d`. -/
private lemma two_step_elim {x0 x1 x2 x3 x4 c d : ℤ}
    (h1 : x2 = d * x1 + x0) (h2 : x3 = c * x2 + x1) (h3 : x4 = d * x3 + x2) :
    x4 = (c * d + 2) * x2 - x0 := by
  linear_combination h3 + d * h2 - h1

/-- Shared two-step recurrence for any integer sequence `x` satisfying
`x (i + 2) = s (i + 2) * x (i + 1) + x i` along `s = stringSeq (twoDigitBlock a b k)`. -/
private lemma twoDigitBlock_even_step {a b k m : ℕ} (hm : m + 2 ≤ k) {x : ℕ → ℤ}
    (hx : ∀ i, x (i + 2) = (stringSeq (twoDigitBlock a b k) (i + 2) : ℤ) * x (i + 1) + x i) :
    x (2 * (m + 2)) = ((a * b + 2 : ℕ) : ℤ) * x (2 * (m + 1)) - x (2 * m) := by
  have h2 := hx (2 * m)
  have h3 := hx (2 * m + 1)
  have h4 := hx (2 * m + 2)
  rw [stringSeq_twoDigitBlock_even (m := m) (by omega)] at h2
  rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, show 2 * m + 1 + 1 = 2 * m + 2 by omega,
    stringSeq_twoDigitBlock_odd (m := m + 1) (by omega)] at h3
  rw [show 2 * m + 2 + 2 = 2 * (m + 1) + 2 by omega, show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega,
    stringSeq_twoDigitBlock_even (m := m + 1) (by omega)] at h4
  rw [show 2 * (m + 2) = 2 * (m + 1) + 2 by omega, show 2 * (m + 1) = 2 * m + 2 by omega]
  push_cast
  exact two_step_elim h2 h3 h4

/-- Two-step recurrence for `q_{2m-1} = cfDenPrev s (2*m)` along `twoDigitBlock a b k`. -/
private lemma cfDenPrev_twoDigitBlock_step {a b k m : ℕ} (hm : m + 2 ≤ k) :
    (GenContFract.cfDenPrev (stringSeq (twoDigitBlock a b k)) (2 * (m + 2)) : ℤ) =
      ((a * b + 2 : ℕ) : ℤ) *
          (GenContFract.cfDenPrev (stringSeq (twoDigitBlock a b k)) (2 * (m + 1)) : ℤ) -
        (GenContFract.cfDenPrev (stringSeq (twoDigitBlock a b k)) (2 * m) : ℤ) := by
  set s := stringSeq (twoDigitBlock a b k)
  have hx : ∀ i, (GenContFract.cfDenPrev s (i + 2) : ℤ) =
      (s (i + 1) : ℤ) * (GenContFract.cfDenPrev s (i + 1) : ℤ) +
        (GenContFract.cfDenPrev s i : ℤ) := fun i ↦ by
    have hn : GenContFract.cfDenPrev s (i + 2) =
        s (i + 1) * GenContFract.cfDenPrev s (i + 1) + GenContFract.cfDenPrev s i := by
      rw [GenContFract.cfDenPrev_succ, GenContFract.cfDenSeq_succ_eq_mul_add_prev,
        GenContFract.cfDenPrev_succ]
    exact_mod_cast hn
  have hs1 : s (2 * m + 1) = a := stringSeq_twoDigitBlock_odd (m := m) (by omega)
  have hs2 : s (2 * m + 2) = b := stringSeq_twoDigitBlock_even (m := m) (by omega)
  have hs3 : s (2 * (m + 1) + 1) = a := stringSeq_twoDigitBlock_odd (m := m + 1) (by omega)
  have h1 := hx (2 * m)
  have h2 := hx (2 * m + 1)
  have h3 := hx (2 * m + 2)
  rw [hs1] at h1
  rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, show 2 * m + 1 + 2 = 2 * m + 3 by omega, hs2] at h2
  rw [show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega, show 2 * m + 2 + 2 = 2 * m + 4 by omega,
    hs3] at h3
  rw [show 2 * (m + 2) = 2 * m + 4 by omega, show 2 * (m + 1) = 2 * m + 2 by omega]
  push_cast
  have helim := two_step_elim h1 h2 h3
  linarith

/-- Recurrence identification for `p_{2m} + q_{2m} = twoDigitF a b (m + 2)` along
`twoDigitBlock a b k` for all `m ≤ k`. -/
private lemma cfNumSeqInt_add_cfDenSeq_twoDigitBlock (a b k : ℕ) :
    ∀ m ≤ k,
      GenContFract.cfNumSeqInt 0 (stringSeq (twoDigitBlock a b k)) (2 * m) +
        (GenContFract.cfDenSeq (stringSeq (twoDigitBlock a b k)) (2 * m) : ℤ) =
          twoDigitF a b (m + 2)
  | 0, _ => by simp [twoDigitF]
  | 1, hk => by
    set s := stringSeq (twoDigitBlock a b k)
    have hs1 : s 1 = a := stringSeq_twoDigitBlock_odd (m := 0) (by omega)
    have hs2 : s 2 = b := stringSeq_twoDigitBlock_even (m := 0) (by omega)
    have hp2 : GenContFract.cfNumSeqInt 0 s 2 = (b : ℤ) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, GenContFract.cfNumSeqInt_zero_succ_eq_mul_add_prev,
        hs2, GenContFract.cfNumSeqInt_one, GenContFract.cfNumZeroPrev_one]; ring
    have hq2 : GenContFract.cfDenSeq s 2 = b * a + 1 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, GenContFract.cfDenSeq_succ_eq_mul_add_prev,
        hs2, GenContFract.cfDenSeq_one, hs1, GenContFract.cfDenPrev_one]
    simp only [mul_one, hp2, hq2, twoDigitF]; push_cast; ring
  | m + 2, hm => by
    have ih1 := cfNumSeqInt_add_cfDenSeq_twoDigitBlock a b k (m + 1) (by omega)
    have ih0 := cfNumSeqInt_add_cfDenSeq_twoDigitBlock a b k m (by omega)
    have hp := twoDigitBlock_even_step hm
      (x := GenContFract.cfNumSeqInt 0 (stringSeq (twoDigitBlock a b k))) fun i ↦ by
        rw [GenContFract.cfNumSeqInt_zero_succ_eq_mul_add_prev, GenContFract.cfNumZeroPrev_succ]
    have hq := twoDigitBlock_even_step hm
      (x := fun i ↦ (GenContFract.cfDenSeq (stringSeq (twoDigitBlock a b k)) i : ℤ)) fun i ↦ by
        have hn : GenContFract.cfDenSeq (stringSeq (twoDigitBlock a b k)) (i + 2) =
            stringSeq (twoDigitBlock a b k) (i + 2) *
              GenContFract.cfDenSeq (stringSeq (twoDigitBlock a b k)) (i + 1) +
            GenContFract.cfDenSeq (stringSeq (twoDigitBlock a b k)) i := by
          rw [GenContFract.cfDenSeq_succ_eq_mul_add_prev, GenContFract.cfDenPrev_succ]
        exact_mod_cast hn
    rw [show m + 2 + 2 = (m + 1) + 3 by omega, twoDigitF,
      show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega, ← ih1, ← ih0]
    linear_combination hp + hq

/-- Recurrence identification for `q_{2m} + q_{2m-1} = twoDigitG a b (m + 2)` along
`twoDigitBlock a b k` for all `m ≤ k`. -/
private lemma cfDenSeq_add_cfDenPrev_twoDigitBlock (a b k : ℕ) :
    ∀ m ≤ k,
      (GenContFract.cfDenSeq (stringSeq (twoDigitBlock a b k)) (2 * m) : ℤ) +
        (GenContFract.cfDenPrev (stringSeq (twoDigitBlock a b k)) (2 * m) : ℤ) =
          twoDigitG a b (m + 2)
  | 0, _ => by simp [twoDigitG]
  | 1, hk => by
    set s := stringSeq (twoDigitBlock a b k)
    have hs1 : s 1 = a := stringSeq_twoDigitBlock_odd (m := 0) (by omega)
    have hs2 : s 2 = b := stringSeq_twoDigitBlock_even (m := 0) (by omega)
    have hq2 : GenContFract.cfDenSeq s 2 = b * a + 1 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, GenContFract.cfDenSeq_succ_eq_mul_add_prev,
        hs2, GenContFract.cfDenSeq_one, hs1, GenContFract.cfDenPrev_one]
    have hq1 : GenContFract.cfDenPrev s 2 = a := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, GenContFract.cfDenPrev_succ,
        GenContFract.cfDenSeq_one, hs1]
    simp only [mul_one, hq2, hq1, twoDigitG]; push_cast; ring
  | m + 2, hm => by
    have ih1 := cfDenSeq_add_cfDenPrev_twoDigitBlock a b k (m + 1) (by omega)
    have ih0 := cfDenSeq_add_cfDenPrev_twoDigitBlock a b k m (by omega)
    have hq := twoDigitBlock_even_step hm
      (x := fun i ↦ (GenContFract.cfDenSeq (stringSeq (twoDigitBlock a b k)) i : ℤ)) fun i ↦ by
        have hn : GenContFract.cfDenSeq (stringSeq (twoDigitBlock a b k)) (i + 2) =
            stringSeq (twoDigitBlock a b k) (i + 2) *
              GenContFract.cfDenSeq (stringSeq (twoDigitBlock a b k)) (i + 1) +
            GenContFract.cfDenSeq (stringSeq (twoDigitBlock a b k)) i := by
          rw [GenContFract.cfDenSeq_succ_eq_mul_add_prev, GenContFract.cfDenPrev_succ]
        exact_mod_cast hn
    have hqp := cfDenPrev_twoDigitBlock_step (a := a) (b := b) (k := k) hm
    rw [show m + 2 + 2 = (m + 1) + 3 by omega, twoDigitG,
      show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega, ← ih1, ← ih0]
    linear_combination hq + hqp

/-- Sharp repaired formula for the probability of `k` repetitions of a two-digit block `(a, b)`:
`P((a, b)^k) = |log₂(1 + 1 / (twoDigitF a b (k + 2) * twoDigitG a b (k + 2)))|`. -/
theorem stringProb_twoDigitBlock (a b k : ℕ) :
    stringProb (twoDigitBlock a b k) =
      |Real.logb 2 (1 + 1 / ((twoDigitF a b (k + 2) : ℝ) * (twoDigitG a b (k + 2) : ℝ)))| := by
  rw [stringProb_def]
  have hsign : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  have hF : (GenContFract.cfNumSeqInt 0 (stringSeq (twoDigitBlock a b k)) (2 * k) : ℝ) +
      (GenContFract.cfDenSeq (stringSeq (twoDigitBlock a b k)) (2 * k) : ℝ) =
        (twoDigitF a b (k + 2) : ℝ) := by
    exact_mod_cast cfNumSeqInt_add_cfDenSeq_twoDigitBlock a b k k le_rfl
  have hG : (GenContFract.cfDenSeq (stringSeq (twoDigitBlock a b k)) (2 * k) : ℝ) +
      (GenContFract.cfDenPrev (stringSeq (twoDigitBlock a b k)) (2 * k) : ℝ) =
        (twoDigitG a b (k + 2) : ℝ) := by
    exact_mod_cast cfDenSeq_add_cfDenPrev_twoDigitBlock a b k k le_rfl
  rw [hsign, hF, hG]

/-- Almost-everywhere asymptotic frequency of `k` consecutive repetitions of a positive two-digit
block `(a, b)` in the continued fraction expansion of a real number. -/
theorem ae_tendsto_stringFreq_twoDigitBlock {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (k : ℕ) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (stringFreq (twoDigitBlock a b k) x) atTop
        (𝓝 |Real.logb 2
          (1 + 1 / ((twoDigitF a b (k + 2) : ℝ) * (twoDigitG a b (k + 2) : ℝ)))|) := by
  rw [← stringProb_twoDigitBlock a b k]
  refine ae_tendsto_stringFreq (twoDigitBlock a b k) fun j ↦ ?_
  unfold twoDigitBlock
  split_ifs <;> assumption

/-- Counterexample to the sign of the initial values `F_1 = b - 1, G_1 = a - 1` in the two-digit
block recurrence: at `a = 1, b = 2, k = 1`, the true string probability is `log₂(21 / 20)` whereas
the recurrence with `F_1 = b - 1, G_1 = a - 1` yields `log₂(13 / 12)`. -/
theorem erratum_twoDigitBlock_counterexample :
    stringProb (twoDigitBlock 1 2 1) = Real.logb 2 (21 / 20) ∧
    |Real.logb 2 (1 + 1 / ((twoDigitPaperF 1 2 3 : ℝ) * (twoDigitPaperG 1 2 3 : ℝ)))| =
      Real.logb 2 (13 / 12) ∧
    stringProb (twoDigitBlock 1 2 1) ≠
      |Real.logb 2 (1 + 1 / ((twoDigitPaperF 1 2 3 : ℝ) * (twoDigitPaperG 1 2 3 : ℝ)))| := by
  have htrue : stringProb (twoDigitBlock 1 2 1) = Real.logb 2 (21 / 20) := by
    rw [stringProb_twoDigitBlock 1 2 1]
    have hF : (twoDigitF 1 2 3 : ℝ) = 5 := by norm_num [twoDigitF]
    have hG : (twoDigitG 1 2 3 : ℝ) = 4 := by norm_num [twoDigitG]
    rw [hF, hG, show (1 : ℝ) + 1 / (5 * 4) = 21 / 20 by norm_num,
      abs_of_pos (Real.logb_pos (by norm_num) (by norm_num))]
  have hpaper :
      |Real.logb 2 (1 + 1 / ((twoDigitPaperF 1 2 3 : ℝ) * (twoDigitPaperG 1 2 3 : ℝ)))| =
        Real.logb 2 (13 / 12) := by
    have hF : (twoDigitPaperF 1 2 3 : ℝ) = 3 := by norm_num [twoDigitPaperF]
    have hG : (twoDigitPaperG 1 2 3 : ℝ) = 4 := by norm_num [twoDigitPaperG]
    rw [hF, hG, show (1 : ℝ) + 1 / (3 * 4) = 13 / 12 by norm_num,
      abs_of_pos (Real.logb_pos (by norm_num) (by norm_num))]
  refine ⟨htrue, hpaper, ?_⟩
  rw [htrue, hpaper]
  exact (Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)).ne

end Papers.arxiv_2403_16761
