module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Zhenjian Lu, Mikito
   Nanashima, "Optimal Coding for Randomized Kolmogorov Complexity and Its Applications",
   arXiv:2409.12744, https://arxiv.org/abs/2409.12744. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12744.ArithmeticCoding
import Papers.arxiv_2409_12744.Preliminaries
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Coding Theorems for Next-Bits-Predictable Distributions (Section 3.2.2)

This module proves the two headline corollaries of `thm_nbpToCoding` and `lemma_arithmeticEncoding`
for distributions whose next bits are predictable on the full support (`FullNextBitsPredictable`):

* `Papers.arxiv_2409_12744.thm_optAvgCodingApprox` (`t:opt-avg-coding-approx`,
  `sec_codingthm.tex:333`): optimal average-case `rK^{p(n)}` coding and expected-length
  `Shannon(D_n) + log₂ p(n)` PPT compression `(Enc, Dec)`.
* `Papers.arxiv_2409_12744.thm_almostOptWstCoding_codec` and
  `Papers.arxiv_2409_12744.thm_almostOptWstCoding` (`t:almost-opt-wst-coding`,
  `sec_codingthm.tex:362`): `(1 + ε)`-almost-optimal worst-case `rK^{p(n)}` and `(Enc, Dec)` coding
  for every `ε > 0`.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Probability
  Cslib.Probability.PMF Cslib.BitString Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Section 1: Elementary helpers for prefix conditionals, expectations, and log bounds -/

/-- For a distribution `D` over `{0, 1}^m`, `prefixCondProb D x [] = (D x).toReal`. -/
theorem prefixCondProb_nil_eq_apply {D : PMF (List Bool)} {m : ℕ}
    (hD_len : ∀ z ∈ D.support, z.length = m) {x : List Bool} (hx : x.length = m) :
    prefixCondProb D x [] = (D x).toReal := by
  rw [prefixCondProb_eq]
  rw [List.nil_append, prefixProb_nil, div_one]
  rw [prefixProb_eq]
  congr 1
  rw [PMF.map_apply, tsum_eq_single x]
  · simp [List.take_length]
  · intro z hz
    by_cases hzS : z ∈ D.support
    · have hlenz : z.length = m := hD_len z hzS
      have hne : z.take x.length ≠ x := by
        rw [hx, ← hlenz, List.take_length]; exact hz
      simp [hne]
    · have h0 : D z = 0 := (PMF.apply_eq_zero_iff D z).mpr hzS
      simp [h0]

/-- Bridge between `(D.map fun x => decide (P x)) true` and `D.toOuterMeasure {x | P x}`. -/
theorem pmf_map_decide_true_eq_toOuterMeasure {α : Type*} (D : PMF α) (P : α → Prop)
    [DecidablePred P] :
    (D.map fun x => decide (P x)) true = D.toOuterMeasure {x | P x} := by
  rw [PMF.map_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : P x <;> simp [hx]

/-- If `x` has no `δ`-light next-bit with respect to `D`, then `lightCountRange D δ x 0 m = 0`. -/
theorem lightCountRange_eq_zero_of_not_hasLightNextBit {D : PMF (List Bool)} {δ : ℝ}
    {x : List Bool} (hno : ¬ HasLightNextBit D δ x) (m : ℕ) :
    lightCountRange D δ x 0 m = 0 := by
  classical
  rw [lightCountRange_eq, Finset.card_eq_zero]
  simp only [Finset.filter_eq_empty_iff, Finset.mem_Ico, not_exists]
  intro i _ hi hlight
  exact hno ⟨i, hi, hlight⟩

/-- Bounding `a * (b * (n + 2)^c + 2).size + a` by `log₂ (p.eval n)` for a monotone polynomial
`p` with `p(n) ≥ 2`. -/
theorem exists_poly_logb_ge (a b c : ℕ) :
    ∃ p : Polynomial ℕ, (∀ n, 2 ≤ p.eval n) ∧ Monotone p.eval ∧
      ∀ n, (a * ((b * (n + 2) ^ c + 2).size : ℝ) + (a : ℝ)) ≤
        Real.logb 2 ((p.eval n : ℕ) : ℝ) := by
  let B := max b 2
  let k := 2 * a * (c + 1) + 1
  let K := 2 ^ (a * (B.size + 3) + a + 2)
  let p : Polynomial ℕ := Polynomial.C K * (Polynomial.X + Polynomial.C 2) ^ k + Polynomial.C 2
  refine ⟨p, fun n => by simp [p], fun x y hxy => p.monotone_eval hxy, fun n => ?_⟩
  have hsz_bound : (b * (n + 2) ^ c + 2).size ≤ (B.size + 3) + (c + 1) * (n + 2).size := by
    have hlt : b * (n + 2) ^ c + 2 < 2 ^ ((B.size + 3) + (c + 1) * (n + 2).size) := by
      have hb_lt : b < 2 ^ B.size := lt_of_le_of_lt (le_max_left b 2) (Nat.lt_size_self B)
      have hn_lt : n + 2 < 2 ^ (n + 2).size := Nat.lt_size_self (n + 2)
      have hpow : (n + 2) ^ c ≤ (2 ^ (n + 2).size) ^ c := Nat.pow_le_pow_left hn_lt.le c
      have hpow' : (2 ^ (n + 2).size) ^ c = 2 ^ (c * (n + 2).size) := by
        rw [← pow_mul, Nat.mul_comm]
      have h1 : b * (n + 2) ^ c < 2 ^ B.size * 2 ^ (c * (n + 2).size) :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb_lt (by positivity))
          (Nat.mul_le_mul_left _ (hpow' ▸ hpow))
      have h2 : 2 ^ B.size * 2 ^ (c * (n + 2).size) = 2 ^ (B.size + c * (n + 2).size) := by
        rw [← pow_add]
      have h3 : 2 ≤ 2 ^ (B.size + c * (n + 2).size) := by
        have hBsz : 1 ≤ B.size := Nat.size_pos.mpr (by omega)
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (B.size + c * (n + 2).size) := Nat.pow_le_pow_right (by omega) (by omega)
      have h5 : B.size + c * (n + 2).size + 1 ≤ (B.size + 3) + (c + 1) * (n + 2).size := by
        nlinarith
      calc b * (n + 2) ^ c + 2
          < 2 ^ (B.size + c * (n + 2).size) + 2 ^ (B.size + c * (n + 2).size) := by omega
        _ = 2 ^ (B.size + c * (n + 2).size + 1) := by omega
        _ ≤ 2 ^ ((B.size + 3) + (c + 1) * (n + 2).size) := Nat.pow_le_pow_right (by omega) h5
    exact Nat.size_le.mpr hlt
  have h2pow_le : 2 ^ (a * (b * (n + 2) ^ c + 2).size + a) ≤ p.eval n := by
    have hnsz : 2 ^ ((n + 2).size - 1) ≤ n + 2 :=
      Nat.lt_size.mp (Nat.sub_lt (Nat.size_pos.mpr (by omega)) Nat.zero_lt_one)
    have hnsz2 : 2 ^ (n + 2).size ≤ 2 * (n + 2) := by
      have hszp : 1 ≤ (n + 2).size := Nat.size_pos.mpr (by omega)
      conv_lhs => rw [show (n + 2).size = ((n + 2).size - 1) + 1 by omega]
      rw [pow_succ']; omega
    have h2le : 2 * (n + 2) ≤ (n + 2) ^ 2 := by nlinarith
    have hnsz_sq : 2 ^ (n + 2).size ≤ (n + 2) ^ 2 := hnsz2.trans h2le
    have hexp : a * (b * (n + 2) ^ c + 2).size + a ≤
        (a * (B.size + 3) + a) + (a * (c + 1)) * (n + 2).size := by
      nlinarith
    have hpow1 : 2 ^ (a * (b * (n + 2) ^ c + 2).size + a) ≤
        2 ^ (a * (B.size + 3) + a) * (2 ^ (n + 2).size) ^ (a * (c + 1)) := by
      calc 2 ^ (a * (b * (n + 2) ^ c + 2).size + a)
          ≤ 2 ^ ((a * (B.size + 3) + a) + (a * (c + 1)) * (n + 2).size) :=
            Nat.pow_le_pow_right (by omega) hexp
        _ = 2 ^ (a * (B.size + 3) + a) * 2 ^ ((a * (c + 1)) * (n + 2).size) := by rw [pow_add]
        _ = 2 ^ (a * (B.size + 3) + a) * (2 ^ (n + 2).size) ^ (a * (c + 1)) := by
            rw [← pow_mul, Nat.mul_comm (n + 2).size (a * (c + 1))]
    have hpow2 : (2 ^ (n + 2).size) ^ (a * (c + 1)) ≤ (n + 2) ^ (2 * a * (c + 1)) := by
      calc (2 ^ (n + 2).size) ^ (a * (c + 1))
          ≤ ((n + 2) ^ 2) ^ (a * (c + 1)) := Nat.pow_le_pow_left hnsz_sq _
        _ = (n + 2) ^ (2 * a * (c + 1)) := by rw [← pow_mul]; congr 1; ring
    have hpow3 : (n + 2) ^ (2 * a * (c + 1)) ≤ (n + 2) ^ k :=
      Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)
    have hK_ge : 2 ^ (a * (B.size + 3) + a) ≤ K :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpe : p.eval n = K * (n + 2) ^ k + 2 := by
      simp [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    calc 2 ^ (a * (b * (n + 2) ^ c + 2).size + a)
        ≤ 2 ^ (a * (B.size + 3) + a) * (2 ^ (n + 2).size) ^ (a * (c + 1)) := hpow1
      _ ≤ K * (n + 2) ^ k := Nat.mul_le_mul hK_ge (hpow2.trans hpow3)
      _ ≤ p.eval n := by omega
  have hlog : Real.logb 2 ((2 ^ (a * (b * (n + 2) ^ c + 2).size + a) : ℕ) : ℝ) ≤
      Real.logb 2 ((p.eval n : ℕ) : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h2pow_le)
  have hpow_eq : Real.logb 2 ((2 ^ (a * (b * (n + 2) ^ c + 2).size + a) : ℕ) : ℝ) =
      (a * ((b * (n + 2) ^ c + 2).size : ℝ) + (a : ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one, Nat.cast_add, Nat.cast_mul]
  linarith

/-- Package the additive overhead in `thm_nbpToCoding` and `lemma_arithmeticEncoding` into
`Real.logb 2 (pLog.eval n)` for a monotone polynomial `pLog` with `2 ≤ pLog.eval n`. -/
theorem exists_poly_logb_ge_arithOverhead {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (q : Polynomial ℕ) (C : ℕ) :
    ∃ pLog : Polynomial ℕ, (∀ n, 2 ≤ pLog.eval n) ∧ Monotone pLog.eval ∧
      ∀ n,
        2 * ((2 * max (ℓ n) 1 * arithQ' ℓ (fun m => q.eval m) n).size : ℝ) +
          2 * ((max (ℓ n) 1).size : ℝ) + 2 * (n.size : ℝ) + (C : ℝ) ≤
        Real.logb 2 ((pLog.eval n : ℕ) : ℝ) := by
  obtain ⟨cℓ, dℓ, hℓ_bd⟩ := hℓ.polyBounded.exists_le
  obtain ⟨cq, dq, hq_bd⟩ := (ComputableInPolyTime.unary_eval q).polyBounded.exists_le
  let bL := cℓ + 1
  let B := 2 * bL * (6 * bL * cq + 2) + 2
  let D := dℓ + dℓ + dq + 1
  obtain ⟨pLog, hp1, hp2, hlog⟩ := exists_poly_logb_ge (C + 6) B D
  refine ⟨pLog, hp1, hp2, fun n => ?_⟩
  have hℓn : ℓ n ≤ cℓ * (n + 1) ^ dℓ := by simpa [encUnary_apply] using hℓ_bd n
  have hL : max (ℓ n) 1 ≤ bL * (n + 2) ^ dℓ := by
    have hpow1 : (n + 1) ^ dℓ ≤ (n + 2) ^ dℓ := Nat.pow_le_pow_left (by omega) dℓ
    have hpow2 : 1 ≤ (n + 2) ^ dℓ := Nat.one_le_pow dℓ (n + 2) (by omega)
    have : max (ℓ n) 1 ≤ cℓ * (n + 2) ^ dℓ + (n + 2) ^ dℓ := by
      rcases le_total (ℓ n) 1 with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
    dsimp only [bL]
    nlinarith
  have hq_n : q.eval n ≤ cq * (n + 2) ^ dq := by
    have h1 : q.eval n ≤ cq * (n + 1) ^ dq := by simpa [encUnary_apply] using hq_bd n
    have hpow : (n + 1) ^ dq ≤ (n + 2) ^ dq := Nat.pow_le_pow_left (by omega) dq
    nlinarith
  have hQ' : arithQ' ℓ (fun m => q.eval m) n ≤ (6 * bL * cq + 2) * (n + 2) ^ (dℓ + dq) := by
    rw [arithQ'_eq, arithL_eq]
    have h1 : 1 ≤ (n + 2) ^ (dℓ + dq) := Nat.one_le_pow _ _ (by omega)
    have hpow : (n + 2) ^ dℓ * (n + 2) ^ dq = (n + 2) ^ (dℓ + dq) := by rw [← pow_add]
    calc 6 * max (ℓ n) 1 * q.eval n + 2
        ≤ 6 * (bL * (n + 2) ^ dℓ) * (cq * (n + 2) ^ dq) + 2 := by gcongr
      _ = 6 * bL * cq * ((n + 2) ^ dℓ * (n + 2) ^ dq) + 2 := by ring
      _ ≤ (6 * bL * cq + 2) * (n + 2) ^ (dℓ + dq) := by rw [hpow]; nlinarith
  have harg1 : 2 * max (ℓ n) 1 * arithQ' ℓ (fun m => q.eval m) n ≤ B * (n + 2) ^ D + 2 := by
    have hpow : (n + 2) ^ dℓ * (n + 2) ^ (dℓ + dq) ≤ (n + 2) ^ D := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by dsimp [D]; omega)
    calc 2 * max (ℓ n) 1 * arithQ' ℓ (fun m => q.eval m) n
        ≤ 2 * (bL * (n + 2) ^ dℓ) * ((6 * bL * cq + 2) * (n + 2) ^ (dℓ + dq)) := by gcongr
      _ = 2 * bL * (6 * bL * cq + 2) * ((n + 2) ^ dℓ * (n + 2) ^ (dℓ + dq)) := by ring
      _ ≤ B * (n + 2) ^ D + 2 := by
          have h1 : 2 * bL * (6 * bL * cq + 2) ≤ B := by dsimp [B]; omega
          exact (Nat.mul_le_mul h1 hpow).trans (Nat.le_add_right _ 2)
  have harg2 : max (ℓ n) 1 ≤ B * (n + 2) ^ D + 2 := by
    have hpow : (n + 2) ^ dℓ ≤ (n + 2) ^ D := Nat.pow_le_pow_right (by omega) (by dsimp [D]; omega)
    have hbL_le : bL ≤ B := by
      dsimp [B]
      have hpos : 1 ≤ 6 * bL * cq + 2 := by omega
      nlinarith
    exact hL.trans ((Nat.mul_le_mul hbL_le hpow).trans (Nat.le_add_right _ 2))
  have harg3 : n ≤ B * (n + 2) ^ D + 2 := by
    have h1 : 1 ≤ (n + 2) ^ D := Nat.one_le_pow _ _ (by omega)
    have h2 : n + 2 ≤ (n + 2) ^ D := by
      calc n + 2 = (n + 2) ^ 1 := (pow_one _).symm
        _ ≤ (n + 2) ^ D := Nat.pow_le_pow_right (by omega) (by dsimp [D]; omega)
    have hB : 2 ≤ B := by dsimp [B]; omega
    nlinarith
  have hs1 : ((2 * max (ℓ n) 1 * arithQ' ℓ (fun m => q.eval m) n).size : ℝ) ≤
      ((B * (n + 2) ^ D + 2).size : ℝ) := by exact_mod_cast Nat.size_le_size harg1
  have hs2 : ((max (ℓ n) 1).size : ℝ) ≤ ((B * (n + 2) ^ D + 2).size : ℝ) := by
    exact_mod_cast Nat.size_le_size harg2
  have hs3 : (n.size : ℝ) ≤ ((B * (n + 2) ^ D + 2).size : ℝ) := by
    exact_mod_cast Nat.size_le_size harg3
  have hlog' := hlog n
  have hsz_nn : (0 : ℝ) ≤ ((B * (n + 2) ^ D + 2).size : ℝ) := Nat.cast_nonneg _
  have hC_nn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg _
  have hC_mul : (0 : ℝ) ≤ (C : ℝ) * ((B * (n + 2) ^ D + 2).size : ℝ) := mul_nonneg hC_nn hsz_nn
  have hlog'' : 6 * ((B * (n + 2) ^ D + 2).size : ℝ) + (C : ℝ) ≤
      Real.logb 2 ((pLog.eval n : ℕ) : ℝ) := by
    have hexp :
        ((C + 6 : ℕ) : ℝ) * ((B * (n + 2) ^ D + 2).size : ℝ) + ((C + 6 : ℕ) : ℝ) =
          (C : ℝ) * ((B * (n + 2) ^ D + 2).size : ℝ) +
            6 * ((B * (n + 2) ^ D + 2).size : ℝ) + (C : ℝ) + 6 := by
      push_cast; ring
    rw [hexp] at hlog'
    linarith
  linarith

/-- Expectation tail bound for any bounded nonnegative function `f` over a `PMF α`:
if `0 ≤ f a ≤ B` on `μ.support`, and `f a ≤ A` whenever `P a = true` (`0 ≤ A`), then
`∑' a, (μ a).toReal * f a ≤ A + (1 - (μ.map P true).toReal) * B`. -/
theorem tsum_mul_le_add_tail {α : Type*} (μ : PMF α) (P : α → Bool) (f : α → ℝ)
    (A B : ℝ) (hA : 0 ≤ A) (hf_nn : ∀ a ∈ μ.support, 0 ≤ f a)
    (hf_bd : ∀ a ∈ μ.support, f a ≤ B) (hf_good : ∀ a ∈ μ.support, P a = true → f a ≤ A) :
    (∑' a, (μ a).toReal * f a) ≤ A + (1 - ((μ.map P) true).toReal) * B := by
  have hB : 0 ≤ B := (hf_nn _ μ.support_nonempty.choose_spec).trans
    (hf_bd _ μ.support_nonempty.choose_spec)
  let g : α → ℝ := fun a =>
    (μ a).toReal * (if P a then A else B)
  have hsumm_g : Summable g := by
    refine Summable.of_nonneg_of_le
      (fun a => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> linarith))
      (fun a => ?_)
      ((Cslib.Probability.PMF.summable_toReal μ).mul_right (max A B))
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hsumm_f : Summable fun a => (μ a).toReal * f a := by
    refine Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_)
      ((Cslib.Probability.PMF.summable_toReal μ).mul_right B)
    · by_cases ha : a ∈ μ.support
      · exact mul_nonneg ENNReal.toReal_nonneg (hf_nn a ha)
      · have h0 : μ a = 0 := (PMF.apply_eq_zero_iff μ a).mpr ha
        simp [h0]
    · by_cases ha : a ∈ μ.support
      · exact mul_le_mul_of_nonneg_left (hf_bd a ha) ENNReal.toReal_nonneg
      · have h0 : μ a = 0 := (PMF.apply_eq_zero_iff μ a).mpr ha
        simp [h0]
  have hle_g : ∑' a, (μ a).toReal * f a ≤ ∑' a, g a := by
    refine hsumm_f.tsum_le_tsum (fun a => ?_) hsumm_g
    by_cases ha : a ∈ μ.support
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      cases hP : P a
      · exact hf_bd a ha
      · exact hf_good a ha hP
    · have h0 : μ a = 0 := (PMF.apply_eq_zero_iff μ a).mpr ha
      simp [g, h0]
  have hp_eq : ((μ.map P) true).toReal = ∑' a, if P a then (μ a).toReal else 0 := by
    rw [PMF.map_apply, ENNReal.tsum_toReal_eq (fun a => by
      cases P a <;> simp [PMF.apply_ne_top])]
    refine tsum_congr fun a => ?_
    cases P a <;> simp
  have hnotp_eq : ((μ.map P) false).toReal = ∑' a, if P a then 0 else (μ a).toReal := by
    rw [PMF.map_apply, ENNReal.tsum_toReal_eq (fun a => by
      cases P a <;> simp [PMF.apply_ne_top])]
    refine tsum_congr fun a => ?_
    cases P a <;> simp
  have hsum_bool : ((μ.map P) true).toReal + ((μ.map P) false).toReal = 1 := by
    have h1 : (μ.map P) true + (μ.map P) false = 1 := by
      have := (μ.map P).tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at this
      exact this
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), h1, ENNReal.toReal_one]
  have hsumm_true : Summable fun a => if P a then (μ a).toReal else 0 :=
    Summable.of_nonneg_of_le (fun a => by split_ifs <;> simp)
      (fun a => by split_ifs <;> simp) (Cslib.Probability.PMF.summable_toReal μ)
  have hsumm_false : Summable fun a => if P a then 0 else (μ a).toReal :=
    Summable.of_nonneg_of_le (fun a => by split_ifs <;> simp)
      (fun a => by split_ifs <;> simp) (Cslib.Probability.PMF.summable_toReal μ)
  have hg_eq : ∑' a, g a = ((μ.map P) true).toReal * A + ((μ.map P) false).toReal * B := by
    have hsplit : ∀ a, g a = (if P a then (μ a).toReal else 0) * A +
        (if P a then 0 else (μ a).toReal) * B := fun a => by
      dsimp only [g]; cases P a <;> simp
    simp_rw [hsplit]
    rw [Summable.tsum_add (hsumm_true.mul_right A) (hsumm_false.mul_right B),
      tsum_mul_right, tsum_mul_right, hp_eq, hnotp_eq]
  have hprob_le1 : ((μ.map P) true).toReal ≤ 1 := PMF.toReal_apply_le_one _ _
  have hfalse_eq : ((μ.map P) false).toReal = 1 - ((μ.map P) true).toReal := by linarith
  have htermA : ((μ.map P) true).toReal * A ≤ 1 * A := mul_le_mul_of_nonneg_right hprob_le1 hA
  rw [hfalse_eq] at hg_eq
  linarith

/-- Shannon entropy of `(D.map (BitString.ofList n))` equals
`∑' x, (D x).toReal * (-log₂ (D x).toReal)` when `D` is supported on `{0, 1}^n`. -/
theorem entropy_map_ofList_eq_tsum {D : PMF (List Bool)} {n : ℕ}
    (hD_len : ∀ x ∈ D.support, x.length = n) :
    PMF.entropy (D.map (BitString.ofList n)) =
      ∑' x : List Bool, (D x).toReal * (-Real.logb 2 (D x).toReal) := by
  classical
  let E := D.map (BitString.ofList n)
  have hE_apply : ∀ u : BitString n, E u = D (List.ofFn u) := fun u => by
    rw [PMF.map_apply, tsum_eq_single (List.ofFn u)]
    · simp
    · intro z hz
      by_cases hzS : z ∈ D.support
      · have hlen := hD_len z hzS
        have hne : u ≠ BitString.ofList n z := fun h => hz (by rw [h, BitString.ofFn_ofList hlen])
        simp [hne]
      · have h0 : D z = 0 := (PMF.apply_eq_zero_iff D z).mpr hzS
        simp [h0]
  rw [PMF.entropy_eq_sum_surprisal]
  have hsum_eq : (∑ u : BitString n, (E u).toReal * PMF.surprisal E u) =
      ∑ u : BitString n, (D (List.ofFn u)).toReal * (-Real.logb 2 (D (List.ofFn u)).toReal) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [PMF.surprisal, hE_apply u]
  have hft :
      (∑ u : BitString n, (D (List.ofFn u)).toReal * (-Real.logb 2 (D (List.ofFn u)).toReal)) =
      ∑' u : BitString n, (D (List.ofFn u)).toReal * (-Real.logb 2 (D (List.ofFn u)).toReal) := by
    rw [tsum_fintype]
  rw [hsum_eq, hft]
  have hfin_tsum :
      (∑' u : BitString n, (D (List.ofFn u)).toReal * (-Real.logb 2 (D (List.ofFn u)).toReal)) =
      ∑' x : {x : List Bool // x.length = n},
        (D x.1).toReal * (-Real.logb 2 (D x.1).toReal) := by
    let e : BitString n ≃ {x : List Bool // x.length = n} :=
      ⟨fun u => ⟨List.ofFn u, List.length_ofFn⟩,
       fun x => BitString.ofList n x.1,
       fun u => by ext i; simp,
       fun x => by apply Subtype.ext; exact BitString.ofFn_ofList x.2⟩
    exact Equiv.tsum_eq e fun x : {x : List Bool // x.length = n} =>
      (D x.1).toReal * (-Real.logb 2 (D x.1).toReal)
  rw [hfin_tsum]
  exact tsum_subtype_eq_of_support_subset (s := {x : List Bool | x.length = n})
    (f := fun x : List Bool => (D x).toReal * (-Real.logb 2 (D x).toReal)) fun x hx => by
      by_contra hlen
      have hnot : x ∉ D.support := fun h => hlen (hD_len x h)
      have h0 : D x = 0 := (PMF.apply_eq_zero_iff D x).mpr hnot
      simp [h0] at hx

/-! ### Section 2: Optimal average-case coding theorem (`t:opt-avg-coding-approx`) -/

/-- **Theorem (`t:opt-avg-coding-approx`, `sec_codingthm.tex:333`)**:
If `D = {D_n}` over `{0, 1}^n` is next-bits-predictable on its full support with arbitrary
polynomial error parameter (`FullNextBitsPredictable D`), then:
1. For every positive polynomial `q`, there exists a monotone polynomial `p ≥ 2` such that for every
   `n`, `Pr_{x ~ D_n}[rK^{p(n)}(x) ≤ -log₂ D_n(x) + log₂ p(n)] ≥ 1 - 1 / q(n)`.
2. In particular, there exist a monotone polynomial `pEnc ≥ 2` and a pair `(Enc, Dec)` of uniform
   strict PPT algorithms such that for every `n`,
   `E_{x ~ D_n, Enc}[|Enc(x, n)|] ≤ H(D_n) + log₂ pEnc(n)` and for every `x ∈ supp(D_n)`,
   `Pr_{Enc, Dec}[Dec(Enc(x, n), n) = x] ≥ 2 / 3`. -/
theorem thm_optAvgCodingApprox {D : ℕ → PMF (List Bool)}
    (hD_len : ∀ n x, x ∈ (D n).support → x.length = n)
    (hNBP : FullNextBitsPredictable D) :
    (∀ q : Polynomial ℕ, (∀ n, 0 < q.eval n) →
      ∃ p : Polynomial ℕ, (∀ n, 2 ≤ p.eval n) ∧ Monotone p.eval ∧
        ∀ n, 1 - 1 / ((q.eval n : ℕ) : ℝ) ≤
          (((D n).map fun x =>
            decide (rk (p.eval n) x ≠ ⊤ ∧
              ((rk (p.eval n) x).toNat : ℝ) ≤
                -Real.logb 2 (D n x).toReal + Real.logb 2 ((p.eval n : ℕ) : ℝ))) true).toReal) ∧
    (∃ (pEnc : Polynomial ℕ) (Enc Dec : List Bool × ℕ → ProbComp (List Bool)),
      (∀ n, 2 ≤ pEnc.eval n) ∧ Monotone pEnc.eval ∧
      IsPPTOn (encPair encBits encUnary) encBits Enc ∧
      IsPPTOn (encPair encBits encUnary) encBits Dec ∧
      (∀ n,
        (∑' x : List Bool, (D n x).toReal *
          (∑' cw : List Bool, (ProbComp.eval (Enc (x, n)) cw).toReal * (cw.length : ℝ))) ≤
          PMF.entropy ((D n).map (BitString.ofList n)) + Real.logb 2 ((pEnc.eval n : ℕ) : ℝ)) ∧
      (∀ n x, x ∈ (D n).support →
        2 / 3 ≤ (((ProbComp.eval (Enc (x, n))).bind fun cw =>
          (ProbComp.eval (Dec (cw, n))).map fun z => decide (z = x)) true).toReal)) := by
  classical
  have hid_ppt : ComputableInPolyTime (fun n : ℕ => n) encUnary encUnary := ComputableInPolyTime.id'
  constructor
  · intro q hq_pos
    let q' : Polynomial ℕ := (Polynomial.X + Polynomial.C 1) * q + Polynomial.C 3
    have hq'_pos : ∀ n, 0 < q'.eval n := fun n => by simp [q']
    obtain ⟨pReq, hpReq_pos, hp_nbp⟩ := thm_nbpToCoding hid_ppt hD_len hq'_pos
    obtain ⟨p₀, _, C₀, _, hp₀_ge, hp₀_mono, hspec⟩ := hp_nbp (hNBP pReq hpReq_pos)
    obtain ⟨pLog, hpLog_ge2, _, hpLog_spec⟩ :=
      exists_poly_logb_ge_arithOverhead hid_ppt q' C₀
    -- Take `p := p₀ + pLog`
    let p : Polynomial ℕ := p₀ + pLog
    refine ⟨p, fun n => ?_, fun a b hab => p.monotone_eval hab, fun n => ?_⟩
    · have := hpLog_ge2 n; simp [p]; omega
    · have hlight_prob :
          ((D n).toOuterMeasure {x | HasLightNextBit (D n) (1 / ((q'.eval n : ℕ) : ℝ)) x}).toReal ≤
            1 / ((q.eval n : ℕ) : ℝ) := by
        have hq'_ge3 : (3 : ℝ) ≤ (q'.eval n : ℕ) := by
          have : 3 ≤ q'.eval n := by simp [q']
          exact_mod_cast this
        have hhalf : 1 / ((q'.eval n : ℕ) : ℝ) < 1 / 2 := by
          calc 1 / ((q'.eval n : ℕ) : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hq'_ge3
            _ < 1 / 2 := by norm_num
        have hbd := prob_hasLightNextBit_le (D n) n (hD_len n) (by positivity) hhalf
        have hmul_le : (n : ℝ) * (1 / ((q'.eval n : ℕ) : ℝ)) ≤ 1 / ((q.eval n : ℕ) : ℝ) := by
          rw [mul_one_div, div_le_div_iff₀ (by exact_mod_cast hq'_pos n)
            (by exact_mod_cast hq_pos n), one_mul]
          have hnat : n * q.eval n ≤ q'.eval n := by
            simp only [q', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
              Polynomial.eval_C]
            nlinarith
          exact_mod_cast hnat
        exact hbd.trans hmul_le
      have hsub :
          ((D n).toOuterMeasure
            {x | ¬ HasLightNextBit (D n) (1 / ((q'.eval n : ℕ) : ℝ)) x}).toReal ≤
          (((D n).map fun x =>
            decide (rk (p.eval n) x ≠ ⊤ ∧
              ((rk (p.eval n) x).toNat : ℝ) ≤
                -Real.logb 2 (D n x).toReal + Real.logb 2 ((p.eval n : ℕ) : ℝ))) true).toReal := by
        rw [← pmf_map_decide_true_eq_toOuterMeasure]
        refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (PMF.map_true_mono _ fun x hxD hno => ?_)
        simp only [decide_eq_true_eq] at hno ⊢
        have hxlen : x.length = n := hD_len n x hxD
        obtain ⟨hrk_ne₀, hrk_le₀, _⟩ := hspec n x hxD hxD 0 (Nat.zero_le n)
        simp only [List.drop_zero, List.take_zero] at hrk_ne₀ hrk_le₀
        change rk (p₀.eval n) x ≠ ⊤ at hrk_ne₀
        change ((rk (p₀.eval n) x).toNat : ℝ) ≤ _ at hrk_le₀
        have hp_ge_p₀ : p₀.eval n ≤ p.eval n := by simp [p]
        have hrk_mono : rk (p.eval n) x ≤ rk (p₀.eval n) x :=
          condRKAt_anti_time (2 / 3) x [] hp_ge_p₀
        have hrk_ne : rk (p.eval n) x ≠ ⊤ := ne_top_of_le_ne_top hrk_ne₀ hrk_mono
        have hrk_toNat : ((rk (p.eval n) x).toNat : ℝ) ≤ ((rk (p₀.eval n) x).toNat : ℝ) := by
          have h1 : (rk (p.eval n) x).toNat ≤ (rk (p₀.eval n) x).toNat := by
            rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hrk_ne, ENat.natCast_toNat hrk_ne₀]
            exact hrk_mono
          exact_mod_cast h1
        have hnil : prefixCondProb (D n) x [] = (D n x).toReal :=
          prefixCondProb_nil_eq_apply (hD_len n) hxlen
        have hlc0 : lightCountRange (D n) (1 / ((q'.eval n : ℕ) : ℝ)) x 0 n = 0 :=
          lightCountRange_eq_zero_of_not_hasLightNextBit hno n
        rw [hnil, hlc0] at hrk_le₀
        simp only [Nat.cast_zero, zero_mul, add_zero] at hrk_le₀
        have hpLog_pos : (0 : ℝ) < (pLog.eval n : ℕ) := by
          have := hpLog_ge2 n
          exact_mod_cast (by omega : 0 < pLog.eval n)
        have hlog_mono : Real.logb 2 ((pLog.eval n : ℕ) : ℝ) ≤ Real.logb 2 ((p.eval n : ℕ) : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) hpLog_pos
            (by exact_mod_cast (by simp [p] : pLog.eval n ≤ p.eval n))
        have hover := hpLog_spec n
        refine ⟨hrk_ne, ?_⟩
        linarith
      have hcompl :
          1 - ((D n).toOuterMeasure
              {x | HasLightNextBit (D n) (1 / ((q'.eval n : ℕ) : ℝ)) x}).toReal =
            ((D n).toOuterMeasure
              {x | ¬ HasLightNextBit (D n) (1 / ((q'.eval n : ℕ) : ℝ)) x}).toReal := by
        rw [← pmf_map_decide_true_eq_toOuterMeasure, ← pmf_map_decide_true_eq_toOuterMeasure]
        have hsum1 :
            (((D n).map fun x =>
                decide (HasLightNextBit (D n) (1 / ((q'.eval n : ℕ) : ℝ)) x)) true).toReal +
              (((D n).map fun x =>
                decide (HasLightNextBit (D n) (1 / ((q'.eval n : ℕ) : ℝ)) x)) false).toReal =
                  1 := by
          have hsum := ((D n).map fun x =>
            decide (HasLightNextBit (D n) (1 / ((q'.eval n : ℕ) : ℝ)) x)).tsum_coe
          rw [tsum_fintype, Fintype.sum_bool] at hsum
          rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hsum,
            ENNReal.toReal_one]
        have hneg_eq : ((D n).map fun x =>
            decide (¬ HasLightNextBit (D n) (1 / ((q'.eval n : ℕ) : ℝ)) x)) true =
            ((D n).map fun x =>
              decide (HasLightNextBit (D n) (1 / ((q'.eval n : ℕ) : ℝ)) x)) false := by
          simp only [PMF.map_apply]; refine tsum_congr fun x => by simp
        rw [hneg_eq]
        linarith
      linarith
  · -- Part 2: PPT `(Enc, Dec)` with expected length `≤ H(D_n) + log₂ pEnc(n)`
    let q₁ : Polynomial ℕ := Polynomial.C 4 * (Polynomial.X + Polynomial.C 1) ^ 2 + Polynomial.C 3
    have hq₁_pos : ∀ n, 0 < q₁.eval n := fun n => by simp [q₁]
    let qBig : ℕ → ℕ := arithQP (fun n => n) (fun m => q₁.eval m)
    have hqBig_ppt : ComputableInPolyTime qBig encUnary encUnary := by
      have hqBig_eq : qBig = fun n => 64 * max n 1 * (6 * max n 1 * q₁.eval n + 2) ^ 3 :=
        funext fun n => by dsimp only [qBig]; rw [arithQP_eq, arithQ'_eq, arithL_eq]
      rw [hqBig_eq]
      have hL : ComputableInPolyTime (fun n => max n 1) encUnary encUnary :=
        ComputableInPolyTime.unary_max.comp
          (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1))
      have hq₁_ppt := ComputableInPolyTime.unary_eval q₁
      have hQ' : ComputableInPolyTime (fun n => 6 * max n 1 * q₁.eval n + 2) encUnary encUnary :=
        ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 6) hL) hq₁_ppt)
          (ComputableInPolyTime.const 2)
      exact ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 64) hL)
        ((ComputableInPolyTime.unary_pow 3).comp hQ')
    obtain ⟨cQ, dQ, hqBig_bd⟩ := hqBig_ppt.polyBounded.exists_le
    let pReq : Polynomial ℕ :=
      Polynomial.C cQ * (Polynomial.X + Polynomial.C 1) ^ dQ + Polynomial.C 1
    have hpReq_ge : ∀ n, qBig n ≤ pReq.eval n := fun n => by
      have h1 : qBig n ≤ cQ * (n + 1) ^ dQ := by simpa [encUnary_apply] using hqBig_bd n
      simp only [pReq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      omega
    have hpReq_pos : ∀ n, 0 < pReq.eval n := fun n => by
      have h1 := hpReq_ge n
      have h2 : 0 < qBig n := by
        dsimp only [qBig]; rw [arithQP_eq, arithQ'_eq, arithL_eq]
        have := hq₁_pos n
        positivity
      omega
    have hNBP_req : NextBitsPredictable D (fun n => (D n).support) qBig := by
      rcases hNBP pReq hpReq_pos with ⟨P, hP_ppt, hP_acc⟩
      refine ⟨P, hP_ppt, fun n x hxS hxD i hi b => ?_⟩
      have hpos_qBig : (0 : ℝ) < (qBig n : ℝ) := by
        have : 0 < qBig n := by
          dsimp only [qBig]; rw [arithQP_eq, arithQ'_eq, arithL_eq]; have := hq₁_pos n; positivity
        exact_mod_cast this
      have hinv : 1 / ((pReq.eval n : ℕ) : ℝ) ≤ 1 / (qBig n : ℝ) :=
        one_div_le_one_div_of_le hpos_qBig (by exact_mod_cast hpReq_ge n)
      refine (by linarith : 1 - 1 / (qBig n : ℝ) ≤ 1 - 1 / ((pReq.eval n : ℕ) : ℝ)).trans ?_
      refine (hP_acc n x hxS hxD i hi b).trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
      refine PMF.map_true_mono _ fun v _ hv => ?_
      simp only [decide_eq_true_eq] at hv ⊢
      exact hv.trans hinv
    obtain ⟨Enc₀, Dec₀, _, _, _, hEnc₀_ppt, hDec₀_ppt, _, _, _, hcap, hspec⟩ :=
      lemma_arithmeticEncoding hid_ppt (hD_len)
        (ComputableInPolyTime.unary_eval q₁) hq₁_pos hNBP_req
    let Enc : List Bool × ℕ → ProbComp (List Bool) := fun a => Enc₀ (a, 0)
    let Dec : List Bool × ℕ → ProbComp (List Bool) := fun a => Dec₀ ((a.2, a.1), [])
    have hEnc_ppt : IsPPTOn (encPair encBits encUnary) encBits Enc :=
      hEnc₀_ppt.preprocess ((ComputableInPolyTime.id').prod (ComputableInPolyTime.const 0))
    have hDec_ppt : IsPPTOn (encPair encBits encUnary) encBits Dec :=
      hDec₀_ppt.preprocess
        ((((ComputableInPolyTime.snd encBits encUnary).prod
          (ComputableInPolyTime.fst encBits encUnary))).prod (ComputableInPolyTime.const []))
    obtain ⟨pLog, hpLog_ge2, _, hpLog_spec⟩ :=
      exists_poly_logb_ge_arithOverhead hid_ppt q₁ 8
    let pEnc : Polynomial ℕ := pLog * Polynomial.C 4
    refine ⟨pEnc, Enc, Dec, fun n => ?_, fun a b hab => pEnc.monotone_eval hab, hEnc_ppt, hDec_ppt,
      fun n => ?_, fun n x hx => ?_⟩
    · have := hpLog_ge2 n; simp [pEnc]; omega
    · -- Expected encoding length `≤ H(D_n) + log₂ pEnc(n)`
      have hlog_add : Real.logb 2 ((pLog.eval n : ℕ) : ℝ) + 2 =
          Real.logb 2 ((pEnc.eval n : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < (pLog.eval n : ℕ) := by
          have := hpLog_ge2 n; exact_mod_cast (by omega : 0 < pLog.eval n)
        have hpe : ((pEnc.eval n : ℕ) : ℝ) = ((pLog.eval n : ℕ) : ℝ) * 4 := by
          simp [pEnc, Polynomial.eval_mul, Nat.cast_mul, Nat.cast_ofNat]
        rw [hpe, Real.logb_mul hpos1.ne' (by norm_num)]
        have hlog4 : Real.logb 2 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]
          norm_num
        linarith
      have hbound_log :
          2 * ((2 * arithL (fun n => n) n * arithQ' (fun n => n) (fun m => q₁.eval m) n).size : ℝ) +
            2 * ((arithL (fun n => n) n).size : ℝ) + 8 ≤
          Real.logb 2 ((pLog.eval n : ℕ) : ℝ) := by
        have h1 := hpLog_spec n
        have : (0 : ℝ) ≤ 2 * (n.size : ℝ) := by positivity
        rw [arithL_eq] at *
        dsimp only at *
        rw [Nat.cast_ofNat] at h1
        linarith
      have hx_good_bd : ∀ x ∈ (D n).support,
          ¬ HasLightNextBit (D n) (1 / ((q₁.eval n : ℕ) : ℝ)) x →
          (∑' cw : List Bool, (ProbComp.eval (Enc (x, n)) cw).toReal * (cw.length : ℝ)) ≤
            -Real.logb 2 (D n x).toReal + Real.logb 2 ((pLog.eval n : ℕ) : ℝ) + 1 := by
        intro x hxD hno
        have hxlen : x.length = n := hD_len n x hxD
        obtain ⟨_, hlen_dec, _, _, _⟩ := hspec n x hxD hxD 0 (Nat.zero_le n)
        have hnil : prefixCondProb (D n) (x.drop 0) (x.take 0) = (D n x).toReal := by
          simpa using prefixCondProb_nil_eq_apply (hD_len n) hxlen
        have hlc0 : lightCountRange (D n) (1 / ((q₁.eval n : ℕ) : ℝ)) x 0 n = 0 :=
          lightCountRange_eq_zero_of_not_hasLightNextBit hno n
        let target : ℝ := -Real.logb 2 (D n x).toReal + Real.logb 2 ((pLog.eval n : ℕ) : ℝ)
        have htarget_nn : 0 ≤ target := by
          have hD_pos : 0 < (D n x).toReal :=
            ENNReal.toReal_pos (Function.mem_support.mp hxD) (PMF.apply_ne_top _ _)
          have hD_le1 : (D n x).toReal ≤ 1 := PMF.toReal_apply_le_one _ _
          have h1 : 0 ≤ -Real.logb 2 (D n x).toReal :=
            neg_nonneg.mpr (Real.logb_nonpos (by norm_num) hD_pos.le hD_le1)
          have h2 : 1 ≤ Real.logb 2 ((pLog.eval n : ℕ) : ℝ) := by
            have hle : (2 : ℝ) ≤ (pLog.eval n : ℕ) := by exact_mod_cast hpLog_ge2 n
            calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
              _ ≤ Real.logb 2 ((pLog.eval n : ℕ) : ℝ) :=
                Real.logb_le_logb_of_le (by norm_num) (by norm_num) hle
          linarith
        let P_cw : List Bool → Bool := fun cw => decide ((cw.length : ℝ) ≤ target)
        have hP_prob : 1 - 1 / ((arithL (fun n => n) n * q₁.eval n : ℕ) : ℝ) ≤
            (((ProbComp.eval (Enc (x, n))).map P_cw) true).toReal := by
          refine hlen_dec.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
          refine PMF.map_true_mono _ fun cw _ hcw => ?_
          simp only [decide_eq_true_eq, P_cw] at hcw ⊢
          rw [hnil, hlc0] at hcw
          have hcw1 := hcw.1
          rw [arithL_eq] at hcw1 hbound_log
          simp only [Nat.cast_zero, zero_mul, add_zero] at hcw1
          dsimp only [target]
          linarith
        have htail := tsum_mul_le_add_tail (ProbComp.eval (Enc (x, n))) P_cw
          (fun cw => (cw.length : ℝ)) target ((n + 1 : ℕ) : ℝ) htarget_nn
          (fun cw _ => by positivity)
          (fun cw hcw => by exact_mod_cast hcap n x 0 cw hxlen hcw)
          (fun cw _ hgood => of_decide_eq_true hgood)
        have hrem : (1 - (((ProbComp.eval (Enc (x, n))).map P_cw) true).toReal) *
            ((n + 1 : ℕ) : ℝ) ≤ 1 := by
          have hq_ge : n + 1 ≤ arithL (fun n => n) n * q₁.eval n := by
            have hL1 : 1 ≤ arithL (fun n => n) n := arithL_pos _ n
            have hq1 : n + 1 ≤ q₁.eval n := by
              simp only [q₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
                Polynomial.eval_C, Polynomial.eval_X]
              nlinarith
            exact hq1.trans (Nat.le_mul_of_pos_left _ hL1)
          have hinv : 1 / ((arithL (fun n => n) n * q₁.eval n : ℕ) : ℝ) ≤
              1 / ((n + 1 : ℕ) : ℝ) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hq_ge)
          have h1 : 1 - (((ProbComp.eval (Enc (x, n))).map P_cw) true).toReal ≤
              1 / ((n + 1 : ℕ) : ℝ) := by linarith
          calc (1 - (((ProbComp.eval (Enc (x, n))).map P_cw) true).toReal) * ((n + 1 : ℕ) : ℝ)
              ≤ (1 / ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = 1 := by field_simp
        linarith
      have hall_bd : ∀ x ∈ (D n).support,
          (∑' cw : List Bool, (ProbComp.eval (Enc (x, n)) cw).toReal * (cw.length : ℝ)) ≤
            ((n + 1 : ℕ) : ℝ) := by
        intro x hxD
        have hxlen : x.length = n := hD_len n x hxD
        have htail := tsum_mul_le_add_tail (ProbComp.eval (Enc (x, n))) (fun _ => false)
          (fun cw => (cw.length : ℝ)) 0 ((n + 1 : ℕ) : ℝ) le_rfl
          (fun cw _ => by positivity)
          (fun cw hcw => by exact_mod_cast hcap n x 0 cw hxlen hcw)
          (fun _ _ h => by simp at h)
        have h0_map : (((ProbComp.eval (Enc (x, n))).map fun _ => false) true).toReal = 0 := by
          simp
        rw [h0_map] at htail
        linarith
      -- Now split `∑' x, (D n x).toReal * E_cw[|cw|]` on `HasLightNextBit` vs not
      have hsumm_len : Summable fun x : List Bool =>
          (D n x).toReal *
            (∑' cw : List Bool, (ProbComp.eval (Enc (x, n)) cw).toReal * (cw.length : ℝ)) := by
        refine Summable.of_nonneg_of_le
          (fun x => mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg fun _ => by positivity))
          (fun x => ?_) ((Cslib.Probability.PMF.summable_toReal (D n)).mul_right ((n + 1 : ℕ) : ℝ))
        by_cases hx : x ∈ (D n).support
        · exact mul_le_mul_of_nonneg_left (hall_bd x hx) ENNReal.toReal_nonneg
        · have h0 : D n x = 0 := (PMF.apply_eq_zero_iff (D n) x).mpr hx
          simp [h0]
      let suppFin : Finset (List Bool) :=
        (Finset.univ : Finset (BitString n)).image List.ofFn
      have hsumm_ent : Summable fun x : List Bool =>
          (D n x).toReal * (-Real.logb 2 (D n x).toReal) := by
        refine summable_of_ne_finset_zero (s := suppFin) fun x hx => ?_
        have hxD : x ∉ (D n).support := fun hxS =>
          hx (Finset.mem_image.mpr ⟨BitString.ofList n x, Finset.mem_univ _,
            BitString.ofFn_ofList (hD_len n x hxS)⟩)
        have h0 : D n x = 0 := (PMF.apply_eq_zero_iff (D n) x).mpr hxD
        simp [h0]
      have hsumm_rhs : Summable fun x : List Bool =>
          (D n x).toReal *
            (if decide (HasLightNextBit (D n) (1 / ((q₁.eval n : ℕ) : ℝ)) x) then
              ((n + 1 : ℕ) : ℝ)
            else
              -Real.logb 2 (D n x).toReal + Real.logb 2 ((pLog.eval n : ℕ) : ℝ) + 1) := by
        refine summable_of_ne_finset_zero (s := suppFin) fun x hx => ?_
        have hxD : x ∉ (D n).support := fun hxS =>
          hx (Finset.mem_image.mpr ⟨BitString.ofList n x, Finset.mem_univ _,
            BitString.ofFn_ofList (hD_len n x hxS)⟩)
        have h0 : D n x = 0 := (PMF.apply_eq_zero_iff (D n) x).mpr hxD
        simp [h0]
      let P_light : List Bool → Bool :=
        fun x => decide (HasLightNextBit (D n) (1 / ((q₁.eval n : ℕ) : ℝ)) x)
      have hsumm_light : Summable fun x : List Bool =>
          (D n x).toReal * (if P_light x then ((n + 1 : ℕ) : ℝ) else 0) :=
        Summable.of_nonneg_of_le
          (fun x => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> positivity))
          (fun x => mul_le_mul_of_nonneg_left (by split_ifs <;> first | exact le_rfl | positivity)
            ENNReal.toReal_nonneg)
          ((Cslib.Probability.PMF.summable_toReal (D n)).mul_right ((n + 1 : ℕ) : ℝ))
      have hsumm_const : Summable fun x : List Bool =>
          (D n x).toReal * (Real.logb 2 ((pLog.eval n : ℕ) : ℝ) + 1) :=
        (Cslib.Probability.PMF.summable_toReal (D n)).mul_right _
      have hlog_pLog_ge1 : 1 ≤ Real.logb 2 ((pLog.eval n : ℕ) : ℝ) := by
        have hle : (2 : ℝ) ≤ (pLog.eval n : ℕ) := by exact_mod_cast hpLog_ge2 n
        calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
          _ ≤ Real.logb 2 ((pLog.eval n : ℕ) : ℝ) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) hle
      have hpt_le1 : ∀ x,
          (D n x).toReal *
            (∑' cw : List Bool, (ProbComp.eval (Enc (x, n)) cw).toReal * (cw.length : ℝ)) ≤
          (D n x).toReal *
            (if P_light x then ((n + 1 : ℕ) : ℝ)
             else -Real.logb 2 (D n x).toReal + Real.logb 2 ((pLog.eval n : ℕ) : ℝ) + 1) := by
        intro x
        by_cases hx : x ∈ (D n).support
        · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          dsimp only [P_light]
          split_ifs with hL
          · exact hall_bd x hx
          · exact hx_good_bd x hx (by simpa using hL)
        · have h0 : D n x = 0 := (PMF.apply_eq_zero_iff (D n) x).mpr hx
          simp [h0]
      have hpt_le2 : ∀ x,
          (D n x).toReal *
            (if P_light x then ((n + 1 : ℕ) : ℝ)
             else -Real.logb 2 (D n x).toReal + Real.logb 2 ((pLog.eval n : ℕ) : ℝ) + 1) ≤
          (D n x).toReal * (if P_light x then ((n + 1 : ℕ) : ℝ) else 0) +
            ((D n x).toReal * (-Real.logb 2 (D n x).toReal) +
             (D n x).toReal * (Real.logb 2 ((pLog.eval n : ℕ) : ℝ) + 1)) := by
        intro x
        have hnn_ent : 0 ≤ -Real.logb 2 (D n x).toReal := PMF.surprisal_nonneg (D n) x
        cases hP : P_light x
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
          linarith
        · simp only [↓reduceIte]
          have h1 : 0 ≤ (D n x).toReal * (-Real.logb 2 (D n x).toReal) :=
            mul_nonneg ENNReal.toReal_nonneg hnn_ent
          have h2 : 0 ≤ (D n x).toReal * (Real.logb 2 ((pLog.eval n : ℕ) : ℝ) + 1) :=
            mul_nonneg ENNReal.toReal_nonneg (by linarith)
          linarith
      have htsum1 : (∑' x : List Bool, (D n x).toReal *
            (∑' cw : List Bool, (ProbComp.eval (Enc (x, n)) cw).toReal * (cw.length : ℝ))) ≤
          ∑' x : List Bool,
            ((D n x).toReal * (if P_light x then ((n + 1 : ℕ) : ℝ) else 0) +
            ((D n x).toReal * (-Real.logb 2 (D n x).toReal) +
             (D n x).toReal * (Real.logb 2 ((pLog.eval n : ℕ) : ℝ) + 1))) :=
        (hsumm_len.tsum_le_tsum hpt_le1 hsumm_rhs).trans
          (hsumm_rhs.tsum_le_tsum hpt_le2 (hsumm_light.add (hsumm_ent.add hsumm_const)))
      rw [Summable.tsum_add hsumm_light (hsumm_ent.add hsumm_const),
        Summable.tsum_add hsumm_ent hsumm_const] at htsum1
      have hlight_sum :
          (∑' x : List Bool, (D n x).toReal * (if P_light x then ((n + 1 : ℕ) : ℝ) else 0)) ≤
          1 := by
        have hsum_eq :
            (∑' x : List Bool, (D n x).toReal * (if P_light x then ((n + 1 : ℕ) : ℝ) else 0)) =
            ((D n).map P_light true).toReal * ((n + 1 : ℕ) : ℝ) := by
          have heq_mul : ∀ x : List Bool,
              (D n x).toReal * (if P_light x then ((n + 1 : ℕ) : ℝ) else 0) =
              (if P_light x then (D n x).toReal else 0) * ((n + 1 : ℕ) : ℝ) := fun x => by
            cases P_light x <;> simp
          simp_rw [heq_mul, tsum_mul_right]
          congr 1
          rw [PMF.map_apply, ENNReal.tsum_toReal_eq (fun x => by
            cases P_light x <;> simp [PMF.apply_ne_top])]
          refine tsum_congr fun x => by cases P_light x <;> simp
        rw [hsum_eq, pmf_map_decide_true_eq_toOuterMeasure]
        have hq₁_ge3 : (3 : ℝ) ≤ (q₁.eval n : ℕ) := by
          have : 3 ≤ q₁.eval n := by simp [q₁]
          exact_mod_cast this
        have hhalf : 1 / ((q₁.eval n : ℕ) : ℝ) < 1 / 2 :=
          (one_div_le_one_div_of_le (by norm_num) hq₁_ge3).trans_lt (by norm_num)
        have hbd := prob_hasLightNextBit_le (D n) n (hD_len n) (by positivity) hhalf
        have hmul_le : ((n : ℝ) * (1 / ((q₁.eval n : ℕ) : ℝ))) * ((n + 1 : ℕ) : ℝ) ≤ 1 := by
          have hq₁_pos' : (0 : ℝ) < (q₁.eval n : ℕ) := by exact_mod_cast hq₁_pos n
          have hnat : n * (n + 1) ≤ q₁.eval n := by
            simp only [q₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_C, Polynomial.eval_X]
            nlinarith
          have : (n : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ (q₁.eval n : ℕ) := by exact_mod_cast hnat
          calc ((n : ℝ) * (1 / ((q₁.eval n : ℕ) : ℝ))) * ((n + 1 : ℕ) : ℝ)
              = ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) / ((q₁.eval n : ℕ) : ℝ) := by ring
            _ ≤ 1 := (div_le_one hq₁_pos').mpr this
        exact (mul_le_mul_of_nonneg_right hbd (by positivity)).trans hmul_le
      have hent_eq :
          ∑' x : List Bool, (D n x).toReal * (-Real.logb 2 (D n x).toReal) =
          PMF.entropy ((D n).map (BitString.ofList n)) :=
        (entropy_map_ofList_eq_tsum (hD_len n)).symm
      have hconst_eq :
          ∑' x : List Bool, (D n x).toReal * (Real.logb 2 ((pLog.eval n : ℕ) : ℝ) + 1) =
          Real.logb 2 ((pLog.eval n : ℕ) : ℝ) + 1 := by
        rw [tsum_mul_right, Cslib.Probability.PMF.tsum_toReal (D n), one_mul]
      linarith
    · -- Correctness `2 / 3 ≤ Pr[Dec(Enc(x, n), n) = x]` for every `x ∈ (D n).support`
      have hxlen : x.length = n := hD_len n x hx
      obtain ⟨hjoint, _, _, _, _⟩ := hspec n x hx hx 0 (Nat.zero_le n)
      have hdrop : x.drop 0 = x := rfl
      have htake : x.take 0 = [] := rfl
      rw [hdrop, htake] at hjoint
      have hge : (2 / 3 : ℝ) ≤ 1 - 1 / ((arithL (fun n => n) n * q₁.eval n : ℕ) : ℝ) := by
        have h1 : 3 ≤ arithL (fun n => n) n * q₁.eval n := by
          have := arithL_pos (fun n => n) n
          have : 3 ≤ q₁.eval n := by simp [q₁]
          nlinarith
        have hinv : 1 / ((arithL (fun n => n) n * q₁.eval n : ℕ) : ℝ) ≤ 1 / 3 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h1)
        linarith
      exact hge.trans hjoint

/-! ### Section 3: Almost optimal worst-case coding theorem (`t:almost-opt-wst-coding`) -/

/-- Light-bit count upper bound:
`lightCountRange D (1 / (n + 2)^k) x 0 m * (k * log₂ (n + 2)) ≤ -log₂ D(x)`. -/
theorem lightCountRange_mul_logb_le {D : PMF (List Bool)} {m : ℕ}
    (hD_len : ∀ z ∈ D.support, z.length = m) {x : List Bool} (hxD : x ∈ D.support)
    {k : ℕ} (_hk : 1 ≤ k) (n : ℕ) :
    (lightCountRange D (1 / (((n + 2 : ℕ) ^ k : ℕ) : ℝ)) x 0 m : ℝ) *
        ((k : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ)) ≤
      -Real.logb 2 (D x).toReal := by
  classical
  have hxlen : x.length = m := hD_len x hxD
  let δ : ℝ := 1 / (((n + 2 : ℕ) ^ k : ℕ) : ℝ)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hprod_eq : (D x).toReal =
      ∏ j ∈ Finset.range m, prefixCondProb D [x.getD j false] (x.take j) := by
    have h1 := prefixCondProb_drop_take_eq_prod D x hxD 0 m (by simp [hxlen])
    have h2 : (x.drop 0).take m = x := by simp [hxlen]
    rw [h2, List.take_zero, prefixCondProb_nil_eq_apply hD_len hxlen] at h1
    simpa only [Nat.zero_add] using h1
  let S : Finset ℕ := (Finset.Ico 0 (min m x.length)).filter fun i =>
    ∃ hi : i < x.length, IsLightNextBit D δ (x.take i) (x[i]'hi)
  have hS_sub : S ⊆ Finset.range m := fun i hi => by
    have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2
    rw [Finset.mem_range]
    exact lt_of_lt_of_le this (min_le_left m x.length)
  have hcard : S.card = lightCountRange D δ x 0 m := rfl
  have hp_pos : ∀ j ∈ Finset.range m,
      0 < prefixCondProb D [x.getD j false] (x.take j) := fun j hj => by
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hj_x : j < x.length := by rw [hxlen]; exact hj_lt
    rw [prefixCondProb_eq, prefixProb_eq]
    have hpref_pos : ∀ u : List Bool, u = x.take u.length →
        0 < ((D.map fun z => decide (z.take u.length = u)) true).toReal := fun u hu => by
      have hle : D x ≤ D.map (fun z => decide (z.take u.length = u)) true := by
        rw [PMF.map_apply]
        have h1 : D x =
            @ite ℝ≥0∞ (true = decide (x.take u.length = u))
              (Classical.propDecidable _) (D x) 0 := by simp [hu.symm]
        rw [h1]
        exact le_tsum (fun z => @ite ℝ≥0∞ (true = decide (z.take u.length = u))
          (Classical.propDecidable _) (D z) 0) x
      exact lt_of_lt_of_le (ENNReal.toReal_pos (Function.mem_support.mp hxD) (PMF.apply_ne_top _ _))
        (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle)
    refine div_pos (hpref_pos (x.take j ++ [x.getD j false]) ?_) (hpref_pos (x.take j) ?_)
    · have htake_succ : x.take (j + 1) = x.take j ++ [x.getD j false] := by
        rw [List.take_succ_eq_append_getElem hj_x]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_x]
      rw [← htake_succ, List.length_take, Nat.min_eq_left (by omega)]
    · simp [List.length_take]
  have hp_le1 : ∀ j ∈ Finset.range m,
      prefixCondProb D [x.getD j false] (x.take j) ≤ 1 := fun j _ => by
    rw [prefixCondProb_eq]
    by_cases h0 : prefixProb D (x.take j) = 0
    · rw [h0, div_zero]; norm_num
    · have hpos : 0 < prefixProb D (x.take j) :=
        lt_of_le_of_ne (prefixProb_nonneg _ _) (Ne.symm h0)
      exact (div_le_one hpos).mpr (prefixProb_append_le D (x.take j) [x.getD j false])
  have hp_light : ∀ j ∈ S, prefixCondProb D [x.getD j false] (x.take j) ≤ δ := fun j hj => by
    obtain ⟨hj_ico, hj_x, hj_light⟩ := Finset.mem_filter.mp hj
    have hb_eq : x.getD j false = x[j]'hj_x := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_x]
    rw [hb_eq]
    exact hj_light
  have hprod_split :
      (∏ j ∈ Finset.range m, prefixCondProb D [x.getD j false] (x.take j)) =
      (∏ j ∈ S, prefixCondProb D [x.getD j false] (x.take j)) *
        (∏ j ∈ (Finset.range m \ S), prefixCondProb D [x.getD j false] (x.take j)) := by
    rw [← Finset.prod_sdiff hS_sub, mul_comm]
  have hprod_S : (∏ j ∈ S, prefixCondProb D [x.getD j false] (x.take j)) ≤ δ ^ S.card := by
    calc (∏ j ∈ S, prefixCondProb D [x.getD j false] (x.take j))
        ≤ ∏ _j ∈ S, δ := Finset.prod_le_prod₀ (fun j hj => (hp_pos j (hS_sub hj)).le) hp_light
      _ = δ ^ S.card := by simp
  have hprod_compl :
      (∏ j ∈ (Finset.range m \ S), prefixCondProb D [x.getD j false] (x.take j)) ≤ 1 :=
    Finset.prod_le_one₀ (fun j hj => (hp_pos j (Finset.sdiff_subset hj)).le)
      fun j hj => hp_le1 j (Finset.sdiff_subset hj)
  have hDx_le : (D x).toReal ≤ δ ^ S.card := by
    rw [hprod_eq, hprod_split]
    calc (∏ j ∈ S, _) * (∏ j ∈ (Finset.range m \ S), _)
        ≤ (∏ j ∈ S, _) * 1 :=
          mul_le_mul_of_nonneg_left hprod_compl
            (Finset.prod_nonneg fun j hj => (hp_pos j (hS_sub hj)).le)
      _ = ∏ j ∈ S, _ := mul_one _
      _ ≤ δ ^ S.card := hprod_S
  have hDx_pos : 0 < (D x).toReal :=
    ENNReal.toReal_pos (Function.mem_support.mp hxD) (PMF.apply_ne_top _ _)
  have hlog : Real.logb 2 (D x).toReal ≤ Real.logb 2 (δ ^ S.card) :=
    Real.logb_le_logb_of_le (by norm_num) hDx_pos hDx_le
  have hlog_δ : Real.logb 2 (δ ^ S.card) =
    -((S.card : ℝ) * ((k : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ))) := by
    rw [Real.logb_pow]
    dsimp [δ]
    rw [one_div, Real.logb_inv, Nat.cast_pow, Real.logb_pow]
    ring
  rw [← hcard]
  linarith

/-- **Almost optimal worst-case coding in `(Enc, Dec)` form** (used in `UniformHMS.lean`
`sec_codingthm.tex:433`): for any polytime output length `ℓ`, any distribution family `D` over
`{0, 1}^{ℓ n}` with `FullNextBitsPredictable D`, and any `ε > 0`, there exist uniform strict PPT
`(Enc, Dec)` and a monotone polynomial `p ≥ 2` such that for every `n` and every `x ∈ supp(D_n)`:
1. `1 - 1 / (3 * max (ℓ n) 1) ≤ Pr_{Enc, Dec}[Dec(Enc(x, n), n) = x]`,
2. `E_{cw ~ Enc(x, n)}[|cw|] ≤ -(1 + ε) * log₂ D_n(x) + log₂ p(n)`. -/
theorem thm_almostOptWstCoding_codec {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {D : ℕ → PMF (List Bool)}
    (hD_len : ∀ n x, x ∈ (D n).support → x.length = ℓ n)
    (hNBP : FullNextBitsPredictable D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Enc Dec : List Bool × ℕ → ProbComp (List Bool)) (p : Polynomial ℕ),
      (∀ n, 2 ≤ p.eval n) ∧ Monotone p.eval ∧
      IsPPTOn (encPair encBits encUnary) encBits Enc ∧
      IsPPTOn (encPair encBits encUnary) encBits Dec ∧
      (∀ n x, x ∈ (D n).support →
        1 - 1 / (3 * (max (ℓ n) 1 : ℝ)) ≤
          (((ProbComp.eval (Enc (x, n))).bind fun cw =>
            (ProbComp.eval (Dec (cw, n))).map fun z => decide (z = x)) true).toReal) ∧
      (∀ n x, x ∈ (D n).support →
        (∑' cw : List Bool, (ProbComp.eval (Enc (x, n)) cw).toReal * (cw.length : ℝ)) ≤
          -(1 + ε) * Real.logb 2 (D n x).toReal + Real.logb 2 ((p.eval n : ℕ) : ℝ)) := by
  classical
  -- Step 1: bound `8 * (max (ℓ n) 1).size + 10 ≤ C0 * log₂ (n + 2)`
  obtain ⟨cℓ, dℓ, hℓ_bd⟩ := hℓ.polyBounded.exists_le
  let B := max (cℓ + 1) 2
  let C0 : ℕ := 8 * (B.size + 2 * dℓ + 3) + 10
  have hL_sz_le : ∀ n, (8 * ((arithL ℓ n).size : ℝ) + 10) ≤
      (C0 : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ) := fun n => by
    have hℓn : ℓ n ≤ cℓ * (n + 1) ^ dℓ := by simpa [encUnary_apply] using hℓ_bd n
    have hL_le : arithL ℓ n ≤ (cℓ + 1) * (n + 2) ^ dℓ := by
      rw [arithL_eq]
      have h1 : 1 ≤ (n + 2) ^ dℓ := Nat.one_le_pow dℓ (n + 2) (by omega)
      have h2 : (n + 1) ^ dℓ ≤ (n + 2) ^ dℓ := Nat.pow_le_pow_left (by omega) dℓ
      rcases le_total (ℓ n) 1 with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
    have hpow_lt : arithL ℓ n < 2 ^ (B.size + dℓ * (n + 2).size) := by
      have hB : cℓ + 1 < 2 ^ B.size := lt_of_le_of_lt (le_max_left _ 2) (Nat.lt_size_self B)
      have hn : n + 2 < 2 ^ (n + 2).size := Nat.lt_size_self (n + 2)
      have hnpow : (n + 2) ^ dℓ ≤ 2 ^ (dℓ * (n + 2).size) := by
        calc (n + 2) ^ dℓ ≤ (2 ^ (n + 2).size) ^ dℓ := Nat.pow_le_pow_left hn.le dℓ
          _ = 2 ^ (dℓ * (n + 2).size) := by rw [← pow_mul, Nat.mul_comm]
      have hprod : (cℓ + 1) * (n + 2) ^ dℓ < 2 ^ B.size * 2 ^ (dℓ * (n + 2).size) :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hB (by positivity))
          (Nat.mul_le_mul_left _ hnpow)
      rw [← pow_add] at hprod
      exact lt_of_le_of_lt hL_le hprod
    have hsz_le : (arithL ℓ n).size ≤ B.size + dℓ * (n + 2).size := Nat.size_le.mpr hpow_lt
    have hnsz_log : ((n + 2).size : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) + 1 := by
      have h1 : 2 ^ ((n + 2).size - 1) ≤ n + 2 :=
        Nat.lt_size.mp (Nat.sub_lt (Nat.size_pos.mpr (by omega)) Nat.zero_lt_one)
      have h2 : ((2 ^ ((n + 2).size - 1) : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : Real.logb 2 ((2 ^ ((n + 2).size - 1) : ℕ) : ℝ) ≤
          Real.logb 2 ((n + 2 : ℕ) : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h3
      have hszp : 1 ≤ (n + 2).size := Nat.size_pos.mpr (by omega)
      have : (((n + 2).size - 1 : ℕ) : ℝ) = ((n + 2).size : ℝ) - 1 := by
        rw [Nat.cast_sub hszp]; simp
      linarith
    have hlog_ge1 : 1 ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num)
              (by exact_mod_cast (by omega : 2 ≤ n + 2))
    have hsz_real : ((arithL ℓ n).size : ℝ) ≤
      (B.size + 2 * dℓ + 3 : ℕ) * Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
      have hle_cast : ((arithL ℓ n).size : ℝ) ≤ (B.size : ℝ) + (dℓ : ℝ) * ((n + 2).size : ℝ) := by
        exact_mod_cast hsz_le
      have h4 : (B.size : ℝ) ≤ (B.size : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ) :=
        le_mul_of_one_le_right (by positivity) hlog_ge1
      have h5 : (dℓ : ℝ) * ((n + 2).size : ℝ) ≤
          (dℓ : ℝ) * (Real.logb 2 ((n + 2 : ℕ) : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hnsz_log (by positivity)
      have h6 : (dℓ : ℝ) ≤ (dℓ : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ) :=
        le_mul_of_one_le_right (by positivity) hlog_ge1
      have hcast : ((B.size + 2 * dℓ + 3 : ℕ) : ℝ) = (B.size : ℝ) + 2 * (dℓ : ℝ) + 3 := by
        push_cast; ring
      rw [hcast]
      nlinarith
    have h10 : (10 : ℝ) ≤ 10 * Real.logb 2 ((n + 2 : ℕ) : ℝ) := by linarith
    have hC0 : (C0 : ℝ) = 8 * ((B.size + 2 * dℓ + 3 : ℕ) : ℝ) + 10 := by
      dsimp only [C0]; push_cast; ring
    rw [hC0]
    linarith
  -- Step 2: choose `k := Nat.ceil (C0 / ε) + 2` and `q(n) := (n + 2)^k`
  let k : ℕ := Nat.ceil ((C0 : ℝ) / ε) + 2
  have hk_ge2 : 2 ≤ k := by omega
  have hC0_le_kε : (C0 : ℝ) ≤ (k : ℝ) * ε := by
    have h1 : (C0 : ℝ) / ε ≤ (Nat.ceil ((C0 : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((C0 : ℝ) / ε) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil ((C0 : ℝ) / ε) ≤ k)
    exact (div_le_iff₀ hε).mp (h1.trans h2)
  let q : Polynomial ℕ := (Polynomial.X + Polynomial.C 2) ^ k
  have hq_pos : ∀ n, 0 < q.eval n := fun n => by simp [q]
  let qBig : ℕ → ℕ := arithQP ℓ (fun m => q.eval m)
  have hL_ppt : ComputableInPolyTime (arithL ℓ) encUnary encUnary := by
    have hL_eq : arithL ℓ = fun n => max (ℓ n) 1 := funext (arithL_eq ℓ)
    rw [hL_eq]
    exact ComputableInPolyTime.unary_max.comp (hℓ.prod (ComputableInPolyTime.const 1))
  have hqBig_ppt : ComputableInPolyTime qBig encUnary encUnary := by
    have hqBig_eq :
        qBig = fun n => 64 * arithL ℓ n * (6 * arithL ℓ n * q.eval n + 2) ^ 3 :=
      funext fun n => by dsimp only [qBig]; rw [arithQP_eq, arithQ'_eq]
    rw [hqBig_eq]
    have hQ' : ComputableInPolyTime (fun n => 6 * arithL ℓ n * q.eval n + 2) encUnary encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 6) hL_ppt)
          (ComputableInPolyTime.unary_eval q))
        (ComputableInPolyTime.const 2)
    exact ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 64) hL_ppt)
      ((ComputableInPolyTime.unary_pow 3).comp hQ')
  obtain ⟨cQ, dQ, hqBig_bd⟩ := hqBig_ppt.polyBounded.exists_le
  let pReq : Polynomial ℕ := Polynomial.C cQ * (Polynomial.X + Polynomial.C 1) ^ dQ + Polynomial.C 1
  have hpReq_ge : ∀ n, qBig n ≤ pReq.eval n := fun n => by
    have h1 : qBig n ≤ cQ * (n + 1) ^ dQ := by simpa [encUnary_apply] using hqBig_bd n
    simp only [pReq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hpReq_pos : ∀ n, 0 < pReq.eval n := fun n => by
    have h1 := hpReq_ge n
    have h2 : 0 < qBig n := by
      dsimp only [qBig]; rw [arithQP_eq, arithQ'_eq]; have := arithL_pos ℓ n; have := hq_pos n
      positivity
    omega
  have hNBP_req : NextBitsPredictable D (fun n => (D n).support) qBig := by
    rcases hNBP pReq hpReq_pos with ⟨P, hP_ppt, hP_acc⟩
    refine ⟨P, hP_ppt, fun n x hxS hxD i hi b => ?_⟩
    have hpos_qBig : (0 : ℝ) < (qBig n : ℝ) := by
      have : 0 < qBig n := by
        dsimp only [qBig]; rw [arithQP_eq, arithQ'_eq]; have := arithL_pos ℓ n; have := hq_pos n
        positivity
      exact_mod_cast this
    have hinv : 1 / ((pReq.eval n : ℕ) : ℝ) ≤ 1 / (qBig n : ℝ) :=
      one_div_le_one_div_of_le hpos_qBig (by exact_mod_cast hpReq_ge n)
    refine (by linarith : 1 - 1 / (qBig n : ℝ) ≤ 1 - 1 / ((pReq.eval n : ℕ) : ℝ)).trans ?_
    refine (hP_acc n x hxS hxD i hi b).trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
    refine PMF.map_true_mono _ fun v _ hv => ?_
    simp only [decide_eq_true_eq] at hv ⊢
    exact hv.trans hinv
  obtain ⟨Enc₀, Dec₀, _, _, _, hEnc₀_ppt, hDec₀_ppt, _, _, _, hcap, hspec⟩ :=
    lemma_arithmeticEncoding hℓ hD_len (ComputableInPolyTime.unary_eval q) hq_pos hNBP_req
  let Enc : List Bool × ℕ → ProbComp (List Bool) := fun a => Enc₀ (a, 0)
  let Dec : List Bool × ℕ → ProbComp (List Bool) := fun a => Dec₀ ((a.2, a.1), [])
  have hEnc_ppt : IsPPTOn (encPair encBits encUnary) encBits Enc :=
    hEnc₀_ppt.preprocess ((ComputableInPolyTime.id').prod (ComputableInPolyTime.const 0))
  have hDec_ppt : IsPPTOn (encPair encBits encUnary) encBits Dec :=
    hDec₀_ppt.preprocess
      ((((ComputableInPolyTime.snd encBits encUnary).prod
        (ComputableInPolyTime.fst encBits encUnary))).prod (ComputableInPolyTime.const []))
  obtain ⟨pLog, hpLog_ge2, _, hpLog_spec⟩ := exists_poly_logb_ge_arithOverhead hℓ q 8
  let p : Polynomial ℕ := pLog * Polynomial.C 4
  refine ⟨Enc, Dec, p, fun n => by have := hpLog_ge2 n; simp [p]; omega,
    fun a b hab => p.monotone_eval hab, hEnc_ppt, hDec_ppt, fun n x hxD => ?_, fun n x hxD => ?_⟩
  · -- Decoding error ≤ 1 / (3 * max (ℓ n) 1)
    obtain ⟨hjoint, _, _, _, _⟩ := hspec n x hxD hxD 0 (Nat.zero_le (ℓ n))
    have hq_ge4 : 4 ≤ q.eval n := by
      have : 2 ^ 2 ≤ (n + 2) ^ k := by
        calc 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk_ge2
          _ ≤ (n + 2) ^ k := Nat.pow_le_pow_left (by omega) k
      simp only [q, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
    have h3_le : 3 * max (ℓ n) 1 ≤ arithL ℓ n * q.eval n := by
      rw [arithL_eq]
      exact (Nat.mul_le_mul_right (max (ℓ n) 1) (by omega : 3 ≤ q.eval n)).trans_eq (mul_comm _ _)
    have hinv : 1 / ((arithL ℓ n * q.eval n : ℕ) : ℝ) ≤ 1 / (3 * (max (ℓ n) 1 : ℝ)) :=
      one_div_le_one_div_of_le (by have := arithL_pos ℓ n; rw [arithL_eq] at this; positivity)
        (by exact_mod_cast h3_le)
    have hdrop : x.drop 0 = x := rfl
    have htake : x.take 0 = [] := rfl
    rw [hdrop, htake] at hjoint
    linarith
  · -- Expected encoding length `≤ -(1 + ε) * log₂ D_n(x) + log₂ p(n)`
    have hxlen : x.length = ℓ n := hD_len n x hxD
    obtain ⟨_, hlen_dec, _, _, _⟩ := hspec n x hxD hxD 0 (Nat.zero_le (ℓ n))
    have hnil : prefixCondProb (D n) (x.drop 0) (x.take 0) = (D n x).toReal := by
      simpa using prefixCondProb_nil_eq_apply (hD_len n) hxlen
    have hlight_bound :
        (lightCountRange (D n) (1 / ((q.eval n : ℕ) : ℝ)) x 0 (ℓ n) : ℝ) *
          (8 * ((arithL ℓ n).size : ℝ) + 10) ≤
        ε * (-Real.logb 2 (D n x).toReal) := by
      have hq_eq : q.eval n = (n + 2) ^ k := by
        simp [q, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
      have hlight_mul := lightCountRange_mul_logb_le (hD_len n) hxD (by omega : 1 ≤ k) n
      rw [← hq_eq] at hlight_mul
      have hL1 := hL_sz_le n
      have hl_nn : (0 : ℝ) ≤ lightCountRange (D n) (1 / ((q.eval n : ℕ) : ℝ)) x 0 (ℓ n) :=
        Nat.cast_nonneg _
      have hlog_pos : 0 < Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
          calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
            _ ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) :=
                Real.logb_le_logb_of_le (by norm_num) (by norm_num)
                  (by exact_mod_cast (by omega : 2 ≤ n + 2))
        linarith
      calc (lightCountRange (D n) (1 / ((q.eval n : ℕ) : ℝ)) x 0 (ℓ n) : ℝ) *
              (8 * ((arithL ℓ n).size : ℝ) + 10)
          ≤ (lightCountRange (D n) (1 / ((q.eval n : ℕ) : ℝ)) x 0 (ℓ n) : ℝ) *
              ((C0 : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hL1 hl_nn
        _ ≤ (lightCountRange (D n) (1 / ((q.eval n : ℕ) : ℝ)) x 0 (ℓ n) : ℝ) *
              (((k : ℝ) * ε) * Real.logb 2 ((n + 2 : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hC0_le_kε hlog_pos.le) hl_nn
        _ = ε * ((lightCountRange (D n) (1 / ((q.eval n : ℕ) : ℝ)) x 0 (ℓ n) : ℝ) *
              ((k : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ))) := by ring
        _ ≤ ε * (-Real.logb 2 (D n x).toReal) :=
            mul_le_mul_of_nonneg_left hlight_mul hε.le
    have hover_log :
        2 * ((2 * arithL ℓ n * arithQ' ℓ (fun m => q.eval m) n).size : ℝ) +
          2 * ((arithL ℓ n).size : ℝ) + 8 ≤
        Real.logb 2 ((pLog.eval n : ℕ) : ℝ) := by
      have h1 := hpLog_spec n
      have : (0 : ℝ) ≤ 2 * (n.size : ℝ) := by positivity
      rw [arithL_eq] at *
      dsimp only at *
      rw [Nat.cast_ofNat] at h1
      linarith
    let target : ℝ := -(1 + ε) * Real.logb 2 (D n x).toReal + Real.logb 2 ((pLog.eval n : ℕ) : ℝ)
    have htarget_nn : 0 ≤ target := by
      have hD_pos : 0 < (D n x).toReal :=
        ENNReal.toReal_pos (Function.mem_support.mp hxD) (PMF.apply_ne_top _ _)
      have hD_le1 : (D n x).toReal ≤ 1 := PMF.toReal_apply_le_one _ _
      have h1 : 0 ≤ -Real.logb 2 (D n x).toReal :=
        neg_nonneg.mpr (Real.logb_nonpos (by norm_num) hD_pos.le hD_le1)
      have h2 : 1 ≤ Real.logb 2 ((pLog.eval n : ℕ) : ℝ) := by
        have hle : (2 : ℝ) ≤ (pLog.eval n : ℕ) := by exact_mod_cast hpLog_ge2 n
        calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
          _ ≤ Real.logb 2 ((pLog.eval n : ℕ) : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) hle
      dsimp only [target]
      nlinarith
    let P_cw : List Bool → Bool := fun cw => decide ((cw.length : ℝ) ≤ target)
    have hP_prob : 1 - 1 / ((arithL ℓ n * q.eval n : ℕ) : ℝ) ≤
        (((ProbComp.eval (Enc (x, n))).map P_cw) true).toReal := by
      refine hlen_dec.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
      refine PMF.map_true_mono _ fun cw _ hcw => ?_
      simp only [decide_eq_true_eq, P_cw] at hcw ⊢
      rw [hnil] at hcw
      have hbd1 : (cw.length : ℝ) ≤ target := by
        have hcw1 := hcw.1
        rw [arithL_eq] at hcw1 hover_log hlight_bound
        dsimp only [target]
        have hexp : -(1 + ε) * Real.logb 2 (D n x).toReal =
            -Real.logb 2 (D n x).toReal + ε * (-Real.logb 2 (D n x).toReal) := by ring
        rw [hexp]
        linarith
      exact hbd1
    have htail := tsum_mul_le_add_tail (ProbComp.eval (Enc (x, n))) P_cw
      (fun cw => (cw.length : ℝ)) target ((ℓ n + 1 : ℕ) : ℝ) htarget_nn
      (fun cw _ => by positivity)
      (fun cw hcw => by exact_mod_cast hcap n x 0 cw hxlen hcw)
      (fun cw _ hgood => of_decide_eq_true hgood)
    have hrem : (1 - (((ProbComp.eval (Enc (x, n))).map P_cw) true).toReal) *
        ((ℓ n + 1 : ℕ) : ℝ) ≤ 2 := by
      have hq_ge4 : 4 ≤ q.eval n := by
        have : 2 ^ 2 ≤ (n + 2) ^ k := by
          calc 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk_ge2
            _ ≤ (n + 2) ^ k := Nat.pow_le_pow_left (by omega) k
        simp only [q, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C]
        omega
      have hℓ1_le : ℓ n + 1 ≤ 2 * arithL ℓ n := by
        rw [arithL_eq]
        have := le_arithL ℓ n
        have := arithL_pos ℓ n
        omega
      have hden_ge : ℓ n + 1 ≤ arithL ℓ n * q.eval n := by nlinarith
      have hinv : 1 / ((arithL ℓ n * q.eval n : ℕ) : ℝ) ≤ 1 / ((ℓ n + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hden_ge)
      have h1 : 1 - (((ProbComp.eval (Enc (x, n))).map P_cw) true).toReal ≤
          1 / ((ℓ n + 1 : ℕ) : ℝ) := by linarith
      calc (1 - (((ProbComp.eval (Enc (x, n))).map P_cw) true).toReal) * ((ℓ n + 1 : ℕ) : ℝ)
          ≤ (1 / ((ℓ n + 1 : ℕ) : ℝ)) * ((ℓ n + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 1 := by field_simp
        _ ≤ 2 := by norm_num
    have hlog_add : Real.logb 2 ((pLog.eval n : ℕ) : ℝ) + 2 =
        Real.logb 2 ((p.eval n : ℕ) : ℝ) := by
      have hpos1 : (0 : ℝ) < (pLog.eval n : ℕ) := by
        have := hpLog_ge2 n; exact_mod_cast (by omega : 0 < pLog.eval n)
      have hpe : ((p.eval n : ℕ) : ℝ) = ((pLog.eval n : ℕ) : ℝ) * 4 := by
        simp [p, Polynomial.eval_mul, Nat.cast_mul, Nat.cast_ofNat]
      rw [hpe, Real.logb_mul hpos1.ne' (by norm_num)]
      have hlog4 : Real.logb 2 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        norm_num
      linarith
    linarith

/-- **Theorem (`t:almost-opt-wst-coding`, `sec_codingthm.tex:362`)**:
If `D = {D_n}` over `{0, 1}^n` is next-bits-predictable on its full support with arbitrary
polynomial error parameter (`FullNextBitsPredictable D`), then for every `ε > 0`, there exists a
monotone polynomial `p ≥ 2` such that for every `n` and every `x ∈ supp(D_n)`,
`rK^{p(n)}(x) ≤ -(1 + ε) * log₂ D_n(x) + log₂ p(n)`. -/
theorem thm_almostOptWstCoding {D : ℕ → PMF (List Bool)}
    (hD_len : ∀ n x, x ∈ (D n).support → x.length = n)
    (hNBP : FullNextBitsPredictable D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℕ, (∀ n, 2 ≤ p.eval n) ∧ Monotone p.eval ∧
      ∀ n x, x ∈ (D n).support →
        rk (p.eval n) x ≠ ⊤ ∧
        ((rk (p.eval n) x).toNat : ℝ) ≤
          -(1 + ε) * Real.logb 2 (D n x).toReal + Real.logb 2 ((p.eval n : ℕ) : ℝ) := by
  classical
  have hid_ppt : ComputableInPolyTime (fun n : ℕ => n) encUnary encUnary := ComputableInPolyTime.id'
  let C0 : ℕ := 8 * (2 + 1 + 3) + 10
  have hL_sz_le : ∀ n, (8 * ((arithL (fun n => n) n).size : ℝ) + 10) ≤
      (C0 : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ) := fun n => by
    have hnsz_log : ((n + 2).size : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) + 1 := by
      have h1 : 2 ^ ((n + 2).size - 1) ≤ n + 2 :=
        Nat.lt_size.mp (Nat.sub_lt (Nat.size_pos.mpr (by omega)) Nat.zero_lt_one)
      have h2 : ((2 ^ ((n + 2).size - 1) : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : Real.logb 2 ((2 ^ ((n + 2).size - 1) : ℕ) : ℝ) ≤
          Real.logb 2 ((n + 2 : ℕ) : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h3
      have hszp : 1 ≤ (n + 2).size := Nat.size_pos.mpr (by omega)
      have : (((n + 2).size - 1 : ℕ) : ℝ) = ((n + 2).size : ℝ) - 1 := by
        rw [Nat.cast_sub hszp]; simp
      linarith
    have hlog_ge1 : 1 ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num)
              (by exact_mod_cast (by omega : 2 ≤ n + 2))
    have hL_sz : (arithL (fun n => n) n).size ≤ (n + 2).size := by
      rw [arithL_eq]
      exact Nat.size_le_size (max_le (by omega) (by omega))
    have hsz_real : ((arithL (fun n => n) n).size : ℝ) ≤
      (2 : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
      have h1 : ((arithL (fun n => n) n).size : ℝ) ≤ ((n + 2).size : ℝ) := by exact_mod_cast hL_sz
      linarith
    have hC0 : (C0 : ℝ) = 58 := by norm_num [C0]
    rw [hC0]
    nlinarith
  let k : ℕ := Nat.ceil ((C0 : ℝ) / ε) + 2
  have hk_ge2 : 2 ≤ k := by omega
  have hC0_le_kε : (C0 : ℝ) ≤ (k : ℝ) * ε := by
    have h1 : (C0 : ℝ) / ε ≤ (Nat.ceil ((C0 : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((C0 : ℝ) / ε) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil ((C0 : ℝ) / ε) ≤ k)
    exact (div_le_iff₀ hε).mp (h1.trans h2)
  let q : Polynomial ℕ := (Polynomial.X + Polynomial.C 2) ^ k
  have hq_pos : ∀ n, 0 < q.eval n := fun n => by simp [q]
  obtain ⟨pReq, hpReq_pos, hp_nbp⟩ := thm_nbpToCoding hid_ppt hD_len hq_pos
  obtain ⟨p₁, _, C₁, _, hp₁_ge, hp₁_mono, hspec⟩ := hp_nbp (hNBP pReq hpReq_pos)
  obtain ⟨pLog, hpLog_ge2, _, hpLog_spec⟩ := exists_poly_logb_ge_arithOverhead hid_ppt q C₁
  let p : Polynomial ℕ := p₁ + pLog
  refine ⟨p, fun n => by have := hpLog_ge2 n; simp [p]; omega,
    fun a b hab => p.monotone_eval hab, fun n x hxD => ?_⟩
  have hxlen : x.length = n := hD_len n x hxD
  obtain ⟨hrk_ne₀, hrk_le₀, _⟩ := hspec n x hxD hxD 0 (Nat.zero_le n)
  simp only [List.drop_zero, List.take_zero] at hrk_ne₀ hrk_le₀
  change rk (p₁.eval n) x ≠ ⊤ at hrk_ne₀
  change ((rk (p₁.eval n) x).toNat : ℝ) ≤ _ at hrk_le₀
  have hp_ge_p₁ : p₁.eval n ≤ p.eval n := by simp [p]
  have hrk_mono : rk (p.eval n) x ≤ rk (p₁.eval n) x :=
    condRKAt_anti_time (2 / 3) x [] hp_ge_p₁
  have hrk_ne : rk (p.eval n) x ≠ ⊤ := ne_top_of_le_ne_top hrk_ne₀ hrk_mono
  have hrk_toNat : ((rk (p.eval n) x).toNat : ℝ) ≤ ((rk (p₁.eval n) x).toNat : ℝ) := by
    have h1 : (rk (p.eval n) x).toNat ≤ (rk (p₁.eval n) x).toNat := by
      rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hrk_ne, ENat.natCast_toNat hrk_ne₀]
      exact hrk_mono
    exact_mod_cast h1
  have hnil : prefixCondProb (D n) x [] = (D n x).toReal :=
    prefixCondProb_nil_eq_apply (hD_len n) hxlen
  have hq_eq : q.eval n = (n + 2) ^ k := by
    simp [q, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
  have hlight_mul := lightCountRange_mul_logb_le (hD_len n) hxD (by omega : 1 ≤ k) n
  rw [← hq_eq] at hlight_mul
  have hl_nn : (0 : ℝ) ≤ lightCountRange (D n) (1 / ((q.eval n : ℕ) : ℝ)) x 0 n :=
    Nat.cast_nonneg _
  have hlog_pos : 0 < Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num)
              (by exact_mod_cast (by omega : 2 ≤ n + 2))
    linarith
  have hlight_bound :
      (lightCountRange (D n) (1 / ((q.eval n : ℕ) : ℝ)) x 0 n : ℝ) *
        (8 * ((max n 1).size : ℝ) + 10) ≤
      ε * (-Real.logb 2 (D n x).toReal) := by
    calc (lightCountRange (D n) (1 / ((q.eval n : ℕ) : ℝ)) x 0 n : ℝ) *
            (8 * ((max n 1).size : ℝ) + 10)
        ≤ (lightCountRange (D n) (1 / ((q.eval n : ℕ) : ℝ)) x 0 n : ℝ) *
            ((C0 : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (hL_sz_le n) hl_nn
      _ ≤ (lightCountRange (D n) (1 / ((q.eval n : ℕ) : ℝ)) x 0 n : ℝ) *
            (((k : ℝ) * ε) * Real.logb 2 ((n + 2 : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hC0_le_kε hlog_pos.le) hl_nn
      _ = ε * ((lightCountRange (D n) (1 / ((q.eval n : ℕ) : ℝ)) x 0 n : ℝ) *
            ((k : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ))) := by ring
      _ ≤ ε * (-Real.logb 2 (D n x).toReal) :=
          mul_le_mul_of_nonneg_left hlight_mul hε.le
  have hlog_mono : Real.logb 2 ((pLog.eval n : ℕ) : ℝ) ≤ Real.logb 2 ((p.eval n : ℕ) : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num)
      (by exact_mod_cast (by have := hpLog_ge2 n; omega : 0 < pLog.eval n))
      (by exact_mod_cast (by simp [p] : pLog.eval n ≤ p.eval n))
  have hover := hpLog_spec n
  rw [hnil] at hrk_le₀
  refine ⟨hrk_ne, ?_⟩
  have hexp : -(1 + ε) * Real.logb 2 (D n x).toReal =
      -Real.logb 2 (D n x).toReal + ε * (-Real.logb 2 (D n x).toReal) := by ring
  rw [hexp]
  linarith

end Papers.arxiv_2409_12744
