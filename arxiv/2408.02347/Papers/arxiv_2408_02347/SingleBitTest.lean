module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Adar, Eldar Fischer, Amit Levi,
   "Improved Bounds for High-Dimensional Equivalence and Product Testing using Subcube Queries",
   arXiv:2408.02347, https://arxiv.org/abs/2408.02347. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02347.Defs
public import Papers.arxiv_2408_02347.Divergences

import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PoissonBinomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Bit Chi-Square Testing (Subsection 4.2 and Algorithm 2)

This module proves the binomial Chernoff helper lemmas and constructs the explicit single-bit
`χ²`-test from Section 4 / Subsection 4.2 and Appendix Algorithm 2 of `arXiv:2408.02347`:

- `chiSquare_helper_1`: Lemma `lemma:chi-square-helper-1` (`main.tex:527`), with the factor `N`
  restored in the exponent (plus `chiSquare_helper_literal_counterexample` at `N = 0` for the
  missing-`N` typo in `main.tex:530, 560`).
- `chiSquare_helper_2`: Lemma `lemma:chi-square-helper-2` (`main.tex:557`), with `N` in the
  exponent.
- `chiSquare_helper_3`: Lemma `lemma:chi-square-helper-3` (`main.tex:577`).
- `singleBitChiSqProg`, `singleBitChiSqTest`: explicit `ProbOracleComp` realization of Algorithm 2
  (`alg:chi-square-single`, `main.tex:940`) and Lemma `lemma:single-bit-chi-square-test`
  (`main.tex:378, 591-604`), with worst-case query bound `128 * ⌈24 / ε⌉` (`O(1 / ε)`).
-/

public section

namespace Papers.arxiv_2408_02347

open Cslib
open scoped ENNReal

/-! ### Multiplicative Chernoff bounds for `Bin(N, p)` -/

/-- The binomial distribution `Bin(N, p)` as the sum of `N` independent `Ber(p)` bits. -/
noncomputable def binomialPMF (N : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : PMF ℕ :=
  Cslib.Probability.PMF.poissonBinomial (List.replicate N ⟨p, hp⟩)

/-- Pointwise mass formula for `binomialPMF`. -/
theorem binomialPMF_apply_toReal (N k : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (binomialPMF N p hp k).toReal = (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) :=
  Cslib.Probability.PMF.poissonBinomial_replicate_apply_toReal N k ⟨p, hp⟩

/-- `binomialPMF N p hp` is supported on `{0, ..., N}`. -/
theorem binomialPMF_eq_zero_of_lt (N : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) {k : ℕ}
    (hk : N < k) : binomialPMF N p hp k = 0 := by
  simpa [binomialPMF] using
    Cslib.Probability.PMF.poissonBinomial_eq_zero_of_lt (ps := List.replicate N ⟨p, hp⟩)
      (by simpa using hk)

/-- Event probability under `binomialPMF` as a finite sum over `Finset.range (N + 1)`. -/
theorem binomialPMF_toOuterMeasure_toReal (N : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (E : Set ℕ) [DecidablePred (· ∈ E)] :
    ((binomialPMF N p hp).toOuterMeasure E).toReal =
      ∑ k ∈ Finset.range (N + 1) with k ∈ E, (binomialPMF N p hp k).toReal := by
  classical
  have htsum : (binomialPMF N p hp).toOuterMeasure E =
      ∑ k ∈ Finset.range (N + 1), if k ∈ E then binomialPMF N p hp k else 0 := by
    rw [PMF.toOuterMeasure_apply]
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · refine Finset.sum_congr rfl fun k _ => by simp [Set.indicator_apply]
    · intro k hk
      have hgt : N < k := by
        simp only [Finset.mem_range] at hk
        omega
      rw [Set.indicator_apply]
      split_ifs
      · exact binomialPMF_eq_zero_of_lt N p hp hgt
      · rfl
  rw [htsum, ENNReal.toReal_sum (fun k _ => by split_ifs <;> simp [PMF.apply_ne_top]),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

private theorem binomial_mgf (N : ℕ) (p t : ℝ) :
    ∑ k ∈ Finset.range (N + 1),
        (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) * Real.exp (t * (k : ℝ)) =
      (1 - p + p * Real.exp t) ^ N := by
  have h := add_pow (p * Real.exp t) (1 - p) N
  rw [add_comm (1 - p) (p * Real.exp t), h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  have hcomm : (k : ℝ) * t = t * (k : ℝ) := mul_comm _ _
  rw [hcomm]
  ring

private theorem binomial_chernoff_upper_mgf (N : ℕ) {p a t : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ht : 0 ≤ t) :
    ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => a ≤ (k : ℝ)),
        (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) ≤
      Real.exp (-t * a + p * (N : ℝ) * (Real.exp t - 1)) := by
  have h1 :
      Real.exp (t * a) *
        ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => a ≤ (k : ℝ)),
          (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) ≤
      ∑ k ∈ Finset.range (N + 1),
        (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) * Real.exp (t * (k : ℝ)) := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => a ≤ (k : ℝ)),
            Real.exp (t * a) * ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k))
        ≤ ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => a ≤ (k : ℝ)),
            (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) * Real.exp (t * (k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [Finset.mem_filter] at hk
          have hprob : 0 ≤ (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) := by
            have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
            have hp0 : 0 ≤ p := hp.1
            positivity
          have hexp : Real.exp (t * a) ≤ Real.exp (t * (k : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk.2 ht)
          nlinarith
      _ ≤ ∑ k ∈ Finset.range (N + 1),
            (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) * Real.exp (t * (k : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => ?_
          have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
          have hp0 : 0 ≤ p := hp.1
          positivity
  rw [binomial_mgf] at h1
  have hbase : 1 - p + p * Real.exp t ≤ Real.exp (p * (Real.exp t - 1)) := by
    have := Real.add_one_le_exp (p * (Real.exp t - 1))
    linarith
  have hbase_nn : 0 ≤ 1 - p + p * Real.exp t := by
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
    have hp0 : 0 ≤ p := hp.1
    positivity
  have hpow : (1 - p + p * Real.exp t) ^ N ≤ Real.exp (p * (N : ℝ) * (Real.exp t - 1)) := by
    calc (1 - p + p * Real.exp t) ^ N
        ≤ (Real.exp (p * (Real.exp t - 1))) ^ N := pow_le_pow_left₀ hbase_nn hbase N
      _ = Real.exp ((N : ℝ) * (p * (Real.exp t - 1))) := (Real.exp_nat_mul _ N).symm
      _ = Real.exp (p * (N : ℝ) * (Real.exp t - 1)) := by ring_nf
  have hcomb : Real.exp (t * a) *
      ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => a ≤ (k : ℝ)),
        (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) ≤
      Real.exp (p * (N : ℝ) * (Real.exp t - 1)) := le_trans h1 hpow
  have hexp_pos : 0 < Real.exp (t * a) := Real.exp_pos _
  calc ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => a ≤ (k : ℝ)),
          (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)
      ≤ Real.exp (p * (N : ℝ) * (Real.exp t - 1)) / Real.exp (t * a) :=
        (le_div_iff₀' hexp_pos).mpr hcomb
    _ = Real.exp (-t * a + p * (N : ℝ) * (Real.exp t - 1)) := by
        rw [← Real.exp_sub]; ring_nf

private theorem binomial_chernoff_lower_mgf (N : ℕ) {q a t : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (ht : 0 ≤ t) :
    ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => (k : ℝ) ≤ a),
        (N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k) ≤
      Real.exp (t * a + q * (N : ℝ) * (Real.exp (-t) - 1)) := by
  have h1 :
      Real.exp (-t * a) *
        ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => (k : ℝ) ≤ a),
          (N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k) ≤
      ∑ k ∈ Finset.range (N + 1),
        (N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k) * Real.exp (-t * (k : ℝ)) := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => (k : ℝ) ≤ a),
            Real.exp (-t * a) * ((N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k))
        ≤ ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => (k : ℝ) ≤ a),
            (N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k) * Real.exp (-t * (k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [Finset.mem_filter] at hk
          have hprob : 0 ≤ (N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k) := by
            have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
            have hq0 : 0 ≤ q := hq.1
            positivity
          have hexp : Real.exp (-t * a) ≤ Real.exp (-t * (k : ℝ)) :=
            Real.exp_le_exp.mpr (by nlinarith [hk.2])
          nlinarith
      _ ≤ ∑ k ∈ Finset.range (N + 1),
            (N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k) * Real.exp (-t * (k : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => ?_
          have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
          have hq0 : 0 ≤ q := hq.1
          positivity
  rw [binomial_mgf] at h1
  have hbase : 1 - q + q * Real.exp (-t) ≤ Real.exp (q * (Real.exp (-t) - 1)) := by
    have := Real.add_one_le_exp (q * (Real.exp (-t) - 1))
    linarith
  have hbase_nn : 0 ≤ 1 - q + q * Real.exp (-t) := by
    have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
    have hq0 : 0 ≤ q := hq.1
    positivity
  have hpow : (1 - q + q * Real.exp (-t)) ^ N ≤ Real.exp (q * (N : ℝ) * (Real.exp (-t) - 1)) := by
    calc (1 - q + q * Real.exp (-t)) ^ N
        ≤ (Real.exp (q * (Real.exp (-t) - 1))) ^ N := pow_le_pow_left₀ hbase_nn hbase N
      _ = Real.exp ((N : ℝ) * (q * (Real.exp (-t) - 1))) := (Real.exp_nat_mul _ N).symm
      _ = Real.exp (q * (N : ℝ) * (Real.exp (-t) - 1)) := by ring_nf
  have hcomb := le_trans h1 hpow
  have hexp_pos : 0 < Real.exp (-t * a) := Real.exp_pos _
  calc ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => (k : ℝ) ≤ a),
          (N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k)
      ≤ Real.exp (q * (N : ℝ) * (Real.exp (-t) - 1)) / Real.exp (-t * a) :=
        (le_div_iff₀' hexp_pos).mpr hcomb
    _ = Real.exp (t * a + q * (N : ℝ) * (Real.exp (-t) - 1)) := by
        rw [← Real.exp_sub]; ring_nf

private theorem chernoff_upper_small_exp {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    γ - (1 + γ) * Real.log (1 + γ) ≤ -(γ ^ 2 / 3) := by
  let g : ℝ → ℝ := fun x => (1 + x) * Real.log (1 + x) - x - x ^ 2 / 3
  let g' : ℝ → ℝ := fun x => Real.log (1 + x) - 2 * x / 3
  have hderiv_g : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' x) x := by
    intro x hx
    have hpos : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
    have h1x : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by simpa using (hasDerivAt_id x).const_add 1
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      simpa [one_div] using h1x.log hpos
    have hmul : HasDerivAt (fun y : ℝ => (1 + y) * Real.log (1 + y))
        (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x))) x := h1x.mul hlog
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 3) (2 * x / 3) x := by
      have h2 := (hasDerivAt_pow 2 x).div_const 3
      convert h2 using 1
      ring
    have hcomb := (hmul.sub (hasDerivAt_id x)).sub hsq
    have hval : 1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) - 1 - 2 * x / 3 = g' x := by
      simp only [g']; field_simp [hpos]; ring
    rw [hval] at hcomb
    exact hcomb
  have hg'_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g' x := by
    intro x hx
    have hderiv_g' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (1 / (1 + y) - 2 / 3) y := by
      intro y hy
      have hpos : (1 + y : ℝ) ≠ 0 := by linarith [hy.1]
      have h1y : HasDerivAt (fun z : ℝ => 1 + z) 1 y := by
        simpa using (hasDerivAt_id y).const_add 1
      have hlog : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + y)) y := by
        simpa [one_div] using h1y.log hpos
      have hlin : HasDerivAt (fun z : ℝ => 2 * z / 3) (2 / 3) y := by
        have h2 : HasDerivAt (fun z : ℝ => 2 * z / 3) (2 * 1 / 3) y :=
          ((hasDerivAt_id y).const_mul (2 : ℝ)).div_const 3
        rwa [mul_one] at h2
      exact hlog.sub hlin
    by_cases hhalf : x ≤ 1 / 2
    · have hmono : MonotoneOn g' (Set.Icc 0 (1 / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
        · exact fun y hy => (hderiv_g' y ⟨hy.1, by linarith [hy.2]⟩).continuousAt.continuousWithinAt
        · intro y hy
          rw [interior_Icc] at hy
          exact (hderiv_g' y ⟨le_of_lt hy.1,
            by linarith [hy.2]⟩).differentiableAt.differentiableWithinAt
        · intro y hy
          rw [interior_Icc] at hy
          rw [(hderiv_g' y ⟨le_of_lt hy.1, by linarith [hy.2]⟩).deriv]
          rw [sub_nonneg, div_le_div_iff₀ (by norm_num) (by linarith [hy.1])]
          linarith [hy.2]
      have h0le := hmono ⟨le_rfl, by norm_num⟩ ⟨hx.1, hhalf⟩ hx.1
      simpa [g'] using h0le
    · push Not at hhalf
      have hanti : AntitoneOn g' (Set.Icc (1 / 2) 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1) ?_ ?_ ?_
        · exact fun y hy => (hderiv_g' y ⟨by linarith [hy.1], hy.2⟩).continuousAt.continuousWithinAt
        · intro y hy
          rw [interior_Icc] at hy
          exact (hderiv_g' y ⟨by linarith [hy.1],
            le_of_lt hy.2⟩).differentiableAt.differentiableWithinAt
        · intro y hy
          rw [interior_Icc] at hy
          rw [(hderiv_g' y ⟨by linarith [hy.1], le_of_lt hy.2⟩).deriv]
          rw [sub_nonpos, div_le_div_iff₀ (by linarith [hy.1]) (by norm_num)]
          linarith [hy.1]
      have hle1 := hanti ⟨le_of_lt hhalf, hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2
      have hg'1 : 0 ≤ g' 1 := by
        simp only [g']
        have hlog2 := Real.log_two_gt_d9
        norm_num at hlog2 ⊢
        linarith
      exact le_trans hg'1 hle1
  have hmono_g : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun y hy => (hderiv_g y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (hderiv_g y ⟨le_of_lt hy.1, le_of_lt hy.2⟩).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(hderiv_g y ⟨le_of_lt hy.1, le_of_lt hy.2⟩).deriv]
      exact hg'_nonneg y ⟨le_of_lt hy.1, le_of_lt hy.2⟩
  have h0le := hmono_g ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0
  simp only [g, add_zero, Real.log_one, mul_zero, sub_zero, zero_pow two_ne_zero, zero_div] at h0le
  linarith

private theorem chernoff_upper_large_exp {γ : ℝ} (h1 : 1 ≤ γ) :
    γ - (1 + γ) * Real.log (1 + γ) ≤ -(γ / 3) := by
  let h : ℝ → ℝ := fun x => (1 + x) * Real.log (1 + x) - 4 * x / 3
  have hderiv : ∀ x ∈ Set.Ici (1 : ℝ), HasDerivAt h (Real.log (1 + x) - 1 / 3) x := by
    intro x hx
    have hpos : (1 + x : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have h1x : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by simpa using (hasDerivAt_id x).const_add 1
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      simpa [one_div] using h1x.log hpos
    have hmul : HasDerivAt (fun y : ℝ => (1 + y) * Real.log (1 + y))
        (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x))) x := h1x.mul hlog
    have hlin : HasDerivAt (fun y : ℝ => 4 * y / 3) (4 / 3) x := by
      have h4 : HasDerivAt (fun y : ℝ => 4 * y / 3) (4 * 1 / 3) x :=
        ((hasDerivAt_id x).const_mul (4 : ℝ)).div_const 3
      rwa [mul_one] at h4
    have hcomb := hmul.sub hlin
    have hval : 1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) - 4 / 3 =
        Real.log (1 + x) - 1 / 3 := by
      field_simp [hpos]; ring
    rw [hval] at hcomb
    exact hcomb
  have hmono : MonotoneOn h (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · exact fun y hy => (hderiv y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      exact (hderiv y (le_of_lt hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hderiv y (le_of_lt hy)).deriv]
      have hlog : Real.log 2 ≤ Real.log (1 + y) :=
        Real.log_le_log two_pos (by linarith [Set.mem_Ioi.mp hy])
      linarith [Real.log_two_gt_d9]
  have hle := hmono Set.self_mem_Ici h1 h1
  have hh1 : 0 ≤ h 1 := by
    simp only [h]
    have hlog2 := Real.log_two_gt_d9
    norm_num at hlog2 ⊢
    linarith
  have hge : 0 ≤ h γ := le_trans hh1 hle
  simp only [h] at hge
  linarith

private theorem chernoff_lower_exp {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) :
    -γ - (1 - γ) * Real.log (1 - γ) ≤ -(γ ^ 2 / 2) := by
  let f : ℝ → ℝ := fun u => u * Real.log u + (1 - u) - (1 - u) ^ 2 / 2
  have hderiv : ∀ u ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt f (Real.log u + (1 - u)) u := by
    intro u hu
    have hpos : u ≠ 0 := ne_of_gt hu.1
    have h1 : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log u + u * u⁻¹) u :=
      (hasDerivAt_id u).mul (Real.hasDerivAt_log hpos)
    have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) u :=
        (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
      rwa [zero_sub] at hsub
    have h3 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2 / 2) (-(1 - u)) u := by
      have hsq : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (2 * (1 - u) ^ 1 * (-1)) u :=
        h2.pow 2
      convert hsq.div_const 2 using 1; ring
    have hcomb := (h1.add h2).sub h3
    have hval : 1 * Real.log u + u * u⁻¹ + -1 - -(1 - u) = Real.log u + (1 - u) := by
      field_simp [hpos]; ring
    rw [hval] at hcomb
    exact hcomb
  have hanti : AntitoneOn f (Set.Ioc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
    · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ioc] at hu
      exact (hderiv u ⟨hu.1, le_of_lt hu.2⟩).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ioc] at hu
      rw [(hderiv u ⟨hu.1, le_of_lt hu.2⟩).deriv]
      have hlog := Real.log_le_sub_one_of_pos hu.1
      linarith
  have hle := hanti ⟨by linarith, by linarith⟩ ⟨zero_lt_one, le_rfl⟩ (by linarith : 1 - γ ≤ 1)
  simp only [f, Real.log_one, mul_zero, sub_self, zero_pow two_ne_zero, zero_div, add_zero] at hle
  have hsub : 1 - (1 - γ) = γ := by ring
  rw [hsub] at hle
  linarith

/-! ### Lemmas 4.8, 4.9, 4.10 (`lemma:chi-square-helper-1,2,3`, `main.tex:527-589`) -/

/-- **Lemma 4.8** (`lemma:chi-square-helper-1`, `main.tex:527-555`, with factor `N` in exponent as
proved in `main.tex:541, 551`): for `0 ≤ p ≤ q ≤ 1` with `p + q ≤ 1` and `X ~ Bin(N, p)`,
`Pr[X ≥ (p + q) N / 2] ≤ exp(-(1/12) χ²(p, q) N)`. -/
theorem chiSquare_helper_1 {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hpq : p ≤ q) (hsum : p + q ≤ 1) (N : ℕ) :
    ((binomialPMF N p hp).toOuterMeasure {k : ℕ | (p + q) / 2 * (N : ℝ) ≤ (k : ℝ)}).toReal ≤
      Real.exp (-(1 / 12 : ℝ) * singleBitChiSq p q * (N : ℝ)) := by
  classical
  rw [binomialPMF_toOuterMeasure_toReal]
  simp only [Set.mem_ofPred_eq]
  simp_rw [binomialPMF_apply_toReal]
  by_cases heq : p = q
  · subst heq
    rw [singleBitChiSq_self]
    simp only [mul_zero, zero_mul, Real.exp_zero]
    calc ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => (p + p) / 2 * (N : ℝ) ≤ (k : ℝ)),
            (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)
        ≤ ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => ?_
          have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
          have hp0 : 0 ≤ p := hp.1
          positivity
      _ = 1 := Cslib.sum_choose_mul_pow_eq_one N p
  · have hlt : p < q := lt_of_le_of_ne hpq heq
    set δ := q - p
    have hδ_pos : 0 < δ := sub_pos.mpr hlt
    have hdenom_pos : 0 < (p + q) * (2 - (p + q)) := by
      have ha : 0 < p + q := by linarith [hp.1]
      have hb : 0 < 2 - (p + q) := by linarith
      exact mul_pos ha hb
    by_cases hp0 : p = 0
    · subst hp0
      rcases eq_or_ne N 0 with rfl | hN
      · simp
      · have hzero :
            ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => (0 + q) / 2 * (N : ℝ) ≤ (k : ℝ)),
              (N.choose k : ℝ) * (0 : ℝ) ^ k * (1 - 0) ^ (N - k) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          simp only [Finset.mem_filter] at hk
          have hk_pos : 0 < k := by
            by_contra h0
            have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
            subst hk0
            have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
            have : 0 < (0 + q) / 2 * (N : ℝ) := by positivity
            linarith [hk.2]
          simp [zero_pow (Nat.ne_of_gt hk_pos)]
        rw [hzero]
        exact le_of_lt (Real.exp_pos _)
    · have hp_pos : 0 < p := lt_of_le_of_ne hp.1 (Ne.symm hp0)
      set γ := δ / (2 * p)
      have hγ_pos : 0 < γ := div_pos hδ_pos (by linarith)
      have ht_nn : 0 ≤ Real.log (1 + γ) := Real.log_nonneg (by linarith)
      have hmgf := binomial_chernoff_upper_mgf N hp (a := (p + q) / 2 * (N : ℝ)) ht_nn
      have harg :
          -Real.log (1 + γ) * ((p + q) / 2 * (N : ℝ)) +
            p * (N : ℝ) * (Real.exp (Real.log (1 + γ)) - 1) =
            p * (N : ℝ) * (γ - (1 + γ) * Real.log (1 + γ)) := by
        rw [Real.exp_log (by linarith)]
        have hpq_eq : (p + q) / 2 = p * (1 + γ) := by
          simp only [γ, δ]
          field_simp [hp0]; ring
        rw [hpq_eq]; ring
      rw [harg] at hmgf
      refine le_trans hmgf (Real.exp_le_exp.mpr ?_)
      by_cases hγ1 : γ ≤ 1
      · have h1 := chernoff_upper_small_exp (le_of_lt hγ_pos) hγ1
        have hstep1 : p * (N : ℝ) * (γ - (1 + γ) * Real.log (1 + γ)) ≤
            -(δ ^ 2 / (12 * p) * (N : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ p * (N : ℝ))
          have hsimp : p * (N : ℝ) * -(γ ^ 2 / 3) = -(δ ^ 2 / (12 * p) * (N : ℝ)) := by
            simp only [γ]; field_simp [hp0]; ring
          linarith
        have hstep2 : singleBitChiSq p q ≤ δ ^ 2 / p := by
          rw [singleBitChiSq_eq_div, div_le_div_iff₀ hdenom_pos hp_pos]
          have hsq : (p - q) ^ 2 = δ ^ 2 := by simp only [δ]; ring
          rw [hsq]
          have hge : p ≤ (p + q) * (2 - (p + q)) := by nlinarith
          exact mul_le_mul_of_nonneg_left hge (sq_nonneg δ)
        have hdiv : δ ^ 2 / (12 * p) = (1 / 12 : ℝ) * (δ ^ 2 / p) := by ring
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      · push Not at hγ1
        have h1 := chernoff_upper_large_exp (le_of_lt hγ1)
        have hstep1 : p * (N : ℝ) * (γ - (1 + γ) * Real.log (1 + γ)) ≤ -(δ / 6 * (N : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ p * (N : ℝ))
          have hsimp : p * (N : ℝ) * -(γ / 3) = -(δ / 6 * (N : ℝ)) := by
            simp only [γ]; field_simp [hp0]; ring
          linarith
        have hstep2 : singleBitChiSq p q ≤ 2 * δ := by
          rw [singleBitChiSq_eq_div, div_le_iff₀ hdenom_pos]
          have hsq : (p - q) ^ 2 = δ ^ 2 := by simp only [δ]; ring
          rw [hsq]
          have h1 : δ ≤ p + q := by simp only [δ]; linarith [hp.1]
          have h2 : 1 ≤ 2 - (p + q) := by linarith
          have h3 : δ ≤ (p + q) * (2 - (p + q)) := by nlinarith
          nlinarith
        nlinarith [Nat.cast_nonneg (α := ℝ) N]

/-- Counterexample at `N = 0` documenting the omitted factor `N` in the displayed statements of
`lemma:chi-square-helper-1` (`main.tex:530`) and `lemma:chi-square-helper-2` (`main.tex:560`). -/
theorem chiSquare_helper_literal_counterexample :
    ∃ (p q : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1),
      p ≤ q ∧ p + q ≤ 1 ∧
      Real.exp (-(1 / 12 : ℝ) * singleBitChiSq p q) <
        ((binomialPMF 0 p hp).toOuterMeasure {k : ℕ | (p + q) / 2 * (0 : ℝ) ≤ (k : ℝ)}).toReal ∧
      Real.exp (-(1 / 8 : ℝ) * singleBitChiSq p q) <
        ((binomialPMF 0 q hq).toOuterMeasure {k : ℕ | (k : ℝ) ≤ (p + q) / 2 * (0 : ℝ)}).toReal := by
  refine ⟨0, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have hprob :
        ((binomialPMF 0 0 (by norm_num)).toOuterMeasure
          {k : ℕ | (0 + 1 / 2 : ℝ) / 2 * 0 ≤ (k : ℝ)}).toReal = 1 := by
      classical
      rw [binomialPMF_toOuterMeasure_toReal]
      simp [binomialPMF_apply_toReal]
    rw [hprob]
    have hchi : singleBitChiSq 0 (1 / 2) = 1 / 3 := by rw [singleBitChiSq_eq_div]; norm_num
    rw [hchi]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  · have hprob :
        ((binomialPMF 0 (1 / 2) (by norm_num)).toOuterMeasure
          {k : ℕ | (k : ℝ) ≤ (0 + 1 / 2 : ℝ) / 2 * 0}).toReal = 1 := by
      classical
      rw [binomialPMF_toOuterMeasure_toReal]
      simp [binomialPMF_apply_toReal]
    rw [hprob]
    have hchi : singleBitChiSq 0 (1 / 2) = 1 / 3 := by rw [singleBitChiSq_eq_div]; norm_num
    rw [hchi]
    exact Real.exp_lt_one_iff.mpr (by norm_num)

/-- **Lemma 4.9** (`lemma:chi-square-helper-2`, `main.tex:557-575`, with factor `N` in exponent as
proved in `main.tex:571`): for `0 ≤ p ≤ q ≤ 1` with `p + q ≤ 1` and `X ~ Bin(N, q)`,
`Pr[X ≤ (p + q) N / 2] ≤ exp(-(1/8) χ²(p, q) N) ≤ exp(-(1/12) χ²(p, q) N)`. -/
theorem chiSquare_helper_2 {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hpq : p ≤ q) (hsum : p + q ≤ 1) (N : ℕ) :
    ((binomialPMF N q hq).toOuterMeasure {k : ℕ | (k : ℝ) ≤ (p + q) / 2 * (N : ℝ)}).toReal ≤
      Real.exp (-(1 / 8 : ℝ) * singleBitChiSq p q * (N : ℝ)) := by
  classical
  rw [binomialPMF_toOuterMeasure_toReal]
  simp only [Set.mem_ofPred_eq]
  simp_rw [binomialPMF_apply_toReal]
  by_cases heq : p = q
  · subst heq
    rw [singleBitChiSq_self]
    simp only [mul_zero, zero_mul, Real.exp_zero]
    calc ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (p + p) / 2 * (N : ℝ)),
            (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)
        ≤ ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => ?_
          have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
          have hp0 : 0 ≤ p := hp.1
          positivity
      _ = 1 := Cslib.sum_choose_mul_pow_eq_one N p
  · have hlt : p < q := lt_of_le_of_ne hpq heq
    have hq_pos : 0 < q := lt_of_le_of_lt hp.1 hlt
    have hq0 : q ≠ 0 := ne_of_gt hq_pos
    set δ := q - p
    have hδ_pos : 0 < δ := sub_pos.mpr hlt
    set γ := δ / (2 * q)
    have hγ_pos : 0 < γ := div_pos hδ_pos (by linarith)
    have hγ_le : γ ≤ 1 / 2 := by
      simp only [γ, δ]
      rw [div_le_div_iff₀ (by linarith) two_pos]
      linarith [hp.1]
    have h1γ_pos : 0 < 1 - γ := by linarith
    set t := -Real.log (1 - γ)
    have ht_nn : 0 ≤ t := by
      simp only [t]
      have := Real.log_nonpos (le_of_lt h1γ_pos) (by linarith)
      linarith
    have hmgf := binomial_chernoff_lower_mgf N hq (a := (p + q) / 2 * (N : ℝ)) ht_nn
    have harg :
        t * ((p + q) / 2 * (N : ℝ)) + q * (N : ℝ) * (Real.exp (-t) - 1) =
          q * (N : ℝ) * (-γ - (1 - γ) * Real.log (1 - γ)) := by
      have hexp : Real.exp (-t) = 1 - γ := by
        simp only [t, neg_neg]
        exact Real.exp_log h1γ_pos
      have hpq_eq : (p + q) / 2 = q * (1 - γ) := by
        simp only [γ, δ]; field_simp [hq0]; ring
      rw [hexp, hpq_eq]
      simp only [t]
      ring
    rw [harg] at hmgf
    refine le_trans hmgf (Real.exp_le_exp.mpr ?_)
    have h1 := chernoff_lower_exp (le_of_lt hγ_pos) (by linarith)
    have hstep1 : q * (N : ℝ) * (-γ - (1 - γ) * Real.log (1 - γ)) ≤
        -(δ ^ 2 / (8 * q) * (N : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ q * (N : ℝ))
      have hsimp : q * (N : ℝ) * -(γ ^ 2 / 2) = -(δ ^ 2 / (8 * q) * (N : ℝ)) := by
        simp only [γ]; field_simp [hq0]; ring
      linarith
    have hdenom_pos : 0 < (p + q) * (2 - (p + q)) := by
      have ha : 0 < p + q := by linarith [hp.1]
      have hb : 0 < 2 - (p + q) := by linarith
      exact mul_pos ha hb
    have hstep2 : singleBitChiSq p q ≤ δ ^ 2 / q := by
      rw [singleBitChiSq_eq_div, div_le_div_iff₀ hdenom_pos hq_pos]
      have hsq : (p - q) ^ 2 = δ ^ 2 := by simp only [δ]; ring
      rw [hsq]
      have hge : q ≤ (p + q) * (2 - (p + q)) := by nlinarith [hp.1]
      exact mul_le_mul_of_nonneg_left hge (sq_nonneg δ)
    have hdiv : δ ^ 2 / (8 * q) = (1 / 8 : ℝ) * (δ ^ 2 / q) := by ring
    nlinarith [Nat.cast_nonneg (α := ℝ) N]

/-- Complementing `Bin(N, p)` maps `k ↦ N - k` to `Bin(N, 1 - p)`. -/
private theorem binomialPMF_map_sub (N : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (binomialPMF N p hp).map (fun k => N - k) =
      binomialPMF N (1 - p) ⟨by linarith [hp.2], by linarith [hp.1]⟩ := by
  ext m
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  rw [binomialPMF_apply_toReal]
  by_cases hm : m ≤ N
  · have hmap : ((binomialPMF N p hp).map (fun k => N - k)) m = binomialPMF N p hp (N - m) := by
      rw [PMF.map_apply]
      rw [tsum_eq_single (N - m)]
      · simp [Nat.sub_sub_self hm]
      · intro k hk
        by_cases hkn : k ≤ N
        · have hne : m ≠ N - k := by omega
          simp [hne]
        · have hgt : N < k := by omega
          simp [binomialPMF_eq_zero_of_lt N p hp hgt]
    rw [hmap, binomialPMF_apply_toReal, Nat.choose_symm hm, Nat.sub_sub_self hm, sub_sub_cancel]
    ring
  · have hgt : N < m := by omega
    have hzero : ((binomialPMF N p hp).map (fun k => N - k)) m = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      exact fun k => ite_eq_right (by omega)
    rw [hzero, ENNReal.toReal_zero, Nat.choose_eq_zero_of_lt hgt]
    simp

/-- Independent joint distribution of `(X, Y)` with `X ~ Bin(N, p)` and `Y ~ Bin(N, q)`. -/
noncomputable def binomialPairPMF (N : ℕ) {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : PMF (ℕ × ℕ) :=
  (binomialPMF N p hp).bind fun x => (binomialPMF N q hq).map (x, ·)

/-- Pointwise mass of `binomialPairPMF`. -/
private theorem binomialPairPMF_apply (N : ℕ) {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (x y : ℕ) :
    binomialPairPMF N hp hq (x, y) = binomialPMF N p hp x * binomialPMF N q hq y := by
  unfold binomialPairPMF
  rw [PMF.bind_apply, tsum_eq_single x]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro b hb; simp [hb.symm]
  · intro a ha
    have : (binomialPMF N q hq).map (a, ·) (x, y) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      exact fun b => ite_eq_right (fun h => ha (Prod.mk.inj h).1.symm)
    simp [this]

/-- Swapping coordinates exchanges `p` and `q` in `binomialPairPMF`. -/
private theorem binomialPairPMF_map_swap (N : ℕ) {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (binomialPairPMF N hp hq).map Prod.swap = binomialPairPMF N hq hp := by
  ext ⟨x, y⟩
  rw [PMF.map_apply, binomialPairPMF_apply, tsum_eq_single (y, x)]
  · simp [Prod.swap, binomialPairPMF_apply, mul_comm]
  · rintro ⟨u, v⟩ huv
    have hne : (x, y) ≠ (v, u) := fun h =>
      huv (Prod.ext (Prod.mk.inj h).2.symm (Prod.mk.inj h).1.symm)
    simp [Prod.swap, hne]

/-- **Lemma 4.10** (`lemma:chi-square-helper-3`, `main.tex:577-589`):
for `p, q ∈ [0, 1]` and independent `X ~ Bin(N, p)`, `Y ~ Bin(N, q)`, the sign of `X - Y`
matches the sign of `p - q` with probability at least `(1 - exp(-(1/12) χ²(p, q) N))²`. -/
theorem chiSquare_helper_3 {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (N : ℕ) :
    (1 - Real.exp (-(1 / 12 : ℝ) * singleBitChiSq p q * (N : ℝ))) ^ 2 ≤
      ((binomialPairPMF N hp hq).toOuterMeasure
        {xy : ℕ × ℕ | compare (xy.1 : ℝ) (xy.2 : ℝ) = compare p q}).toReal := by
  have hlt_case : ∀ {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1),
      a < b → a + b ≤ 1 →
      (1 - Real.exp (-(1 / 12 : ℝ) * singleBitChiSq a b * (N : ℝ))) ^ 2 ≤
        ((binomialPairPMF N ha hb).toOuterMeasure {xy : ℕ × ℕ | xy.1 < xy.2}).toReal := by
    intro a b ha hb hab hsum
    let m : ℝ := (a + b) / 2 * (N : ℝ)
    let S₁ : Set ℕ := {x | (x : ℝ) < m}
    let S₂ : Set ℕ := {y | m < (y : ℝ)}
    have hsub : S₁ ×ˢ S₂ ⊆ {xy : ℕ × ℕ | xy.1 < xy.2} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      change (x : ℝ) < m at hx
      change m < (y : ℝ) at hy
      exact Nat.cast_lt.mp (lt_trans hx hy)
    have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono (binomialPairPMF N ha hb) hsub
    have hprod : (binomialPairPMF N ha hb).toOuterMeasure (S₁ ×ˢ S₂) =
        (binomialPMF N a ha).toOuterMeasure S₁ * (binomialPMF N b hb).toOuterMeasure S₂ :=
      Cslib.Probability.PMF.toOuterMeasure_bind_pair_prod _ _ S₁ S₂
    rw [hprod, ENNReal.toReal_mul] at hmono
    have hS₁ : 1 - Real.exp (-(1 / 12 : ℝ) * singleBitChiSq a b * (N : ℝ)) ≤
        ((binomialPMF N a ha).toOuterMeasure S₁).toReal := by
      have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (binomialPMF N a ha) S₁
      have hS₁c : S₁ᶜ = {x : ℕ | m ≤ (x : ℝ)} := by ext x; simp [S₁]
      rw [hS₁c] at hcomp
      have h1 := chiSquare_helper_1 ha hb (le_of_lt hab) hsum N
      linarith
    have hS₂ : 1 - Real.exp (-(1 / 12 : ℝ) * singleBitChiSq a b * (N : ℝ)) ≤
        ((binomialPMF N b hb).toOuterMeasure S₂).toReal := by
      have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (binomialPMF N b hb) S₂
      have hS₂c : S₂ᶜ = {y : ℕ | (y : ℝ) ≤ m} := by ext y; simp [S₂]
      rw [hS₂c] at hcomp
      have h2 := chiSquare_helper_2 ha hb (le_of_lt hab) hsum N
      have hexp_le : Real.exp (-(1 / 8 : ℝ) * singleBitChiSq a b * (N : ℝ)) ≤
          Real.exp (-(1 / 12 : ℝ) * singleBitChiSq a b * (N : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hchi := singleBitChiSq_nonneg ha hb
        have hN := Nat.cast_nonneg (α := ℝ) N
        nlinarith
      linarith
    have hnn : 0 ≤ 1 - Real.exp (-(1 / 12 : ℝ) * singleBitChiSq a b * (N : ℝ)) := by
      have hchi := singleBitChiSq_nonneg ha hb
      have hN := Nat.cast_nonneg (α := ℝ) N
      have : Real.exp (-(1 / 12 : ℝ) * singleBitChiSq a b * (N : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    calc (1 - Real.exp (-(1 / 12 : ℝ) * singleBitChiSq a b * (N : ℝ))) ^ 2
        = (1 - Real.exp (-(1 / 12 : ℝ) * singleBitChiSq a b * (N : ℝ))) *
          (1 - Real.exp (-(1 / 12 : ℝ) * singleBitChiSq a b * (N : ℝ))) := sq _
      _ ≤ ((binomialPMF N a ha).toOuterMeasure S₁).toReal *
          ((binomialPMF N b hb).toOuterMeasure S₂).toReal :=
          mul_le_mul hS₁ hS₂ hnn ENNReal.toReal_nonneg
      _ ≤ ((binomialPairPMF N ha hb).toOuterMeasure {xy : ℕ × ℕ | xy.1 < xy.2}).toReal := hmono
  have hlt_all : ∀ {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1),
      a < b →
      (1 - Real.exp (-(1 / 12 : ℝ) * singleBitChiSq a b * (N : ℝ))) ^ 2 ≤
        ((binomialPairPMF N ha hb).toOuterMeasure {xy : ℕ × ℕ | xy.1 < xy.2}).toReal := by
    intro a b ha hb hab
    by_cases hsum : a + b ≤ 1
    · exact hlt_case ha hb hab hsum
    · push Not at hsum
      have ha' : 1 - b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
      have hb' : 1 - a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
      have hsub := hlt_case ha' hb' (by linarith) (by linarith)
      rw [singleBitChiSq_symm (1 - b) (1 - a), singleBitChiSq_one_sub] at hsub
      have hlaw : (binomialPairPMF N ha hb).map (fun xy => (N - xy.2, N - xy.1)) =
          binomialPairPMF N ha' hb' := by
        have hcomp :
            (fun xy : ℕ × ℕ => (N - xy.2, N - xy.1)) =
              (fun xy : ℕ × ℕ => (N - xy.1, N - xy.2)) ∘ Prod.swap := rfl
        rw [hcomp, ← PMF.map_comp, binomialPairPMF_map_swap]
        ext ⟨u, v⟩
        rw [binomialPairPMF_apply, ← binomialPMF_map_sub N hb, ← binomialPMF_map_sub N ha]
        rw [PMF.map_apply, PMF.map_apply, PMF.map_apply, tsum_prod',
          ← ENNReal.tsum_mul_right]
        refine tsum_congr fun x => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        rw [binomialPairPMF_apply]
        by_cases h1 : u = N - x
        · by_cases h2 : v = N - y
          · simp [h1, h2]
          · simp [h1, h2]
        · simp [h1]
      have hmeas :
          (binomialPairPMF N ha' hb').toOuterMeasure {uv : ℕ × ℕ | uv.1 < uv.2} =
            (binomialPairPMF N ha hb).toOuterMeasure {xy : ℕ × ℕ | N - xy.2 < N - xy.1} := by
        rw [← hlaw, PMF.toOuterMeasure_map_apply]
        rfl
      rw [hmeas] at hsub
      refine le_trans hsub ?_
      have hsup : (binomialPairPMF N ha hb).support ⊆ {xy : ℕ × ℕ | xy.1 ≤ N ∧ xy.2 ≤ N} := by
        rintro ⟨x, y⟩ hxy
        simp only [binomialPairPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hxy
        rcases hxy with ⟨x', hx', y', hy', heq⟩
        cases heq
        exact ⟨by simpa using Cslib.Probability.PMF.mem_support_poissonBinomial_le hx',
          by simpa using Cslib.Probability.PMF.mem_support_poissonBinomial_le hy'⟩
      have hle :
          (binomialPairPMF N ha hb).toOuterMeasure {xy : ℕ × ℕ | N - xy.2 < N - xy.1} ≤
            (binomialPairPMF N ha hb).toOuterMeasure {xy : ℕ × ℕ | xy.1 < xy.2} := by
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        refine tsum_le_tsum fun xy => ?_
        by_cases hmem : xy ∈ (binomialPairPMF N ha hb).support
        · have hbd := hsup hmem
          by_cases h1 : N - xy.2 < N - xy.1
          · have h2 : xy.1 < xy.2 := by omega
            simp [h1, h2]
          · simp [h1]
        · have hz : binomialPairPMF N ha hb xy = 0 := by rwa [PMF.apply_eq_zero_iff]
          simp [Set.indicator_apply, hz]
      exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hle
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · have hcmp : compare p q = Ordering.lt := compare_lt_iff_lt.mpr hlt
    have hev : {xy : ℕ × ℕ | compare (xy.1 : ℝ) (xy.2 : ℝ) = compare p q} =
        {xy : ℕ × ℕ | xy.1 < xy.2} := by
      ext xy; simp [hcmp, compare_lt_iff_lt]
    rw [hev]
    exact hlt_all hp hq hlt
  · rw [singleBitChiSq_self]
    simp
  · have hcmp : compare p q = Ordering.gt := compare_gt_iff_gt.mpr hgt
    have hev : {xy : ℕ × ℕ | compare (xy.1 : ℝ) (xy.2 : ℝ) = compare p q} =
        {xy : ℕ × ℕ | xy.2 < xy.1} := by
      ext xy; simp [hcmp, compare_gt_iff_gt]
    rw [hev, singleBitChiSq_symm, ← binomialPairPMF_map_swap N hq hp, PMF.toOuterMeasure_map_apply]
    exact hlt_all hq hp hgt

/-! ### Explicit Single-Bit `χ²`-Test (`lemma:single-bit-chi-square-test` & Algorithm 2) -/

/-- Draw `N` independent samples from the left Boolean oracle and count the number of `true`s. -/
def sampleBinomialLeft : ℕ → ProbOracleComp (sampleSpec Bool ⊕ₒ sampleSpec Bool) ℕ
  | 0 => pure 0
  | n + 1 => do
    let b ← ProbOracleComp.query (Sum.inl ())
    let c ← sampleBinomialLeft n
    pure (if b then c + 1 else c)

/-- Draw `N` independent samples from the right Boolean oracle and count the number of `true`s. -/
def sampleBinomialRight : ℕ → ProbOracleComp (sampleSpec Bool ⊕ₒ sampleSpec Bool) ℕ
  | 0 => pure 0
  | n + 1 => do
    let b ← ProbOracleComp.query (Sum.inr ())
    let c ← sampleBinomialRight n
    pure (if b then c + 1 else c)

/-- Single comparison trial: draw `X ~ Bin(N, p)` and `Y ~ Bin(N, q)` and compare `X` vs `Y`. -/
def singleBitTrial (N : ℕ) : ProbOracleComp (sampleSpec Bool ⊕ₒ sampleSpec Bool) Ordering := do
  let x ← sampleBinomialLeft N
  let y ← sampleBinomialRight N
  pure (compare x y)

/-- Run `m` independent comparison trials, returning `(A, B)` where `A` counts `X > Y` and `B`
counts `X < Y`. -/
def repeatBitTrials (N : ℕ) :
    ℕ → ProbOracleComp (sampleSpec Bool ⊕ₒ sampleSpec Bool) (ℕ × ℕ)
  | 0 => pure (0, 0)
  | m + 1 => do
    let o ← singleBitTrial N
    let ab ← repeatBitTrials N m
    pure (match o with
      | .gt => (ab.1 + 1, ab.2)
      | .lt => (ab.1, ab.2 + 1)
      | .eq => ab)

/-- Parameterized single-bit `χ²`-tester (`alg:chi-square-single`, `main.tex:940`): runs 64
comparison trials of `N` samples each and accepts iff `A ≤ 40 ∧ B ≤ 40`. -/
def singleBitChiSqProg (N : ℕ) : ProbOracleComp (sampleSpec Bool ⊕ₒ sampleSpec Bool) Bool := do
  let ab ← repeatBitTrials N 64
  pure (decide (ab.1 ≤ 40 ∧ ab.2 ≤ 40))

/-- Explicit single-bit `χ²`-tester for threshold `ε > 0` (`lemma:single-bit-chi-square-test`,
`main.tex:378, 591-604`), taking `N = ⌈24 / ε⌉` samples per trial. -/
noncomputable def singleBitChiSqTest (ε : ℝ) :
    ProbOracleComp (sampleSpec Bool ⊕ₒ sampleSpec Bool) Bool :=
  singleBitChiSqProg (Nat.ceil (24 / ε))

private theorem isQueryBounded_sampleBinomialLeft (N : ℕ) :
    (sampleBinomialLeft N).IsQueryBounded N := by
  induction N with
  | zero => exact .pure 0 0
  | succ n ih =>
    simpa [sampleBinomialLeft, Nat.add_comm] using
      (ProbOracleComp.IsQueryBounded.query (Sum.inl ())).bind fun b =>
        ih.bind fun c => .pure _ 0

private theorem isQueryBounded_sampleBinomialRight (N : ℕ) :
    (sampleBinomialRight N).IsQueryBounded N := by
  induction N with
  | zero => exact .pure 0 0
  | succ n ih =>
    simpa [sampleBinomialRight, Nat.add_comm] using
      (ProbOracleComp.IsQueryBounded.query (Sum.inr ())).bind fun b =>
        ih.bind fun c => .pure _ 0

private theorem isQueryBounded_singleBitTrial (N : ℕ) :
    (singleBitTrial N).IsQueryBounded (2 * N) := by
  have h : (singleBitTrial N).IsQueryBounded (N + (N + 0)) :=
    (isQueryBounded_sampleBinomialLeft N).bind fun x =>
      (isQueryBounded_sampleBinomialRight N).bind fun y => .pure (compare x y) 0
  exact h.mono (by omega)

private theorem isQueryBounded_repeatBitTrials (N m : ℕ) :
    (repeatBitTrials N m).IsQueryBounded (2 * N * m) := by
  induction m with
  | zero => exact .pure (0, 0) 0
  | succ m ih =>
    have h : (repeatBitTrials N (m + 1)).IsQueryBounded (2 * N + (2 * N * m + 0)) :=
      (isQueryBounded_singleBitTrial N).bind fun o =>
        ih.bind fun ab => .pure _ 0
    exact h.mono (by nlinarith)

/-- Query complexity of `singleBitChiSqProg N`: exactly `128 * N` total samples (`64 * N` from
each Bernoulli oracle). -/
theorem isQueryBounded_singleBitChiSqProg (N : ℕ) :
    (singleBitChiSqProg N).IsQueryBounded (128 * N) := by
  have h : (singleBitChiSqProg N).IsQueryBounded (2 * N * 64 + 0) :=
    (isQueryBounded_repeatBitTrials N 64).bind fun ab => .pure _ 0
  exact h.mono (by omega)

/-- Query complexity of `singleBitChiSqTest ε`: `128 * ⌈24 / ε⌉` (`O(1 / ε)`). -/
theorem isQueryBounded_singleBitChiSqTest (ε : ℝ) :
    (singleBitChiSqTest ε).IsQueryBounded (128 * Nat.ceil (24 / ε)) :=
  isQueryBounded_singleBitChiSqProg (Nat.ceil (24 / ε))

private theorem evalOracle_sampleBinomialLeft (N : ℕ) {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    evalOracle (OracleComp.sumHandler (sampleOracle (bernoulliPMF p hp))
        (sampleOracle (bernoulliPMF q hq))) (sampleBinomialLeft N) =
      binomialPMF N p hp := by
  induction N with
  | zero =>
    simp [sampleBinomialLeft, binomialPMF, Cslib.Probability.PMF.poissonBinomial_nil]
  | succ n ih =>
    simp only [sampleBinomialLeft, evalOracle_bind, evalOracle_query, sampleOracle_apply,
      evalOracle_pure]
    rw [ih, bernoulliPMF_eq_coin]
    simp only [binomialPMF, List.replicate_succ, Cslib.Probability.PMF.poissonBinomial_cons]
    rfl

private theorem evalOracle_sampleBinomialRight (N : ℕ) {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    evalOracle (OracleComp.sumHandler (sampleOracle (bernoulliPMF p hp))
        (sampleOracle (bernoulliPMF q hq))) (sampleBinomialRight N) =
      binomialPMF N q hq := by
  induction N with
  | zero =>
    simp [sampleBinomialRight, binomialPMF, Cslib.Probability.PMF.poissonBinomial_nil]
  | succ n ih =>
    simp only [sampleBinomialRight, evalOracle_bind, evalOracle_query, sampleOracle_apply,
      evalOracle_pure]
    rw [ih, bernoulliPMF_eq_coin]
    simp only [binomialPMF, List.replicate_succ, Cslib.Probability.PMF.poissonBinomial_cons]
    rfl

private theorem evalOracle_singleBitTrial (N : ℕ) {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    evalOracle (OracleComp.sumHandler (sampleOracle (bernoulliPMF p hp))
        (sampleOracle (bernoulliPMF q hq))) (singleBitTrial N) =
      (binomialPairPMF N hp hq).map (fun xy => compare xy.1 xy.2) := by
  simp only [singleBitTrial, evalOracle_bind, evalOracle_pure,
    evalOracle_sampleBinomialLeft N hp hq, evalOracle_sampleBinomialRight N hp hq]
  unfold binomialPairPMF
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  rfl

private theorem evalOracle_repeatBitTrials_fst (N m : ℕ) {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (evalOracle (OracleComp.sumHandler (sampleOracle (bernoulliPMF p hp))
        (sampleOracle (bernoulliPMF q hq))) (repeatBitTrials N m)).map Prod.fst =
      binomialPMF m
        (((binomialPairPMF N hp hq).map (fun xy => compare xy.1 xy.2) Ordering.gt).toReal)
        ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toReal_apply_le_one _ _⟩ := by
  set O := OracleComp.sumHandler (sampleOracle (bernoulliPMF p hp))
      (sampleOracle (bernoulliPMF q hq))
  set r : ℝ := ((binomialPairPMF N hp hq).map (fun xy => compare xy.1 xy.2) Ordering.gt).toReal
  have hr : r ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toReal_apply_le_one _ _⟩
  induction m with
  | zero =>
    simp [repeatBitTrials, binomialPMF, Cslib.Probability.PMF.poissonBinomial_nil]
  | succ m ih =>
    have hmp : ∀ x : ℕ × ℕ, PMF.map Prod.fst (PMF.pure x) = PMF.pure x.1 := fun x => by
      simp [PMF.map]
    simp only [repeatBitTrials, evalOracle_bind, evalOracle_pure, PMF.map_bind, hmp]
    have htr := evalOracle_singleBitTrial N hp hq
    rw [htr, binomialPMF, List.replicate_succ, Cslib.Probability.PMF.poissonBinomial_cons]
    have hstep :
        (((binomialPairPMF N hp hq).map (fun xy => compare xy.1 xy.2)).bind fun o =>
          (evalOracle O (repeatBitTrials N m)).bind fun ab =>
            PMF.pure ((match o with
              | .gt => (ab.1 + 1, ab.2)
              | .lt => (ab.1, ab.2 + 1)
              | .eq => ab).1)) =
        (((binomialPairPMF N hp hq).map (fun xy => compare xy.1 xy.2)).map (· == Ordering.gt)).bind
          fun b =>
            ((evalOracle O (repeatBitTrials N m)).map Prod.fst).map fun k =>
              if b then k + 1 else k := by
      symm
      rw [PMF.bind_map]
      symm
      congr 1; funext o
      cases o <;> simp [Function.comp_def, PMF.map]
    rw [hstep, ih]
    have hcoin :
        ((binomialPairPMF N hp hq).map (fun xy => compare xy.1 xy.2)).map (· == Ordering.gt) =
          Cslib.Probability.PMF.coin ⟨r, hr⟩ := by
      refine Cslib.Probability.PMF.ext_bool ?_
      rw [Cslib.Probability.PMF.coin_apply, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
      rw [PMF.map_apply, tsum_eq_single Ordering.gt]
      · simp
      · intro o ho; cases o <;> simp_all
    rw [hcoin, binomialPMF]

private theorem evalOracle_repeatBitTrials_snd (N m : ℕ) {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (evalOracle (OracleComp.sumHandler (sampleOracle (bernoulliPMF p hp))
        (sampleOracle (bernoulliPMF q hq))) (repeatBitTrials N m)).map Prod.snd =
      binomialPMF m
        (((binomialPairPMF N hp hq).map (fun xy => compare xy.1 xy.2) Ordering.lt).toReal)
        ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toReal_apply_le_one _ _⟩ := by
  set O := OracleComp.sumHandler (sampleOracle (bernoulliPMF p hp))
      (sampleOracle (bernoulliPMF q hq))
  set r : ℝ := ((binomialPairPMF N hp hq).map (fun xy => compare xy.1 xy.2) Ordering.lt).toReal
  have hr : r ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toReal_apply_le_one _ _⟩
  induction m with
  | zero =>
    simp [repeatBitTrials, binomialPMF, Cslib.Probability.PMF.poissonBinomial_nil]
  | succ m ih =>
    have hmp : ∀ x : ℕ × ℕ, PMF.map Prod.snd (PMF.pure x) = PMF.pure x.2 := fun x => by
      simp [PMF.map]
    simp only [repeatBitTrials, evalOracle_bind, evalOracle_pure, PMF.map_bind, hmp]
    have htr := evalOracle_singleBitTrial N hp hq
    rw [htr, binomialPMF, List.replicate_succ, Cslib.Probability.PMF.poissonBinomial_cons]
    have hstep :
        (((binomialPairPMF N hp hq).map (fun xy => compare xy.1 xy.2)).bind fun o =>
          (evalOracle O (repeatBitTrials N m)).bind fun ab =>
            PMF.pure ((match o with
              | .gt => (ab.1 + 1, ab.2)
              | .lt => (ab.1, ab.2 + 1)
              | .eq => ab).2)) =
        (((binomialPairPMF N hp hq).map (fun xy => compare xy.1 xy.2)).map (· == Ordering.lt)).bind
          fun b =>
            ((evalOracle O (repeatBitTrials N m)).map Prod.snd).map fun k =>
              if b then k + 1 else k := by
      symm
      rw [PMF.bind_map]
      symm
      congr 1; funext o
      cases o <;> simp [Function.comp_def, PMF.map]
    rw [hstep, ih]
    have hcoin :
        ((binomialPairPMF N hp hq).map (fun xy => compare xy.1 xy.2)).map (· == Ordering.lt) =
          Cslib.Probability.PMF.coin ⟨r, hr⟩ := by
      refine Cslib.Probability.PMF.ext_bool ?_
      rw [Cslib.Probability.PMF.coin_apply, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
      rw [PMF.map_apply, tsum_eq_single Ordering.lt]
      · simp
      · intro o ho; cases o <;> simp_all
    rw [hcoin, binomialPMF]

private theorem exp_neg_81_div_32_lt : Real.exp (-(81 : ℝ) / 32) < 1 / 6 := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (81 : ℝ) / 32) (by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  have hgt : (6 : ℝ) < Real.exp ((81 : ℝ) / 32) := by norm_num at hsum; linarith
  rw [show -(81 : ℝ) / 32 = -((81 : ℝ) / 32) by ring, Real.exp_neg,
    inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
  linarith

private theorem exp_neg_2_bound : (74 : ℝ) / 100 < (1 - Real.exp (-2)) ^ 2 := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  have hgt : (109 : ℝ) / 15 ≤ Real.exp 2 := by norm_num at hsum; linarith
  have hinv : Real.exp (-2) ≤ 15 / 109 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith
  nlinarith

private theorem exp_soundness_lt : Real.exp (-2 * (736 / 100 : ℝ) ^ 2 / 64) < 1 / 3 := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (2 * (736 / 100 : ℝ) ^ 2 / 64)) (by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  have hgt : (3 : ℝ) < Real.exp (2 * (736 / 100 : ℝ) ^ 2 / 64) := by norm_num at hsum; linarith
  rw [show -2 * (736 / 100 : ℝ) ^ 2 / 64 = -(2 * (736 / 100 : ℝ) ^ 2 / 64) by ring, Real.exp_neg,
    inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
  linarith

/-- Completeness of `singleBitChiSqProg N` for every `N : ℕ`: when `p = q`, it accepts with
probability at least `2 / 3` (`lemma:single-bit-chi-square-test`, `main.tex:601`). -/
theorem singleBitChiSqProg_complete (N : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (2 / 3 : ℝ) ≤
      acceptProb (OracleComp.sumHandler (sampleOracle (bernoulliPMF p hp))
        (sampleOracle (bernoulliPMF p hp))) (singleBitChiSqProg N) := by
  set O := OracleComp.sumHandler (sampleOracle (bernoulliPMF p hp))
      (sampleOracle (bernoulliPMF p hp))
  set μ_ab := evalOracle O (repeatBitTrials N 64)
  set rgt := ((binomialPairPMF N hp hp).map (fun xy => compare xy.1 xy.2) Ordering.gt).toReal
  set rlt := ((binomialPairPMF N hp hp).map (fun xy => compare xy.1 xy.2) Ordering.lt).toReal
  have hr_eq : rgt = rlt := by
    have hswap : (binomialPairPMF N hp hp).map Prod.swap = binomialPairPMF N hp hp :=
      binomialPairPMF_map_swap N hp hp
    simp only [rgt, rlt]
    congr 1
    calc (binomialPairPMF N hp hp).map (fun xy => compare xy.1 xy.2) Ordering.gt
        = ((binomialPairPMF N hp hp).map Prod.swap).map (fun xy => compare xy.1 xy.2) Ordering.gt :=
          by rw [hswap]
      _ = (binomialPairPMF N hp hp).map (fun xy => compare xy.2 xy.1) Ordering.gt := by
          rw [PMF.map_comp]; rfl
      _ = (binomialPairPMF N hp hp).map (fun xy => compare xy.1 xy.2) Ordering.lt := by
          simp only [PMF.map_apply]
          refine tsum_congr fun xy => ?_
          have hiff : (Ordering.gt = compare xy.2 xy.1) ↔ (Ordering.lt = compare xy.1 xy.2) := by
            rw [eq_comm (a := Ordering.gt), eq_comm (a := Ordering.lt),
              compare_gt_iff_gt, compare_lt_iff_lt]
          by_cases h : Ordering.lt = compare xy.1 xy.2
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
          · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  have hr_sum_le : rgt + rlt ≤ 1 := by
    have h := PMF.tsum_coe ((binomialPairPMF N hp hp).map (fun xy => compare xy.1 xy.2))
    rw [tsum_fintype] at h
    have hfin : ∑ o : Ordering, ((binomialPairPMF N hp hp).map (fun xy => compare xy.1 xy.2) o) =
        ((binomialPairPMF N hp hp).map (fun xy => compare xy.1 xy.2) Ordering.lt) +
        ((binomialPairPMF N hp hp).map (fun xy => compare xy.1 xy.2) Ordering.eq) +
        ((binomialPairPMF N hp hp).map (fun xy => compare xy.1 xy.2) Ordering.gt) := by
      have huniv : (Finset.univ : Finset Ordering) = {Ordering.lt, Ordering.eq, Ordering.gt} := by
        ext o; cases o <;> simp
      rw [huniv]
      simp [add_assoc]
    have hle : ((binomialPairPMF N hp hp).map (fun xy => compare xy.1 xy.2) Ordering.gt) +
        ((binomialPairPMF N hp hp).map (fun xy => compare xy.1 xy.2) Ordering.lt) ≤ 1 := by
      rw [← h]
      calc _ ≤ ((binomialPairPMF N hp hp).map (fun xy => compare xy.1 xy.2) Ordering.lt) +
            ((binomialPairPMF N hp hp).map (fun xy => compare xy.1 xy.2) Ordering.eq) +
            ((binomialPairPMF N hp hp).map (fun xy => compare xy.1 xy.2) Ordering.gt) := by
              rw [add_comm _ (PMF.map _ _ Ordering.lt)]
              gcongr
              exact le_self_add
        _ = _ := hfin.symm
    have hto := ENNReal.toReal_mono ENNReal.one_ne_top hle
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at hto
    exact hto
  have hrgt_le : rgt ≤ 1 / 2 := by linarith
  have hrlt_le : rlt ≤ 1 / 2 := by linarith
  have hrgt_I : rgt ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toReal_apply_le_one _ _⟩
  have hrlt_I : rlt ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toReal_apply_le_one _ _⟩
  have htail : ∀ {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1), r ≤ 1 / 2 →
      ((binomialPMF 64 r hr).toOuterMeasure {k : ℕ | 41 ≤ k}).toReal < 1 / 6 := by
    intro r hr hrhalf
    classical
    rw [binomialPMF_toOuterMeasure_toReal]
    simp_rw [binomialPMF_apply_toReal]
    have hsub :
        (Finset.range (64 + 1)).filter (fun k : ℕ => k ∈ ({k : ℕ | 41 ≤ k} : Set ℕ)) ⊆
          (Finset.range (64 + 1)).filter (fun k : ℕ => (9 : ℝ) ≤ (k : ℝ) - (64 : ℕ) * r) := by
      intro k hk
      simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hk ⊢
      refine ⟨hk.1, ?_⟩
      have hk41 : (41 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.2
      norm_num
      linarith
    have hle1 :
        ∑ k ∈ (Finset.range (64 + 1)).filter (fun k : ℕ => k ∈ ({k : ℕ | 41 ≤ k} : Set ℕ)),
            ((64 : ℕ).choose k : ℝ) * r ^ k * (1 - r) ^ (64 - k) ≤
          ∑ k ∈ (Finset.range (64 + 1)).filter (fun k : ℕ => (9 : ℝ) ≤ (k : ℝ) - (64 : ℕ) * r),
            ((64 : ℕ).choose k : ℝ) * r ^ k * (1 - r) ^ (64 - k) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => ?_
      have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
      have hr0 : 0 ≤ r := hr.1
      positivity
    have hhoeff := Cslib.sum_filter_le_sub_choose_mul_pow_le 64 hr.1 hr.2 (t := 9) (by norm_num)
    have hexp_eq : Real.exp (-2 * (9 : ℝ) ^ 2 / (64 : ℕ)) = Real.exp (-(81 : ℝ) / 32) := by
      congr 1; norm_num
    rw [hexp_eq] at hhoeff
    exact lt_of_le_of_lt (le_trans hle1 hhoeff) exp_neg_81_div_32_lt
  have hrej :
      (evalOracle O (singleBitChiSqProg N) false).toReal ≤
        ((μ_ab.map Prod.fst).toOuterMeasure {k | 41 ≤ k}).toReal +
        ((μ_ab.map Prod.snd).toOuterMeasure {k | 41 ≤ k}).toReal := by
    have hmap : evalOracle O (singleBitChiSqProg N) =
        μ_ab.map (fun ab => decide (ab.1 ≤ 40 ∧ ab.2 ≤ 40)) := by
      simp only [singleBitChiSqProg, evalOracle_bind, evalOracle_pure, μ_ab]
      rfl
    rw [hmap]
    have hfalse : (μ_ab.map (fun ab => decide (ab.1 ≤ 40 ∧ ab.2 ≤ 40))) false =
        μ_ab.toOuterMeasure ({ab : ℕ × ℕ | 41 ≤ ab.1} ∪ {ab : ℕ × ℕ | 41 ≤ ab.2}) := by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      congr 1
      ext ⟨a, b⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not, not_and_or,
        not_le, Set.mem_union, Set.mem_ofPred_eq]
      omega
    rw [hfalse]
    have hunion :
        μ_ab.toOuterMeasure ({ab : ℕ × ℕ | 41 ≤ ab.1} ∪ {ab : ℕ × ℕ | 41 ≤ ab.2}) ≤
          μ_ab.toOuterMeasure {ab : ℕ × ℕ | 41 ≤ ab.1} +
          μ_ab.toOuterMeasure {ab : ℕ × ℕ | 41 ≤ ab.2} := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
        ← tsum_add]
      refine tsum_le_tsum fun ab => ?_
      simp only [Set.indicator_apply, Set.mem_union, Set.mem_ofPred_eq]
      by_cases h1 : 41 ≤ ab.1 <;> by_cases h2 : 41 ≤ ab.2 <;> simp [h1, h2]
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
        Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩) hunion
    rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at hto
    simpa [PMF.toOuterMeasure_map_apply] using hto
  have hfst := evalOracle_repeatBitTrials_fst N 64 hp hp
  have hsnd := evalOracle_repeatBitTrials_snd N 64 hp hp
  rw [hfst, hsnd] at hrej
  have h1 := htail hrgt_I hrgt_le
  have h2 := htail hrlt_I hrlt_le
  have hacc := rejectProb_eq_one_sub O (singleBitChiSqProg N)
  linarith

/-- Soundness of `singleBitChiSqTest ε` (`lemma:single-bit-chi-square-test`, `main.tex:603`):
if `ε > 0` and `χ²(p, q) > ε`, then it rejects with probability at least `2 / 3` (i.e. accepts
with probability at most `1 / 3`). -/
theorem singleBitChiSqTest_sound {ε p q : ℝ} (hε : 0 < ε) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hchi : ε < singleBitChiSq p q) :
    acceptProb (OracleComp.sumHandler (sampleOracle (bernoulliPMF p hp))
        (sampleOracle (bernoulliPMF q hq))) (singleBitChiSqTest ε) ≤ 1 / 3 := by
  set N := Nat.ceil (24 / ε)
  set O := OracleComp.sumHandler (sampleOracle (bernoulliPMF p hp))
      (sampleOracle (bernoulliPMF q hq))
  set μ_ab := evalOracle O (repeatBitTrials N 64)
  have hN_ge : 24 / ε ≤ (N : ℝ) := Nat.le_ceil (24 / ε)
  have hchiN : (2 : ℝ) ≤ (1 / 12 : ℝ) * singleBitChiSq p q * (N : ℝ) := by
    have hmul : 24 ≤ singleBitChiSq p q * (N : ℝ) := by
      have h1 : 24 = ε * (24 / ε) := by field_simp [ne_of_gt hε]
      calc (24 : ℝ) = ε * (24 / ε) := h1
        _ ≤ singleBitChiSq p q * (N : ℝ) :=
            mul_le_mul (le_of_lt hchi) hN_ge (by positivity) (singleBitChiSq_nonneg hp hq)
    linarith
  have hexp_le : Real.exp (-(1 / 12 : ℝ) * singleBitChiSq p q * (N : ℝ)) ≤ Real.exp (-2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hsq_ge : (74 : ℝ) / 100 <
      (1 - Real.exp (-(1 / 12 : ℝ) * singleBitChiSq p q * (N : ℝ))) ^ 2 := by
    have hnn : 0 ≤ 1 - Real.exp (-2) := by
      have : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    have hle : 1 - Real.exp (-2) ≤
        1 - Real.exp (-(1 / 12 : ℝ) * singleBitChiSq p q * (N : ℝ)) := by linarith
    have hsq : (1 - Real.exp (-2)) ^ 2 ≤
        (1 - Real.exp (-(1 / 12 : ℝ) * singleBitChiSq p q * (N : ℝ))) ^ 2 := by nlinarith
    exact lt_of_lt_of_le exp_neg_2_bound hsq
  have h3 := chiSquare_helper_3 hp hq N
  have hpne : p ≠ q := by
    intro h; subst h; rw [singleBitChiSq_self] at hchi; linarith
  have hhoeff_low : ∀ {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1), (74 : ℝ) / 100 < r →
      ((binomialPMF 64 r hr).toOuterMeasure {k : ℕ | k ≤ 40}).toReal < 1 / 3 := by
    intro r hr hr74
    classical
    rw [binomialPMF_toOuterMeasure_toReal]
    simp_rw [binomialPMF_apply_toReal]
    have hsub :
        (Finset.range (64 + 1)).filter (fun k : ℕ => k ∈ ({k : ℕ | k ≤ 40} : Set ℕ)) ⊆
          (Finset.range (64 + 1)).filter
            (fun k : ℕ => (736 / 100 : ℝ) ≤ (64 : ℕ) * r - (k : ℝ)) := by
      intro k hk
      simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hk ⊢
      refine ⟨hk.1, ?_⟩
      have hk40 : (k : ℝ) ≤ 40 := by exact_mod_cast hk.2
      norm_num
      linarith
    have hle1 :
        ∑ k ∈ (Finset.range (64 + 1)).filter (fun k : ℕ => k ∈ ({k : ℕ | k ≤ 40} : Set ℕ)),
            ((64 : ℕ).choose k : ℝ) * r ^ k * (1 - r) ^ (64 - k) ≤
          ∑ k ∈ (Finset.range (64 + 1)).filter
              (fun k : ℕ => (736 / 100 : ℝ) ≤ (64 : ℕ) * r - (k : ℝ)),
            ((64 : ℕ).choose k : ℝ) * r ^ k * (1 - r) ^ (64 - k) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => ?_
      have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
      have hr0 : 0 ≤ r := hr.1
      positivity
    have hhoeff := Cslib.sum_filter_le_mul_sub_choose_mul_pow_le 64 hr.1 hr.2
      (t := 736 / 100) (by norm_num)
    exact lt_of_le_of_lt (le_trans hle1 hhoeff) (by simpa using exp_soundness_lt)
  have hacc_le_fst :
      acceptProb O (singleBitChiSqTest ε) ≤
        ((μ_ab.map Prod.fst).toOuterMeasure {k : ℕ | k ≤ 40}).toReal := by
    have hmap : evalOracle O (singleBitChiSqTest ε) =
        μ_ab.map (fun ab => decide (ab.1 ≤ 40 ∧ ab.2 ≤ 40)) := by
      simp only [singleBitChiSqTest, singleBitChiSqProg, evalOracle_bind, evalOracle_pure, μ_ab]
      rfl
    rw [acceptProb_eq_toReal, hmap, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ_ab fun ab hab => ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq] at hab
    exact hab.1
  have hacc_le_snd :
      acceptProb O (singleBitChiSqTest ε) ≤
        ((μ_ab.map Prod.snd).toOuterMeasure {k : ℕ | k ≤ 40}).toReal := by
    have hmap : evalOracle O (singleBitChiSqTest ε) =
        μ_ab.map (fun ab => decide (ab.1 ≤ 40 ∧ ab.2 ≤ 40)) := by
      simp only [singleBitChiSqTest, singleBitChiSqProg, evalOracle_bind, evalOracle_pure, μ_ab]
      rfl
    rw [acceptProb_eq_toReal, hmap, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ_ab fun ab hab => ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq] at hab
    exact hab.2
  rcases lt_or_gt_of_ne hpne with hlt | hgt
  · have hprob :
        ((binomialPairPMF N hp hq).map (fun xy => compare xy.1 xy.2) Ordering.lt).toReal =
          ((binomialPairPMF N hp hq).toOuterMeasure
            {xy : ℕ × ℕ | compare (xy.1 : ℝ) (xy.2 : ℝ) = compare p q}).toReal := by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      congr 2
      ext xy
      have hcmp : compare p q = Ordering.lt := compare_lt_iff_lt.mpr hlt
      simp [hcmp, compare_lt_iff_lt]
    rw [evalOracle_repeatBitTrials_snd N 64 hp hq] at hacc_le_snd
    exact le_trans hacc_le_snd (le_of_lt (hhoeff_low _ (by linarith)))
  · have hprob :
        ((binomialPairPMF N hp hq).map (fun xy => compare xy.1 xy.2) Ordering.gt).toReal =
          ((binomialPairPMF N hp hq).toOuterMeasure
            {xy : ℕ × ℕ | compare (xy.1 : ℝ) (xy.2 : ℝ) = compare p q}).toReal := by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      congr 2
      ext xy
      have hcmp : compare p q = Ordering.gt := compare_gt_iff_gt.mpr hgt
      simp [hcmp, compare_gt_iff_gt]
    rw [evalOracle_repeatBitTrials_fst N 64 hp hq] at hacc_le_fst
    exact le_trans hacc_le_fst (le_of_lt (hhoeff_low _ (by linarith)))

/-- **Lemma 4.3** (`lemma:single-bit-chi-square-test`, `main.tex:378, 591-604`):
for every `ε > 0`, `singleBitChiSqTest ε` distinguishes `p = q` from `χ²(p, q) > ε` with
probability at least `2/3` using at most `128 * ⌈24 / ε⌉` (`O(1 / ε)`) samples. -/
theorem single_bit_chi_square_test (ε : ℝ) (hε : 0 < ε) :
    (singleBitChiSqTest ε).IsQueryBounded (128 * Nat.ceil (24 / ε)) ∧
      (∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1),
        (2 / 3 : ℝ) ≤ acceptProb (OracleComp.sumHandler (sampleOracle (bernoulliPMF p hp))
          (sampleOracle (bernoulliPMF p hp))) (singleBitChiSqTest ε)) ∧
      (∀ (p q : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1),
        ε < singleBitChiSq p q →
        acceptProb (OracleComp.sumHandler (sampleOracle (bernoulliPMF p hp))
          (sampleOracle (bernoulliPMF q hq))) (singleBitChiSqTest ε) ≤ 1 / 3) :=
  ⟨isQueryBounded_singleBitChiSqTest ε,
    fun _ hp => singleBitChiSqProg_complete _ hp,
    fun _ _ hp hq hchi => singleBitChiSqTest_sound hε hp hq hchi⟩

end Papers.arxiv_2408_02347
