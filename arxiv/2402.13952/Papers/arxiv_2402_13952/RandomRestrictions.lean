module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejata Kishor Bhattacharya,
   "Aaronson-Ambainis Conjecture Is True For Random Restrictions", arXiv:2402.13952,
   https://arxiv.org/abs/2402.13952. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13952.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Restriction Lemmas

Proves Lemmas 5.3, 5.4, and 5.5 (`main.tex:280-349`) unconditionally under standard Lean axioms,
together with a compiling counterexample documenting the Chernoff exponent discrepancy in the
literal statement of Lemma 5.3 (`main.tex:280-284`).

* **Lemma 5.3 (repaired)** (`bounded_tail_repaired`): for `C ≥ 1`, `d ≥ 2`, and degree-`≤ d`
  `f`, a random restriction with survival probability `log d / (C d)` has expected Fourier tail
  above `⌊log d⌋` at most `exp (-(log C - 1) log d) · Var[f]`.
* **Lemma 5.3 (counterexample)** (`not_bounded_tail_literal`): for every `d ≥ 2` and arbitrarily
  large `C`, the literal bound `exp (-C log d / 8) · Var[f]` fails on the parity function
  `chi ℝ univ` on `d` bits.
* **Lemma 5.4** (`variance_of_random_restriction`): `E[Var[f_ρ]] ≥ p · Var[f]`.
* **Lemma 5.5** (`level_one_of_random_restriction`): keeping coordinates outside `J` alive with
  probability `2^(-k)` puts at least `μ / 20` expected Fourier mass on level 1 whenever
  `∑_{2^k ≤ |T \ J| < 2^(k+1)} f̂(T)² ≥ μ`.
-/

public section

namespace Papers.arxiv_2402_13952

open Finset Cslib Cslib.BitString
open scoped BigOperators

section RandomRestrictions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Lemma 5.4: Random restrictions preserve variance -/

/-- **Lemma 5.4** (`lemma:variance_of_random_restriction`, `main.tex:307-322`):
for any `f : (ι → Bool) → ℝ` and survival probability `p ∈ [0, 1]`,
`E[Var[f_ρ]] ≥ p · Var[f]`. -/
theorem variance_of_random_restriction {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (ι → Bool) → ℝ) :
    p * variance f ≤ randomRestrictionExpect p fun S y ↦ variance (restrict S y f) := by
  have hexp : randomRestrictionExpect p (fun S y ↦ variance (restrict S y f)) =
      ∑ U : Finset ι, (1 - (1 - p) ^ #U) * fourierCoeff f U ^ 2 := by
    have hinner (S : Finset ι) :
        𝔼 y, variance (restrict S y f) =
          ∑ U : Finset ι,
            (if (U ∩ S).Nonempty then (1 : ℝ) else 0) * fourierCoeff f U ^ 2 := by
      rw [expect_variance_restrict, sum_filter]
      refine sum_congr rfl fun U _ ↦ ?_
      by_cases h : (U ∩ S).Nonempty <;> simp [h]
    rw [randomRestrictionExpect_eq_bernoulliAverage_of_expect_eq p hinner, bernoulliAverage_sum]
    refine sum_congr rfl fun U _ ↦ ?_
    have hiff (s : ι → Bool) :
        (U ∩ aliveSet s).Nonempty ↔ ∃ i, decide (i ∈ U) = true ∧ s i = true := by
      simp [Finset.Nonempty]
    have hmul : (fun s : ι → Bool ↦
        (if (U ∩ aliveSet s).Nonempty then (1 : ℝ) else 0) * fourierCoeff f U ^ 2) =
        fun s ↦ fourierCoeff f U ^ 2 *
          (if ∃ i, decide (i ∈ U) = true ∧ s i = true then (1 : ℝ) else 0) := by
      funext s
      simp only [hiff s]
      ring
    rw [hmul, bernoulliAverage_const_mul, bernoulliAverage_hits, mul_comm]
    congr 2
    simp [BitString.weight]
  rw [hexp, variance_eq_sum_fourierCoeff_sq, mul_sum, sum_filter]
  refine sum_le_sum fun U _ ↦ ?_
  by_cases hU : U = ∅
  · subst hU
    simp
  · rw [ite_eq_left hU]
    have hcard : 1 ≤ #U := card_pos.2 (nonempty_iff_ne_empty.2 hU)
    have hpow : (1 - p) ^ #U ≤ 1 - p := by
      calc (1 - p) ^ #U ≤ (1 - p) ^ 1 := pow_le_pow_of_le_one (by linarith) (by linarith) hcard
        _ = 1 - p := pow_one _
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-! ### Lemma 5.3: Fourier tail of a random restriction via multiplicative Chernoff -/

/-- Direct multiplicative Chernoff bound for `bernoulliAverage p` on `#(U ∩ aliveSet s)`. -/
private theorem bernoulliAverage_card_inter_ge_le {p t M : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : 0 ≤ t) (U : Finset ι) :
    bernoulliAverage p (fun s : ι → Bool ↦ indicatorReal (M ≤ (#(U ∩ aliveSet s) : ℝ))) ≤
      Real.exp (-t * M + (#U : ℝ) * p * (Real.exp t - 1)) := by
  have hpt (s : ι → Bool) :
      indicatorReal (M ≤ (#(U ∩ aliveSet s) : ℝ)) ≤
        Real.exp (-t * M) * Real.exp (t * (#(U ∩ aliveSet s) : ℝ)) := by
    rw [← Real.exp_add]
    by_cases h : M ≤ (#(U ∩ aliveSet s) : ℝ)
    · rw [indicatorReal_of_true h]
      exact Real.one_le_exp (by nlinarith)
    · rw [indicatorReal_of_false h]
      exact (Real.exp_pos _).le
  have hprod_eq (s : ι → Bool) :
      Real.exp (t * (#(U ∩ aliveSet s) : ℝ)) =
        ∏ i : ι, if i ∈ U then (if s i then Real.exp t else 1) else 1 := by
    have hcard : (#(U ∩ aliveSet s) : ℝ) = ∑ i ∈ U, if s i = true then (1 : ℝ) else 0 := by
      rw [show U ∩ aliveSet s = U.filter (fun i ↦ s i = true) by ext i; simp, ← sum_boole]
    rw [hcard, mul_sum, Real.exp_sum, ← Fintype.prod_ite_mem U]
    refine prod_congr rfl fun i _ ↦ ?_
    split_ifs with hi hs
    · simp
    · simp
    · rfl
  have hmgf : bernoulliAverage p (fun s : ι → Bool ↦ Real.exp (t * (#(U ∩ aliveSet s) : ℝ))) ≤
      Real.exp ((#U : ℝ) * p * (Real.exp t - 1)) := by
    simp_rw [hprod_eq]
    rw [bernoulliAverage_prod p (fun i b ↦ if i ∈ U then if b then Real.exp t else 1 else 1)]
    have hprod_eq' : (∏ i : ι,
        ((1 - p) * (if i ∈ U then if false = true then Real.exp t else (1 : ℝ) else 1) +
          p * (if i ∈ U then if true = true then Real.exp t else 1 else 1))) =
        ∏ i : ι, if i ∈ U then 1 + p * (Real.exp t - 1) else 1 := by
      refine prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ U
      · simp [hi]; ring
      · simp [hi]
    rw [hprod_eq', Fintype.prod_ite_mem, prod_const]
    have h1 : 0 ≤ 1 + p * (Real.exp t - 1) := by
      have : 1 ≤ Real.exp t := Real.one_le_exp ht
      nlinarith
    calc (1 + p * (Real.exp t - 1)) ^ #U
        ≤ (Real.exp (p * (Real.exp t - 1))) ^ #U :=
          pow_le_pow_left₀ h1 (by linarith [Real.add_one_le_exp (p * (Real.exp t - 1))]) #U
      _ = Real.exp ((#U : ℝ) * p * (Real.exp t - 1)) := by
          rw [← Real.exp_nat_mul]; ring_nf
  calc bernoulliAverage p (fun s : ι → Bool ↦ indicatorReal (M ≤ (#(U ∩ aliveSet s) : ℝ)))
      ≤ bernoulliAverage p
          (fun s ↦ Real.exp (-t * M) * Real.exp (t * (#(U ∩ aliveSet s) : ℝ))) :=
        bernoulliAverage_mono hp0 hp1 hpt
    _ = Real.exp (-t * M) *
          bernoulliAverage p (fun s ↦ Real.exp (t * (#(U ∩ aliveSet s) : ℝ))) :=
        bernoulliAverage_const_mul _ _ _
    _ ≤ Real.exp (-t * M) * Real.exp ((#U : ℝ) * p * (Real.exp t - 1)) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-t * M + (#U : ℝ) * p * (Real.exp t - 1)) := (Real.exp_add _ _).symm

/-- **Lemma 5.3 (repaired Chernoff exponent)** (`lemma:bounded_tail`, `main.tex:280-305`):
for any `C ≥ 1`, `d ≥ 2`, and degree-`≤ d` function `f`, a random restriction with survival
probability `p = log d / (C d)` satisfies
`E[∑_{|T| > ⌊log d⌋} f_ρ̂(T)²] ≤ exp (-(log C - 1) log d) · Var[f]`. -/
theorem bounded_tail_repaired {d : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 1 ≤ C)
    {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι d) :
    randomRestrictionExpect (Real.log d / (C * d))
        (fun S y ↦ ∑ T with ⌊Real.log d⌋₊ < #T, fourierCoeff (restrict S y f) T ^ 2) ≤
      Real.exp (-(Real.log C - 1) * Real.log d) * variance f := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hlogd : 0 < Real.log d := Real.log_pos hd_gt1
  have hC_pos : 0 < C := by linarith
  set p := Real.log d / (C * d) with hp
  have hp0 : 0 ≤ p := div_nonneg hlogd.le (by positivity)
  have hlogd_le : Real.log d ≤ d := by linarith [Real.log_le_sub_one_of_pos hd_pos]
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one (by positivity)]
    nlinarith
  set k := ⌊Real.log d⌋₊
  have hexp : randomRestrictionExpect p
      (fun S y ↦ ∑ T with k < #T, fourierCoeff (restrict S y f) T ^ 2) =
      ∑ U : Finset ι,
        bernoulliAverage p (fun s ↦ indicatorReal (k < #(U ∩ aliveSet s))) *
          fourierCoeff f U ^ 2 := by
    have hinner (S : Finset ι) :
        𝔼 y, ∑ T with k < #T, fourierCoeff (restrict S y f) T ^ 2 =
          ∑ U : Finset ι,
            indicatorReal (k < #(U ∩ S)) * fourierCoeff f U ^ 2 := by
      rw [expect_sum_tail_restrict, sum_filter]
      refine sum_congr rfl fun U _ ↦ ?_
      by_cases h : k < #(U ∩ S) <;> simp [h]
    rw [randomRestrictionExpect_eq_bernoulliAverage_of_expect_eq p hinner, bernoulliAverage_sum]
    refine sum_congr rfl fun U _ ↦ ?_
    have hmul : (fun s : ι → Bool ↦
        indicatorReal (k < #(U ∩ aliveSet s)) * fourierCoeff f U ^ 2) =
        fun s ↦ fourierCoeff f U ^ 2 * indicatorReal (k < #(U ∩ aliveSet s)) :=
      funext fun _ ↦ mul_comm _ _
    rw [hmul, bernoulliAverage_const_mul, mul_comm]
  rw [hexp, variance_eq_sum_fourierCoeff_sq, mul_sum, sum_filter]
  have hdeg := mem_lowDegree_iff_fourierCoeff_eq_zero.1 hf
  refine sum_le_sum fun U _ ↦ ?_
  by_cases hU : U = ∅
  · subst hU
    simp [indicatorReal_of_false, bernoulliAverage_const]
  · rw [ite_eq_left hU]
    by_cases hUd : d < #U
    · simp [hdeg U hUd]
    · push Not at hUd
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hmono : bernoulliAverage p (fun s ↦ indicatorReal (k < #(U ∩ aliveSet s))) ≤
          bernoulliAverage p (fun s ↦ indicatorReal (Real.log d ≤ (#(U ∩ aliveSet s) : ℝ))) := by
        refine bernoulliAverage_mono hp0 hp1 fun s ↦ indicatorReal_mono fun hlt ↦ ?_
        have h1 : Real.log d < (#(U ∩ aliveSet s) : ℝ) := (Nat.floor_lt hlogd.le).1 hlt
        exact h1.le
      refine hmono.trans ?_
      refine (bernoulliAverage_card_inter_ge_le hp0 hp1 (Real.log_nonneg hC) U).trans ?_
      apply Real.exp_le_exp.2
      rw [Real.exp_log hC_pos]
      have hU_le : (#U : ℝ) ≤ d := by exact_mod_cast hUd
      have hUp : (#U : ℝ) * p * (C - 1) ≤ Real.log d := by
        have h1 : (#U : ℝ) * p * (C - 1) ≤ (d : ℝ) * p * (C - 1) := by gcongr
        have h2 : (d : ℝ) * p * (C - 1) = Real.log d * ((C - 1) / C) := by
          rw [hp]; field_simp
        have h3 : (C - 1) / C ≤ 1 := by
          rw [div_le_one hC_pos]; linarith
        calc (#U : ℝ) * p * (C - 1) ≤ Real.log d * ((C - 1) / C) := by linarith
          _ ≤ Real.log d * 1 := mul_le_mul_of_nonneg_left h3 hlogd.le
          _ = Real.log d := mul_one _
      linarith

/-- **Counterexample to the literal Chernoff exponent in Lemma 5.3** (`main.tex:280-284`):
for every degree `d ≥ 2` and every threshold `C₀`, there exists `C ≥ max C₀ 2` and a degree-`d`
function `f = chi ℝ univ` on `d` coordinates whose expected Fourier tail above `⌊log d⌋` under
survival probability `log d / (C d)` strictly exceeds `exp (-C log d / 8) · Var[f]`. -/
theorem not_bounded_tail_literal (d : ℕ) (hd : 2 ≤ d) (C₀ : ℝ) :
    ∃ C : ℝ, C₀ ≤ C ∧ 1 < C ∧
      ∃ f : (Fin d → Bool) → ℝ, f ∈ lowDegree ℝ (Fin d) d ∧
        Real.exp (-C * Real.log d / 8) * variance f <
          randomRestrictionExpect (Real.log d / (C * d))
            (fun S y ↦ ∑ T with ⌊Real.log d⌋₊ < #T, fourierCoeff (restrict S y f) T ^ 2) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hlogd : 0 < Real.log d := Real.log_pos hd_gt1
  set r := ⌊Real.log d⌋₊ + 1
  have hr_le : r ≤ d := by
    have hlt : Real.log d < d := by
      have h := Real.add_one_lt_exp (by linarith : (d : ℝ) - 1 ≠ 0)
      have h1 : (d : ℝ) < Real.exp ((d : ℝ) - 1) := by linarith
      have h2 := Real.log_lt_log hd_pos h1
      rw [Real.log_exp] at h2
      linarith
    have hfl : ⌊Real.log d⌋₊ < d := (Nat.floor_lt hlogd.le).2 hlt
    omega
  set f : (Fin d → Bool) → ℝ := chi ℝ univ
  have hf_deg : f ∈ lowDegree ℝ (Fin d) d := by
    simpa [Fintype.card_fin] using chi_mem_lowDegree (F := ℝ) (univ : Finset (Fin d))
  have hf_var : variance f = 1 := by
    rw [variance_eq_sum_fourierCoeff_sq, sum_filter]
    rw [sum_eq_single univ]
    · have hne : (univ : Finset (Fin d)) ≠ ∅ := by
        rw [← card_pos.trans nonempty_iff_ne_empty, card_univ, Fintype.card_fin]; omega
      simp [f, hne, fourierCoeff_chi]
    · intro U _ hU
      simp [f, fourierCoeff_chi, hU.symm]
    · simp
  -- Choose `C` large enough so `C ^ r * exp (-C log d / 8) < (log d / (2 d)) ^ r * (1 / 2) ^ d`.
  set α := (Real.log d / (2 * d)) ^ r * (1 / 2 : ℝ) ^ d
  have hα : 0 < α := by positivity
  set β := Real.log d / 8
  have hβ : 0 < β := by positivity
  set K : ℝ := (((r + 1).factorial : ℝ) / (β ^ (r + 1) * α)) + 1
  set C : ℝ := max (max C₀ 2) K
  have hC0 : C₀ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : 2 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCK : K ≤ C := le_max_right _ _
  have hC_pos : 0 < C := by linarith
  refine ⟨C, hC0, by linarith, f, hf_deg, ?_⟩
  rw [hf_var, mul_one]
  set p := Real.log d / (C * d) with hp
  have hp0 : 0 ≤ p := div_nonneg hlogd.le (by positivity)
  have hlogd_le_d : Real.log d ≤ d := by linarith [Real.log_le_sub_one_of_pos hd_pos]
  have hp_half : p ≤ 1 / 2 := by
    rw [hp, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hp1 : p ≤ 1 := by linarith
  -- Lower bound the expectation by the single mask `s_R` selecting `{0, ..., r - 1}`.
  set sR : Fin d → Bool := fun i ↦ decide (i.val < r)
  have hsR_card : #(aliveSet sR) = r := by
    have h : aliveSet sR = univ.filter (fun i : Fin d ↦ i.val < r) := by
      ext i; simp [sR]
    rw [h, Fin.card_filter_val_lt, min_eq_right hr_le]
  have hweight_sR : α / C ^ r ≤ bernoulliWeight p sR := by
    rw [bernoulliWeight_eq_pow_mul_pow, Fintype.card_fin]
    have hw : BitString.weight sR = r := by
      rw [← card_aliveSet_eq_weight, hsR_card]
    rw [hw]
    have hp_ge : Real.log d / (2 * d) / C ≤ p := by
      rw [hp]
      have : Real.log d / (2 * d) / C = Real.log d / (2 * (C * d)) := by ring
      rw [this]
      exact div_le_div_of_nonneg_left hlogd.le (by positivity) (by nlinarith)
    have h1p : (1 / 2 : ℝ) ≤ 1 - p := by linarith
    calc α / C ^ r = (Real.log d / (2 * d) / C) ^ r * (1 / 2 : ℝ) ^ d := by
            simp only [α, div_pow]; ring
      _ ≤ p ^ r * (1 / 2 : ℝ) ^ (d - r) := by
            refine mul_le_mul (pow_le_pow_left₀ (by positivity) hp_ge r)
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le d r))
              (by positivity) (by positivity)
      _ ≤ p ^ r * (1 - p) ^ (d - r) := by gcongr
  have htail_ge : bernoulliWeight p sR ≤
      randomRestrictionExpect p
        (fun S y ↦ ∑ T with ⌊Real.log d⌋₊ < #T, fourierCoeff (restrict S y f) T ^ 2) := by
    have hinner (S : Finset (Fin d)) :
        𝔼 y, ∑ T with ⌊Real.log d⌋₊ < #T, fourierCoeff (restrict S y f) T ^ 2 =
          if ⌊Real.log d⌋₊ < #S then (1 : ℝ) else 0 := by
      rw [expect_sum_tail_restrict, sum_filter, sum_eq_single univ]
      · simp [f, fourierCoeff_chi]
      · intro U _ hU; simp [f, fourierCoeff_chi, hU.symm]
      · simp
    have hle := bernoulliWeight_mul_expect_le_randomRestrictionExpect hp0 hp1
      (F := fun S y ↦ ∑ T with ⌊Real.log d⌋₊ < #T, fourierCoeff (restrict S y f) T ^ 2)
      (fun S ↦ by rw [hinner S]; split_ifs <;> norm_num) sR
    rw [hinner (aliveSet sR), hsR_card, ite_eq_left (by omega : ⌊Real.log d⌋₊ < r), mul_one] at hle
    exact hle
  -- Show `exp (-C * β) < α / C ^ r` using `(C * β)^(r+1) / (r+1)! ≤ exp (C * β)`.
  have hexp_lt : Real.exp (-C * Real.log d / 8) < α / C ^ r := by
    have hpow := Real.pow_div_factorial_le_exp (C * β) (by positivity) (r + 1)
    have hfac : (0 : ℝ) < ((r + 1).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
    have h1 : C ^ r / α < (C * β) ^ (r + 1) / ((r + 1).factorial : ℝ) := by
      rw [div_lt_div_iff₀ hα hfac, mul_pow, pow_succ C r]
      have hK_lt : ((r + 1).factorial : ℝ) / (β ^ (r + 1) * α) < C := by
        have : ((r + 1).factorial : ℝ) / (β ^ (r + 1) * α) < K := by dsimp [K]; linarith
        exact this.trans_le hCK
      rw [div_lt_iff₀ (by positivity)] at hK_lt
      have hCr : (0 : ℝ) < C ^ r := by positivity
      have hmul := mul_lt_mul_of_pos_left hK_lt hCr
      linarith
    have h2 : C ^ r / α < Real.exp (C * β) := h1.trans_le hpow
    have h2' : C ^ r < Real.exp (C * β) * α := (div_lt_iff₀ hα).1 h2
    have hneg : -C * Real.log d / 8 = -(C * β) := by simp only [β]; ring
    rw [hneg, Real.exp_neg, lt_div_iff₀ (by positivity), inv_mul_eq_div,
      div_lt_iff₀ (Real.exp_pos _)]
    linarith
  exact hexp_lt.trans_le (hweight_sR.trans htail_ge)

/-! ### Lemma 5.5: Level-one Fourier mass under random restriction -/

/-- Standard elementary bound: for `N = 2^k` and `N ≤ m < 2 * N`,
`m * (1 / N) * (1 - 1 / N) ^ (m - 1) ≥ 1 / 20`. -/
private theorem dyadic_singleton_prob_ge {k m : ℕ} (hm1 : 2 ^ k ≤ m) (hm2 : m < 2 ^ (k + 1)) :
    (1 / 20 : ℝ) ≤ (m : ℝ) * ((2 : ℝ)⁻¹ ^ k) * (1 - (2 : ℝ)⁻¹ ^ k) ^ (m - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hm : m = 1 := by omega
    subst hm
    norm_num
  set N : ℕ := 2 ^ k
  have hN2 : 2 ≤ N := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    simpa [N] using this
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNm1_pos : (0 : ℝ) < (N - 1 : ℕ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hp_eq : (2 : ℝ)⁻¹ ^ k = 1 / (N : ℝ) := by simp [N, inv_pow, one_div]
  rw [hp_eq]
  have hmp : (1 : ℝ) ≤ (m : ℝ) * (1 / (N : ℝ)) := by
    rw [mul_one_div, one_le_div hN_pos]
    exact_mod_cast hm1
  have hstep : Real.exp (-1) ≤ (1 - 1 / (N : ℝ)) ^ (N - 1) := by
    have h1sub_pos : 0 < 1 - 1 / (N : ℝ) := by
      rw [sub_pos, div_lt_one hN_pos]; exact_mod_cast (by omega : 1 < N)
    have hinv_eq : (1 - 1 / (N : ℝ))⁻¹ = 1 + 1 / ((N - 1 : ℕ) : ℝ) := by
      have hNcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      rw [hNcast]
      have hNm1 : (N : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN2]
      field_simp
      ring
    have hle_exp : (1 - 1 / (N : ℝ))⁻¹ ^ (N - 1) ≤ Real.exp 1 := by
      calc (1 - 1 / (N : ℝ))⁻¹ ^ (N - 1)
          = (1 + 1 / ((N - 1 : ℕ) : ℝ)) ^ (N - 1) := by rw [hinv_eq]
        _ ≤ (Real.exp (1 / ((N - 1 : ℕ) : ℝ))) ^ (N - 1) :=
            pow_le_pow_left₀ (by positivity)
              (by linarith [Real.add_one_le_exp (1 / ((N - 1 : ℕ) : ℝ))]) _
        _ = Real.exp 1 := by
            rw [← Real.exp_nat_mul]
            congr 1
            field_simp
    rw [Real.exp_neg]
    have hinv := inv_anti₀ (pow_pos (inv_pos.2 h1sub_pos) (N - 1)) hle_exp
    rwa [← inv_pow, inv_inv] at hinv
  have hm_sub : m - 1 ≤ 2 * (N - 1) := by
    have : 2 ^ (k + 1) = 2 * N := by simp [N, pow_succ, mul_comm]
    omega
  have h1sub_nn : 0 ≤ 1 - 1 / (N : ℝ) := by
    rw [sub_nonneg, div_le_one hN_pos]; exact_mod_cast (by omega : 1 ≤ N)
  have h1sub_le1 : 1 - 1 / (N : ℝ) ≤ 1 := by linarith [div_nonneg zero_le_one hN_pos.le]
  have hexp2 : (1 / 20 : ℝ) ≤ Real.exp (-2) := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
    have he := Real.exp_one_lt_d9
    rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  calc (1 / 20 : ℝ) ≤ Real.exp (-2) := hexp2
    _ = (Real.exp (-1)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ ((1 - 1 / (N : ℝ)) ^ (N - 1)) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hstep 2
    _ = (1 - 1 / (N : ℝ)) ^ (2 * (N - 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ (1 - 1 / (N : ℝ)) ^ (m - 1) := pow_le_pow_of_le_one h1sub_nn h1sub_le1 hm_sub
    _ ≤ (m : ℝ) * (1 / (N : ℝ)) * (1 - 1 / (N : ℝ)) ^ (m - 1) :=
        le_mul_of_one_le_left (pow_nonneg h1sub_nn _) hmp

/-- Probability that `R ∩ aliveSet s` has size exactly `1` under `bernoulliAverage p`. -/
private theorem bernoulliAverage_card_inter_eq_one (p : ℝ) (R : Finset ι) :
    bernoulliAverage p (fun s : ι → Bool ↦ indicatorReal (#(R ∩ aliveSet s) = 1)) =
      (#R : ℝ) * p * (1 - p) ^ (#R - 1) := by
  have hsplit (s : ι → Bool) :
      indicatorReal (#(R ∩ aliveSet s) = 1) =
        ∑ i ∈ R, ∏ j : ι,
          if j = i then (if s j then (1 : ℝ) else 0)
          else if j ∈ R then (if s j then 0 else 1) else 1 := by
    have hprod (i : ι) (hi : i ∈ R) :
        (∏ j : ι, if j = i then (if s j then (1 : ℝ) else 0)
          else if j ∈ R then (if s j then 0 else 1) else 1) =
          if R ∩ aliveSet s = {i} then 1 else 0 := by
      have heq : (∀ j : ι, (j = i → s j = true) ∧ (j ≠ i → j ∈ R → s j = false)) ↔
          R ∩ aliveSet s = {i} := by
        rw [Finset.ext_iff]
        constructor
        · intro h j
          simp only [mem_inter, mem_aliveSet, mem_singleton]
          constructor
          · rintro ⟨hjR, hsj⟩
            by_contra hne
            have := (h j).2 hne hjR
            simp [this] at hsj
          · intro hji
            subst hji
            exact ⟨hi, (h _).1 rfl⟩
        · intro h j
          have hj := h j
          simp only [mem_inter, mem_aliveSet, mem_singleton] at hj
          refine ⟨fun hji ↦ (hj.2 hji).2, fun hne hjR ↦ ?_⟩
          cases hsj : s j
          · rfl
          · exact absurd (hj.1 ⟨hjR, hsj⟩) hne
      by_cases h1 : R ∩ aliveSet s = {i}
      · rw [ite_eq_left h1]
        refine prod_eq_one fun j _ ↦ ?_
        have hj := heq.2 h1 j
        by_cases hji : j = i
        · subst hji
          simp [hj.1 rfl]
        · by_cases hjR : j ∈ R
          · simp [hji, hjR, hj.2 hji hjR]
          · simp [hji, hjR]
      · rw [ite_eq_right h1]
        have hnot := mt heq.1 h1
        push Not at hnot
        obtain ⟨j, hj⟩ := hnot
        refine prod_eq_zero (mem_univ j) ?_
        by_cases hji : j = i
        · subst hji
          have hsj : s j ≠ true := fun ht ↦ (hj (fun _ ↦ ht)).1 rfl
          simp [hsj]
        · obtain ⟨_, hjR, hsj⟩ := hj (fun h ↦ absurd h hji)
          have hst : s j = true := Bool.eq_true_of_not_eq_false hsj
          simp [hji, hjR, hst]
    rw [sum_congr rfl fun i hi ↦ hprod i hi]
    by_cases h1 : #(R ∩ aliveSet s) = 1
    · rw [indicatorReal_of_true h1]
      obtain ⟨i, hi⟩ := card_eq_one.1 h1
      have hiR : i ∈ R := (mem_inter.1 (hi ▸ mem_singleton_self i)).1
      rw [sum_eq_single i]
      · simp [hi]
      · intro j _ hji
        rw [ite_eq_right (fun h ↦ hji (singleton_injective (h.symm.trans hi)))]
      · intro h; exact absurd hiR h
    · rw [indicatorReal_of_false h1]
      symm
      refine sum_eq_zero fun i _ ↦ ?_
      rw [ite_eq_right fun h ↦ h1 (by rw [h, card_singleton])]
  simp_rw [hsplit, bernoulliAverage_sum]
  have hterm (i : ι) (hi : i ∈ R) :
      bernoulliAverage p (fun s ↦ ∏ j : ι,
        if j = i then (if s j then (1 : ℝ) else 0)
        else if j ∈ R then (if s j then 0 else 1) else 1) = p * (1 - p) ^ (#R - 1) := by
    rw [bernoulliAverage_prod p (fun j b ↦
      if j = i then (if b then (1 : ℝ) else 0)
      else if j ∈ R then (if b then 0 else 1) else 1)]
    have hprod_eq : (∏ j : ι,
        ((1 - p) * (if j = i then if false = true then (1 : ℝ) else 0
            else if j ∈ R then if false = true then 0 else 1 else 1) +
          p * (if j = i then if true = true then 1 else 0
            else if j ∈ R then if true = true then 0 else 1 else 1))) =
        ∏ j : ι, if j = i then p else if j ∈ R then 1 - p else 1 := by
      refine prod_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i
      · simp [hji]
      · by_cases hjR : j ∈ R <;> simp [hji, hjR]
    rw [hprod_eq]
    rw [← mul_prod_erase univ _ (mem_univ i), ite_eq_left rfl]
    congr 1
    have herase : ∀ j ∈ univ.erase i,
        (if j = i then p else if j ∈ R then 1 - p else 1) = if j ∈ R.erase i then 1 - p else 1 := by
      intro j hj
      have hne : j ≠ i := (mem_erase.1 hj).1
      simp [hne]
    have hinter : univ.erase i ∩ R.erase i = R.erase i := by
      ext j; simp
    rw [prod_congr rfl herase, prod_ite_mem, hinter, prod_const, card_erase_of_mem hi]
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_assoc]

/-- **Lemma 5.5** (`lemma:level_one`, `main.tex:326-349`):
if `∑_{2^k ≤ |T \ J| < 2^(k+1)} f̂(T)² ≥ μ`, then fixing every `j ∈ J` uniformly and keeping
each `i ∉ J` alive independently with probability `2^(-k)` yields expected level-1 Fourier mass
at least `μ / 20`. -/
theorem level_one_of_random_restriction (f : (ι → Bool) → ℝ) (J : Finset ι) (k : ℕ) {μ : ℝ}
    (hμ : μ ≤ ∑ T with 2 ^ k ≤ #(T \ J) ∧ #(T \ J) < 2 ^ (k + 1), fourierCoeff f T ^ 2) :
    μ / 20 ≤ bernoulliAverage ((2 : ℝ)⁻¹ ^ k)
      (fun s ↦ 𝔼 y, ∑ i ∈ aliveSet s \ J,
        fourierCoeff (restrict (aliveSet s \ J) y f) {i} ^ 2) := by
  set p : ℝ := (2 : ℝ)⁻¹ ^ k
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hexp : bernoulliAverage p (fun s ↦ 𝔼 y, ∑ i ∈ aliveSet s \ J,
      fourierCoeff (restrict (aliveSet s \ J) y f) {i} ^ 2) =
      ∑ T : Finset ι, (#(T \ J) : ℝ) * p * (1 - p) ^ (#(T \ J) - 1) * fourierCoeff f T ^ 2 := by
    have hinner (s : ι → Bool) :
        𝔼 y, ∑ i ∈ aliveSet s \ J, fourierCoeff (restrict (aliveSet s \ J) y f) {i} ^ 2 =
          ∑ T : Finset ι,
            indicatorReal (#((T \ J) ∩ aliveSet s) = 1) * fourierCoeff f T ^ 2 := by
      set S := aliveSet s \ J
      rw [expect_sum_comm]
      simp_rw [expect_fourierCoeff_restrict_sq]
      calc ∑ i ∈ S, ∑ T with T ∩ S = {i}, fourierCoeff f T ^ 2
          = ∑ i ∈ S, ∑ T : Finset ι, if T ∩ S = {i} then fourierCoeff f T ^ 2 else 0 := by
            simp only [sum_filter]
        _ = ∑ T : Finset ι, ∑ i ∈ S, if T ∩ S = {i} then fourierCoeff f T ^ 2 else 0 := sum_comm
        _ = ∑ T : Finset ι, indicatorReal (#((T \ J) ∩ aliveSet s) = 1) * fourierCoeff f T ^ 2 := by
            refine sum_congr rfl fun T _ ↦ ?_
            have hinter : T ∩ S = (T \ J) ∩ aliveSet s := by
              ext x; simp only [S, mem_inter, mem_sdiff, mem_aliveSet]; tauto
            rw [hinter]
            by_cases h1 : #((T \ J) ∩ aliveSet s) = 1
            · rw [indicatorReal_of_true h1, one_mul]
              obtain ⟨i, hi⟩ := card_eq_one.1 h1
              have hiS : i ∈ S := by
                have := hi ▸ mem_singleton_self i
                simp only [mem_inter, mem_sdiff, mem_aliveSet] at this
                exact mem_sdiff.2 ⟨(mem_aliveSet s i).2 this.2, this.1.2⟩
              rw [sum_eq_single i]
              · simp [hi]
              · intro j _ hji
                rw [ite_eq_right fun h ↦ hji (singleton_injective (h.symm.trans hi))]
              · intro h; exact absurd hiS h
            · rw [indicatorReal_of_false h1, zero_mul]
              refine sum_eq_zero fun i _ ↦ ?_
              rw [ite_eq_right fun h ↦ h1 (by rw [h, card_singleton])]
    simp_rw [hinner, bernoulliAverage_sum]
    refine sum_congr rfl fun T _ ↦ ?_
    have hmul : (fun s : ι → Bool ↦
        indicatorReal (#((T \ J) ∩ aliveSet s) = 1) * fourierCoeff f T ^ 2) =
        fun s ↦ fourierCoeff f T ^ 2 * indicatorReal (#((T \ J) ∩ aliveSet s) = 1) :=
      funext fun _ ↦ mul_comm _ _
    rw [hmul, bernoulliAverage_const_mul, bernoulliAverage_card_inter_eq_one, mul_comm]
  rw [hexp]
  have hnonneg (T : Finset ι) :
      0 ≤ (#(T \ J) : ℝ) * p * (1 - p) ^ (#(T \ J) - 1) * fourierCoeff f T ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp0) (pow_nonneg (by linarith) _))
      (sq_nonneg _)
  calc μ / 20
      ≤ (∑ T with 2 ^ k ≤ #(T \ J) ∧ #(T \ J) < 2 ^ (k + 1), fourierCoeff f T ^ 2) / 20 := by
        gcongr
    _ = ∑ T with 2 ^ k ≤ #(T \ J) ∧ #(T \ J) < 2 ^ (k + 1),
          (1 / 20 : ℝ) * fourierCoeff f T ^ 2 := by
        rw [div_eq_inv_mul, mul_sum, one_div]
    _ ≤ ∑ T with 2 ^ k ≤ #(T \ J) ∧ #(T \ J) < 2 ^ (k + 1),
          (#(T \ J) : ℝ) * p * (1 - p) ^ (#(T \ J) - 1) * fourierCoeff f T ^ 2 := by
        refine sum_le_sum fun T hT ↦ ?_
        obtain ⟨hm1, hm2⟩ := (mem_filter.1 hT).2
        exact mul_le_mul_of_nonneg_right (dyadic_singleton_prob_ge hm1 hm2) (sq_nonneg _)
    _ ≤ ∑ T : Finset ι, (#(T \ J) : ℝ) * p * (1 - p) ^ (#(T \ J) - 1) * fourierCoeff f T ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T _ _ ↦ hnonneg T

end RandomRestrictions

end Papers.arxiv_2402_13952
