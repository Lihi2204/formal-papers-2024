module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihad Fahs, Ibrahim Abou-Faycal, Ibrahim
   Issa, "Testing the Isotropic Cauchy Hypothesis", arXiv:2408.06269 (v1),
   https://arxiv.org/abs/2408.06269, DOI: https://doi.org/10.3390/e26121084. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06269.CorrelatedExamples
public import TauCeti.Probability.Distributions.BetaBinomial.Basic

import TauCeti.Probability.Density

/-!
# Beta-Binomial Example (Appendix B, Example 2)

Formalization of Example 2 in Appendix B (`\label{app:corr}`) of Fahs, Abou-Faycal, and Issa
(`arXiv:2408.06269v1`): fair i.i.d. Bernoulli($1/2$) vs. the Beta-Binomial mixture
$\mathcal{BB}(n, 1, 1)$ on both length-$n$ binary sequences and zero counts, including
maximum-likelihood and MAP Bayesian risk optimality under equal priors, the two-tailed threshold
characterization $i_0(n)$, and exact finite-$n$ error probabilities $1 - P_D$ and $P_F$ (with an
explicit $n = 2$ counterexample to the $- 2$ numerator formula in `Arxiv.tex` line 1417), proved
under standard Lean axioms. Asymptotics as $n \to \infty$ are formalized in
`BetaBinomialAsymptotics.lean`.

## Main declarations

- `ex2ZeroCount`, `ex2H0`, `ex2CountH0`, `ex2CountH1`, `ex2H1`: zero count and null/alternative
  measures on `Fin n → Bool` and `ℕ`.
- `ex2CountH0_real_singleton`, `ex2CountH1_real_singleton`, `ex2H1_real_singleton`,
  `ex2H1_map_zeroCount`: exact PMFs and pushforward identity `ex2H1.map ex2ZeroCount = ex2CountH1`.
- `ex2AcceptCond`, `ex2_ml_iff`, `ex2_bayes_risk_optimal`, `ex2Count_bayes_risk_optimal`: ML
  acceptance condition and Bayesian optimality under equal priors over all decision sets.
- `ex2ThresholdIdx`, `ex2AcceptCond_iff_mem_tails`, `ex2PMiss_eq`, `ex2PMiss_two_ne_paper`,
  `ex2PFalseAlarm_eq`: threshold index $i_0(n)$ and exact error probabilities.

## Source correspondence

- `Arxiv.tex` lines 1328–1380 and 1393–1419 (`\label{app:corr}`, Appendix B Example 2, Eqs.
  `\eqref{eq:bbpmf}`, `\eqref{eq:uni}`, `\eqref{eq:condition}`).

-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal unitInterval

namespace Papers.arxiv_2408_06269

/-! ### Beta-Binomial `BB(n, 1, 1)` on counts and `Fin n → Bool` -/

/-- Number of `false` (`0`) entries in a binary length-`n` sequence. -/
def ex2ZeroCount {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = false).card

/-- Unfolding lemma for `ex2ZeroCount`. -/
theorem ex2ZeroCount_def {n : ℕ} (x : Fin n → Bool) :
    ex2ZeroCount x = (Finset.univ.filter fun i ↦ x i = false).card := by rfl

/-- `ex2ZeroCount x ≤ n` for every `x : Fin n → Bool`. -/
theorem ex2ZeroCount_le {n : ℕ} (x : Fin n → Bool) : ex2ZeroCount x ≤ n := by
  rw [ex2ZeroCount_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma card_filter_ex2ZeroCount (n i : ℕ) :
    (Finset.univ.filter fun x : Fin n → Bool ↦ ex2ZeroCount x = i).card = n.choose i := by
  rw [← show (Finset.powersetCard i (Finset.univ : Finset (Fin n))).card = n.choose i by simp]
  refine Finset.card_bij (fun x _ ↦ Finset.univ.filter fun j ↦ x j = false)
    (fun x hx ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      simpa [ex2ZeroCount_def] using hx⟩) (fun x _ y _ hxy ↦ ?_) (fun s hs ↦ ?_)
  · ext j
    have hm : (x j = false) ↔ (y j = false) := by simpa using congrArg (j ∈ ·) hxy
    cases hxj : x j <;> cases hyj : y j <;> simp_all
  · rw [Finset.mem_powersetCard] at hs
    refine ⟨fun j ↦ decide (j ∉ s), ?_, by ext j; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ex2ZeroCount_def]
    convert hs.2 using 2
    ext j
    simp

private lemma map_ex2ZeroCount_real_singleton {n : ℕ} (μ : Measure (Fin n → Bool))
    [IsFiniteMeasure μ] (i : ℕ) : (μ.map ex2ZeroCount).real {i} =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ ex2ZeroCount x = i), μ.real {x} := by
  rw [measureReal_def, Measure.map_apply .of_discrete (measurableSet_singleton i),
    show ex2ZeroCount ⁻¹' {i} =
      ⋃ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ ex2ZeroCount x = i), ({x} : Set _) by
        ext x; simp,
    measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ measurableSet_singleton _), ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  rfl

private lemma beta_one_add_sub {n i : ℕ} (hi : i ≤ n) :
    (n.choose i : ℝ) * ProbabilityTheory.beta (1 + (i : ℝ)) (1 + ((n - i : ℕ) : ℝ)) /
        ProbabilityTheory.beta 1 1 = 1 / ((n : ℝ) + 1) := by
  have hch :
      (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hb1 : ProbabilityTheory.beta 1 1 = 1 := by
    rw [ProbabilityTheory.beta, Real.Gamma_one, one_mul, one_add_one_eq_two,
      Real.Gamma_two, div_one]
  have hb2 : ProbabilityTheory.beta (1 + (i : ℝ)) (1 + ((n - i : ℕ) : ℝ)) =
      (i.factorial : ℝ) * ((n - i).factorial : ℝ) / ((n + 1).factorial : ℝ) := by
    rw [ProbabilityTheory.beta, add_comm 1 (i : ℝ), Real.Gamma_nat_eq_factorial,
      add_comm 1 ((n - i : ℕ) : ℝ), Real.Gamma_nat_eq_factorial,
      show (i : ℝ) + 1 + (((n - i : ℕ) : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) + 1 by
        rw [Nat.cast_sub hi, Nat.cast_add]; ring, Real.Gamma_nat_eq_factorial]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hb1, hb2, div_one, ← mul_div_assoc, ← mul_assoc, hch, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp [hfac]

/-- Null hypothesis `H₀` in Example 2: `n` i.i.d. fair Bernoulli(`1 / 2`) trials. -/
def ex2H0 (n : ℕ) : Measure (Fin n → Bool) := ex1H0 n

/-- Unfolding lemma for `ex2H0`. -/
theorem ex2H0_def (n : ℕ) : ex2H0 n = ex1H0 n := by rfl

/-- `ex2H0 n` is a probability measure. -/
instance isProbabilityMeasure_ex2H0 (n : ℕ) : IsProbabilityMeasure (ex2H0 n) := by
  rw [ex2H0_def]
  infer_instance

/-- Pushforward count law of `ex2H0 n` under `ex2ZeroCount`. -/
def ex2CountH0 (n : ℕ) : Measure ℕ := (ex2H0 n).map ex2ZeroCount

/-- Unfolding lemma for `ex2CountH0`. -/
theorem ex2CountH0_def (n : ℕ) : ex2CountH0 n = (ex2H0 n).map ex2ZeroCount := by rfl

/-- Alternative count law `H₁` in Example 2: `BetaBinomial(n, 1, 1)`. -/
def ex2CountH1 (n : ℕ) : Measure ℕ := TauCeti.Probability.betaBinomialMeasure n 1 1

/-- Unfolding lemma for `ex2CountH1`. -/
theorem ex2CountH1_def (n : ℕ) : ex2CountH1 n = TauCeti.Probability.betaBinomialMeasure n 1 1 := by
  rfl

/-- `ex2CountH0 n` is a probability measure. -/
instance isProbabilityMeasure_ex2CountH0 (n : ℕ) : IsProbabilityMeasure (ex2CountH0 n) := by
  rw [ex2CountH0_def, ex2H0_def]
  exact ⟨by rw [Measure.map_apply .of_discrete MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- `ex2CountH1 n` is a probability measure. -/
instance isProbabilityMeasure_ex2CountH1 (n : ℕ) : IsProbabilityMeasure (ex2CountH1 n) := by
  rw [ex2CountH1_def]
  exact TauCeti.Probability.isProbabilityMeasure_betaBinomialMeasure zero_lt_one zero_lt_one n

/-- Exact count PMF under `H₀`: `(ex2CountH0 n).real {i} = choose n i * (1 / 2) ^ n` (`i ≤ n`). -/
theorem ex2CountH0_real_singleton (n i : ℕ) :
    (ex2CountH0 n).real {i} = if i ≤ n then (n.choose i : ℝ) * (1 / 2 : ℝ) ^ n else 0 := by
  rw [ex2CountH0_def, ex2H0_def, map_ex2ZeroCount_real_singleton]
  simp only [ex1H0_real_singleton, Finset.sum_const, nsmul_eq_mul, card_filter_ex2ZeroCount]
  split_ifs with hi
  · rfl
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]

/-- Exact count PMF under `H₁ = BB(n, 1, 1)`: uniform `1 / (n + 1)` on `{0, ..., n}`. -/
theorem ex2CountH1_real_singleton (n i : ℕ) :
    (ex2CountH1 n).real {i} = if i ≤ n then 1 / ((n : ℝ) + 1) else 0 := by
  rw [ex2CountH1_def,
    TauCeti.Probability.betaBinomialMeasure_real_singleton zero_lt_one zero_lt_one]
  split_ifs with hi
  · rw [← Nat.cast_sub hi]
    exact beta_one_add_sub hi
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]

private lemma measurable_ex2Kernel (n : ℕ) : Measurable fun p : ℝ ↦
    Measure.pi fun _ : Fin n ↦ bernoulliMeasure false true (Set.projIcc 0 1 zero_le_one p) := by
  classical
  refine Measure.measurable_measure.2 fun s _ ↦ ?_
  have hs : s = ⋃ x ∈ Finset.univ.filter (· ∈ s), ({x} : Set (Fin n → Bool)) := by ext y; simp
  have heq : (fun p : ℝ ↦ (Measure.pi fun _ : Fin n ↦
        bernoulliMeasure false true (Set.projIcc 0 1 zero_le_one p)) s) = fun p ↦
      ∑ x ∈ Finset.univ.filter (· ∈ s), ∏ i : Fin n,
        bernoulliMeasure false true (Set.projIcc 0 1 zero_le_one p) {x i} := by
    funext p
    conv_lhs => rw [hs]
    rw [measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ measurableSet_singleton _)]
    exact Finset.sum_congr rfl fun x _ ↦ Measure.pi_singleton _ x
  rw [heq]
  refine Finset.measurable_sum _ fun x _ ↦ Finset.measurable_prod _ fun i _ ↦ ?_
  have hp : Measurable (fun p : ℝ ↦ (Set.projIcc 0 1 zero_le_one p : ℝ)) := by fun_prop
  cases x i
  · have hfalse :
        (fun p : ℝ ↦ bernoulliMeasure false true (Set.projIcc 0 1 zero_le_one p) {false}) =
          fun p ↦ ENNReal.ofReal (Set.projIcc 0 1 zero_le_one p : ℝ) := by
      funext p
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
        bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp)]
    rw [hfalse]
    exact hp.ennreal_ofReal
  · have htrue :
        (fun p : ℝ ↦ bernoulliMeasure false true (Set.projIcc 0 1 zero_le_one p) {true}) =
          fun p ↦ ENNReal.ofReal (1 - (Set.projIcc 0 1 zero_le_one p : ℝ)) := by
      funext p
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
        bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) rfl]
    rw [htrue]
    exact ((measurable_const (a := (1 : ℝ))).sub hp).ennreal_ofReal

/-- Sequence-level alternative hypothesis `H₁` in Example 2: `Beta(1, 1)` Bernoulli mixture. -/
def ex2H1 (n : ℕ) : Measure (Fin n → Bool) := (betaMeasure 1 1).bind fun p ↦
  Measure.pi fun _ : Fin n ↦ bernoulliMeasure false true (Set.projIcc 0 1 zero_le_one p)

/-- Unfolding lemma for `ex2H1`. -/
theorem ex2H1_def (n : ℕ) : ex2H1 n = (betaMeasure 1 1).bind fun p ↦
    Measure.pi fun _ : Fin n ↦ bernoulliMeasure false true (Set.projIcc 0 1 zero_le_one p) := by rfl

/-- `ex2H1 n` is a probability measure. -/
instance isProbabilityMeasure_ex2H1 (n : ℕ) : IsProbabilityMeasure (ex2H1 n) := by
  have : IsProbabilityMeasure (betaMeasure 1 1) := isProbabilityMeasureBeta zero_lt_one zero_lt_one
  refine ⟨?_⟩
  rw [ex2H1_def, Measure.bind_apply MeasurableSet.univ (measurable_ex2Kernel n).aemeasurable]
  simp [measure_univ]

/-- Sequence-level PMF under `H₁` in Example 2: `(choose n (ex2ZeroCount x) * (n + 1))⁻¹`. -/
theorem ex2H1_real_singleton (n : ℕ) (x : Fin n → Bool) :
    (ex2H1 n).real {x} = ((n.choose (ex2ZeroCount x) : ℝ) * ((n : ℝ) + 1))⁻¹ := by
  have hmeas : AEMeasurable (fun p : ℝ ↦ (Measure.pi fun _ : Fin n ↦
      bernoulliMeasure false true (Set.projIcc 0 1 zero_le_one p)) {x}) (betaMeasure 1 1) :=
    ((Measure.measurable_coe (measurableSet_singleton x)).comp
      (measurable_ex2Kernel n)).aemeasurable
  rw [ex2H1_def, measureReal_def,
    Measure.bind_apply (measurableSet_singleton x) (measurable_ex2Kernel n).aemeasurable,
    ← integral_toReal hmeas (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  have hcongr : (fun p : ℝ ↦ ((Measure.pi fun _ : Fin n ↦
        bernoulliMeasure false true (Set.projIcc 0 1 zero_le_one p)) {x}).toReal)
      =ᵐ[betaMeasure 1 1] fun p : ℝ ↦ p ^ ex2ZeroCount x * (1 - p) ^ (n - ex2ZeroCount x) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure 1 1] with p hp
    have hs : ((Measure.pi fun _ : Fin n ↦
          bernoulliMeasure false true (Set.projIcc 0 1 zero_le_one p)) {x}).toReal =
        ∏ i : Fin n, (if x i = false then p else 1 - p) := by
      rw [Measure.pi_singleton, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← measureReal_def]
      cases x i <;>
        simp [bernoulliMeasure_real_apply_of_mem_of_notMem,
          bernoulliMeasure_real_apply_of_notMem_of_mem,
          Set.projIcc_of_mem zero_le_one ⟨hp.1.le, hp.2.le⟩]
    have hc : (Finset.univ.filter fun i : Fin n ↦ x i = false).card +
        (Finset.univ.filter fun i : Fin n ↦ ¬x i = false).card = n := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
        show Finset.univ.filter (fun i : Fin n ↦ x i = false) ∪
          Finset.univ.filter (fun i : Fin n ↦ ¬x i = false) = Finset.univ by ext j; simp]
      simp
    rw [hs, Finset.prod_ite, Finset.prod_const, Finset.prod_const, ex2ZeroCount_def,
      show (Finset.univ.filter fun a ↦ ¬x a = false).card =
        n - (Finset.univ.filter fun i ↦ x i = false).card by omega]
  rw [integral_congr_ae hcongr]
  have hk := ex2ZeroCount_le x
  have hint : ∫ p : ℝ, p ^ ex2ZeroCount x * (1 - p) ^ (n - ex2ZeroCount x) ∂betaMeasure 1 1 =
      ProbabilityTheory.beta (1 + (ex2ZeroCount x : ℝ)) (1 + ((n - ex2ZeroCount x : ℕ) : ℝ)) /
        ProbabilityTheory.beta 1 1 := by
    simpa only [Real.rpow_natCast] using
      TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure zero_lt_one zero_lt_one
        (add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg _))
        (add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg _))
  have hb := beta_one_add_sub hk
  have hc : (n.choose (ex2ZeroCount x) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  rw [mul_div_assoc, ← hint] at hb
  apply mul_left_cancel₀ hc
  rw [hb]
  field_simp [hc]

/-- Pushing `ex2H1 n` forward along `ex2ZeroCount` yields `BetaBinomial(n, 1, 1)`. -/
theorem ex2H1_map_zeroCount (n : ℕ) : (ex2H1 n).map ex2ZeroCount = ex2CountH1 n := by
  have : IsProbabilityMeasure ((ex2H1 n).map ex2ZeroCount) :=
    ⟨by rw [Measure.map_apply .of_discrete MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_measureReal_singleton fun i ↦ ?_
  rw [map_ex2ZeroCount_real_singleton, ex2CountH1_real_singleton, Finset.sum_congr rfl
    (g := fun _ ↦ ((n.choose i : ℝ) * ((n : ℝ) + 1))⁻¹) (fun x hx ↦ by
      rw [ex2H1_real_singleton, (Finset.mem_filter.mp hx).2]),
    Finset.sum_const, nsmul_eq_mul, card_filter_ex2ZeroCount]
  split_ifs with hi
  · have hc : (n.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hi).ne'
    field_simp [hc]
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]

/-- Acceptance condition on zero-count `i` for the ML/MAP test in Example 2. -/
def ex2AcceptCond (n i : ℕ) : Prop := (n.choose i : ℝ) ≤ (2 : ℝ) ^ n / ((n : ℝ) + 1)

/-- Unfolding lemma for `ex2AcceptCond`. -/
@[simp] theorem ex2AcceptCond_iff (n i : ℕ) :
    ex2AcceptCond n i ↔ (n.choose i : ℝ) ≤ (2 : ℝ) ^ n / ((n : ℝ) + 1) := Iff.rfl

/-- ML decision equivalence on length-`n` binary sequences `x : Fin n → Bool`. -/
theorem ex2_ml_iff (n : ℕ) (x : Fin n → Bool) :
    (ex2H0 n).real {x} ≤ (ex2H1 n).real {x} ↔ ex2AcceptCond n (ex2ZeroCount x) := by
  rw [ex2H0_def, ex1H0_real_singleton, ex2H1_real_singleton, ex2AcceptCond_iff, one_div, inv_pow]
  have hch : (0 : ℝ) < n.choose (ex2ZeroCount x) :=
    Nat.cast_pos.mpr (Nat.choose_pos (ex2ZeroCount_le x))
  rw [inv_le_inv₀ (by positivity) (by positivity), le_div_iff₀ (by positivity)]

/-- Optimal Bayesian risk of `{x | ex2AcceptCond n (ex2ZeroCount x)}` under equal priors `1/2, 1/2`
over all sequence decision sets `D : Set (Fin n → Bool)`. -/
theorem ex2_bayes_risk_optimal (n : ℕ) (D : Set (Fin n → Bool)) :
    1 / 2 * (ex2H0 n).real {x | ex2AcceptCond n (ex2ZeroCount x)} +
        1 / 2 * (ex2H1 n).real {x | ¬ ex2AcceptCond n (ex2ZeroCount x)} ≤
      1 / 2 * (ex2H0 n).real D + 1 / 2 * (ex2H1 n).real Dᶜ := by
  classical
  have hsum : ∀ (μ : Measure (Fin n → Bool)) [IsFiniteMeasure μ] (S : Set (Fin n → Bool)),
      μ.real S = ∑ x : Fin n → Bool, if x ∈ S then μ.real {x} else 0 := by
    intro μ _ S
    rw [measureReal_def, ← Finset.sum_filter]
    conv_lhs => rw [show S = ⋃ x ∈ Finset.univ.filter (· ∈ S), ({x} : Set _) by ext y; simp]
    rw [measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ measurableSet_singleton _), ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    rfl
  let A : Set (Fin n → Bool) := {x | ex2AcceptCond n (ex2ZeroCount x)}
  change 1 / 2 * (ex2H0 n).real A + 1 / 2 * (ex2H1 n).real Aᶜ ≤
    1 / 2 * (ex2H0 n).real D + 1 / 2 * (ex2H1 n).real Dᶜ
  rw [hsum _ A, hsum _ Aᶜ, hsum _ D, hsum _ Dᶜ,
    ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (by norm_num)
  have hml := ex2_ml_iff n x
  by_cases hx1 : x ∈ A <;> by_cases hx2 : x ∈ D <;>
    simp only [hx1, hx2, Set.mem_compl_iff, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      add_zero, zero_add, le_refl]
  · exact hml.mpr hx1
  · exact (lt_of_not_ge (mt hml.mp hx1)).le

/-- Count-level optimal Bayesian risk of `{i | ex2AcceptCond n i}` under equal priors `1/2, 1/2`
over all count decision sets `D : Set ℕ`. -/
theorem ex2Count_bayes_risk_optimal (n : ℕ) (D : Set ℕ) :
    1 / 2 * (ex2CountH0 n).real {i | ex2AcceptCond n i} +
        1 / 2 * (ex2CountH1 n).real {i | ¬ ex2AcceptCond n i} ≤
      1 / 2 * (ex2CountH0 n).real D + 1 / 2 * (ex2CountH1 n).real Dᶜ := by
  have hmap0 : ∀ S : Set ℕ, (ex2CountH0 n).real S = (ex2H0 n).real (ex2ZeroCount ⁻¹' S) :=
    fun S ↦ by
      rw [ex2CountH0_def, measureReal_def, Measure.map_apply .of_discrete .of_discrete,
        ← measureReal_def]
  have hmap1 : ∀ S : Set ℕ, (ex2CountH1 n).real S = (ex2H1 n).real (ex2ZeroCount ⁻¹' S) :=
    fun S ↦ by
      rw [← ex2H1_map_zeroCount, measureReal_def, Measure.map_apply .of_discrete .of_discrete,
        ← measureReal_def]
  rw [hmap0, hmap1, hmap0 D, hmap1 Dᶜ]
  exact ex2_bayes_risk_optimal n (ex2ZeroCount ⁻¹' D)

private lemma ex2ThresholdIdx_exists (n : ℕ) :
    ∃ i, (n + 1) / 2 ≤ i ∧ i ≤ n ∧ ex2AcceptCond n i := by
  refine ⟨n, by omega, le_rfl, ?_⟩
  rw [ex2AcceptCond_iff, Nat.choose_self, Nat.cast_one, one_le_div (by positivity)]
  have h2 : n + 1 ≤ 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ m _ =>
      have := Nat.one_le_pow m 2 (by norm_num)
      rw [pow_succ']
      omega
  exact_mod_cast h2

/-- Minimal upper-tail acceptance threshold index `i₀(n)` in `[(n + 1) / 2, n]`. -/
def ex2ThresholdIdx (n : ℕ) : ℕ :=
  sInf {i : ℕ | (n + 1) / 2 ≤ i ∧ i ≤ n ∧ ex2AcceptCond n i}

private lemma ex2ThresholdIdx_mem (n : ℕ) :
    ex2ThresholdIdx n ∈ {i : ℕ | (n + 1) / 2 ≤ i ∧ i ≤ n ∧ ex2AcceptCond n i} :=
  Nat.sInf_mem (ex2ThresholdIdx_exists n)

/-- Lower bound `(n + 1) / 2 ≤ ex2ThresholdIdx n`. -/
theorem half_add_one_le_ex2ThresholdIdx (n : ℕ) : (n + 1) / 2 ≤ ex2ThresholdIdx n :=
  (ex2ThresholdIdx_mem n).1

/-- Upper bound `ex2ThresholdIdx n ≤ n`. -/
theorem ex2ThresholdIdx_le (n : ℕ) : ex2ThresholdIdx n ≤ n := (ex2ThresholdIdx_mem n).2.1

/-- `ex2AcceptCond n (ex2ThresholdIdx n)` holds for all `n`. -/
theorem ex2AcceptCond_ex2ThresholdIdx (n : ℕ) : ex2AcceptCond n (ex2ThresholdIdx n) :=
  (ex2ThresholdIdx_mem n).2.2

/-- Minimality of `ex2ThresholdIdx n` among accepted upper-tail indices. -/
theorem ex2ThresholdIdx_le_of_mem {n i : ℕ} (h1 : (n + 1) / 2 ≤ i) (h2 : i ≤ n)
    (h3 : ex2AcceptCond n i) : ex2ThresholdIdx n ≤ i := Nat.sInf_le ⟨h1, h2, h3⟩

/-- Monotonicity (antitonicity) of `n.choose` on the upper half `[(n + 1) / 2, n]`. -/
theorem choose_antitone_upper {n i j : ℕ} (hi : (n + 1) / 2 ≤ i) (hij : i ≤ j)
    (hj : j ≤ n) : n.choose j ≤ n.choose i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have hmul := Nat.choose_succ_right_eq n k
    have hnk : n - k ≤ k + 1 := by omega
    have hs : n.choose (k + 1) ≤ n.choose k := by nlinarith [Nat.mul_le_mul_left (n.choose k) hnk]
    exact hs.trans (ih (Nat.le_of_succ_le hj))

/-- For `2 ≤ n`, `(n + 1) / 2 < ex2ThresholdIdx n` (so `n + 2 ≤ 2 * ex2ThresholdIdx n`). -/
theorem half_add_one_lt_ex2ThresholdIdx {n : ℕ} (hn : 2 ≤ n) :
    (n + 1) / 2 < ex2ThresholdIdx n := by
  refine lt_of_le_of_ne (half_add_one_le_ex2ThresholdIdx n) fun h ↦ ?_
  have hacc := h ▸ ex2AcceptCond_ex2ThresholdIdx n
  rw [ex2AcceptCond_iff, le_div_iff₀ (by positivity)] at hacc
  have hmid : ∀ k ∈ Finset.range (n + 1), n.choose k ≤ n.choose ((n + 1) / 2) := fun k _ ↦ by
    refine (Nat.choose_le_middle k n).trans_eq ?_
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show (m + m) / 2 = m by omega, show (m + m + 1) / 2 = m by omega]
    · rw [← Nat.choose_symm (Nat.div_le_self (2 * m + 1) 2),
        show 2 * m + 1 - (2 * m + 1) / 2 = (2 * m + 2) / 2 by omega]
  have h0lt : n.choose 0 < n.choose ((n + 1) / 2) := by
    have h1 := hmid 1 (Finset.mem_range.mpr (by omega))
    simp only [Nat.choose_zero_right, Nat.choose_one_right] at h1 ⊢
    omega
  have hnat : (2 : ℕ) ^ n < n.choose ((n + 1) / 2) * (n + 1) := by
    rw [← Nat.sum_range_choose n, mul_comm]
    exact (Finset.sum_lt_sum hmid ⟨0, Finset.mem_range.mpr (by omega), h0lt⟩).trans_eq (by simp)
  exact not_lt_of_ge hacc (by exact_mod_cast hnat)

/-- Characterization of accepted counts `{i ≤ n | ex2AcceptCond n i}` as the two tails (`2 ≤ n`). -/
theorem ex2AcceptCond_iff_mem_tails {n i : ℕ} (hn : 2 ≤ n) : (i ≤ n ∧ ex2AcceptCond n i) ↔
    i ≤ n - ex2ThresholdIdx n ∨ (ex2ThresholdIdx n ≤ i ∧ i ≤ n) := by
  have hi0_lt := half_add_one_lt_ex2ThresholdIdx hn
  have hi0_le := ex2ThresholdIdx_le n
  refine ⟨fun ⟨hin, hacc⟩ ↦ ?_, ?_⟩
  · by_cases hi : (n + 1) / 2 ≤ i
    · exact Or.inr ⟨ex2ThresholdIdx_le_of_mem hi hin hacc, hin⟩
    · have hsym : ex2AcceptCond n (n - i) := by
        simpa [ex2AcceptCond_iff, Nat.choose_symm hin] using hacc
      have hge : ex2ThresholdIdx n ≤ n - i :=
        ex2ThresholdIdx_le_of_mem (by omega) (Nat.sub_le n i) hsym
      exact Or.inl (by omega)
  · rintro (hlow | ⟨hhigh, hin⟩)
    · have hin : i ≤ n := le_trans hlow (Nat.sub_le n _)
      have hch : n.choose i ≤ n.choose (ex2ThresholdIdx n) := by
        rw [← Nat.choose_symm hin]
        exact choose_antitone_upper (by omega) (by omega) (Nat.sub_le n i)
      exact ⟨hin, le_trans (by exact_mod_cast hch) (ex2AcceptCond_ex2ThresholdIdx n)⟩
    · exact ⟨hin, le_trans (by exact_mod_cast choose_antitone_upper (by omega) hhigh hin)
        (ex2AcceptCond_ex2ThresholdIdx n)⟩

private lemma countMeasureReal_eq_sum {μ : Measure ℕ} [IsFiniteMeasure μ] {n : ℕ}
    (hsupp : μ {i | n < i} = 0) {P : ℕ → Prop} {S : Finset ℕ}
    (hset : {i | P i} ∩ Set.Iic n = (S : Set ℕ)) :
    μ.real {i | P i} = ∑ i ∈ S, μ.real {i} := by
  have hsub : (S : Set ℕ) ⊆ {i | P i} := fun i hi ↦ (hset.symm ▸ hi).1
  have hnull : μ ({i | P i} \ (S : Set ℕ)) = 0 := by
    refine measure_mono_null (fun i ⟨h1, h2⟩ ↦ ?_) hsupp
    change n < i
    by_contra hlt
    have hmem : i ∈ {i | P i} ∩ Set.Iic n := ⟨h1, not_lt.mp hlt⟩
    rw [hset] at hmem
    exact h2 hmem
  rw [measureReal_def, ← Set.sdiff_union_of_subset hsub, measure_union disjoint_sdiff_self_left
    (Finset.measurableSet S), hnull, zero_add, show (S : Set ℕ) = ⋃ i ∈ S, ({i} : Set ℕ) by
      ext i; simp, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _), ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  rfl

/-- Missed-detection probability `1 - P_D` in Example 2. -/
def ex2PMiss (n : ℕ) : ℝ := (ex2CountH1 n).real {i | ¬ ex2AcceptCond n i}

/-- Unfolding lemma for `ex2PMiss`. -/
theorem ex2PMiss_def (n : ℕ) : ex2PMiss n = (ex2CountH1 n).real {i | ¬ ex2AcceptCond n i} := by
  rfl

/-- Sequence-level formulation of `ex2PMiss n`. -/
theorem ex2PMiss_eq_seq (n : ℕ) :
    ex2PMiss n = (ex2H1 n).real {x | ¬ ex2AcceptCond n (ex2ZeroCount x)} := by
  rw [ex2PMiss_def, ← ex2H1_map_zeroCount, measureReal_def,
    Measure.map_apply .of_discrete .of_discrete]
  rfl

/-- Exact missed-detection probability `1 - P_D = (2 * i₀(n) - n - 1) / (n + 1)` for `2 ≤ n`. -/
theorem ex2PMiss_eq {n : ℕ} (hn : 2 ≤ n) :
    ex2PMiss n = ((2 * ex2ThresholdIdx n - n - 1 : ℕ) : ℝ) / ((n : ℝ) + 1) := by
  have hi0_lt := half_add_one_lt_ex2ThresholdIdx hn
  have hi0_le := ex2ThresholdIdx_le n
  let S := Finset.Icc (n - ex2ThresholdIdx n + 1) (ex2ThresholdIdx n - 1)
  have hsupp : ex2CountH1 n {i | n < i} = 0 := by
    rw [show {i : ℕ | n < i} = {i | ¬ i ≤ n} by ext i; simp [not_le], ex2CountH1_def,
      ae_iff.mp (TauCeti.Probability.ae_le_betaBinomialMeasure n 1 1)]
  have hset : {i | ¬ ex2AcceptCond n i} ∩ Set.Iic n = (S : Set ℕ) := by
    ext i
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iic, Finset.mem_coe, S,
      Finset.mem_Icc]
    have hiff := ex2AcceptCond_iff_mem_tails hn (i := i)
    refine ⟨fun ⟨hno, hin⟩ ↦ ?_, fun hS ↦ ⟨fun hacc ↦ ?_, by omega⟩⟩
    · have : ¬ (i ≤ n - ex2ThresholdIdx n ∨ (ex2ThresholdIdx n ≤ i ∧ i ≤ n)) :=
        fun h ↦ hno (hiff.mpr h).2
      omega
    · rcases hiff.mp ⟨by omega, hacc⟩ with hlow | ⟨hhigh, _⟩ <;> omega
  rw [ex2PMiss_def, countMeasureReal_eq_sum hsupp hset, Finset.sum_congr rfl
    (g := fun _ ↦ 1 / ((n : ℝ) + 1)) (fun i hi ↦ by
      rw [ex2CountH1_real_singleton, ite_eq_left_iff.mpr fun h ↦
        absurd (by have := Finset.mem_Icc.mp hi; omega) h]),
    Finset.sum_const, nsmul_eq_mul, mul_one_div]
  congr 2
  simp only [S, Nat.card_Icc]
  omega

/-- Counterexample at `n = 2`: `ex2PMiss 2 = 1 / 3` whereas `(2 * i₀(2) - 2 - 2) / (2 + 1) = 0`. -/
theorem ex2PMiss_two_ne_paper :
    ex2PMiss 2 = 1 / 3 ∧ ((2 * (ex2ThresholdIdx 2 : ℝ) - 2 - 2) / (2 + 1)) = 0 := by
  have hi2 : ex2ThresholdIdx 2 = 2 := by
    have := half_add_one_lt_ex2ThresholdIdx (n := 2) le_rfl
    have := ex2ThresholdIdx_le 2
    omega
  rw [ex2PMiss_eq (n := 2) le_rfl, hi2]
  norm_num

/-- False-alarm probability `P_F` in Example 2. -/
def ex2PFalseAlarm (n : ℕ) : ℝ := (ex2CountH0 n).real {i | ex2AcceptCond n i}

/-- Unfolding lemma for `ex2PFalseAlarm`. -/
theorem ex2PFalseAlarm_def (n : ℕ) :
    ex2PFalseAlarm n = (ex2CountH0 n).real {i | ex2AcceptCond n i} := by rfl

/-- Sequence-level formulation of `ex2PFalseAlarm n`. -/
theorem ex2PFalseAlarm_eq_seq (n : ℕ) :
    ex2PFalseAlarm n = (ex2H0 n).real {x | ex2AcceptCond n (ex2ZeroCount x)} := by
  rw [ex2PFalseAlarm_def, ex2CountH0_def, measureReal_def,
    Measure.map_apply .of_discrete .of_discrete]
  rfl

/-- Exact two-tailed formula for `ex2PFalseAlarm n` (`2 ≤ n`). -/
theorem ex2PFalseAlarm_eq {n : ℕ} (hn : 2 ≤ n) : ex2PFalseAlarm n =
    (1 / 2 : ℝ) ^ n * (2 * ∑ i ∈ Finset.Icc (ex2ThresholdIdx n) n, (n.choose i : ℝ)) := by
  have hi0_lt := half_add_one_lt_ex2ThresholdIdx hn
  have hi0_le := ex2ThresholdIdx_le n
  let A := Finset.Iic (n - ex2ThresholdIdx n)
  let B := Finset.Icc (ex2ThresholdIdx n) n
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB ↦ by
    simp only [A, B, Finset.mem_Iic, Finset.mem_Icc] at hiA hiB
    omega
  have hset : {i | ex2AcceptCond n i} ∩ Set.Iic n = ((A ∪ B : Finset ℕ) : Set ℕ) := by
    ext i
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iic, Finset.coe_union,
      Set.mem_union, Finset.mem_coe, A, B, Finset.mem_Iic, Finset.mem_Icc]
    rw [and_comm]
    exact ex2AcceptCond_iff_mem_tails hn
  have hsub : ((A ∪ B : Finset ℕ) : Set ℕ) ⊆ {i | ex2AcceptCond n i} :=
    fun i hi ↦ (hset.symm ▸ hi).1
  have hnull : ex2CountH0 n ({i | ex2AcceptCond n i} \ ((A ∪ B : Finset ℕ) : Set ℕ)) = 0 := by
    refine measure_mono_null (t := {i : ℕ | n < i}) (fun i ⟨h1, h2⟩ ↦ ?_) ?_
    · change n < i
      by_contra hle
      exact h2 (hset ▸ ⟨h1, not_lt.mp hle⟩)
    · rw [ex2CountH0_def, Measure.map_apply .of_discrete .of_discrete]
      convert (measure_empty (μ := ex2H0 n))
      ext x
      simp [ex2ZeroCount_le x]
  have hmeas : ex2CountH0 n {i | ex2AcceptCond n i} =
      ex2CountH0 n ((A ∪ B : Finset ℕ) : Set ℕ) := by
    rw [← Set.sdiff_union_of_subset hsub, measure_union disjoint_sdiff_self_left
      (Finset.measurableSet (A ∪ B)), hnull, zero_add]
  have hAB : ((A ∪ B : Finset ℕ) : Set ℕ) = ⋃ i ∈ A ∪ B, ({i} : Set ℕ) := by ext i; simp
  rw [ex2PFalseAlarm_def, measureReal_def, hmeas, hAB,
    measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _), ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  simp only [← measureReal_def, ex2CountH0_real_singleton]
  have hsum_eq : ∑ i ∈ A ∪ B, (if i ≤ n then (n.choose i : ℝ) * (1 / 2 : ℝ) ^ n else 0) =
      (∑ i ∈ A, (n.choose i : ℝ) * (1 / 2 : ℝ) ^ n) +
        ∑ i ∈ B, (n.choose i : ℝ) * (1 / 2 : ℝ) ^ n := by
    rw [Finset.sum_union hdisj]
    congr 1 <;> refine Finset.sum_congr rfl fun i hi ↦
      ite_eq_left_iff.mpr fun h ↦ absurd ?_ h
    · simp only [A, Finset.mem_Iic] at hi; omega
    · exact (Finset.mem_Icc.mp hi).2
  have hsym : ∑ i ∈ A, (n.choose i : ℝ) * (1 / 2 : ℝ) ^ n =
      ∑ i ∈ B, (n.choose i : ℝ) * (1 / 2 : ℝ) ^ n := by
    refine Finset.sum_bij (fun i _ ↦ n - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
      (fun j hj ↦ ⟨n - j, ?_, ?_⟩) (fun i hi ↦ ?_)
    · simp only [A, B, Finset.mem_Iic, Finset.mem_Icc] at hi ⊢; omega
    · simp only [A, Finset.mem_Iic] at hi₁ hi₂; omega
    · simp only [A, B, Finset.mem_Iic, Finset.mem_Icc] at hj ⊢; omega
    · simp only [B, Finset.mem_Icc] at hj; omega
    · simp only [A, Finset.mem_Iic] at hi; rw [Nat.choose_symm (by omega)]
  rw [hsum_eq, hsym, ← two_mul, ← Finset.sum_mul]
  ring

end Papers.arxiv_2408_06269
