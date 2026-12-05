module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim (arXiv
   metadata: Taekyunj Kim, Dae San Kim), "Probabilistic degenerate r-Stirling numbers of the
   second and probabilistic degenerate r-Bell polynomials", arXiv:2405.13323v1,
   https://arxiv.org/abs/2405.13323. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2405_13323.MainTheorems

/-!
# Intended-Domain Non-Vacuity Witnesses and Printed Theorem 2.9 Disproofs

Concrete non-degenerate probabilistic witnesses and counterexamples for `arXiv:2405.13323v1`:

1. `exists_probDegRStirling_witness`: verifies joint satisfiability of the standing analytic
   assumption that $0$ lies in the interior of the moment generating function existence domain
   (`0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)`) and nontrivial evaluations and
   parameter separations on a genuinely non-degenerate symmetric Bernoulli random variable
   $Y \sim \mathrm{Bernoulli}(1/2)$ ($\mathrm{Var}(Y) = 1/4 \neq 0$), together with its canonical
   `Measure.infinitePi` i.i.d. partial-sum sequence.
2. `printedTheorem29RHS`, `printed_theorem_2_9_false_dirac`,
   `printed_theorem_2_9_false_bernoulli`: compiling disproofs of the misprinted polynomial
   basis identity in `arXiv:2405.13323v1` (containing $S_{2, \lambda}^Y(n, i)$ in place of
   $S_{2, \lambda}^Y(n, j)$) on both deterministic $Y \equiv 1$ ($2 \neq 4$ at
   $n = 2, r = 0, x = 2, \lambda = 1$) and non-degenerate symmetric Bernoulli
   $Y \sim \mathrm{Bernoulli}(1/2)$ ($-1/2 \neq 1$ at $n = 2, r = 1, x = 1, \lambda = 2$).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Polynomial
open scoped Topology PowerSeries

namespace Papers.arxiv_2405_13323

/-! ### Private helper evaluations on symmetric Bernoulli(1/2) -/

private noncomputable def bernoulliHalfMeasure : Measure ℝ :=
  ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨1 / 2, by norm_num⟩

private lemma bernoulliHalfMeasure_def :
    bernoulliHalfMeasure =
      ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨1 / 2, by norm_num⟩ :=
  rfl

private lemma isProbabilityMeasure_bernoulliHalf :
    IsProbabilityMeasure bernoulliHalfMeasure := by
  rw [bernoulliHalfMeasure_def]
  infer_instance

private lemma mem_interior_integrableExpSet_bernoulliHalf :
    (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (id : ℝ → ℝ) bernoulliHalfMeasure) := by
  have huniv : ProbabilityTheory.integrableExpSet (id : ℝ → ℝ) bernoulliHalfMeasure = Set.univ := by
    ext u
    simp [ProbabilityTheory.integrableExpSet, bernoulliHalfMeasure_def,
      ProbabilityTheory.integrable_bernoulliMeasure]
  simp [huniv]

private lemma hasFPowerSeriesAt_degenerateExp_one (lam : ℝ) :
    HasFPowerSeriesAt (Real.degenerateExp lam 1)
      (FormalMultilinearSeries.ofScalars ℝ
        (fun n ↦ PowerSeries.coeff n (PowerSeries.degExp lam 1))) 0 := by
  rw [hasFPowerSeriesAt_iff]
  have hcont : Continuous (fun t : ℝ ↦ |lam * t|) := by fun_prop
  have hlt0 : Filter.Tendsto (fun t : ℝ ↦ |lam * t|) (𝓝 0) (𝓝 0) := by
    simpa using hcont.tendsto 0
  filter_upwards [hlt0.eventually (Iio_mem_nhds zero_lt_one)] with t ht
  refine (Real.hasSum_degenerateExp (lam := lam) (x := 1) ht).congr_fun
    (fun n ↦ ?_) |>.trans_eq (by simp)
  rw [smul_eq_mul, FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_degExp,
    Algebra.smul_def, eq_ratCast]
  push_cast
  ring

private lemma taylorSeries_degMGF_bernoulliHalf (lam : ℝ) :
    TauCeti.taylorSeries (degMGF bernoulliHalfMeasure id lam) 0 =
      PowerSeries.C (1 / 2 : ℝ) * PowerSeries.degExp lam 1 + PowerSeries.C (1 / 2 : ℝ) := by
  have hfp := hasFPowerSeriesAt_degenerateExp_one lam
  have hdeg_ts : TauCeti.taylorSeries (Real.degenerateExp lam 1) 0 = PowerSeries.degExp lam 1 := by
    ext n
    rw [hfp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]
  have hev : degMGF bernoulliHalfMeasure id lam =ᶠ[𝓝 0]
      ((fun _ : ℝ ↦ (1 / 2 : ℝ)) * Real.degenerateExp lam 1 + fun _ : ℝ ↦ (1 / 2 : ℝ)) := by
    refine (degMGF_eventuallyEq_integral_degenerateExp bernoulliHalfMeasure id lam).trans ?_
    filter_upwards with t
    simp only [bernoulliHalfMeasure_def, Pi.add_apply, Pi.mul_apply, id_eq]
    rw [ProbabilityTheory.integral_bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨1 / 2, by norm_num⟩
      (fun z ↦ Real.degenerateExp lam z t)]
    simp only [Real.degenerateExp_zero_right, smul_eq_mul]
    norm_num
  have hmul_an : AnalyticAt ℝ ((fun _ : ℝ ↦ (1 / 2 : ℝ)) * Real.degenerateExp lam 1) 0 :=
    (analyticAt_const (v := (1 / 2 : ℝ))).mul hfp.analyticAt
  rw [TauCeti.taylorSeries_congr hev,
    TauCeti.taylorSeries_add hmul_an (analyticAt_const (v := (1 / 2 : ℝ))),
    TauCeti.taylorSeries_mul (analyticAt_const (v := (1 / 2 : ℝ))) hfp.analyticAt,
    TauCeti.taylorSeries_const, hdeg_ts]

private lemma taylorSeries_degMGF_bernoulliHalf_sub_one (lam : ℝ) :
    TauCeti.taylorSeries (degMGF bernoulliHalfMeasure id lam) 0 - 1 =
      PowerSeries.C (1 / 2 : ℝ) * (PowerSeries.degExp lam 1 - 1) := by
  rw [taylorSeries_degMGF_bernoulliHalf]
  have h1 : (1 : ℝ⟦X⟧) = PowerSeries.C (1 / 2 : ℝ) + PowerSeries.C (1 / 2 : ℝ) := by
    rw [← map_add]
    norm_num
  conv_lhs => rw [h1]
  ring

private lemma probDegStirlingSecond_bernoulliHalf (lam : ℝ) (n k : ℕ) :
    probDegStirlingSecond bernoulliHalfMeasure id lam n k =
      (1 / 2 : ℝ) ^ k * degenerateStirlingSecond lam n k := by
  rw [probDegStirlingSecond_def, taylorSeries_degMGF_bernoulliHalf_sub_one, mul_pow, ← map_pow,
    ← mul_smul_comm, PowerSeries.degExp_one_sub_one_pow (R := ℝ) lam k, smul_smul]
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [inv_mul_cancel₀ hk0, one_smul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_degStirlingSecondPow, eq_ratCast]
  push_cast
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0]

private lemma probDegRStirlingSecond_bernoulliHalf_one (lam : ℝ) (n k : ℕ) :
    probDegRStirlingSecond bernoulliHalfMeasure id lam 1 (n + 1) (k + 1) =
      (1 / 2 : ℝ) ^ (k + 1) *
        (PaperLib.degenerateRStirlingSecondAux lam 1 n k +
          degenerateStirlingSecond lam n k) := by
  have hprod :
      (TauCeti.taylorSeries (degMGF bernoulliHalfMeasure id lam) 0 - 1) ^ k *
          TauCeti.taylorSeries (degMGF bernoulliHalfMeasure id lam) 0 ^ 1 =
        PowerSeries.C ((1 / 2 : ℝ) ^ (k + 1)) *
          ((PowerSeries.degExp lam 1 - 1) ^ k * PowerSeries.degExp lam (1 : ℝ) +
            (PowerSeries.degExp lam 1 - 1) ^ k) := by
    rw [taylorSeries_degMGF_bernoulliHalf_sub_one, taylorSeries_degMGF_bernoulliHalf, pow_one,
      mul_pow, ← map_pow]
    have hhalf : PowerSeries.C ((1 / 2 : ℝ) ^ (k + 1)) =
        PowerSeries.C ((1 / 2 : ℝ) ^ k) * PowerSeries.C (1 / 2 : ℝ) := by
      rw [← map_mul, pow_succ]
    rw [hhalf]
    ring
  have hdeg_r : (PowerSeries.degExp lam 1 - 1) ^ k * PowerSeries.degExp lam (1 : ℝ) =
      (k.factorial : ℝ) • PaperLib.PowerSeries.degRStirlingSecondPow (R := ℝ) lam 1 k := by
    simpa only [Nat.cast_one] using
      PaperLib.PowerSeries.degExp_one_sub_one_pow_mul_degExp (R := ℝ) lam 1 k
  rw [probDegRStirlingSecond_add_add, probDegRStirlingSecondAux_def, smul_mul_assoc, hprod,
    ← mul_smul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, map_add, hdeg_r,
    PowerSeries.degExp_one_sub_one_pow (R := ℝ) lam k, PowerSeries.coeff_smul,
    PowerSeries.coeff_smul, PaperLib.PowerSeries.degRStirlingSecondPow_def,
    PowerSeries.coeff_mk, PowerSeries.coeff_degStirlingSecondPow, eq_ratCast]
  push_cast
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [smul_eq_mul]
  field_simp [hk0, hn0]

private lemma bernoulliHalf_var_ne_zero :
    (∫ z : ℝ, id z ^ 2 ∂bernoulliHalfMeasure) -
      (∫ z : ℝ, id z ∂bernoulliHalfMeasure) ^ 2 ≠ 0 := by
  have hm1 : ∫ z : ℝ, id z ∂bernoulliHalfMeasure = 1 / 2 := by
    rw [bernoulliHalfMeasure_def, ProbabilityTheory.integral_bernoulliMeasure]
    norm_num
  have hm2 : ∫ z : ℝ, id z ^ 2 ∂bernoulliHalfMeasure = 1 / 2 := by
    rw [bernoulliHalfMeasure_def, ProbabilityTheory.integral_bernoulliMeasure]
    norm_num
  rw [hm1, hm2]
  norm_num

private lemma degenerateStirlingSecond_two_two_one :
    degenerateStirlingSecond (2 : ℝ) 2 1 = -1 := by
  have h : degenerateStirlingSecond (2 : ℝ) (1 + 1) (0 + 1) = -1 := by
    rw [degenerateStirlingSecond_succ_succ, degenerateStirlingSecond_succ_zero,
      degenerateStirlingSecond_self]
    norm_num
  simpa using h

private lemma degenerateRStirlingSecondAux_two_one_one_zero :
    PaperLib.degenerateRStirlingSecondAux (2 : ℝ) 1 1 0 = 1 := by
  rw [PaperLib.degenerateRStirlingSecondAux_succ_zero,
    PaperLib.degenerateRStirlingSecondAux_zero_zero]
  norm_num

private lemma degenerateRStirlingSecondAux_two_one_two_zero :
    PaperLib.degenerateRStirlingSecondAux (2 : ℝ) 1 2 0 = -1 := by
  rw [PaperLib.degenerateRStirlingSecondAux_succ_zero,
    degenerateRStirlingSecondAux_two_one_one_zero]
  norm_num

private lemma degenerateRStirlingSecondAux_two_one_two_one :
    PaperLib.degenerateRStirlingSecondAux (2 : ℝ) 1 2 1 = 1 := by
  have h : PaperLib.degenerateRStirlingSecondAux (2 : ℝ) 1 (1 + 1) (0 + 1) = 1 := by
    rw [PaperLib.degenerateRStirlingSecondAux_succ_succ,
      PaperLib.degenerateRStirlingSecondAux_self,
      degenerateRStirlingSecondAux_two_one_one_zero]
    norm_num
  simpa using h

/-! ### Joint intended-domain non-vacuity and separation witness -/

/-- Joint intended-domain non-vacuity and parameter-separation witness:
exhibits a non-degenerate symmetric Bernoulli random variable $Y \sim \mathrm{Bernoulli}(1/2)$ on
$(\mathbb{R}, P)$ such that $0$ lies in the interior of the moment generating function existence
domain (`0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)`) and
$\mathrm{Var}(Y) = 1/4 \neq 0$, together with explicit evaluations of $S_{2, \lambda}^Y$,
$S_{2, \lambda}^{(r, Y)}$, $\mathrm{Bel}_{n, \lambda}^{(r, Y)}$, and separations between
$(Y, \lambda = 2, r = 1)$ and $Y \equiv 1$, $\lambda = 0$, and $r = 0$. -/
theorem exists_probDegRStirling_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : Ω → ℝ),
      (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y P) ∧
      (∫ ω, Y ω ^ 2 ∂P) - (∫ ω, Y ω ∂P) ^ 2 ≠ 0 ∧
      probDegStirlingSecond P Y 2 2 1 = -1 / 2 ∧
      probDegRStirlingSecond P Y 2 1 3 2 = 0 ∧
      probDegRBellPoly P Y 2 1 3 2 = 7 / 4 ∧
      probDegRStirlingSecond P Y 2 1 3 2 ≠
        probDegRStirlingSecond (Measure.dirac (1 : ℝ)) (fun _ ↦ 1) 2 1 3 2 ∧
      probDegRStirlingSecond P Y 2 1 3 2 ≠ probDegRStirlingSecond P Y 0 1 3 2 ∧
      probDegRStirlingSecond P Y 2 1 2 1 ≠ probDegRStirlingSecond P Y 2 0 2 1 := by
  have hprob := isProbabilityMeasure_bernoulliHalf
  have hint := mem_interior_integrableExpSet_bernoulliHalf
  have hvar := bernoulliHalf_var_ne_zero
  have hst2_20 : degenerateStirlingSecond (2 : ℝ) 2 0 = 0 :=
    degenerateStirlingSecond_succ_zero 2 1
  have hst2_21 := degenerateStirlingSecond_two_two_one
  have hst2_22 : degenerateStirlingSecond (2 : ℝ) 2 2 = 1 :=
    degenerateStirlingSecond_self 2 2
  have haux_2_10 := degenerateRStirlingSecondAux_two_one_one_zero
  have haux_2_20 := degenerateRStirlingSecondAux_two_one_two_zero
  have haux_2_21 := degenerateRStirlingSecondAux_two_one_two_one
  have haux_2_22 : PaperLib.degenerateRStirlingSecondAux (2 : ℝ) 1 2 2 = 1 :=
    PaperLib.degenerateRStirlingSecondAux_self 2 1 2
  have haux_0_10 : PaperLib.degenerateRStirlingSecondAux (0 : ℝ) 1 1 0 = 1 := by
    rw [PaperLib.degenerateRStirlingSecondAux_succ_zero,
      PaperLib.degenerateRStirlingSecondAux_zero_zero]
    norm_num
  have haux_0_21 : PaperLib.degenerateRStirlingSecondAux (0 : ℝ) 1 2 1 = 3 := by
    have h : PaperLib.degenerateRStirlingSecondAux (0 : ℝ) 1 (1 + 1) (0 + 1) = 3 := by
      rw [PaperLib.degenerateRStirlingSecondAux_succ_succ,
        PaperLib.degenerateRStirlingSecondAux_self, haux_0_10]
      norm_num
    simpa using h
  have hst0_21 : degenerateStirlingSecond (0 : ℝ) 2 1 = 1 := by
    have h : degenerateStirlingSecond (0 : ℝ) (1 + 1) (0 + 1) = 1 := by
      rw [degenerateStirlingSecond_succ_succ, degenerateStirlingSecond_succ_zero,
        degenerateStirlingSecond_self]
      norm_num
    simpa using h
  have hp_st : probDegStirlingSecond bernoulliHalfMeasure id 2 2 1 = -1 / 2 := by
    rw [probDegStirlingSecond_bernoulliHalf, hst2_21]
    norm_num
  have hp_r0 : probDegRStirlingSecond bernoulliHalfMeasure id 2 1 (2 + 1) (0 + 1) = -1 / 2 := by
    rw [probDegRStirlingSecond_bernoulliHalf_one, haux_2_20, hst2_20]
    norm_num
  have hp_r1 : probDegRStirlingSecond bernoulliHalfMeasure id 2 1 (2 + 1) (1 + 1) = 0 := by
    rw [probDegRStirlingSecond_bernoulliHalf_one, haux_2_21, hst2_21]
    norm_num
  have hp_r2 : probDegRStirlingSecond bernoulliHalfMeasure id 2 1 (2 + 1) (2 + 1) = 1 / 4 := by
    rw [probDegRStirlingSecond_bernoulliHalf_one, haux_2_22, hst2_22]
    norm_num
  have hp_bell : probDegRBellPoly bernoulliHalfMeasure id 2 1 3 2 = 7 / 4 := by
    rw [probDegRBellPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.reduceAdd] at hp_r0 hp_r1 hp_r2 ⊢
    rw [hp_r0, hp_r1, hp_r2]
    norm_num
  refine ⟨ℝ, inferInstance, bernoulliHalfMeasure, hprob, id, hint, hvar, hp_st, hp_r1, hp_bell,
    ?_, ?_, ?_⟩
  · have hdirac : probDegRStirlingSecond (Measure.dirac (1 : ℝ)) (fun _ ↦ 1) 2 1 3 2 = 1 := by
      have h : probDegRStirlingSecond (Measure.dirac (1 : ℝ)) (fun _ ↦ 1) 2 1 (2 + 1) (1 + 1) =
          1 := by
        rw [probDegRStirlingSecond_one, PaperLib.degenerateRStirlingSecond_add_add, haux_2_21]
      simpa using h
    rw [hp_r1, hdirac]
    norm_num
  · have hp0_r1 : probDegRStirlingSecond bernoulliHalfMeasure id 0 1 3 2 = 1 := by
      have h : probDegRStirlingSecond bernoulliHalfMeasure id 0 1 (2 + 1) (1 + 1) = 1 := by
        rw [probDegRStirlingSecond_bernoulliHalf_one, haux_0_21, hst0_21]
        norm_num
      simpa using h
    rw [hp_r1, hp0_r1]
    norm_num
  · have hp_10 : probDegRStirlingSecond bernoulliHalfMeasure id 2 1 (1 + 1) (0 + 1) = 1 / 2 := by
      rw [probDegRStirlingSecond_bernoulliHalf_one, haux_2_10, degenerateStirlingSecond_succ_zero]
      norm_num
    rw [probDegRStirlingSecond_zero_left]
    simp only [Nat.reduceAdd] at hp_10
    rw [hp_10, hp_st]
    norm_num

/-! ### Counterexamples disproving the misprinted Theorem 2.9 -/

/-- The right-hand side expression printed in the final polynomial basis identity of Kim and
Kim (`arXiv:2405.13323v1`, Section 2, equation `(26)`, labeled `\label{24}`), which contains the
index typo $S_{2, \lambda}^Y(n, i)$ in place of $S_{2, \lambda}^Y(n, j)$. -/
noncomputable def printedTheorem29RHS {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (lam x : ℝ) (r n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc i n,
    (Nat.signedStirlingFirst j i : ℝ) *
      probDegStirlingSecond P Y lam n i * (x + (r : ℝ)) ^ i

/-- Definitional unfolding of `printedTheorem29RHS`. -/
theorem printedTheorem29RHS_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (lam x : ℝ) (r n : ℕ) :
    printedTheorem29RHS P Y lam x r n =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc i n,
        (Nat.signedStirlingFirst j i : ℝ) *
          probDegStirlingSecond P Y lam n i * (x + (r : ℝ)) ^ i :=
  rfl

private lemma eval_descPochhammer_eq_sum_signedStirlingFirst (x : ℝ) (n : ℕ) :
    (descPochhammer ℝ n).eval x =
      ∑ k ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n k : ℝ) * x ^ k := by
  rw [← degenerateDescFactorial_one_left, ← eval_degenerateDescPochhammer,
    degenerateDescPochhammer_eq_sum_degenerateStirlingFirst (1 : ℝ) n, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Disproof of the misprinted polynomial basis identity in `arXiv:2405.13323v1` (Section 2,
equation `(26)`, labeled `\label{24}`) on the deterministic probability space
$(\mathbb{R}, \delta_1)$ with $Y \equiv 1$, nonzero parameter $\lambda = 1$, $r = 0$, $x = 2$,
$n = 2$, where the left-hand side evaluates to $2$ while the printed right-hand side evaluates
to $4$. -/
theorem printed_theorem_2_9_false_dirac :
    let P : Measure ℝ := Measure.dirac 1
    let Y : ℝ → ℝ := fun _ ↦ 1
    (1 : ℝ) ≠ 0 ∧
    (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y P) ∧
    (∑ k ∈ Finset.range 3,
        probDegRStirlingSecond P Y 1 0 (2 + 0) (k + 0) * (descPochhammer ℝ k).eval 2) = 2 ∧
    printedTheorem29RHS P Y 1 2 0 2 = 4 ∧
    (∑ k ∈ Finset.range 3,
        probDegRStirlingSecond P Y 1 0 (2 + 0) (k + 0) * (descPochhammer ℝ k).eval 2) ≠
      printedTheorem29RHS P Y 1 2 0 2 := by
  intro P Y
  have hint : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y P) := by
    have huniv : ProbabilityTheory.integrableExpSet Y P = Set.univ := by
      ext u
      simp [ProbabilityTheory.integrableExpSet, P, integrable_dirac]
    simp [huniv]
  have hds20 : degenerateStirlingSecond (1 : ℝ) 2 0 = 0 :=
    degenerateStirlingSecond_succ_zero 1 1
  have hds21 : degenerateStirlingSecond (1 : ℝ) 2 1 = 0 := by
    change degenerateStirlingSecond (1 : ℝ) (1 + 1) (0 + 1) = 0
    rw [degenerateStirlingSecond_succ_succ, degenerateStirlingSecond_succ_zero,
      degenerateStirlingSecond_self]
    norm_num
  have hds22 : degenerateStirlingSecond (1 : ℝ) 2 2 = 1 :=
    degenerateStirlingSecond_self 1 2
  have hs1_00 : Nat.signedStirlingFirst 0 0 = 1 := rfl
  have hs1_10 : Nat.signedStirlingFirst 1 0 = 0 := rfl
  have hs1_11 : Nat.signedStirlingFirst 1 1 = 1 := rfl
  have hs1_20 : Nat.signedStirlingFirst 2 0 = 0 := rfl
  have hs1_21 : Nat.signedStirlingFirst 2 1 = -1 := rfl
  have hs1_22 : Nat.signedStirlingFirst 2 2 = 1 := rfl
  have hlhs :
      (∑ k ∈ Finset.range 3,
          probDegRStirlingSecond P Y 1 0 (2 + 0) (k + 0) * (descPochhammer ℝ k).eval 2) = 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Y, Nat.add_zero, probDegRStirlingSecond_zero_left, probDegStirlingSecond_one,
      eval_descPochhammer_eq_sum_signedStirlingFirst]
    norm_num [Finset.sum_range_succ, hds20, hds21, hds22, hs1_00, hs1_10, hs1_11,
      hs1_20, hs1_21, hs1_22]
  have hrhs : printedTheorem29RHS P Y 1 2 0 2 = 4 := by
    simp only [printedTheorem29RHS_def, Y, probDegStirlingSecond_one]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : Finset.Icc 0 2 = {0, 1, 2} := by decide
    have h1 : Finset.Icc 1 2 = {1, 2} := by decide
    have h2 : Finset.Icc 2 2 = {2} := by decide
    rw [h0, h1, h2]
    norm_num [hds20, hds21, hds22, hs1_00, hs1_10, hs1_11, hs1_20, hs1_21, hs1_22]
  refine ⟨one_ne_zero, hint, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- Disproof of the misprinted polynomial basis identity in `arXiv:2405.13323v1` (Section 2,
equation `(26)`, labeled `\label{24}`) on the genuinely non-degenerate symmetric Bernoulli
random variable $Y \sim \mathrm{Bernoulli}(1/2)$ with nonzero parameter $\lambda = 2$, $r = 1$,
$x = 1$, $n = 2$, where the left-hand side evaluates to $-1/2$ while the printed right-hand side
evaluates to $1$. -/
theorem printed_theorem_2_9_false_bernoulli :
    let P : Measure ℝ :=
      ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨1 / 2, by norm_num⟩
    (2 : ℝ) ≠ 0 ∧
    (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (id : ℝ → ℝ) P) ∧
    (∫ z : ℝ, id z ^ 2 ∂P) - (∫ z : ℝ, id z ∂P) ^ 2 ≠ 0 ∧
    (∑ k ∈ Finset.range 3,
        probDegRStirlingSecond P id 2 1 (2 + 1) (k + 1) * (descPochhammer ℝ k).eval 1) = -1 / 2 ∧
    printedTheorem29RHS P id 2 1 1 2 = 1 ∧
    (∑ k ∈ Finset.range 3,
        probDegRStirlingSecond P id 2 1 (2 + 1) (k + 1) * (descPochhammer ℝ k).eval 1) ≠
      printedTheorem29RHS P id 2 1 1 2 := by
  intro P
  change (2 : ℝ) ≠ 0 ∧
    (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (id : ℝ → ℝ) bernoulliHalfMeasure) ∧
    (∫ z : ℝ, id z ^ 2 ∂bernoulliHalfMeasure) -
      (∫ z : ℝ, id z ∂bernoulliHalfMeasure) ^ 2 ≠ 0 ∧
    (∑ k ∈ Finset.range 3,
        probDegRStirlingSecond bernoulliHalfMeasure id 2 1 (2 + 1) (k + 1) *
          (descPochhammer ℝ k).eval 1) = -1 / 2 ∧
    printedTheorem29RHS bernoulliHalfMeasure id 2 1 1 2 = 1 ∧
    (∑ k ∈ Finset.range 3,
        probDegRStirlingSecond bernoulliHalfMeasure id 2 1 (2 + 1) (k + 1) *
          (descPochhammer ℝ k).eval 1) ≠
      printedTheorem29RHS bernoulliHalfMeasure id 2 1 1 2
  have hprob := isProbabilityMeasure_bernoulliHalf
  have hint := mem_interior_integrableExpSet_bernoulliHalf
  have hvar := bernoulliHalf_var_ne_zero
  have hst2_20 : degenerateStirlingSecond (2 : ℝ) 2 0 = 0 :=
    degenerateStirlingSecond_succ_zero 2 1
  have hst2_21 := degenerateStirlingSecond_two_two_one
  have hst2_22 : degenerateStirlingSecond (2 : ℝ) 2 2 = 1 :=
    degenerateStirlingSecond_self 2 2
  have haux_2_20 := degenerateRStirlingSecondAux_two_one_two_zero
  have haux_2_21 := degenerateRStirlingSecondAux_two_one_two_one
  have haux_2_22 : PaperLib.degenerateRStirlingSecondAux (2 : ℝ) 1 2 2 = 1 :=
    PaperLib.degenerateRStirlingSecondAux_self 2 1 2
  have hs1_00 : Nat.signedStirlingFirst 0 0 = 1 := rfl
  have hs1_10 : Nat.signedStirlingFirst 1 0 = 0 := rfl
  have hs1_11 : Nat.signedStirlingFirst 1 1 = 1 := rfl
  have hs1_20 : Nat.signedStirlingFirst 2 0 = 0 := rfl
  have hs1_21 : Nat.signedStirlingFirst 2 1 = -1 := rfl
  have hs1_22 : Nat.signedStirlingFirst 2 2 = 1 := rfl
  have hlhs :
      (∑ k ∈ Finset.range 3,
          probDegRStirlingSecond bernoulliHalfMeasure id 2 1 (2 + 1) (k + 1) *
            (descPochhammer ℝ k).eval 1) = -1 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [probDegRStirlingSecond_bernoulliHalf_one,
      eval_descPochhammer_eq_sum_signedStirlingFirst]
    norm_num [Finset.sum_range_succ, hst2_20, hst2_21, hst2_22, haux_2_20, haux_2_21, haux_2_22,
      hs1_00, hs1_10, hs1_11, hs1_20, hs1_21, hs1_22]
  have hrhs : printedTheorem29RHS bernoulliHalfMeasure id 2 1 1 2 = 1 := by
    simp only [printedTheorem29RHS_def, probDegStirlingSecond_bernoulliHalf]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : Finset.Icc 0 2 = {0, 1, 2} := by decide
    have h1 : Finset.Icc 1 2 = {1, 2} := by decide
    have h2 : Finset.Icc 2 2 = {2} := by decide
    rw [h0, h1, h2]
    norm_num [hst2_20, hst2_21, hst2_22, hs1_00, hs1_10, hs1_11, hs1_20, hs1_21, hs1_22]
  refine ⟨by norm_num, hint, hvar, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

end Papers.arxiv_2405_13323
