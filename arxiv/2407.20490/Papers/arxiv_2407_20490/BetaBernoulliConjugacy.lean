module

public import PaperLib.Probability.Distributions.ConjugateDisintegration

/-!
# Beta–Bernoulli Conjugate Posterior, Sequential Updating, and Beta Mode Calibration

Formalization of the beta–Bernoulli process, conjugate posterior theorem, sequential parameter
update, and beta mode calibration from Marco Tezzele, Steven Carr, Ufuk Topcu, and Karen E.
Willcox, *Adaptive planning for risk-aware predictive digital twins* (`arXiv:2407.20490`),
Sections 3.1, 4.1, 4.3, and 4.4.

## Main declarations

- `Papers.arxiv_2407_20490.clampedBernoulliMeasure`,
  `Papers.arxiv_2407_20490.clampedBernoulliSeqKernel`,
  `Papers.arxiv_2407_20490.bernoulliSeqSuccessCount`: clamped Bernoulli trial law, conditionally
  i.i.d. Bernoulli sequence kernel, and finite-sequence success count.
- `Papers.arxiv_2407_20490.iIndepFun_eval_clampedBernoulliSeqKernel`,
  `Papers.arxiv_2407_20490.clampedBernoulliSeqKernel_real_eval_true`,
  `Papers.arxiv_2407_20490.clampedBernoulliSeqKernel_singleton`: conditional independence of trials,
  coordinate success probability, and exact sequence likelihood.
- `Papers.arxiv_2407_20490.betaBernoulliPosteriorKernel`,
  `Papers.arxiv_2407_20490.bind_betaMeasure_clampedBernoulliSeqKernel_singleton`,
  `Papers.arxiv_2407_20490.bind_betaMeasure_clampedBernoulliSeqKernel_singleton_ne_zero`,
  `Papers.arxiv_2407_20490.map_swap_compProd_betaMeasure_clampedBernoulliSeqKernel`,
  `Papers.arxiv_2407_20490.condDistrib_apply_eq_betaMeasure_of_bernoulliSeq`: exact predictive
  singleton mass, joint Bayes reversal, and everywhere regular conditional beta posterior.
- `Papers.arxiv_2407_20490.betaBernoulliStepUpdate`,
  `Papers.arxiv_2407_20490.betaBernoulliSeqUpdate`,
  `Papers.arxiv_2407_20490.betaBernoulliSeqUpdate_eq`,
  `Papers.arxiv_2407_20490.betaBernoulliSeqUpdate_eq_of_perm`,
  `Papers.arxiv_2407_20490.betaMeasure_betaBernoulliSeqUpdate_ofFn`: sequential conjugate updating
  and order-invariance.
- `Papers.arxiv_2407_20490.betaMode`, `Papers.arxiv_2407_20490.betaMode_mem_Ioo`,
  `Papers.arxiv_2407_20490.betaPDFReal_lt_betaMode`,
  `Papers.arxiv_2407_20490.isMaxOn_betaPDFReal_betaMode`,
  `Papers.arxiv_2407_20490.betaMode_two_eq_iff`,
  `Papers.arxiv_2407_20490.betaMode_lt_mean_of_lt`,
  `Papers.arxiv_2407_20490.betaMode_uav_priors`: beta distribution mode formula, strict global
  unimodality / MAP optimality, and UAV prior calibration.

## Source correspondence

- `main_with_bib.tex`:
  - Section 3.1 (`\label{sec:mdp}`, beta–Bernoulli process, Eq. (10)):
    `clampedBernoulliMeasure`, `clampedBernoulliSeqKernel`,
    `iIndepFun_eval_clampedBernoulliSeqKernel`, `clampedBernoulliSeqKernel_real_eval_true`,
    `bernoulliSeqSuccessCount`, `clampedBernoulliSeqKernel_singleton`.
  - Section 3.1 (beta–Bernoulli conjugate posterior and sequential updating):
    `betaBernoulliPosteriorKernel`, `bind_betaMeasure_clampedBernoulliSeqKernel_singleton`,
    `map_swap_compProd_betaMeasure_clampedBernoulliSeqKernel`,
    `condDistrib_apply_eq_betaMeasure_of_bernoulliSeq`, `betaBernoulliStepUpdate`,
    `betaBernoulliSeqUpdate`, `betaBernoulliSeqUpdate_eq`,
    `betaBernoulliSeqUpdate_eq_of_perm`, `betaMeasure_betaBernoulliSeqUpdate_ofFn`.
  - Section 4.1 (`\label{eq:betamode}`): `betaMode`, `betaMode_mem_Ioo`,
    `betaPDFReal_lt_betaMode`, `isMaxOn_betaPDFReal_betaMode`, `betaMode_two_eq_iff`,
    `betaMode_lt_mean_of_lt`.
  - Sections 4.3–4.4 (UAV prior calibrations $\mathcal{B}e(2, 66)$, $\mathcal{B}e(2, 20)$,
    $\mathcal{B}e(2, 14)$, $\mathcal{B}e(2, 5)$): `betaMode_uav_priors`.
-/

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2407_20490

/-! ### Clamped Bernoulli trial measure and conditionally i.i.d. sequence kernel -/

section ClampedBernoulli

/-- Clamped Bernoulli probability measure on `Bool` with parameter `q : ℝ` projected onto
`[0, 1]`, assigning mass `proj_{[0, 1]}(q)` to `true` and `1 - proj_{[0, 1]}(q)` to `false`. -/
noncomputable def clampedBernoulliMeasure (q : ℝ) : Measure Bool :=
  ENNReal.ofReal (Set.projIcc (0 : ℝ) 1 zero_le_one q) • Measure.dirac true +
    ENNReal.ofReal (1 - Set.projIcc (0 : ℝ) 1 zero_le_one q) • Measure.dirac false

/-- Definitional formula for `Papers.arxiv_2407_20490.clampedBernoulliMeasure`. -/
theorem clampedBernoulliMeasure_def (q : ℝ) :
    clampedBernoulliMeasure q =
      ENNReal.ofReal (Set.projIcc (0 : ℝ) 1 zero_le_one q) • Measure.dirac true +
        ENNReal.ofReal (1 - Set.projIcc (0 : ℝ) 1 zero_le_one q) • Measure.dirac false := rfl

/-- `clampedBernoulliMeasure q` is a probability measure for every `q : ℝ`. -/
instance instIsProbabilityMeasureClampedBernoulliMeasure (q : ℝ) :
    IsProbabilityMeasure (clampedBernoulliMeasure q) where
  measure_univ := by
    have hp : (0 : ℝ) ≤ Set.projIcc (0 : ℝ) 1 zero_le_one q :=
      (Set.projIcc (0 : ℝ) 1 zero_le_one q).2.1
    have h1p : (0 : ℝ) ≤ 1 - Set.projIcc (0 : ℝ) 1 zero_le_one q :=
      sub_nonneg.mpr (Set.projIcc (0 : ℝ) 1 zero_le_one q).2.2
    rw [clampedBernoulliMeasure_def]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add hp h1p, add_sub_cancel, ENNReal.ofReal_one]

/-- `clampedBernoulliMeasure q` is a probability measure for every `q : ℝ`. -/
theorem isProbabilityMeasure_clampedBernoulliMeasure (q : ℝ) :
    IsProbabilityMeasure (clampedBernoulliMeasure q) :=
  instIsProbabilityMeasureClampedBernoulliMeasure q

/-- Mass assigned to `{true}` by `clampedBernoulliMeasure q`. -/
@[simp, grind =]
theorem clampedBernoulliMeasure_singleton_true_eq (q : ℝ) :
    clampedBernoulliMeasure q {true} =
      ENNReal.ofReal (Set.projIcc (0 : ℝ) 1 zero_le_one q) := by
  rw [clampedBernoulliMeasure_def]
  simp

/-- Mass assigned to `{false}` by `clampedBernoulliMeasure q`. -/
@[simp, grind =]
theorem clampedBernoulliMeasure_singleton_false_eq (q : ℝ) :
    clampedBernoulliMeasure q {false} =
      ENNReal.ofReal (1 - Set.projIcc (0 : ℝ) 1 zero_le_one q) := by
  rw [clampedBernoulliMeasure_def]
  simp

/-- For `q ∈ [0, 1]`, `clampedBernoulliMeasure q` assigns mass `ENNReal.ofReal q` to `{true}`. -/
theorem clampedBernoulliMeasure_singleton_true {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    clampedBernoulliMeasure q {true} = ENNReal.ofReal q := by
  rw [clampedBernoulliMeasure_singleton_true_eq, Set.projIcc_of_mem zero_le_one hq]

/-- For `q ∈ [0, 1]`, `clampedBernoulliMeasure q` assigns mass `ENNReal.ofReal (1 - q)` to
`{false}`. -/
theorem clampedBernoulliMeasure_singleton_false {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    clampedBernoulliMeasure q {false} = ENNReal.ofReal (1 - q) := by
  rw [clampedBernoulliMeasure_singleton_false_eq, Set.projIcc_of_mem zero_le_one hq]

/-- Measurability of the `n`-fold product of `clampedBernoulliMeasure q` as a function of `q`. -/
theorem measurable_pi_clampedBernoulliMeasure (n : ℕ) :
    Measurable fun q : ℝ ↦ Measure.pi (fun _ : Fin n ↦ clampedBernoulliMeasure q) := by
  classical
  have hproj :
      Continuous fun q : ℝ ↦ ((Set.projIcc (0 : ℝ) 1 zero_le_one q : Set.Icc (0 : ℝ) 1) : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  have hsing : ∀ b : Bool, Measurable fun q : ℝ ↦ clampedBernoulliMeasure q {b} := fun b ↦ by
    cases b
    · simp only [clampedBernoulliMeasure_singleton_false_eq]
      exact (continuous_const.sub hproj).measurable.ennreal_ofReal
    · simp only [clampedBernoulliMeasure_singleton_true_eq]
      exact hproj.measurable.ennreal_ofReal
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  have hsum : (fun q : ℝ ↦ Measure.pi (fun _ : Fin n ↦ clampedBernoulliMeasure q) s) =
      fun q : ℝ ↦ ∑ x : Fin n → Bool, if x ∈ s then
        ∏ i : Fin n, clampedBernoulliMeasure q {x i} else 0 := by
    funext q
    rw [← Measure.sum_smul_dirac (Measure.pi (fun _ : Fin n ↦ clampedBernoulliMeasure q)),
      Measure.sum_apply _ MeasurableSet.of_discrete, tsum_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Measure.pi_singleton]
  rw [hsum]
  refine Finset.measurable_sum Finset.univ fun x _ ↦ ?_
  by_cases hx : x ∈ s
  · simp only [ite_eq_left hx]
    exact Finset.measurable_prod Finset.univ fun i _ ↦ hsing (x i)
  · simp only [ite_eq_right hx]
    exact measurable_const

/-- Conditionally i.i.d. Bernoulli sequence kernel `ℝ ↝ (Fin n → Bool)` mapping `q : ℝ` to the
`n`-fold product of `clampedBernoulliMeasure q`. -/
noncomputable def clampedBernoulliSeqKernel (n : ℕ) : Kernel ℝ (Fin n → Bool) where
  toFun q := Measure.pi (fun _ : Fin n ↦ clampedBernoulliMeasure q)
  measurable' := measurable_pi_clampedBernoulliMeasure n

/-- Definitional kernel equality for `Papers.arxiv_2407_20490.clampedBernoulliSeqKernel`. -/
theorem clampedBernoulliSeqKernel_def (n : ℕ) :
    clampedBernoulliSeqKernel n =
      ⟨fun q ↦ Measure.pi (fun _ : Fin n ↦ clampedBernoulliMeasure q),
        measurable_pi_clampedBernoulliMeasure n⟩ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2407_20490.clampedBernoulliSeqKernel` at parameter `q`.
-/
@[simp, grind =]
theorem clampedBernoulliSeqKernel_apply (n : ℕ) (q : ℝ) :
    clampedBernoulliSeqKernel n q = Measure.pi (fun _ : Fin n ↦ clampedBernoulliMeasure q) := rfl

/-- `clampedBernoulliSeqKernel n` is a Markov kernel for every `n : ℕ`. -/
instance instIsMarkovKernelClampedBernoulliSeqKernel (n : ℕ) :
    IsMarkovKernel (clampedBernoulliSeqKernel n) where
  isProbabilityMeasure q := by
    rw [clampedBernoulliSeqKernel_apply]
    infer_instance

/-- Conditional independence of the `n` Bernoulli trial coordinates under
`clampedBernoulliSeqKernel n q` for every `q : ℝ`. -/
theorem iIndepFun_eval_clampedBernoulliSeqKernel (n : ℕ) (q : ℝ) :
    iIndepFun (fun (i : Fin n) (x : Fin n → Bool) ↦ x i) (clampedBernoulliSeqKernel n q) := by
  rw [clampedBernoulliSeqKernel_apply]
  exact iIndepFun_pi (X := fun (_ : Fin n) (b : Bool) ↦ b) (fun _ ↦ aemeasurable_id)

/-- For every `q ∈ [0, 1]` and trial index `i : Fin n`, the real probability that coordinate `i`
equals `true` under `clampedBernoulliSeqKernel n q` is `q`. -/
theorem clampedBernoulliSeqKernel_real_eval_true (n : ℕ) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin n) :
    (clampedBernoulliSeqKernel n q).real {x : Fin n → Bool | x i = true} = q := by
  rw [clampedBernoulliSeqKernel_apply, Measure.real]
  have hset : {x : Fin n → Bool | x i = true} =
      Set.pi ({i} : Finset (Fin n)) (fun _ ↦ ({true} : Set Bool)) := by
    ext x
    simp
  rw [hset, Measure.pi_pi_finset, Finset.prod_singleton,
    clampedBernoulliMeasure_singleton_true hq, ENNReal.toReal_ofReal hq.1]

/-- Number of `true` entries (success count `k = ∑ i, x_i`) in a finite Boolean sequence. -/
def bernoulliSeqSuccessCount {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i = true).card

/-- Definitional equality for `Papers.arxiv_2407_20490.bernoulliSeqSuccessCount`. -/
theorem bernoulliSeqSuccessCount_def {n : ℕ} (x : Fin n → Bool) :
    bernoulliSeqSuccessCount x = (Finset.univ.filter fun i : Fin n ↦ x i = true).card := rfl

/-- The success count of a length-`n` Boolean sequence is at most `n`. -/
theorem bernoulliSeqSuccessCount_le {n : ℕ} (x : Fin n → Bool) :
    bernoulliSeqSuccessCount x ≤ n := by
  rw [bernoulliSeqSuccessCount_def]
  exact (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin n)

/-- Exact singleton likelihood of a Boolean sequence `x : Fin n → Bool` under
`clampedBernoulliSeqKernel n q` for `q ∈ [0, 1]`. -/
theorem clampedBernoulliSeqKernel_singleton {n : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin n → Bool) :
    clampedBernoulliSeqKernel n q {x} =
      ENNReal.ofReal (q ^ bernoulliSeqSuccessCount x *
        (1 - q) ^ (n - bernoulliSeqSuccessCount x)) := by
  rw [clampedBernoulliSeqKernel_apply, Measure.pi_singleton]
  have h1q : (0 : ℝ) ≤ 1 - q := sub_nonneg.mpr hq.2
  have hpart := (Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i : Fin n ↦ x i = true) (fun i : Fin n ↦ clampedBernoulliMeasure q {x i})).symm
  rw [hpart]
  have htrue : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i = true),
      clampedBernoulliMeasure q {x i}) =
      ENNReal.ofReal (q ^ bernoulliSeqSuccessCount x) := by
    have hcongr : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i = true),
        clampedBernoulliMeasure q {x i}) =
        ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ x i = true), ENNReal.ofReal q := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2, clampedBernoulliMeasure_singleton_true hq]
    rw [hcongr, Finset.prod_const, ← ENNReal.ofReal_pow hq.1, bernoulliSeqSuccessCount_def]
  have hfalse : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬x i = true),
      clampedBernoulliMeasure q {x i}) =
      ENNReal.ofReal ((1 - q) ^ (n - bernoulliSeqSuccessCount x)) := by
    have hcongr : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬x i = true),
        clampedBernoulliMeasure q {x i}) =
        ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬x i = true), ENNReal.ofReal (1 - q) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hxf : x i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
      rw [hxf, clampedBernoulliMeasure_singleton_false hq]
    have hcard : (Finset.univ.filter (fun i : Fin n ↦ ¬x i = true)).card =
        n - bernoulliSeqSuccessCount x := by
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i : Fin n ↦ x i = true)
      rw [Finset.card_univ, Fintype.card_fin, ← bernoulliSeqSuccessCount_def] at hadd
      omega
    rw [hcongr, Finset.prod_const, hcard, ← ENNReal.ofReal_pow h1q]
  rw [htrue, hfalse, ← ENNReal.ofReal_mul (pow_nonneg hq.1 _)]

end ClampedBernoulli

/-! ### Beta–Bernoulli conjugate posterior theorem and sequential updating -/

section BetaBernoulliConjugacy

/-- Beta–Bernoulli conjugate posterior kernel `(Fin n → Bool) ↝ ℝ` mapping an observed binary
sequence `x` with `k = bernoulliSeqSuccessCount x` successes to `Beta(a + k, b + (n - k))`. -/
noncomputable def betaBernoulliPosteriorKernel (n : ℕ) (a b : ℝ) : Kernel (Fin n → Bool) ℝ where
  toFun x :=
    betaMeasure (a + bernoulliSeqSuccessCount x)
      (b + ((n - bernoulliSeqSuccessCount x : ℕ) : ℝ))
  measurable' := Measurable.of_discrete

/-- Definitional kernel equality for `Papers.arxiv_2407_20490.betaBernoulliPosteriorKernel`. -/
theorem betaBernoulliPosteriorKernel_def (n : ℕ) (a b : ℝ) :
    betaBernoulliPosteriorKernel n a b =
      ⟨fun x ↦ betaMeasure (a + bernoulliSeqSuccessCount x)
        (b + ((n - bernoulliSeqSuccessCount x : ℕ) : ℝ)), Measurable.of_discrete⟩ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2407_20490.betaBernoulliPosteriorKernel` at sequence
`x`. -/
@[simp, grind =]
theorem betaBernoulliPosteriorKernel_apply (n : ℕ) (a b : ℝ) (x : Fin n → Bool) :
    betaBernoulliPosteriorKernel n a b x =
      betaMeasure (a + bernoulliSeqSuccessCount x)
        (b + ((n - bernoulliSeqSuccessCount x : ℕ) : ℝ)) := rfl

/-- For strictly positive prior shapes `a, b > 0`, `betaBernoulliPosteriorKernel n a b` is a
Markov kernel. -/
theorem isMarkovKernel_betaBernoulliPosteriorKernel (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsMarkovKernel (betaBernoulliPosteriorKernel n a b) where
  isProbabilityMeasure x := by
    rw [betaBernoulliPosteriorKernel_apply]
    exact isProbabilityMeasureBeta
      (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _))
      (add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg _))

private lemma beta_bernoulliSeq_density_mul_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {n : ℕ} (x : Fin n → Bool) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    betaPDF a b q * clampedBernoulliSeqKernel n q {x} =
      ENNReal.ofReal
          (beta (a + bernoulliSeqSuccessCount x)
            (b + ((n - bernoulliSeqSuccessCount x : ℕ) : ℝ)) / beta a b) *
        betaPDF (a + bernoulliSeqSuccessCount x)
          (b + ((n - bernoulliSeqSuccessCount x : ℕ) : ℝ)) q := by
  set k : ℕ := bernoulliSeqSuccessCount x
  have hak : 0 < a + (k : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k)
  have hbnk : 0 < b + ((n - k : ℕ) : ℝ) := add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg (n - k))
  have hlik : clampedBernoulliSeqKernel n q {x} =
      ENNReal.ofReal (q ^ k * (1 - q) ^ (n - k)) :=
    clampedBernoulliSeqKernel_singleton ⟨hq.1.le, hq.2.le⟩ x
  change ENNReal.ofReal (betaPDFReal a b q) * _ =
    _ * ENNReal.ofReal (betaPDFReal (a + k) (b + ((n - k : ℕ) : ℝ)) q)
  rw [hlik, ← ENNReal.ofReal_mul (TauCeti.Probability.betaPDFReal_nonneg ha hb q),
    ← ENNReal.ofReal_mul (div_nonneg (beta_pos hak hbnk).le (beta_pos ha hb).le)]
  congr 1
  rw [betaPDFReal, ite_eq_left ⟨hq.1, hq.2⟩, betaPDFReal, ite_eq_left ⟨hq.1, hq.2⟩]
  have hpow1 : q ^ (a - 1) * q ^ k = q ^ (a + (k : ℝ) - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hq.1]; congr 1; ring
  have hpow2 : (1 - q) ^ (b - 1) * (1 - q) ^ (n - k) =
      (1 - q) ^ (b + ((n - k : ℕ) : ℝ) - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (sub_pos.mpr hq.2)]; congr 1; ring
  have hbetapos : beta (a + (k : ℝ)) (b + ((n - k : ℕ) : ℝ)) ≠ 0 := (beta_pos hak hbnk).ne'
  calc
    1 / beta a b * q ^ (a - 1) * (1 - q) ^ (b - 1) * (q ^ k * (1 - q) ^ (n - k)) =
      1 / beta a b * ((q ^ (a - 1) * q ^ k) * ((1 - q) ^ (b - 1) * (1 - q) ^ (n - k))) := by
        ring
    _ = beta (a + k) (b + ((n - k : ℕ) : ℝ)) / beta a b *
        (1 / beta (a + k) (b + ((n - k : ℕ) : ℝ)) *
          q ^ (a + (k : ℝ) - 1) * (1 - q) ^ (b + ((n - k : ℕ) : ℝ) - 1)) := by
        rw [hpow1, hpow2]; field_simp [hbetapos, (beta_pos ha hb).ne']

private lemma setLIntegral_beta_bernoulliSeq_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {n : ℕ} (x : Fin n → Bool) {A : Set ℝ} (hA : MeasurableSet A) :
    (∫⁻ q in A, clampedBernoulliSeqKernel n q {x} ∂betaMeasure a b) =
      ENNReal.ofReal
          (beta (a + bernoulliSeqSuccessCount x)
            (b + ((n - bernoulliSeqSuccessCount x : ℕ) : ℝ)) / beta a b) *
        betaBernoulliPosteriorKernel n a b x A := by
  rw [betaBernoulliPosteriorKernel_apply,
    TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo a b,
    TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo
      (a + bernoulliSeqSuccessCount x)
      (b + ((n - bernoulliSeqSuccessCount x : ℕ) : ℝ))]
  have hf₁ : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  have hf₂ : Measurable (betaPDF (a + bernoulliSeqSuccessCount x)
      (b + ((n - bernoulliSeqSuccessCount x : ℕ) : ℝ))) :=
    (measurable_betaPDFReal _ _).ennreal_ofReal
  have hg : Measurable fun q : ℝ ↦ clampedBernoulliSeqKernel n q {x} :=
    (clampedBernoulliSeqKernel n).measurable_coe (measurableSet_singleton x)
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hf₁ hg hA]
  change (∫⁻ q in A, betaPDF a b q * clampedBernoulliSeqKernel n q {x}
    ∂volume.restrict (Set.Ioo (0 : ℝ) 1)) = _
  rw [Measure.restrict_comm hA,
    setLIntegral_congr_fun measurableSet_Ioo
      (fun q hq ↦ beta_bernoulliSeq_density_mul_eq ha hb x hq),
    Measure.restrict_comm measurableSet_Ioo,
    lintegral_const_mul _ hf₂, withDensity_apply _ hA]

/-- Exact predictive singleton probability of any binary sequence `x : Fin n → Bool` under the
beta–Bernoulli model with shapes `a, b > 0`. Notice that it depends on `x` only through the
success count `bernoulliSeqSuccessCount x` (exchangeability). -/
theorem bind_betaMeasure_clampedBernoulliSeqKernel_singleton {n : ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (x : Fin n → Bool) :
    ((betaMeasure a b).bind (clampedBernoulliSeqKernel n)) {x} =
      ENNReal.ofReal
        (beta (a + bernoulliSeqSuccessCount x)
          (b + ((n - bernoulliSeqSuccessCount x : ℕ) : ℝ)) / beta a b) := by
  rw [Measure.bind_apply (measurableSet_singleton x) (clampedBernoulliSeqKernel n).aemeasurable,
    ← setLIntegral_univ, setLIntegral_beta_bernoulliSeq_eq ha hb x MeasurableSet.univ]
  let _ := isMarkovKernel_betaBernoulliPosteriorKernel n ha hb
  rw [measure_univ, mul_one]

/-- Every finite binary sequence `x : Fin n → Bool` has strictly positive predictive mass under
the beta–Bernoulli model with shapes `a, b > 0`. -/
theorem bind_betaMeasure_clampedBernoulliSeqKernel_singleton_ne_zero {n : ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (x : Fin n → Bool) :
    ((betaMeasure a b).bind (clampedBernoulliSeqKernel n)) {x} ≠ 0 := by
  rw [bind_betaMeasure_clampedBernoulliSeqKernel_singleton ha hb x, ENNReal.ofReal_ne_zero_iff]
  exact div_pos
    (beta_pos (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _))
      (add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg _)))
    (beta_pos ha hb)

/-- Exact joint Bayes reversal for the beta–Bernoulli process: reversing
`Beta(a, b) ⊗ₘ clampedBernoulliSeqKernel n` yields the predictive sequence law composed with
`betaBernoulliPosteriorKernel n a b`. -/
theorem map_swap_compProd_betaMeasure_clampedBernoulliSeqKernel (n : ℕ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    (betaMeasure a b ⊗ₘ clampedBernoulliSeqKernel n).map Prod.swap =
      ((betaMeasure a b).bind (clampedBernoulliSeqKernel n)) ⊗ₘ
        betaBernoulliPosteriorKernel n a b := by
  let _ := isProbabilityMeasureBeta ha hb
  let _ := isMarkovKernel_betaBernoulliPosteriorKernel n ha hb
  rw [map_swap_compProd_eq_compProd_iff]
  intro x A hA
  rw [bind_betaMeasure_clampedBernoulliSeqKernel_singleton ha hb x]
  exact setLIntegral_beta_bernoulliSeq_eq ha hb x hA

/-- Everywhere regular conditional posterior for the beta–Bernoulli process: for any finite
measure space `(Ω, P)` and random variables `(Q, X)` with joint law
`Beta(a, b) ⊗ₘ clampedBernoulliSeqKernel n` (`a, b > 0`), the regular conditional distribution of
`Q` given `X = x` equals `Beta(a + k, b + (n - k))` for every `x : Fin n → Bool`, where
`k = bernoulliSeqSuccessCount x`. -/
theorem condDistrib_apply_eq_betaMeasure_of_bernoulliSeq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {Q : Ω → ℝ} {X : Ω → (Fin n → Bool)} (hQ : AEMeasurable Q P) (hX : AEMeasurable X P)
    (hjoint : P.map (fun ω ↦ (Q ω, X ω)) = betaMeasure a b ⊗ₘ clampedBernoulliSeqKernel n)
    (x : Fin n → Bool) :
    condDistrib Q X P x =
      betaMeasure (a + bernoulliSeqSuccessCount x)
        (b + ((n - bernoulliSeqSuccessCount x : ℕ) : ℝ)) := by
  let _ := isProbabilityMeasureBeta ha hb
  let _ := isMarkovKernel_betaBernoulliPosteriorKernel n ha hb
  have hne := bind_betaMeasure_clampedBernoulliSeqKernel_singleton_ne_zero ha hb x
  rw [condDistrib_apply_eq_weighted_of_ne_zero hQ hX hjoint hne,
    ← betaBernoulliPosteriorKernel_apply n a b x]
  exact weighted_eq_of_map_swap_compProd_eq
    (map_swap_compProd_betaMeasure_clampedBernoulliSeqKernel n ha hb) rfl hne

/-- Single-trial conjugate parameter update for the beta–Bernoulli model: observing `true`
increments the first shape parameter by `1`, and observing `false` increments the second by `1`. -/
def betaBernoulliStepUpdate (p : ℝ × ℝ) (x : Bool) : ℝ × ℝ :=
  if x then (p.1 + 1, p.2) else (p.1, p.2 + 1)

/-- Definitional equality for `Papers.arxiv_2407_20490.betaBernoulliStepUpdate`. -/
theorem betaBernoulliStepUpdate_def (p : ℝ × ℝ) (x : Bool) :
    betaBernoulliStepUpdate p x = if x then (p.1 + 1, p.2) else (p.1, p.2 + 1) := rfl

/-- Evaluation of `Papers.arxiv_2407_20490.betaBernoulliStepUpdate` on `true`. -/
@[simp, grind =]
theorem betaBernoulliStepUpdate_true (p : ℝ × ℝ) :
    betaBernoulliStepUpdate p true = (p.1 + 1, p.2) := rfl

/-- Evaluation of `Papers.arxiv_2407_20490.betaBernoulliStepUpdate` on `false`. -/
@[simp, grind =]
theorem betaBernoulliStepUpdate_false (p : ℝ × ℝ) :
    betaBernoulliStepUpdate p false = (p.1, p.2 + 1) := rfl

/-- Sequential beta–Bernoulli conjugate parameter update obtained by folding
`betaBernoulliStepUpdate` over an observation list `xs : List Bool`. -/
def betaBernoulliSeqUpdate (p : ℝ × ℝ) (xs : List Bool) : ℝ × ℝ :=
  xs.foldl betaBernoulliStepUpdate p

/-- Definitional equality for `Papers.arxiv_2407_20490.betaBernoulliSeqUpdate`. -/
theorem betaBernoulliSeqUpdate_def (p : ℝ × ℝ) (xs : List Bool) :
    betaBernoulliSeqUpdate p xs = xs.foldl betaBernoulliStepUpdate p := rfl

/-- Folding `betaBernoulliSeqUpdate` over an empty list leaves the parameters unchanged. -/
@[simp, grind =]
theorem betaBernoulliSeqUpdate_nil (p : ℝ × ℝ) :
    betaBernoulliSeqUpdate p [] = p := rfl

/-- Cons step for `Papers.arxiv_2407_20490.betaBernoulliSeqUpdate`. -/
@[simp, grind =]
theorem betaBernoulliSeqUpdate_cons (p : ℝ × ℝ) (x : Bool) (xs : List Bool) :
    betaBernoulliSeqUpdate p (x :: xs) =
      betaBernoulliSeqUpdate (betaBernoulliStepUpdate p x) xs := rfl

/-- Batch composition law for `Papers.arxiv_2407_20490.betaBernoulliSeqUpdate` over concatenated
observation lists. -/
@[simp]
theorem betaBernoulliSeqUpdate_append (p : ℝ × ℝ) (xs ys : List Bool) :
    betaBernoulliSeqUpdate p (xs ++ ys) =
      betaBernoulliSeqUpdate (betaBernoulliSeqUpdate p xs) ys := by
  simp only [betaBernoulliSeqUpdate_def, List.foldl_append]

/-- Closed-form batch formula for `betaBernoulliSeqUpdate`: after observing `xs`, `(a, b)`
updates to `(a + xs.count true, b + (xs.length - xs.count true))`. -/
theorem betaBernoulliSeqUpdate_eq (a b : ℝ) (xs : List Bool) :
    betaBernoulliSeqUpdate (a, b) xs =
      (a + (xs.count true : ℝ), b + ((xs.length - xs.count true : ℕ) : ℝ)) := by
  induction xs generalizing a b with
  | nil => simp
  | cons x tl ih =>
    cases x
    · rw [betaBernoulliSeqUpdate_cons, betaBernoulliStepUpdate_false, ih]
      have hle : tl.count true ≤ tl.length := List.count_le_length
      have hsub : tl.length + 1 - tl.count true = tl.length - tl.count true + 1 := by omega
      ext
      · simp only [List.count_cons, Bool.false_eq_true, beq_iff_eq, ↓reduceIte, add_zero]
      · simp only [List.length_cons, List.count_cons, Bool.false_eq_true, beq_iff_eq, ↓reduceIte,
          add_zero, hsub, Nat.cast_add, Nat.cast_one]
        ring
    · rw [betaBernoulliSeqUpdate_cons, betaBernoulliStepUpdate_true, ih]
      have hsub : tl.length + 1 - (tl.count true + 1) = tl.length - tl.count true := by omega
      ext
      · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        ring
      · simp only [List.length_cons, List.count_cons, beq_self_eq_true, ↓reduceIte, hsub]

/-- Order-invariance of sequential beta–Bernoulli updating under permutations of observations. -/
theorem betaBernoulliSeqUpdate_eq_of_perm {xs ys : List Bool} (h : xs.Perm ys) (p : ℝ × ℝ) :
    betaBernoulliSeqUpdate p xs = betaBernoulliSeqUpdate p ys := by
  rcases p with ⟨a, b⟩
  rw [betaBernoulliSeqUpdate_eq, betaBernoulliSeqUpdate_eq, h.count_eq, h.length_eq]

private lemma count_true_ofFn_eq_bernoulliSeqSuccessCount {n : ℕ} (x : Fin n → Bool) :
    (List.ofFn x).count true = bernoulliSeqSuccessCount x := by
  induction n with
  | zero =>
    simp [bernoulliSeqSuccessCount_def]
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, ih (fun i : Fin m ↦ x i.succ),
      bernoulliSeqSuccessCount_def, bernoulliSeqSuccessCount_def]
    have hcard := Fin.card_filter_univ_succ (p := fun i : Fin (m + 1) ↦ x i = true)
    cases hx0 : x 0 <;> simp [hcard, hx0]

/-- Sequential single-step updating along `List.ofFn x` reproduces the batch conjugate posterior
`betaBernoulliPosteriorKernel n a b x`. -/
theorem betaMeasure_betaBernoulliSeqUpdate_ofFn {n : ℕ} (a b : ℝ) (x : Fin n → Bool) :
    betaMeasure (betaBernoulliSeqUpdate (a, b) (List.ofFn x)).1
        (betaBernoulliSeqUpdate (a, b) (List.ofFn x)).2 =
      betaBernoulliPosteriorKernel n a b x := by
  rw [betaBernoulliSeqUpdate_eq, List.length_ofFn,
    count_true_ofFn_eq_bernoulliSeqSuccessCount x, betaBernoulliPosteriorKernel_apply]

end BetaBernoulliConjugacy

/-! ### Beta distribution mode formula and UAV prior calibration -/

section BetaMode

/-- Mode `(a - 1) / (a + b - 2)` of the beta distribution `Beta(a, b)` for shape parameters
`a, b > 1`. -/
noncomputable def betaMode (a b : ℝ) : ℝ := (a - 1) / (a + b - 2)

/-- Definitional formula for `Papers.arxiv_2407_20490.betaMode`. -/
theorem betaMode_def (a b : ℝ) : betaMode a b = (a - 1) / (a + b - 2) := rfl

/-- For `a > 1` and `b > 1`, `betaMode a b` lies strictly inside `(0, 1)`. -/
theorem betaMode_mem_Ioo {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    betaMode a b ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [betaMode_def]
  have hden : 0 < a + b - 2 := by linarith
  exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩

/-- Strict global unimodality / MAP optimality of `betaMode a b`: for `a > 1`, `b > 1`, and any
`x ≠ betaMode a b`, the beta density satisfies `betaPDFReal a b x < betaPDFReal a b (betaMode a b)`.
-/
theorem betaPDFReal_lt_betaMode {a b x : ℝ} (ha : 1 < a) (hb : 1 < b) (hx : x ≠ betaMode a b) :
    betaPDFReal a b x < betaPDFReal a b (betaMode a b) := by
  set m : ℝ := betaMode a b
  have hm : m ∈ Set.Ioo (0 : ℝ) 1 := betaMode_mem_Ioo ha hb
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  by_cases hxIoo : x ∈ Set.Ioo (0 : ℝ) 1
  · have hden : 0 < a + b - 2 := by linarith
    have h1m : 1 - m = (b - 1) / (a + b - 2) := by
      simp only [m, betaMode_def]
      field_simp [hden.ne']
      ring
    have hm_pos : 0 < m := hm.1
    have h1m_pos : 0 < 1 - m := sub_pos.mpr hm.2
    have h1x_pos : 0 < 1 - x := sub_pos.mpr hxIoo.2
    have hxm_ne : x / m ≠ 1 := by
      intro h
      exact hx ((div_eq_one_iff_eq hm_pos.ne').mp h)
    have h1xm_ne : (1 - x) / (1 - m) ≠ 1 := by
      intro h
      have h1eq := (div_eq_one_iff_eq h1m_pos.ne').mp h
      exact hx (by linarith)
    have hlog1 : Real.log (x / m) < x / m - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hxIoo.1 hm_pos) hxm_ne
    have hlog2 : Real.log ((1 - x) / (1 - m)) < (1 - x) / (1 - m) - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos h1x_pos h1m_pos) h1xm_ne
    have hcomb : m * Real.log (x / m) + (1 - m) * Real.log ((1 - x) / (1 - m)) < 0 := by
      have h1 : m * Real.log (x / m) < m * (x / m - 1) :=
        mul_lt_mul_of_pos_left hlog1 hm_pos
      have h2 : (1 - m) * Real.log ((1 - x) / (1 - m)) < (1 - m) * ((1 - x) / (1 - m) - 1) :=
        mul_lt_mul_of_pos_left hlog2 h1m_pos
      have hsum : m * (x / m - 1) + (1 - m) * ((1 - x) / (1 - m) - 1) = 0 := by
        field_simp [hm_pos.ne', h1m_pos.ne']
        ring
      linarith
    have hscaled : (a - 1) * Real.log (x / m) + (b - 1) * Real.log ((1 - x) / (1 - m)) < 0 := by
      have hmul := mul_lt_mul_of_pos_left hcomb hden
      rw [mul_zero] at hmul
      have heq : (a + b - 2) * (m * Real.log (x / m) + (1 - m) * Real.log ((1 - x) / (1 - m))) =
          (a - 1) * Real.log (x / m) + (b - 1) * Real.log ((1 - x) / (1 - m)) := by
        have hma : (a + b - 2) * m = a - 1 := by
          simp only [m, betaMode_def]; field_simp [hden.ne']
        have hmb : (a + b - 2) * (1 - m) = b - 1 := by
          rw [h1m]; field_simp [hden.ne']
        calc
          (a + b - 2) * (m * Real.log (x / m) + (1 - m) * Real.log ((1 - x) / (1 - m))) =
              ((a + b - 2) * m) * Real.log (x / m) +
                ((a + b - 2) * (1 - m)) * Real.log ((1 - x) / (1 - m)) := by ring
          _ = (a - 1) * Real.log (x / m) + (b - 1) * Real.log ((1 - x) / (1 - m)) := by
              rw [hma, hmb]
      rwa [heq] at hmul
    have hlog_lt :
        (a - 1) * Real.log x + (b - 1) * Real.log (1 - x) <
          (a - 1) * Real.log m + (b - 1) * Real.log (1 - m) := by
      rw [Real.log_div hxIoo.1.ne' hm_pos.ne', Real.log_div h1x_pos.ne' h1m_pos.ne'] at hscaled
      linarith
    have hpow_lt :
        x ^ (a - 1) * (1 - x) ^ (b - 1) < m ^ (a - 1) * (1 - m) ^ (b - 1) := by
      have hexp := Real.exp_lt_exp.mpr hlog_lt
      rwa [Real.exp_add, Real.exp_add,
        show Real.exp ((a - 1) * Real.log x) = x ^ (a - 1) by
          rw [Real.rpow_def_of_pos hxIoo.1, mul_comm],
        show Real.exp ((b - 1) * Real.log (1 - x)) = (1 - x) ^ (b - 1) by
          rw [Real.rpow_def_of_pos h1x_pos, mul_comm],
        show Real.exp ((a - 1) * Real.log m) = m ^ (a - 1) by
          rw [Real.rpow_def_of_pos hm_pos, mul_comm],
        show Real.exp ((b - 1) * Real.log (1 - m)) = (1 - m) ^ (b - 1) by
          rw [Real.rpow_def_of_pos h1m_pos, mul_comm]] at hexp
    rw [betaPDFReal, ite_eq_left ⟨hxIoo.1, hxIoo.2⟩, betaPDFReal, ite_eq_left ⟨hm.1, hm.2⟩,
      mul_assoc, mul_assoc]
    exact mul_lt_mul_of_pos_left hpow_lt (one_div_pos.mpr (beta_pos ha0 hb0))
  · have hnot : ¬(0 < x ∧ x < 1) := by simpa only [Set.mem_Ioo] using hxIoo
    have hzero : betaPDFReal a b x = 0 := by
      rw [betaPDFReal, ite_eq_right hnot]
    rw [hzero]
    exact betaPDFReal_pos hm.1 hm.2 ha0 hb0

/-- `betaMode a b` is a global maximizer of `betaPDFReal a b` on `ℝ` for `a, b > 1`. -/
theorem isMaxOn_betaPDFReal_betaMode {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IsMaxOn (betaPDFReal a b) Set.univ (betaMode a b) := by
  rw [isMaxOn_univ_iff]
  intro x
  by_cases hx : x = betaMode a b
  · rw [hx]
  · exact (betaPDFReal_lt_betaMode ha hb hx).le

/-- Prior calibration identity for `Beta(2, b)`: for target mode `m ∈ (0, 1)`, a parameter `b`
satisfies `1 < b` and `betaMode 2 b = m` if and only if `b = m⁻¹`. -/
theorem one_lt_and_betaMode_two_eq_iff {b m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    (1 < b ∧ betaMode 2 b = m) ↔ b = m⁻¹ := by
  have hm0 : 0 < m := hm.1
  have hm1 : m < 1 := hm.2
  rw [betaMode_def]
  have hden : (2 : ℝ) + b - 2 = b := by ring
  have hnum : (2 : ℝ) - 1 = 1 := by norm_num
  rw [hden, hnum, one_div]
  constructor
  · rintro ⟨_, h⟩
    rw [← h, inv_inv]
  · intro h
    refine ⟨?_, by rw [h, inv_inv]⟩
    rw [h]
    exact (one_lt_inv₀ hm0).mpr hm1

/-- Prior calibration identity for `Beta(2, b)` with `b > 1`: `betaMode 2 b = m` holds if and
only if `b = m⁻¹`. -/
theorem betaMode_two_eq_iff {b m : ℝ} (hb : 1 < b) (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    betaMode 2 b = m ↔ b = m⁻¹ := by
  rw [← one_lt_and_betaMode_two_eq_iff hm, and_iff_right hb]

/-- Right-skew comparison: when `1 < a < b`, the beta mode lies strictly below the beta mean
`a / (a + b)`. -/
theorem betaMode_lt_mean_of_lt {a b : ℝ} (ha : 1 < a) (hab : a < b) :
    betaMode a b < a / (a + b) := by
  rw [betaMode_def]
  have h1 : 0 < a + b - 2 := by linarith
  have h2 : 0 < a + b := by linarith
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

/-- Right-skew comparison in terms of the beta expectation: when `1 < a < b`, `betaMode a b` is
strictly smaller than `∫ q, q ∂betaMeasure a b`. -/
theorem betaMode_lt_integral_id_betaMeasure_of_lt {a b : ℝ} (ha : 1 < a) (hab : a < b) :
    betaMode a b < ∫ q, q ∂betaMeasure a b := by
  rw [TauCeti.Probability.integral_id_betaMeasure (by linarith) (by linarith)]
  exact betaMode_lt_mean_of_lt ha hab

/-- Exact prior modes for the UAV case studies in Sections 4.3–4.4 (`Beta(2, 66)`, `Beta(2, 20)`,
`Beta(2, 14)`, `Beta(2, 5)`). -/
theorem betaMode_uav_priors :
    betaMode 2 66 = 1 / 66 ∧ betaMode 2 20 = 1 / 20 ∧
      betaMode 2 14 = 1 / 14 ∧ betaMode 2 5 = 1 / 5 := by
  simp only [betaMode_def]
  norm_num

end BetaMode

end Papers.arxiv_2407_20490
