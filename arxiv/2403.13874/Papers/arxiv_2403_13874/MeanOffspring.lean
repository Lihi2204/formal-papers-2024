module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinaldo B. Schinazi, "Can a rudderless
   species survive?", arXiv:2403.13874, https://arxiv.org/abs/2403.13874. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.Extinction
public import Papers.arxiv_2403_13874.GenealogyCoupling

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Mean Offspring Series, Radial Limit Lemma, and Critical Survival Threshold

This module formalizes the analytic core of Section 2 of Rinaldo B. Schinazi, *Can a rudderless
species survive?* (`arXiv:2403.13874v1`):

1. **Mean offspring power series (Equation (1))**: for $\alpha \in [0, 1)$,
   $\mu(\alpha) = \sum_{n \ge 1} \alpha^n p_n(O, O)$.
2. **Radial limit lemma (Lemma 2; Port 1994, Proposition A 1.9)**: for any sequence $(b_n)$ of
   non-negative real numbers, $\lim_{s \to 1^-} \sum_{n \ge 1} b_n s^n = \sum_{n \ge 1} b_n$ in
   $\mathbb{R}_{\ge 0\infty}$ (and in $\mathbb{R}$ when the right-hand side is finite).
3. **Recurrence criterion (Equation (2))**: $\beta = 1 \iff \sum_{n \ge 1} p_n(O, O) = +\infty$.
4. **Transient geometric offspring law at $\alpha = 1$**: when $\beta < 1$,
   $P(Z_1 = j \mid Z_0 = 1) = (1 - \beta)\beta^j$ and $\mu(1) = \frac{\beta}{1 - \beta}$, which
   exceeds $1$ if and only if $\beta > 1/2$.
5. **Existence and uniqueness of the critical parameter $\alpha_c \in (0, 1)$** whenever
   $\beta > 1/2$, separating the subcritical/critical regime $\alpha \in (0, \alpha_c]$ from the
   supercritical regime $\alpha > \alpha_c$.

## Main declarations

- `Papers.«arxiv-2403.13874».port_radial_limit_ennreal`,
  `Papers.«arxiv-2403.13874».port_radial_limit_of_summable`: Lemma 2 of the paper.
- `Papers.«arxiv-2403.13874».offspringMean_eq_tsum_of_lt_one`: Equation (1) for $\mu(\alpha)$.
- `Papers.«arxiv-2403.13874».returnProb_eq_one_iff_tsum_eq_top`: recurrence criterion (2).
- `Papers.«arxiv-2403.13874».offspringMeasure_one_apply_singleton`,
  `Papers.«arxiv-2403.13874».offspringMean_one_of_lt_one`: geometric offspring distribution and
  mean $\mu(1) = \beta / (1 - \beta)$ in the transient case $\beta < 1$.
- `Papers.«arxiv-2403.13874».isSubcriticalOffspring_of_returnProb_le_half`,
  `Papers.«arxiv-2403.13874».exists_critical_alpha_of_half_lt_returnProb`: subcriticality for
  $\beta \le 1/2$ and existence of the critical threshold $\alpha_c \in (0, 1)$ for
  $\beta > 1/2$.

## Source correspondence

- `main.tex` (`arXiv:2403.13874v1`), Section 2
  (`Proof of Theorem 1`, lines 71–104): Equation (1), Equation (2), Lemma 2, and the
  recurrent ($\beta = 1$) and transient ($\beta < 1$) analyses of $\mu(\alpha)$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2403_13874

section RadialPowerSeriesLimit

/-- Extended-real version of Lemma 2 (Port 1994, Proposition A 1.9): for any sequence
`c : ℕ → ℝ≥0∞`, `s ↦ ∑' n : ℕ, c n * (ENNReal.ofReal s) ^ (n + 1)` tends to `∑' n : ℕ, c n` as
`s → 1⁻`, allowing both sides to be `∞`. -/
theorem tendsto_tsum_ennreal_pow_succ_nhdsLT_one (c : ℕ → ℝ≥0∞) :
    Tendsto (fun s : ℝ => ∑' n : ℕ, c n * (ENNReal.ofReal s) ^ (n + 1))
      (𝓝[<] 1) (𝓝 (∑' n : ℕ, c n)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rw [tsum_eq_iSup_sum] at ha
    obtain ⟨K, hK⟩ := lt_iSup_iff.mp ha
    by_cases htop : ∃ k ∈ K, c k = ⊤
    · obtain ⟨k, hkK, hck⟩ := htop
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with s hs
      have hs_pos : (ENNReal.ofReal s) ^ (k + 1) ≠ 0 :=
        pow_ne_zero _ (ENNReal.ofReal_pos.mpr hs.1).ne'
      have hterm_top : c k * (ENNReal.ofReal s) ^ (k + 1) = ⊤ := by
        rw [hck, ENNReal.top_mul hs_pos]
      have hsum_top : ∑ n ∈ K, c n * (ENNReal.ofReal s) ^ (n + 1) = ⊤ :=
        eq_top_iff.mpr (hterm_top ▸
          Finset.single_le_sum (f := fun n => c n * (ENNReal.ofReal s) ^ (n + 1))
            (fun _ _ => zero_le) hkK)
      have ha_lt_top : a < ⊤ := lt_of_lt_of_le ha le_top
      calc a < ⊤ := ha_lt_top
        _ = ∑ n ∈ K, c n * (ENNReal.ofReal s) ^ (n + 1) := hsum_top.symm
        _ ≤ ∑' n : ℕ, c n * (ENNReal.ofReal s) ^ (n + 1) := sum_le_tsum K
    · push Not at htop
      have hcont : Continuous fun s : ℝ =>
          ENNReal.ofReal (∑ n ∈ K, (c n).toReal * s ^ (n + 1)) := by
        refine ENNReal.continuous_ofReal.comp ?_
        clear hK htop
        induction K using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert k K hk ih =>
          simp_rw [Finset.sum_insert hk]
          exact (continuous_const.mul (continuous_id.pow (k + 1))).add ih
      have hlim : Tendsto
          (fun s : ℝ => ENNReal.ofReal (∑ n ∈ K, (c n).toReal * s ^ (n + 1)))
          (𝓝[<] 1) (𝓝 (∑ n ∈ K, c n)) := by
        have h1 : ENNReal.ofReal (∑ n ∈ K, (c n).toReal * (1 : ℝ) ^ (n + 1)) = ∑ n ∈ K, c n := by
          simp_rw [one_pow, mul_one]
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
          refine Finset.sum_congr rfl fun n hn => ?_
          exact ENNReal.ofReal_toReal (htop n hn)
        rw [← h1]
        exact (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
      filter_upwards [(tendsto_order.1 hlim).1 a hK,
        Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with s hs hs_mem
      have heq_s : ENNReal.ofReal (∑ n ∈ K, (c n).toReal * s ^ (n + 1)) =
          ∑ n ∈ K, c n * (ENNReal.ofReal s) ^ (n + 1) := by
        rw [ENNReal.ofReal_sum_of_nonneg
          (fun n _ => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hs_mem.1.le _))]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (htop n hn),
          ENNReal.ofReal_pow hs_mem.1.le]
      rw [heq_s] at hs
      exact lt_of_lt_of_le hs (sum_le_tsum K)
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with s hs
    have hle : ∑' n : ℕ, c n * (ENNReal.ofReal s) ^ (n + 1) ≤ ∑' n : ℕ, c n := by
      refine tsum_le_tsum fun n => ?_
      exact mul_le_of_le_one_right zero_le
        (pow_le_one₀ zero_le (ENNReal.ofReal_le_one.mpr hs.2.le))
    exact lt_of_le_of_lt hle hb

/-- **Lemma 2** (Port 1994, Proposition A 1.9): for any sequence `(b n)` of non-negative real
numbers, `lim_{s → 1⁻} ∑_{n ≥ 1} b_n s^n = ∑_{n ≥ 1} b_n` in `ℝ≥0∞` (allowing both sides to be
`∞`). -/
theorem port_radial_limit_ennreal {b : ℕ → ℝ} (hb : ∀ n : ℕ, 0 ≤ b (n + 1)) :
    Tendsto (fun s : ℝ => ∑' n : ℕ, ENNReal.ofReal (b (n + 1) * s ^ (n + 1)))
      (𝓝[<] 1) (𝓝 (∑' n : ℕ, ENNReal.ofReal (b (n + 1)))) := by
  have h := tendsto_tsum_ennreal_pow_succ_nhdsLT_one (fun n => ENNReal.ofReal (b (n + 1)))
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with s hs
  refine tsum_congr fun n => ?_
  rw [ENNReal.ofReal_mul (hb n), ENNReal.ofReal_pow hs.1.le]

private lemma toReal_tsum_ofReal_eq {g : ℕ → ℝ} (hg : ∀ n : ℕ, 0 ≤ g n) (hs : Summable g) :
    (∑' n : ℕ, ENNReal.ofReal (g n)).toReal = ∑' n : ℕ, g n := by
  rw [← ENNReal.ofReal_tsum_of_nonneg hg hs, ENNReal.toReal_ofReal (tsum_nonneg hg)]

private lemma tsum_nat_eq_zero_add (f : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, f n = f 0 + ∑' n : ℕ, f (n + 1) := by
  rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum, ENNReal.add_iSup]
  refine le_antisymm (iSup_le fun s => ?_) (iSup_le fun s => ?_)
  · refine le_iSup_of_le (s.preimage Nat.succ Nat.succ_injective.injOn) ?_
    have hsub : s ⊆ insert 0 ((s.preimage Nat.succ Nat.succ_injective.injOn).image Nat.succ) := by
      intro x hx
      cases x with
      | zero => simp
      | succ k => simp [hx]
    calc ∑ n ∈ s, f n
        ≤ ∑ n ∈ insert 0 ((s.preimage Nat.succ Nat.succ_injective.injOn).image Nat.succ), f n :=
          Finset.sum_le_sum_of_subset hsub
      _ = f 0 + ∑ n ∈ s.preimage Nat.succ Nat.succ_injective.injOn, f (n + 1) := by
          rw [Finset.sum_insert (by simp),
            Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
  · refine le_iSup_of_le (insert 0 (s.image Nat.succ)) ?_
    rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]

/-- Real-valued specialization of Lemma 2 when `∑' n : ℕ, b (n + 1)` converges in `ℝ`. -/
theorem port_radial_limit_of_summable {b : ℕ → ℝ} (hb : ∀ n : ℕ, 0 ≤ b (n + 1))
    (hsum : Summable fun n : ℕ => b (n + 1)) :
    Tendsto (fun s : ℝ => ∑' n : ℕ, b (n + 1) * s ^ (n + 1))
      (𝓝[<] 1) (𝓝 (∑' n : ℕ, b (n + 1))) := by
  have henn := port_radial_limit_ennreal hb
  have hfin : (∑' n : ℕ, ENNReal.ofReal (b (n + 1))) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hb hsum]
    exact ENNReal.ofReal_ne_top
  have ht := (ENNReal.continuousAt_toReal hfin).tendsto.comp henn
  rw [toReal_tsum_ofReal_eq hb hsum] at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with s hs
  have hsum_s : Summable fun n : ℕ => b (n + 1) * s ^ (n + 1) := by
    refine hsum.of_nonneg_of_le (fun n => mul_nonneg (hb n) (pow_nonneg hs.1.le _)) fun n => ?_
    exact mul_le_of_le_one_right (hb n) (pow_le_one₀ hs.1.le hs.2.le)
  dsimp only [Function.comp_apply]
  exact toReal_tsum_ofReal_eq (fun n => mul_nonneg (hb n) (pow_nonneg hs.1.le _)) hsum_s

end RadialPowerSeriesLimit

section OffspringMeanAndRecurrence

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

local instance instMeasurableSingletonClassOptionMO :
    MeasurableSingletonClass (Option S) where
  measurableSet_singleton
    | none => Option.measurableSet_none
    | some x => by
      have h := Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton x)
      simpa using h

omit [MeasurableSingletonClass S] in
private lemma summable_pow_mul_step_return_toReal (κ : Kernel S S) [IsMarkovKernel κ] (O : S)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Summable fun n : ℕ => α ^ (n + 1) * ((κ ^ (n + 1)) O {O}).toReal := by
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg hα0 _) ENNReal.toReal_nonneg)
    (fun n => mul_le_of_le_one_right (pow_nonneg hα0 _)
      (ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using prob_le_one (μ := (κ ^ (n + 1)) O) (s := {O})))) ?_
  simpa [pow_succ'] using (summable_geometric_of_lt_one hα0 hα1).mul_left α

private lemma lintegral_encard_return_lt_top_of_lt_one (κ : Kernel S S) [IsMarkovKernel κ] (O : S)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∫⁻ path, ({n : ℕ | path (n + 1) = some O}.encard : ℝ≥0∞)
      ∂markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α) < ⊤ := by
  rw [lintegral_encard_return_eq_tsum κ O hα0 hα1.le]
  have hgeo : (fun n : ℕ => ENNReal.ofReal (α ^ (n + 1)) * (κ ^ (n + 1)) O {O}) ≤
      fun n : ℕ => (ENNReal.ofReal α) ^ (n + 1) := fun n => by
    dsimp only
    rw [ENNReal.ofReal_pow hα0]
    exact mul_le_of_le_one_right zero_le
      (by simpa using prob_le_one (μ := (κ ^ (n + 1)) O) (s := {O}))
  refine lt_of_le_of_lt (tsum_le_tsum hgeo) ?_
  simp_rw [pow_succ']
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hα1)))

/-- **Equation (1)**: for `α ∈ [0, 1)`, the genealogical BGW offspring measure has finite mean
given by `μ(α) = ∑_{n ≥ 1} α^n p_n(O, O)`. -/
theorem hasFiniteOffspringMean_offspringMeasure_of_lt_one (κ : Kernel S S) [IsMarkovKernel κ]
    (O : S) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ProbabilityTheory.HasFiniteOffspringMean (offspringMeasure κ O α) := by
  refine ⟨inferInstance, ?_⟩
  rw [offspringMeasure_def, integrable_map_measure
    (measurable_from_top.aestronglyMeasurable) (measurable_pathReturnCount O).aemeasurable]
  refine ⟨(measurable_from_top.comp (measurable_pathReturnCount O)).aestronglyMeasurable, ?_⟩
  have hle : ∀ path : ℕ → Option S,
      ‖((pathReturnCount O path : ℕ) : ℝ)‖ₑ ≤
        ({n : ℕ | path (n + 1) = some O}.encard : ℝ≥0∞) := fun path => by
    rw [Real.eNorm_natCast, pathReturnCount_def, Set.ncard_def]
    cases ({n : ℕ | path (n + 1) = some O}.encard) with
    | top => simp
    | coe n => simp
  exact lt_of_le_of_lt (lintegral_mono hle)
    (lintegral_encard_return_lt_top_of_lt_one κ O hα0 hα1)

/-- **Equation (1)**: for `α ∈ [0, 1)`, `offspringMean (offspringMeasure κ O α)` equals
`∑' n : ℕ, α ^ (n + 1) * ((κ ^ (n + 1)) O {O}).toReal`. -/
theorem offspringMean_eq_tsum_of_lt_one (κ : Kernel S S) [IsMarkovKernel κ] (O : S)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ProbabilityTheory.offspringMean (offspringMeasure κ O α) =
      ∑' n : ℕ, α ^ (n + 1) * ((κ ^ (n + 1)) O {O}).toReal := by
  have hfin := hasFiniteOffspringMean_offspringMeasure_of_lt_one κ O hα0 hα1
  rw [ProbabilityTheory.offspringMean_def, offspringMeasure_def,
    integral_map (measurable_pathReturnCount O).aemeasurable
      measurable_from_top.aestronglyMeasurable]
  have hnonneg : 0 ≤ᵐ[markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α)]
      fun path : ℕ → Option S => (pathReturnCount O path : ℝ) :=
    Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg
    (measurable_from_top.comp (measurable_pathReturnCount O)).aestronglyMeasurable]
  have hae_fin : ∀ᵐ path ∂markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α),
      ({n : ℕ | path (n + 1) = some O}.encard : ℝ≥0∞) ≠ ⊤ := by
    have hlt := lintegral_encard_return_lt_top_of_lt_one κ O hα0 hα1
    have hm_enc : Measurable fun path : ℕ → Option S =>
        ({n : ℕ | path (n + 1) = some O}.encard : ℝ≥0∞) := by
      have hmeas : ∀ n, MeasurableSet {path : ℕ → Option S | path (n + 1) = some O} := fun n =>
        (measurableSet_singleton (some O)).preimage (measurable_pi_apply (n + 1))
      have heq : (fun path : ℕ → Option S => ({n : ℕ | path (n + 1) = some O}.encard : ℝ≥0∞)) =
          fun path => ∑' n : ℕ, {p : ℕ → Option S | p (n + 1) = some O}.indicator 1 path := by
        ext path
        have hm : MeasurableSet {n : ℕ | path (n + 1) = some O} :=
          (Set.to_countable _).measurableSet
        rw [← Measure.count_apply hm, ← lintegral_indicator_one hm, lintegral_count]
        rfl
      rw [heq]
      exact Measurable.tsum fun n => measurable_const.indicator (hmeas n)
    filter_upwards [ae_lt_top hm_enc hlt.ne] with path hpath
    exact hpath.ne
  have hlint_eq :
      ∫⁻ path, ENNReal.ofReal (pathReturnCount O path : ℝ)
        ∂markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α) =
      ∫⁻ path, ({n : ℕ | path (n + 1) = some O}.encard : ℝ≥0∞)
        ∂markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_fin] with path hpath
    rw [ENNReal.ofReal_natCast, pathReturnCount_def, Set.ncard_def]
    cases h : ({n : ℕ | path (n + 1) = some O}.encard) with
    | top => simp [h] at hpath
    | coe m => simp
  rw [hlint_eq, lintegral_encard_return_eq_tsum κ O hα0 hα1.le]
  have hterm : ∀ n : ℕ,
      ENNReal.ofReal (α ^ (n + 1)) * (κ ^ (n + 1)) O {O} =
        ENNReal.ofReal (α ^ (n + 1) * ((κ ^ (n + 1)) O {O}).toReal) := fun n => by
    rw [ENNReal.ofReal_mul (pow_nonneg hα0 _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [hterm]
  exact toReal_tsum_ofReal_eq
    (fun n => mul_nonneg (pow_nonneg hα0 _) ENNReal.toReal_nonneg)
    (summable_pow_mul_step_return_toReal κ O hα0 hα1)

/-- At `α = 0`, the mean offspring is `0`. -/
@[simp]
theorem offspringMean_zero (κ : Kernel S S) [IsMarkovKernel κ] (O : S) :
    ProbabilityTheory.offspringMean (offspringMeasure κ O 0) = 0 := by
  rw [offspringMean_eq_tsum_of_lt_one κ O le_rfl zero_lt_one]
  simp

/-- **Equation (2)** (Schinazi 2010, Chapter 5, Theorem 1.1): `returnProb κ O = 1` if and only if
`∑' n : ℕ, (κ ^ (n + 1)) O {O} = ⊤`. -/
theorem returnProb_eq_one_iff_tsum_eq_top (κ : Kernel S S) [IsMarkovKernel κ] (O : S) :
    returnProb κ O = 1 ↔ ∑' n : ℕ, (κ ^ (n + 1)) O {O} = ⊤ := by
  rw [returnProb_eq_one_iff, Kernel.isRecurrent_iff_tsum_eq_top,
    tsum_nat_eq_zero_add (fun n : ℕ => (κ ^ n) O {O})]
  have h0 : ((κ ^ 0) O) {O} = 1 := by simp [pow_zero, Kernel.one_def, Kernel.id_apply]
  rw [h0, ENNReal.add_eq_top, or_iff_right ENNReal.one_ne_top]

/-- In the recurrent case (`returnProb κ O = 1`), `μ(α) → +∞` as `α → 1⁻`. -/
theorem tendsto_offspringMean_atTop_of_returnProb_eq_one (κ : Kernel S S) [IsMarkovKernel κ]
    (O : S) (hrec : returnProb κ O = 1) :
    Tendsto (fun α : ℝ => ProbabilityTheory.offspringMean (offspringMeasure κ O α))
      (𝓝[<] 1) atTop := by
  have htop : (∑' n : ℕ, (κ ^ (n + 1)) O {O}) = ⊤ :=
    (returnProb_eq_one_iff_tsum_eq_top κ O).mp hrec
  have hlim : Tendsto
      (fun α : ℝ => ∑' n : ℕ, ENNReal.ofReal (((κ ^ (n + 1)) O {O}).toReal * α ^ (n + 1)))
      (𝓝[<] 1) (𝓝 ⊤) := by
    have h0 := port_radial_limit_ennreal
      (b := fun n : ℕ => ((κ ^ n) O {O}).toReal) (fun _ => ENNReal.toReal_nonneg)
    have heq_top : (∑' n : ℕ, ENNReal.ofReal ((κ ^ (n + 1)) O {O}).toReal) = ⊤ := by
      simp_rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact htop
    rwa [heq_top] at h0
  have ht_real : Tendsto
      (fun α : ℝ =>
        (∑' n : ℕ, ENNReal.ofReal (((κ ^ (n + 1)) O {O}).toReal * α ^ (n + 1))).toReal)
      (𝓝[<] 1) atTop := by
    refine tendsto_atTop.2 fun B => ?_
    have hlt : ENNReal.ofReal B < ⊤ := ENNReal.ofReal_lt_top
    filter_upwards [(tendsto_order.1 hlim).1 (ENNReal.ofReal B) hlt,
      Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with α hα hα_mem
    have hfin : (∑' n : ℕ, ENNReal.ofReal (((κ ^ (n + 1)) O {O}).toReal * α ^ (n + 1))) ≠ ⊤ := by
      have hterm : ∀ n : ℕ,
          ENNReal.ofReal (((κ ^ (n + 1)) O {O}).toReal * α ^ (n + 1)) =
            ENNReal.ofReal (α ^ (n + 1) * ((κ ^ (n + 1)) O {O}).toReal) := fun n => by
        rw [mul_comm]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n => mul_nonneg (pow_nonneg hα_mem.1.le _) ENNReal.toReal_nonneg)
        (summable_pow_mul_step_return_toReal κ O hα_mem.1.le hα_mem.2)]
      exact ENNReal.ofReal_ne_top
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hα.le
  refine ht_real.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with α hα
  rw [offspringMean_eq_tsum_of_lt_one κ O hα.1.le hα.2]
  have hterm : ∀ n : ℕ,
      ENNReal.ofReal (((κ ^ (n + 1)) O {O}).toReal * α ^ (n + 1)) =
        ENNReal.ofReal (α ^ (n + 1) * ((κ ^ (n + 1)) O {O}).toReal) := fun n => by
    rw [mul_comm]
  simp_rw [hterm]
  exact toReal_tsum_ofReal_eq
    (fun n => mul_nonneg (pow_nonneg hα.1.le _) ENNReal.toReal_nonneg)
    (summable_pow_mul_step_return_toReal κ O hα.1.le hα.2)

end OffspringMeanAndRecurrence

section TransientGeometricOffspring

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

local instance instMeasurableSingletonClassOptionMO2 :
    MeasurableSingletonClass (Option S) where
  measurableSet_singleton
    | none => Option.measurableSet_none
    | some x => by
      have h := Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton x)
      simpa using h

private lemma summable_coe_mul_pow_of_nonneg_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun j : ℕ => (j : ℝ) * r ^ j := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · exact summable_of_ne_finset_zero (s := ∅) fun j _ => by cases j <;> simp
  · refine summable_of_ratio_norm_eventually_le (r := (1 + r) / 2) (by linarith) ?_
    have hlim : Tendsto (fun j : ℕ => ((j + 1 : ℝ) / (j : ℝ)) * r) atTop (𝓝 r) := by
      have h1 : Tendsto (fun j : ℕ => (1 : ℝ) + (j : ℝ)⁻¹) atTop (𝓝 ((1 : ℝ) + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [add_zero] at h1
      have h2 : Tendsto (fun j : ℕ => ((1 : ℝ) + (j : ℝ)⁻¹) * r) atTop (𝓝 r) := by
        simpa using h1.mul_const r
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
      have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
      field_simp
    filter_upwards [hlim.eventually (gt_mem_nhds (by linarith : r < (1 + r) / 2)),
      eventually_gt_atTop (0 : ℕ)] with j hj_lt hj0
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _)),
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _)),
      Nat.cast_add, Nat.cast_one, pow_succ']
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj0
    have hrj_pos : 0 < r ^ j := pow_pos hr_pos j
    calc (j + 1 : ℝ) * (r * r ^ j)
        = (((j + 1 : ℝ) / (j : ℝ)) * r) * ((j : ℝ) * r ^ j) := by field_simp
      _ ≤ ((1 + r) / 2) * ((j : ℝ) * r ^ j) :=
        mul_le_mul_of_nonneg_right hj_lt.le (by positivity)

private lemma tsum_coe_mul_pow_of_nonneg_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' j : ℕ, (j : ℝ) * r ^ j) = r / (1 - r) ^ 2 := by
  have hs := summable_coe_mul_pow_of_nonneg_of_lt_one hr0 hr1
  have hgeom := summable_geometric_of_lt_one hr0 hr1
  have hsplit := hs.tsum_eq_zero_add
  simp only [Nat.cast_zero, pow_zero, zero_mul, zero_add] at hsplit
  have hterm : (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * r ^ (j + 1)) =
      fun j : ℕ => r * ((j : ℝ) * r ^ j) + r * r ^ j := by
    ext j
    push_cast
    rw [pow_succ']
    ring
  rw [hterm, Summable.tsum_add (hs.mul_left r) (hgeom.mul_left r), tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_lt_one hr0 hr1] at hsplit
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  have hlin : (1 - r) * (∑' j : ℕ, (j : ℝ) * r ^ j) = r * (1 - r)⁻¹ := by linarith
  calc (∑' j : ℕ, (j : ℝ) * r ^ j)
      = ((1 - r) * (∑' j : ℕ, (j : ℝ) * r ^ j)) / (1 - r) := by field_simp
    _ = (r * (1 - r)⁻¹) / (1 - r) := by rw [hlin]
    _ = r / (1 - r) ^ 2 := by field_simp

private lemma killedKernel_one_return_prob_eq (κ : Kernel S S) [IsMarkovKernel κ] (O : S) :
    markovChainLaw (Measure.dirac (some O)) (killedKernel κ O 1)
      {path : ℕ → Option S | hittingAfter (fun n (w : ℕ → Option S) => w n) {some O} 1 path ≠ ⊤} =
    ENNReal.ofReal (returnProb κ O) := by
  have hgreen1 := Kernel.tsum_pow_apply_singleton_self (killedKernel κ O 1) (some O)
  have hgreen0 := Kernel.tsum_pow_apply_singleton_self κ O
  have hpow : ∀ n : ℕ, ((killedKernel κ O 1) ^ n) (some O) {some O} = (κ ^ n) O {O} := fun n => by
    rw [killedKernel_pow_some_some κ O zero_le_one le_rfl n O O, one_pow, ENNReal.ofReal_one,
      one_mul]
  simp_rw [hpow] at hgreen1
  rw [hgreen0, ← ofReal_returnProb] at hgreen1
  have hinv : 1 - ENNReal.ofReal (returnProb κ O) =
      1 - markovChainLaw (Measure.dirac (some O)) (killedKernel κ O 1)
        {path : ℕ → Option S |
          hittingAfter (fun n (w : ℕ → Option S) => w n) {some O} 1 path ≠ ⊤} :=
    _root_.inv_inj.1 hgreen1
  have h1 : 1 - (1 - ENNReal.ofReal (returnProb κ O)) =
      1 - (1 - markovChainLaw (Measure.dirac (some O)) (killedKernel κ O 1)
        {path : ℕ → Option S |
          hittingAfter (fun n (w : ℕ → Option S) => w n) {some O} 1 path ≠ ⊤}) :=
    congrArg (1 - ·) hinv
  have hle_ret : markovChainLaw (Measure.dirac (some O)) (killedKernel κ O 1)
      {path : ℕ → Option S |
        hittingAfter (fun n (w : ℕ → Option S) => w n) {some O} 1 path ≠ ⊤} ≤ 1 := by
    simpa using prob_le_one
  rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top
    (ENNReal.ofReal_le_one.mpr (returnProb_mem_Icc κ O).2),
    ENNReal.sub_sub_cancel ENNReal.one_ne_top hle_ret] at h1
  exact h1.symm

/-- In the transient case (`returnProb κ O < 1`), at `α = 1` the offspring distribution is
geometric: `P(Z₁ = j | Z₀ = 1) = (1 - β) β^j` for all `j : ℕ`. -/
theorem offspringMeasure_one_apply_singleton (κ : Kernel S S) [IsMarkovKernel κ] (O : S)
    (htrans : returnProb κ O < 1) (j : ℕ) :
    offspringMeasure κ O 1 {j} =
      ENNReal.ofReal ((1 - returnProb κ O) * (returnProb κ O) ^ j) := by
  have hβ0 : 0 ≤ returnProb κ O := (returnProb_mem_Icc κ O).1
  have hret := killedKernel_one_return_prob_eq κ O
  have hret_lt : markovChainLaw (Measure.dirac (some O)) (killedKernel κ O 1)
      {path : ℕ → Option S |
        hittingAfter (fun n (w : ℕ → Option S) => w n) {some O} 1 path ≠ ⊤} < 1 := by
    rw [hret]
    exact ENNReal.ofReal_lt_one.mpr htrans
  have hae_fin : ∀ᵐ path ∂markovChainLaw (Measure.dirac (some O)) (killedKernel κ O 1),
      {n : ℕ | path n = some O}.Finite := by
    rw [ae_iff]
    exact Measure.markovChainLaw_setOf_infinite_setOf_eq_eq_zero _ _ hret_lt
  have hae_zero : ∀ᵐ path ∂markovChainLaw (Measure.dirac (some O)) (killedKernel κ O 1),
      path 0 = some O :=
    markovChainLaw_dirac_ae_apply_zero (killedKernel κ O 1) (some O)
  let A : ℕ → Set (ℕ → Option S) := fun k =>
    {path | successiveVisit (fun n (w : ℕ → Option S) => w n) (some O) k path ≠ ⊤}
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k =>
    measurableSet_setOf_successiveVisit_ne_top (fun n => measurable_pi_apply n)
      (measurableSet_singleton (some O)) k
  have hA_sub : A (j + 1) ⊆ A j := fun path hpath =>
    ne_top_of_le_ne_top hpath (successiveVisit_monotone _ (some O) path (Nat.le_succ j))
  have hae_eq : (pathReturnCount O) ⁻¹' ({j} : Set ℕ) =ᵐ[markovChainLaw (Measure.dirac (some O))
      (killedKernel κ O 1)] A j \ A (j + 1) := by
    filter_upwards [hae_fin, hae_zero] with path hfin h0
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, A, Set.mem_ofPred_eq,
      ne_eq, not_not, pathReturnCount_def]
    have hsucc_j : successiveVisit (fun n (w : ℕ → Option S) => w n) (some O) j path ≠ ⊤ ↔
        j < {n | path n = some O}.ncard :=
      successiveVisit_ne_top_iff_lt_ncard hfin
    have hsucc : successiveVisit (fun n (w : ℕ → Option S) => w n) (some O) (j + 1) path ≠ ⊤ ↔
        j + 1 < {n | path n = some O}.ncard :=
      successiveVisit_ne_top_iff_lt_ncard hfin
    rw [← Nat.add_right_cancel_iff (n := 1), ← ncard_setOf_eq_eq_ncard_setOf_succ_add_one hfin h0]
    constructor
    · intro hcard
      refine ⟨hsucc_j.mpr (by omega), ?_⟩
      by_contra hne
      have := hsucc.mp hne
      omega
    · rintro ⟨hlt, hnot⟩
      have hgt : j < {n | path n = some O}.ncard := hsucc_j.mp hlt
      have hle : {n | path n = some O}.ncard ≤ j + 1 :=
        Nat.not_lt.mp (mt hsucc.mpr (not_not.mpr hnot))
      omega
  rw [offspringMeasure_def,
    Measure.map_apply (measurable_pathReturnCount O) (measurableSet_singleton j),
    measure_congr hae_eq, measure_sdiff hA_sub (hA_meas (j + 1)).nullMeasurableSet
      (measure_ne_top _ _)]
  simp only [A, Kernel.markovChainLaw_dirac_setOf_successiveVisit_ne_top, hret]
  rw [← ENNReal.ofReal_pow hβ0, ← ENNReal.ofReal_pow hβ0,
    ← ENNReal.ofReal_sub _ (pow_nonneg hβ0 _), pow_succ, mul_comm (returnProb κ O ^ j),
    ← one_sub_mul]

/-- Real-valued geometric offspring probabilities at `α = 1` when `returnProb κ O < 1`. -/
theorem offspringMeasure_one_real_singleton (κ : Kernel S S) [IsMarkovKernel κ] (O : S)
    (htrans : returnProb κ O < 1) (j : ℕ) :
    (offspringMeasure κ O 1).real {j} =
      (1 - returnProb κ O) * (returnProb κ O) ^ j := by
  have hβ0 : 0 ≤ returnProb κ O := (returnProb_mem_Icc κ O).1
  rw [Measure.real, offspringMeasure_one_apply_singleton κ O htrans j,
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr htrans.le) (pow_nonneg hβ0 j))]

/-- In the transient case (`returnProb κ O < 1`), `offspringMeasure κ O 1` has finite mean equal to
`β / (1 - β)` (Equation at line 98 of the paper). -/
theorem hasFiniteOffspringMean_offspringMeasure_one_of_lt_one (κ : Kernel S S) [IsMarkovKernel κ]
    (O : S) (htrans : returnProb κ O < 1) :
    ProbabilityTheory.HasFiniteOffspringMean (offspringMeasure κ O 1) := by
  have hβ0 : 0 ≤ returnProb κ O := (returnProb_mem_Icc κ O).1
  refine ⟨inferInstance, (measurable_from_top).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← Measure.sum_smul_dirac (offspringMeasure κ O 1), lintegral_sum_measure]
  have hterm : ∀ j : ℕ,
      ∫⁻ k : ℕ, ‖(k : ℝ)‖ₑ ∂(offspringMeasure κ O 1 {j} • Measure.dirac j) =
        ENNReal.ofReal ((1 - returnProb κ O) * ((j : ℝ) * (returnProb κ O) ^ j)) := fun j => by
    rw [lintegral_smul_measure, lintegral_dirac, Real.eNorm_natCast, smul_eq_mul,
      offspringMeasure_one_apply_singleton κ O htrans j, ← ENNReal.ofReal_natCast j,
      ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr htrans.le) (pow_nonneg hβ0 j))]
    congr 1
    ring
  simp_rw [hterm]
  have hsumm : Summable fun j : ℕ =>
      (1 - returnProb κ O) * ((j : ℝ) * (returnProb κ O) ^ j) :=
    (summable_coe_mul_pow_of_nonneg_of_lt_one hβ0 htrans).mul_left (1 - returnProb κ O)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun j => mul_nonneg (sub_nonneg.mpr htrans.le)
      (mul_nonneg (Nat.cast_nonneg j) (pow_nonneg hβ0 j))) hsumm]
  exact ENNReal.ofReal_lt_top

/-- **Mean offspring at `α = 1` in the transient case**: `μ(1) = β / (1 - β)`. -/
theorem offspringMean_one_of_lt_one (κ : Kernel S S) [IsMarkovKernel κ] (O : S)
    (htrans : returnProb κ O < 1) :
    ProbabilityTheory.offspringMean (offspringMeasure κ O 1) =
      returnProb κ O / (1 - returnProb κ O) := by
  have hβ0 : 0 ≤ returnProb κ O := (returnProb_mem_Icc κ O).1
  have hfin := hasFiniteOffspringMean_offspringMeasure_one_of_lt_one κ O htrans
  rw [ProbabilityTheory.offspringMean_def, integral_countable hfin.integrable_natCast]
  simp_rw [smul_eq_mul, offspringMeasure_one_real_singleton κ O htrans]
  have htsum : (∑' j : ℕ, (j : ℝ) * (returnProb κ O) ^ j) =
      returnProb κ O / (1 - returnProb κ O) ^ 2 :=
    tsum_coe_mul_pow_of_nonneg_of_lt_one hβ0 htrans
  have hrew : (fun j : ℕ => (1 - returnProb κ O) * (returnProb κ O) ^ j * (j : ℝ)) =
      fun j : ℕ => (1 - returnProb κ O) * ((j : ℝ) * (returnProb κ O) ^ j) := by
    ext j
    ring
  rw [hrew, tsum_mul_left, htsum]
  have hne : 1 - returnProb κ O ≠ 0 := sub_ne_zero.mpr htrans.ne'
  field_simp

/-- In the transient case (`β < 1`), `μ(1)` also equals `∑_{n ≥ 1} p_n(O, O)`. -/
theorem offspringMean_one_eq_tsum_of_lt_one (κ : Kernel S S) [IsMarkovKernel κ] (O : S)
    (htrans : returnProb κ O < 1) :
    ProbabilityTheory.offspringMean (offspringMeasure κ O 1) =
      ∑' n : ℕ, ((κ ^ (n + 1)) O {O}).toReal := by
  have hβ0 : 0 ≤ returnProb κ O := (returnProb_mem_Icc κ O).1
  have hgreen := Kernel.tsum_pow_apply_singleton_self κ O
  rw [tsum_nat_eq_zero_add (fun n : ℕ => (κ ^ n) O {O})] at hgreen
  have h0 : ((κ ^ 0) O) {O} = 1 := by simp [pow_zero, Kernel.one_def, Kernel.id_apply]
  rw [h0, ← ofReal_returnProb] at hgreen
  have htail_eq : ∑' n : ℕ, (κ ^ (n + 1)) O {O} =
      ENNReal.ofReal (returnProb κ O / (1 - returnProb κ O)) := by
    have h1 : 1 + ∑' n : ℕ, (κ ^ (n + 1)) O {O} =
        1 + ENNReal.ofReal (returnProb κ O / (1 - returnProb κ O)) := by
      rw [hgreen, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hβ0,
        ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr htrans),
        ← ENNReal.ofReal_add zero_le_one (div_nonneg hβ0 (sub_nonneg.mpr htrans.le))]
      congr 1
      have hne : 1 - returnProb κ O ≠ 0 := sub_ne_zero.mpr htrans.ne'
      field_simp
      ring
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 h1
  rw [offspringMean_one_of_lt_one κ O htrans, ← ENNReal.toReal_ofReal
    (div_nonneg hβ0 (sub_nonneg.mpr htrans.le)), ← htail_eq,
    ENNReal.tsum_toReal_eq (fun n => measure_ne_top _ _)]

end TransientGeometricOffspring

section ContinuityMonotonicityAndThreshold

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

omit [MeasurableSingletonClass S] in
private lemma tsum_step_return_eq_top_of_not_summable (κ : Kernel S S) (O : S)
    (hnot : ¬ Summable fun n : ℕ => ((κ ^ (n + 1)) O {O}).toReal) :
    ∑' n : ℕ, (κ ^ (n + 1)) O {O} = ⊤ := by
  by_contra hne
  exact hnot (ENNReal.summable_toReal hne)

/-- `α ↦ μ(α)` is continuous on `[0, 1)`. -/
theorem continuousOn_offspringMean_Ico (κ : Kernel S S) [IsMarkovKernel κ] (O : S) :
    ContinuousOn (fun α : ℝ => ProbabilityTheory.offspringMean (offspringMeasure κ O α))
      (Set.Ico 0 1) := by
  intro α₀ hα₀
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between hα₀.2
  have hr0 : 0 < r := lt_of_le_of_lt hα₀.1 hr_gt
  have hsum : Summable fun n : ℕ => r ^ (n + 1) := by
    simpa [pow_succ'] using (summable_geometric_of_lt_one hr0.le hr_lt).mul_left r
  have hcont_Icc : ContinuousOn
      (fun α : ℝ => ∑' n : ℕ, α ^ (n + 1) * ((κ ^ (n + 1)) O {O}).toReal)
      (Set.Icc 0 r) := by
    refine continuousOn_tsum (u := fun n : ℕ => r ^ (n + 1)) ?_ hsum ?_
    · intro n
      exact ((continuous_id.pow (n + 1)).mul continuous_const).continuousOn
    · intro n α hα
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hα.1,
        abs_of_nonneg ENNReal.toReal_nonneg]
      exact (mul_le_of_le_one_right (pow_nonneg hα.1 _)
        (ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using prob_le_one (μ := (κ ^ (n + 1)) O) (s := {O})))).trans
        (pow_le_pow_left₀ hα.1 hα.2 _)
  have hnhds : Set.Icc 0 r ∈ 𝓝[Set.Ico 0 1] α₀ := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio r, isOpen_Iio, hr_gt, fun x hx => ⟨hx.2.1, hx.1.le⟩⟩
  have hlim : Tendsto (fun α : ℝ => ∑' n : ℕ, α ^ (n + 1) * ((κ ^ (n + 1)) O {O}).toReal)
      (𝓝[Set.Ico 0 1] α₀)
      (𝓝 (∑' n : ℕ, α₀ ^ (n + 1) * ((κ ^ (n + 1)) O {O}).toReal)) :=
    (hcont_Icc α₀ ⟨hα₀.1, hr_gt.le⟩).mono_left (nhdsWithin_le_of_mem hnhds)
  rw [ContinuousWithinAt, offspringMean_eq_tsum_of_lt_one κ O hα₀.1 hα₀.2]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  exact (offspringMean_eq_tsum_of_lt_one κ O hα.1 hα.2).symm

/-- When `returnProb κ O < 1`, `α ↦ μ(α)` is continuous on the closed interval `[0, 1]`. -/
theorem continuousOn_offspringMean_Icc_of_lt_one (κ : Kernel S S) [IsMarkovKernel κ] (O : S)
    (htrans : returnProb κ O < 1) :
    ContinuousOn (fun α : ℝ => ProbabilityTheory.offspringMean (offspringMeasure κ O α))
      (Set.Icc 0 1) := by
  intro α₀ hα₀
  by_cases h1 : α₀ = 1
  · rw [h1, ContinuousWithinAt, offspringMean_one_eq_tsum_of_lt_one κ O htrans]
    have hsumm : Summable fun n : ℕ => ((κ ^ (n + 1)) O {O}).toReal := by
      by_contra hnot
      exact htrans.ne ((returnProb_eq_one_iff_tsum_eq_top κ O).mpr
        (tsum_step_return_eq_top_of_not_summable κ O hnot))
    have hrad := port_radial_limit_of_summable
      (b := fun n : ℕ => ((κ ^ n) O {O}).toReal) (fun _ => ENNReal.toReal_nonneg) hsumm
    have hnhds : Set.Ico (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ico_mem_nhdsLT zero_lt_one
    have hlim : Tendsto
        (fun α : ℝ => ProbabilityTheory.offspringMean (offspringMeasure κ O α))
        (𝓝[<] 1) (𝓝 (∑' n : ℕ, ((κ ^ (n + 1)) O {O}).toReal)) := by
      refine hrad.congr' ?_
      filter_upwards [hnhds] with α hα
      rw [offspringMean_eq_tsum_of_lt_one κ O hα.1 hα.2]
      refine tsum_congr fun n => ?_
      rw [mul_comm]
    have hmono_within : 𝓝[Set.Icc (0 : ℝ) 1] 1 ≤ 𝓝[<] 1 ⊔ pure 1 := by
      intro s hs
      rw [Filter.mem_sup] at hs
      rw [mem_nhdsWithin] at hs ⊢
      obtain ⟨u, hu_open, h1u, hu_sub⟩ := hs.1
      refine ⟨u, hu_open, h1u, fun x hx => ?_⟩
      rcases eq_or_lt_of_le hx.2.2 with rfl | hlt
      · exact hs.2
      · exact hu_sub ⟨hx.1, hlt⟩
    refine Tendsto.mono_left ?_ hmono_within
    refine Filter.Tendsto.sup hlim ?_
    rw [← offspringMean_one_eq_tsum_of_lt_one κ O htrans]
    exact tendsto_pure_nhds
      (fun α : ℝ => ProbabilityTheory.offspringMean (offspringMeasure κ O α)) 1
  · have hlt1 : α₀ < 1 := lt_of_le_of_ne hα₀.2 h1
    have hnhds : Set.Ico (0 : ℝ) 1 ∈ 𝓝[Set.Icc 0 1] α₀ := by
      rw [mem_nhdsWithin]
      exact ⟨Set.Iio 1, isOpen_Iio, hlt1, fun x hx => ⟨hx.2.1, hx.1⟩⟩
    exact (continuousOn_offspringMean_Ico κ O α₀ ⟨hα₀.1, hlt1⟩).mono_left
      (nhdsWithin_le_of_mem hnhds)

/-- If `0 < returnProb κ O`, there exists `n₀ : ℕ` with `0 < ((κ ^ (n₀ + 1)) O {O}).toReal`. -/
private lemma exists_pos_return_prob_step (κ : Kernel S S) [IsMarkovKernel κ] (O : S)
    (hpos : 0 < returnProb κ O) :
    ∃ n₀ : ℕ, 0 < ((κ ^ (n₀ + 1)) O {O}).toReal := by
  by_contra hnot
  push Not at hnot
  have hzero : ∀ n : ℕ, (κ ^ (n + 1)) O {O} = 0 := fun n => by
    have h0 : ((κ ^ (n + 1)) O {O}).toReal = 0 := le_antisymm (hnot n) ENNReal.toReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff ((κ ^ (n + 1)) O {O})).1 h0).resolve_right
      (measure_ne_top _ _)
  have hgreen := Kernel.tsum_pow_apply_singleton_self κ O
  rw [tsum_nat_eq_zero_add (fun n : ℕ => (κ ^ n) O {O})] at hgreen
  have h0 : ((κ ^ 0) O) {O} = 1 := by simp [pow_zero, Kernel.one_def, Kernel.id_apply]
  simp_rw [hzero, tsum_zero, add_zero] at hgreen
  rw [h0, ← ofReal_returnProb] at hgreen
  have hsub : 1 - ENNReal.ofReal (returnProb κ O) = 1 := by
    simpa using _root_.inv_inj.1 (hgreen.symm.trans inv_one.symm)
  have h1 : 1 - (1 - ENNReal.ofReal (returnProb κ O)) = 1 - 1 := congrArg (1 - ·) hsub
  rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top
    (ENNReal.ofReal_le_one.mpr (returnProb_mem_Icc κ O).2), tsub_self] at h1
  have hβ0 : returnProb κ O = 0 := by
    have hle := ENNReal.ofReal_eq_zero.mp h1
    exact le_antisymm hle (returnProb_mem_Icc κ O).1
  linarith

/-- When `0 < returnProb κ O`, `α ↦ μ(α)` is strictly increasing on `[0, 1)`. -/
theorem strictMonoOn_offspringMean_Ico (κ : Kernel S S) [IsMarkovKernel κ] (O : S)
    (hpos : 0 < returnProb κ O) :
    StrictMonoOn (fun α : ℝ => ProbabilityTheory.offspringMean (offspringMeasure κ O α))
      (Set.Ico 0 1) := by
  obtain ⟨n₀, hn₀⟩ := exists_pos_return_prob_step κ O hpos
  intro α₁ hα₁ α₂ hα₂ hlt
  dsimp only
  rw [offspringMean_eq_tsum_of_lt_one κ O hα₁.1 hα₁.2,
    offspringMean_eq_tsum_of_lt_one κ O hα₂.1 hα₂.2]
  refine Summable.tsum_lt_tsum (i := n₀) (fun n => ?_) ?_
    (summable_pow_mul_step_return_toReal κ O hα₁.1 hα₁.2)
    (summable_pow_mul_step_return_toReal κ O hα₂.1 hα₂.2)
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hα₁.1 hlt.le _) ENNReal.toReal_nonneg
  · exact mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hlt hα₁.1 (Nat.succ_ne_zero n₀)) hn₀

/-- **Subcriticality for `β ≤ 1 / 2`**: if `returnProb κ O ≤ 1 / 2`, then `offspringMeasure κ O α`
is subcritical (`μ(α) < 1`) for every `α ∈ (0, 1)`. -/
theorem isSubcriticalOffspring_of_returnProb_le_half (κ : Kernel S S) [IsMarkovKernel κ] (O : S)
    (hβ : returnProb κ O ≤ 1 / 2) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ProbabilityTheory.IsSubcriticalOffspring (offspringMeasure κ O α) := by
  have hfin := hasFiniteOffspringMean_offspringMeasure_of_lt_one κ O hα0.le hα1
  refine ⟨hfin, ?_⟩
  have hβ_lt1 : returnProb κ O < 1 := lt_of_le_of_lt hβ (by norm_num)
  have hβ0 : 0 ≤ returnProb κ O := (returnProb_mem_Icc κ O).1
  have hμ1 : ProbabilityTheory.offspringMean (offspringMeasure κ O 1) ≤ 1 := by
    rw [offspringMean_one_of_lt_one κ O hβ_lt1]
    rw [div_le_one (sub_pos.mpr hβ_lt1)]
    linarith
  have hle_of_lt : ∀ {t : ℝ}, 0 ≤ t → t < 1 →
      ProbabilityTheory.offspringMean (offspringMeasure κ O t) ≤
        ProbabilityTheory.offspringMean (offspringMeasure κ O 1) := fun {t} ht0 ht1 => by
    rw [offspringMean_eq_tsum_of_lt_one κ O ht0 ht1,
      offspringMean_one_eq_tsum_of_lt_one κ O hβ_lt1]
    have hs1 : Summable fun n : ℕ => ((κ ^ (n + 1)) O {O}).toReal := by
      by_contra hnot
      exact hβ_lt1.ne ((returnProb_eq_one_iff_tsum_eq_top κ O).mpr
        (tsum_step_return_eq_top_of_not_summable κ O hnot))
    refine Summable.tsum_le_tsum (fun n => ?_)
      (summable_pow_mul_step_return_toReal κ O ht0 ht1) hs1
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg (pow_le_one₀ ht0 ht1.le)
  rcases eq_or_lt_of_le hβ0 with hβ_zero | hβ_pos
  · have hμ0 : ProbabilityTheory.offspringMean (offspringMeasure κ O α) = 0 := by
      have h1 : ProbabilityTheory.offspringMean (offspringMeasure κ O 1) = 0 := by
        rw [offspringMean_one_of_lt_one κ O hβ_lt1, ← hβ_zero, zero_div]
      exact le_antisymm ((hle_of_lt hα0.le hα1).trans h1.le)
        (ProbabilityTheory.offspringMean_nonneg _)
    linarith
  · obtain ⟨α', hα'_gt, hα'_lt⟩ := exists_between hα1
    have hlt := strictMonoOn_offspringMean_Ico κ O hβ_pos ⟨hα0.le, hα1⟩
      ⟨(lt_trans hα0 hα'_gt).le, hα'_lt⟩ hα'_gt
    have hle' := hle_of_lt (lt_trans hα0 hα'_gt).le hα'_lt
    linarith

/-- **Critical survival parameter for `β > 1 / 2`**: if `1 / 2 < returnProb κ O`, there exists
`α_c ∈ (0, 1)` such that `μ(α_c) = 1`, `offspringMeasure κ O α` is supercritical (`μ(α) > 1`)
for all `α ∈ (α_c, 1)`, critical (`μ(α_c) = 1`, `ν_{α_c}({1}) < 1`) at `α = α_c`, and
subcritical (`μ(α) < 1`) for all `α ∈ (0, α_c)`. -/
theorem exists_critical_alpha_of_half_lt_returnProb (κ : Kernel S S) [IsMarkovKernel κ] (O : S)
    (hβ : 1 / 2 < returnProb κ O) :
    ∃ α_c ∈ Set.Ioo (0 : ℝ) 1,
      ProbabilityTheory.offspringMean (offspringMeasure κ O α_c) = 1 ∧
      (∀ α ∈ Set.Ioo α_c 1,
        ProbabilityTheory.IsSupercriticalOffspring (offspringMeasure κ O α)) ∧
      (∀ α ∈ Set.Ioo (0 : ℝ) α_c,
        ProbabilityTheory.IsSubcriticalOffspring (offspringMeasure κ O α)) := by
  have hβ_pos : 0 < returnProb κ O := lt_trans (by norm_num) hβ
  have hmono := strictMonoOn_offspringMean_Ico κ O hβ_pos
  have hcont := continuousOn_offspringMean_Ico κ O
  have h_ex_hi : ∃ α₁ ∈ Set.Ioo (0 : ℝ) 1,
      1 < ProbabilityTheory.offspringMean (offspringMeasure κ O α₁) := by
    rcases eq_or_lt_of_le (returnProb_mem_Icc κ O).2 with hrec | htrans
    · have htop := tendsto_offspringMean_atTop_of_returnProb_eq_one κ O hrec
      have hev := (tendsto_atTop.1 htop 2).and (Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1))
      obtain ⟨α₁, hα₁_ge, hα₁_mem⟩ := hev.exists
      exact ⟨α₁, hα₁_mem, by linarith⟩
    · have hμ1_gt : 1 < ProbabilityTheory.offspringMean (offspringMeasure κ O 1) := by
        rw [offspringMean_one_of_lt_one κ O htrans, one_lt_div (sub_pos.mpr htrans)]
        linarith
      have hcont1 := continuousOn_offspringMean_Icc_of_lt_one κ O htrans
      have hlim : Tendsto
          (fun α : ℝ => ProbabilityTheory.offspringMean (offspringMeasure κ O α))
          (𝓝[<] 1) (𝓝 (ProbabilityTheory.offspringMean (offspringMeasure κ O 1))) :=
        (hcont1 1 ⟨zero_le_one, le_rfl⟩).mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))
      have hev := (hlim.eventually (Ioi_mem_nhds hμ1_gt)).and
        (Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1))
      obtain ⟨α₁, hα₁_gt, hα₁_mem⟩ := hev.exists
      exact ⟨α₁, hα₁_mem, hα₁_gt⟩
  obtain ⟨α₁, hα₁_mem, hα₁_gt⟩ := h_ex_hi
  have hcont_sub : ContinuousOn
      (fun α : ℝ => ProbabilityTheory.offspringMean (offspringMeasure κ O α))
      (Set.Icc 0 α₁) :=
    hcont.mono fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hα₁_mem.2⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc
      (ProbabilityTheory.offspringMean (offspringMeasure κ O 0))
      (ProbabilityTheory.offspringMean (offspringMeasure κ O α₁)) := by
    rw [offspringMean_zero]
    exact ⟨zero_le_one, hα₁_gt.le⟩
  obtain ⟨α_c, hα_c_Icc, hα_c_eq⟩ := intermediate_value_Icc hα₁_mem.1.le hcont_sub h1_mem
  have hα_c_pos : 0 < α_c := by
    by_contra hle
    have h0 : α_c = 0 := le_antisymm (not_lt.mp hle) hα_c_Icc.1
    dsimp only at hα_c_eq
    rw [h0, offspringMean_zero] at hα_c_eq
    norm_num at hα_c_eq
  have hα_c_lt1 : α_c < 1 := lt_of_le_of_lt hα_c_Icc.2 hα₁_mem.2
  refine ⟨α_c, ⟨hα_c_pos, hα_c_lt1⟩, hα_c_eq, ?_, ?_⟩
  · intro α hα
    have hfin := hasFiniteOffspringMean_offspringMeasure_of_lt_one κ O
      (lt_trans hα_c_pos hα.1).le hα.2
    refine ⟨hfin, ?_⟩
    rw [← hα_c_eq]
    exact hmono ⟨hα_c_pos.le, hα_c_lt1⟩ ⟨(lt_trans hα_c_pos hα.1).le, hα.2⟩ hα.1
  · intro α hα
    have hfin := hasFiniteOffspringMean_offspringMeasure_of_lt_one κ O hα.1.le
      (lt_trans hα.2 hα_c_lt1)
    refine ⟨hfin, ?_⟩
    rw [← hα_c_eq]
    exact hmono ⟨hα.1.le, lt_trans hα.2 hα_c_lt1⟩ ⟨hα_c_pos.le, hα_c_lt1⟩ hα.2

end ContinuityMonotonicityAndThreshold

end Papers.arxiv_2403_13874
