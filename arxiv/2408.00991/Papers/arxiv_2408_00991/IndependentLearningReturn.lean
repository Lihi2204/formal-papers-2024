module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Learning
   with Linear Function Approximations in Mean-Field Control", arXiv:2408.00991,
   https://arxiv.org/abs/2408.00991. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00991.IndependentLearningExplore
public import TauCeti.Probability.Process.SuccessiveVisits

import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic
import TauCeti.Probability.Process.MarkovChain
import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Return-Time Watched Markov Kernel and Sampled Exploration Ergodicity

Direct proofs of Kac's invariance theorem, $L$-step recurrence, bottleneck Doeblin minorization
transfer for the first-return (watched) Markov kernel `returnKernel` on a measurable target set `A`,
and Strong Markov subsampling along `visitTimeSet` (`returnKernel_hasLaw_subsampled`) for Section
2.2 (`\label{ind_learn_inf}`) of Erhan Bayraktar and Ali D. Kara, *Learning with Linear Function
Approximations in Mean-Field Control*, `arXiv:2408.00991` (JMLR 26 (2025), 1--38).

## Main declarations

- **Watched return-time Markov kernel**: `condProbMeasure`, `isProbabilityMeasure_condProbMeasure`,
  `returnKernel`, `isMarkovKernel_returnKernel_of_pow`, `isMarkovKernel_returnKernel`,
  `invariant_returnKernel_of_pow`, `invariant_returnKernel`,
  `returnKernel_eq_restrict_add_comp`, `returnKernel_measure_ge_of_fibre_ge`,
  `isDoeblinMinorized_returnKernel_sq_of_fibre`, `tvDist_pow_le_of_doeblin_pow`,
  `isDoeblinMinorized_returnKernel`, `tvDist_pow_returnKernel_le`.
- **Visit-time subsampling & Strong Markov**: `visitTimeSet`, `visitStepSize`,
  `returnKernel_hasLaw_subsampled`.
-/

public section

namespace Papers.arxiv_2408_00991

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace Matrix Topology

section ReturnKernelAndSubsampling

/-- Normalized conditional probability measure `(π A)⁻¹ • π.restrict A` on a set `A`. -/
def condProbMeasure {Z : Type*} [MeasurableSpace Z] (π : Measure Z) (A : Set Z) : Measure Z :=
  (π A)⁻¹ • π.restrict A

/-- Unfolding formula for `condProbMeasure`. -/
lemma condProbMeasure_def {Z : Type*} [MeasurableSpace Z] (π : Measure Z) (A : Set Z) :
    condProbMeasure π A = (π A)⁻¹ • π.restrict A := (rfl)

/-- `condProbMeasure π A` is a probability measure whenever `[IsFiniteMeasure π]` and
`0 < π.real A`. -/
theorem isProbabilityMeasure_condProbMeasure {Z : Type*} [MeasurableSpace Z]
    {π : Measure Z} [IsFiniteMeasure π] {A : Set Z} (hA_pos : 0 < π.real A) :
    IsProbabilityMeasure (condProbMeasure π A) := by
  constructor
  have hne0 : π A ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hA_pos
  rw [condProbMeasure_def, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hne0 (measure_ne_top π A)]

/-- First-return (watched) Markov kernel on `A`: from `z`, step according to `κ` until the first
visit `m + 1 ≥ 1` landing inside `A` (`∑_{m ≥ 0} κ_A ∘ₖ κ_{Aᶜ}^m`). -/
def returnKernel {Z : Type*} [MeasurableSpace Z] (κ : Kernel Z Z) {A : Set Z}
    (hA : MeasurableSet A) : Kernel Z Z :=
  Kernel.sum fun m : ℕ ↦ (κ.restrict hA) ∘ₖ ((κ.restrict hA.compl) ^ m)

/-- Unfolding formula for `returnKernel`. -/
lemma returnKernel_def {Z : Type*} [MeasurableSpace Z] (κ : Kernel Z Z) {A : Set Z}
    (hA : MeasurableSet A) :
    returnKernel κ hA =
      Kernel.sum fun m : ℕ ↦ (κ.restrict hA) ∘ₖ ((κ.restrict hA.compl) ^ m) := (rfl)

private lemma restrict_comp_measure {Z : Type*} [MeasurableSpace Z] (κ : Kernel Z Z)
    {S : Set Z} (hS : MeasurableSet S) (μ : Measure Z) :
    (κ.restrict hS) ∘ₘ μ = (κ ∘ₘ μ).restrict S := by
  ext B hB
  rw [Measure.restrict_apply hB, Measure.bind_apply hB (Kernel.aemeasurable _),
    Measure.bind_apply (hB.inter hS) (Kernel.aemeasurable _)]
  exact lintegral_congr fun z ↦ Kernel.restrict_apply' κ hS z hB

private lemma avoid_pow_le_pow {Z : Type*} [MeasurableSpace Z] (κ : Kernel Z Z)
    {A : Set Z} (hA : MeasurableSet A) :
    ∀ (m : ℕ) (z : Z), (κ.restrict hA.compl ^ m) z ≤ (κ ^ m) z := by
  intro m
  induction m with
  | zero =>
    intro z
    simp [Kernel.one_def, Kernel.id_apply]
  | succ m ih =>
    intro z
    refine Measure.le_iff.mpr fun B hB ↦ ?_
    have hpow1 : (κ.restrict hA.compl ^ (m + 1) : Kernel Z Z) =
        κ.restrict hA.compl ∘ₖ (κ.restrict hA.compl ^ m) := by
      simpa only [Nat.add_comm m 1, pow_one] using Kernel.pow_add (κ.restrict hA.compl) 1 m
    have hpow2 : (κ ^ (m + 1) : Kernel Z Z) = κ ∘ₖ (κ ^ m) := by
      simpa only [Nat.add_comm m 1, pow_one] using Kernel.pow_add κ 1 m
    rw [hpow1, hpow2, Kernel.comp_apply' _ _ z hB, Kernel.comp_apply' _ _ z hB]
    have hpt : ∀ y : Z, κ.restrict hA.compl y B ≤ κ y B := fun y ↦ by
      rw [Kernel.restrict_apply' κ hA.compl y hB]
      exact measure_mono Set.inter_subset_left
    exact lintegral_mono' (ih z) hpt

private lemma avoid_pow_univ_le_one {Z : Type*} [MeasurableSpace Z] {κ : Kernel Z Z}
    [IsMarkovKernel κ] {A : Set Z} (hA : MeasurableSet A) (m : ℕ) (z : Z) :
    ((κ.restrict hA.compl ^ m) z) Set.univ ≤ 1 :=
  (Measure.le_iff.mp (avoid_pow_le_pow κ hA m z) Set.univ MeasurableSet.univ).trans_eq
    (measure_univ)

private lemma avoid_pow_univ_le_of_pow {Z : Type*} [MeasurableSpace Z] {κ : Kernel Z Z}
    [IsMarkovKernel κ] {A : Set Z} (hA : MeasurableSet A) {L : ℕ} (hL : 0 < L)
    {δ : ℝ} (hδ : 0 ≤ δ) (hA_lb : ∀ z : Z, ENNReal.ofReal δ ≤ ((κ ^ L) z) A) :
    ∀ (m : ℕ) (z : Z),
      ((κ.restrict hA.compl ^ m) z) Set.univ ≤ ENNReal.ofReal (1 - δ) ^ (m / L) := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  have hstepL : ∀ z : Z,
      ((κ.restrict hA.compl ^ (L' + 1)) z) Set.univ ≤ ENNReal.ofReal (1 - δ) := by
    intro z
    have hpow1 : (κ.restrict hA.compl ^ (L' + 1) : Kernel Z Z) =
        κ.restrict hA.compl ∘ₖ (κ.restrict hA.compl ^ L') := by
      simpa only [Nat.add_comm L' 1, pow_one] using Kernel.pow_add (κ.restrict hA.compl) 1 L'
    have hpow2 : (κ ^ (L' + 1) : Kernel Z Z) = κ ∘ₖ (κ ^ L') := by
      simpa only [Nat.add_comm L' 1, pow_one] using Kernel.pow_add κ 1 L'
    rw [hpow1, Kernel.comp_apply' _ _ z MeasurableSet.univ]
    have hpt : ∀ y : Z, (κ.restrict hA.compl y) Set.univ = κ y Aᶜ := fun y ↦ by
      rw [Kernel.restrict_apply' κ hA.compl y MeasurableSet.univ, Set.univ_inter]
    simp_rw [hpt]
    calc ∫⁻ y, κ y Aᶜ ∂((κ.restrict hA.compl ^ L') z)
        ≤ ∫⁻ y, κ y Aᶜ ∂((κ ^ L') z) := lintegral_mono' (avoid_pow_le_pow κ hA L' z) le_rfl
      _ = ((κ ^ (L' + 1)) z) Aᶜ := by rw [hpow2, Kernel.comp_apply' _ _ z hA.compl]
      _ = 1 - ((κ ^ (L' + 1)) z) A := prob_compl_eq_one_sub hA
      _ ≤ 1 - ENNReal.ofReal δ := tsub_le_tsub_left (hA_lb z) 1
      _ = ENNReal.ofReal (1 - δ) := by rw [ENNReal.ofReal_sub 1 hδ, ENNReal.ofReal_one]
  have hmul : ∀ (q : ℕ) (z : Z),
      ((κ.restrict hA.compl ^ (q * (L' + 1))) z) Set.univ ≤ ENNReal.ofReal (1 - δ) ^ q := by
    intro q
    induction q with
    | zero =>
      intro z
      simp [Kernel.one_def, Kernel.id_apply]
    | succ q ih =>
      intro z
      rw [Nat.succ_mul, add_comm (q * (L' + 1)) (L' + 1), Kernel.pow_add,
        Kernel.comp_apply' _ _ z MeasurableSet.univ]
      calc ∫⁻ y, ((κ.restrict hA.compl ^ (L' + 1)) y) Set.univ
            ∂((κ.restrict hA.compl ^ (q * (L' + 1))) z)
          ≤ ∫⁻ _y, ENNReal.ofReal (1 - δ) ∂((κ.restrict hA.compl ^ (q * (L' + 1))) z) :=
            lintegral_mono hstepL
        _ = ENNReal.ofReal (1 - δ) * ((κ.restrict hA.compl ^ (q * (L' + 1))) z) Set.univ := by
            rw [lintegral_const]
        _ ≤ ENNReal.ofReal (1 - δ) * ENNReal.ofReal (1 - δ) ^ q := by
            have := ih z; gcongr
        _ = ENNReal.ofReal (1 - δ) ^ (q + 1) := by rw [pow_succ']
  intro m z
  have hm_eq : m = (m / (L' + 1)) * (L' + 1) + m % (L' + 1) := (Nat.div_add_mod' m (L' + 1)).symm
  rw [Nat.succ_eq_add_one]
  nth_rw 1 [hm_eq]
  rw [Kernel.pow_add, Kernel.comp_apply' _ _ z MeasurableSet.univ]
  calc ∫⁻ y, ((κ.restrict hA.compl ^ (m / (L' + 1) * (L' + 1))) y) Set.univ
        ∂((κ.restrict hA.compl ^ (m % (L' + 1))) z)
      ≤ ∫⁻ _y, ENNReal.ofReal (1 - δ) ^ (m / (L' + 1))
          ∂((κ.restrict hA.compl ^ (m % (L' + 1))) z) :=
        lintegral_mono (hmul (m / (L' + 1)))
    _ = ENNReal.ofReal (1 - δ) ^ (m / (L' + 1)) *
          ((κ.restrict hA.compl ^ (m % (L' + 1))) z) Set.univ := by rw [lintegral_const]
    _ ≤ ENNReal.ofReal (1 - δ) ^ (m / (L' + 1)) * 1 := by
        gcongr; exact avoid_pow_univ_le_one hA _ z
    _ = ENNReal.ofReal (1 - δ) ^ (m / (L' + 1)) := mul_one _

private lemma avoid_pow_univ_le {Z : Type*} [MeasurableSpace Z] {κ : Kernel Z Z}
    [IsMarkovKernel κ] {A : Set Z} (hA : MeasurableSet A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hA_lb : ∀ z : Z, ENNReal.ofReal δ ≤ κ z A) :
    ∀ (m : ℕ) (z : Z), ((κ.restrict hA.compl ^ m) z) Set.univ ≤ ENNReal.ofReal (1 - δ) ^ m := by
  simpa only [Nat.div_one, pow_one] using
    avoid_pow_univ_le_of_pow hA zero_lt_one hδ (by simpa only [pow_one] using hA_lb)

private lemma hit_comp_avoid_add_avoid_succ {Z : Type*} [MeasurableSpace Z] (κ : Kernel Z Z)
    [IsMarkovKernel κ] {A : Set Z} (hA : MeasurableSet A) (m : ℕ) (z : Z) :
    (((κ.restrict hA) ∘ₖ ((κ.restrict hA.compl) ^ m)) z) Set.univ +
        (((κ.restrict hA.compl) ^ (m + 1)) z) Set.univ =
      (((κ.restrict hA.compl) ^ m) z) Set.univ := by
  have hpow : (κ.restrict hA.compl ^ (m + 1) : Kernel Z Z) =
       κ.restrict hA.compl ∘ₖ (κ.restrict hA.compl ^ m) := by
    simpa only [Nat.add_comm m 1, pow_one] using Kernel.pow_add (κ.restrict hA.compl) 1 m
  rw [hpow, Kernel.comp_apply' _ _ z MeasurableSet.univ,
    Kernel.comp_apply' _ _ z MeasurableSet.univ,
    ← lintegral_add_left (Kernel.measurable_coe _ MeasurableSet.univ)]
  have hsum : ∀ y : Z, (κ.restrict hA y) Set.univ + (κ.restrict hA.compl y) Set.univ = 1 :=
    fun y ↦ by
      rw [Kernel.restrict_apply' κ hA y MeasurableSet.univ,
        Kernel.restrict_apply' κ hA.compl y MeasurableSet.univ, Set.univ_inter, Set.univ_inter,
        measure_add_measure_compl hA, measure_univ]
  simp_rw [hsum, lintegral_one]

private lemma tendsto_ofReal_one_sub_pow_div_zero {L : ℕ} (hL : 0 < L) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Tendsto (fun M : ℕ ↦ ENNReal.ofReal (1 - δ) ^ (M / L)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun M : ℕ ↦ (M / L : ℕ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b * L, fun _ hm ↦ (Nat.le_div_iff_mul_le hL).mpr hm⟩
  have h0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 - δ) ^ k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith))
  simpa only [Function.comp_def, ← ENNReal.ofReal_pow (by linarith : 0 ≤ 1 - δ)] using
    h0.comp hdiv

private lemma tendsto_avoid_pow_univ_zero {Z : Type*} [MeasurableSpace Z] {κ : Kernel Z Z}
    [IsMarkovKernel κ] {A : Set Z} (hA : MeasurableSet A) {L : ℕ} (hL : 0 < L)
    {δ : ℝ} (hδ : 0 < δ) (hA_lb : ∀ z : Z, ENNReal.ofReal δ ≤ ((κ ^ L) z) A) (z : Z) :
    Tendsto (fun M : ℕ ↦ (((κ.restrict hA.compl) ^ M) z) Set.univ) atTop (𝓝 0) := by
  have hδ1 : δ ≤ 1 := ENNReal.ofReal_le_one.mp ((hA_lb z).trans (prob_le_one (μ := (κ ^ L) z)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_ofReal_one_sub_pow_div_zero hL hδ hδ1)
    (fun _ ↦ bot_le) fun M ↦ avoid_pow_univ_le_of_pow hA hL hδ.le hA_lb M z

/-- When `((κ ^ L) z) A ≥ ENNReal.ofReal δ` uniformly for some `0 < L` and `0 < δ`, the
return-time kernel `returnKernel κ hA` is a genuine Markov kernel. -/
theorem isMarkovKernel_returnKernel_of_pow {Z : Type*} [MeasurableSpace Z] {κ : Kernel Z Z}
    [IsMarkovKernel κ] {A : Set Z} (hA : MeasurableSet A) {L : ℕ} (hL : 0 < L)
    {δ : ℝ} (hδ : 0 < δ) (hA_lb : ∀ z : Z, ENNReal.ofReal δ ≤ ((κ ^ L) z) A) :
    IsMarkovKernel (returnKernel κ hA) := by
  refine ⟨fun z ↦ ⟨?_⟩⟩
  rw [returnKernel_def, Kernel.sum_apply, Measure.sum_apply _ MeasurableSet.univ]
  have htele : ∀ M : ℕ,
      (∑ m ∈ Finset.range M, (((κ.restrict hA) ∘ₖ ((κ.restrict hA.compl) ^ m)) z) Set.univ) +
        (((κ.restrict hA.compl) ^ M) z) Set.univ = 1 := by
    intro M
    induction M with
    | zero => simp [Kernel.one_def, Kernel.id_apply]
    | succ M ih =>
      rw [Finset.sum_range_succ, add_assoc, hit_comp_avoid_add_avoid_succ κ hA M z, ih]
  have hpow_zero := tendsto_avoid_pow_univ_zero hA hL hδ hA_lb z
  have hpart : Tendsto
      (fun M : ℕ ↦ ∑ m ∈ Finset.range M,
        (((κ.restrict hA) ∘ₖ ((κ.restrict hA.compl) ^ m)) z) Set.univ)
      atTop (𝓝 1) := by
    have hsub : (fun M : ℕ ↦ ∑ m ∈ Finset.range M,
          (((κ.restrict hA) ∘ₖ ((κ.restrict hA.compl) ^ m)) z) Set.univ) =
        fun M ↦ 1 - (((κ.restrict hA.compl) ^ M) z) Set.univ := by
      funext M
      exact ENNReal.eq_sub_of_add_eq
        (ne_of_lt (lt_of_le_of_lt (avoid_pow_univ_le_one hA M z) ENNReal.one_lt_top))
        (htele M)
    rw [hsub]
    simpa only [tsub_zero] using
      ENNReal.Tendsto.sub tendsto_const_nhds hpow_zero (Or.inl ENNReal.one_ne_top)
  exact tendsto_nhds_unique CompleteLattice.summable.hasSum.tendsto_sum_nat hpart

/-- When `κ z A ≥ ENNReal.ofReal δ` uniformly for some `0 < δ`, `returnKernel κ hA` is a Markov
kernel. -/
theorem isMarkovKernel_returnKernel {Z : Type*} [MeasurableSpace Z] {κ : Kernel Z Z}
    [IsMarkovKernel κ] {A : Set Z} (hA : MeasurableSet A) {δ : ℝ} (hδ : 0 < δ)
    (hA_lb : ∀ z : Z, ENNReal.ofReal δ ≤ κ z A) :
    IsMarkovKernel (returnKernel κ hA) :=
  isMarkovKernel_returnKernel_of_pow hA zero_lt_one hδ (by simpa only [pow_one] using hA_lb)

/-- **Kac's invariance theorem for the watched chain (`L`-step recurrence)**: if `π` is
`κ`-invariant with `0 < π.real A` and `((κ ^ L) z) A ≥ ENNReal.ofReal δ` (`0 < L`, `0 < δ`),
then `condProbMeasure π A` is a probability measure invariant under `returnKernel κ hA`. -/
theorem invariant_returnKernel_of_pow {Z : Type*} [MeasurableSpace Z] {κ : Kernel Z Z}
    [IsMarkovKernel κ] {π : Measure Z} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {A : Set Z} (hA : MeasurableSet A) (hA_pos : 0 < π.real A)
    {L : ℕ} (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ)
    (hA_lb : ∀ z : Z, ENNReal.ofReal δ ≤ ((κ ^ L) z) A) :
    IsProbabilityMeasure (condProbMeasure π A) ∧
      (returnKernel κ hA).Invariant (condProbMeasure π A) := by
  let πA := π.restrict A
  let πAc := π.restrict A.compl
  let κA := κ.restrict hA
  let κAc := κ.restrict hA.compl
  have hsplit : πA + πAc = π := Measure.restrict_add_restrict_compl hA
  have hrecA : κA ∘ₘ πA + κA ∘ₘ πAc = πA := by
    rw [← Measure.comp_add, hsplit, restrict_comp_measure κ hA π, hπ.def]
  have hrecAc : κAc ∘ₘ πA + κAc ∘ₘ πAc = πAc := by
    rw [← Measure.comp_add, hsplit, restrict_comp_measure κ hA.compl π, hπ.def]; rfl
  have hexpand : ∀ M : ℕ,
      πA = (∑ m ∈ Finset.range (M + 1), ((κA ∘ₖ (κAc ^ m)) ∘ₘ πA)) +
        ((κA ∘ₖ (κAc ^ M)) ∘ₘ πAc) := by
    intro M
    induction M with
    | zero =>
      simpa [Finset.range_one, Kernel.one_def] using hrecA.symm
    | succ M ih =>
      have hpow : (κAc ^ (M + 1) : Kernel Z Z) = (κAc ^ M) ∘ₖ κAc := by
        simpa only [pow_one] using Kernel.pow_add κAc M 1
      have hstep : (κA ∘ₖ (κAc ^ M)) ∘ₘ πAc =
          ((κA ∘ₖ (κAc ^ (M + 1))) ∘ₘ πA) + ((κA ∘ₖ (κAc ^ (M + 1))) ∘ₘ πAc) := by
        conv_lhs => rw [← hrecAc]
        rw [Measure.comp_add, Measure.comp_assoc, Measure.comp_assoc,
          Kernel.comp_assoc, hpow]
      rw [Finset.sum_range_succ, add_assoc, ← hstep, ← ih]
  have hrem_zero : ∀ {B : Set Z}, MeasurableSet B →
      Tendsto (fun M : ℕ ↦ (((κA ∘ₖ (κAc ^ M)) ∘ₘ πAc) B)) atTop (𝓝 0) := by
    intro B _hB
    obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure π
    have hδ1 : δ ≤ 1 := ENNReal.ofReal_le_one.mp ((hA_lb z₀).trans (prob_le_one (μ := (κ ^ L) z₀)))
    have hr := tendsto_ofReal_one_sub_pow_div_zero hL hδ hδ1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun _ ↦ bot_le) fun M ↦ ?_
    calc (((κA ∘ₖ (κAc ^ M)) ∘ₘ πAc) B)
        ≤ (((κA ∘ₖ (κAc ^ M)) ∘ₘ πAc) Set.univ) := measure_mono (Set.subset_univ B)
      _ = ∫⁻ z, ((κA ∘ₖ (κAc ^ M)) z) Set.univ ∂πAc :=
          Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)
      _ ≤ ∫⁻ z, ((κAc ^ M) z) Set.univ ∂πAc := lintegral_mono fun z ↦ by
          rw [Kernel.comp_apply' _ _ z MeasurableSet.univ]
          calc ∫⁻ y, κA y Set.univ ∂((κAc ^ M) z)
              ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂((κAc ^ M) z) := lintegral_mono fun y ↦ by
                rw [Kernel.restrict_apply' κ hA y MeasurableSet.univ, Set.univ_inter]
                exact prob_le_one
            _ = ((κAc ^ M) z) Set.univ := lintegral_one
      _ ≤ ∫⁻ _z, ENNReal.ofReal (1 - δ) ^ (M / L) ∂πAc :=
          lintegral_mono (avoid_pow_univ_le_of_pow hA hL hδ.le hA_lb M)
      _ ≤ ENNReal.ofReal (1 - δ) ^ (M / L) * 1 := by
          rw [lintegral_const]
          have hp1 : πAc Set.univ ≤ 1 := by
            rw [Measure.restrict_apply_univ]
            exact prob_le_one
          gcongr
      _ = ENNReal.ofReal (1 - δ) ^ (M / L) := mul_one _
  have hπA_inv : returnKernel κ hA ∘ₘ πA = πA := by
    ext B hB
    rw [returnKernel_def, Measure.bind_apply hB (Kernel.aemeasurable _)]
    have hsum_z : ∀ z : Z, (Kernel.sum (fun m : ℕ ↦ κA ∘ₖ (κAc ^ m)) z) B =
        ∑' m : ℕ, ((κA ∘ₖ (κAc ^ m)) z) B := fun z ↦ by
      rw [Kernel.sum_apply, Measure.sum_apply _ hB]
    rw [lintegral_congr hsum_z, lintegral_tsum fun m ↦ (Kernel.measurable_coe _ hB).aemeasurable]
    simp_rw [← Measure.bind_apply hB (Kernel.aemeasurable _)]
    have hlim1 :=
      (CompleteLattice.summable (f := fun m : ℕ ↦ ((κA ∘ₖ (κAc ^ m)) ∘ₘ πA) B)
        |>.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    have hlim2 : Tendsto (fun M : ℕ ↦
        (∑ m ∈ Finset.range (M + 1), ((κA ∘ₖ (κAc ^ m)) ∘ₘ πA) B) +
          ((κA ∘ₖ (κAc ^ M)) ∘ₘ πAc) B) atTop (𝓝 (∑' m : ℕ, ((κA ∘ₖ (κAc ^ m)) ∘ₘ πA) B)) := by
      simpa only [Function.comp_def, add_zero] using hlim1.add (hrem_zero hB)
    have hsum_apply : ∀ K : ℕ, (∑ m ∈ Finset.range K, ((κA ∘ₖ (κAc ^ m)) ∘ₘ πA)) B =
        ∑ m ∈ Finset.range K, (((κA ∘ₖ (κAc ^ m)) ∘ₘ πA) B) := fun K ↦ by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, FunLike.coe_add, Pi.add_apply, ih]
    have hconst : (fun M : ℕ ↦
        (∑ m ∈ Finset.range (M + 1), ((κA ∘ₖ (κAc ^ m)) ∘ₘ πA) B) +
          ((κA ∘ₖ (κAc ^ M)) ∘ₘ πAc) B) = fun _ ↦ πA B := by
      funext M
      have hM := congrArg (fun μ : Measure Z ↦ μ B) (hexpand M)
      simpa only [FunLike.coe_add, Pi.add_apply, hsum_apply (M + 1)] using hM.symm
    rw [hconst] at hlim2
    exact tendsto_nhds_unique hlim2 tendsto_const_nhds
  refine ⟨isProbabilityMeasure_condProbMeasure hA_pos, ?_⟩
  rw [Kernel.Invariant, condProbMeasure_def,
    Measure.bind_smul _ _ (returnKernel κ hA).measurable.aemeasurable, hπA_inv]

/-- **Kac's invariance theorem for the watched chain (`L = 1`)**. -/
theorem invariant_returnKernel {Z : Type*} [MeasurableSpace Z] {κ : Kernel Z Z}
    [IsMarkovKernel κ] {π : Measure Z} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {A : Set Z} (hA : MeasurableSet A) (hA_pos : 0 < π.real A)
    {δ : ℝ} (hδ : 0 < δ) (hA_lb : ∀ z : Z, ENNReal.ofReal δ ≤ κ z A) :
    IsProbabilityMeasure (condProbMeasure π A) ∧
      (returnKernel κ hA).Invariant (condProbMeasure π A) :=
  invariant_returnKernel_of_pow hπ hA hA_pos zero_lt_one hδ
    (by simpa only [pow_one] using hA_lb)

private lemma ennreal_tsum_eq_zero_add (f : ℕ → ℝ≥0∞) :
    ∑' m : ℕ, f m = f 0 + ∑' m : ℕ, f (m + 1) := by
  have h1 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), f m)
      atTop (𝓝 (∑' m : ℕ, f m)) :=
    (CompleteLattice.summable.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun N : ℕ ↦ f 0 + ∑ m ∈ Finset.range N, f (m + 1))
      atTop (𝓝 (f 0 + ∑' m : ℕ, f (m + 1))) :=
    tendsto_const_nhds.add CompleteLattice.summable.hasSum.tendsto_sum_nat
  have heq : (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), f m) =
      fun N ↦ f 0 + ∑ m ∈ Finset.range N, f (m + 1) := by
    funext N; rw [Finset.sum_range_succ', add_comm]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- First-step renewal decomposition of `returnKernel κ hA`:
`returnKernel κ hA = κ.restrict hA + (returnKernel κ hA) ∘ₖ (κ.restrict hA.compl)`. -/
theorem returnKernel_eq_restrict_add_comp {Z : Type*} [MeasurableSpace Z] (κ : Kernel Z Z)
    {A : Set Z} (hA : MeasurableSet A) :
    returnKernel κ hA =
      κ.restrict hA + (returnKernel κ hA) ∘ₖ (κ.restrict hA.compl) := by
  ext z B hB
  nth_rw 1 [returnKernel_def]
  rw [Kernel.sum_apply, Measure.sum_apply _ hB, add_apply, add_apply, ennreal_tsum_eq_zero_add]
  have h0 : (((κ.restrict hA) ∘ₖ ((κ.restrict hA.compl) ^ 0)) z) B = κ.restrict hA z B := by
    rw [pow_zero, Kernel.one_def, Kernel.comp_id]
  have hsucc : (∑' m : ℕ, (((κ.restrict hA) ∘ₖ ((κ.restrict hA.compl) ^ (m + 1))) z) B) =
      (((returnKernel κ hA) ∘ₖ κ.restrict hA.compl) z) B := by
    rw [returnKernel_def, Kernel.comp_apply' _ _ z hB]
    have hsum_y : ∀ y : Z,
        Kernel.sum (fun m : ℕ ↦ (κ.restrict hA) ∘ₖ ((κ.restrict hA.compl) ^ m)) y B =
          ∑' m : ℕ, (((κ.restrict hA) ∘ₖ ((κ.restrict hA.compl) ^ m)) y) B := fun y ↦ by
      rw [Kernel.sum_apply, Measure.sum_apply _ hB]
    simp_rw [hsum_y]
    rw [lintegral_tsum (fun m ↦ (Kernel.measurable_coe _ hB).aemeasurable)]
    refine tsum_congr fun m ↦ ?_
    have hpow : (κ.restrict hA.compl ^ (m + 1) : Kernel Z Z) =
        (κ.restrict hA.compl ^ m) ∘ₖ κ.restrict hA.compl := by
      simpa only [pow_one] using Kernel.pow_add (κ.restrict hA.compl) m 1
    rw [hpow, ← Kernel.comp_assoc, Kernel.comp_apply' _ _ z hB]
  rw [h0, hsucc]

/-- `returnKernel κ hA y` depends only on the one-step transition distribution `κ y`. -/
theorem returnKernel_eq_of_kernel_eq {Z : Type*} [MeasurableSpace Z] {κ : Kernel Z Z}
    {A : Set Z} (hA : MeasurableSet A) {y z : Z} (hκ : κ y = κ z) :
    returnKernel κ hA y = returnKernel κ hA z := by
  ext B hB
  rw [returnKernel_eq_restrict_add_comp κ hA, add_apply, add_apply, add_apply, add_apply,
    Kernel.restrict_apply' κ hA y hB, Kernel.restrict_apply' κ hA z hB, hκ,
    Kernel.comp_apply' _ _ y hB, Kernel.comp_apply' _ _ z hB,
    Kernel.restrict_apply κ hA.compl y, Kernel.restrict_apply κ hA.compl z, hκ]

/-- Fibre lower bound on `returnKernel κ hA z E` via one intermediate visit in `F ∩ Aᶜ`. -/
theorem returnKernel_measure_ge_of_fibre_ge {Z : Type*} [MeasurableSpace Z] (κ : Kernel Z Z)
    {A E F : Set Z} (hA : MeasurableSet A) (hE : MeasurableSet E) (hF : MeasurableSet F)
    {c : ℝ≥0∞} (hc : ∀ y ∈ F ∩ Aᶜ, c ≤ κ y (E ∩ A)) (z : Z) :
    c * κ z (F ∩ Aᶜ) ≤ returnKernel κ hA z E := by
  rw [returnKernel_eq_restrict_add_comp κ hA, add_apply, add_apply]
  refine le_trans ?_ le_add_self
  rw [Kernel.comp_apply' _ _ z hE, Kernel.restrict_apply κ hA.compl z]
  have h1 : c * κ z (F ∩ Aᶜ) =
      ∫⁻ _y in F ∩ Aᶜ, c ∂((κ z).restrict Aᶜ) := by
    rw [setLIntegral_const, Measure.restrict_apply (hF.inter hA.compl),
      Set.inter_assoc, Set.inter_self]
  rw [h1]
  calc ∫⁻ _y in F ∩ Aᶜ, c ∂((κ z).restrict Aᶜ)
      ≤ ∫⁻ y in F ∩ Aᶜ, returnKernel κ hA y E ∂((κ z).restrict Aᶜ) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem (hF.inter hA.compl)] with y hy
        calc c ≤ κ y (E ∩ A) := hc y hy
          _ = κ.restrict hA y E := (Kernel.restrict_apply' κ hA y hE).symm
          _ ≤ returnKernel κ hA y E := by
              rw [returnKernel_eq_restrict_add_comp κ hA, add_apply, add_apply]
              exact le_self_add
    _ ≤ ∫⁻ y, returnKernel κ hA y E ∂((κ z).restrict Aᶜ) := setLIntegral_le_lintegral _ _

/-- **Bottleneck two-step Doeblin minorization transfer**: if `κ` collapses every `y ∈ E` to
the same distribution `κ z*`, hits `E` with uniform one-step probability at least `ε₀ > 0`, and
`returnKernel κ hA z* E ≥ p_self > 0`, then `(returnKernel κ hA) ^ 2` is Doeblin minorized by
`((ε₀ / 2) * p_self) • returnKernel κ hA z*`. -/
theorem isDoeblinMinorized_returnKernel_sq_of_fibre {Z : Type*} [MeasurableSpace Z]
    {κ : Kernel Z Z} {A E : Set Z} (hA : MeasurableSet A) (hE : MeasurableSet E)
    [IsMarkovKernel (returnKernel κ hA)] {zStar : Z}
    (hconst : ∀ y ∈ E, κ y = κ zStar) {ε₀ p_self : ℝ} (hε₀ : 0 < ε₀) (hp : 0 < p_self)
    (hhitE : ∀ z : Z, ENNReal.ofReal ε₀ ≤ κ z E)
    (hself : ENNReal.ofReal p_self ≤ returnKernel κ hA zStar E) :
    IsDoeblinMinorized ((returnKernel κ hA) ^ 2) ((ε₀ / 2) * p_self)
      (returnKernel κ hA zStar) := by
  let κRet := returnKernel κ hA
  have hp_le_one : p_self ≤ 1 :=
    ENNReal.ofReal_le_one.mp (hself.trans (prob_le_one (μ := κRet zStar)))
  have hstep1 : ∀ z : Z, ENNReal.ofReal ((ε₀ / 2) * p_self) ≤ κRet z E := by
    intro z
    have hsplit : κ z E = κ.restrict hA z E + κ.restrict hA.compl z E := by
      rw [Kernel.restrict_apply' κ hA z hE, Kernel.restrict_apply' κ hA.compl z hE,
        ← measure_union (Set.disjoint_iff_inter_eq_empty.mpr (by ext y; simp; tauto))
          (hE.inter hA.compl)]
      congr 1; ext y; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
    have hhalf : ENNReal.ofReal (ε₀ / 2) + ENNReal.ofReal (ε₀ / 2) ≤
        κ.restrict hA z E + κ.restrict hA.compl z E := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ← hsplit]
      exact hhitE z
    have hcases : ENNReal.ofReal (ε₀ / 2) ≤ κ.restrict hA z E ∨
        ENNReal.ofReal (ε₀ / 2) ≤ κ.restrict hA.compl z E := by
      by_contra hnot
      push Not at hnot
      exact absurd hhalf (not_le.mpr (ENNReal.add_lt_add hnot.1 hnot.2))
    dsimp only [κRet]
    rw [returnKernel_eq_restrict_add_comp κ hA, add_apply, add_apply]
    rcases hcases with h1 | h2
    · refine le_trans ?_ (le_self_add.trans' le_rfl)
      have hle : (ε₀ / 2) * p_self ≤ ε₀ / 2 :=
        mul_le_of_le_one_right (by positivity) hp_le_one
      exact (ENNReal.ofReal_le_ofReal hle).trans h1
    · refine le_trans ?_ le_add_self
      rw [Kernel.comp_apply' _ _ z hE]
      calc ENNReal.ofReal ((ε₀ / 2) * p_self)
          = ENNReal.ofReal p_self * ENNReal.ofReal (ε₀ / 2) := by
            rw [ENNReal.ofReal_mul (by positivity), mul_comm]
        _ ≤ ENNReal.ofReal p_self * κ.restrict hA.compl z E := by gcongr
        _ = ∫⁻ _y in E, ENNReal.ofReal p_self ∂(κ.restrict hA.compl z) := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ y in E, κRet y E ∂(κ.restrict hA.compl z) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem hE] with y hy
            rwa [returnKernel_eq_of_kernel_eq hA (hconst y hy)]
        _ ≤ ∫⁻ y, κRet y E ∂(κ.restrict hA.compl z) :=
            setLIntegral_le_lintegral _ _
  refine isDoeblinMinorized_iff.mpr ⟨by positivity, inferInstance, fun z B hB ↦ ?_⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, Kernel.pow_add, pow_one]
  rw [Kernel.comp_apply' _ _ z hB]
  calc ENNReal.ofReal ((ε₀ / 2) * p_self) * κRet zStar B
      ≤ κRet z E * κRet zStar B := by gcongr; exact hstep1 z
    _ = ∫⁻ _y in E, κRet zStar B ∂(κRet z) := by rw [setLIntegral_const, mul_comm]
    _ = ∫⁻ y in E, κRet y B ∂(κRet z) := by
        refine setLIntegral_congr_fun hE fun y hy ↦ ?_
        rw [returnKernel_eq_of_kernel_eq hA (hconst y hy)]
    _ ≤ ∫⁻ y, κRet y B ∂(κRet z) := setLIntegral_le_lintegral _ _

/-- Exponential total-variation mixing rate for any `n₀`-step Doeblin minorized Markov kernel
(`tvDist ((κ ^ k) z) π ≤ 4 * ρ ^ k` with `0 ≤ ρ < 1`), handling `ε = 1` without case split via
`r := max (1 - ε) (1 / 2)`. -/
theorem tvDist_pow_le_of_doeblin_pow {Z : Type*} [MeasurableSpace Z] {κ : Kernel Z Z}
    [IsMarkovKernel κ] {n₀ : ℕ} (hn₀ : 0 < n₀) {ε : ℝ} (hε : 0 < ε)
    {ν π : Measure Z} [IsProbabilityMeasure π]
    (hD : IsDoeblinMinorized (κ ^ n₀) ε ν) (hπ : κ.Invariant π) :
    ∃ (K_erg ρ : ℝ), 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (k : ℕ) (z : Z), tvDist ((κ ^ k) z) π ≤ K_erg * ρ ^ k := by
  have : Nonempty Z := nonempty_of_isProbabilityMeasure π
  let r : ℝ := max (1 - ε) (1 / 2 : ℝ)
  let ρ : ℝ := r ^ (1 / (n₀ : ℝ))
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr_lt : r < 1 := max_lt (sub_lt_self 1 hε) (by norm_num)
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hr_pos.le _
  have hρ1 : ρ < 1 := Real.rpow_lt_one hr_pos.le hr_lt (by positivity)
  refine ⟨4, ρ, hρ0, hρ1, fun k z ↦ ?_⟩
  have hdiv := hD.tvDist_div_two_pow_comp_invariant_le_of_pow (μ := Measure.dirac z) hπ k
  have hcomp : ((κ ^ k : Kernel Z Z) ∘ₘ Measure.dirac z) = (κ ^ k) z :=
    Measure.dirac_bind (κ ^ k).measurable z
  rw [hcomp] at hdiv
  have hpow_le : (1 - ε) ^ (k / n₀) ≤ r ^ (k / n₀) :=
    pow_le_pow_left₀ (sub_nonneg.mpr hD.eps_le_one) (le_max_left _ _) _
  have hrpow_le : r ^ (k / n₀) ≤ 2 * ρ ^ k := by
    have heq_nat : r ^ (k / n₀) = r ^ ((k / n₀ : ℕ) : ℝ) := (Real.rpow_natCast r (k / n₀)).symm
    have hexp_ge : (k : ℝ) / (n₀ : ℝ) - 1 ≤ ((k / n₀ : ℕ) : ℝ) := by
      have hkn : k < (k / n₀ + 1) * n₀ := by
        rw [Nat.add_mul, one_mul]
        have := Nat.div_add_mod' k n₀
        have := Nat.mod_lt k hn₀
        omega
      have hknR : (k : ℝ) < ((k / n₀ : ℕ) + 1) * (n₀ : ℝ) := by exact_mod_cast hkn
      have hn0_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
      linarith [(div_lt_iff₀ hn0_pos).mpr hknR]
    have h1 : r ^ ((k / n₀ : ℕ) : ℝ) ≤ r ^ ((k : ℝ) / (n₀ : ℝ) - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt.le hexp_ge
    have h2 : r ^ ((k : ℝ) / (n₀ : ℝ) - 1) = r⁻¹ * ρ ^ k := by
      rw [Real.rpow_sub hr_pos, Real.rpow_one, div_eq_mul_inv, mul_comm]
      congr 1
      rw [← Real.rpow_natCast ρ k]
      dsimp only [ρ]
      rw [← Real.rpow_mul hr_pos.le, mul_comm, div_eq_mul_inv, one_div]
    have hinv_le : r⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hr_pos]
      linarith [le_max_right (1 - ε) (1 / 2 : ℝ)]
    have hmul := mul_le_mul_of_nonneg_right hinv_le (pow_nonneg hρ0 k)
    linarith [heq_nat, h1, h2, hmul]
  linarith [hdiv, hpow_le, hrpow_le]

/-- **Doeblin minorization transfer to `returnKernel` (`L = 1`)**. -/
theorem isDoeblinMinorized_returnKernel {Z : Type*} [MeasurableSpace Z] {κ : Kernel Z Z}
    {ε : ℝ} {ν : Measure Z} (hD : IsDoeblinMinorized κ ε ν) (hε : 0 < ε)
    {A : Set Z} (hA : MeasurableSet A) (hA_pos : 0 < ν.real A) :
    IsDoeblinMinorized (returnKernel κ hA) (ε * ν.real A) (condProbMeasure ν A) := by
  have : IsProbabilityMeasure ν := hD.isProbabilityMeasure
  have hcond_prob : IsProbabilityMeasure (condProbMeasure ν A) :=
    isProbabilityMeasure_condProbMeasure hA_pos
  refine isDoeblinMinorized_iff.mpr ⟨mul_nonneg hε.le hA_pos.le, hcond_prob, fun z B hB ↦ ?_⟩
  have hne0 : ν A ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hA_pos
  have hprod_eq : ENNReal.ofReal (ε * ν.real A) * condProbMeasure ν A B =
      ENNReal.ofReal ε * ν (B ∩ A) := by
    rw [ENNReal.ofReal_mul hε.le, Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν A),
      condProbMeasure_def, smul_apply, Measure.restrict_apply hB, smul_eq_mul, mul_assoc,
      ← mul_assoc (ν A) (ν A)⁻¹, ENNReal.mul_inv_cancel hne0 (measure_ne_top ν A), one_mul]
  rw [hprod_eq, returnKernel_def, Kernel.sum_apply, Measure.sum_apply _ hB]
  calc ENNReal.ofReal ε * ν (B ∩ A)
      ≤ κ z (B ∩ A) := hD.le_apply z (hB.inter hA)
    _ = (((κ.restrict hA) ∘ₖ ((κ.restrict hA.compl) ^ 0)) z) B := by
        simp [Kernel.one_def, Kernel.restrict_apply' κ hA z hB]
    _ ≤ ∑' m : ℕ, (((κ.restrict hA) ∘ₖ ((κ.restrict hA.compl) ^ m)) z) B :=
        le_tsum (fun m : ℕ ↦ (((κ.restrict hA) ∘ₖ ((κ.restrict hA.compl) ^ m)) z) B) 0

/-- **Uniform geometric ergodicity of the watched chain `returnKernel` (`L = 1`)**. -/
theorem tvDist_pow_returnKernel_le {Z : Type*} [MeasurableSpace Z] {κ : Kernel Z Z}
    [IsMarkovKernel κ] {ε : ℝ} {ν π : Measure Z} [IsProbabilityMeasure π]
    (hD : IsDoeblinMinorized κ ε ν) (hε : 0 < ε) (hπ : κ.Invariant π)
    {A : Set Z} (hA : MeasurableSet A) (hA_pos : 0 < ν.real A) :
    let κRet := returnKernel κ hA
    let πCond := condProbMeasure π A
    IsMarkovKernel κRet ∧ IsProbabilityMeasure πCond ∧ κRet.Invariant πCond ∧
      0 ≤ 1 - ε * ν.real A ∧ 1 - ε * ν.real A < 1 ∧
      ∀ (k : ℕ) (z : Z), tvDist ((κRet ^ k) z) πCond ≤ 2 * (1 - ε * ν.real A) ^ k := by
  intro κRet πCond
  have : Nonempty Z := nonempty_of_isProbabilityMeasure π
  have : IsProbabilityMeasure ν := hD.isProbabilityMeasure
  have hδ_pos : 0 < ε * ν.real A := mul_pos hε hA_pos
  have hA_lb : ∀ z : Z, ENNReal.ofReal (ε * ν.real A) ≤ κ z A := fun z ↦ by
    rw [ENNReal.ofReal_mul hε.le, Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν A)]
    exact hD.le_apply z hA
  have hπA_pos : 0 < π.real A := by
    have h1 : ENNReal.ofReal (ε * ν.real A) ≤ π A := by
      rw [← hπ.def, Measure.bind_apply hA (Kernel.aemeasurable _)]
      calc ENNReal.ofReal (ε * ν.real A)
          = ∫⁻ _z, ENNReal.ofReal (ε * ν.real A) ∂π := by simp
        _ ≤ ∫⁻ z, κ z A ∂π := lintegral_mono hA_lb
    rw [Measure.real]
    exact ENNReal.toReal_pos ((ENNReal.ofReal_pos.mpr hδ_pos).trans_le h1).ne'
      (measure_ne_top π A)
  have : IsMarkovKernel κRet := isMarkovKernel_returnKernel hA hδ_pos hA_lb
  obtain ⟨hprob_cond, hinv_ret⟩ := invariant_returnKernel hπ hA hπA_pos hδ_pos hA_lb
  have : IsProbabilityMeasure πCond := hprob_cond
  have hinv : κRet.Invariant πCond := hinv_ret
  have hD_ret : IsDoeblinMinorized κRet (ε * ν.real A) (condProbMeasure ν A) :=
    isDoeblinMinorized_returnKernel hD hε hA hA_pos
  refine ⟨‹_›, ‹_›, hinv, sub_nonneg.mpr hD_ret.eps_le_one, sub_lt_self 1 hδ_pos, fun k z ↦ ?_⟩
  have hcomp : (κRet ^ k) z = (κRet ^ k : Kernel Z Z) ∘ₘ Measure.dirac z :=
    (Measure.dirac_bind (κRet ^ k).measurable z).symm
  rw [hcomp, ← hinv.pow_comp k]
  exact hD_ret.tvDist_pow_comp_le k

/-- The `k`-th visit time (`ℕ`-valued, defaulting to `0` if missing) of `Z_proc` to a target
set `A : Set Z`, backed by `TauCeti.Probability.successiveVisit`. -/
def visitTimeSet {Ω Z : Type*} (Z_proc : ℕ → Ω → Z) (A : Set Z) (k : ℕ) (ω : Ω) : ℕ :=
  (successiveVisit
    (fun t ω' ↦ @decide (Z_proc t ω' ∈ A) (Classical.propDecidable _)) true k ω).untopD 0

/-- Unfolding formula for `visitTimeSet`. -/
lemma visitTimeSet_def {Ω Z : Type*} (Z_proc : ℕ → Ω → Z) (A : Set Z) (k : ℕ) (ω : Ω) :
    visitTimeSet Z_proc A k ω =
      (successiveVisit
        (fun t ω' ↦ @decide (Z_proc t ω' ∈ A) (Classical.propDecidable _)) true k ω).untopD 0 :=
  (rfl)

/-- Deterministic-on-visits asynchronous step size `α_t = β(N_t)` on `{Z_t ∈ A}` and `0`
outside `{Z_t ∈ A}`, so at the `k`-th visit `visitTimeSet Z_proc A k ω` one has
`visitStepSize Z_proc A β (visitTimeSet Z_proc A k ω) ω = β k`. -/
def visitStepSize {Ω Z : Type*} (Z_proc : ℕ → Ω → Z) (A : Set Z) (β : ℕ → ℝ) (t : ℕ)
    (ω : Ω) : ℝ :=
  @ite ℝ (Z_proc t ω ∈ A) (Classical.propDecidable _)
    (β (visitCount (fun i ↦ @decide (Z_proc i ω ∈ A) (Classical.propDecidable _)) true t)) 0

/-- Unfolding formula for `visitStepSize`. -/
lemma visitStepSize_def {Ω Z : Type*} (Z_proc : ℕ → Ω → Z) (A : Set Z) (β : ℕ → ℝ) (t : ℕ)
    (ω : Ω) :
    visitStepSize Z_proc A β t ω =
      @ite ℝ (Z_proc t ω ∈ A) (Classical.propDecidable _)
        (β (visitCount (fun i ↦ @decide (Z_proc i ω ∈ A) (Classical.propDecidable _)) true t))
        0 :=
  (rfl)

private lemma measurable_decide_mem {Z : Type*} [MeasurableSpace Z] {A : Set Z}
    (hA : MeasurableSet A) :
    Measurable (fun z : Z ↦ @decide (z ∈ A) (Classical.propDecidable _)) := by
  classical
  intro S _
  by_cases ht : true ∈ S <;> by_cases hf : false ∈ S
  · have hS : S = Set.univ := by ext b; cases b <;> simp [ht, hf]
    rw [hS]; exact MeasurableSet.univ
  · have hpre : (fun z : Z ↦ @decide (z ∈ A) (Classical.propDecidable _)) ⁻¹' S = A := by
      ext z; by_cases hz : z ∈ A <;> simp [hz, ht, hf]
    rwa [hpre]
  · have hpre : (fun z : Z ↦ @decide (z ∈ A) (Classical.propDecidable _)) ⁻¹' S = Aᶜ := by
      ext z; by_cases hz : z ∈ A <;> simp [hz, ht, hf]
    rw [hpre]; exact hA.compl
  · have hpre : (fun z : Z ↦ @decide (z ∈ A) (Classical.propDecidable _)) ⁻¹' S = ∅ := by
      ext z; by_cases hz : z ∈ A <;> simp [hz, ht, hf]
    simp [hpre]

lemma visitTimeSet_strictMono {Ω Z : Type*} {Z_proc : ℕ → Ω → Z} {A : Set Z} {ω : Ω}
    (hfin : ∀ k,
      successiveVisit
        (fun t ω' ↦ @decide (Z_proc t ω' ∈ A) (Classical.propDecidable _)) true k ω ≠ ⊤) :
    StrictMono (fun k ↦ visitTimeSet Z_proc A k ω) := by
  classical
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (hfin k)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (hfin (k + 1))
  have hlt := successiveVisit_lt_succ
    (X := fun t ω' ↦ @decide (Z_proc t ω' ∈ A) (Classical.propDecidable _))
    (a := true) (k := k) (ω := ω) (hfin k)
  rw [← hm, ← hn, WithTop.coe_lt_coe] at hlt
  simpa only [visitTimeSet_def, ← hm, ← hn, WithTop.untopD_coe] using hlt

lemma mem_of_visitTimeSet {Ω Z : Type*} {Z_proc : ℕ → Ω → Z} {A : Set Z} {ω : Ω} {k : ℕ}
    (hfin :
      successiveVisit
        (fun t ω' ↦ @decide (Z_proc t ω' ∈ A) (Classical.propDecidable _)) true k ω ≠ ⊤) :
    Z_proc (visitTimeSet Z_proc A k ω) ω ∈ A := by
  classical
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hcoe := successiveVisit_eq_coe_iff.mp hn.symm
  have hdec : @decide (Z_proc n ω ∈ A) (Classical.propDecidable _) = true := hcoe.1
  simpa only [visitTimeSet_def, ← hn, WithTop.untopD_coe] using of_decide_eq_true hdec

lemma visitStepSize_visitTimeSet {Ω Z : Type*} {Z_proc : ℕ → Ω → Z} {A : Set Z} (β : ℕ → ℝ)
    {ω : Ω} {k : ℕ}
    (hfin :
      successiveVisit
        (fun t ω' ↦ @decide (Z_proc t ω' ∈ A) (Classical.propDecidable _)) true k ω ≠ ⊤) :
    visitStepSize Z_proc A β (visitTimeSet Z_proc A k ω) ω = β k := by
  classical
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
  obtain ⟨hdec, hcnt⟩ := successiveVisit_eq_coe_iff.mp hn.symm
  have hmem : Z_proc n ω ∈ A := of_decide_eq_true hdec
  dsimp only [visitTimeSet, visitStepSize]
  rw [← hn, WithTop.untopD_coe, ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot]
  exact congrArg β hcnt

lemma visitStepSize_eq_zero_of_notMem_range {Ω Z : Type*} {Z_proc : ℕ → Ω → Z} {A : Set Z}
    (β : ℕ → ℝ) {ω : Ω} {t : ℕ}
    (ht : t ∉ Set.range (fun k ↦ visitTimeSet Z_proc A k ω)) :
    visitStepSize Z_proc A β t ω = 0 := by
  classical
  rw [visitStepSize_def]
  split_ifs with hmem
  · refine absurd ⟨visitCount (fun i ↦ decide (Z_proc i ω ∈ A)) true t, ?_⟩ ht
    have hcoe : successiveVisit (fun i ω' ↦ decide (Z_proc i ω' ∈ A)) true
        (visitCount (fun i ↦ decide (Z_proc i ω ∈ A)) true t) ω = t :=
      successiveVisit_eq_coe_iff.mpr ⟨decide_eq_true hmem, rfl⟩
    dsimp only [visitTimeSet]
    rw [hcoe]
    rfl
  · rfl

private lemma markovChainLaw_restrict_avoid_map_eval {Z : Type*} [MeasurableSpace Z]
    (ν : Measure Z) [IsFiniteMeasure ν] (κ : Kernel Z Z) [IsMarkovKernel κ]
    {A : Set Z} (hA : MeasurableSet A) (M : ℕ) :
    ((markovChainLaw ν κ).restrict {x : ℕ → Z | ∀ i < M + 1, x i ∉ A}).map (fun x ↦ x M) =
      ((κ.restrict hA.compl) ^ M) ∘ₘ (ν.restrict Aᶜ) := by
  induction M with
  | zero =>
    ext B hB
    have hev : {x : ℕ → Z | ∀ i < 1, x i ∉ A} = (fun x ↦ x 0) ⁻¹' Aᶜ := by
      ext x; simp
    rw [Measure.map_apply (measurable_pi_apply 0) hB,
      Measure.restrict_apply ((measurable_pi_apply 0) hB), hev, ← Set.preimage_inter,
      ← Measure.map_apply (measurable_pi_apply 0) (hB.inter hA.compl),
      markovChainLaw_map_eval_zero, pow_zero, Kernel.one_def, Measure.id_comp,
      Measure.restrict_apply hB]
  | succ M ih =>
    ext B hB
    let E_M : Set (ℕ → Z) := {x : ℕ → Z | ∀ i < M + 1, x i ∉ A}
    have hE_M_pi : MeasurableSet[Filtration.piLE M] E_M := by
      have heq : E_M = ⋂ i : Fin (M + 1), (fun x : ℕ → Z ↦ x i.1) ⁻¹' Aᶜ := by
        ext x
        simp only [E_M, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
        exact ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩
      rw [heq]
      refine MeasurableSet.iInter fun i ↦ ?_
      exact (Filtration.adapted_piLE.measurable_le (Nat.le_of_lt_succ i.2)) hA.compl
    have hev : {x : ℕ → Z | ∀ i < M + 2, x i ∉ A} = E_M ∩ (fun x ↦ x (M + 1)) ⁻¹' Aᶜ := by
      ext x
      simp only [E_M, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff]
      refine ⟨fun h ↦ ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h (M + 1) (Nat.lt_succ_self _)⟩,
        fun ⟨h1, h2⟩ i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · exact h1 i hi'
      · exact h2
    have hpow : (κ.restrict hA.compl ^ (M + 1) : Kernel Z Z) =
        κ.restrict hA.compl ∘ₖ (κ.restrict hA.compl ^ M) := by
      simpa only [Nat.add_comm M 1, pow_one] using Kernel.pow_add (κ.restrict hA.compl) 1 M
    rw [Measure.map_apply (measurable_pi_apply (M + 1)) hB,
      Measure.restrict_apply ((measurable_pi_apply (M + 1)) hB), hev,
      show (fun x : ℕ → Z ↦ x (M + 1)) ⁻¹' B ∩ (E_M ∩ (fun x ↦ x (M + 1)) ⁻¹' Aᶜ) =
        E_M ∩ (fun x ↦ x (M + 1)) ⁻¹' (B ∩ Aᶜ) by ext x; simp; tauto,
      Measure.markovChainLaw_inter_preimage_eval_succ ν κ M hE_M_pi (hB.inter hA.compl)]
    have hcongr : ∀ x : ℕ → Z, κ (x M) (B ∩ Aᶜ) = κ.restrict hA.compl (x M) B := fun x ↦ by
      rw [Kernel.restrict_apply' κ hA.compl (x M) hB]
    simp_rw [hcongr]
    rw [← lintegral_map (Kernel.measurable_coe _ hB) (measurable_pi_apply M), ih,
      ← Measure.bind_apply hB (Kernel.aemeasurable _), Measure.comp_assoc, hpow]

private lemma ae_ne_top_tau_zero_of_pow {Z : Type*} [MeasurableSpace Z]
    (ν : Measure Z) [IsFiniteMeasure ν] {κ : Kernel Z Z} [IsMarkovKernel κ]
    {A : Set Z} (hA : MeasurableSet A) {L : ℕ} (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ)
    (hA_lb : ∀ z : Z, ENNReal.ofReal δ ≤ ((κ ^ L) z) A) :
    ∀ᵐ x ∂markovChainLaw ν κ,
      successiveVisit (fun t (x' : ℕ → Z) ↦ @decide (x' t ∈ A) (Classical.propDecidable _))
        true 0 x ≠ ⊤ := by
  classical
  have hsub : ∀ M : ℕ,
      {x : ℕ → Z |
        successiveVisit (fun t x' ↦ @decide (x' t ∈ A) (Classical.propDecidable _)) true 0 x =
          ⊤} ⊆
        {x : ℕ → Z | ∀ i < M + 1, x i ∉ A} := by
    intro M x hx i hi hmem
    have hne : ∃ j, @decide (x j ∈ A) (Classical.propDecidable _) = true :=
      ⟨i, decide_eq_true hmem⟩
    let n := Nat.find hne
    have hn_t : @decide (x n ∈ A) (Classical.propDecidable _) = true := Nat.find_spec hne
    have hn_min : ∀ j < n, @decide (x j ∈ A) (Classical.propDecidable _) ≠ true :=
      fun j hj ↦ Nat.find_min hne hj
    have hvc : visitCount (fun j ↦ @decide (x j ∈ A) (Classical.propDecidable _)) true n = 0 :=
      visitCount_eq_zero_of_forall_ne hn_min
    have hnot_top :
        successiveVisit (fun t x' ↦ @decide (x' t ∈ A) (Classical.propDecidable _)) true 0 x ≠
          ⊤ := by
      rw [ne_eq, successiveVisit_eq_top_iff]
      push Not
      exact ⟨n, hn_t, hvc⟩
    exact hnot_top hx
  have hle : ∀ M : ℕ,
      markovChainLaw ν κ
          {x : ℕ → Z |
            successiveVisit (fun t x' ↦ @decide (x' t ∈ A) (Classical.propDecidable _))
              true 0 x = ⊤} ≤
        ENNReal.ofReal (1 - δ) ^ (M / L) * ν Aᶜ := by
    intro M
    calc markovChainLaw ν κ
          {x : ℕ → Z |
            successiveVisit (fun t x' ↦ @decide (x' t ∈ A) (Classical.propDecidable _))
              true 0 x = ⊤}
        ≤ markovChainLaw ν κ {x : ℕ → Z | ∀ i < M + 1, x i ∉ A} :=
          measure_mono (hsub M)
      _ = (((markovChainLaw ν κ).restrict {x : ℕ → Z | ∀ i < M + 1, x i ∉ A}).map
            (fun x ↦ x M)) Set.univ := by
          rw [Measure.map_apply (measurable_pi_apply M) MeasurableSet.univ, Set.preimage_univ,
            Measure.restrict_apply_univ]
      _ = (((κ.restrict hA.compl) ^ M) ∘ₘ (ν.restrict Aᶜ)) Set.univ := by
          rw [markovChainLaw_restrict_avoid_map_eval ν κ hA M]
      _ = ∫⁻ z, ((κ.restrict hA.compl ^ M) z) Set.univ ∂(ν.restrict Aᶜ) :=
          Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)
      _ ≤ ∫⁻ _z, ENNReal.ofReal (1 - δ) ^ (M / L) ∂(ν.restrict Aᶜ) :=
          lintegral_mono (avoid_pow_univ_le_of_pow hA hL hδ.le hA_lb M)
      _ = ENNReal.ofReal (1 - δ) ^ (M / L) * ν Aᶜ := by
          rw [lintegral_const, Measure.restrict_apply_univ]
  have hzero : markovChainLaw ν κ
      {x : ℕ → Z |
        successiveVisit (fun t x' ↦ @decide (x' t ∈ A) (Classical.propDecidable _))
          true 0 x = ⊤} = 0 := by
    by_cases hemp : IsEmpty Z
    · have : IsEmpty (ℕ → Z) := ⟨fun x ↦ hemp.false (x 0)⟩
      have hset : {x : ℕ → Z |
            successiveVisit (fun t x' ↦ @decide (x' t ∈ A) (Classical.propDecidable _))
              true 0 x = ⊤} = ∅ := Set.eq_empty_of_isEmpty _
      rw [hset, measure_empty]
    have : Nonempty Z := not_isEmpty_iff.mp hemp
    obtain ⟨z₀⟩ := ‹Nonempty Z›
    have hδ1 : δ ≤ 1 := ENNReal.ofReal_le_one.mp ((hA_lb z₀).trans (prob_le_one (μ := (κ ^ L) z₀)))
    have hr := tendsto_ofReal_one_sub_pow_div_zero hL hδ hδ1
    have hmul0 : Tendsto (fun M : ℕ ↦ ENNReal.ofReal (1 - δ) ^ (M / L) * ν Aᶜ) atTop (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const hr (Or.inr (measure_ne_top ν Aᶜ))
    exact le_antisymm (ge_of_tendsto hmul0 (Eventually.of_forall hle)) bot_le
  exact ae_iff.mpr (by simpa only [ne_eq, not_not] using hzero)

private lemma map_stoppedValue_zero_eq {Z : Type*} [MeasurableSpace Z]
    (ν : Measure Z) [IsFiniteMeasure ν] {κ : Kernel Z Z} [IsMarkovKernel κ]
    {A : Set Z} (hA : MeasurableSet A) {L : ℕ} (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ)
    (hA_lb : ∀ z : Z, ENNReal.ofReal δ ≤ ((κ ^ L) z) A) :
    let τ₀ : (ℕ → Z) → WithTop ℕ :=
      successiveVisit (fun t (x' : ℕ → Z) ↦ @decide (x' t ∈ A) (Classical.propDecidable _)) true 0
    (markovChainLaw ν κ).map (stoppedValue (fun n (x : ℕ → Z) ↦ x n) τ₀) =
      ν.restrict A + (returnKernel κ hA) ∘ₘ (ν.restrict Aᶜ) := by
  classical
  intro τ₀
  let Y_can : ℕ → (ℕ → Z) → Bool := fun t x ↦ @decide (x t ∈ A) (Classical.propDecidable _)
  have hY_adap : Adapted Filtration.piLE Y_can := fun n ↦
    (measurable_decide_mem hA).comp (Filtration.adapted_piLE n)
  have hτ₀ : IsStoppingTime Filtration.piLE τ₀ :=
    hY_adap.isStoppingTime_successiveVisit (measurableSet_singleton true) 0
  have hS₀ : Measurable (stoppedValue (fun n (x : ℕ → Z) ↦ x n) τ₀) :=
    (Filtration.adapted_piLE.measurable_stoppedValue hτ₀).mono hτ₀.measurableSpace_le le_rfl
  have hfin := ae_ne_top_tau_zero_of_pow ν hA hL hδ hA_lb
  have hτ_meas : Measurable τ₀ := hτ₀.measurable'
  have hunion : {x : ℕ → Z | τ₀ x ≠ ⊤} = ⋃ m : ℕ, {x : ℕ → Z | τ₀ x = ↑m} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ne_eq, WithTop.ne_top_iff_exists]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩, fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩⟩
  have hmeas_m : ∀ m : ℕ, MeasurableSet {x : ℕ → Z | τ₀ x = ↑m} := fun m ↦
    (measurableSet_singleton (m : WithTop ℕ)).preimage hτ_meas
  have hdisj : Pairwise fun m n : ℕ ↦
      Disjoint {x : ℕ → Z | τ₀ x = ↑m} {x : ℕ → Z | τ₀ x = ↑n} := fun m n hmn ↦
    Set.disjoint_left.mpr fun x hm hn ↦ hmn (WithTop.coe_inj.mp (hm.symm.trans hn))
  ext B hB
  rw [Measure.map_apply hS₀ hB]
  have hae_eq : markovChainLaw ν κ (stoppedValue (fun n x ↦ x n) τ₀ ⁻¹' B) =
      markovChainLaw ν κ (stoppedValue (fun n x ↦ x n) τ₀ ⁻¹' B ∩ {x | τ₀ x ≠ ⊤}) := by
    rw [Set.inter_comm, Measure.measure_inter_eq_of_ae hfin]
  rw [hae_eq, hunion, Set.inter_iUnion,
    measure_iUnion (fun m n hmn ↦ (hdisj hmn).mono Set.inter_subset_right Set.inter_subset_right)
      (fun m ↦ (hB.preimage hS₀).inter (hmeas_m m)),
    ennreal_tsum_eq_zero_add]
  have h0 : markovChainLaw ν κ (stoppedValue (fun n x ↦ x n) τ₀ ⁻¹' B ∩ {x | τ₀ x = ↑(0 : ℕ)}) =
      ν.restrict A B := by
    have hset0 : {x : ℕ → Z | τ₀ x = ↑(0 : ℕ)} = (fun x ↦ x 0) ⁻¹' A := by
      ext x
      change τ₀ x = (0 : ℕ) ↔ x 0 ∈ A
      rw [successiveVisit_eq_coe_iff, visitCount_zero]; simp
    have hinter0 : stoppedValue (fun n (x : ℕ → Z) ↦ x n) τ₀ ⁻¹' B ∩ {x | τ₀ x = ↑(0 : ℕ)} =
        (fun x ↦ x 0) ⁻¹' (B ∩ A) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨hxB, hx0⟩
        have h0x : x 0 ∈ A := (Set.ext_iff.mp hset0 x).mp hx0
        have hsv : stoppedValue (fun n x ↦ x n) τ₀ x = x 0 := by
          dsimp only [stoppedValue]; rw [hx0]; rfl
        exact ⟨hsv ▸ hxB, h0x⟩
      · rintro ⟨hxB, hxA⟩
        have hx0 : τ₀ x = (0 : ℕ) := (Set.ext_iff.mp hset0 x).mpr hxA
        have hsv : stoppedValue (fun n x ↦ x n) τ₀ x = x 0 := by
          dsimp only [stoppedValue]; rw [hx0]; rfl
        exact ⟨hsv ▸ hxB, hx0⟩
    rw [hinter0, ← Measure.map_apply (measurable_pi_apply 0) (hB.inter hA),
      markovChainLaw_map_eval_zero, Measure.restrict_apply hB]
  have hsucc : ∀ m : ℕ,
      markovChainLaw ν κ
          (stoppedValue (fun n x ↦ x n) τ₀ ⁻¹' B ∩ {x | τ₀ x = ↑(m + 1)}) =
        (((κ.restrict hA) ∘ₖ ((κ.restrict hA.compl) ^ m)) ∘ₘ (ν.restrict Aᶜ)) B := by
    intro m
    let E_m : Set (ℕ → Z) := {x : ℕ → Z | ∀ i < m + 1, x i ∉ A}
    have hE_m_pi : MeasurableSet[Filtration.piLE m] E_m := by
      have heq : E_m = ⋂ i : Fin (m + 1), (fun x : ℕ → Z ↦ x i.1) ⁻¹' Aᶜ := by
        ext x
        simp only [E_m, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
        exact ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩
      rw [heq]
      refine MeasurableSet.iInter fun i ↦ ?_
      exact (Filtration.adapted_piLE.measurable_le (Nat.le_of_lt_succ i.2)) hA.compl
    have hsetm : {x : ℕ → Z | τ₀ x = ↑(m + 1)} = E_m ∩ (fun x ↦ x (m + 1)) ⁻¹' A := by
      ext x
      change τ₀ x = ↑(m + 1) ↔ (∀ i < m + 1, x i ∉ A) ∧ x (m + 1) ∈ A
      rw [successiveVisit_eq_coe_iff, and_comm, decide_eq_true_eq]
      refine and_congr_left fun _ ↦ ?_
      constructor
      · intro hvc i hi hmem
        have hpos : 0 < visitCount (fun i ↦ decide (x i ∈ A)) true (m + 1) :=
          visitCount_pos_iff.mpr ⟨i, hi, decide_eq_true hmem⟩
        omega
      · intro havoid
        exact visitCount_eq_zero_of_forall_ne fun i hi htrue ↦
          havoid i hi (of_decide_eq_true htrue)
    have hinterm : stoppedValue (fun n (x : ℕ → Z) ↦ x n) τ₀ ⁻¹' B ∩ {x | τ₀ x = ↑(m + 1)} =
        E_m ∩ (fun x ↦ x (m + 1)) ⁻¹' (B ∩ A) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨hxB, hxm⟩
        have hmem := (Set.ext_iff.mp hsetm x).mp hxm
        have hsv : stoppedValue (fun n x ↦ x n) τ₀ x = x (m + 1) := by
          dsimp only [stoppedValue]; rw [hxm]; rfl
        exact ⟨hmem.1, hsv ▸ hxB, hmem.2⟩
      · rintro ⟨h1, hxB, h2⟩
        have hxm : τ₀ x = ↑(m + 1) := (Set.ext_iff.mp hsetm x).mpr ⟨h1, h2⟩
        have hsv : stoppedValue (fun n x ↦ x n) τ₀ x = x (m + 1) := by
          dsimp only [stoppedValue]; rw [hxm]; rfl
        exact ⟨hsv ▸ hxB, hxm⟩
    rw [hinterm, Measure.markovChainLaw_inter_preimage_eval_succ ν κ m hE_m_pi (hB.inter hA)]
    have hcongr : ∀ x : ℕ → Z, κ (x m) (B ∩ A) = κ.restrict hA (x m) B := fun x ↦ by
      rw [Kernel.restrict_apply' κ hA (x m) hB]
    simp_rw [hcongr]
    rw [← lintegral_map (Kernel.measurable_coe _ hB) (measurable_pi_apply m),
      markovChainLaw_restrict_avoid_map_eval ν κ hA m,
      ← Measure.bind_apply hB (Kernel.aemeasurable _), Measure.comp_assoc]
  rw [h0]
  simp_rw [hsucc]
  rw [add_apply, returnKernel_def, Measure.bind_apply hB (Kernel.aemeasurable _)]
  congr 1
  have hsum_z : ∀ z : Z, (Kernel.sum (fun m : ℕ ↦ (κ.restrict hA) ∘ₖ ((κ.restrict hA.compl) ^ m)) z)
      B = ∑' m : ℕ, (((κ.restrict hA) ∘ₖ ((κ.restrict hA.compl) ^ m)) z) B := fun z ↦ by
    rw [Kernel.sum_apply, Measure.sum_apply _ hB]
  rw [lintegral_congr hsum_z, lintegral_tsum fun m ↦ (Kernel.measurable_coe _ hB).aemeasurable]
  refine tsum_congr fun m ↦ ?_
  rw [Measure.bind_apply hB (Kernel.aemeasurable _)]

/-- **Strong Markov subsampling theorem for `returnKernel`**: if `Z_proc` is a Markov chain on
`Z` with initial law `μ₀` and kernel `κ`, and `κ` hits a measurable set `A` with uniform
`L`-step lower bound `δ > 0`, then almost surely every visit time `visitTimeSet Z_proc A k` is
strictly increasing and finite, `visitStepSize` equals `β k` at the `k`-th visit and `0`
elsewhere, and the stopped subsampled process `k ↦ Z_proc (visitTimeSet Z_proc A k ω) ω` is a
Markov chain with transition kernel `returnKernel κ hA`. -/
theorem returnKernel_hasLaw_subsampled {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} {μ₀ : Measure Z} [IsProbabilityMeasure μ₀]
    {κ : Kernel Z Z} [IsMarkovKernel κ]
    {Z_proc : ℕ → Ω → Z} (hZ_meas : ∀ t, Measurable (Z_proc t))
    (hZ_law : HasLaw (fun ω t ↦ Z_proc t ω) (markovChainLaw μ₀ κ) P)
    {A : Set Z} (hA : MeasurableSet A) {L : ℕ} (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ)
    (hA_lb : ∀ z : Z, ENNReal.ofReal δ ≤ ((κ ^ L) z) A) :
    let μ₀_A : Measure Z := μ₀.restrict A + (returnKernel κ hA) ∘ₘ (μ₀.restrict Aᶜ)
    let τ : ℕ → Ω → ℕ := visitTimeSet Z_proc A
    have : IsMarkovKernel (returnKernel κ hA) := isMarkovKernel_returnKernel_of_pow hA hL hδ hA_lb
    IsProbabilityMeasure μ₀_A ∧
      (∀ k, Measurable (fun ω ↦ Z_proc (τ k ω) ω)) ∧
      HasLaw (fun ω k ↦ Z_proc (τ k ω) ω) (markovChainLaw μ₀_A (returnKernel κ hA)) P ∧
      ∀ᵐ ω ∂P, StrictMono (fun k ↦ τ k ω) ∧ (∀ k, Z_proc (τ k ω) ω ∈ A) ∧
        ∀ (β : ℕ → ℝ),
          (∀ k, visitStepSize Z_proc A β (τ k ω) ω = β k) ∧
          (∀ t, t ∉ Set.range (fun k ↦ τ k ω) → visitStepSize Z_proc A β t ω = 0) := by
  classical
  intro μ₀_A τ hmk_ret
  have : IsMarkovKernel (returnKernel κ hA) := hmk_ret
  have hprob_μ₀_A : IsProbabilityMeasure μ₀_A := by
    constructor
    dsimp only [μ₀_A]
    rw [add_apply, Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
    have h1 : ∀ z : Z, returnKernel κ hA z Set.univ = 1 := fun z ↦ measure_univ
    simp_rw [h1, lintegral_one, Measure.restrict_apply_univ]
    exact (measure_add_measure_compl hA).trans measure_univ
  have hτ_meas : ∀ k : ℕ, Measurable (τ k) := by
    intro k
    have hY_meas : ∀ t : ℕ, Measurable (fun ω ↦ decide (Z_proc t ω ∈ A)) := fun t ↦
      (measurable_decide_mem hA).comp (hZ_meas t)
    have hsv_meas : Measurable (successiveVisit (fun t ω ↦ decide (Z_proc t ω ∈ A)) true k) :=
      measurable_successiveVisit hY_meas (measurableSet_singleton true) k
    refine measurable_to_countable' fun m ↦ ?_
    by_cases hm0 : m = 0
    · subst hm0
      have hpre : (τ k) ⁻¹' {(0 : ℕ)} =
          (successiveVisit (fun t ω ↦ decide (Z_proc t ω ∈ A)) true k) ⁻¹'
            ({(0 : WithTop ℕ), ⊤} : Set (WithTop ℕ)) := by
        ext ω
        simp only [τ, visitTimeSet_def, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
        cases h : successiveVisit (fun t ω ↦ decide (Z_proc t ω ∈ A)) true k ω with
        | top => simp
        | coe n => simp
      rw [hpre]
      exact hsv_meas ((measurableSet_singleton (0 : WithTop ℕ)).union (measurableSet_singleton ⊤))
    · have hpre : (τ k) ⁻¹' {m} =
          (successiveVisit (fun t ω ↦ decide (Z_proc t ω ∈ A)) true k) ⁻¹' ({↑m} :
            Set (WithTop ℕ)) := by
        ext ω
        simp only [τ, visitTimeSet_def, Set.mem_preimage, Set.mem_singleton_iff]
        by_cases htop : successiveVisit (fun t ω ↦ decide (Z_proc t ω ∈ A)) true k ω = ⊤
        · simp [htop, Ne.symm hm0]
        · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
          rw [← hn, WithTop.untopD_coe]
          exact ⟨fun h ↦ h ▸ rfl, fun h ↦ by simpa using h⟩
      rw [hpre]
      exact hsv_meas (measurableSet_singleton (m : WithTop ℕ))
  have hsub_meas : ∀ k : ℕ, Measurable (fun ω ↦ Z_proc (τ k ω) ω) := by
    intro k B hB
    have hpre : (fun ω ↦ Z_proc (τ k ω) ω) ⁻¹' B =
        ⋃ m : ℕ, ({ω | τ k ω = m} ∩ Z_proc m ⁻¹' B) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨τ k ω, rfl, h⟩, fun ⟨m, hm, hB'⟩ ↦ hm ▸ hB'⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun m ↦
      ((measurableSet_singleton m).preimage (hτ_meas k)).inter (hB.preimage (hZ_meas m))
  let Y_can : ℕ → (ℕ → Z) → Bool := fun t x ↦ decide (x t ∈ A)
  let τ_can : ℕ → (ℕ → Z) → WithTop ℕ := successiveVisit Y_can true
  let S_can : ℕ → (ℕ → Z) → Z := fun k ↦ stoppedValue (fun n x ↦ x n) (τ_can k)
  let τ_can_D : ℕ → (ℕ → Z) → ℕ := visitTimeSet (fun n x ↦ x n) A
  let S_can_D : ℕ → (ℕ → Z) → Z := fun k x ↦ x (τ_can_D k x)
  have hY_adap : Adapted Filtration.piLE Y_can := fun n ↦
    (measurable_decide_mem hA).comp (Filtration.adapted_piLE n)
  have hτ_can_st : ∀ k : ℕ, IsStoppingTime Filtration.piLE (τ_can k) := fun k ↦
    hY_adap.isStoppingTime_successiveVisit (measurableSet_singleton true) k
  have hS_can_meas : ∀ k : ℕ, Measurable (S_can k) := fun k ↦
    (Filtration.adapted_piLE.measurable_stoppedValue (hτ_can_st k)).mono
      (hτ_can_st k).measurableSpace_le le_rfl
  let Q : Measure (ℕ → Z) := markovChainLaw μ₀ κ
  have hτ_fin_and_step : ∀ k : ℕ,
      (∀ᵐ x ∂Q, τ_can k x ≠ ⊤) ∧
      ∀ (E_stop : Set (ℕ → Z)), MeasurableSet[(hτ_can_st k).measurableSpace] E_stop →
        ∀ (C : Set Z), MeasurableSet C →
          Q (E_stop ∩ S_can (k + 1) ⁻¹' C) =
            ∫⁻ x in E_stop, returnKernel κ hA (S_can k x) C ∂Q := by
    intro k
    induction k with
    | zero =>
      have hk0_fin : ∀ᵐ x ∂Q, τ_can 0 x ≠ ⊤ := ae_ne_top_tau_zero_of_pow μ₀ hA hL hδ hA_lb
      refine ⟨hk0_fin, ?_⟩
      intro E_stop hE_stop C hC
      let θ₀ : (ℕ → Z) → (ℕ → Z) := stoppedValue (fun n ↦ (shift Z)^[n]) (τ_can 0)
      let ψ₀ : (ℕ → Z) → (ℕ → Z) := fun x ↦ shift Z (θ₀ x)
      have hθ₀_meas : Measurable θ₀ :=
        measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
          (hτ_can_st 0).measurable'
      have hψ₀_meas : Measurable ψ₀ := (measurable_shift_iterate 1).comp hθ₀_meas
      let π₀ : Measure Z := (Q.restrict E_stop).map (S_can 0)
      have hπ₀_fin : IsFiniteMeasure π₀ := Measure.isFiniteMeasure_map _ _
      have hsm_law : (Q.restrict E_stop).map ψ₀ = markovChainLaw (κ ∘ₘ π₀) κ := by
        have h1 : (Q.restrict E_stop).map θ₀ = markovChainLaw π₀ κ :=
          Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_of_ae_ne_top μ₀ κ
            (hτ_can_st 0) hk0_fin hE_stop
        have h2 : (Q.restrict E_stop).map ψ₀ = ((Q.restrict E_stop).map θ₀).map (shift Z)^[1] :=
          (Measure.map_map (measurable_shift_iterate 1) hθ₀_meas).symm
        rw [h2, h1, Measure.markovChainLaw_map_shift_iterate, pow_one]
      have hψ₀_fin : ∀ᵐ x ∂(Q.restrict E_stop), τ_can 0 (ψ₀ x) ≠ ⊤ :=
        ae_of_ae_map hψ₀_meas.aemeasurable
          (hsm_law.symm ▸ ae_ne_top_tau_zero_of_pow (κ ∘ₘ π₀) hA hL hδ hA_lb)
      have hS₁_ae : ∀ᵐ x ∂(Q.restrict E_stop), S_can 1 x = S_can 0 (ψ₀ x) := by
        filter_upwards [ae_restrict_of_ae hk0_fin, hψ₀_fin] with x hx0 hxψ
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hx0
        obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hxψ
        have hθ₀_x : θ₀ x = (shift Z)^[n] x := by
          dsimp only [θ₀, stoppedValue]
          rw [← hn]; rfl
        have hψx_eq : ψ₀ x = fun i ↦ x (n + 1 + i) := by
          funext i
          dsimp only [ψ₀]
          rw [hθ₀_x, shift_apply, shift_iterate_apply]
          congr 1; omega
        have hτ₁ : τ_can 1 x = ↑(n + 1 + m) := by
          obtain ⟨hx_n, hcnt_n⟩ := successiveVisit_eq_coe_iff.mp hn.symm
          obtain ⟨hψ_m, hcnt_m⟩ := successiveVisit_eq_coe_iff.mp hm.symm
          rw [hψx_eq] at hψ_m hcnt_m
          refine successiveVisit_eq_coe_iff.mpr ⟨hψ_m, ?_⟩
          rw [visitCount_add, visitCount_succ_of_eq hx_n, hcnt_n, show (fun i ↦ Y_can (n + 1 + i) x)
            = fun i ↦ Y_can i (fun j ↦ x (n + 1 + j)) from rfl, hcnt_m, add_zero]
        have hS₁x : S_can 1 x = x (n + 1 + m) := by
          dsimp only [S_can, stoppedValue]
          rw [hτ₁]; rfl
        have hS₀x : S_can 0 (ψ₀ x) = x (n + 1 + m) := by
          dsimp only [S_can, stoppedValue]
          rw [← hm, hψx_eq]; rfl
        exact hS₁x.trans hS₀x.symm
      calc Q (E_stop ∩ S_can 1 ⁻¹' C)
          = (Q.restrict E_stop) (S_can 1 ⁻¹' C) := by
            rw [Measure.restrict_apply (hC.preimage (hS_can_meas 1)), Set.inter_comm]
        _ = (Q.restrict E_stop) ((S_can 0 ∘ ψ₀) ⁻¹' C) :=
            measure_congr (Eventually.mono hS₁_ae fun x hx ↦ by
              simp only [Set.mem_preimage, Function.comp_apply, hx])
        _ = (((Q.restrict E_stop).map ψ₀).map (S_can 0)) C := by
            rw [Measure.map_map (hS_can_meas 0) hψ₀_meas,
              Measure.map_apply ((hS_can_meas 0).comp hψ₀_meas) hC]
        _ = ((κ ∘ₘ π₀).restrict A + (returnKernel κ hA) ∘ₘ ((κ ∘ₘ π₀).restrict Aᶜ)) C := by
            rw [hsm_law, map_stoppedValue_zero_eq (κ ∘ₘ π₀) hA hL hδ hA_lb]
        _ = ((returnKernel κ hA) ∘ₘ π₀) C := by
            rw [add_apply, ← restrict_comp_measure κ hA π₀,
              ← restrict_comp_measure κ hA.compl π₀, Measure.comp_assoc,
              ← add_apply, ← Measure.add_comp, ← returnKernel_eq_restrict_add_comp κ hA]
        _ = ∫⁻ z, returnKernel κ hA z C ∂π₀ :=
            Measure.bind_apply hC (Kernel.aemeasurable _)
        _ = ∫⁻ x in E_stop, returnKernel κ hA (S_can 0 x) C ∂Q :=
            lintegral_map (Kernel.measurable_coe _ hC) (hS_can_meas 0)
    | succ k ih =>
      obtain ⟨hk_fin, _⟩ := ih
      have hk1_fin : ∀ᵐ x ∂Q, τ_can (k + 1) x ≠ ⊤ := by
        let θk : (ℕ → Z) → (ℕ → Z) := stoppedValue (fun n ↦ (shift Z)^[n]) (τ_can k)
        let ψk : (ℕ → Z) → (ℕ → Z) := fun x ↦ shift Z (θk x)
        have hθk_meas : Measurable θk :=
          measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
            (hτ_can_st k).measurable'
        have hψk_meas : Measurable ψk := (measurable_shift_iterate 1).comp hθk_meas
        let πk : Measure Z := Q.map (S_can k)
        have hπk_fin : IsFiniteMeasure πk := Measure.isFiniteMeasure_map _ _
        have hsm_law : Q.map ψk = markovChainLaw (κ ∘ₘ πk) κ := by
          have h1 : (Q.restrict Set.univ).map θk =
              markovChainLaw ((Q.restrict Set.univ).map (S_can k)) κ :=
            Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_of_ae_ne_top μ₀ κ
              (hτ_can_st k) hk_fin MeasurableSet.univ
          rw [Measure.restrict_univ] at h1
          have h2 : Q.map ψk = (Q.map θk).map (shift Z)^[1] :=
            (Measure.map_map (measurable_shift_iterate 1) hθk_meas).symm
          rw [h2, h1, Measure.markovChainLaw_map_shift_iterate, pow_one]
        have hψk_fin : ∀ᵐ x ∂Q, τ_can 0 (ψk x) ≠ ⊤ :=
          ae_of_ae_map hψk_meas.aemeasurable
            (hsm_law.symm ▸ ae_ne_top_tau_zero_of_pow (κ ∘ₘ πk) hA hL hδ hA_lb)
        filter_upwards [hk_fin, hψk_fin] with x hxk hxψ
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hxk
        obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hxψ
        have hθk_x : θk x = (shift Z)^[n] x := by
          dsimp only [θk, stoppedValue]
          rw [← hn]; rfl
        have hψx_eq : ψk x = fun i ↦ x (n + 1 + i) := by
          funext i
          dsimp only [ψk]
          rw [hθk_x, shift_apply, shift_iterate_apply]
          congr 1; omega
        obtain ⟨hx_n, hcnt_n⟩ := successiveVisit_eq_coe_iff.mp hn.symm
        obtain ⟨hψ_m, hcnt_m⟩ := successiveVisit_eq_coe_iff.mp hm.symm
        rw [hψx_eq] at hψ_m hcnt_m
        have hτk1 : τ_can (k + 1) x = ↑(n + 1 + m) := by
          refine successiveVisit_eq_coe_iff.mpr ⟨hψ_m, ?_⟩
          rw [visitCount_add, visitCount_succ_of_eq hx_n, hcnt_n, show (fun i ↦ Y_can (n + 1 + i) x)
            = fun i ↦ Y_can i (fun j ↦ x (n + 1 + j)) from rfl, hcnt_m, add_zero]
        simp [hτk1]
      refine ⟨hk1_fin, fun E_stop hE_stop C hC ↦ ?_⟩
      let θk : (ℕ → Z) → (ℕ → Z) := stoppedValue (fun n ↦ (shift Z)^[n]) (τ_can (k + 1))
      let ψk : (ℕ → Z) → (ℕ → Z) := fun x ↦ shift Z (θk x)
      have hθk_meas : Measurable θk :=
        measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
          (hτ_can_st (k + 1)).measurable'
      have hψk_meas : Measurable ψk := (measurable_shift_iterate 1).comp hθk_meas
      let πk : Measure Z := (Q.restrict E_stop).map (S_can (k + 1))
      have hπk_fin : IsFiniteMeasure πk := Measure.isFiniteMeasure_map _ _
      have hsm_law : (Q.restrict E_stop).map ψk = markovChainLaw (κ ∘ₘ πk) κ := by
        have h1 : (Q.restrict E_stop).map θk = markovChainLaw πk κ :=
          Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_of_ae_ne_top μ₀ κ
            (hτ_can_st (k + 1)) hk1_fin hE_stop
        have h2 : (Q.restrict E_stop).map ψk = ((Q.restrict E_stop).map θk).map (shift Z)^[1] :=
          (Measure.map_map (measurable_shift_iterate 1) hθk_meas).symm
        rw [h2, h1, Measure.markovChainLaw_map_shift_iterate, pow_one]
      have hψk_fin : ∀ᵐ x ∂(Q.restrict E_stop), τ_can 0 (ψk x) ≠ ⊤ :=
        ae_of_ae_map hψk_meas.aemeasurable
          (hsm_law.symm ▸ ae_ne_top_tau_zero_of_pow (κ ∘ₘ πk) hA hL hδ hA_lb)
      have hS_ae : ∀ᵐ x ∂(Q.restrict E_stop), S_can (k + 2) x = S_can 0 (ψk x) := by
        filter_upwards [ae_restrict_of_ae hk1_fin, hψk_fin] with x hxk hxψ
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hxk
        obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hxψ
        have hθk_x : θk x = (shift Z)^[n] x := by
          dsimp only [θk, stoppedValue]
          rw [← hn]; rfl
        have hψx_eq : ψk x = fun i ↦ x (n + 1 + i) := by
          funext i
          dsimp only [ψk]
          rw [hθk_x, shift_apply, shift_iterate_apply]
          congr 1; omega
        obtain ⟨hx_n, hcnt_n⟩ := successiveVisit_eq_coe_iff.mp hn.symm
        obtain ⟨hψ_m, hcnt_m⟩ := successiveVisit_eq_coe_iff.mp hm.symm
        rw [hψx_eq] at hψ_m hcnt_m
        have hτk2 : τ_can (k + 2) x = ↑(n + 1 + m) := by
          refine successiveVisit_eq_coe_iff.mpr ⟨hψ_m, ?_⟩
          rw [visitCount_add, visitCount_succ_of_eq hx_n, hcnt_n, show (fun i ↦ Y_can (n + 1 + i) x)
            = fun i ↦ Y_can i (fun j ↦ x (n + 1 + j)) from rfl, hcnt_m, add_zero]
        have hS₂x : S_can (k + 2) x = x (n + 1 + m) := by
          dsimp only [S_can, stoppedValue]
          rw [hτk2]; rfl
        have hS₀x : S_can 0 (ψk x) = x (n + 1 + m) := by
          dsimp only [S_can, stoppedValue]
          rw [← hm, hψx_eq]; rfl
        exact hS₂x.trans hS₀x.symm
      calc Q (E_stop ∩ S_can (k + 2) ⁻¹' C)
          = (Q.restrict E_stop) (S_can (k + 2) ⁻¹' C) := by
            rw [Measure.restrict_apply (hC.preimage (hS_can_meas (k + 2))), Set.inter_comm]
        _ = (Q.restrict E_stop) ((S_can 0 ∘ ψk) ⁻¹' C) :=
            measure_congr (Eventually.mono hS_ae fun x hx ↦ by
              simp only [Set.mem_preimage, Function.comp_apply, hx])
        _ = (((Q.restrict E_stop).map ψk).map (S_can 0)) C := by
            rw [Measure.map_map (hS_can_meas 0) hψk_meas,
              Measure.map_apply ((hS_can_meas 0).comp hψk_meas) hC]
        _ = ((κ ∘ₘ πk).restrict A + (returnKernel κ hA) ∘ₘ ((κ ∘ₘ πk).restrict Aᶜ)) C := by
            rw [hsm_law, map_stoppedValue_zero_eq (κ ∘ₘ πk) hA hL hδ hA_lb]
        _ = ((returnKernel κ hA) ∘ₘ πk) C := by
            rw [add_apply, ← restrict_comp_measure κ hA πk,
              ← restrict_comp_measure κ hA.compl πk, Measure.comp_assoc,
              ← add_apply, ← Measure.add_comp, ← returnKernel_eq_restrict_add_comp κ hA]
        _ = ∫⁻ z, returnKernel κ hA z C ∂πk :=
            Measure.bind_apply hC (Kernel.aemeasurable _)
        _ = ∫⁻ x in E_stop, returnKernel κ hA (S_can (k + 1) x) C ∂Q :=
            lintegral_map (Kernel.measurable_coe _ hC) (hS_can_meas (k + 1))
  have hS_can_law : HasLaw (fun x k ↦ S_can k x) (markovChainLaw μ₀_A (returnKernel κ hA)) Q := by
    refine (hasLaw_markovChainLaw_iff μ₀_A (returnKernel κ hA)
      (fun k ↦ (hS_can_meas k).aemeasurable)).mpr ⟨?_, fun k ↦ ?_⟩
    · exact map_stoppedValue_zero_eq μ₀ hA hL hδ hA_lb
    · refine Measure.ext_prod fun {A_pre C} hA_pre hC ↦ ?_
      have hpre_meas : Measurable (fun x (i : Fin (k + 1)) ↦ S_can i.1 x) :=
        measurable_pi_iff.mpr fun i ↦ hS_can_meas i.1
      have hjoint_meas :
          Measurable (fun x ↦ ((fun i : Fin (k + 1) ↦ S_can i.1 x), S_can (k + 1) x)) :=
        hpre_meas.prodMk (hS_can_meas (k + 1))
      rw [Measure.map_apply hjoint_meas (hA_pre.prod hC),
        prefixLaw_compProd_apply_prod (returnKernel κ hA) hS_can_meas k hA_pre hC]
      let E_stop : Set (ℕ → Z) := (fun x (i : Fin (k + 1)) ↦ S_can i.1 x) ⁻¹' A_pre
      have hE_stop : MeasurableSet[(hτ_can_st k).measurableSpace] E_stop := by
        have hpre_τ : Measurable[(hτ_can_st k).measurableSpace]
            (fun x (i : Fin (k + 1)) ↦ S_can i.1 x) := by
          refine (@measurable_pi_iff (ℕ → Z) (Fin (k + 1)) (fun _ ↦ Z)
            (hτ_can_st k).measurableSpace _ _).mpr fun i ↦ ?_
          have hle_τ : τ_can i.1 ≤ τ_can k := fun x ↦
            successiveVisit_monotone Y_can true x (Nat.le_of_lt_succ i.2)
          have hm_i : Measurable[(hτ_can_st i.1).measurableSpace] (S_can i.1) :=
            Filtration.adapted_piLE.measurable_stoppedValue (hτ_can_st i.1)
          exact hm_i.mono ((hτ_can_st i.1).measurableSpace_mono (hτ_can_st k) hle_τ) le_rfl
        exact hpre_τ hA_pre
      have hpre_eq : (fun x ↦ ((fun i : Fin (k + 1) ↦ S_can i.1 x), S_can (k + 1) x)) ⁻¹'
            (A_pre ×ˢ C) = E_stop ∩ S_can (k + 1) ⁻¹' C := rfl
      rw [hpre_eq]
      exact (hτ_fin_and_step k).2 E_stop hE_stop C hC
  have hZ_path_meas : Measurable (fun ω t ↦ Z_proc t ω) := measurable_pi_iff.mpr hZ_meas
  have hτ_fin_Q : ∀ᵐ x ∂Q, ∀ k : ℕ, τ_can k x ≠ ⊤ :=
    ae_all_iff.mpr fun k ↦ (hτ_fin_and_step k).1
  have hτ_fin_P : ∀ᵐ ω ∂P, ∀ k : ℕ,
      successiveVisit (fun t ω' ↦ decide (Z_proc t ω' ∈ A)) true k ω ≠ ⊤ := by
    have h1 := ae_of_ae_map hZ_path_meas.aemeasurable
      (by rwa [hZ_law.map_eq])
    filter_upwards [h1] with ω hω k
    rw [show (fun t ω' ↦ decide (Z_proc t ω' ∈ A)) =
      fun t ↦ (fun x : ℕ → Z ↦ decide (x t ∈ A)) ∘ fun ω' t' ↦ Z_proc t' ω' from rfl,
      successiveVisit_comp]
    exact hω k
  have hS_can_D_eq : (fun x k ↦ S_can_D k x) =ᵐ[Q] fun x k ↦ S_can k x := by
    filter_upwards [hτ_fin_Q] with x hx
    funext k
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (hx k)
    have hτn : successiveVisit (fun t ω' ↦ decide (ω' t ∈ A)) true k x = ↑n := hn.symm
    dsimp only [S_can_D, S_can, τ_can_D, visitTimeSet, stoppedValue, τ_can, Y_can]
    rw [hτn]; rfl
  have hS_can_D_meas : Measurable (fun (x : ℕ → Z) (k : ℕ) ↦ S_can_D k x) := by
    refine measurable_pi_iff.mpr fun k B hB ↦ ?_
    have hpre : (fun x ↦ S_can_D k x) ⁻¹' B =
        ⋃ m : ℕ, ({x | τ_can_D k x = m} ∩ (fun x ↦ x m) ⁻¹' B) := by
      ext x
      simp only [S_can_D, Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨τ_can_D k x, rfl, h⟩, fun ⟨m, hm, hB'⟩ ↦ hm ▸ hB'⟩
    have hτD_meas : Measurable (τ_can_D k) := by
      refine measurable_to_countable' fun m ↦ ?_
      have hsv := measurable_successiveVisit (fun t ↦ (measurable_decide_mem hA).comp
        (measurable_pi_apply t)) (measurableSet_singleton true) k
      by_cases hm0 : m = 0
      · subst hm0
        have hpre0 : (τ_can_D k) ⁻¹' {(0 : ℕ)} =
            τ_can k ⁻¹' ({(0 : WithTop ℕ), ⊤} : Set (WithTop ℕ)) := by
          ext x
          simp only [τ_can_D, visitTimeSet, τ_can, Y_can, Set.mem_preimage,
            Set.mem_singleton_iff, Set.mem_insert_iff]
          cases h : successiveVisit (fun t ω' ↦ decide (ω' t ∈ A)) true k x with
          | top => simp
          | coe n => simp
        rw [hpre0]
        exact hsv ((measurableSet_singleton (0 : WithTop ℕ)).union (measurableSet_singleton ⊤))
      · have hprem : (τ_can_D k) ⁻¹' {m} = τ_can k ⁻¹' ({↑m} : Set (WithTop ℕ)) := by
          ext x
          simp only [τ_can_D, visitTimeSet, τ_can, Y_can, Set.mem_preimage,
            Set.mem_singleton_iff]
          by_cases htop : successiveVisit (fun t ω' ↦ decide (ω' t ∈ A)) true k x = ⊤
          · simp [htop, Ne.symm hm0]
          · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
            rw [← hn, WithTop.untopD_coe]
            exact ⟨fun h ↦ h ▸ rfl, fun h ↦ by simpa using h⟩
        rw [hprem]
        exact hsv (measurableSet_singleton (m : WithTop ℕ))
    rw [hpre]
    exact MeasurableSet.iUnion fun m ↦
      ((measurableSet_singleton m).preimage hτD_meas).inter (hB.preimage (measurable_pi_apply m))
  have hS_can_D_law :
      HasLaw (fun x k ↦ S_can_D k x) (markovChainLaw μ₀_A (returnKernel κ hA)) Q := by
    refine ⟨hS_can_D_meas.aemeasurable, ?_⟩
    rw [Measure.map_congr hS_can_D_eq, hS_can_law.map_eq]
  have hcomp_eq : (fun ω k ↦ Z_proc (τ k ω) ω) =
      (fun x k ↦ S_can_D k x) ∘ fun ω t ↦ Z_proc t ω := by
    ext ω k
    simp only [Function.comp_apply, S_can_D, τ_can_D, visitTimeSet_def, τ]
    rw [show (fun t ω' ↦ decide (Z_proc t ω' ∈ A)) =
      fun t ↦ (fun x : ℕ → Z ↦ decide (x t ∈ A)) ∘ fun ω' t' ↦ Z_proc t' ω' from rfl,
      successiveVisit_comp]
    rfl
  have hsub_law : HasLaw (fun ω k ↦ Z_proc (τ k ω) ω)
      (markovChainLaw μ₀_A (returnKernel κ hA)) P := by
    rw [hcomp_eq]
    exact hS_can_D_law.comp hZ_law
  refine ⟨hprob_μ₀_A, hsub_meas, hsub_law, ?_⟩
  filter_upwards [hτ_fin_P] with ω hω
  refine ⟨visitTimeSet_strictMono hω, fun k ↦ mem_of_visitTimeSet (hω k), fun β ↦ ?_⟩
  exact ⟨fun k ↦ visitStepSize_visitTimeSet β (hω k),
    fun t ht ↦ visitStepSize_eq_zero_of_notMem_range β ht⟩

end ReturnKernelAndSubsampling

end

end Papers.arxiv_2408_00991

end
