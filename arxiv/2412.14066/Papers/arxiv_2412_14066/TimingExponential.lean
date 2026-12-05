module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blake Pehrson, "Computing Your Ideal
   Haircut Routine", arXiv:2412.14066, https://arxiv.org/abs/2412.14066. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14066.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Renewal.Excess.Memoryless
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Exponential Timing Processes, Shifted Starts, and Moments

This module formalizes Sections 2.1 and 2.3 of `arXiv:2412.14066` (*Computing Your Ideal
Haircut Routine* by Blake Pehrson) using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.«arxiv-2412.14066».measureReal_timingProcess_le_of_expMeasure`,
  `Papers.«arxiv-2412.14066».cdf_timingProcess_of_expMeasure`: marginal law of `Z_t`.
* `Papers.«arxiv-2412.14066».measure_timingProcess_eq_ne_zero_iff_of_expMeasure`,
  `Papers.«arxiv-2412.14066».tendstoInDistribution_timingProcess_expMeasure`,
  `Papers.«arxiv-2412.14066».exists_not_tendstoInDistribution_timingProcess_uniform`,
  `Papers.«arxiv-2412.14066».hasLaw_timingProcess_min_expMeasure`: atoms, limiting behavior,
  uniform non-convergence counterexample, and `min(exp(λ), t)` characterization.
* `Papers.«arxiv-2412.14066».measureReal_startedTimingProcess_le_of_expMeasure`,
  `Papers.«arxiv-2412.14066».cdf_startedTimingProcess_of_expMeasure`,
  `Papers.«arxiv-2412.14066».hasLaw_startedTimingProcess_of_expMeasure`: law of `Z_t^α`.
* `Papers.«arxiv-2412.14066».measure_startedTimingProcess_eq_ne_zero_iff_of_expMeasure`,
  `Papers.«arxiv-2412.14066».tendstoInDistribution_startedTimingProcess_expMeasure`,
  `Papers.«arxiv-2412.14066».hasLaw_startedTimingProcess_stationary_of_expMeasure`,
  `Papers.«arxiv-2412.14066».memLp_startedTimingProcess_of_expMeasure`,
  `Papers.«arxiv-2412.14066».integral_startedTimingProcess_of_expMeasure`,
  `Papers.«arxiv-2412.14066».variance_startedTimingProcess_of_expMeasure`: atoms, stationarity, and
  first two moments of `Z_t^α`.

## Source correspondence

* `main.tex`:
  * `\label{prop:marginal of exp timing process}` (`main.tex:114-163`), `\label{rem:mixed rv}`,
    `\label{rem:converge to X}`, `\label{rem:minimum charactarization}` (`main.tex:164-179`):
    marginal law, atoms, weak convergence, uniform counterexample, and `min(exp(λ), t)` law.
  * `\label{the:marginal of exp timing process started at a}`, `\label{rem:mixed2}`,
    `\label{cor:expectation and variance}` (`main.tex:263-342`): started timing law, stationarity,
    expectation, and variance.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real Function
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2412_14066

open TauCeti.Probability

section Helpers

private lemma measureReal_Ioi_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {lam : ℝ}
    (hY : HasLaw Y (expMeasure lam) P) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x < Y ω} = Real.exp (-(lam * x)) := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure hY
  have := isProbabilityMeasure_expMeasure hlam
  rw [hY.measureReal_eq (p := fun y : ℝ ↦ x < y) measurableSet_Ioi, Set.Ioi_def,
    measureReal_Ioi_expMeasure hlam x, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

private lemma measureReal_le_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {lam : ℝ}
    (hY : HasLaw Y (expMeasure lam) P) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | Y ω ≤ x} = 1 - Real.exp (-(lam * x)) := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure hY
  have := isProbabilityMeasure_expMeasure hlam
  rw [hY.measureReal_eq (p := fun y : ℝ ↦ y ≤ x) measurableSet_Iic, Set.Iic_def,
    ← cdf_eq_real, cdf_expMeasure_eq hlam x, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

private lemma measure_Ioi_nnreal_pos_of_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ≥0} {lam : ℝ}
    (hY : HasLaw (fun ω ↦ (Y ω : ℝ)) (expMeasure lam) P) (α : ℝ≥0) :
    0 < P {ω | α < Y ω} := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure hY
  have := isProbabilityMeasure_expMeasure hlam
  have heq : {ω | α < Y ω} = {ω | (α : ℝ) < (Y ω : ℝ)} := by ext ω; exact NNReal.coe_lt_coe.symm
  rw [heq, hY.measure_eq (p := fun y : ℝ ↦ (α : ℝ) < y) measurableSet_Ioi, Set.Ioi_def,
    measure_Ioi_expMeasure hlam α, ite_eq_left_iff.mpr (fun h ↦ absurd α.coe_nonneg h)]
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

private lemma hasLaw_nnrealExpMeasure_of_real {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ≥0} {lam : ℝ}
    (hm : Measurable Y) (hY : HasLaw (fun ω ↦ (Y ω : ℝ)) (expMeasure lam) P) :
    HasLaw Y (nnrealExpMeasure lam) P := by
  refine ⟨hm.aemeasurable, ?_⟩
  rw [nnrealExpMeasure_def, ← hY.map_eq,
    Measure.map_map measurable_real_toNNReal hm.coe_nnreal_real]
  congr 1; funext ω; exact Real.toNNReal_coe.symm

private lemma hasLaw_real_of_nnrealExpMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ≥0} {lam : ℝ}
    (hm : Measurable Y) (hY : HasLaw Y (nnrealExpMeasure lam) P) :
    HasLaw (fun ω ↦ (Y ω : ℝ)) (expMeasure lam) P := by
  refine ⟨hm.coe_nnreal_real.aemeasurable, ?_⟩
  have hcomp : (fun ω ↦ (Y ω : ℝ)) = NNReal.toReal ∘ Y := rfl
  rw [hcomp, ← Measure.map_map measurable_coe_nnreal_real hm, hY.map_eq,
    nnrealExpMeasure_def, Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[expMeasure lam] id := by
    filter_upwards [ae_pos_expMeasure lam] with x hx; simp [hx.le]
  rw [Measure.map_congr hae, Measure.map_id]

private lemma measure_arrival_eq_zero_of_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ≥0} {lam : ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (n : ℕ) {u : ℝ≥0} (hu : 0 < u) :
    P {ω | arrival X n ω = u} = 0 := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  let lamNN : ℝ≥0 := ⟨lam, hlam.le⟩
  have hlawNN : ∀ k, HasLaw (fun ω ↦ (X k ω : ℝ)) (expMeasure lamNN) P := hlaw
  cases n with
  | zero =>
    have h_empty : {ω | arrival X 0 ω = u} = ∅ := by ext ω; simp [arrival_zero, hu.ne]
    rw [h_empty, measure_empty]
  | succ m =>
    have hgam := hasLaw_arrival_gammaMeasure hindep hlawNN (Nat.succ_ne_zero m)
    have h_eq : {ω | arrival X (m + 1) ω = u} = {ω | (arrival X (m + 1) ω : ℝ) = (u : ℝ)} := by
      ext ω; exact NNReal.coe_inj.symm
    have hprob := isProbabilityMeasure_gammaMeasure (a := ((m + 1 : ℕ) : ℝ))
      (r := (lamNN : ℝ)) (by positivity) hlam
    have hm_eq := hgam.measure_eq (p := fun y : ℝ ↦ y = (u : ℝ)) (measurableSet_singleton _)
    have hcont := continuous_cdf_gammaMeasure (a := ((m + 1 : ℕ) : ℝ)) (r := (lamNN : ℝ))
      (by positivity) hlam
    rw [h_eq, hm_eq]
    simpa only [ofPred_eq_eq_singleton, Nat.cast_succ] using
      (Measure.continuousAt_cdf_iff (gammaMeasure ((m + 1 : ℕ) : ℝ) lamNN) (u : ℝ)).1
        hcont.continuousAt

private lemma aemeasurable_startedTimingProcess_real {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ≥0} {lam : ℝ}
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P) (α t : ℝ≥0) :
    AEMeasurable (fun ω ↦ (startedTimingProcess X α t ω : ℝ)) P :=
  measurable_coe_nnreal_real.comp_aemeasurable
    (aemeasurable_startedTimingProcess hX hindep
      (fun n ↦ (hlaw n).identDistrib_nnreal (hlaw 0))
      (measure_Ioi_nnreal_pos_of_expMeasure (hlaw 0) α) t)

private lemma tendstoInDistribution_of_cdf_eventually_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ≥0} {lam : ℝ}
    (hlaw0 : HasLaw (fun ω ↦ (X 0 ω : ℝ)) (expMeasure lam) P)
    {Y : ℝ≥0 → Ω → ℝ} (hYm : ∀ t, AEMeasurable (Y t) P)
    (hcdf : ∀ (t : ℝ≥0) (z : ℝ), z < (t : ℝ) →
      cdf (P.map (Y t)) z = if z < 0 then 0 else 1 - Real.exp (-(lam * z))) :
    TendstoInDistribution Y atTop (fun ω ↦ (X 0 ω : ℝ)) (fun _ ↦ P) P := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure hlaw0
  refine TendstoInDistribution.of_tendsto_cdf hYm hlaw0.aemeasurable fun z ↦ ?_
  rw [hlaw0.map_eq, cdf_expMeasure_eq hlam z]
  refine tendsto_const_nhds.congr' ?_
  have h_ev : ∀ᶠ (t : ℝ≥0) in atTop, z < (t : ℝ) := by
    refine eventually_atTop.2 ⟨z.toNNReal + 1, fun t ht ↦ ?_⟩
    have hlt : z < (z.toNNReal : ℝ) + 1 := by linarith [Real.le_coe_toNNReal z]
    exact hlt.trans_le (by exact_mod_cast ht)
  filter_upwards [h_ev] with t ht
  rw [hcdf t z ht]; split_ifs <;> first | rfl | linarith

private lemma measurable_piecewise_add (t α : ℝ≥0) :
    Measurable (fun x : ℝ ↦ if (t : ℝ) < x then (t : ℝ) + α else x) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_id

end Helpers

section Proposition1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ≥0} {lam : ℝ}

/-- For independent `exp(λ)` inter-renewal times and `0 ≤ z < t`, the event that `t` falls
strictly between `Y_n` and `Y_{n+1}` with `Y_n < t - z` has probability
`e^{-λ t} (λ (t - z))^n / n!`. -/
theorem measureReal_arrival_lt_and_lt_arrival_succ_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (n : ℕ) (t : ℝ≥0) {z : ℝ} (hz : 0 ≤ z) (hzt : z < t) :
    P.real {ω | (arrival X n ω : ℝ) < (t : ℝ) - z ∧ (t : ℝ) < arrival X (n + 1) ω} =
      Real.exp (-(lam * t)) * (lam * (t - z)) ^ n / n.factorial := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  have := isProbabilityMeasure_expMeasure hlam
  let lamNN : ℝ≥0 := ⟨lam, hlam.le⟩
  have hlawNN : ∀ k, HasLaw (fun ω ↦ (X k ω : ℝ)) (expMeasure lamNN) P := hlaw
  let zNN : ℝ≥0 := ⟨z, hz⟩
  have hzNN : zNN < t := by exact_mod_cast hzt
  let u : ℝ≥0 := t - zNN
  have hu_real : (u : ℝ) = (t : ℝ) - z := NNReal.coe_sub hzNN.le
  have hut : u + zNN = t := tsub_add_cancel_of_le hzNN.le
  let E := {ω | (arrival X n ω : ℝ) < (t : ℝ) - z ∧ (t : ℝ) < arrival X (n + 1) ω}
  let F := {ω | renewalCountNat X u ω = n ∧ zNN < renewalExcess X u ω}
  have h_ae_arr := measure_arrival_eq_zero_of_expMeasure hindep hlaw n (tsub_pos_of_lt hzNN)
  have h_ae_eq : E =ᵐ[P] F := by
    have h_ne : ∀ᵐ ω ∂P, arrival X n ω ≠ u := ae_iff.2 (by simpa using h_ae_arr)
    filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure hindep hlawNN, h_ne] with ω hω hne
    simp only [E, F, mem_ofPred_eq, renewalCountNat_eq_and_lt_renewalExcess_iff hω, hut]
    rw [show ((arrival X n ω : ℝ) < (t : ℝ) - z) ↔ arrival X n ω < u by
        rw [← hu_real, NNReal.coe_lt_coe],
      NNReal.coe_lt_coe]
    exact ⟨fun h ↦ ⟨h.1.le, h.2⟩, fun h ↦ ⟨lt_of_le_of_ne h.1 hne, h.2⟩⟩
  rw [measureReal_congr h_ae_eq]
  have hmap := map_renewalExcess_restrict_prefix_count_of_expMeasure hX hindep hlawNN n
    MeasurableSet.univ u
  have hmeas_ex : Measurable (fun ω ↦ (renewalExcess X u ω : ℝ)) :=
    (measurable_renewalExcess hX u).coe_nnreal_real
  have hinter := TauCeti.measure_preimage_inter_eq_of_map_restrict_eq_smul
    (C := Ioi z) hmeas_ex measurableSet_Ioi hmap
  have hset : (fun ω ↦ (renewalExcess X u ω : ℝ)) ⁻¹' Ioi (z : ℝ) ∩
      {ω | (fun i : Fin n ↦ X i ω) ∈ (univ : Set (Fin n → ℝ≥0)) ∧
        renewalCountNat X u ω = n} = F := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_ofPred_eq, mem_univ, true_and, F]
    exact ⟨fun h ↦ ⟨h.2, NNReal.coe_lt_coe.1 h.1⟩, fun h ↦ ⟨NNReal.coe_lt_coe.2 h.2, h.1⟩⟩
  have hleft : P {ω | (fun i : Fin n ↦ X i ω) ∈ (univ : Set (Fin n → ℝ≥0)) ∧
      renewalCountNat X u ω = n} = P {ω | renewalCountNat X u ω = n} := by simp
  rw [hset, hleft] at hinter
  have hP_real : P.real F =
      P.real {ω | renewalCountNat X u ω = n} * (expMeasure lam).real (Ioi z) := by
    simp only [measureReal_def, hinter, ENNReal.toReal_mul]; rfl
  rw [hP_real, measureReal_renewalCountNat_eq_of_expMeasure hindep hlawNN u n,
    measureReal_Ioi_expMeasure hlam z, ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]
  have hlamNN : (lamNN : ℝ) = lam := rfl
  have h_exp : Real.exp (-(lam * (u : ℝ))) * Real.exp (-(lam * z)) =
      Real.exp (-(lam * (t : ℝ))) := by
    rw [← Real.exp_add, hu_real]; congr 1; ring
  rw [hlamNN, ← h_exp, hu_real]
  ring

/-- Tail probability `P[Z_t > z] = e^{-λ z}` for `0 ≤ z < t`, derived via the partition over
renewal intervals and the Poisson series. -/
theorem measureReal_timingProcess_gt_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (t : ℝ≥0) {z : ℝ} (hz : 0 ≤ z) (hzt : z < t) :
    P.real {ω | z < (timingProcess X t ω : ℝ)} = Real.exp (-(lam * z)) := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  let lamNN : ℝ≥0 := ⟨lam, hlam.le⟩
  have hlawNN : ∀ k, HasLaw (fun ω ↦ (X k ω : ℝ)) (expMeasure lamNN) P := hlaw
  let zNN : ℝ≥0 := ⟨z, hz⟩
  have hzNN : zNN < t := by exact_mod_cast hzt
  let u : ℝ≥0 := t - zNN
  have hu_real : (u : ℝ) = (t : ℝ) - z := NNReal.coe_sub hzNN.le
  let S : ℕ → Set Ω :=
    fun n ↦ {ω | (arrival X n ω : ℝ) < (t : ℝ) - z ∧ (t : ℝ) < arrival X (n + 1) ω}
  have hSm (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_lt (measurable_arrival hX n).coe_nnreal_real measurable_const).inter
      (measurableSet_lt measurable_const (measurable_arrival hX (n + 1)).coe_nnreal_real)
  have hdisj : Pairwise (Disjoint on S) := fun m n hmn ↦ disjoint_left.2 fun ω hm hn ↦ by
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · have : (arrival X (m + 1) ω : ℝ) ≤ arrival X n ω := by
        exact_mod_cast monotone_arrival X ω hlt
      linarith [hm.2, hn.1]
    · have : (arrival X (n + 1) ω : ℝ) ≤ arrival X m ω := by
        exact_mod_cast monotone_arrival X ω hlt
      linarith [hn.2, hm.1]
  have hae_union : {ω | z < (timingProcess X t ω : ℝ)} =ᵐ[P] ⋃ n : ℕ, S n := by
    have hne : ∀ᵐ ω ∂P, ∀ n : ℕ, arrival X n ω ≠ u := by
      rw [ae_all_iff]; intro n
      have h_null := measure_arrival_eq_zero_of_expMeasure hindep hlaw n (tsub_pos_of_lt hzNN)
      exact ae_iff.2 (by simpa using h_null)
    filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure hindep hlawNN, hne] with ω hω hneω
    simp only [mem_ofPred_eq, mem_iUnion, S]
    constructor
    · intro hgt
      refine ⟨renewalCountNat X t ω, ?_, by exact_mod_cast lt_arrival_renewalCountNat_succ hω t⟩
      have hle := arrival_renewalCountNat_le hω t
      have hlt := lt_arrival_renewalCountNat_succ hω t
      rw [timingProcess_eq_sub_of_arrival_le_lt hle hlt, NNReal.coe_sub hle] at hgt
      have hne' : (arrival X (renewalCountNat X t ω) ω : ℝ) ≠ (t : ℝ) - z := by
        rw [← hu_real]; exact fun h ↦ hneω _ (NNReal.coe_inj.1 h)
      exact lt_of_le_of_ne (by linarith) hne'
    · rintro ⟨n, hn1, hn2⟩
      have hlt2 : t < arrival X (n + 1) ω := by exact_mod_cast hn2
      have hlt1 : arrival X n ω < u := by rw [← NNReal.coe_lt_coe, hu_real]; exact hn1
      have hle : arrival X n ω ≤ t := hlt1.le.trans tsub_le_self
      rw [timingProcess_eq_sub_of_arrival_le_lt hle hlt2, NNReal.coe_sub hle]
      linarith
  have hsum : HasSum (fun n : ℕ ↦ P.real (S n)) (Real.exp (-(lam * z))) := by
    let r : ℝ≥0 := ⟨lam * ((t : ℝ) - z), mul_nonneg hlam.le (sub_nonneg.2 hzt.le)⟩
    have hr : (r : ℝ) = lam * ((t : ℝ) - z) := rfl
    have hpois : HasSum (fun n : ℕ ↦
        Real.exp (-(lam * ((t : ℝ) - z))) * (lam * ((t : ℝ) - z)) ^ n / n.factorial) 1 := by
      simpa [hr] using hasSum_pow_poissonMeasure r 1
    have hscaled := hpois.mul_left (Real.exp (-(lam * z)))
    simp only [mul_one] at hscaled
    refine hscaled.congr_fun fun n ↦ ?_
    rw [measureReal_arrival_lt_and_lt_arrival_succ_of_expMeasure hX hindep hlaw n t hz hzt]
    have hexp : Real.exp (-(lam * z)) * Real.exp (-(lam * ((t : ℝ) - z))) =
        Real.exp (-(lam * (t : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
    rw [← hexp]
    ring
  have hENN : P {ω | z < (timingProcess X t ω : ℝ)} =
      ENNReal.ofReal (Real.exp (-(lam * z))) := by
    rw [measure_congr hae_union, measure_iUnion hdisj hSm]
    have h1 : (fun n : ℕ ↦ P (S n)) = fun n : ℕ ↦ ENNReal.ofReal (P.real (S n)) := by
      funext n; rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P (S n))]
    rw [h1, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum.summable,
      hsum.tsum_eq]
  rw [measureReal_def, hENN, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- Marginal probability `P[Z_t ≤ z]` for an exponential timing process. -/
theorem measureReal_timingProcess_le_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (t : ℝ≥0) (z : ℝ) :
    P.real {ω | (timingProcess X t ω : ℝ) ≤ z} =
      if z < 0 then 0 else if z < t then 1 - Real.exp (-(lam * z)) else 1 := by
  by_cases hz0 : z < 0
  · have h_empty : {ω | (timingProcess X t ω : ℝ) ≤ z} = ∅ :=
      eq_empty_of_forall_notMem fun ω (h : _ ≤ z) ↦
        hz0.not_ge ((timingProcess X t ω).coe_nonneg.trans h)
    rw [h_empty, measureReal_empty, ite_eq_left_iff.mpr (fun h ↦ absurd hz0 h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz0)]
    by_cases hzt : z < t
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hzt h)]
      have hm : MeasurableSet {ω | (timingProcess X t ω : ℝ) ≤ z} :=
        measurableSet_le (measurable_timingProcess hX t).coe_nnreal_real measurable_const
      have hcompl : {ω | (timingProcess X t ω : ℝ) ≤ z}ᶜ =
          {ω | z < (timingProcess X t ω : ℝ)} := by ext ω; simp [not_le]
      rw [← sub_sub_cancel 1 (P.real {ω | (timingProcess X t ω : ℝ) ≤ z}),
        ← probReal_compl_eq_one_sub hm, hcompl,
        measureReal_timingProcess_gt_of_expMeasure hX hindep hlaw t (not_lt.mp hz0) hzt]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hzt)]
      have h_univ : {ω | (timingProcess X t ω : ℝ) ≤ z} = univ := eq_univ_of_forall fun ω ↦
        (by exact_mod_cast timingProcess_le_self t ω :
          (timingProcess X t ω : ℝ) ≤ t).trans (not_lt.mp hzt)
      rw [h_univ, probReal_univ]

/-- Cumulative distribution function of `Z_t` for exponential inter-renewal times. -/
theorem cdf_timingProcess_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (t : ℝ≥0) (z : ℝ) :
    cdf (P.map (fun ω ↦ (timingProcess X t ω : ℝ))) z =
      if z < 0 then 0 else if z < t then 1 - Real.exp (-(lam * z)) else 1 := by
  rw [Measure.cdf_map P _ (measurable_timingProcess hX t).coe_nnreal_real.aemeasurable]
  exact measureReal_timingProcess_le_of_expMeasure hX hindep hlaw t z

end Proposition1

section Remarks3to5

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ≥0} {lam : ℝ}

/-- Minimum characterization `Z_t ~ min {exp(λ), t}` for exponential inter-renewal times. -/
theorem hasLaw_timingProcess_min_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (t : ℝ≥0) :
    HasLaw (fun ω ↦ (timingProcess X t ω : ℝ))
      ((expMeasure lam).map (fun x : ℝ ↦ min x (t : ℝ))) P := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  have := isProbabilityMeasure_expMeasure hlam
  have hmin : Measurable (fun x : ℝ ↦ min x (t : ℝ)) := measurable_id.min measurable_const
  refine ⟨(measurable_timingProcess hX t).coe_nnreal_real.aemeasurable, Measure.eq_of_cdf _ _ ?_⟩
  ext z
  rw [cdf_timingProcess_of_expMeasure hX hindep hlaw t z,
    Measure.cdf_map (expMeasure lam) _ hmin.aemeasurable]
  by_cases hzt : z < (t : ℝ)
  · have hpre : (fun x : ℝ ↦ min x (t : ℝ)) ⁻¹' Iic z = Iic z := by
      ext x; simp only [mem_preimage, mem_Iic, min_le_iff]
      exact ⟨fun h ↦ h.elim id (fun ht ↦ absurd (ht.trans_lt hzt) (lt_irrefl _)), Or.inl⟩
    rw [hpre, ← cdf_eq_real, cdf_expMeasure_eq hlam z]
    split_ifs <;> first | rfl | linarith
  · have hz0 : ¬ z < 0 := not_lt.mpr (t.coe_nonneg.trans (not_lt.mp hzt))
    have hpre : (fun x : ℝ ↦ min x (t : ℝ)) ⁻¹' Iic z = univ := by
      ext x; simp only [mem_preimage, mem_Iic, mem_univ, iff_true, min_le_iff]
      exact Or.inr (not_lt.mp hzt)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hzt), hpre, probReal_univ]

/-- Atom at `t`: `P[Z_t = t] = P[Y_1 > t] = e^{-λ t}` for exponential inter-renewal times. -/
theorem measureReal_timingProcess_eq_self_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (t : ℝ≥0) :
    P.real {ω | timingProcess X t ω = t} = Real.exp (-(lam * t)) := by
  have _ := hX
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  let lamNN : ℝ≥0 := ⟨lam, hlam.le⟩
  have hlawNN : ∀ k, HasLaw (fun ω ↦ (X k ω : ℝ)) (expMeasure lamNN) P := hlaw
  have hae : {ω | timingProcess X t ω = t} =ᵐ[P] {ω | renewalCountNat X t ω = 0} := by
    filter_upwards [ae_pos_of_hasLaw_expMeasure (hlaw 0),
      ae_tendsto_arrival_atTop_of_expMeasure hindep hlawNN] with ω h0 hω
    have hX0 : 0 < X 0 ω := by exact_mod_cast h0
    have h1 : arrival X 1 ω = X 0 ω := by rw [arrival_succ, arrival_zero, zero_add]
    rw [timingProcess_eq_self_iff hX0, ← h1]
    exact ⟨fun ht ↦ by
        by_contra hne
        have hlt := lt_of_le_of_lt (arrival_renewalCountNat_le hω t) ht
        rcases Nat.eq_zero_or_pos (renewalCountNat X t ω) with h | h
        · exact hne h
        · exact not_le_of_gt hlt (monotone_arrival X ω h),
      fun h ↦ by simpa [h] using lt_arrival_renewalCountNat_succ hω t⟩
  have hlamNN : (lamNN : ℝ) = lam := rfl
  rw [measureReal_congr hae, measureReal_renewalCountNat_eq_of_expMeasure hindep hlawNN t 0,
    hlamNN]
  simp

/-- `Z_t` has an atom at `z` if and only if `z = t` under exponential inter-renewal times. -/
theorem measure_timingProcess_eq_ne_zero_iff_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (t : ℝ≥0) (z : ℝ) :
    P {ω | (timingProcess X t ω : ℝ) = z} ≠ 0 ↔ z = t := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  have := isProbabilityMeasure_expMeasure hlam
  have hmin := hasLaw_timingProcess_min_expMeasure hX hindep hlaw t
  have hmeas_min : Measurable (fun x : ℝ ↦ min x (t : ℝ)) := measurable_id.min measurable_const
  rw [hmin.measure_eq (p := fun y : ℝ ↦ y = z) (measurableSet_singleton z),
    ofPred_eq_eq_singleton, Measure.map_apply hmeas_min (measurableSet_singleton z)]
  rcases lt_trichotomy z (t : ℝ) with hlt | rfl | hgt
  · have hpre : (fun x : ℝ ↦ min x (t : ℝ)) ⁻¹' {z} = {z} := by
      ext x; simp only [mem_preimage, mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact min_eq_left hlt.le⟩
      rcases min_choice x (t : ℝ) with hx | ht
      · exact hx ▸ h
      · exact absurd (ht.symm.trans h) hlt.ne'
    rw [hpre, measure_singleton]
    exact iff_of_false (not_not.mpr rfl) hlt.ne
  · have hsub : Ioi (t : ℝ) ⊆ (fun x : ℝ ↦ min x (t : ℝ)) ⁻¹' {(t : ℝ)} := fun x hx ↦
      min_eq_right (le_of_lt hx)
    have hpos : 0 < expMeasure lam (Ioi (t : ℝ)) := by
      rw [measure_Ioi_expMeasure hlam t, ite_eq_left_iff.mpr (fun h ↦ absurd t.coe_nonneg h)]
      exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    exact iff_of_true (ne_of_gt (hpos.trans_le (measure_mono hsub))) rfl
  · have hpre : (fun x : ℝ ↦ min x (t : ℝ)) ⁻¹' {z} = ∅ := by
      ext x; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro h; exact absurd (h ▸ min_le_right x (t : ℝ)) (not_le.mpr hgt)
    rw [hpre, measure_empty]
    exact iff_of_false (not_not.mpr rfl) hgt.ne'

/-- As `t → ∞`, `Z_t` converges in distribution to `X_0 ~ exp(λ)`. -/
theorem tendstoInDistribution_timingProcess_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P) :
    TendstoInDistribution (fun (t : ℝ≥0) ω ↦ (timingProcess X t ω : ℝ))
      atTop (fun ω ↦ (X 0 ω : ℝ)) (fun _ ↦ P) P :=
  tendstoInDistribution_of_cdf_eventually_exp (hlaw 0)
    (fun t ↦ (measurable_timingProcess hX t).coe_nnreal_real.aemeasurable)
    fun t z hzt ↦ by
      rw [cdf_timingProcess_of_expMeasure hX hindep hlaw t z]
      split_ifs <;> rfl

/-- Canonical infinite-product probability measure for i.i.d. `U[1, 2]` inter-renewal times on
`ℕ → ℝ≥0`. -/
def unifRenewalMeasure : Measure (ℕ → ℝ≥0) :=
  Measure.infinitePi fun _ ↦ (uniformMeasure 1 2).map Real.toNNReal

lemma unifRenewalMeasure_def :
    unifRenewalMeasure = Measure.infinitePi fun _ ↦ (uniformMeasure 1 2).map Real.toNNReal :=
  (rfl)

lemma isProbabilityMeasure_unifRenewalMeasure : IsProbabilityMeasure unifRenewalMeasure := by
  have := isProbabilityMeasure_uniformMeasure (a := (1 : ℝ)) (b := 2) (by norm_num)
  have : IsProbabilityMeasure ((uniformMeasure 1 2).map Real.toNNReal) := inferInstance
  rw [unifRenewalMeasure_def]; infer_instance

lemma iIndepFun_expCoord_unifRenewalMeasure : iIndepFun expCoord unifRenewalMeasure := by
  have := isProbabilityMeasure_uniformMeasure (a := (1 : ℝ)) (b := 2) (by norm_num)
  have : IsProbabilityMeasure ((uniformMeasure 1 2).map Real.toNNReal) := inferInstance
  have hfun : expCoord = fun i (ω : ℕ → ℝ≥0) ↦ id (ω i) := by
    funext i ω; exact expCoord_apply i ω
  rw [unifRenewalMeasure_def, hfun]
  exact iIndepFun_infinitePi fun _ ↦ measurable_id

lemma hasLaw_expCoord_unifRenewalMeasure (n : ℕ) :
    HasLaw (fun ω ↦ (expCoord n ω : ℝ)) (uniformMeasure 1 2) unifRenewalMeasure := by
  have := isProbabilityMeasure_uniformMeasure (a := (1 : ℝ)) (b := 2) (by norm_num)
  have : IsProbabilityMeasure ((uniformMeasure 1 2).map Real.toNNReal) := inferInstance
  have := isProbabilityMeasure_unifRenewalMeasure
  have hmap : unifRenewalMeasure.map (expCoord n) = (uniformMeasure 1 2).map Real.toNNReal := by
    have hfun : expCoord n = Function.eval n := by funext ω; exact expCoord_apply n ω
    rw [unifRenewalMeasure_def, hfun]
    exact (measurePreserving_eval_infinitePi
      (fun _ ↦ (uniformMeasure 1 2).map Real.toNNReal) n).map_eq
  refine ⟨(measurable_expCoord n).coe_nnreal_real.aemeasurable, ?_⟩
  have hcomp : (fun ω ↦ (expCoord n ω : ℝ)) = NNReal.toReal ∘ expCoord n := rfl
  rw [hcomp, ← Measure.map_map measurable_coe_nnreal_real (measurable_expCoord n), hmap,
    Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[uniformMeasure 1 2] id := by
    filter_upwards [ae_mem_Ioc_uniformMeasure (a := 1) (b := 2)] with x hx
    simp [(by linarith [hx.1] : 0 ≤ x)]
  rw [Measure.map_congr hae, Measure.map_id]

private lemma measurable_timingProcess_toNNReal (hX : ∀ n, Measurable (X n)) :
    Measurable (fun p : ℝ × Ω ↦ (timingProcess X p.1.toNNReal p.2 : ℝ)) := by
  refine Measurable.coe_nnreal_real (measurable_of_Iio fun r ↦ ?_)
  have hpre : (fun p : ℝ × Ω ↦ timingProcess X p.1.toNNReal p.2) ⁻¹' Iio r =
      ⋃ n : ℕ, {p : ℝ × Ω | arrival X n p.2 ≤ p.1.toNNReal} ∩
        {p : ℝ × Ω | p.1.toNNReal - arrival X n p.2 < r} := by
    ext p; simp only [mem_preimage, mem_Iio, timingProcess_lt_iff, mem_iUnion, mem_inter_iff,
      mem_ofPred_eq]
  rw [hpre]
  refine MeasurableSet.iUnion fun n ↦ ?_
  have h1 : Measurable (fun p : ℝ × Ω ↦ arrival X n p.2) :=
    (measurable_arrival hX n).comp measurable_snd
  have h2 : Measurable (fun p : ℝ × Ω ↦ p.1.toNNReal) :=
    measurable_real_toNNReal.comp measurable_fst
  exact (measurableSet_le h1 h2).inter (measurableSet_lt (h2.sub h1) measurable_const)

/-- For i.i.d. `U[1, 2]` inter-renewal times, `Z_t` fails to converge in distribution to `X_0` as
`t → ∞`. -/
theorem exists_not_tendstoInDistribution_timingProcess_uniform :
    ∃ (P_unif : Measure (ℕ → ℝ≥0)) (_ : IsProbabilityMeasure P_unif),
      iIndepFun expCoord P_unif ∧
        (∀ n, HasLaw (fun ω ↦ (expCoord n ω : ℝ)) (uniformMeasure 1 2) P_unif) ∧
        ¬ TendstoInDistribution (fun (t : ℝ≥0) ω ↦ (timingProcess expCoord t ω : ℝ))
            atTop (fun ω ↦ (expCoord 0 ω : ℝ)) (fun _ ↦ P_unif) P_unif := by
  have := isProbabilityMeasure_unifRenewalMeasure
  refine ⟨unifRenewalMeasure, inferInstance, iIndepFun_expCoord_unifRenewalMeasure,
    hasLaw_expCoord_unifRenewalMeasure, fun hconv ↦ ?_⟩
  let f : ℝ →ᵇ ℝ :=
    ⟨⟨fun x ↦ max 0 (min 1 (1 - x)), by fun_prop⟩, 1, fun x y ↦ by
      have : ∀ u : ℝ, 0 ≤ max (0 : ℝ) (min 1 (1 - u)) ∧ max (0 : ℝ) (min 1 (1 - u)) ≤ 1 :=
        fun u ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      rw [Real.dist_eq, abs_le]; constructor <;> linarith [this x, this y]⟩
  have hf_lim : ∫ ω, f (expCoord 0 ω : ℝ) ∂unifRenewalMeasure = 0 := by
    have hae : (fun ω ↦ f (expCoord 0 ω : ℝ)) =ᵐ[unifRenewalMeasure] 0 := by
      have h0 := (hasLaw_expCoord_unifRenewalMeasure 0).ae_iff measurableSet_Ioc.mem |>.2
        (ae_mem_Ioc_uniformMeasure (a := 1) (b := 2))
      filter_upwards [h0] with ω hω
      change max 0 (min 1 (1 - (expCoord 0 ω : ℝ))) = 0
      rw [min_eq_right (by linarith [hω.1]), max_eq_left (by linarith [hω.1])]
    rw [integral_congr_ae hae]; simp
  have htend := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun t ↦ (measurable_timingProcess measurable_expCoord t).coe_nnreal_real.aemeasurable)
    (hasLaw_expCoord_unifRenewalMeasure 0).aemeasurable).1 hconv f
  rw [hf_lim] at htend
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  let μT : Measure ℝ := volume.restrict (Icc (T : ℝ) ((T : ℝ) + 3))
  have : IsFiniteMeasure μT := ⟨by simp⟩
  let g : ℝ × (ℕ → ℝ≥0) → ℝ := fun p ↦ f (timingProcess expCoord p.1.toNNReal p.2 : ℝ)
  have hg_meas : Measurable g :=
    f.continuous.measurable.comp (measurable_timingProcess_toNNReal measurable_expCoord)
  have hg_bound : ∀ p, ‖g p‖ ≤ 1 := fun p ↦ by
    change |max 0 (min 1 (1 - (timingProcess expCoord p.1.toNNReal p.2 : ℝ)))| ≤ 1
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have hg_int : Integrable g (μT.prod unifRenewalMeasure) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ hg_bound)
  have h_upper : ∫ p, g p ∂(μT.prod unifRenewalMeasure) ≤ 3 / 8 := by
    rw [integral_prod _ hg_int]
    have h_le : ∫ t, ∫ ω, g (t, ω) ∂unifRenewalMeasure ∂μT ≤ ∫ _, (1 / 8 : ℝ) ∂μT := by
      refine integral_mono_ae hg_int.integral_prod_left (integrable_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (hT t.toNNReal (NNReal.le_toNNReal_of_coe_le ht.1)).le
    have hconst : ∫ _, (1 / 8 : ℝ) ∂μT = 3 / 8 := by
      simp [μT, Real.volume_real_Icc_of_le (by linarith : (T : ℝ) ≤ (T : ℝ) + 3)]; ring
    linarith [h_le, hconst]
  have h_lower : 1 / 2 ≤ ∫ p, g p ∂(μT.prod unifRenewalMeasure) := by
    rw [integral_prod_symm _ hg_int]
    have hae_coord : ∀ᵐ ω ∂unifRenewalMeasure,
        ∀ k : ℕ, 1 ≤ expCoord k ω ∧ expCoord k ω ≤ 2 := by
      rw [ae_all_iff]; intro k
      have hk := (hasLaw_expCoord_unifRenewalMeasure k).ae_iff measurableSet_Ioc.mem |>.2
        (ae_mem_Ioc_uniformMeasure (a := 1) (b := 2))
      filter_upwards [hk] with ω hω
      exact ⟨by exact_mod_cast hω.1.le, by exact_mod_cast hω.2⟩
    have hae_lower : ∀ᵐ ω ∂unifRenewalMeasure, 1 / 2 ≤ ∫ t, g (t, ω) ∂μT := by
      filter_upwards [hae_coord] with ω hω
      have harr_ge (n : ℕ) : (n : ℝ≥0) ≤ arrival expCoord n ω := by
        induction n with
        | zero => simp [arrival_zero]
        | succ k ih => rw [arrival_succ, Nat.cast_succ]; exact add_le_add ih (hω k).1
      have h_tend : Tendsto (fun n ↦ arrival expCoord n ω) atTop atTop := by
        refine tendsto_atTop_atTop.2 fun b ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_ge b
        exact ⟨N, fun n hn ↦ hN.trans (le_trans (Nat.cast_le.2 hn) (harr_ge n))⟩
      set k := renewalCountNat expCoord T ω
      have hk_le := arrival_renewalCountNat_le h_tend T
      have hT_lt := lt_arrival_renewalCountNat_succ h_tend T
      set s := arrival expCoord (k + 1) ω
      have hs_le : s ≤ T + 2 := by
        rw [show s = arrival expCoord k ω + expCoord k ω from arrival_succ expCoord k ω]
        exact add_le_add hk_le (hω k).2
      have hT_lt_real : (T : ℝ) < s := by exact_mod_cast hT_lt
      have hs_real : (s : ℝ) ≤ (T : ℝ) + 2 := by
        simpa [NNReal.coe_add] using NNReal.coe_le_coe.2 hs_le
      have hsub : Ioc (s : ℝ) ((s : ℝ) + 1) ⊆ Icc (T : ℝ) ((T : ℝ) + 3) := fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hint_T : IntegrableOn (fun t ↦ g (t, ω)) (Icc (T : ℝ) ((T : ℝ) + 3)) :=
        Integrable.of_bound
          (hg_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          1 (ae_of_all _ fun t ↦ hg_bound (t, ω))
      have hmono : ∫ t in Ioc (s : ℝ) ((s : ℝ) + 1), g (t, ω) ≤ ∫ t, g (t, ω) ∂μT :=
        setIntegral_mono_set hint_T (ae_of_all _ fun _ ↦ le_max_left _ _)
          (Eventually.of_forall hsub)
      have hval : ∫ t in Ioc (s : ℝ) ((s : ℝ) + 1), g (t, ω) = 1 / 2 := by
        have hIoo : ∫ t in Ioc (s : ℝ) ((s : ℝ) + 1), g (t, ω) =
            ∫ t in Ioo (s : ℝ) ((s : ℝ) + 1), (1 - (t - (s : ℝ))) := by
          rw [integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          have ht0 : 0 ≤ t := s.coe_nonneg.trans ht.1.le
          have hs_le_t : s ≤ t.toNNReal := NNReal.le_toNNReal_of_coe_le ht.1.le
          have ht_lt : t.toNNReal < arrival expCoord (k + 2) ω := by
            have h1 : t.toNNReal < s + 1 := by
              rw [← NNReal.coe_lt_coe, Real.coe_toNNReal t ht0, NNReal.coe_add, NNReal.coe_one]
              exact ht.2
            exact h1.trans_le (by rw [arrival_succ]; exact add_le_add_right (hω (k + 1)).1 s)
          have hZ : (timingProcess expCoord t.toNNReal ω : ℝ) = t - (s : ℝ) := by
            rw [timingProcess_eq_sub_of_arrival_le_lt hs_le_t ht_lt,
              NNReal.coe_sub hs_le_t, Real.coe_toNNReal t ht0]
          change max 0 (min 1 (1 - (timingProcess expCoord t.toNNReal ω : ℝ))) = 1 - (t - (s : ℝ))
          rw [hZ, min_eq_right (by linarith [ht.1]), max_eq_right (by linarith [ht.2])]
        rw [hIoo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith : (s : ℝ) ≤ (s : ℝ) + 1)]
        have hderiv : ∀ x ∈ uIcc (s : ℝ) ((s : ℝ) + 1),
            HasDerivAt (fun x : ℝ ↦ -(1 - (x - (s : ℝ))) ^ 2 / 2) (1 - (x - (s : ℝ))) x := by
          intro x _
          have hd : HasDerivAt (fun x : ℝ ↦ 1 - (x - (s : ℝ))) (-1) x :=
            ((hasDerivAt_id x).sub_const (s : ℝ)).const_sub 1
          convert (hd.pow 2).neg.div_const 2 using 1; simp
        have hcont : Continuous (fun x : ℝ ↦ 1 - (x - (s : ℝ))) :=
          continuous_const.sub (continuous_id.sub continuous_const)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
        ring
      linarith [hmono, hval]
    calc
      (1 / 2 : ℝ) = ∫ _, (1 / 2 : ℝ) ∂unifRenewalMeasure := by simp
      _ ≤ ∫ ω, ∫ t, g (t, ω) ∂μT ∂unifRenewalMeasure :=
        integral_mono_ae (integrable_const _) hg_int.integral_prod_right hae_lower
  linarith [h_upper, h_lower]

end Remarks3to5

section Theorem1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ≥0} {lam : ℝ}

private def joinSeq (p : ℝ≥0 × (ℕ → ℝ≥0)) : ℕ → ℝ≥0
  | 0 => p.1
  | k + 1 => p.2 k

private lemma measurable_joinSeq : Measurable joinSeq := by
  refine Measurable.of_eval fun k ↦ ?_
  cases k with
  | zero => exact measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

private lemma map_sub_nnrealExpMeasure (hlam : 0 < lam) (α : ℝ≥0) :
    ((nnrealExpMeasure lam).restrict (Ioi α)).map (· - α) =
      nnrealExpMeasure lam (Ioi α) • nnrealExpMeasure lam := by
  have := isProbabilityMeasure_expMeasure hlam
  have hcond := map_sub_cond_expMeasure hlam α.coe_nonneg
  have hpos : expMeasure lam (Ioi (α : ℝ)) ≠ 0 := by
    rw [measure_Ioi_expMeasure hlam α, ite_eq_left_iff.mpr (fun h ↦ absurd α.coe_nonneg h)]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hreal_map :
      ((expMeasure lam).restrict (Ioi (α : ℝ))).map (fun x : ℝ ↦ x - (α : ℝ)) =
        expMeasure lam (Ioi (α : ℝ)) • expMeasure lam := by
    rw [ProbabilityTheory.cond, Measure.map_smul _ (measurable_sub_const (α : ℝ)).aemeasurable]
      at hcond
    have hmul := congrArg (fun ν ↦ expMeasure lam (Ioi (α : ℝ)) • ν) hcond
    simpa only [smul_smul, ENNReal.mul_inv_cancel hpos (measure_ne_top _ _), one_smul] using hmul
  have hpre : Real.toNNReal ⁻¹' Ioi α = Ioi (α : ℝ) := by
    ext x; simp only [mem_preimage, mem_Ioi, Real.lt_toNNReal_iff_coe_lt]
  have hres : (nnrealExpMeasure lam).restrict (Ioi α) =
      ((expMeasure lam).restrict (Ioi (α : ℝ))).map Real.toNNReal := by
    rw [nnrealExpMeasure_def,
      Measure.restrict_map measurable_real_toNNReal measurableSet_Ioi, hpre]
  have hmass : expMeasure lam (Ioi (α : ℝ)) = nnrealExpMeasure lam (Ioi α) := by
    rw [nnrealExpMeasure_def, Measure.map_apply measurable_real_toNNReal measurableSet_Ioi, hpre]
  rw [hres, Measure.map_map (measurable_sub_const α) measurable_real_toNNReal, ← hmass]
  have hleft : Measure.map ((fun x : ℝ≥0 ↦ x - α) ∘ Real.toNNReal)
      ((expMeasure lam).restrict (Ioi (α : ℝ))) =
      Measure.map (Real.toNNReal ∘ fun x : ℝ ↦ x - (α : ℝ))
        ((expMeasure lam).restrict (Ioi (α : ℝ))) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (α : ℝ) ≤ x := le_of_lt hx
    apply NNReal.eq
    simp only [Function.comp_apply, NNReal.coe_sub (NNReal.le_toNNReal_of_coe_le hx0),
      Real.coe_toNNReal x (α.coe_nonneg.trans hx0),
      Real.coe_toNNReal (x - (α : ℝ)) (sub_nonneg.2 hx0)]
  rw [hleft, ← Measure.map_map measurable_real_toNNReal (measurable_sub_const (α : ℝ)),
    hreal_map, Measure.map_smul _ measurable_real_toNNReal.aemeasurable, nnrealExpMeasure_def]

private lemma map_joinSeq_nnrealExpMeasure (hlam : 0 < lam) :
    ((nnrealExpMeasure lam).prod (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure lam)).map
      joinSeq = Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure lam := by
  have := isProbabilityMeasure_nnrealExpMeasure hlam
  let μ := nnrealExpMeasure lam
  let μ_inf := Measure.infinitePi fun _ : ℕ ↦ μ
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply measurable_joinSeq
    (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
  let u : Finset ℕ := s.preimage Nat.succ (Nat.succ_injective.injOn)
  let A : Set ℝ≥0 := if 0 ∈ s then t 0 else univ
  let B : Set (ℕ → ℝ≥0) := (u : Set ℕ).pi fun j ↦ t (j + 1)
  have hpre : joinSeq ⁻¹' ((s : Set ℕ).pi t) = A ×ˢ B := by
    ext p
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, A, B, u, Finset.mem_preimage]
    constructor
    · intro hp
      refine ⟨?_, fun j hj ↦ hp (j + 1) hj⟩
      split_ifs with h0
      · exact hp 0 h0
      · trivial
    · rintro ⟨hp1, hp2⟩ k hk
      cases k with
      | zero => rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)] at hp1
      | succ j => exact hp2 j hk
  rw [hpre, Measure.prod_prod]
  change μ A * μ_inf B = ∏ i ∈ s, μ (t i)
  have hμB : μ_inf B = ∏ j ∈ u, μ (t (j + 1)) :=
    Measure.infinitePi_pi (μ := fun _ : ℕ ↦ μ) fun j _ ↦ ht (j + 1)
  have himg : u.image Nat.succ = s.erase 0 := by
    ext k; simp only [Finset.mem_image, Finset.mem_preimage, Finset.mem_erase, u]
    cases k with
    | zero => simp
    | succ j => simp
  have hprod : ∏ j ∈ u, μ (t (j + 1)) = ∏ k ∈ s.erase 0, μ (t k) := by
    rw [← himg, Finset.prod_image]; intro a _ b _ hab; exact Nat.succ_injective hab
  rw [hμB, hprod]
  by_cases h0 : 0 ∈ s
  · simp only [A, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
    exact Finset.mul_prod_erase s (fun i ↦ μ (t i)) h0
  · simp only [A, ite_eq_right_iff.mpr (fun h ↦ absurd h h0), measure_univ, one_mul,
      Finset.erase_eq_of_notMem h0]

private lemma hasLaw_shiftedInterRenewals_infinitePi_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P) (α : ℝ≥0) :
    HasLaw (fun ω k ↦ shiftedInterRenewals X α ω k)
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure lam) P := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  have := isProbabilityMeasure_expMeasure hlam
  have := isProbabilityMeasure_nnrealExpMeasure hlam
  let μ := nnrealExpMeasure lam
  let μ_inf := Measure.infinitePi fun _ : ℕ ↦ μ
  let W : Ω → ℕ → ℝ≥0 := fun ω k ↦ shiftedInterRenewals X α ω k
  have hW : Measurable W := Measurable.of_eval fun k ↦ measurable_shiftedInterRenewals hX α k
  refine ⟨hW.aemeasurable, ?_⟩
  ext B hB
  rw [Measure.map_apply hW hB]
  let C : ℕ → Set Ω := fun m ↦ ⋂ k : ℕ, ⋂ (_ : k < m), {ω | X k ω ≤ α}
  let A : ℕ → Set Ω := fun m ↦ C m ∩ {ω | α < X m ω}
  have hCm (m : ℕ) : MeasurableSet (C m) :=
    MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (hX k) measurable_const
  have hAm (m : ℕ) : MeasurableSet (A m) :=
    (hCm m).inter (measurableSet_lt measurable_const (hX m))
  have hdisj : Pairwise (Disjoint on A) := by
    intro m n hmn
    change Disjoint (A m) (A n)
    rw [disjoint_left]
    intro ω hm hn
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · have h1 := hn.1; simp only [C, mem_iInter, mem_ofPred_eq] at h1
      exact not_le_of_gt hm.2 (h1 m hlt)
    · have h1 := hm.1; simp only [C, mem_iInter, mem_ofPred_eq] at h1
      exact not_le_of_gt hn.2 (h1 n hlt)
  have hae_hit : ∀ᵐ ω ∂P, ∃ n : ℕ, α < X n ω :=
    ae_exists_gt_of_iid hX hindep (fun n ↦ (hlaw n).identDistrib_nnreal (hlaw 0))
      (measure_Ioi_nnreal_pos_of_expMeasure (hlaw 0) α)
  have hmem_A (ω : Ω) (hω : ∃ n : ℕ, α < X n ω) : ω ∈ A (firstExceedIndex X α ω) := by
    simp only [A, C, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun k hk ↦ firstExceedIndex_min hω hk, firstExceedIndex_spec hω⟩
  have hae_union : W ⁻¹' B =ᵐ[P] ⋃ m : ℕ, A m ∩ W ⁻¹' B := by
    filter_upwards [hae_hit] with ω hω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff]
    exact ⟨fun h ↦ ⟨firstExceedIndex X α ω, hmem_A ω hω, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  have h_sum_A : ∑' m : ℕ, P (A m) = 1 := by
    have hunion : (⋃ m : ℕ, A m) =ᵐ[P] univ := by
      filter_upwards [hae_hit] with ω hω
      simp only [mem_iUnion, mem_univ, iff_true]
      exact ⟨firstExceedIndex X α ω, hmem_A ω hω⟩
    rw [← measure_iUnion hdisj hAm, measure_congr hunion, measure_univ]
  have hslice (m : ℕ) : P (A m ∩ W ⁻¹' B) = P (A m) * μ_inf B := by
    let tail : Ω → ℕ → ℝ≥0 := fun ω k ↦ X (m + (k + 1)) ω
    have hCm_block : MeasurableSet[blockSigma X (Iio m)] (C m) := by
      let : MeasurableSpace Ω := blockSigma X (Iio m)
      exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun hk ↦
        measurableSet_le (measurable_blockSigma_of_mem hk) measurable_const
    have htail_m : Measurable tail := Measurable.of_eval fun k ↦ hX (m + (k + 1))
    have htail_block : Measurable[blockSigma X (Ici m)] tail := by
      let : MeasurableSpace Ω := blockSigma X (Ici m)
      exact Measurable.of_eval fun k ↦
        measurable_blockSigma_of_mem (Z := X) (S := Ici m) (mem_Ici.2 (Nat.le_add_right m _))
    let V : Ω → ℝ≥0 × (ℕ → ℝ≥0) := fun ω ↦ (X m ω, tail ω)
    have hV_block : Measurable[blockSigma X (Ici m)] V := by
      let : MeasurableSpace Ω := blockSigma X (Ici m)
      exact (measurable_blockSigma_of_mem (Z := X) (S := Ici m) self_mem_Ici).prodMk htail_block
    let D : Set (ℝ≥0 × (ℕ → ℝ≥0)) := {p | α < p.1 ∧ joinSeq (p.1 - α, p.2) ∈ B}
    have hD : MeasurableSet D :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (hB.preimage (measurable_joinSeq.comp
          ((measurable_fst.sub_const α).prodMk measurable_snd)))
    have h_eq_inter : A m ∩ W ⁻¹' B = C m ∩ V ⁻¹' D := by
      ext ω; simp only [A, C, V, D, mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_preimage, W]
      have hW_eq (hmin : ∀ k < m, X k ω ≤ α) (hm : α < X m ω) :
          joinSeq (X m ω - α, tail ω) = fun k ↦ shiftedInterRenewals X α ω k := by
        have hidx : firstExceedIndex X α ω = m := (firstExceedIndex_eq_iff.2 ⟨hmin, hm⟩).2
        funext k; cases k with
        | zero => simp [joinSeq, shiftedInterRenewals_zero, hidx]
        | succ j => simp [joinSeq, tail, shiftedInterRenewals_succ, hidx]
      exact ⟨fun ⟨⟨hmin, hm⟩, hWB⟩ ↦ ⟨hmin, hm, by rwa [hW_eq hmin hm]⟩,
        fun ⟨hmin, hm, hDB⟩ ↦ ⟨⟨hmin, hm⟩, by rwa [← hW_eq hmin hm]⟩⟩
    have hI := indep_blockSigma_of_disjoint hindep hX (Iio_disjoint_Ici (a := m) le_rfl)
    have hV_law : P.map V = μ.prod μ_inf := by
      have htail_iOi : Measurable[blockSigma X (Ioi m)] tail := by
        let : MeasurableSpace Ω := blockSigma X (Ioi m)
        exact Measurable.of_eval fun k ↦
          measurable_blockSigma_of_mem (Z := X) (S := Ioi m) (mem_Ioi.2 (by omega))
      have h_ind_Xm_tail : IndepFun (X m) tail P :=
        indepFun_of_measurable_blockSigma (hindep.precomp Subtype.val_injective)
          (fun i _ ↦ hX i) (Set.disjoint_singleton_left.2 (lt_irrefl m))
          (measurable_blockSigma_of_mem (Z := X) (S := {m}) (mem_singleton m)) htail_iOi
      have htail_ind : iIndepFun (fun k ω ↦ X (m + (k + 1)) ω) P :=
        hindep.precomp (fun a b hab ↦ by omega)
      have htail_law : P.map tail = μ_inf :=
        (htail_ind.hasLaw_infinitePi
          (fun k ↦ hasLaw_nnrealExpMeasure_of_real (hX (m + (k + 1))) (hlaw (m + (k + 1))))
          htail_m.aemeasurable).map_eq
      rw [h_ind_Xm_tail.map_prod_eq_prod_map_map (hX m).aemeasurable htail_m.aemeasurable,
        (hasLaw_nnrealExpMeasure_of_real (hX m) (hlaw m)).map_eq, htail_law]
    have h_calc : P (V ⁻¹' D) = μ (Ioi α) * μ_inf B := by
      rw [← Measure.map_apply ((hX m).prodMk htail_m) hD, hV_law, Measure.prod_apply_symm hD]
      have hfiber (z : ℕ → ℝ≥0) :
          μ ((fun x ↦ (x, z)) ⁻¹' D) =
            μ (Ioi α) * μ ((fun y ↦ (y, z)) ⁻¹' (joinSeq ⁻¹' B)) := by
        have hS : (fun x ↦ (x, z)) ⁻¹' D = (· - α) ⁻¹' {y | joinSeq (y, z) ∈ B} ∩ Ioi α := by
          ext y; simp [D, mem_inter_iff, mem_Ioi, and_comm]
        rw [hS]
        have hm_set : MeasurableSet {y : ℝ≥0 | joinSeq (y, z) ∈ B} :=
          hB.preimage (measurable_joinSeq.comp (measurable_id.prodMk measurable_const))
        have hsub_eq := congrArg (fun ν : Measure ℝ≥0 ↦ ν {y | joinSeq (y, z) ∈ B})
          (map_sub_nnrealExpMeasure hlam α)
        rw [Measure.map_apply (measurable_sub_const α) hm_set,
          Measure.restrict_apply ((measurable_sub_const α) hm_set)] at hsub_eq
        exact hsub_eq
      rw [lintegral_congr_ae (Eventually.of_forall hfiber),
        lintegral_const_mul _ (measurable_measure_prodMk_right (μ := μ)
          (hB.preimage measurable_joinSeq))]
      congr 1
      have hB_inf : μ_inf B = ∫⁻ a, μ ((fun x ↦ (x, a)) ⁻¹' (joinSeq ⁻¹' B)) ∂μ_inf := by
        calc
          μ_inf B = ((μ.prod μ_inf).map joinSeq) B := by
            simpa [μ_inf, μ] using congrArg (fun ν : Measure (ℕ → ℝ≥0) ↦ ν B)
              (map_joinSeq_nnrealExpMeasure hlam).symm
          _ = ∫⁻ a, μ ((fun x ↦ (x, a)) ⁻¹' (joinSeq ⁻¹' B)) ∂μ_inf := by
            rw [Measure.map_apply measurable_joinSeq hB,
              Measure.prod_apply_symm (hB.preimage measurable_joinSeq)]
      exact hB_inf.symm
    have hCm_ind := (Indep_iff _ _ P).1 hI (C m) (V ⁻¹' D) hCm_block (hV_block hD)
    have hAm_eq : P (A m) = P (C m) * μ (Ioi α) := by
      have hXm_gt : P {ω | α < X m ω} = μ (Ioi α) :=
        (hasLaw_nnrealExpMeasure_of_real (hX m) (hlaw m)).measure_eq
          (p := fun x : ℝ≥0 ↦ α < x) measurableSet_Ioi
      have hXm_block : MeasurableSet[blockSigma X (Ici m)] {ω | α < X m ω} := by
        let : MeasurableSpace Ω := blockSigma X (Ici m)
        exact measurableSet_lt measurable_const (measurable_blockSigma_of_mem self_mem_Ici)
      rw [← hXm_gt]
      exact (Indep_iff _ _ P).1 hI (C m) {ω | α < X m ω} hCm_block hXm_block
    rw [h_eq_inter, hCm_ind, h_calc, hAm_eq, mul_assoc]
  rw [measure_congr hae_union, measure_iUnion (fun i j hij ↦ (hdisj hij).mono
    inter_subset_left inter_subset_left) fun m ↦ (hAm m).inter (hW hB)]
  simp_rw [hslice]
  rw [ENNReal.tsum_mul_right, h_sum_A, one_mul]

/-- Each shifted inter-renewal increment `shiftedInterRenewals X α · k` has law `exp(λ)`. -/
theorem hasLaw_shiftedInterRenewals_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (α : ℝ≥0) (k : ℕ) :
    HasLaw (fun ω ↦ (shiftedInterRenewals X α ω k : ℝ)) (expMeasure lam) P := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  have := isProbabilityMeasure_nnrealExpMeasure hlam
  have hinf := hasLaw_shiftedInterRenewals_infinitePi_of_expMeasure hX hindep hlaw α
  have heval : HasLaw (fun ω ↦ shiftedInterRenewals X α ω k) (nnrealExpMeasure lam) P := by
    have hk := (hasLaw_map (measurable_pi_apply k).aemeasurable).comp hinf
    simpa [Function.comp_def, Measure.infinitePi_map_eval] using hk
  exact hasLaw_real_of_nnrealExpMeasure (measurable_shiftedInterRenewals hX α k) heval

/-- The shifted inter-renewal sequence `(shiftedInterRenewals X α · k)_{k ∈ ℕ}` is mutually
independent under i.i.d. `exp(λ)` inter-renewal times. -/
theorem iIndepFun_shiftedInterRenewals_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (α : ℝ≥0) :
    iIndepFun (fun k ω ↦ shiftedInterRenewals X α ω k) P := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  have := isProbabilityMeasure_nnrealExpMeasure hlam
  have hinf := hasLaw_shiftedInterRenewals_infinitePi_of_expMeasure hX hindep hlaw α
  have hk (k : ℕ) : HasLaw (fun ω ↦ shiftedInterRenewals X α ω k) (nnrealExpMeasure lam) P :=
    hasLaw_nnrealExpMeasure_of_real (measurable_shiftedInterRenewals hX α k)
      (hasLaw_shiftedInterRenewals_of_expMeasure hX hindep hlaw α k)
  exact (iIndepFun_iff_hasLaw_Pi_infinitePi hk hinf.aemeasurable).2 hinf

/-- Almost everywhere piecewise characterization of `Z_t^α` in terms of `shiftedInterRenewals`. -/
theorem startedTimingProcess_ae_eq_shifted
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (α t : ℝ≥0) :
    startedTimingProcess X α t =ᵐ[P]
      fun ω ↦ if t < shiftedInterRenewals X α ω 0 then α + t
        else timingProcess (fun k ω' ↦ shiftedInterRenewals X α ω' k) t ω := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  have hae_hit : ∀ᵐ ω ∂P, ∃ n : ℕ, α < X n ω :=
    ae_exists_gt_of_iid hX hindep (fun n ↦ (hlaw n).identDistrib_nnreal (hlaw 0))
      (measure_Ioi_nnreal_pos_of_expMeasure (hlaw 0) α)
  let lamNN : ℝ≥0 := ⟨lam, hlam.le⟩
  have hlawNN : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lamNN) P := hlaw
  filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure hindep hlawNN, hae_hit] with ω hω hhit
  exact startedTimingProcess_eq_of_hit hω hhit

/-- Marginal probability `P[Z_t^α ≤ z]` for an exponential timing process started at `α`. -/
theorem measureReal_startedTimingProcess_le_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (α t : ℝ≥0) (z : ℝ) :
    P.real {ω | (startedTimingProcess X α t ω : ℝ) ≤ z} =
      if z < 0 then 0
      else if z < t then 1 - Real.exp (-(lam * z))
      else if z < (t : ℝ) + α then 1 - Real.exp (-(lam * t))
      else 1 := by
  let W : ℕ → Ω → ℝ≥0 := fun k ω ↦ shiftedInterRenewals X α ω k
  have hWm : ∀ k, Measurable (W k) := fun k ↦ measurable_shiftedInterRenewals hX α k
  have hWind : iIndepFun W P := iIndepFun_shiftedInterRenewals_of_expMeasure hX hindep hlaw α
  have hWlaw : ∀ k, HasLaw (fun ω ↦ (W k ω : ℝ)) (expMeasure lam) P :=
    fun k ↦ hasLaw_shiftedInterRenewals_of_expMeasure hX hindep hlaw α k
  have hae : {ω | (startedTimingProcess X α t ω : ℝ) ≤ z} =ᵐ[P]
      {ω | ((if t < W 0 ω then α + t else timingProcess W t ω : ℝ≥0) : ℝ) ≤ z} := by
    filter_upwards [startedTimingProcess_ae_eq_shifted hX hindep hlaw α t] with ω hω
    dsimp only [W]; simp only [hω]
  rw [measureReal_congr hae]
  by_cases hz0 : z < 0
  · have h_empty :
        {ω | ((if t < W 0 ω then α + t else timingProcess W t ω : ℝ≥0) : ℝ) ≤ z} = ∅ :=
      eq_empty_of_forall_notMem fun _ (h : _ ≤ z) ↦ hz0.not_ge ((NNReal.coe_nonneg _).trans h)
    rw [h_empty, measureReal_empty, ite_eq_left_iff.mpr (fun h ↦ absurd hz0 h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz0)]
    by_cases hzt : z < t
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hzt h)]
      have hset :
          {ω | ((if t < W 0 ω then α + t else timingProcess W t ω : ℝ≥0) : ℝ) ≤ z} =
            {ω | (timingProcess W t ω : ℝ) ≤ z} := by
        ext ω; simp only [mem_ofPred_eq]
        split_ifs with ht
        · refine iff_of_false (not_le.2 (hzt.trans_le (by exact_mod_cast le_add_self))) ?_
          rw [timingProcess_eq_self_of_lt ht]; exact not_le.2 hzt
        · rfl
      rw [hset, measureReal_timingProcess_le_of_expMeasure hWm hWind hWlaw t z,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hz0),
        ite_eq_left_iff.mpr (fun h ↦ absurd hzt h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hzt)]
      have htz : (t : ℝ) ≤ z := not_lt.mp hzt
      by_cases hzta : z < (t : ℝ) + α
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hzta h)]
        have hset :
            {ω | ((if t < W 0 ω then α + t else timingProcess W t ω : ℝ≥0) : ℝ) ≤ z} =
              {ω | (W 0 ω : ℝ) ≤ t} := by
          ext ω; simp only [mem_ofPred_eq]
          split_ifs with ht
          · exact iff_of_false (not_le.2 (by simpa [NNReal.coe_add, add_comm] using hzta))
              (not_le.2 (by exact_mod_cast ht))
          · exact iff_of_true
              ((by exact_mod_cast timingProcess_le_self t ω : (timingProcess W t ω : ℝ) ≤ t).trans
                htz) (by exact_mod_cast not_lt.mp ht)
        rw [hset]; exact measureReal_le_of_hasLaw_expMeasure (hWlaw 0) t.coe_nonneg
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hzta)]
        have htaz : (t : ℝ) + α ≤ z := not_lt.mp hzta
        have h_univ :
            {ω | ((if t < W 0 ω then α + t else timingProcess W t ω : ℝ≥0) : ℝ) ≤ z} = univ := by
          refine eq_univ_of_forall fun ω ↦ ?_
          dsimp only [mem_ofPred_eq]; split_ifs
          · simpa [NNReal.coe_add, add_comm] using htaz
          · exact (by exact_mod_cast timingProcess_le_self t ω :
              (timingProcess W t ω : ℝ) ≤ t).trans htz
        rw [h_univ, probReal_univ]

/-- Cumulative distribution function of `Z_t^α` for exponential inter-renewal times. -/
theorem cdf_startedTimingProcess_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (α t : ℝ≥0) (z : ℝ) :
    cdf (P.map (fun ω ↦ (startedTimingProcess X α t ω : ℝ))) z =
      if z < 0 then 0
      else if z < t then 1 - Real.exp (-(lam * z))
      else if z < (t : ℝ) + α then 1 - Real.exp (-(lam * t))
      else 1 := by
  rw [Measure.cdf_map P _ (aemeasurable_startedTimingProcess_real hX hindep hlaw α t)]
  exact measureReal_startedTimingProcess_le_of_expMeasure hX hindep hlaw α t z

/-- Law characterization `Z_t^α ~ g(exp(λ))` where `g(x) = t + α` for `x > t` and `g(x) = x` for
`x ≤ t`. -/
theorem hasLaw_startedTimingProcess_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (α t : ℝ≥0) :
    HasLaw (fun ω ↦ (startedTimingProcess X α t ω : ℝ))
      ((expMeasure lam).map (fun x : ℝ ↦ if (t : ℝ) < x then (t : ℝ) + α else x)) P := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  have := isProbabilityMeasure_expMeasure hlam
  let g : ℝ → ℝ := fun x ↦ if (t : ℝ) < x then (t : ℝ) + α else x
  have hg : Measurable g := measurable_piecewise_add t α
  refine ⟨aemeasurable_startedTimingProcess_real hX hindep hlaw α t, Measure.eq_of_cdf _ _ ?_⟩
  ext z
  rw [cdf_startedTimingProcess_of_expMeasure hX hindep hlaw α t z,
    Measure.cdf_map (expMeasure lam) g hg.aemeasurable]
  by_cases hzt : z < (t : ℝ)
  · have hpre : g ⁻¹' Iic z = Iic z := by
      ext x; simp only [g, mem_preimage, mem_Iic]
      split_ifs with hx
      · exact iff_of_false (by linarith [α.coe_nonneg]) (not_le.2 (hzt.trans hx))
      · rfl
    rw [hpre, ← cdf_eq_real, cdf_expMeasure_eq hlam z]
    split_ifs <;> first | rfl | linarith
  · have hz0 : ¬ z < 0 := not_lt.mpr (t.coe_nonneg.trans (not_lt.mp hzt))
    have htz : (t : ℝ) ≤ z := not_lt.mp hzt
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz0), ite_eq_right_iff.mpr (fun h ↦ absurd h hzt)]
    by_cases hzta : z < (t : ℝ) + α
    · have hpre : g ⁻¹' Iic z = Iic (t : ℝ) := by
        ext x; simp only [g, mem_preimage, mem_Iic]
        split_ifs with hx
        · exact iff_of_false (not_le.2 hzta) (not_le.2 hx)
        · exact iff_of_true ((not_lt.mp hx).trans htz) (not_lt.mp hx)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hzta h), hpre, ← cdf_eq_real,
        cdf_expMeasure_eq hlam t, ite_eq_left_iff.mpr (fun h ↦ absurd t.coe_nonneg h)]
    · have htaz : (t : ℝ) + α ≤ z := not_lt.mp hzta
      have hpre : g ⁻¹' Iic z = univ := by
        ext x; simp only [g, mem_preimage, mem_Iic, mem_univ, iff_true]
        split_ifs with hx
        · exact htaz
        · exact (not_lt.mp hx).trans htz
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hzta), hpre, probReal_univ]

end Theorem1

section Remark6

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ≥0} {lam : ℝ}

/-- Atom at `t + α`: `P[Z_t^α = t + α] = e^{-λ t}` for exponential inter-renewal times. -/
theorem measureReal_startedTimingProcess_eq_add_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (α t : ℝ≥0) :
    P.real {ω | startedTimingProcess X α t ω = t + α} = Real.exp (-(lam * t)) := by
  let W : ℕ → Ω → ℝ≥0 := fun k ω ↦ shiftedInterRenewals X α ω k
  have hWlaw : HasLaw (fun ω ↦ (W 0 ω : ℝ)) (expMeasure lam) P :=
    hasLaw_shiftedInterRenewals_of_expMeasure hX hindep hlaw α 0
  have hae : {ω | startedTimingProcess X α t ω = t + α} =ᵐ[P] {ω | (t : ℝ) < (W 0 ω : ℝ)} := by
    filter_upwards [startedTimingProcess_ae_eq_shifted hX hindep hlaw α t,
      ae_pos_of_hasLaw_expMeasure hWlaw] with ω hω hW0
    have h0 : 0 < W 0 ω := by exact_mod_cast hW0
    rw [hω]; dsimp only [W]
    split_ifs with ht
    · exact iff_of_true (add_comm α t) (NNReal.coe_lt_coe.2 ht)
    · have hne : timingProcess W t ω ≠ t + α :=
        ((timingProcess_lt_self_of_le h0 (not_lt.mp ht)).trans_le le_self_add).ne
      exact iff_of_false hne fun h ↦ ht (NNReal.coe_lt_coe.1 h)
  rw [measureReal_congr hae]
  exact measureReal_Ioi_of_hasLaw_expMeasure hWlaw t.coe_nonneg

/-- `Z_t^α` has an atom at `z` if and only if `z = t + α` under exponential inter-renewal times. -/
theorem measure_startedTimingProcess_eq_ne_zero_iff_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (α t : ℝ≥0) (z : ℝ) :
    P {ω | (startedTimingProcess X α t ω : ℝ) = z} ≠ 0 ↔ z = (t : ℝ) + α := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  have := isProbabilityMeasure_expMeasure hlam
  let g : ℝ → ℝ := fun x ↦ if (t : ℝ) < x then (t : ℝ) + α else x
  have hg : Measurable g := measurable_piecewise_add t α
  rw [(hasLaw_startedTimingProcess_of_expMeasure hX hindep hlaw α t).measure_eq
    (p := fun y : ℝ ↦ y = z) (measurableSet_singleton z),
    ofPred_eq_eq_singleton, Measure.map_apply hg (measurableSet_singleton z)]
  by_cases hzeq : z = (t : ℝ) + α
  · subst hzeq
    have hsub : Ioi (t : ℝ) ⊆ g ⁻¹' {(t : ℝ) + α} := fun x hx ↦ by
      simp only [g, mem_preimage, mem_singleton_iff]
      exact ite_eq_left_iff.mpr (fun h ↦ absurd hx h)
    have hpos : 0 < expMeasure lam (Ioi (t : ℝ)) := by
      rw [measure_Ioi_expMeasure hlam t, ite_eq_left_iff.mpr (fun h ↦ absurd t.coe_nonneg h)]
      exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    exact iff_of_true (ne_of_gt (hpos.trans_le (measure_mono hsub))) rfl
  · have hsub : g ⁻¹' {z} ⊆ {z} := fun x hx ↦ by
      simp only [g, mem_preimage, mem_singleton_iff] at hx ⊢
      split_ifs at hx
      · exact absurd hx.symm hzeq
      · exact hx
    exact iff_of_false (not_not.mpr (measure_mono_null hsub (measure_singleton z))) hzeq

/-- As `t → ∞`, `Z_t^α` converges in distribution to `X_0 ~ exp(λ)`. -/
theorem tendstoInDistribution_startedTimingProcess_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (α : ℝ≥0) :
    TendstoInDistribution (fun (t : ℝ≥0) ω ↦ (startedTimingProcess X α t ω : ℝ))
      atTop (fun ω ↦ (X 0 ω : ℝ)) (fun _ ↦ P) P :=
  tendstoInDistribution_of_cdf_eventually_exp (hlaw 0)
    (fun t ↦ aemeasurable_startedTimingProcess_real hX hindep hlaw α t)
    fun t z hzt ↦ by
      rw [cdf_startedTimingProcess_of_expMeasure hX hindep hlaw α t z]
      split_ifs <;> rfl

private lemma measurable_firstExceedIndex_prod :
    Measurable (fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦ firstExceedIndex (fun n w ↦ w n) p.1 p.2) := by
  classical
  refine measurable_to_countable' fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · have hpre : (fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦ firstExceedIndex (fun n w ↦ w n) p.1 p.2) ⁻¹' {0} =
        (⋂ n : ℕ, {p : ℝ≥0 × (ℕ → ℝ≥0) | p.2 n ≤ p.1}) ∪
          {p : ℝ≥0 × (ℕ → ℝ≥0) | p.1 < p.2 0} := by
      ext p; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_iInter, mem_ofPred_eq]
      constructor
      · intro h0
        by_cases hex : ∃ n : ℕ, p.1 < p.2 n
        · right; simpa [h0] using
            firstExceedIndex_spec (X := fun (n : ℕ) (w : ℕ → ℝ≥0) ↦ w n) hex
        · left; exact fun n ↦ not_lt.mp fun h ↦ hex ⟨n, h⟩
      · rintro (hall | h0)
        · rw [firstExceedIndex_def, dite_eq_right (not_exists.mpr fun n ↦ not_lt.mpr (hall n))]
        · exact (firstExceedIndex_eq_iff (X := fun (n : ℕ) (w : ℕ → ℝ≥0) ↦ w n).mpr
            ⟨fun k hk ↦ absurd hk (Nat.not_lt_zero k), h0⟩).2
    rw [hpre]
    exact (MeasurableSet.iInter fun n ↦
      measurableSet_le ((measurable_pi_apply n).comp measurable_snd) measurable_fst).union
      (measurableSet_lt measurable_fst ((measurable_pi_apply 0).comp measurable_snd))
  · have hpre : (fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦ firstExceedIndex (fun n w ↦ w n) p.1 p.2) ⁻¹' {m} =
        (⋂ k : ℕ, ⋂ (_ : k < m), {p : ℝ≥0 × (ℕ → ℝ≥0) | p.2 k ≤ p.1}) ∩
          {p : ℝ≥0 × (ℕ → ℝ≥0) | p.1 < p.2 m} := by
      ext p; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
      constructor
      · intro h
        have hex : ∃ n : ℕ, p.1 < p.2 n := by
          by_contra hno
          rw [firstExceedIndex_def, dite_eq_right hno] at h; exact hm h.symm
        exact firstExceedIndex_eq_iff (X := fun (n : ℕ) (w : ℕ → ℝ≥0) ↦ w n).mp ⟨hex, h⟩
      · intro ⟨hmin, hlt⟩
        exact (firstExceedIndex_eq_iff (X := fun (n : ℕ) (w : ℕ → ℝ≥0) ↦ w n).mpr ⟨hmin, hlt⟩).2
    rw [hpre]
    exact (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le ((measurable_pi_apply k).comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst ((measurable_pi_apply m).comp measurable_snd))

/-- Stationary distribution: if `A₀ ~ exp(λ)` is independent of `(X_n)_{n ∈ ℕ}`, then
`Z_t^{A₀} ~ exp(λ)` for every `t ≥ 0`. -/
theorem hasLaw_startedTimingProcess_stationary_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {A₀ : Ω → ℝ≥0} (hA₀m : Measurable A₀)
    (hA₀ind : IndepFun A₀ (fun ω n ↦ X n ω) P)
    (hA₀law : HasLaw (fun ω ↦ (A₀ ω : ℝ)) (expMeasure lam) P) (t : ℝ≥0) :
    HasLaw (fun ω ↦ (startedTimingProcess X (A₀ ω) t ω : ℝ)) (expMeasure lam) P := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  have := isProbabilityMeasure_expMeasure hlam
  have := isProbabilityMeasure_nnrealExpMeasure hlam
  let Zs : ℕ → (ℝ≥0 × (ℕ → ℝ≥0)) → ℝ≥0 := fun k p ↦
    if k = 0 then p.2 (firstExceedIndex (fun n w ↦ w n) p.1 p.2) - p.1
    else p.2 (firstExceedIndex (fun n w ↦ w n) p.1 p.2 + k)
  have hZs (k : ℕ) : Measurable (Zs k) := by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [show Zs 0 = fun p ↦ p.2 (firstExceedIndex (fun n w ↦ w n) p.1 p.2) - p.1 from
        funext fun p ↦ by simp [Zs]]
      exact (measurable_snd.eval_index measurable_firstExceedIndex_prod).sub measurable_fst
    · rw [show Zs k = fun p ↦ p.2 (firstExceedIndex (fun n w ↦ w n) p.1 p.2 + k) from
        funext fun p ↦ by simp [Zs, hk]]
      exact measurable_snd.eval_index (measurable_firstExceedIndex_prod.add_const k)
  let Φ : ℝ≥0 × (ℕ → ℝ≥0) → ℝ≥0 := fun p ↦
    if t < Zs 0 p then p.1 + t else timingProcess Zs t p
  have hΦ : Measurable Φ :=
    Measurable.ite (measurableSet_lt measurable_const (hZs 0))
      (measurable_fst.add_const t) (measurable_timingProcess hZs t)
  have hZ_eq (α : ℝ≥0) (ω : Ω) (k : ℕ) :
      Zs k (α, fun n ↦ X n ω) = shiftedInterRenewals X α ω k := by
    cases k <;> simp [Zs, firstExceedIndex_def, shiftedInterRenewals_zero,
      shiftedInterRenewals_succ]
  have hΦ_eq (α : ℝ≥0) (ω : Ω) :
      Φ (α, fun n ↦ X n ω) =
        if t < shiftedInterRenewals X α ω 0 then α + t
        else timingProcess (fun k ω' ↦ shiftedInterRenewals X α ω' k) t ω := by
    have hT : timingProcess Zs t (α, fun n ↦ X n ω) =
        timingProcess (fun k ω' ↦ shiftedInterRenewals X α ω' k) t ω := by
      simp only [timingProcess_def, arrival_def]
      congr 1; ext u; simp only [mem_ofPred_eq]
      constructor <;> rintro ⟨n, hn, hu⟩ <;> exact ⟨n, by simpa [hZ_eq] using hn,
        by simpa [hZ_eq] using hu⟩
    simp only [Φ, hZ_eq α ω 0, hT]
  have hae_all : ∀ᵐ ω ∂P, ∀ M : ℕ, ∃ n : ℕ, (M : ℝ≥0) < X n ω := by
    rw [ae_all_iff]; intro M
    exact ae_exists_gt_of_iid hX hindep (fun n ↦ (hlaw n).identDistrib_nnreal (hlaw 0))
      (measure_Ioi_nnreal_pos_of_expMeasure (hlaw 0) M)
  let lamNN : ℝ≥0 := ⟨lam, hlam.le⟩
  have hlawNN : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lamNN) P := hlaw
  have hae_stat : (fun ω ↦ (startedTimingProcess X (A₀ ω) t ω : ℝ)) =ᵐ[P]
      fun ω ↦ (Φ (A₀ ω, fun n ↦ X n ω) : ℝ) := by
    filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure hindep hlawNN, hae_all] with ω hω hM
    obtain ⟨M, hAM⟩ := exists_nat_ge (A₀ ω)
    obtain ⟨n, hn⟩ := hM M
    rw [startedTimingProcess_eq_of_hit hω ⟨n, hAM.trans_lt hn⟩, hΦ_eq]
  have hXseq_m : Measurable (fun ω n ↦ X n ω) := Measurable.of_eval hX
  have hae_meas : AEMeasurable (fun ω ↦ (startedTimingProcess X (A₀ ω) t ω : ℝ)) P :=
    (hΦ.coe_nnreal_real.comp (hA₀m.prodMk hXseq_m)).aemeasurable.congr hae_stat.symm
  refine ⟨hae_meas, Measure.ext_of_Iic _ _ fun z ↦ ?_⟩
  have hmap_eq : P.map (fun ω ↦ (startedTimingProcess X (A₀ ω) t ω : ℝ)) =
      ((nnrealExpMeasure lam).prod (P.map (fun ω n ↦ X n ω))).map (fun p ↦ (Φ p : ℝ)) := by
    rw [Measure.map_congr hae_stat]
    have hcomp : (fun ω ↦ (Φ (A₀ ω, fun n ↦ X n ω) : ℝ)) =
        (fun p ↦ (Φ p : ℝ)) ∘ (fun ω ↦ (A₀ ω, fun n ↦ X n ω)) := rfl
    rw [hcomp, ← Measure.map_map hΦ.coe_nnreal_real (hA₀m.prodMk hXseq_m),
      hA₀ind.map_prod_eq_prod_map_map hA₀m.aemeasurable hXseq_m.aemeasurable,
      (hasLaw_nnrealExpMeasure_of_real hA₀m hA₀law).map_eq]
  rw [hmap_eq, Measure.map_apply hΦ.coe_nnreal_real measurableSet_Iic,
    Measure.prod_apply (hΦ.coe_nnreal_real measurableSet_Iic)]
  have hfiber (α : ℝ≥0) :
      (P.map (fun ω n ↦ X n ω)) (Prod.mk α ⁻¹' ((fun p ↦ (Φ p : ℝ)) ⁻¹' Iic z)) =
        ENNReal.ofReal (if z < 0 then 0
          else if z < t then 1 - Real.exp (-(lam * z))
          else if z < (t : ℝ) + α then 1 - Real.exp (-(lam * t))
          else 1) := by
    have hpre : Prod.mk α ⁻¹' ((fun p ↦ (Φ p : ℝ)) ⁻¹' Iic z) =
        (fun w : ℕ → ℝ≥0 ↦ (Φ (α, w) : ℝ)) ⁻¹' Iic z := rfl
    have hm_α : Measurable (fun w : ℕ → ℝ≥0 ↦ (Φ (α, w) : ℝ)) :=
      hΦ.coe_nnreal_real.comp (measurable_const.prodMk measurable_id)
    rw [hpre, Measure.map_apply hXseq_m (hm_α measurableSet_Iic)]
    have hae_α : (fun ω ↦ (Φ (α, fun n ↦ X n ω) : ℝ)) ⁻¹' Iic z =ᵐ[P]
        {ω | (startedTimingProcess X α t ω : ℝ) ≤ z} := by
      filter_upwards [startedTimingProcess_ae_eq_shifted hX hindep hlaw α t] with ω hω
      simp only [mem_preimage, mem_Iic, hΦ_eq, ← hω]
    have hpre_eq : ((fun ω n ↦ X n ω) ⁻¹' ((fun w ↦ (Φ (α, w) : ℝ)) ⁻¹' Iic z)) =
        (fun ω ↦ (Φ (α, fun n ↦ X n ω) : ℝ)) ⁻¹' Iic z := rfl
    rw [hpre_eq, measure_congr hae_α, ← ofReal_measureReal,
      measureReal_startedTimingProcess_le_of_expMeasure hX hindep hlaw α t z]
  simp_rw [hfiber]
  rw [← ofReal_cdf (expMeasure lam) z, cdf_expMeasure_eq hlam z]
  by_cases hz0 : z < 0
  · simp [hz0, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hz0))]
  · have hz_nonneg : 0 ≤ z := not_lt.mp hz0
    by_cases hzt : z < (t : ℝ)
    · simp [hz0, hzt, ite_eq_left_iff.mpr (fun h ↦ absurd hz_nonneg h)]
    · have htz : (t : ℝ) ≤ z := not_lt.mp hzt
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz_nonneg h)]
      let B : Set ℝ≥0 := {α : ℝ≥0 | z < (t : ℝ) + α}
      have hB : MeasurableSet B :=
        measurableSet_lt measurable_const (measurable_const.add measurable_coe_nnreal_real)
      have h_fn : (fun α : ℝ≥0 ↦ ENNReal.ofReal (if z < 0 then 0
          else if z < t then 1 - Real.exp (-(lam * z))
          else if z < (t : ℝ) + α then 1 - Real.exp (-(lam * t)) else 1)) =
          fun α : ℝ≥0 ↦ if α ∈ B then ENNReal.ofReal (1 - Real.exp (-(lam * t))) else 1 := by
        funext α; simp only [B, mem_ofPred_eq, hz0, hzt, ↓reduceIte]; split_ifs <;> simp
      rw [h_fn, ← lintegral_add_compl _ hB]
      have h1 : ∫⁻ α in B, (if α ∈ B then ENNReal.ofReal (1 - Real.exp (-(lam * t))) else 1)
          ∂nnrealExpMeasure lam =
          ENNReal.ofReal (1 - Real.exp (-(lam * t))) * nnrealExpMeasure lam B := by
        rw [setLIntegral_congr_fun hB (fun α hα ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hα h)),
          setLIntegral_const]
      have h2 : ∫⁻ α in Bᶜ, (if α ∈ B then ENNReal.ofReal (1 - Real.exp (-(lam * t))) else 1)
          ∂nnrealExpMeasure lam = nnrealExpMeasure lam Bᶜ := by
        rw [setLIntegral_congr_fun hB.compl
          (fun α hα ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hα))]; simp
      let u : ℝ≥0 := (z - (t : ℝ)).toNNReal
      have hu_coe : (u : ℝ) = z - (t : ℝ) := Real.coe_toNNReal _ (sub_nonneg.2 htz)
      have hB_eq : B = Ioi u := by
        ext α; simp only [B, mem_ofPred_eq, mem_Ioi, ← NNReal.coe_lt_coe, hu_coe]
        exact sub_lt_iff_lt_add'.symm
      have hpre_u : Real.toNNReal ⁻¹' Ioi u = Ioi (u : ℝ) := by
        ext x; simp [Real.lt_toNNReal_iff_coe_lt]
      have hB_meas : nnrealExpMeasure lam B = ENNReal.ofReal (Real.exp (-(lam * (z - t)))) := by
        rw [hB_eq, nnrealExpMeasure_def, Measure.map_apply measurable_real_toNNReal
          measurableSet_Ioi, hpre_u, measure_Ioi_expMeasure hlam (u : ℝ),
          ite_eq_left_iff.mpr (fun h ↦ absurd u.coe_nonneg h), hu_coe]
      have hBc_meas : nnrealExpMeasure lam Bᶜ =
          ENNReal.ofReal (1 - Real.exp (-(lam * (z - t)))) := by
        rw [measure_compl hB (measure_ne_top _ _), measure_univ, hB_meas,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
      have hsub1 : 0 ≤ 1 - Real.exp (-(lam * (t : ℝ))) :=
        sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hlam.le t.coe_nonneg)))
      have hsub2 : 0 ≤ 1 - Real.exp (-(lam * (z - (t : ℝ)))) :=
        sub_nonneg.2
          (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hlam.le (sub_nonneg.2 htz))))
      rw [h1, h2, hB_meas, hBc_meas, ← ENNReal.ofReal_mul hsub1,
        ← ENNReal.ofReal_add (mul_nonneg hsub1 (Real.exp_nonneg _)) hsub2]
      congr 1
      have hexp : Real.exp (-(lam * (t : ℝ))) * Real.exp (-(lam * (z - (t : ℝ)))) =
          Real.exp (-(lam * z)) := by rw [← Real.exp_add]; congr 1; ring
      linarith [hexp]

end Remark6

section Corollary2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ≥0} {lam : ℝ}

/-- `Z_t^α` is square-integrable (`MemLp · 2 P`) under i.i.d. `exp(λ)` inter-renewal times. -/
theorem memLp_startedTimingProcess_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (α t : ℝ≥0) :
    MemLp (fun ω ↦ (startedTimingProcess X α t ω : ℝ)) 2 P := by
  have hae_meas : AEStronglyMeasurable (fun ω ↦ (startedTimingProcess X α t ω : ℝ)) P :=
    (aemeasurable_startedTimingProcess_real hX hindep hlaw α t).aestronglyMeasurable
  have hbound : ∀ᵐ ω ∂P, ‖(startedTimingProcess X α t ω : ℝ)‖ ≤ (t : ℝ) + α := by
    filter_upwards [startedTimingProcess_ae_eq_shifted hX hindep hlaw α t] with ω hω
    rw [hω, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    split_ifs
    · exact_mod_cast le_of_eq (add_comm α t)
    · exact (by exact_mod_cast timingProcess_le_self t ω :
        (timingProcess (fun k ω' ↦ shiftedInterRenewals X α ω' k) t ω : ℝ) ≤ t).trans
        (le_add_of_nonneg_right α.coe_nonneg)
  exact MemLp.of_bound hae_meas ((t : ℝ) + α) hbound

private lemma integral_Ioi_exp_density {lam : ℝ} (hlam : 0 < lam) (t : ℝ≥0) :
    ∫ x in Ioi (t : ℝ), lam * Real.exp (-(lam * x)) = Real.exp (-(lam * t)) := by
  have := isProbabilityMeasure_expMeasure hlam
  have hind := integral_expMeasure_eq_integral_Ioi hlam ((Ioi (t : ℝ)).indicator (1 : ℝ → ℝ))
  have heq : ∫ x, (Ioi (t : ℝ)).indicator (1 : ℝ → ℝ) x ∂expMeasure lam =
      Real.exp (-(lam * t)) := by
    rw [integral_indicator_one measurableSet_Ioi,
      measureReal_Ioi_expMeasure hlam t, ite_eq_left_iff.mpr (fun h ↦ absurd t.coe_nonneg h)]
  rw [heq] at hind
  have hfun : (fun x : ℝ ↦ (lam * Real.exp (-(lam * x))) •
        (Ioi (t : ℝ)).indicator (1 : ℝ → ℝ) x) =
      (Ioi (t : ℝ)).indicator (fun x : ℝ ↦ lam * Real.exp (-(lam * x))) := by
    funext x; by_cases hx : x ∈ Ioi (t : ℝ) <;> simp [hx]
  rw [hfun, setIntegral_indicator measurableSet_Ioi,
    Ioi_inter_Ioi, max_eq_right t.coe_nonneg] at hind
  exact hind.symm

private lemma integral_Ioc_mul_exp {lam : ℝ} (hlam : 0 < lam) (t : ℝ≥0) :
    ∫ x in Ioc (0 : ℝ) t, lam * Real.exp (-(lam * x)) * x =
      1 / lam - ((t : ℝ) + 1 / lam) * Real.exp (-(lam * t)) := by
  rw [← intervalIntegral.integral_of_le t.coe_nonneg]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun x : ℝ ↦ -((x + 1 / lam) * Real.exp (-(lam * x))))
        (lam * Real.exp (-(lam * x)) * x) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ ↦ x + 1 / lam) 1 x := (hasDerivAt_id x).add_const (1 / lam)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(lam * x)))
        (Real.exp (-(lam * x)) * (-lam)) x := by
      simpa [neg_mul] using (hasDerivAt_const_mul (-lam) (x := x)).exp
    convert (h1.mul h2).neg using 1; field_simp; ring
  have hcont : Continuous (fun x : ℝ ↦ lam * Real.exp (-(lam * x)) * x) :=
    (continuous_const.mul (continuous_const.mul continuous_id).neg.rexp).mul continuous_id
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)]
  simp; ring

private lemma integral_Ioc_sq_mul_exp {lam : ℝ} (hlam : 0 < lam) (t : ℝ≥0) :
    ∫ x in Ioc (0 : ℝ) t, lam * Real.exp (-(lam * x)) * x ^ 2 =
      2 / lam ^ 2 - ((t : ℝ) ^ 2 + 2 * t / lam + 2 / lam ^ 2) * Real.exp (-(lam * t)) := by
  rw [← intervalIntegral.integral_of_le t.coe_nonneg]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun x : ℝ ↦ -((x ^ 2 + 2 * x / lam + 2 / lam ^ 2) * Real.exp (-(lam * x))))
        (lam * Real.exp (-(lam * x)) * x ^ 2) x := by
    intro x _
    have h1 := ((hasDerivAt_pow 2 x).add ((hasDerivAt_const_mul (2 : ℝ)).div_const lam)).add_const
      (2 / lam ^ 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(lam * x)))
        (Real.exp (-(lam * x)) * (-lam)) x := by
      simpa [neg_mul] using (hasDerivAt_const_mul (-lam) (x := x)).exp
    convert (h1.mul h2).neg using 1; simp; field_simp; ring
  have hcont : Continuous (fun x : ℝ ↦ lam * Real.exp (-(lam * x)) * x ^ 2) :=
    (continuous_const.mul (continuous_const.mul continuous_id).neg.rexp).mul (continuous_pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)]
  simp; ring

private lemma memLp_piecewise_expMeasure {lam : ℝ} (hlam : 0 < lam) (t α : ℝ≥0) :
    MemLp (fun x : ℝ ↦ if (t : ℝ) < x then (t : ℝ) + α else x) 2 (expMeasure lam) := by
  have := isProbabilityMeasure_expMeasure hlam
  refine MemLp.of_bound (measurable_piecewise_add t α).aestronglyMeasurable ((t : ℝ) + α) ?_
  filter_upwards [ae_pos_expMeasure lam] with x hx
  rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
  split_ifs <;> linarith [α.coe_nonneg]

private lemma integral_expMeasure_piecewise {lam : ℝ} (hlam : 0 < lam) (t : ℝ≥0) (c : ℝ)
    (f : ℝ → ℝ) (hf_int : Integrable (fun x : ℝ ↦ if (t : ℝ) < x then c else f x)
      (expMeasure lam)) :
    ∫ x, (if (t : ℝ) < x then c else f x) ∂expMeasure lam =
      (∫ x in Ioc (0 : ℝ) t, lam * Real.exp (-(lam * x)) * f x) +
        c * Real.exp (-(lam * t)) := by
  have hint_Ioi := (integrable_expMeasure_iff_integrableOn_Ioi hlam _).1 hf_int
  rw [integral_expMeasure_eq_integral_Ioi hlam _, ← Ioc_union_Ioi_eq_Ioi t.coe_nonneg,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_Ioi.mono_set Ioc_subset_Ioi_self) (hint_Ioi.mono_set (Ioi_subset_Ioi t.coe_nonneg))]
  have hIoc_eq : EqOn (fun x : ℝ ↦ (lam * Real.exp (-(lam * x))) •
        (if (t : ℝ) < x then c else f x))
      (fun x : ℝ ↦ lam * Real.exp (-(lam * x)) * f x) (Ioc 0 t) := fun x hx ↦ by
    dsimp only; rw [smul_eq_mul, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hx.2))]
  have hIoi_eq : EqOn (fun x : ℝ ↦ (lam * Real.exp (-(lam * x))) •
        (if (t : ℝ) < x then c else f x))
      (fun x : ℝ ↦ lam * Real.exp (-(lam * x)) * c) (Ioi t) := fun x hx ↦ by
    dsimp only; rw [smul_eq_mul, ite_eq_left_iff.mpr (fun h ↦ absurd (mem_Ioi.1 hx) h)]
  rw [setIntegral_congr_fun measurableSet_Ioc hIoc_eq,
    setIntegral_congr_fun measurableSet_Ioi hIoi_eq, integral_mul_const,
    integral_Ioi_exp_density hlam t, mul_comm (Real.exp (-(lam * t))) c]

/-- Expectation `𝔼[Z_t^α] = (1/λ)(1 - e^{-λ t}) + α e^{-λ t}` under i.i.d. `exp(λ)` inter-renewal
times. -/
theorem integral_startedTimingProcess_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (α t : ℝ≥0) :
    ∫ ω, (startedTimingProcess X α t ω : ℝ) ∂P =
      (1 / lam) * (1 - Real.exp (-(lam * t))) + (α : ℝ) * Real.exp (-(lam * t)) := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  have := isProbabilityMeasure_expMeasure hlam
  have hlawZ := hasLaw_startedTimingProcess_of_expMeasure hX hindep hlaw α t
  let g : ℝ → ℝ := fun x ↦ if (t : ℝ) < x then (t : ℝ) + α else x
  have hg : Measurable g := measurable_piecewise_add t α
  have hint_g := (memLp_piecewise_expMeasure hlam t α).integrable one_le_two
  have hid : ∫ x, x ∂((expMeasure lam).map g) = ∫ x, g x ∂expMeasure lam := by
    simpa only [id_eq] using integral_map hg.aemeasurable continuous_id.aestronglyMeasurable
  change P[fun ω ↦ (startedTimingProcess X α t ω : ℝ)] = _
  rw [hlawZ.integral_eq, hid]
  dsimp only [g]
  rw [integral_expMeasure_piecewise hlam t ((t : ℝ) + α) (fun x : ℝ ↦ x) hint_g,
    integral_Ioc_mul_exp hlam t]
  ring

/-- Variance formula for `Z_t^α` under i.i.d. `exp(λ)` inter-renewal times. -/
theorem variance_startedTimingProcess_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (α t : ℝ≥0) :
    Var[fun ω ↦ (startedTimingProcess X α t ω : ℝ); P] =
      (1 / lam ^ 2) * (1 + Real.exp (-(t * lam)) *
          ((α : ℝ) ^ 2 * lam ^ 2 + 2 * t * α * lam ^ 2 - 2 * α * lam - 2 * t * lam) +
        Real.exp (-(2 * t * lam)) * (2 * α * lam - 1 - (α : ℝ) ^ 2 * lam ^ 2)) := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  have := isProbabilityMeasure_expMeasure hlam
  have hmem := memLp_startedTimingProcess_of_expMeasure hX hindep hlaw α t
  have hlawZ := hasLaw_startedTimingProcess_of_expMeasure hX hindep hlaw α t
  let g : ℝ → ℝ := fun x ↦ if (t : ℝ) < x then (t : ℝ) + α else x
  have hg : Measurable g := measurable_piecewise_add t α
  have hsq_eq : (fun x : ℝ ↦ g x ^ 2) =
      fun x : ℝ ↦ if (t : ℝ) < x then ((t : ℝ) + α) ^ 2 else x ^ 2 := by
    funext x; dsimp [g]; split_ifs <;> rfl
  have hint_sq : Integrable (fun x : ℝ ↦ if (t : ℝ) < x then ((t : ℝ) + α) ^ 2 else x ^ 2)
      (expMeasure lam) := by
    rw [← hsq_eq]; exact (memLp_piecewise_expMeasure hlam t α).integrable_sq
  have hsq : ∫ ω, (startedTimingProcess X α t ω : ℝ) ^ 2 ∂P =
      2 / lam ^ 2 - ((t : ℝ) ^ 2 + 2 * t / lam + 2 / lam ^ 2) * Real.exp (-(lam * t)) +
        ((t : ℝ) + α) ^ 2 * Real.exp (-(lam * t)) := by
    change P[(fun x : ℝ ↦ x ^ 2) ∘ (fun ω ↦ (startedTimingProcess X α t ω : ℝ))] = _
    rw [hlawZ.integral_comp (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable,
      integral_map hg.aemeasurable (continuous_pow 2).aestronglyMeasurable, hsq_eq,
      integral_expMeasure_piecewise hlam t (((t : ℝ) + α) ^ 2) (fun x : ℝ ↦ x ^ 2) hint_sq,
      integral_Ioc_sq_mul_exp hlam t]
  rw [variance_eq_sub hmem]
  change ∫ ω, (startedTimingProcess X α t ω : ℝ) ^ 2 ∂P -
      (∫ ω, (startedTimingProcess X α t ω : ℝ) ∂P) ^ 2 = _
  rw [hsq, integral_startedTimingProcess_of_expMeasure hX hindep hlaw α t,
    show Real.exp (-(2 * (t : ℝ) * lam)) =
      Real.exp (-(lam * (t : ℝ))) * Real.exp (-(lam * (t : ℝ))) by
      rw [← Real.exp_add]; congr 1; ring,
    show Real.exp (-((t : ℝ) * lam)) = Real.exp (-(lam * (t : ℝ))) by congr 1; ring]
  field_simp; ring

end Corollary2

end Papers.arxiv_2412_14066
