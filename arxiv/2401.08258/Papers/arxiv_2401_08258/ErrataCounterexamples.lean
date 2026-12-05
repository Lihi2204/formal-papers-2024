module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Popovski, "Time, Simultaneity, and
   Causality in Wireless Networks with Sensing and Communications", arXiv:2401.08258 (v1),
   https://arxiv.org/abs/2401.08258. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08258.CausalOrderingBounds
public import Papers.arxiv_2401_08258.ExamplesAndLatency
public import Papers.arxiv_2401_08258.UniformWindowProbability
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples and Intended-Domain Non-Vacuity

This module provides explicit Lean 4 counterexamples on genuine continuous and discrete carriers
for five mathematical discrepancies in Petar Popovski, *"Time, Simultaneity, and Causality in
Wireless Networks with Sensing and Communications"* (`arXiv:2401.08258v1`), together with their
repaired statements and joint non-vacuity witnesses on a continuous product probability space with
independent exponential transmission times and a uniform Temporal Window of Integration (TWI)
offset, under standard Lean axioms.

## Main declarations

- **Section 3.2 Case 2, eq. (22) mitigation-window boundary discrepancy**:
  - `erratum_eq22_boundary_counterexample`
- **Section 4.2, eq. (31) cumulative-time recurrence discrepancy**:
  - `erratum_eq31_counterexample`
  - `erratum_eq31_repaired`
- **Appendix B, eq. (42) conditional-independence discrepancy**:
  - `erratum_appendixB_markov_counterexample`
- **Section 6.1, eq. (34) unclamped TWI crossing-probability discrepancy**:
  - `erratum_eq34_unclamped_counterexample`
  - `erratum_eq34_exponential_counterexample`
- **Section 6.1 numerical latency budget discrepancy**:
  - `erratum_sec61_budget_counterexample`
  - `erratum_sec61_budget_repaired`
- **Intended-domain joint non-vacuity witnesses**:
  - `intendedDomain_twi_and_exponential_witness`
  - `intendedDomain_pairwise_exp_and_latency_witness`

## Source correspondence

- **Section 3.2 Case 2, eq. (22) (`\label{eq:WminDIGPHY}`)**: Uniform-offset counterexample on
  `Uniform(0, 2]` showing that at equality `W = T_max - T_s - τ_amin - τ_smin = 2` with
  attainable boundary values `φ_s = 0` and `T_AB = T_max`, the violation probability equals `1`.
- **Section 4.2, eq. (31) (`\label{eq:Ckk+1Event}`)**: Counterexample and repaired equivalence
  `T k ≤ τ k + T (k + 1)` for adjacent chain arrival ordering `t_k ≤ t_{k+1}`.
- **Appendix B, eq. (42) (`\label{sec:ProofTheorem1}`)**:
  Continuous i.i.d. uniform counterexample on `Fin 4 → ℝ` showing
  `Pr[t_2 ≤ t_3 | t_0 ≤ t_1, t_1 ≤ t_2] = 1/4` and `Pr[t_2 ≤ t_3 | t_1 ≤ t_2] = 1/3` (`1/4 ≠ 1/3`),
  while confirming the repaired monotone-covariance bound `1/4 ≤ 1/2 = Pr[t_2 ≤ t_3]`.
- **Section 6.1, eq. (34)**: Continuous product-space counterexamples on `ℝ × ℝ` with
  `ω ~ Unif(0, 1]`: for `T ~ Unif(1, 2]`, `Pr[1 < ω + T] = 1 ≠ 3/2 = E[T] / 1` while confirming
  `Pr[1 < ω + T] = E[min 1 (T / 1)]`; for `T ~ Exp(1)`, `Pr[1 < T] = e^{-1} ≠ 1 = E[T] / 1` and
  `Pr[1 < ω + T] = E[min 1 (T / 1)] < 1 = E[T] / 1`.
- **Section 6.1 latency budget example**: Counterexample showing `τ_s - τ_a = 20 ms` and
  `T_s = 10 ms` yield `T_s + τ_a + τ_s = 40 ms ≠ 30 ms`, and the repaired identity under
  `τ_s + τ_a = 20 ms`.
- **Intended-domain continuous system**: Joint satisfaction of all independence, positivity,
  exponential-law, and uniform-offset hypotheses on `(Fin 3 → ℝ) × ℝ` together with concrete
  instantiations of the zero-window chain bound, the TWI Hölder bound, the $N$-input
  simultaneity violation integral formula, the unsynchronized TWI crossing expectation upper
  bound, the pairwise exponential-tail lower/upper bounds, the i.i.d. $N$-chain pairwise upper
  bound, and the all-pairs and supremum Theorem 2 bounds.

## Formalization notes

All five source discrepancies in `arXiv:2401.08258v1` are disproved on genuine carriers satisfying
all standing assumptions of the paper and paired with their repaired statements.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2401_08258

/-! ### Erratum 1: Section 4.2, Eq. (31) Adjacent Arrival Inequality -/

/-- Counterexample showing that `chainArrivalTime T τ 0 ≤ τ 0 + chainArrivalTime T τ 1` does
not imply `chainArrivalTime T τ 0 ≤ chainArrivalTime T τ 1`: for positive transmission times
`T 0 = 3`, `T i = 1` (`i ≥ 1`) and positive inter-event times `τ k = 1`, cumulative arrival times
satisfy `chainArrivalTime T τ 0 = 3 ≤ 1 + 2 = τ 0 + chainArrivalTime T τ 1`, yet `3 ≤ 2` fails. -/
theorem erratum_eq31_counterexample :
    ∃ T τ : ℕ → ℝ, (∀ k, 0 < τ k) ∧ (∀ i, 0 < T i) ∧
      chainArrivalTime T τ 0 ≤ τ 0 + chainArrivalTime T τ 1 ∧
      ¬ chainArrivalTime T τ 0 ≤ chainArrivalTime T τ 1 := by
  refine ⟨fun i ↦ if i = 0 then 3 else 1, fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs <;> norm_num
  · rw [chainArrivalTime_zero, chainArrivalTime_apply, Finset.sum_range_one]
    norm_num
  · rw [chainArrivalTime_zero, chainArrivalTime_apply, Finset.sum_range_one]
    norm_num

/-- Equivalent per-hop characterization of adjacent cumulative arrival ordering: for any
transmission times `T` and inter-event action times `τ`,
`chainArrivalTime T τ k ≤ chainArrivalTime T τ (k + 1)` holds if and only if
`T k ≤ τ k + T (k + 1)`. -/
theorem erratum_eq31_repaired :
    ∀ (T τ : ℕ → ℝ) (k : ℕ),
      chainArrivalTime T τ k ≤ chainArrivalTime T τ (k + 1) ↔ T k ≤ τ k + T (k + 1) :=
  chainArrivalTime_le_succ_iff

/-! ### Erratum 2: Appendix B, Eq. (42) Conditional Independence in Proof of Theorem 1 -/

private noncomputable def unitPiMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ TauCeti.Probability.uniformMeasure 0 1

private instance instIsProbabilityMeasure_unitPiMeasure (n : ℕ) :
    IsProbabilityMeasure (unitPiMeasure n) := by
  rw [unitPiMeasure]
  infer_instance

private def monotonePrefixSet : (n : ℕ) → ℝ → Set (Fin n → ℝ)
  | 0, _ => Set.univ
  | n + 1, u =>
      {x : Fin (n + 1) → ℝ |
        (∀ j : Fin n, x j.castSucc ≤ x j.succ) ∧ x (Fin.last n) ≤ u}

private lemma measurableSet_monotonePrefixSet (n : ℕ) (u : ℝ) :
    MeasurableSet (monotonePrefixSet n u) := by
  cases n with
  | zero =>
    exact MeasurableSet.univ
  | succ n =>
    have heq : monotonePrefixSet (n + 1) u =
        (⋂ j : Fin n, {x : Fin (n + 1) → ℝ | x j.castSucc ≤ x j.succ}) ∩
          {x : Fin (n + 1) → ℝ | x (Fin.last n) ≤ u} := by
      ext x
      simp only [monotonePrefixSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    refine MeasurableSet.inter (MeasurableSet.iInter fun j ↦ ?_) ?_
    · exact measurableSet_le (measurable_pi_apply j.castSucc) (measurable_pi_apply j.succ)
    · exact measurableSet_le (measurable_pi_apply (Fin.last n)) measurable_const

private lemma snoc_mem_monotonePrefixSet_iff (n : ℕ) (u v : ℝ) (y : Fin n → ℝ) :
    Fin.snoc y v ∈ monotonePrefixSet (n + 1) u ↔ v ≤ u ∧ y ∈ monotonePrefixSet n v := by
  cases n with
  | zero =>
    simp only [monotonePrefixSet, Set.mem_ofPred_eq, Set.mem_univ, and_true, Fin.snoc_last]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ Fin.elim0 j, h⟩⟩
  | succ r =>
    let s : Fin (r + 2) → ℝ := Fin.snoc y v
    change s ∈ monotonePrefixSet (r + 2) u ↔ v ≤ u ∧ y ∈ monotonePrefixSet (r + 1) v
    simp only [monotonePrefixSet, Set.mem_ofPred_eq]
    have hslast : s (Fin.last (r + 1)) = v := @Fin.snoc_last (r + 1) (fun _ ↦ ℝ) v y
    rw [hslast, Fin.forall_fin_succ']
    have hcast : ∀ k : Fin r,
        (s k.castSucc.castSucc ≤ s k.castSucc.succ) ↔ (y k.castSucc ≤ y k.succ) := fun k ↦ by
      have h1 : s k.castSucc.castSucc = y k.castSucc :=
        @Fin.snoc_castSucc (r + 1) (fun _ ↦ ℝ) v y k.castSucc
      have h2 : s k.castSucc.succ = y k.succ := by
        have h := @Fin.snoc_castSucc (r + 1) (fun _ ↦ ℝ) v y k.succ
        rw [← Fin.succ_castSucc] at h
        exact h
      rw [h1, h2]
    have hlast : (s (Fin.last r).castSucc ≤ s (Fin.last r).succ) ↔ (y (Fin.last r) ≤ v) := by
      have h1 : s (Fin.last r).castSucc = y (Fin.last r) :=
        @Fin.snoc_castSucc (r + 1) (fun _ ↦ ℝ) v y (Fin.last r)
      have h2 : s (Fin.last r).succ = v := by
        rw [Fin.succ_last]
        exact hslast
      rw [h1, h2]
    simp_rw [hcast, hlast]
    tauto

private lemma unitPiMeasure_monotonePrefixSet (n : ℕ) :
    ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      unitPiMeasure n (monotonePrefixSet n u) = ENNReal.ofReal (u ^ n / (Nat.factorial n : ℝ)) := by
  induction n with
  | zero =>
    intro u _ _
    simp [monotonePrefixSet]
  | succ n ih =>
    intro u hu0 hu1
    let μ₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    have hmp : MeasurePreserving e (unitPiMeasure (n + 1)) (μ₀.prod (unitPiMeasure n)) := by
      simpa [unitPiMeasure, μ₀, e] using
        measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ₀) (Fin.last n)
    have hmeas : MeasurableSet (monotonePrefixSet (n + 1) u) :=
      measurableSet_monotonePrefixSet (n + 1) u
    have hpre_meas : MeasurableSet (e.symm ⁻¹' monotonePrefixSet (n + 1) u) :=
      hmeas.preimage e.symm.measurable
    have hpre_eq : e.symm ⁻¹' monotonePrefixSet (n + 1) u =
        {q : ℝ × (Fin n → ℝ) | q.1 ≤ u ∧ q.2 ∈ monotonePrefixSet n q.1} := by
      ext q
      rcases q with ⟨v, y⟩
      have hsymm : e.symm (v, y) = Fin.snoc y v := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [e]
        · intro j
          simp [e, Fin.snoc_castSucc]
      rw [Set.mem_preimage, hsymm, snoc_mem_monotonePrefixSet_iff]
      rfl
    have hpre_id :
        e ⁻¹' (e.symm ⁻¹' monotonePrefixSet (n + 1) u) = monotonePrefixSet (n + 1) u := by
      ext x
      simp
    have hmap_apply : unitPiMeasure (n + 1) (monotonePrefixSet (n + 1) u) =
        (μ₀.prod (unitPiMeasure n)) (e.symm ⁻¹' monotonePrefixSet (n + 1) u) := by
      rw [← hmp.map_eq, MeasurableEquiv.map_apply, hpre_id]
    rw [hmap_apply, Measure.prod_apply hpre_meas]
    let g : ℝ → ℝ := fun v ↦ if v ∈ Set.Ioc 0 u then v ^ n / (Nat.factorial n : ℝ) else 0
    have hg_nonneg : ∀ v : ℝ, 0 ≤ g v := by
      intro v
      dsimp only [g]
      by_cases hv : v ∈ Set.Ioc 0 u
      · rw [ite_eq_left hv]
        have hv0 : 0 ≤ v := hv.1.le
        positivity
      · rw [ite_eq_right hv]
    have hae_eq :
        (fun v : ℝ ↦
          (unitPiMeasure n) (Prod.mk v ⁻¹' (e.symm ⁻¹' monotonePrefixSet (n + 1) u))) =ᵐ[μ₀]
        fun v : ℝ ↦ ENNReal.ofReal (g v) := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with v hv
      have hv_pos : 0 < v := hv.1
      have hv_le1 : v ≤ 1 := hv.2
      have hslice : Prod.mk v ⁻¹' (e.symm ⁻¹' monotonePrefixSet (n + 1) u) =
          if v ≤ u then monotonePrefixSet n v else ∅ := by
        rw [hpre_eq]
        ext y
        by_cases hvu : v ≤ u <;> simp [hvu]
      rw [hslice]
      dsimp only [g]
      by_cases hvu : v ≤ u
      · have hmem : v ∈ Set.Ioc 0 u := ⟨hv_pos, hvu⟩
        rw [ite_eq_left hvu, ite_eq_left hmem, ih v hv_pos.le hv_le1]
      · have hnmem : v ∉ Set.Ioc 0 u := fun h ↦ hvu h.2
        rw [ite_eq_right hvu, ite_eq_right hnmem, measure_empty, ENNReal.ofReal_zero]
    rw [lintegral_congr_ae hae_eq]
    have hg_intOn : IntegrableOn g (Set.Ioc 0 1) := by
      have hcont : ContinuousOn (fun v : ℝ ↦ v ^ n / (Nat.factorial n : ℝ)) (Set.Icc 0 1) :=
        ((continuous_pow n).div_const _).continuousOn
      have hint_ioc : IntegrableOn (fun v : ℝ ↦ v ^ n / (Nat.factorial n : ℝ)) (Set.Ioc 0 1) :=
        hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hind_int : IntegrableOn
          ((Set.Ioc 0 u).indicator fun v : ℝ ↦ v ^ n / (Nat.factorial n : ℝ)) (Set.Ioc 0 1) :=
        hint_ioc.indicator measurableSet_Ioc
      refine hind_int.congr_fun (fun v _ ↦ ?_) measurableSet_Ioc
      dsimp only [g]
      by_cases hv : v ∈ Set.Ioc 0 u
      · rw [ite_eq_left hv, Set.indicator_of_mem hv]
      · rw [ite_eq_right hv, Set.indicator_of_notMem hv]
    have hg_int : Integrable g μ₀ := TauCeti.Probability.integrable_uniformMeasure hg_intOn
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nonneg)]
    congr 1
    rw [TauCeti.Probability.integral_uniformMeasure zero_le_one]
    simp only [sub_zero, inv_one, one_smul]
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hg_eq_ind : Set.EqOn g
        ((Set.Ioc 0 u).indicator fun v : ℝ ↦ v ^ n / (Nat.factorial n : ℝ)) (Set.Ioc 0 1) := by
      intro v _
      dsimp only [g]
      by_cases hv : v ∈ Set.Ioc 0 u
      · rw [ite_eq_left hv, Set.indicator_of_mem hv]
      · rw [ite_eq_right hv, Set.indicator_of_notMem hv]
    rw [setIntegral_congr_fun measurableSet_Ioc hg_eq_ind,
      setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_right hu1),
      ← intervalIntegral.integral_of_le hu0, intervalIntegral.integral_div, integral_pow]
    have hzero : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (Nat.succ_ne_zero n)
    rw [hzero, sub_zero, Nat.factorial_succ]
    push_cast
    field_simp

private lemma unitPiMeasure_chain_real (n : ℕ) :
    (unitPiMeasure n).real
        {x : Fin n → ℝ | ∀ j : Fin (n - 1), x ⟨j, by omega⟩ ≤ x ⟨j + 1, by omega⟩} =
      1 / (Nat.factorial n : ℝ) := by
  cases n with
  | zero =>
    have huniv :
        {x : Fin 0 → ℝ | ∀ j : Fin (0 - 1), x ⟨j, by omega⟩ ≤ x ⟨j + 1, by omega⟩} =
          Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro j
      exact Fin.elim0 j
    rw [huniv, probReal_univ]
    norm_num
  | succ n =>
    let A : Set (Fin (n + 1) → ℝ) :=
      {x : Fin (n + 1) → ℝ | ∀ j : Fin n, x ⟨j, by omega⟩ ≤ x ⟨j + 1, by omega⟩}
    have hA_ae : A =ᵐ[unitPiMeasure (n + 1)] monotonePrefixSet (n + 1) 1 := by
      have hae_last : ∀ᵐ x ∂unitPiMeasure (n + 1), x (Fin.last n) ∈ Set.Ioc (0 : ℝ) 1 := by
        have hmp := measurePreserving_eval
          (fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure 0 1) (Fin.last n)
        exact ae_of_ae_map hmp.aemeasurable
          (by rw [hmp.map_eq]; exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure)
      filter_upwards [hae_last] with x hx
      simp only [A, monotonePrefixSet, Set.mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨fun j ↦ h j, hx.2⟩
      · rintro ⟨h, _⟩ j
        exact h j
    change (unitPiMeasure (n + 1)).real A = 1 / (Nat.factorial (n + 1) : ℝ)
    rw [measureReal_congr hA_ae, measureReal_def,
      unitPiMeasure_monotonePrefixSet (n + 1) 1 zero_le_one le_rfl,
      ENNReal.toReal_ofReal (by positivity), one_pow]

private lemma unitPiMeasure_map_injective {n m : ℕ} (σ : Fin m → Fin n)
    (hσ : Function.Injective σ) :
    (unitPiMeasure n).map (fun (x : Fin n → ℝ) (j : Fin m) ↦ x (σ j)) = unitPiMeasure m := by
  have hind : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) ↦ x i) (unitPiMeasure n) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hind_sub : iIndepFun (fun (j : Fin m) (x : Fin n → ℝ) ↦ x (σ j)) (unitPiMeasure n) :=
    hind.precomp hσ
  have hm : ∀ j : Fin m, AEMeasurable (fun x : Fin n → ℝ ↦ x (σ j)) (unitPiMeasure n) :=
    fun j ↦ (measurable_pi_apply (σ j)).aemeasurable
  rw [hind_sub.map_fun_eq_pi_map hm]
  congr 1
  ext j : 1
  exact (measurePreserving_eval
    (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) (σ j)).map_eq

/-- Counterexample disproving the Markov conditional-independence equality for adjacent ordering
events: for four i.i.d. `Uniform(0, 1]` arrival times `t 0, t 1, t 2, t 3` on `Fin 4 → ℝ`,
conditioning on `t 0 ≤ t 1 ∧ t 1 ≤ t 2` yields `(P[| {ω | t 0 ω ≤ t 1 ω ∧ t 1 ω ≤ t 2 ω}]).real
{ω | t 2 ω ≤ t 3 ω} = 1 / 4`, whereas conditioning only on `t 1 ≤ t 2` yields
`(P[| {ω | t 1 ω ≤ t 2 ω}]).real {ω | t 2 ω ≤ t 3 ω} = 1 / 3` (`1 / 4 ≠ 1 / 3`), while confirming
the monotone-covariance bound `1 / 4 ≤ 1 / 2 = P.real {ω | t 2 ω ≤ t 3 ω}`. -/
theorem erratum_appendixB_markov_counterexample :
    let P : Measure (Fin 4 → ℝ) :=
      Measure.pi fun _ ↦ TauCeti.Probability.uniformMeasure 0 1
    let t : Fin 4 → (Fin 4 → ℝ) → ℝ := fun i ω ↦ ω i
    IsProbabilityMeasure P ∧
      iIndepFun t P ∧
      (∀ i, Measurable (t i)) ∧
      (∀ i, 0 ≤ᵐ[P] t i) ∧
      P.real {ω | t 2 ω ≤ t 3 ω} = 1 / 2 ∧
      (P[| {ω | t 0 ω ≤ t 1 ω ∧ t 1 ω ≤ t 2 ω}]).real {ω | t 2 ω ≤ t 3 ω} = 1 / 4 ∧
      (P[| {ω | t 1 ω ≤ t 2 ω}]).real {ω | t 2 ω ≤ t 3 ω} = 1 / 3 ∧
      (P[| {ω | t 0 ω ≤ t 1 ω ∧ t 1 ω ≤ t 2 ω}]).real {ω | t 2 ω ≤ t 3 ω} ≠
        (P[| {ω | t 1 ω ≤ t 2 ω}]).real {ω | t 2 ω ≤ t 3 ω} ∧
      (P[| {ω | t 0 ω ≤ t 1 ω ∧ t 1 ω ≤ t 2 ω}]).real {ω | t 2 ω ≤ t 3 ω} ≤
        P.real {ω | t 2 ω ≤ t 3 ω} := by
  intro P t
  have hP_eq : P = unitPiMeasure 4 := rfl
  have hProb : IsProbabilityMeasure P := by
    rw [hP_eq]
    infer_instance
  have hind : iIndepFun t P := by
    rw [hP_eq]
    exact iIndepFun_pi fun _ ↦ aemeasurable_id
  have ht_meas : ∀ i : Fin 4, Measurable (t i) := fun i ↦ measurable_pi_apply i
  have ht_nonneg : ∀ i : Fin 4, 0 ≤ᵐ[P] t i := by
    intro i
    have hmp : MeasurePreserving (t i) P (TauCeti.Probability.uniformMeasure 0 1) := by
      rw [hP_eq]
      exact measurePreserving_eval (fun _ : Fin 4 ↦ TauCeti.Probability.uniformMeasure 0 1) i
    have hae : ∀ᵐ ω ∂P, t i ω ∈ Set.Ioc (0 : ℝ) 1 :=
      ae_of_ae_map hmp.aemeasurable
        (by rw [hmp.map_eq]; exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure)
    filter_upwards [hae] with ω hω
    exact hω.1.le
  have h_sub_chain : ∀ {m : ℕ} (σ : Fin m → Fin 4), Function.Injective σ →
      P.real {ω | ∀ j : Fin (m - 1), t (σ ⟨j, by omega⟩) ω ≤ t (σ ⟨j + 1, by omega⟩) ω} =
        1 / (Nat.factorial m : ℝ) := by
    intro m σ hσ
    let φ : (Fin 4 → ℝ) → (Fin m → ℝ) := fun ω j ↦ ω (σ j)
    have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (σ j)
    let S : Set (Fin m → ℝ) :=
      {x : Fin m → ℝ | ∀ j : Fin (m - 1), x ⟨j, by omega⟩ ≤ x ⟨j + 1, by omega⟩}
    have hS_meas : MeasurableSet S := by
      have hEq : S = ⋂ j : Fin (m - 1),
          {x : Fin m → ℝ | x ⟨j, by omega⟩ ≤ x ⟨j + 1, by omega⟩} := by
        ext x
        simp [S]
      rw [hEq]
      exact MeasurableSet.iInter fun j ↦
        measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
    have hpre : {ω | ∀ j : Fin (m - 1), t (σ ⟨j, by omega⟩) ω ≤ t (σ ⟨j + 1, by omega⟩) ω} =
        φ ⁻¹' S := rfl
    rw [hpre, measureReal_def, ← Measure.map_apply hφ_meas hS_meas]
    have hmap : P.map φ = unitPiMeasure m := by
      rw [hP_eq]
      exact unitPiMeasure_map_injective σ hσ
    rw [hmap, ← measureReal_def]
    exact unitPiMeasure_chain_real m
  have hP23 : P.real {ω | t 2 ω ≤ t 3 ω} = 1 / 2 := by
    have h := h_sub_chain (![2, 3] : Fin 2 → Fin 4) (by decide)
    have hset : {ω | t 2 ω ≤ t 3 ω} =
        {ω | ∀ j : Fin (2 - 1), t ((![2, 3] : Fin 2 → Fin 4) ⟨j, by omega⟩) ω ≤
          t ((![2, 3] : Fin 2 → Fin 4) ⟨j + 1, by omega⟩) ω} := by
      ext ω
      simp
    rw [hset, h]
    norm_num
  have hP12 : P.real {ω | t 1 ω ≤ t 2 ω} = 1 / 2 := by
    have h := h_sub_chain (![1, 2] : Fin 2 → Fin 4) (by decide)
    have hset : {ω | t 1 ω ≤ t 2 ω} =
        {ω | ∀ j : Fin (2 - 1), t ((![1, 2] : Fin 2 → Fin 4) ⟨j, by omega⟩) ω ≤
          t ((![1, 2] : Fin 2 → Fin 4) ⟨j + 1, by omega⟩) ω} := by
      ext ω
      simp
    rw [hset, h]
    norm_num
  have hP123 : P.real {ω | t 1 ω ≤ t 2 ω ∧ t 2 ω ≤ t 3 ω} = 1 / 6 := by
    have h := h_sub_chain (![1, 2, 3] : Fin 3 → Fin 4) (by decide)
    have hset : {ω | t 1 ω ≤ t 2 ω ∧ t 2 ω ≤ t 3 ω} =
        {ω | ∀ j : Fin (3 - 1), t ((![1, 2, 3] : Fin 3 → Fin 4) ⟨j, by omega⟩) ω ≤
          t ((![1, 2, 3] : Fin 3 → Fin 4) ⟨j + 1, by omega⟩) ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Fin.forall_iff]
      constructor
      · rintro ⟨h1, h2⟩ k hk
        interval_cases k
        · exact h1
        · exact h2
      · intro h
        have h0 := h 0 (by decide)
        have h1 := h 1 (by decide)
        simp only [Fin.mk_zero, Fin.isValue, Matrix.cons_val_zero, Nat.zero_add] at h0 h1
        exact ⟨h0, h1⟩
    rw [hset, h]
    norm_num
  have hP012 : P.real {ω | t 0 ω ≤ t 1 ω ∧ t 1 ω ≤ t 2 ω} = 1 / 6 := by
    have h := h_sub_chain (![0, 1, 2] : Fin 3 → Fin 4) (by decide)
    have hset : {ω | t 0 ω ≤ t 1 ω ∧ t 1 ω ≤ t 2 ω} =
        {ω | ∀ j : Fin (3 - 1), t ((![0, 1, 2] : Fin 3 → Fin 4) ⟨j, by omega⟩) ω ≤
          t ((![0, 1, 2] : Fin 3 → Fin 4) ⟨j + 1, by omega⟩) ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Fin.forall_iff]
      constructor
      · rintro ⟨h1, h2⟩ k hk
        interval_cases k
        · exact h1
        · exact h2
      · intro h
        have h0 := h 0 (by decide)
        have h1 := h 1 (by decide)
        simp only [Fin.mk_zero, Fin.isValue, Matrix.cons_val_zero, Nat.zero_add] at h0 h1
        exact ⟨h0, h1⟩
    rw [hset, h]
    norm_num
  have hP0123 : P.real {ω | (t 0 ω ≤ t 1 ω ∧ t 1 ω ≤ t 2 ω) ∧ t 2 ω ≤ t 3 ω} = 1 / 24 := by
    have h := h_sub_chain (id : Fin 4 → Fin 4) Function.injective_id
    have hset : {ω | (t 0 ω ≤ t 1 ω ∧ t 1 ω ≤ t 2 ω) ∧ t 2 ω ≤ t 3 ω} =
        {ω | ∀ j : Fin (4 - 1), t (id ⟨j, by omega⟩) ω ≤ t (id ⟨j + 1, by omega⟩) ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, id_eq, Fin.forall_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩ k hk
        interval_cases k
        · exact h1
        · exact h2
        · exact h3
      · intro h
        exact ⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩
    rw [hset, h]
    norm_num
  have hA012_meas : MeasurableSet {ω | t 0 ω ≤ t 1 ω ∧ t 1 ω ≤ t 2 ω} :=
    (measurableSet_le (ht_meas 0) (ht_meas 1)).inter (measurableSet_le (ht_meas 1) (ht_meas 2))
  have hA12_meas : MeasurableSet {ω | t 1 ω ≤ t 2 ω} :=
    measurableSet_le (ht_meas 1) (ht_meas 2)
  have hcond_012 :
      (P[| {ω | t 0 ω ≤ t 1 ω ∧ t 1 ω ≤ t 2 ω}]).real {ω | t 2 ω ≤ t 3 ω} = 1 / 4 := by
    rw [measureReal_def, cond_apply hA012_meas P {ω | t 2 ω ≤ t 3 ω},
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
    have hinter : {ω | t 0 ω ≤ t 1 ω ∧ t 1 ω ≤ t 2 ω} ∩ {ω | t 2 ω ≤ t 3 ω} =
        {ω | (t 0 ω ≤ t 1 ω ∧ t 1 ω ≤ t 2 ω) ∧ t 2 ω ≤ t 3 ω} := by
      ext ω
      simp
    rw [hinter, hP012, hP0123]
    norm_num
  have hcond_12 :
      (P[| {ω | t 1 ω ≤ t 2 ω}]).real {ω | t 2 ω ≤ t 3 ω} = 1 / 3 := by
    rw [measureReal_def, cond_apply hA12_meas P {ω | t 2 ω ≤ t 3 ω},
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
    have hinter : {ω | t 1 ω ≤ t 2 ω} ∩ {ω | t 2 ω ≤ t 3 ω} =
        {ω | t 1 ω ≤ t 2 ω ∧ t 2 ω ≤ t 3 ω} := by
      ext ω
      simp
    rw [hinter, hP12, hP123]
    norm_num
  refine ⟨hProb, hind, ht_meas, ht_nonneg, hP23, hcond_012, hcond_12, ?_, ?_⟩
  · rw [hcond_012, hcond_12]
    norm_num
  · rw [hcond_012, hP23]
    norm_num

/-! ### Erratum 3: Section 6.1, Eq. (34) Unsynchronized TWI Crossing Probability -/

private lemma eq34_clamped_formula {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ} (hW : 0 < W) {ω T : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure 0 W) P)
    (hTm : Measurable T) (hT_nonneg : 0 ≤ᵐ[P] T) (hind : IndepFun T ω P) :
    P.real {η | W < ω η + T η} = ∫ η, min 1 (T η / W) ∂P := by
  let μω : Measure ℝ := TauCeti.Probability.uniformMeasure 0 W
  have hProbUnif : IsProbabilityMeasure μω :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hW
  have hmap : P.map (fun η ↦ (T η, ω η)) = (P.map T).prod μω := by
    rw [hind.map_prod_eq_prod_map_map hTm.aemeasurable hω.aemeasurable, hω.map_eq]
  let S : Set (ℝ × ℝ) := {q | W < q.2 + q.1}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_snd.add measurable_fst)
  have hpre : {η | W < ω η + T η} = (fun η ↦ (T η, ω η)) ⁻¹' S := rfl
  rw [hpre, measureReal_def,
    ← Measure.map_apply_of_aemeasurable (hTm.aemeasurable.prodMk hω.aemeasurable) hS,
    hmap, Measure.prod_apply hS]
  have hslice_ae : (fun t : ℝ ↦ μω (Prod.mk t ⁻¹' S)) =ᵐ[P.map T]
      fun t : ℝ ↦ ENNReal.ofReal (min 1 (t / W)) := by
    have hT_ae_map : ∀ᵐ t ∂(P.map T), 0 ≤ t := by
      rw [ae_map_iff hTm.aemeasurable measurableSet_Ici]
      exact hT_nonneg
    filter_upwards [hT_ae_map] with t ht
    have hslice_eq : Prod.mk t ⁻¹' S = Set.Ioi (W - t) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi, S]
      constructor <;> intro h <;> linarith
    rw [hslice_eq]
    by_cases htW : t ≤ W
    · have hIoi_ae : Set.Ioi (W - t) =ᵐ[μω] Set.Ici (W - t) := by
        have hsing : μω {W - t} = 0 := by
          rw [TauCeti.Probability.uniformMeasure_apply]
          have hle : volume ({W - t} ∩ Set.Ioc 0 W) ≤ volume ({W - t} : Set ℝ) :=
            measure_mono Set.inter_subset_left
          rw [Real.volume_singleton] at hle
          rw [nonpos_iff_eq_zero.mp hle, mul_zero]
        exact Ioi_ae_eq_Ici' hsing
      rw [measure_congr hIoi_ae, TauCeti.Probability.uniformMeasure_Ici hW (by linarith),
        sub_zero, sub_sub_cancel, min_eq_right ((div_le_one hW).mpr htW)]
    · push Not at htW
      have huniv_ae : Set.Ioi (W - t) =ᵐ[μω] Set.univ := by
        filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with w hw
        simp only [Set.mem_Ioi, Set.mem_univ, iff_true]
        linarith [hw.1]
      rw [measure_congr huniv_ae, measure_univ,
        min_eq_left ((one_le_div hW).mpr htW.le), ENNReal.ofReal_one]
  rw [lintegral_congr_ae hslice_ae]
  let g : ℝ → ℝ := fun t ↦ min 1 (t / W)
  have hg_meas : Measurable g :=
    measurable_const.min (measurable_id.div_const W)
  have hg_nonneg : ∀ᵐ t ∂(P.map T), 0 ≤ g t := by
    have hT_ae_map : ∀ᵐ t ∂(P.map T), 0 ≤ t := by
      rw [ae_map_iff hTm.aemeasurable measurableSet_Ici]
      exact hT_nonneg
    filter_upwards [hT_ae_map] with t ht
    exact le_min zero_le_one (div_nonneg ht hW.le)
  have hg_int : Integrable g (P.map T) := by
    have hProbMap : IsProbabilityMeasure (P.map T) :=
      ⟨by rw [Measure.map_apply hTm .univ, Set.preimage_univ, measure_univ]⟩
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 ?_
    filter_upwards [hg_nonneg] with t ht
    rw [Real.norm_of_nonneg ht]
    exact min_le_left 1 (t / W)
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hg_nonneg),
    integral_map hTm.aemeasurable hg_meas.aestronglyMeasurable]

/-- Counterexample showing that the unclamped expectation `(∫ η, T η ∂P) / W` can strictly
exceed the unsynchronized window-crossing probability: for `T ~ Uniform(1, 2]` independent of
`ω ~ Uniform(0, 1]` on `ℝ × ℝ` with window duration `W = 1`, `T` is nonnegative and integrable
with `(∫ η, T η ∂P) / 1 = 3 / 2 > 1`, whereas `P.real {η | 1 < ω η + T η} = 1` and equals
the clamped expectation `∫ η, min 1 (T η / 1) ∂P`. -/
theorem erratum_eq34_unclamped_counterexample :
    let P : Measure (ℝ × ℝ) :=
      (TauCeti.Probability.uniformMeasure 1 2).prod (TauCeti.Probability.uniformMeasure 0 1)
    let T : ℝ × ℝ → ℝ := Prod.fst
    let ω : ℝ × ℝ → ℝ := Prod.snd
    IsProbabilityMeasure P ∧
      HasLaw ω (TauCeti.Probability.uniformMeasure 0 1) P ∧
      IndepFun T ω P ∧
      0 ≤ᵐ[P] T ∧
      Integrable T P ∧
      P.real {η | 1 < ω η + T η} = 1 ∧
      (∫ η, T η ∂P) / 1 = 3 / 2 ∧
      1 < (∫ η, T η ∂P) / 1 ∧
      P.real {η | 1 < ω η + T η} ≠ (∫ η, T η ∂P) / 1 ∧
      P.real {η | 1 < ω η + T η} = ∫ η, min 1 (T η / 1) ∂P := by
  intro P T ω
  let μT : Measure ℝ := TauCeti.Probability.uniformMeasure 1 2
  let μω : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hProbT : IsProbabilityMeasure μT :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hProbω : IsProbabilityMeasure μω :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  have hProb : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (μT.prod μω)
    infer_instance
  have hmp_fst : MeasurePreserving T P μT := measurePreserving_fst
  have hmp_snd : MeasurePreserving ω P μω := measurePreserving_snd
  have hLaw_ω : HasLaw ω μω P := hmp_snd.hasLaw
  have hind : IndepFun T ω P := indepFun_prod measurable_id measurable_id
  have hT_Ioc : ∀ᵐ η ∂P, T η ∈ Set.Ioc 1 2 :=
    ae_of_ae_map hmp_fst.aemeasurable
      (by rw [hmp_fst.map_eq]; exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure)
  have hω_Ioc : ∀ᵐ η ∂P, ω η ∈ Set.Ioc 0 1 :=
    ae_of_ae_map hmp_snd.aemeasurable
      (by rw [hmp_snd.map_eq]; exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure)
  have hT_nonneg : 0 ≤ᵐ[P] T := by
    filter_upwards [hT_Ioc] with η hη
    change (0 : ℝ) ≤ T η
    linarith [hη.1]
  have hT_int : Integrable T P := by
    have hid_int : Integrable (fun x : ℝ ↦ x) μT := by
      refine TauCeti.Probability.integrable_uniformMeasure ?_
      exact continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [← hmp_fst.map_eq] at hid_int
    change Integrable ((fun x : ℝ ↦ x) ∘ Prod.fst) P
    exact hid_int.comp_measurable measurable_fst
  have hprob_eq : P.real {η | 1 < ω η + T η} = 1 := by
    have hae_univ : ({η | 1 < ω η + T η} : Set (ℝ × ℝ)) =ᵐ[P] Set.univ := by
      filter_upwards [hT_Ioc, hω_Ioc] with η hηT hηω
      simp only [Set.mem_univ, iff_true]
      linarith [hηT.1, hηω.1]
    rw [measureReal_congr hae_univ, probReal_univ]
  have hint_eq : (∫ η, T η ∂P) / 1 = 3 / 2 := by
    rw [div_one]
    change (∫ η : ℝ × ℝ, η.1 ∂(μT.prod μω)) = 3 / 2
    rw [integral_fun_fst (fun x : ℝ ↦ x), probReal_univ, one_smul,
      TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]
    norm_num
  have hclamped : P.real {η | 1 < ω η + T η} = ∫ η, min 1 (T η / 1) ∂P :=
    eq34_clamped_formula zero_lt_one hLaw_ω measurable_fst hT_nonneg hind
  refine ⟨hProb, hLaw_ω, hind, hT_nonneg, hT_int, hprob_eq, hint_eq, ?_, ?_, hclamped⟩
  · rw [hint_eq]
    norm_num
  · rw [hprob_eq, hint_eq]
    norm_num

/-- Continuous exponential counterexample to the unclamped eq. (34) formula: for
`T ~ expMeasure 1` independent of `ω ~ Uniform(0, 1]` on `ℝ × ℝ` with window duration `W = 1`,
`T` is nonnegative and integrable with `(∫ η, T η ∂P) / 1 = 1`, whereas
`P.real {η | 1 < T η} = Real.exp (-1) ≠ 1` and the clamped crossing probability satisfies
`P.real {η | 1 < ω η + T η} = ∫ η, min 1 (T η / 1) ∂P < (∫ η, T η ∂P) / 1`. -/
theorem erratum_eq34_exponential_counterexample :
    let P : Measure (ℝ × ℝ) :=
      (expMeasure 1).prod (TauCeti.Probability.uniformMeasure 0 1)
    let T : ℝ × ℝ → ℝ := Prod.fst
    let ω : ℝ × ℝ → ℝ := Prod.snd
    IsProbabilityMeasure P ∧
      HasLaw T (expMeasure 1) P ∧
      HasLaw ω (TauCeti.Probability.uniformMeasure 0 1) P ∧
      IndepFun T ω P ∧
      0 ≤ᵐ[P] T ∧
      Integrable T P ∧
      (∫ η, T η ∂P) / 1 = 1 ∧
      P.real {η | 1 < T η} = Real.exp (-1) ∧
      P.real {η | 1 < T η} ≠ (∫ η, T η ∂P) / 1 ∧
      P.real {η | 1 < ω η + T η} = ∫ η, min 1 (T η / 1) ∂P ∧
      P.real {η | 1 < ω η + T η} < (∫ η, T η ∂P) / 1 := by
  intro P T ω
  let μT : Measure ℝ := expMeasure 1
  let μω : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hProbT : IsProbabilityMeasure μT := isProbabilityMeasure_expMeasure zero_lt_one
  have hProbω : IsProbabilityMeasure μω :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  have hProb : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (μT.prod μω)
    infer_instance
  have hmp_fst : MeasurePreserving T P μT := measurePreserving_fst
  have hmp_snd : MeasurePreserving ω P μω := measurePreserving_snd
  have hLaw_T : HasLaw T (expMeasure 1) P := hmp_fst.hasLaw
  have hLaw_ω : HasLaw ω (TauCeti.Probability.uniformMeasure 0 1) P := hmp_snd.hasLaw
  have hind : IndepFun T ω P := indepFun_prod measurable_id measurable_id
  have hT_pos : ∀ᵐ η ∂P, 0 < T η := TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hLaw_T
  have hT_nonneg : 0 ≤ᵐ[P] T := hT_pos.mono fun _ h ↦ h.le
  have hT_int : Integrable T P := by
    have hid_int : Integrable (fun x : ℝ ↦ x) μT := by
      simpa only [pow_one] using
        TauCeti.Probability.integrable_pow_expMeasure (zero_lt_one : (0 : ℝ) < 1) 1
    rw [← hmp_fst.map_eq] at hid_int
    change Integrable ((fun x : ℝ ↦ x) ∘ Prod.fst) P
    exact hid_int.comp_measurable measurable_fst
  have hint_eq : (∫ η, T η ∂P) / 1 = 1 := by
    rw [div_one]
    change (∫ η : ℝ × ℝ, η.1 ∂(μT.prod μω)) = 1
    rw [integral_fun_fst (fun x : ℝ ↦ x), probReal_univ, one_smul,
      TauCeti.Probability.integral_id_expMeasure (zero_lt_one : (0 : ℝ) < 1), inv_one]
  have hT_tail : P.real {η | 1 < T η} = Real.exp (-1) := by
    rw [hLaw_T.measureReal_eq (p := fun x : ℝ ↦ 1 < x) measurableSet_Ioi]
    change (expMeasure 1).real (Set.Ioi 1) = Real.exp (-1)
    rw [TauCeti.Probability.measureReal_Ioi_expMeasure (zero_lt_one : (0 : ℝ) < 1) 1]
    split_ifs with h
    · rw [one_mul]
    · exact absurd zero_le_one h
  have hT_tail_ne : P.real {η | 1 < T η} ≠ (∫ η, T η ∂P) / 1 := by
    rw [hT_tail, hint_eq]
    exact (Real.exp_lt_one_iff.mpr (by norm_num)).ne
  have hclamped : P.real {η | 1 < ω η + T η} = ∫ η, min 1 (T η / 1) ∂P :=
    unsyncTwiCrossing_prob_eq_integral zero_lt_one hLaw_ω measurable_fst.aemeasurable
      hT_nonneg hind
  have hlt : P.real {η | 1 < ω η + T η} < (∫ η, T η ∂P) / 1 := by
    have hmin_meas : Measurable fun η : ℝ × ℝ ↦ min 1 (T η / 1) :=
      measurable_const.min (measurable_fst.div_const 1)
    have hmin_int : Integrable (fun η ↦ min 1 (T η / 1)) P := by
      refine hT_int.mono hmin_meas.aestronglyMeasurable ?_
      filter_upwards [hT_nonneg] with η hnn
      have hnn' : (0 : ℝ) ≤ T η := hnn
      have hmin_nn : 0 ≤ min 1 (T η / 1) := le_min zero_le_one (div_nonneg hnn' zero_le_one)
      rw [Real.norm_of_nonneg hmin_nn, Real.norm_of_nonneg hnn', div_one]
      exact min_le_right 1 (T η)
    let g : ℝ × ℝ → ℝ := fun η ↦ T η - min 1 (T η / 1)
    have hg_int : Integrable g P := hT_int.sub hmin_int
    have hg_nonneg : 0 ≤ᵐ[P] g := Filter.Eventually.of_forall fun η ↦ by
      have hle : min 1 (T η / 1) ≤ T η := by
        rw [div_one]
        exact min_le_right 1 (T η)
      exact sub_nonneg.mpr hle
    have hsub_supp : {η : ℝ × ℝ | 1 < T η} ⊆ Function.support g := by
      intro η hη
      have hT1 : 1 < T η := hη
      have hmin_eq : min 1 (T η / 1) = 1 := by
        rw [div_one, min_eq_left hT1.le]
      have hg_ne : g η ≠ 0 := by
        dsimp only [g]
        rw [hmin_eq]
        linarith
      exact Function.mem_support.mpr hg_ne
    have hP_pos : 0 < P {η | 1 < T η} := by
      have hreal_pos : 0 < (P {η | 1 < T η}).toReal := by
        rw [← measureReal_def, hT_tail]
        exact Real.exp_pos (-1)
      exact (ENNReal.toReal_pos_iff.mp hreal_pos).1
    have hsupp_pos : 0 < P (Function.support g) :=
      lt_of_lt_of_le hP_pos (measure_mono hsub_supp)
    have hg_pos : 0 < ∫ η, g η ∂P :=
      (integral_pos_iff_support_of_nonneg_ae hg_nonneg hg_int).mpr hsupp_pos
    have hg_sub : ∫ η, g η ∂P = (∫ η, T η ∂P) - ∫ η, min 1 (T η / 1) ∂P :=
      integral_sub hT_int hmin_int
    linarith
  exact ⟨hProb, hLaw_T, hLaw_ω, hind, hT_nonneg, hT_int, hint_eq, hT_tail, hT_tail_ne,
    hclamped, hlt⟩

/-! ### Erratum 4: Section 6.1 Numerical Latency Budget -/

/-- Counterexample showing that `τ_s - τ_a = 20 / 1000` and `T_s = 10 / 1000` do not imply
`T_s + τ_a + τ_s = 30 / 1000`: positive physical durations `τ_a = 5 / 1000` (`5 ms`),
`τ_s = 25 / 1000` (`25 ms`), `T_s = 10 / 1000` (`10 ms`), and `T_AB = 35 / 1000` (`35 ms`)
satisfy `τ_s - τ_a = 20 / 1000` and `T_s = 10 / 1000`, yet `T_s + τ_a + τ_s = 40 / 1000 ≠
30 / 1000`, so `T_AB = 35 ms` avoids causality violation
(`case2DigitalTime T_AB < case2SensingTime τ_s τ_a 0 T_s`) even though `30 / 1000 < T_AB`. -/
theorem erratum_sec61_budget_counterexample :
    ∃ τ_a τ_s T_s T_AB : ℝ,
      0 < τ_a ∧ 0 < τ_s ∧ 0 < T_s ∧ 0 < T_AB ∧
      τ_s - τ_a = 20 / 1000 ∧
      T_s = 10 / 1000 ∧
      T_s + τ_a + τ_s = 40 / 1000 ∧
      T_s + τ_a + τ_s ≠ 30 / 1000 ∧
      30 / 1000 < T_AB ∧
      T_AB < T_s + τ_a + τ_s ∧
      case2DigitalTime T_AB < case2SensingTime τ_s τ_a 0 T_s := by
  refine ⟨5 / 1000, 25 / 1000, 10 / 1000, 35 / 1000, ?_⟩
  simp only [case2DigitalTime_apply, case2SensingTime_apply]
  norm_num

/-- Latency budget threshold identity: when the sum of action and sensing propagation delays is
`τ_s + τ_a = 20 / 1000` and `T_s = 10 / 1000`, the causality-violation threshold `T_s + τ_a + τ_s`
equals `30 / 1000`. -/
theorem erratum_sec61_budget_repaired :
    ∀ {τ_a τ_s T_s : ℝ},
      τ_s + τ_a = 20 / 1000 → T_s = 10 / 1000 → T_s + τ_a + τ_s = 30 / 1000 := by
  intro τ_a τ_s T_s hτ hT
  linarith

/-! ### Erratum 5: Section 3.2 Case 2, Eq. (22) Mitigation-Window Boundary -/

/-- Counterexample showing that non-strict equality at the digital-triggers-physical mitigation
boundary `W = T_max - T_s - τ_amin - τ_smin` does not force violation probability below `1`: with
positive durations `τ_amin = 1`, `τ_smin = 1`, `T_s = 1`, `T_max = 5`, `W = 2`, attainable
boundary choices `φ_s = 0` and `T_AB = T_max`, and uniform TWI offset `ω ~ Uniform(0, 2]`, the
arrival gap equals `W` and the causality-violation probability equals `1`. -/
theorem erratum_eq22_boundary_counterexample :
    let W : ℝ := 2
    let P : Measure ℝ := TauCeti.Probability.uniformMeasure 0 W
    let τ_amin : ℝ := 1
    let τ_smin : ℝ := 1
    let T_s : ℝ := 1
    let T_max : ℝ := 5
    let φ_s : ℝ := 0
    let T_AB : ℝ := T_max
    0 < W ∧ 0 < τ_amin ∧ 0 < τ_smin ∧ 0 < T_s ∧ 0 ≤ φ_s ∧ φ_s < T_s ∧
      T_AB ≤ T_max ∧ W = T_max - T_s - τ_amin - τ_smin ∧
      P.real {η | shiftedCausalityViolation W η
        (case2DigitalTime T_AB) (case2SensingTime τ_smin τ_amin φ_s T_s)} = 1 := by
  intro W P τ_amin τ_smin T_s T_max φ_s T_AB
  have hProb : IsProbabilityMeasure P :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num [W])
  have hW_eq : W = 0 + W := by ring
  have hid : HasLaw id (TauCeti.Probability.uniformMeasure 0 (0 + W)) P := by
    simpa only [← hW_eq] using (HasLaw.id : HasLaw id P P)
  have hprob :
      P.real {η | shiftedCausalityViolation W η
        (case2DigitalTime T_AB) (case2SensingTime τ_smin τ_amin φ_s T_s)} = 1 := by
    change P.real {η | shiftedCausalityViolation W (id η)
      (case2DigitalTime T_AB) (case2SensingTime τ_smin τ_amin φ_s T_s)} = 1
    rw [case2CausalityViolation_prob (by norm_num [W] : (0 : ℝ) < W) 0 hid]
    simp only [case2DigitalTime_apply, case2SensingTime_apply, T_AB, T_max, T_s, τ_amin,
      τ_smin, φ_s, W]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, by norm_num, le_rfl,
    by norm_num, hprob⟩

/-! ### Intended-Domain Joint Non-Vacuity Witness -/

/-- Intended-domain joint non-vacuity witness on the continuous product probability space
`Ω := (Fin 3 → ℝ) × ℝ` equipped with `P := (Measure.pi fun _ ↦ expMeasure 2).prod
(TauCeti.Probability.uniformMeasure 0 1)`: the three exponential rate-`2` transmission times `T i`
are mutually independent, almost surely positive, and independent of the `Uniform(0, 1]` TWI offset
`ω`, simultaneously satisfying all hypotheses of the zero-window chain bound, the TWI Hölder
bound, and the $N$-input simultaneity violation integral formula. -/
theorem intendedDomain_twi_and_exponential_witness :
    let Ω : Type := (Fin 3 → ℝ) × ℝ
    let P : Measure Ω :=
      (Measure.pi fun _ ↦ expMeasure 2).prod (TauCeti.Probability.uniformMeasure 0 1)
    let T : Fin 3 → Ω → ℝ := fun i η ↦ η.1 i
    let TSeq : ℕ → Ω → ℝ := fun k η ↦ T ⟨k % 3, Nat.mod_lt k (by decide)⟩ η
    let ω : Ω → ℝ := Prod.snd
    let W : ℝ := 1
    let τ : ℕ → ℝ := fun _ ↦ 1
    let tChain : Fin 3 → Ω → ℝ := fun i η ↦ chainArrivalTime (fun k ↦ TSeq k η) τ i
    IsProbabilityMeasure P ∧
      iIndepFun T P ∧
      (∀ i, HasLaw (T i) (expMeasure 2) P) ∧
      (∀ i, ∀ᵐ η ∂P, 0 < T i η) ∧
      HasLaw ω (TauCeti.Probability.uniformMeasure 0 1) P ∧
      IndepFun (fun η i ↦ T i η) ω P ∧
      P.real {η | noCausalityViolationZeroWindow 3
        (fun i ↦ chainArrivalTime (fun k ↦ TSeq k η) τ i)} ≤
        ∏ k : Fin (3 - 1), P.real {η | TSeq k η ≤ τ k + TSeq (k + 1) η} ∧
      P.real {η | ∀ k : Fin (3 - 1),
        shiftedTwiTimestamp W (ω η) (tChain ⟨k, by omega⟩ η) ≤
          shiftedTwiTimestamp W (ω η) (tChain ⟨k + 1, by omega⟩ η)} ≤
        ∏ k : Fin (3 - 1),
          (P.real {η | shiftedTwiTimestamp W (ω η) (tChain ⟨k, by omega⟩ η) ≤
            shiftedTwiTimestamp W (ω η) (tChain ⟨k + 1, by omega⟩ η)}) ^ ((1 : ℝ) / (3 - 1)) ∧
      P.real {η | shiftedNSimultaneityViolation W (ω η) (fun i ↦ T i η)} =
        ∫ η, min 1 ((Finset.univ.sup' Finset.univ_nonempty (fun i ↦ T i η) -
          Finset.univ.inf' Finset.univ_nonempty (fun i ↦ T i η)) / W) ∂P := by
  intro Ω P T TSeq ω W τ tChain
  let μExp : Measure (Fin 3 → ℝ) := Measure.pi fun _ ↦ expMeasure 2
  let μUnif : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hProbExp2 : IsProbabilityMeasure (expMeasure 2) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  have hProbPi : IsProbabilityMeasure μExp := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin 3 ↦ expMeasure 2)
    infer_instance
  have hProbUnif : IsProbabilityMeasure μUnif :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  have hProb : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (μExp.prod μUnif)
    infer_instance
  have hmp_fst : MeasurePreserving Prod.fst P μExp := measurePreserving_fst
  have hmp_snd : MeasurePreserving ω P μUnif := measurePreserving_snd
  have hT_meas : ∀ i : Fin 3, Measurable (T i) := fun i ↦
    (measurable_pi_apply i).comp measurable_fst
  have hT_ind : iIndepFun T P := by
    have hind_pi : iIndepFun (fun (i : Fin 3) (x : Fin 3 → ℝ) ↦ x i) μExp :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind_pi ⊢
    intro S sets hsets
    have hpre : (⋂ i ∈ S, T i ⁻¹' sets i) =
        Prod.fst ⁻¹' (⋂ i ∈ S, (fun x : Fin 3 → ℝ ↦ x i) ⁻¹' sets i) := by
      ext η
      simp [T]
    have hmeas_inter : MeasurableSet (⋂ i ∈ S, (fun x : Fin 3 → ℝ ↦ x i) ⁻¹' sets i) :=
      MeasurableSet.biInter (Finset.countable_toSet S) fun i hi ↦
        (measurable_pi_apply i) (hsets i hi)
    rw [hpre, hmp_fst.measure_preimage hmeas_inter.nullMeasurableSet, hind_pi S hsets]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hpre_i : T i ⁻¹' sets i = Prod.fst ⁻¹' ((fun x : Fin 3 → ℝ ↦ x i) ⁻¹' sets i) := rfl
    rw [hpre_i, hmp_fst.measure_preimage ((measurable_pi_apply i) (hsets i hi)).nullMeasurableSet]
  have hT_law : ∀ i : Fin 3, HasLaw (T i) (expMeasure 2) P := by
    intro i
    have hmp_i : MeasurePreserving (T i) P (expMeasure 2) :=
      (measurePreserving_eval (fun _ : Fin 3 ↦ expMeasure 2) i).comp hmp_fst
    exact hmp_i.hasLaw
  have hT_pos : ∀ i : Fin 3, ∀ᵐ η ∂P, 0 < T i η :=
    fun i ↦ TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hT_law i)
  have hω_law : HasLaw ω (TauCeti.Probability.uniformMeasure 0 1) P := hmp_snd.hasLaw
  have hTω_ind : IndepFun (fun η i ↦ T i η) ω P :=
    indepFun_prod measurable_id measurable_id
  have hTSeq_meas : ∀ k : ℕ, AEMeasurable (TSeq k) P :=
    fun k ↦ (hT_meas ⟨k % 3, Nat.mod_lt k (by decide)⟩).aemeasurable
  have hTSeq_ind : iIndepFun (fun i : Fin 3 ↦ TSeq i) P := by
    have heq : (fun i : Fin 3 ↦ TSeq i) = T := by
      ext i η
      simp [TSeq, Nat.mod_eq_of_lt i.2]
    rw [heq]
    exact hT_ind
  have h_thm1 :
      P.real {η | noCausalityViolationZeroWindow 3
        (fun i ↦ chainArrivalTime (fun k ↦ TSeq k η) τ i)} ≤
        ∏ k : Fin (3 - 1), P.real {η | TSeq k η ≤ τ k + TSeq (k + 1) η} :=
    theorem1_zeroWindow_chain_bound hTSeq_meas hTSeq_ind τ
  have htChain_meas : ∀ i : Fin 3, AEMeasurable (tChain i) P := by
    intro i
    have heq : tChain i = fun η ↦ TSeq i η + ∑ k ∈ Finset.range i.1, τ k := by
      ext η
      exact chainArrivalTime_apply (fun k ↦ TSeq k η) τ i
    rw [heq]
    exact (hTSeq_meas i).add_const _
  have hW_eq : (1 : ℝ) = 0 + W := by norm_num [W]
  have hω_lawW : HasLaw ω (TauCeti.Probability.uniformMeasure 0 (0 + W)) P := by
    simpa only [← hW_eq] using hω_law
  have h_thm2 :
      P.real {η | ∀ k : Fin (3 - 1),
        shiftedTwiTimestamp W (ω η) (tChain ⟨k, by omega⟩ η) ≤
          shiftedTwiTimestamp W (ω η) (tChain ⟨k + 1, by omega⟩ η)} ≤
        ∏ k : Fin (3 - 1),
          (P.real {η | shiftedTwiTimestamp W (ω η) (tChain ⟨k, by omega⟩ η) ≤
            shiftedTwiTimestamp W (ω η) (tChain ⟨k + 1, by omega⟩ η)}) ^ ((1 : ℝ) / (3 - 1)) :=
    theorem2_twi_holder_bound (by decide : 2 ≤ 3) W htChain_meas hω_law.aemeasurable
  have h_sim :
      P.real {η | shiftedNSimultaneityViolation W (ω η) (fun i ↦ T i η)} =
        ∫ η, min 1 ((Finset.univ.sup' Finset.univ_nonempty (fun i ↦ T i η) -
          Finset.univ.inf' Finset.univ_nonempty (fun i ↦ T i η)) / W) ∂P :=
    nInputSimultaneityViolation_integral_prob (by norm_num : (0 : ℝ) < W) 0 hω_lawW hT_meas
      hTω_ind
  exact ⟨hProb, hT_ind, hT_law, hT_pos, hω_law, hTω_ind, h_thm1, h_thm2, h_sim⟩

/-- Intended-domain joint non-vacuity witness on the continuous product probability space
`Ω := (Fin 3 → ℝ) × ℝ` equipped with `P := (Measure.pi fun _ ↦ expMeasure 2).prod
(TauCeti.Probability.uniformMeasure 0 1)`: the three exponential rate-`2` transmission times `T i`
are mutually independent, almost surely positive, and independent of the `Uniform(0, 1]` TWI offset
`ω`, simultaneously satisfying the unsynchronized TWI crossing expectation formula and upper bound,
the pairwise exponential-tail lower bound, and the all-pairs and supremum Theorem 2 TWI bounds on
`tChain`. -/
theorem intendedDomain_pairwise_exp_and_latency_witness :
    let Ω : Type := (Fin 3 → ℝ) × ℝ
    let P : Measure Ω :=
      (Measure.pi fun _ ↦ expMeasure 2).prod (TauCeti.Probability.uniformMeasure 0 1)
    let T : Fin 3 → Ω → ℝ := fun i η ↦ η.1 i
    let TSeq : ℕ → Ω → ℝ := fun k η ↦ T ⟨k % 3, Nat.mod_lt k (by decide)⟩ η
    let ω : Ω → ℝ := Prod.snd
    let W : ℝ := 1
    let τ : ℝ := 1
    let tChain : Fin 3 → Ω → ℝ := fun i η ↦ chainArrivalTime (fun k ↦ TSeq k η) (fun _ ↦ τ) i
    IsProbabilityMeasure P ∧
      iIndepFun T P ∧
      (∀ i, HasLaw (T i) (expMeasure 2) P) ∧
      (∀ i, ∀ᵐ η ∂P, 0 < T i η) ∧
      HasLaw ω (TauCeti.Probability.uniformMeasure 0 1) P ∧
      IndepFun (fun η i ↦ T i η) ω P ∧
      P.real {η | W < ω η + T 0 η} = ∫ η, min 1 (T 0 η / W) ∂P ∧
      P.real {η | W < ω η + T 0 η} ≤ (∫ η, T 0 η ∂P) / W ∧
      Real.exp (-2 * τ * (1 + eventThroughputLoss W τ)) * ∫ η, Real.exp (-2 * T 1 η) ∂P ≤
        P.real {η | shiftedTwiTimestamp W (ω η) (τ + T 1 η) <
          shiftedTwiTimestamp W (ω η) (T 0 η)} ∧
      P.real {η | shiftedTwiTimestamp W (ω η) (T 0 η) ≤
          shiftedTwiTimestamp W (ω η) (τ + T 1 η)} ≤
        1 - Real.exp (-2 * τ * (1 + eventThroughputLoss W τ)) *
          ∫ η, Real.exp (-2 * T 1 η) ∂P ∧
      P.real {η | ∀ k : Fin (3 - 1),
        shiftedTwiTimestamp W (ω η) (T ⟨k, by omega⟩ η + (k : ℝ) * τ) ≤
          shiftedTwiTimestamp W (ω η) (T ⟨k + 1, by omega⟩ η + ((k : ℝ) + 1) * τ)} ≤
        P.real {η | shiftedTwiTimestamp W (ω η) (T ⟨0, by omega⟩ η + (0 : ℝ) * τ) ≤
          shiftedTwiTimestamp W (ω η) (T ⟨1, by omega⟩ η + ((0 : ℝ) + 1) * τ)} ∧
      P.real {η | ∀ i j : Fin 3, i < j →
        shiftedTwiTimestamp W (ω η) (tChain i η) ≤ shiftedTwiTimestamp W (ω η) (tChain j η)} ≤
        ∏ k : Fin (3 - 1),
          (P.real {η | shiftedTwiTimestamp W (ω η) (tChain ⟨k, by omega⟩ η) ≤
            shiftedTwiTimestamp W (ω η) (tChain ⟨k + 1, by omega⟩ η)}) ^ ((1 : ℝ) / (3 - 1)) ∧
      P.real {η | ∀ k : Fin (3 - 1),
        shiftedTwiTimestamp W (ω η) (tChain ⟨k, by omega⟩ η) ≤
          shiftedTwiTimestamp W (ω η) (tChain ⟨k + 1, by omega⟩ η)} ≤
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun k : Fin (3 - 1) ↦
            P.real {η | shiftedTwiTimestamp W (ω η) (tChain ⟨k, by omega⟩ η) ≤
              shiftedTwiTimestamp W (ω η) (tChain ⟨k + 1, by omega⟩ η)}) := by
  intro Ω P T TSeq ω W τ tChain
  let μExp : Measure (Fin 3 → ℝ) := Measure.pi fun _ ↦ expMeasure 2
  let μUnif : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hProbExp2 : IsProbabilityMeasure (expMeasure 2) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  have hProbPi : IsProbabilityMeasure μExp := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin 3 ↦ expMeasure 2)
    infer_instance
  have hProbUnif : IsProbabilityMeasure μUnif :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  have hProb : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (μExp.prod μUnif)
    infer_instance
  have hmp_fst : MeasurePreserving Prod.fst P μExp := measurePreserving_fst
  have hmp_snd : MeasurePreserving ω P μUnif := measurePreserving_snd
  have hT_meas : ∀ i : Fin 3, Measurable (T i) := fun i ↦
    (measurable_pi_apply i).comp measurable_fst
  have hT_ind : iIndepFun T P := by
    have hind_pi : iIndepFun (fun (i : Fin 3) (x : Fin 3 → ℝ) ↦ x i) μExp :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind_pi ⊢
    intro S sets hsets
    have hpre : (⋂ i ∈ S, T i ⁻¹' sets i) =
        Prod.fst ⁻¹' (⋂ i ∈ S, (fun x : Fin 3 → ℝ ↦ x i) ⁻¹' sets i) := by
      ext η
      simp [T]
    have hmeas_inter : MeasurableSet (⋂ i ∈ S, (fun x : Fin 3 → ℝ ↦ x i) ⁻¹' sets i) :=
      MeasurableSet.biInter (Finset.countable_toSet S) fun i hi ↦
        (measurable_pi_apply i) (hsets i hi)
    rw [hpre, hmp_fst.measure_preimage hmeas_inter.nullMeasurableSet, hind_pi S hsets]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hpre_i : T i ⁻¹' sets i = Prod.fst ⁻¹' ((fun x : Fin 3 → ℝ ↦ x i) ⁻¹' sets i) := rfl
    rw [hpre_i, hmp_fst.measure_preimage ((measurable_pi_apply i) (hsets i hi)).nullMeasurableSet]
  have hT_law : ∀ i : Fin 3, HasLaw (T i) (expMeasure 2) P := by
    intro i
    have hmp_i : MeasurePreserving (T i) P (expMeasure 2) :=
      (measurePreserving_eval (fun _ : Fin 3 ↦ expMeasure 2) i).comp hmp_fst
    exact hmp_i.hasLaw
  have hT_pos : ∀ i : Fin 3, ∀ᵐ η ∂P, 0 < T i η :=
    fun i ↦ TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hT_law i)
  have hω_law : HasLaw ω (TauCeti.Probability.uniformMeasure 0 1) P := hmp_snd.hasLaw
  have hTω_ind : IndepFun (fun η i ↦ T i η) ω P :=
    indepFun_prod measurable_id measurable_id
  have hT0_nn : 0 ≤ᵐ[P] T 0 := (hT_pos 0).mono fun _ h ↦ h.le
  have hT1_nn : 0 ≤ᵐ[P] T 1 := (hT_pos 1).mono fun _ h ↦ h.le
  have hT0_ω : IndepFun (T 0) ω P :=
    hTω_ind.comp (measurable_pi_apply 0) measurable_id
  have hT0_int : Integrable (T 0) P := by
    have hid_int : Integrable (fun x : ℝ ↦ x) (expMeasure 2) := by
      simpa only [pow_one] using
        TauCeti.Probability.integrable_pow_expMeasure (by norm_num : (0 : ℝ) < 2) 1
    rw [← (hT_law 0).map_eq] at hid_int
    change Integrable ((fun x : ℝ ↦ x) ∘ T 0) P
    exact hid_int.comp_measurable (hT_meas 0)
  have h_unsync_eq :
      P.real {η | W < ω η + T 0 η} = ∫ η, min 1 (T 0 η / W) ∂P :=
    unsyncTwiCrossing_prob_eq_integral (by norm_num : (0 : ℝ) < W) hω_law
      (hT_meas 0).aemeasurable hT0_nn hT0_ω
  have h_unsync_le :
      P.real {η | W < ω η + T 0 η} ≤ (∫ η, T 0 η ∂P) / W :=
    unsyncTwiCrossing_prob_le_div (by norm_num : (0 : ℝ) < W) hω_law hT0_int hT0_nn hT0_ω
  have hW_eq : (1 : ℝ) = 0 + W := by norm_num [W]
  have hω_lawW : HasLaw ω (TauCeti.Probability.uniformMeasure 0 (0 + W)) P := by
    simpa only [← hW_eq] using hω_law
  have hωT01 : IndepFun ω (fun η ↦ (T 0 η, T 1 η)) P :=
    hTω_ind.symm.comp measurable_id ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  have hT01 : IndepFun (T 0) (T 1) P :=
    hT_ind.indepFun (by decide : (0 : Fin 3) ≠ 1)
  have h_pw_exp :
      Real.exp (-2 * τ * (1 + eventThroughputLoss W τ)) * ∫ η, Real.exp (-2 * T 1 η) ∂P ≤
        P.real {η | shiftedTwiTimestamp W (ω η) (τ + T 1 η) <
          shiftedTwiTimestamp W (ω η) (T 0 η)} :=
    pairwiseCausalityViolation_expMeasure_lowerBound (by norm_num : (0 : ℝ) < W) 0 hω_lawW
      (by norm_num : (0 : ℝ) < 2) (hT_law 0) (hT_meas 1).aemeasurable hT1_nn hωT01 hT01
      (by norm_num : (0 : ℝ) < τ)
  have h_pw_ord :
      P.real {η | shiftedTwiTimestamp W (ω η) (T 0 η) ≤
          shiftedTwiTimestamp W (ω η) (τ + T 1 η)} ≤
        1 - Real.exp (-2 * τ * (1 + eventThroughputLoss W τ)) *
          ∫ η, Real.exp (-2 * T 1 η) ∂P :=
    pairwiseCorrectOrdering_expMeasure_upperBound (by norm_num : (0 : ℝ) < W) 0 hω_lawW
      (by norm_num : (0 : ℝ) < 2) (hT_law 0) (hT_meas 1).aemeasurable hT1_nn hωT01 hT01
      (by norm_num : (0 : ℝ) < τ)
  have h_iid_pw :
      P.real {η | ∀ k : Fin (3 - 1),
        shiftedTwiTimestamp W (ω η) (T ⟨k, by omega⟩ η + (k : ℝ) * τ) ≤
          shiftedTwiTimestamp W (ω η) (T ⟨k + 1, by omega⟩ η + ((k : ℝ) + 1) * τ)} ≤
        P.real {η | shiftedTwiTimestamp W (ω η) (T ⟨0, by omega⟩ η + (0 : ℝ) * τ) ≤
          shiftedTwiTimestamp W (ω η) (T ⟨1, by omega⟩ η + ((0 : ℝ) + 1) * τ)} :=
    iidChainTwi_le_pairwise (by decide : 2 ≤ 3) (by norm_num : (0 : ℝ) < W) 0 hω_lawW
      hT_meas hT_law hT_ind hTω_ind.symm τ
  have hTSeq_meas : ∀ k : ℕ, AEMeasurable (TSeq k) P :=
    fun k ↦ (hT_meas ⟨k % 3, Nat.mod_lt k (by decide)⟩).aemeasurable
  have htChain_meas : ∀ i : Fin 3, AEMeasurable (tChain i) P := by
    intro i
    have heq : tChain i = fun η ↦ TSeq i η + ∑ k ∈ Finset.range i.1, (fun _ ↦ τ) k := by
      ext η
      exact chainArrivalTime_apply (fun k ↦ TSeq k η) (fun _ ↦ τ) i
    rw [heq]
    exact (hTSeq_meas i).add_const _
  have h_all_pairs :
      P.real {η | ∀ i j : Fin 3, i < j →
        shiftedTwiTimestamp W (ω η) (tChain i η) ≤ shiftedTwiTimestamp W (ω η) (tChain j η)} ≤
        ∏ k : Fin (3 - 1),
          (P.real {η | shiftedTwiTimestamp W (ω η) (tChain ⟨k, by omega⟩ η) ≤
            shiftedTwiTimestamp W (ω η) (tChain ⟨k + 1, by omega⟩ η)}) ^ ((1 : ℝ) / (3 - 1)) :=
    theorem2_twi_all_pairs_bound (by decide : 2 ≤ 3) W htChain_meas hω_law.aemeasurable
  have h_sup :
      P.real {η | ∀ k : Fin (3 - 1),
        shiftedTwiTimestamp W (ω η) (tChain ⟨k, by omega⟩ η) ≤
          shiftedTwiTimestamp W (ω η) (tChain ⟨k + 1, by omega⟩ η)} ≤
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun k : Fin (3 - 1) ↦
            P.real {η | shiftedTwiTimestamp W (ω η) (tChain ⟨k, by omega⟩ η) ≤
              shiftedTwiTimestamp W (ω η) (tChain ⟨k + 1, by omega⟩ η)}) :=
    theorem2_twi_sup_bound (by decide : 2 ≤ 3) W htChain_meas hω_law.aemeasurable
  exact ⟨hProb, hT_ind, hT_law, hT_pos, hω_law, hTω_ind, h_unsync_eq, h_unsync_le, h_pw_exp,
    h_pw_ord, h_iid_pw, h_all_pairs, h_sup⟩

end Papers.arxiv_2401_08258
