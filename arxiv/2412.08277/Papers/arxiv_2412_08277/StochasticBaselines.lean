module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengchuan Chen, Yi Qu, Nikolaos Pappas,
   Chaowei Tang, Min Wang, Tony Q. S. Quek, "Analysis of Age of Information for A Discrete-Time
   hybrid Dual-Queue System", arXiv:2412.08277 (v1), https://arxiv.org/abs/2412.08277. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2412_08277.SystemModel
public import TauCeti.Probability.Independence.InfinitePi

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Stochastic Bernoulli Slot Process, Stationary `ZW/Geo/1`, and Period-Law Invariance

This module formalizes the stochastic Bernoulli slot completion model, geometric service law,
stationary and asymptotic expectations of the single-queue `ZW/Geo/1` baseline (`2 / p`), canonical
product probability witness, and period-law invariance for `Geo-D` in Chen, Qu, Pappas, Tang,
Wang, and Quek (`arXiv:2412.08277v1`), under standard Lean axioms.

## Main declarations

* `boolBernoulli`: Bernoulli probability measure on `Bool` with success probability `p`.
* `prob_firstCompletion_eq_geometric` and `prob_firstCompletion_eq_geometricMeasure`: geometric
  first-completion distribution `p * (1 - p)^k`.
* `IsStationaryZWGeoInit`: stationary initial distribution predicate for `ZW/Geo/1`.
* `zwGeo_stationary_aoi_eq`, `zwGeo_stationary_refresh_eq`, `zwGeo_stationary_peak_integral_eq`,
  and `zwGeo_stationary_peak_eq`: exact stationary `ZW/Geo/1` expectations (`2 / p` for AoI and
  PAoI, `p` for refresh probability).
* `zwGeo_tendsto_aoi_eq`, `zwGeo_cesaro_aoi_eq`, `zwGeo_tendsto_refresh_eq`, and
  `zwGeo_tendsto_peak_eq`: asymptotic and Cesàro convergence from arbitrary deterministic initial
  states.
* `canonicalGeoDOmega`, `canonicalGeoDMeasure`, `canonicalZWGeoStationaryOmega`, and
  `canonicalZWGeoStationaryMeasure`: canonical product probability spaces.
* `periodBlock_hasLaw`, `periodBlock_indepFun`, `periodBlock_pair_hasLaw`, `geoD_period_hasLaw`,
  and `geoD_period_identDistrib`: stationary two-block pushforward law across all periods `m ≥ 1`.

## Source correspondence

* Section 2.1 (`Dual-Queue Model`): `boolBernoulli`, `prob_firstCompletion_eq_geometric`,
  `canonicalGeoDOmega`, `canonicalGeoDMeasure`.
* Section 3.1 (`System State Analysis`): `periodBlock_hasLaw`, `periodBlock_pair_hasLaw`,
  `geoD_period_hasLaw`, `geoD_period_identDistrib`.
* Section 3.5 & Section 5.1 (`ZW/Geo/1` baseline, Eqs. (56)–(57)): `zwGeo_stationary_aoi_eq`,
  `zwGeo_stationary_peak_eq`, `zwGeo_tendsto_aoi_eq`, `zwGeo_cesaro_aoi_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2412_08277

/-- Bernoulli probability measure on `Bool` with mass `p` on `true` and `1 - p` on `false`. -/
noncomputable def boolBernoulli (p : unitInterval) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false p

lemma boolBernoulli_def (p : unitInterval) :
    boolBernoulli p = ProbabilityTheory.bernoulliMeasure true false p := rfl

instance isProbabilityMeasure_boolBernoulli (p : unitInterval) :
    IsProbabilityMeasure (boolBernoulli p) :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.bernoulliMeasure true false p))

@[simp] lemma boolBernoulli_singleton_true (p : unitInterval) :
    boolBernoulli p {true} = (unitInterval.toNNReal p : ℝ≥0∞) := by
  rw [boolBernoulli_def]
  exact bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)

@[simp] lemma boolBernoulli_singleton_false (p : unitInterval) :
    boolBernoulli p {false} = (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) := by
  rw [boolBernoulli_def]
  exact bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl

@[simp] lemma boolBernoulli_real_singleton_true (p : unitInterval) :
    (boolBernoulli p).real {true} = (p : ℝ) := by
  rw [boolBernoulli_def]
  exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)

@[simp] lemma boolBernoulli_real_singleton_false (p : unitInterval) :
    (boolBernoulli p).real {false} = 1 - (p : ℝ) := by
  rw [boolBernoulli_def]
  exact bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl

/-- For an i.i.d. `boolBernoulli p` completion process `finishA`, the probability that the first
completion occurs after `k` failures (at slot `k + 1`) is `p * (1 - p)^k`. -/
theorem prob_firstCompletion_eq_geometric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {finishA : ℕ → Ω → Bool} (hindep : iIndepFun finishA P)
    (hlaw : ∀ n, HasLaw (finishA n) (boolBernoulli p) P) (k : ℕ) :
    P.real {ω | (∀ j < k, finishA j ω = false) ∧ finishA k ω = true} =
      (p : ℝ) * (1 - (p : ℝ)) ^ k := by
  let sets : ℕ → Set Bool := fun i ↦ if i = k then {true} else {false}
  have hevent : {ω | (∀ j < k, finishA j ω = false) ∧ finishA k ω = true} =
      ⋂ i ∈ Finset.range (k + 1), finishA i ⁻¹' sets i := by
    ext ω; simp only [mem_ofPred_eq, mem_iInter, Finset.mem_range, mem_preimage, sets]
    constructor
    · rintro ⟨hprev, hcur⟩ i hi
      by_cases hik : i = k
      · subst hik; simp [hcur]
      · simp [hik, hprev i (by omega)]
    · intro h; refine ⟨fun j hj ↦ ?_, ?_⟩
      · have hjk : j ≠ k := by omega
        simpa [hjk] using h j (by omega)
      · simpa using h k (by omega)
  have hprod := hindep.measure_inter_preimage_eq_mul (Finset.range (k + 1)) (sets := sets)
    (fun _ _ ↦ MeasurableSet.of_discrete)
  rw [measureReal_def, hevent, hprod, ENNReal.toReal_prod, Finset.prod_range_succ]
  have hprev_prod : ∏ x ∈ Finset.range k, (P (finishA x ⁻¹' sets x)).toReal =
      (1 - (p : ℝ)) ^ k := by
    have hterm : ∀ x ∈ Finset.range k,
        (P (finishA x ⁻¹' sets x)).toReal = 1 - (p : ℝ) := fun x hx ↦ by
      simp only [sets, ite_eq_right (by rw [Finset.mem_range] at hx; omega : x ≠ k)]
      change P.real {ω | finishA x ω = false} = 1 - (p : ℝ)
      rw [(hlaw x).measureReal_eq (measurableSet_singleton false)]
      exact boolBernoulli_real_singleton_false p
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  have hcur_term : (P (finishA k ⁻¹' sets k)).toReal = (p : ℝ) := by
    simp only [sets, ↓reduceIte]
    change P.real {ω | finishA k ω = true} = (p : ℝ)
    rw [(hlaw k).measureReal_eq (measurableSet_singleton true)]
    exact boolBernoulli_real_singleton_true p
  rw [hprev_prod, hcur_term, mul_comm]

/-- For `p ≠ 0`, the first-completion probability matches Mathlib's `geometricMeasure p {k}`. -/
theorem prob_firstCompletion_eq_geometricMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : unitInterval} (hp : p ≠ 0) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ n, HasLaw (finishA n) (boolBernoulli p) P)
    (k : ℕ) :
    P.real {ω | (∀ j < k, finishA j ω = false) ∧ finishA k ω = true} =
      (geometricMeasure p).real {k} := by
  rw [prob_firstCompletion_eq_geometric hindep hlaw k,
    geometricMeasure_real_singleton hp k, mul_comm]

/-- Stationary initial distribution predicate for a discrete-time `ZW/Geo/1` queue with
service probability `p`: `genA₀ = -elapsed` and `u₀ = -elapsed - prevService - 1`, where
`elapsed` and `prevService` are independent `geometricMeasure p` random variables independent of
the future completion process `finishA`. -/
def IsStationaryZWGeoInit {Ω : Type*} [MeasurableSpace Ω]
    (p : unitInterval) (finishA : ℕ → Ω → Bool) (st₀ : Ω → ℤ × ℤ) (P : Measure Ω) : Prop :=
  ∃ elapsed prevService : Ω → ℕ,
    (∀ ω, st₀ ω = (-(elapsed ω : ℤ) - (prevService ω : ℤ) - 1, -(elapsed ω : ℤ))) ∧
    HasLaw elapsed (geometricMeasure p) P ∧
    HasLaw prevService (geometricMeasure p) P ∧
    IndepFun elapsed prevService P ∧
    IndepFun (fun ω ↦ (elapsed ω, prevService ω)) (fun ω k ↦ finishA k ω) P

private def stepRS (b : Bool) (sr : ℕ × ℕ) : ℕ × ℕ :=
  if b then (0, sr.1) else (sr.1 + 1, sr.2)

private def srSeq {Ω : Type*} (finishA : ℕ → Ω → Bool) (s₀ r₀ : Ω → ℕ) : ℕ → Ω → ℕ × ℕ
  | 0, ω => (s₀ ω, r₀ ω)
  | n + 1, ω => stepRS (finishA n ω) (srSeq finishA s₀ r₀ n ω)

private lemma zwGeoState_eq_of_srSeq {Ω : Type*} (finishA : ℕ → Ω → Bool)
    (s₀ r₀ : Ω → ℕ) (ω : Ω) (n : ℕ) :
    zwGeoState (fun k ↦ finishA k ω)
        (-(s₀ ω : ℤ) - (r₀ ω : ℤ) - 1, -(s₀ ω : ℤ)) n =
      ((n : ℤ) - (srSeq finishA s₀ r₀ n ω).1 - (srSeq finishA s₀ r₀ n ω).2 - 1,
        (n : ℤ) - (srSeq finishA s₀ r₀ n ω).1) := by
  induction n with
  | zero => simp [srSeq]
  | succ n ih =>
    rw [zwGeoState_succ, ih]; simp only [srSeq, stepRS, zwGeoStep_def]
    cases finishA n ω
    · simp only [Bool.false_eq_true, ↓reduceIte]; ext <;> push_cast <;> ring
    · simp only [↓reduceIte]
      rw [max_eq_right (by omega : (n : ℤ) - ↑(srSeq finishA s₀ r₀ n ω).1 -
        ↑(srSeq finishA s₀ r₀ n ω).2 - 1 ≤ (n : ℤ) - ↑(srSeq finishA s₀ r₀ n ω).1)]
      ext <;> push_cast <;> ring

private lemma stepRS_map_prod {p : unitInterval} (hp : p ≠ 0) :
    ((boolBernoulli p).prod ((geometricMeasure p).prod (geometricMeasure p))).map
        (fun x : Bool × (ℕ × ℕ) ↦ stepRS x.1 x.2) =
      (geometricMeasure p).prod (geometricMeasure p) := by
  apply Measure.ext_of_singleton; rintro ⟨s, r⟩
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton (s, r))]
  have hprod_sr : ((geometricMeasure p).prod (geometricMeasure p)) {(s, r)} =
      ENNReal.ofReal ((1 - (p : ℝ)) ^ s * p) * ENNReal.ofReal ((1 - (p : ℝ)) ^ r * p) := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, geometricMeasure_singleton hp s,
      geometricMeasure_singleton hp r]
  rcases s with _ | k
  · have hpre : (fun x : Bool × (ℕ × ℕ) ↦ stepRS x.1 x.2) ⁻¹' {(0, r)} =
        ({true} : Set Bool) ×ˢ (({r} : Set ℕ) ×ˢ (Set.univ : Set ℕ)) := by
      ext ⟨b, s', r'⟩
      simp only [mem_preimage, mem_singleton_iff, mem_prod, mem_univ, and_true, stepRS]
      cases b <;> simp [Prod.ext_iff, eq_comm]
    rw [hpre, Measure.prod_prod, Measure.prod_prod, boolBernoulli_singleton_true,
      geometricMeasure_singleton hp r, measure_univ, mul_one, hprod_sr,
      ← ENNReal.ofReal_coe_nnreal]; simp
  · have hpre : (fun x : Bool × (ℕ × ℕ) ↦ stepRS x.1 x.2) ⁻¹' {(k + 1, r)} =
        ({false} : Set Bool) ×ˢ ({(k, r)} : Set (ℕ × ℕ)) := by
      ext ⟨b, s', r'⟩; simp only [mem_preimage, mem_singleton_iff, mem_prod, stepRS]
      cases b <;> simp [Prod.ext_iff]
    rw [hpre, Measure.prod_prod, ← Set.singleton_prod_singleton, Measure.prod_prod,
      boolBernoulli_singleton_false, geometricMeasure_singleton hp k,
      geometricMeasure_singleton hp r, hprod_sr]
    have hq : ((unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (1 - (p : ℝ)) := by
      rw [← ENNReal.ofReal_coe_nnreal]; simp
    rw [hq, ← mul_assoc, ← ENNReal.ofReal_mul (sub_nonneg.mpr p.2.2)]
    congr 2; ring

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) (Prod.snd : α × β → β) (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
  simp [Measure.map_fst_prod, Measure.map_snd_prod]

private lemma indepFun_prod_of_indepFun {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hY_XZ : IndepFun Y (fun ω ↦ (X ω, Z ω)) P) (hXZ : IndepFun X Z P) :
    IndepFun (fun ω ↦ (X ω, Y ω)) Z P := by
  let X' := hX.mk X
  let Y' := hY.mk Y
  let Z' := hZ.mk Z
  have hmX : Measurable X' := hX.measurable_mk
  have hmY : Measurable Y' := hY.measurable_mk
  have hmZ : Measurable Z' := hZ.measurable_mk
  have haeXY : (fun ω ↦ (X' ω, Y' ω)) =ᵐ[P] (fun ω ↦ (X ω, Y ω)) :=
    (hX.ae_eq_mk.prodMk hY.ae_eq_mk).symm
  have haeXZ : (fun ω ↦ (X ω, Z ω)) =ᵐ[P] (fun ω ↦ (X' ω, Z' ω)) :=
    hX.ae_eq_mk.prodMk hZ.ae_eq_mk
  have hY_XZ' : IndepFun Y' (fun ω ↦ (X' ω, Z' ω)) P := hY_XZ.congr hY.ae_eq_mk haeXZ
  have hXZ' : IndepFun X' Z' P := hXZ.congr hX.ae_eq_mk hZ.ae_eq_mk
  have hXY' : IndepFun X' Y' P := (hY_XZ'.comp measurable_id measurable_fst).symm
  suffices h' : IndepFun (fun ω ↦ (X' ω, Y' ω)) Z' P from h'.congr haeXY hZ.ae_eq_mk.symm
  rw [indepFun_iff_map_prod_eq_prod_map_map (hmX.prodMk hmY).aemeasurable hmZ.aemeasurable]
  apply Measure.ext_prod; intro u w hu hw
  rw [Measure.map_apply ((hmX.prodMk hmY).prodMk hmZ) (hu.prod hw),
    Measure.prod_prod, Measure.map_apply (hmX.prodMk hmY) hu, Measure.map_apply hmZ hw]
  have hν : (P.restrict (Z' ⁻¹' w)).map (fun ω ↦ (X' ω, Y' ω)) =
      (P (Z' ⁻¹' w)) • P.map (fun ω ↦ (X' ω, Y' ω)) := by
    apply Measure.ext_prod; intro s t hs ht
    rw [Measure.map_apply (hmX.prodMk hmY) (hs.prod ht),
      Measure.restrict_apply ((hmX.prodMk hmY) (hs.prod ht)), smul_apply, smul_eq_mul,
      Measure.map_apply (hmX.prodMk hmY) (hs.prod ht)]
    have hpre : (fun ω ↦ (X' ω, Y' ω)) ⁻¹' (s ×ˢ t) ∩ Z' ⁻¹' w =
        Y' ⁻¹' t ∩ (fun ω ↦ (X' ω, Z' ω)) ⁻¹' (s ×ˢ w) := by
      ext ω; simp only [mem_inter_iff, mem_preimage, mem_prod]; tauto
    rw [hpre, hY_XZ'.measure_inter_preimage_eq_mul t (s ×ˢ w) ht (hs.prod hw),
      show (fun ω ↦ (X' ω, Z' ω)) ⁻¹' (s ×ˢ w) = X' ⁻¹' s ∩ Z' ⁻¹' w from rfl,
      hXZ'.measure_inter_preimage_eq_mul s w hs hw,
      show (fun ω ↦ (X' ω, Y' ω)) ⁻¹' (s ×ˢ t) = X' ⁻¹' s ∩ Y' ⁻¹' t from rfl,
      hXY'.measure_inter_preimage_eq_mul s t hs ht]
    ring
  have hνu := congrArg (fun m : Measure (α × β) ↦ m u) hν
  rw [Measure.map_apply (hmX.prodMk hmY) hu,
    Measure.restrict_apply ((hmX.prodMk hmY) hu), smul_apply, smul_eq_mul,
    Measure.map_apply (hmX.prodMk hmY) hu] at hνu
  rw [show (fun ω ↦ ((X' ω, Y' ω), Z' ω)) ⁻¹' (u ×ˢ w) =
    (fun ω ↦ (X' ω, Y' ω)) ⁻¹' u ∩ Z' ⁻¹' w from rfl, hνu, mul_comm]

private lemma indepFun_apply_tail₀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → Type*} [∀ i, MeasurableSpace (β i)] {f : ∀ i, Ω → β i}
    (hindep : iIndepFun f P) (hf : ∀ i, AEMeasurable (f i) P) (n : ℕ) :
    IndepFun (f n) (fun ω k ↦ f (n + 1 + k) ω) P := by
  let g : ∀ i, Ω → β i := fun i ↦ (hf i).mk (f i)
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦ (hf i).measurable_mk
  have hae : ∀ i, f i =ᵐ[P] g i := fun i ↦ (hf i).ae_eq_mk
  have hdisj : Disjoint ({n} : Set ℕ) (Set.Ici (n + 1)) := by
    rw [Set.disjoint_singleton_left, Set.mem_Ici]; omega
  have hset := (hindep.congr hae).indepFun_set ({n} : Set ℕ) (Set.Ici (n + 1)) hdisj hg_meas
  let projL : (∀ i : ({n} : Set ℕ), β i) → β n := fun z ↦ z ⟨n, Set.mem_singleton n⟩
  let projR : (∀ i : Set.Ici (n + 1), β i) → (∀ k : ℕ, β (n + 1 + k)) :=
    fun z k ↦ z ⟨n + 1 + k, by simp [Set.mem_Ici]⟩
  have hcomp : IndepFun (projL ∘ fun ω (i : ({n} : Set ℕ)) ↦ g i ω)
      (projR ∘ fun ω (i : Set.Ici (n + 1)) ↦ g i ω) P :=
    hset.comp
      (measurable_pi_apply (⟨n, Set.mem_singleton n⟩ : ({n} : Set ℕ)))
      (Measurable.of_eval fun k ↦
        measurable_pi_apply (⟨n + 1 + k, by simp [Set.mem_Ici]⟩ : Set.Ici (n + 1)))
  exact hcomp.congr (hae n).symm
    (by filter_upwards [ae_all_iff.2 hae] with ω hω; ext k; exact (hω _).symm)

private lemma srSeq_hasLaw_and_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} (hp : p ≠ 0) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    {s₀ r₀ : Ω → ℕ} (hs₀ : HasLaw s₀ (geometricMeasure p) P)
    (hr₀ : HasLaw r₀ (geometricMeasure p) P) (hind_sr : IndepFun s₀ r₀ P)
    (hind_proc : IndepFun (fun ω ↦ (s₀ ω, r₀ ω)) (fun ω k ↦ finishA k ω) P) (n : ℕ) :
    HasLaw (srSeq finishA s₀ r₀ n) ((geometricMeasure p).prod (geometricMeasure p)) P ∧
      IndepFun (srSeq finishA s₀ r₀ n) (fun ω k ↦ finishA (n + k) ω) P := by
  have := hindep.isProbabilityMeasure
  induction n with
  | zero =>
    refine ⟨⟨hs₀.aemeasurable.prodMk hr₀.aemeasurable, ?_⟩, ?_⟩
    · dsimp only [srSeq]
      rw [hind_sr.map_prod_eq_prod_map_map hs₀.aemeasurable hr₀.aemeasurable,
        hs₀.map_eq, hr₀.map_eq]
    · simpa [srSeq] using hind_proc
  | succ n ih =>
    rcases ih with ⟨hsr, hind⟩
    let tail : ℕ → Ω → ℕ → Bool := fun m ω k ↦ finishA (m + k) ω
    have htail_inv : (fun ω ↦ (finishA n ω, tail (n + 1) ω)) =
        (fun f : ℕ → Bool ↦ (f 0, fun k ↦ f (k + 1))) ∘ tail n := by
      ext ω <;> [simp [tail]; (simp [tail]; congr 1; omega)]
    have hind_fn_sr : IndepFun (finishA n) (srSeq finishA s₀ r₀ n) P :=
      (hind.comp measurable_id (measurable_pi_apply 0)).symm
    have hstep_law : HasLaw (srSeq finishA s₀ r₀ (n + 1))
        ((geometricMeasure p).prod (geometricMeasure p)) P := by
      have hcomb : HasLaw (fun ω ↦ (finishA n ω, srSeq finishA s₀ r₀ n ω))
          ((boolBernoulli p).prod ((geometricMeasure p).prod (geometricMeasure p))) P := by
        refine ⟨(hlaw n).aemeasurable.prodMk hsr.aemeasurable, ?_⟩
        rw [hind_fn_sr.map_prod_eq_prod_map_map (hlaw n).aemeasurable hsr.aemeasurable,
          (hlaw n).map_eq, hsr.map_eq]
      have hmap := (hasLaw_map (Measurable.of_discrete (f := fun x : Bool × (ℕ × ℕ) ↦
        stepRS x.1 x.2)).aemeasurable).comp hcomb
      rw [stepRS_map_prod hp] at hmap; exact hmap
    refine ⟨hstep_law, ?_⟩
    have hY_XZ : IndepFun (srSeq finishA s₀ r₀ n) (fun ω ↦ (finishA n ω, tail (n + 1) ω)) P := by
      rw [htail_inv]
      exact hind.comp measurable_id ((measurable_pi_apply 0).prodMk
        (Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1)))
    have hprod_ind := indepFun_prod_of_indepFun (hlaw n).aemeasurable hsr.aemeasurable
      (AEMeasurable.of_eval fun k ↦ (hlaw (n + 1 + k)).aemeasurable) hY_XZ
      (indepFun_apply_tail₀ hindep (fun i ↦ (hlaw i).aemeasurable) n)
    exact hprod_ind.comp (Measurable.of_discrete (f := fun x : Bool × (ℕ × ℕ) ↦
      stepRS x.1 x.2)) measurable_id

private lemma srSeq_zwGeoAoI_eq {Ω : Type*} (finishA : ℕ → Ω → Bool)
    (s₀ r₀ : Ω → ℕ) (ω : Ω) (n : ℕ) :
    zwGeoAoI (fun k ↦ finishA k ω) (-(s₀ ω : ℤ) - (r₀ ω : ℤ) - 1, -(s₀ ω : ℤ)) n =
      ((srSeq finishA s₀ r₀ n ω).1 : ℤ) + ((srSeq finishA s₀ r₀ n ω).2 : ℤ) + 2 := by
  rw [zwGeoAoI_def, zwGeoState_eq_of_srSeq]; omega

private lemma srSeq_zwGeoIsValid_eq {Ω : Type*} (finishA : ℕ → Ω → Bool)
    (s₀ r₀ : Ω → ℕ) (ω : Ω) (n : ℕ) :
    zwGeoIsValid (fun k ↦ finishA k ω) (-(s₀ ω : ℤ) - (r₀ ω : ℤ) - 1, -(s₀ ω : ℤ)) n =
      finishA n ω := by
  apply Bool.eq_iff_iff.mpr
  rw [zwGeoIsValid_iff, zwGeoState_eq_of_srSeq, zwGeoState_eq_of_srSeq]
  simp only [srSeq, stepRS]
  (cases finishA n ω <;> simp); omega

private lemma integrable_of_hasLaw_geom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {X : Ω → ℕ} (hX : HasLaw X (geometricMeasure p) P) :
    Integrable (fun ω ↦ (X ω : ℝ)) P ∧
      ∫ ω, (X ω : ℝ) ∂P = (1 - (p : ℝ)) / (p : ℝ) := by
  have h1 : HasLaw (fun ω ↦ (X ω : ℝ)) ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).comp hX
  have h0 : Integrable (Nat.cast : ℕ → ℝ) (P.map X) := by
    rw [hX.map_eq]; exact TauCeti.Probability.integrable_cast_geometricMeasure
  have hint : Integrable (fun ω ↦ (X ω : ℝ)) P :=
    (integrable_map_measure h0.aestronglyMeasurable hX.aemeasurable).mp h0
  exact ⟨hint, TauCeti.Probability.integral_of_hasLaw_map_cast_geometricMeasure h1⟩

private lemma hasLaw_fst_prod_geom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {Z : Ω → ℕ × ℕ}
    (hZ : HasLaw Z ((geometricMeasure p).prod (geometricMeasure p)) P) :
    HasLaw (fun ω ↦ (Z ω).1) (geometricMeasure p) P := by
  have h := (hasLaw_map measurable_fst.aemeasurable).comp hZ
  rw [Measure.map_fst_prod, measure_univ, one_smul] at h; exact h

private lemma hasLaw_snd_prod_geom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {Z : Ω → ℕ × ℕ}
    (hZ : HasLaw Z ((geometricMeasure p).prod (geometricMeasure p)) P) :
    HasLaw (fun ω ↦ (Z ω).2) (geometricMeasure p) P := by
  have h := (hasLaw_map measurable_snd.aemeasurable).comp hZ
  rw [Measure.map_snd_prod, measure_univ, one_smul] at h; exact h

/-- Stationary `ZW/Geo/1` expected instantaneous AoI equals `2 / p` at every slot `n`. -/
theorem zwGeo_stationary_aoi_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} (hp : 0 < (p : ℝ)) {finishA : ℕ → Ω → Bool}
    {st₀ : Ω → ℤ × ℤ} (hindep : iIndepFun finishA P)
    (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    (hstat : IsStationaryZWGeoInit p finishA st₀ P) (n : ℕ) :
    ∫ ω, (zwGeoAoI (fun k ↦ finishA k ω) (st₀ ω) n : ℝ) ∂P = 2 / (p : ℝ) := by
  have := hindep.isProbabilityMeasure
  rcases hstat with ⟨s₀, r₀, hst₀, hs₀, hr₀, hind_sr, hind_proc⟩
  have hp0 : p ≠ 0 := unitInterval.pos_iff_ne_zero.mp (unitInterval.coe_pos.mp hp)
  have hsr := (srSeq_hasLaw_and_indep hp0 hindep hlaw hs₀ hr₀ hind_sr hind_proc n).1
  have h1 := integrable_of_hasLaw_geom (hasLaw_fst_prod_geom hsr)
  have h2 := integrable_of_hasLaw_geom (hasLaw_snd_prod_geom hsr)
  have h12 : Integrable (fun ω ↦ ((srSeq finishA s₀ r₀ n ω).1 : ℝ) +
      ((srSeq finishA s₀ r₀ n ω).2 : ℝ)) P := h1.1.add h2.1
  have hfn : (fun ω ↦ (zwGeoAoI (fun k ↦ finishA k ω) (st₀ ω) n : ℝ)) =
      fun ω ↦ ((srSeq finishA s₀ r₀ n ω).1 : ℝ) + ((srSeq finishA s₀ r₀ n ω).2 : ℝ) + 2 := by
    ext ω; rw [hst₀ ω, srSeq_zwGeoAoI_eq]; push_cast; ring
  rw [hfn, integral_add h12 (integrable_const 2), integral_add h1.1 h2.1,
    h1.2, h2.2, integral_const]
  simp only [probReal_univ, one_smul]
  have hpne : (p : ℝ) ≠ 0 := hp.ne'; field_simp; ring

/-- Stationary `ZW/Geo/1` refresh probability at every slot `n` equals `p`. -/
theorem zwGeo_stationary_refresh_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {finishA : ℕ → Ω → Bool} {st₀ : Ω → ℤ × ℤ}
    (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    (hstat : IsStationaryZWGeoInit p finishA st₀ P) (n : ℕ) :
    P.real {ω | zwGeoIsValid (fun k ↦ finishA k ω) (st₀ ω) n = true} = (p : ℝ) := by
  rcases hstat with ⟨s₀, r₀, hst₀, _⟩
  have hev : {ω | zwGeoIsValid (fun k ↦ finishA k ω) (st₀ ω) n = true} =
      {ω | finishA n ω = true} := by
    ext ω; simp only [mem_ofPred_eq]; rw [hst₀ ω, srSeq_zwGeoIsValid_eq]
  rw [hev, (hlaw n).measureReal_eq (measurableSet_singleton true)]
  exact boolBernoulli_real_singleton_true p

/-- Stationary `ZW/Geo/1` unconditional expected peak AoI per slot equals `2` for `0 < p`. -/
theorem zwGeo_stationary_peak_integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} (hp : 0 < (p : ℝ)) {finishA : ℕ → Ω → Bool}
    {st₀ : Ω → ℤ × ℤ} (hindep : iIndepFun finishA P)
    (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    (hstat : IsStationaryZWGeoInit p finishA st₀ P) (n : ℕ) :
    ∫ ω, (zwGeoPeak (fun k ↦ finishA k ω) (st₀ ω) n : ℝ) ∂P = 2 := by
  have := hindep.isProbabilityMeasure
  rcases hstat with ⟨s₀, r₀, hst₀, hs₀, hr₀, hind_sr, hind_proc⟩
  have hp0 : p ≠ 0 := unitInterval.pos_iff_ne_zero.mp (unitInterval.coe_pos.mp hp)
  obtain ⟨hsr, hind⟩ := srSeq_hasLaw_and_indep hp0 hindep hlaw hs₀ hr₀ hind_sr hind_proc n
  have h1 := integrable_of_hasLaw_geom (hasLaw_fst_prod_geom hsr)
  have h2 := integrable_of_hasLaw_geom (hasLaw_snd_prod_geom hsr)
  have h12 : Integrable (fun ω ↦ ((srSeq finishA s₀ r₀ n ω).1 : ℝ) +
      ((srSeq finishA s₀ r₀ n ω).2 : ℝ)) P := h1.1.add h2.1
  let ind : Ω → ℝ := fun ω ↦ if finishA n ω then 1 else 0
  let aoi : Ω → ℝ := fun ω ↦ ((srSeq finishA s₀ r₀ n ω).1 : ℝ) +
    ((srSeq finishA s₀ r₀ n ω).2 : ℝ) + 2
  have hind_fn : IndepFun ind aoi P :=
    (hind.comp measurable_id (measurable_pi_apply 0)).symm.comp
      (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0))
      (Measurable.of_discrete (f := fun x : ℕ × ℕ ↦ (x.1 : ℝ) + (x.2 : ℝ) + 2))
  have hint_ind : Integrable ind P := by
    refine Integrable.of_bound ((Measurable.of_discrete (f := fun b : Bool ↦
      if b then (1 : ℝ) else 0)).comp_aemeasurable (hlaw n).aemeasurable).aestronglyMeasurable
      1 (ae_of_all P fun ω ↦ ?_)
    by_cases h : finishA n ω <;> simp [ind, h]
  have hprod_eq : (fun ω ↦ (zwGeoPeak (fun k ↦ finishA k ω) (st₀ ω) n : ℝ)) = ind * aoi := by
    ext ω; simp only [zwGeoPeak_def, Pi.mul_apply]
    rw [hst₀ ω, srSeq_zwGeoIsValid_eq, srSeq_zwGeoAoI_eq]
    cases hval : finishA n ω <;> simp [ind, aoi, hval]
  have hint_ind_eq : ∫ ω, ind ω ∂P = (p : ℝ) := by
    have hnull : NullMeasurableSet (finishA n ⁻¹' {true}) P :=
      (hlaw n).aemeasurable.nullMeasurable (measurableSet_singleton true)
    have hind_set : ind = (finishA n ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases h : finishA n ω = true <;> simp [ind, h]
    rw [hind_set, integral_indicator₀ hnull, setIntegral_const, smul_eq_mul, mul_one]
    change P.real {ω | finishA n ω = true} = (p : ℝ)
    rw [(hlaw n).measureReal_eq (measurableSet_singleton true)]
    exact boolBernoulli_real_singleton_true p
  have hint_aoi_eq : ∫ ω, aoi ω ∂P = 2 / (p : ℝ) := by
    dsimp only [aoi]
    rw [integral_add h12 (integrable_const 2), integral_add h1.1 h2.1, h1.2, h2.2, integral_const]
    simp only [probReal_univ, one_smul]; have hpne : (p : ℝ) ≠ 0 := hp.ne'; field_simp; ring
  rw [hprod_eq, hind_fn.integral_mul_eq_mul_integral hint_ind.aestronglyMeasurable
    (h12.add (integrable_const 2)).aestronglyMeasurable]
  change (∫ ω, ind ω ∂P) * (∫ ω, aoi ω ∂P) = 2
  rw [hint_ind_eq, hint_aoi_eq]; have hpne : (p : ℝ) ≠ 0 := hp.ne'; field_simp

/-- Stationary `ZW/Geo/1` average PAoI (expected peak AoI divided by refresh probability) equals
`2 / p` at every slot `n`. -/
theorem zwGeo_stationary_peak_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} (hp : 0 < (p : ℝ)) {finishA : ℕ → Ω → Bool}
    {st₀ : Ω → ℤ × ℤ} (hindep : iIndepFun finishA P)
    (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    (hstat : IsStationaryZWGeoInit p finishA st₀ P) (n : ℕ) :
    (∫ ω, (zwGeoPeak (fun k ↦ finishA k ω) (st₀ ω) n : ℝ) ∂P) /
        P.real {ω | zwGeoIsValid (fun k ↦ finishA k ω) (st₀ ω) n = true} =
      2 / (p : ℝ) := by
  rw [zwGeo_stationary_peak_integral_eq hp hindep hlaw hstat n,
    zwGeo_stationary_refresh_eq hlaw hstat n]

private lemma zwGeoState_le_max (f : ℕ → Bool) {st : ℤ × ℤ} {M : ℕ}
    (h1 : st.1 ≤ M) (h2 : st.2 ≤ M) (k : ℕ) :
    (zwGeoState f st k).1 ≤ max (M : ℤ) k ∧ (zwGeoState f st k).2 ≤ max (M : ℤ) k := by
  induction k with
  | zero => exact ⟨le_max_of_le_left h1, le_max_of_le_left h2⟩
  | succ k ih =>
    simp only [zwGeoState_succ, zwGeoStep_def]
    cases f k
    · exact ⟨le_trans ih.1 (max_le_max_left _ (by omega)),
        le_trans ih.2 (max_le_max_left _ (by omega))⟩
    · exact ⟨le_trans (max_le ih.1 ih.2) (max_le_max_left _ (by omega)), le_max_right _ _⟩

private lemma zwGeoState_eq_of_two_true_ge {f : ℕ → Bool} {st₁ st₂ : ℤ × ℤ} {M : ℕ}
    (h11 : st₁.1 ≤ M) (h12 : st₁.2 ≤ M) (h21 : st₂.1 ≤ M) (h22 : st₂.2 ≤ M)
    {j₁ j₂ : ℕ} (hMj : M ≤ j₁) (hj12 : j₁ < j₂) (hf1 : f j₁ = true) (hf2 : f j₂ = true) :
    ∀ n ≥ j₂ + 1, zwGeoState f st₁ n = zwGeoState f st₂ n := by
  have hinv : ∀ k ≥ j₁ + 1,
      (zwGeoState f st₁ k).1 < (zwGeoState f st₁ k).2 ∧
        (zwGeoState f st₂ k).1 < (zwGeoState f st₂ k).2 ∧
        (zwGeoState f st₁ k).2 = (zwGeoState f st₂ k).2 ∧
        (zwGeoState f st₁ k).2 ≤ (k : ℤ) := by
    intro k hk
    obtain ⟨d, rfl⟩ : ∃ d, k = (j₁ + 1) + d := ⟨k - (j₁ + 1), (Nat.add_sub_cancel' hk).symm⟩
    induction d with
    | zero =>
      have hmax1 := zwGeoState_le_max f h11 h12 j₁
      have hmax2 := zwGeoState_le_max f h21 h22 j₁
      rw [max_eq_right (Int.ofNat_le.mpr hMj)] at hmax1 hmax2
      rw [add_zero, zwGeoState_succ, zwGeoState_succ, zwGeoStep_def, zwGeoStep_def]
      simp only [hf1, ↓reduceIte]
      exact ⟨by omega, by omega, trivial, by omega⟩
    | succ d ih =>
      rcases ih (by omega) with ⟨ha, hb, hab, hle⟩
      rw [← add_assoc, zwGeoState_succ, zwGeoState_succ]; simp only [zwGeoStep_def]
      cases f (j₁ + 1 + d)
      · exact ⟨ha, hb, hab, by omega⟩
      · simp only [↓reduceIte]; rw [max_eq_right ha.le, max_eq_right hb.le, hab]
        exact ⟨by omega, by omega, trivial, by omega⟩
  intro n hn
  obtain ⟨d, rfl⟩ : ∃ d, n = (j₂ + 1) + d := ⟨n - (j₂ + 1), (Nat.add_sub_cancel' hn).symm⟩
  induction d with
  | zero =>
    rcases hinv j₂ (by omega) with ⟨ha, hb, hab, _⟩
    simp only [add_zero, zwGeoState_succ, zwGeoStep_def, hf2, ↓reduceIte]
    rw [max_eq_right ha.le, max_eq_right hb.le, hab]
  | succ d ih => rw [← add_assoc, zwGeoState_succ, zwGeoState_succ, ih (by omega)]

private lemma zwGeoAoI_abs_le {f : ℕ → Bool} (st : ℤ × ℤ) (n : ℕ) :
    |(zwGeoAoI f st n : ℝ)| ≤ (n : ℝ) + 1 + |st.1| + |st.2| := by
  have hmono : st.1 ≤ (zwGeoState f st n).1 := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact le_trans ih (zwGeoState_fst_mono f st n)
  let M := Int.natAbs st.1 + Int.natAbs st.2
  have hmax := (zwGeoState_le_max f (by omega : st.1 ≤ M) (by omega : st.2 ≤ M) n).1
  have habs : |(zwGeoAoI f st n : ℝ)| ≤ (n + 1 + M : ℕ) := by
    exact_mod_cast (by simp only [zwGeoAoI_def]; rw [abs_le]; constructor <;> omega :
      |zwGeoAoI f st n| ≤ ((n + 1 + M : ℕ) : ℤ))
  have hM : ((n + 1 + M : ℕ) : ℝ) ≤ (n : ℝ) + 1 + |st.1| + |st.2| := by
    have h1 : (st.1.natAbs : ℝ) = ((|st.1| : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs]
    have h2 : (st.2.natAbs : ℝ) = ((|st.2| : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs]
    simp only [M, Nat.cast_add, Nat.cast_one, h1, h2]; linarith
  exact le_trans habs hM

private lemma prob_not_two_true_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {finishA : ℕ → Ω → Bool} (hindep : iIndepFun finishA P)
    (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P) (M m : ℕ) :
    P.real {ω | ¬ ∃ j₁ j₂ : ℕ, M ≤ j₁ ∧ j₁ < j₂ ∧ j₂ < M + (m + 1) ∧
        finishA j₁ ω = true ∧ finishA j₂ ω = true} ≤
      ((m + 2 : ℕ) : ℝ) * (1 - (p : ℝ)) ^ m := by
  have := hindep.isProbabilityMeasure
  let idx := Finset.Ico M (M + (m + 1))
  let A₀ : Set Ω := ⋂ i ∈ idx, finishA i ⁻¹' {false}
  let Ak : ℕ → Set Ω := fun k ↦ ⋂ i ∈ idx.erase k, finishA i ⁻¹' {false}
  have hsub : {ω | ¬ ∃ j₁ j₂ : ℕ, M ≤ j₁ ∧ j₁ < j₂ ∧ j₂ < M + (m + 1) ∧
      finishA j₁ ω = true ∧ finishA j₂ ω = true} ⊆ A₀ ∪ ⋃ k ∈ idx, Ak k := by
    intro ω hω; simp only [mem_ofPred_eq, not_exists, not_and] at hω
    by_cases hex : ∃ k ∈ idx, finishA k ω = true
    · rcases hex with ⟨k, hk, hfk⟩
      refine Or.inr (mem_iUnion₂.mpr ⟨k, hk, mem_iInter₂.mpr fun i hi ↦ ?_⟩)
      rw [Finset.mem_erase, Finset.mem_Ico] at hi; rw [Finset.mem_Ico] at hk
      rw [mem_preimage, mem_singleton_iff]
      rcases lt_trichotomy i k with hik | rfl | hki
      · cases hval : finishA i ω <;> [rfl; exact False.elim (hω i k hi.2.1 hik hk.2 hval hfk)]
      · exact False.elim (hi.1 rfl)
      · cases hval : finishA i ω <;> [rfl; exact False.elim (hω k i hk.1 hki hi.2.2 hfk hval)]
    · push Not at hex
      refine Or.inl (mem_iInter₂.mpr fun i hi ↦ ?_); rw [mem_preimage, mem_singleton_iff]
      cases hval : finishA i ω <;> [rfl; exact False.elim (hex i hi hval)]
  have hprod_false : ∀ S : Finset ℕ,
      P.real (⋂ i ∈ S, finishA i ⁻¹' {false}) = (1 - (p : ℝ)) ^ S.card := by
    intro S
    rw [measureReal_def, hindep.measure_inter_preimage_eq_mul S
      (fun _ _ ↦ measurableSet_singleton false), ENNReal.toReal_prod]
    have hterm : ∀ i ∈ S, (P (finishA i ⁻¹' {false})).toReal = 1 - (p : ℝ) := fun i _ ↦ by
      change P.real {ω | finishA i ω = false} = 1 - (p : ℝ)
      rw [(hlaw i).measureReal_eq (measurableSet_singleton false)]
      exact boolBernoulli_real_singleton_false p
    rw [Finset.prod_congr rfl hterm, Finset.prod_const]
  have hP0 : P.real A₀ ≤ (1 - (p : ℝ)) ^ m := by
    rw [hprod_false idx, Nat.card_Ico, Nat.add_sub_cancel_left]
    exact pow_le_pow_of_le_one (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1) (by omega)
  have hunion : P.real (⋃ k ∈ idx, Ak k) ≤ ((m + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ^ m := by
    have hsum : ∑ k ∈ idx, P.real (Ak k) = ((m + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ^ m := by
      have hPk : ∀ k ∈ idx, P.real (Ak k) = (1 - (p : ℝ)) ^ m := fun k hk ↦ by
        rw [hprod_false (idx.erase k), Finset.card_erase_of_mem hk, Nat.card_Ico,
          Nat.add_sub_cancel_left, Nat.add_sub_cancel]
      rw [Finset.sum_congr rfl hPk, Finset.sum_const, Nat.card_Ico,
        Nat.add_sub_cancel_left, nsmul_eq_mul]
    exact le_trans (measureReal_biUnion_finset_le idx Ak) hsum.le
  have hmono := measureReal_mono hsub (measure_ne_top P _)
  have hadd := measureReal_union_le (μ := P) A₀ (⋃ k ∈ idx, Ak k)
  have hcast : ((m + 2 : ℕ) : ℝ) = 1 + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]; linarith

private def evalZwGeoState (st₀ : ℤ × ℤ) : ℕ → (ℕ → Bool) → ℤ × ℤ
  | 0, _ => st₀
  | n + 1, f => zwGeoStep n (evalZwGeoState st₀ n f) (f n)

private lemma evalZwGeoState_eq (st₀ : ℤ × ℤ) (n : ℕ) (f : ℕ → Bool) :
    evalZwGeoState st₀ n f = zwGeoState f st₀ n := by
  induction n with | zero => rfl | succ n ih => simp only [evalZwGeoState, zwGeoState_succ, ih]

private lemma measurable_evalZwGeoState (st₀ : ℤ × ℤ) (n : ℕ) :
    Measurable (evalZwGeoState st₀ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (Measurable.of_discrete (f := fun x : (ℤ × ℤ) × Bool ↦ zwGeoStep n x.1 x.2)).comp
      (ih.prodMk (measurable_pi_apply n))

private lemma aemeasurable_zwGeoState {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {finishA : ℕ → Ω → Bool} (hmeas : ∀ k, AEMeasurable (finishA k) P)
    (st₀ : ℤ × ℤ) (n : ℕ) :
    AEMeasurable (fun ω ↦ zwGeoState (fun k ↦ finishA k ω) st₀ n) P := by
  have heq : (fun ω ↦ zwGeoState (fun k ↦ finishA k ω) st₀ n) =
      evalZwGeoState st₀ n ∘ (fun ω k ↦ finishA k ω) :=
    funext fun ω ↦ (evalZwGeoState_eq st₀ n _).symm
  rw [heq]; exact (measurable_evalZwGeoState st₀ n).comp_aemeasurable (AEMeasurable.of_eval hmeas)

private lemma measurable_eval_zwGeoFunc {Ω : Type*} [MeasurableSpace Ω]
    (h : ℕ → Ω → Bool) (st₀ : ℤ × ℤ) (n : ℕ) (hh : ∀ k, Measurable (h k))
    (F : (ℕ → Bool) → ℤ × ℤ → ℕ → ℤ)
    (hF_state : ∀ f₁ f₂ st₁ st₂ n,
      zwGeoState f₁ st₁ n = zwGeoState f₂ st₂ n →
      zwGeoState f₁ st₁ (n + 1) = zwGeoState f₂ st₂ (n + 1) →
      F f₁ st₁ n = F f₂ st₂ n) :
    Measurable (fun ω ↦ (F (fun k ↦ h k ω) st₀ n : ℝ)) := by
  have hfin : (fun ω ↦ (F (fun k ↦ h k ω) st₀ n : ℝ)) =
      (fun z : Fin (n + 1) → Bool ↦
        (F (fun k ↦ if hk : k < n + 1 then z ⟨k, hk⟩ else false) st₀ n : ℝ)) ∘
        (fun ω (i : Fin (n + 1)) ↦ h i.1 ω) := by
    ext ω
    have hsub : ∀ k ≤ n + 1,
        zwGeoState (fun k ↦ h k ω) st₀ k =
          zwGeoState (fun k ↦ if hk : k < n + 1 then h k ω else false) st₀ k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ihk => rw [zwGeoState_succ, zwGeoState_succ, ihk (by omega), dite_eq_left (by omega)]
    exact congrArg Int.cast (hF_state _ _ st₀ st₀ n (hsub n (by omega)) (hsub (n + 1) le_rfl))
  rw [hfin]; exact Measurable.of_discrete.comp (Measurable.of_eval fun i ↦ hh i.1)

private lemma prod_zwGeo_setup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {g : ℕ → Ω → Bool} (hg_meas : ∀ k, Measurable (g k))
    (hindep : iIndepFun g P) (hlaw : ∀ k, HasLaw (g k) (boolBernoulli p) P) :
    let Q : Measure (ℕ × ℕ) := (geometricMeasure p).prod (geometricMeasure p)
    let P' : Measure (Ω × (ℕ × ℕ)) := P.prod Q
    let g' : ℕ → Ω × (ℕ × ℕ) → Bool := fun k x ↦ g k x.1
    let st_stat : Ω × (ℕ × ℕ) → ℤ × ℤ := fun x ↦ (-(x.2.1 : ℤ) - (x.2.2 : ℤ) - 1, -(x.2.1 : ℤ))
    iIndepFun g' P' ∧ (∀ k, HasLaw (g' k) (boolBernoulli p) P') ∧
      IsStationaryZWGeoInit p g' st_stat P' := by
  have := hindep.isProbabilityMeasure
  intro Q P' g' st_stat
  have hind' : iIndepFun g' P' := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    rw [show (⋂ i ∈ S, g' i ⁻¹' sets i) = (⋂ i ∈ S, g i ⁻¹' sets i) ×ˢ Set.univ by
      ext ⟨ω, sr⟩; simp [g'], Measure.prod_prod, measure_univ, mul_one,
      hindep.measure_inter_preimage_eq_mul S hsets]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show g' i ⁻¹' sets i = (g i ⁻¹' sets i) ×ˢ Set.univ by ext ⟨ω, sr⟩; simp [g'],
      Measure.prod_prod, measure_univ, mul_one]
  refine ⟨hind', fun k ↦ (hlaw k).comp measurePreserving_fst.hasLaw,
    ⟨fun x ↦ x.2.1, fun x ↦ x.2.2, fun _ ↦ rfl,
      (measurePreserving_fst (μ := geometricMeasure p) (ν := geometricMeasure p)).comp
        measurePreserving_snd |>.hasLaw,
      (measurePreserving_snd (μ := geometricMeasure p) (ν := geometricMeasure p)).comp
        measurePreserving_snd |>.hasLaw,
      ?_, (indepFun_fst_snd_prod P Q).symm.comp measurable_id (Measurable.of_eval hg_meas)⟩⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
  have hmap : P'.map (fun x : Ω × (ℕ × ℕ) ↦ (x.2.1, x.2.2)) = Q := measurePreserving_snd.map_eq
  have hmap1 : P'.map (fun x : Ω × (ℕ × ℕ) ↦ x.2.1) = Q.map Prod.fst := by
    change P'.map (Prod.fst ∘ Prod.snd) = Q.map Prod.fst
    rw [← Measure.map_map measurable_fst measurable_snd, measurePreserving_snd.map_eq]
  have hmap2 : P'.map (fun x : Ω × (ℕ × ℕ) ↦ x.2.2) = Q.map Prod.snd := by
    change P'.map (Prod.snd ∘ Prod.snd) = Q.map Prod.snd
    rw [← Measure.map_map measurable_snd measurable_snd, measurePreserving_snd.map_eq]
  have hQid : Measure.map (fun ω : ℕ × ℕ ↦ (ω.1, ω.2)) Q = Q := Measure.map_id
  rw [hmap, hmap1, hmap2]; conv_lhs => rw [← hQid]
  exact (indepFun_iff_map_prod_eq_prod_map_map
    measurable_fst.aemeasurable measurable_snd.aemeasurable).mp
      (indepFun_fst_snd_prod (geometricMeasure p) (geometricMeasure p))

private lemma tendsto_pow_mul_geom_zero (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ k * q ^ m) atTop (nhds 0) := by
  rcases eq_or_lt_of_le hq0 with rfl | hqpos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm; simp [zero_pow (by omega : m ≠ 0)]
  · let a : ℝ := -Real.log q
    have ha : 0 < a := neg_pos.mpr (Real.log_neg hqpos hq1)
    have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const ha)
    have hrew : (fun m : ℕ ↦ (m : ℝ) ^ k * q ^ m) =
        fun m : ℕ ↦ a⁻¹ ^ k * (((m : ℝ) * a) ^ k * Real.exp (-((m : ℝ) * a))) := by
      ext m
      have hexp : Real.exp (-((m : ℝ) * a)) = q ^ m := by
        rw [show -((m : ℝ) * a) = (m : ℝ) * Real.log q by simp only [a]; ring,
          Real.exp_nat_mul, Real.exp_log hqpos]
      have hane : a ^ k ≠ 0 := pow_ne_zero k ha.ne'
      rw [hexp, mul_pow (m : ℝ) a, inv_pow]; field_simp
    rw [hrew]; simpa using hlim.const_mul (a⁻¹ ^ k)

private lemma tendsto_poly_mul_geom_zero (p : unitInterval) (hp : 0 < (p : ℝ)) (C : ℝ) :
    Tendsto (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) * (3 * (m : ℝ) + C) * (1 - (p : ℝ)) ^ m)
      atTop (nhds 0) := by
  have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hq1 : 1 - (p : ℝ) < 1 := sub_lt_self 1 hp
  have hexp : (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) * (3 * (m : ℝ) + C) * (1 - (p : ℝ)) ^ m) =
      fun m : ℕ ↦ 3 * ((m : ℝ) ^ 2 * (1 - (p : ℝ)) ^ m) +
        (C + 6) * ((m : ℝ) ^ 1 * (1 - (p : ℝ)) ^ m) +
        (2 * C) * ((m : ℝ) ^ 0 * (1 - (p : ℝ)) ^ m) := by ext m; push_cast; ring
  rw [hexp]
  simpa using (((tendsto_pow_mul_geom_zero 2 hq0 hq1).const_mul 3).add
    ((tendsto_pow_mul_geom_zero 1 hq0 hq1).const_mul (C + 6))).add
    ((tendsto_pow_mul_geom_zero 0 hq0 hq1).const_mul (2 * C))

private lemma zwGeo_tendsto_coupled_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} (hp : 0 < (p : ℝ)) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    (st₀ : ℤ × ℤ) (F : (ℕ → Bool) → ℤ × ℤ → ℕ → ℤ) (L : ℝ)
    (hF_abs : ∀ f st n, |(F f st n : ℝ)| ≤ (n : ℝ) + 1 + |st.1| + |st.2|)
    (hF_state : ∀ f₁ f₂ st₁ st₂ n,
      zwGeoState f₁ st₁ n = zwGeoState f₂ st₂ n →
      zwGeoState f₁ st₁ (n + 1) = zwGeoState f₂ st₂ (n + 1) →
      F f₁ st₁ n = F f₂ st₂ n)
    (hF_stat : ∀ {P' : Measure (Ω × (ℕ × ℕ))} {g' : ℕ → Ω × (ℕ × ℕ) → Bool}
      {st' : Ω × (ℕ × ℕ) → ℤ × ℤ},
      iIndepFun g' P' → (∀ k, HasLaw (g' k) (boolBernoulli p) P') →
      IsStationaryZWGeoInit p g' st' P' → ∀ n,
      Integrable (fun ω' ↦ (F (fun k ↦ g' k ω') (st' ω') n : ℝ)) P' ∧
        ∫ ω', (F (fun k ↦ g' k ω') (st' ω') n : ℝ) ∂P' = L) :
    Tendsto (fun n ↦ ∫ ω, (F (fun k ↦ finishA k ω) st₀ n : ℝ) ∂P) atTop (nhds L) := by
  have := hindep.isProbabilityMeasure
  let g : ℕ → Ω → Bool := fun k ↦ (hlaw k).aemeasurable.mk (finishA k)
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦ (hlaw k).aemeasurable.measurable_mk
  have hae : ∀ k, finishA k =ᵐ[P] g k := fun k ↦ (hlaw k).aemeasurable.ae_eq_mk
  have hind_g : iIndepFun g P := hindep.congr hae
  have hlaw_g : ∀ k, HasLaw (g k) (boolBernoulli p) P := fun k ↦ (hlaw k).congr (hae k).symm
  have hae_all : ∀ᵐ ω ∂P, ∀ k, finishA k ω = g k ω := ae_all_iff.2 hae
  have hint_eq : ∀ n, ∫ ω, (F (fun k ↦ finishA k ω) st₀ n : ℝ) ∂P =
      ∫ ω, (F (fun k ↦ g k ω) st₀ n : ℝ) ∂P := fun n ↦ integral_congr_ae (by
    filter_upwards [hae_all] with ω hω
    have hfun : (fun k ↦ finishA k ω) = (fun k ↦ g k ω) := funext hω
    rw [hfun])
  simp_rw [hint_eq]
  let Q : Measure (ℕ × ℕ) := (geometricMeasure p).prod (geometricMeasure p)
  let P' : Measure (Ω × (ℕ × ℕ)) := P.prod Q
  let g' : ℕ → Ω × (ℕ × ℕ) → Bool := fun k x ↦ g k x.1
  let st_stat : Ω × (ℕ × ℕ) → ℤ × ℤ := fun x ↦ (-(x.2.1 : ℤ) - (x.2.2 : ℤ) - 1, -(x.2.1 : ℤ))
  obtain ⟨hind', hlaw', hstat⟩ := prod_zwGeo_setup hg_meas hind_g hlaw_g
  have hg'_meas : ∀ k, Measurable (g' k) := fun k ↦ (hg_meas k).comp measurable_fst
  let M : ℕ := Int.natAbs st₀.1 + Int.natAbs st₀.2
  let C : ℝ := 3 * (M : ℝ) + 6 + |st₀.1| + |st₀.2| + 3 * ((1 - (p : ℝ)) / (p : ℝ))
  have hbound : ∀ m : ℕ,
      |∫ ω, (F (fun k ↦ g k ω) st₀ (M + (m + 1)) : ℝ) ∂P - L| ≤
        ((m + 2 : ℕ) : ℝ) * (3 * (m : ℝ) + C) * (1 - (p : ℝ)) ^ m := by
    intro m; let n := M + (m + 1)
    have _hint1_g : Integrable (fun ω ↦ (F (fun k ↦ g k ω) st₀ n : ℝ)) P :=
      Integrable.of_bound
        (measurable_eval_zwGeoFunc g st₀ n hg_meas F hF_state).aestronglyMeasurable
        ((n : ℝ) + 1 + |st₀.1| + |st₀.2|) (ae_of_all P fun ω ↦ hF_abs _ st₀ n)
    have hint1 : Integrable (fun x : Ω × (ℕ × ℕ) ↦ (F (fun k ↦ g' k x) st₀ n : ℝ)) P' :=
      Integrable.of_bound
        (measurable_eval_zwGeoFunc g' st₀ n hg'_meas F hF_state).aestronglyMeasurable
        ((n : ℝ) + 1 + |st₀.1| + |st₀.2|) (ae_of_all P' fun x ↦ hF_abs _ st₀ n)
    obtain ⟨hint2, heq_stat⟩ := hF_stat hind' hlaw' hstat n
    have heq_fst : ∫ ω, (F (fun k ↦ g k ω) st₀ n : ℝ) ∂P =
        ∫ x : Ω × (ℕ × ℕ), (F (fun k ↦ g' k x) st₀ n : ℝ) ∂P' := by
      have hmul : (fun x : Ω × (ℕ × ℕ) ↦ (F (fun k ↦ g' k x) st₀ n : ℝ)) =
          fun x ↦ (fun ω ↦ (F (fun k ↦ g k ω) st₀ n : ℝ)) x.1 *
            (fun _ : ℕ × ℕ ↦ (1 : ℝ)) x.2 := by ext x; simp [g']
      dsimp only [P']
      rw [hmul, integral_prod_mul (f := fun ω ↦ (F (fun k ↦ g k ω) st₀ n : ℝ))
        (g := fun _ : ℕ × ℕ ↦ (1 : ℝ)), integral_const]; simp [Q]
    rw [heq_fst, ← heq_stat, ← integral_sub hint1 hint2]
    let E₀ : Set Ω := {ω | ¬ ∃ j₁ j₂ : ℕ, M ≤ j₁ ∧ j₁ < j₂ ∧ j₂ < M + (m + 1) ∧
      g j₁ ω = true ∧ g j₂ ω = true}
    have hE₀_meas : MeasurableSet E₀ := by
      rw [show E₀ = (⋃ j₁ ∈ Finset.Ico M (M + (m + 1)),
          ⋃ j₂ ∈ Finset.Ico (j₁ + 1) (M + (m + 1)), (g j₁ ⁻¹' {true} ∩ g j₂ ⁻¹' {true}))ᶜ by
        ext ω; simp only [E₀, mem_ofPred_eq, mem_compl_iff, mem_iUnion, Finset.mem_Ico,
          mem_inter_iff, mem_preimage, mem_singleton_iff]; push Not
        exact ⟨fun h j₁ hj₁ j₂ hj₂ ↦ h j₁ j₂ hj₁.1 hj₂.1 hj₂.2,
          fun h j₁ j₂ hMj hj12 hj2 ↦ h j₁ ⟨hMj, by omega⟩ j₂ ⟨by omega, hj2⟩⟩]
      exact MeasurableSet.compl (Finset.measurableSet_biUnion _ fun j₁ _ ↦
        Finset.measurableSet_biUnion _ fun j₂ _ ↦
          (hg_meas j₁ (measurableSet_singleton true)).inter
            (hg_meas j₂ (measurableSet_singleton true)))
    let boundSR : ℕ × ℕ → ℝ := fun sr ↦
      2 * (sr.1 : ℝ) + (sr.2 : ℝ) + (3 * (m : ℝ) + 3 * (M : ℝ) + 6 + |st₀.1| + |st₀.2|)
    have hpt : ∀ x : Ω × (ℕ × ℕ),
        |(F (fun k ↦ g' k x) st₀ n : ℝ) - (F (fun k ↦ g' k x) (st_stat x) n : ℝ)| ≤
          (E₀.indicator (fun _ ↦ (1 : ℝ)) x.1) * boundSR x.2 := by
      rintro ⟨ω, sr⟩; by_cases hω : ω ∈ E₀
      · rw [indicator_of_mem hω, one_mul]
        have h1 := hF_abs (fun k ↦ g k ω) st₀ n
        have h2 : |(F (fun k ↦ g k ω) (-(sr.1 : ℤ) - (sr.2 : ℤ) - 1, -(sr.1 : ℤ)) n : ℝ)| ≤
            2 * (sr.1 : ℝ) + (sr.2 : ℝ) + 2 * (n : ℝ) + 2 := by
          have hle := hF_abs (fun k ↦ g k ω) (-(sr.1 : ℤ) - (sr.2 : ℤ) - 1, -(sr.1 : ℤ)) n
          dsimp only at hle
          rw [abs_of_nonpos (by omega : -(sr.1 : ℤ) - (sr.2 : ℤ) - 1 ≤ 0),
            abs_of_nonpos (by omega : -(sr.1 : ℤ) ≤ 0)] at hle
          push_cast at hle; linarith
        have htri := abs_sub (F (fun k ↦ g k ω) st₀ n : ℝ)
          (F (fun k ↦ g k ω) (-(sr.1 : ℤ) - (sr.2 : ℤ) - 1, -(sr.1 : ℤ)) n : ℝ)
        have hn_cast : (n : ℝ) = (M : ℝ) + (m : ℝ) + 1 := by
          simp only [n, Nat.cast_add, Nat.cast_one]; ring
        simp only [g', st_stat, boundSR]; linarith
      · rw [indicator_of_notMem hω, zero_mul]
        simp only [E₀, mem_ofPred_eq, not_not] at hω
        rcases hω with ⟨j₁, j₂, hMj, hj12, hj2, hg1, hg2⟩
        rw [hF_state _ _ st₀ (st_stat (ω, sr)) n
          (zwGeoState_eq_of_two_true_ge (st₁ := st₀) (st₂ := st_stat (ω, sr)) (M := M)
            (by omega) (by omega) (by dsimp [st_stat]; omega) (by dsimp [st_stat]; omega)
            hMj hj12 hg1 hg2 n (by omega))
          (zwGeoState_eq_of_two_true_ge (st₁ := st₀) (st₂ := st_stat (ω, sr)) (M := M)
            (by omega) (by omega) (by dsimp [st_stat]; omega) (by dsimp [st_stat]; omega)
            hMj hj12 hg1 hg2 (n + 1) (by omega)),
          sub_self, abs_zero]
    have hQid : HasLaw (id : ℕ × ℕ → ℕ × ℕ) Q Q := HasLaw.id
    have h1 := integrable_of_hasLaw_geom (hasLaw_fst_prod_geom hQid)
    have h2 := integrable_of_hasLaw_geom (hasLaw_snd_prod_geom hQid)
    dsimp only [id] at h1 h2
    have h12Q : Integrable (fun sr : ℕ × ℕ ↦ 2 * (sr.1 : ℝ) + (sr.2 : ℝ)) Q :=
      (h1.1.const_mul 2).add h2.1
    have hint_bound : Integrable (fun x : Ω × (ℕ × ℕ) ↦
        (E₀.indicator (fun _ ↦ (1 : ℝ)) x.1) * boundSR x.2) P' :=
      ((integrable_const (1 : ℝ)).indicator hE₀_meas).mul_prod (h12Q.add (integrable_const _))
    have hnorm : ‖∫ x : Ω × (ℕ × ℕ), ((F (fun k ↦ g' k x) st₀ n : ℝ) -
        (F (fun k ↦ g' k x) (st_stat x) n : ℝ)) ∂P'‖ ≤
        ∫ x : Ω × (ℕ × ℕ), (E₀.indicator (fun _ ↦ (1 : ℝ)) x.1) * boundSR x.2 ∂P' :=
      norm_integral_le_of_norm_le hint_bound (ae_of_all P' fun x ↦ by
        simpa [Real.norm_eq_abs] using hpt x)
    rw [Real.norm_eq_abs] at hnorm
    have hprod_int : ∫ x : Ω × (ℕ × ℕ),
        (E₀.indicator (fun _ ↦ (1 : ℝ)) x.1) * boundSR x.2 ∂P' =
        P.real E₀ * (3 * (m : ℝ) + C) := by
      rw [integral_prod_mul, integral_indicator hE₀_meas, setIntegral_const, smul_eq_mul, mul_one]
      have hright : ∫ sr : ℕ × ℕ, boundSR sr ∂Q = 3 * (m : ℝ) + C := by
        change ∫ sr : ℕ × ℕ, (2 * (sr.1 : ℝ) + (sr.2 : ℝ)) +
          (3 * (m : ℝ) + 3 * (M : ℝ) + 6 + |st₀.1| + |st₀.2|) ∂Q = 3 * (m : ℝ) + C
        rw [integral_add h12Q (integrable_const _), integral_add (h1.1.const_mul 2) h2.1,
          integral_const_mul, h1.2, h2.2, integral_const]
        simp only [probReal_univ, one_smul, C, Q]; ring
      rw [hright]
    have hnonneg : 0 ≤ 3 * (m : ℝ) + C := by
      have : 0 ≤ (1 - (p : ℝ)) / (p : ℝ) := div_nonneg (sub_nonneg.mpr p.2.2) hp.le
      simp only [C]; positivity
    have hmul := mul_le_mul_of_nonneg_right (prob_not_two_true_ge hind_g hlaw_g M m) hnonneg
    have hmul' : ((m + 2 : ℕ) : ℝ) * (1 - (p : ℝ)) ^ m * (3 * (m : ℝ) + C) =
        ((m + 2 : ℕ) : ℝ) * (3 * (m : ℝ) + C) * (1 - (p : ℝ)) ^ m := by ring
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero, ← tendsto_add_atTop_iff_nat (M + 1)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_poly_mul_geom_zero p hp C) (fun m ↦ norm_nonneg _) (fun m ↦ ?_)
  have hcomm : m + (M + 1) = M + (m + 1) := by omega
  simpa [Real.norm_eq_abs, hcomm] using hbound m

/-- Asymptotic convergence of expected `ZW/Geo/1` instantaneous AoI to `2 / p` from any
deterministic initial state `st₀`. -/
theorem zwGeo_tendsto_aoi_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} (hp : 0 < (p : ℝ)) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    (st₀ : ℤ × ℤ) :
    Tendsto (fun n ↦ ∫ ω, (zwGeoAoI (fun k ↦ finishA k ω) st₀ n : ℝ) ∂P)
      atTop (nhds (2 / (p : ℝ))) := by
  refine zwGeo_tendsto_coupled_integral hp hindep hlaw st₀ zwGeoAoI (2 / (p : ℝ))
    (fun _ st n ↦ zwGeoAoI_abs_le st n) (fun f₁ f₂ st₁ st₂ n h0 _ ↦ by simp [zwGeoAoI_def, h0]) ?_
  intro P' g' st' hind' hlaw' hstat n
  have := hind'.isProbabilityMeasure
  rcases hstat with ⟨s₀, r₀, hst₀, hs₀, hr₀, hind_sr, hind_proc⟩
  have hp0 : p ≠ 0 := unitInterval.pos_iff_ne_zero.mp (unitInterval.coe_pos.mp hp)
  have hsr := (srSeq_hasLaw_and_indep hp0 hind' hlaw' hs₀ hr₀ hind_sr hind_proc n).1
  have h1 := integrable_of_hasLaw_geom (hasLaw_fst_prod_geom hsr)
  have h2 := integrable_of_hasLaw_geom (hasLaw_snd_prod_geom hsr)
  refine ⟨?_, zwGeo_stationary_aoi_eq hp hind' hlaw' ⟨s₀, r₀, hst₀, hs₀, hr₀, hind_sr, hind_proc⟩ n⟩
  rw [show (fun ω' ↦ (zwGeoAoI (fun k ↦ g' k ω') (st' ω') n : ℝ)) =
      fun ω' ↦ ((srSeq g' s₀ r₀ n ω').1 : ℝ) + ((srSeq g' s₀ r₀ n ω').2 : ℝ) + 2 by
    ext ω'; rw [hst₀ ω', srSeq_zwGeoAoI_eq]; push_cast; ring]
  exact (h1.1.add h2.1).add (integrable_const 2)

/-- Cesàro time-average convergence of expected `ZW/Geo/1` instantaneous AoI to `2 / p` from any
deterministic initial state `st₀`. -/
theorem zwGeo_cesaro_aoi_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} (hp : 0 < (p : ℝ)) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    (st₀ : ℤ × ℤ) :
    Tendsto (fun N : ℕ ↦
        (∑ n ∈ Finset.range N, ∫ ω, (zwGeoAoI (fun k ↦ finishA k ω) st₀ n : ℝ) ∂P) / N)
      atTop (nhds (2 / (p : ℝ))) := by
  convert (zwGeo_tendsto_aoi_eq hp hindep hlaw st₀).cesaro using 2; ring

/-- Asymptotic convergence of the `ZW/Geo/1` refresh probability to `p` from any deterministic
initial state `st₀`. -/
theorem zwGeo_tendsto_refresh_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} (hp : 0 < (p : ℝ)) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    (st₀ : ℤ × ℤ) :
    Tendsto (fun n ↦ P.real {ω | zwGeoIsValid (fun k ↦ finishA k ω) st₀ n = true})
      atTop (nhds (p : ℝ)) := by
  have := hindep.isProbabilityMeasure
  let F : (ℕ → Bool) → ℤ × ℤ → ℕ → ℤ := fun f st n ↦ if zwGeoIsValid f st n then 1 else 0
  have hrew : ∀ n, P.real {ω | zwGeoIsValid (fun k ↦ finishA k ω) st₀ n = true} =
      ∫ ω, (F (fun k ↦ finishA k ω) st₀ n : ℝ) ∂P := by
    intro n
    have hmeas : NullMeasurableSet {ω | zwGeoIsValid (fun k ↦ finishA k ω) st₀ n = true} P := by
      have hpair := (aemeasurable_zwGeoState (fun k ↦ (hlaw k).aemeasurable) st₀ n).prodMk
        (aemeasurable_zwGeoState (fun k ↦ (hlaw k).aemeasurable) st₀ (n + 1))
      have hset_eq : {ω | zwGeoIsValid (fun k ↦ finishA k ω) st₀ n = true} =
          (fun ω ↦ (zwGeoState (fun k ↦ finishA k ω) st₀ n,
            zwGeoState (fun k ↦ finishA k ω) st₀ (n + 1))) ⁻¹'
            {x : (ℤ × ℤ) × (ℤ × ℤ) | x.1.1 < x.2.1} := by
        ext ω; simp only [mem_ofPred_eq, mem_preimage, zwGeoIsValid_iff]
      rw [hset_eq]
      exact hpair.nullMeasurable MeasurableSet.of_discrete
    have hF_ind : (fun ω ↦ (F (fun k ↦ finishA k ω) st₀ n : ℝ)) =
        {ω | zwGeoIsValid (fun k ↦ finishA k ω) st₀ n = true}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; dsimp only [F]
      by_cases h : zwGeoIsValid (fun k ↦ finishA k ω) st₀ n = true
      · rw [ite_eq_left h, indicator_of_mem h]; norm_num
      · rw [ite_eq_right h, indicator_of_notMem h]; norm_num
    rw [hF_ind, integral_indicator₀ hmeas, setIntegral_const, smul_eq_mul, mul_one]
  simp_rw [hrew]
  refine zwGeo_tendsto_coupled_integral hp hindep hlaw st₀ F (p : ℝ)
    (fun f st n ↦ ?_)
    (fun f₁ f₂ st₁ st₂ n h0 h1 ↦ by
      dsimp only [F]; rw [zwGeoIsValid_def, zwGeoIsValid_def, h0, h1]) ?_
  · have h1 : (0 : ℝ) ≤ |(st.1 : ℝ)| := abs_nonneg _
    have h2 : (0 : ℝ) ≤ |(st.2 : ℝ)| := abs_nonneg _
    simp only [F]; split_ifs <;> simp <;> linarith
  · intro P' g' st' hind' hlaw' hstat n
    have := hind'.isProbabilityMeasure
    rcases hstat with ⟨s₀, r₀, hst₀, hs₀, hr₀, hind_sr, hind_proc⟩
    have hfn : (fun ω' ↦ (F (fun k ↦ g' k ω') (st' ω') n : ℝ)) =
        fun ω' ↦ if g' n ω' then 1 else 0 := by
      ext ω'; dsimp only [F]; rw [hst₀ ω', srSeq_zwGeoIsValid_eq]; cases g' n ω' <;> simp
    have hint : Integrable (fun ω' ↦ (F (fun k ↦ g' k ω') (st' ω') n : ℝ)) P' := by
      rw [hfn]
      refine Integrable.of_bound ((Measurable.of_discrete (f := fun b : Bool ↦
        if b then (1 : ℝ) else 0)).comp_aemeasurable (hlaw' n).aemeasurable).aestronglyMeasurable
        1 (ae_of_all P' fun ω' ↦ ?_)
      by_cases h : g' n ω' <;> simp [h]
    refine ⟨hint, ?_⟩
    have hnull : NullMeasurableSet (g' n ⁻¹' {true}) P' :=
      (hlaw' n).aemeasurable.nullMeasurable (measurableSet_singleton true)
    rw [hfn, show (fun ω' ↦ if g' n ω' then (1 : ℝ) else 0) =
        (g' n ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) by
      ext ω'; by_cases h : g' n ω' = true <;> simp [h],
      integral_indicator₀ hnull, setIntegral_const, smul_eq_mul, mul_one]
    change P'.real {ω' | g' n ω' = true} = (p : ℝ)
    rw [(hlaw' n).measureReal_eq (measurableSet_singleton true)]
    exact boolBernoulli_real_singleton_true p

/-- Asymptotic convergence of unconditional expected `ZW/Geo/1` peak AoI per slot to `2` from
any deterministic initial state `st₀`. -/
theorem zwGeo_tendsto_peak_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} (hp : 0 < (p : ℝ)) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    (st₀ : ℤ × ℤ) :
    Tendsto (fun n ↦ ∫ ω, (zwGeoPeak (fun k ↦ finishA k ω) st₀ n : ℝ) ∂P)
      atTop (nhds 2) := by
  refine zwGeo_tendsto_coupled_integral hp hindep hlaw st₀ zwGeoPeak 2
    (fun f st n ↦ ?_)
    (fun f₁ f₂ st₁ st₂ n h0 h1 ↦ by
      rw [zwGeoPeak_def, zwGeoPeak_def, zwGeoIsValid_def, zwGeoIsValid_def,
        zwGeoAoI_def, zwGeoAoI_def, h0, h1])
    ?_
  · simp only [zwGeoPeak_def]; split_ifs
    · exact zwGeoAoI_abs_le st n
    · simp only [Int.cast_zero, abs_zero]; positivity
  · intro P' g' st' hind' hlaw' hstat n
    have := hind'.isProbabilityMeasure
    rcases hstat with ⟨s₀, r₀, hst₀, hs₀, hr₀, hind_sr, hind_proc⟩
    have hp0 : p ≠ 0 := unitInterval.pos_iff_ne_zero.mp (unitInterval.coe_pos.mp hp)
    have hsr := (srSeq_hasLaw_and_indep hp0 hind' hlaw' hs₀ hr₀ hind_sr hind_proc n).1
    have h1 := integrable_of_hasLaw_geom (hasLaw_fst_prod_geom hsr)
    have h2 := integrable_of_hasLaw_geom (hasLaw_snd_prod_geom hsr)
    have hdom : Integrable (fun ω' ↦ ((srSeq g' s₀ r₀ n ω').1 : ℝ) +
        ((srSeq g' s₀ r₀ n ω').2 : ℝ) + 2) P' := (h1.1.add h2.1).add (integrable_const 2)
    have hfn : (fun ω' ↦ (zwGeoPeak (fun k ↦ g' k ω') (st' ω') n : ℝ)) =
        (fun x : Bool × (ℕ × ℕ) ↦ if x.1 then (x.2.1 : ℝ) + (x.2.2 : ℝ) + 2 else 0) ∘
          (fun ω' ↦ (g' n ω', srSeq g' s₀ r₀ n ω')) := by
      ext ω'; simp only [Function.comp_apply, zwGeoPeak_def]
      rw [hst₀ ω', srSeq_zwGeoIsValid_eq, srSeq_zwGeoAoI_eq]; cases g' n ω' <;> simp
    have hint : Integrable (fun ω' ↦ (zwGeoPeak (fun k ↦ g' k ω') (st' ω') n : ℝ)) P' := by
      rw [hfn]
      refine hdom.mono' (Measurable.of_discrete.comp_aemeasurable
        ((hlaw' n).aemeasurable.prodMk hsr.aemeasurable)).aestronglyMeasurable
        (ae_of_all P' fun ω' ↦ ?_)
      simp only [Function.comp_apply]; cases g' n ω'
      · simp only [Bool.false_eq_true, ↓reduceIte, norm_zero]; positivity
      · simp only [↓reduceIte, Real.norm_eq_abs]
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((srSeq g' s₀ r₀ n ω').1 : ℝ) +
          ((srSeq g' s₀ r₀ n ω').2 : ℝ) + 2)]
    exact ⟨hint, zwGeo_stationary_peak_integral_eq hp hind' hlaw'
      ⟨s₀, r₀, hst₀, hs₀, hr₀, hind_sr, hind_proc⟩ n⟩

/-- Canonical sample space `ℕ → Bool` for the discrete-time Bernoulli slot completion process. -/
abbrev canonicalGeoDOmega := ℕ → Bool

/-- Canonical product probability measure `Measure.infinitePi (fun _ ↦ boolBernoulli p)` on
`canonicalGeoDOmega`. -/
noncomputable def canonicalGeoDMeasure (p : unitInterval) : Measure canonicalGeoDOmega :=
  Measure.infinitePi fun _ ↦ boolBernoulli p

lemma canonicalGeoDMeasure_def (p : unitInterval) :
    canonicalGeoDMeasure p = Measure.infinitePi fun _ ↦ boolBernoulli p := rfl

instance isProbabilityMeasure_canonicalGeoDMeasure (p : unitInterval) :
    IsProbabilityMeasure (canonicalGeoDMeasure p) := by
  rw [canonicalGeoDMeasure_def]; infer_instance

/-- The coordinate projections on `canonicalGeoDOmega` are mutually independent under
`canonicalGeoDMeasure p`. -/
theorem canonicalGeoD_iIndepFun (p : unitInterval) :
    iIndepFun (fun k (ω : canonicalGeoDOmega) ↦ ω k) (canonicalGeoDMeasure p) := by
  rw [canonicalGeoDMeasure_def]
  exact TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ boolBernoulli p)

/-- Each coordinate projection on `canonicalGeoDOmega` has law `boolBernoulli p`. -/
theorem canonicalGeoD_hasLaw (p : unitInterval) (k : ℕ) :
    HasLaw (fun ω : canonicalGeoDOmega ↦ ω k) (boolBernoulli p) (canonicalGeoDMeasure p) :=
  ⟨(measurable_pi_apply k).aemeasurable,
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ boolBernoulli p) k⟩

/-- Canonical sample space `(ℕ → Bool) × ℕ × ℕ` carrying both the i.i.d. Bernoulli slot
completion sequence and the stationary initial state `(elapsed, prevService)`. -/
abbrev canonicalZWGeoStationaryOmega := (ℕ → Bool) × ℕ × ℕ

/-- Canonical stationary probability measure for the `ZW/Geo/1` queue. -/
noncomputable def canonicalZWGeoStationaryMeasure (p : unitInterval) :
    Measure canonicalZWGeoStationaryOmega :=
  (canonicalGeoDMeasure p).prod ((geometricMeasure p).prod (geometricMeasure p))

instance isProbabilityMeasure_canonicalZWGeoStationaryMeasure (p : unitInterval) :
    IsProbabilityMeasure (canonicalZWGeoStationaryMeasure p) := by
  rw [canonicalZWGeoStationaryMeasure]; infer_instance

/-- Canonical stationary initial state map on `canonicalZWGeoStationaryOmega`. -/
def canonicalZWGeoStationaryInit (ω : canonicalZWGeoStationaryOmega) : ℤ × ℤ :=
  (-(ω.2.1 : ℤ) - (ω.2.2 : ℤ) - 1, -(ω.2.1 : ℤ))

/-- The canonical stationary space satisfies `IsStationaryZWGeoInit` for every `p`. -/
theorem canonicalZWGeoStationary_isStationary (p : unitInterval) :
    IsStationaryZWGeoInit p (fun k (ω : canonicalZWGeoStationaryOmega) ↦ ω.1 k)
      canonicalZWGeoStationaryInit (canonicalZWGeoStationaryMeasure p) :=
  (prod_zwGeo_setup measurable_pi_apply (canonicalGeoD_iIndepFun p) (canonicalGeoD_hasLaw p)).2.2

/-- Every `T`-slot block `periodBlock T finishA m` (for `0 < T`) has the `T`-fold product
Bernoulli law `Measure.pi (fun _ : Fin T ↦ boolBernoulli p)`. -/
theorem periodBlock_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {T : ℕ} (_hT : 0 < T) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    (m : ℕ) :
    HasLaw (fun ω ↦ periodBlock T (fun k ↦ finishA k ω) m)
      (Measure.pi fun _ : Fin T ↦ boolBernoulli p) P := by
  have hinj : Function.Injective (fun s : Fin T ↦ m * T + s.1) := by
    intro s₁ s₂ h; ext
    have hmod := congrArg (· % T) h
    simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt s₁.2, Nat.mod_eq_of_lt s₂.2] at hmod
    exact hmod
  have hind_sub := hindep.precomp hinj
  have hae_sub : ∀ s : Fin T, AEMeasurable (fun ω ↦ finishA (m * T + s.1) ω) P :=
    fun s ↦ (hlaw (m * T + s.1)).aemeasurable
  refine ⟨AEMeasurable.of_eval hae_sub, ?_⟩
  change Measure.map (fun ω s ↦ finishA (m * T + s.1) ω) P =
    Measure.pi fun _ : Fin T ↦ boolBernoulli p
  rw [hind_sub.map_fun_eq_pi_map hae_sub]
  congr 1; funext s; exact (hlaw (m * T + s.1)).map_eq

/-- Distinct period blocks `m₁ ≠ m₂` (for `0 < T`) are independent under `P`. -/
theorem periodBlock_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {T : ℕ} (hT : 0 < T) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    {m₁ m₂ : ℕ} (hm : m₁ ≠ m₂) :
    IndepFun (fun ω ↦ periodBlock T (fun k ↦ finishA k ω) m₁)
      (fun ω ↦ periodBlock T (fun k ↦ finishA k ω) m₂) P := by
  let g : ℕ → Ω → Bool := fun k ↦ (hlaw k).aemeasurable.mk (finishA k)
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦ (hlaw k).aemeasurable.measurable_mk
  have hae : ∀ k, finishA k =ᵐ[P] g k := fun k ↦ (hlaw k).aemeasurable.ae_eq_mk
  let S₁ : Set ℕ := {k | ∃ s : Fin T, k = m₁ * T + s.1}
  let S₂ : Set ℕ := {k | ∃ s : Fin T, k = m₂ * T + s.1}
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]; rintro k ⟨s₁, rfl⟩ ⟨s₂, hk2⟩
    have hdiv := congrArg (· / T) hk2
    rw [mul_comm m₁ T, Nat.mul_add_div hT, Nat.div_eq_of_lt s₁.2, add_zero,
      mul_comm m₂ T, Nat.mul_add_div hT, Nat.div_eq_of_lt s₂.2, add_zero] at hdiv
    exact hm hdiv
  have hset := (hindep.congr hae).indepFun_set S₁ S₂ hdisj hg_meas
  let proj₁ : (∀ _ : S₁, Bool) → (Fin T → Bool) := fun z s ↦ z ⟨m₁ * T + s.1, s, rfl⟩
  let proj₂ : (∀ _ : S₂, Bool) → (Fin T → Bool) := fun z s ↦ z ⟨m₂ * T + s.1, s, rfl⟩
  have hcomp : IndepFun (proj₁ ∘ fun ω (i : S₁) ↦ g i ω)
      (proj₂ ∘ fun ω (i : S₂) ↦ g i ω) P :=
    hset.comp (Measurable.of_eval fun s ↦ measurable_pi_apply (⟨m₁ * T + s.1, s, rfl⟩ : S₁))
      (Measurable.of_eval fun s ↦ measurable_pi_apply (⟨m₂ * T + s.1, s, rfl⟩ : S₂))
  exact hcomp.congr
    (by filter_upwards [ae_all_iff.2 hae] with ω hω; ext s; exact (hω _).symm)
    (by filter_upwards [ae_all_iff.2 hae] with ω hω; ext s; exact (hω _).symm)

/-- For every `m ≥ 1` and `0 < T`, the pair of consecutive period blocks `(block (m - 1), block m)`
has the product law `(Measure.pi (fun _ ↦ boolBernoulli p)).prod
(Measure.pi (fun _ ↦ boolBernoulli p))`. -/
theorem periodBlock_pair_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {T : ℕ} (hT : 0 < T) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    {m : ℕ} (hm : 1 ≤ m) :
    HasLaw (fun ω ↦ (periodBlock T (fun k ↦ finishA k ω) (m - 1),
        periodBlock T (fun k ↦ finishA k ω) m))
      ((Measure.pi fun _ : Fin T ↦ boolBernoulli p).prod
        (Measure.pi fun _ : Fin T ↦ boolBernoulli p)) P := by
  have := hindep.isProbabilityMeasure
  have h1 := periodBlock_hasLaw hT hindep hlaw (m - 1)
  have h2 := periodBlock_hasLaw hT hindep hlaw m
  have hind := periodBlock_indepFun hT hindep hlaw (by omega : m - 1 ≠ m)
  refine ⟨h1.aemeasurable.prodMk h2.aemeasurable, ?_⟩
  rw [hind.map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable, h1.map_eq, h2.map_eq]

/-- Stationarity across periods `m ≥ 1`: for `0 < T` and nonpositive initial state `st₀`, the
one-period `Geo-D` trajectory `(Δ, isValid)` in period `m` has the pushforward law of
`blockTrajectory T` under the two-block product Bernoulli measure. -/
theorem geoD_period_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {T : ℕ} (hT : 0 < T) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) {m : ℕ} (hm : 1 ≤ m) :
    HasLaw (fun ω (s : Fin T) ↦
        (geoDAoI T (fun k ↦ finishA k ω) st₀ (m * T + s.1),
          geoDIsValid T (fun k ↦ finishA k ω) st₀ (m * T + s.1)))
      (((Measure.pi fun _ : Fin T ↦ boolBernoulli p).prod
        (Measure.pi fun _ : Fin T ↦ boolBernoulli p)).map
        (fun x : (Fin T → Bool) × (Fin T → Bool) ↦ blockTrajectory T x.1 x.2)) P := by
  have hpair := periodBlock_pair_hasLaw hT hindep hlaw hm
  have heq : (fun ω (s : Fin T) ↦
      (geoDAoI T (fun k ↦ finishA k ω) st₀ (m * T + s.1),
        geoDIsValid T (fun k ↦ finishA k ω) st₀ (m * T + s.1))) =
      (fun x : (Fin T → Bool) × (Fin T → Bool) ↦ blockTrajectory T x.1 x.2) ∘
        (fun ω ↦ (periodBlock T (fun k ↦ finishA k ω) (m - 1),
          periodBlock T (fun k ↦ finishA k ω) m)) := by
    funext ω s; exact geoD_period_coupling hT (fun k ↦ finishA k ω) h1 h2 hm s
  rw [heq]
  exact (hasLaw_map (Measurable.of_discrete (f := fun x : (Fin T → Bool) × (Fin T → Bool) ↦
    blockTrajectory T x.1 x.2)).aemeasurable).comp hpair

/-- Any two periods `m₁ ≥ 1` and `m₂ ≥ 1` have identically distributed `Geo-D` trajectories. -/
theorem geoD_period_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {T : ℕ} (hT : 0 < T) {finishA : ℕ → Ω → Bool}
    (hindep : iIndepFun finishA P) (hlaw : ∀ k, HasLaw (finishA k) (boolBernoulli p) P)
    {st₀ : ℤ × ℤ} (h1 : st₀.1 ≤ 0) (h2 : st₀.2 ≤ 0) {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    IdentDistrib
      (fun ω (s : Fin T) ↦
        (geoDAoI T (fun k ↦ finishA k ω) st₀ (m₁ * T + s.1),
          geoDIsValid T (fun k ↦ finishA k ω) st₀ (m₁ * T + s.1)))
      (fun ω (s : Fin T) ↦
        (geoDAoI T (fun k ↦ finishA k ω) st₀ (m₂ * T + s.1),
          geoDIsValid T (fun k ↦ finishA k ω) st₀ (m₂ * T + s.1))) P P :=
  (geoD_period_hasLaw hT hindep hlaw h1 h2 hm₁).identDistrib
    (geoD_period_hasLaw hT hindep hlaw h1 h2 hm₂)

end Papers.arxiv_2412_08277
