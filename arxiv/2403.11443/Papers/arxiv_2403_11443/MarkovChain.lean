module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipayan Banerjee, Alan Erera, Alejandro
   Toriello, "On Linear Threshold Policies for Continuous-Time Dynamic Yield Management",
   arXiv:2403.11443, https://arxiv.org/abs/2403.11443. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11443.SamplePath
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Distributions.Poisson.SmallRate
import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime

/-!
# Discrete-Time Markov Chain Representation of Relative Inventory Positions

This module formalizes the discrete-time Markov chain `(X^T_{T - m})_{m ≥ 0}` on `ℤ` tracking the
extended inventory position relative to the `1`-line at integer time points for Banerjee, Erera,
and Toriello (`arXiv:2403.11443`, Section 2.2.1):

- **Relative inventory dynamics and transition kernel**: `relStep`, `unitRelStep`, `extRelChain`,
  and `relChainKernel`, together with `instIsMarkovKernelRelChainKernel`.
- **Trajectory agreement**: `extRelChain_eq_samplePath_sub`, `extRelChain_eq_finalExtInv`, and
  their integer-initial-state extensions `extRelChain_eq_finalExtInv_int` (both pathwise on simple
  disjoint configurations with no integer atoms and almost surely on `canonicalTwoClassMeasure`).
- **Markov chain path law and expectation identities**: `hasLaw_extRelChain`,
  `hasLaw_finalExtInv_pow`, `expectedFinalAbsPos_eq_tsum_pow`, and
  `ofReal_expectedFinalAbsPos_eq_lintegral_pow`.

## Main declarations

- `Papers.«arxiv-2403.11443».relStep`, `Papers.«arxiv-2403.11443».unitRelStep`,
  `Papers.«arxiv-2403.11443».extRelChain`, `Papers.«arxiv-2403.11443».relChainKernel`.
- `Papers.«arxiv-2403.11443».extRelChain_eq_samplePath_sub`,
  `Papers.«arxiv-2403.11443».extRelChain_eq_finalExtInv`,
  `Papers.«arxiv-2403.11443».extRelChain_eq_finalExtInv_int`,
  `Papers.«arxiv-2403.11443».ae_extRelChain_eq_samplePath_sub`,
  `Papers.«arxiv-2403.11443».ae_extRelChain_eq_finalExtInv`.
- `Papers.«arxiv-2403.11443».hasLaw_extRelChain`,
  `Papers.«arxiv-2403.11443».expectedFinalAbsPos_eq_tsum_pow`,
  `Papers.«arxiv-2403.11443».expectedFinalAbsPos_int_eq_tsum_pow`,
  `Papers.«arxiv-2403.11443».ofReal_expectedFinalAbsPos_eq_lintegral_pow`.

## Source correspondence

- `_main.tex`:
  - Section 2.2.1 (`\label{sec:MC_model}`): `relStep`, `unitRelStep`, `extRelChain`,
    `relChainKernel`, `hasLaw_extRelChain`, `expectedFinalAbsPos_eq_tsum_pow`.

## Formalization notes

None in this module.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2403_11443

/-! ### 1. Relative Inventory Dynamics and Markov Transition Kernel -/

/-- Single arrival update of the inventory position relative to the `1`-line: decreases by `1`
when the arrival is offline (`isOffline = true`) or the current relative position is nonnegative,
and stays unchanged otherwise. -/
def relStep (d : ℤ) (isOffline : Bool) : ℤ :=
  if isOffline ∨ 0 ≤ d then d - 1 else d

/-- Definitional unfolding of `relStep`. -/
theorem relStep_def (d : ℤ) (isOffline : Bool) :
    relStep d isOffline = if isOffline ∨ 0 ≤ d then d - 1 else d := rfl

@[simp]
theorem relStep_true (d : ℤ) : relStep d true = d - 1 := by simp [relStep]

@[simp]
theorem relStep_false_of_nonneg {d : ℤ} (hd : 0 ≤ d) : relStep d false = d - 1 := by
  simp [relStep, hd]

@[simp]
theorem relStep_false_of_neg {d : ℤ} (hd : d < 0) : relStep d false = d := by
  simp [relStep, hd.not_ge]

/-- One unit-time update of the relative inventory position over a chronological list of arrival
events `(u, isOffline)` in `(0, 1]`, adding `+1` at the end as remaining horizon drops by `1`. -/
def unitRelStep (i : ℤ) (events : List (ℝ≥0 × Bool)) : ℤ :=
  (events.foldl (fun d ev ↦ relStep d ev.2) i) + 1

/-- Definitional unfolding of `unitRelStep`. -/
theorem unitRelStep_def (i : ℤ) (events : List (ℝ≥0 × Bool)) :
    unitRelStep i events = (events.foldl (fun d ev ↦ relStep d ev.2) i) + 1 := rfl

/-- Extended discrete-time Markov chain `(X^T_{T - m})_{m ≥ 0}` tracking the inventory position
relative to the `1`-line at integer elapsed times `m : ℕ` starting from `z₀ : ℤ`. -/
noncomputable def extRelChain (z₀ : ℤ) (μ₁ μ₂ : Measure ℝ≥0) : ℕ → ℤ
  | 0 => z₀
  | m + 1 =>
    unitRelStep (extRelChain z₀ μ₁ μ₂ m)
      (arrivalEvents (shiftMeasure μ₁ m) (shiftMeasure μ₂ m) 1)

/-- Initial state of `extRelChain` at elapsed time `0`. -/
@[simp]
theorem extRelChain_zero (z₀ : ℤ) (μ₁ μ₂ : Measure ℝ≥0) : extRelChain z₀ μ₁ μ₂ 0 = z₀ := rfl

/-- One-step recursion of `extRelChain` at elapsed time `m + 1`. -/
@[simp]
theorem extRelChain_succ (z₀ : ℤ) (μ₁ μ₂ : Measure ℝ≥0) (m : ℕ) :
    extRelChain z₀ μ₁ μ₂ (m + 1) =
      unitRelStep (extRelChain z₀ μ₁ μ₂ m)
        (arrivalEvents (shiftMeasure μ₁ m) (shiftMeasure μ₂ m) 1) := rfl

/-- Definitional unfolding of `extRelChain`. -/
theorem extRelChain_def (z₀ : ℤ) (μ₁ μ₂ : Measure ℝ≥0) (m : ℕ) :
    extRelChain z₀ μ₁ μ₂ m =
      match m with
      | 0 => z₀
      | k + 1 =>
        unitRelStep (extRelChain z₀ μ₁ μ₂ k)
          (arrivalEvents (shiftMeasure μ₁ k) (shiftMeasure μ₂ k) 1) := by
  cases m <;> rfl

/-! #### Measurable Approximation of `arrivalEvents` Folds -/

/-- Indexed raw arrival event `(u, isOffline)` extracting the `k`-th offline occurrence for
`k < m₁` and the `(k - m₁)`-th online occurrence for `m₁ ≤ k < m₁ + m₂`. -/
noncomputable def rawEventAt (μ₁ μ₂ : Measure ℝ≥0) (m₁ m₂ k : ℕ) : ℝ≥0 × Bool :=
  if k < m₁ then ((μ₁.occurrenceTime k).toNNReal, true)
  else if k - m₁ < m₂ then ((μ₂.occurrenceTime (k - m₁)).toNNReal, false)
  else (0, true)

private theorem measurable_rawEventAt (m₁ m₂ k : ℕ) :
    Measurable (fun p : Measure ℝ≥0 × Measure ℝ≥0 ↦ rawEventAt p.1 p.2 m₁ m₂ k) := by
  dsimp [rawEventAt]; split_ifs
  · exact ((Measure.measurable_occurrenceTime k).comp measurable_fst).ennreal_toNNReal.prodMk
      measurable_const
  · exact ((Measure.measurable_occurrenceTime (k - m₁)).comp
      measurable_snd).ennreal_toNNReal.prodMk measurable_const
  · exact measurable_const

private theorem measurable_foldl_rawEventAt {α : Type*} [MeasurableSpace α]
    (step : α → ℝ≥0 × Bool → α)
    (hstep : Measurable (fun p : α × (ℝ≥0 × Bool) ↦ step p.1 p.2))
    (m₁ m₂ : ℕ) (L : List (Fin (m₁ + m₂))) :
    ∀ init : Measure ℝ≥0 × Measure ℝ≥0 → α, Measurable init →
      Measurable (fun p : Measure ℝ≥0 × Measure ℝ≥0 ↦
        L.foldl (fun acc k ↦ step acc (rawEventAt p.1 p.2 m₁ m₂ k.1)) (init p)) := by
  induction L with
  | nil => intro _ hinit; exact hinit
  | cons k _ ih =>
    intro init hinit
    exact ih (fun p ↦ step (init p) (rawEventAt p.1 p.2 m₁ m₂ k.1))
      (hstep.comp (hinit.prodMk (measurable_rawEventAt m₁ m₂ k.1)))

private theorem exists_sorted_perm {N : ℕ} (f : Fin N → ℝ≥0) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i j : Fin N, i ≤ j → f (σ i) ≤ f (σ j) := by
  let idxList : List (Fin N) := (List.finRange N).mergeSort (fun i j ↦ decide (f i ≤ f j))
  have hnd : idxList.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange N)
  have hlen : idxList.length = N := by simp [idxList]
  let σfun : Fin N → Fin N := fun k ↦ idxList[k.1]'(by omega)
  refine ⟨Equiv.ofBijective σfun ((Fintype.bijective_iff_injective_and_card σfun).mpr
    ⟨fun _ _ hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij), rfl⟩), fun i j hij ↦ ?_⟩
  have hpw : idxList.Pairwise (fun a b ↦ f a ≤ f b) := by
    simpa [idxList] using (List.pairwise_mergeSort (le := fun a b : Fin N ↦ decide (f a ≤ f b))
      (fun _ _ _ ↦ by simp only [decide_eq_true_eq]; exact le_trans)
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (f a) (f b))
      (List.finRange N))
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp hpw) i.1 j.1 (by omega) (by omega) hlt

private theorem map_val_finRange : ∀ N : ℕ, (List.finRange N).map Fin.val = List.range N
  | 0 => rfl
  | N + 1 => by
    rw [List.finRange_succ, List.map_cons, Fin.val_zero, List.map_map,
      List.range_succ_eq_map, ← map_val_finRange N, List.map_map]; rfl

private theorem foldl_perm_eq_foldl {α : Type*} {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) (step : α → ℝ≥0 × Bool → α) (init : α) (T : ℝ≥0)
    (σ : Equiv.Perm (Fin (arrivalCount μ₁ T + arrivalCount μ₂ T)))
    (hsort : ∀ i j : Fin (arrivalCount μ₁ T + arrivalCount μ₂ T), i ≤ j →
      (rawEventAt μ₁ μ₂ (arrivalCount μ₁ T) (arrivalCount μ₂ T) (σ i).1).1 ≤
      (rawEventAt μ₁ μ₂ (arrivalCount μ₁ T) (arrivalCount μ₂ T) (σ j).1).1) :
    ((List.finRange (arrivalCount μ₁ T + arrivalCount μ₂ T)).map σ).foldl
        (fun acc k ↦ step acc (rawEventAt μ₁ μ₂ (arrivalCount μ₁ T) (arrivalCount μ₂ T) k.1))
        init =
      (arrivalEvents μ₁ μ₂ T).foldl step init := by
  let m₁ := arrivalCount μ₁ T; let m₂ := arrivalCount μ₂ T
  let v : Fin (m₁ + m₂) → ℝ≥0 × Bool := fun k ↦ rawEventAt μ₁ μ₂ m₁ m₂ k.1
  have hfold : ((List.finRange (m₁ + m₂)).map σ).foldl
      (fun acc k ↦ step acc (rawEventAt μ₁ μ₂ m₁ m₂ k.1)) init =
      ((List.finRange (m₁ + m₂)).map (fun i ↦ v (σ i))).foldl step init := by
    rw [← List.foldl_map, List.map_map]; rfl
  rw [hfold]; congr 1
  have hp1 : ((List.finRange (m₁ + m₂)).map (fun i ↦ v (σ i))).Pairwise (fun a b ↦ a.1 ≤ b.1) := by
    rw [List.pairwise_map, List.pairwise_iff_getElem]; intro i j hi hj hij
    simpa [v] using hsort ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (Nat.le_of_lt hij)
  have hp2 := pairwise_lt_arrivalEvents hcfg T
  have heq_raw : (List.finRange (m₁ + m₂)).map v = offlineEvents μ₁ T ++ onlineEvents μ₂ T := by
    have hv_eq : (List.finRange (m₁ + m₂)).map v =
        ((List.finRange (m₁ + m₂)).map Fin.val).map (rawEventAt μ₁ μ₂ m₁ m₂) := by
      rw [List.map_map]; rfl
    rw [hv_eq, map_val_finRange, List.range_add, List.map_append, List.map_map]; congr 1
    · rw [offlineEvents_def]
      exact List.map_congr_left fun k hk ↦ by rw [List.mem_range] at hk; simp [rawEventAt, hk]
    · rw [onlineEvents_def]
      exact List.map_congr_left fun k hk ↦ by
        rw [List.mem_range] at hk; simp [rawEventAt, show ¬(m₁ + k < m₁) by omega, hk]
  have hperm_fin : List.Perm ((List.finRange (m₁ + m₂)).map σ) (List.finRange (m₁ + m₂)) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map σ.injective)
      (List.nodup_finRange _)).mpr fun i ↦ ⟨fun _ ↦ List.mem_finRange i,
        fun _ ↦ List.mem_map.mpr ⟨σ.symm i, List.mem_finRange _, σ.apply_symm_apply i⟩⟩
  have hperm : List.Perm ((List.finRange (m₁ + m₂)).map (fun i ↦ v (σ i)))
      (arrivalEvents μ₁ μ₂ T) := by
    have hperm_σ : List.Perm ((List.finRange (m₁ + m₂)).map (fun i ↦ v (σ i)))
        ((List.finRange (m₁ + m₂)).map v) := by
      simpa [List.map_map, Function.comp_def] using hperm_fin.map v
    rw [arrivalEvents_def]; exact hperm_σ.trans (heq_raw ▸ (List.mergeSort_perm _ _).symm)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ False.elim (lt_asymm h1 h2))
    ((hp1.and ((hperm.pairwise_iff (fun {_ _} h ↦ h.symm)).mpr (hp2.imp fun h ↦ h.ne))).imp
      fun hab ↦ lt_of_le_of_ne hab.1 hab.2) hp2

/-- Measurable finite-permutation search evaluating `step` chronologically across `m₁ + m₂`
raw arrival events. -/
noncomputable def eventFoldPermList {α : Type*} (step : α → ℝ≥0 × Bool → α) (init : α)
    (m₁ m₂ : ℕ) :
    List (Equiv.Perm (Fin (m₁ + m₂))) → Measure ℝ≥0 × Measure ℝ≥0 → α
  | [], _ => init
  | σ :: rest, p =>
    if ∀ i j : Fin (m₁ + m₂), i ≤ j →
        (rawEventAt p.1 p.2 m₁ m₂ (σ i).1).1 ≤ (rawEventAt p.1 p.2 m₁ m₂ (σ j).1).1 then
      ((List.finRange (m₁ + m₂)).map σ).foldl
        (fun acc k ↦ step acc (rawEventAt p.1 p.2 m₁ m₂ k.1)) init
    else eventFoldPermList step init m₁ m₂ rest p

private theorem measurable_eventFoldPermList {α : Type*} [MeasurableSpace α]
    (step : α → ℝ≥0 × Bool → α)
    (hstep : Measurable (fun p : α × (ℝ≥0 × Bool) ↦ step p.1 p.2))
    (init : α) (m₁ m₂ : ℕ) (L : List (Equiv.Perm (Fin (m₁ + m₂)))) :
    Measurable (eventFoldPermList step init m₁ m₂ L) := by
  induction L with
  | nil => simp [eventFoldPermList]
  | cons σ _ ih =>
    simp only [eventFoldPermList]
    have hcond : MeasurableSet {p : Measure ℝ≥0 × Measure ℝ≥0 | ∀ i j : Fin (m₁ + m₂), i ≤ j →
        (rawEventAt p.1 p.2 m₁ m₂ (σ i).1).1 ≤ (rawEventAt p.1 p.2 m₁ m₂ (σ j).1).1} := by
      have hset : {p : Measure ℝ≥0 × Measure ℝ≥0 | ∀ i j : Fin (m₁ + m₂), i ≤ j →
          (rawEventAt p.1 p.2 m₁ m₂ (σ i).1).1 ≤ (rawEventAt p.1 p.2 m₁ m₂ (σ j).1).1} =
          ⋂ (i : Fin (m₁ + m₂)) (j : Fin (m₁ + m₂)), if i ≤ j then
            {p : Measure ℝ≥0 × Measure ℝ≥0 | (rawEventAt p.1 p.2 m₁ m₂ (σ i).1).1 ≤
              (rawEventAt p.1 p.2 m₁ m₂ (σ j).1).1} else Set.univ := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        refine forall₂_congr fun i j ↦ ?_; split_ifs with hij <;> simp [hij]
      rw [hset]; refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
      split_ifs
      · exact measurableSet_le (measurable_rawEventAt m₁ m₂ _).fst
          (measurable_rawEventAt m₁ m₂ _).fst
      · exact MeasurableSet.univ
    exact Measurable.ite hcond
      (measurable_foldl_rawEventAt step hstep m₁ m₂ _ (fun _ ↦ init) measurable_const) ih

private theorem eventFoldPermList_eq_foldl {α : Type*} {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) (step : α → ℝ≥0 × Bool → α) (init : α) (T : ℝ≥0)
    (L : List (Equiv.Perm (Fin (arrivalCount μ₁ T + arrivalCount μ₂ T))))
    (hex : ∃ σ ∈ L, ∀ i j : Fin (arrivalCount μ₁ T + arrivalCount μ₂ T), i ≤ j →
      (rawEventAt μ₁ μ₂ (arrivalCount μ₁ T) (arrivalCount μ₂ T) (σ i).1).1 ≤
      (rawEventAt μ₁ μ₂ (arrivalCount μ₁ T) (arrivalCount μ₂ T) (σ j).1).1) :
    eventFoldPermList step init (arrivalCount μ₁ T) (arrivalCount μ₂ T) L (μ₁, μ₂) =
      (arrivalEvents μ₁ μ₂ T).foldl step init := by
  induction L with
  | nil => simp at hex
  | cons σ _ ih =>
    simp only [eventFoldPermList]; split_ifs with hσ
    · exact foldl_perm_eq_foldl hcfg step init T σ hσ
    · refine ih ?_; rcases hex with ⟨τ, hmemτ, hsortτ⟩
      rcases List.mem_cons.mp hmemτ with rfl | hmemτ
      · exact absurd hsortτ hσ
      · exact ⟨τ, hmemτ, hsortτ⟩

private theorem measurable_arrivalCount (T : ℝ≥0) :
    Measurable (fun μ : Measure ℝ≥0 ↦ arrivalCount μ T) := by
  have h : (fun μ : Measure ℝ≥0 ↦ arrivalCount μ T) =
      fun μ ↦ ⌊(μ (Set.Ioc 0 T)).toNNReal⌋₊ := by ext μ; rw [arrivalCount_def]
  rw [h]; exact (Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal.nat_floor

/-- Measurable permutation-search approximation to `unitRelStep i (arrivalEvents p.1 p.2 1)`
agreeing with `unitRelStep` on all simple disjoint configurations. -/
noncomputable def unitRelApprox (i : ℤ) (p : Measure ℝ≥0 × Measure ℝ≥0) : ℤ :=
  let m₁ := arrivalCount p.1 1; let m₂ := arrivalCount p.2 1
  eventFoldPermList (fun d (ev : ℝ≥0 × Bool) ↦ relStep d ev.2) i m₁ m₂
    (Finset.univ : Finset (Equiv.Perm (Fin (m₁ + m₂)))).toList p + 1

/-- Definitional unfolding of `unitRelApprox`. -/
theorem unitRelApprox_def (i : ℤ) (p : Measure ℝ≥0 × Measure ℝ≥0) :
    unitRelApprox i p =
      let m₁ := arrivalCount p.1 1; let m₂ := arrivalCount p.2 1
      eventFoldPermList (fun d (ev : ℝ≥0 × Bool) ↦ relStep d ev.2) i m₁ m₂
        (Finset.univ : Finset (Equiv.Perm (Fin (m₁ + m₂)))).toList p + 1 := rfl

/-- Measurability of `unitRelApprox i`. -/
theorem measurable_unitRelApprox (i : ℤ) : Measurable (unitRelApprox i) := by
  have hstep : Measurable (fun q : ℤ × (ℝ≥0 × Bool) ↦ relStep q.1 q.2.2) :=
    (Measurable.of_discrete (f := fun p : ℤ × Bool ↦ relStep p.1 p.2)).comp
      (measurable_fst.prodMk measurable_snd.snd)
  refine Measurable.add ?_ measurable_const; intro s hs
  have hpre : (fun p : Measure ℝ≥0 × Measure ℝ≥0 ↦
      eventFoldPermList (fun d (ev : ℝ≥0 × Bool) ↦ relStep d ev.2) i
        (arrivalCount p.1 1) (arrivalCount p.2 1)
        (Finset.univ : Finset (Equiv.Perm (Fin (arrivalCount p.1 1 + arrivalCount p.2 1)))).toList
        p) ⁻¹' s =
      ⋃ (m₁ : ℕ) (m₂ : ℕ),
        {p : Measure ℝ≥0 × Measure ℝ≥0 | arrivalCount p.1 1 = m₁} ∩
          {p : Measure ℝ≥0 × Measure ℝ≥0 | arrivalCount p.2 1 = m₂} ∩
          {p : Measure ℝ≥0 × Measure ℝ≥0 | eventFoldPermList
            (fun d (ev : ℝ≥0 × Bool) ↦ relStep d ev.2) i m₁ m₂
            (Finset.univ : Finset (Equiv.Perm (Fin (m₁ + m₂)))).toList p ∈ s} := by
    ext p; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨_, _, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨rfl, rfl⟩, h⟩ ↦ h⟩
  rw [hpre]; refine MeasurableSet.iUnion fun m₁ ↦ MeasurableSet.iUnion fun m₂ ↦ ?_
  exact ((measurableSet_eq.preimage ((measurable_arrivalCount 1).comp measurable_fst)).inter
    (measurableSet_eq.preimage ((measurable_arrivalCount 1).comp measurable_snd))).inter
    ((measurable_eventFoldPermList _ hstep i m₁ m₂ _) hs)

/-- Pointwise agreement between `unitRelApprox i` and `unitRelStep i` on simple disjoint
configurations. -/
theorem unitRelApprox_eq_of_isSimpleDisjointConfig (i : ℤ)
    {p : Measure ℝ≥0 × Measure ℝ≥0} (hcfg : IsSimpleDisjointConfig p.1 p.2) :
    unitRelApprox i p = unitRelStep i (arrivalEvents p.1 p.2 1) := by
  set m₁ := arrivalCount p.1 1; set m₂ := arrivalCount p.2 1
  obtain ⟨σ₀, hσ₀⟩ := exists_sorted_perm
    (fun k : Fin (m₁ + m₂) ↦ (rawEventAt p.1 p.2 m₁ m₂ k.1).1)
  have heq := eventFoldPermList_eq_foldl hcfg (fun d (ev : ℝ≥0 × Bool) ↦ relStep d ev.2) i 1
    (Finset.univ : Finset (Equiv.Perm (Fin (m₁ + m₂)))).toList
    ⟨σ₀, Finset.mem_toList.mpr (Finset.mem_univ _), hσ₀⟩
  rw [unitRelApprox_def, unitRelStep_def]; exact congrArg (· + 1) heq

private theorem aemeasurable_unitRelStep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M₁ M₂ : Ω → Measure ℝ≥0} {lam₁ lam₂ : ℝ≥0}
    (hM₁ : IsPoissonRandomMeasure P M₁ ((lam₁ : ℝ≥0∞) • nnvolume))
    (hM₂ : IsPoissonRandomMeasure P M₂ ((lam₂ : ℝ≥0∞) • nnvolume))
    (hind : IndepFun M₁ M₂ P) (i : ℤ) :
    AEMeasurable (fun ω ↦ unitRelStep i (arrivalEvents (M₁ ω) (M₂ ω) 1)) P := by
  refine ⟨fun ω ↦ unitRelApprox i (M₁ ω, M₂ ω),
    (measurable_unitRelApprox i).comp (hM₁.measurable.prodMk hM₂.measurable), ?_⟩
  filter_upwards [ae_isSimpleDisjointConfig hM₁ hM₂ hind] with ω hcfg
  exact (unitRelApprox_eq_of_isSimpleDisjointConfig i (p := (M₁ ω, M₂ ω)) hcfg).symm

/-- One-step transition kernel on `ℤ` of the relative inventory chain under arrival rates
`(lam₁, lam₂)`. -/
noncomputable def relChainKernel (lam₁ lam₂ : ℝ≥0) : Kernel ℤ ℤ :=
  Kernel.ofFunOfCountable fun i : ℤ ↦
    (canonicalTwoClassMeasure lam₁ lam₂).map
      (fun ω ↦ unitRelStep i (arrivalEvents ω.1 ω.2 1))

/-- Evaluation of `relChainKernel lam₁ lam₂` at state `i : ℤ`. -/
@[simp]
theorem relChainKernel_apply (lam₁ lam₂ : ℝ≥0) (i : ℤ) :
    relChainKernel lam₁ lam₂ i =
      (canonicalTwoClassMeasure lam₁ lam₂).map
        (fun ω ↦ unitRelStep i (arrivalEvents ω.1 ω.2 1)) := rfl

/-- `relChainKernel lam₁ lam₂` is a Markov kernel for all arrival rates `(lam₁, lam₂)`. -/
instance instIsMarkovKernelRelChainKernel (lam₁ lam₂ : ℝ≥0) :
    IsMarkovKernel (relChainKernel lam₁ lam₂) := by
  refine ⟨fun i ↦ ?_⟩; rw [relChainKernel_apply]
  exact (Measure.isProbabilityMeasure_map_iff (aemeasurable_unitRelStep
    (isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂)
    (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂)
    (indepFun_canonicalTwoClass lam₁ lam₂) i)).mpr inferInstance

/-! ### 2. Sample-Path Trajectory Agreement -/

private theorem ltEvalList_fst_eq_toNat (β : ℝ) (T : ℝ≥0) (z₀ : ℤ)
    (events : List (ℝ≥0 × Bool)) :
    (ltEvalList β T z₀ events).1 = (ltEvalList β T z₀ events).2.1.toNat := by
  induction events using List.reverseRecOn with
  | nil => simp [ltEvalList_def]
  | append_singleton xs ev ih =>
    rw [ltEvalList_def, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ltEvalList_def] at ih
    generalize xs.foldl (ltStep β T) (z₀.toNat, z₀, 0, 0) = st at ih ⊢
    rcases st with ⟨p, z, a₁, a₂⟩
    rcases ev with ⟨u, b⟩
    dsimp only at ih
    rw [ltStep_def]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      (split_ifs <;> dsimp only <;> omega)

private theorem foldl_ltStep_eq_foldl_relStep (T m : ℕ) (hm1 : m + 1 ≤ T)
    (events : List (ℝ≥0 × Bool)) (hev : ∀ ev ∈ events, 0 < ev.1 ∧ ev.1 < 1)
    (st : ℕ × ℤ × ℕ × ℕ) (d : ℤ) (hp : st.1 = st.2.1.toNat)
    (hz : st.2.1 = d + ((T - m : ℕ) : ℤ)) :
    let st' := events.foldl (fun s ev ↦ ltStep 1 T s (ev.1 + m, ev.2)) st
    let d' := events.foldl (fun x ev ↦ relStep x ev.2) d
    st'.1 = st'.2.1.toNat ∧ st'.2.1 = d' + ((T - m : ℕ) : ℤ) := by
  induction events generalizing st d with
  | nil => exact ⟨hp, hz⟩
  | cons ev _ ih =>
    rcases ev with ⟨v, b⟩; rcases hev (v, b) List.mem_cons_self with ⟨hv0, hv1⟩
    rw [List.foldl_cons, List.foldl_cons]
    refine ih (fun x hx ↦ hev x (List.mem_cons_of_mem (v, b) hx))
      (ltStep 1 T st (v + m, b)) (relStep d b) ?_ ?_
    · rcases st with ⟨p, z, a₁, a₂⟩; dsimp only at hp hz ⊢; rw [ltStep_def]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        (split_ifs <;> dsimp only <;> omega)
    · rcases st with ⟨p, z, a₁, a₂⟩; dsimp only at hp hz ⊢; rw [ltStep_def]
      have hsubR : ((T - m : ℕ) : ℝ) = ((T : ℝ≥0) : ℝ) - (m : ℝ) := by
        rw [Nat.cast_sub (by omega)]; rfl
      have hthresh : 1 * (((T : ℝ≥0) : ℝ) - ((v + m : ℝ≥0) : ℝ)) ≤ (z : ℝ) ↔ 0 ≤ d := by
        have h1 : 1 * (((T : ℝ≥0) : ℝ) - ((v + m : ℝ≥0) : ℝ)) =
            ((T - m : ℕ) : ℝ) - (v : ℝ) := by push_cast [hsubR]; ring
        have h2 : (z : ℝ) = (d : ℝ) + ((T - m : ℕ) : ℝ) := by exact_mod_cast hz
        rw [h1, h2]; refine ⟨fun hle ↦ ?_, fun hd0 ↦ ?_⟩
        · have hv1R : (v : ℝ) < 1 := hv1
          have hdZ : (-1 : ℤ) < d := by exact_mod_cast (by linarith : (-1 : ℝ) < (d : ℝ))
          omega
        · have hdR : (0 : ℝ) ≤ d := by exact_mod_cast hd0
          have hv0R : (0 : ℝ) < (v : ℝ) := hv0
          linarith
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hd0 : 0 ≤ d
        · have hc : 0 < p ∧ 1 * (((T : ℝ≥0) : ℝ) - ((v + m : ℝ≥0) : ℝ)) ≤ (z : ℝ) :=
            ⟨by omega, hthresh.mpr hd0⟩
          rw [ite_eq_left hc, relStep_false_of_nonneg hd0]; dsimp only; omega
        · have hnc : ¬(0 < p ∧ 1 * (((T : ℝ≥0) : ℝ) - ((v + m : ℝ≥0) : ℝ)) ≤ (z : ℝ)) :=
            fun h ↦ hd0 (hthresh.mp h.2)
          rw [ite_eq_right hnc, relStep_false_of_neg (by omega : d < 0)]; exact hz
      · simp only [↓reduceIte, relStep_true]; split_ifs <;> dsimp only <;> omega

private theorem extRelChain_eq_ltEvalList_sub {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂)
    (hnoatom : ∀ k : ℕ, μ₁ {(k : ℝ≥0)} = 0 ∧ μ₂ {(k : ℝ≥0)} = 0)
    (z₀ : ℤ) (T m : ℕ) (hm : m ≤ T) :
    extRelChain (z₀ - (T : ℤ)) μ₁ μ₂ m =
      (ltEvalList 1 T z₀ (arrivalEvents μ₁ μ₂ m)).2.1 - ((T - m : ℕ) : ℤ) := by
  induction m with
  | zero =>
    rw [extRelChain_zero, Nat.cast_zero, tsub_zero]
    have hev0 : arrivalEvents μ₁ μ₂ 0 = [] := by
      by_contra hne; obtain ⟨ev, _, heq⟩ := List.exists_cons_of_ne_nil hne
      exact absurd ((mem_arrivalEvents_iff hcfg 0 ev).mp (heq ▸ List.mem_cons_self)).1 (by simp)
    rw [hev0, ltEvalList_def, List.foldl_nil]
  | succ m ih =>
    have hm_le : m ≤ T := by omega
    have ihm := ih hm_le
    rw [extRelChain_succ, ihm]
    have hsplit := arrivalEvents_split hcfg (show (m : ℝ≥0) ≤ ((m + 1 : ℕ) : ℝ≥0) by simp)
    have h1 : (((m + 1 : ℕ) : ℝ≥0) - (m : ℝ≥0)) = 1 := by
      rw [Nat.cast_add, Nat.cast_one, add_tsub_cancel_left]
    rw [h1] at hsplit
    have hlt_eq : ltEvalList 1 T z₀ (arrivalEvents μ₁ μ₂ ((m + 1 : ℕ) : ℝ≥0)) =
        (arrivalEvents (shiftMeasure μ₁ m) (shiftMeasure μ₂ m) 1).foldl
          (fun s ev ↦ ltStep 1 T s (ev.1 + m, ev.2))
          (ltEvalList 1 T z₀ (arrivalEvents μ₁ μ₂ (m : ℝ≥0))) := by
      rw [ltEvalList_def, hsplit, List.foldl_append, List.foldl_map, ltEvalList_def]
    have hev_open : ∀ ev ∈ arrivalEvents (shiftMeasure μ₁ m) (shiftMeasure μ₂ m) 1,
        0 < ev.1 ∧ ev.1 < 1 := by
      rintro ⟨u, b⟩ hev
      obtain ⟨⟨h0, h1'⟩, hb⟩ :=
        (mem_arrivalEvents_iff (isSimpleDisjointConfig_shiftMeasure hcfg m) 1 (u, b)).mp hev
      refine ⟨h0, lt_of_le_of_ne h1' ?_⟩; rintro rfl
      have hadd : (1 : ℝ≥0) + (m : ℝ≥0) = ((m + 1 : ℕ) : ℝ≥0) := by
        rw [Nat.cast_add, Nat.cast_one, add_comm]
      cases b
      · simp only [Bool.cond_false, shiftMeasure_singleton, one_ne_zero, ↓reduceIte, hadd,
          (hnoatom (m + 1)).2] at hb; exact zero_ne_one hb
      · simp only [Bool.cond_true, shiftMeasure_singleton, one_ne_zero, ↓reduceIte, hadd,
          (hnoatom (m + 1)).1] at hb; exact zero_ne_one hb
    have hfold := (foldl_ltStep_eq_foldl_relStep T m hm
      (arrivalEvents (shiftMeasure μ₁ m) (shiftMeasure μ₂ m) 1) hev_open
      (ltEvalList 1 T z₀ (arrivalEvents μ₁ μ₂ (m : ℝ≥0)))
      ((ltEvalList 1 T z₀ (arrivalEvents μ₁ μ₂ (m : ℝ≥0))).2.1 - ((T - m : ℕ) : ℤ))
      (ltEvalList_fst_eq_toNat 1 T z₀ (arrivalEvents μ₁ μ₂ (m : ℝ≥0))) (by ring)).2
    rw [hlt_eq, hfold, unitRelStep_def]
    have hT_sub : ((T - m : ℕ) : ℤ) - ((T - (m + 1) : ℕ) : ℤ) = 1 := by omega
    omega

/-- Pathwise agreement between `extRelChain ((n : ℤ) - (T : ℤ)) μ₁ μ₂ m` and
`samplePath 1 n μ₁ μ₂ T (T - m) - ((T - m : ℕ) : ℤ)` for all `m ≤ T` whenever `μ₁, μ₂` form a
simple disjoint configuration with no atoms at `ℕ`. -/
theorem extRelChain_eq_samplePath_sub {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂)
    (hnoatom : ∀ k : ℕ, μ₁ {(k : ℝ≥0)} = 0 ∧ μ₂ {(k : ℝ≥0)} = 0)
    (n T m : ℕ) (hm : m ≤ T) :
    extRelChain ((n : ℤ) - (T : ℤ)) μ₁ μ₂ m =
      samplePath 1 n μ₁ μ₂ T (T - m) - ((T - m : ℕ) : ℤ) := by
  have heq_sub : (T : ℝ≥0) - ((T : ℝ≥0) - (m : ℝ≥0)) = (m : ℝ≥0) :=
    tsub_tsub_cancel_of_le (Nat.cast_le.mpr hm)
  rw [samplePath_def, heq_sub]
  exact extRelChain_eq_ltEvalList_sub hcfg hnoatom n T m hm

/-- Pathwise terminal agreement for arbitrary integer initial position `z₀ : ℤ`:
`extRelChain (z₀ - (T : ℤ)) μ₁ μ₂ T = finalExtInv 1 μ₁ μ₂ T z₀`. -/
theorem extRelChain_eq_finalExtInv_int {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂)
    (hnoatom : ∀ k : ℕ, μ₁ {(k : ℝ≥0)} = 0 ∧ μ₂ {(k : ℝ≥0)} = 0)
    (z₀ : ℤ) (T : ℕ) :
    extRelChain (z₀ - (T : ℤ)) μ₁ μ₂ T = finalExtInv 1 μ₁ μ₂ T z₀ := by
  have h := extRelChain_eq_ltEvalList_sub hcfg hnoatom z₀ T T le_rfl
  rwa [Nat.sub_self, Int.ofNat_zero, sub_zero, ← finalExtInv_def] at h

/-- Pathwise terminal agreement: at `m = T`, `extRelChain ((n : ℤ) - (T : ℤ)) μ₁ μ₂ T` equals
`finalExtInv 1 μ₁ μ₂ T n`. -/
theorem extRelChain_eq_finalExtInv {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂)
    (hnoatom : ∀ k : ℕ, μ₁ {(k : ℝ≥0)} = 0 ∧ μ₂ {(k : ℝ≥0)} = 0)
    (n T : ℕ) :
    extRelChain ((n : ℤ) - (T : ℤ)) μ₁ μ₂ T = finalExtInv 1 μ₁ μ₂ T n :=
  extRelChain_eq_finalExtInv_int hcfg hnoatom n T

private theorem ae_no_nat_atoms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} {r : ℝ≥0}
    (hM : IsPoissonRandomMeasure P M ((r : ℝ≥0∞) • nnvolume)) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, M ω {(k : ℝ≥0)} = 0 := by
  rw [ae_all_iff]; intro k
  have hlaw := hM.hasLaw (measurableSet_singleton (k : ℝ≥0)) (by simp)
  have hzero : (((r : ℝ≥0∞) • nnvolume) {(k : ℝ≥0)}).toNNReal = 0 := by simp
  rw [hzero, poissonMeasure_zero, Measure.map_dirac] at hlaw
  simp only [Nat.cast_zero] at hlaw; exact HasLaw.ae_eq_of_dirac hlaw

/-- Almost-sure trajectory agreement between `extRelChain ((n : ℤ) - (T : ℤ)) ω.1 ω.2 m` and
`samplePath 1 n ω.1 ω.2 T (T - m) - ((T - m : ℕ) : ℤ)` for all `m ≤ T` under
`canonicalTwoClassMeasure lam₁ lam₂`. -/
theorem ae_extRelChain_eq_samplePath_sub (lam₁ lam₂ : ℝ≥0) (n T : ℕ) :
    ∀ᵐ ω ∂canonicalTwoClassMeasure lam₁ lam₂, ∀ m ≤ T,
      extRelChain ((n : ℤ) - (T : ℤ)) ω.1 ω.2 m =
        samplePath 1 n ω.1 ω.2 T (T - m) - ((T - m : ℕ) : ℤ) := by
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  have hind := indepFun_canonicalTwoClass lam₁ lam₂
  filter_upwards [ae_isSimpleDisjointConfig hM₁ hM₂ hind, ae_no_nat_atoms hM₁,
    ae_no_nat_atoms hM₂] with ω hcfg h1 h2 m hm
  exact extRelChain_eq_samplePath_sub hcfg (fun k ↦ ⟨h1 k, h2 k⟩) n T m hm

/-- Almost-sure terminal agreement for arbitrary integer initial position `z₀ : ℤ`:
`extRelChain (z₀ - (T : ℤ)) ω.1 ω.2 T = finalExtInv 1 ω.1 ω.2 T z₀` under
`canonicalTwoClassMeasure lam₁ lam₂`. -/
theorem ae_extRelChain_eq_finalExtInv_int (lam₁ lam₂ : ℝ≥0) (z₀ : ℤ) (T : ℕ) :
    ∀ᵐ ω ∂canonicalTwoClassMeasure lam₁ lam₂,
      extRelChain (z₀ - (T : ℤ)) ω.1 ω.2 T = finalExtInv 1 ω.1 ω.2 T z₀ := by
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  have hind := indepFun_canonicalTwoClass lam₁ lam₂
  filter_upwards [ae_isSimpleDisjointConfig hM₁ hM₂ hind, ae_no_nat_atoms hM₁,
    ae_no_nat_atoms hM₂] with ω hcfg h1 h2
  exact extRelChain_eq_finalExtInv_int hcfg (fun k ↦ ⟨h1 k, h2 k⟩) z₀ T

/-- Almost-sure terminal agreement: `extRelChain ((n : ℤ) - (T : ℤ)) ω.1 ω.2 T =
finalExtInv 1 ω.1 ω.2 T n` under `canonicalTwoClassMeasure lam₁ lam₂`. -/
theorem ae_extRelChain_eq_finalExtInv (lam₁ lam₂ : ℝ≥0) (n T : ℕ) :
    ∀ᵐ ω ∂canonicalTwoClassMeasure lam₁ lam₂,
      extRelChain ((n : ℤ) - (T : ℤ)) ω.1 ω.2 T = finalExtInv 1 ω.1 ω.2 T n :=
  ae_extRelChain_eq_finalExtInv_int lam₁ lam₂ n T

/-! ### 3. Markov Chain Path Law and Expectation Identities -/

private theorem measurable_restrict_nnreal {s : Set ℝ≥0} (hs : MeasurableSet s) :
    Measurable (fun μ : Measure ℝ≥0 ↦ μ.restrict s) := by
  refine Measure.measurable_measure.mpr fun A hA ↦ ?_
  simpa only [Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hs)

private theorem measurable_shiftMeasure (a : ℝ≥0) :
    Measurable (fun μ : Measure ℝ≥0 ↦ shiftMeasure μ a) := by
  have h : (fun μ : Measure ℝ≥0 ↦ shiftMeasure μ a) =
      fun μ ↦ (μ.restrict (Set.Ioi a)).map (fun x : ℝ≥0 ↦ x - a) := by
    ext μ; rw [shiftMeasure_def]
  rw [h]; exact (Measure.measurable_map _ (measurable_id.sub_const a)).comp
    (measurable_restrict_nnreal measurableSet_Ioi)

private theorem isSimpleDisjointConfig_restrict {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {s : Set ℝ≥0} (hs : MeasurableSet s) :
    IsSimpleDisjointConfig (μ₁.restrict s) (μ₂.restrict s) := by
  rcases hcfg with ⟨hlf₁, hlf₂, hint₁, hint₂, h0₁, h0₂, hs₁, hs₂, hdisj⟩
  have : IsLocallyFiniteMeasure μ₁ := hlf₁; have : IsLocallyFiniteMeasure μ₂ := hlf₂
  have hint_res (μ : Measure ℝ≥0) (hint : μ.IsIntegerValued) :
      (μ.restrict s).IsIntegerValued := by
    rw [Measure.isIntegerValued_def]; intro A hA hfin
    rw [Measure.restrict_apply hA] at hfin ⊢; exact hint.exists_eq_natCast (hA.inter hs) hfin
  refine ⟨inferInstance, inferInstance, hint_res μ₁ hint₁, hint_res μ₂ hint₂,
    le_antisymm ((Measure.restrict_le_self _).trans h0₁.le) bot_le,
    le_antisymm ((Measure.restrict_le_self _).trans h0₂.le) bot_le,
    fun x ↦ (Measure.restrict_le_self _).trans (hs₁ x),
    fun x ↦ (Measure.restrict_le_self _).trans (hs₂ x), fun x ↦ ?_⟩
  rcases hdisj x with h | h
  · exact Or.inl (le_antisymm ((Measure.restrict_le_self _).trans h.le) bot_le)
  · exact Or.inr (le_antisymm ((Measure.restrict_le_self _).trans h.le) bot_le)

private theorem arrivalEvents_shiftMeasure_restrict_Ioc {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {i n : ℕ} (hi : i + 1 ≤ n) :
    arrivalEvents (shiftMeasure (μ₁.restrict (Set.Ioc 0 n)) i)
        (shiftMeasure (μ₂.restrict (Set.Ioc 0 n)) i) 1 =
      arrivalEvents (shiftMeasure μ₁ i) (shiftMeasure μ₂ i) 1 := by
  have hcfg_res : IsSimpleDisjointConfig (μ₁.restrict (Set.Ioc 0 n))
      (μ₂.restrict (Set.Ioc 0 n)) := isSimpleDisjointConfig_restrict hcfg measurableSet_Ioc
  have hcfg1 := isSimpleDisjointConfig_shiftMeasure hcfg_res i
  have hcfg2 := isSimpleDisjointConfig_shiftMeasure hcfg i
  have hp1 := pairwise_lt_arrivalEvents hcfg1 1; have hp2 := pairwise_lt_arrivalEvents hcfg2 1
  have hperm : List.Perm
      (arrivalEvents (shiftMeasure (μ₁.restrict (Set.Ioc 0 n)) i)
        (shiftMeasure (μ₂.restrict (Set.Ioc 0 n)) i) 1)
      (arrivalEvents (shiftMeasure μ₁ i) (shiftMeasure μ₂ i) 1) := by
    rw [List.perm_ext_iff_of_nodup
      (hp1.imp fun h ↦ Prod.ext_iff.not.mpr (not_and.mpr fun h1 _ ↦ h.ne h1))
      (hp2.imp fun h ↦ Prod.ext_iff.not.mpr (not_and.mpr fun h1 _ ↦ h.ne h1))]
    rintro ⟨u, b⟩; rw [mem_arrivalEvents_iff hcfg1, mem_arrivalEvents_iff hcfg2]
    refine and_congr_right fun ⟨hu0, hu1⟩ ↦ ?_
    have hui_mem : u + (i : ℝ≥0) ∈ Set.Ioc (0 : ℝ≥0) n := by
      refine ⟨add_pos_of_pos_of_nonneg hu0 bot_le, ?_⟩
      calc u + (i : ℝ≥0) ≤ 1 + (i : ℝ≥0) := add_le_add hu1 le_rfl
        _ = ((1 + i : ℕ) : ℝ≥0) := by push_cast; rfl
        _ ≤ (n : ℝ≥0) := Nat.cast_le.mpr (by omega)
    have hsing (μ : Measure ℝ≥0) :
        shiftMeasure (μ.restrict (Set.Ioc 0 n)) i {u} = shiftMeasure μ i {u} := by
      simp only [shiftMeasure_singleton, hu0.ne', ↓reduceIte,
        Measure.restrict_apply (measurableSet_singleton (u + (i : ℝ≥0))),
        Set.singleton_inter_of_mem hui_mem]
    cases b <;> simp only [Bool.cond_false, Bool.cond_true, hsing]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ False.elim (lt_asymm h1 h2)) hp1 hp2

private theorem extRelChain_restrict_Ioc (z₀ : ℤ) {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {i n : ℕ} (hi : i ≤ n) :
    extRelChain z₀ (μ₁.restrict (Set.Ioc 0 n)) (μ₂.restrict (Set.Ioc 0 n)) i =
      extRelChain z₀ μ₁ μ₂ i := by
  induction i with
  | zero => rfl
  | succ k ih =>
    rw [extRelChain_succ, extRelChain_succ, ih (by omega),
      arrivalEvents_shiftMeasure_restrict_Ioc hcfg hi]

private noncomputable def extRelChainApprox (z₀ : ℤ) :
    ℕ → Measure ℝ≥0 × Measure ℝ≥0 → ℤ
  | 0, _ => z₀
  | m + 1, p =>
    unitRelApprox (extRelChainApprox z₀ m p) (shiftMeasure p.1 m, shiftMeasure p.2 m)

private theorem measurable_uncurry_discrete {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℤ → α → β} (hf : ∀ d : ℤ, Measurable (f d)) :
    Measurable (fun q : ℤ × α ↦ f q.1 q.2) := by
  intro s hs
  have hpre : (fun q : ℤ × α ↦ f q.1 q.2) ⁻¹' s =
      ⋃ d : ℤ, ({d} : Set ℤ) ×ˢ (f d ⁻¹' s) := by ext ⟨d, x⟩; simp
  rw [hpre]; exact MeasurableSet.iUnion fun d ↦ (measurableSet_singleton d).prod ((hf d) hs)

private theorem measurable_extRelChainApprox (z₀ : ℤ) (m : ℕ) :
    Measurable (extRelChainApprox z₀ m) := by
  induction m with
  | zero => exact measurable_const
  | succ k ih =>
    dsimp [extRelChainApprox]
    exact (measurable_uncurry_discrete measurable_unitRelApprox).comp
      (ih.prodMk (((measurable_shiftMeasure k).comp measurable_fst).prodMk
        ((measurable_shiftMeasure k).comp measurable_snd)))

private theorem extRelChainApprox_eq_of_isSimpleDisjointConfig (z₀ : ℤ) (m : ℕ)
    {p : Measure ℝ≥0 × Measure ℝ≥0} (hcfg : IsSimpleDisjointConfig p.1 p.2) :
    extRelChainApprox z₀ m p = extRelChain z₀ p.1 p.2 m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [extRelChainApprox, extRelChain_succ, ih,
      unitRelApprox_eq_of_isSimpleDisjointConfig _ (isSimpleDisjointConfig_shiftMeasure hcfg k)]

private theorem hasLaw_shiftPair_canonicalTwoClass (lam₁ lam₂ : ℝ≥0) (a : ℝ≥0) :
    HasLaw (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ (shiftMeasure ω.1 a, shiftMeasure ω.2 a))
      (canonicalTwoClassMeasure lam₁ lam₂)
      (canonicalTwoClassMeasure lam₁ lam₂) :=
  hasLaw_pair_canonicalTwoClass
    (isPoissonRandomMeasure_shiftMeasure (isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂) a)
    (isPoissonRandomMeasure_shiftMeasure (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂) a)
    ((indepFun_canonicalTwoClass lam₁ lam₂).comp
      (measurable_shiftMeasure a) (measurable_shiftMeasure a))

/-- Path law of `extRelChain z₀`: under `canonicalTwoClassMeasure lam₁ lam₂`, the process
`m ↦ extRelChain z₀ ω.1 ω.2 m` is a homogeneous Markov chain with initial distribution
`Measure.dirac z₀` and transition kernel `relChainKernel lam₁ lam₂`. -/
theorem hasLaw_extRelChain (lam₁ lam₂ : ℝ≥0) (z₀ : ℤ) :
    HasLaw (fun ω m ↦ extRelChain z₀ ω.1 ω.2 m)
      (markovChainLaw (Measure.dirac z₀) (relChainKernel lam₁ lam₂))
      (canonicalTwoClassMeasure lam₁ lam₂) := by
  let P := canonicalTwoClassMeasure lam₁ lam₂; let κ := relChainKernel lam₁ lam₂
  let X : ℕ → Measure ℝ≥0 × Measure ℝ≥0 → ℤ := fun m ω ↦ extRelChain z₀ ω.1 ω.2 m
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  have hind := indepFun_canonicalTwoClass lam₁ lam₂
  have hae_cfg := ae_isSimpleDisjointConfig hM₁ hM₂ hind
  have hX : ∀ m, AEMeasurable (X m) P := fun m ↦
    ⟨extRelChainApprox z₀ m, measurable_extRelChainApprox z₀ m,
      hae_cfg.mono fun ω hcfg ↦ (extRelChainApprox_eq_of_isSimpleDisjointConfig z₀ m hcfg).symm⟩
  rw [hasLaw_markovChainLaw_iff (Measure.dirac z₀) κ hX]
  refine ⟨?_, fun n ↦ ?_⟩
  · have h0 : X 0 = fun _ ↦ z₀ := rfl
    rw [h0, Measure.map_const, measure_univ, one_smul]
  · let R : Measure ℝ≥0 × Measure ℝ≥0 → Measure ℝ≥0 × Measure ℝ≥0 :=
      fun ω ↦ (ω.1.restrict (Set.Ioc 0 n), ω.2.restrict (Set.Ioc 0 n))
    let S : Measure ℝ≥0 × Measure ℝ≥0 → Measure ℝ≥0 × Measure ℝ≥0 :=
      fun ω ↦ (shiftMeasure ω.1 n, shiftMeasure ω.2 n)
    have hR_meas : Measurable R :=
      ((measurable_restrict_nnreal measurableSet_Ioc).comp measurable_fst).prodMk
        ((measurable_restrict_nnreal measurableSet_Ioc).comp measurable_snd)
    have hS_meas : Measurable S :=
      ((measurable_shiftMeasure n).comp measurable_fst).prodMk
        ((measurable_shiftMeasure n).comp measurable_snd)
    have hindRS : IndepFun R S P := indepFun_restrict_Ioc_shiftMeasure hM₁ hM₂ hind n
    have hS_law : HasLaw S P P := hasLaw_shiftPair_canonicalTwoClass lam₁ lam₂ n
    let U : Measure ℝ≥0 × Measure ℝ≥0 → (Fin (n + 1) → ℤ) :=
      fun ω (i : Fin (n + 1)) ↦ extRelChainApprox z₀ i.1 (R ω)
    have hU_pref_meas : Measurable (fun p : Measure ℝ≥0 × Measure ℝ≥0 ↦
        fun i : Fin (n + 1) ↦ extRelChainApprox z₀ i.1 p) :=
      measurable_pi_iff.mpr fun i ↦ measurable_extRelChainApprox z₀ i.1
    have hU_meas : Measurable U := hU_pref_meas.comp hR_meas
    have hU_ae : U =ᵐ[P] fun ω (i : Fin (n + 1)) ↦ X i.1 ω := by
      filter_upwards [hae_cfg] with ω hcfg
      ext i; dsimp [U, R, X]
      rw [extRelChainApprox_eq_of_isSimpleDisjointConfig z₀ i.1
          (isSimpleDisjointConfig_restrict hcfg measurableSet_Ioc),
        extRelChain_restrict_Ioc z₀ hcfg (Nat.lt_succ_iff.mp i.2)]
    have hV_ae : (fun ω ↦ unitRelApprox (U ω (Fin.last n)) (S ω)) =ᵐ[P]
        fun ω ↦ X (n + 1) ω := by
      filter_upwards [hae_cfg, hU_ae] with ω hcfg hUω
      have hlast : U ω (Fin.last n) = X n ω := by simpa using congrFun hUω (Fin.last n)
      rw [hlast]; dsimp [X, S]
      exact unitRelApprox_eq_of_isSimpleDisjointConfig (extRelChain z₀ ω.1 ω.2 n)
        (isSimpleDisjointConfig_shiftMeasure hcfg n)
    have hmap_pair :
        P.map (fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), X (n + 1) ω)) =
        P.map (fun ω ↦ (U ω, unitRelApprox (U ω (Fin.last n)) (S ω))) :=
      Measure.map_congr
        (by filter_upwards [hU_ae, hV_ae] with ω h1 h2; exact Prod.ext h1.symm h2.symm)
    have hpref : prefixLaw P X (n + 1) = P.map U := by
      rw [prefixLaw_def, blockLaw_def]; exact Measure.map_congr hU_ae.symm
    have hmap_US : P.map (fun ω ↦ (U ω, S ω)) = (P.map U).prod P := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hU_meas.aemeasurable
        hS_meas.aemeasurable).mp (hindRS.comp hU_pref_meas measurable_id), hS_law.map_eq]
    let Φ : (Fin (n + 1) → ℤ) × (Measure ℝ≥0 × Measure ℝ≥0) → (Fin (n + 1) → ℤ) × ℤ :=
      fun q ↦ (q.1, unitRelApprox (q.1 (Fin.last n)) q.2)
    have hΦ1 : Measurable (fun q : (Fin (n + 1) → ℤ) × (Measure ℝ≥0 × Measure ℝ≥0) ↦
        (q.1 (Fin.last n), q.2)) :=
      ((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk measurable_snd
    have hΦ2 : Measurable (fun q : (Fin (n + 1) → ℤ) × (Measure ℝ≥0 × Measure ℝ≥0) ↦
        unitRelApprox (q.1 (Fin.last n)) q.2) :=
      (measurable_uncurry_discrete measurable_unitRelApprox).comp hΦ1
    have hΦ : Measurable Φ := measurable_fst.prodMk hΦ2
    have hmap_comp : P.map (fun ω ↦ (U ω, unitRelApprox (U ω (Fin.last n)) (S ω))) =
        ((P.map U).prod P).map Φ := by
      rw [← hmap_US, Measure.map_map hΦ (hU_meas.prodMk hS_meas)]; rfl
    rw [hmap_pair, hmap_comp, hpref]; ext E hE
    have hind_eq : (Φ ⁻¹' E).indicator
        (1 : ((Fin (n + 1) → ℤ) × (Measure ℝ≥0 × Measure ℝ≥0)) → ℝ≥0∞) =
        (E.indicator (1 : (Fin (n + 1) → ℤ) × ℤ → ℝ≥0∞)) ∘ Φ := by
      ext z; rfl
    rw [Measure.map_apply hΦ hE, ← lintegral_indicator_one (hE.preimage hΦ), hind_eq,
      lintegral_prod _ ((measurable_one.indicator hE).comp hΦ).aemeasurable]
    have hinner (w : Fin (n + 1) → ℤ) :
        ∫⁻ s, E.indicator (1 : (Fin (n + 1) → ℤ) × ℤ → ℝ≥0∞)
            (w, unitRelApprox (w (Fin.last n)) s) ∂P =
          κ (w (Fin.last n)) (Prod.mk w ⁻¹' E) := by
      have hmeas_w : Measurable (fun y : ℤ ↦
          E.indicator (1 : (Fin (n + 1) → ℤ) × ℤ → ℝ≥0∞) (w, y)) :=
        (measurable_one.indicator hE).comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_map hmeas_w (measurable_unitRelApprox (w (Fin.last n)))]
      have hmap_d (d : ℤ) : P.map (unitRelApprox d) = κ d := by
        rw [relChainKernel_apply]
        exact Measure.map_congr
          (hae_cfg.mono fun ω hcfg ↦ unitRelApprox_eq_of_isSimpleDisjointConfig d hcfg)
      rw [hmap_d (w (Fin.last n))]
      exact lintegral_indicator_one (hE.preimage (measurable_const.prodMk measurable_id))
    change ∫⁻ w, (∫⁻ s, E.indicator (1 : (Fin (n + 1) → ℤ) × ℤ → ℝ≥0∞)
        (w, unitRelApprox (w (Fin.last n)) s) ∂P) ∂(P.map U) = _
    simp_rw [hinner]; rw [Measure.compProd_apply hE]
    refine lintegral_congr fun w ↦ ?_; rw [Kernel.comap_apply]

/-- Law of `finalExtInv 1 ω.1 ω.2 T z₀` for arbitrary integer initial position `z₀ : ℤ` and
integer horizon `T : ℕ`: equals the `T`-step transition distribution of `relChainKernel lam₁ lam₂`
starting from `z₀ - T`. -/
theorem hasLaw_finalExtInv_pow_int (lam₁ lam₂ : ℝ≥0) (z₀ : ℤ) (T : ℕ) :
    HasLaw (fun ω ↦ finalExtInv 1 ω.1 ω.2 T z₀)
      ((relChainKernel lam₁ lam₂ ^ T) (z₀ - (T : ℤ)))
      (canonicalTwoClassMeasure lam₁ lam₂) := by
  let κT : Kernel ℤ ℤ := relChainKernel lam₁ lam₂ ^ T
  have hchain : HasLaw (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
      extRelChain (z₀ - (T : ℤ)) ω.1 ω.2 T)
      (κT ∘ₘ Measure.dirac (z₀ - (T : ℤ)))
      (canonicalTwoClassMeasure lam₁ lam₂) :=
    (hasLaw_extRelChain lam₁ lam₂ (z₀ - (T : ℤ))).eval_markovChainLaw
      (Measure.dirac (z₀ - (T : ℤ))) (relChainKernel lam₁ lam₂) T
  rw [Measure.dirac_bind κT.measurable] at hchain
  exact hchain.congr ((ae_extRelChain_eq_finalExtInv_int lam₁ lam₂ z₀ T).mono fun _ h ↦ h.symm)

/-- Law of `finalExtInv 1 ω.1 ω.2 T n` for `n T : ℕ`. -/
theorem hasLaw_finalExtInv_pow (lam₁ lam₂ : ℝ≥0) (n T : ℕ) :
    HasLaw (fun ω ↦ finalExtInv 1 ω.1 ω.2 T n)
      ((relChainKernel lam₁ lam₂ ^ T) ((n : ℤ) - (T : ℤ)))
      (canonicalTwoClassMeasure lam₁ lam₂) :=
  hasLaw_finalExtInv_pow_int lam₁ lam₂ n T

/-- Extended-nonnegative-real expectation identity for `expectedFinalAbsPos` with integer initial
position `z₀ : ℤ` and integer horizon `T : ℕ`. -/
theorem ofReal_expectedFinalAbsPos_int_eq_lintegral_pow (lam₁ lam₂ : ℝ≥0)
    (z₀ : ℤ) (T : ℕ) :
    ENNReal.ofReal (expectedFinalAbsPos lam₁ lam₂ 1 z₀ T) =
      ∫⁻ y : ℤ, (y.natAbs : ℝ≥0∞)
        ∂((relChainKernel lam₁ lam₂ ^ T) (z₀ - (T : ℤ))) := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  have hint : Integrable (fun ω ↦ |(finalExtInv 1 ω.1 ω.2 T z₀ : ℝ)|) P :=
    integrable_abs_finalExtInv (isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂)
      (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂)
      (indepFun_canonicalTwoClass lam₁ lam₂) 1 T z₀
  rw [expectedFinalAbsPos_def,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all P fun _ ↦ abs_nonneg _)]
  have hcongr : (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
      ENNReal.ofReal |(finalExtInv 1 ω.1 ω.2 T z₀ : ℝ)|) =
      fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ ((finalExtInv 1 ω.1 ω.2 T z₀).natAbs : ℝ≥0∞) := by
    ext ω
    have habs : |(finalExtInv 1 ω.1 ω.2 T z₀ : ℝ)| =
        ((finalExtInv 1 ω.1 ω.2 T z₀).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    rw [habs, ENNReal.ofReal_natCast]
  rw [hcongr]
  have hlaw := hasLaw_finalExtInv_pow_int lam₁ lam₂ z₀ T
  rw [← hlaw.map_eq, lintegral_map' Measurable.of_discrete.aemeasurable hlaw.aemeasurable]

/-- Extended-nonnegative-real expectation identity for `expectedFinalAbsPos`:
`ENNReal.ofReal (expectedFinalAbsPos lam₁ lam₂ 1 n T)` equals the `lintegral` of `y.natAbs`
against the `T`-step kernel measure `(relChainKernel lam₁ lam₂ ^ T) ((n : ℤ) - (T : ℤ))`. -/
theorem ofReal_expectedFinalAbsPos_eq_lintegral_pow (lam₁ lam₂ : ℝ≥0) (n T : ℕ) :
    ENNReal.ofReal (expectedFinalAbsPos lam₁ lam₂ 1 n T) =
      ∫⁻ y : ℤ, (y.natAbs : ℝ≥0∞)
        ∂((relChainKernel lam₁ lam₂ ^ T) ((n : ℤ) - (T : ℤ))) :=
  ofReal_expectedFinalAbsPos_int_eq_lintegral_pow lam₁ lam₂ n T

/-- Exact series formula for `expectedFinalAbsPos` with integer initial position `z₀ : ℤ` and
integer horizon `T : ℕ`. -/
theorem expectedFinalAbsPos_int_eq_tsum_pow (lam₁ lam₂ : ℝ≥0) (z₀ : ℤ) (T : ℕ) :
    expectedFinalAbsPos lam₁ lam₂ 1 z₀ T =
      ∑' y : ℤ, ((relChainKernel lam₁ lam₂ ^ T) (z₀ - (T : ℤ))).real {y} * |(y : ℝ)| := by
  let μ := (relChainKernel lam₁ lam₂ ^ T) (z₀ - (T : ℤ))
  have hprob : IsProbabilityMeasure μ :=
    (hasLaw_finalExtInv_pow_int lam₁ lam₂ z₀ T).isProbabilityMeasure_iff.mp inferInstance
  have hnonneg : 0 ≤ expectedFinalAbsPos lam₁ lam₂ 1 z₀ T := by
    rw [expectedFinalAbsPos_def]; exact integral_nonneg fun _ ↦ abs_nonneg _
  have htoReal : expectedFinalAbsPos lam₁ lam₂ 1 z₀ T =
      (∫⁻ y : ℤ, (y.natAbs : ℝ≥0∞) ∂μ).toReal := by
    rw [← ofReal_expectedFinalAbsPos_int_eq_lintegral_pow, ENNReal.toReal_ofReal hnonneg]
  rw [htoReal, lintegral_countable' (fun y : ℤ ↦ (y.natAbs : ℝ≥0∞))]
  have hne_top : ∀ y : ℤ, (y.natAbs : ℝ≥0∞) * μ {y} ≠ ∞ :=
    fun y ↦ ENNReal.mul_ne_top (ENNReal.natCast_ne_top y.natAbs) (measure_ne_top μ {y})
  rw [ENNReal.tsum_toReal_eq hne_top]; refine tsum_congr fun y ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def, mul_comm]
  congr 1; rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- Exact series formula for `expectedFinalAbsPos`:
`expectedFinalAbsPos lam₁ lam₂ 1 n T` equals the `tsum` over `y : ℤ` of
`((relChainKernel lam₁ lam₂ ^ T) ((n : ℤ) - (T : ℤ))).real {y} * |(y : ℝ)|`. -/
theorem expectedFinalAbsPos_eq_tsum_pow (lam₁ lam₂ : ℝ≥0) (n T : ℕ) :
    expectedFinalAbsPos lam₁ lam₂ 1 n T =
      ∑' y : ℤ, ((relChainKernel lam₁ lam₂ ^ T) ((n : ℤ) - (T : ℤ))).real {y} * |(y : ℝ)| :=
  expectedFinalAbsPos_int_eq_tsum_pow lam₁ lam₂ n T

end Papers.arxiv_2403_11443
