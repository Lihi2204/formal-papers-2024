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

public import Papers.arxiv_2403_11443.Model

import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Distributions.Poisson.FactorialMoments

/-!
# Linear Threshold Policy, Sample Paths, Regret Bound, Rescaling, and Hindsight Optimality

This module formalizes the linear threshold (`β`-LT) policy dynamics, sample-path invariants,
pathwise and expected regret bounds, exact time-rescaling invariance, and hindsight-optimality
boundary lemmas of Banerjee, Erera, and Toriello (`arXiv:2403.11443`, Sections 1.2 and 2.1):

- **Policy dynamics & objective**: `ltStep`, `ltEvalList`, `samplePath`, `finalExtInv`,
  `expectedFinalAbsPos` (`Δ_β`), `hindsightOffline`, `hindsightOnline`, `hindsightRevenue`,
  `policyRevenue`, and `regret` (`ρ_β`), together with measurability and integrability on
  `canonicalTwoClassMeasure` and arbitrary independent Poisson random measures.
- **Sample-path invariants & regret bound**: `ltEvalList_invariants`, `pathwise_regret_nonneg`,
  `pathwise_regret_le_mul_abs`, and `regret_le_mul_expectedFinalAbsPos`
  (`0 ≤ ρ_β(n, T) ≤ p₁ * Δ_β(n, T)`).
- **Time-rescaling invariance (`β = 1` reduction)**: `expectedFinalAbsPos_rescale` and
  `regret_rescale`.
- **Hindsight-optimality boundary lemmas**: Lemma `\ref{aboveHO}`
  (`hindsight_optimal_of_above_line`) and Lemma `\ref{belowHO}` (`hindsight_optimal_of_below_line`).

## Main declarations

- `Papers.«arxiv-2403.11443».ltStep`, `Papers.«arxiv-2403.11443».ltEvalList`,
  `Papers.«arxiv-2403.11443».samplePath`, `Papers.«arxiv-2403.11443».finalExtInv`,
  `Papers.«arxiv-2403.11443».expectedFinalAbsPos`, `Papers.«arxiv-2403.11443».hindsightRevenue`,
  `Papers.«arxiv-2403.11443».policyRevenue`, `Papers.«arxiv-2403.11443».regret`.
- `Papers.«arxiv-2403.11443».regret_nonneg`,
  `Papers.«arxiv-2403.11443».regret_le_mul_expectedFinalAbsPos`,
  `Papers.«arxiv-2403.11443».expectedFinalAbsPos_rescale`,
  `Papers.«arxiv-2403.11443».regret_rescale`.
- `Papers.«arxiv-2403.11443».hindsight_optimal_of_above_line`,
  `Papers.«arxiv-2403.11443».hindsight_optimal_of_below_line`.

## Source correspondence

- `_main.tex`:
  - Section 1.2: `hindsightOffline`, `hindsightOnline`, `hindsightRevenue`, `regret`.
  - Section 2.1: `finalExtInv`, `expectedFinalAbsPos`, `samplePath`,
    `regret_le_mul_expectedFinalAbsPos`, `regret_rescale`.
  - `\label{aboveHO}`: `hindsight_optimal_of_above_line`.
  - `\label{belowHO}`: `hindsight_optimal_of_below_line`.

## Formalization notes

None in this module.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2403_11443

/-! ### 1. Policy Dynamics, Sample Paths, Measurability, and Integrability -/

/-- Single event transition of the `β`-LT policy over horizon `T` on state
`(physInv, extInv, acc₁, acc₂)` upon an arrival at elapsed time `u` of type `b`
(`true` = offline, `false` = online). -/
noncomputable def ltStep (β : ℝ) (T : ℝ≥0) (st : ℕ × ℤ × ℕ × ℕ) (ev : ℝ≥0 × Bool) :
    ℕ × ℤ × ℕ × ℕ :=
  let (physInv, extInv, acc₁, acc₂) := st
  let (u, isOffline) := ev
  if isOffline then
    if 0 < physInv then (physInv - 1, extInv - 1, acc₁ + 1, acc₂)
    else (0, extInv - 1, acc₁, acc₂)
  else
    if 0 < physInv ∧ β * ((T : ℝ) - u) ≤ (extInv : ℝ) then
      (physInv - 1, extInv - 1, acc₁, acc₂ + 1)
    else (physInv, extInv, acc₁, acc₂)

/-- Definitional unfolding of `ltStep`. -/
theorem ltStep_def (β : ℝ) (T : ℝ≥0) (st : ℕ × ℤ × ℕ × ℕ) (ev : ℝ≥0 × Bool) :
    ltStep β T st ev =
      if ev.2 then
        if 0 < st.1 then (st.1 - 1, st.2.1 - 1, st.2.2.1 + 1, st.2.2.2)
        else (0, st.2.1 - 1, st.2.2.1, st.2.2.2)
      else
        if 0 < st.1 ∧ β * ((T : ℝ) - ev.1) ≤ (st.2.1 : ℝ) then
          (st.1 - 1, st.2.1 - 1, st.2.2.1, st.2.2.2 + 1)
        else st :=
  rfl

/-- Evaluation of the `β`-LT policy over a chronological list of arrival events starting from
initial extended inventory position `z₀ : ℤ`. -/
noncomputable def ltEvalList (β : ℝ) (T : ℝ≥0) (z₀ : ℤ) (events : List (ℝ≥0 × Bool)) :
    ℕ × ℤ × ℕ × ℕ :=
  events.foldl (ltStep β T) (z₀.toNat, z₀, 0, 0)

/-- Definitional unfolding of `ltEvalList`. -/
theorem ltEvalList_def (β : ℝ) (T : ℝ≥0) (z₀ : ℤ) (events : List (ℝ≥0 × Bool)) :
    ltEvalList β T z₀ events = events.foldl (ltStep β T) (z₀.toNat, z₀, 0, 0) :=
  rfl

/-- Position `R(t, β, n, (μ₁, μ₂))` of the `β`-induced sample path at remaining time `t`. -/
noncomputable def samplePath (β : ℝ) (n : ℕ) (μ₁ μ₂ : Measure ℝ≥0) (T t : ℝ≥0) : ℤ :=
  (ltEvalList β T n (arrivalEvents μ₁ μ₂ (T - t))).2.1

/-- Definitional unfolding of `samplePath`. -/
theorem samplePath_def (β : ℝ) (n : ℕ) (μ₁ μ₂ : Measure ℝ≥0) (T t : ℝ≥0) :
    samplePath β n μ₁ μ₂ T t = (ltEvalList β T n (arrivalEvents μ₁ μ₂ (T - t))).2.1 :=
  rfl

/-- Final extended inventory position after running the `β`-LT policy over `[0, T]` starting from
extended inventory position `z₀ : ℤ`. -/
noncomputable def finalExtInv (β : ℝ) (μ₁ μ₂ : Measure ℝ≥0) (T : ℝ≥0) (z₀ : ℤ) : ℤ :=
  (ltEvalList β T z₀ (arrivalEvents μ₁ μ₂ T)).2.1

/-- Definitional unfolding of `finalExtInv`. -/
theorem finalExtInv_def (β : ℝ) (μ₁ μ₂ : Measure ℝ≥0) (T : ℝ≥0) (z₀ : ℤ) :
    finalExtInv β μ₁ μ₂ T z₀ = (ltEvalList β T z₀ (arrivalEvents μ₁ μ₂ T)).2.1 :=
  rfl

/-- Expected absolute final inventory position `Δ_β(z₀, T)` under arrival rates `(lam₁, lam₂)`,
slope `β`, initial extended inventory `z₀ : ℤ`, and horizon `T : ℝ≥0`. -/
noncomputable def expectedFinalAbsPos (lam₁ lam₂ : ℝ≥0) (β : ℝ) (z₀ : ℤ) (T : ℝ≥0) : ℝ :=
  ∫ ω, (|(finalExtInv β ω.1 ω.2 T z₀ : ℝ)|) ∂canonicalTwoClassMeasure lam₁ lam₂

/-- Definitional unfolding of `expectedFinalAbsPos`. -/
theorem expectedFinalAbsPos_def (lam₁ lam₂ : ℝ≥0) (β : ℝ) (z₀ : ℤ) (T : ℝ≥0) :
    expectedFinalAbsPos lam₁ lam₂ β z₀ T =
      ∫ ω, (|(finalExtInv β ω.1 ω.2 T z₀ : ℝ)|) ∂canonicalTwoClassMeasure lam₁ lam₂ :=
  rfl

/-- Number of offline customers accepted in the hindsight-optimal solution. -/
def hindsightOffline (n N₁ : ℕ) : ℕ := min n N₁

/-- Definitional unfolding of `hindsightOffline`. -/
theorem hindsightOffline_def (n N₁ : ℕ) : hindsightOffline n N₁ = min n N₁ := rfl

/-- Number of online customers accepted in the hindsight-optimal solution. -/
def hindsightOnline (n N₁ N₂ : ℕ) : ℕ := min (n - min n N₁) N₂

/-- Definitional unfolding of `hindsightOnline`. -/
theorem hindsightOnline_def (n N₁ N₂ : ℕ) :
    hindsightOnline n N₁ N₂ = min (n - min n N₁) N₂ := rfl

/-- Hindsight-optimal revenue over `[0, T]` on arrival realization `(μ₁, μ₂)`. -/
noncomputable def hindsightRevenue (p₁ p₂ : ℝ) (n : ℕ) (μ₁ μ₂ : Measure ℝ≥0) (T : ℝ≥0) : ℝ :=
  let N₁ := arrivalCount μ₁ T
  let N₂ := arrivalCount μ₂ T
  p₁ * (hindsightOffline n N₁ : ℝ) + p₂ * (hindsightOnline n N₁ N₂ : ℝ)

/-- Definitional unfolding of `hindsightRevenue`. -/
theorem hindsightRevenue_def (p₁ p₂ : ℝ) (n : ℕ) (μ₁ μ₂ : Measure ℝ≥0) (T : ℝ≥0) :
    hindsightRevenue p₁ p₂ n μ₁ μ₂ T =
      p₁ * (hindsightOffline n (arrivalCount μ₁ T) : ℝ) +
        p₂ * (hindsightOnline n (arrivalCount μ₁ T) (arrivalCount μ₂ T) : ℝ) :=
  rfl

/-- Revenue collected by the `β`-LT policy over `[0, T]` on arrival realization `(μ₁, μ₂)`. -/
noncomputable def policyRevenue (p₁ p₂ β : ℝ) (n : ℕ) (μ₁ μ₂ : Measure ℝ≥0) (T : ℝ≥0) : ℝ :=
  let res := ltEvalList β T n (arrivalEvents μ₁ μ₂ T)
  p₁ * (res.2.2.1 : ℝ) + p₂ * (res.2.2.2 : ℝ)

/-- Definitional unfolding of `policyRevenue`. -/
theorem policyRevenue_def (p₁ p₂ β : ℝ) (n : ℕ) (μ₁ μ₂ : Measure ℝ≥0) (T : ℝ≥0) :
    policyRevenue p₁ p₂ β n μ₁ μ₂ T =
      p₁ * ((ltEvalList β T n (arrivalEvents μ₁ μ₂ T)).2.2.1 : ℝ) +
        p₂ * ((ltEvalList β T n (arrivalEvents μ₁ μ₂ T)).2.2.2 : ℝ) :=
  rfl

/-- Expected regret `ρ_β(n, T)` of the `β`-LT policy relative to hindsight optimality. -/
noncomputable def regret (p₁ p₂ : ℝ) (lam₁ lam₂ : ℝ≥0) (β : ℝ) (n : ℕ) (T : ℝ≥0) : ℝ :=
  ∫ ω, (hindsightRevenue p₁ p₂ n ω.1 ω.2 T - policyRevenue p₁ p₂ β n ω.1 ω.2 T)
    ∂canonicalTwoClassMeasure lam₁ lam₂

/-- Definitional unfolding of `regret`. -/
theorem regret_def (p₁ p₂ : ℝ) (lam₁ lam₂ : ℝ≥0) (β : ℝ) (n : ℕ) (T : ℝ≥0) :
    regret p₁ p₂ lam₁ lam₂ β n T =
      ∫ ω, (hindsightRevenue p₁ p₂ n ω.1 ω.2 T - policyRevenue p₁ p₂ β n ω.1 ω.2 T)
        ∂canonicalTwoClassMeasure lam₁ lam₂ :=
  rfl

private theorem measurable_ltStep (β : ℝ) (T : ℝ≥0) :
    Measurable (fun p : (ℕ × ℤ × ℕ × ℕ) × (ℝ≥0 × Bool) ↦ ltStep β T p.1 p.2) := by
  dsimp [ltStep]
  refine Measurable.ite (measurableSet_eq.preimage measurable_snd.snd) ?_ ?_
  · refine Measurable.ite
      (measurableSet_setOfPred.mpr (measurable_const.lt measurable_fst.fst)) ?_ ?_
    · exact ((measurable_fst.fst.sub (measurable_const : Measurable fun _ :
        (ℕ × ℤ × ℕ × ℕ) × (ℝ≥0 × Bool) ↦ (1 : ℕ))).prodMk
        ((measurable_fst.snd.fst.sub (measurable_const : Measurable fun _ :
          (ℕ × ℤ × ℕ × ℕ) × (ℝ≥0 × Bool) ↦ (1 : ℤ))).prodMk
          ((measurable_fst.snd.snd.fst.add (measurable_const : Measurable fun _ :
            (ℕ × ℤ × ℕ × ℕ) × (ℝ≥0 × Bool) ↦ (1 : ℕ))).prodMk
            measurable_fst.snd.snd.snd)))
    · exact ((measurable_const : Measurable fun _ :
        (ℕ × ℤ × ℕ × ℕ) × (ℝ≥0 × Bool) ↦ (0 : ℕ)).prodMk
        ((measurable_fst.snd.fst.sub (measurable_const : Measurable fun _ :
          (ℕ × ℤ × ℕ × ℕ) × (ℝ≥0 × Bool) ↦ (1 : ℤ))).prodMk
          measurable_fst.snd.snd))
  · have hf1 : Measurable (fun p : (ℕ × ℤ × ℕ × ℕ) × (ℝ≥0 × Bool) ↦
        β * ((T : ℝ) - (p.2.1 : ℝ))) :=
      measurable_const.mul (measurable_const.sub
        (NNReal.continuous_coe.measurable.comp measurable_snd.fst))
    have hf2 : Measurable (fun p : (ℕ × ℤ × ℕ × ℕ) × (ℝ≥0 × Bool) ↦ (p.1.2.1 : ℝ)) :=
      Measurable.of_discrete.comp measurable_fst.snd.fst
    have hcond : MeasurableSet {p : (ℕ × ℤ × ℕ × ℕ) × (ℝ≥0 × Bool) |
        0 < p.1.1 ∧ β * ((T : ℝ) - (p.2.1 : ℝ)) ≤ (p.1.2.1 : ℝ)} :=
      (measurableSet_lt measurable_const measurable_fst.fst).inter (measurableSet_le hf1 hf2)
    refine Measurable.ite hcond ?_ measurable_fst
    exact ((measurable_fst.fst.sub (measurable_const : Measurable fun _ :
      (ℕ × ℤ × ℕ × ℕ) × (ℝ≥0 × Bool) ↦ (1 : ℕ))).prodMk
      ((measurable_fst.snd.fst.sub (measurable_const : Measurable fun _ :
        (ℕ × ℤ × ℕ × ℕ) × (ℝ≥0 × Bool) ↦ (1 : ℤ))).prodMk
        (measurable_fst.snd.snd.fst.prodMk
          (measurable_fst.snd.snd.snd.add (measurable_const : Measurable fun _ :
            (ℕ × ℤ × ℕ × ℕ) × (ℝ≥0 × Bool) ↦ (1 : ℕ))))))

private noncomputable def foldStep (β : ℝ) (T : ℝ≥0) (stepFn : ℕ → ℝ≥0 × Bool)
    (init : ℕ × ℤ × ℕ × ℕ) : ℕ → ℕ × ℤ × ℕ × ℕ
  | 0 => init
  | k + 1 => ltStep β T (foldStep β T stepFn init k) (stepFn k)

private theorem foldl_map_finRange_eq_foldStep (β : ℝ) (T : ℝ≥0) (init : ℕ × ℤ × ℕ × ℕ) :
    ∀ (N : ℕ) (v : Fin N → ℝ≥0 × Bool),
      ((List.finRange N).map v).foldl (ltStep β T) init =
        foldStep β T (fun k ↦ if h : k < N then v ⟨k, h⟩ else (0, true)) init N
  | 0, v => by simp [foldStep]
  | N + 1, v => by
    rw [List.finRange_succ, List.map_cons, List.foldl_cons]
    have ih := foldl_map_finRange_eq_foldStep β T (ltStep β T init (v 0)) N (fun i ↦ v i.succ)
    simp only [List.map_map, Function.comp_def] at ih ⊢
    rw [ih]
    clear ih
    have hshift (k : ℕ) :
        foldStep β T (fun j ↦ if h : j < N then v (Fin.succ ⟨j, h⟩) else (0, true))
          (ltStep β T init (v 0)) k =
        foldStep β T (fun j ↦ if h : j < N + 1 then v ⟨j, h⟩ else (0, true)) init (k + 1) := by
      induction k with
      | zero => simp [foldStep]
      | succ k ihk =>
        rw [foldStep, foldStep, ihk]
        by_cases hk : k < N
        · have hk1 : k + 1 < N + 1 := by omega
          simp [hk, hk1]
        · have hk1 : ¬(k + 1 < N + 1) := by omega
          simp [hk, hk1]
    exact hshift N

private noncomputable def rawEventAt (μ₁ μ₂ : Measure ℝ≥0) (m₁ m₂ k : ℕ) :
    ℝ≥0 × Bool :=
  if k < m₁ then ((μ₁.occurrenceTime k).toNNReal, true)
  else if k - m₁ < m₂ then ((μ₂.occurrenceTime (k - m₁)).toNNReal, false)
  else (0, true)

private theorem measurable_rawEventAt (m₁ m₂ k : ℕ) :
    Measurable (fun p : Measure ℝ≥0 × Measure ℝ≥0 ↦ rawEventAt p.1 p.2 m₁ m₂ k) := by
  dsimp [rawEventAt]
  split_ifs
  · exact ((Measure.measurable_occurrenceTime k).comp measurable_fst).ennreal_toNNReal.prodMk
      measurable_const
  · exact ((Measure.measurable_occurrenceTime (k - m₁)).comp measurable_snd).ennreal_toNNReal.prodMk
      measurable_const
  · exact measurable_const

private noncomputable def evalPerm (β : ℝ) (T : ℝ≥0) (z₀ : ℤ) (m₁ m₂ : ℕ)
    (σ : Equiv.Perm (Fin (m₁ + m₂))) (μ₁ μ₂ : Measure ℝ≥0) : ℕ × ℤ × ℕ × ℕ :=
  foldStep β T (fun k ↦ if h : k < m₁ + m₂ then rawEventAt μ₁ μ₂ m₁ m₂ (σ ⟨k, h⟩) else (0, true))
    (z₀.toNat, z₀, 0, 0) (m₁ + m₂)

private theorem measurable_evalPerm (β : ℝ) (T : ℝ≥0) (z₀ : ℤ) (m₁ m₂ : ℕ)
    (σ : Equiv.Perm (Fin (m₁ + m₂))) :
    Measurable (fun p : Measure ℝ≥0 × Measure ℝ≥0 ↦ evalPerm β T z₀ m₁ m₂ σ p.1 p.2) := by
  have hrec (n : ℕ) : Measurable (fun p : Measure ℝ≥0 × Measure ℝ≥0 ↦
      foldStep β T (fun k ↦ if h : k < m₁ + m₂ then rawEventAt p.1 p.2 m₁ m₂ (σ ⟨k, h⟩)
        else (0, true)) (z₀.toNat, z₀, 0, 0) n) := by
    induction n with
    | zero => simp [foldStep]
    | succ n ihn =>
      have hstepm : Measurable (fun p : Measure ℝ≥0 × Measure ℝ≥0 ↦
          if h : n < m₁ + m₂ then rawEventAt p.1 p.2 m₁ m₂ (σ ⟨n, h⟩) else (0, true)) := by
        by_cases hn : n < m₁ + m₂
        · simp only [hn, ↓reduceDIte]
          exact measurable_rawEventAt m₁ m₂ _
        · simp only [hn, ↓reduceDIte]
          exact measurable_const
      exact (measurable_ltStep β T).comp (ihn.prodMk hstepm)
  exact hrec (m₁ + m₂)

private theorem exists_sorted_perm {N : ℕ} (f : Fin N → ℝ≥0) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i j : Fin N, i ≤ j → f (σ i) ≤ f (σ j) := by
  let idxList : List (Fin N) := (List.finRange N).mergeSort (fun i j ↦ decide (f i ≤ f j))
  have hperm : List.Perm idxList (List.finRange N) := List.mergeSort_perm _ _
  have hnd : idxList.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange N)
  have hlen : idxList.length = N := by simp [idxList]
  let σfun : Fin N → Fin N := fun k ↦ idxList[k.1]'(by omega)
  have hinj : Function.Injective σfun := by
    intro i j hij
    ext
    exact (List.Nodup.getElem_inj_iff hnd).mp hij
  let σ : Equiv.Perm (Fin N) :=
    Equiv.ofBijective σfun ((Fintype.bijective_iff_injective_and_card σfun).mpr ⟨hinj, rfl⟩)
  refine ⟨σ, fun i j hij ↦ ?_⟩
  have hpw : idxList.Pairwise (fun a b ↦ f a ≤ f b) := by
    simpa [idxList] using
      (List.pairwise_mergeSort (le := fun a b : Fin N ↦ decide (f a ≤ f b))
        (fun a b c ↦ by simp only [decide_eq_true_eq]; exact le_trans)
        (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (f a) (f b))
        (List.finRange N))
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp hpw) i.1 j.1 (by omega) (by omega) hlt

private theorem map_val_finRange : ∀ N : ℕ, (List.finRange N).map Fin.val = List.range N
  | 0 => rfl
  | N + 1 => by
    rw [List.finRange_succ, List.map_cons, Fin.val_zero, List.map_map,
      List.range_succ_eq_map, ← map_val_finRange N, List.map_map]
    rfl

private theorem evalPerm_eq_ltEvalList {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) (β : ℝ) (T : ℝ≥0) (z₀ : ℤ)
    (σ : Equiv.Perm (Fin (arrivalCount μ₁ T + arrivalCount μ₂ T)))
    (hsort : ∀ i j : Fin (arrivalCount μ₁ T + arrivalCount μ₂ T), i ≤ j →
      (rawEventAt μ₁ μ₂ (arrivalCount μ₁ T) (arrivalCount μ₂ T) (σ i)).1 ≤
      (rawEventAt μ₁ μ₂ (arrivalCount μ₁ T) (arrivalCount μ₂ T) (σ j)).1) :
    evalPerm β T z₀ (arrivalCount μ₁ T) (arrivalCount μ₂ T) σ μ₁ μ₂ =
      ltEvalList β T z₀ (arrivalEvents μ₁ μ₂ T) := by
  let m₁ := arrivalCount μ₁ T
  let m₂ := arrivalCount μ₂ T
  let v : Fin (m₁ + m₂) → ℝ≥0 × Bool := fun k ↦ rawEventAt μ₁ μ₂ m₁ m₂ k.1
  have hfold : evalPerm β T z₀ m₁ m₂ σ μ₁ μ₂ =
      ((List.finRange (m₁ + m₂)).map (fun i ↦ v (σ i))).foldl (ltStep β T)
        (z₀.toNat, z₀, 0, 0) := by
    rw [evalPerm, foldl_map_finRange_eq_foldStep]
  rw [hfold, ltEvalList]
  congr 1
  have hp1 : ((List.finRange (m₁ + m₂)).map (fun i ↦ v (σ i))).Pairwise (fun a b ↦ a.1 ≤ b.1) := by
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa [v] using hsort ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (Nat.le_of_lt hij)
  have hp2 := pairwise_lt_arrivalEvents hcfg T
  have heq_raw : (List.finRange (m₁ + m₂)).map v = offlineEvents μ₁ T ++ onlineEvents μ₂ T := by
    have hv_eq : (List.finRange (m₁ + m₂)).map v =
        ((List.finRange (m₁ + m₂)).map Fin.val).map (rawEventAt μ₁ μ₂ m₁ m₂) := by
      rw [List.map_map]
      rfl
    rw [hv_eq, map_val_finRange, List.range_add, List.map_append, List.map_map]
    congr 1
    · rw [offlineEvents_def]
      refine List.map_congr_left fun k hk ↦ ?_
      rw [List.mem_range] at hk
      simp [rawEventAt, hk]
    · rw [onlineEvents_def]
      refine List.map_congr_left fun k hk ↦ ?_
      rw [List.mem_range] at hk
      have hnot : ¬(m₁ + k < m₁) := by omega
      simp [rawEventAt, hnot, hk]
  have hperm_fin : List.Perm ((List.finRange (m₁ + m₂)).map σ) (List.finRange (m₁ + m₂)) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map σ.injective)
      (List.nodup_finRange _)).mpr fun i ↦
      ⟨fun _ ↦ List.mem_finRange i,
        fun _ ↦ List.mem_map.mpr ⟨σ.symm i, List.mem_finRange _, σ.apply_symm_apply i⟩⟩
  have hperm_σ : List.Perm ((List.finRange (m₁ + m₂)).map (fun i ↦ v (σ i)))
      ((List.finRange (m₁ + m₂)).map v) := by
    simpa [List.map_map, Function.comp_def] using hperm_fin.map v
  have hperm : List.Perm ((List.finRange (m₁ + m₂)).map (fun i ↦ v (σ i)))
      (arrivalEvents μ₁ μ₂ T) :=
    hperm_σ.trans (heq_raw ▸ (List.mergeSort_perm _ _).symm)
  have hp1_lt : ((List.finRange (m₁ + m₂)).map (fun i ↦ v (σ i))).Pairwise
      (fun a b ↦ a.1 < b.1) := by
    have hnd_time : ((List.finRange (m₁ + m₂)).map (fun i ↦ v (σ i))).Pairwise
        (fun a b ↦ a.1 ≠ b.1) := by
      have hp2_ne : (arrivalEvents μ₁ μ₂ T).Pairwise (fun a b ↦ a.1 ≠ b.1) :=
        hp2.imp fun h ↦ h.ne
      exact (hperm.pairwise_iff (fun {_ _} h ↦ h.symm)).mpr hp2_ne
    exact (hp1.and hnd_time).imp fun hab ↦ lt_of_le_of_ne hab.1 hab.2
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ False.elim (lt_asymm h1 h2)) hp1_lt hp2

private noncomputable def evalPermList {Ω : Type*} (M₁ M₂ : Ω → Measure ℝ≥0)
    (β : ℝ) (T : ℝ≥0) (z₀ : ℤ) (m₁ m₂ : ℕ) :
    List (Equiv.Perm (Fin (m₁ + m₂))) → Ω → ℕ × ℤ × ℕ × ℕ
  | [], _ => (0, 0, 0, 0)
  | σ :: rest, ω =>
    if ∀ i j : Fin (m₁ + m₂), i ≤ j →
        (rawEventAt (M₁ ω) (M₂ ω) m₁ m₂ (σ i)).1 ≤
        (rawEventAt (M₁ ω) (M₂ ω) m₁ m₂ (σ j)).1 then
      evalPerm β T z₀ m₁ m₂ σ (M₁ ω) (M₂ ω)
    else evalPermList M₁ M₂ β T z₀ m₁ m₂ rest ω

private theorem measurable_evalPermList {Ω : Type*} [MeasurableSpace Ω]
    {M₁ M₂ : Ω → Measure ℝ≥0} (hM₁ : Measurable M₁) (hM₂ : Measurable M₂)
    (β : ℝ) (T : ℝ≥0) (z₀ : ℤ) (m₁ m₂ : ℕ) (L : List (Equiv.Perm (Fin (m₁ + m₂)))) :
    Measurable (evalPermList M₁ M₂ β T z₀ m₁ m₂ L) := by
  induction L with
  | nil => simp [evalPermList]
  | cons σ rest ih =>
    simp only [evalPermList]
    have hcond : MeasurableSet {ω | ∀ i j : Fin (m₁ + m₂), i ≤ j →
        (rawEventAt (M₁ ω) (M₂ ω) m₁ m₂ (σ i)).1 ≤
        (rawEventAt (M₁ ω) (M₂ ω) m₁ m₂ (σ j)).1} := by
      have hset : {ω | ∀ i j : Fin (m₁ + m₂), i ≤ j →
          (rawEventAt (M₁ ω) (M₂ ω) m₁ m₂ (σ i)).1 ≤
          (rawEventAt (M₁ ω) (M₂ ω) m₁ m₂ (σ j)).1} =
          ⋂ (i : Fin (m₁ + m₂)) (j : Fin (m₁ + m₂)),
            if i ≤ j then {ω | (rawEventAt (M₁ ω) (M₂ ω) m₁ m₂ (σ i)).1 ≤
              (rawEventAt (M₁ ω) (M₂ ω) m₁ m₂ (σ j)).1} else Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        refine forall₂_congr fun i j ↦ ?_
        split_ifs with hij <;> simp [hij]
      rw [hset]
      refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
      split_ifs
      · exact measurableSet_le
          (((measurable_rawEventAt m₁ m₂ _).comp (hM₁.prodMk hM₂)).fst)
          (((measurable_rawEventAt m₁ m₂ _).comp (hM₁.prodMk hM₂)).fst)
      · exact MeasurableSet.univ
    exact Measurable.ite hcond ((measurable_evalPerm β T z₀ m₁ m₂ σ).comp (hM₁.prodMk hM₂)) ih

private theorem evalPermList_spec {Ω : Type*} (M₁ M₂ : Ω → Measure ℝ≥0)
    (β : ℝ) (T : ℝ≥0) (z₀ : ℤ) (m₁ m₂ : ℕ) (L : List (Equiv.Perm (Fin (m₁ + m₂)))) (ω : Ω)
    (hex : ∃ σ ∈ L, ∀ i j : Fin (m₁ + m₂), i ≤ j →
      (rawEventAt (M₁ ω) (M₂ ω) m₁ m₂ (σ i)).1 ≤
      (rawEventAt (M₁ ω) (M₂ ω) m₁ m₂ (σ j)).1) :
    ∃ σ ∈ L,
      (∀ i j : Fin (m₁ + m₂), i ≤ j →
        (rawEventAt (M₁ ω) (M₂ ω) m₁ m₂ (σ i)).1 ≤
        (rawEventAt (M₁ ω) (M₂ ω) m₁ m₂ (σ j)).1) ∧
      evalPermList M₁ M₂ β T z₀ m₁ m₂ L ω = evalPerm β T z₀ m₁ m₂ σ (M₁ ω) (M₂ ω) := by
  induction L with
  | nil => simp at hex
  | cons σ rest ih =>
    simp only [evalPermList]
    split_ifs with hσ
    · exact ⟨σ, List.mem_cons_self, hσ, rfl⟩
    · obtain ⟨σ', hmem, hsort, heq⟩ := ih (by
        rcases hex with ⟨τ, hmemτ, hsortτ⟩
        rcases List.mem_cons.mp hmemτ with rfl | hmemτ
        · exact absurd hsortτ hσ
        · exact ⟨τ, hmemτ, hsortτ⟩)
      exact ⟨σ', List.mem_cons_of_mem σ hmem, hsort, heq⟩

/-- Almost-everywhere measurability of `ltEvalList β T z₀ (arrivalEvents (M₁ ω) (M₂ ω) T)` for any
pair of independent homogeneous Poisson random measures. -/
theorem aemeasurable_ltEvalList {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M₁ M₂ : Ω → Measure ℝ≥0} {lam₁ lam₂ : ℝ≥0}
    (hM₁ : IsPoissonRandomMeasure P M₁ ((lam₁ : ℝ≥0∞) • nnvolume))
    (hM₂ : IsPoissonRandomMeasure P M₂ ((lam₂ : ℝ≥0∞) • nnvolume))
    (hind : IndepFun M₁ M₂ P) (β : ℝ) (T : ℝ≥0) (z₀ : ℤ) :
    AEMeasurable (fun ω ↦ ltEvalList β T z₀ (arrivalEvents (M₁ ω) (M₂ ω) T)) P := by
  let approx : Ω → ℕ × ℤ × ℕ × ℕ := fun ω ↦
    let m₁ := arrivalCount (M₁ ω) T
    let m₂ := arrivalCount (M₂ ω) T
    evalPermList M₁ M₂ β T z₀ m₁ m₂
      (Finset.univ : Finset (Equiv.Perm (Fin (m₁ + m₂)))).toList ω
  have hmeas : Measurable approx := by
    intro s hs
    have hpre : approx ⁻¹' s = ⋃ (m₁ : ℕ) (m₂ : ℕ),
        {ω | arrivalCount (M₁ ω) T = m₁} ∩ {ω | arrivalCount (M₂ ω) T = m₂} ∩
          {ω | evalPermList M₁ M₂ β T z₀ m₁ m₂
            (Finset.univ : Finset (Equiv.Perm (Fin (m₁ + m₂)))).toList ω ∈ s} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, approx]
      constructor
      · intro h
        exact ⟨arrivalCount (M₁ ω) T, arrivalCount (M₂ ω) T, ⟨rfl, rfl⟩, h⟩
      · rintro ⟨m₁, m₂, ⟨rfl, rfl⟩, h⟩
        exact h
    rw [hpre]
    refine MeasurableSet.iUnion fun m₁ ↦ MeasurableSet.iUnion fun m₂ ↦ ?_
    exact ((measurableSet_eq.preimage (hM₁.measurable_nat_count T)).inter
      (measurableSet_eq.preimage (hM₂.measurable_nat_count T))).inter
      ((measurable_evalPermList hM₁.measurable hM₂.measurable β T z₀ m₁ m₂ _) hs)
  refine ⟨approx, hmeas, ?_⟩
  filter_upwards [ae_isSimpleDisjointConfig hM₁ hM₂ hind] with ω hcfg
  set m₁ := arrivalCount (M₁ ω) T
  set m₂ := arrivalCount (M₂ ω) T
  obtain ⟨σ₀, hσ₀⟩ := exists_sorted_perm
    (fun k : Fin (m₁ + m₂) ↦ (rawEventAt (M₁ ω) (M₂ ω) m₁ m₂ k).1)
  obtain ⟨σ, _, hsort, heq⟩ := evalPermList_spec M₁ M₂ β T z₀ m₁ m₂
    (Finset.univ : Finset (Equiv.Perm (Fin (m₁ + m₂)))).toList ω
    ⟨σ₀, Finset.mem_toList.mpr (Finset.mem_univ _), hσ₀⟩
  dsimp [approx]
  rw [heq]
  exact (evalPerm_eq_ltEvalList hcfg β T z₀ σ hsort).symm

private theorem ltEvalList_abs_bound (β : ℝ) (T : ℝ≥0) (z₀ : ℤ)
    (events : List (ℝ≥0 × Bool)) :
    let res := ltEvalList β T z₀ events
    res.2.2.1 ≤ events.length ∧ res.2.2.2 ≤ events.length ∧
      res.2.1.natAbs ≤ z₀.natAbs + events.length := by
  have hgen : ∀ (st : ℕ × ℤ × ℕ × ℕ) (xs : List (ℝ≥0 × Bool)),
      let res := xs.foldl (ltStep β T) st
      res.2.2.1 ≤ st.2.2.1 + xs.length ∧ res.2.2.2 ≤ st.2.2.2 + xs.length ∧
        res.2.1.natAbs ≤ st.2.1.natAbs + xs.length := by
    intro st xs
    induction xs generalizing st with
    | nil => simp
    | cons ev rest ih =>
      rw [List.foldl_cons, List.length_cons]
      obtain ⟨h1, h2, h3⟩ := ih (ltStep β T st ev)
      have hstep : (ltStep β T st ev).2.2.1 ≤ st.2.2.1 + 1 ∧
          (ltStep β T st ev).2.2.2 ≤ st.2.2.2 + 1 ∧
          (ltStep β T st ev).2.1.natAbs ≤ st.2.1.natAbs + 1 := by
        rcases st with ⟨p, z, a₁, a₂⟩
        rcases ev with ⟨u, b⟩
        dsimp only [ltStep]
        split_ifs <;> simp only []
        · exact ⟨by omega, by omega, Int.natAbs_sub_le z 1⟩
        · exact ⟨by omega, by omega, Int.natAbs_sub_le z 1⟩
        · exact ⟨by omega, by omega, Int.natAbs_sub_le z 1⟩
        · exact ⟨by omega, by omega, by omega⟩
      omega
  simpa [ltEvalList] using hgen (z₀.toNat, z₀, 0, 0) events

private theorem length_arrivalEvents (μ₁ μ₂ : Measure ℝ≥0) (T : ℝ≥0) :
    (arrivalEvents μ₁ μ₂ T).length = arrivalCount μ₁ T + arrivalCount μ₂ T := by
  rw [arrivalEvents_def, (List.mergeSort_perm _ _).length_eq, List.length_append,
    offlineEvents_def, onlineEvents_def, List.length_map, List.length_map,
    List.length_range, List.length_range]

theorem integrable_abs_finalExtInv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M₁ M₂ : Ω → Measure ℝ≥0} {lam₁ lam₂ : ℝ≥0}
    (hM₁ : IsPoissonRandomMeasure P M₁ ((lam₁ : ℝ≥0∞) • nnvolume))
    (hM₂ : IsPoissonRandomMeasure P M₂ ((lam₂ : ℝ≥0∞) • nnvolume))
    (hind : IndepFun M₁ M₂ P) (β : ℝ) (T : ℝ≥0) (z₀ : ℤ) :
    Integrable (fun ω ↦ |(finalExtInv β (M₁ ω) (M₂ ω) T z₀ : ℝ)|) P := by
  let : IsProbabilityMeasure P := hM₁.isProbabilityMeasure
  have hae := aemeasurable_ltEvalList hM₁ hM₂ hind β T z₀
  have hmeas : AEStronglyMeasurable (fun ω ↦ |(finalExtInv β (M₁ ω) (M₂ ω) T z₀ : ℝ)|) P :=
    (continuous_abs.measurable.comp (Measurable.of_discrete : Measurable (Int.cast : ℤ → ℝ)))
      |>.comp_aemeasurable (measurable_fst.comp measurable_snd |>.comp_aemeasurable hae)
      |>.aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ (z₀.natAbs : ℝ) + (arrivalCount (M₁ ω) T : ℝ) +
      (arrivalCount (M₂ ω) T : ℝ)) P :=
    ((integrable_const _).add (integrable_arrivalCount hM₁ T)).add (integrable_arrivalCount hM₂ T)
  refine hdom.mono' hmeas (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  have hb := (ltEvalList_abs_bound β T z₀ (arrivalEvents (M₁ ω) (M₂ ω) T)).2.2
  rw [length_arrivalEvents] at hb
  have habs_eq : |(finalExtInv β (M₁ ω) (M₂ ω) T z₀ : ℝ)| =
      ((finalExtInv β (M₁ ω) (M₂ ω) T z₀).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    rfl
  rw [habs_eq]
  have hb' : ((ltEvalList β T z₀ (arrivalEvents (M₁ ω) (M₂ ω) T)).2.1.natAbs : ℝ) ≤
      (z₀.natAbs : ℝ) + (arrivalCount (M₁ ω) T : ℝ) + (arrivalCount (M₂ ω) T : ℝ) := by
    have : (ltEvalList β T z₀ (arrivalEvents (M₁ ω) (M₂ ω) T)).2.1.natAbs ≤
        z₀.natAbs + arrivalCount (M₁ ω) T + arrivalCount (M₂ ω) T := by omega
    exact_mod_cast this
  exact hb'

theorem integrable_hindsight_sub_policyRevenue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M₁ M₂ : Ω → Measure ℝ≥0} {lam₁ lam₂ : ℝ≥0}
    (hM₁ : IsPoissonRandomMeasure P M₁ ((lam₁ : ℝ≥0∞) • nnvolume))
    (hM₂ : IsPoissonRandomMeasure P M₂ ((lam₂ : ℝ≥0∞) • nnvolume))
    (hind : IndepFun M₁ M₂ P) (p₁ p₂ β : ℝ) (n : ℕ) (T : ℝ≥0) :
    Integrable (fun ω ↦ hindsightRevenue p₁ p₂ n (M₁ ω) (M₂ ω) T -
      policyRevenue p₁ p₂ β n (M₁ ω) (M₂ ω) T) P := by
  have hae := aemeasurable_ltEvalList hM₁ hM₂ hind β T n
  have hmeas_pol : AEStronglyMeasurable (fun ω ↦ policyRevenue p₁ p₂ β n (M₁ ω) (M₂ ω) T) P := by
    have hf : Measurable (fun st : ℕ × ℤ × ℕ × ℕ ↦ p₁ * (st.2.2.1 : ℝ) + p₂ * (st.2.2.2 : ℝ)) :=
      Measurable.of_discrete
    exact (hf.comp_aemeasurable hae).aestronglyMeasurable
  have hmeas_hind : AEStronglyMeasurable (fun ω ↦ hindsightRevenue p₁ p₂ n (M₁ ω) (M₂ ω) T) P := by
    have hf : Measurable (fun q : ℕ × ℕ ↦
        p₁ * (hindsightOffline n q.1 : ℝ) + p₂ * (hindsightOnline n q.1 q.2 : ℝ)) :=
      Measurable.of_discrete
    exact (hf.comp ((hM₁.measurable_nat_count T).prodMk
      (hM₂.measurable_nat_count T))).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ (|p₁| + |p₂|) *
      ((arrivalCount (M₁ ω) T : ℝ) + (arrivalCount (M₂ ω) T : ℝ))) P :=
    ((integrable_arrivalCount hM₁ T).add (integrable_arrivalCount hM₂ T)).const_mul (|p₁| + |p₂|)
  refine hdom.mono' (hmeas_hind.sub hmeas_pol) (ae_of_all P fun ω ↦ ?_)
  dsimp [hindsightRevenue, policyRevenue]
  set N₁ := arrivalCount (M₁ ω) T
  set N₂ := arrivalCount (M₂ ω) T
  set res := ltEvalList β T n (arrivalEvents (M₁ ω) (M₂ ω) T)
  have hb := ltEvalList_abs_bound β T n (arrivalEvents (M₁ ω) (M₂ ω) T)
  rw [length_arrivalEvents] at hb
  have ha1 : (res.2.2.1 : ℝ) ≤ (N₁ : ℝ) + (N₂ : ℝ) := by exact_mod_cast hb.1
  have ha2 : (res.2.2.2 : ℝ) ≤ (N₁ : ℝ) + (N₂ : ℝ) := by exact_mod_cast hb.2.1
  have hdiff1 : |(hindsightOffline n N₁ : ℝ) - (res.2.2.1 : ℝ)| ≤ (N₁ : ℝ) + (N₂ : ℝ) := by
    have ho1 : (hindsightOffline n N₁ : ℝ) ≤ (N₁ : ℝ) + (N₂ : ℝ) := by
      exact_mod_cast (min_le_right n N₁ |>.trans (Nat.le_add_right N₁ N₂))
    rw [abs_le]
    constructor <;> linarith [(Nat.cast_nonneg (hindsightOffline n N₁) : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg res.2.2.1 : (0 : ℝ) ≤ _)]
  have hdiff2 : |(hindsightOnline n N₁ N₂ : ℝ) - (res.2.2.2 : ℝ)| ≤ (N₁ : ℝ) + (N₂ : ℝ) := by
    have ho2 : (hindsightOnline n N₁ N₂ : ℝ) ≤ (N₁ : ℝ) + (N₂ : ℝ) := by
      exact_mod_cast (min_le_right (n - min n N₁) N₂ |>.trans (Nat.le_add_left N₂ N₁))
    rw [abs_le]
    constructor <;> linarith [(Nat.cast_nonneg (hindsightOnline n N₁ N₂) : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg res.2.2.2 : (0 : ℝ) ≤ _)]
  calc
    |p₁ * (hindsightOffline n N₁ : ℝ) + p₂ * (hindsightOnline n N₁ N₂ : ℝ) -
        (p₁ * (res.2.2.1 : ℝ) + p₂ * (res.2.2.2 : ℝ))|
      = |p₁ * ((hindsightOffline n N₁ : ℝ) - (res.2.2.1 : ℝ)) +
          p₂ * ((hindsightOnline n N₁ N₂ : ℝ) - (res.2.2.2 : ℝ))| := by ring_nf
    _ ≤ |p₁ * ((hindsightOffline n N₁ : ℝ) - (res.2.2.1 : ℝ))| +
          |p₂ * ((hindsightOnline n N₁ N₂ : ℝ) - (res.2.2.2 : ℝ))| := abs_add_le _ _
    _ = |p₁| * |(hindsightOffline n N₁ : ℝ) - (res.2.2.1 : ℝ)| +
          |p₂| * |(hindsightOnline n N₁ N₂ : ℝ) - (res.2.2.2 : ℝ)| := by rw [abs_mul, abs_mul]
    _ ≤ |p₁| * ((N₁ : ℝ) + (N₂ : ℝ)) + |p₂| * ((N₁ : ℝ) + (N₂ : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hdiff1 (abs_nonneg p₁))
            (mul_le_mul_of_nonneg_left hdiff2 (abs_nonneg p₂))
    _ = (|p₁| + |p₂|) * ((N₁ : ℝ) + (N₂ : ℝ)) := by ring

/-! ### 2. Sample-Path Invariants and Pathwise / Expected Regret Bounds -/

private theorem length_filter_offline_eq_arrivalCount (μ₁ μ₂ : Measure ℝ≥0) (T : ℝ≥0) :
    ((arrivalEvents μ₁ μ₂ T).filter (fun ev ↦ ev.2)).length = arrivalCount μ₁ T := by
  have hperm := (List.mergeSort_perm (offlineEvents μ₁ T ++ onlineEvents μ₂ T)
    (fun a b ↦ decide (a.1 ≤ b.1))).filter (fun ev ↦ ev.2)
  rw [arrivalEvents_def, hperm.length_eq, List.filter_append]
  have hf1 : (offlineEvents μ₁ T).filter (fun ev ↦ ev.2) = offlineEvents μ₁ T := by
    rw [List.filter_eq_self]
    intro ev hev
    rw [offlineEvents_def, List.mem_map] at hev
    rcases hev with ⟨_, _, rfl⟩
    rfl
  have hf2 : (onlineEvents μ₂ T).filter (fun ev ↦ ev.2) = [] := by
    rw [List.filter_eq_nil_iff]
    intro ev hev
    rw [onlineEvents_def, List.mem_map] at hev
    rcases hev with ⟨_, _, rfl⟩
    simp
  rw [hf1, hf2, List.append_nil, offlineEvents_def, List.length_map, List.length_range]

private theorem length_filter_online_eq_arrivalCount (μ₁ μ₂ : Measure ℝ≥0) (T : ℝ≥0) :
    ((arrivalEvents μ₁ μ₂ T).filter (fun ev ↦ !ev.2)).length = arrivalCount μ₂ T := by
  have hperm := (List.mergeSort_perm (offlineEvents μ₁ T ++ onlineEvents μ₂ T)
    (fun a b ↦ decide (a.1 ≤ b.1))).filter (fun ev ↦ !ev.2)
  rw [arrivalEvents_def, hperm.length_eq, List.filter_append]
  have hf1 : (offlineEvents μ₁ T).filter (fun ev ↦ !ev.2) = [] := by
    rw [List.filter_eq_nil_iff]
    intro ev hev
    rw [offlineEvents_def, List.mem_map] at hev
    rcases hev with ⟨_, _, rfl⟩
    simp
  have hf2 : (onlineEvents μ₂ T).filter (fun ev ↦ !ev.2) = onlineEvents μ₂ T := by
    rw [List.filter_eq_self]
    intro ev hev
    rw [onlineEvents_def, List.mem_map] at hev
    rcases hev with ⟨_, _, rfl⟩
    rfl
  rw [hf1, hf2, List.nil_append, onlineEvents_def, List.length_map, List.length_range]

/-- Exact pathwise invariants of `ltEvalList β T n events`: physical inventory equals
`extInv.toNat`, accepted counts are bounded by arrivals and initial inventory, all offline arrivals
are accepted whenever `extInv ≥ 0`, and all `n` units are sold whenever `extInv < 0`. -/
theorem ltEvalList_invariants (β : ℝ) (T : ℝ≥0) (n : ℕ) (events : List (ℝ≥0 × Bool)) :
    let res := ltEvalList β T n events
    let N₁ := (events.filter (fun ev ↦ ev.2)).length
    let N₂ := (events.filter (fun ev ↦ !ev.2)).length
    res.1 = res.2.1.toNat ∧
      res.2.2.1 ≤ N₁ ∧
      res.2.2.2 ≤ N₂ ∧
      res.2.2.1 + res.2.2.2 ≤ n ∧
      (0 ≤ res.2.1 → res.2.2.1 = N₁ ∧ (res.2.2.1 : ℤ) + (res.2.2.2 : ℤ) + res.2.1 = n) ∧
      (res.2.1 < 0 → res.2.2.1 + res.2.2.2 = n ∧ N₁ - res.2.2.1 ≤ (-res.2.1).toNat) := by
  induction events using List.reverseRecOn with
  | nil =>
    simp [ltEvalList]
  | append_singleton xs ev ih =>
    dsimp only
    rw [ltEvalList, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ltEvalList] at ih
    obtain ⟨hp, ha₁, ha₂, hsum, hpos, hneg⟩ := ih
    set st := xs.foldl (ltStep β T) ((n : ℤ).toNat, (n : ℤ), 0, 0)
    rcases st with ⟨p, z, a₁, a₂⟩
    rcases ev with ⟨u, b⟩
    dsimp only at hp ha₁ ha₂ hsum hpos hneg
    rw [List.filter_append, List.length_append, List.filter_append, List.length_append]
    cases b
    · have hf1 : ([ (u, false) ].filter (fun x ↦ x.2)).length = 0 := by simp
      have hf2 : ([ (u, false) ].filter (fun x ↦ !x.2)).length = 1 := by simp
      rw [hf1, hf2, add_zero]
      dsimp only [ltStep]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hcond
      · dsimp only
        have hp1 : p - 1 = (z - 1).toNat := by omega
        refine ⟨hp1, ha₁, by omega, by omega, fun hz ↦ ?_, fun hz ↦ ?_⟩
        · obtain ⟨h1, h2⟩ := hpos (by omega)
          exact ⟨h1, by omega⟩
        · rcases lt_or_ge z 0 with hz0 | hz0
          · obtain ⟨h1, h2⟩ := hneg hz0
            exact ⟨by omega, by omega⟩
          · obtain ⟨h1, h2⟩ := hpos hz0
            exact ⟨by omega, by omega⟩
      · dsimp only
        refine ⟨hp, ha₁, by omega, hsum, fun hz ↦ hpos hz, fun hz ↦ hneg hz⟩
    · have hf1 : ([ (u, true) ].filter (fun x ↦ x.2)).length = 1 := by simp
      have hf2 : ([ (u, true) ].filter (fun x ↦ !x.2)).length = 0 := by simp
      rw [hf1, hf2, add_zero]
      dsimp only [ltStep]
      simp only [↓reduceIte]
      split_ifs with hp0
      · dsimp only
        have hp1 : p - 1 = (z - 1).toNat := by omega
        refine ⟨hp1, by omega, ha₂, by omega, fun hz ↦ ?_, fun hz ↦ ?_⟩
        · obtain ⟨h1, h2⟩ := hpos (by omega)
          exact ⟨by omega, by omega⟩
        · rcases lt_or_ge z 0 with hz0 | hz0
          · obtain ⟨h1, h2⟩ := hneg hz0
            exact ⟨by omega, by omega⟩
          · obtain ⟨h1, h2⟩ := hpos hz0
            exact ⟨by omega, by omega⟩
      · dsimp only
        have hzle : z ≤ 0 := by omega
        have hp0' : (0 : ℕ) = (z - 1).toNat := by omega
        refine ⟨hp0', by omega, ha₂, hsum, fun hz ↦ by omega, fun _ ↦ ?_⟩
        rcases lt_or_ge z 0 with hz0 | hz0
        · obtain ⟨h1, h2⟩ := hneg hz0
          exact ⟨h1, by omega⟩
        · obtain ⟨h1, h2⟩ := hpos hz0
          exact ⟨by omega, by omega⟩

/-- Pathwise regret of any `β`-LT policy is non-negative when `0 ≤ p₂ ≤ p₁`. -/
theorem pathwise_regret_nonneg {p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂) (hp : p₂ ≤ p₁) (β : ℝ)
    (n : ℕ) (μ₁ μ₂ : Measure ℝ≥0) (T : ℝ≥0) :
    0 ≤ hindsightRevenue p₁ p₂ n μ₁ μ₂ T - policyRevenue p₁ p₂ β n μ₁ μ₂ T := by
  dsimp [hindsightRevenue, policyRevenue]
  set N₁ := arrivalCount μ₁ T
  set N₂ := arrivalCount μ₂ T
  set res := ltEvalList β T n (arrivalEvents μ₁ μ₂ T)
  have hinv := ltEvalList_invariants β T n (arrivalEvents μ₁ μ₂ T)
  rw [length_filter_offline_eq_arrivalCount, length_filter_online_eq_arrivalCount] at hinv
  have ha₁ : res.2.2.1 ≤ N₁ := hinv.2.1
  have ha₂ : res.2.2.2 ≤ N₂ := hinv.2.2.1
  have hsum : res.2.2.1 + res.2.2.2 ≤ n := hinv.2.2.2.1
  have hpos : 0 ≤ res.2.1 → res.2.2.1 = N₁ ∧ (res.2.2.1 : ℤ) + (res.2.2.2 : ℤ) + res.2.1 = n :=
    hinv.2.2.2.2.1
  have hneg : res.2.1 < 0 → res.2.2.1 + res.2.2.2 = n ∧ N₁ - res.2.2.1 ≤ (-res.2.1).toNat :=
    hinv.2.2.2.2.2
  set ho₁ := hindsightOffline n N₁
  set ho₂ := hindsightOnline n N₁ N₂
  rcases le_or_gt 0 res.2.1 with hz | hz
  · obtain ⟨h1, _⟩ := hpos hz
    have hho1 : ho₁ = res.2.2.1 := by
      dsimp [ho₁, hindsightOffline]
      omega
    have hho2 : res.2.2.2 ≤ ho₂ := by
      dsimp [ho₂, hindsightOnline]
      omega
    have hdiff2 : (0 : ℝ) ≤ (ho₂ : ℝ) - (res.2.2.2 : ℝ) := by
      have : (res.2.2.2 : ℝ) ≤ (ho₂ : ℝ) := Nat.cast_le.mpr hho2
      linarith
    have hid : p₁ * (ho₁ : ℝ) + p₂ * (ho₂ : ℝ) - (p₁ * (res.2.2.1 : ℝ) + p₂ * (res.2.2.2 : ℝ)) =
        p₂ * ((ho₂ : ℝ) - (res.2.2.2 : ℝ)) := by
      rw [hho1]
      ring
    rw [hid]
    exact mul_nonneg hp₂ hdiff2
  · obtain ⟨hsum_eq, _⟩ := hneg hz
    have hho1_ge : res.2.2.1 ≤ ho₁ := by
      dsimp [ho₁, hindsightOffline]
      omega
    have hho_sum : ho₁ + ho₂ = n := by
      dsimp [ho₁, ho₂, hindsightOffline, hindsightOnline]
      omega
    have hcast1 : (ho₁ : ℝ) + (ho₂ : ℝ) = (n : ℝ) := by exact_mod_cast hho_sum
    have hcast2 : (res.2.2.1 : ℝ) + (res.2.2.2 : ℝ) = (n : ℝ) := by exact_mod_cast hsum_eq
    have hid : p₁ * (ho₁ : ℝ) + p₂ * (ho₂ : ℝ) - (p₁ * (res.2.2.1 : ℝ) + p₂ * (res.2.2.2 : ℝ)) =
        (p₁ - p₂) * ((ho₁ : ℝ) - (res.2.2.1 : ℝ)) := by
      calc
        p₁ * (ho₁ : ℝ) + p₂ * (ho₂ : ℝ) - (p₁ * (res.2.2.1 : ℝ) + p₂ * (res.2.2.2 : ℝ))
          = (p₁ - p₂) * ((ho₁ : ℝ) - (res.2.2.1 : ℝ)) +
              p₂ * (((ho₁ : ℝ) + (ho₂ : ℝ)) - ((res.2.2.1 : ℝ) + (res.2.2.2 : ℝ))) := by ring
        _ = (p₁ - p₂) * ((ho₁ : ℝ) - (res.2.2.1 : ℝ)) := by
              rw [hcast1, hcast2, sub_self, mul_zero, add_zero]
    rw [hid]
    exact mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (Nat.cast_le.mpr hho1_ge))

/-- Pathwise regret of any `β`-LT policy is bounded above by `p₁ * |finalExtInv|`. -/
theorem pathwise_regret_le_mul_abs {p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂) (hp : p₂ ≤ p₁) (β : ℝ)
    (n : ℕ) (μ₁ μ₂ : Measure ℝ≥0) (T : ℝ≥0) :
    hindsightRevenue p₁ p₂ n μ₁ μ₂ T - policyRevenue p₁ p₂ β n μ₁ μ₂ T ≤
      p₁ * |(finalExtInv β μ₁ μ₂ T n : ℝ)| := by
  dsimp [hindsightRevenue, policyRevenue, finalExtInv]
  set N₁ := arrivalCount μ₁ T
  set N₂ := arrivalCount μ₂ T
  set res := ltEvalList β T n (arrivalEvents μ₁ μ₂ T)
  have hinv := ltEvalList_invariants β T n (arrivalEvents μ₁ μ₂ T)
  rw [length_filter_offline_eq_arrivalCount, length_filter_online_eq_arrivalCount] at hinv
  have ha₁ : res.2.2.1 ≤ N₁ := hinv.2.1
  have ha₂ : res.2.2.2 ≤ N₂ := hinv.2.2.1
  have hsum : res.2.2.1 + res.2.2.2 ≤ n := hinv.2.2.2.1
  have hpos : 0 ≤ res.2.1 → res.2.2.1 = N₁ ∧ (res.2.2.1 : ℤ) + (res.2.2.2 : ℤ) + res.2.1 = n :=
    hinv.2.2.2.2.1
  have hneg : res.2.1 < 0 → res.2.2.1 + res.2.2.2 = n ∧ N₁ - res.2.2.1 ≤ (-res.2.1).toNat :=
    hinv.2.2.2.2.2
  set ho₁ := hindsightOffline n N₁
  set ho₂ := hindsightOnline n N₁ N₂
  have hp₁ : 0 ≤ p₁ := hp₂.trans hp
  rcases le_or_gt 0 res.2.1 with hz | hz
  · obtain ⟨h1, h2⟩ := hpos hz
    have hho1 : ho₁ = res.2.2.1 := by
      dsimp [ho₁, hindsightOffline]
      omega
    have hho2_le : ho₂ ≤ n - res.2.2.1 := by
      dsimp [ho₂, hindsightOnline]
      omega
    have hdiff_le : (ho₂ : ℝ) - (res.2.2.2 : ℝ) ≤ (res.2.1 : ℝ) := by
      have hle_n : (ho₂ : ℝ) ≤ (n : ℝ) - (res.2.2.1 : ℝ) := by
        have : ho₂ + res.2.2.1 ≤ n := by omega
        have : (ho₂ : ℝ) + (res.2.2.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      have h2R : (res.2.2.1 : ℝ) + (res.2.2.2 : ℝ) + (res.2.1 : ℝ) = (n : ℝ) := by
        exact_mod_cast h2
      linarith
    have hid : p₁ * (ho₁ : ℝ) + p₂ * (ho₂ : ℝ) - (p₁ * (res.2.2.1 : ℝ) + p₂ * (res.2.2.2 : ℝ)) =
        p₂ * ((ho₂ : ℝ) - (res.2.2.2 : ℝ)) := by
      rw [hho1]
      ring
    rw [hid, abs_of_nonneg (Int.cast_nonneg hz)]
    exact (mul_le_mul_of_nonneg_left hdiff_le hp₂).trans
      (mul_le_mul_of_nonneg_right hp (Int.cast_nonneg hz))
  · obtain ⟨hsum_eq, hrej⟩ := hneg hz
    have hho1_le : ho₁ ≤ N₁ := min_le_right n N₁
    have hho_sum : ho₁ + ho₂ = n := by
      dsimp [ho₁, ho₂, hindsightOffline, hindsightOnline]
      omega
    have hdiff_le : (ho₁ : ℝ) - (res.2.2.1 : ℝ) ≤ -(res.2.1 : ℝ) := by
      have h1 : ho₁ - res.2.2.1 ≤ (-res.2.1).toNat := (Nat.sub_le_sub_right hho1_le _).trans hrej
      have h2 : (-res.2.1).toNat = -res.2.1 := Int.toNat_of_nonneg (by omega)
      have h3 : (ho₁ : ℤ) - (res.2.2.1 : ℤ) ≤ -res.2.1 := by omega
      exact_mod_cast h3
    have hcast1 : (ho₁ : ℝ) + (ho₂ : ℝ) = (n : ℝ) := by exact_mod_cast hho_sum
    have hcast2 : (res.2.2.1 : ℝ) + (res.2.2.2 : ℝ) = (n : ℝ) := by exact_mod_cast hsum_eq
    have hid : p₁ * (ho₁ : ℝ) + p₂ * (ho₂ : ℝ) - (p₁ * (res.2.2.1 : ℝ) + p₂ * (res.2.2.2 : ℝ)) =
        (p₁ - p₂) * ((ho₁ : ℝ) - (res.2.2.1 : ℝ)) := by
      calc
        p₁ * (ho₁ : ℝ) + p₂ * (ho₂ : ℝ) - (p₁ * (res.2.2.1 : ℝ) + p₂ * (res.2.2.2 : ℝ))
          = (p₁ - p₂) * ((ho₁ : ℝ) - (res.2.2.1 : ℝ)) +
              p₂ * (((ho₁ : ℝ) + (ho₂ : ℝ)) - ((res.2.2.1 : ℝ) + (res.2.2.2 : ℝ))) := by ring
        _ = (p₁ - p₂) * ((ho₁ : ℝ) - (res.2.2.1 : ℝ)) := by
              rw [hcast1, hcast2, sub_self, mul_zero, add_zero]
    rw [hid, abs_of_neg (Int.cast_lt_zero.mpr hz)]
    have hpdiff : p₁ - p₂ ≤ p₁ := by linarith
    exact (mul_le_mul_of_nonneg_left hdiff_le (sub_nonneg.mpr hp)).trans
      (mul_le_mul_of_nonneg_right hpdiff (neg_nonneg.mpr (by exact_mod_cast hz.le)))

/-- Expected regret `ρ_β(n, T)` of any `β`-LT policy is non-negative when `0 ≤ p₂ ≤ p₁`. -/
theorem regret_nonneg {p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂) (hp : p₂ ≤ p₁)
    (lam₁ lam₂ : ℝ≥0) (β : ℝ) (n : ℕ) (T : ℝ≥0) :
    0 ≤ regret p₁ p₂ lam₁ lam₂ β n T := by
  rw [regret]
  exact integral_nonneg fun ω ↦ pathwise_regret_nonneg hp₂ hp β n ω.1 ω.2 T

/-- Expected regret `ρ_β(n, T)` is bounded above by `p₁ * Δ_β(n, T)` when `0 ≤ p₂ ≤ p₁`. -/
theorem regret_le_mul_expectedFinalAbsPos {p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂) (hp : p₂ ≤ p₁)
    (lam₁ lam₂ : ℝ≥0) (β : ℝ) (n : ℕ) (T : ℝ≥0) :
    regret p₁ p₂ lam₁ lam₂ β n T ≤ p₁ * expectedFinalAbsPos lam₁ lam₂ β n T := by
  rw [regret, expectedFinalAbsPos, ← integral_const_mul]
  have h1 := integrable_hindsight_sub_policyRevenue
    (isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂)
    (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂)
    (indepFun_canonicalTwoClass lam₁ lam₂) p₁ p₂ β n T
  have h2 := (integrable_abs_finalExtInv
    (isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂)
    (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂)
    (indepFun_canonicalTwoClass lam₁ lam₂) β T n).const_mul p₁
  exact integral_mono h1 h2 fun ω ↦ pathwise_regret_le_mul_abs hp₂ hp β n ω.1 ω.2 T

/-! ### 3. Time-Rescaling Invariance (`β = 1` Reduction) -/

private theorem ltStep_scale_general (c : ℝ≥0) (hc : 0 < c) (β : ℝ) (T : ℝ≥0)
    (st : ℕ × ℤ × ℕ × ℕ) (ev : ℝ≥0 × Bool) :
    ltStep (β / (c : ℝ)) (c * T) st (c * ev.1, ev.2) = ltStep β T st ev := by
  rcases st with ⟨p, z, a₁, a₂⟩
  rcases ev with ⟨u, b⟩
  dsimp only [ltStep]
  have hcR : (c : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hc).ne'
  have hmul : (β / (c : ℝ)) * (((c * T : ℝ≥0) : ℝ) - ((c * u : ℝ≥0) : ℝ)) =
      β * ((T : ℝ) - (u : ℝ)) := by
    push_cast
    field_simp [hcR]
  rw [hmul]

private theorem ltEvalList_scale_general {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {c : ℝ≥0} (hc : 0 < c) (β : ℝ) (z₀ : ℤ) (T : ℝ≥0) :
    ltEvalList (β / (c : ℝ)) (c * T) z₀
        (arrivalEvents (scaleMeasure μ₁ c) (scaleMeasure μ₂ c) (c * T)) =
      ltEvalList β T z₀ (arrivalEvents μ₁ μ₂ T) := by
  rw [arrivalEvents_scale hcfg hc T, ltEvalList, List.foldl_map]
  simp only [ltStep_scale_general c hc]
  rfl

private theorem hasLaw_scalePair_canonicalTwoClass (lam₁ lam₂ β : ℝ≥0) (hβ : 0 < β) :
    HasLaw (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ (scaleMeasure ω.1 β, scaleMeasure ω.2 β))
      (canonicalTwoClassMeasure (lam₁ / β) (lam₂ / β))
      (canonicalTwoClassMeasure lam₁ lam₂) := by
  have h1 : IsPoissonRandomMeasure (canonicalTwoClassMeasure lam₁ lam₂)
      (fun ω ↦ scaleMeasure ω.1 β) (((lam₁ / β : ℝ≥0) : ℝ≥0∞) • nnvolume) :=
    isPoissonRandomMeasure_scaleMeasure hβ (isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂)
  have h2 : IsPoissonRandomMeasure (canonicalTwoClassMeasure lam₁ lam₂)
      (fun ω ↦ scaleMeasure ω.2 β) (((lam₂ / β : ℝ≥0) : ℝ≥0∞) • nnvolume) :=
    isPoissonRandomMeasure_scaleMeasure hβ (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂)
  have hmul : Measurable (fun u : ℝ≥0 ↦ β * u) := measurable_const.mul measurable_id
  have hind : IndepFun (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ scaleMeasure ω.1 β)
      (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ scaleMeasure ω.2 β)
      (canonicalTwoClassMeasure lam₁ lam₂) :=
    (indepFun_canonicalTwoClass lam₁ lam₂).comp (Measure.measurable_map _ hmul)
      (Measure.measurable_map _ hmul)
  exact hasLaw_pair_canonicalTwoClass h1 h2 hind

private theorem integral_scalePair_canonicalTwoClass (lam₁ lam₂ c : ℝ≥0) (hc : 0 < c)
    (f : Measure ℝ≥0 × Measure ℝ≥0 → ℝ)
    (hf : AEStronglyMeasurable f (canonicalTwoClassMeasure (lam₁ / c) (lam₂ / c))) :
    ∫ ω, f (scaleMeasure ω.1 c, scaleMeasure ω.2 c) ∂canonicalTwoClassMeasure lam₁ lam₂ =
      ∫ ω, f ω ∂canonicalTwoClassMeasure (lam₁ / c) (lam₂ / c) := by
  have hlaw := hasLaw_scalePair_canonicalTwoClass lam₁ lam₂ c hc
  rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (hlaw.map_eq.symm ▸ hf)]

private theorem expectedFinalAbsPos_scale_aux (lam₁ lam₂ c : ℝ≥0) (hc : 0 < c) (β : ℝ)
    (z₀ : ℤ) (T : ℝ≥0) :
    expectedFinalAbsPos lam₁ lam₂ β z₀ T =
      expectedFinalAbsPos (lam₁ / c) (lam₂ / c) (β / (c : ℝ)) z₀ (c * T) := by
  have hae := aemeasurable_ltEvalList
    (isPoissonRandomMeasure_fst_canonicalTwoClass (lam₁ / c) (lam₂ / c))
    (isPoissonRandomMeasure_snd_canonicalTwoClass (lam₁ / c) (lam₂ / c))
    (indepFun_canonicalTwoClass (lam₁ / c) (lam₂ / c)) (β / (c : ℝ)) (c * T) z₀
  have hmeas : AEStronglyMeasurable (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
      |(finalExtInv (β / (c : ℝ)) ω.1 ω.2 (c * T) z₀ : ℝ)|)
      (canonicalTwoClassMeasure (lam₁ / c) (lam₂ / c)) :=
    (continuous_abs.measurable.comp (Measurable.of_discrete : Measurable (Int.cast : ℤ → ℝ)))
      |>.comp_aemeasurable (measurable_fst.comp measurable_snd |>.comp_aemeasurable hae)
      |>.aestronglyMeasurable
  rw [expectedFinalAbsPos, expectedFinalAbsPos,
    ← integral_scalePair_canonicalTwoClass lam₁ lam₂ c hc _ hmeas]
  refine integral_congr_ae ?_
  filter_upwards [ae_isSimpleDisjointConfig
    (isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂)
    (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂)
    (indepFun_canonicalTwoClass lam₁ lam₂)] with ω hcfg
  simp only [finalExtInv, ltEvalList_scale_general hcfg hc β z₀ T]

private theorem regret_scale_aux (p₁ p₂ : ℝ) (lam₁ lam₂ c : ℝ≥0) (hc : 0 < c) (β : ℝ)
    (n : ℕ) (T : ℝ≥0) :
    regret p₁ p₂ lam₁ lam₂ β n T =
      regret p₁ p₂ (lam₁ / c) (lam₂ / c) (β / (c : ℝ)) n (c * T) := by
  have hae := aemeasurable_ltEvalList
    (isPoissonRandomMeasure_fst_canonicalTwoClass (lam₁ / c) (lam₂ / c))
    (isPoissonRandomMeasure_snd_canonicalTwoClass (lam₁ / c) (lam₂ / c))
    (indepFun_canonicalTwoClass (lam₁ / c) (lam₂ / c)) (β / (c : ℝ)) (c * T) n
  have hmeas_pol : AEStronglyMeasurable (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
      policyRevenue p₁ p₂ (β / (c : ℝ)) n ω.1 ω.2 (c * T))
      (canonicalTwoClassMeasure (lam₁ / c) (lam₂ / c)) := by
    have hf : Measurable (fun st : ℕ × ℤ × ℕ × ℕ ↦ p₁ * (st.2.2.1 : ℝ) + p₂ * (st.2.2.2 : ℝ)) :=
      Measurable.of_discrete
    exact (hf.comp_aemeasurable hae).aestronglyMeasurable
  have hmeas_hind : AEStronglyMeasurable (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
      hindsightRevenue p₁ p₂ n ω.1 ω.2 (c * T))
      (canonicalTwoClassMeasure (lam₁ / c) (lam₂ / c)) := by
    have hf : Measurable (fun q : ℕ × ℕ ↦
        p₁ * (hindsightOffline n q.1 : ℝ) + p₂ * (hindsightOnline n q.1 q.2 : ℝ)) :=
      Measurable.of_discrete
    exact (hf.comp
      (((isPoissonRandomMeasure_fst_canonicalTwoClass (lam₁ / c) (lam₂ / c)).measurable_nat_count
        (c * T)).prodMk
      ((isPoissonRandomMeasure_snd_canonicalTwoClass (lam₁ / c) (lam₂ / c)).measurable_nat_count
        (c * T)))).aestronglyMeasurable
  have hmeas_diff : AEStronglyMeasurable (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
      hindsightRevenue p₁ p₂ n ω.1 ω.2 (c * T) -
        policyRevenue p₁ p₂ (β / (c : ℝ)) n ω.1 ω.2 (c * T))
      (canonicalTwoClassMeasure (lam₁ / c) (lam₂ / c)) :=
    hmeas_hind.sub hmeas_pol
  rw [regret, regret, ← integral_scalePair_canonicalTwoClass lam₁ lam₂ c hc _ hmeas_diff]
  refine integral_congr_ae ?_
  filter_upwards [ae_isSimpleDisjointConfig
    (isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂)
    (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂)
    (indepFun_canonicalTwoClass lam₁ lam₂)] with ω hcfg
  simp only [hindsightRevenue, policyRevenue, arrivalCount_scaleMeasure ω.1 hc T,
    arrivalCount_scaleMeasure ω.2 hc T, ltEvalList_scale_general hcfg hc β n T]

/-- Exact time-rescaling invariance of `expectedFinalAbsPos`: scaling time by `β > 0` reduces any
`β`-LT policy to the `1`-LT policy with arrival rates `(lam₁ / β, lam₂ / β)` and horizon
`β * T`. -/
theorem expectedFinalAbsPos_rescale (lam₁ lam₂ β : ℝ≥0) (hβ : 0 < β) (z₀ : ℤ) (T : ℝ≥0) :
    expectedFinalAbsPos lam₁ lam₂ β z₀ T =
      expectedFinalAbsPos (lam₁ / β) (lam₂ / β) 1 z₀ (β * T) := by
  have h := expectedFinalAbsPos_scale_aux lam₁ lam₂ β hβ (β : ℝ) z₀ T
  rwa [div_self (NNReal.coe_pos.mpr hβ).ne'] at h

/-- Exact time-rescaling invariance of expected regret `regret`. -/
theorem regret_rescale (p₁ p₂ : ℝ) (lam₁ lam₂ β : ℝ≥0) (hβ : 0 < β) (n : ℕ) (T : ℝ≥0) :
    regret p₁ p₂ lam₁ lam₂ β n T =
      regret p₁ p₂ (lam₁ / β) (lam₂ / β) 1 n (β * T) := by
  have h := regret_scale_aux p₁ p₂ lam₁ lam₂ β hβ (β : ℝ) n T
  rwa [div_self (NNReal.coe_pos.mpr hβ).ne'] at h

/-- General time-scaling invariance of `expectedFinalAbsPos`: scaling time by any `c > 0` sends
`(lam₁, lam₂, β, T)` to `(lam₁ / c, lam₂ / c, β / c, c * T)`. -/
theorem expectedFinalAbsPos_scale (lam₁ lam₂ c : ℝ≥0) (hc : 0 < c) (β : ℝ)
    (z₀ : ℤ) (T : ℝ≥0) :
    expectedFinalAbsPos lam₁ lam₂ β z₀ T =
      expectedFinalAbsPos (lam₁ / c) (lam₂ / c) (β / (c : ℝ)) z₀ (c * T) :=
  expectedFinalAbsPos_scale_aux lam₁ lam₂ c hc β z₀ T

/-- General time-scaling invariance of expected regret `regret`. -/
theorem regret_scale (p₁ p₂ : ℝ) (lam₁ lam₂ c : ℝ≥0) (hc : 0 < c) (β : ℝ)
    (n : ℕ) (T : ℝ≥0) :
    regret p₁ p₂ lam₁ lam₂ β n T =
      regret p₁ p₂ (lam₁ / c) (lam₂ / c) (β / (c : ℝ)) n (c * T) :=
  regret_scale_aux p₁ p₂ lam₁ lam₂ c hc β n T

/-! ### 4. Hindsight-Optimality Boundary Lemmas (`\ref{aboveHO}` & `\ref{belowHO}`) -/

private theorem prefix_length_le_total_arrivalCount {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {T : ℝ≥0} (pref suf : List (ℝ≥0 × Bool))
    (ev : ℝ≥0 × Bool) (heq : arrivalEvents μ₁ μ₂ T = pref ++ ev :: suf) :
    pref.length + 1 ≤ arrivalCount μ₁ ev.1 + arrivalCount μ₂ ev.1 := by
  have hev_mem : ev ∈ arrivalEvents μ₁ μ₂ T := by
    rw [heq]
    exact List.mem_append_right pref List.mem_cons_self
  have hevT : ev.1 ≤ T := ((mem_arrivalEvents_iff hcfg T ev).mp hev_mem).1.2
  have hp := pairwise_lt_arrivalEvents hcfg T
  rw [heq] at hp
  have hsub_all : List.Sublist (pref ++ [ev]) (arrivalEvents μ₁ μ₂ T) := by
    rw [heq]
    simp
  have hpred : ∀ x ∈ pref ++ [ev], decide (x.1 ≤ ev.1) = true := by
    intro x hx
    rw [decide_eq_true_eq]
    rcases List.mem_append.mp hx with hxp | hxe
    · exact ((List.pairwise_append.mp hp).2.2 x hxp ev List.mem_cons_self).le
    · rw [List.mem_singleton.mp hxe]
  have hsub_filt : List.Sublist (pref ++ [ev])
      ((arrivalEvents μ₁ μ₂ T).filter (fun x ↦ decide (x.1 ≤ ev.1))) := by
    have hf := hsub_all.filter (fun x : ℝ≥0 × Bool ↦ decide (x.1 ≤ ev.1))
    rwa [List.filter_eq_self.mpr hpred] at hf
  rw [filter_le_arrivalEvents hcfg hevT] at hsub_filt
  have hlen := hsub_filt.length_le
  rw [List.length_append, List.length_singleton, length_arrivalEvents] at hlen
  exact hlen

/-- Lemma `\ref{aboveHO}` (`hindsight_optimal_of_above_line`): if `n - (N₁(t) + N₂(t)) ≥ β * t`
for all remaining times `t ∈ [0, T]`, then the `β`-LT policy accepts every arriving customer and
achieves the hindsight-optimal revenue. -/
theorem hindsight_optimal_of_above_line {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) (p₁ p₂ β : ℝ) (n : ℕ) (T : ℝ≥0)
    (habove : ∀ t ≤ T,
      β * (t : ℝ) ≤ (n : ℝ) - ((arrivalCount μ₁ (T - t) : ℝ) + (arrivalCount μ₂ (T - t) : ℝ))) :
    policyRevenue p₁ p₂ β n μ₁ μ₂ T = hindsightRevenue p₁ p₂ n μ₁ μ₂ T := by
  have := hcfg.1
  have := hcfg.2.1
  have hpref : ∀ (pref suf : List (ℝ≥0 × Bool)),
      arrivalEvents μ₁ μ₂ T = pref ++ suf →
      let st := pref.foldl (ltStep β T) (n, (n : ℤ), 0, 0)
      st.1 = st.2.1.toNat ∧
        st.2.2.1 = (pref.filter (fun ev ↦ ev.2)).length ∧
        st.2.2.2 = (pref.filter (fun ev ↦ !ev.2)).length ∧
        st.2.1 = (n : ℤ) - pref.length := by
    intro pref
    induction pref using List.reverseRecOn with
    | nil =>
      intro suf _
      simp
    | append_singleton xs ev ih =>
      intro suf heq
      have heq' : arrivalEvents μ₁ μ₂ T = xs ++ ev :: suf := by
        simpa [List.append_assoc] using heq
      obtain ⟨hp, ha₁, ha₂, hz⟩ := ih (ev :: suf) heq'
      have hcnt := prefix_length_le_total_arrivalCount hcfg xs suf ev heq'
      have hev_mem : ev ∈ arrivalEvents μ₁ μ₂ T := by
        rw [heq']
        exact List.mem_append_right xs List.mem_cons_self
      have hevT : ev.1 ≤ T := ((mem_arrivalEvents_iff hcfg T ev).mp hev_mem).1.2
      have hbound := habove (T - ev.1) tsub_le_self
      have hTT : T - (T - ev.1) = ev.1 := tsub_tsub_cancel_of_le hevT
      have hcoeT : ((T - ev.1 : ℝ≥0) : ℝ) = (T : ℝ) - (ev.1 : ℝ) := NNReal.coe_sub hevT
      rw [hTT, hcoeT] at hbound
      have hcntR : (xs.length : ℝ) + 1 ≤
          (arrivalCount μ₁ ev.1 : ℝ) + (arrivalCount μ₂ ev.1 : ℝ) := by
        exact_mod_cast hcnt
      have hlen_le_n : xs.length + 1 ≤ n := by
        have h0 := habove 0 bot_le
        rw [tsub_zero, NNReal.coe_zero, mul_zero] at h0
        have hltR : (xs.length : ℝ) + 1 ≤ (n : ℝ) := by
          have : 0 ≤ (n : ℝ) - ((xs.length : ℝ) + 1) := by
            linarith [h0,
              show (arrivalCount μ₁ ev.1 : ℝ) + (arrivalCount μ₂ ev.1 : ℝ) ≤
                (arrivalCount μ₁ T : ℝ) + (arrivalCount μ₂ T : ℝ) from by
                have h1 := arrivalCount_mono (μ := μ₁) hevT
                have h2 := arrivalCount_mono (μ := μ₂) hevT
                have h1R : (arrivalCount μ₁ ev.1 : ℝ) ≤ (arrivalCount μ₁ T : ℝ) :=
                  Nat.cast_le.mpr h1
                have h2R : (arrivalCount μ₂ ev.1 : ℝ) ≤ (arrivalCount μ₂ T : ℝ) :=
                  Nat.cast_le.mpr h2
                linarith]
          linarith
        exact_mod_cast hltR
      dsimp only
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.filter_append, List.length_append, List.filter_append, List.length_append,
        List.length_append, List.length_singleton]
      generalize xs.foldl (ltStep β T) (n, (n : ℤ), 0, 0) = st at hp ha₁ ha₂ hz ⊢
      rcases st with ⟨p, z, a₁, a₂⟩
      dsimp only at hp ha₁ ha₂ hz
      have hp_pos : 0 < p := by omega
      have hz_ge : β * ((T : ℝ) - (ev.1 : ℝ)) ≤ (z : ℝ) := by
        have hzR : (z : ℝ) = (n : ℝ) - (xs.length : ℝ) := by
          rw [hz]
          push_cast
          ring
        linarith
      rcases ev with ⟨u, b⟩
      cases b
      · have hf1 : ([ (u, false) ].filter (fun x ↦ x.2)).length = 0 := by simp
        have hf2 : ([ (u, false) ].filter (fun x ↦ !x.2)).length = 1 := by simp
        rw [hf1, hf2, add_zero]
        dsimp only [ltStep]
        simp only [Bool.false_eq_true, ↓reduceIte, hp_pos, hz_ge, and_self]
        exact ⟨by omega, ha₁, by omega, by omega⟩
      · have hf1 : ([ (u, true) ].filter (fun x ↦ x.2)).length = 1 := by simp
        have hf2 : ([ (u, true) ].filter (fun x ↦ !x.2)).length = 0 := by simp
        rw [hf1, hf2, add_zero]
        dsimp only [ltStep]
        simp only [hp_pos, ↓reduceIte]
        exact ⟨by omega, by omega, ha₂, by omega⟩
  obtain ⟨_, ha₁, ha₂, _⟩ := hpref (arrivalEvents μ₁ μ₂ T) [] (List.append_nil _).symm
  rw [length_filter_offline_eq_arrivalCount] at ha₁
  rw [length_filter_online_eq_arrivalCount] at ha₂
  have hsum_le : arrivalCount μ₁ T + arrivalCount μ₂ T ≤ n := by
    have h0 := habove 0 (bot_le : (0 : ℝ≥0) ≤ T)
    rw [tsub_zero, NNReal.coe_zero, mul_zero] at h0
    have hltR : ((arrivalCount μ₁ T + arrivalCount μ₂ T : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hltR
  dsimp [policyRevenue, hindsightRevenue, ltEvalList]
  rw [ha₁, ha₂]
  have hho1 : hindsightOffline n (arrivalCount μ₁ T) = arrivalCount μ₁ T :=
    min_eq_right (by omega)
  have hho2 : hindsightOnline n (arrivalCount μ₁ T) (arrivalCount μ₂ T) = arrivalCount μ₂ T := by
    dsimp [hindsightOnline]
    omega
  rw [hho1, hho2]

private theorem prefix_offline_count_eq_of_online {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {T u : ℝ≥0}
    (pref suf : List (ℝ≥0 × Bool))
    (heq : arrivalEvents μ₁ μ₂ T = pref ++ (u, false) :: suf) :
    (pref.filter (fun x ↦ x.2)).length = arrivalCount μ₁ u := by
  have hev_mem : (u, false) ∈ arrivalEvents μ₁ μ₂ T := by
    rw [heq]
    exact List.mem_append_right pref List.mem_cons_self
  have hev_spec := (mem_arrivalEvents_iff hcfg T (u, false)).mp hev_mem
  have huT : u ≤ T := hev_spec.1.2
  have hmu2 : μ₂ {u} = 1 := hev_spec.2
  have hmu1 : μ₁ {u} = 0 := by
    rcases hcfg.2.2.2.2.2.2.2.2 u with h1 | h2
    · exact h1
    · rw [h2] at hmu2; exact absurd hmu2 zero_ne_one
  have hp := pairwise_lt_arrivalEvents hcfg T
  have hnd_all : (arrivalEvents μ₁ μ₂ T).Nodup :=
    hp.imp fun h ↦ Prod.ext_iff.not.mpr (not_and.mpr fun h1 _ ↦ h.ne h1)
  have hsub_pref : List.Sublist pref (arrivalEvents μ₁ μ₂ T) := by
    rw [heq]
    simp
  have hnd1 : (pref.filter (fun x ↦ x.2)).Nodup := (hnd_all.sublist hsub_pref).filter _
  have hnd2 : ((arrivalEvents μ₁ μ₂ u).filter (fun x ↦ x.2)).Nodup :=
    ((pairwise_lt_arrivalEvents hcfg u).imp fun h ↦
      Prod.ext_iff.not.mpr (not_and.mpr fun h1 _ ↦ h.ne h1)).filter _
  have hperm : List.Perm (pref.filter (fun x ↦ x.2))
      ((arrivalEvents μ₁ μ₂ u).filter (fun x ↦ x.2)) := by
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    rintro ⟨v, b⟩
    simp only [List.mem_filter, mem_arrivalEvents_iff hcfg]
    constructor
    · rintro ⟨hvp, rfl⟩
      have hv_all : (v, true) ∈ arrivalEvents μ₁ μ₂ T := hsub_pref.subset hvp
      have hv_spec := (mem_arrivalEvents_iff hcfg T (v, true)).mp hv_all
      have hv_lt : v < u := by
        rw [heq] at hp
        exact (List.pairwise_append.mp hp).2.2 (v, true) hvp (u, false) List.mem_cons_self
      exact ⟨⟨⟨hv_spec.1.1, hv_lt.le⟩, hv_spec.2⟩, rfl⟩
    · rintro ⟨⟨⟨hv0, hvu⟩, hv_mu1⟩, rfl⟩
      have hv_all : (v, true) ∈ arrivalEvents μ₁ μ₂ T :=
        (mem_arrivalEvents_iff hcfg T (v, true)).mpr ⟨⟨hv0, hvu.trans huT⟩, hv_mu1⟩
      have hv_ne : v ≠ u := by
        rintro rfl
        rw [hv_mu1] at hmu1
        exact one_ne_zero hmu1
      have hv_lt : v < u := lt_of_le_of_ne hvu hv_ne
      rw [heq, List.mem_append] at hv_all
      rcases hv_all with hvp | hvs
      · exact ⟨hvp, rfl⟩
      · exfalso
        rw [heq] at hp
        have hp_suf := (List.pairwise_append.mp hp).2.1
        rcases List.mem_cons.mp hvs with heq_ev | hvs'
        · exact hv_ne (congrArg Prod.fst heq_ev)
        · have hu_lt : u < v := (List.pairwise_cons.mp hp_suf).1 (v, true) hvs'
          exact lt_asymm hv_lt hu_lt
  rw [hperm.length_eq, length_filter_offline_eq_arrivalCount]

/-- Lemma `\ref{belowHO}` (`hindsight_optimal_of_below_line`): if `n - N₁(t) < β * t` for all
remaining times `t ∈ (0, T]`, then the `β`-LT policy rejects all online customers, accepts
`min n N₁(0)` offline customers, and achieves the hindsight-optimal revenue. -/
theorem hindsight_optimal_of_below_line {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) (p₁ p₂ β : ℝ) (n : ℕ) (T : ℝ≥0)
    (hbelow : ∀ t ∈ Set.Ioc 0 T,
      (n : ℝ) - (arrivalCount μ₁ (T - t) : ℝ) < β * (t : ℝ)) :
    policyRevenue p₁ p₂ β n μ₁ μ₂ T = hindsightRevenue p₁ p₂ n μ₁ μ₂ T := by
  have := hcfg.1
  have := hcfg.2.1
  rcases eq_or_ne T 0 with rfl | hT0
  · have hev : arrivalEvents μ₁ μ₂ 0 = [] := by
      by_contra hne
      obtain ⟨ev, rest, heq⟩ := List.exists_cons_of_ne_nil hne
      have hmem : ev ∈ arrivalEvents μ₁ μ₂ 0 := heq ▸ List.mem_cons_self
      have hIoc := ((mem_arrivalEvents_iff hcfg 0 ev).mp hmem).1
      exact absurd hIoc (by simp)
    dsimp [policyRevenue, hindsightRevenue, ltEvalList]
    rw [hev, arrivalCount_zero, arrivalCount_zero]
    simp [hindsightOffline, hindsightOnline]
  · have hTpos : 0 < T := pos_iff_ne_zero.mpr hT0
    have hβpos : 0 < β := by
      have hT_mem : T ∈ Set.Ioc 0 T := ⟨hTpos, le_rfl⟩
      have hlt := hbelow T hT_mem
      rw [tsub_self, arrivalCount_zero, Nat.cast_zero, sub_zero] at hlt
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hTR : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hTpos
      nlinarith
    have hinv_pos : 0 < 1 / (2 * β) := div_pos zero_lt_one (mul_pos two_pos hβpos)
    let t₀ : ℝ≥0 := min T ⟨1 / (2 * β), hinv_pos.le⟩
    have ht₀_pos : 0 < t₀ := lt_min hTpos hinv_pos
    have ht₀_le : t₀ ≤ T := min_le_left T _
    have hn_le_t₀ : n ≤ arrivalCount μ₁ (T - t₀) := by
      have hlt := hbelow t₀ ⟨ht₀_pos, ht₀_le⟩
      have hhalf : β * (t₀ : ℝ) ≤ 1 / 2 := by
        have ht₀_le' : (t₀ : ℝ) ≤ 1 / (2 * β) := min_le_right _ _
        calc
          β * (t₀ : ℝ) ≤ β * (1 / (2 * β)) := mul_le_mul_of_nonneg_left ht₀_le' hβpos.le
          _ = 1 / 2 := by field_simp [hβpos.ne']
      have hlt1 : (n : ℝ) - (arrivalCount μ₁ (T - t₀) : ℝ) < 1 := by linarith
      have hltZ : (n : ℤ) - (arrivalCount μ₁ (T - t₀) : ℤ) < 1 := by exact_mod_cast hlt1
      omega
    have hpref : ∀ (pref suf : List (ℝ≥0 × Bool)),
        arrivalEvents μ₁ μ₂ T = pref ++ suf →
        let st := pref.foldl (ltStep β T) (n, (n : ℤ), 0, 0)
        st.1 = st.2.1.toNat ∧
          st.2.2.2 = 0 ∧
          st.2.2.1 = min n (pref.filter (fun x ↦ x.2)).length ∧
          st.2.1 = (n : ℤ) - (pref.filter (fun x ↦ x.2)).length := by
      intro pref
      induction pref using List.reverseRecOn with
      | nil =>
        intro suf _
        simp
      | append_singleton xs ev ih =>
        intro suf heq
        have heq' : arrivalEvents μ₁ μ₂ T = xs ++ ev :: suf := by
          simpa [List.append_assoc] using heq
        obtain ⟨hp, ha₂, ha₁, hz⟩ := ih (ev :: suf) heq'
        dsimp only
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.filter_append, List.length_append]
        generalize xs.foldl (ltStep β T) (n, (n : ℤ), 0, 0) = st at hp ha₂ ha₁ hz ⊢
        rcases st with ⟨p, z, a₁, a₂⟩
        dsimp only at hp ha₂ ha₁ hz
        set m₁ := (xs.filter (fun x ↦ x.2)).length
        rcases ev with ⟨u, b⟩
        cases b
        · have hf1 : ([ (u, false) ].filter (fun x ↦ x.2)).length = 0 := by simp
          rw [hf1, add_zero]
          have hncond : ¬(0 < p ∧ β * ((T : ℝ) - (u : ℝ)) ≤ (z : ℝ)) := by
            rintro ⟨hp_pos, hle_z⟩
            have hm₁_lt : m₁ < n := by omega
            have hm₁_eq : m₁ = arrivalCount μ₁ u :=
              prefix_offline_count_eq_of_online hcfg xs suf heq'
            have hev_mem : (u, false) ∈ arrivalEvents μ₁ μ₂ T := by
              rw [heq']
              exact List.mem_append_right xs List.mem_cons_self
            have huT : u ≤ T := ((mem_arrivalEvents_iff hcfg T (u, false)).mp hev_mem).1.2
            rcases eq_or_lt_of_le huT with hu_eq | hu_lt
            · have hle_u : T - t₀ ≤ u := hu_eq ▸ (tsub_le_self : T - t₀ ≤ T)
              have hcnt_le : arrivalCount μ₁ (T - t₀) ≤ arrivalCount μ₁ u :=
                arrivalCount_mono hle_u
              omega
            · have ht_pos : 0 < T - u := tsub_pos_of_lt hu_lt
              have hbelow_u := hbelow (T - u) ⟨ht_pos, tsub_le_self⟩
              rw [tsub_tsub_cancel_of_le huT, NNReal.coe_sub huT] at hbelow_u
              have hzR : (z : ℝ) = (n : ℝ) - (arrivalCount μ₁ u : ℝ) := by
                rw [hz, hm₁_eq]
                push_cast
                ring
              linarith
          dsimp only [ltStep]
          simp only [Bool.false_eq_true, ↓reduceIte, hncond]
          exact ⟨hp, ha₂, ha₁, hz⟩
        · have hf1 : ([ (u, true) ].filter (fun x ↦ x.2)).length = 1 := by simp
          rw [hf1]
          dsimp only [ltStep]
          simp only [↓reduceIte]
          split_ifs with hp_pos
          · dsimp only
            have hp1 : p - 1 = (z - 1).toNat := by omega
            have ha1' : a₁ + 1 = min n (m₁ + 1) := by omega
            refine ⟨hp1, ha₂, ha1', by omega⟩
          · dsimp only
            have hp0' : (0 : ℕ) = (z - 1).toNat := by omega
            have ha1' : a₁ = min n (m₁ + 1) := by omega
            refine ⟨hp0', ha₂, ha1', by omega⟩
    obtain ⟨_, ha₂, ha₁, _⟩ := hpref (arrivalEvents μ₁ μ₂ T) [] (List.append_nil _).symm
    rw [length_filter_offline_eq_arrivalCount] at ha₁
    have hn_le_N₁ : n ≤ arrivalCount μ₁ T :=
      hn_le_t₀.trans (arrivalCount_mono tsub_le_self)
    dsimp [policyRevenue, hindsightRevenue, ltEvalList]
    rw [ha₁, ha₂]
    have hho1 : hindsightOffline n (arrivalCount μ₁ T) = n := min_eq_left hn_le_N₁
    have hho2 : hindsightOnline n (arrivalCount μ₁ T) (arrivalCount μ₂ T) = 0 := by
      dsimp [hindsightOnline]
      omega
    rw [hho1, hho2, min_eq_left hn_le_N₁]

end Papers.arxiv_2403_11443
