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

public import Papers.arxiv_2403_11443.CrossingTail
public import Papers.arxiv_2403_11443.MultiClassCoupling

import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Function.Floor

/-!
# Multi-Class Threshold Ordering, Policy Measurability, and Regret Integrability

Measurability of the multi-class `β`-LT policy (`aemeasurable_multiLTPolicy`), integrability of
`multiHindsightRevenue - multiPolicyRevenue` (`integrable_multiHindsight_sub_multiPolicyRevenue`),
and basic properties (`multiRegret_nonneg`, `multiRegret_zero_inventory`,
`multiRegret_zero_horizon`) for Section 3 of Banerjee, Erera, and Toriello (`arXiv:2403.11443v2`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.11443».strictMono_of_isValid`,
  `Papers.«arxiv-2403.11443».valid_threshold_twoClass_params`,
  `Papers.«arxiv-2403.11443».measurable_finsetSum_measure`.
- `Papers.«arxiv-2403.11443».aemeasurable_multiLTPolicy`,
  `Papers.«arxiv-2403.11443».integrable_multiHindsight_sub_multiPolicyRevenue`,
  `Papers.«arxiv-2403.11443».multiRegret_nonneg`,
  `Papers.«arxiv-2403.11443».multiRegret_zero_inventory`,
  `Papers.«arxiv-2403.11443».multiRegret_zero_horizon`.

## Source correspondence & errata

- `_main.tex` (`arXiv:2403.11443v2`, Section 3, lines 449–476).
- Uses the repaired upper threshold index `β_{K - 1}` (`β ⟨K - 2, _⟩`) from
  `Errata.erratum_line471_repaired`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2403_11443

/-! ### 1. Threshold Ordering and Basic Measure Helpers -/

/-- Valid multi-class thresholds `β : Fin (K - 1) → ℝ` are strictly increasing and positive. -/
theorem strictMono_of_isValid {K : ℕ} {lam : Fin K → ℝ≥0} (hlam : ∀ i, 0 < lam i)
    {β : Fin (K - 1) → ℝ} (hβ : IsValidMultiClassThresholds K (fun i ↦ (lam i : ℝ)) β) :
    StrictMono β ∧ ∀ r : Fin (K - 1), 0 < β r := by
  have hsucc : ∀ k : ℕ, (hk : k + 1 < K - 1) → β ⟨k, by omega⟩ < β ⟨k + 1, hk⟩ := fun k hk ↦
    (hβ ⟨k, by omega⟩).2.trans (hβ ⟨k + 1, hk⟩).1
  have hmono : StrictMono β := by
    intro a b hab
    have hgen : ∀ d : ℕ, ∀ (x : Fin (K - 1)) (hx : x.1 + d < K - 1),
        β x ≤ β ⟨x.1 + d, hx⟩ := fun d ↦ by
      induction d with
      | zero => intro x hx; simp
      | succ d ih => intro x hx; exact (ih x (by omega)).trans (hsucc (x.1 + d) hx).le
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
    have ha' : a.1 + (d + 1) < K - 1 := by omega
    rw [show b = ⟨a.1 + (d + 1), ha'⟩ from Fin.ext (by omega)]
    exact (hgen d a (by omega)).trans_lt (hsucc (a.1 + d) ha')
  refine ⟨hmono, fun r ↦ ?_⟩
  have hr : r.1 < K - 1 := r.isLt
  have hpos0 : (0 : ℝ) < ∑ i : Fin K, if (i : ℕ) ≤ r.1 then (lam i : ℝ) else 0 :=
    lt_of_lt_of_le (NNReal.coe_pos.mpr (hlam ⟨0, by omega⟩)) (by
      simpa using Finset.single_le_sum (f := fun i : Fin K ↦
        if (i : ℕ) ≤ r.1 then (lam i : ℝ) else 0) (fun i _ ↦ by split_ifs <;> positivity)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin K)))
  exact hpos0.trans (hβ r).1

/-- Extracting positive two-class arrival rates `(∑_{i ≤ r} λ_i, λ_{r+1})` bracketing `β r`. -/
theorem valid_threshold_twoClass_params {K : ℕ} (lam : Fin K → ℝ≥0)
    (hlam : ∀ i, 0 < lam i) {β : Fin (K - 1) → ℝ}
    (hβ : IsValidMultiClassThresholds K (fun i ↦ (lam i : ℝ)) β) (r : Fin (K - 1)) :
    let I : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ (i : ℕ) ≤ r.1
    let c : Fin K := ⟨r.1 + 1, by omega⟩
    let Λ : ℝ≥0 := ∑ i ∈ I, lam i
    0 < Λ ∧ 0 < lam c ∧ (Λ : ℝ) < β r ∧ β r < ((Λ + lam c : ℝ≥0) : ℝ) := by
  intro I c Λ
  have hr : r.1 < K - 1 := r.isLt
  have h0I : (⟨0, by omega⟩ : Fin K) ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (hlam ⟨0, by omega⟩)
    (Finset.single_le_sum (fun _ _ ↦ zero_le) h0I)
  have hc_not_I : c ∉ I := by simp [I, c]
  have hI_succ : I ∪ {c} = Finset.univ.filter fun i : Fin K ↦ (i : ℕ) ≤ r.1 + 1 := by
    ext i; simp only [I, c, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff]; omega
  have hsum1 : (Λ : ℝ) = ∑ i : Fin K, if (i : ℕ) ≤ r.1 then (lam i : ℝ) else 0 := by
    simp only [Λ, I, NNReal.coe_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have hsum2 : ((Λ + lam c : ℝ≥0) : ℝ) =
      ∑ i : Fin K, if (i : ℕ) ≤ r.1 + 1 then (lam i : ℝ) else 0 := by
    have hsum_nn : Λ + lam c =
        ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ r.1 + 1), lam i := by
      dsimp only [Λ]
      rw [← hI_succ, Finset.sum_union (Finset.disjoint_singleton_right.mpr hc_not_I),
        Finset.sum_singleton]
    rw [hsum_nn, NNReal.coe_sum, Finset.sum_filter]
  obtain ⟨h1, h2⟩ := hβ r
  exact ⟨hΛ_pos, hlam c, hsum1 ▸ h1, hsum2 ▸ h2⟩

/-- Almost-everywhere quantification over a finite `Finset` of indices. -/
theorem ae_finset_forall_multi {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {p : ι → Ω → Prop} (hp : ∀ i ∈ s, ∀ᵐ ω ∂P, p i ω) :
    ∀ᵐ ω ∂P, ∀ i ∈ s, p i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    filter_upwards [hp a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)] with ω ha hs i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact ha
    · exact hs i hi'

/-- Measurability of finite coordinate superpositions `ω ↦ ∑ i ∈ I, ω i` on `Fin K → Measure ℝ≥0`.
-/
theorem measurable_finsetSum_measure {K : ℕ} (I : Finset (Fin K)) :
    Measurable fun ω : Fin K → Measure ℝ≥0 ↦ ∑ i ∈ I, ω i := by
  refine Measure.measurable_measure.mpr fun s hs ↦ ?_
  have hsum : (fun ω : Fin K → Measure ℝ≥0 ↦ (∑ i ∈ I, ω i) s) =
      fun ω ↦ ∑ i ∈ I, ω i s := by
    ext ω; classical
    induction I using Finset.induction_on with
    | empty => simp
    | insert a t hat ih => simp [Finset.sum_insert hat, ih]
  rw [hsum]
  exact Finset.measurable_sum I fun i _ ↦ (Measure.measurable_coe hs).comp (measurable_pi_apply i)

/-! ### 2. Measurability of `multiLtEvalList` and `multiLTPolicy` -/

private theorem measurable_multiLtStep {K : ℕ} (T U : ℝ≥0) (preCut cut : ℕ) (β_cut : ℝ) :
    Measurable (fun p : (ℕ × ℤ × (Fin K → ℕ)) × (ℝ≥0 × Fin K) ↦
      multiLtStep T U preCut cut β_cut p.1 p.2) := by
  let upd : (ℕ × ℤ × (Fin K → ℕ)) × (ℝ≥0 × Fin K) → Fin K → ℕ :=
    fun p ↦ Function.update p.1.2.2 p.2.2 (p.1.2.2 p.2.2 + 1)
  have hupd_eq : upd = fun p i ↦ p.1.2.2 i + if i = p.2.2 then 1 else 0 := by
    ext p i; dsimp only [upd]; rw [Function.update_apply]
    by_cases h : i = p.2.2 <;> simp [h]
  have hupd : Measurable upd := by
    rw [hupd_eq]
    refine measurable_pi_iff.mpr fun i ↦ ?_
    exact ((measurable_pi_apply i).comp measurable_fst.snd.snd).add
      ((Measurable.of_discrete (f := fun c : Fin K ↦ if i = c then (1 : ℕ) else 0)).comp
        measurable_snd.snd)
  have hp1_sub : Measurable (fun p : (ℕ × ℤ × (Fin K → ℕ)) × (ℝ≥0 × Fin K) ↦ p.1.1 - 1) :=
    (Measurable.of_discrete (f := fun n : ℕ ↦ n - 1)).comp measurable_fst.fst
  have hz_sub : Measurable (fun p : (ℕ × ℤ × (Fin K → ℕ)) × (ℝ≥0 × Fin K) ↦ p.1.2.1 - 1) :=
    (Measurable.of_discrete (f := fun z : ℤ ↦ z - 1)).comp measurable_fst.snd.fst
  have hacc : Measurable (fun p : (ℕ × ℤ × (Fin K → ℕ)) × (ℝ≥0 × Fin K) ↦
      (p.1.1 - 1, p.1.2.1 - 1, upd p)) := hp1_sub.prodMk (hz_sub.prodMk hupd)
  have hdrop : Measurable (fun p : (ℕ × ℤ × (Fin K → ℕ)) × (ℝ≥0 × Fin K) ↦
      ((0 : ℕ), p.1.2.1 - 1, p.1.2.2)) :=
    measurable_const.prodMk (hz_sub.prodMk measurable_fst.snd.snd)
  have hp_pos : MeasurableSet {p : (ℕ × ℤ × (Fin K → ℕ)) × (ℝ≥0 × Fin K) | 0 < p.1.1} :=
    measurableSet_lt measurable_const measurable_fst.fst
  have hbranch1 : Measurable (fun p : (ℕ × ℤ × (Fin K → ℕ)) × (ℝ≥0 × Fin K) ↦
      if 0 < p.1.1 then (p.1.1 - 1, p.1.2.1 - 1, upd p) else (0, p.1.2.1 - 1, p.1.2.2)) :=
    Measurable.ite hp_pos hacc hdrop
  have hmU : MeasurableSet {p : (ℕ × ℤ × (Fin K → ℕ)) × (ℝ≥0 × Fin K) | p.2.1 ≤ U} :=
    measurableSet_le measurable_snd.fst measurable_const
  have hmPre :
      MeasurableSet {p : (ℕ × ℤ × (Fin K → ℕ)) × (ℝ≥0 × Fin K) | (p.2.2 : ℕ) ≤ preCut} :=
    (MeasurableSet.of_discrete (s := {c : Fin K | (c : ℕ) ≤ preCut})).preimage measurable_snd.snd
  have hmCut :
      MeasurableSet {p : (ℕ × ℤ × (Fin K → ℕ)) × (ℝ≥0 × Fin K) | (p.2.2 : ℕ) ≤ cut} :=
    (MeasurableSet.of_discrete (s := {c : Fin K | (c : ℕ) ≤ cut})).preimage measurable_snd.snd
  have hmCut1 : MeasurableSet
      {p : (ℕ × ℤ × (Fin K → ℕ)) × (ℝ≥0 × Fin K) | (p.2.2 : ℕ) = cut + 1} :=
    (MeasurableSet.of_discrete (s := {c : Fin K | (c : ℕ) = cut + 1})).preimage
      measurable_snd.snd
  have hf1 : Measurable (fun p : (ℕ × ℤ × (Fin K → ℕ)) × (ℝ≥0 × Fin K) ↦
      β_cut * ((T : ℝ) - (p.2.1 : ℝ))) :=
    measurable_const.mul (measurable_const.sub
      (NNReal.continuous_coe.measurable.comp measurable_snd.fst))
  have hf2 : Measurable (fun p : (ℕ × ℤ × (Fin K → ℕ)) × (ℝ≥0 × Fin K) ↦ (p.1.2.1 : ℝ)) :=
    Measurable.of_discrete.comp measurable_fst.snd.fst
  have hmCond : MeasurableSet {p : (ℕ × ℤ × (Fin K → ℕ)) × (ℝ≥0 × Fin K) |
      0 < p.1.1 ∧ β_cut * ((T : ℝ) - (p.2.1 : ℝ)) ≤ (p.1.2.1 : ℝ)} :=
    hp_pos.inter (measurableSet_le hf1 hf2)
  have hstep_eq : (fun p : (ℕ × ℤ × (Fin K → ℕ)) × (ℝ≥0 × Fin K) ↦
      multiLtStep T U preCut cut β_cut p.1 p.2) = fun p ↦
      if p.2.1 ≤ U then
        if (p.2.2 : ℕ) ≤ preCut then
          if 0 < p.1.1 then (p.1.1 - 1, p.1.2.1 - 1, upd p) else (0, p.1.2.1 - 1, p.1.2.2)
        else p.1
      else if (p.2.2 : ℕ) ≤ cut then
        if 0 < p.1.1 then (p.1.1 - 1, p.1.2.1 - 1, upd p) else (0, p.1.2.1 - 1, p.1.2.2)
      else if (p.2.2 : ℕ) = cut + 1 then
        if 0 < p.1.1 ∧ β_cut * ((T : ℝ) - (p.2.1 : ℝ)) ≤ (p.1.2.1 : ℝ) then
          (p.1.1 - 1, p.1.2.1 - 1, upd p)
        else p.1
      else p.1 := by
    funext p; rw [multiLtStep_def]
  rw [hstep_eq]
  exact Measurable.ite hmU (Measurable.ite hmPre hbranch1 measurable_fst)
    (Measurable.ite hmCut hbranch1 (Measurable.ite hmCut1
      (Measurable.ite hmCond hacc measurable_fst) measurable_fst))

private def multiPairs {K : ℕ} (cnt : Fin K → ℕ) : List (Fin K × ℕ) :=
  (List.finRange K).flatMap fun c ↦ (List.range (cnt c)).map (c, ·)

private noncomputable def rawMultiEvent {K : ℕ} (μ : Fin K → Measure ℝ≥0)
    (pr : Fin K × ℕ) : ℝ≥0 × Fin K :=
  (((μ pr.1).occurrenceTime pr.2).toNNReal, pr.1)

private theorem measurable_rawMultiEvent {K : ℕ} (pr : Fin K × ℕ) :
    Measurable (fun μ : Fin K → Measure ℝ≥0 ↦ rawMultiEvent μ pr) :=
  ((Measure.measurable_occurrenceTime pr.2).comp (measurable_pi_apply pr.1)).ennreal_toNNReal.prodMk
    measurable_const

private theorem measurable_foldl_list {Ω α S : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace S] (step : S → α → S) (hstep : Measurable fun p : S × α ↦ step p.1 p.2)
    (L : List (Ω → α)) (hL : ∀ f ∈ L, Measurable f)
    (init : Ω → S) (hinit : Measurable init) :
    Measurable fun ω ↦ L.foldl (fun st f ↦ step st (f ω)) (init ω) := by
  induction L generalizing init with
  | nil => exact hinit
  | cons f rest ih =>
    exact ih (fun x hx ↦ hL x (List.mem_cons_of_mem f hx)) _
      (hstep.comp (hinit.prodMk (hL f List.mem_cons_self)))

private noncomputable def evalMultiPerm' {K : ℕ} (T U : ℝ≥0) (preCut cut : ℕ) (β_cut : ℝ)
    (z₀ : ℤ) (cnt : Fin K → ℕ) (σ : Equiv.Perm (Fin (multiPairs cnt).length))
    (μ : Fin K → Measure ℝ≥0) : ℕ × ℤ × (Fin K → ℕ) :=
  ((List.finRange (multiPairs cnt).length).map
      (fun i ↦ rawMultiEvent μ (multiPairs cnt)[(σ i).1])).foldl
    (multiLtStep T U preCut cut β_cut) (z₀.toNat, z₀, fun _ ↦ 0)

private theorem measurable_evalMultiPerm' {K : ℕ} (T U : ℝ≥0) (preCut cut : ℕ) (β_cut : ℝ)
    (z₀ : ℤ) (cnt : Fin K → ℕ) (σ : Equiv.Perm (Fin (multiPairs cnt).length)) :
    Measurable (evalMultiPerm' T U preCut cut β_cut z₀ cnt σ) := by
  have heq : evalMultiPerm' T U preCut cut β_cut z₀ cnt σ = fun μ ↦
      ((List.finRange (multiPairs cnt).length).map fun i (ν : Fin K → Measure ℝ≥0) ↦
        rawMultiEvent ν (multiPairs cnt)[(σ i).1]).foldl
          (fun st f ↦ multiLtStep T U preCut cut β_cut st (f μ)) (z₀.toNat, z₀, fun _ ↦ 0) := by
    funext μ; simp [evalMultiPerm', List.foldl_map]
  rw [heq]
  refine measurable_foldl_list _ (measurable_multiLtStep T U preCut cut β_cut) _ ?_ _
    measurable_const
  intro f hf; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
  exact measurable_rawMultiEvent _

private theorem exists_sorted_perm' {N : ℕ} (f : Fin N → ℝ≥0) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i j : Fin N, i ≤ j → f (σ i) ≤ f (σ j) := by
  let idxList : List (Fin N) := (List.finRange N).mergeSort (fun i j ↦ decide (f i ≤ f j))
  have hperm : List.Perm idxList (List.finRange N) := List.mergeSort_perm _ _
  have hnd : idxList.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange N)
  let σfun : Fin N → Fin N := fun k ↦ idxList[k.1]'(by simp [idxList])
  have hinj : Function.Injective σfun :=
    fun i j hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  let σ := Equiv.ofBijective σfun ((Fintype.bijective_iff_injective_and_card σfun).mpr ⟨hinj, rfl⟩)
  refine ⟨σ, fun i j hij ↦ ?_⟩
  have hpw : idxList.Pairwise (fun a b ↦ f a ≤ f b) := by
    simpa [idxList] using List.pairwise_mergeSort
      (le := fun a b : Fin N ↦ decide (f a ≤ f b))
      (fun _ _ _ ↦ by simp only [decide_eq_true_eq]; exact le_trans)
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (f a) (f b))
      (List.finRange N)
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp hpw) i.1 j.1 (by simp [idxList]) (by simp [idxList]) hlt

private theorem evalMultiPerm'_eq_multiLtEvalList {K : ℕ} {μ : Fin K → Measure ℝ≥0}
    (hcfg : IsSimpleMultiClassConfig K μ) (T U : ℝ≥0) (preCut cut : ℕ) (β_cut : ℝ) (z₀ : ℤ)
    (σ : Equiv.Perm (Fin (multiPairs fun c ↦ arrivalCount (μ c) T).length))
    (hsort : ∀ i j : Fin (multiPairs fun c ↦ arrivalCount (μ c) T).length, i ≤ j →
      (rawMultiEvent μ (multiPairs fun c ↦ arrivalCount (μ c) T)[(σ i).1]).1 ≤
      (rawMultiEvent μ (multiPairs fun c ↦ arrivalCount (μ c) T)[(σ j).1]).1) :
    evalMultiPerm' T U preCut cut β_cut z₀ (fun c ↦ arrivalCount (μ c) T) σ μ =
      multiLtEvalList T U preCut cut β_cut z₀ (multiArrivalEvents K μ T) := by
  let cnt : Fin K → ℕ := fun c ↦ arrivalCount (μ c) T
  let N := (multiPairs cnt).length
  let v : Fin N → ℝ≥0 × Fin K := fun k ↦ rawMultiEvent μ (multiPairs cnt)[k.1]
  rw [evalMultiPerm', multiLtEvalList_def]; congr 1
  have hflat : (multiPairs cnt).map (rawMultiEvent μ) =
      (List.finRange K).flatMap fun c ↦ classEvents (μ c) c T := by
    rw [multiPairs, List.map_flatMap]
    induction List.finRange K with
    | nil => rfl
    | cons c cs _ =>
      simp only [List.flatMap_cons, classEvents_def, List.map_map]
      rfl
  have hofFn : (List.finRange N).map v = (multiPairs cnt).map (rawMultiEvent μ) := by
    have hmap : (List.finRange N).map (fun i : Fin N ↦ (multiPairs cnt)[i.1]) = multiPairs cnt :=
      List.ext_getElem (by simp [N]) fun i hi1 hi2 ↦ by simp
    calc
      (List.finRange N).map v = ((List.finRange N).map fun i : Fin N ↦ (multiPairs cnt)[i.1]).map
          (rawMultiEvent μ) := by rw [List.map_map]; rfl
      _ = (multiPairs cnt).map (rawMultiEvent μ) := by rw [hmap]
  have hperm_fin : List.Perm ((List.finRange N).map σ) (List.finRange N) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map σ.injective)
      (List.nodup_finRange _)).mpr fun i ↦
      ⟨fun _ ↦ List.mem_finRange i,
        fun _ ↦ List.mem_map.mpr ⟨σ.symm i, List.mem_finRange _, σ.apply_symm_apply i⟩⟩
  have hperm : List.Perm ((List.finRange N).map (fun i ↦ rawMultiEvent μ (multiPairs cnt)[(σ i).1]))
      (multiArrivalEvents K μ T) := by
    have h1 : List.Perm ((List.finRange N).map fun i ↦ v (σ i)) ((List.finRange N).map v) := by
      simpa [List.map_map, Function.comp_def] using hperm_fin.map v
    exact h1.trans (by
      rw [hofFn, hflat, multiArrivalEvents_def]
      exact (List.mergeSort_perm _ _).symm)
  have hp1 : ((List.finRange N).map fun i ↦ rawMultiEvent μ (multiPairs cnt)[(σ i).1]).Pairwise
      (fun a b ↦ a.1 ≤ b.1) := by
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa using hsort ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (Nat.le_of_lt hij)
  have hp2 := pairwise_lt_multiArrivalEvents hcfg T
  have hnd : ((List.finRange N).map fun i ↦ rawMultiEvent μ (multiPairs cnt)[(σ i).1]).Pairwise
      (fun a b ↦ a.1 ≠ b.1) :=
    (hperm.pairwise_iff (fun {_ _} h ↦ h.symm)).mpr (hp2.imp fun h ↦ h.ne)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ False.elim (lt_asymm h1 h2))
    ((hp1.and hnd).imp fun hab ↦ lt_of_le_of_ne hab.1 hab.2) hp2

private noncomputable def evalMultiPermList {K : ℕ} (T U : ℝ≥0) (preCut cut : ℕ) (β_cut : ℝ)
    (z₀ : ℤ) (cnt : Fin K → ℕ) :
    List (Equiv.Perm (Fin (multiPairs cnt).length)) → (Fin K → Measure ℝ≥0) → ℕ × ℤ × (Fin K → ℕ)
  | [], _ => (0, 0, fun _ ↦ 0)
  | σ :: rest, μ =>
    if ∀ i j : Fin (multiPairs cnt).length, i ≤ j →
        (rawMultiEvent μ (multiPairs cnt)[(σ i).1]).1 ≤
        (rawMultiEvent μ (multiPairs cnt)[(σ j).1]).1 then
      evalMultiPerm' T U preCut cut β_cut z₀ cnt σ μ
    else evalMultiPermList T U preCut cut β_cut z₀ cnt rest μ

private theorem measurable_evalMultiPermList {K : ℕ} (T U : ℝ≥0) (preCut cut : ℕ) (β_cut : ℝ)
    (z₀ : ℤ) (cnt : Fin K → ℕ) (L : List (Equiv.Perm (Fin (multiPairs cnt).length))) :
    Measurable (evalMultiPermList T U preCut cut β_cut z₀ cnt L) := by
  induction L with
  | nil => simp [evalMultiPermList]
  | cons σ rest ih =>
    simp only [evalMultiPermList]
    have hcond : MeasurableSet {μ : Fin K → Measure ℝ≥0 |
        ∀ i j : Fin (multiPairs cnt).length, i ≤ j →
          (rawMultiEvent μ (multiPairs cnt)[(σ i).1]).1 ≤
          (rawMultiEvent μ (multiPairs cnt)[(σ j).1]).1} := by
      have hset : {μ : Fin K → Measure ℝ≥0 |
          ∀ i j : Fin (multiPairs cnt).length, i ≤ j →
            (rawMultiEvent μ (multiPairs cnt)[(σ i).1]).1 ≤
            (rawMultiEvent μ (multiPairs cnt)[(σ j).1]).1} =
          ⋂ (i : Fin (multiPairs cnt).length) (j : Fin (multiPairs cnt).length),
            if i ≤ j then {μ | (rawMultiEvent μ (multiPairs cnt)[(σ i).1]).1 ≤
              (rawMultiEvent μ (multiPairs cnt)[(σ j).1]).1} else Set.univ := by
        ext μ; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        refine forall₂_congr fun i j ↦ ?_; split_ifs with hij <;> simp [hij]
      rw [hset]
      refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
      split_ifs
      · exact measurableSet_le (measurable_rawMultiEvent _).fst (measurable_rawMultiEvent _).fst
      · exact MeasurableSet.univ
    exact Measurable.ite hcond (measurable_evalMultiPerm' T U preCut cut β_cut z₀ cnt σ) ih

private theorem evalMultiPermList_spec {K : ℕ} (T U : ℝ≥0) (preCut cut : ℕ) (β_cut : ℝ)
    (z₀ : ℤ) (cnt : Fin K → ℕ) (L : List (Equiv.Perm (Fin (multiPairs cnt).length)))
    (μ : Fin K → Measure ℝ≥0)
    (hex : ∃ σ ∈ L, ∀ i j : Fin (multiPairs cnt).length, i ≤ j →
      (rawMultiEvent μ (multiPairs cnt)[(σ i).1]).1 ≤
      (rawMultiEvent μ (multiPairs cnt)[(σ j).1]).1) :
    ∃ σ ∈ L,
      (∀ i j : Fin (multiPairs cnt).length, i ≤ j →
        (rawMultiEvent μ (multiPairs cnt)[(σ i).1]).1 ≤
        (rawMultiEvent μ (multiPairs cnt)[(σ j).1]).1) ∧
      evalMultiPermList T U preCut cut β_cut z₀ cnt L μ =
        evalMultiPerm' T U preCut cut β_cut z₀ cnt σ μ := by
  induction L with
  | nil => simp at hex
  | cons σ rest ih =>
    simp only [evalMultiPermList]
    split_ifs with hσ
    · exact ⟨σ, List.mem_cons_self, hσ, rfl⟩
    · obtain ⟨σ', hmem, hsort, heq⟩ := ih (by
        rcases hex with ⟨τ, hmemτ, hsortτ⟩
        rcases List.mem_cons.mp hmemτ with rfl | hmemτ
        · exact absurd hsortτ hσ
        · exact ⟨τ, hmemτ, hsortτ⟩)
      exact ⟨σ', List.mem_cons_of_mem σ hmem, hsort, heq⟩

private theorem aemeasurable_multiLtEvalList {K : ℕ} (lam : Fin K → ℝ≥0) (T U : ℝ≥0)
    (preCut cut : ℕ) (β_cut : ℝ) (z₀ : ℤ) :
    AEMeasurable (fun ω ↦ multiLtEvalList T U preCut cut β_cut z₀ (multiArrivalEvents K ω T))
      (canonicalMultiClassMeasure K lam) := by
  let approx : (Fin K → Measure ℝ≥0) → ℕ × ℤ × (Fin K → ℕ) := fun ω ↦
    let cnt := fun c ↦ arrivalCount (ω c) T
    evalMultiPermList T U preCut cut β_cut z₀ cnt
      (Finset.univ : Finset (Equiv.Perm (Fin (multiPairs cnt).length))).toList ω
  have hmeas : Measurable approx := by
    intro s hs
    have hpre : approx ⁻¹' s = ⋃ (cnt : Fin K → ℕ),
        (⋂ c : Fin K, {ω : Fin K → Measure ℝ≥0 | arrivalCount (ω c) T = cnt c}) ∩
          {ω | evalMultiPermList T U preCut cut β_cut z₀ cnt
            (Finset.univ : Finset (Equiv.Perm (Fin (multiPairs cnt).length))).toList ω ∈ s} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq, approx]
      exact ⟨fun h ↦ ⟨fun c ↦ arrivalCount (ω c) T, fun _ ↦ rfl, h⟩,
        fun ⟨cnt, hcnt, h⟩ ↦ by rwa [show (fun c ↦ arrivalCount (ω c) T) = cnt from funext hcnt]⟩
    rw [hpre]
    refine MeasurableSet.iUnion fun cnt ↦ ?_
    refine (MeasurableSet.iInter fun c ↦ ?_).inter
      ((measurable_evalMultiPermList T U preCut cut β_cut z₀ cnt _) hs)
    exact measurableSet_eq.preimage ((measurable_arrivalCount_at' T).comp (measurable_pi_apply c))
  refine ⟨approx, hmeas, ?_⟩
  filter_upwards [ae_isSimpleMultiClassConfig K lam] with ω hcfg
  set cnt : Fin K → ℕ := fun c ↦ arrivalCount (ω c) T
  obtain ⟨σ₀, hσ₀⟩ := exists_sorted_perm'
    (fun i : Fin (multiPairs cnt).length ↦ (rawMultiEvent ω (multiPairs cnt)[i.1]).1)
  obtain ⟨σ, _, hsort, heq⟩ := evalMultiPermList_spec T U preCut cut β_cut z₀ cnt
    (Finset.univ : Finset (Equiv.Perm (Fin (multiPairs cnt).length))).toList ω
    ⟨σ₀, Finset.mem_toList.mpr (Finset.mem_univ _), hσ₀⟩
  dsimp only [approx]; rw [heq]
  exact (evalMultiPerm'_eq_multiLtEvalList hcfg T U preCut cut β_cut z₀ σ hsort).symm

private theorem measurableSet_coneUpperPreSet_preimage {K : ℕ} (k : ℕ) (hkK : k + 1 < K)
    (β_lo β_hi : ℝ) (n : ℕ) (T : ℝ≥0) :
    MeasurableSet {ω : Fin K → Measure ℝ≥0 |
      (prefixMeasure k ω, ω ⟨k + 1, hkK⟩) ∈
        ⋃ m ∈ Finset.Icc 1 n, coneUpperPreSet β_lo β_hi n T m} := by
  have hpair : Measurable fun ω : Fin K → Measure ℝ≥0 ↦ (prefixMeasure k ω, ω ⟨k + 1, hkK⟩) := by
    simp_rw [prefixMeasure_def]
    exact (measurable_finsetSum_measure
      (Finset.univ.filter fun i : Fin K ↦ (i : ℕ) ≤ k)).prodMk
      (measurable_pi_apply (⟨k + 1, hkK⟩ : Fin K))
  exact (Finset.measurableSet_biUnion (Finset.Icc 1 n) fun m _ ↦
    measurableSet_coneUpperPreSet β_lo β_hi n T m).preimage hpair

/-- Almost-everywhere measurability of `multiLTPolicy K β n · T` under
`canonicalMultiClassMeasure K lam` whenever `2 < K`, `lam > 0`, and `β` satisfies
`IsValidMultiClassThresholds`. -/
theorem aemeasurable_multiLTPolicy {K : ℕ} (hK : 2 < K) {lam : Fin K → ℝ≥0}
    (hlam : ∀ i, 0 < lam i) {β : Fin (K - 1) → ℝ}
    (hβ : IsValidMultiClassThresholds K (fun i ↦ (lam i : ℝ)) β) (n : ℕ) (T : ℝ≥0) :
    AEMeasurable (fun ω ↦ multiLTPolicy K β n ω T) (canonicalMultiClassMeasure K lam) := by
  let P := canonicalMultiClassMeasure K lam
  by_cases hlow : (n : ℝ) < β ⟨0, by omega⟩ * (T : ℝ)
  · have heq : (fun ω ↦ multiLTPolicy K β n ω T) = fun ω ↦
        multiLtEvalList T 0 0 0 (β ⟨0, by omega⟩) n (multiArrivalEvents K ω T) := by
      funext ω; rw [multiLTPolicy_def, multiRegimeParams_def]; simp [hK, hlow]
    rw [heq]; exact aemeasurable_multiLtEvalList lam T 0 0 0 (β ⟨0, by omega⟩) n
  · by_cases hhigh : β ⟨K - 2, by omega⟩ * (T : ℝ) < (n : ℝ)
    · have heq : (fun ω ↦ multiLTPolicy K β n ω T) = fun ω ↦
          multiLtEvalList T 0 (K - 2) (K - 2) (β ⟨K - 2, by omega⟩) n
            (multiArrivalEvents K ω T) := by
        funext ω; rw [multiLTPolicy_def, multiRegimeParams_def]; simp [hK, hlow, hhigh]
      rw [heq]; exact aemeasurable_multiLtEvalList lam T 0 (K - 2) (K - 2) (β ⟨K - 2, by omega⟩) n
    · let j : Fin (K - 2) := match ((List.finRange (K - 2)).find?
          (fun r ↦ decide ((n : ℝ) ≤ β ⟨r.1 + 1, by omega⟩ * (T : ℝ)))) with
        | some r => r | none => ⟨K - 3, by omega⟩
      let k := j.1 + 1
      let β_lo := β ⟨j.1, by omega⟩
      let β_hi := β ⟨j.1 + 1, by omega⟩
      obtain ⟨hmono, hβ_pos⟩ := strictMono_of_isValid hlam hβ
      have hβ_lo_pos : 0 < β_lo := hβ_pos ⟨j.1, by omega⟩
      have hβ_lt : β_lo < β_hi := hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
      obtain ⟨hlo_le, hhi_le⟩ := multiRegimeParams_cone_bounds hK hlow hhigh
      by_cases hIoo : β_lo * (T : ℝ) < (n : ℝ) ∧ (n : ℝ) < β_hi * (T : ℝ)
      · have hT_pos : 0 < T := NNReal.coe_pos.mp (by nlinarith [lt_trans hβ_lo_pos hβ_lt])
        let E : Set (Fin K → Measure ℝ≥0) := {ω | (prefixMeasure k ω, ω ⟨k + 1, by omega⟩) ∈
          ⋃ m ∈ Finset.Icc 1 n, coneUpperPreSet β_lo β_hi n T m}
        have hE_meas : MeasurableSet E :=
          measurableSet_coneUpperPreSet_preimage k (by omega) β_lo β_hi n T
        have hae_hi := aemeasurable_multiLtEvalList lam T 0 k k β_hi n
        have hae_lo := aemeasurable_multiLtEvalList lam T 0 (k - 1) (k - 1) β_lo n
        have hae_na : ∀ᵐ ω ∂P, ∀ m ∈ Finset.Icc 1 n,
            ω ⟨k + 1, by omega⟩ {hitGridElapsed β_hi T m} = 0 :=
          ae_finset_forall_multi _ fun m _ ↦ ae_singleton_zero
            (isPoissonRandomMeasure_coord_canonicalMultiClass K lam ⟨k + 1, by omega⟩) _
        classical
        refine ⟨fun ω ↦ if ω ∈ E then hae_hi.mk _ ω else hae_lo.mk _ ω,
          hae_hi.measurable_mk.ite hE_meas hae_lo.measurable_mk, ?_⟩
        filter_upwards [ae_isSimpleMultiClassConfig K lam, hae_na, hae_hi.ae_eq_mk,
          hae_lo.ae_eq_mk] with ω hcfg hna hmk_hi hmk_lo
        have hspec := coneExitTime_spec hcfg k hβ_lo_pos hβ_lt n hT_pos
        dsimp only at hspec
        have hchar := coneUpperPreSet_characterization hcfg (by omega : k + 1 < K)
          hβ_lo_pos hβ_lt hT_pos hIoo.1 hIoo.2
        have hcast : ((arrivalCount (prefixMeasure k ω)
            (T - coneExitTime K k β_lo β_hi n ω T) : ℕ) : ℤ) =
            ∑ i : Fin K, if (i : ℕ) ≤ k then
              (arrivalCount (ω i) (T - coneExitTime K k β_lo β_hi n ω T) : ℤ) else 0 := by
          rw [arrivalCount_prefixMeasure hcfg]; simp [Nat.cast_sum, apply_ite Nat.cast]
        have hcast_sum : ((∑ i : Fin K, if (i : ℕ) ≤ k then
            arrivalCount (ω i) (T - coneExitTime K k β_lo β_hi n ω T) else 0 : ℕ) : ℤ) =
            ∑ i : Fin K, if (i : ℕ) ≤ k then
              (arrivalCount (ω i) (T - coneExitTime K k β_lo β_hi n ω T) : ℤ) else 0 := by
          simp [Nat.cast_sum, apply_ite Nat.cast]
        have hparams : multiRegimeParams K β n ω T =
            let S := coneExitTime K k β_lo β_hi n ω T
            let U := T - S
            let zS : ℤ := (n : ℤ) - ∑ i : Fin K,
              if (i : ℕ) ≤ k then (arrivalCount (ω i) U : ℤ) else 0
            if (zS : ℝ) ≤ β_lo * (S : ℝ) then (U, k, k - 1, β_lo) else (U, k, k, β_hi) := by
          rw [multiRegimeParams_def]; simp only [hK, ↓reduceDIte, hlow, ↓reduceIte, hhigh]
          rfl
        by_cases hmem : ω ∈ E
        · rw [ite_eq_left hmem, ← hmk_hi, multiLTPolicy_def, hparams]
          obtain ⟨m, hm, hm_mem⟩ := Set.mem_iUnion₂.mp hmem
          have hhi_S : β_hi * (coneExitTime K k β_lo β_hi n ω T : ℝ) ≤
              (((n : ℤ) - (arrivalCount (prefixMeasure k ω)
                (T - coneExitTime K k β_lo β_hi n ω T) : ℤ) : ℤ) : ℝ) :=
            hchar.1.mpr hmem
          rw [hcast] at hhi_S
          have hnot_lo : ¬ ((((n : ℤ) - ∑ i : Fin K, if (i : ℕ) ≤ k then
              (arrivalCount (ω i) (T - coneExitTime K k β_lo β_hi n ω T) : ℤ) else 0) : ℤ) : ℝ) ≤
              β_lo * (coneExitTime K k β_lo β_hi n ω T : ℝ) := by
            intro hle
            have h1 : (((n : ℤ) - ((∑ i : Fin K, if (i : ℕ) ≤ k then
                arrivalCount (ω i) (T - coneExitTime K k β_lo β_hi n ω T) else 0 : ℕ) : ℤ) : ℤ) :
                ℝ) ≤ β_lo * (coneExitTime K k β_lo β_hi n ω T : ℝ) := by
              rwa [hcast_sum]
            have h2 : β_hi * (coneExitTime K k β_lo β_hi n ω T : ℝ) ≤
                (((n : ℤ) - ((∑ i : Fin K, if (i : ℕ) ≤ k then
                  arrivalCount (ω i) (T - coneExitTime K k β_lo β_hi n ω T) else 0 : ℕ) : ℤ) : ℤ) :
                  ℝ) := by
              rwa [hcast_sum]
            exact hspec.2.2.2.1 ⟨h1, h2⟩
          dsimp only
          rw [ite_eq_right hnot_lo]
          obtain ⟨hU_eq, _, _⟩ := hchar.2 m hm hm_mem
          have hcpl := coneUpper_coupling hK hcfg hβ_lo_pos hβ_lt j hT_pos hhi_S
            (hU_eq ▸ hna m hm)
          dsimp only [k, β_lo, β_hi] at hcpl ⊢
          exact hcpl
        · rw [ite_eq_right hmem, ← hmk_lo, multiLTPolicy_def, hparams]
          have hnot_hi : ¬ β_hi * (coneExitTime K k β_lo β_hi n ω T : ℝ) ≤
              (((n : ℤ) - (arrivalCount (prefixMeasure k ω)
                (T - coneExitTime K k β_lo β_hi n ω T) : ℤ) : ℤ) : ℝ) :=
            mt hchar.1.mp hmem
          rw [hcast, ← hcast_sum] at hnot_hi
          have hle_lo := hspec.2.2.1.resolve_right hnot_hi
          rw [hcast_sum] at hle_lo
          dsimp only
          rw [ite_eq_left hle_lo]
          have hcpl := coneLower_coupling hK hcfg hβ_lo_pos hβ_lt j hT_pos hle_lo
          dsimp only [k, β_lo, β_hi] at hcpl ⊢
          exact hcpl
      · have hS_eq : ∀ ω, coneExitTime K k β_lo β_hi n ω T = T :=
          fun ω ↦ coneExitTime_eq_T_of_not_Ioo K k β_lo β_hi n ω T hIoo
        have heq_const : ∀ ω, multiRegimeParams K β n ω T =
            if (n : ℝ) ≤ β_lo * (T : ℝ) then ((0 : ℝ≥0), k, k - 1, β_lo)
            else ((0 : ℝ≥0), k, k, β_hi) := fun ω ↦ by
          rw [multiRegimeParams_def]; simp only [hK, ↓reduceDIte, hlow, ↓reduceIte, hhigh]
          have hS' := hS_eq ω
          dsimp only [k, β_lo, β_hi, j] at hS' ⊢
          erw [hS']; simp [arrivalCount_zero]; rfl
        by_cases hn_lo : (n : ℝ) ≤ β_lo * (T : ℝ)
        · have heq : (fun ω ↦ multiLTPolicy K β n ω T) = fun ω ↦
              multiLtEvalList T 0 k (k - 1) β_lo n (multiArrivalEvents K ω T) := by
            funext ω; rw [multiLTPolicy_def, heq_const, ite_eq_left hn_lo]
          rw [heq]; exact aemeasurable_multiLtEvalList lam T 0 k (k - 1) β_lo n
        · have heq : (fun ω ↦ multiLTPolicy K β n ω T) = fun ω ↦
              multiLtEvalList T 0 k k β_hi n (multiArrivalEvents K ω T) := by
            funext ω; rw [multiLTPolicy_def, heq_const, ite_eq_right hn_lo]
          rw [heq]; exact aemeasurable_multiLtEvalList lam T 0 k k β_hi n

private theorem measurable_multiHindsightRevenue {K : ℕ} (p : Fin K → ℝ) (n : ℕ) (T : ℝ≥0) :
    Measurable (fun ω : Fin K → Measure ℝ≥0 ↦ multiHindsightRevenue K p n ω T) := by
  simp_rw [multiHindsightRevenue_def, multiHindsightCounts_def]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul ?_
  have hc (c : Fin K) : Measurable (fun ω : Fin K → Measure ℝ≥0 ↦ arrivalCount (ω c) T) :=
    (measurable_arrivalCount_at' T).comp (measurable_pi_apply c)
  have hsum : Measurable (fun ω : Fin K → Measure ℝ≥0 ↦
      ∑ j : Fin K, if (j : ℕ) < (i : ℕ) then arrivalCount (ω j) T else 0) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      by by_cases hj : (j : ℕ) < (i : ℕ) <;> simp [hj, hc j]
  exact Measurable.of_discrete.comp ((measurable_const.sub hsum).min (hc i))

/-! ### 3. Integrability, Non-Negativity, and Boundary Degenerate Cases -/

/-- Integrability of `multiHindsightRevenue - multiPolicyRevenue` under
`canonicalMultiClassMeasure K lam`. -/
theorem integrable_multiHindsight_sub_multiPolicyRevenue {K : ℕ} (hK : 2 < K) {p : Fin K → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_anti : Antitone p) {lam : Fin K → ℝ≥0} (hlam : ∀ i, 0 < lam i)
    {β : Fin (K - 1) → ℝ} (hβ : IsValidMultiClassThresholds K (fun i ↦ (lam i : ℝ)) β)
    (n : ℕ) (T : ℝ≥0) :
    Integrable (fun ω ↦ multiHindsightRevenue K p n ω T - multiPolicyRevenue K p β n ω T)
      (canonicalMultiClassMeasure K lam) := by
  let P := canonicalMultiClassMeasure K lam
  have hae := aemeasurable_multiLTPolicy hK hlam hβ n T
  have hmeas_pol : AEStronglyMeasurable
      (fun ω ↦ multiPolicyRevenue K p β n ω T) P := by
    have hf : Measurable (fun st : ℕ × ℤ × (Fin K → ℕ) ↦
        ∑ i : Fin K, p i * (st.2.2 i : ℝ)) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (Measurable.of_discrete.comp
          ((measurable_pi_apply i).comp measurable_snd.snd))
    simp_rw [multiPolicyRevenue_def]
    exact (hf.comp_aemeasurable hae).aestronglyMeasurable
  have hmeas_hind : AEStronglyMeasurable (fun ω ↦ multiHindsightRevenue K p n ω T) P :=
    (measurable_multiHindsightRevenue p n T).aestronglyMeasurable
  refine (integrable_const (p ⟨0, by omega⟩ * (n : ℝ))).mono' (hmeas_hind.sub hmeas_pol)
    (ae_of_all P fun ω ↦ ?_)
  have hnn := multi_pathwise_regret_nonneg hK hp_nn hp_anti β n ω T
  have hpol_nn : 0 ≤ multiPolicyRevenue K p β n ω T := by
    rw [multiPolicyRevenue_def]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp_nn i) (Nat.cast_nonneg _)
  have hhind_le : multiHindsightRevenue K p n ω T ≤ p ⟨0, by omega⟩ * (n : ℝ) := by
    rw [multiHindsightRevenue_def]
    calc
      ∑ i : Fin K, p i * (multiHindsightCounts K n ω T i : ℝ)
        ≤ ∑ i : Fin K, p ⟨0, by omega⟩ * (multiHindsightCounts K n ω T i : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
              (hp_anti (Fin.mk_le_mk.mpr (Nat.zero_le i.1))) (Nat.cast_nonneg _)
      _ = p ⟨0, by omega⟩ * ∑ i : Fin K, (multiHindsightCounts K n ω T i : ℝ) := by
            rw [← Finset.mul_sum]
      _ ≤ p ⟨0, by omega⟩ * (n : ℝ) := mul_le_mul_of_nonneg_left
            (by exact_mod_cast (multiHindsightCounts_feasible K n ω T).2) (hp_nn ⟨0, by omega⟩)
  rw [Real.norm_of_nonneg hnn]
  linarith

/-- Non-negativity of expected multi-class regret `multiRegret`. -/
theorem multiRegret_nonneg {K : ℕ} (hK : 2 < K) {p : Fin K → ℝ} (hp_nn : ∀ i, 0 ≤ p i)
    (hp_anti : Antitone p) (lam : Fin K → ℝ≥0) (β : Fin (K - 1) → ℝ) (n : ℕ) (T : ℝ≥0) :
    0 ≤ multiRegret K p lam β n T := by
  rw [multiRegret_def]
  exact integral_nonneg fun ω ↦ multi_pathwise_regret_nonneg hK hp_nn hp_anti β n ω T

/-- Expected multi-class regret vanishes for zero starting inventory `n = 0`. -/
theorem multiRegret_zero_inventory {K : ℕ} (hK : 2 < K) (p : Fin K → ℝ)
    (lam : Fin K → ℝ≥0) (β : Fin (K - 1) → ℝ) (T : ℝ≥0) :
    multiRegret K p lam β 0 T = 0 := by
  rw [multiRegret_def]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦ ?_)
  obtain ⟨hcut, hpre, _⟩ := multiRegimeParams_cuts hK β 0 ω T
  have hinv := multiLtEvalList_invariants T (multiRegimeParams K β 0 ω T).1 hcut hpre
    (multiRegimeParams K β 0 ω T).2.2.2 0 (multiArrivalEvents K ω T)
  have hfeas := (multiHindsightCounts_feasible K 0 ω T).2
  have ha0 : ∀ i : Fin K, (multiLTPolicy K β 0 ω T).2.2 i = 0 := fun i ↦ by
    have hsum0 : ∑ j : Fin K, (multiLTPolicy K β 0 ω T).2.2 j = 0 :=
      Nat.le_zero.mp (by simpa [multiLTPolicy_def] using hinv.2.2.1)
    exact Nat.le_zero.mp ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans_eq hsum0)
  have hh0 : ∀ i : Fin K, multiHindsightCounts K 0 ω T i = 0 := fun i ↦
    Nat.le_zero.mp ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans hfeas)
  simp [multiHindsightRevenue_def, multiPolicyRevenue_def, ha0, hh0]

/-- Expected multi-class regret vanishes for zero time horizon `T = 0`. -/
theorem multiRegret_zero_horizon {K : ℕ} (p : Fin K → ℝ)
    (lam : Fin K → ℝ≥0) (β : Fin (K - 1) → ℝ) (n : ℕ) :
    multiRegret K p lam β n 0 = 0 := by
  rw [multiRegret_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_isSimpleMultiClassConfig K lam] with ω _
  have hnil : multiArrivalEvents K ω 0 = [] :=
    List.eq_nil_of_length_eq_zero (by simp [length_multiArrivalEvents, arrivalCount_zero])
  have hc0 : ∀ i : Fin K, arrivalCount (ω i) 0 = 0 := fun i ↦ by
    rw [arrivalCount_def]; simp
  have hh0 : ∀ i : Fin K, multiHindsightCounts K n ω 0 i = 0 := fun i ↦ by
    rw [multiHindsightCounts_def, hc0 i]; simp
  simp [multiHindsightRevenue_def, multiPolicyRevenue_def, multiLTPolicy_def, hnil,
    multiLtEvalList_def, hh0]

end Papers.arxiv_2403_11443
