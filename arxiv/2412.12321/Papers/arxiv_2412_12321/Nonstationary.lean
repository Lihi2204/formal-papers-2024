module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chamsi Hssaine, Huseyin Topaloglu, Garrett
   van Ryzin, "Online Allocation of Throughput-Constrained Resources Using Proxy Assignments",
   arXiv:2412.12321, https://arxiv.org/abs/2412.12321. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12321.MainTheorem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extension to Nonstationary Arrival Rates (`apx:nonstationary`)

Formalizes Appendix B (`parts/apx_nonstationary.tex`): nonstationary per-arrival and per-period
target models, the stationary sub-epoch reduction (`perArrivalToStationaryInstance`),
Examples 4 and 5 (`ex:inst-1`, `ex:inst-2`), Proposition 4 (`prop:reduc-1`), Corollary 1
(`cor:reduc-1`), the rescaled per-period reduction (`prop:reduc-2`, `cor:reduc-2`), and a
compiling domain counterexample showing why `perPeriodRescaledDevCost` requires extended-domain
regularity and target-rate feasibility.

## Main declarations

- `Papers.arxiv_2412_12321.cumFrac`, `Papers.arxiv_2412_12321.cumArrLen`,
  `Papers.arxiv_2412_12321.prevArrLen`: cumulative arrival fractions and epoch endpoint counts.
- `Papers.arxiv_2412_12321.nonstationaryPerArrivalTotalCost`,
  `Papers.arxiv_2412_12321.nonstationaryPerArrivalOfflineOpt`,
  `Papers.arxiv_2412_12321.nonstationaryPerArrivalRegret`: nonstationary per-arrival objectives,
  offline benchmark, and regret (`eq:nonstat-cost-per-arrival`).
- `Papers.arxiv_2412_12321.perArrivalEpochMap`,
  `Papers.arxiv_2412_12321.perArrivalToStationaryInstance`: stationary sub-epoch reduction.
- `Papers.arxiv_2412_12321.exampleNonstationarySchedule`,
  `Papers.arxiv_2412_12321.exampleNonstationaryDevCost`: Examples 4 and 5 (`ex:inst-1`,
  `ex:inst-2`).
- `Papers.arxiv_2412_12321.prop_reduc_1`,
  `Papers.arxiv_2412_12321.nonstationaryPerArrivalOfflineOpt_eq_offlineOpt`,
  `Papers.arxiv_2412_12321.cor_reduc_1`: exact cost/offline equivalence (`prop:reduc-1`) and
  `O(K_new ^ (5 / 2) * √T)` regret bound (`cor:reduc-1`).
- `Papers.arxiv_2412_12321.perPeriodTotalCost`,
  `Papers.arxiv_2412_12321.perPeriodRescaledDevCost`,
  `Papers.arxiv_2412_12321.prop_reduc_2`,
  `Papers.arxiv_2412_12321.perPeriodToPerArrivalInstance`,
  `Papers.arxiv_2412_12321.cor_reduc_2`: per-period algebraic equivalence (`prop:reduc-2`),
  domain-guarded per-arrival reduction instance, and `O(K_new ^ (5 / 2) * √T)` regret corollary.
- `Papers.arxiv_2412_12321.prop_reduc2_target_domain_counterexample`,
  `Papers.arxiv_2412_12321.prop_reduc2_eval_domain_counterexample`: compiling counterexamples
  for unguarded `prop:reduc-2` domain assumptions.

## Source correspondence

- `parts/apx_nonstationary.tex`.

## Formalization Notes

- `parts/apx_nonstationary.tex:93–103` (`prop:reduc-2`): rescaled deviation cost
  `g̃_{ki}(a) = ((k+1)/K / l_{≤k}) g_{ki}((l_{≤k}/((k+1)/K)) a)` evaluates `g_{ki}` outside
  `[0, 1]` when `l_{≤k} > (k+1)/K`, and its zero `((k+1)/K / l_{≤k}) ρ_{ki}` leaves `[0, 1]`
  when `ρ_{ki} > l_{≤k} / ((k+1)/K)`. Guarded in `perPeriodToPerArrivalInstance` and witnessed
  by `prop_reduc2_target_domain_counterexample` and `prop_reduc2_eval_domain_counterexample`.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2412_12321

/-! ### Nonstationary arrival fractions and epoch cumulative counts -/

/-- Cumulative arrival fraction `l_{≤ k} = ∑_{k' ≤ k} l_{k'}`. -/
def cumFrac {K : ℕ} (l : Fin K → ℝ) (k : Fin K) : ℝ :=
  ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k' ≤ k), l k'

/-- Unfolding formula for `cumFrac`. -/
lemma cumFrac_def {K : ℕ} (l : Fin K → ℝ) (k : Fin K) :
    cumFrac l k = ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k' ≤ k), l k' := by rfl

/-- When all `l k' > 0`, `cumFrac l k > 0`. -/
lemma cumFrac_pos {K : ℕ} {l : Fin K → ℝ} (hl : ∀ k', 0 < l k') (k : Fin K) :
    0 < cumFrac l k := by
  rw [cumFrac_def]
  exact Finset.sum_pos' (fun k' _ ↦ (hl k').le) ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    le_rfl⟩, hl k⟩

/-- Cumulative integer arrival count `∑_{k' ≤ k} epochLen k'`. -/
def cumArrLen {K : ℕ} (epochLen : Fin K → ℕ) (k : Fin K) : ℕ :=
  ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k' ≤ k), epochLen k'

/-- Unfolding formula for `cumArrLen`. -/
lemma cumArrLen_def {K : ℕ} (epochLen : Fin K → ℕ) (k : Fin K) :
    cumArrLen epochLen k = ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k' ≤ k), epochLen k' := by
  rfl

/-- Starting arrival index `∑_{k' < k} epochLen k'` of nonstationary epoch `k`. -/
def prevArrLen {K : ℕ} (epochLen : Fin K → ℕ) (k : Fin K) : ℕ :=
  ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k' < k), epochLen k'

/-- Unfolding formula for `prevArrLen`. -/
lemma prevArrLen_def {K : ℕ} (epochLen : Fin K → ℕ) (k : Fin K) :
    prevArrLen epochLen k = ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k' < k), epochLen k' := by
  rfl

/-- Relation `prevArrLen epochLen k + epochLen k = cumArrLen epochLen k`. -/
lemma prevArrLen_add_epochLen {K : ℕ} (epochLen : Fin K → ℕ) (k : Fin K) :
    prevArrLen epochLen k + epochLen k = cumArrLen epochLen k := by
  rw [prevArrLen_def, cumArrLen_def]
  have hflt : Finset.univ.filter (fun k' : Fin K ↦ k' ≤ k) =
      insert k (Finset.univ.filter (fun k' : Fin K ↦ k' < k)) := by
    ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [le_iff_eq_or_lt]
  rw [hflt, Finset.sum_insert (by simp), add_comm]

/-- When `(epochLen k' : ℝ) = l k' * T`, `cumArrLen epochLen k` casts to `cumFrac l k * T`. -/
lemma cast_cumArrLen_eq {K T : ℕ} {epochLen : Fin K → ℕ} {l : Fin K → ℝ}
    (hlen : ∀ k', (epochLen k' : ℝ) = l k' * (T : ℝ)) (k : Fin K) :
    (cumArrLen epochLen k : ℝ) = cumFrac l k * (T : ℝ) := by
  rw [cumArrLen_def, cumFrac_def, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k' _ ↦ hlen k'

/-! ### Nonstationary per-arrival cost, offline optimum, and regret -/

/-- Total cost under nonstationary arrival lengths `epochLen` (`eq:nonstat-cost-per-arrival`). -/
noncomputable def nonstationaryPerArrivalTotalCost {K n m : ℕ} (I : AllocationInstance K n m)
    (epochLen : Fin K → ℕ) (T : ℕ) (ω : Fin T → Fin n) (x : Fin T → Fin m → ℕ) : ℝ :=
  (∑ j : Fin n, ∑ i : Fin m, I.cost j i * (typePeriodCount ω x 0 T j i : ℝ)) +
    ∑ k : Fin K, ∑ i : Fin m, (cumArrLen epochLen k : ℝ) *
      I.devCost k i ((resPeriodCount x 0 (cumArrLen epochLen k) i : ℝ) /
        (cumArrLen epochLen k : ℝ))

/-- Unfolding formula for `nonstationaryPerArrivalTotalCost`. -/
lemma nonstationaryPerArrivalTotalCost_def {K n m : ℕ} (I : AllocationInstance K n m)
    (epochLen : Fin K → ℕ) (T : ℕ) (ω : Fin T → Fin n) (x : Fin T → Fin m → ℕ) :
    nonstationaryPerArrivalTotalCost I epochLen T ω x =
      (∑ j : Fin n, ∑ i : Fin m, I.cost j i * (typePeriodCount ω x 0 T j i : ℝ)) +
        ∑ k : Fin K, ∑ i : Fin m, (cumArrLen epochLen k : ℝ) *
          I.devCost k i ((resPeriodCount x 0 (cumArrLen epochLen k) i : ℝ) /
            (cumArrLen epochLen k : ℝ)) := by rfl

/-- Feasibility of an epoch-level offline plan `Z` for nonstationary arrival lengths `epochLen`. -/
def IsFeasibleNonstationaryOfflinePlan {K n m : ℕ} (I : AllocationInstance K n m)
    (epochLen : Fin K → ℕ) (T : ℕ) (ω : Fin T → Fin n) (Z : Fin K → Fin n → Fin m → ℕ) : Prop :=
  (∀ k : Fin K, ∀ j : Fin n,
      ∑ i : Fin m, Z k j i ≤ arrivalCount ω (prevArrLen epochLen k) (cumArrLen epochLen k) j) ∧
    (∀ k : Fin K, ∀ j : Fin n, ∀ i : Fin m, i ∉ I.allowed j → Z k j i = 0)

/-- Characterization of `IsFeasibleNonstationaryOfflinePlan`. -/
@[simp]
lemma isFeasibleNonstationaryOfflinePlan_iff {K n m : ℕ} {I : AllocationInstance K n m}
    {epochLen : Fin K → ℕ} {T : ℕ} {ω : Fin T → Fin n} {Z : Fin K → Fin n → Fin m → ℕ} :
    IsFeasibleNonstationaryOfflinePlan I epochLen T ω Z ↔
      (∀ k : Fin K, ∀ j : Fin n,
        ∑ i : Fin m, Z k j i ≤ arrivalCount ω (prevArrLen epochLen k) (cumArrLen epochLen k) j) ∧
      (∀ k : Fin K, ∀ j : Fin n, ∀ i : Fin m, i ∉ I.allowed j → Z k j i = 0) := by rfl

/-- Total cost of an epoch-level nonstationary offline plan `Z`. -/
noncomputable def nonstationaryEpochPlanTotalCost {K n m : ℕ} (I : AllocationInstance K n m)
    (epochLen : Fin K → ℕ) (Z : Fin K → Fin n → Fin m → ℕ) : ℝ :=
  (∑ j : Fin n, ∑ i : Fin m, I.cost j i * (∑ k : Fin K, Z k j i : ℝ)) +
    ∑ k : Fin K, ∑ i : Fin m, (cumArrLen epochLen k : ℝ) * I.devCost k i
      ((∑ k' : Fin K, if k' ≤ k then ∑ j : Fin n, Z k' j i else 0 : ℝ) /
        (cumArrLen epochLen k : ℝ))

/-- Unfolding formula for `nonstationaryEpochPlanTotalCost`. -/
lemma nonstationaryEpochPlanTotalCost_def {K n m : ℕ} (I : AllocationInstance K n m)
    (epochLen : Fin K → ℕ) (Z : Fin K → Fin n → Fin m → ℕ) :
    nonstationaryEpochPlanTotalCost I epochLen Z =
      (∑ j : Fin n, ∑ i : Fin m, I.cost j i * (∑ k : Fin K, Z k j i : ℝ)) +
        ∑ k : Fin K, ∑ i : Fin m, (cumArrLen epochLen k : ℝ) * I.devCost k i
          ((∑ k' : Fin K, if k' ≤ k then ∑ j : Fin n, Z k' j i else 0 : ℝ) /
            (cumArrLen epochLen k : ℝ)) := by rfl

/-- Hindsight offline optimum in the nonstationary per-arrival setting. -/
noncomputable def nonstationaryPerArrivalOfflineOpt {K n m : ℕ} (I : AllocationInstance K n m)
    (epochLen : Fin K → ℕ) (T : ℕ) (ω : Fin T → Fin n) : ℝ :=
  sInf (nonstationaryEpochPlanTotalCost I epochLen ''
    {Z | IsFeasibleNonstationaryOfflinePlan I epochLen T ω Z})

/-- Unfolding formula for `nonstationaryPerArrivalOfflineOpt`. -/
lemma nonstationaryPerArrivalOfflineOpt_def {K n m : ℕ} (I : AllocationInstance K n m)
    (epochLen : Fin K → ℕ) (T : ℕ) (ω : Fin T → Fin n) :
    nonstationaryPerArrivalOfflineOpt I epochLen T ω =
      sInf (nonstationaryEpochPlanTotalCost I epochLen ''
        {Z | IsFeasibleNonstationaryOfflinePlan I epochLen T ω Z}) := by rfl

/-- Regret in the nonstationary per-arrival setting. -/
noncomputable def nonstationaryPerArrivalRegret {K n m : ℕ} (I : AllocationInstance K n m)
    (epochLen : Fin K → ℕ) (T : ℕ) (ω : Fin T → Fin n) (x : Fin T → Fin m → ℕ) : ℝ :=
  nonstationaryPerArrivalTotalCost I epochLen T ω x -
    nonstationaryPerArrivalOfflineOpt I epochLen T ω

/-- Unfolding formula for `nonstationaryPerArrivalRegret`. -/
lemma nonstationaryPerArrivalRegret_def {K n m : ℕ} (I : AllocationInstance K n m)
    (epochLen : Fin K → ℕ) (T : ℕ) (ω : Fin T → Fin n) (x : Fin T → Fin m → ℕ) :
    nonstationaryPerArrivalRegret I epochLen T ω x =
      nonstationaryPerArrivalTotalCost I epochLen T ω x -
        nonstationaryPerArrivalOfflineOpt I epochLen T ω := by rfl

/-! ### Reduction map `f : Fin K → Fin K_new` and stationary instance `I_new` -/

/-- Sum of sub-epoch counts `subLen` over all `k : Fin K`. -/
lemma sum_subLen_eq {K K_new : ℕ} {l : Fin K → ℝ} {l_new : ℝ} (hl_sum : ∑ k : Fin K, l k = 1)
    (hl_new : 0 < l_new) (hKnew_eq : (K_new : ℝ) * l_new = 1)
    {subLen : Fin K → ℕ} (hsub : ∀ k, l k = (subLen k : ℝ) * l_new) :
    ∑ k : Fin K, subLen k = K_new := by
  have hR : (∑ k : Fin K, (subLen k : ℝ)) * l_new = (K_new : ℝ) * l_new := by
    calc (∑ k : Fin K, (subLen k : ℝ)) * l_new
        = ∑ k : Fin K, (subLen k : ℝ) * l_new := by rw [Finset.sum_mul]
      _ = ∑ k : Fin K, l k := Finset.sum_congr rfl fun k _ ↦ (hsub k).symm
      _ = 1 := hl_sum
      _ = (K_new : ℝ) * l_new := hKnew_eq.symm
  exact_mod_cast mul_right_cancel₀ hl_new.ne' hR

/-- Epoch embedding `f : Fin K → Fin K_new` mapping `k` to the last sub-epoch of epoch `k`
(`(f k).1 + 1 = ∑_{k' ≤ k} subLen k'`). -/
def perArrivalEpochMap {K K_new : ℕ} (subLen : Fin K → ℕ) (hsub_pos : ∀ k, 0 < subLen k)
    (hsum : ∑ k : Fin K, subLen k = K_new) (k : Fin K) : Fin K_new :=
  ⟨(∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k' ≤ k), subLen k') - 1, by
    have hpos : 0 < ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k' ≤ k), subLen k' :=
      Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        le_rfl⟩, hsub_pos k⟩
    have hle : ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k' ≤ k), subLen k' ≤ K_new :=
      hsum ▸ Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega⟩

/-- Unfolding formula `(perArrivalEpochMap ... k).1 + 1 = ∑_{k' ≤ k} subLen k'`. -/
lemma perArrivalEpochMap_val_succ {K K_new : ℕ} (subLen : Fin K → ℕ) (hsub_pos : ∀ k, 0 < subLen k)
    (hsum : ∑ k : Fin K, subLen k = K_new) (k : Fin K) :
    (perArrivalEpochMap subLen hsub_pos hsum k).1 + 1 =
      ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k' ≤ k), subLen k' := by
  have hpos : 0 < ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k' ≤ k), subLen k' :=
    Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      le_rfl⟩, hsub_pos k⟩
  simp only [perArrivalEpochMap]; omega

/-- `perArrivalEpochMap` is strictly monotone, hence injective. -/
lemma perArrivalEpochMap_strictMono {K K_new : ℕ} (subLen : Fin K → ℕ)
    (hsub_pos : ∀ k, 0 < subLen k) (hsum : ∑ k : Fin K, subLen k = K_new) :
    StrictMono (perArrivalEpochMap subLen hsub_pos hsum) := by
  intro k₁ k₂ hlt
  rw [Fin.lt_def, ← Nat.add_lt_add_iff_right (k := 1),
    perArrivalEpochMap_val_succ, perArrivalEpochMap_val_succ]
  have hsub : Finset.univ.filter (fun k' : Fin K ↦ k' ≤ k₁) ⊆
      Finset.univ.filter (fun k' : Fin K ↦ k' ≤ k₂) := fun k' hk' ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk').2.trans hlt.le⟩
  rw [← Finset.sum_sdiff hsub]
  have hpos : 0 < ∑ k' ∈ (Finset.univ.filter (fun k' : Fin K ↦ k' ≤ k₂)) \
      (Finset.univ.filter (fun k' : Fin K ↦ k' ≤ k₁)), subLen k' :=
    Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨k₂, Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
        fun hk ↦ not_le_of_gt hlt (Finset.mem_filter.mp hk).2⟩, hsub_pos k₂⟩
  omega

/-- Stationary instance `I_new` associated with nonstationary instance `I` and embedding `f`. -/
noncomputable def perArrivalToStationaryInstance {K K_new n m : ℕ} (I : AllocationInstance K n m)
    (f : Fin K → Fin K_new) : AllocationInstance K_new n m where
  cost := I.cost
  allowed := I.allowed
  target k' i := if h : ∃ k : Fin K, f k = k' then I.target (Classical.choose h) i else 0
  target_mem_Icc k' i := by
    split_ifs with h
    · exact I.target_mem_Icc _ i
    · exact ⟨le_rfl, zero_le_one⟩
  devCost k' i a := if h : ∃ k : Fin K, f k = k' then I.devCost (Classical.choose h) i a else 0
  lipschitzBound := I.lipschitzBound
  lipschitzBound_nonneg := I.lipschitzBound_nonneg
  devCost_nonneg k' i a ha := by
    split_ifs with h
    · exact I.devCost_nonneg _ i a ha
    · exact le_rfl
  devCost_convex k' i := by
    split_ifs with h
    · exact I.devCost_convex _ i
    · exact convexOn_const 0 (convex_Icc 0 1)
  devCost_lipschitz k' i := by
    split_ifs with h
    · exact I.devCost_lipschitz _ i
    · exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.weaken (by positivity)
  devCost_target k' i := by
    split_ifs with h
    · exact I.devCost_target _ i
    · rfl

/-- Evaluation of `(perArrivalToStationaryInstance I f).devCost` at image points `f k`. -/
@[simp]
lemma perArrivalToStationaryInstance_devCost_map {K K_new n m : ℕ}
    (I : AllocationInstance K n m) {f : Fin K → Fin K_new} (hf : Function.Injective f)
    (k : Fin K) (i : Fin m) (a : ℝ) :
    (perArrivalToStationaryInstance I f).devCost (f k) i a = I.devCost k i a := by
  have hex : ∃ k₀ : Fin K, f k₀ = f k := ⟨k, rfl⟩
  simp only [perArrivalToStationaryInstance, hex, ↓reduceDIte]
  rw [hf (Classical.choose_spec hex)]

/-- Evaluation of `(perArrivalToStationaryInstance I f).devCost` outside `Set.range f`. -/
@[simp]
lemma perArrivalToStationaryInstance_devCost_not_mem {K K_new n m : ℕ}
    (I : AllocationInstance K n m) (f : Fin K → Fin K_new) {k' : Fin K_new}
    (hk' : k' ∉ Set.range f) (i : Fin m) (a : ℝ) :
    (perArrivalToStationaryInstance I f).devCost k' i a = 0 := by
  have hnex : ¬ ∃ k : Fin K, f k = k' := fun ⟨k, hk⟩ ↦ hk' ⟨k, hk⟩
  simp only [perArrivalToStationaryInstance, hnex, ↓reduceDIte]

/-! ### Examples 4 and 5 (`ex:inst-1`, `ex:inst-2`) -/

/-- Example 4 (`ex:inst-1`): `K = 3`, `l = (1/4, 1/2, 1/4)`, `l_new = 1/4`, `K_new = 4`. -/
lemma exampleNonstationarySchedule :
    let l : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
    let subLen : Fin 3 → ℕ := ![1, 2, 1]
    (∀ k, 0 < l k) ∧ (∑ k, l k = 1) ∧ (∀ k, l k = (subLen k : ℝ) * (1 / 4)) ∧
      (∑ k, subLen k = 4) ∧ ((4 : ℝ) * (1 / 4 : ℝ) = 1) := by
  refine ⟨fun k ↦ by fin_cases k <;> norm_num, by simp [Fin.sum_univ_three]; norm_num,
    fun k ↦ by fin_cases k <;> norm_num, by simp [Fin.sum_univ_three], by norm_num⟩

/-- Example 5 (`ex:inst-2`): for `l = (1/4, 1/2, 1/4)`, `f = ![0, 2, 3]`, image `{0, 2, 3}`, and
`g̃_1 = 0` while `g̃_0 = g_0`, `g̃_2 = g_1`, `g̃_3 = g_2`. -/
lemma exampleNonstationaryDevCost {n m : ℕ} (I : AllocationInstance 3 n m) :
    let subLen : Fin 3 → ℕ := ![1, 2, 1]
    let f : Fin 3 → Fin 4 := perArrivalEpochMap subLen (fun k ↦ by fin_cases k <;> decide)
      (by simp [subLen, Fin.sum_univ_three])
    let I_new := perArrivalToStationaryInstance I f
    f 0 = 0 ∧ f 1 = 2 ∧ f 2 = 3 ∧
      (∀ i a, I_new.devCost 0 i a = I.devCost 0 i a ∧ I_new.devCost 1 i a = 0 ∧
        I_new.devCost 2 i a = I.devCost 1 i a ∧ I_new.devCost 3 i a = I.devCost 2 i a) := by
  intro subLen f I_new
  have hf0 : f 0 = 0 := Fin.ext (by dsimp only [f, perArrivalEpochMap, subLen]; decide)
  have hf1 : f 1 = 2 := Fin.ext (by dsimp only [f, perArrivalEpochMap, subLen]; decide)
  have hf2 : f 2 = 3 := Fin.ext (by dsimp only [f, perArrivalEpochMap, subLen]; decide)
  have hinj := (perArrivalEpochMap_strictMono (K_new := 4) subLen
    (fun k ↦ by fin_cases k <;> decide) (by simp [subLen, Fin.sum_univ_three])).injective
  have h1_not : (1 : Fin 4) ∉ Set.range f := by
    rintro ⟨k, hk⟩
    fin_cases k
    · exact absurd (hf0.symm.trans hk) (by decide)
    · exact absurd (hf1.symm.trans hk) (by decide)
    · exact absurd (hf2.symm.trans hk) (by decide)
  refine ⟨hf0, hf1, hf2, fun i a ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [← hf0]; exact perArrivalToStationaryInstance_devCost_map I hinj 0 i a
  · exact perArrivalToStationaryInstance_devCost_not_mem I f h1_not i a
  · rw [← hf1]; exact perArrivalToStationaryInstance_devCost_map I hinj 1 i a
  · rw [← hf2]; exact perArrivalToStationaryInstance_devCost_map I hinj 2 i a

/-! ### Proposition 4 (`prop:reduc-1`), offline benchmark equivalence, and Corollary 1
(`cor:reduc-1`) -/

/-- **Proposition 4 (`prop:reduc-1`)**: Exact equality of online total costs between the
nonstationary per-arrival instance `I` and the stationary sub-epoch reduction `I_new`. -/
theorem prop_reduc_1 {K K_new n m T : ℕ} (I : AllocationInstance K n m)
    (subLen : Fin K → ℕ) (hsub_pos : ∀ k, 0 < subLen k) (hsum : ∑ k : Fin K, subLen k = K_new)
    (ω : Fin T → Fin n) (x : Fin T → Fin m → ℕ) :
    let epochLen : Fin K → ℕ := fun k ↦ subLen k * (T / K_new)
    let f := perArrivalEpochMap subLen hsub_pos hsum
    nonstationaryPerArrivalTotalCost I epochLen T ω x =
      totalCost (perArrivalToStationaryInstance I f) T ω x := by
  intro epochLen f
  have hinj := (perArrivalEpochMap_strictMono subLen hsub_pos hsum).injective
  have hcum (k : Fin K) : cumArrLen epochLen k = ((f k).1 + 1) * (T / K_new) := by
    rw [cumArrLen_def, perArrivalEpochMap_val_succ]
    simp only [epochLen, ← Finset.sum_mul]
  rw [nonstationaryPerArrivalTotalCost_def, totalCost_def]
  congr 1
  symm
  have hsplit : (Finset.univ : Finset (Fin K_new)) =
      Finset.biUnion Finset.univ (fun k : Fin K ↦ ({f k} : Finset (Fin K_new))) ∪
      Finset.univ.filter (fun k' : Fin K_new ↦ k' ∉ Set.range f) := by
    ext k'; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_singleton, Finset.mem_filter, true_and, Set.mem_range, eq_comm, em]
  have hdisj : Disjoint
      (Finset.biUnion Finset.univ (fun k : Fin K ↦ ({f k} : Finset (Fin K_new))))
      (Finset.univ.filter (fun k' : Fin K_new ↦ k' ∉ Set.range f)) := by
    rw [Finset.disjoint_left]; intro k' h1 h2
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_singleton, true_and] at h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range] at h2
    exact h2 (let ⟨k, hk⟩ := h1; ⟨k, hk.symm⟩)
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : (∑ k' ∈ Finset.univ.filter (fun k' : Fin K_new ↦ k' ∉ Set.range f),
      ∑ i : Fin m, (((k'.1 + 1) * (T / K_new) : ℕ) : ℝ) *
        (perArrivalToStationaryInstance I f).devCost k' i
          ((resPeriodCount x 0 ((k'.1 + 1) * (T / K_new)) i : ℝ) /
            (((k'.1 + 1) * (T / K_new) : ℕ) : ℝ))) = 0 :=
    Finset.sum_eq_zero fun k' hk' ↦ Finset.sum_eq_zero fun i _ ↦ by
      rw [perArrivalToStationaryInstance_devCost_not_mem I f (Finset.mem_filter.mp hk').2,
        mul_zero]
  rw [hzero, add_zero, Finset.sum_biUnion]
  · simp only [Finset.sum_singleton]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcum k, perArrivalToStationaryInstance_devCost_map I hinj]
  · intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_singleton]
    exact fun heq ↦ hne (hinj heq)

private lemma nat_greedy_cap_split (m c : ℕ) (r : Fin m → ℕ) :
    ∃ g : Fin m → ℕ, (∑ i, g i = min c (∑ i, r i)) ∧ (∀ i, g i ≤ r i) := by
  induction m generalizing c with
  | zero => exact ⟨fun _ ↦ 0, by simp, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    let r' : Fin m → ℕ := fun i ↦ r i.castSucc
    obtain ⟨g', hg'sum, hg'le⟩ := ih c r'
    refine ⟨Fin.snoc g' (min (r (Fin.last m)) (c - ∑ i : Fin m, r' i)), ?_,
      fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
    · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp_rw [Fin.snoc_castSucc]
      rw [Fin.snoc_last, hg'sum]
      change min c (∑ i : Fin m, r' i) + min (r (Fin.last m)) (c - ∑ i : Fin m, r' i) =
        min c ((∑ i : Fin m, r' i) + r (Fin.last m))
      omega
    · rw [Fin.snoc_last]; exact min_le_left _ _
    · rw [Fin.snoc_castSucc]; exact hg'le j

private lemma exists_nat_split_of_sum_le {α : Type*} {m : ℕ}
    (S : Finset α) (cap : α → ℕ) (req : Fin m → ℕ) (hsum : ∑ i : Fin m, req i ≤ ∑ x ∈ S, cap x) :
    ∃ split : α → Fin m → ℕ, (∀ x ∈ S, ∑ i : Fin m, split x i ≤ cap x) ∧
      (∀ i : Fin m, ∑ x ∈ S, split x i = req i) ∧
      (∀ x ∈ S, ∀ i : Fin m, req i = 0 → split x i = 0) := by
  classical
  revert req
  refine Finset.induction_on S (fun req hsum ↦ ⟨fun _ _ ↦ 0, fun _ h ↦ absurd h (by simp),
    fun i ↦ by
      simp only [Finset.sum_empty] at hsum ⊢
      have hle := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum
      omega,
    fun _ h ↦ absurd h (by simp)⟩) ?_
  intro a S' ha ih req hsum
  obtain ⟨g, hgsum, hgle⟩ := nat_greedy_cap_split m (cap a) req
  rw [Finset.sum_insert ha] at hsum
  have hrem : ∑ i : Fin m, (req i - g i) ≤ ∑ x ∈ S', cap x := by
    have hsum_sub : (∑ i : Fin m, (req i - g i)) + ∑ i : Fin m, g i = ∑ i : Fin m, req i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hgle i)
    omega
  obtain ⟨split', hcap', hreq', hzero'⟩ := ih (fun i ↦ req i - g i) hrem
  refine ⟨fun x i ↦ if x = a then g i else split' x i, fun x hx ↦ ?_, fun i ↦ ?_,
    fun x hx i h0 ↦ ?_⟩
  · rcases Finset.mem_insert.mp hx with rfl | hx'
    · dsimp only; simp only [↓reduceIte]; omega
    · have hne : x ≠ a := fun h ↦ ha (h ▸ hx')
      dsimp only; simp only [hne, ↓reduceIte]; exact hcap' x hx'
  · rw [Finset.sum_insert ha]
    dsimp only
    simp only [↓reduceIte]
    have hrest : ∑ x ∈ S', (if x = a then g i else split' x i) = ∑ x ∈ S', split' x i :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hne : x ≠ a := fun h ↦ ha (h ▸ hx)
        simp only [hne, ↓reduceIte]
    rw [hrest, hreq' i]
    exact Nat.add_sub_of_le (hgle i)
  · rcases Finset.mem_insert.mp hx with rfl | hx'
    · dsimp only; simp only [↓reduceIte]; have := hgle i; omega
    · have hne : x ≠ a := fun h ↦ ha (h ▸ hx')
      dsimp only; simp only [hne, ↓reduceIte]
      exact hzero' x hx' i (by simp [h0])

private lemma sum_epochArrivalCount_interval {K_new T n : ℕ} (hdiv : K_new ∣ T)
    (ω : Fin T → Fin n) {a b : ℕ} (j : Fin n) :
    ∑ k' ∈ Finset.univ.filter (fun k' : Fin K_new ↦ a ≤ k'.1 ∧ k'.1 < b),
        epochArrivalCount K_new ω k' j =
      arrivalCount ω (a * (T / K_new)) (b * (T / K_new)) j := by
  simp only [epochArrivalCount_def, arrivalCount_def]
  rw [← Finset.card_biUnion]
  · congr 1; ext t; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k', ⟨h1, h2⟩, ht1, ht2, hω⟩
      exact ⟨(Nat.mul_le_mul_right _ h1).trans ht1,
        lt_of_lt_of_le ht2 (Nat.mul_le_mul_right _ h2), hω⟩
    · rintro ⟨ht1, ht2, hω⟩
      have hMp : 0 < T / K_new := by
        have hKM := Nat.mul_div_cancel' hdiv; have := t.2
        exact Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hKM; omega
      have hk_lt : t.1 / (T / K_new) < K_new :=
        (Nat.div_lt_iff_lt_mul hMp).mpr (t.2.trans_eq (Nat.mul_div_cancel' hdiv).symm)
      refine ⟨⟨t.1 / (T / K_new), hk_lt⟩, ⟨(Nat.le_div_iff_mul_le hMp).mpr ht1,
        (Nat.div_lt_iff_lt_mul hMp).mpr ht2⟩, Nat.div_mul_le_self _ _, ?_, hω⟩
      exact (Nat.lt_div_mul_add hMp).trans_eq (by ring)
  · intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro t h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases lt_trichotomy k₁.1 k₂.1 with h | h | h
    · have : (k₁.1 + 1) * (T / K_new) ≤ k₂.1 * (T / K_new) := Nat.mul_le_mul_right _ h; omega
    · exact hne (Fin.ext h)
    · have : (k₂.1 + 1) * (T / K_new) ≤ k₁.1 * (T / K_new) := Nat.mul_le_mul_right _ h; omega

/-- Exact equality of offline benchmarks between the nonstationary per-arrival instance `I` and
the stationary sub-epoch reduction `I_new`. -/
theorem nonstationaryPerArrivalOfflineOpt_eq_offlineOpt {K K_new n m T : ℕ}
    (I : AllocationInstance K n m) (hK : 0 < K) (hdiv : K_new ∣ T) (subLen : Fin K → ℕ)
    (hsub_pos : ∀ k, 0 < subLen k) (hsum : ∑ k : Fin K, subLen k = K_new)
    (ω : Fin T → Fin n) :
    let epochLen : Fin K → ℕ := fun k ↦ subLen k * (T / K_new)
    let f := perArrivalEpochMap subLen hsub_pos hsum
    nonstationaryPerArrivalOfflineOpt I epochLen T ω =
      offlineOpt (perArrivalToStationaryInstance I f) T ω := by
  intro epochLen f
  have hKnew : 0 < K_new := by
    rw [← hsum]; exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨⟨0, hK⟩, Finset.mem_univ _, hsub_pos _⟩
  let I_new := perArrivalToStationaryInstance I f
  have hst := perArrivalEpochMap_strictMono subLen hsub_pos hsum
  have hinj := hst.injective
  have hcum (k : Fin K) : cumArrLen epochLen k = ((f k).1 + 1) * (T / K_new) := by
    rw [cumArrLen_def, perArrivalEpochMap_val_succ]
    simp only [epochLen, ← Finset.sum_mul]
  let prevSub (k : Fin K) : ℕ :=
    ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k' < k), subLen k'
  have hprev (k : Fin K) : prevArrLen epochLen k = prevSub k * (T / K_new) := by
    rw [prevArrLen_def]; simp only [prevSub, epochLen, ← Finset.sum_mul]
  have hprev_succ (k : Fin K) : prevSub k + subLen k = (f k).1 + 1 := by
    rw [perArrivalEpochMap_val_succ]
    have hflt : Finset.univ.filter (fun k' : Fin K ↦ k' ≤ k) =
        insert k (Finset.univ.filter (fun k' : Fin K ↦ k' < k)) := by
      ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      rw [le_iff_eq_or_lt]
    rw [hflt, Finset.sum_insert (by simp), add_comm]
  have hf_last : f ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ =
      ⟨K_new - 1, Nat.sub_lt hKnew zero_lt_one⟩ := by
    ext
    have h1 := perArrivalEpochMap_val_succ subLen hsub_pos hsum ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩
    have hflt : Finset.univ.filter (fun k' : Fin K ↦ k' ≤ ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩) =
        Finset.univ := by
      ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]; omega
    rw [hflt, hsum] at h1
    change (f ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩).1 + 1 = K_new at h1
    dsimp only; omega
  have hex_k (k' : Fin K_new) : ∃ k : Fin K, k' ≤ f k :=
    ⟨⟨K - 1, Nat.sub_lt hK zero_lt_one⟩, by rw [hf_last, Fin.le_def]; dsimp only; omega⟩
  classical
  let parent (k' : Fin K_new) : Fin K :=
    (Finset.univ.filter (fun k : Fin K ↦ k' ≤ f k)).min'
      (let ⟨k, hk⟩ := hex_k k'; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩)
  have hparent_le (k' : Fin K_new) (k : Fin K) : parent k' ≤ k ↔ k' ≤ f k := by
    have hmem := Finset.min'_mem (Finset.univ.filter (fun k : Fin K ↦ k' ≤ f k))
      (let ⟨k₀, hk₀⟩ := hex_k k'; ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩⟩)
    have hle_min := (Finset.mem_filter.mp hmem).2
    constructor
    · intro hle
      exact hle_min.trans (hst.monotone hle)
    · intro hk
      exact Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
  have hparent_eq (k' : Fin K_new) (k : Fin K) :
      parent k' = k ↔ prevSub k ≤ k'.1 ∧ k'.1 < (f k).1 + 1 := by
    have h1 : parent k' = k ↔ k' ≤ f k ∧ ∀ k₀ : Fin K, k₀ < k → ¬ k' ≤ f k₀ := by
      rw [le_antisymm_iff, hparent_le]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun k₀ hk₀ h ↦ not_le_of_gt hk₀
        (h2.trans ((hparent_le k' k₀).mpr h))⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, le_of_not_gt fun hlt ↦ h2 _ hlt ((hparent_le k' _).mp le_rfl)⟩⟩
    rw [h1]
    have h2 : (∀ k₀ : Fin K, k₀ < k → ¬ k' ≤ f k₀) ↔ prevSub k ≤ k'.1 := by
      by_cases hk0 : k.1 = 0
      · have hk_eq : k = ⟨0, hK⟩ := Fin.ext hk0
        subst hk_eq
        have hps0 : prevSub ⟨0, hK⟩ = 0 := by
          refine Finset.sum_eq_zero fun k₀ hk₀ ↦ ?_
          have hklt : k₀.1 < 0 := Fin.lt_def.mp (Finset.mem_filter.mp hk₀).2
          omega
        rw [hps0]
        exact ⟨fun _ ↦ Nat.zero_le _, fun _ k₀ hk₀ ↦
          absurd (Fin.lt_def.mp hk₀) (Nat.not_lt_zero _)⟩
      · let kprev : Fin K := ⟨k.1 - 1, by omega⟩
        have hps : prevSub k = (f kprev).1 + 1 := by
          rw [perArrivalEpochMap_val_succ]
          refine Finset.sum_congr (by
            ext q
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, kprev]
            rw [Fin.lt_def, Fin.le_def]
            dsimp only
            omega) fun _ _ ↦ rfl
        rw [hps]
        constructor
        · intro h
          have hnot := h kprev (Fin.lt_def.mpr (by dsimp only [kprev]; omega))
          rw [Fin.le_def] at hnot; omega
        · intro h k₀ hk₀ hle
          have hk₀_le : k₀ ≤ kprev := Fin.le_def.mpr (by
            have := Fin.lt_def.mp hk₀; dsimp only [kprev] at *; omega)
          have hle2 : k' ≤ f kprev := hle.trans (hst.monotone hk₀_le)
          rw [Fin.le_def] at hle2
          change (f kprev).1 + 1 ≤ k'.1 at h
          omega
    rw [h2, Fin.le_def]; omega
  have harr_eq (k : Fin K) (j : Fin n) :
      ∑ k' ∈ Finset.univ.filter (fun k' : Fin K_new ↦ parent k' = k),
          epochArrivalCount K_new ω k' j =
        arrivalCount ω (prevArrLen epochLen k) (cumArrLen epochLen k) j := by
    have hflt : Finset.univ.filter (fun k' : Fin K_new ↦ parent k' = k) =
        Finset.univ.filter (fun k' : Fin K_new ↦ prevSub k ≤ k'.1 ∧ k'.1 < (f k).1 + 1) := by
      ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hparent_eq]
    rw [hflt, hprev, hcum]
    exact sum_epochArrivalCount_interval hdiv ω j
  have hcost_conv (Z_new : Fin K_new → Fin n → Fin m → ℕ) :
      epochPlanTotalCost I_new T Z_new = nonstationaryEpochPlanTotalCost I epochLen
        (fun k j i ↦ ∑ k' ∈ Finset.univ.filter (fun k' : Fin K_new ↦ parent k' = k),
          Z_new k' j i) := by
    rw [epochPlanTotalCost_def, nonstationaryEpochPlanTotalCost_def]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      have hpart := Finset.sum_fiberwise Finset.univ parent (fun k' ↦ (Z_new k' j i : ℝ))
      push_cast
      exact hpart.symm
    · have hsplit : (Finset.univ : Finset (Fin K_new)) =
          Finset.biUnion Finset.univ (fun k : Fin K ↦ ({f k} : Finset (Fin K_new))) ∪
          Finset.univ.filter (fun k' : Fin K_new ↦ k' ∉ Set.range f) := by
        ext k'; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion,
          Finset.mem_singleton, Finset.mem_filter, true_and, Set.mem_range, eq_comm, em]
      have hdisj : Disjoint
          (Finset.biUnion Finset.univ (fun k : Fin K ↦ ({f k} : Finset (Fin K_new))))
          (Finset.univ.filter (fun k' : Fin K_new ↦ k' ∉ Set.range f)) := by
        rw [Finset.disjoint_left]; intro k' h1 h2
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_singleton, true_and] at h1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range] at h2
        exact h2 (let ⟨k, hk⟩ := h1; ⟨k, hk.symm⟩)
      let term : Fin K_new → ℝ := fun k' ↦ ∑ i : Fin m,
        (((k'.1 + 1) * (T / K_new) : ℕ) : ℝ) * I_new.devCost k' i
          ((∑ k'' : Fin K_new, if k''.1 ≤ k'.1 then ∑ j : Fin n, Z_new k'' j i else 0 : ℝ) /
            (((k'.1 + 1) * (T / K_new) : ℕ) : ℝ))
      have houter : ∑ k' : Fin K_new, term k' =
          (∑ k' ∈ Finset.univ.biUnion (fun k : Fin K ↦ ({f k} : Finset (Fin K_new))), term k') +
          (∑ k' ∈ Finset.univ.filter (fun k' : Fin K_new ↦ k' ∉ Set.range f), term k') := by
        rw [← Finset.sum_union hdisj]
        exact Finset.sum_congr hsplit fun _ _ ↦ rfl
      have hzero : (∑ k' ∈ Finset.univ.filter (fun k' : Fin K_new ↦ k' ∉ Set.range f),
          term k') = 0 :=
        Finset.sum_eq_zero fun k' hk' ↦ Finset.sum_eq_zero fun i _ ↦ by
          rw [perArrivalToStationaryInstance_devCost_not_mem I f (Finset.mem_filter.mp hk').2,
            mul_zero]
      change (∑ k' : Fin K_new, term k') = _
      rw [houter, hzero, add_zero, Finset.sum_biUnion]
      · simp only [Finset.sum_singleton, term]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hcum k, perArrivalToStationaryInstance_devCost_map I hinj]
        congr 3
        have hfib : (∑ k' : Fin K_new, if k'.1 ≤ (f k).1 then ∑ j : Fin n, Z_new k' j i else 0) =
            ∑ k₀ : Fin K, if k₀ ≤ k then ∑ j : Fin n,
              ∑ k' ∈ Finset.univ.filter (fun k' : Fin K_new ↦ parent k' = k₀),
                Z_new k' j i else 0 := by
          rw [← Finset.sum_filter]
          have hflt1 : Finset.univ.filter (fun k' : Fin K_new ↦ k'.1 ≤ (f k).1) =
              Finset.univ.filter (fun k' : Fin K_new ↦ parent k' ≤ k) := by
            ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hparent_le, Fin.le_def]
          rw [hflt1, ← Finset.sum_filter]
          have hfb := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun k' : Fin K_new ↦
              parent k' ≤ k)) (t := Finset.univ.filter (fun k₀ : Fin K ↦ k₀ ≤ k))
            (g := parent) (f := fun k' ↦ ∑ j : Fin n, Z_new k' j i)
            fun k' hk' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk').2⟩
          rw [← hfb]
          refine Finset.sum_congr rfl fun k₀ hk₀ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext k'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ⟨_, hpk⟩; exact hpk
          · intro hpk; exact ⟨hpk ▸ (Finset.mem_filter.mp hk₀).2, hpk⟩
        exact_mod_cast hfib
      · intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_singleton]
        exact fun h ↦ hne (hinj h)
  have hfin_nonstat : {Z : Fin K → Fin n → Fin m → ℕ |
      IsFeasibleNonstationaryOfflinePlan I epochLen T ω Z}.Finite :=
    (Set.Finite.pi' fun _ ↦ Set.Finite.pi' fun _ ↦ Set.Finite.pi' fun _ ↦
      Set.finite_Iic T).subset fun Z hZ k j i ↦
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
          ((hZ.1 k j).trans (by
            rw [arrivalCount_def]
            exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin T)))
  have hne_nonstat : (nonstationaryEpochPlanTotalCost I epochLen ''
      {Z | IsFeasibleNonstationaryOfflinePlan I epochLen T ω Z}).Nonempty :=
    ⟨nonstationaryEpochPlanTotalCost I epochLen 0, 0, by simp, rfl⟩
  have hbdd_nonstat : BddBelow (nonstationaryEpochPlanTotalCost I epochLen ''
      {Z | IsFeasibleNonstationaryOfflinePlan I epochLen T ω Z}) :=
    (hfin_nonstat.image _).bddBelow
  have hbdd_stat : BddBelow (epochPlanTotalCost I_new T ''
      {Z | IsFeasibleOfflinePlan I_new T ω Z}) :=
    ((finite_isFeasibleOfflinePlan I_new T ω).image _).bddBelow
  refine le_antisymm ?_ ?_
  · obtain ⟨Z_new, hZ_new, hmin⟩ := exists_isMinOn_offlineOpt I_new T ω
    rw [isFeasibleOfflinePlan_iff] at hZ_new
    rw [← hmin, hcost_conv]
    rw [nonstationaryPerArrivalOfflineOpt_def]
    refine csInf_le hbdd_nonstat ⟨_, ⟨fun k j ↦ ?_, fun k j i hi ↦ ?_⟩, rfl⟩
    · rw [Finset.sum_comm, ← harr_eq k j]
      exact Finset.sum_le_sum fun k' _ ↦ hZ_new.1 k' j
    · exact Finset.sum_eq_zero fun k' _ ↦ hZ_new.2 k' j i hi
  · rw [nonstationaryPerArrivalOfflineOpt_def]
    refine le_csInf hne_nonstat ?_
    rintro _ ⟨Z, hZ, rfl⟩
    change IsFeasibleNonstationaryOfflinePlan I epochLen T ω Z at hZ
    rw [isFeasibleNonstationaryOfflinePlan_iff] at hZ
    have hsplit (k : Fin K) (j : Fin n) : ∃ split : Fin K_new → Fin m → ℕ,
        (∀ k' ∈ Finset.univ.filter (fun k' : Fin K_new ↦ parent k' = k),
          ∑ i : Fin m, split k' i ≤ epochArrivalCount K_new ω k' j) ∧
        (∀ i : Fin m, ∑ k' ∈ Finset.univ.filter (fun k' : Fin K_new ↦ parent k' = k),
          split k' i = Z k j i) ∧
        (∀ k' ∈ Finset.univ.filter (fun k' : Fin K_new ↦ parent k' = k), ∀ i : Fin m,
          Z k j i = 0 → split k' i = 0) :=
      exists_nat_split_of_sum_le (Finset.univ.filter (fun k' : Fin K_new ↦ parent k' = k))
        (fun k' ↦ epochArrivalCount K_new ω k' j) (Z k j)
        ((hZ.1 k j).trans_eq (harr_eq k j).symm)
    choose sp hsp_cap hsp_req hsp_zero using hsplit
    let Z_new : Fin K_new → Fin n → Fin m → ℕ := fun k' j i ↦ sp (parent k') j k' i
    have hZ_new_feas : IsFeasibleOfflinePlan I_new T ω Z_new := by
      rw [isFeasibleOfflinePlan_iff]
      refine ⟨fun k' j ↦ ?_, fun k' j i hi ↦ ?_⟩
      · exact hsp_cap (parent k') j k' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      · exact hsp_zero (parent k') j k' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) i
          (hZ.2 (parent k') j i hi)
    refine (offlineOpt_le_of_isFeasibleOfflinePlan I_new T ω hZ_new_feas).trans_eq ?_
    rw [hcost_conv Z_new]
    congr 1; ext k j i
    exact Finset.sum_congr rfl (fun k' hk' ↦ by
      simp only [Z_new, (Finset.mem_filter.mp hk').2]) |>.trans (hsp_req k j i)

/-- **Corollary 1 (`cor:reduc-1`)**: Running Algorithm 2 on the stationary sub-epoch reduction
`I_new` achieves `O(K_new ^ (5 / 2) * √T)` expected regret on the nonstationary per-arrival
instance `I`. -/
theorem cor_reduc_1 {K K_new n m : ℕ} (I : AllocationInstance K n m) (hK : 0 < K)
    (subLen : Fin K → ℕ) (hsub_pos : ∀ k, 0 < subLen k) (hsum : ∑ k : Fin K, subLen k = K_new)
    {p : Fin n → ℝ} (hp : IsProbDist p) (μInit : Fin K_new → Fin m → ℝ)
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)] {P : ∀ T, Measure (Ω T)}
    {arr : ∀ T, Fin T → Ω T → Fin n}
    (hj_iid : ∀ T, K_new ∣ T → 0 < T / K_new → IsIIDArrivals (P T) hp (arr T))
    {η : ℕ → ℝ} (hη_pos : ∀ᶠ T in atTop ⊓ 𝓟 {T : ℕ | K_new ∣ T}, 0 < η T)
    (hη_theta : η =Θ[atTop ⊓ 𝓟 {T : ℕ | K_new ∣ T}]
      (fun T : ℕ ↦ Real.sqrt ((K_new : ℝ) / (T : ℝ)))) :
    let f := perArrivalEpochMap subLen hsub_pos hsum
    let I_new := perArrivalToStationaryInstance I f
    (fun T : ℕ ↦ if hdiv : K_new ∣ T then
        ∫ s, nonstationaryPerArrivalRegret I (fun k ↦ subLen k * (T / K_new)) T
          (fun t ↦ arr T t s)
          (canonicalProxyDualTraj I_new T hdiv (η T) μInit (fun t ↦ arr T t s)).x ∂(P T)
      else 0) =O[atTop ⊓ 𝓟 {T : ℕ | K_new ∣ T}]
        (fun T : ℕ ↦ (K_new : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt (T : ℝ)) := by
  intro f I_new
  have hKnew : 0 < K_new := by
    rw [← hsum]; exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨⟨0, hK⟩, Finset.mem_univ _, hsub_pos _⟩
  have hreg_eq : (fun T : ℕ ↦ if hdiv : K_new ∣ T then
        ∫ s, nonstationaryPerArrivalRegret I (fun k ↦ subLen k * (T / K_new)) T
          (fun t ↦ arr T t s)
          (canonicalProxyDualTraj I_new T hdiv (η T) μInit (fun t ↦ arr T t s)).x ∂(P T)
      else 0) =
      fun T : ℕ ↦ if hdiv : K_new ∣ T then
        ∫ s, regret I_new T (fun t ↦ arr T t s)
          (canonicalProxyDualTraj I_new T hdiv (η T) μInit (fun t ↦ arr T t s)).x ∂(P T)
      else 0 := by
    ext T; split_ifs with hdiv
    · congr 1; ext s
      rw [nonstationaryPerArrivalRegret_def, regret_def,
        prop_reduc_1 I subLen hsub_pos hsum,
        nonstationaryPerArrivalOfflineOpt_eq_offlineOpt I hK hdiv subLen hsub_pos hsum]
    · rfl
  rw [hreg_eq]
  exact thm_regret I_new hKnew hp μInit hj_iid hη_pos hη_theta

/-! ### Per-period targets (`prop:reduc-2`, `cor:reduc-2`) and domain counterexamples -/

/-- Total cost under nonstationary arrival lengths `epochLen` and per-period targets
(`eq:nonstat-cost-per-period`). -/
noncomputable def perPeriodTotalCost {K n m : ℕ} (cost : Fin n → Fin m → ℝ)
    (devCost : Fin K → Fin m → ℝ → ℝ) (epochLen : Fin K → ℕ) (T : ℕ)
    (ω : Fin T → Fin n) (x : Fin T → Fin m → ℕ) : ℝ :=
  (∑ j : Fin n, ∑ i : Fin m, cost j i * (typePeriodCount ω x 0 T j i : ℝ)) +
    ∑ k : Fin K, ∑ i : Fin m, (((k.1 + 1 : ℝ) * (T : ℝ)) / (K : ℝ)) *
      devCost k i ((resPeriodCount x 0 (cumArrLen epochLen k) i : ℝ) /
        (((k.1 + 1 : ℝ) * (T : ℝ)) / (K : ℝ)))

/-- Unfolding formula for `perPeriodTotalCost`. -/
lemma perPeriodTotalCost_def {K n m : ℕ} (cost : Fin n → Fin m → ℝ)
    (devCost : Fin K → Fin m → ℝ → ℝ) (epochLen : Fin K → ℕ) (T : ℕ)
    (ω : Fin T → Fin n) (x : Fin T → Fin m → ℕ) :
    perPeriodTotalCost cost devCost epochLen T ω x =
      (∑ j : Fin n, ∑ i : Fin m, cost j i * (typePeriodCount ω x 0 T j i : ℝ)) +
        ∑ k : Fin K, ∑ i : Fin m, (((k.1 + 1 : ℝ) * (T : ℝ)) / (K : ℝ)) *
          devCost k i ((resPeriodCount x 0 (cumArrLen epochLen k) i : ℝ) /
            (((k.1 + 1 : ℝ) * (T : ℝ)) / (K : ℝ))) := by rfl

/-- When `K ∣ T`, the per-period denominator `((k + 1) * T) / K` agrees with
`((k + 1) * (T / K) : ℕ)`. -/
lemma perPeriodTotalCost_eq_natDiv_of_dvd {K n m T : ℕ} (hK : 0 < K) (hdiv : K ∣ T)
    (cost : Fin n → Fin m → ℝ) (devCost : Fin K → Fin m → ℝ → ℝ)
    (epochLen : Fin K → ℕ) (ω : Fin T → Fin n) (x : Fin T → Fin m → ℕ) :
    perPeriodTotalCost cost devCost epochLen T ω x =
      (∑ j : Fin n, ∑ i : Fin m, cost j i * (typePeriodCount ω x 0 T j i : ℝ)) +
        ∑ k : Fin K, ∑ i : Fin m, (((k.1 + 1) * (T / K) : ℕ) : ℝ) *
          devCost k i ((resPeriodCount x 0 (cumArrLen epochLen k) i : ℝ) /
            (((k.1 + 1) * (T / K) : ℕ) : ℝ)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hKM : (K : ℝ) * ((T / K : ℕ) : ℝ) = (T : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdiv
  have hwt (k : Fin K) :
      (((k.1 + 1 : ℝ) * (T : ℝ)) / (K : ℝ)) = (((k.1 + 1) * (T / K) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hKpos.ne']
    linarith
  rw [perPeriodTotalCost_def]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hwt k]

/-- Rescaled per-arrival deviation cost
`g̃_{ki}(a) = ((k+1)/K / l_{≤k}) g_{ki}((l_{≤k}/((k+1)/K)) a)` from Appendix B.2. -/
noncomputable def perPeriodRescaledDevCost {K m : ℕ} (devCost : Fin K → Fin m → ℝ → ℝ)
    (l : Fin K → ℝ) (k : Fin K) (i : Fin m) (a : ℝ) : ℝ :=
  (((k.1 + 1 : ℝ) / (K : ℝ)) / cumFrac l k) *
    devCost k i ((cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ))) * a)

/-- Unfolding formula for `perPeriodRescaledDevCost`. -/
lemma perPeriodRescaledDevCost_def {K m : ℕ} (devCost : Fin K → Fin m → ℝ → ℝ)
    (l : Fin K → ℝ) (k : Fin K) (i : Fin m) (a : ℝ) :
    perPeriodRescaledDevCost devCost l k i a =
      (((k.1 + 1 : ℝ) / (K : ℝ)) / cumFrac l k) *
        devCost k i ((cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ))) * a) := by rfl

/-- **Proposition 5 (`prop:reduc-2`)**: Exact algebraic equivalence between per-period total cost
and per-arrival total cost with rescaled deviation cost `perPeriodRescaledDevCost`. -/
theorem prop_reduc_2 {K n m T : ℕ} (cost : Fin n → Fin m → ℝ) (devCost : Fin K → Fin m → ℝ → ℝ)
    (l : Fin K → ℝ) (hl : ∀ k, 0 < l k) (epochLen : Fin K → ℕ)
    (hlen : ∀ k, (epochLen k : ℝ) = l k * (T : ℝ)) (ω : Fin T → Fin n)
    (x : Fin T → Fin m → ℕ) :
    perPeriodTotalCost cost devCost epochLen T ω x =
      (∑ j : Fin n, ∑ i : Fin m, cost j i * (typePeriodCount ω x 0 T j i : ℝ)) +
        ∑ k : Fin K, ∑ i : Fin m, (cumArrLen epochLen k : ℝ) *
          perPeriodRescaledDevCost devCost l k i
            ((resPeriodCount x 0 (cumArrLen epochLen k) i : ℝ) /
              (cumArrLen epochLen k : ℝ)) := by
  rw [perPeriodTotalCost_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hcum_eq : (cumArrLen epochLen k : ℝ) = cumFrac l k * (T : ℝ) :=
    cast_cumArrLen_eq hlen k
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · simp [hcum_eq]
  · have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
    have hTposR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hTpos
    have hcf : 0 < cumFrac l k := cumFrac_pos hl k
    have hkT_eq : (((k.1 + 1 : ℝ) * (T : ℝ)) / (K : ℝ)) =
        ((k.1 + 1 : ℝ) / (K : ℝ)) * (T : ℝ) := by ring
    rw [perPeriodRescaledDevCost_def, hcum_eq, hkT_eq]
    have hscale1 : (cumFrac l k * (T : ℝ)) * (((k.1 + 1 : ℝ) / (K : ℝ)) / cumFrac l k) =
        ((k.1 + 1 : ℝ) / (K : ℝ)) * (T : ℝ) := by
      field_simp [hcf.ne', hKpos.ne']
    have hscale2 : (cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ))) *
        ((resPeriodCount x 0 (cumArrLen epochLen k) i : ℝ) / (cumFrac l k * (T : ℝ))) =
        (resPeriodCount x 0 (cumArrLen epochLen k) i : ℝ) /
          (((k.1 + 1 : ℝ) / (K : ℝ)) * (T : ℝ)) := by
      field_simp [hcf.ne', hKpos.ne', hTposR.ne']
    rw [← mul_assoc, hscale1, hscale2]

/-- Per-period offline plan cost with deviation functions `devCost`. -/
noncomputable def perPeriodEpochPlanTotalCost {K n m : ℕ} (cost : Fin n → Fin m → ℝ)
    (devCost : Fin K → Fin m → ℝ → ℝ) (T : ℕ) (Z : Fin K → Fin n → Fin m → ℕ) : ℝ :=
  (∑ j : Fin n, ∑ i : Fin m, cost j i * (∑ k : Fin K, Z k j i : ℝ)) +
    ∑ k : Fin K, ∑ i : Fin m, (((k.1 + 1 : ℝ) * (T : ℝ)) / (K : ℝ)) * devCost k i
      ((∑ k' : Fin K, if k' ≤ k then ∑ j : Fin n, Z k' j i else 0 : ℝ) /
        (((k.1 + 1 : ℝ) * (T : ℝ)) / (K : ℝ)))

/-- Unfolding formula for `perPeriodEpochPlanTotalCost`. -/
lemma perPeriodEpochPlanTotalCost_def {K n m : ℕ} (cost : Fin n → Fin m → ℝ)
    (devCost : Fin K → Fin m → ℝ → ℝ) (T : ℕ) (Z : Fin K → Fin n → Fin m → ℕ) :
    perPeriodEpochPlanTotalCost cost devCost T Z =
      (∑ j : Fin n, ∑ i : Fin m, cost j i * (∑ k : Fin K, Z k j i : ℝ)) +
        ∑ k : Fin K, ∑ i : Fin m, (((k.1 + 1 : ℝ) * (T : ℝ)) / (K : ℝ)) * devCost k i
          ((∑ k' : Fin K, if k' ≤ k then ∑ j : Fin n, Z k' j i else 0 : ℝ) /
            (((k.1 + 1 : ℝ) * (T : ℝ)) / (K : ℝ))) := by rfl

/-- Rescaled per-arrival `AllocationInstance` constructed from per-period data under the domain
guard `ρ_{ki} ≤ l_{≤k} / ((k+1)/K)` and extended convexity/Lipschitz regularity on
`[0, max 1 (l_{≤k} / ((k+1)/K))]`. -/
noncomputable def perPeriodToPerArrivalInstance {K n m : ℕ} (hK : 0 < K)
    (cost : Fin n → Fin m → ℝ) (allowed : Fin n → Finset (Fin m))
    (target : Fin K → Fin m → ℝ) (devCost : Fin K → Fin m → ℝ → ℝ)
    (L : ℝ) (hL : 0 ≤ L) (l : Fin K → ℝ) (hl : ∀ k, 0 < l k)
    (htarget_nn : ∀ k i, 0 ≤ target k i)
    (htarget_le : ∀ k i, target k i ≤ cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ)))
    (hnonneg : ∀ k i a,
      a ∈ Set.Icc (0 : ℝ) (max 1 (cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ)))) →
      0 ≤ devCost k i a)
    (hconvex : ∀ k i,
      ConvexOn ℝ (Set.Icc (0 : ℝ) (max 1 (cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ)))))
        (devCost k i))
    (hlip : ∀ k i, LipschitzOnWith L.toNNReal (devCost k i)
      (Set.Icc (0 : ℝ) (max 1 (cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ))))))
    (htarget_zero : ∀ k i, devCost k i (target k i) = 0) : AllocationInstance K n m where
  cost := cost
  allowed := allowed
  target k i := (((k.1 + 1 : ℝ) / (K : ℝ)) / cumFrac l k) * target k i
  target_mem_Icc k i := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hcf : 0 < cumFrac l k := cumFrac_pos hl k
    have hrate : 0 < (k.1 + 1 : ℝ) / (K : ℝ) := by positivity
    refine ⟨mul_nonneg (div_nonneg hrate.le hcf.le) (htarget_nn k i), ?_⟩
    calc (((k.1 + 1 : ℝ) / (K : ℝ)) / cumFrac l k) * target k i
        ≤ (((k.1 + 1 : ℝ) / (K : ℝ)) / cumFrac l k) * (cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ))) :=
          mul_le_mul_of_nonneg_left (htarget_le k i) (div_nonneg hrate.le hcf.le)
      _ = 1 := by field_simp [hcf.ne', hrate.ne']
  devCost := perPeriodRescaledDevCost devCost l
  lipschitzBound := L
  lipschitzBound_nonneg := hL
  devCost_nonneg k i a ha := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hcf : 0 < cumFrac l k := cumFrac_pos hl k
    have hrate : 0 < (k.1 + 1 : ℝ) / (K : ℝ) := by positivity
    have hscale : 0 < cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ)) := div_pos hcf hrate
    have harg : (cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ))) * a ∈
        Set.Icc (0 : ℝ) (max 1 (cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ)))) :=
      ⟨mul_nonneg hscale.le ha.1,
        (mul_le_of_le_one_right hscale.le ha.2).trans (le_max_right _ _)⟩
    exact mul_nonneg (div_nonneg hrate.le hcf.le) (hnonneg k i _ harg)
  devCost_convex k i := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hcf : 0 < cumFrac l k := cumFrac_pos hl k
    have hrate : 0 < (k.1 + 1 : ℝ) / (K : ℝ) := by positivity
    let α : ℝ := cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ))
    have hα : 0 < α := div_pos hcf hrate
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' : α * x ∈ Set.Icc (0 : ℝ) (max 1 α) :=
      ⟨mul_nonneg hα.le hx.1, (mul_le_of_le_one_right hα.le hx.2).trans (le_max_right _ _)⟩
    have hy' : α * y ∈ Set.Icc (0 : ℝ) (max 1 α) :=
      ⟨mul_nonneg hα.le hy.1, (mul_le_of_le_one_right hα.le hy.2).trans (le_max_right _ _)⟩
    have hc := (hconvex k i).2 hx' hy' ha hb hab
    simp only [perPeriodRescaledDevCost, smul_eq_mul] at hc ⊢
    rw [show α * (a * x + b * y) = a * (α * x) + b * (α * y) by ring]
    have hinv : 0 ≤ ((k.1 + 1 : ℝ) / (K : ℝ)) / cumFrac l k := div_nonneg hrate.le hcf.le
    calc (((k.1 + 1 : ℝ) / (K : ℝ)) / cumFrac l k) * devCost k i (a * (α * x) + b * (α * y))
        ≤ (((k.1 + 1 : ℝ) / (K : ℝ)) / cumFrac l k) *
            (a * devCost k i (α * x) + b * devCost k i (α * y)) :=
          mul_le_mul_of_nonneg_left hc hinv
      _ = _ := by ring
  devCost_lipschitz k i := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hcf : 0 < cumFrac l k := cumFrac_pos hl k
    have hrate : 0 < (k.1 + 1 : ℝ) / (K : ℝ) := by positivity
    let α : ℝ := cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ))
    have hα : 0 < α := div_pos hcf hrate
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro a ha b hb
    have ha' : α * a ∈ Set.Icc (0 : ℝ) (max 1 α) :=
      ⟨mul_nonneg hα.le ha.1, (mul_le_of_le_one_right hα.le ha.2).trans (le_max_right _ _)⟩
    have hb' : α * b ∈ Set.Icc (0 : ℝ) (max 1 α) :=
      ⟨mul_nonneg hα.le hb.1, (mul_le_of_le_one_right hα.le hb.2).trans (le_max_right _ _)⟩
    have hd := (hlip k i).dist_le_mul _ ha' _ hb'
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL] at hd
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL]
    simp only [perPeriodRescaledDevCost]
    have hinv : 0 < ((k.1 + 1 : ℝ) / (K : ℝ)) / cumFrac l k := div_pos hrate hcf
    rw [← mul_sub, abs_mul, abs_of_pos hinv]
    calc (((k.1 + 1 : ℝ) / (K : ℝ)) / cumFrac l k) * |devCost k i (α * a) - devCost k i (α * b)|
        ≤ (((k.1 + 1 : ℝ) / (K : ℝ)) / cumFrac l k) * (L * |α * a - α * b|) :=
          mul_le_mul_of_nonneg_left hd hinv.le
      _ = (((k.1 + 1 : ℝ) / (K : ℝ)) / cumFrac l k) * (L * (α * |a - b|)) := by
          rw [← mul_sub, abs_mul, abs_of_pos hα]
      _ = L * |a - b| := by
          dsimp only [α]; field_simp [hcf.ne', hrate.ne']
  devCost_target k i := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hcf : 0 < cumFrac l k := cumFrac_pos hl k
    have hrate : 0 < (k.1 + 1 : ℝ) / (K : ℝ) := by positivity
    simp only [perPeriodRescaledDevCost]
    rw [show (cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ))) *
        ((((k.1 + 1 : ℝ) / (K : ℝ)) / cumFrac l k) * target k i) = target k i by
      field_simp [hcf.ne', hrate.ne'], htarget_zero, mul_zero]

/-- Cost matrix of `perPeriodToPerArrivalInstance`. -/
@[simp]
lemma perPeriodToPerArrivalInstance_cost {K n m : ℕ} (hK : 0 < K) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) (target : Fin K → Fin m → ℝ)
    (devCost : Fin K → Fin m → ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (l : Fin K → ℝ) (hl : ∀ k, 0 < l k)
    (htarget_nn : ∀ k i, 0 ≤ target k i)
    (htarget_le : ∀ k i, target k i ≤ cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ)))
    (hnonneg : ∀ k i a,
      a ∈ Set.Icc (0 : ℝ) (max 1 (cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ)))) →
      0 ≤ devCost k i a)
    (hconvex : ∀ k i,
      ConvexOn ℝ (Set.Icc (0 : ℝ) (max 1 (cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ)))))
        (devCost k i))
    (hlip : ∀ k i, LipschitzOnWith L.toNNReal (devCost k i)
      (Set.Icc (0 : ℝ) (max 1 (cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ))))))
    (htarget_zero : ∀ k i, devCost k i (target k i) = 0) :
    (perPeriodToPerArrivalInstance hK cost allowed target devCost L hL l hl htarget_nn htarget_le
      hnonneg hconvex hlip htarget_zero).cost = cost := by rfl

/-- Allowed resource sets of `perPeriodToPerArrivalInstance`. -/
@[simp]
lemma perPeriodToPerArrivalInstance_allowed {K n m : ℕ} (hK : 0 < K) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) (target : Fin K → Fin m → ℝ)
    (devCost : Fin K → Fin m → ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (l : Fin K → ℝ) (hl : ∀ k, 0 < l k)
    (htarget_nn : ∀ k i, 0 ≤ target k i)
    (htarget_le : ∀ k i, target k i ≤ cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ)))
    (hnonneg : ∀ k i a,
      a ∈ Set.Icc (0 : ℝ) (max 1 (cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ)))) →
      0 ≤ devCost k i a)
    (hconvex : ∀ k i,
      ConvexOn ℝ (Set.Icc (0 : ℝ) (max 1 (cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ)))))
        (devCost k i))
    (hlip : ∀ k i, LipschitzOnWith L.toNNReal (devCost k i)
      (Set.Icc (0 : ℝ) (max 1 (cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ))))))
    (htarget_zero : ∀ k i, devCost k i (target k i) = 0) :
    (perPeriodToPerArrivalInstance hK cost allowed target devCost L hL l hl htarget_nn htarget_le
      hnonneg hconvex hlip htarget_zero).allowed = allowed := by rfl

/-- Rescaled deviation cost of `perPeriodToPerArrivalInstance`. -/
@[simp]
lemma perPeriodToPerArrivalInstance_devCost {K n m : ℕ} (hK : 0 < K) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) (target : Fin K → Fin m → ℝ)
    (devCost : Fin K → Fin m → ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (l : Fin K → ℝ) (hl : ∀ k, 0 < l k)
    (htarget_nn : ∀ k i, 0 ≤ target k i)
    (htarget_le : ∀ k i, target k i ≤ cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ)))
    (hnonneg : ∀ k i a,
      a ∈ Set.Icc (0 : ℝ) (max 1 (cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ)))) →
      0 ≤ devCost k i a)
    (hconvex : ∀ k i,
      ConvexOn ℝ (Set.Icc (0 : ℝ) (max 1 (cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ)))))
        (devCost k i))
    (hlip : ∀ k i, LipschitzOnWith L.toNNReal (devCost k i)
      (Set.Icc (0 : ℝ) (max 1 (cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ))))))
    (htarget_zero : ∀ k i, devCost k i (target k i) = 0) :
    (perPeriodToPerArrivalInstance hK cost allowed target devCost L hL l hl htarget_nn htarget_le
      hnonneg hconvex hlip htarget_zero).devCost = perPeriodRescaledDevCost devCost l := by rfl

/-- **Corollary 2 (`cor:reduc-2`)**: Running Algorithm 2 on the stationary sub-epoch reduction of
the rescaled per-arrival instance `perPeriodToPerArrivalInstance` achieves `O(K_new ^ (5 / 2) * √T)`
expected regret in the nonstationary per-period setting. -/
theorem cor_reduc_2 {K K_new n m : ℕ} (hK : 0 < K) (cost : Fin n → Fin m → ℝ)
    (allowed : Fin n → Finset (Fin m)) (target : Fin K → Fin m → ℝ)
    (devCost : Fin K → Fin m → ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (l : Fin K → ℝ) (hl : ∀ k, 0 < l k)
    (hl_sum : ∑ k : Fin K, l k = 1) (l_new : ℝ) (hl_new : 0 < l_new)
    (hKnew_eq : (K_new : ℝ) * l_new = 1) (subLen : Fin K → ℕ) (hsub_pos : ∀ k, 0 < subLen k)
    (hsub : ∀ k, l k = (subLen k : ℝ) * l_new) (htarget_nn : ∀ k i, 0 ≤ target k i)
    (htarget_le : ∀ k i, target k i ≤ cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ)))
    (hnonneg : ∀ k i a,
      a ∈ Set.Icc (0 : ℝ) (max 1 (cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ)))) →
      0 ≤ devCost k i a)
    (hconvex : ∀ k i,
      ConvexOn ℝ (Set.Icc (0 : ℝ) (max 1 (cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ)))))
        (devCost k i))
    (hlip : ∀ k i, LipschitzOnWith L.toNNReal (devCost k i)
      (Set.Icc (0 : ℝ) (max 1 (cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ))))))
    (htarget_zero : ∀ k i, devCost k i (target k i) = 0)
    {p : Fin n → ℝ} (hp : IsProbDist p) (μInit : Fin K_new → Fin m → ℝ)
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)] {P : ∀ T, Measure (Ω T)}
    {arr : ∀ T, Fin T → Ω T → Fin n}
    (hj_iid : ∀ T, K_new ∣ T → 0 < T / K_new → IsIIDArrivals (P T) hp (arr T))
    {η : ℕ → ℝ} (hη_pos : ∀ᶠ T in atTop ⊓ 𝓟 {T : ℕ | K_new ∣ T}, 0 < η T)
    (hη_theta : η =Θ[atTop ⊓ 𝓟 {T : ℕ | K_new ∣ T}]
      (fun T : ℕ ↦ Real.sqrt ((K_new : ℝ) / (T : ℝ)))) :
    let hsum := sum_subLen_eq hl_sum hl_new hKnew_eq hsub
    let I_pa := perPeriodToPerArrivalInstance hK cost allowed target devCost L hL l hl
      htarget_nn htarget_le hnonneg hconvex hlip htarget_zero
    let f := perArrivalEpochMap subLen hsub_pos hsum
    let I_new := perArrivalToStationaryInstance I_pa f
    (fun T : ℕ ↦ if hdiv : K_new ∣ T then
        let epochLen : Fin K → ℕ := fun k ↦ subLen k * (T / K_new)
        ∫ s, (perPeriodTotalCost cost devCost epochLen T (fun t ↦ arr T t s)
            (canonicalProxyDualTraj I_new T hdiv (η T) μInit (fun t ↦ arr T t s)).x -
          sInf (perPeriodEpochPlanTotalCost cost devCost T ''
            {Z | IsFeasibleNonstationaryOfflinePlan I_pa epochLen T (fun t ↦ arr T t s) Z}))
          ∂(P T)
      else 0) =O[atTop ⊓ 𝓟 {T : ℕ | K_new ∣ T}]
        (fun T : ℕ ↦ (K_new : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt (T : ℝ)) := by
  intro hsum I_pa f I_new
  have hreg_eq : (fun T : ℕ ↦ if hdiv : K_new ∣ T then
        let epochLen : Fin K → ℕ := fun k ↦ subLen k * (T / K_new)
        ∫ s, (perPeriodTotalCost cost devCost epochLen T (fun t ↦ arr T t s)
            (canonicalProxyDualTraj I_new T hdiv (η T) μInit (fun t ↦ arr T t s)).x -
          sInf (perPeriodEpochPlanTotalCost cost devCost T ''
            {Z | IsFeasibleNonstationaryOfflinePlan I_pa epochLen T (fun t ↦ arr T t s) Z}))
          ∂(P T)
      else 0) =
      fun T : ℕ ↦ if hdiv : K_new ∣ T then
        ∫ s, nonstationaryPerArrivalRegret I_pa (fun k ↦ subLen k * (T / K_new)) T
          (fun t ↦ arr T t s)
          (canonicalProxyDualTraj I_new T hdiv (η T) μInit (fun t ↦ arr T t s)).x ∂(P T)
      else 0 := by
    ext T
    split_ifs with hdiv
    · dsimp only
      congr 1; ext s
      let epochLen : Fin K → ℕ := fun k ↦ subLen k * (T / K_new)
      have hlen (k : Fin K) : (epochLen k : ℝ) = l k * (T : ℝ) := by
        have hKM : (K_new : ℝ) * ((T / K_new : ℕ) : ℝ) = (T : ℝ) :=
          by exact_mod_cast Nat.mul_div_cancel' hdiv
        have hTK : ((T / K_new : ℕ) : ℝ) = l_new * (T : ℝ) := by
          calc ((T / K_new : ℕ) : ℝ) = (1 : ℝ) * ((T / K_new : ℕ) : ℝ) := (one_mul _).symm
            _ = ((K_new : ℝ) * l_new) * ((T / K_new : ℕ) : ℝ) := by rw [hKnew_eq]
            _ = l_new * ((K_new : ℝ) * ((T / K_new : ℕ) : ℝ)) := by ring
            _ = l_new * (T : ℝ) := by rw [hKM]
        dsimp only [epochLen]
        rw [Nat.cast_mul, hsub k, hTK]
        ring
      have htot : perPeriodTotalCost cost devCost epochLen T (fun t ↦ arr T t s)
            (canonicalProxyDualTraj I_new T hdiv (η T) μInit (fun t ↦ arr T t s)).x =
          nonstationaryPerArrivalTotalCost I_pa epochLen T (fun t ↦ arr T t s)
            (canonicalProxyDualTraj I_new T hdiv (η T) μInit (fun t ↦ arr T t s)).x :=
        prop_reduc_2 cost devCost l hl epochLen hlen _ _
      have hplan (Z : Fin K → Fin n → Fin m → ℕ) :
          perPeriodEpochPlanTotalCost cost devCost T Z =
            nonstationaryEpochPlanTotalCost I_pa epochLen Z := by
        rw [perPeriodEpochPlanTotalCost_def, nonstationaryEpochPlanTotalCost_def]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hcum_eq : (cumArrLen epochLen k : ℝ) = cumFrac l k * (T : ℝ) :=
          cast_cumArrLen_eq hlen k
        rcases Nat.eq_zero_or_pos T with rfl | hTpos
        · simp [hcum_eq]
        · have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
          have hTposR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hTpos
          have hcf : 0 < cumFrac l k := cumFrac_pos hl k
          have hkT_eq : (((k.1 + 1 : ℝ) * (T : ℝ)) / (K : ℝ)) =
              ((k.1 + 1 : ℝ) / (K : ℝ)) * (T : ℝ) := by ring
          simp only [I_pa, perPeriodToPerArrivalInstance_devCost, perPeriodRescaledDevCost_def]
          rw [hcum_eq, hkT_eq]
          have hscale1 : (cumFrac l k * (T : ℝ)) * (((k.1 + 1 : ℝ) / (K : ℝ)) / cumFrac l k) =
              ((k.1 + 1 : ℝ) / (K : ℝ)) * (T : ℝ) := by
            field_simp [hcf.ne', hKpos.ne']
          have hscale2 : (cumFrac l k / ((k.1 + 1 : ℝ) / (K : ℝ))) *
              ((∑ k' : Fin K, if k' ≤ k then ∑ j : Fin n, Z k' j i else 0 : ℝ) /
                (cumFrac l k * (T : ℝ))) =
              (∑ k' : Fin K, if k' ≤ k then ∑ j : Fin n, Z k' j i else 0 : ℝ) /
                (((k.1 + 1 : ℝ) / (K : ℝ)) * (T : ℝ)) := by
            field_simp [hcf.ne', hKpos.ne', hTposR.ne']
          rw [← mul_assoc, hscale1, hscale2]
      rw [nonstationaryPerArrivalRegret_def, nonstationaryPerArrivalOfflineOpt_def, htot]
      congr 2
      ext r
      simp only [Set.mem_image]
      exact exists_congr fun Z ↦ and_congr_right fun _ ↦ by rw [hplan Z]
    · rfl
  rw [hreg_eq]
  exact cor_reduc_1 I_pa hK subLen hsub_pos hsum hp μInit hj_iid hη_pos hη_theta

/-- Compiling counterexample (`README.md#formalization-notes` Item 2, target bound): under Example
4's
nonstationary schedule `K = 3`, `l = (1/4, 1/2, 1/4)`, and a valid `absPenaltyInstance` with
target `ρ₀ = 1` and `g₀(a) = |a - 1|`, the rescaled function `g̃₀(a)` from `prop:reduc-2`
satisfies `g̃₀(a) ≥ 1/3 > 0` for every `a ∈ [0, 1]`, so no target `ρ̃₀ ∈ [0, 1]` exists with
`g̃₀(ρ̃₀) = 0`. -/
theorem prop_reduc2_target_domain_counterexample :
    let l : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
    let I := absPenaltyInstance 3 1 1 (fun _ _ ↦ 0) (fun _ ↦ Finset.univ)
      (fun _ _ ↦ 1) (fun _ _ ↦ Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩)
      (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one)
    (∀ k, 0 < l k) ∧ (∑ k, l k = 1) ∧
      ∀ a ∈ Set.Icc (0 : ℝ) 1, (1 / 3 : ℝ) ≤ perPeriodRescaledDevCost I.devCost l 0 0 a := by
  intro l I
  refine ⟨fun k ↦ by fin_cases k <;> norm_num [l], by simp [l, Fin.sum_univ_three]; norm_num,
    fun a ha ↦ ?_⟩
  have hcf : cumFrac l 0 = 1 / 4 := by
    rw [cumFrac_def]
    have hflt : Finset.univ.filter (fun k' : Fin 3 ↦ k' ≤ 0) = {0} := by
      ext k'; fin_cases k' <;> simp
    rw [hflt, Finset.sum_singleton]
    rfl
  rw [perPeriodRescaledDevCost_def, hcf]
  dsimp only [I]
  rw [absPenaltyInstance_devCost]
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, Nat.cast_ofNat]
  rw [show (1 / 4 / ((1 : ℝ) / 3)) * a = 3 / 4 * a by ring,
    show ((1 : ℝ) / 3 / (1 / 4)) = 4 / 3 by norm_num, one_mul,
    abs_of_nonpos (by linarith [ha.1, ha.2]), neg_sub]
  linarith [ha.1, ha.2]

/-- Compiling counterexample (`README.md#formalization-notes` Item 2, evaluation domain): when
`l = (1/2, 1/4, 1/4)`
(`l_{≤0} = 1/2 > 1/3`), a valid `AllocationInstance 3 1 1` whose `devCost 0 0` is convex,
nonnegative, and `1`-Lipschitz on `[0, 1]` can take negative values at `3/2`, causing
`perPeriodRescaledDevCost I.devCost l 0 0 1` to be negative even though `1 ∈ [0, 1]`. -/
theorem prop_reduc2_eval_domain_counterexample :
    let l : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let dev : Fin 3 → Fin 1 → ℝ → ℝ := fun _ _ a ↦ 1 - a
    (∀ k, 0 < l k) ∧ (∑ k, l k = 1) ∧
      ∃ I : AllocationInstance 3 1 1,
        (∀ k i a, I.devCost k i a = dev k i a) ∧
        perPeriodRescaledDevCost I.devCost l 0 0 1 < 0 := by
  intro l dev
  let I : AllocationInstance 3 1 1 := {
    cost := fun _ _ ↦ 0
    allowed := fun _ ↦ Finset.univ
    target := fun _ _ ↦ 1
    target_mem_Icc := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
    devCost := fun _ _ a ↦ 1 - a
    lipschitzBound := 1
    lipschitzBound_nonneg := zero_le_one
    devCost_nonneg := fun _ _ a ha ↦ sub_nonneg.mpr ha.2
    devCost_convex := fun _ _ ↦
      (convexOn_const (1 : ℝ) (convex_Icc 0 1)).sub (concaveOn_id (convex_Icc 0 1))
    devCost_lipschitz := fun _ _ ↦ by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro a _ b _
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ zero_le_one, one_mul]
      rw [show (1 - a) - (1 - b) = -(a - b) by ring, abs_neg]
    devCost_target := fun _ _ ↦ sub_self 1
  }
  refine ⟨fun k ↦ by fin_cases k <;> norm_num [l],
    by simp [l, Fin.sum_univ_three]; norm_num, I, fun _ _ _ ↦ rfl, ?_⟩
  have hcf : cumFrac ![1 / 2, 1 / 4, 1 / 4] 0 = 1 / 2 := by
    rw [cumFrac_def]
    have hflt : Finset.univ.filter (fun k' : Fin 3 ↦ k' ≤ 0) = {0} := by
      ext k'; fin_cases k' <;> simp
    rw [hflt, Finset.sum_singleton]; rfl
  rw [perPeriodRescaledDevCost_def, hcf]
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, Nat.cast_ofNat, I]
  norm_num

end Papers.arxiv_2412_12321
