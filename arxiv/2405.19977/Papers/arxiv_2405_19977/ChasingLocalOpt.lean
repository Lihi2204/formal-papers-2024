module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Dütting, Federico Fusco, Silvio
   Lattanzi, Ashkan Norouzi-Fard, Morteza Zadimoghaddam, "Consistent Submodular Maximization",
   arXiv:2405.19977, https://arxiv.org/abs/2405.19977. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2405_19977.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Chasing-Local-Opt Algorithm and Trace Claims

This module formalizes the algorithm definitions, consistency, feasibility, execution trace, and
core trace claims of Section 5 (`sec:eswapping`: Algorithm `alg:swap`, Algorithm 3
`Chasing-Local-Opt` at `main.tex:378`, Definition `def:local`, and Claims `cl:telescopic`,
`cl:local1`, `cl:multiplicative`) of *Consistent Submodular Maximization* (`arXiv:2405.19977`).
Claim `cl:local2`, Theorem `thm:eswapping`, and formalization-note counterexamples live in
`Papers.arxiv_2405_19977.ChasingLocalOptApprox`.

## Main definitions

* `Papers.arxiv_2405_19977.IsLocalOptimum`: Definition `def:local`.
* `Papers.arxiv_2405_19977.minSwap`, `Papers.arxiv_2405_19977.minSwapRemoved`: Algorithm
  `alg:swap`.
* `Papers.arxiv_2405_19977.chasingExtraSwaps`, `Papers.arxiv_2405_19977.ChasingState`,
  `Papers.arxiv_2405_19977.chasingStep`, `Papers.arxiv_2405_19977.chasingLocalOptAlg`:
  Algorithm 3 (`Chasing-Local-Opt`) packaged as a `Cslib.Streaming.Algorithm`.
* `Papers.arxiv_2405_19977.SwapEntry`, `Papers.arxiv_2405_19977.chasingRangeTrace`,
  `Papers.arxiv_2405_19977.chasingVisited`, `Papers.arxiv_2405_19977.chasingInserted`:
  exact execution trace between times `τ` and `t`.

## Main results

* `Papers.arxiv_2405_19977.chasing_consistent`, `Papers.arxiv_2405_19977.chasing_feasible`:
  `(N + 1)`-consistency and feasibility.
* `Papers.arxiv_2405_19977.chasing_telescopic`: Claim `cl:telescopic` (using `r_ℓ`, matching
  `main.tex:449,524,550`).
* `Papers.arxiv_2405_19977.chasing_local1_exact`,
  `Papers.arxiv_2405_19977.chasing_local1_of_one_le_eps_mul_k`: Claim `cl:local1`.
* `Papers.arxiv_2405_19977.chasing_multiplicative`: Claim `cl:multiplicative`.
-/

public section

namespace Papers.arxiv_2405_19977

open Cslib.Algorithms.Lean.Submodular

/-! ## Local optima, `Min-Swap`, and `Chasing-Local-Opt` (`def:local`, `alg:swap`) -/

/-- **Definition 5.1 (`def:local`)**: A solution `S` is a local optimum with respect to `V` if no
element `x ∈ V` has marginal gain `f(x | S) ≥ (φ / k) * f(S)`. -/
def IsLocalOptimum {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (k : ℕ)
    (V S : Finset α) : Prop :=
  ∀ x ∈ V, marginalGain f S x < (Real.goldenRatio / (k : ℝ)) * f S

/-- Characterization of `IsLocalOptimum` as the absence of an improving element in `V`. -/
theorem isLocalOptimum_iff_not_exists {α : Type*} [DecidableEq α] {f : Finset α → ℝ} {k : ℕ}
    {V S : Finset α} :
    IsLocalOptimum f k V S ↔
      ¬ ∃ x ∈ V, (Real.goldenRatio / (k : ℝ)) * f S ≤ marginalGain f S x := by
  simp only [IsLocalOptimum, not_exists, not_and, not_le]

/-- Construct `IsLocalOptimum` from a pointwise strict marginal-gain bound. -/
theorem isLocalOptimum_of_forall {α : Type*} [DecidableEq α] {f : Finset α → ℝ} {k : ℕ}
    {V S : Finset α}
    (h : ∀ x ∈ V, marginalGain f S x < (Real.goldenRatio / (k : ℝ)) * f S) :
    IsLocalOptimum f k V S :=
  h

/-- Extract the pointwise marginal-gain bound from `IsLocalOptimum`. -/
theorem IsLocalOptimum.apply {α : Type*} [DecidableEq α] {f : Finset α → ℝ} {k : ℕ}
    {V S : Finset α} (h : IsLocalOptimum f k V S) {x : α} (hx : x ∈ V) :
    marginalGain f S x < (Real.goldenRatio / (k : ℝ)) * f S :=
  h x hx

/-- Any local optimum `S` achieves a `(1 + φ)`-approximation to `optValue f k V`. -/
theorem optValue_le_of_isLocalOptimum {α : Type*} [DecidableEq α] {f : Finset α → ℝ} {k : ℕ}
    (hk : 0 < k) (hf0 : f ∅ = 0) (hmono : Monotone f) (hsub : IsSubmodular f)
    {V S : Finset α} (hloc : IsLocalOptimum f k V S) :
    optValue f k V ≤ (1 + Real.goldenRatio) * f S := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfS_nonneg : 0 ≤ f S := nonneg_of_empty_nonneg_of_monotone hf0.ge hmono S
  have hφk_nonneg : 0 ≤ (Real.goldenRatio / (k : ℝ)) * f S :=
    mul_nonneg (div_nonneg Real.goldenRatio_pos.le hk_pos.le) hfS_nonneg
  rw [optValue_le_iff]
  intro O hO_sub hO_card
  have hsum := hsub.sub_le_sum_marginalGain_of_monotone hmono S O
  have hterm : ∑ x ∈ O \ S, marginalGain f S x ≤
      ∑ _x ∈ O \ S, (Real.goldenRatio / (k : ℝ)) * f S := by
    refine Finset.sum_le_sum fun x hx ↦ ?_
    exact (hloc x (hO_sub (Finset.mem_sdiff.mp hx).1)).le
  have hcard_le : ((O \ S).card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hO_card
  have hbound : ∑ _x ∈ O \ S, (Real.goldenRatio / (k : ℝ)) * f S ≤ Real.goldenRatio * f S := by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc
      ((O \ S).card : ℝ) * ((Real.goldenRatio / (k : ℝ)) * f S)
          ≤ (k : ℝ) * ((Real.goldenRatio / (k : ℝ)) * f S) :=
            mul_le_mul_of_nonneg_right hcard_le hφk_nonneg
      _ = Real.goldenRatio * f S := by field_simp
  linarith

/-- The optional element `r ∈ S` evicted by `Min-Swap(S, x)` (`alg:swap`): `none` when `|S| < k`,
and `some r` with `f(r | S \ {r}) ≤ f(S) / k` when `|S| ≥ k` and such an element exists. -/
noncomputable def minSwapRemoved {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (k : ℕ)
    (S : Finset α) : Option α := by
  classical
  exact
    if S.card < k then none
    else if hEx : ∃ r ∈ S, marginalGain f (S.erase r) r ≤ f S / (k : ℝ) then
      some hEx.choose
    else none

/-- **Algorithm 2 (`alg:swap`)**: `Min-Swap(S, x)` inserts `x` into `S`, evicting a low-marginal
element `r ∈ S` with `f(r | S \ {r}) ≤ f(S) / k` if `|S| ≥ k`. -/
noncomputable def minSwap {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (k : ℕ)
    (S : Finset α) (x : α) : Finset α :=
  match minSwapRemoved f k S with
  | none => insert x S
  | some r => insert x (S.erase r)

/-- Number of extra local-search swaps per arrival in `Chasing-Local-Opt`:
`N = ⌈(1 / ε) * log_φ (12 / ε)⌉` (Algorithm 3, line 3, `main.tex:382`). -/
noncomputable def chasingExtraSwaps (ε : ℝ) : ℕ :=
  Nat.ceil ((1 / ε) * Real.logb Real.goldenRatio (12 / ε))

/-- Lower bound `(1 / ε) * log_φ (12 / ε) ≤ chasingExtraSwaps ε`. -/
theorem le_chasingExtraSwaps (ε : ℝ) :
    (1 / ε) * Real.logb Real.goldenRatio (12 / ε) ≤ (chasingExtraSwaps ε : ℝ) :=
  Nat.le_ceil _

/-- State of `Chasing-Local-Opt`: the set `V_t` of elements seen so far and the current solution
`S_t`. -/
@[ext] structure ChasingState (α : Type*) where
  /-- Set `V_t` of elements arrived up to time `t`. -/
  seen : Finset α
  /-- Current maintained solution `S_t`. -/
  solution : Finset α

/-- One iteration of the inner local-search loop in `Chasing-Local-Opt` (`line:sc2`). -/
noncomputable def chasingInnerStep {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (k : ℕ)
    (V S : Finset α) : Finset α := by
  classical
  exact
    if h : ∃ x ∈ V, (Real.goldenRatio / (k : ℝ)) * f S ≤ marginalGain f S x then
      minSwap f k S h.choose
    else
      S

/-- `m` iterations of the inner local-search loop in `Chasing-Local-Opt`. -/
noncomputable def chasingInnerLoop {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (k : ℕ)
    (V : Finset α) : ℕ → Finset α → Finset α
  | 0, S => S
  | m + 1, S => chasingInnerLoop f k V m (chasingInnerStep f k V S)

/-- Single arrival step of `Chasing-Local-Opt` (Algorithm 3, `main.tex:378`). -/
noncomputable def chasingStep {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (k : ℕ) (ε : ℝ)
    (st : ChasingState α) (e : α) : ChasingState α := by
  classical
  let V' := insert e st.seen
  let S₁ :=
    if (Real.goldenRatio / (k : ℝ)) * f st.solution ≤ marginalGain f st.solution e then
      minSwap f k st.solution e
    else
      st.solution
  exact ⟨V', chasingInnerLoop f k V' (chasingExtraSwaps ε) S₁⟩

/-- **Algorithm 3 (`Chasing-Local-Opt`, `main.tex:378`)**: `Chasing-Local-Opt` packaged as a
deterministic `Cslib.Streaming.Algorithm`. -/
noncomputable def chasingLocalOptAlg {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (k : ℕ)
    (ε : ℝ) : Cslib.Streaming.Algorithm (ChasingState α) α (Finset α) where
  init := ⟨∅, ∅⟩
  update := chasingStep f k ε
  output st := st.solution

/-- State of `Chasing-Local-Opt` after processing the first `t` elements of `stream`. -/
noncomputable def chasingStateAt {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (k : ℕ) (ε : ℝ)
    (stream : List α) (t : ℕ) : ChasingState α :=
  (chasingLocalOptAlg f k ε).state (stream.take t)

/-- Solution `S_t` maintained by `Chasing-Local-Opt` after processing the first `t` elements. -/
noncomputable def chasingSolAt {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (k : ℕ) (ε : ℝ)
    (stream : List α) (t : ℕ) : Finset α :=
  (chasingLocalOptAlg f k ε).run (stream.take t)

/-! ## Execution trace definitions (`A_ℓ`, `s_ℓ`, `r_ℓ`, `I`, `A`) -/

/-- A single swap performed by `Chasing-Local-Opt` (`A_{ℓ-1} → A_ℓ`). -/
@[ext] structure SwapEntry (α : Type*) where
  /-- Pre-swap solution `A_{ℓ-1}`. -/
  before : Finset α
  /-- Element `s_ℓ` inserted by the swap. -/
  inserted : α
  /-- Element `r_ℓ` evicted by `Min-Swap`, or `none` if `|A_{ℓ-1}| < k`. -/
  removed : Option α
  /-- Post-swap solution `A_ℓ = Min-Swap(A_{ℓ-1}, s_ℓ)`. -/
  after : Finset α

/-- Leave-one-out marginal gain `f(r_ℓ | A_{ℓ-1} \ {r_ℓ})` of the evicted element (or `0` if no
element was evicted). -/
def SwapEntry.removedGain {α : Type*} [DecidableEq α] (f : Finset α → ℝ)
    (sw : SwapEntry α) : ℝ :=
  match sw.removed with
  | none => 0
  | some r => marginalGain f (sw.before.erase r) r

/-- Sum `∑_{ℓ=1}^L f(r_ℓ | A_{ℓ-1} \ {r_ℓ})` along a swap trace. -/
def chasingRemovedGainSum {α : Type*} [DecidableEq α] (f : Finset α → ℝ)
    (tr : List (SwapEntry α)) : ℝ :=
  (tr.map (SwapEntry.removedGain f)).sum

/-- Trace of swaps executed during `m` iterations of the inner loop of `Chasing-Local-Opt`. -/
noncomputable def chasingInnerTrace {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (k : ℕ)
    (V : Finset α) : ℕ → Finset α → List (SwapEntry α)
  | 0, _ => []
  | m + 1, S => by
    classical
    exact
      if h : ∃ x ∈ V, (Real.goldenRatio / (k : ℝ)) * f S ≤ marginalGain f S x then
        let x := h.choose
        let S' := minSwap f k S x
        ⟨S, x, minSwapRemoved f k S, S'⟩ :: chasingInnerTrace f k V m S'
      else
        []

/-- Trace of swaps executed during a single arrival step `chasingStep`. -/
noncomputable def chasingStepTrace {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (k : ℕ)
    (ε : ℝ) (st : ChasingState α) (e : α) : List (SwapEntry α) := by
  classical
  let V' := insert e st.seen
  exact
    if (Real.goldenRatio / (k : ℝ)) * f st.solution ≤ marginalGain f st.solution e then
      let S₁ := minSwap f k st.solution e
      ⟨st.solution, e, minSwapRemoved f k st.solution, S₁⟩ ::
        chasingInnerTrace f k V' (chasingExtraSwaps ε) S₁
    else
      chasingInnerTrace f k V' (chasingExtraSwaps ε) st.solution

/-- Trace of all swaps executed by `Chasing-Local-Opt` between times `τ` and `t`. -/
noncomputable def chasingRangeTrace {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (k : ℕ)
    (ε : ℝ) (stream : List α) (τ : ℕ) : ℕ → List (SwapEntry α)
  | 0 => []
  | t + 1 =>
    if ht : τ ≤ t ∧ t < stream.length then
      chasingRangeTrace f k ε stream τ t ++
        chasingStepTrace f k ε (chasingStateAt f k ε stream t) stream[t]
    else
      chasingRangeTrace f k ε stream τ t

/-- Set `A = ⋃_{ℓ=0}^L A_ℓ` of all elements present in the solution at any point between times
`τ` and `t`. -/
noncomputable def chasingVisited {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (k : ℕ)
    (ε : ℝ) (stream : List α) (τ t : ℕ) : Finset α :=
  (chasingRangeTrace f k ε stream τ t).foldl (fun acc sw ↦ acc ∪ sw.after)
    (chasingSolAt f k ε stream τ)

/-- Set `I = V_t \ V_τ` of elements arriving strictly after time `τ` and up to time `t`. -/
def chasingInserted {α : Type*} [DecidableEq α] (stream : List α) (τ t : ℕ) : Finset α :=
  (stream.take t).toFinset \ (stream.take τ).toFinset

/-- Sum of arrival marginal gains `f(e_s | S_{s-1})` over elements `e_s` (`τ < s ≤ t`) that
failed the arrival swap test (`line:sc1`). -/
noncomputable def chasingRejectedGainSum {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (k : ℕ)
    (ε : ℝ) (stream : List α) (τ : ℕ) : ℕ → ℝ
  | 0 => 0
  | t + 1 =>
    if ht : τ ≤ t ∧ t < stream.length then
      let S := chasingSolAt f k ε stream t
      let e := stream[t]
      let term :=
        @ite ℝ ((Real.goldenRatio / (k : ℝ)) * f S ≤ marginalGain f S e)
          (Classical.propDecidable _) 0 (marginalGain f S e)
      chasingRejectedGainSum f k ε stream τ t + term
    else
      chasingRejectedGainSum f k ε stream τ t

/-! ## `Min-Swap` properties, feasibility, and consistency -/

section BasicProperties

variable {α : Type*} [DecidableEq α]

/-- Helper equation for the `toFinset` of `stream.take (t + 1)`. -/
theorem toFinset_take_succ (stream : List α) {t : ℕ} (ht : t < stream.length) :
    (stream.take (t + 1)).toFinset = insert stream[t] (stream.take t).toFinset := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some]
  ext x
  simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert, or_comm]

/-- Every `minSwap f k S x` contains `x`. -/
theorem mem_minSwap_self (f : Finset α → ℝ) (k : ℕ) (S : Finset α) (x : α) :
    x ∈ minSwap f k S x := by
  unfold minSwap
  cases minSwapRemoved f k S <;> exact Finset.mem_insert_self x _

/-- `minSwap f k S x` is contained in `insert x S`. -/
theorem minSwap_subset_insert (f : Finset α → ℝ) (k : ℕ) (S : Finset α) (x : α) :
    minSwap f k S x ⊆ insert x S := by
  unfold minSwap
  cases minSwapRemoved f k S with
  | none => exact Finset.Subset.refl _
  | some r => exact Finset.insert_subset_insert x (Finset.erase_subset r S)

/-- When `|S| < k`, `minSwapRemoved` returns `none` and `minSwap` inserts `x` without eviction. -/
theorem minSwap_of_card_lt (f : Finset α → ℝ) {k : ℕ} {S : Finset α} (hlt : S.card < k) (x : α) :
    minSwap f k S x = insert x S := by
  unfold minSwap minSwapRemoved
  simp only [hlt, ↓reduceIte]

/-- When `S = {r}` and `k = 1`, `minSwapRemoved` evicts `r` whenever `f ∅ = 0` and `f` is
submodular. -/
theorem minSwapRemoved_singleton {f : Finset α → ℝ} (hf0 : f ∅ = 0) (hsub : IsSubmodular f)
    (r : α) : minSwapRemoved f 1 {r} = some r := by
  classical
  unfold minSwapRemoved
  have hnot : ¬ ({r} : Finset α).card < 1 := by simp
  have hEx : ∃ y ∈ ({r} : Finset α),
      marginalGain f (({r} : Finset α).erase y) y ≤ f {r} / ((1 : ℕ) : ℝ) :=
    exists_marginalGain_erase_le_div hf0 hsub (by omega) (Finset.card_singleton r)
  simp only [hnot, hEx, ↓reduceIte, ↓reduceDIte]
  exact congrArg some (Finset.mem_singleton.mp hEx.choose_spec.1)

/-- `minSwap` evicts `r` and returns `{x}` on a singleton set with `k = 1`. -/
theorem minSwap_singleton {f : Finset α → ℝ} (hf0 : f ∅ = 0) (hsub : IsSubmodular f) (r x : α) :
    minSwap f 1 {r} x = {x} := by
  unfold minSwap
  rw [minSwapRemoved_singleton hf0 hsub r]
  simp

private theorem minSwap_sdiff_card_le_one (f : Finset α → ℝ) (k : ℕ) (S : Finset α) (x : α) :
    (minSwap f k S x \ S).card ≤ 1 := by
  have hsub : minSwap f k S x \ S ⊆ {x} := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy
    rcases Finset.mem_insert.mp (minSwap_subset_insert f k S x hy1) with rfl | hyS
    · exact Finset.mem_singleton_self y
    · exact (hy2 hyS).elim
  calc
    (minSwap f k S x \ S).card ≤ ({x} : Finset α).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton x

private theorem minSwap_card_le {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k) (hf0 : f ∅ = 0)
    (hsub : IsSubmodular f) {S : Finset α} (hcard : S.card ≤ k) (x : α) :
    (minSwap f k S x).card ≤ k := by
  classical
  unfold minSwap minSwapRemoved
  by_cases hlt : S.card < k
  · simp only [hlt, ↓reduceIte]
    exact (Finset.card_insert_le x S).trans hlt
  · have heq : S.card = k := by omega
    have hEx := exists_marginalGain_erase_le_div hf0 hsub hk heq
    simp only [hlt, hEx, ↓reduceIte, ↓reduceDIte]
    have hrS : hEx.choose ∈ S := hEx.choose_spec.1
    calc
      (insert x (S.erase hEx.choose)).card
          ≤ (S.erase hEx.choose).card + 1 := Finset.card_insert_le _ _
      _ = S.card - 1 + 1 := by rw [Finset.card_erase_of_mem hrS]
      _ = k := by omega

private theorem minSwapRemoved_spec {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k) (hf0 : f ∅ = 0)
    (hsub : IsSubmodular f) {S : Finset α} (hcard : S.card ≤ k) :
    match minSwapRemoved f k S with
    | none => S.card < k
    | some r => r ∈ S ∧ marginalGain f (S.erase r) r ≤ f S / (k : ℝ) := by
  classical
  unfold minSwapRemoved
  by_cases hlt : S.card < k
  · simp only [hlt, ↓reduceIte]
  · have heq : S.card = k := by omega
    have hEx := exists_marginalGain_erase_le_div hf0 hsub hk heq
    simp only [hlt, hEx, ↓reduceIte, ↓reduceDIte]
    exact hEx.choose_spec

private theorem chasingInnerStep_sdiff_card_le_one (f : Finset α → ℝ) (k : ℕ)
    (V S : Finset α) :
    (chasingInnerStep f k V S \ S).card ≤ 1 := by
  classical
  unfold chasingInnerStep
  split_ifs with h
  · exact minSwap_sdiff_card_le_one f k S h.choose
  · simp

private theorem chasingInnerLoop_sdiff_card_le (f : Finset α → ℝ) (k : ℕ) (V : Finset α) :
    ∀ (m : ℕ) (S : Finset α), (chasingInnerLoop f k V m S \ S).card ≤ m
  | 0, S => by simp [chasingInnerLoop]
  | m + 1, S => by
    have hsub : chasingInnerLoop f k V (m + 1) S \ S ⊆
        (chasingInnerLoop f k V m (chasingInnerStep f k V S) \ chasingInnerStep f k V S) ∪
          (chasingInnerStep f k V S \ S) := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
      by_cases hxmid : x ∈ chasingInnerStep f k V S
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxmid, hx2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx1, hxmid⟩)
    calc
      (chasingInnerLoop f k V (m + 1) S \ S).card
          ≤ ((chasingInnerLoop f k V m (chasingInnerStep f k V S) \ chasingInnerStep f k V S) ∪
              (chasingInnerStep f k V S \ S)).card := Finset.card_le_card hsub
      _ ≤ (chasingInnerLoop f k V m (chasingInnerStep f k V S) \ chasingInnerStep f k V S).card +
            (chasingInnerStep f k V S \ S).card := Finset.card_union_le _ _
      _ ≤ m + 1 :=
            Nat.add_le_add (chasingInnerLoop_sdiff_card_le f k V m _)
              (chasingInnerStep_sdiff_card_le_one f k V S)

/-- `Chasing-Local-Opt` adds at most `N + 1 = chasingExtraSwaps ε + 1` new elements per
insertion. -/
theorem chasing_stepConsistent (f : Finset α → ℝ) (k : ℕ) (ε : ℝ) :
    IsStepConsistent (chasingExtraSwaps ε + 1) (chasingLocalOptAlg f k ε).run := by
  classical
  refine isStepConsistent_of_forall fun s e ↦ ?_
  set st := (chasingLocalOptAlg f k ε).state s
  have hrun : (chasingLocalOptAlg f k ε).run (s ++ [e]) =
      (chasingStep f k ε st e).solution := by
    simp only [Cslib.Streaming.Algorithm.run, Cslib.Streaming.Algorithm.state_append,
      Cslib.Streaming.Algorithm.stateFrom_cons, Cslib.Streaming.Algorithm.stateFrom_nil,
      chasingLocalOptAlg, st]
  rw [hrun]
  change ((chasingStep f k ε st e).solution \ st.solution).card ≤ chasingExtraSwaps ε + 1
  unfold chasingStep
  dsimp only
  set S₁ := if (Real.goldenRatio / (k : ℝ)) * f st.solution ≤ marginalGain f st.solution e then
    minSwap f k st.solution e else st.solution
  have hS₁_diff : (S₁ \ st.solution).card ≤ 1 := by
    simp only [S₁]
    split_ifs
    · exact minSwap_sdiff_card_le_one f k st.solution e
    · simp
  have hsub : chasingInnerLoop f k (insert e st.seen) (chasingExtraSwaps ε) S₁ \ st.solution ⊆
      (chasingInnerLoop f k (insert e st.seen) (chasingExtraSwaps ε) S₁ \ S₁) ∪
        (S₁ \ st.solution) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
    by_cases hxmid : x ∈ S₁
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxmid, hx2⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx1, hxmid⟩)
  calc
    (chasingInnerLoop f k (insert e st.seen) (chasingExtraSwaps ε) S₁ \ st.solution).card
        ≤ ((chasingInnerLoop f k (insert e st.seen) (chasingExtraSwaps ε) S₁ \ S₁) ∪
            (S₁ \ st.solution)).card := Finset.card_le_card hsub
    _ ≤ (chasingInnerLoop f k (insert e st.seen) (chasingExtraSwaps ε) S₁ \ S₁).card +
          (S₁ \ st.solution).card := Finset.card_union_le _ _
    _ ≤ chasingExtraSwaps ε + 1 :=
          Nat.add_le_add (chasingInnerLoop_sdiff_card_le f k _ _ S₁) hS₁_diff

/-- `Chasing-Local-Opt` is `(chasingExtraSwaps ε + 1)`-consistent on every stream. -/
theorem chasing_consistent (f : Finset α → ℝ) (k : ℕ) (ε : ℝ) (stream : List α) :
    IsConsistentOn (chasingExtraSwaps ε + 1) (chasingLocalOptAlg f k ε).run stream :=
  (chasing_stepConsistent f k ε).isConsistentOn stream

private theorem chasingInnerStep_feasible {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k)
    (hf0 : f ∅ = 0) (hsub : IsSubmodular f) {V S : Finset α}
    (hS : IsFeasibleOn k V S) :
    IsFeasibleOn k V (chasingInnerStep f k V S) := by
  classical
  unfold chasingInnerStep
  split_ifs with h
  · refine ⟨(minSwap_subset_insert f k S h.choose).trans
      (Finset.insert_subset h.choose_spec.1 hS.subset), ?_⟩
    exact minSwap_card_le hk hf0 hsub hS.card_le h.choose
  · exact hS

private theorem chasingInnerLoop_feasible {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k)
    (hf0 : f ∅ = 0) (hsub : IsSubmodular f) {V : Finset α} :
    ∀ (m : ℕ) {S : Finset α}, IsFeasibleOn k V S →
      IsFeasibleOn k V (chasingInnerLoop f k V m S)
  | 0, _, hS => hS
  | m + 1, _, hS =>
    chasingInnerLoop_feasible hk hf0 hsub m (chasingInnerStep_feasible hk hf0 hsub hS)

private theorem chasingState_inv {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k) (hf0 : f ∅ = 0)
    (hsub : IsSubmodular f) (ε : ℝ) (s : List α) :
    ((chasingLocalOptAlg f k ε).state s).seen = s.toFinset ∧
      IsFeasibleOn k s.toFinset ((chasingLocalOptAlg f k ε).state s).solution := by
  classical
  induction s using List.reverseRecOn with
  | nil =>
    refine ⟨?_, ⟨Finset.Subset.refl ∅, Nat.zero_le k⟩⟩
    simp [chasingLocalOptAlg, Cslib.Streaming.Algorithm.state]
  | append_singleton s e ih =>
    have htoFin : (s ++ [e]).toFinset = insert e s.toFinset := by ext x; simp
    rw [htoFin, Cslib.Streaming.Algorithm.state_append,
      Cslib.Streaming.Algorithm.stateFrom_cons, Cslib.Streaming.Algorithm.stateFrom_nil]
    change (chasingStep f k ε ((chasingLocalOptAlg f k ε).state s) e).seen = insert e s.toFinset ∧
      IsFeasibleOn k (insert e s.toFinset)
        (chasingStep f k ε ((chasingLocalOptAlg f k ε).state s) e).solution
    unfold chasingStep
    dsimp only
    rw [ih.1]
    refine ⟨rfl, ?_⟩
    apply chasingInnerLoop_feasible hk hf0 hsub
    split_ifs
    · refine ⟨(minSwap_subset_insert f k _ e).trans
        (Finset.insert_subset_insert e ih.2.subset), ?_⟩
      exact minSwap_card_le hk hf0 hsub ih.2.card_le e
    · exact ⟨ih.2.subset.trans (Finset.subset_insert e _), ih.2.card_le⟩

/-- The `seen` field of `chasingStateAt` equals `(stream.take t).toFinset`. -/
theorem chasingStateAt_seen (f : Finset α → ℝ) (k : ℕ) (ε : ℝ) (stream : List α) (t : ℕ) :
    (chasingStateAt f k ε stream t).seen = (stream.take t).toFinset := by
  have h : ∀ s : List α, ((chasingLocalOptAlg f k ε).state s).seen = s.toFinset := by
    intro s
    induction s using List.reverseRecOn with
    | nil => simp [chasingLocalOptAlg, Cslib.Streaming.Algorithm.state]
    | append_singleton s e ih =>
      have htoFin : (s ++ [e]).toFinset = insert e s.toFinset := by ext x; simp
      rw [htoFin, Cslib.Streaming.Algorithm.state_append,
        Cslib.Streaming.Algorithm.stateFrom_cons, Cslib.Streaming.Algorithm.stateFrom_nil]
      change (chasingStep f k ε ((chasingLocalOptAlg f k ε).state s) e).seen = insert e s.toFinset
      simp [chasingStep, ih]
  exact h (stream.take t)

/-- `Chasing-Local-Opt` maintains a feasible solution at every prefix of every stream. -/
theorem chasing_feasible {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k) (hf0 : f ∅ = 0)
    (hsub : IsSubmodular f) (ε : ℝ) (stream : List α) :
    IsOnlineFeasible k (chasingLocalOptAlg f k ε).run stream :=
  isOnlineFeasible_of_forall fun t _ ↦ (chasingState_inv hk hf0 hsub ε (stream.take t)).2

/-- `chasingSolAt` equals `(chasingLocalOptAlg f k ε).run (stream.take t)`. -/
theorem chasingSolAt_eq_run (f : Finset α → ℝ) (k : ℕ) (ε : ℝ) (stream : List α) (t : ℕ) :
    chasingSolAt f k ε stream t = (chasingLocalOptAlg f k ε).run (stream.take t) := by
  rfl

/-- `chasingSolAt` equals the `solution` field of `chasingStateAt`. -/
theorem chasingSolAt_eq_state_solution (f : Finset α → ℝ) (k : ℕ) (ε : ℝ) (stream : List α)
    (t : ℕ) :
    chasingSolAt f k ε stream t = (chasingStateAt f k ε stream t).solution := by
  rfl

/-- Initial state of `chasingStateAt` at `t = 0`. -/
theorem chasingStateAt_zero (f : Finset α → ℝ) (k : ℕ) (ε : ℝ) (stream : List α) :
    chasingStateAt f k ε stream 0 = ⟨∅, ∅⟩ := by
  rfl

/-- `chasingStep` when `e` passes `line:sc1`. -/
theorem chasingStep_of_pass (f : Finset α → ℝ) (k : ℕ) (ε : ℝ) (st : ChasingState α) (e : α)
    (hpass : (Real.goldenRatio / (k : ℝ)) * f st.solution ≤ marginalGain f st.solution e) :
    chasingStep f k ε st e =
      ⟨insert e st.seen,
        chasingInnerLoop f k (insert e st.seen) (chasingExtraSwaps ε)
          (minSwap f k st.solution e)⟩ := by
  unfold chasingStep
  dsimp only
  simp only [hpass, ↓reduceIte]

/-- `chasingStep` when `e` fails `line:sc1`. -/
theorem chasingStep_of_fail (f : Finset α → ℝ) (k : ℕ) (ε : ℝ) (st : ChasingState α) (e : α)
    (hfail : marginalGain f st.solution e < (Real.goldenRatio / (k : ℝ)) * f st.solution) :
    chasingStep f k ε st e =
      ⟨insert e st.seen,
        chasingInnerLoop f k (insert e st.seen) (chasingExtraSwaps ε) st.solution⟩ := by
  unfold chasingStep
  dsimp only
  have hnot : ¬ ((Real.goldenRatio / (k : ℝ)) * f st.solution ≤ marginalGain f st.solution e) :=
    not_le.mpr hfail
  simp only [hnot, ↓reduceIte]

/-- `chasingStepTrace` when `e` passes `line:sc1`. -/
theorem chasingStepTrace_of_pass (f : Finset α → ℝ) (k : ℕ) (ε : ℝ) (st : ChasingState α) (e : α)
    (hpass : (Real.goldenRatio / (k : ℝ)) * f st.solution ≤ marginalGain f st.solution e) :
    chasingStepTrace f k ε st e =
      ⟨st.solution, e, minSwapRemoved f k st.solution, minSwap f k st.solution e⟩ ::
        chasingInnerTrace f k (insert e st.seen) (chasingExtraSwaps ε)
          (minSwap f k st.solution e) := by
  unfold chasingStepTrace
  dsimp only
  simp only [hpass, ↓reduceIte]

/-- `chasingStepTrace` when `e` fails `line:sc1`. -/
theorem chasingStepTrace_of_fail (f : Finset α → ℝ) (k : ℕ) (ε : ℝ) (st : ChasingState α) (e : α)
    (hfail : marginalGain f st.solution e < (Real.goldenRatio / (k : ℝ)) * f st.solution) :
    chasingStepTrace f k ε st e =
      chasingInnerTrace f k (insert e st.seen) (chasingExtraSwaps ε) st.solution := by
  unfold chasingStepTrace
  dsimp only
  have hnot : ¬ ((Real.goldenRatio / (k : ℝ)) * f st.solution ≤ marginalGain f st.solution e) :=
    not_le.mpr hfail
  simp only [hnot, ↓reduceIte]

/-- Empty trace has zero removed-gain sum. -/
@[simp] theorem chasingRemovedGainSum_nil (f : Finset α → ℝ) :
    chasingRemovedGainSum f [] = 0 := by
  rfl

/-- For monotone `f`, every swap trace has nonnegative removed-gain sum. -/
theorem chasingRemovedGainSum_nonneg {f : Finset α → ℝ} (hmono : Monotone f)
    (tr : List (SwapEntry α)) : 0 ≤ chasingRemovedGainSum f tr := by
  unfold chasingRemovedGainSum
  refine List.sum_nonneg ?_
  intro r hr
  obtain ⟨sw, _, rfl⟩ := List.mem_map.mp hr
  unfold SwapEntry.removedGain
  cases sw.removed with
  | none => exact le_rfl
  | some x => exact marginalGain_nonneg_of_monotone hmono _ x

/-- If the range trace is empty, `chasingVisited` equals `S_τ`. -/
theorem chasingVisited_of_trace_nil (f : Finset α → ℝ) (k : ℕ) (ε : ℝ) (stream : List α)
    {τ t : ℕ} (htr : chasingRangeTrace f k ε stream τ t = []) :
    chasingVisited f k ε stream τ t = chasingSolAt f k ε stream τ := by
  simp only [chasingVisited, htr, List.foldl_nil]

/-- Membership characterization of `chasingInserted`. -/
theorem mem_chasingInserted_iff {stream : List α} {τ t : ℕ} {x : α} :
    x ∈ chasingInserted stream τ t ↔
      x ∈ (stream.take t).toFinset ∧ x ∉ (stream.take τ).toFinset := by
  simp only [chasingInserted, Finset.mem_sdiff]

/-- `chasingStateAt` evolves by `chasingStep` at each arrival `t < stream.length`. -/
theorem chasingStateAt_succ (f : Finset α → ℝ) (k : ℕ) (ε : ℝ)
    (stream : List α) {t : ℕ} (ht : t < stream.length) :
    chasingStateAt f k ε stream (t + 1) =
      chasingStep f k ε (chasingStateAt f k ε stream t) stream[t] := by
  simp only [chasingStateAt, List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some,
    Cslib.Streaming.Algorithm.state_append, Cslib.Streaming.Algorithm.stateFrom_cons,
    Cslib.Streaming.Algorithm.stateFrom_nil, chasingLocalOptAlg]

/-- At a local optimum, `chasingInnerLoop` leaves the solution unchanged. -/
theorem chasingInnerLoop_of_localOpt {f : Finset α → ℝ} {k : ℕ} {V : Finset α} :
    ∀ (m : ℕ) {S : Finset α}, IsLocalOptimum f k V S →
      chasingInnerLoop f k V m S = S
  | 0, _, _ => rfl
  | m + 1, S, hloc => by
    classical
    have hstep : chasingInnerStep f k V S = S := by
      unfold chasingInnerStep
      have hnot := isLocalOptimum_iff_not_exists.mp hloc
      simp only [hnot, ↓reduceDIte]
    rw [chasingInnerLoop, hstep]
    exact chasingInnerLoop_of_localOpt m hloc

/-- At a local optimum, `chasingInnerTrace` records zero swaps. -/
theorem chasingInnerTrace_of_localOpt {f : Finset α → ℝ} {k : ℕ} {V : Finset α}
    (m : ℕ) {S : Finset α} (hloc : IsLocalOptimum f k V S) :
    chasingInnerTrace f k V m S = [] := by
  cases m with
  | zero => rfl
  | succ m =>
    unfold chasingInnerTrace
    have hnot := isLocalOptimum_iff_not_exists.mp hloc
    simp only [hnot, ↓reduceDIte]

/-- If the inner loop does not terminate at a local optimum, all `m` iterations execute a swap. -/
theorem chasingInnerTrace_length_of_not_localOpt {f : Finset α → ℝ} {k : ℕ} {V : Finset α} :
    ∀ (m : ℕ) {S : Finset α},
      ¬ IsLocalOptimum f k V (chasingInnerLoop f k V m S) →
      (chasingInnerTrace f k V m S).length = m
  | 0, _, _ => rfl
  | m + 1, S, hnot => by
    classical
    unfold chasingInnerLoop chasingInnerStep at hnot
    unfold chasingInnerTrace
    by_cases h : ∃ x ∈ V, (Real.goldenRatio / (k : ℝ)) * f S ≤ marginalGain f S x
    · simp only [h, ↓reduceDIte] at hnot ⊢
      simp only [List.length_cons]
      exact congrArg Nat.succ (chasingInnerTrace_length_of_not_localOpt m hnot)
    · simp only [h, ↓reduceDIte] at hnot
      have hloc : IsLocalOptimum f k V S := isLocalOptimum_iff_not_exists.mpr h
      rw [chasingInnerLoop_of_localOpt m hloc] at hnot
      exact (hnot hloc).elim

/-- If `chasingStep` does not end in a local optimum, the step executes at least
`chasingExtraSwaps ε` swaps. -/
theorem chasingStepTrace_length_ge_of_not_localOpt (f : Finset α → ℝ) (k : ℕ) (ε : ℝ)
    (st : ChasingState α) (e : α)
    (hnot : ¬ IsLocalOptimum f k (insert e st.seen) (chasingStep f k ε st e).solution) :
    chasingExtraSwaps ε ≤ (chasingStepTrace f k ε st e).length := by
  by_cases hpass : (Real.goldenRatio / (k : ℝ)) * f st.solution ≤ marginalGain f st.solution e
  · rw [chasingStep_of_pass f k ε st e hpass] at hnot
    rw [chasingStepTrace_of_pass f k ε st e hpass, List.length_cons,
      chasingInnerTrace_length_of_not_localOpt (chasingExtraSwaps ε) hnot]
    exact Nat.le_succ _
  · push Not at hpass
    rw [chasingStep_of_fail f k ε st e hpass] at hnot
    rw [chasingStepTrace_of_fail f k ε st e hpass,
      chasingInnerTrace_length_of_not_localOpt (chasingExtraSwaps ε) hnot]

/-- The range trace is empty whenever `t ≤ τ`. -/
theorem chasingRangeTrace_of_le (f : Finset α → ℝ) (k : ℕ) (ε : ℝ)
    (stream : List α) {τ t : ℕ} (h : t ≤ τ) :
    chasingRangeTrace f k ε stream τ t = [] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold chasingRangeTrace
    have hnot : ¬ (τ ≤ t ∧ t < stream.length) := by omega
    simp only [hnot, ↓reduceDIte]
    exact ih (by omega)

/-- Step equation for `chasingRangeTrace` when `τ ≤ t < stream.length`. -/
theorem chasingRangeTrace_succ_of_mem (f : Finset α → ℝ) (k : ℕ) (ε : ℝ)
    (stream : List α) {τ t : ℕ} (hτ : τ ≤ t) (ht : t < stream.length) :
    chasingRangeTrace f k ε stream τ (t + 1) =
      chasingRangeTrace f k ε stream τ t ++
        chasingStepTrace f k ε (chasingStateAt f k ε stream t) stream[t] := by
  conv_lhs => unfold chasingRangeTrace
  split_ifs with h
  · rfl
  · exact (h ⟨hτ, ht⟩).elim

/-- `chasingRejectedGainSum` vanishes whenever `t ≤ τ`. -/
theorem chasingRejectedGainSum_of_le (f : Finset α → ℝ) (k : ℕ) (ε : ℝ)
    (stream : List α) {τ t : ℕ} (h : t ≤ τ) :
    chasingRejectedGainSum f k ε stream τ t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    conv_lhs => unfold chasingRejectedGainSum
    have hnot : ¬ (τ ≤ t ∧ t < stream.length) := by omega
    simp only [hnot, ↓reduceDIte]
    exact ih (by omega)

/-- Step equation for `chasingRejectedGainSum` when `stream[t]` passes `line:sc1`. -/
theorem chasingRejectedGainSum_succ_of_pass (f : Finset α → ℝ) (k : ℕ) (ε : ℝ)
    (stream : List α) {τ t : ℕ} (hτ : τ ≤ t) (ht : t < stream.length)
    (hpass : (Real.goldenRatio / (k : ℝ)) * f (chasingSolAt f k ε stream t) ≤
      marginalGain f (chasingSolAt f k ε stream t) stream[t]) :
    chasingRejectedGainSum f k ε stream τ (t + 1) =
      chasingRejectedGainSum f k ε stream τ t := by
  conv_lhs => unfold chasingRejectedGainSum
  split_ifs with h1
  · dsimp only
    simp only [hpass, ↓reduceIte, add_zero]
  · exact (h1 ⟨hτ, ht⟩).elim

/-- Step equation for `chasingRejectedGainSum` when `stream[t]` fails `line:sc1`. -/
theorem chasingRejectedGainSum_succ_of_fail (f : Finset α → ℝ) (k : ℕ) (ε : ℝ)
    (stream : List α) {τ t : ℕ} (hτ : τ ≤ t) (ht : t < stream.length)
    (hfail : marginalGain f (chasingSolAt f k ε stream t) stream[t] <
      (Real.goldenRatio / (k : ℝ)) * f (chasingSolAt f k ε stream t)) :
    chasingRejectedGainSum f k ε stream τ (t + 1) =
      chasingRejectedGainSum f k ε stream τ t +
        marginalGain f (chasingSolAt f k ε stream t) stream[t] := by
  conv_lhs => unfold chasingRejectedGainSum
  split_ifs with h1
  · dsimp only
    have hnot : ¬ ((Real.goldenRatio / (k : ℝ)) * f (chasingSolAt f k ε stream t) ≤
        marginalGain f (chasingSolAt f k ε stream t) stream[t]) := not_le.mpr hfail
    simp only [hnot, ↓reduceIte]
  · exact (h1 ⟨hτ, ht⟩).elim

end BasicProperties

/-! ## Valid swap chains and Claims `cl:telescopic`, `cl:multiplicative`, `cl:local1` -/

section TraceClaims

variable {α : Type*} [DecidableEq α]

private def ValidSwapChain (f : Finset α → ℝ) (k : ℕ) :
    Finset α → Finset α → List (SwapEntry α) → Prop
  | S₀, S₁, [] => S₀ = S₁
  | S₀, S₁, sw :: rest =>
    sw.before = S₀ ∧
    sw.removed = minSwapRemoved f k S₀ ∧
    sw.after = minSwap f k S₀ sw.inserted ∧
    (Real.goldenRatio / (k : ℝ)) * f S₀ ≤ marginalGain f S₀ sw.inserted ∧
    S₀.card ≤ k ∧
    ValidSwapChain f k sw.after S₁ rest

private theorem ValidSwapChain.append {f : Finset α → ℝ} {k : ℕ} {S₀ S₁ S₂ : Finset α}
    {tr₁ tr₂ : List (SwapEntry α)}
    (h₁ : ValidSwapChain f k S₀ S₁ tr₁) (h₂ : ValidSwapChain f k S₁ S₂ tr₂) :
    ValidSwapChain f k S₀ S₂ (tr₁ ++ tr₂) := by
  induction tr₁ generalizing S₀ with
  | nil =>
    rw [ValidSwapChain] at h₁
    simpa [h₁] using h₂
  | cons sw rest ih =>
    obtain ⟨hb, hr, ha, hg, hc, hrest⟩ := h₁
    exact ⟨hb, hr, ha, hg, hc, ih hrest⟩

private theorem swapEntry_step_ineqs {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k)
    (hf0 : f ∅ = 0) (hmono : Monotone f) (hsub : IsSubmodular f)
    {S : Finset α} (hcard : S.card ≤ k) {x : α}
    (hgain : (Real.goldenRatio / (k : ℝ)) * f S ≤ marginalGain f S x) :
    let sw : SwapEntry α := ⟨S, x, minSwapRemoved f k S, minSwap f k S x⟩
    f S + (Real.goldenRatio - 1) * sw.removedGain f ≤ f sw.after ∧
      (1 + (Real.goldenRatio - 1) / (k : ℝ)) * f S ≤ f sw.after := by
  intro sw
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hφ_gt1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hfS_nonneg : 0 ≤ f S := nonneg_of_empty_nonneg_of_monotone hf0.ge hmono S
  have hspec := minSwapRemoved_spec hk hf0 hsub hcard
  cases hrem : minSwapRemoved f k S with
  | none =>
    have hafter : sw.after = insert x S := by simp [sw, minSwap, hrem]
    have hrg : sw.removedGain f = 0 := by simp [sw, SwapEntry.removedGain, hrem]
    have hmg : f sw.after - f S = marginalGain f S x := by rw [hafter]; rfl
    have h1 : f S + (Real.goldenRatio - 1) * sw.removedGain f ≤ f sw.after := by
      rw [hrg, mul_zero, add_zero]
      have hnonneg : 0 ≤ marginalGain f S x := marginalGain_nonneg_of_monotone hmono S x
      linarith
    have h2 : (1 + (Real.goldenRatio - 1) / (k : ℝ)) * f S ≤ f sw.after := by
      have hdiv : (Real.goldenRatio - 1) / (k : ℝ) ≤ Real.goldenRatio / (k : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hk_pos.le
      have hmul : ((Real.goldenRatio - 1) / (k : ℝ)) * f S ≤
          (Real.goldenRatio / (k : ℝ)) * f S :=
        mul_le_mul_of_nonneg_right hdiv hfS_nonneg
      linarith
    exact ⟨h1, h2⟩
  | some r =>
    rw [hrem] at hspec
    obtain ⟨hrS, hrmarg⟩ := hspec
    have hafter : sw.after = insert x (S.erase r) := by simp [sw, minSwap, hrem]
    have hrg : sw.removedGain f = marginalGain f (S.erase r) r := by
      simp [sw, SwapEntry.removedGain, hrem]
    have hrg_nonneg : 0 ≤ marginalGain f (S.erase r) r :=
      marginalGain_nonneg_of_monotone hmono (S.erase r) r
    by_cases hxS : x ∈ S
    · have hmg0 : marginalGain f S x = 0 := marginalGain_of_mem hxS
      have hfS0 : f S = 0 := by
        have hpos : 0 < Real.goldenRatio / (k : ℝ) := div_pos hφ_pos hk_pos
        nlinarith
      have hrg0 : marginalGain f (S.erase r) r = 0 := by
        rw [hfS0, zero_div] at hrmarg
        linarith
      have hfafter_nonneg : 0 ≤ f sw.after :=
        nonneg_of_empty_nonneg_of_monotone hf0.ge hmono sw.after
      rw [hrg, hrg0, hfS0]
      constructor <;> linarith
    · have hne : x ≠ r := fun h ↦ hxS (h ▸ hrS)
      have hrel : insert r sw.after = insert x S := by
        rw [hafter, Finset.insert_comm r x, Finset.insert_erase hrS]
      have hdecomp : f sw.after - f S = marginalGain f S x - marginalGain f sw.after r := by
        simp only [marginalGain, hrel]
        ring
      have hsub_erase : S.erase r ⊆ sw.after := by
        rw [hafter]
        exact Finset.subset_insert x _
      have hr_not_after : r ∉ sw.after := by
        rw [hafter]
        simp [hne.symm]
      have hdim : marginalGain f sw.after r ≤ marginalGain f (S.erase r) r :=
        hsub.marginalGain_le r hsub_erase hr_not_after
      have haux2 : Real.goldenRatio * marginalGain f (S.erase r) r ≤ marginalGain f S x := by
        have h1 : Real.goldenRatio * marginalGain f (S.erase r) r ≤
            Real.goldenRatio * (f S / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hrmarg hφ_pos.le
        have h2 : Real.goldenRatio * (f S / (k : ℝ)) = (Real.goldenRatio / (k : ℝ)) * f S := by
          ring
        linarith
      have htel : f S + (Real.goldenRatio - 1) * sw.removedGain f ≤ f sw.after := by
        rw [hrg]
        linarith
      have hmult : (1 + (Real.goldenRatio - 1) / (k : ℝ)) * f S ≤ f sw.after := by
        have hfrac : marginalGain f (S.erase r) r ≤ marginalGain f S x / Real.goldenRatio := by
          rw [le_div_iff₀ hφ_pos]
          linarith
        have hstep1 : ((Real.goldenRatio - 1) / Real.goldenRatio) * marginalGain f S x ≤
            f sw.after - f S := by
          have heq : ((Real.goldenRatio - 1) / Real.goldenRatio) * marginalGain f S x =
              marginalGain f S x - marginalGain f S x / Real.goldenRatio := by
            field_simp
          linarith
        have hstep2 : ((Real.goldenRatio - 1) / (k : ℝ)) * f S ≤
            ((Real.goldenRatio - 1) / Real.goldenRatio) * marginalGain f S x := by
          have hcoef_nonneg : 0 ≤ (Real.goldenRatio - 1) / Real.goldenRatio :=
            div_nonneg (by linarith) hφ_pos.le
          have hmul := mul_le_mul_of_nonneg_left hgain hcoef_nonneg
          have hsimp : ((Real.goldenRatio - 1) / Real.goldenRatio) *
              ((Real.goldenRatio / (k : ℝ)) * f S) =
              ((Real.goldenRatio - 1) / (k : ℝ)) * f S := by
            have hφne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
            field_simp
          linarith
        linarith
      exact ⟨htel, hmult⟩

private theorem ValidSwapChain.telescopic {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k)
    (hf0 : f ∅ = 0) (hmono : Monotone f) (hsub : IsSubmodular f)
    {S₀ S₁ : Finset α} {tr : List (SwapEntry α)} (h : ValidSwapChain f k S₀ S₁ tr) :
    f S₀ + (Real.goldenRatio - 1) * chasingRemovedGainSum f tr ≤ f S₁ := by
  induction tr generalizing S₀ with
  | nil =>
    rw [ValidSwapChain] at h
    subst h
    simp [chasingRemovedGainSum]
  | cons sw rest ih =>
    obtain ⟨hb, hr, ha, hg, hc, hrest⟩ := h
    have hsw : sw = ⟨S₀, sw.inserted, minSwapRemoved f k S₀, minSwap f k S₀ sw.inserted⟩ := by
      ext <;> simp [hb, hr, ha]
    have hstep := (swapEntry_step_ineqs hk hf0 hmono hsub hc hg).1
    have hih := ih hrest
    have hsum : chasingRemovedGainSum f (sw :: rest) =
        sw.removedGain f + chasingRemovedGainSum f rest := by
      simp [chasingRemovedGainSum]
    rw [hsum]
    have hstep' : f S₀ + (Real.goldenRatio - 1) * sw.removedGain f ≤ f sw.after := by
      rw [ha]
      simpa only [← hsw] using hstep
    linarith

private theorem ValidSwapChain.multiplicative {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k)
    (hf0 : f ∅ = 0) (hmono : Monotone f) (hsub : IsSubmodular f)
    {S₀ S₁ : Finset α} {tr : List (SwapEntry α)} (h : ValidSwapChain f k S₀ S₁ tr) :
    (1 + (Real.goldenRatio - 1) / (k : ℝ)) ^ tr.length * f S₀ ≤ f S₁ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hbase_nonneg : 0 ≤ 1 + (Real.goldenRatio - 1) / (k : ℝ) := by
    have := Real.one_lt_goldenRatio
    positivity
  induction tr generalizing S₀ with
  | nil =>
    rw [ValidSwapChain] at h
    subst h
    simp
  | cons sw rest ih =>
    obtain ⟨hb, hr, ha, hg, hc, hrest⟩ := h
    have hstep : (1 + (Real.goldenRatio - 1) / (k : ℝ)) * f S₀ ≤ f sw.after := by
      rw [ha]
      exact (swapEntry_step_ineqs hk hf0 hmono hsub hc hg).2
    have hih := ih hrest
    simp only [List.length_cons, pow_succ, mul_assoc]
    calc
      (1 + (Real.goldenRatio - 1) / (k : ℝ)) ^ rest.length *
          ((1 + (Real.goldenRatio - 1) / (k : ℝ)) * f S₀)
          ≤ (1 + (Real.goldenRatio - 1) / (k : ℝ)) ^ rest.length * f sw.after :=
            mul_le_mul_of_nonneg_left hstep (pow_nonneg hbase_nonneg rest.length)
      _ ≤ f S₁ := hih

private theorem ValidSwapChain.f_mono {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k)
    (hf0 : f ∅ = 0) (hmono : Monotone f) (hsub : IsSubmodular f)
    {S₀ S₁ : Finset α} {tr : List (SwapEntry α)} (h : ValidSwapChain f k S₀ S₁ tr) :
    f S₀ ≤ f S₁ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hge1 : 1 ≤ (1 + (Real.goldenRatio - 1) / (k : ℝ)) ^ tr.length := by
    refine one_le_pow₀ ?_
    have : 0 ≤ (Real.goldenRatio - 1) / (k : ℝ) :=
      div_nonneg (by linarith [Real.one_lt_goldenRatio]) hk_pos.le
    linarith
  have hf0_nonneg : 0 ≤ f S₀ := nonneg_of_empty_nonneg_of_monotone hf0.ge hmono S₀
  have hmul := h.multiplicative hk hf0 hmono hsub
  nlinarith

private theorem foldl_union_eq (A B : Finset α) (tr : List (SwapEntry α)) :
    tr.foldl (fun acc sw ↦ acc ∪ sw.after) (A ∪ B) =
      A ∪ tr.foldl (fun acc sw ↦ acc ∪ sw.after) B := by
  induction tr generalizing B with
  | nil => rfl
  | cons sw rest ih =>
    simp only [List.foldl_cons, Finset.union_assoc]
    exact ih (B ∪ sw.after)

private theorem subset_foldl_union (A : Finset α) (tr : List (SwapEntry α)) :
    A ⊆ tr.foldl (fun acc sw ↦ acc ∪ sw.after) A := by
  induction tr generalizing A with
  | nil => exact Finset.Subset.refl A
  | cons sw rest ih =>
    simp only [List.foldl_cons]
    exact Finset.subset_union_left.trans (ih (A ∪ sw.after))

private theorem ValidSwapChain.end_subset_foldl {f : Finset α → ℝ} {k : ℕ}
    {S₀ S₁ : Finset α} {tr : List (SwapEntry α)} (h : ValidSwapChain f k S₀ S₁ tr) :
    S₁ ⊆ tr.foldl (fun acc sw ↦ acc ∪ sw.after) S₀ := by
  induction tr generalizing S₀ with
  | nil =>
    rw [ValidSwapChain] at h
    subst h
    exact Finset.Subset.refl _
  | cons sw rest ih =>
    obtain ⟨_, _, _, _, _, hrest⟩ := h
    simp only [List.foldl_cons, foldl_union_eq]
    exact (ih hrest).trans Finset.subset_union_right

private theorem ValidSwapChain.peel {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k)
    (hf0 : f ∅ = 0) (hmono : Monotone f) (hsub : IsSubmodular f)
    {S₀ S₁ : Finset α} {tr : List (SwapEntry α)} (h : ValidSwapChain f k S₀ S₁ tr)
    {U : Finset α} (hS₁U : S₁ ⊆ U) :
    f (tr.foldl (fun acc sw ↦ acc ∪ sw.after) S₀ ∪ U) ≤
      f U + chasingRemovedGainSum f tr := by
  induction tr generalizing S₀ with
  | nil =>
    rw [ValidSwapChain] at h
    subst h
    simp only [List.foldl_nil, chasingRemovedGainSum, List.map_nil, List.sum_nil, add_zero]
    rw [Finset.union_eq_right.mpr hS₁U]
  | cons sw rest ih =>
    obtain ⟨hb, hr, ha, _, hc, hrest⟩ := h
    simp only [List.foldl_cons, foldl_union_eq, Finset.union_assoc]
    set W := rest.foldl (fun acc x ↦ acc ∪ x.after) sw.after ∪ U
    have hSW : sw.after ⊆ W := (subset_foldl_union sw.after rest).trans Finset.subset_union_left
    have hih : f W ≤ f U + chasingRemovedGainSum f rest := ih hrest
    have hsum : chasingRemovedGainSum f (sw :: rest) =
        sw.removedGain f + chasingRemovedGainSum f rest := by
      simp [chasingRemovedGainSum]
    rw [hsum]
    have hstep : f (S₀ ∪ W) ≤ f W + sw.removedGain f := by
      have hspec := minSwapRemoved_spec hk hf0 hsub hc
      cases hrem : minSwapRemoved f k S₀ with
      | none =>
        have hS₀_sub : S₀ ⊆ sw.after := by
          rw [ha]
          simp [minSwap, hrem]
        have hrg : sw.removedGain f = 0 := by simp [SwapEntry.removedGain, hr, hrem]
        rw [hrg, add_zero, Finset.union_eq_right.mpr (hS₀_sub.trans hSW)]
      | some r =>
        rw [hrem] at hspec
        have hrS₀ : r ∈ S₀ := hspec.1
        have herase_sub : S₀.erase r ⊆ W := by
          refine (?_ : S₀.erase r ⊆ sw.after).trans hSW
          rw [ha]
          simp [minSwap, hrem]
        have hunion : S₀ ∪ W = insert r W := by
          ext y
          simp only [Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro (hyS₀ | hyW)
            · by_cases hyr : y = r
              · exact Or.inl hyr
              · exact Or.inr (herase_sub (Finset.mem_erase.mpr ⟨hyr, hyS₀⟩))
            · exact Or.inr hyW
          · rintro (rfl | hyW)
            · exact Or.inl hrS₀
            · exact Or.inr hyW
        have hrg : sw.removedGain f = marginalGain f (S₀.erase r) r := by
          simp [SwapEntry.removedGain, hb, hr, hrem]
        rw [hunion, hrg]
        have hmg := hsub.marginalGain_le_of_monotone hmono r herase_sub
        have hdef : marginalGain f W r = f (insert r W) - f W := rfl
        linarith
    linarith

private theorem chasingInnerTrace_valid {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k) (hf0 : f ∅ = 0)
    (hsub : IsSubmodular f) (V : Finset α) :
    ∀ (m : ℕ) {S : Finset α}, S.card ≤ k →
      ValidSwapChain f k S (chasingInnerLoop f k V m S) (chasingInnerTrace f k V m S)
  | 0, _, _ => rfl
  | m + 1, S, hcard => by
    classical
    unfold chasingInnerLoop chasingInnerTrace chasingInnerStep
    by_cases h : ∃ x ∈ V, (Real.goldenRatio / (k : ℝ)) * f S ≤ marginalGain f S x
    · simp only [h, ↓reduceDIte]
      refine ⟨rfl, rfl, rfl, h.choose_spec.2, hcard, ?_⟩
      exact chasingInnerTrace_valid hk hf0 hsub V m (minSwap_card_le hk hf0 hsub hcard h.choose)
    · simp only [h, ↓reduceDIte]
      have hloc : IsLocalOptimum f k V S := isLocalOptimum_iff_not_exists.mpr h
      exact (chasingInnerLoop_of_localOpt m hloc).symm

private theorem chasingStepTrace_valid {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k) (hf0 : f ∅ = 0)
    (hsub : IsSubmodular f) (ε : ℝ) {st : ChasingState α} (hcard : st.solution.card ≤ k) (e : α) :
    ValidSwapChain f k st.solution (chasingStep f k ε st e).solution
      (chasingStepTrace f k ε st e) := by
  classical
  unfold chasingStep chasingStepTrace
  dsimp only
  by_cases htest : (Real.goldenRatio / (k : ℝ)) * f st.solution ≤ marginalGain f st.solution e
  · simp only [htest, ↓reduceIte]
    refine ⟨rfl, rfl, rfl, htest, hcard, ?_⟩
    exact chasingInnerTrace_valid hk hf0 hsub (insert e st.seen) (chasingExtraSwaps ε)
      (minSwap_card_le hk hf0 hsub hcard e)
  · simp only [htest, ↓reduceIte]
    exact chasingInnerTrace_valid hk hf0 hsub (insert e st.seen) (chasingExtraSwaps ε) hcard

private theorem chasingRangeTrace_valid {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k) (hf0 : f ∅ = 0)
    (hsub : IsSubmodular f) (ε : ℝ) (stream : List α) {τ t : ℕ}
    (hτt : τ ≤ t) (ht : t ≤ stream.length) :
    ValidSwapChain f k (chasingSolAt f k ε stream τ) (chasingSolAt f k ε stream t)
      (chasingRangeTrace f k ε stream τ t) := by
  induction t with
  | zero =>
    have hτ0 : τ = 0 := by omega
    subst hτ0
    rfl
  | succ t ih =>
    by_cases hτ_eq : τ = t + 1
    · subst hτ_eq
      rw [chasingRangeTrace_of_le f k ε stream le_rfl]
      rfl
    · have hτ_le : τ ≤ t := by omega
      have ht_lt : t < stream.length := by omega
      rw [chasingRangeTrace_succ_of_mem f k ε stream hτ_le ht_lt]
      have hstep_sol : chasingSolAt f k ε stream (t + 1) =
          (chasingStep f k ε (chasingStateAt f k ε stream t) stream[t]).solution := by
        change (chasingStateAt f k ε stream (t + 1)).solution = _
        rw [chasingStateAt_succ f k ε stream ht_lt]
      rw [hstep_sol]
      have hcard : (chasingStateAt f k ε stream t).solution.card ≤ k :=
        (chasingState_inv hk hf0 hsub ε (stream.take t)).2.card_le
      exact (ih hτ_le (by omega)).append (chasingStepTrace_valid hk hf0 hsub ε hcard stream[t])

/-- **Claim 5.3 (`cl:telescopic`, repaired `r_ℓ` form matching `main.tex:449,524,550`)**:
For any `τ ≤ t ≤ stream.length`,
`f(S_t) ≥ f(S_τ) + (φ - 1) * ∑_{ℓ=1}^L f(r_ℓ | A_{ℓ-1} \ {r_ℓ})`. -/
theorem chasing_telescopic {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k) (hf0 : f ∅ = 0)
    (hmono : Monotone f) (hsub : IsSubmodular f) (ε : ℝ) (stream : List α)
    {τ t : ℕ} (hτt : τ ≤ t) (ht : t ≤ stream.length) :
    f (chasingSolAt f k ε stream τ) +
        (Real.goldenRatio - 1) *
          chasingRemovedGainSum f (chasingRangeTrace f k ε stream τ t) ≤
      f (chasingSolAt f k ε stream t) :=
  (chasingRangeTrace_valid hk hf0 hsub ε stream hτt ht).telescopic hk hf0 hmono hsub

/-- **Claim 5.5 (`cl:multiplicative`)**: For any `τ ≤ t ≤ stream.length`,
`f(S_t) ≥ (1 + (φ - 1) / k)^L * f(S_τ)`, where `L` is the number of swaps between `τ` and `t`. -/
theorem chasing_multiplicative {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k) (hf0 : f ∅ = 0)
    (hmono : Monotone f) (hsub : IsSubmodular f) (ε : ℝ) (stream : List α)
    {τ t : ℕ} (hτt : τ ≤ t) (ht : t ≤ stream.length) :
    (1 + (Real.goldenRatio - 1) / (k : ℝ)) ^
        (chasingRangeTrace f k ε stream τ t).length *
        f (chasingSolAt f k ε stream τ) ≤
      f (chasingSolAt f k ε stream t) :=
  (chasingRangeTrace_valid hk hf0 hsub ε stream hτt ht).multiplicative hk hf0 hmono hsub

/-- The objective value `f(S_t)` maintained by `Chasing-Local-Opt` is non-decreasing in `t`. -/
theorem chasingSolAt_mono {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k) (hf0 : f ∅ = 0)
    (hmono : Monotone f) (hsub : IsSubmodular f) (ε : ℝ) (stream : List α)
    {τ t : ℕ} (hτt : τ ≤ t) (ht : t ≤ stream.length) :
    f (chasingSolAt f k ε stream τ) ≤ f (chasingSolAt f k ε stream t) :=
  (chasingRangeTrace_valid hk hf0 hsub ε stream hτt ht).f_mono hk hf0 hmono hsub

private def rangeNewElements (stream : List α) (τ : ℕ) : ℕ → Finset α
  | 0 => ∅
  | t + 1 =>
    if ht : τ ≤ t ∧ t < stream.length then
      insert stream[t] (rangeNewElements stream τ t)
    else
      rangeNewElements stream τ t

private theorem rangeNewElements_of_le (stream : List α) {τ t : ℕ} (h : t ≤ τ) :
    rangeNewElements stream τ t = ∅ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold rangeNewElements
    have hnot : ¬ (τ ≤ t ∧ t < stream.length) := by omega
    simp only [hnot, ↓reduceDIte]
    exact ih (by omega)

private theorem rangeNewElements_succ_of_mem (stream : List α) {τ t : ℕ}
    (hτ : τ ≤ t) (ht : t < stream.length) :
    rangeNewElements stream τ (t + 1) = insert stream[t] (rangeNewElements stream τ t) := by
  conv_lhs => unfold rangeNewElements
  split_ifs with h
  · rfl
  · exact (h ⟨hτ, ht⟩).elim

private theorem chasingInserted_subset_rangeNew (stream : List α) {τ t : ℕ}
    (hτt : τ ≤ t) (ht : t ≤ stream.length) :
    chasingInserted stream τ t ⊆ rangeNewElements stream τ t := by
  induction t with
  | zero =>
    have hτ0 : τ = 0 := by omega
    subst hτ0
    simp [chasingInserted, rangeNewElements]
  | succ t ih =>
    by_cases hτ_eq : τ = t + 1
    · subst hτ_eq
      simp [chasingInserted]
    · have hτ_le : τ ≤ t := by omega
      have ht_lt : t < stream.length := by omega
      rw [rangeNewElements_succ_of_mem stream hτ_le ht_lt]
      intro x hx
      obtain ⟨hx_take, hx_not⟩ := Finset.mem_sdiff.mp hx
      rw [toFinset_take_succ stream ht_lt] at hx_take
      rcases Finset.mem_insert.mp hx_take with rfl | hx_prev
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (ih hτ_le (by omega) (Finset.mem_sdiff.mpr ⟨hx_prev, hx_not⟩))

private theorem chasing_local1_aux {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k) (hf0 : f ∅ = 0)
    (hmono : Monotone f) (hsub : IsSubmodular f) (ε : ℝ) (stream : List α) {τ : ℕ} :
    ∀ {t : ℕ}, τ ≤ t → t ≤ stream.length →
      ∀ {U : Finset α}, chasingSolAt f k ε stream t ⊆ U →
        f (rangeNewElements stream τ t ∪ chasingVisited f k ε stream τ t ∪ U) ≤
          f U + chasingRejectedGainSum f k ε stream τ t +
            chasingRemovedGainSum f (chasingRangeTrace f k ε stream τ t)
  | 0, hτt, _, U, hSU => by
    have hτ0 : τ = 0 := by omega
    subst hτ0
    simp only [rangeNewElements, chasingVisited, chasingRangeTrace, List.foldl_nil,
      Finset.empty_union, chasingRejectedGainSum, chasingRemovedGainSum, List.map_nil,
      List.sum_nil, add_zero]
    rw [Finset.union_eq_right.mpr hSU]
  | t + 1, hτt, ht, U, hSU => by
    classical
    by_cases hτ_eq : τ = t + 1
    · subst hτ_eq
      rw [rangeNewElements_of_le stream le_rfl, chasingRejectedGainSum_of_le f k ε stream le_rfl]
      simp only [chasingVisited, chasingRangeTrace_of_le f k ε stream le_rfl, List.foldl_nil,
        Finset.empty_union, chasingRemovedGainSum, List.map_nil, List.sum_nil, add_zero]
      rw [Finset.union_eq_right.mpr hSU]
    · have hτ_le : τ ≤ t := by omega
      have ht_lt : t < stream.length := by omega
      set st := chasingStateAt f k ε stream t
      set S_t := chasingSolAt f k ε stream t
      set S_next := chasingSolAt f k ε stream (t + 1)
      set e := stream[t]
      set stepTr := chasingStepTrace f k ε st e
      have hS_t_eq : st.solution = S_t := rfl
      have hS_next_eq : S_next = (chasingStep f k ε st e).solution := by
        change (chasingStateAt f k ε stream (t + 1)).solution = _
        rw [chasingStateAt_succ f k ε stream ht_lt]
      have hcard_t : st.solution.card ≤ k :=
        (chasingState_inv hk hf0 hsub ε (stream.take t)).2.card_le
      have hstep_valid : ValidSwapChain f k S_t S_next stepTr := by
        rw [hS_next_eq, ← hS_t_eq]
        exact chasingStepTrace_valid hk hf0 hsub ε hcard_t e
      have hprev_valid : ValidSwapChain f k (chasingSolAt f k ε stream τ) S_t
          (chasingRangeTrace f k ε stream τ t) :=
        chasingRangeTrace_valid hk hf0 hsub ε stream hτ_le (by omega)
      have hrange_eq : chasingRangeTrace f k ε stream τ (t + 1) =
          chasingRangeTrace f k ε stream τ t ++ stepTr :=
        chasingRangeTrace_succ_of_mem f k ε stream hτ_le ht_lt
      have hnew_eq : rangeNewElements stream τ (t + 1) =
          insert e (rangeNewElements stream τ t) :=
        rangeNewElements_succ_of_mem stream hτ_le ht_lt
      have hvis_eq : chasingVisited f k ε stream τ (t + 1) =
          chasingVisited f k ε stream τ t ∪
            stepTr.foldl (fun acc sw ↦ acc ∪ sw.after) S_t := by
        have hS_sub : S_t ⊆ chasingVisited f k ε stream τ t := hprev_valid.end_subset_foldl
        have hun : chasingVisited f k ε stream τ t =
            chasingVisited f k ε stream τ t ∪ S_t := (Finset.union_eq_left.mpr hS_sub).symm
        change (chasingRangeTrace f k ε stream τ (t + 1)).foldl (fun acc sw ↦ acc ∪ sw.after)
          (chasingSolAt f k ε stream τ) = _
        rw [hrange_eq, List.foldl_append]
        change stepTr.foldl (fun acc sw ↦ acc ∪ sw.after) (chasingVisited f k ε stream τ t) = _
        conv_lhs => rw [hun]
        exact foldl_union_eq _ S_t stepTr
      have hrem_eq : chasingRemovedGainSum f (chasingRangeTrace f k ε stream τ (t + 1)) =
          chasingRemovedGainSum f (chasingRangeTrace f k ε stream τ t) +
            chasingRemovedGainSum f stepTr := by
        simp [chasingRemovedGainSum, hrange_eq]
      have hpeel : f (stepTr.foldl (fun acc sw ↦ acc ∪ sw.after) S_t ∪ U) ≤
          f U + chasingRemovedGainSum f stepTr :=
        hstep_valid.peel hk hf0 hmono hsub hSU
      set W₁ := stepTr.foldl (fun acc sw ↦ acc ∪ sw.after) S_t ∪ U
      have hS_t_sub_W₁ : S_t ⊆ W₁ :=
        (subset_foldl_union S_t stepTr).trans Finset.subset_union_left
      rw [hnew_eq, hvis_eq, hrem_eq]
      by_cases hpass : (Real.goldenRatio / (k : ℝ)) * f S_t ≤ marginalGain f S_t e
      · rw [chasingRejectedGainSum_succ_of_pass f k ε stream hτ_le ht_lt hpass]
        have he_in_step : e ∈ stepTr.foldl (fun acc sw ↦ acc ∪ sw.after) S_t := by
          have hstep_cons : stepTr = ⟨S_t, e, minSwapRemoved f k S_t, minSwap f k S_t e⟩ ::
              chasingInnerTrace f k (insert e st.seen) (chasingExtraSwaps ε)
                (minSwap f k S_t e) := by
            simp only [stepTr, chasingStepTrace, hS_t_eq, hpass, ↓reduceIte]
          rw [hstep_cons, List.foldl_cons]
          exact subset_foldl_union _ _ (Finset.mem_union_right _ (mem_minSwap_self f k S_t e))
        have hset_eq : insert e (rangeNewElements stream τ t) ∪
            (chasingVisited f k ε stream τ t ∪
              stepTr.foldl (fun acc sw ↦ acc ∪ sw.after) S_t) ∪ U =
            rangeNewElements stream τ t ∪ chasingVisited f k ε stream τ t ∪ W₁ := by
          ext x
          simp only [W₁, Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro (((rfl | h1) | (h2 | h3)) | h4)
            · exact Or.inr (Or.inl he_in_step)
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr h2)
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr h4)
          · rintro ((h1 | h2) | (h3 | h4))
            · exact Or.inl (Or.inl (Or.inr h1))
            · exact Or.inl (Or.inr (Or.inl h2))
            · exact Or.inl (Or.inr (Or.inr h3))
            · exact Or.inr h4
        rw [hset_eq]
        have hih := chasing_local1_aux hk hf0 hmono hsub ε stream hτ_le (by omega) hS_t_sub_W₁
        linarith
      · push Not at hpass
        rw [chasingRejectedGainSum_succ_of_fail f k ε stream hτ_le ht_lt hpass]
        have hset_eq : insert e (rangeNewElements stream τ t) ∪
            (chasingVisited f k ε stream τ t ∪
              stepTr.foldl (fun acc sw ↦ acc ∪ sw.after) S_t) ∪ U =
            rangeNewElements stream τ t ∪ chasingVisited f k ε stream τ t ∪ insert e W₁ := by
          ext x
          simp only [W₁, Finset.mem_union, Finset.mem_insert]
          tauto
        rw [hset_eq]
        have hih := chasing_local1_aux hk hf0 hmono hsub ε stream hτ_le (by omega)
          (hS_t_sub_W₁.trans (Finset.subset_insert e W₁))
        have hmg_le : f (insert e W₁) - f W₁ ≤ marginalGain f S_t e :=
          hsub.marginalGain_le_of_monotone hmono e hS_t_sub_W₁
        linarith

/-- **Exact backward-peeling form of Claim 5.4 (`cl:local1`)**: unconditionally for all `k > 0`,
`ε : ℝ`, and `τ ≤ t ≤ stream.length`,
`f(I ∪ A) ≤ f(S_t) + chasingRejectedGainSum + ∑_{ℓ=1}^L f(r_ℓ | A_{ℓ-1} \ {r_ℓ})`. -/
theorem chasing_local1_exact {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k) (hf0 : f ∅ = 0)
    (hmono : Monotone f) (hsub : IsSubmodular f) (ε : ℝ) (stream : List α)
    {τ t : ℕ} (hτt : τ ≤ t) (ht : t ≤ stream.length) :
    f (chasingInserted stream τ t ∪ chasingVisited f k ε stream τ t) ≤
      f (chasingSolAt f k ε stream t) +
        chasingRejectedGainSum f k ε stream τ t +
        chasingRemovedGainSum f (chasingRangeTrace f k ε stream τ t) := by
  have hsub1 : chasingInserted stream τ t ∪ chasingVisited f k ε stream τ t ⊆
      rangeNewElements stream τ t ∪ chasingVisited f k ε stream τ t ∪
        chasingSolAt f k ε stream t :=
    (Finset.union_subset_union_left (chasingInserted_subset_rangeNew stream hτt ht)).trans
      Finset.subset_union_left
  calc
    f (chasingInserted stream τ t ∪ chasingVisited f k ε stream τ t)
        ≤ f (rangeNewElements stream τ t ∪ chasingVisited f k ε stream τ t ∪
            chasingSolAt f k ε stream t) := hmono hsub1
    _ ≤ f (chasingSolAt f k ε stream t) +
          chasingRejectedGainSum f k ε stream τ t +
          chasingRemovedGainSum f (chasingRangeTrace f k ε stream τ t) :=
        chasing_local1_aux hk hf0 hmono hsub ε stream hτt ht (Finset.Subset.refl _)

private theorem chasingRejectedGainSum_le {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k) (hf0 : f ∅ = 0)
    (hmono : Monotone f) (hsub : IsSubmodular f) (ε : ℝ) (stream : List α)
    {τ t : ℕ} (hτt : τ ≤ t) (ht : t ≤ stream.length) :
    chasingRejectedGainSum f k ε stream τ t ≤
      ((t - τ : ℕ) : ℝ) * ((Real.goldenRatio / (k : ℝ)) * f (chasingSolAt f k ε stream t)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hφk_nonneg : 0 ≤ Real.goldenRatio / (k : ℝ) := div_nonneg Real.goldenRatio_pos.le hk_pos.le
  induction t with
  | zero =>
    have hτ0 : τ = 0 := by omega
    subst hτ0
    simp [chasingRejectedGainSum]
  | succ t ih =>
    by_cases hτ_eq : τ = t + 1
    · subst hτ_eq
      rw [chasingRejectedGainSum_of_le f k ε stream le_rfl]
      simp
    · have hτ_le : τ ≤ t := by omega
      have ht_lt : t < stream.length := by omega
      have hmono_val : f (chasingSolAt f k ε stream t) ≤ f (chasingSolAt f k ε stream (t + 1)) :=
        chasingSolAt_mono hk hf0 hmono hsub ε stream (Nat.le_succ t) ht
      have hih := ih hτ_le (by omega)
      have hih_up : chasingRejectedGainSum f k ε stream τ t ≤
          ((t - τ : ℕ) : ℝ) *
            ((Real.goldenRatio / (k : ℝ)) * f (chasingSolAt f k ε stream (t + 1))) := by
        refine hih.trans ?_
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmono_val hφk_nonneg) (Nat.cast_nonneg _)
      have hcast : ((t + 1 - τ : ℕ) : ℝ) = ((t - τ : ℕ) : ℝ) + 1 := by
        have hnat : t + 1 - τ = (t - τ) + 1 := by omega
        rw [hnat, Nat.cast_add, Nat.cast_one]
      rw [hcast, add_mul, one_mul]
      by_cases hpass : (Real.goldenRatio / (k : ℝ)) * f (chasingSolAt f k ε stream t) ≤
          marginalGain f (chasingSolAt f k ε stream t) stream[t]
      · rw [chasingRejectedGainSum_succ_of_pass f k ε stream hτ_le ht_lt hpass]
        have hnonneg : 0 ≤ (Real.goldenRatio / (k : ℝ)) * f (chasingSolAt f k ε stream (t + 1)) :=
          mul_nonneg hφk_nonneg (nonneg_of_empty_nonneg_of_monotone hf0.ge hmono _)
        linarith
      · push Not at hpass
        rw [chasingRejectedGainSum_succ_of_fail f k ε stream hτ_le ht_lt hpass]
        have hterm : marginalGain f (chasingSolAt f k ε stream t) stream[t] ≤
            (Real.goldenRatio / (k : ℝ)) * f (chasingSolAt f k ε stream (t + 1)) :=
          hpass.le.trans (mul_le_mul_of_nonneg_left hmono_val hφk_nonneg)
        linarith

/-- **Claim 5.4 (`cl:local1`) under `1 ≤ ε * k`**: whenever `t - τ ≤ ⌈ε * k⌉` and `1 ≤ ε * k`,
`f(I ∪ A) ≤ (1 + 4ε) * f(S_t) + ∑_{ℓ=1}^L f(r_ℓ | A_{ℓ-1} \ {r_ℓ})`. -/
theorem chasing_local1_of_one_le_eps_mul_k {f : Finset α → ℝ} {k : ℕ} (hk : 0 < k)
    (hf0 : f ∅ = 0) (hmono : Monotone f) (hsub : IsSubmodular f) {ε : ℝ} (hε0 : 0 < ε)
    (hεk : 1 ≤ ε * (k : ℝ)) (stream : List α) {τ t : ℕ} (hτt : τ ≤ t) (ht : t ≤ stream.length)
    (hgap : t - τ ≤ Nat.ceil (ε * (k : ℝ))) :
    f (chasingInserted stream τ t ∪ chasingVisited f k ε stream τ t) ≤
      (1 + 4 * ε) * f (chasingSolAt f k ε stream t) +
        chasingRemovedGainSum f (chasingRangeTrace f k ε stream τ t) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfS_nonneg : 0 ≤ f (chasingSolAt f k ε stream t) :=
    nonneg_of_empty_nonneg_of_monotone hf0.ge hmono _
  have hceil_le : (Nat.ceil (ε * (k : ℝ)) : ℝ) ≤ 2 * (ε * (k : ℝ)) := by
    have hlt : (Nat.ceil (ε * (k : ℝ)) : ℝ) < ε * (k : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hε0.le hk_pos.le)
    linarith
  have hdiff_le : ((t - τ : ℕ) : ℝ) ≤ 2 * (ε * (k : ℝ)) :=
    (Nat.cast_le.mpr hgap).trans hceil_le
  have hcoef : ((t - τ : ℕ) : ℝ) * (Real.goldenRatio / (k : ℝ)) ≤ 4 * ε := by
    have hφ2 : Real.goldenRatio / (k : ℝ) ≤ 2 / (k : ℝ) :=
      div_le_div_of_nonneg_right Real.goldenRatio_lt_two.le hk_pos.le
    calc
      ((t - τ : ℕ) : ℝ) * (Real.goldenRatio / (k : ℝ))
          ≤ (2 * (ε * (k : ℝ))) * (2 / (k : ℝ)) :=
            mul_le_mul hdiff_le hφ2 (div_nonneg Real.goldenRatio_pos.le hk_pos.le) (by positivity)
      _ = 4 * ε := by field_simp; ring
  have hrej := chasingRejectedGainSum_le hk hf0 hmono hsub ε stream hτt ht
  have hrej_le : chasingRejectedGainSum f k ε stream τ t ≤
      (4 * ε) * f (chasingSolAt f k ε stream t) := by
    calc
      chasingRejectedGainSum f k ε stream τ t
          ≤ (((t - τ : ℕ) : ℝ) * (Real.goldenRatio / (k : ℝ))) *
              f (chasingSolAt f k ε stream t) := by
            simpa only [mul_assoc] using hrej
      _ ≤ (4 * ε) * f (chasingSolAt f k ε stream t) :=
            mul_le_mul_of_nonneg_right hcoef hfS_nonneg
  have hexact := chasing_local1_exact hk hf0 hmono hsub ε stream hτt ht
  linarith

/-- `S_τ` is always contained in `chasingVisited f k ε stream τ t`. -/
theorem chasingSolAt_subset_chasingVisited (f : Finset α → ℝ) (k : ℕ) (ε : ℝ)
    (stream : List α) (τ t : ℕ) :
    chasingSolAt f k ε stream τ ⊆ chasingVisited f k ε stream τ t :=
  subset_foldl_union _ _

end TraceClaims

end Papers.arxiv_2405_19977
