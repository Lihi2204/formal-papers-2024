module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhui Zhu, Samik Basu, A. Pavan,
   "Regularized Unconstrained Weakly Submodular Maximization", arXiv:2408.04620,
   https://arxiv.org/abs/2408.04620, DOI: https://doi.org/10.1145/3627673.3679651. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.Submodular.ValueQuery
public import Papers.arxiv_2408_04620.Defs
import CslibFrontier.Foundations.Data.List.EraseDups
import Papers.arxiv_2408_04620.CaseAnalysis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modified ROI Algorithm and Theorem 3 (`th:modified-roi`)

This module formalizes the Modified ROI greedy baseline algorithm (`main.tex:1194-1200`) and proves
Theorem 3 (`th:modified-roi`, `main.tex:1196-1200`) of Yanhui Zhu, Samik Basu, and A. Pavan,
*Regularized Unconstrained Weakly Submodular Maximization* (`arXiv:2408.04620`), under standard
Lean axioms for all monotone, normalized, `γ`-weakly submodular functions (`γ ∈ (0, 1]`) and
positive modular cost functions.

## Main definitions

* `Papers.arxiv_2408_04620.modifiedROI`: pure deterministic Modified ROI algorithm.
* `Papers.arxiv_2408_04620.modifiedROIQuery`: `FreeM (ValueQuery α ℝ)` value-oracle query
  program implementing Modified ROI using `Cslib.Query.ValueQuery`.

## Main results

* `eval_modifiedROIQuery_oracleOf`: `modifiedROIQuery` evaluates to `modifiedROI`.
* `countQueries_modifiedROIQuery_le`: `modifiedROIQuery` makes at most
  `1 + n * (n + 1) / 2 ≤ n^2 + 1` value-oracle calls (`O(n^2)`).
* `theorem_modified_roi`: full approximation guarantee (`th:modified-roi`, `main.tex:1196-1200`):
  `γ * f OPT - c OPT - (c OPT / γ) * log (f OPT / c OPT) ≤ f S̃ - c S̃`.
* `theorem_modified_roi_witness`: non-degenerate strictly weakly submodular (`γ = 1/2`,
  non-submodular) joint-hypothesis witness.
-/

public section

namespace Papers.arxiv_2408_04620

open Cslib
open Cslib.Algorithms.Lean.Submodular
open Cslib.Query

/-! ## Pure and Value-Oracle Presentations of Modified ROI -/

/-- Pure left-to-right candidate scan finding `(bestElem, bestDens, bestVal)` maximizing
`(f (insert c S) - fS) / w c` over `cs`, initialized at `(best, bestDens, bestVal)`. -/
@[expose] noncomputable def scanBestDensity {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (w : α → ℝ) (S : Finset α) (fS : ℝ)
    (best : α) (bestDens bestVal : ℝ) : List α → α × ℝ × ℝ
  | [] => (best, bestDens, bestVal)
  | c :: cs =>
    let v := f (insert c S)
    let d := (v - fS) / w c
    if bestDens < d then
      scanBestDensity f w S fS c d v cs
    else
      scanBestDensity f w S fS best bestDens bestVal cs

/-- Pure Modified ROI loop with fuel `r`, deduplicated ground list `u`, current partial solution
`S` (with cached value `fS`), and best partial solution `(bestS, bestP)` seen so far. -/
@[expose] noncomputable def modifiedROILoop {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (w : α → ℝ) (γ : ℝ) (u : List α) :
    ℕ → Finset α → ℝ → Finset α → ℝ → Finset α
  | 0, _, _, bestS, _ => bestS
  | r + 1, S, fS, bestS, bestP =>
    match u.filter (· ∉ S) with
    | [] => bestS
    | c₀ :: cs =>
      let v₀ := f (insert c₀ S)
      let d₀ := (v₀ - fS) / w c₀
      let (e, d, v) := scanBestDensity f w S fS c₀ d₀ v₀ cs
      if γ < d then
        let S' := insert e S
        let p' := v - modularCost w S'
        if bestP < p' then
          modifiedROILoop f w γ u r S' v S' p'
        else
          modifiedROILoop f w γ u r S' v bestS bestP
      else
        bestS

/-- Pure deterministic Modified ROI algorithm (`main.tex:1194-1200`) on ground list `xs`. -/
@[expose] noncomputable def modifiedROI {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (w : α → ℝ) (γ : ℝ) (xs : List α) : Finset α :=
  let u := xs.eraseDups
  let f0 := f ∅
  modifiedROILoop f w γ u u.length ∅ f0 ∅ f0

/-- Value-oracle scan in `FreeM (ValueQuery α ℝ)` evaluating `insert c S` once per candidate. -/
@[expose] noncomputable def scanBestDensityQuery {α : Type} [DecidableEq α]
    (w : α → ℝ) (S : Finset α) (fS : ℝ)
    (best : α) (bestDens bestVal : ℝ) : List α → FreeM (ValueQuery α ℝ) (α × ℝ × ℝ)
  | [] => pure (best, bestDens, bestVal)
  | c :: cs => do
    let v ← ValueQuery.ask (insert c S)
    let d := (v - fS) / w c
    if bestDens < d then
      scanBestDensityQuery w S fS c d v cs
    else
      scanBestDensityQuery w S fS best bestDens bestVal cs

/-- Value-oracle Modified ROI loop in `FreeM (ValueQuery α ℝ)`. -/
@[expose] noncomputable def modifiedROILoopQuery {α : Type} [DecidableEq α]
    (w : α → ℝ) (γ : ℝ) (u : List α) :
    ℕ → Finset α → ℝ → Finset α → ℝ → FreeM (ValueQuery α ℝ) (Finset α)
  | 0, _, _, bestS, _ => pure bestS
  | r + 1, S, fS, bestS, bestP =>
    match u.filter (· ∉ S) with
    | [] => pure bestS
    | c₀ :: cs => do
      let v₀ ← ValueQuery.ask (insert c₀ S)
      let d₀ := (v₀ - fS) / w c₀
      let (e, d, v) ← scanBestDensityQuery w S fS c₀ d₀ v₀ cs
      if γ < d then
        let S' := insert e S
        let p' := v - modularCost w S'
        if bestP < p' then
          modifiedROILoopQuery w γ u r S' v S' p'
        else
          modifiedROILoopQuery w γ u r S' v bestS bestP
      else
        pure bestS

/-- Value-oracle query program for Modified ROI (`main.tex:1194-1200`) in
`FreeM (ValueQuery α ℝ)`. -/
@[expose] noncomputable def modifiedROIQuery {α : Type} [DecidableEq α]
    (w : α → ℝ) (γ : ℝ) (xs : List α) : FreeM (ValueQuery α ℝ) (Finset α) := do
  let u := xs.eraseDups
  let f0 ← ValueQuery.ask ∅
  modifiedROILoopQuery w γ u u.length ∅ f0 ∅ f0

/-! ## Oracle Equivalence and Quadratic Query Complexity (`O(n^2)`) -/

private theorem scanBestDensity_spec {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (w : α → ℝ) (S : Finset α)
    (best : α) (bestDens bestVal : ℝ) (cs : List α)
    (hbestVal : bestVal = f (insert best S))
    (hbestDens : bestDens = density f w S best) :
    let res := scanBestDensity f w S (f S) best bestDens bestVal cs
    (res.1 = best ∨ res.1 ∈ cs) ∧
    res.2.2 = f (insert res.1 S) ∧
    res.2.1 = density f w S res.1 ∧
    bestDens ≤ res.2.1 ∧
    ∀ c ∈ cs, density f w S c ≤ res.2.1 := by
  induction cs generalizing best bestDens bestVal with
  | nil =>
    simp only [scanBestDensity, List.not_mem_nil, false_implies, implies_true, and_true,
      or_false, le_rfl, true_and]
    exact ⟨hbestVal, hbestDens⟩
  | cons c cs ih =>
    simp only [scanBestDensity]
    have hd : (f (insert c S) - f S) / w c = density f w S c := rfl
    split_ifs with hlt
    · obtain ⟨hmem, hval, hdens, hge, hall⟩ := ih c ((f (insert c S) - f S) / w c)
        (f (insert c S)) rfl hd
      refine ⟨?_, hval, hdens, hlt.le.trans hge, ?_⟩
      · rcases hmem with heq | hmem
        · rw [heq]; exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem c hmem)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hd ▸ hge
        · exact hall x hx'
    · push Not at hlt
      obtain ⟨hmem, hval, hdens, hge, hall⟩ := ih best bestDens bestVal hbestVal hbestDens
      refine ⟨?_, hval, hdens, hge, ?_⟩
      · rcases hmem with heq | hmem
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem c hmem)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact (hd ▸ hlt).trans hge
        · exact hall x hx'

private theorem eval_scanBestDensityQuery {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (w : α → ℝ) (S : Finset α) (fS : ℝ)
    (best : α) (bestDens bestVal : ℝ) (cs : List α) :
    (scanBestDensityQuery w S fS best bestDens bestVal cs).eval oracle =
      scanBestDensity (fun T => oracle (.value T)) w S fS best bestDens bestVal cs := by
  induction cs generalizing best bestDens bestVal with
  | nil => rfl
  | cons c cs ih =>
    simp only [scanBestDensityQuery, scanBestDensity, FreeM.eval_bind, ValueQuery.eval_ask]
    by_cases h : bestDens < (oracle (.value (insert c S)) - fS) / w c <;> simp [h, ih]

private theorem countQueries_scanBestDensityQuery {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (w : α → ℝ) (S : Finset α) (fS : ℝ)
    (best : α) (bestDens bestVal : ℝ) (cs : List α) :
    (scanBestDensityQuery w S fS best bestDens bestVal cs).countQueries oracle = cs.length := by
  induction cs generalizing best bestDens bestVal with
  | nil => simp [scanBestDensityQuery]
  | cons c cs ih =>
    simp only [scanBestDensityQuery, FreeM.countQueries_bind, ValueQuery.countQueries_ask,
      ValueQuery.eval_ask]
    by_cases h : bestDens < (oracle (.value (insert c S)) - fS) / w c <;>
      simp [h, ih, Nat.add_comm]

private theorem eval_modifiedROILoopQuery {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (w : α → ℝ) (γ : ℝ) (u : List α) (r : ℕ)
    (S : Finset α) (fS : ℝ) (bestS : Finset α) (bestP : ℝ) :
    (modifiedROILoopQuery w γ u r S fS bestS bestP).eval oracle =
      modifiedROILoop (fun T => oracle (.value T)) w γ u r S fS bestS bestP := by
  induction r generalizing S fS bestS bestP with
  | zero => rfl
  | succ r ih =>
    simp only [modifiedROILoopQuery, modifiedROILoop]
    cases u.filter (· ∉ S) with
    | nil => rfl
    | cons c₀ cs =>
      simp only [FreeM.eval_bind, ValueQuery.eval_ask, eval_scanBestDensityQuery]
      set res := scanBestDensity (fun T => oracle (.value T)) w S fS c₀
        ((oracle (.value (insert c₀ S)) - fS) / w c₀) (oracle (.value (insert c₀ S))) cs
      by_cases h1 : γ < res.2.1
      · by_cases h2 : bestP < res.2.2 - modularCost w (insert res.1 S) <;>
          simp [h1, h2, ih]
      · simp [h1]

/-- Evaluating `modifiedROIQuery` against `ValueQuery.oracleOf f` recovers `modifiedROI`. -/
theorem eval_modifiedROIQuery_oracleOf {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (w : α → ℝ) (γ : ℝ) (xs : List α) :
    (modifiedROIQuery w γ xs).eval (ValueQuery.oracleOf f) = modifiedROI f w γ xs := by
  simp only [modifiedROIQuery, modifiedROI, FreeM.eval_bind, ValueQuery.eval_ask,
    ValueQuery.oracleOf_value, eval_modifiedROILoopQuery]

private theorem length_filter_notMem_eq {α : Type*} [DecidableEq α]
    {u : List α} (hu : u.Nodup) {S : Finset α} (hS : S ⊆ u.toFinset) :
    (u.filter (· ∉ S)).length = u.length - S.card := by
  have hfin : (u.filter (· ∉ S)).toFinset = u.toFinset \ S := by
    ext x; simp
  rw [← List.toFinset_card_of_nodup (hu.filter _), hfin,
    Finset.card_sdiff_of_subset hS, List.toFinset_card_of_nodup hu]

private theorem scanBestDensity_fst_mem {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (w : α → ℝ) (S : Finset α) (fS : ℝ)
    (b : α) (bd bv : ℝ) (l : List α) :
    (scanBestDensity f w S fS b bd bv l).1 = b ∨
      (scanBestDensity f w S fS b bd bv l).1 ∈ l := by
  induction l generalizing b bd bv with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [scanBestDensity]
    split_ifs
    · rcases ih _ _ _ with heq | hx
      · exact Or.inr (heq ▸ List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem x hx)
    · rcases ih _ _ _ with heq | hx
      · exact Or.inl heq
      · exact Or.inr (List.mem_cons_of_mem x hx)

private theorem countQueries_modifiedROILoopQuery_le {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (w : α → ℝ) (γ : ℝ)
    {u : List α} (hu : u.Nodup) (r : ℕ) {S : Finset α} (hS : S ⊆ u.toFinset)
    (fS : ℝ) (bestS : Finset α) (bestP : ℝ) :
    (modifiedROILoopQuery w γ u r S fS bestS bestP).countQueries oracle ≤
      ∑ t ∈ Finset.range r, (u.length - S.card - t) := by
  induction r generalizing S fS bestS bestP with
  | zero => simp [modifiedROILoopQuery]
  | succ r ih =>
    simp only [modifiedROILoopQuery]
    cases hfilt : u.filter (· ∉ S) with
    | nil => simp
    | cons c₀ cs =>
      simp only [FreeM.countQueries_bind, ValueQuery.countQueries_ask, ValueQuery.eval_ask,
        countQueries_scanBestDensityQuery, eval_scanBestDensityQuery]
      have hlen : 1 + cs.length = u.length - S.card := by
        have h := length_filter_notMem_eq hu hS
        rw [hfilt, List.length_cons] at h
        omega
      set res := scanBestDensity (fun T => oracle (.value T)) w S fS c₀
        ((oracle (.value (insert c₀ S)) - fS) / w c₀) (oracle (.value (insert c₀ S))) cs
      have hres_mem : res.1 ∈ u.filter (· ∉ S) := by
        rw [hfilt]
        exact List.mem_cons.mpr (scanBestDensity_fst_mem _ w S fS c₀ _ _ cs)
      have he_u : res.1 ∈ u := (List.mem_filter.mp hres_mem).1
      have he_notS : res.1 ∉ S := of_decide_eq_true (List.mem_filter.mp hres_mem).2
      have hS' : insert res.1 S ⊆ u.toFinset :=
        Finset.insert_subset (List.mem_toFinset.mpr he_u) hS
      have hcard' : (insert res.1 S).card = S.card + 1 := Finset.card_insert_of_notMem he_notS
      rw [Finset.sum_range_succ', Nat.sub_zero, Nat.add_comm (∑ t ∈ Finset.range r, _)]
      have htail : ∑ t ∈ Finset.range r, (u.length - (insert res.1 S).card - t) =
          ∑ t ∈ Finset.range r, (u.length - S.card - (t + 1)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hcard']
        omega
      by_cases h1 : γ < res.2.1
      · by_cases h2 : bestP < res.2.2 - modularCost w (insert res.1 S)
        · simp only [h1, h2, ↓reduceIte]
          have hih := ih hS' res.2.2 (insert res.1 S) (res.2.2 - modularCost w (insert res.1 S))
          rw [htail] at hih
          have hadd : 1 + (cs.length + (modifiedROILoopQuery w γ u r (insert res.1 S) res.2.2
              (insert res.1 S) (res.2.2 - modularCost w (insert res.1 S))).countQueries oracle) ≤
              (u.length - S.card) + ∑ t ∈ Finset.range r, (u.length - S.card - (t + 1)) := by
            have := Nat.add_le_add_left hih (1 + cs.length)
            omega
          exact hadd
        · simp only [h1, h2, ↓reduceIte]
          have hih := ih hS' res.2.2 bestS bestP
          rw [htail] at hih
          have hadd : 1 + (cs.length + (modifiedROILoopQuery w γ u r (insert res.1 S) res.2.2
              bestS bestP).countQueries oracle) ≤
              (u.length - S.card) + ∑ t ∈ Finset.range r, (u.length - S.card - (t + 1)) := by
            have := Nat.add_le_add_left hih (1 + cs.length)
            omega
          exact hadd
      · simp only [h1, ↓reduceIte, FreeM.countQueries_pure]
        omega

/-- Exact quadratic value-oracle query bound for Modified ROI (`th:modified-roi`,
`main.tex:1198`): against any oracle, `modifiedROIQuery` makes at most
`1 + n * (n + 1) / 2 ≤ n^2 + 1` queries, where `n = xs.toFinset.card`. -/
theorem countQueries_modifiedROIQuery_le {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (w : α → ℝ) (γ : ℝ) (xs : List α) :
    (modifiedROIQuery w γ xs).countQueries oracle ≤
      1 + xs.toFinset.card * (xs.toFinset.card + 1) / 2 := by
  simp only [modifiedROIQuery, FreeM.countQueries_bind, ValueQuery.countQueries_ask,
    ValueQuery.eval_ask]
  have hloop := countQueries_modifiedROILoopQuery_le oracle w γ (List.nodup_eraseDups xs)
    xs.eraseDups.length (Finset.empty_subset xs.eraseDups.toFinset)
    (oracle (.value ∅)) ∅ (oracle (.value ∅))
  rw [Finset.card_empty, Nat.sub_zero] at hloop
  have hsum : ∀ n : ℕ, ∑ t ∈ Finset.range n, (n - t) = n * (n + 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ', Nat.sub_zero]
      have hcongr : ∑ t ∈ Finset.range n, (n + 1 - (t + 1)) = ∑ t ∈ Finset.range n, (n - t) :=
        Finset.sum_congr rfl fun t _ => by omega
      rw [hcongr, ihn]
      have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
      have h2' : 2 * ((n + 1) * (n + 1 + 1) / 2) = (n + 1) * (n + 1 + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1)).two_dvd
      have hmul : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
      omega
  rw [hsum] at hloop
  have hlen : xs.eraseDups.length = xs.toFinset.card := List.length_eraseDups xs
  exact Nat.add_le_add_left (hloop.trans (by rw [hlen])) 1

/-- Coarse `O(n^2)` query-complexity corollary for Modified ROI (`th:modified-roi`,
`main.tex:1198`). -/
theorem countQueries_modifiedROIQuery_le_sq {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (w : α → ℝ) (γ : ℝ) (xs : List α) :
    (modifiedROIQuery w γ xs).countQueries oracle ≤ xs.toFinset.card ^ 2 + 1 := by
  have h := countQueries_modifiedROIQuery_le oracle w γ xs
  have hsq : xs.toFinset.card * (xs.toFinset.card + 1) / 2 ≤ xs.toFinset.card ^ 2 := by
    have : xs.toFinset.card * (xs.toFinset.card + 1) ≤ 2 * xs.toFinset.card ^ 2 := by
      nlinarith
    omega
  omega

/-! ## Step Trace Extraction and Approximation Analysis (`th:modified-roi`) -/

/-- Single deterministic Modified ROI step: returns `some (e, insert e S)` if a remaining element
in `u` achieves density strictly greater than `γ`, else `none`. -/
private noncomputable def modifiedROIStep {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (w : α → ℝ) (γ : ℝ) (u : List α) (S : Finset α) :
    Option (α × Finset α) :=
  match u.filter (· ∉ S) with
  | [] => none
  | c₀ :: cs =>
    let v₀ := f (insert c₀ S)
    let d₀ := (v₀ - f S) / w c₀
    let (e, d, _) := scanBestDensity f w S (f S) c₀ d₀ v₀ cs
    if γ < d then some (e, insert e S) else none

/-- Partial solution reached after `k` steps of Modified ROI starting from `S`. -/
private noncomputable def modifiedROISetFrom {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (w : α → ℝ) (γ : ℝ) (u : List α) (S : Finset α) : ℕ → Finset α
  | 0 => S
  | k + 1 =>
    match modifiedROIStep f w γ u (modifiedROISetFrom f w γ u S k) with
    | none => modifiedROISetFrom f w γ u S k
    | some (_, S') => S'

private theorem modifiedROISetFrom_freeze {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (w : α → ℝ) (γ : ℝ) (u : List α) {S : Finset α}
    (h : modifiedROIStep f w γ u S = none) (k : ℕ) :
    modifiedROISetFrom f w γ u S k = S := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [modifiedROISetFrom, ih, h]

private theorem modifiedROISetFrom_succ_shift {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (w : α → ℝ) (γ : ℝ) (u : List α) {S S' : Finset α} {e : α}
    (h : modifiedROIStep f w γ u S = some (e, S')) (k : ℕ) :
    modifiedROISetFrom f w γ u S (k + 1) = modifiedROISetFrom f w γ u S' k := by
  induction k with
  | zero => simp only [modifiedROISetFrom, h]
  | succ k ih =>
    change (match modifiedROIStep f w γ u (modifiedROISetFrom f w γ u S (k + 1)) with
      | none => modifiedROISetFrom f w γ u S (k + 1)
      | some (_, T) => T) = _
    rw [ih]
    rfl

private theorem modifiedROIStep_some_spec {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {w : α → ℝ} {γ : ℝ} {u : List α} {S : Finset α}
    {e : α} {S' : Finset α} (h : modifiedROIStep f w γ u S = some (e, S')) :
    e ∈ u ∧ e ∉ S ∧ S' = insert e S ∧ γ < density f w S e ∧
      ∀ x ∈ u, x ∉ S → density f w S x ≤ density f w S e := by
  unfold modifiedROIStep at h
  cases hfilt : u.filter (· ∉ S) with
  | nil => rw [hfilt] at h; simp at h
  | cons c₀ cs =>
    rw [hfilt] at h
    dsimp only at h
    set res := scanBestDensity f w S (f S) c₀ ((f (insert c₀ S) - f S) / w c₀) (f (insert c₀ S)) cs
    have hspec := scanBestDensity_spec f w S c₀ ((f (insert c₀ S) - f S) / w c₀) (f (insert c₀ S))
      cs rfl rfl
    change (res.1 = c₀ ∨ res.1 ∈ cs) ∧ res.2.2 = f (insert res.1 S) ∧
      res.2.1 = density f w S res.1 ∧ ((f (insert c₀ S) - f S) / w c₀) ≤ res.2.1 ∧
      ∀ c ∈ cs, density f w S c ≤ res.2.1 at hspec
    by_cases hlt : γ < res.2.1
    · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hmem : res.1 ∈ u.filter (· ∉ S) := by
        rw [hfilt]
        exact List.mem_cons.mpr hspec.1
      refine ⟨(List.mem_filter.mp hmem).1, of_decide_eq_true (List.mem_filter.mp hmem).2, rfl,
        hspec.2.2.1 ▸ hlt, ?_⟩
      intro x hxu hxS
      have hxfilt : x ∈ u.filter (· ∉ S) := List.mem_filter.mpr ⟨hxu, decide_eq_true hxS⟩
      rw [hfilt] at hxfilt
      rcases List.mem_cons.mp hxfilt with rfl | hxcs
      · exact hspec.2.2.1 ▸ hspec.2.2.2.1
      · exact hspec.2.2.1 ▸ hspec.2.2.2.2 x hxcs
    · simp [hlt] at h

private theorem modifiedROIStep_none_spec {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {w : α → ℝ} {γ : ℝ} {u : List α} {S : Finset α}
    (h : modifiedROIStep f w γ u S = none) :
    ∀ x ∈ u, x ∉ S → density f w S x ≤ γ := by
  unfold modifiedROIStep at h
  cases hfilt : u.filter (· ∉ S) with
  | nil =>
    intro x hxu hxS
    have hxfilt : x ∈ u.filter (· ∉ S) := List.mem_filter.mpr ⟨hxu, decide_eq_true hxS⟩
    rw [hfilt] at hxfilt
    exact absurd hxfilt List.not_mem_nil
  | cons c₀ cs =>
    rw [hfilt] at h
    dsimp only at h
    set res := scanBestDensity f w S (f S) c₀ ((f (insert c₀ S) - f S) / w c₀) (f (insert c₀ S)) cs
    have hspec := scanBestDensity_spec f w S c₀ ((f (insert c₀ S) - f S) / w c₀) (f (insert c₀ S))
      cs rfl rfl
    change (res.1 = c₀ ∨ res.1 ∈ cs) ∧ res.2.2 = f (insert res.1 S) ∧
      res.2.1 = density f w S res.1 ∧ ((f (insert c₀ S) - f S) / w c₀) ≤ res.2.1 ∧
      ∀ c ∈ cs, density f w S c ≤ res.2.1 at hspec
    by_cases hlt : γ < res.2.1
    · simp [hlt] at h
    · push Not at hlt
      intro x hxu hxS
      have hxfilt : x ∈ u.filter (· ∉ S) := List.mem_filter.mpr ⟨hxu, decide_eq_true hxS⟩
      rw [hfilt] at hxfilt
      rcases List.mem_cons.mp hxfilt with rfl | hxcs
      · exact hspec.2.2.2.1.trans hlt
      · exact (hspec.2.2.2.2 x hxcs).trans hlt

private theorem modifiedROILoop_profit_ge_best {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (w : α → ℝ) (γ : ℝ) (u : List α) :
    ∀ (m : ℕ) (S bestS : Finset α),
      profit f w bestS ≤
        profit f w (modifiedROILoop f w γ u m S (f S) bestS (profit f w bestS)) := by
  intro m
  induction m with
  | zero => intro _ _; simp [modifiedROILoop]
  | succ m ihm =>
    intro S bestS
    simp only [modifiedROILoop]
    cases hfilt : u.filter (· ∉ S) with
    | nil => exact le_rfl
    | cons c₀ cs =>
      dsimp only
      set res := scanBestDensity f w S (f S) c₀ ((f (insert c₀ S) - f S) / w c₀)
        (f (insert c₀ S)) cs
      have hspec := scanBestDensity_spec f w S c₀ ((f (insert c₀ S) - f S) / w c₀)
        (f (insert c₀ S)) cs rfl rfl
      have hval : res.2.2 = f (insert res.1 S) := hspec.2.1
      by_cases hd : γ < res.2.1
      · by_cases hp : profit f w bestS < res.2.2 - modularCost w (insert res.1 S)
        · simp only [hd, hp, ↓reduceIte]
          have hp' : profit f w bestS < profit f w (insert res.1 S) := by
            simpa only [profit_eq_sub, hval] using hp
          rw [hval]
          exact hp'.le.trans (ihm (insert res.1 S) (insert res.1 S))
        · simp only [hd, hp, ↓reduceIte]
          rw [hval]
          exact ihm (insert res.1 S) bestS
      · simp only [hd, ↓reduceIte]
        exact le_rfl

private theorem modifiedROILoop_profit_ge {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (w : α → ℝ) (γ : ℝ) (u : List α) :
    ∀ (r : ℕ) (S bestS : Finset α),
      profit f w S ≤ profit f w bestS →
      ∀ k ≤ r,
        profit f w (modifiedROISetFrom f w γ u S k) ≤
          profit f w (modifiedROILoop f w γ u r S (f S) bestS (profit f w bestS)) := by
  intro r
  induction r with
  | zero =>
    intro S bestS hbest k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simpa only [modifiedROISetFrom, modifiedROILoop] using hbest
  | succ r ih =>
    intro S bestS hbest k hk
    cases k with
    | zero =>
      exact hbest.trans (modifiedROILoop_profit_ge_best f w γ u (r + 1) S bestS)
    | succ k =>
      simp only [modifiedROILoop]
      cases hfilt : u.filter (· ∉ S) with
      | nil =>
        have hnone : modifiedROIStep f w γ u S = none := by
          unfold modifiedROIStep; rw [hfilt]
        rw [modifiedROISetFrom_freeze f w γ u hnone]
        exact hbest
      | cons c₀ cs =>
        dsimp only
        set res := scanBestDensity f w S (f S) c₀ ((f (insert c₀ S) - f S) / w c₀)
          (f (insert c₀ S)) cs
        have hspec := scanBestDensity_spec f w S c₀ ((f (insert c₀ S) - f S) / w c₀)
          (f (insert c₀ S)) cs rfl rfl
        have hval : res.2.2 = f (insert res.1 S) := hspec.2.1
        have hstep_eq : modifiedROIStep f w γ u S =
            if γ < res.2.1 then some (res.1, insert res.1 S) else none := by
          unfold modifiedROIStep; rw [hfilt]
        by_cases hd : γ < res.2.1
        · by_cases hp : profit f w bestS < res.2.2 - modularCost w (insert res.1 S)
          · simp only [hd, hp, ↓reduceIte]
            have hsome : modifiedROIStep f w γ u S = some (res.1, insert res.1 S) := by
              simp [hstep_eq, hd]
            rw [modifiedROISetFrom_succ_shift f w γ u hsome, hval]
            exact ih (insert res.1 S) (insert res.1 S) le_rfl k (Nat.le_of_succ_le_succ hk)
          · simp only [hd, hp, ↓reduceIte]
            push Not at hp
            have hp' : profit f w (insert res.1 S) ≤ profit f w bestS := by
              simpa only [profit_eq_sub, hval] using hp
            have hsome : modifiedROIStep f w γ u S = some (res.1, insert res.1 S) := by
              simp [hstep_eq, hd]
            rw [modifiedROISetFrom_succ_shift f w γ u hsome, hval]
            exact ih (insert res.1 S) bestS hp' k (Nat.le_of_succ_le_succ hk)
        · simp only [hd, ↓reduceIte]
          have hnone : modifiedROIStep f w γ u S = none := by simp [hstep_eq, hd]
          rw [modifiedROISetFrom_freeze f w γ u hnone]
          exact hbest

private theorem modifiedROISetFrom_profit_le_output {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (w : α → ℝ) (γ : ℝ) (xs : List α)
    (k : ℕ) (hk : k ≤ xs.eraseDups.length) :
    profit f w (modifiedROISetFrom f w γ xs.eraseDups ∅ k) ≤
      profit f w (modifiedROI f w γ xs) := by
  have h0 : profit f w (∅ : Finset α) = f ∅ := by
    rw [profit_eq_sub, modularCost_empty, sub_zero]
  simpa only [modifiedROI, h0] using
    modifiedROILoop_profit_ge f w γ xs.eraseDups xs.eraseDups.length ∅ ∅ le_rfl k hk

/-- Marginal-gain step inequality for Modified ROI (analogous to `lem:marginal-gain`,
unconditionally valid for all monotone `γ`-weakly submodular functions). -/
theorem modifiedROI_marginal_gain {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {w : α → ℝ} {γ : ℝ}
    (hγ0 : 0 < γ) (hmono : Monotone f) (hws : IsWeaklySubmodular f γ)
    (hw : ∀ x, 0 < w x) {S OPT : Finset α} {v : α}
    (hcOpt : 0 < modularCost w OPT)
    (hmax : ∀ x ∈ OPT \ S, density f w S x ≤ density f w S v) :
    γ * (w v / modularCost w OPT) * (f OPT - f S) ≤ marginalGain f S v := by
  have h1 : γ * (f OPT - f S) ≤ ∑ x ∈ OPT \ S, marginalGain f S x :=
    hws.sub_le_sum_marginalGain_of_monotone hγ0.le hmono S OPT
  have h2 : ∑ x ∈ OPT \ S, marginalGain f S x ≤
      ∑ x ∈ OPT \ S, w x * density f w S v := by
    refine Finset.sum_le_sum fun x hx => ?_
    have hdx := hmax x hx
    have hwx := hw x
    have : marginalGain f S x = w x * density f w S x := by
      rw [mul_comm, density_mul_cost f S hwx.ne']
    rw [this]
    exact mul_le_mul_of_nonneg_left hdx hwx.le
  have h3 : ∑ x ∈ OPT \ S, w x * density f w S v ≤ modularCost w OPT * density f w S v := by
    rw [← Finset.sum_mul]
    have hdv_nonneg : 0 ≤ density f w S v :=
      div_nonneg (marginalGain_nonneg_of_monotone hmono S v) (hw v).le
    have hsub : ∑ x ∈ OPT \ S, w x ≤ modularCost w OPT :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x _ _ => (hw x).le
    exact mul_le_mul_of_nonneg_right hsub hdv_nonneg
  have h4 : γ * (f OPT - f S) ≤ modularCost w OPT * (marginalGain f S v / w v) :=
    h1.trans (h2.trans h3)
  have h5 : γ * (f OPT - f S) / modularCost w OPT ≤ marginalGain f S v / w v :=
    (div_le_iff₀ hcOpt).mpr (by linarith)
  have h6 : (γ * (f OPT - f S) / modularCost w OPT) * w v ≤ marginalGain f S v :=
    (le_div_iff₀ (hw v)).mp h5
  calc
    γ * (w v / modularCost w OPT) * (f OPT - f S)
        = (γ * (f OPT - f S) / modularCost w OPT) * w v := by ring
    _ ≤ marginalGain f S v := h6

/-- **Theorem 3 (`th:modified-roi`, `main.tex:1196-1200`)**: For any monotone, normalized,
`γ`-weakly submodular function `f : Finset α → ℝ` (`γ ∈ (0, 1]`), positive modular cost function
`c(S) = ∑ x ∈ S, w x`, and optimal subset `OPT ⊆ xs.toFinset`, the Modified ROI algorithm outputs
`S̃ = modifiedROI f w γ xs` satisfying
`γ * f OPT - c OPT - (c OPT / γ) * log (f OPT / c OPT) ≤ f S̃ - c S̃`. -/
theorem theorem_modified_roi {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {w : α → ℝ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hf0 : f ∅ = 0) (hmono : Monotone f) (hws : IsWeaklySubmodular f γ)
    (hw : ∀ x, 0 < w x) (xs : List α) {OPT : Finset α}
    (hOPT_sub : OPT ⊆ xs.toFinset) (hopt : IsOptimalSet f w OPT) :
    γ * f OPT - modularCost w OPT - (modularCost w OPT / γ) * Real.log (f OPT / modularCost w OPT) ≤
      profit f w (modifiedROI f w γ xs) := by
  let u := xs.eraseDups
  have hu_nodup : u.Nodup := List.nodup_eraseDups xs
  have hu_finset : u.toFinset = xs.toFinset := by
    ext x; simp [u]
  have hOPT_u : OPT ⊆ u.toFinset := hu_finset ▸ hOPT_sub
  by_cases hOPT_empty : OPT = ∅
  · subst hOPT_empty
    have h0 := modifiedROISetFrom_profit_le_output f w γ xs 0 (Nat.zero_le _)
    simpa only [modifiedROISetFrom, hf0, modularCost_empty, mul_zero, zero_div,
      Real.log_zero, sub_self, profit_empty_of_map_empty w hf0] using h0
  have hcOpt : 0 < modularCost w OPT :=
    modularCost_pos_of_nonempty hw (Finset.nonempty_iff_ne_empty.mpr hOPT_empty)
  have hfOpt_ge : modularCost w OPT ≤ f OPT := hopt.cost_le_val hf0
  have hfOpt_pos : 0 < f OPT := lt_of_lt_of_le hcOpt hfOpt_ge
  let Sseq := modifiedROISetFrom f w γ u ∅
  have hex_stop : ∃ k, modifiedROIStep f w γ u (Sseq k) = none := by
    by_contra hno
    push Not at hno
    have hcard : ∀ k, (Sseq k).card = k ∧ Sseq k ⊆ u.toFinset := by
      intro k
      induction k with
      | zero => simp [Sseq, modifiedROISetFrom]
      | succ k ihk =>
        rcases Option.ne_none_iff_exists'.mp (hno k) with ⟨⟨e, S'⟩, hstep⟩
        obtain ⟨heu, heS, rfl, _, _⟩ := modifiedROIStep_some_spec hstep
        have hnext : Sseq (k + 1) = insert e (Sseq k) := by
          simp only [Sseq, modifiedROISetFrom, hstep]
        rw [hnext]
        exact ⟨by rw [Finset.card_insert_of_notMem heS, ihk.1],
          Finset.insert_subset (List.mem_toFinset.mpr heu) ihk.2⟩
    have hlt := Finset.card_le_card (hcard (u.length + 1)).2
    rw [(hcard (u.length + 1)).1, List.toFinset_card_of_nodup hu_nodup] at hlt
    omega
  classical
  let ℓ := Nat.find hex_stop
  have hℓ_none : modifiedROIStep f w γ u (Sseq ℓ) = none := Nat.find_spec hex_stop
  have hℓ_active : ∀ k < ℓ, modifiedROIStep f w γ u (Sseq k) ≠ none :=
    fun k hk => Nat.find_min hex_stop hk
  have hcard_active : ∀ k ≤ ℓ, (Sseq k).card = k ∧ Sseq k ⊆ u.toFinset := by
    intro k hk
    induction k with
    | zero => simp [Sseq, modifiedROISetFrom]
    | succ k ihk =>
      rcases Option.ne_none_iff_exists'.mp (hℓ_active k (by omega)) with ⟨⟨e, S'⟩, hstep⟩
      obtain ⟨heu, heS, rfl, _, _⟩ := modifiedROIStep_some_spec hstep
      have hnext : Sseq (k + 1) = insert e (Sseq k) := by
        simp only [Sseq, modifiedROISetFrom, hstep]
      rw [hnext]
      exact ⟨by rw [Finset.card_insert_of_notMem heS, (ihk (by omega)).1],
        Finset.insert_subset (List.mem_toFinset.mpr heu) (ihk (by omega)).2⟩
  have hℓ_le : ℓ ≤ u.length := by
    have hle := Finset.card_le_card (hcard_active ℓ le_rfl).2
    rwa [(hcard_active ℓ le_rfl).1, List.toFinset_card_of_nodup hu_nodup] at hle
  set A := modularCost w OPT * Real.log (f OPT / modularCost w OPT)
  have hA_eq : (modularCost w OPT / γ) * Real.log (f OPT / modularCost w OPT) = A / γ := by
    simp only [A]; ring
  rw [hA_eq]
  by_cases hcase : modularCost w (Sseq ℓ) < A / γ
  · have hrem : ∀ x ∈ OPT \ Sseq ℓ, density f w (Sseq ℓ) x ≤ γ := fun x hx =>
      modifiedROIStep_none_spec hℓ_none x
        (List.mem_toFinset.mp (hOPT_u (Finset.mem_sdiff.mp hx).1))
        (Finset.mem_sdiff.mp hx).2
    have hws_ℓ : γ * (f OPT - f (Sseq ℓ)) ≤ ∑ x ∈ OPT \ Sseq ℓ, marginalGain f (Sseq ℓ) x :=
      hws.sub_le_sum_marginalGain_of_monotone hγ0.le hmono (Sseq ℓ) OPT
    have hsum_le : ∑ x ∈ OPT \ Sseq ℓ, marginalGain f (Sseq ℓ) x ≤ γ * modularCost w OPT := by
      calc
        ∑ x ∈ OPT \ Sseq ℓ, marginalGain f (Sseq ℓ) x
            ≤ ∑ x ∈ OPT \ Sseq ℓ, γ * w x := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hdx := hrem x hx
              have hwx := hw x
              have := (div_le_iff₀ hwx).mp hdx
              linarith
        _ = γ * ∑ x ∈ OPT \ Sseq ℓ, w x := by rw [← Finset.mul_sum]
        _ ≤ γ * modularCost w OPT :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x _ _ => (hw x).le)
            hγ0.le
    have hdiff_le : f OPT - f (Sseq ℓ) ≤ modularCost w OPT :=
      le_of_mul_le_mul_left (hws_ℓ.trans hsum_le) hγ0
    have hprof_ℓ : profit f w (Sseq ℓ) ≤ profit f w (modifiedROI f w γ xs) :=
      modifiedROISetFrom_profit_le_output f w γ xs ℓ hℓ_le
    have hγf : γ * f OPT ≤ f OPT := mul_le_of_le_one_left hfOpt_pos.le hγ1
    rw [profit_eq_sub, profit_eq_sub] at hprof_ℓ
    rw [profit_eq_sub]
    linarith
  · push Not at hcase
    let val : ℕ → ℝ := fun k => f (Sseq k)
    let cumCost : ℕ → ℝ := fun k => modularCost w (Sseq k)
    let stepCost : ℕ → ℝ := fun k =>
      match modifiedROIStep f w γ u (Sseq k) with
      | none => 0
      | some (e, _) => w e
    have hcum_succ : ∀ s < ℓ, cumCost (s + 1) = cumCost s + stepCost s := by
      intro s hs
      rcases Option.ne_none_iff_exists'.mp (hℓ_active s hs) with ⟨⟨e, S'⟩, hstep⟩
      obtain ⟨_, heS, rfl, _, _⟩ := modifiedROIStep_some_spec hstep
      have hnext : Sseq (s + 1) = insert e (Sseq s) := by
        simp only [Sseq, modifiedROISetFrom, hstep]
      simp only [cumCost, stepCost, hnext, hstep]
      exact modularCost_insert w heS
    have hstep_nonneg : ∀ s < ℓ, 0 ≤ stepCost s := by
      intro s hs
      rcases Option.ne_none_iff_exists'.mp (hℓ_active s hs) with ⟨⟨e, S'⟩, hstep⟩
      simp only [stepCost, hstep]
      exact (hw e).le
    have hmg : ∀ s < ℓ,
        γ * (stepCost s / modularCost w OPT) * (f OPT - val s) ≤ val (s + 1) - val s := by
      intro s hs
      rcases Option.ne_none_iff_exists'.mp (hℓ_active s hs) with ⟨⟨e, S'⟩, hstep⟩
      obtain ⟨_, _, rfl, _, hmax⟩ := modifiedROIStep_some_spec hstep
      have hnext : Sseq (s + 1) = insert e (Sseq s) := by
        simp only [Sseq, modifiedROISetFrom, hstep]
      simp only [val, stepCost, hnext, hstep]
      exact modifiedROI_marginal_gain hγ0 hmono hws hw hcOpt fun x hx =>
        hmax x (List.mem_toFinset.mp (hOPT_u (Finset.mem_sdiff.mp hx).1))
          (Finset.mem_sdiff.mp hx).2
    have hval_ge : ∀ k ≤ ℓ, (0 : ℝ) ≤ val k := fun k _ =>
      nonneg_of_empty_nonneg_of_monotone (by rw [hf0]) hmono _
    obtain ⟨j, hj, hbound⟩ := case2_approx_bound hγ0 hγ1 hcOpt hfOpt_ge hfOpt_pos.le le_rfl
      hval_ge (by simp [cumCost, Sseq, modifiedROISetFrom]) hcum_succ hstep_nonneg
      hmg hcase
    have hprof_j : profit f w (Sseq j) ≤ profit f w (modifiedROI f w γ xs) :=
      modifiedROISetFrom_profit_le_output f w γ xs j (hj.trans hℓ_le)
    have hsimp : γ * (1 - modularCost w OPT / f OPT) * f OPT =
        γ * f OPT - γ * modularCost w OPT := by
      field_simp [hfOpt_pos.ne']
    have hγc : γ * modularCost w OPT ≤ modularCost w OPT :=
      mul_le_of_le_one_left hcOpt.le hγ1
    simp only [val, cumCost] at hbound
    rw [hsimp, add_zero] at hbound
    rw [profit_eq_sub, profit_eq_sub] at hprof_j
    rw [profit_eq_sub]
    linarith

/-- End-to-end Theorem 3 (`th:modified-roi`, `main.tex:1196-1200`) stated directly on the
value-oracle query program `modifiedROIQuery`: combines the `O(n^2)` query bound and the
approximation guarantee. -/
theorem theorem_modified_roi_query {α : Type} [DecidableEq α]
    {f : Finset α → ℝ} {w : α → ℝ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hf0 : f ∅ = 0) (hmono : Monotone f) (hws : IsWeaklySubmodular f γ)
    (hw : ∀ x, 0 < w x) (xs : List α) {OPT : Finset α}
    (hOPT_sub : OPT ⊆ xs.toFinset) (hopt : IsOptimalSet f w OPT) :
    (modifiedROIQuery w γ xs).countQueries (ValueQuery.oracleOf f) ≤
        xs.toFinset.card ^ 2 + 1 ∧
      γ * f OPT - modularCost w OPT -
          (modularCost w OPT / γ) * Real.log (f OPT / modularCost w OPT) ≤
        profit f w ((modifiedROIQuery w γ xs).eval (ValueQuery.oracleOf f)) := by
  refine ⟨countQueries_modifiedROIQuery_le_sq (ValueQuery.oracleOf f) w γ xs, ?_⟩
  rw [eval_modifiedROIQuery_oracleOf]
  exact theorem_modified_roi hγ0 hγ1 hf0 hmono hws hw xs hOPT_sub hopt

/-! ## Non-Degenerate Strictly Weakly Submodular Witness -/

/-- Non-degenerate joint-hypothesis witness for `theorem_modified_roi`: a strictly weakly
submodular (non-submodular, `γ = 1/2`) normalized monotone function on `Fin 2` with positive
modular costs and optimal set `OPT = Finset.univ` (`profit > 0`). -/
theorem theorem_modified_roi_witness :
    ∃ (f : Finset (Fin 2) → ℝ) (w : Fin 2 → ℝ) (OPT : Finset (Fin 2)),
      ¬ IsSubmodular f ∧
      f ∅ = 0 ∧ Monotone f ∧ IsWeaklySubmodular f (1 / 2) ∧
      (∀ x, 0 < w x) ∧ IsOptimalSet f w OPT ∧ 0 < profit f w OPT := by
  let f : Finset (Fin 2) → ℝ := fun S =>
    if S.card = 0 then 0 else if S.card = 1 then 2 else 8
  let w : Fin 2 → ℝ := fun _ => 1
  refine ⟨f, w, Finset.univ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hsub
    have h := hsub {0} {1}
    have hU : ({0} ∪ {1} : Finset (Fin 2)).card = 2 := by decide
    have hI : ({0} ∩ {1} : Finset (Fin 2)).card = 0 := by decide
    simp only [f, hU, hI, Finset.card_singleton] at h
    norm_num at h
  · simp [f]
  · intro S T hST
    have hcard : S.card ≤ T.card := Finset.card_le_card hST
    have hTle : T.card ≤ 2 := by simpa using Finset.card_le_univ T
    simp only [f]
    split_ifs <;> first | omega | norm_num
  · rw [isWeaklySubmodular_iff]
    intro S T hST
    have hS : S.card ≤ 2 := by simpa using Finset.card_le_univ S
    have hT : T.card ≤ 2 := by simpa using Finset.card_le_univ T
    have hSTc : S.card ≤ T.card := Finset.card_le_card hST
    have hsdiff : (T \ S).card = T.card - S.card := Finset.card_sdiff_of_subset hST
    by_cases hS0 : S.card = 0
    · have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
      subst hSe
      have hsum : ∑ u ∈ T \ ∅, marginalGain f ∅ u = (T.card : ℝ) * 2 := by
        rw [Finset.sdiff_empty]
        have hconst : ∀ u ∈ T, marginalGain f ∅ u = 2 := fun u _ => by
          rw [marginalGain_eq_sub]; simp [f]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
      simp only [f, Finset.card_empty, ↓reduceIte, sub_zero]
      split_ifs with hT0 hT1
      · simp [hT0]
      · simp [hT1]
      · have hT2 : T.card = 2 := by omega
        simp [hT2]; norm_num
    · by_cases hS1 : S.card = 1
      · by_cases hT1 : T.card = 1
        · have heq : S = T := Finset.eq_of_subset_of_card_le hST (by omega)
          subst heq
          simp
        · have hT2 : T.card = 2 := by omega
          have hcard1 : (T \ S).card = 1 := by omega
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard1
          have huS : u ∉ S := (Finset.mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)).2
          have hcard_ins : (insert u S).card = 2 := by
            rw [Finset.card_insert_of_notMem huS, hS1]
          rw [hu, Finset.sum_singleton, marginalGain_eq_sub]
          simp only [f, hS1, hcard_ins, hT2, ↓reduceIte]
          norm_num
      · have hS2 : S.card = 2 := by omega
        have hT2 : T.card = 2 := by omega
        have heq : S = T := Finset.eq_of_subset_of_card_le hST (by omega)
        subst heq
        simp
  · intro _; norm_num [w]
  · rw [isOptimalSet_iff]
    intro S
    have hS : S.card ≤ 2 := by simpa using Finset.card_le_univ S
    have hcost : modularCost w S = (S.card : ℝ) := by
      rw [modularCost_eq_sum]; simp [w]
    have huniv : modularCost w (Finset.univ : Finset (Fin 2)) = 2 := by
      rw [modularCost_eq_sum]; simp [w]
    have hfuniv : f (Finset.univ : Finset (Fin 2)) = 8 := by
      dsimp only [f]
      have hcard2 : (Finset.univ : Finset (Fin 2)).card = 2 := by decide
      rw [hcard2]
      norm_num
    rw [profit_eq_sub, profit_eq_sub, hcost, huniv, hfuniv]
    dsimp only [f]
    by_cases h0 : S.card = 0
    · rw [h0]; norm_num
    · by_cases h1 : S.card = 1
      · rw [h1]; norm_num
      · have h2 : S.card = 2 := by omega
        rw [h2]; norm_num
  · rw [profit_eq_sub, modularCost_eq_sum]
    simp only [w, f, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    norm_num

end Papers.arxiv_2408_04620
