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
public import Papers.arxiv_2408_04620.AlgorithmUP
import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Executable Algorithm 1 (`upAlg`), Value-Oracle Program (`upQuery`), and Lemma 9 (`lem:time`)

This module provides the deterministic executable implementation `upAlg` and the
`FreeM (ValueQuery α ℝ)` value-oracle query program `upQuery` for Algorithm 1
(`alg:up`, `main.tex:769-795`) of Yanhui Zhu, Samik Basu, and A. Pavan,
*Regularized Unconstrained Weakly Submodular Maximization* (`arXiv:2408.04620`).

## Main definitions

* `Papers.arxiv_2408_04620.upAlg`: deterministic executable Algorithm 1 on ground list `xs`.
* `Papers.arxiv_2408_04620.upQuery`: `FreeM (ValueQuery α ℝ)` value-oracle program implementing
  Algorithm 1 using `Cslib.Query.ValueQuery`.

## Main results

* `eval_upQuery_oracleOf`: `upQuery` evaluates to `upAlg` against `ValueQuery.oracleOf g`.
* `countQueries_upQuery_le`: exact non-asymptotic query bound
  `≤ 1 + n * (⌊log (n / (γ * ε)) / ε⌋₊ + 2)`.
* `lemma_time`: Lemma 9 (`lem:time`, `main.tex:1158-1163`), establishing the
  `O((n / ε) * log (n / (γ * ε)))` value-oracle complexity bound.
* `upAlg_isUPExecution`: `upAlg` always produces a valid `IsUPExecution`.
-/

public section

namespace Papers.arxiv_2408_04620

open Cslib
open Cslib.Algorithms.Lean.Submodular
open Cslib.Query

/-! ## Priority-Queue Maximum Extraction and Pure/Oracle Loops -/

/-- Extract the first entry `(v, τ)` achieving the maximum key `.2` from a nonempty list `pq`,
returning `((v, τ), rest)`. -/
@[expose] noncomputable def extractMaxPQ {α : Type*} :
    List (α × ℝ) → Option ((α × ℝ) × List (α × ℝ))
  | [] => none
  | p :: ps =>
    match extractMaxPQ ps with
    | none => some (p, [])
    | some (q, rest) =>
      if q.2 ≤ p.2 then some (p, ps) else some (q, p :: rest)

private theorem extractMaxPQ_eq_none_iff {α : Type*} (pq : List (α × ℝ)) :
    extractMaxPQ pq = none ↔ pq = [] := by
  cases pq with
  | nil => simp [extractMaxPQ]
  | cons p ps =>
    simp only [extractMaxPQ, reduceCtorEq, iff_false]
    cases h : extractMaxPQ ps with
    | none => simp
    | some qr =>
      rcases qr with ⟨q, rest⟩
      dsimp only
      split_ifs <;> simp

private theorem extractMaxPQ_some_spec {α : Type*} {pq rest : List (α × ℝ)} {top : α × ℝ}
    (h : extractMaxPQ pq = some (top, rest)) :
    top ∈ pq ∧ (∀ p ∈ pq, p.2 ≤ top.2) ∧
    (∀ p, p ∈ pq ↔ p = top ∨ p ∈ rest) ∧
    rest.length + 1 = pq.length ∧
    ((pq.map Prod.fst).Nodup → (rest.map Prod.fst).Nodup ∧ top.1 ∉ rest.map Prod.fst) := by
  induction pq generalizing rest top with
  | nil => simp [extractMaxPQ] at h
  | cons p ps ih =>
    simp only [extractMaxPQ] at h
    cases hps : extractMaxPQ ps with
    | none =>
      rw [hps] at h
      have hps_nil : ps = [] := (extractMaxPQ_eq_none_iff ps).mp hps
      subst hps_nil
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨List.mem_cons_self, fun x hx => ?_, fun x => ?_, rfl, fun _ => by simp⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact absurd hx List.not_mem_nil
      · simp
    | some qr =>
      rcases qr with ⟨q, r⟩
      rw [hps] at h
      obtain ⟨hq_mem, hq_max, hq_iff, hq_len, hq_nodup⟩ := ih hps
      by_cases hcmp : q.2 ≤ p.2
      · simp only [hcmp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨List.mem_cons_self, fun x hx => ?_, fun x => List.mem_cons, rfl, fun hnd => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact le_rfl
          · exact (hq_max x hx).trans hcmp
        · rw [List.map_cons, List.nodup_cons] at hnd
          exact ⟨hnd.2, hnd.1⟩
      · simp only [hcmp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        push Not at hcmp
        rcases h with ⟨rfl, rfl⟩
        refine ⟨List.mem_cons_of_mem p hq_mem, fun x hx => ?_, fun x => ?_, ?_, fun hnd => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hcmp.le
          · exact hq_max x hx
        · simp only [List.mem_cons, hq_iff]
          tauto
        · simp only [List.length_cons]; omega
        · rw [List.map_cons, List.nodup_cons] at hnd
          obtain ⟨hr_nd, hq_not_r⟩ := hq_nodup hnd.2
          have hp_not_r : p.1 ∉ r.map Prod.fst := by
            intro hp_r
            obtain ⟨z, hz_r, hzp⟩ := List.mem_map.mp hp_r
            have hz_ps : z ∈ ps := (hq_iff z).mpr (Or.inr hz_r)
            exact hnd.1 (List.mem_map.mpr ⟨z, hz_ps, hzp⟩)
          have hqp : q.1 ≠ p.1 := by
            intro heq
            exact hnd.1 (heq ▸ List.mem_map_of_mem hq_mem)
          exact ⟨List.nodup_cons.mpr ⟨hp_not_r, hr_nd⟩, by simp [hqp, hq_not_r]⟩

/-- Initialize the priority queue in `FreeM (ValueQuery α ℝ)` (line 5, `main.tex:777`), making
exactly `u.length` oracle calls. -/
@[expose] noncomputable def upInitPQQuery {α : Type} [DecidableEq α] (w : α → ℝ) :
    List α → FreeM (ValueQuery α ℝ) (List (α × ℝ))
  | [] => pure []
  | e :: es => do
    let fe ← ValueQuery.ask {e}
    let rest ← upInitPQQuery w es
    pure ((e, fe / w e) :: rest)

/-- Pure priority-queue initialization corresponding to `upInitPQQuery`. -/
@[expose] noncomputable def upInitPQ {α : Type*} [DecidableEq α]
    (g : Finset α → ℝ) (w : α → ℝ) : List α → List (α × ℝ)
  | [] => []
  | e :: es => (e, g {e} / w e) :: upInitPQ g w es

/-- Pure fuel-bounded `while True` loop of Algorithm 1 (`main.tex:778-793`). -/
@[expose] noncomputable def upLoop {α : Type*} [DecidableEq α]
    (g : Finset α → ℝ) (w : α → ℝ) (n : ℕ) (γ ε : ℝ) :
    ℕ → List (α × ℝ) → (α → ℕ) → Finset α → ℝ → Finset α → ℝ → Finset α
  | 0, _, _, _, _, bestS, _ => bestS
  | fuel + 1, pq, uCount, S, fS, bestS, bestP =>
    let pq' := pq.filter fun p => decide (γ < p.2)
    match extractMaxPQ pq' with
    | none => bestS
    | some ((v, τ), rest) =>
      let c' := uCount v + 1
      let uCount' := Function.update uCount v c'
      let fIns := g (insert v S)
      let d := (fIns - fS) / w v
      if max γ ((1 - ε) * τ) ≤ d then
        let S' := insert v S
        let p' := fIns - modularCost w S'
        if bestP < p' then
          upLoop g w n γ ε fuel rest uCount' S' fIns S' p'
        else
          upLoop g w n γ ε fuel rest uCount' S' fIns bestS bestP
      else
        if (c' : ℝ) ≤ upEvalLimit n γ ε then
          upLoop g w n γ ε fuel ((v, d) :: rest) uCount' S fS bestS bestP
        else
          upLoop g w n γ ε fuel rest uCount' S fS bestS bestP

/-- Value-oracle fuel-bounded `while True` loop of Algorithm 1 in `FreeM (ValueQuery α ℝ)`. -/
@[expose] noncomputable def upLoopQuery {α : Type} [DecidableEq α]
    (w : α → ℝ) (n : ℕ) (γ ε : ℝ) :
    ℕ → List (α × ℝ) → (α → ℕ) → Finset α → ℝ → Finset α → ℝ →
      FreeM (ValueQuery α ℝ) (Finset α)
  | 0, _, _, _, _, bestS, _ => pure bestS
  | fuel + 1, pq, uCount, S, fS, bestS, bestP =>
    let pq' := pq.filter fun p => decide (γ < p.2)
    match extractMaxPQ pq' with
    | none => pure bestS
    | some ((v, τ), rest) => do
      let c' := uCount v + 1
      let uCount' := Function.update uCount v c'
      let fIns ← ValueQuery.ask (insert v S)
      let d := (fIns - fS) / w v
      if max γ ((1 - ε) * τ) ≤ d then
        let S' := insert v S
        let p' := fIns - modularCost w S'
        if bestP < p' then
          upLoopQuery w n γ ε fuel rest uCount' S' fIns S' p'
        else
          upLoopQuery w n γ ε fuel rest uCount' S' fIns bestS bestP
      else
        if (c' : ℝ) ≤ upEvalLimit n γ ε then
          upLoopQuery w n γ ε fuel ((v, d) :: rest) uCount' S fS bestS bestP
        else
          upLoopQuery w n γ ε fuel rest uCount' S fS bestS bestP

/-- Deterministic executable Algorithm 1 (`alg:up`, `main.tex:769-795`) on ground list `xs`. -/
@[expose] noncomputable def upAlg {α : Type*} [DecidableEq α]
    (g : Finset α → ℝ) (w : α → ℝ) (γ ε : ℝ) (xs : List α) : Finset α :=
  let u := xs.eraseDups
  let n := u.length
  let fuel := n * (upEvalLimitNat n γ ε + 1) + 1
  let f0 := g ∅
  let pq0 := upInitPQ g w u
  upLoop g w n γ ε fuel pq0 (fun _ => 0) ∅ f0 ∅ f0

/-- Value-oracle query program for Algorithm 1 (`alg:up`, `main.tex:769-795`) in
`FreeM (ValueQuery α ℝ)`. -/
@[expose] noncomputable def upQuery {α : Type} [DecidableEq α]
    (w : α → ℝ) (γ ε : ℝ) (xs : List α) : FreeM (ValueQuery α ℝ) (Finset α) := do
  let u := xs.eraseDups
  let n := u.length
  let fuel := n * (upEvalLimitNat n γ ε + 1) + 1
  let f0 ← ValueQuery.ask ∅
  let pq0 ← upInitPQQuery w u
  upLoopQuery w n γ ε fuel pq0 (fun _ => 0) ∅ f0 ∅ f0

/-! ## Oracle Equivalence and Lemma 9 (`lem:time`) -/

private theorem eval_upInitPQQuery {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (w : α → ℝ) (u : List α) :
    (upInitPQQuery w u).eval oracle = upInitPQ (fun T => oracle (.value T)) w u := by
  induction u with
  | nil => rfl
  | cons e es ih =>
    simp only [upInitPQQuery, upInitPQ, FreeM.eval_bind, ValueQuery.eval_ask, FreeM.eval_pure, ih]

private theorem countQueries_upInitPQQuery {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (w : α → ℝ) (u : List α) :
    (upInitPQQuery w u).countQueries oracle = u.length := by
  induction u with
  | nil => simp [upInitPQQuery]
  | cons e es ih =>
    simp only [upInitPQQuery, FreeM.countQueries_bind, ValueQuery.countQueries_ask,
      ValueQuery.eval_ask, FreeM.countQueries_pure, ih, List.length_cons]
    omega

private theorem eval_upLoopQuery {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (w : α → ℝ) (n : ℕ) (γ ε : ℝ)
    (fuel : ℕ) (pq : List (α × ℝ)) (uCount : α → ℕ) (S : Finset α) (fS : ℝ)
    (bestS : Finset α) (bestP : ℝ) :
    (upLoopQuery w n γ ε fuel pq uCount S fS bestS bestP).eval oracle =
      upLoop (fun T => oracle (.value T)) w n γ ε fuel pq uCount S fS bestS bestP := by
  induction fuel generalizing pq uCount S fS bestS bestP with
  | zero => rfl
  | succ fuel ih =>
    simp only [upLoopQuery, upLoop]
    cases extractMaxPQ (pq.filter fun p => decide (γ < p.2)) with
    | none => rfl
    | some topRest =>
      rcases topRest with ⟨⟨v, τ⟩, rest⟩
      simp only [FreeM.eval_bind, ValueQuery.eval_ask]
      by_cases h1 : max γ ((1 - ε) * τ) ≤ (oracle (.value (insert v S)) - fS) / w v
      · by_cases h2 : bestP < oracle (.value (insert v S)) - modularCost w (insert v S)
        · simp only [h1, h2, ↓reduceIte, ih]
        · simp only [h1, h2, ↓reduceIte, ih]
      · by_cases h3 : ((uCount v + 1 : ℕ) : ℝ) ≤ upEvalLimit n γ ε
        · simp only [h1, h3, ↓reduceIte, ih]
        · simp only [h1, h3, ↓reduceIte, ih]

/-- Evaluating `upQuery` against `ValueQuery.oracleOf g` recovers `upAlg`. -/
theorem eval_upQuery_oracleOf {α : Type} [DecidableEq α]
    (g : Finset α → ℝ) (w : α → ℝ) (γ ε : ℝ) (xs : List α) :
    (upQuery w γ ε xs).eval (ValueQuery.oracleOf g) = upAlg g w γ ε xs := by
  simp only [upQuery, upAlg, FreeM.eval_bind, ValueQuery.eval_ask, ValueQuery.oracleOf_value,
    eval_upInitPQQuery, eval_upLoopQuery]

/-- Remaining evaluation budget across all entries in `pq`. -/
private def upBudget {α : Type*} (K : ℕ) (uCount : α → ℕ) (pq : List (α × ℝ)) : ℕ :=
  (pq.map fun p => K + 1 - uCount p.1).sum

private theorem upBudget_filter_le {α : Type*} (K : ℕ) (uCount : α → ℕ)
    (pq : List (α × ℝ)) (pred : α × ℝ → Bool) :
    upBudget K uCount (pq.filter pred) ≤ upBudget K uCount pq := by
  induction pq with
  | nil => simp [upBudget]
  | cons p ps ih =>
    simp only [List.filter_cons]
    cases pred p
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [upBudget, List.map_cons, List.sum_cons] at ih ⊢
      omega
    · simp only [↓reduceIte, upBudget, List.map_cons, List.sum_cons] at ih ⊢
      omega

private theorem upBudget_extract_eq {α : Type*} {K : ℕ} {uCount : α → ℕ}
    {pq rest : List (α × ℝ)} {top : α × ℝ} (h : extractMaxPQ pq = some (top, rest)) :
    upBudget K uCount pq = (K + 1 - uCount top.1) + upBudget K uCount rest := by
  induction pq generalizing rest top with
  | nil => simp [extractMaxPQ] at h
  | cons p ps ih =>
    simp only [extractMaxPQ] at h
    cases hps : extractMaxPQ ps with
    | none =>
      rw [hps] at h
      have hnil := (extractMaxPQ_eq_none_iff ps).mp hps
      subst hnil
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [upBudget]
    | some qr =>
      rcases qr with ⟨q, r⟩
      rw [hps] at h
      have hrec := ih hps
      by_cases hcmp : q.2 ≤ p.2
      · simp only [hcmp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp [upBudget]
      · simp only [hcmp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [upBudget, List.map_cons, List.sum_cons] at hrec ⊢
        omega

private theorem upBudget_update_of_notMem {α : Type*} [DecidableEq α]
    (K : ℕ) (uCount : α → ℕ) (v : α) (c : ℕ) {rest : List (α × ℝ)}
    (hnot : v ∉ rest.map Prod.fst) :
    upBudget K (Function.update uCount v c) rest = upBudget K uCount rest := by
  unfold upBudget
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have hne : p.1 ≠ v := fun h => hnot (List.mem_map.mpr ⟨p, hp, h⟩)
  rw [Function.update_of_ne hne]

private theorem countQueries_upLoopQuery_le {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (w : α → ℝ) (n : ℕ) (γ ε : ℝ) :
    ∀ (fuel : ℕ) (pq : List (α × ℝ)) (uCount : α → ℕ) (S : Finset α) (fS : ℝ)
      (bestS : Finset α) (bestP : ℝ),
      (pq.map Prod.fst).Nodup →
      (∀ p ∈ pq, uCount p.1 ≤ upEvalLimitNat n γ ε) →
      (upLoopQuery w n γ ε fuel pq uCount S fS bestS bestP).countQueries oracle ≤
        upBudget (upEvalLimitNat n γ ε) uCount pq := by
  set K := upEvalLimitNat n γ ε
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _; simp [upLoopQuery]
  | succ fuel ih =>
    intro pq uCount S fS bestS bestP hnd hcnt
    simp only [upLoopQuery]
    set pq' := pq.filter fun p => decide (γ < p.2)
    have hnd' : (pq'.map Prod.fst).Nodup := hnd.sublist (List.filter_sublist.map Prod.fst)
    have hcnt' : ∀ p ∈ pq', uCount p.1 ≤ K := fun p hp => hcnt p (List.mem_filter.mp hp).1
    have hbud_filt : upBudget K uCount pq' ≤ upBudget K uCount pq :=
      upBudget_filter_le K uCount pq _
    cases hex : extractMaxPQ pq' with
    | none => simp
    | some topRest =>
      rcases topRest with ⟨⟨v, τ⟩, rest⟩
      simp only [FreeM.countQueries_bind, ValueQuery.countQueries_ask, ValueQuery.eval_ask]
      obtain ⟨hv_mem, _, hiff, _, hnd_fn⟩ := extractMaxPQ_some_spec hex
      obtain ⟨hrest_nd, hv_not_rest⟩ := hnd_fn hnd'
      have hv_le : uCount v ≤ K := hcnt' (v, τ) hv_mem
      have hbud_eq := upBudget_extract_eq (K := K) (uCount := uCount) hex
      dsimp only at hbud_eq
      have hbud_upd := upBudget_update_of_notMem K uCount v (uCount v + 1) hv_not_rest
      have hrest_cnt : ∀ p ∈ rest, Function.update uCount v (uCount v + 1) p.1 ≤ K := by
        intro p hp
        have hne : p.1 ≠ v := fun h => hv_not_rest (List.mem_map.mpr ⟨p, hp, h⟩)
        rw [Function.update_of_ne hne]
        exact hcnt' p ((hiff p).mpr (Or.inr hp))
      by_cases h1 : max γ ((1 - ε) * τ) ≤ (oracle (.value (insert v S)) - fS) / w v
      · by_cases h2 : bestP < oracle (.value (insert v S)) - modularCost w (insert v S)
        · simp only [h1, h2, ↓reduceIte]
          have hih := ih rest (Function.update uCount v (uCount v + 1)) (insert v S)
            (oracle (.value (insert v S))) (insert v S)
            (oracle (.value (insert v S)) - modularCost w (insert v S)) hrest_nd hrest_cnt
          rw [hbud_upd] at hih
          omega
        · simp only [h1, h2, ↓reduceIte]
          have hih := ih rest (Function.update uCount v (uCount v + 1)) (insert v S)
            (oracle (.value (insert v S))) bestS bestP hrest_nd hrest_cnt
          rw [hbud_upd] at hih
          omega
      · by_cases h3 : ((uCount v + 1 : ℕ) : ℝ) ≤ upEvalLimit n γ ε
        · simp only [h1, h3, ↓reduceIte]
          have hv_succ_le : uCount v + 1 ≤ K :=
            (nat_le_upEvalLimit_iff (Nat.succ_pos _)).mp h3
          have hpush_nd : (((v, (oracle (.value (insert v S)) - fS) / w v) :: rest).map
              Prod.fst).Nodup := List.nodup_cons.mpr ⟨hv_not_rest, hrest_nd⟩
          have hpush_cnt : ∀ p ∈ ((v, (oracle (.value (insert v S)) - fS) / w v) :: rest),
              Function.update uCount v (uCount v + 1) p.1 ≤ K := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · rw [Function.update_self]; exact hv_succ_le
            · exact hrest_cnt p hp'
          have hih := ih ((v, (oracle (.value (insert v S)) - fS) / w v) :: rest)
            (Function.update uCount v (uCount v + 1)) S fS bestS bestP hpush_nd hpush_cnt
          have hbud_push : upBudget K (Function.update uCount v (uCount v + 1))
              ((v, (oracle (.value (insert v S)) - fS) / w v) :: rest) =
              (K + 1 - (uCount v + 1)) + upBudget K uCount rest := by
            simp only [upBudget, List.map_cons, List.sum_cons, Function.update_self]
            exact congrArg _ hbud_upd
          rw [hbud_push] at hih
          omega
        · simp only [h1, h3, ↓reduceIte]
          have hih := ih rest (Function.update uCount v (uCount v + 1)) S fS bestS bestP
            hrest_nd hrest_cnt
          rw [hbud_upd] at hih
          omega

private theorem upInitPQ_map_fst {α : Type*} [DecidableEq α]
    (g : Finset α → ℝ) (w : α → ℝ) (u : List α) :
    (upInitPQ g w u).map Prod.fst = u := by
  induction u with
  | nil => rfl
  | cons e es ih => simp [upInitPQ, ih]

/-- Exact non-asymptotic value-oracle query bound for Algorithm 1 (`lem:time`,
`main.tex:1158-1166`): against any oracle, `upQuery w γ ε xs` makes at most
`1 + n * (⌊log (n / (γ * ε)) / ε⌋₊ + 2)` value queries, where `n = xs.toFinset.card`. -/
theorem countQueries_upQuery_le {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (w : α → ℝ) (γ ε : ℝ) (xs : List α) :
    (upQuery w γ ε xs).countQueries oracle ≤
      1 + xs.toFinset.card * (upEvalLimitNat xs.toFinset.card γ ε + 2) := by
  simp only [upQuery, FreeM.countQueries_bind, ValueQuery.countQueries_ask,
    ValueQuery.eval_ask, countQueries_upInitPQQuery, eval_upInitPQQuery]
  set u := xs.eraseDups
  have hnd : (upInitPQ (fun T => oracle (.value T)) w u |>.map Prod.fst).Nodup := by
    rw [upInitPQ_map_fst]
    exact List.nodup_eraseDups xs
  have hloop := countQueries_upLoopQuery_le oracle w u.length γ ε
    (u.length * (upEvalLimitNat u.length γ ε + 1) + 1)
    (upInitPQ (fun T => oracle (.value T)) w u) (fun _ => 0) ∅ (oracle (.value ∅))
    ∅ (oracle (.value ∅)) hnd (fun _ _ => Nat.zero_le _)
  have hbud : upBudget (upEvalLimitNat u.length γ ε) (fun _ => 0)
      (upInitPQ (fun T => oracle (.value T)) w u) =
      u.length * (upEvalLimitNat u.length γ ε + 1) := by
    unfold upBudget
    have hmap : ∀ l : List α,
        ((upInitPQ (fun T => oracle (.value T)) w l).map fun _ =>
          upEvalLimitNat u.length γ ε + 1 - 0).sum =
        l.length * (upEvalLimitNat u.length γ ε + 1) := by
      intro l
      induction l with
      | nil => simp [upInitPQ]
      | cons e es ih =>
        simp only [upInitPQ, List.map_cons, List.sum_cons, List.length_cons, ih]
        have hmul : (es.length + 1) * (upEvalLimitNat u.length γ ε + 1) =
            es.length * (upEvalLimitNat u.length γ ε + 1) + (upEvalLimitNat u.length γ ε + 1) := by
          ring
        omega
    exact hmap u
  rw [hbud] at hloop
  have hlen : u.length = xs.toFinset.card := List.length_eraseDups xs
  rw [hlen] at hloop ⊢
  have hmul : xs.toFinset.card + xs.toFinset.card * (upEvalLimitNat xs.toFinset.card γ ε + 1) =
      xs.toFinset.card * (upEvalLimitNat xs.toFinset.card γ ε + 2) := by ring
  omega

/-- **Lemma 9 (`lem:time`, `main.tex:1158-1163`)**: For any ground set of size
`n = xs.toFinset.card ≥ 2`, `γ ∈ (0, 1]`, and `ε ∈ (0, 1)`, Algorithm 1 (`upQuery`) makes at most
`7 * ((n / ε) * log (n / (γ * ε)))` value-oracle calls, establishing the
`O((n / ε) * log (n / (γ * ε)))` oracle complexity bound. -/
theorem lemma_time {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (w : α → ℝ) {γ ε : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (xs : List α) (hn : 2 ≤ xs.toFinset.card) :
    ((upQuery w γ ε xs).countQueries oracle : ℝ) ≤
      7 * (((xs.toFinset.card : ℝ) / ε) * Real.log ((xs.toFinset.card : ℝ) / (γ * ε))) := by
  set n := xs.toFinset.card
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hγε_pos : 0 < γ * ε := mul_pos hγ0 hε0
  have hγε_le1 : γ * ε ≤ 1 := by nlinarith
  have hratio : (2 : ℝ) ≤ (n : ℝ) / (γ * ε) := by
    rw [le_div_iff₀ hγε_pos]
    nlinarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log ((n : ℝ) / (γ * ε)) :=
    hlog2.trans (Real.log_le_log (by norm_num) hratio)
  have hlim_ge : (1 / 2 : ℝ) ≤ upEvalLimit n γ ε := by
    rw [le_upEvalLimit_iff hε0]
    nlinarith
  have hfl_le : (upEvalLimitNat n γ ε : ℝ) ≤ upEvalLimit n γ ε :=
    Nat.floor_le (by linarith)
  have hcnt : ((upQuery w γ ε xs).countQueries oracle : ℝ) ≤
      1 + (n : ℝ) * ((upEvalLimitNat n γ ε : ℝ) + 2) := by
    exact_mod_cast countQueries_upQuery_le oracle w γ ε xs
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by linarith
  calc
    ((upQuery w γ ε xs).countQueries oracle : ℝ)
        ≤ 1 + (n : ℝ) * ((upEvalLimitNat n γ ε : ℝ) + 2) := hcnt
    _ ≤ (n : ℝ) + (n : ℝ) * (upEvalLimit n γ ε + 2) := by nlinarith
    _ = (n : ℝ) * (upEvalLimit n γ ε + 3) := by ring
    _ ≤ (n : ℝ) * (upEvalLimit n γ ε + 6 * upEvalLimit n γ ε) := by nlinarith
    _ = 7 * (((n : ℝ) / ε) * Real.log ((n : ℝ) / (γ * ε))) := by
      rw [upEvalLimit_eq_log_div]; ring

/-! ## Soundness Bridge: `upAlg` Realizes a Valid `IsUPExecution` -/

/-- Linking invariant between a concrete `upLoop` state and an abstract `UPState`. -/
private structure UPLink {α : Type*} [DecidableEq α]
    (g : Finset α → ℝ) (w : α → ℝ) (V : Finset α) (γ ε : ℝ)
    (pq : List (α × ℝ)) (uCount : α → ℕ) (S : Finset α) (fS : ℝ)
    (bestS : Finset α) (bestP : ℝ) (st : UPState α) : Prop where
  reach : UPReachable g w V γ ε st
  cur_eq : S = st.curSet
  fS_eq : fS = g S
  best_mem : ∃ k ≤ st.accepted.length, bestS = upPrefixSet st.accepted k
  best_max : ∀ k ≤ st.accepted.length, profit g w (upPrefixSet st.accepted k) ≤ profit g w bestS
  bestP_eq : bestP = profit g w bestS
  pq_nodup : (pq.map Prod.fst).Nodup
  pq_elems : (pq.map Prod.fst).toFinset = st.active
  pq_keys : ∀ p ∈ pq, p.2 = st.key p.1
  cnt_eq : ∀ e ∈ st.active, uCount e = st.evalCount e
  cnt_le : ∀ p ∈ pq, uCount p.1 ≤ upEvalLimitNat V.card γ ε

private theorem upLoop_realizes_execution {α : Type*} [DecidableEq α]
    (g : Finset α → ℝ) (w : α → ℝ) (V : Finset α) (γ ε : ℝ) :
    ∀ (fuel : ℕ) (pq : List (α × ℝ)) (uCount : α → ℕ) (S : Finset α) (fS : ℝ)
      (bestS : Finset α) (bestP : ℝ) (st : UPState α),
      UPLink g w V γ ε pq uCount S fS bestS bestP st →
      upBudget (upEvalLimitNat V.card γ ε) uCount pq < fuel →
      ∃ finalState,
        IsUPExecution g w V γ ε finalState
          (upLoop g w V.card γ ε fuel pq uCount S fS bestS bestP) := by
  set K := upEvalLimitNat V.card γ ε
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ hlt; omega
  | succ fuel ih =>
    intro pq uCount S fS bestS bestP st hlink hbud_lt
    simp only [upLoop]
    set pq' := pq.filter fun p => decide (γ < p.2)
    have hpq'_elems : (pq'.map Prod.fst).toFinset = upFilteredActive γ st := by
      ext e
      simp only [List.mem_toFinset, List.mem_map, mem_upFilteredActive, pq', List.mem_filter,
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨x, k⟩, ⟨hmem, hgt⟩, rfl⟩
        have hact : x ∈ st.active := by
          rw [← hlink.pq_elems, List.mem_toFinset, List.mem_map]
          exact ⟨(x, k), hmem, rfl⟩
        exact ⟨hact, (hlink.pq_keys (x, k) hmem) ▸ hgt⟩
      · rintro ⟨hact, hgt⟩
        rw [← hlink.pq_elems, List.mem_toFinset, List.mem_map] at hact
        obtain ⟨⟨x, k⟩, hmem, rfl⟩ := hact
        exact ⟨(x, k), ⟨hmem, (hlink.pq_keys (x, k) hmem).symm ▸ hgt⟩, rfl⟩
    have hnd' : (pq'.map Prod.fst).Nodup :=
      hlink.pq_nodup.sublist (List.filter_sublist.map Prod.fst)
    have hbud_filt : upBudget K uCount pq' ≤ upBudget K uCount pq :=
      upBudget_filter_le K uCount pq _
    cases hex : extractMaxPQ pq' with
    | none =>
      have hnil : pq' = [] := (extractMaxPQ_eq_none_iff pq').mp hex
      have hterm : upFilteredActive γ st = ∅ := by
        rw [← hpq'_elems, hnil]; simp
      exact ⟨st, ⟨hlink.reach, hterm, hlink.best_mem, hlink.best_max⟩⟩
    | some topRest =>
      rcases topRest with ⟨⟨v, τ⟩, rest⟩
      obtain ⟨hv_mem, hv_max, hiff, _, hnd_fn⟩ := extractMaxPQ_some_spec hex
      obtain ⟨hrest_nd, hv_not_rest⟩ := hnd_fn hnd'
      have hv_orig : (v, τ) ∈ pq := (List.mem_filter.mp hv_mem).1
      have hτ_eq : τ = st.key v := hlink.pq_keys (v, τ) hv_orig
      have hv_filt : v ∈ upFilteredActive γ st := by
        rw [← hpq'_elems, List.mem_toFinset, List.mem_map]
        exact ⟨(v, τ), hv_mem, rfl⟩
      have hv_top : ∀ e ∈ upFilteredActive γ st, st.key e ≤ st.key v := by
        intro e he
        rw [← hpq'_elems, List.mem_toFinset, List.mem_map] at he
        obtain ⟨⟨x, k⟩, hmem, rfl⟩ := he
        have hk : k = st.key x := hlink.pq_keys (x, k) (List.mem_filter.mp hmem).1
        rw [← hk, ← hτ_eq]
        exact hv_max (x, k) hmem
      have hrest_elems : (rest.map Prod.fst).toFinset = (upFilteredActive γ st).erase v := by
        ext e
        simp only [List.mem_toFinset, List.mem_map, Finset.mem_erase, ← hpq'_elems]
        constructor
        · rintro ⟨p, hp_rest, rfl⟩
          refine ⟨fun h => hv_not_rest (List.mem_map.mpr ⟨p, hp_rest, h⟩),
            ⟨p, (hiff p).mpr (Or.inr hp_rest), rfl⟩⟩
        · rintro ⟨hev, p, hp_pq', rfl⟩
          rcases (hiff p).mp hp_pq' with rfl | hp_rest
          · exact absurd rfl hev
          · exact ⟨p, hp_rest, rfl⟩
      have hv_cnt_eq : uCount v = st.evalCount v :=
        hlink.cnt_eq v (upFilteredActive_subset γ st hv_filt)
      have hv_cnt_le : uCount v ≤ K := hlink.cnt_le (v, τ) hv_orig
      have hbud_eq := upBudget_extract_eq (K := K) (uCount := uCount) hex
      dsimp only at hbud_eq
      have hbud_upd := upBudget_update_of_notMem K uCount v (uCount v + 1) hv_not_rest
      have hdens_eq : (g (insert v S) - fS) / w v = density g w st.curSet v := by
        rw [hlink.fS_eq, hlink.cur_eq]; rfl
      by_cases hpass : max γ ((1 - ε) * τ) ≤ (g (insert v S) - fS) / w v
      · have hpass' : max γ ((1 - ε) * st.key v) ≤ density g w st.curSet v := by
          rwa [← hτ_eq, ← hdens_eq]
        have hstep : UPStep g w V.card γ ε st
            { curSet := insert v st.curSet
              active := (upFilteredActive γ st).erase v
              key := st.key
              evalCount := Function.update st.evalCount v (st.evalCount v + 1)
              accepted := st.accepted ++ [⟨v, st.key v, st.curSet⟩]
              removedLow := st.removedLow ∪ upLowEntries γ st
              evicted := st.evicted
              lastEvalSet := Function.update st.lastEvalSet v st.curSet } :=
          UPStep.accept st v hv_filt hv_top hpass'
        set st' : UPState α :=
          { curSet := insert v st.curSet
            active := (upFilteredActive γ st).erase v
            key := st.key
            evalCount := Function.update st.evalCount v (st.evalCount v + 1)
            accepted := st.accepted ++ [⟨v, st.key v, st.curSet⟩]
            removedLow := st.removedLow ∪ upLowEntries γ st
            evicted := st.evicted
            lastEvalSet := Function.update st.lastEvalSet v st.curSet }
        have hreach' := UPReachable.step hlink.reach hstep
        have hpref_new : upPrefixSet st'.accepted st'.accepted.length = insert v st.curSet := by
          have h1 := upReachable_curSet_eq hlink.reach
          simp only [st', List.length_append, List.length_singleton, upPrefixSet_append_singleton,
            ← h1]
        have hbud_rest : upBudget K (Function.update uCount v (uCount v + 1)) rest < fuel := by
          rw [hbud_upd]; omega
        have hrest_keys : ∀ p ∈ rest, p.2 = st'.key p.1 := fun p hp =>
          hlink.pq_keys p (List.mem_filter.mp ((hiff p).mpr (Or.inr hp))).1
        have hrest_cnt_eq : ∀ e ∈ st'.active,
            Function.update uCount v (uCount v + 1) e = st'.evalCount e := by
          intro e he
          have hev : e ≠ v := Finset.ne_of_mem_erase he
          simp only [st', Function.update_of_ne hev]
          exact hlink.cnt_eq e (upFilteredActive_subset γ st (Finset.mem_of_mem_erase he))
        have hrest_cnt_le : ∀ p ∈ rest, Function.update uCount v (uCount v + 1) p.1 ≤ K := by
          intro p hp
          have hne : p.1 ≠ v := fun h => hv_not_rest (List.mem_map.mpr ⟨p, hp, h⟩)
          rw [Function.update_of_ne hne]
          exact hlink.cnt_le p (List.mem_filter.mp ((hiff p).mpr (Or.inr hp))).1
        by_cases hp : bestP < g (insert v S) - modularCost w (insert v S)
        · simp only [hpass, hp, ↓reduceIte]
          have hp' : profit g w bestS < profit g w (insert v st.curSet) := by
            simpa only [profit_eq_sub, hlink.bestP_eq, hlink.cur_eq] using hp
          refine ih rest (Function.update uCount v (uCount v + 1)) (insert v S)
            (g (insert v S)) (insert v S) (g (insert v S) - modularCost w (insert v S)) st' ?_
            hbud_rest
          exact
            { reach := hreach'
              cur_eq := by rw [hlink.cur_eq]
              fS_eq := rfl
              best_mem := ⟨st'.accepted.length, le_rfl, by rw [hpref_new, hlink.cur_eq]⟩
              best_max := fun k hk => by
                rw [List.length_append, List.length_singleton] at hk
                rcases eq_or_lt_of_le hk with rfl | hlt
                · rw [← List.length_singleton (a := UPAcceptRecord.mk v (st.key v) st.curSet),
                    ← List.length_append, hpref_new, hlink.cur_eq]
                · have hk' : k ≤ st.accepted.length := Nat.lt_succ_iff.mp hlt
                  simp only [st', upPrefixSet_append_of_le _ _ hk']
                  exact (hlink.best_max k hk').trans (hlink.cur_eq ▸ hp'.le)
              bestP_eq := rfl
              pq_nodup := hrest_nd
              pq_elems := hrest_elems
              pq_keys := hrest_keys
              cnt_eq := hrest_cnt_eq
              cnt_le := hrest_cnt_le }
        · simp only [hpass, hp, ↓reduceIte]
          push Not at hp
          have hp' : profit g w (insert v st.curSet) ≤ profit g w bestS := by
            simpa only [profit_eq_sub, hlink.bestP_eq, hlink.cur_eq] using hp
          refine ih rest (Function.update uCount v (uCount v + 1)) (insert v S)
            (g (insert v S)) bestS bestP st' ?_ hbud_rest
          exact
            { reach := hreach'
              cur_eq := by rw [hlink.cur_eq]
              fS_eq := rfl
              best_mem := by
                obtain ⟨k, hk, hbk⟩ := hlink.best_mem
                refine ⟨k, by simp [st']; omega, ?_⟩
                simp only [st', upPrefixSet_append_of_le _ _ hk]
                exact hbk
              best_max := fun k hk => by
                rw [List.length_append, List.length_singleton] at hk
                rcases eq_or_lt_of_le hk with rfl | hlt
                · rw [← List.length_singleton (a := UPAcceptRecord.mk v (st.key v) st.curSet),
                    ← List.length_append, hpref_new]
                  exact hp'
                · have hk' : k ≤ st.accepted.length := Nat.lt_succ_iff.mp hlt
                  simp only [st', upPrefixSet_append_of_le _ _ hk']
                  exact hlink.best_max k hk'
              bestP_eq := hlink.bestP_eq
              pq_nodup := hrest_nd
              pq_elems := hrest_elems
              pq_keys := hrest_keys
              cnt_eq := hrest_cnt_eq
              cnt_le := hrest_cnt_le }
      · push Not at hpass
        have hfail' : density g w st.curSet v < max γ ((1 - ε) * st.key v) := by
          rwa [← hτ_eq, ← hdens_eq]
        by_cases hkeep : ((uCount v + 1 : ℕ) : ℝ) ≤ upEvalLimit V.card γ ε
        · simp only [not_le_of_gt hpass, hkeep, ↓reduceIte]
          have hkeep' : ((st.evalCount v + 1 : ℕ) : ℝ) ≤ upEvalLimit V.card γ ε :=
            hv_cnt_eq ▸ hkeep
          have hstep := UPStep.repush st v hv_filt hv_top hfail' hkeep'
          set st' : UPState α :=
            { curSet := st.curSet
              active := upFilteredActive γ st
              key := Function.update st.key v (density g w st.curSet v)
              evalCount := Function.update st.evalCount v (st.evalCount v + 1)
              accepted := st.accepted
              removedLow := st.removedLow ∪ upLowEntries γ st
              evicted := st.evicted
              lastEvalSet := Function.update st.lastEvalSet v st.curSet }
          have hv_succ_le : uCount v + 1 ≤ K :=
            (nat_le_upEvalLimit_iff (Nat.succ_pos _)).mp hkeep
          have hbud_push : upBudget K (Function.update uCount v (uCount v + 1))
              ((v, (g (insert v S) - fS) / w v) :: rest) < fuel := by
            have h1 : upBudget K (Function.update uCount v (uCount v + 1))
                ((v, (g (insert v S) - fS) / w v) :: rest) =
                (K + 1 - (uCount v + 1)) + upBudget K uCount rest := by
              simp only [upBudget, List.map_cons, List.sum_cons, Function.update_self]
              exact congrArg _ hbud_upd
            rw [h1]; omega
          refine ih ((v, (g (insert v S) - fS) / w v) :: rest)
            (Function.update uCount v (uCount v + 1)) S fS bestS bestP st' ?_ hbud_push
          exact
            { reach := UPReachable.step hlink.reach hstep
              cur_eq := hlink.cur_eq
              fS_eq := hlink.fS_eq
              best_mem := hlink.best_mem
              best_max := hlink.best_max
              bestP_eq := hlink.bestP_eq
              pq_nodup := List.nodup_cons.mpr ⟨hv_not_rest, hrest_nd⟩
              pq_elems := by
                rw [List.map_cons, List.toFinset_cons, hrest_elems, Finset.insert_erase hv_filt]
              pq_keys := fun p hp => by
                rcases List.mem_cons.mp hp with rfl | hp'
                · simp only [st', Function.update_self, hdens_eq]
                · have hne : p.1 ≠ v := fun h => hv_not_rest (List.mem_map.mpr ⟨p, hp', h⟩)
                  simp only [st', Function.update_of_ne hne]
                  exact hlink.pq_keys p (List.mem_filter.mp ((hiff p).mpr (Or.inr hp'))).1
              cnt_eq := fun e he => by
                by_cases hev : e = v
                · subst hev; simp [st', Function.update_self, hv_cnt_eq]
                · simp only [st', Function.update_of_ne hev]
                  exact hlink.cnt_eq e (upFilteredActive_subset γ st he)
              cnt_le := fun p hp => by
                rcases List.mem_cons.mp hp with rfl | hp'
                · rw [Function.update_self]; exact hv_succ_le
                · have hne : p.1 ≠ v := fun h => hv_not_rest (List.mem_map.mpr ⟨p, hp', h⟩)
                  rw [Function.update_of_ne hne]
                  exact hlink.cnt_le p (List.mem_filter.mp ((hiff p).mpr (Or.inr hp'))).1 }
        · push Not at hkeep
          simp only [not_le_of_gt hpass, not_le_of_gt hkeep, ↓reduceIte]
          have hdrop' : upEvalLimit V.card γ ε < ((st.evalCount v + 1 : ℕ) : ℝ) :=
            hv_cnt_eq ▸ hkeep
          have hstep := UPStep.evict st v hv_filt hv_top hfail' hdrop'
          set st' : UPState α :=
            { curSet := st.curSet
              active := (upFilteredActive γ st).erase v
              key := Function.update st.key v (density g w st.curSet v)
              evalCount := Function.update st.evalCount v (st.evalCount v + 1)
              accepted := st.accepted
              removedLow := st.removedLow ∪ upLowEntries γ st
              evicted := insert v st.evicted
              lastEvalSet := Function.update st.lastEvalSet v st.curSet }
          have hbud_rest : upBudget K (Function.update uCount v (uCount v + 1)) rest < fuel := by
            rw [hbud_upd]; omega
          refine ih rest (Function.update uCount v (uCount v + 1)) S fS bestS bestP st' ?_
            hbud_rest
          exact
            { reach := UPReachable.step hlink.reach hstep
              cur_eq := hlink.cur_eq
              fS_eq := hlink.fS_eq
              best_mem := hlink.best_mem
              best_max := hlink.best_max
              bestP_eq := hlink.bestP_eq
              pq_nodup := hrest_nd
              pq_elems := hrest_elems
              pq_keys := fun p hp => by
                have hne : p.1 ≠ v := fun h => hv_not_rest (List.mem_map.mpr ⟨p, hp, h⟩)
                simp only [st', Function.update_of_ne hne]
                exact hlink.pq_keys p (List.mem_filter.mp ((hiff p).mpr (Or.inr hp))).1
              cnt_eq := fun e he => by
                have hev : e ≠ v := Finset.ne_of_mem_erase he
                simp only [st', Function.update_of_ne hev]
                exact hlink.cnt_eq e (upFilteredActive_subset γ st (Finset.mem_of_mem_erase he))
              cnt_le := fun p hp => by
                have hne : p.1 ≠ v := fun h => hv_not_rest (List.mem_map.mpr ⟨p, hp, h⟩)
                rw [Function.update_of_ne hne]
                exact hlink.cnt_le p (List.mem_filter.mp ((hiff p).mpr (Or.inr hp))).1 }

/-- The deterministic executable `upAlg` always produces a valid `IsUPExecution` on
`V = xs.toFinset`. -/
theorem upAlg_isUPExecution {α : Type*} [DecidableEq α]
    (g : Finset α → ℝ) (w : α → ℝ) (γ ε : ℝ) (xs : List α) :
    ∃ finalState, IsUPExecution g w xs.toFinset γ ε finalState (upAlg g w γ ε xs) := by
  unfold upAlg
  dsimp only
  set u := xs.eraseDups
  have hlen : u.length = xs.toFinset.card := List.length_eraseDups xs
  have hfin : u.toFinset = xs.toFinset := by ext x; simp [u]
  rw [hlen]
  have hnd : ((upInitPQ g w u).map Prod.fst).Nodup := by
    rw [upInitPQ_map_fst]
    exact List.nodup_eraseDups xs
  have hkeys : ∀ p ∈ upInitPQ g w u, p.2 = (upInitState g w xs.toFinset).key p.1 := by
    suffices ∀ (l : List α) (p : α × ℝ), p ∈ upInitPQ g w l → p.2 = g {p.1} / w p.1 from
      this u
    intro l
    induction l with
    | nil => intro p hp; simp [upInitPQ] at hp
    | cons e es ih =>
      intro p hp
      simp only [upInitPQ, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · rfl
      · exact ih p hp'
  have hbud : upBudget (upEvalLimitNat xs.toFinset.card γ ε) (fun _ => 0) (upInitPQ g w u) =
      xs.toFinset.card * (upEvalLimitNat xs.toFinset.card γ ε + 1) := by
    unfold upBudget
    have hmap : ∀ l : List α,
        ((upInitPQ g w l).map fun _ => upEvalLimitNat xs.toFinset.card γ ε + 1 - 0).sum =
        l.length * (upEvalLimitNat xs.toFinset.card γ ε + 1) := by
      intro l
      induction l with
      | nil => simp [upInitPQ]
      | cons e es ih =>
        simp only [upInitPQ, List.map_cons, List.sum_cons, List.length_cons, ih]
        have hmul : (es.length + 1) * (upEvalLimitNat xs.toFinset.card γ ε + 1) =
            es.length * (upEvalLimitNat xs.toFinset.card γ ε + 1) +
              (upEvalLimitNat xs.toFinset.card γ ε + 1) := by ring
        omega
    rw [hmap u, hlen]
  refine upLoop_realizes_execution g w xs.toFinset γ ε
    (xs.toFinset.card * (upEvalLimitNat xs.toFinset.card γ ε + 1) + 1)
    (upInitPQ g w u) (fun _ => 0) ∅ (g ∅) ∅ (g ∅) (upInitState g w xs.toFinset) ?_ (by omega)
  exact
    { reach := UPReachable.init
      cur_eq := rfl
      fS_eq := rfl
      best_mem := ⟨0, Nat.zero_le _, rfl⟩
      best_max := fun k hk => by
        simp only [upInitState_accepted, List.length_nil, Nat.le_zero] at hk
        subst hk
        exact le_rfl
      bestP_eq := by rw [profit_eq_sub, modularCost_empty, sub_zero]
      pq_nodup := hnd
      pq_elems := by rw [upInitPQ_map_fst, hfin]; rfl
      pq_keys := hkeys
      cnt_eq := fun _ _ => rfl
      cnt_le := fun _ _ => Nat.zero_le _ }

end Papers.arxiv_2408_04620
