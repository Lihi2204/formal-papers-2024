module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Giannetti, "Games on Graphs: A
   Time-Efficient Algorithm for Solving Finite Reachability and Safety Games", arXiv:2406.05245,
   https://arxiv.org/abs/2406.05245. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2406_05245.AdjList
public import Papers.arxiv_2406_05245.Defs
public import Papers.arxiv_2406_05245.Determinacy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange

/-!
# Linear-Time `O(|V| + |E|)` Solver for Finite Reachability and Safety Games

This module formalizes the algorithmic complexity statements of the **First corollary**
(`main.tex:200`) and **Second corollary** (`main.tex:216`) of Christian Giannetti, *"Games on
Graphs: A Time-Efficient Algorithm for Solving Finite Reachability and Safety Games"*
(`arXiv:2406.05245`), using `Cslib.Algorithms.Lean.TimeM ℕ` as the operation-counting time monad:

- `solveReachabilityLinear`: worklist / out-degree-counter backward-propagation algorithm that
  computes both the winning regions `(W₀, W₁)` and uniform memoryless winning strategies `(f, g)`
  for any finite deadlock-free reachability game in time `≤ 5 * (n + |E|)`.
- `solveSafetyLinear`: solves finite deadlock-free safety games in time `≤ 6 * (n + |E|)` via
  reachability–safety duality.

## Cost Model (`TimeM ℕ`)

Every vertex visit, adjacency-list edge traversal, worklist pop, predecessor scan, and strategy
extraction step is charged 1 tick via `TimeM.tick 1`.
-/

public section

namespace Papers.arxiv_2406_05245

open Cslib Cslib.ωSequence Cslib.Algorithms.Lean

/-! ### Phase 2 & 3: Linear-Time Worklist Attractor Propagation -/

section WorklistSolver

variable {n : ℕ}

/-- Internal state of the linear-time worklist reachability solver. -/
private structure WorkState (n : ℕ) where
  inAttr : Fin n → Bool
  popped : Fin n → Bool
  remDeg : Fin n → ℕ
  queue : List (Fin n)
  strat0 : Fin n → Option (Fin n)
  rank : Fin n → ℕ
  nextRank : ℕ

/-- Initialize the worklist with all vertices in `target`. -/
private def initWorkLoop (target : Fin n → Bool) :
    List (Fin n) → WorkState n → TimeM ℕ (WorkState n)
  | [], st => pure st
  | v :: vs, st => do
    TimeM.tick 1
    let st' :=
      if target v then
        { st with
          inAttr := Function.update st.inAttr v true
          queue := v :: st.queue }
      else st
    initWorkLoop target vs st'

private theorem initWorkLoop_time (target : Fin n → Bool) (vs : List (Fin n)) (st : WorkState n) :
    (initWorkLoop target vs st).time = vs.length := by
  induction vs generalizing st with
  | nil => simp [initWorkLoop]
  | cons v vs ih =>
    simp only [initWorkLoop, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    rw [ih]
    omega

private theorem initWorkLoop_ret (target : Fin n → Bool) (vs : List (Fin n)) (st : WorkState n)
    (hvs : vs.Nodup) (hfresh : ∀ v ∈ vs, st.inAttr v = false ∧ v ∉ st.queue) :
    let res := (initWorkLoop target vs st).ret
    res.popped = st.popped ∧
    res.remDeg = st.remDeg ∧
    res.strat0 = st.strat0 ∧
    res.rank = st.rank ∧
    res.nextRank = st.nextRank ∧
    (∀ v, res.inAttr v = ((v ∈ vs ∧ target v) || st.inAttr v)) ∧
    (∀ v, v ∈ res.queue ↔ (v ∈ vs ∧ target v = true) ∨ v ∈ st.queue) ∧
    (st.queue.Nodup → res.queue.Nodup) := by
  induction vs generalizing st with
  | nil =>
    simp [initWorkLoop]
  | cons u us ih =>
    simp only [initWorkLoop, TimeM.ret_bind]
    rw [List.nodup_cons] at hvs
    let st' :=
      if target u then
        { st with inAttr := Function.update st.inAttr u true, queue := u :: st.queue }
      else st
    have hfresh' : ∀ v ∈ us, st'.inAttr v = false ∧ v ∉ st'.queue := by
      intro v hv
      have hvu : v ≠ u := fun h ↦ hvs.1 (h ▸ hv)
      have hf := hfresh v (List.mem_cons_of_mem u hv)
      by_cases htu : target u = true
      · simp only [st', htu, ↓reduceIte, Function.update_of_ne hvu, List.mem_cons, hvu, false_or]
        exact hf
      · simp only [st', htu, Bool.false_eq_true, ↓reduceIte]
        exact hf
    have hrec := ih st' hvs.2 hfresh'
    rcases hrec with ⟨hpop, hdeg, hst0, hrk, hnrk, hin, hq, hqnd⟩
    have hst'_pop : st'.popped = st.popped := by dsimp [st']; split_ifs <;> rfl
    have hst'_deg : st'.remDeg = st.remDeg := by dsimp [st']; split_ifs <;> rfl
    have hst'_st0 : st'.strat0 = st.strat0 := by dsimp [st']; split_ifs <;> rfl
    have hst'_rk : st'.rank = st.rank := by dsimp [st']; split_ifs <;> rfl
    have hst'_nrk : st'.nextRank = st.nextRank := by dsimp [st']; split_ifs <;> rfl
    refine ⟨hpop.trans hst'_pop, hdeg.trans hst'_deg, hst0.trans hst'_st0,
      hrk.trans hst'_rk, hnrk.trans hst'_nrk, ?_, ?_, ?_⟩
    · intro v
      rw [hin v]
      by_cases htu : target u = true
      · by_cases hvu : v = u
        · subst hvu; simp [st', htu]
        · simp [st', htu, hvu]
      · simp only [Bool.not_eq_true] at htu
        by_cases hvu : v = u
        · subst hvu; simp [st', htu]
        · simp [st', htu, hvu]
    · intro v
      rw [hq v]
      by_cases htu : target u = true
      · simp only [st', htu, ↓reduceIte, List.mem_cons]
        constructor
        · rintro (⟨h1, h2⟩ | rfl | h3)
          · exact Or.inl ⟨Or.inr h1, h2⟩
          · exact Or.inl ⟨Or.inl rfl, htu⟩
          · exact Or.inr h3
        · rintro (⟨rfl | h1, h2⟩ | h3)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr (Or.inr h3)
      · simp only [st', htu, List.mem_cons]
        constructor
        · rintro (⟨h1, h2⟩ | h3)
          · exact Or.inl ⟨Or.inr h1, h2⟩
          · exact Or.inr h3
        · rintro (⟨rfl | h1, h2⟩ | h3)
          · exact absurd h2 htu
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr h3
    · intro hnd
      apply hqnd
      by_cases htu : target u = true
      · simp only [st', htu, ↓reduceIte, List.nodup_cons]
        exact ⟨(hfresh u List.mem_cons_self).2, hnd⟩
      · simp only [st', htu]
        exact hnd

/-- Scan all predecessors `preds` of a newly popped vertex `u`, decrementing remaining out-degrees
and enqueuing newly forced vertices in `O(|preds|)` time. -/
private def scanPreds (A : AdjListGameGraph n) (u : Fin n) :
    List (Fin n) → WorkState n → TimeM ℕ (WorkState n)
  | [], st => pure st
  | v :: vs, st => do
    TimeM.tick 1
    let d := st.remDeg v - 1
    let st1 : WorkState n := { st with remDeg := Function.update st.remDeg v d }
    let st2 : WorkState n :=
      if st1.inAttr v then st1
      else if A.owner v == .player0 then
        { st1 with
          inAttr := Function.update st1.inAttr v true
          strat0 := Function.update st1.strat0 v (some u)
          rank := Function.update st1.rank v st1.nextRank
          nextRank := st1.nextRank + 1
          queue := v :: st1.queue }
      else if d == 0 then
        { st1 with
          inAttr := Function.update st1.inAttr v true
          rank := Function.update st1.rank v st1.nextRank
          nextRank := st1.nextRank + 1
          queue := v :: st1.queue }
      else st1
    scanPreds A u vs st2

private theorem scanPreds_time (A : AdjListGameGraph n) (u : Fin n)
    (preds : List (Fin n)) (st : WorkState n) :
    (scanPreds A u preds st).time = preds.length := by
  induction preds generalizing st with
  | nil => simp [scanPreds]
  | cons v vs ih =>
    simp only [scanPreds, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    rw [ih]
    omega

private theorem scanPreds_popped (A : AdjListGameGraph n) (u : Fin n)
    (preds : List (Fin n)) (st : WorkState n) :
    (scanPreds A u preds st).ret.popped = st.popped := by
  induction preds generalizing st with
  | nil => simp [scanPreds]
  | cons v vs ih =>
    simp only [scanPreds, TimeM.ret_bind]
    rw [ih]
    split_ifs <;> rfl

/-- Worklist invariant maintained between pops of `worklistLoop`. -/
private structure WorkInv (A : AdjListGameGraph n) (target : Fin n → Bool)
    (st : WorkState n) : Prop where
  target_sub : ∀ v, target v = true → st.inAttr v = true
  queue_nodup : st.queue.Nodup
  queue_mem : ∀ v, v ∈ st.queue ↔ st.inAttr v = true ∧ st.popped v = false
  popped_sub_inAttr : ∀ v, st.popped v = true → st.inAttr v = true
  remDeg_eq : ∀ v, st.remDeg v = ((A.outAdj v).filter (fun w ↦ !st.popped w)).length
  rank_lt_next : ∀ v, st.inAttr v = true → st.rank v < st.nextRank
  strat0_adj : ∀ v w, st.strat0 v = some w → w ∈ A.outAdj v
  inAttr_rank_sound : ∀ v, st.inAttr v = true → target v = false →
    (A.owner v = .player0 →
      ∃ w, st.strat0 v = some w ∧ w ∈ A.outAdj v ∧ st.inAttr w = true ∧ st.rank w < st.rank v) ∧
    (A.owner v = .player1 →
      ∀ w ∈ A.outAdj v, st.inAttr w = true ∧ st.rank w < st.rank v)
  popped_closed : ∀ x v, st.popped x = true → x ∈ A.outAdj v → A.owner v = .player0 →
    st.inAttr v = true
  not_inAttr_p1_pos : ∀ v, st.inAttr v = false → A.owner v = .player1 → 0 < st.remDeg v

/-- Inner invariant maintained while scanning the predecessor list `remPreds` of a popped `u`. -/
private structure ScanInv (A : AdjListGameGraph n) (target : Fin n → Bool)
    (u : Fin n) (remPreds : List (Fin n)) (st : WorkState n) : Prop where
  u_popped : st.popped u = true
  u_inAttr : st.inAttr u = true
  remPreds_nodup : remPreds.Nodup
  remPreds_adj : ∀ v ∈ remPreds, u ∈ A.outAdj v
  target_sub : ∀ v, target v = true → st.inAttr v = true
  queue_nodup : st.queue.Nodup
  queue_mem : ∀ v, v ∈ st.queue ↔ st.inAttr v = true ∧ st.popped v = false
  popped_sub_inAttr : ∀ v, st.popped v = true → st.inAttr v = true
  remDeg_eq : ∀ v, st.remDeg v =
    ((A.outAdj v).filter (fun w ↦ !st.popped w)).length + (if v ∈ remPreds then 1 else 0)
  rank_lt_next : ∀ v, st.inAttr v = true → st.rank v < st.nextRank
  strat0_adj : ∀ v w, st.strat0 v = some w → w ∈ A.outAdj v
  inAttr_rank_sound : ∀ v, st.inAttr v = true → target v = false →
    (A.owner v = .player0 →
      ∃ w, st.strat0 v = some w ∧ w ∈ A.outAdj v ∧ st.inAttr w = true ∧ st.rank w < st.rank v) ∧
    (A.owner v = .player1 →
      ∀ w ∈ A.outAdj v, st.inAttr w = true ∧ st.rank w < st.rank v)
  popped_closed : ∀ x v, st.popped x = true → x ∈ A.outAdj v → A.owner v = .player0 →
    (x = u ∧ v ∈ remPreds) ∨ st.inAttr v = true
  not_inAttr_p1_pos : ∀ v, st.inAttr v = false → A.owner v = .player1 → 0 < st.remDeg v

private theorem filter_length_update_popped {l : List (Fin n)} (hl : l.Nodup)
    (popped : Fin n → Bool) (u : Fin n) (hu : popped u = false) :
    (l.filter (fun w ↦ !popped w)).length =
      (l.filter (fun w ↦ !Function.update popped u true w)).length + (if u ∈ l then 1 else 0) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    have hrec := ih hl.2
    by_cases hau : a = u
    · subst hau
      simp only [List.filter_cons, hu, Bool.not_false, ↓reduceIte, Function.update_self,
        Bool.not_true, Bool.false_eq_true, List.length_cons, List.mem_cons, true_or, hl.1] at hrec ⊢
      omega
    · have hne : u ≠ a := fun h ↦ hau h.symm
      simp only [List.filter_cons, Function.update_of_ne hau, List.mem_cons, hne, false_or]
      cases hpa : popped a
      · simp [hrec]; omega
      · simp [hrec]

private theorem scanPreds_preserves (A : AdjListGameGraph n) (target : Fin n → Bool) (u : Fin n)
    (preds : List (Fin n)) (st : WorkState n) (hinv : ScanInv A target u preds st) :
    ScanInv A target u [] (scanPreds A u preds st).ret := by
  induction preds generalizing st with
  | nil => simpa [scanPreds] using hinv
  | cons v vs ih =>
    simp only [scanPreds, TimeM.ret_bind]
    have hnd := List.nodup_cons.mp hinv.remPreds_nodup
    have hv_not_vs : v ∉ vs := hnd.1
    have hv_adj : u ∈ A.outAdj v := hinv.remPreds_adj v List.mem_cons_self
    have hv_deg : st.remDeg v = ((A.outAdj v).filter (fun w ↦ !st.popped w)).length + 1 := by
      simpa using hinv.remDeg_eq v
    let d := st.remDeg v - 1
    have hd_eq : d = ((A.outAdj v).filter (fun w ↦ !st.popped w)).length := by
      dsimp [d]; omega
    let st1 : WorkState n := { st with remDeg := Function.update st.remDeg v d }
    have hrem1 : ∀ x, st1.remDeg x =
        ((A.outAdj x).filter (fun w ↦ !st.popped w)).length + (if x ∈ vs then 1 else 0) := by
      intro x
      by_cases hxv : x = v
      · subst hxv
        simp [st1, hv_not_vs, hd_eq]
      · simp only [st1, Function.update_of_ne hxv]
        simpa [hxv] using hinv.remDeg_eq x
    apply ih
    by_cases hvin : st.inAttr v = true
    · -- Case 1: `v` is already in `inAttr`.
      simp only [hvin, ↓reduceIte]
      refine ⟨hinv.u_popped, hinv.u_inAttr, hnd.2,
        fun x hx ↦ hinv.remPreds_adj x (List.mem_cons_of_mem v hx),
        hinv.target_sub, hinv.queue_nodup, hinv.queue_mem, hinv.popped_sub_inAttr,
        hrem1, hinv.rank_lt_next, hinv.strat0_adj, hinv.inAttr_rank_sound, ?_, ?_⟩
      · intro x y hx hadj hown
        rcases hinv.popped_closed x y hx hadj hown with ⟨rfl, hy⟩ | hyin
        · rcases List.mem_cons.mp hy with rfl | hyvs
          · exact Or.inr hvin
          · exact Or.inl ⟨rfl, hyvs⟩
        · exact Or.inr hyin
      · intro x hxin hown
        have hxv : x ≠ v := fun h ↦ by subst h; simp [hvin] at hxin
        have hpos := hinv.not_inAttr_p1_pos x hxin hown
        simpa [Function.update_of_ne hxv] using hpos
    · -- `v` is NOT yet in `inAttr`.
      simp only [Bool.not_eq_true] at hvin
      have hv_not_pop : st.popped v = false := by
        cases h : st.popped v
        · rfl
        · exact absurd (hinv.popped_sub_inAttr v h) (by simp [hvin])
      have hv_not_q : v ∉ st.queue := by
        intro hq
        have := (hinv.queue_mem v).mp hq
        simp [hvin] at this
      by_cases hown0 : A.owner v = .player0
      · -- Case 2: `v ∈ V₀`, add `v` to `inAttr`, set `strat0 v := some u`.
        simp only [hvin, Bool.false_eq_true, ↓reduceIte, hown0, beq_self_eq_true]
        refine ⟨hinv.u_popped, ?_, hnd.2,
          fun x hx ↦ hinv.remPreds_adj x (List.mem_cons_of_mem v hx),
          ?_, List.nodup_cons.mpr ⟨hv_not_q, hinv.queue_nodup⟩, ?_, ?_,
          hrem1, ?_, ?_, ?_, ?_, ?_⟩
        · by_cases huv : u = v
          · subst huv; simp
          · simp [Function.update_of_ne huv, hinv.u_inAttr]
        · intro x hx
          by_cases hxv : x = v
          · subst hxv; simp
          · simp [Function.update_of_ne hxv, hinv.target_sub x hx]
        · intro x
          simp only [List.mem_cons]
          by_cases hxv : x = v
          · subst hxv; simp [hv_not_pop]
          · simp [hxv, hinv.queue_mem x]
        · intro x hx
          by_cases hxv : x = v
          · subst hxv; simp
          · simp [Function.update_of_ne hxv, hinv.popped_sub_inAttr x hx]
        · intro x hx
          by_cases hxv : x = v
          · subst hxv; simp
          · simp only [Function.update_of_ne hxv] at hx ⊢
            exact Nat.lt_succ_of_lt (hinv.rank_lt_next x hx)
        · intro x w hx
          by_cases hxv : x = v
          · subst hxv
            simp only [Function.update_self, Option.some.injEq] at hx
            subst hx
            exact hv_adj
          · simp only [Function.update_of_ne hxv] at hx
            exact hinv.strat0_adj x w hx
        · intro x hxin hxt
          by_cases hxv : x = v
          · subst hxv
            refine ⟨fun _ ↦ ?_, fun h1 ↦ absurd (hown0.symm.trans h1) (by decide)⟩
            refine ⟨u, by simp, hv_adj, ?_, ?_⟩
            · by_cases huv : u = x
              · subst huv; simp
              · simp [Function.update_of_ne huv, hinv.u_inAttr]
            · have huv : u ≠ x := fun h ↦ by subst h; simp [hinv.u_inAttr] at hvin
              simp only [Function.update_self, Function.update_of_ne huv]
              exact hinv.rank_lt_next u hinv.u_inAttr
          · simp only [Function.update_of_ne hxv] at hxin
            have hold := hinv.inAttr_rank_sound x hxin hxt
            refine ⟨fun h0 ↦ ?_, fun h1 w hw ↦ ?_⟩
            · obtain ⟨w, hsw, hwa, hwin, hwrk⟩ := hold.1 h0
              have hwv : w ≠ v := fun h ↦ by subst h; simp [hwin] at hvin
              exact ⟨w, by simp [Function.update_of_ne hxv, hsw], hwa,
                by simp [Function.update_of_ne hwv, hwin],
                by simp [Function.update_of_ne hwv, Function.update_of_ne hxv, hwrk]⟩
            · obtain ⟨hwin, hwrk⟩ := hold.2 h1 w hw
              have hwv : w ≠ v := fun h ↦ by subst h; simp [hwin] at hvin
              exact ⟨by simp [Function.update_of_ne hwv, hwin],
                by simp [Function.update_of_ne hwv, Function.update_of_ne hxv, hwrk]⟩
        · intro x y hx hadj hyown
          rcases hinv.popped_closed x y hx hadj hyown with ⟨rfl, hy⟩ | hyin
          · rcases List.mem_cons.mp hy with rfl | hyvs
            · exact Or.inr (by simp)
            · exact Or.inl ⟨rfl, hyvs⟩
          · right
            by_cases hyv : y = v
            · subst hyv; simp
            · simp [Function.update_of_ne hyv, hyin]
        · intro x hxin hown
          have hxv : x ≠ v := fun h ↦ by subst h; simp at hxin
          simp only [Function.update_of_ne hxv] at hxin
          have hpos := hinv.not_inAttr_p1_pos x hxin hown
          simpa [Function.update_of_ne hxv] using hpos
      · -- `v ∈ V₁`.
        have hown1 : A.owner v = .player1 := Player.eq_other_of_ne hown0
        have hbeq0 : (A.owner v == .player0) = false := by simp [hown1]
        by_cases hd0 : d = 0
        · -- Case 3: `v ∈ V₁` and remaining out-degree hit `0`, add `v` to `inAttr`.
          have hbd0 : (st.remDeg v - 1 == 0) = true := by simpa [d] using beq_iff_eq.mpr hd0
          simp only [hvin, Bool.false_eq_true, ↓reduceIte, hbeq0, hbd0]
          have hall_pop : ∀ w ∈ A.outAdj v, st.popped w = true := by
            intro w hw
            by_contra hnp
            simp only [Bool.not_eq_true] at hnp
            have hmem : w ∈ (A.outAdj v).filter (fun z ↦ !st.popped z) :=
              List.mem_filter.mpr ⟨hw, by simp [hnp]⟩
            have hpos : 0 < ((A.outAdj v).filter (fun z ↦ !st.popped z)).length :=
              List.length_pos_of_mem hmem
            omega
          refine ⟨hinv.u_popped, ?_, hnd.2,
            fun x hx ↦ hinv.remPreds_adj x (List.mem_cons_of_mem v hx),
            ?_, List.nodup_cons.mpr ⟨hv_not_q, hinv.queue_nodup⟩, ?_, ?_,
            hrem1, ?_, hinv.strat0_adj, ?_, ?_, ?_⟩
          · by_cases huv : u = v
            · subst huv; simp
            · simp [Function.update_of_ne huv, hinv.u_inAttr]
          · intro x hx
            by_cases hxv : x = v
            · subst hxv; simp
            · simp [Function.update_of_ne hxv, hinv.target_sub x hx]
          · intro x
            simp only [List.mem_cons]
            by_cases hxv : x = v
            · subst hxv; simp [hv_not_pop]
            · simp [hxv, hinv.queue_mem x]
          · intro x hx
            by_cases hxv : x = v
            · subst hxv; simp
            · simp [Function.update_of_ne hxv, hinv.popped_sub_inAttr x hx]
          · intro x hx
            by_cases hxv : x = v
            · subst hxv; simp
            · simp only [Function.update_of_ne hxv] at hx ⊢
              exact Nat.lt_succ_of_lt (hinv.rank_lt_next x hx)
          · intro x hxin hxt
            by_cases hxv : x = v
            · subst hxv
              refine ⟨fun h0 ↦ absurd (hown1.symm.trans h0) (by decide), fun _ w hw ↦ ?_⟩
              have hw_in : st.inAttr w = true := hinv.popped_sub_inAttr w (hall_pop w hw)
              have hwv : w ≠ x := fun h ↦ by subst h; simp [hw_in] at hvin
              exact ⟨by simp [Function.update_of_ne hwv, hw_in],
                by simp [Function.update_self, Function.update_of_ne hwv,
                  hinv.rank_lt_next w hw_in]⟩
            · simp only [Function.update_of_ne hxv] at hxin
              have hold := hinv.inAttr_rank_sound x hxin hxt
              refine ⟨fun h0 ↦ ?_, fun h1 w hw ↦ ?_⟩
              · obtain ⟨w, hsw, hwa, hwin, hwrk⟩ := hold.1 h0
                have hwv : w ≠ v := fun h ↦ by subst h; simp [hwin] at hvin
                exact ⟨w, hsw, hwa,
                  by simp [Function.update_of_ne hwv, hwin],
                  by simp [Function.update_of_ne hwv, Function.update_of_ne hxv, hwrk]⟩
              · obtain ⟨hwin, hwrk⟩ := hold.2 h1 w hw
                have hwv : w ≠ v := fun h ↦ by subst h; simp [hwin] at hvin
                exact ⟨by simp [Function.update_of_ne hwv, hwin],
                  by simp [Function.update_of_ne hwv, Function.update_of_ne hxv, hwrk]⟩
          · intro x y hx hadj hyown
            rcases hinv.popped_closed x y hx hadj hyown with ⟨rfl, hy⟩ | hyin
            · rcases List.mem_cons.mp hy with rfl | hyvs
              · exact absurd (hown1.symm.trans hyown) (by decide)
              · exact Or.inl ⟨rfl, hyvs⟩
            · right
              by_cases hyv : y = v
              · subst hyv; simp
              · simp [Function.update_of_ne hyv, hyin]
          · intro x hxin hown
            have hxv : x ≠ v := fun h ↦ by subst h; simp at hxin
            simp only [Function.update_of_ne hxv] at hxin
            have hpos := hinv.not_inAttr_p1_pos x hxin hown
            simpa [Function.update_of_ne hxv] using hpos
        · -- Case 4: `v ∈ V₁` and `d > 0`, state only updates `remDeg v := d`.
          have hbd0 : (st.remDeg v - 1 == 0) = false := by simpa [d] using beq_false_of_ne hd0
          simp only [hvin, Bool.false_eq_true, ↓reduceIte, hbeq0, hbd0]
          refine ⟨hinv.u_popped, hinv.u_inAttr, hnd.2,
            fun x hx ↦ hinv.remPreds_adj x (List.mem_cons_of_mem v hx),
            hinv.target_sub, hinv.queue_nodup, hinv.queue_mem, hinv.popped_sub_inAttr,
            hrem1, hinv.rank_lt_next, hinv.strat0_adj, hinv.inAttr_rank_sound, ?_, ?_⟩
          · intro x y hx hadj hyown
            rcases hinv.popped_closed x y hx hadj hyown with ⟨rfl, hy⟩ | hyin
            · rcases List.mem_cons.mp hy with rfl | hyvs
              · exact absurd (hown1.symm.trans hyown) (by decide)
              · exact Or.inl ⟨rfl, hyvs⟩
            · exact Or.inr hyin
          · intro x hxin hown
            by_cases hxv : x = v
            · subst hxv
              simp only [Function.update_self]
              dsimp [d] at hd0
              omega
            · have hpos := hinv.not_inAttr_p1_pos x hxin hown
              simpa [Function.update_of_ne hxv] using hpos

/-- Main worklist propagation loop bounded by fuel `k` (`k = n` suffices since each vertex is
popped at most once). -/
private def worklistLoop (A : AdjListGameGraph n) (inAdj : Fin n → List (Fin n)) :
    ℕ → WorkState n → TimeM ℕ (WorkState n)
  | 0, st => pure st
  | k + 1, st =>
    match st.queue with
    | [] => pure st
    | u :: qs => do
      TimeM.tick 1
      let st0 : WorkState n := { st with queue := qs, popped := Function.update st.popped u true }
      let st1 ← scanPreds A u (inAdj u) st0
      worklistLoop A inAdj k st1

/-- Number of vertices not yet popped from the worklist. -/
private def unpoppedCount (st : WorkState n) : ℕ :=
  (Finset.univ.filter (fun v : Fin n ↦ !st.popped v)).card

/-- Sum of predecessor-list lengths over all vertices not yet popped from the worklist. -/
private def unpoppedEdges (inAdj : Fin n → List (Fin n)) (st : WorkState n) : ℕ :=
  ∑ v : Fin n, if !st.popped v then (inAdj v).length else 0

private theorem unpoppedCount_update (st : WorkState n) {u : Fin n} (hu : st.popped u = false) :
    unpoppedCount { st with popped := Function.update st.popped u true } + 1 =
      unpoppedCount st := by
  have hsub :
      Finset.univ.filter (fun v : Fin n ↦ !Function.update st.popped u true v) =
        (Finset.univ.filter (fun v : Fin n ↦ !st.popped v)).erase u := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hvu : v = u
    · subst hvu; simp
    · simp [hvu]
  have hmem : u ∈ Finset.univ.filter (fun v : Fin n ↦ !st.popped v) := by
    simp [hu]
  simpa only [unpoppedCount, hsub] using Finset.card_erase_add_one hmem

private theorem unpoppedEdges_update (inAdj : Fin n → List (Fin n)) (st : WorkState n)
    {u : Fin n} (hu : st.popped u = false) :
    unpoppedEdges inAdj { st with popped := Function.update st.popped u true } + (inAdj u).length =
      unpoppedEdges inAdj st := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun v : Fin n ↦ if !Function.update st.popped u true v then (inAdj v).length else 0)
    (Finset.mem_univ u)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun v : Fin n ↦ if !st.popped v then (inAdj v).length else 0)
    (Finset.mem_univ u)
  have hrest :
      (∑ v ∈ Finset.univ.erase u,
        if !Function.update st.popped u true v then (inAdj v).length else 0) =
      ∑ v ∈ Finset.univ.erase u, if !st.popped v then (inAdj v).length else 0 := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  simp only [unpoppedEdges]
  rw [← h1, ← h2, hrest, Function.update_self, hu]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add, Bool.not_false]
  omega

private theorem worklistLoop_spec (A : AdjListGameGraph n) (inAdj : Fin n → List (Fin n))
    (target : Fin n → Bool)
    (hinAdj_mem : ∀ w v, v ∈ inAdj w ↔ w ∈ A.outAdj v)
    (hinAdj_nodup : ∀ w, (inAdj w).Nodup)
    (k : ℕ) (st : WorkState n) (hinv : WorkInv A target st) (hfuel : unpoppedCount st ≤ k) :
    WorkInv A target (worklistLoop A inAdj k st).ret ∧
    (worklistLoop A inAdj k st).ret.queue = [] ∧
    (worklistLoop A inAdj k st).time ≤ unpoppedCount st + unpoppedEdges inAdj st := by
  induction k generalizing st with
  | zero =>
    have hcnt0 : unpoppedCount st = 0 := Nat.eq_zero_of_le_zero hfuel
    have hq_nil : st.queue = [] := by
      cases hq : st.queue with
      | nil => rfl
      | cons u qs =>
        have hu : st.popped u = false := ((hinv.queue_mem u).mp (hq ▸ List.mem_cons_self)).2
        have hmem : u ∈ Finset.univ.filter (fun v : Fin n ↦ !st.popped v) := by simp [hu]
        have hpos : 0 < unpoppedCount st := Finset.card_pos.mpr ⟨u, hmem⟩
        omega
    simp [worklistLoop, hinv, hq_nil]
  | succ m ih =>
    cases hq : st.queue with
    | nil =>
      simp [worklistLoop, hq, hinv]
    | cons u qs =>
      simp only [worklistLoop, hq, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      have hu_mem : u ∈ st.queue := hq ▸ List.mem_cons_self
      have hu_prop := (hinv.queue_mem u).mp hu_mem
      have hu_in : st.inAttr u = true := hu_prop.1
      have hu_not_pop : st.popped u = false := hu_prop.2
      have hq_nd := List.nodup_cons.mp (hq ▸ hinv.queue_nodup)
      set st0 : WorkState n := { st with queue := qs, popped := Function.update st.popped u true }
      have hscan0 : ScanInv A target u (inAdj u) st0 := by
        refine ⟨by simp [st0], hu_in, hinAdj_nodup u,
          fun v hv ↦ (hinAdj_mem u v).mp hv,
          hinv.target_sub, hq_nd.2, ?_, ?_, ?_,
          hinv.rank_lt_next, hinv.strat0_adj, hinv.inAttr_rank_sound, ?_, hinv.not_inAttr_p1_pos⟩
        · intro v
          by_cases hvu : v = u
          · subst hvu; simp [st0, hq_nd.1]
          · have hm := hinv.queue_mem v
            rw [hq, List.mem_cons] at hm
            simp only [hvu, false_or] at hm
            simp only [st0, Function.update_of_ne hvu]
            exact hm
        · intro v hv
          by_cases hvu : v = u
          · subst hvu; exact hu_in
          · simp only [st0, Function.update_of_ne hvu] at hv
            exact hinv.popped_sub_inAttr v hv
        · intro v
          have hdeg := hinv.remDeg_eq v
          have hflt := filter_length_update_popped (A.outAdj_nodup v) st.popped u hu_not_pop
          have hiff : u ∈ A.outAdj v ↔ v ∈ inAdj u := (hinAdj_mem u v).symm
          simpa only [st0, hiff] using hdeg.trans hflt
        · intro x v hx hadj hown
          by_cases hxu : x = u
          · subst hxu
            exact Or.inl ⟨rfl, (hinAdj_mem x v).mpr hadj⟩
          · simp only [st0, Function.update_of_ne hxu] at hx
            exact Or.inr (hinv.popped_closed x v hx hadj hown)
      have hscan1 := scanPreds_preserves A target u (inAdj u) st0 hscan0
      set st1 := (scanPreds A u (inAdj u) st0).ret
      have hinv1 : WorkInv A target st1 :=
        ⟨hscan1.target_sub, hscan1.queue_nodup, hscan1.queue_mem, hscan1.popped_sub_inAttr,
          fun v ↦ by simpa using hscan1.remDeg_eq v, hscan1.rank_lt_next, hscan1.strat0_adj,
          hscan1.inAttr_rank_sound,
          fun x v hx hadj hown ↦ by
            rcases hscan1.popped_closed x v hx hadj hown with ⟨_, hnil⟩ | hin
            · exact absurd hnil List.not_mem_nil
            · exact hin,
          hscan1.not_inAttr_p1_pos⟩
      have hpop1 : st1.popped = Function.update st.popped u true :=
        scanPreds_popped A u (inAdj u) st0
      have hcnt1 : unpoppedCount st1 + 1 = unpoppedCount st := by
        have heq : unpoppedCount st1 =
            unpoppedCount { st with popped := Function.update st.popped u true } := by
          simp [unpoppedCount, hpop1]
        rw [heq]
        exact unpoppedCount_update st hu_not_pop
      have hedge1 : unpoppedEdges inAdj st1 + (inAdj u).length = unpoppedEdges inAdj st := by
        have heq : unpoppedEdges inAdj st1 =
            unpoppedEdges inAdj { st with popped := Function.update st.popped u true } := by
          simp [unpoppedEdges, hpop1]
        rw [heq]
        exact unpoppedEdges_update inAdj st hu_not_pop
      have hfuel1 : unpoppedCount st1 ≤ m := by omega
      have ⟨hinv_end, hq_end, htime_end⟩ := ih st1 hinv1 hfuel1
      refine ⟨hinv_end, hq_end, ?_⟩
      rw [scanPreds_time]
      omega

end WorklistSolver

/-! ### Phase 4: Extracting Uniform Memoryless Strategies in `O(|V| + |E|)` -/

section ExtractStrategies

variable {n : ℕ}

/-- Scan an adjacency list for a successor with `inAttr w = false`, returning `fallback` if none
exists. -/
private def findTrapSucc (inAttr : Fin n → Bool) (fallback : Fin n) :
    List (Fin n) → TimeM ℕ (Fin n)
  | [] => pure fallback
  | w :: ws => do
    TimeM.tick 1
    if !inAttr w then pure w else findTrapSucc inAttr fallback ws

private theorem findTrapSucc_time (inAttr : Fin n → Bool) (fallback : Fin n) (ws : List (Fin n)) :
    (findTrapSucc inAttr fallback ws).time ≤ ws.length := by
  induction ws with
  | nil => simp [findTrapSucc]
  | cons w ws ih =>
    simp only [findTrapSucc, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · simp only [TimeM.time_pure]; omega
    · omega

private theorem findTrapSucc_mem (inAttr : Fin n → Bool) (fallback : Fin n) (ws full : List (Fin n))
    (hfb : fallback ∈ full) (hsub : ∀ w ∈ ws, w ∈ full) :
    (findTrapSucc inAttr fallback ws).ret ∈ full := by
  induction ws with
  | nil => simpa [findTrapSucc] using hfb
  | cons w ws ih =>
    simp only [findTrapSucc, TimeM.ret_bind]
    split_ifs
    · exact hsub w List.mem_cons_self
    · exact ih (fun x hx ↦ hsub x (List.mem_cons_of_mem w hx))

private theorem findTrapSucc_false (inAttr : Fin n → Bool) (fallback : Fin n) (ws : List (Fin n))
    (hex : ∃ w ∈ ws, inAttr w = false) :
    inAttr (findTrapSucc inAttr fallback ws).ret = false := by
  induction ws with
  | nil =>
    obtain ⟨w, hw, _⟩ := hex
    exact absurd hw List.not_mem_nil
  | cons w ws ih =>
    simp only [findTrapSucc, TimeM.ret_bind]
    by_cases hw : inAttr w = false
    · simp [hw]
    · simp only [Bool.not_eq_false] at hw
      simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      apply ih
      obtain ⟨x, hx, hxf⟩ := hex
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact absurd hxf (by simp [hw])
      · exact ⟨x, hxs, hxf⟩

/-- Build Player 0's memoryless strategy table in `n` ticks. -/
private def buildStrat0Loop (A : AdjListGameGraph n) (hnd : A.NoDeadEnds)
    (strat0Opt : Fin n → Option (Fin n)) :
    List (Fin n) → (Fin n → Fin n) → TimeM ℕ (Fin n → Fin n)
  | [], f => pure f
  | v :: vs, f => do
    TimeM.tick 1
    let nxt :=
      match strat0Opt v with
      | some w => w
      | none => (A.outAdj v).head (hnd v)
    buildStrat0Loop A hnd strat0Opt vs (Function.update f v nxt)

private theorem buildStrat0Loop_time (A : AdjListGameGraph n) (hnd : A.NoDeadEnds)
    (strat0Opt : Fin n → Option (Fin n)) (vs : List (Fin n)) (f : Fin n → Fin n) :
    (buildStrat0Loop A hnd strat0Opt vs f).time = vs.length := by
  induction vs generalizing f with
  | nil => simp [buildStrat0Loop]
  | cons v vs ih =>
    simp only [buildStrat0Loop, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    rw [ih]
    omega

private theorem buildStrat0Loop_ret (A : AdjListGameGraph n) (hnd : A.NoDeadEnds)
    (strat0Opt : Fin n → Option (Fin n)) (vs : List (Fin n)) (f : Fin n → Fin n) (x : Fin n) :
    (buildStrat0Loop A hnd strat0Opt vs f).ret x =
      if x ∈ vs then
        match strat0Opt x with
        | some w => w
        | none => (A.outAdj x).head (hnd x)
      else f x := by
  induction vs generalizing f with
  | nil => simp [buildStrat0Loop]
  | cons v vs ih =>
    simp only [buildStrat0Loop, TimeM.ret_bind]
    rw [ih]
    by_cases hx : x ∈ vs
    · simp [hx]
    · by_cases heq : x = v
      · subst heq; simp [hx]
      · simp [hx, heq]

/-- Build Player 1's memoryless strategy table in `≤ n + |E|` ticks. -/
private def buildStrat1Loop (A : AdjListGameGraph n) (hnd : A.NoDeadEnds)
    (inAttr : Fin n → Bool) :
    List (Fin n) → (Fin n → Fin n) → TimeM ℕ (Fin n → Fin n)
  | [], g => pure g
  | v :: vs, g => do
    TimeM.tick 1
    let nxt ← findTrapSucc inAttr ((A.outAdj v).head (hnd v)) (A.outAdj v)
    buildStrat1Loop A hnd inAttr vs (Function.update g v nxt)

private theorem buildStrat1Loop_time (A : AdjListGameGraph n) (hnd : A.NoDeadEnds)
    (inAttr : Fin n → Bool) (vs : List (Fin n)) (g : Fin n → Fin n) :
    (buildStrat1Loop A hnd inAttr vs g).time ≤
      vs.length + (vs.map (fun v ↦ (A.outAdj v).length)).sum := by
  induction vs generalizing g with
  | nil => simp [buildStrat1Loop]
  | cons v vs ih =>
    simp only [buildStrat1Loop, TimeM.time_bind, TimeM.time_tick,
      List.length_cons, List.map_cons, List.sum_cons]
    have h1 := findTrapSucc_time inAttr ((A.outAdj v).head (hnd v)) (A.outAdj v)
    have h2 := ih (Function.update g v
      (findTrapSucc inAttr ((A.outAdj v).head (hnd v)) (A.outAdj v)).ret)
    omega

private theorem buildStrat1Loop_ret (A : AdjListGameGraph n) (hnd : A.NoDeadEnds)
    (inAttr : Fin n → Bool) (vs : List (Fin n)) (g : Fin n → Fin n) (x : Fin n) :
    (buildStrat1Loop A hnd inAttr vs g).ret x =
      if x ∈ vs then
        (findTrapSucc inAttr ((A.outAdj x).head (hnd x)) (A.outAdj x)).ret
      else g x := by
  induction vs generalizing g with
  | nil => simp [buildStrat1Loop]
  | cons v vs ih =>
    simp only [buildStrat1Loop, TimeM.ret_bind]
    rw [ih]
    by_cases hx : x ∈ vs
    · simp [hx]
    · by_cases heq : x = v
      · subst heq; simp [hx]
      · simp [hx, heq]

/-- Initial blank worklist state from computed out-degrees. -/
private def blankWorkState (remDeg : Fin n → ℕ) : WorkState n :=
  { inAttr := fun _ ↦ false
    popped := fun _ ↦ false
    remDeg := remDeg
    queue := []
    strat0 := fun _ ↦ none
    rank := fun _ ↦ 0
    nextRank := 1 }

/-- Shared invariant lemma for the initialized worklist state. -/
private theorem initWork_inv (A : AdjListGameGraph n) (hnd : A.NoDeadEnds)
    (target : Fin n → Bool) :
    WorkInv A target
      (initWorkLoop target (List.finRange n) (blankWorkState (buildTranspose A).ret.2)).ret := by
  have hret := initWorkLoop_ret target (List.finRange n) (blankWorkState (buildTranspose A).ret.2)
    (List.nodup_finRange n) (fun v _ ↦ ⟨rfl, List.not_mem_nil⟩)
  rcases hret with ⟨hpop, hdeg, hst0_opt, hrk, hnrk, hin, hq, hqnd⟩
  refine ⟨?_, hqnd List.nodup_nil, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv; rw [hin v]; simp [blankWorkState, hv, List.mem_finRange]
  · intro v; rw [hq v, hin v, hpop]; simp [blankWorkState, List.mem_finRange]
  · intro v hv; rw [hpop] at hv; simp [blankWorkState] at hv
  · intro v
    rw [hdeg, hpop]
    simp only [blankWorkState, Bool.not_false, List.filter_true]
    exact buildTranspose_deg A v
  · intro v _; rw [hrk, hnrk]; simp [blankWorkState]
  · intro v w hw; rw [hst0_opt] at hw; simp [blankWorkState] at hw
  · intro v hvin hvt; rw [hin v] at hvin; simp [blankWorkState, hvt] at hvin
  · intro x _ hx _ _; rw [hpop] at hx; simp [blankWorkState] at hx
  · intro v _ _
    rw [hdeg]
    change 0 < (buildTranspose A).ret.2 v
    rw [buildTranspose_deg A v]
    exact List.length_pos_of_ne_nil (hnd v)

/-- Unpackaged linear-time reachability computation in `TimeM ℕ`. -/
private def solveReachabilityRaw (A : AdjListGameGraph n) (hnd : A.NoDeadEnds)
    (target : Fin n → Bool) : TimeM ℕ (WorkState n × (Fin n → Fin n) × (Fin n → Fin n)) := do
  let (inAdj, remDeg) ← buildTranspose A
  let st0 ← initWorkLoop target (List.finRange n) (blankWorkState remDeg)
  let stFinal ← worklistLoop A inAdj n st0
  let f0 ← buildStrat0Loop A hnd stFinal.strat0 (List.finRange n)
    (fun v ↦ (A.outAdj v).head (hnd v))
  let g1 ← buildStrat1Loop A hnd stFinal.inAttr (List.finRange n)
    (fun v ↦ (A.outAdj v).head (hnd v))
  pure (stFinal, f0, g1)

private theorem solveReachabilityRaw_spec (A : AdjListGameGraph n) (hnd : A.NoDeadEnds)
    (target : Fin n → Bool) :
    let raw := solveReachabilityRaw A hnd target
    WorkInv A target raw.ret.1 ∧
    raw.ret.1.queue = [] ∧
    raw.time ≤ 5 * (n + A.edgeCount) ∧
    (∀ v, raw.ret.2.1 v =
      match raw.ret.1.strat0 v with
      | some w => w
      | none => (A.outAdj v).head (hnd v)) ∧
    (∀ v, raw.ret.2.2 v =
      (findTrapSucc raw.ret.1.inAttr ((A.outAdj v).head (hnd v)) (A.outAdj v)).ret) := by
  simp only [solveReachabilityRaw, TimeM.ret_bind, TimeM.time_bind,
    TimeM.ret_pure, TimeM.time_pure, add_zero]
  set bt := buildTranspose A
  set wInit := initWorkLoop target (List.finRange n) (blankWorkState bt.ret.2)
  set wLoop := worklistLoop A bt.ret.1 n wInit.ret
  have hst0_inv : WorkInv A target wInit.ret := initWork_inv A hnd target
  have hfuel : unpoppedCount wInit.ret ≤ n := by
    simpa [unpoppedCount] using
      (Finset.card_le_univ (Finset.univ.filter (fun v : Fin n ↦ !wInit.ret.popped v)))
  have ⟨hinv, hq_nil, hloop_time⟩ := worklistLoop_spec A bt.ret.1 target (buildTranspose_mem A)
    (buildTranspose_nodup A) n wInit.ret hst0_inv hfuel
  have h1 : bt.time = n + A.edgeCount := buildTranspose_time A
  have h2 : wInit.time = n := by
    simpa [wInit, List.length_finRange] using
      initWorkLoop_time target (List.finRange n) (blankWorkState bt.ret.2)
  have h3_edges : unpoppedEdges bt.ret.1 wInit.ret ≤ A.edgeCount := by
    calc
      unpoppedEdges bt.ret.1 wInit.ret ≤ ∑ v : Fin n, (bt.ret.1 v).length := by
        apply Finset.sum_le_sum; intro v _; split_ifs <;> omega
      _ = A.edgeCount := buildTranspose_sum_length A
  have h4 : (buildStrat0Loop A hnd wLoop.ret.strat0 (List.finRange n)
      (fun v ↦ (A.outAdj v).head (hnd v))).time = n := by
    simpa [List.length_finRange] using buildStrat0Loop_time A hnd wLoop.ret.strat0
      (List.finRange n) (fun v ↦ (A.outAdj v).head (hnd v))
  have h5 : (buildStrat1Loop A hnd wLoop.ret.inAttr (List.finRange n)
      (fun v ↦ (A.outAdj v).head (hnd v))).time ≤ n + A.edgeCount := by
    have hle := buildStrat1Loop_time A hnd wLoop.ret.inAttr (List.finRange n)
      (fun v ↦ (A.outAdj v).head (hnd v))
    rw [List.length_finRange, sum_map_finRange] at hle
    exact hle
  have h3 : wLoop.time ≤ n + A.edgeCount := by
    have ht : wLoop.time ≤ unpoppedCount wInit.ret + unpoppedEdges bt.ret.1 wInit.ret := hloop_time
    omega
  refine ⟨hinv, hq_nil, by omega, fun v ↦ ?_, fun v ↦ ?_⟩
  · simpa [List.mem_finRange] using buildStrat0Loop_ret A hnd wLoop.ret.strat0 (List.finRange n)
      (fun u ↦ (A.outAdj u).head (hnd u)) v
  · simpa [List.mem_finRange] using buildStrat1Loop_ret A hnd wLoop.ret.inAttr (List.finRange n)
      (fun u ↦ (A.outAdj u).head (hnd u)) v

/-- Full linear-time `O(|V| + |E|)` solver for finite deadlock-free reachability games
(`main.tex:200`), returning both winning regions and uniform memoryless winning strategies inside
`TimeM ℕ`. -/
public def solveReachabilityLinear (A : AdjListGameGraph n) (hnd : A.NoDeadEnds)
    (target : Fin n → Bool) : TimeM ℕ (GameSolution A) :=
  let raw := solveReachabilityRaw A hnd target
  let hspec := solveReachabilityRaw_spec A hnd target
  let sol : GameSolution A :=
    { win0 := Finset.univ.filter (fun v ↦ raw.ret.1.inAttr v = true)
      win1 := Finset.univ.filter (fun v ↦ raw.ret.1.inAttr v = false)
      strat0 :=
        { move := fun v _ ↦ raw.ret.2.1 v
          move_adj := fun v _ ↦ by
            change raw.ret.2.1 v ∈ A.outAdj v
            rw [hspec.2.2.2.1 v]
            cases hopt : raw.ret.1.strat0 v with
            | none => exact List.head_mem (hnd v)
            | some w => exact hspec.1.strat0_adj v w hopt }
      strat1 :=
        { move := fun v _ ↦ raw.ret.2.2 v
          move_adj := fun v _ ↦ by
            change raw.ret.2.2 v ∈ A.outAdj v
            rw [hspec.2.2.2.2 v]
            exact findTrapSucc_mem raw.ret.1.inAttr _ (A.outAdj v) (A.outAdj v)
              (List.head_mem (hnd v)) (fun _ h ↦ h) } }
  ⟨sol, raw.time⟩

/-- **Linear time bound (`O(|V| + |E|)`):** `solveReachabilityLinear A hnd target` runs in at most
`5 * (n + A.edgeCount)` ticks (`main.tex:200`). -/
theorem solveReachabilityLinear_time (A : AdjListGameGraph n) (hnd : A.NoDeadEnds)
    (target : Fin n → Bool) :
    (solveReachabilityLinear A hnd target).time ≤ 5 * (n + A.edgeCount) :=
  (solveReachabilityRaw_spec A hnd target).2.2.1

/-- **Correctness of `solveReachabilityLinear` (`main.tex:200`):** the returned partition
`(win0, win1)` equals the exact reachability winning regions `(W₀, W₁)` and `(strat0, strat1)` are
uniform memoryless winning strategies on `W₀` and `W₁`, respectively. -/
theorem solveReachabilityLinear_correct (A : AdjListGameGraph n) (hnd : A.NoDeadEnds)
    (target : Fin n → Bool) :
    let sol := (solveReachabilityLinear A hnd target).ret
    let F : Set (Fin n) := { v | target v = true }
    (sol.win0 : Set (Fin n)) = (reachabilityGame A.toGameGraph F).winningRegion .player0 ∧
    (sol.win1 : Set (Fin n)) = (reachabilityGame A.toGameGraph F).winningRegion .player1 ∧
    (sol.win0 : Set (Fin n)) ∪ (sol.win1 : Set (Fin n)) = Set.univ ∧
    Disjoint (sol.win0 : Set (Fin n)) (sol.win1 : Set (Fin n)) ∧
    (reachabilityGame A.toGameGraph F).IsUniformlyWinning sol.strat0 (sol.win0 : Set (Fin n)) ∧
    (reachabilityGame A.toGameGraph F).IsUniformlyWinning sol.strat1 (sol.win1 : Set (Fin n)) := by
  dsimp only [solveReachabilityLinear]
  set raw := solveReachabilityRaw A hnd target
  have ⟨hinv, hq_nil, _, hf0_eq, hg1_eq⟩ := solveReachabilityRaw_spec A hnd target
  set stFinal := raw.ret.1
  have hpop_eq_in : ∀ v, stFinal.popped v = stFinal.inAttr v := by
    intro v
    cases hin : stFinal.inAttr v
    · cases hp : stFinal.popped v
      · rfl
      · exact absurd (hinv.popped_sub_inAttr v hp) (by simp [hin])
    · cases hp : stFinal.popped v
      · have hmem : v ∈ stFinal.queue := (hinv.queue_mem v).mpr ⟨hin, hp⟩
        rw [hq_nil] at hmem
        exact absurd hmem List.not_mem_nil
      · rfl
  let F : Set (Fin n) := { v | target v = true }
  set sol := (solveReachabilityLinear A hnd target).ret
  have hwin0_set : ∀ v, v ∈ (sol.win0 : Set (Fin n)) ↔ stFinal.inAttr v = true := fun v ↦ by
    simp [sol, solveReachabilityLinear, stFinal, raw]
  have hwin1_set : ∀ v, v ∈ (sol.win1 : Set (Fin n)) ↔ stFinal.inAttr v = false := fun v ↦ by
    simp [sol, solveReachabilityLinear, stFinal, raw]
  have hstrat0_win :
      (reachabilityGame A.toGameGraph F).IsUniformlyWinning
        sol.strat0 (sol.win0 : Set (Fin n)) := by
    intro v₀ hv₀ π hπ hfol
    simp only [Game.playerWins_player0, reachabilityGame_winCond, mem_reachabilityCondition]
    rw [hwin0_set] at hv₀
    by_contra hno
    push Not at hno
    have hdesc : ∀ k : ℕ,
        stFinal.inAttr (π k) = true ∧ stFinal.rank (π (k + 1)) < stFinal.rank (π k) := by
      intro k
      induction k with
      | zero =>
        have h0in : stFinal.inAttr (π 0) = true := hπ.1 ▸ hv₀
        have h0t : target (π 0) = false := Bool.eq_false_iff.mpr (hno 0)
        refine ⟨h0in, ?_⟩
        cases hown : A.owner (π 0) with
        | player0 =>
          have hstep : π 1 = raw.ret.2.1 (π 0) := hfol 0 hown
          obtain ⟨w, hsw, _, _, hwrk⟩ := (hinv.inAttr_rank_sound (π 0) h0in h0t).1 hown
          rw [hstep, hf0_eq, hsw]
          exact hwrk
        | player1 =>
          exact ((hinv.inAttr_rank_sound (π 0) h0in h0t).2 hown (π 1) (hπ.2 0)).2
      | succ m ih =>
        have hmt : target (π m) = false := Bool.eq_false_iff.mpr (hno m)
        have hmin : stFinal.inAttr (π (m + 1)) = true := by
          cases hown : A.owner (π m) with
          | player0 =>
            have hstep : π (m + 1) = raw.ret.2.1 (π m) := hfol m hown
            obtain ⟨w, hsw, _, hwin, _⟩ := (hinv.inAttr_rank_sound (π m) ih.1 hmt).1 hown
            rw [hstep, hf0_eq, hsw]
            exact hwin
          | player1 =>
            exact ((hinv.inAttr_rank_sound (π m) ih.1 hmt).2 hown (π (m + 1)) (hπ.2 m)).1
        have hm1t : target (π (m + 1)) = false := Bool.eq_false_iff.mpr (hno (m + 1))
        refine ⟨hmin, ?_⟩
        cases hown : A.owner (π (m + 1)) with
        | player0 =>
          have hstep : π (m + 2) = raw.ret.2.1 (π (m + 1)) := hfol (m + 1) hown
          obtain ⟨w, hsw, _, _, hwrk⟩ := (hinv.inAttr_rank_sound (π (m + 1)) hmin hm1t).1 hown
          rw [hstep, hf0_eq, hsw]
          exact hwrk
        | player1 =>
          exact ((hinv.inAttr_rank_sound (π (m + 1)) hmin hm1t).2 hown (π (m + 2)) (hπ.2 (m + 1))).2
    have hdrop : ∀ k : ℕ, stFinal.rank (π k) + k ≤ stFinal.rank (π 0) := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        have hlt := (hdesc m).2
        omega
    have hcontra := hdrop (stFinal.rank (π 0) + 1)
    omega
  have hstrat1_win :
      (reachabilityGame A.toGameGraph F).IsUniformlyWinning
        sol.strat1 (sol.win1 : Set (Fin n)) := by
    intro v₀ hv₀ π hπ hfol
    simp only [Game.playerWins_player1, reachabilityGame_winCond,
      mem_reachabilityCondition, not_exists]
    rw [hwin1_set] at hv₀
    have hstay : ∀ k : ℕ, stFinal.inAttr (π k) = false := by
      intro k
      induction k with
      | zero => exact hπ.1 ▸ hv₀
      | succ m ih =>
        cases hown : A.owner (π m) with
        | player0 =>
          by_contra htrue
          simp only [Bool.not_eq_false] at htrue
          have hpop_m1 : stFinal.popped (π (m + 1)) = true := by rw [hpop_eq_in]; exact htrue
          have hm_in := hinv.popped_closed (π (m + 1)) (π m) hpop_m1 (hπ.2 m) hown
          simp [ih] at hm_in
        | player1 =>
          have hstep : π (m + 1) = raw.ret.2.2 (π m) := hfol m hown
          have hpos := hinv.not_inAttr_p1_pos (π m) ih hown
          rw [hinv.remDeg_eq (π m)] at hpos
          obtain ⟨w, hw_filt⟩ := List.exists_mem_of_length_pos hpos
          rw [List.mem_filter] at hw_filt
          have hw_in : stFinal.inAttr w = false := by
            have hp : stFinal.popped w = false := by simpa using hw_filt.2
            rw [← hpop_eq_in]
            exact hp
          rw [hstep, hg1_eq]
          exact findTrapSucc_false stFinal.inAttr ((A.outAdj (π m)).head (hnd (π m)))
            (A.outAdj (π m)) ⟨w, hw_filt.1, hw_in⟩
    intro k hkF
    have hin_k := hinv.target_sub (π k) hkF
    have hfl_k := hstay k
    simp [hfl_k] at hin_k
  have hunion : (sol.win0 : Set (Fin n)) ∪ (sol.win1 : Set (Fin n)) = Set.univ := by
    ext v
    simp only [Set.mem_union, hwin0_set, hwin1_set, Set.mem_univ, iff_true]
    cases stFinal.inAttr v <;> simp
  have hdisj : Disjoint (sol.win0 : Set (Fin n)) (sol.win1 : Set (Fin n)) := by
    rw [Set.disjoint_left]
    intro v h1 h2
    rw [hwin0_set] at h1
    rw [hwin1_set] at h2
    simp [h1] at h2
  have hW0 :
      (sol.win0 : Set (Fin n)) = (reachabilityGame A.toGameGraph F).winningRegion .player0 := by
    apply Set.Subset.antisymm
    · intro v hv; exact ⟨sol.strat0.toStrategy, hstrat0_win v hv⟩
    · intro v hv
      by_contra hnot
      have hv1 : v ∈ (sol.win1 : Set (Fin n)) := by
        rw [hwin1_set]; rw [hwin0_set] at hnot; exact Bool.eq_false_iff.mpr hnot
      exact Set.disjoint_left.mp (reachabilityGame A.toGameGraph F).disjoint_winningRegions
        hv ⟨sol.strat1.toStrategy, hstrat1_win v hv1⟩
  have hW1 :
      (sol.win1 : Set (Fin n)) = (reachabilityGame A.toGameGraph F).winningRegion .player1 := by
    apply Set.Subset.antisymm
    · intro v hv; exact ⟨sol.strat1.toStrategy, hstrat1_win v hv⟩
    · intro v hv
      by_contra hnot
      have hv0 : v ∈ (sol.win0 : Set (Fin n)) := by
        rw [hwin0_set]; rw [hwin1_set] at hnot
        cases h : stFinal.inAttr v
        · exact absurd h hnot
        · rfl
      exact Set.disjoint_left.mp (reachabilityGame A.toGameGraph F).disjoint_winningRegions
        ⟨sol.strat0.toStrategy, hstrat0_win v hv0⟩ hv
  exact ⟨hW0, hW1, hunion, hdisj, hstrat0_win, hstrat1_win⟩

/-- **First corollary of reachability games' theorem of determinacy (full version with
`O(|V| + |E|)` complexity)** (`main.tex:200`). -/
theorem first_corollary_reachability_linear_time (A : AdjListGameGraph n) (hnd : A.NoDeadEnds)
    (target : Fin n → Bool) :
    ∃ sol : TimeM ℕ (GameSolution A),
      sol.time ≤ 5 * (n + A.edgeCount) ∧
      (sol.ret.win0 : Set (Fin n)) ∪ (sol.ret.win1 : Set (Fin n)) = Set.univ ∧
      Disjoint (sol.ret.win0 : Set (Fin n)) (sol.ret.win1 : Set (Fin n)) ∧
      (reachabilityGame A.toGameGraph { v | target v = true }).IsUniformlyWinning
        sol.ret.strat0 (sol.ret.win0 : Set (Fin n)) ∧
      (reachabilityGame A.toGameGraph { v | target v = true }).IsUniformlyWinning
        sol.ret.strat1 (sol.ret.win1 : Set (Fin n)) := by
  refine ⟨solveReachabilityLinear A hnd target, solveReachabilityLinear_time A hnd target, ?_⟩
  obtain ⟨_, _, hu, hd, h0, h1⟩ := solveReachabilityLinear_correct A hnd target
  exact ⟨hu, hd, h0, h1⟩

/-- Full linear-time `O(|V| + |E|)` solver for finite deadlock-free safety games (`main.tex:216`),
implemented via reachability–safety duality (`main.tex:202-215`). -/
public def solveSafetyLinear (A : AdjListGameGraph n) (hnd : A.NoDeadEnds)
    (targetSafe : Fin n → Bool) : TimeM ℕ (GameSolution A) := do
  TimeM.tick n
  let dualSol ← solveReachabilityLinear A.swapPlayers hnd (fun v ↦ !targetSafe v)
  let f : A.toGameGraph.MemorylessStrategy .player0 :=
    { move := fun v hv ↦ dualSol.strat1.move v (by
        have h : A.owner v = .player0 := hv
        simp [AdjListGameGraph.toGameGraph_owner, h])
      move_adj := fun v hv ↦ dualSol.strat1.move_adj v (by
        have h : A.owner v = .player0 := hv
        simp [AdjListGameGraph.toGameGraph_owner, h]) }
  let g : A.toGameGraph.MemorylessStrategy .player1 :=
    { move := fun v hv ↦ dualSol.strat0.move v (by
        have h : A.owner v = .player1 := hv
        simp [AdjListGameGraph.toGameGraph_owner, h])
      move_adj := fun v hv ↦ dualSol.strat0.move_adj v (by
        have h : A.owner v = .player1 := hv
        simp [AdjListGameGraph.toGameGraph_owner, h]) }
  pure ⟨dualSol.win1, dualSol.win0, f, g⟩

/-- **Linear time bound (`O(|V| + |E|)`):** `solveSafetyLinear A hnd targetSafe` runs in at most
`6 * (n + A.edgeCount)` ticks (`main.tex:216`). -/
theorem solveSafetyLinear_time (A : AdjListGameGraph n) (hnd : A.NoDeadEnds)
    (targetSafe : Fin n → Bool) :
    (solveSafetyLinear A hnd targetSafe).time ≤ 6 * (n + A.edgeCount) := by
  simp only [solveSafetyLinear, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  have h := solveReachabilityLinear_time A.swapPlayers hnd (fun v ↦ !targetSafe v)
  rw [AdjListGameGraph.swapPlayers_edgeCount] at h
  omega

/-- **Correctness of `solveSafetyLinear` (`main.tex:216`):** the returned partition `(win0, win1)`
equals the exact safety winning regions `(W₀, W₁)` and `(strat0, strat1)` are uniform memoryless
winning strategies on `W₀` and `W₁`, respectively. -/
theorem solveSafetyLinear_correct (A : AdjListGameGraph n) (hnd : A.NoDeadEnds)
    (targetSafe : Fin n → Bool) :
    let sol := (solveSafetyLinear A hnd targetSafe).ret
    let F : Set (Fin n) := { v | targetSafe v = true }
    (sol.win0 : Set (Fin n)) = (safetyGame A.toGameGraph F).winningRegion .player0 ∧
    (sol.win1 : Set (Fin n)) = (safetyGame A.toGameGraph F).winningRegion .player1 ∧
    (sol.win0 : Set (Fin n)) ∪ (sol.win1 : Set (Fin n)) = Set.univ ∧
    Disjoint (sol.win0 : Set (Fin n)) (sol.win1 : Set (Fin n)) ∧
    (safetyGame A.toGameGraph F).IsUniformlyWinning sol.strat0 (sol.win0 : Set (Fin n)) ∧
    (safetyGame A.toGameGraph F).IsUniformlyWinning sol.strat1 (sol.win1 : Set (Fin n)) := by
  simp only [solveSafetyLinear, TimeM.ret_bind, TimeM.ret_pure]
  have hdual := solveReachabilityLinear_correct A.swapPlayers hnd (fun v ↦ !targetSafe v)
  have hFcompl : ({ v : Fin n | (!targetSafe v) = true } : Set (Fin n)) =
      ({ v : Fin n | targetSafe v = true } : Set (Fin n))ᶜ := by
    ext v
    simp
  rw [hFcompl] at hdual
  rcases hdual with ⟨hW1, hW0, hu, hd, hstrat1, hstrat0⟩
  refine ⟨?_, ?_, ?_, hd.symm, ?_, ?_⟩
  · rw [winningRegion_safetyGame_eq_dual_player0, ← AdjListGameGraph.swapPlayers_toGameGraph, hW0]
  · rw [winningRegion_safetyGame_eq_dual_player1, ← AdjListGameGraph.swapPlayers_toGameGraph, hW1]
  · rw [Set.union_comm, hu]
  · intro v hv π hπ hfol
    have hfol' : (solveReachabilityLinear A.swapPlayers hnd
        (fun x ↦ !targetSafe x)).ret.strat1.toStrategy.Follows π := by
      intro k hown
      have hown0 : A.toGameGraph.owner (π k) = .player0 := by
        have h : (A.toGameGraph.owner (π k)).other = .player1 := hown
        simpa [Player.other_other] using congrArg Player.other h
      exact hfol k hown0
    have hwin := hstrat0 v hv π hπ hfol'
    simp only [Game.playerWins_player1, reachabilityGame_winCond, mem_reachabilityCondition,
      Set.mem_compl_iff, not_exists, not_not] at hwin
    exact hwin
  · intro v hv π hπ hfol
    have hfol' : (solveReachabilityLinear A.swapPlayers hnd
        (fun x ↦ !targetSafe x)).ret.strat0.toStrategy.Follows π := by
      intro k hown
      have hown1 : A.toGameGraph.owner (π k) = .player1 := by
        have h : (A.toGameGraph.owner (π k)).other = .player0 := hown
        simpa [Player.other_other] using congrArg Player.other h
      exact hfol k hown1
    have hwin := hstrat1 v hv π hπ hfol'
    simp only [Game.playerWins_player0, reachabilityGame_winCond, mem_reachabilityCondition,
      Set.mem_compl_iff] at hwin
    simp only [Game.playerWins_player1, safetyGame_winCond, mem_safetyCondition, not_forall]
    exact hwin

/-- **Second corollary of reachability games' theorem of determinacy (full version with
`O(|V| + |E|)` complexity)** (`main.tex:216`). -/
theorem second_corollary_safety_linear_time (A : AdjListGameGraph n) (hnd : A.NoDeadEnds)
    (targetSafe : Fin n → Bool) :
    ∃ sol : TimeM ℕ (GameSolution A),
      sol.time ≤ 6 * (n + A.edgeCount) ∧
      (sol.ret.win0 : Set (Fin n)) ∪ (sol.ret.win1 : Set (Fin n)) = Set.univ ∧
      Disjoint (sol.ret.win0 : Set (Fin n)) (sol.ret.win1 : Set (Fin n)) ∧
      (safetyGame A.toGameGraph { v | targetSafe v = true }).IsUniformlyWinning
        sol.ret.strat0 (sol.ret.win0 : Set (Fin n)) ∧
      (safetyGame A.toGameGraph { v | targetSafe v = true }).IsUniformlyWinning
        sol.ret.strat1 (sol.ret.win1 : Set (Fin n)) := by
  refine ⟨solveSafetyLinear A hnd targetSafe, solveSafetyLinear_time A hnd targetSafe, ?_⟩
  obtain ⟨_, _, hu, hd, h0, h1⟩ := solveSafetyLinear_correct A hnd targetSafe
  exact ⟨hu, hd, h0, h1⟩

end ExtractStrategies

end Papers.arxiv_2406_05245
