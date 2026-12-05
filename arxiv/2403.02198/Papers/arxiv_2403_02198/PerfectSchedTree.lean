module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Friedetzky, David C. Kutner, George B.
   Mertzios, Iain A. Stewart, Amitabh Trehan, "Payment Scheduling in the Interval Debt Model",
   arXiv:2403.02198, https://arxiv.org/abs/2403.02198, DOI:
   https://doi.org/10.1016/j.tcs.2024.115028. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02198.PerfectSchedTreeSound

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Theorem 4: NP-Completeness of Perfect Scheduling on Multiditrees

Formalizes **Theorem 4** (`thm:perfsched multiditree`, `tcs_idm.tex:1182-1343`, Figure 9):
`PerfectScheduling` in the AoN and PP variants is NP-complete even when restricted to multiditrees
of footprint diameter 6 with all debts equal to €1 and at most 6 debts between any pair of nodes.
Also derives the Section 3.2 corollaries for `BankruptcyMinimization` and `BailoutMinimization`
and provides a joint non-vacuity witness.
-/

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Theorem 4 Completeness -/

/-- Payment times for the 8 debts of variable gadget `i` under truth value `v = val i`. -/
private def thm4VarTimes (i : ℕ) (v : Bool) : List ℕ :=
  let tOut := if v then 10 * i + 1 else 10 * i + 6
  let tIn := if v then 10 * i + 4 else 10 * i + 9
  [10 * i + 1, 10 * i + 6, 10 * i + 4, 10 * i + 9, tOut, tIn, tOut, tIn]

/-- Index of the first satisfied literal in clause `c` under assignment `val` (or `0` fallback). -/
private def firstSatIdx (val : ℕ → Bool) : List (Literal ℕ) → ℕ
  | [] => 0
  | l :: ls => if l.eval val then 0 else firstSatIdx val ls + 1

private lemma firstSatIdx_spec {val : ℕ → Bool} {c : Clause ℕ} (h : c.eval val = true) :
    firstSatIdx val c < c.length ∧ (c[firstSatIdx val c]'(by
      induction c with
      | nil => simp [Clause.eval] at h
      | cons l ls ih =>
        unfold firstSatIdx; split_ifs with hl
        · simp
        · simp only [Clause.eval, List.any_cons, Bool.or_eq_true] at h
          have : ls.any (fun x => x.eval val) = true := by
            rcases h with h1 | h2
            · exact absurd h1 hl
            · exact h2
          have := ih this; simp; omega)).eval val = true := by
  induction c with
  | nil => simp [Clause.eval] at h
  | cons l ls ih =>
    unfold firstSatIdx
    split_ifs with hl
    · exact ⟨by simp, by simpa using hl⟩
    · simp only [Clause.eval, List.any_cons, Bool.or_eq_true] at h
      have hls : Clause.eval val ls = true := by
        rcases h with h1 | h2
        · exact absurd h1 hl
        · exact h2
      obtain ⟨h1, h2⟩ := ih hls
      exact ⟨by simp; omega, by simpa using h2⟩

/-- Payment times for `thm4ClauseDebts Φ j` given witness satisfied literal index `p*`. -/
private def thm4ClauseTimes (Φ : CNF3Reg) (j pStar : ℕ) : List ℕ :=
  let c := Φ.clauses.getD j []
  let sStar := thm4LitTime Φ j (c.getD pStar (0, true))
  let others := c.eraseIdx pStar
  [sStar, sStar + 1] ++
  (others.map fun l => thm4LitTime Φ j l) ++
  (others.map fun l => thm4LitTime Φ j l + 1) ++
  c.flatMap fun l =>
    let s := thm4LitTime Φ j l
    [s, s + 1, s, s + 1]

private lemma thm4ClauseTimes_length {Φ : CNF3Reg} {j pStar : ℕ}
    (hp : pStar < (Φ.clauses.getD j []).length) :
    (thm4ClauseTimes Φ j pStar).length = (thm4ClauseDebts Φ j).length := by
  dsimp only [thm4ClauseTimes, thm4ClauseDebts_eq]
  have hl : ((Φ.clauses.getD j []).eraseIdx pStar).length = (Φ.clauses.getD j []).length - 1 :=
    List.length_eraseIdx_of_lt hp
  have hf : ∀ (c : List (Literal ℕ)),
      (c.flatMap fun l => [thm4LitTime Φ j l, thm4LitTime Φ j l + 1,
        thm4LitTime Φ j l, thm4LitTime Φ j l + 1]).length =
      (c.flatMap fun l =>
        ([⟨1 + 3 * Φ.numVars + 4 * j, 1 + 3 * Φ.numVars + 4 * j + 1, 1,
            thm4LitTime Φ j l, thm4LitTime Φ j l⟩,
          ⟨1 + 3 * Φ.numVars + 4 * j + 1, 1 + 3 * Φ.numVars + 4 * j, 1,
            thm4LitTime Φ j l + 1, thm4LitTime Φ j l + 1⟩,
          ⟨1 + 3 * Φ.numVars + 4 * j + 2, 1 + 3 * Φ.numVars + 4 * j + 3, 1,
            thm4LitTime Φ j l, thm4LitTime Φ j l⟩,
          ⟨1 + 3 * Φ.numVars + 4 * j + 3, 1 + 3 * Φ.numVars + 4 * j + 2, 1,
            thm4LitTime Φ j l + 1, thm4LitTime Φ j l + 1⟩] : List Debt)).length := by
    intro c; induction c with
    | nil => simp
    | cons l ls ih => simp [ih]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_replicate, hl, hf]

/-- Completeness of Theorem 4: if `Φ` is satisfiable, then `thm4RedCore Φ` has a valid perfect
AoN schedule. -/
lemma thm4RedCore_complete {Φ : CNF3Reg} (hmem : Φ ∈ ThreeSatThreeReg) :
    thm4RedCore Φ ∈ PerfectScheduling .AoN := by
  rcases hmem with ⟨hΦ, val, hsat⟩
  set I := thm4RedCore Φ
  set n := Φ.numVars
  set m := Φ.clauses.length
  set T := 10 * n
  have hwf : I.IsWellFormed := thm4RedCore_isWellFormed hΦ
  have hlife : I.lifetime = T := thm4RedCore_lifetime hΦ
  have hrest := thm4RedCore_restriction hΦ
  -- Per-clause chosen satisfied literal index.
  let pStar : ℕ → ℕ := fun j => firstSatIdx val (Φ.clauses.getD j [])
  have hpStar_spec : ∀ j (hj : j < m),
      pStar j < (Φ.clauses.getD j []).length ∧
      ((Φ.clauses.getD j []).getD (pStar j) (0, true)).eval val = true := by
    intro j hj
    have hce : Clause.eval val (Φ.clauses.getD j []) = true := by
      rw [List.getD_eq_getElem _ _ hj]
      rw [CNF.eval_eq_true_iff] at hsat
      exact hsat _ (List.getElem_mem hj)
    obtain ⟨h1, h2⟩ := firstSatIdx_spec hce
    refine ⟨h1, ?_⟩
    rw [List.getD_eq_getElem _ _ h1]
    exact h2
  -- Build parallel timestamp list `times : List ℕ` aligned 1-to-1 with `I.debts`.
  let varPairs : List (Debt × ℕ) :=
    (List.range n).flatMap fun i => (thm4VarDebts i).zip (thm4VarTimes i (val i))
  let clPairs : List (Debt × ℕ) :=
    (List.range m).flatMap fun j => (thm4ClauseDebts Φ j).zip (thm4ClauseTimes Φ j (pStar j))
  let allPairs : List (Debt × ℕ) := varPairs ++ clPairs
  have hall_fst : allPairs.map Prod.fst = I.debts := by
    have hzip_fst : ∀ {α β : Type} (l1 : List α) (l2 : List β), l1.length = l2.length →
        (l1.zip l2).map Prod.fst = l1 := by
      intro α β l1; induction l1 with
      | nil => intro l2 h; cases l2 <;> simp at h ⊢
      | cons a as ih =>
        intro l2 h; cases l2 with
        | nil => simp at h
        | cons b bs => simp [ih bs (by simp at h; omega)]
    have hflat_map : ∀ {α β γ : Type} (L : List α) (g : α → List β) (f : β → γ),
        (L.flatMap g).map f = L.flatMap (fun x => (g x).map f) := by
      intro α β γ L g f; induction L with
      | nil => simp
      | cons a as ih => simp [List.map_append, ih]
    simp only [allPairs, varPairs, clPairs, I, thm4RedCore_eq, List.map_append, hflat_map]
    apply congrArg₂ (· ++ ·)
    · apply List.flatMap_congr; intro i _
      have hlen : (thm4VarDebts i).length = (thm4VarTimes i (val i)).length := by
        dsimp only [thm4VarDebts_eq, thm4VarTimes]; cases val i <;> simp
      exact hzip_fst _ _ hlen
    · apply List.flatMap_congr; intro j hj
      have hj' := List.mem_range.mp hj
      exact hzip_fst _ _ (thm4ClauseTimes_length (hpStar_spec j hj').1).symm
  have hall_len : allPairs.length = I.debts.length := by
    rw [← hall_fst, List.length_map]
  -- Every pair `(d, τ) ∈ allPairs` satisfies `d.start ≤ τ ∧ τ ≤ d.deadline` (and `1 ≤ τ ≤ T`)!
  have hall_in_win : ∀ p ∈ allPairs, p.1.start ≤ p.2 ∧ p.2 ≤ p.1.deadline ∧ 1 ≤ p.2 ∧ p.2 ≤ T := by
    intro p hp
    simp only [allPairs, varPairs, clPairs, List.mem_append, List.mem_flatMap, List.mem_range] at hp
    rcases hp with ⟨i, hi, hvp⟩ | ⟨j, hj, hcp⟩
    · dsimp only [thm4VarDebts_eq, thm4VarTimes] at hvp
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
        or_false] at hvp
      rcases hvp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only; cases val i <;> simp <;> omega)
    · have hpj := (hpStar_spec j hj).1
      set c := Φ.clauses.getD j []
      have hcj_eq : c = Φ.clauses[j] := List.getD_eq_getElem _ _ hj
      have hrep_zip : ∀ (d0 : Debt) (ts : List ℕ),
          (List.replicate ts.length d0).zip ts = ts.map (fun τ => (d0, τ)) := by
        intro d0 ts; induction ts with
        | nil => simp
        | cons t ts ih => simp [List.replicate_succ, ih]
      have hzip_app : ∀ {α β : Type} (a1 a2 : List α) (b1 b2 : List β),
          a1.length = b1.length → (a1 ++ a2).zip (b1 ++ b2) = a1.zip b1 ++ a2.zip b2 := by
        intro α β a1; induction a1 with
        | nil => intro a2 b1 b2 h; cases b1 <;> simp at h ⊢
        | cons x xs ih =>
          intro a2 b1 b2 h; cases b1 with
          | nil => simp at h
          | cons y ys => simp [ih a2 ys b2 (by simp at h; omega)]
      have hl_er : (c.eraseIdx (pStar j)).length = c.length - 1 :=
        List.length_eraseIdx_of_lt hpj
      have hzip_cl : (thm4ClauseDebts Φ j).zip (thm4ClauseTimes Φ j (pStar j)) =
          [(⟨0, 1 + 3 * n + 4 * j + 2, 1, 1, T⟩, thm4LitTime Φ j (c.getD (pStar j) (0, true))),
           (⟨1 + 3 * n + 4 * j + 2, 0, 1, 1, T⟩,
             thm4LitTime Φ j (c.getD (pStar j) (0, true)) + 1)] ++
          ((c.eraseIdx (pStar j)).map fun l =>
            (⟨1 + 3 * n + 4 * j + 1, 1 + 3 * n + 4 * j + 2, 1, 1, T⟩, thm4LitTime Φ j l)) ++
          ((c.eraseIdx (pStar j)).map fun l =>
            (⟨1 + 3 * n + 4 * j + 2, 1 + 3 * n + 4 * j + 1, 1, 1, T⟩, thm4LitTime Φ j l + 1)) ++
          (c.flatMap fun l =>
            let s := thm4LitTime Φ j l
            [(⟨1 + 3 * n + 4 * j, 1 + 3 * n + 4 * j + 1, 1, s, s⟩, s),
             (⟨1 + 3 * n + 4 * j + 1, 1 + 3 * n + 4 * j, 1, s + 1, s + 1⟩, s + 1),
             (⟨1 + 3 * n + 4 * j + 2, 1 + 3 * n + 4 * j + 3, 1, s, s⟩, s),
             (⟨1 + 3 * n + 4 * j + 3, 1 + 3 * n + 4 * j + 2, 1, s + 1, s + 1⟩, s + 1)]) := by
        dsimp only [thm4ClauseDebts_eq, thm4ClauseTimes]
        rw [hzip_app _ _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil,
            List.length_replicate, List.length_map]; rw [← hl_er]),
          hzip_app _ _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil,
            List.length_replicate, List.length_map]; rw [← hl_er]),
          hzip_app _ _ _ _ (by simp)]
        have hfl_zip : ∀ (ls : List (Literal ℕ)),
            (ls.flatMap fun l =>
              let s := thm4LitTime Φ j l
              ([⟨1 + 3 * n + 4 * j, 1 + 3 * n + 4 * j + 1, 1, s, s⟩,
                ⟨1 + 3 * n + 4 * j + 1, 1 + 3 * n + 4 * j, 1, s + 1, s + 1⟩,
                ⟨1 + 3 * n + 4 * j + 2, 1 + 3 * n + 4 * j + 3, 1, s, s⟩,
                ⟨1 + 3 * n + 4 * j + 3, 1 + 3 * n + 4 * j + 2, 1, s + 1, s + 1⟩] : List Debt)).zip
            (ls.flatMap fun l =>
              let s := thm4LitTime Φ j l
              [s, s + 1, s, s + 1]) =
            ls.flatMap fun l =>
              let s := thm4LitTime Φ j l
              [(⟨1 + 3 * n + 4 * j, 1 + 3 * n + 4 * j + 1, 1, s, s⟩, s),
               (⟨1 + 3 * n + 4 * j + 1, 1 + 3 * n + 4 * j, 1, s + 1, s + 1⟩, s + 1),
               (⟨1 + 3 * n + 4 * j + 2, 1 + 3 * n + 4 * j + 3, 1, s, s⟩, s),
               (⟨1 + 3 * n + 4 * j + 3, 1 + 3 * n + 4 * j + 2, 1, s + 1, s + 1⟩, s + 1)] := by
          intro ls; induction ls with
          | nil => simp
          | cons l ls ih =>
            simp only [List.flatMap_cons]
            rw [hzip_app _ _ _ _ (by simp), ih]; rfl
        rw [hfl_zip]
        have hrep1 : (List.replicate (c.length - 1)
            (⟨1 + 3 * n + 4 * j + 1, 1 + 3 * n + 4 * j + 2, 1, 1, T⟩ : Debt)).zip
            ((c.eraseIdx (pStar j)).map fun l => thm4LitTime Φ j l) =
            (c.eraseIdx (pStar j)).map fun l =>
              (⟨1 + 3 * n + 4 * j + 1, 1 + 3 * n + 4 * j + 2, 1, 1, T⟩, thm4LitTime Φ j l) := by
          rw [← hl_er, ← List.length_map (f := fun l => thm4LitTime Φ j l), hrep_zip, List.map_map]
          rfl
        have hrep2 : (List.replicate (c.length - 1)
            (⟨1 + 3 * n + 4 * j + 2, 1 + 3 * n + 4 * j + 1, 1, 1, T⟩ : Debt)).zip
            ((c.eraseIdx (pStar j)).map fun l => thm4LitTime Φ j l + 1) =
            (c.eraseIdx (pStar j)).map fun l =>
              (⟨1 + 3 * n + 4 * j + 2, 1 + 3 * n + 4 * j + 1, 1, 1, T⟩, thm4LitTime Φ j l + 1) := by
          rw [← hl_er, ← List.length_map (f := fun l => thm4LitTime Φ j l + 1), hrep_zip,
            List.map_map]
          rfl
        dsimp only [n, T, c] at hrep1 hrep2 ⊢
        rw [hrep1, hrep2]; rfl
      rw [hzip_cl] at hcp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_flatMap] at hcp
      rcases hcp with (((rfl | rfl) | ⟨l, hl, rfl⟩) | ⟨l, hl, rfl⟩) | ⟨l, hl, hld⟩
      · have hlm : c.getD (pStar j) (0, true) ∈ Φ.clauses[j] := by
          rw [List.getD_eq_getElem _ _ hpj, ← hcj_eq]; exact List.getElem_mem hpj
        have htb := thm4LitTime_bounds hΦ hj hlm
        dsimp only; omega
      · have hlm : c.getD (pStar j) (0, true) ∈ Φ.clauses[j] := by
          rw [List.getD_eq_getElem _ _ hpj, ← hcj_eq]; exact List.getElem_mem hpj
        have htb := thm4LitTime_bounds hΦ hj hlm
        dsimp only; omega
      · have hlm : l ∈ Φ.clauses[j] := by rw [← hcj_eq]; exact List.mem_of_mem_eraseIdx hl
        have htb := thm4LitTime_bounds hΦ hj hlm
        dsimp only; omega
      · have hlm : l ∈ Φ.clauses[j] := by rw [← hcj_eq]; exact List.mem_of_mem_eraseIdx hl
        have htb := thm4LitTime_bounds hΦ hj hlm
        dsimp only; omega
      · have hlm : l ∈ Φ.clauses[j] := by rw [← hcj_eq]; exact hl
        have htb := thm4LitTime_bounds hΦ hj hlm
        rcases hld with rfl | rfl | rfl | rfl <;> (dsimp only; omega)
  -- Define `σ e t := if t = (allPairs.getD e (⟨0,0,1,1,1⟩, 1)).2 then 1 else 0`.
  let τOf : ℕ → ℕ := fun e => (allPairs.getD e (⟨0, 0, 1, 1, 1⟩, 1)).2
  let σ : Schedule := fun e t => if t = τOf e then (1 : ℚ) else 0
  have hpair_get : ∀ e : Fin I.debts.length,
      (allPairs[e.1]'(by omega)).1 = I.debts[e] := by
    intro e
    have h1 : (allPairs.map Prod.fst)[e.1]'(by rw [List.length_map]; omega) = I.debts[e] := by
      simp [hall_fst]
    simpa [List.getElem_map] using h1
  have hτ_spec : ∀ e : Fin I.debts.length,
      I.debts[e].start ≤ τOf e.1 ∧ τOf e.1 ≤ I.debts[e].deadline ∧ 1 ≤ τOf e.1 ∧ τOf e.1 ≤ T := by
    intro e
    have hmem : allPairs[e.1]'(by omega) ∈ allPairs := List.getElem_mem (by omega)
    have hw := hall_in_win _ hmem
    have h1 := hpair_get e
    have h2 : τOf e.1 = (allPairs[e.1]'(by omega)).2 := by
      dsimp only [τOf]; rw [List.getD_eq_getElem _ _ (by omega)]
    rw [h2, ← h1]; exact hw
  have hpaidBy_eq : ∀ (e : Fin I.debts.length) (t : ℕ),
      IDMInstance.paidBy σ e.1 t = if τOf e.1 ≤ t then (1 : ℚ) else 0 := by
    intro e t
    have h1 := (hτ_spec e).2.2.1
    dsimp only [IDMInstance.paidBy_eq]
    by_cases hle : τOf e.1 ≤ t
    · simp only [hle, ↓reduceIte]
      rw [Finset.sum_eq_single (τOf e.1)]
      · simp [σ]
      · intro τ _ hne; simp [σ, hne]
      · intro hnm; exfalso; apply hnm; exact Finset.mem_Icc.mpr ⟨h1, hle⟩
    · simp only [hle, ↓reduceIte]
      apply Finset.sum_eq_zero; intro τ hτ
      have := (Finset.mem_Icc.mp hτ).2
      simp [σ, show τ ≠ τOf e.1 by omega]
  -- Now prove `I.IsValidSchedule .AoN σ` and `∀ e t, ¬ I.IsOverdue σ e t`!
  refine ⟨hwf, σ, ⟨fun e t _ _ => by
      have hunit := hrest.2.2.1 _ (List.getElem_mem e.2)
      dsimp only [σ]; split_ifs
      · right; rw [Fin.getElem_fin, hunit, Nat.cast_one]
      · left; rfl,
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- Non-negative cash at every vertex `v < I.numNodes` and time `t ≤ I.lifetime`!
    intro v hv t ht
    rw [hlife] at ht
    change 0 ≤ I.cash σ v t
    rw [cash_eq_init_add_cumIn_sub_cumOut]
    -- Rewrite net cumulative flow as a list sum over `allPairs`!
    let net : Debt × ℕ → ℚ := fun p =>
      (if p.1.creditor = v ∧ p.2 ≤ t then (1 : ℚ) else 0) -
      (if p.1.debtor = v ∧ p.2 ≤ t then (1 : ℚ) else 0)
    have hnet_eq : (∑ e : Fin I.debts.length,
          if I.debts[e].creditor = v then IDMInstance.paidBy σ e.1 t else 0) -
        (∑ e : Fin I.debts.length,
          if I.debts[e].debtor = v then IDMInstance.paidBy σ e.1 t else 0) =
        (allPairs.map net).sum := by
      rw [← Finset.sum_sub_distrib]
      have h1 : ∀ (L : List (Debt × ℕ)), (∑ e : Fin L.length, net L[e]) = (L.map net).sum := by
        intro L
        rw [Fin.sum_univ_def, show (fun e : Fin L.length => net L[e]) =
          net ∘ (fun e : Fin L.length => L[e.1]'e.2) from rfl, ← List.map_map,
          List.map_getElem_finRange]
      rw [← h1 allPairs]
      refine Finset.sum_bij (fun e _ => ⟨e.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (congrArg (Fin.val (n := allPairs.length)) h))
        (fun e _ => ⟨⟨e.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun e _ => ?_)
      have hp1 := hpair_get e
      have hτ : τOf e.1 = (allPairs[e.1]'(by omega)).2 := by
        dsimp only [τOf]; rw [List.getD_eq_getElem _ _ (by omega)]
      rw [hpaidBy_eq e t, hτ]
      dsimp only [net]
      simp only [Fin.getElem_fin] at hp1 ⊢
      simp only [hp1]
      by_cases hcr : I.debts[e.1].creditor = v <;> by_cases hdb : I.debts[e.1].debtor = v <;>
        by_cases hle : (allPairs[e.1]'(by omega)).2 ≤ t <;> simp [hcr, hdb, hle]
    rw [add_sub_assoc, hnet_eq]
    have hzip_cl_fn : ∀ j < m,
        (((thm4ClauseDebts Φ j).zip (thm4ClauseTimes Φ j (pStar j))).map net).sum =
        let c := Φ.clauses.getD j []
        let sStar := thm4LitTime Φ j (c.getD (pStar j) (0, true))
        let b := 1 + 3 * n + 4 * j
        net (⟨0, b + 2, 1, 1, T⟩, sStar) + net (⟨b + 2, 0, 1, 1, T⟩, sStar + 1) +
        ((c.eraseIdx (pStar j)).map fun l =>
          net (⟨b + 1, b + 2, 1, 1, T⟩, thm4LitTime Φ j l)).sum +
        ((c.eraseIdx (pStar j)).map fun l =>
          net (⟨b + 2, b + 1, 1, 1, T⟩, thm4LitTime Φ j l + 1)).sum +
        (c.map fun l =>
          let s := thm4LitTime Φ j l
          net (⟨b, b + 1, 1, s, s⟩, s) + net (⟨b + 1, b, 1, s + 1, s + 1⟩, s + 1) +
          net (⟨b + 2, b + 3, 1, s, s⟩, s) + net (⟨b + 3, b + 2, 1, s + 1, s + 1⟩, s + 1)).sum := by
      intro j hj
      have hpj := (hpStar_spec j hj).1
      set c := Φ.clauses.getD j []
      have hrep_zip : ∀ (d0 : Debt) (ts : List ℕ),
          (List.replicate ts.length d0).zip ts = ts.map (fun τ => (d0, τ)) := by
        intro d0 ts; induction ts with
        | nil => simp
        | cons τ ts ih => simp [List.replicate_succ, ih]
      have hzip_app : ∀ {α β : Type} (a1 a2 : List α) (b1 b2 : List β),
          a1.length = b1.length → (a1 ++ a2).zip (b1 ++ b2) = a1.zip b1 ++ a2.zip b2 := by
        intro α β a1; induction a1 with
        | nil => intro a2 b1 b2 h; cases b1 <;> simp at h ⊢
        | cons x xs ih =>
          intro a2 b1 b2 h; cases b1 with
          | nil => simp at h
          | cons y ys => simp [ih a2 ys b2 (by simp at h; omega)]
      have hl_er : (c.eraseIdx (pStar j)).length = c.length - 1 :=
        List.length_eraseIdx_of_lt hpj
      dsimp only [thm4ClauseDebts_eq, thm4ClauseTimes]
      rw [hzip_app _ _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil,
          List.length_replicate, List.length_map]; rw [← hl_er]),
        hzip_app _ _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil,
          List.length_replicate, List.length_map]; rw [← hl_er]),
        hzip_app _ _ _ _ (by simp)]
      have hfl_zip : ∀ (ls : List (Literal ℕ)),
          (((ls.flatMap fun l =>
            let s := thm4LitTime Φ j l
            ([⟨1 + 3 * n + 4 * j, 1 + 3 * n + 4 * j + 1, 1, s, s⟩,
              ⟨1 + 3 * n + 4 * j + 1, 1 + 3 * n + 4 * j, 1, s + 1, s + 1⟩,
              ⟨1 + 3 * n + 4 * j + 2, 1 + 3 * n + 4 * j + 3, 1, s, s⟩,
              ⟨1 + 3 * n + 4 * j + 3, 1 + 3 * n + 4 * j + 2, 1, s + 1, s + 1⟩] : List Debt)).zip
          (ls.flatMap fun l =>
            let s := thm4LitTime Φ j l
            [s, s + 1, s, s + 1])).map net).sum =
          (ls.map fun l =>
            let s := thm4LitTime Φ j l
            net (⟨1 + 3 * n + 4 * j, 1 + 3 * n + 4 * j + 1, 1, s, s⟩, s) +
            net (⟨1 + 3 * n + 4 * j + 1, 1 + 3 * n + 4 * j, 1, s + 1, s + 1⟩, s + 1) +
            net (⟨1 + 3 * n + 4 * j + 2, 1 + 3 * n + 4 * j + 3, 1, s, s⟩, s) +
            net (⟨1 + 3 * n + 4 * j + 3, 1 + 3 * n + 4 * j + 2, 1, s + 1, s + 1⟩, s + 1)).sum := by
        intro ls; induction ls with
        | nil => simp
        | cons l ls ih =>
          simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
          rw [hzip_app _ _ _ _ (by simp), List.map_append, List.sum_append, ih]
          simp [List.zip_cons_cons]; ring
      rw [List.map_append, List.sum_append, List.map_append, List.sum_append,
        List.map_append, List.sum_append, hfl_zip]
      have hrep1 : (((List.replicate (c.length - 1)
          (⟨1 + 3 * n + 4 * j + 1, 1 + 3 * n + 4 * j + 2, 1, 1, T⟩ : Debt)).zip
          ((c.eraseIdx (pStar j)).map fun l => thm4LitTime Φ j l)).map net).sum =
          ((c.eraseIdx (pStar j)).map fun l =>
            net (⟨1 + 3 * n + 4 * j + 1, 1 + 3 * n + 4 * j + 2, 1, 1, T⟩,
              thm4LitTime Φ j l)).sum := by
        rw [← hl_er, ← List.length_map (f := fun l => thm4LitTime Φ j l), hrep_zip, List.map_map,
          List.map_map]; rfl
      have hrep2 : (((List.replicate (c.length - 1)
          (⟨1 + 3 * n + 4 * j + 2, 1 + 3 * n + 4 * j + 1, 1, 1, T⟩ : Debt)).zip
          ((c.eraseIdx (pStar j)).map fun l => thm4LitTime Φ j l + 1)).map net).sum =
          ((c.eraseIdx (pStar j)).map fun l =>
            net (⟨1 + 3 * n + 4 * j + 2, 1 + 3 * n + 4 * j + 1, 1, 1, T⟩,
              thm4LitTime Φ j l + 1)).sum := by
        rw [← hl_er, ← List.length_map (f := fun l => thm4LitTime Φ j l + 1), hrep_zip,
          List.map_map, List.map_map]; rfl
      dsimp only [n, T, c] at hrep1 hrep2 ⊢
      rw [hrep1, hrep2]
      simp [List.zip_cons_cons]
    have hflat_Q : ∀ {α : Type} (L : List α) (g : α → List (Debt × ℕ)),
        ((L.flatMap g).map net).sum = (L.map fun x => ((g x).map net).sum).sum := by
      intro α L g; induction L with
      | nil => simp
      | cons a as ih => simp [List.map_append, List.sum_append, ih]
    simp only [allPairs, varPairs, clPairs, List.map_append, List.sum_append, hflat_Q]
    -- Case split on vertex `v`: root `0`, variable gadget `1..3n`, or clause gadget `1+3n..`.
    by_cases hv0 : v = 0
    · subst hv0
      have ha0 : I.initAsset 0 = 0 := by rw [thm4RedCore_initAsset]; simp
      rw [ha0, Nat.cast_zero, zero_add]
      -- Each variable `i` contributes `L_i = 1` on its active window and `0` outside.
      have hv_term : ∀ i < n,
          (((thm4VarDebts i).zip (thm4VarTimes i (val i))).map net).sum =
          let tOut := if val i then 10 * i + 1 else 10 * i + 6
          let tIn := if val i then 10 * i + 4 else 10 * i + 9
          if tOut ≤ t ∧ t < tIn then (1 : ℚ) else 0 := by
        intro i hi
        dsimp only [thm4VarDebts_eq, thm4VarTimes]
        simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, net,
          show 1 + 3 * i ≠ 0 by omega, show 1 + 3 * i + 1 ≠ 0 by omega,
          show 1 + 3 * i + 2 ≠ 0 by omega, true_and, false_and, ↓reduceIte]
        cases val i <;>
          simp only [sub_self, Bool.false_eq_true, ↓reduceIte, Order.add_one_le_iff,
            sub_zero, zero_sub, add_zero, zero_add] <;>
          split_ifs <;> first | (norm_num; done) | omega
      -- Each clause `j` contributes `-1` iff `t = sStar j`, else `0`!
      have hc_term : ∀ j < m,
          (((thm4ClauseDebts Φ j).zip (thm4ClauseTimes Φ j (pStar j))).map net).sum =
          -(if thm4LitTime Φ j ((Φ.clauses.getD j []).getD (pStar j) (0, true)) = t
            then (1 : ℚ) else 0) := by
        intro j hj
        rw [hzip_cl_fn j hj]
        have hzero_list : ∀ {α : Type} (L : List α) (g : α → ℚ),
            (∀ x ∈ L, g x = 0) → (L.map g).sum = 0 := fun L g hg =>
          List.sum_eq_zero fun y hy => by
            rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
            exact hg x hx
        have h1 : (((Φ.clauses.getD j []).eraseIdx (pStar j)).map fun l =>
            net (⟨1 + 3 * n + 4 * j + 1, 1 + 3 * n + 4 * j + 2, 1, 1, T⟩,
              thm4LitTime Φ j l)).sum = 0 :=
          hzero_list _ _ fun l _ => by
            dsimp only [net]
            simp only [show 1 + 3 * n + 4 * j + 1 ≠ 0 by omega,
              show 1 + 3 * n + 4 * j + 2 ≠ 0 by omega, false_and, ↓reduceIte, sub_self]
        have h2 : (((Φ.clauses.getD j []).eraseIdx (pStar j)).map fun l =>
            net (⟨1 + 3 * n + 4 * j + 2, 1 + 3 * n + 4 * j + 1, 1, 1, T⟩,
              thm4LitTime Φ j l + 1)).sum = 0 :=
          hzero_list _ _ fun l _ => by
            dsimp only [net]
            simp only [show 1 + 3 * n + 4 * j + 1 ≠ 0 by omega,
              show 1 + 3 * n + 4 * j + 2 ≠ 0 by omega, false_and, ↓reduceIte, sub_self]
        have h3 : ((Φ.clauses.getD j []).map fun l =>
            let s := thm4LitTime Φ j l
            net (⟨1 + 3 * n + 4 * j, 1 + 3 * n + 4 * j + 1, 1, s, s⟩, s) +
            net (⟨1 + 3 * n + 4 * j + 1, 1 + 3 * n + 4 * j, 1, s + 1, s + 1⟩, s + 1) +
            net (⟨1 + 3 * n + 4 * j + 2, 1 + 3 * n + 4 * j + 3, 1, s, s⟩, s) +
            net (⟨1 + 3 * n + 4 * j + 3, 1 + 3 * n + 4 * j + 2, 1, s + 1, s + 1⟩, s + 1)).sum = 0 :=
          hzero_list _ _ fun l _ => by
            dsimp only [net]
            simp only [show 1 + 3 * n + 4 * j ≠ 0 by omega,
              show 1 + 3 * n + 4 * j + 1 ≠ 0 by omega,
              show 1 + 3 * n + 4 * j + 2 ≠ 0 by omega,
              show 1 + 3 * n + 4 * j + 3 ≠ 0 by omega, false_and, ↓reduceIte, sub_self, add_zero]
        dsimp only
        rw [h1, h2, h3, add_zero, add_zero, add_zero]
        dsimp only [net]
        simp only [show 1 + 3 * n + 4 * j + 2 ≠ 0 by omega, true_and, false_and, ↓reduceIte]
        split_ifs <;> first | (norm_num; done) | omega
      rw [list_sum_range_eq_fin_Q, list_sum_range_eq_fin_Q]
      have hsum1 : (∑ i : Fin n,
        (((thm4VarDebts i.1).zip (thm4VarTimes i.1 (val i.1))).map net).sum) =
          ∑ i : Fin n,
            (if (if val i.1 then 10 * i.1 + 1 else 10 * i.1 + 6) ≤ t ∧
                t < (if val i.1 then 10 * i.1 + 4 else 10 * i.1 + 9) then (1 : ℚ) else 0) :=
        Finset.sum_congr rfl fun i _ => hv_term i.1 i.2
      have hsum2 : (∑ j : Fin m,
            (((thm4ClauseDebts Φ j.1).zip (thm4ClauseTimes Φ j.1 (pStar j.1))).map net).sum) =
          ∑ j : Fin m, -(if thm4LitTime Φ j.1 ((Φ.clauses.getD j.1 []).getD (pStar j.1) (0, true)) =
            t
            then (1 : ℚ) else 0) :=
        Finset.sum_congr rfl fun j _ => hc_term j.1 j.2
      rw [hsum1, hsum2]
      by_cases hex : ∃ j : Fin m,
          thm4LitTime Φ j.1 ((Φ.clauses.getD j.1 []).getD (pStar j.1) (0, true)) = t
      · obtain ⟨j0, hj0⟩ := hex
        have hcl_sum : (∑ j : Fin m,
            -(if thm4LitTime Φ j.1 ((Φ.clauses.getD j.1 []).getD (pStar j.1) (0, true)) = t
              then (1 : ℚ) else 0)) = -1 := by
          rw [Finset.sum_eq_single j0]
          · simp only [hj0, ↓reduceIte]
          · intro j _ hne
            have hjne : j.1 ≠ j0.1 := fun h => hne (Fin.ext h)
            have h1 := (hpStar_spec j.1 j.2).1
            have h2 := (hpStar_spec j0.1 j0.2).1
            have hl1 : (Φ.clauses.getD j.1 []).getD (pStar j.1) (0, true) ∈ Φ.clauses[j.1] := by
              rw [List.getD_eq_getElem _ _ h1, ← List.getD_eq_getElem _ [] j.2]
              exact List.getElem_mem h1
            have hl2 : (Φ.clauses.getD j0.1 []).getD (pStar j0.1) (0, true) ∈ Φ.clauses[j0.1] := by
              rw [List.getD_eq_getElem _ _ h2, ← List.getD_eq_getElem _ [] j0.2]
              exact List.getElem_mem h2
            have hsep := thm4LitTime_sep hΦ j.2 j0.2 hl1 hl2 (Or.inl hjne)
            have hne_t :
                thm4LitTime Φ j.1 ((Φ.clauses.getD j.1 []).getD (pStar j.1) (0, true)) ≠ t := by
              omega
            simp only [hne_t, ↓reduceIte, neg_zero]
          · intro hnm; exact absurd (Finset.mem_univ _) hnm
        set l0 := (Φ.clauses.getD j0.1 []).getD (pStar j0.1) (0, true)
        have h1 := (hpStar_spec j0.1 j0.2).1
        have hsat0 := (hpStar_spec j0.1 j0.2).2
        have hl0_mem : l0 ∈ Φ.clauses[j0.1] := by
          dsimp only [l0]; rw [List.getD_eq_getElem _ _ h1, ← List.getD_eq_getElem _ [] j0.2]
          exact List.getElem_mem h1
        have hi0 : l0.1 < n := (hΦ.2.2.1 _ (List.getElem_mem j0.2)).2.2 l0 hl0_mem
        have hocc0 := occBefore_le_one hΦ j0.2 hl0_mem
        have hvar_ge : (1 : ℚ) ≤ ∑ i : Fin n,
            (if (if val i.1 then 10 * i.1 + 1 else 10 * i.1 + 6) ≤ t ∧
                t < (if val i.1 then 10 * i.1 + 4 else 10 * i.1 + 9) then (1 : ℚ) else 0) := by
          have h1' : (1 : ℚ) =
              (if (if val l0.1 then 10 * l0.1 + 1 else 10 * l0.1 + 6) ≤ t ∧
                  t < (if val l0.1 then 10 * l0.1 + 4 else 10 * l0.1 + 9) then (1 : ℚ) else 0) := by
            have hval_eq : val l0.1 = l0.2 := by
              have hs' : Literal.eval val l0 = true := hsat0
              unfold Literal.eval at hs'
              simpa using hs'.symm
            rw [← hj0]; dsimp only [thm4LitTime_eq]
            rw [hval_eq]
            by_cases hpol : l0.2 = true
            · simp only [hpol, ↓reduceIte]
              symm; exact ite_eq_left_iff.mpr (fun h => absurd (by omega) h)
            · have hf : l0.2 = false := Bool.eq_false_iff.mpr hpol
              simp only [hf, Bool.false_eq_true, ↓reduceIte]
              symm; exact ite_eq_left_iff.mpr (fun h => absurd (by omega) h)
          let fvar : Fin n → ℚ := fun i =>
            if (if val i.1 then 10 * i.1 + 1 else 10 * i.1 + 6) ≤ t ∧
               t < (if val i.1 then 10 * i.1 + 4 else 10 * i.1 + 9) then (1 : ℚ) else 0
          have hstep : fvar ⟨l0.1, hi0⟩ ≤ ∑ i : Fin n, fvar i :=
            Finset.single_le_sum (f := fvar)
              (fun i _ => by dsimp only [fvar]; split_ifs <;> norm_num)
              (Finset.mem_univ (⟨l0.1, hi0⟩ : Fin n))
          exact le_trans (le_of_eq h1') hstep
        rw [hcl_sum]; linarith
      · push Not at hex
        have hcl_sum : (∑ j : Fin m,
            -(if thm4LitTime Φ j.1 ((Φ.clauses.getD j.1 []).getD (pStar j.1) (0, true)) = t
              then (1 : ℚ) else 0)) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp only [hex j, ↓reduceIte, neg_zero]
        have hvar_nn : 0 ≤ ∑ i : Fin n,
            (if (if val i.1 then 10 * i.1 + 1 else 10 * i.1 + 6) ≤ t ∧
                t < (if val i.1 then 10 * i.1 + 4 else 10 * i.1 + 9) then (1 : ℚ) else 0) :=
          Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
        rw [hcl_sum]; linarith
    · by_cases hv1 : v < 1 + 3 * n
      · -- Variable gadget node `v = 1 + 3 * i0 + r0` (`r0 ∈ {0, 1, 2}`).
        set i0 := (v - 1) / 3
        set r0 := (v - 1) % 3
        have hi0 : i0 < n := by omega
        have hr0 : r0 < 3 := by omega
        have hv_eq : v = 1 + 3 * i0 + r0 := by omega
        have hcl0 : ((List.range m).map fun j =>
            (((thm4ClauseDebts Φ j).zip (thm4ClauseTimes Φ j (pStar j))).map net).sum).sum = 0 := by
          apply List.sum_eq_zero; intro x hx; rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
          have hj' := List.mem_range.mp hj
          rw [hzip_cl_fn j hj']
          have h0 : ∀ {α : Type} (L : List α) (g : α → ℚ),
              (∀ y ∈ L, g y = 0) → (L.map g).sum = 0 := fun L g hg =>
            List.sum_eq_zero fun z hz => by
              rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩; exact hg y hy
          have ha : (((Φ.clauses.getD j []).eraseIdx (pStar j)).map fun l =>
              net (⟨1 + 3 * n + 4 * j + 1, 1 + 3 * n + 4 * j + 2, 1, 1, T⟩,
                thm4LitTime Φ j l)).sum = 0 := h0 _ _ fun l _ => by
            dsimp only [net]
            simp only [show 1 + 3 * n + 4 * j + 1 ≠ v by omega,
              show 1 + 3 * n + 4 * j + 2 ≠ v by omega, false_and, ↓reduceIte, sub_self]
          have hb : (((Φ.clauses.getD j []).eraseIdx (pStar j)).map fun l =>
              net (⟨1 + 3 * n + 4 * j + 2, 1 + 3 * n + 4 * j + 1, 1, 1, T⟩,
                thm4LitTime Φ j l + 1)).sum = 0 := h0 _ _ fun l _ => by
            dsimp only [net]
            simp only [show 1 + 3 * n + 4 * j + 1 ≠ v by omega,
              show 1 + 3 * n + 4 * j + 2 ≠ v by omega, false_and, ↓reduceIte, sub_self]
          have hc : ((Φ.clauses.getD j []).map fun l =>
              let s := thm4LitTime Φ j l
              net (⟨1 + 3 * n + 4 * j, 1 + 3 * n + 4 * j + 1, 1, s, s⟩, s) +
              net (⟨1 + 3 * n + 4 * j + 1, 1 + 3 * n + 4 * j, 1, s + 1, s + 1⟩, s + 1) +
              net (⟨1 + 3 * n + 4 * j + 2, 1 + 3 * n + 4 * j + 3, 1, s, s⟩, s) +
              net (⟨1 + 3 * n + 4 * j + 3, 1 + 3 * n + 4 * j + 2, 1, s + 1, s + 1⟩,
                s + 1)).sum = 0 := h0 _ _ fun l _ => by
            dsimp only [net]
            simp only [show 1 + 3 * n + 4 * j ≠ v by omega,
              show 1 + 3 * n + 4 * j + 1 ≠ v by omega,
              show 1 + 3 * n + 4 * j + 2 ≠ v by omega,
              show 1 + 3 * n + 4 * j + 3 ≠ v by omega, false_and, ↓reduceIte, sub_self, add_zero]
          dsimp only
          rw [ha, hb, hc, add_zero, add_zero, add_zero]
          dsimp only [net]
          simp only [show 1 + 3 * n + 4 * j + 2 ≠ v by omega,
            show (0 : ℕ) ≠ v by omega, false_and, ↓reduceIte, sub_self, add_zero]
        rw [hcl0, add_zero, list_sum_range_eq_fin_Q, Finset.sum_eq_single ⟨i0, hi0⟩]
        · have hinit : I.initAsset v = if r0 = 0 then 1 else 0 := by
            rw [thm4RedCore_initAsset]; split_ifs <;> omega
          rw [hinit]
          dsimp only [thm4VarDebts_eq, thm4VarTimes]
          simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, net, hv_eq]
          interval_cases r0
          · cases val i0 <;> (
              simp only [↓reduceIte, Nat.cast_one,
                show 1 + 3 * i0 + 0 = 1 + 3 * i0 by omega,
                show 1 + 3 * i0 + 1 ≠ 1 + 3 * i0 by omega,
                show 1 + 3 * i0 + 2 ≠ 1 + 3 * i0 by omega,
                show (0 : ℕ) ≠ 1 + 3 * i0 by omega,
                true_and, false_and, sub_self, sub_zero, zero_sub, add_zero]
              split_ifs <;> first | (norm_num; done) | omega)
          · cases val i0 <;> (
              simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.cast_zero,
                show 1 + 3 * i0 ≠ 1 + 3 * i0 + 1 by omega,
                show 1 + 3 * i0 + 2 ≠ 1 + 3 * i0 + 1 by omega,
                show (0 : ℕ) ≠ 1 + 3 * i0 + 1 by omega,
                true_and, false_and, sub_self, sub_zero, zero_sub, add_zero, zero_add]
              split_ifs <;> first | (norm_num; done) | omega)
          · cases val i0 <;> (
              simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.cast_zero,
                show 1 + 3 * i0 ≠ 1 + 3 * i0 + 2 by omega,
                show 1 + 3 * i0 + 1 ≠ 1 + 3 * i0 + 2 by omega,
                show (0 : ℕ) ≠ 1 + 3 * i0 + 2 by omega,
                true_and, false_and, sub_self, sub_zero, zero_sub, add_zero, zero_add]
              split_ifs <;> norm_num)
        · intro i _ hne
          have hne' : i.1 ≠ i0 := fun h => hne (Fin.ext h)
          apply List.sum_eq_zero; intro x hx; rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
          dsimp only [thm4VarDebts_eq, thm4VarTimes] at hp
          simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
            or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (dsimp only [net]
             simp only [show 1 + 3 * i.1 ≠ v by omega, show 1 + 3 * i.1 + 1 ≠ v by omega,
               show 1 + 3 * i.1 + 2 ≠ v by omega, show (0 : ℕ) ≠ v by omega,
               false_and, ↓reduceIte, sub_self])
        · intro hnm; exact absurd (Finset.mem_univ _) hnm
      · -- Clause gadget node `v = 1 + 3*n + 4*j0 + r0` (`r0 ∈ {0, 1, 2, 3}`).
        set j0 := (v - (1 + 3 * n)) / 4
        set r0 := (v - (1 + 3 * n)) % 4
        have hj0 : j0 < m := by dsimp [I, thm4RedCore_eq] at hv; omega
        have hr0 : r0 < 4 := by omega
        have hv_eq : v = 1 + 3 * n + 4 * j0 + r0 := by omega
        have hvar0 : ((List.range n).map fun i =>
            (((thm4VarDebts i).zip (thm4VarTimes i (val i))).map net).sum).sum = 0 := by
          apply List.sum_eq_zero; intro x hx; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
          have hi' := List.mem_range.mp hi
          apply List.sum_eq_zero; intro y hy; rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
          dsimp only [thm4VarDebts_eq, thm4VarTimes] at hp
          simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
            or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (dsimp only [net]
             simp only [show 1 + 3 * i ≠ v by omega, show 1 + 3 * i + 1 ≠ v by omega,
               show 1 + 3 * i + 2 ≠ v by omega, show (0 : ℕ) ≠ v by omega,
               false_and, ↓reduceIte, sub_self])
        rw [hvar0, zero_add, list_sum_range_eq_fin_Q, Finset.sum_eq_single ⟨j0, hj0⟩]
        · rw [hzip_cl_fn j0 hj0]
          have hinit : I.initAsset v = if r0 = 0 then 1 else 0 := by
            rw [thm4RedCore_initAsset]; split_ifs <;> omega
          rw [hinit]
          set c := Φ.clauses.getD j0 []
          have hcj_eq : c = Φ.clauses[j0] := List.getD_eq_getElem _ _ hj0
          have hnodup : c.Nodup := by
            rw [hcj_eq]; exact List.Nodup.of_map Prod.fst (hΦ.2.2.1 _ (List.getElem_mem hj0)).2.1
          have hp0 := (hpStar_spec j0 hj0).1
          -- Key splitting identity for `c` vs `c[pStar j0]` and `c.eraseIdx (pStar j0)`:
          have hsum_er : ∀ (g : Literal ℕ → ℚ),
              (c.map g).sum =
                g (c.getD (pStar j0) (0, true)) + ((c.eraseIdx (pStar j0)).map g).sum := by
            intro g
            have h1 : ∀ (L : List (Literal ℕ)) (k : ℕ), k < L.length →
                (L.map g).sum = g (L.getD k (0, true)) + ((L.eraseIdx k).map g).sum := by
              intro L; induction L with
              | nil => intro k hk; simp at hk
              | cons a as ih =>
                intro k hk; cases k with
                | zero => simp
                | succ k =>
                  simp only [List.eraseIdx_cons_succ, List.map_cons, List.sum_cons,
                    List.getD_cons_succ]
                  rw [ih k (by simp at hk; omega)]; ring
            exact h1 c (pStar j0) hp0
          -- For any `ls ⊆ c` with `ls.Nodup`, `∑_{l ∈ ls} ([s_l ≤ t] - [s_l+1 ≤ t]) ∈ {0, 1}`!
          have hlit_01 : ∀ (ls : List (Literal ℕ)), ls.Nodup → (∀ l ∈ ls, l ∈ Φ.clauses[j0]) →
              let S := (ls.map fun l =>
                (if thm4LitTime Φ j0 l ≤ t then (1 : ℚ) else 0) -
                (if thm4LitTime Φ j0 l + 1 ≤ t then (1 : ℚ) else 0)).sum
              0 ≤ S ∧ S ≤ 1 := by
            intro ls hnd hsub
            induction ls with
            | nil => simp
            | cons l ls ih =>
              rw [List.nodup_cons] at hnd
              have hih := ih hnd.2 (fun x hx => hsub x (by simp [hx]))
              simp only [List.map_cons, List.sum_cons]
              by_cases heq : thm4LitTime Φ j0 l = t
              · have hrest0 : (ls.map fun l' =>
                    (if thm4LitTime Φ j0 l' ≤ t then (1 : ℚ) else 0) -
                    (if thm4LitTime Φ j0 l' + 1 ≤ t then (1 : ℚ) else 0)).sum = 0 := by
                  apply List.sum_eq_zero; intro y hy; rcases List.mem_map.mp hy with ⟨l', hl', rfl⟩
                  have hne : l ≠ l' := fun h => hnd.1 (h ▸ hl')
                  have hsep := thm4LitTime_sep hΦ hj0 hj0 (hsub l (by simp))
                    (hsub l' (by simp [hl'])) (Or.inr hne)
                  split_ifs <;> first | (norm_num; done) | omega
                rw [hrest0, add_zero, heq]; simp [show ¬ t + 1 ≤ t by omega]
              · have h0 : (if thm4LitTime Φ j0 l ≤ t then (1 : ℚ) else 0) -
                    (if thm4LitTime Φ j0 l + 1 ≤ t then (1 : ℚ) else 0) = 0 := by
                  split_ifs <;> first | (norm_num; done) | omega
                rw [h0, zero_add]; exact hih
          have hc_01 := hlit_01 c hnodup (fun l hl => hcj_eq ▸ hl)
          have h0_map : ∀ {α : Type} (L : List α) (g : α → ℚ),
              (∀ x ∈ L, g x = 0) → (L.map g).sum = 0 := fun L g hg =>
            List.sum_eq_zero fun y hy => (by
              rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hg x hx)
          interval_cases r0
          · -- `r0 = 0` (`b_j`): `1 - ∑_{l ∈ c} ([s_l ≤ t] - [s_l+1 ≤ t]) ≥ 0`.
            have ha : ((c.eraseIdx (pStar j0)).map fun l =>
                net (⟨1 + 3 * n + 4 * j0 + 1, 1 + 3 * n + 4 * j0 + 2, 1, 1, T⟩,
                  thm4LitTime Φ j0 l)).sum = 0 := h0_map (c.eraseIdx (pStar j0)) _ fun l _ => by
              dsimp only [net]
              simp only [hv_eq, show 1 + 3 * n + 4 * j0 + 1 ≠ 1 + 3 * n + 4 * j0 + 0 by omega,
                show 1 + 3 * n + 4 * j0 + 2 ≠ 1 + 3 * n + 4 * j0 + 0 by omega,
                false_and, ↓reduceIte, sub_self]
            have hb : ((c.eraseIdx (pStar j0)).map fun l =>
                net (⟨1 + 3 * n + 4 * j0 + 2, 1 + 3 * n + 4 * j0 + 1, 1, 1, T⟩,
                  thm4LitTime Φ j0 l + 1)).sum = 0 := h0_map (c.eraseIdx (pStar j0)) _ fun l _ => by
              dsimp only [net]
              simp only [hv_eq, show 1 + 3 * n + 4 * j0 + 1 ≠ 1 + 3 * n + 4 * j0 + 0 by omega,
                show 1 + 3 * n + 4 * j0 + 2 ≠ 1 + 3 * n + 4 * j0 + 0 by omega,
                false_and, ↓reduceIte, sub_self]
            have hcl_eq : (c.map fun l =>
                let s := thm4LitTime Φ j0 l
                net (⟨1 + 3 * n + 4 * j0, 1 + 3 * n + 4 * j0 + 1, 1, s, s⟩, s) +
                net (⟨1 + 3 * n + 4 * j0 + 1, 1 + 3 * n + 4 * j0, 1, s + 1, s + 1⟩, s + 1) +
                net (⟨1 + 3 * n + 4 * j0 + 2, 1 + 3 * n + 4 * j0 + 3, 1, s, s⟩, s) +
                net (⟨1 + 3 * n + 4 * j0 + 3, 1 + 3 * n + 4 * j0 + 2, 1, s + 1, s + 1⟩, s +
                  1)).sum =
                -((c.map fun l =>
                  (if thm4LitTime Φ j0 l ≤ t then (1 : ℚ) else 0) -
                  (if thm4LitTime Φ j0 l + 1 ≤ t then (1 : ℚ) else 0)).sum) := by
              have hneg : ∀ (L : List ℚ), (L.map Neg.neg).sum = -L.sum := by
                intro L; induction L with
                | nil => simp
                | cons a as ih => simp [ih]; ring
              rw [← hneg, List.map_map]; congr 1; apply List.map_congr_left; intro l _
              dsimp only [net, Function.comp]
              simp only [hv_eq, show 1 + 3 * n + 4 * j0 + 0 = 1 + 3 * n + 4 * j0 by omega,
                show 1 + 3 * n + 4 * j0 + 1 ≠ 1 + 3 * n + 4 * j0 by omega,
                show 1 + 3 * n + 4 * j0 + 2 ≠ 1 + 3 * n + 4 * j0 by omega,
                show 1 + 3 * n + 4 * j0 + 3 ≠ 1 + 3 * n + 4 * j0 by omega,
                true_and, false_and, ↓reduceIte]; ring
            have h01 : net (⟨0, 1 + 3 * n + 4 * j0 + 2, 1, 1, T⟩,
                thm4LitTime Φ j0 (c.getD (pStar j0) (0, true))) = 0 := by
              dsimp only [net]
              simp only [hv_eq, show 1 + 3 * n + 4 * j0 + 2 ≠ 1 + 3 * n + 4 * j0 + 0 by omega,
                show (0 : ℕ) ≠ 1 + 3 * n + 4 * j0 + 0 by omega, false_and, ↓reduceIte, sub_self]
            have h02 : net (⟨1 + 3 * n + 4 * j0 + 2, 0, 1, 1, T⟩,
                thm4LitTime Φ j0 (c.getD (pStar j0) (0, true)) + 1) = 0 := by
              dsimp only [net]
              simp only [hv_eq, show 1 + 3 * n + 4 * j0 + 2 ≠ 1 + 3 * n + 4 * j0 + 0 by omega,
                show (0 : ℕ) ≠ 1 + 3 * n + 4 * j0 + 0 by omega, false_and, ↓reduceIte, sub_self]
            dsimp only; rw [ha, hb, hcl_eq, h01, h02]
            simp only [↓reduceIte, Nat.cast_one, add_zero, zero_add]; linarith [hc_01.2]
          · -- `r0 = 1` (`a_j`): `([s* ≤ t] - [s*+1 ≤ t]) ≥ 0`!
            have h01 : net (⟨0, 1 + 3 * n + 4 * j0 + 2, 1, 1, T⟩,
                thm4LitTime Φ j0 (c.getD (pStar j0) (0, true))) = 0 := by
              dsimp only [net]
              simp only [hv_eq, show 1 + 3 * n + 4 * j0 + 2 ≠ 1 + 3 * n + 4 * j0 + 1 by omega,
                show (0 : ℕ) ≠ 1 + 3 * n + 4 * j0 + 1 by omega, false_and, ↓reduceIte, sub_self]
            have h02 : net (⟨1 + 3 * n + 4 * j0 + 2, 0, 1, 1, T⟩,
                thm4LitTime Φ j0 (c.getD (pStar j0) (0, true)) + 1) = 0 := by
              dsimp only [net]
              simp only [hv_eq, show 1 + 3 * n + 4 * j0 + 2 ≠ 1 + 3 * n + 4 * j0 + 1 by omega,
                show (0 : ℕ) ≠ 1 + 3 * n + 4 * j0 + 1 by omega, false_and, ↓reduceIte, sub_self]
            have hcl_eq : (c.map fun l =>
                let s := thm4LitTime Φ j0 l
                net (⟨1 + 3 * n + 4 * j0, 1 + 3 * n + 4 * j0 + 1, 1, s, s⟩, s) +
                net (⟨1 + 3 * n + 4 * j0 + 1, 1 + 3 * n + 4 * j0, 1, s + 1, s + 1⟩, s + 1) +
                net (⟨1 + 3 * n + 4 * j0 + 2, 1 + 3 * n + 4 * j0 + 3, 1, s, s⟩, s) +
                net (⟨1 + 3 * n + 4 * j0 + 3, 1 + 3 * n + 4 * j0 + 2, 1, s + 1, s + 1⟩, s +
                  1)).sum =
                (c.map fun l =>
                  (if thm4LitTime Φ j0 l ≤ t then (1 : ℚ) else 0) -
                  (if thm4LitTime Φ j0 l + 1 ≤ t then (1 : ℚ) else 0)).sum := by
              congr 1; apply List.map_congr_left; intro l _
              dsimp only [net]
              simp only [hv_eq, show 1 + 3 * n + 4 * j0 ≠ 1 + 3 * n + 4 * j0 + 1 by omega,
                show 1 + 3 * n + 4 * j0 + 2 ≠ 1 + 3 * n + 4 * j0 + 1 by omega,
                show 1 + 3 * n + 4 * j0 + 3 ≠ 1 + 3 * n + 4 * j0 + 1 by omega,
                true_and, false_and, ↓reduceIte]; ring
            have ha_eq : ((c.eraseIdx (pStar j0)).map fun l =>
                net (⟨1 + 3 * n + 4 * j0 + 1, 1 + 3 * n + 4 * j0 + 2, 1, 1, T⟩,
                  thm4LitTime Φ j0 l)).sum +
                ((c.eraseIdx (pStar j0)).map fun l =>
                  net (⟨1 + 3 * n + 4 * j0 + 2, 1 + 3 * n + 4 * j0 + 1, 1, 1, T⟩,
                    thm4LitTime Φ j0 l + 1)).sum =
                -((c.eraseIdx (pStar j0)).map fun l =>
                  (if thm4LitTime Φ j0 l ≤ t then (1 : ℚ) else 0) -
                  (if thm4LitTime Φ j0 l + 1 ≤ t then (1 : ℚ) else 0)).sum := by
              have hadd : ∀ {α : Type} (L : List α) (f1 f2 : α → ℚ),
                  (L.map f1).sum + (L.map f2).sum = (L.map fun x => f1 x + f2 x).sum := by
                intro α L f1 f2; induction L with
                | nil => simp
                | cons a as ih => simp [← ih]; ring
              have hneg : ∀ (L : List ℚ), (L.map Neg.neg).sum = -L.sum := by
                intro L; induction L with
                | nil => simp
                | cons a as ih => simp [ih]; ring
              rw [hadd, ← hneg, List.map_map]; congr 1; apply List.map_congr_left; intro l _
              dsimp only [net, Function.comp]
              simp only [hv_eq, show 1 + 3 * n + 4 * j0 + 2 ≠ 1 + 3 * n + 4 * j0 + 1 by omega,
                true_and, false_and, ↓reduceIte]; ring
            dsimp only; rw [h01, h02, hcl_eq, hsum_er]
            have hstar_nn : (0 : ℚ) ≤
                (if thm4LitTime Φ j0 (c.getD (pStar j0) (0, true)) ≤ t then 1 else 0) -
                (if thm4LitTime Φ j0 (c.getD (pStar j0) (0, true)) + 1 ≤ t then 1 else 0) := by
              split_ifs <;> first | (norm_num; done) | omega
            simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.cast_zero, zero_add]
            linarith [ha_eq]
          · -- `r0 = 2` (`e_j`): identically `0`!
            have hcl_eq : (c.map fun l =>
                let s := thm4LitTime Φ j0 l
                net (⟨1 + 3 * n + 4 * j0, 1 + 3 * n + 4 * j0 + 1, 1, s, s⟩, s) +
                net (⟨1 + 3 * n + 4 * j0 + 1, 1 + 3 * n + 4 * j0, 1, s + 1, s + 1⟩, s + 1) +
                net (⟨1 + 3 * n + 4 * j0 + 2, 1 + 3 * n + 4 * j0 + 3, 1, s, s⟩, s) +
                net (⟨1 + 3 * n + 4 * j0 + 3, 1 + 3 * n + 4 * j0 + 2, 1, s + 1, s + 1⟩, s +
                  1)).sum =
                -((c.map fun l =>
                  (if thm4LitTime Φ j0 l ≤ t then (1 : ℚ) else 0) -
                  (if thm4LitTime Φ j0 l + 1 ≤ t then (1 : ℚ) else 0)).sum) := by
              have hneg : ∀ (L : List ℚ), (L.map Neg.neg).sum = -L.sum := by
                intro L; induction L with
                | nil => simp
                | cons a as ih => simp [ih]; ring
              rw [← hneg, List.map_map]; congr 1; apply List.map_congr_left; intro l _
              dsimp only [net, Function.comp]
              simp only [hv_eq, show 1 + 3 * n + 4 * j0 ≠ 1 + 3 * n + 4 * j0 + 2 by omega,
                show 1 + 3 * n + 4 * j0 + 1 ≠ 1 + 3 * n + 4 * j0 + 2 by omega,
                show 1 + 3 * n + 4 * j0 + 3 ≠ 1 + 3 * n + 4 * j0 + 2 by omega,
                true_and, false_and, ↓reduceIte]; ring
            have ha_eq : ((c.eraseIdx (pStar j0)).map fun l =>
                net (⟨1 + 3 * n + 4 * j0 + 1, 1 + 3 * n + 4 * j0 + 2, 1, 1, T⟩,
                  thm4LitTime Φ j0 l)).sum +
                ((c.eraseIdx (pStar j0)).map fun l =>
                  net (⟨1 + 3 * n + 4 * j0 + 2, 1 + 3 * n + 4 * j0 + 1, 1, 1, T⟩,
                    thm4LitTime Φ j0 l + 1)).sum =
                ((c.eraseIdx (pStar j0)).map fun l =>
                  (if thm4LitTime Φ j0 l ≤ t then (1 : ℚ) else 0) -
                  (if thm4LitTime Φ j0 l + 1 ≤ t then (1 : ℚ) else 0)).sum := by
              have hadd : ∀ {α : Type} (L : List α) (f1 f2 : α → ℚ),
                  (L.map f1).sum + (L.map f2).sum = (L.map fun x => f1 x + f2 x).sum := by
                intro α L f1 f2; induction L with
                | nil => simp
                | cons a as ih => simp [← ih]; ring
              rw [hadd]; congr 1; apply List.map_congr_left; intro l _
              dsimp only [net]
              simp only [hv_eq, show 1 + 3 * n + 4 * j0 + 1 ≠ 1 + 3 * n + 4 * j0 + 2 by omega,
                true_and, false_and, ↓reduceIte]; ring
            have h012 : net (⟨0, 1 + 3 * n + 4 * j0 + 2, 1, 1, T⟩,
                  thm4LitTime Φ j0 (c.getD (pStar j0) (0, true))) +
                net (⟨1 + 3 * n + 4 * j0 + 2, 0, 1, 1, T⟩,
                  thm4LitTime Φ j0 (c.getD (pStar j0) (0, true)) + 1) =
                (if thm4LitTime Φ j0 (c.getD (pStar j0) (0, true)) ≤ t then (1 : ℚ) else 0) -
                (if thm4LitTime Φ j0 (c.getD (pStar j0) (0, true)) + 1 ≤
                  t then (1 : ℚ) else 0) := by
              dsimp only [net]
              simp only [hv_eq, show (0 : ℕ) ≠ 1 + 3 * n + 4 * j0 + 2 by omega,
                true_and, false_and, ↓reduceIte]; ring
            dsimp only; rw [hcl_eq, hsum_er]
            simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.cast_zero, zero_add]
            linarith [ha_eq, h012]
          · -- `r0 = 3` (`d_j`): `∑_{l ∈ c} ([s_l ≤ t] - [s_l+1 ≤ t]) ≥ 0`!
            have ha : ((c.eraseIdx (pStar j0)).map fun l =>
                net (⟨1 + 3 * n + 4 * j0 + 1, 1 + 3 * n + 4 * j0 + 2, 1, 1, T⟩,
                  thm4LitTime Φ j0 l)).sum = 0 := h0_map (c.eraseIdx (pStar j0)) _ fun l _ => by
              dsimp only [net]
              simp only [hv_eq, show 1 + 3 * n + 4 * j0 + 1 ≠ 1 + 3 * n + 4 * j0 + 3 by omega,
                show 1 + 3 * n + 4 * j0 + 2 ≠ 1 + 3 * n + 4 * j0 + 3 by omega,
                false_and, ↓reduceIte, sub_self]
            have hb : ((c.eraseIdx (pStar j0)).map fun l =>
                net (⟨1 + 3 * n + 4 * j0 + 2, 1 + 3 * n + 4 * j0 + 1, 1, 1, T⟩,
                  thm4LitTime Φ j0 l + 1)).sum = 0 := h0_map (c.eraseIdx (pStar j0)) _ fun l _ => by
              dsimp only [net]
              simp only [hv_eq, show 1 + 3 * n + 4 * j0 + 1 ≠ 1 + 3 * n + 4 * j0 + 3 by omega,
                show 1 + 3 * n + 4 * j0 + 2 ≠ 1 + 3 * n + 4 * j0 + 3 by omega,
                false_and, ↓reduceIte, sub_self]
            have h01 : net (⟨0, 1 + 3 * n + 4 * j0 + 2, 1, 1, T⟩,
                thm4LitTime Φ j0 (c.getD (pStar j0) (0, true))) = 0 := by
              dsimp only [net]
              simp only [hv_eq, show 1 + 3 * n + 4 * j0 + 2 ≠ 1 + 3 * n + 4 * j0 + 3 by omega,
                show (0 : ℕ) ≠ 1 + 3 * n + 4 * j0 + 3 by omega, false_and, ↓reduceIte, sub_self]
            have h02 : net (⟨1 + 3 * n + 4 * j0 + 2, 0, 1, 1, T⟩,
                thm4LitTime Φ j0 (c.getD (pStar j0) (0, true)) + 1) = 0 := by
              dsimp only [net]
              simp only [hv_eq, show 1 + 3 * n + 4 * j0 + 2 ≠ 1 + 3 * n + 4 * j0 + 3 by omega,
                show (0 : ℕ) ≠ 1 + 3 * n + 4 * j0 + 3 by omega, false_and, ↓reduceIte, sub_self]
            have hcl_eq : (c.map fun l =>
                let s := thm4LitTime Φ j0 l
                net (⟨1 + 3 * n + 4 * j0, 1 + 3 * n + 4 * j0 + 1, 1, s, s⟩, s) +
                net (⟨1 + 3 * n + 4 * j0 + 1, 1 + 3 * n + 4 * j0, 1, s + 1, s + 1⟩, s + 1) +
                net (⟨1 + 3 * n + 4 * j0 + 2, 1 + 3 * n + 4 * j0 + 3, 1, s, s⟩, s) +
                net (⟨1 + 3 * n + 4 * j0 + 3, 1 + 3 * n + 4 * j0 + 2, 1, s + 1, s + 1⟩, s +
                  1)).sum =
                (c.map fun l =>
                  (if thm4LitTime Φ j0 l ≤ t then (1 : ℚ) else 0) -
                  (if thm4LitTime Φ j0 l + 1 ≤ t then (1 : ℚ) else 0)).sum := by
              congr 1; apply List.map_congr_left; intro l _
              dsimp only [net]
              simp only [hv_eq, show 1 + 3 * n + 4 * j0 ≠ 1 + 3 * n + 4 * j0 + 3 by omega,
                show 1 + 3 * n + 4 * j0 + 1 ≠ 1 + 3 * n + 4 * j0 + 3 by omega,
                show 1 + 3 * n + 4 * j0 + 2 ≠ 1 + 3 * n + 4 * j0 + 3 by omega,
                true_and, false_and, ↓reduceIte]; ring
            dsimp only; rw [ha, hb, h01, h02, hcl_eq]
            simp only [show (3 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.cast_zero, add_zero, zero_add]
            linarith [hc_01.1]
        · intro j _ hne
          have hne' : j.1 ≠ j0 := fun h => hne (Fin.ext h)
          rw [hzip_cl_fn j.1 j.2]
          have h0 : ∀ {α : Type} (L : List α) (g : α → ℚ),
              (∀ y ∈ L, g y = 0) → (L.map g).sum = 0 := fun L g hg =>
            List.sum_eq_zero fun z hz => by
              rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩; exact hg y hy
          have ha : (((Φ.clauses.getD j.1 []).eraseIdx (pStar j.1)).map fun l =>
              net (⟨1 + 3 * n + 4 * j.1 + 1, 1 + 3 * n + 4 * j.1 + 2, 1, 1, T⟩,
                thm4LitTime Φ j.1 l)).sum = 0 := h0 _ _ fun l _ => by
            dsimp only [net]
            simp only [show 1 + 3 * n + 4 * j.1 + 1 ≠ v by omega,
              show 1 + 3 * n + 4 * j.1 + 2 ≠ v by omega, false_and, ↓reduceIte, sub_self]
          have hb : (((Φ.clauses.getD j.1 []).eraseIdx (pStar j.1)).map fun l =>
              net (⟨1 + 3 * n + 4 * j.1 + 2, 1 + 3 * n + 4 * j.1 + 1, 1, 1, T⟩,
                thm4LitTime Φ j.1 l + 1)).sum = 0 := h0 _ _ fun l _ => by
            dsimp only [net]
            simp only [show 1 + 3 * n + 4 * j.1 + 1 ≠ v by omega,
              show 1 + 3 * n + 4 * j.1 + 2 ≠ v by omega, false_and, ↓reduceIte, sub_self]
          have hc : ((Φ.clauses.getD j.1 []).map fun l =>
              let s := thm4LitTime Φ j.1 l
              net (⟨1 + 3 * n + 4 * j.1, 1 + 3 * n + 4 * j.1 + 1, 1, s, s⟩, s) +
              net (⟨1 + 3 * n + 4 * j.1 + 1, 1 + 3 * n + 4 * j.1, 1, s + 1, s + 1⟩, s + 1) +
              net (⟨1 + 3 * n + 4 * j.1 + 2, 1 + 3 * n + 4 * j.1 + 3, 1, s, s⟩, s) +
              net (⟨1 + 3 * n + 4 * j.1 + 3, 1 + 3 * n + 4 * j.1 + 2, 1, s + 1, s + 1⟩,
                s + 1)).sum = 0 := h0 _ _ fun l _ => by
            dsimp only [net]
            simp only [show 1 + 3 * n + 4 * j.1 ≠ v by omega,
              show 1 + 3 * n + 4 * j.1 + 1 ≠ v by omega,
              show 1 + 3 * n + 4 * j.1 + 2 ≠ v by omega,
              show 1 + 3 * n + 4 * j.1 + 3 ≠ v by omega, false_and, ↓reduceIte, sub_self, add_zero]
          dsimp only
          rw [ha, hb, hc, add_zero, add_zero, add_zero]
          dsimp only [net]
          simp only [show 1 + 3 * n + 4 * j.1 + 2 ≠ v by omega,
            show (0 : ℕ) ≠ v by omega, false_and, ↓reduceIte, sub_self, add_zero]
        · intro hnm; exact absurd (Finset.mem_univ _) hnm
  · -- Total paid ≤ debt amount (= 1).
    intro e
    have hunit := hrest.2.2.1 _ (List.getElem_mem e.2)
    have ht := hτ_spec e
    have h1 : I.totalPaid σ e = IDMInstance.paidBy σ e.1 I.lifetime := rfl
    rw [h1, hpaidBy_eq e I.lifetime, hlife, ite_eq_left_iff.mpr (fun h => absurd ht.2.2.2 h),
      Fin.getElem_fin, hunit, Nat.cast_one]
  · -- Zero payment before start time.
    intro e t _ hlt
    have ht := hτ_spec e
    simp [σ, show t ≠ τOf e.1 by omega]
  · -- Non-withholding (vacuously satisfied since every debt is paid in full by its deadline!).
    intro v _ t ⟨_, _, e, _, ⟨hdl, _, hlt⟩, _⟩
    have ht := hτ_spec e
    have hunit := hrest.2.2.1 _ (List.getElem_mem e.2)
    rw [hpaidBy_eq e t, ite_eq_left_iff.mpr (fun h => absurd (le_trans ht.2.1 hdl) h),
      Fin.getElem_fin, hunit, Nat.cast_one] at hlt
    exact lt_irrefl _ hlt
  · -- Perfect schedule: no debt is ever overdue!
    intro e t ⟨hdl, _, hlt⟩
    have ht := hτ_spec e
    have hunit := hrest.2.2.1 _ (List.getElem_mem e.2)
    rw [hpaidBy_eq e t, ite_eq_left_iff.mpr (fun h => absurd (le_trans ht.2.1 hdl) h),
      Fin.getElem_fin, hunit, Nat.cast_one] at hlt
    exact lt_irrefl _ hlt

/-- Equivalence of `thm4RedCore Φ` with `ThreeSatThreeReg` for both AoN and PP. -/
theorem thm4RedCore_mem_iff {Φ : CNF3Reg} (hΦ : Φ.IsValid) {variant : PaymentVariant}
    (hvar : variant = .AoN ∨ variant = .PP) :
    Φ ∈ ThreeSatThreeReg ↔ thm4RedCore Φ ∈ PerfectScheduling variant := by
  have hunit : ∀ d ∈ (thm4RedCore Φ).debts, d.amount = 1 :=
    (thm4RedCore_restriction hΦ).2.2.1
  have hpp_iff : thm4RedCore Φ ∈ PerfectScheduling .AoN ↔
      thm4RedCore Φ ∈ PerfectScheduling .PP := by
    constructor <;> rintro ⟨hwf, σ, hval, hperf⟩
    · exact ⟨hwf, σ, (IDMInstance.isValidSchedule_aon_iff_pp_of_unit hunit).mp hval, hperf⟩
    · exact ⟨hwf, σ, (IDMInstance.isValidSchedule_aon_iff_pp_of_unit hunit).mpr hval, hperf⟩
  rcases hvar with rfl | rfl
  · exact ⟨thm4RedCore_complete, thm4RedCore_sound hΦ⟩
  · rw [← hpp_iff]; exact ⟨thm4RedCore_complete, thm4RedCore_sound hΦ⟩

/-! ### Polytime Computability of `thm4Reduction` and Theorem 4 -/

/-- Total polynomial-time reduction `CNF3Reg → IDMInstance` for Theorem 4. -/
@[expose] def thm4Reduction (Φ : CNF3Reg) : IDMInstance :=
  thm4RedCore (normalizeCNF3Reg Φ)

private lemma occBefore_eq_flatMap_length (Φ : CNF3Reg) (j : ℕ) (l : Literal ℕ) :
    occBefore Φ j l =
      ((List.range j).flatMap fun j' =>
        (Φ.clauses.getD j' []).filter fun l' => l' == l).length := by
  dsimp only [occBefore_eq]
  have h1 : ∀ (cs : List (Clause ℕ)) (k : ℕ),
      ((cs.take k).flatten.filter fun l' => l' == l).length =
      ((List.range k).flatMap fun j' => (cs.getD j' []).filter fun l' => l' == l).length := by
    intro cs k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ← ih]
      by_cases hlt : k < cs.length
      · rw [List.take_succ_eq_append_getElem hlt, List.flatten_append, List.flatten_singleton,
          List.filter_append, List.length_append, List.getD_eq_getElem _ _ hlt]
      · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega),
          List.getD_eq_default _ _ (by omega)]
        simp
  exact h1 Φ.clauses j

theorem computableInPolyTime_thm4RedCore :
    ComputableInPolyTime thm4RedCore encCNF3Reg encIDM := by
  change ComputableInPolyTime (fun Φ => thm4RedCore Φ) encCNF3Reg encIDM
  dsimp only [thm4RedCore_eq]
  have hclauses : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.clauses)
      encCNF3Reg (encList (encList (encPair encNat encBool))) :=
    encCNF3Reg_clauses_polyTime (by fun_prop)
  have hnU : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.numVars) encCNF3Reg encUnary :=
    encCNF3Reg_numVars_polyTime (by fun_prop)
  have hnB : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.numVars) encCNF3Reg encNat :=
    unary_to_binary.comp hnU
  have hmU : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.clauses.length) encCNF3Reg encUnary :=
    (ComputableInPolyTime.length_list (encList (encPair encNat encBool))).comp hclauses
  have hmB : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.clauses.length) encCNF3Reg encNat :=
    unary_to_binary.comp hmU
  have hnumNodes : ComputableInPolyTime
      (fun Φ : CNF3Reg => 1 + 3 * Φ.numVars + 4 * Φ.clauses.length) encCNF3Reg encNat := by
    fun_prop
  have hrn : ComputableInPolyTime (fun Φ : CNF3Reg => List.range Φ.numVars)
      encCNF3Reg (encList encUnary) :=
    (show ComputableInPolyTime List.range encUnary (encList encUnary) by fun_prop).comp hnU
  have hrm : ComputableInPolyTime (fun Φ : CNF3Reg => List.range Φ.clauses.length)
      encCNF3Reg (encList encUnary) :=
    (show ComputableInPolyTime List.range encUnary (encList encUnary) by fun_prop).comp hmU
  have hmkDebt : ∀ {α : Type} {enc : α ↪ List Bool}
      {f1 f2 f3 f4 f5 : α → ℕ},
      ComputableInPolyTime f1 enc encNat → ComputableInPolyTime f2 enc encNat →
      ComputableInPolyTime f3 enc encNat → ComputableInPolyTime f4 enc encNat →
      ComputableInPolyTime f5 enc encNat →
      ComputableInPolyTime (fun x => Debt.mk (f1 x) (f2 x) (f3 x) (f4 x) (f5 x)) enc encDebt :=
    fun h1 h2 h3 h4 h5 => encDebt_mk_polyTime h1 h2 h3 h4 h5
  have hvarDebts : ComputableInPolyTime
      (fun Φ : CNF3Reg => (List.range Φ.numVars).flatMap thm4VarDebts)
      encCNF3Reg (encList encDebt) := by
    refine ComputableInPolyTime.flatMapWithInput hrn ?_
    let encP := encPair encCNF3Reg encUnary
    have hi : ComputableInPolyTime (fun p : CNF3Reg × ℕ => p.2) encP encNat :=
      unary_to_binary.comp (snd _ _)
    dsimp only [thm4VarDebts_eq]
    have hd1 : ComputableInPolyTime (fun p : CNF3Reg × ℕ =>
        (⟨1 + 3 * p.2, 1 + 3 * p.2 + 1, 1, 10 * p.2 + 1, 10 * p.2 + 1⟩ : Debt)) encP encDebt :=
      hmkDebt (by fun_prop) (by fun_prop) (const 1) (by fun_prop) (by fun_prop)
    have hd2 : ComputableInPolyTime (fun p : CNF3Reg × ℕ =>
        (⟨1 + 3 * p.2, 1 + 3 * p.2 + 1, 1, 10 * p.2 + 6, 10 * p.2 + 6⟩ : Debt)) encP encDebt :=
      hmkDebt (by fun_prop) (by fun_prop) (const 1) (by fun_prop) (by fun_prop)
    have hd3 : ComputableInPolyTime (fun p : CNF3Reg × ℕ =>
        (⟨1 + 3 * p.2 + 1, 1 + 3 * p.2, 1, 10 * p.2 + 4, 10 * p.2 + 4⟩ : Debt)) encP encDebt :=
      hmkDebt (by fun_prop) (by fun_prop) (const 1) (by fun_prop) (by fun_prop)
    have hd4 : ComputableInPolyTime (fun p : CNF3Reg × ℕ =>
        (⟨1 + 3 * p.2 + 1, 1 + 3 * p.2, 1, 10 * p.2 + 9, 10 * p.2 + 9⟩ : Debt)) encP encDebt :=
      hmkDebt (by fun_prop) (by fun_prop) (const 1) (by fun_prop) (by fun_prop)
    have hd5 : ComputableInPolyTime (fun p : CNF3Reg × ℕ =>
        (⟨1 + 3 * p.2 + 1, 1 + 3 * p.2 + 2, 1, 10 * p.2 + 1, 10 * p.2 + 9⟩ : Debt)) encP encDebt :=
      hmkDebt (by fun_prop) (by fun_prop) (const 1) (by fun_prop) (by fun_prop)
    have hd6 : ComputableInPolyTime (fun p : CNF3Reg × ℕ =>
        (⟨1 + 3 * p.2 + 2, 1 + 3 * p.2 + 1, 1, 10 * p.2 + 1, 10 * p.2 + 9⟩ : Debt)) encP encDebt :=
      hmkDebt (by fun_prop) (by fun_prop) (const 1) (by fun_prop) (by fun_prop)
    have hd7 : ComputableInPolyTime (fun p : CNF3Reg × ℕ =>
        (⟨1 + 3 * p.2 + 2, 0, 1, 10 * p.2 + 1, 10 * p.2 + 9⟩ : Debt)) encP encDebt :=
      hmkDebt (by fun_prop) (const 0) (const 1) (by fun_prop) (by fun_prop)
    have hd8 : ComputableInPolyTime (fun p : CNF3Reg × ℕ =>
        (⟨0, 1 + 3 * p.2 + 2, 1, 10 * p.2 + 1, 10 * p.2 + 9⟩ : Debt)) encP encDebt :=
      hmkDebt (const 0) (by fun_prop) (const 1) (by fun_prop) (by fun_prop)
    exact (((hd1.prod hd2).prod (hd3.prod hd4)).prod ((hd5.prod hd6).prod (hd7.prod hd8))).trans
      (show ComputableInPolyTime
        (fun q : ((Debt × Debt) × (Debt × Debt)) × ((Debt × Debt) × (Debt × Debt)) =>
          [q.1.1.1, q.1.1.2, q.1.2.1, q.1.2.2, q.2.1.1, q.2.1.2, q.2.2.1, q.2.2.2])
        _ (encList encDebt) by fun_prop)
  have hclDebts : ComputableInPolyTime
      (fun Φ : CNF3Reg => (List.range Φ.clauses.length).flatMap (thm4ClauseDebts Φ))
      encCNF3Reg (encList encDebt) := by
    refine ComputableInPolyTime.flatMapWithInput hrm ?_
    let encP := encPair encCNF3Reg encUnary
    have hn' : ComputableInPolyTime (fun p : CNF3Reg × ℕ => p.1.numVars) encP encNat :=
      hnB.comp (fst _ _)
    have hjB : ComputableInPolyTime (fun p : CNF3Reg × ℕ => p.2) encP encNat :=
      unary_to_binary.comp (snd _ _)
    have hcj : ComputableInPolyTime (fun p : CNF3Reg × ℕ => p.1.clauses.getD p.2 [])
        encP (encList (encPair encNat encBool)) :=
      ((hclauses.comp (fst _ _)).prod (snd _ _)).trans (ComputableInPolyTime.listGetD [])
    have hclenU : ComputableInPolyTime (fun p : CNF3Reg × ℕ => (p.1.clauses.getD p.2 []).length - 1)
        encP encUnary := by
      have hlen : ComputableInPolyTime (fun p : CNF3Reg × ℕ => (p.1.clauses.getD p.2 []).length)
          encP encUnary :=
        (ComputableInPolyTime.length_list (encPair encNat encBool)).comp hcj
      exact (show ComputableInPolyTime (fun k : ℕ => k - 1) encUnary encUnary by fun_prop).comp hlen
    have hbase : ComputableInPolyTime (fun p : CNF3Reg × ℕ =>
        ([⟨0, 1 + 3 * p.1.numVars + 4 * p.2 + 2, 1, 1, 10 * p.1.numVars⟩,
          ⟨1 + 3 * p.1.numVars + 4 * p.2 + 2, 0, 1, 1, 10 * p.1.numVars⟩] : List Debt))
        encP (encList encDebt) := by
      have hd1 : ComputableInPolyTime (fun p : CNF3Reg × ℕ =>
          (⟨0, 1 + 3 * p.1.numVars + 4 * p.2 + 2, 1, 1, 10 * p.1.numVars⟩ : Debt)) encP encDebt :=
        hmkDebt (const 0) (by fun_prop) (const 1) (const 1) (by fun_prop)
      have hd2 : ComputableInPolyTime (fun p : CNF3Reg × ℕ =>
          (⟨1 + 3 * p.1.numVars + 4 * p.2 + 2, 0, 1, 1, 10 * p.1.numVars⟩ : Debt)) encP encDebt :=
        hmkDebt (by fun_prop) (const 0) (const 1) (const 1) (by fun_prop)
      exact (hd1.prod hd2).trans
        (show ComputableInPolyTime (fun q : Debt × Debt => [q.1, q.2]) _ (encList encDebt) by
          fun_prop)
    have hrep1 : ComputableInPolyTime (fun p : CNF3Reg × ℕ =>
        List.replicate ((p.1.clauses.getD p.2 []).length - 1)
          (⟨1 + 3 * p.1.numVars + 4 * p.2 + 1, 1 + 3 * p.1.numVars + 4 * p.2 + 2, 1, 1,
            10 * p.1.numVars⟩ : Debt)) encP (encList encDebt) := by
      have hr : ComputableInPolyTime (fun p : CNF3Reg × ℕ =>
          List.range ((p.1.clauses.getD p.2 []).length - 1)) encP (encList encUnary) :=
        (show ComputableInPolyTime List.range encUnary (encList encUnary) by fun_prop).comp hclenU
      have hm : ComputableInPolyTime (fun p : CNF3Reg × ℕ =>
          (List.range ((p.1.clauses.getD p.2 []).length - 1)).map fun _ =>
            (⟨1 + 3 * p.1.numVars + 4 * p.2 + 1, 1 + 3 * p.1.numVars + 4 * p.2 + 2, 1, 1,
              10 * p.1.numVars⟩ : Debt)) encP (encList encDebt) := by
        refine ComputableInPolyTime.mapWithInput hr ?_
        have hn'' : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × ℕ => q.1.1.numVars)
            (encPair encP encUnary) encNat := hn'.comp (fst _ _)
        have hj'' : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × ℕ => q.1.2)
            (encPair encP encUnary) encNat := hjB.comp (fst _ _)
        exact hmkDebt (by fun_prop) (by fun_prop) (const 1) (const 1) (by fun_prop)
      rwa [show (fun p : CNF3Reg × ℕ =>
          (List.range ((p.1.clauses.getD p.2 []).length - 1)).map fun _ =>
            (⟨1 + 3 * p.1.numVars + 4 * p.2 + 1, 1 + 3 * p.1.numVars + 4 * p.2 + 2, 1, 1,
              10 * p.1.numVars⟩ : Debt)) =
          (fun p : CNF3Reg × ℕ => List.replicate ((p.1.clauses.getD p.2 []).length - 1)
            (⟨1 + 3 * p.1.numVars + 4 * p.2 + 1, 1 + 3 * p.1.numVars + 4 * p.2 + 2, 1, 1,
              10 * p.1.numVars⟩ : Debt)) from funext fun p => by simp] at hm
    have hrep2 : ComputableInPolyTime (fun p : CNF3Reg × ℕ =>
        List.replicate ((p.1.clauses.getD p.2 []).length - 1)
          (⟨1 + 3 * p.1.numVars + 4 * p.2 + 2, 1 + 3 * p.1.numVars + 4 * p.2 + 1, 1, 1,
            10 * p.1.numVars⟩ : Debt)) encP (encList encDebt) := by
      have hr : ComputableInPolyTime (fun p : CNF3Reg × ℕ =>
          List.range ((p.1.clauses.getD p.2 []).length - 1)) encP (encList encUnary) :=
        (show ComputableInPolyTime List.range encUnary (encList encUnary) by fun_prop).comp hclenU
      have hm : ComputableInPolyTime (fun p : CNF3Reg × ℕ =>
          (List.range ((p.1.clauses.getD p.2 []).length - 1)).map fun _ =>
            (⟨1 + 3 * p.1.numVars + 4 * p.2 + 2, 1 + 3 * p.1.numVars + 4 * p.2 + 1, 1, 1,
              10 * p.1.numVars⟩ : Debt)) encP (encList encDebt) := by
        refine ComputableInPolyTime.mapWithInput hr ?_
        have hn'' : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × ℕ => q.1.1.numVars)
            (encPair encP encUnary) encNat := hn'.comp (fst _ _)
        have hj'' : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × ℕ => q.1.2)
            (encPair encP encUnary) encNat := hjB.comp (fst _ _)
        exact hmkDebt (by fun_prop) (by fun_prop) (const 1) (const 1) (by fun_prop)
      rwa [show (fun p : CNF3Reg × ℕ =>
          (List.range ((p.1.clauses.getD p.2 []).length - 1)).map fun _ =>
            (⟨1 + 3 * p.1.numVars + 4 * p.2 + 2, 1 + 3 * p.1.numVars + 4 * p.2 + 1, 1, 1,
              10 * p.1.numVars⟩ : Debt)) =
          (fun p : CNF3Reg × ℕ => List.replicate ((p.1.clauses.getD p.2 []).length - 1)
            (⟨1 + 3 * p.1.numVars + 4 * p.2 + 2, 1 + 3 * p.1.numVars + 4 * p.2 + 1, 1, 1,
              10 * p.1.numVars⟩ : Debt)) from funext fun p => by simp] at hm
    have hlit : ComputableInPolyTime (fun p : CNF3Reg × ℕ =>
        (p.1.clauses.getD p.2 []).flatMap fun l =>
          let s := thm4LitTime p.1 p.2 l
          [⟨1 + 3 * p.1.numVars + 4 * p.2, 1 + 3 * p.1.numVars + 4 * p.2 + 1, 1, s, s⟩,
           ⟨1 + 3 * p.1.numVars + 4 * p.2 + 1, 1 + 3 * p.1.numVars + 4 * p.2, 1, s + 1, s + 1⟩,
           ⟨1 + 3 * p.1.numVars + 4 * p.2 + 2, 1 + 3 * p.1.numVars + 4 * p.2 + 3, 1, s, s⟩,
           ⟨1 + 3 * p.1.numVars + 4 * p.2 + 3, 1 + 3 * p.1.numVars + 4 * p.2 + 2, 1,
             s + 1, s + 1⟩]) encP (encList encDebt) := by
      refine ComputableInPolyTime.flatMapWithInput hcj ?_
      let encQ := encPair encP (encPair encNat encBool)
      have hn'' : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ => q.1.1.numVars)
          encQ encNat := hn'.comp (fst _ _)
      have hj'' : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ => q.1.2)
          encQ encNat := hjB.comp (fst _ _)
      have hocc : ComputableInPolyTime
          (fun q : (CNF3Reg × ℕ) × Literal ℕ => occBefore q.1.1 q.1.2 q.2) encQ encNat := by
        have heq : (fun q : (CNF3Reg × ℕ) × Literal ℕ => occBefore q.1.1 q.1.2 q.2) =
            fun q => ((List.range q.1.2).flatMap fun j' =>
              (q.1.1.clauses.getD j' []).filter fun l' => l' == q.2).length :=
          funext fun q => occBefore_eq_flatMap_length q.1.1 q.1.2 q.2
        rw [heq]
        have hrj : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ => List.range q.1.2)
            encQ (encList encUnary) :=
          (show ComputableInPolyTime List.range encUnary (encList encUnary) by fun_prop).comp
            ((snd encCNF3Reg encUnary).comp (fst _ _))
        have hflat : ComputableInPolyTime
            (fun q : (CNF3Reg × ℕ) × Literal ℕ =>
              (List.range q.1.2).flatMap fun j' =>
                (q.1.1.clauses.getD j' []).filter fun l' => l' == q.2)
            encQ (encList (encPair encNat encBool)) := by
          refine ComputableInPolyTime.flatMapWithInput hrj ?_
          let encR := encPair encQ encUnary
          have hcl' : ComputableInPolyTime
              (fun r : ((CNF3Reg × ℕ) × Literal ℕ) × ℕ => r.1.1.1.clauses.getD r.2 [])
              encR (encList (encPair encNat encBool)) :=
            ((hclauses.comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))).prod (snd _ _)).trans
              (ComputableInPolyTime.listGetD [])
          refine ComputableInPolyTime.filterWithInput hcl' ?_
          have hl1 : ComputableInPolyTime
              (fun s : (((CNF3Reg × ℕ) × Literal ℕ) × ℕ) × Literal ℕ => s.2)
              (encPair encR (encPair encNat encBool)) (encPair encNat encBool) := snd _ _
          have hl2 : ComputableInPolyTime
              (fun s : (((CNF3Reg × ℕ) × Literal ℕ) × ℕ) × Literal ℕ => s.1.1.2)
              (encPair encR (encPair encNat encBool)) (encPair encNat encBool) :=
            (snd encP (encPair encNat encBool)).comp ((fst encQ encUnary).comp (fst _ _))
          exact (show ComputableInPolyTime (fun r : Literal ℕ × Literal ℕ => r.1 == r.2)
            (encPair (encPair encNat encBool) (encPair encNat encBool)) encBool by fun_prop).comp
            (hl1.prod hl2)
        exact unary_to_binary.comp
          ((ComputableInPolyTime.length_list (encPair encNat encBool)).comp hflat)
      have hs : ComputableInPolyTime
          (fun q : (CNF3Reg × ℕ) × Literal ℕ => thm4LitTime q.1.1 q.1.2 q.2) encQ encNat := by
        dsimp only [thm4LitTime_eq]
        have hv'' : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ => q.2.1)
            encQ encNat := (fst encNat encBool).comp (snd _ _)
        have hb'' : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ => q.2.2)
            encQ encBool := (snd encNat encBool).comp (snd _ _)
        have hoff : ComputableInPolyTime
            (fun q : (CNF3Reg × ℕ) × Literal ℕ => if q.2.2 = true then (1 : ℕ) else 6)
            encQ encNat := ComputableInPolyTime.ite hb'' (const 1) (const 6)
        have h1 : ComputableInPolyTime
            (fun q : (CNF3Reg × ℕ) × Literal ℕ =>
              10 * q.2.1 + (if q.2.2 = true then 1 else 6) + 2 * occBefore q.1.1 q.1.2 q.2)
            encQ encNat := by fun_prop
        simpa using h1
      have hd1 : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ =>
          (⟨1 + 3 * q.1.1.numVars + 4 * q.1.2, 1 + 3 * q.1.1.numVars + 4 * q.1.2 + 1, 1,
            thm4LitTime q.1.1 q.1.2 q.2, thm4LitTime q.1.1 q.1.2 q.2⟩ : Debt)) encQ encDebt :=
        hmkDebt (by fun_prop) (by fun_prop) (const 1) hs hs
      have hd2 : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ =>
          (⟨1 + 3 * q.1.1.numVars + 4 * q.1.2 + 1, 1 + 3 * q.1.1.numVars + 4 * q.1.2, 1,
            thm4LitTime q.1.1 q.1.2 q.2 + 1, thm4LitTime q.1.1 q.1.2 q.2 + 1⟩ : Debt))
          encQ encDebt :=
        hmkDebt (by fun_prop) (by fun_prop) (const 1) (by fun_prop) (by fun_prop)
      have hd3 : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ =>
          (⟨1 + 3 * q.1.1.numVars + 4 * q.1.2 + 2, 1 + 3 * q.1.1.numVars + 4 * q.1.2 + 3, 1,
            thm4LitTime q.1.1 q.1.2 q.2, thm4LitTime q.1.1 q.1.2 q.2⟩ : Debt)) encQ encDebt :=
        hmkDebt (by fun_prop) (by fun_prop) (const 1) hs hs
      have hd4 : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ =>
          (⟨1 + 3 * q.1.1.numVars + 4 * q.1.2 + 3, 1 + 3 * q.1.1.numVars + 4 * q.1.2 + 2, 1,
            thm4LitTime q.1.1 q.1.2 q.2 + 1, thm4LitTime q.1.1 q.1.2 q.2 + 1⟩ : Debt))
          encQ encDebt :=
        hmkDebt (by fun_prop) (by fun_prop) (const 1) (by fun_prop) (by fun_prop)
      exact ((hd1.prod hd2).prod (hd3.prod hd4)).trans
        (show ComputableInPolyTime
          (fun r : (Debt × Debt) × (Debt × Debt) => [r.1.1, r.1.2, r.2.1, r.2.2])
          _ (encList encDebt) by fun_prop)
    dsimp only [thm4ClauseDebts_eq]
    exact ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hbase hrep1) hrep2) hlit
  have hdebts : ComputableInPolyTime
      (fun Φ : CNF3Reg =>
        (List.range Φ.numVars).flatMap thm4VarDebts ++
        (List.range Φ.clauses.length).flatMap (thm4ClauseDebts Φ))
      encCNF3Reg (encList encDebt) :=
    ComputableInPolyTime.listAppend' hvarDebts hclDebts
  have hvarA : ComputableInPolyTime
      (fun Φ : CNF3Reg => (List.range Φ.numVars).flatMap fun _ => ([1, 0, 0] : List ℕ))
      encCNF3Reg (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput hrn (const [1, 0, 0])
  have hclA : ComputableInPolyTime
      (fun Φ : CNF3Reg => (List.range Φ.clauses.length).flatMap fun _ => ([1, 0, 0, 0] : List ℕ))
      encCNF3Reg (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput hrm (const [1, 0, 0, 0])
  have hassets : ComputableInPolyTime
      (fun Φ : CNF3Reg =>
        ([0] : List ℕ) ++
        ((List.range Φ.numVars).flatMap fun _ => [1, 0, 0]) ++
        ((List.range Φ.clauses.length).flatMap fun _ => [1, 0, 0, 0]))
      encCNF3Reg (encList encNat) :=
    ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' (const [0]) hvarA) hclA
  exact encIDM_mk_polyTime hnumNodes hdebts hassets

theorem computableInPolyTime_thm4Reduction :
    ComputableInPolyTime thm4Reduction encCNF3Reg encIDM :=
  computableInPolyTime_thm4RedCore.comp computableInPolyTime_normalizeCNF3Reg


/-- **Theorem 4** (`thm:perfsched multiditree`, `tcs_idm.tex:1182-1343`):
For `variant ∈ {AoN, PP}`, `PerfectScheduling variant` restricted to multiditrees of footprint
diameter 6 with all debts equal to €1 and at most 6 debts between any pair of nodes is
NP-complete. -/
theorem theorem_4_perfectScheduling_multiditree_npComplete {variant : PaymentVariant}
    (hvar : variant = .AoN ∨ variant = .PP) :
    NPComplete encIDM (PerfectScheduling variant ∩ {I | PerfectSchedTreeRestriction I}) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, V, hV, hmem⟩ := perfectScheduling_mem_NP variant
    have hV' : ComputableInPolyTime
        (fun x : IDMInstance × List Bool => perfectSchedTreeRestrictionBool x.1 && V x)
        (encPair encIDM encBits) encBool :=
      ((computableInPolyTime_perfectSchedTreeRestrictionBool.comp (fst encIDM encBits)).prod
        hV).trans (show ComputableInPolyTime (fun r : Bool × Bool => r.1 && r.2)
          (encPair encBool encBool) encBool by fun_prop)
    refine ⟨p, _, hV', fun I => ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Bool.and_eq_true, hmem I]
    constructor
    · rintro ⟨⟨w, hwl, hVw⟩, hrest⟩
      have hI : I.IsWellFormed := ((hmem I).mpr ⟨w, hwl, hVw⟩).1
      exact ⟨w, hwl, (perfectSchedTreeRestrictionBool_eq_true_iff hI).mpr hrest, hVw⟩
    · rintro ⟨w, hwl, hbool, hVw⟩
      have hps : I ∈ PerfectScheduling variant := (hmem I).mpr ⟨w, hwl, hVw⟩
      exact ⟨⟨w, hwl, hVw⟩, (perfectSchedTreeRestrictionBool_eq_true_iff hps.1).mp hbool⟩
  · refine threeSatThreeReg_npHard.trans
      ⟨thm4Reduction, computableInPolyTime_thm4Reduction, fun Φ => ?_⟩
    unfold thm4Reduction
    have hnv := normalizeCNF3Reg_isValid Φ
    have hrest := thm4RedCore_restriction hnv
    have hiff := thm4RedCore_mem_iff hnv hvar
    rw [← normalizeCNF3Reg_mem_iff Φ]
    exact ⟨fun h => ⟨hiff.mp h, hrest⟩, fun h => hiff.mpr h.1⟩

/-- **Section 3.2 Corollary (Theorem 4 → Bankruptcy Minimization)**:
`BankruptcyMinimization` for AoN and PP is NP-complete under the Theorem 4 multiditree restriction.
-/
theorem theorem_4_bankruptcyMinimization_multiditree_npComplete {variant : PaymentVariant}
    (hvar : variant = .AoN ∨ variant = .PP) :
    NPComplete encIDMBound
      (BankruptcyMinimization variant ∩ {p | PerfectSchedTreeRestriction p.1}) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, V, hV, hmem⟩ := bankruptcyMinimization_mem_NP variant
    have hc : ComputableInPolyTime
        (fun x : IDMInstance × ℕ => perfectSchedTreeRestrictionBool x.1) encIDMBound encBool :=
      computableInPolyTime_perfectSchedTreeRestrictionBool.comp (fst encIDM encNat)
    have hV' : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × List Bool => perfectSchedTreeRestrictionBool x.1.1 && V x)
        (encPair encIDMBound encBits) encBool :=
      ((hc.comp (fst encIDMBound encBits)).prod hV).trans
        (show ComputableInPolyTime (fun r : Bool × Bool => r.1 && r.2)
          (encPair encBool encBool) encBool by fun_prop)
    refine ⟨p, _, hV', fun ⟨I, k⟩ => ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Bool.and_eq_true, hmem (I, k)]
    constructor
    · rintro ⟨⟨w, hwl, hVw⟩, hrest⟩
      have hI : I.IsWellFormed := ((hmem (I, k)).mpr ⟨w, hwl, hVw⟩).1
      exact ⟨w, hwl, (perfectSchedTreeRestrictionBool_eq_true_iff hI).mpr hrest, hVw⟩
    · rintro ⟨w, hwl, hbool, hVw⟩
      have hbm : (I, k) ∈ BankruptcyMinimization variant := (hmem (I, k)).mpr ⟨w, hwl, hVw⟩
      exact ⟨⟨w, hwl, hVw⟩, (perfectSchedTreeRestrictionBool_eq_true_iff hbm.1).mp hbool⟩
  · refine (theorem_4_perfectScheduling_multiditree_npComplete hvar).2.trans
      ⟨fun I => (I, 0),
        (by fun_prop : ComputableInPolyTime (fun I : IDMInstance => I) encIDM encIDM).prod
          (const 0),
        fun I => by
          simp [Set.mem_inter_iff, perfectScheduling_iff_bankruptcyMinimization_zero variant I]⟩

/-- **Section 3.2 Corollary (Theorem 4 → Bailout Minimization)**:
`BailoutMinimization` for AoN and PP is NP-complete under the Theorem 4 multiditree restriction.
-/
theorem theorem_4_bailoutMinimization_multiditree_npComplete {variant : PaymentVariant}
    (hvar : variant = .AoN ∨ variant = .PP) :
    NPComplete encIDMBound
      (BailoutMinimization variant ∩ {p | PerfectSchedTreeRestriction p.1}) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, V, hV, hmem⟩ := bailoutMinimization_mem_NP variant
    have hc : ComputableInPolyTime
        (fun x : IDMInstance × ℕ => perfectSchedTreeRestrictionBool x.1) encIDMBound encBool :=
      computableInPolyTime_perfectSchedTreeRestrictionBool.comp (fst encIDM encNat)
    have hV' : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × List Bool => perfectSchedTreeRestrictionBool x.1.1 && V x)
        (encPair encIDMBound encBits) encBool :=
      ((hc.comp (fst encIDMBound encBits)).prod hV).trans
        (show ComputableInPolyTime (fun r : Bool × Bool => r.1 && r.2)
          (encPair encBool encBool) encBool by fun_prop)
    refine ⟨p, _, hV', fun ⟨I, b⟩ => ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Bool.and_eq_true, hmem (I, b)]
    constructor
    · rintro ⟨⟨w, hwl, hVw⟩, hrest⟩
      have hI : I.IsWellFormed := ((hmem (I, b)).mpr ⟨w, hwl, hVw⟩).1
      exact ⟨w, hwl, (perfectSchedTreeRestrictionBool_eq_true_iff hI).mpr hrest, hVw⟩
    · rintro ⟨w, hwl, hbool, hVw⟩
      have hbm : (I, b) ∈ BailoutMinimization variant := (hmem (I, b)).mpr ⟨w, hwl, hVw⟩
      exact ⟨⟨w, hwl, hVw⟩, (perfectSchedTreeRestrictionBool_eq_true_iff hbm.1).mp hbool⟩
  · refine (theorem_4_perfectScheduling_multiditree_npComplete hvar).2.trans
      ⟨fun I => (I, 0),
        (by fun_prop : ComputableInPolyTime (fun I : IDMInstance => I) encIDM encIDM).prod
          (const 0),
        fun I => by
          simp [Set.mem_inter_iff, perfectScheduling_iff_bailoutMinimization_zero variant I]⟩

/-- Joint non-vacuity witness for Theorem 4: `thm4RedCore CNF3Reg.satWitness` satisfies
`PerfectSchedTreeRestriction` and belongs to `PerfectScheduling variant` for both AoN and PP. -/
theorem thm4_nonvacuous {variant : PaymentVariant} (hvar : variant = .AoN ∨ variant = .PP) :
    thm4RedCore CNF3Reg.satWitness ∈
      PerfectScheduling variant ∩ {I | PerfectSchedTreeRestriction I} :=
  ⟨(thm4RedCore_mem_iff CNF3Reg.satWitness_isValid hvar).mp
      ⟨CNF3Reg.satWitness_isValid, CNF3Reg.satWitness_satisfiable⟩,
    thm4RedCore_restriction CNF3Reg.satWitness_isValid⟩

end Papers.arxiv_2403_02198
