module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.UCEDFPTPolyTime
public import CslibFrontier.Computability.Complexity.Parameterized
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Tactic.Linarith

/-!
# `O*(1.47^k)` FPT Algorithm for `UCED` (`arXiv:2404.10023`, §5.3, Theorem `\ref{FPT-UCED}`)

This module certifies the `O*(1.47^k)` multi-tape Turing machine algorithm for Uniform Cluster
Edge Deletion (`UCED`), parameterized by the edge-deletion budget `k`:
1. The branching step recurrence `ucedRecBound` satisfying `ucedRecBound k + 1 ≤ 3 * (147/100)^k`
   and both the `(2, 2)` induced-`C_4` and `(1, s)` (`s ≥ 3`) high-score branching inequalities.
2. The explicit DFS stack machine `ucedFPTStep` over `UCEDFPTState := List (Graph × ℕ) × Bool`
   with `encUCEDState := encPair (encList (encPair encGraph encUnary)) encBool`.
3. Exactness via the potential function `stackPot` and polynomial state-size bound via the
   stack-depth invariant `∀ i < S.length, S[i].2 + (S.length - 1 - i) ≤ k₀`.
4. Unconditional multi-tape TM certification:
   - `uced_decidableInExpTime_147 :`
     `DecidableInExpTime UCED encGraphParam Prod.snd (Real.logb 2 (147 / 100))`,
   - `uced_mem_FPT : UCED ∈ FPT encGraphParam Prod.snd`.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Section 1: The `(1, 3)` / `(2, 2)` Branching Recurrence `ucedRecBound` -/

/-- Upper bound on the number of DFS stack transitions for budget `k`, governed by the `(1, 3)`
branching recurrence `F(k + 3) = 1 + F(k + 2) + F(k)`. -/
@[expose] def ucedRecBound : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | k + 3 => 1 + ucedRecBound (k + 2) + ucedRecBound k

theorem one_le_ucedRecBound : ∀ k : ℕ, 1 ≤ ucedRecBound k
  | 0 => by simp [ucedRecBound]
  | 1 => by simp [ucedRecBound]
  | 2 => by simp [ucedRecBound]
  | k + 3 => by unfold ucedRecBound; omega

theorem ucedRecBound_step_le : ∀ k : ℕ, 1 + ucedRecBound k ≤ ucedRecBound (k + 1)
  | 0 => by simp [ucedRecBound]
  | 1 => by simp [ucedRecBound]
  | 2 => by simp [ucedRecBound]
  | k + 3 => by
    have h1 := one_le_ucedRecBound (k + 1)
    simp only [ucedRecBound]
    omega

theorem ucedRecBound_mono {a b : ℕ} (h : a ≤ b) : ucedRecBound a ≤ ucedRecBound b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rename_i m _
    have hs := ucedRecBound_step_le m
    change ucedRecBound a ≤ ucedRecBound (m + 1)
    omega

private theorem ucedRecBound_convex :
    ∀ m : ℕ, 2 * ucedRecBound (m + 1) ≤ ucedRecBound (m + 2) + ucedRecBound m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp [ucedRecBound]
    | 1 => simp [ucedRecBound]
    | 2 => simp [ucedRecBound]
    | k + 3 =>
      have h1 : 2 * ucedRecBound (k + 3) ≤ ucedRecBound (k + 4) + ucedRecBound (k + 2) :=
        ih (k + 2) (by omega)
      have h2 := ih k (by omega)
      have heq1 : ucedRecBound (k + 4) = 1 + ucedRecBound (k + 3) + ucedRecBound (k + 1) := rfl
      have heq2 : ucedRecBound (k + 5) = 1 + ucedRecBound (k + 4) + ucedRecBound (k + 2) := rfl
      have heq3 : ucedRecBound (k + 3) = 1 + ucedRecBound (k + 2) + ucedRecBound k := rfl
      change 2 * ucedRecBound (k + 4) ≤ ucedRecBound (k + 5) + ucedRecBound (k + 3)
      omega

theorem ucedRecBound_c4_le {k : ℕ} (hk : 2 ≤ k) :
    1 + ucedRecBound (k - 2) + ucedRecBound (k - 2) ≤ ucedRecBound k := by
  match k with
  | 0 | 1 => omega
  | 2 => simp [ucedRecBound]
  | m + 3 =>
    have hc := ucedRecBound_convex m
    have heq : ucedRecBound (m + 3) = 1 + ucedRecBound (m + 2) + ucedRecBound m := rfl
    have hsub : m + 3 - 2 = m + 1 := by omega
    rw [hsub, heq]
    omega

theorem ucedRecBound_score_le {k s : ℕ} (hs : 3 ≤ s) (hsk : s ≤ k) :
    1 + ucedRecBound (k - 1) + ucedRecBound (k - s) ≤ ucedRecBound k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have hle : ucedRecBound (m + 3 - s) ≤ ucedRecBound m :=
    ucedRecBound_mono (by omega)
  have heq : ucedRecBound (m + 3) = 1 + ucedRecBound (m + 2) + ucedRecBound m := rfl
  have hsub : m + 3 - 1 = m + 2 := by omega
  rw [hsub, heq]
  omega

theorem ucedRecBound_lt_two_pow : ∀ k : ℕ, ucedRecBound k < 2 ^ (k + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [ucedRecBound]
    | 1 => simp [ucedRecBound]
    | 2 => simp [ucedRecBound]
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih m (by omega)
      have heq : ucedRecBound (m + 3) = 1 + ucedRecBound (m + 2) + ucedRecBound m := rfl
      have hpow1 : 2 ^ (m + 3 + 1) = 2 * 2 ^ (m + 2 + 1) := by rw [pow_succ']
      have hpow2 : 2 ^ (m + 1) < 2 ^ (m + 2 + 1) :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      omega

theorem ucedRecBound_real_le :
    ∀ k : ℕ, (ucedRecBound k : ℝ) + 1 ≤ 3 * (147 / 100 : ℝ) ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => norm_num [ucedRecBound]
    | 1 => norm_num [ucedRecBound]
    | 2 => norm_num [ucedRecBound]
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih m (by omega)
      have heq : (ucedRecBound (m + 3) : ℝ) + 1 =
          ((ucedRecBound (m + 2) : ℝ) + 1) + ((ucedRecBound m : ℝ) + 1) := by
        simp only [ucedRecBound]; push_cast; ring
      rw [heq]
      have hbase : (147 / 100 : ℝ) ^ 2 + 1 ≤ (147 / 100 : ℝ) ^ 3 := by norm_num
      have hpow_nonneg : (0 : ℝ) ≤ (147 / 100 : ℝ) ^ m := by positivity
      calc ((ucedRecBound (m + 2) : ℝ) + 1) + ((ucedRecBound m : ℝ) + 1)
          ≤ 3 * (147 / 100 : ℝ) ^ (m + 2) + 3 * (147 / 100 : ℝ) ^ m := by linarith
        _ = 3 * (147 / 100 : ℝ) ^ m * ((147 / 100 : ℝ) ^ 2 + 1) := by ring
        _ ≤ 3 * (147 / 100 : ℝ) ^ m * (147 / 100 : ℝ) ^ 3 := by nlinarith
        _ = 3 * (147 / 100 : ℝ) ^ (m + 3) := by ring

/-! ### Section 2: DFS Stack Machine for `UCED` -/

/-- DFS stack state for the `O*(1.47^k)` `UCED` branching machine. -/
abbrev UCEDFPTState : Type := List (Graph × ℕ) × Bool

/-- Canonical binary/unary encoding of `UCEDFPTState` (budgets encoded in unary). -/
abbrev encUCEDState : UCEDFPTState ↪ List Bool :=
  encPair (encList (encPair encGraph encUnary)) encBool

/-- One branching/leaf step of the `UCED` DFS machine. -/
@[expose] def ucedFPTStep (st : UCEDFPTState) : UCEDFPTState :=
  if st.2 then ([], true)
  else
    match st.1.head? with
    | none => ([], false)
    | some p =>
      let G := p.1
      let k := p.2
      let rest := st.1.tail
      match findInducedC4 G with
      | some q =>
        if k < 2 then (rest, false)
        else
          ((deleteEdgesGraph G [(q.1.1, q.1.2), (q.2.1, q.2.2)], k - 2) ::
           (deleteEdgesGraph G [(q.1.2, q.2.1), (q.2.2, q.1.1)], k - 2) :: rest, false)
      | none =>
        match findHighScoreEdge G with
        | some e =>
          let P := p3PartnersList G e.1 e.2
          let s := P.length
          if k == 0 then (rest, false)
          else if k < s then ((deleteEdgesGraph G [e], k - 1) :: rest, false)
          else
            ((deleteEdgesGraph G [e], k - 1) ::
             (deleteEdgesGraph G P, k - s) :: rest, false)
        | none =>
          if solveLeaf G k then ([], true) else (rest, false)

/-- Unary budget clamped to `edgeCountNat G₀` when `k < edgeCountNat G₀`. -/
@[expose] def clampedBudget (G₀ : Graph) (k : ℕ) : ℕ :=
  ((List.range (edgeCountNat G₀)).filter fun i => decide (i < k)).length

theorem clampedBudget_eq_min (G₀ : Graph) (k : ℕ) :
    clampedBudget G₀ k = min (edgeCountNat G₀) k := by
  unfold clampedBudget
  have hfilt : ∀ m : ℕ, (List.range m).filter (fun j => decide (j < k)) =
      List.range (min m k) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, ih, List.filter_cons, List.filter_nil]
      by_cases hmk : m < k
      · have hmin2 : min m k = m := by omega
        simp [hmk, hmin2, List.range_succ]
      · have hmin : min (m + 1) k = min m k := by omega
        simp [hmk, hmin]
  rw [hfilt, List.length_range]

/-- Initial DFS stack state for input `(G, k)`. -/
@[expose] def ucedFPTInit (x : Graph × ℕ) : UCEDFPTState :=
  let G₀ := normalizeGraph x.1
  let m := edgeCountNat G₀
  if m ≤ x.2 then ([], true) else ([(G₀, clampedBudget G₀ x.2)], false)

/-- Total DFS steps executed on input `(G, k)`. -/
@[expose] def ucedFPTSteps (x : Graph × ℕ) : ℕ :=
  let G₀ := normalizeGraph x.1
  let m := edgeCountNat G₀
  if m ≤ x.2 then 0 else ucedRecBound (clampedBudget G₀ x.2)

/-- Full DFS-based decider for `UCED`. -/
@[expose] def ucedFPTDecider (x : Graph × ℕ) : Bool :=
  (ucedFPTStep^[ucedFPTSteps x] (ucedFPTInit x)).2

/-! ### Section 3: Exactness and Termination of `ucedFPTStep` -/

private def stackPot (S : List (Graph × ℕ)) : ℕ :=
  (S.map fun p => ucedRecBound p.2).sum

private def stateSat (st : UCEDFPTState) : Prop :=
  st.2 = true ∨ ∃ p ∈ st.1, HasUCEDSolution p.1.induced p.2

private def stateNodup (st : UCEDFPTState) : Prop :=
  ∀ p ∈ st.1, p.1.vertices.Nodup

private theorem ucedFPTStep_nodup {st : UCEDFPTState} (hnd : stateNodup st) :
    stateNodup (ucedFPTStep st) := by
  by_cases hacc : st.2 = true
  · simp only [ucedFPTStep, hacc, ↓reduceIte]
    intro _ h; exact absurd h List.not_mem_nil
  · have haccF : st.2 = false := by cases h : st.2 <;> simp_all
    cases hS : st.1 with
    | nil =>
      simp only [ucedFPTStep, haccF, Bool.false_eq_true, ↓reduceIte, hS, List.head?_nil]
      intro _ h; exact absurd h List.not_mem_nil
    | cons p rest =>
      have hp : p.1.vertices.Nodup := hnd p (hS ▸ List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, q.1.vertices.Nodup := fun q hq =>
        hnd q (hS ▸ List.mem_cons_of_mem _ hq)
      simp only [ucedFPTStep, haccF, Bool.false_eq_true, ↓reduceIte, hS,
        List.head?_cons, List.tail_cons]
      cases findInducedC4 p.1 with
      | some q =>
        dsimp only
        by_cases hk2 : p.2 < 2
        · rw [ite_eq_left hk2]; exact hrest
        · rw [ite_eq_right hk2]
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact hp
          · rcases List.mem_cons.mp hr with rfl | hr
            · exact hp
            · exact hrest r hr
      | none =>
        dsimp only
        cases findHighScoreEdge p.1 with
        | some e =>
          dsimp only
          by_cases hk0 : (p.2 == 0) = true
          · rw [ite_eq_left hk0]; exact hrest
          · rw [ite_eq_right hk0]
            by_cases hks : p.2 < (p3PartnersList p.1 e.1 e.2).length
            · rw [ite_eq_left hks]
              intro r hr
              rcases List.mem_cons.mp hr with rfl | hr
              · exact hp
              · exact hrest r hr
            · rw [ite_eq_right hks]
              intro r hr
              rcases List.mem_cons.mp hr with rfl | hr
              · exact hp
              · rcases List.mem_cons.mp hr with rfl | hr
                · exact hp
                · exact hrest r hr
        | none =>
          dsimp only
          by_cases hl : solveLeaf p.1 p.2 = true
          · rw [ite_eq_left hl]
            intro _ h; exact absurd h List.not_mem_nil
          · rw [ite_eq_right hl]; exact hrest

private theorem ucedFPTStep_pot {st : UCEDFPTState} (hnd : stateNodup st) (hne : st.1 ≠ []) :
    stackPot (ucedFPTStep st).1 + 1 ≤ stackPot st.1 := by
  cases hS : st.1 with
  | nil => exact absurd hS hne
  | cons p rest =>
    have hpos : 1 ≤ ucedRecBound p.2 := one_le_ucedRecBound p.2
    change stackPot (ucedFPTStep st).1 + 1 ≤ ucedRecBound p.2 + stackPot rest
    by_cases hacc : st.2 = true
    · simp only [ucedFPTStep, hacc, ↓reduceIte, stackPot, List.map_nil, List.sum_nil]; omega
    · have haccF : st.2 = false := by cases h : st.2 <;> simp_all
      simp only [ucedFPTStep, haccF, Bool.false_eq_true, ↓reduceIte, hS,
        List.head?_cons, List.tail_cons]
      cases findInducedC4 p.1 with
      | some q =>
        dsimp only
        by_cases hk2 : p.2 < 2
        · rw [ite_eq_left hk2]; dsimp only; omega
        · rw [ite_eq_right hk2]
          have hc4 := ucedRecBound_c4_le (show 2 ≤ p.2 by omega)
          simp only [stackPot, List.map_cons, List.sum_cons]
          omega
      | none =>
        dsimp only
        cases he : findHighScoreEdge p.1 with
        | some e =>
          dsimp only
          have hp : p.1.vertices.Nodup := hnd p (hS ▸ List.mem_cons_self ..)
          obtain ⟨hu, hv, _, hsc⟩ := findHighScoreEdge_some_spec hp he
          have hlen : 3 ≤ (p3PartnersList p.1 e.1 e.2).length := by
            rw [(p3PartnersList_spec hp ⟨e.1, hu⟩ ⟨e.2, hv⟩).1]; exact hsc
          by_cases hk0 : (p.2 == 0) = true
          · rw [ite_eq_left hk0]; dsimp only; omega
          · rw [ite_eq_right hk0]
            by_cases hks : p.2 < (p3PartnersList p.1 e.1 e.2).length
            · rw [ite_eq_left hks]
              have hk1 : 1 ≤ p.2 := by simp only [beq_iff_eq] at hk0; omega
              have hstep := ucedRecBound_step_le (p.2 - 1)
              have heq : p.2 - 1 + 1 = p.2 := by omega
              rw [heq] at hstep
              simp only [stackPot, List.map_cons, List.sum_cons]
              omega
            · rw [ite_eq_right hks]
              have hsk : (p3PartnersList p.1 e.1 e.2).length ≤ p.2 := by omega
              have hle := ucedRecBound_score_le hlen hsk
              simp only [stackPot, List.map_cons, List.sum_cons]
              omega
        | none =>
          dsimp only
          by_cases hl : solveLeaf p.1 p.2 = true
          · rw [ite_eq_left hl]; simp only [stackPot, List.map_nil, List.sum_nil]; omega
          · rw [ite_eq_right hl]; dsimp only; omega

private theorem ucedFPTStep_sat {st : UCEDFPTState} (hnd : stateNodup st) :
    stateSat (ucedFPTStep st) ↔ stateSat st := by
  by_cases hacc : st.2 = true
  · simp [ucedFPTStep, stateSat, hacc]
  · have haccF : st.2 = false := by cases h : st.2 <;> simp_all
    cases hS : st.1 with
    | nil => simp [ucedFPTStep, stateSat, hS, haccF]
    | cons p rest =>
      have hp : p.1.vertices.Nodup := hnd p (hS ▸ List.mem_cons_self ..)
      have hsat_st : stateSat st ↔
          HasUCEDSolution p.1.induced p.2 ∨ ∃ r ∈ rest, HasUCEDSolution r.1.induced r.2 := by
        simp [stateSat, haccF, hS]
      rw [hsat_st]
      simp only [ucedFPTStep, haccF, Bool.false_eq_true, ↓reduceIte, hS,
        List.head?_cons, List.tail_cons]
      cases hc4 : findInducedC4 p.1 with
      | some q =>
        dsimp only
        rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩
        obtain ⟨ha, hb, hc, hd, hC4⟩ := findInducedC4_some_spec hc4
        let va : {w // w ∈ p.1.vertices} := ⟨a, ha⟩
        let vb : {w // w ∈ p.1.vertices} := ⟨b, hb⟩
        let vc : {w // w ∈ p.1.vertices} := ⟨c, hc⟩
        let vd : {w // w ∈ p.1.vertices} := ⟨d, hd⟩
        rcases hC4 with ⟨hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne,
          hab, hbc, hcd, hda, hnac, hnbd⟩
        have hC4' : IsInducedC4 p.1.induced va vb vc vd :=
          ⟨hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne, hab, hbc, hcd, hda, hnac, hnbd⟩
        let S1 : Finset (Sym2 {w // w ∈ p.1.vertices}) := {s(va, vb), s(vc, vd)}
        let S2 : Finset (Sym2 {w // w ∈ p.1.vertices}) := {s(vb, vc), s(vd, va)}
        have hS1_ne : s(va, vb) ≠ s(vc, vd) := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hac_ne h1
          · exact had_ne h1
        have hS2_ne : s(vb, vc) ≠ s(vd, va) := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hbd_ne h1
          · exact hab_ne h1.symm
        have hS1_card : S1.card = 2 := Finset.card_pair hS1_ne
        have hS2_card : S2.card = 2 := Finset.card_pair hS2_ne
        have hS1_sub : S1 ⊆ p.1.induced.edgeFinset := by
          intro e he
          simp only [S1, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact p.1.induced.mem_edgeFinset.mpr hab
          · exact p.1.induced.mem_edgeFinset.mpr hcd
        have hS2_sub : S2 ⊆ p.1.induced.edgeFinset := by
          intro e he
          simp only [S2, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact p.1.induced.mem_edgeFinset.mpr hbc
          · exact p.1.induced.mem_edgeFinset.mpr hda
        have hS1_mem : ∀ u v : {w // w ∈ p.1.vertices}, p.1.induced.Adj u v →
            (s(u, v) ∈ S1 ↔ ∃ e ∈ ([(a, b), (c, d)] : List (ℕ × ℕ)),
              (u.1 = e.1 ∧ v.1 = e.2) ∨ (u.1 = e.2 ∧ v.1 = e.1)) := by
          intro u v _
          simp only [S1, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, List.mem_cons,
            List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Subtype.ext_iff]
          rfl
        have hS2_mem : ∀ u v : {w // w ∈ p.1.vertices}, p.1.induced.Adj u v →
            (s(u, v) ∈ S2 ↔ ∃ e ∈ ([(b, c), (d, a)] : List (ℕ × ℕ)),
              (u.1 = e.1 ∧ v.1 = e.2) ∨ (u.1 = e.2 ∧ v.1 = e.1)) := by
          intro u v _
          simp only [S2, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, List.mem_cons,
            List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Subtype.ext_iff]
          rfl
        have hbranch : ∀ F : Finset (Sym2 {w // w ∈ p.1.vertices}),
            IsUniformClusterGraph (p.1.induced.deleteEdges (F : Set _)) → S1 ⊆ F ∨ S2 ⊆ F := by
          intro F huni
          have hcl := (isUniformClusterGraph_iff_cluster_and_regular.mp huni).1
          rcases uced_c4_branching hC4' hcl with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; intro e he
            simp only [S1, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl <;> assumption
          · right; intro e he
            simp only [S2, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl <;> assumption
        by_cases hk2 : p.2 < 2
        · simp only [hk2, ↓reduceIte]
          have hno : ¬ HasUCEDSolution p.1.induced p.2 := by
            rintro ⟨F, _, hFcard, huni⟩
            rcases hbranch F huni with hsub | hsub
            · have := Finset.card_le_card hsub; omega
            · have := Finset.card_le_card hsub; omega
          simp [stateSat, hno]
        · simp only [hk2, ↓reduceIte]
          have hiff1 := hasUCEDSolution_deleteEdgesGraph_iff hS1_sub hS1_mem
            (show S1.card ≤ p.2 by rw [hS1_card]; omega)
          have hiff2 := hasUCEDSolution_deleteEdgesGraph_iff hS2_sub hS2_mem
            (show S2.card ≤ p.2 by rw [hS2_card]; omega)
          rw [hS1_card] at hiff1; rw [hS2_card] at hiff2
          have hsol : HasUCEDSolution p.1.induced p.2 ↔
              HasUCEDSolution (deleteEdgesGraph p.1 [(a, b), (c, d)]).induced (p.2 - 2) ∨
              HasUCEDSolution (deleteEdgesGraph p.1 [(b, c), (d, a)]).induced (p.2 - 2) := by
            rw [hiff1, hiff2]
            constructor
            · rintro ⟨F, hFsub, hFcard, huni⟩
              rcases hbranch F huni with hsub | hsub
              · exact Or.inl ⟨F, hFsub, hsub, hFcard, huni⟩
              · exact Or.inr ⟨F, hFsub, hsub, hFcard, huni⟩
            · rintro (⟨F, hFsub, _, hFcard, huni⟩ | ⟨F, hFsub, _, hFcard, huni⟩)
              · exact ⟨F, hFsub, hFcard, huni⟩
              · exact ⟨F, hFsub, hFcard, huni⟩
          simp only [stateSat, Bool.false_eq_true, false_or, List.mem_cons, exists_eq_or_imp]
          rw [hsol, or_assoc]
      | none =>
        dsimp only
        cases he : findHighScoreEdge p.1 with
        | some e =>
          dsimp only
          rcases e with ⟨u, v⟩
          obtain ⟨hu, hv, huv, hsc⟩ := findHighScoreEdge_some_spec hp he
          let vu : {w // w ∈ p.1.vertices} := ⟨u, hu⟩
          let vv : {w // w ∈ p.1.vertices} := ⟨v, hv⟩
          let S1 : Finset (Sym2 {w // w ∈ p.1.vertices}) := {s(vu, vv)}
          let S2 : Finset (Sym2 {w // w ∈ p.1.vertices}) := p3PartnerEdges p.1.induced vu vv
          have hS1_card : S1.card = 1 := Finset.card_singleton _
          have hS2_card : S2.card = (p3PartnersList p.1 u v).length := by
            rw [card_p3PartnerEdges_eq_edgeScore huv, (p3PartnersList_spec hp vu vv).1]
          have hS1_sub : S1 ⊆ p.1.induced.edgeFinset := by
            intro e' he'
            rw [Finset.mem_singleton.mp he']
            exact p.1.induced.mem_edgeFinset.mpr huv
          have hS2_sub : S2 ⊆ p.1.induced.edgeFinset := p3PartnerEdges_subset_edgeFinset
          have hS1_mem : ∀ x y : {w // w ∈ p.1.vertices}, p.1.induced.Adj x y →
              (s(x, y) ∈ S1 ↔ ∃ d ∈ ([(u, v)] : List (ℕ × ℕ)),
                (x.1 = d.1 ∧ y.1 = d.2) ∨ (x.1 = d.2 ∧ y.1 = d.1)) := by
            intro x y _
            simp only [S1, Finset.mem_singleton, Sym2.eq_iff, List.mem_cons, List.not_mem_nil,
              or_false, exists_eq_left, Subtype.ext_iff]
            rfl
          have hS2_mem := (p3PartnersList_spec hp vu vv).2
          have hbranch : ∀ F : Finset (Sym2 {w // w ∈ p.1.vertices}),
              IsUniformClusterGraph (p.1.induced.deleteEdges (F : Set _)) → S1 ⊆ F ∨ S2 ⊆ F := by
            intro F huni
            have hcl := (isUniformClusterGraph_iff_cluster_and_regular.mp huni).1
            rcases uced_score_branching huv hcl with h1 | h2
            · exact Or.inl (Finset.singleton_subset_iff.mpr h1)
            · exact Or.inr h2
          by_cases hk0 : (p.2 == 0) = true
          · rw [ite_eq_left hk0]
            have hk0' : p.2 = 0 := beq_iff_eq.mp hk0
            have hno : ¬ HasUCEDSolution p.1.induced p.2 := by
              rintro ⟨F, _, hFcard, huni⟩
              rcases hbranch F huni with hsub | hsub
              · have := Finset.card_le_card hsub; omega
              · have := Finset.card_le_card hsub
                rw [hS2_card, (p3PartnersList_spec hp vu vv).1] at this
                dsimp only [vu, vv] at this
                omega
            simp [stateSat, hno]
          · rw [ite_eq_right hk0]
            have hk1 : 1 ≤ p.2 := by simp only [beq_iff_eq] at hk0; omega
            by_cases hks : p.2 < (p3PartnersList p.1 u v).length
            · rw [ite_eq_left hks]
              have hiff1 := hasUCEDSolution_deleteEdgesGraph_iff hS1_sub hS1_mem
                (show S1.card ≤ p.2 by rw [hS1_card]; omega)
              rw [hS1_card] at hiff1
              have hsol : HasUCEDSolution p.1.induced p.2 ↔
                  HasUCEDSolution (deleteEdgesGraph p.1 [(u, v)]).induced (p.2 - 1) := by
                rw [hiff1]
                constructor
                · rintro ⟨F, hFsub, hFcard, huni⟩
                  rcases hbranch F huni with hsub | hsub
                  · exact ⟨F, hFsub, hsub, hFcard, huni⟩
                  · have := Finset.card_le_card hsub; omega
                · rintro ⟨F, hFsub, _, hFcard, huni⟩
                  exact ⟨F, hFsub, hFcard, huni⟩
              simp only [stateSat, Bool.false_eq_true, false_or, List.mem_cons, exists_eq_or_imp]
              rw [hsol]
            · rw [ite_eq_right hks]
              have hsk : (p3PartnersList p.1 u v).length ≤ p.2 := by omega
              have hiff1 := hasUCEDSolution_deleteEdgesGraph_iff hS1_sub hS1_mem
                (show S1.card ≤ p.2 by rw [hS1_card]; omega)
              have hiff2 := hasUCEDSolution_deleteEdgesGraph_iff hS2_sub hS2_mem
                (show S2.card ≤ p.2 by rw [hS2_card]; exact hsk)
              rw [hS1_card] at hiff1; rw [hS2_card] at hiff2
              have hsol : HasUCEDSolution p.1.induced p.2 ↔
                  HasUCEDSolution (deleteEdgesGraph p.1 [(u, v)]).induced (p.2 - 1) ∨
                  HasUCEDSolution (deleteEdgesGraph p.1 (p3PartnersList p.1 u v)).induced
                    (p.2 - (p3PartnersList p.1 u v).length) := by
                rw [hiff1, hiff2]
                constructor
                · rintro ⟨F, hFsub, hFcard, huni⟩
                  rcases hbranch F huni with hsub | hsub
                  · exact Or.inl ⟨F, hFsub, hsub, hFcard, huni⟩
                  · exact Or.inr ⟨F, hFsub, hsub, hFcard, huni⟩
                · rintro (⟨F, hFsub, _, hFcard, huni⟩ | ⟨F, hFsub, _, hFcard, huni⟩)
                  · exact ⟨F, hFsub, hFcard, huni⟩
                  · exact ⟨F, hFsub, hFcard, huni⟩
              simp only [stateSat, Bool.false_eq_true, false_or, List.mem_cons, exists_eq_or_imp]
              rw [hsol, or_assoc]
        | none =>
          dsimp only
          have hC4free := findInducedC4_none_isC4Free hc4
          have hsc2 := findHighScoreEdge_none_isScoreAtMostTwo hp he
          have hleaf := solveLeaf_eq_true_iff hp hC4free hsc2 (k := p.2)
          by_cases hl : solveLeaf p.1 p.2 = true
          · rw [ite_eq_left hl]
            simp [stateSat, hleaf.mp hl]
          · rw [ite_eq_right hl]
            have hno : ¬ HasUCEDSolution p.1.induced p.2 := fun h => hl (hleaf.mpr h)
            simp [stateSat, hno]

private theorem ucedFPTStep_iterate_nodup (t : ℕ) {st : UCEDFPTState} (hnd : stateNodup st) :
    stateNodup (ucedFPTStep^[t] st) := by
  induction t generalizing st with
  | zero => exact hnd
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih (ucedFPTStep_nodup hnd)

private theorem ucedFPTStep_iterate_sat (t : ℕ) {st : UCEDFPTState} (hnd : stateNodup st) :
    stateSat (ucedFPTStep^[t] st) ↔ stateSat st := by
  induction t generalizing st with
  | zero => exact Iff.rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (ucedFPTStep_nodup hnd)).trans (ucedFPTStep_sat hnd)

private theorem ucedFPTStep_iterate_empty (t : ℕ) {st : UCEDFPTState} (hnd : stateNodup st)
    (ht : stackPot st.1 ≤ t) :
    (ucedFPTStep^[t] st).1 = [] := by
  induction t generalizing st with
  | zero =>
    cases hS : st.1 with
    | nil => exact hS
    | cons p rest =>
      have hpos := one_le_ucedRecBound p.2
      simp only [stackPot, hS, List.map_cons, List.sum_cons] at ht
      omega
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    by_cases hne : st.1 = []
    · have hempty : (ucedFPTStep st).1 = [] := by
        unfold ucedFPTStep
        by_cases hacc : st.2 = true <;> simp [hacc, hne]
      exact ih (ucedFPTStep_nodup hnd) (by simp [stackPot, hempty])
    · have hpot := ucedFPTStep_pot hnd hne
      exact ih (ucedFPTStep_nodup hnd) (by omega)

/-- Exactness of `ucedFPTDecider`: `x ∈ UCED ↔ ucedFPTDecider x = true`. -/
theorem ucedFPTDecider_eq_true_iff (x : Graph × ℕ) :
    x ∈ UCED ↔ ucedFPTDecider x = true := by
  let G₀ := normalizeGraph x.1
  have hndG₀ : G₀.vertices.Nodup := by
    rw [normalizeGraph_vertices]; exact List.nodup_range
  have hiso : HasUCEDSolution G₀.induced x.2 ↔ HasUCEDSolution x.1.induced x.2 :=
    ⟨hasUCEDSolution_of_iso (normalizeGraphIso x.1),
     hasUCEDSolution_of_iso (normalizeGraphIso x.1).symm⟩
  change HasUCEDSolution x.1.induced x.2 ↔ ucedFPTDecider x = true
  rw [← hiso]
  unfold ucedFPTDecider ucedFPTSteps ucedFPTInit
  dsimp only
  by_cases hm : edgeCountNat (normalizeGraph x.1) ≤ x.2
  · rw [ite_eq_left hm, ite_eq_left hm, Function.iterate_zero_apply]
    exact ⟨fun _ => rfl, fun _ => hasUCEDSolution_of_edgeCountNat_le hndG₀ hm⟩
  · rw [ite_eq_right hm, ite_eq_right hm]
    have hcb : clampedBudget G₀ x.2 = x.2 := by
      rw [clampedBudget_eq_min]; dsimp only [G₀]; omega
    let st₀ : UCEDFPTState := ([(G₀, clampedBudget G₀ x.2)], false)
    have hnd0 : stateNodup st₀ := by
      intro p hp
      simp only [st₀, List.mem_cons, List.not_mem_nil, or_false] at hp
      rw [hp]; exact hndG₀
    have hpot0 : stackPot st₀.1 = ucedRecBound (clampedBudget G₀ x.2) := by
      simp [st₀, stackPot]
    have hempty := ucedFPTStep_iterate_empty (ucedRecBound (clampedBudget G₀ x.2)) hnd0
      (le_of_eq hpot0)
    have hsat := ucedFPTStep_iterate_sat (ucedRecBound (clampedBudget G₀ x.2)) hnd0
    have hsat_end : stateSat (ucedFPTStep^[ucedRecBound (clampedBudget G₀ x.2)] st₀) ↔
        (ucedFPTStep^[ucedRecBound (clampedBudget G₀ x.2)] st₀).2 = true := by
      unfold stateSat
      rw [hempty]
      simp
    have hsat_start : stateSat st₀ ↔ HasUCEDSolution G₀.induced x.2 := by
      unfold stateSat
      simp [st₀, hcb]
    exact hsat_start.symm.trans (hsat.symm.trans hsat_end)

/-! ### Section 4: Polynomial-Time Computability of Step, Init, and Step Count -/

private theorem graph_vertices_length_le_encGraph (G : Graph) :
    G.vertices.length ≤ (encGraph G).length := by
  have h1 := length_le_length_encList encNat G.vertices
  change G.vertices.length ≤ (encPair (encList encNat) (encList (encPair encNat encNat))
    (G.vertices, G.edges)).length
  rw [length_encPair]
  dsimp only
  omega

private theorem length_encGraph_deleteEdgesGraph_le (G : Graph) (del : List (ℕ × ℕ)) :
    (encGraph (deleteEdgesGraph G del)).length ≤ (encGraph G).length := by
  change (encPair (encList encNat) (encList (encPair encNat encNat))
    (G.vertices, G.edges.filter _)).length ≤
    (encPair (encList encNat) (encList (encPair encNat encNat)) (G.vertices, G.edges)).length
  simp only [length_encPair]
  have hle := ComputableInDegree.length_encList_filter_le (encPair encNat encNat)
    (fun e => !(del.any fun d => (e.1 == d.1 && e.2 == d.2) || (e.1 == d.2 && e.2 == d.1))) G.edges
  omega

private def ucedRecStep (t : (ℕ × ℕ) × ℕ) : (ℕ × ℕ) × ℕ :=
  ((t.1.2, t.2), 1 + t.2 + t.1.1)

private theorem cpt_ucedRecStep :
    ComputableInPolyTime ucedRecStep
      (encPair (encPair encNat encNat) encNat) (encPair (encPair encNat encNat) encNat) := by
  unfold ucedRecStep
  let eT := encPair (encPair encNat encNat) encNat
  have ha : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ => t.1.1) eT encNat :=
    (fst encNat encNat).comp (fst _ _)
  have hb : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ => t.1.2) eT encNat :=
    (snd encNat encNat).comp (fst _ _)
  have hc : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ => t.2) eT encNat := snd _ _
  have hnext : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ => 1 + t.2 + t.1.1) eT encNat :=
    binary_add.comp ((binary_add.comp ((const 1).prod hc)).prod ha)
  exact (hb.prod hc).prod hnext

private theorem ucedRecStep_iterate (k : ℕ) :
    ucedRecStep^[k] ((1, 3), 5) =
      ((ucedRecBound k, ucedRecBound (k + 1)), ucedRecBound (k + 2)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

private theorem encNat_length_lt_pow_uced {m b : ℕ} (h : m < 2 ^ b) : (encNat m).length ≤ b := by
  rw [length_encNat_eq_size]
  exact Nat.size_le.mpr h

private theorem computableInPolyTime_ucedRecBound :
    ComputableInPolyTime ucedRecBound encUnary encNat := by
  let eT := encPair (encPair encNat encNat) encNat
  have hpoly : PolyBounded (fun k : ℕ => (encUnary k).length)
      (fun k : ℕ => 12 * ((encUnary k).length + 4)) :=
    (PolyBounded.const 12).mul (PolyBounded.self.add (PolyBounded.const 4))
  have hiter : ComputableInPolyTime (fun k : ℕ => ucedRecStep^[k] ((1, 3), 5)) encUnary eT :=
    (ComputableInPolyTime.iterate_spec
      (id' (encIn := encUnary))
      (const (encIn := encUnary) (encOut := eT) ((1, 3), 5))
      cpt_ucedRecStep
      (fun _ t st => st = ((ucedRecBound t, ucedRecBound (t + 1)), ucedRecBound (t + 2)))
      (fun _ => rfl)
      (fun _ t _ _ hst => by
        rw [hst]
        simp only [ucedRecStep, ucedRecBound, Nat.add_assoc])
      hpoly
      (fun k t st htk hst => by
        rw [hst]
        have hl : (encUnary k).length = k := List.length_replicate
        rw [hl]
        have h0 : (encNat (ucedRecBound t)).length ≤ k + 3 :=
          encNat_length_lt_pow_uced ((ucedRecBound_lt_two_pow t).trans_le
            (Nat.pow_le_pow_right (by omega) (by omega)))
        have h1 : (encNat (ucedRecBound (t + 1))).length ≤ k + 3 :=
          encNat_length_lt_pow_uced ((ucedRecBound_lt_two_pow (t + 1)).trans_le
            (Nat.pow_le_pow_right (by omega) (by omega)))
        have h2 : (encNat (ucedRecBound (t + 2))).length ≤ k + 3 :=
          encNat_length_lt_pow_uced ((ucedRecBound_lt_two_pow (t + 2)).trans_le
            (Nat.pow_le_pow_right (by omega) (by omega)))
        simp only [eT, length_encPair]
        omega)).1
  have hfst : ComputableInPolyTime (fun k : ℕ => ((ucedRecStep^[k] ((1, 3), 5)).1).1)
      encUnary encNat :=
    (fst encNat encNat).comp ((fst (encPair encNat encNat) encNat).comp hiter)
  exact hfst.of_enc_eq fun k => by
    have h := congrArg (fun t => t.1.1) (ucedRecStep_iterate k)
    exact congrArg encNat h.symm

private theorem computableInPolyTime_clampedBudget :
    ComputableInPolyTime (fun x : Graph × ℕ => clampedBudget (normalizeGraph x.1) x.2)
      encGraphParam encUnary := by
  unfold clampedBudget
  have hm : ComputableInPolyTime (fun x : Graph × ℕ => edgeCountNat (normalizeGraph x.1))
      encGraphParam encUnary :=
    computableInPolyTime_edgeCountNat.comp (computableInPolyTime_normalizeGraph.comp (fst _ _))
  have hr : ComputableInPolyTime
      (fun x : Graph × ℕ => List.range (edgeCountNat (normalizeGraph x.1)))
      encGraphParam (encList encUnary) :=
    ComputableInPolyTime.range.comp hm
  refine (ComputableInPolyTime.length_list encUnary).comp ?_
  refine ComputableInPolyTime.filterWithInput hr ?_
  have hi := unary_to_binary.comp (snd encGraphParam encUnary)
  have hk := (snd encGraph encNat).comp (fst encGraphParam encUnary)
  exact binary_lt.comp (hi.prod hk)

private theorem computableInPolyTime_ucedFPTInit :
    ComputableInPolyTime ucedFPTInit encGraphParam encUCEDState := by
  have hG₀ : ComputableInPolyTime (fun x : Graph × ℕ => normalizeGraph x.1)
      encGraphParam encGraph :=
    computableInPolyTime_normalizeGraph.comp (fst encGraph encNat)
  have hm : ComputableInPolyTime (fun x : Graph × ℕ => edgeCountNat (normalizeGraph x.1))
      encGraphParam encUnary :=
    computableInPolyTime_edgeCountNat.comp hG₀
  have hle : ComputableInPolyTime
      (fun x : Graph × ℕ => decide (edgeCountNat (normalizeGraph x.1) ≤ x.2))
      encGraphParam encBool :=
    binary_le.comp ((unary_to_binary.comp hm).prod (snd encGraph encNat))
  have hcons : ComputableInPolyTime
      (fun x : Graph × ℕ => ([(normalizeGraph x.1, clampedBudget (normalizeGraph x.1) x.2)], false))
      encGraphParam encUCEDState :=
    ((ComputableInPolyTime.cons (encPair encGraph encUnary)).comp
      ((hG₀.prod computableInPolyTime_clampedBudget).prod (const []))).prod (const false)
  exact (ComputableInPolyTime.ite hle (const ([], true)) hcons).of_enc_eq fun x =>
    congrArg encUCEDState (by
      unfold ucedFPTInit
      by_cases h : edgeCountNat (normalizeGraph x.1) ≤ x.2 <;> simp [h])

private theorem computableInPolyTime_ucedFPTSteps :
    ComputableInPolyTime ucedFPTSteps encGraphParam encNat := by
  have hG₀ : ComputableInPolyTime (fun x : Graph × ℕ => normalizeGraph x.1)
      encGraphParam encGraph :=
    computableInPolyTime_normalizeGraph.comp (fst encGraph encNat)
  have hm : ComputableInPolyTime (fun x : Graph × ℕ => edgeCountNat (normalizeGraph x.1))
      encGraphParam encUnary :=
    computableInPolyTime_edgeCountNat.comp hG₀
  have hle : ComputableInPolyTime
      (fun x : Graph × ℕ => decide (edgeCountNat (normalizeGraph x.1) ≤ x.2))
      encGraphParam encBool :=
    binary_le.comp ((unary_to_binary.comp hm).prod (snd encGraph encNat))
  have hrec := computableInPolyTime_ucedRecBound.comp computableInPolyTime_clampedBudget
  exact (ComputableInPolyTime.ite hle (const 0) hrec).of_enc_eq fun x =>
    congrArg encNat (by
      unfold ucedFPTSteps
      by_cases h : edgeCountNat (normalizeGraph x.1) ≤ x.2 <;> simp [h])

private abbrev encUCEDElem : Graph × ℕ ↪ List Bool := encPair encGraph encUnary
private abbrev encUCEDCtx : UCEDFPTState × (Graph × ℕ) ↪ List Bool :=
  encPair encUCEDState encUCEDElem

private def ucedHSBranch (r : (UCEDFPTState × (Graph × ℕ)) × (ℕ × ℕ)) : UCEDFPTState :=
  let G := r.1.2.1
  let k := r.1.2.2
  let rest := r.1.1.1.tail
  let P := p3PartnersList G r.2.1 r.2.2
  let s := P.length
  if k == 0 then (rest, false)
  else if k < s then ((deleteEdgesGraph G [r.2], k - 1) :: rest, false)
  else ((deleteEdgesGraph G [r.2], k - 1) :: (deleteEdgesGraph G P, k - s) :: rest, false)

private theorem cpt_ucedHSBranch :
    ComputableInPolyTime ucedHSBranch
      (encPair encUCEDCtx (encPair encNat encNat)) encUCEDState := by
  let eEdge := encPair encNat encNat
  let eHS := encPair encUCEDCtx eEdge
  have hctx : ComputableInPolyTime (fun r : (UCEDFPTState × (Graph × ℕ)) × (ℕ × ℕ) => r.1)
      eHS encUCEDCtx := fst encUCEDCtx eEdge
  have he : ComputableInPolyTime (fun r : (UCEDFPTState × (Graph × ℕ)) × (ℕ × ℕ) => r.2)
      eHS eEdge := snd encUCEDCtx eEdge
  have hG : ComputableInPolyTime (fun r : (UCEDFPTState × (Graph × ℕ)) × (ℕ × ℕ) => r.1.2.1)
      eHS encGraph := (fst encGraph encUnary).comp ((snd encUCEDState encUCEDElem).comp hctx)
  have hk : ComputableInPolyTime (fun r : (UCEDFPTState × (Graph × ℕ)) × (ℕ × ℕ) => r.1.2.2)
      eHS encUnary := (snd encGraph encUnary).comp ((snd encUCEDState encUCEDElem).comp hctx)
  have hrest : ComputableInPolyTime (fun r : (UCEDFPTState × (Graph × ℕ)) × (ℕ × ℕ) => r.1.1.1.tail)
      eHS (encList encUCEDElem) :=
    (ComputableInPolyTime.listTail encUCEDElem).comp
      ((fst (encList encUCEDElem) encBool).comp ((fst encUCEDState encUCEDElem).comp hctx))
  have hP := computableInPolyTime_p3PartnersList.comp (hG.prod he)
  have hs := (ComputableInPolyTime.length_list eEdge).comp hP
  have hsing := (ComputableInPolyTime.cons eEdge).comp (he.prod (const []))
  have hdel1 := computableInPolyTime_deleteEdgesGraph.comp (hG.prod hsing)
  have hdelP := computableInPolyTime_deleteEdgesGraph.comp (hG.prod hP)
  have hk1 := ComputableInPolyTime.unary_sub' hk (const 1)
  have hks := ComputableInPolyTime.unary_sub' hk hs
  have hch1 :=
    ((ComputableInPolyTime.cons encUCEDElem).comp ((hdel1.prod hk1).prod hrest)).prod
      (const (encOut := encBool) false)
  have hch2 :=
    ((ComputableInPolyTime.cons encUCEDElem).comp
      ((hdel1.prod hk1).prod
        ((ComputableInPolyTime.cons encUCEDElem).comp ((hdelP.prod hks).prod hrest)))).prod
      (const (encOut := encBool) false)
  have hk0 := ComputableInPolyTime.unary_beq hk (const 0)
  have hlt := ComputableInPolyTime.unary_lt' hk hs
  exact (ComputableInPolyTime.ite hk0 (hrest.prod (const (encOut := encBool) false))
    (ComputableInPolyTime.ite hlt hch1 hch2)).of_enc_eq fun r =>
    congrArg encUCEDState (by
      unfold ucedHSBranch
      by_cases h1 : (r.1.2.2 == 0) = true
      · simp [h1]
      · by_cases h2 : r.1.2.2 < (p3PartnersList r.1.2.1 r.2.1 r.2.2).length <;>
          simp [h1, h2])

private def ucedC4Branch (r : (UCEDFPTState × (Graph × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) :
    UCEDFPTState :=
  if r.1.2.2 < 2 then (r.1.1.1.tail, false)
  else
    ((deleteEdgesGraph r.1.2.1 [(r.2.1.1, r.2.1.2), (r.2.2.1, r.2.2.2)], r.1.2.2 - 2) ::
     (deleteEdgesGraph r.1.2.1 [(r.2.1.2, r.2.2.1), (r.2.2.2, r.2.1.1)], r.1.2.2 - 2) ::
     r.1.1.1.tail, false)

private theorem cpt_ucedC4Branch :
    ComputableInPolyTime ucedC4Branch
      (encPair encUCEDCtx (encPair (encPair encNat encNat) (encPair encNat encNat)))
      encUCEDState := by
  let eEdge := encPair encNat encNat
  let eQ := encPair eEdge eEdge
  have hctx := fst encUCEDCtx eQ
  have hq := snd encUCEDCtx eQ
  have hG := (fst encGraph encUnary).comp ((snd encUCEDState encUCEDElem).comp hctx)
  have hk := (snd encGraph encUnary).comp ((snd encUCEDState encUCEDElem).comp hctx)
  have hrest := (ComputableInPolyTime.listTail encUCEDElem).comp
    ((fst (encList encUCEDElem) encBool).comp ((fst encUCEDState encUCEDElem).comp hctx))
  have ha := (fst encNat encNat).comp ((fst eEdge eEdge).comp hq)
  have hb := (snd encNat encNat).comp ((fst eEdge eEdge).comp hq)
  have hc := (fst encNat encNat).comp ((snd eEdge eEdge).comp hq)
  have hd := (snd encNat encNat).comp ((snd eEdge eEdge).comp hq)
  have hl1 := (ComputableInPolyTime.cons eEdge).comp
    ((ha.prod hb).prod ((ComputableInPolyTime.cons eEdge).comp ((hc.prod hd).prod (const []))))
  have hl2 := (ComputableInPolyTime.cons eEdge).comp
    ((hb.prod hc).prod ((ComputableInPolyTime.cons eEdge).comp ((hd.prod ha).prod (const []))))
  have hd1 := computableInPolyTime_deleteEdgesGraph.comp (hG.prod hl1)
  have hd2 := computableInPolyTime_deleteEdgesGraph.comp (hG.prod hl2)
  have hk2 := ComputableInPolyTime.unary_sub' hk (const 2)
  have hpush :=
    ((ComputableInPolyTime.cons encUCEDElem).comp
      ((hd1.prod hk2).prod
        ((ComputableInPolyTime.cons encUCEDElem).comp ((hd2.prod hk2).prod hrest)))).prod
      (const (encOut := encBool) false)
  exact (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hk (const 2))
    (hrest.prod (const (encOut := encBool) false)) hpush).of_enc_eq fun r =>
    congrArg encUCEDState (by unfold ucedC4Branch; by_cases h : r.1.2.2 < 2 <;> simp [h])

private def ucedLeafStep (q : UCEDFPTState × (Graph × ℕ)) : UCEDFPTState :=
  if solveLeaf q.2.1 q.2.2 = true then ([], true) else (q.1.1.tail, false)

private theorem cpt_ucedLeafStep :
    ComputableInPolyTime ucedLeafStep encUCEDCtx encUCEDState := by
  let eStack := encList encUCEDElem
  have hrest : ComputableInPolyTime (fun q : UCEDFPTState × (Graph × ℕ) => q.1.1.tail)
      encUCEDCtx eStack :=
    (ComputableInPolyTime.listTail encUCEDElem).comp
      ((fst eStack encBool).comp (fst encUCEDState encUCEDElem))
  exact (ComputableInPolyTime.ite
    (computableInPolyTime_solveLeaf.comp (snd encUCEDState encUCEDElem))
    (const ([], true))
    (hrest.prod (const (encOut := encBool) false))).of_enc_eq fun q =>
    congrArg encUCEDState rfl

private def ucedNoC4Step (q : UCEDFPTState × (Graph × ℕ)) : UCEDFPTState :=
  (findHighScoreEdge q.2.1).elim (ucedLeafStep q) (fun e => ucedHSBranch (q, e))

private theorem cpt_ucedNoC4Step :
    ComputableInPolyTime ucedNoC4Step encUCEDCtx encUCEDState := by
  have hG : ComputableInPolyTime (fun q : UCEDFPTState × (Graph × ℕ) => q.2.1)
      encUCEDCtx encGraph :=
    (fst encGraph encUnary).comp (snd encUCEDState encUCEDElem)
  have hfindHS : ComputableInPolyTime
      (fun q : UCEDFPTState × (Graph × ℕ) => findHighScoreEdge q.2.1)
      encUCEDCtx (encOption (encPair encNat encNat)) :=
    computableInPolyTime_findHighScoreEdge.comp hG
  exact (ComputableInPolyTime.optionElimWithInput
    (body := fun a b => ucedHSBranch (a, b)) hfindHS cpt_ucedLeafStep cpt_ucedHSBranch).of_enc_eq
    fun q => congrArg encUCEDState rfl

private def ucedSomeStep (q : UCEDFPTState × (Graph × ℕ)) : UCEDFPTState :=
  (findInducedC4 q.2.1).elim (ucedNoC4Step q) (fun c4 => ucedC4Branch (q, c4))

private theorem cpt_ucedSomeStep :
    ComputableInPolyTime ucedSomeStep encUCEDCtx encUCEDState := by
  have hG : ComputableInPolyTime (fun q : UCEDFPTState × (Graph × ℕ) => q.2.1)
      encUCEDCtx encGraph :=
    (fst encGraph encUnary).comp (snd encUCEDState encUCEDElem)
  have hfindC4 : ComputableInPolyTime
      (fun q : UCEDFPTState × (Graph × ℕ) => findInducedC4 q.2.1)
      encUCEDCtx (encOption (encPair (encPair encNat encNat) (encPair encNat encNat))) :=
    computableInPolyTime_findInducedC4.comp hG
  exact (ComputableInPolyTime.optionElimWithInput
    (body := fun a b => ucedC4Branch (a, b)) hfindC4 cpt_ucedNoC4Step cpt_ucedC4Branch).of_enc_eq
    fun q => congrArg encUCEDState rfl

private theorem ucedFPTStep_eq_opt (st : UCEDFPTState) :
    ucedFPTStep st =
      if st.2 = true then ([], true)
      else st.1.head?.elim ([], false) fun p => ucedSomeStep (st, p) := by
  unfold ucedFPTStep ucedSomeStep ucedNoC4Step ucedLeafStep
  by_cases h : st.2 = true
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    cases st.1.head? with
    | none => rfl
    | some p =>
      dsimp only [Option.elim]
      cases findInducedC4 p.1 with
      | some q => rfl
      | none =>
        dsimp only [Option.elim]
        cases findHighScoreEdge p.1 with
        | some e => rfl
        | none => rfl

private theorem computableInPolyTime_ucedFPTStep :
    ComputableInPolyTime ucedFPTStep encUCEDState encUCEDState := by
  let eStack := encList encUCEDElem
  have hacc : ComputableInPolyTime (fun st : UCEDFPTState => st.2) encUCEDState encBool :=
    snd eStack encBool
  have hhd : ComputableInPolyTime (fun st : UCEDFPTState => st.1.head?)
      encUCEDState (encOption encUCEDElem) :=
    (ComputableInPolyTime.head? encUCEDElem).comp (fst eStack encBool)
  have hmain := ComputableInPolyTime.optionElimWithInput
    (body := fun st p => ucedSomeStep (st, p))
    hhd (const ([], false)) cpt_ucedSomeStep
  exact (ComputableInPolyTime.ite hacc (const ([], true)) hmain).of_enc_eq fun st =>
    congrArg encUCEDState (ucedFPTStep_eq_opt st)

/-! ### Section 5: Polynomial State-Size Invariant & `O*(1.47^k)` Certification -/

private def ucedStateInv (G₀ : Graph) (k₀ : ℕ) (st : UCEDFPTState) : Prop :=
  (∀ p ∈ st.1, (encGraph p.1).length ≤ (encGraph G₀).length) ∧
  (∀ i (hi : i < st.1.length), (st.1[i]).2 + (st.1.length - 1 - i) ≤ k₀)

private theorem ucedStateInv_step {G₀ : Graph} {k₀ : ℕ} {st : UCEDFPTState}
    (hinv : ucedStateInv G₀ k₀ st) :
    ucedStateInv G₀ k₀ (ucedFPTStep st) := by
  rcases hinv with ⟨hglen, hchain⟩
  by_cases hacc : st.2 = true
  · simp only [ucedFPTStep, hacc, ↓reduceIte]
    exact ⟨fun _ h => absurd h List.not_mem_nil, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  · have haccF : st.2 = false := by cases h : st.2 <;> simp_all
    cases hS : st.1 with
    | nil =>
      simp only [ucedFPTStep, haccF, Bool.false_eq_true, ↓reduceIte, hS, List.head?_nil]
      exact ⟨fun _ h => absurd h List.not_mem_nil, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | cons p rest =>
      have hp_len : (encGraph p.1).length ≤ (encGraph G₀).length :=
        hglen p (hS ▸ List.mem_cons_self ..)
      have hrest_len : ∀ q ∈ rest, (encGraph q.1).length ≤ (encGraph G₀).length := fun q hq =>
        hglen q (hS ▸ List.mem_cons_of_mem _ hq)
      have htop : p.2 + rest.length ≤ k₀ := by
        have h0 := hchain 0 (by simp [hS])
        simpa [hS] using h0
      have hrest_chain : ∀ i (hi : i < rest.length), rest[i].2 + (rest.length - 1 - i) ≤ k₀ := by
        intro i hi
        have h := hchain (i + 1) (by simp [hS, hi])
        simp only [hS, List.length_cons, List.getElem_cons_succ] at h
        omega
      have hpush1 : ∀ G' k', (encGraph G').length ≤ (encGraph G₀).length → k' ≤ p.2 →
          ucedStateInv G₀ k₀ ((G', k') :: rest, false) := by
        intro G' k' hGl hk'
        refine ⟨fun q hq => ?_, fun i hi => ?_⟩
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact hGl
          · exact hrest_len q hq
        · cases i with
          | zero => simp only [List.getElem_cons_zero, List.length_cons]; omega
          | succ j =>
            have hj : j < rest.length := by simp only [List.length_cons] at hi; omega
            have := hrest_chain j hj
            simp only [List.getElem_cons_succ, List.length_cons]
            omega
      have hpush2 : ∀ G1 G2 k1 k2,
          (encGraph G1).length ≤ (encGraph G₀).length →
          (encGraph G2).length ≤ (encGraph G₀).length →
          k1 + 1 ≤ p.2 → k2 ≤ p.2 →
          ucedStateInv G₀ k₀ ((G1, k1) :: (G2, k2) :: rest, false) := by
        intro G1 G2 k1 k2 hG1 hG2 hk1 hk2
        refine ⟨fun q hq => ?_, fun i hi => ?_⟩
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact hG1
          · rcases List.mem_cons.mp hq with rfl | hq
            · exact hG2
            · exact hrest_len q hq
        · cases i with
          | zero => simp only [List.getElem_cons_zero, List.length_cons]; omega
          | succ i1 =>
            cases i1 with
            | zero =>
              simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.length_cons]
              omega
            | succ j =>
              have hj : j < rest.length := by simp only [List.length_cons] at hi; omega
              have := hrest_chain j hj
              simp only [List.getElem_cons_succ, List.length_cons]
              omega
      simp only [ucedFPTStep, haccF, Bool.false_eq_true, ↓reduceIte, hS,
        List.head?_cons, List.tail_cons]
      cases findInducedC4 p.1 with
      | some q =>
        dsimp only
        by_cases hk2 : p.2 < 2
        · rw [ite_eq_left hk2]; exact ⟨hrest_len, hrest_chain⟩
        · rw [ite_eq_right hk2]
          exact hpush2 _ _ (p.2 - 2) (p.2 - 2)
            ((length_encGraph_deleteEdgesGraph_le _ _).trans hp_len)
            ((length_encGraph_deleteEdgesGraph_le _ _).trans hp_len)
            (by omega) (by omega)
      | none =>
        dsimp only
        cases findHighScoreEdge p.1 with
        | some e =>
          dsimp only
          by_cases hk0 : (p.2 == 0) = true
          · rw [ite_eq_left hk0]; exact ⟨hrest_len, hrest_chain⟩
          · rw [ite_eq_right hk0]
            have hk1 : 1 ≤ p.2 := by simp only [beq_iff_eq] at hk0; omega
            by_cases hks : p.2 < (p3PartnersList p.1 e.1 e.2).length
            · rw [ite_eq_left hks]
              exact hpush1 _ (p.2 - 1)
                ((length_encGraph_deleteEdgesGraph_le _ _).trans hp_len) (by omega)
            · rw [ite_eq_right hks]
              exact hpush2 _ _ (p.2 - 1) (p.2 - (p3PartnersList p.1 e.1 e.2).length)
                ((length_encGraph_deleteEdgesGraph_le _ _).trans hp_len)
                ((length_encGraph_deleteEdgesGraph_le _ _).trans hp_len)
                (by omega) (by omega)
        | none =>
          dsimp only
          by_cases hl : solveLeaf p.1 p.2 = true
          · rw [ite_eq_left hl]
            exact ⟨fun _ h => absurd h List.not_mem_nil,
              fun i hi => absurd hi (Nat.not_lt_zero i)⟩
          · rw [ite_eq_right hl]; exact ⟨hrest_len, hrest_chain⟩

private theorem ucedStateInv_iterate (x : Graph × ℕ) (t : ℕ) :
    ucedStateInv (normalizeGraph x.1) (edgeCountNat (normalizeGraph x.1))
      (ucedFPTStep^[t] (ucedFPTInit x)) := by
  have hinit : ucedStateInv (normalizeGraph x.1) (edgeCountNat (normalizeGraph x.1))
      (ucedFPTInit x) := by
    unfold ucedFPTInit
    dsimp only
    by_cases hm : edgeCountNat (normalizeGraph x.1) ≤ x.2
    · simp only [hm, ↓reduceIte]
      exact ⟨fun _ h => absurd h List.not_mem_nil, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · simp only [hm, ↓reduceIte]
      refine ⟨fun p hp => ?_, fun i hi => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rw [hp]
      · have hi0 : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
        subst hi0
        simp only [List.getElem_cons_zero, List.length_cons, List.length_nil]
        rw [clampedBudget_eq_min]
        omega
  induction t with
  | zero => exact hinit
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ucedStateInv_step ih

private theorem edgeCountNat_le_sq (G : Graph) :
    edgeCountNat G ≤ G.vertices.length * G.vertices.length := by
  simp_rw [edgeCountNat_def]
  rw [List.length_flatMap]
  have hle : ∀ x ∈ G.vertices.map (fun u =>
      (G.vertices.filter fun v => decide (u < v) && G.adjBool u v).length),
      x ≤ G.vertices.length := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨u, _, rfl⟩ := hx
    exact List.length_filter_le _ _
  have hsum := List.sum_le_length_nsmul _ G.vertices.length hle
  simpa only [List.length_map, smul_eq_mul] using hsum

private theorem encUCEDState_length_le_of_inv {G₀ : Graph} {k₀ : ℕ} {st : UCEDFPTState}
    (hinv : ucedStateInv G₀ k₀ st) :
    (encUCEDState st).length ≤ 2 * ((k₀ + 1) * (4 * (encGraph G₀).length + 2 * k₀ + 3)) + 2 := by
  rcases hinv with ⟨hglen, hchain⟩
  have hSlen : st.1.length ≤ k₀ + 1 := by
    cases h : st.1 with
    | nil => simp
    | cons _ _ =>
      have h0 := hchain 0 (by simp [h])
      simp only [h, List.length_cons] at h0 ⊢
      omega
  have hel : ∀ p ∈ st.1,
      (encPair encGraph encUnary p).length ≤ 2 * (encGraph G₀).length + k₀ + 1 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have h1 := hglen _ hp
    have h2 := hchain i hi
    have h3 : (encUnary (st.1[i]).2).length = (st.1[i]).2 := by
      change (List.replicate _ true).length = _; exact List.length_replicate
    rw [length_encPair, h3]
    omega
  have hlist := length_encList_le (encPair encGraph encUnary) st.1 hel
  have hbool : (encBool st.2).length = 1 := rfl
  unfold encUCEDState
  rw [length_encPair, hbool]
  have h1 : st.1.length * (2 * (2 * (encGraph G₀).length + k₀ + 1) + 1) ≤
      (k₀ + 1) * (4 * (encGraph G₀).length + 2 * k₀ + 3) := by
    have : 2 * (2 * (encGraph G₀).length + k₀ + 1) + 1 =
        4 * (encGraph G₀).length + 2 * k₀ + 3 := by omega
    rw [this]
    exact Nat.mul_le_mul_right _ hSlen
  omega

/-- **Theorem `\ref{FPT-UCED}` (`O*(1.47^k)` multi-tape TM bound)**: Uniform Cluster Edge
Deletion (`UCED`) is decidable on a multi-tape Turing machine in time `O(1.47^k * |x|^e)`. -/
theorem uced_decidableInExpTime_147 :
    DecidableInExpTime UCED encGraphParam Prod.snd (Real.logb 2 (147 / 100)) := by
  obtain ⟨dn, _, hn⟩ := computableInPolyTime_ucedFPTSteps.exists_degree
  obtain ⟨di, _, hi⟩ := computableInPolyTime_ucedFPTInit.exists_degree
  obtain ⟨ds, _, hs⟩ := computableInPolyTime_ucedFPTStep.exists_degree
  have hreadPT : ComputableInPolyTime (fun st : UCEDFPTState => st.2) encUCEDState encBool :=
    snd _ _
  obtain ⟨da, _, ha⟩ := hreadPT.exists_degree
  let L : Graph × ℕ → ℕ := fun x => 16 * ((encGraphParam x).length + 1) ^ 3
  have hL_ge : ∀ x : Graph × ℕ, (encGraph (normalizeGraph x.1)).length ≤ L x := by
    intro x
    have h1 := length_encGraph_normalizeGraph_le x.1
    have h2 : x.1.distinctVertices.length ≤ x.1.vertices.length := by
      rw [Graph.length_distinctVertices]; exact List.toFinset_card_le x.1.vertices
    have h3 := graph_vertices_length_le_encGraph x.1
    have h4 : (encGraph x.1).length ≤ (encGraphParam x).length := by
      simp_rw [encGraphParam_def]; rw [length_encPair]; omega
    exact le_trans h1 (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 3))
  have hm_le : ∀ x : Graph × ℕ, edgeCountNat (normalizeGraph x.1) ≤ L x * L x := by
    intro x
    have h1 := edgeCountNat_le_sq (normalizeGraph x.1)
    have h2 := graph_vertices_length_le_encGraph (normalizeGraph x.1)
    have h3 := hL_ge x
    exact le_trans h1 (Nat.mul_le_mul (le_trans h2 h3) (le_trans h2 h3))
  let B : Graph × ℕ → ℕ :=
    fun x => 2 * ((L x * L x + 1) * (4 * L x + 2 * (L x * L x) + 3)) + 2
  have hstate : ∀ x t, t ≤ ucedFPTSteps x →
      (encUCEDState (ucedFPTStep^[t] (ucedFPTInit x))).length ≤ B x := by
    intro x t _
    have hinv := ucedStateInv_iterate x t
    have hle := encUCEDState_length_le_of_inv hinv
    have hG := hL_ge x
    have hm := hm_le x
    dsimp only [B]
    have hmul := Nat.mul_le_mul (Nat.add_le_add_right hm 1)
      (show 4 * (encGraph (normalizeGraph x.1)).length +
          2 * edgeCountNat (normalizeGraph x.1) + 3 ≤ 4 * L x + 2 * (L x * L x) + 3 by omega)
    omega
  let R : Graph × ℕ → ℕ := fun x => (B x + 1) ^ ds
  have hround : ∀ x t, t ≤ ucedFPTSteps x →
      ((encUCEDState (ucedFPTStep^[t] (ucedFPTInit x))).length + 1) ^ ds ≤ R x :=
    fun x t ht => Nat.pow_le_pow_left (Nat.add_le_add_right (hstate x t ht) 1) ds
  have hiter := ha.inO.comp (ComputableInO.iterate hn.inO hi.inO hs.inO hround hround hstate)
  have hsteps_len : ∀ x : Graph × ℕ, (encNat (ucedFPTSteps x)).length ≤ L x * L x + 1 := by
    intro x
    have hm := hm_le x
    unfold ucedFPTSteps
    dsimp only
    by_cases hle : edgeCountNat (normalizeGraph x.1) ≤ x.2
    · simp only [hle, ↓reduceIte, length_encNat_eq_size]; simp
    · simp only [hle, ↓reduceIte]
      have hlt : ucedRecBound (clampedBudget (normalizeGraph x.1) x.2) < 2 ^ (L x * L x + 1) := by
        have h1 := ucedRecBound_lt_two_pow (clampedBudget (normalizeGraph x.1) x.2)
        have hcb : clampedBudget (normalizeGraph x.1) x.2 ≤ L x * L x := by
          rw [clampedBudget_eq_min]; omega
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
      exact encNat_length_lt_pow_uced hlt
  have hsteps_real : ∀ x : Graph × ℕ,
      ((ucedFPTSteps x : ℝ) + 1) ≤ 3 * (147 / 100 : ℝ) ^ x.2 := by
    intro x
    unfold ucedFPTSteps
    dsimp only
    by_cases hm : edgeCountNat (normalizeGraph x.1) ≤ x.2
    · simp only [hm, ↓reduceIte]
      have h1 : (1 : ℝ) ≤ (147 / 100 : ℝ) ^ x.2 := one_le_pow₀ (by norm_num)
      push_cast; linarith
    · simp only [hm, ↓reduceIte]
      have hcb : clampedBudget (normalizeGraph x.1) x.2 = x.2 := by
        rw [clampedBudget_eq_min]; omega
      rw [hcb]
      exact ucedRecBound_real_le x.2
  have hpoly : PolyBounded (fun x => (encGraphParam x).length)
      (fun x =>
        ((encGraphParam x).length + 1) ^ dn + ((encGraphParam x).length + 1) ^ di +
        (B x + 1) ^ da +
        3 * (R x + B x + (L x * L x + 2) ^ 2)) := by
    dsimp only [R, B, L]
    growth_poly
  obtain ⟨Cp, Ep, hCp⟩ := hpoly.exists_le
  refine DecidableInExpTime.of_computableInO hiter
    (fun x => ucedFPTDecider_eq_true_iff x) Cp Ep fun x => ?_
  have hrpow : (2 : ℝ) ^ (Real.logb 2 (147 / 100) * (x.2 : ℝ)) = (147 / 100 : ℝ) ^ x.2 := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast]
  rw [hrpow]
  have hst := hstate x (ucedFPTSteps x) le_rfl
  have hda : ((encUCEDState (ucedFPTStep^[ucedFPTSteps x] (ucedFPTInit x))).length + 1) ^ da ≤
      (B x + 1) ^ da :=
    Nat.pow_le_pow_left (Nat.add_le_add_right hst 1) da
  have hsl : ((encNat (ucedFPTSteps x)).length + 1) ^ 2 ≤ (L x * L x + 2) ^ 2 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (hsteps_len x) 1) 2
  set A1 : ℕ := ((encGraphParam x).length + 1) ^ dn + ((encGraphParam x).length + 1) ^ di +
    (B x + 1) ^ da
  set A2 : ℕ := R x + B x + (L x * L x + 2) ^ 2
  set P : ℝ := (147 / 100 : ℝ) ^ x.2
  have hPge : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hstep_le :
      (((encGraphParam x).length + 1) ^ dn + ((encGraphParam x).length + 1) ^ di +
        (ucedFPTSteps x + 1) * (R x + B x + ((encNat (ucedFPTSteps x)).length + 1) ^ 2)) +
        ((encUCEDState (ucedFPTStep^[ucedFPTSteps x] (ucedFPTInit x))).length + 1) ^ da ≤
      A1 + (ucedFPTSteps x + 1) * A2 := by
    have hmul := Nat.mul_le_mul_left (ucedFPTSteps x + 1) (Nat.add_le_add_left hsl (R x + B x))
    dsimp only [A1, A2]; omega
  have hstep_r :
      (((((encGraphParam x).length + 1) ^ dn + ((encGraphParam x).length + 1) ^ di +
        (ucedFPTSteps x + 1) * (R x + B x + ((encNat (ucedFPTSteps x)).length + 1) ^ 2)) +
        ((encUCEDState (ucedFPTStep^[ucedFPTSteps x] (ucedFPTInit x))).length + 1) ^ da : ℕ) : ℝ) ≤
      (A1 : ℝ) + ((ucedFPTSteps x : ℝ) + 1) * (A2 : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr hstep_le
    push_cast at this ⊢
    exact this
  have h1 : (A1 : ℝ) ≤ (A1 : ℝ) * P := le_mul_of_one_le_right (Nat.cast_nonneg _) hPge
  have h2 : ((ucedFPTSteps x : ℝ) + 1) * (A2 : ℝ) ≤ (3 * (A2 : ℝ)) * P := by
    have h := mul_le_mul_of_nonneg_right (hsteps_real x) (Nat.cast_nonneg A2)
    linarith
  have h3 : (A1 : ℝ) + 3 * (A2 : ℝ) ≤ (Cp : ℝ) * (((encGraphParam x).length : ℝ) + 1) ^ Ep := by
    have h := Nat.cast_le (α := ℝ).mpr (hCp x)
    dsimp only [A1, A2] at ⊢
    push_cast at h ⊢
    exact h
  have h4 : ((A1 : ℝ) + 3 * (A2 : ℝ)) * P ≤
      ((Cp : ℝ) * (((encGraphParam x).length : ℝ) + 1) ^ Ep) * P :=
    mul_le_mul_of_nonneg_right h3 (by linarith)
  calc
    (((((encGraphParam x).length + 1) ^ dn + ((encGraphParam x).length + 1) ^ di +
      (ucedFPTSteps x + 1) * (R x + B x + ((encNat (ucedFPTSteps x)).length + 1) ^ 2)) +
      ((encUCEDState (ucedFPTStep^[ucedFPTSteps x] (ucedFPTInit x))).length + 1) ^ da : ℕ) : ℝ)
      ≤ (A1 : ℝ) + ((ucedFPTSteps x : ℝ) + 1) * (A2 : ℝ) := hstep_r
    _ ≤ (A1 : ℝ) * P + (3 * (A2 : ℝ)) * P := add_le_add h1 h2
    _ = ((A1 : ℝ) + 3 * (A2 : ℝ)) * P := by ring
    _ ≤ ((Cp : ℝ) * (((encGraphParam x).length : ℝ) + 1) ^ Ep) * P := h4
    _ = (Cp : ℝ) * (P * (((encGraphParam x).length : ℝ) + 1) ^ Ep) := by ring

/-- **Theorem `\ref{FPT-UCED}` (FPT membership)**: Uniform Cluster Edge Deletion (`UCED`) is
fixed-parameter tractable when parameterized by the deletion budget `k`. -/
theorem uced_mem_FPT : UCED ∈ FPT encGraphParam Prod.snd :=
  uced_decidableInExpTime_147.mem_FPT

end Papers.arxiv_2404_10023
