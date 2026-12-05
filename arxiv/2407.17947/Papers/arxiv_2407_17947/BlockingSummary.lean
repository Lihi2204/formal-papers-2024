module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Berkholz, Moritz Lichter, Harry
   Vinall-Smeeth, "Supercritical Size-Width Tree-Like Resolution Trade-Offs for Graph
   Isomorphism", arXiv:2407.17947, https://arxiv.org/abs/2407.17947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17947.CylindricalGridSweep
public import Papers.arxiv_2407_17947.RoadblocksLowerBound
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Blocking Compressed Cops-and-Robber Lower Bound and Summary Theorem

This module completes Section 6.2 and Appendix D of Christoph Berkholz, Moritz Lichter, and Harry
Vinall-Smeeth, *Supercritical Size-Width Tree-Like Resolution Trade-Offs for Graph Isomorphism*
(`arXiv:2407.17947`), completely unconditionally under standard Lean axioms:

- **Lemma `lem:compression-lower-bound-blocking`** (`compression_lower_bound_blocking_gen`,
  `compression_lower_bound_blocking`, and `compression_lower_bound_blocking_t1`): an `Ω(J)`-round
  robber strategy in the compressed and blocking `(k + t)`-Cops and Robber game covering both
  the robust regime `1 ≤ t ≤ 2k/5 - 1` and the sharp `t = 1, k ≥ 3` regime.
- **Theorem `thm:compression-blocking-summary`** (`compression_blocking_summary_of_w`,
  `compression_blocking_summary`, and `compression_blocking_summary_t1`): colored graphs of order
  `Θ(w^{t+1})` and color class size `8` with no connected twins that are distinguished in `k + 1`
  pebbles yet indistinguishable for `Ω(w ^ k)` rounds in the `(k + t)`-pebble game with blocking.

## Main results

- `Papers.arxiv_2407_17947.compression_lower_bound_blocking`,
  `Papers.arxiv_2407_17947.compression_lower_bound_blocking_t1`
  (Lemma `lem:compression-lower-bound-blocking`)
- `Papers.arxiv_2407_17947.compression_blocking_summary`,
  `Papers.arxiv_2407_17947.compression_blocking_summary_t1`
  (Theorem `thm:compression-blocking-summary`)
-/

public section

namespace Papers.arxiv_2407_17947

/-! ### Lemma `lem:compression-lower-bound-blocking` -/

section BlockingLowerBoundStrategy

/-- Unified blocking lower bound for **Lemma `lem:compression-lower-bound-blocking`** covering both
the robust range `5 * t + 5 ≤ 2 * k` (`1 ≤ t ≤ 2k/5 - 1`) and the sharp non-robust case
`t = 1, k ≥ 3` (Theorem 1):
the robber starting on `colCapEdge P.hk j₀` strictly inside LeftEnd or RightEnd wins
`(P.intLen / 2 - 12 * k) / ((3 * k + 3) * (2 * k - 1))` rounds (`= Ω(J)`) of the compressed and
blocking `(k + t)`-Cops and Robber game. -/
theorem compression_lower_bound_blocking_gen {k t : ℕ} (P : GridCompParams k t)
    (ht_regime : 5 * t + 5 ≤ 2 * k ∨ t = 1)
    (j₀ : Fin P.totalLen)
    (hj₀ : (0 < j₀.val ∧ j₀.val < P.fLen) ∨
           (P.fLen + P.intLen ≤ j₀.val ∧ j₀.val + 1 < P.totalLen)) :
    RobberBlockingWins (cylGrid k P.totalLen) P.gridComp
      ((P.intLen / 2 - 12 * k) / ((3 * k + 3) * (2 * k - 1)))
      (fun _ : Fin (k + t) ↦ none) (colCapEdge P.hk j₀) := by
  classical
  have hk := P.hk
  have ht1 := P.ht1
  have htk := P.htk
  have hJ := P.fullPeriod_pos
  have htot := P.totalLen_eq
  have hf := P.fLen_eq
  let D : ℕ := 2 * k - 1
  let stepDrop : ℕ := (3 * k + 3) * D
  let maxRounds : ℕ := (P.intLen / 2 - 12 * k) / stepDrop
  let endRef (side : Bool) : ℕ := if side then P.intLen else 0
  let inEnd (side : Bool) (j : Fin P.totalLen) : Prop :=
    if side then P.fLen + P.intLen ≤ j.val ∧ j.val + 1 < P.totalLen
    else 0 < j.val ∧ j.val < P.fLen
  -- Cardinality helpers for `boardClasses`:
  have hcard_B : ∀ B : CRBlockingPos (k + t) (GridPos k P.totalLen),
      (boardClasses P B).card ≤ k + t := fun B ↦ by
    let f : Fin (k + t) → Finset (GridClass P) := fun p ↦
      match B p with
      | none => ∅
      | some (.cop u) => {gridClass P u}
      | some (.roadblock u _) => {gridClass P u}
    have heq : boardClasses P B = Finset.univ.biUnion f := by
      ext C
      simp only [mem_boardClasses, Finset.mem_biUnion, Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨p, u, hp, rfl⟩
        exact ⟨p, by rcases hp with hp | ⟨N, hp⟩ <;> simp [hp]⟩
      · rintro ⟨p, hp⟩
        cases hBp : B p with
        | none => simp [hBp] at hp
        | some pc =>
          cases pc with
          | cop u =>
            simp only [hBp, Finset.mem_singleton] at hp; exact ⟨p, u, Or.inl hBp, hp.symm⟩
          | roadblock u N =>
            simp only [hBp, Finset.mem_singleton] at hp; exact ⟨p, u, Or.inr ⟨N, hBp⟩, hp.symm⟩
    rw [heq]
    calc (Finset.univ.biUnion f).card
        ≤ ∑ p : Fin (k + t), (f p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p : Fin (k + t), 1 := Finset.sum_le_sum fun p _ ↦ by
          dsimp [f]; cases B p with | none => simp | some pc => cases pc <;> simp
      _ = k + t := by simp
  have hcard_minus : ∀ (B : CRBlockingPos (k + t) (GridPos k P.totalLen)) (p : Fin (k + t)),
      (boardClasses P (Function.update B p none)).card ≤ k + t - 1 := by
    intro B p
    let f : Fin (k + t) → Finset (GridClass P) := fun i ↦
      match B i with
      | none => ∅
      | some (.cop u) => {gridClass P u}
      | some (.roadblock u _) => {gridClass P u}
    have hsplit : boardClasses P (Function.update B p none) = (Finset.univ.erase p).biUnion f := by
      ext C
      simp only [mem_boardClasses, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ,
        and_true, f]
      constructor
      · rintro ⟨i, u, hi, rfl⟩
        by_cases hip : i = p
        · subst hip; simp at hi
        · rw [Function.update_of_ne hip] at hi
          exact ⟨i, hip, by rcases hi with hi | ⟨N, hi⟩ <;> simp [hi]⟩
      · rintro ⟨i, hip, hi⟩
        cases hBi : B i with
        | none => simp [hBi] at hi
        | some pc =>
          cases pc with
          | cop u =>
            simp only [hBi, Finset.mem_singleton] at hi
            exact ⟨i, u, Or.inl (by rw [Function.update_of_ne hip, hBi]), hi.symm⟩
          | roadblock u N =>
            simp only [hBi, Finset.mem_singleton] at hi
            exact ⟨i, u, Or.inr ⟨N, by rw [Function.update_of_ne hip, hBi]⟩, hi.symm⟩
    rw [hsplit]
    calc ((Finset.univ.erase p).biUnion f).card
        ≤ ∑ i ∈ Finset.univ.erase p, (f i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.univ.erase p, 1 := Finset.sum_le_sum fun i _ ↦ by
          dsimp [f]; cases B i with | none => simp | some pc => cases pc <;> simp
      _ = (Finset.univ.erase p).card := by simp
      _ = k + t - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ p)]; simp
  -- Pinning chain state for mid-round Case (c) blocking-avoid sequences:
  let PinState (m : ℕ) (B : CRBlockingPos (k + t) (GridPos k P.totalLen)) (side : Bool) : Prop :=
    ∃ (len : ℕ) (ySeq : ℕ → Fin k → ℕ) (rPin : ℕ → Fin k) (cPin : ℕ → GridClass P),
      (∀ r : Fin k, 8 * k + m * stepDrop ≤ torDist P.fullPeriod (ySeq 0 r) (endRef side)) ∧
      (∀ s ≤ len, ∀ r₁ r₂ : Fin k, torDist P.fullPeriod (ySeq s r₁) (ySeq s r₂) ≤ D) ∧
      (∀ s < len, ∀ r : Fin k, torDist P.fullPeriod (ySeq s r) (ySeq (s + 1) r) ≤ 2 * D) ∧
      (∀ s ≤ len, classRow P (cPin s) = rPin s ∧
        ySeq s (rPin s) % P.rowPeriod (rPin s) = classMod P (cPin s)) ∧
      (∀ s₁ ≤ len, ∀ s₂ ≤ len, rPin s₁ = rPin s₂ → cPin s₁ = cPin s₂) ∧
      (∀ s ≤ len, ∀ C ∈ boardCopClasses P B, classRow P C = rPin s → C = cPin s) ∧
      IsTorusCordon P (boardClasses P B) (ySeq len)
  -- Key consequence of `PinState (m + 1) B side`: every cordon of `boardClasses P B` stays at
  -- distance `≥ 8 * k + m * stepDrop` from `endRef side`:
  have hpin_far : ∀ {m : ℕ} {B : CRBlockingPos (k + t) (GridPos k P.totalLen)} {side : Bool},
      PinState (m + 1) B side →
      ∀ y, IsTorusCordon P (boardClasses P B) y →
        ∀ r : Fin k, 8 * k + m * stepDrop ≤ torDist P.fullPeriod (y r) (endRef side) := by
    rintro m B side ⟨len, ySeq, rPin, cPin, hR, hdiam, hstep, hpin_mod, hpin_agree, _, hlast⟩
      y hy r
    let aTable : Fin k → ℕ := fun r' ↦
      if h : ∃ s ≤ len, rPin s = r' then classMod P (cPin (Classical.choose h)) else 0
    have hpb := pinning_bound (by omega : 1 ≤ k) hJ P.rowPeriod aTable
      P.rowPeriod_dvd_fullPeriod P.six_k_mul_diam_lt_rowPeriod ySeq rPin hdiam hstep
      (fun s hs ↦ by
        have hex : ∃ j ≤ len, rPin j = rPin s := ⟨s, hs, rfl⟩
        have hce : cPin (Classical.choose hex) = cPin s :=
          hpin_agree _ (Classical.choose_spec hex).1 s hs (Classical.choose_spec hex).2
        have hltC : classMod P (cPin s) < P.rowPeriod (rPin s) := by
          rw [← (hpin_mod s hs).1]; exact classMod_lt P _
        dsimp [aTable]
        simp only [hex, ↓reduceDIte]
        rw [hce, (hpin_mod s hs).2, Nat.mod_eq_of_lt hltC])
    have hdrift : torDist P.fullPeriod (ySeq 0 r) (ySeq len r) ≤ (3 * k - 1) * D :=
      hpb len le_rfl r
    have hlast_d : torDist P.fullPeriod (ySeq len r) (y r) ≤ 2 * D :=
      (torusCordon_agree_on_single_rows P (hcard_B B) hlast hy).2 r
    have htot_d : torDist P.fullPeriod (ySeq 0 r) (y r) ≤ stepDrop := by
      have h1 := torDist_triangle hJ (ySeq 0 r) (ySeq len r) (y r)
      have h2 : (3 * k - 1) * D + 2 * D ≤ stepDrop := by
        dsimp [stepDrop]
        have : (3 * k - 1) + 2 ≤ 3 * k + 3 := by omega
        calc (3 * k - 1) * D + 2 * D = ((3 * k - 1) + 2) * D := by ring
          _ ≤ (3 * k + 3) * D := Nat.mul_le_mul_right D this
      omega
    have htri := torDist_triangle hJ (ySeq 0 r) (y r) (endRef side)
    have hR0 := hR r
    have hsucc : (m + 1) * stepDrop = m * stepDrop + stepDrop := by ring
    omega
  -- Main invariant `Inv m B e` for `robberBlockingWins_of_invariant`:
  let Inv : ℕ → CRBlockingPos (k + t) (GridPos k P.totalLen) →
      Sym2 (GridPos k P.totalLen) → Prop :=
    fun m B e ↦
      m ≤ maxRounds ∧
      ValidBoard (cylGrid k P.totalLen) B ∧
      ∃ (side : Bool) (j : Fin P.totalLen),
        e = colCapEdge P.hk j ∧ inEnd side j ∧
        (∀ i : Fin k, gridClass P ⟨i, j⟩ ∉ boardClasses P B) ∧
        ((∀ y, IsTorusCordon P (boardClasses P B) y →
            ∀ r : Fin k, 8 * k + m * stepDrop ≤ torDist P.fullPeriod (y r) (endRef side)) ∨
         (1 ≤ m ∧ PinState m B side))
  -- Helper: check `ValidBlockingMove` when `T` fixes every vertex in `boardClasses P B⁻`:
  have hvalidMove_of_fixAll : ∀ {Bminus : CRBlockingPos (k + t) (GridPos k P.totalLen)}
      (hval : ValidBoard (cylGrid k P.totalLen) Bminus)
      {e₁ e₂ : Sym2 (GridPos k P.totalLen)}
      {T : Finset (GridPos k P.totalLen × GridPos k P.totalLen)},
      e₂ ∈ (cylGrid k P.totalLen).edgeSet →
      IsCompressibleTwisting (cylGrid k P.totalLen) P.gridComp T →
      (∀ u v : GridPos k P.totalLen, (cylGrid k P.totalLen).Adj u v →
        (TwistsEdge T u v ↔ (e₁ ≠ e₂ ∧ (s(u, v) = e₁ ∨ s(u, v) = e₂)))) →
      (∀ u : GridPos k P.totalLen, gridClass P u ∈ boardClasses P Bminus → FixesVertex T u) →
      ValidBlockingMove (cylGrid k P.totalLen) P.gridComp Bminus e₁ e₂ T := by
    intro Bminus hval e₁ e₂ T he₂ hComp hTw hfix
    rw [validBlockingMove_iff]
    refine ⟨he₂, hComp, fun u v hadj ↦ ?_, ?_, ?_⟩
    · have hdec : @TwistsEdge (GridPos k P.totalLen) LinearOrder.toDecidableEq T u v =
          @TwistsEdge (GridPos k P.totalLen) instDecidableEqGridPos T u v := by congr
      rw [hdec]
      exact hTw u v hadj
    · intro i c hi u hrel
      exact hfix u ((mem_boardClasses P Bminus _).2
        ⟨i, c, Or.inl hi, (gridClass_eq_iff P).2 (P.gridComp_symm hrel)⟩)
    · intro i c N hi
      have hfc : FixesVertex T c :=
        hfix c ((mem_boardClasses P Bminus _).2 ⟨i, c, Or.inr ⟨N, hi⟩, rfl⟩)
      rw [(twistingLocalSet_eq_empty_iff hComp.isTwisting c).2 hfc]
      exact ((validBoard_iff.1 hval) i c N hi).1.ne_empty.symm
  -- Helper: given `Inv (m + 1) B e`, a picked-up slot `p`, and an announced class `c`, construct a
  -- valid robber move `(j', T, side')` covering both cop moves and blocking moves (use & avoid):
  have hstep_gen : ∀ (m : ℕ) (B : CRBlockingPos (k + t) (GridPos k P.totalLen))
      (e : Sym2 (GridPos k P.totalLen)), Inv (m + 1) B e →
      ∀ (p : Fin (k + t)) (c : GridPos k P.totalLen),
      ∃ (side' : Bool) (j' : Fin P.totalLen)
        (T : Finset (GridPos k P.totalLen × GridPos k P.totalLen)),
        ValidBlockingMove (cylGrid k P.totalLen) P.gridComp (Function.update B p none)
          e (colCapEdge P.hk j') T ∧
        inEnd side' j' ∧
        (∀ i : Fin k,
          gridClass P ⟨i,
            j'⟩ ∉ insert (gridClass P c) (boardClasses P (Function.update B p none))) ∧
        (∀ y, IsTorusCordon P
              (insert (gridClass P c) (boardClasses P (Function.update B p none))) y →
          ∀ r : Fin k, 8 * k + m * stepDrop ≤ torDist P.fullPeriod (y r) (endRef side')) ∧
        ((∀ y, IsTorusCordon P (insert (gridClass P c)
              (boardClasses P (Function.update B p none))) y →
            ∀ r : Fin k, 8 * k + (m + 1) * stepDrop ≤ torDist P.fullPeriod (y r) (endRef side')) ∨
          ∀ N' : Finset ℕ, PinState (m + 1)
            (Function.update
              (updateRoadblocks (cylGrid k P.totalLen) T (Function.update B p none)) p
              (some (.roadblock c N'))) side') := by
    rintro m B e ⟨hm_le, hvalB, side, j, rfl, hjEnd, hfreeJ, hstate⟩ p c
    let Bminus := Function.update B p none
    have hvalM : ValidBoard (cylGrid k P.totalLen) Bminus := by
      rw [validBoard_iff]
      intro i u N hi
      by_cases hip : i = p
      · subst hip; simp [Bminus] at hi
      · simp only [Bminus, Function.update_of_ne hip] at hi
        exact (validBoard_iff.1 hvalB) i u N hi
    let Wminus := boardClasses P Bminus
    let Wnext := insert (gridClass P c) Wminus
    have hsub_minus : Wminus ⊆ boardClasses P B := by
      intro C hC
      obtain ⟨i, u, hi, rfl⟩ := (mem_boardClasses P Bminus C).1 hC
      by_cases hip : i = p
      · subst hip; simp [Bminus] at hi
      · simp only [Bminus, Function.update_of_ne hip] at hi
        exact (mem_boardClasses P B _).2 ⟨i, u, hi, rfl⟩
    have hsub_cops : boardCopClasses P Bminus ⊆ boardCopClasses P B := by
      intro C hC
      obtain ⟨i, u, hi, rfl⟩ := (mem_boardCopClasses P Bminus C).1 hC
      by_cases hip : i = p
      · subst hip; simp [Bminus] at hi
      · simp only [Bminus, Function.update_of_ne hip] at hi
        exact (mem_boardCopClasses P B _).2 ⟨i, u, hi, rfl⟩
    have hcard_Wnext : Wnext.card ≤ k + t := by
      calc Wnext.card ≤ Wminus.card + 1 := Finset.card_insert_le _ _
        _ ≤ (k + t - 1) + 1 := Nat.add_le_add_right (hcard_minus B p) 1
        _ = k + t := by omega
    have hfreeM : ∀ i : Fin k, gridClass P ⟨i, j⟩ ∉ Wminus := fun i h ↦ hfreeJ i (hsub_minus h)
    have hfar_B : ∀ y, IsTorusCordon P (boardClasses P B) y →
        ∀ r : Fin k, 8 * k + m * stepDrop ≤ torDist P.fullPeriod (y r) (endRef side) := by
      rcases hstate with hfresh | ⟨_, hpin⟩
      · intro y hy r
        have := hfresh y hy r
        have hmul : (m + 1) * stepDrop = m * stepDrop + stepDrop := by ring
        omega
      · exact hpin_far hpin
    have hfarM_8k : ∀ y, IsTorusCordon P Wminus y →
        ∀ r : Fin k, 8 * k ≤ torDist P.fullPeriod (y r) (endRef side) := fun y hy r ↦ by
      have := hfar_B y (hy.mono hsub_minus) r; omega
    -- Helper: stay in `side` (only moving in-end if `c` lands in column `j`):
    have hstay : ∃ j' T, inEnd side j' ∧ (∀ i : Fin k, gridClass P ⟨i, j'⟩ ∉ Wnext) ∧
        ValidBlockingMove (cylGrid k P.totalLen) P.gridComp Bminus
          (colCapEdge P.hk j) (colCapEdge P.hk j') T := by
      by_cases hj_freeN : ∀ i : Fin k, gridClass P ⟨i, j⟩ ∉ Wnext
      · refine ⟨j, ∅, hjEnd, hj_freeN,
          hvalidMove_of_fixAll hvalM (colCapEdge_mem_edgeSet P.hk j)
            (isCompressibleTwisting_empty _ _) (fun _ _ _ ↦ by simp [twistsEdge_iff])
            (fun _ _ ↦ by rw [fixesVertex_iff]; simp)⟩
      · obtain ⟨⟨jL, hjL1, hjL2, hLfree⟩, ⟨jR, hjR1, hjR2, hRfree⟩⟩ :=
          exists_free_end_cols P (by omega : Wnext.card ≤ 2 * k)
        let j' : Fin P.totalLen := if side then jR else jL
        have hj'End : inEnd side j' := by
          cases side
          · simp only [inEnd, j', Bool.false_eq_true, ↓reduceIte]; exact ⟨hjL1, hjL2⟩
          · simp only [inEnd, j', ↓reduceIte]; exact ⟨hjR1, hjR2⟩
        have hj'freeN : ∀ i : Fin k, gridClass P ⟨i, j'⟩ ∉ Wnext := by
          cases side <;> simp [j', hLfree, hRfree]
        have hEnd_both :
            (0 < j.val ∧ j.val < P.fLen ∧ 0 < j'.val ∧ j'.val < P.fLen ∧ endRef side = 0) ∨
            (P.fLen + P.intLen ≤ j.val ∧ j.val + 1 < P.totalLen ∧
             P.fLen + P.intLen ≤ j'.val ∧ j'.val + 1 < P.totalLen ∧ endRef side = P.intLen) := by
          cases side
          · left
            simp only [inEnd, endRef, j', Bool.false_eq_true, ↓reduceIte] at hjEnd ⊢
            exact ⟨hjEnd.1, hjEnd.2, hjL1, hjL2, trivial⟩
          · right
            simp only [inEnd, endRef, j', ↓reduceIte] at hjEnd ⊢
            exact ⟨hjEnd.1, hjEnd.2, hjR1, hjR2, trivial⟩
        obtain ⟨T, hComp, hTw, hfix⟩ :=
          inEnd_move_of_far_cordons P
            (by
              dsimp only [Wminus, Bminus]; have := hcard_minus B p; omega : Wminus.card ≤ 2 * k - 1)
            j j' (endRef side) hEnd_both hfreeM
            (fun i h ↦ hj'freeN i (Finset.mem_insert_of_mem h)) hfarM_8k
        exact ⟨j', T, hj'End, hj'freeN,
          hvalidMove_of_fixAll hvalM (colCapEdge_mem_edgeSet P.hk j') hComp hTw hfix⟩
    -- Helper: given an end-to-end twisting capability (Case (a) or (b)), reset to the farthest end:
    have hreset : (∀ (jL jR : Fin P.totalLen), 0 < jL.val → jL.val < P.fLen →
          P.fLen + P.intLen ≤ jR.val → jR.val + 1 < P.totalLen →
          (∀ i : Fin k, gridClass P ⟨i, jL⟩ ∉ Wminus) →
          (∀ i : Fin k, gridClass P ⟨i, jR⟩ ∉ Wminus) →
          ∃ T, IsCompressibleTwisting (cylGrid k P.totalLen) P.gridComp T ∧
            (∀ u v : GridPos k P.totalLen, (cylGrid k P.totalLen).Adj u v →
              (TwistsEdge T u v ↔
                s(u, v) = colCapEdge P.hk jL ∨ s(u, v) = colCapEdge P.hk jR)) ∧
            (∀ p' u', Bminus p' = some (.cop u') → ∀ u, P.gridComp u u' → FixesVertex T u) ∧
            (∀ p' u' N, Bminus p' = some (.roadblock u' N) →
              twistingLocalSet (cylGrid k P.totalLen) T u' ≠ N)) →
        ∃ (side' : Bool) (j' : Fin P.totalLen)
          (T : Finset (GridPos k P.totalLen × GridPos k P.totalLen)),
          ValidBlockingMove (cylGrid k P.totalLen) P.gridComp Bminus
            (colCapEdge P.hk j) (colCapEdge P.hk j') T ∧
          inEnd side' j' ∧
          (∀ i : Fin k, gridClass P ⟨i, j'⟩ ∉ Wnext) ∧
          (∀ y, IsTorusCordon P Wnext y →
            ∀ r : Fin k, 8 * k + (m + 1) * stepDrop ≤
              torDist P.fullPeriod (y r) (endRef side')) := by
      intro hjump
      by_cases hcritN : IsTCritical P Wnext
      · obtain ⟨y₀, hy₀⟩ := hcritN
        have hint_pos : 0 < P.intLen := by have h2 := P.two_mul_intLen; omega
        have hant := torDist_antipodal (L := P.intLen) hint_pos (y₀ ⟨0, by omega⟩)
        rw [P.two_mul_intLen, le_max_iff] at hant
        let side' : Bool := decide (torDist P.fullPeriod (y₀ ⟨0, by omega⟩) 0 <
          torDist P.fullPeriod (y₀ ⟨0, by omega⟩) P.intLen)
        have hfar0 : P.intLen / 2 ≤ torDist P.fullPeriod (y₀ ⟨0, by omega⟩) (endRef side') := by
          by_cases hlt : torDist P.fullPeriod (y₀ ⟨0, by omega⟩) 0 <
              torDist P.fullPeriod (y₀ ⟨0, by omega⟩) P.intLen
          · simp only [side', endRef, hlt, decide_true, ↓reduceIte]; omega
          · simp only [side', endRef, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
        have hfarN : ∀ y, IsTorusCordon P Wnext y →
            ∀ r : Fin k, 8 * k + (m + 1) * stepDrop ≤
              torDist P.fullPeriod (y r) (endRef side') := by
          intro y hy r
          obtain ⟨r₁, C₁, hr₁, _⟩ := exists_single_row_of_card_le P hcard_Wnext hy.1 ⟨0, by omega⟩
          have heq_r₁ := (torusCordon_agree_on_single_rows P hcard_Wnext hy hy₀).1 r₁ C₁ hr₁
          have hdist : torDist P.fullPeriod (y r) (y₀ ⟨0, by omega⟩) ≤ 2 * (2 * k - 1) := by
            calc torDist P.fullPeriod (y r) (y₀ ⟨0, by omega⟩)
                ≤ torDist P.fullPeriod (y r) (y r₁) +
                  torDist P.fullPeriod (y r₁) (y₀ ⟨0, by omega⟩) := torDist_triangle hJ _ _ _
              _ = torDist P.fullPeriod (y r) (y r₁) +
                  torDist P.fullPeriod (y₀ r₁) (y₀ ⟨0, by omega⟩) := by
                  rw [← torDist_mod_left P.fullPeriod (y r₁), heq_r₁, torDist_mod_left]
              _ ≤ (2 * k - 1) + (2 * k - 1) := Nat.add_le_add (hy.2.2 r r₁) (hy₀.2.2 r₁ _)
              _ = 2 * (2 * k - 1) := by ring
          have htri := torDist_triangle hJ (y₀ ⟨0, by omega⟩) (y r) (endRef side')
          rw [torDist_comm P.fullPeriod (y₀ ⟨0, by omega⟩) (y r)] at htri
          have hm_bound : (m + 1) * stepDrop ≤ P.intLen / 2 - 12 * k :=
            (Nat.mul_le_mul_right stepDrop hm_le).trans (Nat.div_mul_le_self _ _)
          have hstep_pos : 0 < stepDrop := by
            dsimp only [stepDrop, D]; exact Nat.mul_pos (by omega) (by omega)
          have hms_pos : 0 < (m + 1) * stepDrop := Nat.mul_pos (Nat.succ_pos m) hstep_pos
          omega
        by_cases hsame : side' = side
        · subst hsame
          obtain ⟨j', T, hj'End, hj'free, hmov⟩ := hstay
          exact ⟨side', j', T, hmov, hj'End, hj'free, hfarN⟩
        · obtain ⟨⟨jL, hjL1, hjL2, hLfree⟩, ⟨jR, hjR1, hjR2, hRfree⟩⟩ :=
            exists_free_end_cols P (by omega : Wnext.card ≤ 2 * k)
          cases side
          · have hs' : side' = true := by revert hsame; cases side' <;> simp
            rw [hs'] at hfarN
            simp only [inEnd, Bool.false_eq_true, ↓reduceIte] at hjEnd
            obtain ⟨T, hComp, hTw, hfixC, havRB⟩ :=
              hjump j jR hjEnd.1 hjEnd.2 hjR1 hjR2 hfreeM
                (fun i h ↦ hRfree i (Finset.mem_insert_of_mem h))
            have hne_cap : colCapEdge P.hk j ≠ colCapEdge P.hk jR := by
              intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                (have := congrArg (fun z : GridPos k P.totalLen ↦ z.col.val) h1;
                  dsimp at this; omega)
            refine ⟨true, jR, T, ?_, ⟨hjR1, hjR2⟩, hRfree, hfarN⟩
            rw [validBlockingMove_iff]
            refine ⟨colCapEdge_mem_edgeSet P.hk jR, hComp, fun u v hadj ↦ ?_, hfixC, havRB⟩
            have hdec : @TwistsEdge (GridPos k P.totalLen) LinearOrder.toDecidableEq T u v =
                @TwistsEdge (GridPos k P.totalLen) instDecidableEqGridPos T u v := by congr
            rw [hdec]
            simp [hne_cap, hTw u v hadj]
          · have hs' : side' = false := by revert hsame; cases side' <;> simp
            rw [hs'] at hfarN
            simp only [inEnd, ↓reduceIte] at hjEnd
            obtain ⟨T, hComp, hTw, hfixC, havRB⟩ :=
              hjump jL j hjL1 hjL2 hjEnd.1 hjEnd.2
                (fun i h ↦ hLfree i (Finset.mem_insert_of_mem h)) hfreeM
            have hne_cap : colCapEdge P.hk j ≠ colCapEdge P.hk jL := by
              intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                (have := congrArg (fun z : GridPos k P.totalLen ↦ z.col.val) h1;
                  dsimp at this; omega)
            refine ⟨false, jL, T, ?_, ⟨hjL1, hjL2⟩, hLfree, hfarN⟩
            rw [validBlockingMove_iff]
            refine ⟨colCapEdge_mem_edgeSet P.hk jL, hComp, fun u v hadj ↦ ?_, hfixC, havRB⟩
            have hdec : @TwistsEdge (GridPos k P.totalLen) LinearOrder.toDecidableEq T u v =
                @TwistsEdge (GridPos k P.totalLen) instDecidableEqGridPos T u v := by congr
            rw [hdec]
            simp [hne_cap, hTw u v hadj, or_comm]
      · obtain ⟨j', T, hj'End, hj'free, hmov⟩ := hstay
        exact ⟨side, j', T, hmov, hj'End, hj'free, fun y hy ↦ absurd ⟨y, hy⟩ hcritN⟩
    -- Case split on `IsTCritical P Wminus` and `copRowsM.card < t`:
    by_cases hcritM : IsTCritical P Wminus
    · let copRowsM : Finset (Fin k) :=
        Finset.univ.filter fun r : Fin k ↦ ∃ q u, Bminus q = some (.cop u) ∧ u.row = r
      by_cases hfew : copRowsM.card < t
      · -- Case (b): `copRowsM.card < t` → `no_separator_of_few_cop_rows` applies
        obtain ⟨side', j', T, hmov, hj'End, hj'free, hfarN⟩ :=
          hreset fun jL jR h1 h2 h3 h4 hL hR ↦ by
            let e : Fin (k + t - 1) ↪ Fin (k + t) :=
              ⟨fun q ↦ if q.val < p.val then ⟨q.val, by omega⟩ else ⟨q.val + 1, by omega⟩,
               fun a b hab ↦ by
                 dsimp at hab
                 split_ifs at hab with h1' h2' h2' <;>
                   (have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega))⟩
            have he_surj : ∀ i : Fin (k + t), i ≠ p → ∃ q : Fin (k + t - 1), e q = i := by
              intro i hip
              by_cases hlt : i.val < p.val
              · refine ⟨⟨i.val, by omega⟩, Fin.ext ?_⟩
                change (if i.val < p.val then (⟨i.val, by omega⟩ : Fin (k + t))
                  else ⟨i.val + 1, by omega⟩).val = i.val
                simp only [hlt, ↓reduceIte]
              · have hgt : p.val < i.val := by
                  have : i.val ≠ p.val := fun h ↦ hip (Fin.ext h); omega
                refine ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_⟩
                change (if i.val - 1 < p.val then (⟨i.val - 1, by omega⟩ : Fin (k + t))
                  else ⟨i.val - 1 + 1, by omega⟩).val = i.val
                simp only [show ¬ i.val - 1 < p.val by omega, ↓reduceIte]; omega
            let Bsmall : CRBlockingPos (k + t - 1) (GridPos k P.totalLen) := fun q ↦ Bminus (e q)
            have hvalS : ValidBoard (cylGrid k P.totalLen) Bsmall := by
              rw [validBoard_iff]; intro q u N hq
              exact (validBoard_iff.1 hvalM) (e q) u N hq
            have hfreeLS : ∀ q u,
                (Bsmall q = some (.cop u) ∨ ∃ N, Bsmall q = some (.roadblock u N)) →
                u.col ≠ jL := by
              intro q u hq hc
              exact hL u.row ((mem_boardClasses P Bminus _).2 ⟨e q, u, hq, by rw [← hc]⟩)
            have hfreeRS : ∀ q u,
                (Bsmall q = some (.cop u) ∨ ∃ N, Bsmall q = some (.roadblock u N)) →
                u.col ≠ jR := by
              intro q u hq hc
              exact hR u.row ((mem_boardClasses P Bminus _).2 ⟨e q, u, hq, by rw [← hc]⟩)
            have hcop_le : (boardCopRows P Bsmall).card ≤ copRowsM.card :=
              Finset.card_le_card fun r hr ↦ by
                obtain ⟨q, u, hq, rfl⟩ := (mem_boardCopRows P Bsmall r).1 hr
                exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e q, u, hq, rfl⟩
            have hbound : 4 * (boardCopRows P Bsmall).card + (k + t - 1) < 3 * k := by
              rcases ht_regime with h5 | rfl <;> omega
            obtain ⟨T, hComp, hTw, hfixC, havRB⟩ :=
              no_separator_of_few_cop_rows P hvalS jL jR h1 h2 h3 h4 hfreeLS hfreeRS hbound
            refine ⟨T, hComp, hTw, ?_, ?_⟩
            · intro i u' hi u hrel
              have hip : i ≠ p := fun h ↦ by subst h; simp [Bminus] at hi
              obtain ⟨q, rfl⟩ := he_surj i hip
              exact hfixC q u' hi u hrel
            · intro i u' N hi
              have hip : i ≠ p := fun h ↦ by subst h; simp [Bminus] at hi
              obtain ⟨q, rfl⟩ := he_surj i hip
              exact havRB q u' N hi
        exact ⟨side', j', T, hmov, hj'End, hj'free,
          fun y hy r ↦ by
            have := hfarN y hy r
            have hmul : (m + 1) * stepDrop = m * stepDrop + stepDrop := by ring
            omega,
          Or.inl hfarN⟩
      · -- Case (c): `Wminus` is `t`-critical and `t ≤ copRowsM.card`
        push Not at hfew
        obtain ⟨yM, hyM⟩ := hcritM
        obtain ⟨j', T, hj'End, hj'free, hmov⟩ := hstay
        let I₂M : Finset (Fin k) := Finset.univ.filter fun r ↦ 2 ≤ (rowClasses P Wminus r).card
        have hI₂M_le : I₂M.card ≤ t - 1 := by
          have hsum : k + I₂M.card ≤ ∑ r : Fin k, (rowClasses P Wminus r).card := by
            calc k + I₂M.card
                = (∑ _r : Fin k, 1) + (∑ r : Fin k, if r ∈ I₂M then 1 else 0) := by
                  simp [Finset.sum_ite_mem]
              _ = ∑ r : Fin k, (1 + if r ∈ I₂M then 1 else 0) := (Finset.sum_add_distrib).symm
              _ ≤ ∑ r : Fin k, (rowClasses P Wminus r).card := Finset.sum_le_sum fun r _ ↦ by
                  have hpos : 1 ≤ (rowClasses P Wminus r).card := Finset.card_pos.2 (hyM.1 r)
                  by_cases hr : r ∈ I₂M
                  · simp only [hr, ↓reduceIte]; exact (Finset.mem_filter.1 hr).2
                  · simp only [hr, ↓reduceIte]; omega
          rw [sum_card_rowClasses] at hsum
          dsimp only [Wminus, Bminus] at hsum
          have := hcard_minus B p
          omega
        have hdiff_ne : (copRowsM \ I₂M).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro h
          have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 h)
          omega
        obtain ⟨rNew, hrNew⟩ := hdiff_ne
        obtain ⟨hrcop, hrnot⟩ := Finset.mem_sdiff.1 hrNew
        obtain ⟨qCop, uCop, hqCop, rfl⟩ := (Finset.mem_filter.1 hrcop).2
        have hcard1 : (rowClasses P Wminus uCop.row).card = 1 := by
          have hpos : 1 ≤ (rowClasses P Wminus uCop.row).card := Finset.card_pos.2 (hyM.1 uCop.row)
          have hlt2 : ¬ 2 ≤ (rowClasses P Wminus uCop.row).card := fun h ↦
            hrnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
          omega
        obtain ⟨CNew, hCNew⟩ := Finset.card_eq_one.1 hcard1
        have hmemC : gridClass P uCop ∈ rowClasses P Wminus uCop.row :=
          (mem_rowClasses P).2 ⟨(mem_boardClasses P Bminus _).2 ⟨qCop, uCop, Or.inl hqCop, rfl⟩,
            classRow_mk P uCop⟩
        rw [hCNew, Finset.mem_singleton] at hmemC
        subst hmemC
        have hboard_rb : ∀ N' : Finset ℕ,
            let Bnext := Function.update (updateRoadblocks (cylGrid k P.totalLen) T Bminus) p
              (some (.roadblock c N'))
            boardClasses P Bnext = Wnext ∧ boardCopClasses P Bnext = boardCopClasses P Bminus := by
          intro N' Bnext
          have hupd := boardClasses_updateRoadblocks P T Bminus
          constructor
          · ext C
            simp only [Wnext, Finset.mem_insert, mem_boardClasses]
            constructor
            · rintro ⟨i, u, hi, rfl⟩
              by_cases hip : i = p
              · subst hip
                simp only [Bnext, Function.update_self, Option.some.injEq, reduceCtorEq,
                  CRPiece.roadblock.injEq, false_or] at hi
                obtain ⟨_, rfl, _⟩ := hi
                exact Or.inl rfl
              · simp only [Bnext, Function.update_of_ne hip] at hi
                right
                dsimp only [Wminus]
                rw [← hupd.1, mem_boardClasses]
                exact ⟨i, u, hi, rfl⟩
            · rintro (rfl | hM)
              · exact ⟨p, c, Or.inr ⟨N', by simp [Bnext]⟩, rfl⟩
              · dsimp only [Wminus] at hM
                rw [← hupd.1, mem_boardClasses] at hM
                obtain ⟨i, u, hi, rfl⟩ := hM
                have hip : i ≠ p := fun h ↦ by
                  subst h
                  rw [updateRoadblocks_apply] at hi
                  simp [Bminus] at hi
                exact ⟨i, u, by simp [Bnext, Function.update_of_ne hip, hi], rfl⟩
          · ext C
            rw [mem_boardCopClasses]
            constructor
            · rintro ⟨i, u, hi, rfl⟩
              by_cases hip : i = p
              · subst hip; simp [Bnext] at hi
              · simp only [Bnext, Function.update_of_ne hip] at hi
                rw [← hupd.2, mem_boardCopClasses]
                exact ⟨i, u, hi, rfl⟩
            · intro hC
              rw [← hupd.2, mem_boardCopClasses] at hC
              obtain ⟨i', u', hi', hEq⟩ := hC
              have hi'p : i' ≠ p := fun h ↦ by
                subst h; rw [updateRoadblocks_apply] at hi'; simp [Bminus] at hi'
              exact ⟨i', u', by simp [Bnext, Function.update_of_ne hi'p, hi'], hEq⟩
        have hpin_next : ∀ N' : Finset ℕ, PinState (m + 1)
            (Function.update (updateRoadblocks (cylGrid k P.totalLen) T Bminus) p
              (some (.roadblock c N'))) side := by
          intro N'
          let Bnext := Function.update (updateRoadblocks (cylGrid k P.totalLen) T Bminus) p
            (some (.roadblock c N'))
          obtain ⟨hW_eq, hC_eq⟩ := hboard_rb N'
          have hyM_next : IsTorusCordon P (boardClasses P Bnext) yM :=
            hW_eq.symm ▸ hyM.mono (Finset.subset_insert _ _)
          rcases hstate with hfresh |
              ⟨_, len, ySeq, rPin, cPin, hR, hdiam, hstep, hpin_mod, hpin_agree, hcur_cop, hlast⟩
          · refine ⟨0, fun _ ↦ yM, fun _ ↦ uCop.row, fun _ ↦ gridClass P uCop,
              fun r ↦ hfresh yM (hyM.mono hsub_minus) r,
              fun _ _ r₁ r₂ ↦ hyM.2.2 r₁ r₂,
              fun _ h ↦ absurd h (Nat.not_lt_zero _),
              fun _ _ ↦ ⟨classRow_mk P uCop, hyM.2.1 uCop.row (gridClass P uCop) hCNew⟩,
              fun _ _ _ _ _ ↦ rfl,
              fun _ _ C hC hrow ↦ ?_,
              hyM_next⟩
            rw [hC_eq] at hC
            have hCM : C ∈ Wminus := by
              obtain ⟨q', u', hq', rfl⟩ := (mem_boardCopClasses P _ _).1 hC
              exact (mem_boardClasses P _ _).2 ⟨q', u', Or.inl hq', rfl⟩
            exact Finset.mem_singleton.1 (hCNew ▸ (mem_rowClasses P).2 ⟨hCM, hrow⟩)
          · let ySeq' : ℕ → Fin k → ℕ := fun s ↦ if s ≤ len then ySeq s else yM
            let rPin' : ℕ → Fin k := fun s ↦ if s ≤ len then rPin s else uCop.row
            let cPin' : ℕ → GridClass P := fun s ↦ if s ≤ len then cPin s else gridClass P uCop
            have hstep_last : ∀ r : Fin k, torDist P.fullPeriod (ySeq len r) (yM r) ≤ 2 * D :=
              (torusCordon_agree_on_single_rows P (hcard_B B) hlast (hyM.mono hsub_minus)).2
            refine ⟨len + 1, ySeq', rPin', cPin',
              fun r ↦ by simpa [ySeq'] using hR r,
              fun s hs r₁ r₂ ↦ by
                dsimp [ySeq']; split_ifs with h
                · exact hdiam s h r₁ r₂
                · exact hyM.2.2 r₁ r₂,
              fun s hs r ↦ by
                dsimp [ySeq']
                by_cases hlt : s < len
                · have h1 : s ≤ len := by omega
                  have h2 : s + 1 ≤ len := by omega
                  simp only [h1, h2, ↓reduceIte]; exact hstep s hlt r
                · have heq : s = len := by omega
                  subst heq
                  simp only [le_rfl, show ¬ s + 1 ≤ s by omega, ↓reduceIte]
                  exact hstep_last r,
              fun s hs ↦ by
                dsimp [ySeq', rPin', cPin']; split_ifs with h
                · exact hpin_mod s h
                · exact ⟨classRow_mk P uCop, hyM.2.1 uCop.row (gridClass P uCop) hCNew⟩,
              fun s₁ hs₁ s₂ hs₂ hreq ↦ by
                dsimp [rPin', cPin'] at hreq ⊢
                split_ifs at hreq ⊢ with h1 h2 h2
                · exact hpin_agree s₁ h1 s₂ h2 hreq
                · exact (hcur_cop s₁ h1 (gridClass P uCop)
                    (hsub_cops ((mem_boardCopClasses P _ _).2 ⟨qCop, uCop, hqCop, rfl⟩))
                    (by simpa using hreq.symm)).symm
                · exact hcur_cop s₂ h2 (gridClass P uCop)
                    (hsub_cops ((mem_boardCopClasses P _ _).2 ⟨qCop, uCop, hqCop, rfl⟩))
                    (by simpa using hreq)
                · rfl,
              fun s hs C hC hrow ↦ by
                rw [hC_eq] at hC
                dsimp [rPin', cPin'] at hrow ⊢
                split_ifs at hrow ⊢ with h
                · exact hcur_cop s h C (hsub_cops hC) hrow
                · have hCM : C ∈ Wminus := by
                    obtain ⟨q', u', hq', rfl⟩ := (mem_boardCopClasses P _ _).1 hC
                    exact (mem_boardClasses P _ _).2 ⟨q', u', Or.inl hq', rfl⟩
                  exact Finset.mem_singleton.1 (hCNew ▸ (mem_rowClasses P).2 ⟨hCM, hrow⟩),
              by simpa [ySeq', show ¬ len + 1 ≤ len by omega] using hyM_next⟩
        have hfar_next : ∀ y, IsTorusCordon P Wnext y →
            ∀ r : Fin k, 8 * k + m * stepDrop ≤ torDist P.fullPeriod (y r) (endRef side) := by
          intro y hy r
          have hpin0 := hpin_next ∅
          obtain ⟨hW_eq, _⟩ := hboard_rb ∅
          exact hpin_far hpin0 y (hW_eq.symm ▸ hy) r
        exact ⟨side, j', T, hmov, hj'End, hj'free, hfar_next, Or.inr hpin_next⟩
    · -- Case (a): `Wminus` is not `t`-critical → `compressed_non_blocking_strategy` resets
      obtain ⟨side', j', T, hmov, hj'End, hj'free, hfarN⟩ :=
        hreset fun jL jR h1 h2 h3 h4 hL hR ↦ by
          obtain ⟨T, hComp, hTw, hfix⟩ :=
            compressed_non_blocking_strategy P (hcard_minus B p) hcritM jL jR h1 h2 h3 h4 hL hR
          refine ⟨T, hComp, hTw, ?_, ?_⟩
          · intro i c' hi u hrel
            exact hfix u ((mem_boardClasses P Bminus _).2
              ⟨i, c', Or.inl hi, (gridClass_eq_iff P).2 (P.gridComp_symm hrel)⟩)
          · intro i c' N hi
            have hfc := hfix c' ((mem_boardClasses P Bminus _).2 ⟨i, c', Or.inr ⟨N, hi⟩, rfl⟩)
            rw [(twistingLocalSet_eq_empty_iff hComp.isTwisting c').2 hfc]
            exact ((validBoard_iff.1 hvalM) i c' N hi).1.ne_empty.symm
      exact ⟨side', j', T, hmov, hj'End, hj'free,
        fun y hy r ↦ by
          have := hfarN y hy r
          have hmul : (m + 1) * stepDrop = m * stepDrop + stepDrop := by ring
          omega,
        Or.inl hfarN⟩
  -- Apply `robberBlockingWins_of_invariant`:
  apply robberBlockingWins_of_invariant Inv
  · rintro m B e ⟨_, _, side, j, rfl, _, hfree, _⟩
    refine ⟨colCapEdge_mem_edgeSet P.hk j, ?_⟩
    rw [robberCaughtBlocking_iff]
    intro hcatch
    obtain ⟨p, c, hpc, hrel⟩ := hcatch ⟨⟨0, by omega⟩, j⟩ (by simp [colCapEdge_eq])
    exact hfree ⟨0, by omega⟩
      ((mem_boardClasses P B _).2
        ⟨p, c, Or.inl hpc, (gridClass_eq_iff P).2 (P.gridComp_symm hrel)⟩)
  · intro m B e hI p c
    obtain ⟨side', j', T, hmov, hj'End, hj'free, hfar_m, _⟩ := hstep_gen m B e hI p c
    let Bminus := Function.update B p none
    let Bnext :=
      Function.update (updateRoadblocks (cylGrid k P.totalLen) T Bminus) p (some (.cop c))
    have hvalM : ValidBoard (cylGrid k P.totalLen) Bminus := by
      rw [validBoard_iff]; intro i u N hi
      by_cases hip : i = p
      · subst hip; simp [Bminus] at hi
      · simp only [Bminus, Function.update_of_ne hip] at hi
        exact (validBoard_iff.1 hI.2.1) i u N hi
    have hvalN : ValidBoard (cylGrid k P.totalLen) Bnext := by
      rw [validBoard_iff]; intro i u N hi
      by_cases hip : i = p
      · subst hip; simp [Bnext] at hi
      · simp only [Bnext, Function.update_of_ne hip] at hi
        exact (validBoard_iff.1 (validBoard_updateRoadblocks hvalM hmov)) i u N hi
    have hW_eq : boardClasses P Bnext = insert (gridClass P c) (boardClasses P Bminus) := by
      have hupd := (boardClasses_updateRoadblocks P T Bminus).1
      ext C
      rw [Finset.mem_insert, mem_boardClasses]
      constructor
      · rintro ⟨i, u, hi, rfl⟩
        by_cases hip : i = p
        · subst hip
          simp only [Bnext, Function.update_self, Option.some.injEq, CRPiece.cop.injEq,
            reduceCtorEq, exists_false, or_false] at hi
          exact Or.inl (by rw [hi])
        · simp only [Bnext, Function.update_of_ne hip] at hi
          right; rw [← hupd, mem_boardClasses]; exact ⟨i, u, hi, rfl⟩
      · rintro (rfl | hM)
        · exact ⟨p, c, Or.inl (by simp [Bnext]), rfl⟩
        · rw [← hupd, mem_boardClasses] at hM
          obtain ⟨i, u, hi, rfl⟩ := hM
          have hip : i ≠ p := fun h ↦ by
            subst h; rw [updateRoadblocks_apply] at hi; simp [Bminus] at hi
          exact ⟨i, u, by simp [Bnext, Function.update_of_ne hip, hi], rfl⟩
    refine ⟨colCapEdge P.hk j', T, hmov, by have := hI.1; omega, hvalN,
      side', j', rfl, hj'End, hW_eq ▸ hj'free, Or.inl (hW_eq ▸ hfar_m)⟩
  · intro m B e hI p c N hNsub hNev
    obtain ⟨side', j', T, hmov, hj'End, hj'free, hfar_m, hbranch⟩ := hstep_gen m B e hI p c
    let Bminus := Function.update B p none
    have hvalM : ValidBoard (cylGrid k P.totalLen) Bminus := by
      rw [validBoard_iff]; intro i u N' hi
      by_cases hip : i = p
      · subst hip; simp [Bminus] at hi
      · simp only [Bminus, Function.update_of_ne hip] at hi
        exact (validBoard_iff.1 hI.2.1) i u N' hi
    refine ⟨colCapEdge P.hk j', T, hmov, ?_⟩
    by_cases huse : twistingLocalSet (cylGrid k P.totalLen) T c = N
    · left
      let Bnext :=
        Function.update (updateRoadblocks (cylGrid k P.totalLen) T Bminus) p (some (.cop c))
      have hvalN : ValidBoard (cylGrid k P.totalLen) Bnext := by
        rw [validBoard_iff]; intro i u N' hi
        by_cases hip : i = p
        · subst hip; simp [Bnext] at hi
        · simp only [Bnext, Function.update_of_ne hip] at hi
          exact (validBoard_iff.1 (validBoard_updateRoadblocks hvalM hmov)) i u N' hi
      have hW_eq : boardClasses P Bnext = insert (gridClass P c) (boardClasses P Bminus) := by
        have hupd := (boardClasses_updateRoadblocks P T Bminus).1
        ext C
        rw [Finset.mem_insert, mem_boardClasses]
        constructor
        · rintro ⟨i, u, hi, rfl⟩
          by_cases hip : i = p
          · subst hip
            simp only [Bnext, Function.update_self, Option.some.injEq, CRPiece.cop.injEq,
              reduceCtorEq, exists_false, or_false] at hi
            exact Or.inl (by rw [hi])
          · simp only [Bnext, Function.update_of_ne hip] at hi
            right; rw [← hupd, mem_boardClasses]; exact ⟨i, u, hi, rfl⟩
        · rintro (rfl | hM)
          · exact ⟨p, c, Or.inl (by simp [Bnext]), rfl⟩
          · rw [← hupd, mem_boardClasses] at hM
            obtain ⟨i, u, hi, rfl⟩ := hM
            have hip : i ≠ p := fun h ↦ by
              subst h; rw [updateRoadblocks_apply] at hi; simp [Bminus] at hi
            exact ⟨i, u, by simp [Bnext, Function.update_of_ne hip, hi], rfl⟩
      exact ⟨huse, by have := hI.1; omega, hvalN,
        side', j', rfl, hj'End, hW_eq ▸ hj'free, Or.inl (hW_eq ▸ hfar_m)⟩
    · right
      let N' := symmDiff N (twistingLocalSet (cylGrid k P.totalLen) T c)
      let Bnext := Function.update (updateRoadblocks (cylGrid k P.totalLen) T Bminus) p
        (some (.roadblock c N'))
      have hvalN : ValidBoard (cylGrid k P.totalLen) Bnext := by
        rw [validBoard_iff]; intro i u M hi
        by_cases hip : i = p
        · subst hip
          simp only [Bnext, Function.update_self, Option.some.injEq, CRPiece.roadblock.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          refine ⟨Finset.nonempty_iff_ne_empty.2 fun hemp ↦ huse (symmDiff_eq_bot.1 hemp).symm,
            symmDiff_subset_of_subset hNsub (twistingLocalSet_subset_range _ T c),
            even_card_symmDiff hNev
              (even_card_twistingLocalSet (validBlockingMove_iff.1 hmov).2.1.isTwisting c)⟩
        · simp only [Bnext, Function.update_of_ne hip] at hi
          exact (validBoard_iff.1 (validBoard_updateRoadblocks hvalM hmov)) i u M hi
      have hW_eq : boardClasses P Bnext = insert (gridClass P c) (boardClasses P Bminus) := by
        have hupd := (boardClasses_updateRoadblocks P T Bminus).1
        ext C
        rw [Finset.mem_insert, mem_boardClasses]
        constructor
        · rintro ⟨i, u, hi, rfl⟩
          by_cases hip : i = p
          · subst hip
            simp only [Bnext, Function.update_self, Option.some.injEq, reduceCtorEq,
              CRPiece.roadblock.injEq, false_or] at hi
            obtain ⟨_, rfl, _⟩ := hi; exact Or.inl rfl
          · simp only [Bnext, Function.update_of_ne hip] at hi
            right; rw [← hupd, mem_boardClasses]; exact ⟨i, u, hi, rfl⟩
        · rintro (rfl | hM)
          · exact ⟨p, c, Or.inr ⟨N', by simp [Bnext]⟩, rfl⟩
          · rw [← hupd, mem_boardClasses] at hM
            obtain ⟨i, u, hi, rfl⟩ := hM
            have hip : i ≠ p := fun h ↦ by
              subst h; rw [updateRoadblocks_apply] at hi; simp [Bminus] at hi
            exact ⟨i, u, by simp [Bnext, Function.update_of_ne hip, hi], rfl⟩
      refine ⟨huse, hI.1, hvalN, side', j', rfl, hj'End, hW_eq ▸ hj'free, ?_⟩
      rcases hbranch with hfresh | hpin
      · exact Or.inl (hW_eq ▸ hfresh)
      · exact Or.inr ⟨by omega, hpin N'⟩
  · have hemp_B : boardClasses P (fun _ : Fin (k + t) ↦ none) = ∅ := by
      ext C; simp [mem_boardClasses]
    have hval0 : ValidBoard (cylGrid k P.totalLen) (fun _ : Fin (k + t) ↦ none) := by
      rw [validBoard_iff]; intro _ _ _ h; simp at h
    have hvac : ∀ side, ∀ y, IsTorusCordon P (boardClasses P (fun _ : Fin (k + t) ↦ none)) y →
        ∀ r : Fin k, 8 * k + maxRounds * stepDrop ≤ torDist P.fullPeriod (y r) (endRef side) := by
      intro side y hy
      obtain ⟨C, hC⟩ := hy.1 ⟨0, by omega⟩
      rw [hemp_B] at hC; simp [mem_rowClasses] at hC
    rcases hj₀ with hL | hR
    · exact ⟨le_rfl, hval0, false, j₀, rfl, hL, by simp [hemp_B], Or.inl (hvac false)⟩
    · exact ⟨le_rfl, hval0, true, j₀, rfl, hR, by simp [hemp_B], Or.inl (hvac true)⟩

/-- **Lemma `lem:compression-lower-bound-blocking`** (`arXiv:2407.17947`, Section 6.2 & Appendix D):
for `1 ≤ t ≤ 2k/5 - 1` (`5 * t + 5 ≤ 2 * k`), the robber starting in the left or right end has a
winning strategy for `(P.intLen / 2 - 12 * k) / ((3 * k + 3) * (2 * k - 1))` rounds (`= Ω(J)`) in
the compressed and blocking `(k + t)`-Cops and Robber game. -/
theorem compression_lower_bound_blocking {k t : ℕ} (P : GridCompParams k t)
    (ht5 : 5 * t + 5 ≤ 2 * k) (j₀ : Fin P.totalLen)
    (hj₀ : (0 < j₀.val ∧ j₀.val < P.fLen) ∨
           (P.fLen + P.intLen ≤ j₀.val ∧ j₀.val + 1 < P.totalLen)) :
    RobberBlockingWins (cylGrid k P.totalLen) P.gridComp
      ((P.intLen / 2 - 12 * k) / ((3 * k + 3) * (2 * k - 1)))
      (fun _ : Fin (k + t) ↦ none) (colCapEdge P.hk j₀) :=
  compression_lower_bound_blocking_gen P (Or.inl ht5) j₀ hj₀

/-- Sharp `t = 1` specialization of **Lemma `lem:compression-lower-bound-blocking`** for all
`k ≥ 3` (used to prove Theorem 1 for all `k ≥ 3`). -/
theorem compression_lower_bound_blocking_t1 {k : ℕ} (P : GridCompParams k 1)
    (j₀ : Fin P.totalLen)
    (hj₀ : (0 < j₀.val ∧ j₀.val < P.fLen) ∨
           (P.fLen + P.intLen ≤ j₀.val ∧ j₀.val + 1 < P.totalLen)) :
    RobberBlockingWins (cylGrid k P.totalLen) P.gridComp
      ((P.intLen / 2 - 12 * k) / ((3 * k + 3) * (2 * k - 1)))
      (fun _ : Fin (k + 1) ↦ none) (colCapEdge P.hk j₀) :=
  compression_lower_bound_blocking_gen P (Or.inr rfl) j₀ hj₀

end BlockingLowerBoundStrategy

/-! ### Theorem `thm:compression-blocking-summary` -/

section BlockingSummary

/-- Moving the single twisted edge from `s((0, 0), (0, 1))` to `colCapEdge P.hk 1` via a 2-edge
`gridComp P`-compressible twisting supported inside `LeftEnd`. -/
private theorem singleEdge_col0_to_cap1_twisting {k t : ℕ} (P : GridCompParams k t) :
    let e₀ : Sym2 (GridPos k P.totalLen) :=
      s(⟨⟨0, by have := P.hk; omega⟩, ⟨0, by have := P.two_le_totalLen; omega⟩⟩,
        ⟨⟨0, by have := P.hk; omega⟩, ⟨1, by have := P.two_le_totalLen; omega⟩⟩)
    let e₁ : Sym2 (GridPos k P.totalLen) :=
      colCapEdge P.hk ⟨1, by have := P.two_le_totalLen; omega⟩
    ∃ T : Finset (GridPos k P.totalLen × GridPos k P.totalLen),
      IsCompressibleTwisting (cylGrid k P.totalLen) P.gridComp T ∧
      (∀ u v : GridPos k P.totalLen, (cylGrid k P.totalLen).Adj u v →
        (TwistsEdge T u v ↔ s(u, v) = e₀ ∨ s(u, v) = e₁)) := by
  have hk := P.hk
  have hL := P.two_le_totalLen
  have hf := P.fLen_eq
  let v00 : GridPos k P.totalLen := ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩
  let v01 : GridPos k P.totalLen := ⟨⟨0, by omega⟩, ⟨1, by omega⟩⟩
  let vk1 : GridPos k P.totalLen := ⟨⟨k - 1, by omega⟩, ⟨1, by omega⟩⟩
  let T : Finset (GridPos k P.totalLen × GridPos k P.totalLen) := {(v01, v00), (v01, vk1)}
  have hne : v00 ≠ vk1 := fun h ↦ by
    have := congrArg (fun z : GridPos k P.totalLen ↦ z.col.val) h
    dsimp [v00, vk1] at this; omega
  have hadj1 : (cylGrid k P.totalLen).Adj v01 v00 :=
    (cylGrid_adj_iff v01 v00).2 (Or.inl ⟨rfl, Or.inr rfl⟩)
  have hadj2 : (cylGrid k P.totalLen).Adj v01 vk1 :=
    (cylGrid k P.totalLen).symm.symm _ _ (colCapEdge_mem_edgeSet P.hk ⟨1, by omega⟩)
  have hTwist : @IsTwisting _ LinearOrder.toDecidableEq (cylGrid k P.totalLen) T := by
    rw [@isTwisting_iff _ LinearOrder.toDecidableEq]
    refine ⟨fun e he ↦ ?_, fun u ↦ ?_⟩
    · rcases Finset.mem_insert.1 he with rfl | he'
      · exact hadj1
      · rw [Finset.mem_singleton.1 he']; exact hadj2
    · have hdec : @Finset.filter _ (fun e ↦ e.1 = u)
          (fun e ↦ @LinearOrder.toDecidableEq _ (linearOrderGridPos k P.totalLen) e.1 u) T =
          T.filter (fun e ↦ e.1 = u) := by
        congr
      rw [hdec]
      by_cases hu : u = v01
      · subst hu
        have hfilt : T.filter (fun e ↦ e.1 = v01) = T := by
          ext e; simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun h ↦ h.1
          · rintro (rfl | rfl) <;> simp
        rw [hfilt, Finset.card_pair (fun h ↦ hne (Prod.mk.inj h).2)]
        exact ⟨1, rfl⟩
      · have hfilt : T.filter (fun e ↦ e.1 = u) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          obtain ⟨heT, heu⟩ := Finset.mem_filter.1 he
          rcases Finset.mem_insert.1 heT with rfl | he'
          · exact hu heu.symm
          · rw [Finset.mem_singleton.1 he'] at heu; exact hu heu.symm
        rw [hfilt]; simp
  have hComp : IsCompressibleTwisting (cylGrid k P.totalLen) P.gridComp T := by
    refine ⟨hTwist, fun {u u'} huu' ↦ ?_⟩
    rcases (P.gridComp_iff u u').1 huu' with rfl | ⟨_, hui, hu'i, _⟩
    · rfl
    · have hfix : ∀ x : GridPos k P.totalLen, P.isInterior x.col → FixesVertex T x := by
        intro x hxi
        rw [fixesVertex_iff, P.isInterior_iff] at *
        intro v hv
        rcases Finset.mem_insert.1 hv with h | h
        · have := congrArg (fun p : GridPos k P.totalLen × _ ↦ p.1.col.val) h
          dsimp [v01] at this; omega
        · have := congrArg (fun p : GridPos k P.totalLen × _ ↦ p.1.col.val)
            (Finset.mem_singleton.1 h)
          dsimp [v01] at this; omega
      rw [(twistingLocalSet_eq_empty_iff hTwist u).2 (hfix u hui),
          (twistingLocalSet_eq_empty_iff hTwist u').2 (hfix u' hu'i)]
  refine ⟨T, hComp, fun u v _ ↦ ?_⟩
  rw [twistsEdge_iff]
  have hnot_rev1 : (v00, v01) ∉ T := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun h ↦ by
             have := congrArg (fun z : GridPos k P.totalLen ↦ z.col.val) h.1
             dsimp [v00, v01] at this; omega,
           fun h ↦ by
             have := congrArg (fun z : GridPos k P.totalLen ↦ z.col.val) h.1
             dsimp [v00, v01] at this; omega⟩
  have hnot_rev2 : (vk1, v01) ∉ T := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun h ↦ by
             have := congrArg (fun z : GridPos k P.totalLen ↦ z.row.val) h.1
             dsimp [vk1, v01] at this; omega,
           fun h ↦ by
             have := congrArg (fun z : GridPos k P.totalLen ↦ z.row.val) h.1
             dsimp [vk1, v01] at this; omega⟩
  have hiff : ((u, v) ∈ T ∨ (v, u) ∈ T) ↔
      s(u, v) = s(v00, v01) ∨ s(u, v) = colCapEdge P.hk ⟨1, by omega⟩ := by
    simp only [T, colCapEdge_eq, v00, v01, vk1, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, Sym2.eq_iff]
    tauto
  have hnot_both : ¬ ((u, v) ∈ T ∧ (v, u) ∈ T) := by
    rintro ⟨h1, h2⟩
    rcases Finset.mem_insert.1 h1 with h1 | h1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; exact hnot_rev1 h2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.1 h1); exact hnot_rev2 h2
  by_cases h1 : (u, v) ∈ T <;> by_cases h2 : (v, u) ∈ T
  · exact absurd ⟨h1, h2⟩ hnot_both
  · simp only [h1, h2, decide_true, decide_false, Bool.xor_false, true_iff]
    exact hiff.1 (Or.inl h1)
  · simp only [h1, h2, decide_true, decide_false, Bool.false_xor, true_iff]
    exact hiff.1 (Or.inr h2)
  · simp only [h1, h2, decide_false, Bool.xor_self, Bool.false_eq_true, false_iff]
    exact fun h ↦ (hiff.2 h).elim h1 h2

/-- Unified **Theorem `thm:compression-blocking-summary`** builder for any `(k, t)` satisfying
`5 * t + 5 ≤ 2 * k ∨ t = 1` and any `w ≥ 4 * k ^ 2 * (4 * k)!`:
produces a pair `(G, H)` of finite colored graphs over a concrete vertex type `V` with:
- `k * (4 * k * (w / 2) ^ (t + 1)) * 2 ≤ |V| ≤ 8 * k * (2 * (4 * k) + 4 * k * w ^ (t + 1))`
  (order `Θ(w^{t + 1})`),
- `colorClassSize = 8`, `NoConnectedTwins`,
- Spoiler wins the `(k + 1)`-pebble game on `(G, H)`,
- `BlockingEquiv (k + t) R G H` with
  `R = (k * (w / 2) ^ k - 12 * k) / ((3 * k + 3) * (2 * k - 1)) - 2` (`= Ω(w ^ k)`). -/
theorem compression_blocking_summary_of_w {k t w : ℕ} (hk : 3 ≤ k) (ht1 : 1 ≤ t) (htk : t ≤ k - 1)
    (ht_regime : 5 * t + 5 ≤ 2 * k ∨ t = 1) (hw : 4 * k ^ 2 * (4 * k).factorial ≤ w) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G H : ColoredGraph V),
      (k * (4 * k * (w / 2) ^ (t + 1)) * 2 ≤ Fintype.card V ∧
        Fintype.card V ≤ 8 * k * (2 * (4 * k) + 4 * k * w ^ (t + 1))) ∧
      G.colorClassSize = 8 ∧ H.colorClassSize = 8 ∧
      G.NoConnectedTwins ∧ H.NoConnectedTwins ∧
      (∃ r : ℕ, SpoilerPebbleWins G H r (PebblePos.empty (k := k + 1))) ∧
      BlockingEquiv (k + t)
        ((k * (w / 2) ^ k - 12 * k) / ((3 * k + 3) * (2 * k - 1)) - 2) G H := by
  classical
  obtain ⟨p, hp_range, hp_ge, hp_cop_f, hp_cop⟩ := exists_pairwise_coprime_in_half_interval hk hw
  let P : GridCompParams k t := ⟨hk, ht1, htk, p, hp_ge, hp_cop_f, hp_cop⟩
  let V := CompCFIVertex (cylGrid k P.totalLen) P.isCompression_gridComp
  have : Fintype V := Fintype.ofFinite V
  let u₀ : GridPos k P.totalLen := ⟨⟨0, by omega⟩, ⟨0, by have := P.two_le_totalLen; omega⟩⟩
  let v₀ : GridPos k P.totalLen := ⟨⟨0, by omega⟩, ⟨1, by have := P.two_le_totalLen; omega⟩⟩
  let f : Sym2 (GridPos k P.totalLen) → Bool := fun _ ↦ false
  let g : Sym2 (GridPos k P.totalLen) → Bool := fun e ↦ decide (e = s(u₀, v₀))
  have hf_comp : IsCompressible (cylGrid k P.totalLen) P.gridComp f := by
    rw [isCompressible_iff]; intro _ _ _ _ _ _ _ _; rfl
  have hg_comp : IsCompressible (cylGrid k P.totalLen) P.gridComp g :=
    isCompressible_singleEdgeFun_leftEnd P
      ((P.isLeftEnd_iff _).2 (by rw [P.fLen_eq]; dsimp [u₀]; omega))
      ((P.isLeftEnd_iff _).2 (by rw [P.fLen_eq]; dsimp [v₀]; omega))
  have htw₀ : TwistsOnlyEdge (cylGrid k P.totalLen) f g s(u₀, v₀) := by
    rw [twistsOnlyEdge_iff]
    refine ⟨(cylGrid_adj_iff u₀ v₀).2 (Or.inl ⟨rfl, Or.inl rfl⟩), fun a b _ ↦ ?_⟩
    dsimp only [f, g]
    by_cases h : s(a, b) = s(u₀, v₀) <;> simp [h]
  let G := compCFI (cylGrid k P.totalLen) f P.isCompression_gridComp
  let H := compCFI (cylGrid k P.totalLen) g P.isCompression_gridComp
  obtain ⟨T01, hT01_comp, hT01_tw⟩ := singleEdge_col0_to_cap1_twisting P
  let g₁ : Sym2 (GridPos k P.totalLen) → Bool := twistEdgeFun T01 g
  let e₁ : Sym2 (GridPos k P.totalLen) := colCapEdge P.hk ⟨1, by have := P.two_le_totalLen; omega⟩
  have hne01 : s(u₀, v₀) ≠ e₁ := by
    intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      (have := congrArg (fun z : GridPos k P.totalLen ↦ z.col.val) h1
       simp only [u₀] at this; omega)
  have htw₁ : TwistsOnlyEdge (cylGrid k P.totalLen) f g₁ e₁ := by
    rw [twistsOnlyEdge_iff]
    refine ⟨colCapEdge_mem_edgeSet P.hk ⟨1, by have := P.two_le_totalLen; omega⟩,
      fun a b hadj ↦ ?_⟩
    have h1 := (twistsOnlyEdge_iff.1 htw₀).2 a b hadj
    have h2 := hT01_tw a b hadj
    rw [twistsEdge_iff] at h2
    simp only [g₁, twistEdgeFun_apply, f, g, ne_eq] at h1 ⊢
    by_cases ha : s(a, b) = s(u₀, v₀) <;> by_cases hb : s(a, b) = e₁
    · exact absurd (ha.symm.trans hb) hne01
    · have ht : xor (decide ((a, b) ∈ T01)) (decide ((b, a) ∈ T01)) = true := h2.2 (Or.inl ha)
      simp [ha, ht, hne01]
    · have ht : xor (decide ((a, b) ∈ T01)) (decide ((b, a) ∈ T01)) = true := h2.2 (Or.inr hb)
      simp [hb, ht, hne01.symm]
    · have ht : xor (decide ((a, b) ∈ T01)) (decide ((b, a) ∈ T01)) = false :=
        Bool.eq_false_iff.2 fun h ↦ (h2.1 h).elim ha hb
      simp [ha, hb, ht]
  have hIsoH : ColoredGraph.Iso H (compCFI (cylGrid k P.totalLen) g₁ P.isCompression_gridComp) := by
    let ψ := twistingIso hT01_comp.isTwisting g
    have hpres := twistingIso_preserves_cfiEquiv hT01_comp g
    have hinv_pres : ∀ x y, cfiEquiv P.gridComp (ψ.toEquiv.symm x) (ψ.toEquiv.symm y) ↔
        cfiEquiv P.gridComp x y := fun x y ↦ by
      rw [← hpres (ψ.toEquiv.symm x) (ψ.toEquiv.symm y), ψ.toEquiv.apply_symm_apply,
          ψ.toEquiv.apply_symm_apply]
    let toF : V → V := Quotient.lift (fun x ↦ cfiQuot P.isCompression_gridComp (ψ.toEquiv x))
      fun x y h ↦ (cfiQuot_eq_iff P.isCompression_gridComp).2
        ((hpres x y).2 ((cfiQuot_eq_iff P.isCompression_gridComp).1 (Quotient.sound h)))
    let invF : V → V := Quotient.lift (fun x ↦ cfiQuot P.isCompression_gridComp (ψ.toEquiv.symm x))
      fun x y h ↦ (cfiQuot_eq_iff P.isCompression_gridComp).2
        ((hinv_pres x y).2 ((cfiQuot_eq_iff P.isCompression_gridComp).1 (Quotient.sound h)))
    refine
      { toEquiv :=
          { toFun := toF
            invFun := invF
            left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by
              change cfiQuot P.isCompression_gridComp (ψ.toEquiv.symm (ψ.toEquiv x)) = _
              rw [ψ.toEquiv.symm_apply_apply]
            right_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by
              change cfiQuot P.isCompression_gridComp (ψ.toEquiv (ψ.toEquiv.symm x)) = _
              rw [ψ.toEquiv.apply_symm_apply] }
        map_adj_iff' := fun {q₁ q₂} ↦ Quotient.inductionOn₂ q₁ q₂ fun x y ↦ by
          have hg₁_eq : g₁ = @twistEdgeFun _ LinearOrder.toDecidableEq T01 g := by
            dsimp only [g₁]; congr; exact Subsingleton.elim _ _
          change (compCFI _ g₁ P.isCompression_gridComp).Adj
              (cfiQuot P.isCompression_gridComp (ψ.toEquiv x))
              (cfiQuot P.isCompression_gridComp (ψ.toEquiv y)) ↔
            H.Adj (cfiQuot P.isCompression_gridComp x) (cfiQuot P.isCompression_gridComp y)
          rw [hg₁_eq, compCFI_adj_iff, compCFI_adj_iff]
          constructor
          · rintro ⟨x', y', hx', hy', hadj'⟩
            refine ⟨ψ.toEquiv.symm x', ψ.toEquiv.symm y', ?_, ?_, ?_⟩
            · rw [cfiQuot_eq_iff]
              have h1 := (hinv_pres x' (ψ.toEquiv x)).2 ((cfiQuot_eq_iff _).1 hx')
              rwa [ψ.toEquiv.symm_apply_apply] at h1
            · rw [cfiQuot_eq_iff]
              have h1 := (hinv_pres y' (ψ.toEquiv y)).2 ((cfiQuot_eq_iff _).1 hy')
              rwa [ψ.toEquiv.symm_apply_apply] at h1
            · exact (ψ.map_adj_iff' (u := ψ.toEquiv.symm x') (v := ψ.toEquiv.symm y')).1
                (by simpa using hadj')
          · rintro ⟨x', y', hx', hy', hadj'⟩
            exact ⟨ψ.toEquiv x', ψ.toEquiv y',
              (cfiQuot_eq_iff _).2 ((hpres x' x).2 ((cfiQuot_eq_iff _).1 hx')),
              (cfiQuot_eq_iff _).2 ((hpres y' y).2 ((cfiQuot_eq_iff _).1 hy')),
              ψ.map_adj_iff'.2 hadj'⟩
        map_color' := fun q ↦ Quotient.inductionOn q fun x ↦ by
          change (compCFI _ g₁ P.isCompression_gridComp).color
              (cfiQuot P.isCompression_gridComp (ψ.toEquiv x)) =
            H.color (cfiQuot P.isCompression_gridComp x)
          rw [compCFI_color_quot, compCFI_color_quot, twistingIso_origin] }
  let R_rob := (P.intLen / 2 - 12 * k) / ((3 * k + 3) * (2 * k - 1))
  have hrob : RobberBlockingWins (cylGrid k P.totalLen) P.gridComp R_rob
      (fun _ : Fin (k + t) ↦ none) e₁ :=
    compression_lower_bound_blocking_gen P ht_regime ⟨1, by have := P.two_le_totalLen; omega⟩
      (Or.inl ⟨Nat.zero_lt_one, by dsimp; rw [P.fLen_eq]; omega⟩)
  have hblk_g1 : BlockingEquiv (k + t) (R_rob - 2) G
      (compCFI (cylGrid k P.totalLen) g₁ P.isCompression_gridComp) := by
    by_cases hR2 : 2 ≤ R_rob
    · exact blockingEquiv_compCFI_of_robberBlockingWins (by omega) P.isCompression_gridComp htw₁
        (by rwa [show R_rob - 2 + 2 = R_rob by omega])
    · rw [show R_rob - 2 = 0 by omega, blockingEquiv_iff, duplicatorBlockingWins_iff]
      intro hsp
      cases hsp with
      | invalid hni => exact hni (isPartialIsoWithBlocking_empty G _)
  have hblk_H : BlockingEquiv (k + t) (R_rob - 2) G H := by
    rw [blockingEquiv_iff, duplicatorBlockingWins_iff] at hblk_g1 ⊢
    intro hsp
    apply hblk_g1
    have hpull : ∀ {r' : ℕ} {P₀ : BlockingPos (k + t) V V},
        SpoilerBlockingWins G H r' P₀ →
        SpoilerBlockingWins G (compCFI (cylGrid k P.totalLen) g₁ P.isCompression_gridComp) r'
          (fun i ↦ (P₀ i).map fun ⟨a, b, mode⟩ ↦ (a, hIsoH.toEquiv b, mode)) := by
      intro r' P₀ hS
      induction hS with
      | invalid hni =>
        refine .invalid fun hok ↦ hni ?_
        rw [isPartialIsoWithBlocking_iff] at hok ⊢
        refine ⟨?_, fun i j a b hi hj ↦ hok.2 i j a (hIsoH.toEquiv b)
          (by simp [hi]) (by simp [hj])⟩
        rw [isPartialIso_iff]
        refine ⟨fun i a b hi ↦ ?_, fun i j a₁ b₁ a₂ b₂ hi hj ↦ ?_⟩
        · have h1 := hok.1.color_eq (i := i) (u := a) (v := hIsoH.toEquiv b) (by
            have hreg := BlockingPos.regularPart_eq_some_iff.1 hi
            exact BlockingPos.regularPart_eq_some (by simp [hreg]))
          rwa [hIsoH.map_color' b] at h1
        · have h1 := hok.1.pair_iff (i := i) (j := j) (u₁ := a₁) (v₁ := hIsoH.toEquiv b₁)
            (u₂ := a₂) (v₂ := hIsoH.toEquiv b₂)
            (BlockingPos.regularPart_eq_some (by simp [BlockingPos.regularPart_eq_some_iff.1 hi]))
            (BlockingPos.regularPart_eq_some (by simp [BlockingPos.regularPart_eq_some_iff.1 hj]))
          exact ⟨h1.1.trans hIsoH.toEquiv.injective.eq_iff,
            h1.2.trans (hIsoH.map_adj_iff' (u := b₁) (v := b₂))⟩
      | @regularLeft _ P₀ p u _ ih =>
        refine .regularLeft p u fun v' ↦ ?_
        have hstep := ih (hIsoH.toEquiv.symm v')
        convert hstep using 1
        funext i; by_cases hip : i = p
        · subst hip; simp [BlockingPos.place_apply]
        · simp [BlockingPos.place_apply, Function.update_of_ne hip]
      | @regularRight _ P₀ p v _ ih =>
        refine .regularRight p (hIsoH.toEquiv v) fun u' ↦ ?_
        have hstep := ih u'
        convert hstep using 1
        funext i; by_cases hip : i = p
        · subst hip; simp [BlockingPos.place_apply]
        · simp [BlockingPos.place_apply, Function.update_of_ne hip]
      | @blocking _ P₀ p u v _ _ ihR ihB =>
        refine .blocking p u (hIsoH.toEquiv v) ?_ ?_
        · convert ihR using 1
          funext i; by_cases hip : i = p
          · subst hip; simp [BlockingPos.place_apply]
          · simp [BlockingPos.place_apply, Function.update_of_ne hip]
        · convert ihB using 1
          funext i; by_cases hip : i = p
          · subst hip; simp [BlockingPos.place_apply]
          · simp [BlockingPos.place_apply, Function.update_of_ne hip]
    have hmap_empty :
        (fun i : Fin (k + t) ↦ (BlockingPos.empty (k := k + t) (V := V) (W := V) i).map
          fun ⟨a, b, mode⟩ ↦ (a, hIsoH.toEquiv b, mode)) = BlockingPos.empty := by
      funext i; simp [BlockingPos.empty_apply]
    rw [← hmap_empty]
    exact hpull hsp
  have hInt_ge : k * (w / 2) ^ k ≤ P.intLen / 2 := by
    have hprod : (w / 2) ^ k ≤ ∏ s : Fin k, P.p s := by
      calc (w / 2) ^ k = ∏ _s : Fin k, (w / 2) := by simp
        _ ≤ ∏ s : Fin k, P.p s := Finset.prod_le_prod fun s _ ↦ by
            dsimp only [P]; have := (hp_range s).1; omega
    have hfull : 4 * k * (w / 2) ^ k ≤ P.fullPeriod := by
      rw [P.fullPeriod_eq]; exact Nat.mul_le_mul_left _ hprod
    have h2 := P.two_mul_intLen
    have h4 : 4 * (k * (w / 2) ^ k) = 4 * k * (w / 2) ^ k := by ring
    omega
  have hR_le : (k * (w / 2) ^ k - 12 * k) / ((3 * k + 3) * (2 * k - 1)) - 2 ≤ R_rob - 2 :=
    Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.sub_le_sub_right hInt_ge _)) 2
  refine ⟨V, inferInstance, inferInstance, G, H,
    P.card_compCFI_gridComp_bounds hp_range,
    P.compCFI_gridComp_colorClassSize f, P.compCFI_gridComp_colorClassSize g,
    P.compCFI_gridComp_noConnectedTwins f, P.compCFI_gridComp_noConnectedTwins g,
    ⟨k * P.totalLen, spoilerPebbleWins_cylGrid_compCFI P hf_comp hg_comp htw₀⟩,
    blockingEquiv_iff.2 (DuplicatorBlockingWins.mono hR_le (blockingEquiv_iff.1 hblk_H))⟩

/-- **Theorem `thm:compression-blocking-summary`** (`arXiv:2407.17947`, Section 6.2 & Appendix D):
for all `k ≥ 3`, `1 ≤ t ≤ 2k/5 - 1`, and all `w ≥ 4k² (4k)!` (corresponding to `n ≈ w^{t+1}`),
there exist colored graphs `G, H` of order `Θ(w^{t+1})` and color class size `8` with no connected
twins such that Spoiler wins the `(k + 1)`-pebble game on `(G, H)` while Duplicator wins
`Ω(w ^ k)` rounds of the `(k + t)`-pebble game with blocking on `(G, H)`. -/
theorem compression_blocking_summary {k t w : ℕ} (hk : 3 ≤ k) (ht1 : 1 ≤ t)
    (ht5 : 5 * t + 5 ≤ 2 * k) (hw : 4 * k ^ 2 * (4 * k).factorial ≤ w) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G H : ColoredGraph V),
      (k * (4 * k * (w / 2) ^ (t + 1)) * 2 ≤ Fintype.card V ∧
        Fintype.card V ≤ 8 * k * (2 * (4 * k) + 4 * k * w ^ (t + 1))) ∧
      G.colorClassSize = 8 ∧ H.colorClassSize = 8 ∧
      G.NoConnectedTwins ∧ H.NoConnectedTwins ∧
      (∃ r : ℕ, SpoilerPebbleWins G H r (PebblePos.empty (k := k + 1))) ∧
      BlockingEquiv (k + t)
        ((k * (w / 2) ^ k - 12 * k) / ((3 * k + 3) * (2 * k - 1)) - 2) G H :=
  compression_blocking_summary_of_w hk ht1 (by omega) (Or.inl ht5) hw

/-- Sharp `t = 1` specialization of **Theorem `thm:compression-blocking-summary`** for all `k ≥ 3`
(yielding `Ω(n^{k / 2})` rounds in the `(k + 1)`-pebble game with blocking for Theorem 1). -/
theorem compression_blocking_summary_t1 {k w : ℕ} (hk : 3 ≤ k)
    (hw : 4 * k ^ 2 * (4 * k).factorial ≤ w) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G H : ColoredGraph V),
      (k * (4 * k * (w / 2) ^ 2) * 2 ≤ Fintype.card V ∧
        Fintype.card V ≤ 8 * k * (2 * (4 * k) + 4 * k * w ^ 2)) ∧
      G.colorClassSize = 8 ∧ H.colorClassSize = 8 ∧
      G.NoConnectedTwins ∧ H.NoConnectedTwins ∧
      (∃ r : ℕ, SpoilerPebbleWins G H r (PebblePos.empty (k := k + 1))) ∧
      BlockingEquiv (k + 1)
        ((k * (w / 2) ^ k - 12 * k) / ((3 * k + 3) * (2 * k - 1)) - 2) G H :=
  compression_blocking_summary_of_w hk le_rfl (by omega) (Or.inr rfl) hw

end BlockingSummary

end Papers.arxiv_2407_17947
