module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Mao, Guangxu Yang, Jiapeng Zhang,
   "Gadgetless Lifting Beats Round Elimination: Improved Lower Bounds for Pointer Chasing",
   arXiv:2411.10996 (v1), https://arxiv.org/abs/2411.10996. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10996.DecompositionSampling

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2: Relating Accuracy and Average Fixed Size

Formalization of Lemma 3.3 (`lem:accuracy`, `Proof.tex:146-152`), Claim 3.4 (`claim:hard:part`,
`Proof.tex:159-164`), and Claim 3.5 (`claim:bad:probability`, `Proof.tex:165-167`) from Mao, Yang,
and Zhang (`arXiv:2411.10996`):

1. **Single-round exit decomposition (`dsRoundExit`)**: structural factorization of one active
   speaker round in `HasExactRoundsEveryPath` into round-exit pairs `(w, q₁)`.
2. **Claim 3.4 (`claim_hard_part`, `claim_hard_part_even`)**: on any terminal piece `q` of `DS(Π)`
   with `q.bad = false`, the fraction of `(f_A, f_B) ∈ q.X ×ˢ q.Y` where `Π(f_A, f_B) = PC_k` is
   at most `⌊(n + 1) / 2⌋ * n ^ (-gammaParam n)` for all `n ≥ 2`, and `= n ^ (1 - gammaParam n) / 2`
   when `Even n`, plus **odd-`n` counterexample (`not_claim_hard_part_odd`)** for `n = 3, k = 2`.
3. **Claim 3.5 (`claim_bad_probability`)**: `Pr[bad = true] ≤ n ^ (-gammaParam n) * (k - 1) *
   avgFixedSize (gammaParam n) Π`.
4. **Lemma 3.3 (`lem_accuracy`, `lem_accuracy_even`)**: upper bound on uniform
   `protocolAccuracy k Π` in terms of `avgFixedSize (gammaParam n) Π`.
-/

public section

namespace Papers.arxiv_2411_10996

open Cslib.Communication Finset PaperLib
open scoped BigOperators

/-! ### 1. Single-Round Exit Decomposition (`dsRoundExit`) -/

/-- Collects the `(subtree, piece)` pairs emerging immediately when the current speaker `turn`'s
active round ends (`!isAliceNode child` for `turn = true`, `!isBobNode child` for `turn =
  false`). -/
noncomputable def dsRoundExit {n : ℕ} [NeZero n] (γ : ℝ) (turn : Bool) :
    Protocol (Func n) (Func n) Bool → DSPiece n →
      List (Protocol (Func n) (Func n) Bool × DSPiece n)
  | .output out, q => [(.output out, q)]
  | .alice send u₀ u₁, q =>
    if turn then
      (dsAliceChildren γ send u₀ u₁ q).flatMap fun bq ↦
        if bq.1 then
          if isAliceNode u₁ then dsRoundExit γ true u₁ bq.2 else [(u₁, bq.2)]
        else
          if isAliceNode u₀ then dsRoundExit γ true u₀ bq.2 else [(u₀, bq.2)]
    else [(.alice send u₀ u₁, q)]
  | .bob send u₀ u₁, q =>
    if !turn then
      (dsBobChildren γ send u₀ u₁ q).flatMap fun bq ↦
        if bq.1 then
          if isBobNode u₁ then dsRoundExit γ false u₁ bq.2 else [(u₁, bq.2)]
        else
          if isBobNode u₀ then dsRoundExit γ false u₀ bq.2 else [(u₀, bq.2)]
    else [(.bob send u₀ u₁, q)]
termination_by u _ => u.depth
decreasing_by
  all_goals simp only [Protocol.depth_alice, Protocol.depth_bob]; omega

/-- Factoring `dsSubtreePieces` through the end of one active speaker round `dsRoundExit`. -/
theorem dsSubtreePieces_eq_roundExit_flatMap {n : ℕ} [NeZero n] (γ : ℝ) (turn : Bool) :
    ∀ (u : Protocol (Func n) (Func n) Bool) (q₀ : DSPiece n),
      dsSubtreePieces γ u q₀ =
        (dsRoundExit γ turn u q₀).flatMap fun wq ↦ dsSubtreePieces γ wq.1 wq.2 := by
  intro u
  induction u with
  | output out =>
    intro q₀
    simp [dsRoundExit]
  | alice send u₀ u₁ ih₀ ih₁ =>
    intro q₀
    cases turn with
    | false =>
      simp [dsRoundExit]
    | true =>
      rw [dsSubtreePieces_alice, dsRoundExit]
      simp only [↓reduceIte, List.flatMap_assoc]
      refine congrArg (List.flatMap · _) (funext fun bq ↦ ?_)
      cases hb : bq.1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs with hA₀
        · exact ih₀ bq.2
        · simp
      · simp only [↓reduceIte]
        split_ifs with hA₁
        · exact ih₁ bq.2
        · simp
  | bob send u₀ u₁ ih₀ ih₁ =>
    intro q₀
    cases turn with
    | true =>
      simp [dsRoundExit]
    | false =>
      rw [dsSubtreePieces_bob, dsRoundExit]
      simp only [Bool.not_false, ↓reduceIte, List.flatMap_assoc]
      refine congrArg (List.flatMap · _) (funext fun bq ↦ ?_)
      cases hb : bq.1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs with hB₀
        · exact ih₀ bq.2
        · simp
      · simp only [↓reduceIte]
        split_ifs with hB₁
        · exact ih₁ bq.2
        · simp

/-- When a child `w` of an active `turn` round is not owned by `turn`,
`HasExactRoundsIn true r turn w` implies `HasExactRoundsEveryPath r (!turn) w`. -/
private theorem hasExactRoundsEveryPath_of_nonSpeaker {X Y Z : Type*} {r : ℕ} {turn : Bool}
    {w : Protocol X Y Z}
    (hnon : (if turn then isAliceNode w else isBobNode w) = false)
    (hex : PaperLib.CommunicationComplexity.HasExactRoundsIn true r turn w) :
    PaperLib.CommunicationComplexity.HasExactRoundsEveryPath r (!turn) w := by
  cases turn with
  | true =>
    cases w with
    | output _ =>
      cases r with
      | zero => trivial
      | succ _ => cases hex
    | alice _ _ _ => simp at hnon
    | bob _ _ _ =>
      cases r with
      | zero => cases hex
      | succ m => exact hex
  | false =>
    cases w with
    | output _ =>
      cases r with
      | zero => trivial
      | succ _ => cases hex
    | bob _ _ _ => simp at hnon
    | alice _ _ _ =>
      cases r with
      | zero => cases hex
      | succ m => exact hex

/-- Properties of Alice's active round exit `dsRoundExit (gammaParam n) true u q₀`. -/
private theorem dsRoundExit_alice_spec {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (prot : Protocol (Func n) (Func n) Bool) {r : ℕ} :
    ∀ (u : Protocol (Func n) (Func n) Bool) (q₀ : DSPiece n),
      isAliceNode u = true →
      (∀ s p₀ p₁, u = .alice s p₀ p₁ →
        PaperLib.CommunicationComplexity.HasExactRoundsIn true r true p₀ ∧
        PaperLib.CommunicationComplexity.HasExactRoundsIn true r true p₁) →
      PaperLib.CommunicationComplexity.subtreeAt prot q₀.path = some u →
      SpeakerMatchesRound u q₀.roundIdx →
      DSLoopInvariant prot q₀ →
      let E := dsRoundExit (gammaParam n) true u q₀
      (∀ wq ∈ E,
        PaperLib.CommunicationComplexity.HasExactRoundsEveryPath r false wq.1 ∧
        PaperLib.CommunicationComplexity.subtreeAt prot wq.2.path = some wq.1 ∧
        SpeakerMatchesRound wq.1 wq.2.roundIdx ∧
        DSLoopInvariant prot wq.2 ∧
        wq.2.roundIdx = q₀.roundIdx + 1 ∧
        wq.2.X ⊆ q₀.X ∧ wq.2.Y = q₀.Y ∧ wq.2.JA ⊆ q₀.JA ∧ wq.2.JB = q₀.JB ∧
        (∀ fA ∈ wq.2.X, fA q₀.ptr = wq.2.ptr) ∧
        wq.2.bad = (q₀.bad || decide (wq.2.ptr ∉ q₀.JB))) ∧
      E.Pairwise (fun a b ↦ Disjoint a.2.X b.2.X) := by
  intro u
  induction u with
  | output _ => intro _ hA; simp at hA
  | bob _ _ _ _ _ => intro _ hA; simp at hA
  | alice send u₀ u₁ ih₀ ih₁ =>
    intro q₀ _ hex hsub hspk hinv
    obtain ⟨hex₀, hex₁⟩ := hex send u₀ u₁ rfl
    rw [dsRoundExit]
    simp only [↓reduceIte]
    set roundEnds : Bool → Bool := fun b ↦ !isAliceNode (cond b u₁ u₀)
    set S := dsSideStep (gammaParam n) send roundEnds q₀.ptr q₀.JA q₀.JB q₀.X
    have hS := dsSideStep_isSidePartition (gammaParam n) send roundEnds
      q₀.ptr q₀.JA q₀.JB q₀.X
    have hparity0 : (q₀.roundIdx - 1) % 2 = 0 := hspk.2.1 send u₀ u₁ rfl
    let childPiece (s : SideStepPiece n) : DSPiece n :=
      { path := q₀.path ++ [s.branch]
        roundIdx := if roundEnds s.branch then q₀.roundIdx + 1 else q₀.roundIdx
        ptr := s.ptr'
        X := s.part
        Y := q₀.Y
        JA := s.active
        JB := q₀.JB
        bad := q₀.bad || s.raised }
    let branchExit (s : SideStepPiece n) :
        List (Protocol (Func n) (Func n) Bool × DSPiece n) :=
      if s.branch then
        if isAliceNode u₁ then dsRoundExit (gammaParam n) true u₁ (childPiece s)
        else [(u₁, childPiece s)]
      else
        if isAliceNode u₀ then dsRoundExit (gammaParam n) true u₀ (childPiece s)
        else [(u₀, childPiece s)]
    have hflat : (dsAliceChildren (gammaParam n) send u₀ u₁ q₀).flatMap
        (fun bq ↦
          if bq.1 then
            if isAliceNode u₁ then dsRoundExit (gammaParam n) true u₁ bq.2 else [(u₁, bq.2)]
          else
            if isAliceNode u₀ then dsRoundExit (gammaParam n) true u₀ bq.2 else [(u₀, bq.2)]) =
        S.flatMap branchExit := by
      rw [flatMap_dsAliceChildren]
      rfl
    rw [hflat]
    have hstep : ∀ s ∈ S,
        (∀ wq ∈ branchExit s,
          PaperLib.CommunicationComplexity.HasExactRoundsEveryPath r false wq.1 ∧
          PaperLib.CommunicationComplexity.subtreeAt prot wq.2.path = some wq.1 ∧
          SpeakerMatchesRound wq.1 wq.2.roundIdx ∧
          DSLoopInvariant prot wq.2 ∧
          wq.2.roundIdx = q₀.roundIdx + 1 ∧
          wq.2.X ⊆ s.part ∧ wq.2.Y = q₀.Y ∧ wq.2.JA ⊆ s.active ∧ wq.2.JB = q₀.JB ∧
          (∀ fA ∈ wq.2.X, fA q₀.ptr = wq.2.ptr) ∧
          wq.2.bad = (q₀.bad || decide (wq.2.ptr ∉ q₀.JB))) ∧
        (branchExit s).Pairwise (fun a b ↦ Disjoint a.2.X b.2.X) := by
      intro s hs
      obtain ⟨hs_ne, hs_dense, hs_fix, hs_noend, hs_end⟩ :=
        dsSideStep_invariant_props hn send roundEnds q₀.ptr q₀.JA q₀.JB q₀.X
          hinv.heart_fixed_A s hs
      have hsub₁ : PaperLib.CommunicationComplexity.subtreeAt prot (childPiece s).path =
          some (cond s.branch u₁ u₀) := by
        obtain ⟨fA₀, hfA₀⟩ := hs_ne
        obtain ⟨fB₀, hfB₀⟩ := hinv.nonempty_Y
        exact (reachesNode_append_alice hsub
          (hinv.diamond_sub_rect fA₀ (hS.part_subset s hs hfA₀) fB₀ hfB₀)
          (hS.branch_eq s hs fA₀ hfA₀)).2
      have hreach₁ : ∀ fA ∈ s.part, ∀ fB ∈ q₀.Y,
          PaperLib.CommunicationComplexity.reachesNode prot (childPiece s).path fA fB :=
        fun fA hfA fB hfB ↦ (reachesNode_append_alice hsub
          (hinv.diamond_sub_rect fA (hS.part_subset s hs hfA) fB hfB)
          (hS.branch_eq s hs fA hfA)).1
      have hr1 := hinv.spade_pointer_fixed.1
      cases hb : s.branch
      · rw [hb] at hsub₁
        by_cases hA₀ : isAliceNode u₀ = true
        · have hend0 : roundEnds false = false := by simp [roundEnds, hA₀]
          obtain ⟨hptr0, hraised0⟩ := hs_noend (hb ▸ hend0)
          have hinv₁ : DSLoopInvariant prot (childPiece s) := by
            refine ⟨hs_ne, hinv.nonempty_Y, hreach₁, hs_dense, hinv.club_dense_B,
              hs_fix, hinv.heart_fixed_B, ⟨by simp [childPiece, hb, hend0, hr1],
                fun fA hfA fB hfB ↦ ?_⟩⟩
            simpa [childPiece, hb, hend0, hptr0] using
              hinv.spade_pointer_fixed.2 fA (hS.part_subset s hs hfA) fB hfB
          have hspk₁ : SpeakerMatchesRound u₀ (childPiece s).roundIdx := by
            refine ⟨by simp [childPiece, hb, hend0, hr1],
              fun _ _ _ _ ↦ by simp [childPiece, hb, hend0, hparity0], fun _ _ _ hu ↦ ?_⟩
            rw [hu] at hA₀; simp at hA₀
          have hex_u₀ : ∀ s' p₀ p₁, u₀ = .alice s' p₀ p₁ →
              PaperLib.CommunicationComplexity.HasExactRoundsIn true r true p₀ ∧
              PaperLib.CommunicationComplexity.HasExactRoundsIn true r true p₁ := by
            intro s' p₀ p₁ hu₀; rw [hu₀] at hex₀; cases r <;> exact hex₀
          obtain ⟨hrec, hpw⟩ := ih₀ (childPiece s) hA₀ hex_u₀ hsub₁ hspk₁ hinv₁
          simp only [branchExit, hb, Bool.false_eq_true, ↓reduceIte, hA₀]
          refine ⟨fun wq hwq ↦ ?_, hpw⟩
          obtain ⟨he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11⟩ := hrec wq hwq
          simp only [childPiece, hb, hend0, Bool.false_eq_true, ↓reduceIte, hptr0, hraised0,
            Bool.or_false] at he5 he6 he7 he8 he9 he10 he11
          exact ⟨he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11⟩
        · have hA₀_f : isAliceNode u₀ = false := Bool.eq_false_iff.mpr hA₀
          have hend1 : roundEnds false = true := by simp [roundEnds, hA₀_f]
          obtain ⟨_, hconst, hraised1⟩ := hs_end (hb ▸ hend1)
          have hinv₁ : DSLoopInvariant prot (childPiece s) := by
            refine ⟨hs_ne, hinv.nonempty_Y, hreach₁, hs_dense, hinv.club_dense_B,
              hs_fix, hinv.heart_fixed_B, ⟨by simp [childPiece, hb, hend1], fun fA hfA fB hfB ↦ ?_⟩⟩
            have hr_eq : (q₀.roundIdx - 1) + 1 = q₀.roundIdx := by omega
            have hp0 : pointerAt (q₀.roundIdx - 1) fA fB =
                q₀.ptr := hinv.spade_pointer_fixed.2 fA (hS.part_subset s hs hfA) fB hfB
            simp only [childPiece, hb, hend1, ↓reduceIte, Nat.add_sub_cancel]
            rw [← hr_eq, pointerAt_succ_of_even hparity0, hp0, hconst fA hfA]
          have hspk₁ : SpeakerMatchesRound u₀ (childPiece s).roundIdx := by
            refine ⟨by simp [childPiece, hb, hend1], fun _ _ _ hu ↦ ?_, fun _ _ _ _ ↦ ?_⟩
            · rw [hu] at hA₀_f; simp at hA₀_f
            · simp only [childPiece, hb, hend1, ↓reduceIte, Nat.add_sub_cancel]; omega
          have hex_out := hasExactRoundsEveryPath_of_nonSpeaker (turn := true)
            (by simp [hA₀_f]) hex₀
          simp only [branchExit, hb, Bool.false_eq_true, ↓reduceIte, hA₀_f]
          refine ⟨fun wq hwq ↦ ?_, List.pairwise_singleton _ _⟩
          simp only [List.mem_singleton] at hwq
          subst hwq
          exact ⟨hex_out, hsub₁, hspk₁, hinv₁, by simp [childPiece, hb, hend1],
            Subset.refl _, rfl, Subset.refl _, rfl, hconst,
            by simp [childPiece, hraised1]⟩
      · rw [hb] at hsub₁
        by_cases hA₁ : isAliceNode u₁ = true
        · have hend0 : roundEnds true = false := by simp [roundEnds, hA₁]
          obtain ⟨hptr0, hraised0⟩ := hs_noend (hb ▸ hend0)
          have hinv₁ : DSLoopInvariant prot (childPiece s) := by
            refine ⟨hs_ne, hinv.nonempty_Y, hreach₁, hs_dense, hinv.club_dense_B,
              hs_fix, hinv.heart_fixed_B, ⟨by simp [childPiece, hb, hend0, hr1],
                fun fA hfA fB hfB ↦ ?_⟩⟩
            simpa [childPiece, hb, hend0, hptr0] using
              hinv.spade_pointer_fixed.2 fA (hS.part_subset s hs hfA) fB hfB
          have hspk₁ : SpeakerMatchesRound u₁ (childPiece s).roundIdx := by
            refine ⟨by simp [childPiece, hb, hend0, hr1],
              fun _ _ _ _ ↦ by simp [childPiece, hb, hend0, hparity0], fun _ _ _ hu ↦ ?_⟩
            rw [hu] at hA₁; simp at hA₁
          have hex_u₁ : ∀ s' p₀ p₁, u₁ = .alice s' p₀ p₁ →
              PaperLib.CommunicationComplexity.HasExactRoundsIn true r true p₀ ∧
              PaperLib.CommunicationComplexity.HasExactRoundsIn true r true p₁ := by
            intro s' p₀ p₁ hu₁; rw [hu₁] at hex₁; cases r <;> exact hex₁
          obtain ⟨hrec, hpw⟩ := ih₁ (childPiece s) hA₁ hex_u₁ hsub₁ hspk₁ hinv₁
          simp only [branchExit, hb, ↓reduceIte, hA₁]
          refine ⟨fun wq hwq ↦ ?_, hpw⟩
          obtain ⟨he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11⟩ := hrec wq hwq
          simp only [childPiece, hb, hend0, Bool.false_eq_true, ↓reduceIte, hptr0, hraised0,
            Bool.or_false] at he5 he6 he7 he8 he9 he10 he11
          exact ⟨he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11⟩
        · have hA₁_f : isAliceNode u₁ = false := Bool.eq_false_iff.mpr hA₁
          have hend1 : roundEnds true = true := by simp [roundEnds, hA₁_f]
          obtain ⟨_, hconst, hraised1⟩ := hs_end (hb ▸ hend1)
          have hinv₁ : DSLoopInvariant prot (childPiece s) := by
            refine ⟨hs_ne, hinv.nonempty_Y, hreach₁, hs_dense, hinv.club_dense_B,
              hs_fix, hinv.heart_fixed_B, ⟨by simp [childPiece, hb, hend1], fun fA hfA fB hfB ↦ ?_⟩⟩
            have hr_eq : (q₀.roundIdx - 1) + 1 = q₀.roundIdx := by omega
            have hp0 : pointerAt (q₀.roundIdx - 1) fA fB =
                q₀.ptr := hinv.spade_pointer_fixed.2 fA (hS.part_subset s hs hfA) fB hfB
            simp only [childPiece, hb, hend1, ↓reduceIte, Nat.add_sub_cancel]
            rw [← hr_eq, pointerAt_succ_of_even hparity0, hp0, hconst fA hfA]
          have hspk₁ : SpeakerMatchesRound u₁ (childPiece s).roundIdx := by
            refine ⟨by simp [childPiece, hb, hend1], fun _ _ _ hu ↦ ?_, fun _ _ _ _ ↦ ?_⟩
            · rw [hu] at hA₁_f; simp at hA₁_f
            · simp only [childPiece, hb, hend1, ↓reduceIte, Nat.add_sub_cancel]; omega
          have hex_out := hasExactRoundsEveryPath_of_nonSpeaker (turn := true)
            (by simp [hA₁_f]) hex₁
          simp only [branchExit, hb, hA₁_f, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun wq hwq ↦ ?_, List.pairwise_singleton _ _⟩
          simp only [List.mem_singleton] at hwq
          subst hwq
          exact ⟨hex_out, hsub₁, hspk₁, hinv₁, by simp [childPiece, hb, hend1],
            Subset.refl _, rfl, Subset.refl _, rfl, hconst,
            by simp [childPiece, hraised1]⟩
    refine ⟨?_, ?_⟩
    · intro wq hwq
      obtain ⟨s, hs, hwq_s⟩ := List.mem_flatMap.mp hwq
      obtain ⟨he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11⟩ :=
        (hstep s hs).1 wq hwq_s
      exact ⟨he1, he2, he3, he4, he5, he6.trans (hS.part_subset s hs), he7,
        he8.trans (hS.active_subset s hs), he9, he10, he11⟩
    · rw [List.pairwise_flatMap]
      refine ⟨fun s hs ↦ (hstep s hs).2, ?_⟩
      have hpw_map : (S.map branchExit).Pairwise
          (fun L₁ L₂ ↦ ∀ a ∈ L₁, ∀ b ∈ L₂, Disjoint a.2.X b.2.X) := by
        rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ hS.pairwise_disjoint
        intro s₁ s₂ hs₁ hs₂ hdisj a ha b hb
        exact Disjoint.mono (((hstep s₁ hs₁).1 a ha).2.2.2.2.2.1)
          (((hstep s₂ hs₂).1 b hb).2.2.2.2.2.1) hdisj
      simpa [List.pairwise_map] using hpw_map

/-- Symmetric properties of Bob's active round exit `dsRoundExit (gammaParam n) false u q₀`. -/
private theorem dsRoundExit_bob_spec {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (prot : Protocol (Func n) (Func n) Bool) {r : ℕ} :
    ∀ (u : Protocol (Func n) (Func n) Bool) (q₀ : DSPiece n),
      isBobNode u = true →
      (∀ s p₀ p₁, u = .bob s p₀ p₁ →
        PaperLib.CommunicationComplexity.HasExactRoundsIn true r false p₀ ∧
        PaperLib.CommunicationComplexity.HasExactRoundsIn true r false p₁) →
      PaperLib.CommunicationComplexity.subtreeAt prot q₀.path = some u →
      SpeakerMatchesRound u q₀.roundIdx →
      DSLoopInvariant prot q₀ →
      let E := dsRoundExit (gammaParam n) false u q₀
      (∀ wq ∈ E,
        PaperLib.CommunicationComplexity.HasExactRoundsEveryPath r true wq.1 ∧
        PaperLib.CommunicationComplexity.subtreeAt prot wq.2.path = some wq.1 ∧
        SpeakerMatchesRound wq.1 wq.2.roundIdx ∧
        DSLoopInvariant prot wq.2 ∧
        wq.2.roundIdx = q₀.roundIdx + 1 ∧
        wq.2.X = q₀.X ∧ wq.2.Y ⊆ q₀.Y ∧ wq.2.JA = q₀.JA ∧ wq.2.JB ⊆ q₀.JB ∧
        (∀ fB ∈ wq.2.Y, fB q₀.ptr = wq.2.ptr) ∧
        wq.2.bad = (q₀.bad || decide (wq.2.ptr ∉ q₀.JA))) ∧
      E.Pairwise (fun a b ↦ Disjoint a.2.Y b.2.Y) := by
  intro u
  induction u with
  | output _ => intro _ hB; simp at hB
  | alice _ _ _ _ _ => intro _ hB; simp at hB
  | bob send u₀ u₁ ih₀ ih₁ =>
    intro q₀ _ hex hsub hspk hinv
    obtain ⟨hex₀, hex₁⟩ := hex send u₀ u₁ rfl
    rw [dsRoundExit]
    simp only [Bool.not_false, ↓reduceIte]
    set roundEnds : Bool → Bool := fun b ↦ !isBobNode (cond b u₁ u₀)
    set S := dsSideStep (gammaParam n) send roundEnds q₀.ptr q₀.JB q₀.JA q₀.Y
    have hS := dsSideStep_isSidePartition (gammaParam n) send roundEnds
      q₀.ptr q₀.JB q₀.JA q₀.Y
    have hparity1 : (q₀.roundIdx - 1) % 2 = 1 := hspk.2.2 send u₀ u₁ rfl
    let childPiece (s : SideStepPiece n) : DSPiece n :=
      { path := q₀.path ++ [s.branch]
        roundIdx := if roundEnds s.branch then q₀.roundIdx + 1 else q₀.roundIdx
        ptr := s.ptr'
        X := q₀.X
        Y := s.part
        JA := q₀.JA
        JB := s.active
        bad := q₀.bad || s.raised }
    let branchExit (s : SideStepPiece n) :
        List (Protocol (Func n) (Func n) Bool × DSPiece n) :=
      if s.branch then
        if isBobNode u₁ then dsRoundExit (gammaParam n) false u₁ (childPiece s)
        else [(u₁, childPiece s)]
      else
        if isBobNode u₀ then dsRoundExit (gammaParam n) false u₀ (childPiece s)
        else [(u₀, childPiece s)]
    have hflat : (dsBobChildren (gammaParam n) send u₀ u₁ q₀).flatMap
        (fun bq ↦
          if bq.1 then
            if isBobNode u₁ then dsRoundExit (gammaParam n) false u₁ bq.2 else [(u₁, bq.2)]
          else
            if isBobNode u₀ then dsRoundExit (gammaParam n) false u₀ bq.2 else [(u₀, bq.2)]) =
        S.flatMap branchExit := by
      rw [flatMap_dsBobChildren]
      rfl
    rw [hflat]
    have hstep : ∀ s ∈ S,
        (∀ wq ∈ branchExit s,
          PaperLib.CommunicationComplexity.HasExactRoundsEveryPath r true wq.1 ∧
          PaperLib.CommunicationComplexity.subtreeAt prot wq.2.path = some wq.1 ∧
          SpeakerMatchesRound wq.1 wq.2.roundIdx ∧
          DSLoopInvariant prot wq.2 ∧
          wq.2.roundIdx = q₀.roundIdx + 1 ∧
          wq.2.X = q₀.X ∧ wq.2.Y ⊆ s.part ∧ wq.2.JA = q₀.JA ∧ wq.2.JB ⊆ s.active ∧
          (∀ fB ∈ wq.2.Y, fB q₀.ptr = wq.2.ptr) ∧
          wq.2.bad = (q₀.bad || decide (wq.2.ptr ∉ q₀.JA))) ∧
        (branchExit s).Pairwise (fun a b ↦ Disjoint a.2.Y b.2.Y) := by
      intro s hs
      obtain ⟨hs_ne, hs_dense, hs_fix, hs_noend, hs_end⟩ :=
        dsSideStep_invariant_props hn send roundEnds q₀.ptr q₀.JB q₀.JA q₀.Y
          hinv.heart_fixed_B s hs
      have hsub₁ : PaperLib.CommunicationComplexity.subtreeAt prot (childPiece s).path =
          some (cond s.branch u₁ u₀) := by
        obtain ⟨fA₀, hfA₀⟩ := hinv.nonempty_X
        obtain ⟨fB₀, hfB₀⟩ := hs_ne
        exact (reachesNode_append_bob hsub
          (hinv.diamond_sub_rect fA₀ hfA₀ fB₀ (hS.part_subset s hs hfB₀))
          (hS.branch_eq s hs fB₀ hfB₀)).2
      have hreach₁ : ∀ fA ∈ q₀.X, ∀ fB ∈ s.part,
          PaperLib.CommunicationComplexity.reachesNode prot (childPiece s).path fA fB :=
        fun fA hfA fB hfB ↦ (reachesNode_append_bob hsub
          (hinv.diamond_sub_rect fA hfA fB (hS.part_subset s hs hfB))
          (hS.branch_eq s hs fB hfB)).1
      have hr1 := hinv.spade_pointer_fixed.1
      cases hb : s.branch
      · rw [hb] at hsub₁
        by_cases hB₀ : isBobNode u₀ = true
        · have hend0 : roundEnds false = false := by simp [roundEnds, hB₀]
          obtain ⟨hptr0, hraised0⟩ := hs_noend (hb ▸ hend0)
          have hinv₁ : DSLoopInvariant prot (childPiece s) := by
            refine ⟨hinv.nonempty_X, hs_ne, hreach₁, hinv.club_dense_A, hs_dense,
              hinv.heart_fixed_A, hs_fix, ⟨by simp [childPiece, hb, hend0, hr1],
                fun fA hfA fB hfB ↦ ?_⟩⟩
            simpa [childPiece, hb, hend0, hptr0] using
              hinv.spade_pointer_fixed.2 fA hfA fB (hS.part_subset s hs hfB)
          have hspk₁ : SpeakerMatchesRound u₀ (childPiece s).roundIdx := by
            refine ⟨by simp [childPiece, hb, hend0, hr1],
              fun _ _ _ hu ↦ ?_, fun _ _ _ _ ↦ by simp [childPiece, hb, hend0, hparity1]⟩
            rw [hu] at hB₀; simp at hB₀
          have hex_u₀ : ∀ s' p₀ p₁, u₀ = .bob s' p₀ p₁ →
              PaperLib.CommunicationComplexity.HasExactRoundsIn true r false p₀ ∧
              PaperLib.CommunicationComplexity.HasExactRoundsIn true r false p₁ := by
            intro s' p₀ p₁ hu₀; rw [hu₀] at hex₀; cases r <;> exact hex₀
          obtain ⟨hrec, hpw⟩ := ih₀ (childPiece s) hB₀ hex_u₀ hsub₁ hspk₁ hinv₁
          simp only [branchExit, hb, Bool.false_eq_true, ↓reduceIte, hB₀]
          refine ⟨fun wq hwq ↦ ?_, hpw⟩
          obtain ⟨he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11⟩ := hrec wq hwq
          simp only [childPiece, hb, hend0, Bool.false_eq_true, ↓reduceIte, hptr0, hraised0,
            Bool.or_false] at he5 he6 he7 he8 he9 he10 he11
          exact ⟨he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11⟩
        · have hB₀_f : isBobNode u₀ = false := Bool.eq_false_iff.mpr hB₀
          have hend1 : roundEnds false = true := by simp [roundEnds, hB₀_f]
          obtain ⟨_, hconst, hraised1⟩ := hs_end (hb ▸ hend1)
          have hinv₁ : DSLoopInvariant prot (childPiece s) := by
            refine ⟨hinv.nonempty_X, hs_ne, hreach₁, hinv.club_dense_A, hs_dense,
              hinv.heart_fixed_A, hs_fix, ⟨by simp [childPiece, hb, hend1], fun fA hfA fB hfB ↦ ?_⟩⟩
            have hr_eq : (q₀.roundIdx - 1) + 1 = q₀.roundIdx := by omega
            have hp0 : pointerAt (q₀.roundIdx - 1) fA fB =
                q₀.ptr := hinv.spade_pointer_fixed.2 fA hfA fB (hS.part_subset s hs hfB)
            simp only [childPiece, hb, hend1, ↓reduceIte, Nat.add_sub_cancel]
            rw [← hr_eq, pointerAt_succ_of_odd hparity1, hp0, hconst fB hfB]
          have hspk₁ : SpeakerMatchesRound u₀ (childPiece s).roundIdx := by
            refine ⟨by simp [childPiece, hb, hend1], fun _ _ _ _ ↦ ?_, fun _ _ _ hu ↦ ?_⟩
            · simp only [childPiece, hb, hend1, ↓reduceIte, Nat.add_sub_cancel]; omega
            · rw [hu] at hB₀_f; simp at hB₀_f
          have hex_out := hasExactRoundsEveryPath_of_nonSpeaker (turn := false)
            (by simp [hB₀_f]) hex₀
          simp only [branchExit, hb, Bool.false_eq_true, ↓reduceIte, hB₀_f]
          refine ⟨fun wq hwq ↦ ?_, List.pairwise_singleton _ _⟩
          simp only [List.mem_singleton] at hwq
          subst hwq
          exact ⟨hex_out, hsub₁, hspk₁, hinv₁, by simp [childPiece, hb, hend1],
            rfl, Subset.refl _, rfl, Subset.refl _, hconst,
            by simp [childPiece, hraised1]⟩
      · rw [hb] at hsub₁
        by_cases hB₁ : isBobNode u₁ = true
        · have hend0 : roundEnds true = false := by simp [roundEnds, hB₁]
          obtain ⟨hptr0, hraised0⟩ := hs_noend (hb ▸ hend0)
          have hinv₁ : DSLoopInvariant prot (childPiece s) := by
            refine ⟨hinv.nonempty_X, hs_ne, hreach₁, hinv.club_dense_A, hs_dense,
              hinv.heart_fixed_A, hs_fix, ⟨by simp [childPiece, hb, hend0, hr1],
                fun fA hfA fB hfB ↦ ?_⟩⟩
            simpa [childPiece, hb, hend0, hptr0] using
              hinv.spade_pointer_fixed.2 fA hfA fB (hS.part_subset s hs hfB)
          have hspk₁ : SpeakerMatchesRound u₁ (childPiece s).roundIdx := by
            refine ⟨by simp [childPiece, hb, hend0, hr1],
              fun _ _ _ hu ↦ ?_, fun _ _ _ _ ↦ by simp [childPiece, hb, hend0, hparity1]⟩
            rw [hu] at hB₁; simp at hB₁
          have hex_u₁ : ∀ s' p₀ p₁, u₁ = .bob s' p₀ p₁ →
              PaperLib.CommunicationComplexity.HasExactRoundsIn true r false p₀ ∧
              PaperLib.CommunicationComplexity.HasExactRoundsIn true r false p₁ := by
            intro s' p₀ p₁ hu₁; rw [hu₁] at hex₁; cases r <;> exact hex₁
          obtain ⟨hrec, hpw⟩ := ih₁ (childPiece s) hB₁ hex_u₁ hsub₁ hspk₁ hinv₁
          simp only [branchExit, hb, ↓reduceIte, hB₁]
          refine ⟨fun wq hwq ↦ ?_, hpw⟩
          obtain ⟨he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11⟩ := hrec wq hwq
          simp only [childPiece, hb, hend0, Bool.false_eq_true, ↓reduceIte, hptr0, hraised0,
            Bool.or_false] at he5 he6 he7 he8 he9 he10 he11
          exact ⟨he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11⟩
        · have hB₁_f : isBobNode u₁ = false := Bool.eq_false_iff.mpr hB₁
          have hend1 : roundEnds true = true := by simp [roundEnds, hB₁_f]
          obtain ⟨_, hconst, hraised1⟩ := hs_end (hb ▸ hend1)
          have hinv₁ : DSLoopInvariant prot (childPiece s) := by
            refine ⟨hinv.nonempty_X, hs_ne, hreach₁, hinv.club_dense_A, hs_dense,
              hinv.heart_fixed_A, hs_fix, ⟨by simp [childPiece, hb, hend1], fun fA hfA fB hfB ↦ ?_⟩⟩
            have hr_eq : (q₀.roundIdx - 1) + 1 = q₀.roundIdx := by omega
            have hp0 : pointerAt (q₀.roundIdx - 1) fA fB =
                q₀.ptr := hinv.spade_pointer_fixed.2 fA hfA fB (hS.part_subset s hs hfB)
            simp only [childPiece, hb, hend1, ↓reduceIte, Nat.add_sub_cancel]
            rw [← hr_eq, pointerAt_succ_of_odd hparity1, hp0, hconst fB hfB]
          have hspk₁ : SpeakerMatchesRound u₁ (childPiece s).roundIdx := by
            refine ⟨by simp [childPiece, hb, hend1], fun _ _ _ _ ↦ ?_, fun _ _ _ hu ↦ ?_⟩
            · simp only [childPiece, hb, hend1, ↓reduceIte, Nat.add_sub_cancel]; omega
            · rw [hu] at hB₁_f; simp at hB₁_f
          have hex_out := hasExactRoundsEveryPath_of_nonSpeaker (turn := false)
            (by simp [hB₁_f]) hex₁
          simp only [branchExit, hb, hB₁_f, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun wq hwq ↦ ?_, List.pairwise_singleton _ _⟩
          simp only [List.mem_singleton] at hwq
          subst hwq
          exact ⟨hex_out, hsub₁, hspk₁, hinv₁, by simp [childPiece, hb, hend1],
            rfl, Subset.refl _, rfl, Subset.refl _, hconst,
            by simp [childPiece, hraised1]⟩
    refine ⟨?_, ?_⟩
    · intro wq hwq
      obtain ⟨s, hs, hwq_s⟩ := List.mem_flatMap.mp hwq
      obtain ⟨he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11⟩ :=
        (hstep s hs).1 wq hwq_s
      exact ⟨he1, he2, he3, he4, he5, he6, he7.trans (hS.part_subset s hs),
        he8, he9.trans (hS.active_subset s hs), he10, he11⟩
    · rw [List.pairwise_flatMap]
      refine ⟨fun s hs ↦ (hstep s hs).2, ?_⟩
      have hpw_map : (S.map branchExit).Pairwise
          (fun L₁ L₂ ↦ ∀ a ∈ L₁, ∀ b ∈ L₂, Disjoint a.2.Y b.2.Y) := by
        rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ hS.pairwise_disjoint
        intro s₁ s₂ hs₁ hs₂ hdisj a ha b hb
        exact Disjoint.mono (((hstep s₁ hs₁).1 a ha).2.2.2.2.2.2.1)
          (((hstep s₂ hs₂).1 b hb).2.2.2.2.2.2.1) hdisj
      simpa [List.pairwise_map] using hpw_map

/-- Exact-round terminal invariant by induction on remaining rounds `R`: every terminal piece `q`
has `q.roundIdx = q₀.roundIdx + R`, and if `q.bad = false` then `q.ptr` lies in the next speaker's
active set (`JA` if `R` flips `turn` to `true`, `JB` otherwise). -/
theorem dsSubtreePieces_exactRounds_terminal {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (prot : Protocol (Func n) (Func n) Bool) :
    ∀ (R : ℕ) (turn : Bool) (u : Protocol (Func n) (Func n) Bool) (q₀ : DSPiece n),
      PaperLib.CommunicationComplexity.HasExactRoundsEveryPath R turn u →
      PaperLib.CommunicationComplexity.subtreeAt prot q₀.path = some u →
      SpeakerMatchesRound u q₀.roundIdx →
      DSLoopInvariant prot q₀ →
      (q₀.bad = false → q₀.ptr ∈ (if turn then q₀.JA else q₀.JB)) →
      ∀ q ∈ dsSubtreePieces (gammaParam n) u q₀,
        q.roundIdx = q₀.roundIdx + R ∧
          (q.bad = false →
            q.ptr ∈ (if (if R % 2 = 0 then turn else !turn) then q.JA else q.JB)) := by
  intro R
  induction R with
  | zero =>
    intro turn u q₀ hex _ _ _ hptr q hq
    cases u with
    | alice _ _ _ => cases turn <;> cases hex
    | bob _ _ _ => cases turn <;> cases hex
    | output out =>
      simp only [dsSubtreePieces_output, List.mem_singleton] at hq
      subst hq
      exact ⟨by simp, fun hbad ↦ by simpa using hptr hbad⟩
  | succ r ih =>
    intro turn u q₀ hex hsub hspk hinv _ q hq
    rw [dsSubtreePieces_eq_roundExit_flatMap (gammaParam n) turn u q₀] at hq
    obtain ⟨wq, hwq, hq_sub⟩ := List.mem_flatMap.mp hq
    cases turn with
    | true =>
      cases hu : u with
      | output _ => rw [hu] at hex; cases hex
      | bob _ _ _ => rw [hu] at hex; cases hex
      | alice send u₀ u₁ =>
        rw [hu] at hex hwq hsub hspk
        obtain ⟨hrec, _⟩ := dsRoundExit_alice_spec hn prot (.alice send u₀ u₁) q₀ rfl
          (fun _ _ _ h ↦ by injection h with _ hp₀ hp₁; subst hp₀ hp₁; exact hex)
          hsub hspk hinv
        obtain ⟨hex₁, hsub₁, hspk₁, hinv₁, hr₁, _, _, _, _, _, hbad₁⟩ := hrec wq hwq
        have hptr₁ : wq.2.bad = false → wq.2.ptr ∈ wq.2.JB := by
          intro hb0
          rw [hrec wq hwq |>.2.2.2.2.2.2.2.2.1]
          rw [hbad₁, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not] at hb0
          exact hb0.2
        obtain ⟨hround, hmem⟩ := ih false wq.1 wq.2 hex₁ hsub₁ hspk₁ hinv₁
          (fun hb0 ↦ by simpa using hptr₁ hb0) q hq_sub
        refine ⟨by omega, fun hb0 ↦ ?_⟩
        have hpar : (if (r + 1) % 2 = 0 then true else false) =
            (if r % 2 = 0 then false else true) := by
          by_cases hr_even : r % 2 = 0
          · have h1 : (r + 1) % 2 = 1 := by omega
            simp [hr_even, h1]
          · have h0 : (r + 1) % 2 = 0 := by omega
            simp [hr_even, h0]
        simpa [hpar] using hmem hb0
    | false =>
      cases hu : u with
      | output _ => rw [hu] at hex; cases hex
      | alice _ _ _ => rw [hu] at hex; cases hex
      | bob send u₀ u₁ =>
        rw [hu] at hex hwq hsub hspk
        obtain ⟨hrec, _⟩ := dsRoundExit_bob_spec hn prot (.bob send u₀ u₁) q₀ rfl
          (fun _ _ _ h ↦ by injection h with _ hp₀ hp₁; subst hp₀ hp₁; exact hex)
          hsub hspk hinv
        obtain ⟨hex₁, hsub₁, hspk₁, hinv₁, hr₁, _, _, _, _, _, hbad₁⟩ := hrec wq hwq
        have hptr₁ : wq.2.bad = false → wq.2.ptr ∈ wq.2.JA := by
          intro hb0
          rw [hrec wq hwq |>.2.2.2.2.2.2.2.1]
          rw [hbad₁, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not] at hb0
          exact hb0.2
        obtain ⟨hround, hmem⟩ := ih true wq.1 wq.2 hex₁ hsub₁ hspk₁ hinv₁
          (fun hb0 ↦ by simpa using hptr₁ hb0) q hq_sub
        refine ⟨by omega, fun hb0 ↦ ?_⟩
        have hpar : (if (r + 1) % 2 = 0 then false else true) =
            (if r % 2 = 0 then true else false) := by
          by_cases hr_even : r % 2 = 0
          · have h1 : (r + 1) % 2 = 1 := by omega
            simp [hr_even, h1]
          · have h0 : (r + 1) % 2 = 0 := by omega
            simp [hr_even, h0]
        simpa [hpar] using hmem hb0

/-! ### 2. Claim 3.4 (`claim_hard_part`) and Odd-`n` Counterexample -/

private theorem card_parity_match_le {n : ℕ} [NeZero n] {γ : ℝ}
    {J : Finset (Fin n)} {W : Finset (Func n)} (hW : W.Nonempty)
    (hd : IsGammaDense n γ J (PaperLib.CommunicationComplexity.flatProjPMF W hW J))
    {z : Fin n} (hz : z ∈ J) (out : Bool) :
    (#(W.filter fun f ↦ pointerParity (f z) = out) : ℝ) ≤
      #(Finset.univ.filter fun σ : Fin n ↦ pointerParity σ = out) *
        (#W * (n : ℝ) ^ (-γ)) := by
  have hW_pos : (0 : ℝ) < #W := Nat.cast_pos.mpr (Finset.card_pos.mpr hW)
  let S : Finset (Fin n) := Finset.univ.filter fun σ : Fin n ↦ pointerParity σ = out
  have hbi : S.biUnion (fun σ ↦ W.filter fun f ↦ f z = σ) =
      W.filter (fun f ↦ pointerParity (f z) = out) := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, S]
    exact ⟨fun ⟨σ, hσ, hf, hfz⟩ ↦ ⟨hf, hfz ▸ hσ⟩, fun ⟨hf, hp⟩ ↦ ⟨f z, hp, hf, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin n))
      (fun σ : Fin n ↦ W.filter fun f ↦ f z = σ) := by
    intro σ₁ _ σ₂ _ hne
    refine Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ hne ?_
    rw [← (Finset.mem_filter.mp hf₁).2, (Finset.mem_filter.mp hf₂).2]
  have hnat : #(W.filter fun f ↦ pointerParity (f z) = out) =
      ∑ σ ∈ S, #(W.filter fun f ↦ f z = σ) := by
    rw [← hbi, Finset.card_biUnion hdisj]
  have hreal : (#(W.filter fun f ↦ pointerParity (f z) = out) : ℝ) =
      ∑ σ ∈ S, (#(W.filter fun f ↦ f z = σ) : ℝ) := by
    exact_mod_cast hnat
  rw [hreal]
  calc (∑ σ ∈ S, (#(W.filter fun f ↦ f z = σ) : ℝ))
      ≤ ∑ _ ∈ S, (#W * (n : ℝ) ^ (-γ)) := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have h1 := (div_le_iff₀ hW_pos).mp
          (PaperLib.CommunicationComplexity.flatProjPMF_singleton_le_rpow hW hd hz σ)
        linarith
    _ = #S * (#W * (n : ℝ) ^ (-γ)) := by simp

/-- **Claim 3.4 (`claim:hard:part`, `Proof.tex:159-164`)** for all `n ≥ 2` and `k ≥ 1`: on any
terminal piece `q ∈ dsPieces (gammaParam n) Π` with `q.bad = false`, the fraction of `(f_A, f_B)`
in `q.X ×ˢ q.Y` where `Π.run f_A f_B = pointerChase k f_A f_B` is at most
`⌊(n + 1) / 2⌋ * n ^ (-gammaParam n)`. -/
theorem claim_hard_part {n : ℕ} [NeZero n] (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k)
    {prot : Protocol (Func n) (Func n) Bool} (hA : StartsWithAlice prot)
    (hex : PaperLib.CommunicationComplexity.HasExactRoundsEveryPath (k - 1) true prot)
    {q : DSPiece n} (hq : q ∈ dsPieces (gammaParam n) prot) (hbad : q.bad = false) :
    (#((q.X ×ˢ q.Y).filter fun p ↦ prot.run p.1 p.2 = pointerChase k p.1 p.2) : ℝ) /
        ((#q.X * #q.Y : ℕ) : ℝ) ≤
      (((n + 1) / 2 : ℕ) : ℝ) * (n : ℝ) ^ (-gammaParam n) := by
  have hspk : SpeakerMatchesRound prot (dsInitPiece n).roundIdx := by
    refine ⟨le_rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ h ↦ ?_⟩
    rw [h] at hA
    exact False.elim hA
  have hinv := lem_invariant hn hA q hq
  obtain ⟨hround, hmem⟩ :=
    dsSubtreePieces_exactRounds_terminal hn prot (k - 1) true prot (dsInitPiece n)
    hex rfl hspk (dsInitPiece_invariant hn prot) (fun _ ↦ Finset.mem_univ _) q hq
  obtain ⟨_, _, _, _, _, _, _, out, hout⟩ :=
    (dsSubtreePieces_partition (gammaParam n) prot (dsInitPiece n)
      Finset.univ_nonempty Finset.univ_nonempty).1 q hq
  have hrk : q.roundIdx - 1 = k - 1 := by simp at hround; omega
  have hptr_k1 : ∀ fA ∈ q.X, ∀ fB ∈ q.Y,
      pointerAt (k - 1) fA fB = q.ptr := by
    intro fA hfA fB hfB
    simpa [hrk] using hinv.spade_pointer_fixed.2 fA hfA fB hfB
  have hXY_pos : (0 : ℝ) < ((#q.X * #q.Y : ℕ) : ℝ) := by
    have hX := Finset.card_pos.mpr hinv.nonempty_X
    have hY := Finset.card_pos.mpr hinv.nonempty_Y
    exact_mod_cast Nat.mul_pos hX hY
  rw [div_le_iff₀ hXY_pos]
  have hk_eq : (k - 1) + 1 = k := by omega
  by_cases hpar : (k - 1) % 2 = 0
  · have hzJA : q.ptr ∈ q.JA := by simpa [hpar] using hmem hbad
    have hfilt_eq : ((q.X ×ˢ q.Y).filter fun p ↦ prot.run p.1 p.2 = pointerChase k p.1 p.2) =
        (q.X.filter fun fA ↦ pointerParity (fA q.ptr) = out) ×ˢ q.Y := by
      ext ⟨fA, fB⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨fun ⟨⟨hfA, hfB⟩, heq⟩ ↦ ⟨⟨hfA, ?_⟩, hfB⟩,
        fun ⟨⟨hfA, hp⟩, hfB⟩ ↦ ⟨⟨hfA, hfB⟩, ?_⟩⟩
      · rw [hout fA hfA fB hfB, pointerChase_eq_pointerParity, ← hk_eq,
          pointerAt_succ_of_even hpar, hptr_k1 fA hfA fB hfB] at heq
        exact heq.symm
      · rw [hout fA hfA fB hfB, pointerChase_eq_pointerParity, ← hk_eq,
          pointerAt_succ_of_even hpar, hptr_k1 fA hfA fB hfB]
        exact hp.symm
    rw [hfilt_eq, Finset.card_product, Nat.cast_mul, Nat.cast_mul]
    have h1 := card_parity_match_le hinv.nonempty_X hinv.club_dense_A hzJA out
    have h2 : (#(Finset.univ.filter fun σ : Fin n ↦ pointerParity σ = out) : ℝ) ≤
        (((n + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast PaperLib.CommunicationComplexity.card_filter_pointerParity_le n out
    calc (#(q.X.filter fun fA ↦ pointerParity (fA q.ptr) = out) : ℝ) * #q.Y
        ≤ (#(Finset.univ.filter fun σ : Fin n ↦ pointerParity σ = out) *
            (#q.X * (n : ℝ) ^ (-gammaParam n))) * #q.Y :=
          mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ ≤ ((((n + 1) / 2 : ℕ) : ℝ) * (#q.X * (n : ℝ) ^ (-gammaParam n))) * #q.Y :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2 (by positivity)) (Nat.cast_nonneg _)
      _ = (((n + 1) / 2 : ℕ) : ℝ) * (n : ℝ) ^ (-gammaParam n) * (#q.X * #q.Y) := by ring
  · have hpar1 : (k - 1) % 2 = 1 := by omega
    have hzJB : q.ptr ∈ q.JB := by simpa [hpar] using hmem hbad
    have hfilt_eq : ((q.X ×ˢ q.Y).filter fun p ↦ prot.run p.1 p.2 = pointerChase k p.1 p.2) =
        q.X ×ˢ (q.Y.filter fun fB ↦ pointerParity (fB q.ptr) = out) := by
      ext ⟨fA, fB⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨fun ⟨⟨hfA, hfB⟩, heq⟩ ↦ ⟨hfA, hfB, ?_⟩,
        fun ⟨hfA, hfB, hp⟩ ↦ ⟨⟨hfA, hfB⟩, ?_⟩⟩
      · rw [hout fA hfA fB hfB, pointerChase_eq_pointerParity, ← hk_eq,
          pointerAt_succ_of_odd hpar1, hptr_k1 fA hfA fB hfB] at heq
        exact heq.symm
      · rw [hout fA hfA fB hfB, pointerChase_eq_pointerParity, ← hk_eq,
          pointerAt_succ_of_odd hpar1, hptr_k1 fA hfA fB hfB]
        exact hp.symm
    rw [hfilt_eq, Finset.card_product, Nat.cast_mul, Nat.cast_mul]
    have h1 := card_parity_match_le hinv.nonempty_Y hinv.club_dense_B hzJB out
    have h2 : (#(Finset.univ.filter fun σ : Fin n ↦ pointerParity σ = out) : ℝ) ≤
        (((n + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast PaperLib.CommunicationComplexity.card_filter_pointerParity_le n out
    calc (#q.X : ℝ) * #(q.Y.filter fun fB ↦ pointerParity (fB q.ptr) = out)
        ≤ (#q.X : ℝ) * (#(Finset.univ.filter fun σ : Fin n ↦ pointerParity σ = out) *
            (#q.Y * (n : ℝ) ^ (-gammaParam n))) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ ≤ (#q.X : ℝ) * ((((n + 1) / 2 : ℕ) : ℝ) * (#q.Y * (n : ℝ) ^ (-gammaParam n))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2 (by positivity)) (Nat.cast_nonneg _)
      _ = (((n + 1) / 2 : ℕ) : ℝ) * (n : ℝ) ^ (-gammaParam n) * (#q.X * #q.Y) := by ring

/-- **Claim 3.4 verbatim for even `n` (`Proof.tex:162`)**: when `Even n` (`n ≥ 2`), the conditional
accuracy on any `bad = false` output rectangle of `DS(Π)` is at most
`(n : ℝ) ^ (1 - gammaParam n) / 2`. -/
theorem claim_hard_part_even {n : ℕ} [NeZero n] (hn : 2 ≤ n) (heven : Even n)
    {k : ℕ} (hk : 1 ≤ k) {prot : Protocol (Func n) (Func n) Bool} (hA : StartsWithAlice prot)
    (hex : PaperLib.CommunicationComplexity.HasExactRoundsEveryPath (k - 1) true prot)
    {q : DSPiece n} (hq : q ∈ dsPieces (gammaParam n) prot) (hbad : q.bad = false) :
    (#((q.X ×ˢ q.Y).filter fun p ↦ prot.run p.1 p.2 = pointerChase k p.1 p.2) : ℝ) /
        ((#q.X * #q.Y : ℕ) : ℝ) ≤
      (n : ℝ) ^ (1 - gammaParam n) / 2 := by
  have h1 := claim_hard_part hn hk hA hex hq hbad
  obtain ⟨m, rfl⟩ := heven
  have hhalf : (((m + m + 1) / 2 : ℕ) : ℝ) = ((m + m : ℕ) : ℝ) / 2 := by
    have hnat : (m + m + 1) / 2 = m := by omega
    rw [hnat, Nat.cast_add]
    ring
  have hn_pos : (0 : ℝ) < (m + m : ℕ) := by positivity
  rw [hhalf] at h1
  refine h1.trans_eq ?_
  rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one]
  ring

/-- **Odd-`n` counterexample to literal `n ^ (1 - γ) / 2` in Claim 3.4 (`Proof.tex:162, 195`,
and the `n ^ (1 - γ) / 2` first term in Lemma 3.3 at `Proof.tex:150`)**: on `n = 3, k = 2`, the
`1`-round Alice-first protocol outputting `true` (matching the majority parity `{0, 2}` in `Fin 3`)
achieves uniform accuracy `protocolAccuracy 2 prot = 2 / 3 > 3 ^ (1 - gammaParam 3) / 2` and has a
terminal piece `q` with `q.bad = false` whose piece accuracy is `2 / 3 > 3 ^ (1 - gammaParam 3) / 2`
(Lemma 3.3's full RHS still exceeds `2 / 3` here because `avgFixedSize > 0`). -/
theorem not_claim_hard_part_odd :
    let prot : Protocol (Func 3) (Func 3) Bool :=
      .alice (fun _ ↦ false) (.output true) (.output true)
    StartsWithAlice prot ∧
      PaperLib.CommunicationComplexity.HasExactRoundsEveryPath (2 - 1) true prot ∧
      protocolAccuracy 2 prot > (3 : ℝ) ^ (1 - gammaParam 3) / 2 ∧
      ∃ q ∈ dsPieces (gammaParam 3) prot,
        q.bad = false ∧
        (#((q.X ×ˢ q.Y).filter fun p ↦ prot.run p.1 p.2 = pointerChase 2 p.1 p.2) : ℝ) /
            ((#q.X * #q.Y : ℕ) : ℝ) >
          (3 : ℝ) ^ (1 - gammaParam 3) / 2 := by
  intro prot
  have hr3 : (3 : ℝ) ^ (1 - gammaParam 3) = (2 : ℝ) ^ (1 / 10 : ℝ) := by
    simpa using rpow_one_sub_gammaParam (by decide : 2 ≤ 3)
  have hfib : ∀ z : Fin 3,
      #(Finset.univ.filter fun fB : Func 3 ↦ pointerParity (fB z) = true) = 18 := by
    intro z; fin_cases z <;> decide
  refine ⟨trivial, ⟨trivial, trivial⟩, ?_, ?_⟩
  · have hacc : protocolAccuracy 2 prot = 2 / 3 := by
      let fib (fA : Func 3) : Finset (Func 3 × Func 3) :=
        ({fA} : Finset (Func 3)) ×ˢ
          (Finset.univ.filter fun fB : Func 3 ↦ pointerParity (fB (fA 0)) = true)
      have hbi : (Finset.univ : Finset (Func 3)).biUnion fib =
          Finset.univ.filter (fun p : Func 3 × Func 3 ↦
            prot.run p.1 p.2 = pointerChase 2 p.1 p.2) := by
        ext ⟨fA, fB⟩
        simp only [fib, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_singleton, Finset.mem_filter, exists_eq_left']
        have hrun : prot.run fA fB = true := rfl
        have hpc : pointerChase 2 fA fB = pointerParity (fB (fA 0)) := rfl
        rw [hrun, hpc, eq_comm]
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Func 3))) fib := by
        intro f₁ _ f₂ _ hne
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
        have h1 : p.1 = f₁ := Finset.mem_singleton.mp (Finset.mem_product.mp hp₁).1
        have h2 : p.1 = f₂ := Finset.mem_singleton.mp (Finset.mem_product.mp hp₂).1
        exact h1.symm.trans h2
      have hcard : #(Finset.univ.filter fun p : Func 3 × Func 3 ↦
          prot.run p.1 p.2 = pointerChase 2 p.1 p.2) = 486 := by
        rw [← hbi, Finset.card_biUnion hdisj]
        have hterm : ∀ fA : Func 3, #(fib fA) = 18 := fun fA ↦ by
          simp [fib, hfib (fA 0)]
        simp [hterm]
      have hmul := protocolAccuracy_mul_pow 2 prot
      rw [hcard] at hmul
      norm_num at hmul
      linarith
    rw [hacc, hr3]
    have hlt := two_rpow_one_tenth_lt
    linarith
  · have hsum := dsPieces_sum_card (gammaParam 3) prot
    have hlen : 0 < (dsPieces (gammaParam 3) prot).length := by
      cases hL : dsPieces (gammaParam 3) prot with
      | nil => simp [hL] at hsum
      | cons _ _ => simp
    let q := (dsPieces (gammaParam 3) prot)[0]
    have hq : q ∈ dsPieces (gammaParam 3) prot := List.getElem_mem hlen
    have hinv := lem_invariant (by decide : 2 ≤ 3) (prot := prot) trivial q hq
    have hq_Y : q.Y = Finset.univ ∧ q.bad = false := by
      have hmem := hq
      dsimp only [prot] at hmem
      rw [dsPieces_alice] at hmem
      obtain ⟨bq, hbq, hq_sub⟩ := List.mem_flatMap.mp hmem
      have hb_props := mem_dsAliceChildren_dsInitPiece hbq
      cases hb : bq.1
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, dsSubtreePieces_output,
          List.mem_singleton] at hq_sub
        rw [hq_sub]; exact hb_props
      · simp only [hb, ↓reduceIte, dsSubtreePieces_output, List.mem_singleton] at hq_sub
        rw [hq_sub]; exact hb_props
    have hround : q.roundIdx = 2 :=
      (dsSubtreePieces_exactRounds_terminal (by decide : 2 ≤ 3) prot 1 true prot (dsInitPiece 3)
        ⟨trivial, trivial⟩ rfl
        ⟨le_rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ h ↦ by dsimp only [prot] at h; cases h⟩
        (dsInitPiece_invariant (by decide) prot) (fun _ ↦ Finset.mem_univ _) q hq).1
    have hfilt : ((q.X ×ˢ q.Y).filter fun p ↦ prot.run p.1 p.2 = pointerChase 2 p.1 p.2) =
        q.X ×ˢ (Finset.univ.filter fun fB : Func 3 ↦ pointerParity (fB q.ptr) = true) := by
      rw [hq_Y.1]
      ext ⟨fA, fB⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, true_and]
      have hrun : prot.run fA fB = true := by simp [prot]
      rw [hrun]
      refine and_congr_right fun hfA ↦ ?_
      have hp1 : pointerAt 1 fA fB = q.ptr := by
        have hp0 := hinv.spade_pointer_fixed.2 fA hfA fB (hq_Y.1.symm ▸ Finset.mem_univ fB)
        simpa [hround] using hp0
      rw [pointerChase_eq_pointerParity, pointerAt_succ_of_odd (r := 1) rfl, hp1, eq_comm]
    have hcardY : #(Finset.univ.filter fun fB : Func 3 ↦ pointerParity (fB q.ptr) = true) = 18 :=
      hfib q.ptr
    have hY27 : #q.Y = 27 := by rw [hq_Y.1, Finset.card_univ, card_func]; norm_num
    have hX_pos : (0 : ℝ) < #q.X := Nat.cast_pos.mpr (Finset.card_pos.mpr hinv.nonempty_X)
    refine ⟨q, hq, hq_Y.2, ?_⟩
    rw [hfilt, Finset.card_product, hcardY, hY27, Nat.cast_mul, Nat.cast_mul]
    have hfrac : ((#q.X : ℝ) * (18 : ℕ)) / ((#q.X : ℝ) * (27 : ℕ)) = 2 / 3 := by
      push_cast
      field_simp
      ring
    rw [hfrac, hr3]
    have hlt := two_rpow_one_tenth_lt
    linarith

/-! ### 3. Claim 3.5 (`claim_bad_probability`) and Lemma 3.3 (`lem_accuracy`) -/

private theorem sum_disjoint_subsets_le_card {α : Type*}
    {L : List (Finset α)} {T : Finset α}
    (hpw : L.Pairwise Disjoint) (hsub : ∀ s ∈ L, s ⊆ T) :
    (L.map Finset.card).sum ≤ #T := by
  classical
  induction L generalizing T with
  | nil => simp
  | cons hd tl ih =>
    obtain ⟨hd_disj, htl_pw⟩ := List.pairwise_cons.mp hpw
    have hsub_sdiff : ∀ s ∈ tl, s ⊆ T \ hd := by
      intro s hs x hx
      exact Finset.mem_sdiff.mpr ⟨hsub s (List.mem_cons_of_mem _ hs) hx,
        Finset.disjoint_right.mp (hd_disj s hs) hx⟩
    have hih' := ih htl_pw hsub_sdiff
    have hd_le : #hd ≤ #T := Finset.card_le_card (hsub hd List.mem_cons_self)
    rw [Finset.card_sdiff_of_subset (hsub hd List.mem_cons_self)] at hih'
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem card_notMem_le_compl_rpow {n : ℕ} [NeZero n] {γ : ℝ}
    {J_self J_other : Finset (Fin n)} {W : Finset (Func n)} (hW : W.Nonempty)
    (hd : IsGammaDense n γ J_self (PaperLib.CommunicationComplexity.flatProjPMF W hW J_self))
    {z : Fin n} (hz : z ∈ J_self) :
    (#(W.filter fun f ↦ f z ∉ J_other) : ℝ) ≤
      #(J_otherᶜ) * (n : ℝ) ^ (-γ) * #W := by
  have hW_pos : (0 : ℝ) < #W := Nat.cast_pos.mpr (Finset.card_pos.mpr hW)
  have hbi : (J_otherᶜ).biUnion (fun σ ↦ W.filter fun f ↦ f z = σ) =
      W.filter (fun f ↦ f z ∉ J_other) := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_compl, Finset.mem_filter]
    exact ⟨fun ⟨σ, hσ, hf, hfz⟩ ↦ ⟨hf, hfz ▸ hσ⟩, fun ⟨hf, hnot⟩ ↦ ⟨f z, hnot, hf, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint ((J_otherᶜ : Finset (Fin n)) : Set (Fin n))
      (fun σ : Fin n ↦ W.filter fun f ↦ f z = σ) := by
    intro σ₁ _ σ₂ _ hne
    refine Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ hne ?_
    rw [← (Finset.mem_filter.mp hf₁).2, (Finset.mem_filter.mp hf₂).2]
  have hnat : #(W.filter fun f ↦ f z ∉ J_other) =
      ∑ σ ∈ J_otherᶜ, #(W.filter fun f ↦ f z = σ) := by
    rw [← hbi, Finset.card_biUnion hdisj]
  have hreal : (#(W.filter fun f ↦ f z ∉ J_other) : ℝ) =
      ∑ σ ∈ J_otherᶜ, (#(W.filter fun f ↦ f z = σ) : ℝ) := by
    exact_mod_cast hnat
  rw [hreal]
  calc (∑ σ ∈ J_otherᶜ, (#(W.filter fun f ↦ f z = σ) : ℝ))
      ≤ ∑ _ ∈ J_otherᶜ, (#W * (n : ℝ) ^ (-γ)) := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have h1 := (div_le_iff₀ hW_pos).mp
          (PaperLib.CommunicationComplexity.flatProjPMF_singleton_le_rpow hW hd hz σ)
        linarith
    _ = #(J_otherᶜ) * (n : ℝ) ^ (-γ) * #W := by simp; ring

/-- Subtree round-induction for **Claim 3.5**: starting from any `q₀` with `q₀.bad = false` and
`q₀.ptr ∈ active_turn` on a subtree `u` with `R` exact rounds, the unnormalized `bad = true` mass
is bounded by `n ^ (-gammaParam n) * R` times the unnormalized fixed-coordinate sum. -/
theorem dsSubtreePieces_bad_sum_le {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (prot : Protocol (Func n) (Func n) Bool) :
    ∀ (R : ℕ) (turn : Bool) (u : Protocol (Func n) (Func n) Bool) (q₀ : DSPiece n),
      PaperLib.CommunicationComplexity.HasExactRoundsEveryPath R turn u →
      PaperLib.CommunicationComplexity.subtreeAt prot q₀.path = some u →
      SpeakerMatchesRound u q₀.roundIdx →
      DSLoopInvariant prot q₀ →
      q₀.bad = false →
      q₀.ptr ∈ (if turn then q₀.JA else q₀.JB) →
      let L := dsSubtreePieces (gammaParam n) u q₀
      ((L.map fun q ↦ if q.bad = true then ((#q.X * #q.Y : ℕ) : ℝ) else 0).sum) ≤
        (n : ℝ) ^ (-gammaParam n) * (R : ℝ) *
          ((L.map fun q ↦ ((#q.X * #q.Y : ℕ) : ℝ) *
            ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum) := by
  have hcast : ∀ M : List (DSPiece n),
      (M.map fun q ↦ ((#q.X * #q.Y : ℕ) : ℝ)).sum =
        ((M.map fun q ↦ #q.X * #q.Y).sum : ℝ) := by
    intro M; induction M with
    | nil => simp
    | cons _ _ ihM => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ihM]
  have hlist_le : ∀ {M : List (Protocol (Func n) (Func n) Bool × DSPiece n)}
      {f g h : Protocol (Func n) (Func n) Bool × DSPiece n → ℝ},
      (∀ a ∈ M, f a ≤ g a + h a) →
      (M.map f).sum ≤ (M.map g).sum + (M.map h).sum := by
    intro M f g h hfg; induction M with
    | nil => simp
    | cons a tl ihM =>
      simp only [List.map_cons, List.sum_cons]
      linarith [hfg a List.mem_cons_self, ihM fun x hx ↦ hfg x (List.mem_cons_of_mem _ hx)]
  have hcompl_aux : ∀ (c : ℝ) (M : List (DSPiece n)),
      (∀ q ∈ M, c * ((#q.X * #q.Y : ℕ) : ℝ) ≤
        ((#q.X * #q.Y : ℕ) : ℝ) * ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)) →
      c * ((M.map fun q ↦ #q.X * #q.Y).sum : ℝ) ≤
        (M.map fun q ↦ ((#q.X * #q.Y : ℕ) : ℝ) * ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum := by
    intro c M hM; induction M with
    | nil => simp
    | cons a tl ihM =>
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.cast_add, mul_add]
      linarith [hM a List.mem_cons_self, ihM fun q hq ↦ hM q (List.mem_cons_of_mem _ hq)]
  intro R
  induction R with
  | zero =>
    intro turn u q₀ hex _ _ _ hbad0 _
    cases u with
    | alice _ _ _ => cases turn <;> cases hex
    | bob _ _ _ => cases turn <;> cases hex
    | output out => simp [hbad0]
  | succ r ih =>
    have hmul_out : ∀ M : List (Protocol (Func n) (Func n) Bool × DSPiece n),
        (M.map fun wq ↦ (n : ℝ) ^ (-gammaParam n) * (r : ℝ) *
          (((dsSubtreePieces (gammaParam n) wq.1 wq.2).map fun q ↦
            ((#q.X * #q.Y : ℕ) : ℝ) * ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum)).sum =
        (n : ℝ) ^ (-gammaParam n) * (r : ℝ) *
          (M.map fun wq ↦ (((dsSubtreePieces (gammaParam n) wq.1 wq.2).map fun q ↦
            ((#q.X * #q.Y : ℕ) : ℝ) * ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum)).sum := by
      intro M; induction M with
      | nil => simp
      | cons a tl ihM => simp only [List.map_cons, List.sum_cons, ihM, mul_add]
    intro turn u q₀ hex hsub hspk hinv hbad0 hptr0
    have hpart_all := dsSubtreePieces_partition (gammaParam n) u q₀ hinv.nonempty_X hinv.nonempty_Y
    cases turn with
    | true =>
      cases hu : u with
      | output _ => rw [hu] at hex; cases hex
      | bob _ _ _ => rw [hu] at hex; cases hex
      | alice send u₀ u₁ =>
        rw [hu] at hex hsub hspk hpart_all
        dsimp only
        simp only [↓reduceIte] at hptr0
        set E := dsRoundExit (gammaParam n) true (.alice send u₀ u₁) q₀
        obtain ⟨hE, hEpw⟩ := dsRoundExit_alice_spec hn prot (.alice send u₀ u₁) q₀ rfl
          (fun _ _ _ h ↦ by injection h with _ hp₀ hp₁; subst hp₀ hp₁; exact hex)
          hsub hspk hinv
        rw [dsSubtreePieces_eq_roundExit_flatMap (gammaParam n) true (.alice send u₀ u₁) q₀,
          map_flatMap_sum, map_flatMap_sum]
        have hsplit : ∀ wq ∈ E,
            (((dsSubtreePieces (gammaParam n) wq.1 wq.2).map fun q ↦
                if q.bad = true then ((#q.X * #q.Y : ℕ) : ℝ) else 0).sum) ≤
              (if wq.2.bad = true then ((#wq.2.X * #q₀.Y : ℕ) : ℝ) else 0) +
              (n : ℝ) ^ (-gammaParam n) * (r : ℝ) *
                (((dsSubtreePieces (gammaParam n) wq.1 wq.2).map fun q ↦
                  ((#q.X * #q.Y : ℕ) : ℝ) * ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum) := by
          intro wq hwq
          obtain ⟨hex₁, hsub₁, hspk₁, hinv₁, _, _, hY₁, _, hJB₁, _, hbad₁⟩ := hE wq hwq
          have hp₁ := dsSubtreePieces_partition (gammaParam n) wq.1 wq.2
            hinv₁.nonempty_X hinv₁.nonempty_Y
          cases hbw : wq.2.bad
          · rw [hbad₁, hbad0, Bool.false_or, decide_eq_false_iff_not, not_not] at hbw
            have hih := ih false wq.1 wq.2 hex₁ hsub₁ hspk₁ hinv₁
              (by rw [hbad₁, hbad0, Bool.false_or, decide_eq_false_iff_not, not_not]; exact hbw)
              (by simpa [hJB₁] using hbw)
            simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
            exact hih
          · simp only [↓reduceIte]
            have hall_bad : ∀ q ∈ dsSubtreePieces (gammaParam n) wq.1 wq.2, q.bad = true :=
              fun q hq ↦ (hp₁.1 q hq).2.2.2.2.2.2.1 hbw
            have heq_sum : (((dsSubtreePieces (gammaParam n) wq.1 wq.2).map fun q ↦
                if q.bad = true then ((#q.X * #q.Y : ℕ) : ℝ) else 0).sum) =
                ((#wq.2.X * #q₀.Y : ℕ) : ℝ) := by
              have hcongr : ((dsSubtreePieces (gammaParam n) wq.1 wq.2).map fun q ↦
                  if q.bad = true then ((#q.X * #q.Y : ℕ) : ℝ) else 0) =
                  ((dsSubtreePieces (gammaParam n) wq.1 wq.2).map fun q ↦
                    ((#q.X * #q.Y : ℕ) : ℝ)) :=
                List.map_congr_left fun q hq ↦ by simp [hall_bad q hq]
              rw [hcongr, hcast, hp₁.2.2.2, hY₁]
            rw [heq_sum]
            have hnonneg : 0 ≤ (n : ℝ) ^ (-gammaParam n) * (r : ℝ) *
                (((dsSubtreePieces (gammaParam n) wq.1 wq.2).map fun q ↦
                  ((#q.X * #q.Y : ℕ) : ℝ) * ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum) := by
              refine mul_nonneg (by positivity) (List.sum_nonneg ?_)
              intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; positivity
            linarith
        have hsum1 := hlist_le hsplit
        rw [hmul_out] at hsum1
        let Ebad := E.filter fun wq ↦ wq.2.bad
        have hbad_sum : (E.map fun wq ↦
            if wq.2.bad = true then ((#wq.2.X * #q₀.Y : ℕ) : ℝ) else 0).sum =
            (((Ebad.map fun wq ↦ wq.2.X).map Finset.card).sum : ℝ) * #q₀.Y := by
          dsimp only [Ebad]
          have haux : ∀ M : List (Protocol (Func n) (Func n) Bool × DSPiece n),
              (M.map fun wq ↦
                if wq.2.bad = true then ((#wq.2.X * #q₀.Y : ℕ) : ℝ) else 0).sum =
              ((((M.filter fun wq ↦ wq.2.bad).map fun wq ↦ wq.2.X).map Finset.card).sum : ℝ) *
                #q₀.Y := by
            intro M; induction M with
            | nil => simp
            | cons a tl ihM =>
              cases ha : a.2.bad
              · simp only [List.map_cons, List.sum_cons, List.filter_cons,
                  ha, Bool.false_eq_true, ↓reduceIte, zero_add]
                exact ihM
              · simp only [List.map_cons, List.sum_cons, List.filter_cons, ha, ↓reduceIte]
                rw [ihM, Nat.cast_mul, Nat.cast_add]
                ring
          exact haux E
        have hpw_bad : (Ebad.map fun wq ↦ wq.2.X).Pairwise Disjoint := by
          rw [List.pairwise_map]; exact hEpw.filter _
        have hsub_bad : ∀ s ∈ Ebad.map (fun wq ↦ wq.2.X),
            s ⊆ q₀.X.filter (fun fA ↦ fA q₀.ptr ∉ q₀.JB) := by
          intro s hs
          obtain ⟨wq, hwq_f, rfl⟩ := List.mem_map.mp hs
          obtain ⟨hwq, hbw⟩ := List.mem_filter.mp hwq_f
          obtain ⟨_, _, _, _, _, hX_sub, _, _, _, hconst, hbad₁⟩ := hE wq hwq
          rw [hbad₁, hbad0, Bool.false_or, decide_eq_true_eq] at hbw
          exact fun fA hfA ↦ Finset.mem_filter.mpr ⟨hX_sub hfA, (hconst fA hfA).symm ▸ hbw⟩
        have hcard_le : (((Ebad.map fun wq ↦ wq.2.X).map Finset.card).sum : ℝ) ≤
            #(q₀.JBᶜ) * (n : ℝ) ^ (-gammaParam n) * #q₀.X := by
          have h1 : (((Ebad.map fun wq ↦ wq.2.X).map Finset.card).sum : ℝ) ≤
              #(q₀.X.filter fun fA ↦ fA q₀.ptr ∉ q₀.JB) := by
            exact_mod_cast sum_disjoint_subsets_le_card hpw_bad hsub_bad
          exact h1.trans (card_notMem_le_compl_rpow hinv.nonempty_X hinv.club_dense_A hptr0)
        set Lfull := dsSubtreePieces (gammaParam n) (.alice send u₀ u₁) q₀
        have hcompl_le_leaf : (#(q₀.JBᶜ) : ℝ) * ((#q₀.X * #q₀.Y : ℕ) : ℝ) ≤
            (Lfull.map fun q ↦ ((#q.X * #q.Y : ℕ) : ℝ) *
              ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum := by
          rw [← hpart_all.2.2.2]
          refine hcompl_aux (#(q₀.JBᶜ) : ℝ) Lfull fun q hq ↦ ?_
          have hJB_sub : q.JB ⊆ q₀.JB := (hpart_all.1 q hq).2.2.2.2.2.1
          have hc : (#(q₀.JBᶜ) : ℝ) ≤ ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ) := by
            exact_mod_cast (Finset.card_le_card (Finset.compl_subset_compl.mpr hJB_sub)).trans
              (Nat.le_add_left _ _)
          exact (mul_comm (#(q₀.JBᶜ) : ℝ) _).trans_le
            (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
        have hhead_bound : (E.map fun wq ↦
            if wq.2.bad = true then ((#wq.2.X * #q₀.Y : ℕ) : ℝ) else 0).sum ≤
            (n : ℝ) ^ (-gammaParam n) *
              ((E.map fun wq ↦ (((dsSubtreePieces (gammaParam n) wq.1 wq.2).map fun q ↦
                ((#q.X * #q.Y : ℕ) : ℝ) * ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum)).sum) := by
          rw [hbad_sum]
          calc (((Ebad.map fun wq ↦ wq.2.X).map Finset.card).sum : ℝ) * #q₀.Y
              ≤ (#(q₀.JBᶜ) * (n : ℝ) ^ (-gammaParam n) * #q₀.X) * #q₀.Y :=
                mul_le_mul_of_nonneg_right hcard_le (Nat.cast_nonneg _)
            _ = (n : ℝ) ^ (-gammaParam n) * (#(q₀.JBᶜ) * ((#q₀.X * #q₀.Y : ℕ) : ℝ)) := by
                push_cast; ring
            _ ≤ (n : ℝ) ^ (-gammaParam n) *
                (Lfull.map fun q ↦ ((#q.X * #q.Y : ℕ) : ℝ) *
                  ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum :=
                mul_le_mul_of_nonneg_left hcompl_le_leaf (by positivity)
            _ = _ := by
                dsimp only [Lfull]
                rw [dsSubtreePieces_eq_roundExit_flatMap (gammaParam n) true
                  (.alice send u₀ u₁) q₀, map_flatMap_sum]
        dsimp only [E] at hsum1 hhead_bound
        have hrhs_eq : (n : ℝ) ^ (-gammaParam n) * ((r + 1 : ℕ) : ℝ) *
            (((dsRoundExit (gammaParam n) true (.alice send u₀ u₁) q₀).map fun wq ↦
              (((dsSubtreePieces (gammaParam n) wq.1 wq.2).map fun q ↦
                ((#q.X * #q.Y : ℕ) : ℝ) * ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum)).sum) =
            (n : ℝ) ^ (-gammaParam n) *
              (((dsRoundExit (gammaParam n) true (.alice send u₀ u₁) q₀).map fun wq ↦
                (((dsSubtreePieces (gammaParam n) wq.1 wq.2).map fun q ↦
                  ((#q.X * #q.Y : ℕ) : ℝ) * ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum)).sum) +
            (n : ℝ) ^ (-gammaParam n) * (r : ℝ) *
              (((dsRoundExit (gammaParam n) true (.alice send u₀ u₁) q₀).map fun wq ↦
                (((dsSubtreePieces (gammaParam n) wq.1 wq.2).map fun q ↦
                  ((#q.X * #q.Y : ℕ) : ℝ) * ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum)).sum) := by
          simp only [Nat.cast_add, Nat.cast_one]; ring
        rw [hrhs_eq]
        linarith
    | false =>
      cases hu : u with
      | output _ => rw [hu] at hex; cases hex
      | alice _ _ _ => rw [hu] at hex; cases hex
      | bob send u₀ u₁ =>
        rw [hu] at hex hsub hspk hpart_all
        dsimp only
        simp only [Bool.false_eq_true, ↓reduceIte] at hptr0
        set E := dsRoundExit (gammaParam n) false (.bob send u₀ u₁) q₀
        obtain ⟨hE, hEpw⟩ := dsRoundExit_bob_spec hn prot (.bob send u₀ u₁) q₀ rfl
          (fun _ _ _ h ↦ by injection h with _ hp₀ hp₁; subst hp₀ hp₁; exact hex)
          hsub hspk hinv
        rw [dsSubtreePieces_eq_roundExit_flatMap (gammaParam n) false (.bob send u₀ u₁) q₀,
          map_flatMap_sum, map_flatMap_sum]
        have hsplit : ∀ wq ∈ E,
            (((dsSubtreePieces (gammaParam n) wq.1 wq.2).map fun q ↦
                if q.bad = true then ((#q.X * #q.Y : ℕ) : ℝ) else 0).sum) ≤
              (if wq.2.bad = true then ((#q₀.X * #wq.2.Y : ℕ) : ℝ) else 0) +
              (n : ℝ) ^ (-gammaParam n) * (r : ℝ) *
                (((dsSubtreePieces (gammaParam n) wq.1 wq.2).map fun q ↦
                  ((#q.X * #q.Y : ℕ) : ℝ) * ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum) := by
          intro wq hwq
          obtain ⟨hex₁, hsub₁, hspk₁, hinv₁, _, hX₁, _, hJA₁, _, _, hbad₁⟩ := hE wq hwq
          have hp₁ := dsSubtreePieces_partition (gammaParam n) wq.1 wq.2
            hinv₁.nonempty_X hinv₁.nonempty_Y
          cases hbw : wq.2.bad
          · rw [hbad₁, hbad0, Bool.false_or, decide_eq_false_iff_not, not_not] at hbw
            have hih := ih true wq.1 wq.2 hex₁ hsub₁ hspk₁ hinv₁
              (by rw [hbad₁, hbad0, Bool.false_or, decide_eq_false_iff_not, not_not]; exact hbw)
              (by simpa [hJA₁] using hbw)
            simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
            exact hih
          · simp only [↓reduceIte]
            have hall_bad : ∀ q ∈ dsSubtreePieces (gammaParam n) wq.1 wq.2, q.bad = true :=
              fun q hq ↦ (hp₁.1 q hq).2.2.2.2.2.2.1 hbw
            have heq_sum : (((dsSubtreePieces (gammaParam n) wq.1 wq.2).map fun q ↦
                if q.bad = true then ((#q.X * #q.Y : ℕ) : ℝ) else 0).sum) =
                ((#q₀.X * #wq.2.Y : ℕ) : ℝ) := by
              have hcongr : ((dsSubtreePieces (gammaParam n) wq.1 wq.2).map fun q ↦
                  if q.bad = true then ((#q.X * #q.Y : ℕ) : ℝ) else 0) =
                  ((dsSubtreePieces (gammaParam n) wq.1 wq.2).map fun q ↦
                    ((#q.X * #q.Y : ℕ) : ℝ)) :=
                List.map_congr_left fun q hq ↦ by simp [hall_bad q hq]
              rw [hcongr, hcast, hp₁.2.2.2, hX₁]
            rw [heq_sum]
            have hnonneg : 0 ≤ (n : ℝ) ^ (-gammaParam n) * (r : ℝ) *
                (((dsSubtreePieces (gammaParam n) wq.1 wq.2).map fun q ↦
                  ((#q.X * #q.Y : ℕ) : ℝ) * ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum) := by
              refine mul_nonneg (by positivity) (List.sum_nonneg ?_)
              intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; positivity
            linarith
        have hsum1 := hlist_le hsplit
        rw [hmul_out] at hsum1
        let Ebad := E.filter fun wq ↦ wq.2.bad
        have hbad_sum : (E.map fun wq ↦
            if wq.2.bad = true then ((#q₀.X * #wq.2.Y : ℕ) : ℝ) else 0).sum =
            (#q₀.X : ℝ) * (((Ebad.map fun wq ↦ wq.2.Y).map Finset.card).sum : ℝ) := by
          dsimp only [Ebad]
          have haux : ∀ M : List (Protocol (Func n) (Func n) Bool × DSPiece n),
              (M.map fun wq ↦
                if wq.2.bad = true then ((#q₀.X * #wq.2.Y : ℕ) : ℝ) else 0).sum =
              (#q₀.X : ℝ) *
                ((((M.filter fun wq ↦ wq.2.bad).map fun wq ↦ wq.2.Y).map Finset.card).sum : ℝ) := by
            intro M; induction M with
            | nil => simp
            | cons a tl ihM =>
              cases ha : a.2.bad
              · simp only [List.map_cons, List.sum_cons, List.filter_cons,
                  ha, Bool.false_eq_true, ↓reduceIte, zero_add]
                exact ihM
              · simp only [List.map_cons, List.sum_cons, List.filter_cons, ha, ↓reduceIte]
                rw [ihM, Nat.cast_mul, Nat.cast_add]
                ring
          exact haux E
        have hpw_bad : (Ebad.map fun wq ↦ wq.2.Y).Pairwise Disjoint := by
          rw [List.pairwise_map]; exact hEpw.filter _
        have hsub_bad : ∀ s ∈ Ebad.map (fun wq ↦ wq.2.Y),
            s ⊆ q₀.Y.filter (fun fB ↦ fB q₀.ptr ∉ q₀.JA) := by
          intro s hs
          obtain ⟨wq, hwq_f, rfl⟩ := List.mem_map.mp hs
          obtain ⟨hwq, hbw⟩ := List.mem_filter.mp hwq_f
          obtain ⟨_, _, _, _, _, _, hY_sub, _, _, hconst, hbad₁⟩ := hE wq hwq
          rw [hbad₁, hbad0, Bool.false_or, decide_eq_true_eq] at hbw
          exact fun fB hfB ↦ Finset.mem_filter.mpr ⟨hY_sub hfB, (hconst fB hfB).symm ▸ hbw⟩
        have hcard_le : (((Ebad.map fun wq ↦ wq.2.Y).map Finset.card).sum : ℝ) ≤
            #(q₀.JAᶜ) * (n : ℝ) ^ (-gammaParam n) * #q₀.Y := by
          have h1 : (((Ebad.map fun wq ↦ wq.2.Y).map Finset.card).sum : ℝ) ≤
              #(q₀.Y.filter fun fB ↦ fB q₀.ptr ∉ q₀.JA) := by
            exact_mod_cast sum_disjoint_subsets_le_card hpw_bad hsub_bad
          exact h1.trans (card_notMem_le_compl_rpow hinv.nonempty_Y hinv.club_dense_B hptr0)
        set Lfull := dsSubtreePieces (gammaParam n) (.bob send u₀ u₁) q₀
        have hcompl_le_leaf : (#(q₀.JAᶜ) : ℝ) * ((#q₀.X * #q₀.Y : ℕ) : ℝ) ≤
            (Lfull.map fun q ↦ ((#q.X * #q.Y : ℕ) : ℝ) *
              ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum := by
          rw [← hpart_all.2.2.2]
          refine hcompl_aux (#(q₀.JAᶜ) : ℝ) Lfull fun q hq ↦ ?_
          have hJA_sub : q.JA ⊆ q₀.JA := (hpart_all.1 q hq).2.2.2.2.1
          have hc : (#(q₀.JAᶜ) : ℝ) ≤ ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ) := by
            exact_mod_cast (Finset.card_le_card (Finset.compl_subset_compl.mpr hJA_sub)).trans
              (Nat.le_add_right _ _)
          exact (mul_comm (#(q₀.JAᶜ) : ℝ) _).trans_le
            (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
        have hhead_bound : (E.map fun wq ↦
            if wq.2.bad = true then ((#q₀.X * #wq.2.Y : ℕ) : ℝ) else 0).sum ≤
            (n : ℝ) ^ (-gammaParam n) *
              ((E.map fun wq ↦ (((dsSubtreePieces (gammaParam n) wq.1 wq.2).map fun q ↦
                ((#q.X * #q.Y : ℕ) : ℝ) * ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum)).sum) := by
          rw [hbad_sum]
          calc (#q₀.X : ℝ) * (((Ebad.map fun wq ↦ wq.2.Y).map Finset.card).sum : ℝ)
              ≤ (#q₀.X : ℝ) * (#(q₀.JAᶜ) * (n : ℝ) ^ (-gammaParam n) * #q₀.Y) :=
                mul_le_mul_of_nonneg_left hcard_le (Nat.cast_nonneg _)
            _ = (n : ℝ) ^ (-gammaParam n) * (#(q₀.JAᶜ) * ((#q₀.X * #q₀.Y : ℕ) : ℝ)) := by
                push_cast; ring
            _ ≤ (n : ℝ) ^ (-gammaParam n) *
                (Lfull.map fun q ↦ ((#q.X * #q.Y : ℕ) : ℝ) *
                  ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum :=
                mul_le_mul_of_nonneg_left hcompl_le_leaf (by positivity)
            _ = _ := by
                dsimp only [Lfull]
                rw [dsSubtreePieces_eq_roundExit_flatMap (gammaParam n) false
                  (.bob send u₀ u₁) q₀, map_flatMap_sum]
        dsimp only [E] at hsum1 hhead_bound
        have hrhs_eq : (n : ℝ) ^ (-gammaParam n) * ((r + 1 : ℕ) : ℝ) *
            (((dsRoundExit (gammaParam n) false (.bob send u₀ u₁) q₀).map fun wq ↦
              (((dsSubtreePieces (gammaParam n) wq.1 wq.2).map fun q ↦
                ((#q.X * #q.Y : ℕ) : ℝ) * ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum)).sum) =
            (n : ℝ) ^ (-gammaParam n) *
              (((dsRoundExit (gammaParam n) false (.bob send u₀ u₁) q₀).map fun wq ↦
                (((dsSubtreePieces (gammaParam n) wq.1 wq.2).map fun q ↦
                  ((#q.X * #q.Y : ℕ) : ℝ) * ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum)).sum) +
            (n : ℝ) ^ (-gammaParam n) * (r : ℝ) *
              (((dsRoundExit (gammaParam n) false (.bob send u₀ u₁) q₀).map fun wq ↦
                (((dsSubtreePieces (gammaParam n) wq.1 wq.2).map fun q ↦
                  ((#q.X * #q.Y : ℕ) : ℝ) * ((#(q.JAᶜ) + #(q.JBᶜ) : ℕ) : ℝ)).sum)).sum) := by
          simp only [Nat.cast_add, Nat.cast_one]; ring
        rw [hrhs_eq]
        linarith

/-- **Claim 3.5 (`claim:bad:probability`, `Proof.tex:165-167`)**: on any Alice-first protocol `Π`
satisfying `HasExactRoundsEveryPath (k - 1) true Π` (`n ≥ 2`),
`Pr_{DS(Π)}[bad = true] ≤ n ^ (-gammaParam n) * (k - 1) * avgFixedSize (gammaParam n) Π`. -/
theorem claim_bad_probability {n : ℕ} [NeZero n] (hn : 2 ≤ n) (k : ℕ)
    {prot : Protocol (Func n) (Func n) Bool} (hA : StartsWithAlice prot)
    (hex : PaperLib.CommunicationComplexity.HasExactRoundsEveryPath (k - 1) true prot) :
    ((dsPMF (gammaParam n) prot).toOuterMeasure {q : DSPiece n | q.bad = true}).toReal ≤
      (n : ℝ) ^ (-gammaParam n) * ((k - 1 : ℕ) : ℝ) * avgFixedSize (gammaParam n) prot := by
  have hspk : SpeakerMatchesRound prot (dsInitPiece n).roundIdx := by
    refine ⟨le_rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ h ↦ ?_⟩
    rw [h] at hA
    exact False.elim hA
  have hsum := dsSubtreePieces_bad_sum_le hn prot (k - 1) true prot (dsInitPiece n) hex rfl hspk
    (dsInitPiece_invariant hn prot) rfl (Finset.mem_univ _)
  rw [dsProb_bad_eq_sum, avgFixedSize_eq_sum, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hsum (by positivity)

/-- **Lemma 3.3 (`lem:accuracy`, `Proof.tex:146-152`)** for all `n ≥ 2, k ≥ 1`:
`protocolAccuracy k Π ≤ ⌊(n + 1) / 2⌋ * n ^ (-gammaParam n) +
  n ^ (-gammaParam n) * (k - 1) * avgFixedSize (gammaParam n) Π`. -/
theorem lem_accuracy {n : ℕ} [NeZero n] (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k)
    {prot : Protocol (Func n) (Func n) Bool} (hA : StartsWithAlice prot)
    (hex : PaperLib.CommunicationComplexity.HasExactRoundsEveryPath (k - 1) true prot) :
    protocolAccuracy k prot ≤
      (((n + 1) / 2 : ℕ) : ℝ) * (n : ℝ) ^ (-gammaParam n) +
        (n : ℝ) ^ (-gammaParam n) * ((k - 1 : ℕ) : ℝ) * avgFixedSize (gammaParam n) prot := by
  set L := dsPieces (gammaParam n) prot
  have hp := dsSubtreePieces_partition (gammaParam n) prot (dsInitPiece n)
    Finset.univ_nonempty Finset.univ_nonempty
  change _ at hp
  -- Decompose total matching pairs across disjoint rectangles `q.X ×ˢ q.Y` for `q ∈ L`:
  let good (S : Finset (Func n × Func n)) :=
    S.filter fun p ↦ prot.run p.1 p.2 = pointerChase k p.1 p.2
  have hpart_good : #(good Finset.univ) = (L.map fun q ↦ #(good (q.X ×ˢ q.Y))).sum := by
    have hbi : (Finset.univ : Finset (Fin L.length)).biUnion
        (fun i ↦ good ((L[i]).X ×ˢ (L[i]).Y)) = good Finset.univ := by
      ext ⟨fA, fB⟩
      simp only [good, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      refine ⟨fun ⟨_, _, hrun⟩ ↦ hrun, fun hrun ↦ ?_⟩
      obtain ⟨q, hq, hfq⟩ := (hp.2.2.1 fA fB).mp (by simp)
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hq
      exact ⟨⟨idx, hidx⟩, hfq, hrun⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L.length)))
        (fun i : Fin L.length ↦ good ((L[i]).X ×ˢ (L[i]).Y)) := by
      intro i _ j _ hij
      have hd : Disjoint ((L[i]).X ×ˢ (L[i]).Y) ((L[j]).X ×ˢ (L[j]).Y) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hp.2.1 i.1 j.1 i.2 j.2 hlt
        · exact (List.pairwise_iff_getElem.mp hp.2.1 j.1 i.1 j.2 i.2 hgt).symm
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd
    rw [← hbi, Finset.card_biUnion hdisj,
      sum_fin_getElem_eq_map_sum L (fun q ↦ #(good (q.X ×ˢ q.Y)))]
  have hpiece_bound : ∀ q ∈ L,
      (#(good (q.X ×ˢ q.Y)) : ℝ) ≤
        (((n + 1) / 2 : ℕ) : ℝ) * (n : ℝ) ^ (-gammaParam n) * ((#q.X * #q.Y : ℕ) : ℝ) +
          if q.bad = true then ((#q.X * #q.Y : ℕ) : ℝ) else 0 := by
    intro q hq
    cases hb : q.bad
    · simp only [ Bool.false_eq_true, ↓reduceIte, add_zero]
      have h1 := claim_hard_part hn hk hA hex hq hb
      have hne := hp.1 q hq
      have hpos : (0 : ℝ) < ((#q.X * #q.Y : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Finset.card_pos.mpr hne.1) (Finset.card_pos.mpr hne.2.1)
      exact (div_le_iff₀ hpos).mp h1
    · simp only [↓reduceIte]
      have hle : (#(good (q.X ×ˢ q.Y)) : ℝ) ≤ ((#q.X * #q.Y : ℕ) : ℝ) := by
        rw [← Finset.card_product]
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hnonneg : 0 ≤ (((n + 1) / 2 : ℕ) : ℝ) * (n : ℝ) ^ (-gammaParam n) *
          ((#q.X * #q.Y : ℕ) : ℝ) := by positivity
      linarith
  have hsum_le : ((L.map fun q ↦ (#(good (q.X ×ˢ q.Y)) : ℝ)).sum) ≤
      (((n + 1) / 2 : ℕ) : ℝ) * (n : ℝ) ^ (-gammaParam n) * ((n : ℝ) ^ (2 * n)) +
        (L.map fun q ↦ if q.bad = true then ((#q.X * #q.Y : ℕ) : ℝ) else 0).sum := by
    have h1 : ∀ M : List (DSPiece n),
        (∀ q ∈ M, (#(good (q.X ×ˢ q.Y)) : ℝ) ≤
          (((n + 1) / 2 : ℕ) : ℝ) * (n : ℝ) ^ (-gammaParam n) * ((#q.X * #q.Y : ℕ) : ℝ) +
            if q.bad = true then ((#q.X * #q.Y : ℕ) : ℝ) else 0) →
        (M.map fun q ↦ (#(good (q.X ×ˢ q.Y)) : ℝ)).sum ≤
          (((n + 1) / 2 : ℕ) : ℝ) * (n : ℝ) ^ (-gammaParam n) *
            ((M.map fun q ↦ #q.X * #q.Y).sum : ℝ) +
          (M.map fun q ↦ if q.bad = true then ((#q.X * #q.Y : ℕ) : ℝ) else 0).sum := by
      intro M hM
      induction M with
      | nil => simp
      | cons a tl ihM =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        linarith [hM a List.mem_cons_self,
          ihM fun q hq ↦ hM q (List.mem_cons_of_mem _ hq)]
    have h2 := h1 L hpiece_bound
    rw [dsPieces_sum_card, Nat.cast_pow] at h2
    exact h2
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ (2 * n) := by positivity
  calc protocolAccuracy k prot
      = ((L.map fun q ↦ (#(good (q.X ×ˢ q.Y)) : ℝ)).sum) / ((n : ℝ) ^ (2 * n)) := by
          refine (eq_div_iff hn_pos.ne').mpr ?_
          rw [protocolAccuracy_mul_pow]
          change (#(good Finset.univ) : ℝ) = _
          rw [hpart_good, Nat.cast_list_sum, List.map_map]
          rfl
    _ ≤ ((((n + 1) / 2 : ℕ) : ℝ) * (n : ℝ) ^ (-gammaParam n) * ((n : ℝ) ^ (2 * n)) +
          (L.map fun q ↦ if q.bad = true then ((#q.X * #q.Y : ℕ) : ℝ) else 0).sum) /
          ((n : ℝ) ^ (2 * n)) :=
        div_le_div_of_nonneg_right hsum_le hn_pos.le
    _ = (((n + 1) / 2 : ℕ) : ℝ) * (n : ℝ) ^ (-gammaParam n) +
          ((dsPMF (gammaParam n) prot).toOuterMeasure {q : DSPiece n | q.bad = true}).toReal := by
        rw [add_div, mul_div_cancel_right₀ _ hn_pos.ne', dsProb_bad_eq_sum]
    _ ≤ (((n + 1) / 2 : ℕ) : ℝ) * (n : ℝ) ^ (-gammaParam n) +
          (n : ℝ) ^ (-gammaParam n) * ((k - 1 : ℕ) : ℝ) * avgFixedSize (gammaParam n) prot := by
        linarith [claim_bad_probability hn k hA hex]

/-- **Lemma 3.3 verbatim for even `n` (`Proof.tex:150`)**: when `Even n` (`n ≥ 2`), the first term
equals `(n : ℝ) ^ (1 - gammaParam n) / 2`. -/
theorem lem_accuracy_even {n : ℕ} [NeZero n] (hn : 2 ≤ n) (heven : Even n)
    {k : ℕ} (hk : 1 ≤ k) {prot : Protocol (Func n) (Func n) Bool} (hA : StartsWithAlice prot)
    (hex : PaperLib.CommunicationComplexity.HasExactRoundsEveryPath (k - 1) true prot) :
    protocolAccuracy k prot ≤
      (n : ℝ) ^ (1 - gammaParam n) / 2 +
        (n : ℝ) ^ (-gammaParam n) * ((k - 1 : ℕ) : ℝ) * avgFixedSize (gammaParam n) prot := by
  have h1 := lem_accuracy hn hk hA hex
  obtain ⟨m, rfl⟩ := heven
  have hhalf : (((m + m + 1) / 2 : ℕ) : ℝ) = ((m + m : ℕ) : ℝ) / 2 := by
    have hnat : (m + m + 1) / 2 = m := by omega
    rw [hnat, Nat.cast_add]; ring
  have hn_pos : (0 : ℝ) < (m + m : ℕ) := by positivity
  have heq : (((m + m + 1) / 2 : ℕ) : ℝ) * ((m + m : ℕ) : ℝ) ^ (-gammaParam (m + m)) =
      ((m + m : ℕ) : ℝ) ^ (1 - gammaParam (m + m)) / 2 := by
    rw [hhalf, sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one]; ring
  linarith

end Papers.arxiv_2411_10996
