module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabien Dufoulon, Gopal Pandurangan, Peter
   Robinson, Michele Scquizzato, "The Singular Optimality of Distributed Computation in LOCAL",
   arXiv:2411.07011, https://arxiv.org/abs/2411.07011. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07011.DetLeaderLevel
public import Papers.arxiv_2411_07011.DeterministicSpanner
public import CslibFrontier.Computability.Distributed.LocalGraph.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Singularly-Optimal Leader Election (`cor:deterministicLeader`)

This module combines the single-level analysis `detLeader_level_step` with the deterministic
`O(log n)`-spanner construction `haeuplerKT1Protocol` (`lem:haeupler`) to formalize
**Corollary `cor:deterministicLeader` (`main.tex:471-473`)**:

1. **Per-level message bound** (`detLeader_level_messages_le`): every active level `ℓ` sends at
   most `4 * |E(H)| + 4 * n` messages across all rounds of `detKT0LeaderProtocol`.
2. **Multi-level `KT0` leader election on `H`** (`detKT0LeaderProtocol_spec`): starting from
   `LevelEntry 0 0`, repeated application of `detLeader_level_step` halves the king count at each
   promotion level, forcing termination at some `ℓ* ≤ Nat.log 2 n` in at most
   `(Nat.log 2 n + 1) * (4 * D_H + 5)` rounds and `(Nat.log 2 n + 1) * (4 * |E(H)| + 4 * n)`
   messages, satisfying `Cslib.Distributed.LocalGraph.ElectsUniqueLeader`.
3. **Full `KT1` LOCAL leader election** (`deterministicLeaderProtocol`, `cor_deterministicLeader`):
   composing `haeuplerKT1Protocol` with `detKT0LeaderProtocol` solves deterministic leader election
   in `O(D * log^2 n + log^2 n)` rounds and `O(n * log^2 n)` messages in `KT1` LOCAL.

## Main definitions

- `Papers.arxiv_2411_07011.deterministicLeaderProtocol`

## Main results

- `Papers.arxiv_2411_07011.detKT0LeaderProtocol_spec`
- `Papers.arxiv_2411_07011.cor_deterministicLeader`
-/

public section

namespace Papers.arxiv_2411_07011

open Finset

/-! ### Per-Level Message Bound and Multi-Level `KT0` Leader Election on `H` -/

section DetKT0LeaderSpec

variable {V : Type*} [Fintype V]

private lemma leaderSum_ite_atMostOnce (T c : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (huniq : ∀ r₁ r₂, r₁ < T → r₂ < T → P r₁ → P r₂ → r₁ = r₂) :
    (∑ r ∈ Finset.range T, if P r then c else 0) ≤ c := by
  by_cases hex : ∃ r < T, P r
  · rcases hex with ⟨r₀, hr₀T, hPr₀⟩
    calc
      (∑ r ∈ Finset.range T, if P r then c else 0)
          = ∑ r ∈ Finset.range T, if r = r₀ then c else 0 := by
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              have hrT : r < T := Finset.mem_range.mp hr
              by_cases heq : r = r₀
              · subst heq; simp [hPr₀]
              · have hnot : ¬ P r := fun hP ↦ heq (huniq r r₀ hrT hr₀T hP hPr₀)
                simp [heq, hnot]
      _ = c := by simp [Finset.mem_range.mpr hr₀T]
      _ ≤ c := le_rfl
  · push Not at hex
    have hzero : (∑ r ∈ Finset.range T, if P r then c else 0) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by simp [hex r (Finset.mem_range.mp hr)]
    omega

private lemma detLeader_sent_flags_mono (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (hNbrs : V → Finset ℕ) (ℓ : ℕ) :
    let st := detKT0LeaderProtocol.state G id hNbrs
    ∀ r₁ r₂, r₁ ≤ r₂ → ∀ u : V,
      (((st r₁ u).levels ℓ).floodSent = true → ((st r₂ u).levels ℓ).floodSent = true) ∧
      (((st r₁ u).levels ℓ).convSent = true → ((st r₂ u).levels ℓ).convSent = true) ∧
      (((st r₁ u).levels ℓ).propSent = true → ((st r₂ u).levels ℓ).propSent = true) ∧
      (((st r₁ u).levels ℓ).tellSent = true → ((st r₂ u).levels ℓ).tellSent = true) ∧
      (((st r₁ u).levels ℓ).matchSent = true → ((st r₂ u).levels ℓ).matchSent = true) ∧
      (((st r₁ u).levels ℓ).leaderSent = true → ((st r₂ u).levels ℓ).leaderSent = true) := by
  dsimp only
  intro r₁ r₂ hle u
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact ⟨fun h ↦ h, fun h ↦ h, fun h ↦ h, fun h ↦ h, fun h ↦ h, fun h ↦ h⟩
  | succ d ih =>
    rw [← Nat.add_assoc, KT1Protocol.state_succ, detKT0LeaderProtocol_recv_levels]
    refine ⟨fun h ↦ (by rw [updateLevelState_floodSent]; simp [ih.1 h]),
      fun h ↦ (by rw [updateLevelState_convSent]; simp [ih.2.1 h]),
      fun h ↦ (by rw [updateLevelState_propSent]; simp [ih.2.2.1 h]),
      fun h ↦ (by rw [updateLevelState_tellSent]; simp [ih.2.2.2.1 h]),
      fun h ↦ (by rw [updateLevelState_matchSent]; simp [ih.2.2.2.2.1 h]),
      fun h ↦ (by rw [updateLevelState_leaderSent]; simp [ih.2.2.2.2.2 h])⟩

private lemma detLeader_level_messages_le [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    {id : V → ℕ} (hid : Function.Injective id)
    (hNbrs : V → Finset ℕ) (hhNbrs : ∀ u v, id v ∈ hNbrs u ↔ H.Adj u v)
    (ℓ : ℕ) (parOf : V → Option V)
    (hkids_sub : ∀ r u,
      ((detKT0LeaderProtocol.state G id hNbrs r u).levels ℓ).children ⊆
        (Finset.univ.filter fun c ↦ parOf c = some u).image id)
    (T : ℕ) :
    let st := detKT0LeaderProtocol.state G id hNbrs
    ∑ r ∈ Finset.range T, ∑ u : V,
      ((G.neighborFinset u).filter fun w ↦
        detKT0LevelSendMsgs r (st r u) ℓ (id w) ≠ 0).card ≤
      4 * H.edgeFinset.card + 4 * Fintype.card V := by
  classical
  dsimp only
  set st := detKT0LeaderProtocol.state G id hNbrs
  have hst_succ : ∀ r v, st (r + 1) v =
      detKT0LeaderProtocol.recv r (st r v) (detKT0LeaderProtocol.inbox G id r (st r) v) :=
    fun r v ↦ KT1Protocol.state_succ _ G id hNbrs r v
  have himmut := detLeader_immut G id hNbrs
  have hmono := detLeader_sent_flags_mono G id hNbrs ℓ
  let kids : V → Finset V := fun u ↦ Finset.univ.filter fun c ↦ parOf c = some u
  rw [Finset.sum_comm]
  have hper_u : ∀ u : V,
      ∑ r ∈ Finset.range T,
        ((G.neighborFinset u).filter fun w ↦
          detKT0LevelSendMsgs r (st r u) ℓ (id w) ≠ 0).card ≤
        2 * H.degree u + 2 * (kids u).card + 2 := by
    intro u
    have hstep_r : ∀ r ∈ Finset.range T,
        ((G.neighborFinset u).filter fun w ↦
          detKT0LevelSendMsgs r (st r u) ℓ (id w) ≠ 0).card ≤
        (if ((st r u).levels ℓ).joinRound.isSome ∧ ((st r u).levels ℓ).floodSent = false
          then H.degree u else 0) +
        (if ((st r u).levels ℓ).isKing = false ∧ ((st r u).levels ℓ).readyToConv r = true ∧
          ((st r u).levels ℓ).convSent = false then 1 else 0) +
        (if (((st r u).levels ℓ).knownProp (hNbrs u) r).isSome ∧
          ((st r u).levels ℓ).propSent = false then (kids u).card else 0) +
        (if ((st r u).levels ℓ).king.isSome ∧
          (((st r u).levels ℓ).knownProp (hNbrs u) r).isSome ∧
          ((st r u).levels ℓ).tellSent = false ∧
          (match ((st r u).levels ℓ).joinRound with
           | some jt => decide (jt + 2 ≤ r) | none => false) = true
          then H.degree u else 0) +
        (if ((st r u).levels ℓ).isKing = false ∧
          ((st r u).levels ℓ).readyToMatch (hNbrs u) r = true ∧
          ((st r u).levels ℓ).matchSent = false then 1 else 0) +
        (if (((st r u).levels ℓ).knownLeader (id u) (hNbrs u) r).isSome ∧
          ((st r u).levels ℓ).leaderSent = false then (kids u).card else 0) := by
      intro r _
      set ls := (st r u).levels ℓ
      let S1 : Finset V := if ls.joinRound.isSome ∧ ls.floodSent = false then H.neighborFinset u
        else ∅
      let S2 : Finset V := if ls.isKing = false ∧ ls.readyToConv r = true ∧ ls.convSent = false
        then (G.neighborFinset u).filter fun w ↦ ls.par = some (id w) else ∅
      let S3 : Finset V := if (ls.knownProp (hNbrs u) r).isSome ∧ ls.propSent = false
        then kids u else ∅
      let S4 : Finset V := if ls.king.isSome ∧ (ls.knownProp (hNbrs u) r).isSome ∧
          ls.tellSent = false ∧
          (match ls.joinRound with | some jt => decide (jt + 2 ≤ r) | none => false) = true
        then H.neighborFinset u else ∅
      let S5 : Finset V := if ls.isKing = false ∧ ls.readyToMatch (hNbrs u) r = true ∧
          ls.matchSent = false
        then (G.neighborFinset u).filter fun w ↦ ls.par = some (id w) else ∅
      let S6 : Finset V := if (ls.knownLeader (id u) (hNbrs u) r).isSome ∧ ls.leaderSent = false
        then kids u else ∅
      have hsub : ((G.neighborFinset u).filter fun w ↦
          detKT0LevelSendMsgs r (st r u) ℓ (id w) ≠ 0) ⊆
          S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwG, hne⟩
        have helim := detKT0LevelSendMsgs_ne_zero_elim r (st r u) ℓ (id w) hne
        rw [(himmut r u).1, (himmut r u).2] at helim
        rcases helim with h1 | h2 | h3 | h4 | h5 | h6
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))))
          have hcond : ls.joinRound.isSome = true ∧ ls.floodSent = false := ⟨h1.2.1, h1.2.2.1⟩
          rw [show S1 = H.neighborFinset u from ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
          exact (SimpleGraph.mem_neighborFinset H u w).mpr ((hhNbrs u w).mp h1.2.2.2)
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))))
          have hcond : ls.isKing = false ∧ ls.readyToConv r = true ∧ ls.convSent = false :=
            ⟨h2.1, h2.2.1, h2.2.2.1⟩
          rw [show S2 = (G.neighborFinset u).filter fun w ↦ ls.par = some (id w) from
            ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
          exact Finset.mem_filter.mpr ⟨hwG, h2.2.2.2⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ ?_)))
          have hcond : (ls.knownProp (hNbrs u) r).isSome = true ∧ ls.propSent = false :=
            ⟨h3.1, h3.2.1⟩
          rw [show S3 = kids u from ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
          rcases Finset.mem_image.mp (hkids_sub r u h3.2.2) with ⟨c, hc, hcid⟩
          cases hid hcid; exact hc
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          have hcond : ls.king.isSome = true ∧ (ls.knownProp (hNbrs u) r).isSome = true ∧
              ls.tellSent = false ∧
              (match ls.joinRound with | some jt => decide (jt + 2 ≤ r) | none => false) = true :=
            ⟨h4.1, h4.2.1, h4.2.2.2.1, h4.2.2.2.2.1⟩
          rw [show S4 = H.neighborFinset u from ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
          rcases (mem_otherKingNbrs_iff ls (hNbrs u) (id w)).mp h4.2.2.2.2.2 with
            ⟨_, _, _, hhn, _, _⟩
          exact (SimpleGraph.mem_neighborFinset H u w).mpr ((hhNbrs u w).mp hhn)
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          have hcond : ls.isKing = false ∧ ls.readyToMatch (hNbrs u) r = true ∧
              ls.matchSent = false := ⟨h5.1, h5.2.1, h5.2.2.1⟩
          rw [show S5 = (G.neighborFinset u).filter fun w ↦ ls.par = some (id w) from
            ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
          exact Finset.mem_filter.mpr ⟨hwG, h5.2.2.2⟩
        · refine Finset.mem_union_right _ ?_
          have hcond : (ls.knownLeader (id u) (hNbrs u) r).isSome = true ∧
              ls.leaderSent = false := ⟨h6.1, h6.2.1⟩
          rw [show S6 = kids u from ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
          rcases Finset.mem_image.mp (hkids_sub r u h6.2.2) with ⟨c, hc, hcid⟩
          cases hid hcid; exact hc
      have hpar_card : ((G.neighborFinset u).filter fun w ↦ ls.par = some (id w)).card ≤ 1 := by
        cases hpar : ls.par with
        | none => simp
        | some pid =>
          by_cases hne : ((G.neighborFinset u).filter fun w ↦ some pid = some (id w)).Nonempty
          · rcases hne with ⟨w₀, hw₀⟩
            have hle1 : ((G.neighborFinset u).filter fun w ↦ some pid = some (id w)) ⊆ {w₀} := by
              intro w hw
              have h1 := Option.some.inj (Finset.mem_filter.mp hw₀).2
              have h2 := Option.some.inj (Finset.mem_filter.mp hw).2
              exact Finset.mem_singleton.mpr (hid (h2.symm.trans h1))
            exact (Finset.card_le_card hle1).trans (by simp)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      have hc1 : S1.card ≤ if ls.joinRound.isSome ∧ ls.floodSent = false then H.degree u else 0 :=
        by dsimp only [S1]; split_ifs <;> simp [SimpleGraph.card_neighborFinset_eq_degree]
      have hc2 : S2.card ≤ if ls.isKing = false ∧ ls.readyToConv r = true ∧ ls.convSent = false
          then 1 else 0 := by
        dsimp only [S2]; split_ifs
        · exact hpar_card
        · simp
      have hc3 : S3.card ≤ if (ls.knownProp (hNbrs u) r).isSome ∧ ls.propSent = false
          then (kids u).card else 0 := by dsimp only [S3]; split_ifs <;> simp
      have hc4 : S4.card ≤ if ls.king.isSome ∧ (ls.knownProp (hNbrs u) r).isSome ∧
          ls.tellSent = false ∧
          (match ls.joinRound with | some jt => decide (jt + 2 ≤ r) | none => false) = true
          then H.degree u else 0 := by
        dsimp only [S4]; split_ifs <;> simp [SimpleGraph.card_neighborFinset_eq_degree]
      have hc5 : S5.card ≤ if ls.isKing = false ∧ ls.readyToMatch (hNbrs u) r = true ∧
          ls.matchSent = false then 1 else 0 := by
        dsimp only [S5]; split_ifs
        · exact hpar_card
        · simp
      have hc6 : S6.card ≤ if (ls.knownLeader (id u) (hNbrs u) r).isSome ∧ ls.leaderSent = false
          then (kids u).card else 0 := by dsimp only [S6]; split_ifs <;> simp
      have hu1 := Finset.card_le_card hsub
      have hu2 := Finset.card_union_le (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) S6
      have hu3 := Finset.card_union_le (S1 ∪ S2 ∪ S3 ∪ S4) S5
      have hu4 := Finset.card_union_le (S1 ∪ S2 ∪ S3) S4
      have hu5 := Finset.card_union_le (S1 ∪ S2) S3
      have hu6 := Finset.card_union_le S1 S2
      omega
    refine (Finset.sum_le_sum hstep_r).trans ?_
    simp only [Finset.sum_add_distrib]
    have hs1 : (∑ r ∈ Finset.range T, if ((st r u).levels ℓ).joinRound.isSome ∧
        ((st r u).levels ℓ).floodSent = false then H.degree u else 0) ≤ H.degree u := by
      refine leaderSum_ite_atMostOnce T (H.degree u) _ fun r₁ r₂ _ _ h1 h2 ↦ ?_
      by_contra hne
      have hset : ∀ a b, a < b → ((st a u).levels ℓ).joinRound.isSome = true →
          ((st b u).levels ℓ).floodSent = true := fun a b hab hj ↦
        (hmono (a + 1) b (Nat.succ_le_of_lt hab) u).1
          (by change ((st (a + 1) u).levels ℓ).floodSent = true
              rw [hst_succ, detKT0LeaderProtocol_recv_levels, updateLevelState_floodSent]
              simp [hj])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hset r₁ r₂ hlt h1.1] at h2; simp at h2
      · rw [hset r₂ r₁ hgt h2.1] at h1; simp at h1
    have hs2 : (∑ r ∈ Finset.range T, if ((st r u).levels ℓ).isKing = false ∧
        ((st r u).levels ℓ).readyToConv r = true ∧ ((st r u).levels ℓ).convSent = false
        then 1 else 0) ≤ 1 := by
      refine leaderSum_ite_atMostOnce T 1 _ fun r₁ r₂ _ _ h1 h2 ↦ ?_
      by_contra hne
      have hset : ∀ a b, a < b → ((st a u).levels ℓ).isKing = false →
          ((st a u).levels ℓ).readyToConv a = true → ((st b u).levels ℓ).convSent = true :=
        fun a b hab hk hr ↦ (hmono (a + 1) b (Nat.succ_le_of_lt hab) u).2.1
          (by change ((st (a + 1) u).levels ℓ).convSent = true
              rw [hst_succ, detKT0LeaderProtocol_recv_levels, updateLevelState_convSent]
              simp [hk, hr])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hset r₁ r₂ hlt h1.1 h1.2.1] at h2; simp at h2
      · rw [hset r₂ r₁ hgt h2.1 h2.2.1] at h1; simp at h1
    have hs3 : (∑ r ∈ Finset.range T, if (((st r u).levels ℓ).knownProp (hNbrs u) r).isSome ∧
        ((st r u).levels ℓ).propSent = false then (kids u).card else 0) ≤ (kids u).card := by
      refine leaderSum_ite_atMostOnce T (kids u).card _ fun r₁ r₂ _ _ h1 h2 ↦ ?_
      by_contra hne
      have hset : ∀ a b, a < b → (((st a u).levels ℓ).knownProp (hNbrs u) a).isSome = true →
          ((st b u).levels ℓ).propSent = true := fun a b hab hkp ↦
        (hmono (a + 1) b (Nat.succ_le_of_lt hab) u).2.2.1
          (by change ((st (a + 1) u).levels ℓ).propSent = true
              rw [hst_succ, detKT0LeaderProtocol_recv_levels, updateLevelState_propSent,
                (himmut a u).2]; simp [hkp])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hset r₁ r₂ hlt h1.1] at h2; simp at h2
      · rw [hset r₂ r₁ hgt h2.1] at h1; simp at h1
    have hs4 : (∑ r ∈ Finset.range T, if ((st r u).levels ℓ).king.isSome ∧
        (((st r u).levels ℓ).knownProp (hNbrs u) r).isSome ∧
        ((st r u).levels ℓ).tellSent = false ∧
        (match ((st r u).levels ℓ).joinRound with
         | some jt => decide (jt + 2 ≤ r) | none => false) = true
        then H.degree u else 0) ≤ H.degree u := by
      refine leaderSum_ite_atMostOnce T (H.degree u) _ fun r₁ r₂ _ _ h1 h2 ↦ ?_
      by_contra hne
      have hset : ∀ a b, a < b → ((st a u).levels ℓ).king.isSome = true →
          (((st a u).levels ℓ).knownProp (hNbrs u) a).isSome = true →
          (match ((st a u).levels ℓ).joinRound with
           | some jt => decide (jt + 2 ≤ a) | none => false) = true →
          ((st b u).levels ℓ).tellSent = true := fun a b hab hk hkp hge ↦
        (hmono (a + 1) b (Nat.succ_le_of_lt hab) u).2.2.2.1 (by
          change ((st (a + 1) u).levels ℓ).tellSent = true
          rw [hst_succ, detKT0LeaderProtocol_recv_levels, updateLevelState_tellSent,
            (himmut a u).2]
          cases hj : ((st a u).levels ℓ).joinRound with
          | none => rw [hj] at hge; cases hge
          | some jt => rw [hj] at hge; simp [hk, hkp, hge])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hset r₁ r₂ hlt h1.1 h1.2.1 h1.2.2.2] at h2; simp at h2
      · rw [hset r₂ r₁ hgt h2.1 h2.2.1 h2.2.2.2] at h1; simp at h1
    have hs5 : (∑ r ∈ Finset.range T, if ((st r u).levels ℓ).isKing = false ∧
        ((st r u).levels ℓ).readyToMatch (hNbrs u) r = true ∧
        ((st r u).levels ℓ).matchSent = false then 1 else 0) ≤ 1 := by
      refine leaderSum_ite_atMostOnce T 1 _ fun r₁ r₂ _ _ h1 h2 ↦ ?_
      by_contra hne
      have hset : ∀ a b, a < b → ((st a u).levels ℓ).isKing = false →
          ((st a u).levels ℓ).readyToMatch (hNbrs u) a = true →
          ((st b u).levels ℓ).matchSent = true := fun a b hab hk hr ↦
        (hmono (a + 1) b (Nat.succ_le_of_lt hab) u).2.2.2.2.1
          (by change ((st (a + 1) u).levels ℓ).matchSent = true
              rw [hst_succ, detKT0LeaderProtocol_recv_levels, updateLevelState_matchSent,
                (himmut a u).2]; simp [hk, hr])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hset r₁ r₂ hlt h1.1 h1.2.1] at h2; simp at h2
      · rw [hset r₂ r₁ hgt h2.1 h2.2.1] at h1; simp at h1
    have hs6 : (∑ r ∈ Finset.range T, if
        (((st r u).levels ℓ).knownLeader (id u) (hNbrs u) r).isSome ∧
        ((st r u).levels ℓ).leaderSent = false then (kids u).card else 0) ≤ (kids u).card := by
      refine leaderSum_ite_atMostOnce T (kids u).card _ fun r₁ r₂ _ _ h1 h2 ↦ ?_
      by_contra hne
      have hset : ∀ a b, a < b →
          (((st a u).levels ℓ).knownLeader (id u) (hNbrs u) a).isSome = true →
          ((st b u).levels ℓ).leaderSent = true := fun a b hab hkl ↦
        (hmono (a + 1) b (Nat.succ_le_of_lt hab) u).2.2.2.2.2
          (by change ((st (a + 1) u).levels ℓ).leaderSent = true
              rw [hst_succ, detKT0LeaderProtocol_recv_levels, updateLevelState_leaderSent,
                (himmut a u).1, (himmut a u).2]; simp [hkl])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hset r₁ r₂ hlt h1.1] at h2; simp at h2
      · rw [hset r₂ r₁ hgt h2.1] at h1; simp at h1
    omega
  refine (Finset.sum_le_sum fun u _ ↦ hper_u u).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdeg_sum : ∑ u : V, H.degree u = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
  have hkids_sum : ∑ u : V, (kids u).card ≤ Fintype.card V := by
    calc
      ∑ u : V, (kids u).card = ((Finset.univ : Finset V).biUnion kids).card := by
        rw [Finset.card_biUnion]
        intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        have h1 := (Finset.mem_filter.mp hc1).2
        have h2 := (Finset.mem_filter.mp hc2).2
        rw [h1] at h2
        exact hne (Option.some.inj h2)
      _ ≤ (Finset.univ : Finset V).card := Finset.card_le_univ _
      _ = Fintype.card V := Finset.card_univ
  have hconst : ∑ _u : V, (2 : ℕ) = 2 * Fintype.card V := by simp [mul_comm]
  omega

/-- Full specification of the deterministic `KT0` leader election protocol `detKT0LeaderProtocol`
running over a connected spanning subgraph `H ≤ G` of diameter `≤ D_H` on `n ≥ 2` vertices:
within `(Nat.log 2 n + 1) * (4 * D_H + 5)` rounds it elects a unique leader
(`Cslib.Distributed.LocalGraph.ElectsUniqueLeader`) while sending at most
`(Nat.log 2 n + 1) * (4 * |E(H)| + 4 * n)` messages. -/
theorem detKT0LeaderProtocol_spec (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) (hconnH : H.Connected) {id : V → ℕ} (hid : Function.Injective id)
    (hNbrs : V → Finset ℕ) (hhNbrs : ∀ u v, id v ∈ hNbrs u ↔ H.Adj u v)
    (D_H : ℕ) (hDH : ∀ u v : V, H.dist u v ≤ D_H)
    (hn : 2 ≤ Fintype.card V)
    (T : ℕ) (hT : (Nat.log 2 (Fintype.card V) + 1) * (4 * D_H + 5) ≤ T) :
    Cslib.Distributed.LocalGraph.ElectsUniqueLeader (detKT0LeaderProtocol.run G id hNbrs T) ∧
    detKT0LeaderProtocol.totalMessages G id hNbrs T ≤
      (Nat.log 2 (Fintype.card V) + 1) * (4 * H.edgeFinset.card + 4 * Fintype.card V) := by
  classical
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set st := detKT0LeaderProtocol.state G id hNbrs
  have hst_succ : ∀ r v, st (r + 1) v =
      detKT0LeaderProtocol.recv r (st r v) (detKT0LeaderProtocol.inbox G id r (st r) v) :=
    fun r v ↦ KT1Protocol.state_succ _ G id hNbrs r v
  have himmut := detLeader_immut G id hNbrs
  -- Level chain invariant up to level `k`, or termination at some `ℓ* < k`:
  let Terminated : ℕ → Prop := fun k ↦
    ∃ ℓ_star < k, ∃ c₀ : V,
      (∀ r u, (st r u).activeLevels ⊆ Finset.range (ℓ_star + 1)) ∧
      (∀ j < ℓ_star + 1, ∃ parOf : V → Option V,
        ∀ r u, ((st r u).levels j).children ⊆
          (Finset.univ.filter fun c ↦ parOf c = some u).image id) ∧
      (∀ r u lid ℓ, ((st r u).levels ℓ).leaderVal = some lid → lid = id c₀) ∧
      (∀ r u, (ℓ_star + 1) * (4 * D_H + 5) ≤ r →
        ℓ_star ∈ (st r u).activeLevels ∧ ((st r u).levels ℓ_star).leaderVal = some (id c₀))
  let Chain : ℕ → Prop := fun k ↦
    ∃ (m : ℕ) (U : Finset V),
      m ≤ k * (4 * D_H + 5) ∧
      LevelEntry G id hNbrs k m ∧
      2 ^ k * U.card ≤ Fintype.card V ∧
      (∀ u, (∃ t, m ≤ t ∧ ((st t u).levels k).joinRound = some t ∧
        ((st t u).levels k).par = none ∧
        (1 ≤ t → ((st (t - 1) u).levels k).joinRound = none)) → u ∈ U) ∧
      (∀ j < k, (∀ r u, ((st r u).levels j).leaderVal = none) ∧
        ∃ parOf : V → Option V,
          ∀ r u, ((st r u).levels j).children ⊆
            (Finset.univ.filter fun c ↦ parOf c = some u).image id)
  have hind : ∀ k : ℕ, Terminated k ∨ Chain k := by
    intro k
    induction k with
    | zero =>
      right
      refine ⟨0, Finset.univ, by simp, levelEntry_zero G id hNbrs, by simp,
        fun _ _ ↦ Finset.mem_univ _, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    | succ k ih =>
      rcases ih with ⟨ℓ_star, hlt, c₀, hrest⟩ | ⟨m, U, hm, hEntry, hcard, hU, hprev⟩
      · exact Or.inl ⟨ℓ_star, Nat.lt_succ_of_lt hlt, c₀, hrest⟩
      · obtain ⟨A, parOf_k, hAne, hkids_k, hA_join, hcase⟩ :=
          detLeader_level_step G H hHG hconnH hid hNbrs hhNbrs D_H hDH hEntry
        have hA_sub_U : A ⊆ U := fun u huA ↦ hU u (hA_join u huA)
        rcases hcase with
          ⟨c₀, _, hno_prom, hlead_sound, hlead_complete⟩ |
          ⟨K', m', _, _, hhalf, hm'1, hm'le, hEntry_next, hno_lead_k, hprom_k⟩
        · -- Case 1: Level `k` has unique king `c₀`; all levels `≥ k + 1` stay dormant forever!
          left
          have hdorm_all : ∀ d r u,
              (k + 1 + d) ∉ (st r u).activeLevels ∧
              (st r u).levels (k + 1 + d) = LevelState.empty := by
            intro d
            induction d with
            | zero =>
              intro r u
              exact detLeader_dormant_level G hid hNbrs k r (fun r' _ v ↦ hno_prom r' v) r le_rfl u
            | succ d ihd =>
              intro r u
              have hno_d : ∀ r' < r, ∀ v : V,
                  ((st r' v).levels (k + 1 + d)).shouldPromote (id v) (hNbrs v) r' = false := by
                intro r' _ v
                rw [(ihd r' v).2, LevelState.shouldPromote_eq, LevelState.knownProp_eq,
                  LevelState.isKing_eq, LevelState.empty_eq]
                simp
              have hd := detLeader_dormant_level G hid hNbrs (k + 1 + d) r hno_d r le_rfl u
              simpa [Nat.add_assoc] using hd
          refine ⟨k, Nat.lt_succ_self k, c₀, ?_, ?_, ?_, ?_⟩
          · intro r u ℓ hℓ
            rw [Finset.mem_range]
            by_contra hge
            push Not at hge
            have hdecomp : ℓ = k + 1 + (ℓ - (k + 1)) := by omega
            rw [hdecomp] at hℓ
            exact (hdorm_all (ℓ - (k + 1)) r u).1 hℓ
          · intro j hj
            by_cases hjk : j < k
            · exact (hprev j hjk).2
            · have hjeq : j = k := by omega
              subst hjeq
              exact ⟨parOf_k, hkids_k⟩
          · intro r u lid ℓ hlv
            by_cases hlt : ℓ < k
            · rw [(hprev ℓ hlt).1 r u] at hlv; cases hlv
            · by_cases heq : ℓ = k
              · subst heq; exact hlead_sound r u lid hlv
              · have hdecomp : ℓ = k + 1 + (ℓ - (k + 1)) := by omega
                rw [hdecomp, (hdorm_all (ℓ - (k + 1)) r u).2, LevelState.empty_eq] at hlv
                cases hlv
          · intro r u hr
            exact hlead_complete r u (by
              have : (k + 1) * (4 * D_H + 5) = k * (4 * D_H + 5) + 4 * D_H + 5 := by ring
              omega)
        · -- Case 2: Promoted kings `K'` satisfy `2 * K'.card ≤ A.card ≤ U.card`:
          right
          refine ⟨m', K', ?_, hEntry_next, ?_, ?_, ?_⟩
          · have : (k + 1) * (4 * D_H + 5) = k * (4 * D_H + 5) + 4 * D_H + 5 := by ring
            omega
          · have hAU : A.card ≤ U.card := Finset.card_le_card hA_sub_U
            calc
              2 ^ (k + 1) * K'.card = 2 ^ k * (2 * K'.card) := by ring
              _ ≤ 2 ^ k * A.card := Nat.mul_le_mul_left _ hhalf
              _ ≤ 2 ^ k * U.card := Nat.mul_le_mul_left _ hAU
              _ ≤ Fintype.card V := hcard
          · intro u ⟨t, htm, hjt, hpar, hprev_none⟩
            have ht1 : 1 ≤ t := by omega
            exact hprom_k (t - 1) u
              (detLeader_succ_king_promoted G id hNbrs k t ht1 u (hprev_none ht1) hjt hpar)
          · intro j hj
            by_cases hjk : j < k
            · exact hprev j hjk
            · have hjeq : j = k := by omega
              subst hjeq
              exact ⟨hno_lead_k, parOf_k, hkids_k⟩
  -- `Chain (Nat.log 2 n + 1)` is impossible because `2 ^ (Nat.log 2 n + 1) > n`:
  have hterm : Terminated (Nat.log 2 (Fintype.card V) + 1) := by
    rcases hind (Nat.log 2 (Fintype.card V) + 1) with ht | ⟨m, U, _, hEntry, hcard, hU, _⟩
    · exact ht
    · exfalso
      rcases hEntry.exists_king with ⟨c₀, hc₀⟩
      have hc₀U : c₀ ∈ U := by
        apply hU c₀
        refine ⟨m, le_rfl, by rw [hc₀], by rw [hc₀], fun hm1 ↦ ?_⟩
        have hd := (hEntry.dormant_before (m - 1) (by omega) c₀).2
        change ((st (m - 1) c₀).levels _).joinRound = none
        rw [hd, LevelState.empty_eq]
      have hUpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨c₀, hc₀U⟩
      have hpow_le : 2 ^ (Nat.log 2 (Fintype.card V) + 1) ≤ Fintype.card V :=
        (Nat.le_mul_of_pos_right _ (by omega)).trans hcard
      have hpow_gt : Fintype.card V < 2 ^ (Nat.log 2 (Fintype.card V) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) (Fintype.card V)
      omega
  rcases hterm with ⟨ℓ_star, hℓ_lt, c₀, hact_sub, hkids_all, hlv_sound, hlv_done⟩
  -- `globalLeader` soundness and completion at round `T`:
  have hgl_sound : ∀ r u lid, (st r u).globalLeader = some lid → lid = id c₀ := by
    intro r
    induction r with
    | zero =>
      intro u lid h
      change (detKT0LeaderProtocol.state G id hNbrs 0 u).globalLeader = some lid at h
      rw [KT1Protocol.state_zero, detKT0LeaderProtocol_init] at h; cases h
    | succ r ih =>
      intro u lid h
      rw [hst_succ] at h
      rcases detKT0LeaderProtocol_recv_globalLeader_eq_some_elim _ _ _ _ h with hold | ⟨ℓ, _, hlv⟩
      · exact ih u lid hold
      · exact hlv_sound (r + 1) u lid ℓ (by rw [hst_succ]; exact hlv)
  have hgl_T : ∀ u : V, (st T u).globalLeader = some (id c₀) := by
    intro u
    have hT1 : 1 ≤ T := by
      have : 5 ≤ (Nat.log 2 (Fintype.card V) + 1) * (4 * D_H + 5) :=
        Nat.le_trans (by omega) (Nat.mul_le_mul (Nat.succ_pos _) (le_rfl : 4 * D_H + 5 ≤ _))
      omega
    have hT_ge : (ℓ_star + 1) * (4 * D_H + 5) ≤ T :=
      (Nat.mul_le_mul_right _ (by omega)).trans hT
    have hdone := hlv_done T u hT_ge
    have hTs : T = (T - 1) + 1 := by omega
    rw [hTs, hst_succ] at hdone ⊢
    obtain ⟨lid', hlid'⟩ :=
      detKT0LeaderProtocol_recv_globalLeader_isSome_of_mem _ _ _ hdone.1 hdone.2
    have heq : lid' = id c₀ := hgl_sound T u lid' (by rw [hTs, hst_succ]; exact hlid')
    rw [hlid', heq]
  have helect : Cslib.Distributed.LocalGraph.ElectsUniqueLeader
      (detKT0LeaderProtocol.run G id hNbrs T) := by
    refine ⟨c₀, ?_, ?_⟩
    · dsimp only
      rw [KT1Protocol.run_eq, detKT0LeaderProtocol_output, hgl_T c₀, (himmut T c₀).1]
      simp
    · intro u hu
      rw [KT1Protocol.run_eq, detKT0LeaderProtocol_output, hgl_T u, (himmut T u).1,
        decide_eq_true_eq] at hu
      exact (hid (Option.some.inj hu)).symm
  -- Total messages across `T` rounds:
  have hmsg : detKT0LeaderProtocol.totalMessages G id hNbrs T ≤
      (Nat.log 2 (Fintype.card V) + 1) * (4 * H.edgeFinset.card + 4 * Fintype.card V) := by
    rw [KT1Protocol.totalMessages_eq]
    simp only [KT1Protocol.roundMessages_eq]
    have hstep : ∀ r ∈ Finset.range T,
        ∑ u : V, ((G.neighborFinset u).filter fun w ↦
          (detKT0LeaderProtocol.send r (st r u) (id w)).isSome).card ≤
        ∑ ℓ ∈ Finset.range (ℓ_star + 1), ∑ u : V,
          ((G.neighborFinset u).filter fun w ↦
            detKT0LevelSendMsgs r (st r u) ℓ (id w) ≠ 0).card := by
      intro r _
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have hsub : ((G.neighborFinset u).filter fun w ↦
          (detKT0LeaderProtocol.send r (st r u) (id w)).isSome) ⊆
          (Finset.range (ℓ_star + 1)).biUnion fun ℓ ↦
            (G.neighborFinset u).filter fun w ↦
              detKT0LevelSendMsgs r (st r u) ℓ (id w) ≠ 0 := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwG, hsome⟩
        rw [detKT0LeaderProtocol_send] at hsome
        dsimp only at hsome
        split_ifs at hsome with h0
        · simp at hsome
        · have hne0 : detKT0LeaderSendMsgs r (st r u) (id w) ≠ 0 := fun hz ↦
            h0 (by rw [hz, Multiset.card_zero])
          obtain ⟨msg, hmsg⟩ := Multiset.exists_mem_of_ne_zero hne0
          rcases (mem_detKT0LeaderSendMsgs_iff r (st r u) (id w) msg).mp hmsg with ⟨ℓ, hact, hℓm⟩
          exact Finset.mem_biUnion.mpr ⟨ℓ, hact_sub r u hact, Finset.mem_filter.mpr
            ⟨hwG, fun hz ↦ Multiset.notMem_zero msg (hz ▸ hℓm)⟩⟩
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [Finset.sum_comm]
    have hper_ℓ : ∀ ℓ ∈ Finset.range (ℓ_star + 1),
        ∑ r ∈ Finset.range T, ∑ u : V,
          ((G.neighborFinset u).filter fun w ↦
            detKT0LevelSendMsgs r (st r u) ℓ (id w) ≠ 0).card ≤
          4 * H.edgeFinset.card + 4 * Fintype.card V := by
      intro ℓ hℓ
      obtain ⟨parOf, hkids⟩ := hkids_all ℓ (Finset.mem_range.mp hℓ)
      exact detLeader_level_messages_le G H hid hNbrs hhNbrs ℓ parOf hkids T
    refine (Finset.sum_le_sum hper_ℓ).trans ?_
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨helect, hmsg⟩

end DetKT0LeaderSpec

/-! ### Full Deterministic Leader Election and Corollary `cor:deterministicLeader` -/

section DeterministicLeaderCorollary

/-- Full deterministic leader election protocol in `KT1` LOCAL (`main.tex:468-473`):
1. Runs `haeuplerKT1Protocol` for `2 * haeuplerRounds k` rounds (`k = haeuplerIters n`) to build a
   `(2 * k)`-spanner `H` with `≤ k * n` edges.
2. Runs `detKT0LeaderProtocol` over `H` to elect a unique leader in `O(D_H * log n)` rounds and
   `O(|E(H)| * log n + n * log n)` messages. -/
noncomputable def deterministicLeaderProtocol (k : ℕ) :=
  haeuplerKT1Protocol.seq (2 * haeuplerRounds k) detKT0LeaderProtocol

/-- **Corollary `cor:deterministicLeader` (`main.tex:471-473`)**:
There exist universal constants `C_time, C_msg > 0` such that `deterministicLeaderProtocol` solves
leader election deterministically in the `KT1` LOCAL model on every finite connected graph `G`
(`n ≥ 2`, diameter `≤ D`) with injective IDs, electing a unique leader
(`Cslib.Distributed.LocalGraph.ElectsUniqueLeader`) in at most
`C_time * (D * (log n)^2 + (log n)^2)` rounds using at most `C_msg * n * (log n)^2` messages. -/
theorem cor_deterministicLeader :
    ∃ C_time C_msg : ℝ, 0 < C_time ∧ 0 < C_msg ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hn : 2 ≤ Fintype.card V) (_hconn : G.Connected)
        {id : V → ℕ} (_hid : Function.Injective id)
        (D : ℕ) (_hD : ∀ u v : V, G.dist u v ≤ D),
        let n := Fintype.card V
        let k := haeuplerIters n
        let T := 2 * haeuplerRounds k + k * (4 * (2 * k * D) + 5)
        let out := (deterministicLeaderProtocol k).run G id (fun _ ↦ ()) T
        (T : ℝ) ≤ C_time * ((D : ℝ) * (Real.log n) ^ 2 + (Real.log n) ^ 2) ∧
        Cslib.Distributed.LocalGraph.ElectsUniqueLeader out ∧
        (((deterministicLeaderProtocol k).totalMessages G id (fun _ ↦ ()) T : ℝ) ≤
          C_msg * (n : ℝ) * (Real.log n) ^ 2) := by
  refine ⟨200, 200, by norm_num, by norm_num, ?_⟩
  intro V _ _ G _ hn hconn id hid D hD n k T out
  classical
  have hk_log : (k : ℝ) ≤ 4 * Real.log n := haeuplerIters_le_four_mul_log hn
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log n :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hk_eq : k = Nat.log 2 n + 1 := haeuplerIters_eq n
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by
    rw [hk_eq]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
  have hk2_le : (k : ℝ) ^ 2 ≤ 16 * (Real.log n) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hk_log 2
    linarith [show (4 * Real.log n) ^ 2 = 16 * (Real.log n) ^ 2 by ring]
  have hT_bound : (T : ℝ) ≤ 200 * ((D : ℝ) * (Real.log n) ^ 2 + (Real.log n) ^ 2) := by
    have hT_eq : (T : ℝ) =
        2 * ((k : ℝ) * ((k : ℝ) + 1)) + (k : ℝ) * (8 * (k : ℝ) * (D : ℝ) + 5) := by
      dsimp only [T]; rw [haeuplerRounds_eq]; push_cast; ring
    rw [hT_eq]
    have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    have h1 : 2 * ((k : ℝ) * ((k : ℝ) + 1)) + 5 * (k : ℝ) ≤ 9 * (k : ℝ) ^ 2 := by nlinarith
    have h2 : 8 * (k : ℝ) ^ 2 * (D : ℝ) ≤ 128 * (D : ℝ) * (Real.log n) ^ 2 := by nlinarith
    nlinarith
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hsp := lem_haeupler_kt1 G id hid
  let hNbrs := haeuplerKT1Protocol.run G id (fun _ ↦ ()) (2 * haeuplerRounds k)
  let H := edgeOutputGraph id hNbrs
  have hHG : H ≤ G := hsp.2.1.1
  have hH_dist : ∀ u v : V, H.dist u v ≤ 2 * k * D := by
    intro u v
    have hreal : (H.dist u v : ℝ) ≤ (2 * (k : ℝ)) * (G.dist u v : ℝ) :=
      (hsp.2.1.2 u v (hconn u v)).2
    have hnat : H.dist u v ≤ 2 * k * G.dist u v := by exact_mod_cast hreal
    exact hnat.trans (Nat.mul_le_mul_left (2 * k) (hD u v))
  have hconnH : H.Connected := SimpleGraph.Connected.mk fun u v ↦ (hsp.2.1.2 u v (hconn u v)).1
  have hlead := detKT0LeaderProtocol_spec G H hHG hconnH hid hNbrs hsp.1 (2 * k * D) hH_dist hn
    (k * (4 * (2 * k * D) + 5)) (by rw [hk_eq])
  have hrun_eq : out = detKT0LeaderProtocol.run G id hNbrs (k * (4 * (2 * k * D) + 5)) := by
    funext u
    dsimp only [out, deterministicLeaderProtocol, T]
    rw [KT1Protocol.seq_run]
  refine ⟨hT_bound, hrun_eq ▸ hlead.1, ?_⟩
  have hmsg_eq : (deterministicLeaderProtocol k).totalMessages G id (fun _ ↦ ()) T =
      haeuplerKT1Protocol.totalMessages G id (fun _ ↦ ()) (2 * haeuplerRounds k) +
      detKT0LeaderProtocol.totalMessages G id hNbrs (k * (4 * (2 * k * D) + 5)) := by
    dsimp only [deterministicLeaderProtocol, T]
    rw [KT1Protocol.seq_totalMessages]
  rw [hmsg_eq]
  have hmsg_nat :
      haeuplerKT1Protocol.totalMessages G id (fun _ ↦ ()) (2 * haeuplerRounds k) +
      detKT0LeaderProtocol.totalMessages G id hNbrs (k * (4 * (2 * k * D) + 5)) ≤
        2 * n * (k * (k + 1)) + k * (4 * (k * n) + 4 * n) := by
    have h1 : haeuplerKT1Protocol.totalMessages G id (fun _ ↦ ()) (2 * haeuplerRounds k) ≤
        2 * n * (k * (k + 1)) := by
      rw [← haeuplerRounds_eq k]
      exact hsp.2.2.2
    have h2 : detKT0LeaderProtocol.totalMessages G id hNbrs (k * (4 * (2 * k * D) + 5)) ≤
        k * (4 * H.edgeFinset.card + 4 * n) := by
      have h2' := hlead.2
      rw [← hk_eq] at h2'
      exact h2'
    have h3 : H.edgeFinset.card ≤ k * n := hsp.2.2.1
    have h4 : k * (4 * H.edgeFinset.card + 4 * n) ≤ k * (4 * (k * n) + 4 * n) :=
      Nat.mul_le_mul_left k (by omega)
    omega
  have hmsg_real :
      ((haeuplerKT1Protocol.totalMessages G id (fun _ ↦ ()) (2 * haeuplerRounds k) +
        detKT0LeaderProtocol.totalMessages G id hNbrs (k * (4 * (2 * k * D) + 5)) : ℕ) : ℝ) ≤
        (n : ℝ) * (2 * ((k : ℝ) * ((k : ℝ) + 1)) + (k : ℝ) * (4 * (k : ℝ) + 4)) := by
    have hcast :
        ((haeuplerKT1Protocol.totalMessages G id (fun _ ↦ ()) (2 * haeuplerRounds k) +
          detKT0LeaderProtocol.totalMessages G id hNbrs (k * (4 * (2 * k * D) + 5)) : ℕ) : ℝ) ≤
          2 * (n : ℝ) * ((k : ℝ) * ((k : ℝ) + 1)) +
            (k : ℝ) * (4 * ((k : ℝ) * (n : ℝ)) + 4 * (n : ℝ)) := by
      exact_mod_cast hmsg_nat
    linarith
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h12k2 : 2 * ((k : ℝ) * ((k : ℝ) + 1)) + (k : ℝ) * (4 * (k : ℝ) + 4) ≤ 12 * (k : ℝ) ^ 2 := by
    nlinarith
  have h192 : 12 * (k : ℝ) ^ 2 ≤ 200 * (Real.log n) ^ 2 := by nlinarith
  calc
    ((haeuplerKT1Protocol.totalMessages G id (fun _ ↦ ()) (2 * haeuplerRounds k) +
        detKT0LeaderProtocol.totalMessages G id hNbrs (k * (4 * (2 * k * D) + 5)) : ℕ) : ℝ)
        ≤ (n : ℝ) * (2 * ((k : ℝ) * ((k : ℝ) + 1)) + (k : ℝ) * (4 * (k : ℝ) + 4)) := hmsg_real
    _ ≤ (n : ℝ) * (200 * (Real.log n) ^ 2) :=
          mul_le_mul_of_nonneg_left (h12k2.trans h192) hn_nn
    _ = 200 * (n : ℝ) * (Real.log n) ^ 2 := by ring

end DeterministicLeaderCorollary

end Papers.arxiv_2411_07011
