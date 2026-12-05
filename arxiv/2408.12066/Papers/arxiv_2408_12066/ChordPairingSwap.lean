module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sri Tata, "Rank-$N$ Dimer Models on
   Surfaces", arXiv:2408.12066 (v1), https://arxiv.org/abs/2408.12066. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Papers.arxiv_2408_12066.ChordPairing

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Adjacent-Swap Parity and Chord-Pairing Permutation Identity

Completes the abstract combinatorial identity `permLoopQuad ordB ordW = permSignZ2
(ordB.trans ordW.symm)` by proving adjacent-transposition covariance `permLoopQuad_swap_left`
via 4-chord localization (`chordLoopQuad_split_fin4` + `chordLoopQuad_fin4_swap`) and strong
induction on permutation inversions.

## Main declarations

- `Papers.arxiv_2408_12066.permLoopQuad_swap_left`
- `Papers.arxiv_2408_12066.permLoopQuad_eq_permSignZ2`

## Source correspondence

- `main.tex`, `arXiv:2408.12066v1`, Sections III–IV (combinatorial
  loop parity model for Lemma `\label{lem:grassmann_equals_winding}` and
  `\label{lem:resolving_intersection}`).
-/

public section

namespace Papers.arxiv_2408_12066

open Equiv Equiv.Perm
open scoped BigOperators

section ChordPairingSwap

private lemma zmod2_two_eq_zero : (2 : ZMod 2) = 0 := by decide

private lemma zmod2_natCast_eq_of_mod {n r : ℕ} (h : n % 2 = r) :
    (n : ZMod 2) = (r : ZMod 2) := by
  rw [← ZMod.natCast_mod, h]

private lemma fin4_forall {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ j : Fin 4, P j := by
  intro j; fin_cases j <;> assumption

private lemma chordLoopQuad_congr_bPar {α : Type*} [Fintype α] (bP wP : Perm α)
    (hb2 : bP * bP = 1) (hw2 : wP * wP = 1) {bPar₁ bPar₂ wPar : α → ZMod 2}
    (hb₁ : ∀ x, bPar₁ (bP x) = bPar₁ x + 1) (hb₂ : ∀ x, bPar₂ (bP x) = bPar₂ x + 1)
    (hw : ∀ x, wPar (wP x) = wPar x + 1) (h : bPar₁ = bPar₂) :
    chordLoopQuad bP wP hb2 hw2 bPar₁ wPar hb₁ hw =
      chordLoopQuad bP wP hb2 hw2 bPar₂ wPar hb₂ hw := by
  subst h; rfl

private lemma chordLoopQuad_congr_left {α : Type*} [Fintype α] {bP₁ bP₂ wP : Perm α}
    (hb1 : bP₁ * bP₁ = 1) (hb2 : bP₂ * bP₂ = 1) (hw : wP * wP = 1)
    (bPar wPar : α → ZMod 2)
    (hb₁ : ∀ x, bPar (bP₁ x) = bPar x + 1) (hb₂ : ∀ x, bPar (bP₂ x) = bPar x + 1)
    (hwPar : ∀ x, wPar (wP x) = wPar x + 1) (h : bP₁ = bP₂) :
    chordLoopQuad bP₁ wP hb1 hw bPar wPar hb₁ hwPar =
      chordLoopQuad bP₂ wP hb2 hw bPar wPar hb₂ hwPar := by
  subst h; rfl

private lemma chordLoopStep_parity_rev_step {α : Type*} (bP wP : Perm α)
    (hb2 : bP * bP = 1) (hw2 : wP * wP = 1) (bPar wPar : α → ZMod 2)
    (hbPar : ∀ x, bPar (bP x) = bPar x + 1) (hwPar : ∀ x, wPar (wP x) = wPar x + 1)
    (q : α × Bool) :
    (let r := chordLoopRev (chordLoopStep bP wP hb2 hw2 q)
     if r.2 then bPar r.1 else wPar r.1) =
      (if q.2 then bPar q.1 else wPar q.1) + 1 := by
  rcases q with ⟨x, b⟩; cases b <;> simp [hwPar, hbPar]

private def hits4State {α : Type*} (e4 : Fin 4 ↪ α) (S : Perm (α × Bool))
    (p : α × Bool) : Prop :=
  ∃ k : ℤ, ((S ^ k) p).1 ∈ Set.range e4

private lemma hits4State_resp {α : Type*} (e4 : Fin 4 ↪ α) (bP wP : Perm α)
    (hb2 : bP * bP = 1) (hw2 : wP * wP = 1) {p q : α × Bool}
    (hpq : (chordLoopSetoid bP wP hb2 hw2).r p q) :
    hits4State e4 (chordLoopStep bP wP hb2 hw2) p ↔
      hits4State e4 (chordLoopStep bP wP hb2 hw2) q := by
  let S := chordLoopStep bP wP hb2 hw2
  have hsc : ∀ u v, S.SameCycle u v → (hits4State e4 S u ↔ hits4State e4 S v) := by
    rintro u v ⟨m, rfl⟩
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k - m, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k + m, ?_⟩⟩
    · rwa [← Perm.mul_apply, ← zpow_add, sub_add_cancel]
    · simpa only [zpow_add, Perm.mul_apply] using hk
  have hrev : ∀ u, hits4State e4 S (chordLoopRev u) ↔ hits4State e4 S u := fun u ↦ by
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨-k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨-k, ?_⟩⟩
    · have hc := congrArg Prod.fst (chordLoopRev_step_zpow bP wP hb2 hw2 k (chordLoopRev u))
      simp only [chordLoopRev_apply, Bool.not_not] at hc
      change ((S ^ (-k)) u).1 ∈ Set.range e4
      rw [← u.eta, ← hc]
      simpa only [chordLoopRev_apply, S] using hk
    · have hc := congrArg Prod.fst (chordLoopRev_step_zpow bP wP hb2 hw2 k u)
      simp only [chordLoopRev_apply] at hc
      change ((S ^ (-k)) (chordLoopRev u)).1 ∈ Set.range e4
      rw [chordLoopRev_apply, ← hc]
      simpa only [S] using hk
  rw [chordLoopSetoid_iff] at hpq
  rcases hpq with h | h
  · exact hsc p q h
  · exact (hsc p (chordLoopRev q) h).trans (hrev q)

private noncomputable def hits4Quot {α : Type*} (e4 : Fin 4 ↪ α)
    (bP wP : Perm α) (hb2 : bP * bP = 1) (hw2 : wP * wP = 1) :
    Quotient (chordLoopSetoid bP wP hb2 hw2) → Prop :=
  Quotient.lift (hits4State e4 (chordLoopStep bP wP hb2 hw2))
    (fun _ _ h ↦ propext (hits4State_resp e4 bP wP hb2 hw2 h))

private lemma hits4Quot_mk {α : Type*} (e4 : Fin 4 ↪ α)
    (bP wP : Perm α) (hb2 : bP * bP = 1) (hw2 : wP * wP = 1) (p : α × Bool) :
    hits4Quot e4 bP wP hb2 hw2 (@Quotient.mk _ (chordLoopSetoid bP wP hb2 hw2) p) =
      hits4State e4 (chordLoopStep bP wP hb2 hw2) p := rfl

private noncomputable def outsideLoopQuadSum {α : Type*} [Fintype α] (e4 : Fin 4 ↪ α)
    (bP wP : Perm α) (hb2 : bP * bP = 1) (hw2 : wP * wP = 1)
    (bPar wPar : α → ZMod 2) (hbPar : ∀ x, bPar (bP x) = bPar x + 1)
    (hwPar : ∀ x, wPar (wP x) = wPar x + 1) : ZMod 2 := by
  classical
  let _ : Finite (Quotient (chordLoopSetoid bP wP hb2 hw2)) := Quotient.finite _
  let _ := Fintype.ofFinite (Quotient (chordLoopSetoid bP wP hb2 hw2))
  exact ∑ L ∈ Finset.univ.filter (fun L ↦ ¬ hits4Quot e4 bP wP hb2 hw2 L),
    Quotient.liftOn L (chordCycleSpin bP wP hb2 hw2 bPar wPar) fun p q hpq ↦ by
      change (chordLoopSetoid bP wP hb2 hw2).r p q at hpq
      rw [chordLoopSetoid_iff] at hpq
      rcases hpq with h | h
      · exact chordCycleSpin_sameCycle bP wP hb2 hw2 bPar wPar h
      · exact (chordCycleSpin_sameCycle bP wP hb2 hw2 bPar wPar h).trans
          (chordCycleSpin_rev bP wP hb2 hw2 bPar wPar hbPar hwPar q)

private lemma outsideLoopQuadSum_eq_of_outside {α : Type*} [Fintype α] (e4 : Fin 4 ↪ α)
    (bP₁ bP₂ wP : Perm α) (hb1 : bP₁ * bP₁ = 1) (hb2 : bP₂ * bP₂ = 1) (hw2 : wP * wP = 1)
    (bPar₁ bPar₂ wPar : α → ZMod 2)
    (hbPar₁ : ∀ x, bPar₁ (bP₁ x) = bPar₁ x + 1)
    (hbPar₂ : ∀ x, bPar₂ (bP₂ x) = bPar₂ x + 1)
    (hwPar : ∀ x, wPar (wP x) = wPar x + 1)
    (hb_out : ∀ x, x ∉ Set.range e4 → bP₁ x = bP₂ x)
    (hbPar_out : ∀ x, x ∉ Set.range e4 → bPar₁ x = bPar₂ x) :
    outsideLoopQuadSum e4 bP₁ wP hb1 hw2 bPar₁ wPar hbPar₁ hwPar =
      outsideLoopQuadSum e4 bP₂ wP hb2 hw2 bPar₂ wPar hbPar₂ hwPar := by
  classical
  let s₁ := chordLoopSetoid bP₁ wP hb1 hw2
  let s₂ := chordLoopSetoid bP₂ wP hb2 hw2
  let S₁ := chordLoopStep bP₁ wP hb1 hw2
  let S₂ := chordLoopStep bP₂ wP hb2 hw2
  have hstep_out : ∀ q : α × Bool, q.1 ∉ Set.range e4 → S₁ q = S₂ q ∧ S₁⁻¹ q = S₂⁻¹ q := by
    rintro ⟨x, b⟩ hx; cases b
    · refine ⟨by simp [S₁, S₂], S₁.inv_eq_iff_eq.mpr ?_⟩
      have hs2 : S₂⁻¹ (x, false) = (bP₂ x, true) := S₂.inv_eq_iff_eq.mpr <| by
        dsimp only [S₂]; rw [chordLoopStep_true, ← Perm.mul_apply, hb2, Perm.one_apply]
      rw [hs2]; dsimp only [S₁]
      rw [chordLoopStep_true, ← hb_out x hx, ← Perm.mul_apply, hb1, Perm.one_apply]
    · refine ⟨by simp [S₁, S₂, hb_out x hx], S₁.inv_eq_iff_eq.mpr ?_⟩
      have hs2 : S₂⁻¹ (x, true) = (wP x, false) := S₂.inv_eq_iff_eq.mpr <| by
        dsimp only [S₂]; rw [chordLoopStep_false, ← Perm.mul_apply, hw2, Perm.one_apply]
      rw [hs2]; dsimp only [S₁]
      rw [chordLoopStep_false, ← Perm.mul_apply, hw2, Perm.one_apply]
  have hzpow12 : ∀ p, ¬ hits4State e4 S₁ p → ∀ k : ℤ, (S₂ ^ k) p = (S₁ ^ k) p := by
    intro p hp k
    have hnot : ∀ m : ℤ, ((S₁ ^ m) p).1 ∉ Set.range e4 := fun m hm ↦ hp ⟨m, hm⟩
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_one_add, zpow_one_add, Perm.mul_apply, Perm.mul_apply, ih]
      exact (hstep_out _ (hnot k)).1.symm
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_add, zpow_neg_one, Perm.mul_apply,
        Perm.mul_apply, ih]
      exact (hstep_out _ (hnot (-k))).2.symm
  have hzpow21 : ∀ p, ¬ hits4State e4 S₂ p → ∀ k : ℤ, (S₁ ^ k) p = (S₂ ^ k) p := by
    intro p hp k
    have hnot : ∀ m : ℤ, ((S₂ ^ m) p).1 ∉ Set.range e4 := fun m hm ↦ hp ⟨m, hm⟩
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_one_add, zpow_one_add, Perm.mul_apply, Perm.mul_apply, ih]
      exact (hstep_out _ (hnot k)).1
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_add, zpow_neg_one, Perm.mul_apply,
        Perm.mul_apply, ih]
      exact (hstep_out _ (hnot (-k))).2
  have hhits_iff : ∀ p, hits4State e4 S₁ p ↔ hits4State e4 S₂ p := fun p ↦ by
    constructor
    · intro h1; by_contra h2
      obtain ⟨k, hk⟩ := h1; exact h2 ⟨k, (hzpow21 p h2 k) ▸ hk⟩
    · intro h2; by_contra h1
      obtain ⟨k, hk⟩ := h2; exact h1 ⟨k, (hzpow12 p h1 k) ▸ hk⟩
  have hsetoid_iff : ∀ {p q : α × Bool}, ¬ hits4State e4 S₁ p →
      (s₁.r p q ↔ s₂.r p q) := by
    intro p q hp
    have hp2 : ¬ hits4State e4 S₂ p := fun h ↦ hp ((hhits_iff p).mpr h)
    rw [chordLoopSetoid_iff, chordLoopSetoid_iff]
    constructor
    · rintro (⟨k, rfl⟩ | ⟨k, hk⟩)
      · exact Or.inl ⟨k, hzpow12 p hp k⟩
      · exact Or.inr ⟨k, (hzpow12 p hp k).trans hk⟩
    · rintro (⟨k, rfl⟩ | ⟨k, hk⟩)
      · exact Or.inl ⟨k, hzpow21 p hp2 k⟩
      · exact Or.inr ⟨k, (hzpow21 p hp2 k).trans hk⟩
  have hspin_eq : ∀ p, ¬ hits4State e4 S₁ p →
      chordCycleSpin bP₁ wP hb1 hw2 bPar₁ wPar p =
        chordCycleSpin bP₂ wP hb2 hw2 bPar₂ wPar p := by
    intro p hp
    have hp2 : ¬ hits4State e4 S₂ p := fun h ↦ hp ((hhits_iff p).mpr h)
    let C₁ := Finset.univ.filter (S₁.SameCycle p)
    have hfilt : ∀ q, q ∈ C₁ ↔ S₂.SameCycle p q := fun q ↦ by
      simp only [C₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, (hzpow12 p hp k).trans hk⟩,
        fun ⟨k, hk⟩ ↦ ⟨k, (hzpow21 p hp2 k).trans hk⟩⟩
    rw [chordCycleSpin_eq_sum bP₁ wP hb1 hw2 bPar₁ wPar p C₁ (fun _ ↦ by simp [C₁, S₁]),
      chordCycleSpin_eq_sum bP₂ wP hb2 hw2 bPar₂ wPar p C₁ hfilt]
    congr 1; refine Finset.sum_congr rfl fun q hq ↦ ?_
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hq).2
    have hq_out : q.1 ∉ Set.range e4 := fun hm ↦ hp2 ⟨k, by
      have hqk : q = (S₁ ^ k) p := hk.symm
      rw [← hzpow21 p hp2 k, ← hqk]; exact hm⟩
    rcases q with ⟨x, b⟩; cases b <;> simp [hbPar_out x hq_out]
  unfold outsideLoopQuadSum; dsimp only
  let _ : Finite (Quotient s₁) := Quotient.finite _
  let _ := Fintype.ofFinite (Quotient s₁)
  let _ : Finite (Quotient s₂) := Quotient.finite _
  let _ := Fintype.ofFinite (Quotient s₂)
  refine Finset.sum_bij'
    (fun L₁ _ ↦ @Quotient.mk _ s₂ (@Quotient.out _ s₁ L₁))
    (fun L₂ _ ↦ @Quotient.mk _ s₁ (@Quotient.out _ s₂ L₂)) ?_ ?_ ?_ ?_ ?_
  · intro L₁ hL₁
    have hnot1 : ¬ hits4State e4 S₁ (@Quotient.out _ s₁ L₁) := by
      have h := (@Finset.mem_filter _ _ _ Finset.univ L₁).mp hL₁ |>.2
      rwa [← @Quotient.out_eq _ s₁ L₁, hits4Quot_mk] at h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hits4Quot_mk]; exact fun h2 ↦ hnot1 ((hhits_iff _).mpr h2)
  · intro L₂ hL₂
    have hnot2 : ¬ hits4State e4 S₂ (@Quotient.out _ s₂ L₂) := by
      have h := (@Finset.mem_filter _ _ _ Finset.univ L₂).mp hL₂ |>.2
      rwa [← @Quotient.out_eq _ s₂ L₂, hits4Quot_mk] at h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hits4Quot_mk]; exact fun h1 ↦ hnot2 ((hhits_iff _).mp h1)
  · intro L₁ hL₁
    have hnot1 : ¬ hits4State e4 S₁ (@Quotient.out _ s₁ L₁) := by
      have h := (@Finset.mem_filter _ _ _ Finset.univ L₁).mp hL₁ |>.2
      rwa [← @Quotient.out_eq _ s₁ L₁, hits4Quot_mk] at h
    have hq2 := @Quotient.mk_out _ s₂ (@Quotient.out _ s₁ L₁)
    have hrel2 : s₂.r (@Quotient.out _ s₁ L₁)
        (@Quotient.out _ s₂ (@Quotient.mk _ s₂ (@Quotient.out _ s₁ L₁))) :=
      s₂.symm hq2
    have hrel1 := (hsetoid_iff hnot1).mpr hrel2
    exact (@Quotient.sound _ s₁ _ _ (s₁.symm hrel1)).trans (@Quotient.out_eq _ s₁ L₁)
  · intro L₂ hL₂
    have hnot2 : ¬ hits4State e4 S₂ (@Quotient.out _ s₂ L₂) := by
      have h := (@Finset.mem_filter _ _ _ Finset.univ L₂).mp hL₂ |>.2
      rwa [← @Quotient.out_eq _ s₂ L₂, hits4Quot_mk] at h
    have hnot1 : ¬ hits4State e4 S₁ (@Quotient.out _ s₂ L₂) := fun h ↦ hnot2 ((hhits_iff _).mp h)
    have hq1 := @Quotient.mk_out _ s₁ (@Quotient.out _ s₂ L₂)
    have hrel1 : s₁.r (@Quotient.out _ s₂ L₂)
        (@Quotient.out _ s₁ (@Quotient.mk _ s₁ (@Quotient.out _ s₂ L₂))) :=
      s₁.symm hq1
    have hrel2 := (hsetoid_iff hnot1).mp hrel1
    exact (@Quotient.sound _ s₂ _ _ (s₂.symm hrel2)).trans (@Quotient.out_eq _ s₂ L₂)
  · intro L₁ hL₁
    have hnot1 : ¬ hits4State e4 S₁ (@Quotient.out _ s₁ L₁) := by
      have h := (@Finset.mem_filter _ _ _ Finset.univ L₁).mp hL₁ |>.2
      rwa [← @Quotient.out_eq _ s₁ L₁, hits4Quot_mk] at h
    have hL₁_eq : L₁ = @Quotient.mk _ s₁ (@Quotient.out _ s₁ L₁) :=
      (@Quotient.out_eq _ s₁ L₁).symm
    conv_lhs => rw [hL₁_eq]
    exact hspin_eq (@Quotient.out _ s₁ L₁) hnot1

private lemma chordLoopQuad_split_fin4 {α : Type*} [Fintype α] (e4 : Fin 4 ↪ α)
    (bP wP : Perm α) (hb2 : bP * bP = 1) (hw2 : wP * wP = 1)
    (bPar wPar : α → ZMod 2) (hbPar : ∀ x, bPar (bP x) = bPar x + 1)
    (hwPar : ∀ x, wPar (wP x) = wPar x + 1)
    (p4 ret : Perm (Fin 4)) (hp4 : p4 * p4 = 1) (hret : ret * ret = 1)
    (hbP_e4 : ∀ j, bP (e4 j) = e4 (p4 j))
    (m₀ : Fin 4 → ℕ) (traj : Fin 4 → ℕ → α × Bool) (seg : Fin 4 → ZMod 2)
    (hm₀_pos : ∀ j, 0 < m₀ j)
    (hseg_eq : ∀ j, seg j = ∑ t ∈ Finset.range (m₀ j),
      if (traj j t).2 then bPar (traj j t).1 else wPar (traj j t).1)
    (hseg_par : ∀ j, seg (ret j) = seg j + 1)
    (htraj0 : ∀ j, traj j 0 = (e4 j, false))
    (htraj_step : ∀ j t, t < m₀ j → chordLoopStep bP wP hb2 hw2 (traj j t) = traj j (t + 1))
    (htraj_end : ∀ j, traj j (m₀ j) = (e4 (ret j), true))
    (htraj_out : ∀ j t, 0 < t → t < m₀ j → (traj j t).1 ∉ Set.range e4) :
    chordLoopQuad bP wP hb2 hw2 bPar wPar hbPar hwPar =
      outsideLoopQuadSum e4 bP wP hb2 hw2 bPar wPar hbPar hwPar +
        chordLoopQuad p4 ret hp4 hret (fun j ↦ bPar (e4 j)) seg
          (fun j ↦ by rw [← hbP_e4 j]; exact hbPar (e4 j)) hseg_par := by
  classical
  let S := chordLoopStep bP wP hb2 hw2
  let S4 := chordLoopStep p4 ret hp4 hret
  let ι : Fin 4 × Bool → α × Bool := fun q ↦ (e4 q.1, q.2)
  have hι_inj : Function.Injective ι := fun ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h ↦ by
    injection h with h1 h2; exact Prod.ext (e4.injective h1) h2
  have hι_rev : ∀ q, ι (chordLoopRev q) = chordLoopRev (ι q) := fun ⟨_, _⟩ ↦ by simp [ι]
  let stepLen : Fin 4 × Bool → ℕ := fun q ↦ if q.2 then 1 else m₀ q.1
  have hlen_pos : ∀ q, 0 < stepLen q := fun ⟨j, b⟩ ↦ by
    cases b <;> [exact hm₀_pos j; exact Nat.one_pos]
  have htraj_pow : ∀ j t, t ≤ m₀ j → (S ^ t) (e4 j, false) = traj j t := by
    intro j t ht; induction t with
    | zero => simpa using (htraj0 j).symm
    | succ t ih =>
      rw [pow_succ', Perm.mul_apply, ih (Nat.le_of_succ_le ht), htraj_step j t ht]
  have hstep_end : ∀ q, (S ^ stepLen q) (ι q) = ι (S4 q) := by
    rintro ⟨j, b⟩; cases b
    · dsimp only [stepLen, ι, S4]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [chordLoopStep_false, htraj_pow j (m₀ j) le_rfl, htraj_end]
    · dsimp only [stepLen, ι, S4]
      simp only [↓reduceIte]
      rw [chordLoopStep_true, pow_one]; simp [S, hbP_e4]
  have hstep_out : ∀ q t, 0 < t → t < stepLen q → ((S ^ t) (ι q)).1 ∉ Set.range e4 := by
    rintro ⟨j, b⟩ t ht0 htl; cases b
    · dsimp [stepLen] at htl; rw [htraj_pow j t htl.le]; exact htraj_out j t ht0 htl
    · dsimp [stepLen] at htl; omega
  have hsc4 : ∀ q₀ : Fin 4 × Bool, ∀ k : ℤ, S.SameCycle (ι q₀) (ι ((S4 ^ k) q₀)) := by
    intro q₀ k
    have h1 : ∀ r, S.SameCycle (ι r) (ι (S4 r)) := fun r ↦
      ⟨(stepLen r : ℤ), by rw [zpow_natCast, hstep_end]⟩
    have h1' : ∀ r, S.SameCycle (ι r) (ι (S4⁻¹ r)) := fun r ↦ by
      simpa using (h1 (S4⁻¹ r)).symm
    induction k using Int.induction_on with
    | zero => simp [Perm.SameCycle.refl]
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_one_add, Perm.mul_apply]
      exact ih.trans (h1 ((S4 ^ (k : ℤ)) q₀))
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply]
      exact ih.trans (h1' ((S4 ^ (-(k : ℤ))) q₀))
  have hlt_ne : ∀ r₁ r₂ t₁ t₂, t₁ < stepLen r₁ → t₂ < stepLen r₂ → t₁ < t₂ →
      (S ^ t₁) (ι r₁) ≠ (S ^ t₂) (ι r₂) := by
    intro r₁ r₂ t₁ t₂ _ ht₂ hlt heq
    have h' := congrArg (S ^ (-(t₁ : ℤ))) heq
    rw [← zpow_natCast, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply,
      ← zpow_natCast, ← Perm.mul_apply, ← zpow_add,
      show -(t₁ : ℤ) + t₂ = ((t₂ - t₁ : ℕ) : ℤ) by omega, zpow_natCast] at h'
    exact hstep_out r₂ (t₂ - t₁) (by omega) (by omega)
      (by rw [← h']; exact ⟨r₁.1, rfl⟩)
  have horb_surj : ∀ q₀ (k : ℤ), ∃ r : Fin 4 × Bool, S4.SameCycle q₀ r ∧
      ∃ t < stepLen r, (S ^ k) (ι q₀) = (S ^ t) (ι r) := by
    intro q₀ k; induction k using Int.induction_on with
    | zero => exact ⟨q₀, Perm.SameCycle.refl S4 q₀, 0, hlen_pos q₀, by simp⟩
    | succ k ih =>
      obtain ⟨r, hr, t, ht, hk⟩ := ih
      rw [add_comm (k : ℤ) 1, zpow_one_add, Perm.mul_apply, hk, ← Perm.mul_apply, ← pow_succ']
      by_cases hlt : t + 1 < stepLen r
      · exact ⟨r, hr, t + 1, hlt, rfl⟩
      · have heq : t + 1 = stepLen r := by omega
        exact ⟨S4 r, hr.trans ⟨1, by simp⟩, 0, hlen_pos _, by rw [heq, hstep_end]; simp⟩
    | pred k ih =>
      obtain ⟨r, hr, t, ht, hk⟩ := ih
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply, hk]
      by_cases ht0 : 0 < t
      · refine ⟨r, hr, t - 1, by omega, ?_⟩
        apply S.injective
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply,
          ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel ht0]
      · have ht_eq : t = 0 := by omega
        subst ht_eq; simp only [pow_zero, Perm.one_apply]
        let r' := S4⁻¹ r
        have hr' : S4.SameCycle q₀ r' := hr.trans ⟨-1, by simp [r']⟩
        refine ⟨r', hr', stepLen r' - 1, Nat.sub_lt (hlen_pos r') Nat.one_pos, ?_⟩
        apply S.injective
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, ← Perm.mul_apply, ← pow_succ',
          Nat.sub_add_cancel (hlen_pos r'), hstep_end r']
        simp [r']
  have hsc_iff : ∀ q₁ q₂ : Fin 4 × Bool, S.SameCycle (ι q₁) (ι q₂) ↔ S4.SameCycle q₁ q₂ := by
    intro q₁ q₂; constructor
    · rintro ⟨k, hk⟩
      obtain ⟨r, hr, t, ht, hkt⟩ := horb_surj q₁ k
      rw [hk] at hkt
      have ht0 : t = 0 := by
        by_contra hne
        exact hstep_out r t (Nat.pos_of_ne_zero hne) ht (by rw [← hkt]; exact ⟨q₂.1, rfl⟩)
      subst ht0; simp only [pow_zero, Perm.one_apply] at hkt
      cases hι_inj hkt; exact hr
    · rintro ⟨k, rfl⟩; exact hsc4 q₁ k
  have hset_iff : ∀ q₁ q₂ : Fin 4 × Bool,
      (chordLoopSetoid bP wP hb2 hw2).r (ι q₁) (ι q₂) ↔
        (chordLoopSetoid p4 ret hp4 hret).r q₁ q₂ := fun q₁ q₂ ↦ by
    rw [chordLoopSetoid_iff, chordLoopSetoid_iff, ← hι_rev q₂, hsc_iff, hsc_iff]
  have hspin_eq : ∀ q₀ : Fin 4 × Bool,
      chordCycleSpin bP wP hb2 hw2 bPar wPar (ι q₀) =
        chordCycleSpin p4 ret hp4 hret (fun j ↦ bPar (e4 j)) seg q₀ := by
    intro q₀
    let C4 := Finset.univ.filter (S4.SameCycle q₀)
    let Orb := C4.sigma fun r ↦ Finset.range (stepLen r)
    let C := Finset.univ.filter (S.SameCycle (ι q₀))
    have hbij : ∑ p ∈ C, (if p.2 then bPar p.1 else wPar p.1) =
        ∑ x ∈ Orb, (if ((S ^ x.2) (ι x.1)).2 then bPar ((S ^ x.2) (ι x.1)).1
          else wPar ((S ^ x.2) (ι x.1)).1) := by
      symm
      refine Finset.sum_bij (fun x _ ↦ (S ^ x.2) (ι x.1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro x hx
        obtain ⟨hr, _⟩ := Finset.mem_sigma.mp hx
        have hsc : S.SameCycle (ι q₀) (ι x.1) := (hsc_iff q₀ x.1).mpr (Finset.mem_filter.mp hr).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hsc.trans ⟨(x.2 : ℤ), by rw [zpow_natCast]⟩⟩
      · intro ⟨r₁, t₁⟩ h1 ⟨r₂, t₂⟩ h2 heq
        have ht₁ : t₁ < stepLen r₁ := Finset.mem_range.mp (Finset.mem_sigma.mp h1).2
        have ht₂ : t₂ < stepLen r₂ := Finset.mem_range.mp (Finset.mem_sigma.mp h2).2
        rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
        · exact absurd heq (hlt_ne r₁ r₂ t₁ t₂ ht₁ ht₂ hlt)
        · have hr : r₁ = r₂ := hι_inj ((S ^ t₁).injective heq)
          subst hr; rfl
        · exact absurd heq.symm (hlt_ne r₂ r₁ t₂ t₁ ht₂ ht₁ hgt)
      · intro p hp
        obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hp).2
        obtain ⟨r, hr, t, ht, hkt⟩ := horb_surj q₀ k
        refine ⟨⟨r, t⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, Finset.mem_range.mpr ht⟩,
          (hkt.symm.trans hk)⟩
    rw [chordCycleSpin_eq_sum bP wP hb2 hw2 bPar wPar (ι q₀) C (fun _ ↦ by simp [C, S]),
      chordCycleSpin_eq_sum p4 ret hp4 hret (fun j ↦ bPar (e4 j)) seg q₀ C4
        (fun _ ↦ by simp [C4, S4])]
    congr 1
    rw [hbij, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rcases r with ⟨j, b⟩; cases b
    · dsimp [stepLen]; rw [hseg_eq j]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [htraj_pow j t (Finset.mem_range.mp ht).le]
    · dsimp [stepLen]; simp [ι]
  rw [chordLoopQuad_def, chordLoopQuad_def]; dsimp only
  unfold outsideLoopQuadSum; dsimp only
  let s := chordLoopSetoid bP wP hb2 hw2
  let s4 := chordLoopSetoid p4 ret hp4 hret
  let _ : Finite (Quotient s) := Quotient.finite _
  let _ := Fintype.ofFinite (Quotient s)
  let _ : Finite (Quotient s4) := Quotient.finite _
  let _ := Fintype.ofFinite (Quotient s4)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Quotient s))
      (hits4Quot e4 bP wP hb2 hw2), add_comm]
  congr 1
  symm
  refine Finset.sum_bij
    (fun L4 _ ↦ @Quotient.map' _ _ s4 s ι (fun _ _ h ↦ (hset_iff _ _).mpr h) L4) ?_ ?_ ?_ ?_
  · intro L4 _
    obtain ⟨q, rfl⟩ := @Quotient.exists_rep _ s4 L4
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change hits4Quot e4 bP wP hb2 hw2 (@Quotient.mk _ s (ι q))
    rw [hits4Quot_mk]; exact ⟨0, by simp [ι]⟩
  · intro L4₁ _ L4₂ _ h
    obtain ⟨q₁, rfl⟩ := @Quotient.exists_rep _ s4 L4₁
    obtain ⟨q₂, rfl⟩ := @Quotient.exists_rep _ s4 L4₂
    exact @Quotient.sound _ s4 _ _ ((hset_iff q₁ q₂).mp (@Quotient.exact _ s _ _ h))
  · intro L hL
    obtain ⟨p, rfl⟩ := @Quotient.exists_rep _ s L
    have hL' := (Finset.mem_filter.mp hL).2
    rw [hits4Quot_mk] at hL'
    obtain ⟨k, j, hj⟩ := hL'
    let b := ((S ^ k) p).2
    refine ⟨@Quotient.mk _ s4 (j, b), Finset.mem_univ _, @Quotient.sound _ s _ _ ?_⟩
    change s.r (ι (j, b)) p
    rw [chordLoopSetoid_iff]; left; refine ⟨-k, ?_⟩
    have hpk : ι (j, b) = (S ^ k) p := Prod.ext hj rfl
    rw [hpk, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]
  · intro L4 _
    obtain ⟨q, rfl⟩ := @Quotient.exists_rep _ s4 L4
    exact (hspin_eq q).symm

/-- Swapping two adjacent black chords `i` and `i + 1` in `ordB` flips `permLoopQuad ordB ordW`
by `1 : ZMod 2`. -/
theorem permLoopQuad_swap_left {α : Type*} [Fintype α] {k : ℕ} (ordB ordW : Fin (2 * k) ≃ α)
    (i : Fin (2 * k)) (hi' : i.1 + 1 < 2 * k) :
    permLoopQuad ((Equiv.swap i ⟨i.1 + 1, hi'⟩).trans ordB) ordW =
      permLoopQuad ordB ordW + 1 := by
  classical
  let i' : Fin (2 * k) := ⟨i.1 + 1, hi'⟩
  let s := Equiv.swap i i'
  let ordB' := s.trans ordB
  let bP := ordB.permCongr (adjSwap k)
  let bP' := ordB'.permCongr (adjSwap k)
  let wP := ordW.permCongr (adjSwap k)
  have hb2 : bP * bP = 1 := permCongr_adjSwap_sq ordB
  have hb2' : bP' * bP' = 1 := permCongr_adjSwap_sq ordB'
  have hw2 : wP * wP = 1 := permCongr_adjSwap_sq ordW
  have hbne : ∀ x, bP x ≠ x := fun x h ↦ adjSwap_ne_self k (ordB.symm x) <| by
    have := congrArg ordB.symm h; simpa [bP] using this
  have hwne : ∀ x, wP x ≠ x := fun x h ↦ adjSwap_ne_self k (ordW.symm x) <| by
    have := congrArg ordW.symm h; simpa [wP] using this
  let bPar : α → ZMod 2 := fun x ↦ ((ordB.symm x).1 : ZMod 2)
  let bPar' : α → ZMod 2 := fun x ↦ ((ordB'.symm x).1 : ZMod 2)
  let wPar : α → ZMod 2 := fun x ↦ ((ordW.symm x).1 : ZMod 2)
  have hbPar := permCongr_adjSwap_mod_two ordB
  have hbPar' := permCongr_adjSwap_mod_two ordB'
  have hwPar := permCongr_adjSwap_mod_two ordW
  by_cases heven : i.1 % 2 = 0
  · have ha2 : adjSwap k i' = i := by
      ext; rw [adjSwap_apply]; dsimp only [i']
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; omega
    have ha3 : adjSwap k i = i' := by
      ext; rw [adjSwap_apply, ite_eq_left_iff.mpr fun h ↦ absurd heven h]
    have hcomm : s.permCongr (adjSwap k) = adjSwap k := by
      ext j : 1; simp only [Equiv.permCongr_apply]
      by_cases hj1 : j = i
      · rw [hj1]
        have has1 : s.symm i = i' := by dsimp only [s]; rw [Equiv.symm_swap, Equiv.swap_apply_left]
        rw [has1, ha2, ha3]; dsimp only [s]; rw [Equiv.swap_apply_left]
      · by_cases hj2 : j = i'
        · rw [hj2]
          have has1 : s.symm i' = i := by
            dsimp only [s]; rw [Equiv.symm_swap, Equiv.swap_apply_right]
          rw [has1, ha3, ha2]; dsimp only [s]; rw [Equiv.swap_apply_right]
        · have has1 : s.symm j = j := by
            dsimp only [s]; rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
          have has : adjSwap k j ≠ i := fun h ↦ hj2 <| by
            have := congrArg (adjSwap k) h
            rw [← Perm.mul_apply, adjSwap_sq, Perm.one_apply] at this
            exact this.trans ha3
          have has' : adjSwap k j ≠ i' := fun h ↦ hj1 <| by
            have := congrArg (adjSwap k) h
            rw [← Perm.mul_apply, adjSwap_sq, Perm.one_apply] at this
            exact this.trans ha2
          rw [has1]; dsimp only [s]; rw [Equiv.swap_apply_of_ne_of_ne has has']
    have hb_eq : bP' = bP := by
      ext x
      change ordB (s (adjSwap k (s (ordB.symm x)))) = ordB (adjSwap k (ordB.symm x))
      have := congrArg (fun τ : Perm (Fin (2 * k)) ↦ ordB (τ (ordB.symm x))) hcomm
      simpa [s] using this
    let a := ordB i; let b := ordB i'
    have hbPa : bP a = b := by
      apply ordB.symm.injective
      simp only [bP, Equiv.permCongr_apply, ordB.symm_apply_apply, a, b, ha3]
    have hpar_diff : ∀ x, bPar' x = bPar x + (if x = a ∨ x = b then 1 else 0) := fun x ↦ by
      dsimp only [bPar', bPar, ordB', s]
      rw [Equiv.symm_trans_apply, Equiv.symm_swap]
      by_cases hxa : x = a
      · subst hxa; simp only [a, ordB.symm_apply_apply, Equiv.swap_apply_left, true_or, ↓reduceIte]
        simp [i']
      · by_cases hxb : x = b
        · subst hxb
          simp only [b, ordB.symm_apply_apply, Equiv.swap_apply_right, or_true, ↓reduceIte]
          have h : (i'.1 : ZMod 2) = (i.1 : ZMod 2) + 1 := by simp [i']
          rw [h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        · have h1 : ordB.symm x ≠ i := fun h ↦ hxa (ordB.symm.injective (by simpa [a] using h))
          have h2 : ordB.symm x ≠ i' := fun h ↦ hxb (ordB.symm.injective (by simpa [b] using h))
          simp [Equiv.swap_apply_of_ne_of_ne h1 h2, hxa, hxb]
    let S := chordLoopStep bP wP hb2 hw2
    let sB := chordLoopSetoid bP wP hb2 hw2
    let L₀ : Quotient sB := @Quotient.mk _ sB (a, true)
    have hb_in_L₀ : (@Quotient.mk _ sB (b, true)) = L₀ := by
      symm; apply @Quotient.sound _ sB
      change sB.r (a, true) (b, true)
      rw [chordLoopSetoid_iff]; right
      refine ⟨1, ?_⟩
      simp [hbPa]
    have hnot_same : ¬ S.SameCycle (a, true) (b, true) := fun h ↦ by
      have hS1 : S (a, true) = (b, false) := (chordLoopStep_true bP wP hb2 hw2 a).trans <| by
        simp [hbPa]
      have hrev : (b, true) = chordLoopRev (S (a, true)) := by rw [hS1]; simp
      rw [hrev] at h
      exact chordLoopStep_not_sameCycle_rev bP wP hb2 hw2 hbne hwne (S (a, true))
        (Perm.SameCycle.trans ⟨-1, by
          rw [zpow_neg_one, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]⟩ h)
    have hL_spin : ∀ L : Quotient sB,
        Quotient.liftOn L (chordCycleSpin bP wP hb2 hw2 bPar' wPar)
          (fun p q hpq ↦ by
            change sB.r p q at hpq; rw [chordLoopSetoid_iff] at hpq
            rcases hpq with h | h
            · exact chordCycleSpin_sameCycle bP wP hb2 hw2 bPar' wPar h
            · exact (chordCycleSpin_sameCycle bP wP hb2 hw2 bPar' wPar h).trans
                (chordCycleSpin_rev bP wP hb2 hw2 bPar' wPar
                  (by rw [← hb_eq]; exact hbPar') hwPar q)) =
        Quotient.liftOn L (chordCycleSpin bP wP hb2 hw2 bPar wPar)
          (fun p q hpq ↦ by
            change sB.r p q at hpq; rw [chordLoopSetoid_iff] at hpq
            rcases hpq with h | h
            · exact chordCycleSpin_sameCycle bP wP hb2 hw2 bPar wPar h
            · exact (chordCycleSpin_sameCycle bP wP hb2 hw2 bPar wPar h).trans
                (chordCycleSpin_rev bP wP hb2 hw2 bPar wPar hbPar hwPar q)) +
          if L = L₀ then 1 else 0 := by
      intro L; obtain ⟨p, rfl⟩ := @Quotient.exists_rep _ sB L
      by_cases hL : (@Quotient.mk _ sB p) = L₀
      · rw [hL, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        dsimp only [L₀]
        change chordCycleSpin bP wP hb2 hw2 bPar' wPar (a, true) =
          chordCycleSpin bP wP hb2 hw2 bPar wPar (a, true) + 1
        let C := Finset.univ.filter (S.SameCycle (a, true))
        rw [chordCycleSpin_eq_sum bP wP hb2 hw2 bPar' wPar (a, true) C (fun _ ↦ by simp [C, S]),
          chordCycleSpin_eq_sum bP wP hb2 hw2 bPar wPar (a, true) C (fun _ ↦ by simp [C, S])]
        simp_rw [add_assoc]; congr 1
        have hadd : (∑ q ∈ C, if q.2 then bPar' q.1 else wPar q.1) =
            (∑ q ∈ C, if q.2 then bPar q.1 else wPar q.1) +
              ∑ q ∈ C, if q = (a, true) ∨ q = (b, true) then (1 : ZMod 2) else 0 := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ⟨x, b'⟩ _ ↦ ?_
          cases b'
          · simp
          · simp [hpar_diff x]
        rw [hadd]; congr 1
        have ha_mem : (a, true) ∈ C :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Perm.SameCycle.refl S _⟩
        have hb_nmem : (b, true) ∉ C := fun h ↦ hnot_same (Finset.mem_filter.mp h).2
        have hite : (∑ q ∈ C, if q = (a, true) ∨ q = (b, true) then (1 : ZMod 2) else 0) =
            ∑ q ∈ C, if q = (a, true) then (1 : ZMod 2) else 0 := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          by_cases hqa : q = (a, true)
          · subst hqa; simp
          · have hqb : q ≠ (b, true) := fun h ↦ hb_nmem (h ▸ hq)
            simp [hqa, hqb]
        rw [hite]; simp [ha_mem]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hL), add_zero]
        change chordCycleSpin bP wP hb2 hw2 bPar' wPar p =
          chordCycleSpin bP wP hb2 hw2 bPar wPar p
        let C := Finset.univ.filter (S.SameCycle p)
        rw [chordCycleSpin_eq_sum bP wP hb2 hw2 bPar' wPar p C (fun _ ↦ by simp [C, S]),
          chordCycleSpin_eq_sum bP wP hb2 hw2 bPar wPar p C (fun _ ↦ by simp [C, S])]
        congr 1
        refine Finset.sum_congr rfl fun ⟨x, b'⟩ hq ↦ ?_
        cases b'; · rfl
        have hsc := (Finset.mem_filter.mp hq).2
        have hxa : x ≠ a := fun h ↦ hL <| Quotient.sound (by
          change sB.r p (a, true); rw [chordLoopSetoid_iff]; left
          exact hsc.trans (by subst h; exact Perm.SameCycle.refl S _))
        have hxb : x ≠ b := fun h ↦ hL <| (Quotient.sound (by
          change sB.r p (b, true); rw [chordLoopSetoid_iff]; left
          exact hsc.trans (by subst h; exact Perm.SameCycle.refl S _))).trans hb_in_L₀
        simp [hpar_diff x, hxa, hxb]
    rw [permLoopQuad_def, permLoopQuad_def]
    have hcongr_quad : chordLoopQuad bP' wP hb2' hw2 bPar' wPar hbPar' hwPar =
        chordLoopQuad bP wP hb2 hw2 bPar' wPar (by rw [← hb_eq]; exact hbPar') hwPar :=
      chordLoopQuad_congr_left hb2' hb2 hw2 bPar' wPar hbPar' _ hwPar hb_eq
    change chordLoopQuad bP' wP hb2' hw2 bPar' wPar hbPar' hwPar =
      chordLoopQuad bP wP hb2 hw2 bPar wPar hbPar hwPar + 1
    rw [hcongr_quad, chordLoopQuad_def, chordLoopQuad_def]
    dsimp only
    let _ : Finite (Quotient sB) := Quotient.finite _
    let _ := Fintype.ofFinite (Quotient sB)
    simp_rw [hL_spin]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  · have hodd : i.1 % 2 = 1 := by omega
    have hi0 : 0 < i.1 := by omega
    have hi3 : i.1 + 2 < 2 * k := by omega
    let i0 : Fin (2 * k) := ⟨i.1 - 1, by omega⟩
    let i3 : Fin (2 * k) := ⟨i.1 + 2, hi3⟩
    let f4 : Fin 4 → Fin (2 * k) := ![i0, i, i', i3]
    have hf4_inj : Function.Injective f4 := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp [f4, i0, i', i3, Fin.ext_iff] at hab ⊢ <;> omega
    let e4 : Fin 4 ↪ α := ⟨fun j ↦ ordB (f4 j), ordB.injective.comp hf4_inj⟩
    have ha0 : adjSwap k i0 = i := by
      ext; rw [adjSwap_apply]; dsimp only [i0]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : (i.1 - 1) % 2 = 0) h]; omega
    have ha1 : adjSwap k i = i0 := by
      ext; rw [adjSwap_apply, ite_eq_right_iff.mpr fun h ↦ absurd h heven]
    have ha2 : adjSwap k i' = i3 := by
      ext; rw [adjSwap_apply]; dsimp only [i']
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : (i.1 + 1) % 2 = 0) h]
    have ha3 : adjSwap k i3 = i' := by
      ext; rw [adjSwap_apply]; dsimp only [i3, i']
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; omega
    have hbP_e4 : ∀ j, bP (e4 j) = e4 (fin4POld j) := by
      have hOld : fin4POld 0 = 1 ∧ fin4POld 1 = 0 ∧ fin4POld 2 = 3 ∧ fin4POld 3 = 2 := by
        rw [fin4POld_def]; decide
      intro j
      dsimp only [e4, bP, Function.Embedding.coeFn_mk, Equiv.permCongr_apply]
      rw [ordB.symm_apply_apply]; congr 1
      refine fin4_forall (P := fun j : Fin 4 ↦ adjSwap k (f4 j) = f4 (fin4POld j))
        ?_ ?_ ?_ ?_ j <;> dsimp only [f4]
      · rw [hOld.1]; simpa [f4] using ha0
      · rw [hOld.2.1]; simpa [f4] using ha1
      · rw [hOld.2.2.1]; simpa [f4] using ha2
      · rw [hOld.2.2.2]; simpa [f4] using ha3
    have hbP'_e4 : ∀ j, bP' (e4 j) = e4 (fin4PNew j) := by
      have hNew : fin4PNew 0 = 2 ∧ fin4PNew 1 = 3 ∧ fin4PNew 2 = 0 ∧ fin4PNew 3 = 1 := by
        rw [fin4PNew_def]; decide
      have h01 : i0 ≠ i := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [i0] at this; omega
      have h02 : i0 ≠ i' := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [i0, i'] at this; omega
      have h31 : i3 ≠ i := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [i3] at this; omega
      have h32 : i3 ≠ i' := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [i3, i'] at this; omega
      intro j
      dsimp only [e4, bP', ordB', Function.Embedding.coeFn_mk]
      rw [Equiv.permCongr_apply, Equiv.symm_trans_apply, Equiv.trans_apply, Equiv.symm_swap,
        ordB.symm_apply_apply]
      congr 1
      refine fin4_forall
        (P := fun j : Fin 4 ↦ s (adjSwap k (s (f4 j))) = f4 (fin4PNew j))
        ?_ ?_ ?_ ?_ j <;> dsimp only [f4, s]
      · rw [hNew.1]; change (Equiv.swap i i') (adjSwap k ((Equiv.swap i i') i0)) = i'
        rw [Equiv.swap_apply_of_ne_of_ne h01 h02, ha0, Equiv.swap_apply_left]
      · rw [hNew.2.1]; change (Equiv.swap i i') (adjSwap k ((Equiv.swap i i') i)) = i3
        rw [Equiv.swap_apply_left, ha2, Equiv.swap_apply_of_ne_of_ne h31 h32]
      · rw [hNew.2.2.1]; change (Equiv.swap i i') (adjSwap k ((Equiv.swap i i') i')) = i0
        rw [Equiv.swap_apply_right, ha1, Equiv.swap_apply_of_ne_of_ne h01 h02]
      · rw [hNew.2.2.2]; change (Equiv.swap i i') (adjSwap k ((Equiv.swap i i') i3)) = i
        rw [Equiv.swap_apply_of_ne_of_ne h31 h32, ha3, Equiv.swap_apply_right]
    have hb_out : ∀ x, x ∉ Set.range e4 → bP x = bP' x := fun x hx ↦ by
      have hm0 : ordB.symm x ≠ i0 := fun h ↦ hx ⟨0, by simp [e4, f4, ← h]⟩
      have hm1 : ordB.symm x ≠ i := fun h ↦ hx ⟨1, by simp [e4, f4, ← h]⟩
      have hm2 : ordB.symm x ≠ i' := fun h ↦ hx ⟨2, by simp [e4, f4, ← h]⟩
      have hm3 : ordB.symm x ≠ i3 := fun h ↦ hx ⟨3, by simp [e4, f4, ← h]⟩
      have has1 : adjSwap k (ordB.symm x) ≠ i := fun h ↦ hm0 <| by
        have := congrArg (adjSwap k) h
        rw [← Perm.mul_apply, adjSwap_sq, Perm.one_apply] at this
        exact this.trans ha1
      have has2 : adjSwap k (ordB.symm x) ≠ i' := fun h ↦ hm3 <| by
        have := congrArg (adjSwap k) h
        rw [← Perm.mul_apply, adjSwap_sq, Perm.one_apply] at this
        exact this.trans ha2
      dsimp only [bP, bP', ordB', s]
      rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Equiv.symm_trans_apply,
        Equiv.trans_apply, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hm1 hm2,
        Equiv.swap_apply_of_ne_of_ne has1 has2]
    have hbPar_out : ∀ x, x ∉ Set.range e4 → bPar x = bPar' x := fun x hx ↦ by
      have hm1 : ordB.symm x ≠ i := fun h ↦ hx ⟨1, by simp [e4, f4, ← h]⟩
      have hm2 : ordB.symm x ≠ i' := fun h ↦ hx ⟨2, by simp [e4, f4, ← h]⟩
      dsimp only [bPar, bPar', ordB', s]
      rw [Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hm1 hm2]
    let S := chordLoopStep bP wP hb2 hw2
    have hret_ex : ∀ j : Fin 4, ∃ m : ℕ,
        0 < m ∧ ((S ^ m) (e4 j, false)).2 = true ∧
          ((S ^ m) (e4 j, false)).1 ∈ Set.range e4 := by
      intro j
      obtain ⟨t₁, t₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun t : Fin (Fintype.card (α × Bool) + 1) ↦ (S ^ t.1) (e4 j, false)) (by simp)
      wlog hlt : t₁ < t₂ generalizing t₁ t₂
      · exact this t₂ t₁ hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
      have hper : (S ^ (t₂.1 - t₁.1)) (e4 j, false) = (e4 j, false) := by
        apply (S ^ t₁.1).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, heq]
      have hge2 : 2 ≤ t₂.1 - t₁.1 := by
        by_contra! h
        have h1 : t₂.1 - t₁.1 = 1 := by omega
        rw [h1, pow_one] at hper
        have := congrArg Prod.snd hper; simp [S] at this
      have hprev : (S ^ (t₂.1 - t₁.1 - 1)) (e4 j, false) = S⁻¹ (e4 j, false) :=
        S.injective <| by
          rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega), hper,
            ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
      have hsinv : S⁻¹ (e4 j, false) = (bP (e4 j), true) := S.inv_eq_iff_eq.mpr <| by
        dsimp only [S]; rw [chordLoopStep_true, ← Perm.mul_apply, hb2, Perm.one_apply]
      refine ⟨t₂.1 - t₁.1 - 1, by omega, ?_, ?_⟩
      · rw [hprev, hsinv]
      · rw [hprev, hsinv, hbP_e4 j]; exact ⟨fin4POld j, rfl⟩
    let m₀ : Fin 4 → ℕ := fun j ↦ Nat.find (hret_ex j)
    have hm₀_pos : ∀ j, 0 < m₀ j := fun j ↦ (Nat.find_spec (hret_ex j)).1
    have hm₀_true : ∀ j, ((S ^ m₀ j) (e4 j, false)).2 = true :=
      fun j ↦ (Nat.find_spec (hret_ex j)).2.1
    have hm₀_mem : ∀ j, ((S ^ m₀ j) (e4 j, false)).1 ∈ Set.range e4 :=
      fun j ↦ (Nat.find_spec (hret_ex j)).2.2
    let retFun : Fin 4 → Fin 4 := fun j ↦ Classical.choose (hm₀_mem j)
    have hret_eq : ∀ j, (S ^ m₀ j) (e4 j, false) = (e4 (retFun j), true) := fun j ↦
      Prod.ext (Classical.choose_spec (hm₀_mem j)).symm (hm₀_true j)
    have htraj_out : ∀ j t, 0 < t → t < m₀ j → ((S ^ t) (e4 j, false)).1 ∉ Set.range e4 := by
      intro j t ht0 htm ⟨r, hr⟩
      cases hb : ((S ^ t) (e4 j, false)).2
      · by_cases ht1 : t = 1
        · subst ht1; simp [S] at hb
        · have ht1_mem : t - 1 < m₀ j := by omega
          have hprev : (S ^ (t - 1)) (e4 j, false) = S⁻¹ ((S ^ t) (e4 j, false)) :=
            S.injective <| by
              rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega),
                ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
          have hpair : (S ^ t) (e4 j, false) = (e4 r, false) := Prod.ext hr.symm hb
          have hsinv : S⁻¹ (e4 r, false) = (bP (e4 r), true) := S.inv_eq_iff_eq.mpr <| by
            dsimp only [S]; rw [chordLoopStep_true, ← Perm.mul_apply, hb2, Perm.one_apply]
          rw [hpair, hsinv, hbP_e4 r] at hprev
          exact Nat.find_min (hret_ex j) ht1_mem
            ⟨by omega, by rw [hprev], by rw [hprev]; exact ⟨fin4POld r, rfl⟩⟩
      · exact Nat.find_min (hret_ex j) htm ⟨ht0, hb, ⟨r, hr⟩⟩
    have hm₀_symm : ∀ j, m₀ (retFun j) = m₀ j ∧ retFun (retFun j) = j := fun j ↦ by
      have hrev := chordLoopRev_step_zpow bP wP hb2 hw2 (m₀ j : ℤ) (e4 j, false)
      rw [zpow_natCast, hret_eq j] at hrev
      simp only [chordLoopRev_apply, Bool.not_true, Bool.not_false] at hrev
      have hback : (S ^ m₀ j) (e4 (retFun j), false) = (e4 j, true) := by
        have h' := congrArg (S ^ (m₀ j : ℤ)) hrev
        change (S ^ (m₀ j : ℤ)) (e4 (retFun j), false) =
          (S ^ (m₀ j : ℤ)) ((S ^ (-(m₀ j : ℤ))) (e4 j, true)) at h'
        rw [← Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Perm.one_apply] at h'
        simpa [zpow_natCast] using h'
      have hle : m₀ (retFun j) ≤ m₀ j := Nat.find_min' (hret_ex (retFun j))
        ⟨hm₀_pos j, by rw [hback], by rw [hback]; exact ⟨j, rfl⟩⟩
      have hlt_false : ¬ m₀ (retFun j) < m₀ j := fun hlt ↦ by
        have hpos := hm₀_pos (retFun j)
        have h1 : (S ^ (m₀ (retFun j) : ℤ)) (e4 (retFun j), false) =
            chordLoopRev ((S ^ ((m₀ j - m₀ (retFun j) : ℕ) : ℤ)) (e4 j, false)) := by
          have h' := congrArg (S ^ (m₀ (retFun j) : ℤ)) hrev
          dsimp only [S] at h' ⊢
          rw [h', ← Perm.mul_apply, ← zpow_add,
            chordLoopRev_step_zpow bP wP hb2 hw2 ((m₀ j - m₀ (retFun j) : ℕ) : ℤ) (e4 j, false)]
          simp only [chordLoopRev_apply, Bool.not_false]
          congr 2; omega
        simp only [zpow_natCast, hret_eq (retFun j), chordLoopRev_apply] at h1
        exact htraj_out j (m₀ j - m₀ (retFun j)) (by omega) (by omega)
          ⟨retFun (retFun j), congrArg Prod.fst h1⟩
      have heq : m₀ (retFun j) = m₀ j := Nat.le_antisymm hle (not_lt.mp hlt_false)
      refine ⟨heq, e4.injective ?_⟩
      have h2 := hret_eq (retFun j); rw [heq, hback] at h2
      exact (congrArg Prod.fst h2).symm
    have hret_invol : ∀ j, retFun (retFun j) = j := fun j ↦ (hm₀_symm j).2
    have hret_ne : ∀ j, retFun j ≠ j := fun j hj ↦ by
      have h : (chordLoopStep bP wP hb2 hw2 ^ m₀ j) (e4 j, false) = chordLoopRev (e4 j, false) := by
        simpa [S, hj] using hret_eq j
      exact chordLoopStep_natPow_ne_rev bP wP hb2 hw2 hbne hwne (m₀ j) (e4 j, false) h
    let ret : Perm (Fin 4) := ⟨retFun, retFun, hret_invol, hret_invol⟩
    have hret_sq : ret * ret = 1 := by ext j : 1; exact hret_invol j
    let traj : Fin 4 → ℕ → α × Bool := fun j t ↦ (S ^ t) (e4 j, false)
    let seg : Fin 4 → ZMod 2 := fun j ↦
      ∑ t ∈ Finset.range (m₀ j), if (traj j t).2 then bPar (traj j t).1 else wPar (traj j t).1
    have hm₀_odd : ∀ j, (m₀ j : ZMod 2) = 1 := fun j ↦ by
      rcases Nat.even_or_odd (m₀ j) with ⟨r, hr⟩ | ⟨r, hr⟩
      · have h2 : (S ^ m₀ j) (e4 j, false) = (((bP * wP) ^ r) (e4 j), false) := by
          rw [hr, ← two_mul]; exact chordLoopStep_pow_even_false bP wP hb2 hw2 r (e4 j)
        rw [hret_eq j] at h2; cases congrArg Prod.snd h2
      · rw [hr]; push_cast; simp [zmod2_two_eq_zero]
    have hseg_par : ∀ j, seg (ret j) = seg j + 1 := fun j ↦ by
      have hret_fun : ret j = retFun j := rfl
      dsimp only [seg]
      rw [hret_fun, (hm₀_symm j).1]
      have hrev := chordLoopRev_step_zpow bP wP hb2 hw2 (m₀ j : ℤ) (e4 j, false)
      rw [zpow_natCast, hret_eq j] at hrev
      simp only [chordLoopRev_apply, Bool.not_true, Bool.not_false] at hrev
      let g : ℕ → ZMod 2 := fun t ↦ if (traj j t).2 then bPar (traj j t).1 else wPar (traj j t).1
      have hterm : ∀ t ∈ Finset.range (m₀ j),
          (if (traj (retFun j) t).2 then bPar (traj (retFun j) t).1
            else wPar (traj (retFun j) t).1) = g (m₀ j - 1 - t) + 1 := fun t ht ↦ by
        have hlt : t < m₀ j := Finset.mem_range.mp ht
        have hstep_rev : traj (retFun j) t = chordLoopRev (S (traj j (m₀ j - 1 - t))) := by
          have hrev_t := chordLoopRev_step_zpow bP wP hb2 hw2 ((m₀ j - t : ℕ) : ℤ) (e4 j, false)
          have h1 : (S ^ (t : ℤ)) (e4 (retFun j), false) =
              (S ^ ((t : ℤ) + -(m₀ j : ℤ))) (e4 j, true) := by
            have h' := congrArg (S ^ (t : ℤ)) hrev
            change (S ^ (t : ℤ)) (e4 (retFun j), false) =
              (S ^ (t : ℤ)) ((S ^ (-(m₀ j : ℤ))) (e4 j, true)) at h'
            rwa [← Perm.mul_apply, ← zpow_add] at h'
          have h2 : chordLoopRev (S (traj j (m₀ j - 1 - t))) =
              (S ^ ((t : ℤ) + -(m₀ j : ℤ))) (e4 j, true) := by
            dsimp only [traj]
            rw [show S ((S ^ (m₀ j - 1 - t)) (e4 j, false)) =
              (S * S ^ (m₀ j - 1 - t)) (e4 j, false) from rfl,
              ← pow_succ', show m₀ j - 1 - t + 1 = m₀ j - t by omega, ← zpow_natCast, hrev_t]
            simp only [chordLoopRev_apply, Bool.not_false]
            congr 2; omega
          change (S ^ (t : ℤ)) (e4 (retFun j), false) = _
          rw [h1, h2]
        rw [hstep_rev]
        exact chordLoopStep_parity_rev_step bP wP hb2 hw2 bPar wPar hbPar hwPar
          (traj j (m₀ j - 1 - t))
      have hrefl : ∑ t ∈ Finset.range (m₀ j), g (m₀ j - 1 - t) = ∑ t ∈ Finset.range (m₀ j), g t :=
        Finset.sum_bij (fun t _ ↦ m₀ j - 1 - t)
          (fun _ ht ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega))
          (fun a ha b hb h ↦ by
            have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb; omega)
          (fun b hb ↦ ⟨m₀ j - 1 - b, Finset.mem_range.mpr (by
            have := Finset.mem_range.mp hb; omega), by
            have := Finset.mem_range.mp hb; omega⟩)
          (fun _ _ ↦ rfl)
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, hm₀_odd j, hrefl]
    have htraj_step : ∀ j t, t < m₀ j → S (traj j t) = traj j (t + 1) := fun j t _ ↦ by
      dsimp only [traj]; rw [pow_succ', Perm.mul_apply]
    have htraj_step' : ∀ j t, t < m₀ j →
        chordLoopStep bP' wP hb2' hw2 (traj j t) = traj j (t + 1) := fun j t ht ↦ by
      rw [← htraj_step j t ht]
      rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht0
      · dsimp only [traj, S]
        rw [pow_zero, Perm.one_apply, chordLoopStep_false, chordLoopStep_false]
      · have hnot : (traj j t).1 ∉ Set.range e4 := htraj_out j t ht0 ht
        rcases hq : traj j t with ⟨x, b⟩; cases b
        · dsimp only [S]; rw [chordLoopStep_false, chordLoopStep_false]
        · dsimp only [S]; rw [chordLoopStep_true, chordLoopStep_true]
          have hq' : (traj j t).1 = x := by rw [hq]
          rw [hb_out x (hq' ▸ hnot)]
    have hseg_eq' : ∀ j, seg j = ∑ t ∈ Finset.range (m₀ j),
        if (traj j t).2 then bPar' (traj j t).1 else wPar (traj j t).1 := fun j ↦ by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hlt : t < m₀ j := Finset.mem_range.mp ht
      rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht0
      · dsimp only [traj]; simp
      · have hnot : (traj j t).1 ∉ Set.range e4 := htraj_out j t ht0 hlt
        rcases hq : traj j t with ⟨x, b⟩; cases b
        · rfl
        · have hq' : (traj j t).1 = x := by rw [hq]
          simp [hbPar_out x (hq' ▸ hnot)]
    have hi0_mod : (i0.1 : ZMod 2) = 0 := zmod2_natCast_eq_of_mod (by dsimp [i0]; omega)
    have hi_mod : (i.1 : ZMod 2) = 1 := zmod2_natCast_eq_of_mod hodd
    have hi'_mod : (i'.1 : ZMod 2) = 0 := zmod2_natCast_eq_of_mod (by dsimp [i']; omega)
    have hi3_mod : (i3.1 : ZMod 2) = 1 := zmod2_natCast_eq_of_mod (by dsimp [i3]; omega)
    have hbPar_old : ∀ j, bPar (e4 j) = fin4BParOld j := fun j ↦ by
      dsimp only [bPar, e4, Function.Embedding.coeFn_mk]
      rw [ordB.symm_apply_apply, fin4BParOld_def]
      refine fin4_forall (P := fun j : Fin 4 ↦ ((f4 j).1 : ZMod 2) = (j.1 : ZMod 2))
        ?_ ?_ ?_ ?_ j <;> dsimp only [f4]
      · change (i0.1 : ZMod 2) = _; rw [hi0_mod]; decide
      · change (i.1 : ZMod 2) = _; rw [hi_mod]; decide
      · change (i'.1 : ZMod 2) = _; rw [hi'_mod]; decide
      · change (i3.1 : ZMod 2) = _; rw [hi3_mod]; decide
    have hbPar_new : ∀ j, bPar' (e4 j) = fin4BParNew j := fun j ↦ by
      have h01 : i0 ≠ i := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [i0] at this; omega
      have h02 : i0 ≠ i' := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [i0, i'] at this; omega
      have h31 : i3 ≠ i := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [i3] at this; omega
      have h32 : i3 ≠ i' := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [i3, i'] at this; omega
      dsimp only [bPar', ordB', e4, Function.Embedding.coeFn_mk]
      rw [Equiv.symm_trans_apply, Equiv.symm_swap, ordB.symm_apply_apply, fin4BParNew_def]
      refine fin4_forall
        (P := fun j : Fin 4 ↦
          ((Equiv.swap i i' (f4 j)).1 : ZMod 2) = if j.1 < 2 then 0 else 1)
        ?_ ?_ ?_ ?_ j <;> dsimp only [s, f4]
      · change ((Equiv.swap i i' i0).1 : ZMod 2) = _
        rw [Equiv.swap_apply_of_ne_of_ne h01 h02, hi0_mod]; decide
      · change ((Equiv.swap i i' i).1 : ZMod 2) = _
        rw [Equiv.swap_apply_left, hi'_mod]; decide
      · change ((Equiv.swap i i' i').1 : ZMod 2) = _
        rw [Equiv.swap_apply_right, hi_mod]; decide
      · change ((Equiv.swap i i' i3).1 : ZMod 2) = _
        rw [Equiv.swap_apply_of_ne_of_ne h31 h32, hi3_mod]; decide
    have hcongr_fin4_old :
        chordLoopQuad fin4POld ret fin4POld_sq hret_sq (fun j ↦ bPar (e4 j)) seg
          (fun j ↦ by rw [← hbP_e4 j]; exact hbPar (e4 j)) hseg_par =
        chordLoopQuad fin4POld ret fin4POld_sq hret_sq fin4BParOld seg
          fin4BParOld_flip hseg_par :=
      chordLoopQuad_congr_bPar fin4POld ret fin4POld_sq hret_sq _ _ hseg_par (funext hbPar_old)
    have hcongr_fin4_new :
        chordLoopQuad fin4PNew ret fin4PNew_sq hret_sq (fun j ↦ bPar' (e4 j)) seg
          (fun j ↦ by rw [← hbP'_e4 j]; exact hbPar' (e4 j)) hseg_par =
        chordLoopQuad fin4PNew ret fin4PNew_sq hret_sq fin4BParNew seg
          fin4BParNew_flip hseg_par :=
      chordLoopQuad_congr_bPar fin4PNew ret fin4PNew_sq hret_sq _ _ hseg_par (funext hbPar_new)
    have hsplit_old := chordLoopQuad_split_fin4 e4 bP wP hb2 hw2 bPar wPar hbPar hwPar
      fin4POld ret fin4POld_sq hret_sq hbP_e4 m₀ traj seg hm₀_pos (fun _ ↦ rfl) hseg_par
      (fun _ ↦ rfl) htraj_step hret_eq htraj_out
    have hsplit_new := chordLoopQuad_split_fin4 e4 bP' wP hb2' hw2 bPar' wPar hbPar' hwPar
      fin4PNew ret fin4PNew_sq hret_sq hbP'_e4 m₀ traj seg hm₀_pos hseg_eq' hseg_par
      (fun _ ↦ rfl) htraj_step' hret_eq htraj_out
    have hout := outsideLoopQuadSum_eq_of_outside e4 bP bP' wP hb2 hb2' hw2 bPar bPar' wPar
      hbPar hbPar' hwPar hb_out hbPar_out
    have hfin4 := chordLoopQuad_fin4_swap ret hret_sq hret_ne seg hseg_par
    rw [permLoopQuad_def, permLoopQuad_def]
    change chordLoopQuad bP' wP hb2' hw2 bPar' wPar hbPar' hwPar =
      chordLoopQuad bP wP hb2 hw2 bPar wPar hbPar hwPar + 1
    rw [hsplit_new, hsplit_old, ← hout, hcongr_fin4_new, hcongr_fin4_old, hfin4]
    ring

private def invSet {n : ℕ} (σ : Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1

private lemma perm_eq_one_of_invSet_empty {n : ℕ} (σ : Perm (Fin n)) (h : invSet σ = ∅) :
    σ = 1 := by
  have hmono : StrictMono σ := fun a b hab ↦ by
    have hnot : (a, b) ∉ invSet σ := h ▸ Finset.notMem_empty _
    simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnot
    exact lt_of_le_of_ne (hnot hab) (σ.injective.ne hab.ne)
  ext i
  have hIm : Finset.Iio (σ i) = (Finset.Iio i).image σ := by
    ext y; simp only [Finset.mem_Iio, Finset.mem_image]
    constructor
    · intro hy
      refine ⟨σ⁻¹ y, ?_, σ.apply_symm_apply y⟩
      by_contra hge
      rw [not_lt] at hge
      have := hmono.monotone hge
      rw [Equiv.Perm.inv_def, σ.apply_symm_apply] at this
      exact not_le_of_gt hy this
    · rintro ⟨x, hx, rfl⟩; exact hmono hx
  have hcard := congrArg Finset.card hIm
  rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Iio, Fin.card_Iio] at hcard
  exact hcard

private lemma exists_adj_inv_of_invSet_nonempty {n : ℕ} (σ : Perm (Fin n))
    (hne : (invSet σ).Nonempty) :
    ∃ (i : Fin n) (hi' : i.1 + 1 < n), σ ⟨i.1 + 1, hi'⟩ < σ i := by
  by_contra hno
  push Not at hno
  have hstep : ∀ d (a : Fin n) (had : a.1 + d < n), σ a ≤ σ ⟨a.1 + d, had⟩ := by
    intro d; induction d with
    | zero => intro a _; exact le_rfl
    | succ d ih =>
      intro a had
      have had' : a.1 + d < n := by omega
      exact (ih a had').trans (hno ⟨a.1 + d, had'⟩ had)
  obtain ⟨⟨a, b⟩, hp⟩ := hne
  simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hab : a.1 < b.1 := hp.1
  have hle := hstep (b.1 - a.1) a (by omega)
  have hsub : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin n) = b := by ext; dsimp; omega
  rw [hsub] at hle
  exact not_le_of_gt hp.2 hle

/-- Main combinatorial loop-system identity: for any two chord orderings
`ordB, ordW : Fin (2 * k) ≃ α`, `permLoopQuad ordB ordW = permSignZ2 (ordB.trans ordW.symm)`. -/
theorem permLoopQuad_eq_permSignZ2 {α : Type*} [Fintype α] {k : ℕ}
    (ordB ordW : Fin (2 * k) ≃ α) :
    permLoopQuad ordB ordW = permSignZ2 (ordB.trans ordW.symm) := by
  suffices h : ∀ m (ordB : Fin (2 * k) ≃ α),
      (invSet (ordB.trans ordW.symm)).card ≤ m →
      permLoopQuad ordB ordW = permSignZ2 (ordB.trans ordW.symm) from
    h _ ordB le_rfl
  intro m; induction m with
  | zero =>
    intro ordB hm
    have h0 : invSet (ordB.trans ordW.symm) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
    have hid : ordB.trans ordW.symm = 1 := perm_eq_one_of_invSet_empty _ h0
    have heq : ordB = ordW := Equiv.ext fun x ↦ ordW.symm.injective <| by
      simpa using Equiv.congr_fun hid x
    subst heq
    rw [permLoopQuad_self,
      show ordB.trans ordB.symm = (1 : Perm (Fin (2 * k))) from Equiv.self_trans_symm ordB,
      permSignZ2_one]
  | succ m ih =>
    intro ordB hm
    by_cases hempty : invSet (ordB.trans ordW.symm) = ∅
    · have hid : ordB.trans ordW.symm = 1 := perm_eq_one_of_invSet_empty _ hempty
      have heq : ordB = ordW := Equiv.ext fun x ↦ ordW.symm.injective <| by
        simpa using Equiv.congr_fun hid x
      subst heq
      rw [permLoopQuad_self,
        show ordB.trans ordB.symm = (1 : Perm (Fin (2 * k))) from Equiv.self_trans_symm ordB,
        permSignZ2_one]
    · obtain ⟨i, hi', hinv⟩ := exists_adj_inv_of_invSet_nonempty _
        (Finset.nonempty_iff_ne_empty.mpr hempty)
      let i' : Fin (2 * k) := ⟨i.1 + 1, hi'⟩
      let s := Equiv.swap i i'
      let ordB' := s.trans ordB
      let σ := ordB.trans ordW.symm
      let σ' := ordB'.trans ordW.symm
      have hii' : i < i' := by simp [Fin.lt_def, i']
      have hne_ii' : i ≠ i' := hii'.ne
      have hs_sq : ∀ x, s (s x) = x := fun x ↦ by dsimp [s]; simp
      have hσ' : ∀ x, σ' x = σ (s x) := fun _ ↦ rfl
      have hs_lt : ∀ p : Fin (2 * k) × Fin (2 * k),
          p.1 < p.2 → p ≠ (i, i') → s p.1 < s p.2 := by
        rintro ⟨a, b⟩ hab hne
        change (s a).1 < (s b).1
        simp only [s, Equiv.swap_apply_def]
        by_cases ha1 : a = i <;> by_cases ha2 : a = i' <;>
          by_cases hb1 : b = i <;> by_cases hb2 : b = i' <;>
          simp only [Fin.lt_def, Fin.ext_iff, i'] at hab ha1 ha2 hb1 hb2 ⊢ <;>
          split_ifs <;> (try dsimp only at *) <;> (try omega)
        · exact absurd (Prod.ext (Fin.ext ha1) (Fin.ext hb2)) hne
      have hcard_lt : (invSet σ').card < (invSet σ).card := by
        have hmem : (i, i') ∈ invSet σ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hii', hinv⟩
        have hbij : (invSet σ').card = ((invSet σ).erase (i, i')).card := by
          refine Finset.card_bij (fun p _ ↦ (s p.1, s p.2)) ?_ ?_ ?_
          · rintro ⟨a, b⟩ hp
            simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            have hne : (a, b) ≠ (i, i') := by
              intro heq; cases heq
              simp only [hσ', s, Equiv.swap_apply_left, Equiv.swap_apply_right] at hp
              exact absurd hp.2 (lt_asymm hinv)
            refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_lt (a, b) hp.1 hne, ?_⟩⟩
            · injection heq with h1 h2
              have ha : a = i' := by rw [← hs_sq a, h1]; dsimp [s]; simp
              have hb : b = i := by rw [← hs_sq b, h2]; dsimp [s]; simp
              exact absurd hp.1 (not_lt.mpr (by rw [ha, hb]; exact hii'.le))
            · simpa [hσ'] using hp.2
          · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
            injection h with h1 h2
            exact Prod.ext (s.injective h1) (s.injective h2)
          · rintro ⟨a, b⟩ hp
            obtain ⟨hne, hp'⟩ := Finset.mem_erase.mp hp
            simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
            refine ⟨(s a, s b), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hs_lt (a, b) hp'.1 hne, ?_⟩, Prod.ext (hs_sq a) (hs_sq b)⟩
            simpa [hσ', hs_sq] using hp'.2
        rw [hbij, Finset.card_erase_of_mem hmem]
        exact Nat.pred_lt (Finset.card_pos.mpr ⟨(i, i'), hmem⟩).ne'
      have hih := ih ordB' (Nat.le_of_lt_succ (lt_of_lt_of_le hcard_lt hm))
      have hswap := permLoopQuad_swap_left ordB ordW i hi'
      have hsign : permSignZ2 σ' = permSignZ2 σ + 1 := by
        have hmul : σ' = σ * s := by ext x; rfl
        rw [hmul, permSignZ2_mul, permSignZ2_swap hne_ii']
      change permLoopQuad ordB' ordW = permSignZ2 σ' at hih
      change permLoopQuad ordB' ordW = permLoopQuad ordB ordW + 1 at hswap
      rw [hswap, hsign] at hih
      exact add_right_cancel hih

end ChordPairingSwap

end Papers.arxiv_2408_12066
