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

import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Basic

/-!
# Abstract Chord-Pairing Loop Systems and `Fin 4` Base Cases

Develops the abstract combinatorial loop-system quadratic form `chordLoopQuad` and `permLoopQuad`
for consecutive chord pairings `ordB, ordW : Fin (2 * k) ≃ α`, together with the `Fin 4`
adjacent-swap computation `chordLoopQuad_fin4_swap` used in `ChordPairingSwap`.

## Main declarations

- `Papers.arxiv_2408_12066.permSignZ2`,
  `Papers.arxiv_2408_12066.permSignZ2_eq_card_inversions`
- `Papers.arxiv_2408_12066.adjSwap`, `Papers.arxiv_2408_12066.chordLoopStep`,
  `Papers.arxiv_2408_12066.chordLoopSetoid`, `Papers.arxiv_2408_12066.chordCycleSpin`,
  `Papers.arxiv_2408_12066.chordLoopQuad`
- `Papers.arxiv_2408_12066.permLoopQuad`, `Papers.arxiv_2408_12066.permLoopQuad_self`,
  `Papers.arxiv_2408_12066.chordLoopQuad_fin4_swap`

## Source correspondence

- `main.tex`, `arXiv:2408.12066v1`, Sections III–IV (combinatorial
  loop parity model for Lemma `\label{lem:grassmann_equals_winding}` and
  `\label{lem:resolving_intersection}`).
-/

public section

namespace Papers.arxiv_2408_12066

open Equiv Equiv.Perm
open scoped BigOperators

section ChordPairing

/-- Mod-2 parity (`0` for even, `1` for odd) of a permutation `σ : Perm α`. -/
def permSignZ2 {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) : ZMod 2 :=
  if σ.sign = 1 then 0 else 1

theorem permSignZ2_def {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    permSignZ2 σ = if σ.sign = 1 then 0 else 1 := by rfl

@[simp] theorem permSignZ2_one {α : Type*} [Fintype α] [DecidableEq α] :
    permSignZ2 (1 : Perm α) = 0 := by simp [permSignZ2]

@[simp] theorem permSignZ2_mul {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Perm α) :
    permSignZ2 (σ * τ) = permSignZ2 σ + permSignZ2 τ := by
  simp only [permSignZ2, Equiv.Perm.sign_mul]
  rcases Int.units_eq_one_or σ.sign with h1 | h1 <;>
    rcases Int.units_eq_one_or τ.sign with h2 | h2 <;>
    rw [h1, h2] <;> decide

@[simp] theorem permSignZ2_inv {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    permSignZ2 σ⁻¹ = permSignZ2 σ := by simp [permSignZ2]

@[simp] theorem permSignZ2_swap {α : Type*} [Fintype α] [DecidableEq α] {x y : α} (hxy : x ≠ y) :
    permSignZ2 (Equiv.swap x y) = 1 := by
  simp [permSignZ2, Equiv.Perm.sign_swap hxy]

@[simp] theorem permSignZ2_permCongr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (σ : Perm α) :
    permSignZ2 (e.permCongr σ) = permSignZ2 σ := by simp [permSignZ2]

/-- `permSignZ2` on `Perm (Fin n)` equals the mod-2 inversion count. -/
theorem permSignZ2_eq_card_inversions {n : ℕ} (σ : Perm (Fin n)) :
    permSignZ2 σ =
      ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card : ZMod 2) := by
  have hprod : (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      if σ p.2 < σ p.1 then (-1 : ℤˣ) else 1) = σ.sign := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi, Finset.prod_sigma']; symm
    refine Finset.prod_bij (fun x _ ↦ (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; cases h; rfl
    · intro p hp
      exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_Ioi.mpr (Finset.mem_filter.mp hp).2⟩, rfl⟩
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hx
      rcases lt_or_gt_of_ne (σ.injective.ne hx.ne) with hlt | hgt
      · simp [hlt, asymm hlt]
      · simp [hgt, asymm hgt]
  have hpow : σ.sign = (-1 : ℤˣ) ^
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card := by
    rw [← hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
      Finset.filter_filter]
  rw [permSignZ2, hpow]
  set c := (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card
  have h2 : (2 : ZMod 2) = 0 := by decide
  rcases Nat.even_or_odd c with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hev : Even c := ⟨m, hm⟩
    rw [hev.neg_one_pow, hm, ← two_mul]; push_cast; simp [h2]
  · have hod : Odd c := ⟨m, hm⟩
    rw [hod.neg_one_pow, hm]; push_cast; simp [h2]

private def adjSwapFun (k : ℕ) (i : Fin (2 * k)) : Fin (2 * k) :=
  if h : i.1 % 2 = 0 then ⟨i.1 + 1, by obtain ⟨v, hv⟩ := i; dsimp at h ⊢; omega⟩
  else ⟨i.1 - 1, by obtain ⟨v, hv⟩ := i; dsimp at h ⊢; omega⟩

private lemma adjSwapFun_val (k : ℕ) (i : Fin (2 * k)) :
    (adjSwapFun k i).1 = if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1 := by
  unfold adjSwapFun; split_ifs <;> rfl

private lemma adjSwapFun_invol (k : ℕ) (i : Fin (2 * k)) : adjSwapFun k (adjSwapFun k i) = i := by
  ext; simp only [adjSwapFun_val]; split_ifs <;> omega

/-- Consecutive pairing involution `(0 ↔ 1)(2 ↔ 3) ⋯ (2k-2 ↔ 2k-1)` on `Fin (2 * k)`. -/
def adjSwap (k : ℕ) : Perm (Fin (2 * k)) :=
  ⟨adjSwapFun k, adjSwapFun k, adjSwapFun_invol k, adjSwapFun_invol k⟩

theorem adjSwap_apply (k : ℕ) (i : Fin (2 * k)) :
    (adjSwap k i).1 = if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1 := by
  change (adjSwapFun k i).1 = _; unfold adjSwapFun; split_ifs <;> rfl

theorem adjSwap_sq (k : ℕ) : adjSwap k * adjSwap k = 1 := by
  ext i; simp only [Perm.mul_apply, Perm.one_apply, adjSwap_apply]; split_ifs <;> omega

theorem adjSwap_ne_self (k : ℕ) (i : Fin (2 * k)) : adjSwap k i ≠ i := by
  intro h; have h1 := congrArg Fin.val h; rw [adjSwap_apply] at h1; split_ifs at h1 <;> omega

theorem adjSwap_mod_two (k : ℕ) (i : Fin (2 * k)) :
    ((adjSwap k i).1 : ZMod 2) = (i.1 : ZMod 2) + 1 := by
  rw [adjSwap_apply]; split_ifs with h
  · push_cast; rfl
  · have hi : i.1 - 1 + 2 = i.1 + 1 := by omega
    have hcast : ((i.1 - 1 + 2 : ℕ) : ZMod 2) = ((i.1 + 1 : ℕ) : ZMod 2) := congrArg Nat.cast hi
    push_cast at hcast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, add_zero] at hcast; exact hcast

private lemma invol_prod_odd_word_ne_self {α : Type*} (b w : Perm α)
    (hb2 : b * b = 1) (hw2 : w * w = 1) (hbne : ∀ x, b x ≠ x) (hwne : ∀ x, w x ≠ x) :
    ∀ (r : ℕ) (x : α), (w * (b * w) ^ r) x ≠ x := by
  have hb_inv : b⁻¹ = b := (eq_inv_of_mul_eq_one_left hb2).symm
  have hw_inv : w⁻¹ = w := (eq_inv_of_mul_eq_one_left hw2).symm
  have hbw_inv : ∀ m : ℕ, ((b * w) ^ m)⁻¹ = (w * b) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, _root_.mul_inv_rev, ih, _root_.mul_inv_rev, hb_inv, hw_inv, ← pow_succ']
  have hconj : ∀ m : ℕ, (w * b) ^ m * w = w * (b * w) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc (w * b), ih, mul_assoc w b, ← mul_assoc b w, ← pow_succ']
  intro r x h
  rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have heq : ((w * b) ^ m * w * (b * w) ^ m) x = x := by
      simpa only [pow_add, mul_assoc, hconj m] using h
    have h1 := congrArg (fun y ↦ ((w * b) ^ m)⁻¹ y) heq
    rw [← Perm.mul_apply, ← mul_assoc ((w * b) ^ m)⁻¹, ← mul_assoc ((w * b) ^ m)⁻¹,
      inv_mul_cancel, one_mul, Perm.mul_apply,
      show ((w * b) ^ m)⁻¹ = (b * w) ^ m by rw [← hbw_inv m, inv_inv]] at h1
    exact hwne _ h1
  · have heq : ((w * b) ^ m * w * b * w * (b * w) ^ m) x = x := by
      calc ((w * b) ^ m * w * b * w * (b * w) ^ m) x
          = ((((w * b) ^ m * w) * (b * w)) * (b * w) ^ m) x := by simp only [mul_assoc]
        _ = (w * ((b * w) ^ m * ((b * w) * (b * w) ^ m))) x := by
            rw [hconj m, mul_assoc (w * (b * w) ^ m), mul_assoc w]
        _ = (w * (b * w) ^ (2 * m + 1)) x := by
            rw [← pow_succ' (b * w) m, ← pow_add, show m + (m + 1) = 2 * m + 1 by omega]
        _ = x := h
    have h1 := congrArg (fun y ↦ (w * (b * w) ^ m) y) heq
    rw [← Perm.mul_apply] at h1
    have hc : w * (b * w) ^ m * ((w * b) ^ m * w * b * w * (b * w) ^ m) =
        b * (w * (b * w) ^ m) := by
      have : (b * w) ^ m * (w * b) ^ m = 1 := by rw [← hbw_inv m, mul_inv_cancel]
      calc
        w * (b * w) ^ m * ((w * b) ^ m * w * b * w * (b * w) ^ m)
          = w * ((b * w) ^ m * (w * b) ^ m) * w * b * w * (b * w) ^ m := by simp only [mul_assoc]
        _ = (w * w) * b * w * (b * w) ^ m := by rw [this, mul_one]
        _ = b * (w * (b * w) ^ m) := by rw [hw2, one_mul]; simp only [mul_assoc]
    rw [hc, Perm.mul_apply] at h1
    exact hbne _ h1

/-- Directed step permutation on `α × Bool` induced by fixed-point-free involutions `bPartner`
and `wPartner`: `(x, false) ↦ (wPartner x, true)` and `(x, true) ↦ (bPartner x, false)`. -/
def chordLoopStep {α : Type*} (bPartner wPartner : Perm α)
    (hb2 : bPartner * bPartner = 1) (hw2 : wPartner * wPartner = 1) : Perm (α × Bool) where
  toFun p := if p.2 then (bPartner p.1, false) else (wPartner p.1, true)
  invFun p := if p.2 then (wPartner p.1, false) else (bPartner p.1, true)
  left_inv p := by
    have hb : ∀ x, bPartner (bPartner x) = x := fun x ↦ by
      rw [← Perm.mul_apply, hb2, Perm.one_apply]
    have hw : ∀ x, wPartner (wPartner x) = x := fun x ↦ by
      rw [← Perm.mul_apply, hw2, Perm.one_apply]
    rcases p with ⟨x, b⟩; cases b <;> simp [hb, hw]
  right_inv p := by
    have hb : ∀ x, bPartner (bPartner x) = x := fun x ↦ by
      rw [← Perm.mul_apply, hb2, Perm.one_apply]
    have hw : ∀ x, wPartner (wPartner x) = x := fun x ↦ by
      rw [← Perm.mul_apply, hw2, Perm.one_apply]
    rcases p with ⟨x, b⟩; cases b <;> simp [hb, hw]

@[simp] theorem chordLoopStep_false {α : Type*} (bPartner wPartner : Perm α)
    (hb2 : bPartner * bPartner = 1) (hw2 : wPartner * wPartner = 1) (x : α) :
    chordLoopStep bPartner wPartner hb2 hw2 (x, false) = (wPartner x, true) := by
  unfold chordLoopStep; rfl

@[simp] theorem chordLoopStep_true {α : Type*} (bPartner wPartner : Perm α)
    (hb2 : bPartner * bPartner = 1) (hw2 : wPartner * wPartner = 1) (x : α) :
    chordLoopStep bPartner wPartner hb2 hw2 (x, true) = (bPartner x, false) := by
  unfold chordLoopStep; rfl

/-- Orientation-reversal involution `(x, b) ↦ (x, !b)` on `α × Bool`. -/
def chordLoopRev {α : Type*} : Perm (α × Bool) where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv | ⟨_, b⟩ => by cases b <;> rfl
  right_inv | ⟨_, b⟩ => by cases b <;> rfl

@[simp] theorem chordLoopRev_apply {α : Type*} (p : α × Bool) :
    chordLoopRev p = (p.1, !p.2) := by unfold chordLoopRev; rfl

theorem chordLoopRev_sq {α : Type*} :
    (chordLoopRev (α := α)) * (chordLoopRev (α := α)) = 1 := by
  ext p : 1; simp [Perm.mul_apply]

theorem chordLoopRev_conj_step {α : Type*} (bPartner wPartner : Perm α)
    (hb2 : bPartner * bPartner = 1) (hw2 : wPartner * wPartner = 1) :
    chordLoopRev * chordLoopStep bPartner wPartner hb2 hw2 * chordLoopRev =
      (chordLoopStep bPartner wPartner hb2 hw2)⁻¹ := by
  have hb : ∀ x, bPartner (bPartner x) = x := fun x ↦ by
    rw [← Perm.mul_apply, hb2, Perm.one_apply]
  have hw : ∀ x, wPartner (wPartner x) = x := fun x ↦ by
    rw [← Perm.mul_apply, hw2, Perm.one_apply]
  ext p : 1; symm; rw [Perm.inv_eq_iff_eq, Perm.mul_apply, Perm.mul_apply]
  rcases p with ⟨x, b⟩; cases b <;> simp [hb, hw]

theorem chordLoopStep_pow_even_false {α : Type*} (bPartner wPartner : Perm α)
    (hb2 : bPartner * bPartner = 1) (hw2 : wPartner * wPartner = 1) (r : ℕ) (x : α) :
    ((chordLoopStep bPartner wPartner hb2 hw2) ^ (2 * r)) (x, false) =
      (((bPartner * wPartner) ^ r) x, false) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 1 + 1 + 2 * r by ring, pow_add, pow_add, pow_one, Perm.mul_apply,
      Perm.mul_apply, ih, chordLoopStep_false, chordLoopStep_true, pow_succ', Perm.mul_apply]
    simp only [Perm.mul_apply]

theorem chordLoopStep_pow_odd_false {α : Type*} (bPartner wPartner : Perm α)
    (hb2 : bPartner * bPartner = 1) (hw2 : wPartner * wPartner = 1) (r : ℕ) (x : α) :
    ((chordLoopStep bPartner wPartner hb2 hw2) ^ (2 * r + 1)) (x, false) =
      ((wPartner * (bPartner * wPartner) ^ r) x, true) := by
  rw [add_comm (2 * r) 1, pow_add, pow_one, Perm.mul_apply, chordLoopStep_pow_even_false,
    chordLoopStep_false, Perm.mul_apply]

theorem chordLoopStep_pow_even_true {α : Type*} (bPartner wPartner : Perm α)
    (hb2 : bPartner * bPartner = 1) (hw2 : wPartner * wPartner = 1) (r : ℕ) (x : α) :
    ((chordLoopStep bPartner wPartner hb2 hw2) ^ (2 * r)) (x, true) =
      (((wPartner * bPartner) ^ r) x, true) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 1 + 1 + 2 * r by ring, pow_add, pow_add, pow_one, Perm.mul_apply,
      Perm.mul_apply, ih, chordLoopStep_true, chordLoopStep_false, pow_succ', Perm.mul_apply]
    simp only [Perm.mul_apply]

theorem chordLoopStep_pow_odd_true {α : Type*} (bPartner wPartner : Perm α)
    (hb2 : bPartner * bPartner = 1) (hw2 : wPartner * wPartner = 1) (r : ℕ) (x : α) :
    ((chordLoopStep bPartner wPartner hb2 hw2) ^ (2 * r + 1)) (x, true) =
      ((bPartner * (wPartner * bPartner) ^ r) x, false) := by
  rw [add_comm (2 * r) 1, pow_add, pow_one, Perm.mul_apply, chordLoopStep_pow_even_true,
    chordLoopStep_true, Perm.mul_apply]

theorem chordLoopStep_natPow_ne_rev {α : Type*} (bPartner wPartner : Perm α)
    (hb2 : bPartner * bPartner = 1) (hw2 : wPartner * wPartner = 1)
    (hbne : ∀ x, bPartner x ≠ x) (hwne : ∀ x, wPartner x ≠ x) (n : ℕ) (p : α × Bool) :
    ((chordLoopStep bPartner wPartner hb2 hw2) ^ n) p ≠ chordLoopRev p := by
  rcases p with ⟨x, b⟩
  rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [← two_mul]; cases b
    · rw [chordLoopStep_pow_even_false]; simp
    · rw [chordLoopStep_pow_even_true]; simp
  · cases b
    · rw [chordLoopStep_pow_odd_false]
      simp only [chordLoopRev_apply, Bool.not_false, ne_eq, Prod.mk.injEq, and_true]
      exact invol_prod_odd_word_ne_self bPartner wPartner hb2 hw2 hbne hwne r x
    · rw [chordLoopStep_pow_odd_true]
      simp only [chordLoopRev_apply, Bool.not_true, ne_eq, Prod.mk.injEq, and_true]
      exact invol_prod_odd_word_ne_self wPartner bPartner hw2 hb2 hwne hbne r x

/-- No orientation-reversed state `chordLoopRev p` lies in the same `chordLoopStep`-cycle as `p`. -/
theorem chordLoopStep_not_sameCycle_rev {α : Type*} (bPartner wPartner : Perm α)
    (hb2 : bPartner * bPartner = 1) (hw2 : wPartner * wPartner = 1)
    (hbne : ∀ x, bPartner x ≠ x) (hwne : ∀ x, wPartner x ≠ x) (p : α × Bool) :
    ¬ Equiv.Perm.SameCycle (chordLoopStep bPartner wPartner hb2 hw2) p (chordLoopRev p) := by
  intro ⟨k, hk⟩
  let S := chordLoopStep bPartner wPartner hb2 hw2
  rcases Int.natAbs_eq k with h | h
  · have hn : (S ^ k.natAbs) p = chordLoopRev p := by rw [← zpow_natCast, ← h]; exact hk
    exact chordLoopStep_natPow_ne_rev bPartner wPartner hb2 hw2 hbne hwne k.natAbs p hn
  · have hkneg : k = -(k.natAbs : ℤ) := h
    rw [hkneg, zpow_neg, zpow_natCast] at hk
    have hn : (S ^ k.natAbs) (chordLoopRev p) = p := by
      have h' := congrArg (S ^ k.natAbs) hk
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at h'
      exact h'.symm
    have hrev : chordLoopRev (chordLoopRev p) = p := by simp
    exact chordLoopStep_natPow_ne_rev bPartner wPartner hb2 hw2 hbne hwne k.natAbs (chordLoopRev p)
      (hn.trans hrev.symm)

theorem chordLoopRev_step_zpow {α : Type*} (bPartner wPartner : Perm α)
    (hb2 : bPartner * bPartner = 1) (hw2 : wPartner * wPartner = 1) (k : ℤ) (p : α × Bool) :
    chordLoopRev (((chordLoopStep bPartner wPartner hb2 hw2) ^ k) p) =
      ((chordLoopStep bPartner wPartner hb2 hw2) ^ (-k)) (chordLoopRev p) := by
  let S := chordLoopStep bPartner wPartner hb2 hw2
  have h1 : ∀ q, chordLoopRev (S q) = S⁻¹ (chordLoopRev q) := fun q ↦ by
    have hconj := congrArg (fun τ : Perm (α × Bool) ↦ τ (chordLoopRev q))
      (chordLoopRev_conj_step bPartner wPartner hb2 hw2)
    simpa [Perm.mul_apply] using hconj
  have h1' : ∀ q, chordLoopRev (S⁻¹ q) = S (chordLoopRev q) := fun q ↦ by
    have hq := h1 (S⁻¹ q)
    rw [show S (S⁻¹ q) = q from S.apply_symm_apply q] at hq
    have hq' := congrArg S hq.symm
    rwa [show S (S⁻¹ (chordLoopRev (S⁻¹ q))) = chordLoopRev (S⁻¹ q) from
      S.apply_symm_apply _] at hq'
  induction k using Int.induction_on generalizing p with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Perm.mul_apply, ih (S p), h1, show -((k : ℤ) + 1) = (-k) + (-1) by ring,
      zpow_add, zpow_neg_one, Perm.mul_apply]
  | pred k ih =>
    rw [zpow_sub_one, Perm.mul_apply, ih (S⁻¹ p), h1',
      show -(-(k : ℤ) - 1) = -(-(k : ℤ)) + 1 by ring, zpow_add, zpow_one, Perm.mul_apply]

theorem chordLoopStep_sameCycle_rev {α : Type*} (bPartner wPartner : Perm α)
    (hb2 : bPartner * bPartner = 1) (hw2 : wPartner * wPartner = 1) {p q : α × Bool} :
    Equiv.Perm.SameCycle (chordLoopStep bPartner wPartner hb2 hw2) (chordLoopRev p)
        (chordLoopRev q) ↔
      Equiv.Perm.SameCycle (chordLoopStep bPartner wPartner hb2 hw2) p q := by
  constructor
  · rintro ⟨k, hk⟩; refine ⟨-k, ?_⟩
    have h := congrArg chordLoopRev hk; rw [chordLoopRev_step_zpow] at h; simpa using h
  · rintro ⟨k, hk⟩; refine ⟨-k, ?_⟩
    have h := congrArg chordLoopRev hk; rwa [chordLoopRev_step_zpow] at h

/-- Equivalence relation grouping opposite orientations of each undirected closed loop into one
unoriented loop class. -/
def chordLoopSetoid {α : Type*} (bPartner wPartner : Perm α)
    (hb2 : bPartner * bPartner = 1) (hw2 : wPartner * wPartner = 1) : Setoid (α × Bool) where
  r p q :=
    Equiv.Perm.SameCycle (chordLoopStep bPartner wPartner hb2 hw2) p q ∨
      Equiv.Perm.SameCycle (chordLoopStep bPartner wPartner hb2 hw2) p (chordLoopRev q)
  iseqv := by
    let S := chordLoopStep bPartner wPartner hb2 hw2
    have hrev_symm : ∀ p q, S.SameCycle p (chordLoopRev q) ↔ S.SameCycle (chordLoopRev p) q :=
      fun p q ↦ by
        have h :=
          chordLoopStep_sameCycle_rev bPartner wPartner hb2 hw2 (p := p) (q := chordLoopRev q)
        simpa using h.symm
    refine ⟨fun p ↦ Or.inl (Perm.SameCycle.refl S p), ?_, ?_⟩
    · rintro p q (hpq | hpq)
      · exact Or.inl hpq.symm
      · exact Or.inr ((hrev_symm p q).mp hpq).symm
    · rintro p q r (hpq | hpq) (hqr | hqr)
      · exact Or.inl (hpq.trans hqr)
      · exact Or.inr (hpq.trans hqr)
      · exact Or.inr (hpq.trans ((chordLoopStep_sameCycle_rev _ _ _ _).mpr hqr))
      · exact Or.inl (hpq.trans ((hrev_symm q r).mp hqr))

theorem chordLoopSetoid_iff {α : Type*} (bPartner wPartner : Perm α)
    (hb2 : bPartner * bPartner = 1) (hw2 : wPartner * wPartner = 1) (p q : α × Bool) :
    (chordLoopSetoid bPartner wPartner hb2 hw2).r p q ↔
      Equiv.Perm.SameCycle (chordLoopStep bPartner wPartner hb2 hw2) p q ∨
        Equiv.Perm.SameCycle (chordLoopStep bPartner wPartner hb2 hw2) p (chordLoopRev q) := by
  rfl

/-- Orbit spin bit `1 + ∑ q ∈ cycle(p), parity(q)` of a directed loop cycle in `ZMod 2`. -/
noncomputable def chordCycleSpin {α : Type*} [Fintype α] (bPartner wPartner : Perm α)
    (hb2 : bPartner * bPartner = 1) (hw2 : wPartner * wPartner = 1)
    (bParity wParity : α → ZMod 2) (p : α × Bool) : ZMod 2 := by
  classical
  exact 1 + ∑ q ∈ Finset.univ.filter
    (Equiv.Perm.SameCycle (chordLoopStep bPartner wPartner hb2 hw2) p),
    if q.2 then bParity q.1 else wParity q.1

theorem chordCycleSpin_sameCycle {α : Type*} [Fintype α] (bPartner wPartner : Perm α)
    (hb2 : bPartner * bPartner = 1) (hw2 : wPartner * wPartner = 1)
    (bParity wParity : α → ZMod 2) {p q : α × Bool}
    (hpq : Equiv.Perm.SameCycle (chordLoopStep bPartner wPartner hb2 hw2) p q) :
    chordCycleSpin bPartner wPartner hb2 hw2 bParity wParity p =
      chordCycleSpin bPartner wPartner hb2 hw2 bParity wParity q := by
  classical
  unfold chordCycleSpin
  congr 2; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hpx ↦ hpq.symm.trans hpx, fun hqx ↦ hpq.trans hqx⟩

theorem chordCycleSpin_rev {α : Type*} [Fintype α] (bPartner wPartner : Perm α)
    (hb2 : bPartner * bPartner = 1) (hw2 : wPartner * wPartner = 1)
    (bParity wParity : α → ZMod 2)
    (hbPar : ∀ x, bParity (bPartner x) = bParity x + 1)
    (hwPar : ∀ x, wParity (wPartner x) = wParity x + 1)
    (p : α × Bool) :
    chordCycleSpin bPartner wPartner hb2 hw2 bParity wParity (chordLoopRev p) =
      chordCycleSpin bPartner wPartner hb2 hw2 bParity wParity p := by
  classical
  let S := chordLoopStep bPartner wPartner hb2 hw2
  let C : Finset (α × Bool) := Finset.univ.filter (S.SameCycle p)
  let Crev : Finset (α × Bool) := Finset.univ.filter (S.SameCycle (chordLoopRev p))
  have hCrev_map : Crev = C.map chordLoopRev.toEmbedding := by
    ext q
    simp only [Crev, C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · intro h; refine ⟨chordLoopRev q, ?_, by simp⟩
      exact (chordLoopStep_sameCycle_rev bPartner wPartner hb2 hw2).mp (by simpa using h)
    · rintro ⟨r, hr, rfl⟩; exact (chordLoopStep_sameCycle_rev bPartner wPartner hb2 hw2).mpr hr
  have hsum_rev : (∑ q ∈ Crev, if q.2 then bParity q.1 else wParity q.1) =
      ∑ q ∈ C, if q.2 then wParity q.1 else bParity q.1 := by
    rw [hCrev_map, Finset.sum_map]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rcases q with ⟨x, b⟩; cases b <;> rfl
  have hC_bij : ∀ q ∈ C, S q ∈ C := fun q hq ↦ by
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_univ _, hq.2.trans (Perm.SameCycle.symm ⟨-1, by simp⟩)⟩
  have hS_inv_bij : ∀ q ∈ C, S⁻¹ q ∈ C := fun q hq ↦ by
    rw [Finset.mem_filter] at hq ⊢; exact ⟨Finset.mem_univ _, hq.2.trans ⟨-1, by simp⟩⟩
  have hS_swap : (∑ q ∈ C, if (S q).2 then wParity (S q).1 else bParity (S q).1) =
      ∑ q ∈ C, if q.2 then wParity q.1 else bParity q.1 :=
    Finset.sum_bij (fun q _ ↦ S q) hC_bij (fun _ _ _ _ h ↦ S.injective h)
      (fun q hq ↦ ⟨S⁻¹ q, hS_inv_bij q hq, S.apply_symm_apply q⟩) (fun _ _ ↦ rfl)
  have hstep_val : ∀ q : α × Bool,
      (if (S q).2 then wParity (S q).1 else bParity (S q).1) =
        (if q.2 then bParity q.1 else wParity q.1) + 1 := by
    rintro ⟨x, b⟩; cases b
    · change (if (S (x, false)).2 then wParity (S (x, false)).1 else bParity (S (x, false)).1) =
        wParity x + 1
      dsimp only [S]; rw [chordLoopStep_false]; simp [hwPar]
    · change (if (S (x, true)).2 then wParity (S (x, true)).1 else bParity (S (x, true)).1) =
        bParity x + 1
      dsimp only [S]; rw [chordLoopStep_true]; simp [hbPar]
  have hcard_even : (C.card : ZMod 2) = 0 := by
    let Cf := C.filter (fun q ↦ q.2 = false); let Ct := C.filter (fun q ↦ q.2 = true)
    have hsplit : C = Cf ∪ Ct := by
      ext q; simp only [Cf, Ct, Finset.mem_union, Finset.mem_filter]; cases q.2 <;> simp
    have hdisj : Disjoint Cf Ct := by
      rw [Finset.disjoint_left]; intro q h1 h2
      simp only [Cf, Ct, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
    have heq_card : Cf.card = Ct.card := by
      refine Finset.card_bij (fun q _ ↦ S q) ?_ (fun _ _ _ _ h ↦ S.injective h) ?_
      · intro q hq; obtain ⟨hqC, hqb⟩ := Finset.mem_filter.mp hq
        refine Finset.mem_filter.mpr ⟨hC_bij q hqC, ?_⟩
        rcases q with ⟨x, b⟩; cases hqb; simp [S]
      · intro q hq; obtain ⟨hqC, hqb⟩ := Finset.mem_filter.mp hq
        refine ⟨S⁻¹ q, Finset.mem_filter.mpr ⟨hS_inv_bij q hqC, ?_⟩, S.apply_symm_apply q⟩
        rcases q with ⟨x, b⟩; cases hqb
        have hinv : S⁻¹ (x, true) = (wPartner x, false) := by
          refine S.inv_eq_iff_eq.mpr ?_
          dsimp only [S]
          rw [chordLoopStep_false, ← Perm.mul_apply, hw2, Perm.one_apply]
        rw [hinv]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ← heq_card, ← two_mul]; push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  unfold chordCycleSpin; congr 1
  change (∑ q ∈ Crev, if q.2 then bParity q.1 else wParity q.1) =
    ∑ q ∈ C, if q.2 then bParity q.1 else wParity q.1
  rw [hsum_rev, ← hS_swap]
  simp_rw [hstep_val, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    hcard_even, add_zero]

/-- Loop-system quadratic form `∑_{[p]} (1 + ∑_{q ∈ cycle(p)} parity(q)) mod 2` associated to any
pair of fixed-point-free involutions `(bPartner, wPartner)` and parities `(bParity, wParity)`. -/
noncomputable def chordLoopQuad {α : Type*} [Fintype α] (bPartner wPartner : Perm α)
    (hb2 : bPartner * bPartner = 1) (hw2 : wPartner * wPartner = 1)
    (bParity wParity : α → ZMod 2)
    (hbPar : ∀ x, bParity (bPartner x) = bParity x + 1)
    (hwPar : ∀ x, wParity (wPartner x) = wParity x + 1) : ZMod 2 := by
  classical
  let _ : Finite (Quotient (chordLoopSetoid bPartner wPartner hb2 hw2)) := Quotient.finite _
  let _ := Fintype.ofFinite (Quotient (chordLoopSetoid bPartner wPartner hb2 hw2))
  exact ∑ L : Quotient (chordLoopSetoid bPartner wPartner hb2 hw2),
    Quotient.liftOn L (chordCycleSpin bPartner wPartner hb2 hw2 bParity wParity) fun p q hpq ↦ by
      rcases hpq with h | h
      · exact chordCycleSpin_sameCycle bPartner wPartner hb2 hw2 bParity wParity h
      · exact (chordCycleSpin_sameCycle bPartner wPartner hb2 hw2 bParity wParity h).trans
          (chordCycleSpin_rev bPartner wPartner hb2 hw2 bParity wParity hbPar hwPar q)

theorem chordLoopQuad_def {α : Type*} [Fintype α] (bPartner wPartner : Perm α)
    (hb2 : bPartner * bPartner = 1) (hw2 : wPartner * wPartner = 1)
    (bParity wParity : α → ZMod 2)
    (hbPar : ∀ x, bParity (bPartner x) = bParity x + 1)
    (hwPar : ∀ x, wParity (wPartner x) = wParity x + 1) :
    chordLoopQuad bPartner wPartner hb2 hw2 bParity wParity hbPar hwPar =
      let _ : Finite (Quotient (chordLoopSetoid bPartner wPartner hb2 hw2)) := Quotient.finite _
      let _ := Fintype.ofFinite (Quotient (chordLoopSetoid bPartner wPartner hb2 hw2))
      ∑ L : Quotient (chordLoopSetoid bPartner wPartner hb2 hw2),
        Quotient.liftOn L (chordCycleSpin bPartner wPartner hb2 hw2 bParity wParity)
          fun p q hpq ↦ by
          rcases hpq with h | h
          · exact chordCycleSpin_sameCycle bPartner wPartner hb2 hw2 bParity wParity h
          · exact (chordCycleSpin_sameCycle bPartner wPartner hb2 hw2 bParity wParity h).trans
              (chordCycleSpin_rev bPartner wPartner hb2 hw2 bParity wParity hbPar hwPar q) := by
  rfl

theorem permCongr_adjSwap_sq {α : Type*} {k : ℕ} (ord : Fin (2 * k) ≃ α) :
    ord.permCongr (adjSwap k) * ord.permCongr (adjSwap k) = 1 := by
  ext x
  change ord (adjSwap k (ord.symm (ord (adjSwap k (ord.symm x))))) = x
  rw [ord.symm_apply_apply, ← Perm.mul_apply, adjSwap_sq, Perm.one_apply, ord.apply_symm_apply]

theorem permCongr_adjSwap_mod_two {α : Type*} {k : ℕ} (ord : Fin (2 * k) ≃ α) (x : α) :
    ((ord.symm (ord.permCongr (adjSwap k) x)).1 : ZMod 2) = ((ord.symm x).1 : ZMod 2) + 1 := by
  change ((ord.symm (ord (adjSwap k (ord.symm x)))).1 : ZMod 2) = _
  rw [ord.symm_apply_apply, adjSwap_mod_two]

/-- Unoriented loop-system quadratic form `∑_{loop} (1 + wind(loop)) mod 2` for two consecutive
chord pairings `ordB, ordW : Fin (2 * k) ≃ α`. -/
noncomputable def permLoopQuad {α : Type*} [Fintype α] {k : ℕ}
    (ordB ordW : Fin (2 * k) ≃ α) : ZMod 2 :=
  chordLoopQuad (ordB.permCongr (adjSwap k)) (ordW.permCongr (adjSwap k))
    (permCongr_adjSwap_sq ordB) (permCongr_adjSwap_sq ordW)
    (fun x ↦ ((ordB.symm x).1 : ZMod 2)) (fun x ↦ ((ordW.symm x).1 : ZMod 2))
    (permCongr_adjSwap_mod_two ordB) (permCongr_adjSwap_mod_two ordW)

theorem permLoopQuad_def {α : Type*} [Fintype α] {k : ℕ} (ordB ordW : Fin (2 * k) ≃ α) :
    permLoopQuad ordB ordW =
      chordLoopQuad (ordB.permCongr (adjSwap k)) (ordW.permCongr (adjSwap k))
        (permCongr_adjSwap_sq ordB) (permCongr_adjSwap_sq ordW)
        (fun x ↦ ((ordB.symm x).1 : ZMod 2)) (fun x ↦ ((ordW.symm x).1 : ZMod 2))
        (permCongr_adjSwap_mod_two ordB) (permCongr_adjSwap_mod_two ordW) := by rfl

theorem permLoopQuad_self {α : Type*} [Fintype α] {k : ℕ} (ord : Fin (2 * k) ≃ α) :
    permLoopQuad ord ord = 0 := by
  classical
  unfold permLoopQuad chordLoopQuad
  dsimp only
  refine Finset.sum_eq_zero fun L _ ↦ ?_
  obtain ⟨p, rfl⟩ := Quotient.exists_rep L
  change chordCycleSpin _ _ _ _ _ _ p = 0
  unfold chordCycleSpin
  set P := ord.permCongr (adjSwap k)
  have hP2 : P * P = 1 := permCongr_adjSwap_sq ord
  set S := chordLoopStep P P hP2 hP2
  have hS2 : S * S = 1 := by
    ext q : 1; simp only [Perm.mul_apply, Perm.one_apply]
    have hPP : ∀ x, P (P x) = x := fun x ↦ by rw [← Perm.mul_apply, hP2, Perm.one_apply]
    rcases q with ⟨x, b⟩; cases b <;> simp [S, hPP]
  have hS2z : S ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hS2
  have hC : Finset.univ.filter (S.SameCycle p) = {p, S p} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨n, rfl⟩
      rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left; rw [← two_mul, zpow_mul, hS2z, one_zpow, Perm.one_apply]
      · right; rw [zpow_add_one, zpow_mul, hS2z, one_zpow, one_mul]
    · rintro (rfl | h)
      · exact Perm.SameCycle.refl S q
      · rw [h]; exact ⟨1, by simp⟩
  have hne : p ≠ S p := by rcases p with ⟨x, b⟩; cases b <;> simp [S]
  rw [hC, Finset.sum_pair hne]
  have hPar : ∀ x, ((ord.symm (P x)).1 : ZMod 2) = ((ord.symm x).1 : ZMod 2) + 1 :=
    permCongr_adjSwap_mod_two ord
  have hzero1 : ∀ a : ZMod 2, 1 + (a + (a + 1)) = 0 := fun a ↦ by fin_cases a <;> decide
  rcases p with ⟨x, b⟩; cases b <;> simp [S, hPar, hzero1]

theorem chordCycleSpin_eq_sum {α : Type*} [Fintype α] (bP wP : Perm α)
    (hb2 : bP * bP = 1) (hw2 : wP * wP = 1) (bPar wPar : α → ZMod 2)
    (p : α × Bool) (s : Finset (α × Bool))
    (hs : ∀ q, q ∈ s ↔ (chordLoopStep bP wP hb2 hw2).SameCycle p q) :
    chordCycleSpin bP wP hb2 hw2 bPar wPar p =
      1 + ∑ q ∈ s, if q.2 then bPar q.1 else wPar q.1 := by
  classical
  unfold chordCycleSpin
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (hs q).symm

private lemma chordLoopQuad_fin4_oneLoop (bP wP : Perm (Fin 4))
    (hb2 : bP * bP = 1) (hw2 : wP * wP = 1) (bPar wPar : Fin 4 → ZMod 2)
    (hbPar : ∀ x, bPar (bP x) = bPar x + 1) (hwPar : ∀ x, wPar (wP x) = wPar x + 1)
    (s0 s1 s2 s3 : Fin 4 × Bool)
    (hs1 : chordLoopStep bP wP hb2 hw2 s0 = s1)
    (hs2 : chordLoopStep bP wP hb2 hw2 s1 = s2)
    (hs3 : chordLoopStep bP wP hb2 hw2 s2 = s3)
    (hs0 : chordLoopStep bP wP hb2 hw2 s3 = s0)
    (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h03 : s0 ≠ s3)
    (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h23 : s2 ≠ s3)
    (hcov : ∀ q : Fin 4 × Bool,
      q ∈ ({s0, s1, s2, s3} : Finset _) ∨ chordLoopRev q ∈ ({s0, s1, s2, s3} : Finset _)) :
    chordLoopQuad bP wP hb2 hw2 bPar wPar hbPar hwPar =
      1 + (if s0.2 then bPar s0.1 else wPar s0.1) +
        (if s1.2 then bPar s1.1 else wPar s1.1) +
        (if s2.2 then bPar s2.1 else wPar s2.1) +
        (if s3.2 then bPar s3.1 else wPar s3.1) := by
  classical
  let S := chordLoopStep bP wP hb2 hw2
  have hS_inv : ∀ q ∈ ({s0, s1, s2, s3} : Finset (Fin 4 × Bool)),
      S q ∈ ({s0, s1, s2, s3} : Finset _) := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    rcases hq with rfl | rfl | rfl | rfl
    · right; left; exact hs1
    · right; right; left; exact hs2
    · right; right; right; exact hs3
    · left; exact hs0
  have hSinv_inv : ∀ q ∈ ({s0, s1, s2, s3} : Finset (Fin 4 × Bool)),
      S⁻¹ q ∈ ({s0, s1, s2, s3} : Finset _) := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    rcases hq with rfl | rfl | rfl | rfl
    · right; right; right; exact S.inv_eq_iff_eq.mpr hs0.symm
    · left; exact S.inv_eq_iff_eq.mpr hs1.symm
    · right; left; exact S.inv_eq_iff_eq.mpr hs2.symm
    · right; right; left; exact S.inv_eq_iff_eq.mpr hs3.symm
  have hpow : ∀ k : ℤ, (S ^ k) s0 ∈ ({s0, s1, s2, s3} : Finset _) := fun k ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]; exact hS_inv _ ih
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply]
      exact hSinv_inv _ ih
  have hC : ∀ q, q ∈ ({s0, s1, s2, s3} : Finset (Fin 4 × Bool)) ↔ S.SameCycle s0 q := by
    intro q; constructor
    · intro hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with h | h | h | h
      · rw [h]
      · rw [h]; exact ⟨1, by simp [S, hs1]⟩
      · rw [h]; exact ⟨2, by rw [zpow_two, Perm.mul_apply]; rw [hs1, hs2]⟩
      · rw [h]; exact ⟨3, by
          rw [show (3 : ℤ) = 1 + 2 by rfl, zpow_add, zpow_one, zpow_two, Perm.mul_apply,
            Perm.mul_apply]
          rw [hs1, hs2, hs3]⟩
    · rintro ⟨k, rfl⟩; exact hpow k
  have hL_eq : ∀ L : Quotient (chordLoopSetoid bP wP hb2 hw2), L = ⟦s0⟧ := fun L ↦ by
    obtain ⟨q, rfl⟩ := Quotient.exists_rep L
    symm; apply Quotient.sound
    rcases hcov q with hq | hq
    · exact Or.inl ((hC q).mp hq)
    · exact Or.inr ((hC _).mp hq)
  rw [chordLoopQuad_def]
  dsimp only
  let _ : Finite (Quotient (chordLoopSetoid bP wP hb2 hw2)) := Quotient.finite _
  let _ := Fintype.ofFinite (Quotient (chordLoopSetoid bP wP hb2 hw2))
  rw [Finset.sum_eq_single ⟦s0⟧
    (fun L _ hL ↦ False.elim (hL (hL_eq L))) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  change chordCycleSpin bP wP hb2 hw2 bPar wPar s0 = _
  rw [chordCycleSpin_eq_sum bP wP hb2 hw2 bPar wPar s0 {s0, s1, s2, s3} hC]
  rw [Finset.sum_insert (by simp [h01, h02, h03]),
      Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_pair h23]
  ring

private lemma chordLoopQuad_fin4_twoLoops (bP wP : Perm (Fin 4))
    (hb2 : bP * bP = 1) (hw2 : wP * wP = 1) (bPar wPar : Fin 4 → ZMod 2)
    (hbPar : ∀ x, bPar (bP x) = bPar x + 1) (hwPar : ∀ x, wPar (wP x) = wPar x + 1)
    (a0 a1 c0 c1 : Fin 4 × Bool)
    (ha1 : chordLoopStep bP wP hb2 hw2 a0 = a1) (ha0 : chordLoopStep bP wP hb2 hw2 a1 = a0)
    (hc1 : chordLoopStep bP wP hb2 hw2 c0 = c1) (hc0 : chordLoopStep bP wP hb2 hw2 c1 = c0)
    (ha_ne : a0 ≠ a1) (hc_ne : c0 ≠ c1)
    (hdisj : c0 ∉ ({a0, a1} : Finset _) ∧ chordLoopRev c0 ∉ ({a0, a1} : Finset _))
    (hcov : ∀ q : Fin 4 × Bool,
      q ∈ ({a0, a1} : Finset _) ∨ chordLoopRev q ∈ ({a0, a1} : Finset _) ∨
      q ∈ ({c0, c1} : Finset _) ∨ chordLoopRev q ∈ ({c0, c1} : Finset _)) :
    chordLoopQuad bP wP hb2 hw2 bPar wPar hbPar hwPar =
      (1 + (if a0.2 then bPar a0.1 else wPar a0.1) +
        (if a1.2 then bPar a1.1 else wPar a1.1)) +
      (1 + (if c0.2 then bPar c0.1 else wPar c0.1) +
        (if c1.2 then bPar c1.1 else wPar c1.1)) := by
  classical
  let S := chordLoopStep bP wP hb2 hw2
  have hpow2 : ∀ u0 u1 : Fin 4 × Bool, S u0 = u1 → S u1 = u0 →
      ∀ q, q ∈ ({u0, u1} : Finset (Fin 4 × Bool)) ↔ S.SameCycle u0 q := fun u0 u1 hu1 hu0 q ↦ by
    have hpow : ∀ k : ℤ, (S ^ k) u0 ∈ ({u0, u1} : Finset _) := fun k ↦ by
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]
        rcases Finset.mem_insert.mp ih with h | h
        · rw [h, hu1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · rw [Finset.mem_singleton.mp h, hu0]; exact Finset.mem_insert_self _ _
      | pred k ih =>
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply]
        rcases Finset.mem_insert.mp ih with h | h
        · rw [h, S.inv_eq_iff_eq.mpr hu0.symm]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · rw [Finset.mem_singleton.mp h, S.inv_eq_iff_eq.mpr hu1.symm]
          exact Finset.mem_insert_self _ _
    constructor
    · intro hq; rcases Finset.mem_insert.mp hq with h | h
      · rw [h]
      · rw [Finset.mem_singleton.mp h]; exact ⟨1, by simp [S, hu1]⟩
    · rintro ⟨k, rfl⟩; exact hpow k
  have hCa := hpow2 a0 a1 ha1 ha0
  have hCc := hpow2 c0 c1 hc1 hc0
  have hq_ne : (⟦a0⟧ : Quotient (chordLoopSetoid bP wP hb2 hw2)) ≠ ⟦c0⟧ := by
    intro h; rcases Quotient.exact h with h1 | h2
    · exact hdisj.1 ((hCa c0).mpr h1)
    · exact hdisj.2 ((hCa _).mpr h2)
  have hL_eq : ∀ L : Quotient (chordLoopSetoid bP wP hb2 hw2),
      L = ⟦a0⟧ ∨ L = ⟦c0⟧ := fun L ↦ by
    obtain ⟨q, rfl⟩ := Quotient.exists_rep L
    rcases hcov q with hq | hq | hq | hq
    · left; symm; exact Quotient.sound (Or.inl ((hCa q).mp hq))
    · left; symm; exact Quotient.sound (Or.inr ((hCa _).mp hq))
    · right; symm; exact Quotient.sound (Or.inl ((hCc q).mp hq))
    · right; symm; exact Quotient.sound (Or.inr ((hCc _).mp hq))
  rw [chordLoopQuad_def]
  dsimp only
  let _ : Finite (Quotient (chordLoopSetoid bP wP hb2 hw2)) := Quotient.finite _
  let _ := Fintype.ofFinite (Quotient (chordLoopSetoid bP wP hb2 hw2))
  rw [Finset.sum_eq_add ⟦a0⟧ ⟦c0⟧ hq_ne
    (fun L _ hL ↦ False.elim ((hL_eq L).elim hL.1 hL.2))
    (fun h ↦ False.elim (h (Finset.mem_univ _)))
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  change chordCycleSpin bP wP hb2 hw2 bPar wPar a0 +
      chordCycleSpin bP wP hb2 hw2 bPar wPar c0 = _
  rw [chordCycleSpin_eq_sum bP wP hb2 hw2 bPar wPar a0 {a0, a1} hCa,
      chordCycleSpin_eq_sum bP wP hb2 hw2 bPar wPar c0 {c0, c1} hCc,
      Finset.sum_pair ha_ne, Finset.sum_pair hc_ne]
  ring

/-- Canonical old chord pairing `(0 ↔ 1)(2 ↔ 3)` on `Fin 4`. -/
def fin4POld : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

/-- Canonical swapped chord pairing `(0 ↔ 2)(1 ↔ 3)` on `Fin 4`. -/
def fin4PNew : Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

private def fin4PCross : Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2

theorem fin4POld_sq : fin4POld * fin4POld = 1 := by decide
theorem fin4PNew_sq : fin4PNew * fin4PNew = 1 := by decide
private lemma fin4PCross_sq : fin4PCross * fin4PCross = 1 := by decide

/-- Standard parity `j ↦ (j : ZMod 2)` on `Fin 4` compatible with `fin4POld`. -/
def fin4BParOld (j : Fin 4) : ZMod 2 := (j.1 : ZMod 2)

/-- Swapped parity on `Fin 4` compatible with `fin4PNew`. -/
def fin4BParNew (j : Fin 4) : ZMod 2 := if j.1 < 2 then 0 else 1

theorem fin4POld_def : fin4POld = Equiv.swap 0 1 * Equiv.swap 2 3 := by rfl
theorem fin4PNew_def : fin4PNew = Equiv.swap 0 2 * Equiv.swap 1 3 := by rfl
theorem fin4BParOld_def (j : Fin 4) : fin4BParOld j = (j.1 : ZMod 2) := by rfl
theorem fin4BParNew_def (j : Fin 4) : fin4BParNew j = if j.1 < 2 then 0 else 1 := by rfl

theorem fin4BParOld_flip (j : Fin 4) : fin4BParOld (fin4POld j) = fin4BParOld j + 1 := by
  fin_cases j <;> decide

theorem fin4BParNew_flip (j : Fin 4) : fin4BParNew (fin4PNew j) = fin4BParNew j + 1 := by
  fin_cases j <;> decide

private lemma fin4_invol_cases (ret : Perm (Fin 4)) (hret2 : ret * ret = 1)
    (hne : ∀ j, ret j ≠ j) :
    ret = fin4POld ∨ ret = fin4PNew ∨ ret = fin4PCross := by
  have hinv : ∀ j, ret (ret j) = j := fun j ↦ by rw [← Perm.mul_apply, hret2, Perm.one_apply]
  have h0 : ret 0 ≠ 0 := hne 0
  generalize hr0 : ret 0 = r0
  fin_cases r0
  · exact absurd hr0 h0
  · left; ext j
    have h0' : ret 0 = 1 := hr0
    have h1 : ret 1 = 0 := by rw [← h0', hinv]
    have h20 : ret 2 ≠ 0 := fun h ↦ by
      have := congrArg ret h; rw [hinv, h0'] at this; revert this; decide
    have h21 : ret 2 ≠ 1 := fun h ↦ by
      have := congrArg ret h; rw [hinv, h1] at this; revert this; decide
    have h22 : ret 2 ≠ 2 := hne 2
    have h2 : ret 2 = 3 := by generalize hr2 : ret 2 = r2; fin_cases r2 <;> simp_all
    have h3 : ret 3 = 2 := by rw [← h2, hinv]
    fin_cases j
    · exact congrArg Fin.val (h0'.trans (by decide : (1 : Fin 4) = fin4POld 0))
    · exact congrArg Fin.val (h1.trans (by decide : (0 : Fin 4) = fin4POld 1))
    · exact congrArg Fin.val (h2.trans (by decide : (3 : Fin 4) = fin4POld 2))
    · exact congrArg Fin.val (h3.trans (by decide : (2 : Fin 4) = fin4POld 3))
  · right; left; ext j
    have h0' : ret 0 = 2 := hr0
    have h2 : ret 2 = 0 := by rw [← h0', hinv]
    have h10 : ret 1 ≠ 0 := fun h ↦ by
      have := congrArg ret h; rw [hinv, h0'] at this; revert this; decide
    have h12 : ret 1 ≠ 2 := fun h ↦ by
      have := congrArg ret h; rw [hinv, h2] at this; revert this; decide
    have h11 : ret 1 ≠ 1 := hne 1
    have h1 : ret 1 = 3 := by generalize hr1 : ret 1 = r1; fin_cases r1 <;> simp_all
    have h3 : ret 3 = 1 := by rw [← h1, hinv]
    fin_cases j
    · exact congrArg Fin.val (h0'.trans (by decide : (2 : Fin 4) = fin4PNew 0))
    · exact congrArg Fin.val (h1.trans (by decide : (3 : Fin 4) = fin4PNew 1))
    · exact congrArg Fin.val (h2.trans (by decide : (0 : Fin 4) = fin4PNew 2))
    · exact congrArg Fin.val (h3.trans (by decide : (1 : Fin 4) = fin4PNew 3))
  · right; right; ext j
    have h0' : ret 0 = 3 := hr0
    have h3 : ret 3 = 0 := by rw [← h0', hinv]
    have h10 : ret 1 ≠ 0 := fun h ↦ by
      have := congrArg ret h; rw [hinv, h0'] at this; revert this; decide
    have h13 : ret 1 ≠ 3 := fun h ↦ by
      have := congrArg ret h; rw [hinv, h3] at this; revert this; decide
    have h11 : ret 1 ≠ 1 := hne 1
    have h1 : ret 1 = 2 := by generalize hr1 : ret 1 = r1; fin_cases r1 <;> simp_all
    have h2 : ret 2 = 1 := by rw [← h1, hinv]
    fin_cases j
    · exact congrArg Fin.val (h0'.trans (by decide : (3 : Fin 4) = fin4PCross 0))
    · exact congrArg Fin.val (h1.trans (by decide : (2 : Fin 4) = fin4PCross 1))
    · exact congrArg Fin.val (h2.trans (by decide : (1 : Fin 4) = fin4PCross 2))
    · exact congrArg Fin.val (h3.trans (by decide : (0 : Fin 4) = fin4PCross 3))

/-- Explicit 4-chord base case: replacing `fin4POld` with `fin4PNew` flips
`chordLoopQuad` by `1`. -/
theorem chordLoopQuad_fin4_swap (ret : Perm (Fin 4)) (hret2 : ret * ret = 1)
    (hne : ∀ j, ret j ≠ j) (wPar : Fin 4 → ZMod 2) (hwPar : ∀ j, wPar (ret j) = wPar j + 1) :
    chordLoopQuad fin4PNew ret fin4PNew_sq hret2 fin4BParNew wPar fin4BParNew_flip hwPar =
      chordLoopQuad fin4POld ret fin4POld_sq hret2 fin4BParOld wPar fin4BParOld_flip hwPar + 1 := by
  rcases fin4_invol_cases ret hret2 hne with rfl | rfl | rfl
  · rw [chordLoopQuad_fin4_oneLoop fin4PNew fin4POld fin4PNew_sq fin4POld_sq fin4BParNew wPar
        fin4BParNew_flip hwPar (0, false) (1, true) (3, false) (2, true)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun q ↦ by rcases q with ⟨j, b⟩; fin_cases j <;> cases b <;> decide)]
    rw [chordLoopQuad_fin4_twoLoops fin4POld fin4POld fin4POld_sq fin4POld_sq fin4BParOld wPar
        fin4BParOld_flip hwPar (0, false) (1, true) (2, false) (3, true)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun q ↦ by rcases q with ⟨j, b⟩; fin_cases j <;> cases b <;> decide)]
    have h0 : fin4POld 0 = 1 := by decide
    have h2 : fin4POld 2 = 3 := by decide
    have hw1 : wPar 1 = wPar 0 + 1 := by rw [← h0]; exact hwPar 0
    have hw3 : wPar 3 = wPar 2 + 1 := by rw [← h2]; exact hwPar 2
    dsimp only; simp only [fin4BParNew, fin4BParOld]
    rw [hw1, hw3]
    exact (by decide : ∀ u v : ZMod 2,
      1 + u + (if 1 < 2 then (0 : ZMod 2) else 1) + (v + 1) + (if 2 < 2 then 0 else 1) =
        (1 + u + ((1 : ℕ) : ZMod 2)) + (1 + v + ((3 : ℕ) : ZMod 2)) + 1) (wPar 0) (wPar 2)
  · rw [chordLoopQuad_fin4_twoLoops fin4PNew fin4PNew fin4PNew_sq fin4PNew_sq fin4BParNew wPar
        fin4BParNew_flip hwPar (0, false) (2, true) (1, false) (3, true)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun q ↦ by rcases q with ⟨j, b⟩; fin_cases j <;> cases b <;> decide)]
    rw [chordLoopQuad_fin4_oneLoop fin4POld fin4PNew fin4POld_sq fin4PNew_sq fin4BParOld wPar
        fin4BParOld_flip hwPar (0, false) (2, true) (3, false) (1, true)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun q ↦ by rcases q with ⟨j, b⟩; fin_cases j <;> cases b <;> decide)]
    have h0 : fin4PNew 0 = 2 := by decide
    have h1 : fin4PNew 1 = 3 := by decide
    have hw2 : wPar 2 = wPar 0 + 1 := by rw [← h0]; exact hwPar 0
    have hw3 : wPar 3 = wPar 1 + 1 := by rw [← h1]; exact hwPar 1
    dsimp only; simp only [fin4BParNew, fin4BParOld]
    rw [hw2, hw3]
    exact (by decide : ∀ u v : ZMod 2,
      (1 + u + (if 2 < 2 then (0 : ZMod 2) else 1)) +
          (1 + v + (if 3 < 2 then 0 else 1)) =
        1 + u + ((2 : ℕ) : ZMod 2) + (v + 1) + ((1 : ℕ) : ZMod 2) + 1) (wPar 0) (wPar 1)
  · rw [chordLoopQuad_fin4_oneLoop fin4PNew fin4PCross fin4PNew_sq fin4PCross_sq fin4BParNew wPar
        fin4BParNew_flip hwPar (0, false) (3, true) (1, false) (2, true)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun q ↦ by rcases q with ⟨j, b⟩; fin_cases j <;> cases b <;> decide)]
    rw [chordLoopQuad_fin4_oneLoop fin4POld fin4PCross fin4POld_sq fin4PCross_sq fin4BParOld wPar
        fin4BParOld_flip hwPar (0, false) (3, true) (2, false) (1, true)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun q ↦ by rcases q with ⟨j, b⟩; fin_cases j <;> cases b <;> decide)]
    have h0 : fin4PCross 0 = 3 := by decide
    have h1 : fin4PCross 1 = 2 := by decide
    have hw3 : wPar 3 = wPar 0 + 1 := by rw [← h0]; exact hwPar 0
    have hw2 : wPar 2 = wPar 1 + 1 := by rw [← h1]; exact hwPar 1
    dsimp only; simp only [fin4BParNew, fin4BParOld]
    rw [hw2, hw3]
    exact (by decide : ∀ u v : ZMod 2,
      1 + u + (if 3 < 2 then (0 : ZMod 2) else 1) + v + (if 2 < 2 then 0 else 1) =
        1 + u + ((3 : ℕ) : ZMod 2) + (v + 1) + ((1 : ℕ) : ZMod 2) + 1) (wPar 0) (wPar 1)

end ChordPairing

end Papers.arxiv_2408_12066
