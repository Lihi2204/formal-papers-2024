module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: PAVOL KEBIS, FLORIAN LUCA, JOEL OUAKNINE,
   ANDREW SCOONES, JAMES WORRELL, "Transcendence for Pisot morphic words over an algebraic
   base", arXiv:2405.05279, https://arxiv.org/abs/2405.05279, DOI:
   https://doi.org/10.1017/etds.2026.10324. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05279.KBonacciNonVanishing
public import Papers.arxiv_2405_05279.StrongTranscendence

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Find

/-!
# Strong Echoing and Transcendence for `k`-Bonacci and Tribonacci Words

Formalization under standard Lean axioms of `3k`-step swap-class reachability in the `k`-bonacci
mismatch incidence digraph, the proof that the infinite `k`-bonacci word `kBonacciWord k hk` is
strongly echoing (and echoing) for every `2 ≤ k`, and the resulting unconditional transcendence of
`wordValue (kBonacciWord k hk) β` and `wordValue tribonacciWord β` at every `ℚ`-algebraic complex
base `β` with `1 < ‖β‖`.

## Main declarations

* `mem_or_swap_mem_iterate_kBonacciLift_init`: for every `2 ≤ k`, `3 * k ≤ n₀`, and
  `m : KBonacciMismatch k`, the `n₀`-th lifted image of `[-1, 0, 1]` contains either `.mismatch m`
  or `.mismatch m.swap`.
* `isStronglyEchoing_kBonacciWord`, `isEchoing_kBonacciWord`: for every `2 ≤ k`, the infinite
  `k`-bonacci word `kBonacciWord k hk` is strongly echoing and echoing.
* `isStronglyEchoing_tribonacciWord`, `isEchoing_tribonacciWord`: the infinite Tribonacci word
  `tribonacciWord` is strongly echoing and echoing.
* `transcendental_wordValue_kBonacciWord`, `transcendental_wordValue_tribonacciWord`: for every
  `2 ≤ k` and every `ℚ`-algebraic `β : ℂ` with `1 < ‖β‖`, `wordValue (kBonacciWord k hk) β` and
  `wordValue tribonacciWord β` are transcendental over `ℚ`.

## Source correspondence

Corresponds to `CobhamPisotarXiv.tex` (`arXiv:2405.05279`):
* Abstract & Section 1 (lines 149–152, 200–215): `transcendental_wordValue_kBonacciWord`,
  `transcendental_wordValue_tribonacciWord`.
* `\label{sec:echo}` & `\label{sec:echo2}` (lines 630–775, 1124–1220): `isEchoing_tribonacciWord`,
  `isStronglyEchoing_tribonacciWord`.
* `\label{thm:kbon}` (lines 1331–1334, 1611–1719): `mem_or_swap_mem_iterate_kBonacciLift_init`,
  `isStronglyEchoing_kBonacciWord`, `isEchoing_kBonacciWord`.

## Formalization Notes

None.
-/

public section

open Finset Function InfiniteWord Polynomial SymbolicDynamics.Substitution

namespace Papers.arxiv_2405_05279

/-! ### 1. `3k`-Step Swap-Class Reachability in `kBonacciMismatchGraph` -/

section SwapClassReachability

private def ReachIn (k n : ℕ) (u v : KBonacciMismatch k) : Prop :=
  KBonacciTile.mismatch v ∈ (applyWord (kBonacciLift k))^[n] [.mismatch u]

private lemma reachIn_zero {k : ℕ} (u : KBonacciMismatch k) : ReachIn k 0 u u := by simp [ReachIn]

private lemma reachIn_one_of_adj {k : ℕ} {u v : KBonacciMismatch k}
    (h : (kBonacciMismatchGraph k).Adj u v) : ReachIn k 1 u v := by
  simpa [ReachIn] using (kBonacciMismatchGraph_adj u v).mp h

private lemma ReachIn.trans {k n₁ n₂ : ℕ} {u w v : KBonacciMismatch k}
    (h₁ : ReachIn k n₁ u w) (h₂ : ReachIn k n₂ w v) : ReachIn k (n₁ + n₂) u v := by
  dsimp only [ReachIn] at h₁ h₂ ⊢
  rw [Nat.add_comm, iterate_add_apply]
  obtain ⟨s₁, s₂, hsplit⟩ := List.append_of_mem h₁
  have hcons : s₁ ++ KBonacciTile.mismatch w :: s₂ = s₁ ++ [.mismatch w] ++ s₂ := by simp
  rw [hsplit, hcons, applyWord_iterate_append, applyWord_iterate_append]
  exact List.mem_append_left _ (List.mem_append_right _ h₂)

private lemma ReachIn.step_right {k n : ℕ} {u w v : KBonacciMismatch k}
    (h₁ : ReachIn k n u w) (h₂ : (kBonacciMismatchGraph k).Adj w v) : ReachIn k (n + 1) u v :=
  h₁.trans (reachIn_one_of_adj h₂)

private lemma ReachIn.congr_right {k n : ℕ} {u v₁ v₂ : KBonacciMismatch k}
    (h : ReachIn k n u v₁) (hv : v₁ = v₂) : ReachIn k n u v₂ := hv ▸ h

private lemma adj_congr {k : ℕ} {u₁ u₂ v₁ v₂ : KBonacciMismatch k}
    (h : (kBonacciMismatchGraph k).Adj u₁ v₁) (hu : u₁ = u₂) (hv : v₁ = v₂) :
    (kBonacciMismatchGraph k).Adj u₂ v₂ := hu ▸ hv ▸ h

private lemma reachIn_shift_lt {k : ℕ} {a b c : ℤ} (ha : -1 ≤ a) (hab : a < b) (hbc : b < c) :
    ∀ (s : ℕ) (hcs : c + (s : ℤ) < (k : ℤ)),
      ReachIn k s ⟨a, b, c, by right; omega⟩ ⟨a + s, b + s, c + s, by right; omega⟩
  | 0, _ => (reachIn_zero _).congr_right (by ext <;> simp)
  | s + 1, hcs => by
    refine (reachIn_shift_lt ha hab hbc s (by omega)).step_right ?_
    rw [kBonacciMismatchGraph_adj,
      kBonacciLift_mismatch_lt_lt _ ⟨by simp; omega, by simp; omega⟩ (by simp; omega)]
    simp only [List.mem_cons, reduceCtorEq, KBonacciTile.mismatch.injEq, List.not_mem_nil,
      or_false, false_or]
    ext <;> simp <;> omega

private lemma reachIn_shift_gt {k : ℕ} {a b c : ℤ} (hc : -1 ≤ c) (hcb : c < b) (hba : b < a) :
    ∀ (s : ℕ) (has : a + (s : ℤ) < (k : ℤ)),
      ReachIn k s ⟨a, b, c, by left; omega⟩ ⟨a + s, b + s, c + s, by left; omega⟩
  | 0, _ => (reachIn_zero _).congr_right (by ext <;> simp)
  | s + 1, has => by
    refine (reachIn_shift_gt hc hcb hba s (by omega)).step_right ?_
    rw [kBonacciMismatchGraph_adj,
      kBonacciLift_mismatch_gt_lt _ ⟨by simp; omega, by simp; omega⟩ (by simp; omega)]
    simp only [List.mem_cons, reduceCtorEq, KBonacciTile.mismatch.injEq, List.not_mem_nil,
      or_false, false_or]
    ext <;> simp <;> omega

private lemma mem_kBonacciPalPair_of_lt_range {k : ℕ} {x y : Fin k} {z : ℕ}
    (hxz : x.1 < z) (hzy : z ≤ y.1) :
    KBonacciTile.mismatch ⟨-1, x.1, z, by have := y.2; right; omega⟩ ∈ kBonacciPalPair k x y := by
  induction hd : y.1 - z generalizing y with
  | zero =>
    have hyz : y.1 = z := by omega
    rw [kBonacciPalPair_of_lt (show x.1 < y.1 by omega)]
    simp only [List.mem_append, List.mem_singleton]; left; right; congr 1; ext <;> simp [hyz]
  | succ d ih =>
    rw [kBonacciPalPair_of_lt (show x.1 < y.1 by omega)]
    exact List.mem_append_left _ (List.mem_append_left _
      (ih (y := ⟨y.1 - 1, by omega⟩) (by simp; omega) (by simp; omega)))

private lemma mem_kBonacciPalPair_of_gt_range {k : ℕ} {x y : Fin k} {z : ℕ}
    (hyz : y.1 < z) (hzx : z ≤ x.1) :
    KBonacciTile.mismatch ⟨z, y.1, -1, by have := x.2; left; omega⟩ ∈ kBonacciPalPair k x y := by
  rw [kBonacciPalPair_swap, List.mem_map]
  exact ⟨.mismatch ⟨-1, y.1, z, by have := x.2; right; omega⟩,
    mem_kBonacciPalPair_of_lt_range hyz hzx, by simp [KBonacciMismatch.ext_iff]⟩

private lemma adj_boundary_lt {k : ℕ} {a b : ℤ} (ha : -1 ≤ a) (hab : a < b)
    (hb : b < (k : ℤ) - 1) {z : ℤ} (haz : a + 1 < z) (hzb : z ≤ b + 1) :
    (kBonacciMismatchGraph k).Adj ⟨a, b, (k : ℤ) - 1, by right; omega⟩
      ⟨z, a + 1, -1, by left; omega⟩ := by
  rw [kBonacciMismatchGraph_adj,
    kBonacciLift_mismatch_lt_eq _ ⟨by simp; omega, by simp; omega⟩ rfl]
  refine List.mem_append_right _ ?_
  have hmem := mem_kBonacciPalPair_of_gt_range (k := k) (x := ⟨(b + 1).toNat, by omega⟩)
    (y := ⟨(a + 1).toNat, by omega⟩) (z := z.toNat) (by simp; omega) (by simp; omega)
  have heq : (⟨z.toNat, (a + 1).toNat, -1, by omega⟩ : KBonacciMismatch k) =
      ⟨z, a + 1, -1, by left; omega⟩ := by ext <;> simp <;> omega
  rwa [heq] at hmem

private lemma adj_boundary_gt {k : ℕ} {b c : ℤ} (hc : -1 ≤ c) (hcb : c < b)
    (hb : b < (k : ℤ) - 1) {z : ℤ} (hcz : c + 1 < z) (hzb : z ≤ b + 1) :
    (kBonacciMismatchGraph k).Adj ⟨(k : ℤ) - 1, b, c, by left; omega⟩
      ⟨-1, c + 1, z, by right; omega⟩ := by
  rw [kBonacciMismatchGraph_adj,
    kBonacciLift_mismatch_gt_eq _ ⟨by simp; omega, by simp; omega⟩ rfl]
  refine List.mem_append_right _ ?_
  have hmem := mem_kBonacciPalPair_of_lt_range (k := k) (x := ⟨(c + 1).toNat, by omega⟩)
    (y := ⟨(b + 1).toNat, by omega⟩) (z := z.toNat) (by simp; omega) (by simp; omega)
  have heq : (⟨-1, (c + 1).toNat, z.toNat, by omega⟩ : KBonacciMismatch k) =
      ⟨-1, c + 1, z, by right; omega⟩ := by ext <;> simp <;> omega
  rwa [heq] at hmem

private lemma reachIn_k_neg_one_zero {k : ℕ} (hk : 2 ≤ k) {d : ℤ}
    (hd1 : 1 ≤ d) (hdk : d < (k : ℤ)) :
    ReachIn k k ⟨-1, 0, 1, by right; omega⟩ ⟨-1, 0, d, by right; omega⟩ := by
  have h1 : ReachIn k (k - 2) ⟨-1, 0, 1, by right; omega⟩
      ⟨(k : ℤ) - 3, (k : ℤ) - 2, (k : ℤ) - 1, by right; omega⟩ :=
    (reachIn_shift_lt (k := k) (a := -1) (b := 0) (c := 1) le_rfl (by omega) (by omega)
      (k - 2) (by omega)).congr_right (by ext <;> simp <;> omega)
  have h2 : (kBonacciMismatchGraph k).Adj ⟨(k : ℤ) - 3, (k : ℤ) - 2, (k : ℤ) - 1, by right; omega⟩
      ⟨(k : ℤ) - 1, (k : ℤ) - 2, -1, by left; omega⟩ :=
    adj_congr (adj_boundary_lt (k := k) (a := (k : ℤ) - 3) (b := (k : ℤ) - 2) (by omega) (by omega)
      (by omega) (z := (k : ℤ) - 1) (by omega) (by omega)) rfl (by ext <;> simp; omega)
  have h3 : (kBonacciMismatchGraph k).Adj ⟨(k : ℤ) - 1, (k : ℤ) - 2, -1, by left; omega⟩
      ⟨-1, 0, d, by right; omega⟩ :=
    adj_congr (adj_boundary_gt (k := k) (b := (k : ℤ) - 2) (c := -1) le_rfl (by omega) (by omega)
      (z := d) (by omega) (by omega)) rfl (by ext <;> simp)
  have htot := (h1.step_right h2).step_right h3
  rwa [show k - 2 + 1 + 1 = k by omega] at htot

private lemma reachIn_k_neg_one_pair {k : ℕ} {x y : ℤ}
    (hx0 : 0 ≤ x) (hxy : x < y) (hyk : y < (k : ℤ)) :
    ReachIn k k ⟨-1, 0, x + 1, by right; omega⟩ ⟨-1, x, y, by right; omega⟩ := by
  let s₁ : ℕ := ((k : ℤ) - 2 - x).toNat; let xNat : ℕ := x.toNat
  have h1 : ReachIn k s₁ ⟨-1, 0, x + 1, by right; omega⟩
      ⟨(k : ℤ) - 3 - x, (k : ℤ) - 2 - x, (k : ℤ) - 1, by right; omega⟩ :=
    (reachIn_shift_lt (k := k) (a := -1) (b := 0) (c := x + 1) le_rfl (by omega) (by omega)
      s₁ (by omega)).congr_right (by ext <;> simp [s₁] <;> omega)
  have h2 : (kBonacciMismatchGraph k).Adj
      ⟨(k : ℤ) - 3 - x, (k : ℤ) - 2 - x, (k : ℤ) - 1, by right; omega⟩
      ⟨(k : ℤ) - 1 - x, (k : ℤ) - 2 - x, -1, by left; omega⟩ :=
    adj_congr (adj_boundary_lt (k := k) (a := (k : ℤ) - 3 - x) (b := (k : ℤ) - 2 - x) (by omega)
      (by omega) (by omega) (z := (k : ℤ) - 1 - x) (by omega) (by omega))
      rfl (by ext <;> simp; omega)
  have h3 : ReachIn k xNat ⟨(k : ℤ) - 1 - x, (k : ℤ) - 2 - x, -1, by left; omega⟩
      ⟨(k : ℤ) - 1, (k : ℤ) - 2, x - 1, by left; omega⟩ :=
    (reachIn_shift_gt (k := k) (a := (k : ℤ) - 1 - x) (b := (k : ℤ) - 2 - x) (c := -1)
      le_rfl (by omega) (by omega) xNat (by omega)).congr_right (by ext <;> simp [xNat] <;> omega)
  have h4 : (kBonacciMismatchGraph k).Adj ⟨(k : ℤ) - 1, (k : ℤ) - 2, x - 1, by left; omega⟩
      ⟨-1, x, y, by right; omega⟩ :=
    adj_congr (adj_boundary_gt (k := k) (b := (k : ℤ) - 2) (c := x - 1) (by omega) (by omega)
      (by omega) (z := y) (by omega) (by omega)) rfl (by ext <;> simp)
  have htot := ((h1.step_right h2).trans h3).step_right h4
  rwa [show s₁ + 1 + xNat + 1 = k by omega] at htot

private lemma reachIn_three_mul_k_lt {k : ℕ} (hk : 2 ≤ k) {a b c : ℤ}
    (ha : -1 ≤ a) (hab : a < b) (hbc : b < c) (hck : c < (k : ℤ)) :
    ReachIn k (3 * k) ⟨-1, 0, 1, by right; omega⟩ ⟨a, b, c, by right; omega⟩ := by
  by_cases ha_neg : a = -1
  · subst ha_neg
    have htot := ((reachIn_k_neg_one_zero hk (d := 1) le_rfl (by omega)).trans
      (reachIn_k_neg_one_zero hk (d := b + 1) (by omega) (by omega))).trans
      (reachIn_k_neg_one_pair (k := k) (x := b) (y := c) (by omega) hbc hck)
    rwa [show k + k + k = 3 * k by omega] at htot
  · let t : ℤ := a + 1; let x : ℤ := b - t; let y : ℤ := c - t
    let s₁ : ℕ := ((k : ℤ) - 2 - t - x).toNat; let xNat : ℕ := x.toNat; let tNat : ℕ := t.toNat
    have p1 := reachIn_k_neg_one_zero hk (d := t + 1) (by omega) (by omega)
    have p2 := reachIn_k_neg_one_pair (k := k) (x := t) (y := t + 1 + x)
      (by omega) (by omega) (by omega)
    have q1 : ReachIn k s₁ ⟨-1, t, t + 1 + x, by right; omega⟩
        ⟨(k : ℤ) - 3 - t - x, (k : ℤ) - 2 - x, (k : ℤ) - 1, by right; omega⟩ :=
      (reachIn_shift_lt (k := k) (a := -1) (b := t) (c := t + 1 + x) le_rfl (by omega)
        (by omega) s₁ (by omega)).congr_right (by ext <;> simp [s₁] <;> omega)
    have q2 : (kBonacciMismatchGraph k).Adj
        ⟨(k : ℤ) - 3 - t - x, (k : ℤ) - 2 - x, (k : ℤ) - 1, by right; omega⟩
        ⟨(k : ℤ) - 1 - x, (k : ℤ) - 2 - t - x, -1, by left; omega⟩ :=
      adj_congr (adj_boundary_lt (k := k) (a := (k : ℤ) - 3 - t - x) (b := (k : ℤ) - 2 - x)
        (by omega) (by omega) (by omega) (z := (k : ℤ) - 1 - x) (by omega) (by omega))
        rfl (by ext <;> simp; omega)
    have q3 : ReachIn k xNat ⟨(k : ℤ) - 1 - x, (k : ℤ) - 2 - t - x, -1, by left; omega⟩
        ⟨(k : ℤ) - 1, (k : ℤ) - 2 - t, x - 1, by left; omega⟩ :=
      (reachIn_shift_gt (k := k) (a := (k : ℤ) - 1 - x) (b := (k : ℤ) - 2 - t - x) (c := -1)
        le_rfl (by omega) (by omega) xNat (by omega)).congr_right (by ext <;> simp [xNat] <;> omega)
    have q4 : (kBonacciMismatchGraph k).Adj ⟨(k : ℤ) - 1, (k : ℤ) - 2 - t, x - 1, by left; omega⟩
        ⟨-1, x, y, by right; omega⟩ :=
      adj_congr (adj_boundary_gt (k := k) (b := (k : ℤ) - 2 - t) (c := x - 1) (by omega) (by omega)
        (by omega) (z := y) (by omega) (by omega)) rfl (by ext <;> simp)
    have q5 : ReachIn k tNat ⟨-1, x, y, by right; omega⟩ ⟨a, b, c, by right; omega⟩ :=
      (reachIn_shift_lt (k := k) (a := -1) (b := x) (c := y) le_rfl (by omega) (by omega)
        tNat (by omega)).congr_right (by ext <;> simp [tNat, t, x, y] <;> omega)
    have p3 := (((q1.step_right q2).trans q3).step_right q4).trans q5
    rw [show s₁ + 1 + xNat + 1 + tNat = k by omega] at p3
    have htot := (p1.trans p2).trans p3
    rwa [show k + k + k = 3 * k by omega] at htot

/-- Swap-class reachability in `kBonacciLift k`: for every `2 ≤ k`, every `n₀ ≥ 3 * k`, and every
`m : KBonacciMismatch k`, the `n₀`-th lifted image of `[-1, 0, 1]` contains either `.mismatch m`
or `.mismatch m.swap`. -/
theorem mem_or_swap_mem_iterate_kBonacciLift_init {k : ℕ} (hk : 2 ≤ k) {n₀ : ℕ}
    (hn₀ : 3 * k ≤ n₀) (m : KBonacciMismatch k) :
    KBonacciTile.mismatch m ∈
        (applyWord (kBonacciLift k))^[n₀] [.mismatch ⟨-1, 0, 1, by right; omega⟩] ∨
      KBonacciTile.mismatch m.swap ∈
        (applyWord (kBonacciLift k))^[n₀] [.mismatch ⟨-1, 0, 1, by right; omega⟩] := by
  change ReachIn k n₀ _ m ∨ ReachIn k n₀ _ m.swap
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n₀ = 3 * k + d := ⟨n₀ - 3 * k, by omega⟩
  clear hn₀; induction d generalizing m with
  | zero =>
    rw [Nat.add_zero]; rcases m.hvalid with ⟨hc, h1, h2, ha⟩ | ⟨ha, h1, h2, hc⟩
    · exact Or.inr ((reachIn_three_mul_k_lt hk hc h1 h2 ha).congr_right (by ext <;> simp))
    · exact Or.inl ((reachIn_three_mul_k_lt hk ha h1 h2 hc).congr_right (by ext <;> simp))
  | succ d ih =>
    obtain ⟨w, hw⟩ := (bijective_kBonacciCycleCover k).2 m
    have hadj_w : (kBonacciMismatchGraph k).Adj w m := by
      rw [← hw]; exact (cycleCover_iff.mp (cycleCover_kBonacciCycleCover k)).2 w
    have hadj_sw : (kBonacciMismatchGraph k).Adj w.swap m.swap := by
      rw [← hw, ← kBonacciCycleCover_swap]
      exact (cycleCover_iff.mp (cycleCover_kBonacciCycleCover k)).2 w.swap
    rcases ih w with h_w | h_sw
    · exact Or.inl (by rw [← Nat.add_assoc]; exact h_w.step_right hadj_w)
    · exact Or.inr (by rw [← Nat.add_assoc]; exact h_sw.step_right hadj_sw)

end SwapClassReachability

/-! ### 2. Block Concatenation and Exponential Mismatch Contraction -/

section BlockConcatAndContraction

private def cumLen {β : Type*} (B : ℕ → List β) (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, (B i).length

private lemma cumLen_zero {β : Type*} (B : ℕ → List β) : cumLen B 0 = 0 := by simp [cumLen]

private lemma cumLen_succ {β : Type*} (B : ℕ → List β) (r : ℕ) :
    cumLen B (r + 1) = cumLen B r + (B r).length := by simp [cumLen, Finset.sum_range_succ]

private lemma cumLen_add {β : Type*} (B : ℕ → List β) (a b : ℕ) :
    cumLen B (a + b) = cumLen B a + cumLen (fun i ↦ B (a + i)) b := by
  induction b with
  | zero => simp [cumLen_zero]
  | succ b ih => rw [← Nat.add_assoc, cumLen_succ, ih, cumLen_succ, Nat.add_assoc]

private lemma cumLen_strictMono {β : Type*} {B : ℕ → List β} (hB : ∀ r : ℕ, B r ≠ []) :
    StrictMono (cumLen B) :=
  strictMono_nat_of_lt_succ fun r ↦ by
    rw [cumLen_succ]; exact Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil (hB r))

private lemma exists_lt_cumLen_succ {β : Type*} {B : ℕ → List β} (hB : ∀ r : ℕ, B r ≠ [])
    (k : ℕ) : ∃ r : ℕ, k < cumLen B (r + 1) :=
  ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) ((cumLen_strictMono hB).id_le (k + 1))⟩

private def blockIdx {β : Type*} (B : ℕ → List β) (hB : ∀ r : ℕ, B r ≠ []) (k : ℕ) : ℕ :=
  Nat.find (exists_lt_cumLen_succ hB k)

private lemma blockIdx_bounds {β : Type*} {B : ℕ → List β} (hB : ∀ r : ℕ, B r ≠ []) (k : ℕ) :
    cumLen B (blockIdx B hB k) ≤ k ∧ k < cumLen B (blockIdx B hB k + 1) := by
  refine ⟨?_, Nat.find_spec (exists_lt_cumLen_succ hB k)⟩
  cases hr : blockIdx B hB k with
  | zero => simp [cumLen_zero]
  | succ r' =>
    have := Nat.find_min (exists_lt_cumLen_succ hB k) (show r' < blockIdx B hB k by omega); omega

private lemma blockIdx_eq_of_bounds {β : Type*} {B : ℕ → List β} (hB : ∀ r : ℕ, B r ≠ [])
    {r k : ℕ} (h1 : cumLen B r ≤ k) (h2 : k < cumLen B (r + 1)) : blockIdx B hB k = r := by
  obtain ⟨hb1, hb2⟩ := blockIdx_bounds hB k
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := (cumLen_strictMono hB).monotone (by omega : blockIdx B hB k + 1 ≤ r); omega
  · have := (cumLen_strictMono hB).monotone (by omega : r + 1 ≤ blockIdx B hB k); omega

private def concatBlocks {β : Type*} (B : ℕ → List β) (hB : ∀ r : ℕ, B r ≠ []) (k : ℕ) : β :=
  (B (blockIdx B hB k))[k - cumLen B (blockIdx B hB k)]'(by
    have hb := blockIdx_bounds hB k; rw [cumLen_succ] at hb; omega)

private lemma concatBlocks_eq_getElem {β : Type*} {B : ℕ → List β} (hB : ∀ r : ℕ, B r ≠ [])
    {r k : ℕ} (h1 : cumLen B r ≤ k) (h2 : k < cumLen B (r + 1))
    (hk : k - cumLen B r < (B r).length) : concatBlocks B hB k = (B r)[k - cumLen B r] := by
  have heq := blockIdx_eq_of_bounds hB h1 h2
  dsimp only [concatBlocks]; generalize_proofs hp; revert hp hk; rw [heq]; intros; rfl

private lemma infSlice_concatBlocks_zero {β : Type*} {B : ℕ → List β} (hB : ∀ r : ℕ, B r ≠ [])
    (R : ℕ) : infSlice (concatBlocks B hB) 0 (cumLen B R) = (List.range R).flatMap B := by
  induction R with
  | zero => simp [cumLen_zero]
  | succ R ih =>
    rw [cumLen_succ, infSlice_add, zero_add, ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]
    congr 1; refine List.ext_getElem (by simp) fun j _ hj ↦ ?_
    rw [getElem_infSlice, concatBlocks_eq_getElem hB (Nat.le_add_right _ _)
      (by rw [cumLen_succ]; omega) (by omega)]; simp

private def IsSliceRealization {α : Type*} (G : ℕ → List α) (u : ℕ → α) (K : ℕ) : Prop :=
  ∀ R : ℕ, (List.range R).flatMap G = infSlice u K (cumLen G R)

private lemma concatBlocks_of_isSliceRealization {α : Type*} {G : ℕ → List α}
    (hG : ∀ r : ℕ, G r ≠ []) {u : ℕ → α} {K : ℕ} (hS : IsSliceRealization G u K) :
    concatBlocks G hG = fun j ↦ u (j + K) := by
  funext i; let R := i + 1
  have hL : i < cumLen G R := lt_of_lt_of_le (Nat.lt_succ_self i) ((cumLen_strictMono hG).id_le R)
  have hi := congrArg (·[i]?) ((infSlice_concatBlocks_zero hG R).trans (hS R))
  rw [List.getElem?_eq_getElem (by simp [hL]), List.getElem?_eq_getElem (by simp [hL]),
    getElem_infSlice, getElem_infSlice, zero_add, Nat.add_comm] at hi
  exact Option.some.inj hi

private lemma isSliceRealization_concatBlocks {α β : Type*} {D : ℕ → List β}
    (hD : ∀ m : ℕ, D m ≠ []) (f : β → List α)
    (hf : ∀ k : ℕ, f (concatBlocks D hD k) ≠ []) {u : ℕ → α} {K : ℕ}
    (hS : IsSliceRealization (fun m ↦ (D m).flatMap f) u K) :
    IsSliceRealization (fun k ↦ f (concatBlocks D hD k)) u K := by
  have heq : concatBlocks (fun k ↦ f (concatBlocks D hD k)) hf = fun j ↦ u (j + K) := by
    funext i; let N := i + 1
    have hflat : ∀ M : ℕ, (List.range M).flatMap (fun k ↦ f (concatBlocks D hD k)) =
        (infSlice (concatBlocks D hD) 0 M).flatMap f := fun M ↦ by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
          infSlice_add, zero_add, infSlice_one, List.flatMap_append, List.flatMap_singleton]
    have hs : (List.range (cumLen D N)).flatMap (fun k ↦ f (concatBlocks D hD k)) =
        infSlice u K (cumLen (fun m ↦ (D m).flatMap f) N) := by
      rw [hflat (cumLen D N), infSlice_concatBlocks_zero hD N, List.flatMap_assoc]; exact hS N
    have hlen : cumLen (fun k ↦ f (concatBlocks D hD k)) (cumLen D N) =
        cumLen (fun m ↦ (D m).flatMap f) N := by
      simpa using congrArg List.length ((infSlice_concatBlocks_zero hf (cumLen D N)).trans hs)
    rw [← hlen] at hs
    have hL : i < cumLen (fun k ↦ f (concatBlocks D hD k)) (cumLen D N) :=
      lt_of_lt_of_le (Nat.lt_succ_self i)
        (((cumLen_strictMono hD).id_le N).trans ((cumLen_strictMono hf).id_le (cumLen D N)))
    have hi := congrArg (·[i]?) ((infSlice_concatBlocks_zero hf (cumLen D N)).trans hs)
    rw [List.getElem?_eq_getElem (by simp [hL]), List.getElem?_eq_getElem (by simp [hL]),
      getElem_infSlice, getElem_infSlice, zero_add, Nat.add_comm] at hi
    exact Option.some.inj hi
  intro R; rw [← infSlice_concatBlocks_zero hf R, heq]
  exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp [Nat.add_comm]

private lemma applyWord_iterate_infSlice_shift {α : Type*} {φ : α → List α} {u : ℕ → α}
    (hu : IsFixedPoint φ u) (d K R : ℕ) :
    (applyWord φ)^[d] (infSlice u K R) =
      infSlice u (((applyWord φ)^[d] (infSlice u 0 K)).length)
        (((applyWord φ)^[d] (infSlice u K R)).length) := by
  have hzero : ∀ m N : ℕ, (applyWord φ)^[m] (infSlice u 0 N) =
      infSlice u 0 (((applyWord φ)^[m] (infSlice u 0 N)).length) := fun m ↦ by
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro N
      let L := ((applyWord φ)^[m] (infSlice u 0 N)).length
      have hstep : (applyWord φ)^[m + 1] (infSlice u 0 N) = infSlice u 0 (blockStart φ u L) := by
        rw [iterate_succ_apply', ih N, hu.applyWord_infSlice]
      have hlen := congrArg List.length hstep; rw [length_infSlice] at hlen; rwa [← hlen] at hstep
  have hfull := hzero d (K + R)
  rw [infSlice_add, zero_add, applyWord_iterate_append, List.length_append,
    infSlice_add, zero_add, ← hzero d K] at hfull
  exact List.append_cancel_left hfull

private lemma isSliceRealization_applyWord_iterate {α : Type*} {φ : α → List α}
    {G : ℕ → List α} {u : ℕ → α} (hu : IsFixedPoint φ u) {K : ℕ}
    (hS : IsSliceRealization G u K) (d : ℕ) :
    IsSliceRealization (fun r ↦ (applyWord φ)^[d] (G r)) u
      (((applyWord φ)^[d] (infSlice u 0 K)).length) := by
  intro R
  have hhom : (List.range R).flatMap (fun r ↦ (applyWord φ)^[d] (G r)) =
      (applyWord φ)^[d] ((List.range R).flatMap G) := by
    induction R with
    | zero => simp
    | succ R ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
        List.flatMap_append, List.flatMap_singleton, applyWord_iterate_append]
  have hlen : ((applyWord φ)^[d] (infSlice u K (cumLen G R))).length =
      cumLen (fun r ↦ (applyWord φ)^[d] (G r)) R := by
    rw [← hS R, ← hhom]; clear hhom hS
    induction R with
    | zero => simp [cumLen_zero]
    | succ R ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        cumLen_succ, ih]
  rw [hhom, hS R, applyWord_iterate_infSlice_shift hu d K (cumLen G R), hlen]

private def isMismatchTile {k : ℕ} : KBonacciTile k → Bool
  | .coinc _ => false | .mismatch _ => true

private def mismatchTopLen {k : ℕ} (w : List (KBonacciTile k)) : ℕ :=
  ((w.filter isMismatchTile).map fun t ↦ t.toPair.1.length).sum

private lemma mismatchTopLen_append {k : ℕ} (w₁ w₂ : List (KBonacciTile k)) :
    mismatchTopLen (w₁ ++ w₂) = mismatchTopLen w₁ + mismatchTopLen w₂ := by
  simp [mismatchTopLen, List.filter_append, List.map_append, List.sum_append]

private lemma mismatchTopLen_iterate_coinc {k : ℕ} (m : ℕ) (a : Fin k) :
    mismatchTopLen ((applyWord (kBonacciLift k))^[m] [.coinc a]) = 0 := by
  rw [show ([KBonacciTile.coinc a] : List (KBonacciTile k)) = [a].map KBonacciTile.coinc from rfl,
    applyWord_kBonacciLift_iterate_coinc]
  generalize (applyWord (kBonacciSubst k))^[m] [a] = v
  induction v with | nil => rfl | cons b vs ih => simpa [mismatchTopLen, isMismatchTile] using ih

private lemma count_mismatchTile_le_mismatchTopLen {k : ℕ} :
    ∀ w : List (KBonacciTile k), (w.filter isMismatchTile).length ≤ mismatchTopLen w
  | [] => by simp [mismatchTopLen]
  | t :: ts => by
    have hpos : 1 ≤ t.toPair.1.length := List.length_pos_of_ne_nil (isBalancedPair_toPair t).1
    have ih := count_mismatchTile_le_mismatchTopLen ts
    simp only [mismatchTopLen, List.filter_cons] at ih ⊢
    cases h : isMismatchTile t <;> simp_all; omega

private lemma length_applyWord_iterate_le_mul {α : Type*} {φ : α → List α} {c₀ : ℕ}
    (hc₀ : ∀ (n : ℕ) (a b : α),
      ((applyWord φ)^[n] [a]).length ≤ c₀ * ((applyWord φ)^[n] [b]).length)
    (d : ℕ) (v : List α) (b : α) :
    ((applyWord φ)^[d] v).length ≤ v.length * c₀ * ((applyWord φ)^[d] [b]).length := by
  induction v with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, show a :: t = [a] ++ t from rfl, applyWord_iterate_append,
      List.length_append]
    calc ((applyWord φ)^[d] [a]).length + ((applyWord φ)^[d] t).length
        ≤ c₀ * ((applyWord φ)^[d] [b]).length +
            t.length * c₀ * ((applyWord φ)^[d] [b]).length := Nat.add_le_add (hc₀ d a b) ih
      _ = (t.length + 1) * c₀ * ((applyWord φ)^[d] [b]).length := by ring

private lemma mismatchTopLen_iterate_list_le {k m : ℕ} {θ : ℝ}
    (hbound : ∀ t : KBonacciTile k,
      (mismatchTopLen ((applyWord (kBonacciLift k))^[m] [t]) : ℝ) ≤
        θ * (((applyWord (kBonacciSubst k))^[m] t.toPair.1).length : ℝ)) :
    ∀ w : List (KBonacciTile k),
      (mismatchTopLen ((applyWord (kBonacciLift k))^[m] w) : ℝ) ≤
        θ * (((applyWord (kBonacciSubst k))^[m] ((w.map KBonacciTile.toPair).flatMap
          Prod.fst)).length : ℝ)
  | [] => by simp [mismatchTopLen]
  | t :: ts => by
    rw [show t :: ts = [t] ++ ts from rfl, applyWord_iterate_append, mismatchTopLen_append,
      Nat.cast_add, List.map_append, List.flatMap_append, List.map_singleton,
      List.flatMap_singleton, applyWord_iterate_append, List.length_append, Nat.cast_add, mul_add]
    exact add_le_add (hbound t) (mismatchTopLen_iterate_list_le hbound ts)

private lemma exists_kBonacciLift_mismatch_contraction {k : ℕ} (hk : 2 ≤ k)
    {c₀ : ℕ} (hc₀_pos : 0 < c₀)
    (hc₀ : ∀ (n : ℕ) (a b : Fin k),
      ((applyWord (kBonacciSubst k))^[n] [a]).length ≤
        c₀ * ((applyWord (kBonacciSubst k))^[n] [b]).length)
    {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ 3 * k ≤ n₀ ∧
      ∀ t : KBonacciTile k,
        (mismatchTopLen ((applyWord (kBonacciLift k))^[n₀] [t]) : ℝ) ≤
          η * (((applyWord (kBonacciSubst k))^[n₀] t.toPair.1).length : ℝ) := by
  let z : Fin k := ⟨0, by omega⟩
  let K₁ : ℕ := Finset.univ.sup fun t : KBonacciTile k ↦
    (applyWord (kBonacciSubst k) t.toPair.1).length
  have hK₁_pos : 1 ≤ K₁ := lt_of_lt_of_le
    (List.length_pos_of_ne_nil
      ((isNonErasing_kBonacciSubst k).applyWord_ne_nil (isBalancedPair_toPair (.coinc z)).1))
    (Finset.le_sup (f := fun t : KBonacciTile k ↦ (applyWord (kBonacciSubst k) t.toPair.1).length)
      (Finset.mem_univ (KBonacciTile.coinc z)))
  let M : ℕ := K₁ * c₀ + 1
  have hM2 : 2 ≤ M := by have := Nat.mul_pos hK₁_pos hc₀_pos; omega
  let ρ : ℝ := 1 - 1 / (M : ℝ)
  have hρ_nonneg : 0 ≤ ρ := by
    linarith [div_le_one_of_le₀ (show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast (by omega : 1 ≤ M))
      (by positivity)]
  have hρ_lt : ρ < 1 := by linarith [show (0 : ℝ) < 1 / (M : ℝ) by positivity]
  have hdecay : ∀ m : ℕ, ∀ t : KBonacciTile k,
      (mismatchTopLen ((applyWord (kBonacciLift k))^[m] [t]) : ℝ) ≤
        ρ ^ m * (((applyWord (kBonacciSubst k))^[m] t.toPair.1).length : ℝ) := by
    intro m; induction m with
    | zero =>
      intro t; simp only [pow_zero, one_mul, iterate_zero_apply]
      have hle : mismatchTopLen [t] ≤ t.toPair.1.length := by
        simp only [mismatchTopLen, List.filter_cons, List.filter_nil]
        cases isMismatchTile t <;> simp
      exact_mod_cast hle
    | succ m ih =>
      intro t; obtain ⟨rest, hrest⟩ := head_kBonacciLift_eq_coinc_zero hk t
      have hcons : KBonacciTile.coinc z :: rest = [.coinc z] ++ rest := rfl
      rw [iterate_succ_apply, applyWord_singleton, hrest, hcons, applyWord_iterate_append,
        mismatchTopLen_append, mismatchTopLen_iterate_coinc, zero_add]
      have hb := mismatchTopLen_iterate_list_le ih rest
      have hlen_sum : ((applyWord (kBonacciSubst k))^[m] [z]).length +
          ((applyWord (kBonacciSubst k))^[m]
            ((rest.map KBonacciTile.toPair).flatMap Prod.fst)).length =
          ((applyWord (kBonacciSubst k))^[m + 1] t.toPair.1).length := by
        obtain ⟨hfst1, _⟩ := flatMap_iterate_kBonacciLift 1 [t]
        simp only [iterate_one, applyWord_singleton, List.map_singleton,
          List.flatMap_singleton] at hfst1
        rw [hrest, hcons, List.map_append, List.flatMap_append, List.map_singleton,
          List.flatMap_singleton, KBonacciTile.toPair_coinc] at hfst1
        have h2 := congrArg (fun v ↦ ((applyWord (kBonacciSubst k))^[m] v).length) hfst1
        rwa [applyWord_iterate_append, List.length_append, ← iterate_succ_apply] at h2
      have hM_bound : ((applyWord (kBonacciSubst k))^[m + 1] t.toPair.1).length ≤
          M * ((applyWord (kBonacciSubst k))^[m] [z]).length := by
        rw [iterate_succ_apply]
        calc ((applyWord (kBonacciSubst k))^[m] (applyWord (kBonacciSubst k) t.toPair.1)).length
            ≤ (applyWord (kBonacciSubst k) t.toPair.1).length * c₀ *
                ((applyWord (kBonacciSubst k))^[m] [z]).length :=
              length_applyWord_iterate_le_mul hc₀ m _ z
          _ ≤ K₁ * c₀ * ((applyWord (kBonacciSubst k))^[m] [z]).length := Nat.mul_le_mul_right _
              (Nat.mul_le_mul_right c₀ (Finset.le_sup
                (f := fun s : KBonacciTile k ↦ (applyWord (kBonacciSubst k) s.toPair.1).length)
                (Finset.mem_univ t)))
          _ ≤ M * ((applyWord (kBonacciSubst k))^[m] [z]).length :=
              Nat.mul_le_mul_right _ (Nat.le_succ _)
      have hM_real : (((applyWord (kBonacciSubst k))^[m + 1] t.toPair.1).length : ℝ) / (M : ℝ) ≤
          (((applyWord (kBonacciSubst k))^[m] [z]).length : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ)), mul_comm]
        exact_mod_cast hM_bound
      have hrem : (((applyWord (kBonacciSubst k))^[m]
            ((rest.map KBonacciTile.toPair).flatMap Prod.fst)).length : ℝ) ≤
          ρ * (((applyWord (kBonacciSubst k))^[m + 1] t.toPair.1).length : ℝ) := by
        have hsumR : (((applyWord (kBonacciSubst k))^[m] [z]).length : ℝ) +
            (((applyWord (kBonacciSubst k))^[m]
              ((rest.map KBonacciTile.toPair).flatMap Prod.fst)).length : ℝ) =
            (((applyWord (kBonacciSubst k))^[m + 1] t.toPair.1).length : ℝ) := by
          exact_mod_cast hlen_sum
        have hexp : ρ * (((applyWord (kBonacciSubst k))^[m + 1] t.toPair.1).length : ℝ) =
            (((applyWord (kBonacciSubst k))^[m + 1] t.toPair.1).length : ℝ) -
              (((applyWord (kBonacciSubst k))^[m + 1] t.toPair.1).length : ℝ) / (M : ℝ) := by
          dsimp only [ρ]; ring
        linarith
      calc (mismatchTopLen ((applyWord (kBonacciLift k))^[m] rest) : ℝ)
          ≤ ρ ^ m * (((applyWord (kBonacciSubst k))^[m]
              ((rest.map KBonacciTile.toPair).flatMap Prod.fst)).length : ℝ) := hb
        _ ≤ ρ ^ m * (ρ * (((applyWord (kBonacciSubst k))^[m + 1] t.toPair.1).length : ℝ)) :=
            mul_le_mul_of_nonneg_left hrem (pow_nonneg hρ_nonneg m)
        _ = ρ ^ (m + 1) * (((applyWord (kBonacciSubst k))^[m + 1] t.toPair.1).length : ℝ) := by
            rw [pow_succ]; ring
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one hη hρ_lt
  let n₀ : ℕ := max (3 * k) (max 1 m₀)
  refine ⟨n₀, (le_max_left 1 m₀).trans (le_max_right _ _), le_max_left _ _, fun t ↦ ?_⟩
  have hm₀_le : m₀ ≤ n₀ := (le_max_right 1 m₀).trans (le_max_right _ _)
  exact (hdecay n₀ t).trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_of_le_one hρ_nonneg hρ_lt.le hm₀_le).trans hm₀.le) (Nat.cast_nonneg _))

private lemma prefix_mismatch_tile_card_le {k L_max n₀ : ℕ}
    (hL_max : ∀ t : KBonacciTile k, t.toPair.1.length ≤ L_max) {η : ℝ} (hη : 0 < η)
    (hn₀_mis : ∀ t : KBonacciTile k,
      (mismatchTopLen ((applyWord (kBonacciLift k))^[n₀] [t]) : ℝ) ≤
        η * (((applyWord (kBonacciSubst k))^[n₀] t.toPair.1).length : ℝ))
    (w : ℕ → KBonacciTile k) {B : ℕ → List (KBonacciTile k)} (hB : ∀ r : ℕ, B r ≠ [])
    (hB_def : ∀ r : ℕ, B r = (applyWord (kBonacciLift k))^[n₀] [w r]) (N : ℕ) :
    let B_max := Finset.univ.sup fun t : KBonacciTile k ↦
      ((applyWord (kBonacciLift k))^[n₀] [t]).length
    (((Finset.range N).filter fun l ↦ isMismatchTile (concatBlocks B hB l)).card : ℝ) ≤
      η * (L_max : ℝ) * ((N : ℝ) + (B_max : ℝ)) := by
  intro B_max
  let R := blockIdx B hB N
  obtain ⟨hb1, hR2⟩ := blockIdx_bounds hB N
  have hsub : ((Finset.range N).filter fun l ↦ isMismatchTile (concatBlocks B hB l)) ⊆
      (Finset.range (cumLen B (R + 1))).filter fun l ↦ isMismatchTile (concatBlocks B hB l) :=
    Finset.filter_subset_filter _ (Finset.range_mono hR2.le)
  have hcard_eq :
      ((Finset.range (cumLen B (R + 1))).filter
          fun l ↦ isMismatchTile (concatBlocks B hB l)).card =
      (((List.range (R + 1)).flatMap B).filter isMismatchTile).length := by
    rw [← infSlice_concatBlocks_zero hB (R + 1)]
    generalize cumLen B (R + 1) = M; induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.range_add_one, Finset.filter_insert, infSlice_add, zero_add, infSlice_one,
        List.filter_append, List.length_append, ← ih]
      cases h : isMismatchTile (concatBlocks B hB M)
      · simp [h]
      · simp only [h, ↓reduceIte, List.filter_cons, List.filter_nil, List.length_singleton]
        exact Finset.card_insert_of_notMem (by simp)
  have hflat_len : ∀ l : List (KBonacciTile k),
      ((l.map KBonacciTile.toPair).flatMap Prod.fst).length ≤ L_max * l.length := by
    intro l; induction l with
    | nil => simp
    | cons t ts iht =>
      rw [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons]
      calc t.toPair.1.length + ((ts.map KBonacciTile.toPair).flatMap Prod.fst).length
          ≤ L_max + L_max * ts.length := Nat.add_le_add (hL_max t) iht
        _ = L_max * (ts.length + 1) := by ring
  have hlist_le : ∀ m : ℕ,
      ((((List.range m).flatMap B).filter isMismatchTile).length : ℝ) ≤
        η * (L_max : ℝ) * (cumLen B m : ℝ) := fun m ↦ by
    induction m with
    | zero => simp [cumLen_zero]
    | succ m ihm =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.filter_append,
        List.length_append, Nat.cast_add, cumLen_succ, Nat.cast_add, mul_add]
      refine add_le_add ihm ?_
      have hc1 := count_mismatchTile_le_mismatchTopLen (B m)
      have hc2 : (mismatchTopLen (B m) : ℝ) ≤
          η * (((applyWord (kBonacciSubst k))^[n₀] (w m).toPair.1).length : ℝ) := by
        rw [hB_def m]; exact hn₀_mis (w m)
      have hc3 : ((applyWord (kBonacciSubst k))^[n₀] (w m).toPair.1).length ≤
          L_max * (B m).length := by
        obtain ⟨hfst, _⟩ := flatMap_iterate_kBonacciLift n₀ [w m]
        simp only [List.map_singleton, List.flatMap_singleton] at hfst
        rw [← hB_def m] at hfst; rw [← hfst]; exact hflat_len (B m)
      calc (((B m).filter isMismatchTile).length : ℝ)
          ≤ (mismatchTopLen (B m) : ℝ) := Nat.cast_le.mpr hc1
        _ ≤ η * ((L_max * (B m).length : ℕ) : ℝ) :=
            hc2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc3) hη.le)
        _ = η * (L_max : ℝ) * ((B m).length : ℝ) := by push_cast; ring
  have hBR_le : (B R).length ≤ B_max := by
    rw [hB_def R]
    exact Finset.le_sup (f := fun t : KBonacciTile k ↦
      ((applyWord (kBonacciLift k))^[n₀] [t]).length) (Finset.mem_univ (w R))
  have hcum_le : cumLen B (R + 1) ≤ N + B_max := by
    have hcs := cumLen_succ B R; change cumLen B R ≤ N at hb1; omega
  calc (((Finset.range N).filter fun l ↦ isMismatchTile (concatBlocks B hB l)).card : ℝ)
      ≤ (((Finset.range (cumLen B (R + 1))).filter
          fun l ↦ isMismatchTile (concatBlocks B hB l)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ = ((((List.range (R + 1)).flatMap B).filter isMismatchTile).length : ℝ) := by rw [hcard_eq]
    _ ≤ η * (L_max : ℝ) * (cumLen B (R + 1) : ℝ) := hlist_le (R + 1)
    _ ≤ η * (L_max : ℝ) * ((N : ℝ) + (B_max : ℝ)) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcum_le) (by positivity)

end BlockConcatAndContraction

/-! ### 3. Strong Echoing of `kBonacciWord` and Transcendence Corollaries -/

section StrongEchoingAndTranscendence

private lemma exists_mismatch_enumerator {k : ℕ} {w' : ℕ → KBonacciTile k} {G : ℕ}
    (h0 : isMismatchTile (w' 0) = false)
    (hgap : ∀ a : ℕ, ∃ m : ℕ, a < m ∧ m ≤ a + G ∧ isMismatchTile (w' m) = true) :
    ∃ (idx : ℕ → ℕ) (mSeq : ℕ → KBonacciMismatch k),
      0 < idx 0 ∧ idx 0 ≤ G ∧ StrictMono idx ∧ (∀ q : ℕ, idx (q + 1) ≤ idx q + G) ∧
      (∀ q : ℕ, w' (idx q) = .mismatch (mSeq q)) ∧
      (∀ m : ℕ, isMismatchTile (w' m) = true → ∃ q : ℕ, idx q = m) := by
  have hex : ∀ a : ℕ, ∃ m : ℕ, a < m ∧ isMismatchTile (w' m) = true := fun a ↦ by
    obtain ⟨m, hm1, _, hm3⟩ := hgap a; exact ⟨m, hm1, hm3⟩
  let nextMis : ℕ → ℕ := fun a ↦ Nat.find (hex a)
  have hspec : ∀ a : ℕ, a < nextMis a ∧ isMismatchTile (w' (nextMis a)) = true :=
    fun a ↦ Nat.find_spec (hex a)
  have hmin : ∀ a m : ℕ, m < nextMis a → ¬ (a < m ∧ isMismatchTile (w' m) = true) :=
    fun a _ hm ↦ Nat.find_min (hex a) hm
  have hle_gap : ∀ a : ℕ, nextMis a ≤ a + G := fun a ↦ by
    obtain ⟨m, hm1, hm2, hm3⟩ := hgap a; exact (Nat.find_min' (hex a) ⟨hm1, hm3⟩).trans hm2
  let idx : ℕ → ℕ := Nat.rec (nextMis 0) fun _ prev ↦ nextMis prev
  have hidx_zero : idx 0 = nextMis 0 := rfl
  have hidx_succ : ∀ q : ℕ, idx (q + 1) = nextMis (idx q) := fun _ ↦ rfl
  have hstrict : StrictMono idx := strictMono_nat_of_lt_succ fun q ↦ (hspec (idx q)).1
  have hmis_idx : ∀ q : ℕ, isMismatchTile (w' (idx q)) = true := fun q ↦ by
    cases q with | zero => exact (hspec 0).2 | succ q' => exact (hspec (idx q')).2
  let mSeq : ℕ → KBonacciMismatch k := fun q ↦
    match ht : w' (idx q) with
    | .mismatch m => m
    | .coinc a => False.elim (by have := hmis_idx q; rw [ht] at this; simp [isMismatchTile] at this)
  have hmSeq : ∀ q : ℕ, w' (idx q) = .mismatch (mSeq q) := fun q ↦ by
    dsimp only [mSeq]; split
    · rename_i m ht; exact ht
    · rename_i a ht; have := hmis_idx q; rw [ht] at this; simp [isMismatchTile] at this
  refine ⟨idx, mSeq, (hspec 0).1, by rw [hidx_zero]; simpa using hle_gap 0, hstrict,
    fun q ↦ hle_gap (idx q), hmSeq, fun m hm ↦ ?_⟩
  have hcov : ∀ Q : ℕ, m < idx Q → ∃ q : ℕ, idx q = m := fun Q ↦ by
    induction Q with
    | zero =>
      intro hlt
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by subst hm0; simp [h0] at hm
      exact False.elim (hmin 0 m hlt ⟨hm_pos, hm⟩)
    | succ q ih =>
      intro hlt
      rcases lt_trichotomy m (idx q) with hlt_q | rfl | hgt_q
      · exact ih hlt_q
      · exact ⟨q, rfl⟩
      · exact False.elim (hmin (idx q) m hlt ⟨hgt_q, hm⟩)
  exact hcov (m + 1) (lt_of_lt_of_le (Nat.lt_succ_self m) (hstrict.id_le (m + 1)))

/-- For every `2 ≤ k`, the infinite `k`-bonacci word `kBonacciWord k hk` is strongly echoing. -/
theorem isStronglyEchoing_kBonacciWord {k : ℕ} (hk : 2 ≤ k) :
    IsStronglyEchoing (kBonacciWord k hk) := by
  rw [isStronglyEchoing_iff]; intro ε hε
  let z : Fin k := ⟨0, by omega⟩
  let m_init : KBonacciMismatch k := ⟨-1, 0, 1, by right; omega⟩
  have hneφ : IsNonErasing (kBonacciSubst k) := isNonErasing_kBonacciSubst k
  have hneL : IsNonErasing (kBonacciLift k) := isNonErasing_kBonacciLift k
  have hfp : IsFixedPoint (kBonacciSubst k) (kBonacciWord k hk) := isFixedPoint_kBonacciWord hk
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := (isPrimitive_kBonacciSubst hk).exists_length_ratio_bound
  let L_max : ℕ := max 1 (Finset.univ.sup fun t : KBonacciTile k ↦ t.toPair.1.length)
  have hL_max_pos : 1 ≤ L_max := le_max_left _ _
  have hL_max_ge : ∀ t : KBonacciTile k, t.toPair.1.length ≤ L_max := fun t ↦
    (Finset.le_sup (f := fun s : KBonacciTile k ↦ s.toPair.1.length)
      (Finset.mem_univ t)).trans (le_max_right _ _)
  let η : ℝ := ε / (4 * (L_max : ℝ) ^ 2 * (c₀ : ℝ) ^ 2)
  have hη_pos : 0 < η := by positivity
  obtain ⟨n₀, hn₀_1, hn₀_3k, hn₀_mis⟩ :=
    exists_kBonacciLift_mismatch_contraction hk hc₀_pos hc₀ hη_pos
  let w : ℕ → KBonacciTile k := fun r ↦ kBonacciCoding k (kBonacciWord k hk r)
  let B : ℕ → List (KBonacciTile k) := fun r ↦ (applyWord (kBonacciLift k))^[n₀] [w r]
  have hB : ∀ r : ℕ, B r ≠ [] := fun r ↦ hneL.applyWord_iterate_ne_nil n₀ (List.cons_ne_nil _ [])
  let w' : ℕ → KBonacciTile k := concatBlocks B hB
  let B_max : ℕ := Finset.univ.sup fun t : KBonacciTile k ↦
    ((applyWord (kBonacciLift k))^[n₀] [t]).length
  have hB_le : ∀ r : ℕ, (B r).length ≤ B_max := fun r ↦
    Finset.le_sup (f := fun t : KBonacciTile k ↦ ((applyWord (kBonacciLift k))^[n₀] [t]).length)
      (Finset.mem_univ (w r))
  have hB_max_pos : 1 ≤ B_max := lt_of_lt_of_le (List.length_pos_of_ne_nil (hB 0)) (hB_le 0)
  have hS_w1 : IsSliceRealization (fun r ↦ (w r).toPair.1) (kBonacciWord k hk) 0 := fun R ↦ by
    have hcum : cumLen (fun r ↦ (w r).toPair.1) R =
        blockStart (kBonacciSubst k) (kBonacciWord k hk) R := by
      rw [blockStart_def]
      exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [w]; rw [toPair_fst_kBonacciCoding]
    rw [hcum]; clear hcum
    induction R with
    | zero => simp [blockStart_zero]
    | succ R ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih, blockStart_succ,
        infSlice_add, zero_add]
      congr 1; exact congrArg Prod.fst (kBonacciCoding_toPair_eq_infSlices hk R)
  have hS_w2 : IsSliceRealization (fun r ↦ (w r).toPair.2) (kBonacciWord k hk) 1 := fun R ↦ by
    have hcum : cumLen (fun r ↦ (w r).toPair.2) R =
        blockStart (kBonacciSubst k) (kBonacciWord k hk) R := by
      rw [blockStart_def]
      exact Finset.sum_congr rfl fun r _ ↦ by
        dsimp only [w]; rw [← (kBonacciCoding k _).toPair_length_eq, toPair_fst_kBonacciCoding]
    rw [hcum]; clear hcum
    induction R with
    | zero => simp [blockStart_zero]
    | succ R ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih, blockStart_succ,
        infSlice_add, Nat.add_comm 1 (blockStart (kBonacciSubst k) (kBonacciWord k hk) R)]
      congr 1
      refine (congrArg Prod.snd (kBonacciCoding_toPair_eq_infSlices hk R)).trans ?_
      ext r : 1; simp [infSlice_def, Nat.add_assoc, Nat.add_comm 1]
  have hB_fst : (fun r ↦ ((B r).map KBonacciTile.toPair).flatMap Prod.fst) =
      fun r ↦ (applyWord (kBonacciSubst k))^[n₀] (w r).toPair.1 :=
    funext fun r ↦ by simpa using (flatMap_iterate_kBonacciLift n₀ [w r]).1
  have hB_snd : (fun r ↦ ((B r).map KBonacciTile.toPair).flatMap Prod.snd) =
      fun r ↦ (applyWord (kBonacciSubst k))^[n₀] (w r).toPair.2 :=
    funext fun r ↦ by simpa using (flatMap_iterate_kBonacciLift n₀ [w r]).2
  have hw'1_ne : ∀ l : ℕ, (w' l).toPair.1 ≠ [] := fun l ↦ (isBalancedPair_toPair (w' l)).1
  have hw'2_ne : ∀ l : ℕ, (w' l).toPair.2 ≠ [] := fun l ↦ (isBalancedPair_toPair (w' l)).2.1
  have hS_w'1 : IsSliceRealization (fun l ↦ (w' l).toPair.1) (kBonacciWord k hk) 0 := by
    refine isSliceRealization_concatBlocks hB (fun t ↦ t.toPair.1) hw'1_ne ?_
    have hfn : (fun m ↦ (B m).flatMap fun t ↦ t.toPair.1) =
        fun m ↦ (applyWord (kBonacciSubst k))^[n₀] (w m).toPair.1 := by
      rw [← hB_fst]; funext m; rw [List.flatMap_map]
    rw [hfn]; simpa using isSliceRealization_applyWord_iterate hfp hS_w1 n₀
  have hS_w'2 : IsSliceRealization (fun l ↦ (w' l).toPair.2) (kBonacciWord k hk)
      (((applyWord (kBonacciSubst k))^[n₀] [z]).length) := by
    refine isSliceRealization_concatBlocks hB (fun t ↦ t.toPair.2) hw'2_ne ?_
    have hfn : (fun m ↦ (B m).flatMap fun t ↦ t.toPair.2) =
        fun m ↦ (applyWord (kBonacciSubst k))^[n₀] (w m).toPair.2 := by
      rw [← hB_snd]; funext m; rw [List.flatMap_map]
    have hu0_slice : infSlice (kBonacciWord k hk) 0 1 = [z] := by
      rw [infSlice_one]; exact congrArg (· :: []) (kBonacciWord_zero hk)
    rw [hfn, ← hu0_slice]; exact isSliceRealization_applyWord_iterate hfp hS_w2 n₀
  have hw'0_coinc : isMismatchTile (w' 0) = false := by
    obtain ⟨n₀', hn₀'⟩ : ∃ n₀', n₀ = n₀' + 1 := ⟨n₀ - 1, by omega⟩
    obtain ⟨rest₀, hrest₀⟩ := head_kBonacciLift_eq_coinc_zero hk (w 0)
    have hB0 : B 0 = (((applyWord (kBonacciSubst k))^[n₀'] [z]).map KBonacciTile.coinc) ++
        (applyWord (kBonacciLift k))^[n₀'] rest₀ := by
      dsimp only [B]; rw [hn₀', iterate_succ_apply, applyWord_singleton, hrest₀,
        show KBonacciTile.coinc z :: rest₀ = [z].map KBonacciTile.coinc ++ rest₀ from rfl,
        applyWord_iterate_append, applyWord_kBonacciLift_iterate_coinc]
    have hpos_z : 0 < ((applyWord (kBonacciSubst k))^[n₀'] [z]).length :=
      List.length_pos_of_ne_nil (hneφ.applyWord_iterate_ne_nil n₀' (List.cons_ne_nil z []))
    have hw0_eq : w' 0 = (B 0)[0]'(List.length_pos_of_ne_nil (hB 0)) := by
      simpa [cumLen_zero] using concatBlocks_eq_getElem hB (r := 0) (k := 0)
        (by simp [cumLen_zero])
        (by simp [cumLen_succ, cumLen_zero, List.length_pos_of_ne_nil (hB 0)])
        (by simp [cumLen_zero, List.length_pos_of_ne_nil (hB 0)])
    have hb0_get : (B 0)[0]'(List.length_pos_of_ne_nil (hB 0)) =
        .coinc (((applyWord (kBonacciSubst k))^[n₀'] [z])[0]'hpos_z) := by
      have hget := congrArg (·[0]?) hB0
      rw [List.getElem?_eq_getElem (List.length_pos_of_ne_nil (hB 0)),
        List.getElem?_append_left (by simp [hpos_z]),
        List.getElem?_eq_getElem (by simp [hpos_z]), List.getElem_map] at hget
      exact Option.some.inj hget
    rw [hw0_eq, hb0_get]; rfl
  have hw_blockStart : ∀ r : ℕ,
      B (blockStart (kBonacciSubst k) (kBonacciWord k hk) r) =
        (applyWord (kBonacciLift k))^[n₀] [.mismatch m_init] := fun r ↦ by
    dsimp only [B, w]
    rw [kBonacciWord_at_blockStart hk r, kBonacciCoding_of_lt (by simp; omega)]; rfl
  have hswap_rec : ∀ (m : KBonacciMismatch k) (p : ℕ),
      (∃ r : ℕ, p = blockStart (kBonacciSubst k) (kBonacciWord k hk) r) →
      ∃ (j : ℕ) (hj : j < (B p).length),
        (B p)[j]'hj = .mismatch m ∨ (B p)[j]'hj = .mismatch m.swap := by
    rintro m _ ⟨r, rfl⟩
    have hmem := mem_or_swap_mem_iterate_kBonacciLift_init hk hn₀_3k m
    rw [← hw_blockStart r] at hmem
    rcases hmem with hm | hms
    · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hm; exact ⟨i, hi, Or.inl heq⟩
    · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hms; exact ⟨i, hi, Or.inr heq⟩
  have hgap_w' : ∀ a : ℕ,
      ∃ m : ℕ, a < m ∧ m ≤ a + 3 * B_max ∧ isMismatchTile (w' m) = true := fun a ↦ by
    obtain ⟨ha_lo, ha_hi⟩ := blockIdx_bounds hB a
    set r₀ := blockIdx B hB a
    have hex_p : ∃ s : ℕ, r₀ + 1 ≤ blockStart (kBonacciSubst k) (kBonacciWord k hk) s :=
      ⟨r₀ + 1, (blockStart_kBonacciWord_strictMono hk).id_le (r₀ + 1)⟩
    set s₀ := Nat.find hex_p
    have hs₀_ge : r₀ + 1 ≤ blockStart (kBonacciSubst k) (kBonacciWord k hk) s₀ :=
      Nat.find_spec hex_p
    have hs₀_le : blockStart (kBonacciSubst k) (kBonacciWord k hk) s₀ ≤ r₀ + 2 := by
      rcases Nat.eq_zero_or_pos s₀ with hs | hs_pos
      · rw [hs, blockStart_zero] at hs₀_ge; omega
      · obtain ⟨s', hs⟩ : ∃ s', s₀ = s' + 1 := ⟨s₀ - 1, by omega⟩
        have hlt_s' := Nat.find_min hex_p (show s' < s₀ by omega)
        have hstep := blockStart_kBonacciWord_succ_le hk s'
        rw [hs] at hs₀_ge ⊢; omega
    let p := blockStart (kBonacciSubst k) (kBonacciWord k hk) s₀
    obtain ⟨j, hj, hj_eq⟩ := hswap_rec m_init p ⟨s₀, rfl⟩
    let m := cumLen B p + j
    have hm1 : cumLen B p ≤ m := Nat.le_add_right _ _
    have hm2 : m < cumLen B (p + 1) := by rw [cumLen_succ]; omega
    have hwm : w' m = (B p)[j]'hj := by
      have h := concatBlocks_eq_getElem hB hm1 hm2 (by omega)
      simp only [w', m, Nat.add_sub_cancel_left] at h ⊢; exact h
    have hmis_m : isMismatchTile (w' m) = true := by
      rw [hwm]; rcases hj_eq with h | h <;> rw [h] <;> rfl
    have ha_lt_m : a < m :=
      lt_of_lt_of_le ha_hi (((cumLen_strictMono hB).monotone hs₀_ge).trans hm1)
    have hcum3 : cumLen B (r₀ + 3) ≤ cumLen B r₀ + 3 * B_max := by
      rw [show r₀ + 3 = r₀ + 1 + 1 + 1 by omega, cumLen_succ, cumLen_succ, cumLen_succ]
      have b0 := hB_le r₀; have b1 := hB_le (r₀ + 1); have b2 := hB_le (r₀ + 2); omega
    have hm_lt_cum3 : m < cumLen B (r₀ + 3) :=
      lt_of_lt_of_le hm2 ((cumLen_strictMono hB).monotone (show p + 1 ≤ r₀ + 3 by omega))
    exact ⟨m, ha_lt_m, by omega, hmis_m⟩
  obtain ⟨idx, mSeq, hidx0_pos, hidx0_le, hidx_strict, hidx_gap, hmSeq, hidx_complete⟩ :=
    exists_mismatch_enumerator hw'0_coinc hgap_w'
  have hmSeq_inf : ∀ m : KBonacciMismatch k, ∀ Q : ℕ,
      ∃ q ≥ Q, mSeq q = m ∨ mSeq q = m.swap := fun m Q ↦ by
    let p := blockStart (kBonacciSubst k) (kBonacciWord k hk) (idx Q)
    obtain ⟨j, hj, hj_eq⟩ := hswap_rec m p ⟨idx Q, rfl⟩
    let pos := cumLen B p + j
    have hp1 : cumLen B p ≤ pos := Nat.le_add_right _ _
    have hp2 : pos < cumLen B (p + 1) := by rw [cumLen_succ]; omega
    have hw_pos : w' pos = (B p)[j]'hj := by
      have h := concatBlocks_eq_getElem hB hp1 hp2 (by omega)
      simp only [w', pos, Nat.add_sub_cancel_left] at h ⊢; exact h
    have hmis_pos : isMismatchTile (w' pos) = true := by
      rw [hw_pos]; rcases hj_eq with h | h <;> rw [h] <;> rfl
    obtain ⟨q, hq_eq⟩ := hidx_complete pos hmis_pos
    have hpos_ge : idx Q ≤ pos := ((blockStart_kBonacciWord_strictMono hk).id_le (idx Q)).trans
      (((cumLen_strictMono hB).id_le p).trans hp1)
    have hq_ge : Q ≤ q := by by_contra hlt; have := hidx_strict (Nat.lt_of_not_le hlt); omega
    refine ⟨q, hq_ge, ?_⟩
    have hwq := hmSeq q; rw [hq_eq, hw_pos] at hwq
    rcases hj_eq with h | h <;> rw [h] at hwq
    · exact Or.inl (KBonacciTile.mismatch.inj hwq.symm)
    · exact Or.inr (KBonacciTile.mismatch.inj hwq.symm)
  let r : ℕ → ℕ := fun _ ↦ 0
  let s : ℕ → ℕ := fun n ↦ ((applyWord (kBonacciSubst k))^[n + n₀] [z]).length
  let L₀ : ℕ → ℕ := fun n ↦ ((applyWord (kBonacciSubst k))^[n] [z]).length
  have hL₀_pos : ∀ n : ℕ, 1 ≤ L₀ n := fun n ↦
    List.length_pos_of_ne_nil (hneφ.applyWord_iterate_ne_nil n (List.cons_ne_nil z []))
  have hs_pos : ∀ n : ℕ, 1 ≤ s n := fun n ↦ hL₀_pos (n + n₀)
  let topBlk : ℕ → ℕ → List (Fin k) := fun n l ↦ (applyWord (kBonacciSubst k))^[n] (w' l).toPair.1
  let botBlk : ℕ → ℕ → List (Fin k) := fun n l ↦ (applyWord (kBonacciSubst k))^[n] (w' l).toPair.2
  have htop_ne : ∀ n l : ℕ, topBlk n l ≠ [] :=
    fun n l ↦ hneφ.applyWord_iterate_ne_nil n (hw'1_ne l)
  have hbot_ne : ∀ n l : ℕ, botBlk n l ≠ [] :=
    fun n l ↦ hneφ.applyWord_iterate_ne_nil n (hw'2_ne l)
  have htop_bot_len : ∀ n l : ℕ, (topBlk n l).length = (botBlk n l).length := fun n l ↦ by
    have hbal : ∀ d : ℕ, IsBalancedPair ((mapPair (kBonacciSubst k))^[d] (w' l).toPair) :=
      fun d ↦ by
        induction d with
        | zero => exact isBalancedPair_toPair (w' l)
        | succ d ih => rw [iterate_succ_apply']; exact IsBalancedPair.mapPair hneφ ih
    have h := (hbal n).length_eq; rwa [mapPair_iterate] at h
  have hcum_strict : ∀ n : ℕ, StrictMono (cumLen (topBlk n)) :=
    fun n ↦ cumLen_strictMono (htop_ne n)
  let leadTrim : ℕ → ℕ := fun n ↦ match n with | 0 => 0 | n' + 1 => L₀ n'
  let I : ℕ → ℕ → Finset ℕ := fun n j ↦ match j with
    | 0 => {0}
    | q + 1 =>
      Finset.Icc (cumLen (topBlk n) (idx q) + leadTrim n) (cumLen (topBlk n) (idx q + 1) - 1)
  have hmis_split : ∀ (n' q : ℕ),
      ∃ tail₁ tail₂ : List (Fin k), tail₁ ≠ [] ∧
        topBlk (n' + 1) (idx q) = (applyWord (kBonacciSubst k))^[n'] [z] ++ tail₁ ∧
        botBlk (n' + 1) (idx q) = (applyWord (kBonacciSubst k))^[n'] [z] ++ tail₂ := fun n' q ↦ by
    obtain ⟨rest, hrest⟩ := head_kBonacciLift_eq_coinc_zero hk (.mismatch (mSeq q))
    have hrest_ne : rest ≠ [] := fun hnil ↦ by
      have hadj := (kBonacciMismatchGraph_adj (mSeq q) (kBonacciCycleCover k (mSeq q))).mp
        ((cycleCover_iff.mp (cycleCover_kBonacciCycleCover k)).2 (mSeq q))
      rw [hrest, hnil] at hadj; simp at hadj
    obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil _ (hneL.applyWord_iterate_ne_nil n' hrest_ne)
    let tail₁ :=
      (((applyWord (kBonacciLift k))^[n'] rest).map KBonacciTile.toPair).flatMap Prod.fst
    let tail₂ :=
      (((applyWord (kBonacciLift k))^[n'] rest).map KBonacciTile.toPair).flatMap Prod.snd
    have htail₁_ne : tail₁ ≠ [] := by
      obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil _ (isBalancedPair_toPair t₀).1
      exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨t₀.toPair, List.mem_map_of_mem ht₀, ha₀⟩)
    obtain ⟨hfst1, hsnd1⟩ := flatMap_iterate_kBonacciLift (n' + 1) [.mismatch (mSeq q)]
    simp only [List.map_singleton, List.flatMap_singleton,
      KBonacciTile.toPair_mismatch] at hfst1 hsnd1
    have hexp : (applyWord (kBonacciLift k))^[n' + 1] [.mismatch (mSeq q)] =
        ((applyWord (kBonacciLift k))^[n'] ([z].map KBonacciTile.coinc)) ++
          (applyWord (kBonacciLift k))^[n'] rest := by
      rw [iterate_succ_apply, applyWord_singleton, hrest,
        show KBonacciTile.coinc z :: rest = [z].map KBonacciTile.coinc ++ rest from rfl,
        applyWord_iterate_append]
    rw [hexp, applyWord_kBonacciLift_iterate_coinc, List.map_append, List.flatMap_append,
      List.map_map] at hfst1 hsnd1
    have hmap_coinc_fst : (((applyWord (kBonacciSubst k))^[n'] [z]).map
        (KBonacciTile.toPair ∘ KBonacciTile.coinc)).flatMap Prod.fst =
        (applyWord (kBonacciSubst k))^[n'] [z] := by
      generalize (applyWord (kBonacciSubst k))^[n'] [z] = v
      induction v with | nil => rfl | cons b vs ih => simpa using ih
    have hmap_coinc_snd : (((applyWord (kBonacciSubst k))^[n'] [z]).map
        (KBonacciTile.toPair ∘ KBonacciTile.coinc)).flatMap Prod.snd =
        (applyWord (kBonacciSubst k))^[n'] [z] := by
      generalize (applyWord (kBonacciSubst k))^[n'] [z] = v
      induction v with | nil => rfl | cons b vs ih => simpa using ih
    rw [hmap_coinc_fst] at hfst1; rw [hmap_coinc_snd] at hsnd1
    refine ⟨tail₁, tail₂, htail₁_ne, ?_, ?_⟩
    · dsimp only [topBlk]; rw [hmSeq q, KBonacciTile.toPair_mismatch]; exact hfst1.symm
    · dsimp only [botBlk]; rw [hmSeq q, KBonacciTile.toPair_mismatch]; exact hsnd1.symm
  have htrim_lt : ∀ n q : ℕ, leadTrim n < (topBlk n (idx q)).length := fun n q ↦ by
    cases n with
    | zero => exact List.length_pos_of_ne_nil (htop_ne 0 (idx q))
    | succ n' =>
      obtain ⟨tail₁, _, htail₁_ne, htop_eq, _⟩ := hmis_split n' q
      have hpos := List.length_pos_of_ne_nil htail₁_ne
      rw [htop_eq, List.length_append]; dsimp only [leadTrim, L₀]; omega
  have hrs : ∀ n : ℕ, r n < s n := fun n ↦ hs_pos n
  have hI0 : ∀ n : ℕ, I n 0 = {0} := fun _ ↦ rfl
  have hInt : ∀ n j : ℕ, IsNatInterval (I n j) := fun n j ↦ by
    cases j with
    | zero => exact isNatInterval_singleton 0
    | succ q =>
      have hcs := cumLen_succ (topBlk n) (idx q); have hlt := htrim_lt n q
      exact isNatInterval_Icc (by omega)
  have hLt : ∀ n j : ℕ, NatIntervalLt (I n j) (I n (j + 1)) := fun n j ↦ by
    cases j with
    | zero =>
      refine natIntervalLt_iff.mpr fun a ha b hb ↦ ?_
      rw [Finset.mem_singleton.mp ha]
      have hb_lo := (Finset.mem_Icc.mp hb).1
      have hs0 : 0 < cumLen (topBlk n) (idx 0) := by
        rw [← cumLen_zero (topBlk n)]; exact hcum_strict n hidx0_pos
      exact lt_of_lt_of_le hs0 ((Nat.le_add_right _ _).trans hb_lo)
    | succ q =>
      refine natIntervalLt_iff.mpr fun a ha b hb ↦ ?_
      have ha_hi := (Finset.mem_Icc.mp ha).2; have hb_lo := (Finset.mem_Icc.mp hb).1
      have hle_st : cumLen (topBlk n) (idx q + 1) ≤ cumLen (topBlk n) (idx (q + 1)) :=
        (hcum_strict n).monotone (hidx_strict (Nat.lt_succ_self q))
      have hpos_st : 0 < cumLen (topBlk n) (idx q + 1) := by
        rw [← cumLen_zero (topBlk n)]; exact hcum_strict n (Nat.succ_pos (idx q))
      omega
  have htop_u : ∀ n : ℕ, concatBlocks (topBlk n) (htop_ne n) = kBonacciWord k hk := fun n ↦ by
    simpa using concatBlocks_of_isSliceRealization (htop_ne n)
      (isSliceRealization_applyWord_iterate hfp hS_w'1 n)
  have hbot_u : ∀ n : ℕ, concatBlocks (botBlk n) (hbot_ne n) =
      fun i ↦ kBonacciWord k hk (i + s n) := fun n ↦ by
    have hS := isSliceRealization_applyWord_iterate hfp hS_w'2 n
    have ht0 : infSlice (kBonacciWord k hk) 0
        (((applyWord (kBonacciSubst k))^[n₀] [z]).length) =
        (applyWord (kBonacciSubst k))^[n₀] [z] := by
      rw [kBonacciWord_def]
      exact infSlice_prolongFixedPoint_eq_iterate (isProlongableAt_kBonacciSubst hk) n₀
    rw [ht0, ← iterate_add_apply] at hS
    exact concatBlocks_of_isSliceRealization (hbot_ne n) hS
  have hcov : ∀ n i : ℕ,
      kBonacciWord k hk (i + s n) ≠ kBonacciWord k hk (i + r n) →
        ∃ j : ℕ, 1 ≤ j ∧ i ∈ I n j := by
    intro n i hmis; rw [Nat.add_zero] at hmis
    have hcum_eq : cumLen (topBlk n) = cumLen (botBlk n) :=
      funext fun l ↦ Finset.sum_congr rfl fun p _ ↦ htop_bot_len n p
    obtain ⟨hl1, hl2⟩ := blockIdx_bounds (htop_ne n) i
    set l := blockIdx (topBlk n) (htop_ne n) i
    have hlt1 : i - cumLen (topBlk n) l < (topBlk n l).length := by
      have := cumLen_succ (topBlk n) l; omega
    have h2b1 : cumLen (botBlk n) l ≤ i := hcum_eq ▸ hl1
    have h2b2 : i < cumLen (botBlk n) (l + 1) := hcum_eq ▸ hl2
    have hlt2 : i - cumLen (botBlk n) l < (botBlk n l).length := by
      have := cumLen_succ (botBlk n) l; omega
    have hu_i : some (kBonacciWord k hk i) = (topBlk n l)[i - cumLen (topBlk n) l]? := by
      rw [List.getElem?_eq_getElem hlt1]
      exact congrArg some
        ((congrFun (htop_u n) i).symm.trans (concatBlocks_eq_getElem (htop_ne n) hl1 hl2 hlt1))
    have hu_is : some (kBonacciWord k hk (i + s n)) = (botBlk n l)[i - cumLen (botBlk n) l]? := by
      rw [List.getElem?_eq_getElem hlt2]
      exact congrArg some
        ((congrFun (hbot_u n) i).symm.trans (concatBlocks_eq_getElem (hbot_ne n) h2b1 h2b2 hlt2))
    have hmis_l : isMismatchTile (w' l) = true := by
      cases hwl : w' l with
      | mismatch _ => rfl
      | coinc a =>
        have htb : topBlk n l = botBlk n l := by
          dsimp only [topBlk, botBlk]; rw [hwl, KBonacciTile.toPair_coinc]
        exact False.elim (hmis (Option.some.inj
          (hu_is.trans (by rw [← hcum_eq, ← htb]; exact hu_i.symm))))
    obtain ⟨q, hq_eq⟩ := hidx_complete l hmis_l
    rw [← hq_eq] at hl1 hl2 hu_i hu_is
    refine ⟨q + 1, Nat.succ_pos q, Finset.mem_Icc.mpr ⟨?_, by omega⟩⟩
    cases n with
    | zero => dsimp only [leadTrim]; omega
    | succ n' =>
      by_contra hlt_trim; dsimp only [leadTrim, L₀] at hlt_trim
      obtain ⟨tail₁, tail₂, _, htop_eq, hbot_eq⟩ := hmis_split n' q
      have hoff_lt : i - cumLen (topBlk (n' + 1)) (idx q) <
          ((applyWord (kBonacciSubst k))^[n'] [z]).length := by omega
      rw [htop_eq, List.getElem?_append_left hoff_lt] at hu_i
      rw [hbot_eq, ← hcum_eq, List.getElem?_append_left hoff_lt] at hu_is
      exact hmis (Option.some.inj (hu_is.trans hu_i.symm))
  have htop_len_bounds : ∀ n l : ℕ,
      L₀ n ≤ c₀ * (topBlk n l).length ∧ (topBlk n l).length ≤ L_max * c₀ * L₀ n := fun n l ↦ by
    refine ⟨?_, ?_⟩
    · cases hv : (w' l).toPair.1 with
      | nil => exact absurd hv (hw'1_ne l)
      | cons a tail =>
        dsimp only [topBlk, L₀]
        rw [hv, show a :: tail = [a] ++ tail from rfl, applyWord_iterate_append,
          List.length_append]
        exact (hc₀ n z a).trans (Nat.mul_le_mul_left c₀ (Nat.le_add_right _ _))
    · calc (topBlk n l).length
          ≤ (w' l).toPair.1.length * c₀ * L₀ n := length_applyWord_iterate_le_mul hc₀ n _ z
        _ ≤ L_max * c₀ * L₀ n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right c₀ (hL_max_ge (w' l)))
  have hden : ∃ δ₀ : ℕ, 1 ≤ δ₀ ∧ ∃ n_start : ℕ, ∀ δ ≥ δ₀, ∀ n ≥ n_start,
      ∀ hneS : ((Finset.Icc 1 δ).biUnion (I n)).Nonempty,
        finsetDensity ((Finset.Icc 1 δ).biUnion (I n)) hneS ≤ ε := by
    let δ₀ : ℕ := max (B_max + 2) (Nat.ceil (1 / η) + 2)
    refine ⟨δ₀, by omega, 0, fun δ hδ n _ hneS ↦ ?_⟩
    have hδ1 : 1 ≤ δ := by omega
    set N : ℕ := idx (δ - 1)
    have hN_ge_δ : δ - 1 ≤ N := hidx_strict.id_le (δ - 1)
    have hN_ge_B : B_max ≤ N := by have : B_max + 2 ≤ δ := (le_max_left _ _).trans hδ; omega
    have hN_pos : 1 ≤ N := le_trans hB_max_pos hN_ge_B
    have h1_le_ηN : 1 ≤ η * (N : ℝ) := by
      have hceil_le : Nat.ceil (1 / η) ≤ N := by
        have : Nat.ceil (1 / η) + 2 ≤ δ := (le_max_right _ _).trans hδ; omega
      rw [mul_comm]
      exact (div_le_iff₀ hη_pos).mp ((Nat.le_ceil _).trans (by exact_mod_cast hceil_le))
    have hδ_le_mis : δ - 1 ≤ ((Finset.range N).filter fun l ↦ isMismatchTile (w' l)).card := by
      have hsub_idx : (Finset.range (δ - 1)).image idx ⊆
          (Finset.range N).filter fun l ↦ isMismatchTile (w' l) := fun l hl ↦ by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hl
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (hidx_strict (Finset.mem_range.mp hq)), ?_⟩
        rw [hmSeq q]; rfl
      calc δ - 1 = ((Finset.range (δ - 1)).image idx).card := by
              rw [Finset.card_image_of_injective _ hidx_strict.injective, Finset.card_range]
        _ ≤ _ := Finset.card_le_card hsub_idx
    have hmis_pref := prefix_mismatch_tile_card_le hL_max_ge hη_pos hn₀_mis w hB (fun _ ↦ rfl) N
    have hδ_real : (δ : ℝ) ≤ 3 * η * (L_max : ℝ) * (N : ℝ) := by
      have h1 : (δ : ℝ) ≤
          (((Finset.range N).filter fun l ↦ isMismatchTile (w' l)).card : ℝ) + 1 := by
        exact_mod_cast (show δ ≤ _ + 1 by omega)
      have h2 : (N : ℝ) + (B_max : ℝ) ≤ 2 * (N : ℝ) := by
        linarith [show (B_max : ℝ) ≤ (N : ℝ) by exact_mod_cast hN_ge_B]
      have h3 : 1 ≤ η * (L_max : ℝ) * (N : ℝ) := by
        calc (1 : ℝ) ≤ (η * (N : ℝ)) * 1 := by linarith
          _ ≤ (η * (N : ℝ)) * (L_max : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hL_max_pos) (by positivity)
          _ = η * (L_max : ℝ) * (N : ℝ) := by ring
      calc (δ : ℝ) ≤ η * (L_max : ℝ) * ((N : ℝ) + (B_max : ℝ)) + 1 := by
              dsimp only [w'] at h1; linarith
        _ ≤ η * (L_max : ℝ) * (2 * (N : ℝ)) + η * (L_max : ℝ) * (N : ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity)) h3
        _ = 3 * η * (L_max : ℝ) * (N : ℝ) := by ring
    have hcard_I : ∀ j ∈ Finset.Icc 1 δ, (I n j).card ≤ L_max * c₀ * L₀ n := fun j hj ↦ by
      cases j with
      | zero => exact absurd (Finset.mem_Icc.mp hj).1 (by omega)
      | succ q =>
        change (Finset.Icc (cumLen (topBlk n) (idx q) + leadTrim n)
          (cumLen (topBlk n) (idx q + 1) - 1)).card ≤ _
        rw [Nat.card_Icc]
        have hcs := cumLen_succ (topBlk n) (idx q); have hlt_t := htrim_lt n q
        have hhi := (htop_len_bounds n (idx q)).2; omega
    have hS_card : (((Finset.Icc 1 δ).biUnion (I n)).card : ℝ) ≤
        (δ : ℝ) * ((L_max * c₀ * L₀ n : ℕ) : ℝ) := by
      have hbi : ((Finset.Icc 1 δ).biUnion (I n)).card ≤
          ∑ j ∈ Finset.Icc 1 δ, (I n j).card := Finset.card_biUnion_le
      have hsum : ∑ j ∈ Finset.Icc 1 δ, (I n j).card ≤ δ * (L_max * c₀ * L₀ n) := by
        simpa [Nat.card_Icc] using Finset.sum_le_sum hcard_I
      exact_mod_cast hbi.trans hsum
    have hmax_ge : N * L₀ n ≤ c₀ * ((Finset.Icc 1 δ).biUnion (I n)).max' hneS := by
      have hsum_lo : N * L₀ n ≤ c₀ * cumLen (topBlk n) N := by
        calc N * L₀ n = ∑ _l ∈ Finset.range N, L₀ n := by simp
          _ ≤ ∑ l ∈ Finset.range N, c₀ * (topBlk n l).length :=
              Finset.sum_le_sum fun l _ ↦ (htop_len_bounds n l).1
          _ = c₀ * cumLen (topBlk n) N := by rw [← Finset.mul_sum]; rfl
      have hmem_max : cumLen (topBlk n) N + leadTrim n ∈ (Finset.Icc 1 δ).biUnion (I n) := by
        refine Finset.mem_biUnion.mpr ⟨δ, Finset.mem_Icc.mpr ⟨hδ1, le_rfl⟩, ?_⟩
        rw [show δ = (δ - 1) + 1 by omega]
        change cumLen (topBlk n) N + leadTrim n ∈ Finset.Icc (cumLen (topBlk n) N + leadTrim n)
          (cumLen (topBlk n) (N + 1) - 1)
        have hcs := cumLen_succ (topBlk n) N
        have hlt_t : leadTrim n < (topBlk n N).length := htrim_lt n (δ - 1)
        exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      exact hsum_lo.trans (Nat.mul_le_mul_left c₀
        ((Nat.le_add_right _ _).trans (Finset.le_max' _ _ hmem_max)))
    set M_S := ((Finset.Icc 1 δ).biUnion (I n)).max' hneS
    have hMS_pos : (0 : ℝ) < (M_S : ℝ) := by
      have hNL_pos : 1 ≤ N * L₀ n := Nat.mul_pos hN_pos (hL₀_pos n)
      rcases Nat.eq_zero_or_pos M_S with h0 | hpos
      · rw [h0, Nat.mul_zero] at hmax_ge; omega
      · exact_mod_cast hpos
    rw [finsetDensity_def, div_le_iff₀ hMS_pos]
    have hmax_R : (N : ℝ) * (L₀ n : ℝ) ≤ (c₀ : ℝ) * (M_S : ℝ) := by exact_mod_cast hmax_ge
    calc (((Finset.Icc 1 δ).biUnion (I n)).card : ℝ)
        ≤ (3 * η * (L_max : ℝ) * (N : ℝ)) * ((L_max : ℝ) * (c₀ : ℝ) * (L₀ n : ℝ)) := by
          refine hS_card.trans ?_; push_cast
          exact mul_le_mul_of_nonneg_right hδ_real (by positivity)
      _ = (3 * η * (L_max : ℝ) ^ 2 * (c₀ : ℝ)) * ((N : ℝ) * (L₀ n : ℝ)) := by ring
      _ ≤ (3 * η * (L_max : ℝ) ^ 2 * (c₀ : ℝ)) * ((c₀ : ℝ) * (M_S : ℝ)) :=
          mul_le_mul_of_nonneg_left hmax_R (by positivity)
      _ = (3 / 4 : ℝ) * ε * (M_S : ℝ) := by dsimp only [η]; field_simp
      _ ≤ ε * (M_S : ℝ) := by nlinarith
  have hs_strict : StrictMono s :=
    (strictMono_length_iterate_kBonacciSubst hk).comp fun a b hab ↦ Nat.add_lt_add_right hab n₀
  have hc1 : ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, c₁ * (s n : ℝ) ≤ ((s n - r n : ℕ) : ℝ) :=
    ⟨1, one_pos, 0, fun n _ ↦ by simp [r]⟩
  let W_s : ℕ := ((applyWord (kBonacciSubst k))^[n₀ + 1] [z]).length
  have hWs_pos : 1 ≤ W_s :=
    List.length_pos_of_ne_nil (hneφ.applyWord_iterate_ne_nil (n₀ + 1) (List.cons_ne_nil z []))
  have hs_le_L₀ : ∀ n' : ℕ, s (n' + 1) ≤ W_s * c₀ * L₀ n' := fun n' ↦ by
    dsimp only [s, L₀, W_s]
    rw [show n' + 1 + n₀ = n' + (n₀ + 1) by omega, iterate_add_apply]
    exact length_applyWord_iterate_le_mul hc₀ n' _ z
  have hL₀_le_s : ∀ m n : ℕ, m ≤ n + n₀ → L₀ m ≤ s n := fun m n hle ↦
    (strictMono_length_iterate_kBonacciSubst hk).monotone hle
  have hmin_max_I : ∀ (n' : ℕ),
      (∀ q : ℕ, (I (n' + 1) (q + 1)).min' (hInt (n' + 1) (q + 1)).nonempty =
          cumLen (topBlk (n' + 1)) (idx q) + L₀ n' ∧
        (I (n' + 1) (q + 1)).max' (hInt (n' + 1) (q + 1)).nonempty =
          cumLen (topBlk (n' + 1)) (idx q + 1) - 1) ∧
      (I (n' + 1) 0).max' (hInt (n' + 1) 0).nonempty = 0 := fun n' ↦ by
    refine ⟨fun q ↦ ?_, by simp [I]⟩
    have hle_ends : cumLen (topBlk (n' + 1)) (idx q) + L₀ n' ≤
        cumLen (topBlk (n' + 1)) (idx q + 1) - 1 := by
      have hcs := cumLen_succ (topBlk (n' + 1)) (idx q); have hlt_t := htrim_lt (n' + 1) q
      dsimp only [leadTrim] at *; omega
    refine ⟨le_antisymm (Finset.min'_le _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hle_ends⟩))
        (Finset.le_min' _ _ _ fun x hx ↦ (Finset.mem_Icc.mp hx).1),
      le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ (Finset.mem_Icc.mp hx).2)
        (Finset.le_max' _ _ (Finset.mem_Icc.mpr ⟨hle_ends, le_rfl⟩))⟩
  have hc2 : ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ n₂ : ℕ, ∀ n ≥ n₂, ∀ j : ℕ, ∀ h₁ h₂,
      c₂ * (s n : ℝ) ≤ (natSetDist (I n j) (I n (j + 1)) h₁ h₂ : ℝ) := by
    refine ⟨1 / ((W_s : ℝ) * (c₀ : ℝ)), by positivity, 1, fun n hn j h₁ h₂ ↦ ?_⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [natSetDist_eq_min_sub_max (hLt (n' + 1) j)]
    obtain ⟨hq_mm, h0_max⟩ := hmin_max_I n'
    have hdist_ge : L₀ n' ≤ (I (n' + 1) (j + 1)).min' h₂ - (I (n' + 1) j).max' h₁ := by
      cases j with
      | zero => rw [(hq_mm 0).1, h0_max]; omega
      | succ q =>
        rw [(hq_mm (q + 1)).1, (hq_mm q).2]
        have hle_st : cumLen (topBlk (n' + 1)) (idx q + 1) ≤
            cumLen (topBlk (n' + 1)) (idx (q + 1)) :=
          (hcum_strict (n' + 1)).monotone (hidx_strict (Nat.lt_succ_self q))
        omega
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < (W_s : ℝ) * (c₀ : ℝ))]
    have h1 : (s (n' + 1) : ℝ) ≤ (W_s : ℝ) * (c₀ : ℝ) * (L₀ n' : ℝ) := by
      exact_mod_cast hs_le_L₀ n'
    have h2 : (L₀ n' : ℝ) ≤ (((I (n' + 1) (j + 1)).min' h₂ - (I (n' + 1) j).max' h₁ : ℕ) : ℝ) :=
      by exact_mod_cast hdist_ge
    calc (s (n' + 1) : ℝ) ≤ (W_s : ℝ) * (c₀ : ℝ) *
            (((I (n' + 1) (j + 1)).min' h₂ - (I (n' + 1) j).max' h₁ : ℕ) : ℝ) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (((I (n' + 1) (j + 1)).min' h₂ - (I (n' + 1) j).max' h₁ : ℕ) : ℝ) *
            ((W_s : ℝ) * (c₀ : ℝ)) := by ring
  have hc3 : ∃ c₃ : ℝ, 0 < c₃ ∧ ∃ n₃ : ℕ, ∀ n ≥ n₃, ∀ j : ℕ, ∀ h₁ h₂,
      (natSetDist (I n j) (I n (j + 1)) h₁ h₂ : ℝ) ≤ c₃ * (s n : ℝ) := by
    let C₃ : ℕ := 3 * B_max * (L_max * c₀) + 2
    refine ⟨(C₃ : ℝ), by positivity, 1, fun n hn j h₁ h₂ ↦ ?_⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [natSetDist_eq_min_sub_max (hLt (n' + 1) j)]
    obtain ⟨hq_mm, h0_max⟩ := hmin_max_I n'
    have hL₀_s1 : L₀ (n' + 1) ≤ s (n' + 1) := hL₀_le_s (n' + 1) (n' + 1) (by omega)
    have hL₀_s0 : L₀ n' ≤ s (n' + 1) := hL₀_le_s n' (n' + 1) (by omega)
    have hspan_le : ∀ a d : ℕ,
        cumLen (topBlk (n' + 1)) (a + d) - cumLen (topBlk (n' + 1)) a ≤
          d * (L_max * c₀) * s (n' + 1) := fun a d ↦ by
      rw [cumLen_add]
      have hsum : cumLen (fun i ↦ topBlk (n' + 1) (a + i)) d ≤
          d * (L_max * c₀ * s (n' + 1)) := by
        simpa [cumLen] using Finset.sum_le_sum (s := Finset.range d) fun i _ ↦
          ((htop_len_bounds (n' + 1) (a + i)).2).trans
            (Nat.mul_le_mul_left (L_max * c₀) hL₀_s1)
      have hmul : d * (L_max * c₀ * s (n' + 1)) = d * (L_max * c₀) * s (n' + 1) := by ring
      rw [hmul] at hsum; omega
    have hdist_le : (I (n' + 1) (j + 1)).min' h₂ - (I (n' + 1) j).max' h₁ ≤ C₃ * s (n' + 1) := by
      cases j with
      | zero =>
        rw [(hq_mm 0).1, h0_max, Nat.sub_zero]
        have h0_st : cumLen (topBlk (n' + 1)) (idx 0) ≤
            3 * B_max * (L_max * c₀) * s (n' + 1) := by
          have hle1 : cumLen (topBlk (n' + 1)) (idx 0) ≤ cumLen (topBlk (n' + 1)) (0 + 3 * B_max) :=
            (hcum_strict (n' + 1)).monotone (by omega)
          have hle2 := hspan_le 0 (3 * B_max)
          have hz0 : cumLen (topBlk (n' + 1)) 0 = 0 := cumLen_zero _; omega
        have hs1 := hs_pos (n' + 1)
        calc cumLen (topBlk (n' + 1)) (idx 0) + L₀ n'
            ≤ 3 * B_max * (L_max * c₀) * s (n' + 1) + 2 * s (n' + 1) := by omega
          _ = C₃ * s (n' + 1) := by dsimp only [C₃]; ring
      | succ q =>
        rw [(hq_mm (q + 1)).1, (hq_mm q).2]
        have hgap_q := hidx_gap q
        have hpos_st : 0 < cumLen (topBlk (n' + 1)) (idx q + 1) := by
          rw [← cumLen_zero (topBlk (n' + 1))]; exact hcum_strict (n' + 1) (Nat.succ_pos (idx q))
        have hst_diff : cumLen (topBlk (n' + 1)) (idx (q + 1)) -
            cumLen (topBlk (n' + 1)) (idx q + 1) ≤ 3 * B_max * (L_max * c₀) * s (n' + 1) := by
          have hle1 : cumLen (topBlk (n' + 1)) (idx (q + 1)) ≤
              cumLen (topBlk (n' + 1)) ((idx q + 1) + 3 * B_max) :=
            (hcum_strict (n' + 1)).monotone (by omega)
          have hle2 := hspan_le (idx q + 1) (3 * B_max); omega
        have hle_st : cumLen (topBlk (n' + 1)) (idx q + 1) ≤
            cumLen (topBlk (n' + 1)) (idx (q + 1)) :=
          (hcum_strict (n' + 1)).monotone (hidx_strict (Nat.lt_succ_self q))
        have hs1 := hs_pos (n' + 1)
        calc cumLen (topBlk (n' + 1)) (idx (q + 1)) + L₀ n' -
              (cumLen (topBlk (n' + 1)) (idx q + 1) - 1)
            = (cumLen (topBlk (n' + 1)) (idx (q + 1)) - cumLen (topBlk (n' + 1)) (idx q + 1)) +
                L₀ n' + 1 := by omega
          _ ≤ 3 * B_max * (L_max * c₀) * s (n' + 1) + 2 * s (n' + 1) := by omega
          _ = C₃ * s (n' + 1) := by dsimp only [C₃]; ring
    exact_mod_cast hdist_le
  refine ⟨r, s, I, hrs, hI0, hInt, hLt, hcov, hden, hs_strict, hc1, hc2, hc3,
    fun β _ hβ_norm ↦ ?_⟩
  have hβ0 : β ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hβ_norm; linarith
  have hβ1 : β ≠ 1 := fun h1 ↦ by rw [h1, norm_one] at hβ_norm; linarith
  have hsum_eq : ∀ (n q : ℕ),
      (∑ i ∈ I n (q + 1), (((kBonacciWord k hk (i + s n) : ℕ) : ℂ) -
        ((kBonacciWord k hk (i + r n) : ℕ) : ℂ)) * (β ^ i)⁻¹) =
        -((β⁻¹) ^ (cumLen (topBlk n) (idx q)) *
          Polynomial.aeval β⁻¹ (kBonacciMismatchPoly k n (mSeq q))) := fun n q ↦ by
    let fullI : Finset ℕ := Finset.Icc (cumLen (topBlk n) (idx q))
      (cumLen (topBlk n) (idx q) + (topBlk n (idx q)).length - 1)
    have hcs := cumLen_succ (topBlk n) (idx q)
    have hsub_full : I n (q + 1) ⊆ fullI := fun i hi ↦ by
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hzero_compl : ∀ i ∈ fullI, i ∉ I n (q + 1) →
        (((kBonacciWord k hk (i + s n) : ℕ) : ℂ) -
          ((kBonacciWord k hk (i + r n) : ℕ) : ℂ)) * (β ^ i)⁻¹ = 0 := fun i hi hnotI ↦ by
      have heq_u : kBonacciWord k hk (i + s n) = kBonacciWord k hk (i + r n) := by
        by_contra hne_u; obtain ⟨j, hj1, hij⟩ := hcov n i hne_u
        rcases lt_trichotomy j (q + 1) with hlt_j | rfl | hgt_j
        · have hj_max : i < cumLen (topBlk n) (idx q) := by
            cases j with
            | zero => omega
            | succ q' =>
              have hi_le := (Finset.mem_Icc.mp hij).2
              have hst_le : cumLen (topBlk n) (idx q' + 1) ≤ cumLen (topBlk n) (idx q) :=
                (hcum_strict n).monotone (hidx_strict (by omega : q' < q))
              have hp_st : 0 < cumLen (topBlk n) (idx q' + 1) := by
                rw [← cumLen_zero (topBlk n)]; exact hcum_strict n (Nat.succ_pos (idx q'))
              omega
          have := (Finset.mem_Icc.mp hi).1; omega
        · exact hnotI hij
        · cases j with
          | zero => omega
          | succ q' =>
            have hi_ge := (Finset.mem_Icc.mp hij).1
            have hst_le : cumLen (topBlk n) (idx q + 1) ≤ cumLen (topBlk n) (idx q') :=
              (hcum_strict n).monotone (hidx_strict (by omega : q < q'))
            have hlen_p : 1 ≤ (topBlk n (idx q)).length :=
              List.length_pos_of_ne_nil (htop_ne n (idx q))
            have := (Finset.mem_Icc.mp hi).2; omega
      rw [heq_u, sub_self, zero_mul]
    rw [Finset.sum_subset hsub_full hzero_compl]; simp only [r, Nat.add_zero]
    have hlen_pos : 1 ≤ (topBlk n (idx q)).length := List.length_pos_of_ne_nil (htop_ne n (idx q))
    rw [sum_Icc_word_diff_eq_neg_mul_aeval_wordPairDiffPoly (kBonacciWord k hk)
      (cumLen (topBlk n) (idx q)) (s n) (topBlk n (idx q)).length hlen_pos β]
    have hslice_top : infSlice (kBonacciWord k hk) (cumLen (topBlk n) (idx q))
        (topBlk n (idx q)).length = (applyWord (kBonacciSubst k))^[n] (mSeq q).toPair.1 := by
      refine List.ext_getElem (by simp [topBlk, hmSeq q]) fun p hp1 hp2 ↦ ?_
      rw [getElem_infSlice]; rw [length_infSlice] at hp1
      have h1 : cumLen (topBlk n) (idx q) ≤ cumLen (topBlk n) (idx q) + p := Nat.le_add_right _ _
      have h2 : cumLen (topBlk n) (idx q) + p < cumLen (topBlk n) (idx q + 1) := by omega
      have hu_get := (congrFun (htop_u n) (cumLen (topBlk n) (idx q) + p)).symm.trans
        (concatBlocks_eq_getElem (htop_ne n) h1 h2 (by omega))
      simp only [Nat.add_sub_cancel_left] at hu_get
      rw [hu_get]; dsimp only [topBlk]; simp [hmSeq q]
    have hcum_eq : cumLen (topBlk n) = cumLen (botBlk n) :=
      funext fun l ↦ Finset.sum_congr rfl fun p _ ↦ htop_bot_len n p
    have hslice_bot : infSlice (fun t ↦ kBonacciWord k hk (t + s n))
        (cumLen (topBlk n) (idx q)) (topBlk n (idx q)).length =
        (applyWord (kBonacciSubst k))^[n] (mSeq q).toPair.2 := by
      refine List.ext_getElem (by
        rw [length_infSlice, htop_bot_len]; simp [botBlk, hmSeq q]) fun p hp1 hp2 ↦ ?_
      rw [getElem_infSlice]; rw [length_infSlice] at hp1
      have h1 : cumLen (botBlk n) (idx q) ≤ cumLen (topBlk n) (idx q) + p :=
        hcum_eq ▸ Nat.le_add_right (cumLen (topBlk n) (idx q)) p
      have h2 : cumLen (topBlk n) (idx q) + p < cumLen (botBlk n) (idx q + 1) := by
        rw [← hcum_eq]; omega
      have hoff : cumLen (topBlk n) (idx q) + p - cumLen (botBlk n) (idx q) = p := by
        rw [← hcum_eq]; exact Nat.add_sub_cancel_left _ _
      have hu_get := (congrFun (hbot_u n) (cumLen (topBlk n) (idx q) + p)).symm.trans
        (concatBlocks_eq_getElem (hbot_ne n) h1 h2 (by rw [hoff, ← htop_bot_len]; exact hp1))
      rw [hu_get]; simp only [hoff]; dsimp only [botBlk]; simp [hmSeq q]
    rw [hslice_top, hslice_bot, ← kBonacciMismatchPoly_eq_iterate_subst]
  have hex_i_star : ∃ i_star : KBonacciMismatch k,
      ∃ᶠ n in Filter.atTop, Polynomial.aeval β⁻¹ (kBonacciMismatchPoly k n i_star) ≠ 0 := by
    by_contra hno
    have hall : ∀ m : KBonacciMismatch k, ∃ N : ℕ, ∀ n ≥ N,
        Polynomial.aeval β⁻¹ (kBonacciMismatchPoly k n m) = 0 := fun m ↦ by
      by_contra! hfreq_m; exact hno ⟨m, Filter.frequently_atTop.mpr hfreq_m⟩
    choose N_fn hN_fn using hall
    let N_max : ℕ := Finset.univ.sup N_fn
    obtain ⟨m₀, hm₀⟩ := exists_kBonacciMismatchPoly_aeval_inv_ne_zero hk N_max hβ0 hβ1
    exact hm₀ (hN_fn m₀ N_max (Finset.le_sup (Finset.mem_univ m₀)))
  obtain ⟨i_star, hi_star⟩ := hex_i_star
  obtain ⟨q₀, _, hq₀⟩ := hmSeq_inf i_star 0; obtain ⟨q₁, hq₁_ge, hq₁⟩ := hmSeq_inf i_star (q₀ + 1)
  refine ⟨q₀ + 1, q₁ + 1, Nat.succ_pos q₀, by omega, hi_star.mono fun n hn_nz ↦ ?_⟩
  have hnz_at : ∀ q : ℕ, (mSeq q = i_star ∨ mSeq q = i_star.swap) →
      (∑ i ∈ I n (q + 1), (((kBonacciWord k hk (i + s n) : ℕ) : ℂ) -
        ((kBonacciWord k hk (i + r n) : ℕ) : ℂ)) * (β ^ i)⁻¹) ≠ 0 := fun q hmq ↦ by
    rw [hsum_eq n q, neg_ne_zero]
    refine mul_ne_zero (pow_ne_zero _ (inv_ne_zero hβ0)) ?_
    rcases hmq with h | h <;> rw [h]
    · exact hn_nz
    · rw [kBonacciMismatchPoly_swap, map_neg, neg_ne_zero]; exact hn_nz
  exact ⟨hnz_at q₀ hq₀, hnz_at q₁ hq₁⟩

/-- For every `2 ≤ k`, the infinite `k`-bonacci word `kBonacciWord k hk` is echoing. -/
theorem isEchoing_kBonacciWord {k : ℕ} (hk : 2 ≤ k) : IsEchoing (kBonacciWord k hk) :=
  (isStronglyEchoing_kBonacciWord hk).isEchoing

/-- The infinite Tribonacci word `tribonacciWord` is strongly echoing. -/
theorem isStronglyEchoing_tribonacciWord : IsStronglyEchoing tribonacciWord := by
  rw [tribonacciWord_def]; exact isStronglyEchoing_kBonacciWord (by decide)

/-- The infinite Tribonacci word `tribonacciWord` is echoing. -/
theorem isEchoing_tribonacciWord : IsEchoing tribonacciWord :=
  isStronglyEchoing_tribonacciWord.isEchoing

/-- For every `2 ≤ k` and every `ℚ`-algebraic complex number `β` with `1 < ‖β‖`, the base-`β`
value `wordValue (kBonacciWord k hk) β` of the infinite `k`-bonacci word is transcendental over
`ℚ`. -/
theorem transcendental_wordValue_kBonacciWord {k : ℕ} (hk : 2 ≤ k) {β : ℂ}
    (hβ_alg : IsAlgebraic ℚ β) (hβ_norm : 1 < ‖β‖) :
    Transcendental ℚ (wordValue (kBonacciWord k hk) β) :=
  transcendental_of_isStronglyEchoing (isStronglyEchoing_kBonacciWord hk) hβ_alg hβ_norm

/-- For every `ℚ`-algebraic complex number `β` with `1 < ‖β‖`, the base-`β` value
`wordValue tribonacciWord β` of the infinite Tribonacci word is transcendental over `ℚ`. -/
theorem transcendental_wordValue_tribonacciWord {β : ℂ}
    (hβ_alg : IsAlgebraic ℚ β) (hβ_norm : 1 < ‖β‖) :
    Transcendental ℚ (wordValue tribonacciWord β) :=
  transcendental_of_isStronglyEchoing isStronglyEchoing_tribonacciWord hβ_alg hβ_norm

end StrongEchoingAndTranscendence

end Papers.arxiv_2405_05279
