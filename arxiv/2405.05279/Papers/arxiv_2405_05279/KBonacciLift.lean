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

public import Papers.arxiv_2405_05279.KBonacciDefs

import Mathlib.Data.Nat.Find

/-!
# Two-Argument Palindromic Closure, `k`-Bonacci Balanced-Pair Lift, and Coincidence Termination

Formalization of the two-argument iterated palindromic closure `pal(x, y)` on `KBonacciTile k`, the
lifted morphism `kBonacciLift` (`\widetilde{\varphi}`), exact compatibility with `balancedLift` and
iterated top/bottom projections, the balanced-pair coding map `kBonacciCoding`, termination of the
balanced-pair algorithm with coincidence on `[0]`, and the formal discrepancy witness on the
`a < b < c = k - 1` branch under standard Lean axioms.

## Main declarations

* `kBonacciPalPair`, `kBonacciPalPair_swap`: two-argument iterated palindromic closure valued in
  `List (KBonacciTile k)` and equivariance under top-bottom swap.
* `kBonacciLift`, `head_kBonacciLift_eq_coinc_zero`, `balancedLift_toPair_eq_map_kBonacciLift`,
  `flatMap_iterate_kBonacciLift`, `applyWord_kBonacciLift_iterate_coinc`: lifted morphism on
  `KBonacciTile k`, leading coincidence `[0]`, exact compatibility with `balancedLift`, and
  iterated top/bottom projection identities.
* `kBonacciBalancedPairs`, `satisfiesCoincidenceCondition_kBonacciBalancedPairs`,
  `kBonacciCoding`, `kBonacciCoding_toPair_eq_infSlices`, `terminatesWithCoincidence_kBonacciSubst`:
  finite balanced-pair set `Γ_k`, coincidence condition, coding alignment along `kBonacciWord`, and
  termination of the balanced-pair algorithm with coincidence on `[0]`.
* `kBonacciIntPalPair`, `erratum_kBonacciLift_line1408`: unbounded integer two-argument palindromic
  closure and formal discrepancy witness for the `a < b < c = k - 1` branch.

## Source correspondence

Corresponds to `CobhamPisotarXiv.tex` (`arXiv:2405.05279`):
* `\label{sec:echo}` (lines 660–730): Tribonacci lifted morphism and coding map.
* `\label{sec:kbon}` (lines 1385–1435, 1625–1643): `kBonacciPalPair`, `kBonacciLift`,
  `balancedLift_toPair_eq_map_kBonacciLift`, `satisfiesCoincidenceCondition_kBonacciBalancedPairs`,
  `kBonacciCoding`, `kBonacciCoding_toPair_eq_infSlices`, `terminatesWithCoincidence_kBonacciSubst`.

## Formalization Notes

* Statement discrepancy (`\label{sec:kbon}`, `CobhamPisotarXiv.tex:1408`): for `a < b < c = k - 1`,
  line 1408 prints `[0] \mathrm{pal}(c + 1, b + 1)` (`c + 1 = k ∉ Σ`) instead of
  `[0] \mathrm{pal}(b + 1, a + 1)` matching lines 681 and 1462 (`erratum_kBonacciLift_line1408`).
-/

public section

open Finset Function InfiniteWord SymbolicDynamics.Substitution

namespace Papers.arxiv_2405_05279

/-! ### 1. Two-Argument Palindromic Closure and Balanced-Pair Lift -/

section LiftMorphism

/-- Two-argument iterated palindromic closure `pal(x, y)` valued in `List (KBonacciTile k)`. -/
def kBonacciPalPair (k : ℕ) (x y : Fin k) : List (KBonacciTile k) :=
  if _ : x.1 = y.1 then []
  else if _ : y.1 < x.1 then
    let prev := kBonacciPalPair k ⟨x.1 - 1, by omega⟩ y
    prev ++ [.mismatch ⟨x.1, y.1, -1, by left; omega⟩] ++ prev
  else
    let prev := kBonacciPalPair k x ⟨y.1 - 1, by omega⟩
    prev ++ [.mismatch ⟨-1, x.1, y.1, by right; omega⟩] ++ prev
termination_by x.1 + y.1
decreasing_by all_goals omega

theorem kBonacciPalPair_def (k : ℕ) (x y : Fin k) :
    kBonacciPalPair k x y =
      if _ : x.1 = y.1 then []
      else if _ : y.1 < x.1 then
        let prev := kBonacciPalPair k ⟨x.1 - 1, by omega⟩ y
        prev ++ [.mismatch ⟨x.1, y.1, -1, by left; omega⟩] ++ prev
      else
        let prev := kBonacciPalPair k x ⟨y.1 - 1, by omega⟩
        prev ++ [.mismatch ⟨-1, x.1, y.1, by right; omega⟩] ++ prev := by
  rw [kBonacciPalPair]

@[simp] theorem kBonacciPalPair_self (k : ℕ) (x : Fin k) : kBonacciPalPair k x x = [] := by
  rw [kBonacciPalPair]; simp

theorem kBonacciPalPair_of_gt {k : ℕ} {x y : Fin k} (hgt : y.1 < x.1) :
    kBonacciPalPair k x y =
      kBonacciPalPair k ⟨x.1 - 1, by omega⟩ y ++
        [.mismatch ⟨x.1, y.1, -1, by left; omega⟩] ++
        kBonacciPalPair k ⟨x.1 - 1, by omega⟩ y := by
  rw [kBonacciPalPair]; simp [show x.1 ≠ y.1 by omega, hgt]

theorem kBonacciPalPair_of_lt {k : ℕ} {x y : Fin k} (hlt : x.1 < y.1) :
    kBonacciPalPair k x y =
      kBonacciPalPair k x ⟨y.1 - 1, by omega⟩ ++
        [.mismatch ⟨-1, x.1, y.1, by right; omega⟩] ++
        kBonacciPalPair k x ⟨y.1 - 1, by omega⟩ := by
  rw [kBonacciPalPair]; simp [show x.1 ≠ y.1 by omega, show ¬ y.1 < x.1 by omega]

/-- Swapping `x` and `y` in `kBonacciPalPair k x y` applies `KBonacciTile.swap` elementwise. -/
theorem kBonacciPalPair_swap (k : ℕ) (x y : Fin k) :
    kBonacciPalPair k y x = (kBonacciPalPair k x y).map KBonacciTile.swap := by
  induction hn : x.1 + y.1 using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
    · rw [kBonacciPalPair_of_lt hlt, kBonacciPalPair_of_gt hlt]
      have ih' := ih (x.1 + (y.1 - 1)) (by omega) x ⟨y.1 - 1, by omega⟩ rfl
      simp [← ih', KBonacciMismatch.ext_iff]
    · obtain rfl := Fin.ext heq; simp
    · rw [kBonacciPalPair_of_gt hgt, kBonacciPalPair_of_lt hgt]
      have ih' := ih ((x.1 - 1) + y.1) (by omega) ⟨x.1 - 1, by omega⟩ y rfl
      simp [← ih', KBonacciMismatch.ext_iff]

private lemma flatMap_kBonacciPalPair_le {k : ℕ} {x y : Fin k} (hle : x.1 ≤ y.1) :
    ((kBonacciPalPair k x y).map KBonacciTile.toPair).flatMap Prod.fst =
        palRightQuot k y.1 x.1 ∧
      ((kBonacciPalPair k x y).map KBonacciTile.toPair).flatMap Prod.snd =
        palLeftQuot k x.1 y.1 := by
  induction hd : y.1 - x.1 generalizing y with
  | zero =>
    have hxy : x = y := Fin.ext (by omega)
    subst hxy; simp
  | succ d ih =>
    have hlt : x.1 < y.1 := by omega
    obtain ⟨ih1, ih2⟩ := ih (y := ⟨y.1 - 1, by omega⟩) (by simp; omega) (by simp; omega)
    rw [kBonacciPalPair_of_lt hlt]
    set mid : KBonacciMismatch k := ⟨-1, x.1, y.1, by right; omega⟩
    have hlt_mid : mid.a < mid.b ∧ mid.b < mid.c := ⟨by dsimp [mid]; omega,
      by dsimp [mid]; exact_mod_cast hlt⟩
    have hmid : mid.toPair = (kBonacciPal k x.1 ++ [y], [y] ++ kBonacciPal k x.1) := by
      rw [mid.toPair_of_lt hlt_mid]; simp [mid]
    have hy_cast : ((⟨y.1 - 1, by omega⟩ : Fin k).1 : ℤ) = (y.1 : ℤ) - 1 := by simp; omega
    have hy_pal : kBonacciPal k y.1 =
        kBonacciPal k (y.1 - 1) ++ [y] ++ kBonacciPal k (y.1 - 1) := by
      simpa using kBonacciPal_of_nonneg (k := k) (a := y.1) (by omega) (by exact_mod_cast y.2)
    simp only [List.map_append, List.map_singleton, List.flatMap_append, List.flatMap_singleton,
      KBonacciTile.toPair_mismatch, hmid]
    rw [ih1, ih2, hy_cast]
    constructor
    · have h1 : (palRightQuot k (y.1 - 1) x.1 ++ (kBonacciPal k x.1 ++ [y]) ++
          palRightQuot k (y.1 - 1) x.1) ++ kBonacciPal k x.1 =
          palRightQuot k y.1 x.1 ++ kBonacciPal k x.1 := by
        rw [show (palRightQuot k (y.1 - 1) x.1 ++ (kBonacciPal k x.1 ++ [y]) ++
            palRightQuot k (y.1 - 1) x.1) ++ kBonacciPal k x.1 =
            (palRightQuot k (y.1 - 1) x.1 ++ kBonacciPal k x.1) ++ [y] ++
              (palRightQuot k (y.1 - 1) x.1 ++ kBonacciPal k x.1) by simp [List.append_assoc],
          palRightQuot_append (by omega) (by omega) (by omega), ← hy_pal,
          palRightQuot_append (c := x.1) (b := y.1) (by omega) (by omega) (by exact_mod_cast y.2)]
      exact List.append_cancel_right h1
    · have h2 : kBonacciPal k x.1 ++ (palLeftQuot k x.1 (y.1 - 1) ++ ([y] ++ kBonacciPal k x.1) ++
          palLeftQuot k x.1 (y.1 - 1)) = kBonacciPal k x.1 ++ palLeftQuot k x.1 y.1 := by
        rw [show kBonacciPal k x.1 ++ (palLeftQuot k x.1 (y.1 - 1) ++ ([y] ++ kBonacciPal k x.1) ++
            palLeftQuot k x.1 (y.1 - 1)) =
            (kBonacciPal k x.1 ++ palLeftQuot k x.1 (y.1 - 1)) ++ [y] ++
              (kBonacciPal k x.1 ++ palLeftQuot k x.1 (y.1 - 1)) by simp [List.append_assoc],
          append_palLeftQuot (by omega) (by omega) (by omega), ← hy_pal,
          append_palLeftQuot (c := x.1) (b := y.1) (by omega) (by omega) (by exact_mod_cast y.2)]
      exact List.append_cancel_left h2

/-- Lifted morphism `kBonacciLift` (`\widetilde{\varphi}`) on `KBonacciTile k`, incorporating the
repaired branch `[0] ++ pal(b + 1, a + 1)` when `a < b < c = k - 1`. -/
def kBonacciLift (k : ℕ) : KBonacciTile k → List (KBonacciTile k)
  | .coinc a => (kBonacciSubst k a).map KBonacciTile.coinc
  | .mismatch m =>
    have hv := m.hvalid
    have hk0 : 0 < k := by omega
    if _ : m.c < m.b ∧ m.b < m.a then
      if _ : m.a < (k : ℤ) - 1 then
        [.coinc ⟨0, hk0⟩, .mismatch ⟨m.a + 1, m.b + 1, m.c + 1, by left; omega⟩]
      else
        [.coinc ⟨0, hk0⟩] ++
          kBonacciPalPair k ⟨(m.c + 1).toNat, by omega⟩ ⟨(m.b + 1).toNat, by omega⟩
    else
      if _ : m.c < (k : ℤ) - 1 then
        [.coinc ⟨0, hk0⟩, .mismatch ⟨m.a + 1, m.b + 1, m.c + 1, by right; omega⟩]
      else
        [.coinc ⟨0, hk0⟩] ++
          kBonacciPalPair k ⟨(m.b + 1).toNat, by omega⟩ ⟨(m.a + 1).toNat, by omega⟩

theorem kBonacciLift_def (k : ℕ) (t : KBonacciTile k) :
    kBonacciLift k t =
      match t with
      | .coinc a => (kBonacciSubst k a).map KBonacciTile.coinc
      | .mismatch m =>
        have hv := m.hvalid
        have hk0 : 0 < k := by omega
        if _ : m.c < m.b ∧ m.b < m.a then
          if _ : m.a < (k : ℤ) - 1 then
            [.coinc ⟨0, hk0⟩, .mismatch ⟨m.a + 1, m.b + 1, m.c + 1, by left; omega⟩]
          else
            [.coinc ⟨0, hk0⟩] ++
              kBonacciPalPair k ⟨(m.c + 1).toNat, by omega⟩ ⟨(m.b + 1).toNat, by omega⟩
        else
          if _ : m.c < (k : ℤ) - 1 then
            [.coinc ⟨0, hk0⟩, .mismatch ⟨m.a + 1, m.b + 1, m.c + 1, by right; omega⟩]
          else
            [.coinc ⟨0, hk0⟩] ++
              kBonacciPalPair k ⟨(m.b + 1).toNat, by omega⟩ ⟨(m.a + 1).toNat, by omega⟩ := by rfl

@[simp] theorem kBonacciLift_coinc {k : ℕ} (a : Fin k) :
    kBonacciLift k (.coinc a) = (kBonacciSubst k a).map KBonacciTile.coinc := by rfl

theorem kBonacciLift_mismatch_gt_lt {k : ℕ} (m : KBonacciMismatch k)
    (hgt : m.c < m.b ∧ m.b < m.a) (ha : m.a < (k : ℤ) - 1) :
    kBonacciLift k (.mismatch m) =
      [.coinc ⟨0, Nat.zero_lt_of_lt m.two_le⟩,
        .mismatch ⟨m.a + 1, m.b + 1, m.c + 1, by have := m.hvalid; left; omega⟩] := by
  simp [kBonacciLift, hgt, ha]

theorem kBonacciLift_mismatch_gt_eq {k : ℕ} (m : KBonacciMismatch k)
    (hgt : m.c < m.b ∧ m.b < m.a) (ha : m.a = (k : ℤ) - 1) :
    kBonacciLift k (.mismatch m) =
      [.coinc ⟨0, Nat.zero_lt_of_lt m.two_le⟩] ++
        kBonacciPalPair k ⟨(m.c + 1).toNat, by have := m.hvalid; omega⟩
          ⟨(m.b + 1).toNat, by have := m.hvalid; omega⟩ := by
  simp [kBonacciLift, hgt, show ¬ m.a < (k : ℤ) - 1 by omega]

theorem kBonacciLift_mismatch_lt_lt {k : ℕ} (m : KBonacciMismatch k)
    (hlt : m.a < m.b ∧ m.b < m.c) (hc : m.c < (k : ℤ) - 1) :
    kBonacciLift k (.mismatch m) =
      [.coinc ⟨0, Nat.zero_lt_of_lt m.two_le⟩,
        .mismatch ⟨m.a + 1, m.b + 1, m.c + 1, by have := m.hvalid; right; omega⟩] := by
  simp [kBonacciLift, show ¬ (m.c < m.b ∧ m.b < m.a) by omega, hc]

theorem kBonacciLift_mismatch_lt_eq {k : ℕ} (m : KBonacciMismatch k)
    (hlt : m.a < m.b ∧ m.b < m.c) (hc : m.c = (k : ℤ) - 1) :
    kBonacciLift k (.mismatch m) =
      [.coinc ⟨0, Nat.zero_lt_of_lt m.two_le⟩] ++
        kBonacciPalPair k ⟨(m.b + 1).toNat, by have := m.hvalid; omega⟩
          ⟨(m.a + 1).toNat, by have := m.hvalid; omega⟩ := by
  simp [kBonacciLift, show ¬ (m.c < m.b ∧ m.b < m.a) by omega, show ¬ m.c < (k : ℤ) - 1 by omega]

/-- `kBonacciLift k` commutes with the top-bottom swap involution `KBonacciTile.swap`. -/
theorem kBonacciLift_swap {k : ℕ} (t : KBonacciTile k) :
    kBonacciLift k t.swap = (kBonacciLift k t).map KBonacciTile.swap := by
  cases t with
  | coinc a => simp [List.map_map]
  | mismatch m =>
    rw [KBonacciTile.swap_mismatch]
    rcases m.hvalid with ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩
    · by_cases ha : m.a < (k : ℤ) - 1
      · rw [kBonacciLift_mismatch_gt_lt m ⟨h1, h2⟩ ha,
          kBonacciLift_mismatch_lt_lt m.swap ⟨by simpa using h1, by simpa using h2⟩
            (by simpa using ha)]
        simp [KBonacciMismatch.ext_iff]
      · have ha' : m.a = (k : ℤ) - 1 := by have := m.hvalid; omega
        rw [kBonacciLift_mismatch_gt_eq m ⟨h1, h2⟩ ha',
          kBonacciLift_mismatch_lt_eq m.swap ⟨by simpa using h1, by simpa using h2⟩
            (by simpa using ha'), List.map_append, List.map_singleton,
          KBonacciTile.swap_coinc, ← kBonacciPalPair_swap]; simp
    · by_cases hc : m.c < (k : ℤ) - 1
      · rw [kBonacciLift_mismatch_lt_lt m ⟨h1, h2⟩ hc,
          kBonacciLift_mismatch_gt_lt m.swap ⟨by simpa using h1, by simpa using h2⟩
            (by simpa using hc)]
        simp [KBonacciMismatch.ext_iff]
      · have hc' : m.c = (k : ℤ) - 1 := by have := m.hvalid; omega
        rw [kBonacciLift_mismatch_lt_eq m ⟨h1, h2⟩ hc',
          kBonacciLift_mismatch_gt_eq m.swap ⟨by simpa using h1, by simpa using h2⟩
            (by simpa using hc'), List.map_append, List.map_singleton,
          KBonacciTile.swap_coinc, ← kBonacciPalPair_swap]; simp

/-- Iterating `kBonacciLift k` commutes with `List.map KBonacciTile.swap`. -/
theorem applyWord_kBonacciLift_iterate_swap {k : ℕ} (n : ℕ) (w : List (KBonacciTile k)) :
    (applyWord (kBonacciLift k))^[n] (w.map KBonacciTile.swap) =
      ((applyWord (kBonacciLift k))^[n] w).map KBonacciTile.swap := by
  have hstep : ∀ v : List (KBonacciTile k),
      applyWord (kBonacciLift k) (v.map KBonacciTile.swap) =
        (applyWord (kBonacciLift k) v).map KBonacciTile.swap := fun v ↦ by
    induction v with
    | nil => rfl
    | cons t ts ih =>
      rw [List.map_cons, applyWord_cons, kBonacciLift_swap, ih, applyWord_cons, List.map_append]
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, hstep, iterate_succ_apply']

/-- Iterating `kBonacciLift k` on coincidences maps `kBonacciSubst k` via `KBonacciTile.coinc`. -/
theorem applyWord_kBonacciLift_iterate_coinc {k : ℕ} (n : ℕ) (v : List (Fin k)) :
    (applyWord (kBonacciLift k))^[n] (v.map KBonacciTile.coinc) =
      ((applyWord (kBonacciSubst k))^[n] v).map KBonacciTile.coinc := by
  have hstep : ∀ u : List (Fin k),
      applyWord (kBonacciLift k) (u.map KBonacciTile.coinc) =
        (applyWord (kBonacciSubst k) u).map KBonacciTile.coinc := fun u ↦ by
    induction u with
    | nil => rfl
    | cons a as ih =>
      rw [List.map_cons, applyWord_cons, kBonacciLift_coinc, ih, applyWord_cons, List.map_append]
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, hstep, iterate_succ_apply']

/-- Every lifted image `kBonacciLift k t` (for `2 ≤ k`) begins with the coincidence `[0]`. -/
theorem head_kBonacciLift_eq_coinc_zero {k : ℕ} (hk : 2 ≤ k) (t : KBonacciTile k) :
    ∃ rest : List (KBonacciTile k), kBonacciLift k t = .coinc ⟨0, by omega⟩ :: rest := by
  cases t with
  | coinc a => rw [kBonacciLift_coinc, kBonacciSubst_def]; split_ifs <;> exact ⟨_, rfl⟩
  | mismatch m => rw [kBonacciLift]; split_ifs <;> exact ⟨_, rfl⟩

/-- `kBonacciLift k` is non-erasing for every `k : ℕ`. -/
theorem isNonErasing_kBonacciLift (k : ℕ) : IsNonErasing (kBonacciLift k) := by
  rw [isNonErasing_iff]; intro t
  cases t with
  | coinc a => simp [(isNonErasing_kBonacciSubst k) a]
  | mismatch m =>
    obtain ⟨rest, hrest⟩ := head_kBonacciLift_eq_coinc_zero m.two_le (.mismatch m)
    simp [hrest]

private lemma applyWord_palRightQuot {k : ℕ} (hk : 2 ≤ k) {c b : ℤ}
    (hc : -1 ≤ c) (hcb : c ≤ b) (hb : b ≤ (k : ℤ) - 2) :
    applyWord (kBonacciSubst k) (palRightQuot k b c) = palRightQuot k (b + 1) (c + 1) := by
  have h0 : 0 < k := by omega
  have h1 : applyWord (kBonacciSubst k) (palRightQuot k b c) ++ kBonacciPal k (c + 1) =
      palRightQuot k (b + 1) (c + 1) ++ kBonacciPal k (c + 1) := by
    calc
      applyWord (kBonacciSubst k) (palRightQuot k b c) ++ kBonacciPal k (c + 1)
        = applyWord (kBonacciSubst k) (palRightQuot k b c ++ kBonacciPal k c) ++
            [⟨0, h0⟩] := by
          rw [← applyWord_kBonacciPal_append_zero hk hc (by omega), applyWord_append,
            ← List.append_assoc]
      _ = kBonacciPal k (b + 1) := by
          rw [palRightQuot_append hc hcb (by omega),
            applyWord_kBonacciPal_append_zero hk (by omega) hb]
      _ = palRightQuot k (b + 1) (c + 1) ++ kBonacciPal k (c + 1) :=
          (palRightQuot_append (k := k) (c := c + 1) (b := b + 1)
            (by omega) (by omega) (by omega)).symm
  exact List.append_cancel_right h1

private lemma applyWord_palLeftQuot_append {k : ℕ} (hk : 2 ≤ k) {c b : ℤ}
    (hc : -1 ≤ c) (hcb : c ≤ b) (hb : b ≤ (k : ℤ) - 2) (a : Fin k) :
    applyWord (kBonacciSubst k) (palLeftQuot k c b ++ [a]) =
      if h : a.1 + 1 < k then
        [⟨0, by omega⟩] ++ (palLeftQuot k (c + 1) (b + 1) ++ [⟨a.1 + 1, h⟩])
      else
        [⟨0, by omega⟩] ++ palLeftQuot k (c + 1) (b + 1) := by
  split_ifs with h
  · have h1 : applyWord (kBonacciSubst k) (kBonacciPal k c) ++
        applyWord (kBonacciSubst k) (palLeftQuot k c b ++ [a]) =
        applyWord (kBonacciSubst k) (kBonacciPal k c) ++
          ([⟨0, by omega⟩] ++ (palLeftQuot k (c + 1) (b + 1) ++ [⟨a.1 + 1, h⟩])) := by
      rw [← applyWord_append, ← List.append_assoc, append_palLeftQuot hc hcb (by omega),
        applyWord_append, applyWord_singleton, kBonacciSubst_of_lt h,
        show ([⟨0, Nat.zero_lt_of_lt a.2⟩, ⟨a.1 + 1, h⟩] : List (Fin k)) =
          [⟨0, by omega⟩] ++ [⟨a.1 + 1, h⟩] from rfl,
        ← List.append_assoc, applyWord_kBonacciPal_append_zero hk (by omega) hb,
        ← append_palLeftQuot (k := k) (c := c + 1) (b := b + 1) (by omega) (by omega) (by omega),
        ← applyWord_kBonacciPal_append_zero hk hc (by omega)]
      simp [List.append_assoc]
    exact List.append_cancel_left h1
  · have h1 : applyWord (kBonacciSubst k) (kBonacciPal k c) ++
        applyWord (kBonacciSubst k) (palLeftQuot k c b ++ [a]) =
        applyWord (kBonacciSubst k) (kBonacciPal k c) ++
          ([⟨0, by omega⟩] ++ palLeftQuot k (c + 1) (b + 1)) := by
      rw [← applyWord_append, ← List.append_assoc, append_palLeftQuot hc hcb (by omega),
        applyWord_append, applyWord_singleton, kBonacciSubst_of_ge h,
        applyWord_kBonacciPal_append_zero hk (by omega) hb,
        ← append_palLeftQuot (k := k) (c := c + 1) (b := b + 1) (by omega) (by omega) (by omega),
        ← applyWord_kBonacciPal_append_zero hk hc (by omega)]
      simp [List.append_assoc]
    exact List.append_cancel_left h1

private lemma flatMap_kBonacciLift_mismatch_gt {k : ℕ} (m : KBonacciMismatch k)
    (hgt : m.c < m.b ∧ m.b < m.a) :
    ((kBonacciLift k (.mismatch m)).map KBonacciTile.toPair).flatMap Prod.fst =
        applyWord (kBonacciSubst k) m.toPair.1 ∧
      ((kBonacciLift k (.mismatch m)).map KBonacciTile.toPair).flatMap Prod.snd =
        applyWord (kBonacciSubst k) m.toPair.2 := by
  have hv := m.hvalid; have hk : 2 ≤ k := m.two_le
  rw [m.toPair_of_gt hgt]
  set aFin : Fin k := ⟨m.a.toNat, by omega⟩
  by_cases ha : m.a < (k : ℤ) - 1
  · have ha_lt : aFin.1 + 1 < k := by simp [aFin]; omega
    rw [kBonacciLift_mismatch_gt_lt m hgt ha]
    set m' : KBonacciMismatch k := ⟨m.a + 1, m.b + 1, m.c + 1, by left; omega⟩
    have hfin : (⟨(m'.a).toNat, by have := m'.hvalid; omega⟩ : Fin k) = ⟨aFin.1 + 1, ha_lt⟩ := by
      ext; simp [m', aFin]; omega
    have hm' : m'.toPair =
        ([⟨aFin.1 + 1, ha_lt⟩] ++ palRightQuot k (m.b + 1) (m.c + 1),
          palLeftQuot k (m.c + 1) (m.b + 1) ++ [⟨aFin.1 + 1, ha_lt⟩]) := by
      rw [m'.toPair_of_gt ⟨by simp [m']; omega, by simp [m']; omega⟩, hfin]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      KBonacciTile.toPair_coinc, KBonacciTile.toPair_mismatch, hm']
    refine ⟨?_, ?_⟩
    · rw [applyWord_append, applyWord_singleton, kBonacciSubst_of_lt ha_lt,
        applyWord_palRightQuot hk (by omega) hgt.1.le (by omega)]; simp
    · rw [applyWord_palLeftQuot_append hk (by omega) hgt.1.le (by omega) aFin]; simp [ha_lt]
  · have ha_eq : m.a = (k : ℤ) - 1 := by omega
    have ha_nlt : ¬ aFin.1 + 1 < k := by simp [aFin]; omega
    rw [kBonacciLift_mismatch_gt_eq m hgt ha_eq]
    obtain ⟨hfst, hsnd⟩ := flatMap_kBonacciPalPair_le (k := k)
      (x := ⟨(m.c + 1).toNat, by omega⟩) (y := ⟨(m.b + 1).toNat, by omega⟩) (by simp; omega)
    simp only [show (((m.c + 1).toNat : ℕ) : ℤ) = m.c + 1 by omega,
      show (((m.b + 1).toNat : ℕ) : ℤ) = m.b + 1 by omega] at hfst hsnd
    simp only [List.map_append, List.map_singleton, List.flatMap_append, List.flatMap_singleton,
      KBonacciTile.toPair_coinc, hfst, hsnd]
    exact ⟨by rw [applyWord_append, applyWord_singleton, kBonacciSubst_of_ge ha_nlt,
        applyWord_palRightQuot hk (by omega) hgt.1.le (by omega)],
      by rw [applyWord_palLeftQuot_append hk (by omega) hgt.1.le (by omega) aFin]; simp [ha_nlt]⟩

/-- Exact balanced-pair lift theorem: for every tile `t : KBonacciTile k`, `balancedLift` of
`t.toPair` under `kBonacciSubst k` equals `(kBonacciLift k t).map KBonacciTile.toPair`. -/
theorem balancedLift_toPair_eq_map_kBonacciLift {k : ℕ} (t : KBonacciTile k) :
    balancedLift (kBonacciSubst k) t.toPair = (kBonacciLift k t).map KBonacciTile.toPair := by
  cases t with
  | coinc a =>
    rw [KBonacciTile.toPair_coinc, balancedLift_coincidence, kBonacciLift_coinc, List.map_map]
    simp
  | mismatch m =>
    rw [balancedLift_def]; symm
    refine decomposeBalancedPair_unique (fun q hq ↦ ?_) ?_ ?_
    · obtain ⟨t', _, rfl⟩ := List.mem_map.mp hq; exact isIrreducibleBalancedPair_toPair t'
    · rw [KBonacciTile.toPair_mismatch, mapPair_fst]
      rcases m.hvalid with ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩
      · exact (flatMap_kBonacciLift_mismatch_gt m ⟨h1, h2⟩).1
      · have h2s := (flatMap_kBonacciLift_mismatch_gt m.swap
          ⟨by simpa using h1, by simpa using h2⟩).2
        have hl : ((kBonacciLift k (.mismatch m)).map KBonacciTile.toPair).flatMap Prod.fst =
            ((kBonacciLift k (.mismatch m.swap)).map KBonacciTile.toPair).flatMap Prod.snd := by
          rw [← KBonacciTile.swap_mismatch, kBonacciLift_swap, List.map_map,
            List.flatMap_map, List.flatMap_map]; congr 1; funext x; simp
        rw [hl, h2s, m.toPair_swap]; rfl
    · rw [KBonacciTile.toPair_mismatch, mapPair_snd]
      rcases m.hvalid with ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩
      · exact (flatMap_kBonacciLift_mismatch_gt m ⟨h1, h2⟩).2
      · have h1s := (flatMap_kBonacciLift_mismatch_gt m.swap
          ⟨by simpa using h1, by simpa using h2⟩).1
        have hr : ((kBonacciLift k (.mismatch m)).map KBonacciTile.toPair).flatMap Prod.snd =
            ((kBonacciLift k (.mismatch m.swap)).map KBonacciTile.toPair).flatMap Prod.fst := by
          rw [← KBonacciTile.swap_mismatch, kBonacciLift_swap, List.map_map,
            List.flatMap_map, List.flatMap_map]; congr 1; funext x; simp
        rw [hr, h1s, m.toPair_swap]; rfl

/-- Iterating `kBonacciLift k` `n` times and projecting top/bottom recovers `(applyWord φ)^[n]`. -/
theorem flatMap_iterate_kBonacciLift {k : ℕ} (n : ℕ) (w : List (KBonacciTile k)) :
    (((applyWord (kBonacciLift k))^[n] w).map KBonacciTile.toPair).flatMap Prod.fst =
        (applyWord (kBonacciSubst k))^[n] ((w.map KBonacciTile.toPair).flatMap Prod.fst) ∧
      (((applyWord (kBonacciLift k))^[n] w).map KBonacciTile.toPair).flatMap Prod.snd =
        (applyWord (kBonacciSubst k))^[n] ((w.map KBonacciTile.toPair).flatMap Prod.snd) := by
  have hmap : ∀ m : ℕ, ((applyWord (kBonacciLift k))^[m] w).map KBonacciTile.toPair =
      (applyWord (balancedLift (kBonacciSubst k)))^[m] (w.map KBonacciTile.toPair) := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ← ih, applyWord_def, applyWord_def,
        List.map_flatMap, List.flatMap_map]
      congr 1; funext t; exact (balancedLift_toPair_eq_map_kBonacciLift t).symm
  have hbal : ∀ p ∈ w.map KBonacciTile.toPair, IsBalancedPair p := fun p hp ↦ by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp; exact isBalancedPair_toPair t
  rw [hmap n]
  exact ⟨flatMap_fst_applyWord_balancedLift_iterate (isNonErasing_kBonacciSubst k) n hbal,
    flatMap_snd_applyWord_balancedLift_iterate (isNonErasing_kBonacciSubst k) n hbal⟩

end LiftMorphism

/-! ### 2. Coding Map, Coincidence Termination, and Branch Discrepancy Witness -/

section CodingAndTermination

/-- The finite set `Γ_k` of irreducible balanced pairs over `Fin k` for `kBonacciSubst k`. -/
def kBonacciBalancedPairs (k : ℕ) : Finset (List (Fin k) × List (Fin k)) :=
  Finset.univ.image KBonacciTile.toPair

theorem kBonacciBalancedPairs_def (k : ℕ) :
    kBonacciBalancedPairs k = Finset.univ.image KBonacciTile.toPair := by rfl

@[simp] theorem mem_kBonacciBalancedPairs_iff {k : ℕ} {p : List (Fin k) × List (Fin k)} :
    p ∈ kBonacciBalancedPairs k ↔ ∃ t : KBonacciTile k, t.toPair = p := by
  simp [kBonacciBalancedPairs]

/-- For `2 ≤ k`, `kBonacciBalancedPairs k` satisfies `SatisfiesCoincidenceCondition`. -/
theorem satisfiesCoincidenceCondition_kBonacciBalancedPairs {k : ℕ} (hk : 2 ≤ k) :
    SatisfiesCoincidenceCondition (kBonacciSubst k) (kBonacciBalancedPairs k) := by
  rw [satisfiesCoincidenceCondition_iff, isBalancedPairClosed_iff]
  refine ⟨⟨fun p hp ↦ ?_, fun p hp q hq ↦ ?_⟩, fun p hp ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := mem_kBonacciBalancedPairs_iff.mp hp; exact isIrreducibleBalancedPair_toPair t
  · obtain ⟨t, rfl⟩ := mem_kBonacciBalancedPairs_iff.mp hp
    rw [balancedLift_toPair_eq_map_kBonacciLift] at hq
    obtain ⟨t', _, rfl⟩ := List.mem_map.mp hq; exact mem_kBonacciBalancedPairs_iff.mpr ⟨t', rfl⟩
  · obtain ⟨t, rfl⟩ := mem_kBonacciBalancedPairs_iff.mp hp
    obtain ⟨rest, hrest⟩ := head_kBonacciLift_eq_coinc_zero hk t
    refine ⟨1, ([⟨0, by omega⟩], [⟨0, by omega⟩]), ?_, ⟨0, by omega⟩, rfl⟩
    simp [balancedLift_toPair_eq_map_kBonacciLift, hrest]

/-- Coding map `ι : Fin k → KBonacciTile k`: maps `a < k - 1` to `[-1, 0, a + 1]` and `k - 1` to
`[0]`. -/
def kBonacciCoding (k : ℕ) (a : Fin k) : KBonacciTile k :=
  if h : a.1 + 1 < k then .mismatch ⟨-1, 0, a.1 + 1, by right; omega⟩
  else .coinc ⟨0, Nat.zero_lt_of_lt a.2⟩

theorem kBonacciCoding_def (k : ℕ) (a : Fin k) :
    kBonacciCoding k a =
      if h : a.1 + 1 < k then .mismatch ⟨-1, 0, a.1 + 1, by right; omega⟩
      else .coinc ⟨0, Nat.zero_lt_of_lt a.2⟩ := by rfl

theorem kBonacciCoding_of_lt {k : ℕ} {a : Fin k} (h : a.1 + 1 < k) :
    kBonacciCoding k a = .mismatch ⟨-1, 0, a.1 + 1, by right; omega⟩ := by simp [kBonacciCoding, h]

theorem kBonacciCoding_of_ge {k : ℕ} {a : Fin k} (h : ¬ a.1 + 1 < k) :
    kBonacciCoding k a = .coinc ⟨0, Nat.zero_lt_of_lt a.2⟩ := by simp [kBonacciCoding, h]

/-- Top projection of `kBonacciCoding k a` equals `kBonacciSubst k a`. -/
@[simp] theorem toPair_fst_kBonacciCoding {k : ℕ} (a : Fin k) :
    (kBonacciCoding k a).toPair.1 = kBonacciSubst k a := by
  by_cases h : a.1 + 1 < k
  · rw [kBonacciCoding_of_lt h, kBonacciSubst_of_lt h, KBonacciTile.toPair_mismatch]
    have hp := KBonacciMismatch.toPair_neg_one_zero (k := k) (c := a.1 + 1) (by omega) h
    simpa using congrArg Prod.fst hp
  · rw [kBonacciCoding_of_ge h, kBonacciSubst_of_ge h, KBonacciTile.toPair_coinc]

/-- Bottom projection of `kBonacciCoding k a`: `[a + 1, 0]` if `a + 1 < k`, else `[0]`. -/
theorem toPair_snd_kBonacciCoding {k : ℕ} (a : Fin k) :
    (kBonacciCoding k a).toPair.2 =
      if h : a.1 + 1 < k then [⟨a.1 + 1, h⟩, ⟨0, Nat.zero_lt_of_lt a.2⟩]
      else [⟨0, Nat.zero_lt_of_lt a.2⟩] := by
  by_cases h : a.1 + 1 < k
  · rw [kBonacciCoding_of_lt h, KBonacciTile.toPair_mismatch]
    have hp := KBonacciMismatch.toPair_neg_one_zero (k := k) (c := a.1 + 1) (by omega) h
    simpa [h] using congrArg Prod.snd hp
  · rw [kBonacciCoding_of_ge h, KBonacciTile.toPair_coinc]; simp [h]

/-- `blockStart (kBonacciSubst k) (kBonacciWord k hk)` is strictly increasing. -/
theorem blockStart_kBonacciWord_strictMono {k : ℕ} (hk : 2 ≤ k) :
    StrictMono (blockStart (kBonacciSubst k) (kBonacciWord k hk)) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    rw [blockStart_succ]
    have := (isNonErasing_kBonacciSubst k).length_pos (kBonacciWord k hk m); omega

/-- Consecutive block-start indices of `kBonacciWord k hk` differ by at most `2`. -/
theorem blockStart_kBonacciWord_succ_le {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    blockStart (kBonacciSubst k) (kBonacciWord k hk) (m + 1) ≤
      blockStart (kBonacciSubst k) (kBonacciWord k hk) m + 2 := by
  rw [blockStart_succ]
  exact Nat.add_le_add_left (length_kBonacciSubst_le_two k _) _

/-- At every block-start position `blockStart φ u m`, the `k`-bonacci word takes value `0`. -/
theorem kBonacciWord_at_blockStart {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    kBonacciWord k hk (blockStart (kBonacciSubst k) (kBonacciWord k hk) m) = ⟨0, by omega⟩ := by
  have hfp := isFixedPoint_kBonacciWord hk m
  have hpos := (isNonErasing_kBonacciSubst k).length_pos (kBonacciWord k hk m)
  have h0 := congrArg (·[0]?) hfp
  rw [List.getElem?_eq_getElem (by simp [hpos]), getElem_infSlice, Nat.add_zero,
    kBonacciSubst_def] at h0
  split_ifs at h0 <;> simpa using h0

private lemma kBonacciWord_eq_zero_iff_exists_blockStart {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    kBonacciWord k hk i = ⟨0, by omega⟩ ↔
      ∃ m : ℕ, i = blockStart (kBonacciSubst k) (kBonacciWord k hk) m := by
  refine ⟨fun hi0 ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ kBonacciWord_at_blockStart hk m⟩
  have hex : ∃ n, i < blockStart (kBonacciSubst k) (kBonacciWord k hk) n :=
    ⟨i + 1, (Nat.lt_succ_self i).trans_le ((blockStart_kBonacciWord_strictMono hk).id_le _)⟩
  classical
  have hn_lt : i < blockStart (kBonacciSubst k) (kBonacciWord k hk) (Nat.find hex) :=
    Nat.find_spec hex
  have hn_pos : 0 < Nat.find hex := by
    by_contra h0; have hn0 : Nat.find hex = 0 := by omega
    rw [hn0, blockStart_zero] at hn_lt; omega
  let m := Nat.find hex - 1
  have hm_ge : blockStart (kBonacciSubst k) (kBonacciWord k hk) m ≤ i := by
    by_contra hlt; exact Nat.find_min hex (show m < Nat.find hex by omega) (by omega)
  have hm_lt : i < blockStart (kBonacciSubst k) (kBonacciWord k hk) (m + 1) := by
    simpa [m, Nat.sub_add_cancel hn_pos] using hn_lt
  refine ⟨m, ?_⟩
  by_contra hne
  rw [blockStart_succ] at hm_lt
  by_cases hlast : (kBonacciWord k hk m).1 + 1 < k
  · have hlen : (kBonacciSubst k (kBonacciWord k hk m)).length = 2 := by
      simp [kBonacciSubst_of_lt hlast]
    have hi_eq : i = blockStart (kBonacciSubst k) (kBonacciWord k hk) m + 1 := by omega
    have h1 := congrArg (·[1]?) (isFixedPoint_kBonacciWord hk m)
    rw [List.getElem?_eq_getElem (by rw [length_infSlice, hlen]; decide), getElem_infSlice,
      ← hi_eq, hi0, kBonacciSubst_of_lt hlast] at h1
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Fin.ext_iff]
      at h1; omega
  · have hlen : (kBonacciSubst k (kBonacciWord k hk m)).length = 1 := by
      simp [kBonacciSubst_of_ge hlast]
    omega

/-- Coding alignment on `kBonacciWord`: `(kBonacciCoding k (u m)).toPair` matches the slice of `u`
and `fun t ↦ u (t + 1)` at `blockStart φ u m`. -/
theorem kBonacciCoding_toPair_eq_infSlices {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    let φ := kBonacciSubst k
    let u := kBonacciWord k hk
    (kBonacciCoding k (u m)).toPair =
      (infSlice u (blockStart φ u m) (φ (u m)).length,
        infSlice (fun t ↦ u (t + 1)) (blockStart φ u m) (φ (u m)).length) := by
  dsimp only
  have hfp := isFixedPoint_kBonacciWord hk m
  have hnext0 : kBonacciWord k hk
      (blockStart (kBonacciSubst k) (kBonacciWord k hk) m +
        (kBonacciSubst k (kBonacciWord k hk m)).length) = ⟨0, by omega⟩ := by
    simpa [blockStart_succ] using kBonacciWord_at_blockStart hk (m + 1)
  ext1
  · exact (toPair_fst_kBonacciCoding _).trans hfp.symm
  · rw [toPair_snd_kBonacciCoding]
    by_cases h : (kBonacciWord k hk m).1 + 1 < k
    · have hlen : (kBonacciSubst k (kBonacciWord k hk m)).length = 2 := by
        simp [kBonacciSubst_of_lt h]
      rw [hlen] at hfp hnext0 ⊢
      have hs2 : infSlice (fun t ↦ kBonacciWord k hk (t + 1))
          (blockStart (kBonacciSubst k) (kBonacciWord k hk) m) 2 =
          [kBonacciWord k hk (blockStart (kBonacciSubst k) (kBonacciWord k hk) m + 1),
            kBonacciWord k hk (blockStart (kBonacciSubst k) (kBonacciWord k hk) m + 2)] := by
        simpa [infSlice_one, Nat.add_assoc] using
          infSlice_add (fun t ↦ kBonacciWord k hk (t + 1))
            (blockStart (kBonacciSubst k) (kBonacciWord k hk) m) 1 1
      have h1 := congrArg (·[1]?) hfp
      rw [List.getElem?_eq_getElem (by simp), getElem_infSlice, kBonacciSubst_of_lt h] at h1
      have hu1 : kBonacciWord k hk (blockStart (kBonacciSubst k) (kBonacciWord k hk) m + 1) =
          ⟨(kBonacciWord k hk m).1 + 1, h⟩ := by simpa using h1
      simp [h, hs2, hu1, hnext0]
    · have hlen : (kBonacciSubst k (kBonacciWord k hk m)).length = 1 := by
        simp [kBonacciSubst_of_ge h]
      rw [hlen] at hnext0 ⊢; simp [h, infSlice_one, hnext0]

/-- For `2 ≤ k`, the balanced-pair algorithm for `kBonacciSubst k` on `kBonacciWord k hk` and
prefix `[0]` terminates with coincidence via `kBonacciBalancedPairs k`. -/
theorem terminatesWithCoincidence_kBonacciSubst {k : ℕ} (hk : 2 ≤ k) :
    TerminatesWithCoincidence (kBonacciSubst k) (kBonacciWord k hk) [⟨0, by omega⟩] := by
  have hu0 : kBonacciWord k hk 0 = ⟨0, by omega⟩ := kBonacciWord_zero hk
  refine ⟨⟨by simp, by simp [infSlice_one, hu0]⟩, kBonacciBalancedPairs k,
    satisfiesCoincidenceCondition_kBonacciBalancedPairs hk, ?_⟩
  rintro p ⟨i, j, ⟨hij, hi, hj, hmid⟩, rfl⟩ q hq
  obtain ⟨m, rfl⟩ := (kBonacciWord_eq_zero_iff_exists_blockStart hk i).mp
    (by simpa [infSlice_one] using hi)
  obtain ⟨m', rfl⟩ := (kBonacciWord_eq_zero_iff_exists_blockStart hk j).mp
    (by simpa [infSlice_one] using hj)
  have hmm' : m < m' := by
    by_contra hle
    have := (blockStart_kBonacciWord_strictMono hk).monotone (Nat.le_of_not_lt hle); omega
  have hm'_eq : m' = m + 1 := by
    by_contra hne
    exact hmid (blockStart (kBonacciSubst k) (kBonacciWord k hk) (m + 1))
      (blockStart_kBonacciWord_strictMono hk (Nat.lt_succ_self m))
      (blockStart_kBonacciWord_strictMono hk (by omega))
      (by rw [List.length_singleton, infSlice_one, kBonacciWord_at_blockStart hk (m + 1)])
  subst hm'_eq
  have hsub : blockStart (kBonacciSubst k) (kBonacciWord k hk) (m + 1) -
      blockStart (kBonacciSubst k) (kBonacciWord k hk) m =
      (kBonacciSubst k (kBonacciWord k hk m)).length := by
    rw [blockStart_succ, Nat.add_sub_cancel_left]
  have hshift : infSlice (kBonacciWord k hk)
      (blockStart (kBonacciSubst k) (kBonacciWord k hk) m + ([⟨0, by omega⟩] : List (Fin k)).length)
      (kBonacciSubst k (kBonacciWord k hk m)).length =
      infSlice (fun t ↦ kBonacciWord k hk (t + 1))
        (blockStart (kBonacciSubst k) (kBonacciWord k hk) m)
        (kBonacciSubst k (kBonacciWord k hk m)).length := by
    ext r : 1; simp [infSlice_def, Nat.add_right_comm, Nat.add_assoc]
  rw [hsub, hshift, ← kBonacciCoding_toPair_eq_infSlices hk m,
    decomposeBalancedPair_of_isIrreducibleBalancedPair (isIrreducibleBalancedPair_toPair _)] at hq
  rcases List.mem_singleton.mp hq with rfl
  exact mem_kBonacciBalancedPairs_iff.mpr ⟨kBonacciCoding k (kBonacciWord k hk m), rfl⟩

/-- Unbounded integer version of `pal(x, y)` used to evaluate the literal expression
`pal(c + 1, b + 1)` when `c = k - 1`. -/
def kBonacciIntPalPair (x y : ℤ) : List (ℤ × ℤ × ℤ) :=
  if x = y then []
  else if y < x then
    let prev := kBonacciIntPalPair (x - 1) y
    prev ++ [(x, y, -1)] ++ prev
  else
    let prev := kBonacciIntPalPair x (y - 1)
    prev ++ [(-1, x, y)] ++ prev
termination_by (x - y).natAbs
decreasing_by all_goals omega

theorem kBonacciIntPalPair_def (x y : ℤ) :
    kBonacciIntPalPair x y =
      if x = y then []
      else if y < x then
        let prev := kBonacciIntPalPair (x - 1) y
        prev ++ [(x, y, -1)] ++ prev
      else
        let prev := kBonacciIntPalPair x (y - 1)
        prev ++ [(-1, x, y)] ++ prev := by
  rw [kBonacciIntPalPair]

/-- Formal discrepancy witness for the `a < b < c = k - 1` branch of the lifted morphism:
`c + 1 = k` lies outside `Σ = {0, ..., k - 1}`, and at `k = 3` on
`a_6 = [-1, 1, 2] = ([0, 1, 0, 2], [2, 0, 1, 0])`, `kBonacciIntPalPair 3 2` equals `[(3, 2, -1)]`
(giving `2` tiles with `[0]`), whereas `applyWord tribonacciSubst [0, 1, 0, 2]` has length `7` and
`balancedLift` decomposes `mapPair tribonacciSubst a_6` into `4` irreducible tiles (`[0]` plus
`kBonacciPalPair 3 2 0`). -/
theorem erratum_kBonacciLift_line1408 :
    (∀ (k : ℕ) (a b c : ℤ), a < b → b < c → c = (k : ℤ) - 1 → ¬ c + 1 < (k : ℤ)) ∧
    kBonacciIntPalPair 3 2 = [(3, 2, -1)] ∧
    (applyWord tribonacciSubst ([0, 1, 0, 2] : List (Fin 3))).length = 7 ∧
    let a6 : KBonacciMismatch 3 := ⟨-1, 1, 2, by right; omega⟩
    1 + (kBonacciIntPalPair (a6.c + 1) (a6.b + 1)).length = 2 ∧
    (balancedLift tribonacciSubst a6.toPair).length = 4 ∧
    (kBonacciLift 3 (.mismatch a6)).length = 4 := by
  have hi : kBonacciIntPalPair 3 2 = [(3, 2, -1)] := by
    rw [kBonacciIntPalPair]; simp [kBonacciIntPalPair]
  have hp0 : kBonacciPalPair 3 0 0 = [] := kBonacciPalPair_self 3 0
  have hp1 : (kBonacciPalPair 3 1 0).length = 1 := by
    rw [kBonacciPalPair_of_gt (by decide)]
    have h10 : (⟨(1 : Fin 3).1 - 1, by omega⟩ : Fin 3) = 0 := rfl
    rw [h10, hp0]; rfl
  have hp2 : (kBonacciPalPair 3 2 0).length = 3 := by
    rw [kBonacciPalPair_of_gt (by decide)]
    have h21 : (⟨(2 : Fin 3).1 - 1, by omega⟩ : Fin 3) = 1 := rfl
    rw [h21]; simp [hp1]
  have hlift : (kBonacciLift 3 (.mismatch ⟨-1, 1, 2, by right; omega⟩)).length = 4 := by
    rw [kBonacciLift_mismatch_lt_eq _ (by decide) rfl]
    change ([KBonacciTile.coinc 0] ++ kBonacciPalPair 3 2 0).length = 4
    simp [hp2]
  refine ⟨fun _ _ _ _ _ _ hc ↦ by omega, hi, by simp [applyWord_cons], ?_⟩
  dsimp only
  refine ⟨by simpa using congrArg (1 + List.length ·) hi, ?_, hlift⟩
  rw [tribonacciSubst_def, ← KBonacciTile.toPair_mismatch, balancedLift_toPair_eq_map_kBonacciLift,
    List.length_map]
  exact hlift

end CodingAndTermination

end Papers.arxiv_2405_05279
