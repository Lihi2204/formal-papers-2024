module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Vernitski, "Gauss diagrams as cubic
   graphs: The choice of the Hamiltonian cycle matters", arXiv:2407.09144,
   https://arxiv.org/abs/2407.09144. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09144.Interlacement

/-!
# Single-Flip Chord Matchings and Crossing-Rotation Formulas

This module develops the combinatorial action of a single flip on chord matchings (`flipPerm`,
`HasAdjacentInterlacingChords`, `singleFlipMatching`) together with explicit half-edge formulas for
`TauCeti.BasedOrientedGaussCode.toOrientedPDCode.toPDCode.crossingRotation`.

## Main declarations

* `flipPerm`: the involution on `Fin m` fixing indices `< k` and reversing indices `≥ k`.
* `HasAdjacentInterlacingChords`: predicate for adjacent interlacing chords `(0, k)` and
  `(k - 1, 2 * n - 1)`.
* `singleFlipMatching`: the chord matching obtained by performing a single flip on the two
  adjacent interlacing chords.
* `crossingRotation_toBasedOrientedGaussCode`: explicit half-edge formula for the crossing rotation
  of `toBasedOrientedGaussCode M sign`.
* `isPlanar_toBasedOrientedGaussCode_neg`: global sign negation preserves planarity.

## Source correspondence

* Section 4 (`sec:preserved`), Figures 9–10: chord-matching formulation of a single flip along two
  adjacent interlacing chords.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_09144

open Equiv Equiv.Perm TauCeti

section FlipPerm

private def flipPermFn (m k : ℕ) (i : Fin m) : Fin m :=
  if h : i.val < k then i else ⟨m - 1 + k - i.val, by omega⟩

private theorem flipPermFn_involutive (m k : ℕ) : Function.Involutive (flipPermFn m k) := by
  intro i
  by_cases h1 : i.val < k
  · simp [flipPermFn, h1]
  · have h2 : ¬ (m - 1 + k - i.val < k) := by omega
    simp only [flipPermFn, h1, ↓reduceDIte, h2]
    exact Fin.ext (by dsimp; omega)

/-- The involution on `Fin m` fixing all indices strictly less than `k` and reversing the suffix
of indices at least `k`. -/
def flipPerm (m k : ℕ) : Equiv.Perm (Fin m) :=
  (flipPermFn_involutive m k).toPerm (flipPermFn m k)

/-- `flipPerm m k` fixes every index with `i.val < k`. -/
@[simp]
theorem flipPerm_apply_of_lt {m k : ℕ} {i : Fin m} (h : i.val < k) :
    flipPerm m k i = i := by
  change flipPermFn m k i = i; simp [flipPermFn, h]

/-- `flipPerm m k` sends an index with `k ≤ i.val` to `m - 1 + k - i.val`. -/
@[simp]
theorem flipPerm_apply_of_le {m k : ℕ} {i : Fin m} (h : k ≤ i.val) :
    flipPerm m k i = ⟨m - 1 + k - i.val, by omega⟩ := by
  change flipPermFn m k i = _; simp [flipPermFn, not_lt.mpr h]

/-- `flipPerm m k` is an involution. -/
@[simp]
theorem flipPerm_apply_apply (m k : ℕ) (i : Fin m) :
    flipPerm m k (flipPerm m k i) = i :=
  flipPermFn_involutive m k i

/-- `flipPerm m k` is its own inverse. -/
@[simp]
theorem flipPerm_symm (m k : ℕ) :
    (flipPerm m k).symm = flipPerm m k := by
  apply Equiv.ext; intro i; rw [Equiv.symm_apply_eq, flipPerm_apply_apply]

/-- `flipPerm m k` preserves the partition into indices `< k` and indices `≥ k`. -/
theorem flipPerm_val_lt_iff (m k : ℕ) (i : Fin m) :
    (flipPerm m k i).val < k ↔ i.val < k := by
  by_cases hi : i.val < k
  · simp [hi]
  · simp only [flipPerm_apply_of_le (not_lt.mp hi), hi, iff_false, not_lt]; omega

/-- `flipPerm m k` reverses order on indices `≥ k`. -/
theorem flipPerm_lt_flipPerm_iff {m k : ℕ} {i j : Fin m}
    (hi : k ≤ i.val) (hj : k ≤ j.val) :
    flipPerm m k i < flipPerm m k j ↔ j < i := by
  simp only [flipPerm_apply_of_le hi, flipPerm_apply_of_le hj, Fin.lt_def]
  omega

end FlipPerm

section SingleFlipMatching

/-- A chord matching `M` on `Fin (2 * n)` has **adjacent interlacing chords** at cut `k` if
`2 ≤ k`, `k + 2 ≤ 2 * n`, vertex `0` is matched to `k`, and vertex `k - 1` is matched to
`2 * n - 1`. -/
def HasAdjacentInterlacingChords {n : ℕ} (M : PerfectMatching (Fin (2 * n))) (k : ℕ) : Prop :=
  2 ≤ k ∧ k + 2 ≤ 2 * n ∧
    (∃ (h0 : 0 < 2 * n) (hk : k < 2 * n), M.val ⟨0, h0⟩ = ⟨k, hk⟩) ∧
    (∃ (hk1 : k - 1 < 2 * n) (hlast : 2 * n - 1 < 2 * n),
      M.val ⟨k - 1, hk1⟩ = ⟨2 * n - 1, hlast⟩)

/-- Characterization of `HasAdjacentInterlacingChords`. -/
theorem hasAdjacentInterlacingChords_iff {n : ℕ} (M : PerfectMatching (Fin (2 * n))) (k : ℕ) :
    HasAdjacentInterlacingChords M k ↔
      2 ≤ k ∧ k + 2 ≤ 2 * n ∧
        (∃ (h0 : 0 < 2 * n) (hk : k < 2 * n), M.val ⟨0, h0⟩ = ⟨k, hk⟩) ∧
        (∃ (hk1 : k - 1 < 2 * n) (hlast : 2 * n - 1 < 2 * n),
          M.val ⟨k - 1, hk1⟩ = ⟨2 * n - 1, hlast⟩) :=
  Iff.rfl

/-- Constructor for `HasAdjacentInterlacingChords`. -/
theorem HasAdjacentInterlacingChords.mk {n : ℕ} {M : PerfectMatching (Fin (2 * n))} {k : ℕ}
    (hk_lo : 2 ≤ k) (hk_hi : k + 2 ≤ 2 * n)
    (h0k : M.val ⟨0, by omega⟩ = ⟨k, by omega⟩)
    (hk1 : M.val ⟨k - 1, by omega⟩ = ⟨2 * n - 1, by omega⟩) :
    HasAdjacentInterlacingChords M k :=
  ⟨hk_lo, hk_hi, ⟨by omega, by omega, h0k⟩, ⟨by omega, by omega, hk1⟩⟩

/-- Lower bound `2 ≤ k` from `HasAdjacentInterlacingChords`. -/
theorem HasAdjacentInterlacingChords.two_le_k {n : ℕ} {M : PerfectMatching (Fin (2 * n))}
    {k : ℕ} (h : HasAdjacentInterlacingChords M k) : 2 ≤ k :=
  h.1

/-- Upper bound `k + 2 ≤ 2 * n` from `HasAdjacentInterlacingChords`. -/
theorem HasAdjacentInterlacingChords.k_add_two_le {n : ℕ} {M : PerfectMatching (Fin (2 * n))}
    {k : ℕ} (h : HasAdjacentInterlacingChords M k) : k + 2 ≤ 2 * n :=
  h.2.1

/-- A matching with adjacent interlacing chords has at least two chords (`2 ≤ n`). -/
theorem HasAdjacentInterlacingChords.two_le_n {n : ℕ} {M : PerfectMatching (Fin (2 * n))}
    {k : ℕ} (h : HasAdjacentInterlacingChords M k) : 2 ≤ n := by
  have := h.two_le_k; have := h.k_add_two_le; omega

/-- A matching with adjacent interlacing chords has `n ≠ 0`. -/
theorem HasAdjacentInterlacingChords.n_ne_zero {n : ℕ} {M : PerfectMatching (Fin (2 * n))}
    {k : ℕ} (h : HasAdjacentInterlacingChords M k) : n ≠ 0 := by
  have := h.two_le_n; omega

/-- Vertex `0` is matched to `k`. -/
theorem HasAdjacentInterlacingChords.partner_zero {n : ℕ} {M : PerfectMatching (Fin (2 * n))}
    {k : ℕ} (h : HasAdjacentInterlacingChords M k) (h0 : 0 < 2 * n) :
    M.val ⟨0, h0⟩ = ⟨k, by have := h.k_add_two_le; omega⟩ := by
  obtain ⟨_, _, ⟨_, _, hmk⟩, _⟩ := h; exact hmk

/-- Vertex `k` is matched to `0`. -/
theorem HasAdjacentInterlacingChords.partner_k {n : ℕ} {M : PerfectMatching (Fin (2 * n))}
    {k : ℕ} (h : HasAdjacentInterlacingChords M k) (hk : k < 2 * n) :
    M.val ⟨k, hk⟩ = ⟨0, by have := h.k_add_two_le; omega⟩ := by
  have h0 := h.partner_zero (by have := h.k_add_two_le; omega)
  calc
    M.val ⟨k, hk⟩ = M.val (M.val ⟨0, by have := h.k_add_two_le; omega⟩) := by rw [h0]
    _ = ⟨0, by have := h.k_add_two_le; omega⟩ := M.apply_apply _

/-- Vertex `k - 1` is matched to `2 * n - 1`. -/
theorem HasAdjacentInterlacingChords.partner_k_sub_one {n : ℕ}
    {M : PerfectMatching (Fin (2 * n))} {k : ℕ} (h : HasAdjacentInterlacingChords M k)
    (hk1 : k - 1 < 2 * n) :
    M.val ⟨k - 1, hk1⟩ = ⟨2 * n - 1, by have := h.k_add_two_le; omega⟩ := by
  obtain ⟨_, _, _, ⟨_, _, hml⟩⟩ := h; exact hml

/-- Vertex `2 * n - 1` is matched to `k - 1`. -/
theorem HasAdjacentInterlacingChords.partner_last {n : ℕ}
    {M : PerfectMatching (Fin (2 * n))} {k : ℕ} (h : HasAdjacentInterlacingChords M k)
    (hlast : 2 * n - 1 < 2 * n) :
    M.val ⟨2 * n - 1, hlast⟩ = ⟨k - 1, by have := h.k_add_two_le; omega⟩ := by
  have hk1 := h.partner_k_sub_one (by have := h.k_add_two_le; omega)
  calc
    M.val ⟨2 * n - 1, hlast⟩ = M.val (M.val ⟨k - 1, by have := h.k_add_two_le; omega⟩) := by
      rw [hk1]
    _ = ⟨k - 1, by have := h.k_add_two_le; omega⟩ := M.apply_apply _

/-- If `u` is matched to `v` and `i ≠ v`, then `i`'s partner is not `u`. -/
theorem partner_ne_of_ne_partner {α : Type*} (M : PerfectMatching α) {i u v : α}
    (huv : M.val u = v) (hi : i ≠ v) : M.val i ≠ u := fun h ↦
  hi (by calc i = M.val (M.val i) := (M.apply_apply i).symm
    _ = M.val u := congrArg M.val h
    _ = v := huv)

private def singleFlipConjugator {n : ℕ} (k : ℕ) (hk_hi : k + 2 ≤ 2 * n) :
    Equiv.Perm (Fin (2 * n)) :=
  Equiv.swap ⟨k, by omega⟩ ⟨2 * n - 1, by omega⟩ * flipPerm (2 * n) k

private theorem singleFlipConjugator_apply_zero {n : ℕ} {k : ℕ} (hk_lo : 2 ≤ k)
    (hk_hi : k + 2 ≤ 2 * n) :
    singleFlipConjugator k hk_hi ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  rw [singleFlipConjugator, Equiv.Perm.mul_apply, flipPerm_apply_of_lt (by dsimp; omega)]
  exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ by have := Fin.mk.inj h; omega)
    (fun h ↦ by have := Fin.mk.inj h; omega)

private theorem singleFlipConjugator_apply_k_sub_one {n : ℕ} {k : ℕ} (hk_lo : 2 ≤ k)
    (hk_hi : k + 2 ≤ 2 * n) :
    singleFlipConjugator k hk_hi ⟨k - 1, by omega⟩ = ⟨k - 1, by omega⟩ := by
  rw [singleFlipConjugator, Equiv.Perm.mul_apply, flipPerm_apply_of_lt (by dsimp; omega)]
  exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ by have := Fin.mk.inj h; omega)
    (fun h ↦ by have := Fin.mk.inj h; omega)

private theorem singleFlipConjugator_apply_k {n : ℕ} {k : ℕ} (hk_hi : k + 2 ≤ 2 * n) :
    singleFlipConjugator k hk_hi ⟨k, by omega⟩ = ⟨k, by omega⟩ := by
  rw [singleFlipConjugator, Equiv.Perm.mul_apply, flipPerm_apply_of_le (le_refl k)]
  have hval : (⟨2 * n - 1 + k - k, by omega⟩ : Fin (2 * n)) = ⟨2 * n - 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hval, Equiv.swap_apply_right]

private theorem singleFlipConjugator_apply_last {n : ℕ} {k : ℕ} (hk_hi : k + 2 ≤ 2 * n) :
    singleFlipConjugator k hk_hi ⟨2 * n - 1, by omega⟩ = ⟨2 * n - 1, by omega⟩ := by
  rw [singleFlipConjugator, Equiv.Perm.mul_apply, flipPerm_apply_of_le (by dsimp; omega)]
  have hval : (⟨2 * n - 1 + k - (2 * n - 1), by omega⟩ : Fin (2 * n)) = ⟨k, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hval, Equiv.swap_apply_left]

private theorem singleFlipConjugator_apply_of_interior {n : ℕ} {k : ℕ} (hk_hi : k + 2 ≤ 2 * n)
    {i : Fin (2 * n)} (hik : i.val ≠ k) (hilast : i.val ≠ 2 * n - 1) :
    singleFlipConjugator k hk_hi i = flipPerm (2 * n) k i := by
  rw [singleFlipConjugator, Equiv.Perm.mul_apply]
  apply Equiv.swap_apply_of_ne_of_ne <;> intro heq <;> have hval := congrArg Fin.val heq <;>
    by_cases hlt : i.val < k
  · rw [flipPerm_apply_of_lt hlt] at hval; dsimp at hval; omega
  · rw [flipPerm_apply_of_le (not_lt.mp hlt)] at hval; dsimp at hval; omega
  · rw [flipPerm_apply_of_lt hlt] at hval; dsimp at hval; omega
  · rw [flipPerm_apply_of_le (not_lt.mp hlt)] at hval; dsimp at hval; omega

private theorem singleFlipConjugator_involutive {n : ℕ} {k : ℕ} (hk_hi : k + 2 ≤ 2 * n) :
    Function.Involutive (singleFlipConjugator k hk_hi) := by
  intro i
  by_cases hik : i.val = k
  · have hik' : i = ⟨k, by omega⟩ := Fin.ext hik
    rw [hik', singleFlipConjugator_apply_k, singleFlipConjugator_apply_k]
  · by_cases hilast : i.val = 2 * n - 1
    · have hilast' : i = ⟨2 * n - 1, by omega⟩ := Fin.ext hilast
      rw [hilast', singleFlipConjugator_apply_last, singleFlipConjugator_apply_last]
    · rw [singleFlipConjugator_apply_of_interior hk_hi hik hilast]
      have hfk : (flipPerm (2 * n) k i).val ≠ k := by
        by_cases hlt : i.val < k
        · rw [flipPerm_apply_of_lt hlt]; omega
        · rw [flipPerm_apply_of_le (not_lt.mp hlt)]; dsimp; omega
      have hflast : (flipPerm (2 * n) k i).val ≠ 2 * n - 1 := by
        by_cases hlt : i.val < k
        · rw [flipPerm_apply_of_lt hlt]; omega
        · rw [flipPerm_apply_of_le (not_lt.mp hlt)]; dsimp; omega
      rw [singleFlipConjugator_apply_of_interior hk_hi hfk hflast, flipPerm_apply_apply]

private theorem singleFlipConjugator_symm {n : ℕ} {k : ℕ} (hk_hi : k + 2 ≤ 2 * n) :
    (singleFlipConjugator k hk_hi).symm = singleFlipConjugator k hk_hi := by
  apply Equiv.ext; intro i; rw [Equiv.symm_apply_eq, singleFlipConjugator_involutive hk_hi i]

/-- The chord matching obtained by performing a single flip along the adjacent interlacing chords
`(0, k)` and `(k - 1, 2 * n - 1)` of `M`. It preserves the two chords `(0, k)` and
`(k - 1, 2 * n - 1)` and conjugates all remaining chords by `flipPerm (2 * n) k`. -/
def singleFlipMatching {n : ℕ} (M : PerfectMatching (Fin (2 * n))) (k : ℕ)
    (h : HasAdjacentInterlacingChords M k) : PerfectMatching (Fin (2 * n)) :=
  PerfectMatching.congr (singleFlipConjugator k h.k_add_two_le) M

/-- Under `singleFlipMatching`, vertex `0` is matched to `k`. -/
theorem singleFlipMatching_val_zero {n : ℕ} (M : PerfectMatching (Fin (2 * n))) (k : ℕ)
    (h : HasAdjacentInterlacingChords M k) :
    (singleFlipMatching M k h).val ⟨0, by have := h.k_add_two_le; omega⟩ =
      ⟨k, by have := h.k_add_two_le; omega⟩ := by
  rw [singleFlipMatching, PerfectMatching.congr_val_apply, singleFlipConjugator_symm,
    singleFlipConjugator_apply_zero h.two_le_k h.k_add_two_le, h.partner_zero,
    singleFlipConjugator_apply_k]

/-- Under `singleFlipMatching`, vertex `k` is matched to `0`. -/
theorem singleFlipMatching_val_k {n : ℕ} (M : PerfectMatching (Fin (2 * n))) (k : ℕ)
    (h : HasAdjacentInterlacingChords M k) :
    (singleFlipMatching M k h).val ⟨k, by have := h.k_add_two_le; omega⟩ =
      ⟨0, by have := h.k_add_two_le; omega⟩ := by
  rw [singleFlipMatching, PerfectMatching.congr_val_apply, singleFlipConjugator_symm,
    singleFlipConjugator_apply_k, h.partner_k,
    singleFlipConjugator_apply_zero h.two_le_k h.k_add_two_le]

/-- Under `singleFlipMatching`, vertex `k - 1` is matched to `2 * n - 1`. -/
theorem singleFlipMatching_val_k_sub_one {n : ℕ} (M : PerfectMatching (Fin (2 * n))) (k : ℕ)
    (h : HasAdjacentInterlacingChords M k) :
    (singleFlipMatching M k h).val ⟨k - 1, by have := h.k_add_two_le; omega⟩ =
      ⟨2 * n - 1, by have := h.k_add_two_le; omega⟩ := by
  rw [singleFlipMatching, PerfectMatching.congr_val_apply, singleFlipConjugator_symm,
    singleFlipConjugator_apply_k_sub_one h.two_le_k h.k_add_two_le, h.partner_k_sub_one,
    singleFlipConjugator_apply_last]

/-- Under `singleFlipMatching`, vertex `2 * n - 1` is matched to `k - 1`. -/
theorem singleFlipMatching_val_last {n : ℕ} (M : PerfectMatching (Fin (2 * n))) (k : ℕ)
    (h : HasAdjacentInterlacingChords M k) :
    (singleFlipMatching M k h).val ⟨2 * n - 1, by have := h.k_add_two_le; omega⟩ =
      ⟨k - 1, by have := h.k_add_two_le; omega⟩ := by
  rw [singleFlipMatching, PerfectMatching.congr_val_apply, singleFlipConjugator_symm,
    singleFlipConjugator_apply_last, h.partner_last,
    singleFlipConjugator_apply_k_sub_one h.two_le_k h.k_add_two_le]

/-- On interior vertices outside `{0, k - 1, k, 2 * n - 1}`, `singleFlipMatching` acts by
conjugating `M` with `flipPerm (2 * n) k`. -/
theorem singleFlipMatching_val_of_mem_interior {n : ℕ} (M : PerfectMatching (Fin (2 * n))) (k : ℕ)
    (h : HasAdjacentInterlacingChords M k) {i : Fin (2 * n)}
    (hi0 : i.val ≠ 0) (hik1 : i.val ≠ k - 1) (hik : i.val ≠ k) (hilast : i.val ≠ 2 * n - 1) :
    (singleFlipMatching M k h).val i = flipPerm (2 * n) k (M.val (flipPerm (2 * n) k i)) := by
  have hk_lo := h.two_le_k; have hk_hi := h.k_add_two_le
  rw [singleFlipMatching, PerfectMatching.congr_val_apply, singleFlipConjugator_symm,
    singleFlipConjugator_apply_of_interior hk_hi hik hilast]
  apply singleFlipConjugator_apply_of_interior hk_hi
  · intro heq
    have hne : flipPerm (2 * n) k i ≠ ⟨0, by omega⟩ := fun h2 ↦ hi0 <| by
      have h3 : i = ⟨0, by omega⟩ := by
        calc i = flipPerm (2 * n) k (flipPerm (2 * n) k i) := (flipPerm_apply_apply _ _ _).symm
          _ = flipPerm (2 * n) k ⟨0, by omega⟩ := congrArg (flipPerm (2 * n) k) h2
          _ = ⟨0, by omega⟩ := flipPerm_apply_of_lt (by dsimp; omega)
      exact congrArg Fin.val h3
    exact partner_ne_of_ne_partner M (h.partner_k (by omega)) hne (Fin.ext heq)
  · intro heq
    have hne : flipPerm (2 * n) k i ≠ ⟨k - 1, by omega⟩ := fun h2 ↦ hik1 <| by
      have h3 : i = ⟨k - 1, by omega⟩ := by
        calc i = flipPerm (2 * n) k (flipPerm (2 * n) k i) := (flipPerm_apply_apply _ _ _).symm
          _ = flipPerm (2 * n) k ⟨k - 1, by omega⟩ := congrArg (flipPerm (2 * n) k) h2
          _ = ⟨k - 1, by omega⟩ := flipPerm_apply_of_lt (by dsimp; omega)
      exact congrArg Fin.val h3
    exact partner_ne_of_ne_partner M (h.partner_last (by omega)) hne (Fin.ext heq)

/-- `singleFlipMatching M k h` again satisfies `HasAdjacentInterlacingChords` at cut `k`. -/
theorem hasAdjacentInterlacingChords_singleFlipMatching {n : ℕ}
    (M : PerfectMatching (Fin (2 * n))) (k : ℕ) (h : HasAdjacentInterlacingChords M k) :
    HasAdjacentInterlacingChords (singleFlipMatching M k h) k :=
  HasAdjacentInterlacingChords.mk h.two_le_k h.k_add_two_le
    (singleFlipMatching_val_zero M k h) (singleFlipMatching_val_k_sub_one M k h)

/-- Applying `singleFlipMatching` twice recovers `M`. -/
theorem singleFlipMatching_singleFlipMatching {n : ℕ} (M : PerfectMatching (Fin (2 * n))) (k : ℕ)
    (h : HasAdjacentInterlacingChords M k) :
    singleFlipMatching (singleFlipMatching M k h) k
      (hasAdjacentInterlacingChords_singleFlipMatching M k h) = M := by
  dsimp only [singleFlipMatching]
  rw [PerfectMatching.congr_trans]
  have hid : (singleFlipConjugator k h.k_add_two_le).trans
      (singleFlipConjugator k h.k_add_two_le) = Equiv.refl _ := by
    apply Equiv.ext; intro i; simp [singleFlipConjugator_involutive h.k_add_two_le i]
  rw [hid, PerfectMatching.congr_refl]

end SingleFlipMatching

section CrossingRotationFormula

/-- Distinct visit positions yield distinct half-edges under `visitHalfEdgeEquiv`. -/
theorem visitHalfEdge_ne_of_fst {n : ℕ} {i j : Fin (2 * n)} {b₁ b₂ : Bool}
    (h : i.val ≠ j.val) : visitHalfEdgeEquiv n (i, b₁) ≠ visitHalfEdgeEquiv n (j, b₂) :=
  fun heq ↦ h (congrArg (fun p ↦ p.1.val) ((visitHalfEdgeEquiv n).injective heq))

/-- Distinct outgoing flags yield distinct half-edges under `visitHalfEdgeEquiv`. -/
theorem visitHalfEdge_ne_of_snd {n : ℕ} {i j : Fin (2 * n)} {b₁ b₂ : Bool}
    (h : b₁ ≠ b₂) : visitHalfEdgeEquiv n (i, b₁) ≠ visitHalfEdgeEquiv n (j, b₂) :=
  fun heq ↦ h (congrArg Prod.snd ((visitHalfEdgeEquiv n).injective heq))

private theorem crossingVisit_toBasedOrientedGaussCode {n : ℕ}
    (M : PerfectMatching (Fin (2 * n))) (sign : Fin n → ℤˣ) (c : Fin n) (s : Fin 4) :
    (toBasedOrientedGaussCode M sign).crossingVisit c s =
      if s = 0 ∨ s = 2 then firstVisit M c else secondVisit M c := by
  set D := toBasedOrientedGaussCode M sign
  apply D.visitDataEquiv.injective
  apply Prod.ext
  · simp only [BasedOrientedGaussCode.visitDataEquiv_apply,
      BasedOrientedGaussCode.visit_crossingVisit]
    split_ifs
    · exact (toBasedOrientedGaussCode_visit_firstVisit M sign c).symm
    · rw [toBasedOrientedGaussCode_visit, secondVisit_apply, chordRank_partner,
        chordRank_firstVisit]
  · simp only [BasedOrientedGaussCode.visitDataEquiv_apply,
      BasedOrientedGaussCode.over_crossingVisit]
    split_ifs with hs
    · have hlt : firstVisit M c < M.val (firstVisit M c) := firstVisit_lt_secondVisit M c
      rw [show D.over = canonicalOver M from toBasedOrientedGaussCode_over M sign]
      simp [hs, canonicalOver_apply, hlt]
    · have hlt : firstVisit M c < M.val (firstVisit M c) := firstVisit_lt_secondVisit M c
      rw [show D.over = canonicalOver M from toBasedOrientedGaussCode_over M sign]
      have hfalse : canonicalOver M (secondVisit M c) = false := by
        rw [secondVisit_apply, canonicalOver_partner, canonicalOver_apply,
          decide_eq_true hlt, Bool.not_true]
      simp [hs, hfalse]

/-- Explicit half-edge action of `crossingRotation` on `toBasedOrientedGaussCode M sign`. -/
theorem crossingRotation_toBasedOrientedGaussCode {n : ℕ}
    (M : PerfectMatching (Fin (2 * n))) (sign : Fin n → ℤˣ)
    (i : Fin (2 * n)) (b : Bool) :
    (toBasedOrientedGaussCode M sign).toOrientedPDCode.toPDCode.crossingRotation
        (visitHalfEdgeEquiv n (i, b)) =
      visitHalfEdgeEquiv n
        (M.val i, xor b (decide (i < M.val i) != decide (sign (chordRank M i) = 1))) := by
  set D := toBasedOrientedGaussCode M sign
  set c := chordRank M i
  set u := firstVisit M c
  set v := secondVisit M c
  have hslot : ∀ s : Fin 4,
      D.toOrientedPDCode.toPDCode.crossingRotation
        (visitHalfEdgeEquiv n (D.crossingVisit c s, D.crossingOutgoing c s)) =
      visitHalfEdgeEquiv n (D.crossingVisit c (s + 1), D.crossingOutgoing c (s + 1)) := by
    intro s
    have h1 : visitHalfEdgeEquiv n (D.crossingVisit c s, D.crossingOutgoing c s) =
        D.toOrientedPDCode.toPDCode.halfEdge (PDCode.crossingSlotEquiv n (c, s)) :=
      (D.toOrientedPDCode_crossing c s).symm
    have h2 : D.toOrientedPDCode.toPDCode.crossing c (s + 1) =
        visitHalfEdgeEquiv n (D.crossingVisit c (s + 1), D.crossingOutgoing c (s + 1)) := by
      rw [PDCode.crossing_apply, D.toOrientedPDCode_crossing]
    rw [h1, PDCode.crossingRotation_crossing, h2]
  have huv : u < v := firstVisit_lt_secondVisit M c
  have hu_partner : M.val u = v := rfl
  have hv_partner : M.val v = u := M.apply_apply u
  have hmin : u = min i (M.val i) := firstVisit_chordRank M i
  have hsign_val : D.sign c = sign c := congrFun (toBasedOrientedGaussCode_sign M sign) c
  rcases lt_or_gt_of_ne (M.apply_ne i).symm with hilt | higt
  · have hi : i = u := by rw [hmin, min_eq_left hilt.le]
    rw [hi, hu_partner]
    rcases Int.units_eq_one_or (sign c) with hs | hs
    · cases b
      · simpa [D, u, v, crossingVisit_toBasedOrientedGaussCode,
          BasedOrientedGaussCode.crossingOutgoing_def, hsign_val, hs, huv] using hslot 0
      · simpa [D, u, v, crossingVisit_toBasedOrientedGaussCode,
          BasedOrientedGaussCode.crossingOutgoing_def, hsign_val, hs, huv] using hslot 2
    · have hsne : sign c ≠ 1 := by rw [hs]; decide
      cases b
      · simpa [D, u, v, crossingVisit_toBasedOrientedGaussCode,
          BasedOrientedGaussCode.crossingOutgoing_def, hsign_val, hsne, huv] using hslot 0
      · simpa [D, u, v, crossingVisit_toBasedOrientedGaussCode,
          BasedOrientedGaussCode.crossingOutgoing_def, hsign_val, hsne, huv] using hslot 2
  · have hi : i = v := by
      have hm : u = M.val i := by rw [hmin, min_eq_right higt.le]
      rw [← hu_partner, hm, M.apply_apply]
    rw [hi, hv_partner]
    have hnotlt : ¬ (v < u) := not_lt.mpr huv.le
    rcases Int.units_eq_one_or (sign c) with hs | hs
    · cases b
      · simpa [D, u, v, crossingVisit_toBasedOrientedGaussCode,
          BasedOrientedGaussCode.crossingOutgoing_def, hsign_val, hs, hnotlt] using hslot 1
      · simpa [D, u, v, crossingVisit_toBasedOrientedGaussCode,
          BasedOrientedGaussCode.crossingOutgoing_def, hsign_val, hs, hnotlt] using hslot 3
    · have hsne : sign c ≠ 1 := by rw [hs]; decide
      cases b
      · simpa [D, u, v, crossingVisit_toBasedOrientedGaussCode,
          BasedOrientedGaussCode.crossingOutgoing_def, hsign_val, hsne, hnotlt] using hslot 3
      · simpa [D, u, v, crossingVisit_toBasedOrientedGaussCode,
          BasedOrientedGaussCode.crossingOutgoing_def, hsign_val, hsne, hnotlt] using hslot 1

/-- Applying `crossingRotation ^ 2` flips the outgoing flag at every visit. -/
theorem crossingRotation_sq_toBasedOrientedGaussCode {n : ℕ}
    (M : PerfectMatching (Fin (2 * n))) (sign : Fin n → ℤˣ)
    (i : Fin (2 * n)) (b : Bool) :
    ((toBasedOrientedGaussCode M sign).toOrientedPDCode.toPDCode.crossingRotation ^ 2)
        (visitHalfEdgeEquiv n (i, b)) = visitHalfEdgeEquiv n (i, !b) := by
  rw [sq, Equiv.Perm.mul_apply, crossingRotation_toBasedOrientedGaussCode,
    crossingRotation_toBasedOrientedGaussCode, M.apply_apply, chordRank_partner]
  congr 2
  rcases lt_or_gt_of_ne (M.apply_ne i).symm with h | h
  · have h' : ¬ (M.val i < i) := not_lt.mpr h.le
    cases b <;> cases decide (sign (chordRank M i) = 1) <;> simp [h, h']
  · have h' : ¬ (i < M.val i) := not_lt.mpr h.le
    cases b <;> cases decide (sign (chordRank M i) = 1) <;> simp [h, h']

private theorem crossingRotation_toBasedOrientedGaussCode_neg {n : ℕ}
    (M : PerfectMatching (Fin (2 * n))) (sign : Fin n → ℤˣ) :
    (toBasedOrientedGaussCode M (-sign)).toOrientedPDCode.toPDCode.crossingRotation =
      (toBasedOrientedGaussCode M sign).toOrientedPDCode.toPDCode.crossingRotation⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  apply Equiv.ext; intro x
  obtain ⟨⟨i, b⟩, rfl⟩ := (visitHalfEdgeEquiv n).surjective x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
    crossingRotation_toBasedOrientedGaussCode, crossingRotation_toBasedOrientedGaussCode,
    M.apply_apply, chordRank_partner]
  congr 2
  have hneg : decide ((-sign) (chordRank M i) = 1) = !decide (sign (chordRank M i) = 1) := by
    rcases Int.units_eq_one_or (sign (chordRank M i)) with h | h <;> simp [h]
  rw [hneg]
  rcases lt_or_gt_of_ne (M.apply_ne i).symm with h | h
  · have h' : ¬ (M.val i < i) := not_lt.mpr h.le
    cases b <;> cases decide (sign (chordRank M i) = 1) <;> simp [h, h']
  · have h' : ¬ (i < M.val i) := not_lt.mpr h.le
    cases b <;> cases decide (sign (chordRank M i) = 1) <;> simp [h, h']

/-- Global sign negation preserves planarity of `toBasedOrientedGaussCode M sign`. -/
theorem isPlanar_toBasedOrientedGaussCode_neg {n : ℕ} (hn : n ≠ 0)
    (M : PerfectMatching (Fin (2 * n))) (sign : Fin n → ℤˣ) :
    (toBasedOrientedGaussCode M (-sign)).toOrientedPDCode.toPDCode.IsPlanar ↔
      (toBasedOrientedGaussCode M sign).toOrientedPDCode.toPDCode.IsPlanar := by
  rw [isPlanar_toOrientedPDCode_iff_faceCount hn, isPlanar_toOrientedPDCode_iff_faceCount hn]
  set P := (toBasedOrientedGaussCode M sign).toOrientedPDCode.toPDCode
  set P' := (toBasedOrientedGaussCode M (-sign)).toOrientedPDCode.toPDCode
  have hedge : P'.edgePair.val = P.edgePair.val := by
    apply Equiv.ext; intro x; obtain ⟨⟨i, b⟩, rfl⟩ := (visitHalfEdgeEquiv n).surjective x
    simp [P, P', BasedOrientedGaussCode.toOrientedPDCode_edgePair_visitHalfEdge]
  have hface_inv : P'.facePerm⁻¹ = P.crossingRotation * P.edgePair.val := by
    rw [PDCode.facePerm_def, mul_inv_rev, crossingRotation_toBasedOrientedGaussCode_neg, inv_inv,
      hedge]
    congr 1; apply Equiv.ext; intro x
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, P.edgePair.apply_apply]
  have hcnt : P'.faceCount = P.faceCount := by
    rw [PDCode.faceCount_def, ← Equiv.Perm.orbitCount_inv, hface_inv,
      ← PDCode.faceCount_eq_orbitCount_crossingRotation_mul_edgePair]
  rw [hcnt]

end CrossingRotationFormula

end Papers.arxiv_2407_09144
