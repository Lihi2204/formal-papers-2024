module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliette Favereau, Mathieu Hoyrup, "Local
   generation of tilings: the even bicolor Wang tilesets", arXiv:2411.08939,
   https://arxiv.org/abs/2411.08939. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08939.ObstructionsL0
public import Papers.arxiv_2411_08939.Symmetry

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ramifications in the Eight Wire and Corner Even Bicolor Tilesets

This module formalizes the ramification constructions from Sections 3.2–3.4 of Juliette Favereau
and Mathieu Hoyrup, *Local generation of tilings: the even bicolor Wang tilesets*
(`arXiv:2411.08939v1`), proving that the eight representative even bicolor Wang tilesets
`sec3T1`..`sec3T8` (and all intermediate tilesets in the two inclusion intervals
`sec3T4 ⊆ S ⊆ sec3T7` and `sec3T1 ⊆ S ⊆ sec3T8`) induce ramified `ℤ^2`-subshifts and hence fail
strong irreducibility, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08939.sec3T1`..`Papers.arxiv_2411_08939.sec3T8`, `sec3Tilesets`: the eight
  even bicolor Wang tilesets studied via ramifications, together with their canonical minimal
  `SymGroup`-orbit bitmasks (`43, 107, 47, 31, 235, 111, 126, 239`) and subset inclusions.
* `Papers.arxiv_2411_08939.isRamified_wangSubshift_of_sec3T4_subset_sec3T7`: every tileset `S`
  satisfying `sec3T4 ⊆ S ⊆ sec3T7` induces a ramified Wang subshift.
* `Papers.arxiv_2411_08939.isRamified_wangSubshift_of_sec3T1_subset_sec3T8`: every tileset `S`
  satisfying `sec3T1 ⊆ S ⊆ sec3T8` induces a ramified Wang subshift.
* `Papers.arxiv_2411_08939.isRamified_sec3T1`..`Papers.arxiv_2411_08939.isRamified_sec3T8` and
  `not_isStronglyIrreducible_sec3T1`..`not_isStronglyIrreducible_sec3T8`: ramification and failure
  of strong irreducibility for all eight tilesets.

## Source correspondence

* `arXiv:2411.08939v1` (`content2.tex`, Sections 3.2–3.4, lines 178–224 and 257–294):
  - Lines 181–193: definition of the eight tilesets `T_1`..`T_8` (`sec3T1`..`sec3T8`).
  - Section 3.3, lines 200–224: lower-triangle forcing in `T_7` and ramification for
    `T_4 ⊆ S ⊆ T_7` (`isRamified_wangSubshift_of_sec3T4_subset_sec3T7`).
  - Section 3.4, lines 257–294: lower-triangle forcing in `T_8` and ramification for
    `T_1 ⊆ S ⊆ T_8` (`isRamified_wangSubshift_of_sec3T1_subset_sec3T8`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_08939

open Set SymbolicDynamics.FullShift

/-! ### The eight wire and corner even bicolor Wang tilesets -/

/-- Even bicolor Wang tileset `{t0000, t1100, t0011, t1010}` (canonical orbit bitmask `43`). -/
@[expose] def sec3T1 : Finset BicolorTile := {t0000, t1100, t0011, t1010}

/-- Even bicolor Wang tileset `{t0000, t1100, t0011, t1010, t0101}` (canonical orbit bitmask
`107`). -/
@[expose] def sec3T2 : Finset BicolorTile := {t0000, t1100, t0011, t1010, t0101}

/-- Even bicolor Wang tileset `{t0000, t1100, t0110, t0011, t1010}` (canonical orbit bitmask
`47`). -/
@[expose] def sec3T3 : Finset BicolorTile := {t0000, t1100, t0110, t0011, t1010}

/-- Even bicolor Wang tileset `{t0000, t1100, t0110, t0011, t1001}` consisting of the white tile
and all four corners (canonical orbit bitmask `31`). -/
@[expose] def sec3T4 : Finset BicolorTile := {t0000, t1100, t0110, t0011, t1001}

/-- Even bicolor Wang tileset `{t0000, t1100, t0011, t1010, t0101, t1111}` (canonical orbit bitmask
`235`). -/
@[expose] def sec3T5 : Finset BicolorTile := {t0000, t1100, t0011, t1010, t0101, t1111}

/-- Even bicolor Wang tileset `{t0000, t1100, t0110, t0011, t1010, t0101}` (canonical orbit bitmask
`111`). -/
@[expose] def sec3T6 : Finset BicolorTile := {t0000, t1100, t0110, t0011, t1010, t0101}

/-- Even bicolor Wang tileset `{t0000, t1100, t0110, t0011, t1001, t1111}` consisting of the white
tile, all four corners, and the black tile (bitmask `159`, canonical orbit bitmask `126`). -/
@[expose] def sec3T7 : Finset BicolorTile := {t0000, t1100, t0110, t0011, t1001, t1111}

/-- Even bicolor Wang tileset `{t0000, t1100, t0110, t0011, t1010, t0101, t1111}` (canonical orbit
bitmask `239`). -/
@[expose] def sec3T8 : Finset BicolorTile := {t0000, t1100, t0110, t0011, t1010, t0101, t1111}

/-- List of the eight wire and corner even bicolor Wang tilesets. -/
@[expose] def sec3Tilesets : List (Finset BicolorTile) :=
  [sec3T1, sec3T2, sec3T3, sec3T4, sec3T5, sec3T6, sec3T7, sec3T8]

/-- Canonical minimal `SymGroup`-orbit representative of `sec3T1` is `43`. -/
theorem minOrbitMask8_sec3T1 : minOrbitMask8 (tilesetToMask sec3T1) = 43 := by decide

/-- Canonical minimal `SymGroup`-orbit representative of `sec3T2` is `107`. -/
theorem minOrbitMask8_sec3T2 : minOrbitMask8 (tilesetToMask sec3T2) = 107 := by decide

/-- Canonical minimal `SymGroup`-orbit representative of `sec3T3` is `47`. -/
theorem minOrbitMask8_sec3T3 : minOrbitMask8 (tilesetToMask sec3T3) = 47 := by decide

/-- Canonical minimal `SymGroup`-orbit representative of `sec3T4` is `31`. -/
theorem minOrbitMask8_sec3T4 : minOrbitMask8 (tilesetToMask sec3T4) = 31 := by decide

/-- Canonical minimal `SymGroup`-orbit representative of `sec3T5` is `235`. -/
theorem minOrbitMask8_sec3T5 : minOrbitMask8 (tilesetToMask sec3T5) = 235 := by decide

/-- Canonical minimal `SymGroup`-orbit representative of `sec3T6` is `111`. -/
theorem minOrbitMask8_sec3T6 : minOrbitMask8 (tilesetToMask sec3T6) = 111 := by decide

/-- Bitmask of `sec3T7` is `159`, and its canonical minimal `SymGroup`-orbit representative is
`126`. -/
theorem minOrbitMask8_sec3T7 :
    tilesetToMask sec3T7 = 159 ∧ minOrbitMask8 (tilesetToMask sec3T7) = 126 := by decide

/-- Canonical minimal `SymGroup`-orbit representative of `sec3T8` is `239`. -/
theorem minOrbitMask8_sec3T8 : minOrbitMask8 (tilesetToMask sec3T8) = 239 := by decide

/-- Inclusion `sec3T4 ⊆ sec3T7`. -/
theorem sec3T4_subset_sec3T7 : sec3T4 ⊆ sec3T7 := by decide

/-- Inclusion `sec3T1 ⊆ sec3T2`. -/
theorem sec3T1_subset_sec3T2 : sec3T1 ⊆ sec3T2 := by decide

/-- Inclusion `sec3T1 ⊆ sec3T3`. -/
theorem sec3T1_subset_sec3T3 : sec3T1 ⊆ sec3T3 := by decide

/-- Inclusion `sec3T1 ⊆ sec3T5`. -/
theorem sec3T1_subset_sec3T5 : sec3T1 ⊆ sec3T5 := by decide

/-- Inclusion `sec3T1 ⊆ sec3T6`. -/
theorem sec3T1_subset_sec3T6 : sec3T1 ⊆ sec3T6 := by decide

/-- Inclusion `sec3T1 ⊆ sec3T8`. -/
theorem sec3T1_subset_sec3T8 : sec3T1 ⊆ sec3T8 := by decide

/-- Inclusion `sec3T2 ⊆ sec3T5`. -/
theorem sec3T2_subset_sec3T5 : sec3T2 ⊆ sec3T5 := by decide

/-- Inclusion `sec3T2 ⊆ sec3T6`. -/
theorem sec3T2_subset_sec3T6 : sec3T2 ⊆ sec3T6 := by decide

/-- Inclusion `sec3T2 ⊆ sec3T8`. -/
theorem sec3T2_subset_sec3T8 : sec3T2 ⊆ sec3T8 := by decide

/-- Inclusion `sec3T3 ⊆ sec3T8`. -/
theorem sec3T3_subset_sec3T8 : sec3T3 ⊆ sec3T8 := by decide

/-- Inclusion `sec3T5 ⊆ sec3T8`. -/
theorem sec3T5_subset_sec3T8 : sec3T5 ⊆ sec3T8 := by decide

/-- Inclusion `sec3T6 ⊆ sec3T8`. -/
theorem sec3T6_subset_sec3T8 : sec3T6 ⊆ sec3T8 := by decide

/-! ### Vertex-potential helper for locally matching even configurations -/

/-- Even bicolor Wang configuration induced by a Boolean vertex potential `b : Zd 2 → Bool`, where
each unit-square edge receives the exclusive-or of its two endpoints. -/
private def vertexTile (b : Zd 2 → Bool) (p : Zd 2) : BicolorTile :=
  ⟨b p != b (p + vec2 0 1),
   b (p + vec2 0 1) != b (p + vec2 1 1),
   b (p + vec2 1 0) != b (p + vec2 1 1),
   b p != b (p + vec2 1 0)⟩

private theorem vertexTile_mem_wangSubshift {T : Set BicolorTile} {b : Zd 2 → Bool}
    (hT : ∀ p : Zd 2, vertexTile b p ∈ T) : vertexTile b ∈ wangSubshift T := by
  refine ⟨hT, fun p ↦ ?_, fun p ↦ ?_⟩
  · have h1 : (p + vec2 1 0) + vec2 0 1 = p + vec2 1 1 := by
      rw [add_assoc, ← vec2_add]; rfl
    change (b (p + vec2 1 0) != b (p + vec2 1 1)) =
      (b (p + vec2 1 0) != b ((p + vec2 1 0) + vec2 0 1))
    rw [h1]
  · have h1 : (p + vec2 0 1) + vec2 1 0 = p + vec2 1 1 := by
      rw [add_assoc, ← vec2_add]; rfl
    change (b (p + vec2 0 1) != b (p + vec2 1 1)) =
      (b (p + vec2 0 1) != b ((p + vec2 0 1) + vec2 1 0))
    rw [h1]

/-! ### First case: all four corners (`sec3T4 ⊆ S ⊆ sec3T7`) -/

private theorem sec3T7_eq_t1001_of_left_top {t : BicolorTile} (ht : t ∈ sec3T7)
    (hl : t.left = true) (htop : t.top = false) : t = t1001 := by
  rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> revert ht hl htop <;> decide

private theorem sec3T7_eq_t0110_of_left_top {t : BicolorTile} (ht : t ∈ sec3T7)
    (hl : t.left = false) (htop : t.top = true) : t = t0110 := by
  rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> revert ht hl htop <;> decide

/-- Lower-triangle forcing in `sec3T7`: filling the main diagonal `{(k, k) | 0 ≤ k ≤ R}` with
`t1001` forces `t1001` and `t0110` in a checkerboard pattern across the entire lower triangle
`0 ≤ j ≤ i ≤ R`. -/
private theorem sec3T7_lower_triangle_forcing {y : Zd 2 → BicolorTile}
    (hy : y ∈ wangSubshift (sec3T7 : Set BicolorTile)) (p₀ : Zd 2) (R : ℕ)
    (hdiag : ∀ k : ℤ, 0 ≤ k → k ≤ (R : ℤ) → y (p₀ + vec2 k k) = t1001) :
    ∀ d : ℕ, ∀ i j : ℤ, 0 ≤ j → i ≤ (R : ℤ) → i - j = (d : ℤ) →
      y (p₀ + vec2 i j) = (if d % 2 = 0 then t1001 else t0110) := by
  rcases hy with ⟨hyT, hyH, hyV⟩
  intro d
  induction d with
  | zero =>
    intro i j hj hi hij
    have hij_eq : i = j := by omega
    subst hij_eq
    simpa using hdiag i hj hi
  | succ d ih =>
    intro i j hj hi hij
    have hleft_cell : y (p₀ + vec2 (i - 1) j) = (if d % 2 = 0 then t1001 else t0110) :=
      ih (i - 1) j hj (by omega) (by omega)
    have htop_cell : y (p₀ + vec2 i (j + 1)) = (if d % 2 = 0 then t1001 else t0110) :=
      ih i (j + 1) (by omega) hi (by omega)
    have hH := hyH (p₀ + vec2 (i - 1) j)
    have hH_pt : p₀ + vec2 (i - 1) j + vec2 1 0 = p₀ + vec2 i j := by
      rw [add_assoc, ← vec2_add]; congr 2 <;> ring
    rw [hH_pt, hleft_cell] at hH
    have hV := hyV (p₀ + vec2 i j)
    have hV_pt : p₀ + vec2 i j + vec2 0 1 = p₀ + vec2 i (j + 1) := by
      rw [add_assoc, ← vec2_add]; congr 2; ring
    rw [hV_pt, htop_cell] at hV
    have ht_mem : y (p₀ + vec2 i j) ∈ sec3T7 := Finset.mem_coe.mp (hyT (p₀ + vec2 i j))
    rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
    · have hd_succ : (d + 1) % 2 = 1 := by omega
      simp only [hd0, ↓reduceIte] at hH hV
      simp only [hd_succ, one_ne_zero, ↓reduceIte]
      exact sec3T7_eq_t0110_of_left_top ht_mem hH.symm hV
    · have hd_succ : (d + 1) % 2 = 0 := by omega
      simp only [hd1, one_ne_zero, ↓reduceIte] at hH hV
      simp only [hd_succ, ↓reduceIte]
      exact sec3T7_eq_t1001_of_left_top ht_mem hH.symm hV

private def diamRingBit (K n : ℕ) : Bool :=
  decide (n < 4 * K ∧ (n % 4 = 1 ∨ n % 4 = 2))

private theorem diamRingBit_adj (K d : ℕ) :
    diamRingBit K d = diamRingBit K (d + 1) ∨ diamRingBit K (d + 2) = diamRingBit K (d + 1) := by
  by_cases h2 : d + 2 < 4 * K
  · have h0 : d < 4 * K := by omega
    have h1 : d + 1 < 4 * K := by omega
    have hmod : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
    rcases hmod with hm | hm | hm | hm
    · right
      have hm1 : (d + 1) % 4 = 1 := by omega
      have hm2 : (d + 2) % 4 = 2 := by omega
      simp [diamRingBit, h1, h2, hm1, hm2]
    · left
      have hm1 : (d + 1) % 4 = 2 := by omega
      simp [diamRingBit, h0, h1, hm, hm1]
    · right
      have hm1 : (d + 1) % 4 = 3 := by omega
      have hm2 : (d + 2) % 4 = 0 := by omega
      simp [diamRingBit, h1, h2, hm1, hm2]
    · left
      have hm1 : (d + 1) % 4 = 0 := by omega
      simp [diamRingBit, h0, h1, hm, hm1]
  · right
    have hnot2 : ¬ d + 2 < 4 * K := h2
    by_cases h1 : d + 1 < 4 * K
    · have hm1 : (d + 1) % 4 = 3 := by omega
      simp [diamRingBit, h1, hnot2, hm1]
    · simp [diamRingBit, h1, hnot2]

private theorem corner_four_mem_sec3T4 {b00 b10 b01 b11 : Bool}
    (h : (b00 = b10 ∧ b00 = b01) ∨ (b00 = b10 ∧ b00 = b11) ∨
      (b00 = b01 ∧ b00 = b11) ∨ (b10 = b01 ∧ b10 = b11)) :
    (⟨b00 != b01, b01 != b11, b10 != b11, b00 != b10⟩ : BicolorTile) ∈ sec3T4 := by
  cases b00 <;> cases b10 <;> cases b01 <;> cases b11 <;> revert h <;> decide

private theorem three_equal_of_perm_pair {x m y b00 b10 b01 b11 : Bool}
    (hxy : x = m ∨ y = m)
    (hp : (b00 = x ∧ b10 = m ∧ b01 = m ∧ b11 = y) ∨
          (b00 = m ∧ b10 = x ∧ b01 = y ∧ b11 = m) ∨
          (b00 = m ∧ b10 = y ∧ b01 = x ∧ b11 = m) ∨
          (b00 = y ∧ b10 = m ∧ b01 = m ∧ b11 = x)) :
    (b00 = b10 ∧ b00 = b01) ∨ (b00 = b10 ∧ b00 = b11) ∨
      (b00 = b01 ∧ b00 = b11) ∨ (b10 = b01 ∧ b10 = b11) := by
  cases x <;> cases m <;> cases y <;> cases b00 <;> cases b10 <;> cases b01 <;> cases b11 <;>
    simp_all

private theorem diamSingle_mem_sec3T4 (K : ℕ) (i j : ℤ) :
    let f := fun u v : ℤ ↦ diamRingBit K (u.natAbs + v.natAbs)
    (⟨f i j != f i (j + 1), f i (j + 1) != f (i + 1) (j + 1),
      f (i + 1) j != f (i + 1) (j + 1), f i j != f (i + 1) j⟩ : BicolorTile) ∈ sec3T4 := by
  intro f
  let a₀ : ℕ := min i.natAbs (i + 1).natAbs
  let b₀ : ℕ := min j.natAbs (j + 1).natAbs
  let d : ℕ := a₀ + b₀
  refine corner_four_mem_sec3T4 (three_equal_of_perm_pair (diamRingBit_adj K d) ?_)
  by_cases hi : 0 ≤ i <;> by_cases hj : 0 ≤ j
  · left
    have hia : i.natAbs = a₀ := by dsimp [a₀]; omega
    have hi1 : (i + 1).natAbs = a₀ + 1 := by dsimp [a₀]; omega
    have hjb : j.natAbs = b₀ := by dsimp [b₀]; omega
    have hj1 : (j + 1).natAbs = b₀ + 1 := by dsimp [b₀]; omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [f, d] <;> congr 1 <;> omega
  · right; right; left
    have hia : i.natAbs = a₀ := by dsimp [a₀]; omega
    have hi1 : (i + 1).natAbs = a₀ + 1 := by dsimp [a₀]; omega
    have hjb : j.natAbs = b₀ + 1 := by dsimp [b₀]; omega
    have hj1 : (j + 1).natAbs = b₀ := by dsimp [b₀]; omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [f, d] <;> congr 1 <;> omega
  · right; left
    have hia : i.natAbs = a₀ + 1 := by dsimp [a₀]; omega
    have hi1 : (i + 1).natAbs = a₀ := by dsimp [a₀]; omega
    have hjb : j.natAbs = b₀ := by dsimp [b₀]; omega
    have hj1 : (j + 1).natAbs = b₀ + 1 := by dsimp [b₀]; omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [f, d] <;> congr 1 <;> omega
  · right; right; right
    have hia : i.natAbs = a₀ + 1 := by dsimp [a₀]; omega
    have hi1 : (i + 1).natAbs = a₀ := by dsimp [a₀]; omega
    have hjb : j.natAbs = b₀ + 1 := by dsimp [b₀]; omega
    have hj1 : (j + 1).natAbs = b₀ := by dsimp [b₀]; omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [f, d] <;> congr 1 <;> omega

private def case1Vec (r : ℕ) : Zd 2 := vec2 (10 * (r : ℤ) + 20) 1

private def case1Pot (r : ℕ) (p : Zd 2) : Bool :=
  let N : ℤ := 10 * (r : ℤ) + 20
  let R : ℤ := 2 * (r : ℤ) + 2
  let half : ℤ := 5 * (r : ℤ) + 10
  let lam : ℤ := (p 0 + R + half) / N
  let dx : ℤ := p 0 + R - lam * N
  let dy : ℤ := p 1 - lam
  diamRingBit (r + 2) (dx.natAbs + dy.natAbs)

private theorem case1Config_mem_sec3T4 (r : ℕ) :
    vertexTile (case1Pot r) ∈ wangSubshift (sec3T4 : Set BicolorTile) := by
  refine vertexTile_mem_wangSubshift fun p ↦ Finset.mem_coe.mpr ?_
  let N : ℤ := 10 * (r : ℤ) + 20
  let R : ℤ := 2 * (r : ℤ) + 2
  let half : ℤ := 5 * (r : ℤ) + 10
  let K : ℕ := r + 2
  let lam : ℤ := (p 0 + R + half) / N
  let dx : ℤ := p 0 + R - lam * N
  let dy : ℤ := p 1 - lam
  have hN_pos : 0 < N := by dsimp [N]; omega
  have hmod_eq : (p 0 + R + half) % N = dx + half := by
    have hdiv := Int.mul_ediv_add_emod (p 0 + R + half) N
    dsimp [lam, dx] at hdiv ⊢
    linarith
  have hmod_nonneg : 0 ≤ (p 0 + R + half) % N := Int.emod_nonneg _ (by omega)
  have hmod_lt : (p 0 + R + half) % N < N := Int.emod_lt_of_pos _ hN_pos
  have hdx_lo : -half ≤ dx := by linarith
  have hdx_hi : dx < N - half := by linarith
  by_cases hsmall : dx ≤ 4 * (K : ℤ)
  · have hlam1 : ((p 0 + 1) + R + half) / N = lam := by
      have hdecomp : (p 0 + 1) + R + half = (dx + half + 1) + lam * N := by
        dsimp [dx]; ring
      rw [hdecomp, Int.add_mul_ediv_right _ _ (by omega)]
      have hdiv0 : (dx + half + 1) / N = 0 :=
        Int.ediv_eq_zero_of_lt (by linarith) (by dsimp [K, N, half] at hsmall ⊢; omega)
      omega
    have hp00 : case1Pot r p = diamRingBit K (dx.natAbs + dy.natAbs) := rfl
    have hp01 : case1Pot r (p + vec2 0 1) = diamRingBit K (dx.natAbs + (dy + 1).natAbs) := by
      dsimp only [case1Pot]
      have h0 : (p + vec2 0 1) 0 = p 0 := by simp
      have h1 : (p + vec2 0 1) 1 - lam = dy + 1 := by simp [dy]; ring
      simp only [h0]; exact congrArg (fun z : ℤ ↦ diamRingBit K (dx.natAbs + z.natAbs)) h1
    have hp10 : case1Pot r (p + vec2 1 0) = diamRingBit K ((dx + 1).natAbs + dy.natAbs) := by
      dsimp only [case1Pot]
      have h0 : (p + vec2 1 0) 0 = p 0 + 1 := by simp
      have h1 : (p + vec2 1 0) 1 = p 1 := by simp
      simp only [h0, h1]
      change diamRingBit K (((p 0 + 1 + R) - ((p 0 + 1 + R + half) / N) * N).natAbs +
        (p 1 - (p 0 + 1 + R + half) / N).natAbs) = diamRingBit K ((dx + 1).natAbs + dy.natAbs)
      rw [hlam1]
      have hdx1 : p 0 + 1 + R - lam * N = dx + 1 := by dsimp [dx]; ring
      rw [hdx1]
    have hp11 : case1Pot r (p + vec2 1 1) =
        diamRingBit K ((dx + 1).natAbs + (dy + 1).natAbs) := by
      dsimp only [case1Pot]
      have h0 : (p + vec2 1 1) 0 = p 0 + 1 := by simp
      have h1 : (p + vec2 1 1) 1 - lam = dy + 1 := by simp [dy]; ring
      simp only [h0]
      change diamRingBit K (((p 0 + 1 + R) - ((p 0 + 1 + R + half) / N) * N).natAbs +
        ((p + vec2 1 1) 1 - (p 0 + 1 + R + half) / N).natAbs) =
        diamRingBit K ((dx + 1).natAbs + (dy + 1).natAbs)
      rw [hlam1, h1]
      have hdx1 : p 0 + 1 + R - lam * N = dx + 1 := by dsimp [dx]; ring
      rw [hdx1]
    dsimp only [vertexTile]
    rw [hp00, hp01, hp10, hp11]
    exact diamSingle_mem_sec3T4 K dx dy
  · have hfalse_at : ∀ q : Zd 2, (q 0 = p 0 ∨ q 0 = p 0 + 1) → case1Pot r q = false := by
      intro q hq
      let lam_q : ℤ := (q 0 + R + half) / N
      let dx_q : ℤ := q 0 + R - lam_q * N
      have hgt : 4 * K ≤ dx_q.natAbs + (q 1 - lam_q).natAbs := by
        rcases hq with hq0 | hq1
        · have h_eq : dx_q = dx := by dsimp [dx_q, lam_q, dx, lam]; rw [hq0]
          rw [h_eq]; dsimp [K] at hsmall ⊢; omega
        · have hmod_q : (q 0 + R + half) % N = dx_q + half := by
            have hd := Int.mul_ediv_add_emod (q 0 + R + half) N
            dsimp [lam_q, dx_q] at hd ⊢; linarith
          by_cases hwrap : dx + half + 1 < N
          · have hlam_eq : lam_q = lam := by
              dsimp [lam_q]; rw [hq1]
              have hdec : p 0 + 1 + R + half = (dx + half + 1) + lam * N := by dsimp [dx]; ring
              rw [hdec, Int.add_mul_ediv_right _ _ (by omega)]
              have hd0 : (dx + half + 1) / N = 0 := Int.ediv_eq_zero_of_lt (by linarith) hwrap
              omega
            have hdx_q : dx_q = dx + 1 := by dsimp [dx_q, dx]; rw [hq1, hlam_eq]; ring
            rw [hdx_q]; dsimp [K] at hsmall ⊢; omega
          · have hwrap_eq : dx + half + 1 = N := by linarith
            have hlam_eq : lam_q = lam + 1 := by
              dsimp [lam_q]; rw [hq1]
              have hdec : p 0 + 1 + R + half = 0 + (lam + 1) * N := by
                have : dx = N - half - 1 := by linarith
                dsimp [dx] at this; linarith
              rw [hdec, Int.add_mul_ediv_right _ _ (by omega)]; simp
            have hdx_q : dx_q = -half := by
              dsimp [dx_q]; rw [hq1, hlam_eq]
              have : p 0 + R - lam * N = dx := rfl
              linarith
            rw [hdx_q]; dsimp [half, K]; omega
      have hnot : ¬ dx_q.natAbs + (q 1 - lam_q).natAbs < 4 * K := by omega
      change diamRingBit K (dx_q.natAbs + (q 1 - lam_q).natAbs) = false
      simp [diamRingBit, hnot]
    have h00 := hfalse_at p (Or.inl rfl)
    have h01 := hfalse_at (p + vec2 0 1) (Or.inl (by simp))
    have h10 := hfalse_at (p + vec2 1 0) (Or.inr (by simp))
    have h11 := hfalse_at (p + vec2 1 1) (Or.inr (by simp))
    dsimp only [vertexTile]
    rw [h00, h01, h10, h11]
    decide

private theorem case1Pot_at_near (r : ℕ) (lam dx dy : ℤ)
    (hdx_lo : -(5 * (r : ℤ) + 10) ≤ dx) (hdx_hi : dx < 5 * (r : ℤ) + 10) :
    case1Pot r (vec2 (lam * (10 * (r : ℤ) + 20) - (2 * (r : ℤ) + 2) + dx) (lam + dy)) =
      diamRingBit (r + 2) (dx.natAbs + dy.natAbs) := by
  dsimp only [case1Pot]
  simp only [vec2_zero_idx, vec2_one_idx]
  let N : ℤ := 10 * (r : ℤ) + 20
  let R : ℤ := 2 * (r : ℤ) + 2
  let half : ℤ := 5 * (r : ℤ) + 10
  have hsum : lam * N - R + dx + R + half = (dx + half) + lam * N := by ring
  have hlam : (lam * N - R + dx + R + half) / N = lam := by
    rw [hsum, Int.add_mul_ediv_right _ _ (by dsimp [N]; omega)]
    have hd0 : (dx + half) / N = 0 :=
      Int.ediv_eq_zero_of_lt (by dsimp [half]; omega) (by dsimp [N, half]; omega)
    omega
  rw [hlam]
  have hdx_eq : lam * N - R + dx + R - lam * N = dx := by ring
  have hdy_eq : lam + dy - lam = dy := by ring
  rw [hdx_eq, hdy_eq]

private theorem case1Config_diag (r : ℕ) (lam k : ℤ) (hk0 : 0 ≤ k)
    (hkR : k ≤ 2 * (r : ℤ) + 2) :
    vertexTile (case1Pot r) (lam • case1Vec r + vec2 (-(2 * (r : ℤ) + 2) + k) k) = t1001 := by
  let N : ℤ := 10 * (r : ℤ) + 20
  let R : ℤ := 2 * (r : ℤ) + 2
  let p : Zd 2 := lam • case1Vec r + vec2 (-R + k) k
  have hp_eq : ∀ a b : ℤ, p + vec2 a b = vec2 (lam * N - R + (k + a)) (lam + (k + b)) := by
    intro a b; ext idx; fin_cases idx <;> simp [p, case1Vec, N, R] <;> ring
  have h00 : case1Pot r p = diamRingBit (r + 2) (k.natAbs + k.natAbs) := by
    have hp0 : p = p + vec2 0 0 := by simp
    rw [hp0, hp_eq 0 0, add_zero]
    exact case1Pot_at_near r lam k k (by omega) (by omega)
  have h01 : case1Pot r (p + vec2 0 1) = diamRingBit (r + 2) (k.natAbs + (k + 1).natAbs) := by
    rw [hp_eq 0 1, add_zero]
    exact case1Pot_at_near r lam k (k + 1) (by omega) (by omega)
  have h10 : case1Pot r (p + vec2 1 0) = diamRingBit (r + 2) ((k + 1).natAbs + k.natAbs) := by
    rw [hp_eq 1 0, add_zero]
    exact case1Pot_at_near r lam (k + 1) k (by omega) (by omega)
  have h11 : case1Pot r (p + vec2 1 1) =
      diamRingBit (r + 2) ((k + 1).natAbs + (k + 1).natAbs) := by
    rw [hp_eq 1 1]
    exact case1Pot_at_near r lam (k + 1) (k + 1) (by omega) (by omega)
  dsimp only [vertexTile]
  rw [h00, h01, h10, h11]
  let kn : ℕ := k.natAbs
  have hk_lt : 2 * kn + 2 < 4 * (r + 2) := by omega
  have h_kn1 : (k + 1).natAbs = kn + 1 := by omega
  rw [h_kn1]
  have hd0 : kn + kn = 2 * kn := by omega
  have hd1 : kn + (kn + 1) = 2 * kn + 1 := by omega
  have hd1' : (kn + 1) + kn = 2 * kn + 1 := by omega
  have hd2 : (kn + 1) + (kn + 1) = 2 * kn + 2 := by omega
  rw [hd0, hd1, hd1', hd2]
  have hlt0 : 2 * kn < 4 * (r + 2) := by omega
  have hlt1 : 2 * kn + 1 < 4 * (r + 2) := by omega
  rcases Nat.mod_two_eq_zero_or_one kn with hkeven | hkodd
  · have hm0 : (2 * kn) % 4 = 0 := by omega
    have hm1 : (2 * kn + 1) % 4 = 1 := by omega
    have hm2 : (2 * kn + 2) % 4 = 2 := by omega
    rw [t1001_def]; simp [diamRingBit, hlt0, hlt1, hk_lt, hm0, hm1, hm2]
  · have hm0 : (2 * kn) % 4 = 2 := by omega
    have hm1 : (2 * kn + 1) % 4 = 3 := by omega
    have hm2 : (2 * kn + 2) % 4 = 0 := by omega
    rw [t1001_def]; simp [diamRingBit, hlt0, hlt1, hk_lt, hm0, hm1, hm2]

private theorem case1Config_ray_ne_t1001 (r : ℕ) (lam mu : ℤ) (hmu : 0 < mu) :
    vertexTile (case1Pot r) (mu • vec2 0 (-1) + lam • case1Vec r) ≠ t1001 := by
  let N : ℤ := 10 * (r : ℤ) + 20
  let R : ℤ := 2 * (r : ℤ) + 2
  let p : Zd 2 := mu • vec2 0 (-1) + lam • case1Vec r
  have hp_eq : ∀ a b : ℤ, p + vec2 a b = vec2 (lam * N - R + (R + a)) (lam + (-mu + b)) := by
    intro a b; ext idx; fin_cases idx <;> simp [p, case1Vec, N, R] <;> ring
  have h00 : case1Pot r p = diamRingBit (r + 2) (R.natAbs + (-mu).natAbs) := by
    have hp0 : p = p + vec2 0 0 := by simp
    rw [hp0, hp_eq 0 0, add_zero, add_zero]
    exact case1Pot_at_near r lam R (-mu) (by dsimp [R]; omega) (by dsimp [R]; omega)
  have h11 : case1Pot r (p + vec2 1 1) =
      diamRingBit (r + 2) ((R + 1).natAbs + (-mu + 1).natAbs) := by
    rw [hp_eq 1 1]
    have hmu_lo : -(5 * (r : ℤ) + 10) ≤ R + 1 := by dsimp [R]; omega
    have hmu_hi : R + 1 < 5 * (r : ℤ) + 10 := by dsimp [R]; omega
    exact case1Pot_at_near r lam (R + 1) (-mu + 1) hmu_lo hmu_hi
  have hsum_eq : (R + 1).natAbs + (-mu + 1).natAbs = R.natAbs + (-mu).natAbs := by
    dsimp [R]; omega
  have hb00_eq_b11 : case1Pot r p = case1Pot r (p + vec2 1 1) := by rw [h00, h11, hsum_eq]
  intro heq
  have hl : (vertexTile (case1Pot r) p).left = true := by rw [heq]; rfl
  have ht : (vertexTile (case1Pot r) p).top = false := by rw [heq]; rfl
  dsimp only [vertexTile] at hl ht
  rw [← hb00_eq_b11] at ht
  revert hl ht
  cases case1Pot r p <;> cases case1Pot r (p + vec2 0 1) <;> decide

private theorem diag_pt_notMem_singleton_neighborhood (r : ℕ) (c₀ : Zd 2) (k : ℤ)
    (hk0 : 0 ≤ k) (hkR : k ≤ 2 * (r : ℤ) + 2) :
    c₀ + vec2 (-(2 * (r : ℤ) + 2) + k) k ∉
      zdNeighborhood (shiftSet c₀ (↑({0} : Finset (Zd 2)) : Set (Zd 2))) r := by
  rintro ⟨q, hq, hdist⟩
  have hqc : q = c₀ := by
    have hsub := mem_shiftSet_iff.mp hq
    simp only [Finset.coe_singleton, mem_singleton_iff, sub_eq_zero] at hsub
    exact hsub
  rw [hqc] at hdist
  have hd : zdDist (c₀ + vec2 (-(2 * (r : ℤ) + 2) + k) k) c₀ =
      zdDist (vec2 (-(2 * (r : ℤ) + 2) + k) k) 0 := by
    simpa using zdDist_add_left c₀ (vec2 (-(2 * (r : ℤ) + 2) + k) k) 0
  rw [hd, zdDist_vec2] at hdist
  simp only [vec2_zero_idx, vec2_one_idx, Pi.zero_apply, sub_zero] at hdist
  omega

/-- Every Wang tileset `S` satisfying `sec3T4 ⊆ S ⊆ sec3T7` induces a ramified `ℤ^2`-subshift. -/
theorem isRamified_wangSubshift_of_sec3T4_subset_sec3T7 {S : Set BicolorTile}
    (h4 : (sec3T4 : Set BicolorTile) ⊆ S) (h7 : S ⊆ (sec3T7 : Set BicolorTile)) :
    IsRamified (wangSubshift S) := by
  have hind : Pairwise fun i j : ℕ ↦ AreIndependentVecs (case1Vec i) (case1Vec j) := by
    intro i j hij
    rw [areIndependentVecs_iff_det_ne_zero]
    simp only [case1Vec, vec2_zero_idx, vec2_one_idx]
    omega
  refine isRamified_wangSubshift_of_seq_subset h4 h7 case1Vec hind fun r ↦ ?_
  refine ⟨vertexTile (case1Pot r), case1Config_mem_sec3T4 r,
    wangSubshift_mono (Finset.coe_subset.mpr sec3T4_subset_sec3T7) (case1Config_mem_sec3T4 r),
    vec2 0 (-1), {0}, fun lam mu hmu hg ↦ ?_⟩
  rcases hg with ⟨y, hy7, hout, happ⟩
  let R : ℕ := 2 * r + 2
  let p₀ : Zd 2 := lam • case1Vec r + vec2 (-(R : ℤ)) 0
  have hdiag_y : ∀ k : ℤ, 0 ≤ k → k ≤ (R : ℤ) → y (p₀ + vec2 k k) = t1001 := by
    intro k hk0 hkR
    have hpt : p₀ + vec2 k k = lam • case1Vec r + vec2 (-(2 * (r : ℤ) + 2) + k) k := by
      dsimp [p₀, R]; rw [add_assoc, ← vec2_add]; congr 2; ring
    rw [hpt, hout _ (diag_pt_notMem_singleton_neighborhood r (lam • case1Vec r) k hk0
      (by dsimp [R] at hkR; omega))]
    exact case1Config_diag r lam k hk0 (by dsimp [R] at hkR; omega)
  have hforce := sec3T7_lower_triangle_forcing hy7 p₀ R hdiag_y R (R : ℤ) 0
    (le_refl 0) (le_refl _) (by ring)
  have hR_even : R % 2 = 0 := by dsimp [R]; omega
  simp only [hR_even, ↓reduceIte] at hforce
  have hpR : p₀ + vec2 (R : ℤ) 0 = lam • case1Vec r := by
    dsimp [p₀]; rw [add_assoc, ← vec2_add]; simp
  rw [hpR] at hforce
  have happ0 := happ ⟨0, by simp⟩
  simp only [add_zero, patternAt_apply] at happ0
  exact case1Config_ray_ne_t1001 r lam mu hmu (happ0.symm.trans hforce)

/-! ### Second case: missing corners (`sec3T1 ⊆ S ⊆ sec3T8`) -/

private theorem sec3T8_eq_t1010_of_left_top {t : BicolorTile} (ht : t ∈ sec3T8)
    (hl : t.left = true) (htop : t.top = false) : t = t1010 := by
  rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> revert ht hl htop <;> decide

/-- Lower-triangle forcing in `sec3T8`: since `t1010` is the unique tile in `sec3T8` with a black
left edge and white top edge, a diagonal of `t1010` tiles forces the entire lower triangle to be
filled with `t1010`. -/
private theorem sec3T8_lower_triangle_forcing {y : Zd 2 → BicolorTile}
    (hy : y ∈ wangSubshift (sec3T8 : Set BicolorTile)) (p₀ : Zd 2) (R : ℕ)
    (hdiag : ∀ k : ℤ, 0 ≤ k → k ≤ (R : ℤ) → y (p₀ + vec2 k k) = t1010) :
    ∀ d : ℕ, ∀ i j : ℤ, 0 ≤ j → i ≤ (R : ℤ) → i - j = (d : ℤ) →
      y (p₀ + vec2 i j) = t1010 := by
  rcases hy with ⟨hyT, hyH, hyV⟩
  intro d
  induction d with
  | zero =>
    intro i j hj hi hij
    have hij_eq : i = j := by omega
    subst hij_eq
    exact hdiag i hj hi
  | succ d ih =>
    intro i j hj hi hij
    have hleft_cell : y (p₀ + vec2 (i - 1) j) = t1010 :=
      ih (i - 1) j hj (by omega) (by omega)
    have htop_cell : y (p₀ + vec2 i (j + 1)) = t1010 :=
      ih i (j + 1) (by omega) hi (by omega)
    have hH := hyH (p₀ + vec2 (i - 1) j)
    have hH_pt : p₀ + vec2 (i - 1) j + vec2 1 0 = p₀ + vec2 i j := by
      rw [add_assoc, ← vec2_add]; congr 2 <;> ring
    rw [hH_pt, hleft_cell] at hH
    have hV := hyV (p₀ + vec2 i j)
    have hV_pt : p₀ + vec2 i j + vec2 0 1 = p₀ + vec2 i (j + 1) := by
      rw [add_assoc, ← vec2_add]; congr 2; ring
    rw [hV_pt, htop_cell] at hV
    exact sec3T8_eq_t1010_of_left_top (Finset.mem_coe.mp (hyT (p₀ + vec2 i j))) hH.symm hV

private def stairColBit (m : ℕ) (c y : ℤ) : Bool :=
  decide (1 ≤ y ∧ y ≤ 2 * (m : ℤ) ∧
    ((c + y ≤ 4 * (m : ℤ) ∧ y % 2 = 1) ∨ (4 * (m : ℤ) + 1 ≤ c + y ∧ y % 2 = 0)))

private theorem stairColBit_seam (m : ℕ) (y : ℤ) :
    stairColBit m (4 * (m : ℤ) + 1) y = stairColBit m 0 (y - 1) := by
  by_cases hy : 1 ≤ y ∧ y ≤ 2 * (m : ℤ)
  · rcases hy with ⟨hy1, hy2⟩
    by_cases hpar : y % 2 = 0
    · have hy_ge2 : 2 ≤ y := by omega
      have hL : stairColBit m (4 * (m : ℤ) + 1) y = true := by
        simp only [stairColBit, decide_eq_true_eq]
        exact ⟨hy1, hy2, Or.inr ⟨by omega, hpar⟩⟩
      have hR : stairColBit m 0 (y - 1) = true := by
        simp only [stairColBit, decide_eq_true_eq]
        exact ⟨by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
      rw [hL, hR]
    · have hpar1 : (y - 1) % 2 = 0 := by omega
      have hL : stairColBit m (4 * (m : ℤ) + 1) y = false := by
        simp only [stairColBit, decide_eq_false_iff_not]; omega
      have hR : stairColBit m 0 (y - 1) = false := by
        simp only [stairColBit, decide_eq_false_iff_not]; omega
      rw [hL, hR]
  · have hL : stairColBit m (4 * (m : ℤ) + 1) y = false := by
      simp only [stairColBit, decide_eq_false_iff_not]; omega
    have hR : stairColBit m 0 (y - 1) = false := by
      simp only [stairColBit, decide_eq_false_iff_not]
      intro ⟨h1, h2, hcases⟩
      have hy_eq : y = 2 * (m : ℤ) + 1 := by omega
      omega
    rw [hL, hR]

private theorem stairSingle_mem_sec3T1 (m : ℕ) (hm : 2 ≤ m) (c y : ℤ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 4 * (m : ℤ)) :
    (⟨stairColBit m c y != stairColBit m c (y + 1),
      stairColBit m c (y + 1) != stairColBit m (c + 1) (y + 1),
      stairColBit m (c + 1) y != stairColBit m (c + 1) (y + 1),
      stairColBit m c y != stairColBit m (c + 1) y⟩ : BicolorTile) ∈ sec3T1 := by
  by_cases hy_neg : y ≤ -1
  · have h00 : stairColBit m c y = false := by simp [stairColBit]; omega
    have h10 : stairColBit m (c + 1) y = false := by simp [stairColBit]; omega
    have h01 : stairColBit m c (y + 1) = false := by simp [stairColBit]; omega
    have h11 : stairColBit m (c + 1) (y + 1) = false := by simp [stairColBit]; omega
    rw [h00, h10, h01, h11]; decide
  · by_cases hy_zero : y = 0
    · subst hy_zero
      have h00 : stairColBit m c 0 = false := by simp [stairColBit]
      have h10 : stairColBit m (c + 1) 0 = false := by simp [stairColBit]
      rw [h00, h10, zero_add]
      by_cases hc_end : c = 4 * (m : ℤ)
      · subst hc_end
        have h01 : stairColBit m (4 * (m : ℤ)) 1 = false := by simp [stairColBit]
        have h11 : stairColBit m (4 * (m : ℤ) + 1) 1 = false := by simp [stairColBit]; omega
        rw [h01, h11]; decide
      · by_cases hc_turn : c = 4 * (m : ℤ) - 1
        · subst hc_turn
          have h01 : stairColBit m (4 * (m : ℤ) - 1) 1 = true := by simp [stairColBit]; omega
          have h11 : stairColBit m (4 * (m : ℤ) - 1 + 1) 1 = false := by simp [stairColBit]
          rw [h01, h11]; decide
        · have h01 : stairColBit m c 1 = true := by simp [stairColBit]; omega
          have h11 : stairColBit m (c + 1) 1 = true := by simp [stairColBit]; omega
          rw [h01, h11]; decide
    · by_cases hy_mid : y ≤ 2 * (m : ℤ) - 1
      · have hy1 : 1 ≤ y := by omega
        have hy2m : y ≤ 2 * (m : ℤ) := by omega
        have hy1_1 : 1 ≤ y + 1 := by omega
        have hy1_2m : y + 1 ≤ 2 * (m : ℤ) := by omega
        let s : ℤ := c + y
        by_cases hs_lo : s + 2 ≤ 4 * (m : ℤ)
        · by_cases hpar : y % 2 = 1
          · have h00 : stairColBit m c y = true := by
              simp only [stairColBit, decide_eq_true_eq]
              refine ⟨hy1, hy2m, Or.inl ⟨?_, hpar⟩⟩; dsimp [s] at hs_lo; omega
            have h10 : stairColBit m (c + 1) y = true := by
              simp only [stairColBit, decide_eq_true_eq]
              refine ⟨hy1, hy2m, Or.inl ⟨?_, hpar⟩⟩; dsimp [s] at hs_lo; omega
            have h01 : stairColBit m c (y + 1) = false := by
              simp [stairColBit]; dsimp [s] at hs_lo; omega
            have h11 : stairColBit m (c + 1) (y + 1) = false := by
              simp [stairColBit]; dsimp [s] at hs_lo; omega
            rw [h00, h10, h01, h11]; decide
          · have hpar0 : y % 2 = 0 := by omega
            have h00 : stairColBit m c y = false := by
              simp [stairColBit]; dsimp [s] at hs_lo; omega
            have h10 : stairColBit m (c + 1) y = false := by
              simp [stairColBit]; dsimp [s] at hs_lo; omega
            have h01 : stairColBit m c (y + 1) = true := by
              simp only [stairColBit, decide_eq_true_eq]
              refine ⟨hy1_1, hy1_2m, Or.inl ⟨?_, by omega⟩⟩; dsimp [s] at hs_lo; omega
            have h11 : stairColBit m (c + 1) (y + 1) = true := by
              simp only [stairColBit, decide_eq_true_eq]
              refine ⟨hy1_1, hy1_2m, Or.inl ⟨?_, by omega⟩⟩; dsimp [s] at hs_lo; omega
            rw [h00, h10, h01, h11]; decide
        · by_cases hs_hi : 4 * (m : ℤ) + 1 ≤ s
          · by_cases hpar : y % 2 = 1
            · have h00 : stairColBit m c y = false := by
                simp [stairColBit]; dsimp [s] at hs_hi; omega
              have h10 : stairColBit m (c + 1) y = false := by
                simp [stairColBit]; dsimp [s] at hs_hi; omega
              have h01 : stairColBit m c (y + 1) = true := by
                simp only [stairColBit, decide_eq_true_eq]
                refine ⟨hy1_1, hy1_2m, Or.inr ⟨?_, by omega⟩⟩; dsimp [s] at hs_hi; omega
              have h11 : stairColBit m (c + 1) (y + 1) = true := by
                simp only [stairColBit, decide_eq_true_eq]
                refine ⟨hy1_1, hy1_2m, Or.inr ⟨?_, by omega⟩⟩; dsimp [s] at hs_hi; omega
              rw [h00, h10, h01, h11]; decide
            · have h00 : stairColBit m c y = true := by
                simp only [stairColBit, decide_eq_true_eq]
                refine ⟨hy1, hy2m, Or.inr ⟨?_, by omega⟩⟩; dsimp [s] at hs_hi; omega
              have h10 : stairColBit m (c + 1) y = true := by
                simp only [stairColBit, decide_eq_true_eq]
                refine ⟨hy1, hy2m, Or.inr ⟨?_, by omega⟩⟩; dsimp [s] at hs_hi; omega
              have h01 : stairColBit m c (y + 1) = false := by
                simp [stairColBit]; dsimp [s] at hs_hi; omega
              have h11 : stairColBit m (c + 1) (y + 1) = false := by
                simp [stairColBit]; dsimp [s] at hs_hi; omega
              rw [h00, h10, h01, h11]; decide
          · by_cases hs_m1 : s = 4 * (m : ℤ) - 1
            · by_cases hpar : y % 2 = 1
              · have h00 : stairColBit m c y = true := by
                  simp only [stairColBit, decide_eq_true_eq]
                  refine ⟨hy1, hy2m, Or.inl ⟨?_, hpar⟩⟩; dsimp [s] at hs_m1; omega
                have h10 : stairColBit m (c + 1) y = true := by
                  simp only [stairColBit, decide_eq_true_eq]
                  refine ⟨hy1, hy2m, Or.inl ⟨?_, hpar⟩⟩; dsimp [s] at hs_m1; omega
                have h01 : stairColBit m c (y + 1) = false := by
                  simp [stairColBit]; dsimp [s] at hs_m1; omega
                have h11 : stairColBit m (c + 1) (y + 1) = true := by
                  simp only [stairColBit, decide_eq_true_eq]
                  refine ⟨hy1_1, hy1_2m, Or.inr ⟨?_, by omega⟩⟩; dsimp [s] at hs_m1; omega
                rw [h00, h10, h01, h11]; decide
              · have h00 : stairColBit m c y = false := by
                  simp [stairColBit]; dsimp [s] at hs_m1; omega
                have h10 : stairColBit m (c + 1) y = false := by
                  simp [stairColBit]; dsimp [s] at hs_m1; omega
                have h01 : stairColBit m c (y + 1) = true := by
                  simp only [stairColBit, decide_eq_true_eq]
                  refine ⟨hy1_1, hy1_2m, Or.inl ⟨?_, by omega⟩⟩; dsimp [s] at hs_m1; omega
                have h11 : stairColBit m (c + 1) (y + 1) = false := by
                  simp [stairColBit]; dsimp [s] at hs_m1; omega
                rw [h00, h10, h01, h11]; decide
            · have hs_eq : s = 4 * (m : ℤ) := by omega
              by_cases hpar : y % 2 = 1
              · have h00 : stairColBit m c y = true := by
                  simp only [stairColBit, decide_eq_true_eq]
                  refine ⟨hy1, hy2m, Or.inl ⟨?_, hpar⟩⟩; dsimp [s] at hs_eq; omega
                have h10 : stairColBit m (c + 1) y = false := by
                  simp [stairColBit]; dsimp [s] at hs_eq; omega
                have h01 : stairColBit m c (y + 1) = true := by
                  simp only [stairColBit, decide_eq_true_eq]
                  refine ⟨hy1_1, hy1_2m, Or.inr ⟨?_, by omega⟩⟩; dsimp [s] at hs_eq; omega
                have h11 : stairColBit m (c + 1) (y + 1) = true := by
                  simp only [stairColBit, decide_eq_true_eq]
                  refine ⟨hy1_1, hy1_2m, Or.inr ⟨?_, by omega⟩⟩; dsimp [s] at hs_eq; omega
                rw [h00, h10, h01, h11]; decide
              · have h00 : stairColBit m c y = false := by
                  simp [stairColBit]; dsimp [s] at hs_eq; omega
                have h10 : stairColBit m (c + 1) y = true := by
                  simp only [stairColBit, decide_eq_true_eq]
                  refine ⟨hy1, hy2m, Or.inr ⟨?_, by omega⟩⟩; dsimp [s] at hs_eq; omega
                have h01 : stairColBit m c (y + 1) = false := by
                  simp [stairColBit]; dsimp [s] at hs_eq; omega
                have h11 : stairColBit m (c + 1) (y + 1) = false := by
                  simp [stairColBit]; dsimp [s] at hs_eq; omega
                rw [h00, h10, h01, h11]; decide
      · by_cases hy_top : y = 2 * (m : ℤ)
        · subst hy_top
          have h01 : stairColBit m c (2 * (m : ℤ) + 1) = false := by simp [stairColBit]
          have h11 : stairColBit m (c + 1) (2 * (m : ℤ) + 1) = false := by simp [stairColBit]
          rw [h01, h11]
          by_cases hc_lo : c ≤ 2 * (m : ℤ) - 1
          · have h00 : stairColBit m c (2 * (m : ℤ)) = false := by simp [stairColBit]; omega
            have h10 : stairColBit m (c + 1) (2 * (m : ℤ)) = false := by simp [stairColBit]; omega
            rw [h00, h10]; decide
          · by_cases hc_turn : c = 2 * (m : ℤ)
            · subst hc_turn
              have h00 : stairColBit m (2 * (m : ℤ)) (2 * (m : ℤ)) = false := by
                simp [stairColBit]; omega
              have h10 : stairColBit m (2 * (m : ℤ) + 1) (2 * (m : ℤ)) = true := by
                simp [stairColBit]; omega
              rw [h00, h10]; decide
            · have h00 : stairColBit m c (2 * (m : ℤ)) = true := by simp [stairColBit]; omega
              have h10 : stairColBit m (c + 1) (2 * (m : ℤ)) = true := by
                simp [stairColBit]; omega
              rw [h00, h10]; decide
        · have h00 : stairColBit m c y = false := by simp [stairColBit]; omega
          have h10 : stairColBit m (c + 1) y = false := by simp [stairColBit]; omega
          have h01 : stairColBit m c (y + 1) = false := by simp [stairColBit]; omega
          have h11 : stairColBit m (c + 1) (y + 1) = false := by simp [stairColBit]; omega
          rw [h00, h10, h01, h11]; decide

private def case2Vec (r : ℕ) : Zd 2 := vec2 (4 * (r : ℤ) + 10) 1

private def case2Pot (r : ℕ) (p : Zd 2) : Bool :=
  let m : ℕ := r + 2
  let N : ℤ := 4 * (m : ℤ) + 2
  let R : ℤ := 2 * (r : ℤ) + 2
  let q_div : ℤ := (p 0 + R) / N
  let c : ℤ := (p 0 + R) % N
  stairColBit m c (p 1 - q_div)

private theorem case2Config_mem_sec3T1 (r : ℕ) :
    vertexTile (case2Pot r) ∈ wangSubshift (sec3T1 : Set BicolorTile) := by
  refine vertexTile_mem_wangSubshift fun p ↦ Finset.mem_coe.mpr ?_
  let m : ℕ := r + 2
  let N : ℤ := 4 * (m : ℤ) + 2
  let R : ℤ := 2 * (r : ℤ) + 2
  let q_div : ℤ := (p 0 + R) / N
  let c : ℤ := (p 0 + R) % N
  let y : ℤ := p 1 - q_div
  have hN_pos : 0 < N := by dsimp [N, m]; omega
  have hc0 : 0 ≤ c := Int.emod_nonneg _ (by omega)
  have hcN : c < N := Int.emod_lt_of_pos _ hN_pos
  have hdiv_eq : p 0 + R = c + q_div * N := by
    have hd := Int.mul_ediv_add_emod (p 0 + R) N
    dsimp [q_div, c] at hd ⊢; linarith
  by_cases hc_end : c = 4 * (m : ℤ) + 1
  · have hp1 : p 0 + 1 + R = 0 + (q_div + 1) * N := by
      dsimp [N] at hdiv_eq ⊢; linarith
    have hq1 : (p 0 + 1 + R) / N = q_div + 1 := by
      rw [hp1, Int.add_mul_ediv_right _ _ (by omega)]; simp
    have hc1 : (p 0 + 1 + R) % N = 0 := by
      rw [hp1, Int.add_mul_emod_self_right]; simp
    have h10 : case2Pot r (p + vec2 1 0) = case2Pot r p := by
      dsimp only [case2Pot]
      have hx : (p + vec2 1 0) 0 = p 0 + 1 := by simp
      have hy0 : (p + vec2 1 0) 1 = p 1 := by simp
      simp only [hx, hy0]
      change stairColBit m ((p 0 + 1 + R) % N) (p 1 - (p 0 + 1 + R) / N) = stairColBit m c y
      rw [hq1, hc1]
      have hy_sub : p 1 - (q_div + 1) = y - 1 := by dsimp [y]; ring
      rw [hy_sub, hc_end]
      exact (stairColBit_seam m y).symm
    have h11 : case2Pot r (p + vec2 1 1) = case2Pot r (p + vec2 0 1) := by
      dsimp only [case2Pot]
      have hx1 : (p + vec2 1 1) 0 = p 0 + 1 := by simp
      have hy1 : (p + vec2 1 1) 1 = p 1 + 1 := by simp
      have hx0 : (p + vec2 0 1) 0 = p 0 := by simp
      have hy0 : (p + vec2 0 1) 1 = p 1 + 1 := by simp
      simp only [hx1, hy1, hx0, hy0]
      change stairColBit m ((p 0 + 1 + R) % N) (p 1 + 1 - (p 0 + 1 + R) / N) =
        stairColBit m c (p 1 + 1 - q_div)
      rw [hq1, hc1]
      have hy_sub1 : p 1 + 1 - (q_div + 1) = (y + 1) - 1 := by dsimp [y]; ring
      have hy_sub0 : p 1 + 1 - q_div = y + 1 := by dsimp [y]; ring
      rw [hy_sub1, hy_sub0, hc_end]
      exact (stairColBit_seam m (y + 1)).symm
    dsimp only [vertexTile]
    rw [h10, h11]
    cases case2Pot r p <;> cases case2Pot r (p + vec2 0 1) <;> decide
  · have hc_le : c ≤ 4 * (m : ℤ) := by dsimp [N] at hcN; omega
    have hp1 : p 0 + 1 + R = (c + 1) + q_div * N := by linarith
    have hq1 : (p 0 + 1 + R) / N = q_div := by
      rw [hp1, Int.add_mul_ediv_right _ _ (by omega)]
      have hd0 : (c + 1) / N = 0 := Int.ediv_eq_zero_of_lt (by omega) (by dsimp [N]; omega)
      omega
    have hc1 : (p 0 + 1 + R) % N = c + 1 := by
      rw [hp1, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by omega) (by dsimp [N]; omega)
    have h00 : case2Pot r p = stairColBit m c y := rfl
    have h01 : case2Pot r (p + vec2 0 1) = stairColBit m c (y + 1) := by
      dsimp only [case2Pot]
      have hx : (p + vec2 0 1) 0 = p 0 := by simp
      have hy0 : (p + vec2 0 1) 1 - q_div = y + 1 := by simp [y]; ring
      simp only [hx]
      exact congrArg (stairColBit m c) hy0
    have h10 : case2Pot r (p + vec2 1 0) = stairColBit m (c + 1) y := by
      dsimp only [case2Pot]
      have hx : (p + vec2 1 0) 0 = p 0 + 1 := by simp
      have hy0 : (p + vec2 1 0) 1 = p 1 := by simp
      simp only [hx, hy0]
      change stairColBit m ((p 0 + 1 + R) % N) (p 1 - (p 0 + 1 + R) / N) = stairColBit m (c + 1) y
      rw [hq1, hc1]
    have h11 : case2Pot r (p + vec2 1 1) = stairColBit m (c + 1) (y + 1) := by
      dsimp only [case2Pot]
      have hx : (p + vec2 1 1) 0 = p 0 + 1 := by simp
      have hy0 : (p + vec2 1 1) 1 - q_div = y + 1 := by simp [y]; ring
      simp only [hx]
      change stairColBit m ((p 0 + 1 + R) % N) ((p + vec2 1 1) 1 - (p 0 + 1 + R) / N) =
        stairColBit m (c + 1) (y + 1)
      rw [hq1, hc1, hy0]
    dsimp only [vertexTile]
    rw [h00, h01, h10, h11]
    exact stairSingle_mem_sec3T1 m (by dsimp [m]; omega) c y hc0 hc_le

private theorem case2Pot_at_col (r : ℕ) (lam c y : ℤ) (hc0 : 0 ≤ c)
    (hcN : c < 4 * (r : ℤ) + 10) :
    case2Pot r (vec2 (lam * (4 * (r : ℤ) + 10) - (2 * (r : ℤ) + 2) + c) (lam + y)) =
      stairColBit (r + 2) c y := by
  dsimp only [case2Pot]
  simp only [vec2_zero_idx, vec2_one_idx]
  let m : ℕ := r + 2
  let N : ℤ := 4 * (m : ℤ) + 2
  let R : ℤ := 2 * (r : ℤ) + 2
  have hN_eq : 4 * (r : ℤ) + 10 = N := by dsimp [N, m]; ring
  rw [hN_eq]
  have hsum : lam * N - R + c + R = c + lam * N := by ring
  rw [hsum, Int.add_mul_ediv_right _ _ (by dsimp [N, m]; omega), Int.add_mul_emod_self_right]
  have hd0 : c / N = 0 := Int.ediv_eq_zero_of_lt hc0 (by rw [← hN_eq]; exact hcN)
  have hm0 : c % N = c := Int.emod_eq_of_lt hc0 (by rw [← hN_eq]; exact hcN)
  rw [hd0, zero_add, hm0]
  have hy_eq : lam + y - lam = y := by ring
  rw [hy_eq]

private theorem case2Config_diag (r : ℕ) (lam k : ℤ) (hk0 : 0 ≤ k)
    (hkR : k ≤ 2 * (r : ℤ) + 2) :
    vertexTile (case2Pot r) (lam • case2Vec r + vec2 (-(2 * (r : ℤ) + 2) + k) k) = t1010 := by
  let N : ℤ := 4 * (r : ℤ) + 10
  let R : ℤ := 2 * (r : ℤ) + 2
  let m : ℕ := r + 2
  let p : Zd 2 := lam • case2Vec r + vec2 (-R + k) k
  have hp_eq : ∀ a b : ℤ, p + vec2 a b = vec2 (lam * N - R + (k + a)) (lam + (k + b)) := by
    intro a b; ext idx; fin_cases idx <;> simp [p, case2Vec, N, R] <;> ring
  have h00 : case2Pot r p = stairColBit m k k := by
    have hp0 : p = p + vec2 0 0 := by simp
    rw [hp0, hp_eq 0 0, add_zero]
    exact case2Pot_at_col r lam k k hk0 (by omega)
  have h01 : case2Pot r (p + vec2 0 1) = stairColBit m k (k + 1) := by
    rw [hp_eq 0 1, add_zero]
    exact case2Pot_at_col r lam k (k + 1) hk0 (by omega)
  have h10 : case2Pot r (p + vec2 1 0) = stairColBit m (k + 1) k := by
    rw [hp_eq 1 0, add_zero]
    exact case2Pot_at_col r lam (k + 1) k (by omega) (by omega)
  have h11 : case2Pot r (p + vec2 1 1) = stairColBit m (k + 1) (k + 1) := by
    rw [hp_eq 1 1]
    exact case2Pot_at_col r lam (k + 1) (k + 1) (by omega) (by omega)
  dsimp only [vertexTile]
  rw [h00, h01, h10, h11]
  by_cases hk_zero : k = 0
  · subst hk_zero
    simp only [zero_add]
    have hb00 : stairColBit m 0 0 = false := by simp [stairColBit]
    have hb10 : stairColBit m 1 0 = false := by simp [stairColBit]
    have hb01 : stairColBit m 0 1 = true := by simp [stairColBit]; dsimp [m]; omega
    have hb11 : stairColBit m 1 1 = true := by simp [stairColBit]; dsimp [m]; omega
    rw [hb00, hb10, hb01, hb11]; rfl
  · have hk1 : 1 ≤ k := by omega
    have hk_2m : k ≤ 2 * (m : ℤ) := by dsimp [m]; omega
    have hk1_2m : k + 1 ≤ 2 * (m : ℤ) := by dsimp [m]; omega
    by_cases hpar : k % 2 = 1
    · have hb00 : stairColBit m k k = true := by
        simp only [stairColBit, decide_eq_true_eq]
        refine ⟨hk1, hk_2m, Or.inl ⟨?_, hpar⟩⟩; dsimp [m]; omega
      have hb10 : stairColBit m (k + 1) k = true := by
        simp only [stairColBit, decide_eq_true_eq]
        refine ⟨hk1, hk_2m, Or.inl ⟨?_, hpar⟩⟩; dsimp [m]; omega
      have hb01 : stairColBit m k (k + 1) = false := by simp [stairColBit]; dsimp [m]; omega
      have hb11 : stairColBit m (k + 1) (k + 1) = false := by simp [stairColBit]; dsimp [m]; omega
      rw [hb00, hb10, hb01, hb11]; rfl
    · have hb00 : stairColBit m k k = false := by simp [stairColBit]; dsimp [m]; omega
      have hb10 : stairColBit m (k + 1) k = false := by simp [stairColBit]; dsimp [m]; omega
      have hb01 : stairColBit m k (k + 1) = true := by
        simp only [stairColBit, decide_eq_true_eq]
        refine ⟨by omega, hk1_2m, Or.inl ⟨?_, by omega⟩⟩; dsimp [m]; omega
      have hb11 : stairColBit m (k + 1) (k + 1) = true := by
        simp only [stairColBit, decide_eq_true_eq]
        refine ⟨by omega, hk1_2m, Or.inl ⟨?_, by omega⟩⟩; dsimp [m]; omega
      rw [hb00, hb10, hb01, hb11]; rfl

private theorem case2Config_ray_eq_t0000 (r : ℕ) (lam mu : ℤ) (hmu : 0 < mu) :
    vertexTile (case2Pot r) (mu • vec2 0 (-1) + lam • case2Vec r) = t0000 := by
  let N : ℤ := 4 * (r : ℤ) + 10
  let R : ℤ := 2 * (r : ℤ) + 2
  let m : ℕ := r + 2
  let p : Zd 2 := mu • vec2 0 (-1) + lam • case2Vec r
  have hp_eq : ∀ a b : ℤ, p + vec2 a b = vec2 (lam * N - R + (R + a)) (lam + (-mu + b)) := by
    intro a b; ext idx; fin_cases idx <;> simp [p, case2Vec, N, R] <;> ring
  have h00 : case2Pot r p = false := by
    have hp0 : p = p + vec2 0 0 := by simp
    rw [hp0, hp_eq 0 0, add_zero, add_zero,
      case2Pot_at_col r lam R (-mu) (by dsimp [R]; omega) (by dsimp [R]; omega)]
    simp [stairColBit]; omega
  have h01 : case2Pot r (p + vec2 0 1) = false := by
    rw [hp_eq 0 1, add_zero,
      case2Pot_at_col r lam R (-mu + 1) (by dsimp [R]; omega) (by dsimp [R]; omega)]
    simp [stairColBit]; omega
  have h10 : case2Pot r (p + vec2 1 0) = false := by
    rw [hp_eq 1 0, add_zero,
      case2Pot_at_col r lam (R + 1) (-mu) (by dsimp [R]; omega) (by dsimp [R]; omega)]
    simp [stairColBit]; omega
  have h11 : case2Pot r (p + vec2 1 1) = false := by
    rw [hp_eq 1 1,
      case2Pot_at_col r lam (R + 1) (-mu + 1) (by dsimp [R]; omega) (by dsimp [R]; omega)]
    simp [stairColBit]; omega
  dsimp only [vertexTile]
  rw [h00, h01, h10, h11]; rfl

/-- Every Wang tileset `S` satisfying `sec3T1 ⊆ S ⊆ sec3T8` induces a ramified `ℤ^2`-subshift. -/
theorem isRamified_wangSubshift_of_sec3T1_subset_sec3T8 {S : Set BicolorTile}
    (h1 : (sec3T1 : Set BicolorTile) ⊆ S) (h8 : S ⊆ (sec3T8 : Set BicolorTile)) :
    IsRamified (wangSubshift S) := by
  have hind : Pairwise fun i j : ℕ ↦ AreIndependentVecs (case2Vec i) (case2Vec j) := by
    intro i j hij
    rw [areIndependentVecs_iff_det_ne_zero]
    simp only [case2Vec, vec2_zero_idx, vec2_one_idx]
    omega
  refine isRamified_wangSubshift_of_seq_subset h1 h8 case2Vec hind fun r ↦ ?_
  refine ⟨vertexTile (case2Pot r), case2Config_mem_sec3T1 r,
    wangSubshift_mono (Finset.coe_subset.mpr sec3T1_subset_sec3T8) (case2Config_mem_sec3T1 r),
    vec2 0 (-1), {0}, fun lam mu hmu hg ↦ ?_⟩
  rcases hg with ⟨y, hy8, hout, happ⟩
  let R : ℕ := 2 * r + 2
  let p₀ : Zd 2 := lam • case2Vec r + vec2 (-(R : ℤ)) 0
  have hdiag_y : ∀ k : ℤ, 0 ≤ k → k ≤ (R : ℤ) → y (p₀ + vec2 k k) = t1010 := by
    intro k hk0 hkR
    have hpt : p₀ + vec2 k k = lam • case2Vec r + vec2 (-(2 * (r : ℤ) + 2) + k) k := by
      dsimp [p₀, R]; rw [add_assoc, ← vec2_add]; congr 2; ring
    rw [hpt, hout _ (diag_pt_notMem_singleton_neighborhood r (lam • case2Vec r) k hk0
      (by dsimp [R] at hkR; omega))]
    exact case2Config_diag r lam k hk0 (by dsimp [R] at hkR; omega)
  have hforce := sec3T8_lower_triangle_forcing hy8 p₀ R hdiag_y R (R : ℤ) 0
    (le_refl 0) (le_refl _) (by ring)
  have hpR : p₀ + vec2 (R : ℤ) 0 = lam • case2Vec r := by
    dsimp [p₀]; rw [add_assoc, ← vec2_add]; simp
  rw [hpR] at hforce
  have happ0 := happ ⟨0, by simp⟩
  simp only [add_zero, patternAt_apply, case2Config_ray_eq_t0000 r lam mu hmu] at happ0
  rw [hforce] at happ0
  exact absurd happ0 (by decide)

/-! ### Ramification and failure of strong irreducibility for `sec3T1`..`sec3T8` -/

/-- The Wang subshift induced by `sec3T1` is ramified. -/
theorem isRamified_sec3T1 : IsRamified (wangSubshift (sec3T1 : Set BicolorTile)) :=
  isRamified_wangSubshift_of_sec3T1_subset_sec3T8 Subset.rfl
    (Finset.coe_subset.mpr sec3T1_subset_sec3T8)

/-- The Wang subshift induced by `sec3T2` is ramified. -/
theorem isRamified_sec3T2 : IsRamified (wangSubshift (sec3T2 : Set BicolorTile)) :=
  isRamified_wangSubshift_of_sec3T1_subset_sec3T8 (Finset.coe_subset.mpr sec3T1_subset_sec3T2)
    (Finset.coe_subset.mpr sec3T2_subset_sec3T8)

/-- The Wang subshift induced by `sec3T3` is ramified. -/
theorem isRamified_sec3T3 : IsRamified (wangSubshift (sec3T3 : Set BicolorTile)) :=
  isRamified_wangSubshift_of_sec3T1_subset_sec3T8 (Finset.coe_subset.mpr sec3T1_subset_sec3T3)
    (Finset.coe_subset.mpr sec3T3_subset_sec3T8)

/-- The Wang subshift induced by `sec3T4` is ramified. -/
theorem isRamified_sec3T4 : IsRamified (wangSubshift (sec3T4 : Set BicolorTile)) :=
  isRamified_wangSubshift_of_sec3T4_subset_sec3T7 Subset.rfl
    (Finset.coe_subset.mpr sec3T4_subset_sec3T7)

/-- The Wang subshift induced by `sec3T5` is ramified. -/
theorem isRamified_sec3T5 : IsRamified (wangSubshift (sec3T5 : Set BicolorTile)) :=
  isRamified_wangSubshift_of_sec3T1_subset_sec3T8 (Finset.coe_subset.mpr sec3T1_subset_sec3T5)
    (Finset.coe_subset.mpr sec3T5_subset_sec3T8)

/-- The Wang subshift induced by `sec3T6` is ramified. -/
theorem isRamified_sec3T6 : IsRamified (wangSubshift (sec3T6 : Set BicolorTile)) :=
  isRamified_wangSubshift_of_sec3T1_subset_sec3T8 (Finset.coe_subset.mpr sec3T1_subset_sec3T6)
    (Finset.coe_subset.mpr sec3T6_subset_sec3T8)

/-- The Wang subshift induced by `sec3T7` is ramified. -/
theorem isRamified_sec3T7 : IsRamified (wangSubshift (sec3T7 : Set BicolorTile)) :=
  isRamified_wangSubshift_of_sec3T4_subset_sec3T7 (Finset.coe_subset.mpr sec3T4_subset_sec3T7)
    Subset.rfl

/-- The Wang subshift induced by `sec3T8` is ramified. -/
theorem isRamified_sec3T8 : IsRamified (wangSubshift (sec3T8 : Set BicolorTile)) :=
  isRamified_wangSubshift_of_sec3T1_subset_sec3T8 (Finset.coe_subset.mpr sec3T1_subset_sec3T8)
    Subset.rfl

/-- Every tileset in `sec3Tilesets` induces a ramified Wang subshift. -/
theorem isRamified_of_mem_sec3Tilesets {T : Finset BicolorTile} (hT : T ∈ sec3Tilesets) :
    IsRamified (wangSubshift (T : Set BicolorTile)) := by
  simp only [sec3Tilesets, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isRamified_sec3T1
  · exact isRamified_sec3T2
  · exact isRamified_sec3T3
  · exact isRamified_sec3T4
  · exact isRamified_sec3T5
  · exact isRamified_sec3T6
  · exact isRamified_sec3T7
  · exact isRamified_sec3T8

/-- The Wang subshift induced by `sec3T1` is not strongly irreducible. -/
theorem not_isStronglyIrreducible_sec3T1 :
    ¬ IsStronglyIrreducible (wangSubshift (sec3T1 : Set BicolorTile)) :=
  not_isStronglyIrreducible_of_isRamified isRamified_sec3T1

/-- The Wang subshift induced by `sec3T2` is not strongly irreducible. -/
theorem not_isStronglyIrreducible_sec3T2 :
    ¬ IsStronglyIrreducible (wangSubshift (sec3T2 : Set BicolorTile)) :=
  not_isStronglyIrreducible_of_isRamified isRamified_sec3T2

/-- The Wang subshift induced by `sec3T3` is not strongly irreducible. -/
theorem not_isStronglyIrreducible_sec3T3 :
    ¬ IsStronglyIrreducible (wangSubshift (sec3T3 : Set BicolorTile)) :=
  not_isStronglyIrreducible_of_isRamified isRamified_sec3T3

/-- The Wang subshift induced by `sec3T4` is not strongly irreducible. -/
theorem not_isStronglyIrreducible_sec3T4 :
    ¬ IsStronglyIrreducible (wangSubshift (sec3T4 : Set BicolorTile)) :=
  not_isStronglyIrreducible_of_isRamified isRamified_sec3T4

/-- The Wang subshift induced by `sec3T5` is not strongly irreducible. -/
theorem not_isStronglyIrreducible_sec3T5 :
    ¬ IsStronglyIrreducible (wangSubshift (sec3T5 : Set BicolorTile)) :=
  not_isStronglyIrreducible_of_isRamified isRamified_sec3T5

/-- The Wang subshift induced by `sec3T6` is not strongly irreducible. -/
theorem not_isStronglyIrreducible_sec3T6 :
    ¬ IsStronglyIrreducible (wangSubshift (sec3T6 : Set BicolorTile)) :=
  not_isStronglyIrreducible_of_isRamified isRamified_sec3T6

/-- The Wang subshift induced by `sec3T7` is not strongly irreducible. -/
theorem not_isStronglyIrreducible_sec3T7 :
    ¬ IsStronglyIrreducible (wangSubshift (sec3T7 : Set BicolorTile)) :=
  not_isStronglyIrreducible_of_isRamified isRamified_sec3T7

/-- The Wang subshift induced by `sec3T8` is not strongly irreducible. -/
theorem not_isStronglyIrreducible_sec3T8 :
    ¬ IsStronglyIrreducible (wangSubshift (sec3T8 : Set BicolorTile)) :=
  not_isStronglyIrreducible_of_isRamified isRamified_sec3T8

end Papers.arxiv_2411_08939
