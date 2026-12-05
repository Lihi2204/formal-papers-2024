module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirabel Hu, Daniel Sleator, and William
   Tsin, "Wythoff's Nim with Finite Alterations", arXiv:2408.02851,
   https://arxiv.org/abs/2408.02851. Original paper copyright (c) 2024 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs formalized in Lean 4; no endorsement by the original authors or licensors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.Beatty.Basic

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Altered Wythoff's Nim: Core Definitions, Beatty Characterization, and Column Structure

Foundational definitions and structural theorems for altered Wythoff's Nim games
(`arXiv:2408.02851`), where finitely many positions are prescribed as forced P/N positions
while all others follow the standard impartial game recurrence.

## Main declarations

* `WythoffNim.WythoffAlteration`, `WythoffAlteration.natural`, `WythoffAlteration.misere`,
  `WythoffAlteration.box`, `IsWythoffMove`, `isPPosition`, `pPositions`, `pPositionsInt`:
  altered games, legal moves, and recursive P/N evaluation.
* `WythoffNim.wythoffBeattySet`, `pPositions_natural_eq_wythoffBeattySet`,
  `wythoffBeatty_upper_eq_add`, `wythoffBeatty_step_cases`, `isPPosition_natural_swap`:
  Beatty characterization of natural Wythoff's Nim and `(1, 2)` / `(2, 3)` beam steps.
* `WythoffNim.isPPosition_misere_eq_natural_of_outside_box`, `pPositions_misere_inside_box`:
  misère Wythoff's Nim inside and outside `{0, 1, 2} × {0, 1, 2}`.
* `WythoffNim.IsBoundedBy`, `alterationWidth`, `alterationHeight`, `IsNaturalCol`,
  `isPPosition_diag_le_height_add_two_mul`, `exists_isPPosition_in_col`,
  `existsUnique_isPPosition_of_isNaturalCol`, `colP`: bounding box, `my + 2 * t` height
  bound, and natural-column uniqueness.
* `WythoffNim.rowCovered`, `diagCovered`, `isPPosition_succ_iff_of_isNaturalCol`,
  `usedDiags`, `lowerDiag`, `upperDiag`, `IsSaturated`, `columnString`,
  `isSaturated_natural`, `upperDiag_sub_lowerDiag_natural`: coverage arrays, diagonal bounds
  `ℓ_t` / `u_t`, saturation, column bitstrings, and natural game saturation.

## Source correspondence

Anchored to `arXiv:2408.02851`:
`introduction.tex` (lines 1–84), `basic-analysis.tex` (lines 10–69),
`properties.tex` (lines 29–32, 112–116), and `offset.tex` (lines 47–53, 124–125).

## Formalization Notes

None.
-/

@[expose] public section

namespace WythoffNim

/-! ## Altered Wythoff's Nim games and legal moves -/
section GameDef

/-- Finite alteration of Wythoff's Nim by disjoint sets `forcedP` and `forcedN`. -/
@[ext] structure WythoffAlteration where
  /-- Positions designated as forced P-positions. -/
  forcedP : Finset (ℕ × ℕ)
  /-- Positions designated as forced N-positions. -/
  forcedN : Finset (ℕ × ℕ)
  /-- Disjointness of forced P-positions and forced N-positions. -/
  disjoint : Disjoint forcedP forcedN

namespace WythoffAlteration
/-- Unaltered (natural) Wythoff's Nim (`forcedP = ∅`, `forcedN = ∅`). -/
def natural : WythoffAlteration := ⟨∅, ∅, Finset.disjoint_empty_left _⟩
/-- Misère Wythoff's Nim (`forcedN = {(0, 0)}`). -/
def misere : WythoffAlteration := ⟨∅, {(0, 0)}, Finset.disjoint_empty_left _⟩
/-- Box-altered Wythoff's Nim with `[0, a - 1] × [0, b - 1]` forced P-positions. -/
def box (a b : ℕ) : WythoffAlteration :=
  ⟨Finset.range a ×ˢ Finset.range b, ∅, Finset.disjoint_empty_right _⟩
@[simp] theorem forcedP_natural : natural.forcedP = ∅ := rfl
@[simp] theorem forcedN_natural : natural.forcedN = ∅ := rfl
@[simp] theorem forcedP_misere : misere.forcedP = ∅ := rfl
@[simp] theorem forcedN_misere : misere.forcedN = {(0, 0)} := rfl
@[simp] theorem forcedP_box (a b : ℕ) : (box a b).forcedP = Finset.range a ×ˢ Finset.range b := rfl
@[simp] theorem forcedN_box (a b : ℕ) : (box a b).forcedN = ∅ := rfl
/-- `box a 0` agrees with `natural`. -/
theorem box_zero_right (a : ℕ) : box a 0 = natural := by ext p <;> simp
/-- `box 0 b` agrees with `natural`. -/
theorem box_zero_left (b : ℕ) : box 0 b = natural := by ext p <;> simp
end WythoffAlteration

/-- One-step legal Wythoff's Nim move from `p` to `q`. -/
def IsWythoffMove (p q : ℕ × ℕ) : Prop :=
  (q.1 < p.1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 < p.2) ∨
    (∃ d : ℕ, 0 < d ∧ q.1 + d = p.1 ∧ q.2 + d = p.2)

/-- Definitional unfolding of `IsWythoffMove`. -/
theorem isWythoffMove_def (p q : ℕ × ℕ) : IsWythoffMove p q ↔ (q.1 < p.1 ∧ q.2 = p.2) ∨
    (q.1 = p.1 ∧ q.2 < p.2) ∨ (∃ d : ℕ, 0 < d ∧ q.1 + d = p.1 ∧ q.2 + d = p.2) := Iff.rfl

/-- Quantifier-free characterization of `IsWythoffMove`. -/
theorem isWythoffMove_iff_cases (p q : ℕ × ℕ) : IsWythoffMove p q ↔
    (q.1 < p.1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 < p.2) ∨
      (q.1 < p.1 ∧ q.2 < p.2 ∧ p.1 + q.2 = q.1 + p.2) := by
  constructor
  · rintro (h | h | ⟨d, hd, h1, h2⟩) <;> [exact Or.inl h; exact Or.inr (Or.inl h);
      exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)]
  · rintro (h | h | ⟨h1, h2, h3⟩) <;> [exact Or.inl h; exact Or.inr (Or.inl h);
      exact Or.inr (Or.inr ⟨p.1 - q.1, by omega, by omega, by omega⟩)]

/-- Decidability of `IsWythoffMove`. -/
instance instDecidableIsWythoffMove (p q : ℕ × ℕ) : Decidable (IsWythoffMove p q) :=
  decidable_of_iff _ (isWythoffMove_iff_cases p q).symm

/-- Every Wythoff move strictly decreases the total stone count `p.1 + p.2`. -/
theorem IsWythoffMove.sum_lt {p q : ℕ × ℕ} (h : IsWythoffMove p q) : q.1 + q.2 < p.1 + p.2 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨d, hd, h1, h2⟩ <;> omega

/-- A Wythoff move does not increase the first coordinate. -/
theorem IsWythoffMove.fst_le {p q : ℕ × ℕ} (h : IsWythoffMove p q) : q.1 ≤ p.1 := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨d, _, h1, _⟩ <;> omega

/-- A Wythoff move does not increase the second coordinate. -/
theorem IsWythoffMove.snd_le {p q : ℕ × ℕ} (h : IsWythoffMove p q) : q.2 ≤ p.2 := by
  rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨d, _, _, h2⟩ <;> omega

/-- A Wythoff move cannot leave a position unchanged. -/
theorem IsWythoffMove.ne {p q : ℕ × ℕ} (h : IsWythoffMove p q) : q ≠ p :=
  fun heq ↦ lt_irrefl _ (heq ▸ h.sum_lt)

/-- Swapping coordinates preserves `IsWythoffMove`. -/
theorem isWythoffMove_swap (p q : ℕ × ℕ) :
    IsWythoffMove (p.2, p.1) (q.2, q.1) ↔ IsWythoffMove p q := by
  simp only [isWythoffMove_iff_cases]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩) <;>
    [exact Or.inr (Or.inl ⟨h2, h1⟩); exact Or.inl ⟨h2, h1⟩;
      exact Or.inr (Or.inr ⟨h2, h1, by omega⟩); exact Or.inr (Or.inl ⟨h2, h1⟩);
      exact Or.inl ⟨h2, h1⟩; exact Or.inr (Or.inr ⟨h2, h1, by omega⟩)]

/-- Horizontal Wythoff move helper. -/
theorem isWythoffMove_left {x x' y : ℕ} (h : x' < x) : IsWythoffMove (x, y) (x', y) :=
  Or.inl ⟨h, rfl⟩

/-- Vertical Wythoff move helper. -/
theorem isWythoffMove_down {x y y' : ℕ} (h : y' < y) : IsWythoffMove (x, y) (x, y') :=
  Or.inr (Or.inl ⟨rfl, h⟩)

/-- Diagonal Wythoff move helper. -/
theorem isWythoffMove_diag {x y x' y' d : ℕ} (hd : 0 < d) (hx : x' + d = x) (hy : y' + d = y) :
    IsWythoffMove (x, y) (x', y') := Or.inr (Or.inr ⟨d, hd, hx, hy⟩)

/-- Characterization of moves from `(t + 1, y)` via earlier columns and lower rows. -/
theorem isWythoffMove_pair_succ_iff (t y : ℕ) (q : ℕ × ℕ) : IsWythoffMove (t + 1, y) q ↔
    (q.1 ≤ t ∧ q.2 = y) ∨ (q.1 = t + 1 ∧ q.2 < y) ∨
      (q.1 ≤ t ∧ 1 ≤ y ∧ q.2 + (t - q.1) = y - 1) := by
  rw [isWythoffMove_def]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨d, hd, h1, h2⟩) <;>
      [exact Or.inl ⟨by omega, h2⟩; exact Or.inr (Or.inl ⟨h1, h2⟩);
        exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)]
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩) <;>
      [exact Or.inl ⟨by omega, h2⟩; exact Or.inr (Or.inl ⟨h1, h2⟩);
        exact Or.inr (Or.inr ⟨t - q.1 + 1, by omega, by omega, by omega⟩)]

end GameDef

/-! ## Recursive P/N evaluation and P-position sets -/
section PPositions

/-- Recursive Boolean evaluation of P-positions in an altered Wythoff's Nim game `G`. -/
def isPPosition (G : WythoffAlteration) (p : ℕ × ℕ) : Bool :=
  if p ∈ G.forcedP then true
  else if p ∈ G.forcedN then false
  else
    ((List.finRange p.1).all fun x' ↦ !isPPosition G (x'.1, p.2)) &&
    ((List.finRange p.2).all fun y' ↦ !isPPosition G (p.1, y'.1)) &&
    ((List.finRange (min p.1 p.2)).all fun k ↦
      !isPPosition G (p.1 - (k.1 + 1), p.2 - (k.1 + 1)))
termination_by p.1 + p.2
decreasing_by all_goals omega

/-- Forced P-positions evaluate to `true`. -/
theorem isPPosition_of_mem_forcedP {G : WythoffAlteration} {p : ℕ × ℕ} (hp : p ∈ G.forcedP) :
    isPPosition G p = true := by rw [isPPosition]; simp [hp]

/-- Forced N-positions evaluate to `false`. -/
theorem isPPosition_of_mem_forcedN {G : WythoffAlteration} {p : ℕ × ℕ} (hp : p ∈ G.forcedN) :
    isPPosition G p = false := by
  have hpP : p ∉ G.forcedP := Finset.disjoint_right.1 G.disjoint hp
  rw [isPPosition]; simp [hpP, hp]

/-- Unaltered positions are P-positions iff all legal moves lead to N-positions. -/
theorem isPPosition_eq_true_iff_of_not_altered {G : WythoffAlteration} {p : ℕ × ℕ}
    (hpP : p ∉ G.forcedP) (hpN : p ∉ G.forcedN) :
    isPPosition G p = true ↔ ∀ q, IsWythoffMove p q → isPPosition G q = false := by
  rw [isPPosition]
  simp only [hpP, hpN, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, Fin.forall_iff, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hx, hy⟩, hd⟩ q hq
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨d, hd0, h1, h2⟩
    · rw [show q = (q.1, p.2) from Prod.ext rfl h2]; exact hx q.1 h1
    · rw [show q = (p.1, q.2) from Prod.ext h1 rfl]; exact hy q.2 h2
    · rw [show q = (p.1 - (d - 1 + 1), p.2 - (d - 1 + 1)) by ext <;> simp <;> omega]
      exact hd (d - 1) (by omega)
  · intro h
    refine ⟨⟨fun x' hx' ↦ h _ (isWythoffMove_left hx'),
      fun y' hy' ↦ h _ (isWythoffMove_down hy')⟩,
      fun k _ ↦ h _ (isWythoffMove_diag (Nat.succ_pos k) (by omega) (by omega))⟩

/-- Unaltered positions are N-positions iff some legal move leads to a P-position. -/
theorem isPPosition_eq_false_iff_of_not_altered {G : WythoffAlteration} {p : ℕ × ℕ}
    (hpP : p ∉ G.forcedP) (hpN : p ∉ G.forcedN) :
    isPPosition G p = false ↔ ∃ q, IsWythoffMove p q ∧ isPPosition G q = true := by
  have h := (isPPosition_eq_true_iff_of_not_altered hpP hpN).not
  push Not at h; simpa [Bool.not_eq_true] using h

/-- Any non-forced-P position with a move to a P-position is an N-position. -/
theorem isPPosition_eq_false_of_move_not_mem_forcedP {G : WythoffAlteration} {p q : ℕ × ℕ}
    (hpP : p ∉ G.forcedP) (hmv : IsWythoffMove p q) (hq : isPPosition G q = true) :
    isPPosition G p = false := by
  by_cases hpN : p ∈ G.forcedN
  · exact isPPosition_of_mem_forcedN hpN
  · exact (isPPosition_eq_false_iff_of_not_altered hpP hpN).2 ⟨q, hmv, hq⟩

/-- Characterization of P-positions in natural Wythoff's Nim. -/
theorem isPPosition_natural_eq_true_iff (p : ℕ × ℕ) :
    isPPosition WythoffAlteration.natural p = true ↔
      ∀ q, IsWythoffMove p q → isPPosition WythoffAlteration.natural q = false :=
  isPPosition_eq_true_iff_of_not_altered (by simp) (by simp)

/-- Characterization of N-positions in natural Wythoff's Nim. -/
theorem isPPosition_natural_eq_false_iff (p : ℕ × ℕ) :
    isPPosition WythoffAlteration.natural p = false ↔
      ∃ q, IsWythoffMove p q ∧ isPPosition WythoffAlteration.natural q = true :=
  isPPosition_eq_false_iff_of_not_altered (by simp) (by simp)

/-- The set of P-positions of `G` in `ℕ × ℕ`. -/
def pPositions (G : WythoffAlteration) : Set (ℕ × ℕ) := {p | isPPosition G p = true}

/-- Definitional unfolding of `pPositions`. -/
theorem pPositions_def (G : WythoffAlteration) :
    pPositions G = {p | isPPosition G p = true} := rfl

@[simp, grind =] theorem mem_pPositions_iff {G : WythoffAlteration} {p : ℕ × ℕ} :
    p ∈ pPositions G ↔ isPPosition G p = true := Iff.rfl

/-- The set of P-positions of `G` embedded into `ℤ × ℤ`. -/
def pPositionsInt (G : WythoffAlteration) : Set (ℤ × ℤ) :=
  {z | ∃ p ∈ pPositions G, z = ((p.1 : ℤ), (p.2 : ℤ))}

/-- Definitional unfolding of `pPositionsInt`. -/
theorem pPositionsInt_def (G : WythoffAlteration) :
    pPositionsInt G = {z | ∃ p ∈ pPositions G, z = ((p.1 : ℤ), (p.2 : ℤ))} := rfl

/-- Characterization of membership in `pPositionsInt`. -/
theorem mem_pPositionsInt_iff {G : WythoffAlteration} {z : ℤ × ℤ} :
    z ∈ pPositionsInt G ↔ ∃ p ∈ pPositions G, z = ((p.1 : ℤ), (p.2 : ℤ)) := Iff.rfl

/-- Membership of an integer cast `(p.1, p.2)` in `pPositionsInt G`. -/
theorem natCast_mem_pPositionsInt_iff {G : WythoffAlteration} {p : ℕ × ℕ} :
    ((p.1 : ℤ), (p.2 : ℤ)) ∈ pPositionsInt G ↔ p ∈ pPositions G := by
  simp only [mem_pPositionsInt_iff, Prod.ext_iff, Int.natCast_inj]
  exact ⟨fun ⟨q, hq, h1, h2⟩ ↦ Prod.ext h1.symm h2.symm ▸ hq, fun hp ↦ ⟨p, hp, rfl, rfl⟩⟩

end PPositions

/-! ## Natural Wythoff's Nim and Beatty pairs -/
section NaturalBeatty

/-- Complementary golden-ratio Beatty beams
`{(⌊n φ⌋, ⌊n φ²⌋) | n ≥ 0} ∪ {(⌊n φ²⌋, ⌊n φ⌋) | n ≥ 0}`. -/
def wythoffBeattySet : Set (ℕ × ℕ) :=
  {p | ∃ n : ℕ,
    p = (Beatty.natSeq Real.goldenRatio n, Beatty.natSeq (Real.goldenRatio ^ 2) n) ∨
      p = (Beatty.natSeq (Real.goldenRatio ^ 2) n, Beatty.natSeq Real.goldenRatio n)}

/-- Definitional unfolding of `wythoffBeattySet`. -/
theorem wythoffBeattySet_def : wythoffBeattySet =
    {p | ∃ n : ℕ,
      p = (Beatty.natSeq Real.goldenRatio n, Beatty.natSeq (Real.goldenRatio ^ 2) n) ∨
        p = (Beatty.natSeq (Real.goldenRatio ^ 2) n, Beatty.natSeq Real.goldenRatio n)} := rfl

/-- Characterization of membership in `wythoffBeattySet`. -/
theorem mem_wythoffBeattySet_iff {p : ℕ × ℕ} : p ∈ wythoffBeattySet ↔ ∃ n : ℕ,
    p = (Beatty.natSeq Real.goldenRatio n, Beatty.natSeq (Real.goldenRatio ^ 2) n) ∨
      p = (Beatty.natSeq (Real.goldenRatio ^ 2) n, Beatty.natSeq Real.goldenRatio n) := Iff.rfl

/-- `wythoffBeattySet` is invariant under coordinate swap. -/
theorem wythoffBeattySet_swap (p : ℕ × ℕ) :
    (p.2, p.1) ∈ wythoffBeattySet ↔ p ∈ wythoffBeattySet := by
  rcases p with ⟨x, y⟩; simp only [mem_wythoffBeattySet_iff, Prod.ext_iff]
  constructor <;> rintro ⟨n, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
    first | exact ⟨n, Or.inr ⟨h2, h1⟩⟩ | exact ⟨n, Or.inl ⟨h2, h1⟩⟩

/-- Upper beam shift identity `⌊n φ²⌋ = n + ⌊n φ⌋`. -/
theorem wythoffBeatty_upper_eq_add (n : ℕ) :
    Beatty.natSeq (Real.goldenRatio ^ 2) n = n + Beatty.natSeq Real.goldenRatio n := by
  rw [← Beatty.fraenkelBeta_one, Beatty.natSeq_fraenkelBeta, Beatty.fraenkelAlpha_one, one_mul,
    add_comm]

/-- Consecutive P-positions along the upper Wythoff beam differ by `(1, 2)` or `(2, 3)`. -/
theorem wythoffBeatty_step_cases (n : ℕ) :
    (Beatty.natSeq Real.goldenRatio (n + 1) = Beatty.natSeq Real.goldenRatio n + 1 ∧
        Beatty.natSeq (Real.goldenRatio ^ 2) (n + 1) =
          Beatty.natSeq (Real.goldenRatio ^ 2) n + 2) ∨
      (Beatty.natSeq Real.goldenRatio (n + 1) = Beatty.natSeq Real.goldenRatio n + 2 ∧
        Beatty.natSeq (Real.goldenRatio ^ 2) (n + 1) =
          Beatty.natSeq (Real.goldenRatio ^ 2) n + 3) := by
  set a := Beatty.natSeq Real.goldenRatio n
  set a' := Beatty.natSeq Real.goldenRatio (n + 1)
  have h1 := Real.one_lt_goldenRatio; have h2 := Real.goldenRatio_lt_two
  have hnn : 0 ≤ (n : ℝ) * Real.goldenRatio := mul_nonneg n.cast_nonneg (by linarith)
  have hnn' : 0 ≤ ((n + 1 : ℕ) : ℝ) * Real.goldenRatio :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hfl_le : (a : ℝ) ≤ (n : ℝ) * Real.goldenRatio := Nat.floor_le hnn
  have hfl_lt : (n : ℝ) * Real.goldenRatio < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  have ha_ge : a + 1 ≤ a' := by
    rw [show a' = ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ from rfl, Nat.le_floor_iff hnn']
    push_cast; linarith
  have ha_lt : a' < a + 3 := by
    rw [show a' = ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ from rfl, Nat.floor_lt hnn']
    push_cast; linarith
  have hu1 := wythoffBeatty_upper_eq_add n; have hu2 := wythoffBeatty_upper_eq_add (n + 1)
  rcases (by omega : a' = a + 1 ∨ a' = a + 2) with h | h <;>
    [exact Or.inl ⟨h, by omega⟩; exact Or.inr ⟨h, by omega⟩]

private lemma wythoffBeatty_index_lt {m n : ℕ}
    (hsum : Beatty.natSeq Real.goldenRatio m + Beatty.natSeq (Real.goldenRatio ^ 2) m <
      Beatty.natSeq Real.goldenRatio n + Beatty.natSeq (Real.goldenRatio ^ 2) n) : m < n := by
  have hrs := Beatty.holderConjugate_fraenkel 1
  have hα := Beatty.natSeq_strictMono hrs.lt; have hβ := Beatty.natSeq_strictMono hrs.symm.lt
  rw [Beatty.fraenkelAlpha_one] at hα; rw [Beatty.fraenkelBeta_one] at hβ
  by_contra hge; push Not at hge
  have h1 := hα.monotone hge; have h2 := hβ.monotone hge; omega

private lemma not_isWythoffMove_wythoffBeatty_left {n : ℕ} {q : ℕ × ℕ}
    (hq : q ∈ wythoffBeattySet) (hsum : q.1 + q.2 <
      Beatty.natSeq Real.goldenRatio n + Beatty.natSeq (Real.goldenRatio ^ 2) n) :
    ¬ IsWythoffMove
      (Beatty.natSeq Real.goldenRatio n, Beatty.natSeq (Real.goldenRatio ^ 2) n) q := by
  intro hmv
  have hrs := Beatty.holderConjugate_fraenkel 1
  have hdisj := Beatty.disjoint_natSeq_pos hrs (Beatty.irrational_fraenkelAlpha (le_refl 1))
  have hα := Beatty.natSeq_strictMono hrs.lt; have hβ := Beatty.natSeq_strictMono hrs.symm.lt
  rw [Beatty.fraenkelAlpha_one] at hα; rw [Beatty.fraenkelBeta_one] at hβ
  rcases hq with ⟨m, rfl | rfl⟩
  · have hmn : m < n := wythoffBeatty_index_lt (by simpa using hsum)
    rcases hmv with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, _, h1, h2⟩
    · exact (hβ hmn).ne h2
    · exact (hα hmn).ne h1
    · have := wythoffBeatty_upper_eq_add n; have := wythoffBeatty_upper_eq_add m; omega
  · have hmn : m < n := wythoffBeatty_index_lt (by dsimp only at hsum; omega)
    rcases hmv with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, _, h1, h2⟩
    · dsimp only at h2
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · rw [Beatty.natSeq_zero, ← Beatty.fraenkelBeta_one] at h2
        have := Beatty.natSeq_pos hrs.symm.lt.le (by omega : 0 < n); omega
      · have hc : Beatty.natSeq (Beatty.fraenkelAlpha 1) m =
            Beatty.natSeq (Beatty.fraenkelBeta 1) n := by
          rw [Beatty.fraenkelAlpha_one, Beatty.fraenkelBeta_one]; exact h2
        exact Set.disjoint_left.1 hdisj ⟨m, hm0, hc⟩ ⟨n, lt_trans hm0 hmn, rfl⟩
    · dsimp only at h1
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · rw [Beatty.natSeq_zero, ← Beatty.fraenkelAlpha_one] at h1
        have := Beatty.natSeq_pos hrs.lt.le (by omega : 0 < n); omega
      · have hc : Beatty.natSeq (Beatty.fraenkelAlpha 1) n =
            Beatty.natSeq (Beatty.fraenkelBeta 1) m := by
          rw [Beatty.fraenkelAlpha_one, Beatty.fraenkelBeta_one]; exact h1.symm
        exact Set.disjoint_left.1 hdisj ⟨n, lt_trans hm0 hmn, rfl⟩ ⟨m, hm0, hc.symm⟩
    · have := wythoffBeatty_upper_eq_add n; have := wythoffBeatty_upper_eq_add m; omega

private lemma exists_wythoffBeatty_move_of_le_of_notMem {x y : ℕ} (hxy : x ≤ y)
    (hnot : (x, y) ∉ wythoffBeattySet) : ∃ q ∈ wythoffBeattySet, IsWythoffMove (x, y) q := by
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · rcases Nat.eq_zero_or_pos y with rfl | hy0
    · exact False.elim (hnot ⟨0, Or.inl (Prod.ext
        (Beatty.natSeq_zero Real.goldenRatio).symm
        (Beatty.natSeq_zero (Real.goldenRatio ^ 2)).symm)⟩)
    · exact ⟨(0, 0), ⟨0, Or.inl (Prod.ext
        (Beatty.natSeq_zero Real.goldenRatio).symm
        (Beatty.natSeq_zero (Real.goldenRatio ^ 2)).symm)⟩, isWythoffMove_down hy0⟩
  · have hrs := Beatty.holderConjugate_fraenkel 1
    have hcov : x ∈ Beatty.natSeq (Beatty.fraenkelAlpha 1) '' Set.Ioi 0 ∪
        Beatty.natSeq (Beatty.fraenkelBeta 1) '' Set.Ioi 0 := by
      rw [Beatty.natSeq_pos_union hrs (Beatty.irrational_fraenkelAlpha (le_refl 1))]; exact hx0
    rcases hcov with ⟨n, hn0, hnx⟩ | ⟨n, hn0, hnx⟩
    · rw [Beatty.fraenkelAlpha_one] at hnx
      let b := Beatty.natSeq (Real.goldenRatio ^ 2) n
      have hne : y ≠ b := fun hyb ↦ hnot ⟨n, Or.inl (Prod.ext hnx.symm hyb)⟩
      rcases lt_or_gt_of_ne hne with hyb | hby
      · have hk : y - x < n := by have := wythoffBeatty_upper_eq_add n; omega
        have hα := Beatty.natSeq_strictMono hrs.lt; rw [Beatty.fraenkelAlpha_one] at hα
        have hα_lt : Beatty.natSeq Real.goldenRatio (y - x) <
            Beatty.natSeq Real.goldenRatio n := hα hk
        have hak_lt : Beatty.natSeq Real.goldenRatio (y - x) < x := hnx ▸ hα_lt
        have hbk := wythoffBeatty_upper_eq_add (y - x)
        exact ⟨_, ⟨y - x, Or.inl rfl⟩,
          isWythoffMove_diag (by omega : 0 < x - Beatty.natSeq Real.goldenRatio (y - x))
            (by omega) (by omega)⟩
      · exact ⟨(x, b), ⟨n, Or.inl (Prod.ext hnx.symm rfl)⟩, isWythoffMove_down hby⟩
    · rw [Beatty.fraenkelBeta_one] at hnx
      have hn_pos : 0 < n := hn0; have := wythoffBeatty_upper_eq_add n
      exact ⟨(x, Beatty.natSeq Real.goldenRatio n), ⟨n, Or.inr (Prod.ext hnx.symm rfl)⟩,
        isWythoffMove_down (by omega)⟩

/-- **Beatty characterization of natural Wythoff's Nim**: `pPositions WythoffAlteration.natural`
equals `wythoffBeattySet`. -/
theorem pPositions_natural_eq_wythoffBeattySet :
    pPositions WythoffAlteration.natural = wythoffBeattySet := by
  ext p; rw [mem_pPositions_iff]
  suffices h : ∀ s : ℕ, ∀ p : ℕ × ℕ, p.1 + p.2 = s →
      (isPPosition WythoffAlteration.natural p = true ↔ p ∈ wythoffBeattySet) from
    h (p.1 + p.2) p rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro p hp; rw [isPPosition_natural_eq_true_iff]
    constructor
    · intro hno; by_contra hnot
      have hmv : ∃ q ∈ wythoffBeattySet, IsWythoffMove p q := by
        rcases le_total p.1 p.2 with hle | hle
        · exact exists_wythoffBeatty_move_of_le_of_notMem hle hnot
        · obtain ⟨q, hq, hqmv⟩ :=
            exists_wythoffBeatty_move_of_le_of_notMem hle (by rwa [wythoffBeattySet_swap])
          exact ⟨(q.2, q.1), (wythoffBeattySet_swap q).2 hq,
            (isWythoffMove_swap p (q.2, q.1)).1 (by simpa using hqmv)⟩
      obtain ⟨q, hq, hqmv⟩ := hmv
      have hlt : q.1 + q.2 < s := by have := hqmv.sum_lt; omega
      have hqN := hno q hqmv; rw [(ih (q.1 + q.2) hlt q rfl).2 hq] at hqN; cases hqN
    · rintro ⟨n, rfl | rfl⟩ q hqmv <;>
        (have hlt : q.1 + q.2 < s := by have := hqmv.sum_lt; omega
         by_contra hqN
         have hqP : isPPosition WythoffAlteration.natural q = true := by
           cases hval : isPPosition WythoffAlteration.natural q <;> simp_all
         have hqB := (ih (q.1 + q.2) hlt q rfl).1 hqP)
      · exact not_isWythoffMove_wythoffBeatty_left hqB (by omega) hqmv
      · exact not_isWythoffMove_wythoffBeatty_left ((wythoffBeattySet_swap q).2 hqB)
          (by omega) ((isWythoffMove_swap _ _).2 hqmv)

/-- Natural Wythoff's Nim P-positions are symmetric in the two piles. -/
theorem isPPosition_natural_swap (p : ℕ × ℕ) :
    isPPosition WythoffAlteration.natural (p.2, p.1) =
      isPPosition WythoffAlteration.natural p := by
  apply Bool.eq_iff_iff.2
  rw [← mem_pPositions_iff, ← mem_pPositions_iff, pPositions_natural_eq_wythoffBeattySet,
    wythoffBeattySet_swap]

end NaturalBeatty

/-! ## Misère Wythoff's Nim example -/
section Misere

private lemma isPPosition_natural_lt_three {x y : ℕ} (hx : x < 3) (hy : y < 3) :
    isPPosition WythoffAlteration.natural (x, y) = true ↔
      (x, y) = (0, 0) ∨ (x, y) = (1, 2) ∨ (x, y) = (2, 1) := by
  rw [← mem_pPositions_iff, pPositions_natural_eq_wythoffBeattySet, mem_wythoffBeattySet_iff]
  obtain ⟨h0, h1, h2, _⟩ := Beatty.natSeq_fraenkelAlpha_one_values
  rw [Beatty.fraenkelAlpha_one] at h0 h1 h2
  have hb0 : Beatty.natSeq (Real.goldenRatio ^ 2) 0 = 0 := Beatty.natSeq_zero _
  have hb1 : Beatty.natSeq (Real.goldenRatio ^ 2) 1 = 2 := by
    rw [wythoffBeatty_upper_eq_add, h1]
  have hα := Beatty.natSeq_strictMono (Beatty.one_lt_fraenkelAlpha 1)
  rw [Beatty.fraenkelAlpha_one] at hα
  constructor
  · rintro ⟨n, hn | hn⟩
    · have hn2 : n < 2 := by
        by_contra hge; have := hα.monotone (by omega : 2 ≤ n)
        rcases Prod.ext_iff.1 hn with ⟨rfl, _⟩; omega
      interval_cases n <;> [exact Or.inl (by rw [hn, h0, hb0]);
        exact Or.inr (Or.inl (by rw [hn, h1, hb1]))]
    · have hn2 : n < 2 := by
        by_contra hge; have := hα.monotone (by omega : 2 ≤ n)
        rcases Prod.ext_iff.1 hn with ⟨_, rfl⟩; omega
      interval_cases n <;> [exact Or.inl (by rw [hn, h0, hb0]);
        exact Or.inr (Or.inr (by rw [hn, h1, hb1]))]
  · rintro (heq | heq | heq) <;>
      [exact ⟨0, Or.inl (by rw [heq, h0, hb0])⟩; exact ⟨1, Or.inl (by rw [heq, h1, hb1])⟩;
        exact ⟨1, Or.inr (by rw [heq, h1, hb1])⟩]

private lemma isPPosition_misere_lt_three {x y : ℕ} (hx : x < 3) (hy : y < 3) :
    isPPosition WythoffAlteration.misere (x, y) = true ↔
      (x, y) = (0, 1) ∨ (x, y) = (1, 0) ∨ (x, y) = (2, 2) := by
  have h00 : isPPosition WythoffAlteration.misere (0, 0) = false :=
    isPPosition_of_mem_forcedN (by simp)
  have h01 : isPPosition WythoffAlteration.misere (0, 1) = true := by
    rw [isPPosition_eq_true_iff_of_not_altered (by simp) (by simp)]
    rintro ⟨qx, qy⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨d, hd, h1, h2⟩) <;> try omega
    simpa [show qx = 0 by omega, show qy = 0 by omega] using h00
  have h10 : isPPosition WythoffAlteration.misere (1, 0) = true := by
    rw [isPPosition_eq_true_iff_of_not_altered (by simp) (by simp)]
    rintro ⟨qx, qy⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨d, hd, h1, h2⟩) <;> try omega
    simpa [show qx = 0 by omega, show qy = 0 by omega] using h00
  have h11 : isPPosition WythoffAlteration.misere (1, 1) = false :=
    isPPosition_eq_false_of_move_not_mem_forcedP (by simp) (isWythoffMove_left (by omega)) h01
  have h02 : isPPosition WythoffAlteration.misere (0, 2) = false :=
    isPPosition_eq_false_of_move_not_mem_forcedP (by simp) (isWythoffMove_down (by omega)) h01
  have h20 : isPPosition WythoffAlteration.misere (2, 0) = false :=
    isPPosition_eq_false_of_move_not_mem_forcedP (by simp) (isWythoffMove_left (by omega)) h10
  have h12 : isPPosition WythoffAlteration.misere (1, 2) = false :=
    isPPosition_eq_false_of_move_not_mem_forcedP (by simp)
      (isWythoffMove_diag (by omega : 0 < 1) rfl rfl) h01
  have h21 : isPPosition WythoffAlteration.misere (2, 1) = false :=
    isPPosition_eq_false_of_move_not_mem_forcedP (by simp)
      (isWythoffMove_diag (by omega : 0 < 1) rfl rfl) h10
  have h22 : isPPosition WythoffAlteration.misere (2, 2) = true := by
    rw [isPPosition_eq_true_iff_of_not_altered (by simp) (by simp)]
    rintro ⟨qx, qy⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨d, hd, h1, h2⟩)
    · interval_cases qx <;> simp_all
    · interval_cases qy <;> simp_all
    · have hd2 : d ≤ 2 := by omega
      interval_cases d <;> simp_all
  interval_cases x <;> interval_cases y <;> simp [h00, h01, h10, h11, h02, h20, h12, h21, h22]

/-- Inside `{0, 1, 2} × {0, 1, 2}`, misère P-positions are `{(0, 1), (1, 0), (2, 2)}` and
natural P-positions are `{(0, 0), (1, 2), (2, 1)}`. -/
theorem pPositions_misere_inside_box :
    (pPositions WythoffAlteration.misere ∩ {p | p.1 < 3 ∧ p.2 < 3} =
        {(0, 1), (1, 0), (2, 2)}) ∧
      (pPositions WythoffAlteration.natural ∩ {p | p.1 < 3 ∧ p.2 < 3} =
        {(0, 0), (1, 2), (2, 1)}) := by
  constructor <;> ext ⟨x, y⟩ <;> simp only [Set.mem_inter_iff, mem_pPositions_iff,
    Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  · exact ⟨fun ⟨hp, hx, hy⟩ ↦ (isPPosition_misere_lt_three hx hy).1 hp, fun h ↦ by
      rcases h with h | h | h <;> exact ⟨(isPPosition_misere_lt_three (by simp_all)
        (by simp_all)).2 (by simp_all), by simp_all, by simp_all⟩⟩
  · exact ⟨fun ⟨hp, hx, hy⟩ ↦ (isPPosition_natural_lt_three hx hy).1 hp, fun h ↦ by
      rcases h with h | h | h <;> exact ⟨(isPPosition_natural_lt_three (by simp_all)
        (by simp_all)).2 (by simp_all), by simp_all, by simp_all⟩⟩

private lemma box_move_transfer_nat {p q : ℕ × ℕ} (hp : 3 ≤ p.1 ∨ 3 ≤ p.2)
    (hmv : IsWythoffMove p q) (hq : q = (0, 1) ∨ q = (1, 0) ∨ q = (2, 2)) :
    ∃ q', IsWythoffMove p q' ∧ isPPosition WythoffAlteration.natural q' = true := by
  rcases p with ⟨px, py⟩
  have hnat : ∀ a b, (a, b) = (0, 0) ∨ (a, b) = (1, 2) ∨ (a, b) = (2, 1) →
      isPPosition WythoffAlteration.natural (a, b) = true := fun a b hab ↦
    (isPPosition_natural_lt_three
      (by rcases hab with h | h | h <;> rw [Prod.ext_iff] at h <;> omega)
      (by rcases hab with h | h | h <;> rw [Prod.ext_iff] at h <;> omega)).2 hab
  rcases hmv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨d, hd, h1, h2⟩ <;> rcases hq with rfl | rfl | rfl <;>
    dsimp only at h1 h2 hp
  · exact ⟨(2, 1), h2 ▸ isWythoffMove_left (by omega), hnat 2 1 (Or.inr (Or.inr rfl))⟩
  · exact ⟨(0, 0), h2 ▸ isWythoffMove_left (by omega), hnat 0 0 (Or.inl rfl)⟩
  · exact ⟨(1, 2), h2 ▸ isWythoffMove_left (by omega), hnat 1 2 (Or.inr (Or.inl rfl))⟩
  · exact ⟨(0, 0), h1 ▸ isWythoffMove_down (by omega), hnat 0 0 (Or.inl rfl)⟩
  · exact ⟨(1, 2), h1 ▸ isWythoffMove_down (by omega), hnat 1 2 (Or.inr (Or.inl rfl))⟩
  · exact ⟨(2, 1), h1 ▸ isWythoffMove_down (by omega), hnat 2 1 (Or.inr (Or.inr rfl))⟩
  · exact ⟨(1, 2), isWythoffMove_diag (by omega : 0 < d - 1) (by omega) (by omega),
      hnat 1 2 (Or.inr (Or.inl rfl))⟩
  · exact ⟨(2, 1), isWythoffMove_diag (by omega : 0 < d - 1) (by omega) (by omega),
      hnat 2 1 (Or.inr (Or.inr rfl))⟩
  · exact ⟨(0, 0), isWythoffMove_diag (by omega : 0 < d + 2) (by omega) (by omega),
      hnat 0 0 (Or.inl rfl)⟩

private lemma box_move_transfer_mis {p q : ℕ × ℕ} (hp : 3 ≤ p.1 ∨ 3 ≤ p.2)
    (hmv : IsWythoffMove p q) (hq : q = (0, 0) ∨ q = (1, 2) ∨ q = (2, 1)) :
    ∃ q', IsWythoffMove p q' ∧ isPPosition WythoffAlteration.misere q' = true := by
  rcases p with ⟨px, py⟩
  have hmis : ∀ a b, (a, b) = (0, 1) ∨ (a, b) = (1, 0) ∨ (a, b) = (2, 2) →
      isPPosition WythoffAlteration.misere (a, b) = true := fun a b hab ↦
    (isPPosition_misere_lt_three
      (by rcases hab with h | h | h <;> rw [Prod.ext_iff] at h <;> omega)
      (by rcases hab with h | h | h <;> rw [Prod.ext_iff] at h <;> omega)).2 hab
  rcases hmv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨d, hd, h1, h2⟩ <;> rcases hq with rfl | rfl | rfl <;>
    dsimp only at h1 h2 hp
  · exact ⟨(1, 0), h2 ▸ isWythoffMove_left (by omega), hmis 1 0 (Or.inr (Or.inl rfl))⟩
  · exact ⟨(2, 2), h2 ▸ isWythoffMove_left (by omega), hmis 2 2 (Or.inr (Or.inr rfl))⟩
  · exact ⟨(0, 1), h2 ▸ isWythoffMove_left (by omega), hmis 0 1 (Or.inl rfl)⟩
  · exact ⟨(0, 1), h1 ▸ isWythoffMove_down (by omega), hmis 0 1 (Or.inl rfl)⟩
  · exact ⟨(1, 0), h1 ▸ isWythoffMove_down (by omega), hmis 1 0 (Or.inr (Or.inl rfl))⟩
  · exact ⟨(2, 2), h1 ▸ isWythoffMove_down (by omega), hmis 2 2 (Or.inr (Or.inr rfl))⟩
  · exact ⟨(2, 2), isWythoffMove_diag (by omega : 0 < d - 2) (by omega) (by omega),
      hmis 2 2 (Or.inr (Or.inr rfl))⟩
  · exact ⟨(0, 1), isWythoffMove_diag (by omega : 0 < d + 1) (by omega) (by omega),
      hmis 0 1 (Or.inl rfl)⟩
  · exact ⟨(1, 0), isWythoffMove_diag (by omega : 0 < d + 1) (by omega) (by omega),
      hmis 1 0 (Or.inr (Or.inl rfl))⟩

/-- Outside `{0, 1, 2} × {0, 1, 2}`, misère Wythoff's Nim agrees with natural Wythoff's Nim. -/
theorem isPPosition_misere_eq_natural_of_outside_box {p : ℕ × ℕ} (hp : 3 ≤ p.1 ∨ 3 ≤ p.2) :
    isPPosition WythoffAlteration.misere p = isPPosition WythoffAlteration.natural p := by
  suffices h : ∀ s : ℕ, ∀ p : ℕ × ℕ, p.1 + p.2 = s → 3 ≤ p.1 ∨ 3 ≤ p.2 →
      isPPosition WythoffAlteration.misere p = isPPosition WythoffAlteration.natural p from
    h (p.1 + p.2) p rfl hp
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro p hsum hp
    have hpN : p ∉ WythoffAlteration.misere.forcedN := by
      simp only [WythoffAlteration.forcedN_misere, Finset.mem_singleton]; rintro rfl; omega
    have hnot_eq : (isPPosition WythoffAlteration.misere p = false) ↔
        (isPPosition WythoffAlteration.natural p = false) := by
      rw [isPPosition_eq_false_iff_of_not_altered (by simp) hpN, isPPosition_natural_eq_false_iff]
      constructor <;> rintro ⟨q, hmv, hq⟩
      · by_cases hq_out : 3 ≤ q.1 ∨ 3 ≤ q.2
        · have hlt : q.1 + q.2 < s := by have := hmv.sum_lt; omega
          exact ⟨q, hmv, (ih (q.1 + q.2) hlt q rfl hq_out) ▸ hq⟩
        · push Not at hq_out
          exact box_move_transfer_nat hp hmv ((isPPosition_misere_lt_three hq_out.1 hq_out.2).1 hq)
      · by_cases hq_out : 3 ≤ q.1 ∨ 3 ≤ q.2
        · have hlt : q.1 + q.2 < s := by have := hmv.sum_lt; omega
          exact ⟨q, hmv, (ih (q.1 + q.2) hlt q rfl hq_out).symm ▸ hq⟩
        · push Not at hq_out
          exact box_move_transfer_mis hp hmv ((isPPosition_natural_lt_three hq_out.1 hq_out.2).1 hq)
    cases hm : isPPosition WythoffAlteration.misere p <;>
      cases hn : isPPosition WythoffAlteration.natural p <;> simp_all

end Misere

/-! ## Bounding box, height bound, and natural columns -/
section BoundingBox

/-- Predicate asserting that all altered positions of `G` lie in `[0, mx - 1] × [0, my - 1]`. -/
def IsBoundedBy (G : WythoffAlteration) (mx my : ℕ) : Prop :=
  ∀ p ∈ G.forcedP ∪ G.forcedN, p.1 < mx ∧ p.2 < my

/-- Definitional unfolding of `IsBoundedBy`. -/
theorem isBoundedBy_def (G : WythoffAlteration) (mx my : ℕ) :
    IsBoundedBy G mx my ↔ ∀ p ∈ G.forcedP ∪ G.forcedN, p.1 < mx ∧ p.2 < my := Iff.rfl

/-- Strict width `m_x` of the bounding box containing all altered positions of `G`. -/
def alterationWidth (G : WythoffAlteration) : ℕ :=
  if (G.forcedP ∪ G.forcedN).Nonempty then (G.forcedP ∪ G.forcedN).sup Prod.fst + 1 else 0

/-- Strict height `m_y` of the bounding box containing all altered positions of `G`. -/
def alterationHeight (G : WythoffAlteration) : ℕ :=
  if (G.forcedP ∪ G.forcedN).Nonempty then (G.forcedP ∪ G.forcedN).sup Prod.snd + 1 else 0

/-- Definitional unfolding of `alterationWidth`. -/
theorem alterationWidth_def (G : WythoffAlteration) : alterationWidth G =
    if (G.forcedP ∪ G.forcedN).Nonempty then (G.forcedP ∪ G.forcedN).sup Prod.fst + 1 else 0 := rfl

/-- Definitional unfolding of `alterationHeight`. -/
theorem alterationHeight_def (G : WythoffAlteration) : alterationHeight G =
    if (G.forcedP ∪ G.forcedN).Nonempty then (G.forcedP ∪ G.forcedN).sup Prod.snd + 1 else 0 := rfl

private lemma sup_add_one_le_iff {s : Finset (ℕ × ℕ)} {f : ℕ × ℕ → ℕ} {m : ℕ} :
    (if s.Nonempty then s.sup f + 1 else 0) ≤ m ↔ ∀ p ∈ s, f p < m := by
  split_ifs with hne
  · refine ⟨fun h p hp ↦ by have := Finset.le_sup (f := f) hp; omega, fun h ↦ ?_⟩
    obtain ⟨p₀, hp₀⟩ := hne
    have hpos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (h p₀ hp₀)
    have hsup : s.sup f ≤ m - 1 := Finset.sup_le fun p hp ↦ Nat.le_pred_of_lt (h p hp)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]

/-- Characterization of `alterationWidth G ≤ mx`. -/
theorem alterationWidth_le_iff {G : WythoffAlteration} {mx : ℕ} :
    alterationWidth G ≤ mx ↔ ∀ p ∈ G.forcedP ∪ G.forcedN, p.1 < mx := sup_add_one_le_iff

/-- Characterization of `alterationHeight G ≤ my`. -/
theorem alterationHeight_le_iff {G : WythoffAlteration} {my : ℕ} :
    alterationHeight G ≤ my ↔ ∀ p ∈ G.forcedP ∪ G.forcedN, p.2 < my := sup_add_one_le_iff

/-- Equivalence between `IsBoundedBy G mx my` and width/height bounds. -/
theorem isBoundedBy_iff {G : WythoffAlteration} {mx my : ℕ} :
    IsBoundedBy G mx my ↔ alterationWidth G ≤ mx ∧ alterationHeight G ≤ my := by
  rw [IsBoundedBy, alterationWidth_le_iff, alterationHeight_le_iff]
  exact ⟨fun h ↦ ⟨fun p hp ↦ (h p hp).1, fun p hp ↦ (h p hp).2⟩,
    fun ⟨h1, h2⟩ p hp ↦ ⟨h1 p hp, h2 p hp⟩⟩

/-- Every altered game is bounded by `(alterationWidth G, alterationHeight G)`. -/
theorem isBoundedBy_alterationWidth_alterationHeight (G : WythoffAlteration) :
    IsBoundedBy G (alterationWidth G) (alterationHeight G) := isBoundedBy_iff.2 ⟨le_rfl, le_rfl⟩

@[simp] theorem alterationWidth_natural : alterationWidth WythoffAlteration.natural = 0 := by
  simp [alterationWidth]

@[simp] theorem alterationHeight_natural : alterationHeight WythoffAlteration.natural = 0 := by
  simp [alterationHeight]

/-- Width of a box alteration `box a b` (`0` when `b = 0`, else `a`). -/
theorem alterationWidth_box (a b : ℕ) :
    alterationWidth (WythoffAlteration.box a b) = if b = 0 then 0 else a := by
  split_ifs with hb
  · subst hb; rw [WythoffAlteration.box_zero_right, alterationWidth_natural]
  · apply le_antisymm (alterationWidth_le_iff.2 fun p hp ↦ by simp_all)
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact Nat.zero_le _
    · have hmem : (a - 1, 0) ∈
          (WythoffAlteration.box a b).forcedP ∪ (WythoffAlteration.box a b).forcedN := by
        simp only [WythoffAlteration.forcedP_box, WythoffAlteration.forcedN_box,
          Finset.union_empty, Finset.mem_product, Finset.mem_range]; exact ⟨by omega, by omega⟩
      have := (alterationWidth_le_iff.1 le_rfl) (a - 1, 0) hmem; omega

/-- Height of a box alteration `box a b` (`0` when `a = 0`, else `b`). -/
theorem alterationHeight_box (a b : ℕ) :
    alterationHeight (WythoffAlteration.box a b) = if a = 0 then 0 else b := by
  split_ifs with ha
  · subst ha; rw [WythoffAlteration.box_zero_left, alterationHeight_natural]
  · apply le_antisymm (alterationHeight_le_iff.2 fun p hp ↦ by simp_all)
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact Nat.zero_le _
    · have hmem : (0, b - 1) ∈
          (WythoffAlteration.box a b).forcedP ∪ (WythoffAlteration.box a b).forcedN := by
        simp only [WythoffAlteration.forcedP_box, WythoffAlteration.forcedN_box,
          Finset.union_empty, Finset.mem_product, Finset.mem_range]; exact ⟨by omega, by omega⟩
      have := (alterationHeight_le_iff.1 le_rfl) (0, b - 1) hmem; omega

/-- Width of a non-degenerate box alteration `box a b` with `0 < b`. -/
theorem alterationWidth_box_of_pos (a : ℕ) {b : ℕ} (hb : 0 < b) :
    alterationWidth (WythoffAlteration.box a b) = a := by simp [alterationWidth_box, hb.ne']

/-- Height of a non-degenerate box alteration `box a b` with `0 < a`. -/
theorem alterationHeight_box_of_pos {a : ℕ} (b : ℕ) (ha : 0 < a) :
    alterationHeight (WythoffAlteration.box a b) = b := by simp [alterationHeight_box, ha.ne']

/-- A column `t` is *natural* for `G` if `alterationWidth G ≤ t`. -/
def IsNaturalCol (G : WythoffAlteration) (t : ℕ) : Prop := alterationWidth G ≤ t

/-- Characterization of `IsNaturalCol G t`. -/
theorem isNaturalCol_iff {G : WythoffAlteration} {t : ℕ} :
    IsNaturalCol G t ↔ alterationWidth G ≤ t := Iff.rfl

/-- Natural columns are upward-closed. -/
theorem IsNaturalCol.mono {G : WythoffAlteration} {t₁ t₂ : ℕ}
    (ht : IsNaturalCol G t₁) (hle : t₁ ≤ t₂) : IsNaturalCol G t₂ := le_trans ht hle

/-- Every successor of a natural column is natural. -/
theorem IsNaturalCol.succ {G : WythoffAlteration} {t : ℕ} (ht : IsNaturalCol G t) :
    IsNaturalCol G (t + 1) := ht.mono (Nat.le_succ t)

/-- Every position in a natural column lies outside `G.forcedP`. -/
theorem not_mem_forcedP_of_isNaturalCol {G : WythoffAlteration} {t : ℕ}
    (ht : IsNaturalCol G t) (y : ℕ) : (t, y) ∉ G.forcedP :=
  fun h ↦ lt_irrefl t ((alterationWidth_le_iff.1 ht) (t, y) (Finset.mem_union_left _ h))

/-- Every position in a natural column lies outside `G.forcedN`. -/
theorem not_mem_forcedN_of_isNaturalCol {G : WythoffAlteration} {t : ℕ}
    (ht : IsNaturalCol G t) (y : ℕ) : (t, y) ∉ G.forcedN :=
  fun h ↦ lt_irrefl t ((alterationWidth_le_iff.1 ht) (t, y) (Finset.mem_union_right _ h))

private lemma isPPosition_le_height_add_two_mul_aux {G : WythoffAlteration} {mx my : ℕ}
    (hG : IsBoundedBy G mx my) : ∀ x y : ℕ, isPPosition G (x, y) = true → y ≤ my + 2 * x := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro y hP
    by_cases hmemP : (x, y) ∈ G.forcedP
    · have := (hG (x, y) (Finset.mem_union_left _ hmemP)).2; omega
    · by_contra hgt; push Not at hgt
      have hnot : (x, my + 2 * x) ∉ G.forcedP ∪ G.forcedN := fun hmem ↦ by
        have hlt := (hG (x, my + 2 * x) hmem).2; simp only at hlt; omega
      have hp0P : (x, my + 2 * x) ∉ G.forcedP := fun h ↦ hnot (Finset.mem_union_left _ h)
      have hp0N : (x, my + 2 * x) ∉ G.forcedN := fun h ↦ hnot (Finset.mem_union_right _ h)
      have hp0_false : isPPosition G (x, my + 2 * x) = false := by
        cases hval : isPPosition G (x, my + 2 * x) with
        | false => rfl
        | true =>
          have hN := isPPosition_eq_false_of_move_not_mem_forcedP hmemP
            (isWythoffMove_down hgt) hval
          rw [hP] at hN; cases hN
      rw [isPPosition_eq_false_iff_of_not_altered hp0P hp0N] at hp0_false
      obtain ⟨⟨x', y'⟩, hmv, hqP⟩ := hp0_false
      rcases hmv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨d, hd, h1, h2⟩
      · have := ih x' h1 y' hqP; simp only at h2; omega
      · dsimp only at h1 h2
        have hN := isPPosition_eq_false_of_move_not_mem_forcedP hmemP
          (h1 ▸ isWythoffMove_down (by omega)) hqP
        rw [hP] at hN; cases hN
      · have := ih x' (by omega) y' hqP; simp only at h1 h2; omega

/-- Diagonal height bound: if `IsBoundedBy G mx my`, then every P-position `(x, y)`
with `x ≤ t` satisfies `y + (t - x) ≤ my + 2 * t`. -/
theorem isPPosition_diag_le_height_add_two_mul {G : WythoffAlteration} {mx my t x y : ℕ}
    (hG : IsBoundedBy G mx my) (hx : x ≤ t) (hP : isPPosition G (x, y) = true) :
    y + (t - x) ≤ my + 2 * t := by
  have hy := isPPosition_le_height_add_two_mul_aux hG x y hP; omega

/-- Every P-position `(t, y)` in column `t` satisfies `y ≤ alterationHeight G + 2 * t`. -/
theorem isPPosition_col_le_height_add_two_mul {G : WythoffAlteration} {t y : ℕ}
    (hP : isPPosition G (t, y) = true) : y ≤ alterationHeight G + 2 * t := by
  simpa using isPPosition_diag_le_height_add_two_mul
    (isBoundedBy_alterationWidth_alterationHeight G) le_rfl hP

/-- Every column `t` contains a P-position of height `≤ my + 2 * t` when `IsBoundedBy G mx my`. -/
theorem exists_isPPosition_in_col_of_isBoundedBy {G : WythoffAlteration} {mx my : ℕ}
    (hG : IsBoundedBy G mx my) (t : ℕ) : ∃ y ≤ my + 2 * t, isPPosition G (t, y) = true := by
  by_cases htop : isPPosition G (t, my + 2 * t) = true
  · exact ⟨my + 2 * t, le_rfl, htop⟩
  · have hnot : (t, my + 2 * t) ∉ G.forcedP ∪ G.forcedN := fun hmem ↦ by
      have hlt := (hG (t, my + 2 * t) hmem).2; simp only at hlt; omega
    have hpP : (t, my + 2 * t) ∉ G.forcedP := fun h ↦ hnot (Finset.mem_union_left _ h)
    have hpN : (t, my + 2 * t) ∉ G.forcedN := fun h ↦ hnot (Finset.mem_union_right _ h)
    have hfalse : isPPosition G (t, my + 2 * t) = false := by
      cases hval : isPPosition G (t, my + 2 * t) <;> simp_all
    rw [isPPosition_eq_false_iff_of_not_altered hpP hpN] at hfalse
    obtain ⟨⟨x', y'⟩, hmv, hqP⟩ := hfalse
    rcases hmv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨d, hd, h1, h2⟩
    · have := isPPosition_le_height_add_two_mul_aux hG x' y' hqP; simp only at h2; omega
    · dsimp only at h1 h2; rw [h1] at hqP; exact ⟨y', by omega, hqP⟩
    · have := isPPosition_le_height_add_two_mul_aux hG x' y' hqP; simp only at h1 h2; omega

/-- Every column `t` contains at least one P-position of height `≤ alterationHeight G + 2 * t`. -/
theorem exists_isPPosition_in_col (G : WythoffAlteration) (t : ℕ) :
    ∃ y ≤ alterationHeight G + 2 * t, isPPosition G (t, y) = true :=
  exists_isPPosition_in_col_of_isBoundedBy (isBoundedBy_alterationWidth_alterationHeight G) t

/-- Every natural column contains a unique P-position. -/
theorem existsUnique_isPPosition_of_isNaturalCol {G : WythoffAlteration} {t : ℕ}
    (ht : IsNaturalCol G t) : ∃! y : ℕ, isPPosition G (t, y) = true := by
  obtain ⟨y, _, hy⟩ := exists_isPPosition_in_col G t
  refine ⟨y, hy, fun y' hy' ↦ ?_⟩
  rcases lt_trichotomy y' y with hlt | rfl | hgt
  · have hN := isPPosition_eq_false_of_move_not_mem_forcedP
      (not_mem_forcedP_of_isNaturalCol ht y) (isWythoffMove_down hlt) hy'
    rw [hy] at hN; cases hN
  · rfl
  · have hN := isPPosition_eq_false_of_move_not_mem_forcedP
      (not_mem_forcedP_of_isNaturalCol ht y') (isWythoffMove_down hgt) hy
    rw [hy'] at hN; cases hN

/-- Least row index of a P-position in column `t`; unique in a natural column. -/
def colP (G : WythoffAlteration) (t : ℕ) : ℕ := Nat.find (exists_isPPosition_in_col G t)

/-- Definitional unfolding of `colP`. -/
theorem colP_def (G : WythoffAlteration) (t : ℕ) :
    colP G t = Nat.find (exists_isPPosition_in_col G t) := rfl

/-- `colP G t` satisfies `colP G t ≤ alterationHeight G + 2 * t`. -/
theorem colP_le (G : WythoffAlteration) (t : ℕ) : colP G t ≤ alterationHeight G + 2 * t :=
  (Nat.find_spec (exists_isPPosition_in_col G t)).1

/-- `(t, colP G t)` is a P-position of `G`. -/
theorem isPPosition_colP (G : WythoffAlteration) (t : ℕ) : isPPosition G (t, colP G t) = true :=
  (Nat.find_spec (exists_isPPosition_in_col G t)).2

/-- `colP G t` is at most any P-position row in column `t`. -/
theorem colP_le_of_isPPosition {G : WythoffAlteration} {t y : ℕ}
    (hy : isPPosition G (t, y) = true) : colP G t ≤ y :=
  Nat.find_min' (exists_isPPosition_in_col G t) ⟨isPPosition_col_le_height_add_two_mul hy, hy⟩

/-- In a natural column `t`, `colP G t` equals any P-position row `y` in column `t`. -/
theorem colP_eq_of_isNaturalCol {G : WythoffAlteration} {t y : ℕ}
    (ht : IsNaturalCol G t) (hy : isPPosition G (t, y) = true) : colP G t = y := by
  obtain ⟨_, _, hy₀_uniq⟩ := existsUnique_isPPosition_of_isNaturalCol ht
  exact (hy₀_uniq (colP G t) (isPPosition_colP G t)).trans (hy₀_uniq y hy).symm

/-- In a natural column `t`, `(t, y)` is a P-position iff `y = colP G t`. -/
theorem isPPosition_iff_eq_colP_of_isNaturalCol {G : WythoffAlteration} {t y : ℕ}
    (ht : IsNaturalCol G t) : isPPosition G (t, y) = true ↔ y = colP G t :=
  ⟨fun hy ↦ (colP_eq_of_isNaturalCol ht hy).symm, fun hy ↦ hy ▸ isPPosition_colP G t⟩

end BoundingBox

/-! ## Row and diagonal coverage arrays, saturation, and column strings -/
section ColumnArrays

/-- `rowCovered G t y` is `true` iff some column `x ≤ t` has a P-position in row `y`. -/
def rowCovered (G : WythoffAlteration) (t y : ℕ) : Bool :=
  @decide (∃ x ∈ Finset.range (t + 1), isPPosition G (x, y) = true)
    Finset.decidableExistsAndFinset

/-- `diagCovered G t y` is `true` iff the slope-1 diagonal ending at `(t, y)` has a P-position. -/
def diagCovered (G : WythoffAlteration) (t y : ℕ) : Bool :=
  @decide (∃ x ∈ Finset.range (t + 1), t - x ≤ y ∧ isPPosition G (x, y - (t - x)) = true)
    Finset.decidableExistsAndFinset

/-- Definitional unfolding of `rowCovered`. -/
theorem rowCovered_def (G : WythoffAlteration) (t y : ℕ) : rowCovered G t y =
    @decide (∃ x ∈ Finset.range (t + 1), isPPosition G (x, y) = true)
      Finset.decidableExistsAndFinset := rfl

/-- Definitional unfolding of `diagCovered`. -/
theorem diagCovered_def (G : WythoffAlteration) (t y : ℕ) : diagCovered G t y =
    @decide (∃ x ∈ Finset.range (t + 1), t - x ≤ y ∧ isPPosition G (x, y - (t - x)) = true)
      Finset.decidableExistsAndFinset := rfl

/-- Characterization of `rowCovered G t y = true`. -/
theorem rowCovered_eq_true_iff {G : WythoffAlteration} {t y : ℕ} :
    rowCovered G t y = true ↔ ∃ x ≤ t, isPPosition G (x, y) = true := by
  rw [rowCovered_def, decide_eq_true_eq]; simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- Characterization of `rowCovered G t y = false`. -/
theorem rowCovered_eq_false_iff {G : WythoffAlteration} {t y : ℕ} :
    rowCovered G t y = false ↔ ∀ x ≤ t, isPPosition G (x, y) = false := by
  rw [← Bool.not_eq_true, rowCovered_eq_true_iff]; push Not; simp only [Bool.not_eq_true]

/-- Subtraction-free characterization of `diagCovered G t y = true`. -/
theorem diagCovered_eq_true_iff {G : WythoffAlteration} {t y : ℕ} :
    diagCovered G t y = true ↔
      ∃ x ≤ t, ∃ y' : ℕ, y' + (t - x) = y ∧ isPPosition G (x, y') = true := by
  rw [diagCovered_def, decide_eq_true_eq]; simp only [Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun ⟨x, hx, hle, hP⟩ ↦ ⟨x, hx, y - (t - x), Nat.sub_add_cancel hle, hP⟩,
    fun ⟨x, hx, y', hy', hP⟩ ↦ ⟨x, hx, by omega, by rwa [show y - (t - x) = y' by omega]⟩⟩

/-- Subtraction-free characterization of `diagCovered G t y = false`. -/
theorem diagCovered_eq_false_iff {G : WythoffAlteration} {t y : ℕ} :
    diagCovered G t y = false ↔
      ∀ x ≤ t, ∀ y' : ℕ, y' + (t - x) = y → isPPosition G (x, y') = false := by
  rw [← Bool.not_eq_true, diagCovered_eq_true_iff]; push Not; simp only [Bool.not_eq_true]

@[simp] theorem rowCovered_zero (G : WythoffAlteration) (y : ℕ) :
    rowCovered G 0 y = isPPosition G (0, y) := by
  apply Bool.eq_iff_iff.2; simp [rowCovered_eq_true_iff]

/-- Update recurrence for `rowCovered` when advancing from column `t` to `t + 1`. -/
theorem rowCovered_succ (G : WythoffAlteration) (t y : ℕ) :
    rowCovered G (t + 1) y = (rowCovered G t y || isPPosition G (t + 1, y)) := by
  apply Bool.eq_iff_iff.2; simp only [Bool.or_eq_true, rowCovered_eq_true_iff]
  exact ⟨fun ⟨x, hx, hP⟩ ↦ by
      rcases Nat.le_succ_iff.1 hx with h | rfl
      · exact Or.inl ⟨x, h, hP⟩
      · exact Or.inr hP,
    fun h ↦ h.elim (fun ⟨x, hx, hP⟩ ↦ ⟨x, Nat.le_succ_of_le hx, hP⟩)
      (fun hP ↦ ⟨t + 1, le_rfl, hP⟩)⟩

/-- Monotonicity of `rowCovered` in the column index `t`. -/
theorem rowCovered_mono {G : WythoffAlteration} {t₁ t₂ y : ℕ} (hle : t₁ ≤ t₂)
    (h : rowCovered G t₁ y = true) : rowCovered G t₂ y = true := by
  rw [rowCovered_eq_true_iff] at h ⊢; obtain ⟨x, hx, hP⟩ := h; exact ⟨x, hx.trans hle, hP⟩

@[simp] theorem diagCovered_zero (G : WythoffAlteration) (y : ℕ) :
    diagCovered G 0 y = isPPosition G (0, y) := by
  apply Bool.eq_iff_iff.2; simp [diagCovered_eq_true_iff]

@[simp] theorem diagCovered_succ_zero (G : WythoffAlteration) (t : ℕ) :
    diagCovered G (t + 1) 0 = isPPosition G (t + 1, 0) := by
  apply Bool.eq_iff_iff.2; rw [diagCovered_eq_true_iff]
  exact ⟨fun ⟨x, hx, y', hy', hP⟩ ↦ by
    have : x = t + 1 := by omega
    have : y' = 0 := by omega
    simpa [‹x = t + 1›, ‹y' = 0›] using hP, fun hP ↦ ⟨t + 1, le_rfl, 0, by simp, hP⟩⟩

/-- Shift-and-update recurrence for `diagCovered` when advancing from column `t` to `t + 1`. -/
theorem diagCovered_succ_succ (G : WythoffAlteration) (t y : ℕ) :
    diagCovered G (t + 1) (y + 1) = (diagCovered G t y || isPPosition G (t + 1, y + 1)) := by
  apply Bool.eq_iff_iff.2; simp only [Bool.or_eq_true, diagCovered_eq_true_iff]
  constructor
  · rintro ⟨x, hx, y', hy', hP⟩
    rcases Nat.le_succ_iff.1 hx with hle | rfl
    · exact Or.inl ⟨x, hle, y', by omega, hP⟩
    · exact Or.inr (by rwa [show y' = y + 1 by omega] at hP)
  · rintro (⟨x, hx, y', hy', hP⟩ | hP)
    · exact ⟨x, Nat.le_succ_of_le hx, y', by omega, hP⟩
    · exact ⟨t + 1, le_rfl, y + 1, by simp, hP⟩

/-- Any diagonal index `y > alterationHeight G + 2 * t` is uncovered at column `t`. -/
theorem diagCovered_eq_false_of_gt {G : WythoffAlteration} {t y : ℕ}
    (hy : alterationHeight G + 2 * t < y) : diagCovered G t y = false := by
  rw [diagCovered_eq_false_iff]; intro x hx y' hy'; by_contra hP
  have hP' : isPPosition G (x, y') = true := by cases hval : isPPosition G (x, y') <;> simp_all
  have := isPPosition_diag_le_height_add_two_mul
    (isBoundedBy_alterationWidth_alterationHeight G) hx hP'
  omega

/-- Any P-position `(t, y)` covers diagonal `y` at column `t`. -/
theorem diagCovered_of_isPPosition {G : WythoffAlteration} {t y : ℕ}
    (hP : isPPosition G (t, y) = true) : diagCovered G t y = true :=
  diagCovered_eq_true_iff.2 ⟨t, le_rfl, y, by simp, hP⟩

/-- The diagonal through `(t, colP G t)` is covered at column `t`. -/
theorem diagCovered_colP (G : WythoffAlteration) (t : ℕ) : diagCovered G t (colP G t) = true :=
  diagCovered_of_isPPosition (isPPosition_colP G t)

private lemma row_and_diag_uncovered_iff_moves_le {G : WythoffAlteration} {t y : ℕ} :
    (rowCovered G t y = false ∧ (y = 0 ∨ diagCovered G t (y - 1) = false)) ↔
      ∀ q : ℕ × ℕ, IsWythoffMove (t + 1, y) q → q.1 ≤ t → isPPosition G q = false := by
  rw [rowCovered_eq_false_iff]
  constructor
  · rintro ⟨hrow, hdiag⟩ ⟨qx, qy⟩ hmv hqx
    rw [isWythoffMove_pair_succ_iff] at hmv
    rcases hmv with ⟨hx, rfl⟩ | ⟨hx, _⟩ | ⟨hx, hy1, hsum⟩
    · exact hrow qx hx
    · omega
    · rcases hdiag with rfl | hdiag <;>
        [omega; exact (diagCovered_eq_false_iff.1 hdiag) qx hx qy hsum]
  · intro h
    refine ⟨fun x hx ↦ h (x, y) (isWythoffMove_left (by omega)) hx, ?_⟩
    rcases Nat.eq_zero_or_pos y with rfl | hy0
    · exact Or.inl rfl
    · right; rw [diagCovered_eq_false_iff]; intro x hx y' hy'
      exact h (x, y') (isWythoffMove_diag (by omega : 0 < t - x + 1) (by omega) (by omega)) hx

private lemma row_and_diag_uncovered_of_isPPosition_succ {G : WythoffAlteration} {t y : ℕ}
    (ht : IsNaturalCol G (t + 1)) (hP : isPPosition G (t + 1, y) = true) :
    rowCovered G t y = false ∧ (y = 0 ∨ diagCovered G t (y - 1) = false) := by
  rw [isPPosition_eq_true_iff_of_not_altered (not_mem_forcedP_of_isNaturalCol ht y)
    (not_mem_forcedN_of_isNaturalCol ht y)] at hP
  exact row_and_diag_uncovered_iff_moves_le.2 (fun q hmv _ ↦ hP q hmv)

private lemma not_move_succ_of_prev_not_uncovered {G : WythoffAlteration} {t y : ℕ}
    (ht : IsNaturalCol G (t + 1))
    (hprev : ∀ y' < y, ¬ (rowCovered G t y' = false ∧ (y' = 0 ∨ diagCovered G t (y' - 1) = false)))
    {q : ℕ × ℕ} (hmv : IsWythoffMove (t + 1, y) q) (hqx : t < q.1) :
    isPPosition G q = false := by
  have hq1 : q.1 = t + 1 := by have := hmv.fst_le; omega
  have hq2 : q.2 < y := by
    rw [isWythoffMove_pair_succ_iff] at hmv; rcases hmv with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
  by_contra hq_true
  have hq_t : isPPosition G (t + 1, q.2) = true := by
    have hq_eq : q = (t + 1, q.2) := Prod.ext hq1 rfl
    rw [← hq_eq]; cases hval : isPPosition G q <;> [exact (hq_true hval).elim; rfl]
  exact hprev q.2 hq2 (row_and_diag_uncovered_of_isPPosition_succ ht hq_t)

/-- Characterization of the P-position in a natural successor column `t + 1`. -/
theorem isPPosition_succ_iff_of_isNaturalCol {G : WythoffAlteration} {t y : ℕ}
    (ht : IsNaturalCol G (t + 1)) :
    isPPosition G (t + 1, y) = true ↔
      (rowCovered G t y = false ∧ (y = 0 ∨ diagCovered G t (y - 1) = false)) ∧
        ∀ y' < y, ¬ (rowCovered G t y' = false ∧ (y' = 0 ∨ diagCovered G t (y' - 1) = false)) := by
  constructor
  · intro hP
    refine ⟨row_and_diag_uncovered_of_isPPosition_succ ht hP, fun y' hy' hcand ↦ ?_⟩
    classical
    have hex : ∃ z, rowCovered G t z = false ∧ (z = 0 ∨ diagCovered G t (z - 1) = false) :=
      ⟨y', hcand⟩
    let z₀ := Nat.find hex
    have hz₀_P : isPPosition G (t + 1, z₀) = true := by
      rw [isPPosition_eq_true_iff_of_not_altered (not_mem_forcedP_of_isNaturalCol ht z₀)
        (not_mem_forcedN_of_isNaturalCol ht z₀)]
      intro q hmv
      rcases le_or_gt q.1 t with hqx | hqx
      · exact row_and_diag_uncovered_iff_moves_le.1 (Nat.find_spec hex) q hmv hqx
      · exact not_move_succ_of_prev_not_uncovered ht (fun _ ↦ Nat.find_min hex) hmv hqx
    have hcontra := isPPosition_eq_false_of_move_not_mem_forcedP
      (not_mem_forcedP_of_isNaturalCol ht y)
      (isWythoffMove_down (lt_of_le_of_lt (Nat.find_min' hex hcand) hy')) hz₀_P
    rw [hP] at hcontra; cases hcontra
  · rintro ⟨hcur, hprev⟩
    rw [isPPosition_eq_true_iff_of_not_altered (not_mem_forcedP_of_isNaturalCol ht y)
      (not_mem_forcedN_of_isNaturalCol ht y)]
    intro q hmv
    rcases le_or_gt q.1 t with hqx | hqx
    · exact row_and_diag_uncovered_iff_moves_le.1 hcur q hmv hqx
    · exact not_move_succ_of_prev_not_uncovered ht hprev hmv hqx

/-- Finite set of covered diagonal intercepts at column `t`. -/
def usedDiags (G : WythoffAlteration) (t : ℕ) : Finset ℕ :=
  (Finset.range (alterationHeight G + 2 * t + 1)).filter (fun y ↦ diagCovered G t y = true)

/-- Definitional unfolding of `usedDiags`. -/
theorem usedDiags_def (G : WythoffAlteration) (t : ℕ) : usedDiags G t =
    (Finset.range (alterationHeight G + 2 * t + 1)).filter (fun y ↦ diagCovered G t y = true) :=
  rfl

/-- `usedDiags G t` is always nonempty because `colP G t` covers a diagonal. -/
theorem usedDiags_nonempty (G : WythoffAlteration) (t : ℕ) : (usedDiags G t).Nonempty :=
  ⟨colP G t, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := colP_le G t; omega),
    diagCovered_colP G t⟩⟩

@[simp] theorem mem_usedDiags_iff {G : WythoffAlteration} {t y : ℕ} :
    y ∈ usedDiags G t ↔ diagCovered G t y = true := by
  rw [usedDiags_def, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  by_contra hge
  have hf := diagCovered_eq_false_of_gt (by omega : alterationHeight G + 2 * t < y)
  rw [hf] at h; cases h

/-- The lowest covered diagonal intercept `ℓ_t` at column `t`. -/
def lowerDiag (G : WythoffAlteration) (t : ℕ) : ℕ :=
  (usedDiags G t).min' (usedDiags_nonempty G t)

/-- The highest covered diagonal intercept `u_t` at column `t`. -/
def upperDiag (G : WythoffAlteration) (t : ℕ) : ℕ :=
  (usedDiags G t).max' (usedDiags_nonempty G t)

/-- Definitional unfolding of `lowerDiag`. -/
theorem lowerDiag_def (G : WythoffAlteration) (t : ℕ) :
    lowerDiag G t = (usedDiags G t).min' (usedDiags_nonempty G t) := rfl

/-- Definitional unfolding of `upperDiag`. -/
theorem upperDiag_def (G : WythoffAlteration) (t : ℕ) :
    upperDiag G t = (usedDiags G t).max' (usedDiags_nonempty G t) := rfl

/-- `lowerDiag G t` is covered at column `t`. -/
theorem diagCovered_lowerDiag (G : WythoffAlteration) (t : ℕ) :
    diagCovered G t (lowerDiag G t) = true := mem_usedDiags_iff.1 (Finset.min'_mem _ _)

/-- `upperDiag G t` is covered at column `t`. -/
theorem diagCovered_upperDiag (G : WythoffAlteration) (t : ℕ) :
    diagCovered G t (upperDiag G t) = true := mem_usedDiags_iff.1 (Finset.max'_mem _ _)

/-- Any covered diagonal at column `t` is at least `lowerDiag G t`. -/
theorem lowerDiag_le_of_diagCovered {G : WythoffAlteration} {t y : ℕ}
    (hy : diagCovered G t y = true) : lowerDiag G t ≤ y :=
  Finset.min'_le _ _ (mem_usedDiags_iff.2 hy)

/-- Any covered diagonal at column `t` is at most `upperDiag G t`. -/
theorem le_upperDiag_of_diagCovered {G : WythoffAlteration} {t y : ℕ}
    (hy : diagCovered G t y = true) : y ≤ upperDiag G t :=
  Finset.le_max' _ _ (mem_usedDiags_iff.2 hy)

/-- `lowerDiag G t ≤ upperDiag G t` for all games `G` and columns `t`. -/
theorem lowerDiag_le_upperDiag (G : WythoffAlteration) (t : ℕ) :
    lowerDiag G t ≤ upperDiag G t := lowerDiag_le_of_diagCovered (diagCovered_upperDiag G t)

/-- Diagonals strictly below `lowerDiag G t` are uncovered at column `t`. -/
theorem diagCovered_eq_false_of_lt_lowerDiag {G : WythoffAlteration} {t y : ℕ}
    (hy : y < lowerDiag G t) : diagCovered G t y = false := by
  by_contra h
  have ht : diagCovered G t y = true := by cases hval : diagCovered G t y <;> simp_all
  have := lowerDiag_le_of_diagCovered ht; omega

/-- Diagonals strictly above `upperDiag G t` are uncovered at column `t`. -/
theorem diagCovered_eq_false_of_upperDiag_lt {G : WythoffAlteration} {t y : ℕ}
    (hy : upperDiag G t < y) : diagCovered G t y = false := by
  by_contra h
  have ht : diagCovered G t y = true := by cases hval : diagCovered G t y <;> simp_all
  have := le_upperDiag_of_diagCovered ht; omega

/-- `lowerDiag G t ≤ colP G t`. -/
theorem lowerDiag_le_colP (G : WythoffAlteration) (t : ℕ) : lowerDiag G t ≤ colP G t :=
  lowerDiag_le_of_diagCovered (diagCovered_colP G t)

/-- `colP G t ≤ upperDiag G t`. -/
theorem colP_le_upperDiag (G : WythoffAlteration) (t : ℕ) : colP G t ≤ upperDiag G t :=
  le_upperDiag_of_diagCovered (diagCovered_colP G t)

/-- Every row strictly above `upperDiag G t` is uncovered in `rowCovered G t`. -/
theorem rowCovered_eq_false_of_upperDiag_lt {G : WythoffAlteration} {t y : ℕ}
    (hy : upperDiag G t < y) : rowCovered G t y = false := by
  rw [rowCovered_eq_false_iff]; intro x hx; by_contra hP
  have hP' : isPPosition G (x, y) = true := by cases hval : isPPosition G (x, y) <;> simp_all
  have := le_upperDiag_of_diagCovered (diagCovered_eq_true_iff.2 ⟨x, hx, y, rfl, hP'⟩); omega

/-- Column `t` is *saturated* when every diagonal in `[lowerDiag G t, upperDiag G t]` is covered. -/
def IsSaturated (G : WythoffAlteration) (t : ℕ) : Prop :=
  ∀ y : ℕ, diagCovered G t y = true ↔ lowerDiag G t ≤ y ∧ y ≤ upperDiag G t

/-- Definitional unfolding of `IsSaturated`. -/
theorem isSaturated_def (G : WythoffAlteration) (t : ℕ) :
    IsSaturated G t ↔ ∀ y : ℕ, diagCovered G t y = true ↔ lowerDiag G t ≤ y ∧ y ≤ upperDiag G t :=
  Iff.rfl

/-- Simplified characterization of `IsSaturated G t`. -/
theorem isSaturated_iff {G : WythoffAlteration} {t : ℕ} :
    IsSaturated G t ↔
      ∀ y : ℕ, lowerDiag G t ≤ y → y ≤ upperDiag G t → diagCovered G t y = true :=
  ⟨fun h y hlo hhi ↦ (h y).2 ⟨hlo, hhi⟩,
    fun h y ↦ ⟨fun hy ↦ ⟨lowerDiag_le_of_diagCovered hy, le_upperDiag_of_diagCovered hy⟩,
      fun ⟨hlo, hhi⟩ ↦ h y hlo hhi⟩⟩

/-- The column bitstring `S_t = [rowCovered G t (ℓ_t), ..., rowCovered G t (u_t)]`. -/
def columnString (G : WythoffAlteration) (t : ℕ) : List Bool :=
  (List.range (upperDiag G t - lowerDiag G t + 1)).map
    (fun i ↦ rowCovered G t (lowerDiag G t + i))

/-- Definitional unfolding of `columnString`. -/
theorem columnString_def (G : WythoffAlteration) (t : ℕ) : columnString G t =
    (List.range (upperDiag G t - lowerDiag G t + 1)).map
      (fun i ↦ rowCovered G t (lowerDiag G t + i)) := rfl

@[simp] theorem length_columnString (G : WythoffAlteration) (t : ℕ) :
    (columnString G t).length = upperDiag G t - lowerDiag G t + 1 := by simp [columnString]

/-- `columnString G t` is always nonempty. -/
theorem columnString_ne_nil (G : WythoffAlteration) (t : ℕ) : columnString G t ≠ [] := by
  intro h; have hlen := length_columnString G t; rw [h] at hlen; simp at hlen

/-- Indexing `columnString G t` at offset `i`. -/
theorem getElem?_columnString (G : WythoffAlteration) (t i : ℕ) : (columnString G t)[i]? =
    if i ≤ upperDiag G t - lowerDiag G t then some (rowCovered G t (lowerDiag G t + i))
    else none := by
  rcases le_or_gt i (upperDiag G t - lowerDiag G t) with hi | hi
  · have hlt : i < (columnString G t).length := by rw [length_columnString]; omega
    simp only [hi, ↓reduceIte, List.getElem?_eq_getElem hlt]; congr 1; simp [columnString_def]
  · have hle : (columnString G t).length ≤ i := by rw [length_columnString]; omega
    simp only [show ¬ i ≤ upperDiag G t - lowerDiag G t by omega, ↓reduceIte,
      List.getElem?_eq_none hle]

/-- Totalized-safe indexing of `columnString G t` within bounds. -/
theorem getElem_columnString {G : WythoffAlteration} {t i : ℕ}
    (hi : i < (columnString G t).length) :
    (columnString G t)[i] = rowCovered G t (lowerDiag G t + i) := by simp [columnString_def]

/-- Head bit of `columnString G t`, equal to `rowCovered G t (lowerDiag G t)`. -/
theorem head?_columnString (G : WythoffAlteration) (t : ℕ) :
    (columnString G t).head? = some (rowCovered G t (lowerDiag G t)) := by
  rw [List.head?_eq_getElem?, getElem?_columnString]; simp

private lemma lower_upper_of_diag_iff {G : WythoffAlteration} {t a b : ℕ} (hab : a ≤ b)
    (hiff : ∀ y, diagCovered G t y = true ↔ a ≤ y ∧ y ≤ b) :
    lowerDiag G t = a ∧ upperDiag G t = b :=
  ⟨le_antisymm (lowerDiag_le_of_diagCovered ((hiff a).2 ⟨le_rfl, hab⟩))
      ((hiff (lowerDiag G t)).1 (diagCovered_lowerDiag G t)).1,
    le_antisymm ((hiff (upperDiag G t)).1 (diagCovered_upperDiag G t)).2
      (le_upperDiag_of_diagCovered ((hiff b).2 ⟨hab, le_rfl⟩))⟩

private lemma isPPosition_natural_zero_zero :
    isPPosition WythoffAlteration.natural (0, 0) = true := by
  rw [isPPosition_natural_eq_true_iff]; intro q hq; exfalso; have := hq.sum_lt; omega

private lemma diagCovered_natural_zero_iff (y : ℕ) :
    diagCovered WythoffAlteration.natural 0 y = true ↔ 0 ≤ y ∧ y ≤ 0 := by
  have hcol : colP WythoffAlteration.natural 0 = 0 :=
    colP_eq_of_isNaturalCol (by simp [IsNaturalCol]) isPPosition_natural_zero_zero
  rw [diagCovered_zero, isPPosition_iff_eq_colP_of_isNaturalCol (by simp [IsNaturalCol]), hcol]
  omega

@[simp] theorem lowerDiag_natural_zero : lowerDiag WythoffAlteration.natural 0 = 0 :=
  (lower_upper_of_diag_iff (le_refl 0) diagCovered_natural_zero_iff).1

@[simp] theorem upperDiag_natural_zero : upperDiag WythoffAlteration.natural 0 = 0 :=
  (lower_upper_of_diag_iff (le_refl 0) diagCovered_natural_zero_iff).2

@[simp] theorem columnString_natural_zero : columnString WythoffAlteration.natural 0 = [true] := by
  simp [columnString_def, isPPosition_natural_zero_zero]

private lemma natural_saturated_advance {t a b : ℕ} (hab : a ≤ b)
    (hiff : ∀ y, diagCovered WythoffAlteration.natural (t + 1) y = true ↔ a ≤ y ∧ y ≤ b) :
    IsSaturated WythoffAlteration.natural (t + 1) ∧
      lowerDiag WythoffAlteration.natural (t + 1) = a ∧
      upperDiag WythoffAlteration.natural (t + 1) = b := by
  obtain ⟨hl, hu⟩ := lower_upper_of_diag_iff hab hiff
  exact ⟨isSaturated_iff.2 (fun y h1 h2 ↦ (hiff y).2 ⟨hl ▸ h1, hu ▸ h2⟩), hl, hu⟩

private lemma diagCovered_natural_succ_of_col {t c a b : ℕ}
    (hsat : IsSaturated WythoffAlteration.natural t)
    (hcol : colP WythoffAlteration.natural (t + 1) = c)
    (hsplit : ∀ y, ((lowerDiag WythoffAlteration.natural t + 1 ≤ y ∧
      y ≤ upperDiag WythoffAlteration.natural t + 1) ∨ y = c) ↔ a ≤ y ∧ y ≤ b) :
    ∀ y, diagCovered WythoffAlteration.natural (t + 1) y = true ↔ a ≤ y ∧ y ≤ b := by
  have hnat : IsNaturalCol WythoffAlteration.natural (t + 1) := by simp [IsNaturalCol]
  intro y; cases y with
  | zero =>
    rw [diagCovered_succ_zero, isPPosition_iff_eq_colP_of_isNaturalCol hnat, hcol, ← hsplit 0]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun h' ↦ by omega) id⟩
  | succ y' =>
    rw [diagCovered_succ_succ, Bool.or_eq_true, hsat y',
      isPPosition_iff_eq_colP_of_isNaturalCol hnat, hcol, ← hsplit (y' + 1)]
    omega

private lemma natural_saturated_step (t : ℕ) :
    IsSaturated WythoffAlteration.natural t ∧
      upperDiag WythoffAlteration.natural t = lowerDiag WythoffAlteration.natural t + t ∧
      ∀ y < lowerDiag WythoffAlteration.natural t,
        rowCovered WythoffAlteration.natural t y = true := by
  induction t with
  | zero =>
    refine ⟨isSaturated_iff.2 (fun y hlo hhi ↦ ?_), by simp, fun y hy ↦ by simp_all⟩
    rw [lowerDiag_natural_zero] at hlo; rw [upperDiag_natural_zero] at hhi
    rw [show y = 0 by omega]
    simpa [lowerDiag_natural_zero] using diagCovered_lowerDiag WythoffAlteration.natural 0
  | succ t ih =>
    rcases ih with ⟨hsat, hdiff, hrow_lo⟩
    set ℓ := lowerDiag WythoffAlteration.natural t
    set u := upperDiag WythoffAlteration.natural t
    have hnat : IsNaturalCol WythoffAlteration.natural (t + 1) := by simp [IsNaturalCol]
    have hlu : ℓ ≤ u := lowerDiag_le_upperDiag WythoffAlteration.natural t
    by_cases hℓ : rowCovered WythoffAlteration.natural t ℓ = false
    · have hP : isPPosition WythoffAlteration.natural (t + 1, ℓ) = true := by
        rw [isPPosition_succ_iff_of_isNaturalCol hnat]
        refine ⟨⟨hℓ, ?_⟩, fun y' hy' hc ↦ ?_⟩
        · rcases Nat.eq_zero_or_pos ℓ with h0 | _ <;>
            [exact Or.inl h0; exact Or.inr (diagCovered_eq_false_of_lt_lowerDiag (by omega))]
        · have ht := hrow_lo y' hy'; rw [ht] at hc; cases hc.1
      have hcol : colP WythoffAlteration.natural (t + 1) = ℓ := colP_eq_of_isNaturalCol hnat hP
      have hiff : ∀ y, diagCovered WythoffAlteration.natural (t + 1) y = true ↔
          ℓ ≤ y ∧ y ≤ u + 1 := diagCovered_natural_succ_of_col hsat hcol
        (fun y ↦ by have := hlu; dsimp only [ℓ, u] at *; omega)
      obtain ⟨hsat', hl', hu'⟩ := natural_saturated_advance (by omega) hiff
      refine ⟨hsat', by omega, fun y hy ↦ ?_⟩
      rw [rowCovered_succ, Bool.or_eq_true]; exact Or.inl (hrow_lo y (by omega))
    · have hℓ_true : rowCovered WythoffAlteration.natural t ℓ = true := by
        cases hval : rowCovered WythoffAlteration.natural t ℓ <;> simp_all
      have hP : isPPosition WythoffAlteration.natural (t + 1, u + 2) = true := by
        rw [isPPosition_succ_iff_of_isNaturalCol hnat]
        refine ⟨⟨rowCovered_eq_false_of_upperDiag_lt (by omega),
          Or.inr (diagCovered_eq_false_of_upperDiag_lt (by omega))⟩, fun y' hy' hc ↦ ?_⟩
        rcases lt_trichotomy y' ℓ with hlt | rfl | hgt
        · have ht := hrow_lo y' hlt; rw [ht] at hc; cases hc.1
        · rw [hℓ_true] at hc; cases hc.1
        · have hd := (hsat (y' - 1)).2 ⟨by omega, by omega⟩
          rcases hc.2 with h0 | h0 <;> [omega; (rw [hd] at h0; cases h0)]
      have hcol : colP WythoffAlteration.natural (t + 1) = u + 2 :=
        colP_eq_of_isNaturalCol hnat hP
      have hiff : ∀ y, diagCovered WythoffAlteration.natural (t + 1) y = true ↔
          ℓ + 1 ≤ y ∧ y ≤ u + 2 := diagCovered_natural_succ_of_col hsat hcol
        (fun y ↦ by have := hlu; dsimp only [ℓ, u] at *; omega)
      obtain ⟨hsat', hl', hu'⟩ := natural_saturated_advance (by omega) hiff
      refine ⟨hsat', by omega, fun y hy ↦ ?_⟩
      rw [rowCovered_succ, Bool.or_eq_true]
      rcases Nat.lt_succ_iff_lt_or_eq.1 (by omega : y < ℓ + 1) with hlt | rfl
      · exact Or.inl (hrow_lo y hlt)
      · exact Or.inl hℓ_true

/-- Every column `t` of natural Wythoff's Nim is saturated. -/
theorem isSaturated_natural (t : ℕ) : IsSaturated WythoffAlteration.natural t :=
  (natural_saturated_step t).1

/-- In natural Wythoff's Nim at column `t`, `upperDiag - lowerDiag = t`. -/
theorem upperDiag_sub_lowerDiag_natural (t : ℕ) :
    upperDiag WythoffAlteration.natural t - lowerDiag WythoffAlteration.natural t = t := by
  have h := (natural_saturated_step t).2.1; omega

end ColumnArrays

end WythoffNim
