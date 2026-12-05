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

public import Papers.arxiv_2408_02851.Defs

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Nimhoff Games and the `{(1, 0), (0, 2), (1, 1)}` Two-Beam Characterization

Formalization of Section 6 (`conclusions.tex`, lines 16–59) of
Mirabel Hu, Daniel Sleator, and William Tsin, *"Wythoff's Nim with Finite Alterations"*
(`arXiv:2408.02851`), including the general `LinearNimhoff` game framework, the equivalence between
Wythoff's Nim and `LinearNimhoff` with rules `{(1, 0), (0, 1), (1, 1)}`, and the two-beam Beatty
characterization of the P-positions for rules `{(1, 0), (0, 2), (1, 1)}`.

## Main declarations

* `WythoffNim.LinearNimhoff`: finite set of nonzero movement rules `(a, b) ∈ ℕ × ℕ` defining a
  two-pile Linear Nimhoff game.
* `WythoffNim.IsLinearNimhoffMove`, `WythoffNim.isLinearNimhoffPPosition`,
  `WythoffNim.linearNimhoffPPositions`: legal `(x, y) → (x - k * a, y - k * b)` moves and
  recursive P/N evaluation.
* `WythoffNim.wythoffLinearNimhoff`: the rule set `{(1, 0), (0, 1), (1, 1)}`, with
  `isLinearNimhoffMove_wythoff_iff` and `isLinearNimhoffPPosition_wythoff_eq`.
* `WythoffNim.nimhoff02Rules`, `WythoffNim.nimhoff02Δx₁`, `WythoffNim.nimhoff02Δy₁`,
  `WythoffNim.nimhoff02Δx₂`, `WythoffNim.nimhoff02Δy₂`, `nimhoff02Δx₁_def`, `nimhoff02Δy₁_def`,
  `nimhoff02Δx₂_def`, `nimhoff02Δy₂_def`, `WythoffNim.nimhoff02BeamSet`: the perturbed rule set
  `{(1, 0), (0, 2), (1, 1)}` and its irrational slopes `Δx₁ = 1 / √3`, `Δy₁ = 1 + 1 / √3`,
  `Δx₂ = 2 + √3`, `Δy₂ = 1 + √3`.
* `WythoffNim.holderConjugate_nimhoff02`, `WythoffNim.linearNimhoffPPositions_nimhoff02_eq`:
  Hölder conjugacy of `(Δy₁, Δy₂)` and the exact Beatty characterization of the P-positions of
  `{(1, 0), (0, 2), (1, 1)}`.

## Source correspondence

* `conclusions.tex` lines 16–25: `LinearNimhoff`, `IsLinearNimhoffMove`, `isLinearNimhoffPPosition`,
  `linearNimhoffPPositions`, `wythoffLinearNimhoff`, `isLinearNimhoffMove_wythoff_iff`,
  `isLinearNimhoffPPosition_wythoff_eq`.
* `conclusions.tex` lines 46–59: `nimhoff02Rules`, `nimhoff02Δx₁`, `nimhoff02Δy₁`,
  `nimhoff02Δx₂`, `nimhoff02Δy₂`, `nimhoff02BeamSet`, `holderConjugate_nimhoff02`,
  `linearNimhoffPPositions_nimhoff02_eq`.

## Formalization Notes

None (lines 51–53 of `conclusions.tex` contain minor typographical extra right braces in set
comprehension prose, with the mathematical formulas unambiguously matching `nimhoff02BeamSet`).
-/

@[expose] public section

namespace WythoffNim

/-! ## General Linear Nimhoff Games -/
section LinearNimhoffDef

/-- A two-pile Linear Nimhoff game specified by a finite set of nonzero step rules `(a, b)`. -/
@[ext] structure LinearNimhoff where
  /-- Legal direction vectors `(a, b)` for moves `(x, y) ↦ (x - k * a, y - k * b)`. -/
  rules : Finset (ℕ × ℕ)
  /-- Every rule moves at least one stone (`(0, 0) ∉ rules`) so every play terminates. -/
  zero_not_mem : (0, 0) ∉ rules

/-- A one-step move in a `LinearNimhoff` game from `p` to `q`. -/
def IsLinearNimhoffMove (G : LinearNimhoff) (p q : ℕ × ℕ) : Prop :=
  ∃ r ∈ G.rules, ∃ k : ℕ, 0 < k ∧ q.1 + k * r.1 = p.1 ∧ q.2 + k * r.2 = p.2

/-- Definitional unfolding of `IsLinearNimhoffMove`. -/
theorem isLinearNimhoffMove_def (G : LinearNimhoff) (p q : ℕ × ℕ) :
    IsLinearNimhoffMove G p q ↔
      ∃ r ∈ G.rules, ∃ k : ℕ, 0 < k ∧ q.1 + k * r.1 = p.1 ∧ q.2 + k * r.2 = p.2 := Iff.rfl

/-- Bounded characterization of `IsLinearNimhoffMove` with explicit `k ≤ p.1 + p.2`. -/
theorem isLinearNimhoffMove_iff_bounded (G : LinearNimhoff) (p q : ℕ × ℕ) :
    IsLinearNimhoffMove G p q ↔
      ∃ r ∈ G.rules, ∃ k ∈ Finset.Icc 1 (p.1 + p.2),
        q.1 + k * r.1 = p.1 ∧ q.2 + k * r.2 = p.2 := by
  constructor
  · rintro ⟨r, hr, k, hk, h1, h2⟩
    have hr0 : 0 < r.1 + r.2 := by
      by_contra hle
      have h0 : r = (0, 0) := Prod.ext (by omega) (by omega)
      exact G.zero_not_mem (h0 ▸ hr)
    have hkle : k ≤ p.1 + p.2 := by nlinarith
    exact ⟨r, hr, k, Finset.mem_Icc.2 ⟨hk, hkle⟩, h1, h2⟩
  · rintro ⟨r, hr, k, hk, h1, h2⟩
    exact ⟨r, hr, k, (Finset.mem_Icc.1 hk).1, h1, h2⟩

/-- Decidability of `IsLinearNimhoffMove`. -/
instance instDecidableIsLinearNimhoffMove (G : LinearNimhoff) (p q : ℕ × ℕ) :
    Decidable (IsLinearNimhoffMove G p q) :=
  decidable_of_iff _ (isLinearNimhoffMove_iff_bounded G p q).symm

/-- Every `LinearNimhoff` move strictly decreases `p.1 + p.2`. -/
theorem IsLinearNimhoffMove.sum_lt {G : LinearNimhoff} {p q : ℕ × ℕ}
    (h : IsLinearNimhoffMove G p q) : q.1 + q.2 < p.1 + p.2 := by
  rcases h with ⟨r, hr, k, hk, h1, h2⟩
  have hr0 : 0 < r.1 + r.2 := by
    by_contra hle
    have h0 : r = (0, 0) := Prod.ext (by omega) (by omega)
    exact G.zero_not_mem (h0 ▸ hr)
  nlinarith

/-- Recursive P/N evaluation for `LinearNimhoff`. -/
def isLinearNimhoffPPosition (G : LinearNimhoff) (p : ℕ × ℕ) : Bool :=
  (List.finRange (p.1 + 1)).all fun x' ↦
    (List.finRange (p.2 + 1)).all fun y' ↦
      if x'.1 + y'.1 < p.1 + p.2 then
        if IsLinearNimhoffMove G p (x'.1, y'.1) then
          !isLinearNimhoffPPosition G (x'.1, y'.1)
        else true
      else true
termination_by p.1 + p.2
decreasing_by assumption

/-- A position `p` is a Linear Nimhoff P-position iff every legal move leads to an N-position. -/
theorem isLinearNimhoffPPosition_eq_true_iff (G : LinearNimhoff) (p : ℕ × ℕ) :
    isLinearNimhoffPPosition G p = true ↔
      ∀ q, IsLinearNimhoffMove G p q → isLinearNimhoffPPosition G q = false := by
  rw [isLinearNimhoffPPosition]
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left, Fin.forall_iff,
    Nat.lt_succ_iff]
  constructor
  · intro h q hmv
    have hlt : q.1 + q.2 < p.1 + p.2 := hmv.sum_lt
    have hx : q.1 ≤ p.1 := by
      rcases hmv with ⟨r, _, k, _, h1, _⟩; omega
    have hy : q.2 ≤ p.2 := by
      rcases hmv with ⟨r, _, k, _, _, h2⟩; omega
    have hspec := h q.1 hx q.2 hy
    simp only [hlt, ↓reduceIte, hmv, Bool.not_eq_true'] at hspec
    exact hspec
  · intro h x' hx' y' hy'
    split_ifs with hlt hmv
    · simp only [Bool.not_eq_true']
      exact h (x', y') hmv
    · rfl
    · rfl

/-- A position `p` is a Linear Nimhoff N-position iff some legal move leads to a P-position. -/
theorem isLinearNimhoffPPosition_eq_false_iff (G : LinearNimhoff) (p : ℕ × ℕ) :
    isLinearNimhoffPPosition G p = false ↔
      ∃ q, IsLinearNimhoffMove G p q ∧ isLinearNimhoffPPosition G q = true := by
  have h := (isLinearNimhoffPPosition_eq_true_iff G p).not
  push Not at h
  simpa [Bool.not_eq_true] using h

/-- Set of P-positions of a `LinearNimhoff` game. -/
def linearNimhoffPPositions (G : LinearNimhoff) : Set (ℕ × ℕ) :=
  {p | isLinearNimhoffPPosition G p = true}

/-- Membership characterization for `linearNimhoffPPositions`. -/
@[simp, grind =]
theorem mem_linearNimhoffPPositions_iff {G : LinearNimhoff} {p : ℕ × ℕ} :
    p ∈ linearNimhoffPPositions G ↔ isLinearNimhoffPPosition G p = true := Iff.rfl

/-- Uniqueness criterion for the set of P-positions of a `LinearNimhoff` game via independence
and completeness. -/
theorem linearNimhoffPPositions_eq_of_kernel {G : LinearNimhoff} {S : Set (ℕ × ℕ)}
    (hind : ∀ p ∈ S, ∀ q, IsLinearNimhoffMove G p q → q ∉ S)
    (hcomp : ∀ p, p ∉ S → ∃ q ∈ S, IsLinearNimhoffMove G p q) :
    linearNimhoffPPositions G = S := by
  ext p
  rw [mem_linearNimhoffPPositions_iff]
  suffices h : ∀ s : ℕ, ∀ p : ℕ × ℕ, p.1 + p.2 = s →
      (isLinearNimhoffPPosition G p = true ↔ p ∈ S) from h (p.1 + p.2) p rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro p hp
    rw [isLinearNimhoffPPosition_eq_true_iff]
    constructor
    · intro hno
      by_contra hnot
      obtain ⟨q, hq, hmv⟩ := hcomp p hnot
      have hlt : q.1 + q.2 < s := by have := hmv.sum_lt; omega
      have hqN := hno q hmv
      rw [(ih (q.1 + q.2) hlt q rfl).2 hq] at hqN
      cases hqN
    · intro hpS q hmv
      have hlt : q.1 + q.2 < s := by have := hmv.sum_lt; omega
      have hqnot : q ∉ S := hind p hpS q hmv
      by_contra hqt
      have hqt' : isLinearNimhoffPPosition G q = true := by
        cases hv : isLinearNimhoffPPosition G q <;> simp_all
      exact hqnot ((ih (q.1 + q.2) hlt q rfl).1 hqt')

end LinearNimhoffDef

/-! ## Natural Wythoff's Nim as a Linear Nimhoff Game -/
section WythoffAsLinearNimhoff

/-- Natural Wythoff's Nim expressed as a `LinearNimhoff` game with rules
`{(1, 0), (0, 1), (1, 1)}`. -/
def wythoffLinearNimhoff : LinearNimhoff where
  rules := {(1, 0), (0, 1), (1, 1)}
  zero_not_mem := by decide

/-- Rules of `wythoffLinearNimhoff`. -/
@[simp] theorem rules_wythoffLinearNimhoff :
    wythoffLinearNimhoff.rules = {(1, 0), (0, 1), (1, 1)} := rfl

/-- Equivalence between `IsLinearNimhoffMove wythoffLinearNimhoff` and `IsWythoffMove`. -/
theorem isLinearNimhoffMove_wythoff_iff (p q : ℕ × ℕ) :
    IsLinearNimhoffMove wythoffLinearNimhoff p q ↔ IsWythoffMove p q := by
  rw [isLinearNimhoffMove_def, isWythoffMove_def]
  simp only [wythoffLinearNimhoff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨r, rfl | rfl | rfl, k, hk, h1, h2⟩
    · left; dsimp only at h1 h2; omega
    · right; left; dsimp only at h1 h2; omega
    · right; right; dsimp only at h1 h2; simp only [mul_one] at h1 h2
      exact ⟨k, hk, h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨d, hd, h1, h2⟩)
    · exact ⟨(1, 0), Or.inl rfl, p.1 - q.1, by omega, by omega, by omega⟩
    · exact ⟨(0, 1), Or.inr (Or.inl rfl), p.2 - q.2, by omega, by omega, by omega⟩
    · exact ⟨(1, 1), Or.inr (Or.inr rfl), d, hd, by simpa using h1, by simpa using h2⟩

/-- Equality between recursive P-position evaluations of `wythoffLinearNimhoff` and
`WythoffAlteration.natural`. -/
theorem isLinearNimhoffPPosition_wythoff_eq (p : ℕ × ℕ) :
    isLinearNimhoffPPosition wythoffLinearNimhoff p =
      isPPosition WythoffAlteration.natural p := by
  apply Bool.eq_iff_iff.2
  suffices h : ∀ s : ℕ, ∀ p : ℕ × ℕ, p.1 + p.2 = s →
      (isLinearNimhoffPPosition wythoffLinearNimhoff p = true ↔
        isPPosition WythoffAlteration.natural p = true) from h (p.1 + p.2) p rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro p hp
    rw [isLinearNimhoffPPosition_eq_true_iff, isPPosition_natural_eq_true_iff]
    constructor
    · intro h q hmv
      have hlt : q.1 + q.2 < s := by have := hmv.sum_lt; omega
      have hlin := h q ((isLinearNimhoffMove_wythoff_iff p q).2 hmv)
      cases hv : isPPosition WythoffAlteration.natural q with
      | false => rfl
      | true => rw [(ih (q.1 + q.2) hlt q rfl).2 hv] at hlin; cases hlin
    · intro h q hmv
      have hwy := (isLinearNimhoffMove_wythoff_iff p q).1 hmv
      have hlt : q.1 + q.2 < s := by have := hwy.sum_lt; omega
      have hnat := h q hwy
      cases hv : isLinearNimhoffPPosition wythoffLinearNimhoff q with
      | false => rfl
      | true => rw [(ih (q.1 + q.2) hlt q rfl).1 hv] at hnat; cases hnat

end WythoffAsLinearNimhoff

/-! ## The `{(1, 0), (0, 2), (1, 1)}` Linear Nimhoff Game -/
section Nimhoff02

/-- The Linear Nimhoff game with rule set `{(1, 0), (0, 2), (1, 1)}`. -/
def nimhoff02Rules : LinearNimhoff where
  rules := {(1, 0), (0, 2), (1, 1)}
  zero_not_mem := by decide

/-- Rules of `nimhoff02Rules`. -/
@[simp] theorem rules_nimhoff02Rules :
    nimhoff02Rules.rules = {(1, 0), (0, 2), (1, 1)} := rfl

/-- First-beam x-slope `Δx₁ = 1 / √3`. -/
noncomputable def nimhoff02Δx₁ : ℝ := 1 / Real.sqrt 3
/-- First-beam y-slope `Δy₁ = 1 + 1 / √3`. -/
noncomputable def nimhoff02Δy₁ : ℝ := 1 + 1 / Real.sqrt 3
/-- Second-beam x-slope `Δx₂ = 2 + √3`. -/
noncomputable def nimhoff02Δx₂ : ℝ := 2 + Real.sqrt 3
/-- Second-beam y-slope `Δy₂ = 1 + √3`. -/
noncomputable def nimhoff02Δy₂ : ℝ := 1 + Real.sqrt 3

/-- Definitional unfolding of `nimhoff02Δx₁`. -/
theorem nimhoff02Δx₁_def : nimhoff02Δx₁ = 1 / Real.sqrt 3 := rfl
/-- Definitional unfolding of `nimhoff02Δy₁`. -/
theorem nimhoff02Δy₁_def : nimhoff02Δy₁ = 1 + 1 / Real.sqrt 3 := rfl
/-- Definitional unfolding of `nimhoff02Δx₂`. -/
theorem nimhoff02Δx₂_def : nimhoff02Δx₂ = 2 + Real.sqrt 3 := rfl
/-- Definitional unfolding of `nimhoff02Δy₂`. -/
theorem nimhoff02Δy₂_def : nimhoff02Δy₂ = 1 + Real.sqrt 3 := rfl

/-- Target two-beam Beatty set
`{(⌊n · Δx₁⌋, ⌊n · Δy₁⌋) | n ≥ 0} ∪ {(⌊m · Δx₂⌋, ⌊m · Δy₂⌋) | m ≥ 0}`. -/
def nimhoff02BeamSet : Set (ℕ × ℕ) :=
  {p | ∃ n : ℕ,
    p = (Beatty.natSeq nimhoff02Δx₁ n, Beatty.natSeq nimhoff02Δy₁ n) ∨
      p = (Beatty.natSeq nimhoff02Δx₂ n, Beatty.natSeq nimhoff02Δy₂ n)}

/-- Definitional unfolding of `nimhoff02BeamSet`. -/
theorem nimhoff02BeamSet_def : nimhoff02BeamSet =
    {p | ∃ n : ℕ,
      p = (Beatty.natSeq nimhoff02Δx₁ n, Beatty.natSeq nimhoff02Δy₁ n) ∨
        p = (Beatty.natSeq nimhoff02Δx₂ n, Beatty.natSeq nimhoff02Δy₂ n)} := rfl

/-- Characterization of membership in `nimhoff02BeamSet`. -/
theorem mem_nimhoff02BeamSet_iff {p : ℕ × ℕ} : p ∈ nimhoff02BeamSet ↔ ∃ n : ℕ,
    p = (Beatty.natSeq nimhoff02Δx₁ n, Beatty.natSeq nimhoff02Δy₁ n) ∨
      p = (Beatty.natSeq nimhoff02Δx₂ n, Beatty.natSeq nimhoff02Δy₂ n) := Iff.rfl

private lemma sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma sqrt_three_bounds : (1.7 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < (1.8 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma irrational_sqrt_three : Irrational (Real.sqrt 3) := by
  have hnot : ¬ IsSquare (3 : ℕ) := by
    rintro ⟨k, hk⟩
    have hk2 : k < 3 := by nlinarith
    interval_cases k <;> omega
  simpa using irrational_sqrt_natCast_iff.2 hnot

private lemma irrational_nimhoff02Δy₁ : Irrational nimhoff02Δy₁ := by
  have hdiv : Irrational (Real.sqrt 3 / (3 : ℚ)) := irrational_sqrt_three.div_ratCast (by norm_num)
  have hadd : Irrational ((1 : ℤ) + Real.sqrt 3 / (3 : ℚ)) := hdiv.intCast_add 1
  convert hadd using 1
  rw [nimhoff02Δy₁_def]
  have hpos : Real.sqrt 3 ≠ 0 := by linarith [sqrt_three_bounds.1]
  field_simp [hpos]
  push_cast
  linarith [sqrt_three_sq]

/-- Hölder conjugacy `Δy₁⁻¹ + Δy₂⁻¹ = 1` for the two y-slopes `1 + 1 / √3` and `1 + √3`. -/
theorem holderConjugate_nimhoff02 : nimhoff02Δy₁.HolderConjugate nimhoff02Δy₂ := by
  have hs := sqrt_three_bounds.1
  have hy1 : 1 < nimhoff02Δy₁ := by
    rw [nimhoff02Δy₁_def]
    have : 0 < 1 / Real.sqrt 3 := div_pos one_pos (by linarith)
    linarith
  have hy2 : 1 < nimhoff02Δy₂ := by
    rw [nimhoff02Δy₂_def]
    linarith
  refine ⟨?_, zero_lt_one.trans hy1, zero_lt_one.trans hy2⟩
  rw [nimhoff02Δy₁_def, nimhoff02Δy₂_def, inv_one]
  have hs0 : Real.sqrt 3 ≠ 0 := by linarith
  have h1 : 1 + 1 / Real.sqrt 3 ≠ 0 := by positivity
  have h2 : 1 + Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hs0, h1, h2]
  nlinarith [sqrt_three_sq]

private lemma nimhoff02_y1_eq_add (n : ℕ) :
    Beatty.natSeq nimhoff02Δy₁ n = n + Beatty.natSeq nimhoff02Δx₁ n := by
  rw [Beatty.natSeq_def, Beatty.natSeq_def, nimhoff02Δy₁_def, nimhoff02Δx₁_def, mul_add, mul_one]
  have hnn : 0 ≤ (n : ℝ) * (1 / Real.sqrt 3) :=
    mul_nonneg n.cast_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg 3))
  rw [add_comm ((n : ℝ)), Nat.floor_add_natCast hnn, add_comm]

private lemma nimhoff02_x2_eq_add (m : ℕ) :
    Beatty.natSeq nimhoff02Δx₂ m = m + Beatty.natSeq nimhoff02Δy₂ m := by
  rw [Beatty.natSeq_def, Beatty.natSeq_def, nimhoff02Δx₂_def, nimhoff02Δy₂_def,
    show (m : ℝ) * (2 + Real.sqrt 3) = (m : ℝ) * (1 + Real.sqrt 3) + (m : ℝ) by ring]
  have hnn : 0 ≤ (m : ℝ) * (1 + Real.sqrt 3) :=
    mul_nonneg m.cast_nonneg (by linarith [sqrt_three_bounds.1])
  rw [Nat.floor_add_natCast hnn, add_comm]

private lemma isLinearNimhoffMove_nimhoff02_iff (p q : ℕ × ℕ) :
    IsLinearNimhoffMove nimhoff02Rules p q ↔
      (q.1 < p.1 ∧ q.2 = p.2) ∨
        (q.1 = p.1 ∧ q.2 < p.2 ∧ (p.2 - q.2) % 2 = 0) ∨
        (∃ k : ℕ, 0 < k ∧ q.1 + k = p.1 ∧ q.2 + k = p.2) := by
  rw [isLinearNimhoffMove_def]
  simp only [nimhoff02Rules, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨r, rfl | rfl | rfl, k, hk, h1, h2⟩
    · left; dsimp only at h1 h2; omega
    · right; left; dsimp only at h1 h2
      refine ⟨by omega, by omega, ?_⟩
      rw [show p.2 - q.2 = 2 * k by omega, Nat.mul_mod_right]
    · right; right; dsimp only at h1 h2; simp only [mul_one] at h1 h2
      exact ⟨k, hk, h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, hev⟩ | ⟨k, hk, h1, h2⟩)
    · exact ⟨(1, 0), Or.inl rfl, p.1 - q.1, by omega, by omega, by omega⟩
    · refine ⟨(0, 2), Or.inr (Or.inl rfl), (p.2 - q.2) / 2, by omega, by omega, ?_⟩
      dsimp only; omega
    · exact ⟨(1, 1), Or.inr (Or.inr rfl), k, hk, by simpa using h1, by simpa using h2⟩

private lemma nimhoff02_x2_eq_zero_iff (m : ℕ) :
    Beatty.natSeq nimhoff02Δx₂ m = 0 ↔ m = 0 := by
  constructor
  · intro hm
    by_contra hne
    have hm0 : 0 < m := Nat.pos_of_ne_zero hne
    have hpos := Beatty.natSeq_pos holderConjugate_nimhoff02.symm.lt.le hm0
    have := nimhoff02_x2_eq_add m
    omega
  · rintro rfl; simp

private lemma nimhoff02_y1_at_floor_mul_sqrt_three (x : ℕ) :
    let n₀ := ⌊(x : ℝ) * Real.sqrt 3⌋₊ + 1
    Beatty.natSeq nimhoff02Δx₁ n₀ = x ∧
      Beatty.natSeq nimhoff02Δy₁ n₀ = x + n₀ := by
  intro n₀
  have hs_lo := sqrt_three_bounds.1
  have hs_pos : 0 < Real.sqrt 3 := by linarith
  have hxnn : 0 ≤ (x : ℝ) * Real.sqrt 3 := mul_nonneg x.cast_nonneg hs_pos.le
  have hfl_le : ((⌊(x : ℝ) * Real.sqrt 3⌋₊ : ℕ) : ℝ) ≤ (x : ℝ) * Real.sqrt 3 := Nat.floor_le hxnn
  have hfl_lt : (x : ℝ) * Real.sqrt 3 < ((⌊(x : ℝ) * Real.sqrt 3⌋₊ : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hn₀_cast : (n₀ : ℝ) = ((⌊(x : ℝ) * Real.sqrt 3⌋₊ : ℕ) : ℝ) + 1 := by
    dsimp [n₀]; push_cast; ring
  have hlo : (x : ℝ) < (n₀ : ℝ) * nimhoff02Δx₁ := by
    rw [nimhoff02Δx₁_def, hn₀_cast, mul_one_div, lt_div_iff₀ hs_pos]
    exact hfl_lt
  have hhi : (n₀ : ℝ) * nimhoff02Δx₁ < (x : ℝ) + 1 := by
    rw [nimhoff02Δx₁_def, hn₀_cast, mul_one_div, div_lt_iff₀ hs_pos]
    linarith
  have hdx1_nn : 0 ≤ nimhoff02Δx₁ := by rw [nimhoff02Δx₁_def]; positivity
  have hx_eq : Beatty.natSeq nimhoff02Δx₁ n₀ = x := by
    rw [Beatty.natSeq_def, Nat.floor_eq_iff (mul_nonneg n₀.cast_nonneg hdx1_nn)]
    exact ⟨hlo.le, hhi⟩
  have hy_eq : Beatty.natSeq nimhoff02Δy₁ n₀ = x + n₀ := by
    rw [nimhoff02_y1_eq_add, hx_eq, add_comm]
  exact ⟨hx_eq, hy_eq⟩

private lemma nimhoff02_same_x_bridge {n m x : ℕ} (hm : 0 < m)
    (h1 : Beatty.natSeq nimhoff02Δx₁ n = x) (h2 : Beatty.natSeq nimhoff02Δx₂ m = x) :
    n = x + Beatty.natSeq nimhoff02Δy₂ m + 1 ∧
      Beatty.natSeq nimhoff02Δy₁ n = Beatty.natSeq nimhoff02Δy₂ m + 2 * x + 1 := by
  have hs_pos : 0 < Real.sqrt 3 := by linarith [sqrt_three_bounds.1]
  have hs_lo := sqrt_three_bounds.1
  have hs_hi := sqrt_three_bounds.2
  have hx_ge : 3 ≤ x := by
    have hm1 : 1 ≤ m := hm
    have hx_pos : (3 : ℝ) < (m : ℝ) * nimhoff02Δx₂ := by
      rw [nimhoff02Δx₂_def]
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      nlinarith
    have := Nat.le_floor hx_pos.le
    rw [← Beatty.natSeq_def, h2] at this
    exact this
  have hdx1_nn : 0 ≤ nimhoff02Δx₁ := by rw [nimhoff02Δx₁_def]; positivity
  have hdx2_nn : 0 ≤ nimhoff02Δx₂ := by rw [nimhoff02Δx₂_def]; positivity
  have hx_n_lo : (x : ℝ) ≤ (n : ℝ) * nimhoff02Δx₁ := by
    rw [← h1, Beatty.natSeq_def]; exact Nat.floor_le (mul_nonneg n.cast_nonneg hdx1_nn)
  have hx_n_hi : (n : ℝ) * nimhoff02Δx₁ < (x : ℝ) + 1 := by
    have := Nat.lt_floor_add_one ((n : ℝ) * nimhoff02Δx₁)
    rw [← Beatty.natSeq_def, h1] at this; exact this
  have hx_m_lo : (x : ℝ) ≤ (m : ℝ) * nimhoff02Δx₂ := by
    rw [← h2, Beatty.natSeq_def]; exact Nat.floor_le (mul_nonneg m.cast_nonneg hdx2_nn)
  have hx_m_hi : (m : ℝ) * nimhoff02Δx₂ < (x : ℝ) + 1 := by
    have := Nat.lt_floor_add_one ((m : ℝ) * nimhoff02Δx₂)
    rw [← Beatty.natSeq_def, h2] at this; exact this
  have hx_m_decomp : x = 2 * m + ⌊(m : ℝ) * Real.sqrt 3⌋₊ := by
    rw [← h2, Beatty.natSeq_def, nimhoff02Δx₂_def,
      show (m : ℝ) * (2 + Real.sqrt 3) = (m : ℝ) * Real.sqrt 3 + ((2 * m : ℕ) : ℝ) by
        push_cast; ring,
      Nat.floor_add_natCast (mul_nonneg m.cast_nonneg hs_pos.le), add_comm]
  have hy_m_decomp : Beatty.natSeq nimhoff02Δy₂ m = m + ⌊(m : ℝ) * Real.sqrt 3⌋₊ := by
    rw [Beatty.natSeq_def, nimhoff02Δy₂_def,
      show (m : ℝ) * (1 + Real.sqrt 3) = (m : ℝ) * Real.sqrt 3 + (m : ℝ) by ring,
      Nat.floor_add_natCast (mul_nonneg m.cast_nonneg hs_pos.le), add_comm]
  have hx_m_gt : (x : ℝ) < (m : ℝ) * (2 + Real.sqrt 3) := by
    rw [nimhoff02Δx₂_def] at hx_m_lo
    refine lt_of_le_of_ne hx_m_lo fun heq ↦ ?_
    have hirr : Irrational ((m : ℝ) * (2 + Real.sqrt 3)) :=
      (irrational_sqrt_three.natCast_add 2).natCast_mul hm.ne'
    exact hirr.ne_nat x heq.symm
  have hm_lt_x : m < x := by
    have := nimhoff02_x2_eq_add m
    have hpos := Beatty.natSeq_pos holderConjugate_nimhoff02.symm.lt.le hm
    omega
  set f : ℝ := (m : ℝ) * (2 + Real.sqrt 3) - (x : ℝ)
  have hf_pos : 0 < f := sub_pos.2 hx_m_gt
  have hf_lt : f < 1 := by
    rw [nimhoff02Δx₂_def] at hx_m_hi
    dsimp [f]; linarith
  have hn_target_eq : ((x + Beatty.natSeq nimhoff02Δy₂ m + 1 : ℕ) : ℝ) =
      (x : ℝ) * Real.sqrt 3 + (f * (Real.sqrt 3 - 2) + 1) := by
    rw [show x + Beatty.natSeq nimhoff02Δy₂ m + 1 = 2 * x - m + 1 by omega]
    have hle_m : m ≤ 2 * x := by omega
    rw [Nat.cast_add, Nat.cast_sub hle_m, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    dsimp [f]
    nlinarith [sqrt_three_sq]
  have hcoef_lo : 0 < f * (Real.sqrt 3 - 2) + 1 := by nlinarith
  have hcoef_hi : f * (Real.sqrt 3 - 2) + 1 < Real.sqrt 3 := by nlinarith
  have hx_lt_ns : (x : ℝ) * Real.sqrt 3 < (n : ℝ) := by
    rw [nimhoff02Δx₁_def, mul_one_div, le_div_iff₀ hs_pos] at hx_n_lo
    refine lt_of_le_of_ne hx_n_lo fun heq ↦ ?_
    have hne : x ≠ 0 := by omega
    exact (irrational_sqrt_three.natCast_mul hne).ne_nat n heq
  have hn_lt_xs : (n : ℝ) < ((x + 1 : ℕ) : ℝ) * Real.sqrt 3 := by
    rw [nimhoff02Δx₁_def, mul_one_div, div_lt_iff₀ hs_pos] at hx_n_hi
    push_cast; linarith
  have hn_eq : n = x + Beatty.natSeq nimhoff02Δy₂ m + 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcast : (n : ℝ) + 1 ≤ ((x + Beatty.natSeq nimhoff02Δy₂ m + 1 : ℕ) : ℝ) := by
        exact_mod_cast hlt
      nlinarith
    · have hcast : ((x + Beatty.natSeq nimhoff02Δy₂ m + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast hgt
      have hgt2 : ((x + 1 : ℕ) : ℝ) * Real.sqrt 3 <
          ((x + Beatty.natSeq nimhoff02Δy₂ m + 1 : ℕ) : ℝ) + 1 := by
        rw [hn_target_eq]; push_cast; nlinarith
      linarith
  refine ⟨hn_eq, ?_⟩
  rw [nimhoff02_y1_eq_add, h1, hn_eq]
  omega

private lemma nimhoff02_independent :
    ∀ p ∈ nimhoff02BeamSet, ∀ q, IsLinearNimhoffMove nimhoff02Rules p q →
      q ∉ nimhoff02BeamSet := by
  intro p hp q hmv hq
  have hrs := holderConjugate_nimhoff02
  have hirr := irrational_nimhoff02Δy₁
  have hdisj := Beatty.disjoint_natSeq_pos hrs hirr
  have hx1_mono : Monotone (Beatty.natSeq nimhoff02Δx₁) := by
    intro a b hab
    rw [Beatty.natSeq_def, Beatty.natSeq_def]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hab)
      (by rw [nimhoff02Δx₁_def]; positivity))
  have hx2_strict : StrictMono (Beatty.natSeq nimhoff02Δx₂) := by
    intro a b hab
    have := Beatty.natSeq_strictMono hrs.symm.lt hab
    have h1 := nimhoff02_x2_eq_add a
    have h2 := nimhoff02_x2_eq_add b
    omega
  have hy1_strict : StrictMono (Beatty.natSeq nimhoff02Δy₁) := Beatty.natSeq_strictMono hrs.lt
  have hy2_strict : StrictMono (Beatty.natSeq nimhoff02Δy₂) := Beatty.natSeq_strictMono hrs.symm.lt
  have hs_pos : 0 < Real.sqrt 3 := by linarith [sqrt_three_bounds.1]
  rw [isLinearNimhoffMove_nimhoff02_iff] at hmv
  rcases hmv with ⟨hq1, hq2⟩ | ⟨hq1, hq2, hev⟩ | ⟨k, hk, hq1, hq2⟩
  · rcases hp with ⟨n, rfl | rfl⟩ <;> rcases hq with ⟨m, hq_eq | hq_eq⟩ <;>
      rcases Prod.ext_iff.1 hq_eq with ⟨hq1', hq2'⟩ <;> dsimp only at hq1 hq2 hq1' hq2'
    · have hm : m = n := hy1_strict.injective (hq2'.symm.trans hq2)
      subst hm; omega
    · have hy_eq : Beatty.natSeq nimhoff02Δy₁ n = Beatty.natSeq nimhoff02Δy₂ m :=
        hq2.symm.trans hq2'
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp at hy_eq
        have hnz : n = 0 := by
          by_contra hn0
          have := Beatty.natSeq_pos hrs.lt.le (Nat.pos_of_ne_zero hn0)
          omega
        subst hnz; simp at hq1
      · rcases Nat.eq_zero_or_pos n with rfl | hn0
        · simp at hy_eq
          have := Beatty.natSeq_pos hrs.symm.lt.le hm0
          omega
        · exact Set.disjoint_left.1 hdisj ⟨n, hn0, rfl⟩ ⟨m, hm0, hy_eq.symm⟩
    · have hy_eq : Beatty.natSeq nimhoff02Δy₂ n = Beatty.natSeq nimhoff02Δy₁ m :=
        hq2.symm.trans hq2'
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp at hy_eq
        have hm0 : m = 0 := by
          by_contra hm_ne
          have := Beatty.natSeq_pos hrs.lt.le (Nat.pos_of_ne_zero hm_ne)
          omega
        subst hm0; simp at hq1
      · rcases Nat.eq_zero_or_pos m with rfl | hm0
        · simp at hy_eq
          have := Beatty.natSeq_pos hrs.symm.lt.le hn0
          omega
        · exact Set.disjoint_right.1 hdisj ⟨n, hn0, rfl⟩ ⟨m, hm0, hy_eq.symm⟩
    · have hm : m = n := hy2_strict.injective (hq2'.symm.trans hq2)
      subst hm; omega
  · rcases hp with ⟨n, rfl | rfl⟩ <;> rcases hq with ⟨m, hq_eq | hq_eq⟩ <;>
      rcases Prod.ext_iff.1 hq_eq with ⟨hq1', hq2'⟩ <;> dsimp only at hq1 hq2 hq1' hq2' hev
    · have hmn : m < n := by
        by_contra hge; push Not at hge
        have := hy1_strict.monotone hge; omega
      have hx_eq : Beatty.natSeq nimhoff02Δx₁ m = Beatty.natSeq nimhoff02Δx₁ n :=
        hq1'.symm.trans hq1
      have hnm1 : n - m ≤ 1 := by
        by_contra hgt
        have hle2 : m + 2 ≤ n := by omega
        have hx_le := hx1_mono hle2
        have hdx1_nn : 0 ≤ nimhoff02Δx₁ := by rw [nimhoff02Δx₁_def]; positivity
        have hfl_lt : ((n : ℝ) * nimhoff02Δx₁ - (m : ℝ) * nimhoff02Δx₁) < 1 := by
          have h1 : (⌊(m : ℝ) * nimhoff02Δx₁⌋₊ : ℝ) ≤ (m : ℝ) * nimhoff02Δx₁ :=
            Nat.floor_le (mul_nonneg m.cast_nonneg hdx1_nn)
          have h2 : (n : ℝ) * nimhoff02Δx₁ < (⌊(n : ℝ) * nimhoff02Δx₁⌋₊ : ℝ) + 1 :=
            Nat.lt_floor_add_one ((n : ℝ) * nimhoff02Δx₁)
          rw [← Beatty.natSeq_def] at h1 h2
          rw [hx_eq] at h1
          linarith
        have hdiff_ge : (2 : ℝ) * nimhoff02Δx₁ ≤
            (n : ℝ) * nimhoff02Δx₁ - (m : ℝ) * nimhoff02Δx₁ := by
          have hcast : (m : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hle2
          have hdx_pos : 0 < nimhoff02Δx₁ := by rw [nimhoff02Δx₁_def]; positivity
          nlinarith
        have h2dx : 1 < (2 : ℝ) * nimhoff02Δx₁ := by
          rw [nimhoff02Δx₁_def]
          have : Real.sqrt 3 < 2 := by linarith [sqrt_three_bounds.2]
          rw [mul_one_div, one_lt_div hs_pos]; linarith
        linarith
      have h1_eq := nimhoff02_y1_eq_add n
      have h2_eq := nimhoff02_y1_eq_add m
      omega
    · rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp only [Beatty.natSeq_zero] at hq1' hq2'
        have hx0 : Beatty.natSeq nimhoff02Δx₁ n = 0 := hq1.symm.trans hq1'
        have hn2 : n ≤ 1 := by
          by_contra hgt
          have h2 : (2 : ℝ) * nimhoff02Δx₁ ≤ (n : ℝ) * nimhoff02Δx₁ := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ n))
              (by rw [nimhoff02Δx₁_def]; positivity)
          have h2dx : 1 ≤ (2 : ℝ) * nimhoff02Δx₁ := by
            rw [nimhoff02Δx₁_def, mul_one_div, one_le_div hs_pos]; linarith [sqrt_three_bounds.2]
          have hle_fl := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ (n : ℝ) * nimhoff02Δx₁ by
            simpa using h2dx.trans h2)
          rw [← Beatty.natSeq_def, hx0] at hle_fl; omega
        interval_cases n
        · simp at hq2
        · have hy1_1 : Beatty.natSeq nimhoff02Δy₁ 1 = 1 := by
            rw [nimhoff02_y1_eq_add, hx0]
          omega
      · have hbr := nimhoff02_same_x_bridge hm0 hq1.symm hq1'.symm
        omega
    · rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp only [Beatty.natSeq_zero] at hq1 hq2
        have hm0 : m = 0 := by
          by_contra hm_ne
          have hpos := Beatty.natSeq_pos hrs.lt.le (Nat.pos_of_ne_zero hm_ne)
          omega
        subst hm0; simp at hq2
      · have hbr := nimhoff02_same_x_bridge hn0 (hq1'.symm.trans hq1) rfl
        omega
    · have hmn : m = n := hx2_strict.injective (hq1'.symm.trans hq1)
      subst hmn; omega
  · rcases hp with ⟨n, rfl | rfl⟩ <;> rcases hq with ⟨m, hq_eq | hq_eq⟩ <;>
      rcases Prod.ext_iff.1 hq_eq with ⟨hq1', hq2'⟩ <;> dsimp only at hq1 hq2 hq1' hq2'
    · have h1_eq := nimhoff02_y1_eq_add n
      have h2_eq := nimhoff02_y1_eq_add m
      have hmn : m = n := by omega
      subst hmn; omega
    · have h1_eq := nimhoff02_y1_eq_add n
      have h2_eq := nimhoff02_x2_eq_add m
      simp only [hq1', hq2'] at hq1 hq2
      have hm0 : m = 0 := by omega
      have hn0 : n = 0 := by omega
      subst hm0; subst hn0; simp only [Beatty.natSeq_zero] at hq1 hq2; omega
    · have h1_eq := nimhoff02_x2_eq_add n
      have h2_eq := nimhoff02_y1_eq_add m
      simp only [hq1', hq2'] at hq1 hq2
      have hmn0 : m = 0 ∧ n = 0 := by omega
      rcases hmn0 with ⟨rfl, rfl⟩
      simp only [Beatty.natSeq_zero] at hq1 hq2; omega
    · have h1_eq := nimhoff02_x2_eq_add n
      have h2_eq := nimhoff02_x2_eq_add m
      have hmn : m = n := by omega
      subst hmn; omega

private lemma nimhoff02_complete_pos_col {x y : ℕ} (hx0 : 0 < x) (hxy : x < y)
    (hnot : (x, y) ∉ nimhoff02BeamSet) :
    ∃ q ∈ nimhoff02BeamSet,
      (q.1 < x ∧ q.2 = y) ∨
        (q.1 = x ∧ q.2 < y ∧ (y - q.2) % 2 = 0) ∨
        (∃ k : ℕ, 0 < k ∧ q.1 + k = x ∧ q.2 + k = y) := by
  have hfl := nimhoff02_y1_at_floor_mul_sqrt_three x
  set n₀ := ⌊(x : ℝ) * Real.sqrt 3⌋₊ + 1
  set y₀ := Beatty.natSeq nimhoff02Δy₁ n₀
  by_cases hdiag : y < y₀
  · have hk_lt_n₀ : y - x < n₀ := by omega
    have hxc_lt : Beatty.natSeq nimhoff02Δx₁ (y - x) < x := by
      rw [Beatty.natSeq_def, nimhoff02Δx₁_def, Nat.floor_lt
        (mul_nonneg (Nat.cast_nonneg _) (div_nonneg zero_le_one (Real.sqrt_nonneg 3)))]
      have hk_le : y - x ≤ ⌊(x : ℝ) * Real.sqrt 3⌋₊ := by omega
      have h1 : ((y - x : ℕ) : ℝ) ≤ (x : ℝ) * Real.sqrt 3 :=
        (Nat.cast_le.2 hk_le).trans (Nat.floor_le (mul_nonneg x.cast_nonneg
          (Real.sqrt_nonneg 3)))
      have hne_mul : (x : ℝ) * Real.sqrt 3 ≠ ((y - x : ℕ) : ℝ) :=
        (irrational_sqrt_three.natCast_mul hx0.ne').ne_nat (y - x)
      have hlt_mul : ((y - x : ℕ) : ℝ) < (x : ℝ) * Real.sqrt 3 := lt_of_le_of_ne h1 hne_mul.symm
      rw [mul_one_div, div_lt_iff₀ (by linarith [sqrt_three_bounds.1])]
      exact hlt_mul
    have hyc_eq := nimhoff02_y1_eq_add (y - x)
    exact ⟨(Beatty.natSeq nimhoff02Δx₁ (y - x), Beatty.natSeq nimhoff02Δy₁ (y - x)),
      ⟨y - x, Or.inl rfl⟩, Or.inr (Or.inr ⟨x - Beatty.natSeq nimhoff02Δx₁ (y - x),
        by omega, by omega, by omega⟩)⟩
  · push Not at hdiag
    have hy_gt : y₀ < y :=
      lt_of_le_of_ne hdiag fun heq ↦ hnot ⟨n₀, Or.inl (by ext <;> simp [hfl.1, y₀, heq])⟩
    by_cases hpar : (y - y₀) % 2 = 0
    · exact ⟨(x, y₀), ⟨n₀, Or.inl (by ext <;> simp [hfl.1, y₀])⟩,
        Or.inr (Or.inl ⟨rfl, hy_gt, hpar⟩)⟩
    · by_cases hnext : Beatty.natSeq nimhoff02Δx₁ (n₀ + 1) = x
      · have hy1 : Beatty.natSeq nimhoff02Δy₁ (n₀ + 1) = y₀ + 1 := by
          rw [nimhoff02_y1_eq_add, hnext]
          dsimp [y₀]
          rw [hfl.2]
          omega
        have hnot_eq : y ≠ y₀ + 1 := fun heq ↦
          hnot ⟨n₀ + 1, Or.inl (by ext <;> simp [hnext, hy1, heq])⟩
        exact ⟨(x, y₀ + 1), ⟨n₀ + 1, Or.inl (by ext <;> simp [hnext, hy1])⟩,
          Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)⟩
      · have hdx1_pos : 0 < nimhoff02Δx₁ := by
          rw [nimhoff02Δx₁_def]; exact div_pos one_pos (by linarith [sqrt_three_bounds.1])
        have hhs : (x : ℝ) + 1 ≤ ((n₀ + 1 : ℕ) : ℝ) * nimhoff02Δx₁ := by
          by_contra hlt2; push Not at hlt2
          have hx_le : (x : ℝ) ≤ ((n₀ + 1 : ℕ) : ℝ) * nimhoff02Δx₁ := by
            have hfl0 := Nat.floor_le (mul_nonneg n₀.cast_nonneg hdx1_pos.le)
            rw [← Beatty.natSeq_def, hfl.1] at hfl0
            push_cast at hfl0 ⊢
            nlinarith
          have heq : Beatty.natSeq nimhoff02Δx₁ (n₀ + 1) = x := by
            rw [Beatty.natSeq_def, Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) hdx1_pos.le)]
            exact ⟨hx_le, hlt2⟩
          exact hnext heq
        have hs_pos : 0 < Real.sqrt 3 := by linarith [sqrt_three_bounds.1]
        have hs_hi := sqrt_three_bounds.2
        have hgt_xs : ((x + 1 : ℕ) : ℝ) * Real.sqrt 3 < (n₀ : ℝ) + 1 := by
          rw [nimhoff02Δx₁_def, mul_one_div, le_div_iff₀ hs_pos] at hhs
          have hne_s : (((x + 1 : ℕ) : ℝ) * Real.sqrt 3) ≠ ((n₀ + 1 : ℕ) : ℝ) :=
            (irrational_sqrt_three.natCast_mul (Nat.succ_ne_zero x)).ne_nat (n₀ + 1)
          push_cast at hhs hne_s ⊢
          exact lt_of_le_of_ne (by linarith) hne_s
        have hfl_lt : ((n₀ : ℕ) : ℝ) ≤ (x : ℝ) * Real.sqrt 3 + 1 := by
          dsimp [n₀]; push_cast
          linarith [Nat.floor_le (mul_nonneg x.cast_nonneg hs_pos.le)]
        have hn₀_le_2x : n₀ ≤ 2 * x := by
          have hx_ge_1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx0
          have hreal : (n₀ : ℝ) < (2 * x : ℕ) + 1 := by
            push_cast; nlinarith
          have : n₀ < 2 * x + 1 := by exact_mod_cast hreal
          omega
        set m' := 2 * x - n₀ + 1
        have hm'_pos : 0 < m' := by omega
        have hm'_cast : (m' : ℝ) = 2 * (x : ℝ) - (n₀ : ℝ) + 1 := by
          dsimp [m']
          rw [Nat.cast_add, Nat.cast_sub hn₀_le_2x, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
        have hxm'_lo : (x : ℝ) ≤ (m' : ℝ) * nimhoff02Δx₂ := by
          rw [nimhoff02Δx₂_def, hm'_cast]
          nlinarith [sqrt_three_sq]
        have hxm'_hi : (m' : ℝ) * nimhoff02Δx₂ < (x : ℝ) + 1 := by
          rw [nimhoff02Δx₂_def, hm'_cast]
          push_cast at hgt_xs
          have hstep : (2 * (x : ℝ) - (n₀ : ℝ) + 1) * (2 + Real.sqrt 3) <
              (2 * (x : ℝ) - ((x : ℝ) + 1) * Real.sqrt 3 + 2) * (2 + Real.sqrt 3) := by
            have hpos_f : 0 < 2 + Real.sqrt 3 := by linarith
            nlinarith
          nlinarith [sqrt_three_sq]
        have hxm'_eq : Beatty.natSeq nimhoff02Δx₂ m' = x := by
          rw [Beatty.natSeq_def, Nat.floor_eq_iff (mul_nonneg m'.cast_nonneg
            (by rw [nimhoff02Δx₂_def]; positivity))]
          exact ⟨hxm'_lo, hxm'_hi⟩
        have hbr := nimhoff02_same_x_bridge hm'_pos hfl.1 hxm'_eq
        have hy2_lt : Beatty.natSeq nimhoff02Δy₂ m' < y := by omega
        exact ⟨(x, Beatty.natSeq nimhoff02Δy₂ m'),
          ⟨m', Or.inr (by ext <;> simp [hxm'_eq])⟩,
          Or.inr (Or.inl ⟨rfl, hy2_lt, by omega⟩)⟩

private lemma nimhoff02_complete_zero_col {y : ℕ} (hy0 : 0 < y)
    (hnot : (0, y) ∉ nimhoff02BeamSet) :
    ∃ q ∈ nimhoff02BeamSet,
      (q.1 < 0 ∧ q.2 = y) ∨
        (q.1 = 0 ∧ q.2 < y ∧ (y - q.2) % 2 = 0) ∨
        (∃ k : ℕ, 0 < k ∧ q.1 + k = 0 ∧ q.2 + k = y) := by
  have h00_mem : (0, 0) ∈ nimhoff02BeamSet := ⟨0, Or.inl (by simp)⟩
  rcases Nat.mod_two_eq_zero_or_one y with hy_ev | hy_od
  · exact ⟨(0, 0), h00_mem, Or.inr (Or.inl ⟨rfl, hy0, by omega⟩)⟩
  · have hfl : ⌊1 / Real.sqrt 3⌋₊ = 0 := by
      rw [Nat.floor_eq_zero, one_div, inv_lt_one_iff₀]
      exact Or.inr (by linarith [sqrt_three_bounds.1])
    have h01_mem : (0, 1) ∈ nimhoff02BeamSet := by
      refine ⟨1, Or.inl (Prod.ext ?_ ?_)⟩
      · rw [Beatty.natSeq_def, nimhoff02Δx₁_def, Nat.cast_one, one_mul, hfl]
      · rw [nimhoff02_y1_eq_add, Beatty.natSeq_def, nimhoff02Δx₁_def, Nat.cast_one, one_mul, hfl]
    have hy1_gt : 1 < y := by
      by_contra hle
      have hy1 : y = 1 := by omega
      subst hy1; exact hnot h01_mem
    exact ⟨(0, 1), h01_mem, Or.inr (Or.inl ⟨rfl, hy1_gt, by omega⟩)⟩

private lemma nimhoff02_complete :
    ∀ p, p ∉ nimhoff02BeamSet → ∃ q ∈ nimhoff02BeamSet, IsLinearNimhoffMove nimhoff02Rules p q := by
  intro ⟨x, y⟩ hnot
  have hrs := holderConjugate_nimhoff02
  have hirr := irrational_nimhoff02Δy₁
  have h00_mem : (0, 0) ∈ nimhoff02BeamSet := ⟨0, Or.inl (by simp)⟩
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · have hx0 : 0 < x := by
      by_contra hx_zero
      have hx : x = 0 := by omega
      subst hx; exact hnot h00_mem
    refine ⟨(0, 0), h00_mem, (isLinearNimhoffMove_nimhoff02_iff (x, 0) (0, 0)).2 ?_⟩
    exact Or.inl ⟨hx0, rfl⟩
  · have hcov : y ∈ Beatty.natSeq nimhoff02Δy₁ '' Set.Ioi 0 ∪
        Beatty.natSeq nimhoff02Δy₂ '' Set.Ioi 0 := by
      rw [Beatty.natSeq_pos_union hrs hirr]
      exact hy0
    rcases hcov with ⟨n, hn0, hny⟩ | ⟨m, hm0, hmy⟩
    · set xb := Beatty.natSeq nimhoff02Δx₁ n
      have hxb_mem : (xb, y) ∈ nimhoff02BeamSet := ⟨n, Or.inl (Prod.ext rfl hny.symm)⟩
      have hne : x ≠ xb := fun hx ↦ hnot (hx ▸ hxb_mem)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rcases Nat.eq_zero_or_pos x with rfl | hx0
        · obtain ⟨q, hq, hqmv⟩ := nimhoff02_complete_zero_col hy0 hnot
          exact ⟨q, hq, (isLinearNimhoffMove_nimhoff02_iff (0, y) q).2 hqmv⟩
        · have := nimhoff02_y1_eq_add n
          obtain ⟨q, hq, hqmv⟩ := nimhoff02_complete_pos_col hx0 (by omega) hnot
          exact ⟨q, hq, (isLinearNimhoffMove_nimhoff02_iff (x, y) q).2 hqmv⟩
      · exact ⟨(xb, y), hxb_mem,
          (isLinearNimhoffMove_nimhoff02_iff (x, y) (xb, y)).2 (Or.inl ⟨hgt, rfl⟩)⟩
    · set xb := Beatty.natSeq nimhoff02Δx₂ m
      have hxb_mem : (xb, y) ∈ nimhoff02BeamSet := ⟨m, Or.inr (Prod.ext rfl hmy.symm)⟩
      have hne : x ≠ xb := fun hx ↦ hnot (hx ▸ hxb_mem)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hxb_eq := nimhoff02_x2_eq_add m
        by_cases hxy : y ≤ x
        · have hy2_lt : Beatty.natSeq nimhoff02Δy₂ (x - y) < y := by
            have hy2_strict := Beatty.natSeq_strictMono hrs.symm.lt
            have hlt_m : x - y < m := by omega
            exact (hy2_strict hlt_m).trans_eq hmy
          have hyc_eq := nimhoff02_x2_eq_add (x - y)
          refine ⟨(Beatty.natSeq nimhoff02Δx₂ (x - y), Beatty.natSeq nimhoff02Δy₂ (x - y)),
            ⟨x - y, Or.inr rfl⟩,
            (isLinearNimhoffMove_nimhoff02_iff (x, y) _).2 (Or.inr (Or.inr
              ⟨y - Beatty.natSeq nimhoff02Δy₂ (x - y), by omega, by omega, by omega⟩))⟩
        · push Not at hxy
          rcases Nat.eq_zero_or_pos x with rfl | hx0
          · obtain ⟨q, hq, hqmv⟩ := nimhoff02_complete_zero_col hy0 hnot
            exact ⟨q, hq, (isLinearNimhoffMove_nimhoff02_iff (0, y) q).2 hqmv⟩
          · obtain ⟨q, hq, hqmv⟩ := nimhoff02_complete_pos_col hx0 hxy hnot
            exact ⟨q, hq, (isLinearNimhoffMove_nimhoff02_iff (x, y) q).2 hqmv⟩
      · exact ⟨(xb, y), hxb_mem,
          (isLinearNimhoffMove_nimhoff02_iff (x, y) (xb, y)).2 (Or.inl ⟨hgt, rfl⟩)⟩

/-- Two-beam Beatty characterization: the P-positions of the Linear Nimhoff game
with rules `{(1, 0), (0, 2), (1, 1)}` are precisely `nimhoff02BeamSet`. -/
theorem linearNimhoffPPositions_nimhoff02_eq :
    linearNimhoffPPositions nimhoff02Rules = nimhoff02BeamSet :=
  linearNimhoffPPositions_eq_of_kernel nimhoff02_independent nimhoff02_complete

end Nimhoff02

end WythoffNim
