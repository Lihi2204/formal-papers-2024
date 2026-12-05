module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Barnoff, Curtis Bright, Jeffrey
   Shallit, "Using finite automata to compute the base-$b$ representation of the golden ratio
   and other quadratic irrationals", arXiv:2405.02727 (v1), https://arxiv.org/abs/2405.02727,
   DOI: https://doi.org/10.1007/978-3-031-71112-1_3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.Automata.MyhillNerode
public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Computability.DFA
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Definitions for `arXiv:2405.02727v1`

This module defines the paper-local data structures, base-`b` digit extraction functions,
Zeckendorf word evaluators, partial DFAOs with implicit dead states, partial DFAs and live
Myhill–Nerode state counting built on `PaperLib.Computability.Automata.MyhillNerode`
(`PartialDFA`, `LiveNerodeQuotient`, `liveStateCount`; `AutomaticSequence.StateComplexity`
currently has an uncompiled transitive dependency via `InfiniteWord` on
`PaperLib.GroupTheory.ArithmeticLattice.Arithmetic` under Lean `v4.36.0`), Section 5 SAT
encoding predicates, and exact decidable `ℚ(√D)` inequality helpers used across the formalization of
Aaron Barnoff, Curtis Bright, and Jeffrey Shallit, *"Using finite automata to compute the
base-`b` representation of the golden ratio and other quadratic irrationals"*
(`arXiv:2405.02727v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_02727.quadNonposZ`, `Papers.arxiv_2405_02727.quadLeZ`,
  `Papers.arxiv_2405_02727.quadNonposZ_sound`, `Papers.arxiv_2405_02727.quadLeZ_sound`,
  `Papers.arxiv_2405_02727.natFloor_mul_sub_mul_floor_eq_of_irrational`
* `Papers.arxiv_2405_02727.baseBDigitInt`, `Papers.arxiv_2405_02727.baseBDigit`,
  `Papers.arxiv_2405_02727.phiBaseBDigit`, `Papers.arxiv_2405_02727.phiDigitDiff`
* `Papers.arxiv_2405_02727.zeckWordEval`, `Papers.arxiv_2405_02727.zeckWordShiftEval`,
  `Papers.arxiv_2405_02727.IsValidZeckWord`, `Papers.arxiv_2405_02727.IsCanonicalZeckWord`,
  `Papers.arxiv_2405_02727.zeckWord`, `Papers.arxiv_2405_02727.ZeckParityState`,
  `Papers.arxiv_2405_02727.zeckParityDFA`, `Papers.arxiv_2405_02727.zeckParityDFAO`,
  `Papers.arxiv_2405_02727.zeckBinetError`
* `Papers.arxiv_2405_02727.PartialDFAO`, `Papers.arxiv_2405_02727.PartialDFAO.toDFAO`,
  `Papers.arxiv_2405_02727.PartialDFAO.eval_replicate_zero_append`,
  `Papers.arxiv_2405_02727.PartialDFAO.IsMinimal`,
  `Papers.arxiv_2405_02727.PartialDFA`, `Papers.arxiv_2405_02727.LiveNerodeQuotient`,
  `Papers.arxiv_2405_02727.liveStateCount`
* `Papers.arxiv_2405_02727.SatisfiesMetallicEncoding`,
  `Papers.arxiv_2405_02727.SatisfiesOstrowskiBaseEncoding`,
  `Papers.arxiv_2405_02727.SatisfiesOstrowskiBaseEncodingLiteral`,
  `Papers.arxiv_2405_02727.MatchesDictionary`,
  `Papers.arxiv_2405_02727.IsCompliantMetallicDFAO`,
  `Papers.arxiv_2405_02727.IsMinimalMetallicDFAO`,
  `Papers.arxiv_2405_02727.IsCompliantOstrowskiBaseDFAO`,
  `Papers.arxiv_2405_02727.IsMinimalOstrowskiBaseDFAO`,
  `Papers.arxiv_2405_02727.IsCompliantOstrowskiBaseDFAOLiteral`,
  `Papers.arxiv_2405_02727.IsMinimalOstrowskiBaseDFAOLiteral`
-/

public section

namespace TauCeti

/-- A deterministic finite automaton with output (DFAO). -/
@[ext]
structure DFAO (α : Type*) (σ : Type*) (Δ : Type*) where
  /-- Transition function. -/
  step : σ → α → σ
  /-- Initial state. -/
  start : σ
  /-- Output function. -/
  output : σ → Δ

namespace DFAO

variable {α σ Δ : Type*} (M : DFAO α σ Δ)

/-- Multi-step transition from state `s` on word `w`. -/
@[expose] def evalFrom (s : σ) (w : List α) : σ :=
  w.foldl M.step s

@[simp] theorem evalFrom_nil (s : σ) : M.evalFrom s [] = s := rfl

@[simp] theorem evalFrom_cons (s : σ) (a : α) (w : List α) :
    M.evalFrom s (a :: w) = M.evalFrom (M.step s a) w := rfl

@[simp] theorem evalFrom_append (s : σ) (w₁ w₂ : List α) :
    M.evalFrom s (w₁ ++ w₂) = M.evalFrom (M.evalFrom s w₁) w₂ :=
  List.foldl_append

/-- State reached by running `M` on `w` from `M.start`. -/
@[expose] def eval (w : List α) : σ :=
  M.evalFrom M.start w

theorem eval_eq_evalFrom (w : List α) : M.eval w = M.evalFrom M.start w := rfl

@[simp] theorem eval_nil : M.eval [] = M.start := rfl

@[simp] theorem eval_cons (a : α) (w : List α) :
    M.eval (a :: w) = M.evalFrom (M.step M.start a) w := rfl

@[simp] theorem eval_append (w₁ w₂ : List α) :
    M.eval (w₁ ++ w₂) = M.evalFrom (M.eval w₁) w₂ :=
  M.evalFrom_append M.start w₁ w₂

@[simp] theorem eval_append_singleton (w : List α) (a : α) :
    M.eval (w ++ [a]) = M.step (M.eval w) a := by
  rw [eval_append, evalFrom_cons, evalFrom_nil]

/-- Product of two DFAOs over the same input alphabet. -/
@[expose] def prod {σ₂ Δ₂ : Type*} (M₂ : DFAO α σ₂ Δ₂) :
    DFAO α (σ × σ₂) (Δ × Δ₂) where
  step q a := (M.step q.1 a, M₂.step q.2 a)
  start := (M.start, M₂.start)
  output q := (M.output q.1, M₂.output q.2)

@[simp] theorem prod_step {σ₂ Δ₂ : Type*} (M₂ : DFAO α σ₂ Δ₂) (q : σ × σ₂) (a : α) :
    (M.prod M₂).step q a = (M.step q.1 a, M₂.step q.2 a) := rfl

@[simp] theorem prod_start {σ₂ Δ₂ : Type*} (M₂ : DFAO α σ₂ Δ₂) :
    (M.prod M₂).start = (M.start, M₂.start) := rfl

@[simp] theorem prod_output {σ₂ Δ₂ : Type*} (M₂ : DFAO α σ₂ Δ₂) (q : σ × σ₂) :
    (M.prod M₂).output q = (M.output q.1, M₂.output q.2) := rfl

@[simp] theorem evalFrom_prod {σ₂ Δ₂ : Type*} (M₂ : DFAO α σ₂ Δ₂)
    (q : σ × σ₂) (w : List α) :
    (M.prod M₂).evalFrom q w = (M.evalFrom q.1 w, M₂.evalFrom q.2 w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a t ih => simp [evalFrom_cons, ih]

@[simp] theorem eval_prod {σ₂ Δ₂ : Type*} (M₂ : DFAO α σ₂ Δ₂) (w : List α) :
    (M.prod M₂).eval w = (M.eval w, M₂.eval w) :=
  M.evalFrom_prod M₂ (M.start, M₂.start) w

/-- Map the output of a DFAO along `f : Δ → Δ'`. -/
@[expose] def mapOutput {Δ' : Type*} (f : Δ → Δ') : DFAO α σ Δ' where
  step := M.step
  start := M.start
  output q := f (M.output q)

@[simp] theorem mapOutput_step {Δ' : Type*} (f : Δ → Δ') (q : σ) (a : α) :
    (M.mapOutput f).step q a = M.step q a := rfl

@[simp] theorem mapOutput_start {Δ' : Type*} (f : Δ → Δ') :
    (M.mapOutput f).start = M.start := rfl

@[simp] theorem mapOutput_output {Δ' : Type*} (f : Δ → Δ') (q : σ) :
    (M.mapOutput f).output q = f (M.output q) := rfl

@[simp] theorem evalFrom_mapOutput {Δ' : Type*} (f : Δ → Δ') (q : σ) (w : List α) :
    (M.mapOutput f).evalFrom q w = M.evalFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a t ih => simp [evalFrom_cons, ih]

@[simp] theorem eval_mapOutput {Δ' : Type*} (f : Δ → Δ') (w : List α) :
    (M.mapOutput f).eval w = M.eval w :=
  M.evalFrom_mapOutput f M.start w

end DFAO

end TauCeti

namespace Papers.arxiv_2405_02727

/-! ### Part 1: Decidable Exact Inequalities in `ℤ[√D]` and Fractional-Part Digit Bounds -/

/-- Decidable check for `(p : ℝ) + (q : ℝ) * √D ≤ 0` over integers `p, q : ℤ` and `D : ℕ`. -/
@[expose] def quadNonposZ (D : ℕ) (p q : ℤ) : Bool :=
  if p ≤ 0 then
    if q ≤ 0 then true else q * q * (D : ℤ) ≤ p * p
  else
    if 0 ≤ q then false else p * p ≤ q * q * (D : ℤ)

/-- Decidable check for `(a₁ : ℝ) + (b₁ : ℝ) * √D ≤ (a₂ : ℝ) + (b₂ : ℝ) * √D`. -/
@[expose] def quadLeZ (D : ℕ) (a₁ b₁ a₂ b₂ : ℤ) : Bool :=
  quadNonposZ D (a₁ - a₂) (b₁ - b₂)

/-- Soundness of `quadNonposZ`: if `quadNonposZ D p q = true`, then `p + q √D ≤ 0` in `ℝ`. -/
theorem quadNonposZ_sound {D : ℕ} {p q : ℤ} (h : quadNonposZ D p q = true) :
    (p : ℝ) + (q : ℝ) * Real.sqrt (D : ℝ) ≤ 0 := by
  have hsq : Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ) = (D : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg D)
  have hrt : 0 ≤ Real.sqrt (D : ℝ) := Real.sqrt_nonneg (D : ℝ)
  unfold quadNonposZ at h
  by_cases hp : p ≤ 0
  · simp only [hp, ↓reduceIte] at h
    by_cases hq : q ≤ 0
    · have hpR : (p : ℝ) ≤ 0 := by exact_mod_cast hp
      have hqR : (q : ℝ) ≤ 0 := by exact_mod_cast hq
      nlinarith
    · simp only [hq, ↓reduceIte, decide_eq_true_eq] at h
      have hpR : (p : ℝ) ≤ 0 := by exact_mod_cast hp
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hle : (q : ℝ) * (q : ℝ) * (D : ℝ) ≤ (p : ℝ) * (p : ℝ) := by exact_mod_cast h
      nlinarith
  · simp only [hp, ↓reduceIte] at h
    by_cases hq : 0 ≤ q
    · simp only [hq, ↓reduceIte, Bool.false_eq_true] at h
    · simp only [hq, ↓reduceIte, decide_eq_true_eq] at h
      have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
      have hqR : (q : ℝ) < 0 := by exact_mod_cast (show q < 0 by omega)
      have hle : (p : ℝ) * (p : ℝ) ≤ (q : ℝ) * (q : ℝ) * (D : ℝ) := by exact_mod_cast h
      by_contra hgt
      push Not at hgt
      have hpos2 : (0 : ℝ) < (p : ℝ) - (q : ℝ) * Real.sqrt (D : ℝ) := by nlinarith
      have hprod : (0 : ℝ) <
          ((p : ℝ) + (q : ℝ) * Real.sqrt (D : ℝ)) * ((p : ℝ) - (q : ℝ) * Real.sqrt (D : ℝ)) :=
        mul_pos hgt hpos2
      nlinarith

/-- Soundness of `quadLeZ`: if `quadLeZ D a₁ b₁ a₂ b₂ = true`, then
`a₁ + b₁ √D ≤ a₂ + b₂ √D` in `ℝ`. -/
theorem quadLeZ_sound {D : ℕ} {a₁ b₁ a₂ b₂ : ℤ} (h : quadLeZ D a₁ b₁ a₂ b₂ = true) :
    (a₁ : ℝ) + (b₁ : ℝ) * Real.sqrt (D : ℝ) ≤ (a₂ : ℝ) + (b₂ : ℝ) * Real.sqrt (D : ℝ) := by
  have h0 := quadNonposZ_sound h
  push_cast at h0
  linarith

/-- If `x : ℝ` is irrational, `n : ℤ`, `b ≥ 1`, `d : ℕ`, and `e = x - n` satisfies
`d / b ≤ e ≤ (d + 1) / b` with `0 ≤ e` (case `e ≥ 0`), or
`d / b ≤ 1 + e ≤ (d + 1) / b` (case `e < 0`), then `⌊b * x⌋ - b * ⌊x⌋ = d`. -/
theorem intFloor_mul_sub_mul_floor_eq_of_irrational {x : ℝ} (hx : Irrational x) {n : ℤ}
    {b d : ℕ} (hb : 1 ≤ b) (hd : d < b)
    (hcase :
      (((d : ℝ) / (b : ℝ) ≤ x - (n : ℝ) ∧ x - (n : ℝ) ≤ ((d + 1 : ℕ) : ℝ) / (b : ℝ)) ∨
        ((d : ℝ) / (b : ℝ) - 1 ≤ x - (n : ℝ) ∧
          x - (n : ℝ) ≤ ((d + 1 : ℕ) : ℝ) / (b : ℝ) - 1))) :
    ⌊(b : ℝ) * x⌋ - (b : ℤ) * ⌊x⌋ = (d : ℤ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne_rat : ∀ q : ℚ, x ≠ (q : ℝ) := fun q ↦ hx.ne_rat q
  have h_not_int : ∀ m : ℤ, x ≠ (m : ℝ) := fun m ↦ by simpa using hne_rat (m : ℚ)
  have hdb_nonneg : (0 : ℝ) ≤ (d : ℝ) / (b : ℝ) := by positivity
  have h1 : ((d + 1 : ℕ) : ℝ) / (b : ℝ) ≤ 1 := by
    rw [div_le_one hb_pos]; exact_mod_cast (by omega : d + 1 ≤ b)
  rcases hcase with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · have hfloor_x : ⌊x⌋ = n := by
      rw [Int.floor_eq_iff]
      have hne : x ≠ ((n + 1 : ℤ) : ℝ) := h_not_int (n + 1)
      push_cast at hne
      exact ⟨by linarith, lt_of_le_of_ne (by linarith) hne⟩
    have hfloor_bx : ⌊(b : ℝ) * x⌋ = (b : ℤ) * n + (d : ℤ) := by
      rw [Int.floor_eq_iff]
      have hlo' : (d : ℝ) ≤ (b : ℝ) * (x - (n : ℝ)) := by
        rw [mul_comm]; exact (div_le_iff₀ hb_pos).mp hlo
      have hhi' : (b : ℝ) * (x - (n : ℝ)) ≤ ((d + 1 : ℕ) : ℝ) := by
        rw [mul_comm]; exact (le_div_iff₀ hb_pos).mp hhi
      have hne : x ≠ ((((b : ℤ) * n + (d : ℤ) + 1 : ℤ) : ℚ) / (b : ℚ) : ℝ) := by
        simpa [Rat.cast_div] using
          hne_rat ((((b : ℤ) * n + (d : ℤ) + 1 : ℤ) : ℚ) / (b : ℚ))
      have hne' : (b : ℝ) * x ≠ ((b : ℤ) * n + (d : ℤ) : ℝ) + 1 := by
        intro heq; apply hne
        push_cast at heq ⊢
        rw [eq_div_iff hb_pos.ne']; linarith
      push_cast at hhi' hne' ⊢
      exact ⟨by linarith, lt_of_le_of_ne (by linarith) hne'⟩
    rw [hfloor_x, hfloor_bx]; ring
  · have hfloor_x : ⌊x⌋ = n - 1 := by
      rw [Int.floor_eq_iff]
      have hne : x ≠ (n : ℝ) := h_not_int n
      push_cast
      exact ⟨by linarith, lt_of_le_of_ne (by linarith) (by simpa using hne)⟩
    have hfloor_bx : ⌊(b : ℝ) * x⌋ = (b : ℤ) * (n - 1) + (d : ℤ) := by
      rw [Int.floor_eq_iff]
      have hlo' : (d : ℝ) - (b : ℝ) ≤ (b : ℝ) * (x - (n : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hlo hb_pos.le
        rw [mul_sub, mul_div_cancel₀ _ hb_pos.ne', mul_one] at this; exact this
      have hhi' : (b : ℝ) * (x - (n : ℝ)) ≤ ((d + 1 : ℕ) : ℝ) - (b : ℝ) := by
        have h1' := mul_le_mul_of_nonneg_left hhi hb_pos.le
        have h2' : (b : ℝ) * (((d + 1 : ℕ) : ℝ) / (b : ℝ) - 1) =
            ((d + 1 : ℕ) : ℝ) - (b : ℝ) := by
          rw [mul_sub, mul_div_cancel₀ _ hb_pos.ne', mul_one]
        linarith
      have hne : x ≠ ((((b : ℤ) * (n - 1) + (d : ℤ) + 1 : ℤ) : ℚ) / (b : ℚ) : ℝ) := by
        simpa [Rat.cast_div] using
          hne_rat ((((b : ℤ) * (n - 1) + (d : ℤ) + 1 : ℤ) : ℚ) / (b : ℚ))
      have hne' : (b : ℝ) * x ≠ ((b : ℤ) * (n - 1) + (d : ℤ) : ℝ) + 1 := by
        intro heq; apply hne
        push_cast at heq ⊢
        rw [eq_div_iff hb_pos.ne']; linarith
      push_cast at hhi' hne' ⊢
      exact ⟨by linarith, lt_of_le_of_ne (by linarith) hne'⟩
    rw [hfloor_x, hfloor_bx]; ring

/-- Natural-number version of `intFloor_mul_sub_mul_floor_eq_of_irrational` for `0 ≤ x`. -/
theorem natFloor_mul_sub_mul_floor_eq_of_irrational {x : ℝ} (hx : Irrational x) (hx0 : 0 ≤ x)
    {n : ℤ} {b d : ℕ} (hb : 1 ≤ b) (hd : d < b)
    (hcase :
      (((d : ℝ) / (b : ℝ) ≤ x - (n : ℝ) ∧ x - (n : ℝ) ≤ ((d + 1 : ℕ) : ℝ) / (b : ℝ)) ∨
        ((d : ℝ) / (b : ℝ) - 1 ≤ x - (n : ℝ) ∧
          x - (n : ℝ) ≤ ((d + 1 : ℕ) : ℝ) / (b : ℝ) - 1))) :
    ⌊(b : ℝ) * x⌋₊ - b * ⌊x⌋₊ = d := by
  have hZ := intFloor_mul_sub_mul_floor_eq_of_irrational hx hb hd hcase
  have h1 : 0 ≤ (b : ℝ) * x := mul_nonneg (Nat.cast_nonneg b) hx0
  have hf1 : ⌊(b : ℝ) * x⌋ = (⌊(b : ℝ) * x⌋₊ : ℤ) :=
    (Int.natCast_floor_eq_floor h1).symm
  have hf2 : ⌊x⌋ = (⌊x⌋₊ : ℤ) := (Int.natCast_floor_eq_floor hx0).symm
  rw [hf1, hf2] at hZ
  omega

/-! ### Part 2: Base-`b` Digit Extraction Definitions -/

/-- The integer-valued `n`-th base-`b` digit `⌊b^{n+1} x⌋ - b ⌊b^n x⌋` of `x : ℝ`. -/
noncomputable def baseBDigitInt (b : ℕ) (x : ℝ) (n : ℕ) : ℤ :=
  ⌊(b : ℝ) ^ (n + 1) * x⌋ - (b : ℤ) * ⌊(b : ℝ) ^ n * x⌋

/-- Explicit formula for `baseBDigitInt`. -/
theorem baseBDigitInt_def (b : ℕ) (x : ℝ) (n : ℕ) :
    baseBDigitInt b x n = ⌊(b : ℝ) ^ (n + 1) * x⌋ - (b : ℤ) * ⌊(b : ℝ) ^ n * x⌋ := by rfl

/-- The `ℕ`-valued `n`-th base-`b` digit to the right of the radix point of a real number `x`. -/
noncomputable def baseBDigit (b : ℕ) (x : ℝ) (n : ℕ) : ℕ := (baseBDigitInt b x n).toNat

/-- Explicit formula for `baseBDigit`. -/
theorem baseBDigit_def (b : ℕ) (x : ℝ) (n : ℕ) :
    baseBDigit b x n = (baseBDigitInt b x n).toNat := by rfl

/-- The `n`-th fractional base-`b` digit `D_b(n)` of the golden ratio `φ`. -/
noncomputable def phiBaseBDigit (b n : ℕ) : ℕ := baseBDigit b Real.goldenRatio n

/-- Explicit formula for `phiBaseBDigit`. -/
theorem phiBaseBDigit_def (b n : ℕ) : phiBaseBDigit b n = baseBDigit b Real.goldenRatio n := by rfl

/-- The golden-ratio multiplier difference `⌊b q φ⌋₊ - b ⌊q φ⌋₊` evaluated on `q : ℕ`. -/
noncomputable def phiDigitDiff (b q : ℕ) : ℕ :=
  ⌊((b * q : ℕ) : ℝ) * Real.goldenRatio⌋₊ - b * ⌊(q : ℝ) * Real.goldenRatio⌋₊

/-- Explicit formula for `phiDigitDiff`. -/
theorem phiDigitDiff_def (b q : ℕ) : phiDigitDiff b q =
    ⌊((b * q : ℕ) : ℝ) * Real.goldenRatio⌋₊ - b * ⌊(q : ℝ) * Real.goldenRatio⌋₊ := by rfl

/-! ### Part 3: MSB-First Zeckendorf Binary Words and Parity Automaton -/

/-- One-step Fibonacci state transition on `(F_k, F_{k+1})`-weighted partial evaluations. -/
@[expose] def zeckPairStep (p : ℕ × ℕ) (a : Fin 2) : ℕ × ℕ :=
  (p.2 + a.val, p.1 + p.2 + 2 * a.val)

/-- Explicit formula for `zeckPairStep`. -/
theorem zeckPairStep_def (p : ℕ × ℕ) (a : Fin 2) :
    zeckPairStep p a = (p.2 + a.val, p.1 + p.2 + 2 * a.val) := rfl

/-- Simultaneous evaluation `(zeckWordEval w, zeckWordShiftEval w)` via `zeckPairStep`. -/
@[expose] def zeckWordPair (w : List (Fin 2)) : ℕ × ℕ := w.foldl zeckPairStep (0, 0)

/-- Explicit formula for `zeckWordPair`. -/
theorem zeckWordPair_def (w : List (Fin 2)) : zeckWordPair w = w.foldl zeckPairStep (0, 0) := rfl

/-- MSB-first Zeckendorf evaluation `[w]_F = ∑_{1 ≤ i ≤ t} w_i F_{t + 2 - i}`. -/
@[expose] def zeckWordEval (w : List (Fin 2)) : ℕ := (zeckWordPair w).1

/-- Explicit formula for `zeckWordEval`. -/
theorem zeckWordEval_def (w : List (Fin 2)) : zeckWordEval w = (zeckWordPair w).1 := rfl

/-- Shifted MSB-first Zeckendorf evaluation `[w 0]_F = ∑_{1 ≤ i ≤ t} w_i F_{t + 3 - i}`. -/
@[expose] def zeckWordShiftEval (w : List (Fin 2)) : ℕ := (zeckWordPair w).2

/-- Explicit formula for `zeckWordShiftEval`. -/
theorem zeckWordShiftEval_def (w : List (Fin 2)) :
    zeckWordShiftEval w = (zeckWordPair w).2 := rfl

/-- A binary word `w : List (Fin 2)` is a valid Zeckendorf word if it has no `"11"` factor. -/
@[expose] def IsValidZeckWord (w : List (Fin 2)) : Prop :=
  w.IsChain (fun a b ↦ ¬(a = 1 ∧ b = 1))

/-- Explicit definition of `IsValidZeckWord`. -/
theorem isValidZeckWord_def (w : List (Fin 2)) :
    IsValidZeckWord w ↔ w.IsChain (fun a b ↦ ¬(a = 1 ∧ b = 1)) := Iff.rfl

instance instDecidablePredIsValidZeckWord : DecidablePred IsValidZeckWord :=
  fun w ↦ inferInstanceAs (Decidable (w.IsChain (fun a b ↦ ¬(a = 1 ∧ b = 1))))

/-- A binary word `w : List (Fin 2)` is canonical if it is valid and has no leading `0`. -/
@[expose] def IsCanonicalZeckWord (w : List (Fin 2)) : Prop :=
  IsValidZeckWord w ∧ ∀ h : w ≠ [], w.head h = 1

/-- Explicit definition of `IsCanonicalZeckWord`. -/
theorem isCanonicalZeckWord_def (w : List (Fin 2)) :
    IsCanonicalZeckWord w ↔ IsValidZeckWord w ∧ ∀ h : w ≠ [], w.head h = 1 := Iff.rfl

instance instDecidablePredIsCanonicalZeckWord :
    DecidablePred IsCanonicalZeckWord := fun w ↦ by
  rw [isCanonicalZeckWord_def]
  cases w with
  | nil => exact isTrue ⟨List.IsChain.nil, fun h ↦ (h rfl).elim⟩
  | cons a t =>
    exact inferInstanceAs
      (Decidable (IsValidZeckWord (a :: t) ∧ ∀ h : a :: t ≠ [], (a :: t).head h = 1))

/-- The canonical MSB-first Zeckendorf binary word `(n)_F : List (Fin 2)` of `n : ℕ`. -/
@[expose] def zeckWord (n : ℕ) : List (Fin 2) :=
  ((List.range (Nat.greatestFib n - 1)).reverse).map
    (fun k ↦ if k + 2 ∈ n.zeckendorf then 1 else 0)

/-- Explicit formula for `zeckWord`. -/
theorem zeckWord_def (n : ℕ) : zeckWord n = ((List.range (Nat.greatestFib n - 1)).reverse).map
    (fun k ↦ if k + 2 ∈ n.zeckendorf then 1 else 0) := rfl

/-- The Binet conjugate residual `(zeckWordShiftEval w : ℝ) - (zeckWordEval w : ℝ) * φ`. -/
noncomputable def zeckBinetError (w : List (Fin 2)) : ℝ :=
  (zeckWordShiftEval w : ℝ) - (zeckWordEval w : ℝ) * Real.goldenRatio

/-- Explicit formula for `zeckBinetError`. -/
theorem zeckBinetError_def (w : List (Fin 2)) :
    zeckBinetError w =
      (zeckWordShiftEval w : ℝ) - (zeckWordEval w : ℝ) * Real.goldenRatio := by rfl

/-- State space of the 5-state Zeckendorf parity and validity automaton. -/
inductive ZeckParityState | zero | one | oddZero | evenZero | dead deriving DecidableEq

instance instFintypeZeckParityState : Fintype ZeckParityState where
  elems := {.zero, .one, .oddZero, .evenZero, .dead}
  complete x := by cases x <;> decide

/-- Transition function of the 5-state Zeckendorf parity and validity automaton. -/
@[expose] def zeckParityStep : ZeckParityState → Fin 2 → ZeckParityState
  | .zero, 0 => .zero
  | .zero, 1 => .one
  | .one, 0 => .oddZero
  | .one, 1 => .dead
  | .oddZero, 0 => .evenZero
  | .oddZero, 1 => .one
  | .evenZero, 0 => .oddZero
  | .evenZero, 1 => .one
  | .dead, _ => .dead

/-- State reached by running `zeckParityStep` on `w : List (Fin 2)` from `ZeckParityState.zero`. -/
@[expose] def zeckParityEval (w : List (Fin 2)) : ZeckParityState :=
  w.foldl zeckParityStep .zero

/-- Explicit definition of `zeckParityEval`. -/
theorem zeckParityEval_def (w : List (Fin 2)) :
    zeckParityEval w = w.foldl zeckParityStep .zero := rfl

/-- Floor offset output attached to each `ZeckParityState` (`1` on `one`/`evenZero`, else `0`). -/
@[expose] def zeckParityOffset : ZeckParityState → ℕ
  | .one | .evenZero => 1
  | .zero | .oddZero | .dead => 0

/-- The 5-state Mathlib `DFA` accepting valid Zeckendorf binary words (`q ≠ .dead`). -/
@[expose] def zeckParityDFA : DFA (Fin 2) ZeckParityState where
  step := zeckParityStep
  start := .zero
  accept := {q | q ≠ .dead}

/-- The 5-state `TauCeti.DFAO` outputting the floor offset `zeckParityOffset`. -/
@[expose] def zeckParityDFAO : TauCeti.DFAO (Fin 2) ZeckParityState ℕ where
  step := zeckParityStep
  start := .zero
  output := zeckParityOffset

/-! ### Part 4: Partial DFAOs with Implicit Dead States and Section 5 SAT Encodings -/

/-- A partial deterministic finite automaton with output (`PartialDFAO`), where missing transitions
transition to an implicit dead state (`none : Option σ`) and states may have partial outputs
(`Option Δ`, as in outputless intermediate states that cannot terminate valid representations). -/
@[ext]
structure PartialDFAO (α : Type*) (σ : Type*) (Δ : Type*) where
  /-- Partial transition function mapping a state and input symbol to an optional next state. -/
  step : σ → α → Option σ
  /-- Initial state of the automaton. -/
  start : σ
  /-- Partial output function assigning an optional output symbol to each state. -/
  output : σ → Option Δ

namespace PartialDFAO

variable {α σ Δ : Type*} (M : PartialDFAO α σ Δ)

/-- Single-step transition lifted to `Option σ`, where `none` represents the implicit dead
state. -/
@[expose] def stepOpt (s : Option σ) (a : α) : Option σ :=
  s.bind (fun q ↦ M.step q a)

@[simp, grind =] theorem stepOpt_none (a : α) : M.stepOpt none a = none := rfl
@[simp, grind =] theorem stepOpt_some (q : σ) (a : α) : M.stepOpt (some q) a = M.step q a := rfl

/-- Multi-step evaluation of `M` on an input word `w` starting from an optional state `s0`. -/
@[expose] def evalFrom (s0 : Option σ) (w : List α) : Option σ :=
  w.foldl (fun s a ↦ s.bind (fun q ↦ M.step q a)) s0

/-- State reached by running `M` on `w` from `some M.start` (`none` if a missing transition is
encountered). -/
@[expose] def eval (w : List α) : Option σ :=
  M.evalFrom (some M.start) w

/-- Output produced by `M` on input word `w`, or `none` if `M` reaches the implicit dead state or
an outputless state. -/
@[expose] def compute (w : List α) : Option Δ :=
  (M.eval w).bind M.output

/-- Explicit formula for `PartialDFAO.compute`. -/
theorem compute_def (w : List α) : M.compute w = (M.eval w).bind M.output := rfl

/-- The SAT compact-encoding transition predicate `y_{l, p, q}` holds when state `p` transitions to
state `q` on input label `l`. -/
@[expose] def hasTrans (l : α) (p q : σ) : Prop :=
  M.step p l = some q

instance [DecidableEq σ] (l : α) (p q : σ) : Decidable (M.hasTrans l p q) :=
  inferInstanceAs (Decidable (M.step p l = some q))

/-- Predicate stating that the start state of `M` has a self-loop on the digit `zero`
(`y_{0,0,0}`). -/
@[expose] def HasLeadingZeroLoop (zero : α) : Prop :=
  M.hasTrans zero M.start M.start

instance [DecidableEq σ] (zero : α) : Decidable (M.HasLeadingZeroLoop zero) :=
  inferInstanceAs (Decidable (M.hasTrans zero M.start M.start))

@[simp, grind =]
theorem hasTrans_iff (l : α) (p q : σ) : M.hasTrans l p q ↔ M.step p l = some q := Iff.rfl

@[simp, grind =]
theorem hasLeadingZeroLoop_iff (zero : α) :
    M.HasLeadingZeroLoop zero ↔ M.step M.start zero = some M.start := Iff.rfl

@[simp, grind =] theorem evalFrom_nil (s0 : Option σ) : M.evalFrom s0 [] = s0 := rfl

@[simp, grind =] theorem evalFrom_cons (s0 : Option σ) (a : α) (w : List α) :
    M.evalFrom s0 (a :: w) = M.evalFrom (s0.bind (fun q ↦ M.step q a)) w := rfl

@[simp, grind =] theorem evalFrom_some_cons (q : σ) (a : α) (w : List α) :
    M.evalFrom (some q) (a :: w) = M.evalFrom (M.step q a) w := rfl

@[simp, grind =] theorem evalFrom_append (s0 : Option σ) (w₁ w₂ : List α) :
    M.evalFrom s0 (w₁ ++ w₂) = M.evalFrom (M.evalFrom s0 w₁) w₂ := List.foldl_append

/-- Once in the implicit dead state `none`, `evalFrom` remains at `none` on any remaining input. -/
@[simp, grind =] theorem evalFrom_none (w : List α) : M.evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

@[simp, grind =] theorem eval_nil : M.eval [] = some M.start := rfl

@[simp, grind =] theorem eval_cons (a : α) (w : List α) :
    M.eval (a :: w) = M.evalFrom (M.step M.start a) w := rfl

@[simp, grind =] theorem eval_append (w₁ w₂ : List α) :
    M.eval (w₁ ++ w₂) = M.evalFrom (M.eval w₁) w₂ := M.evalFrom_append (some M.start) w₁ w₂

@[grind =] theorem eval_append_singleton (w : List α) (a : α) :
    M.eval (w ++ [a]) = (M.eval w).bind (fun q ↦ M.step q a) := by
  rw [eval_append]; rfl

@[simp, grind =] theorem compute_nil : M.compute [] = M.output M.start := rfl

/-- If `M.eval w = none`, then `M.compute w = none`. -/
theorem compute_eq_none_of_eval_eq_none {w : List α} (h : M.eval w = none) :
    M.compute w = none := by simp [compute, h]

/-- Totalization of a `PartialDFAO` as a `TauCeti.DFAO` with state space `Option σ` (adding `none`
as an explicit absorbing dead state) and output alphabet `Option Δ`. -/
@[expose] def toDFAO : TauCeti.DFAO α (Option σ) (Option Δ) where
  step s a := s.bind (fun q ↦ M.step q a)
  start := some M.start
  output s := s.bind M.output

@[simp] theorem toDFAO_evalFrom (s0 : Option σ) (w : List α) :
    M.toDFAO.evalFrom s0 w = M.evalFrom s0 w := by
  induction w generalizing s0 with
  | nil => exact TauCeti.DFAO.evalFrom_nil M.toDFAO s0
  | cons a u ih =>
    rw [TauCeti.DFAO.evalFrom_cons, evalFrom_cons]
    exact ih (s0.bind (fun q ↦ M.step q a))

/-- Evaluating `M.toDFAO` agrees with `M.eval` on every input word. -/
@[simp] theorem toDFAO_eval (w : List α) : M.toDFAO.eval w = M.eval w := by
  rw [TauCeti.DFAO.eval_eq_evalFrom]
  exact M.toDFAO_evalFrom (some M.start) w

/-- Applying `M.toDFAO.output` to `M.toDFAO.eval w` agrees with `M.compute w` on every input
word. -/
theorem toDFAO_output_eval (w : List α) :
    M.toDFAO.output (M.toDFAO.eval w) = M.compute w := by
  rw [M.toDFAO_eval w]; rfl

/-- If state `q` has a self-loop on `a`, then reading `k` copies of `a` from `some q` before `w`
reaches the same state as reading `w` from `some q`. -/
theorem evalFrom_replicate_of_hasTrans_self {a : α} {q : σ} (hloop : M.hasTrans a q q)
    (k : ℕ) (w : List α) :
    M.evalFrom (some q) (List.replicate k a ++ w) = M.evalFrom (some q) w := by
  induction k with
  | zero => simp
  | succ _ ih => rw [List.replicate_succ, List.cons_append, evalFrom_some_cons, hloop, ih]

/-- Leading-zero invariance of `eval`: when the start state has a self-loop on `zero`, prepending
any number of leading `zero` digits does not affect the reached state. -/
theorem eval_replicate_zero_append {zero : α} (hloop : M.hasTrans zero M.start M.start)
    (k : ℕ) (w : List α) :
    M.eval (List.replicate k zero ++ w) = M.eval w :=
  M.evalFrom_replicate_of_hasTrans_self hloop k w

/-- Leading-zero invariance of `compute`: when the start state has a self-loop on `zero`,
prepending any number of leading `zero` digits does not affect the output. -/
theorem compute_replicate_zero_append {zero : α} (hloop : M.hasTrans zero M.start M.start)
    (k : ℕ) (w : List α) :
    M.compute (List.replicate k zero ++ w) = M.compute w := by
  simp [compute, M.eval_replicate_zero_append hloop k w]

/-- Myhill–Nerode minimality of a `PartialDFAO` `M`: every state is reachable from `M.start`,
every state is live (some suffix reaches a defined output), and every pair of distinct states is
distinguished by some suffix `u` yielding different outputs under
`(M.evalFrom (some ·) u).bind M.output`. -/
def IsMinimal : Prop :=
  (∀ q : σ, ∃ w : List α, M.eval w = some q) ∧
  (∀ q : σ, ∃ u : List α, (M.evalFrom (some q) u).bind M.output ≠ none) ∧
  (∀ q₁ q₂ : σ, q₁ ≠ q₂ →
    ∃ u : List α,
      (M.evalFrom (some q₁) u).bind M.output ≠ (M.evalFrom (some q₂) u).bind M.output)

/-- Any `PartialDFAO` `N` computing the exact same partial function `List α → Option Δ` as a
minimal `PartialDFAO` `M` has at least as many states as `M` (`Fintype.card σ ≤ Fintype.card τ`). -/
theorem card_le_of_isMinimal [Fintype σ] {τ : Type*} [Fintype τ]
    (hmin : M.IsMinimal) (N : PartialDFAO α τ Δ) (heq : ∀ w, N.compute w = M.compute w) :
    Fintype.card σ ≤ Fintype.card τ := by
  classical
  choose rep hrep using hmin.1
  have hdef : ∀ q : σ, ∃ r : τ, N.eval (rep q) = some r := by
    intro q
    cases hN : N.eval (rep q) with
    | some r => exact ⟨r, rfl⟩
    | none =>
      rcases hmin.2.1 q with ⟨u, hu⟩
      have hcomp := heq (rep q ++ u)
      simp only [compute, eval_append, hN, evalFrom_none, Option.bind, hrep q] at hcomp
      exact (hu hcomp.symm).elim
  choose f hf using hdef
  have hinj : Function.Injective f := by
    intro q₁ q₂ hfq
    by_contra hne
    rcases hmin.2.2 q₁ q₂ hne with ⟨u, hu⟩
    have h1 := heq (rep q₁ ++ u)
    have h2 := heq (rep q₂ ++ u)
    simp only [compute, eval_append, hf q₁, hf q₂, hrep q₁, hrep q₂, hfq] at h1 h2
    exact hu (h1.symm.trans h2)
  exact Fintype.card_le_of_injective f hinj

end PartialDFAO

/-- Explicit `List.foldl` characterization of `TauCeti.DFAO.eval`. -/
theorem dfao_eval_eq_foldl {α σ Δ : Type*} (M : TauCeti.DFAO α σ Δ) (w : List α) :
    M.eval w = w.foldl M.step M.start := by
  induction w using List.reverseRecOn with
  | nil => exact M.eval_nil
  | append_singleton w a ih => rw [M.eval_append_singleton, ih, List.foldl_append]; rfl

/-- A partial deterministic finite automaton with implicit dead sink `none`. -/
structure PartialDFA (α : Type*) (σ : Type*) where
  /-- Partial transition function; `none` denotes transition to the implicit dead state. -/
  step : σ → α → Option σ
  /-- Initial state. -/
  start : σ
  /-- Accepting live states. -/
  accept : Set σ

namespace PartialDFA

variable {α σ : Type*} (M : PartialDFA α σ)

/-- Totalize a partial DFA by adjoining the implicit dead state `none`. -/
@[expose] def toDFA : DFA α (Option σ) where
  step q a := q.bind (fun s ↦ M.step s a)
  start := some M.start
  accept := some '' M.accept

@[simp] theorem toDFA_step (q : Option σ) (a : α) :
    M.toDFA.step q a = q.bind (fun s ↦ M.step s a) := rfl

@[simp] theorem toDFA_start : M.toDFA.start = some M.start := rfl

@[simp] theorem toDFA_accept : M.toDFA.accept = some '' M.accept := rfl

/-- Evaluate `M` from an optional state `q` along a word `w`. -/
@[expose] def evalFrom (q : Option σ) (w : List α) : Option σ :=
  w.foldl (fun s a ↦ s.bind (fun r ↦ M.step r a)) q

theorem evalFrom_def (q : Option σ) (w : List α) :
    M.evalFrom q w = w.foldl (fun s a ↦ s.bind (fun r ↦ M.step r a)) q := rfl

@[simp] theorem evalFrom_nil (q : Option σ) : M.evalFrom q [] = q := rfl

@[simp] theorem evalFrom_cons (q : Option σ) (a : α) (w : List α) :
    M.evalFrom q (a :: w) = M.evalFrom (q.bind (fun r ↦ M.step r a)) w := rfl

@[simp] theorem evalFrom_some_cons (s : σ) (a : α) (w : List α) :
    M.evalFrom (some s) (a :: w) = M.evalFrom (M.step s a) w := rfl

@[simp] theorem evalFrom_none (w : List α) : M.evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simpa [evalFrom_cons] using ih

theorem evalFrom_append (q : Option σ) (u v : List α) :
    M.evalFrom q (u ++ v) = M.evalFrom (M.evalFrom q u) v := by
  simp [evalFrom]

theorem evalFrom_eq_toDFA (q : Option σ) (w : List α) :
    M.evalFrom q w = M.toDFA.evalFrom q w := rfl

/-- Evaluate `M` from `some M.start` along a word `w`. -/
@[expose] def eval (w : List α) : Option σ := M.evalFrom (some M.start) w

theorem eval_def (w : List α) : M.eval w = M.evalFrom (some M.start) w := rfl

@[simp] theorem eval_nil : M.eval [] = some M.start := rfl

theorem eval_append (u v : List α) : M.eval (u ++ v) = M.evalFrom (M.eval u) v :=
  M.evalFrom_append (some M.start) u v

theorem eval_eq_toDFA (w : List α) : M.eval w = M.toDFA.eval w := rfl

/-- Language accepted by the partial DFA `M`. -/
@[expose] def accepts : Language α := {w | ∃ s ∈ M.accept, M.eval w = some s}

theorem accepts_def : M.accepts = {w | ∃ s ∈ M.accept, M.eval w = some s} := rfl

@[simp] theorem mem_accepts_iff (w : List α) :
    w ∈ M.accepts ↔ ∃ s ∈ M.accept, M.eval w = some s := Iff.rfl

theorem accepts_eq_toDFA_accepts : M.accepts = M.toDFA.accepts := by
  ext w
  simp only [mem_accepts_iff, DFA.mem_accepts, toDFA_accept, Set.mem_image, eval_eq_toDFA]
  exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨s, hs, h.symm⟩, fun ⟨s, hs, h⟩ ↦ ⟨s, hs, h.symm⟩⟩

end PartialDFA

/-- Subtype of Myhill–Nerode equivalence classes of `L` that admit an accepting continuation. -/
@[expose] def LiveNerodeQuotient {α : Type*} (L : Language α) : Type _ :=
  {q : L.NerodeQuotient // ∃ u w : List α, L.nerodeQuotientMk u = q ∧ u ++ w ∈ L}

/-- Number of live Myhill–Nerode states of a language `L` (minimum live-state count of any partial
DFA recognizing `L`). -/
noncomputable def liveStateCount {α : Type*} (L : Language α) : ℕ :=
  Nat.card (LiveNerodeQuotient L)

/-- Every regular language has finitely many live Myhill–Nerode states. -/
theorem finite_liveNerodeQuotient_of_isRegular {α : Type*} {L : Language α}
    (hreg : L.IsRegular) : Finite (LiveNerodeQuotient L) := by
  have hfin : Finite L.NerodeQuotient := L.isRegular_iff_finite_nerodeQuotient.mp hreg
  exact inferInstanceAs (Finite {q : L.NerodeQuotient // _})

/-- Every finite partial DFA recognizing `L` has at least `liveStateCount L` live states. -/
theorem liveStateCount_le_of_partialDFA_accepts_eq {α σ : Type*} [Finite σ]
    {M : PartialDFA α σ} {L : Language α} (hM : M.toDFA.accepts = L) :
    liveStateCount L ≤ Nat.card σ := by
  classical
  have hlive : ∀ q : LiveNerodeQuotient L, ∃ s : σ, M.toDFA.eval q.1.out = some s := by
    intro ⟨q, u, w, hu, huw⟩
    have hcong : L.NerodeCongruence q.out u :=
      (L.nerodeQuotientMk_eq_iff).mp ((L.nerodeQuotientMk_out q).trans hu.symm)
    have hmem : q.out ++ w ∈ M.toDFA.accepts := by
      rw [hM]; exact (L.nerodeCongruence_iff_forall.mp hcong w).mpr huw
    rw [DFA.mem_accepts, DFA.eval_append] at hmem
    cases hq : M.toDFA.eval q.out with
    | some s => exact ⟨s, rfl⟩
    | none =>
      rw [hq, ← M.evalFrom_eq_toDFA, M.evalFrom_none] at hmem
      rcases hmem with ⟨s, _, hs⟩
      cases hs
  choose f hf using hlive
  have hinj : Function.Injective f := by
    intro q₁ q₂ hfq
    apply Subtype.ext
    have h1 : M.toDFA.eval q₁.1.out = M.toDFA.eval q₂.1.out := by rw [hf q₁, hf q₂, hfq]
    have hcong := L.nerodeCongruence_of_eval_eq hM h1
    rw [← L.nerodeQuotientMk_out q₁.1, ← L.nerodeQuotientMk_out q₂.1]
    exact (L.nerodeQuotientMk_eq_iff).mpr hcong
  exact Nat.card_le_card_of_injective f hinj

/-- Any `n` live, pairwise Myhill–Nerode distinguishable words yield `n ≤ liveStateCount L`. -/
theorem le_liveStateCount_of_distinguishable {α : Type*} (L : Language α)
    [Finite (LiveNerodeQuotient L)] {n : ℕ} (u : Fin n → List α)
    (hdist : ∀ i j : Fin n, i ≠ j → ¬ L.NerodeCongruence (u i) (u j))
    (hlive : ∀ i : Fin n, ∃ w : List α, u i ++ w ∈ L) :
    n ≤ liveStateCount L := by
  let f : Fin n → LiveNerodeQuotient L := fun i ↦
    ⟨L.nerodeQuotientMk (u i), u i, (hlive i).choose, rfl, (hlive i).choose_spec⟩
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact hdist i j hne ((L.nerodeQuotientMk_eq_iff).mp (congrArg Subtype.val hij))
  simpa [liveStateCount] using Nat.card_le_card_of_injective f hinj

/-- Leading-zero invariance of `PartialDFA.eval`. -/
theorem partialDFA_eval_replicate_zero_append {α σ : Type*}
    (M : PartialDFA α σ) {zero : α}
    (hloop : M.step M.start zero = some M.start) (k : ℕ) (w : List α) :
    M.eval (List.replicate k zero ++ w) = M.eval w := by
  induction k with
  | zero => simp
  | succ _ ih =>
    rw [List.replicate_succ, List.cons_append, PartialDFA.eval_def,
      PartialDFA.evalFrom_some_cons, hloop]
    exact ih

/-- Leading-zero invariance of `PartialDFA.accepts`. -/
theorem partialDFA_mem_accepts_replicate_zero_append_iff {α σ : Type*}
    (M : PartialDFA α σ) {zero : α}
    (hloop : M.step M.start zero = some M.start) (k : ℕ) (w : List α) :
    List.replicate k zero ++ w ∈ M.accepts ↔ w ∈ M.accepts := by
  simp [PartialDFA.mem_accepts_iff,
    partialDFA_eval_replicate_zero_append M hloop k w]

/-! ### Part 5: Section 5 SAT Encoding Predicates -/

/-- The metallic-mean Ostrowski SAT encoding for a partial DFAO over `Fin (d₁ + 1)`:
1. No state has a self-loop on the maximum digit `d₁` (`⋀_{i ∈ Q} ¬ y_{d₁, i, i}`);
2. Whenever `i ≠ j` and `i` transitions to `j` on `d₁`, state `j` has no outgoing transition on
   any nonzero label `1 ≤ l ≤ d₁` (`⋀_{i ≠ j} ⋀_{1 ≤ l ≤ d₁} (y_{d₁, i, j} → ¬ y_{l, j, k})`). -/
@[expose] def SatisfiesMetallicEncoding {d₁ : ℕ} {Q Δ : Type*}
    (M : PartialDFAO (Fin (d₁ + 1)) Q Δ) : Prop :=
  (∀ i : Q, ¬ M.hasTrans (Fin.last d₁) i i) ∧
    (∀ i j k : Q, i ≠ j → ∀ l : Fin (d₁ + 1), 1 ≤ l.val →
      M.hasTrans (Fin.last d₁) i j → ¬ M.hasTrans l j k)

instance {d₁ : ℕ} {Q Δ : Type*} [Fintype Q] [DecidableEq Q]
    (M : PartialDFAO (Fin (d₁ + 1)) Q Δ) : Decidable (SatisfiesMetallicEncoding M) :=
  inferInstanceAs (Decidable
    ((∀ i : Q, ¬ M.hasTrans (Fin.last d₁) i i) ∧
      (∀ i j k : Q, i ≠ j → ∀ l : Fin (d₁ + 1), 1 ≤ l.val →
        M.hasTrans (Fin.last d₁) i j → ¬ M.hasTrans l j k)))

/-- The purely periodic Ostrowski SAT encoding (Table 3, repaired Row 2 matching the Meaning column
"No states other than the start state can have a self-loop on any label", i.e. `0 ≤ k ≤ c`)
relating a partial DFAO `M` over `Fin (c + 1)` to a canonical `PartialDFA` `B` via a state-base
relation `bRel : Q → S → Prop` (`b_{i, s}`). -/
structure SatisfiesOstrowskiBaseEncoding {c : ℕ} {Q S Δ : Type*}
    (M : PartialDFAO (Fin (c + 1)) Q Δ) (B : PartialDFA (Fin (c + 1)) S)
    (bRel : Q → S → Prop) : Prop where
  /-- The start state of `M` has no self-loop on any nonzero label `1 ≤ k ≤ c`. -/
  no_start_nonzero_self_loop :
    ∀ k : Fin (c + 1), 1 ≤ k.val → ¬ M.hasTrans k M.start M.start
  /-- No non-start state of `M` has a self-loop on any label `0 ≤ k ≤ c` (Table 3 Row 2 Meaning). -/
  no_nonstart_self_loop :
    ∀ i : Q, i ≠ M.start → ∀ k : Fin (c + 1), ¬ M.hasTrans k i i
  /-- The start state of `M` is related to the start state of `B`. -/
  start_related : bRel M.start B.start
  /-- Each state of `M` is related to at most one base state of `B`. -/
  at_most_one_base : ∀ i : Q, ∀ s t : S, s ≠ t → bRel i s → ¬ bRel i t
  /-- Each state of `M` is related to at least one base state of `B`. -/
  at_least_one_base : ∀ i : Q, ∃ s : S, bRel i s
  /-- Transition compatibility between `M` and `B` along `bRel`. -/
  transition_compat :
    ∀ (i j : Q) (s t : S) (k : Fin (c + 1)),
      B.step s k ≠ some t → bRel i s ∧ bRel j t → ¬ M.hasTrans k i j

/-- The literal printed Range of Table 3 Row 2 (`arxiv2.tex:797–798`), which restricts
`¬ y_{k, i, i}` on non-start states to `1 ≤ k ≤ c` (omitting `k = 0`). Retained to formalize the
11-state counterexample refuting 12-state minimality of `wal21DFAO` under the printed range. -/
structure SatisfiesOstrowskiBaseEncodingLiteral {c : ℕ} {Q S Δ : Type*}
    (M : PartialDFAO (Fin (c + 1)) Q Δ) (B : PartialDFA (Fin (c + 1)) S)
    (bRel : Q → S → Prop) : Prop where
  /-- The start state of `M` has no self-loop on any nonzero label `1 ≤ k ≤ c`. -/
  no_start_nonzero_self_loop :
    ∀ k : Fin (c + 1), 1 ≤ k.val → ¬ M.hasTrans k M.start M.start
  /-- Literal printed Range of Table 3 Row 2: no non-start state has a self-loop on `1 ≤ k ≤ c`. -/
  no_nonstart_self_loop :
    ∀ i : Q, i ≠ M.start → ∀ k : Fin (c + 1), 1 ≤ k.val → ¬ M.hasTrans k i i
  /-- The start state of `M` is related to the start state of `B`. -/
  start_related : bRel M.start B.start
  /-- Each state of `M` is related to at most one base state of `B`. -/
  at_most_one_base : ∀ i : Q, ∀ s t : S, s ≠ t → bRel i s → ¬ bRel i t
  /-- Each state of `M` is related to at least one base state of `B`. -/
  at_least_one_base : ∀ i : Q, ∃ s : S, bRel i s
  /-- Transition compatibility between `M` and `B` along `bRel`. -/
  transition_compat :
    ∀ (i j : Q) (s t : S) (k : Fin (c + 1)),
      B.step s k ≠ some t → bRel i s ∧ bRel j t → ¬ M.hasTrans k i j

/-- The repaired Table 3 encoding (`0 ≤ k ≤ c`) implies the literal printed Range (`1 ≤ k ≤ c`). -/
theorem SatisfiesOstrowskiBaseEncoding.toLiteral {c : ℕ} {Q S Δ : Type*}
    {M : PartialDFAO (Fin (c + 1)) Q Δ} {B : PartialDFA (Fin (c + 1)) S}
    {bRel : Q → S → Prop} (h : SatisfiesOstrowskiBaseEncoding M B bRel) :
    SatisfiesOstrowskiBaseEncodingLiteral M B bRel where
  no_start_nonzero_self_loop := h.no_start_nonzero_self_loop
  no_nonstart_self_loop := fun i hi k _ ↦ h.no_nonstart_self_loop i hi k
  start_related := h.start_related
  at_most_one_base := h.at_most_one_base
  at_least_one_base := h.at_least_one_base
  transition_compat := h.transition_compat

/-- A partial DFAO `M` matches a digit-set dictionary `dict : List (List α × Δ)` if `M.compute w`
equals `some d` for every `(w, d) ∈ dict`. -/
@[expose] def MatchesDictionary {α Q Δ : Type*} (M : PartialDFAO α Q Δ)
    (dict : List (List α × Δ)) : Prop :=
  ∀ entry ∈ dict, M.compute entry.1 = some entry.2

instance {α Q Δ : Type*} [DecidableEq Δ] (M : PartialDFAO α Q Δ)
    (dict : List (List α × Δ)) : Decidable (MatchesDictionary M dict) :=
  inferInstanceAs (Decidable (∀ entry ∈ dict, M.compute entry.1 = some entry.2))

/-- A partial DFAO `M` over `Fin (d₁ + 1)` is a compliant metallic-mean DFAO for a digit-set
dictionary `dict` if it has a start-state leading-zero self-loop, satisfies the Section 5.1
metallic-mean Ostrowski encoding, and matches `dict`. -/
def IsCompliantMetallicDFAO {d₁ : ℕ} {Q Δ : Type*}
    (M : PartialDFAO (Fin (d₁ + 1)) Q Δ)
    (dict : List (List (Fin (d₁ + 1)) × Δ)) : Prop :=
  M.HasLeadingZeroLoop 0 ∧ SatisfiesMetallicEncoding M ∧ MatchesDictionary M dict

/-- A finite-state partial DFAO `M` is a minimal metallic-mean DFAO for `dict` (Section 5.3) if it
is compliant for `dict` and no compliant metallic-mean DFAO exists on `Fin n` for any state count
`n < Fintype.card Q`. -/
def IsMinimalMetallicDFAO {d₁ : ℕ} {Q Δ : Type*} [Fintype Q]
    (M : PartialDFAO (Fin (d₁ + 1)) Q Δ)
    (dict : List (List (Fin (d₁ + 1)) × Δ)) : Prop :=
  IsCompliantMetallicDFAO M dict ∧
    ∀ n < Fintype.card Q,
      ¬ ∃ M' : PartialDFAO (Fin (d₁ + 1)) (Fin n) Δ, IsCompliantMetallicDFAO M' dict

/-- A partial DFAO `M` over `Fin (c + 1)` is a compliant Ostrowski-base DFAO for base DFA `B` and
digit-set dictionary `dict` if it has a start-state leading-zero self-loop, satisfies the repaired
Table 3 Ostrowski base encoding (`0 ≤ k ≤ c`) for some relation `bRel`, and matches `dict`. -/
def IsCompliantOstrowskiBaseDFAO {c : ℕ} {Q S Δ : Type*}
    (M : PartialDFAO (Fin (c + 1)) Q Δ)
    (B : PartialDFA (Fin (c + 1)) S)
    (dict : List (List (Fin (c + 1)) × Δ)) : Prop :=
  M.HasLeadingZeroLoop 0 ∧
    (∃ bRel : Q → S → Prop, SatisfiesOstrowskiBaseEncoding M B bRel) ∧
    MatchesDictionary M dict

/-- A finite-state partial DFAO `M` is a minimal Ostrowski-base DFAO for base DFA `B` and
dictionary `dict` (Section 5.3) if it is compliant under the repaired Table 3 encoding and no
compliant Ostrowski-base DFAO exists on `Fin n` for any state count `n < Fintype.card Q`. -/
def IsMinimalOstrowskiBaseDFAO {c : ℕ} {Q S Δ : Type*} [Fintype Q]
    (M : PartialDFAO (Fin (c + 1)) Q Δ)
    (B : PartialDFA (Fin (c + 1)) S)
    (dict : List (List (Fin (c + 1)) × Δ)) : Prop :=
  IsCompliantOstrowskiBaseDFAO M B dict ∧
    ∀ n < Fintype.card Q,
      ¬ ∃ M' : PartialDFAO (Fin (c + 1)) (Fin n) Δ, IsCompliantOstrowskiBaseDFAO M' B dict

/-- Compliance with the literal printed Range of Table 3 Row 2 (`1 ≤ k ≤ c`, `arxiv2.tex:798`). -/
def IsCompliantOstrowskiBaseDFAOLiteral {c : ℕ} {Q S Δ : Type*}
    (M : PartialDFAO (Fin (c + 1)) Q Δ)
    (B : PartialDFA (Fin (c + 1)) S)
    (dict : List (List (Fin (c + 1)) × Δ)) : Prop :=
  M.HasLeadingZeroLoop 0 ∧
    (∃ bRel : Q → S → Prop, SatisfiesOstrowskiBaseEncodingLiteral M B bRel) ∧
    MatchesDictionary M dict

/-- Minimality under the literal printed Range of Table 3 Row 2 (`1 ≤ k ≤ c`). -/
def IsMinimalOstrowskiBaseDFAOLiteral {c : ℕ} {Q S Δ : Type*} [Fintype Q]
    (M : PartialDFAO (Fin (c + 1)) Q Δ)
    (B : PartialDFA (Fin (c + 1)) S)
    (dict : List (List (Fin (c + 1)) × Δ)) : Prop :=
  IsCompliantOstrowskiBaseDFAOLiteral M B dict ∧
    ∀ n < Fintype.card Q,
      ¬ ∃ M' : PartialDFAO (Fin (c + 1)) (Fin n) Δ,
          IsCompliantOstrowskiBaseDFAOLiteral M' B dict

end Papers.arxiv_2405_02727
