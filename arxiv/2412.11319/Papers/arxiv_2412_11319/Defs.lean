module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, Bartosz Sobolewski, Maciej
   Ulas, "Binary sequences meet the Fibonacci sequence", arXiv:2412.11319v2,
   https://arxiv.org/abs/2412.11319v2, DOI: https://doi.org/10.1016/j.aam.2025.102914. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Horadam
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Nat.Nth
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Binary-Shifted Meta-Fibonacci Sequences and Ratio Sets

This module develops the foundational sequences, rational-function models, guarded ratio sets,
reset-point sets, and block-substitution invariances for meta-Fibonacci sequences governed by
binary index shifts:
`f(n) = a * f(n - u_n - 1) + b * f(n - u_n - 2)` and its two-sequence generalization
`f̃(n) = a * f̃(n - 1 - u_n) + b * f̃(n - 2 - v_n)` with initial values
`f(0) = 1`, `f(1) = 1`, `f(2) = a + b`.

Both interpretations from the source paper are formalized and bridged:
1. specializations at fixed integer parameters `(a, b) ∈ ℤ²`, with guarded consecutive ratio sets
   in `ℚ` and `ℝ`, the projective ratio sequence in `OnePoint ℝ`, and projective accumulation sets;
2. universal polynomials in `ℚ[a, b]` and rational functions in `ℚ(a, b)`, where all sequence terms
   are proved nonvanishing via specialization at `(1, 1)` and yield upper bounds on the cardinality
   of specialized integer ratio sets.

## Main declarations

* `metaFib`, `twoSeqMetaFib`, `metaFibBaseSeq`: single-sequence and two-sequence binary-shifted
  meta-Fibonacci recurrences over commutative rings, together with the unshifted Horadam base
  sequence (`metaFibBaseSeq_eq_horadam`) and positivity/monotonicity at `(1, 1)` over `ℤ`
  (`one_le_twoSeqMetaFib_one_one`, `one_le_metaFib_one_one`, `metaFib_one_one_sub_two_lt`).
* `MetaFibPolyRing`, `MetaFibRatField`, `paramA`, `paramB`, `metaFibPoly`, `twoSeqMetaFibPoly`,
  `metaFibRat`, `twoSeqMetaFibRat`: universal polynomial and rational-function realizations over
  `ℚ[a, b]` and `ℚ(a, b)`, evaluation bridges (`aeval_metaFibPoly`, `aeval_twoSeqMetaFibPoly`),
  and universal nonvanishing (`metaFibRat_ne_zero`, `twoSeqMetaFibRat_ne_zero`).
* `metaFibRatRatio`, `twoSeqMetaFibRatRatio`, `ratFuncRatioSet`, `twoSeqRatFuncRatioSet`:
  consecutive ratio sequences and value sets in `ℚ(a, b)` together with their nonlinear fractional
  recurrences.
* `seqRatioSet`, `realSeqRatioSet`, `projRatioSeq`, `accPtSetOnePoint`: guarded consecutive ratio
  sets in `ℚ` and `ℝ`, projective ratios and accumulation sets in `OnePoint ℝ`, and specialization
  cardinality bounds (`ncard_seqRatioSet_twoSeqMetaFib_le`, `ncard_seqRatioSet_metaFib_le`).
* `resetSet`, `twoSeqResetSet`, `HasBoundedGaps`, `nth_zero_of_zero_mem`: `(0, 1, 0)` reset sets,
  bounded-gap predicate, and reset-point ratio identities (`metaFibRatRatio_reset_zero`,
  `metaFibRatRatio_reset_one`, `twoSeqMetaFibRatRatio_pair_of_zero_one`,
  `twoSeqMetaFibRatRatio_pair_of_one_zero_zero`, `twoSeqMetaFibRatRatio_pair_of_one_zero_one`).
* `insertBlock0110`, `deleteBlock0110`, `seqRatioSet_metaFib_insertBlock0110`,
  `ratFuncRatioSet_insertBlock0110`, `seqRatioSet_metaFib_deleteBlock0110`,
  `ratFuncRatioSet_deleteBlock0110`: equivalence of `(0, 0, 0) ↔ (0, 1, 1, 0)` block substitutions
  on consecutive ratio sets.

## Source correspondence

* `Binary_meet_Fibonacci.tex` (`arXiv:2412.11319v2`):
  * Section 1 `\label{sec:intro}`, equations `\label{binlin}` and `\label{fdefinition}`:
    `metaFib`, `metaFibBaseSeq`.
  * Section 2 `\label{sec:notation}`, equation `\label{h_relation}` and lines 100–137:
    `metaFibRatRatio`, `ratFuncRatioSet`, `seqRatioSet`, `realSeqRatioSet`, `projRatioSeq`,
    `accPtSetOnePoint`, `resetSet`, `HasBoundedGaps`, `insertBlock0110`, `deleteBlock0110`.
  * Section 4 `\label{sec:fin_auto}`, equations `\label{fdefinition2}`, and
    lines 265–298: `twoSeqMetaFib`, `twoSeqMetaFibRatRatio`, `twoSeqRatFuncRatioSet`,
    `twoSeqResetSet`.

## Formalization notes

* Equation `\eqref{fdefinition2}` (`Binary_meet_Fibonacci.tex:267`, `arXiv:2412.11319v2`) omits the
  factor `b` on the second summand, whereas `\tilde{f}(2) = a + b` and `\eqref{cases}` include
  it; `twoSeqMetaFib` uses `a * f̃(n - 1 - u_n) + b * f̃(n - 2 - v_n)`.
-/

@[expose] public section

open scoped OnePoint

namespace Papers.arxiv_2412_11319

/-! ### 1. Core meta-Fibonacci recurrence sequences over commutative rings -/

section CommRing

variable {R : Type*} [CommRing R]

/-- The meta-Fibonacci sequence `f(n)` over a commutative ring `R` with parameters `a, b : R` and
binary shift sequence `u : ℕ → Fin 2`, defined by `f(0) = 1`, `f(1) = 1`, `f(2) = a + b`, and
`f(n) = a * f(n - u_n - 1) + b * f(n - u_n - 2)` for `n ≥ 3`. -/
def metaFib (a b : R) (u : ℕ → Fin 2) : ℕ → R
  | 0 => 1
  | 1 => 1
  | 2 => a + b
  | n + 3 =>
    a * metaFib a b u (n + 3 - (u (n + 3) : ℕ) - 1) +
      b * metaFib a b u (n + 3 - (u (n + 3) : ℕ) - 2)
termination_by n => n
decreasing_by all_goals omega

/-- Unfolding equation for `metaFib`. -/
theorem metaFib_def (a b : R) (u : ℕ → Fin 2) (n : ℕ) :
    metaFib a b u n =
      if n = 0 then 1
      else if n = 1 then 1
      else if n = 2 then a + b
      else a * metaFib a b u (n - (u n : ℕ) - 1) + b * metaFib a b u (n - (u n : ℕ) - 2) := by
  match n with
  | 0 => simp [metaFib]
  | 1 => simp [metaFib]
  | 2 => simp [metaFib]
  | m + 3 => simp [metaFib]

@[simp, grind =]
theorem metaFib_zero (a b : R) (u : ℕ → Fin 2) : metaFib a b u 0 = 1 := by
  rw [metaFib_def]
  simp

@[simp, grind =]
theorem metaFib_one (a b : R) (u : ℕ → Fin 2) : metaFib a b u 1 = 1 := by
  rw [metaFib_def]
  simp

@[simp, grind =]
theorem metaFib_two (a b : R) (u : ℕ → Fin 2) : metaFib a b u 2 = a + b := by
  rw [metaFib_def]
  simp

/-- Recurrence equation for `metaFib` at indices `n ≥ 3`. -/
theorem metaFib_of_ge_three (a b : R) (u : ℕ → Fin 2) {n : ℕ} (hn : 3 ≤ n) :
    metaFib a b u n =
      a * metaFib a b u (n - (u n : ℕ) - 1) + b * metaFib a b u (n - (u n : ℕ) - 2) := by
  rw [metaFib_def]
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  simp [h0, h1, h2]

/-- When `2 ≤ n` and `u n = 0`, `metaFib a b u n` satisfies the unshifted binary linear step
`a * metaFib a b u (n - 1) + b * metaFib a b u (n - 2)`. -/
theorem metaFib_of_eq_zero (a b : R) (u : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n) (hu : u n = 0) :
    metaFib a b u n = a * metaFib a b u (n - 1) + b * metaFib a b u (n - 2) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simp
  · rw [metaFib_of_ge_three a b u hn3, hu]
    simp

/-- When `3 ≤ n` and `u n = 1`, `metaFib a b u n` satisfies the shifted ternary linear step
`a * metaFib a b u (n - 2) + b * metaFib a b u (n - 3)`. -/
theorem metaFib_of_eq_one (a b : R) (u : ℕ → Fin 2) {n : ℕ} (hn : 3 ≤ n) (hu : u n = 1) :
    metaFib a b u n = a * metaFib a b u (n - 2) + b * metaFib a b u (n - 3) := by
  rw [metaFib_of_ge_three a b u hn, hu]
  rfl

/-- Ring homomorphisms commute with `metaFib`. -/
theorem map_metaFib {S : Type*} [CommRing S] (φ : R →+* S) (a b : R) (u : ℕ → Fin 2) (n : ℕ) :
    φ (metaFib a b u n) = metaFib (φ a) (φ b) u n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | k + 3 =>
      have hk : 3 ≤ k + 3 := by omega
      rw [metaFib_of_ge_three a b u hk, metaFib_of_ge_three (φ a) (φ b) u hk, map_add, map_mul,
        map_mul, ih _ (by omega), ih _ (by omega)]

/-- The two-sequence meta-Fibonacci recurrence `f̃(n)` over a commutative ring `R` governed by
independent binary sequences `u, v : ℕ → Fin 2`, with `f̃(0) = 1`, `f̃(1) = 1`, `f̃(2) = a + b`, and
`f̃(n) = a * f̃(n - 1 - u_n) + b * f̃(n - 2 - v_n)` for `n ≥ 3`. -/
def twoSeqMetaFib (a b : R) (u v : ℕ → Fin 2) : ℕ → R
  | 0 => 1
  | 1 => 1
  | 2 => a + b
  | n + 3 =>
    a * twoSeqMetaFib a b u v (n + 3 - 1 - (u (n + 3) : ℕ)) +
      b * twoSeqMetaFib a b u v (n + 3 - 2 - (v (n + 3) : ℕ))
termination_by n => n
decreasing_by all_goals omega

/-- Unfolding equation for `twoSeqMetaFib`. -/
theorem twoSeqMetaFib_def (a b : R) (u v : ℕ → Fin 2) (n : ℕ) :
    twoSeqMetaFib a b u v n =
      if n = 0 then 1
      else if n = 1 then 1
      else if n = 2 then a + b
      else
        a * twoSeqMetaFib a b u v (n - 1 - (u n : ℕ)) +
          b * twoSeqMetaFib a b u v (n - 2 - (v n : ℕ)) := by
  match n with
  | 0 => simp [twoSeqMetaFib]
  | 1 => simp [twoSeqMetaFib]
  | 2 => simp [twoSeqMetaFib]
  | m + 3 => simp [twoSeqMetaFib]

@[simp, grind =]
theorem twoSeqMetaFib_zero (a b : R) (u v : ℕ → Fin 2) : twoSeqMetaFib a b u v 0 = 1 := by
  rw [twoSeqMetaFib_def]
  simp

@[simp, grind =]
theorem twoSeqMetaFib_one (a b : R) (u v : ℕ → Fin 2) : twoSeqMetaFib a b u v 1 = 1 := by
  rw [twoSeqMetaFib_def]
  simp

@[simp, grind =]
theorem twoSeqMetaFib_two (a b : R) (u v : ℕ → Fin 2) : twoSeqMetaFib a b u v 2 = a + b := by
  rw [twoSeqMetaFib_def]
  simp

/-- Recurrence equation for `twoSeqMetaFib` at indices `n ≥ 3`. -/
theorem twoSeqMetaFib_of_ge_three (a b : R) (u v : ℕ → Fin 2) {n : ℕ} (hn : 3 ≤ n) :
    twoSeqMetaFib a b u v n =
      a * twoSeqMetaFib a b u v (n - 1 - (u n : ℕ)) +
        b * twoSeqMetaFib a b u v (n - 2 - (v n : ℕ)) := by
  rw [twoSeqMetaFib_def]
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  simp [h0, h1, h2]

/-- Pointwise coincidence of `twoSeqMetaFib` on equal binary sequences with
`metaFib`. -/
theorem twoSeqMetaFib_self_apply (a b : R) (u : ℕ → Fin 2) (n : ℕ) :
    twoSeqMetaFib a b u u n = metaFib a b u n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | k + 3 =>
      have hk : 3 ≤ k + 3 := by omega
      rw [twoSeqMetaFib_of_ge_three a b u u hk, metaFib_of_ge_three a b u hk,
        Nat.sub_right_comm (k + 3) 1 (u (k + 3) : ℕ),
        Nat.sub_right_comm (k + 3) 2 (u (k + 3) : ℕ), ih _ (by omega), ih _ (by omega)]

@[simp, grind =]
theorem twoSeqMetaFib_self (a b : R) (u : ℕ → Fin 2) :
    twoSeqMetaFib a b u u = metaFib a b u :=
  funext (twoSeqMetaFib_self_apply a b u)

/-- Ring homomorphisms commute with `twoSeqMetaFib`. -/
theorem map_twoSeqMetaFib {S : Type*} [CommRing S] (φ : R →+* S) (a b : R) (u v : ℕ → Fin 2)
    (n : ℕ) : φ (twoSeqMetaFib a b u v n) = twoSeqMetaFib (φ a) (φ b) u v n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | k + 3 =>
      have hk : 3 ≤ k + 3 := by omega
      rw [twoSeqMetaFib_of_ge_three a b u v hk, twoSeqMetaFib_of_ge_three (φ a) (φ b) u v hk,
        map_add, map_mul, map_mul, ih _ (by omega), ih _ (by omega)]

/-- The unshifted second-order linear recurrence sequence `g(n)` with `g(0) = 1`, `g(1) = 1`, and
`g(n + 2) = a * g(n + 1) + b * g(n)`. -/
def metaFibBaseSeq (a b : R) : ℕ → R
  | 0 => 1
  | 1 => 1
  | n + 2 => a * metaFibBaseSeq a b (n + 1) + b * metaFibBaseSeq a b n

/-- Unfolding equation for `metaFibBaseSeq`. -/
theorem metaFibBaseSeq_def (a b : R) (n : ℕ) :
    metaFibBaseSeq a b n =
      match n with
      | 0 => 1
      | 1 => 1
      | m + 2 => a * metaFibBaseSeq a b (m + 1) + b * metaFibBaseSeq a b m := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

@[simp, grind =]
theorem metaFibBaseSeq_zero (a b : R) : metaFibBaseSeq a b 0 = 1 :=
  rfl

@[simp, grind =]
theorem metaFibBaseSeq_one (a b : R) : metaFibBaseSeq a b 1 = 1 :=
  rfl

@[simp, grind =]
theorem metaFibBaseSeq_add_two (a b : R) (n : ℕ) :
    metaFibBaseSeq a b (n + 2) = a * metaFibBaseSeq a b (n + 1) + b * metaFibBaseSeq a b n :=
  rfl

/-- Identification of `metaFibBaseSeq a b` with the Horadam sequence
`LinearRecurrence.horadam 1 1 a b`. -/
theorem metaFibBaseSeq_eq_horadam (a b : R) :
    metaFibBaseSeq a b = LinearRecurrence.horadam 1 1 a b := by
  ext n
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 => simp [ih0, ih1]

/-- Ring homomorphisms commute with `metaFibBaseSeq`. -/
theorem map_metaFibBaseSeq {S : Type*} [CommRing S] (φ : R →+* S) (a b : R) (n : ℕ) :
    φ (metaFibBaseSeq a b n) = metaFibBaseSeq (φ a) (φ b) n := by
  rw [congr_fun (metaFibBaseSeq_eq_horadam a b) n,
    congr_fun (metaFibBaseSeq_eq_horadam (φ a) (φ b)) n, LinearRecurrence.horadam_map]
  simp

/-- For the identically zero binary sequence, `metaFib` coincides with `metaFibBaseSeq`. -/
@[simp, grind =]
theorem metaFib_const_zero (a b : R) (n : ℕ) :
    metaFib a b (fun _ ↦ 0) n = metaFibBaseSeq a b n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [metaFib_of_eq_zero a b (fun _ ↦ 0) (by omega) rfl, metaFibBaseSeq_add_two]
    simp [ih0, ih1]

end CommRing

/-! ### Positivity and strict growth at `(a, b) = (1, 1)` over `ℤ` -/

/-- At `(a, b) = (1, 1)`, every term of `twoSeqMetaFib 1 1 u v` over `ℤ` is at least `1`. -/
theorem one_le_twoSeqMetaFib_one_one (u v : ℕ → Fin 2) (n : ℕ) :
    (1 : ℤ) ≤ twoSeqMetaFib 1 1 u v n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | k + 3 =>
      rw [twoSeqMetaFib_of_ge_three 1 1 u v (by omega)]
      have h1 := ih (k + 3 - 1 - (u (k + 3) : ℕ)) (by omega)
      have h2 := ih (k + 3 - 2 - (v (k + 3) : ℕ)) (by omega)
      omega

/-- At `(a, b) = (1, 1)`, every term of `metaFib 1 1 u` over `ℤ` is at least `1`. -/
theorem one_le_metaFib_one_one (u : ℕ → Fin 2) (n : ℕ) :
    (1 : ℤ) ≤ metaFib 1 1 u n := by
  simpa using one_le_twoSeqMetaFib_one_one u u n

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

/-- At `(a, b) = (1, 1)`, `metaFib 1 1 u (n - 2) < metaFib 1 1 u n` for all `n ≥ 2`. -/
theorem metaFib_one_one_sub_two_lt (u : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n) :
    metaFib (1 : ℤ) 1 u (n - 2) < metaFib 1 1 u n := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simp
  · rcases fin2_eq_zero_or_one (u n) with h | h
    · rw [metaFib_of_eq_zero 1 1 u hn h]
      have hpos := one_le_metaFib_one_one u (n - 1)
      omega
    · rw [metaFib_of_eq_one 1 1 u hn3 h]
      have hpos := one_le_metaFib_one_one u (n - 3)
      omega

/-! ### 2. Universal polynomial and rational-function models over `ℚ[a, b]` and `ℚ(a, b)` -/

/-- The polynomial ring `ℚ[a, b]` in two indeterminates representing the recurrence parameters
`a = X 0` and `b = X 1`. -/
abbrev MetaFibPolyRing : Type := MvPolynomial (Fin 2) ℚ

/-- The rational function field `ℚ(a, b)` obtained as the fraction ring of `ℚ[a, b]`. -/
abbrev MetaFibRatField : Type := FractionRing MetaFibPolyRing

/-- The first recurrence indeterminate `a` inside `ℚ(a, b)`. -/
noncomputable def paramA : MetaFibRatField :=
  algebraMap MetaFibPolyRing MetaFibRatField (MvPolynomial.X 0)

/-- The second recurrence indeterminate `b` inside `ℚ(a, b)`. -/
noncomputable def paramB : MetaFibRatField :=
  algebraMap MetaFibPolyRing MetaFibRatField (MvPolynomial.X 1)

/-- Definitional unfolding of `paramA`. -/
theorem paramA_def : paramA = algebraMap MetaFibPolyRing MetaFibRatField (MvPolynomial.X 0) :=
  rfl

/-- Definitional unfolding of `paramB`. -/
theorem paramB_def : paramB = algebraMap MetaFibPolyRing MetaFibRatField (MvPolynomial.X 1) :=
  rfl

/-- Universal polynomial meta-Fibonacci sequence `f(n) ∈ ℚ[a, b]` in indeterminates `X 0, X 1`. -/
noncomputable def metaFibPoly (u : ℕ → Fin 2) : ℕ → MetaFibPolyRing :=
  metaFib (MvPolynomial.X 0) (MvPolynomial.X 1) u

/-- Universal polynomial two-sequence meta-Fibonacci sequence `f̃(n) ∈ ℚ[a, b]`. -/
noncomputable def twoSeqMetaFibPoly (u v : ℕ → Fin 2) : ℕ → MetaFibPolyRing :=
  twoSeqMetaFib (MvPolynomial.X 0) (MvPolynomial.X 1) u v

/-- Universal rational-function meta-Fibonacci sequence `f(n) ∈ ℚ(a, b)`. -/
noncomputable def metaFibRat (u : ℕ → Fin 2) : ℕ → MetaFibRatField :=
  metaFib paramA paramB u

/-- Universal rational-function two-sequence meta-Fibonacci sequence `f̃(n) ∈ ℚ(a, b)`. -/
noncomputable def twoSeqMetaFibRat (u v : ℕ → Fin 2) : ℕ → MetaFibRatField :=
  twoSeqMetaFib paramA paramB u v

/-- Definitional unfolding of `metaFibPoly`. -/
theorem metaFibPoly_def (u : ℕ → Fin 2) :
    metaFibPoly u = metaFib (MvPolynomial.X 0) (MvPolynomial.X 1) u :=
  rfl

/-- Definitional unfolding of `twoSeqMetaFibPoly`. -/
theorem twoSeqMetaFibPoly_def (u v : ℕ → Fin 2) :
    twoSeqMetaFibPoly u v = twoSeqMetaFib (MvPolynomial.X 0) (MvPolynomial.X 1) u v :=
  rfl

/-- Definitional unfolding of `metaFibRat`. -/
theorem metaFibRat_def (u : ℕ → Fin 2) :
    metaFibRat u = metaFib paramA paramB u :=
  rfl

/-- Definitional unfolding of `twoSeqMetaFibRat`. -/
theorem twoSeqMetaFibRat_def (u v : ℕ → Fin 2) :
    twoSeqMetaFibRat u v = twoSeqMetaFib paramA paramB u v :=
  rfl

@[simp, grind =]
theorem twoSeqMetaFibPoly_self (u : ℕ → Fin 2) :
    twoSeqMetaFibPoly u u = metaFibPoly u := by
  simp [twoSeqMetaFibPoly_def, metaFibPoly_def]

@[simp, grind =]
theorem twoSeqMetaFibRat_self (u : ℕ → Fin 2) :
    twoSeqMetaFibRat u u = metaFibRat u := by
  simp [twoSeqMetaFibRat_def, metaFibRat_def]

/-- Evaluating `twoSeqMetaFibPoly u v n` at `(a, b) ∈ ℚ²` via `MvPolynomial.eval` recovers
`twoSeqMetaFib a b u v n`. -/
@[simp, grind =]
theorem eval_twoSeqMetaFibPoly (a b : ℚ) (u v : ℕ → Fin 2) (n : ℕ) :
    MvPolynomial.eval ![a, b] (twoSeqMetaFibPoly u v n) = twoSeqMetaFib a b u v n := by
  have h := map_twoSeqMetaFib (MvPolynomial.eval ![a, b])
    (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2)) u v n
  simpa [twoSeqMetaFibPoly_def] using h

/-- Evaluating `twoSeqMetaFibPoly u v n` at `(a, b) ∈ ℚ²` via `MvPolynomial.aeval` recovers
`twoSeqMetaFib a b u v n`. -/
@[grind =]
theorem aeval_twoSeqMetaFibPoly (a b : ℚ) (u v : ℕ → Fin 2) (n : ℕ) :
    MvPolynomial.aeval ![a, b] (twoSeqMetaFibPoly u v n) = twoSeqMetaFib a b u v n := by
  simp

/-- Evaluating `metaFibPoly u n` at `(a, b) ∈ ℚ²` via `MvPolynomial.eval` recovers
`metaFib a b u n`. -/
@[simp, grind =]
theorem eval_metaFibPoly (a b : ℚ) (u : ℕ → Fin 2) (n : ℕ) :
    MvPolynomial.eval ![a, b] (metaFibPoly u n) = metaFib a b u n := by
  simpa using eval_twoSeqMetaFibPoly a b u u n

/-- Evaluating `metaFibPoly u n` at `(a, b) ∈ ℚ²` via `MvPolynomial.aeval` recovers
`metaFib a b u n`. -/
@[grind =]
theorem aeval_metaFibPoly (a b : ℚ) (u : ℕ → Fin 2) (n : ℕ) :
    MvPolynomial.aeval ![a, b] (metaFibPoly u n) = metaFib a b u n := by
  simp

/-- Embedding `twoSeqMetaFibPoly u v n` into `ℚ(a, b)` yields `twoSeqMetaFibRat u v n`. -/
@[simp, grind =]
theorem algebraMap_twoSeqMetaFibPoly (u v : ℕ → Fin 2) (n : ℕ) :
    algebraMap MetaFibPolyRing MetaFibRatField (twoSeqMetaFibPoly u v n) =
      twoSeqMetaFibRat u v n := by
  simpa [twoSeqMetaFibPoly_def, twoSeqMetaFibRat_def, paramA_def, paramB_def] using
    map_twoSeqMetaFib (algebraMap MetaFibPolyRing MetaFibRatField)
      (MvPolynomial.X 0) (MvPolynomial.X 1) u v n

/-- Embedding `metaFibPoly u n` into `ℚ(a, b)` yields `metaFibRat u n`. -/
@[simp, grind =]
theorem algebraMap_metaFibPoly (u : ℕ → Fin 2) (n : ℕ) :
    algebraMap MetaFibPolyRing MetaFibRatField (metaFibPoly u n) = metaFibRat u n := by
  simpa using algebraMap_twoSeqMetaFibPoly u u n

/-- Every polynomial term `twoSeqMetaFibPoly u v n` in `ℚ[a, b]` is nonzero. -/
theorem twoSeqMetaFibPoly_ne_zero (u v : ℕ → Fin 2) (n : ℕ) :
    twoSeqMetaFibPoly u v n ≠ 0 := by
  intro hzero
  have heval : MvPolynomial.aeval ![(1 : ℚ), 1] (twoSeqMetaFibPoly u v n) = 0 := by
    rw [hzero, map_zero]
  rw [aeval_twoSeqMetaFibPoly] at heval
  have hcast : ((twoSeqMetaFib (1 : ℤ) 1 u v n : ℤ) : ℚ) = twoSeqMetaFib (1 : ℚ) 1 u v n := by
    simpa using map_twoSeqMetaFib (Int.castRingHom ℚ) 1 1 u v n
  rw [← hcast] at heval
  have hpos := one_le_twoSeqMetaFib_one_one u v n
  have hzero_int : twoSeqMetaFib (1 : ℤ) 1 u v n = 0 := Int.cast_eq_zero.mp heval
  omega

/-- Every polynomial term `metaFibPoly u n` in `ℚ[a, b]` is nonzero. -/
theorem metaFibPoly_ne_zero (u : ℕ → Fin 2) (n : ℕ) :
    metaFibPoly u n ≠ 0 := by
  simpa using twoSeqMetaFibPoly_ne_zero u u n

/-- Every rational-function term `twoSeqMetaFibRat u v n` in `ℚ(a, b)` is nonzero. -/
theorem twoSeqMetaFibRat_ne_zero (u v : ℕ → Fin 2) (n : ℕ) :
    twoSeqMetaFibRat u v n ≠ 0 := by
  rw [← algebraMap_twoSeqMetaFibPoly]
  exact (map_ne_zero_iff _ (IsFractionRing.injective MetaFibPolyRing MetaFibRatField)).mpr
    (twoSeqMetaFibPoly_ne_zero u v n)

/-- Every rational-function term `metaFibRat u n` in `ℚ(a, b)` is nonzero. -/
theorem metaFibRat_ne_zero (u : ℕ → Fin 2) (n : ℕ) :
    metaFibRat u n ≠ 0 := by
  simpa using twoSeqMetaFibRat_ne_zero u u n

private lemma ratField_poly_ne_zero_of_aeval_one_one {p : MetaFibPolyRing}
    (hp : MvPolynomial.aeval ![(1 : ℚ), 1] p ≠ 0) :
    algebraMap MetaFibPolyRing MetaFibRatField p ≠ 0 := by
  rw [map_ne_zero_iff _ (IsFractionRing.injective MetaFibPolyRing MetaFibRatField)]
  intro h0
  apply hp
  rw [h0, map_zero]

/-- The parameter `paramA` in `ℚ(a, b)` is nonzero. -/
theorem paramA_ne_zero : paramA ≠ 0 :=
  ratField_poly_ne_zero_of_aeval_one_one (by simp)

/-- The parameter `paramB` in `ℚ(a, b)` is nonzero. -/
theorem paramB_ne_zero : paramB ≠ 0 :=
  ratField_poly_ne_zero_of_aeval_one_one (by simp)

/-- The sum `paramA + paramB` in `ℚ(a, b)` is nonzero. -/
theorem paramA_add_paramB_ne_zero : paramA + paramB ≠ 0 := by
  rw [paramA_def, paramB_def, ← map_add]
  exact ratField_poly_ne_zero_of_aeval_one_one (by norm_num [ map_add ])

/-- The polynomial `paramA ^ 2 + paramA * paramB + paramB` in `ℚ(a, b)` is nonzero. -/
theorem paramA_sq_add_paramA_mul_paramB_add_paramB_ne_zero :
    paramA ^ 2 + paramA * paramB + paramB ≠ 0 := by
  rw [paramA_def, paramB_def, ← map_pow, ← map_mul, ← map_add, ← map_add]
  exact ratField_poly_ne_zero_of_aeval_one_one (by norm_num)

/-! ### Consecutive ratio sequences and recurrences in `ℚ(a, b)` -/

/-- The consecutive ratio sequence `h(n) = f(n + 1) / f(n)` in `ℚ(a, b)` for `metaFibRat u`. -/
noncomputable def metaFibRatRatio (u : ℕ → Fin 2) (n : ℕ) : MetaFibRatField :=
  metaFibRat u (n + 1) / metaFibRat u n

/-- The consecutive ratio sequence `h̃(n) = f̃(n + 1) / f̃(n)` in `ℚ(a, b)` for
`twoSeqMetaFibRat u v`. -/
noncomputable def twoSeqMetaFibRatRatio (u v : ℕ → Fin 2) (n : ℕ) : MetaFibRatField :=
  twoSeqMetaFibRat u v (n + 1) / twoSeqMetaFibRat u v n

/-- The set `𝒱(f) = {h(n) : n ∈ ℕ} ⊆ ℚ(a, b)` of rational-function ratios for `u`. -/
noncomputable def ratFuncRatioSet (u : ℕ → Fin 2) : Set MetaFibRatField :=
  Set.range (metaFibRatRatio u)

/-- The set `𝒱(f̃) = {h̃(n) : n ∈ ℕ} ⊆ ℚ(a, b)` of rational-function ratios for `(u, v)`. -/
noncomputable def twoSeqRatFuncRatioSet (u v : ℕ → Fin 2) : Set MetaFibRatField :=
  Set.range (twoSeqMetaFibRatRatio u v)

/-- Definitional unfolding of `metaFibRatRatio`. -/
theorem metaFibRatRatio_def (u : ℕ → Fin 2) (n : ℕ) :
    metaFibRatRatio u n = metaFibRat u (n + 1) / metaFibRat u n :=
  rfl

/-- Definitional unfolding of `twoSeqMetaFibRatRatio`. -/
theorem twoSeqMetaFibRatRatio_def (u v : ℕ → Fin 2) (n : ℕ) :
    twoSeqMetaFibRatRatio u v n = twoSeqMetaFibRat u v (n + 1) / twoSeqMetaFibRat u v n :=
  rfl

/-- Definitional unfolding of `ratFuncRatioSet`. -/
theorem ratFuncRatioSet_def (u : ℕ → Fin 2) :
    ratFuncRatioSet u = Set.range (metaFibRatRatio u) :=
  rfl

/-- Definitional unfolding of `twoSeqRatFuncRatioSet`. -/
theorem twoSeqRatFuncRatioSet_def (u v : ℕ → Fin 2) :
    twoSeqRatFuncRatioSet u v = Set.range (twoSeqMetaFibRatRatio u v) :=
  rfl

@[simp, grind =]
theorem twoSeqMetaFibRatRatio_self (u : ℕ → Fin 2) :
    twoSeqMetaFibRatRatio u u = metaFibRatRatio u := by
  ext n
  simp [twoSeqMetaFibRatRatio_def, metaFibRatRatio_def]

@[simp, grind =]
theorem twoSeqRatFuncRatioSet_self (u : ℕ → Fin 2) :
    twoSeqRatFuncRatioSet u u = ratFuncRatioSet u := by
  simp [twoSeqRatFuncRatioSet_def, ratFuncRatioSet_def]

@[simp, grind =]
theorem twoSeqMetaFibRatRatio_zero (u v : ℕ → Fin 2) :
    twoSeqMetaFibRatRatio u v 0 = 1 := by
  simp [twoSeqMetaFibRatRatio_def, twoSeqMetaFibRat_def]

@[simp, grind =]
theorem twoSeqMetaFibRatRatio_one (u v : ℕ → Fin 2) :
    twoSeqMetaFibRatRatio u v 1 = paramA + paramB := by
  simp [twoSeqMetaFibRatRatio_def, twoSeqMetaFibRat_def]

@[simp, grind =]
theorem metaFibRatRatio_zero (u : ℕ → Fin 2) :
    metaFibRatRatio u 0 = 1 := by
  simp [metaFibRatRatio_def, metaFibRat_def]

@[simp, grind =]
theorem metaFibRatRatio_one (u : ℕ → Fin 2) :
    metaFibRatRatio u 1 = paramA + paramB := by
  simp [metaFibRatRatio_def, metaFibRat_def]

@[simp]
theorem twoSeqMetaFibRatRatio_ne_zero (u v : ℕ → Fin 2) (n : ℕ) :
    twoSeqMetaFibRatRatio u v n ≠ 0 :=
  div_ne_zero (twoSeqMetaFibRat_ne_zero u v (n + 1)) (twoSeqMetaFibRat_ne_zero u v n)

@[simp]
theorem metaFibRatRatio_ne_zero (u : ℕ → Fin 2) (n : ℕ) :
    metaFibRatRatio u n ≠ 0 :=
  div_ne_zero (metaFibRat_ne_zero u (n + 1)) (metaFibRat_ne_zero u n)

private lemma div_sub_one_eq_inv_ratio (u v : ℕ → Fin 2) {n : ℕ} (hn : 1 ≤ n) :
    twoSeqMetaFibRat u v (n - 1) / twoSeqMetaFibRat u v n =
      (twoSeqMetaFibRatRatio u v (n - 1))⁻¹ := by
  rw [twoSeqMetaFibRatRatio_def, Nat.sub_add_cancel hn, inv_div]

private lemma div_sub_two_eq_inv_mul_ratio (u v : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n) :
    twoSeqMetaFibRat u v (n - 2) / twoSeqMetaFibRat u v n =
      (twoSeqMetaFibRatRatio u v (n - 1) * twoSeqMetaFibRatRatio u v (n - 2))⁻¹ := by
  have h1 : n - 1 + 1 = n := by omega
  have h2 : n - 2 + 1 = n - 1 := by omega
  have hne : twoSeqMetaFibRat u v (n - 1) ≠ 0 := twoSeqMetaFibRat_ne_zero u v (n - 1)
  rw [twoSeqMetaFibRatRatio_def, twoSeqMetaFibRatRatio_def, h1, h2,
    div_mul_div_cancel₀ hne, inv_div]

/-- Fractional recurrence for `twoSeqMetaFibRatRatio` when `2 ≤ n` and
`(u (n + 1), v (n + 1)) = (0, 0)`. -/
theorem twoSeqMetaFibRatRatio_of_zero_zero (u v : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n)
    (hu : u (n + 1) = 0) (hv : v (n + 1) = 0) :
    twoSeqMetaFibRatRatio u v n = paramA + paramB / twoSeqMetaFibRatRatio u v (n - 1) := by
  rw [twoSeqMetaFibRatRatio_def, twoSeqMetaFibRat_def,
    twoSeqMetaFib_of_ge_three paramA paramB u v (by omega), hu, hv]
  change (paramA * twoSeqMetaFibRat u v n + paramB * twoSeqMetaFibRat u v (n - 1)) /
      twoSeqMetaFibRat u v n = _
  rw [add_div, mul_div_cancel_right₀ _ (twoSeqMetaFibRat_ne_zero u v n), mul_div_assoc,
    div_sub_one_eq_inv_ratio u v (by omega), div_eq_mul_inv]

/-- Fractional recurrence for `twoSeqMetaFibRatRatio` when `2 ≤ n` and
`(u (n + 1), v (n + 1)) = (0, 1)`. -/
theorem twoSeqMetaFibRatRatio_of_zero_one (u v : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n)
    (hu : u (n + 1) = 0) (hv : v (n + 1) = 1) :
    twoSeqMetaFibRatRatio u v n =
      paramA +
        paramB / (twoSeqMetaFibRatRatio u v (n - 1) * twoSeqMetaFibRatRatio u v (n - 2)) := by
  rw [twoSeqMetaFibRatRatio_def, twoSeqMetaFibRat_def,
    twoSeqMetaFib_of_ge_three paramA paramB u v (by omega), hu, hv]
  change (paramA * twoSeqMetaFibRat u v n + paramB * twoSeqMetaFibRat u v (n - 2)) /
      twoSeqMetaFibRat u v n = _
  rw [add_div, mul_div_cancel_right₀ _ (twoSeqMetaFibRat_ne_zero u v n), mul_div_assoc,
    div_sub_two_eq_inv_mul_ratio u v hn, div_eq_mul_inv]

/-- Fractional recurrence for `twoSeqMetaFibRatRatio` when `2 ≤ n` and
`(u (n + 1), v (n + 1)) = (1, 0)`. -/
theorem twoSeqMetaFibRatRatio_of_one_zero (u v : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n)
    (hu : u (n + 1) = 1) (hv : v (n + 1) = 0) :
    twoSeqMetaFibRatRatio u v n = (paramA + paramB) / twoSeqMetaFibRatRatio u v (n - 1) := by
  rw [twoSeqMetaFibRatRatio_def, twoSeqMetaFibRat_def,
    twoSeqMetaFib_of_ge_three paramA paramB u v (by omega), hu, hv]
  change (paramA * twoSeqMetaFibRat u v (n - 1) + paramB * twoSeqMetaFibRat u v (n - 1)) /
      twoSeqMetaFibRat u v n = _
  rw [← add_mul, mul_div_assoc, div_sub_one_eq_inv_ratio u v (by omega), div_eq_mul_inv]

/-- Fractional recurrence for `twoSeqMetaFibRatRatio` when `2 ≤ n` and
`(u (n + 1), v (n + 1)) = (1, 1)`. -/
theorem twoSeqMetaFibRatRatio_of_one_one (u v : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n)
    (hu : u (n + 1) = 1) (hv : v (n + 1) = 1) :
    twoSeqMetaFibRatRatio u v n =
      paramA / twoSeqMetaFibRatRatio u v (n - 1) +
        paramB / (twoSeqMetaFibRatRatio u v (n - 1) * twoSeqMetaFibRatRatio u v (n - 2)) := by
  rw [twoSeqMetaFibRatRatio_def, twoSeqMetaFibRat_def,
    twoSeqMetaFib_of_ge_three paramA paramB u v (by omega), hu, hv]
  change (paramA * twoSeqMetaFibRat u v (n - 1) + paramB * twoSeqMetaFibRat u v (n - 2)) /
      twoSeqMetaFibRat u v n = _
  rw [add_div, mul_div_assoc, mul_div_assoc, div_sub_one_eq_inv_ratio u v (by omega),
    div_sub_two_eq_inv_mul_ratio u v hn, div_eq_mul_inv, div_eq_mul_inv]

/-- Fractional recurrence for `metaFibRatRatio` when `2 ≤ n` and `u (n + 1) = 0`. -/
theorem metaFibRatRatio_of_eq_zero (u : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n) (hu : u (n + 1) = 0) :
    metaFibRatRatio u n = paramA + paramB / metaFibRatRatio u (n - 1) := by
  simpa using twoSeqMetaFibRatRatio_of_zero_zero u u hn hu hu

/-- Fractional recurrence for `metaFibRatRatio` when `2 ≤ n` and `u (n + 1) = 1`. -/
theorem metaFibRatRatio_of_eq_one (u : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n) (hu : u (n + 1) = 1) :
    metaFibRatRatio u n =
      paramA / metaFibRatRatio u (n - 1) +
        paramB / (metaFibRatRatio u (n - 1) * metaFibRatRatio u (n - 2)) := by
  simpa using twoSeqMetaFibRatRatio_of_one_one u u hn hu hu

/-! ### 3. Guarded integer/real ratio sets and specialization cardinality bounds -/

/-- The guarded set of rational consecutive quotients `{f(n + 1) / f(n) : n ∈ ℕ, f(n) ≠ 0} ⊆ ℚ`
of an integer sequence `f : ℕ → ℤ`. -/
def seqRatioSet (f : ℕ → ℤ) : Set ℚ :=
  {q : ℚ | ∃ n : ℕ, f n ≠ 0 ∧ q = (f (n + 1) : ℚ) / (f n : ℚ)}

/-- The guarded set of real consecutive quotients `{f(n + 1) / f(n) : n ∈ ℕ, f(n) ≠ 0} ⊆ ℝ`
of an integer sequence `f : ℕ → ℤ`. -/
def realSeqRatioSet (f : ℕ → ℤ) : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, f n ≠ 0 ∧ x = (f (n + 1) : ℝ) / (f n : ℝ)}

/-- Projective consecutive ratio sequence in `OnePoint ℝ = ℝ ∪ {∞}`, sending nonzero denominators
to `f(n + 1) / f(n)`, poles `f(n) = 0 ≠ f(n + 1)` to `∞`, and indeterminate `(0, 0)` to `0`. -/
noncomputable def projRatioSeq (f : ℕ → ℤ) (n : ℕ) : OnePoint ℝ :=
  if f n = 0 then
    if f (n + 1) = 0 then ((0 : ℝ) : OnePoint ℝ) else ∞
  else
    (((f (n + 1) : ℝ) / (f n : ℝ) : ℝ) : OnePoint ℝ)

/-- Definitional unfolding of `seqRatioSet`. -/
theorem seqRatioSet_def (f : ℕ → ℤ) :
    seqRatioSet f = {q : ℚ | ∃ n : ℕ, f n ≠ 0 ∧ q = (f (n + 1) : ℚ) / (f n : ℚ)} :=
  rfl

/-- Definitional unfolding of `realSeqRatioSet`. -/
theorem realSeqRatioSet_def (f : ℕ → ℤ) :
    realSeqRatioSet f = {x : ℝ | ∃ n : ℕ, f n ≠ 0 ∧ x = (f (n + 1) : ℝ) / (f n : ℝ)} :=
  rfl

/-- Definitional unfolding of `projRatioSeq`. -/
theorem projRatioSeq_def (f : ℕ → ℤ) (n : ℕ) :
    projRatioSeq f n =
      if f n = 0 then
        if f (n + 1) = 0 then ((0 : ℝ) : OnePoint ℝ) else ∞
      else
        (((f (n + 1) : ℝ) / (f n : ℝ) : ℝ) : OnePoint ℝ) :=
  rfl

@[simp, grind =]
theorem mem_seqRatioSet_iff (f : ℕ → ℤ) (q : ℚ) :
    q ∈ seqRatioSet f ↔ ∃ n : ℕ, f n ≠ 0 ∧ q = (f (n + 1) : ℚ) / (f n : ℚ) :=
  Iff.rfl

@[simp, grind =]
theorem mem_realSeqRatioSet_iff (f : ℕ → ℤ) (x : ℝ) :
    x ∈ realSeqRatioSet f ↔ ∃ n : ℕ, f n ≠ 0 ∧ x = (f (n + 1) : ℝ) / (f n : ℝ) :=
  Iff.rfl

/-- When `f n ≠ 0`, `projRatioSeq f n` embeds `(f (n + 1) : ℝ) / (f n : ℝ)` into `OnePoint ℝ`. -/
theorem projRatioSeq_of_ne_zero {f : ℕ → ℤ} {n : ℕ} (h : f n ≠ 0) :
    projRatioSeq f n = (((f (n + 1) : ℝ) / (f n : ℝ) : ℝ) : OnePoint ℝ) := by
  simp [projRatioSeq_def, h]

/-- When `f n = 0` and `f (n + 1) ≠ 0`, `projRatioSeq f n` takes the value `∞`. -/
theorem projRatioSeq_of_eq_zero_of_ne_zero {f : ℕ → ℤ} {n : ℕ} (h0 : f n = 0)
    (h1 : f (n + 1) ≠ 0) : projRatioSeq f n = ∞ := by
  simp [projRatioSeq_def, h0, h1]

/-- Set of accumulation points in `OnePoint ℝ` of `S ⊆ ℝ` embedded via coercion. -/
def accPtSetOnePoint (S : Set ℝ) : Set (OnePoint ℝ) :=
  {p : OnePoint ℝ | AccPt p (Filter.principal (((↑) : ℝ → OnePoint ℝ) '' S))}

/-- Definitional unfolding of `accPtSetOnePoint`. -/
theorem accPtSetOnePoint_def (S : Set ℝ) :
    accPtSetOnePoint S =
      {p : OnePoint ℝ | AccPt p (Filter.principal (((↑) : ℝ → OnePoint ℝ) '' S))} := rfl

@[simp, grind =] theorem mem_accPtSetOnePoint_iff (S : Set ℝ) (p : OnePoint ℝ) :
    p ∈ accPtSetOnePoint S ↔ AccPt p (Filter.principal (((↑) : ℝ → OnePoint ℝ) '' S)) := Iff.rfl

/-- The real guarded ratio set is the image of the rational guarded ratio set under `ℚ → ℝ`. -/
theorem realSeqRatioSet_eq_image (f : ℕ → ℤ) :
    realSeqRatioSet f = ((↑) : ℚ → ℝ) '' seqRatioSet f := by
  ext x
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨(f (n + 1) : ℚ) / (f n : ℚ), ⟨n, hn, rfl⟩, ?_⟩
    push_cast
    rfl
  · rintro ⟨q, ⟨n, hn, rfl⟩, rfl⟩
    refine ⟨n, hn, ?_⟩
    push_cast
    rfl

/-- The cardinalities (`Set.ncard`) of `realSeqRatioSet f` and `seqRatioSet f` agree. -/
@[simp, grind =]
theorem ncard_realSeqRatioSet (f : ℕ → ℤ) :
    (realSeqRatioSet f).ncard = (seqRatioSet f).ncard := by
  rw [realSeqRatioSet_eq_image, Set.ncard_image_of_injective _ Rat.cast_injective]

/-- Finiteness of `realSeqRatioSet f` is equivalent to finiteness of `seqRatioSet f`. -/
@[simp, grind =]
theorem finite_realSeqRatioSet_iff (f : ℕ → ℤ) :
    (realSeqRatioSet f).Finite ↔ (seqRatioSet f).Finite := by
  rw [realSeqRatioSet_eq_image, Set.finite_image_iff Rat.cast_injective.injOn]

/-- Infinitude of `realSeqRatioSet f` is equivalent to infinitude of `seqRatioSet f`. -/
@[simp, grind =]
theorem infinite_realSeqRatioSet_iff (f : ℕ → ℤ) :
    (realSeqRatioSet f).Infinite ↔ (seqRatioSet f).Infinite :=
  not_congr (finite_realSeqRatioSet_iff f)

/-- Equality of rational-function ratios in `ℚ(a, b)` implies equality of specialized rational
ratios at any `(a, b) ∈ ℤ²` where both denominators are nonzero. -/
theorem eq_div_of_twoSeqMetaFibRatRatio_eq (a b : ℤ) (u v : ℕ → Fin 2) {m n : ℕ}
    (hrat : twoSeqMetaFibRatRatio u v m = twoSeqMetaFibRatRatio u v n)
    (hm : twoSeqMetaFib a b u v m ≠ 0) (hn : twoSeqMetaFib a b u v n ≠ 0) :
    ((twoSeqMetaFib a b u v (m + 1) : ℤ) : ℚ) / ((twoSeqMetaFib a b u v m : ℤ) : ℚ) =
      ((twoSeqMetaFib a b u v (n + 1) : ℤ) : ℚ) / ((twoSeqMetaFib a b u v n : ℤ) : ℚ) := by
  rw [twoSeqMetaFibRatRatio_def, twoSeqMetaFibRatRatio_def,
    div_eq_div_iff (twoSeqMetaFibRat_ne_zero u v m) (twoSeqMetaFibRat_ne_zero u v n),
    ← algebraMap_twoSeqMetaFibPoly, ← algebraMap_twoSeqMetaFibPoly,
    ← algebraMap_twoSeqMetaFibPoly, ← algebraMap_twoSeqMetaFibPoly, ← map_mul, ← map_mul] at hrat
  have hpoly := (IsFractionRing.injective MetaFibPolyRing MetaFibRatField) hrat
  have haeval := congr_arg (MvPolynomial.aeval ![(a : ℚ), (b : ℚ)]) hpoly
  simp only [map_mul, aeval_twoSeqMetaFibPoly] at haeval
  have cast_eq (k : ℕ) :
      twoSeqMetaFib (a : ℚ) (b : ℚ) u v k = ((twoSeqMetaFib a b u v k : ℤ) : ℚ) := by
    simpa only [eq_intCast] using (map_twoSeqMetaFib (Int.castRingHom ℚ) a b u v k).symm
  rw [cast_eq, cast_eq, cast_eq, cast_eq] at haeval
  have hmq : ((twoSeqMetaFib a b u v m : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hnq : ((twoSeqMetaFib a b u v n : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  exact (div_eq_div_iff hmq hnq).mpr haeval

/-- Single-sequence specialization of `eq_div_of_twoSeqMetaFibRatRatio_eq`. -/
theorem eq_div_of_metaFibRatRatio_eq (a b : ℤ) (u : ℕ → Fin 2) {m n : ℕ}
    (hrat : metaFibRatRatio u m = metaFibRatRatio u n)
    (hm : metaFib a b u m ≠ 0) (hn : metaFib a b u n ≠ 0) :
    ((metaFib a b u (m + 1) : ℤ) : ℚ) / ((metaFib a b u m : ℤ) : ℚ) =
      ((metaFib a b u (n + 1) : ℤ) : ℚ) / ((metaFib a b u n : ℤ) : ℚ) := by
  simpa using eq_div_of_twoSeqMetaFibRatRatio_eq a b u u (by simpa using hrat)
    (by simpa using hm) (by simpa using hn)

/-- If the universal ratio set `twoSeqRatFuncRatioSet u v ⊆ ℚ(a, b)` is finite, then for every
integer specialization `(a, b) ∈ ℤ²` the guarded ratio set `seqRatioSet (twoSeqMetaFib a b u v)` is
finite and has cardinality at most `(twoSeqRatFuncRatioSet u v).ncard`. -/
theorem ncard_seqRatioSet_twoSeqMetaFib_le (a b : ℤ) (u v : ℕ → Fin 2)
    (hfin : (twoSeqRatFuncRatioSet u v).Finite) :
    (seqRatioSet (twoSeqMetaFib a b u v)).Finite ∧
      (seqRatioSet (twoSeqMetaFib a b u v)).ncard ≤ (twoSeqRatFuncRatioSet u v).ncard := by
  classical
  let S := seqRatioSet (twoSeqMetaFib a b u v)
  let g : ℚ → MetaFibRatField := fun q ↦
    if h : q ∈ S then twoSeqMetaFibRatRatio u v h.choose else 0
  have hmaps : Set.MapsTo g S (twoSeqRatFuncRatioSet u v) := by
    intro q hq
    simp only [g, dite_eq_left hq, twoSeqRatFuncRatioSet_def]
    exact ⟨hq.choose, rfl⟩
  have hinj : Set.InjOn g S := by
    intro q₁ hq₁ q₂ hq₂ hgeq
    simp only [g, dite_eq_left hq₁, dite_eq_left hq₂] at hgeq
    obtain ⟨hm, hq₁_eq⟩ := hq₁.choose_spec
    obtain ⟨hn, hq₂_eq⟩ := hq₂.choose_spec
    rw [hq₁_eq, hq₂_eq]
    exact eq_div_of_twoSeqMetaFibRatRatio_eq a b u v hgeq hm hn
  exact ⟨hfin.of_injOn hmaps hinj, Set.ncard_le_ncard_of_injOn g hmaps hinj hfin⟩

/-- Single-sequence specialization bound: if `ratFuncRatioSet u ⊆ ℚ(a, b)` is finite, then for
every `(a, b) ∈ ℤ²` the guarded ratio set `seqRatioSet (metaFib a b u)` is finite and has
cardinality at most `(ratFuncRatioSet u).ncard`. -/
theorem ncard_seqRatioSet_metaFib_le (a b : ℤ) (u : ℕ → Fin 2)
    (hfin : (ratFuncRatioSet u).Finite) :
    (seqRatioSet (metaFib a b u)).Finite ∧
      (seqRatioSet (metaFib a b u)).ncard ≤ (ratFuncRatioSet u).ncard := by
  simpa using ncard_seqRatioSet_twoSeqMetaFib_le a b u u (by simpa using hfin)

/-! ### 4. Reset sets, bounded gaps, and reset-point ratio formulas -/

/-- The reset set `ℛ(u) = {n ∈ ℕ : (u_n, u_{n+1}, u_{n+2}) = (0, 1, 0)} ∪ {0}` of a binary
sequence `u : ℕ → Fin 2`. -/
def resetSet (u : ℕ → Fin 2) : Set ℕ :=
  {n : ℕ | u n = 0 ∧ u (n + 1) = 1 ∧ u (n + 2) = 0} ∪ {0}

/-- The two-sequence reset set of indices `n` where `(u_n, u_{n+1}) ∈ {(0, 1), (1, 0)}` and
`(v_n, v_{n+1}, v_{n+2}) = (0, 1, 0)`, together with `0`. -/
def twoSeqResetSet (u v : ℕ → Fin 2) : Set ℕ :=
  {n : ℕ | ((u n = 0 ∧ u (n + 1) = 1) ∨ (u n = 1 ∧ u (n + 1) = 0)) ∧
    v n = 0 ∧ v (n + 1) = 1 ∧ v (n + 2) = 0} ∪ {0}

/-- An infinite subset `S ⊆ ℕ` has bounded gaps `≤ c` if consecutive elements of its increasing
enumeration `n_k = Nat.nth (· ∈ S) k` satisfy `n_{k+1} ≤ n_k + c` for all `k ∈ ℕ`. -/
def HasBoundedGaps (S : Set ℕ) (c : ℕ) : Prop :=
  S.Infinite ∧ ∀ k : ℕ, Nat.nth (· ∈ S) (k + 1) ≤ Nat.nth (· ∈ S) k + c

/-- Definitional unfolding of `resetSet`. -/
theorem resetSet_def (u : ℕ → Fin 2) :
    resetSet u = {n : ℕ | u n = 0 ∧ u (n + 1) = 1 ∧ u (n + 2) = 0} ∪ {0} :=
  rfl

/-- Definitional unfolding of `twoSeqResetSet`. -/
theorem twoSeqResetSet_def (u v : ℕ → Fin 2) :
    twoSeqResetSet u v =
      {n : ℕ | ((u n = 0 ∧ u (n + 1) = 1) ∨ (u n = 1 ∧ u (n + 1) = 0)) ∧
        v n = 0 ∧ v (n + 1) = 1 ∧ v (n + 2) = 0} ∪ {0} :=
  rfl

/-- Definitional unfolding of `HasBoundedGaps`. -/
theorem hasBoundedGaps_def (S : Set ℕ) (c : ℕ) :
    HasBoundedGaps S c =
      (S.Infinite ∧ ∀ k : ℕ, Nat.nth (· ∈ S) (k + 1) ≤ Nat.nth (· ∈ S) k + c) :=
  rfl

@[simp, grind =]
theorem hasBoundedGaps_iff (S : Set ℕ) (c : ℕ) :
    HasBoundedGaps S c ↔
      S.Infinite ∧ ∀ k : ℕ, Nat.nth (· ∈ S) (k + 1) ≤ Nat.nth (· ∈ S) k + c :=
  Iff.rfl

@[simp, grind =]
theorem mem_resetSet_iff (u : ℕ → Fin 2) (n : ℕ) :
    n ∈ resetSet u ↔ (u n = 0 ∧ u (n + 1) = 1 ∧ u (n + 2) = 0) ∨ n = 0 :=
  Iff.rfl

@[simp, grind =]
theorem mem_twoSeqResetSet_iff (u v : ℕ → Fin 2) (n : ℕ) :
    n ∈ twoSeqResetSet u v ↔
      (((u n = 0 ∧ u (n + 1) = 1) ∨ (u n = 1 ∧ u (n + 1) = 0)) ∧
        v n = 0 ∧ v (n + 1) = 1 ∧ v (n + 2) = 0) ∨ n = 0 :=
  Iff.rfl

/-- Zero always belongs to `resetSet u`. -/
theorem zero_mem_resetSet (u : ℕ → Fin 2) : 0 ∈ resetSet u :=
  Or.inr rfl

/-- Zero always belongs to `twoSeqResetSet u v`. -/
theorem zero_mem_twoSeqResetSet (u v : ℕ → Fin 2) : 0 ∈ twoSeqResetSet u v :=
  Or.inr rfl

@[simp, grind =]
theorem twoSeqResetSet_self (u : ℕ → Fin 2) : twoSeqResetSet u u = resetSet u := by
  ext n
  simp only [mem_twoSeqResetSet_iff, mem_resetSet_iff]
  tauto

/-- If `0 ∈ S`, the initial element `Nat.nth (· ∈ S) 0` of `S` is `0`. -/
theorem nth_zero_of_zero_mem {S : Set ℕ} (h0 : 0 ∈ S) : Nat.nth (· ∈ S) 0 = 0 :=
  Nat.nth_zero_of_zero h0

/-- The zeroth reset point `Nat.nth (· ∈ resetSet u) 0` is `0`. -/
@[grind =]
theorem nth_resetSet_zero (u : ℕ → Fin 2) : Nat.nth (· ∈ resetSet u) 0 = 0 :=
  nth_zero_of_zero_mem (zero_mem_resetSet u)

/-- The zeroth two-sequence reset point `Nat.nth (· ∈ twoSeqResetSet u v) 0` is `0`. -/
@[grind =]
theorem nth_twoSeqResetSet_zero (u v : ℕ → Fin 2) : Nat.nth (· ∈ twoSeqResetSet u v) 0 = 0 :=
  nth_zero_of_zero_mem (zero_mem_twoSeqResetSet u v)

section ResetRing

variable {R : Type*} [CommRing R]

/-- When `2 ≤ n` and `(u n, u (n + 1)) = (0, 1)`, `metaFib a b u (n + 1) = metaFib a b u n`. -/
theorem metaFib_succ_eq_of_zero_one (a b : R) (u : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n)
    (h0 : u n = 0) (h1 : u (n + 1) = 1) :
    metaFib a b u (n + 1) = metaFib a b u n := by
  rw [metaFib_of_eq_one a b u (by omega) h1, metaFib_of_eq_zero a b u hn h0]
  rfl

/-- When `2 ≤ n` and `(u n, u (n + 1), u (n + 2)) = (0, 1, 0)`,
`metaFib a b u (n + 2) = (a + b) * metaFib a b u (n + 1)`. -/
theorem metaFib_add_two_eq_of_reset (a b : R) (u : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n)
    (h0 : u n = 0) (h1 : u (n + 1) = 1) (h2 : u (n + 2) = 0) :
    metaFib a b u (n + 2) = (a + b) * metaFib a b u (n + 1) := by
  rw [metaFib_of_eq_zero a b u (by omega) h2]
  change a * metaFib a b u (n + 1) + b * metaFib a b u n = _
  rw [← metaFib_succ_eq_of_zero_one a b u hn h0 h1]
  ring

/-- Ring-level identity for `twoSeqMetaFib` when `2 ≤ n` and `(u n, v n) = (0, 0)`. -/
theorem twoSeqMetaFib_eq_of_zero_zero (a b : R) (u v : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n)
    (hu : u n = 0) (hv : v n = 0) :
    twoSeqMetaFib a b u v n =
      a * twoSeqMetaFib a b u v (n - 1) + b * twoSeqMetaFib a b u v (n - 2) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simp
  · rw [twoSeqMetaFib_of_ge_three a b u v hn3, hu, hv]
    simp

/-- Ring-level identity for `twoSeqMetaFib` when `2 ≤ n` and `(u n, v n) = (1, 0)`. -/
theorem twoSeqMetaFib_eq_of_one_zero (a b : R) (u v : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n)
    (hu : u n = 1) (hv : v n = 0) :
    twoSeqMetaFib a b u v n = (a + b) * twoSeqMetaFib a b u v (n - 2) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simp
  · rw [twoSeqMetaFib_of_ge_three a b u v hn3, hu, hv]
    change a * twoSeqMetaFib a b u v (n - 2) + b * twoSeqMetaFib a b u v (n - 2) = _
    ring

/-- Ring-level reset identity when `2 ≤ n`, `(u n, u (n + 1)) = (0, 1)`, and
`(v n, v (n + 1)) = (0, 1)`. -/
theorem twoSeqMetaFib_succ_eq_of_zero_one (a b : R) (u v : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n)
    (hu0 : u n = 0) (hu1 : u (n + 1) = 1) (hv0 : v n = 0) (hv1 : v (n + 1) = 1) :
    twoSeqMetaFib a b u v (n + 1) = twoSeqMetaFib a b u v n := by
  rw [twoSeqMetaFib_of_ge_three a b u v (by omega), hu1, hv1,
    twoSeqMetaFib_eq_of_zero_zero a b u v hn hu0 hv0]
  rfl

/-- Ring-level second reset identity when `2 ≤ n`, `(u n, u (n + 1)) = (0, 1)`, and
`(v n, v (n + 1), v (n + 2)) = (0, 1, 0)` (independent of `u (n + 2)`). -/
theorem twoSeqMetaFib_add_two_eq_of_zero_one (a b : R) (u v : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n)
    (hu0 : u n = 0) (hu1 : u (n + 1) = 1)
    (hv0 : v n = 0) (hv1 : v (n + 1) = 1) (hv2 : v (n + 2) = 0) :
    twoSeqMetaFib a b u v (n + 2) = (a + b) * twoSeqMetaFib a b u v (n + 1) := by
  have hsucc := twoSeqMetaFib_succ_eq_of_zero_one a b u v hn hu0 hu1 hv0 hv1
  rw [twoSeqMetaFib_of_ge_three a b u v (by omega), hv2]
  rcases fin2_eq_zero_or_one (u (n + 2)) with hu2 | hu2
  · rw [hu2]
    change a * twoSeqMetaFib a b u v (n + 1) + b * twoSeqMetaFib a b u v n = _
    rw [← hsucc]
    ring
  · rw [hu2]
    change a * twoSeqMetaFib a b u v n + b * twoSeqMetaFib a b u v n = _
    rw [← hsucc]
    ring

/-- Ring-level reset identity for `f̃(n + 1)` when `2 ≤ n`, `(u n, u (n + 1)) = (1, 0)`, and
`(v n, v (n + 1)) = (0, 1)`. -/
theorem twoSeqMetaFib_succ_eq_of_one_zero (a b : R) (u v : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n)
    (hu0 : u n = 1) (hu1 : u (n + 1) = 0) (hv0 : v n = 0) (hv1 : v (n + 1) = 1) :
    twoSeqMetaFib a b u v (n + 1) = (a ^ 2 + a * b + b) * twoSeqMetaFib a b u v (n - 2) := by
  rw [twoSeqMetaFib_of_ge_three a b u v (by omega), hu1, hv1]
  change a * twoSeqMetaFib a b u v n + b * twoSeqMetaFib a b u v (n - 2) = _
  rw [twoSeqMetaFib_eq_of_one_zero a b u v hn hu0 hv0]
  ring

/-- Ring-level reset identity for `f̃(n + 2)` when `2 ≤ n`,
`(u n, u (n + 1), u (n + 2)) = (1, 0, 0)`, and `(v n, v (n + 1), v (n + 2)) = (0, 1, 0)`. -/
theorem twoSeqMetaFib_add_two_eq_of_one_zero_zero (a b : R) (u v : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n)
    (hu0 : u n = 1) (hu1 : u (n + 1) = 0) (hu2 : u (n + 2) = 0)
    (hv0 : v n = 0) (hv1 : v (n + 1) = 1) (hv2 : v (n + 2) = 0) :
    twoSeqMetaFib a b u v (n + 2) =
      (a ^ 3 + a ^ 2 * b + 2 * a * b + b ^ 2) * twoSeqMetaFib a b u v (n - 2) := by
  rw [twoSeqMetaFib_of_ge_three a b u v (by omega), hu2, hv2]
  change a * twoSeqMetaFib a b u v (n + 1) + b * twoSeqMetaFib a b u v n = _
  rw [twoSeqMetaFib_succ_eq_of_one_zero a b u v hn hu0 hu1 hv0 hv1,
    twoSeqMetaFib_eq_of_one_zero a b u v hn hu0 hv0]
  ring

/-- Ring-level reset identity for `f̃(n + 2)` when `2 ≤ n`, `(u n, u (n + 2)) = (1, 1)`, and
`(v n, v (n + 2)) = (0, 0)`. -/
theorem twoSeqMetaFib_add_two_eq_of_one_zero_one (a b : R) (u v : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n)
    (hu0 : u n = 1) (hu2 : u (n + 2) = 1) (hv0 : v n = 0) (hv2 : v (n + 2) = 0) :
    twoSeqMetaFib a b u v (n + 2) = (a + b) ^ 2 * twoSeqMetaFib a b u v (n - 2) := by
  rw [twoSeqMetaFib_of_ge_three a b u v (by omega), hu2, hv2]
  change a * twoSeqMetaFib a b u v n + b * twoSeqMetaFib a b u v n = _
  rw [twoSeqMetaFib_eq_of_one_zero a b u v hn hu0 hv0]
  ring

end ResetRing

/-- At any reset index `n ∈ resetSet u` with `2 ≤ n`, `metaFibRatRatio u n = 1`. -/
theorem metaFibRatRatio_reset_zero (u : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n) (hmem : n ∈ resetSet u) :
    metaFibRatRatio u n = 1 := by
  rcases hmem with ⟨h0, h1, _⟩ | rfl
  · rw [metaFibRatRatio_def, metaFibRat_def,
      metaFib_succ_eq_of_zero_one paramA paramB u hn h0 h1, ← metaFibRat_def,
      div_self (metaFibRat_ne_zero u n)]
  · omega

/-- At any reset index `n ∈ resetSet u` with `2 ≤ n`,
`metaFibRatRatio u (n + 1) = paramA + paramB`. -/
theorem metaFibRatRatio_reset_one (u : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n) (hmem : n ∈ resetSet u) :
    metaFibRatRatio u (n + 1) = paramA + paramB := by
  rcases hmem with ⟨h0, h1, h2⟩ | rfl
  · rw [metaFibRatRatio_def, metaFibRat_def,
      metaFib_add_two_eq_of_reset paramA paramB u hn h0 h1 h2, ← metaFibRat_def,
      mul_div_cancel_right₀ _ (metaFibRat_ne_zero u (n + 1))]
  · omega

/-- First two-sequence reset-pair formula: for `2 ≤ n`, `(u n, u (n + 1)) = (0, 1)`, and
`(v n, v (n + 1), v (n + 2)) = (0, 1, 0)`, the ratio pair `(h̃(n), h̃(n + 1))` equals
`(1, paramA + paramB)`. -/
theorem twoSeqMetaFibRatRatio_pair_of_zero_one (u v : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n)
    (hu0 : u n = 0) (hu1 : u (n + 1) = 1)
    (hv0 : v n = 0) (hv1 : v (n + 1) = 1) (hv2 : v (n + 2) = 0) :
    (twoSeqMetaFibRatRatio u v n, twoSeqMetaFibRatRatio u v (n + 1)) =
      (1, paramA + paramB) := by
  ext <;> dsimp
  · rw [twoSeqMetaFibRatRatio_def, twoSeqMetaFibRat_def,
      twoSeqMetaFib_succ_eq_of_zero_one paramA paramB u v hn hu0 hu1 hv0 hv1,
      ← twoSeqMetaFibRat_def, div_self (twoSeqMetaFibRat_ne_zero u v n)]
  · rw [twoSeqMetaFibRatRatio_def, twoSeqMetaFibRat_def,
      twoSeqMetaFib_add_two_eq_of_zero_one paramA paramB u v hn hu0 hu1 hv0 hv1 hv2,
      ← twoSeqMetaFibRat_def, mul_div_cancel_right₀ _ (twoSeqMetaFibRat_ne_zero u v (n + 1))]

/-- Second two-sequence reset-pair formula: for `2 ≤ n`, `(u n, u (n + 1), u (n + 2)) = (1, 0, 0)`,
and `(v n, v (n + 1), v (n + 2)) = (0, 1, 0)`, the ratio pair `(h̃(n), h̃(n + 1))` equals
`((a^2 + ab + b) / (a + b), (a^3 + a^2 b + 2ab + b^2) / (a^2 + ab + b))` in `ℚ(a, b)`. -/
theorem twoSeqMetaFibRatRatio_pair_of_one_zero_zero (u v : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n)
    (hu0 : u n = 1) (hu1 : u (n + 1) = 0) (hu2 : u (n + 2) = 0)
    (hv0 : v n = 0) (hv1 : v (n + 1) = 1) (hv2 : v (n + 2) = 0) :
    (twoSeqMetaFibRatRatio u v n, twoSeqMetaFibRatRatio u v (n + 1)) =
      ((paramA ^ 2 + paramA * paramB + paramB) / (paramA + paramB),
        (paramA ^ 3 + paramA ^ 2 * paramB + 2 * paramA * paramB + paramB ^ 2) /
          (paramA ^ 2 + paramA * paramB + paramB)) := by
  have hne := twoSeqMetaFibRat_ne_zero u v (n - 2)
  ext <;> dsimp
  · rw [twoSeqMetaFibRatRatio_def, twoSeqMetaFibRat_def,
      twoSeqMetaFib_succ_eq_of_one_zero paramA paramB u v hn hu0 hu1 hv0 hv1,
      twoSeqMetaFib_eq_of_one_zero paramA paramB u v hn hu0 hv0, ← twoSeqMetaFibRat_def,
      mul_div_mul_right _ _ hne]
  · rw [twoSeqMetaFibRatRatio_def, twoSeqMetaFibRat_def,
      twoSeqMetaFib_add_two_eq_of_one_zero_zero paramA paramB u v hn hu0 hu1 hu2 hv0 hv1 hv2,
      twoSeqMetaFib_succ_eq_of_one_zero paramA paramB u v hn hu0 hu1 hv0 hv1,
      ← twoSeqMetaFibRat_def, mul_div_mul_right _ _ hne]

/-- Third two-sequence reset-pair formula: for `2 ≤ n`, `(u n, u (n + 1), u (n + 2)) = (1, 0, 1)`,
and `(v n, v (n + 1), v (n + 2)) = (0, 1, 0)`, the ratio pair `(h̃(n), h̃(n + 1))` equals
`((a^2 + ab + b) / (a + b), (a + b)^2 / (a^2 + ab + b))` in `ℚ(a, b)`. -/
theorem twoSeqMetaFibRatRatio_pair_of_one_zero_one (u v : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n)
    (hu0 : u n = 1) (hu1 : u (n + 1) = 0) (hu2 : u (n + 2) = 1)
    (hv0 : v n = 0) (hv1 : v (n + 1) = 1) (hv2 : v (n + 2) = 0) :
    (twoSeqMetaFibRatRatio u v n, twoSeqMetaFibRatRatio u v (n + 1)) =
      ((paramA ^ 2 + paramA * paramB + paramB) / (paramA + paramB),
        (paramA + paramB) ^ 2 / (paramA ^ 2 + paramA * paramB + paramB)) := by
  have hne := twoSeqMetaFibRat_ne_zero u v (n - 2)
  ext <;> dsimp
  · rw [twoSeqMetaFibRatRatio_def, twoSeqMetaFibRat_def,
      twoSeqMetaFib_succ_eq_of_one_zero paramA paramB u v hn hu0 hu1 hv0 hv1,
      twoSeqMetaFib_eq_of_one_zero paramA paramB u v hn hu0 hv0, ← twoSeqMetaFibRat_def,
      mul_div_mul_right _ _ hne]
  · rw [twoSeqMetaFibRatRatio_def, twoSeqMetaFibRat_def,
      twoSeqMetaFib_add_two_eq_of_one_zero_one paramA paramB u v hn hu0 hu2 hv0 hv2,
      twoSeqMetaFib_succ_eq_of_one_zero paramA paramB u v hn hu0 hu1 hv0 hv1,
      ← twoSeqMetaFibRat_def, mul_div_mul_right _ _ hne]

/-! ### 5. Block substitution `(0, 0, 0) ↔ (0, 1, 1, 0)` -/

/-- Block insertion replacing a block `(u_k, u_{k+1}, u_{k+2}) = (0, 0, 0)` by
`(0, 1, 1, 0)` and shifting subsequent entries right by `1`. -/
def insertBlock0110 (u : ℕ → Fin 2) (k : ℕ) (n : ℕ) : Fin 2 :=
  if n ≤ k then u n else if n = k + 1 ∨ n = k + 2 then 1 else u (n - 1)

/-- Inverse block deletion replacing a block `(u'_k, u'_{k+1}, u'_{k+2}, u'_{k+3}) = (0, 1, 1, 0)`
by `(0, 0, 0)` and shifting subsequent entries left by `1`. -/
def deleteBlock0110 (u' : ℕ → Fin 2) (k : ℕ) (n : ℕ) : Fin 2 :=
  if n ≤ k then u' n else if n ≤ k + 2 then 0 else u' (n + 1)

/-- Definitional unfolding of `insertBlock0110`. -/
theorem insertBlock0110_def (u : ℕ → Fin 2) (k n : ℕ) :
    insertBlock0110 u k n =
      if n ≤ k then u n else if n = k + 1 ∨ n = k + 2 then 1 else u (n - 1) :=
  rfl

/-- Definitional unfolding of `deleteBlock0110`. -/
theorem deleteBlock0110_def (u' : ℕ → Fin 2) (k n : ℕ) :
    deleteBlock0110 u' k n =
      if n ≤ k then u' n else if n ≤ k + 2 then 0 else u' (n + 1) :=
  rfl

theorem insertBlock0110_of_le (u : ℕ → Fin 2) {k n : ℕ} (hn : n ≤ k) :
    insertBlock0110 u k n = u n := by
  simp [insertBlock0110_def, hn]

@[simp, grind =]
theorem insertBlock0110_add_one (u : ℕ → Fin 2) (k : ℕ) :
    insertBlock0110 u k (k + 1) = 1 := by
  simp [insertBlock0110_def]

@[simp, grind =]
theorem insertBlock0110_add_two (u : ℕ → Fin 2) (k : ℕ) :
    insertBlock0110 u k (k + 2) = 1 := by
  rw [insertBlock0110_def]
  split_ifs <;> omega

theorem insertBlock0110_of_ge_add_three (u : ℕ → Fin 2) {k n : ℕ} (hn : k + 3 ≤ n) :
    insertBlock0110 u k n = u (n - 1) := by
  rw [insertBlock0110_def]
  split_ifs <;> omega

theorem deleteBlock0110_of_le (u' : ℕ → Fin 2) {k n : ℕ} (hn : n ≤ k) :
    deleteBlock0110 u' k n = u' n := by
  simp [deleteBlock0110_def, hn]

@[simp, grind =]
theorem deleteBlock0110_add_one (u' : ℕ → Fin 2) (k : ℕ) :
    deleteBlock0110 u' k (k + 1) = 0 := by
  simp [deleteBlock0110_def]

@[simp, grind =]
theorem deleteBlock0110_add_two (u' : ℕ → Fin 2) (k : ℕ) :
    deleteBlock0110 u' k (k + 2) = 0 := by
  rw [deleteBlock0110_def]
  split_ifs <;> omega

theorem deleteBlock0110_of_ge_add_three (u' : ℕ → Fin 2) {k n : ℕ} (hn : k + 3 ≤ n) :
    deleteBlock0110 u' k n = u' (n + 1) := by
  rw [deleteBlock0110_def]
  split_ifs <;> omega

/-- Deleting a `(0, 1, 1, 0)` block and re-inserting it recovers `u'`. -/
theorem insertBlock0110_deleteBlock0110 {u' : ℕ → Fin 2} {k : ℕ}
    (h1 : u' (k + 1) = 1) (h2 : u' (k + 2) = 1) (h3 : u' (k + 3) = 0) :
    insertBlock0110 (deleteBlock0110 u' k) k = u' := by
  ext n
  by_cases hnk : n ≤ k
  · rw [insertBlock0110_of_le _ hnk, deleteBlock0110_of_le _ hnk]
  · rcases eq_or_ne n (k + 1) with rfl | hn1
    · rw [insertBlock0110_add_one, h1]
    · rcases eq_or_ne n (k + 2) with rfl | hn2
      · rw [insertBlock0110_add_two, h2]
      · rw [insertBlock0110_of_ge_add_three _ (by omega)]
        rcases eq_or_ne n (k + 3) with rfl | hn3
        · simp [h3]
        · rw [deleteBlock0110_of_ge_add_three _ (by omega), Nat.sub_add_cancel (by omega)]

/-- Inserting `(0, 1, 1, 0)` into `(0, 0, 0)` and deleting it recovers `u`. -/
theorem deleteBlock0110_insertBlock0110 {u : ℕ → Fin 2} {k : ℕ}
    (h1 : u (k + 1) = 0) (h2 : u (k + 2) = 0) :
    deleteBlock0110 (insertBlock0110 u k) k = u := by
  ext n
  by_cases hnk : n ≤ k
  · rw [deleteBlock0110_of_le _ hnk, insertBlock0110_of_le _ hnk]
  · rcases eq_or_ne n (k + 1) with rfl | hn1
    · rw [deleteBlock0110_add_one, h1]
    · rcases eq_or_ne n (k + 2) with rfl | hn2
      · rw [deleteBlock0110_add_two, h2]
      · rw [deleteBlock0110_of_ge_add_three _ (by omega),
          insertBlock0110_of_ge_add_three _ (by omega)]
        rfl

section BlockMetaFib

variable {R : Type*} [CommRing R]

/-- Up to index `k`, `metaFib a b (insertBlock0110 u k)` agrees with `metaFib a b u`. -/
theorem metaFib_insertBlock0110_le (a b : R) (u : ℕ → Fin 2) (k : ℕ) {n : ℕ} (hn : n ≤ k) :
    metaFib a b (insertBlock0110 u k) n = metaFib a b u n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | m + 3 =>
      have hm3 : 3 ≤ m + 3 := by omega
      rw [metaFib_of_ge_three a b (insertBlock0110 u k) hm3, metaFib_of_ge_three a b u hm3,
        insertBlock0110_of_le u hn, ih _ (by omega) (by omega), ih _ (by omega) (by omega)]

/-- At index `k + 1` (with `2 ≤ k` and `u k = 0`), `metaFib a b (insertBlock0110 u k) (k + 1)`
duplicates `metaFib a b u k`. -/
theorem metaFib_insertBlock0110_succ_self (a b : R) (u : ℕ → Fin 2) {k : ℕ} (hk : 2 ≤ k)
    (h0 : u k = 0) :
    metaFib a b (insertBlock0110 u k) (k + 1) = metaFib a b u k := by
  rw [metaFib_of_eq_one a b (insertBlock0110 u k) (by omega) (insertBlock0110_add_one u k),
    metaFib_of_eq_zero a b u hk h0]
  have heq1 : k + 1 - 2 = k - 1 := by omega
  have heq2 : k + 1 - 3 = k - 2 := by omega
  rw [heq1, heq2, metaFib_insertBlock0110_le a b u k (by omega),
    metaFib_insertBlock0110_le a b u k (by omega)]

/-- For all `n ≥ k` (when `2 ≤ k` and `(u k, u (k + 1), u (k + 2)) = (0, 0, 0)`),
`metaFib a b (insertBlock0110 u k) (n + 1) = metaFib a b u n`. -/
theorem metaFib_insertBlock0110_ge (a b : R) (u : ℕ → Fin 2) {k : ℕ} (hk : 2 ≤ k)
    (h0 : u k = 0) (h1 : u (k + 1) = 0) (h2 : u (k + 2) = 0) {n : ℕ} (hn : k ≤ n) :
    metaFib a b (insertBlock0110 u k) (n + 1) = metaFib a b u n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rcases eq_or_lt_of_le hn with rfl | hkm
    · exact metaFib_insertBlock0110_succ_self a b u hk h0
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkm) with rfl | hkm2
      · rw [metaFib_of_eq_one a b (insertBlock0110 u k) (by omega) (insertBlock0110_add_two u k),
          metaFib_of_eq_zero a b u (by omega) h1]
        have hs1 : k + 2 - 2 = k := by omega
        have hs2 : k + 2 - 3 = k - 1 := by omega
        have hs3 : k + 1 - 1 = k := by omega
        have hs4 : k + 1 - 2 = k - 1 := by omega
        rw [hs1, hs2, hs3, hs4, metaFib_insertBlock0110_le a b u k (le_refl k),
          metaFib_insertBlock0110_le a b u k (by omega)]
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkm2) with rfl | hkm3
        · have hu3 : insertBlock0110 u k (k + 3) = 0 := by
            rw [insertBlock0110_of_ge_add_three u (le_refl (k + 3))]
            exact h2
          rw [metaFib_of_eq_zero a b (insertBlock0110 u k) (by omega) hu3,
            metaFib_of_eq_zero a b u (by omega) h2]
          change a * metaFib a b (insertBlock0110 u k) ((k + 1) + 1) +
              b * metaFib a b (insertBlock0110 u k) (k + 1) =
            a * metaFib a b u (k + 1) + b * metaFib a b u k
          rw [ih (k + 1) (by omega) (by omega), ih k (by omega) (le_refl k)]
        · have hu_shift : insertBlock0110 u k (m + 1) = u m :=
            insertBlock0110_of_ge_add_three u (by omega)
          rcases fin2_eq_zero_or_one (u m) with hum | hum
          · rw [metaFib_of_eq_zero a b (insertBlock0110 u k) (by omega) (hu_shift.trans hum),
              metaFib_of_eq_zero a b u (by omega) hum]
            have heq1 : m + 1 - 1 = (m - 1) + 1 := by omega
            have heq2 : m + 1 - 2 = (m - 2) + 1 := by omega
            rw [heq1, heq2, ih (m - 1) (by omega) (by omega), ih (m - 2) (by omega) (by omega)]
          · rw [metaFib_of_eq_one a b (insertBlock0110 u k) (by omega) (hu_shift.trans hum),
              metaFib_of_eq_one a b u (by omega) hum]
            have heq1 : m + 1 - 2 = (m - 2) + 1 := by omega
            have heq2 : m + 1 - 3 = (m - 3) + 1 := by omega
            rw [heq1, heq2, ih (m - 2) (by omega) (by omega), ih (m - 3) (by omega) (by omega)]

/-- Up to index `k`, `metaFib a b (deleteBlock0110 u' k)` agrees with `metaFib a b u'`. -/
theorem metaFib_deleteBlock0110_le (a b : R) (u' : ℕ → Fin 2) (k : ℕ) {n : ℕ} (hn : n ≤ k) :
    metaFib a b (deleteBlock0110 u' k) n = metaFib a b u' n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | m + 3 =>
      have hm3 : 3 ≤ m + 3 := by omega
      rw [metaFib_of_ge_three a b (deleteBlock0110 u' k) hm3, metaFib_of_ge_three a b u' hm3,
        deleteBlock0110_of_le u' hn, ih _ (by omega) (by omega), ih _ (by omega) (by omega)]

/-- For all `n ≥ k` (when `2 ≤ k` and `(u' k, u' (k + 1), u' (k + 2), u' (k + 3)) = (0, 1, 1, 0)`),
`metaFib a b (deleteBlock0110 u' k) n = metaFib a b u' (n + 1)`. -/
theorem metaFib_deleteBlock0110_ge (a b : R) (u' : ℕ → Fin 2) {k : ℕ} (hk : 2 ≤ k)
    (h0 : u' k = 0) (h1 : u' (k + 1) = 1) (h2 : u' (k + 2) = 1) (h3 : u' (k + 3) = 0)
    {n : ℕ} (hn : k ≤ n) :
    metaFib a b (deleteBlock0110 u' k) n = metaFib a b u' (n + 1) := by
  conv_rhs => rw [← insertBlock0110_deleteBlock0110 h1 h2 h3]
  exact (metaFib_insertBlock0110_ge a b (deleteBlock0110 u' k) hk
    (by rw [deleteBlock0110_of_le _ (le_refl k), h0])
    (deleteBlock0110_add_one u' k) (deleteBlock0110_add_two u' k) hn).symm

end BlockMetaFib

/-- Replacing a block `(0, 0, 0)` at `k ≥ 2` with `(0, 1, 1, 0)` preserves the guarded rational
ratio set `seqRatioSet (metaFib a b ·)` for every `(a, b) ∈ ℤ²`. -/
theorem seqRatioSet_metaFib_insertBlock0110 (a b : ℤ) (u : ℕ → Fin 2) {k : ℕ} (hk : 2 ≤ k)
    (h0 : u k = 0) (h1 : u (k + 1) = 0) (h2 : u (k + 2) = 0) :
    seqRatioSet (metaFib a b (insertBlock0110 u k)) = seqRatioSet (metaFib a b u) := by
  ext q
  simp only [mem_seqRatioSet_iff]
  constructor
  · rintro ⟨n, hfn, rfl⟩
    rcases lt_trichotomy n k with hlt | heq | hgt
    · refine ⟨n, ?_, ?_⟩
      · rwa [metaFib_insertBlock0110_le a b u k (le_of_lt hlt)] at hfn
      · rw [metaFib_insertBlock0110_le a b u k hlt,
          metaFib_insertBlock0110_le a b u k (le_of_lt hlt)]
    · subst heq
      rw [metaFib_insertBlock0110_le a b u n (le_refl n)] at hfn
      refine ⟨0, by simp, ?_⟩
      rw [metaFib_insertBlock0110_succ_self a b u hk h0,
        metaFib_insertBlock0110_le a b u n (le_refl n),
        div_self (Int.cast_ne_zero.mpr hfn)]
      simp
    · have hne0 : n ≠ 0 := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne0
      have hkm : k ≤ m := by omega
      rw [metaFib_insertBlock0110_ge a b u hk h0 h1 h2 hkm] at hfn
      refine ⟨m, hfn, ?_⟩
      rw [metaFib_insertBlock0110_ge a b u hk h0 h1 h2 (by omega),
        metaFib_insertBlock0110_ge a b u hk h0 h1 h2 hkm]
  · rintro ⟨m, hfm, rfl⟩
    by_cases hmk : m < k
    · refine ⟨m, ?_, ?_⟩
      · rwa [metaFib_insertBlock0110_le a b u k (le_of_lt hmk)]
      · rw [metaFib_insertBlock0110_le a b u k hmk,
          metaFib_insertBlock0110_le a b u k (le_of_lt hmk)]
    · have hkm : k ≤ m := le_of_not_gt hmk
      refine ⟨m + 1, ?_, ?_⟩
      · rwa [metaFib_insertBlock0110_ge a b u hk h0 h1 h2 hkm]
      · rw [metaFib_insertBlock0110_ge a b u hk h0 h1 h2 (by omega),
          metaFib_insertBlock0110_ge a b u hk h0 h1 h2 hkm]

/-- Replacing a block `(0, 0, 0)` at `k ≥ 2` with `(0, 1, 1, 0)` preserves the universal
rational-function ratio set `ratFuncRatioSet` in `ℚ(a, b)`. -/
theorem ratFuncRatioSet_insertBlock0110 (u : ℕ → Fin 2) {k : ℕ} (hk : 2 ≤ k)
    (h0 : u k = 0) (h1 : u (k + 1) = 0) (h2 : u (k + 2) = 0) :
    ratFuncRatioSet (insertBlock0110 u k) = ratFuncRatioSet u := by
  ext r
  simp only [ratFuncRatioSet_def, Set.mem_range, metaFibRatRatio_def, metaFibRat_def]
  constructor
  · rintro ⟨n, rfl⟩
    rcases lt_trichotomy n k with hlt | heq | hgt
    · refine ⟨n, ?_⟩
      rw [metaFib_insertBlock0110_le paramA paramB u k hlt,
        metaFib_insertBlock0110_le paramA paramB u k (le_of_lt hlt)]
    · subst heq
      refine ⟨0, ?_⟩
      rw [metaFib_insertBlock0110_succ_self paramA paramB u hk h0,
        metaFib_insertBlock0110_le paramA paramB u n (le_refl n), ← metaFibRat_def,
        div_self (metaFibRat_ne_zero u n)]
      simp [metaFibRat_def]
    · have hne0 : n ≠ 0 := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne0
      have hkm : k ≤ m := by omega
      refine ⟨m, ?_⟩
      rw [metaFib_insertBlock0110_ge paramA paramB u hk h0 h1 h2 (by omega),
        metaFib_insertBlock0110_ge paramA paramB u hk h0 h1 h2 hkm]
  · rintro ⟨m, rfl⟩
    by_cases hmk : m < k
    · refine ⟨m, ?_⟩
      rw [metaFib_insertBlock0110_le paramA paramB u k hmk,
        metaFib_insertBlock0110_le paramA paramB u k (le_of_lt hmk)]
    · have hkm : k ≤ m := le_of_not_gt hmk
      refine ⟨m + 1, ?_⟩
      rw [metaFib_insertBlock0110_ge paramA paramB u hk h0 h1 h2 (by omega),
        metaFib_insertBlock0110_ge paramA paramB u hk h0 h1 h2 hkm]

/-- Replacing a block `(0, 1, 1, 0)` at `k ≥ 2` with `(0, 0, 0)` preserves the guarded rational
ratio set `seqRatioSet (metaFib a b ·)` for every `(a, b) ∈ ℤ²`. -/
theorem seqRatioSet_metaFib_deleteBlock0110 (a b : ℤ) (u' : ℕ → Fin 2) {k : ℕ} (hk : 2 ≤ k)
    (h0 : u' k = 0) (h1 : u' (k + 1) = 1) (h2 : u' (k + 2) = 1) (h3 : u' (k + 3) = 0) :
    seqRatioSet (metaFib a b (deleteBlock0110 u' k)) = seqRatioSet (metaFib a b u') := by
  conv_rhs => rw [← insertBlock0110_deleteBlock0110 h1 h2 h3]
  exact (seqRatioSet_metaFib_insertBlock0110 a b (deleteBlock0110 u' k) hk
    (by rw [deleteBlock0110_of_le _ (le_refl k), h0])
    (deleteBlock0110_add_one u' k) (deleteBlock0110_add_two u' k)).symm

/-- Replacing a block `(0, 1, 1, 0)` at `k ≥ 2` with `(0, 0, 0)` preserves the universal
rational-function ratio set `ratFuncRatioSet` in `ℚ(a, b)`. -/
theorem ratFuncRatioSet_deleteBlock0110 (u' : ℕ → Fin 2) {k : ℕ} (hk : 2 ≤ k)
    (h0 : u' k = 0) (h1 : u' (k + 1) = 1) (h2 : u' (k + 2) = 1) (h3 : u' (k + 3) = 0) :
    ratFuncRatioSet (deleteBlock0110 u' k) = ratFuncRatioSet u' := by
  conv_rhs => rw [← insertBlock0110_deleteBlock0110 h1 h2 h3]
  exact (ratFuncRatioSet_insertBlock0110 (deleteBlock0110 u' k) hk
    (by rw [deleteBlock0110_of_le _ (le_refl k), h0])
    (deleteBlock0110_add_one u' k) (deleteBlock0110_add_two u' k)).symm

end Papers.arxiv_2412_11319
