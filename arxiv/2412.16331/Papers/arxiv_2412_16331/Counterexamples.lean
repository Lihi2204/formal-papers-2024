module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas Mifrani, "Efficient points in a sum of
   sets of alternatives", arXiv:2412.16331, https://arxiv.org/abs/2412.16331. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16331.Defs
public import Papers.arxiv_2412_16331.SumEquality
public import Papers.arxiv_2412_16331.IncomparableShifts
public import Papers.arxiv_2412_16331.Examples
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.SymmDiff

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples, Infinite-Set Remarks, and Non-Abelian Heisenberg Witness

This module formalizes the remaining Section 3 counterexamples and remarks from Anas Mifrani,
*Efficient points in a sum of sets of alternatives* (`arXiv:2412.16331`):

- The symmetric-difference power-set counterexample on `AsBoolRing (Set ℕ)` (`symmDiffSupersetRel`,
  `remCor1A₀`, `remCor1B₀`, `rem_cor1_source_erratum`) and repaired infinite-set counterexample on
  `Fin 2 → ℝ` (`remCor1A`, `rem_cor1_repaired`).
- The non-abelian counterexample to the commutative multiplicity normal form of Lemma 4 on the
  discrete Heisenberg group `Additive (TauCeti.HeisenbergGroup ℤ)` (`heisOrder`,
  `prop3_nonabelian_counterexample`).
- The infinite-set remarks for incomparable shifts (`rem_thm6`, `remThm7B`, `rem_thm7`,
  `remThm8B`, `rem_thm8`) and the two-point finite shift analysis (`ex7A`, `ex7`) on `Fin 2 → ℝ`.

## Main declarations

- `Papers.arxiv_2412_16331.symmDiffSupersetRel`, `Papers.arxiv_2412_16331.remCor1A₀`,
  `Papers.arxiv_2412_16331.remCor1B₀`, `Papers.arxiv_2412_16331.rem_cor1_source_erratum`,
  `Papers.arxiv_2412_16331.remCor1A`, `Papers.arxiv_2412_16331.rem_cor1_repaired`.
- `Papers.arxiv_2412_16331.heisOrder`,
  `Papers.arxiv_2412_16331.prop3_nonabelian_counterexample`.
- `Papers.arxiv_2412_16331.remThm7B`, `Papers.arxiv_2412_16331.rem_thm7`.
- `Papers.arxiv_2412_16331.ex7A`, `Papers.arxiv_2412_16331.ex7`.
- `Papers.arxiv_2412_16331.remThm8B`, `Papers.arxiv_2412_16331.rem_thm8`.
- `Papers.arxiv_2412_16331.rem_thm6`.

## Source correspondence

- `\label{rem_cor1}` (`sn-article.tex`, lines 409–415): `symmDiffSupersetRel`, `remCor1A₀`,
  `remCor1B₀`, `rem_cor1_source_erratum`, `remCor1A`, `rem_cor1_repaired`.
- `\label{prop3}` (`sn-article.tex`, lines 831–834): `heisOrder`,
  `prop3_nonabelian_counterexample`.
- `\label{rem_thm6}` (`sn-article.tex`, line 872): `rem_thm6`.
- `\label{rem_thm7}` (`sn-article.tex`, lines 1072–1075): `remThm7B`, `rem_thm7`.
- `\label{ex7}` (`sn-article.tex`, lines 1082–1129): `ex7A`, `ex7`.
- `\label{rem_thm8}` (`sn-article.tex`, lines 1142–1146): `remThm8B`, `rem_thm8`.

## Formalization Notes

- `\label{rem_cor1}` (`sn-article.tex`, lines 409–415): on `AsBoolRing (Set ℕ)` under superset
  order `symmDiffSupersetRel`, `remCor1A₀` is unstable (since `{0, 1, 2}` strictly dominates
  `{2}`), `symmDiffSupersetRel` fails (P3), and `remCor1B₀` fails (P5) (`rem_cor1_source_erratum`).
  A valid infinite-set example holds on `Fin 2 → ℝ` (`rem_cor1_repaired`).
- `\label{prop3}` (`sn-article.tex`, lines 831–834): the non-negative multiplicity normal form
  `a^i = a^j + p_{i,1} b^1 + ... + p_{i,m} b^m` fails in non-abelian groups, witnessed by
  `Additive (TauCeti.HeisenbergGroup ℤ)` with `heisOrder` (`prop3_nonabelian_counterexample`).
- `\label{rem_thm6}` (`sn-article.tex`, line 872): cites Example 1 (`ex1A`) as an infinite-set
  counterexample, whereas `ex1A` in $S_3$ is finite; valid infinite-set examples are given by
  `remCor1A` and `ex2A` (`rem_thm6`).
- `\label{rem_thm7}` (`sn-article.tex`, lines 1072–1075): refers to `\label{ex1}` instead of
  `\label{ex2}` and asserts `A + B = A`, whereas `![-1, 1] ∈ ex2A + remThm7B` and `∉ ex2A`;
  nevertheless `efficientSet (· ≥ ·) (ex2A + remThm7B) = efficientSet (· ≥ ·) ex2A` holds
  (`rem_thm7`).
-/

@[expose] public section

namespace Papers.arxiv_2412_16331

open Order
open scoped Pointwise

/-! ### Private `Fin 2 → ℝ` helpers -/

private lemma fin2_ge_iff' {x y : Fin 2 → ℝ} :
    x ≥ y ↔ y 0 ≤ x 0 ∧ y 1 ≤ x 1 := by
  change y ≤ x ↔ _
  rw [Pi.le_def, Fin.forall_fin_two]

private lemma fin2_strictPart_ge_iff' {x y : Fin 2 → ℝ} :
    StrictPart (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) x y ↔
      (y 0 ≤ x 0 ∧ y 1 ≤ x 1) ∧ ¬ (x 0 ≤ y 0 ∧ x 1 ≤ y 1) := by
  rw [strictPart_iff, fin2_ge_iff', fin2_ge_iff']

private lemma fin2_ext_iff' {x y : Fin 2 → ℝ} : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption⟩

private lemma fin2_list_sum_replicate_eq_nsmul {L : List (Fin 2 → ℝ)} {b : Fin 2 → ℝ}
    (hb : ∀ x ∈ L, x = b) : L.sum = L.length • b := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx : x = b := hb x List.mem_cons_self
    have hxs : xs.sum = xs.length • b := ih fun z hz ↦ hb z (List.mem_cons_of_mem x hz)
    rw [List.sum_cons, hx, hxs, List.length_cons, succ_nsmul, add_comm]

private lemma fin2_isPropP5_pair_zero (b : Fin 2 → ℝ) :
    IsPropP5 (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) {0, b} := by
  rw [isPropP5_iff_list]
  intro L hne hmem hsum
  by_cases hzero : ∃ x ∈ L, x = 0
  · obtain ⟨x, hxL, rfl⟩ := hzero
    exact ⟨0, hxL, le_rfl⟩
  · push Not at hzero
    have hallb : ∀ x ∈ L, x = b := fun x hxL ↦ by
      have hm : x ∈ ({0, b} : Set (Fin 2 → ℝ)) := hmem x hxL
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      exact hm.resolve_left (hzero x hxL)
    have hLsum : L.sum = L.length • b := fin2_list_sum_replicate_eq_nsmul hallb
    have hpos : (0 : ℝ) < (L.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)
    rw [hLsum, fin2_ge_iff'] at hsum
    have h0 : (L.length : ℝ) * b 0 ≤ 0 := by simpa [Pi.smul_apply, nsmul_eq_mul] using hsum.1
    have h1 : (L.length : ℝ) * b 1 ≤ 0 := by simpa [Pi.smul_apply, nsmul_eq_mul] using hsum.2
    have hb0 : b 0 ≤ 0 := nonpos_of_mul_nonpos_right h0 hpos
    have hb1 : b 1 ≤ 0 := nonpos_of_mul_nonpos_right h1 hpos
    cases L with
    | nil => exact (hne rfl).elim
    | cons x xs =>
      refine ⟨x, List.mem_cons_self, ?_⟩
      rw [hallb x List.mem_cons_self, fin2_ge_iff']
      exact ⟨hb0, hb1⟩

/-! ### Symmetric-difference counterexample and repaired Euclidean example -/

section Remark3

/-- Superset relation on `AsBoolRing (Set ℕ)`: `x` is at least as good as `y` when
`ofBoolRing y ⊆ ofBoolRing x`. -/
def symmDiffSupersetRel (x y : AsBoolRing (Set ℕ)) : Prop :=
  ofBoolRing y ⊆ ofBoolRing x

/-- Definitional equality for `symmDiffSupersetRel`. -/
theorem symmDiffSupersetRel_def (x y : AsBoolRing (Set ℕ)) :
    symmDiffSupersetRel x y = (ofBoolRing y ⊆ ofBoolRing x) := rfl

/-- Characterization of `symmDiffSupersetRel`. -/
@[simp, grind =]
lemma symmDiffSupersetRel_iff {x y : AsBoolRing (Set ℕ)} :
    symmDiffSupersetRel x y ↔ ofBoolRing y ⊆ ofBoolRing x := Iff.rfl

/-- Set `{{n}, {0, 1, n} | n ≥ 2}` in `AsBoolRing (Set ℕ)`. -/
def remCor1A₀ : Set (AsBoolRing (Set ℕ)) :=
  {s : AsBoolRing (Set ℕ) | ∃ n ≥ 2, ofBoolRing s = {n} ∨ ofBoolRing s = {0, 1, n}}

/-- Singleton `{toBoolRing {0, 1}}` in `AsBoolRing (Set ℕ)`. -/
def remCor1B₀ : Set (AsBoolRing (Set ℕ)) :=
  {toBoolRing ({0, 1} : Set ℕ)}

private lemma symmDiff_singleton_pair {n : ℕ} (hn : 2 ≤ n) :
    symmDiff ({n} : Set ℕ) {0, 1} = {0, 1, n} := by
  ext x
  simp only [Set.mem_symmDiff, Set.mem_singleton_iff, Set.mem_insert_iff]
  omega

private lemma symmDiff_triple_pair {n : ℕ} (hn : 2 ≤ n) :
    symmDiff ({0, 1, n} : Set ℕ) {0, 1} = {n} := by
  ext x
  simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- For `remCor1A₀` and `remCor1B₀` in `AsBoolRing (Set ℕ)` under `symmDiffSupersetRel`,
`remCor1A₀ + remCor1B₀ = remCor1A₀` and `toBoolRing {0, 1} ≠ 0` hold, yet `remCor1A₀` is unstable
(with `toBoolRing {0, 1, 2}` strictly dominating `toBoolRing {2}`), `symmDiffSupersetRel` fails
(P3), and `remCor1B₀` fails (P5). -/
theorem rem_cor1_source_erratum :
    remCor1A₀ + remCor1B₀ = remCor1A₀ ∧
    toBoolRing ({0, 1} : Set ℕ) ≠ 0 ∧
    StrictPart symmDiffSupersetRel (toBoolRing {0, 1, 2}) (toBoolRing {2}) ∧
    ¬ IsStable symmDiffSupersetRel remCor1A₀ ∧
    ¬ IsIsotone symmDiffSupersetRel ∧
    ¬ IsPropP5 symmDiffSupersetRel remCor1B₀ := by
  have hstrict : StrictPart symmDiffSupersetRel (toBoolRing {0, 1, 2}) (toBoolRing {2}) := by
    rw [strictPart_iff, symmDiffSupersetRel_iff, symmDiffSupersetRel_iff,
      ofBoolRing_toBoolRing, ofBoolRing_toBoolRing]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      simp
    · intro hsub
      have h0 : (0 : ℕ) ∈ ({2} : Set ℕ) := hsub (by simp)
      revert h0; decide
  refine ⟨?_, ?_, hstrict, ?_, ?_, ?_⟩
  · ext s
    constructor
    · rintro ⟨a, ⟨n, hn, ha⟩, b, hb, rfl⟩
      simp only [remCor1B₀, Set.mem_singleton_iff] at hb
      subst hb
      refine ⟨n, hn, ?_⟩
      rw [ofBoolRing_add, ofBoolRing_toBoolRing]
      rcases ha with ha | ha
      · right; rw [ha, symmDiff_singleton_pair hn]
      · left; rw [ha, symmDiff_triple_pair hn]
    · rintro ⟨n, hn, hs⟩
      rcases hs with hs | hs
      · refine ⟨toBoolRing {0, 1, n}, ⟨n, hn, Or.inr (ofBoolRing_toBoolRing _)⟩,
          toBoolRing {0, 1}, rfl, ?_⟩
        apply ofBoolRing_inj.mp
        rw [hs, ofBoolRing_add, ofBoolRing_toBoolRing, ofBoolRing_toBoolRing,
          symmDiff_triple_pair hn]
      · refine ⟨toBoolRing {n}, ⟨n, hn, Or.inl (ofBoolRing_toBoolRing _)⟩,
          toBoolRing {0, 1}, rfl, ?_⟩
        apply ofBoolRing_inj.mp
        rw [hs, ofBoolRing_add, ofBoolRing_toBoolRing, ofBoolRing_toBoolRing,
          symmDiff_singleton_pair hn]
  · intro h0
    have hval := congrArg ofBoolRing h0
    rw [ofBoolRing_toBoolRing, ofBoolRing_zero, Set.bot_eq_empty] at hval
    have hmem : (0 : ℕ) ∈ (∅ : Set ℕ) := hval ▸ (by simp)
    exact hmem
  · intro hStab
    rw [isStable_iff_forall] at hStab
    have hm1 : toBoolRing ({2} : Set ℕ) ∈ remCor1A₀ :=
      ⟨2, le_rfl, Or.inl (ofBoolRing_toBoolRing _)⟩
    have hm2 : toBoolRing ({0, 1, 2} : Set ℕ) ∈ remCor1A₀ :=
      ⟨2, le_rfl, Or.inr (ofBoolRing_toBoolRing _)⟩
    exact hStab (toBoolRing {2}) hm1 (toBoolRing {0, 1, 2}) hm2 hstrict
  · intro hIso
    have hrel : symmDiffSupersetRel (toBoolRing {0}) 0 := by
      rw [symmDiffSupersetRel_iff, ofBoolRing_zero]
      exact Set.empty_subset _
    have hleft := hIso.add_left (toBoolRing {0}) hrel
    rw [symmDiffSupersetRel_iff, add_zero, BooleanRing.add_self, ofBoolRing_zero,
      Set.bot_eq_empty, ofBoolRing_toBoolRing] at hleft
    have hmem : (0 : ℕ) ∈ (∅ : Set ℕ) := hleft (by simp)
    exact hmem
  · intro hP5
    have h0 : (0 : AsBoolRing (Set ℕ)) =
        (List.ofFn fun _ : Fin 1 ↦ 2 • toBoolRing ({0, 1} : Set ℕ)).sum := by
      rw [List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil, add_zero,
        two_nsmul, BooleanRing.add_self]
    have hrel : symmDiffSupersetRel 0
        (List.ofFn fun _ : Fin 1 ↦ 2 • toBoolRing ({0, 1} : Set ℕ)).sum := by
      rw [← h0, symmDiffSupersetRel_iff]
    obtain ⟨_, hl⟩ := hP5 0 (fun _ ↦ 2) (fun _ ↦ toBoolRing {0, 1})
      (fun _ ↦ by norm_num) (fun _ ↦ rfl) hrel
    rw [symmDiffSupersetRel_iff, ofBoolRing_toBoolRing, ofBoolRing_zero, Set.bot_eq_empty] at hl
    have hmem : (0 : ℕ) ∈ (∅ : Set ℕ) := hl (by simp)
    exact hmem

/-- Anti-diagonal line `{(x, y) | y = -x}` in `Fin 2 → ℝ`. -/
def remCor1A : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | x 1 = -x 0}

/-- Valid infinite-set counterexample on `Fin 2 → ℝ` with `(· ≥ ·)`: `remCor1A` is infinite,
nonempty, and stable, `(P2)`–`(P5)` hold for `{![-1, 1]}`, `![-1, 1] ≠ 0`, `remCor1A + {![-1, 1]}
= remCor1A`, and `efficientSet (· ≥ ·) (remCor1A + {![-1, 1]}) = efficientSet (· ≥ ·) remCor1A`. -/
theorem rem_cor1_repaired :
    remCor1A.Infinite ∧
    remCor1A.Nonempty ∧
    IsStable (· ≥ ·) remCor1A ∧
    (∀ x y : Fin 2 → ℝ, x ≥ y → y ≥ x → x = y) ∧
    IsIsotone (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) ∧
    IsPropP4 (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) {![-1, 1]} ∧
    IsPropP5 (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) {![-1, 1]} ∧
    (![-1, 1] : Fin 2 → ℝ) ≠ 0 ∧
    remCor1A + ({![-1, 1]} : Set (Fin 2 → ℝ)) = remCor1A ∧
    efficientSet (· ≥ ·) (remCor1A + ({![-1, 1]} : Set (Fin 2 → ℝ))) =
      efficientSet (· ≥ ·) remCor1A := by
  have hinf : remCor1A.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ![(n : ℝ), -(n : ℝ)])
      (fun m n h ↦ ?_) (fun n ↦ ?_)
    · have h0 : (m : ℝ) = (n : ℝ) := congrFun h 0
      exact Nat.cast_injective h0
    · change -(n : ℝ) = -(n : ℝ)
      rfl
  have hne : remCor1A.Nonempty := ⟨0, by change (0 : ℝ) = -(0 : ℝ); ring⟩
  have hstab : IsStable (· ≥ ·) remCor1A := by
    rw [isStable_iff_imp]
    intro x hx y hy hyx
    rw [fin2_ge_iff'] at hyx ⊢
    have hx1 : x 1 = -x 0 := hx
    have hy1 : y 1 = -y 0 := hy
    refine ⟨by linarith, by linarith⟩
  have hP4 : IsPropP4 (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) {![-1, 1]} :=
    fin2_isPropP4_of_coord0_le_neg_one fun b hb ↦ by
      rw [Set.mem_singleton_iff] at hb
      subst hb
      norm_num
  have hP5 : IsPropP5 (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) {![-1, 1]} :=
    fin2_isPropP5_of_zero_or_one_le fun b hb ↦ by
      rw [Set.mem_singleton_iff] at hb
      subst hb
      exact Or.inr le_rfl
  have hadd : remCor1A + ({![-1, 1]} : Set (Fin 2 → ℝ)) = remCor1A := by
    ext z
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rw [Set.mem_singleton_iff] at hb
      subst hb
      have ha1 : a 1 = -a 0 := ha
      change (a + (![-1, 1] : Fin 2 → ℝ)) 1 = -(a + (![-1, 1] : Fin 2 → ℝ)) 0
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ha1]
      ring
    · intro hz
      refine ⟨z + ![1, -1], ?_, ![-1, 1], rfl, ?_⟩
      · have hz1 : z 1 = -z 0 := hz
        change (z + (![1, -1] : Fin 2 → ℝ)) 1 = -(z + (![1, -1] : Fin 2 → ℝ)) 0
        simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hz1]
        ring
      · rw [fin2_ext_iff']
        simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨by ring, by ring⟩
  refine ⟨hinf, hne, hstab, fun _ _ h1 h2 ↦ le_antisymm h2 h1, isIsotone_ge,
    hP4, hP5, ?_, hadd, ?_⟩
  · intro h0
    have h0' : (![-1, 1] : Fin 2 → ℝ) 0 = (0 : Fin 2 → ℝ) 0 := congrFun h0 0
    norm_num at h0'
  · rw [hadd]

end Remark3

/-! ### Non-abelian counterexample on the discrete Heisenberg group -/

section HeisenbergCounterexample

/-- Bi-invariant partial order on `Additive (TauCeti.HeisenbergGroup ℤ)` defined via the positive
cone `(0 < d.x ∧ 0 < d.y) ∨ (d.x = 0 ∧ d.y = 0 ∧ 0 ≤ d.z)` for `d = (u + (-v)).toMul`. -/
def heisOrder (u v : Additive (TauCeti.HeisenbergGroup ℤ)) : Prop :=
  let d := (u + (-v)).toMul
  (0 < d.x ∧ 0 < d.y) ∨ (d.x = 0 ∧ d.y = 0 ∧ 0 ≤ d.z)

/-- Definitional equality for `heisOrder`. -/
theorem heisOrder_def (u v : Additive (TauCeti.HeisenbergGroup ℤ)) :
    heisOrder u v = (let d := (u + (-v)).toMul
      (0 < d.x ∧ 0 < d.y) ∨ (d.x = 0 ∧ d.y = 0 ∧ 0 ≤ d.z)) := rfl

/-- Characterization of `heisOrder`. -/
@[simp, grind =]
lemma heisOrder_iff {u v : Additive (TauCeti.HeisenbergGroup ℤ)} :
    heisOrder u v ↔
      ((0 < (u + (-v)).toMul.x ∧ 0 < (u + (-v)).toMul.y) ∨
        ((u + (-v)).toMul.x = 0 ∧ (u + (-v)).toMul.y = 0 ∧
          0 ≤ (u + (-v)).toMul.z)) := Iff.rfl

private lemma heisOrder_refl (u : Additive (TauCeti.HeisenbergGroup ℤ)) : heisOrder u u := by
  rw [heisOrder_iff, add_neg_cancel]
  simp

private lemma heisOrder_trans (u v w : Additive (TauCeti.HeisenbergGroup ℤ))
    (huv : heisOrder u v) (hvw : heisOrder v w) : heisOrder u w := by
  simp only [heisOrder_iff] at huv hvw ⊢
  have hsum : u + (-w) = (u + (-v)) + (v + (-w)) := by rw [add_assoc, neg_add_cancel_left]
  rw [hsum]
  generalize u + (-v) = d₁ at huv
  generalize v + (-w) = d₂ at hvw
  simp only [toMul_add, TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
    TauCeti.HeisenbergGroup.mul_z]
  rcases huv with ⟨hx1, hy1⟩ | ⟨hx1, hy1, hz1⟩ <;>
    rcases hvw with ⟨hx2, hy2⟩ | ⟨hx2, hy2, hz2⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega, by simp [hx1, hy2]; omega⟩

private lemma heisOrder_antisymm (u v : Additive (TauCeti.HeisenbergGroup ℤ))
    (huv : heisOrder u v) (hvu : heisOrder v u) : u = v := by
  simp only [heisOrder_iff] at huv hvu
  have hneg : v + (-u) = -(u + (-v)) := by rw [neg_add_rev, neg_neg]
  rw [hneg] at hvu
  have hd0 : u + (-v) = 0 := by
    generalize u + (-v) = d at huv hvu
    simp only [toMul_neg, TauCeti.HeisenbergGroup.inv_x, TauCeti.HeisenbergGroup.inv_y,
      TauCeti.HeisenbergGroup.inv_z] at hvu
    rcases huv with ⟨hx1, hy1⟩ | ⟨hx1, hy1, hz1⟩ <;>
      rcases hvu with ⟨hx2, hy2⟩ | ⟨hx2, hy2, hz2⟩
    · omega
    · omega
    · omega
    · simp only [hx1, hy1, mul_zero] at hz2
      apply Additive.toMul.injective
      ext <;> simp [hx1, hy1]; omega
  exact eq_of_add_neg_eq_zero hd0

private lemma heisOrder_isIsotone : IsIsotone heisOrder := by
  intro g g' z h
  refine ⟨?_, ?_⟩
  · simp only [heisOrder_iff] at h ⊢
    have hconj : (z + g) + (-(z + g')) = z + (g + (-g')) + (-z) := by
      rw [neg_add_rev]
      simp only [add_assoc]
    rw [hconj]
    generalize g + (-g') = d at h
    simp only [toMul_add, toMul_neg, TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
      TauCeti.HeisenbergGroup.mul_z, TauCeti.HeisenbergGroup.inv_x, TauCeti.HeisenbergGroup.inv_y,
      TauCeti.HeisenbergGroup.inv_z] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨by ring_nf; omega, by ring_nf; omega⟩
    · exact Or.inr ⟨by omega, by omega, by simp [h1, h2]; omega⟩
  · simp only [heisOrder_iff] at h ⊢
    rwa [neg_add_rev, add_assoc, ← add_assoc z (-z) (-g'), add_neg_cancel, zero_add]

/-- On the non-abelian discrete Heisenberg group `Additive (TauCeti.HeisenbergGroup ℤ)` with
bi-invariant partial order `heisOrder`, the 2-step system `(S^2)` holds without cycles for
`a¹ = a² + b¹`, `a² = a³ + b²`, and `StrictPart heisOrder a¹ a³`, yet `a¹` cannot be written
as `a³ + p₁ • b¹ + p₂ • b²` for any `p₁ p₂ : ℕ`. -/
theorem prop3_nonabelian_counterexample :
    (∀ u, heisOrder u u) ∧
    (∀ u v w, heisOrder u v → heisOrder v w → heisOrder u w) ∧
    (∀ u v, heisOrder u v → heisOrder v u → u = v) ∧
    IsIsotone heisOrder ∧
    let b₁ : Additive (TauCeti.HeisenbergGroup ℤ) := Additive.ofMul ⟨2, -1, 0⟩
    let b₂ : Additive (TauCeti.HeisenbergGroup ℤ) := Additive.ofMul ⟨-1, 2, 0⟩
    let a₃ : Additive (TauCeti.HeisenbergGroup ℤ) := 0
    let a₂ : Additive (TauCeti.HeisenbergGroup ℤ) := a₃ + b₂
    let a₁ : Additive (TauCeti.HeisenbergGroup ℤ) := a₂ + b₁
    let j : Fin 2 → Fin 3 := ![1, 2]
    incomp heisOrder b₁ 0 ∧
    incomp heisOrder b₂ 0 ∧
    StrictPart heisOrder a₁ a₃ ∧
    a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
    ¬ HasCycleS2 (by decide : 2 ≤ 3) j ∧
    b₁ + b₂ = Additive.ofMul ⟨1, 1, 4⟩ ∧
    b₂ + b₁ = Additive.ofMul ⟨1, 1, 1⟩ ∧
    (∀ p₁ p₂ : ℕ, a₁ ≠ a₃ + p₁ • b₁ + p₂ • b₂) := by
  refine ⟨heisOrder_refl, heisOrder_trans, heisOrder_antisymm, heisOrder_isIsotone, ?_⟩
  dsimp only
  have ha2 : (0 + Additive.ofMul (⟨-1, 2, 0⟩ : TauCeti.HeisenbergGroup ℤ)) =
      Additive.ofMul ⟨-1, 2, 0⟩ := zero_add _
  have ha1 : (0 + Additive.ofMul (⟨-1, 2, 0⟩ : TauCeti.HeisenbergGroup ℤ) +
      Additive.ofMul ⟨2, -1, 0⟩) = Additive.ofMul ⟨1, 1, 1⟩ := by
    rw [ha2]
    apply Additive.toMul.injective
    ext <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [incomp_iff, heisOrder_iff]
  · simp [incomp_iff, heisOrder_iff]
  · rw [strictPart_iff, ha1]
    simp [heisOrder_iff]
  · intro h
    have hx := congrArg (fun u : Additive (TauCeti.HeisenbergGroup ℤ) ↦ u.toMul.x) h
    rw [ha1, ha2] at hx; simp at hx
  · intro h
    have hx := congrArg (fun u : Additive (TauCeti.HeisenbergGroup ℤ) ↦ u.toMul.x) h
    rw [ha1] at hx; simp at hx
  · intro h
    have hx := congrArg (fun u : Additive (TauCeti.HeisenbergGroup ℤ) ↦ u.toMul.x) h
    rw [ha2] at hx; simp at hx
  · rw [hasCycleS2_iff, hasCycleS1_iff]
    rintro ⟨r, l, hl⟩
    let next (t : Fin (r + 1)) : Fin (r + 1) :=
      ⟨(t.1 + 1) % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩
    have h0 := hl 0
    have hl0 : l 0 = 0 ∨ l 0 = 1 := by
      have hlt := (l 0).isLt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · exact Or.inl (Fin.ext (by omega))
      · exact Or.inr (Fin.ext h)
    rcases hl0 with h | h
    · rw [h] at h0
      have hl1 : l (next 0) = 1 := Fin.ext (congrArg Fin.val h0).symm
      have h1 := hl (next 0)
      rw [hl1] at h1
      have hv2 : (2 : ℕ) = (l (next (next 0))).1 := congrArg Fin.val h1
      have hlt := (l (next (next 0))).isLt
      omega
    · rw [h] at h0
      have hv2 : (2 : ℕ) = (l (next 0)).1 := congrArg Fin.val h0
      have hlt := (l (next 0)).isLt
      omega
  · apply Additive.toMul.injective; ext <;> simp
  · apply Additive.toMul.injective; ext <;> simp
  · intro p₁ p₂ heq
    rw [ha1, zero_add] at heq
    have hx := congrArg (fun u : Additive (TauCeti.HeisenbergGroup ℤ) ↦ u.toMul.x) heq
    have hy := congrArg (fun u : Additive (TauCeti.HeisenbergGroup ℤ) ↦ u.toMul.y) heq
    simp only [toMul_ofMul, toMul_add, toMul_nsmul, TauCeti.HeisenbergGroup.mul_x,
      TauCeti.HeisenbergGroup.mul_y, TauCeti.HeisenbergGroup.pow_eq, nsmul_eq_mul] at hx hy
    have hp1 : p₁ = 1 := by omega
    have hp2 : p₂ = 1 := by omega
    subst hp1 hp2
    have hz := congrArg (fun u : Additive (TauCeti.HeisenbergGroup ℤ) ↦ u.toMul.z) heq
    simp at hz

end HeisenbergCounterexample

/-! ### Infinite-set and finite-set examples for `0 ∈ B` with incomparable elements -/

section Remark5Example7Remark6

/-- Two-element shift set `{(0, 0), (-1, 1)}` in `Fin 2 → ℝ`. -/
def remThm7B : Set (Fin 2 → ℝ) :=
  {0, ![-1, 1]}

private lemma incomp_minus1_1_zero : incomp (· ≥ ·) (![-1, 1] : Fin 2 → ℝ) 0 :=
  ⟨fun h ↦ by have h0 := (fin2_ge_iff'.mp h).1; norm_num at h0,
   fun h ↦ by have h1 := (fin2_ge_iff'.mp h).2; norm_num at h1⟩

private lemma incomp_minus1_2_zero : incomp (· ≥ ·) (![-1, 2] : Fin 2 → ℝ) 0 :=
  ⟨fun h ↦ by have h0 := (fin2_ge_iff'.mp h).1; norm_num at h0,
   fun h ↦ by have h1 := (fin2_ge_iff'.mp h).2; norm_num at h1⟩

/-- On `Fin 2 → ℝ` with `(· ≥ ·)`, `ex2A` is infinite and stable, (P1), (P3), and (P5) hold for
`remThm7B = {0, ![-1, 1]}`, `incomp (· ≥ ·) ![-1, 1] 0`, `ex2A + remThm7B ≠ ex2A` (refuting the
claim `A + B = A`), yet `efficientSet (· ≥ ·) (ex2A + remThm7B) = efficientSet (· ≥ ·) ex2A`. -/
theorem rem_thm7 :
    ex2A.Infinite ∧
    IsStable (· ≥ ·) ex2A ∧
    (∀ x y z : Fin 2 → ℝ, x ≥ y → y ≥ z → x ≥ z) ∧
    IsIsotone (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) ∧
    IsPropP5 (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) remThm7B ∧
    incomp (· ≥ ·) (![-1, 1] : Fin 2 → ℝ) 0 ∧
    (![-1, 1] : Fin 2 → ℝ) ∈ ex2A + remThm7B ∧
    (![-1, 1] : Fin 2 → ℝ) ∉ ex2A ∧
    ex2A + remThm7B ≠ ex2A ∧
    efficientSet (· ≥ ·) (ex2A + remThm7B) = efficientSet (· ≥ ·) ex2A := by
  have hP5 : IsPropP5 (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) remThm7B :=
    fin2_isPropP5_of_zero_or_one_le fun b hb ↦ by
      simp only [remThm7B, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr le_rfl
  have hmem : (![-1, 1] : Fin 2 → ℝ) ∈ ex2A + remThm7B :=
    ⟨0, mem_ex2A_iff.mpr (by simp), ![-1, 1], by simp [remThm7B], zero_add _⟩
  have hnmem : (![-1, 1] : Fin 2 → ℝ) ∉ ex2A := by
    intro hm
    have h1 : (![-1, 1] : Fin 2 → ℝ) 1 = -2 * (![-1, 1] : Fin 2 → ℝ) 0 := mem_ex2A_iff.mp hm
    norm_num at h1
  have hsum : ex2A + remThm7B = ex2A ∪ {z | ∃ a ∈ ex2A, z = a + ![-1, 1]} := by
    have hB : remThm7B = ({0} : Set (Fin 2 → ℝ)) ∪ {![-1, 1]} := by
      ext x
      simp only [remThm7B, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    have hadd0 : ex2A + ({0} : Set (Fin 2 → ℝ)) = ex2A := by
      ext z; simp
    rw [hB, Set.add_union, hadd0, ex2A_add_shift_minus1_1]
  refine ⟨ex2A_infinite, ex2A_isStable, fun _ _ _ h1 h2 ↦ le_trans h2 h1, isIsotone_ge, hP5,
    incomp_minus1_1_zero, hmem, hnmem, fun heq ↦ hnmem (heq ▸ hmem), ?_⟩
  rw [hsum, ex2_efficientSet_union, ex2A_isStable]

/-- Stable two-point set `{(-1, 0), (0, -1)}` in `Fin 2 → ℝ`. -/
def ex7A : Set (Fin 2 → ℝ) :=
  {![-1, 0], ![0, -1]}

private lemma not_mem_efficientSet_witness {G : Type*} {R : G → G → Prop} {S T : Set G}
    {x : G} (hxS : x ∈ S) (hxT : x ∉ T) (heq : efficientSet R S = T) :
    ∃ g ∈ S, StrictPart R g x := by
  have hne : x ∉ efficientSet R S := by rw [heq]; exact hxT
  rw [mem_efficientSet_iff] at hne
  push Not at hne
  exact hne hxS

private lemma ex7A_isStable : IsStable (· ≥ ·) ex7A := by
  rw [isStable_iff_forall]
  rintro x hx y hy hstrict
  rw [fin2_strictPart_ge_iff'] at hstrict
  simp only [ex7A, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    (simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hstrict;
      first | exact (hstrict.2 hstrict.1).elim | linarith)

/-- On `Fin 2 → ℝ` with `(· ≥ ·)`, `ex7A = {![-1, 0], ![0, -1]}` is stable, (P1) and (P3) hold,
and for every `b` incomparable with `0`, `{0, b}` satisfies (P5), `ex7A + {0, b}` takes one of
three canonical shifted forms, and `efficientSet (· ≥ ·) (ex7A + {0, b}) ≠ efficientSet (· ≥ ·)
ex7A`. -/
theorem ex7 :
    IsStable (· ≥ ·) ex7A ∧
    (∀ x y z : Fin 2 → ℝ, x ≥ y → y ≥ z → x ≥ z) ∧
    IsIsotone (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) ∧
    ∀ b : Fin 2 → ℝ, incomp (· ≥ ·) b 0 →
      IsPropP5 (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) {0, b} ∧
      (ex7A + {0, b} = {![-1, 0], ![0, -1], b + ![-1, 0], b + ![0, -1]}) ∧
      (b + ![-1, 0] ≠ ![-1, 0] ∧ b + ![0, -1] ≠ ![0, -1]) ∧
      ((b + ![-1, 0] ∉ ex7A ∧ b + ![0, -1] ∉ ex7A ∧
          ex7A + {0, b} = {![-1, 0], ![0, -1], b + ![-1, 0], b + ![0, -1]}) ∨
        (b + ![-1, 0] = ![0, -1] ∧ b + ![0, -1] ∉ ex7A ∧
          ex7A + {0, b} = {![-1, 0], ![0, -1], b + ![0, -1]}) ∨
        (b + ![0, -1] = ![-1, 0] ∧ b + ![-1, 0] ∉ ex7A ∧
          ex7A + {0, b} = {![-1, 0], ![0, -1], b + ![-1, 0]})) ∧
      efficientSet (· ≥ ·) (ex7A + {0, b}) ≠ efficientSet (· ≥ ·) ex7A := by
  refine ⟨ex7A_isStable, fun _ _ _ h1 h2 ↦ le_trans h2 h1, isIsotone_ge, fun b hb ↦ ?_⟩
  have hbn0 : b ≠ 0 := hb.ne (R := (· ≥ ·)) fun _ ↦ le_rfl
  have hs1 : b + ![-1, 0] ≠ ![-1, 0] := fun h ↦
    hbn0 (add_right_cancel (b := (![-1, 0] : Fin 2 → ℝ)) (by simpa using h))
  have hs2 : b + ![0, -1] ≠ ![0, -1] := fun h ↦
    hbn0 (add_right_cancel (b := (![0, -1] : Fin 2 → ℝ)) (by simpa using h))
  have hsum : ex7A + {0, b} = {![-1, 0], ![0, -1], b + ![-1, 0], b + ![0, -1]} := by
    ext z
    simp only [Set.mem_add, ex7A, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, c, hc, rfl⟩
      rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
      · left; simp
      · right; right; left; rw [add_comm]
      · right; left; simp
      · right; right; right; rw [add_comm]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨![-1, 0], Or.inl rfl, 0, Or.inl rfl, add_zero _⟩
      · exact ⟨![0, -1], Or.inr rfl, 0, Or.inl rfl, add_zero _⟩
      · exact ⟨![-1, 0], Or.inl rfl, b, Or.inr rfl, add_comm _ _⟩
      · exact ⟨![0, -1], Or.inr rfl, b, Or.inr rfl, add_comm _ _⟩
  have hforms :
      (b + ![-1, 0] ∉ ex7A ∧ b + ![0, -1] ∉ ex7A ∧
          ex7A + {0, b} = {![-1, 0], ![0, -1], b + ![-1, 0], b + ![0, -1]}) ∨
      (b + ![-1, 0] = ![0, -1] ∧ b + ![0, -1] ∉ ex7A ∧
          ex7A + {0, b} = {![-1, 0], ![0, -1], b + ![0, -1]}) ∨
      (b + ![0, -1] = ![-1, 0] ∧ b + ![-1, 0] ∉ ex7A ∧
          ex7A + {0, b} = {![-1, 0], ![0, -1], b + ![-1, 0]}) := by
    by_cases h12 : b + ![-1, 0] = ![0, -1]
    · right; left
      have hbval : b = ![1, -1] := by
        rw [fin2_ext_iff']
        have h0 := congrFun h12 0
        have h1 := congrFun h12 1
        simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 ⊢
        exact ⟨by linarith, by linarith⟩
      have hn2 : b + ![0, -1] ∉ ex7A := by
        rw [hbval]
        simp only [ex7A, Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (h | h) <;> (have h0 := congrFun h 0; norm_num at h0)
      refine ⟨h12, hn2, ?_⟩
      rw [hsum]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h12]; tauto
    · by_cases h21 : b + ![0, -1] = ![-1, 0]
      · right; right
        have hn1 : b + ![-1, 0] ∉ ex7A := by
          simp only [ex7A, Set.mem_insert_iff, Set.mem_singleton_iff]
          rintro (h | h) <;> [exact hs1 h; exact h12 h]
        refine ⟨h21, hn1, ?_⟩
        rw [hsum]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h21]; tauto
      · left
        have hn1 : b + ![-1, 0] ∉ ex7A := by
          simp only [ex7A, Set.mem_insert_iff, Set.mem_singleton_iff]
          rintro (h | h) <;> [exact hs1 h; exact h12 h]
        have hn2 : b + ![0, -1] ∉ ex7A := by
          simp only [ex7A, Set.mem_insert_iff, Set.mem_singleton_iff]
          rintro (h | h) <;> [exact h21 h; exact hs2 h]
        exact ⟨hn1, hn2, hsum⟩
  refine ⟨fin2_isPropP5_pair_zero b, hsum, ⟨hs1, hs2⟩, hforms, ?_⟩
  intro heq
  rw [ex7A_isStable] at heq
  have hiso : IsIsotone (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) := isIsotone_ge
  have hincomp1 : incomp (· ≥ ·) (b + ![-1, 0]) ![-1, 0] := by
    simpa [zero_add] using hiso.incomp_add_right_iff ![-1, 0] b 0 |>.mpr hb
  have hincomp2 : incomp (· ≥ ·) (b + ![0, -1]) ![0, -1] := by
    simpa [zero_add] using hiso.incomp_add_right_iff ![0, -1] b 0 |>.mpr hb
  have hnot_dom_shift : ¬ StrictPart (· ≥ ·) (b + ![0, -1]) (b + ![-1, 0]) := by
    intro hst
    have hge : ![0, -1] ≥ (![-1, 0] : Fin 2 → ℝ) := hiso.cancel_left (z := b) hst.1
    rw [fin2_ge_iff'] at hge; norm_num at hge
  have hnot_dom_shift2 : ¬ StrictPart (· ≥ ·) (b + ![-1, 0]) (b + ![0, -1]) := by
    intro hst
    have hge : ![-1, 0] ≥ (![0, -1] : Fin 2 → ℝ) := hiso.cancel_left (z := b) hst.1
    rw [fin2_ge_iff'] at hge; norm_num at hge
  rcases hforms with ⟨hn1, hn2, hF1⟩ | ⟨h12, hn2, hF2⟩ | ⟨h21, hn1, hF3⟩
  · obtain ⟨g1, hg1, hst1⟩ := not_mem_efficientSet_witness (hF1 ▸ by simp) hn1 heq
    have hdom1 : StrictPart (· ≥ ·) ![0, -1] (b + ![-1, 0]) := by
      rw [hF1] at hg1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg1
      rcases hg1 with rfl | rfl | rfl | rfl
      · exact (hincomp1.not_strictPart_right hst1).elim
      · exact hst1
      · exact (strictPart_irrefl _ _ hst1).elim
      · exact (hnot_dom_shift hst1).elim
    obtain ⟨g2, hg2, hst2⟩ := not_mem_efficientSet_witness (hF1 ▸ by simp) hn2 heq
    have hdom2 : StrictPart (· ≥ ·) ![-1, 0] (b + ![0, -1]) := by
      rw [hF1] at hg2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg2
      rcases hg2 with rfl | rfl | rfl | rfl
      · exact hst2
      · exact (hincomp2.not_strictPart_right hst2).elim
      · exact (hnot_dom_shift2 hst2).elim
      · exact (strictPart_irrefl _ _ hst2).elim
    have hge1 := fin2_ge_iff'.mp hdom1.1
    have hge2 := fin2_ge_iff'.mp hdom2.1
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hge1 hge2
    have hb0ge : (0 : Fin 2 → ℝ) ≥ b := by
      rw [fin2_ge_iff']; simp only [Pi.zero_apply]; exact ⟨by linarith, by linarith⟩
    exact hb.2 hb0ge
  · obtain ⟨g2, hg2, hst2⟩ := not_mem_efficientSet_witness (hF2 ▸ by simp) hn2 heq
    rw [hF2] at hg2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg2
    rcases hg2 with rfl | rfl | rfl
    · have hge := fin2_ge_iff'.mp hst2.1
      have h12_0 := congrFun h12 0
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hge h12_0
      linarith
    · exact hincomp2.not_strictPart_right hst2
    · exact strictPart_irrefl _ _ hst2
  · obtain ⟨g1, hg1, hst1⟩ := not_mem_efficientSet_witness (hF3 ▸ by simp) hn1 heq
    rw [hF3] at hg1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg1
    rcases hg1 with rfl | rfl | rfl
    · exact hincomp1.not_strictPart_right hst1
    · have hge := fin2_ge_iff'.mp hst1.1
      have h21_1 := congrFun h21 1
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hge h21_1
      linarith
    · exact strictPart_irrefl _ _ hst1

/-- Three-element shift set `{(0, 0), (-1, 1), (-1, 2)}` in `Fin 2 → ℝ`. -/
def remThm8B : Set (Fin 2 → ℝ) :=
  {0, ![-1, 1], ![-1, 2]}

/-- On `Fin 2 → ℝ` with `(· ≥ ·)`, `ex2A` is infinite and stable, (P1), (P3), and (P5) hold for
`remThm8B`, both `![-1, 1]` and `![-1, 2]` are incomparable with `0`,
`ex2A + remThm8B = ex2A ∪ {z | ∃ a ∈ ex2A, z = a + ![-1, 1]}`, and
`efficientSet (· ≥ ·) (ex2A + remThm8B) = efficientSet (· ≥ ·) ex2A`. -/
theorem rem_thm8 :
    ex2A.Infinite ∧
    IsStable (· ≥ ·) ex2A ∧
    (∀ x y z : Fin 2 → ℝ, x ≥ y → y ≥ z → x ≥ z) ∧
    IsIsotone (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) ∧
    IsPropP5 (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) remThm8B ∧
    incomp (· ≥ ·) (![-1, 1] : Fin 2 → ℝ) 0 ∧
    incomp (· ≥ ·) (![-1, 2] : Fin 2 → ℝ) 0 ∧
    ex2A + remThm8B = ex2A ∪ {z | ∃ a ∈ ex2A, z = a + ![-1, 1]} ∧
    efficientSet (· ≥ ·) (ex2A + remThm8B) = efficientSet (· ≥ ·) ex2A := by
  have hP5 : IsPropP5 (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) remThm8B :=
    fin2_isPropP5_of_zero_or_one_le fun b hb ↦ by
      simp only [remThm8B, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr le_rfl
      · exact Or.inr (by norm_num)
  have hsum : ex2A + remThm8B = ex2A ∪ {z | ∃ a ∈ ex2A, z = a + ![-1, 1]} := by
    have hB : remThm8B = ({0} : Set (Fin 2 → ℝ)) ∪ ({![-1, 1]} ∪ {![-1, 2]}) := by
      ext x
      simp only [remThm8B, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    have hadd0 : ex2A + ({0} : Set (Fin 2 → ℝ)) = ex2A := by
      ext z; simp
    rw [hB, Set.add_union, Set.add_union, hadd0, ex2A_add_shift_minus1_2, ex2A_add_shift_minus1_1]
    ext z
    simp only [Set.mem_union]
    tauto
  refine ⟨ex2A_infinite, ex2A_isStable, fun _ _ _ h1 h2 ↦ le_trans h2 h1, isIsotone_ge, hP5,
    incomp_minus1_1_zero, incomp_minus1_2_zero, hsum, ?_⟩
  rw [hsum, ex2_efficientSet_union, ex2A_isStable]

/-- Infinite-set counterpart showing finiteness of `A` is essential for single- and multi-shift
incomparability failure: `ex1A` in `S₃` is finite, whereas `remCor1A` with `{![-1, 1]}` and
`ex2A` with `ex2B = {![-1, 2], ![-1, 1]}` on `Fin 2 → ℝ` satisfy all non-finiteness
hypotheses—including (P4) and incomparability with `0`—yet preserve the efficient set. -/
theorem rem_thm6 :
    ex1A.Finite ∧
    remCor1A.Infinite ∧
    IsPropP4 (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) {![-1, 1]} ∧
    incomp (· ≥ ·) (![-1, 1] : Fin 2 → ℝ) 0 ∧
    efficientSet (· ≥ ·) (remCor1A + ({![-1, 1]} : Set (Fin 2 → ℝ))) =
      efficientSet (· ≥ ·) remCor1A ∧
    ex2A.Infinite ∧
    IsPropP4 (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) ex2B ∧
    (∀ b ∈ ex2B, incomp (· ≥ ·) b 0) ∧
    efficientSet (· ≥ ·) (ex2A + ex2B) = efficientSet (· ≥ ·) ex2A := by
  have hex1fin : ex1A.Finite := ((Set.finite_singleton _).insert _).insert _
  have hP4ex2 : IsPropP4 (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) ex2B :=
    fin2_isPropP4_of_coord0_le_neg_one fun b hb ↦ by
      rcases mem_ex2B_iff.mp hb with rfl | rfl <;> norm_num
  have hIex2 : ∀ b ∈ ex2B, incomp (· ≥ ·) b 0 := by
    intro b hb
    rcases mem_ex2B_iff.mp hb with rfl | rfl
    · exact incomp_minus1_2_zero
    · exact incomp_minus1_1_zero
  obtain ⟨hinf1, _, _, _, _, hP41, _, _, _, heff1⟩ := rem_cor1_repaired
  obtain ⟨_, _, _, _, _, _, _, _, _, heff2, _⟩ := ex2
  exact ⟨hex1fin, hinf1, hP41, incomp_minus1_1_zero, heff1, ex2A_infinite, hP4ex2, hIex2, heff2⟩

end Remark5Example7Remark6

end Papers.arxiv_2412_16331
