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
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Illustrative Examples and Elimination Systems for Efficient Sum Sets

This module formalizes the Section 3 permutation, Euclidean, modular, and elimination examples
from Anas Mifrani, *Efficient points in a sum of sets of alternatives* (`arXiv:2412.16331`):

- Finite permutation-group example on `Additive (Equiv.Perm (Fin 3))` (`ex1FixRel`, `ex1A₀`,
  `ex1B`, `ex1_source_erratum`, `ex1SignRel`, `ex1A`, `ex1_repaired`).
- Unbounded linear-branch example on `Fin 2 → ℝ` (`ex2A`, `ex2B`, `ex2`), together with reusable
  `Fin 2 → ℝ` property helpers (`fin2_isPropP4_of_coord0_le_neg_one`,
  `fin2_isPropP5_of_zero_or_one_le`, `ex2_efficientSet_union`).
- Modular-arithmetic counterexample on `ZMod 5` showing (P4) and (P5) are essential when `A` is
  finite and `B` is a singleton (`rem_revision_1`).
- Small elimination examples over arbitrary additive groups `[AddGroup G]` (`ex4`, `ex5`, `ex6`).

## Main declarations

- `Papers.arxiv_2412_16331.fin2_isPropP5_of_zero_or_one_le`,
  `Papers.arxiv_2412_16331.fin2_isPropP4_of_coord0_le_neg_one`.
- `Papers.arxiv_2412_16331.ex1_source_erratum`, `Papers.arxiv_2412_16331.ex1_repaired`.
- `Papers.arxiv_2412_16331.ex2A`, `Papers.arxiv_2412_16331.ex2B`,
  `Papers.arxiv_2412_16331.ex2_efficientSet_union`, `Papers.arxiv_2412_16331.ex2`.
- `Papers.arxiv_2412_16331.rem_revision_1`.
- `Papers.arxiv_2412_16331.ex4`, `Papers.arxiv_2412_16331.ex5`,
  `Papers.arxiv_2412_16331.ex6`.

## Source correspondence

- `\label{ex1}` (`sn-article.tex`, lines 322–334): `ex1FixRel`, `ex1A₀`, `ex1B`,
  `ex1_source_erratum`, `ex1SignRel`, `ex1A`, `ex1_repaired`.
- `\label{ex2}` (`sn-article.tex`, lines 336–341): `ex2A`, `ex2B`, `ex2`.
- `\label{rem_revision_1}` (`sn-article.tex`, lines 394–400): `rem_revision_1`.
- `\label{ex4}`, `\label{ex6}` (`sn-article.tex`, lines 558–598): `ex4`, `ex5`,
  `ex6`.

## Formalization Notes

- `\label{ex1}` (`sn-article.tex`, lines 322–334): the fixed-point count relation `ex1FixRel` on
  $S_3$ fails isotonicity (P3), and for `ex1A₀ = {(12), (13)}` and `ex1B = {(123)}` both
  `ex1A₀ + ex1B ≠ ex1A₀` and `ex1B + ex1A₀ ≠ ex1A₀`, as well as
  `efficientSet ex1FixRel (ex1A₀ + ex1B) ≠ efficientSet ex1FixRel ex1A₀` and
  `efficientSet ex1FixRel (ex1B + ex1A₀) ≠ efficientSet ex1FixRel ex1A₀`
  (`ex1_source_erratum`). Using sign equality `ex1SignRel` and the full transposition set `ex1A`
  restores all claimed properties (`ex1_repaired`).
-/

@[expose] public section

namespace Papers.arxiv_2412_16331

open Order
open scoped Pointwise

/-! ### Private helpers for the Euclidean plane `Fin 2 → ℝ` -/

private lemma fin2_refl_ge (x : Fin 2 → ℝ) : x ≥ x :=
  le_rfl

private lemma fin2_trans_ge (x y z : Fin 2 → ℝ) (hxy : x ≥ y) (hyz : y ≥ z) : x ≥ z :=
  le_trans hyz hxy

private lemma fin2_antisymm_ge (x y : Fin 2 → ℝ) (hxy : x ≥ y) (hyx : y ≥ x) : x = y :=
  le_antisymm hyx hxy

private lemma fin2_isIsotone_ge :
    IsIsotone (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) := by
  rw [isIsotone_iff]
  intro g g' z h
  change g' ≤ g at h
  change z + g' ≤ z + g ∧ g' + z ≤ g + z
  rw [Pi.le_def] at h ⊢
  exact ⟨fun i ↦ add_le_add_right (h i) (z i), fun i ↦ add_le_add_left (h i) (z i)⟩

private lemma fin2_ge_iff {x y : Fin 2 → ℝ} :
    x ≥ y ↔ y 0 ≤ x 0 ∧ y 1 ≤ x 1 := by
  change y ≤ x ↔ _
  rw [Pi.le_def, Fin.forall_fin_two]

private lemma fin2_strictPart_ge_iff {x y : Fin 2 → ℝ} :
    StrictPart (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) x y ↔
      (y 0 ≤ x 0 ∧ y 1 ≤ x 1) ∧ ¬ (x 0 ≤ y 0 ∧ x 1 ≤ y 1) := by
  rw [strictPart_iff, fin2_ge_iff, fin2_ge_iff]

private lemma fin2_ext_iff {x y : Fin 2 → ℝ} :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · intro ⟨h0, h1⟩
    ext i
    fin_cases i <;> assumption

private lemma fin2_sum_coord_ge_one {L : List (Fin 2 → ℝ)} (hne : L ≠ [])
    (h1 : ∀ x ∈ L, (1 : ℝ) ≤ x 1) : (1 : ℝ) ≤ L.sum 1 := by
  induction L with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
    have hx : (1 : ℝ) ≤ x 1 := h1 x List.mem_cons_self
    cases xs with
    | nil =>
      simpa using hx
    | cons y ys =>
      have hxs : (1 : ℝ) ≤ (y :: ys).sum 1 :=
        ih (by simp) fun z hz ↦ h1 z (List.mem_cons_of_mem x hz)
      have hadd : (x + (y :: ys).sum) 1 = x 1 + (y :: ys).sum 1 := rfl
      rw [List.sum_cons, hadd]
      linarith

/-- On `Fin 2 → ℝ` with `(· ≥ ·)`, property (P5) holds on any set `B` whose nonzero elements have
second coordinate at least `1`. -/
theorem fin2_isPropP5_of_zero_or_one_le {B : Set (Fin 2 → ℝ)}
    (hB : ∀ b ∈ B, b = 0 ∨ (1 : ℝ) ≤ b 1) :
    IsPropP5 (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) B := by
  rw [isPropP5_iff_list]
  intro L hne hmem hsum
  by_cases hzero : ∃ x ∈ L, x = 0
  · obtain ⟨x, hxL, rfl⟩ := hzero
    exact ⟨0, hxL, fin2_refl_ge 0⟩
  · push Not at hzero
    have h1 : ∀ x ∈ L, (1 : ℝ) ≤ x 1 := fun x hxL ↦
      (hB x (hmem x hxL)).resolve_left (hzero x hxL)
    have hge1 : (1 : ℝ) ≤ L.sum 1 := fin2_sum_coord_ge_one hne h1
    have hle0 : L.sum 1 ≤ 0 := (fin2_ge_iff.mp hsum).2
    linarith

private lemma fin2_sum_coord0_le_neg_one {L : List (Fin 2 → ℝ)} (hne : L ≠ [])
    (h0 : ∀ x ∈ L, x 0 ≤ (-1 : ℝ)) : L.sum 0 ≤ (-1 : ℝ) := by
  induction L with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
    have hx : x 0 ≤ -1 := h0 x List.mem_cons_self
    cases xs with
    | nil => simpa using hx
    | cons y ys =>
      have hxs : (y :: ys).sum 0 ≤ -1 :=
        ih (by simp) fun z hz ↦ h0 z (List.mem_cons_of_mem x hz)
      have hadd : (x + (y :: ys).sum) 0 = x 0 + (y :: ys).sum 0 := rfl
      rw [List.sum_cons, hadd]
      linarith

/-- On `Fin 2 → ℝ` with `(· ≥ ·)`, property (P4) holds on any set `B` whose elements all have
first coordinate at most `-1`. -/
theorem fin2_isPropP4_of_coord0_le_neg_one {B : Set (Fin 2 → ℝ)}
    (hB : ∀ b ∈ B, b 0 ≤ (-1 : ℝ)) :
    IsPropP4 (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) B := by
  rw [isPropP4_iff_list]
  intro L hne hmem hsum
  have hle : L.sum 0 ≤ -1 := fin2_sum_coord0_le_neg_one hne fun x hx ↦ hB x (hmem x hx)
  have hge0 : (0 : ℝ) ≤ L.sum 0 := (fin2_ge_iff.mp hsum).1
  linarith

/-! ### Finite permutation-group example on `S₃` -/

section Example1

/-- Fixed-point count preorder on `Additive (Equiv.Perm (Fin 3))`: `π` is at least as good as
`σ` when `π` has at least as many fixed points as `σ`. -/
def ex1FixRel (π σ : Additive (Equiv.Perm (Fin 3))) : Prop :=
  Fintype.card {x : Fin 3 // π.toMul x = x} ≥ Fintype.card {x : Fin 3 // σ.toMul x = x}

/-- Definitional equality for `ex1FixRel`. -/
theorem ex1FixRel_def (π σ : Additive (Equiv.Perm (Fin 3))) :
    ex1FixRel π σ =
      (Fintype.card {x : Fin 3 // π.toMul x = x} ≥
        Fintype.card {x : Fin 3 // σ.toMul x = x}) := rfl

/-- Characterization of `ex1FixRel`. -/
@[simp, grind =]
lemma ex1FixRel_iff {π σ : Additive (Equiv.Perm (Fin 3))} :
    ex1FixRel π σ ↔
      Fintype.card {x : Fin 3 // π.toMul x = x} ≥
        Fintype.card {x : Fin 3 // σ.toMul x = x} := Iff.rfl

/-- Two-transposition subset `{(0 1), (0 2)}` of `Additive (Equiv.Perm (Fin 3))`. -/
def ex1A₀ : Set (Additive (Equiv.Perm (Fin 3))) :=
  {Additive.ofMul (Equiv.swap 0 1), Additive.ofMul (Equiv.swap 0 2)}

/-- Singleton 3-cycle subset `{(0 1 2)}` of `Additive (Equiv.Perm (Fin 3))`. -/
def ex1B : Set (Additive (Equiv.Perm (Fin 3))) :=
  {Additive.ofMul (Equiv.swap 0 1 * Equiv.swap 1 2)}

private lemma perm_swap01_mul_cycle :
    Equiv.swap (0 : Fin 3) 1 * (Equiv.swap 0 1 * Equiv.swap 1 2) = Equiv.swap 1 2 := by
  ext x
  fin_cases x <;> decide

private lemma perm_swap02_mul_cycle :
    Equiv.swap (0 : Fin 3) 2 * (Equiv.swap 0 1 * Equiv.swap 1 2) = Equiv.swap 0 1 := by
  ext x
  fin_cases x <;> decide

private lemma perm_swap12_mul_cycle :
    Equiv.swap (1 : Fin 3) 2 * (Equiv.swap 0 1 * Equiv.swap 1 2) = Equiv.swap 0 2 := by
  ext x
  fin_cases x <;> decide

private lemma perm_cycle_mul_swap02 :
    (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) * Equiv.swap 0 2 = Equiv.swap 1 2 := by
  ext x
  fin_cases x <;> decide

private lemma perm_cycle_mul_swap01 :
    (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) * Equiv.swap 0 1 = Equiv.swap 0 2 := by
  ext x
  fin_cases x <;> decide

private lemma perm_cycle_mul_swap12 :
    (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) * Equiv.swap 1 2 = Equiv.swap 0 1 := by
  ext x
  fin_cases x <;> decide

private lemma perm_swap12_not_mem_ex1A₀ :
    Additive.ofMul (Equiv.swap (1 : Fin 3) 2) ∉ ex1A₀ := by
  simp only [ex1A₀, Set.mem_insert_iff, Set.mem_singleton_iff,
    Additive.ofMul.injective.eq_iff]
  rintro (h | h)
  · have h0 : Equiv.swap (1 : Fin 3) 2 0 = Equiv.swap (0 : Fin 3) 1 0 :=
      congrFun (congrArg DFunLike.coe h) 0
    revert h0; decide
  · have h0 : Equiv.swap (1 : Fin 3) 2 0 = Equiv.swap (0 : Fin 3) 2 0 :=
      congrFun (congrArg DFunLike.coe h) 0
    revert h0; decide

private lemma card_fix_id :
    Fintype.card {x : Fin 3 // (1 : Equiv.Perm (Fin 3)) x = x} = 3 := by
  rw [Fintype.card_subtype]
  decide

private lemma card_fix_swap01 :
    Fintype.card {x : Fin 3 // Equiv.swap (0 : Fin 3) 1 x = x} = 1 := by
  rw [Fintype.card_subtype]
  decide

private lemma card_fix_swap12 :
    Fintype.card {x : Fin 3 // Equiv.swap (1 : Fin 3) 2 x = x} = 1 := by
  rw [Fintype.card_subtype]
  decide

private lemma card_fix_swap02 :
    Fintype.card {x : Fin 3 // Equiv.swap (0 : Fin 3) 2 x = x} = 1 := by
  rw [Fintype.card_subtype]
  decide

/-- On `Additive (Equiv.Perm (Fin 3))`, the fixed-point count relation `ex1FixRel` fails
isotonicity (P3), and for `ex1A₀` and `ex1B` we have `ex1A₀ + ex1B ≠ ex1A₀`,
`ex1B + ex1A₀ ≠ ex1A₀`,
`efficientSet ex1FixRel (ex1A₀ + ex1B) ≠ efficientSet ex1FixRel ex1A₀`, and
`efficientSet ex1FixRel (ex1B + ex1A₀) ≠ efficientSet ex1FixRel ex1A₀`. -/
theorem ex1_source_erratum :
    ¬ IsIsotone ex1FixRel ∧
    ex1A₀ + ex1B ≠ ex1A₀ ∧
    ex1B + ex1A₀ ≠ ex1A₀ ∧
    efficientSet ex1FixRel (ex1A₀ + ex1B) ≠ efficientSet ex1FixRel ex1A₀ ∧
    efficientSet ex1FixRel (ex1B + ex1A₀) ≠ efficientSet ex1FixRel ex1A₀ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hIso
    have hrel : ex1FixRel 0 (Additive.ofMul (Equiv.swap 0 1)) := by
      rw [ex1FixRel_iff, toMul_zero, toMul_ofMul, card_fix_id, card_fix_swap01]
      omega
    have hleft := hIso.add_left (Additive.ofMul (Equiv.swap 0 1)) hrel
    simp only [ex1FixRel_iff, add_zero, toMul_add, toMul_ofMul, Equiv.swap_mul_self,
      card_fix_id, card_fix_swap01] at hleft
    omega
  · intro heq
    have hmem : Additive.ofMul (Equiv.swap (1 : Fin 3) 2) ∈ ex1A₀ + ex1B := by
      refine ⟨Additive.ofMul (Equiv.swap 0 1), by simp [ex1A₀],
        Additive.ofMul (Equiv.swap 0 1 * Equiv.swap 1 2), rfl, ?_⟩
      dsimp only
      rw [← ofMul_mul, perm_swap01_mul_cycle]
    rw [heq] at hmem
    exact perm_swap12_not_mem_ex1A₀ hmem
  · intro heq
    have hmem : Additive.ofMul (Equiv.swap (1 : Fin 3) 2) ∈ ex1B + ex1A₀ := by
      refine ⟨Additive.ofMul (Equiv.swap 0 1 * Equiv.swap 1 2), rfl,
        Additive.ofMul (Equiv.swap 0 2), by simp [ex1A₀], ?_⟩
      dsimp only
      rw [← ofMul_mul, perm_cycle_mul_swap02]
    rw [heq] at hmem
    exact perm_swap12_not_mem_ex1A₀ hmem
  · intro heq
    have hmem_sum : Additive.ofMul (Equiv.swap (1 : Fin 3) 2) ∈ ex1A₀ + ex1B := by
      refine ⟨Additive.ofMul (Equiv.swap 0 1), by simp [ex1A₀],
        Additive.ofMul (Equiv.swap 0 1 * Equiv.swap 1 2), rfl, ?_⟩
      dsimp only
      rw [← ofMul_mul, perm_swap01_mul_cycle]
    have heff : Additive.ofMul (Equiv.swap (1 : Fin 3) 2) ∈
        efficientSet ex1FixRel (ex1A₀ + ex1B) := by
      rw [mem_efficientSet_iff]
      refine ⟨hmem_sum, fun g' hg' hstrict ↦ ?_⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := hg'
      simp only [ex1B, Set.mem_singleton_iff] at hb
      subst hb
      simp only [ex1A₀, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rw [strictPart_iff, ex1FixRel_iff, ex1FixRel_iff] at hstrict
      rcases ha with rfl | rfl
      · simp only [← ofMul_mul, perm_swap01_mul_cycle, toMul_ofMul, card_fix_swap12] at hstrict
        exact hstrict.2 le_rfl
      · simp only [← ofMul_mul, perm_swap02_mul_cycle, toMul_ofMul, card_fix_swap01,
          card_fix_swap12] at hstrict
        exact hstrict.2 le_rfl
    rw [heq] at heff
    exact perm_swap12_not_mem_ex1A₀ (efficientSet_subset ex1FixRel ex1A₀ heff)
  · intro heq
    have hmem_sum : Additive.ofMul (Equiv.swap (1 : Fin 3) 2) ∈ ex1B + ex1A₀ := by
      refine ⟨Additive.ofMul (Equiv.swap 0 1 * Equiv.swap 1 2), rfl,
        Additive.ofMul (Equiv.swap 0 2), by simp [ex1A₀], ?_⟩
      dsimp only
      rw [← ofMul_mul, perm_cycle_mul_swap02]
    have heff : Additive.ofMul (Equiv.swap (1 : Fin 3) 2) ∈
        efficientSet ex1FixRel (ex1B + ex1A₀) := by
      rw [mem_efficientSet_iff]
      refine ⟨hmem_sum, fun g' hg' hstrict ↦ ?_⟩
      obtain ⟨b, hb, a, ha, rfl⟩ := hg'
      simp only [ex1B, Set.mem_singleton_iff] at hb
      subst hb
      simp only [ex1A₀, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rw [strictPart_iff, ex1FixRel_iff, ex1FixRel_iff] at hstrict
      rcases ha with rfl | rfl
      · simp only [← ofMul_mul, perm_cycle_mul_swap01, toMul_ofMul, card_fix_swap02,
          card_fix_swap12] at hstrict
        exact hstrict.2 le_rfl
      · simp only [← ofMul_mul, perm_cycle_mul_swap02, toMul_ofMul, card_fix_swap12] at hstrict
        exact hstrict.2 le_rfl
    rw [heq] at heff
    exact perm_swap12_not_mem_ex1A₀ (efficientSet_subset ex1FixRel ex1A₀ heff)

/-- Sign-equivalence relation on `Additive (Equiv.Perm (Fin 3))`: `π` and `σ` are related when
they have the same permutation sign. -/
def ex1SignRel (π σ : Additive (Equiv.Perm (Fin 3))) : Prop :=
  Equiv.Perm.sign π.toMul = Equiv.Perm.sign σ.toMul

/-- Definitional equality for `ex1SignRel`. -/
theorem ex1SignRel_def (π σ : Additive (Equiv.Perm (Fin 3))) :
    ex1SignRel π σ = (Equiv.Perm.sign π.toMul = Equiv.Perm.sign σ.toMul) := rfl

/-- Characterization of `ex1SignRel`. -/
@[simp, grind =]
lemma ex1SignRel_iff {π σ : Additive (Equiv.Perm (Fin 3))} :
    ex1SignRel π σ ↔ Equiv.Perm.sign π.toMul = Equiv.Perm.sign σ.toMul := Iff.rfl

/-- Full transposition set `{(0 1), (0 2), (1 2)}` in `Additive (Equiv.Perm (Fin 3))`. -/
def ex1A : Set (Additive (Equiv.Perm (Fin 3))) :=
  {Additive.ofMul (Equiv.swap 0 1), Additive.ofMul (Equiv.swap 0 2),
    Additive.ofMul (Equiv.swap 1 2)}

/-- Using `ex1SignRel` and the full transposition set `ex1A`, reflexivity, (P1), (P3), failure
of (P2), `0 ∉ ex1B`, `ex1A + ex1B = ex1A`, `ex1B + ex1A = ex1A`, and equality of efficient sets
all hold. -/
theorem ex1_repaired :
    (∀ π, ex1SignRel π π) ∧
    (∀ π σ τ, ex1SignRel π σ → ex1SignRel σ τ → ex1SignRel π τ) ∧
    IsIsotone ex1SignRel ∧
    ¬ (∀ π σ, ex1SignRel π σ → ex1SignRel σ π → π = σ) ∧
    (0 : Additive (Equiv.Perm (Fin 3))) ∉ ex1B ∧
    ex1A + ex1B = ex1A ∧
    ex1B + ex1A = ex1A ∧
    efficientSet ex1SignRel (ex1A + ex1B) = efficientSet ex1SignRel ex1A := by
  have haddR : ex1A + ex1B = ex1A := by
    ext g
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      simp only [ex1B, Set.mem_singleton_iff] at hb; subst hb
      simp only [ex1A, Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
      rcases ha with rfl | rfl | rfl
      · rw [← ofMul_mul, perm_swap01_mul_cycle]; exact Or.inr (Or.inr rfl)
      · rw [← ofMul_mul, perm_swap02_mul_cycle]; exact Or.inl rfl
      · rw [← ofMul_mul, perm_swap12_mul_cycle]; exact Or.inr (Or.inl rfl)
    · intro hg
      simp only [ex1A, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · refine ⟨Additive.ofMul (Equiv.swap 0 2), by simp [ex1A],
          Additive.ofMul (Equiv.swap 0 1 * Equiv.swap 1 2), rfl, ?_⟩
        dsimp only; rw [← ofMul_mul, perm_swap02_mul_cycle]
      · refine ⟨Additive.ofMul (Equiv.swap 1 2), by simp [ex1A],
          Additive.ofMul (Equiv.swap 0 1 * Equiv.swap 1 2), rfl, ?_⟩
        dsimp only; rw [← ofMul_mul, perm_swap12_mul_cycle]
      · refine ⟨Additive.ofMul (Equiv.swap 0 1), by simp [ex1A],
          Additive.ofMul (Equiv.swap 0 1 * Equiv.swap 1 2), rfl, ?_⟩
        dsimp only; rw [← ofMul_mul, perm_swap01_mul_cycle]
  refine ⟨fun _ ↦ rfl, fun _ _ _ h1 h2 ↦ h1.trans h2, ?_, ?_, ?_, haddR, ?_, ?_⟩
  · rw [isIsotone_iff]
    intro g g' z h
    rw [ex1SignRel_iff] at h
    refine ⟨?_, ?_⟩ <;>
    · rw [ex1SignRel_iff, toMul_add, toMul_add, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, h]
  · intro hAnti
    have hrel : ex1SignRel (Additive.ofMul (Equiv.swap 0 1))
        (Additive.ofMul (Equiv.swap 0 2)) := by
      rw [ex1SignRel_iff, toMul_ofMul, toMul_ofMul,
        Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)]
    have heq := hAnti _ _ hrel hrel.symm
    rw [Additive.ofMul.injective.eq_iff] at heq
    have h0 : Equiv.swap (0 : Fin 3) 1 0 = Equiv.swap (0 : Fin 3) 2 0 :=
      congrFun (congrArg DFunLike.coe heq) 0
    revert h0; decide
  · simp only [ex1B, Set.mem_singleton_iff]
    intro h0
    have hmul : (1 : Equiv.Perm (Fin 3)) = Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 :=
      congrArg Additive.toMul h0
    have hval : (1 : Equiv.Perm (Fin 3)) 0 =
        (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 0 :=
      congrFun (congrArg DFunLike.coe hmul) 0
    revert hval; decide
  · ext g
    constructor
    · rintro ⟨b, hb, a, ha, rfl⟩
      simp only [ex1B, Set.mem_singleton_iff] at hb; subst hb
      simp only [ex1A, Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
      rcases ha with rfl | rfl | rfl
      · rw [← ofMul_mul, perm_cycle_mul_swap01]; exact Or.inr (Or.inl rfl)
      · rw [← ofMul_mul, perm_cycle_mul_swap02]; exact Or.inr (Or.inr rfl)
      · rw [← ofMul_mul, perm_cycle_mul_swap12]; exact Or.inl rfl
    · intro hg
      simp only [ex1A, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · refine ⟨Additive.ofMul (Equiv.swap 0 1 * Equiv.swap 1 2), rfl,
          Additive.ofMul (Equiv.swap 1 2), by simp [ex1A], ?_⟩
        dsimp only; rw [← ofMul_mul, perm_cycle_mul_swap12]
      · refine ⟨Additive.ofMul (Equiv.swap 0 1 * Equiv.swap 1 2), rfl,
          Additive.ofMul (Equiv.swap 0 1), by simp [ex1A], ?_⟩
        dsimp only; rw [← ofMul_mul, perm_cycle_mul_swap01]
      · refine ⟨Additive.ofMul (Equiv.swap 0 1 * Equiv.swap 1 2), rfl,
          Additive.ofMul (Equiv.swap 0 2), by simp [ex1A], ?_⟩
        dsimp only; rw [← ofMul_mul, perm_cycle_mul_swap02]
  · rw [haddR]

end Example1

/-! ### Unbounded line example in `Fin 2 → ℝ` -/

section Example2

/-- Line `{(x, y) | y = -2x}` in `Fin 2 → ℝ`. -/
def ex2A : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | x 1 = -2 * x 0}

/-- Definitional equality for `ex2A`. -/
theorem ex2A_def : ex2A = {x : Fin 2 → ℝ | x 1 = -2 * x 0} := rfl

/-- Membership characterization for `ex2A`. -/
@[simp, grind =]
lemma mem_ex2A_iff {x : Fin 2 → ℝ} : x ∈ ex2A ↔ x 1 = -2 * x 0 := Iff.rfl

/-- Two-element shift set `{(-1, 2), (-1, 1)}` in `Fin 2 → ℝ`. -/
def ex2B : Set (Fin 2 → ℝ) :=
  {![-1, 2], ![-1, 1]}

/-- Definitional equality for `ex2B`. -/
theorem ex2B_def : ex2B = {![-1, 2], ![-1, 1]} := rfl

/-- Membership characterization for `ex2B`. -/
@[simp, grind =]
lemma mem_ex2B_iff {x : Fin 2 → ℝ} : x ∈ ex2B ↔ x = ![-1, 2] ∨ x = ![-1, 1] := Iff.rfl

/-- The line `ex2A` is infinite. -/
theorem ex2A_infinite : ex2A.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ![(n : ℝ), -2 * (n : ℝ)])
    (fun m n h ↦ ?_) (fun n ↦ ?_)
  · have h0 : (m : ℝ) = (n : ℝ) := congrFun h 0
    exact Nat.cast_injective h0
  · change (-2 * (n : ℝ)) = -2 * (n : ℝ)
    rfl

/-- The line `ex2A` is stable under the coordinatewise order `(· ≥ ·)`. -/
theorem ex2A_isStable : IsStable (· ≥ ·) ex2A := by
  rw [isStable_iff_imp]
  intro x hx y hy hyx
  rw [fin2_ge_iff] at hyx ⊢
  have hx1 : x 1 = -2 * x 0 := hx
  have hy1 : y 1 = -2 * y 0 := hy
  refine ⟨by linarith, by linarith⟩

/-- Translating `ex2A` by `{![-1, 2]}` leaves `ex2A` invariant. -/
theorem ex2A_add_shift_minus1_2 :
    ex2A + ({![-1, 2]} : Set (Fin 2 → ℝ)) = ex2A := by
  ext z
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [Set.mem_singleton_iff] at hb
    subst hb
    change (a + (![-1, 2] : Fin 2 → ℝ)) 1 = -2 * (a + (![-1, 2] : Fin 2 → ℝ)) 0
    have ha1 : a 1 = -2 * a 0 := ha
    have h0 : (a + (![-1, 2] : Fin 2 → ℝ)) 0 = a 0 + (-1 : ℝ) := rfl
    have h1 : (a + (![-1, 2] : Fin 2 → ℝ)) 1 = a 1 + (2 : ℝ) := rfl
    rw [h0, h1, ha1]
    ring
  · intro hz
    refine ⟨z + ![1, -2], ?_, ![-1, 2], rfl, ?_⟩
    · change (z + (![1, -2] : Fin 2 → ℝ)) 1 = -2 * (z + (![1, -2] : Fin 2 → ℝ)) 0
      have hz1 : z 1 = -2 * z 0 := hz
      have h0 : (z + (![1, -2] : Fin 2 → ℝ)) 0 = z 0 + (1 : ℝ) := rfl
      have h1 : (z + (![1, -2] : Fin 2 → ℝ)) 1 = z 1 + (-2 : ℝ) := rfl
      rw [h0, h1, hz1]
      ring
    · rw [fin2_ext_iff]
      have h0 : (z + (![1, -2] : Fin 2 → ℝ) + (![-1, 2] : Fin 2 → ℝ)) 0 =
          z 0 + (1 : ℝ) + (-1 : ℝ) := rfl
      have h1 : (z + (![1, -2] : Fin 2 → ℝ) + (![-1, 2] : Fin 2 → ℝ)) 1 =
          z 1 + (-2 : ℝ) + (2 : ℝ) := rfl
      exact ⟨by change (z + (![1, -2] : Fin 2 → ℝ) + (![-1, 2] : Fin 2 → ℝ)) 0 = z 0; linarith,
        by change (z + (![1, -2] : Fin 2 → ℝ) + (![-1, 2] : Fin 2 → ℝ)) 1 = z 1; linarith⟩

/-- Translating `ex2A` by `{![-1, 1]}` yields the shifted line
`{z | ∃ a ∈ ex2A, z = a + ![-1, 1]}`. -/
theorem ex2A_add_shift_minus1_1 :
    ex2A + ({![-1, 1]} : Set (Fin 2 → ℝ)) = {z | ∃ a ∈ ex2A, z = a + ![-1, 1]} := by
  ext z
  simp only [Set.mem_add, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, ha, by rw [← hab, hb]⟩,
    fun ⟨a, ha, hz⟩ ↦ ⟨a, ha, ![-1, 1], rfl, hz.symm⟩⟩

private lemma ex2_shifted_branch_disjoint :
    Disjoint ex2A {z | ∃ a ∈ ex2A, z = a + ![-1, 1]} := by
  rw [Set.disjoint_left]
  rintro z hz ⟨a, ha, rfl⟩
  have ha1 : a 1 = -2 * a 0 := ha
  have hz1 : (a + (![-1, 1] : Fin 2 → ℝ)) 1 = -2 * (a + (![-1, 1] : Fin 2 → ℝ)) 0 := hz
  have h0 : (a + (![-1, 1] : Fin 2 → ℝ)) 0 = a 0 + (-1 : ℝ) := rfl
  have h1 : (a + (![-1, 1] : Fin 2 → ℝ)) 1 = a 1 + (1 : ℝ) := rfl
  rw [h0, h1, ha1] at hz1
  linarith

private lemma ex2_shifted_branch_dominated :
    ∀ z ∈ {z | ∃ a ∈ ex2A, z = a + ![-1, 1]},
      ∃ z' ∈ ex2A, StrictPart (· ≥ ·) z' z := by
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨a + ![-1, 2], ?_, ?_⟩
  · change (a + (![-1, 2] : Fin 2 → ℝ)) 1 = -2 * (a + (![-1, 2] : Fin 2 → ℝ)) 0
    have ha1 : a 1 = -2 * a 0 := ha
    have h0 : (a + (![-1, 2] : Fin 2 → ℝ)) 0 = a 0 + (-1 : ℝ) := rfl
    have h1 : (a + (![-1, 2] : Fin 2 → ℝ)) 1 = a 1 + (2 : ℝ) := rfl
    rw [h0, h1, ha1]
    ring
  · rw [fin2_strictPart_ge_iff]
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · exact ⟨le_rfl, by linarith⟩
    · intro ⟨_, h1⟩
      linarith

/-- Adding the dominated shifted branch `{z | ∃ a ∈ ex2A, z = a + ![-1, 1]}` to `ex2A` leaves
its efficient set equal to `ex2A`. -/
theorem ex2_efficientSet_union :
    efficientSet (· ≥ ·) (ex2A ∪ {z | ∃ a ∈ ex2A, z = a + ![-1, 1]}) = ex2A := by
  ext w
  rw [mem_efficientSet_iff]
  constructor
  · intro ⟨hw_mem, hw_eff⟩
    rcases hw_mem with hwA | hwS
    · exact hwA
    · obtain ⟨z', hz'A, hstrict⟩ := ex2_shifted_branch_dominated w hwS
      exact (hw_eff z' (Or.inl hz'A) hstrict).elim
  · intro hwA
    refine ⟨Or.inl hwA, fun g' hg' hstrict ↦ ?_⟩
    rcases hg' with hg'A | hg'S
    · exact ((isStable_iff_forall.mp ex2A_isStable) w hwA g' hg'A) hstrict
    · obtain ⟨z', hz'A, hz'g'⟩ := ex2_shifted_branch_dominated g' hg'S
      have htrans := fin2_trans_ge z' g' w hz'g'.1 hstrict.1
      have hback := (isStable_iff_imp.mp ex2A_isStable) w hwA z' hz'A htrans
      have hgw : g' ≥ w := hstrict.1
      have hzg : z' ≥ g' := hz'g'.1
      have hwg' : w ≥ g' := fin2_trans_ge w z' g' hback hzg
      exact hstrict.2 hwg'

/-- On `Fin 2 → ℝ` with `(· ≥ ·)`, `ex2A` and `ex2B` satisfy (P1)–(P3) while violating both
conditions `0 ∈ ex2B` and `∀ b ∈ ex2B, 0 ≥ b`, yet `efficientSet (· ≥ ·) (ex2A + ex2B)` equals
`efficientSet (· ≥ ·) ex2A` (and both equal `ex2A`). -/
theorem ex2 :
    (∀ x : Fin 2 → ℝ, x ≥ x) ∧
    (∀ x y z : Fin 2 → ℝ, x ≥ y → y ≥ z → x ≥ z) ∧
    (∀ x y : Fin 2 → ℝ, x ≥ y → y ≥ x → x = y) ∧
    IsIsotone (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) ∧
    (0 : Fin 2 → ℝ) ∉ ex2B ∧
    (¬ ∀ b ∈ ex2B, (0 : Fin 2 → ℝ) ≥ b) ∧
    ex2A + ex2B = ex2A ∪ {z | ∃ a ∈ ex2A, z = a + ![-1, 1]} ∧
    Disjoint ex2A {z | ∃ a ∈ ex2A, z = a + ![-1, 1]} ∧
    (∀ z ∈ {z | ∃ a ∈ ex2A, z = a + ![-1, 1]},
      ∃ z' ∈ ex2A, StrictPart (· ≥ ·) z' z) ∧
    efficientSet (· ≥ ·) (ex2A + ex2B) = efficientSet (· ≥ ·) ex2A ∧
    efficientSet (· ≥ ·) ex2A = ex2A := by
  have hsum : ex2A + ex2B = ex2A ∪ {z | ∃ a ∈ ex2A, z = a + ![-1, 1]} := by
    have hB : ex2B = ({![-1, 2]} : Set (Fin 2 → ℝ)) ∪ {![-1, 1]} := by
      ext x
      simp only [ex2B, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    rw [hB, Set.add_union, ex2A_add_shift_minus1_2, ex2A_add_shift_minus1_1]
  refine ⟨fin2_refl_ge, fin2_trans_ge, fin2_antisymm_ge, fin2_isIsotone_ge, ?_, ?_, hsum,
    ex2_shifted_branch_disjoint, ex2_shifted_branch_dominated, ?_, ex2A_isStable⟩
  · simp only [ex2B, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h)
    · have h0 : (0 : Fin 2 → ℝ) 0 = (![-1, 2] : Fin 2 → ℝ) 0 := congrFun h 0
      norm_num at h0
    · have h0 : (0 : Fin 2 → ℝ) 0 = (![-1, 1] : Fin 2 → ℝ) 0 := congrFun h 0
      norm_num at h0
  · intro hall
    have hle := hall ![-1, 2] (by simp [ex2B])
    rw [fin2_ge_iff] at hle
    norm_num at hle
  · rw [hsum, ex2_efficientSet_union, ex2A_isStable]

end Example2

/-! ### Finite-set translation counterexample on `ZMod 5` -/

section Remark2

/-- On `ZMod 5` with equality `(· = ·)`, `A = Set.univ`, and `b = 1`, reflexivity and (P1)–(P3)
hold, `b ≠ 0`, and `A + {b} = A`, because both (P4) and (P5) fail for `{b}`. -/
theorem rem_revision_1 :
    (∀ x : ZMod 5, x = x) ∧
    (∀ x y z : ZMod 5, x = y → y = z → x = z) ∧
    (∀ x y : ZMod 5, x = y → y = x → x = y) ∧
    IsIsotone (· = · : ZMod 5 → ZMod 5 → Prop) ∧
    (1 : ZMod 5) ≠ 0 ∧
    (Set.univ : Set (ZMod 5)) + {(1 : ZMod 5)} = Set.univ ∧
    ¬ IsPropP4 (· = · : ZMod 5 → ZMod 5 → Prop) {(1 : ZMod 5)} ∧
    ¬ IsPropP5 (· = · : ZMod 5 → ZMod 5 → Prop) {(1 : ZMod 5)} := by
  refine ⟨fun _ ↦ rfl, fun _ _ _ ↦ Eq.trans, fun _ _ h _ ↦ h, ?_, by decide, ?_, ?_, ?_⟩
  · rw [isIsotone_iff]
    intro g g' z h
    subst h
    exact ⟨rfl, rfl⟩
  · ext x
    simp only [Set.mem_add, Set.mem_univ, Set.mem_singleton_iff, true_and, iff_true]
    exact ⟨x - 1, 1, rfl, sub_add_cancel x 1⟩
  · intro hP4
    have hsum : (List.ofFn fun _ : Fin 1 ↦ 5 • (1 : ZMod 5)).sum = 0 := by decide
    obtain ⟨_, hl⟩ := hP4 0 (fun _ ↦ 5) (fun _ ↦ (1 : ZMod 5))
      (fun _ ↦ by norm_num) (fun _ ↦ rfl) hsum
    exact absurd hl (by decide)
  · intro hP5
    have hsum : (0 : ZMod 5) = (List.ofFn fun _ : Fin 1 ↦ 5 • (1 : ZMod 5)).sum := by decide
    obtain ⟨_, hl⟩ := hP5 0 (fun _ ↦ 5) (fun _ ↦ (1 : ZMod 5))
      (fun _ ↦ by norm_num) (fun _ ↦ rfl) hsum
    exact absurd hl (by decide)

end Remark2

/-! ### Elimination examples over arbitrary additive groups -/

section EliminationExamples

private lemma strictPart_trans_of_trans {G : Type*} {R : G → G → Prop}
    (hTrans : ∀ x y z, R x y → R y z → R x z) {x y z : G}
    (hxy : StrictPart R x y) (hyz : StrictPart R y z) : StrictPart R x z :=
  ⟨hTrans x y z hxy.1 hyz.1, fun hzx ↦ hyz.2 (hTrans z x y hzx hxy.1)⟩

/-- First 5-variable elimination system over an arbitrary additive group `[AddGroup G]` under
(P1), (P3), and (P4) is inconsistent. -/
theorem ex4 {G : Type*} [AddGroup G] {R : G → G → Prop} {B : Set G}
    (hTrans : ∀ x y z, R x y → R y z → R x z) (hIso : IsIsotone R) (hP4 : IsPropP4 R B)
    {a₁ a₂ a₃ a₄ a₅ b : G} (hb : b ∈ B)
    (h12 : a₁ = a₂ + b) (h24 : a₂ = a₄ + b) (h35 : a₃ = a₅ + b)
    (h34 : StrictPart R a₃ a₄) (h15 : StrictPart R a₁ a₅)
    (hIncomp : incomp R b 0) : False := by
  have hIsoP : IsIsotone (StrictPart R) := isIsotone_strictPart hIso
  have h14b : a₁ = a₄ + 2 • b := by
    rw [h12, h24, add_assoc, two_nsmul]
  have h15' : StrictPart R (a₄ + 2 • b) a₅ := h14b ▸ h15
  have h15b : StrictPart R ((a₄ + 2 • b) + b) (a₅ + b) := hIsoP.add_right b h15'
  have h2b1 : a₄ + 2 • b + b = a₄ + 3 • b := by
    rw [add_assoc, ← succ_nsmul]
  rw [h2b1, ← h35] at h15b
  have h44 : StrictPart R (a₄ + 3 • b) a₄ := strictPart_trans_of_trans hTrans h15b h34
  rw [← add_zero a₄] at h44
  have h3b0 : StrictPart R (3 • b) 0 := hIsoP.cancel_left (by simpa [add_zero] using h44)
  have hb0 : StrictPart R b 0 :=
    (isPropP4_strictPart hTrans hIso hP4).toP4' 3 (by norm_num) b hb h3b0
  exact hIncomp.not_strictPart_left hb0

/-- Single-equation elimination over an arbitrary additive group `[AddGroup G]` under (P3)
is directly inconsistent. -/
theorem ex5 {G : Type*} [AddGroup G] {R : G → G → Prop}
    (hIso : IsIsotone R) {a₂ a₄ b : G}
    (h24 : a₂ = a₄ + b) (hP24 : StrictPart R a₂ a₄)
    (hIncomp : incomp R b 0) : False := by
  have hIsoP : IsIsotone (StrictPart R) := isIsotone_strictPart hIso
  rw [h24] at hP24
  have hb0 : StrictPart R b 0 := hIsoP.cancel_left (by simpa [add_zero] using hP24)
  exact hIncomp.not_strictPart_left hb0

/-- Three-cycle 6-variable elimination system over an arbitrary additive group `[AddGroup G]`
under (P1), (P3), and (P4) is inconsistent. -/
theorem ex6 {G : Type*} [AddGroup G] {R : G → G → Prop} {B : Set G}
    (hTrans : ∀ x y z, R x y → R y z → R x z) (hIso : IsIsotone R) (hP4 : IsPropP4 R B)
    {a₁ a₂ a₃ a₄ a₅ a₆ b : G} (hb : b ∈ B)
    (h14 : a₁ = a₄ + b) (h25 : a₂ = a₅ + b) (h36 : a₃ = a₆ + b)
    (h24 : StrictPart R a₂ a₄) (h35 : StrictPart R a₃ a₅)
    (h16 : StrictPart R a₁ a₆) (hIncomp : incomp R b 0) : False := by
  have hIsoP : IsIsotone (StrictPart R) := isIsotone_strictPart hIso
  have h24' : StrictPart R (a₅ + b) a₄ := h25 ▸ h24
  have h35' : StrictPart R (a₆ + b) a₅ := h36 ▸ h35
  have h16' : StrictPart R (a₄ + b) a₆ := h14 ▸ h16
  have h35b : StrictPart R (a₆ + 2 • b) (a₅ + b) := by
    simpa [add_assoc, two_nsmul] using hIsoP.add_right b h35'
  have h64 : StrictPart R (a₆ + 2 • b) a₄ := strictPart_trans_of_trans hTrans h35b h24'
  have h16b : StrictPart R (a₄ + 3 • b) (a₆ + 2 • b) := by
    have hstep := hIsoP.add_right (2 • b) h16'
    have h3eq : b + 2 • b = 3 • b := by rw [← succ_nsmul']
    simpa [add_assoc, h3eq] using hstep
  have h44 : StrictPart R (a₄ + 3 • b) a₄ := strictPart_trans_of_trans hTrans h16b h64
  have h3b0 : StrictPart R (3 • b) 0 := hIsoP.cancel_left (by simpa [add_zero] using h44)
  have hb0 : StrictPart R b 0 :=
    (isPropP4_strictPart hTrans hIso hP4).toP4' 3 (by norm_num) b hb h3b0
  exact hIncomp.not_strictPart_left hb0

end EliminationExamples

end Papers.arxiv_2412_16331
