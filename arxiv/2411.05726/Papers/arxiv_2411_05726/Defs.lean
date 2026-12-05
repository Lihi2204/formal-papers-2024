module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Testart, "Generating trees growing
   on the left for pattern-avoiding inversion sequences", arXiv:2411.05726,
   https://arxiv.org/abs/2411.05726, DOI: https://doi.org/10.46298/dmtcs.14716. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Inversion Sequences, Statistics, Patterns, and Avoidance

Foundational definitions and basic properties from Section 1 of Benjamin Testart, *Generating trees
growing on the left for pattern-avoiding inversion sequences* (`arXiv:2411.05726`, DMTCS 27:1,
2025):

1. **Inversion sequences and statistics (Section 1.1 and 1.3)**:
   Inversion sequences of size $n$ modeled directly on `Equiv.Perm.Subexceedant n`, values
   $\mathrm{Vals}(\sigma)$, minimum $\min(\sigma)$ ($\min(\varepsilon) = +\infty$), maximum
   $\max(\sigma)$ ($\max(\varepsilon) = -1$), zero-position set $\mathrm{Zeros}(\sigma)$, and
   saturated entries.
2. **Patterns and pattern avoidance (Section 1.1)**:
   Patterns as finite nonempty sequences of nonnegative integers whose set of values is an initial
   interval $[0, m]$, order-isomorphic occurrences via `IsOrderIsomorphic`, pattern avoidance,
   the $13$ patterns of length $3$, explicit index-triple characterizations for `201`, `210`,
   `010`, and `102`, and concrete witnesses from the source text.

## Main declarations

- `Papers.arxiv_2411_05726.InversionSeq`, `Papers.arxiv_2411_05726.TotalInversionSeq`,
  `Papers.arxiv_2411_05726.emptySeq`, `Papers.arxiv_2411_05726.ofTuple`,
  `Papers.arxiv_2411_05726.inversionSeqEquivSubtype`,
  `Papers.arxiv_2411_05726.card_inversionSeq`: inversion sequences $\mathcal{I}_n$, $\mathcal{I}$.
- `Papers.arxiv_2411_05726.isSaturated`, `Papers.arxiv_2411_05726.vals`,
  `Papers.arxiv_2411_05726.seqMin`, `Papers.arxiv_2411_05726.seqMax`,
  `Papers.arxiv_2411_05726.seqMaxInt`, `Papers.arxiv_2411_05726.zeros`: sequence statistics.
- `Papers.arxiv_2411_05726.IsPattern`, `Papers.arxiv_2411_05726.isPattern_iff_range_eq_Iic`,
  `Papers.arxiv_2411_05726.lt_length_of_isPattern`,
  `Papers.arxiv_2411_05726.add_two_le_length_of_isPattern_of_two_zeros`: patterns and
  entry bounds.
- `Papers.arxiv_2411_05726.HasOccurrence`, `Papers.arxiv_2411_05726.Avoids`,
  `Papers.arxiv_2411_05726.avoidsFinset`: occurrences and avoidance sets.

## Source correspondence

Corresponds to `main.tex` (Section 1):
- Section 1.1 (`\I_n`, `\I`, patterns, occurrences, avoidance, `010`/`102`/`022`/`123`,
  `(0,1,0,3,0,2,3)`): `InversionSeq`, `TotalInversionSeq`, `IsPattern`, `HasOccurrence`,
  `Avoids`, `avoidsFinset`, `not_isPattern_examples`, `example_seq_0103023`.
- Footnote 1 (saturated entries): `isSaturated`.
- Section 1.3 (`\Vals`, `\min`, `\max`, `\Zeros`): `vals`, `seqMin`, `seqMax`, `seqMaxInt`,
  `zeros`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_05726

open Finset

/-! ### 1. Inversion sequences and basic statistics -/

section InversionSequences

/-- An inversion sequence of size `n`, i.e., a sequence `σ = (σ_0, ..., σ_{n-1})` with
`0 ≤ σ_i ≤ i` for every `i < n`, modeled directly on `Equiv.Perm.Subexceedant n`. -/
abbrev InversionSeq (n : ℕ) := (i : Fin n) → Fin (i.val + 1)

/-- The disjoint union `∐_{n ≥ 0} I_n` of all inversion sequences. -/
abbrev TotalInversionSeq := Σ n : ℕ, InversionSeq n

/-- The unique empty inversion sequence `ε` of size `0`. -/
@[expose] def emptySeq : InversionSeq 0 := fun i ↦ Fin.elim0 i

/-- Every inversion sequence of size `0` equals `emptySeq`. -/
theorem eq_emptySeq (σ : InversionSeq 0) : σ = emptySeq := by
  ext i; exact Fin.elim0 i

/-- Constructs an `InversionSeq n` from a tuple `v : Fin n → ℕ` satisfying `v i ≤ i.val`. -/
@[expose] def ofTuple {n : ℕ} (v : Fin n → ℕ) (hv : ∀ i : Fin n, v i ≤ i.val) :
    InversionSeq n :=
  fun i ↦ ⟨v i, Nat.lt_succ_of_le (hv i)⟩

/-- Definitional unfolding of `ofTuple`. -/
theorem ofTuple_def {n : ℕ} (v : Fin n → ℕ) (hv : ∀ i : Fin n, v i ≤ i.val) :
    ofTuple v hv = fun i ↦ ⟨v i, Nat.lt_succ_of_le (hv i)⟩ := rfl

/-- Underlying natural-number value of `ofTuple v hv i`. -/
@[simp, grind =]
theorem val_ofTuple {n : ℕ} (v : Fin n → ℕ) (hv : ∀ i : Fin n, v i ≤ i.val) (i : Fin n) :
    (ofTuple v hv i).val = v i := rfl

/-- Canonical equivalence between `InversionSeq n` and
`{ σ : Fin n → ℕ // ∀ i : Fin n, σ i ≤ i.val }`. -/
def inversionSeqEquivSubtype (n : ℕ) :
    InversionSeq n ≃ { σ : Fin n → ℕ // ∀ i : Fin n, σ i ≤ i.val } where
  toFun σ := ⟨fun i ↦ (σ i).val, fun i ↦ Nat.lt_succ_iff.mp (σ i).isLt⟩
  invFun s := ofTuple s.1 s.2
  left_inv σ := by ext i; rfl
  right_inv s := by ext i; rfl

/-- Forward application of `inversionSeqEquivSubtype`. -/
@[simp]
theorem inversionSeqEquivSubtype_apply {n : ℕ} (σ : InversionSeq n) (i : Fin n) :
    (inversionSeqEquivSubtype n σ).1 i = (σ i).val := by rfl

/-- Inverse application of `inversionSeqEquivSubtype`. -/
@[simp]
theorem inversionSeqEquivSubtype_symm_apply {n : ℕ}
    (s : { σ : Fin n → ℕ // ∀ i : Fin n, σ i ≤ i.val }) :
    (inversionSeqEquivSubtype n).symm s = ofTuple s.1 s.2 := by rfl

/-- There are `n!` inversion sequences of size `n`. -/
theorem card_inversionSeq (n : ℕ) : Fintype.card (InversionSeq n) = n.factorial := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.factorial_succ, mul_comm]

/-- Upper bound `(σ i).val ≤ i.val` on every entry of an inversion sequence. -/
theorem val_le_coe {n : ℕ} (σ : InversionSeq n) (i : Fin n) : (σ i).val ≤ i.val :=
  Nat.lt_succ_iff.mp (σ i).isLt

/-- The first entry of any nonempty inversion sequence is `0`. -/
theorem val_zero_eq_zero {n : ℕ} (σ : InversionSeq (n + 1)) : (σ 0).val = 0 :=
  Nat.le_zero.mp (Nat.lt_succ_iff.mp (σ 0).isLt)

/-- An entry `σ_i` of an inversion sequence is saturated if `σ_i = i` (in `0`-based indexing). -/
def isSaturated {n : ℕ} (σ : InversionSeq n) (i : Fin n) : Prop :=
  (σ i).val = i.val

/-- Definitional characterization of `isSaturated`. -/
@[simp, grind =]
theorem isSaturated_iff {n : ℕ} (σ : InversionSeq n) (i : Fin n) :
    isSaturated σ i ↔ (σ i).val = i.val := by rfl

/-- The set of values `Vals(σ) = { σ_i : i < n }` of an inversion sequence `σ`. -/
@[expose] def vals {n : ℕ} (σ : InversionSeq n) : Finset ℕ :=
  Finset.univ.image (fun i : Fin n ↦ (σ i).val)

/-- Definitional unfolding of `vals`. -/
theorem vals_def {n : ℕ} (σ : InversionSeq n) :
    vals σ = Finset.univ.image (fun i : Fin n ↦ (σ i).val) := rfl

/-- Membership characterization of `vals σ`. -/
@[simp, grind =]
theorem mem_vals {n : ℕ} {σ : InversionSeq n} {x : ℕ} :
    x ∈ vals σ ↔ ∃ i : Fin n, (σ i).val = x := by
  simp [vals]

/-- The empty sequence has empty value set. -/
@[simp]
theorem vals_emptySeq : vals emptySeq = ∅ := by
  ext x; simp

/-- Every nonempty inversion sequence has `0 ∈ vals σ`. -/
theorem zero_mem_vals {n : ℕ} (σ : InversionSeq (n + 1)) : 0 ∈ vals σ :=
  mem_vals.mpr ⟨0, val_zero_eq_zero σ⟩

/-- The minimum value `min(σ)` in `WithTop ℕ`, taking the convention `min(ε) = ⊤` (`+∞`). -/
def seqMin {n : ℕ} (σ : InversionSeq n) : WithTop ℕ :=
  (vals σ).inf (fun x : ℕ ↦ (x : WithTop ℕ))

/-- Definitional unfolding of `seqMin`. -/
theorem seqMin_def {n : ℕ} (σ : InversionSeq n) :
    seqMin σ = (vals σ).inf (fun x : ℕ ↦ (x : WithTop ℕ)) := by rfl

/-- The minimum of the empty sequence is `⊤` (`+∞`). -/
@[simp]
theorem seqMin_emptySeq : seqMin emptySeq = ⊤ := by
  simp [seqMin]

/-- The maximum value `max(σ)` in `WithBot ℤ`, taking the convention `max(ε) = ⊥`. -/
def seqMax {n : ℕ} (σ : InversionSeq n) : WithBot ℤ :=
  (vals σ).sup (fun x : ℕ ↦ ((x : ℤ) : WithBot ℤ))

/-- Definitional unfolding of `seqMax`. -/
theorem seqMax_def {n : ℕ} (σ : InversionSeq n) :
    seqMax σ = (vals σ).sup (fun x : ℕ ↦ ((x : ℤ) : WithBot ℤ)) := by rfl

/-- The `WithBot ℤ`-valued maximum of the empty sequence is `⊥`. -/
@[simp]
theorem seqMax_emptySeq : seqMax emptySeq = ⊥ := by
  simp [seqMax]

/-- The integer-valued maximum `max(σ) ∈ ℤ`, with the convention `max(ε) = -1`. -/
def seqMaxInt {n : ℕ} (σ : InversionSeq n) : ℤ :=
  if h : (vals σ).Nonempty then ((vals σ).max' h : ℤ) else -1

/-- Definitional unfolding of `seqMaxInt`. -/
theorem seqMaxInt_def {n : ℕ} (σ : InversionSeq n) :
    seqMaxInt σ = if h : (vals σ).Nonempty then ((vals σ).max' h : ℤ) else -1 := by rfl

/-- The integer-valued maximum of the empty sequence is `-1`. -/
@[simp]
theorem seqMaxInt_emptySeq : seqMaxInt emptySeq = -1 := by
  simp [seqMaxInt]

/-- The finset `Zeros(σ) = { i : Fin n | σ_i = 0 }` of zero positions of `σ`. -/
@[expose] def zeros {n : ℕ} (σ : InversionSeq n) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ (σ i).val = 0)

/-- Definitional unfolding of `zeros`. -/
theorem zeros_def {n : ℕ} (σ : InversionSeq n) :
    zeros σ = Finset.univ.filter (fun i : Fin n ↦ (σ i).val = 0) := rfl

/-- Membership characterization of `zeros σ`. -/
@[simp, grind =]
theorem mem_zeros {n : ℕ} {σ : InversionSeq n} {i : Fin n} :
    i ∈ zeros σ ↔ (σ i).val = 0 := by
  simp [zeros]

/-- The empty sequence has no zeros. -/
@[simp]
theorem zeros_emptySeq : zeros emptySeq = ∅ := by
  ext i; exact Fin.elim0 i

/-- Index `0` belongs to `zeros σ` for every nonempty inversion sequence `σ`. -/
theorem zero_mem_zeros {n : ℕ} (σ : InversionSeq (n + 1)) : (0 : Fin (n + 1)) ∈ zeros σ := by
  simp [val_zero_eq_zero]

end InversionSequences

/-! ### 2. Patterns, occurrences, and avoidance -/

section Patterns

/-- A pattern of length `k` is a nonempty sequence `ρ : Fin k → ℕ` whose values form an interval
of nonnegative integers starting at `0`. -/
@[expose] def IsPattern {k : ℕ} (ρ : Fin k → ℕ) : Prop :=
  0 < k ∧ ∀ i : Fin k, ∀ y < ρ i, ∃ j : Fin k, ρ j = y

/-- Definitional characterization of `IsPattern`. -/
theorem isPattern_iff {k : ℕ} (ρ : Fin k → ℕ) :
    IsPattern ρ ↔ 0 < k ∧ ∀ i : Fin k, ∀ y < ρ i, ∃ j : Fin k, ρ j = y := Iff.rfl

instance instDecidableIsPattern {k : ℕ} (ρ : Fin k → ℕ) : Decidable (IsPattern ρ) := by
  refine decidable_of_iff (0 < k ∧ ∀ i : Fin k, ∀ y ∈ Finset.range (ρ i), ∃ j : Fin k, ρ j = y) ?_
  simp [IsPattern, Finset.mem_range]

/-- A sequence `ρ : Fin k → ℕ` is a pattern iff its range equals `Set.Iic m` for some `m : ℕ`. -/
theorem isPattern_iff_range_eq_Iic {k : ℕ} (ρ : Fin k → ℕ) :
    IsPattern ρ ↔ ∃ m : ℕ, Set.range ρ = Set.Iic m := by
  constructor
  · rintro ⟨hk, hdown⟩
    have hne : (Finset.univ.image ρ).Nonempty := by
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      exact Finset.Nonempty.image Finset.univ_nonempty ρ
    refine ⟨(Finset.univ.image ρ).max' hne, ?_⟩
    ext y
    simp only [Set.mem_range, Set.mem_Iic]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.le_max' (Finset.univ.image ρ) (ρ i)
        (Finset.mem_image_of_mem ρ (Finset.mem_univ i))
    · intro hy
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image ρ) hne)
      rcases eq_or_lt_of_le hy with rfl | hlt
      · exact ⟨i, hi⟩
      · exact hdown i y (hi.symm ▸ hlt)
  · rintro ⟨m, hm⟩
    have h0 : 0 ∈ Set.range ρ := hm ▸ Set.mem_Iic.mpr (Nat.zero_le m)
    obtain ⟨i0, _⟩ := h0
    refine ⟨i0.pos, fun i y hy ↦ ?_⟩
    have hi : ρ i ∈ Set.Iic m := hm ▸ ⟨i, rfl⟩
    have hy' : y ∈ Set.Iic m := le_trans (le_of_lt hy) hi
    exact Set.mem_range.mp (hm.symm ▸ hy')

/-- Every entry of a pattern of length `k` is strictly less than `k`. -/
theorem lt_length_of_isPattern {k : ℕ} {ρ : Fin k → ℕ} (hρ : IsPattern ρ) (i : Fin k) :
    ρ i < k := by
  have hsub : Finset.Iic (ρ i) ⊆ Finset.univ.image ρ := by
    intro y hy
    rw [Finset.mem_Iic] at hy
    rw [Finset.mem_image]
    rcases eq_or_lt_of_le hy with rfl | hlt
    · exact ⟨i, Finset.mem_univ i, rfl⟩
    · obtain ⟨j, hj⟩ := hρ.2 i y hlt
      exact ⟨j, Finset.mem_univ j, hj⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Iic] at hcard
  have himg : (Finset.univ.image ρ).card ≤ k :=
    le_trans Finset.card_image_le (by simp)
  omega

/-- If a pattern of length `k` contains at least two zeros, every entry `ρ i` satisfies
`ρ i + 2 ≤ k`. -/
theorem add_two_le_length_of_isPattern_of_two_zeros {k : ℕ} {ρ : Fin k → ℕ}
    (hρ : IsPattern ρ) (hz : 2 ≤ (Finset.univ.filter fun j : Fin k ↦ ρ j = 0).card)
    (i : Fin k) : ρ i + 2 ≤ k := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hz)
  rw [Finset.mem_filter] at ha hb
  have hsub : Finset.Iic (ρ i) ⊆ (Finset.univ.erase b).image ρ := by
    intro y hy
    rw [Finset.mem_Iic] at hy
    rw [Finset.mem_image]
    rcases eq_or_lt_of_le hy with rfl | hlt
    · by_cases hib : i = b
      · subst hib
        exact ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩, ha.2.trans hb.2.symm⟩
      · exact ⟨i, Finset.mem_erase.mpr ⟨hib, Finset.mem_univ i⟩, rfl⟩
    · obtain ⟨j, hj⟩ := hρ.2 i y hlt
      by_cases hjb : j = b
      · subst hjb
        exact ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩, ha.2.trans (hb.2.symm.trans hj)⟩
      · exact ⟨j, Finset.mem_erase.mpr ⟨hjb, Finset.mem_univ j⟩, hj⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Iic] at hcard
  have himg : ((Finset.univ.erase b).image ρ).card ≤ k - 1 := by
    refine le_trans Finset.card_image_le ?_
    simp
  have hk := hρ.1
  omega

/-- Pattern `000` of length `3`. -/
@[expose] def pat000 : Fin 3 → ℕ := ![0, 0, 0]
/-- Pattern `001` of length `3`. -/
@[expose] def pat001 : Fin 3 → ℕ := ![0, 0, 1]
/-- Pattern `010` of length `3`. -/
@[expose] def pat010 : Fin 3 → ℕ := ![0, 1, 0]
/-- Pattern `011` of length `3`. -/
@[expose] def pat011 : Fin 3 → ℕ := ![0, 1, 1]
/-- Pattern `012` of length `3`. -/
@[expose] def pat012 : Fin 3 → ℕ := ![0, 1, 2]
/-- Pattern `021` of length `3`. -/
@[expose] def pat021 : Fin 3 → ℕ := ![0, 2, 1]
/-- Pattern `100` of length `3`. -/
@[expose] def pat100 : Fin 3 → ℕ := ![1, 0, 0]
/-- Pattern `101` of length `3`. -/
@[expose] def pat101 : Fin 3 → ℕ := ![1, 0, 1]
/-- Pattern `102` of length `3`. -/
@[expose] def pat102 : Fin 3 → ℕ := ![1, 0, 2]
/-- Pattern `110` of length `3`. -/
@[expose] def pat110 : Fin 3 → ℕ := ![1, 1, 0]
/-- Pattern `120` of length `3`. -/
@[expose] def pat120 : Fin 3 → ℕ := ![1, 2, 0]
/-- Pattern `201` of length `3`. -/
@[expose] def pat201 : Fin 3 → ℕ := ![2, 0, 1]
/-- Pattern `210` of length `3`. -/
@[expose] def pat210 : Fin 3 → ℕ := ![2, 1, 0]

/-- `000` is a valid pattern. -/
theorem isPattern_pat000 : IsPattern pat000 := by decide
/-- `001` is a valid pattern. -/
theorem isPattern_pat001 : IsPattern pat001 := by decide
/-- `010` is a valid pattern. -/
theorem isPattern_pat010 : IsPattern pat010 := by decide
/-- `011` is a valid pattern. -/
theorem isPattern_pat011 : IsPattern pat011 := by decide
/-- `012` is a valid pattern. -/
theorem isPattern_pat012 : IsPattern pat012 := by decide
/-- `021` is a valid pattern. -/
theorem isPattern_pat021 : IsPattern pat021 := by decide
/-- `100` is a valid pattern. -/
theorem isPattern_pat100 : IsPattern pat100 := by decide
/-- `101` is a valid pattern. -/
theorem isPattern_pat101 : IsPattern pat101 := by decide
/-- `102` is a valid pattern. -/
theorem isPattern_pat102 : IsPattern pat102 := by decide
/-- `110` is a valid pattern. -/
theorem isPattern_pat110 : IsPattern pat110 := by decide
/-- `120` is a valid pattern. -/
theorem isPattern_pat120 : IsPattern pat120 := by decide
/-- `201` is a valid pattern. -/
theorem isPattern_pat201 : IsPattern pat201 := by decide
/-- `210` is a valid pattern. -/
theorem isPattern_pat210 : IsPattern pat210 := by decide

/-- Non-pattern witnesses from Section 1.1: `022` and `123` are not patterns. -/
theorem not_isPattern_examples : ¬ IsPattern (![0, 2, 2] : Fin 3 → ℕ) ∧
    ¬ IsPattern (![1, 2, 3] : Fin 3 → ℕ) := by
  decide

/-- An inversion sequence `σ : InversionSeq n` contains an occurrence of `ρ : Fin k → ℕ` if there
is an order-preserving index subsequence `q : Fin k ↪o Fin n` such that `i ↦ (σ (q i)).val` is
order-isomorphic to `ρ` (in the sense of `IsOrderIsomorphic`). -/
@[expose] def HasOccurrence {n k : ℕ} (σ : InversionSeq n) (ρ : Fin k → ℕ) : Prop :=
  ∃ q : Fin k ↪o Fin n, IsOrderIsomorphic (fun i ↦ (σ (q i)).val) ρ

/-- Definitional characterization of `HasOccurrence`. -/
theorem hasOccurrence_iff {n k : ℕ} (σ : InversionSeq n) (ρ : Fin k → ℕ) :
    HasOccurrence σ ρ ↔ ∃ q : Fin k ↪o Fin n, IsOrderIsomorphic (fun i ↦ (σ (q i)).val) ρ :=
  Iff.rfl

/-- An inversion sequence `σ : InversionSeq n` avoids `ρ` if it contains no occurrence of `ρ`. -/
@[expose] def Avoids {n k : ℕ} (σ : InversionSeq n) (ρ : Fin k → ℕ) : Prop :=
  ¬ HasOccurrence σ ρ

/-- Definitional characterization of `Avoids`. -/
theorem avoids_iff {n k : ℕ} (σ : InversionSeq n) (ρ : Fin k → ℕ) :
    Avoids σ ρ ↔ ¬ HasOccurrence σ ρ := Iff.rfl

/-- Characterization of `HasOccurrence` using an explicit strictly monotone position map and
unbundled pointwise strict-order comparisons, enabling decidability. -/
theorem hasOccurrence_iff_exists_strictMono {n k : ℕ} (σ : InversionSeq n) (ρ : Fin k → ℕ) :
    HasOccurrence σ ρ ↔
      ∃ q : Fin k → Fin n,
        (∀ i j : Fin k, i < j → q i < q j) ∧
        (∀ i j : Fin k, (σ (q i)).val < (σ (q j)).val ↔ ρ i < ρ j) := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, fun _ _ h ↦ q.strictMono h, hq⟩
  · rintro ⟨q, hsm, hq⟩
    exact ⟨OrderEmbedding.ofStrictMono q (fun _ _ h ↦ hsm _ _ h), hq⟩

instance instDecidableHasOccurrence {n k : ℕ} (σ : InversionSeq n) (ρ : Fin k → ℕ) :
    Decidable (HasOccurrence σ ρ) :=
  decidable_of_iff _ (hasOccurrence_iff_exists_strictMono σ ρ).symm

instance instDecidableAvoids {n k : ℕ} (σ : InversionSeq n) (ρ : Fin k → ℕ) :
    Decidable (Avoids σ ρ) :=
  inferInstanceAs (Decidable (¬ HasOccurrence σ ρ))

/-- Any inversion sequence of length `n < k` avoids any pattern of length `k`. -/
theorem avoids_of_lt {n k : ℕ} (σ : InversionSeq n) (ρ : Fin k → ℕ) (h : n < k) :
    Avoids σ ρ := by
  rintro ⟨q, _⟩
  have hcard := Fintype.card_le_of_injective q q.injective
  simp at hcard
  omega

/-- The empty inversion sequence `emptySeq` avoids any pattern of positive length. -/
theorem avoids_emptySeq {k : ℕ} {ρ : Fin k → ℕ} (hk : 0 < k) : Avoids emptySeq ρ :=
  avoids_of_lt emptySeq ρ hk

/-- The finset `I_n(P)` of inversion sequences of size `n` avoiding all patterns in `P`. -/
def avoidsFinset (n : ℕ) (P : Finset (Σ k : ℕ, Fin k → ℕ)) : Finset (InversionSeq n) :=
  Finset.univ.filter (fun σ ↦ ∀ p ∈ P, Avoids σ p.2)

/-- Membership characterization of `avoidsFinset`. -/
@[simp, grind =]
theorem mem_avoidsFinset {n : ℕ} {P : Finset (Σ k : ℕ, Fin k → ℕ)} {σ : InversionSeq n} :
    σ ∈ avoidsFinset n P ↔ ∀ p ∈ P, Avoids σ p.2 := by
  simp [avoidsFinset]

/-- Helper constructing a `Fin 3 ↪o Fin n` from three strictly increasing indices `i < j < k`. -/
@[expose] def orderEmb3 {n : ℕ} {i j k : Fin n} (hij : i < j) (hjk : j < k) : Fin 3 ↪o Fin n :=
  OrderEmbedding.ofStrictMono ![i, j, k] (by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [lt_trans hij hjk])

@[simp]
theorem orderEmb3_zero {n : ℕ} {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    orderEmb3 hij hjk 0 = i := by rfl

@[simp]
theorem orderEmb3_one {n : ℕ} {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    orderEmb3 hij hjk 1 = j := by rfl

@[simp]
theorem orderEmb3_two {n : ℕ} {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    orderEmb3 hij hjk 2 = k := by rfl

/-- Explicit index-triple characterization of containing `201`. -/
theorem hasOccurrence_pat201_iff {n : ℕ} (σ : InversionSeq n) :
    HasOccurrence σ pat201 ↔ ∃ i j k : Fin n, i < j ∧ j < k ∧
      (σ j).val < (σ k).val ∧ (σ k).val < (σ i).val := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q 0, q 1, q 2, q.strictMono (by decide), q.strictMono (by decide), ?_, ?_⟩
    · exact (hq 1 2).mpr (by decide)
    · exact (hq 2 0).mpr (by decide)
  · rintro ⟨i, j, k, hij, hjk, hjk_val, hki_val⟩
    refine ⟨orderEmb3 hij hjk, fun u v ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp [orderEmb3, pat201] <;> omega

/-- Explicit index-triple characterization of containing `210`. -/
theorem hasOccurrence_pat210_iff {n : ℕ} (σ : InversionSeq n) :
    HasOccurrence σ pat210 ↔ ∃ i j k : Fin n, i < j ∧ j < k ∧
      (σ k).val < (σ j).val ∧ (σ j).val < (σ i).val := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q 0, q 1, q 2, q.strictMono (by decide), q.strictMono (by decide), ?_, ?_⟩
    · exact (hq 2 1).mpr (by decide)
    · exact (hq 1 0).mpr (by decide)
  · rintro ⟨i, j, k, hij, hjk, hkj_val, hji_val⟩
    refine ⟨orderEmb3 hij hjk, fun u v ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp [orderEmb3, pat210] <;> omega

/-- Explicit index-triple characterization of containing `010`. -/
theorem hasOccurrence_pat010_iff {n : ℕ} (σ : InversionSeq n) :
    HasOccurrence σ pat010 ↔ ∃ i j k : Fin n, i < j ∧ j < k ∧
      (σ i).val = (σ k).val ∧ (σ i).val < (σ j).val := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q 0, q 1, q 2, q.strictMono (by decide), q.strictMono (by decide), ?_, ?_⟩
    · have h1 : ¬ (σ (q 0)).val < (σ (q 2)).val := by rw [hq 0 2]; decide
      have h2 : ¬ (σ (q 2)).val < (σ (q 0)).val := by rw [hq 2 0]; decide
      omega
    · exact (hq 0 1).mpr (by decide)
  · rintro ⟨i, j, k, hij, hjk, hik_eq, hij_val⟩
    refine ⟨orderEmb3 hij hjk, fun u v ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp [orderEmb3, pat010] <;> omega

/-- Explicit index-triple characterization of containing `102`. -/
theorem hasOccurrence_pat102_iff {n : ℕ} (σ : InversionSeq n) :
    HasOccurrence σ pat102 ↔ ∃ i j k : Fin n, i < j ∧ j < k ∧
      (σ j).val < (σ i).val ∧ (σ i).val < (σ k).val := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q 0, q 1, q 2, q.strictMono (by decide), q.strictMono (by decide), ?_, ?_⟩
    · exact (hq 1 0).mpr (by decide)
    · exact (hq 0 2).mpr (by decide)
  · rintro ⟨i, j, k, hij, hjk, hji_val, hik_val⟩
    refine ⟨orderEmb3 hij hjk, fun u v ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp [orderEmb3, pat102] <;> omega

/-- Explicit index-triple characterization of containing `110`. -/
theorem hasOccurrence_pat110_iff {n : ℕ} (σ : InversionSeq n) :
    HasOccurrence σ pat110 ↔ ∃ i j k : Fin n, i < j ∧ j < k ∧
      (σ i).val = (σ j).val ∧ (σ k).val < (σ i).val := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q 0, q 1, q 2, q.strictMono (by decide), q.strictMono (by decide), ?_, ?_⟩
    · have h1 : ¬ (σ (q 0)).val < (σ (q 1)).val := by rw [hq 0 1]; decide
      have h2 : ¬ (σ (q 1)).val < (σ (q 0)).val := by rw [hq 1 0]; decide
      omega
    · exact (hq 2 0).mpr (by decide)
  · rintro ⟨i, j, k, hij, hjk, hij_eq, hki_val⟩
    refine ⟨orderEmb3 hij hjk, fun u v ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp [orderEmb3, pat110] <;> omega

/-- Explicit index-triple characterization of containing `021`. -/
theorem hasOccurrence_pat021_iff {n : ℕ} (σ : InversionSeq n) :
    HasOccurrence σ pat021 ↔ ∃ i j k : Fin n, i < j ∧ j < k ∧
      (σ i).val < (σ k).val ∧ (σ k).val < (σ j).val := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q 0, q 1, q 2, q.strictMono (by decide), q.strictMono (by decide), ?_, ?_⟩
    · exact (hq 0 2).mpr (by decide)
    · exact (hq 2 1).mpr (by decide)
  · rintro ⟨i, j, k, hij, hjk, hik_val, hkj_val⟩
    refine ⟨orderEmb3 hij hjk, fun u v ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp [orderEmb3, pat021] <;> omega

/-- Benchmark example from Section 1.1: `(0,1,0,3,0,2,3)` avoids `110` and contains `021`. -/
theorem example_seq_0103023 :
    let σ : InversionSeq 7 := ofTuple ![0, 1, 0, 3, 0, 2, 3] (by decide)
    Avoids σ pat110 ∧ HasOccurrence σ pat021 := by
  intro σ
  constructor
  · rw [avoids_iff, hasOccurrence_pat110_iff]
    rintro ⟨i, j, k, hij, hjk, hij_eq, hki⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [σ]
  · rw [hasOccurrence_pat021_iff]
    exact ⟨0, 3, 5, by decide, by decide, by decide, by decide⟩

/-- Counterexample witness from Section 2: `(0,0,2,1)` avoids `010`, while `(0,1,0)` contains
`010`. -/
theorem example_seq_0021_010 :
    let τ : InversionSeq 4 := ofTuple ![0, 0, 2, 1] (by decide)
    let σ : InversionSeq 3 := ofTuple ![0, 1, 0] (by decide)
    Avoids τ pat010 ∧ HasOccurrence σ pat010 := by
  intro τ σ
  constructor
  · rw [avoids_iff, hasOccurrence_pat010_iff]
    rintro ⟨i, j, k, hij, hjk, hik_eq, hij_lt⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [τ]
  · rw [hasOccurrence_pat010_iff]
    exact ⟨0, 1, 2, by decide, by decide, by decide, by decide⟩

end Patterns

end Papers.arxiv_2411_05726
