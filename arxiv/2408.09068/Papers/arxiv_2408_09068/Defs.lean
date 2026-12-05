module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angus Gaudry, Vicky Mak-Hau, "A Rapid
   Algorithm for Beam Illumination Patterns and Hopping Time Plan", arXiv:2408.09068,
   https://arxiv.org/abs/2408.09068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Beam Hopping Formulations and Fixed-Length Super-Frame Definitions

Core mathematical definitions and structural feasibility properties under standard Lean axioms for
the satellite beam-hopping time plan optimization problems of Gaudry and Mak-Hau
(`arXiv:2408.09068v1`, `ijcai22.tex`), covering proportional
single-beam allocations and fixed-length super-frame binary integer programs
(Formulations 1 and 2) together with their LP relaxation.

## Main declarations

- **Proportional single-beam allocations**: `Papers.arxiv_2408_09068.trivialFlexDwell`,
  `Papers.arxiv_2408_09068.trivialFixedSlots`,
  `Papers.arxiv_2408_09068.trivialFlexDwell_nonneg`,
  `Papers.arxiv_2408_09068.sum_trivialFlexDwell`,
  `Papers.arxiv_2408_09068.trivialFixedSlots_nonneg`,
  `Papers.arxiv_2408_09068.sum_trivialFixedSlots`.
- **Weight sets and distinct demand counts**:
  `Papers.arxiv_2408_09068.distinctDemandCount`,
  `Papers.arxiv_2408_09068.paperWeightSet`,
  `Papers.arxiv_2408_09068.sharpWeightSet`.
- **Fixed-length super-frame formulations (Formulations 1 and 2)**:
  `Papers.arxiv_2408_09068.fixedSFObj`, `Papers.arxiv_2408_09068.patternLoad`,
  `Papers.arxiv_2408_09068.form1DemandLHS`, `Papers.arxiv_2408_09068.IsForm1Core`,
  `Papers.arxiv_2408_09068.IsForm1Feasible`, `Papers.arxiv_2408_09068.IsForm2Feasible`,
  `Papers.arxiv_2408_09068.IsForm2CardFeasible`,
  `Papers.arxiv_2408_09068.IsForm2LPFeasible`, `Papers.arxiv_2408_09068.form2LPValues`,
  `Papers.arxiv_2408_09068.form1DemandLHS_eq_sum_pos_load`,
  `Papers.arxiv_2408_09068.IsForm2LPFeasible.nonneg_fixedSFObj`,
  `Papers.arxiv_2408_09068.form2LPValues_nonneg`.

## Source correspondence

Anchored to `ijcai22.tex` (Sections 2 and 3.1, lines 155–412):

- `\label{sec2}` (lines 160–189): `trivialFlexDwell`, `trivialFixedSlots`.
- `\label{Model1}`, `\label{M1:interference}`:
  `distinctDemandCount`, `paperWeightSet`, `sharpWeightSet`, `fixedSFObj`, `patternLoad`,
  `form1DemandLHS`, `IsForm1Core`, `IsForm1Feasible`, `form1DemandLHS_eq_sum_pos_load`.
- `\label{Model2}`, `\label{M1:requestedDataRate2}`: `IsForm2Feasible`,
  `IsForm2CardFeasible`, `IsForm2LPFeasible`, `form2LPValues`.

## Formalization Notes

Formalization notes for the model definitions in `ijcai22.tex`
(lines 160–412):

- Section 3.1 defines the weight set via `\min\{W, \Omega\}` (`paperWeightSet`), whereas the
  LP relaxation construction uses weights up to `M = \max_b D_b` (`sharpWeightSet`); both
  sets are defined explicitly.
- In `\label{M1:requestedDataRate}`, unused patterns have zero load;
  `form1DemandLHS_eq_sum_pos_load` verifies that over nonnegative variables the full sum
  coincides with the sum over active patterns having positive load.
-/

public section

namespace Papers.arxiv_2408_09068

/-! ### 1. Proportional single-beam allocations -/

section ProportionalAllocation

/-- Proportional flexible-length dwell time allocated to beam `b` in the trivial one-beam-per-BIP
solution over cycle duration `TH` and requested demands `Rhat`. -/
noncomputable def trivialFlexDwell {B : Type*} [Fintype B] (Rhat : B → ℝ) (TH : ℝ) (b : B) : ℝ :=
  Rhat b * TH / ∑ b' : B, Rhat b'

/-- Definitional expansion of `trivialFlexDwell` as a function on `B`. -/
lemma trivialFlexDwell_def {B : Type*} [Fintype B] (Rhat : B → ℝ) (TH : ℝ) :
    trivialFlexDwell Rhat TH = fun b ↦ Rhat b * TH / ∑ b' : B, Rhat b' := by
  rfl

/-- Pointwise evaluation of `trivialFlexDwell`. -/
@[simp, grind =]
lemma trivialFlexDwell_apply {B : Type*} [Fintype B] (Rhat : B → ℝ) (TH : ℝ) (b : B) :
    trivialFlexDwell Rhat TH b = Rhat b * TH / ∑ b' : B, Rhat b' := by
  rfl

/-- `trivialFlexDwell` is nonnegative when the beam's demand, cycle duration `TH`, and total
demand are nonnegative. -/
theorem trivialFlexDwell_nonneg {B : Type*} [Fintype B] {Rhat : B → ℝ} {TH : ℝ} {b : B}
    (hb : 0 ≤ Rhat b) (hTH : 0 ≤ TH) (hsum : 0 ≤ ∑ b' : B, Rhat b') :
    0 ≤ trivialFlexDwell Rhat TH b := by
  rw [trivialFlexDwell_apply]
  exact div_nonneg (mul_nonneg hb hTH) hsum

/-- Total dwell time across all beams in `trivialFlexDwell` equals `TH` when the total demand
is nonzero. -/
theorem sum_trivialFlexDwell {B : Type*} [Fintype B] {Rhat : B → ℝ} (TH : ℝ)
    (hsum : ∑ b : B, Rhat b ≠ 0) :
    ∑ b : B, trivialFlexDwell Rhat TH b = TH := by
  simp only [trivialFlexDwell_apply]
  rw [← Finset.sum_div, ← Finset.sum_mul]
  exact mul_div_cancel_left₀ TH hsum

/-- Dividing `trivialFlexDwell Rhat TH b` by a nonzero cycle duration `TH` recovers the beam's
demand share `Rhat b / ∑ b', Rhat b'`. -/
theorem trivialFlexDwell_div_cycle {B : Type*} [Fintype B] {Rhat : B → ℝ} {TH : ℝ}
    (hTH : TH ≠ 0) (b : B) :
    trivialFlexDwell Rhat TH b / TH = Rhat b / ∑ b' : B, Rhat b' := by
  rw [trivialFlexDwell_apply, div_div, mul_comm (∑ b' : B, Rhat b') TH, ← div_div,
    mul_div_cancel_right₀ (Rhat b) hTH]

/-- Unrounded proportional number of fixed-length super-frames allocated to beam `b` in the
trivial one-beam-per-BIP solution over `W` super-frames and requested demands `Rhat`. -/
noncomputable def trivialFixedSlots {B : Type*} [Fintype B] (Rhat : B → ℝ) (W : ℝ) (b : B) : ℝ :=
  Rhat b * W / ∑ b' : B, Rhat b'

/-- Definitional expansion of `trivialFixedSlots` as a function on `B`. -/
lemma trivialFixedSlots_def {B : Type*} [Fintype B] (Rhat : B → ℝ) (W : ℝ) :
    trivialFixedSlots Rhat W = fun b ↦ Rhat b * W / ∑ b' : B, Rhat b' := by
  rfl

/-- Pointwise evaluation of `trivialFixedSlots`. -/
@[simp, grind =]
lemma trivialFixedSlots_apply {B : Type*} [Fintype B] (Rhat : B → ℝ) (W : ℝ) (b : B) :
    trivialFixedSlots Rhat W b = Rhat b * W / ∑ b' : B, Rhat b' := by
  rfl

/-- `trivialFixedSlots` is nonnegative when the beam's demand, super-frame count `W`, and total
demand are nonnegative. -/
theorem trivialFixedSlots_nonneg {B : Type*} [Fintype B] {Rhat : B → ℝ} {W : ℝ} {b : B}
    (hb : 0 ≤ Rhat b) (hW : 0 ≤ W) (hsum : 0 ≤ ∑ b' : B, Rhat b') :
    0 ≤ trivialFixedSlots Rhat W b := by
  rw [trivialFixedSlots_apply]
  exact div_nonneg (mul_nonneg hb hW) hsum

/-- Total slot allocation across all beams in `trivialFixedSlots` equals `W` when the total
demand is nonzero. -/
theorem sum_trivialFixedSlots {B : Type*} [Fintype B] {Rhat : B → ℝ} (W : ℝ)
    (hsum : ∑ b : B, Rhat b ≠ 0) :
    ∑ b : B, trivialFixedSlots Rhat W b = W := by
  simp only [trivialFixedSlots_apply]
  rw [← Finset.sum_div, ← Finset.sum_mul]
  exact mul_div_cancel_left₀ W hsum

/-- Dividing `trivialFixedSlots Rhat W b` by a nonzero super-frame count `W` recovers the beam's
demand share `Rhat b / ∑ b', Rhat b'`. -/
theorem trivialFixedSlots_div_slots {B : Type*} [Fintype B] {Rhat : B → ℝ} {W : ℝ}
    (hW : W ≠ 0) (b : B) :
    trivialFixedSlots Rhat W b / W = Rhat b / ∑ b' : B, Rhat b' := by
  rw [trivialFixedSlots_apply, div_div, mul_comm (∑ b' : B, Rhat b') W, ← div_div,
    mul_div_cancel_right₀ (Rhat b) hW]

end ProportionalAllocation

/-! ### 2. Weight sets and fixed-length super-frame BILPs -/

section FixedSF

/-- Number of distinct demand values attained by `Rhat` across a finite beam set `B`. -/
def distinctDemandCount {B α : Type*} [Fintype B] [DecidableEq α] (Rhat : B → α) : ℕ :=
  (Finset.univ.image Rhat).card

/-- Definitional equality for `distinctDemandCount`. -/
lemma distinctDemandCount_def {B α : Type*} [Fintype B] [DecidableEq α] (Rhat : B → α) :
    distinctDemandCount Rhat = (Finset.univ.image Rhat).card := by
  rfl

/-- The number of distinct demands never exceeds the number of beams. -/
theorem distinctDemandCount_le_card {B α : Type*} [Fintype B] [DecidableEq α] (Rhat : B → α) :
    distinctDemandCount Rhat ≤ Fintype.card B := by
  rw [distinctDemandCount_def]
  exact Finset.card_image_le.trans_eq Finset.card_univ

/-- A nonempty beam set has at least one distinct demand value. -/
theorem distinctDemandCount_pos {B α : Type*} [Fintype B] [DecidableEq α] [Nonempty B]
    (Rhat : B → α) :
    0 < distinctDemandCount Rhat := by
  rw [distinctDemandCount_def]
  exact Finset.card_pos.mpr (Finset.univ_nonempty.image Rhat)

/-- `distinctDemandCount Rhat` vanishes if and only if `B` is empty. -/
@[simp, grind =]
theorem distinctDemandCount_eq_zero_iff {B α : Type*} [Fintype B] [DecidableEq α]
    (Rhat : B → α) :
    distinctDemandCount Rhat = 0 ↔ IsEmpty B := by
  rw [distinctDemandCount_def, Finset.card_eq_zero, Finset.image_eq_empty,
    Finset.univ_eq_empty_iff]

/-- Cardinality-constrained candidate weight set `{1, ..., min W Ω}` for fixed-length super-frame
schedules with cycle budget `W` and distinct-demand count `Ω`. -/
def paperWeightSet (W Ω : ℕ) : Finset ℕ :=
  Finset.Icc 1 (min W Ω)

/-- Definitional equality for `paperWeightSet`. -/
lemma paperWeightSet_def (W Ω : ℕ) :
    paperWeightSet W Ω = Finset.Icc 1 (min W Ω) := by
  rfl

/-- Membership characterization for `paperWeightSet`. -/
@[simp, grind =]
lemma mem_paperWeightSet_iff (W Ω h : ℕ) :
    h ∈ paperWeightSet W Ω ↔ 1 ≤ h ∧ h ≤ min W Ω :=
  Finset.mem_Icc

/-- Weight set `{1, ..., M}` indexed up to the maximum integer demand `M`. -/
def sharpWeightSet (M : ℕ) : Finset ℕ :=
  Finset.Icc 1 M

/-- Definitional equality for `sharpWeightSet`. -/
lemma sharpWeightSet_def (M : ℕ) :
    sharpWeightSet M = Finset.Icc 1 M := by
  rfl

/-- Membership characterization for `sharpWeightSet`. -/
@[simp, grind =]
lemma mem_sharpWeightSet_iff (M h : ℕ) :
    h ∈ sharpWeightSet M ↔ 1 ≤ h ∧ h ≤ M :=
  Finset.mem_Icc

/-- `paperWeightSet W Ω` coincides with `sharpWeightSet (min W Ω)`. -/
theorem paperWeightSet_eq_sharpWeightSet (W Ω : ℕ) :
    paperWeightSet W Ω = sharpWeightSet (min W Ω) := by
  rfl

/-- When `0 < M`, the maximum weight `M` belongs to `sharpWeightSet M`. -/
theorem self_mem_sharpWeightSet {M : ℕ} (hM : 0 < M) :
    M ∈ sharpWeightSet M :=
  (mem_sharpWeightSet_iff M M).mpr ⟨hM, le_rfl⟩

/-- Objective function `∑ p, ∑ h ∈ H, z p h` counting selected pattern-weight pairs in
fixed-length super-frame binary integer programs. -/
def fixedSFObj {P : Type*} [Fintype P] (H : Finset ℕ) (z : P → ℕ → ℝ) : ℝ :=
  ∑ p : P, ∑ h ∈ H, z p h

/-- Definitional equality for `fixedSFObj`. -/
lemma fixedSFObj_def {P : Type*} [Fintype P] (H : Finset ℕ) (z : P → ℕ → ℝ) :
    fixedSFObj H z = ∑ p : P, ∑ h ∈ H, z p h := by
  rfl

/-- `fixedSFObj` vanishes on an empty weight set. -/
@[simp, grind =]
lemma fixedSFObj_empty {P : Type*} [Fintype P] (z : P → ℕ → ℝ) :
    fixedSFObj ∅ z = 0 := by
  simp [fixedSFObj_def]

/-- `fixedSFObj` vanishes at the zero selector `0`. -/
@[simp, grind =]
lemma fixedSFObj_zero {P : Type*} [Fintype P] (H : Finset ℕ) :
    fixedSFObj H (0 : P → ℕ → ℝ) = 0 := by
  simp [fixedSFObj_def]

/-- `fixedSFObj` is nonnegative whenever `z p h ≥ 0` for all `p` and `h ∈ H`. -/
theorem fixedSFObj_nonneg {P : Type*} [Fintype P] {H : Finset ℕ} {z : P → ℕ → ℝ}
    (hz : ∀ p h, h ∈ H → 0 ≤ z p h) :
    0 ≤ fixedSFObj H z := by
  rw [fixedSFObj_def]
  exact Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun h hh ↦ hz p h hh

/-- Total illumination weight-beam incidence `∑ h ∈ H, ∑ b, y p h b` of pattern `p`. -/
def patternLoad {P B : Type*} [Fintype B] (H : Finset ℕ) (y : P → ℕ → B → ℝ) (p : P) : ℝ :=
  ∑ h ∈ H, ∑ b : B, y p h b

/-- Definitional expansion of `patternLoad` as a function on `P`. -/
lemma patternLoad_def {P B : Type*} [Fintype B] (H : Finset ℕ) (y : P → ℕ → B → ℝ) :
    patternLoad H y = fun p ↦ ∑ h ∈ H, ∑ b : B, y p h b := by
  rfl

/-- Pointwise evaluation of `patternLoad`. -/
@[simp, grind =]
lemma patternLoad_apply {P B : Type*} [Fintype B] (H : Finset ℕ) (y : P → ℕ → B → ℝ) (p : P) :
    patternLoad H y p = ∑ h ∈ H, ∑ b : B, y p h b := by
  rfl

/-- Summing `y p h b` over beams first and weights second equals `patternLoad H y p`. -/
theorem sum_beam_eq_patternLoad {P B : Type*} [Fintype B] (H : Finset ℕ) (y : P → ℕ → B → ℝ)
    (p : P) :
    ∑ b : B, ∑ h ∈ H, y p h b = patternLoad H y p := by
  rw [patternLoad_apply, Finset.sum_comm]

/-- `patternLoad H y p` is nonnegative when `0 ≤ y p h b` for all `h ∈ H` and `b`. -/
theorem patternLoad_nonneg {P B : Type*} [Fintype B] {H : Finset ℕ} {y : P → ℕ → B → ℝ} {p : P}
    (hy : ∀ h b, h ∈ H → 0 ≤ y p h b) :
    0 ≤ patternLoad H y p := by
  rw [patternLoad_apply]
  exact Finset.sum_nonneg fun h hh ↦ Finset.sum_nonneg fun b _ ↦ hy h b hh

/-- If `y p h b ≥ 0` on `H` and `patternLoad H y p = 0`, then `y p h b = 0` for all `h ∈ H` and
`b`. -/
theorem eq_zero_of_patternLoad_eq_zero {P B : Type*} [Fintype B] {H : Finset ℕ}
    {y : P → ℕ → B → ℝ} {p : P} (hy : ∀ h b, h ∈ H → 0 ≤ y p h b)
    (hzero : patternLoad H y p = 0) {h : ℕ} (hh : h ∈ H) (b : B) :
    y p h b = 0 := by
  rw [patternLoad_apply, Finset.sum_eq_zero_iff_of_nonneg
    (fun h' hh' ↦ Finset.sum_nonneg fun b' _ ↦ hy h' b' hh')] at hzero
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ ↦ hy h b' hh)).mp (hzero h hh) b
    (Finset.mem_univ b)

/-- Left-hand side of the nonlinear power-normalized demand constraint for beam `b` in the
fixed-length super-frame nonlinear BILP. -/
noncomputable def form1DemandLHS {P B : Type*} [Fintype P] [Fintype B] (H : Finset ℕ)
    (y : P → ℕ → B → ℝ) (b : B) : ℝ :=
  ∑ p : P, (∑ h ∈ H, (h : ℝ) * y p h b) / (∑ b'' : B, ∑ h ∈ H, y p h b'')

/-- Definitional expansion of `form1DemandLHS` as a function on `B`. -/
lemma form1DemandLHS_def {P B : Type*} [Fintype P] [Fintype B] (H : Finset ℕ)
    (y : P → ℕ → B → ℝ) :
    form1DemandLHS H y = fun b ↦
      ∑ p : P, (∑ h ∈ H, (h : ℝ) * y p h b) / (∑ b'' : B, ∑ h ∈ H, y p h b'') := by
  rfl

/-- Pointwise evaluation of `form1DemandLHS`. -/
@[simp, grind =]
lemma form1DemandLHS_apply {P B : Type*} [Fintype P] [Fintype B] (H : Finset ℕ)
    (y : P → ℕ → B → ℝ) (b : B) :
    form1DemandLHS H y b =
      ∑ p : P, (∑ h ∈ H, (h : ℝ) * y p h b) / (∑ b'' : B, ∑ h ∈ H, y p h b'') := by
  rfl

/-- `form1DemandLHS H y b` is nonnegative whenever `0 ≤ y p h b'` for all `p`, `h ∈ H`, and
`b'`. -/
theorem form1DemandLHS_nonneg {P B : Type*} [Fintype P] [Fintype B] {H : Finset ℕ}
    {y : P → ℕ → B → ℝ} (b : B) (hy : ∀ p h b', h ∈ H → 0 ≤ y p h b') :
    0 ≤ form1DemandLHS H y b := by
  rw [form1DemandLHS_apply]
  refine Finset.sum_nonneg fun p _ ↦ div_nonneg ?_ ?_
  · exact Finset.sum_nonneg fun h hh ↦ mul_nonneg (Nat.cast_nonneg h) (hy p h b hh)
  · exact Finset.sum_nonneg fun b'' _ ↦ Finset.sum_nonneg fun h hh ↦ hy p h b'' hh

/-- Over nonnegative `y`, `form1DemandLHS H y b` equals the sum filtered to active patterns
with `0 < patternLoad H y p`. -/
theorem form1DemandLHS_eq_sum_pos_load {P B : Type*} [Fintype P] [Fintype B]
    (H : Finset ℕ) (y : P → ℕ → B → ℝ) (b : B)
    (hy : ∀ p h b', h ∈ H → 0 ≤ y p h b') :
    form1DemandLHS H y b =
      ∑ p ∈ Finset.univ.filter (fun p ↦ 0 < patternLoad H y p),
        (∑ h ∈ H, (h : ℝ) * y p h b) / patternLoad H y p := by
  classical
  rw [form1DemandLHS_apply]
  have hcongr : ∀ p : P,
      (∑ h ∈ H, (h : ℝ) * y p h b) / (∑ b'' : B, ∑ h ∈ H, y p h b'') =
        (∑ h ∈ H, (h : ℝ) * y p h b) / patternLoad H y p := fun p ↦ by
    rw [sum_beam_eq_patternLoad]
  simp_rw [hcongr]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with hp
  · rfl
  · have hload_nonneg : 0 ≤ patternLoad H y p :=
      patternLoad_nonneg fun h b' hh ↦ hy p h b' hh
    have hload_zero : patternLoad H y p = 0 := le_antisymm (not_lt.mp hp) hload_nonneg
    rw [hload_zero, div_zero]

/-- Core linear constraints for fixed-length super-frame BILPs relative to interference graph `G`
and weight set `H`: beam-pattern activation (`y p h b ≤ z p h`), at most one weight per pattern
(`∑ h ∈ H, z p h ≤ 1`), and adjacent-beam interference (`y p h b + y p h b' ≤ 1`). -/
def IsForm1Core {P B : Type*} (G : SimpleGraph B) (H : Finset ℕ)
    (z : P → ℕ → ℝ) (y : P → ℕ → B → ℝ) : Prop :=
  (∀ p h b, h ∈ H → y p h b ≤ z p h) ∧
  (∀ p, ∑ h ∈ H, z p h ≤ 1) ∧
  (∀ p h b b', h ∈ H → G.Adj b b' → y p h b + y p h b' ≤ 1)

/-- Definitional equality for `IsForm1Core`. -/
lemma isForm1Core_def {P B : Type*} (G : SimpleGraph B) (H : Finset ℕ)
    (z : P → ℕ → ℝ) (y : P → ℕ → B → ℝ) :
    IsForm1Core G H z y =
      ((∀ p h b, h ∈ H → y p h b ≤ z p h) ∧
        (∀ p, ∑ h ∈ H, z p h ≤ 1) ∧
        (∀ p h b b', h ∈ H → G.Adj b b' → y p h b + y p h b' ≤ 1)) := by
  rfl

/-- Simplification equivalence for `IsForm1Core`. -/
@[simp, grind =]
lemma isForm1Core_iff {P B : Type*} (G : SimpleGraph B) (H : Finset ℕ)
    (z : P → ℕ → ℝ) (y : P → ℕ → B → ℝ) :
    IsForm1Core G H z y ↔
      (∀ p h b, h ∈ H → y p h b ≤ z p h) ∧
      (∀ p, ∑ h ∈ H, z p h ≤ 1) ∧
      (∀ p h b b', h ∈ H → G.Adj b b' → y p h b + y p h b' ≤ 1) :=
  Iff.rfl

/-- Adjacent beams cannot both be illuminated with value `1` in the same pattern-weight pair
under `IsForm1Core`. -/
theorem IsForm1Core.not_both_one_of_adj {P B : Type*} {G : SimpleGraph B} {H : Finset ℕ}
    {z : P → ℕ → ℝ} {y : P → ℕ → B → ℝ} (h : IsForm1Core G H z y)
    {p : P} {h' : ℕ} (hh : h' ∈ H) {b b' : B} (hadj : G.Adj b b') :
    ¬ (y p h' b = 1 ∧ y p h' b' = 1) := by
  rintro ⟨hb, hb'⟩
  have hle := h.2.2 p h' b b' hh hadj
  linarith

/-- Feasibility predicate for the fixed-length super-frame nonlinear BILP with simultaneous-beam
cardinality bound `Nmax`. -/
def IsForm1Feasible {P B : Type*} [Fintype P] [Fintype B] (G : SimpleGraph B) (H : Finset ℕ)
    (D : B → ℝ) (Nmax : ℕ) (z : P → ℕ → ℝ) (y : P → ℕ → B → ℝ) : Prop :=
  (∀ p h, h ∈ H → Optimization.IsBinary (z p h)) ∧
  (∀ p h b, h ∈ H → Optimization.IsBinary (y p h b)) ∧
  IsForm1Core G H z y ∧
  (∀ b, form1DemandLHS H y b = D b) ∧
  (∀ p, ∑ b : B, ∑ h ∈ H, y p h b ≤ (Nmax : ℝ))

/-- Definitional equality for `IsForm1Feasible`. -/
lemma isForm1Feasible_def {P B : Type*} [Fintype P] [Fintype B] (G : SimpleGraph B)
    (H : Finset ℕ) (D : B → ℝ) (Nmax : ℕ) (z : P → ℕ → ℝ) (y : P → ℕ → B → ℝ) :
    IsForm1Feasible G H D Nmax z y =
      ((∀ p h, h ∈ H → Optimization.IsBinary (z p h)) ∧
        (∀ p h b, h ∈ H → Optimization.IsBinary (y p h b)) ∧
        IsForm1Core G H z y ∧
        (∀ b, form1DemandLHS H y b = D b) ∧
        (∀ p, ∑ b : B, ∑ h ∈ H, y p h b ≤ (Nmax : ℝ))) := by
  rfl

/-- Simplification equivalence for `IsForm1Feasible`. -/
@[simp, grind =]
lemma isForm1Feasible_iff {P B : Type*} [Fintype P] [Fintype B] (G : SimpleGraph B)
    (H : Finset ℕ) (D : B → ℝ) (Nmax : ℕ) (z : P → ℕ → ℝ) (y : P → ℕ → B → ℝ) :
    IsForm1Feasible G H D Nmax z y ↔
      (∀ p h, h ∈ H → Optimization.IsBinary (z p h)) ∧
      (∀ p h b, h ∈ H → Optimization.IsBinary (y p h b)) ∧
      IsForm1Core G H z y ∧
      (∀ b, form1DemandLHS H y b = D b) ∧
      (∀ p, ∑ b : B, ∑ h ∈ H, y p h b ≤ (Nmax : ℝ)) :=
  Iff.rfl

/-- Any feasible solution to the fixed-length super-frame nonlinear BILP satisfies the pattern
cardinality bound in terms of `patternLoad`. -/
theorem IsForm1Feasible.patternLoad_le {P B : Type*} [Fintype P] [Fintype B]
    {G : SimpleGraph B} {H : Finset ℕ} {D : B → ℝ} {Nmax : ℕ}
    {z : P → ℕ → ℝ} {y : P → ℕ → B → ℝ} (h : IsForm1Feasible G H D Nmax z y) (p : P) :
    patternLoad H y p ≤ (Nmax : ℝ) := by
  rw [← sum_beam_eq_patternLoad]
  exact h.2.2.2.2 p

/-- In any feasible solution to the fixed-length super-frame nonlinear BILP, `z p h = 0` forces
`y p h b = 0` for `h ∈ H`. -/
theorem IsForm1Feasible.y_eq_zero_of_z_eq_zero {P B : Type*} [Fintype P] [Fintype B]
    {G : SimpleGraph B} {H : Finset ℕ} {D : B → ℝ} {Nmax : ℕ}
    {z : P → ℕ → ℝ} {y : P → ℕ → B → ℝ} (h : IsForm1Feasible G H D Nmax z y)
    {p : P} {h' : ℕ} (hh : h' ∈ H) (hz : z p h' = 0) (b : B) :
    y p h' b = 0 := by
  have hy0 : 0 ≤ y p h' b := (h.2.1 p h' b hh).nonneg
  have hle : y p h' b ≤ z p h' := h.2.2.1.1 p h' b hh
  linarith

/-- In any feasible solution to the fixed-length super-frame nonlinear BILP, the requested demand
equation reduces to the sum over patterns with strictly positive load. -/
theorem IsForm1Feasible.demand_eq_sum_pos_load {P B : Type*} [Fintype P] [Fintype B]
    {G : SimpleGraph B} {H : Finset ℕ} {D : B → ℝ} {Nmax : ℕ}
    {z : P → ℕ → ℝ} {y : P → ℕ → B → ℝ} (h : IsForm1Feasible G H D Nmax z y) (b : B) :
    D b =
      ∑ p ∈ Finset.univ.filter (fun p ↦ 0 < patternLoad H y p),
        (∑ h ∈ H, (h : ℝ) * y p h b) / patternLoad H y p := by
  rw [← h.2.2.2.1 b]
  exact form1DemandLHS_eq_sum_pos_load H y b fun p h' b' hh ↦ (h.2.1 p h' b' hh).nonneg

/-- Feasibility predicate for the linearized fixed-length super-frame BILP without the
simultaneous-beam cardinality bound. -/
def IsForm2Feasible {P B : Type*} [Fintype P] (G : SimpleGraph B) (H : Finset ℕ)
    (D : B → ℝ) (z : P → ℕ → ℝ) (y : P → ℕ → B → ℝ) : Prop :=
  (∀ p h, h ∈ H → Optimization.IsBinary (z p h)) ∧
  (∀ p h b, h ∈ H → Optimization.IsBinary (y p h b)) ∧
  IsForm1Core G H z y ∧
  (∀ b, ∑ p : P, ∑ h ∈ H, (h : ℝ) * y p h b = D b)

/-- Definitional equality for `IsForm2Feasible`. -/
lemma isForm2Feasible_def {P B : Type*} [Fintype P] (G : SimpleGraph B) (H : Finset ℕ)
    (D : B → ℝ) (z : P → ℕ → ℝ) (y : P → ℕ → B → ℝ) :
    IsForm2Feasible G H D z y =
      ((∀ p h, h ∈ H → Optimization.IsBinary (z p h)) ∧
        (∀ p h b, h ∈ H → Optimization.IsBinary (y p h b)) ∧
        IsForm1Core G H z y ∧
        (∀ b, ∑ p : P, ∑ h ∈ H, (h : ℝ) * y p h b = D b)) := by
  rfl

/-- Simplification equivalence for `IsForm2Feasible`. -/
@[simp, grind =]
lemma isForm2Feasible_iff {P B : Type*} [Fintype P] (G : SimpleGraph B) (H : Finset ℕ)
    (D : B → ℝ) (z : P → ℕ → ℝ) (y : P → ℕ → B → ℝ) :
    IsForm2Feasible G H D z y ↔
      (∀ p h, h ∈ H → Optimization.IsBinary (z p h)) ∧
      (∀ p h b, h ∈ H → Optimization.IsBinary (y p h b)) ∧
      IsForm1Core G H z y ∧
      (∀ b, ∑ p : P, ∑ h ∈ H, (h : ℝ) * y p h b = D b) :=
  Iff.rfl

/-- Feasibility predicate for the linearized fixed-length super-frame BILP with the
simultaneous-beam cardinality bound `Nmax`. -/
def IsForm2CardFeasible {P B : Type*} [Fintype P] [Fintype B] (G : SimpleGraph B)
    (H : Finset ℕ) (D : B → ℝ) (Nmax : ℕ) (z : P → ℕ → ℝ) (y : P → ℕ → B → ℝ) : Prop :=
  IsForm2Feasible G H D z y ∧ ∀ p, ∑ b : B, ∑ h ∈ H, y p h b ≤ (Nmax : ℝ)

/-- Definitional equality for `IsForm2CardFeasible`. -/
lemma isForm2CardFeasible_def {P B : Type*} [Fintype P] [Fintype B] (G : SimpleGraph B)
    (H : Finset ℕ) (D : B → ℝ) (Nmax : ℕ) (z : P → ℕ → ℝ) (y : P → ℕ → B → ℝ) :
    IsForm2CardFeasible G H D Nmax z y =
      (IsForm2Feasible G H D z y ∧ ∀ p, ∑ b : B, ∑ h ∈ H, y p h b ≤ (Nmax : ℝ)) := by
  rfl

/-- Simplification equivalence for `IsForm2CardFeasible`. -/
@[simp, grind =]
lemma isForm2CardFeasible_iff {P B : Type*} [Fintype P] [Fintype B] (G : SimpleGraph B)
    (H : Finset ℕ) (D : B → ℝ) (Nmax : ℕ) (z : P → ℕ → ℝ) (y : P → ℕ → B → ℝ) :
    IsForm2CardFeasible G H D Nmax z y ↔
      IsForm2Feasible G H D z y ∧ ∀ p, ∑ b : B, ∑ h ∈ H, y p h b ≤ (Nmax : ℝ) :=
  Iff.rfl

/-- Linear programming relaxation feasibility predicate for the linearized fixed-length
super-frame BILP, relaxing binary conditions on `H` to `[0, 1]`. -/
def IsForm2LPFeasible {P B : Type*} [Fintype P] (G : SimpleGraph B) (H : Finset ℕ)
    (D : B → ℝ) (z : P → ℕ → ℝ) (y : P → ℕ → B → ℝ) : Prop :=
  (∀ p h, h ∈ H → z p h ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ p h b, h ∈ H → y p h b ∈ Set.Icc (0 : ℝ) 1) ∧
  IsForm1Core G H z y ∧
  (∀ b, ∑ p : P, ∑ h ∈ H, (h : ℝ) * y p h b = D b)

/-- Definitional equality for `IsForm2LPFeasible`. -/
lemma isForm2LPFeasible_def {P B : Type*} [Fintype P] (G : SimpleGraph B) (H : Finset ℕ)
    (D : B → ℝ) (z : P → ℕ → ℝ) (y : P → ℕ → B → ℝ) :
    IsForm2LPFeasible G H D z y =
      ((∀ p h, h ∈ H → z p h ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ p h b, h ∈ H → y p h b ∈ Set.Icc (0 : ℝ) 1) ∧
        IsForm1Core G H z y ∧
        (∀ b, ∑ p : P, ∑ h ∈ H, (h : ℝ) * y p h b = D b)) := by
  rfl

/-- Simplification equivalence for `IsForm2LPFeasible`. -/
@[simp, grind =]
lemma isForm2LPFeasible_iff {P B : Type*} [Fintype P] (G : SimpleGraph B) (H : Finset ℕ)
    (D : B → ℝ) (z : P → ℕ → ℝ) (y : P → ℕ → B → ℝ) :
    IsForm2LPFeasible G H D z y ↔
      (∀ p h, h ∈ H → z p h ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ p h b, h ∈ H → y p h b ∈ Set.Icc (0 : ℝ) 1) ∧
      IsForm1Core G H z y ∧
      (∀ b, ∑ p : P, ∑ h ∈ H, (h : ℝ) * y p h b = D b) :=
  Iff.rfl

/-- Every integer-feasible solution to the linearized fixed-length super-frame BILP is feasible
for its LP relaxation. -/
theorem IsForm2Feasible.isForm2LPFeasible {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {H : Finset ℕ} {D : B → ℝ} {z : P → ℕ → ℝ} {y : P → ℕ → B → ℝ}
    (h : IsForm2Feasible G H D z y) :
    IsForm2LPFeasible G H D z y :=
  ⟨fun p h' hh ↦ (h.1 p h' hh).mem_Icc, fun p h' b hh ↦ (h.2.1 p h' b hh).mem_Icc, h.2.2⟩

/-- Dropping the cardinality bound from a cardinality-constrained linearized fixed-length
super-frame BILP solution yields an unbounded-cardinality feasible solution. -/
theorem IsForm2CardFeasible.isForm2Feasible {P B : Type*} [Fintype P] [Fintype B]
    {G : SimpleGraph B} {H : Finset ℕ} {D : B → ℝ} {Nmax : ℕ}
    {z : P → ℕ → ℝ} {y : P → ℕ → B → ℝ} (h : IsForm2CardFeasible G H D Nmax z y) :
    IsForm2Feasible G H D z y :=
  h.1

/-- Every cardinality-constrained feasible solution to the linearized fixed-length super-frame
BILP is LP-feasible. -/
theorem IsForm2CardFeasible.isForm2LPFeasible {P B : Type*} [Fintype P] [Fintype B]
    {G : SimpleGraph B} {H : Finset ℕ} {D : B → ℝ} {Nmax : ℕ}
    {z : P → ℕ → ℝ} {y : P → ℕ → B → ℝ} (h : IsForm2CardFeasible G H D Nmax z y) :
    IsForm2LPFeasible G H D z y :=
  h.isForm2Feasible.isForm2LPFeasible

/-- Any cardinality-constrained feasible solution to the linearized fixed-length super-frame BILP
satisfies the pattern load bound `patternLoad H y p ≤ Nmax`. -/
theorem IsForm2CardFeasible.patternLoad_le {P B : Type*} [Fintype P] [Fintype B]
    {G : SimpleGraph B} {H : Finset ℕ} {D : B → ℝ} {Nmax : ℕ}
    {z : P → ℕ → ℝ} {y : P → ℕ → B → ℝ} (h : IsForm2CardFeasible G H D Nmax z y) (p : P) :
    patternLoad H y p ≤ (Nmax : ℝ) := by
  rw [← sum_beam_eq_patternLoad]
  exact h.2 p

/-- In any LP-feasible solution to the linearized fixed-length super-frame BILP, `fixedSFObj H z`
is nonnegative. -/
theorem IsForm2LPFeasible.nonneg_fixedSFObj {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {H : Finset ℕ} {D : B → ℝ} {z : P → ℕ → ℝ} {y : P → ℕ → B → ℝ}
    (h : IsForm2LPFeasible G H D z y) :
    0 ≤ fixedSFObj H z :=
  fixedSFObj_nonneg fun p h' hh ↦ (h.1 p h' hh).1

/-- In any LP-feasible solution to the linearized fixed-length super-frame BILP, `z p h = 0`
forces `y p h b = 0` for `h ∈ H`. -/
theorem IsForm2LPFeasible.y_eq_zero_of_z_eq_zero {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {H : Finset ℕ} {D : B → ℝ} {z : P → ℕ → ℝ} {y : P → ℕ → B → ℝ}
    (h : IsForm2LPFeasible G H D z y) {p : P} {h' : ℕ} (hh : h' ∈ H) (hz : z p h' = 0)
    (b : B) :
    y p h' b = 0 := by
  have hy0 : 0 ≤ y p h' b := (h.2.1 p h' b hh).1
  have hle : y p h' b ≤ z p h' := h.2.2.1.1 p h' b hh
  linarith

/-- Any beam demand admitting an LP-feasible solution to the linearized fixed-length super-frame
BILP is nonnegative. -/
theorem IsForm2LPFeasible.demand_nonneg {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {H : Finset ℕ} {D : B → ℝ} {z : P → ℕ → ℝ} {y : P → ℕ → B → ℝ}
    (h : IsForm2LPFeasible G H D z y) (b : B) :
    0 ≤ D b := by
  rw [← h.2.2.2 b]
  exact Finset.sum_nonneg fun p _ ↦
    Finset.sum_nonneg fun h' hh ↦ mul_nonneg (Nat.cast_nonneg h') (h.2.1 p h' b hh).1

/-- Set of objective values achieved by LP-feasible solutions to the linearized fixed-length
super-frame BILP. -/
def form2LPValues (P : Type*) {B : Type*} [Fintype P] (G : SimpleGraph B)
    (H : Finset ℕ) (D : B → ℝ) : Set ℝ :=
  {v | ∃ (z : P → ℕ → ℝ) (y : P → ℕ → B → ℝ), IsForm2LPFeasible G H D z y ∧ v = fixedSFObj H z}

/-- Definitional equality for `form2LPValues`. -/
lemma form2LPValues_def (P : Type*) {B : Type*} [Fintype P] (G : SimpleGraph B)
    (H : Finset ℕ) (D : B → ℝ) :
    form2LPValues P G H D =
      {v | ∃ (z : P → ℕ → ℝ) (y : P → ℕ → B → ℝ),
        IsForm2LPFeasible G H D z y ∧ v = fixedSFObj H z} := by
  rfl

/-- Membership characterization for `form2LPValues`. -/
@[simp, grind =]
lemma mem_form2LPValues_iff (P : Type*) {B : Type*} [Fintype P] (G : SimpleGraph B)
    (H : Finset ℕ) (D : B → ℝ) (v : ℝ) :
    v ∈ form2LPValues P G H D ↔
      ∃ (z : P → ℕ → ℝ) (y : P → ℕ → B → ℝ), IsForm2LPFeasible G H D z y ∧ v = fixedSFObj H z :=
  Iff.rfl

/-- The objective value of any LP-feasible solution to the linearized fixed-length super-frame
BILP lies in `form2LPValues`. -/
theorem IsForm2LPFeasible.mem_form2LPValues {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {H : Finset ℕ} {D : B → ℝ} {z : P → ℕ → ℝ} {y : P → ℕ → B → ℝ}
    (h : IsForm2LPFeasible G H D z y) :
    fixedSFObj H z ∈ form2LPValues P G H D :=
  ⟨z, y, h, rfl⟩

/-- The objective value of any integer-feasible solution to the linearized fixed-length
super-frame BILP lies in `form2LPValues`. -/
theorem IsForm2Feasible.fixedSFObj_mem_form2LPValues {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {H : Finset ℕ} {D : B → ℝ} {z : P → ℕ → ℝ} {y : P → ℕ → B → ℝ}
    (h : IsForm2Feasible G H D z y) :
    fixedSFObj H z ∈ form2LPValues P G H D :=
  h.isForm2LPFeasible.mem_form2LPValues

/-- Every value in `form2LPValues P G H D` is nonnegative. -/
theorem form2LPValues_nonneg {P B : Type*} [Fintype P] {G : SimpleGraph B}
    {H : Finset ℕ} {D : B → ℝ} :
    ∀ v ∈ form2LPValues P G H D, 0 ≤ v := by
  rintro v ⟨z, y, h, rfl⟩
  exact h.nonneg_fixedSFObj

/-- `form2LPValues P G H D` is bounded below by `0`. -/
theorem bddBelow_form2LPValues (P : Type*) {B : Type*} [Fintype P] (G : SimpleGraph B)
    (H : Finset ℕ) (D : B → ℝ) :
    BddBelow (form2LPValues P G H D) :=
  ⟨0, form2LPValues_nonneg⟩

end FixedSF

end Papers.arxiv_2408_09068
