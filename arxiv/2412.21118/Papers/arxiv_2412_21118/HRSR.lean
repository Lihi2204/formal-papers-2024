module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Feng Kung, Kao-Yueh Kuo, Ching-Yi
   Lai, "Efficient Approximate Degenerate Ordered Statistics Decoding for Quantum Codes via
   Reliable Subset Reduction", arXiv:2412.21118 (v4), https://arxiv.org/abs/2412.21118v4. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumCode.Stabilizer
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2412_21118.OSD
public import Papers.arxiv_2412_21118.ReliabilityBP

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Highly Reliable Subset Reduction (HRSR) and Effective OSD Order

This module formalizes the highly reliable subset reduction (HRSR) algorithm and effective
ordered statistics decoding (OSD) order analysis of Kung, Kuo, and Lai (`arXiv:2412.21118v4`,
`BPOSD_TIT_v4.4.tex`, Sections III and IV) on canonical
`QuantumCode.StabilizerCode` carriers under standard Lean axioms.

## Main declarations

* `highlyReliableSet`, `mem_highlyReliableSet_iff`, `card_highlyReliableSet_le`,
  `highlyReliableSet_antitone_threshold`: selection and properties of the highly reliable
  coordinate subset.
* `HRSRRem`, `HRSRHigh`, `HRSRActiveRow`, `HRSRHighRow`, `hrsrColEquiv`, `hrsrRowEquiv`,
  `hrsrReducedMatrix`, `hrsrCrossMatrix`, `hrsrHighMatrix`, `hrsr_block_eq`, `hrsrRemVec`,
  `hrsrHighVec`, `hrsrActiveSyndrome`, `hrsrHighSyndrome`, `hrsrReducedSyndrome`, `hrsrLift`,
  `hrsrZeroLift`: column and row partitioning, upper block-triangular check decomposition, and
  restriction/lifting operators.
* `HRSRConsistent`, `HRSRSolvable`, `HRSRSucceeds`, `HRSRResult`, `hrsrRun`, `hrsr_syndrome_iff`,
  `hrsr_succeeds_iff_exists_full_solution`, `hrsr_kernel_lift`, `hrsr_osd_lift_valid`:
  HRSR execution, exact syndrome equivalence, normalizer kernel lifting, and soundness of lifted
  OSD candidates.
* `osd2Budget`, `effectiveOrder`, `osdWCandidateCount_effectiveOrder_le`,
  `effectiveOrder_maximal`, `effectiveOrder_reduced_rel_count`,
  `effectiveOrder_reduced_rel_count_of_le`, `effectiveOrder_reduced_rel_count_int`,
  `effectiveOrder_reduced_eq`, `effectiveOrder_mono_budget`, `effectiveOrder_antitone_len`:
  candidate budget and achievable OSD order on the reduced linear system.

## Source correspondence

Corresponds to `BPOSD_TIT_v4.4.tex` (`arXiv:2412.21118v4`):
*  (L790–799) and  /  Step 1
  (L615–675): `highlyReliableSet`, `mem_highlyReliableSet_iff`, `card_highlyReliableSet_le`,
  `highlyReliableSet_antitone_threshold`.
*  /  Steps 2–3 and block identity (L615–675): `HRSRRem`,
  `HRSRHigh`, `HRSRActiveRow`, `HRSRHighRow`, `hrsrColEquiv`, `hrsrRowEquiv`,
  `hrsrReducedMatrix`, `hrsrCrossMatrix`, `hrsrHighMatrix`, `hrsr_block_eq`, `hrsrLift`,
  `hrsrZeroLift`.
*  Step 4 (L615–675) and  (L660):
  `HRSRConsistent`, `HRSRSolvable`, `HRSRSucceeds`, `HRSRResult`, `hrsrRun`, `hrsr_syndrome_iff`,
  `hrsr_succeeds_iff_exists_full_solution`, `hrsr_kernel_lift`, `hrsr_osd_lift_valid`.
*  (L1081–1105),  (L1098), and
  (L1103): `osd2Budget`, `two_mul_osd2Budget`, `effectiveOrder`,
  `osdWCandidateCount_effectiveOrder_le`, `effectiveOrder_maximal`,
  `effectiveOrder_reduced_rel_count`, `effectiveOrder_reduced_rel_count_int`,
  `effectiveOrder_reduced_eq`, `effectiveOrder_antitone_len`.
-/

public section

namespace Papers.arxiv_2412_21118

open Matrix

/-! ### Section 1: Highly Reliable Subset Selection (`alg:RSR`, `def:highly_reliable`, L790–799) -/

section HighlyReliableSet

/-- The finite set of binary error coordinates that are highly reliable after `T` belief
propagation iterations at soft reliability threshold `θ`. -/
noncomputable def highlyReliableSet {ι : Type*} [Fintype ι] (T : ℕ) (θ : ℝ) (η : ι → ℤ)
    (q : ι → QuatBelief) : Finset (ι ⊕ ι) := by
  classical
  exact Finset.univ.filter fun c ↦ IsHighlyReliable T θ η q c

/-- Membership characterization for `highlyReliableSet`. -/
@[simp] theorem mem_highlyReliableSet_iff {ι : Type*} [Fintype ι] (T : ℕ) (θ : ℝ) (η : ι → ℤ)
    (q : ι → QuatBelief) {c : ι ⊕ ι} :
    c ∈ highlyReliableSet T θ η q ↔ IsHighlyReliable T θ η q c := by
  classical
  change c ∈ Finset.univ.filter (fun x ↦ IsHighlyReliable T θ η q x) ↔ _
  simp

/-- The number of highly reliable binary coordinates is at most `2 * Fintype.card ι`. -/
theorem card_highlyReliableSet_le {ι : Type*} [Fintype ι] (T : ℕ) (θ : ℝ) (η : ι → ℤ)
    (q : ι → QuatBelief) : (highlyReliableSet T θ η q).card ≤ 2 * Fintype.card ι := by
  have hle : (highlyReliableSet T θ η q).card ≤ Fintype.card (ι ⊕ ι) := Finset.card_le_univ _
  simpa [Fintype.card_sum, two_mul] using hle

/-- Raising the soft reliability threshold can only shrink the highly reliable subset. -/
theorem highlyReliableSet_antitone_threshold {ι : Type*} [Fintype ι] (T : ℕ) {θ₁ θ₂ : ℝ}
    (hθ : θ₁ ≤ θ₂) (η : ι → ℤ) (q : ι → QuatBelief) :
    highlyReliableSet T θ₂ η q ⊆ highlyReliableSet T θ₁ η q := by
  intro c hc
  rw [mem_highlyReliableSet_iff, isHighlyReliable_iff] at hc ⊢
  exact ⟨hc.1, le_trans hθ hc.2⟩

end HighlyReliableSet

/-! ### Section 2: Column and Row Partitioning (`alg:RSR` Steps 1–3, L615–685) -/

section ColPartition

variable {ι : Type*}

/-- Subtype of remaining binary error coordinates outside a chosen highly reliable subset
`Hset`. -/
abbrev HRSRRem (Hset : Finset (ι ⊕ ι)) : Type _ := {c : ι ⊕ ι // c ∉ Hset}

/-- Subtype of binary error coordinates inside a chosen highly reliable subset `Hset`. -/
abbrev HRSRHigh (Hset : Finset (ι ⊕ ι)) : Type _ := {c : ι ⊕ ι // c ∈ Hset}

/-- Cardinality of the highly reliable coordinate subtype equals `Hset.card`. -/
theorem card_hrsrHigh (Hset : Finset (ι ⊕ ι)) : Fintype.card (HRSRHigh Hset) = Hset.card :=
  Fintype.card_coe Hset

/-- Restriction of a binary error vector `e` to the remaining coordinates outside `Hset`. -/
def hrsrRemVec (Hset : Finset (ι ⊕ ι)) (e : ι ⊕ ι → ZMod 2) : HRSRRem Hset → ZMod 2 :=
  fun c ↦ e c.1

/-- Unapplied definitional equation for `hrsrRemVec`. -/
theorem hrsrRemVec_def (Hset : Finset (ι ⊕ ι)) (e : ι ⊕ ι → ZMod 2) :
    hrsrRemVec Hset e = fun c ↦ e c.1 := by rfl

/-- Evaluation of `hrsrRemVec` at a remaining coordinate. -/
@[simp] theorem hrsrRemVec_apply (Hset : Finset (ι ⊕ ι)) (e : ι ⊕ ι → ZMod 2)
    (c : HRSRRem Hset) : hrsrRemVec Hset e c = e c.1 := by rfl

/-- Restricting the zero vector to remaining coordinates yields zero. -/
@[simp] theorem hrsrRemVec_zero (Hset : Finset (ι ⊕ ι)) : hrsrRemVec Hset 0 = 0 := by rfl

/-- Restriction to remaining coordinates is additive. -/
@[simp] theorem hrsrRemVec_add (Hset : Finset (ι ⊕ ι)) (e₁ e₂ : ι ⊕ ι → ZMod 2) :
    hrsrRemVec Hset (e₁ + e₂) = hrsrRemVec Hset e₁ + hrsrRemVec Hset e₂ := by rfl

/-- Restriction of a binary error vector `e` to the highly reliable coordinates in `Hset`. -/
def hrsrHighVec (Hset : Finset (ι ⊕ ι)) (e : ι ⊕ ι → ZMod 2) : HRSRHigh Hset → ZMod 2 :=
  fun c ↦ e c.1

/-- Unapplied definitional equation for `hrsrHighVec`. -/
theorem hrsrHighVec_def (Hset : Finset (ι ⊕ ι)) (e : ι ⊕ ι → ZMod 2) :
    hrsrHighVec Hset e = fun c ↦ e c.1 := by rfl

/-- Evaluation of `hrsrHighVec` at a highly reliable coordinate. -/
@[simp] theorem hrsrHighVec_apply (Hset : Finset (ι ⊕ ι)) (e : ι ⊕ ι → ZMod 2)
    (c : HRSRHigh Hset) : hrsrHighVec Hset e c = e c.1 := by rfl

/-- Restricting the zero vector to highly reliable coordinates yields zero. -/
@[simp] theorem hrsrHighVec_zero (Hset : Finset (ι ⊕ ι)) : hrsrHighVec Hset 0 = 0 := by rfl

/-- Restriction to highly reliable coordinates is additive. -/
@[simp] theorem hrsrHighVec_add (Hset : Finset (ι ⊕ ι)) (e₁ e₂ : ι ⊕ ι → ZMod 2) :
    hrsrHighVec Hset (e₁ + e₂) = hrsrHighVec Hset e₁ + hrsrHighVec Hset e₂ := by rfl

section DecidableCol

variable [DecidableEq ι]

/-- Column partition equivalence splitting `ι ⊕ ι` into remaining columns `HRSRRem Hset`
followed by highly reliable columns `HRSRHigh Hset`. -/
def hrsrColEquiv (Hset : Finset (ι ⊕ ι)) : HRSRRem Hset ⊕ HRSRHigh Hset ≃ ι ⊕ ι where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun c := if hc : c ∈ Hset then Sum.inr ⟨c, hc⟩ else Sum.inl ⟨c, hc⟩
  left_inv x := by rcases x with ⟨c, hc⟩ | ⟨c, hc⟩ <;> simp [hc]
  right_inv c := by by_cases hc : c ∈ Hset <;> simp [hc]

/-- Evaluation of `hrsrColEquiv` on a remaining column index. -/
@[simp] theorem hrsrColEquiv_inl (Hset : Finset (ι ⊕ ι)) (c : HRSRRem Hset) :
    hrsrColEquiv Hset (Sum.inl c) = c.1 := by rfl

/-- Evaluation of `hrsrColEquiv` on a highly reliable column index. -/
@[simp] theorem hrsrColEquiv_inr (Hset : Finset (ι ⊕ ι)) (c : HRSRHigh Hset) :
    hrsrColEquiv Hset (Sum.inr c) = c.1 := by rfl

/-- Inverse evaluation of `hrsrColEquiv` on a coordinate outside `Hset`. -/
theorem hrsrColEquiv_symm_of_notMem (Hset : Finset (ι ⊕ ι)) {c : ι ⊕ ι} (hc : c ∉ Hset) :
    (hrsrColEquiv Hset).symm c = Sum.inl ⟨c, hc⟩ :=
  (hrsrColEquiv Hset).symm_apply_eq.mpr rfl

/-- Inverse evaluation of `hrsrColEquiv` on a coordinate inside `Hset`. -/
theorem hrsrColEquiv_symm_of_mem (Hset : Finset (ι ⊕ ι)) {c : ι ⊕ ι} (hc : c ∈ Hset) :
    (hrsrColEquiv Hset).symm c = Sum.inr ⟨c, hc⟩ :=
  (hrsrColEquiv Hset).symm_apply_eq.mpr rfl

/-- Cardinality of the remaining coordinate subtype equals `2 * Fintype.card ι - Hset.card`. -/
theorem card_hrsrRem [Fintype ι] (Hset : Finset (ι ⊕ ι)) :
    Fintype.card (HRSRRem Hset) = 2 * Fintype.card ι - Hset.card := by
  have hsum :
      Fintype.card (HRSRRem Hset) + Fintype.card (HRSRHigh Hset) = 2 * Fintype.card ι := by
    have h := Fintype.card_congr (hrsrColEquiv Hset)
    simp only [Fintype.card_sum] at h
    omega
  rw [card_hrsrHigh] at hsum
  omega

/-- Reassembles a remaining-bit vector `e'` and highly reliable vector `eH` into a full binary
error vector on `ι ⊕ ι` via `(hrsrColEquiv Hset).symm`. -/
def hrsrLift (Hset : Finset (ι ⊕ ι)) (e' : HRSRRem Hset → ZMod 2)
    (eH : HRSRHigh Hset → ZMod 2) : ι ⊕ ι → ZMod 2 :=
  fun c ↦ Sum.elim e' eH ((hrsrColEquiv Hset).symm c)

/-- Unapplied definitional equation for `hrsrLift`. -/
theorem hrsrLift_def (Hset : Finset (ι ⊕ ι)) (e' : HRSRRem Hset → ZMod 2)
    (eH : HRSRHigh Hset → ZMod 2) :
    hrsrLift Hset e' eH = fun c ↦ Sum.elim e' eH ((hrsrColEquiv Hset).symm c) := by rfl

/-- Evaluation of `hrsrLift` at a coordinate `c : ι ⊕ ι`. -/
@[simp] theorem hrsrLift_apply (Hset : Finset (ι ⊕ ι)) (e' : HRSRRem Hset → ZMod 2)
    (eH : HRSRHigh Hset → ZMod 2) (c : ι ⊕ ι) :
    hrsrLift Hset e' eH c = Sum.elim e' eH ((hrsrColEquiv Hset).symm c) := by rfl

/-- Evaluation of `hrsrLift` at a coordinate outside `Hset`. -/
theorem hrsrLift_of_notMem (Hset : Finset (ι ⊕ ι)) (e' : HRSRRem Hset → ZMod 2)
    (eH : HRSRHigh Hset → ZMod 2) {c : ι ⊕ ι} (hc : c ∉ Hset) :
    hrsrLift Hset e' eH c = e' ⟨c, hc⟩ := by
  rw [hrsrLift_apply, hrsrColEquiv_symm_of_notMem Hset hc, Sum.elim_inl]

/-- Evaluation of `hrsrLift` at a coordinate inside `Hset`. -/
theorem hrsrLift_of_mem (Hset : Finset (ι ⊕ ι)) (e' : HRSRRem Hset → ZMod 2)
    (eH : HRSRHigh Hset → ZMod 2) {c : ι ⊕ ι} (hc : c ∈ Hset) :
    hrsrLift Hset e' eH c = eH ⟨c, hc⟩ := by
  rw [hrsrLift_apply, hrsrColEquiv_symm_of_mem Hset hc, Sum.elim_inr]

/-- Zero-extended lift of a remaining-coordinate vector `g'`, placing `0` on every highly
reliable coordinate in `Hset`. -/
def hrsrZeroLift (Hset : Finset (ι ⊕ ι)) (g' : HRSRRem Hset → ZMod 2) : ι ⊕ ι → ZMod 2 :=
  hrsrLift Hset g' 0

/-- Unapplied definitional equation for `hrsrZeroLift`. -/
theorem hrsrZeroLift_def (Hset : Finset (ι ⊕ ι)) (g' : HRSRRem Hset → ZMod 2) :
    hrsrZeroLift Hset g' = hrsrLift Hset g' 0 := by rfl

/-- Evaluation of `hrsrZeroLift` at a coordinate `c : ι ⊕ ι`. -/
@[simp] theorem hrsrZeroLift_apply (Hset : Finset (ι ⊕ ι)) (g' : HRSRRem Hset → ZMod 2)
    (c : ι ⊕ ι) : hrsrZeroLift Hset g' c = Sum.elim g' 0 ((hrsrColEquiv Hset).symm c) := by rfl

/-- Restricting a lifted vector to remaining coordinates recovers `e'`. -/
@[simp] theorem hrsrRemVec_hrsrLift (Hset : Finset (ι ⊕ ι)) (e' : HRSRRem Hset → ZMod 2)
    (eH : HRSRHigh Hset → ZMod 2) : hrsrRemVec Hset (hrsrLift Hset e' eH) = e' := by
  ext c; rw [hrsrRemVec_apply, hrsrLift_of_notMem Hset e' eH c.2]

/-- Restricting a lifted vector to highly reliable coordinates recovers `eH`. -/
@[simp] theorem hrsrHighVec_hrsrLift (Hset : Finset (ι ⊕ ι)) (e' : HRSRRem Hset → ZMod 2)
    (eH : HRSRHigh Hset → ZMod 2) : hrsrHighVec Hset (hrsrLift Hset e' eH) = eH := by
  ext c; rw [hrsrHighVec_apply, hrsrLift_of_mem Hset e' eH c.2]

/-- Restricting a zero-lifted vector to remaining coordinates recovers `g'`. -/
@[simp] theorem hrsrRemVec_hrsrZeroLift (Hset : Finset (ι ⊕ ι)) (g' : HRSRRem Hset → ZMod 2) :
    hrsrRemVec Hset (hrsrZeroLift Hset g') = g' := by
  rw [hrsrZeroLift_def, hrsrRemVec_hrsrLift]

/-- Restricting a zero-lifted vector to highly reliable coordinates yields zero. -/
@[simp] theorem hrsrHighVec_hrsrZeroLift (Hset : Finset (ι ⊕ ι)) (g' : HRSRRem Hset → ZMod 2) :
    hrsrHighVec Hset (hrsrZeroLift Hset g') = 0 := by
  rw [hrsrZeroLift_def, hrsrHighVec_hrsrLift]

/-- Reassembling the remaining and highly reliable restrictions of `e` recovers `e`. -/
@[simp] theorem hrsrLift_rem_high (Hset : Finset (ι ⊕ ι)) (e : ι ⊕ ι → ZMod 2) :
    hrsrLift Hset (hrsrRemVec Hset e) (hrsrHighVec Hset e) = e := by
  ext c
  by_cases hc : c ∈ Hset
  · rw [hrsrLift_of_mem Hset _ _ hc, hrsrHighVec_apply]
  · rw [hrsrLift_of_notMem Hset _ _ hc, hrsrRemVec_apply]

/-- Lifting zero remaining and highly reliable parts yields zero. -/
@[simp] theorem hrsrLift_zero (Hset : Finset (ι ⊕ ι)) : hrsrLift Hset 0 0 = 0 := by
  ext c; rw [hrsrLift_apply]; cases (hrsrColEquiv Hset).symm c <;> rfl

/-- Lifting is additive in both components. -/
theorem hrsrLift_add (Hset : Finset (ι ⊕ ι)) (e'₁ e'₂ : HRSRRem Hset → ZMod 2)
    (eH₁ eH₂ : HRSRHigh Hset → ZMod 2) :
    hrsrLift Hset (e'₁ + e'₂) (eH₁ + eH₂) =
      hrsrLift Hset e'₁ eH₁ + hrsrLift Hset e'₂ eH₂ := by
  ext c
  rw [Pi.add_apply, hrsrLift_apply, hrsrLift_apply, hrsrLift_apply]
  cases (hrsrColEquiv Hset).symm c <;> rfl

/-- Adding a remaining-coordinate shift `g'` inside `hrsrLift` adds `hrsrZeroLift Hset g'` to
the lifted full vector. -/
@[simp] theorem hrsrLift_add_zeroLift (Hset : Finset (ι ⊕ ι)) (e' g' : HRSRRem Hset → ZMod 2)
    (eH : HRSRHigh Hset → ZMod 2) :
    hrsrLift Hset (e' + g') eH = hrsrLift Hset e' eH + hrsrZeroLift Hset g' := by
  rw [hrsrZeroLift_def, ← hrsrLift_add, add_zero]

/-- Zero-lifting the zero vector yields zero. -/
@[simp] theorem hrsrZeroLift_zero (Hset : Finset (ι ⊕ ι)) : hrsrZeroLift Hset 0 = 0 := by
  rw [hrsrZeroLift_def, hrsrLift_zero]

/-- Zero-lifting is additive. -/
@[simp] theorem hrsrZeroLift_add (Hset : Finset (ι ⊕ ι)) (g'₁ g'₂ : HRSRRem Hset → ZMod 2) :
    hrsrZeroLift Hset (g'₁ + g'₂) = hrsrZeroLift Hset g'₁ + hrsrZeroLift Hset g'₂ := by
  rw [hrsrZeroLift_def, hrsrZeroLift_def, hrsrZeroLift_def, ← hrsrLift_add, add_zero]

/-- Zero-lifting commutes with scalar multiplication. -/
@[simp] theorem hrsrZeroLift_smul (Hset : Finset (ι ⊕ ι)) (a : ZMod 2)
    (g' : HRSRRem Hset → ZMod 2) : hrsrZeroLift Hset (a • g') = a • hrsrZeroLift Hset g' := by
  ext c
  rw [Pi.smul_apply, hrsrZeroLift_apply, hrsrZeroLift_apply]
  cases (hrsrColEquiv Hset).symm c <;> simp

/-- Zero-lifting commutes with finite sums. -/
theorem hrsrZeroLift_sum {α : Type*} (Hset : Finset (ι ⊕ ι)) (s : Finset α)
    (f : α → HRSRRem Hset → ZMod 2) :
    hrsrZeroLift Hset (∑ a ∈ s, f a) = ∑ a ∈ s, hrsrZeroLift Hset (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Lifting is injective as a function of the pair `(e', eH)`. -/
theorem hrsrLift_injective (Hset : Finset (ι ⊕ ι)) :
    Function.Injective (Function.uncurry (hrsrLift Hset)) := by
  rintro ⟨e'₁, eH₁⟩ ⟨e'₂, eH₂⟩ h
  exact Prod.ext
    (by simpa only [Function.uncurry, hrsrRemVec_hrsrLift] using congrArg (hrsrRemVec Hset) h)
    (by simpa only [Function.uncurry, hrsrHighVec_hrsrLift] using congrArg (hrsrHighVec Hset) h)

/-- Zero-lifting is injective. -/
theorem hrsrZeroLift_injective (Hset : Finset (ι ⊕ ι)) :
    Function.Injective (hrsrZeroLift Hset) := by
  intro g'₁ g'₂ h
  simpa only [hrsrRemVec_hrsrZeroLift] using congrArg (hrsrRemVec Hset) h

/-- The Hamming weight of a lifted vector is the sum of the weights of its two parts. -/
@[simp] theorem hammingNorm_hrsrLift [Fintype ι] (Hset : Finset (ι ⊕ ι))
    (e' : HRSRRem Hset → ZMod 2) (eH : HRSRHigh Hset → ZMod 2) :
    hammingNorm (hrsrLift Hset e' eH) = hammingNorm e' + hammingNorm eH := by
  simp only [hammingNorm, Finset.card_filter, hrsrLift_apply]
  rw [← Equiv.sum_comp (hrsrColEquiv Hset), Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

/-- Zero-lifting preserves Hamming weight exactly. -/
@[simp] theorem hammingNorm_hrsrZeroLift [Fintype ι] (Hset : Finset (ι ⊕ ι))
    (g' : HRSRRem Hset → ZMod 2) :
    hammingNorm (hrsrZeroLift Hset g') = hammingNorm g' := by
  rw [hrsrZeroLift_def, hammingNorm_hrsrLift, hammingNorm_zero, add_zero]

end DecidableCol

end ColPartition

section RowAndBlock

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

/-- Parity-check rows whose support in `Q.syndromeMatrix` lies entirely inside `Hset`,
corresponding to the `[0 | C]` rows touching only highly reliable coordinates. -/
def hrsrHighRowSet (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι)) : Finset ρ :=
  @Finset.filter ρ (fun r ↦ ∀ c, c ∉ Hset → Q.syndromeMatrix r c = 0)
    (fun _ ↦ @Fintype.decidableForallFintype _ _
      (fun _ ↦ @instDecidableForall _ _ inferInstance (ZMod.decidableEq 2 _ _)) _)
    Finset.univ

/-- Membership characterization for `hrsrHighRowSet`. -/
theorem mem_hrsrHighRowSet_iff (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) {r : ρ} :
    r ∈ hrsrHighRowSet Q Hset ↔ ∀ c, c ∉ Hset → Q.syndromeMatrix r c = 0 := by
  rw [hrsrHighRowSet, @Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ r, h⟩⟩

/-- An active row has at least one nonzero entry on the remaining coordinates outside `Hset`. -/
theorem notMem_hrsrHighRowSet_iff (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) {r : ρ} :
    r ∉ hrsrHighRowSet Q Hset ↔ ∃ c, c ∉ Hset ∧ Q.syndromeMatrix r c ≠ 0 := by
  rw [mem_hrsrHighRowSet_iff]; push Not; rfl

/-- Subtype of active parity-check rows interacting with at least one remaining coordinate. -/
abbrev HRSRActiveRow (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι)) : Type _ :=
  {r : ρ // r ∉ hrsrHighRowSet Q Hset}

/-- Subtype of parity-check rows interacting solely with highly reliable coordinates. -/
abbrev HRSRHighRow (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι)) : Type _ :=
  {r : ρ // r ∈ hrsrHighRowSet Q Hset}

/-- Row partition equivalence splitting `ρ` into active rows `HRSRActiveRow Q Hset` followed by
high-only rows `HRSRHighRow Q Hset`. -/
def hrsrRowEquiv [DecidableEq ρ] (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι)) :
    HRSRActiveRow Q Hset ⊕ HRSRHighRow Q Hset ≃ ρ where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun r := if hr : r ∈ hrsrHighRowSet Q Hset then Sum.inr ⟨r, hr⟩ else Sum.inl ⟨r, hr⟩
  left_inv x := by rcases x with ⟨r, hr⟩ | ⟨r, hr⟩ <;> simp [hr]
  right_inv r := by by_cases hr : r ∈ hrsrHighRowSet Q Hset <;> simp [hr]

/-- Evaluation of `hrsrRowEquiv` on an active row index. -/
@[simp] theorem hrsrRowEquiv_inl [DecidableEq ρ] (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) (r : HRSRActiveRow Q Hset) :
    hrsrRowEquiv Q Hset (Sum.inl r) = r.1 := by rfl

/-- Evaluation of `hrsrRowEquiv` on a high-only row index. -/
@[simp] theorem hrsrRowEquiv_inr [DecidableEq ρ] (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) (r : HRSRHighRow Q Hset) :
    hrsrRowEquiv Q Hset (Sum.inr r) = r.1 := by rfl

/-- Inverse evaluation of `hrsrRowEquiv` on an active row. -/
theorem hrsrRowEquiv_symm_of_notMem [DecidableEq ρ] (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) {r : ρ} (hr : r ∉ hrsrHighRowSet Q Hset) :
    (hrsrRowEquiv Q Hset).symm r = Sum.inl ⟨r, hr⟩ :=
  (hrsrRowEquiv Q Hset).symm_apply_eq.mpr rfl

/-- Inverse evaluation of `hrsrRowEquiv` on a high-only row. -/
theorem hrsrRowEquiv_symm_of_mem [DecidableEq ρ] (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) {r : ρ} (hr : r ∈ hrsrHighRowSet Q Hset) :
    (hrsrRowEquiv Q Hset).symm r = Sum.inr ⟨r, hr⟩ :=
  (hrsrRowEquiv Q Hset).symm_apply_eq.mpr rfl

/-- Cardinality of the high-only row subtype equals `(hrsrHighRowSet Q Hset).card`. -/
theorem card_hrsrHighRow (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι)) :
    Fintype.card (HRSRHighRow Q Hset) = (hrsrHighRowSet Q Hset).card :=
  Fintype.card_coe (hrsrHighRowSet Q Hset)

/-- Cardinality of the active row subtype equals
`Fintype.card ρ - (hrsrHighRowSet Q Hset).card`. -/
theorem card_hrsrActiveRow [DecidableEq ρ] (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) :
    Fintype.card (HRSRActiveRow Q Hset) = Fintype.card ρ - (hrsrHighRowSet Q Hset).card := by
  have hsum :
      Fintype.card (HRSRActiveRow Q Hset) + Fintype.card (HRSRHighRow Q Hset) =
        Fintype.card ρ := by
    simpa only [Fintype.card_sum] using Fintype.card_congr (hrsrRowEquiv Q Hset)
  rw [card_hrsrHighRow] at hsum
  omega

/-- Reduced syndrome check matrix $\tilde{H}$ restricted to active rows and remaining columns. -/
def hrsrReducedMatrix (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι)) :
    Matrix (HRSRActiveRow Q Hset) (HRSRRem Hset) (ZMod 2) :=
  fun r c ↦ Q.syndromeMatrix r.1 c.1

/-- Unapplied definitional equation for `hrsrReducedMatrix`. -/
theorem hrsrReducedMatrix_def (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι)) :
    hrsrReducedMatrix Q Hset = fun r c ↦ Q.syndromeMatrix r.1 c.1 := by rfl

/-- Entry evaluation for `hrsrReducedMatrix`. -/
@[simp] theorem hrsrReducedMatrix_apply (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) (r : HRSRActiveRow Q Hset) (c : HRSRRem Hset) :
    hrsrReducedMatrix Q Hset r c = Q.syndromeMatrix r.1 c.1 := by rfl

/-- Cross-coupling block matrix $B$ restricted to active rows and highly reliable columns. -/
def hrsrCrossMatrix (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι)) :
    Matrix (HRSRActiveRow Q Hset) (HRSRHigh Hset) (ZMod 2) :=
  fun r c ↦ Q.syndromeMatrix r.1 c.1

/-- Unapplied definitional equation for `hrsrCrossMatrix`. -/
theorem hrsrCrossMatrix_def (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι)) :
    hrsrCrossMatrix Q Hset = fun r c ↦ Q.syndromeMatrix r.1 c.1 := by rfl

/-- Entry evaluation for `hrsrCrossMatrix`. -/
@[simp] theorem hrsrCrossMatrix_apply (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) (r : HRSRActiveRow Q Hset) (c : HRSRHigh Hset) :
    hrsrCrossMatrix Q Hset r c = Q.syndromeMatrix r.1 c.1 := by rfl

/-- High-only parity-check block matrix $C$ on high-only rows and highly reliable columns. -/
def hrsrHighMatrix (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι)) :
    Matrix (HRSRHighRow Q Hset) (HRSRHigh Hset) (ZMod 2) :=
  fun r c ↦ Q.syndromeMatrix r.1 c.1

/-- Unapplied definitional equation for `hrsrHighMatrix`. -/
theorem hrsrHighMatrix_def (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι)) :
    hrsrHighMatrix Q Hset = fun r c ↦ Q.syndromeMatrix r.1 c.1 := by rfl

/-- Entry evaluation for `hrsrHighMatrix`. -/
@[simp] theorem hrsrHighMatrix_apply (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) (r : HRSRHighRow Q Hset) (c : HRSRHigh Hset) :
    hrsrHighMatrix Q Hset r c = Q.syndromeMatrix r.1 c.1 := by rfl

/-- Exact upper block-triangular decomposition of the permuted syndrome matrix
`Q.syndromeMatrix` into `[H̃ B; 0 C]` under `hrsrRowEquiv` and `hrsrColEquiv`. -/
theorem hrsr_block_eq [DecidableEq ρ] (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) :
    Q.syndromeMatrix.submatrix (hrsrRowEquiv Q Hset) (hrsrColEquiv Hset) =
      Matrix.fromBlocks (hrsrReducedMatrix Q Hset) (hrsrCrossMatrix Q Hset)
        0 (hrsrHighMatrix Q Hset) := by
  ext (r | r) (c | c)
  · simp
  · simp
  · simp only [Matrix.submatrix_apply, hrsrRowEquiv_inr, hrsrColEquiv_inl,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact (mem_hrsrHighRowSet_iff Q Hset).mp r.2 c.1 c.2
  · simp

/-- Restriction of a syndrome vector `s` to the active rows `HRSRActiveRow Q Hset`. -/
def hrsrActiveSyndrome (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    (s : ρ → ZMod 2) : HRSRActiveRow Q Hset → ZMod 2 :=
  fun r ↦ s r.1

/-- Unapplied definitional equation for `hrsrActiveSyndrome`. -/
theorem hrsrActiveSyndrome_def (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    (s : ρ → ZMod 2) : hrsrActiveSyndrome Q Hset s = fun r ↦ s r.1 := by rfl

/-- Evaluation of `hrsrActiveSyndrome` at an active row. -/
@[simp] theorem hrsrActiveSyndrome_apply (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) (s : ρ → ZMod 2) (r : HRSRActiveRow Q Hset) :
    hrsrActiveSyndrome Q Hset s r = s r.1 := by rfl

/-- Active syndrome restriction of the zero syndrome is zero. -/
@[simp] theorem hrsrActiveSyndrome_zero (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) : hrsrActiveSyndrome Q Hset 0 = 0 := by rfl

/-- Active syndrome restriction is additive. -/
@[simp] theorem hrsrActiveSyndrome_add (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) (s₁ s₂ : ρ → ZMod 2) :
    hrsrActiveSyndrome Q Hset (s₁ + s₂) =
      hrsrActiveSyndrome Q Hset s₁ + hrsrActiveSyndrome Q Hset s₂ := by rfl

/-- Restriction of a syndrome vector `s` to the high-only rows `HRSRHighRow Q Hset`. -/
def hrsrHighSyndrome (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    (s : ρ → ZMod 2) : HRSRHighRow Q Hset → ZMod 2 :=
  fun r ↦ s r.1

/-- Unapplied definitional equation for `hrsrHighSyndrome`. -/
theorem hrsrHighSyndrome_def (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    (s : ρ → ZMod 2) : hrsrHighSyndrome Q Hset s = fun r ↦ s r.1 := by rfl

/-- Evaluation of `hrsrHighSyndrome` at a high-only row. -/
@[simp] theorem hrsrHighSyndrome_apply (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) (s : ρ → ZMod 2) (r : HRSRHighRow Q Hset) :
    hrsrHighSyndrome Q Hset s r = s r.1 := by rfl

/-- High-only syndrome restriction of the zero syndrome is zero. -/
@[simp] theorem hrsrHighSyndrome_zero (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) : hrsrHighSyndrome Q Hset 0 = 0 := by rfl

/-- High-only syndrome restriction is additive. -/
@[simp] theorem hrsrHighSyndrome_add (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) (s₁ s₂ : ρ → ZMod 2) :
    hrsrHighSyndrome Q Hset (s₁ + s₂) =
      hrsrHighSyndrome Q Hset s₁ + hrsrHighSyndrome Q Hset s₂ := by rfl

/-- Reduced syndrome $\tilde{s} = s'' - B (e^H)^\top$ on active rows after subtracting the
contribution of the fixed highly reliable coordinates `e^H`. -/
def hrsrReducedSyndrome (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) : HRSRActiveRow Q Hset → ZMod 2 :=
  hrsrActiveSyndrome Q Hset s - hrsrCrossMatrix Q Hset *ᵥ hrsrHighVec Hset e

/-- Unapplied definitional equation for `hrsrReducedSyndrome`. -/
theorem hrsrReducedSyndrome_def (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) :
    hrsrReducedSyndrome Q Hset s e =
      hrsrActiveSyndrome Q Hset s - hrsrCrossMatrix Q Hset *ᵥ hrsrHighVec Hset e := by rfl

/-- Evaluation of `hrsrReducedSyndrome` at an active row. -/
@[simp] theorem hrsrReducedSyndrome_apply (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2)
    (r : HRSRActiveRow Q Hset) :
    hrsrReducedSyndrome Q Hset s e r =
      s r.1 - (hrsrCrossMatrix Q Hset *ᵥ hrsrHighVec Hset e) r := by rfl

/-- The reduced syndrome of zero syndrome and zero hard-decision vector is zero. -/
@[simp] theorem hrsrReducedSyndrome_zero (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) : hrsrReducedSyndrome Q Hset 0 0 = 0 := by
  rw [hrsrReducedSyndrome_def, hrsrActiveSyndrome_zero, hrsrHighVec_zero,
    Matrix.mulVec_zero, sub_zero]

end RowAndBlock

/-! ### Section 3: HRSR Execution, Exact Soundness, and Kernel Lifting (`alg:RSR` Step 3,
`eq:reduced_syndrome`, L653–723) -/

section ExecutionAndSoundness

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

/-- High-only parity-check consistency condition $s^H = C (e^H)^\top$ on the rows touching only
highly reliable coordinates. -/
def HRSRConsistent (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) : Prop :=
  hrsrHighSyndrome Q Hset s = hrsrHighMatrix Q Hset *ᵥ hrsrHighVec Hset e

/-- Definitional equivalence for `HRSRConsistent`. -/
theorem hrsrConsistent_iff (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) :
    HRSRConsistent Q Hset s e ↔
      hrsrHighSyndrome Q Hset s = hrsrHighMatrix Q Hset *ᵥ hrsrHighVec Hset e := Iff.rfl

/-- Solvability of the reduced linear system $\tilde{H} (\hat{e}')^\top = \tilde{s}$ on the
remaining coordinates outside `Hset`. -/
def HRSRSolvable (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) : Prop :=
  ∃ e' : HRSRRem Hset → ZMod 2,
    hrsrReducedMatrix Q Hset *ᵥ e' = hrsrReducedSyndrome Q Hset s e

/-- Definitional equivalence for `HRSRSolvable`. -/
theorem hrsrSolvable_iff (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) :
    HRSRSolvable Q Hset s e ↔
      ∃ e' : HRSRRem Hset → ZMod 2,
        hrsrReducedMatrix Q Hset *ᵥ e' = hrsrReducedSyndrome Q Hset s e := Iff.rfl

/-- Combined HRSR success predicate requiring both high-row consistency and solvability of the
reduced linear system. -/
def HRSRSucceeds (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) : Prop :=
  HRSRConsistent Q Hset s e ∧ HRSRSolvable Q Hset s e

/-- Definitional equivalence for `HRSRSucceeds`. -/
theorem hrsrSucceeds_iff (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) :
    HRSRSucceeds Q Hset s e ↔ HRSRConsistent Q Hset s e ∧ HRSRSolvable Q Hset s e := Iff.rfl

/-- Output data returned by HRSR upon success: reduced syndrome $\tilde{s}$, reduced check
matrix $\tilde{H}$, fixed highly reliable bit values $e^H$, and column partition equivalence
$\sigma^{-1}$. -/
@[ext]
structure HRSRResult (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι)) where
  /-- Reduced syndrome vector on active rows. -/
  reducedSyndrome : HRSRActiveRow Q Hset → ZMod 2
  /-- Reduced parity-check matrix on active rows and remaining columns. -/
  reducedMatrix : Matrix (HRSRActiveRow Q Hset) (HRSRRem Hset) (ZMod 2)
  /-- Fixed hard-decision values on highly reliable coordinates. -/
  highBits : HRSRHigh Hset → ZMod 2
  /-- Column equivalence pairing remaining and highly reliable coordinates with `ι ⊕ ι`. -/
  colEquiv : HRSRRem Hset ⊕ HRSRHigh Hset ≃ ι ⊕ ι

/-- Executable option-valued HRSR procedure returning `some` with the reduced system when both
high-row consistency and reduced-system solvability hold, and `none` otherwise. -/
noncomputable def hrsrRun (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) : Option (HRSRResult Q Hset) := by
  classical
  exact if HRSRConsistent Q Hset s e then
    if HRSRSolvable Q Hset s e then
      some (HRSRResult.mk (hrsrReducedSyndrome Q Hset s e) (hrsrReducedMatrix Q Hset)
        (hrsrHighVec Hset e) (hrsrColEquiv Hset))
    else none
  else none

/-- When HRSR succeeds, `hrsrRun` returns `some` with the reduced syndrome, reduced matrix,
fixed highly reliable bits, and column equivalence. -/
theorem hrsrRun_of_succeeds {Q : QuantumCode.StabilizerCode ι ρ} {Hset : Finset (ι ⊕ ι)}
    {s : ρ → ZMod 2} {e : ι ⊕ ι → ZMod 2} (h : HRSRSucceeds Q Hset s e) :
    hrsrRun Q Hset s e =
      some (HRSRResult.mk (hrsrReducedSyndrome Q Hset s e) (hrsrReducedMatrix Q Hset)
        (hrsrHighVec Hset e) (hrsrColEquiv Hset)) := by
  classical
  rcases (hrsrSucceeds_iff Q Hset s e).mp h with ⟨hC, hS⟩
  change (if HRSRConsistent Q Hset s e then
      if HRSRSolvable Q Hset s e then
        some (HRSRResult.mk (hrsrReducedSyndrome Q Hset s e) (hrsrReducedMatrix Q Hset)
          (hrsrHighVec Hset e) (hrsrColEquiv Hset))
      else none
    else none) = _
  simp [hC, hS]

/-- When HRSR fails, `hrsrRun` returns `none`. -/
theorem hrsrRun_of_not_succeeds {Q : QuantumCode.StabilizerCode ι ρ} {Hset : Finset (ι ⊕ ι)}
    {s : ρ → ZMod 2} {e : ι ⊕ ι → ZMod 2} (h : ¬ HRSRSucceeds Q Hset s e) :
    hrsrRun Q Hset s e = none := by
  classical
  change (if HRSRConsistent Q Hset s e then
      if HRSRSolvable Q Hset s e then
        some (HRSRResult.mk (hrsrReducedSyndrome Q Hset s e) (hrsrReducedMatrix Q Hset)
          (hrsrHighVec Hset e) (hrsrColEquiv Hset))
      else none
    else none) = none
  by_cases hC : HRSRConsistent Q Hset s e
  · have hS : ¬ HRSRSolvable Q Hset s e := fun hS ↦ h ⟨hC, hS⟩
    simp [hC, hS]
  · simp [hC]

/-- Exact characterization of when `hrsrRun` returns `some`. -/
@[simp] theorem hrsrRun_isSome_iff (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) :
    (hrsrRun Q Hset s e).isSome ↔ HRSRSucceeds Q Hset s e := by
  by_cases h : HRSRSucceeds Q Hset s e
  · rw [hrsrRun_of_succeeds h]; simp [h]
  · rw [hrsrRun_of_not_succeeds h]; simp [h]

/-- Exact characterization of `hrsrRun Q Hset s e = none`. -/
theorem hrsrRun_eq_none_iff (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) :
    hrsrRun Q Hset s e = none ↔ ¬ HRSRSucceeds Q Hset s e := by
  by_cases h : HRSRSucceeds Q Hset s e
  · rw [hrsrRun_of_succeeds h]; simp [h]
  · rw [hrsrRun_of_not_succeeds h]; simp [h]

private theorem syndrome_hrsrLift_rowEquiv [DecidableEq ρ]
    (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    (e' : HRSRRem Hset → ZMod 2) (eH : HRSRHigh Hset → ZMod 2)
    (a : HRSRActiveRow Q Hset ⊕ HRSRHighRow Q Hset) :
    Q.syndrome (hrsrLift Hset e' eH) (hrsrRowEquiv Q Hset a) =
      Sum.elim (hrsrReducedMatrix Q Hset *ᵥ e' + hrsrCrossMatrix Q Hset *ᵥ eH)
        (hrsrHighMatrix Q Hset *ᵥ eH) a := by
  rw [Q.syndrome_def]
  calc
    (Q.syndromeMatrix *ᵥ hrsrLift Hset e' eH) (hrsrRowEquiv Q Hset a)
        = ∑ b : HRSRRem Hset ⊕ HRSRHigh Hset,
            (Q.syndromeMatrix.submatrix (hrsrRowEquiv Q Hset) (hrsrColEquiv Hset)) a b *
              Sum.elim e' eH b := by
          simpa [Matrix.mulVec, dotProduct] using
            (Equiv.sum_comp (hrsrColEquiv Hset)
              (fun c ↦ Q.syndromeMatrix (hrsrRowEquiv Q Hset a) c *
                hrsrLift Hset e' eH c)).symm
    _ = (Matrix.fromBlocks (hrsrReducedMatrix Q Hset) (hrsrCrossMatrix Q Hset)
          0 (hrsrHighMatrix Q Hset) *ᵥ Sum.elim e' eH) a := by
        rw [hrsr_block_eq Q Hset]; rfl
    _ = Sum.elim (hrsrReducedMatrix Q Hset *ᵥ e' + hrsrCrossMatrix Q Hset *ᵥ eH)
          (hrsrHighMatrix Q Hset *ᵥ eH) a := by
        rw [Matrix.fromBlocks_mulVec]
        change Sum.elim (hrsrReducedMatrix Q Hset *ᵥ e' + hrsrCrossMatrix Q Hset *ᵥ eH)
          (0 *ᵥ e' + hrsrHighMatrix Q Hset *ᵥ eH) a = _
        simp

/-- Block evaluation of the syndrome of a lifted vector on an active row. -/
theorem syndrome_hrsrLift_active (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    (e' : HRSRRem Hset → ZMod 2) (eH : HRSRHigh Hset → ZMod 2) (r : HRSRActiveRow Q Hset) :
    Q.syndrome (hrsrLift Hset e' eH) r.1 =
      (hrsrReducedMatrix Q Hset *ᵥ e' + hrsrCrossMatrix Q Hset *ᵥ eH) r := by
  classical
  exact syndrome_hrsrLift_rowEquiv Q Hset e' eH (Sum.inl r)

/-- Block evaluation of the syndrome of a lifted vector on a high-only row. -/
theorem syndrome_hrsrLift_high (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    (e' : HRSRRem Hset → ZMod 2) (eH : HRSRHigh Hset → ZMod 2) (r : HRSRHighRow Q Hset) :
    Q.syndrome (hrsrLift Hset e' eH) r.1 = (hrsrHighMatrix Q Hset *ᵥ eH) r := by
  classical
  exact syndrome_hrsrLift_rowEquiv Q Hset e' eH (Sum.inr r)

/-- Exact syndrome equivalence for HRSR: a lifted error estimate matching `e` on `Hset` has
full syndrome `s` iff high-row consistency holds and `e'` solves the reduced linear system. -/
theorem hrsr_syndrome_iff (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) (e' : HRSRRem Hset → ZMod 2) :
    Q.syndrome (hrsrLift Hset e' (hrsrHighVec Hset e)) = s ↔
      HRSRConsistent Q Hset s e ∧
        hrsrReducedMatrix Q Hset *ᵥ e' = hrsrReducedSyndrome Q Hset s e := by
  classical
  constructor
  · intro hsyn
    refine ⟨?_, ?_⟩
    · rw [hrsrConsistent_iff]
      ext r
      rw [hrsrHighSyndrome_apply, ← syndrome_hrsrLift_high Q Hset e' (hrsrHighVec Hset e) r, hsyn]
    · rw [hrsrReducedSyndrome_def, eq_sub_iff_add_eq]
      ext r
      rw [hrsrActiveSyndrome_apply, ← syndrome_hrsrLift_active Q Hset e' (hrsrHighVec Hset e) r,
        hsyn]
  · rintro ⟨hC, hRed⟩
    rw [hrsrConsistent_iff] at hC
    rw [hrsrReducedSyndrome_def, eq_sub_iff_add_eq] at hRed
    ext r
    rw [← (hrsrRowEquiv Q Hset).apply_symm_apply r]
    rcases (hrsrRowEquiv Q Hset).symm r with rAct | rHigh
    · rw [hrsrRowEquiv_inl, syndrome_hrsrLift_active, hRed, hrsrActiveSyndrome_apply]
    · rw [hrsrRowEquiv_inr, syndrome_hrsrLift_high, ← hC, hrsrHighSyndrome_apply]

/-- HRSR succeeds iff there exists a full error vector with syndrome `s` agreeing with `e` on
every highly reliable coordinate in `Hset`. -/
theorem hrsr_succeeds_iff_exists_full_solution (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) :
    HRSRSucceeds Q Hset s e ↔
      ∃ eHat : ι ⊕ ι → ZMod 2, Q.syndrome eHat = s ∧ ∀ c ∈ Hset, eHat c = e c := by
  rw [hrsrSucceeds_iff, hrsrSolvable_iff]
  constructor
  · rintro ⟨hC, e', he'⟩
    refine ⟨hrsrLift Hset e' (hrsrHighVec Hset e),
      (hrsr_syndrome_iff Q Hset s e e').mpr ⟨hC, he'⟩, fun c hc ↦ ?_⟩
    rw [hrsrLift_of_mem Hset e' (hrsrHighVec Hset e) hc, hrsrHighVec_apply]
  · rintro ⟨eHat, hsyn, hagree⟩
    have hHigh : hrsrHighVec Hset eHat = hrsrHighVec Hset e := by
      ext c; exact hagree c.1 c.2
    have hEq : hrsrLift Hset (hrsrRemVec Hset eHat) (hrsrHighVec Hset e) = eHat := by
      rw [← hHigh, hrsrLift_rem_high]
    rw [← hEq] at hsyn
    obtain ⟨hC, hRed⟩ := (hrsr_syndrome_iff Q Hset s e (hrsrRemVec Hset eHat)).mp hsyn
    exact ⟨hC, hrsrRemVec Hset eHat, hRed⟩

/-- A zero-lifted vector lies in the normalizer subspace of `Q` iff it lies in the kernel of
the reduced check matrix `hrsrReducedMatrix Q Hset`. -/
theorem hrsrZeroLift_mem_normalizerSpace_iff (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) {g' : HRSRRem Hset → ZMod 2} :
    hrsrZeroLift Hset g' ∈ Q.normalizerSpace ↔ hrsrReducedMatrix Q Hset *ᵥ g' = 0 := by
  rw [Q.mem_normalizerSpace_iff, hrsrZeroLift_def, ← hrsrHighVec_zero Hset,
    hrsr_syndrome_iff Q Hset 0 0 g', hrsrConsistent_iff, hrsrHighSyndrome_zero,
    hrsrHighVec_zero, Matrix.mulVec_zero, hrsrReducedSyndrome_zero]
  simp

/-- Kernel lifting for HRSR: every vector in the kernel of the reduced matrix
`hrsrReducedMatrix Q Hset` zero-lifts to a vector in `Q.normalizerSpace` with identical
Hamming weight. -/
theorem hrsr_kernel_lift (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    {g' : HRSRRem Hset → ZMod 2} (hg' : hrsrReducedMatrix Q Hset *ᵥ g' = 0) :
    hrsrZeroLift Hset g' ∈ Q.normalizerSpace ∧
      hammingNorm (hrsrZeroLift Hset g') = hammingNorm g' :=
  ⟨(hrsrZeroLift_mem_normalizerSpace_iff Q Hset).mpr hg', hammingNorm_hrsrZeroLift Hset g'⟩

/-- Every order-`w` OSD candidate produced on the HRSR-reduced linear system lifts to a valid
solution of the full syndrome equation `Q.syndrome eHat = s`. -/
theorem hrsr_osd_lift_valid [DecidableEq ρ] (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) {s : ρ → ZMod 2} {e : ι ⊕ ι → ZMod 2}
    (hSucc : HRSRSucceeds Q Hset s e) {r' : ℕ}
    (D' : OSDDecomposition (hrsrReducedMatrix Q Hset) r') (w : ℕ)
    {c' : HRSRRem Hset → ZMod 2}
    (hc' : c' ∈ D'.osdCandidates (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e) w) :
    Q.syndrome (hrsrLift Hset c' (hrsrHighVec Hset e)) = s := by
  rcases (hrsrSucceeds_iff Q Hset s e).mp hSucc with ⟨hC, hSolv⟩
  have hvalid : hrsrReducedMatrix Q Hset *ᵥ c' = hrsrReducedSyndrome Q Hset s e :=
    D'.osdCandidates_valid hSolv (hrsrRemVec Hset e) w hc'
  exact (hrsr_syndrome_iff Q Hset s e c').mpr ⟨hC, hvalid⟩

/-- The lifted order-0 OSD output on the HRSR-reduced system matches the full syndrome `s`. -/
theorem hrsr_osd0_lift_valid [DecidableEq ρ] (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) {s : ρ → ZMod 2} {e : ι ⊕ ι → ZMod 2}
    (hSucc : HRSRSucceeds Q Hset s e) {r' : ℕ}
    (D' : OSDDecomposition (hrsrReducedMatrix Q Hset) r') :
    Q.syndrome
        (hrsrLift Hset (D'.osd0Output (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e))
          (hrsrHighVec Hset e)) = s :=
  hrsr_osd_lift_valid Q Hset hSucc D' 0
    (D'.osd0Output_mem_osdCandidates (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e) 0)

/-- Each bit-flip basis vector of an OSD decomposition of `hrsrReducedMatrix Q Hset` zero-lifts
to a normalizer vector of `Q` with identical Hamming weight. -/
theorem hrsr_osd_flipBasisVec_kernel_lift [DecidableEq ρ] (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) {r' : ℕ} (D' : OSDDecomposition (hrsrReducedMatrix Q Hset) r')
    (j : Fin (Fintype.card (HRSRRem Hset) - r')) :
    hrsrZeroLift Hset (D'.flipBasisVec j) ∈ Q.normalizerSpace ∧
      hammingNorm (hrsrZeroLift Hset (D'.flipBasisVec j)) = hammingNorm (D'.flipBasisVec j) :=
  hrsr_kernel_lift Q Hset (D'.flipBasisVec_mem_ker j)

/-- Lifting any OSD candidate on the HRSR-reduced system decomposes as the lifted OSD-0 output
plus the corresponding linear combination of zero-lifted bit-flip basis vectors. -/
theorem hrsr_osdCandidate_lift_eq_add_sum [DecidableEq ρ] (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2)
    {r' : ℕ} (D' : OSDDecomposition (hrsrReducedMatrix Q Hset) r')
    (flip : Fin (Fintype.card (HRSRRem Hset) - r') → ZMod 2) :
    hrsrLift Hset
        (D'.osdCandidate (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e) flip)
        (hrsrHighVec Hset e) =
      hrsrLift Hset (D'.osd0Output (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e))
        (hrsrHighVec Hset e) +
        ∑ j, flip j • hrsrZeroLift Hset (D'.flipBasisVec j) := by
  rw [D'.osdCandidate_eq_add_sum, hrsrLift_add_zeroLift, hrsrZeroLift_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hrsrZeroLift_smul]

end ExecutionAndSoundness

/-! ### Section 4: Candidate Budget and Effective OSD Order (`sec:RSR_OSD`, `eq:Gamma_osd_2`,
`eq:w_eff`, L1081–1105) -/

section EffectiveOrder

/-- Candidate budget $\Gamma$ for order-2 OSD on an $[[n, k]]$ code with $n + k$ reliable bits:
$\binom{n+k}{0} + \binom{n+k}{1} + \binom{n+k}{2}$. -/
def osd2Budget (n k : ℕ) : ℕ :=
  Nat.choose (n + k) 0 + Nat.choose (n + k) 1 + Nat.choose (n + k) 2

/-- Unapplied definitional equation for `osd2Budget`. -/
theorem osd2Budget_def :
    osd2Budget = fun n k ↦
      Nat.choose (n + k) 0 + Nat.choose (n + k) 1 + Nat.choose (n + k) 2 := by rfl

/-- Evaluation of `osd2Budget`. -/
@[simp] theorem osd2Budget_apply (n k : ℕ) :
    osd2Budget n k =
      Nat.choose (n + k) 0 + Nat.choose (n + k) 1 + Nat.choose (n + k) 2 := by rfl

/-- `osd2Budget n k` coincides with `osdWCandidateCount (n + k) 2`. -/
theorem osd2Budget_eq_osdWCandidateCount (n k : ℕ) :
    osd2Budget n k = osdWCandidateCount (n + k) 2 := by
  rw [osd2Budget_apply, osdWCandidateCount_apply]
  simp [Finset.sum_range_succ]

/-- The OSD-2 candidate budget is always at least `1`. -/
theorem one_le_osd2Budget (n k : ℕ) : 1 ≤ osd2Budget n k := by
  rw [osd2Budget_apply, Nat.choose_zero_right]; omega

/-- Closed-form identity `2 * osd2Budget n k = (n + k) * (n + k + 1) + 2`. -/
theorem two_mul_osd2Budget (n k : ℕ) :
    2 * osd2Budget n k = (n + k) * (n + k + 1) + 2 := by
  rw [osd2Budget_apply, Nat.choose_zero_right, Nat.choose_one_right]
  have hchoose : 2 * Nat.choose (n + k) 2 = (n + k) * (n + k - 1) := by
    have h := Nat.choose_succ_right_eq (n + k) 1
    rw [Nat.choose_one_right] at h
    linarith
  cases h : n + k with
  | zero => rw [h] at hchoose; simp
  | succ m =>
    rw [h] at hchoose
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub] at hchoose
    linarith

/-- Monotonicity of `osdWCandidateCount` in the number of reliable bits `N_rel`. -/
theorem osdWCandidateCount_mono_len {N₁ N₂ w : ℕ} (hN : N₁ ≤ N₂) :
    osdWCandidateCount N₁ w ≤ osdWCandidateCount N₂ w := by
  simp only [osdWCandidateCount_apply]
  exact Finset.sum_le_sum fun i _ ↦ Nat.choose_le_choose i hN

/-- Monotonicity of `osdWCandidateCount` in the decoding order `w`. -/
theorem osdWCandidateCount_mono_order {N w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) :
    osdWCandidateCount N w₁ ≤ osdWCandidateCount N w₂ := by
  simp only [osdWCandidateCount_apply]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hw 1))

/-- Every order-`w` candidate count is at least `1` (the zero flip pattern). -/
theorem one_le_osdWCandidateCount (N w : ℕ) : 1 ≤ osdWCandidateCount N w := by
  have h0 : osdWCandidateCount N 0 = 1 := by simp [osdWCandidateCount_apply]
  exact h0 ▸ osdWCandidateCount_mono_order (Nat.zero_le w)

/-- Largest OSD order `x ≤ N_rel` whose candidate count over `N_rel` reliable bits does not
exceed the candidate budget `Γ` (defaulting to `0` when `Γ = 0`). -/
def effectiveOrder (N_rel Γ : ℕ) : ℕ :=
  ((Finset.range (N_rel + 1)).filter fun x ↦ osdWCandidateCount N_rel x ≤ Γ).sup id

/-- Unapplied definitional equation for `effectiveOrder`. -/
theorem effectiveOrder_def :
    effectiveOrder = fun N_rel Γ ↦
      ((Finset.range (N_rel + 1)).filter fun x ↦ osdWCandidateCount N_rel x ≤ Γ).sup id := by
  rfl

/-- Evaluation of `effectiveOrder`. -/
theorem effectiveOrder_apply (N_rel Γ : ℕ) :
    effectiveOrder N_rel Γ =
      ((Finset.range (N_rel + 1)).filter fun x ↦ osdWCandidateCount N_rel x ≤ Γ).sup id := by
  rfl

/-- For zero candidate budget, `effectiveOrder` returns `0`. -/
@[simp] theorem effectiveOrder_zero_budget (N_rel : ℕ) : effectiveOrder N_rel 0 = 0 := by
  rw [effectiveOrder_apply]
  have hempty :
      ((Finset.range (N_rel + 1)).filter fun x ↦ osdWCandidateCount N_rel x ≤ 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _
    have h1 := one_le_osdWCandidateCount N_rel x
    omega
  rw [hempty, Finset.sup_empty]
  rfl

/-- The effective OSD order never exceeds the number of reliable bits `N_rel`. -/
theorem effectiveOrder_le (N_rel Γ : ℕ) : effectiveOrder N_rel Γ ≤ N_rel := by
  rw [effectiveOrder_apply]
  refine Finset.sup_le fun x hx ↦ ?_
  have hmem := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
  dsimp only [id]
  omega

/-- Whenever the candidate budget is at least `1`, the effective OSD order respects the budget
constraint `osdWCandidateCount N_rel (effectiveOrder N_rel Γ) ≤ Γ`. -/
theorem osdWCandidateCount_effectiveOrder_le {N_rel Γ : ℕ} (hΓ : 1 ≤ Γ) :
    osdWCandidateCount N_rel (effectiveOrder N_rel Γ) ≤ Γ := by
  let S : Finset ℕ :=
    (Finset.range (N_rel + 1)).filter fun x ↦ osdWCandidateCount N_rel x ≤ Γ
  have h0 : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos N_rel), ?_⟩
    simpa [osdWCandidateCount_apply] using hΓ
  obtain ⟨x, hxS, hxeq⟩ := Finset.exists_mem_eq_sup S ⟨0, h0⟩ id
  have heff : effectiveOrder N_rel Γ = x := by rw [effectiveOrder_apply]; exact hxeq
  rw [heff]
  exact (Finset.mem_filter.mp hxS).2

/-- Maximality of `effectiveOrder`: any order `x ≤ N_rel` within budget `Γ` is at most
`effectiveOrder N_rel Γ`. -/
theorem effectiveOrder_maximal {N_rel Γ x : ℕ} (hx : x ≤ N_rel)
    (h : osdWCandidateCount N_rel x ≤ Γ) : x ≤ effectiveOrder N_rel Γ := by
  rw [effectiveOrder_apply]
  have hxS : x ∈ (Finset.range (N_rel + 1)).filter fun y ↦ osdWCandidateCount N_rel y ≤ Γ :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hx), h⟩
  exact Finset.le_sup (f := id) hxS

/-- Exact natural-number count of reliable bits in the HRSR-reduced system when `v` bits are
removed, `m - m'` parity checks become high-only, and the reduced rank is
`r' = (n - k) - (m - m')`. Written as `n + k + (m - m') - v` to avoid natural-number truncation
when `v > n + k`. -/
theorem effectiveOrder_reduced_rel_count {n k m m' v r' : ℕ}
    (hv : v ≤ 2 * n) (hm : m' ≤ m) (hdiff : m - m' ≤ n - k) (hk : k ≤ n)
    (hr' : r' = (n - k) - (m - m')) (hr'_le : r' ≤ 2 * n - v) :
    (2 * n - v) - r' = n + k + (m - m') - v := by
  omega

/-- When additionally `v ≤ n + k`, the reduced reliable-bit count takes the form
`n + k - v + (m - m')`. -/
theorem effectiveOrder_reduced_rel_count_of_le {n k m m' v r' : ℕ}
    (hv : v ≤ 2 * n) (hv_nk : v ≤ n + k) (hm : m' ≤ m) (hdiff : m - m' ≤ n - k) (hk : k ≤ n)
    (hr' : r' = (n - k) - (m - m')) (hr'_le : r' ≤ 2 * n - v) :
    (2 * n - v) - r' = n + k - v + (m - m') := by
  omega

/-- Integer form of the reduced reliable-bit count identity matching `n + k - v + (m - m')`
without requiring `v ≤ n + k`. -/
theorem effectiveOrder_reduced_rel_count_int {n k m m' v r' : ℕ}
    (hv : v ≤ 2 * n) (hm : m' ≤ m) (hdiff : m - m' ≤ n - k) (hk : k ≤ n)
    (hr' : r' = (n - k) - (m - m')) (hr'_le : r' ≤ 2 * n - v) :
    (((2 * n - v) - r' : ℕ) : ℤ) = (n : ℤ) + k - v + (m - m') := by
  omega

/-- Under the reduced-rank relation `r' = (n - k) - (m - m')`, the effective OSD order on the
`(2n - v) - r'` remaining reliable bits equals `effectiveOrder (n + k + (m - m') - v) Γ`. -/
theorem effectiveOrder_reduced_eq {n k m m' v r' : ℕ} (Γ : ℕ)
    (hv : v ≤ 2 * n) (hm : m' ≤ m) (hdiff : m - m' ≤ n - k) (hk : k ≤ n)
    (hr' : r' = (n - k) - (m - m')) (hr'_le : r' ≤ 2 * n - v) :
    effectiveOrder ((2 * n - v) - r') Γ = effectiveOrder (n + k + (m - m') - v) Γ := by
  rw [effectiveOrder_reduced_rel_count hv hm hdiff hk hr' hr'_le]

/-- Enlarging the candidate budget can only increase the effective OSD order. -/
theorem effectiveOrder_mono_budget {N_rel Γ₁ Γ₂ : ℕ} (h : Γ₁ ≤ Γ₂) :
    effectiveOrder N_rel Γ₁ ≤ effectiveOrder N_rel Γ₂ := by
  rw [effectiveOrder_apply, effectiveOrder_apply]
  refine Finset.sup_mono fun x hx ↦ ?_
  rcases Finset.mem_filter.mp hx with ⟨hxR, hxle⟩
  exact Finset.mem_filter.mpr ⟨hxR, le_trans hxle h⟩

/-- Reducing the number of reliable bits `N₁ ≤ N₂` under the same candidate budget `Γ ≥ 1`
allows an OSD order at least `min N₁ (effectiveOrder N₂ Γ)`. -/
theorem effectiveOrder_antitone_len {N₁ N₂ Γ : ℕ} (hN : N₁ ≤ N₂) (hΓ : 1 ≤ Γ) :
    min N₁ (effectiveOrder N₂ Γ) ≤ effectiveOrder N₁ Γ := by
  refine effectiveOrder_maximal (min_le_left N₁ (effectiveOrder N₂ Γ)) ?_
  calc
    osdWCandidateCount N₁ (min N₁ (effectiveOrder N₂ Γ))
        ≤ osdWCandidateCount N₂ (min N₁ (effectiveOrder N₂ Γ)) :=
          osdWCandidateCount_mono_len hN
    _ ≤ osdWCandidateCount N₂ (effectiveOrder N₂ Γ) :=
          osdWCandidateCount_mono_order (min_le_right N₁ (effectiveOrder N₂ Γ))
    _ ≤ Γ := osdWCandidateCount_effectiveOrder_le hΓ

/-- Under the OSD-2 candidate budget for an `[[n, k]]` code, reducing the reliable-bit count to
`N_rel ≤ n + k` supports order at least `min N_rel 2`. -/
theorem effectiveOrder_osd2Budget_ge {n k N_rel : ℕ} (hN : N_rel ≤ n + k) :
    min N_rel 2 ≤ effectiveOrder N_rel (osd2Budget n k) := by
  refine effectiveOrder_maximal (min_le_left N_rel 2) ?_
  calc
    osdWCandidateCount N_rel (min N_rel 2)
        ≤ osdWCandidateCount (n + k) (min N_rel 2) := osdWCandidateCount_mono_len hN
    _ ≤ osdWCandidateCount (n + k) 2 := osdWCandidateCount_mono_order (min_le_right N_rel 2)
    _ = osd2Budget n k := (osd2Budget_eq_osdWCandidateCount n k).symm

end EffectiveOrder

end Papers.arxiv_2412_21118
