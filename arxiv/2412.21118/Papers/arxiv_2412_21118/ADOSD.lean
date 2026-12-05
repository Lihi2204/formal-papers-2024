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
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2412_21118.ApproximateDegenerate
public import Papers.arxiv_2412_21118.HRSR
public import Papers.arxiv_2412_21118.OSD

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Degenerate Ordered Statistics Decoding (ADOSD) and Degeneracy Pruning

This module formalizes the degeneracy-based candidate pruning theorems and the full
$\mathrm{ADOSD}_4$ decoding algorithm of Kung, Kuo, and Lai (`arXiv:2412.21118v4`,
`BPOSD_TIT_v4.4.tex`, Section 5) on canonical
`QuantumCode.StabilizerCode` carriers under standard Lean axioms.

## Main declarations

* `flipBasisVec_mem_normalizerSpace`, `nontrivialReliableMask`, `nontrivialReliableCols`,
  `osdCandidatesNontrivial`, `thm_degeneracy_condition_part1`,
  `isDeltaADDOptimal_osdCandidates_iff_nontrivial`, `card_osdCandidatesNontrivial`,
  `effectiveOrder_nontrivialReliableCols_ge`, `thm_degeneracy_condition_part2`: degenerate
  candidate pruning and order-`w` to order-0 equivalence under stabilizer-inducing flips.
* `permutedLogicalSyndromeMat`, `permutedFlipVec`, `prop_flipping_iff`,
  `prop_flipping_row_formula`, `flipStabilizerCheckOps`, `flipStabilizerCheckOps_isBigO`,
  `allColsCheckOps`, `allColsCheckOps_isBigO_cube`: logical-matrix stabilizer test and
  asymptotic complexity.
* `ReducedColWeightCondition`, `hrsrZeroLift_flipBasisVec_mem_stabilizerSpace`, `cor_OSD0`,
  `reducedColWeightCondition_iff_all_rref_cols`, `reducedNontrivialReliableCols`,
  `effectiveOrder_reducedNontrivialReliableCols_ge`, `colWeightCheckOps`,
  `colWeightCheckOps_reduced_le`, `colWeightCheckOps_isBigO`: operational column-weight pruning
  and nontrivial logical column count on HRSR-shortened check matrices.
* `deltaADDPick`, `adosd4EffectiveOrder`, `adosd4CandidateSet`, `adosd4Run`, `adosd4Run_valid`,
  `adosd4Run_pruned_degenerate_to_any_order`, `adosd4Run_deltaADDPick_spec`: adaptive
  $\mathrm{ADOSD}_4$ decoding, syndrome validity, candidate-budget compliance, and degeneracy
  pruning soundness.

## Source correspondence

Corresponds to `BPOSD_TIT_v4.4.tex` (`arXiv:2412.21118v4`):
*  and  (L1110–1193):
  `flipBasisVec_mem_normalizerSpace`, `nontrivialReliableMask`, `nontrivialReliableCols`,
  `osdCandidatesNontrivial`, `thm_degeneracy_condition_part1`,
  `isDeltaADDOptimal_osdCandidates_iff_nontrivial`, `card_osdCandidatesNontrivial`,
  `effectiveOrder_nontrivialReliableCols_ge`, `thm_degeneracy_condition_part2`,
  `reducedNontrivialReliableCols`, `effectiveOrder_reducedNontrivialReliableCols_ge`,
  `permutedLogicalSyndromeMat`, `permutedFlipVec`, `prop_flipping_iff`,
  `prop_flipping_nontrivial_iff`, `prop_flipping_row_formula`, `flipStabilizerCheckOps`,
  `flipStabilizerCheckOps_isBigO`, `allColsCheckOps`, `allColsCheckOps_isBigO_cube`.
*  (L1232–1240): `ReducedColWeightCondition`,
  `hrsrZeroLift_flipBasisVec_mem_stabilizerSpace`, `cor_OSD0`,
  `reducedColWeightCondition_iff_all_rref_cols`, `colWeightCheckOps`,
  `colWeightCheckOps_reduced_le`, `colWeightCheckOps_isBigO`.
*  (L1257–1293): `deltaADDPick`, `adosd4EffectiveOrder`,
  `adosd4CandidateSet`, `card_adosd4CandidateSet_le_of_succeeds`, `adosd4Run`,
  `adosd4Run_valid`, `adosd4Run_pruned_degenerate_to_any_order`,
  `adosd4Run_deltaADDPick_spec`.
-/

public section

namespace Papers.arxiv_2412_21118

open Matrix

/-! ### Private `ZMod 2` Utilities -/

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

private theorem zmod2_vec_add_cancel_both {α : Type*} (u v w : α → ZMod 2) :
    (u + v) + (u + w) = v + w := by
  ext i
  calc (u i + v i) + (u i + w i) = (u i + u i) + (v i + w i) := by ring
    _ = v i + w i := by rw [zmod2_add_self, zero_add]

private theorem zmod2_vec_add_cancel_right_sum {α : Type*} (u v : α → ZMod 2) :
    (u + v) + u = v := by
  ext i
  calc (u i + v i) + u i = (u i + u i) + v i := by ring
    _ = v i := by rw [zmod2_add_self, zero_add]

/-! ### Section 1: Degenerate Candidate Pruning (`thm:degeneracy_condition`, L1147–1163) -/

section DegeneracyCondition

variable {ι ρ κ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

/-- Every reliable-bit flip basis vector of an OSD decomposition of `Q.syndromeMatrix` lies in
the normalizer subspace of `Q`. -/
theorem flipBasisVec_mem_normalizerSpace (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r) (j : Fin (Fintype.card (ι ⊕ ι) - r)) :
    D.flipBasisVec j ∈ Q.normalizerSpace := by
  rw [Q.mem_normalizerSpace_iff, Q.syndrome_def]
  exact D.flipBasisVec_mem_ker j

/-- Number of reliable columns in an OSD decomposition of `Q.syndromeMatrix` equals
`Fintype.card ι + Q.logicalQubits`. -/
theorem card_reliable_eq_card_add_logicalQubits (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r) :
    Fintype.card (ι ⊕ ι) - r = Fintype.card ι + Q.logicalQubits := by
  have hr : r = Q.checkMatrix.rank := by rw [← D.rank_eq, Q.syndromeMatrix_rank]
  have hle := Q.rank_le_card
  rw [hr, Q.logicalQubits_def, Fintype.card_sum]; omega

/-- Masks a reliable-bit flip pattern by zeroing out every coordinate whose bit-flip basis vector
belongs to `Q.stabilizerSpace`. -/
noncomputable def nontrivialReliableMask (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    (flip : Fin (Fintype.card (ι ⊕ ι) - r) → ZMod 2) :
    Fin (Fintype.card (ι ⊕ ι) - r) → ZMod 2 := by
  classical
  exact fun j ↦ if D.flipBasisVec j ∈ Q.stabilizerSpace then 0 else flip j

/-- Unapplied definitional equation for `nontrivialReliableMask`. -/
theorem nontrivialReliableMask_def (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    (flip : Fin (Fintype.card (ι ⊕ ι) - r) → ZMod 2)
    [DecidablePred fun j ↦ D.flipBasisVec j ∈ Q.stabilizerSpace] :
    nontrivialReliableMask Q D flip =
      fun j ↦ if D.flipBasisVec j ∈ Q.stabilizerSpace then 0 else flip j := by
  ext j; rw [nontrivialReliableMask]
  by_cases hj : D.flipBasisVec j ∈ Q.stabilizerSpace <;> simp [hj]

/-- Coordinate evaluation of `nontrivialReliableMask`. -/
theorem nontrivialReliableMask_apply (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    (flip : Fin (Fintype.card (ι ⊕ ι) - r) → ZMod 2) (j : Fin (Fintype.card (ι ⊕ ι) - r))
    [Decidable (D.flipBasisVec j ∈ Q.stabilizerSpace)] :
    nontrivialReliableMask Q D flip j =
      if D.flipBasisVec j ∈ Q.stabilizerSpace then 0 else flip j := by
  rw [nontrivialReliableMask]
  by_cases hj : D.flipBasisVec j ∈ Q.stabilizerSpace <;> simp [hj]

/-- On a stabilizer-inducing reliable column, `nontrivialReliableMask` evaluates to `0`. -/
theorem nontrivialReliableMask_apply_of_mem (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    (flip : Fin (Fintype.card (ι ⊕ ι) - r) → ZMod 2)
    {j : Fin (Fintype.card (ι ⊕ ι) - r)} (hj : D.flipBasisVec j ∈ Q.stabilizerSpace) :
    nontrivialReliableMask Q D flip j = 0 := by
  classical
  rw [nontrivialReliableMask_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hj h

/-- On a nontrivial reliable column, `nontrivialReliableMask` preserves `flip j`. -/
theorem nontrivialReliableMask_apply_of_notMem (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    (flip : Fin (Fintype.card (ι ⊕ ι) - r) → ZMod 2)
    {j : Fin (Fintype.card (ι ⊕ ι) - r)} (hj : D.flipBasisVec j ∉ Q.stabilizerSpace) :
    nontrivialReliableMask Q D flip j = flip j := by
  classical
  rw [nontrivialReliableMask_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hj

/-- A masked flip coordinate is nonzero iff its column is nontrivial and `flip j ≠ 0`. -/
@[simp] theorem nontrivialReliableMask_ne_zero_iff (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    (flip : Fin (Fintype.card (ι ⊕ ι) - r) → ZMod 2) {j : Fin (Fintype.card (ι ⊕ ι) - r)} :
    nontrivialReliableMask Q D flip j ≠ 0 ↔
      D.flipBasisVec j ∉ Q.stabilizerSpace ∧ flip j ≠ 0 := by
  by_cases hj : D.flipBasisVec j ∈ Q.stabilizerSpace
  · simp [nontrivialReliableMask_apply_of_mem Q D flip hj, hj]
  · simp [nontrivialReliableMask_apply_of_notMem Q D flip hj, hj]

/-- Masking the zero flip pattern yields zero. -/
@[simp] theorem nontrivialReliableMask_zero (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r) :
    nontrivialReliableMask Q D 0 = 0 := by
  ext j
  by_cases hj : D.flipBasisVec j ∈ Q.stabilizerSpace
  · exact nontrivialReliableMask_apply_of_mem Q D 0 hj
  · exact nontrivialReliableMask_apply_of_notMem Q D 0 hj

/-- Masking is idempotent. -/
@[simp] theorem nontrivialReliableMask_idem (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    (flip : Fin (Fintype.card (ι ⊕ ι) - r) → ZMod 2) :
    nontrivialReliableMask Q D (nontrivialReliableMask Q D flip) =
      nontrivialReliableMask Q D flip := by
  ext j
  by_cases hj : D.flipBasisVec j ∈ Q.stabilizerSpace
  · rw [nontrivialReliableMask_apply_of_mem Q D _ hj,
      nontrivialReliableMask_apply_of_mem Q D flip hj]
  · rw [nontrivialReliableMask_apply_of_notMem Q D _ hj]

/-- If every reliable bit flip induces a stabilizer, `nontrivialReliableMask` is identically `0`. -/
theorem nontrivialReliableMask_eq_zero_of_all_stab (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    (hstab : ∀ j, D.flipBasisVec j ∈ Q.stabilizerSpace)
    (flip : Fin (Fintype.card (ι ⊕ ι) - r) → ZMod 2) :
    nontrivialReliableMask Q D flip = 0 := by
  ext j; exact nontrivialReliableMask_apply_of_mem Q D flip (hstab j)

/-- The finite set of reliable column indices whose bit-flip basis vectors induce nontrivial
logical operators outside `Q.stabilizerSpace`. -/
noncomputable def nontrivialReliableCols (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r) :
    Finset (Fin (Fintype.card (ι ⊕ ι) - r)) := by
  classical
  exact Finset.univ.filter fun j ↦ D.flipBasisVec j ∉ Q.stabilizerSpace

/-- Membership characterization for `nontrivialReliableCols`. -/
@[simp] theorem mem_nontrivialReliableCols_iff (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r) {j : Fin (Fintype.card (ι ⊕ ι) - r)} :
    j ∈ nontrivialReliableCols Q D ↔ D.flipBasisVec j ∉ Q.stabilizerSpace := by
  rw [nontrivialReliableCols]; simp

/-- Filter description of `nontrivialReliableCols` for any decidability instance. -/
theorem nontrivialReliableCols_def (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    [DecidablePred fun j ↦ D.flipBasisVec j ∉ Q.stabilizerSpace] :
    nontrivialReliableCols Q D =
      Finset.univ.filter fun j ↦ D.flipBasisVec j ∉ Q.stabilizerSpace := by
  ext j; simp [mem_nontrivialReliableCols_iff]

/-- The number of nontrivial reliable columns is at most `Fintype.card ι + Q.logicalQubits`. -/
theorem card_nontrivialReliableCols_le (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r) :
    (nontrivialReliableCols Q D).card ≤ Fintype.card ι + Q.logicalQubits :=
  calc
    (nontrivialReliableCols Q D).card ≤ Fintype.card (Fin (Fintype.card (ι ⊕ ι) - r)) :=
      Finset.card_le_univ _
    _ = Fintype.card (ι ⊕ ι) - r := Fintype.card_fin _
    _ = Fintype.card ι + Q.logicalQubits := card_reliable_eq_card_add_logicalQubits Q D

/-- Pruning reliable columns to `nontrivialReliableCols Q D` under a fixed candidate budget
`Γ ≥ 1` supports an effective OSD order at least
`min (nontrivialReliableCols Q D).card (effectiveOrder (|ι| + Q.logicalQubits) Γ)`. -/
theorem effectiveOrder_nontrivialReliableCols_ge (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r) {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    min (nontrivialReliableCols Q D).card
        (effectiveOrder (Fintype.card ι + Q.logicalQubits) Γ) ≤
      effectiveOrder (nontrivialReliableCols Q D).card Γ :=
  effectiveOrder_antitone_len (card_nontrivialReliableCols_le Q D) hΓ

/-- Order-`w` OSD candidate set restricted to flip patterns supported strictly on nontrivial
reliable columns. -/
noncomputable def osdCandidatesNontrivial (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    (s : ρ → ZMod 2) (eTilde : ι ⊕ ι → ZMod 2) (w : ℕ) : Finset (ι ⊕ ι → ZMod 2) := by
  classical
  exact ((flipPatternsLe (Fintype.card (ι ⊕ ι) - r) w).filter
    fun flip ↦ ∀ j, flip j ≠ 0 → D.flipBasisVec j ∉ Q.stabilizerSpace).image
    (D.osdCandidate s eTilde)

/-- Membership characterization for `osdCandidatesNontrivial`. -/
@[simp] theorem mem_osdCandidatesNontrivial_iff (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    (s : ρ → ZMod 2) (eTilde : ι ⊕ ι → ZMod 2) (w : ℕ) {c : ι ⊕ ι → ZMod 2} :
    c ∈ osdCandidatesNontrivial Q D s eTilde w ↔
      ∃ flip, hammingNorm flip ≤ w ∧
        (∀ j, flip j ≠ 0 → D.flipBasisVec j ∉ Q.stabilizerSpace) ∧
        D.osdCandidate s eTilde flip = c := by
  rw [osdCandidatesNontrivial]; simp [and_assoc]

/-- Image description of `osdCandidatesNontrivial` for any decidability instance. -/
theorem osdCandidatesNontrivial_def (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    (s : ρ → ZMod 2) (eTilde : ι ⊕ ι → ZMod 2) (w : ℕ)
    [DecidablePred fun flip : Fin (Fintype.card (ι ⊕ ι) - r) → ZMod 2 ↦
      ∀ j, flip j ≠ 0 → D.flipBasisVec j ∉ Q.stabilizerSpace] :
    osdCandidatesNontrivial Q D s eTilde w =
      ((flipPatternsLe (Fintype.card (ι ⊕ ι) - r) w).filter
        fun flip ↦ ∀ j, flip j ≠ 0 → D.flipBasisVec j ∉ Q.stabilizerSpace).image
        (D.osdCandidate s eTilde) := by
  ext c; simp [mem_osdCandidatesNontrivial_iff, and_assoc]

/-- Every candidate in `osdCandidatesNontrivial` belongs to the full order-`w` candidate set. -/
theorem osdCandidatesNontrivial_subset (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    (s : ρ → ZMod 2) (eTilde : ι ⊕ ι → ZMod 2) (w : ℕ) :
    osdCandidatesNontrivial Q D s eTilde w ⊆ D.osdCandidates s eTilde w := by
  intro c hc
  obtain ⟨flip, hwt, _, rfl⟩ := (mem_osdCandidatesNontrivial_iff Q D s eTilde w).mp hc
  exact (D.mem_osdCandidates_iff s eTilde w).mpr ⟨flip, hwt, rfl⟩

/-- The order-0 OSD output always belongs to `osdCandidatesNontrivial`. -/
theorem osd0Output_mem_osdCandidatesNontrivial (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    (s : ρ → ZMod 2) (eTilde : ι ⊕ ι → ZMod 2) (w : ℕ) :
    D.osd0Output s eTilde ∈ osdCandidatesNontrivial Q D s eTilde w :=
  (mem_osdCandidatesNontrivial_iff Q D s eTilde w).mpr
    ⟨0, by simp, fun _ h ↦ absurd rfl h, D.osdCandidate_zero s eTilde⟩

/-- Zeroing out stabilizer-inducing coordinates can only decrease Hamming weight. -/
theorem hammingNorm_nontrivialReliableMask_le (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    (flip : Fin (Fintype.card (ι ⊕ ι) - r) → ZMod 2) :
    hammingNorm (nontrivialReliableMask Q D flip) ≤ hammingNorm flip := by
  simp only [hammingNorm]
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    nontrivialReliableMask_ne_zero_iff] at hj ⊢
  exact hj.2

/-- Every OSD candidate is degenerate to the candidate obtained by masking its stabilizer-inducing
reliable bit flips. -/
theorem osdCandidate_isDegenerate_nontrivialReliableMask (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    (s : ρ → ZMod 2) (eTilde : ι ⊕ ι → ZMod 2)
    (flip : Fin (Fintype.card (ι ⊕ ι) - r) → ZMod 2) :
    Q.IsDegenerate (D.osdCandidate s eTilde flip)
      (D.osdCandidate s eTilde (nontrivialReliableMask Q D flip)) := by
  rw [Q.isDegenerate_def, D.osdCandidate_eq_add_sum s eTilde flip,
    D.osdCandidate_eq_add_sum s eTilde (nontrivialReliableMask Q D flip),
    zmod2_vec_add_cancel_both, ← Finset.sum_add_distrib]
  refine Submodule.sum_mem Q.stabilizerSpace fun j _ ↦ ?_
  rw [← add_smul]
  by_cases hj : D.flipBasisVec j ∈ Q.stabilizerSpace
  · exact Q.stabilizerSpace.smul_mem _ hj
  · rw [nontrivialReliableMask_apply_of_notMem Q D flip hj, zmod2_add_self, zero_smul]
    exact Q.stabilizerSpace.zero_mem

/-- At full coset radius `δ ≥ |ι|`, masking stabilizer-inducing reliable bit flips preserves the
`δ`-ADD score identically. -/
theorem deltaADDScore_full_osdCandidate_eq_mask (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    {δ : ℕ} (hδ : Fintype.card ι ≤ δ) (prob : (ι ⊕ ι → ZMod 2) → ℝ)
    (s : ρ → ZMod 2) (eTilde : ι ⊕ ι → ZMod 2)
    (flip : Fin (Fintype.card (ι ⊕ ι) - r) → ZMod 2) :
    deltaADDScore Q δ prob (D.osdCandidate s eTilde flip) =
      deltaADDScore Q δ prob (D.osdCandidate s eTilde (nontrivialReliableMask Q D flip)) :=
  deltaADDScore_full_eq_of_isDegenerate hδ prob
    (osdCandidate_isDegenerate_nontrivialReliableMask Q D s eTilde flip)

/-- Every order-`w` OSD candidate is degenerate to a candidate in `osdCandidatesNontrivial` with
the exact same full-coset `δ`-ADD score for all `δ ≥ |ι|`. -/
theorem thm_degeneracy_condition_part1 (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    {δ : ℕ} (hδ : Fintype.card ι ≤ δ) (prob : (ι ⊕ ι → ZMod 2) → ℝ)
    (s : ρ → ZMod 2) (eTilde : ι ⊕ ι → ZMod 2) (w : ℕ)
    {c : ι ⊕ ι → ZMod 2} (hc : c ∈ D.osdCandidates s eTilde w) :
    ∃ c' ∈ osdCandidatesNontrivial Q D s eTilde w,
      Q.IsDegenerate c c' ∧ deltaADDScore Q δ prob c = deltaADDScore Q δ prob c' := by
  obtain ⟨flip, hwt, rfl⟩ := (D.mem_osdCandidates_iff s eTilde w).mp hc
  refine ⟨D.osdCandidate s eTilde (nontrivialReliableMask Q D flip), ?_,
    osdCandidate_isDegenerate_nontrivialReliableMask Q D s eTilde flip,
    deltaADDScore_full_osdCandidate_eq_mask Q D hδ prob s eTilde flip⟩
  rw [mem_osdCandidatesNontrivial_iff]
  exact ⟨nontrivialReliableMask Q D flip,
    (hammingNorm_nontrivialReliableMask_le Q D flip).trans hwt,
    fun j hj ↦ ((nontrivialReliableMask_ne_zero_iff Q D flip).mp hj).1, rfl⟩

/-- Under full-coset `δ`-ADD (`δ ≥ |ι|`), a candidate in `osdCandidatesNontrivial` is optimal over
the full order-`w` candidate set iff it is optimal over the pruned set `osdCandidatesNontrivial`. -/
theorem isDeltaADDOptimal_osdCandidates_iff_nontrivial (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    {δ : ℕ} (hδ : Fintype.card ι ≤ δ) (prob : (ι ⊕ ι → ZMod 2) → ℝ)
    (s : ρ → ZMod 2) (eTilde : ι ⊕ ι → ZMod 2) (w : ℕ)
    {c : ι ⊕ ι → ZMod 2} (hc : c ∈ osdCandidatesNontrivial Q D s eTilde w) :
    IsDeltaADDOptimal Q δ prob (D.osdCandidates s eTilde w) c ↔
      IsDeltaADDOptimal Q δ prob (osdCandidatesNontrivial Q D s eTilde w) c := by
  rw [isDeltaADDOptimal_iff, isDeltaADDOptimal_iff]
  constructor
  · intro hopt
    exact ⟨hc, fun c' hc' ↦ hopt.2 c' (osdCandidatesNontrivial_subset Q D s eTilde w hc')⟩
  · intro hopt
    refine ⟨osdCandidatesNontrivial_subset Q D s eTilde w hc, fun c' hc' ↦ ?_⟩
    obtain ⟨c'', hc'', _, hscore⟩ := thm_degeneracy_condition_part1 Q D hδ prob s eTilde w hc'
    rw [hscore]; exact hopt.2 c'' hc''

/-- The pruned candidate set `osdCandidatesNontrivial` has cardinality
`osdWCandidateCount (nontrivialReliableCols Q D).card w`. -/
theorem card_osdCandidatesNontrivial (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    (s : ρ → ZMod 2) (eTilde : ι ⊕ ι → ZMod 2) (w : ℕ) :
    (osdCandidatesNontrivial Q D s eTilde w).card =
      osdWCandidateCount (nontrivialReliableCols Q D).card w := by
  classical
  let N := Fintype.card (ι ⊕ ι) - r
  let S := nontrivialReliableCols Q D
  let P : Finset (Fin N → ZMod 2) :=
    (flipPatternsLe N w).filter fun flip ↦ ∀ j, flip j ≠ 0 → D.flipBasisVec j ∉ Q.stabilizerSpace
  have hcardImg : (osdCandidatesNontrivial Q D s eTilde w).card = P.card := by
    rw [osdCandidatesNontrivial_def,
      Finset.card_image_of_injective _ (D.osdCandidate_injective s eTilde)]
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let embed : (Fin S.card → ZMod 2) → (Fin N → ZMod 2) :=
    fun v j ↦ if hj : j ∈ S then v (e.symm ⟨j, hj⟩) else 0
  have hnorm_embed : ∀ v : Fin S.card → ZMod 2, hammingNorm (embed v) = hammingNorm v := by
    intro v; simp only [hammingNorm]
    refine (Finset.card_bij (fun k _ ↦ (e k).1) ?_ ?_ ?_).symm
    · intro k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [embed, (e k).2] using (Finset.mem_filter.mp hk).2
    · intro k₁ _ k₂ _ hEq; exact e.injective (Subtype.ext hEq)
    · intro j hj
      have hne : embed v j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hjS : j ∈ S := by by_contra hnot; exact hne (by simp [embed, hnot])
      refine ⟨e.symm ⟨j, hjS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      simpa [embed, hjS] using hne
  have hPcard : P.card = (flipPatternsLe S.card w).card := by
    refine (Finset.card_bij (fun v _ ↦ embed v) ?_ ?_ ?_).symm
    · intro v hv
      refine Finset.mem_filter.mpr ⟨?_, fun j hj ↦ ?_⟩
      · rw [mem_flipPatternsLe_iff, hnorm_embed v]; exact mem_flipPatternsLe_iff.mp hv
      · by_cases hjS : j ∈ S
        · exact (mem_nontrivialReliableCols_iff Q D).mp hjS
        · exact absurd (by simp [embed, hjS]) hj
    · intro v₁ _ v₂ _ hEq; ext k
      simpa [embed, (e k).2] using congrFun hEq (e k).1
    · intro flip hflip
      rcases Finset.mem_filter.mp hflip with ⟨hwt, hsupp⟩
      let v : Fin S.card → ZMod 2 := fun k ↦ flip (e k).1
      have hembed : embed v = flip := by
        ext j
        by_cases hjS : j ∈ S
        · simp [embed, v, hjS]
        · have h0 : embed v j = 0 := dite_eq_right_iff.mpr fun h ↦ absurd h hjS
          rw [h0]; by_contra hnz
          exact hjS ((mem_nontrivialReliableCols_iff Q D).mpr (hsupp j (Ne.symm hnz)))
      refine ⟨v, ?_, hembed⟩
      rw [mem_flipPatternsLe_iff, ← hnorm_embed v, hembed]; exact mem_flipPatternsLe_iff.mp hwt
  rw [hcardImg, hPcard, card_flipPatternsLe, osdWCandidateCount_apply]

/-- If every reliable-bit flip basis vector is a stabilizer, then every order-`w` OSD candidate
is degenerate to the order-0 OSD output. -/
theorem osdCandidate_isDegenerate_osd0_of_all_stab (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    (hstab : ∀ j, D.flipBasisVec j ∈ Q.stabilizerSpace)
    (s : ρ → ZMod 2) (eTilde : ι ⊕ ι → ZMod 2) (w : ℕ)
    {c : ι ⊕ ι → ZMod 2} (hc : c ∈ D.osdCandidates s eTilde w) :
    Q.IsDegenerate c (D.osd0Output s eTilde) := by
  obtain ⟨flip, _, rfl⟩ := (D.mem_osdCandidates_iff s eTilde w).mp hc
  have hmask := nontrivialReliableMask_eq_zero_of_all_stab Q D hstab flip
  simpa [hmask, D.osdCandidate_zero] using
    osdCandidate_isDegenerate_nontrivialReliableMask Q D s eTilde flip

/-- If every reliable-bit flip basis vector is a stabilizer, then every order-`w` OSD candidate
has the exact same logical-error outcome as the order-0 OSD output under any logical matrix. -/
theorem isLogicalError_osdCandidate_iff_osd0_of_all_stab [Fintype κ]
    (Q : QuantumCode.StabilizerCode ι ρ) {L : Matrix κ (ι ⊕ ι) (ZMod 2)}
    (hL : Q.IsLogicalMatrix L) {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    (hstab : ∀ j, D.flipBasisVec j ∈ Q.stabilizerSpace)
    (s : ρ → ZMod 2) (eTilde eActual : ι ⊕ ι → ZMod 2) (w : ℕ)
    {c : ι ⊕ ι → ZMod 2} (hc : c ∈ D.osdCandidates s eTilde w) :
    IsLogicalError Q L eActual c ↔ IsLogicalError Q L eActual (D.osd0Output s eTilde) :=
  isLogicalError_congr_degenerate hL eActual
    (osdCandidate_isDegenerate_osd0_of_all_stab Q D hstab s eTilde w hc)

/-- If every reliable-bit flip basis vector is a stabilizer, then every order-`w` OSD candidate
has the same full-coset `δ`-ADD score as the order-0 OSD output for all `δ ≥ |ι|`. -/
theorem deltaADDScore_full_osdCandidate_eq_osd0_of_all_stab (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    (hstab : ∀ j, D.flipBasisVec j ∈ Q.stabilizerSpace)
    {δ : ℕ} (hδ : Fintype.card ι ≤ δ) (prob : (ι ⊕ ι → ZMod 2) → ℝ)
    (s : ρ → ZMod 2) (eTilde : ι ⊕ ι → ZMod 2) (w : ℕ)
    {c : ι ⊕ ι → ZMod 2} (hc : c ∈ D.osdCandidates s eTilde w) :
    deltaADDScore Q δ prob c = deltaADDScore Q δ prob (D.osd0Output s eTilde) :=
  deltaADDScore_full_eq_of_isDegenerate hδ prob
    (osdCandidate_isDegenerate_osd0_of_all_stab Q D hstab s eTilde w hc)

/-- If every reliable-bit flip basis vector is a stabilizer, then the order-0 OSD output is
automatically full-coset `δ`-ADD optimal over `D.osdCandidates s eTilde w` for every order `w`. -/
theorem isDeltaADDOptimal_osd0_of_all_stab (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    (hstab : ∀ j, D.flipBasisVec j ∈ Q.stabilizerSpace)
    {δ : ℕ} (hδ : Fintype.card ι ≤ δ) (prob : (ι ⊕ ι → ZMod 2) → ℝ)
    (s : ρ → ZMod 2) (eTilde : ι ⊕ ι → ZMod 2) (w : ℕ) :
    IsDeltaADDOptimal Q δ prob (D.osdCandidates s eTilde w) (D.osd0Output s eTilde) := by
  rw [isDeltaADDOptimal_iff]
  refine ⟨D.osd0Output_mem_osdCandidates s eTilde w, fun c hc ↦ ?_⟩
  rw [deltaADDScore_full_osdCandidate_eq_osd0_of_all_stab Q D hstab hδ prob s eTilde w hc]

/-- Combined equivalence of order-`w` OSD and order-0 OSD whenever every reliable-bit flip
induces a stabilizer. -/
theorem thm_degeneracy_condition_part2 [Fintype κ] (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r)
    (hstab : ∀ j, D.flipBasisVec j ∈ Q.stabilizerSpace)
    (s : ρ → ZMod 2) (eTilde : ι ⊕ ι → ZMod 2) (w : ℕ)
    {c : ι ⊕ ι → ZMod 2} (hc : c ∈ D.osdCandidates s eTilde w) :
    Q.IsDegenerate c (D.osd0Output s eTilde) ∧
      (∀ (L : Matrix κ (ι ⊕ ι) (ZMod 2)), Q.IsLogicalMatrix L → ∀ eActual,
        IsLogicalError Q L eActual c ↔ IsLogicalError Q L eActual (D.osd0Output s eTilde)) ∧
      (∀ (δ : ℕ) (prob : (ι ⊕ ι → ZMod 2) → ℝ), Fintype.card ι ≤ δ →
        deltaADDScore Q δ prob c = deltaADDScore Q δ prob (D.osd0Output s eTilde)) :=
  ⟨osdCandidate_isDegenerate_osd0_of_all_stab Q D hstab s eTilde w hc,
    fun _ hL eActual ↦
      isLogicalError_osdCandidate_iff_osd0_of_all_stab Q hL D hstab s eTilde eActual w hc,
    fun _ prob hδ ↦
      deltaADDScore_full_osdCandidate_eq_osd0_of_all_stab Q D hstab hδ prob s eTilde w hc⟩

end DegeneracyCondition

/-! ### Section 2: Logical-Matrix Stabilizer Test and Complexity (`sec:ADOSD`, L1125–1193) -/

section FlippingTest

variable {ι ρ κ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

/-- Logical symplectic syndrome matrix `L * J` with columns permuted into the unreliable/reliable
order `D.colEquiv`. -/
def permutedLogicalSyndromeMat (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r) (L : Matrix κ (ι ⊕ ι) (ZMod 2)) :
    Matrix κ (Fin r ⊕ Fin (Fintype.card (ι ⊕ ι) - r)) (ZMod 2) :=
  (L * Matrix.J ι (ZMod 2)).submatrix id D.colEquiv

/-- Unapplied definitional equation for `permutedLogicalSyndromeMat`. -/
theorem permutedLogicalSyndromeMat_def (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r) (L : Matrix κ (ι ⊕ ι) (ZMod 2)) :
    permutedLogicalSyndromeMat Q D L = (L * Matrix.J ι (ZMod 2)).submatrix id D.colEquiv := by rfl

/-- Entry evaluation of `permutedLogicalSyndromeMat`. -/
@[simp] theorem permutedLogicalSyndromeMat_apply (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r) (L : Matrix κ (ι ⊕ ι) (ZMod 2))
    (row : κ) (col : Fin r ⊕ Fin (Fintype.card (ι ⊕ ι) - r)) :
    permutedLogicalSyndromeMat Q D L row col =
      (L * Matrix.J ι (ZMod 2)) row (D.colEquiv col) := by rfl

/-- Permuted bit-flip basis vector `[A_jᵀ | e_j]` in the unreliable/reliable coordinate basis. -/
def permutedFlipVec {ρ' κ' : Type*} [Fintype ρ'] [Fintype κ'] [DecidableEq ρ'] [DecidableEq κ']
    {M : Matrix ρ' κ' (ZMod 2)} {r : ℕ} (D : OSDDecomposition M r)
    (j : Fin (Fintype.card κ' - r)) : Fin r ⊕ Fin (Fintype.card κ' - r) → ZMod 2 :=
  Sum.elim (fun i ↦ D.rightBlock i j) (Pi.single j 1)

/-- Unapplied definitional equation for `permutedFlipVec`. -/
theorem permutedFlipVec_def {ρ' κ' : Type*} [Fintype ρ'] [Fintype κ'] [DecidableEq ρ']
    [DecidableEq κ'] {M : Matrix ρ' κ' (ZMod 2)} {r : ℕ} (D : OSDDecomposition M r)
    (j : Fin (Fintype.card κ' - r)) :
    permutedFlipVec D j = Sum.elim (fun i ↦ D.rightBlock i j) (Pi.single j 1) := by rfl

/-- Evaluation of `permutedFlipVec` on an unreliable coordinate. -/
@[simp] theorem permutedFlipVec_inl {ρ' κ' : Type*} [Fintype ρ'] [Fintype κ'] [DecidableEq ρ']
    [DecidableEq κ'] {M : Matrix ρ' κ' (ZMod 2)} {r : ℕ} (D : OSDDecomposition M r)
    (j : Fin (Fintype.card κ' - r)) (i : Fin r) :
    permutedFlipVec D j (Sum.inl i) = D.rightBlock i j := by rfl

/-- Evaluation of `permutedFlipVec` on a reliable coordinate. -/
@[simp] theorem permutedFlipVec_inr {ρ' κ' : Type*} [Fintype ρ'] [Fintype κ'] [DecidableEq ρ']
    [DecidableEq κ'] {M : Matrix ρ' κ' (ZMod 2)} {r : ℕ} (D : OSDDecomposition M r)
    (j k : Fin (Fintype.card κ' - r)) :
    permutedFlipVec D j (Sum.inr k) =
      (Pi.single j (1 : ZMod 2) : Fin (Fintype.card κ' - r) → ZMod 2) k := by rfl

/-- `permutedFlipVec D j` agrees with `D.flipBasisVec j` composed with `D.colEquiv`. -/
theorem permutedFlipVec_eq_flipBasisVec_comp {ρ' κ' : Type*} [Fintype ρ'] [Fintype κ']
    [DecidableEq ρ'] [DecidableEq κ'] {M : Matrix ρ' κ' (ZMod 2)} {r : ℕ}
    (D : OSDDecomposition M r) (j : Fin (Fintype.card κ' - r))
    (col : Fin r ⊕ Fin (Fintype.card κ' - r)) :
    permutedFlipVec D j col = D.flipBasisVec j (D.colEquiv col) := by
  cases col with
  | inl i =>
    rw [permutedFlipVec_inl, ← D.unreliablePart_apply (D.flipBasisVec j) i,
      D.unreliablePart_flipBasisVec]
  | inr k =>
    rw [permutedFlipVec_inr, ← D.reliablePart_apply (D.flipBasisVec j) k,
      D.reliablePart_flipBasisVec]

/-- Multiplying the permuted logical syndrome matrix by `permutedFlipVec D j` equals the
unpermuted logical syndrome `(L * J) *ᵥ D.flipBasisVec j`. -/
theorem permutedLogicalSyndromeMat_mulVec_permutedFlipVec (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r) (L : Matrix κ (ι ⊕ ι) (ZMod 2))
    (j : Fin (Fintype.card (ι ⊕ ι) - r)) :
    permutedLogicalSyndromeMat Q D L *ᵥ permutedFlipVec D j =
      (L * Matrix.J ι (ZMod 2)) *ᵥ D.flipBasisVec j := by
  ext row
  simp only [Matrix.mulVec, dotProduct, permutedLogicalSyndromeMat_apply]
  calc
    ∑ col : Fin r ⊕ Fin (Fintype.card (ι ⊕ ι) - r),
        (L * Matrix.J ι (ZMod 2)) row (D.colEquiv col) * permutedFlipVec D j col
        = ∑ col : Fin r ⊕ Fin (Fintype.card (ι ⊕ ι) - r),
            (L * Matrix.J ι (ZMod 2)) row (D.colEquiv col) *
              D.flipBasisVec j (D.colEquiv col) :=
          Finset.sum_congr rfl fun col _ ↦ by rw [permutedFlipVec_eq_flipBasisVec_comp]
    _ = ∑ c : ι ⊕ ι, (L * Matrix.J ι (ZMod 2)) row c * D.flipBasisVec j c :=
          Equiv.sum_comp D.colEquiv
            (fun c ↦ (L * Matrix.J ι (ZMod 2)) row c * D.flipBasisVec j c)

/-- A reliable-bit flip induces a stabilizer iff the permuted logical syndrome matrix annihilates
`permutedFlipVec D j`. -/
theorem prop_flipping_iff [Fintype κ] {Q : QuantumCode.StabilizerCode ι ρ}
    {L : Matrix κ (ι ⊕ ι) (ZMod 2)} (hL : Q.IsLogicalMatrix L) {r : ℕ}
    (D : OSDDecomposition Q.syndromeMatrix r) (j : Fin (Fintype.card (ι ⊕ ι) - r)) :
    D.flipBasisVec j ∈ Q.stabilizerSpace ↔
      permutedLogicalSyndromeMat Q D L *ᵥ permutedFlipVec D j = 0 := by
  rw [permutedLogicalSyndromeMat_mulVec_permutedFlipVec]
  exact hL.mem_stabilizerSpace_iff (flipBasisVec_mem_normalizerSpace Q D j)

/-- A reliable-bit flip induces a nontrivial logical operator iff the permuted logical syndrome
matrix acts nontrivially on `permutedFlipVec D j`. -/
theorem prop_flipping_nontrivial_iff [Fintype κ] {Q : QuantumCode.StabilizerCode ι ρ}
    {L : Matrix κ (ι ⊕ ι) (ZMod 2)} (hL : Q.IsLogicalMatrix L) {r : ℕ}
    (D : OSDDecomposition Q.syndromeMatrix r) (j : Fin (Fintype.card (ι ⊕ ι) - r)) :
    D.flipBasisVec j ∉ Q.stabilizerSpace ↔
      permutedLogicalSyndromeMat Q D L *ᵥ permutedFlipVec D j ≠ 0 :=
  (prop_flipping_iff hL D j).not

/-- Rowwise formula for the logical-matrix stabilizer test: each row sums only `r` unreliable
entries plus one reliable entry at index `j`. -/
theorem prop_flipping_row_formula (Q : QuantumCode.StabilizerCode ι ρ)
    {r : ℕ} (D : OSDDecomposition Q.syndromeMatrix r) (L : Matrix κ (ι ⊕ ι) (ZMod 2))
    (j : Fin (Fintype.card (ι ⊕ ι) - r)) (row : κ) :
    (permutedLogicalSyndromeMat Q D L *ᵥ permutedFlipVec D j) row =
      (∑ i : Fin r, permutedLogicalSyndromeMat Q D L row (Sum.inl i) * D.rightBlock i j) +
        permutedLogicalSyndromeMat Q D L row (Sum.inr j) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, permutedFlipVec_inl,
    permutedFlipVec_inr]
  congr 1
  calc
    ∑ k : Fin (Fintype.card (ι ⊕ ι) - r),
        permutedLogicalSyndromeMat Q D L row (Sum.inr k) *
          (Pi.single j (1 : ZMod 2) : Fin (Fintype.card (ι ⊕ ι) - r) → ZMod 2) k
        = ∑ k : Fin (Fintype.card (ι ⊕ ι) - r),
            if k = j then permutedLogicalSyndromeMat Q D L row (Sum.inr k) else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by by_cases hkj : k = j <;> simp [hkj]
    _ = permutedLogicalSyndromeMat Q D L row (Sum.inr j) := by simp

end FlippingTest

section FlippingComplexity

/-- Binary operation count `2k(n - k + 1)` to test a single reliable-bit flip against a
`2k × 2n` logical matrix of rank `r = n - k`. -/
def flipStabilizerCheckOps (n k : ℕ) : ℕ := 2 * k * (n - k + 1)

/-- Unapplied definitional equation for `flipStabilizerCheckOps`. -/
theorem flipStabilizerCheckOps_def :
    flipStabilizerCheckOps = fun n k ↦ 2 * k * (n - k + 1) := by rfl

/-- Evaluation of `flipStabilizerCheckOps`. -/
@[simp] theorem flipStabilizerCheckOps_apply (n k : ℕ) :
    flipStabilizerCheckOps n k = 2 * k * (n - k + 1) := by rfl

/-- Whenever `k < n`, the single-column stabilizer test requires at most `4(n - k)k` operations. -/
theorem flipStabilizerCheckOps_le {n k : ℕ} (hk : k < n) :
    flipStabilizerCheckOps n k ≤ 4 * ((n - k) * k) := by
  rw [flipStabilizerCheckOps_apply]
  have h1 : n - k + 1 ≤ 2 * (n - k) := by omega
  calc 2 * k * (n - k + 1) ≤ 2 * k * (2 * (n - k)) := Nat.mul_le_mul_left _ h1
    _ = 4 * ((n - k) * k) := by ring

/-- For any family of stabilizer codes with eventually `k(n) < n`, testing whether a reliable-bit
flip induces a stabilizer takes `O((n - k)k)` operations. -/
theorem flipStabilizerCheckOps_isBigO {k : ℕ → ℕ} (hk : ∀ᶠ n in Filter.atTop, k n < n) :
    Asymptotics.IsBigO Filter.atTop (fun n ↦ (flipStabilizerCheckOps n (k n) : ℝ))
      (fun n ↦ (((n - k n) * k n : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, hk.mono fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast flipStabilizerCheckOps_le hn

/-- Binary operation count `(n + k) * flipStabilizerCheckOps n k` to test all `n + k` reliable
columns against the logical matrix. -/
def allColsCheckOps (n k : ℕ) : ℕ := (n + k) * flipStabilizerCheckOps n k

/-- Unapplied definitional equation for `allColsCheckOps`. -/
theorem allColsCheckOps_def :
    allColsCheckOps = fun n k ↦ (n + k) * flipStabilizerCheckOps n k := by rfl

/-- Evaluation of `allColsCheckOps`. -/
@[simp] theorem allColsCheckOps_apply (n k : ℕ) :
    allColsCheckOps n k = (n + k) * flipStabilizerCheckOps n k := by rfl

/-- Whenever `1 ≤ n` and `k ≤ n`, testing all reliable columns takes at most `8n³` operations. -/
theorem allColsCheckOps_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    allColsCheckOps n k ≤ 8 * n ^ 3 := by
  rw [allColsCheckOps_apply, flipStabilizerCheckOps_apply]
  have h1 : n + k ≤ 2 * n := by omega
  have h2 : 2 * k ≤ 2 * n := by omega
  have h3 : n - k + 1 ≤ 2 * n := by omega
  calc (n + k) * (2 * k * (n - k + 1)) ≤ (2 * n) * ((2 * n) * (2 * n)) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
    _ = 8 * n ^ 3 := by ring

/-- Testing all `n + k` reliable columns against the logical matrix takes `O(n³)` operations. -/
theorem allColsCheckOps_isBigO_cube {k : ℕ → ℕ} (hk : ∀ᶠ n in Filter.atTop, k n ≤ n) :
    Asymptotics.IsBigO Filter.atTop (fun n ↦ (allColsCheckOps n (k n) : ℝ))
      (fun n ↦ (n : ℝ) ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨8, (hk.and (Filter.eventually_ge_atTop 1)).mono fun n ⟨hkn, hn1⟩ ↦ ?_⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hle : (allColsCheckOps n (k n) : ℝ) ≤ ((8 * n ^ 3 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (allColsCheckOps_le hn1 hkn)
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hle

end FlippingComplexity

/-! ### Section 3: Column-Weight Pruning on HRSR-Reduced Matrices (`cor:OSD0`, L1232–1250) -/

section ReducedColWeight

variable {ι ρ κ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

private theorem colWeight_lt_sub_one_iff (w d : ℕ) : w < d - 1 ↔ w + 1 < d := by omega

/-- Operational column-weight pruning condition on an OSD decomposition of the HRSR-reduced
check matrix: every column of `D'.rightBlock` has Hamming weight strictly less than
`Q.minDist - 1`. -/
def ReducedColWeightCondition (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    {r' : ℕ} (D' : OSDDecomposition (hrsrReducedMatrix Q Hset) r') : Prop :=
  ∀ j : Fin (Fintype.card (HRSRRem Hset) - r'),
    hammingNorm (fun i ↦ D'.rightBlock i j) < Q.minDist - 1

/-- Definitional characterization of `ReducedColWeightCondition`. -/
@[simp] theorem reducedColWeightCondition_iff (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) {r' : ℕ} (D' : OSDDecomposition (hrsrReducedMatrix Q Hset) r') :
    ReducedColWeightCondition Q Hset D' ↔
      ∀ j : Fin (Fintype.card (HRSRRem Hset) - r'),
        hammingNorm (fun i ↦ D'.rightBlock i j) < Q.minDist - 1 := Iff.rfl

/-- If column `j` of `D'.rightBlock` has Hamming weight less than `Q.minDist - 1`, then the
zero-lifted bit-flip basis vector `hrsrZeroLift Hset (D'.flipBasisVec j)` is a stabilizer of
`Q`. -/
theorem hrsrZeroLift_flipBasisVec_mem_stabilizerSpace (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) {r' : ℕ} (D' : OSDDecomposition (hrsrReducedMatrix Q Hset) r')
    {j : Fin (Fintype.card (HRSRRem Hset) - r')}
    (hwt : hammingNorm (fun i ↦ D'.rightBlock i j) < Q.minDist - 1) :
    hrsrZeroLift Hset (D'.flipBasisVec j) ∈ Q.stabilizerSpace := by
  obtain ⟨hnorm, hham⟩ := hrsr_osd_flipBasisVec_kernel_lift Q Hset D' j
  have hpauli : QuantumCode.symplecticWeight (hrsrZeroLift Hset (D'.flipBasisVec j)) < Q.minDist :=
    calc
      QuantumCode.symplecticWeight (hrsrZeroLift Hset (D'.flipBasisVec j))
          ≤ hammingNorm (hrsrZeroLift Hset (D'.flipBasisVec j)) :=
            QuantumCode.symplecticWeight_le_hammingNorm _
      _ = hammingNorm (D'.flipBasisVec j) := hham
      _ = hammingNorm (fun i ↦ D'.rightBlock i j) + 1 := D'.hammingNorm_flipBasisVec j
      _ < Q.minDist := (colWeight_lt_sub_one_iff _ _).mp hwt
  exact Q.mem_stabilizerSpace_of_symplecticWeight_lt_minDist hnorm hpauli

/-- Under `ReducedColWeightCondition`, every lifted order-`w` OSD candidate on the HRSR-reduced
system is degenerate to the lifted reduced order-0 OSD output. -/
theorem hrsrLift_osdCandidate_isDegenerate_osd0 (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) {r' : ℕ} (D' : OSDDecomposition (hrsrReducedMatrix Q Hset) r')
    (hcond : ReducedColWeightCondition Q Hset D') (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2)
    (w : ℕ) {c' : HRSRRem Hset → ZMod 2}
    (hc' : c' ∈ D'.osdCandidates (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e) w) :
    Q.IsDegenerate (hrsrLift Hset c' (hrsrHighVec Hset e))
      (hrsrLift Hset (D'.osd0Output (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e))
        (hrsrHighVec Hset e)) := by
  obtain ⟨flip, _, rfl⟩ :=
    (D'.mem_osdCandidates_iff (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e) w).mp hc'
  rw [Q.isDegenerate_def, hrsr_osdCandidate_lift_eq_add_sum Q Hset s e D' flip,
    zmod2_vec_add_cancel_right_sum]
  exact Submodule.sum_mem Q.stabilizerSpace fun j _ ↦ Q.stabilizerSpace.smul_mem _
    (hrsrZeroLift_flipBasisVec_mem_stabilizerSpace Q Hset D' (hcond j))

/-- Under `ReducedColWeightCondition`, every lifted reduced order-`w` OSD candidate has the same
logical-error outcome as the lifted reduced order-0 OSD output under any logical matrix. -/
theorem hrsrLift_isLogicalError_iff_osd0 [Fintype κ] (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) {L : Matrix κ (ι ⊕ ι) (ZMod 2)} (hL : Q.IsLogicalMatrix L)
    {r' : ℕ} (D' : OSDDecomposition (hrsrReducedMatrix Q Hset) r')
    (hcond : ReducedColWeightCondition Q Hset D') (s : ρ → ZMod 2)
    (e eActual : ι ⊕ ι → ZMod 2) (w : ℕ) {c' : HRSRRem Hset → ZMod 2}
    (hc' : c' ∈ D'.osdCandidates (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e) w) :
    IsLogicalError Q L eActual (hrsrLift Hset c' (hrsrHighVec Hset e)) ↔
      IsLogicalError Q L eActual
        (hrsrLift Hset (D'.osd0Output (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e))
          (hrsrHighVec Hset e)) :=
  isLogicalError_congr_degenerate hL eActual
    (hrsrLift_osdCandidate_isDegenerate_osd0 Q Hset D' hcond s e w hc')

/-- Under `ReducedColWeightCondition`, every lifted reduced order-`w` OSD candidate has the same
full-coset `δ`-ADD score as the lifted reduced order-0 OSD output for all `δ ≥ |ι|`. -/
theorem hrsrLift_deltaADDScore_full_eq_osd0 (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) {r' : ℕ} (D' : OSDDecomposition (hrsrReducedMatrix Q Hset) r')
    (hcond : ReducedColWeightCondition Q Hset D') {δ : ℕ} (hδ : Fintype.card ι ≤ δ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) (w : ℕ)
    {c' : HRSRRem Hset → ZMod 2}
    (hc' : c' ∈ D'.osdCandidates (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e) w) :
    deltaADDScore Q δ prob (hrsrLift Hset c' (hrsrHighVec Hset e)) =
      deltaADDScore Q δ prob
        (hrsrLift Hset (D'.osd0Output (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e))
          (hrsrHighVec Hset e)) :=
  deltaADDScore_full_eq_of_isDegenerate hδ prob
    (hrsrLift_osdCandidate_isDegenerate_osd0 Q Hset D' hcond s e w hc')

/-- Combined equivalence of order-`w` OSD and order-0 OSD on the HRSR-reduced linear system when
every column of `D'.rightBlock` has weight strictly less than `Q.minDist - 1`. -/
theorem cor_OSD0 [Fintype κ] (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    {r' : ℕ} (D' : OSDDecomposition (hrsrReducedMatrix Q Hset) r')
    (hcond : ReducedColWeightCondition Q Hset D') (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2)
    (w : ℕ) {c' : HRSRRem Hset → ZMod 2}
    (hc' : c' ∈ D'.osdCandidates (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e) w) :
    Q.IsDegenerate (hrsrLift Hset c' (hrsrHighVec Hset e))
      (hrsrLift Hset (D'.osd0Output (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e))
        (hrsrHighVec Hset e)) ∧
    (∀ (L : Matrix κ (ι ⊕ ι) (ZMod 2)), Q.IsLogicalMatrix L → ∀ eActual,
      IsLogicalError Q L eActual (hrsrLift Hset c' (hrsrHighVec Hset e)) ↔
        IsLogicalError Q L eActual
          (hrsrLift Hset (D'.osd0Output (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e))
            (hrsrHighVec Hset e))) ∧
    (∀ (δ : ℕ) (prob : (ι ⊕ ι → ZMod 2) → ℝ), Fintype.card ι ≤ δ →
      deltaADDScore Q δ prob (hrsrLift Hset c' (hrsrHighVec Hset e)) =
        deltaADDScore Q δ prob
          (hrsrLift Hset (D'.osd0Output (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e))
            (hrsrHighVec Hset e))) :=
  ⟨hrsrLift_osdCandidate_isDegenerate_osd0 Q Hset D' hcond s e w hc',
    fun _ hL eActual ↦ hrsrLift_isLogicalError_iff_osd0 Q Hset hL D' hcond s e eActual w hc',
    fun _ prob hδ ↦ hrsrLift_deltaADDScore_full_eq_osd0 Q Hset D' hcond hδ prob s e w hc'⟩

private theorem hammingNorm_sum_inr_zero {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ZMod 2) :
    hammingNorm (Sum.elim f (0 : β → ZMod 2)) = hammingNorm f := by
  classical
  let emb : α ↪ α ⊕ β := ⟨Sum.inl, Sum.inl_injective⟩
  have hfilt :
      (Finset.univ.filter fun x : α ⊕ β ↦ Sum.elim f (0 : β → ZMod 2) x ≠ 0) =
        (Finset.univ.filter fun a : α ↦ f a ≠ 0).map emb := by
    ext (a | b) <;> simp [emb]
  rw [hammingNorm, hfilt, Finset.card_map, ← hammingNorm]

/-- For any code with minimum distance at least `3`, checking `ReducedColWeightCondition` on the
reliable block `D'.rightBlock` is equivalent to checking that every column of the full
row-reduced echelon matrix `(D'.rowOp * hrsrReducedMatrix Q Hset).submatrix D'.rowEquiv
D'.colEquiv` has Hamming weight strictly less than `Q.minDist - 1`. -/
theorem reducedColWeightCondition_iff_all_rref_cols (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) {r' : ℕ} (D' : OSDDecomposition (hrsrReducedMatrix Q Hset) r')
    (hd : 3 ≤ Q.minDist) :
    ReducedColWeightCondition Q Hset D' ↔
      ∀ col : Fin r' ⊕ Fin (Fintype.card (HRSRRem Hset) - r'),
        hammingNorm (fun row ↦
          ((D'.rowOp * hrsrReducedMatrix Q Hset).submatrix D'.rowEquiv D'.colEquiv) row col) <
          Q.minDist - 1 := by
  have hcol_eq : ∀ col : Fin r' ⊕ Fin (Fintype.card (HRSRRem Hset) - r'),
      (fun row ↦
        ((D'.rowOp * hrsrReducedMatrix Q Hset).submatrix D'.rowEquiv D'.colEquiv) row col) =
      Sum.elim
        (fun i : Fin r' ↦
          match col with
          | Sum.inl k => (1 : Matrix (Fin r') (Fin r') (ZMod 2)) i k
          | Sum.inr j => D'.rightBlock i j)
        (0 : Fin (Fintype.card (HRSRActiveRow Q Hset) - r') → ZMod 2) := by
    intro col
    rw [D'.eq_fromBlocks]
    ext (i | i) <;> cases col <;> simp
  constructor
  · intro hcond col
    rw [hcol_eq col, hammingNorm_sum_inr_zero]
    cases col with
    | inl k =>
      have hone : (Finset.univ.filter fun i : Fin r' ↦
          (1 : Matrix (Fin r') (Fin r') (ZMod 2)) i k ≠ 0) = {k} := by
        ext i; by_cases hik : i = k <;> simp [Matrix.one_apply, hik]
      rw [hammingNorm, hone, Finset.card_singleton]; omega
    | inr j => exact hcond j
  · intro hall j
    have hj := hall (Sum.inr j)
    rwa [hcol_eq (Sum.inr j), hammingNorm_sum_inr_zero] at hj

/-- Finite set of reliable column indices of the HRSR-reduced decomposition `D'` whose
zero-lifted bit-flip basis vectors induce nontrivial logical operators outside
`Q.stabilizerSpace`. -/
noncomputable def reducedNontrivialReliableCols (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) {r' : ℕ}
    (D' : OSDDecomposition (hrsrReducedMatrix Q Hset) r') :
    Finset (Fin (Fintype.card (HRSRRem Hset) - r')) := by
  classical
  exact Finset.univ.filter fun j ↦ hrsrZeroLift Hset (D'.flipBasisVec j) ∉ Q.stabilizerSpace

/-- Membership characterization for `reducedNontrivialReliableCols`. -/
@[simp] theorem mem_reducedNontrivialReliableCols_iff (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) {r' : ℕ}
    (D' : OSDDecomposition (hrsrReducedMatrix Q Hset) r')
    {j : Fin (Fintype.card (HRSRRem Hset) - r')} :
    j ∈ reducedNontrivialReliableCols Q Hset D' ↔
      hrsrZeroLift Hset (D'.flipBasisVec j) ∉ Q.stabilizerSpace := by
  rw [reducedNontrivialReliableCols]; simp

/-- The number of nontrivial reliable columns in the HRSR-reduced system is at most
`Fintype.card (HRSRRem Hset) - r'`. -/
theorem card_reducedNontrivialReliableCols_le (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) {r' : ℕ}
    (D' : OSDDecomposition (hrsrReducedMatrix Q Hset) r') :
    (reducedNontrivialReliableCols Q Hset D').card ≤ Fintype.card (HRSRRem Hset) - r' := by
  simpa only [Fintype.card_fin] using
    (Finset.card_le_univ (reducedNontrivialReliableCols Q Hset D'))

/-- Restricting reliable bit flips on the HRSR-reduced system to `reducedNontrivialReliableCols`
under a candidate budget `Γ ≥ 1` supports an effective OSD order at least
`min (reducedNontrivialReliableCols Q Hset D').card (effectiveOrder (|HRSRRem Hset| - r') Γ)`. -/
theorem effectiveOrder_reducedNontrivialReliableCols_ge (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) {r' : ℕ}
    (D' : OSDDecomposition (hrsrReducedMatrix Q Hset) r') {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    min (reducedNontrivialReliableCols Q Hset D').card
        (effectiveOrder (Fintype.card (HRSRRem Hset) - r') Γ) ≤
      effectiveOrder (reducedNontrivialReliableCols Q Hset D').card Γ :=
  effectiveOrder_antitone_len (card_reducedNontrivialReliableCols_le Q Hset D') hΓ

omit [DecidableEq ρ] in
/-- The rank of the HRSR-reduced matrix never exceeds `Fintype.card ι - Q.logicalQubits`. -/
theorem hrsrReducedMatrix_rank_le (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι)) :
    (hrsrReducedMatrix Q Hset).rank ≤ Fintype.card ι - Q.logicalQubits := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let proj : (ρ → ZMod 2) →ₗ[ZMod 2] (HRSRActiveRow Q Hset → ZMod 2) :=
    { toFun := fun v r ↦ v r.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let lift : (HRSRRem Hset → ZMod 2) →ₗ[ZMod 2] (ι ⊕ ι → ZMod 2) :=
    { toFun := hrsrZeroLift Hset, map_add' := hrsrZeroLift_add Hset,
      map_smul' := hrsrZeroLift_smul Hset }
  have hcomp :
      (hrsrReducedMatrix Q Hset).mulVecLin = proj.comp (Q.syndromeMatrix.mulVecLin.comp lift) := by
    apply LinearMap.ext; intro e'; ext r
    change (hrsrReducedMatrix Q Hset *ᵥ e') r = (Q.syndromeMatrix *ᵥ hrsrZeroLift Hset e') r.1
    rw [← Q.syndrome_def, hrsrZeroLift_def, syndrome_hrsrLift_active, Matrix.mulVec_zero,
      add_zero]
  have hrange : LinearMap.range (hrsrReducedMatrix Q Hset).mulVecLin ≤
      (LinearMap.range Q.syndromeMatrix.mulVecLin).map proj := by
    rintro y ⟨e', rfl⟩; rw [hcomp]
    exact ⟨Q.syndromeMatrix.mulVecLin (lift e'), ⟨lift e', rfl⟩, rfl⟩
  have hrank_le : (hrsrReducedMatrix Q Hset).rank ≤ Q.syndromeMatrix.rank :=
    calc
      (hrsrReducedMatrix Q Hset).rank
          = Module.finrank (ZMod 2) (LinearMap.range (hrsrReducedMatrix Q Hset).mulVecLin) := rfl
      _ ≤ Module.finrank (ZMod 2) ((LinearMap.range Q.syndromeMatrix.mulVecLin).map proj) :=
            Submodule.finrank_mono hrange
      _ ≤ Module.finrank (ZMod 2) (LinearMap.range Q.syndromeMatrix.mulVecLin) :=
            Submodule.finrank_map_le proj _
      _ = Q.syndromeMatrix.rank := rfl
  have hle := Q.rank_le_card
  rw [Q.syndromeMatrix_rank] at hrank_le; rw [Q.logicalQubits_def]; omega

/-- The number of reliable columns in any OSD decomposition of `hrsrReducedMatrix Q Hset` never
exceeds `Fintype.card ι + Q.logicalQubits`. -/
theorem card_hrsrRem_sub_rank_le (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    {r' : ℕ} (D' : OSDDecomposition (hrsrReducedMatrix Q Hset) r') :
    Fintype.card (HRSRRem Hset) - r' ≤ Fintype.card ι + Q.logicalQubits := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let liftKer :
      LinearMap.ker (hrsrReducedMatrix Q Hset).mulVecLin →ₗ[ZMod 2] Q.normalizerSpace :=
    { toFun := fun g' ↦
        ⟨hrsrZeroLift Hset g'.1, (hrsrZeroLift_mem_normalizerSpace_iff Q Hset).mpr g'.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (hrsrZeroLift_add Hset _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (hrsrZeroLift_smul Hset _ _) }
  have hinj : Function.Injective liftKer := fun _ _ h ↦
    Subtype.ext (hrsrZeroLift_injective Hset (congrArg Subtype.val h))
  have hker_le := LinearMap.finrank_le_finrank_of_injective hinj
  have hrn := LinearMap.finrank_range_add_finrank_ker (hrsrReducedMatrix Q Hset).mulVecLin
  have hdom : Module.finrank (ZMod 2) (HRSRRem Hset → ZMod 2) = Fintype.card (HRSRRem Hset) := by
    simp
  have hr' : Module.finrank (ZMod 2) (LinearMap.range (hrsrReducedMatrix Q Hset).mulVecLin) =
      r' := D'.rank_eq
  rw [hdom, hr'] at hrn; rw [Q.finrank_normalizerSpace_eq_add] at hker_le; omega

/-- Number of matrix entries `r' * N_rel` inspected when checking all column weights of a
reduced `r' × N_rel` non-systematic block. -/
def colWeightCheckOps (r' N_rel : ℕ) : ℕ := r' * N_rel

/-- Unapplied definitional equation for `colWeightCheckOps`. -/
theorem colWeightCheckOps_def : colWeightCheckOps = fun r' N_rel ↦ r' * N_rel := by rfl

/-- Evaluation of `colWeightCheckOps`. -/
@[simp] theorem colWeightCheckOps_apply (r' N_rel : ℕ) :
    colWeightCheckOps r' N_rel = r' * N_rel := by rfl

/-- Cardinality of the index product `Fin r' × Fin N_rel` equals `colWeightCheckOps r' N_rel`. -/
theorem card_entries_colWeightCheckOps (r' N_rel : ℕ) :
    Fintype.card (Fin r' × Fin N_rel) = colWeightCheckOps r' N_rel := by
  simp [colWeightCheckOps_apply]

/-- Elementary upper bound on `colWeightCheckOps`. -/
theorem colWeightCheckOps_le {r' N_rel n k : ℕ} (hr' : r' ≤ n - k) (hrel : N_rel ≤ n + k) :
    colWeightCheckOps r' N_rel ≤ (n - k) * (n + k) :=
  Nat.mul_le_mul hr' hrel

/-- Checking all column weights of `D'.rightBlock` inspects at most `(n - k) * (n + k)` entries. -/
theorem colWeightCheckOps_reduced_le (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    {r' : ℕ} (D' : OSDDecomposition (hrsrReducedMatrix Q Hset) r') :
    colWeightCheckOps r' (Fintype.card (HRSRRem Hset) - r') ≤
      (Fintype.card ι - Q.logicalQubits) * (Fintype.card ι + Q.logicalQubits) := by
  refine colWeightCheckOps_le ?_ (card_hrsrRem_sub_rank_le Q Hset D')
  rw [← D'.rank_eq]; exact hrsrReducedMatrix_rank_le Q Hset

/-- Asymptotic `O((n - k)(n + k))` complexity of checking all column weights of a reduced block
of dimensions bounded by `n - k` and `n + k`. -/
theorem colWeightCheckOps_isBigO {r' N_rel k : ℕ → ℕ}
    (hr' : ∀ᶠ n in Filter.atTop, r' n ≤ n - k n)
    (hrel : ∀ᶠ n in Filter.atTop, N_rel n ≤ n + k n) :
    Asymptotics.IsBigO Filter.atTop (fun n ↦ (colWeightCheckOps (r' n) (N_rel n) : ℝ))
      (fun n ↦ (((n - k n) * (n + k n) : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, (hr'.and hrel).mono fun n ⟨h1, h2⟩ ↦ ?_⟩
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast colWeightCheckOps_le h1 h2

end ReducedColWeight

/-! ### Section 4: Full ADOSD$_4$ Decoder and End-to-End Correctness (`alg:ADOSD`, L1257–1293) -/

section DeltaADDPick

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

/-- Canonical `δ`-ADD candidate-selection rule returning a `δ`-ADD optimal element on every
nonempty finite candidate set (and `0` on the empty set). -/
noncomputable def deltaADDPick (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (C : Finset (ι ⊕ ι → ZMod 2)) : ι ⊕ ι → ZMod 2 :=
  if h : C.Nonempty then (exists_isDeltaADDOptimal Q δ prob h).choose else 0

/-- Unapplied definitional equation for `deltaADDPick`. -/
theorem deltaADDPick_def (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) :
    deltaADDPick Q δ prob =
      fun C ↦ if h : C.Nonempty then (exists_isDeltaADDOptimal Q δ prob h).choose else 0 := by
  rfl

/-- On any nonempty candidate set, `deltaADDPick` returns a `δ`-ADD optimal candidate. -/
theorem deltaADDPick_isOptimal (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) {C : Finset (ι ⊕ ι → ZMod 2)} (hC : C.Nonempty) :
    IsDeltaADDOptimal Q δ prob C (deltaADDPick Q δ prob C) := by
  rw [deltaADDPick]
  split_ifs
  exact (exists_isDeltaADDOptimal Q δ prob hC).choose_spec

/-- On any nonempty candidate set, `deltaADDPick` returns a member of `C`. -/
theorem deltaADDPick_mem (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) {C : Finset (ι ⊕ ι → ZMod 2)} (hC : C.Nonempty) :
    deltaADDPick Q δ prob C ∈ C :=
  ((isDeltaADDOptimal_iff Q δ prob C _).mp (deltaADDPick_isOptimal Q δ prob hC)).1

end DeltaADDPick

section ADOSD4

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

/-- At decoding order `0`, the OSD candidate set is the singleton `{D.osd0Output s eTilde}`. -/
@[simp] theorem osdCandidates_zero {ρ' κ' : Type*} [Fintype ρ'] [Fintype κ'] [DecidableEq ρ']
    [DecidableEq κ'] {M : Matrix ρ' κ' (ZMod 2)} {r : ℕ} (D : OSDDecomposition M r)
    (s : ρ' → ZMod 2) (eTilde : κ' → ZMod 2) :
    D.osdCandidates s eTilde 0 = {D.osd0Output s eTilde} := by
  ext c
  simp only [D.mem_osdCandidates_iff, Finset.mem_singleton, Nat.le_zero, hammingNorm_eq_zero]
  exact ⟨fun ⟨_, rfl, h⟩ ↦ h ▸ D.osdCandidate_zero s eTilde,
    fun h ↦ ⟨0, rfl, h ▸ D.osdCandidate_zero s eTilde⟩⟩

/-- Effective OSD order chosen by ADOSD$_4$ on an HRSR-reduced system: `0` when the column-weight
pruning condition holds, and `effectiveOrder (|HRSRRem Hset| - r_red) Γ` otherwise. -/
noncomputable def adosd4EffectiveOrder (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) {r_red : ℕ}
    (D_red : OSDDecomposition (hrsrReducedMatrix Q Hset) r_red) (Γ : ℕ) : ℕ := by
  classical
  exact if ReducedColWeightCondition Q Hset D_red then 0
    else effectiveOrder (Fintype.card (HRSRRem Hset) - r_red) Γ

/-- Definitional formula for `adosd4EffectiveOrder` for any decidability instance. -/
theorem adosd4EffectiveOrder_def (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    {r_red : ℕ} (D_red : OSDDecomposition (hrsrReducedMatrix Q Hset) r_red) (Γ : ℕ)
    [Decidable (ReducedColWeightCondition Q Hset D_red)] :
    adosd4EffectiveOrder Q Hset D_red Γ =
      if ReducedColWeightCondition Q Hset D_red then 0
      else effectiveOrder (Fintype.card (HRSRRem Hset) - r_red) Γ := by
  rw [adosd4EffectiveOrder]
  split_ifs <;> rfl

/-- When `ReducedColWeightCondition` holds, `adosd4EffectiveOrder` collapses to `0`. -/
theorem adosd4EffectiveOrder_of_cond (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    {r_red : ℕ} (D_red : OSDDecomposition (hrsrReducedMatrix Q Hset) r_red) (Γ : ℕ)
    (hcond : ReducedColWeightCondition Q Hset D_red) :
    adosd4EffectiveOrder Q Hset D_red Γ = 0 := by
  classical
  rw [adosd4EffectiveOrder_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hcond h

/-- When `ReducedColWeightCondition` fails, `adosd4EffectiveOrder` equals `effectiveOrder`. -/
theorem adosd4EffectiveOrder_of_not_cond (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) {r_red : ℕ}
    (D_red : OSDDecomposition (hrsrReducedMatrix Q Hset) r_red) (Γ : ℕ)
    (hcond : ¬ ReducedColWeightCondition Q Hset D_red) :
    adosd4EffectiveOrder Q Hset D_red Γ =
      effectiveOrder (Fintype.card (HRSRRem Hset) - r_red) Γ := by
  classical
  rw [adosd4EffectiveOrder_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hcond

/-- The ADOSD$_4$ effective order never exceeds `effectiveOrder (|HRSRRem Hset| - r_red) Γ`. -/
theorem adosd4EffectiveOrder_le (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    {r_red : ℕ} (D_red : OSDDecomposition (hrsrReducedMatrix Q Hset) r_red) (Γ : ℕ) :
    adosd4EffectiveOrder Q Hset D_red Γ ≤
      effectiveOrder (Fintype.card (HRSRRem Hset) - r_red) Γ := by
  by_cases hcond : ReducedColWeightCondition Q Hset D_red
  · rw [adosd4EffectiveOrder_of_cond Q Hset D_red Γ hcond]; exact Nat.zero_le _
  · rw [adosd4EffectiveOrder_of_not_cond Q Hset D_red Γ hcond]

/-- Candidate set constructed by ADOSD$_4$: lifted candidates from the HRSR-reduced system at
order `adosd4EffectiveOrder` when HRSR succeeds, and backup full-system OSD candidates at order
`wBackup` when HRSR fails. -/
noncomputable def adosd4CandidateSet (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) (Γ wBackup : ℕ)
    {r_full r_red : ℕ} (D_full : OSDDecomposition Q.syndromeMatrix r_full)
    (D_red : OSDDecomposition (hrsrReducedMatrix Q Hset) r_red) : Finset (ι ⊕ ι → ZMod 2) := by
  classical
  exact if HRSRSucceeds Q Hset s e then
    (D_red.osdCandidates (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e)
      (adosd4EffectiveOrder Q Hset D_red Γ)).image
      (fun c' ↦ hrsrLift Hset c' (hrsrHighVec Hset e))
  else D_full.osdCandidates s e wBackup

/-- Definitional formula for `adosd4CandidateSet` for any decidability instance. -/
theorem adosd4CandidateSet_def (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) (Γ wBackup : ℕ) {r_full r_red : ℕ}
    (D_full : OSDDecomposition Q.syndromeMatrix r_full)
    (D_red : OSDDecomposition (hrsrReducedMatrix Q Hset) r_red)
    [Decidable (HRSRSucceeds Q Hset s e)] :
    adosd4CandidateSet Q Hset s e Γ wBackup D_full D_red =
      if HRSRSucceeds Q Hset s e then
        (D_red.osdCandidates (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e)
          (adosd4EffectiveOrder Q Hset D_red Γ)).image
          (fun c' ↦ hrsrLift Hset c' (hrsrHighVec Hset e))
      else D_full.osdCandidates s e wBackup := by
  rw [adosd4CandidateSet]
  by_cases h : HRSRSucceeds Q Hset s e <;> simp [h]

/-- On HRSR success, `adosd4CandidateSet` is the lifted reduced candidate set. -/
theorem adosd4CandidateSet_of_succeeds (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) (Γ wBackup : ℕ)
    {r_full r_red : ℕ} (D_full : OSDDecomposition Q.syndromeMatrix r_full)
    (D_red : OSDDecomposition (hrsrReducedMatrix Q Hset) r_red)
    (hSucc : HRSRSucceeds Q Hset s e) :
    adosd4CandidateSet Q Hset s e Γ wBackup D_full D_red =
      (D_red.osdCandidates (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e)
        (adosd4EffectiveOrder Q Hset D_red Γ)).image
        (fun c' ↦ hrsrLift Hset c' (hrsrHighVec Hset e)) := by
  classical
  rw [adosd4CandidateSet_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hSucc h

/-- On HRSR failure, `adosd4CandidateSet` falls back to `D_full.osdCandidates s e wBackup`. -/
theorem adosd4CandidateSet_of_not_succeeds (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) (Γ wBackup : ℕ)
    {r_full r_red : ℕ} (D_full : OSDDecomposition Q.syndromeMatrix r_full)
    (D_red : OSDDecomposition (hrsrReducedMatrix Q Hset) r_red)
    (hFail : ¬ HRSRSucceeds Q Hset s e) :
    adosd4CandidateSet Q Hset s e Γ wBackup D_full D_red =
      D_full.osdCandidates s e wBackup := by
  classical
  rw [adosd4CandidateSet_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hFail

/-- When HRSR succeeds and `ReducedColWeightCondition` holds, `adosd4CandidateSet` collapses to
the singleton containing the lifted reduced order-0 OSD output. -/
theorem adosd4CandidateSet_of_succeeds_of_cond (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) (Γ wBackup : ℕ)
    {r_full r_red : ℕ} (D_full : OSDDecomposition Q.syndromeMatrix r_full)
    (D_red : OSDDecomposition (hrsrReducedMatrix Q Hset) r_red)
    (hSucc : HRSRSucceeds Q Hset s e) (hcond : ReducedColWeightCondition Q Hset D_red) :
    adosd4CandidateSet Q Hset s e Γ wBackup D_full D_red =
      {hrsrLift Hset (D_red.osd0Output (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e))
        (hrsrHighVec Hset e)} := by
  rw [adosd4CandidateSet_of_succeeds Q Hset s e Γ wBackup D_full D_red hSucc,
    adosd4EffectiveOrder_of_cond Q Hset D_red Γ hcond, osdCandidates_zero, Finset.image_singleton]

/-- The ADOSD$_4$ candidate set is always nonempty. -/
theorem adosd4CandidateSet_nonempty (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) (Γ wBackup : ℕ)
    {r_full r_red : ℕ} (D_full : OSDDecomposition Q.syndromeMatrix r_full)
    (D_red : OSDDecomposition (hrsrReducedMatrix Q Hset) r_red) :
    (adosd4CandidateSet Q Hset s e Γ wBackup D_full D_red).Nonempty := by
  by_cases hSucc : HRSRSucceeds Q Hset s e
  · rw [adosd4CandidateSet_of_succeeds Q Hset s e Γ wBackup D_full D_red hSucc]
    exact ⟨_, Finset.mem_image_of_mem _
      (D_red.osd0Output_mem_osdCandidates (hrsrReducedSyndrome Q Hset s e)
        (hrsrRemVec Hset e) _)⟩
  · rw [adosd4CandidateSet_of_not_succeeds Q Hset s e Γ wBackup D_full D_red hSucc]
    exact ⟨_, D_full.osd0Output_mem_osdCandidates s e wBackup⟩

/-- Whenever HRSR succeeds and the budget satisfies `1 ≤ Γ`, the ADOSD$_4$ candidate set has
cardinality at most `Γ`. -/
theorem card_adosd4CandidateSet_le_of_succeeds (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) {Γ : ℕ} (hΓ : 1 ≤ Γ)
    (wBackup : ℕ) {r_full r_red : ℕ} (D_full : OSDDecomposition Q.syndromeMatrix r_full)
    (D_red : OSDDecomposition (hrsrReducedMatrix Q Hset) r_red)
    (hSucc : HRSRSucceeds Q Hset s e) :
    (adosd4CandidateSet Q Hset s e Γ wBackup D_full D_red).card ≤ Γ := by
  rw [adosd4CandidateSet_of_succeeds Q Hset s e Γ wBackup D_full D_red hSucc]
  calc
    ((D_red.osdCandidates (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e)
        (adosd4EffectiveOrder Q Hset D_red Γ)).image
        (fun c' ↦ hrsrLift Hset c' (hrsrHighVec Hset e))).card
        ≤ (D_red.osdCandidates (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e)
            (adosd4EffectiveOrder Q Hset D_red Γ)).card := Finset.card_image_le
    _ = osdWCandidateCount (Fintype.card (HRSRRem Hset) - r_red)
          (adosd4EffectiveOrder Q Hset D_red Γ) := by
          rw [D_red.card_osdCandidates, osdWCandidateCount_apply]
    _ ≤ osdWCandidateCount (Fintype.card (HRSRRem Hset) - r_red)
          (effectiveOrder (Fintype.card (HRSRRem Hset) - r_red) Γ) :=
          osdWCandidateCount_mono_order (adosd4EffectiveOrder_le Q Hset D_red Γ)
    _ ≤ Γ := osdWCandidateCount_effectiveOrder_le hΓ

/-- Every candidate in `adosd4CandidateSet` reproduces a valid syndrome `s`. -/
theorem adosd4CandidateSet_valid (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    {s : ρ → ZMod 2} (hs : ∃ e0, Q.syndrome e0 = s) (e : ι ⊕ ι → ZMod 2) (Γ wBackup : ℕ)
    {r_full r_red : ℕ} (D_full : OSDDecomposition Q.syndromeMatrix r_full)
    (D_red : OSDDecomposition (hrsrReducedMatrix Q Hset) r_red) {c : ι ⊕ ι → ZMod 2}
    (hc : c ∈ adosd4CandidateSet Q Hset s e Γ wBackup D_full D_red) :
    IsValidEstimate Q s c := by
  rw [isValidEstimate_iff]
  by_cases hSucc : HRSRSucceeds Q Hset s e
  · rw [adosd4CandidateSet_of_succeeds Q Hset s e Γ wBackup D_full D_red hSucc,
      Finset.mem_image] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    exact hrsr_osd_lift_valid Q Hset hSucc D_red _ hc'
  · rw [adosd4CandidateSet_of_not_succeeds Q Hset s e Γ wBackup D_full D_red hSucc] at hc
    rw [Q.syndrome_def]
    exact D_full.osdCandidates_valid (by simpa only [Q.syndrome_def] using hs) e wBackup hc

/-- Full ADOSD$_4$ decoder applying a candidate-selection rule `pick` to `adosd4CandidateSet`. -/
noncomputable def adosd4Run (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) (Γ wBackup : ℕ) {r_full r_red : ℕ}
    (D_full : OSDDecomposition Q.syndromeMatrix r_full)
    (D_red : OSDDecomposition (hrsrReducedMatrix Q Hset) r_red)
    (pick : Finset (ι ⊕ ι → ZMod 2) → (ι ⊕ ι → ZMod 2)) : ι ⊕ ι → ZMod 2 :=
  pick (adosd4CandidateSet Q Hset s e Γ wBackup D_full D_red)

/-- Unapplied definitional equation for `adosd4Run`. -/
theorem adosd4Run_def (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) (Γ wBackup : ℕ) {r_full r_red : ℕ}
    (D_full : OSDDecomposition Q.syndromeMatrix r_full)
    (D_red : OSDDecomposition (hrsrReducedMatrix Q Hset) r_red)
    (pick : Finset (ι ⊕ ι → ZMod 2) → (ι ⊕ ι → ZMod 2)) :
    adosd4Run Q Hset s e Γ wBackup D_full D_red pick =
      pick (adosd4CandidateSet Q Hset s e Γ wBackup D_full D_red) := by rfl

/-- Whenever `pick` selects from nonempty candidate sets, `adosd4Run` returns an element of
`adosd4CandidateSet`. -/
theorem adosd4Run_mem_candidateSet (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) (Γ wBackup : ℕ) {r_full r_red : ℕ}
    (D_full : OSDDecomposition Q.syndromeMatrix r_full)
    (D_red : OSDDecomposition (hrsrReducedMatrix Q Hset) r_red)
    {pick : Finset (ι ⊕ ι → ZMod 2) → (ι ⊕ ι → ZMod 2)}
    (hpick : ∀ C, C.Nonempty → pick C ∈ C) :
    adosd4Run Q Hset s e Γ wBackup D_full D_red pick ∈
      adosd4CandidateSet Q Hset s e Γ wBackup D_full D_red :=
  hpick _ (adosd4CandidateSet_nonempty Q Hset s e Γ wBackup D_full D_red)

/-- End-to-end syndrome soundness of ADOSD$_4$: for every valid syndrome `s` and any selection
rule `pick` choosing from nonempty sets, `adosd4Run` outputs a valid error estimate for `s`. -/
theorem adosd4Run_valid (Q : QuantumCode.StabilizerCode ι ρ) (Hset : Finset (ι ⊕ ι))
    {s : ρ → ZMod 2} (hs : ∃ e0, Q.syndrome e0 = s) (e : ι ⊕ ι → ZMod 2) (Γ wBackup : ℕ)
    {r_full r_red : ℕ} (D_full : OSDDecomposition Q.syndromeMatrix r_full)
    (D_red : OSDDecomposition (hrsrReducedMatrix Q Hset) r_red)
    {pick : Finset (ι ⊕ ι → ZMod 2) → (ι ⊕ ι → ZMod 2)}
    (hpick : ∀ C, C.Nonempty → pick C ∈ C) :
    IsValidEstimate Q s (adosd4Run Q Hset s e Γ wBackup D_full D_red pick) :=
  adosd4CandidateSet_valid Q Hset hs e Γ wBackup D_full D_red
    (adosd4Run_mem_candidateSet Q Hset s e Γ wBackup D_full D_red hpick)

/-- End-to-end pruning theorem for ADOSD$_4$: when HRSR succeeds and `ReducedColWeightCondition`
holds, the effective order collapses to `0`, the candidate set is the singleton lifted reduced
order-0 output, and the ADOSD$_4$ output is degenerate to every lifted candidate of reduced
order-`w` OSD for every `w : ℕ`. -/
theorem adosd4Run_pruned_degenerate_to_any_order (Q : QuantumCode.StabilizerCode ι ρ)
    (Hset : Finset (ι ⊕ ι)) (s : ρ → ZMod 2) (e : ι ⊕ ι → ZMod 2) (Γ wBackup : ℕ)
    {r_full r_red : ℕ} (D_full : OSDDecomposition Q.syndromeMatrix r_full)
    (D_red : OSDDecomposition (hrsrReducedMatrix Q Hset) r_red)
    {pick : Finset (ι ⊕ ι → ZMod 2) → (ι ⊕ ι → ZMod 2)}
    (hpick : ∀ C, C.Nonempty → pick C ∈ C) (hSucc : HRSRSucceeds Q Hset s e)
    (hcond : ReducedColWeightCondition Q Hset D_red) :
    adosd4EffectiveOrder Q Hset D_red Γ = 0 ∧
      adosd4CandidateSet Q Hset s e Γ wBackup D_full D_red =
        {hrsrLift Hset (D_red.osd0Output (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e))
          (hrsrHighVec Hset e)} ∧
      ∀ (w : ℕ) (c' : HRSRRem Hset → ZMod 2),
        c' ∈ D_red.osdCandidates (hrsrReducedSyndrome Q Hset s e) (hrsrRemVec Hset e) w →
        Q.IsDegenerate (adosd4Run Q Hset s e Γ wBackup D_full D_red pick)
          (hrsrLift Hset c' (hrsrHighVec Hset e)) := by
  have hord := adosd4EffectiveOrder_of_cond Q Hset D_red Γ hcond
  have hset := adosd4CandidateSet_of_succeeds_of_cond Q Hset s e Γ wBackup D_full D_red hSucc hcond
  have hmem := adosd4Run_mem_candidateSet Q Hset s e Γ wBackup D_full D_red hpick
  rw [hset, Finset.mem_singleton] at hmem
  refine ⟨hord, hset, fun w c' hc' ↦ ?_⟩
  rw [hmem]
  exact Q.isDegenerate_equivalence.symm
    (hrsrLift_osdCandidate_isDegenerate_osd0 Q Hset D_red hcond s e w hc')

/-- ADOSD$_4$ instantiated with `deltaADDPick` always produces a `δ`-ADD optimal estimate over
its candidate set, and matches every valid syndrome `s`. -/
theorem adosd4Run_deltaADDPick_spec (Q : QuantumCode.StabilizerCode ι ρ) (δ : ℕ)
    (prob : (ι ⊕ ι → ZMod 2) → ℝ) (Hset : Finset (ι ⊕ ι))
    {s : ρ → ZMod 2} (hs : ∃ e0, Q.syndrome e0 = s) (e : ι ⊕ ι → ZMod 2) (Γ wBackup : ℕ)
    {r_full r_red : ℕ} (D_full : OSDDecomposition Q.syndromeMatrix r_full)
    (D_red : OSDDecomposition (hrsrReducedMatrix Q Hset) r_red) :
    IsValidEstimate Q s (adosd4Run Q Hset s e Γ wBackup D_full D_red (deltaADDPick Q δ prob)) ∧
      IsDeltaADDOptimal Q δ prob (adosd4CandidateSet Q Hset s e Γ wBackup D_full D_red)
        (adosd4Run Q Hset s e Γ wBackup D_full D_red (deltaADDPick Q δ prob)) :=
  ⟨adosd4Run_valid Q Hset hs e Γ wBackup D_full D_red (fun _ hC ↦ deltaADDPick_mem Q δ prob hC),
    deltaADDPick_isOptimal Q δ prob
      (adosd4CandidateSet_nonempty Q Hset s e Γ wBackup D_full D_red)⟩

end ADOSD4

end Papers.arxiv_2412_21118
