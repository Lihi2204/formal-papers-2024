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

public import PaperLib.InformationTheory.QuantumCode.CSS
public import PaperLib.InformationTheory.QuantumCode.Stabilizer
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2412_21118.ADOSD
public import Papers.arxiv_2412_21118.ApproximateDegenerate
public import Papers.arxiv_2412_21118.HRSR
public import Papers.arxiv_2412_21118.OSD
public import Papers.arxiv_2412_21118.ReliabilityBP

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Quantum Code Witnesses, DFS Tree Verification, and Rotated Surface Code Analysis

Concrete stabilizer/CSS witnesses, DFS flip-tree verification, and rotated surface code
partial-pruning and `0`-ADD sharpness witnesses for `arXiv:2412.21118v4` under standard Lean axioms.

## Main declarations
* `fig1DfsNodes`, `dfsFlipList_four_two_eq_fig1`: 11-node preorder check of `dfsFlipList 4 2`.
* `rotatedSurface9CSSCode`, `rotatedSurface9Code`, `rotatedSurface9LogicalMatrix`,
  `rotatedSurface9Code_rank`, `rotatedSurface9Code_logicalQubits`,
  `rotatedSurface9Code_isLogicalMatrix`, `rotatedSurface9_xBar_mem_and_notMem`,
  `rotatedSurface9Code_minDist`, `rotatedSurface9Code_exists_degenerate_stabilizer`:
  degenerate `[[9, 1, 3]]` surface code.
* `rotatedSurface9_hrsr_adosd4_witness`, `fiveQubitCode_hrsr_witness`: joint HRSR/`adosd4Run`
  witnesses on `rotatedSurface9Code` and non-CSS `QuantumCode.fiveQubitCode`.
* `rotatedSurface9_partial_pruning_bounds`, `rotatedSurface9_zeroADD_cannot_prune_stabilizer_cols`:
  partial pruning (`6` of `10` columns) and `0`-ADD vs `9`-ADD suboptimality.

## Source correspondence (`arXiv:2412.21118v4`, `BPOSD_TIT_v4.4.tex`)
*  (L1025–1058): `fig1DfsNodes`, `dfsFlipList_four_two_eq_fig1`.
* , ,  (L615–675, L1232–1293):
  `rotatedSurface9_hrsr_adosd4_witness`, `fiveQubitCode_hrsr_witness`.
* ,  (L1147–1211, L1496–1529):
  `rotatedSurface9Code`, `rotatedSurface9Code_minDist`,
  `rotatedSurface9_partial_pruning_bounds`, `rotatedSurface9_zeroADD_cannot_prune_stabilizer_cols`.
-/

public section

namespace Papers.arxiv_2412_21118

open Matrix

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a; exacts [Or.inl rfl, Or.inr rfl]
private theorem zmod2_vec_add_self {α : Type*} (u : α → ZMod 2) : u + u = 0 :=
  funext fun x ↦ zmod2_add_self (u x)
private theorem zmod2_vec_add_cancel_left {α : Type*} (u v : α → ZMod 2) : u + (u + v) = v := by
  rw [← add_assoc, zmod2_vec_add_self, zero_add]
private theorem rank_eq_card_of_vecMul_eq_zero {m : ℕ} {α : Type*} [Fintype α]
    (M : Matrix (Fin m) α (ZMod 2)) (h : ∀ a : Fin m → ZMod 2, a ᵥ* M = 0 → a = 0) :
    M.rank = m := by
  have hli : LinearIndependent (ZMod 2) M.row := Fintype.linearIndependent_iff.mpr fun a ha _ ↦ by
    rw [h a (funext fun j ↦ by simpa [Matrix.vecMul, dotProduct, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using congrFun ha j), Pi.zero_apply]
  have hc := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy M) hli
  rw [Matrix.finrank_generatedBy, Fintype.card_fin] at hc; exact hc.symm
private theorem hammingNorm_comp_le_symplecticWeight {ι : Type*} [Fintype ι] (v : ι ⊕ ι → ZMod 2) :
    hammingNorm (v ∘ Sum.inl) ≤ QuantumCode.symplecticWeight v ∧
      hammingNorm (v ∘ Sum.inr) ≤ QuantumCode.symplecticWeight v := by
  rw [QuantumCode.symplecticWeight_def, hammingNorm, hammingNorm]
  exact ⟨Finset.card_le_card fun _ h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Or.inl (Finset.mem_filter.mp h).2⟩, Finset.card_le_card fun _ h ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mp h).2⟩⟩

/-! ### Section 1: Preorder Verification of the Length-4 Weight-2 DFS Tree -/

/-- Preorder list of all 11 vectors in `Fin 4 → ZMod 2` of weight at most `2` in the DFS tree. -/
def fig1DfsNodes : List (Fin 4 → ZMod 2) :=
  [![0, 0, 0, 0], ![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1],
   ![0, 1, 0, 0], ![0, 1, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 1, 1], ![0, 0, 0, 1]]
/-- Definitional unfolding of `fig1DfsNodes`. -/
theorem fig1DfsNodes_def : fig1DfsNodes = [![0, 0, 0, 0], ![1, 0, 0, 0], ![1, 1, 0, 0],
    ![1, 0, 1, 0], ![1, 0, 0, 1], ![0, 1, 0, 0], ![0, 1, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 0],
    ![0, 0, 1, 1], ![0, 0, 0, 1]] := by rfl
/-- Exact preorder equality between `dfsFlipList 4 2` and the 11-node tree `fig1DfsNodes`. -/
theorem dfsFlipList_four_two_eq_fig1 : dfsFlipList 4 2 = fig1DfsNodes := by
  apply List.map_injective_iff.mpr List.ofFn_injective
  rw [dfsFlipList_def]; simp only [dfsSubtree_succ, dfsSubtree_zero]; decide

/-! ### Section 2: Degenerate CSS `[[9, 1, 3]]` Rotated Surface Code -/

/-- Binary `X`-check matrix of the `3 × 3` rotated surface code on `Fin 9`. -/
@[expose] def rotatedSurface9CheckX : Matrix (Fin 4) (Fin 9) (ZMod 2) :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 | 0, 1 | 0, 3 | 0, 4 | 1, 4 | 1, 5 | 1, 7 | 1, 8 | 2, 1 | 2, 2 | 3, 6 | 3, 7 => 1
    | _, _ => 0
/-- Binary `Z`-check matrix of the `3 × 3` rotated surface code on `Fin 9`. -/
@[expose] def rotatedSurface9CheckZ : Matrix (Fin 4) (Fin 9) (ZMod 2) :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 1 | 0, 2 | 0, 4 | 0, 5 | 1, 3 | 1, 4 | 1, 6 | 1, 7 | 2, 0 | 2, 3 | 3, 5 | 3, 8 => 1
    | _, _ => 0
/-- The `[[9, 1, 3]]` rotated surface code as a `TauCeti.CSSCode` over `ZMod 2`. -/
def rotatedSurface9CSSCode : TauCeti.CSSCode (ZMod 2) (Fin 9) (Fin 4) (Fin 4) :=
  ⟨rotatedSurface9CheckX, rotatedSurface9CheckZ, by decide⟩
@[simp] theorem rotatedSurface9CSSCode_checkX :
    rotatedSurface9CSSCode.checkX = rotatedSurface9CheckX := by rfl
@[simp] theorem rotatedSurface9CSSCode_checkZ :
    rotatedSurface9CSSCode.checkZ = rotatedSurface9CheckZ := by rfl
/-- The `[[9, 1, 3]]` rotated surface code embedded into `QuantumCode.StabilizerCode`. -/
def rotatedSurface9Code : QuantumCode.StabilizerCode (Fin 9) (Fin 4 ⊕ Fin 4) :=
  QuantumCode.StabilizerCode.ofCSSCode rotatedSurface9CSSCode
/-- Definitional unfolding of `rotatedSurface9Code`. -/
theorem rotatedSurface9Code_def :
    rotatedSurface9Code = QuantumCode.StabilizerCode.ofCSSCode rotatedSurface9CSSCode := by rfl
/-- Block check matrix of `rotatedSurface9Code`. -/
@[simp] theorem rotatedSurface9Code_checkMatrix : rotatedSurface9Code.checkMatrix =
    Matrix.fromBlocks rotatedSurface9CheckX 0 0 rotatedSurface9CheckZ := by
  rw [rotatedSurface9Code_def, QuantumCode.StabilizerCode.ofCSSCode_checkMatrix]; rfl
/-- Block syndrome matrix of `rotatedSurface9Code`. -/
theorem rotatedSurface9Code_syndromeMatrix : rotatedSurface9Code.syndromeMatrix =
    Matrix.fromBlocks 0 rotatedSurface9CheckX rotatedSurface9CheckZ 0 := by
  rw [rotatedSurface9Code_def, QuantumCode.StabilizerCode.ofCSSCode_syndromeMatrix]; rfl
/-- Logical operator matrix for `rotatedSurface9Code` (`X_0 X_3 X_6` and `Z_0 Z_1 Z_2`). -/
@[expose] def rotatedSurface9LogicalMatrix : Matrix (Fin 2) (Fin 9 ⊕ Fin 9) (ZMod 2) :=
  Matrix.of fun r c ↦ match r, c with
    | 0, Sum.inl 0 | 0, Sum.inl 3 | 0, Sum.inl 6 | 1, Sum.inr 0 | 1, Sum.inr 1 | 1, Sum.inr 2 => 1
    | _, _ => 0

private theorem mem_rotatedSurface9_stab {u : Fin 9 ⊕ Fin 9 → ZMod 2}
    (hu : u ∈ rotatedSurface9Code.stabilizerSpace) :
    (∃ aX, aX ᵥ* rotatedSurface9CheckX = u ∘ Sum.inl) ∧
      ∃ aZ, aZ ᵥ* rotatedSurface9CheckZ = u ∘ Sum.inr := by
  rw [rotatedSurface9Code_def, QuantumCode.StabilizerCode.ofCSSCode_mem_stabilizerSpace_iff] at hu
  exact ⟨(TauCeti.CSSCode.mem_stabX_iff _).mp hu.1, (TauCeti.CSSCode.mem_stabZ_iff _).mp hu.2⟩
private theorem rotatedSurface9_logical_comp (b : Fin 2 → ZMod 2) :
    (b ᵥ* rotatedSurface9LogicalMatrix) ∘ Sum.inl =
        b 0 • (rotatedSurface9LogicalMatrix.row 0 ∘ Sum.inl) ∧
      (b ᵥ* rotatedSurface9LogicalMatrix) ∘ Sum.inr =
        b 1 • (rotatedSurface9LogicalMatrix.row 1 ∘ Sum.inr) := by revert b; decide
private theorem rotatedSurface9_xBar_not_in_stabX : ∀ a : Fin 4 → ZMod 2,
    a ᵥ* rotatedSurface9CheckX ≠ (rotatedSurface9LogicalMatrix.row 0 ∘ Sum.inl) := by decide

/-- The check matrix of `rotatedSurface9Code` has rank `8`. -/
theorem rotatedSurface9Code_rank : rotatedSurface9Code.checkMatrix.rank = 8 := by
  rw [rotatedSurface9Code_def, QuantumCode.StabilizerCode.ofCSSCode_rank,
    rotatedSurface9CSSCode_checkX, rotatedSurface9CSSCode_checkZ,
    rank_eq_card_of_vecMul_eq_zero rotatedSurface9CheckX (by decide),
    rank_eq_card_of_vecMul_eq_zero rotatedSurface9CheckZ (by decide)]
/-- The `[[9, 1, 3]]` rotated surface code encodes `1` logical qubit. -/
theorem rotatedSurface9Code_logicalQubits : rotatedSurface9Code.logicalQubits = 1 := by
  rw [QuantumCode.StabilizerCode.logicalQubits_def, rotatedSurface9Code_rank, Fintype.card_fin]

/-- `rotatedSurface9LogicalMatrix` is a valid logical operator matrix for `rotatedSurface9Code`. -/
theorem rotatedSurface9Code_isLogicalMatrix :
    rotatedSurface9Code.IsLogicalMatrix rotatedSurface9LogicalMatrix := by
  have hL : rotatedSurface9LogicalMatrix.generatedBy ≤ rotatedSurface9Code.normalizerSpace := by
    rw [QuantumCode.StabilizerCode.normalizerSpace_def, rotatedSurface9Code_syndromeMatrix,
      Matrix.generatedBy_le_checkedBy_iff]; decide
  have hinf : rotatedSurface9Code.stabilizerSpace ⊓ rotatedSurface9LogicalMatrix.generatedBy =
      ⊥ := by
    rw [eq_bot_iff]; intro v hv; rcases Submodule.mem_inf.mp hv with ⟨hvS, hvL⟩
    rcases mem_rotatedSurface9_stab hvS with ⟨⟨aX, haX⟩, ⟨aZ, haZ⟩⟩
    obtain ⟨b, rfl⟩ := Matrix.mem_generatedBy_iff.mp hvL
    have hb0 : b 0 = 0 := (zmod2_eq_zero_or_one (b 0)).resolve_right fun h1 ↦
      rotatedSurface9_xBar_not_in_stabX aX (by
        rw [(rotatedSurface9_logical_comp b).1, h1, one_smul] at haX; exact haX)
    have hb1 : b 1 = 0 := (zmod2_eq_zero_or_one (b 1)).resolve_right fun h1 ↦
      (by decide : ∀ a : Fin 4 → ZMod 2, a ᵥ* rotatedSurface9CheckZ ≠
        (rotatedSurface9LogicalMatrix.row 1 ∘ Sum.inr)) aZ (by
          rw [(rotatedSurface9_logical_comp b).2, h1, one_smul] at haZ; exact haZ)
    rw [Submodule.mem_bot, (by ext r; fin_cases r <;> simp [hb0, hb1] : b = 0), Matrix.zero_vecMul]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    rotatedSurface9Code.stabilizerSpace rotatedSurface9LogicalMatrix.generatedBy
  rw [hinf, finrank_bot, add_zero, rotatedSurface9Code.finrank_stabilizerSpace,
    rotatedSurface9Code_rank, Matrix.finrank_generatedBy,
    rank_eq_card_of_vecMul_eq_zero rotatedSurface9LogicalMatrix (by decide)] at hsup
  exact (QuantumCode.StabilizerCode.isLogicalMatrix_def _ _).mpr ⟨hL,
    Submodule.eq_of_le_of_finrank_eq (sup_le rotatedSurface9Code.stabilizerSpace_le_normalizerSpace
      hL) (by rw [hsup, rotatedSurface9Code.finrank_normalizerSpace, rotatedSurface9Code_rank,
        Fintype.card_fin])⟩

/-- Logical operator `X_0 X_3 X_6` lies in the normalizer space but outside the stabilizer space
of `rotatedSurface9Code`. -/
theorem rotatedSurface9_xBar_mem_and_notMem :
    rotatedSurface9LogicalMatrix.row 0 ∈ rotatedSurface9Code.normalizerSpace ∧
      rotatedSurface9LogicalMatrix.row 0 ∉ rotatedSurface9Code.stabilizerSpace :=
  ⟨((QuantumCode.StabilizerCode.isLogicalMatrix_def _ _).mp rotatedSurface9Code_isLogicalMatrix).1
      (Matrix.row_mem_generatedBy _ 0), fun hS ↦
    let ⟨⟨aX, haX⟩, _⟩ := mem_rotatedSurface9_stab hS; rotatedSurface9_xBar_not_in_stabX aX haX⟩

/-- The `[[9, 1, 3]]` rotated surface code has minimum Pauli distance `3`. -/
theorem rotatedSurface9Code_minDist : rotatedSurface9Code.minDist = 3 := by
  have hL := (QuantumCode.StabilizerCode.isLogicalMatrix_def _ _).mp
    rotatedSurface9Code_isLogicalMatrix
  refine le_antisymm ((by rw [QuantumCode.symplecticWeight_def]; decide :
      QuantumCode.symplecticWeight (rotatedSurface9LogicalMatrix.row 0) = 3) ▸
    rotatedSurface9Code.minDist_le rotatedSurface9_xBar_mem_and_notMem.1
      rotatedSurface9_xBar_mem_and_notMem.2) ?_
  apply rotatedSurface9Code.le_minDist (by rw [rotatedSurface9Code_logicalQubits]; omega)
  intro v hvN hvS; rcases Submodule.mem_sup.mp (hL.2.symm ▸ hvN) with ⟨u, huS, w, hwL, rfl⟩
  obtain ⟨b, rfl⟩ := Matrix.mem_generatedBy_iff.mp hwL
  have hb_ne : b ≠ 0 := fun hb ↦ hvS (by subst hb; simpa using huS)
  rcases mem_rotatedSurface9_stab huS with ⟨⟨aX, haX⟩, ⟨aZ, haZ⟩⟩
  rcases zmod2_eq_zero_or_one (b 0) with hb0 | hb0 <;>
    rcases zmod2_eq_zero_or_one (b 1) with hb1 | hb1
  · exact False.elim (hb_ne (by ext r; fin_cases r <;> simp [hb0, hb1]))
  · have hc : (u + b ᵥ* rotatedSurface9LogicalMatrix) ∘ Sum.inr =
        aZ ᵥ* rotatedSurface9CheckZ + (rotatedSurface9LogicalMatrix.row 1 ∘ Sum.inr) := by
      change (u ∘ Sum.inr) + ((b ᵥ* rotatedSurface9LogicalMatrix) ∘ Sum.inr) = _
      rw [← haZ, (rotatedSurface9_logical_comp b).2, hb1, one_smul]
    exact (hc ▸ (by decide : ∀ a : Fin 4 → ZMod 2, 3 ≤ hammingNorm
      (a ᵥ* rotatedSurface9CheckZ + (rotatedSurface9LogicalMatrix.row 1 ∘ Sum.inr))) aZ).trans
      (hammingNorm_comp_le_symplecticWeight _).2
  all_goals
    have hc : (u + b ᵥ* rotatedSurface9LogicalMatrix) ∘ Sum.inl =
        aX ᵥ* rotatedSurface9CheckX + (rotatedSurface9LogicalMatrix.row 0 ∘ Sum.inl) := by
      change (u ∘ Sum.inl) + ((b ᵥ* rotatedSurface9LogicalMatrix) ∘ Sum.inl) = _
      rw [← haX, (rotatedSurface9_logical_comp b).1, hb0, one_smul]
    exact (hc ▸ (by decide : ∀ a : Fin 4 → ZMod 2, 3 ≤ hammingNorm
      (a ᵥ* rotatedSurface9CheckX + (rotatedSurface9LogicalMatrix.row 0 ∘ Sum.inl))) aX).trans
      (hammingNorm_comp_le_symplecticWeight _).1

/-- Boundary stabilizer `X_1 X_2` has Pauli weight `2`, strictly below the minimum distance `3`. -/
theorem rotatedSurface9Code_boundaryRow_symplecticWeight :
    QuantumCode.symplecticWeight (rotatedSurface9Code.checkMatrix.row (Sum.inl 2)) = 2 := by
  rw [rotatedSurface9Code_checkMatrix, QuantumCode.symplecticWeight_def]; decide
/-- `rotatedSurface9Code` is degenerate: it possesses a nonzero stabilizer of Pauli weight `< 3`. -/
theorem rotatedSurface9Code_exists_degenerate_stabilizer :
    ∃ g ∈ rotatedSurface9Code.stabilizerSpace,
      g ≠ 0 ∧ QuantumCode.symplecticWeight g < rotatedSurface9Code.minDist :=
  ⟨rotatedSurface9Code.checkMatrix.row (Sum.inl 2),
    row_mem_stabilizerSpace rotatedSurface9Code (Sum.inl 2),
    QuantumCode.symplecticWeight_pos_iff.mp
      (by rw [rotatedSurface9Code_boundaryRow_symplecticWeight]; omega),
    by rw [rotatedSurface9Code_boundaryRow_symplecticWeight, rotatedSurface9Code_minDist]; omega⟩

/-! ### Section 3: Non-Vacuous End-to-End `HRSR + ADOSD_4` Witnesses -/

/-- Quaternary belief distribution `(11/20, 9/20, 0, 0)` with pure-`X` uncertainty. -/
noncomputable def pureXLowBelief : QuatBelief
  | .I => 11 / 20 | .X => 9 / 20 | .Y => 0 | .Z => 0
@[simp] theorem pureXLowBelief_I : pureXLowBelief .I = 11 / 20 := by rfl
@[simp] theorem pureXLowBelief_X : pureXLowBelief .X = 9 / 20 := by rfl
@[simp] theorem pureXLowBelief_Y : pureXLowBelief .Y = 0 := by rfl
@[simp] theorem pureXLowBelief_Z : pureXLowBelief .Z = 0 := by rfl
/-- `pureXLowBelief` is a valid quaternary probability distribution with hard decision `.I`. -/
theorem isQuatProbDist_pureXLowBelief :
    IsQuatProbDist pureXLowBelief ∧ quatHardDecision pureXLowBelief = .I :=
  ⟨(isQuatProbDist_iff _).mpr ⟨fun p ↦ by cases p <;> simp <;> norm_num, by simp; norm_num⟩,
    by rw [quatHardDecision_def, quatMax_def]; norm_num⟩
/-- Hard-decision reliability vector `η = 6` on `Fin 9`. -/
def rotatedSurface9Eta : Fin 9 → ℤ := fun _ ↦ 6
/-- Per-qubit belief state on `Fin 9` with `pureXLowBelief` on qubits `1, 2`. -/
noncomputable def rotatedSurface9Belief (i : Fin 9) : QuatBelief :=
  if i = 1 ∨ i = 2 then pureXLowBelief else depolarizingInit (1 / 1000)
/-- `rotatedSurface9Belief` consists of valid quaternary distributions with hard decision `0`. -/
theorem rotatedSurface9Belief_prob_and_hardDec :
    (∀ i, IsQuatProbDist (rotatedSurface9Belief i)) ∧
      pauliVecToBinary (fun i ↦ quatHardDecision (rotatedSurface9Belief i)) = 0 := by
  have hHD (i : Fin 9) : quatHardDecision (rotatedSurface9Belief i) = .I := by
    dsimp [rotatedSurface9Belief]; split_ifs
    exacts [isQuatProbDist_pureXLowBelief.2, quatHardDecision_depolarizingInit (by norm_num)]
  refine ⟨fun i ↦ ?_, by ext (i | i) <;> simp [hHD]⟩
  dsimp [rotatedSurface9Belief]; split_ifs
  exacts [isQuatProbDist_pureXLowBelief.1,
    isQuatProbDist_depolarizingInit (by norm_num) (by norm_num)]
/-- Highly reliable coordinate subset leaving only `Sum.inl 1` and `Sum.inl 2` outside. -/
def rotatedSurface9Hset : Finset (Fin 9 ⊕ Fin 9) := Finset.univ \ {Sum.inl 1, Sum.inl 2}
/-- Definitional unfolding of `rotatedSurface9Hset`. -/
theorem rotatedSurface9Hset_def :
    rotatedSurface9Hset = Finset.univ \ {Sum.inl 1, Sum.inl 2} := by rfl
/-- At `T = 5` and `θ = 99 / 100`, `highlyReliableSet` equals `rotatedSurface9Hset`. -/
theorem highlyReliableSet_rotatedSurface9 :
    highlyReliableSet 5 (99 / 100) rotatedSurface9Eta rotatedSurface9Belief =
      rotatedSurface9Hset := by
  ext c; rw [mem_highlyReliableSet_iff, isHighlyReliable_iff, rotatedSurface9Hset_def]
  rcases c with i | i <;> fin_cases i <;> simp [rotatedSurface9Eta, rotatedSurface9Belief,
    softReliabilityX_def, softReliabilityZ_def] <;> norm_num

private def fullRowEquiv0 : Fin 8 ⊕ Fin 0 ≃ Fin 4 ⊕ Fin 4 :=
  (Equiv.sumEmpty (Fin 8) (Fin 0)).trans (finSumFinEquiv (m := 4) (n := 4)).symm
private def fullColEquiv0 : Fin 8 ⊕ Fin 10 ≃ Fin 9 ⊕ Fin 9 where
  toFun := Sum.elim ![Sum.inr 0, Sum.inr 8, Sum.inr 2, Sum.inr 6, Sum.inl 1, Sum.inl 7,
    Sum.inl 0, Sum.inl 8] ![Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inr 1,
    Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 7]
  invFun := Sum.elim ![Sum.inl 6, Sum.inl 4, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3,
    Sum.inr 4, Sum.inl 5, Sum.inl 7] ![Sum.inl 0, Sum.inr 5, Sum.inl 2, Sum.inr 6, Sum.inr 7,
    Sum.inr 8, Sum.inl 3, Sum.inr 9, Sum.inl 1]
  left_inv x := by revert x; decide
  right_inv y := by revert y; decide
private def finZeroEquivCard : Fin 0 ≃ Fin (Fintype.card (Fin 4 ⊕ Fin 4) - 8) := finCongr (by simp)
private def finTenEquivCard : Fin 10 ≃ Fin (Fintype.card (Fin 9 ⊕ Fin 9) - 8) := finCongr (by simp)

/-- Full-system `rowOp = 1` `OSDDecomposition` of `rotatedSurface9Code.syndromeMatrix`. -/
def rotatedSurface9FullDecomp : OSDDecomposition rotatedSurface9Code.syndromeMatrix 8 where
  rowOp := 1; rowOp_isUnit := isUnit_one
  rowEquiv := (Equiv.sumCongr (Equiv.refl (Fin 8)) finZeroEquivCard.symm).trans fullRowEquiv0
  colEquiv := (Equiv.sumCongr (Equiv.refl (Fin 8)) finTenEquivCard.symm).trans fullColEquiv0
  rightBlock i j := rotatedSurface9Code.syndromeMatrix (fullRowEquiv0 (Sum.inl i))
    (fullColEquiv0 (Sum.inr (finTenEquivCard.symm j)))
  eq_fromBlocks := by
    rw [Matrix.one_mul]; ext (i | j) (k | _)
    · simp only [Matrix.submatrix_apply, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.refl_apply, rotatedSurface9Code_syndromeMatrix]; revert i k; decide
    · rfl
    all_goals exact Fin.elim0 (finZeroEquivCard.symm j)

private theorem card_rotatedSurface9Rem : Fintype.card (HRSRRem rotatedSurface9Hset) = 2 := by
  rw [card_hrsrRem, Fintype.card_fin, (by decide : rotatedSurface9Hset.card = 16)]
private theorem sumInrZero_notMem_rotatedSurface9HighRowSet :
    (Sum.inr 0 : Fin 4 ⊕ Fin 4) ∉ hrsrHighRowSet rotatedSurface9Code rotatedSurface9Hset := by
  rw [notMem_hrsrHighRowSet_iff]
  exact ⟨Sum.inl 1, by decide, by rw [rotatedSurface9Code_syndromeMatrix]; decide⟩
private theorem rotatedSurface9ActiveRow_eq_sumInrZero
    (r : HRSRActiveRow rotatedSurface9Code rotatedSurface9Hset) : r.1 = Sum.inr 0 := by
  rcases r with ⟨r, hr⟩; rw [notMem_hrsrHighRowSet_iff] at hr; rcases hr with ⟨c, hcNot, hnz⟩
  rw [rotatedSurface9Code_syndromeMatrix] at hnz
  have hc : c = Sum.inl 1 ∨ c = Sum.inl 2 := by
    rcases c with i | i <;> fin_cases i <;> simp [rotatedSurface9Hset] at hcNot ⊢
  rcases hc with rfl | rfl <;> rcases r with a | a <;> fin_cases a <;>
    first | rfl | exact absurd (by decide) hnz
private theorem card_rotatedSurface9ActiveRow :
    Fintype.card (HRSRActiveRow rotatedSurface9Code rotatedSurface9Hset) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨⟨Sum.inr 0, sumInrZero_notMem_rotatedSurface9HighRowSet⟩,
    fun r ↦ Subtype.ext (rotatedSurface9ActiveRow_eq_sumInrZero r)⟩
private theorem activeRow_sub_one_false
    (j : Fin (Fintype.card (HRSRActiveRow rotatedSurface9Code rotatedSurface9Hset) - 1)) : False :=
  Fin.elim0 ((finCongr (by rw [card_rotatedSurface9ActiveRow])) j)

/-- Explicit rank-1 `OSDDecomposition` of `hrsrReducedMatrix rotatedSurface9Code
rotatedSurface9Hset`, with `1` unreliable column and `1` reliable column of weight `1`. -/
noncomputable def rotatedSurface9RedDecomp :
    OSDDecomposition (hrsrReducedMatrix rotatedSurface9Code rotatedSurface9Hset) 1 :=
  let r₀ : HRSRActiveRow rotatedSurface9Code rotatedSurface9Hset :=
    ⟨Sum.inr 0, sumInrZero_notMem_rotatedSurface9HighRowSet⟩
  let fRow : Fin 1 ⊕ Fin (Fintype.card (HRSRActiveRow rotatedSurface9Code rotatedSurface9Hset) - 1)
      → HRSRActiveRow rotatedSurface9Code rotatedSurface9Hset :=
    fun | Sum.inl _ => r₀ | Sum.inr j => False.elim (activeRow_sub_one_false j)
  let fCol : Fin 1 ⊕ Fin (Fintype.card (HRSRRem rotatedSurface9Hset) - 1) →
      HRSRRem rotatedSurface9Hset :=
    fun | Sum.inl _ => ⟨Sum.inl 1, by decide⟩ | Sum.inr _ => ⟨Sum.inl 2, by decide⟩
  { rowOp := 1, rowOp_isUnit := isUnit_one, rightBlock := fun _ _ ↦ 1
    rowEquiv := Equiv.ofBijective fRow ((Fintype.bijective_iff_surjective_and_card fRow).mpr
      ⟨fun r ↦ ⟨Sum.inl 0, Subtype.ext (rotatedSurface9ActiveRow_eq_sumInrZero r).symm⟩,
        by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
            card_rotatedSurface9ActiveRow]⟩)
    colEquiv := Equiv.ofBijective fCol ((Fintype.bijective_iff_surjective_and_card fCol).mpr
      ⟨fun ⟨c, hc⟩ ↦ by
        have h : c = Sum.inl 1 ∨ c = Sum.inl 2 := by
          rcases c with i | i <;> fin_cases i <;> simp [rotatedSurface9Hset] at hc ⊢
        rcases h with rfl | rfl
        exacts [⟨Sum.inl 0, rfl⟩, ⟨Sum.inr ⟨0, by rw [card_rotatedSurface9Rem]; omega⟩, rfl⟩],
        by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, card_rotatedSurface9Rem]⟩)
    eq_fromBlocks := by
      rw [Matrix.one_mul]; ext (i | j) (k | _)
      · obtain rfl : i = 0 := Subsingleton.elim i 0; obtain rfl : k = 0 := Subsingleton.elim k 0
        change hrsrReducedMatrix rotatedSurface9Code rotatedSurface9Hset r₀ ⟨Sum.inl 1, _⟩ = 1
        rw [hrsrReducedMatrix_apply, rotatedSurface9Code_syndromeMatrix]; decide
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        change hrsrReducedMatrix rotatedSurface9Code rotatedSurface9Hset r₀ ⟨Sum.inl 2, _⟩ = 1
        rw [hrsrReducedMatrix_apply, rotatedSurface9Code_syndromeMatrix]; decide
      all_goals exact False.elim (activeRow_sub_one_false j) }

/-- Joint non-vacuous witness on `rotatedSurface9Code` for `eTrue = Pi.single (Sum.inl 1) 1` and
`eBP = 0`: nonempty reduced reliable column type, `HRSRSucceeds`, `ReducedColWeightCondition`,
effective order collapse to `0`, and zero logical error under `adosd4Run`. -/
theorem rotatedSurface9_hrsr_adosd4_witness :
    let eTrue : Fin 9 ⊕ Fin 9 → ZMod 2 := Pi.single (Sum.inl 1) 1
    let eBP : Fin 9 ⊕ Fin 9 → ZMod 2 := 0
    let s := rotatedSurface9Code.syndrome eTrue
    0 < Fintype.card (HRSRRem rotatedSurface9Hset) - 1 ∧
      HRSRSucceeds rotatedSurface9Code rotatedSurface9Hset s eBP ∧
      ReducedColWeightCondition rotatedSurface9Code rotatedSurface9Hset rotatedSurface9RedDecomp ∧
      adosd4EffectiveOrder rotatedSurface9Code rotatedSurface9Hset rotatedSurface9RedDecomp
        (osd2Budget 9 1) = 0 ∧
      ¬ IsLogicalError rotatedSurface9Code rotatedSurface9LogicalMatrix eTrue
        (adosd4Run rotatedSurface9Code rotatedSurface9Hset s eBP (osd2Budget 9 1) 2
          rotatedSurface9FullDecomp rotatedSurface9RedDecomp
          (deltaADDPick rotatedSurface9Code 0 (depolarizingProb (1 / 100)))) := by
  intro eTrue eBP s
  have hAgree : ∀ c ∈ rotatedSurface9Hset, eTrue c = eBP c := fun c hc ↦
    Pi.single_eq_of_ne (fun h : c = Sum.inl 1 ↦
      (by decide : Sum.inl (1 : Fin 9) ∉ rotatedSurface9Hset) (h ▸ hc)) _
  have hSucc : HRSRSucceeds rotatedSurface9Code rotatedSurface9Hset s eBP :=
    (hrsr_succeeds_iff_exists_full_solution _ _ _ _).mpr ⟨eTrue, rfl, hAgree⟩
  have hCond : ReducedColWeightCondition rotatedSurface9Code rotatedSurface9Hset
      rotatedSurface9RedDecomp := by
    rw [reducedColWeightCondition_iff, rotatedSurface9Code_minDist]; intro j
    have hwt : hammingNorm (fun i : Fin 1 ↦ rotatedSurface9RedDecomp.rightBlock i j) = 1 := by
      change hammingNorm (fun _ : Fin 1 ↦ (1 : ZMod 2)) = 1; decide
    omega
  have hLift : hrsrLift rotatedSurface9Hset (hrsrRemVec rotatedSurface9Hset eTrue)
      (hrsrHighVec rotatedSurface9Hset eBP) = eTrue := by
    rw [← show hrsrHighVec rotatedSurface9Hset eTrue = hrsrHighVec rotatedSurface9Hset eBP from
      funext fun c ↦ by simp [hrsrHighVec_apply, hAgree c.1 c.2], hrsrLift_rem_high]
  obtain ⟨flip, hflip, -⟩ := rotatedSurface9RedDecomp.osdCandidate_surjective_solutions
    (hrsrRemVec rotatedSurface9Hset eBP) (((hrsr_syndrome_iff rotatedSurface9Code
      rotatedSurface9Hset s eBP (hrsrRemVec rotatedSurface9Hset eTrue)).mp (by rw [hLift])).2)
  have hPruned := adosd4Run_pruned_degenerate_to_any_order rotatedSurface9Code rotatedSurface9Hset
    s eBP (osd2Budget 9 1) 2 rotatedSurface9FullDecomp rotatedSurface9RedDecomp
    (fun _ hC ↦ deltaADDPick_mem rotatedSurface9Code 0 (depolarizingProb (1 / 100)) hC) hSucc hCond
  have hDeg := rotatedSurface9Code.isDegenerate_equivalence.symm (hPruned.2.2 _ _
    ((rotatedSurface9RedDecomp.mem_osdCandidates_iff (hrsrReducedSyndrome rotatedSurface9Code
      rotatedSurface9Hset s eBP) (hrsrRemVec rotatedSurface9Hset eBP)
      (Fintype.card (HRSRRem rotatedSurface9Hset) - 1)).mpr
      ⟨flip, (hammingNorm_le_card_fintype (x := flip)).trans_eq (Fintype.card_fin _), hflip⟩))
  rw [hLift] at hDeg
  exact ⟨by rw [card_rotatedSurface9Rem]; omega, hSucc, hCond, hPruned.1,
    not_isLogicalError_of_isDegenerate rotatedSurface9Code_isLogicalMatrix hDeg⟩

/-- Hard-decision reliability vector `η = 6` on `Fin 5` for the five-qubit code witness. -/
def fiveQubitEta : Fin 5 → ℤ := fun _ ↦ 6
/-- Per-qubit belief state on `Fin 5` with uniform belief on `0` and `depolarizingInit` else. -/
noncomputable def fiveQubitBelief (i : Fin 5) : QuatBelief :=
  if i = 0 then fun _ ↦ 1 / 4 else depolarizingInit (1 / 1000)
/-- Highly reliable coordinate subset of size `8` on `QuantumCode.fiveQubitCode`. -/
def fiveQubitHset : Finset (Fin 5 ⊕ Fin 5) := Finset.univ \ {Sum.inl 0, Sum.inr 0}
/-- At `T = 5` and `θ = 99 / 100`, `highlyReliableSet` equals `fiveQubitHset` of size `8`. -/
theorem highlyReliableSet_fiveQubit :
    highlyReliableSet 5 (99 / 100) fiveQubitEta fiveQubitBelief = fiveQubitHset ∧
      fiveQubitHset.card = 8 := by
  refine ⟨?_, by decide⟩; ext c; rw [mem_highlyReliableSet_iff, isHighlyReliable_iff]
  rcases c with i | i <;> fin_cases i <;> simp [fiveQubitEta, fiveQubitBelief, fiveQubitHset,
    softReliabilityX_def, softReliabilityZ_def] <;> norm_num

/-- Non-CSS `[[5, 1, 3]]` `QuantumCode.fiveQubitCode` HRSR and `adosd4Run` recovery witness. -/
theorem fiveQubitCode_hrsr_witness {r_full r_red : ℕ}
    (D_full : OSDDecomposition QuantumCode.fiveQubitCode.syndromeMatrix r_full)
    (D_red : OSDDecomposition (hrsrReducedMatrix QuantumCode.fiveQubitCode fiveQubitHset) r_red) :
    let eTrue : Fin 5 ⊕ Fin 5 → ZMod 2 := Pi.single (Sum.inl 0) 1
    let eBP : Fin 5 ⊕ Fin 5 → ZMod 2 := 0
    let s := QuantumCode.fiveQubitCode.syndrome eTrue
    let eHat := adosd4Run QuantumCode.fiveQubitCode fiveQubitHset s eBP (osd2Budget 5 1) 2
      D_full D_red (deltaADDPick QuantumCode.fiveQubitCode 0 (depolarizingProb (1 / 100)))
    HRSRSucceeds QuantumCode.fiveQubitCode fiveQubitHset s eBP ∧
      QuantumCode.fiveQubitCode.IsDegenerate eTrue eHat ∧
      ¬ IsLogicalError QuantumCode.fiveQubitCode QuantumCode.fiveQubitLogicalMatrix eTrue eHat := by
  intro eTrue eBP s eHat
  have hAgree : ∀ c ∈ fiveQubitHset, eTrue c = eBP c := fun c hc ↦
    Pi.single_eq_of_ne (fun h : c = Sum.inl 0 ↦
      (by decide : Sum.inl (0 : Fin 5) ∉ fiveQubitHset) (h ▸ hc)) _
  have hSucc : HRSRSucceeds QuantumCode.fiveQubitCode fiveQubitHset s eBP :=
    (hrsr_succeeds_iff_exists_full_solution _ _ _ _).mpr ⟨eTrue, rfl, hAgree⟩
  have hMem := adosd4Run_mem_candidateSet QuantumCode.fiveQubitCode fiveQubitHset s eBP
    (osd2Budget 5 1) 2 D_full D_red
    (fun _ hC ↦ deltaADDPick_mem QuantumCode.fiveQubitCode 0 (depolarizingProb (1 / 100)) hC)
  have hNorm := (isValidEstimate_syndrome_iff QuantumCode.fiveQubitCode eTrue eHat).mp
    (adosd4CandidateSet_valid QuantumCode.fiveQubitCode fiveQubitHset ⟨eTrue, rfl⟩ eBP
      (osd2Budget 5 1) 2 D_full D_red hMem)
  rw [adosd4CandidateSet_of_succeeds _ _ _ _ _ _ _ _ hSucc, Finset.mem_image] at hMem
  obtain ⟨c', _, hc'Eq⟩ := hMem
  have hZero (c : Fin 5 ⊕ Fin 5) (hc : c ∈ fiveQubitHset) : (eTrue + eHat) c = 0 := by
    have heHat : eHat = hrsrLift fiveQubitHset c' (hrsrHighVec fiveQubitHset eBP) := hc'Eq.symm
    change eTrue c + eHat c = 0
    rw [heHat, hrsrLift_of_mem _ _ _ hc, hrsrHighVec_apply, ← hAgree _ hc, zmod2_add_self]
  have hWtLe : QuantumCode.symplecticWeight (eTrue + eHat) ≤ 1 := by
    rw [QuantumCode.symplecticWeight_def]
    refine (Finset.card_le_card (s := _) (t := {0}) fun i hi ↦ ?_).trans (by simp)
    rw [Finset.mem_singleton]; by_contra hi0
    have hMemH : Sum.inl i ∈ fiveQubitHset ∧ Sum.inr i ∈ fiveQubitHset := by
      fin_cases i <;> simp_all [fiveQubitHset]
    rcases (Finset.mem_filter.mp hi).2 with h | h
    exacts [h (hZero _ hMemH.1), h (hZero _ hMemH.2)]
  have hDeg := (QuantumCode.StabilizerCode.isDegenerate_def _ _ _).mpr
    (QuantumCode.fiveQubitCode.mem_stabilizerSpace_of_symplecticWeight_lt_minDist hNorm
      (by rw [QuantumCode.fiveQubitCode_minDist]; omega))
  exact ⟨hSucc, hDeg,
    not_isLogicalError_of_isDegenerate QuantumCode.fiveQubitCode_isLogicalMatrix hDeg⟩

/-! ### Section 4: Partial Candidate Pruning and `0`-ADD vs `n`-ADD Suboptimality -/

private def rotatedSurface9LogicalSyndrome : Matrix (Fin 2) (Fin 9 ⊕ Fin 9) (ZMod 2) :=
  Matrix.of fun r c ↦ match r, c with
    | 0, Sum.inr 0 | 0, Sum.inr 3 | 0, Sum.inr 6 | 1, Sum.inl 0 | 1, Sum.inl 1 | 1, Sum.inl 2 => 1
    | _, _ => 0

private theorem rotatedSurface9LogicalMatrix_mul_J :
    rotatedSurface9LogicalMatrix * Matrix.J (Fin 9) (ZMod 2) = rotatedSurface9LogicalSyndrome := by
  ext r c; rcases c with i | i <;> fin_cases r <;> fin_cases i <;> decide

/-- Exact cardinality `6` of the nontrivial reliable columns of `rotatedSurface9FullDecomp`. -/
theorem rotatedSurface9_nontrivialReliableCols_card :
    (nontrivialReliableCols rotatedSurface9Code rotatedSurface9FullDecomp).card = 6 := by
  let S10 : Finset (Fin 10) := Finset.univ.filter fun k ↦
    finTenEquivCard k ∈ nontrivialReliableCols rotatedSurface9Code rotatedSurface9FullDecomp
  have hCardEq := (Finset.card_bij (s := S10) (fun k _ ↦ finTenEquivCard k)
    (fun _ hk ↦ (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h ↦ finTenEquivCard.injective h)
    fun j hj ↦ ⟨finTenEquivCard.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (finTenEquivCard.apply_symm_apply j).symm ▸ hj⟩, finTenEquivCard.apply_symm_apply j⟩).symm
  have hS10 : S10 = ({1, 2, 3, 5, 7, 9} : Finset (Fin 10)) := by
    ext k; rw [Finset.mem_filter, and_iff_right (Finset.mem_univ k), mem_nontrivialReliableCols_iff,
      prop_flipping_nontrivial_iff rotatedSurface9Code_isLogicalMatrix]
    have hVec : permutedLogicalSyndromeMat rotatedSurface9Code rotatedSurface9FullDecomp
        rotatedSurface9LogicalMatrix *ᵥ permutedFlipVec rotatedSurface9FullDecomp
          (finTenEquivCard k) = fun r : Fin 2 ↦
        (∑ i : Fin 8, rotatedSurface9LogicalSyndrome r (fullColEquiv0 (Sum.inl i)) *
          (Matrix.fromBlocks (0 : Matrix (Fin 4) (Fin 9) (ZMod 2)) rotatedSurface9CheckX
            rotatedSurface9CheckZ 0) (fullRowEquiv0 (Sum.inl i)) (fullColEquiv0 (Sum.inr k))) +
          rotatedSurface9LogicalSyndrome r (fullColEquiv0 (Sum.inr k)) := by
      ext r; rw [prop_flipping_row_formula]; simp [permutedLogicalSyndromeMat_apply,
        rotatedSurface9FullDecomp, rotatedSurface9Code_syndromeMatrix,
        rotatedSurface9LogicalMatrix_mul_J]
    rw [hVec]; clear hVec; revert k; decide
  rw [hCardEq, hS10]; decide

/-- Strict partial pruning witness (`0 < card < 10`) on `rotatedSurface9Code`. -/
theorem rotatedSurface9_partial_pruning_bounds :
    0 < (nontrivialReliableCols rotatedSurface9Code rotatedSurface9FullDecomp).card ∧
      (nontrivialReliableCols rotatedSurface9Code rotatedSurface9FullDecomp).card < 10 := by
  rw [rotatedSurface9_nontrivialReliableCols_card]; omega

/-- Under `0`-ADD (`ε = 1 / 100`), pruning stabilizer-inducing reliable columns is suboptimal:
`0 ∈ D_full.osdCandidates 0 eTilde 1` has Pauli weight `0`, whereas every candidate in
`osdCandidatesNontrivial` has Pauli weight `≥ 2` and strictly lower `0`-ADD score. -/
theorem rotatedSurface9_zeroADD_cannot_prune_stabilizer_cols :
    let eTilde : Fin 9 ⊕ Fin 9 → ZMod 2 := Pi.single (Sum.inl 2) 1
    let e0 := rotatedSurface9FullDecomp.osd0Output 0 eTilde
    QuantumCode.symplecticWeight e0 = 2 ∧
      (0 : Fin 9 ⊕ Fin 9 → ZMod 2) ∈ rotatedSurface9FullDecomp.osdCandidates 0 eTilde 1 ∧
      (∀ c ∈ osdCandidatesNontrivial rotatedSurface9Code rotatedSurface9FullDecomp 0 eTilde 1,
        2 ≤ QuantumCode.symplecticWeight c ∧
          deltaADDScore rotatedSurface9Code 0 (depolarizingProb (1 / 100)) c <
            deltaADDScore rotatedSurface9Code 0 (depolarizingProb (1 / 100)) 0) ∧
      deltaADDScore rotatedSurface9Code 9 (depolarizingProb (1 / 100)) e0 =
        deltaADDScore rotatedSurface9Code 9 (depolarizingProb (1 / 100)) 0 := by
  intro eTilde e0; let j0 : Fin (Fintype.card (Fin 9 ⊕ Fin 9) - 8) := finTenEquivCard 0
  have hRel : rotatedSurface9FullDecomp.reliablePart eTilde = Pi.single j0 (1 : ZMod 2) := by
    ext j; obtain ⟨k, rfl⟩ := finTenEquivCard.surjective j
    simp only [OSDDecomposition.reliablePart_apply, rotatedSurface9FullDecomp, Equiv.trans_apply,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_apply_apply, j0, Pi.single_apply,
      finTenEquivCard.injective.eq_iff]; fin_cases k <;> decide
  have he0_row : e0 = rotatedSurface9Code.checkMatrix.row (Sum.inl 2) :=
    (rotatedSurface9FullDecomp.osd0Output_unique (by rw [← rotatedSurface9Code.syndrome_def]; exact
        rotatedSurface9Code.syndrome_eq_zero_of_mem_stabilizerSpace (row_mem_stabilizerSpace _ _))
      (by ext j; obtain ⟨k, rfl⟩ := finTenEquivCard.surjective j
          simp only [OSDDecomposition.reliablePart_apply, rotatedSurface9FullDecomp,
            Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_apply_apply,
            rotatedSurface9Code_checkMatrix, eTilde]; fin_cases k <;> decide)).symm
  have he0_wt : QuantumCode.symplecticWeight e0 = 2 := by
    rw [he0_row, rotatedSurface9Code_boundaryRow_symplecticWeight]
  have he0_stab : e0 ∈ rotatedSurface9Code.stabilizerSpace :=
    he0_row ▸ row_mem_stabilizerSpace rotatedSurface9Code (Sum.inl 2)
  have hZeroMem : (0 : Fin 9 ⊕ Fin 9 → ZMod 2) ∈
      rotatedSurface9FullDecomp.osdCandidates 0 eTilde 1 := by
    rw [rotatedSurface9FullDecomp.mem_osdCandidates_iff]
    refine ⟨Pi.single j0 (1 : ZMod 2), Finset.card_le_one.mpr fun a ha b hb ↦ ?_, by
      rw [OSDDecomposition.osdCandidate_def, hRel, zmod2_vec_add_self, Matrix.mulVec_zero,
        OSDDecomposition.modifiedSyndrome_zero, add_zero, OSDDecomposition.reassemble_zero]⟩
    have hS (x : Fin (Fintype.card (Fin 9 ⊕ Fin 9) - 8))
        (hx : (Pi.single j0 (1 : ZMod 2) : _ → ZMod 2) x ≠ 0) : x = j0 := by
      by_contra h; exact hx (Pi.single_eq_of_ne h _)
    exact (hS a (Finset.mem_filter.mp ha).2).trans (hS b (Finset.mem_filter.mp hb).2).symm
  refine ⟨he0_wt, hZeroMem, fun c hc ↦ ?_, by
    apply deltaADDScore_full_eq_of_isDegenerate (by rw [Fintype.card_fin])
    rw [QuantumCode.StabilizerCode.isDegenerate_def, add_zero]; exact he0_stab⟩
  obtain ⟨flip, hwt, hsupp, rfl⟩ := (mem_osdCandidatesNontrivial_iff _ _ _ _ _).mp hc
  have hWtGe2 : 2 ≤ QuantumCode.symplecticWeight
      (rotatedSurface9FullDecomp.osdCandidate 0 eTilde flip) := by
    by_cases hflip0 : flip = 0
    · subst hflip0; rw [OSDDecomposition.osdCandidate_zero, he0_wt]
    · obtain ⟨j, hj⟩ : ∃ j, flip j ≠ 0 := by
        by_contra hall; push Not at hall; exact hflip0 (funext hall)
      rw [hammingNorm] at hwt
      have hflip_eq : flip = Pi.single j (1 : ZMod 2) := funext fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; rw [Pi.single_eq_same]; exact (zmod2_eq_zero_or_one _).resolve_left hj
        · rw [Pi.single_eq_of_ne hkj]; by_contra hkz
          exact hkj (Finset.card_le_one.mp hwt k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkz⟩)
            j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
      have hCandEq : rotatedSurface9FullDecomp.osdCandidate 0 eTilde flip =
          e0 + rotatedSurface9FullDecomp.flipBasisVec j := by
        simpa [hflip_eq, e0] using rotatedSurface9FullDecomp.osdCandidate_add_single 0 eTilde 0 j
      have hGe3 := rotatedSurface9Code.minDist_le (rotatedSurface9Code.normalizerSpace.add_mem
          (rotatedSurface9Code.stabilizerSpace_le_normalizerSpace he0_stab)
          (flipBasisVec_mem_normalizerSpace rotatedSurface9Code rotatedSurface9FullDecomp j))
        (fun hS ↦ hsupp j hj (by simpa [zmod2_vec_add_cancel_left] using
          rotatedSurface9Code.stabilizerSpace.add_mem he0_stab hS))
      rw [rotatedSurface9Code_minDist, ← hCandEq] at hGe3; omega
  exact ⟨hWtGe2, by rw [deltaADDScore_zero, deltaADDScore_zero,
    depolarizingProb_lt_iff_symplecticWeight_lt (by norm_num) (by norm_num),
    QuantumCode.symplecticWeight_zero]; omega⟩

end Papers.arxiv_2412_21118
