module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "Scalable Spider Nests (...Or How to Graphically Grok Transversal Non-Clifford Gates)",
   arXiv:2404.07828, https://arxiv.org/abs/2404.07828, DOI: https://doi.org/10.4204/EPTCS.406.4.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07828.Completeness
public import PaperLib.InformationTheory.Coding.CSSCode.Basic

import Mathlib.Tactic.FinCases

/-!
# Section 4: Characterisation of Transversal `D₃` Gates for CSS Codes

This module formalizes the CSS code framework, graphical encoder, and transversal-gate
characterisation of Section 4 of Kissinger and van de Wetering (`arXiv:2404.07828`) unconditionally
under standard Lean axioms, bridging to `QuantumCoding.CSSCode` from `PaperLib`:

* `cssCodeOfLS`: canonical `QuantumCoding.CSSCode` constructed from X-logical and X-stabilizer
  column matrices `(L, S)` with `hX = Sᵀ` and `hZ` spanning `(cols(L) ∪ cols(S))⊥`, satisfying
  `Commutes` (`cssCodeOfLS_commutes`), `logicalDim = k` (`cssCodeOfLS_logicalDim`), and
  `xNormalizerCode = (hstack L S)ᵀ.generatedBy`.
* `cssEncoderZX` and `cssEncoderMap`: graphical ZX-encoder (`encoder-scalable`) and its linear
  isometry `|b⟩ ↦ ∑_c |L b + S c⟩` (`sem_cssEncoderZX`).
* `transversalBlock`: the block matrix `[[H, 0], [P L, P S]]`, its graphical decomposition
  (`CliffordZXEq.phaseGadgetDiag_transversalBlock`, `triortho-pf-sm`), and the encoder pushing
  identity (`CliffordZXEq.transversal_push`, `transversal-push`).
* **Theorem 4.1 (`thm:char-transversal`)**: `char_transversal_fixed`, `char_transversal`, and
  `CliffordS4Eq.transversal_push_eq_encoder`.
* **Remark 4.2**: multi-block transversal characterisation `IsMultiBlockTransversalP` and
  `char_transversal_multiBlock`.
-/

public section

namespace Papers.arxiv_2404_07828

open Finset Matrix Real QuantumCoding

/-! ### 1. Bridge from `(L, S)` presentations to `QuantumCoding.CSSCode` -/

/-- Canonical `QuantumCoding.CSSCode` determined by X-logical column matrix `L` and X-stabilizer
column matrix `S` (`main.tex`, Section 4): `hX = Sᵀ` and the rows of `hZ` form a basis of the
orthogonal complement `(span(cols(L) ∪ cols(S)))⊥ = (hstack L S)ᵀ.checkedBy`. -/
noncomputable def cssCodeOfLS {n k r : ℕ}
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin n) (Fin r) (ZMod 2)) :
    CSSCode (Fin n) (Fin r)
      (Fin (Module.finrank (ZMod 2) (hstack L S)ᵀ.checkedBy)) where
  hX := Sᵀ
  hZ := Matrix.of fun i j ↦
    (Module.finBasis (ZMod 2) (hstack L S)ᵀ.checkedBy i : Fin n → ZMod 2) j

/-- Every `cssCodeOfLS L S` has `X`-check matrix `Sᵀ`. -/
theorem cssCodeOfLS_hX {n k r : ℕ}
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin n) (Fin r) (ZMod 2)) :
    (cssCodeOfLS L S).hX = Sᵀ := by rfl

/-- Every `cssCodeOfLS L S` satisfies CSS commutativity `hX * hZᵀ = 0`. -/
theorem cssCodeOfLS_commutes {n k r : ℕ}
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin n) (Fin r) (ZMod 2)) :
    (cssCodeOfLS L S).Commutes := by
  rw [CSSCode.commutes_iff_dotProduct]
  intro j m
  have hmem : (Module.finBasis (ZMod 2) (hstack L S)ᵀ.checkedBy m : Fin n → ZMod 2) ∈
      (hstack L S)ᵀ.checkedBy :=
    (Module.finBasis (ZMod 2) (hstack L S)ᵀ.checkedBy m).2
  rw [Matrix.mem_checkedBy_iff] at hmem
  have hj := congrFun hmem (Fin.natAdd k j)
  simp only [cssCodeOfLS, Matrix.row, Matrix.transpose_apply, Matrix.of_apply, dotProduct]
  simpa [Matrix.mulVec, dotProduct] using hj

/-- The `Z`-stabilizer code of `cssCodeOfLS L S` equals `(hstack L S)ᵀ.checkedBy`. -/
theorem cssCodeOfLS_zStabilizerCode {n k r : ℕ}
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin n) (Fin r) (ZMod 2)) :
    (cssCodeOfLS L S).zStabilizerCode = (hstack L S)ᵀ.checkedBy := by
  let V := (hstack L S)ᵀ.checkedBy
  let B := Module.finBasis (ZMod 2) V
  ext v
  rw [CSSCode.mem_zStabilizerCode_iff]
  constructor
  · rintro ⟨a, rfl⟩
    have hsum : a ᵥ* (cssCodeOfLS L S).hZ = ∑ i, a i • (B i : Fin n → ZMod 2) := by
      ext j; simp [Matrix.vecMul, dotProduct, cssCodeOfLS, B, V]
    rw [hsum]
    exact Submodule.sum_mem V fun i _ ↦ Submodule.smul_mem V (a i) (B i).2
  · intro hv
    refine ⟨B.repr ⟨v, hv⟩, ?_⟩
    have hlin := congrFun (congrArg Subtype.val (B.sum_repr ⟨v, hv⟩))
    ext j
    have hj := hlin j
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hj
    simpa [Matrix.vecMul, dotProduct, cssCodeOfLS, B, V] using hj

/-- The `X`-normalizer code of `cssCodeOfLS L S` equals `(hstack L S)ᵀ.generatedBy`
(the span of the columns of `L` and `S`). -/
theorem cssCodeOfLS_xNormalizerCode {n k r : ℕ}
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin n) (Fin r) (ZMod 2)) :
    (cssCodeOfLS L S).xNormalizerCode = (hstack L S)ᵀ.generatedBy := by
  rw [CSSCode.xNormalizerCode_eq_euclideanDual_zStabilizerCode, cssCodeOfLS_zStabilizerCode]
  have hchk : (hstack L S)ᵀ.checkedBy = Submodule.euclideanDual (hstack L S)ᵀ.generatedBy := by
    ext v
    rw [Matrix.mem_checkedBy_iff, Submodule.mem_euclideanDual]
    constructor
    · intro hv u hu
      rw [Matrix.mem_generatedBy_iff] at hu
      rcases hu with ⟨a, rfl⟩
      rw [← Matrix.dotProduct_mulVec, hv, dotProduct_zero]
    · intro hv
      ext i
      have hi := hv ((hstack L S)ᵀ.row i) (Matrix.mem_generatedBy_iff.mpr ⟨Pi.single i 1, by
        ext j
        simp only [Matrix.vecMul, dotProduct, Matrix.row, Matrix.transpose_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro t _ ht; simp [ht]
        · intro hm; exact absurd (Finset.mem_univ _) hm⟩)
      simpa [Matrix.mulVec, dotProduct, Matrix.row] using hi
  rw [hchk, Submodule.euclideanDual_euclideanDual]

/-- When `(L | S)` has linearly independent columns (`Function.Injective (hstack L S).mulVec`),
`cssCodeOfLS L S` encodes exactly `k` logical qubits. -/
theorem cssCodeOfLS_logicalDim {n k r : ℕ}
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin n) (Fin r) (ZMod 2))
    (hInj : Function.Injective (hstack L S).mulVec) :
    (cssCodeOfLS L S).logicalDim = k := by
  have hLS_lin_inj : Function.Injective (hstack L S).mulVecLin := hInj
  have hLS_rank : (hstack L S).rank = k + r := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hLS_lin_inj, Module.finrank_fin_fun]
  have hLS_le : k + r ≤ n := by
    have := LinearMap.finrank_le_finrank_of_injective hLS_lin_inj
    simpa only [Module.finrank_fin_fun] using this
  have hS_inj : Function.Injective S.mulVecLin := by
    intro c₁ c₂ hc
    have hmul : ∀ c : Fin r → ZMod 2,
        (hstack L S) *ᵥ Fin.append (0 : Fin k → ZMod 2) c = S *ᵥ c := by
      intro c; ext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
      have hL0 : (∑ j : Fin k, hstack L S i (Fin.castAdd r j) *
          Fin.append (0 : Fin k → ZMod 2) c (Fin.castAdd r j)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp
      rw [hL0, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    have heq : Fin.append (0 : Fin k → ZMod 2) c₁ = Fin.append (0 : Fin k → ZMod 2) c₂ :=
      hInj (by rw [hmul c₁, hmul c₂]; exact hc)
    ext j
    have hj := congrFun heq (Fin.natAdd k j)
    simpa using hj
  have hX_rank : (cssCodeOfLS L S).hX.rank = r := by
    change Sᵀ.rank = r
    rw [Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj hS_inj,
      Module.finrank_fin_fun]
  have hZ_rank : (cssCodeOfLS L S).hZ.rank = n - (k + r) := by
    rw [← Matrix.finrank_generatedBy, ← CSSCode.zStabilizerCode_def, cssCodeOfLS_zStabilizerCode,
      Matrix.finrank_checkedBy, Matrix.rank_transpose, hLS_rank, Fintype.card_fin]
  rw [CSSCode.logicalDim_def, Fintype.card_fin, hX_rank, hZ_rank]
  omega

/-! ### 2. Graphical CSS encoder (`encoder-scalable`) and its linear semantics -/

/-- The linear encoder `E : (ℂ²)^{⊗ k} → (ℂ²)^{⊗ n}` of a CSS code `(L, S)`, sending basis state
`|b⟩` to `∑_c |L b + S c⟩` (`main.tex`, Section 4). -/
def cssEncoderMap {n k r : ℕ}
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin n) (Fin r) (ZMod 2)) :
    Matrix (Fin n → Bool) (Fin k → Bool) ℂ :=
  Matrix.of fun y b ↦
    ∑ c : Fin r → Bool,
      if vecToZMod2 y = L *ᵥ vecToZMod2 b + S *ᵥ vecToZMod2 c then (1 : ℂ) else 0

theorem cssEncoderMap_apply {n k r : ℕ}
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin n) (Fin r) (ZMod 2))
    (y : Fin n → Bool) (b : Fin k → Bool) :
    cssEncoderMap L S y b =
      ∑ c : Fin r → Bool,
        if vecToZMod2 y = L *ᵥ vecToZMod2 b + S *ᵥ vecToZMod2 c then (1 : ℂ) else 0 := by
  rfl

namespace ZXDiagram

/-- The scalable ZX-diagram encoder for CSS code `(L, S)` (`encoder-scalable`, Section 4):
`arrow (hstack L S) ∘ (id k ⊗ zStateLayer r 0) ∘ wire (k + 0 ≃ k)⁻¹`. -/
@[expose] def cssEncoderZX {n k r : ℕ}
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin n) (Fin r) (ZMod 2)) :
    ZXDiagram k n :=
  comp (arrow (hstack L S))
    (comp (tens (id k) (zStateLayer r 0)) (wire (finCongr (Nat.add_zero k)).symm))

/-- Helper: `hstack L S *ᵥ vecToZMod2 (bitAppend b c) = L *ᵥ b + S *ᵥ c`. -/
private theorem hstack_mulVec_bitAppend {n k r : ℕ}
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin n) (Fin r) (ZMod 2))
    (b : Fin k → Bool) (c : Fin r → Bool) :
    hstack L S *ᵥ vecToZMod2 (bitAppend b c) = L *ᵥ vecToZMod2 b + S *ᵥ vecToZMod2 c := by
  ext i
  rw [Pi.add_apply, Matrix.mulVec, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, dotProduct,
    Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp

/-- **Semantics of the scalable CSS encoder** (`main.tex`, Section 4):
`⟦cssEncoderZX L S⟧ ∝ (|b⟩ ↦ ∑_c |L b + S c⟩)`. -/
theorem sem_cssEncoderZX {n k r : ℕ}
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin n) (Fin r) (ZMod 2)) :
    ScalarEq (cssEncoderZX L S).sem (cssEncoderMap L S) := by
  rcases sem_arrow (hstack L S) with ⟨cA, hcA, hA⟩
  refine ⟨cA, hcA, ?_⟩
  ext y b
  rw [cssEncoderZX, sem_comp, sem_comp, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    cssEncoderMap_apply, Finset.mul_sum]
  have hstep : ∀ z : Fin (k + r) → Bool,
      ((tens (id k) (zStateLayer r 0)).sem * (wire (finCongr (Nat.add_zero k)).symm).sem) z b =
        if bitLeft z = b then (1 : ℂ) else 0 := by
    intro z
    rw [← sem_comp, sem_comp_wire, sem_tens_apply, sem_id, Matrix.one_apply, sem_zStateLayer_zero,
      mul_one]
    have hbl : bitLeft (b ∘ (finCongr (Nat.add_zero k)).symm.symm) = b := by ext i; rfl
    rw [hbl]
  simp_rw [hstep, hA, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  let e : (Fin k → Bool) × (Fin r → Bool) ≃ (Fin (k + r) → Bool) :=
    { toFun := fun p ↦ bitAppend p.1 p.2
      invFun := fun z ↦ (bitLeft z, bitRight z)
      left_inv := fun p ↦ by ext i <;> simp
      right_inv := fun z ↦ bitAppend_bitLeft_bitRight z }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, bitLeft_bitAppend, ↓reduceIte, mul_one,
      hstack_mulVec_bitAppend]
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    simp [e, hb']
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-! ### 3. Block matrix `M`, decomposition (`triortho-pf-sm`), and pushing (`transversal-push`) -/

/-- The `(h + p) × (k + r)` triorthogonality block matrix of **Theorem 4.1**:
`M = [[H, 0], [P L, P S]]`. -/
@[expose] def transversalBlock {n k r h p : ℕ}
    (H : Matrix (Fin h) (Fin k) (ZMod 2)) (P : Matrix (Fin p) (Fin n) (ZMod 2))
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin n) (Fin r) (ZMod 2)) :
    Matrix (Fin (h + p)) (Fin (k + r)) (ZMod 2) :=
  vstack (hstack H (0 : Matrix (Fin h) (Fin r) (ZMod 2))) (hstack (P * L) (P * S))

/-- Top rows of `transversalBlock H P L S` agree with `(H | 0)`. -/
@[simp] theorem transversalBlock_castAdd {n k r h p : ℕ}
    (H : Matrix (Fin h) (Fin k) (ZMod 2)) (P : Matrix (Fin p) (Fin n) (ZMod 2))
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin n) (Fin r) (ZMod 2))
    (i : Fin h) (j : Fin (k + r)) :
    transversalBlock H P L S (Fin.castAdd p i) j =
      hstack H (0 : Matrix (Fin h) (Fin r) (ZMod 2)) i j := by
  simp [transversalBlock]

/-- Bottom rows of `transversalBlock H P L S` agree with `(P L | P S)`. -/
@[simp] theorem transversalBlock_natAdd {n k r h p : ℕ}
    (H : Matrix (Fin h) (Fin k) (ZMod 2)) (P : Matrix (Fin p) (Fin n) (ZMod 2))
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin n) (Fin r) (ZMod 2))
    (i : Fin p) (j : Fin (k + r)) :
    transversalBlock H P L S (Fin.natAdd h i) j = hstack (P * L) (P * S) i j := by
  simp [transversalBlock]

/-- Helper: a phase-gadget diagram with zero right-block columns acts only on the left `k` wires:
`phaseGadgetDiag (hstack H 0) α ≈ phaseGadgetDiag H α ⊗ id r`. -/
theorem CliffordZXEq.phaseGadgetDiag_hstack_zero {h k r : ℕ}
    (H : Matrix (Fin h) (Fin k) (ZMod 2)) (α : ℝ) :
    CliffordZXEq (phaseGadgetDiag (hstack H (0 : Matrix (Fin h) (Fin r) (ZMod 2))) α)
      (tens (phaseGadgetDiag H α) (id r)) := by
  have hblk : hstack H (0 : Matrix (Fin h) (Fin r) (ZMod 2)) =
      blockDiag H (0 : Matrix (Fin 0) (Fin r) (ZMod 2)) := by
    ext i j
    have hi : i = Fin.castAdd 0 i := rfl
    change hstack H (0 : Matrix (Fin h) (Fin r) (ZMod 2)) i j =
      vstack (hstack H (0 : Matrix (Fin h) (Fin r) (ZMod 2)))
        (hstack (0 : Matrix (Fin 0) (Fin k) (ZMod 2)) (0 : Matrix (Fin 0) (Fin r) (ZMod 2)))
        (Fin.castAdd 0 i) j
    rw [vstack_castAdd]
  have harr : CliffordZXEq (arrow (hstack H (0 : Matrix (Fin h) (Fin r) (ZMod 2))))
      (tens (arrow H) (zEffectLayer r 0)) := by
    rw [hblk]
    change CliffordZXEq _ (tens (arrow H) (arrow (0 : Matrix (Fin 0) (Fin r) (ZMod 2))))
    exact CliffordZXEq.arrow_block H (0 : Matrix (Fin 0) (Fin r) (ZMod 2))
  have heff : CliffordZXEq
      (comp (zEffectLayer h α) (arrow (hstack H (0 : Matrix (Fin h) (Fin r) (ZMod 2)))))
      (tens (comp (zEffectLayer h α) (arrow H)) (zEffectLayer r 0)) := by
    have hh0 : finCongr (Nat.add_zero h) = Equiv.refl (Fin h) := by ext i; rfl
    have h00 : finCongr (Nat.add_zero 0) = Equiv.refl (Fin 0) := by ext i; exact i.elim0
    have htz := CliffordZXEq.tens_zero_right (zEffectLayer h α)
    rw [h00, hh0] at htz
    have hze : CliffordZXEq (zEffectLayer h α) (tens (zEffectLayer h α) (id 0)) :=
      CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong hze harr) ?_
    exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
      (CliffordZXEq.tens_cong (CliffordZXEq.refl _) (CliffordZXEq.id_comp _))
  let E_H := comp (zEffectLayer h α) (arrow H)
  have hkr0 : finCongr (Nat.add_zero (k + r)) = Equiv.refl (Fin (k + r)) := by ext i; rfl
  have hk0 : finCongr (Nat.add_zero k) = Equiv.refl (Fin k) := by ext i; rfl
  have hr0 : finCongr (Nat.add_zero r) = Equiv.refl (Fin r) := by ext i; rfl
  have hnat := CliffordZXEq.midSwap_natural (id k) E_H (id r) (zEffectLayer r 0)
  have hm_out : midSwap k 0 r 0 = Equiv.refl (Fin (k + r)) := by
    apply Equiv.ext; intro i; apply Fin.ext
    rw [midSwap_val]
    change _ = i.val
    split_ifs <;> omega
  rw [hm_out] at hnat
  have hdelR : CliffordZXEq (comp (tens (id r) (zEffectLayer r 0)) (zCopy r)) (id r) := by
    have h := CliffordZXEq.zCopy_delete_right r
    rw [hr0] at h
    exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) h
  have hPG_H : CliffordZXEq (comp (tens (id k) E_H) (zCopy k)) (phaseGadgetDiag H α) := by
    change CliffordZXEq _
      (comp (wire (finCongr (Nat.add_zero k))) (comp (tens (id k) E_H) (zCopy k)))
    rw [hk0]; exact CliffordZXEq.symm (CliffordZXEq.id_comp _)
  change CliffordZXEq
    (comp (wire (finCongr (Nat.add_zero (k + r))))
      (comp (tens (id (k + r))
        (comp (zEffectLayer h α) (arrow (hstack H (0 : Matrix (Fin h) (Fin r) (ZMod 2))))))
        (zCopy (k + r)))) _
  rw [hkr0]
  refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.tens_cong (CliffordZXEq.symm (CliffordZXEq.id_tens_id k r)) heff)
    (CliffordZXEq.zCopy_add k r)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.trans (CliffordZXEq.symm hnat) (CliffordZXEq.id_comp _))
    (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
  exact CliffordZXEq.tens_cong hPG_H hdelR

/-- **Graphical block decomposition (`triortho-pf-sm`, Section 4)**:
in `CliffordZXEq`, `phaseGadgetDiag (transversalBlock H P L S) α` factors as
`phaseGadgetDiag (hstack (P * L) (P * S)) α ∘ (phaseGadgetDiag H α ⊗ id r)`. -/
theorem CliffordZXEq.phaseGadgetDiag_transversalBlock {n k r h p : ℕ}
    (H : Matrix (Fin h) (Fin k) (ZMod 2)) (P : Matrix (Fin p) (Fin n) (ZMod 2))
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin n) (Fin r) (ZMod 2)) (α : ℝ) :
    CliffordZXEq (phaseGadgetDiag (transversalBlock H P L S) α)
      (comp (phaseGadgetDiag (hstack (P * L) (P * S)) α) (tens (phaseGadgetDiag H α) (id r))) := by
  refine CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_vstack _ _ α) ?_
  refine CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_comm _ _ α) ?_
  exact CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.phaseGadgetDiag_hstack_zero H α)

/-- **Graphical encoder pushing (`transversal-push`, Section 4)**:
pushing `phaseGadgetDiag P α` through `cssEncoderZX L S` and combining with `phaseGadgetDiag H α`
yields `arrow (hstack L S) ∘ phaseGadgetDiag (transversalBlock H P L S) α ∘ (id k ⊗ |+⟩^{⊗ r})`. -/
theorem CliffordZXEq.transversal_push {n k r h p : ℕ}
    (H : Matrix (Fin h) (Fin k) (ZMod 2)) (P : Matrix (Fin p) (Fin n) (ZMod 2))
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin n) (Fin r) (ZMod 2)) (α : ℝ) :
    CliffordZXEq
      (comp (phaseGadgetDiag P α) (comp (cssEncoderZX L S) (phaseGadgetDiag H α)))
      (comp (arrow (hstack L S))
        (comp (phaseGadgetDiag (transversalBlock H P L S) α)
          (comp (tens (id k) (zStateLayer r 0)) (wire (finCongr (Nat.add_zero k)).symm)))) := by
  have hmul : P * hstack L S = hstack (P * L) (P * S) := by
    ext i j
    rw [Matrix.mul_apply]
    refine Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) j
    · simp [Matrix.mul_apply]
    · simp [Matrix.mul_apply]
  have hk0 : (finCongr (Nat.add_zero k)).symm = Equiv.refl (Fin k) := by ext i; rfl
  have hpushH : CliffordZXEq
      (comp (comp (tens (id k) (zStateLayer r 0)) (wire (finCongr (Nat.add_zero k)).symm))
        (phaseGadgetDiag H α))
      (comp (tens (phaseGadgetDiag H α) (id r))
        (comp (tens (id k) (zStateLayer r 0)) (wire (finCongr (Nat.add_zero k)).symm))) := by
    rw [hk0]
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.comp_id _)
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans
      (CliffordZXEq.tens_zero_in_eq (phaseGadgetDiag H α) (zStateLayer r 0)) ?_
    refine CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_id _)) ?_)
    refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
    exact CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.id_comp _)
  rw [cssEncoderZX]
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.phaseGadgetDiag_comp_arrow P (hstack L S) α) hpushH) ?_
  rw [hmul]
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  exact CliffordZXEq.comp_cong
    (CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_transversalBlock H P L S α))
    (CliffordZXEq.refl _)

/-- **Graphical consequence in `CliffordS4Eq`**: whenever `transversalBlock H P L S` is
triorthogonal, the pushing equation `D_P ∘ E ∘ D_H ≈ E` is provable in `CliffordS4Eq`. -/
theorem CliffordS4Eq.transversal_push_eq_encoder {n k r h p : ℕ}
    (H : Matrix (Fin h) (Fin k) (ZMod 2)) (P : Matrix (Fin p) (Fin n) (ZMod 2))
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin n) (Fin r) (ZMod 2))
    (htri : IsTriorthogonal (transversalBlock H P L S)) :
    CliffordS4Eq
      (comp (phaseGadgetDiag P (π / 4)) (comp (cssEncoderZX L S) (phaseGadgetDiag H (π / 4))))
      (cssEncoderZX L S) := by
  have hM_id : CliffordS4Eq (phaseGadgetDiag (transversalBlock H P L S) (π / 4)) (id (k + r)) :=
    (CliffordS4Eq.phaseGadgetDiag_eq_id_iff _).mpr ((phaseGadgetUnitary_eq_one_iff _).mpr htri)
  refine CliffordS4Eq.trans
    (CliffordS4Eq.ofClifford (CliffordZXEq.transversal_push H P L S (π / 4))) ?_
  rw [cssEncoderZX]
  exact CliffordS4Eq.comp_cong (CliffordS4Eq.refl _)
    (CliffordS4Eq.trans (CliffordS4Eq.comp_cong hM_id (CliffordS4Eq.refl _))
      (CliffordS4Eq.ofClifford (CliffordZXEq.id_comp _)))

end ZXDiagram

/-! ### 4. Theorem 4.1 (`thm:char-transversal`) and Remark 4.2 (multi-block transversality) -/

/-- A binary phase-gadget matrix `P` represents a single-qubit transversal `T`-power gate iff
every row of `P` has Hamming weight `1` (`main.tex`, Section 4). -/
def IsSingleQubitTransversalP {p n : ℕ} (P : Matrix (Fin p) (Fin n) (ZMod 2)) : Prop :=
  ∀ i : Fin p, ZXDiagram.rowWeight (P i) = 1

theorem isSingleQubitTransversalP_iff {p n : ℕ} (P : Matrix (Fin p) (Fin n) (ZMod 2)) :
    IsSingleQubitTransversalP P ↔ ∀ i : Fin p, ZXDiagram.rowWeight (P i) = 1 := by rfl

/-- Every single-qubit transversal phase-gadget unitary `phaseGadgetUnitary P` acts diagonally as
the tensor product of powers `T^{m_j}` on each physical qubit `j`. -/
theorem isSingleQubitTransversalP_unitary_prod {p n : ℕ}
    {P : Matrix (Fin p) (Fin n) (ZMod 2)} (hP : IsSingleQubitTransversalP P) :
    ∃ m : Fin n → ℕ, ∀ x : Fin n → Bool,
      ((phaseGadgetUnitary P : unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x x =
        ∏ j : Fin n, if x j then Complex.exp (Complex.I * ((m j : ℝ) * (π / 4))) else 1 := by
  let m : Fin n → ℕ := fun j ↦ (Finset.univ.filter fun i : Fin p ↦ P i j ≠ 0).card
  refine ⟨m, fun x ↦ ?_⟩
  rw [phaseGadgetUnitary_eq_withAngle, phaseGadgetUnitaryWithAngle_eq_diagGate, diagGate_apply]
  simp only [↓reduceIte]
  have hwt : phasePolyWeight P (vecToZMod2 x) = ∑ j : Fin n, if x j then m j else 0 := by
    rw [phasePolyWeight_eq_sum]
    have hrow : ∀ i : Fin p, (P i ⬝ᵥ vecToZMod2 x).val =
        ∑ j : Fin n, if P i j ≠ 0 ∧ x j = true then (1 : ℕ) else 0 := by
      intro i
      have hcard1 : (Finset.univ.filter fun j : Fin n ↦ P i j ≠ 0).card = 1 := hP i
      rcases Finset.card_eq_one.mp hcard1 with ⟨j₀, hj₀⟩
      have hmem : ∀ j : Fin n, P i j ≠ 0 ↔ j = j₀ := fun j ↦ by
        rw [← Finset.mem_singleton, ← hj₀, Finset.mem_filter]; simp
      have hj₀_one : P i j₀ = 1 := by
        have hne : P i j₀ ≠ 0 := (hmem j₀).mpr rfl
        generalize P i j₀ = v at hne; fin_cases v
        · exact absurd rfl hne
        · rfl
      have hdot : P i ⬝ᵥ vecToZMod2 x = boolToZMod2 (x j₀) := by
        rw [dotProduct, Finset.sum_eq_single j₀]
        · simp [hj₀_one, vecToZMod2_apply]
        · intro j _ hj
          have hz : P i j = 0 := by by_contra hne; exact hj ((hmem j).mp hne)
          simp [hz]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hdot, Finset.sum_eq_single j₀]
      · cases x j₀
        · simp
        · simp only [hj₀_one, ne_eq, one_ne_zero, not_false_eq_true, and_self, ↓reduceIte,
            boolToZMod2_true]
          decide
      · intro j _ hj
        have hz : ¬ (P i j ≠ 0) := fun h ↦ hj ((hmem j).mp h)
        simp [hz]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hrow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hxj : x j = true
    · simp only [hxj, and_true, ↓reduceIte, m, Finset.card_filter]
    · simp [hxj]
  rw [hwt, Nat.cast_sum, Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hxj : x j = true
  · simp only [hxj, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_natCast]
    congr 1; ring
  · simp [hxj]

/-- **Theorem 4.1 (`thm:char-transversal`, fixed `(H, P)` form)**:
for any full-column-rank CSS code `(L, S)`, the physical phase-gadget gate `D_P` implements the
logical gate `D_H†` on the encoded space (`D_P * E = E * D_H⁻¹`, equivalently `D_P * E * D_H = E`)
if and only if `transversalBlock H P L S` is triorthogonal. -/
theorem char_transversal_fixed {n k r h p : ℕ}
    (H : Matrix (Fin h) (Fin k) (ZMod 2)) (P : Matrix (Fin p) (Fin n) (ZMod 2))
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin n) (Fin r) (ZMod 2))
    (hInj : Function.Injective (hstack L S).mulVec) :
    ((phaseGadgetUnitary P : unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * cssEncoderMap L S =
      cssEncoderMap L S *
        (((phaseGadgetUnitary H)⁻¹ : unitaryGroup (Fin k → Bool) ℂ) :
          Matrix (Fin k → Bool) (Fin k → Bool) ℂ) ↔
      IsTriorthogonal (ZXDiagram.transversalBlock H P L S) := by
  let UP : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (phaseGadgetUnitary P).val
  let UH : Matrix (Fin k → Bool) (Fin k → Bool) ℂ := (phaseGadgetUnitary H).val
  let UHi : Matrix (Fin k → Bool) (Fin k → Bool) ℂ := ((phaseGadgetUnitary H)⁻¹).val
  let E : Matrix (Fin n → Bool) (Fin k → Bool) ℂ := cssEncoderMap L S
  have hinv_eq : (UP * E = E * UHi) ↔ (UP * E * UH = E) := by
    have hmul_inv : UHi * UH = (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) := by
      change ((phaseGadgetUnitary H)⁻¹).val * (phaseGadgetUnitary H).val = 1
      rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
    have hinv_mul : UH * UHi = (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) := by
      change (phaseGadgetUnitary H).val * ((phaseGadgetUnitary H)⁻¹).val = 1
      rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
    constructor
    · intro hEq
      calc UP * E * UH = (E * UHi) * UH := by rw [hEq]
        _ = E * (UHi * UH) := Matrix.mul_assoc _ _ _
        _ = E * (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) := by rw [hmul_inv]
        _ = E := Matrix.mul_one _
    · intro hEq
      calc UP * E = UP * E * (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) := (Matrix.mul_one _).symm
        _ = UP * E * (UH * UHi) := by rw [hinv_mul]
        _ = (UP * E * UH) * UHi := (Matrix.mul_assoc _ _ _).symm
        _ = E * UHi := by rw [hEq]
  change (UP * E = E * UHi) ↔ _
  rw [hinv_eq, ← phaseGadgetUnitary_eq_one_iff]
  have hwt_block : ∀ (b : Fin k → Bool) (c : Fin r → Bool),
      phasePolyWeight (ZXDiagram.transversalBlock H P L S)
          (vecToZMod2 (bitAppend b c)) =
        phasePolyWeight H (vecToZMod2 b) +
          phasePolyWeight P (L *ᵥ vecToZMod2 b + S *ᵥ vecToZMod2 c) := by
    intro b c
    rw [phasePolyWeight_eq_sum, phasePolyWeight_eq_sum, phasePolyWeight_eq_sum, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [ZXDiagram.transversalBlock, dotProduct, dotProduct, Fin.sum_univ_add]
      have h0 : (∑ j : Fin r,
          vstack (hstack H (0 : Matrix (Fin h) (Fin r) (ZMod 2))) (hstack (P * L) (P * S))
            (Fin.castAdd p i) (Fin.natAdd k j) *
            vecToZMod2 (bitAppend b c) (Fin.natAdd k j)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_; simp
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      have hrow : ZXDiagram.transversalBlock H P L S (Fin.natAdd h i) ⬝ᵥ
          vecToZMod2 (bitAppend b c) =
          (P * hstack L S) i ⬝ᵥ vecToZMod2 (bitAppend b c) := by
        rw [dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ZXDiagram.transversalBlock, vstack_natAdd]
        congr 1
        refine Fin.addCases (fun c₁ ↦ ?_) (fun c₂ ↦ ?_) j
        · simp [Matrix.mul_apply]
        · simp [Matrix.mul_apply]
      rw [hrow]
      change ((P * hstack L S) *ᵥ vecToZMod2 (bitAppend b c)) i =
        (P *ᵥ (L *ᵥ vecToZMod2 b + S *ᵥ vecToZMod2 c)) i
      rw [← Matrix.mulVec_mulVec, ZXDiagram.hstack_mulVec_bitAppend]
  have hLHS_apply : ∀ (y : Fin n → Bool) (b : Fin k → Bool),
      (UP * E * UH) y b =
        Complex.exp (Complex.I *
            ((π / 4 * (phasePolyWeight P (vecToZMod2 y) : ℝ) : ℝ) : ℂ)) *
          E y b *
          Complex.exp (Complex.I *
            ((π / 4 * (phasePolyWeight H (vecToZMod2 b) : ℝ) : ℝ) : ℂ)) := by
    intro y b
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [Matrix.mul_apply, Finset.sum_eq_single y]
      · change ((phaseGadgetUnitary P : unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) y y *
          E y b *
          ((phaseGadgetUnitary H : unitaryGroup (Fin k → Bool) ℂ) : Matrix _ _ ℂ) b b = _
        rw [phaseGadgetUnitary_eq_withAngle, phaseGadgetUnitaryWithAngle_eq_diagGate,
          diagGate_apply, phaseGadgetUnitary_eq_withAngle, phaseGadgetUnitaryWithAngle_eq_diagGate,
          diagGate_apply]
        simp
      · intro z _ hz
        have hP0 : UP y z = 0 := by
          change ((phaseGadgetUnitary P : unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) y z = 0
          rw [phaseGadgetUnitary_eq_withAngle, phaseGadgetUnitaryWithAngle_eq_diagGate,
            diagGate_apply]
          simp [Ne.symm hz]
        rw [hP0, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro b' _ hb'
      have h0 : UH b' b = 0 := by
        change ((phaseGadgetUnitary H : unitaryGroup (Fin k → Bool) ℂ) : Matrix _ _ ℂ) b' b = 0
        rw [phaseGadgetUnitary_eq_withAngle, phaseGadgetUnitaryWithAngle_eq_diagGate,
          diagGate_apply]
        simp [hb']
      rw [h0, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hE_at : ∀ (b : Fin k → Bool) (c : Fin r → Bool),
      E (vecToZMod2.symm (L *ᵥ vecToZMod2 b + S *ᵥ vecToZMod2 c)) b = 1 := by
    intro b c
    change cssEncoderMap L S (vecToZMod2.symm (L *ᵥ vecToZMod2 b + S *ᵥ vecToZMod2 c)) b = 1
    rw [cssEncoderMap_apply, Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'
      have hne : L *ᵥ vecToZMod2 b + S *ᵥ vecToZMod2 c ≠
          L *ᵥ vecToZMod2 b + S *ᵥ vecToZMod2 c' := by
        intro heq
        rw [← ZXDiagram.hstack_mulVec_bitAppend, ← ZXDiagram.hstack_mulVec_bitAppend] at heq
        have hbc := vecToZMod2.injective (hInj heq)
        apply hc'; ext j
        have := congrFun hbc (Fin.natAdd k j)
        simpa using this.symm
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  constructor
  · intro hEq
    apply Subtype.ext; ext y x
    rw [phaseGadgetUnitary_eq_withAngle, phaseGadgetUnitaryWithAngle_eq_diagGate, diagGate_apply,
      Submonoid.coe_one, Matrix.one_apply]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      let b := bitLeft y
      let c := bitRight y
      have hybc : y = bitAppend b c := (bitAppend_bitLeft_bitRight y).symm
      let w : Fin n → Bool := vecToZMod2.symm (L *ᵥ vecToZMod2 b + S *ᵥ vecToZMod2 c)
      have hwb := congrFun (congrFun hEq w) b
      rw [hLHS_apply w b, hE_at b c, mul_one, Equiv.apply_symm_apply] at hwb
      rw [hybc, hwt_block b c, Nat.cast_add, mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]
      rw [mul_comm] at hwb
      exact hwb
    · simp [hyx]
  · intro hU1
    ext y b
    rw [hLHS_apply y b]
    by_cases hex : ∃ c : Fin r → Bool, vecToZMod2 y = L *ᵥ vecToZMod2 b + S *ᵥ vecToZMod2 c
    · rcases hex with ⟨c, hc⟩
      have hdiag := congrFun (congrFun (congrArg Subtype.val hU1) (bitAppend b c))
        (bitAppend b c)
      rw [phaseGadgetUnitary_eq_withAngle, phaseGadgetUnitaryWithAngle_eq_diagGate, diagGate_apply,
        Submonoid.coe_one, Matrix.one_apply] at hdiag
      simp only [↓reduceIte] at hdiag
      rw [hwt_block b c, Nat.cast_add, mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]
        at hdiag
      rw [hc]
      let eP := Complex.exp
        (Complex.I * ↑(π / 4 * ↑(phasePolyWeight P (L *ᵥ vecToZMod2 b + S *ᵥ vecToZMod2 c))))
      let eH := Complex.exp (Complex.I * ↑(π / 4 * ↑(phasePolyWeight H (vecToZMod2 b))))
      change eP * E y b * eH = E y b
      have hdiag' : eH * eP = 1 := hdiag
      calc eP * E y b * eH
          = (eH * eP) * E y b := by ring
        _ = 1 * E y b := by rw [hdiag']
        _ = E y b := one_mul _
    · have hE0 : E y b = 0 := by
        change cssEncoderMap L S y b = 0
        rw [cssEncoderMap_apply]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hne : vecToZMod2 y ≠ L *ᵥ vecToZMod2 b + S *ᵥ vecToZMod2 c :=
          fun h ↦ hex ⟨c, h⟩
        simp [hne]
      rw [hE0, mul_zero, zero_mul]

/-- **Theorem 4.1 (`thm:char-transversal`, existential single-qubit transversal form)**:
a CSS code `(L, S)` with linearly independent columns admits a single-qubit transversal `T`-power
implementation of `D_H†` if and only if there exists a matrix `P` whose rows all have Hamming
weight `1` such that `transversalBlock H P L S` is triorthogonal. -/
theorem char_transversal {n k r h : ℕ}
    (H : Matrix (Fin h) (Fin k) (ZMod 2))
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin n) (Fin r) (ZMod 2))
    (hInj : Function.Injective (hstack L S).mulVec) :
    (∃ (p : ℕ) (P : Matrix (Fin p) (Fin n) (ZMod 2)),
        IsSingleQubitTransversalP P ∧
        ((phaseGadgetUnitary P : unitaryGroup (Fin n → Bool) ℂ) :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * cssEncoderMap L S =
        cssEncoderMap L S *
          (((phaseGadgetUnitary H)⁻¹ : unitaryGroup (Fin k → Bool) ℂ) :
            Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) ↔
      ∃ (p : ℕ) (P : Matrix (Fin p) (Fin n) (ZMod 2)),
        IsSingleQubitTransversalP P ∧
        IsTriorthogonal (ZXDiagram.transversalBlock H P L S) := by
  constructor
  · rintro ⟨p, P, hP, hEq⟩
    exact ⟨p, P, hP, (char_transversal_fixed H P L S hInj).mp hEq⟩
  · rintro ⟨p, P, hP, htri⟩
    exact ⟨p, P, hP, (char_transversal_fixed H P L S hInj).mpr htri⟩

/-- **Remark 4.2 (multi-block transversality)**: given a partition `block : Fin n → Fin b` of the
physical qubits into `b` code blocks, a phase-gadget matrix `P` is multi-block transversal if
every row of `P` acts on at most one qubit in each code block. -/
def IsMultiBlockTransversalP {p n b : ℕ} (block : Fin n → Fin b)
    (P : Matrix (Fin p) (Fin n) (ZMod 2)) : Prop :=
  ∀ (i : Fin p) (blk : Fin b),
    (Finset.univ.filter fun j : Fin n ↦ block j = blk ∧ P i j ≠ 0).card ≤ 1

/-- **Remark 4.2 (multi-block transversal characterisation)**:
a CSS code `(L, S)` partitioned into `b` code blocks admits a multi-block transversal `D₃`
implementation of `D_H†` if and only if there exists a multi-block transversal matrix `P` making
`transversalBlock H P L S` triorthogonal. -/
theorem char_transversal_multiBlock {n k r h b : ℕ} (block : Fin n → Fin b)
    (H : Matrix (Fin h) (Fin k) (ZMod 2))
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin n) (Fin r) (ZMod 2))
    (hInj : Function.Injective (hstack L S).mulVec) :
    (∃ (p : ℕ) (P : Matrix (Fin p) (Fin n) (ZMod 2)),
        IsMultiBlockTransversalP block P ∧
        ((phaseGadgetUnitary P : unitaryGroup (Fin n → Bool) ℂ) :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * cssEncoderMap L S =
        cssEncoderMap L S *
          (((phaseGadgetUnitary H)⁻¹ : unitaryGroup (Fin k → Bool) ℂ) :
            Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) ↔
      ∃ (p : ℕ) (P : Matrix (Fin p) (Fin n) (ZMod 2)),
        IsMultiBlockTransversalP block P ∧
        IsTriorthogonal (ZXDiagram.transversalBlock H P L S) := by
  constructor
  · rintro ⟨p, P, hP, hEq⟩
    exact ⟨p, P, hP, (char_transversal_fixed H P L S hInj).mp hEq⟩
  · rintro ⟨p, P, hP, htri⟩
    exact ⟨p, P, hP, (char_transversal_fixed H P L S hInj).mpr htri⟩

end Papers.arxiv_2404_07828
