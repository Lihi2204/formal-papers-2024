module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Ramirez, Elaine Wong, Caio Alves,
   Sarah Chehade, Ryan Bennink, "Expressiveness of Commutative Quantum Circuits: A Probabilistic
   Approach", arXiv:2404.19727v2, https://arxiv.org/abs/2404.19727, DOI:
   https://doi.org/10.1109/TQE.2024.3488518. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19727.BorderedMinors

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Jacobi Complementary Hadamard Minor Reduction for Lemma 1 (`lem_minor`)

Connects the bordered `(N + 1) × (N + 1)` Hadamard minor `P.borderedHadamardSubmatrix rows` of a
`PauliZCircuit n N` to the complementary `(2^r - 1 - N) × (2^r - 1 - N)` minor of `H_{2^r}`
(`r = P.rowSpaceRank`), yielding unconditional exact equality `V_U = |det(Ω'')|` whenever:

- `2 ^ P.rowSpaceRank - 5 ≤ N` (`PauliZCircuit.exists_bordered_hadamard_minor_eq_of_compl_le_four`),
- the omitted nonzero columns in `𝔽₂^r` are linearly independent
  (`PauliZCircuit.exists_bordered_hadamard_minor_eq_of_compl_linearIndependent`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2404_19727

open scoped BigOperators Matrix

namespace PauliZCircuit

variable {n N : ℕ}

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma exists_qubitBasis_subBinary_row (P : PauliZCircuit n N) {v : Fin N → ZMod 2}
    (hv : v ∈ P.rowSpace) :
    ∃ x : QubitBasis n,
      (fun j : Fin N ↦ ((((binaryTupleMatrix n * P.archMatrix) x j).val : ℕ) : ℤ)) =
        zmod2Lift v := by
  obtain ⟨u, hu⟩ := (P.mem_rowSpace_iff v).mp hv
  let x : QubitBasis n := fun m ↦ decide (u m = 1)
  refine ⟨x, ?_⟩
  funext j
  rw [← hu, zmod2Lift_apply]
  congr 2
  simp only [Matrix.mul_apply, binaryTupleMatrix_apply, Matrix.vecMul, dotProduct, x]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hdec : ∀ z : ZMod 2, (if decide (z = 1) = true then (1 : ZMod 2) else 0) = z := by decide
  rw [hdec (u m)]

private lemma exists_rows_of_rowSpace (P : PauliZCircuit n N) {w : Fin N → Fin N → ZMod 2}
    (hw : ∀ i, w i ∈ P.rowSpace) :
    ∃ rows : Fin N → QubitBasis n, ∀ i, P.subBinary rows i = zmod2Lift (w i) := by
  choose f hf using fun i ↦ P.exists_qubitBasis_subBinary_row (hw i)
  refine ⟨f, fun i ↦ ?_⟩
  funext j
  rw [subBinary_apply]
  exact congrFun (hf i) j

private lemma exists_col_encoding (P : PauliZCircuit n N) :
    ∃ (eV : (Fin P.rowSpaceRank → ZMod 2) ≃ₗ[ZMod 2] P.rowSpace)
      (col : Fin N → (Fin P.rowSpaceRank → ZMod 2)),
      (∀ j : Fin N, col j ≠ 0) ∧
      Function.Injective col ∧
      (∀ x : Fin P.rowSpaceRank → ZMod 2, ∀ j : Fin N, (eV x).1 j = dotProduct x (col j)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let r := P.rowSpaceRank
  have hfin : Module.finrank (ZMod 2) P.rowSpace = r := P.rowSpaceRank_eq_finrank.symm
  let b0 := Module.finBasis (ZMod 2) P.rowSpace
  let er : Fin r ≃ Fin (Module.finrank (ZMod 2) P.rowSpace) := (Fin.castOrderIso hfin.symm).toEquiv
  let b : Module.Basis (Fin r) (ZMod 2) P.rowSpace := b0.reindex er.symm
  let eV : (Fin r → ZMod 2) ≃ₗ[ZMod 2] P.rowSpace :=
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Fin r)).symm.trans b.repr.symm
  let col : Fin N → (Fin r → ZMod 2) := fun j i ↦ (b i).1 j
  have heV_eval : ∀ x j, (eV x).1 j = dotProduct x (col j) := by
    intro x j
    have hx : eV x = ∑ i : Fin r, x i • b i := by
      simp [eV, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_fintype, Finsupp.linearEquivFunOnFinite]
    rw [hx]
    simp [col, dotProduct]
  have hrow_in_span : ∀ m : Fin n, ∃ x : Fin r → ZMod 2, (eV x).1 = P.archMatrix.row m := by
    intro m
    have hm : P.archMatrix.row m ∈ P.rowSpace := by
      rw [P.rowSpace_eq_span_rows]
      exact Submodule.subset_span ⟨m, rfl⟩
    refine ⟨eV.symm ⟨P.archMatrix.row m, hm⟩, ?_⟩
    simp
  have hcol_ne : ∀ j : Fin N, col j ≠ 0 := by
    intro j h0
    obtain ⟨m, hm⟩ := P.nonempty j
    obtain ⟨x, hx⟩ := hrow_in_span m
    have hj := congrFun hx j
    rw [heV_eval, h0, dotProduct_zero] at hj
    simp [Matrix.row_apply, P.archMatrix_apply, hm] at hj
  have hcol_inj : Function.Injective col := by
    intro j₁ j₂ h12
    have hq : P.qubits j₁ = P.qubits j₂ := by
      ext m
      obtain ⟨x, hx⟩ := hrow_in_span m
      have h1 := congrFun hx j₁
      have h2 := congrFun hx j₂
      rw [heV_eval, h12] at h1
      rw [heV_eval] at h2
      have heq : P.archMatrix.row m j₁ = P.archMatrix.row m j₂ := h1.symm.trans h2
      simp only [Matrix.row_apply, P.archMatrix_apply] at heq
      by_cases hm1 : m ∈ P.qubits j₁ <;> by_cases hm2 : m ∈ P.qubits j₂
      · exact iff_of_true hm1 hm2
      · simp [hm1, hm2] at heq
      · simp [hm1, hm2] at heq
      · exact iff_of_false hm1 hm2
    exact P.injective hq
  exact ⟨eV, col, hcol_ne, hcol_inj, heV_eval⟩

private lemma rotations_le_two_pow_rowSpaceRank_sub_one (P : PauliZCircuit n N) :
    N ≤ 2 ^ P.rowSpaceRank - 1 := by
  obtain ⟨_, col, hcol_ne, hcol_inj, _⟩ := P.exists_col_encoding
  let colSub : Fin N → {y : Fin P.rowSpaceRank → ZMod 2 // y ≠ 0} := fun j ↦ ⟨col j, hcol_ne j⟩
  have hinj : Function.Injective colSub := fun _ _ h ↦ hcol_inj (congrArg Subtype.val h)
  have hcard := Fintype.card_le_of_injective colSub hinj
  have hcard_sub : Fintype.card {y : Fin P.rowSpaceRank → ZMod 2 // y ≠ 0} =
      2 ^ P.rowSpaceRank - 1 := by
    have hcompl := Fintype.card_subtype_compl (fun y : Fin P.rowSpaceRank → ZMod 2 ↦ y = 0)
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcompl
    have hzero : Fintype.card {y : Fin P.rowSpaceRank → ZMod 2 // y = 0} = 1 :=
      Fintype.card_unique
    rw [hzero] at hcompl
    exact hcompl
  simpa only [Fintype.card_fin, hcard_sub] using hcard

private lemma zmod2_exists_dotProduct_eq {r k : ℕ} (v : Fin k → (Fin r → ZMod 2))
    (hv : LinearIndependent (ZMod 2) v) (c : Fin k → ZMod 2) :
    ∃ w : Fin r → ZMod 2, ∀ i : Fin k, dotProduct w (v i) = c i := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let M : Matrix (Fin k) (Fin r) (ZMod 2) := Matrix.of v
  have hrow : LinearIndependent (ZMod 2) M.row := by
    have hm : M.row = v := by ext i j; rfl
    exact hm ▸ hv
  have hsurj : M.mulVec.Surjective :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (LinearIndependent.rank_matrix hrow)
  obtain ⟨w, hw⟩ := hsurj c
  refine ⟨w, fun i ↦ ?_⟩
  have hi := congr_fun hw i
  simpa only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, mul_comm] using hi

/-- Jacobi complementary minor identity for orthogonal integer matrices `H * Hᵀ = m • I`:
`|det(H)| * |det(D)| = |det(A)| * |m|^{|β|}` where `A` is the `α × α` block and `D` is the
complementary `β × β` block. -/
private theorem hadamard_compl_minor_det {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (H : Matrix (α ⊕ β) (α ⊕ β) ℤ) (m : ℤ)
    (hHT : H * Hᵀ = m • (1 : Matrix (α ⊕ β) (α ⊕ β) ℤ)) :
    H.det.natAbs * (H.submatrix Sum.inr Sum.inr).det.natAbs =
      (H.submatrix Sum.inl Sum.inl).det.natAbs * m.natAbs ^ Fintype.card β := by
  let A := H.submatrix Sum.inl Sum.inl
  let B := H.submatrix Sum.inl Sum.inr
  let C := H.submatrix Sum.inr Sum.inl
  let D := H.submatrix Sum.inr Sum.inr
  have hH_blocks : H = Matrix.fromBlocks A B C D := by
    ext i j; cases i <;> cases j <;> rfl
  let R : Matrix (α ⊕ β) (α ⊕ β) ℤ := Matrix.fromBlocks (1 : Matrix α α ℤ) Cᵀ 0 Dᵀ
  have hR_det : R.det = D.det := by
    simp [R, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_transpose]
  have hAB : A * Cᵀ + B * Dᵀ = 0 := by
    ext i j
    have hij := congrFun (congrFun hHT (Sum.inl i)) (Sum.inr j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Matrix.smul_apply,
      Matrix.one_apply, reduceCtorEq, ↓reduceIte, smul_zero, A, B, C, D, Matrix.submatrix_apply,
      Matrix.add_apply] at hij ⊢
    exact hij
  have hCD : C * Cᵀ + D * Dᵀ = m • (1 : Matrix β β ℤ) := by
    ext i j
    have hij := congrFun (congrFun hHT (Sum.inr i)) (Sum.inr j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Matrix.smul_apply,
      Matrix.one_apply, Sum.inr.inj_iff, smul_eq_mul, C, D, Matrix.submatrix_apply,
      Matrix.add_apply] at hij ⊢
    exact hij
  have hHR : H * R = Matrix.fromBlocks A 0 C (m • (1 : Matrix β β ℤ)) := by
    rw [hH_blocks]
    change Matrix.fromBlocks A B C D * Matrix.fromBlocks 1 Cᵀ 0 Dᵀ = _
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, hAB, hCD]
  have hdet : H.det * D.det = A.det * m ^ Fintype.card β := by
    have h1 := congrArg Matrix.det hHR
    rw [Matrix.det_mul, hR_det, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul,
      Matrix.det_one, mul_one] at h1
    exact h1
  have hnat := congrArg Int.natAbs hdet
  simpa only [Int.natAbs_mul, Int.natAbs_pow, A, D] using hnat

private lemma prod_neg_one_eq_one_sub_two_dot {r : ℕ} (x y : QubitBasis r) :
    sylvesterHadamard r x y =
      1 - 2 * (((dotProduct (fun i ↦ if x i then (1 : ZMod 2) else 0)
        (fun i ↦ if y i then (1 : ZMod 2) else 0)).val : ℕ) : ℤ) := by
  have hprod : ∀ s : Finset (Fin r), ∀ f : Fin r → ZMod 2,
      (∏ i ∈ s, if f i = 1 then (-1 : ℤ) else 1) =
        1 - 2 * (((∑ i ∈ s, f i).val : ℕ) : ℤ) := by
    intro s f
    induction s using Finset.induction with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has, ih]
      rcases zmod2_cases (f a) with h | h
      · simp [h]
      · simp only [h, ↓reduceIte]
        have h1s : (((1 + ∑ i ∈ s, f i).val : ℕ) : ℤ) =
            1 - (((∑ i ∈ s, f i).val : ℕ) : ℤ) := by
          rcases zmod2_cases (∑ i ∈ s, f i) with hs | hs <;> rw [hs] <;> decide
        rw [h1s]
        ring
  rw [sylvesterHadamard_apply]
  have hf : (fun i ↦ (if x i then (1 : ZMod 2) else 0) * (if y i then (1 : ZMod 2) else 0)) =
      fun i ↦ if x i && y i then (1 : ZMod 2) else 0 := by
    funext i; cases x i <;> cases y i <;> decide
  simp only [dotProduct, hf]
  rw [← hprod Finset.univ (fun i ↦ if x i && y i then (1 : ZMod 2) else 0)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases x i <;> cases y i <;> decide

private noncomputable def qubitBasisZMod2Equiv (r : ℕ) : QubitBasis r ≃ (Fin r → ZMod 2) where
  toFun x i := if x i then 1 else 0
  invFun v i := decide (v i = 1)
  left_inv x := by funext i; cases hx : x i <;> simp [hx]
  right_inv v := by
    funext i
    rcases zmod2_cases (v i) with h | h <;> simp [h]

/-- Every `m × m` (`0 < m`) `±1` integer matrix has determinant divisible by `2^(m - 1)`. -/
private theorem pmOne_two_pow_dvd_det {m : ℕ} (hm : 0 < m) (M : Matrix (Fin m) (Fin m) ℤ)
    (hpm : ∀ i j, M i j = 1 ∨ M i j = -1) :
    (2 : ℤ) ^ (m - 1) ∣ M.det := by
  rcases Nat.exists_eq_add_one.mpr hm with ⟨k, rfl⟩
  simp only [Nat.add_sub_cancel]
  let c : Fin (k + 1) → ℤ := fun i ↦ if i = 0 then 0 else 1
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.of fun i j ↦ M i j - c i * M 0 j
  have hMB : M.det = B.det := Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c])
    fun i j ↦ by simp [B, c]
  let D : Fin (k + 1) → ℤ := fun i ↦ if i = 0 then 1 else 2
  let C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.of fun i j ↦
    if i = 0 then M 0 j else (M i j - M 0 j) / 2
  have hBC : B = Matrix.diagonal D * C := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, B, D, C, Matrix.of_apply]
    by_cases hi : i = 0
    · simp [hi, c]
    · simp only [hi, ↓reduceIte, c, one_mul]
      rcases hpm i j with h1 | h1 <;> rcases hpm 0 j with h0 | h0 <;> simp [h1, h0]
  rw [hMB, hBC, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : ∏ i : Fin (k + 1), D i = (2 : ℤ) ^ k := by
    rw [Fin.prod_univ_succ]; simp [D]
  rw [hprod]
  exact dvd_mul_right _ _

/-- Every nonzero `±1` matrix of size `m ≤ 4` has determinant magnitude equal to a power of `2`. -/
private theorem pmOne_det_isPowTwo_of_le_four {m : ℕ} (hm : m ≤ 4) (M : Matrix (Fin m) (Fin m) ℤ)
    (hpm : ∀ i j, M i j = 1 ∨ M i j = -1) (hdet : M.det ≠ 0) :
    ∃ k : ℕ, M.det.natAbs = 2 ^ k := by
  by_cases hm0 : m = 0
  · subst hm0
    have hd : M.det = 1 := Matrix.det_isEmpty
    rw [hd]; exact ⟨0, rfl⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hdvd : (2 ^ (m - 1) : ℤ) ∣ M.det := by
      simpa using pmOne_two_pow_dvd_det hm_pos M hpm
    obtain ⟨c, hc⟩ := Int.natCast_dvd.mp hdvd
    have hc_pos : 0 < c := by
      have hpos : 0 < M.det.natAbs := Int.natAbs_pos.mpr hdet
      rw [hc] at hpos; exact Nat.pos_of_mul_pos_left hpos
    have hsq : (M.det.natAbs : ℝ) ^ 2 ≤ (m : ℝ) ^ m := by
      simpa using pmOne_det_sq_le_pow M hpm
    have hsq_nat : M.det.natAbs ^ 2 ≤ m ^ m := by exact_mod_cast hsq
    rw [hc] at hsq_nat
    have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · norm_num at hsq_nat
      have hc1 : c = 1 := by nlinarith
      rw [hc, hc1]; exact ⟨0, rfl⟩
    · norm_num at hsq_nat
      have hc1 : c = 1 := by nlinarith
      rw [hc, hc1]; exact ⟨1, rfl⟩
    · norm_num at hsq_nat
      have hc1 : c = 1 := by nlinarith
      rw [hc, hc1]; exact ⟨2, rfl⟩
    · norm_num at hsq_nat
      have hc_le : c ≤ 2 := by nlinarith
      have hc12 : c = 1 ∨ c = 2 := by omega
      rcases hc12 with rfl | rfl
      · rw [hc]; exact ⟨3, rfl⟩
      · rw [hc]; exact ⟨4, rfl⟩

private lemma uRow_encoding_of_det_ne_zero (P : PauliZCircuit n N)
    (eV : (Fin P.rowSpaceRank → ZMod 2) ≃ₗ[ZMod 2] P.rowSpace)
    (rows : Fin N → QubitBasis n) (hdet : (P.borderedHadamardSubmatrix rows).det ≠ 0) :
    ∃ uRow : Fin N → (Fin P.rowSpaceRank → ZMod 2),
      (∀ i, P.subBinary rows i = zmod2Lift (eV (uRow i)).1) ∧
      (∀ i, uRow i ≠ 0) ∧ Function.Injective uRow := by
  have hsub_det : (P.subBinary rows).det ≠ 0 := by
    intro h0
    apply hdet
    rw [P.borderedHadamardSubmatrix_det, h0, mul_zero]
  have hrow_mem : ∀ x : QubitBasis n,
      (fun j : Fin N ↦ (binaryTupleMatrix n * P.archMatrix) x j) ∈ P.rowSpace := by
    intro x
    rw [P.rowSpace_eq_span_rows]
    have hsum : (fun j ↦ (binaryTupleMatrix n * P.archMatrix) x j) =
        ∑ k : Fin n, binaryTupleMatrix n x k • P.archMatrix.row k := by
      funext j; simp [Matrix.mul_apply, Matrix.row_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let uRow : Fin N → (Fin P.rowSpaceRank → ZMod 2) := fun i ↦
    eV.symm ⟨fun j ↦ (binaryTupleMatrix n * P.archMatrix) (rows i) j, hrow_mem (rows i)⟩
  have huRow_eval : ∀ i, P.subBinary rows i = zmod2Lift (eV (uRow i)).1 := fun i ↦ by
    funext j
    have hu : (eV (uRow i)).1 j = (binaryTupleMatrix n * P.archMatrix) (rows i) j := by
      simp [uRow]
    simp only [subBinary_apply, zmod2Lift_apply, hu]
  have huRow_ne : ∀ i, uRow i ≠ 0 := fun i h0 ↦ by
    have hrow0 : ∀ j : Fin N, P.subBinary rows i j = 0 := fun j ↦ by
      rw [congrFun (huRow_eval i) j, h0, map_zero, zmod2Lift_apply]
      rfl
    exact hsub_det (Matrix.det_eq_zero_of_row_eq_zero i hrow0)
  have huRow_inj : Function.Injective uRow := fun i₁ i₂ h ↦ by
    by_contra hne
    have hrow_eq : (P.subBinary rows).row i₁ = (P.subBinary rows).row i₂ := by
      funext j
      rw [Matrix.row_apply, Matrix.row_apply, congrFun (huRow_eval i₁) j,
        congrFun (huRow_eval i₂) j, h]
    exact hsub_det (Matrix.det_zero_of_row_eq hne hrow_eq)
  exact ⟨uRow, huRow_eval, huRow_ne, huRow_inj⟩

private theorem jacobi_of_encoding (P : PauliZCircuit n N)
    (eV : (Fin P.rowSpaceRank → ZMod 2) ≃ₗ[ZMod 2] P.rowSpace)
    (col : Fin N → (Fin P.rowSpaceRank → ZMod 2))
    (heV_eval : ∀ x j, (eV x).1 j = dotProduct x (col j))
    (hcol_ne : ∀ j, col j ≠ 0) (hcol_inj : Function.Injective col)
    (rows : Fin N → QubitBasis n)
    (uRow : Fin N → (Fin P.rowSpaceRank → ZMod 2))
    (huRow_eval : ∀ i, P.subBinary rows i = zmod2Lift (eV (uRow i)).1)
    (huRow_ne : ∀ i, uRow i ≠ 0) (huRow_inj : Function.Injective uRow)
    (J D : Fin (2 ^ P.rowSpaceRank - 1 - N) → (Fin P.rowSpaceRank → ZMod 2))
    (hJ_ne : ∀ a, J a ≠ 0) (hJ_inj : Function.Injective J) (hJ_disj : ∀ a i, J a ≠ uRow i)
    (hD_ne : ∀ b, D b ≠ 0) (hD_inj : Function.Injective D) (hD_disj : ∀ b j, D b ≠ col j) :
    (2 ^ P.rowSpaceRank) ^ (2 ^ (P.rowSpaceRank - 1)) *
      (Matrix.of fun a b ↦
        sylvesterHadamard P.rowSpaceRank
          ((qubitBasisZMod2Equiv P.rowSpaceRank).symm (J a))
          ((qubitBasisZMod2Equiv P.rowSpaceRank).symm (D b))).det.natAbs =
      (P.borderedHadamardSubmatrix rows).det.natAbs *
        (2 ^ P.rowSpaceRank) ^ (2 ^ P.rowSpaceRank - 1 - N) := by
  let r := P.rowSpaceRank
  let m := 2 ^ r - 1 - N
  let fRow : Option (Fin N) → (Fin r → ZMod 2) := Option.elim' 0 uRow
  let fCol : Option (Fin N) → (Fin r → ZMod 2) := Option.elim' 0 col
  have hfRow_inj : Function.Injective fRow := by
    rintro (_ | i₁) (_ | i₂) ha
    · rfl
    · exact absurd ha.symm (huRow_ne i₂)
    · exact absurd ha (huRow_ne i₁)
    · exact congr_arg some (huRow_inj ha)
  have hfCol_inj : Function.Injective fCol := by
    rintro (_ | j₁) (_ | j₂) hb
    · rfl
    · exact absurd hb.symm (hcol_ne j₂)
    · exact absurd hb (hcol_ne j₁)
    · exact congr_arg some (hcol_inj hb)
  let gRow : Option (Fin N) ⊕ Fin m → QubitBasis r :=
    Sum.elim (fun a ↦ (qubitBasisZMod2Equiv r).symm (fRow a))
      (fun a ↦ (qubitBasisZMod2Equiv r).symm (J a))
  let gCol : Option (Fin N) ⊕ Fin m → QubitBasis r :=
    Sum.elim (fun b ↦ (qubitBasisZMod2Equiv r).symm (fCol b))
      (fun b ↦ (qubitBasisZMod2Equiv r).symm (D b))
  have hgRow_inj : Function.Injective gRow := by
    rintro (a₁ | a₁) (a₂ | a₂) h
    · exact congr_arg Sum.inl (hfRow_inj ((qubitBasisZMod2Equiv r).symm.injective h))
    · exfalso
      have heq := (qubitBasisZMod2Equiv r).symm.injective h
      cases a₁ with
      | none => exact hJ_ne a₂ heq.symm
      | some i => exact hJ_disj a₂ i heq.symm
    · exfalso
      have heq := (qubitBasisZMod2Equiv r).symm.injective h
      cases a₂ with
      | none => exact hJ_ne a₁ heq
      | some i => exact hJ_disj a₁ i heq
    · exact congr_arg Sum.inr (hJ_inj ((qubitBasisZMod2Equiv r).symm.injective h))
  have hgCol_inj : Function.Injective gCol := by
    rintro (b₁ | b₁) (b₂ | b₂) h
    · exact congr_arg Sum.inl (hfCol_inj ((qubitBasisZMod2Equiv r).symm.injective h))
    · exfalso
      have heq := (qubitBasisZMod2Equiv r).symm.injective h
      cases b₁ with
      | none => exact hD_ne b₂ heq.symm
      | some j => exact hD_disj b₂ j heq.symm
    · exfalso
      have heq := (qubitBasisZMod2Equiv r).symm.injective h
      cases b₂ with
      | none => exact hD_ne b₁ heq
      | some j => exact hD_disj b₁ j heq
    · exact congr_arg Sum.inr (hD_inj ((qubitBasisZMod2Equiv r).symm.injective h))
  have hN_le : N + 1 ≤ 2 ^ r := by
    have h1 := P.rotations_le_two_pow_rowSpaceRank_sub_one
    change N ≤ 2 ^ r - 1 at h1
    have h2 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    omega
  have hcard_sum : Fintype.card (Option (Fin N) ⊕ Fin m) = Fintype.card (QubitBasis r) := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_bool, m]
    omega
  let eqR : Option (Fin N) ⊕ Fin m ≃ QubitBasis r :=
    Equiv.ofBijective gRow
      ((Fintype.bijective_iff_injective_and_card gRow).mpr ⟨hgRow_inj, hcard_sum⟩)
  let eqC : Option (Fin N) ⊕ Fin m ≃ QubitBasis r :=
    Equiv.ofBijective gCol
      ((Fintype.bijective_iff_injective_and_card gCol).mpr ⟨hgCol_inj, hcard_sum⟩)
  let H : Matrix (Option (Fin N) ⊕ Fin m) (Option (Fin N) ⊕ Fin m) ℤ :=
    (sylvesterHadamard r).submatrix eqR eqC
  have hHT : H * Hᵀ = ((2 ^ r : ℕ) : ℤ) • (1 : Matrix _ _ ℤ) := by
    ext x y
    have horth := congrFun (congrFun (sylvesterHadamard_mul_transpose r) (eqR x)) (eqR y)
    rw [Matrix.mul_apply]
    simp only [H, Matrix.submatrix_apply, Matrix.transpose_apply]
    rw [Fintype.sum_equiv eqC
      (fun c ↦ sylvesterHadamard r (eqR x) (eqC c) * sylvesterHadamard r (eqR y) (eqC c))
      (fun c ↦ sylvesterHadamard r (eqR x) c * (sylvesterHadamard r)ᵀ c (eqR y)) (fun c ↦ by
        simp [Matrix.transpose_apply])]
    simp only [Matrix.mul_apply] at horth
    rw [horth]
    simp [Matrix.smul_apply, Matrix.one_apply, eqR.apply_eq_iff_eq]
  have hJ := hadamard_compl_minor_det H ((2 ^ r : ℕ) : ℤ) hHT
  have hH_det : H.det.natAbs = (2 ^ r) ^ (2 ^ (r - 1)) := by
    have habs : H.det.natAbs = (sylvesterHadamard r).det.natAbs := by
      have := congrArg Int.natAbs
        (Matrix.abs_det_submatrix_equiv_equiv eqR eqC (sylvesterHadamard r))
      simpa only [Int.natAbs_abs] using this
    rw [habs, sylvesterHadamard_abs_det r]
  have hA_det : (H.submatrix Sum.inl Sum.inl).det = (P.borderedHadamardSubmatrix rows).det := by
    let e : Option (Fin N) ≃ Unit ⊕ Fin N :=
      { toFun := fun o ↦ match o with | none => Sum.inl () | some i => Sum.inr i
        invFun := fun s ↦ match s with | Sum.inl () => none | Sum.inr i => some i
        left_inv := fun o ↦ by cases o <;> rfl
        right_inv := fun s ↦ by rcases s with ⟨⟩ | i <;> rfl }
    have hf0 : (qubitBasisZMod2Equiv r).symm 0 = fun _ ↦ false := by
      funext k; simp [qubitBasisZMod2Equiv]
    have hre : Matrix.reindex e e (H.submatrix Sum.inl Sum.inl) =
        Matrix.fromBlocks (1 : Matrix Unit Unit ℤ)
          (Matrix.of fun _ _ ↦ (1 : ℤ))
          (Matrix.of fun _ _ ↦ (1 : ℤ))
          (Matrix.of fun i j ↦ 1 - 2 * P.subBinary rows i j) := by
      ext a b
      rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
      · simp [e, H, Matrix.submatrix_apply, eqR, eqC, gRow, gCol, fRow, fCol, hf0,
          sylvesterHadamard_first_row]
      · simp [e, H, Matrix.submatrix_apply, eqR, eqC, gRow, gCol, fRow, fCol, hf0,
          sylvesterHadamard_first_row]
      · simp [e, H, Matrix.submatrix_apply, eqR, eqC, gRow, gCol, fRow, fCol, hf0,
          sylvesterHadamard_first_col]
      · simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.coe_fn_symm_mk,
          Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
        change sylvesterHadamard r ((qubitBasisZMod2Equiv r).symm (uRow i))
          ((qubitBasisZMod2Equiv r).symm (col j)) = 1 - 2 * P.subBinary rows i j
        rw [prod_neg_one_eq_one_sub_two_dot]
        have heq1 : (qubitBasisZMod2Equiv r) ((qubitBasisZMod2Equiv r).symm (uRow i)) = uRow i :=
          Equiv.apply_symm_apply _ _
        have heq2 : (qubitBasisZMod2Equiv r) ((qubitBasisZMod2Equiv r).symm (col j)) = col j :=
          Equiv.apply_symm_apply _ _
        have hu := congrFun (huRow_eval i) j
        simp only [zmod2Lift_apply, heV_eval] at hu
        rw [hu]
        change 1 - 2 * (((dotProduct ((qubitBasisZMod2Equiv r) ((qubitBasisZMod2Equiv r).symm
          (uRow i))) ((qubitBasisZMod2Equiv r) ((qubitBasisZMod2Equiv r).symm (col j)))).val :
          ℕ) : ℤ) = _
        rw [heq1, heq2]
    have hdet_eq : (H.submatrix Sum.inl Sum.inl).det =
        (Matrix.reindex e e (H.submatrix Sum.inl Sum.inl)).det :=
      (Matrix.det_reindex_self e _).symm
    rw [hdet_eq, hre, Matrix.det_fromBlocks_one₁₁]
    have hdiff : (Matrix.of fun i j : Fin N ↦ 1 - 2 * P.subBinary rows i j) -
        (Matrix.of fun (_ : Fin N) (_ : Unit) ↦ (1 : ℤ)) *
          (Matrix.of fun (_ : Unit) (_ : Fin N) ↦ (1 : ℤ)) =
        (-2 : ℤ) • P.subBinary rows := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Fintype.univ_punit,
        Finset.sum_singleton, mul_one, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hdiff, Matrix.det_smul, Fintype.card_fin, P.borderedHadamardSubmatrix_det]
  have hA_abs : (H.submatrix Sum.inl Sum.inl).det.natAbs =
      (P.borderedHadamardSubmatrix rows).det.natAbs := congrArg Int.natAbs hA_det
  have hD_eq : H.submatrix Sum.inr Sum.inr = Matrix.of fun a b ↦
      sylvesterHadamard r ((qubitBasisZMod2Equiv r).symm (J a))
        ((qubitBasisZMod2Equiv r).symm (D b)) := by
    ext a b; rfl
  rw [hH_det, hA_abs, hD_eq, Fintype.card_fin] at hJ
  simpa [Int.natAbs_pow, r, m] using hJ

private lemma compl_vectors_of_injective {r K : ℕ} (v : Fin K → (Fin r → ZMod 2))
    (hv_ne : ∀ i, v i ≠ 0) (hv_inj : Function.Injective v) (hK : K + 1 ≤ 2 ^ r) :
    ∃ w : Fin (2 ^ r - 1 - K) → (Fin r → ZMod 2),
      (∀ b, w b ≠ 0) ∧ Function.Injective w ∧ (∀ b i, w b ≠ v i) := by
  let f : Option (Fin K) → (Fin r → ZMod 2) := Option.elim' 0 v
  have hf_inj : Function.Injective f := by
    rintro (_ | i₁) (_ | i₂) h
    · rfl
    · exact absurd h.symm (hv_ne i₂)
    · exact absurd h (hv_ne i₁)
    · exact congr_arg some (hv_inj h)
  let S : Finset (Fin r → ZMod 2) := (Finset.univ.image f)ᶜ
  have hcard : S.card = 2 ^ r - 1 - K := by
    rw [Finset.card_compl, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin]
    omega
  let e : Fin (2 ^ r - 1 - K) ≃ S := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  refine ⟨fun b ↦ (e b).1, fun b h0 ↦ ?_, fun b₁ b₂ h ↦ e.injective (Subtype.ext h),
    fun b i h ↦ ?_⟩
  · have hmem : (0 : Fin r → ZMod 2) ∈ S := h0 ▸ (e b).2
    simp only [S, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    exact hmem ⟨none, rfl⟩
  · have hmem : v i ∈ S := h ▸ (e b).2
    simp only [S, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    exact hmem ⟨some i, rfl⟩

/-- **Lemma 1 (`lem_minor`, exact equality for `2^r - 5 ≤ N`)**:
whenever `2 ^ P.rowSpaceRank - 5 ≤ N`, every `PauliZCircuit n N` admits `N` rows of
`(U A)_{mod 2}` generating `P.halfLattice` over `ℤ`, giving
`V_U = 2^N * |det((U A)_{mod 2}^*)| = |det(Ω'')|`. -/
theorem exists_bordered_hadamard_minor_eq_of_compl_le_four (P : PauliZCircuit n N)
    (hN : 2 ^ P.rowSpaceRank - 5 ≤ N) :
    ∃ rows : Fin N → QubitBasis n,
      AddSubgroup.closure (Set.range fun i : Fin N ↦ P.subBinary rows i) = P.halfLattice ∧
      P.toCommCircuit.latticeVolume = 2 ^ N * (P.subBinary rows).det.natAbs ∧
      P.toCommCircuit.latticeVolume = (P.borderedHadamardSubmatrix rows).det.natAbs := by
  let r := P.rowSpaceRank
  let m := 2 ^ r - 1 - N
  obtain ⟨rows, hdet, q, hq_odd, hsub_eq, hbord_eq⟩ := P.exists_bordered_hadamard_minor_dvd_odd_quot
  obtain ⟨eV, col, hcol_ne, hcol_inj, heV_eval⟩ := P.exists_col_encoding
  obtain ⟨uRow, huRow_eval, huRow_ne, huRow_inj⟩ := P.uRow_encoding_of_det_ne_zero eV rows hdet
  have hN_le : N + 1 ≤ 2 ^ r := by
    have h1 := P.rotations_le_two_pow_rowSpaceRank_sub_one
    change N ≤ 2 ^ r - 1 at h1
    have h2 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    omega
  obtain ⟨J, hJ_ne, hJ_inj, hJ_disj⟩ := compl_vectors_of_injective uRow huRow_ne huRow_inj hN_le
  obtain ⟨D, hD_ne, hD_inj, hD_disj⟩ := compl_vectors_of_injective col hcol_ne hcol_inj hN_le
  have hJ := P.jacobi_of_encoding eV col heV_eval hcol_ne hcol_inj rows uRow huRow_eval huRow_ne
    huRow_inj J D hJ_ne hJ_inj hJ_disj hD_ne hD_inj hD_disj
  let M : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun a b ↦
    sylvesterHadamard r ((qubitBasisZMod2Equiv r).symm (J a))
      ((qubitBasisZMod2Equiv r).symm (D b))
  have hm_le : m ≤ 4 := by
    change 2 ^ r - 5 ≤ N at hN
    change 2 ^ r - 1 - N ≤ 4
    omega
  have hpm : ∀ a b, M a b = 1 ∨ M a b = -1 := fun a b ↦
    sylvesterHadamard_entry_eq_one_or_neg_one r _ _
  have hM_det : M.det ≠ 0 := by
    intro h0
    have hJ0 := hJ
    change (2 ^ r) ^ (2 ^ (r - 1)) * M.det.natAbs =
      (P.borderedHadamardSubmatrix rows).det.natAbs * (2 ^ r) ^ m at hJ0
    rw [h0, Int.natAbs_zero, mul_zero] at hJ0
    have hdet_pos : 0 < (P.borderedHadamardSubmatrix rows).det.natAbs := Int.natAbs_pos.mpr hdet
    have hpow_pos : 0 < (2 ^ r) ^ m := by positivity
    exact absurd hJ0.symm (Nat.mul_pos hdet_pos hpow_pos).ne'
  obtain ⟨kM, hkM⟩ := pmOne_det_isPowTwo_of_le_four hm_le M hpm hM_det
  have hJ_pow : q ∣ (2 ^ r) ^ (2 ^ (r - 1)) * 2 ^ kM := by
    refine ⟨P.toCommCircuit.latticeVolume * (2 ^ r) ^ m, ?_⟩
    have hJ0 := hJ
    change (2 ^ r) ^ (2 ^ (r - 1)) * M.det.natAbs =
      (P.borderedHadamardSubmatrix rows).det.natAbs * (2 ^ r) ^ m at hJ0
    rw [hkM, hbord_eq] at hJ0
    calc (2 ^ r) ^ (2 ^ (r - 1)) * 2 ^ kM
        = P.toCommCircuit.latticeVolume * q * (2 ^ r) ^ m := hJ0
      _ = q * (P.toCommCircuit.latticeVolume * (2 ^ r) ^ m) := by ring
  have hpow2_full : ∃ K, (2 ^ r) ^ (2 ^ (r - 1)) * 2 ^ kM = 2 ^ K := by
    rw [← pow_mul, ← pow_add]
    exact ⟨r * 2 ^ (r - 1) + kM, rfl⟩
  obtain ⟨K, hK⟩ := hpow2_full
  rw [hK] at hJ_pow
  have hq1 : q = 1 := by
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hJ_pow with ⟨t, _, ht⟩
    cases t with
    | zero => exact ht
    | succ t' =>
      exfalso
      have heven : Even q := by rw [ht, pow_succ']; exact even_two_mul _
      exact (Nat.not_even_iff_odd.mpr hq_odd) heven
  rw [hq1, mul_one] at hsub_eq hbord_eq
  have hsub_det_ne : (P.subBinary rows).det ≠ 0 := by
    intro h0
    have hVpos : 0 < P.toCommCircuit.latticeVolume := by
      rw [P.latticeVolume_eq_two_pow_mul_halfLatticeVolume]
      exact Nat.mul_pos (by positivity) P.halfLatticeVolume_pos
    rw [← hbord_eq, P.borderedHadamardSubmatrix_abs_det, h0, Int.natAbs_zero, mul_zero] at hVpos
    exact Nat.lt_irrefl 0 hVpos
  let L : AddSubgroup (Fin N → ℤ) :=
    AddSubgroup.closure (Set.range fun i : Fin N ↦ P.subBinary rows i)
  have hL_le : L ≤ P.halfLattice := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact P.subBinary_row_mem_halfLattice rows i
  have hL_idx : L.index = P.halfLattice.index := by
    rw [rowClosure_index_eq_natAbs_det (P.subBinary rows) hsub_det_ne, hsub_eq,
      P.halfLatticeVolume_eq_index]
  have hrel_idx : L.relIndex P.halfLattice = 1 := by
    have hmul := AddSubgroup.relIndex_mul_index hL_le
    rw [hL_idx] at hmul
    have hpos : 0 < P.halfLattice.index := by
      rw [← P.halfLatticeVolume_eq_index]
      exact P.halfLatticeVolume_pos
    nlinarith
  have htop : L.addSubgroupOf P.halfLattice = ⊤ :=
    AddSubgroup.index_eq_one.mp hrel_idx
  have hspan : L = P.halfLattice := by
    apply le_antisymm hL_le
    intro x hx
    have : ⟨x, hx⟩ ∈ L.addSubgroupOf P.halfLattice := by rw [htop]; trivial
    exact this
  exact ⟨rows, hspan,
    (P.latticeVolume_eq_bordered_hadamard_minor_of_span rows hspan).1, hbord_eq.symm⟩

private lemma exists_min_hadamard_minor_of_linearIndependent {r m : ℕ}
    (D : Fin m → (Fin r → ZMod 2)) (hD : LinearIndependent (ZMod 2) D) :
    ∃ J : Fin m → (Fin r → ZMod 2),
      (∀ a, J a ≠ 0) ∧ Function.Injective J ∧
      (Matrix.of fun a b ↦
        sylvesterHadamard r ((qubitBasisZMod2Equiv r).symm (J a))
          ((qubitBasisZMod2Equiv r).symm (D b))).det.natAbs = 2 ^ (m - 1) := by
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, ?_⟩
    simp [Matrix.det_isEmpty]
  · rcases Nat.exists_eq_add_one.mpr (Nat.pos_of_ne_zero hm0) with ⟨k, rfl⟩
    simp only [Nat.add_sub_cancel]
    have hex : ∀ a : Fin (k + 1), ∃ j : Fin r → ZMod 2,
        ∀ b : Fin (k + 1), dotProduct j (D b) = if b ≤ a then 1 else 0 :=
      fun a ↦ zmod2_exists_dotProduct_eq D hD (fun b ↦ if b ≤ a then 1 else 0)
    choose J hJ using hex
    have hJ_ne : ∀ a, J a ≠ 0 := fun a h0 ↦ by
      have ha := hJ a a; simp [h0, dotProduct] at ha
    have hJ_inj : Function.Injective J := fun a₁ a₂ ha ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h1 := hJ a₁ a₂; have h2 := hJ a₂ a₂
        rw [ha] at h1
        have hnot : ¬ (a₂ ≤ a₁) := not_le.mpr hlt
        simp only [hnot, ↓reduceIte] at h1
        simp only [le_refl, ↓reduceIte] at h2
        rw [h1] at h2; exact one_ne_zero h2.symm
      · have h1 := hJ a₁ a₁; have h2 := hJ a₂ a₁
        rw [← ha] at h2
        have hnot : ¬ (a₁ ≤ a₂) := not_le.mpr hlt
        simp only [hnot, ↓reduceIte] at h2
        simp only [le_refl, ↓reduceIte] at h1
        rw [h2] at h1; exact one_ne_zero h1.symm
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.of fun a b ↦
      sylvesterHadamard r ((qubitBasisZMod2Equiv r).symm (J a))
        ((qubitBasisZMod2Equiv r).symm (D b))
    have hM_entry : ∀ a b : Fin (k + 1), M a b = if b ≤ a then (-1 : ℤ) else 1 := fun a b ↦ by
      change sylvesterHadamard r ((qubitBasisZMod2Equiv r).symm (J a))
        ((qubitBasisZMod2Equiv r).symm (D b)) = _
      rw [prod_neg_one_eq_one_sub_two_dot]
      change 1 - 2 * (((dotProduct (qubitBasisZMod2Equiv r ((qubitBasisZMod2Equiv r).symm (J a)))
        (qubitBasisZMod2Equiv r ((qubitBasisZMod2Equiv r).symm (D b)))).val : ℕ) : ℤ) = _
      have he1 : (qubitBasisZMod2Equiv r) ((qubitBasisZMod2Equiv r).symm (J a)) = J a :=
        Equiv.apply_symm_apply _ _
      have he2 : (qubitBasisZMod2Equiv r) ((qubitBasisZMod2Equiv r).symm (D b)) = D b :=
        Equiv.apply_symm_apply _ _
      rw [he1, he2, hJ a b]
      split_ifs <;> decide
    let U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.of fun a b ↦
      if a = 0 then (1 - 2 * if b = 0 then (1 : ℤ) else 0)
      else if a = b then (-2 : ℤ) else 0
    have hMU : M.det = U.det := by
      refine Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ ↦ (1 : ℤ)) ?_ ?_
      · intro j
        rw [hM_entry 0 j]
        simp only [U, Matrix.of_apply, ↓reduceIte]
        by_cases hj : j = 0
        · simp [hj]
        · have hnot : ¬ j ≤ 0 := fun h ↦ hj (Fin.le_zero_iff.mp h)
          simp [hj, hnot]
      · intro i j
        rw [hM_entry i.succ j, hM_entry (Fin.castSucc i) j, one_mul]
        simp only [U, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte]
        by_cases hij : i.succ = j
        · have hn : ¬ j ≤ Fin.castSucc i := by
            subst hij; exact not_le.mpr (@Fin.castSucc_lt_succ k i)
          simp [hij, hn]
        · have hiff : j ≤ i.succ ↔ j ≤ Fin.castSucc i := by
            constructor
            · intro h; exact Fin.le_castSucc_iff.mpr (lt_of_le_of_ne h (Ne.symm hij))
            · intro h; exact h.trans (Fin.castSucc_le_succ i)
          simp only [hij, ↓reduceIte, zero_add]
          split_ifs with h1 h2 h2 <;> try rfl
          · exact absurd (hiff.mp h1) h2
          · exact absurd (hiff.mpr h2) h1
    have hU_tri : U.BlockTriangular id := by
      intro i j hij
      simp only [U, Matrix.of_apply]
      by_cases hi0 : i = 0
      · exfalso
        have hlt : j < 0 := hi0 ▸ hij
        exact (Fin.not_lt_zero j) hlt
      · have hne : i ≠ j := ne_of_gt hij
        simp [hi0, hne]
    have hU_det : U.det = - (-2 : ℤ) ^ k := by
      rw [Matrix.det_of_isUpperTriangular hU_tri, Fin.prod_univ_succ]
      have h0 : U 0 0 = -1 := by simp [U]
      have hs : ∀ i : Fin k, U i.succ i.succ = -2 := fun i ↦ by
        simp [U, Fin.succ_ne_zero]
      rw [h0, Finset.prod_congr rfl (fun i _ ↦ hs i)]
      simp [Finset.prod_const, Fintype.card_fin]
    refine ⟨J, hJ_ne, hJ_inj, ?_⟩
    change M.det.natAbs = 2 ^ k
    rw [hMU, hU_det, Int.natAbs_neg, Int.natAbs_pow]
    rfl

/-- **Lemma 1 (`lem_minor`, exact equality when complementary columns are `𝔽₂`-independent)**:
if the `2^r - 1 - N` nonzero vectors in `(Fin r → ZMod 2) \ {0}` omitted by a column encoding
`(eV, col)` of `P` are linearly independent over `ZMod 2`, then `P` admits `N` rows of
`(U A)_{mod 2}` generating `P.halfLattice` over `ℤ`, giving `V_U = 2^N * |det(M*)| = |det(Ω'')|`. -/
theorem exists_bordered_hadamard_minor_eq_of_compl_linearIndependent (P : PauliZCircuit n N)
    (hcompl : ∃ (eV : (Fin P.rowSpaceRank → ZMod 2) ≃ₗ[ZMod 2] P.rowSpace)
      (col : Fin N → (Fin P.rowSpaceRank → ZMod 2))
      (D : Fin (2 ^ P.rowSpaceRank - 1 - N) → (Fin P.rowSpaceRank → ZMod 2)),
      (∀ x j, (eV x).1 j = dotProduct x (col j)) ∧
      (∀ j, col j ≠ 0) ∧ Function.Injective col ∧
      (∀ b, D b ≠ 0) ∧ Function.Injective D ∧ (∀ b j, D b ≠ col j) ∧
      LinearIndependent (ZMod 2) D) :
    ∃ rows : Fin N → QubitBasis n,
      AddSubgroup.closure (Set.range fun i : Fin N ↦ P.subBinary rows i) = P.halfLattice ∧
      P.toCommCircuit.latticeVolume = 2 ^ N * (P.subBinary rows).det.natAbs ∧
      P.toCommCircuit.latticeVolume = (P.borderedHadamardSubmatrix rows).det.natAbs := by
  let r := P.rowSpaceRank
  let m := 2 ^ r - 1 - N
  by_cases hm0 : m = 0
  · exact P.exists_bordered_hadamard_minor_eq_of_compl_le_four (by
      change 2 ^ r - 1 - N = 0 at hm0
      change 2 ^ r - 5 ≤ N
      omega)
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    obtain ⟨rows₁, hdet₁, q₁, hq₁_odd, _, hbord₁⟩ := P.exists_bordered_hadamard_minor_dvd_odd_quot
    obtain ⟨eV, col, D, heV_eval, hcol_ne, hcol_inj, hD_ne, hD_inj, hD_disj, hD_li⟩ := hcompl
    obtain ⟨uRow₁, huRow₁_eval, huRow₁_ne, huRow₁_inj⟩ :=
      P.uRow_encoding_of_det_ne_zero eV rows₁ hdet₁
    have hN_le : N + 1 ≤ 2 ^ r := by
      have h1 := P.rotations_le_two_pow_rowSpaceRank_sub_one
      change N ≤ 2 ^ r - 1 at h1
      have h2 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      omega
    obtain ⟨J₁, hJ₁_ne, hJ₁_inj, hJ₁_disj⟩ :=
      compl_vectors_of_injective uRow₁ huRow₁_ne huRow₁_inj hN_le
    have hJac₁ := P.jacobi_of_encoding eV col heV_eval hcol_ne hcol_inj rows₁ uRow₁
      huRow₁_eval huRow₁_ne huRow₁_inj J₁ D hJ₁_ne hJ₁_inj hJ₁_disj hD_ne hD_inj hD_disj
    obtain ⟨J₂, hJ₂_ne, hJ₂_inj, hM₂_det⟩ := exists_min_hadamard_minor_of_linearIndependent D hD_li
    have hm_le : m + 1 ≤ 2 ^ r := by omega
    have hcard_eq : 2 ^ r - 1 - m = N := by omega
    obtain ⟨uRow₂', huRow₂'_ne, huRow₂'_inj, hJ₂_disj'⟩ :=
      compl_vectors_of_injective J₂ hJ₂_ne hJ₂_inj hm_le
    let uRow₂ : Fin N → (Fin r → ZMod 2) := fun i ↦ uRow₂' (finCongr hcard_eq.symm i)
    have huRow₂_ne : ∀ i, uRow₂ i ≠ 0 := fun i ↦ huRow₂'_ne _
    have huRow₂_inj : Function.Injective uRow₂ := fun i₁ i₂ h ↦
      (finCongr hcard_eq.symm).injective (huRow₂'_inj h)
    have hJ₂_disj : ∀ a i, J₂ a ≠ uRow₂ i := fun a i ↦
      (hJ₂_disj' (finCongr hcard_eq.symm i) a).symm
    obtain ⟨rows₂, hrows₂⟩ := P.exists_rows_of_rowSpace (fun i ↦ (eV (uRow₂ i)).2)
    have huRow₂_eval : ∀ i, P.subBinary rows₂ i = zmod2Lift (eV (uRow₂ i)).1 := hrows₂
    have hJac₂ := P.jacobi_of_encoding eV col heV_eval hcol_ne hcol_inj rows₂ uRow₂
      huRow₂_eval huRow₂_ne huRow₂_inj J₂ D hJ₂_ne hJ₂_inj hJ₂_disj hD_ne hD_inj hD_disj
    change (2 ^ r) ^ (2 ^ (r - 1)) * (Matrix.of fun a b ↦
      sylvesterHadamard r ((qubitBasisZMod2Equiv r).symm (J₁ a))
        ((qubitBasisZMod2Equiv r).symm (D b))).det.natAbs =
      (P.borderedHadamardSubmatrix rows₁).det.natAbs * (2 ^ r) ^ m at hJac₁
    change (2 ^ r) ^ (2 ^ (r - 1)) * (Matrix.of fun a b ↦
      sylvesterHadamard r ((qubitBasisZMod2Equiv r).symm (J₂ a))
        ((qubitBasisZMod2Equiv r).symm (D b))).det.natAbs =
      (P.borderedHadamardSubmatrix rows₂).det.natAbs * (2 ^ r) ^ m at hJac₂
    rw [hM₂_det] at hJac₂
    let M₁ : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun a b ↦
      sylvesterHadamard r ((qubitBasisZMod2Equiv r).symm (J₁ a))
        ((qubitBasisZMod2Equiv r).symm (D b))
    have hM₁_pm : ∀ a b, M₁ a b = 1 ∨ M₁ a b = -1 := fun a b ↦
      sylvesterHadamard_entry_eq_one_or_neg_one r _ _
    have hM₁_dvd_nat : 2 ^ (m - 1) ∣ M₁.det.natAbs :=
      Int.natCast_dvd.mp (by simpa using pmOne_two_pow_dvd_det hm_pos M₁ hM₁_pm)
    obtain ⟨t, ht⟩ := hM₁_dvd_nat
    have hbord₂_ne : (P.borderedHadamardSubmatrix rows₂).det ≠ 0 := by
      intro h0
      rw [h0, Int.natAbs_zero, zero_mul] at hJac₂
      have hpos : 0 < (2 ^ r) ^ (2 ^ (r - 1)) * 2 ^ (m - 1) := by positivity
      exact hpos.ne' hJac₂
    have hsub₂_ne : (P.subBinary rows₂).det ≠ 0 := by
      intro h0; apply hbord₂_ne; rw [P.borderedHadamardSubmatrix_det, h0, mul_zero]
    let L₂ : AddSubgroup (Fin N → ℤ) :=
      AddSubgroup.closure (Set.range fun i : Fin N ↦ P.subBinary rows₂ i)
    have hL₂_le : L₂ ≤ P.halfLattice := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact P.subBinary_row_mem_halfLattice rows₂ i
    have hL₂_idx := AddSubgroup.relIndex_mul_index hL₂_le
    rw [rowClosure_index_eq_natAbs_det (P.subBinary rows₂) hsub₂_ne] at hL₂_idx
    let m₂ := L₂.relIndex P.halfLattice
    have hbord₂_eq : (P.borderedHadamardSubmatrix rows₂).det.natAbs =
        P.toCommCircuit.latticeVolume * m₂ := by
      rw [P.borderedHadamardSubmatrix_abs_det, ← hL₂_idx,
        P.latticeVolume_eq_two_pow_mul_halfLatticeVolume, P.halfLatticeVolume_eq_index]
      change 2 ^ N * (m₂ * P.halfLattice.index) = 2 ^ N * P.halfLattice.index * m₂
      ring
    have hprod_eq : P.toCommCircuit.latticeVolume * q₁ * (2 ^ r) ^ m =
        P.toCommCircuit.latticeVolume * m₂ * (2 ^ r) ^ m * t := by
      calc P.toCommCircuit.latticeVolume * q₁ * (2 ^ r) ^ m
          = (P.borderedHadamardSubmatrix rows₁).det.natAbs * (2 ^ r) ^ m := by rw [hbord₁]
        _ = (2 ^ r) ^ (2 ^ (r - 1)) * M₁.det.natAbs := hJac₁.symm
        _ = (2 ^ r) ^ (2 ^ (r - 1)) * (2 ^ (m - 1) * t) := by rw [ht]
        _ = (2 ^ r) ^ (2 ^ (r - 1)) * 2 ^ (m - 1) * t := by ring
        _ = (P.borderedHadamardSubmatrix rows₂).det.natAbs * (2 ^ r) ^ m * t := by rw [hJac₂]
        _ = P.toCommCircuit.latticeVolume * m₂ * (2 ^ r) ^ m * t := by rw [hbord₂_eq]
    have hV_pos : 0 < P.toCommCircuit.latticeVolume := by
      rw [P.latticeVolume_eq_two_pow_mul_halfLatticeVolume]
      exact Nat.mul_pos (by positivity) P.halfLatticeVolume_pos
    have hpow_pos : 0 < (2 ^ r) ^ m := by positivity
    have hVm_pos : 0 < P.toCommCircuit.latticeVolume * (2 ^ r) ^ m := Nat.mul_pos hV_pos hpow_pos
    have hq₁_eq : q₁ = m₂ * t := by
      have h1 : P.toCommCircuit.latticeVolume * (2 ^ r) ^ m * q₁ =
          P.toCommCircuit.latticeVolume * (2 ^ r) ^ m * (m₂ * t) := by linarith
      exact Nat.eq_of_mul_eq_mul_left hVm_pos h1
    have hm₂_odd : Odd m₂ := by
      have hm_not_even : ¬ Even m₂ := fun hev ↦
        (Nat.not_even_iff_odd.mpr hq₁_odd) (by rw [hq₁_eq]; exact hev.mul_right t)
      exact Nat.not_even_iff_odd.mp hm_not_even
    have hm₂_dvd_pow : m₂ ∣ (2 ^ r) ^ (2 ^ (r - 1)) * 2 ^ (m - 1) := by
      refine ⟨P.toCommCircuit.latticeVolume * (2 ^ r) ^ m, ?_⟩
      calc (2 ^ r) ^ (2 ^ (r - 1)) * 2 ^ (m - 1)
          = (P.borderedHadamardSubmatrix rows₂).det.natAbs * (2 ^ r) ^ m := hJac₂
        _ = P.toCommCircuit.latticeVolume * m₂ * (2 ^ r) ^ m := by rw [hbord₂_eq]
        _ = m₂ * (P.toCommCircuit.latticeVolume * (2 ^ r) ^ m) := by ring
    have hpow_tot : ∃ K, (2 ^ r) ^ (2 ^ (r - 1)) * 2 ^ (m - 1) = 2 ^ K := by
      rw [← pow_mul, ← pow_add]
      exact ⟨r * 2 ^ (r - 1) + (m - 1), rfl⟩
    obtain ⟨K, hK⟩ := hpow_tot
    rw [hK] at hm₂_dvd_pow
    have hm₂_one : m₂ = 1 := by
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hm₂_dvd_pow with ⟨s, _, hs⟩
      cases s with
      | zero => exact hs
      | succ s' =>
        exfalso
        have hev : Even m₂ := by rw [hs, pow_succ']; exact even_two_mul _
        exact (Nat.not_even_iff_odd.mpr hm₂_odd) hev
    have htop : L₂.addSubgroupOf P.halfLattice = ⊤ := AddSubgroup.index_eq_one.mp hm₂_one
    have hspan : L₂ = P.halfLattice := by
      apply le_antisymm hL₂_le
      intro x hx
      have : ⟨x, hx⟩ ∈ L₂.addSubgroupOf P.halfLattice := by rw [htop]; trivial
      exact this
    obtain ⟨hV1, hV2⟩ := P.latticeVolume_eq_bordered_hadamard_minor_of_span rows₂ hspan
    exact ⟨rows₂, hspan, hV1, hV2⟩

end PauliZCircuit

end Papers.arxiv_2404_19727
