module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diyi Liu, Weijie Du, Lin Lin, James P.
   Vary, Chao Yang, "An Efficient Quantum Circuit for Block Encoding a Pairing Hamiltonian",
   arXiv:2402.11205 (v1), https://arxiv.org/abs/2402.11205. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11205.OCGateBlocks

/-!
# Sparse Block Encoding, Select Oracle, and $O_C$ Circuit Composition (`arXiv:2402.11205v1`)

This module formalizes Section 4 up to Theorem 4.2 (`circuit.tex:1-345`) of D. Liu, W. Du,
L. Lin, J. P. Vary, and C. Yang, *"An Efficient Quantum Circuit for Block Encoding a Pairing
Hamiltonian"* (`arXiv:2402.11205v1`) under standard Lean axioms:

1. **Theorem 4.1 (`circuit.tex:16-43`, Figure 4)**: `sparseAncillaEquiv`,
   `isExactQubitBlockEncoding_succ_iff`, `theorem_Usparse`, and `bitswap_target_bits`.
2. **Select Oracle (`circuit.tex:163-182`, Eqs. (15)–(16))**: `basisProj`, `ketTensor`,
   `selectOracle`, `controlledTermOp`, pairwise commutativity `controlledTermOp_comm`, product
   identities `controlledTermOp_list_prod_perm` / `controlledTermOp_prod_eq_selectOracle`, and
   superposition actions `controlledTermOp_prod_mulVec_superposition` /
   `controlledTermOp_prod_mulVec_diffusion`.
3. **Two-Term Worked Calculation (`circuit.tex:272-310`, Eqs. (17)–(21))**: `diffusionSel`,
   intermediate evolution steps of Eqs. (17) and (20), order-independence `twoTerm_order_indep`,
   inner-product formulas `twoTerm_inner_both_valid` and `twoTerm_inner_second_invalid`, and
   counterexample `uBlockOffDiagLiteral_corrupts_twoTerm`.
4. **Theorem 4.2 (`circuit.tex:311-345`, Figure 5)**: `theorem_Ublock`, counterexample
   `literal_left_pauliX_fails_theorem_Ublock`, gate-level `ocGateCircuit_mulVec_zero`,
   `uBlock_list_prod_perm_mulVec_true_false`, and
   `diffusionSel_mul_ocGateCircuit_mul_diffusionSel_entry`.
-/

public section

open scoped Matrix Kronecker Matrix.Norms.L2Operator
open QuantumInformation

namespace Papers.arxiv_2402_11205

/-! ### 1. Theorem 4.1: General $s$-Sparse Block Encoding and Bit-Swap Target (`circuit.tex`) -/

/-- Register equivalence flattening `Bool × ((Fin m → Bool) × (Fin n → Bool))` to the
`((m + 1) + n)`-qubit layout `((Fin (m + 1) → Bool) × (Fin n → Bool))` via `Fin.cons`. -/
def sparseAncillaEquiv (m n : ℕ) :
    (Bool × ((Fin m → Bool) × (Fin n → Bool))) ≃ ((Fin (m + 1) → Bool) × (Fin n → Bool)) :=
  (Equiv.prodAssoc Bool (Fin m → Bool) (Fin n → Bool)).symm.trans
    (Equiv.prodCongr (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Bool)) (Equiv.refl (Fin n → Bool)))

@[simp]
lemma sparseAncillaEquiv_apply (m n : ℕ) (b : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    sparseAncillaEquiv m n (b, (ℓ, j)) = (Fin.cons b ℓ, j) := by rfl

@[simp]
lemma sparseAncillaEquiv_symm_zero (m n : ℕ) (j : Fin n → Bool) :
    (sparseAncillaEquiv m n).symm (fun _ : Fin (m + 1) ↦ false, j) =
      (false, (fun _ : Fin m ↦ false, j)) := by rfl

/-- Bridging `IsExactBlockEncoding` on `(false, 0^m)` to `IsExactQubitBlockEncoding (m + 1) n`. -/
theorem isExactQubitBlockEncoding_succ_iff (m n : ℕ) (α : ℝ)
    (U : Matrix (Bool × ((Fin m → Bool) × (Fin n → Bool)))
      (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ)
    (B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    IsExactQubitBlockEncoding (m + 1) n α
        (U.reindex (sparseAncillaEquiv m n) (sparseAncillaEquiv m n)) B ↔
      IsExactBlockEncoding (false, fun _ : Fin m ↦ false) α
        (U.reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) B := by
  rw [isExactQubitBlockEncoding_iff, isExactBlockEncoding_iff,
    reindex_mem_unitaryGroup_iff, reindex_mem_unitaryGroup_iff]
  have hblk : topLeftBlock (fun _ : Fin (m + 1) ↦ false)
      (U.reindex (sparseAncillaEquiv m n) (sparseAncillaEquiv m n)) =
      topLeftBlock (false, fun _ : Fin m ↦ false)
        (U.reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) := by
    ext i j; simp only [topLeftBlock_apply, Matrix.reindex_apply]; rfl
  rw [hblk]

/-- **Theorem 4.1 (`\label{thm:Usparse}`, `circuit.tex:16-43`, Figure 4)**:
Composite sparse block-encoding factorization $U_A = (I_2 \otimes D_s \otimes I_N)
(I_2 \otimes O_c) O_A (I_2 \otimes D_s \otimes I_N)$ encoding $A / 2^m$ at scale $1$ and $A$ at
scale $2^m$ with $m + 1$ ancilla qubits. -/
theorem theorem_Usparse (m n : ℕ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (c : (Fin n → Bool) → (Fin m → Bool) → (Fin n → Bool))
    (hc : ∀ i j, A i j ≠ 0 → ∃! ℓ : Fin m → Bool, c j ℓ = i)
    (O_c : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (O_A : Matrix (Bool × ((Fin m → Bool) × (Fin n → Bool)))
      (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ)
    (hOc_unitary : O_c ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (hOA_unitary :
      O_A ∈ Matrix.unitaryGroup (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ)
    (hOc : ∀ ℓ j, O_c *ᵥ Pi.single (ℓ, j) 1 = Pi.single (ℓ, c j ℓ) 1)
    (hOA : ∀ ℓ j, O_A *ᵥ Pi.single (false, (ℓ, j)) 1 =
      A (c j ℓ) j • Pi.single (false, (ℓ, j)) 1 +
        (Real.sqrt (1 - ‖A (c j ℓ) j‖ ^ 2) : ℂ) • Pi.single (true, (ℓ, j)) 1) :
    let U_A :=
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ
          (diffusionOp m ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))) *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ O_c) * O_A *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ
          (diffusionOp m ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)))
    U_A ∈ Matrix.unitaryGroup (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ ∧
      IsExactBlockEncoding (false, fun _ : Fin m ↦ false) 1
        (U_A.reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)
        (((2 ^ m : ℝ)⁻¹ : ℂ) • A) ∧
      IsExactBlockEncoding (false, fun _ : Fin m ↦ false) (2 ^ m : ℝ)
        (U_A.reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) A ∧
      IsExactQubitBlockEncoding (m + 1) n 1
        (U_A.reindex (sparseAncillaEquiv m n) (sparseAncillaEquiv m n))
        (((2 ^ m : ℝ)⁻¹ : ℂ) • A) ∧
      IsExactQubitBlockEncoding (m + 1) n (2 ^ m : ℝ)
        (U_A.reindex (sparseAncillaEquiv m n) (sparseAncillaEquiv m n)) A := by
  dsimp only
  rw [← sparseBlockEncoding_def m n O_c O_A]
  have hsp := isExactBlockEncoding_sparse m n c hc hOc_unitary hOA_unitary hOc hOA
  exact ⟨sparseBlockEncoding_mem_unitaryGroup m n hOc_unitary hOA_unitary, hsp.2, hsp.1,
    (isExactQubitBlockEncoding_succ_iff m n 1 _ _).mpr hsp.2,
    (isExactQubitBlockEncoding_succ_iff m n (2 ^ m : ℝ) _ _).mpr hsp.1⟩

/-- Target bit-swap occupations (`\label{eq:bitswap}`, `circuit.tex:118-124`). -/
theorem bitswap_target_bits {n : ℕ} (p q : Fin n) (j : Fin n → Bool) (h : pqCond p q j) :
    (j ∘ Equiv.swap p q) p = true ∧ (p ≠ q → (j ∘ Equiv.swap p q) q = false) := by
  by_cases hpq : p = q
  · subst hpq; rw [pqCond_self] at h
    exact ⟨by simp [h], fun hne ↦ absurd rfl hne⟩
  · rw [pqCond_of_ne hpq] at h
    exact ⟨by simp [Equiv.swap_apply_left, h.1], fun _ ↦ by simp [Equiv.swap_apply_right, h.2]⟩

/-! ### 2. Select Oracle and Controlled-Term Decomposition (`circuit.tex:163-182`) -/

/-- Rank-one computational-basis projector $|\ell\rangle\langle\ell|$ on `α`. -/
def basisProj {α : Type*} [DecidableEq α] (a : α) : Matrix α α ℂ :=
  Matrix.of fun x y ↦ if x = a ∧ y = a then 1 else 0

lemma basisProj_def {α : Type*} [DecidableEq α] (a : α) :
    basisProj a = Matrix.of fun x y ↦ if x = a ∧ y = a then 1 else 0 := by rfl

@[simp]
lemma basisProj_apply {α : Type*} [DecidableEq α] (a x y : α) :
    basisProj a x y = if x = a ∧ y = a then 1 else 0 := by rfl

/-- Tensor product $|u\rangle \otimes |v\rangle$ of state vectors on a product register. -/
def ketTensor {α β : Type*} (u : α → ℂ) (v : β → ℂ) : α × β → ℂ :=
  fun p ↦ u p.1 * v p.2

lemma ketTensor_def {α β : Type*} (u : α → ℂ) (v : β → ℂ) :
    ketTensor u v = fun p ↦ u p.1 * v p.2 := by rfl

@[simp]
lemma ketTensor_apply {α β : Type*} (u : α → ℂ) (v : β → ℂ) (a : α) (b : β) :
    ketTensor u v (a, b) = u a * v b := by rfl

@[simp]
lemma ketTensor_single_single {α β : Type*} [DecidableEq α] [DecidableEq β] (a : α) (b : β) :
    ketTensor (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ)) = Pi.single (a, b) 1 := by
  ext ⟨x, y⟩
  by_cases hx : x = a <;> by_cases hy : y = b <;> simp [hx, hy, Prod.ext_iff]

/-- Select oracle $\mathrm{select}(\mathcal{H}) = \sum_{\ell} |\ell\rangle\langle\ell| \otimes
\mathcal{H}_\ell$ (`circuit.tex:164-166`). -/
def selectOracle (m n : ℕ)
    (H : (Fin m → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ :=
  ∑ ℓ : Fin m → Bool, basisProj ℓ ⊗ₖ H ℓ

lemma selectOracle_def (m n : ℕ)
    (H : (Fin m → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    selectOracle m n H = ∑ ℓ : Fin m → Bool, basisProj ℓ ⊗ₖ H ℓ := by rfl

@[simp]
lemma selectOracle_apply (m n : ℕ)
    (H : (Fin m → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (ℓ₁ ℓ₂ : Fin m → Bool) (i j : Fin n → Bool) :
    selectOracle m n H (ℓ₁, i) (ℓ₂, j) = if ℓ₁ = ℓ₂ then H ℓ₁ i j else 0 := by
  simp only [selectOracle, Matrix.sum_apply, Matrix.kronecker_apply, basisProj_apply]
  rw [Finset.sum_eq_single ℓ₁ (fun ℓ _ hne ↦ by simp [hne.symm]) (by simp)]
  by_cases h : ℓ₁ = ℓ₂
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Controlled single-term operator $S_\ell = |\ell\rangle\langle\ell| \otimes \mathcal{H}_\ell +
(I - |\ell\rangle\langle\ell|) \otimes I$ (`\label{eq:controlU}`, `circuit.tex:172-175`). -/
def controlledTermOp (m n : ℕ) (ℓ : Fin m → Bool)
    (H_ℓ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ :=
  basisProj ℓ ⊗ₖ H_ℓ +
    (1 - basisProj ℓ) ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)

lemma controlledTermOp_def (m n : ℕ) (ℓ : Fin m → Bool)
    (H_ℓ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    controlledTermOp m n ℓ H_ℓ =
      basisProj ℓ ⊗ₖ H_ℓ +
        (1 - basisProj ℓ) ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by rfl

@[simp]
lemma controlledTermOp_apply (m n : ℕ) (ℓ : Fin m → Bool)
    (H_ℓ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (ℓ₁ ℓ₂ : Fin m → Bool) (i j : Fin n → Bool) :
    controlledTermOp m n ℓ H_ℓ (ℓ₁, i) (ℓ₂, j) =
      if ℓ₁ = ℓ₂ then
        if ℓ₁ = ℓ then H_ℓ i j else (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) i j
      else 0 := by
  simp only [controlledTermOp, Matrix.add_apply, Matrix.kronecker_apply, Matrix.sub_apply,
    Matrix.one_apply, basisProj_apply]
  by_cases h1 : ℓ₁ = ℓ <;> by_cases h2 : ℓ₂ = ℓ <;> by_cases h12 : ℓ₁ = ℓ₂ <;> simp_all

private def blockDiagSelect (m n : ℕ)
    (F : (Fin m → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ :=
  Matrix.of fun (ℓ₁, i) (ℓ₂, j) ↦ if ℓ₁ = ℓ₂ then F ℓ₁ i j else 0

private lemma blockDiagSelect_one (m n : ℕ) : blockDiagSelect m n (fun _ ↦ 1) = 1 := by
  ext ⟨ℓ₁, i⟩ ⟨ℓ₂, j⟩
  by_cases h : ℓ₁ = ℓ₂ <;> simp [blockDiagSelect, h, Matrix.one_apply, Prod.ext_iff]

private lemma blockDiagSelect_mul (m n : ℕ)
    (F G : (Fin m → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    blockDiagSelect m n F * blockDiagSelect m n G =
      blockDiagSelect m n (fun ℓ ↦ F ℓ * G ℓ) := by
  ext ⟨ℓ₁, i⟩ ⟨ℓ₂, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [blockDiagSelect, Matrix.of_apply]
  rw [Finset.sum_eq_single ℓ₁ (fun ℓ _ hne ↦ by simp [hne.symm]) (by simp)]
  by_cases h12 : ℓ₁ = ℓ₂
  · subst h12; simp [Matrix.mul_apply]
  · simp [h12]

private lemma blockDiagSelect_mulVec_ketTensor (m n : ℕ)
    (F : (Fin m → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (ℓ : Fin m → Bool) (v : (Fin n → Bool) → ℂ) :
    blockDiagSelect m n F *ᵥ ketTensor (Pi.single ℓ 1) v =
      ketTensor (Pi.single ℓ 1) (F ℓ *ᵥ v) := by
  ext ⟨ℓ', i⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [blockDiagSelect, Matrix.of_apply, ketTensor_apply, Pi.single_apply]
  by_cases hℓ : ℓ' = ℓ
  · subst hℓ
    rw [Finset.sum_eq_single ℓ' (fun x _ hx ↦ by simp [hx.symm]) (by simp)]
    simp [Matrix.mulVec, dotProduct]
  · simp [hℓ]

private lemma selectOracle_eq_blockDiagSelect (m n : ℕ)
    (H : (Fin m → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    selectOracle m n H = blockDiagSelect m n H := by
  ext ⟨ℓ₁, i⟩ ⟨ℓ₂, j⟩; simp [blockDiagSelect]

private lemma controlledTermOp_eq_blockDiagSelect (m n : ℕ) (ℓ₀ : Fin m → Bool)
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    controlledTermOp m n ℓ₀ M =
      blockDiagSelect m n (fun ℓ ↦ if ℓ = ℓ₀ then M else 1) := by
  ext ⟨ℓ₁, i⟩ ⟨ℓ₂, j⟩
  by_cases h : ℓ₁ = ℓ₀ <;> simp [blockDiagSelect, h]

/-- Pairwise commutativity of `controlledTermOp` across distinct selection indices `ℓ₁ ≠ ℓ₂`. -/
theorem controlledTermOp_comm (m n : ℕ) {ℓ₁ ℓ₂ : Fin m → Bool} (hℓ : ℓ₁ ≠ ℓ₂)
    (M₁ M₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    controlledTermOp m n ℓ₁ M₁ * controlledTermOp m n ℓ₂ M₂ =
      controlledTermOp m n ℓ₂ M₂ * controlledTermOp m n ℓ₁ M₁ := by
  rw [controlledTermOp_eq_blockDiagSelect, controlledTermOp_eq_blockDiagSelect,
    blockDiagSelect_mul, blockDiagSelect_mul]
  congr 1; ext ℓ i j
  by_cases h1 : ℓ = ℓ₁
  · subst h1; simp [hℓ]
  · by_cases h2 : ℓ = ℓ₂
    · subst h2; simp [hℓ.symm]
    · simp [h1, h2]

private lemma controlledTermOp_list_prod_eq_blockDiagSelect (m n : ℕ)
    (H : (Fin m → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ∀ {l : List (Fin m → Bool)}, l.Nodup →
      (l.map fun ℓ ↦ controlledTermOp m n ℓ (H ℓ)).prod =
        blockDiagSelect m n (fun ℓ ↦ if ℓ ∈ l then H ℓ else 1)
  | [], _ => by simp [blockDiagSelect_one]
  | ℓ₀ :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons,
      controlledTermOp_list_prod_eq_blockDiagSelect m n H hnd.2,
      controlledTermOp_eq_blockDiagSelect, blockDiagSelect_mul]
    congr 1; ext ℓ i j
    by_cases h0 : ℓ = ℓ₀
    · subst h0; simp [hnd.1]
    · simp [h0]

/-- Permutation invariance of products of `controlledTermOp` over nodup selection lists. -/
theorem controlledTermOp_list_prod_perm (m n : ℕ)
    (H : (Fin m → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    {l₁ l₂ : List (Fin m → Bool)} (hnd : l₁.Nodup) (hperm : l₁.Perm l₂) :
    (l₁.map fun ℓ ↦ controlledTermOp m n ℓ (H ℓ)).prod =
      (l₂.map fun ℓ ↦ controlledTermOp m n ℓ (H ℓ)).prod := by
  rw [controlledTermOp_list_prod_eq_blockDiagSelect m n H hnd,
    controlledTermOp_list_prod_eq_blockDiagSelect m n H (hperm.nodup_iff.mp hnd)]
  congr 1; ext ℓ i j; simp only [hperm.mem_iff]

/-- Any complete duplicate-free enumeration of `(Fin m → Bool)` multiplies `controlledTermOp` to
`selectOracle m n H`. -/
theorem controlledTermOp_list_prod_eq_selectOracle (m n : ℕ)
    (H : (Fin m → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    {l : List (Fin m → Bool)} (hnd : l.Nodup) (hfull : ∀ ℓ : Fin m → Bool, ℓ ∈ l) :
    (l.map fun ℓ ↦ controlledTermOp m n ℓ (H ℓ)).prod = selectOracle m n H := by
  rw [controlledTermOp_list_prod_eq_blockDiagSelect m n H hnd, selectOracle_eq_blockDiagSelect]
  congr 1; ext ℓ i j; simp [hfull ℓ]

private lemma natToBits_list_nodup {m L : ℕ} (hL : L ≤ 2 ^ m) :
    (List.ofFn fun k : Fin L ↦ natToBits m k.1).Nodup := by
  rw [List.nodup_ofFn]
  intro k₁ k₂ heq; dsimp only at heq
  exact Fin.ext (by
    rw [← bitsToNat_natToBits (lt_of_lt_of_le k₁.2 hL),
      ← bitsToNat_natToBits (lt_of_lt_of_le k₂.2 hL), heq])

/-- Product decomposition of `selectOracle` (`circuit.tex:171-175`): both $S_{2^m - 1} \cdots S_0$
and $S_0 \cdots S_{2^m - 1}$ equal $\mathrm{select}(\mathcal{H})$. -/
theorem controlledTermOp_prod_eq_selectOracle (m n : ℕ)
    (H : (Fin m → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (List.ofFn fun k : Fin (2 ^ m) ↦
        controlledTermOp m n (natToBits m k.1) (H (natToBits m k.1))).reverse.prod =
      selectOracle m n H ∧
    (List.ofFn fun k : Fin (2 ^ m) ↦
        controlledTermOp m n (natToBits m k.1) (H (natToBits m k.1))).prod =
      selectOracle m n H := by
  let l : List (Fin m → Bool) := List.ofFn fun k : Fin (2 ^ m) ↦ natToBits m k.1
  have hnd : l.Nodup := natToBits_list_nodup le_rfl
  have hfull : ∀ ℓ : Fin m → Bool, ℓ ∈ l := fun ℓ ↦
    List.mem_ofFn.mpr ⟨⟨bitsToNat ℓ, bitsToNat_lt ℓ⟩, natToBits_bitsToNat ℓ⟩
  have hmap : (List.ofFn fun k : Fin (2 ^ m) ↦
      controlledTermOp m n (natToBits m k.1) (H (natToBits m k.1))) =
      l.map fun ℓ ↦ controlledTermOp m n ℓ (H ℓ) := by
    simp [l, List.map_ofFn, Function.comp_def]
  rw [hmap, ← List.map_reverse]
  exact ⟨controlledTermOp_list_prod_eq_selectOracle m n H (List.nodup_reverse.mpr hnd)
    (fun ℓ ↦ List.mem_reverse.mpr (hfull ℓ)),
    controlledTermOp_list_prod_eq_selectOracle m n H hnd hfull⟩

/-- Partial $L$-term product ($L \le 2^m$) on an $L$-term superposition (`circuit.tex:179-180`). -/
theorem controlledTermOp_prod_mulVec_superposition {L : ℕ} (m n : ℕ) (hL : L ≤ 2 ^ m)
    (H : Fin L → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (j : Fin n → Bool) :
    (List.ofFn fun k : Fin L ↦
        controlledTermOp m n (natToBits m k.1) (H k)).reverse.prod *ᵥ
      (((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹ •
        ∑ k : Fin L, ketTensor (Pi.single (natToBits m k.1) 1) (Pi.single j 1)) =
      ((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹ •
        ∑ k : Fin L, ketTensor (Pi.single (natToBits m k.1) 1) (H k *ᵥ Pi.single j 1) := by
  let Hpad : (Fin m → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    fun ℓ ↦ if h : bitsToNat ℓ < L then H ⟨bitsToNat ℓ, h⟩ else 1
  let l : List (Fin m → Bool) := (List.ofFn fun k : Fin L ↦ natToBits m k.1).reverse
  have hnd : l.Nodup := List.nodup_reverse.mpr (natToBits_list_nodup hL)
  have hlist : (List.ofFn fun k : Fin L ↦ controlledTermOp m n (natToBits m k.1) (H k)).reverse =
      l.map fun ℓ ↦ controlledTermOp m n ℓ (Hpad ℓ) := by
    dsimp only [l]
    rw [List.map_reverse, List.map_ofFn]
    congr 2; funext k; dsimp only [Function.comp_apply, Hpad]
    have hk : bitsToNat (natToBits m k.1) = k.1 := bitsToNat_natToBits (lt_of_lt_of_le k.2 hL)
    simp [hk]
  rw [hlist, controlledTermOp_list_prod_eq_blockDiagSelect m n Hpad hnd, Matrix.mulVec_smul,
    Matrix.mulVec_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [blockDiagSelect_mulVec_ketTensor]
  have hmem : natToBits m k.1 ∈ l := List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩)
  have hk : bitsToNat (natToBits m k.1) = k.1 := bitsToNat_natToBits (lt_of_lt_of_le k.2 hL)
  simp [hmem, Hpad, hk]

private lemma diffusionOp_col_zero (m : ℕ) (ℓ : Fin m → Bool) :
    diffusionOp m ℓ (fun _ ↦ false) = ((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹ := by
  have h := congrFun (diffusionOp_mulVec_zero m) ℓ
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, Finset.sum_apply,
    Finset.sum_eq_single ℓ (fun x _ hx ↦ by simp [hx.symm]) (by simp)] at h
  simpa using h

/-- Diffusion superposition identity (`circuit.tex:178-181`, $L = 2^m$): applying
$S_{2^m - 1} \cdots S_0$ to $(D_s \otimes I)|0^m, j\rangle$ prepares
$\frac{1}{2^{m/2}} \sum_\ell |\ell\rangle \otimes \mathcal{H}_\ell |j\rangle$. -/
theorem controlledTermOp_prod_mulVec_diffusion (m n : ℕ)
    (H : (Fin m → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (j : Fin n → Bool) :
    (List.ofFn fun k : Fin (2 ^ m) ↦
        controlledTermOp m n (natToBits m k.1) (H (natToBits m k.1))).reverse.prod *ᵥ
      ((diffusionOp m ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ
        Pi.single (fun _ : Fin m ↦ false, j) 1) =
      ((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹ •
        ∑ ℓ : Fin m → Bool, ketTensor (Pi.single ℓ 1) (H ℓ *ᵥ Pi.single j 1) := by
  have hdiff : (diffusionOp m ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ
      Pi.single (fun _ : Fin m ↦ false, j) 1 =
      ((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹ •
        ∑ ℓ : Fin m → Bool, ketTensor (Pi.single ℓ 1) (Pi.single j 1) := by
    ext ⟨ℓ, i⟩
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.kronecker_apply, diffusionOp_col_zero,
      Matrix.one_apply, Pi.smul_apply, Finset.sum_apply,
      Finset.sum_eq_single ℓ (fun x _ hx ↦ by simp [hx.symm]) (by simp)]
    by_cases hij : i = j <;> simp [hij]
  rw [hdiff, (controlledTermOp_prod_eq_selectOracle m n H).1, selectOracle_eq_blockDiagSelect,
    Matrix.mulVec_smul, Matrix.mulVec_sum]
  congr 1
  exact Finset.sum_congr rfl fun ℓ _ ↦ blockDiagSelect_mulVec_ketTensor m n H ℓ (Pi.single j 1)

/-! ### 3. Two-Term Worked Calculation (`circuit.tex:272-310`, Eqs. (17)–(21)) -/

/-- Selection-register diffusion layer $I_2 \otimes I_2 \otimes D_s \otimes I_{2^n}$ on
`OCReg m n`. -/
noncomputable def diffusionSel (m n : ℕ) : Matrix (OCReg m n) (OCReg m n) ℂ :=
  (1 : Matrix Bool Bool ℂ) ⊗ₖ
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ
      (diffusionOp m ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)))

lemma diffusionSel_def (m n : ℕ) :
    diffusionSel m n =
      (1 : Matrix Bool Bool ℂ) ⊗ₖ
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ
          (diffusionOp m ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))) := by rfl

theorem diffusionSel_isHermitian (m n : ℕ) : (diffusionSel m n).IsHermitian := by
  rw [Matrix.IsHermitian, diffusionSel, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_one, (diffusionOp_isHermitian m).eq]

theorem diffusionSel_mem_unitaryGroup (m n : ℕ) :
    diffusionSel m n ∈ Matrix.unitaryGroup (OCReg m n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (diffusionSel_isHermitian m n).eq,
    diffusionSel, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, diffusionOp_mul_self]
  ext ⟨v₁, a₁, ℓ₁, j₁⟩ ⟨v₂, a₂, ℓ₂, j₂⟩
  by_cases hv : v₁ = v₂ <;> by_cases ha : a₁ = a₂ <;> by_cases hℓ : ℓ₁ = ℓ₂ <;>
    by_cases hj : j₁ = j₂ <;> simp [hv, ha, hℓ, hj, Matrix.one_apply, Prod.ext_iff]

theorem diffusionSel_mulVec_zero (m n : ℕ) (v a : Bool) (j : Fin n → Bool) :
    diffusionSel m n *ᵥ Pi.single (v, a, fun _ : Fin m ↦ false, j) 1 =
      ((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹ •
        ∑ ℓ : Fin m → Bool, Pi.single (v, a, ℓ, j) 1 := by
  ext ⟨v', a', ℓ', j'⟩
  rw [Matrix.mulVec_single_one, Matrix.col_apply, diffusionSel, Matrix.kronecker_apply,
    Matrix.kronecker_apply, Matrix.kronecker_apply, diffusionOp_col_zero, Matrix.one_apply,
    Matrix.one_apply, Matrix.one_apply, Pi.smul_apply, Finset.sum_apply,
    Finset.sum_eq_single ℓ' (fun x _ hx ↦ by simp [Prod.ext_iff, hx.symm]) (by simp)]
  by_cases hv : v' = v <;> by_cases ha : a' = a <;> by_cases hj : j' = j <;>
    simp [hv, ha, hj, Prod.ext_iff]

private lemma hermitian_sandwich_entry {α : Type*} [Fintype α] [DecidableEq α]
    {D : Matrix α α ℂ} (hD : D.IsHermitian) (M : Matrix α α ℂ) (x y : α) :
    (D * M * D) x y = star (D *ᵥ Pi.single x 1) ⬝ᵥ (M *ᵥ (D *ᵥ Pi.single y 1)) := by
  have hbra : star (D *ᵥ Pi.single x 1) = D x := by
    ext z
    rw [Pi.star_apply, Matrix.mulVec_single_one, Matrix.col_apply, ← Matrix.conjTranspose_apply,
      hD.eq]
  rw [hbra, Matrix.mul_assoc, ← Matrix.col_apply (D * (M * D)) y, ← Matrix.mulVec_single_one,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rfl

private lemma fin_one_bool_eq (ℓ : Fin 1 → Bool) : ℓ = ![false] ∨ ℓ = ![true] := by
  cases h : ℓ 0
  · left; ext i; rw [Fin.fin_one_eq_zero i]; simpa using h
  · right; ext i; rw [Fin.fin_one_eq_zero i]; simpa using h

private lemma fin_one_false_ne_true : (![false] : Fin 1 → Bool) ≠ ![true] := by
  intro h; have h0 := congrFun h 0; simp at h0

private lemma fin_one_zero_eq : (fun _ : Fin 1 ↦ false) = ![false] := by
  ext i; rw [Fin.fin_one_eq_zero i]; rfl

private lemma sum_fin_one_bool {M : Type*} [AddCommMonoid M] (f : (Fin 1 → Bool) → M) :
    (∑ ℓ : Fin 1 → Bool, f ℓ) = f ![false] + f ![true] := by
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {![false], ![true]} := by
    ext ℓ; simp [fin_one_bool_eq ℓ]
  rw [huniv, Finset.sum_pair fin_one_false_ne_true]

private lemma natToBits_one_one : natToBits 1 1 = ![true] := by
  ext i; rw [Fin.fin_one_eq_zero i, natToBits_apply]; rfl

/-- Step 1 of Eq. (17) (`\label{equ:hsum}`, `circuit.tex:276-277`). -/
theorem twoTerm_step1_diffusion (n : ℕ) (j : Fin n → Bool) :
    diffusionSel 1 n *ᵥ Pi.single (false, false, ![false], j) 1 =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • Pi.single (false, false, ![false], j) 1 +
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • Pi.single (false, false, ![true], j) 1 := by
  rw [← fin_one_zero_eq, diffusionSel_mulVec_zero, sum_fin_one_bool, smul_add, fin_one_zero_eq]
  norm_num

/-- Step 2 of Eqs. (17) and (20) (`circuit.tex:278-279, 299`). -/
theorem twoTerm_step2_pauliX (n : ℕ) (j : Fin n → Bool) :
    pauliXVal 1 n *ᵥ (diffusionSel 1 n *ᵥ Pi.single (false, false, ![false], j) 1) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • Pi.single (true, false, ![false], j) 1 +
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • Pi.single (true, false, ![true], j) 1 := by
  rw [twoTerm_step1_diffusion, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    pauliXVal_mulVec_single, pauliXVal_mulVec_single]
  rfl

/-- Step 3 of Eqs. (17) and (20) (`circuit.tex:280, 300`). -/
theorem twoTerm_step3_uBlock0 (n : ℕ) (p₀ q₀ : Fin n) (j : Fin n → Bool)
    (hpq₀ : pqCond p₀ q₀ j) :
    uBlock 1 n ![false] p₀ q₀ *ᵥ
        (pauliXVal 1 n *ᵥ (diffusionSel 1 n *ᵥ Pi.single (false, false, ![false], j) 1)) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
          Pi.single (false, false, ![false], j ∘ Equiv.swap p₀ q₀) 1 +
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • Pi.single (true, false, ![true], j) 1 := by
  rw [twoTerm_step2_pauliX, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    uBlock_mulVec_true_false, uBlock_mulVec_ne_false 1 n fin_one_false_ne_true.symm]
  simp [hpq₀]

/-- Step 4 of Eq. (17) (`\label{equ:hsum}`, `circuit.tex:281`). -/
theorem twoTerm_step4_both_valid (n : ℕ) (p₀ q₀ p₁ q₁ : Fin n) (j : Fin n → Bool)
    (hpq₀ : pqCond p₀ q₀ j) (hpq₁ : pqCond p₁ q₁ j) :
    uBlock 1 n ![true] p₁ q₁ *ᵥ (uBlock 1 n ![false] p₀ q₀ *ᵥ
        (pauliXVal 1 n *ᵥ (diffusionSel 1 n *ᵥ Pi.single (false, false, ![false], j) 1))) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
          Pi.single (false, false, ![false], j ∘ Equiv.swap p₀ q₀) 1 +
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
          Pi.single (false, false, ![true], j ∘ Equiv.swap p₁ q₁) 1 := by
  rw [twoTerm_step3_uBlock0 n p₀ q₀ j hpq₀, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, uBlock_mulVec_ne_false 1 n fin_one_false_ne_true, uBlock_mulVec_true_false]
  simp [hpq₁]

/-- Order-independence of $U_0$ and $U_1$ (`circuit.tex:291`). -/
theorem twoTerm_order_indep (n : ℕ) (p₀ q₀ p₁ q₁ : Fin n) (j : Fin n → Bool) :
    (∀ ℓ : Fin 1 → Bool,
      uBlock 1 n ![true] p₁ q₁ *ᵥ
          (uBlock 1 n ![false] p₀ q₀ *ᵥ Pi.single (true, false, ℓ, j) 1) =
        uBlock 1 n ![false] p₀ q₀ *ᵥ
          (uBlock 1 n ![true] p₁ q₁ *ᵥ Pi.single (true, false, ℓ, j) 1)) ∧
    uBlock 1 n ![true] p₁ q₁ *ᵥ (uBlock 1 n ![false] p₀ q₀ *ᵥ
        (pauliXVal 1 n *ᵥ (diffusionSel 1 n *ᵥ Pi.single (false, false, ![false], j) 1))) =
      uBlock 1 n ![false] p₀ q₀ *ᵥ (uBlock 1 n ![true] p₁ q₁ *ᵥ
        (pauliXVal 1 n *ᵥ (diffusionSel 1 n *ᵥ Pi.single (false, false, ![false], j) 1))) := by
  have hket : ∀ ℓ : Fin 1 → Bool,
      uBlock 1 n ![true] p₁ q₁ *ᵥ
          (uBlock 1 n ![false] p₀ q₀ *ᵥ Pi.single (true, false, ℓ, j) 1) =
        uBlock 1 n ![false] p₀ q₀ *ᵥ
          (uBlock 1 n ![true] p₁ q₁ *ᵥ Pi.single (true, false, ℓ, j) 1) := by
    intro ℓ; rcases fin_one_bool_eq ℓ with rfl | rfl
    · rw [uBlock_mulVec_ne_false 1 n fin_one_false_ne_true, uBlock_mulVec_true_false]
      split_ifs <;> exact uBlock_mulVec_ne_false 1 n fin_one_false_ne_true _ _ _ _
    · rw [uBlock_mulVec_ne_false 1 n fin_one_false_ne_true.symm, uBlock_mulVec_true_false]
      split_ifs <;> exact (uBlock_mulVec_ne_false 1 n fin_one_false_ne_true.symm _ _ _ _).symm
  refine ⟨hket, ?_⟩
  rw [twoTerm_step2_pauliX]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hket]

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma star_diffusionSel_one_dotProduct_single (n : ℕ) (i : Fin n → Bool)
    (v a : Bool) (ℓ : Fin 1 → Bool) (k : Fin n → Bool) :
    star (diffusionSel 1 n *ᵥ Pi.single (false, false, ![false], i) 1) ⬝ᵥ
        Pi.single (v, a, ℓ, k) 1 =
      if v = false ∧ a = false ∧ i = k then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0 := by
  rw [dotProduct_single_one, Pi.star_apply, twoTerm_step1_diffusion]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rcases fin_one_bool_eq ℓ with rfl | rfl <;>
    by_cases hv : v = false <;> by_cases ha : a = false <;> by_cases hik : i = k <;>
    simp [hv, ha, hik, eq_comm, Prod.ext_iff]

private lemma ocGateCircuit_twoTerm_eq (n : ℕ) (p₀ q₀ p₁ q₁ : Fin n) :
    ocGateCircuit 1 n ![(p₀, q₀), (p₁, q₁)] =
      uBlock 1 n ![true] p₁ q₁ * uBlock 1 n ![false] p₀ q₀ * pauliXVal 1 n := by
  rw [ocGateCircuit_def, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp [fin_one_zero_eq, natToBits_one_one, mul_assoc]

/-- Eq. (18) (`\label{eq:hij1}`, `circuit.tex:285-289`). -/
theorem twoTerm_inner_both_valid (n : ℕ) (p₀ q₀ p₁ q₁ : Fin n) (i j : Fin n → Bool)
    (hpq₀ : pqCond p₀ q₀ j) (hpq₁ : pqCond p₁ q₁ j) :
    let ψ_out := uBlock 1 n ![true] p₁ q₁ *ᵥ (uBlock 1 n ![false] p₀ q₀ *ᵥ
      (pauliXVal 1 n *ᵥ (diffusionSel 1 n *ᵥ Pi.single (false, false, ![false], j) 1)))
    star (diffusionSel 1 n *ᵥ Pi.single (false, false, ![false], i) 1) ⬝ᵥ ψ_out =
        (1 / 2 : ℂ) * ((if i = j ∘ Equiv.swap p₀ q₀ then 1 else 0) +
          (if i = j ∘ Equiv.swap p₁ q₁ then 1 else 0)) ∧
      (diffusionSel 1 n * ocGateCircuit 1 n ![(p₀, q₀), (p₁, q₁)] * diffusionSel 1 n)
          (false, false, ![false], i) (false, false, ![false], j) =
        (1 / 2 : ℂ) * ((if i = j ∘ Equiv.swap p₀ q₀ then 1 else 0) +
          (if i = j ∘ Equiv.swap p₁ q₁ then 1 else 0)) := by
  dsimp only
  have hinner :
      star (diffusionSel 1 n *ᵥ Pi.single (false, false, ![false], i) 1) ⬝ᵥ
        (uBlock 1 n ![true] p₁ q₁ *ᵥ (uBlock 1 n ![false] p₀ q₀ *ᵥ
          (pauliXVal 1 n *ᵥ (diffusionSel 1 n *ᵥ Pi.single (false, false, ![false], j) 1)))) =
        (1 / 2 : ℂ) * ((if i = j ∘ Equiv.swap p₀ q₀ then 1 else 0) +
          (if i = j ∘ Equiv.swap p₁ q₁ then 1 else 0)) := by
    rw [twoTerm_step4_both_valid n p₀ q₀ p₁ q₁ j hpq₀ hpq₁, dotProduct_add, dotProduct_smul,
      dotProduct_smul, star_diffusionSel_one_dotProduct_single,
      star_diffusionSel_one_dotProduct_single]
    simp only [true_and, smul_eq_mul]
    split_ifs <;> simp only [inv_sqrt_two_mul_self, mul_zero] <;> ring
  refine ⟨hinner, ?_⟩
  rw [hermitian_sandwich_entry (diffusionSel_isHermitian 1 n), ocGateCircuit_twoTerm_eq,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinner]

/-- Step 4 of Eq. (20) (`\label{equ:hsum2}`, `circuit.tex:296-303`). -/
theorem twoTerm_step4_second_invalid (n : ℕ) (p₀ q₀ p₁ q₁ : Fin n) (j : Fin n → Bool)
    (hpq₀ : pqCond p₀ q₀ j) (hnpq₁ : ¬pqCond p₁ q₁ j) :
    uBlock 1 n ![true] p₁ q₁ *ᵥ (uBlock 1 n ![false] p₀ q₀ *ᵥ
        (pauliXVal 1 n *ᵥ (diffusionSel 1 n *ᵥ Pi.single (false, false, ![false], j) 1))) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
          Pi.single (false, false, ![false], j ∘ Equiv.swap p₀ q₀) 1 +
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • Pi.single (true, false, ![true], j) 1 := by
  rw [twoTerm_step3_uBlock0 n p₀ q₀ j hpq₀, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, uBlock_mulVec_ne_false 1 n fin_one_false_ne_true, uBlock_mulVec_true_false]
  simp [hnpq₁]

/-- Eq. (21) (`\label{eq:hij2}`, `circuit.tex:305-309`). -/
theorem twoTerm_inner_second_invalid (n : ℕ) (p₀ q₀ p₁ q₁ : Fin n) (i j : Fin n → Bool)
    (hpq₀ : pqCond p₀ q₀ j) (hnpq₁ : ¬pqCond p₁ q₁ j) :
    let ψ_out := uBlock 1 n ![true] p₁ q₁ *ᵥ (uBlock 1 n ![false] p₀ q₀ *ᵥ
      (pauliXVal 1 n *ᵥ (diffusionSel 1 n *ᵥ Pi.single (false, false, ![false], j) 1)))
    star (diffusionSel 1 n *ᵥ Pi.single (false, false, ![false], i) 1) ⬝ᵥ ψ_out =
        (1 / 2 : ℂ) * (if i = j ∘ Equiv.swap p₀ q₀ then 1 else 0) ∧
      (diffusionSel 1 n * ocGateCircuit 1 n ![(p₀, q₀), (p₁, q₁)] * diffusionSel 1 n)
          (false, false, ![false], i) (false, false, ![false], j) =
        (1 / 2 : ℂ) * (if i = j ∘ Equiv.swap p₀ q₀ then 1 else 0) := by
  dsimp only
  have hinner :
      star (diffusionSel 1 n *ᵥ Pi.single (false, false, ![false], i) 1) ⬝ᵥ
        (uBlock 1 n ![true] p₁ q₁ *ᵥ (uBlock 1 n ![false] p₀ q₀ *ᵥ
          (pauliXVal 1 n *ᵥ (diffusionSel 1 n *ᵥ Pi.single (false, false, ![false], j) 1)))) =
        (1 / 2 : ℂ) * (if i = j ∘ Equiv.swap p₀ q₀ then 1 else 0) := by
    rw [twoTerm_step4_second_invalid n p₀ q₀ p₁ q₁ j hpq₀ hnpq₁, dotProduct_add, dotProduct_smul,
      dotProduct_smul, star_diffusionSel_one_dotProduct_single,
      star_diffusionSel_one_dotProduct_single]
    simp only [true_and, Bool.true_eq_false, false_and, ↓reduceIte, mul_zero, add_zero,
      smul_eq_mul]
    by_cases h0 : i = j ∘ Equiv.swap p₀ q₀ <;> simp [h0, inv_sqrt_two_mul_self]
  refine ⟨hinner, ?_⟩
  rw [hermitian_sandwich_entry (diffusionSel_isHermitian 1 n), ocGateCircuit_twoTerm_eq,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinner]

/-- Genuine-carrier counterexample to literal Figure 6 Slice 4 (`uBlockOffDiagLiteral`,
`circuit.tex:214-225`): omitting selection control $C_\ell$ on Slice 4 flips ancilla `a` on the
valid `ℓ = 0` branch of Eq. (17), reducing the Eq. (18) amplitude at `i = ![true, false],
j = ![false, true]` from `1` to `1 / 2`. -/
theorem uBlockOffDiagLiteral_corrupts_twoTerm :
    let i : Fin 2 → Bool := ![true, false]
    let j : Fin 2 → Bool := ![false, true]
    pqCond (0 : Fin 2) 1 j ∧
      star (diffusionSel 1 2 *ᵥ Pi.single (false, false, ![false], i) 1) ⬝ᵥ
        (uBlockLiteral 1 2 ![true] 0 1 *ᵥ (uBlockLiteral 1 2 ![false] 0 1 *ᵥ
          (pauliXVal 1 2 *ᵥ (diffusionSel 1 2 *ᵥ Pi.single (false, false, ![false], j) 1)))) =
        (1 / 2 : ℂ) ∧
      (1 / 2 : ℂ) ≠
        (1 / 2 : ℂ) * ((if i = j ∘ Equiv.swap (0 : Fin 2) 1 then 1 else 0) +
          (if i = j ∘ Equiv.swap (0 : Fin 2) 1 then 1 else 0)) := by
  dsimp only
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hpq : pqCond (0 : Fin 2) 1 ![false, true] := (pqCond_of_ne h01 _).mpr ⟨rfl, rfl⟩
  have hswap : (![false, true] : Fin 2 → Bool) ∘ Equiv.swap (0 : Fin 2) 1 = ![true, false] := by
    ext k; fin_cases k <;> rfl
  refine ⟨hpq, ?_, by rw [hswap]; norm_num⟩
  rw [twoTerm_step2_pauliX, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    uBlockLiteral_def, uBlockLiteral_def]
  simp only [h01, ↓reduceIte, uBlockOffDiagLiteral_mulVec_true_false 1 2 _ h01, hpq, and_true,
    fin_one_false_ne_true.symm, hswap]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    uBlockOffDiagLiteral_mulVec_true_false 1 2 _ h01]
  simp only [hpq, and_self, ↓reduceIte, hswap]
  have hcorrupt :
      uBlockOffDiagLiteral 1 2 ![true] 0 1 *ᵥ Pi.single (false, false, ![false], ![true, false]) 1 =
        Pi.single (false, true, ![false], ![true, false]) 1 := by
    rw [uBlockOffDiagLiteral_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, uOffGate1_mulVec_single, uOffGate2_mulVec_single,
      uOffGate3_mulVec_single, uOffGate4Literal_mulVec_single]
    simp
  rw [hcorrupt, dotProduct_add, dotProduct_smul, dotProduct_smul,
    star_diffusionSel_one_dotProduct_single, star_diffusionSel_one_dotProduct_single]
  simp [inv_sqrt_two_mul_self]

/-! ### 4. Theorem 4.2: General Sequential $O_C$ Composition (`circuit.tex:311-345`) -/

private lemma threeReg_list_prod_mulVec_inactive {m n : ℕ}
    {U_list : List (ℕ × Matrix (Bool × (Fin m → Bool) × (Fin n → Bool))
      (Bool × (Fin m → Bool) × (Fin n → Bool)) ℂ)}
    (ℓ : Fin m → Bool) (hnotmem : bitsToNat ℓ ∉ U_list.map Prod.fst)
    (hinact : ∀ p ∈ U_list, bitsToNat ℓ ≠ p.1 →
      ∀ v : Bool, ∀ j : Fin n → Bool, p.2 *ᵥ Pi.single (v, ℓ, j) 1 = Pi.single (v, ℓ, j) 1)
    (v : Bool) (j : Fin n → Bool) :
    (U_list.map Prod.snd).prod *ᵥ Pi.single (v, ℓ, j) 1 = Pi.single (v, ℓ, j) 1 := by
  induction U_list with
  | nil => rw [List.map_nil, List.prod_nil, Matrix.one_mulVec]
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnotmem
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec,
      ih hnotmem.2 (fun p hp ↦ hinact p (List.mem_cons_of_mem hd hp)),
      hinact hd List.mem_cons_self hnotmem.1]

private lemma threeReg_list_prod_mulVec_true {m n : ℕ}
    (c : (Fin n → Bool) → (Fin m → Bool) → (Fin n → Bool))
    (valid : (Fin m → Bool) → (Fin n → Bool) → Prop) [∀ ℓ j, Decidable (valid ℓ j)]
    (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    ∀ {U_list : List (ℕ × Matrix (Bool × (Fin m → Bool) × (Fin n → Bool))
        (Bool × (Fin m → Bool) × (Fin n → Bool)) ℂ)},
      (U_list.map Prod.fst).Nodup →
      (∀ p ∈ U_list, bitsToNat ℓ = p.1 →
        p.2 *ᵥ Pi.single (true, ℓ, j) 1 =
          if valid ℓ j then Pi.single (false, ℓ, c j ℓ) 1 else Pi.single (true, ℓ, j) 1) →
      (∀ p ∈ U_list, bitsToNat ℓ ≠ p.1 →
        ∀ v : Bool, ∀ j' : Fin n → Bool, p.2 *ᵥ Pi.single (v, ℓ, j') 1 = Pi.single (v, ℓ, j') 1) →
      (U_list.map Prod.snd).prod *ᵥ Pi.single (true, ℓ, j) 1 =
        if bitsToNat ℓ ∈ U_list.map Prod.fst ∧ valid ℓ j then
          Pi.single (false, ℓ, c j ℓ) 1
        else
          Pi.single (true, ℓ, j) 1
  | [], _, _, _ => by rw [List.map_nil, List.prod_nil, Matrix.one_mulVec]; simp
  | hd :: tl, hnd, hact, hinact => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
    by_cases heq : bitsToNat ℓ = hd.1
    · rw [threeReg_list_prod_mulVec_inactive ℓ (heq ▸ hnd.1)
        (fun p hp ↦ hinact p (List.mem_cons_of_mem hd hp)),
        hact hd List.mem_cons_self heq]
      simp [heq]
    · rw [threeReg_list_prod_mulVec_true c valid ℓ j hnd.2
        (fun p hp ↦ hact p (List.mem_cons_of_mem hd hp))
        (fun p hp ↦ hinact p (List.mem_cons_of_mem hd hp))]
      have hhd := hinact hd List.mem_cons_self heq
      simp only [List.map_cons, List.mem_cons, heq, false_or]
      split_ifs <;> apply hhd

/-- **Theorem 4.2 (`\label{thm:Ublock}`, `circuit.tex:311-345`, Figure 5)**:
Sequential three-register $O_C$ composition with validation initialization $X \otimes I$ applied
first (for both $U_0 \cdots U_{L-1}$ and $U_{L-1} \cdots U_0$). -/
theorem theorem_Ublock {m n L : ℕ}
    (U : Fin L → Matrix (Bool × (Fin m → Bool) × (Fin n → Bool))
      (Bool × (Fin m → Bool) × (Fin n → Bool)) ℂ)
    (c : (Fin n → Bool) → (Fin m → Bool) → (Fin n → Bool))
    (valid : (Fin m → Bool) → (Fin n → Bool) → Prop) [∀ ℓ j, Decidable (valid ℓ j)]
    (hU_active : ∀ (k : Fin L) (ℓ : Fin m → Bool) (j : Fin n → Bool),
      bitsToNat ℓ = k.1 →
        U k *ᵥ Pi.single (true, ℓ, j) 1 =
          if valid ℓ j then Pi.single (false, ℓ, c j ℓ) 1 else Pi.single (true, ℓ, j) 1)
    (hU_inactive : ∀ (k : Fin L) (v : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool),
      bitsToNat ℓ ≠ k.1 → U k *ᵥ Pi.single (v, ℓ, j) 1 = Pi.single (v, ℓ, j) 1)
    (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    let X_val : Matrix (Bool × (Fin m → Bool) × (Fin n → Bool))
        (Bool × (Fin m → Bool) × (Fin n → Bool)) ℂ :=
      pauliXBool ⊗ₖ 1
    (((List.ofFn U).prod * X_val) *ᵥ Pi.single (false, ℓ, j) 1 =
      if bitsToNat ℓ < L ∧ valid ℓ j then Pi.single (false, ℓ, c j ℓ) 1
      else Pi.single (true, ℓ, j) 1) ∧
    (((List.ofFn U).reverse.prod * X_val) *ᵥ Pi.single (false, ℓ, j) 1 =
      if bitsToNat ℓ < L ∧ valid ℓ j then Pi.single (false, ℓ, c j ℓ) 1
      else Pi.single (true, ℓ, j) 1) := by
  dsimp only
  have hX : (pauliXBool ⊗ₖ
      (1 : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)) *ᵥ
      Pi.single (false, ℓ, j) 1 = Pi.single (true, ℓ, j) 1 := by
    ext ⟨v', ℓ', j'⟩
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.kronecker_apply, pauliXBool_apply,
      Matrix.one_apply]
    cases v' <;> by_cases hrest : (ℓ', j') = (ℓ, j) <;> simp [hrest, Prod.ext_iff]
  let pairs := List.ofFn fun k : Fin L ↦ (k.1, U k)
  have hfst : pairs.map Prod.fst = List.ofFn fun k : Fin L ↦ k.1 := by
    simp [pairs, List.map_ofFn, Function.comp_def]
  have hnd : (pairs.map Prod.fst).Nodup := by
    rw [hfst, List.nodup_ofFn]; exact fun _ _ h ↦ Fin.ext h
  have hmem_iff : bitsToNat ℓ ∈ pairs.map Prod.fst ↔ bitsToNat ℓ < L := by
    rw [hfst, List.mem_ofFn]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.2, fun hlt ↦ ⟨⟨bitsToNat ℓ, hlt⟩, rfl⟩⟩
  have hact : ∀ p ∈ pairs, bitsToNat ℓ = p.1 →
      p.2 *ᵥ Pi.single (true, ℓ, j) 1 =
        if valid ℓ j then Pi.single (false, ℓ, c j ℓ) 1 else Pi.single (true, ℓ, j) 1 := by
    intro p hp heq; rcases List.mem_ofFn.mp hp with ⟨k, rfl⟩; exact hU_active k ℓ j heq
  have hinact : ∀ p ∈ pairs, bitsToNat ℓ ≠ p.1 →
      ∀ v : Bool, ∀ j' : Fin n → Bool, p.2 *ᵥ Pi.single (v, ℓ, j') 1 = Pi.single (v, ℓ, j') 1 := by
    intro p hp hne v j'; rcases List.mem_ofFn.mp hp with ⟨k, rfl⟩; exact hU_inactive k v ℓ j' hne
  have hsnd : pairs.map Prod.snd = List.ofFn U := by
    simp [pairs, List.map_ofFn, Function.comp_def]
  constructor
  · rw [← Matrix.mulVec_mulVec, hX, ← hsnd,
      threeReg_list_prod_mulVec_true c valid ℓ j hnd hact hinact]
    simp only [hmem_iff]
  · have hnd_rev : (pairs.reverse.map Prod.fst).Nodup := by
      rw [List.map_reverse, List.nodup_reverse]; exact hnd
    rw [← Matrix.mulVec_mulVec, hX, ← hsnd, ← List.map_reverse,
      threeReg_list_prod_mulVec_true c valid ℓ j hnd_rev
        (fun p hp ↦ hact p (List.mem_reverse.mp hp))
        (fun p hp ↦ hinact p (List.mem_reverse.mp hp))]
    simp only [List.map_reverse, List.mem_reverse, hmem_iff]

/-- **Unitarity obstruction to the literal `"else"` branch of `circuit.tex:319`**:
Whenever `valid ℓ₀ j₀` holds for some `(ℓ₀, j₀)`, no unitary $U$ can simultaneously map
`|(true, ℓ₀, j₀)⟩ ↦ |(false, ℓ₀, c j₀ ℓ₀)⟩` and fix `|(false, ℓ₀, j)⟩` at `l = i` (`v = false`). -/
theorem no_unitary_literal_else_uBlock {m n : ℕ}
    (c : (Fin n → Bool) → (Fin m → Bool) → (Fin n → Bool))
    (ℓ₀ : Fin m → Bool) (j₀ : Fin n → Bool)
    (U : Matrix (Bool × (Fin m → Bool) × (Fin n → Bool))
      (Bool × (Fin m → Bool) × (Fin n → Bool)) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Bool × (Fin m → Bool) × (Fin n → Bool)) ℂ)
    (hact : U *ᵥ Pi.single (true, ℓ₀, j₀) 1 = Pi.single (false, ℓ₀, c j₀ ℓ₀) 1)
    (helse : ∀ j : Fin n → Bool, U *ᵥ Pi.single (false, ℓ₀, j) 1 = Pi.single (false, ℓ₀, j) 1) :
    False := by
  have hleft : Uᴴ * U = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hU
  have heq : U *ᵥ Pi.single (true, ℓ₀, j₀) 1 = U *ᵥ Pi.single (false, ℓ₀, c j₀ ℓ₀) 1 :=
    hact.trans (helse (c j₀ ℓ₀)).symm
  have hinj := congrArg (Uᴴ *ᵥ ·) heq
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec,
    Matrix.one_mulVec] at hinj
  have h1 := congrFun hinj (true, ℓ₀, j₀)
  simp at h1

/-- Genuine-carrier counterexample to literal left-multiplication $(X \otimes I) U_0 \cdots
U_{L-1}$ in `circuit.tex:323` on $m = 1, n = 2, L = 1$ for $(p, q) = (0, 1)$. -/
theorem literal_left_pauliX_fails_theorem_Ublock :
    ∃ (U₀ : Matrix (Bool × (Fin 1 → Bool) × (Fin 2 → Bool))
        (Bool × (Fin 1 → Bool) × (Fin 2 → Bool)) ℂ),
      U₀ ∈ Matrix.unitaryGroup (Bool × (Fin 1 → Bool) × (Fin 2 → Bool)) ℂ ∧
      (∀ (ℓ : Fin 1 → Bool) (j : Fin 2 → Bool), bitsToNat ℓ = 0 →
        U₀ *ᵥ Pi.single (true, ℓ, j) 1 =
          if pqCond (0 : Fin 2) 1 j then
            Pi.single (false, ℓ, j ∘ Equiv.swap (0 : Fin 2) 1) 1
          else Pi.single (true, ℓ, j) 1) ∧
      (∀ (v : Bool) (ℓ : Fin 1 → Bool) (j : Fin 2 → Bool), bitsToNat ℓ ≠ 0 →
        U₀ *ᵥ Pi.single (v, ℓ, j) 1 = Pi.single (v, ℓ, j) 1) ∧
      pqCond (0 : Fin 2) 1 ![false, true] ∧
      (((pauliXBool ⊗ₖ 1) * U₀) *ᵥ Pi.single (false, ![false], ![false, true]) 1 ≠
        Pi.single (false, ![false], ![false, true] ∘ Equiv.swap (0 : Fin 2) 1) 1) := by
  let f : Bool × (Fin 1 → Bool) × (Fin 2 → Bool) → Bool × (Fin 1 → Bool) × (Fin 2 → Bool) :=
    fun ⟨v, ℓ, j⟩ ↦
      if ℓ = ![false] ∧
          ((v = true ∧ pqCond (0 : Fin 2) 1 j) ∨ (v = false ∧ pqCond (1 : Fin 2) 0 j)) then
        (!v, ℓ, j ∘ Equiv.swap (0 : Fin 2) 1)
      else (v, ℓ, j)
  have hf_inv : Function.Involutive f := fun ⟨v, ℓ, j⟩ ↦ by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    dsimp only [f]
    by_cases hℓ : ℓ = ![false]
    · subst hℓ
      have hj_eq : j = ![j 0, j 1] := by ext k; fin_cases k <;> rfl
      rw [hj_eq]
      cases v <;> cases j 0 <;> cases j 1 <;> decide
    · simp [hℓ]
  let σ : Equiv.Perm (Bool × (Fin 1 → Bool) × (Fin 2 → Bool)) := hf_inv.toPerm f
  let U₀ : Matrix (Bool × (Fin 1 → Bool) × (Fin 2 → Bool))
      (Bool × (Fin 1 → Bool) × (Fin 2 → Bool)) ℂ :=
    Matrix.of fun s₁ s₂ ↦ if s₁ = σ s₂ then 1 else 0
  have hunit : U₀ ∈ Matrix.unitaryGroup (Bool × (Fin 1 → Bool) × (Fin 2 → Bool)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext x y
    simp only [U₀, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm x)
      (fun z _ hz ↦ by
        have hxz : x ≠ σ z := fun h ↦ hz (σ.symm_apply_apply z ▸ congrArg σ.symm h.symm)
        simp [hxz]) (by simp)]
    by_cases hxy : x = y <;> simp [hxy, eq_comm]
  have hmul : ∀ s, U₀ *ᵥ Pi.single s 1 = Pi.single (f s) 1 := fun s ↦ by
    ext x; rw [Matrix.mulVec_single_one, Matrix.col_apply]; simp only [U₀, σ, Matrix.of_apply,
      Function.Involutive.coe_toPerm, Pi.single_apply]
    by_cases hx : x = f s <;> simp [hx]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hpq : pqCond (0 : Fin 2) 1 ![false, true] := (pqCond_of_ne h01 _).mpr ⟨rfl, rfl⟩
  refine ⟨U₀, hunit, ?_, ?_, hpq, ?_⟩
  · intro ℓ j hbits; rw [hmul]
    rcases fin_one_bool_eq ℓ with rfl | rfl
    · by_cases hj : pqCond (0 : Fin 2) 1 j <;> simp [f, hj]
    · exfalso; simp [bitsToNat_def] at hbits
  · intro v ℓ j hbits; rw [hmul]
    have hℓ : ℓ ≠ ![false] := fun h ↦ by subst h; simp [bitsToNat_def] at hbits
    simp [f, hℓ]
  · have hnpq10 : ¬pqCond (1 : Fin 2) 0 ![false, true] := by rw [pqCond_of_ne h01.symm]; simp
    rw [← Matrix.mulVec_mulVec, hmul]
    have hf0 : f (false, ![false], ![false, true]) = (false, ![false], ![false, true]) := by
      simp [f, hnpq10]
    rw [hf0]; intro heq
    have hval := congrFun heq (false, ![false], ![false, true] ∘ Equiv.swap (0 : Fin 2) 1)
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.kronecker_apply, pauliXBool_apply,
      Pi.single_eq_same] at hval
    simp at hval

/-- Any list of `uBlock` gates whose selection labels omit `ℓ` fixes `|v⟩|false⟩|ℓ⟩|j⟩` for both
`v = false` and `v = true`. -/
theorem uBlock_list_prod_mulVec_of_notMem (m n : ℕ)
    {items : List ((Fin m → Bool) × Fin n × Fin n)} {ℓ : Fin m → Bool}
    (hnotmem : ℓ ∉ items.map Prod.fst) (v : Bool) (j : Fin n → Bool) :
    (items.map fun t ↦ uBlock m n t.1 t.2.1 t.2.2).prod *ᵥ Pi.single (v, false, ℓ, j) 1 =
      Pi.single (v, false, ℓ, j) 1 := by
  induction items with
  | nil => rw [List.map_nil, List.prod_nil, Matrix.one_mulVec]
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnotmem
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih hnotmem.2,
      uBlock_mulVec_ne_false m n hnotmem.1]

private lemma uBlock_list_prod_mulVec_true_false_aux (m n : ℕ)
    (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    ∀ {items : List ((Fin m → Bool) × Fin n × Fin n)},
      (items.map Prod.fst).Nodup →
      ∃ (v' : Bool) (j' : Fin n → Bool),
        (items.map fun t ↦ uBlock m n t.1 t.2.1 t.2.2).prod *ᵥ Pi.single (true, false, ℓ, j) 1 =
          Pi.single (v', false, ℓ, j') 1 ∧
        (∀ p q : Fin n, (ℓ, p, q) ∈ items →
          (v', j') =
            if pqCond p q j then (false, j ∘ Equiv.swap p q) else (true, j)) ∧
        (ℓ ∉ items.map Prod.fst → (v', j') = (true, j))
  | [], _ => by
    refine ⟨true, j, ?_, ?_, fun _ ↦ rfl⟩
    · rw [List.map_nil, List.prod_nil, Matrix.one_mulVec]
    · intro _ _ h; nomatch h
  | hd :: tl, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hℓ : ℓ = hd.1
    · subst hℓ
      have htl := uBlock_list_prod_mulVec_of_notMem m n hnd.1 true j
      refine ⟨if pqCond hd.2.1 hd.2.2 j then false else true,
        if pqCond hd.2.1 hd.2.2 j then j ∘ Equiv.swap hd.2.1 hd.2.2 else j, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, htl, uBlock_mulVec_true_false]
        by_cases hpq : pqCond hd.2.1 hd.2.2 j <;> simp [hpq]
      · intro p q hmem
        rcases List.mem_cons.mp hmem with heq | hmem_tl
        · rcases Prod.mk.inj heq with ⟨_, hpq_eq⟩
          rcases Prod.mk.inj hpq_eq with ⟨hp, hq⟩
          subst hp; subst hq
          by_cases hpq : pqCond hd.2.1 hd.2.2 j <;> simp [hpq]
        · exact absurd (List.mem_map_of_mem (f := Prod.fst) hmem_tl) hnd.1
      · intro hnot; simp at hnot
    · obtain ⟨v', j', hprod, hmem_tl, hnot_tl⟩ :=
        uBlock_list_prod_mulVec_true_false_aux m n ℓ j hnd.2
      refine ⟨v', j', ?_, ?_, ?_⟩
      · rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, hprod,
          uBlock_mulVec_ne_false m n hℓ]
      · intro p q hmem
        rcases List.mem_cons.mp hmem with heq | htl_mem
        · exact absurd (Prod.mk.inj heq).1 hℓ
        · exact hmem_tl p q htl_mem
      · intro hnot; simp only [List.map_cons, List.mem_cons, not_or] at hnot
        exact hnot_tl hnot.2

/-- Permutation invariance of `uBlock` products across distinct selection indices on all
post-$X$ basis states `|true⟩|false⟩|ℓ⟩|j⟩`. -/
theorem uBlock_list_prod_perm_mulVec_true_false (m n : ℕ)
    {items₁ items₂ : List ((Fin m → Bool) × Fin n × Fin n)}
    (hnd : (items₁.map Prod.fst).Nodup) (hperm : items₁.Perm items₂)
    (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    (items₁.map fun t ↦ uBlock m n t.1 t.2.1 t.2.2).prod *ᵥ Pi.single (true, false, ℓ, j) 1 =
      (items₂.map fun t ↦ uBlock m n t.1 t.2.1 t.2.2).prod *ᵥ Pi.single (true, false, ℓ, j) 1 := by
  have hnd₂ : (items₂.map Prod.fst).Nodup := (hperm.map Prod.fst).nodup_iff.mp hnd
  obtain ⟨v₁, j₁, hp₁, hm₁, hn₁⟩ := uBlock_list_prod_mulVec_true_false_aux m n ℓ j hnd
  obtain ⟨v₂, j₂, hp₂, hm₂, hn₂⟩ := uBlock_list_prod_mulVec_true_false_aux m n ℓ j hnd₂
  rw [hp₁, hp₂]
  by_cases hmem : ℓ ∈ items₁.map Prod.fst
  · obtain ⟨⟨ℓ', p, q⟩, ht_mem, ht_eq⟩ := List.mem_map.mp hmem
    dsimp only at ht_eq; subst ht_eq
    have hvj : (v₁, j₁) = (v₂, j₂) :=
      (hm₁ p q ht_mem).trans (hm₂ p q (hperm.mem_iff.mp ht_mem)).symm
    rcases Prod.mk.inj hvj with ⟨rfl, rfl⟩; rfl
  · have hmem₂ : ℓ ∉ items₂.map Prod.fst := fun h ↦ hmem ((hperm.map Prod.fst).mem_iff.mpr h)
    rcases Prod.mk.inj ((hn₁ hmem).trans (hn₂ hmem₂).symm) with ⟨rfl, rfl⟩; rfl

/-- Gate-level four-register Theorem 4.2 (`ocGateCircuit` on `OCReg m n` for `L ≤ 2 ^ m`). -/
theorem ocGateCircuit_mulVec_zero {L : ℕ} (m n : ℕ) (hL : L ≤ 2 ^ m)
    (terms : Fin L → Fin n × Fin n) (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    ocGateCircuit m n terms *ᵥ Pi.single (false, false, ℓ, j) 1 =
      if h : bitsToNat ℓ < L then
        if pqCond (terms ⟨bitsToNat ℓ, h⟩).1 (terms ⟨bitsToNat ℓ, h⟩).2 j then
          Pi.single (false, false, ℓ,
            j ∘ Equiv.swap (terms ⟨bitsToNat ℓ, h⟩).1 (terms ⟨bitsToNat ℓ, h⟩).2) 1
        else
          Pi.single (true, false, ℓ, j) 1
      else
        Pi.single (true, false, ℓ, j) 1 := by
  let items : List ((Fin m → Bool) × Fin n × Fin n) :=
    (List.ofFn fun k : Fin L ↦ (natToBits m k.1, (terms k).1, (terms k).2)).reverse
  have hfst : items.map Prod.fst = (List.ofFn fun k : Fin L ↦ natToBits m k.1).reverse := by
    dsimp only [items]; rw [List.map_reverse, List.map_ofFn]; rfl
  have hnd : (items.map Prod.fst).Nodup := by
    rw [hfst, List.nodup_reverse]; exact natToBits_list_nodup hL
  have hmap : items.map (fun t ↦ uBlock m n t.1 t.2.1 t.2.2) =
      (List.ofFn fun k : Fin L ↦
        uBlock m n (natToBits m k.1) (terms k).1 (terms k).2).reverse := by
    dsimp only [items]; rw [List.map_reverse, List.map_ofFn]; rfl
  rw [ocGateCircuit_def, ← Matrix.mulVec_mulVec, pauliXVal_mulVec_single, Bool.not_false, ← hmap]
  obtain ⟨v', j', hprod, hmem, hnot⟩ := uBlock_list_prod_mulVec_true_false_aux m n ℓ j hnd
  rw [hprod]
  by_cases hlt : bitsToNat ℓ < L
  · simp only [hlt, ↓reduceDIte]
    have hk_mem : (ℓ, (terms ⟨bitsToNat ℓ, hlt⟩).1, (terms ⟨bitsToNat ℓ, hlt⟩).2) ∈ items :=
      List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨⟨bitsToNat ℓ, hlt⟩, by simp [natToBits_bitsToNat]⟩)
    have hvj := hmem (terms ⟨bitsToNat ℓ, hlt⟩).1 (terms ⟨bitsToNat ℓ, hlt⟩).2 hk_mem
    by_cases hpq : pqCond (terms ⟨bitsToNat ℓ, hlt⟩).1 (terms ⟨bitsToNat ℓ, hlt⟩).2 j <;>
      simp only [hpq, ↓reduceIte] at hvj ⊢ <;>
      (rcases Prod.mk.inj hvj with ⟨rfl, rfl⟩; rfl)
  · simp only [hlt, ↓reduceDIte]
    have hnotmem : ℓ ∉ items.map Prod.fst := by
      rw [hfst, List.mem_reverse, List.mem_ofFn]
      rintro ⟨k, hk⟩
      exact hlt (by rw [← hk, bitsToNat_natToBits (lt_of_lt_of_le k.2 hL)]; exact k.2)
    rcases Prod.mk.inj (hnot hnotmem) with ⟨rfl, rfl⟩; rfl

/-- General $m$-qubit, $L$-term ($L \le 2^m$) post-selected matrix-element formula on `OCReg m n`
generalizing Eqs. (18) and (21). -/
theorem diffusionSel_mul_ocGateCircuit_mul_diffusionSel_entry {L : ℕ} (m n : ℕ) (hL : L ≤ 2 ^ m)
    (terms : Fin L → Fin n × Fin n) (i j : Fin n → Bool) :
    (diffusionSel m n * ocGateCircuit m n terms * diffusionSel m n)
        (false, false, fun _ : Fin m ↦ false, i) (false, false, fun _ : Fin m ↦ false, j) =
      (2 ^ m : ℂ)⁻¹ *
        ∑ k : Fin L, if pqCond (terms k).1 (terms k).2 j ∧
          i = j ∘ Equiv.swap (terms k).1 (terms k).2 then 1 else 0 := by
  rw [hermitian_sandwich_entry (diffusionSel_isHermitian m n), diffusionSel_mulVec_zero,
    diffusionSel_mulVec_zero, Matrix.mulVec_smul, Matrix.mulVec_sum, dotProduct_smul,
    star_smul, smul_dotProduct, dotProduct_sum]
  simp only [ocGateCircuit_mulVec_zero m n hL terms, smul_eq_mul, Complex.star_def, star_inv₀,
    Complex.conj_ofReal]
  have hsq : ((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹ =
      (2 ^ m : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Nat.cast_pow,
      Nat.cast_ofNat, Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [← mul_assoc, hsq]; congr 1
  have hterm : ∀ ℓ : Fin m → Bool,
      star (∑ x : Fin m → Bool, Pi.single (false, false, x, i) (1 : ℂ)) ⬝ᵥ
        (if h : bitsToNat ℓ < L then
          if pqCond (terms ⟨bitsToNat ℓ, h⟩).1 (terms ⟨bitsToNat ℓ, h⟩).2 j then
            Pi.single (false, false, ℓ,
              j ∘ Equiv.swap (terms ⟨bitsToNat ℓ, h⟩).1 (terms ⟨bitsToNat ℓ, h⟩).2) 1
          else Pi.single (true, false, ℓ, j) 1
        else Pi.single (true, false, ℓ, j) 1) =
      if h : bitsToNat ℓ < L then
        if pqCond (terms ⟨bitsToNat ℓ, h⟩).1 (terms ⟨bitsToNat ℓ, h⟩).2 j ∧
            i = j ∘ Equiv.swap (terms ⟨bitsToNat ℓ, h⟩).1 (terms ⟨bitsToNat ℓ, h⟩).2 then 1 else 0
      else 0 := by
    intro ℓ; by_cases h : bitsToNat ℓ < L
    · simp only [h, ↓reduceDIte]
      by_cases hpq : pqCond (terms ⟨bitsToNat ℓ, h⟩).1 (terms ⟨bitsToNat ℓ, h⟩).2 j
      · simp only [hpq, ↓reduceIte, true_and, dotProduct_single_one, Pi.star_apply,
          Finset.sum_apply, Pi.single_apply]
        rw [Finset.sum_eq_single ℓ (fun x _ hx ↦ by simp [Prod.ext_iff, hx.symm]) (by simp)]
        by_cases hij : i = j ∘ Equiv.swap (terms ⟨bitsToNat ℓ, h⟩).1 (terms ⟨bitsToNat ℓ, h⟩).2 <;>
          simp [hij, eq_comm, Prod.ext_iff]
      · simp [hpq, Finset.sum_apply]
    · simp [h, Finset.sum_apply]
  simp_rw [hterm]
  rw [← (bitsFinEquiv m).symm.sum_comp]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hL)))
    (fun x _ hnot ↦ by
      have hge : ¬bitsToNat ((bitsFinEquiv m).symm x) < L := by
        rw [bitsFinEquiv_symm_apply, bitsToNat_natToBits x.2]
        intro hlt
        exact hnot (Finset.mem_image.mpr ⟨⟨x.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hge])]
  rw [Finset.sum_image (fun k₁ _ k₂ _ heq ↦ Fin.castLE_injective hL heq)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : bitsToNat ((bitsFinEquiv m).symm (Fin.castLE hL k)) = k.1 := by
    rw [bitsFinEquiv_symm_apply, Fin.val_castLE, bitsToNat_natToBits (lt_of_lt_of_le k.2 hL)]
  have h' : bitsToNat ((bitsFinEquiv m).symm (Fin.castLE hL k)) < L := hk.symm ▸ k.2
  simp only [h', ↓reduceDIte]
  have hfin : (⟨bitsToNat ((bitsFinEquiv m).symm (Fin.castLE hL k)), h'⟩ : Fin L) = k :=
    Fin.ext hk
  rw [hfin]

end Papers.arxiv_2402_11205
