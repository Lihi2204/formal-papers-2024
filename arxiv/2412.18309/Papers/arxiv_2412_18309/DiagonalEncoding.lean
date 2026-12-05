module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Simple Quantum Gradient
   Descent Without Coherent Oracle Access", arXiv:2412.18309, https://arxiv.org/abs/2412.18309.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18309.BlockEncoding
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix

/-!
# Diagonal and Single-Entry Block Encodings (Section 3.1 of arXiv:2412.18309)

Formalizes the diagonal-matrix and single-entry block-encoding constructions of Section 3.1 of
Nhat A. Nghiem, "Simple Quantum Gradient Descent Without Coherent Oracle Access"
(`arXiv:2412.18309`, `main.tex:173-200`) together with the `H^{⊗ q}` uniform-superposition layer
used in Section 4 (`main.tex:668-696`):

- `diagonalBlockEncoding`, `lemma_diagonal`: exact block encoding of `diag(ψ₁, ..., ψₙ)` from a
  state-preparation unitary `U |0⟩ = ∑ ψ_k |k⟩` (`lemma: diagonal`, Rattew–Rebentrost 2023
  Theorem 2), plus `diagonalBlockEncodingPadded` (using `q + 3` ancilla qubits) and the general
  `Fin n` variant `diagonalBlockEncodingFin`.
- `basisStatePrep`, `basisTransitionUnitary`, `projectorBlockEncoding`: depth-1 `X`-gate state
  preparation, basis transition `U(j → k)`, and exact block encoding of `|j⟩⟨j|`
  (`main.tex:187-194`).
- `singleEntryBlockEncoding`, `lemma_singleentry_exact`, `lemma_singleentry_approx`: block
  encoding of the single-entry diagonal matrix `x_j |k⟩⟨k|` (`lemma: singleentry`,
  `main.tex:196-199`).
- `hadamardLayer`, `hadamardLayer_ket_zero`, `diagonalBlockEncoding_hadamardLayer`: `H^{⊗ q}`
  state preparation and its scaled-identity diagonal block encoding (`main.tex:668-672`).
-/

public section

namespace Papers.arxiv_2412_18309

open Matrix Cslib.Quantum
open scoped Matrix.Norms.L2Operator Kronecker

section BitwiseGates

/-- Bitwise XOR permutation on `q`-qubit computational basis states. -/
def bitXorPerm {q : ℕ} (mask : Fin q → Bool) : Equiv.Perm (Fin q → Bool) where
  toFun x i := xor (x i) (mask i)
  invFun x i := xor (x i) (mask i)
  left_inv x := by
    funext i
    dsimp only
    cases x i <;> cases mask i <;> rfl
  right_inv x := by
    funext i
    dsimp only
    cases x i <;> cases mask i <;> rfl

/-- Depth-1 tensor product of Pauli-`X` gates flipping the qubits indicated by `mask`. -/
def bitwiseXUnitary {q : ℕ} (mask : Fin q → Bool) :
    Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  permMat (bitXorPerm mask)

theorem bitwiseXUnitary_mem_unitaryGroup {q : ℕ} (mask : Fin q → Bool) :
    bitwiseXUnitary mask ∈ unitaryGroup (Fin q → Bool) ℂ :=
  permMat_mem_unitaryGroup (bitXorPerm mask)

theorem bitwiseXUnitary_conjTranspose {q : ℕ} (mask : Fin q → Bool) :
    (bitwiseXUnitary mask)ᴴ = bitwiseXUnitary mask := by
  ext x y
  simp only [Matrix.conjTranspose_apply, bitwiseXUnitary, permMat_apply]
  have hiff : y = bitXorPerm mask x ↔ x = bitXorPerm mask y := by
    constructor <;> intro h <;> subst h <;> simp [bitXorPerm]
  by_cases h : x = bitXorPerm mask y
  · have h1 : (if y = bitXorPerm mask x then (1 : ℂ) else 0) = 1 :=
      ite_eq_left_iff.mpr fun hc ↦ (hc (hiff.mpr h)).elim
    have h2 : (if x = bitXorPerm mask y then (1 : ℂ) else 0) = 1 :=
      ite_eq_left_iff.mpr fun hc ↦ (hc h).elim
    rw [h1, h2, star_one]
  · have h' : y ≠ bitXorPerm mask x := fun hy ↦ h (hiff.mp hy)
    have h1 : (if y = bitXorPerm mask x then (1 : ℂ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun hc ↦ (h' hc).elim
    have h2 : (if x = bitXorPerm mask y then (1 : ℂ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun hc ↦ (h hc).elim
    rw [h1, h2, star_zero]

/-- Depth-1 `X`-gate unitary preparing computational basis state `|j⟩` from `|0^q⟩`. -/
def basisStatePrep {q : ℕ} (j : Fin q → Bool) : Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  bitwiseXUnitary j

/-- Depth-1 `X`-gate unitary `U(j → k)` mapping `|j⟩` to `|k⟩` (`main.tex:191-194`). -/
def basisTransitionUnitary {q : ℕ} (j k : Fin q → Bool) :
    Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  bitwiseXUnitary (fun i ↦ xor (j i) (k i))

theorem basisStatePrep_ket_zero {q : ℕ} (j : Fin q → Bool) :
    Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ) (basisStatePrep j) (ket (qubitZero q)) =
      ket j := by
  ext x
  rw [toEuclideanCLM_ket, WithLp.ofLp_toLp, ket_apply]
  simp only [basisStatePrep, bitwiseXUnitary, permMat_apply, bitXorPerm, qubitZero_apply,
    Equiv.coe_fn_mk]
  have hfun : (fun i ↦ xor false (j i)) = j := by
    funext i; cases j i <;> rfl
  simp only [hfun]

theorem basisTransitionUnitary_ket {q : ℕ} (j k : Fin q → Bool) :
    Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ) (basisTransitionUnitary j k) (ket j) =
      ket k := by
  ext x
  rw [toEuclideanCLM_ket, WithLp.ofLp_toLp, ket_apply]
  simp only [basisTransitionUnitary, bitwiseXUnitary, permMat_apply, bitXorPerm, Equiv.coe_fn_mk]
  have hfun : (fun i ↦ xor (j i) (xor (j i) (k i))) = k := by
    funext i; cases j i <;> cases k i <;> rfl
  simp only [hfun]

/-- Projector matrix `|j⟩⟨j|` equals `diagonal (Pi.single j 1)`. -/
theorem pureState_ket_eq_diagonal {ι : Type*} [DecidableEq ι] (j : ι) :
    pureState (ket j) = Matrix.diagonal (Pi.single j (1 : ℂ)) := by
  ext a b
  simp only [pureState_apply, ket_apply, Matrix.diagonal_apply, Pi.single_apply]
  by_cases hab : a = b
  · subst hab
    by_cases haj : a = j
    · simp [haj]
    · simp [haj]
  · simp only [hab, ite_false]
    by_cases haj : a = j
    · subst haj
      have hbj : b ≠ a := fun h ↦ hab h.symm
      simp [hbj]
    · simp [haj]

/-- Equation (`main.tex:189`): `|j⟩⟨j| · diag(x) = x_j |j⟩⟨j|`. -/
theorem pureState_ket_mul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (x : ι → ℂ) :
    pureState (ket j) * Matrix.diagonal x = x j • pureState (ket j) := by
  rw [pureState_ket_eq_diagonal, Matrix.diagonal_mul_diagonal]
  ext a b
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hab : a = b
  · subst hab
    by_cases haj : a = j
    · subst haj; simp
    · simp [haj]
  · simp [hab]

/-- Equation (`main.tex:193`): `U(j → k) (c |j⟩⟨j|) U(j → k)ᴴ = c |k⟩⟨k|`. -/
theorem basisTransitionUnitary_conj_pureState {q : ℕ} (j k : Fin q → Bool) (c : ℂ) :
    basisTransitionUnitary j k * (c • pureState (ket j)) * (basisTransitionUnitary j k)ᴴ =
      c • pureState (ket k) := by
  have h1 : ∀ a b : Fin q → Bool,
      (basisTransitionUnitary j k * pureState (ket j) * (basisTransitionUnitary j k)ᴴ) a b =
        pureState (ket k) a b := by
    intro a b
    have hmul : ∀ u : Fin q → Bool, basisTransitionUnitary j k u j = if u = k then 1 else 0 := by
      intro u
      have := congrArg (fun v : EuclideanSpace ℂ (Fin q → Bool) ↦ v.ofLp u)
        (basisTransitionUnitary_ket j k)
      simpa [toEuclideanCLM_ket, ket_apply] using this
    simp only [Matrix.mul_apply, pureState_apply, ket_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j]
      · simp [hmul a, hmul b]
      · intro x _ hx
        simp [hx]
      · intro hmem; exact (hmem (Finset.mem_univ j)).elim
    · intro y _ hy
      have h0 : ∑ x : Fin q → Bool,
          basisTransitionUnitary j k a x *
            ((if x = j then (1 : ℂ) else 0) * star (if y = j then (1 : ℂ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp [hy]
      rw [h0, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ j)).elim
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  ext a b
  exact h1 a b

end BitwiseGates

section DiagonalBlockEncoding

/-- Parallel bitwise CNOT copy permutation `(a, b) ↦ (a ⊕ b, b)` (depth 1). -/
def copyCnotPerm (q : ℕ) : Equiv.Perm ((Fin q → Bool) × (Fin q → Bool)) where
  toFun p := (fun i ↦ xor (p.1 i) (p.2 i), p.2)
  invFun p := (fun i ↦ xor (p.1 i) (p.2 i), p.2)
  left_inv p := by
    rcases p with ⟨a, b⟩
    ext i
    · dsimp only
      cases a i <;> cases b i <;> rfl
    · rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext i
    · dsimp only
      cases a i <;> cases b i <;> rfl
    · rfl

/-- Exact block encoding of `diag(ψ)` from a `q`-qubit state-preparation unitary `U`
satisfying `U |0^q⟩ = ∑ ψ_k |k⟩` (`lemma: diagonal`, Rattew–Rebentrost 2023 Theorem 2,
`main.tex:174-177`). Uses `q` ancilla qubits, 1 call to `U`, and depth-1 parallel CNOTs. -/
def diagonalBlockEncoding (q : ℕ) (U : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    Matrix ((Fin q → Bool) × (Fin q → Bool)) ((Fin q → Bool) × (Fin q → Bool)) ℂ :=
  permMat (copyCnotPerm q) * (U ⊗ₖ (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ))

theorem diagonalBlockEncoding_mem_unitaryGroup {q : ℕ}
    {U : Matrix (Fin q → Bool) (Fin q → Bool) ℂ}
    (hU : U ∈ unitaryGroup (Fin q → Bool) ℂ) :
    diagonalBlockEncoding q U ∈ unitaryGroup ((Fin q → Bool) × (Fin q → Bool)) ℂ :=
  mul_mem (permMat_mem_unitaryGroup (copyCnotPerm q))
    (kronecker_mem_unitaryGroup hU (one_mem _))

/-- Lemma (`lemma: diagonal`, `main.tex:174-177`, Rattew–Rebentrost 2023 Theorem 2):
given a `q`-qubit state-preparation unitary `U` preparing `|ψ⟩ = U |0^q⟩`,
`diagonalBlockEncoding q U` is an exact block encoding of `diag(ψ)`. -/
theorem lemma_diagonal {q : ℕ} {U : Matrix (Fin q → Bool) (Fin q → Bool) ℂ}
    (hU : U ∈ unitaryGroup (Fin q → Bool) ℂ) :
    IsExactBlockEncoding (qubitZero q)
      (Matrix.diagonal
        (Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ) U (ket (qubitZero q))).ofLp)
      (diagonalBlockEncoding q U) where
  unitary := diagonalBlockEncoding_mem_unitaryGroup hU
  block_eq := by
    ext x y
    simp only [topLeftBlock_apply, diagonalBlockEncoding, Matrix.mul_apply, permMat_apply,
      copyCnotPerm, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply,
      toEuclideanCLM_ket, WithLp.ofLp_toLp, Equiv.coe_fn_mk]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single y]
      · have hzero : (fun i ↦ xor (y i) (y i)) = qubitZero q := by
          funext i; cases y i <;> rfl
        by_cases hxy : x = y
        · subst hxy
          simp only [hzero, ite_true, mul_one, one_mul]
        · simp only [hxy, ite_false, Prod.mk.injEq, and_false, zero_mul]
      · intro b _ hb
        simp [hb]
      · intro hmem; exact (hmem (Finset.mem_univ y)).elim
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hby : b = y
      · subst hby
        have hne : (qubitZero q, x) ≠ (fun i ↦ xor (a i) (b i), b) := by
          intro heq
          rcases Prod.mk.inj heq with ⟨h1, _⟩
          apply ha
          funext i
          have hi := congr_fun h1 i
          rw [qubitZero_apply] at hi
          cases ha_i : a i <;> cases hb_i : b i <;> simp [ha_i, hb_i] at hi ⊢
        simp [hne]
      · simp [hby]
    · intro hmem; exact (hmem (Finset.mem_univ y)).elim

/-- Padded version of `diagonalBlockEncoding` matching the exact `q + 3 = log(n) + 3` ancilla
count stated in `lemma: diagonal` (`main.tex:176`). -/
def diagonalBlockEncodingPadded (q : ℕ) (U : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    Matrix (((Fin 3 → Bool) × (Fin q → Bool)) × (Fin q → Bool))
      (((Fin 3 → Bool) × (Fin q → Bool)) × (Fin q → Bool)) ℂ :=
  padAncilla (Fin 3 → Bool) (diagonalBlockEncoding q U)

theorem lemma_diagonal_padded {q : ℕ} {U : Matrix (Fin q → Bool) (Fin q → Bool) ℂ}
    (hU : U ∈ unitaryGroup (Fin q → Bool) ℂ) :
    IsExactBlockEncoding (qubitZero 3, qubitZero q)
      (Matrix.diagonal
        (Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ) U (ket (qubitZero q))).ofLp)
      (diagonalBlockEncodingPadded q U) where
  unitary := padAncilla_mem_unitaryGroup (diagonalBlockEncoding_mem_unitaryGroup hU)
  block_eq := by
    rw [diagonalBlockEncodingPadded, topLeftBlock_padAncilla, (lemma_diagonal hU).block_eq]

/-- General `Fin n` diagonal block encoding from any `n × n` state-preparation unitary `U`
(without restricting `n` to a power of `2`), using subtraction modulo `n` as the copy gate. -/
def copySubPerm (n : ℕ) [NeZero n] : Equiv.Perm (Fin n × Fin n) where
  toFun p := (p.1 - p.2, p.2)
  invFun p := (p.1 + p.2, p.2)
  left_inv p := by rcases p with ⟨a, b⟩; simp
  right_inv p := by rcases p with ⟨a, b⟩; simp

/-- General `Fin n` diagonal block-encoding unitary constructed from a state-preparation unitary
`U` using `copySubPerm n` (`lemma: diagonal` without restricting `n` to a power of `2`). -/
def diagonalBlockEncodingFin (n : ℕ) [NeZero n] (U : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  permMat (copySubPerm n) * (U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))

theorem lemma_diagonal_fin {n : ℕ} [NeZero n] {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ unitaryGroup (Fin n) ℂ) :
    IsExactBlockEncoding (0 : Fin n)
      (Matrix.diagonal (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) U (ket (0 : Fin n))).ofLp)
      (diagonalBlockEncodingFin n U) where
  unitary := mul_mem (permMat_mem_unitaryGroup (copySubPerm n))
    (kronecker_mem_unitaryGroup hU (one_mem _))
  block_eq := by
    ext x y
    simp only [topLeftBlock_apply, diagonalBlockEncodingFin, Matrix.mul_apply, permMat_apply,
      copySubPerm, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply,
      toEuclideanCLM_ket, WithLp.ofLp_toLp, Equiv.coe_fn_mk]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single y]
      · by_cases hxy : x = y
        · subst hxy; simp
        · simp [hxy]
      · intro b _ hb; simp [hb]
      · intro hmem; exact (hmem (Finset.mem_univ y)).elim
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hby : b = y
      · subst hby
        have hne : ((0 : Fin n), x) ≠ (a - b, b) := by
          intro heq
          rcases Prod.mk.inj heq with ⟨h1, _⟩
          exact ha (sub_eq_zero.mp h1.symm)
        simp [hne]
      · simp [hby]
    · intro hmem; exact (hmem (Finset.mem_univ y)).elim

end DiagonalBlockEncoding

section SingleEntry

/-- Exact block encoding of the computational basis projector `|j⟩⟨j|` using `q` ancilla qubits
via `lemma_improveddme` (`pureStateBlockEncoding`) applied to `basisStatePrep j`
(`main.tex:187`). -/
def projectorBlockEncoding {q : ℕ} (j : Fin q → Bool) :
    Matrix ((Fin q → Bool) × (Fin q → Bool)) ((Fin q → Bool) × (Fin q → Bool)) ℂ :=
  pureStateBlockEncoding (basisStatePrep j)

theorem projectorBlockEncoding_exact {q : ℕ} (j : Fin q → Bool) :
    IsExactBlockEncoding (qubitZero q) (pureState (ket j)) (projectorBlockEncoding j) := by
  have h := pureStateBlockEncoding_exact
    (show basisStatePrep j ∈ unitaryGroup (Fin q → Bool) ℂ from bitwiseXUnitary_mem_unitaryGroup j)
    (qubitZero q)
  rw [basisStatePrep_ket_zero] at h
  exact h

/-- Single-ancilla multi-controlled-`X` exact block encoding of `|j⟩⟨j|` on any finite basis `ι`. -/
def projectorBlockEncodingOneAnc {ι : Type*} [DecidableEq ι] (j : ι) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  let σ : Equiv.Perm (Bool × ι) :=
    { toFun := fun p ↦ (if p.2 = j then p.1 else !p.1, p.2)
      invFun := fun p ↦ (if p.2 = j then p.1 else !p.1, p.2)
      left_inv := fun ⟨b, x⟩ ↦ by by_cases h : x = j <;> simp [h]
      right_inv := fun ⟨b, x⟩ ↦ by by_cases h : x = j <;> simp [h] }
  permMat σ

theorem projectorBlockEncodingOneAnc_exact {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    IsExactBlockEncoding false (pureState (ket j)) (projectorBlockEncodingOneAnc j) where
  unitary := permMat_mem_unitaryGroup _
  block_eq := by
    rw [pureState_ket_eq_diagonal]
    ext a b
    simp only [topLeftBlock_apply, projectorBlockEncodingOneAnc, permMat_apply,
      Matrix.diagonal_apply, Pi.single_apply, Equiv.coe_fn_mk]
    by_cases hab : a = b
    · subst hab
      by_cases haj : a = j
      · subst haj; simp
      · simp [haj]
    · have hne : (false, a) ≠ (if b = j then false else !false, b) := by
        intro h; exact hab (Prod.mk.inj h).2
      simp only [hab, hne, ite_false]

/-- Block encoding of the single-entry diagonal matrix `x_j |k⟩⟨k|` from a block encoding `U_X`
of `diag(x)` (`lemma: singleentry`, `main.tex:196-199`). Uses `U_X` once, `projectorBlockEncoding j`
(via `lemma_improveddme`), and conjugation by depth-1 `X`-gate unitary `U(j → k)`. -/
def singleEntryBlockEncoding {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ}
    (U_X : Matrix (α × (Fin q → Bool)) (α × (Fin q → Bool)) ℂ)
    (j k : Fin q → Bool) :
    Matrix (((Fin q → Bool) × α) × (Fin q → Bool))
      (((Fin q → Bool) × α) × (Fin q → Bool)) ℂ :=
  conjBlockEncoding (basisTransitionUnitary j k)
    (prodBlockEncoding (projectorBlockEncoding j) U_X)

/-- Lemma (`lemma: singleentry`, `main.tex:196-199`, exact case):
from an exact block encoding `U_X` of `diag(x)`, produces an exact block encoding of
`x_j |k⟩⟨k|`. -/
theorem lemma_singleentry_exact {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ}
    {z₀ : α} {x : (Fin q → Bool) → ℂ}
    {U_X : Matrix (α × (Fin q → Bool)) (α × (Fin q → Bool)) ℂ}
    (hX : IsExactBlockEncoding z₀ (Matrix.diagonal x) U_X) (j k : Fin q → Bool) :
    IsExactBlockEncoding (qubitZero q, z₀) (x j • pureState (ket k))
      (singleEntryBlockEncoding U_X j k) := by
  have hprod := lemma_product_exact (projectorBlockEncoding_exact j) hX
  rw [pureState_ket_mul_diagonal] at hprod
  have hU : basisTransitionUnitary j k ∈ unitaryGroup (Fin q → Bool) ℂ :=
    bitwiseXUnitary_mem_unitaryGroup (fun i ↦ xor (j i) (k i))
  have hconj := hprod.conj hU
  rw [basisTransitionUnitary_conj_pureState] at hconj
  exact hconj

/-- Lemma (`lemma: singleentry`, `main.tex:196-199`, approximate case):
preserves `ε`-approximation error without amplification. -/
theorem lemma_singleentry_approx {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ}
    {z₀ : α} {ε : ℝ} {x : (Fin q → Bool) → ℂ}
    {U_X : Matrix (α × (Fin q → Bool)) (α × (Fin q → Bool)) ℂ}
    (hX : IsBlockEncoding z₀ 1 ε (Matrix.diagonal x) U_X) (j k : Fin q → Bool) :
    IsBlockEncoding (qubitZero q, z₀) 1 ε (x j • pureState (ket k))
      (singleEntryBlockEncoding U_X j k) := by
  have hprod := lemma_product_approx ((projectorBlockEncoding_exact j).toIsBlockEncoding le_rfl)
    hX zero_le_one
  simp only [mul_one, zero_mul, zero_add, one_mul, pureState_ket_mul_diagonal] at hprod
  have hU : basisTransitionUnitary j k ∈ unitaryGroup (Fin q → Bool) ℂ :=
    bitwiseXUnitary_mem_unitaryGroup (fun i ↦ xor (j i) (k i))
  have hconj := hprod.conj hU
  rw [basisTransitionUnitary_conj_pureState] at hconj
  exact hconj

/-- General finite-index single-entry block encoding using a single ancilla qubit for the projector
and a transposition permutation `Equiv.swap j k` for the transition `|j⟩ ↔ |k⟩`. -/
def singleEntryBlockEncodingGen {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    [DecidableEq ι] (U_X : Matrix (α × ι) (α × ι) ℂ) (j k : ι) :
    Matrix ((Bool × α) × ι) ((Bool × α) × ι) ℂ :=
  conjBlockEncoding (permMat (Equiv.swap j k))
    (prodBlockEncoding (projectorBlockEncodingOneAnc j) U_X)

theorem singleEntryBlockEncodingGen_exact {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    [DecidableEq ι] {z₀ : α} {x : ι → ℂ} {U_X : Matrix (α × ι) (α × ι) ℂ}
    (hX : IsExactBlockEncoding z₀ (Matrix.diagonal x) U_X) (j k : ι) :
    IsExactBlockEncoding (false, z₀) (x j • pureState (ket k))
      (singleEntryBlockEncodingGen U_X j k) := by
  have hprod := lemma_product_exact (projectorBlockEncodingOneAnc_exact j) hX
  rw [pureState_ket_mul_diagonal] at hprod
  have hconj := hprod.conj (permMat_mem_unitaryGroup (Equiv.swap j k))
  have hswap : permMat (Equiv.swap j k) * (x j • pureState (ket j)) *
      (permMat (Equiv.swap j k))ᴴ = x j • pureState (ket k) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    ext a b
    simp only [Matrix.mul_apply, permMat_apply, pureState_apply, ket_apply,
      Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j]
      · simp [Equiv.swap_apply_left]
      · intro u _ hu; simp [hu]
      · intro hmem; exact (hmem (Finset.mem_univ j)).elim
    · intro v _ hv
      have h0 : ∑ u : ι, (if a = Equiv.swap j k u then (1 : ℂ) else 0) *
          ((if u = j then 1 else 0) * star (if v = j then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        simp [hv]
      rw [h0, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ j)).elim
  rw [hswap] at hconj
  exact hconj

end SingleEntry

section HadamardInit

/-- Depth-1 `q`-qubit Hadamard layer `H^{⊗ q}` (`main.tex:669, 696`). -/
noncomputable def hadamardLayer (q : ℕ) :
    Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  piKronecker (fun _ : Fin q ↦ Gate.hadamardMatrix)

theorem hadamardLayer_mem_unitaryGroup (q : ℕ) :
    hadamardLayer q ∈ unitaryGroup (Fin q → Bool) ℂ :=
  piKronecker_mem_unitaryGroup (fun _ ↦ Gate.hadamardMatrix_mem_unitaryGroup)

/-- Equation (`main.tex:669`): `H^{⊗ q} |0^q⟩ = (1 / √(2^q)) ∑_k |k⟩`. -/
theorem hadamardLayer_ket_zero (q : ℕ) (x : Fin q → Bool) :
    (Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ)
      (hadamardLayer q) (ket (qubitZero q))).ofLp x =
      ((Real.sqrt (2 ^ q : ℝ))⁻¹ : ℝ) := by
  rw [toEuclideanCLM_ket, WithLp.ofLp_toLp]
  simp only [hadamardLayer, piKronecker_apply, qubitZero_apply]
  have hentry : ∀ i : Fin q, Gate.hadamardMatrix (x i) false = ((Real.sqrt 2)⁻¹ : ℝ) := by
    intro i
    cases x i <;> simp [Gate.hadamardMatrix]
  simp_rw [hentry]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_cast
  rw [inv_pow]
  congr 1
  clear x hentry
  induction q with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, pow_succ, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by positivity)]

/-- Applying `lemma_diagonal` to `H^{⊗ q}` produces an exact block encoding of
`(1 / √(2^q)) • I_{2^q}` (`main.tex:671`). -/
theorem diagonalBlockEncoding_hadamardLayer (q : ℕ) :
    IsExactBlockEncoding (qubitZero q)
      ((((Real.sqrt (2 ^ q : ℝ))⁻¹ : ℝ) : ℂ) •
        (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ))
      (diagonalBlockEncoding q (hadamardLayer q)) := by
  have h := lemma_diagonal (hadamardLayer_mem_unitaryGroup q)
  have hdiag :
      Matrix.diagonal
        (Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ)
          (hadamardLayer q) (ket (qubitZero q))).ofLp =
      ((((Real.sqrt (2 ^ q : ℝ))⁻¹ : ℝ) : ℂ) •
        (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)) := by
    ext x y
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      hadamardLayer_ket_zero]
    split_ifs <;> simp
  rw [hdiag] at h
  exact h

end HadamardInit

end Papers.arxiv_2412_18309
