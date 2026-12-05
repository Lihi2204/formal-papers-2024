module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lila Cadi Tazi, David Muñoz Ramo, Alex J.
   W. Thom, "Shallow Quantum Scalar Products with Phase Information", arXiv:2411.19072 (v1),
   https://arxiv.org/abs/2411.19072v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Papers.arxiv_2411_19072.SingleQubitGates

import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# Bipartite Qubit Registers, Tensor Embeddings, and Controlled Unitaries

This module formalizes bipartite multi-qubit state embeddings (`tensorQubit`), register-local
unitary lifts (`onLeft`, `onRight`), $1$- and $0$-controlled unitaries (`ctrl1`, `ctrl0`), and the
$0$-control conjugation identity $(X_0 \otimes I) C_1(W) (X_0 \otimes I) = C_0(W)$ used in the
quantum scalar-product circuits of arXiv:2411.19072v1 (`main.tex`).

## Main declarations

- `Papers.arxiv_2411_19072.splitFinAdd`, `Papers.arxiv_2411_19072.tensorQubit`: canonical
  index splitting `Fin (m + n) → Bool` and bipartite multi-qubit tensor product in
  `QubitSpace (m + n)` with algebraic, inner-product, and normalization laws.
- `Papers.arxiv_2411_19072.onLeft`, `Papers.arxiv_2411_19072.onRight`,
  `Papers.arxiv_2411_19072.onLeft_trans_onRight`: unitary lifts $U \otimes I_n$ and $I_m \otimes
  V$, their action on `tensorQubit`, and register-commutation $(U \otimes I)(I \otimes V) =
  (I \otimes V)(U \otimes I)$.
- `Papers.arxiv_2411_19072.ctrl1`, `Papers.arxiv_2411_19072.ctrl0`,
  `Papers.arxiv_2411_19072.zeroControl_eq_conj_pauliX`: $1$- and $0$-controlled unitaries on
  `QubitSpace (1 + n)` and the Nielsen–Chuang $0$-control conjugation lemma.

## Source correspondence

- `main.tex` (`arXiv:2411.19072v1`):
  - Controlled operations $C_1(U)$, $C_0(W) = (X_0 \otimes I) C_1(W) (X_0 \otimes I)$
    (`main.tex:157, 224, 289, 331`, citing `nielsen2010`): `ctrl1`, `ctrl0`,
    `zeroControl_eq_conj_pauliX`

## Formalization Notes

None in this register-embedding module.
-/

public section

namespace Papers.arxiv_2411_19072

open QuantumInformation
open scoped BigOperators InnerProductSpace ComplexOrder

section BipartiteRegisters

/-- Canonical bijection splitting a bitstring on `Fin (m + n)` into prefix (`Fin m`) and suffix
(`Fin n`). -/
def splitFinAdd (m n : ℕ) : (Fin (m + n) → Bool) ≃ (Fin m → Bool) × (Fin n → Bool) where
  toFun z := (fun i ↦ z (Fin.castAdd n i), fun j ↦ z (Fin.natAdd m j))
  invFun p := Fin.append p.1 p.2
  left_inv z := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ j
  right_inv p := by
    ext <;> simp

/-- Evaluating `(splitFinAdd m n).symm` returns `Fin.append`. -/
@[simp] lemma splitFinAdd_symm_apply {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) :
    (splitFinAdd m n).symm (x, y) = Fin.append x y := by
  unfold splitFinAdd; rfl

/-- Evaluating `splitFinAdd m n` on `Fin.append x y`. -/
@[simp] lemma splitFinAdd_append {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) :
    splitFinAdd m n (Fin.append x y) = (x, y) :=
  (splitFinAdd m n).right_inv (x, y)

/-- Tensor product of two multi-qubit state vectors $\psi \in \mathrm{QubitSpace}(m)$ and
$\varphi \in \mathrm{QubitSpace}(n)$ inside $\mathrm{QubitSpace}(m + n)$. -/
noncomputable def tensorQubit {m n : ℕ} (ψ : QubitSpace m) (φ : QubitSpace n) :
    QubitSpace (m + n) :=
  WithLp.toLp 2 (fun z ↦ ψ.ofLp (splitFinAdd m n z).1 * φ.ofLp (splitFinAdd m n z).2)

/-- Coordinate evaluation of `tensorQubit`. -/
@[simp, grind =] lemma tensorQubit_apply {m n : ℕ} (ψ : QubitSpace m) (φ : QubitSpace n)
    (z : Fin (m + n) → Bool) :
    (tensorQubit ψ φ).ofLp z = ψ.ofLp (splitFinAdd m n z).1 * φ.ofLp (splitFinAdd m n z).2 := by
  unfold tensorQubit; rfl

/-- Evaluation of `tensorQubit ψ φ` at a concatenated bitstring `Fin.append x y`. -/
lemma tensorQubit_append {m n : ℕ} (ψ : QubitSpace m) (φ : QubitSpace n)
    (x : Fin m → Bool) (y : Fin n → Bool) :
    (tensorQubit ψ φ).ofLp (Fin.append x y) = ψ.ofLp x * φ.ofLp y := by
  simp [tensorQubit_apply]

/-- Additivity in the left factor of `tensorQubit`. -/
@[simp] lemma tensorQubit_add_left {m n : ℕ} (ψ₁ ψ₂ : QubitSpace m) (φ : QubitSpace n) :
    tensorQubit (ψ₁ + ψ₂) φ = tensorQubit ψ₁ φ + tensorQubit ψ₂ φ := by
  ext z; simp [add_mul]

/-- Additivity in the right factor of `tensorQubit`. -/
@[simp] lemma tensorQubit_add_right {m n : ℕ} (ψ : QubitSpace m) (φ₁ φ₂ : QubitSpace n) :
    tensorQubit ψ (φ₁ + φ₂) = tensorQubit ψ φ₁ + tensorQubit ψ φ₂ := by
  ext z; simp [mul_add]

/-- Subtraction in the left factor of `tensorQubit`. -/
@[simp] lemma tensorQubit_sub_left {m n : ℕ} (ψ₁ ψ₂ : QubitSpace m) (φ : QubitSpace n) :
    tensorQubit (ψ₁ - ψ₂) φ = tensorQubit ψ₁ φ - tensorQubit ψ₂ φ := by
  ext z; simp [sub_mul]

/-- Subtraction in the right factor of `tensorQubit`. -/
@[simp] lemma tensorQubit_sub_right {m n : ℕ} (ψ : QubitSpace m) (φ₁ φ₂ : QubitSpace n) :
    tensorQubit ψ (φ₁ - φ₂) = tensorQubit ψ φ₁ - tensorQubit ψ φ₂ := by
  ext z; simp [mul_sub]

/-- Scalar homogeneity in the left factor of `tensorQubit`. -/
@[simp] lemma tensorQubit_smul_left {m n : ℕ} (c : ℂ) (ψ : QubitSpace m) (φ : QubitSpace n) :
    tensorQubit (c • ψ) φ = c • tensorQubit ψ φ := by
  ext z; simp [mul_assoc]

/-- Scalar homogeneity in the right factor of `tensorQubit`. -/
@[simp] lemma tensorQubit_smul_right {m n : ℕ} (c : ℂ) (ψ : QubitSpace m) (φ : QubitSpace n) :
    tensorQubit ψ (c • φ) = c • tensorQubit ψ φ := by
  ext z; simp [mul_left_comm]

/-- Left zero absorption of `tensorQubit`. -/
@[simp] lemma tensorQubit_zero_left {m n : ℕ} (φ : QubitSpace n) :
    tensorQubit (0 : QubitSpace m) φ = 0 := by
  ext z; simp

/-- Right zero absorption of `tensorQubit`. -/
@[simp] lemma tensorQubit_zero_right {m n : ℕ} (ψ : QubitSpace m) :
    tensorQubit ψ (0 : QubitSpace n) = 0 := by
  ext z; simp

/-- Tensor product of computational basis kets equals the concatenated basis ket. -/
@[simp] lemma tensorQubit_ket {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) :
    tensorQubit (ket x) (ket y) = ket (Fin.append x y) := by
  ext z
  obtain ⟨⟨a, b⟩, rfl⟩ := (splitFinAdd m n).symm.surjective z
  simp only [splitFinAdd_symm_apply, tensorQubit_append, ket_apply]
  by_cases ha : a = x <;> by_cases hb : b = y
  · subst ha; subst hb; simp
  · have hne : Fin.append a b ≠ Fin.append x y := by
      intro h; apply hb
      have := congr_arg (fun f ↦ (splitFinAdd m n f).2) h
      simpa using this
    simp [hb, hne]
  · have hne : Fin.append a b ≠ Fin.append x y := by
      intro h; apply ha
      have := congr_arg (fun f ↦ (splitFinAdd m n f).1) h
      simpa using this
    simp [ha, hne]
  · have hne : Fin.append a b ≠ Fin.append x y := by
      intro h; apply ha
      have := congr_arg (fun f ↦ (splitFinAdd m n f).1) h
      simpa using this
    simp [ha, hne]

/-- Tensor product of all-zero kets $|0\rangle^{\otimes m} \otimes |0\rangle^{\otimes n} =
|0\rangle^{\otimes (m + n)}$. -/
@[simp] lemma tensorQubit_ketZero (m n : ℕ) :
    tensorQubit (ketZero m) (ketZero n) = ketZero (m + n) := by
  rw [ketZero_def, ketZero_def, tensorQubit_ket, ketZero_def]
  congr 1
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [Fin.append_left]
  · simp [Fin.append_right]

/-- Inner product of bipartite tensor states factors as the product of factor inner products. -/
@[simp] lemma inner_tensorQubit {m n : ℕ} (ψ₁ ψ₂ : QubitSpace m) (φ₁ φ₂ : QubitSpace n) :
    ⟪tensorQubit ψ₁ φ₁, tensorQubit ψ₂ φ₂⟫_ℂ = ⟪ψ₁, ψ₂⟫_ℂ * ⟪φ₁, φ₂⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [← Equiv.sum_comp (splitFinAdd m n).symm, Fintype.sum_prod_type]
  simp only [splitFinAdd_symm_apply, tensorQubit_append, map_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Norm of `tensorQubit ψ φ` equals `‖ψ‖ * ‖φ‖`. -/
@[simp] lemma norm_tensorQubit {m n : ℕ} (ψ : QubitSpace m) (φ : QubitSpace n) :
    ‖tensorQubit ψ φ‖ = ‖ψ‖ * ‖φ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow]
  have hc : (‖tensorQubit ψ φ‖ : ℂ) ^ 2 = (‖ψ‖ : ℂ) ^ 2 * (‖φ‖ : ℂ) ^ 2 := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (tensorQubit ψ φ)
    have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ
    have h3 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) φ
    have h123 := inner_tensorQubit ψ ψ φ φ
    rw [h1, h2, h3] at h123
    simpa using h123
  exact Complex.ofReal_injective (by push_cast; exact hc)

/-- Tensor product of normalized states is normalized. -/
lemma isNormalizedState_tensorQubit {m n : ℕ} {ψ : QubitSpace m} {φ : QubitSpace n}
    (hψ : IsNormalizedState ψ) (hφ : IsNormalizedState φ) :
    IsNormalizedState (tensorQubit ψ φ) := by
  rw [isNormalizedState_iff, norm_tensorQubit, hψ.norm_eq_one, hφ.norm_eq_one, one_mul]

/-- Unitary lift $U \otimes I_n$ acting on the left $m$-qubit register of `QubitSpace (m + n)`. -/
noncomputable def onLeft {m n : ℕ} (U : QubitSpace m ≃ₗᵢ[ℂ] QubitSpace m) :
    QubitSpace (m + n) ≃ₗᵢ[ℂ] QubitSpace (m + n) where
  toFun ψ := WithLp.toLp 2 (fun z ↦
    (U (WithLp.toLp 2 fun x ↦ ψ.ofLp (Fin.append x (splitFinAdd m n z).2))).ofLp
      (splitFinAdd m n z).1)
  invFun ψ := WithLp.toLp 2 (fun z ↦
    (U.symm (WithLp.toLp 2 fun x ↦ ψ.ofLp (Fin.append x (splitFinAdd m n z).2))).ofLp
      (splitFinAdd m n z).1)
  map_add' ψ₁ ψ₂ := by
    ext z
    change (U (WithLp.toLp 2 (fun x ↦ ψ₁.ofLp (Fin.append x (splitFinAdd m n z).2)) +
      WithLp.toLp 2 (fun x ↦ ψ₂.ofLp (Fin.append x (splitFinAdd m n z).2)))).ofLp
        (splitFinAdd m n z).1 = _
    rw [map_add]; rfl
  map_smul' c ψ := by
    ext z
    change (U (c • WithLp.toLp 2 (fun x ↦ ψ.ofLp (Fin.append x (splitFinAdd m n z).2)))).ofLp
      (splitFinAdd m n z).1 = _
    rw [map_smul]; rfl
  left_inv ψ := by
    ext z
    have hs : (WithLp.toLp 2 fun x ↦
        (U (WithLp.toLp 2 fun x' ↦ ψ.ofLp (Fin.append x' (splitFinAdd m n z).2))).ofLp x) =
        U (WithLp.toLp 2 fun x' ↦ ψ.ofLp (Fin.append x' (splitFinAdd m n z).2)) := by
      ext x; rfl
    have hz : Fin.append (splitFinAdd m n z).1 (splitFinAdd m n z).2 = z := by
      rw [← splitFinAdd_symm_apply]; exact (splitFinAdd m n).symm_apply_apply z
    change (U.symm (WithLp.toLp 2 fun x ↦ _)).ofLp (splitFinAdd m n z).1 = ψ.ofLp z
    simp only [splitFinAdd_append]
    rw [show (WithLp.toLp 2 fun x ↦ (U (WithLp.toLp 2 fun x' ↦
        ψ.ofLp (Fin.append x' (splitFinAdd m n z).2))).ofLp x) =
        U (WithLp.toLp 2 fun x' ↦ ψ.ofLp (Fin.append x' (splitFinAdd m n z).2)) from hs]
    rw [U.symm_apply_apply]
    change ψ.ofLp (Fin.append (splitFinAdd m n z).1 (splitFinAdd m n z).2) = ψ.ofLp z
    rw [hz]
  right_inv ψ := by
    ext z
    have hs : (WithLp.toLp 2 fun x ↦
        (U.symm (WithLp.toLp 2 fun x' ↦ ψ.ofLp (Fin.append x' (splitFinAdd m n z).2))).ofLp x) =
        U.symm (WithLp.toLp 2 fun x' ↦ ψ.ofLp (Fin.append x' (splitFinAdd m n z).2)) := by
      ext x; rfl
    have hz : Fin.append (splitFinAdd m n z).1 (splitFinAdd m n z).2 = z := by
      rw [← splitFinAdd_symm_apply]; exact (splitFinAdd m n).symm_apply_apply z
    change (U (WithLp.toLp 2 fun x ↦ _)).ofLp (splitFinAdd m n z).1 = ψ.ofLp z
    simp only [splitFinAdd_append]
    rw [show (WithLp.toLp 2 fun x ↦ (U.symm (WithLp.toLp 2 fun x' ↦
        ψ.ofLp (Fin.append x' (splitFinAdd m n z).2))).ofLp x) =
        U.symm (WithLp.toLp 2 fun x' ↦ ψ.ofLp (Fin.append x' (splitFinAdd m n z).2)) from hs]
    rw [U.apply_symm_apply]
    change ψ.ofLp (Fin.append (splitFinAdd m n z).1 (splitFinAdd m n z).2) = ψ.ofLp z
    rw [hz]
  norm_map' ψ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (splitFinAdd m n).symm,
      ← Equiv.sum_comp (splitFinAdd m n).symm, Fintype.sum_prod_type_right,
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have h := EuclideanSpace.norm_sq_eq (U (WithLp.toLp 2 fun x ↦ ψ.ofLp (Fin.append x y)))
    rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq] at h
    simpa [splitFinAdd_symm_apply, splitFinAdd_append] using h.symm

/-- Unitary lift $I_m \otimes V$ acting on the right $n$-qubit register of `QubitSpace (m + n)`. -/
noncomputable def onRight {m n : ℕ} (V : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    QubitSpace (m + n) ≃ₗᵢ[ℂ] QubitSpace (m + n) where
  toFun ψ := WithLp.toLp 2 (fun z ↦
    (V (WithLp.toLp 2 fun y ↦ ψ.ofLp (Fin.append (splitFinAdd m n z).1 y))).ofLp
      (splitFinAdd m n z).2)
  invFun ψ := WithLp.toLp 2 (fun z ↦
    (V.symm (WithLp.toLp 2 fun y ↦ ψ.ofLp (Fin.append (splitFinAdd m n z).1 y))).ofLp
      (splitFinAdd m n z).2)
  map_add' ψ₁ ψ₂ := by
    ext z
    change (V (WithLp.toLp 2 (fun y ↦ ψ₁.ofLp (Fin.append (splitFinAdd m n z).1 y)) +
      WithLp.toLp 2 (fun y ↦ ψ₂.ofLp (Fin.append (splitFinAdd m n z).1 y)))).ofLp
        (splitFinAdd m n z).2 = _
    rw [map_add]; rfl
  map_smul' c ψ := by
    ext z
    change (V (c • WithLp.toLp 2 (fun y ↦ ψ.ofLp (Fin.append (splitFinAdd m n z).1 y)))).ofLp
      (splitFinAdd m n z).2 = _
    rw [map_smul]; rfl
  left_inv ψ := by
    ext z
    have hs : (WithLp.toLp 2 fun y ↦
        (V (WithLp.toLp 2 fun y' ↦ ψ.ofLp (Fin.append (splitFinAdd m n z).1 y'))).ofLp y) =
        V (WithLp.toLp 2 fun y' ↦ ψ.ofLp (Fin.append (splitFinAdd m n z).1 y')) := by
      ext y; rfl
    have hz : Fin.append (splitFinAdd m n z).1 (splitFinAdd m n z).2 = z := by
      rw [← splitFinAdd_symm_apply]; exact (splitFinAdd m n).symm_apply_apply z
    change (V.symm (WithLp.toLp 2 fun y ↦ _)).ofLp (splitFinAdd m n z).2 = ψ.ofLp z
    simp only [splitFinAdd_append]
    rw [show (WithLp.toLp 2 fun y ↦ (V (WithLp.toLp 2 fun y' ↦
        ψ.ofLp (Fin.append (splitFinAdd m n z).1 y'))).ofLp y) =
        V (WithLp.toLp 2 fun y' ↦ ψ.ofLp (Fin.append (splitFinAdd m n z).1 y')) from hs]
    rw [V.symm_apply_apply]
    change ψ.ofLp (Fin.append (splitFinAdd m n z).1 (splitFinAdd m n z).2) = ψ.ofLp z
    rw [hz]
  right_inv ψ := by
    ext z
    have hs : (WithLp.toLp 2 fun y ↦
        (V.symm (WithLp.toLp 2 fun y' ↦ ψ.ofLp (Fin.append (splitFinAdd m n z).1 y'))).ofLp y) =
        V.symm (WithLp.toLp 2 fun y' ↦ ψ.ofLp (Fin.append (splitFinAdd m n z).1 y')) := by
      ext y; rfl
    have hz : Fin.append (splitFinAdd m n z).1 (splitFinAdd m n z).2 = z := by
      rw [← splitFinAdd_symm_apply]; exact (splitFinAdd m n).symm_apply_apply z
    change (V (WithLp.toLp 2 fun y ↦ _)).ofLp (splitFinAdd m n z).2 = ψ.ofLp z
    simp only [splitFinAdd_append]
    rw [show (WithLp.toLp 2 fun y ↦ (V.symm (WithLp.toLp 2 fun y' ↦
        ψ.ofLp (Fin.append (splitFinAdd m n z).1 y'))).ofLp y) =
        V.symm (WithLp.toLp 2 fun y' ↦ ψ.ofLp (Fin.append (splitFinAdd m n z).1 y')) from hs]
    rw [V.apply_symm_apply]
    change ψ.ofLp (Fin.append (splitFinAdd m n z).1 (splitFinAdd m n z).2) = ψ.ofLp z
    rw [hz]
  norm_map' ψ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (splitFinAdd m n).symm,
      ← Equiv.sum_comp (splitFinAdd m n).symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h := EuclideanSpace.norm_sq_eq (V (WithLp.toLp 2 fun y ↦ ψ.ofLp (Fin.append x y)))
    rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq] at h
    simpa [splitFinAdd_symm_apply, splitFinAdd_append] using h.symm

/-- Action of `onLeft U` on a product state `tensorQubit ψ φ`. -/
@[simp] lemma onLeft_tensorQubit {m n : ℕ} (U : QubitSpace m ≃ₗᵢ[ℂ] QubitSpace m)
    (ψ : QubitSpace m) (φ : QubitSpace n) :
    onLeft U (tensorQubit ψ φ) = tensorQubit (U ψ) φ := by
  ext z
  have hslice : (WithLp.toLp 2 fun x ↦
      (tensorQubit ψ φ).ofLp (Fin.append x (splitFinAdd m n z).2)) =
      φ.ofLp (splitFinAdd m n z).2 • ψ := by
    ext x; simp [mul_comm]
  change (U (WithLp.toLp 2 fun x ↦ (tensorQubit ψ φ).ofLp
    (Fin.append x (splitFinAdd m n z).2))).ofLp (splitFinAdd m n z).1 = _
  rw [hslice, map_smul, PiLp.smul_apply, smul_eq_mul, tensorQubit_apply, mul_comm]

/-- Action of `onRight V` on a product state `tensorQubit ψ φ`. -/
@[simp] lemma onRight_tensorQubit {m n : ℕ} (V : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
    (ψ : QubitSpace m) (φ : QubitSpace n) :
    onRight V (tensorQubit ψ φ) = tensorQubit ψ (V φ) := by
  ext z
  have hslice : (WithLp.toLp 2 fun y ↦
      (tensorQubit ψ φ).ofLp (Fin.append (splitFinAdd m n z).1 y)) =
      ψ.ofLp (splitFinAdd m n z).1 • φ := by
    ext y; simp
  change (V (WithLp.toLp 2 fun y ↦ (tensorQubit ψ φ).ofLp
    (Fin.append (splitFinAdd m n z).1 y))).ofLp (splitFinAdd m n z).2 = _
  rw [hslice, map_smul, PiLp.smul_apply, smul_eq_mul, tensorQubit_apply]

/-- Symmetrization of `onLeft`. -/
@[simp] lemma onLeft_symm {m n : ℕ} (U : QubitSpace m ≃ₗᵢ[ℂ] QubitSpace m) :
    (onLeft (n := n) U).symm = onLeft U.symm := by
  unfold onLeft; rfl

/-- Symmetrization of `onRight`. -/
@[simp] lemma onRight_symm {m n : ℕ} (V : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    (onRight (m := m) V).symm = onRight V.symm := by
  unfold onRight; rfl

/-- Composition of left lifts. -/
@[simp] lemma onLeft_trans {m n : ℕ} (U₁ U₂ : QubitSpace m ≃ₗᵢ[ℂ] QubitSpace m) :
    (onLeft (n := n) U₁).trans (onLeft U₂) = onLeft (U₁.trans U₂) := by
  ext ψ z
  simp only [LinearIsometryEquiv.trans_apply]
  change (U₂ (WithLp.toLp 2 fun x ↦ (onLeft U₁ ψ).ofLp
    (Fin.append x (splitFinAdd m n z).2))).ofLp (splitFinAdd m n z).1 = _
  have hslice : (WithLp.toLp 2 fun x ↦ (onLeft U₁ ψ).ofLp (Fin.append x (splitFinAdd m n z).2)) =
      U₁ (WithLp.toLp 2 fun x ↦ ψ.ofLp (Fin.append x (splitFinAdd m n z).2)) := by
    ext x
    change (U₁ (WithLp.toLp 2 fun x' ↦ ψ.ofLp (Fin.append x' _))).ofLp _ = _
    simp [splitFinAdd_append]
  rw [hslice]; rfl

/-- Composition of right lifts. -/
@[simp] lemma onRight_trans {m n : ℕ} (V₁ V₂ : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    (onRight (m := m) V₁).trans (onRight V₂) = onRight (V₁.trans V₂) := by
  ext ψ z
  simp only [LinearIsometryEquiv.trans_apply]
  change (V₂ (WithLp.toLp 2 fun y ↦ (onRight V₁ ψ).ofLp
    (Fin.append (splitFinAdd m n z).1 y))).ofLp (splitFinAdd m n z).2 = _
  have hslice : (WithLp.toLp 2 fun y ↦ (onRight V₁ ψ).ofLp (Fin.append (splitFinAdd m n z).1 y)) =
      V₁ (WithLp.toLp 2 fun y ↦ ψ.ofLp (Fin.append (splitFinAdd m n z).1 y)) := by
    ext y
    change (V₁ (WithLp.toLp 2 fun y' ↦ ψ.ofLp (Fin.append _ y'))).ofLp _ = _
    simp [splitFinAdd_append]
  rw [hslice]; rfl

/-- Left and right register lifts commute. -/
lemma onLeft_trans_onRight {m n : ℕ} (U : QubitSpace m ≃ₗᵢ[ℂ] QubitSpace m)
    (V : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    (onLeft U).trans (onRight V) = (onRight V).trans (onLeft U) := by
  refine LinearIsometryEquiv.ext fun ψ ↦ ?_
  have hsum_ofLp : ∀ {ι : Type} (s : Finset ι) (g : ι → QubitSpace (m + n))
      (w : Fin (m + n) → Bool),
      (∑ i ∈ s, g i).ofLp w = ∑ i ∈ s, (g i).ofLp w := by
    intro ι s g w
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [Finset.sum_insert hi, ih]
  have hψ : ψ = ∑ x : Fin m → Bool, ∑ y : Fin n → Bool,
      ψ.ofLp (Fin.append x y) • tensorQubit (ket x) (ket y) := by
    ext w
    obtain ⟨⟨a, b⟩, rfl⟩ := (splitFinAdd m n).symm.surjective w
    simp only [splitFinAdd_symm_apply]
    rw [hsum_ofLp]
    simp_rw [hsum_ofLp]
    simp only [PiLp.smul_apply, smul_eq_mul, tensorQubit_ket, ket_apply]
    symm
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'
        have hne : Fin.append a b ≠ Fin.append a b' := fun h ↦ hb' (by
          have := congr_arg (fun f ↦ (splitFinAdd m n f).2) h
          simpa using this.symm)
        simp [hne]
      · simp
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b' _ ↦ ?_
      have hne : Fin.append a b ≠ Fin.append a' b' := fun h ↦ ha' (by
        have := congr_arg (fun f ↦ (splitFinAdd m n f).1) h
        simpa using this.symm)
      simp [hne]
    · simp
  conv_lhs => rw [hψ]
  conv_rhs => rw [hψ]
  simp only [map_sum, map_smul, LinearIsometryEquiv.trans_apply, onLeft_tensorQubit,
    onRight_tensorQubit]

end BipartiteRegisters

section ControlledOperations

/-- $1$-controlled unitary $C_1(U)$ on `QubitSpace (1 + n)`: applies $U$ to the $n$-qubit target
register when the ancilla qubit is $|1\rangle$, and acts as identity on $|0\rangle$. -/
noncomputable def ctrl1 {n : ℕ} (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    QubitSpace (1 + n) ≃ₗᵢ[ℂ] QubitSpace (1 + n) where
  toFun ψ := WithLp.toLp 2 (fun z ↦
    if (splitFinAdd 1 n z).1 0 then
      (U (WithLp.toLp 2 fun y ↦ ψ.ofLp (Fin.append ![true] y))).ofLp (splitFinAdd 1 n z).2
    else ψ.ofLp z)
  invFun ψ := WithLp.toLp 2 (fun z ↦
    if (splitFinAdd 1 n z).1 0 then
      (U.symm (WithLp.toLp 2 fun y ↦ ψ.ofLp (Fin.append ![true] y))).ofLp (splitFinAdd 1 n z).2
    else ψ.ofLp z)
  map_add' ψ₁ ψ₂ := by
    ext z
    by_cases hc : (splitFinAdd 1 n z).1 0 = true
    · simp only [hc, ↓reduceIte, PiLp.add_apply]
      change (U (WithLp.toLp 2 (fun y ↦ ψ₁.ofLp (Fin.append ![true] y)) +
        WithLp.toLp 2 (fun y ↦ ψ₂.ofLp (Fin.append ![true] y)))).ofLp
          (splitFinAdd 1 n z).2 = _
      rw [map_add]; rfl
    · simp [hc]
  map_smul' c ψ := by
    ext z
    by_cases hc : (splitFinAdd 1 n z).1 0 = true
    · simp only [hc, ↓reduceIte, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
      change (U (c • WithLp.toLp 2 (fun y ↦ ψ.ofLp (Fin.append ![true] y)))).ofLp
        (splitFinAdd 1 n z).2 = _
      rw [map_smul]; rfl
    · simp [hc]
  left_inv ψ := by
    ext z
    by_cases hc : (splitFinAdd 1 n z).1 0 = true
    · simp only [hc, ↓reduceIte]
      have h1 : (splitFinAdd 1 n z).1 = ![true] := by
        ext i; fin_cases i; exact hc
      have hslice : (WithLp.toLp 2 fun y ↦
          if (splitFinAdd 1 n (Fin.append ![true] y)).1 0 then
            (U (WithLp.toLp 2 fun y' ↦ ψ.ofLp (Fin.append ![true] y'))).ofLp
              (splitFinAdd 1 n (Fin.append ![true] y)).2
          else ψ.ofLp (Fin.append ![true] y)) =
          U (WithLp.toLp 2 fun y' ↦ ψ.ofLp (Fin.append ![true] y')) := by
        ext y; simp [splitFinAdd_append]
      change (U.symm (WithLp.toLp 2 fun y ↦ _)).ofLp (splitFinAdd 1 n z).2 = ψ.ofLp z
      rw [hslice, U.symm_apply_apply]
      have hz : Fin.append ![true] (splitFinAdd 1 n z).2 = z := by
        rw [← h1, ← splitFinAdd_symm_apply]; exact (splitFinAdd 1 n).symm_apply_apply z
      change ψ.ofLp (Fin.append ![true] (splitFinAdd 1 n z).2) = ψ.ofLp z
      rw [hz]
    · simp [hc]
  right_inv ψ := by
    ext z
    by_cases hc : (splitFinAdd 1 n z).1 0 = true
    · simp only [hc, ↓reduceIte]
      have h1 : (splitFinAdd 1 n z).1 = ![true] := by
        ext i; fin_cases i; exact hc
      have hslice : (WithLp.toLp 2 fun y ↦
          if (splitFinAdd 1 n (Fin.append ![true] y)).1 0 then
            (U.symm (WithLp.toLp 2 fun y' ↦ ψ.ofLp (Fin.append ![true] y'))).ofLp
              (splitFinAdd 1 n (Fin.append ![true] y)).2
          else ψ.ofLp (Fin.append ![true] y)) =
          U.symm (WithLp.toLp 2 fun y' ↦ ψ.ofLp (Fin.append ![true] y')) := by
        ext y; simp [splitFinAdd_append]
      change (U (WithLp.toLp 2 fun y ↦ _)).ofLp (splitFinAdd 1 n z).2 = ψ.ofLp z
      rw [hslice, U.apply_symm_apply]
      have hz : Fin.append ![true] (splitFinAdd 1 n z).2 = z := by
        rw [← h1, ← splitFinAdd_symm_apply]; exact (splitFinAdd 1 n).symm_apply_apply z
      change ψ.ofLp (Fin.append ![true] (splitFinAdd 1 n z).2) = ψ.ofLp z
      rw [hz]
    · simp [hc]
  norm_map' ψ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (splitFinAdd 1 n).symm,
      ← Equiv.sum_comp (splitFinAdd 1 n).symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hsplit : ∀ (f : (Fin 1 → Bool) → ℝ),
        (∑ a : Fin 1 → Bool, f a) = f ![false] + f ![true] := by
      intro f
      have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {![false], ![true]} := by
        ext a; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases ha : a 0
        · left; ext i; fin_cases i; exact ha
        · right; ext i; fin_cases i; exact ha
      have hne : (![false] : Fin 1 → Bool) ≠ ![true] := by
        intro h; have := congr_fun h 0; simp at this
      rw [huniv, Finset.sum_pair hne]
    rw [hsplit, hsplit]
    congr 1
    have h := EuclideanSpace.norm_sq_eq (U (WithLp.toLp 2 fun y ↦ ψ.ofLp (Fin.append ![true] y)))
    rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq] at h
    simpa [splitFinAdd_symm_apply, splitFinAdd_append] using h.symm

/-- $0$-controlled unitary $C_0(U)$ on `QubitSpace (1 + n)`: applies $U$ to the $n$-qubit target
register when the ancilla qubit is $|0\rangle$, and acts as identity on $|1\rangle$. -/
noncomputable def ctrl0 {n : ℕ} (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    QubitSpace (1 + n) ≃ₗᵢ[ℂ] QubitSpace (1 + n) :=
  (onLeft xGate).trans ((ctrl1 U).trans (onLeft xGate))

/-- Conjugating $C_1(W)$ on both sides by $X_0 \otimes I_n$ produces $C_0(W)$
(`nielsen2010`, `main.tex:331`). -/
lemma zeroControl_eq_conj_pauliX {n : ℕ} (W : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    ctrl0 W = (onLeft xGate).trans ((ctrl1 W).trans (onLeft xGate)) := by
  unfold ctrl0; rfl

/-- Action of `ctrl1 U` on $|0\rangle \otimes \psi$: leaves the state unchanged. -/
@[simp] lemma ctrl1_tensorQubit_ket0 {n : ℕ} (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
    (ψ : QubitSpace n) :
    ctrl1 U (tensorQubit ket0 ψ) = tensorQubit ket0 ψ := by
  ext z
  by_cases hc : (splitFinAdd 1 n z).1 0 = true
  · have h0 : ket0.ofLp (splitFinAdd 1 n z).1 = 0 := by
      simp only [ket0_def, ket_apply]
      split_ifs with heq
      · exfalso; rw [heq] at hc; simp at hc
      · rfl
    have hfalse : ket0.ofLp ![true] = 0 := by
      simp only [ket0_def, ket_apply]
      split_ifs with heq
      · exact absurd (congr_fun heq 0) (by decide)
      · rfl
    have hzero : (WithLp.toLp 2 fun y ↦ (tensorQubit ket0 ψ).ofLp (Fin.append ![true] y)) = 0 := by
      ext y; simp [hfalse]
    change (if (splitFinAdd 1 n z).1 0 then
        (U (WithLp.toLp 2 fun y ↦ (tensorQubit ket0 ψ).ofLp (Fin.append ![true] y))).ofLp
          (splitFinAdd 1 n z).2
      else (tensorQubit ket0 ψ).ofLp z) = _
    rw [hzero, map_zero]
    simp [hc, h0]
  · change (if (splitFinAdd 1 n z).1 0 then _ else _) = _
    simp [hc]

/-- Action of `ctrl1 U` on $|1\rangle \otimes \psi$: applies $U$ to $\psi$. -/
@[simp] lemma ctrl1_tensorQubit_ket1 {n : ℕ} (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
    (ψ : QubitSpace n) :
    ctrl1 U (tensorQubit ket1 ψ) = tensorQubit ket1 (U ψ) := by
  ext z
  by_cases hc : (splitFinAdd 1 n z).1 0 = true
  · have h1 : (splitFinAdd 1 n z).1 = ![true] := by
      ext i; fin_cases i; exact hc
    have hslice : (WithLp.toLp 2 fun y ↦
        (tensorQubit ket1 ψ).ofLp (Fin.append ![true] y)) = ψ := by
      ext y; simp [ket1_def]
    change (if (splitFinAdd 1 n z).1 0 then
        (U (WithLp.toLp 2 fun y ↦ (tensorQubit ket1 ψ).ofLp (Fin.append ![true] y))).ofLp
          (splitFinAdd 1 n z).2
      else (tensorQubit ket1 ψ).ofLp z) = _
    rw [hslice]
    simp [hc, h1, ket1_def]
  · have h1 : ket1.ofLp (splitFinAdd 1 n z).1 = 0 := by
      simp only [ket1_def, ket_apply]
      split_ifs with heq
      · exfalso; rw [heq] at hc; simp at hc
      · rfl
    change (if (splitFinAdd 1 n z).1 0 then _ else _) = _
    simp [hc, h1]

/-- Action of `ctrl0 U` on $|0\rangle \otimes \psi$: applies $U$ to $\psi$. -/
@[simp] lemma ctrl0_tensorQubit_ket0 {n : ℕ} (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
    (ψ : QubitSpace n) :
    ctrl0 U (tensorQubit ket0 ψ) = tensorQubit ket0 (U ψ) := by
  simp [ctrl0]

/-- Action of `ctrl0 U` on $|1\rangle \otimes \psi$: leaves the state unchanged. -/
@[simp] lemma ctrl0_tensorQubit_ket1 {n : ℕ} (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
    (ψ : QubitSpace n) :
    ctrl0 U (tensorQubit ket1 ψ) = tensorQubit ket1 ψ := by
  simp [ctrl0]

end ControlledOperations

end Papers.arxiv_2411_19072

end
