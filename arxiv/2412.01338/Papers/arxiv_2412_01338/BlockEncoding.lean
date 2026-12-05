module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Deka, Emil Zak, "Simultaneously
   optimizing symmetry shifts and tensor factorizations for cost-efficient Fault-Tolerant
   Quantum Simulations of electronic Hamiltonians", arXiv:2412.01338,
   https://arxiv.org/abs/2412.01338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import CslibFrontier.Foundations.Quantum.Pauli
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block Encodings of Quantum Operators (Section 2.2, Proposition 1)

This module formalizes block encodings of `m`-qubit operators (`2^m × 2^m` complex matrices)
and the elementary block-encoding operations of Proposition 1 (`prop:block-encodings`,
`main.tex` lines 367–385) from `arXiv:2412.01338`.

## Main definitions

* `Papers.arxiv_2412_01338.QubitState`: computational basis states `Fin m → Bool` of `m` qubits.
* `Papers.arxiv_2412_01338.QubitOp`: operators `Matrix (QubitState m) (QubitState m) ℂ`.
* `Papers.arxiv_2412_01338.ancillaIsometry`: the isometric embedding `I ⊗ |0^a⟩`.
* `Papers.arxiv_2412_01338.ancillaReflect`: the ancilla reflection `2 (I ⊗ |0^a⟩⟨0^a|) - I`.
* `Papers.arxiv_2412_01338.IsBlockEncoding` and `Papers.arxiv_2412_01338.IsBlockEncodable`:
  block encoding of an `m`-qubit matrix inside a unitary on `m + a` qubits.
* `Papers.arxiv_2412_01338.chebyshevT2Unitary`: the reflection-sandwich unitary `Uᴴ * R * U`.
* `Papers.arxiv_2412_01338.nonHermitianCounterexample`: a `2 × 2` real orthogonal matrix
  showing Proposition 1(ii) fails without Hermiticity of `A`.

## Main results

* `Papers.arxiv_2412_01338.isBlockEncoding_self` and
  `Papers.arxiv_2412_01338.isBlockEncodable_of_mem_unitaryGroup`: Proposition 1(iii).
* `Papers.arxiv_2412_01338.isBlockEncoding_chebyshevT2_of_isHermitian`,
  `Papers.arxiv_2412_01338.isBlockEncoding_chebyshevT2_of_unitary_isHermitian`, and
  `Papers.arxiv_2412_01338.isBlockEncodable_chebyshevT2`: Proposition 1(ii) (sharply repaired
  with `A.IsHermitian`).
* `Papers.arxiv_2412_01338.not_isBlockEncodable_chebyshevT2_counterexample`: counterexample to
  the literal unguarded statement of Proposition 1(ii) for non-Hermitian `A`.
* `Papers.arxiv_2412_01338.isBlockEncodable_linearCombination`: Proposition 1(i) (LCU block
  encoding of `(∑ |α_j|)⁻¹ ∑ α_j A_j`).

## Formalization notes

* Equation (`eq:block-encoding`, line 370) writes `(|0...0⟩ ⊗ I) U (⟨0...0| ⊗ I) = A` with
  bra/ket reversed; matrix dimensions require `(⟨0...0| ⊗ I) U (|0...0⟩ ⊗ I) = A`. Ordering the
  `a` ancilla qubits after the `m` system qubits (`Fin (m + a) → Bool`) avoids casts for `a = 0`
  and agrees with the ancilla-first convention up to a qubit-permutation unitary.
* Proposition 1(ii) (line 380) omits the hypothesis that `A` is Hermitian; for the unitary matrix
  `A = [[0, 1], [-1, 0]]`, `2 A² - I = -3 I` has operator norm `3 > 1` and admits no block
  encoding. Under `A.IsHermitian` (which holds everywhere Proposition 1(ii) is applied in the
  paper), `Uᴴ * ancillaReflect m a * U` block-encodes `2 A² - I`.
-/

public section

namespace Papers.arxiv_2412_01338

open scoped Matrix ComplexConjugate

/-- Computational basis states of `m` qubits (`|b₀ ... b_{m-1}⟩` with `false = 0`, `true = 1`). -/
abbrev QubitState (m : ℕ) := Fin m → Bool

/-- Linear operators on an `m`-qubit Hilbert space (`2^m × 2^m` complex matrices). -/
abbrev QubitOp (m : ℕ) := Matrix (QubitState m) (QubitState m) ℂ

/-- The all-zero computational basis state `|0^a⟩` on `a` ancilla qubits. -/
def zeroAncilla (a : ℕ) : QubitState a := fun _ ↦ false

/-- Evaluation of `zeroAncilla`. -/
@[simp]
theorem zeroAncilla_apply (a : ℕ) (i : Fin a) : zeroAncilla a i = false := by
  simp [zeroAncilla]

/-- The isometric embedding `|x⟩ ↦ |x⟩ ⊗ |0^a⟩` from `m` system qubits into `m + a` qubits. -/
def ancillaIsometry (m a : ℕ) : Matrix (QubitState (m + a)) (QubitState m) ℂ :=
  Matrix.of fun q x ↦ if q = Fin.append x (zeroAncilla a) then 1 else 0

/-- Entry evaluation of `ancillaIsometry`. -/
@[simp]
theorem ancillaIsometry_apply (m a : ℕ) (q : QubitState (m + a)) (x : QubitState m) :
    ancillaIsometry m a q x = if q = Fin.append x (zeroAncilla a) then 1 else 0 := by
  simp [ancillaIsometry]

private theorem fin_append_injective_left {m a : ℕ} (y : QubitState a) :
    Function.Injective (fun x : QubitState m ↦ Fin.append x y) := by
  intro x₁ x₂ h
  funext i
  have hi := congrFun h (Fin.castAdd a i)
  simpa [Fin.append_left] using hi

/-- The ancilla embedding is an isometry: `Vᴴ V = I`. -/
theorem conjTranspose_ancillaIsometry_mul (m a : ℕ) :
    (ancillaIsometry m a)ᴴ * ancillaIsometry m a = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ancillaIsometry_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.append y (zeroAncilla a))]
  · by_cases hxy : x = y
    · subst hxy; simp
    · have hne : Fin.append y (zeroAncilla a) ≠ Fin.append x (zeroAncilla a) :=
        fun h ↦ hxy (fin_append_injective_left (zeroAncilla a) h).symm
      simp [hxy, hne]
  · intro q _ hq
    simp [hq]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Compression by `ancillaIsometry` extracts the `|0^a⟩`-ancilla submatrix of `U`. -/
theorem compress_ancillaIsometry_apply {m a : ℕ} (U : QubitOp (m + a))
    (x y : QubitState m) :
    ((ancillaIsometry m a)ᴴ * U * ancillaIsometry m a) x y =
      U (Fin.append x (zeroAncilla a)) (Fin.append y (zeroAncilla a)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ancillaIsometry_apply]
  rw [Finset.sum_eq_single (Fin.append y (zeroAncilla a))]
  · rw [Finset.sum_eq_single (Fin.append x (zeroAncilla a))]
    · simp
    · intro q _ hq; simp [hq]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro q _ hq; simp [hq]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Orthogonal projector `I ⊗ |0^a⟩⟨0^a|` onto the zero-ancilla subspace. -/
def ancillaProjZero (m a : ℕ) : QubitOp (m + a) :=
  ancillaIsometry m a * (ancillaIsometry m a)ᴴ

/-- `ancillaProjZero` is Hermitian. -/
theorem ancillaProjZero_isHermitian (m a : ℕ) : (ancillaProjZero m a).IsHermitian := by
  rw [Matrix.IsHermitian, ancillaProjZero, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

/-- `ancillaProjZero` is idempotent. -/
theorem ancillaProjZero_mul_self (m a : ℕ) :
    ancillaProjZero m a * ancillaProjZero m a = ancillaProjZero m a := by
  calc ancillaProjZero m a * ancillaProjZero m a
      = ancillaIsometry m a * ((ancillaIsometry m a)ᴴ * ancillaIsometry m a) *
          (ancillaIsometry m a)ᴴ := by simp [ancillaProjZero, Matrix.mul_assoc]
    _ = ancillaProjZero m a := by
        rw [conjTranspose_ancillaIsometry_mul, Matrix.mul_one]; rfl

/-- The reflection `R = 2 (I ⊗ |0^a⟩⟨0^a|) - I` about the zero-ancilla subspace. -/
def ancillaReflect (m a : ℕ) : QubitOp (m + a) :=
  (2 : ℂ) • ancillaProjZero m a - 1

/-- `ancillaReflect` is Hermitian. -/
theorem ancillaReflect_isHermitian (m a : ℕ) : (ancillaReflect m a).IsHermitian := by
  rw [Matrix.IsHermitian, ancillaReflect, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, (ancillaProjZero_isHermitian m a).eq]
  simp

/-- `ancillaReflect` squares to the identity. -/
theorem ancillaReflect_mul_self (m a : ℕ) :
    ancillaReflect m a * ancillaReflect m a = 1 := by
  simp only [ancillaReflect, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, ancillaProjZero_mul_self]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `ancillaReflect` is unitary. -/
theorem ancillaReflect_mem_unitaryGroup (m a : ℕ) :
    ancillaReflect m a ∈ Matrix.unitaryGroup (QubitState (m + a)) ℂ :=
  (ancillaReflect_isHermitian m a).mem_unitaryGroup_of_mul_self (ancillaReflect_mul_self m a)

/-- A unitary operator `U` on `m + a` qubits block-encodes an `m`-qubit operator `A` if
`U ∈ U(2^{m+a})` and `(I ⊗ ⟨0^a|) U (I ⊗ |0^a⟩) = A` (eq. (5), `eq:block-encoding`). -/
def IsBlockEncoding {m a : ℕ} (U : QubitOp (m + a)) (A : QubitOp m) : Prop :=
  U ∈ Matrix.unitaryGroup (QubitState (m + a)) ℂ ∧
    (ancillaIsometry m a)ᴴ * U * ancillaIsometry m a = A

/-- An `m`-qubit matrix `A` is block-encodable if some unitary on `m + a` qubits block-encodes
it. -/
def IsBlockEncodable {m : ℕ} (A : QubitOp m) : Prop :=
  ∃ (a : ℕ) (U : QubitOp (m + a)), IsBlockEncoding U A

/-- Entrywise characterization of `IsBlockEncoding`. -/
theorem isBlockEncoding_iff {m a : ℕ} {U : QubitOp (m + a)} {A : QubitOp m} :
    IsBlockEncoding U A ↔
      U ∈ Matrix.unitaryGroup (QubitState (m + a)) ℂ ∧
        ∀ x y : QubitState m,
          U (Fin.append x (zeroAncilla a)) (Fin.append y (zeroAncilla a)) = A x y := by
  constructor
  · rintro ⟨hU, hEq⟩
    refine ⟨hU, fun x y ↦ ?_⟩
    rw [← compress_ancillaIsometry_apply U x y, hEq]
  · rintro ⟨hU, hEq⟩
    refine ⟨hU, ?_⟩
    ext x y
    rw [compress_ancillaIsometry_apply U x y, hEq]

/-- Proposition 1(iii) (`prop:block-encodings`): every unitary operator is its own block encoding
(with `0` ancilla qubits). -/
theorem isBlockEncoding_self {m : ℕ} {U : QubitOp m}
    (hU : U ∈ Matrix.unitaryGroup (QubitState m) ℂ) :
    IsBlockEncoding (a := 0) U U := by
  rw [isBlockEncoding_iff]
  refine ⟨hU, fun x y ↦ ?_⟩
  have hx : Fin.append x (zeroAncilla 0) = x := by
    funext i; exact Fin.append_left x (zeroAncilla 0) i
  have hy : Fin.append y (zeroAncilla 0) = y := by
    funext i; exact Fin.append_left y (zeroAncilla 0) i
  rw [hx, hy]

/-- Proposition 1(iii) (`prop:block-encodings`): every unitary matrix is block-encodable. -/
theorem isBlockEncodable_of_mem_unitaryGroup {m : ℕ} {U : QubitOp m}
    (hU : U ∈ Matrix.unitaryGroup (QubitState m) ℂ) :
    IsBlockEncodable U :=
  ⟨0, U, isBlockEncoding_self hU⟩

private theorem conjTranspose_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp hU

private theorem sum_norm_sq_mulVec_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (w : ι → ℂ) :
    ∑ q, ‖(U *ᵥ w) q‖ ^ 2 = ∑ q, ‖w q‖ ^ 2 := by
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hdot : (star (U *ᵥ w)) ⬝ᵥ (U *ᵥ w) = (star w) ⬝ᵥ w := by
    calc (star (U *ᵥ w)) ⬝ᵥ (U *ᵥ w)
        = (star w ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ w) := by
          congr 1
          ext q
          simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
            Matrix.conjTranspose_apply, star_sum, star_mul']
          refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = star w ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ w)) := (Matrix.dotProduct_mulVec (star w) Uᴴ (U *ᵥ w)).symm
      _ = star w ⬝ᵥ ((Uᴴ * U) *ᵥ w) := by rw [Matrix.mulVec_mulVec]
      _ = star w ⬝ᵥ w := by rw [hUU, Matrix.one_mulVec]
  have hreal : ∀ f : ι → ℂ, ((∑ q, ‖f q‖ ^ 2 : ℝ) : ℂ) = (star f) ⬝ᵥ f := by
    intro f
    simp only [Complex.ofReal_sum, dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hC : ((∑ q, ‖(U *ᵥ w) q‖ ^ 2 : ℝ) : ℂ) = ((∑ q, ‖w q‖ ^ 2 : ℝ) : ℂ) := by
    rw [hreal, hreal, hdot]
  exact Complex.ofReal_injective hC

/-- Any block-encoded matrix is a contraction in `ℓ²`: `∑ x, ‖(A *ᵥ v) x‖² ≤ ∑ x, ‖v x‖²`. -/
theorem sum_norm_sq_mulVec_le_of_isBlockEncoding {m a : ℕ} {U : QubitOp (m + a)} {A : QubitOp m}
    (h : IsBlockEncoding U A) (v : QubitState m → ℂ) :
    ∑ x, ‖(A *ᵥ v) x‖ ^ 2 ≤ ∑ x, ‖v x‖ ^ 2 := by
  rcases h with ⟨hU, hA⟩
  let w : QubitState (m + a) → ℂ := ancillaIsometry m a *ᵥ v
  have hUw : ∑ q, ‖(U *ᵥ w) q‖ ^ 2 = ∑ q, ‖w q‖ ^ 2 := sum_norm_sq_mulVec_of_unitary hU w
  have hw_pad : ∀ x : QubitState m, w (Fin.append x (zeroAncilla a)) = v x := by
    intro x
    simp only [w, Matrix.mulVec, dotProduct, ancillaIsometry_apply]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      have hne : Fin.append x (zeroAncilla a) ≠ Fin.append y (zeroAncilla a) :=
        fun heq ↦ hy (fin_append_injective_left (zeroAncilla a) heq).symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hw_off : ∀ q : QubitState (m + a),
      (∀ x : QubitState m, q ≠ Fin.append x (zeroAncilla a)) → w q = 0 := by
    intro q hq
    simp only [w, Matrix.mulVec, dotProduct, ancillaIsometry_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [hq x]
  let emb : QubitState m ↪ QubitState (m + a) :=
    ⟨fun x ↦ Fin.append x (zeroAncilla a), fin_append_injective_left (zeroAncilla a)⟩
  have hw_norm : ∑ q, ‖w q‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
    have hsub : ∑ q ∈ Finset.univ.map emb, ‖w q‖ ^ 2 = ∑ q, ‖w q‖ ^ 2 := by
      refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_
      have hoff : ∀ x : QubitState m, q ≠ Fin.append x (zeroAncilla a) := by
        intro x heq
        exact hq (Finset.mem_map.mpr ⟨x, Finset.mem_univ x, heq.symm⟩)
      rw [hw_off q hoff]; simp
    rw [← hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [emb, hw_pad]
  have hAv : ∀ x : QubitState m, (A *ᵥ v) x = (U *ᵥ w) (emb x) := by
    intro x
    have hEntry := (isBlockEncoding_iff.mp ⟨hU, hA⟩).2
    simp only [Matrix.mulVec, dotProduct]
    have hsub : ∑ q ∈ Finset.univ.map emb, U (emb x) q * w q = ∑ q, U (emb x) q * w q := by
      refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_
      have hoff : ∀ y : QubitState m, q ≠ Fin.append y (zeroAncilla a) := by
        intro y heq
        exact hq (Finset.mem_map.mpr ⟨y, Finset.mem_univ y, heq.symm⟩)
      rw [hw_off q hoff]; simp
    rw [← hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [emb, Function.Embedding.coeFn_mk, hw_pad, hEntry]
  calc ∑ x, ‖(A *ᵥ v) x‖ ^ 2
      = ∑ x, ‖(U *ᵥ w) (emb x)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x _ ↦ by rw [hAv x]
    _ = ∑ q ∈ Finset.univ.map emb, ‖(U *ᵥ w) q‖ ^ 2 :=
        (Finset.sum_map Finset.univ emb (fun q ↦ ‖(U *ᵥ w) q‖ ^ 2)).symm
    _ ≤ ∑ q, ‖(U *ᵥ w) q‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun q ↦ sq_nonneg _
    _ = ∑ x, ‖v x‖ ^ 2 := by rw [hUw, hw_norm]

/-! ### Proposition 1(ii): Chebyshev `2 A² - I` block encoding and non-Hermitian counterexample -/

/-- The reflection-sandwich unitary `Uᴴ * ancillaReflect m a * U` implementing the Chebyshev
polynomial transformation `A ↦ 2 Aᴴ A - I` (equal to `2 A² - I` when `A` is Hermitian). -/
def chebyshevT2Unitary {m a : ℕ} (U : QubitOp (m + a)) : QubitOp (m + a) :=
  Uᴴ * ancillaReflect m a * U

/-- For any unitary block encoding `U` of `A`, `Uᴴ R U` block-encodes `2 Aᴴ A - I`. -/
theorem isBlockEncoding_chebyshevT2_general {m a : ℕ} {U : QubitOp (m + a)} {A : QubitOp m}
    (h : IsBlockEncoding U A) :
    IsBlockEncoding (chebyshevT2Unitary U) ((2 : ℂ) • (Aᴴ * A) - 1) := by
  rcases h with ⟨hU, hA⟩
  have hW : chebyshevT2Unitary U ∈ Matrix.unitaryGroup (QubitState (m + a)) ℂ :=
    Submonoid.mul_mem _
      (Submonoid.mul_mem _ (conjTranspose_mem_unitaryGroup hU)
        (ancillaReflect_mem_unitaryGroup m a)) hU
  refine ⟨hW, ?_⟩
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hAstar : (ancillaIsometry m a)ᴴ * Uᴴ * ancillaIsometry m a = Aᴴ := by
    calc (ancillaIsometry m a)ᴴ * Uᴴ * ancillaIsometry m a
        = ((ancillaIsometry m a)ᴴ * U * ancillaIsometry m a)ᴴ := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Aᴴ := congrArg Matrix.conjTranspose hA
  calc (ancillaIsometry m a)ᴴ * (Uᴴ * ancillaReflect m a * U) * ancillaIsometry m a
      = (ancillaIsometry m a)ᴴ * Uᴴ *
          ((2 : ℂ) • (ancillaIsometry m a * (ancillaIsometry m a)ᴴ) - 1) * U *
          ancillaIsometry m a := by
        simp [ancillaReflect, ancillaProjZero, Matrix.mul_assoc]
    _ = (2 : ℂ) • (((ancillaIsometry m a)ᴴ * Uᴴ * ancillaIsometry m a) *
          ((ancillaIsometry m a)ᴴ * U * ancillaIsometry m a)) -
          (ancillaIsometry m a)ᴴ * (Uᴴ * U) * ancillaIsometry m a := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.mul_assoc]
    _ = (2 : ℂ) • (Aᴴ * A) - 1 := by
        rw [hAstar, hA, hUU, Matrix.mul_one, conjTranspose_ancillaIsometry_mul]

/-- Proposition 1(ii) (`prop:block-encodings`, repaired with `A.IsHermitian`): if `U` block-encodes
a Hermitian matrix `A`, then `Uᴴ R U` (on the same `m + a` qubits) block-encodes `2 A² - I`. -/
theorem isBlockEncoding_chebyshevT2_of_isHermitian {m a : ℕ} {U : QubitOp (m + a)} {A : QubitOp m}
    (h : IsBlockEncoding U A) (hA : A.IsHermitian) :
    IsBlockEncoding (chebyshevT2Unitary U) ((2 : ℂ) • (A * A) - 1) := by
  simpa [hA.eq] using isBlockEncoding_chebyshevT2_general h

/-- When the block-encoding unitary `U` itself is Hermitian, `U * ancillaReflect m a * U`
block-encodes `2 A² - I` using two applications of `U` and one ancilla reflection. -/
theorem isBlockEncoding_chebyshevT2_of_unitary_isHermitian {m a : ℕ} {U : QubitOp (m + a)}
    {A : QubitOp m} (h : IsBlockEncoding U A) (hU : U.IsHermitian) :
    IsBlockEncoding (U * ancillaReflect m a * U) ((2 : ℂ) • (A * A) - 1) := by
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian, ← h.2]
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hU.eq]
  have hEq : U * ancillaReflect m a * U = chebyshevT2Unitary U := by
    simp [chebyshevT2Unitary, hU.eq]
  rw [hEq]
  exact isBlockEncoding_chebyshevT2_of_isHermitian h hA

/-- Proposition 1(ii) (`prop:block-encodings`, repaired with `A.IsHermitian`): if a Hermitian
matrix `A` is block-encodable, then `2 A² - I` is block-encodable. -/
theorem isBlockEncodable_chebyshevT2 {m : ℕ} {A : QubitOp m}
    (h : IsBlockEncodable A) (hA : A.IsHermitian) :
    IsBlockEncodable ((2 : ℂ) • (A * A) - 1) := by
  rcases h with ⟨a, U, hUA⟩
  exact ⟨a, chebyshevT2Unitary U, isBlockEncoding_chebyshevT2_of_isHermitian hUA hA⟩

/-- Concrete `1`-qubit (`2 × 2`) real orthogonal skew-symmetric matrix `[[0, 1], [-1, 0]]`, used
to refute the unguarded statement of Proposition 1(ii) when `A` is not Hermitian. -/
def nonHermitianCounterexample : QubitOp 1 :=
  Matrix.of fun x y ↦
    match x 0, y 0 with
    | false, true => 1
    | true, false => -1
    | _, _ => 0

private def qubitStateOneEquiv : QubitState 1 ≃ Bool where
  toFun z := z 0
  invFun b _ := b
  left_inv z := by funext i; fin_cases i; rfl
  right_inv _ := rfl

private theorem sum_qubitStateOne (f : QubitState 1 → ℂ) :
    ∑ z : QubitState 1, f z = f (fun _ ↦ false) + f (fun _ ↦ true) := by
  rw [Fintype.sum_equiv qubitStateOneEquiv f (fun b ↦ f (fun _ ↦ b))
    (fun z ↦ congrArg f (by funext i; fin_cases i; rfl))]
  simp [add_comm]

/-- `nonHermitianCounterexample` is unitary (hence its own block encoding). -/
theorem nonHermitianCounterexample_mem_unitaryGroup :
    nonHermitianCounterexample ∈ Matrix.unitaryGroup (QubitState 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext x y
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply, nonHermitianCounterexample, Matrix.of_apply]
  rw [sum_qubitStateOne]
  have hx : x = fun _ ↦ x 0 := by funext i; fin_cases i; rfl
  have hy : y = fun _ ↦ y 0 := by funext i; fin_cases i; rfl
  rcases hb : x 0 <;> rcases hc : y 0
  · have hxy : x = y := by rw [hx, hy, hb, hc]
    simp [hxy]
  · have hxy : x ≠ y := fun h ↦ by have := congrFun h 0; simp [hb, hc] at this
    simp [hxy]
  · have hxy : x ≠ y := fun h ↦ by have := congrFun h 0; simp [hb, hc] at this
    simp [hxy]
  · have hxy : x = y := by rw [hx, hy, hb, hc]
    simp [hxy]

/-- `nonHermitianCounterexample` is block-encodable (by Proposition 1(iii)). -/
theorem isBlockEncodable_nonHermitianCounterexample :
    IsBlockEncodable nonHermitianCounterexample :=
  isBlockEncodable_of_mem_unitaryGroup nonHermitianCounterexample_mem_unitaryGroup

/-- For `A = nonHermitianCounterexample`, `2 A² - I = -3 I`. -/
theorem nonHermitianCounterexample_chebyshevT2 :
    (2 : ℂ) • (nonHermitianCounterexample * nonHermitianCounterexample) - 1 = (-3 : ℂ) • 1 := by
  ext x y
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply,
    smul_eq_mul, nonHermitianCounterexample, Matrix.of_apply]
  rw [sum_qubitStateOne]
  have hx : x = fun _ ↦ x 0 := by funext i; fin_cases i; rfl
  have hy : y = fun _ ↦ y 0 := by funext i; fin_cases i; rfl
  rcases hb : x 0 <;> rcases hc : y 0
  · have hxy : x = y := by rw [hx, hy, hb, hc]
    simp [hxy]; norm_num
  · have hxy : x ≠ y := fun h ↦ by have := congrFun h 0; simp [hb, hc] at this
    simp [hxy]
  · have hxy : x ≠ y := fun h ↦ by have := congrFun h 0; simp [hb, hc] at this
    simp [hxy]
  · have hxy : x = y := by rw [hx, hy, hb, hc]
    simp [hxy]; norm_num

/-- Counterexample to the literal unguarded statement of Proposition 1(ii) (`prop:block-encodings`,
`main.tex:380`): `A = nonHermitianCounterexample` is block-encodable
(indeed unitary), yet `2 A² - I = -3 I` cannot be block-encoded by any unitary of any dimension. -/
theorem not_isBlockEncodable_chebyshevT2_counterexample :
    ¬ IsBlockEncodable
        ((2 : ℂ) • (nonHermitianCounterexample * nonHermitianCounterexample) - 1) := by
  rw [nonHermitianCounterexample_chebyshevT2]
  rintro ⟨a, U, hU⟩
  let v : QubitState 1 → ℂ := fun x ↦ if x = fun _ ↦ false then 1 else 0
  have hbound := sum_norm_sq_mulVec_le_of_isBlockEncoding hU v
  have hmul : ((-3 : ℂ) • (1 : QubitOp 1)) *ᵥ v = (-3 : ℂ) • v := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hmul] at hbound
  have hv1 : ∑ x : QubitState 1, ‖v x‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (fun _ ↦ false)]
    · simp [v]
    · intro x _ hx; simp [v, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv9 : ∑ x : QubitState 1, ‖((-3 : ℂ) • v) x‖ ^ 2 = 9 := by
    rw [Finset.sum_eq_single (fun _ ↦ false)]
    · simp [v]; norm_num
    · intro x _ hx; simp [v, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  linarith

/-! ### Ancilla padding, zero block encoding, and Proposition 1(i) (LCU) -/

private def splitLeft {m n : ℕ} (q : QubitState (m + n)) : QubitState m :=
  fun i ↦ q (Fin.castAdd n i)

private def splitRight {m n : ℕ} (q : QubitState (m + n)) : QubitState n :=
  fun j ↦ q (Fin.natAdd m j)

private theorem splitLeft_append {m n : ℕ} (x : QubitState m) (y : QubitState n) :
    splitLeft (Fin.append x y) = x := by
  funext i; exact Fin.append_left x y i

private theorem splitRight_append {m n : ℕ} (x : QubitState m) (y : QubitState n) :
    splitRight (Fin.append x y) = y := by
  funext i; exact Fin.append_right x y i

private theorem append_split {m n : ℕ} (q : QubitState (m + n)) :
    Fin.append (splitLeft q) (splitRight q) = q := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · exact Fin.append_left (splitLeft q) (splitRight q) j
  · exact Fin.append_right (splitLeft q) (splitRight q) j

private def splitEquiv (m n : ℕ) : QubitState (m + n) ≃ QubitState m × QubitState n where
  toFun q := (splitLeft q, splitRight q)
  invFun p := Fin.append p.1 p.2
  left_inv q := append_split q
  right_inv p := by
    rcases p with ⟨x, y⟩
    exact Prod.ext (splitLeft_append x y) (splitRight_append x y)

/-- Tensor product `U ⊗ V` of an `m`-qubit operator and an `n`-qubit operator on `m + n` qubits. -/
def tensorQubitOp {m n : ℕ} (U : QubitOp m) (V : QubitOp n) : QubitOp (m + n) :=
  Matrix.of fun q₁ q₂ ↦ U (splitLeft q₁) (splitLeft q₂) * V (splitRight q₁) (splitRight q₂)

private theorem tensorQubitOp_mul {m n : ℕ} (U₁ U₂ : QubitOp m) (V₁ V₂ : QubitOp n) :
    tensorQubitOp U₁ V₁ * tensorQubitOp U₂ V₂ = tensorQubitOp (U₁ * U₂) (V₁ * V₂) := by
  ext q₁ q₂
  simp only [Matrix.mul_apply, tensorQubitOp, Matrix.of_apply]
  rw [Fintype.sum_equiv (splitEquiv m n) _
    (fun p : QubitState m × QubitState n ↦
      (U₁ (splitLeft q₁) p.1 * V₁ (splitRight q₁) p.2) *
        (U₂ p.1 (splitLeft q₂) * V₂ p.2 (splitRight q₂)))]
  · rw [Fintype.sum_prod_type]
    have h1 : ∀ x : QubitState m,
        ∑ y : QubitState n,
          (U₁ (splitLeft q₁) x * V₁ (splitRight q₁) y) *
            (U₂ x (splitLeft q₂) * V₂ y (splitRight q₂)) =
          (U₁ (splitLeft q₁) x * U₂ x (splitLeft q₂)) *
            ∑ y : QubitState n, V₁ (splitRight q₁) y * V₂ y (splitRight q₂) := by
      intro x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    simp_rw [h1, ← Finset.sum_mul]
  · intro q; rfl

private theorem tensorQubitOp_conjTranspose {m n : ℕ} (U : QubitOp m) (V : QubitOp n) :
    (tensorQubitOp U V)ᴴ = tensorQubitOp Uᴴ Vᴴ := by
  ext q₁ q₂
  simp [tensorQubitOp, Matrix.conjTranspose_apply]

private theorem tensorQubitOp_one {m n : ℕ} :
    tensorQubitOp (1 : QubitOp m) (1 : QubitOp n) = 1 := by
  ext q₁ q₂
  simp only [tensorQubitOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : q₁ = q₂
  · subst h; simp
  · have hne : splitLeft q₁ ≠ splitLeft q₂ ∨ splitRight q₁ ≠ splitRight q₂ := by
      by_contra hboth
      push Not at hboth
      apply h
      rw [← append_split q₁, ← append_split q₂, hboth.1, hboth.2]
    rcases hne with hL | hR
    · simp [h, hL]
    · simp [h, hR]

/-- The tensor product of two unitary operators is unitary. -/
theorem tensorQubitOp_mem_unitaryGroup {m n : ℕ} {U : QubitOp m} {V : QubitOp n}
    (hU : U ∈ Matrix.unitaryGroup (QubitState m) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (QubitState n) ℂ) :
    tensorQubitOp U V ∈ Matrix.unitaryGroup (QubitState (m + n)) ℂ := by
  have hU' : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hV' : V * Vᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, tensorQubitOp_conjTranspose,
    tensorQubitOp_mul, hU', hV', tensorQubitOp_one]

/-- The zero `m`-qubit operator is block-encoded by `I_m ⊗ X` using `1` ancilla qubit. -/
noncomputable def zeroBlockEncoding (m : ℕ) : QubitOp (m + 1) :=
  let X1 : QubitOp 1 := Matrix.of fun x y ↦ Cslib.Quantum.pauliX (x 0) (y 0)
  tensorQubitOp (1 : QubitOp m) X1

/-- `zeroBlockEncoding m` block-encodes the zero operator `0 : QubitOp m`. -/
theorem isBlockEncoding_zero (m : ℕ) :
    IsBlockEncoding (zeroBlockEncoding m) (0 : QubitOp m) := by
  let X1 : QubitOp 1 := Matrix.of fun x y ↦ Cslib.Quantum.pauliX (x 0) (y 0)
  have hX1 : X1 ∈ Matrix.unitaryGroup (QubitState 1) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext x y
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, X1, Matrix.of_apply]
    change ∑ j : QubitState 1, Cslib.Quantum.pauliX (x 0) (qubitStateOneEquiv j) *
        star (Cslib.Quantum.pauliX (y 0) (qubitStateOneEquiv j)) = if x = y then 1 else 0
    rw [Fintype.sum_equiv qubitStateOneEquiv _
      (fun b ↦ Cslib.Quantum.pauliX (x 0) b * star (Cslib.Quantum.pauliX (y 0) b))
      (fun _ ↦ rfl)]
    have hpx := Matrix.mem_unitaryGroup_iff.mp Cslib.Quantum.pauliX_mem_unitaryGroup
    have hxy := congrFun (congrFun hpx (x 0)) (y 0)
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] at hxy
    rw [hxy]
    by_cases h : x = y
    · subst h; simp
    · have h0 : x 0 ≠ y 0 := fun h' ↦ h (by funext i; fin_cases i; exact h')
      simp [h, h0]
  rw [isBlockEncoding_iff]
  refine ⟨tensorQubitOp_mem_unitaryGroup (Submonoid.one_mem _) hX1, fun x y ↦ ?_⟩
  simp [zeroBlockEncoding, tensorQubitOp, splitRight_append, zeroAncilla,
    Cslib.Quantum.pauliX_apply]

/-- The zero `m`-qubit operator is block-encodable. -/
theorem isBlockEncodable_zero (m : ℕ) : IsBlockEncodable (0 : QubitOp m) :=
  ⟨1, zeroBlockEncoding m, isBlockEncoding_zero m⟩

private def castState {n₁ n₂ : ℕ} (h : n₁ = n₂) (q : QubitState n₁) : QubitState n₂ :=
  fun i ↦ q (Fin.cast h.symm i)

private def castOp {n₁ n₂ : ℕ} (h : n₁ = n₂) (U : QubitOp n₁) : QubitOp n₂ :=
  Matrix.of fun x y ↦ U (castState h.symm x) (castState h.symm y)

private theorem castOp_mem_unitaryGroup {n₁ n₂ : ℕ} (h : n₁ = n₂) {U : QubitOp n₁}
    (hU : U ∈ Matrix.unitaryGroup (QubitState n₁) ℂ) :
    castOp h U ∈ Matrix.unitaryGroup (QubitState n₂) ℂ := by
  subst h
  have hEq : castOp rfl U = U := by
    ext x y
    change U (fun i ↦ x (Fin.cast rfl i)) (fun i ↦ y (Fin.cast rfl i)) = U x y
    rfl
  rwa [hEq]

private theorem castState_append_assoc {m a b : ℕ} (z : QubitState m) :
    castState (Nat.add_assoc m a b).symm (Fin.append z (zeroAncilla (a + b))) =
      Fin.append (Fin.append z (zeroAncilla a)) (zeroAncilla b) := by
  funext i
  simp only [castState]
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · refine Fin.addCases (fun t ↦ ?_) (fun t ↦ ?_) j
    · have hcast : Fin.cast (Nat.add_assoc m a b) (Fin.castAdd b (Fin.castAdd a t)) =
          Fin.castAdd (a + b) t := by ext; rfl
      rw [hcast, Fin.append_left, Fin.append_left, Fin.append_left]
    · have hcast : Fin.cast (Nat.add_assoc m a b) (Fin.castAdd b (Fin.natAdd m t)) =
          Fin.natAdd m (Fin.castAdd b t) := by ext; rfl
      rw [hcast, Fin.append_right, Fin.append_left, Fin.append_right]; rfl
  · have hcast : Fin.cast (Nat.add_assoc m a b) (Fin.natAdd (m + a) j) =
        Fin.natAdd m (Fin.natAdd a j) := by ext; simp [Nat.add_assoc]
    rw [hcast, Fin.append_right, Fin.append_right]; rfl

/-- Padding a block encoding `U` on `m + a` qubits with `b` extra identity ancilla qubits gives
a block encoding of the same matrix on `m + (a + b)` qubits. -/
theorem exists_isBlockEncoding_padRight {m a : ℕ} {U : QubitOp (m + a)} {A : QubitOp m}
    (h : IsBlockEncoding U A) (b : ℕ) :
    ∃ W : QubitOp (m + (a + b)), IsBlockEncoding W A := by
  refine ⟨castOp (Nat.add_assoc m a b) (tensorQubitOp U (1 : QubitOp b)), ?_⟩
  rw [isBlockEncoding_iff] at h ⊢
  refine ⟨castOp_mem_unitaryGroup _ (tensorQubitOp_mem_unitaryGroup h.1 (Submonoid.one_mem _)),
    fun x y ↦ ?_⟩
  simp only [castOp, Matrix.of_apply, tensorQubitOp]
  rw [castState_append_assoc, castState_append_assoc, splitLeft_append, splitLeft_append,
    splitRight_append, splitRight_append, Matrix.one_apply_eq, mul_one]
  exact h.2 x y

private theorem exists_statePrep_unitary {s : ℕ} (v : QubitState s → ℂ)
    (hv : ∑ b : QubitState s, star (v b) * v b = 1) :
    ∃ P ∈ Matrix.unitaryGroup (QubitState s) ℂ, ∀ b, P b (zeroAncilla s) = v b := by
  let colE : Matrix (QubitState s) Unit ℂ :=
    Matrix.of fun b _ ↦ if b = zeroAncilla s then 1 else 0
  let colV : Matrix (QubitState s) Unit ℂ := Matrix.of fun b _ ↦ v b
  have hgram : colEᴴ * colE = colVᴴ * colV := by
    ext _ _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, colE, colV, Matrix.of_apply]
    rw [hv, Finset.sum_eq_single (zeroAncilla s)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨P, hP, hPE⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq colE colV hgram
  refine ⟨P, hP, fun b ↦ ?_⟩
  have hb := congrFun (congrFun hPE b) ()
  simp only [Matrix.mul_apply, colE, colV, Matrix.of_apply] at hb
  rw [Finset.sum_eq_single (zeroAncilla s)] at hb
  · simpa using hb
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Controlled-`SELECT` unitary on `(m + a) + s` qubits applying `U j` on the `j`-th selector basis
state (for `j < k ≤ 2^s`) and `I` otherwise. -/
private def selectUnitary {m a k s : ℕ}
    (e : Fin (2 ^ s) ≃ QubitState s) (U : Fin k → QubitOp (m + a)) :
    QubitOp ((m + a) + s) :=
  Matrix.of fun q₁ q₂ ↦
    if splitRight q₁ = splitRight q₂ then
      (if h : (e.symm (splitRight q₁)).val < k then
        U ⟨(e.symm (splitRight q₁)).val, h⟩
      else 1) (splitLeft q₁) (splitLeft q₂)
    else 0

private theorem selectUnitary_mem_unitaryGroup {m a k s : ℕ}
    (e : Fin (2 ^ s) ≃ QubitState s) (U : Fin k → QubitOp (m + a))
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (QubitState (m + a)) ℂ) :
    selectUnitary e U ∈ Matrix.unitaryGroup (QubitState ((m + a) + s)) ℂ := by
  let block : QubitState s → QubitOp (m + a) := fun b ↦
    if h : (e.symm b).val < k then U ⟨(e.symm b).val, h⟩ else 1
  have hblock : ∀ b, block b ∈ Matrix.unitaryGroup (QubitState (m + a)) ℂ := by
    intro b
    simp only [block]
    split_ifs with h
    · exact hU ⟨_, h⟩
    · exact Submonoid.one_mem _
  rw [Matrix.mem_unitaryGroup_iff]
  ext q₁ q₂
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    selectUnitary, Matrix.of_apply, Matrix.one_apply]
  have hrew : ∀ q : QubitState ((m + a) + s),
      (if splitRight q₁ = splitRight q then
        block (splitRight q₁) (splitLeft q₁) (splitLeft q) else 0) *
      star (if splitRight q₂ = splitRight q then
        block (splitRight q₂) (splitLeft q₂) (splitLeft q) else 0) =
      (if splitRight q₁ = (splitEquiv (m + a) s q).2 then
        block (splitRight q₁) (splitLeft q₁) (splitEquiv (m + a) s q).1 else 0) *
      star (if splitRight q₂ = (splitEquiv (m + a) s q).2 then
        block (splitRight q₂) (splitLeft q₂) (splitEquiv (m + a) s q).1 else 0) :=
    fun _ ↦ rfl
  change ∑ q : QubitState ((m + a) + s),
      (if splitRight q₁ = splitRight q then
        block (splitRight q₁) (splitLeft q₁) (splitLeft q) else 0) *
      star (if splitRight q₂ = splitRight q then
        block (splitRight q₂) (splitLeft q₂) (splitLeft q) else 0) =
      if q₁ = q₂ then 1 else 0
  rw [Fintype.sum_equiv (splitEquiv (m + a) s) _
    (fun p : QubitState (m + a) × QubitState s ↦
      (if splitRight q₁ = p.2 then block (splitRight q₁) (splitLeft q₁) p.1 else 0) *
      star (if splitRight q₂ = p.2 then block (splitRight q₂) (splitLeft q₂) p.1 else 0)) hrew]
  rw [Fintype.sum_prod_type_right]
  by_cases hR : splitRight q₁ = splitRight q₂
  · rw [Finset.sum_eq_single (splitRight q₁)]
    · simp only [↓reduceIte, hR]
      have hu := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (hblock (splitRight q₂)))
        (splitLeft q₁)) (splitLeft q₂)
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply] at hu
      rw [hu]
      by_cases hL : splitLeft q₁ = splitLeft q₂
      · have hq : q₁ = q₂ := by rw [← append_split q₁, ← append_split q₂, hL, hR]
        simp [hq]
      · have hq : q₁ ≠ q₂ := fun h ↦ hL (congrArg splitLeft h)
        simp [hL, hq]
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hq : q₁ ≠ q₂ := fun h ↦ hR (congrArg splitRight h)
    simp only [hq, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases h1 : splitRight q₁ = b
    · have h2 : splitRight q₂ ≠ b := fun h2 ↦ hR (h1.trans h2.symm)
      simp [h2]
    · simp [h1]

/-- Proposition 1(i) (`prop:block-encodings`, uniform ancilla count): if `U_0, ..., U_{k-1}`
block-encode `A_0, ..., A_{k-1}` on `m + a` qubits and `α_0, ..., α_{k-1} ∈ ℂ` have nonzero
`ℓ¹`-norm `|α| = ∑ ‖α_j‖`, then the LCU circuit `(I ⊗ P₂ᴴ) · SELECT(U) · (I ⊗ P₁)` block-encodes
`|α|⁻¹ ∑ α_j A_j` using `a + ⌈log₂ k⌉` ancilla qubits. -/
theorem isBlockEncodable_linearCombination_uniform {m a k : ℕ}
    (A : Fin k → QubitOp m) (U : Fin k → QubitOp (m + a))
    (hU : ∀ j, IsBlockEncoding (U j) (A j)) (α : Fin k → ℂ)
    (hα : ∑ j : Fin k, ‖α j‖ ≠ 0) :
    ∃ W : QubitOp (m + (a + Nat.clog 2 k)),
      IsBlockEncoding W (((∑ j : Fin k, ‖α j‖ : ℝ) : ℂ)⁻¹ • ∑ j : Fin k, α j • A j) := by
  let s := Nat.clog 2 k
  have hk : k ≤ 2 ^ s := Nat.le_pow_clog (by decide : 1 < 2) k
  have hcard : Fintype.card (QubitState s) = 2 ^ s := by simp
  let e : Fin (2 ^ s) ≃ QubitState s := (Fintype.equivFinOfCardEq hcard).symm
  let L : ℝ := ∑ j : Fin k, ‖α j‖
  have hLpos : 0 < L := lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ norm_nonneg _) (Ne.symm hα)
  let phase : Fin k → ℂ := fun j ↦ if α j = 0 then 1 else star (α j) / (‖α j‖ : ℂ)
  let v : QubitState s → ℂ := fun b ↦
    if h : (e.symm b).val < k then
      (Real.sqrt (‖α ⟨(e.symm b).val, h⟩‖ / L) : ℂ)
    else 0
  let w : QubitState s → ℂ := fun b ↦
    if h : (e.symm b).val < k then
      phase ⟨(e.symm b).val, h⟩ * (Real.sqrt (‖α ⟨(e.symm b).val, h⟩‖ / L) : ℂ)
    else 0
  have hphase_unit : ∀ j : Fin k, star (phase j) * phase j = 1 := by
    intro j
    simp only [phase]
    split_ifs with h0
    · simp
    · have hnorm_ne : (‖α j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
      have hsq : α j * star (α j) = (‖α j‖ : ℂ) * (‖α j‖ : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.conj_mul']; simp [sq]
      field_simp [hnorm_ne]
      simpa [Complex.star_def, sq] using hsq
  have hv_norm : ∑ b : QubitState s, star (v b) * v b = 1 := by
    rw [Fintype.sum_equiv e.symm _ (fun idx : Fin (2 ^ s) ↦
      if h : idx.val < k then ((‖α ⟨idx.val, h⟩‖ / L : ℝ) : ℂ) else 0)]
    · have hsum_eq : ∑ idx : Fin (2 ^ s),
          (if h : idx.val < k then ((‖α ⟨idx.val, h⟩‖ / L : ℝ) : ℂ) else 0) =
          ∑ j : Fin k, ((‖α j‖ / L : ℝ) : ℂ) := by
        let emb : Fin k ↪ Fin (2 ^ s) := Fin.castLEEmb hk
        have hsub : ∑ idx ∈ Finset.univ.map emb,
            (if h : idx.val < k then ((‖α ⟨idx.val, h⟩‖ / L : ℝ) : ℂ) else 0) =
            ∑ idx : Fin (2 ^ s),
              (if h : idx.val < k then ((‖α ⟨idx.val, h⟩‖ / L : ℝ) : ℂ) else 0) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hidx ↦ ?_
          have hnot : ¬ idx.val < k := fun hlt ↦
            hidx (Finset.mem_map.mpr ⟨⟨idx.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [hnot]
        rw [← hsub, Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [emb, j.isLt]
      rw [hsum_eq]
      have hreal : ∑ j : Fin k, ‖α j‖ / L = 1 := by
        rw [← Finset.sum_div, div_self (ne_of_gt hLpos)]
      exact_mod_cast hreal
    · intro b
      simp only [v]
      split_ifs with h
      · have hnn : 0 ≤ ‖α ⟨(e.symm b).val, h⟩‖ / L := div_nonneg (norm_nonneg _) (le_of_lt hLpos)
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
      · simp
  have hw_norm : ∑ b : QubitState s, star (w b) * w b = 1 := by
    have heq : ∀ b : QubitState s, star (w b) * w b = star (v b) * v b := by
      intro b
      simp only [w, v]
      split_ifs with h
      · set j : Fin k := ⟨(e.symm b).val, h⟩
        calc star (phase j * (Real.sqrt (‖α j‖ / L) : ℂ)) *
              (phase j * (Real.sqrt (‖α j‖ / L) : ℂ))
            = (star (phase j) * phase j) *
                (star (Real.sqrt (‖α j‖ / L) : ℂ) * (Real.sqrt (‖α j‖ / L) : ℂ)) := by
              rw [star_mul]; ring
          _ = star (Real.sqrt (‖α j‖ / L) : ℂ) * (Real.sqrt (‖α j‖ / L) : ℂ) := by
              rw [hphase_unit j, one_mul]
      · simp
    simp_rw [heq]; exact hv_norm
  obtain ⟨P₁, hP₁, hP₁_col⟩ := exists_statePrep_unitary v hv_norm
  obtain ⟨P₂, hP₂, hP₂_col⟩ := exists_statePrep_unitary w hw_norm
  let prep₁ : QubitOp ((m + a) + s) := tensorQubitOp (1 : QubitOp (m + a)) P₁
  let prep₂ : QubitOp ((m + a) + s) := tensorQubitOp (1 : QubitOp (m + a)) P₂ᴴ
  let sel : QubitOp ((m + a) + s) := selectUnitary e U
  let W0 : QubitOp ((m + a) + s) := prep₂ * sel * prep₁
  have hW0 : W0 ∈ Matrix.unitaryGroup (QubitState ((m + a) + s)) ℂ :=
    Submonoid.mul_mem _
      (Submonoid.mul_mem _
        (tensorQubitOp_mem_unitaryGroup (Submonoid.one_mem _) (conjTranspose_mem_unitaryGroup hP₂))
        (selectUnitary_mem_unitaryGroup e U fun j ↦ (hU j).1))
      (tensorQubitOp_mem_unitaryGroup (Submonoid.one_mem _) hP₁)
  refine ⟨castOp (Nat.add_assoc m a s) W0, ?_⟩
  rw [isBlockEncoding_iff]
  refine ⟨castOp_mem_unitaryGroup _ hW0, fun x y ↦ ?_⟩
  simp only [castOp, Matrix.of_apply, castState_append_assoc]
  let x0 : QubitState (m + a) := Fin.append x (zeroAncilla a)
  let y0 : QubitState (m + a) := Fin.append y (zeroAncilla a)
  have hmul : W0 (Fin.append x0 (zeroAncilla s)) (Fin.append y0 (zeroAncilla s)) =
      ∑ b : QubitState s,
        star (w b) *
          (if h : (e.symm b).val < k then
            U ⟨(e.symm b).val, h⟩ x0 y0 else (1 : QubitOp (m + a)) x0 y0) *
          v b := by
    simp only [W0, Matrix.mul_apply]
    rw [Fintype.sum_equiv (splitEquiv (m + a) s) _
      (fun p : QubitState (m + a) × QubitState s ↦
        (∑ q, prep₂ (Fin.append x0 (zeroAncilla s)) q * sel q (Fin.append p.1 p.2)) *
          prep₁ (Fin.append p.1 p.2) (Fin.append y0 (zeroAncilla s)))
      (fun q ↦ by simp [splitEquiv, append_split])]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single y0]
    · have hprep₁ : prep₁ (Fin.append y0 b) (Fin.append y0 (zeroAncilla s)) = v b := by
        simp only [prep₁, tensorQubitOp, Matrix.of_apply]
        rw [splitLeft_append, splitLeft_append, splitRight_append, splitRight_append,
          Matrix.one_apply_eq, one_mul, hP₁_col]
      rw [hprep₁]
      congr 1
      rw [Fintype.sum_equiv (splitEquiv (m + a) s) _
        (fun p : QubitState (m + a) × QubitState s ↦
          prep₂ (Fin.append x0 (zeroAncilla s)) (Fin.append p.1 p.2) *
            sel (Fin.append p.1 p.2) (Fin.append y0 b))
        (fun q ↦ by simp [splitEquiv, append_split])]
      rw [Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single x0]
        · have hprep₂ : prep₂ (Fin.append x0 (zeroAncilla s)) (Fin.append x0 b) = star (w b) := by
            simp only [prep₂, tensorQubitOp, Matrix.of_apply]
            rw [splitLeft_append, splitLeft_append, splitRight_append, splitRight_append,
              Matrix.one_apply_eq, one_mul, Matrix.conjTranspose_apply, hP₂_col]
          rw [hprep₂]
          congr 1
          simp only [sel, selectUnitary, Matrix.of_apply, splitLeft_append, splitRight_append,
            ↓reduceIte]
          split_ifs <;> rfl
        · intro z _ hz
          have h0 : prep₂ (Fin.append x0 (zeroAncilla s)) (Fin.append z b) = 0 := by
            simp [prep₂, tensorQubitOp, splitLeft_append, Matrix.one_apply, Ne.symm hz]
          rw [h0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        have h0 : sel (Fin.append z b') (Fin.append y0 b) = 0 := by
          simp [sel, selectUnitary, splitRight_append, hb']
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz
      have h0 : prep₁ (Fin.append z b) (Fin.append y0 (zeroAncilla s)) = 0 := by
        simp [prep₁, tensorQubitOp, splitLeft_append, Matrix.one_apply, hz]
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  change W0 (Fin.append x0 (zeroAncilla s)) (Fin.append y0 (zeroAncilla s)) =
    (((L : ℂ)⁻¹ • ∑ j : Fin k, α j • A j) x y)
  rw [hmul]
  rw [Fintype.sum_equiv e.symm _ (fun idx : Fin (2 ^ s) ↦
    if h : idx.val < k then ((L : ℂ)⁻¹ * α ⟨idx.val, h⟩) * A ⟨idx.val, h⟩ x y else 0)]
  · let emb : Fin k ↪ Fin (2 ^ s) := Fin.castLEEmb hk
    have hsub : ∑ idx ∈ Finset.univ.map emb,
        (if h : idx.val < k then ((L : ℂ)⁻¹ * α ⟨idx.val, h⟩) * A ⟨idx.val, h⟩ x y else 0) =
        ∑ idx : Fin (2 ^ s),
          (if h : idx.val < k then ((L : ℂ)⁻¹ * α ⟨idx.val, h⟩) * A ⟨idx.val, h⟩ x y else 0) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hidx ↦ ?_
      have hnot : ¬ idx.val < k := fun hlt ↦
        hidx (Finset.mem_map.mpr ⟨⟨idx.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hnot]
    rw [← hsub, Finset.sum_map]
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [emb, j.isLt, mul_assoc]
  · intro b
    simp only [w, v]
    split_ifs with h
    · set j : Fin k := ⟨(e.symm b).val, h⟩
      have hUxy : U j x0 y0 = A j x y := (isBlockEncoding_iff.mp (hU j)).2 x y
      rw [hUxy]
      by_cases h0 : α j = 0
      · simp [h0]
      · have hnorm_ne : (‖α j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
        have hnn : 0 ≤ ‖α j‖ / L := div_nonneg (norm_nonneg _) (le_of_lt hLpos)
        have hsqrt : star (Real.sqrt (‖α j‖ / L) : ℂ) * (Real.sqrt (‖α j‖ / L) : ℂ) =
            ((‖α j‖ : ℂ) / (L : ℂ)) := by
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn,
            Complex.ofReal_div]
        have hcoef : star (phase j * (Real.sqrt (‖α j‖ / L) : ℂ)) *
            (Real.sqrt (‖α j‖ / L) : ℂ) = (L : ℂ)⁻¹ * α j := by
          simp only [phase, h0, ↓reduceIte, star_mul, star_div₀, Complex.star_def,
            Complex.conj_ofReal, Complex.conj_conj]
          calc (Real.sqrt (‖α j‖ / L) : ℂ) * (α j / (‖α j‖ : ℂ)) * (Real.sqrt (‖α j‖ / L) : ℂ)
              = (α j / (‖α j‖ : ℂ)) * (star (Real.sqrt (‖α j‖ / L) : ℂ) *
                  (Real.sqrt (‖α j‖ / L) : ℂ)) := by
                rw [Complex.star_def, Complex.conj_ofReal]; ring
            _ = (α j / (‖α j‖ : ℂ)) * ((‖α j‖ : ℂ) / (L : ℂ)) := by rw [hsqrt]
            _ = (L : ℂ)⁻¹ * α j := by field_simp [hnorm_ne]
        calc star (phase j * (Real.sqrt (‖α j‖ / L) : ℂ)) * A j x y *
              (Real.sqrt (‖α j‖ / L) : ℂ)
            = (star (phase j * (Real.sqrt (‖α j‖ / L) : ℂ)) *
                (Real.sqrt (‖α j‖ / L) : ℂ)) * A j x y := by ring
          _ = ((L : ℂ)⁻¹ * α j) * A j x y := by rw [hcoef]
    · simp

/-- Proposition 1(i) (`prop:block-encodings`): if `A_0, ..., A_{k-1}` are block-encodable and
`α_0, ..., α_{k-1} ∈ ℂ`, then the normalized linear combination `(∑ ‖α_j‖)⁻¹ ∑ α_j A_j` is
block-encodable. -/
theorem isBlockEncodable_linearCombination {m k : ℕ}
    (A : Fin k → QubitOp m) (hA : ∀ j, IsBlockEncodable (A j)) (α : Fin k → ℂ) :
    IsBlockEncodable (((∑ j : Fin k, ‖α j‖ : ℝ) : ℂ)⁻¹ • ∑ j : Fin k, α j • A j) := by
  by_cases hα : ∑ j : Fin k, ‖α j‖ = 0
  · rw [hα]; simp [isBlockEncodable_zero]
  · choose a_of U_of hU_of using hA
    let aMax : ℕ := Finset.univ.sup a_of
    have ha_le : ∀ j, a_of j ≤ aMax := fun j ↦ Finset.le_sup (Finset.mem_univ j)
    have hPad : ∀ j : Fin k, ∃ W : QubitOp (m + aMax), IsBlockEncoding W (A j) := by
      intro j
      obtain ⟨W0, hW0⟩ := exists_isBlockEncoding_padRight (hU_of j) (aMax - a_of j)
      have hEq : a_of j + (aMax - a_of j) = aMax := Nat.add_sub_cancel' (ha_le j)
      have hEqm : m + (a_of j + (aMax - a_of j)) = m + aMax := congrArg (m + ·) hEq
      refine ⟨castOp hEqm W0, ?_⟩
      rw [isBlockEncoding_iff] at hW0 ⊢
      refine ⟨castOp_mem_unitaryGroup hEqm hW0.1, fun x y ↦ ?_⟩
      have hcast_append : ∀ z : QubitState m,
          castState hEqm.symm (Fin.append z (zeroAncilla aMax)) =
            Fin.append z (zeroAncilla (a_of j + (aMax - a_of j))) := by
        intro z
        funext i
        simp only [castState]
        refine Fin.addCases (fun t ↦ ?_) (fun t ↦ ?_) i
        · have hc : Fin.cast hEqm (Fin.castAdd (a_of j + (aMax - a_of j)) t) =
              Fin.castAdd aMax t := by ext; rfl
          rw [hc, Fin.append_left, Fin.append_left]
        · have hc : Fin.cast hEqm (Fin.natAdd m t) = Fin.natAdd m (Fin.cast hEq t) := by
            ext; rfl
          rw [hc, Fin.append_right, Fin.append_right]; rfl
      simp only [castOp, Matrix.of_apply, hcast_append]
      exact hW0.2 x y
    choose U_pad hU_pad using hPad
    obtain ⟨W, hW⟩ := isBlockEncodable_linearCombination_uniform A U_pad hU_pad α hα
    exact ⟨aMax + Nat.clog 2 k, W, hW⟩

/-- Finite-index version of Proposition 1(i) (`prop:block-encodings`) for any `[Fintype ι]`. -/
theorem isBlockEncodable_linearCombination_fintype {m : ℕ} {ι : Type*} [Fintype ι]
    (A : ι → QubitOp m) (hA : ∀ j, IsBlockEncodable (A j)) (α : ι → ℂ) :
    IsBlockEncodable (((∑ j : ι, ‖α j‖ : ℝ) : ℂ)⁻¹ • ∑ j : ι, α j • A j) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have h1 : ∑ j : ι, ‖α j‖ = ∑ k : Fin (Fintype.card ι), ‖α (e.symm k)‖ :=
    Fintype.sum_equiv e _ _ (fun j ↦ by simp)
  have h2 : ∑ j : ι, α j • A j = ∑ k : Fin (Fintype.card ι), α (e.symm k) • A (e.symm k) :=
    Fintype.sum_equiv e _ _ (fun j ↦ by simp)
  rw [h1, h2]
  exact isBlockEncodable_linearCombination (fun k ↦ A (e.symm k)) (fun k ↦ hA (e.symm k))
    (fun k ↦ α (e.symm k))

end Papers.arxiv_2412_01338
