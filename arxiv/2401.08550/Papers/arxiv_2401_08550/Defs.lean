module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi
   Wu, "Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding",
   arXiv:2401.08550 (v1), https://arxiv.org/abs/2401.08550, DOI:
   https://doi.org/10.22331/q-2025-09-11-1857. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumCode.PauliStabilizer
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.Analysis.Matrix.SubmatrixNorms
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Core Definitions and Matrix-Norm Infrastructure for Hamiltonian Embedding

Foundational types, multi-qubit Pauli operators on `(Fin q → ZMod 2)`, computational-basis code
isometries, Kronecker composition maps, Pauli-locality predicates, hardware-efficient Hamiltonian
models (IonQ Aria-1 and QuEra Aquila), and the formal definition of a `(q, η, ε)`-Hamiltonian
embedding (`IsEmbeddingWith`, `IsEmbedding`).

## Main declarations

- `Papers.«arxiv-2401.08550».QubitBasis`, `QubitOp`, `TargetOp`, `IsIsometry`, `IsBlockDiag`.
- `Papers.«arxiv-2401.08550».IsEmbeddingWith`, `IsEmbedding` (Definition `defn:embedding`).
- `Papers.«arxiv-2401.08550».pauliXAt`, `pauliYAt`, `pauliZAt`, `numberOpAt`,
  `HasMaxPauliWeight`, `IsIonQModelOp`, `IsQuEraModelOp`.
- `Papers.«arxiv-2401.08550».finSplitEquiv`, `kronQubit`, `kronIsometry`, `basisLift`.

## Source correspondence

Corresponds to `arXiv:2401.08550v1`:
- `main.tex:284-294` (`\label{defn:embedding}`): `IsEmbeddingWith`, `IsEmbedding`.
- `main.tex:183-186, 488-498` (`\label{eqn:ham-model}`): `IsIonQModelOp`, `IsQuEraModelOp`.
- `appendix.tex:3-6, 371-375` (`\label{eqn:number-operator}`): `numberOpAt`, `pauliXAt`,
  `pauliYAt`, `pauliZAt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator

noncomputable section

/-! ### 1. Qubit carriers, `ℓ²` operator-norm helpers, and subspace projections -/

/-- Computational-basis index type for `q` qubits (`(Fin q → ZMod 2)`). -/
abbrev QubitBasis (q : ℕ) : Type := Fin q → ZMod 2

/-- `q`-qubit linear operators as `2^q × 2^q` complex matrices. -/
abbrev QubitOp (q : ℕ) : Type := Matrix (QubitBasis q) (QubitBasis q) ℂ

/-- Target Hermitian-operator carrier on a finite index type `ι`. -/
abbrev TargetOp (ι : Type*) : Type _ := Matrix ι ι ℂ

/-- A rectangular matrix `V : Matrix κ ι ℂ` is an isometric embedding iff `Vᴴ * V = 1`. -/
@[expose] def IsIsometry {κ ι : Type*} [Fintype κ] [DecidableEq ι] (V : Matrix κ ι ℂ) : Prop :=
  Vᴴ * V = 1

theorem IsIsometry.eq {κ ι : Type*} [Fintype κ] [DecidableEq ι] {V : Matrix κ ι ℂ}
    (hV : IsIsometry V) : Vᴴ * V = 1 := hV

theorem isIsometry_def {κ ι : Type*} [Fintype κ] [DecidableEq ι] (V : Matrix κ ι ℂ) :
    IsIsometry V ↔ Vᴴ * V = 1 := Iff.rfl

/-- `H` is block-diagonal with respect to orthogonal projector `P` and `1 - P`. -/
@[expose] def IsBlockDiag {m : Type*} [Fintype m] [DecidableEq m] (P H : Matrix m m ℂ) : Prop :=
  P * H * (1 - P) = 0 ∧ (1 - P) * H * P = 0

theorem isBlockDiag_def {m : Type*} [Fintype m] [DecidableEq m] (P H : Matrix m m ℂ) :
    IsBlockDiag P H ↔ P * H * (1 - P) = 0 ∧ (1 - P) * H * P = 0 := Iff.rfl

/-- For Hermitian `P` and `H`, one off-diagonal vanishing block suffices for `IsBlockDiag`. -/
theorem isBlockDiag_of_isHermitian {m : Type*} [Fintype m] [DecidableEq m] {P H : Matrix m m ℂ}
    (hP : P.IsHermitian) (hH : H.IsHermitian) (h : P * H * (1 - P) = 0) :
    IsBlockDiag P H := by
  refine ⟨h, ?_⟩
  have h1 : (1 - P)ᴴ = 1 - P := by simp [Matrix.conjTranspose_sub, hP.eq]
  have h0 := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h1, hH.eq, hP.eq,
    Matrix.conjTranspose_zero, ← Matrix.mul_assoc] at h0
  exact h0

/-- `IsBlockDiag P H` implies `P * H = P * H * P` and `H * P = P * H * P`. -/
theorem IsBlockDiag.proj_mul {m : Type*} [Fintype m] [DecidableEq m] {P H : Matrix m m ℂ}
    (hbd : IsBlockDiag P H) : P * H = P * H * P := by
  have h := hbd.1
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h
  exact h

theorem IsBlockDiag.mul_proj {m : Type*} [Fintype m] [DecidableEq m] {P H : Matrix m m ℂ}
    (hbd : IsBlockDiag P H) : H * P = P * H * P := by
  calc H * P = (1 - P) * H * P + P * H * P := by
        simp [Matrix.sub_mul, Matrix.mul_assoc]
    _ = P * H * P := by rw [hbd.2, zero_add]

theorem IsBlockDiag.commute_proj {m : Type*} [Fintype m] [DecidableEq m] {P H : Matrix m m ℂ}
    (hbd : IsBlockDiag P H) : Commute P H :=
  hbd.proj_mul.trans hbd.mul_proj.symm

/-- Every unitary matrix has `ℓ²` operator norm at most `1`. -/
theorem l2_opNorm_unitary_le_one {m : Type*} [Fintype m] [DecidableEq m] {U : Matrix m m ℂ}
    (hU : U ∈ Matrix.unitaryGroup m ℂ) : ‖U‖ ≤ 1 := by
  have hU1 : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hU1]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U]

/-- Left multiplication by a unitary preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_unitary_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ)
    (A : Matrix m n ℂ) : ‖U * A‖ = ‖A‖ := by
  have hU1 : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hsq : ‖U * A‖ * ‖U * A‖ = ‖A‖ * ‖A‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᴴ U A, hU1, Matrix.one_mul, Matrix.l2_opNorm_conjTranspose_mul_self]
  nlinarith [norm_nonneg (U * A), norm_nonneg A]

/-- Right multiplication by a unitary preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_mul_unitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) : ‖A * U‖ = ‖A‖ := by
  classical
  have hU' : Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [← Matrix.l2_opNorm_conjTranspose (A * U), Matrix.conjTranspose_mul,
    l2_opNorm_unitary_mul hU', Matrix.l2_opNorm_conjTranspose]

/-- Unitary conjugation preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_unitary_conj {m : Type*} [Fintype m] [DecidableEq m] {U : Matrix m m ℂ}
    (hU : U ∈ Matrix.unitaryGroup m ℂ) (A : Matrix m m ℂ) : ‖Uᴴ * A * U‖ = ‖A‖ := by
  have hU' : Uᴴ ∈ Matrix.unitaryGroup m ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [l2_opNorm_mul_unitary _ hU, l2_opNorm_unitary_mul hU']

/-- Left multiplication by an isometry `V` (`Vᴴ * V = 1`) preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_isometry_mul {κ ι n : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] {V : Matrix κ ι ℂ} (hV : IsIsometry V) (X : Matrix ι n ℂ) :
    ‖V * X‖ = ‖X‖ := by
  have hsq : ‖V * X‖ * ‖V * X‖ = ‖X‖ * ‖X‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Vᴴ V X, hV.eq, Matrix.one_mul, Matrix.l2_opNorm_conjTranspose_mul_self]
  nlinarith [norm_nonneg (V * X), norm_nonneg X]

/-- Right multiplication by `Vᴴ` for an isometry `V` preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_mul_isometry_conjTranspose {κ ι m : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] [Fintype m] {V : Matrix κ ι ℂ} (hV : IsIsometry V)
    (X : Matrix m ι ℂ) : ‖X * Vᴴ‖ = ‖X‖ := by
  classical
  rw [← Matrix.l2_opNorm_conjTranspose (X * Vᴴ), Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, l2_opNorm_isometry_mul hV, Matrix.l2_opNorm_conjTranspose]

/-- Conjugation by an isometry preserves the `ℓ²` operator norm: `‖V * X * Vᴴ‖ = ‖X‖`. -/
theorem l2_opNorm_isometry_conj {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {V : Matrix κ ι ℂ} (hV : IsIsometry V) (X : Matrix ι ι ℂ) :
    ‖V * X * Vᴴ‖ = ‖X‖ := by
  rw [l2_opNorm_mul_isometry_conjTranspose hV, l2_opNorm_isometry_mul hV]

/-- An isometry `V` has `ℓ²` operator norm at most `1`. -/
theorem l2_opNorm_isometry_le_one {κ ι : Type*} [Fintype κ]
    [Fintype ι] [DecidableEq ι] {V : Matrix κ ι ℂ} (hV : IsIsometry V) : ‖V‖ ≤ 1 := by
  have hsq : ‖V‖ * ‖V‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hV.eq]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg V]

/-- Compression by an isometry `V` is contractive: `‖Vᴴ * M * V‖ ≤ ‖M‖`. -/
theorem l2_opNorm_isometry_compress_le {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {V : Matrix κ ι ℂ} (hV : IsIsometry V) (M : Matrix κ κ ℂ) :
    ‖Vᴴ * M * V‖ ≤ ‖M‖ := by
  have hVle := l2_opNorm_isometry_le_one hV
  have hVhle : ‖Vᴴ‖ ≤ 1 := by simpa [Matrix.l2_opNorm_conjTranspose] using hVle
  calc ‖Vᴴ * M * V‖ ≤ ‖Vᴴ * M‖ * ‖V‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Vᴴ‖ * ‖M‖) * ‖V‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg V)
    _ ≤ (1 * ‖M‖) * 1 := by gcongr
    _ = ‖M‖ := by ring

/-- Orthogonal projector `P = V * Vᴴ` is Hermitian, idempotent, and has norm `≤ 1`. -/
theorem isHermitian_isometry_proj {κ ι : Type*} [Fintype ι] (V : Matrix κ ι ℂ) :
    (V * Vᴴ).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]

theorem isometry_proj_mul_self {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {V : Matrix κ ι ℂ} (hV : IsIsometry V) : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
  calc (V * Vᴴ) * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp [Matrix.mul_assoc]
    _ = V * Vᴴ := by rw [hV.eq, Matrix.mul_one]

theorem l2_opNorm_isometry_proj_le_one {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {V : Matrix κ ι ℂ} (hV : IsIsometry V) : ‖V * Vᴴ‖ ≤ 1 := by
  simpa using (l2_opNorm_mul_isometry_conjTranspose hV V).le.trans (l2_opNorm_isometry_le_one hV)

theorem l2_opNorm_one_sub_isometry_proj_le_one {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {V : Matrix κ ι ℂ} (hV : IsIsometry V) :
    ‖(1 : Matrix κ κ ℂ) - V * Vᴴ‖ ≤ 1 := by
  set Q := (1 : Matrix κ κ ℂ) - V * Vᴴ
  have hQ : Qᴴ * Q = Q := by
    have hH : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_sub, (isHermitian_isometry_proj V).eq]
    rw [hH]
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      isometry_proj_mul_self hV]
    abel
  have hnorm : ‖Q‖ * ‖Q‖ = ‖Q‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hQ]
  nlinarith [norm_nonneg Q]

/-- Ambient subspace restriction error equals target-space restriction error:
`‖(V * Vᴴ) * M * (V * Vᴴ) - V * A * Vᴴ‖ = ‖Vᴴ * M * V - A‖`. -/
theorem l2_opNorm_proj_sub_conj_eq {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {V : Matrix κ ι ℂ} (hV : IsIsometry V)
    (M : Matrix κ κ ℂ) (A : Matrix ι ι ℂ) :
    ‖(V * Vᴴ) * M * (V * Vᴴ) - V * A * Vᴴ‖ = ‖Vᴴ * M * V - A‖ := by
  have heq : (V * Vᴴ) * M * (V * Vᴴ) - V * A * Vᴴ = V * (Vᴴ * M * V - A) * Vᴴ := by
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [heq, l2_opNorm_isometry_conj hV]

/-- For a Hermitian matrix `H` and real `t`, `exp ((-I * t) • H)` is unitary. -/
theorem exp_neg_I_smul_mem_unitaryGroup {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup m ℂ := by
  set A := (-Complex.I * (t : ℂ)) • H
  have hAc : Aᴴ = -A := by
    simp only [A, Matrix.conjTranspose_smul, star_mul', Complex.star_def, Complex.conj_ofReal,
      map_neg, Complex.conj_I, hH.eq, neg_neg]
    simp [neg_smul]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hAc]
  exact Matrix.exp_mul_exp_neg A

theorem l2_opNorm_exp_neg_I_smul_le_one {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (t : ℝ) :
    ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)‖ ≤ 1 :=
  l2_opNorm_unitary_le_one (exp_neg_I_smul_mem_unitaryGroup hH t)

/-! ### 2. Definition of Hamiltonian Embedding (`defn:embedding`) -/

/-- Witnessed `(q, η, ε)`-Hamiltonian embedding of `A` into `H` via isometry `V` (`Vᴴ * V = 1`,
embedding subspace projector `P = V * Vᴴ`) and unitary rotation `U`:
1. `Uᴴ * H * U` is block-diagonal with respect to `P` and `1 - P`;
2. `‖1 - U‖ ≤ η`;
3. `‖Vᴴ * (Uᴴ * H * U) * V - A‖ ≤ ε`. -/
@[expose] def IsEmbeddingWith (q : ℕ) (η ε : ℝ) (H : QubitOp q) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : TargetOp ι)
    (V : Matrix (QubitBasis q) ι ℂ) (U : QubitOp q) : Prop :=
  IsIsometry V ∧
  U ∈ Matrix.unitaryGroup (QubitBasis q) ℂ ∧
  IsBlockDiag (V * Vᴴ) (Uᴴ * H * U) ∧
  ‖(1 : QubitOp q) - U‖ ≤ η ∧
  ‖Vᴴ * (Uᴴ * H * U) * V - A‖ ≤ ε

theorem isEmbeddingWith_def (q : ℕ) (η ε : ℝ) (H : QubitOp q) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : TargetOp ι) (V : Matrix (QubitBasis q) ι ℂ) (U : QubitOp q) :
    IsEmbeddingWith q η ε H A V U ↔
      IsIsometry V ∧ U ∈ Matrix.unitaryGroup (QubitBasis q) ℂ ∧
        IsBlockDiag (V * Vᴴ) (Uᴴ * H * U) ∧ ‖(1 : QubitOp q) - U‖ ≤ η ∧
          ‖Vᴴ * (Uᴴ * H * U) * V - A‖ ≤ ε := Iff.rfl

/-- `H` is a `(q, η, ε)`-Hamiltonian embedding of `A` (`defn:embedding`, `main.tex:286-294`) if
there exists an isometric embedding `V` onto a subspace `S ⊂ ℂ^(2^q)` and a unitary `U` such that
`IsEmbeddingWith q η ε H A V U`. -/
@[expose] def IsEmbedding (q : ℕ) (η ε : ℝ) (H : QubitOp q) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : TargetOp ι) : Prop :=
  ∃ (V : Matrix (QubitBasis q) ι ℂ) (U : QubitOp q), IsEmbeddingWith q η ε H A V U

theorem isEmbedding_def (q : ℕ) (η ε : ℝ) (H : QubitOp q) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : TargetOp ι) :
    IsEmbedding q η ε H A ↔
      ∃ (V : Matrix (QubitBasis q) ι ℂ) (U : QubitOp q), IsEmbeddingWith q η ε H A V U :=
  Iff.rfl

theorem IsEmbeddingWith.toIsEmbedding {q : ℕ} {η ε : ℝ} {H : QubitOp q} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : TargetOp ι} {V : Matrix (QubitBasis q) ι ℂ} {U : QubitOp q}
    (h : IsEmbeddingWith q η ε H A V U) : IsEmbedding q η ε H A :=
  ⟨V, U, h⟩

theorem IsEmbeddingWith.eta_nonneg {q : ℕ} {η ε : ℝ} {H : QubitOp q} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : TargetOp ι} {V : Matrix (QubitBasis q) ι ℂ} {U : QubitOp q}
    (h : IsEmbeddingWith q η ε H A V U) : 0 ≤ η :=
  (norm_nonneg _).trans h.2.2.2.1

theorem IsEmbeddingWith.eps_nonneg {q : ℕ} {η ε : ℝ} {H : QubitOp q} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : TargetOp ι} {V : Matrix (QubitBasis q) ι ℂ} {U : QubitOp q}
    (h : IsEmbeddingWith q η ε H A V U) : 0 ≤ ε :=
  (norm_nonneg _).trans h.2.2.2.2

theorem IsEmbeddingWith.ambient_error_le {q : ℕ} {η ε : ℝ} {H : QubitOp q} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : TargetOp ι} {V : Matrix (QubitBasis q) ι ℂ} {U : QubitOp q}
    (h : IsEmbeddingWith q η ε H A V U) :
    ‖(V * Vᴴ) * (Uᴴ * H * U) * (V * Vᴴ) - V * A * Vᴴ‖ ≤ ε := by
  rw [l2_opNorm_proj_sub_conj_eq h.1]
  exact h.2.2.2.2

/-- Exact `(q, 0, 0)`-embedding with `U = 1` when `Vᴴ * H * V = A` and `H` is block-diagonal
for `V * Vᴴ`. -/
theorem isEmbeddingWith_exact {q : ℕ} {H : QubitOp q} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : TargetOp ι} {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V)
    (hbd : IsBlockDiag (V * Vᴴ) H) (hA : Vᴴ * H * V = A) :
    IsEmbeddingWith q 0 0 H A V 1 :=
  ⟨hV, Matrix.mem_unitaryGroup_iff.mpr (by simp), by simpa using hbd, by simp, by simp [hA]⟩

/-! ### 3. Multi-Qubit Pauli Operators and Computational-Basis Code Isometries -/

/-- Single-qubit Pauli-`X` acting on qubit `i` of a `q`-qubit register. -/
def pauliXAt {q : ℕ} (i : Fin q) : QubitOp q :=
  Matrix.pauliHermOp (Pi.single i 1) 0

/-- Single-qubit Pauli-`Y` acting on qubit `i` of a `q`-qubit register. -/
def pauliYAt {q : ℕ} (i : Fin q) : QubitOp q :=
  Matrix.pauliHermOp (Pi.single i 1) (Pi.single i 1)

/-- Single-qubit Pauli-`Z` acting on qubit `i` of a `q`-qubit register. -/
def pauliZAt {q : ℕ} (i : Fin q) : QubitOp q :=
  Matrix.pauliHermOp 0 (Pi.single i 1)

/-- Single-qubit number operator `n̂_i = (I - Z_i) / 2` (`eqn:number-operator`). -/
def numberOpAt {q : ℕ} (i : Fin q) : QubitOp q :=
  ((2 : ℂ)⁻¹) • (1 - pauliZAt i)

theorem pauliXAt_def {q : ℕ} (i : Fin q) :
    pauliXAt i = Matrix.pauliHermOp (Pi.single i 1) 0 := by
  unfold pauliXAt; rfl

theorem pauliYAt_def {q : ℕ} (i : Fin q) :
    pauliYAt i = Matrix.pauliHermOp (Pi.single i 1) (Pi.single i 1) := by
  unfold pauliYAt; rfl

theorem pauliZAt_def {q : ℕ} (i : Fin q) :
    pauliZAt i = Matrix.pauliHermOp 0 (Pi.single i 1) := by
  unfold pauliZAt; rfl

theorem numberOpAt_def {q : ℕ} (i : Fin q) :
    numberOpAt i = ((2 : ℂ)⁻¹) • (1 - pauliZAt i) := by
  unfold numberOpAt; rfl

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma sum_pi_single_mul_pi_single {q : ℕ} (i : Fin q) :
    ∑ k : Fin q,
      (((Pi.single i (1 : ZMod 2) : QubitBasis q) k) *
        ((Pi.single i (1 : ZMod 2) : QubitBasis q) k)).val = 1 := by
  rw [Finset.sum_eq_single i]
  · simp; rfl
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma dotProduct_pi_single_left {q : ℕ} (i : Fin q) (x : QubitBasis q) :
    ((Pi.single i (1 : ZMod 2) : QubitBasis q) ⬝ᵥ x) = x i := by
  rw [dotProduct, Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp, grind =] theorem pauliXAt_apply {q : ℕ} (i : Fin q) (σ τ : QubitBasis q) :
    pauliXAt i σ τ = if σ = τ + Pi.single i 1 then 1 else 0 := by
  simp [pauliXAt_def, Matrix.pauliHermOp_eq_smul_pauliOp, Matrix.pauliOp_apply]

@[simp, grind =] theorem pauliZAt_apply {q : ℕ} (i : Fin q) (σ τ : QubitBasis q) :
    pauliZAt i σ τ = if σ = τ then (-1 : ℂ) ^ (τ i).val else 0 := by
  simp only [pauliZAt_def, Matrix.pauliHermOp_eq_smul_pauliOp, Pi.zero_apply, zero_mul,
    ZMod.val_zero, Finset.sum_const_zero, pow_zero, one_smul, Matrix.pauliOp_apply, add_zero]
  split_ifs with h
  · rw [dotProduct_pi_single_left]
  · rfl

@[simp, grind =] theorem pauliYAt_apply {q : ℕ} (i : Fin q) (σ τ : QubitBasis q) :
    pauliYAt i σ τ = if σ = τ + Pi.single i 1 then Complex.I * (-1 : ℂ) ^ (τ i).val else 0 := by
  simp only [pauliYAt_def, Matrix.pauliHermOp_eq_smul_pauliOp, sum_pi_single_mul_pi_single,
    Matrix.smul_apply, Matrix.pauliOp_apply, smul_eq_mul, pow_one]
  split_ifs with h
  · rw [dotProduct_pi_single_left]
  · simp

@[simp, grind =] theorem numberOpAt_apply {q : ℕ} (i : Fin q) (σ τ : QubitBasis q) :
    numberOpAt i σ τ = if σ = τ ∧ τ i = 1 then 1 else 0 := by
  rw [numberOpAt_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, pauliZAt_apply,
    smul_eq_mul]
  by_cases hst : σ = τ
  · rcases zmod2_cases (τ i) with h0 | h1
    · simp [hst, h0]
    · simp only [hst, ↓reduceIte, h1, show (1 : ZMod 2).val = 1 by rfl, pow_one, and_self]
      norm_num
  · simp [hst]

private lemma zmod2_add_add_cancel (a : ZMod 2) : a + 1 + 1 = a := by
  revert a; decide

private lemma qubit_single_symm {q : ℕ} {i : Fin q} {σ τ : QubitBasis q}
    (h : σ = τ + Pi.single i 1) : τ = σ + Pi.single i 1 := by
  subst h; ext k
  by_cases hki : k = i
  · subst hki; simp [zmod2_add_add_cancel]
  · simp [Pi.single_eq_of_ne hki]

private lemma pauliY_conj_factor (a b : ZMod 2) (h : b = a + 1) :
    star (Complex.I * (-1 : ℂ) ^ a.val) = Complex.I * (-1 : ℂ) ^ b.val := by
  subst h
  rcases zmod2_cases a with rfl | rfl
  · simp [show (1 : ZMod 2).val = 1 by rfl]
  · simp [show (1 + 1 : ZMod 2) = 0 by decide, show (1 : ZMod 2).val = 1 by rfl]

@[simp] theorem isHermitian_pauliXAt {q : ℕ} (i : Fin q) : (pauliXAt i).IsHermitian := by
  ext σ τ; simp only [Matrix.conjTranspose_apply, pauliXAt_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (qubit_single_symm h1) h2
  · exact absurd (qubit_single_symm h2) h1
  · simp

@[simp] theorem isHermitian_pauliZAt {q : ℕ} (i : Fin q) : (pauliZAt i).IsHermitian := by
  ext σ τ; simp only [Matrix.conjTranspose_apply, pauliZAt_apply]
  split_ifs with h1 h2 h2
  · subst h1; simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

@[simp] theorem isHermitian_pauliYAt {q : ℕ} (i : Fin q) : (pauliYAt i).IsHermitian := by
  ext σ τ; simp only [Matrix.conjTranspose_apply, pauliYAt_apply]
  split_ifs with h1 h2 h2
  · have hi := congrFun (qubit_single_symm h2) i
    simp only [Pi.add_apply, Pi.single_eq_same] at hi
    exact pauliY_conj_factor (σ i) (τ i) hi
  · exact absurd (qubit_single_symm h1) h2
  · exact absurd (qubit_single_symm h2) h1
  · simp

@[simp] theorem isHermitian_numberOpAt {q : ℕ} (i : Fin q) : (numberOpAt i).IsHermitian := by
  rw [numberOpAt_def, Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
    map_inv₀, map_ofNat, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    (isHermitian_pauliZAt i).eq]

@[simp] theorem pauliXAt_mul_self {q : ℕ} (i : Fin q) : pauliXAt i * pauliXAt i = 1 :=
  Matrix.pauliHermOp_mul_self _ _

@[simp] theorem pauliYAt_mul_self {q : ℕ} (i : Fin q) : pauliYAt i * pauliYAt i = 1 :=
  Matrix.pauliHermOp_mul_self _ _

@[simp] theorem pauliZAt_mul_self {q : ℕ} (i : Fin q) : pauliZAt i * pauliZAt i = 1 :=
  Matrix.pauliHermOp_mul_self _ _

@[simp] theorem numberOpAt_mul_self {q : ℕ} (i : Fin q) :
    numberOpAt i * numberOpAt i = numberOpAt i := by
  ext σ τ
  simp only [Matrix.mul_apply, numberOpAt_apply]
  by_cases hst : σ = τ
  · subst hst
    by_cases h1 : σ i = 1
    · simp only [h1, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single σ]
      · simp [h1]
      · intro x _ hx; simp [Ne.symm hx]
      · intro hi; exact absurd (Finset.mem_univ σ) hi
    · simp only [h1, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx : x = σ
      · subst hx; simp [h1]
      · simp [Ne.symm hx]
  · simp only [hst, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : σ = x
    · subst hx; simp [hst]
    · simp [hx]

/-- Pauli-weight bound: `H` is `w`-local if it lies in the `ℝ`-linear span of Hermitian Pauli
tensor products `Matrix.pauliHermOp a b` of symplectic weight at most `w`. -/
def HasMaxPauliWeight {q : ℕ} (w : ℕ) (H : QubitOp q) : Prop :=
  H ∈ Submodule.span ℝ
    {P : QubitOp q | ∃ a b : QubitBasis q,
      QuantumCode.pauliSymplecticWeight a b ≤ w ∧ P = Matrix.pauliHermOp a b}

theorem hasMaxPauliWeight_def {q : ℕ} (w : ℕ) (H : QubitOp q) :
    HasMaxPauliWeight w H ↔ H ∈ Submodule.span ℝ
      {P : QubitOp q | ∃ a b : QubitBasis q,
        QuantumCode.pauliSymplecticWeight a b ≤ w ∧ P = Matrix.pauliHermOp a b} :=
  Iff.rfl

theorem hasMaxPauliWeight_mono {q : ℕ} {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) {H : QubitOp q}
    (h : HasMaxPauliWeight w₁ H) : HasMaxPauliWeight w₂ H :=
  Submodule.span_mono (by rintro P ⟨a, b, ha, hP⟩; exact ⟨a, b, ha.trans hw, hP⟩) h

theorem hasMaxPauliWeight_zero {q : ℕ} (w : ℕ) : HasMaxPauliWeight w (0 : QubitOp q) :=
  Submodule.zero_mem _

theorem hasMaxPauliWeight_add {q : ℕ} {w : ℕ} {H₁ H₂ : QubitOp q}
    (h₁ : HasMaxPauliWeight w H₁) (h₂ : HasMaxPauliWeight w H₂) :
    HasMaxPauliWeight w (H₁ + H₂) :=
  Submodule.add_mem _ h₁ h₂

theorem hasMaxPauliWeight_sub {q : ℕ} {w : ℕ} {H₁ H₂ : QubitOp q}
    (h₁ : HasMaxPauliWeight w H₁) (h₂ : HasMaxPauliWeight w H₂) :
    HasMaxPauliWeight w (H₁ - H₂) :=
  Submodule.sub_mem _ h₁ h₂

theorem hasMaxPauliWeight_smul {q : ℕ} {w : ℕ} (c : ℝ) {H : QubitOp q}
    (h : HasMaxPauliWeight w H) : HasMaxPauliWeight w ((c : ℂ) • H) := by
  change c • H ∈ _
  exact Submodule.smul_mem _ c h

theorem hasMaxPauliWeight_one {q : ℕ} (w : ℕ) : HasMaxPauliWeight w (1 : QubitOp q) :=
  Submodule.subset_span ⟨0, 0, by simp, (by
    rw [Matrix.pauliHermOp_eq_smul_pauliOp]; simp)⟩

private lemma pauliSymplecticWeight_pi_single_le {q : ℕ} (i : Fin q) (a b : ZMod 2) :
    QuantumCode.pauliSymplecticWeight (if a = 0 then 0 else Pi.single i 1)
      (if b = 0 then 0 else Pi.single i 1) ≤ 1 := by
  rw [QuantumCode.pauliSymplecticWeight_def]
  calc (Finset.univ.filter fun k : Fin q ↦ _).card
      ≤ ({i} : Finset (Fin q)).card := Finset.card_le_card (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hk ⊢
        by_contra hki
        rcases hk with h | h <;> split_ifs at h <;> simp [Pi.single_eq_of_ne hki] at h)
    _ = 1 := Finset.card_singleton i

private lemma pauliSymplecticWeight_pair_le_two {q : ℕ} (i j : Fin q)
    (a b : QubitBasis q)
    (ha : ∀ k, k ≠ i → k ≠ j → a k = 0) (hb : ∀ k, k ≠ i → k ≠ j → b k = 0) :
    QuantumCode.pauliSymplecticWeight a b ≤ 2 := by
  rw [QuantumCode.pauliSymplecticWeight_def]
  calc (Finset.univ.filter fun k : Fin q ↦ _).card
      ≤ ({i, j} : Finset (Fin q)).card := Finset.card_le_card (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hk ⊢
        by_contra hnot
        push Not at hnot
        rcases hk with h | h
        · exact h (ha k hnot.1 hnot.2)
        · exact h (hb k hnot.1 hnot.2))
    _ ≤ 2 := Finset.card_le_two

theorem hasMaxPauliWeight_pauliXAt {q : ℕ} (i : Fin q) : HasMaxPauliWeight 1 (pauliXAt i) :=
  Submodule.subset_span ⟨Pi.single i 1, 0, by
    simpa using pauliSymplecticWeight_pi_single_le i 1 0, pauliXAt_def i⟩

theorem hasMaxPauliWeight_pauliYAt {q : ℕ} (i : Fin q) : HasMaxPauliWeight 1 (pauliYAt i) :=
  Submodule.subset_span ⟨Pi.single i 1, Pi.single i 1, by
    simpa using pauliSymplecticWeight_pi_single_le i 1 1, pauliYAt_def i⟩

theorem hasMaxPauliWeight_pauliZAt {q : ℕ} (i : Fin q) : HasMaxPauliWeight 1 (pauliZAt i) :=
  Submodule.subset_span ⟨0, Pi.single i 1, by
    simpa using pauliSymplecticWeight_pi_single_le i 0 1, pauliZAt_def i⟩

theorem hasMaxPauliWeight_numberOpAt {q : ℕ} (i : Fin q) : HasMaxPauliWeight 1 (numberOpAt i) := by
  rw [numberOpAt_def, show ((2 : ℂ)⁻¹) = ((2⁻¹ : ℝ) : ℂ) by norm_num]
  exact hasMaxPauliWeight_smul _ (hasMaxPauliWeight_sub (hasMaxPauliWeight_one 1)
    (hasMaxPauliWeight_pauliZAt i))

theorem hasMaxPauliWeight_pauliHermOp {q : ℕ} (a b : QubitBasis q) :
    HasMaxPauliWeight (QuantumCode.pauliSymplecticWeight a b) (Matrix.pauliHermOp a b) :=
  Submodule.subset_span ⟨a, b, le_rfl, rfl⟩

/-- `pauliZAt i * pauliZAt j` has Pauli weight at most `2`. -/
theorem hasMaxPauliWeight_pauliZAt_mul {q : ℕ} (i j : Fin q) :
    HasMaxPauliWeight 2 (pauliZAt i * pauliZAt j) := by
  have heq : pauliZAt i * pauliZAt j = Matrix.pauliHermOp 0 (Pi.single i 1 + Pi.single j 1) := by
    simp only [pauliZAt_def, Matrix.pauliHermOp_eq_smul_pauliOp, Pi.zero_apply, zero_mul,
      ZMod.val_zero, Finset.sum_const_zero, pow_zero, one_smul, Matrix.pauliOp_mul, dotProduct_zero,
      add_zero]
  rw [heq]
  exact hasMaxPauliWeight_mono (pauliSymplecticWeight_pair_le_two i j 0 _ (fun _ _ _ ↦ rfl)
    (fun k hki hkj ↦ by simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]))
    (hasMaxPauliWeight_pauliHermOp _ _)

/-- `pauliXAt i * pauliXAt j` has Pauli weight at most `2`. -/
theorem hasMaxPauliWeight_pauliXAt_mul {q : ℕ} (i j : Fin q) :
    HasMaxPauliWeight 2 (pauliXAt i * pauliXAt j) := by
  have heq : pauliXAt i * pauliXAt j = Matrix.pauliHermOp (Pi.single i 1 + Pi.single j 1) 0 := by
    simp only [pauliXAt_def, Matrix.pauliHermOp_eq_smul_pauliOp, Pi.zero_apply, mul_zero,
      ZMod.val_zero, Finset.sum_const_zero, pow_zero, one_smul, Matrix.pauliOp_mul, zero_dotProduct,
      add_zero]
  rw [heq]
  exact hasMaxPauliWeight_mono (pauliSymplecticWeight_pair_le_two i j _ 0
    (fun k hki hkj ↦ by simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]) (fun _ _ _ ↦ rfl))
    (hasMaxPauliWeight_pauliHermOp _ _)

private lemma dotProduct_pi_single_ne {q : ℕ} {i j : Fin q} (hij : i ≠ j) :
    (Pi.single i (1 : ZMod 2) : QubitBasis q) ⬝ᵥ Pi.single j (1 : ZMod 2) = 0 := by
  rw [dotProduct]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hki : k = i
  · subst hki; simp [Pi.single_eq_of_ne hij]
  · simp [Pi.single_eq_of_ne hki]

/-- `pauliYAt i * pauliYAt j` for distinct `i ≠ j` has Pauli weight at most `2`. -/
theorem hasMaxPauliWeight_pauliYAt_mul {q : ℕ} {i j : Fin q} (hij : i ≠ j) :
    HasMaxPauliWeight 2 (pauliYAt i * pauliYAt j) := by
  have hpi : (Pi.single i (1 : ZMod 2) : QubitBasis q) ⬝ᵥ Pi.single j (1 : ZMod 2) = 0 :=
    dotProduct_pi_single_ne hij
  have hsum : ∑ k : Fin q,
      (((Pi.single i (1 : ZMod 2) + Pi.single j 1 : QubitBasis q) k) *
        ((Pi.single i (1 : ZMod 2) + Pi.single j 1 : QubitBasis q) k)).val = 2 := by
    rw [Finset.sum_eq_add i j hij]
    · simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm]; rfl
    · intro k _ hk; simp [Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2]
    · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have heq : pauliYAt i * pauliYAt j =
      Matrix.pauliHermOp (Pi.single i 1 + Pi.single j 1) (Pi.single i 1 + Pi.single j 1) := by
    simp only [pauliYAt_def, Matrix.pauliHermOp_eq_smul_pauliOp, sum_pi_single_mul_pi_single,
      pow_one, smul_mul_smul_comm, Complex.I_mul_I, Matrix.pauliOp_mul, hpi, ZMod.val_zero,
      pow_zero, one_smul, hsum, Complex.I_sq, neg_smul]
  rw [heq]
  exact hasMaxPauliWeight_mono (pauliSymplecticWeight_pair_le_two i j _ _
    (fun k hki hkj ↦ by simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj])
    (fun k hki hkj ↦ by simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]))
    (hasMaxPauliWeight_pauliHermOp _ _)

/-- `(pauliXAt i * pauliYAt j)` for `i ≠ j` has Pauli weight at most `2`. -/
theorem hasMaxPauliWeight_pauliXAt_mul_pauliYAt {q : ℕ} {i j : Fin q} (hij : i ≠ j) :
    HasMaxPauliWeight 2 (pauliXAt i * pauliYAt j) := by
  have hsum : ∑ k : Fin q,
      (((Pi.single i (1 : ZMod 2) + Pi.single j 1 : QubitBasis q) k) *
        ((Pi.single j (1 : ZMod 2) : QubitBasis q) k)).val = 1 := by
    rw [Finset.sum_eq_single j]
    · simp [Pi.single_eq_of_ne hij.symm]; rfl
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have heq : pauliXAt i * pauliYAt j =
      Matrix.pauliHermOp (Pi.single i 1 + Pi.single j 1) (Pi.single j 1) := by
    simp only [pauliXAt_def, pauliYAt_def, Matrix.pauliHermOp_eq_smul_pauliOp, Pi.zero_apply,
      mul_zero, ZMod.val_zero, Finset.sum_const_zero, pow_zero, one_smul,
      sum_pi_single_mul_pi_single, pow_one, mul_smul_comm, Matrix.pauliOp_mul, zero_dotProduct,
      zero_add, hsum]
  rw [heq]
  exact hasMaxPauliWeight_mono (pauliSymplecticWeight_pair_le_two i j _ _
    (fun k hki hkj ↦ by simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj])
    (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj]))
    (hasMaxPauliWeight_pauliHermOp _ _)

/-- `(pauliYAt i * pauliXAt j)` for `i ≠ j` has Pauli weight at most `2`. -/
theorem hasMaxPauliWeight_pauliYAt_mul_pauliXAt {q : ℕ} {i j : Fin q} (hij : i ≠ j) :
    HasMaxPauliWeight 2 (pauliYAt i * pauliXAt j) := by
  have hpi : (Pi.single i (1 : ZMod 2) : QubitBasis q) ⬝ᵥ Pi.single j (1 : ZMod 2) = 0 :=
    dotProduct_pi_single_ne hij
  have hsum : ∑ k : Fin q,
      (((Pi.single i (1 : ZMod 2) + Pi.single j 1 : QubitBasis q) k) *
        ((Pi.single i (1 : ZMod 2) : QubitBasis q) k)).val = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [Pi.single_eq_of_ne hij]; rfl
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have heq : pauliYAt i * pauliXAt j =
      Matrix.pauliHermOp (Pi.single i 1 + Pi.single j 1) (Pi.single i 1) := by
    simp only [pauliYAt_def, pauliXAt_def, Matrix.pauliHermOp_eq_smul_pauliOp, Pi.zero_apply,
      mul_zero, ZMod.val_zero, Finset.sum_const_zero, pow_zero, one_smul,
      sum_pi_single_mul_pi_single, pow_one, smul_mul_assoc, Matrix.pauliOp_mul, hpi, add_zero, hsum]
  rw [heq]
  exact hasMaxPauliWeight_mono (pauliSymplecticWeight_pair_le_two i j _ _
    (fun k hki hkj ↦ by simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj])
    (fun k hki _ ↦ by simp [Pi.single_eq_of_ne hki]))
    (hasMaxPauliWeight_pauliHermOp _ _)

/-- Hardware-efficient IonQ Aria-1 Hamiltonian class (`main.tex:489-492`): real linear combination
of single-qubit Paulis `a X_j + b Y_j + c Z_j`, identity, and 2-qubit rotated-`XY` couplings
`(cos φ₁ X_j + sin φ₁ Y_j)(cos φ₂ X_k + sin φ₂ Y_k)`. -/
def IsIonQModelOp {q : ℕ} (H : QubitOp q) : Prop :=
  H ∈ Submodule.span ℝ
    ({(1 : QubitOp q)} ∪
      {M | ∃ (j : Fin q) (a b c : ℝ),
        M = (a : ℂ) • pauliXAt j + (b : ℂ) • pauliYAt j + (c : ℂ) • pauliZAt j} ∪
      {M | ∃ (j k : Fin q) (φ₁ φ₂ : ℝ), j ≠ k ∧
        M = ((Real.cos φ₁ : ℂ) • pauliXAt j + (Real.sin φ₁ : ℂ) • pauliYAt j) *
            ((Real.cos φ₂ : ℂ) • pauliXAt k + (Real.sin φ₂ : ℂ) • pauliYAt k)})

/-- Hardware-efficient QuEra Aquila Hamiltonian class (`main.tex:494-498`): real single-qubit
fields `a X_j + b Y_j + c Z_j` plus scalar shifts and positive-coupling `ZZ` interactions
`α Z_j Z_k` (`0 ≤ α`). -/
def IsQuEraModelOp {q : ℕ} (H : QubitOp q) : Prop :=
  H ∈ AddSubmonoid.closure
    ({M | ∃ (c : ℝ), M = (c : ℂ) • (1 : QubitOp q)} ∪
      {M | ∃ (j : Fin q) (a b c : ℝ),
        M = (a : ℂ) • pauliXAt j + (b : ℂ) • pauliYAt j + (c : ℂ) • pauliZAt j} ∪
      {M | ∃ (j k : Fin q) (α : ℝ), j ≠ k ∧ 0 ≤ α ∧ M = (α : ℂ) • (pauliZAt j * pauliZAt k)})

theorem isIonQModelOp_def {q : ℕ} (H : QubitOp q) :
    IsIonQModelOp H ↔ H ∈ Submodule.span ℝ
      ({(1 : QubitOp q)} ∪
        {M | ∃ (j : Fin q) (a b c : ℝ),
          M = (a : ℂ) • pauliXAt j + (b : ℂ) • pauliYAt j + (c : ℂ) • pauliZAt j} ∪
        {M | ∃ (j k : Fin q) (φ₁ φ₂ : ℝ), j ≠ k ∧
          M = ((Real.cos φ₁ : ℂ) • pauliXAt j + (Real.sin φ₁ : ℂ) • pauliYAt j) *
              ((Real.cos φ₂ : ℂ) • pauliXAt k + (Real.sin φ₂ : ℂ) • pauliYAt k)}) :=
  Iff.rfl

theorem isQuEraModelOp_def {q : ℕ} (H : QubitOp q) :
    IsQuEraModelOp H ↔ H ∈ AddSubmonoid.closure
      ({M | ∃ (c : ℝ), M = (c : ℂ) • (1 : QubitOp q)} ∪
        {M | ∃ (j : Fin q) (a b c : ℝ),
          M = (a : ℂ) • pauliXAt j + (b : ℂ) • pauliYAt j + (c : ℂ) • pauliZAt j} ∪
        {M | ∃ (j k : Fin q) (α : ℝ), j ≠ k ∧ 0 ≤ α ∧ M = (α : ℂ) • (pauliZAt j * pauliZAt k)}) :=
  Iff.rfl

theorem isIonQModelOp_zero {q : ℕ} : IsIonQModelOp (0 : QubitOp q) :=
  Submodule.zero_mem _

theorem isIonQModelOp_one {q : ℕ} : IsIonQModelOp (1 : QubitOp q) :=
  Submodule.subset_span (Or.inl (Or.inl rfl))

theorem isIonQModelOp_add {q : ℕ} {H₁ H₂ : QubitOp q}
    (h₁ : IsIonQModelOp H₁) (h₂ : IsIonQModelOp H₂) : IsIonQModelOp (H₁ + H₂) :=
  Submodule.add_mem _ h₁ h₂

theorem isIonQModelOp_sub {q : ℕ} {H₁ H₂ : QubitOp q}
    (h₁ : IsIonQModelOp H₁) (h₂ : IsIonQModelOp H₂) : IsIonQModelOp (H₁ - H₂) :=
  Submodule.sub_mem _ h₁ h₂

theorem isIonQModelOp_smul {q : ℕ} (c : ℝ) {H : QubitOp q}
    (h : IsIonQModelOp H) : IsIonQModelOp ((c : ℂ) • H) := by
  change c • H ∈ _
  exact Submodule.smul_mem _ c h

theorem isIonQModelOp_sum {q : ℕ} {α : Type*} (s : Finset α) (f : α → QubitOp q)
    (hf : ∀ x ∈ s, IsIonQModelOp (f x)) : IsIonQModelOp (∑ x ∈ s, f x) :=
  Submodule.sum_mem _ hf

theorem isIonQModelOp_pauliXAt {q : ℕ} (j : Fin q) : IsIonQModelOp (pauliXAt j) :=
  Submodule.subset_span (Or.inl (Or.inr ⟨j, 1, 0, 0, by simp⟩))

theorem isIonQModelOp_pauliYAt {q : ℕ} (j : Fin q) : IsIonQModelOp (pauliYAt j) :=
  Submodule.subset_span (Or.inl (Or.inr ⟨j, 0, 1, 0, by simp⟩))

theorem isIonQModelOp_pauliZAt {q : ℕ} (j : Fin q) : IsIonQModelOp (pauliZAt j) :=
  Submodule.subset_span (Or.inl (Or.inr ⟨j, 0, 0, 1, by simp⟩))

theorem isIonQModelOp_numberOpAt {q : ℕ} (j : Fin q) : IsIonQModelOp (numberOpAt j) := by
  rw [numberOpAt_def, smul_sub, show ((2 : ℂ)⁻¹) = ((2⁻¹ : ℝ) : ℂ) by norm_num]
  exact isIonQModelOp_sub (isIonQModelOp_smul _ isIonQModelOp_one)
    (isIonQModelOp_smul _ (isIonQModelOp_pauliZAt j))

theorem isIonQModelOp_pauliXAt_mul {q : ℕ} {j k : Fin q} (hjk : j ≠ k) :
    IsIonQModelOp (pauliXAt j * pauliXAt k) :=
  Submodule.subset_span (Or.inr ⟨j, k, 0, 0, hjk, by simp⟩)

theorem isIonQModelOp_pauliYAt_mul {q : ℕ} {j k : Fin q} (hjk : j ≠ k) :
    IsIonQModelOp (pauliYAt j * pauliYAt k) :=
  Submodule.subset_span (Or.inr ⟨j, k, Real.pi / 2, Real.pi / 2, hjk, by simp⟩)

theorem isIonQModelOp_pauliXAt_mul_pauliYAt {q : ℕ} {j k : Fin q} (hjk : j ≠ k) :
    IsIonQModelOp (pauliXAt j * pauliYAt k) :=
  Submodule.subset_span (Or.inr ⟨j, k, 0, Real.pi / 2, hjk, by simp⟩)

theorem isIonQModelOp_pauliYAt_mul_pauliXAt {q : ℕ} {j k : Fin q} (hjk : j ≠ k) :
    IsIonQModelOp (pauliYAt j * pauliXAt k) :=
  Submodule.subset_span (Or.inr ⟨j, k, Real.pi / 2, 0, hjk, by simp⟩)

theorem isQuEraModelOp_zero {q : ℕ} : IsQuEraModelOp (0 : QubitOp q) :=
  AddSubmonoid.zero_mem _

theorem isQuEraModelOp_add {q : ℕ} {H₁ H₂ : QubitOp q}
    (h₁ : IsQuEraModelOp H₁) (h₂ : IsQuEraModelOp H₂) : IsQuEraModelOp (H₁ + H₂) :=
  AddSubmonoid.add_mem _ h₁ h₂

theorem isQuEraModelOp_sum {q : ℕ} {α : Type*} (s : Finset α) (f : α → QubitOp q)
    (hf : ∀ x ∈ s, IsQuEraModelOp (f x)) : IsQuEraModelOp (∑ x ∈ s, f x) :=
  AddSubmonoid.sum_mem _ hf

theorem isQuEraModelOp_smul_one {q : ℕ} (c : ℝ) :
    IsQuEraModelOp ((c : ℂ) • (1 : QubitOp q)) :=
  AddSubmonoid.subset_closure (Or.inl (Or.inl ⟨c, rfl⟩))

theorem isQuEraModelOp_smul_pauliXAt {q : ℕ} (c : ℝ) (j : Fin q) :
    IsQuEraModelOp ((c : ℂ) • pauliXAt j) :=
  AddSubmonoid.subset_closure (Or.inl (Or.inr ⟨j, c, 0, 0, by simp⟩))

theorem isQuEraModelOp_smul_pauliYAt {q : ℕ} (c : ℝ) (j : Fin q) :
    IsQuEraModelOp ((c : ℂ) • pauliYAt j) :=
  AddSubmonoid.subset_closure (Or.inl (Or.inr ⟨j, 0, c, 0, by simp⟩))

theorem isQuEraModelOp_smul_pauliZAt {q : ℕ} (c : ℝ) (j : Fin q) :
    IsQuEraModelOp ((c : ℂ) • pauliZAt j) :=
  AddSubmonoid.subset_closure (Or.inl (Or.inr ⟨j, 0, 0, c, by simp⟩))

theorem isQuEraModelOp_smul_pauliZAt_mul {q : ℕ} {j k : Fin q} (hjk : j ≠ k) {α : ℝ}
    (hα : 0 ≤ α) : IsQuEraModelOp ((α : ℂ) • (pauliZAt j * pauliZAt k)) :=
  AddSubmonoid.subset_closure (Or.inr ⟨j, k, α, hjk, hα, rfl⟩)

/-! ### 4. Computational-Basis Lift and Kronecker Register Composition -/

/-- Column isometry lifting `code : ι → QubitBasis q` into `Matrix (QubitBasis q) ι ℂ`. -/
def basisLift {q : ℕ} {ι : Type*} (code : ι → QubitBasis q) :
    Matrix (QubitBasis q) ι ℂ :=
  Matrix.of fun σ i ↦ if σ = code i then 1 else 0

@[simp, grind =] theorem basisLift_apply {q : ℕ} {ι : Type*}
    (code : ι → QubitBasis q) (σ : QubitBasis q) (i : ι) :
    basisLift code σ i = if σ = code i then 1 else 0 := by
  unfold basisLift; rfl

theorem isIsometry_basisLift {q : ℕ} {ι : Type*} [DecidableEq ι] {code : ι → QubitBasis q}
    (hinj : Function.Injective code) : IsIsometry (basisLift code) := by
  rw [isIsometry_def]
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, basisLift_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    by_cases h1 : σ = code i
    · subst h1
      have hne : code i ≠ code j := fun h ↦ hij (hinj h)
      simp [hne]
    · simp [h1]

@[simp] theorem basisLift_conjTranspose_mul_mul {q : ℕ} {ι : Type*}
    (code : ι → QubitBasis q) (M : QubitOp q) (i j : ι) :
    ((basisLift code)ᴴ * M * basisLift code) i j = M (code i) (code j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, basisLift_apply]
  rw [Finset.sum_eq_single (code j)]
  · rw [Finset.sum_eq_single (code i)]
    · simp
    · intro σ _ hσ; simp [hσ]
    · intro hi; exact absurd (Finset.mem_univ (code i)) hi
  · intro τ _ hτ; simp [hτ]
  · intro hj; exact absurd (Finset.mem_univ (code j)) hj

theorem basisLift_proj_apply {q : ℕ} {ι : Type*} [Fintype ι]
    {code : ι → QubitBasis q} (hinj : Function.Injective code) (σ τ : QubitBasis q) :
    ((basisLift code) * (basisLift code)ᴴ) σ τ =
      if σ = τ ∧ σ ∈ Set.range code then 1 else 0 := by
  classical
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, basisLift_apply]
  by_cases hst : σ = τ
  · subst hst
    by_cases hmem : σ ∈ Set.range code
    · rcases hmem with ⟨i₀, hi₀⟩
      split_ifs with hcond
      · rw [Finset.sum_eq_single i₀]
        · simp [hi₀]
        · intro j _ hj
          have hne : σ ≠ code j := fun he ↦ hj (hinj (hi₀.trans he)).symm
          simp [hne]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      · exact absurd ⟨rfl, i₀, hi₀⟩ hcond
    · simp only [hmem, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : σ ≠ code i := fun he ↦ hmem ⟨i, he.symm⟩
      simp [hne]
  · simp only [hst, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : σ = code i
    · have h2 : τ ≠ code i := fun he ↦ hst (h1.trans he.symm)
      simp [h1, h2]
    · simp [h1]

/-- Splitting equivalence `(Fin (q₁ + q₂) → ZMod 2) ≃ (Fin q₁ → ZMod 2) × (Fin q₂ → ZMod 2)`
preserving little-endian register order: `0..q₁-1` are the first register, `q₁..q₁+q₂-1` the second.
-/
def finSplitEquiv (q₁ q₂ : ℕ) : QubitBasis (q₁ + q₂) ≃ QubitBasis q₁ × QubitBasis q₂ where
  toFun x := (fun i ↦ x (Fin.castAdd q₂ i), fun j ↦ x (Fin.natAdd q₁ j))
  invFun p k := if h : k.1 < q₁ then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - q₁, by omega⟩
  left_inv x := by
    ext k
    dsimp only
    split_ifs with hk
    · simp
    · congr 1; ext; dsimp [Fin.natAdd]; omega
  right_inv p := by
    ext k
    · simp
    · have hnot : ¬ q₁ + k.1 < q₁ := by omega
      simp [hnot]

@[simp] theorem finSplitEquiv_fst {q₁ q₂ : ℕ} (x : QubitBasis (q₁ + q₂)) (i : Fin q₁) :
    (finSplitEquiv q₁ q₂ x).1 i = x (Fin.castAdd q₂ i) := by
  unfold finSplitEquiv; rfl

@[simp] theorem finSplitEquiv_snd {q₁ q₂ : ℕ} (x : QubitBasis (q₁ + q₂)) (j : Fin q₂) :
    (finSplitEquiv q₁ q₂ x).2 j = x (Fin.natAdd q₁ j) := by
  unfold finSplitEquiv; rfl

/-- Kronecker product reindexed from `(Fin q₁ → ZMod 2) × (Fin q₂ → ZMod 2)` to
`Fin (q₁ + q₂) → ZMod 2`. -/
def kronQubit {q₁ q₂ : ℕ} (M₁ : QubitOp q₁) (M₂ : QubitOp q₂) : QubitOp (q₁ + q₂) :=
  (M₁ ⊗ₖ M₂).submatrix (finSplitEquiv q₁ q₂) (finSplitEquiv q₁ q₂)

theorem kronQubit_def {q₁ q₂ : ℕ} (M₁ : QubitOp q₁) (M₂ : QubitOp q₂) :
    kronQubit M₁ M₂ = (M₁ ⊗ₖ M₂).submatrix (finSplitEquiv q₁ q₂) (finSplitEquiv q₁ q₂) := by
  unfold kronQubit; rfl

@[simp, grind =] theorem kronQubit_apply {q₁ q₂ : ℕ} (M₁ : QubitOp q₁) (M₂ : QubitOp q₂)
    (σ τ : QubitBasis (q₁ + q₂)) :
    kronQubit M₁ M₂ σ τ =
      M₁ (finSplitEquiv q₁ q₂ σ).1 (finSplitEquiv q₁ q₂ τ).1 *
        M₂ (finSplitEquiv q₁ q₂ σ).2 (finSplitEquiv q₁ q₂ τ).2 := by
  unfold kronQubit; rfl

@[simp] theorem kronQubit_one_one {q₁ q₂ : ℕ} :
    kronQubit (1 : QubitOp q₁) (1 : QubitOp q₂) = 1 := by
  ext σ τ
  rw [kronQubit_apply, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hst : σ = τ
  · subst hst; simp
  · simp only [hst, ↓reduceIte]
    by_cases h1 : (finSplitEquiv q₁ q₂ σ).1 = (finSplitEquiv q₁ q₂ τ).1
    · have h2 : (finSplitEquiv q₁ q₂ σ).2 ≠ (finSplitEquiv q₁ q₂ τ).2 := fun he ↦
        hst ((finSplitEquiv q₁ q₂).injective (Prod.ext h1 he))
      simp [h1, h2]
    · simp [h1]

theorem kronQubit_mul {q₁ q₂ : ℕ} (A₁ B₁ : QubitOp q₁) (A₂ B₂ : QubitOp q₂) :
    kronQubit A₁ A₂ * kronQubit B₁ B₂ = kronQubit (A₁ * B₁) (A₂ * B₂) := by
  rw [kronQubit_def, kronQubit_def, kronQubit_def,
    Matrix.submatrix_mul_equiv (A₁ ⊗ₖ A₂) (B₁ ⊗ₖ B₂)
      (finSplitEquiv q₁ q₂) (finSplitEquiv q₁ q₂) (finSplitEquiv q₁ q₂),
    Matrix.mul_kronecker_mul]

theorem kronQubit_conjTranspose {q₁ q₂ : ℕ} (A₁ : QubitOp q₁) (A₂ : QubitOp q₂) :
    (kronQubit A₁ A₂)ᴴ = kronQubit A₁ᴴ A₂ᴴ := by
  rw [kronQubit_def, kronQubit_def, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]

theorem kronQubit_add_left {q₁ q₂ : ℕ} (A₁ B₁ : QubitOp q₁) (A₂ : QubitOp q₂) :
    kronQubit (A₁ + B₁) A₂ = kronQubit A₁ A₂ + kronQubit B₁ A₂ := by
  ext σ τ; simp [add_mul]

theorem kronQubit_add_right {q₁ q₂ : ℕ} (A₁ : QubitOp q₁) (A₂ B₂ : QubitOp q₂) :
    kronQubit A₁ (A₂ + B₂) = kronQubit A₁ A₂ + kronQubit A₁ B₂ := by
  ext σ τ; simp [mul_add]

theorem kronQubit_sub_left {q₁ q₂ : ℕ} (A₁ B₁ : QubitOp q₁) (A₂ : QubitOp q₂) :
    kronQubit (A₁ - B₁) A₂ = kronQubit A₁ A₂ - kronQubit B₁ A₂ := by
  ext σ τ; simp [sub_mul]

theorem kronQubit_sub_right {q₁ q₂ : ℕ} (A₁ : QubitOp q₁) (A₂ B₂ : QubitOp q₂) :
    kronQubit A₁ (A₂ - B₂) = kronQubit A₁ A₂ - kronQubit A₁ B₂ := by
  ext σ τ; simp [mul_sub]

theorem kronQubit_smul_left {q₁ q₂ : ℕ} (c : ℂ) (A₁ : QubitOp q₁) (A₂ : QubitOp q₂) :
    kronQubit (c • A₁) A₂ = c • kronQubit A₁ A₂ := by
  ext σ τ; simp [mul_assoc]

theorem kronQubit_smul_right {q₁ q₂ : ℕ} (A₁ : QubitOp q₁) (c : ℂ) (A₂ : QubitOp q₂) :
    kronQubit A₁ (c • A₂) = c • kronQubit A₁ A₂ := by
  ext σ τ; simp [mul_left_comm]

theorem l2_opNorm_kronQubit {q₁ q₂ : ℕ} (A₁ : QubitOp q₁) (A₂ : QubitOp q₂) :
    ‖kronQubit A₁ A₂‖ = ‖A₁‖ * ‖A₂‖ := by
  rw [kronQubit_def, Matrix.l2_opNorm_submatrix_equiv, Matrix.l2_opNorm_kronecker]

theorem kronQubit_mem_unitaryGroup {q₁ q₂ : ℕ} {U₁ : QubitOp q₁} {U₂ : QubitOp q₂}
    (h₁ : U₁ ∈ Matrix.unitaryGroup (QubitBasis q₁) ℂ)
    (h₂ : U₂ ∈ Matrix.unitaryGroup (QubitBasis q₂) ℂ) :
    kronQubit U₁ U₂ ∈ Matrix.unitaryGroup (QubitBasis (q₁ + q₂)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, kronQubit_conjTranspose,
    kronQubit_mul,
    show U₁ * U₁ᴴ = 1 from by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp h₁,
    show U₂ * U₂ᴴ = 1 from by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp h₂,
    kronQubit_one_one]

/-- Kronecker product of two isometries reindexed to `QubitBasis (q₁ + q₂)`. -/
def kronIsometry {q₁ q₂ : ℕ} {ι₁ ι₂ : Type*}
    (V₁ : Matrix (QubitBasis q₁) ι₁ ℂ) (V₂ : Matrix (QubitBasis q₂) ι₂ ℂ) :
    Matrix (QubitBasis (q₁ + q₂)) (ι₁ × ι₂) ℂ :=
  (V₁ ⊗ₖ V₂).submatrix (finSplitEquiv q₁ q₂) (Equiv.refl _)

theorem kronIsometry_def {q₁ q₂ : ℕ} {ι₁ ι₂ : Type*}
    (V₁ : Matrix (QubitBasis q₁) ι₁ ℂ) (V₂ : Matrix (QubitBasis q₂) ι₂ ℂ) :
    kronIsometry V₁ V₂ = (V₁ ⊗ₖ V₂).submatrix (finSplitEquiv q₁ q₂) (Equiv.refl _) := by
  unfold kronIsometry; rfl

theorem kronIsometry_isIsometry {q₁ q₂ : ℕ} {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {V₁ : Matrix (QubitBasis q₁) ι₁ ℂ} {V₂ : Matrix (QubitBasis q₂) ι₂ ℂ}
    (h₁ : IsIsometry V₁) (h₂ : IsIsometry V₂) :
    IsIsometry (kronIsometry V₁ V₂) := by
  rw [isIsometry_def, kronIsometry_def, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv (V₁ ⊗ₖ V₂)ᴴ (V₁ ⊗ₖ V₂)
      (Equiv.refl _) (finSplitEquiv q₁ q₂) (Equiv.refl _),
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h₁.eq, h₂.eq,
    Matrix.one_kronecker_one]
  simp

theorem kronIsometry_mul_conjTranspose {q₁ q₂ : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (V₁ : Matrix (QubitBasis q₁) ι₁ ℂ) (V₂ : Matrix (QubitBasis q₂) ι₂ ℂ) :
    kronIsometry V₁ V₂ * (kronIsometry V₁ V₂)ᴴ = kronQubit (V₁ * V₁ᴴ) (V₂ * V₂ᴴ) := by
  rw [kronIsometry_def, kronQubit_def, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv (V₁ ⊗ₖ V₂) (V₁ ⊗ₖ V₂)ᴴ
      (finSplitEquiv q₁ q₂) (Equiv.refl _) (finSplitEquiv q₁ q₂),
    Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]

theorem kronIsometry_conjTranspose_mul_kronQubit_mul {q₁ q₂ : ℕ} {ι₁ ι₂ : Type*}
    (V₁ : Matrix (QubitBasis q₁) ι₁ ℂ) (V₂ : Matrix (QubitBasis q₂) ι₂ ℂ)
    (M₁ : QubitOp q₁) (M₂ : QubitOp q₂) :
    (kronIsometry V₁ V₂)ᴴ * kronQubit M₁ M₂ * kronIsometry V₁ V₂ =
      (V₁ᴴ * M₁ * V₁) ⊗ₖ (V₂ᴴ * M₂ * V₂) := by
  rw [kronIsometry_def, kronQubit_def, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv (V₁ ⊗ₖ V₂)ᴴ (M₁ ⊗ₖ M₂)
      (Equiv.refl _) (finSplitEquiv q₁ q₂) (finSplitEquiv q₁ q₂),
    Matrix.submatrix_mul_equiv ((V₁ ⊗ₖ V₂)ᴴ * (M₁ ⊗ₖ M₂)) (V₁ ⊗ₖ V₂)
      (Equiv.refl _) (finSplitEquiv q₁ q₂) (Equiv.refl _),
    Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  simp

theorem isHermitian_kronQubit {q₁ q₂ : ℕ} {A₁ : QubitOp q₁} {A₂ : QubitOp q₂}
    (h₁ : A₁.IsHermitian) (h₂ : A₂.IsHermitian) : (kronQubit A₁ A₂).IsHermitian := by
  rw [Matrix.IsHermitian, kronQubit_conjTranspose, h₁.eq, h₂.eq]

end

end Papers.arxiv_2401_08550
