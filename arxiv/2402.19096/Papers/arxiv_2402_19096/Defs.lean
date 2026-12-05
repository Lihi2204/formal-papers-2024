module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathon Riddell, Curt von Keyserlingk,
   Tomaž Prosen, Bruno Bertini, "Structural Stability Hypothesis of Dual Unitary Quantum Chaos",
   arXiv:2402.19096 (v2), https://arxiv.org/abs/2402.19096, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033226. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Dual-Unitary Floquet Circuits and Space-Time Transfer Matrices

Canonical matrix, unitary-group, Pauli, Kronecker, and measure-theoretic definitions for
`arXiv:2402.19096v2` (*"Structural Stability Hypothesis of Dual Unitary Quantum Chaos"*).

## Main declarations
- `pauliVec`, `pauliMat`, `xxCoupling`, `twoQubitGate`, `singleQubitRotation`: Pauli basis,
  two-qubit interaction gates `V, W`, and single-site gates `u_x, v_x`.
- `reshuffleGate`, `IsDualUnitary`: space-time gate reshuffling (`\tilde{O}_{ki;lj} = O_{ij;kl}`)
  and the dual-unitarity predicate.
- `siteShift`, `pairEquiv`, `evenBrickLayer`, `oddBrickLayer`, `floquetOperator`: periodic
  `2L`-qubit Floquet brickwork evolution operator `U = U_o U_e`.
- `conjMat`, `opToState`, `opToStateLinearEquiv`, `doubleMomentumProj`, `disorderChannel`,
  `sffTransferMatrix`, `spectralFormFactor`: space transfer matrix `T`, double-momentum
  projectors `Y^(ν)`, and spectral form factor `K(t, L)`.
- `minimalGate`, `minimalDisorderProj`, `uhlmannFidelity`: minimal perturbed dual-unitary model
  and Uhlmann fidelity `F(\rho_\infty, \rho_{\tilde{U}})`.

## Source correspondence
- `arxiv_2.tex` (`arXiv:2402.19096v2`), Sec. 2 (`sec:setting`,
  Eqs. `eq:evolutionoperator`, `eq:localgates`, `paramVuv`, `eq:gatesVW`, `eq:SFF`, `eq:SFFU`,
  `eq:SFFTM2`, `eq:duallocalgate`, `eq:Yproj`, `eq:mapping`, `eq:model`, `eq:model2`, and
  Uhlmann fidelity).
-/

public section

namespace Papers.arxiv_2402_19096

open Matrix Complex MeasureTheory
open scoped Kronecker MatrixOrder

/-- Standard basis vector in `ℝ^3` selecting the `k`-th Pauli matrix (`k = 0, 1, 2` for
`X, Y, Z`). -/
def pauliVec (k : Fin 3) : Fin 3 → ℝ :=
  Pi.single k 1

lemma pauliVec_def (k : Fin 3) : pauliVec k = Pi.single k 1 := by rfl

@[simp]
lemma pauliVec_apply (k j : Fin 3) : pauliVec k j = if j = k then 1 else 0 := by
  simp [pauliVec, Pi.single_apply]

/-- The `k`-th `2 × 2` Pauli matrix `\sigma^{(k+1)}` via `TauCeti.pauli`. -/
def pauliMat (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (pauliVec k)

lemma pauliMat_def (k : Fin 3) : pauliMat k = TauCeti.pauli (pauliVec k) := by rfl

lemma isHermitian_pauliMat (k : Fin 3) : (pauliMat k).IsHermitian :=
  TauCeti.isHermitian_pauli (pauliVec k)

@[simp]
lemma pauliMat_conjTranspose (k : Fin 3) : (pauliMat k)ᴴ = pauliMat k :=
  (isHermitian_pauliMat k).eq

@[simp]
lemma trace_pauliMat (k : Fin 3) : (pauliMat k).trace = 0 :=
  TauCeti.trace_pauli (pauliVec k)

@[simp]
lemma pauliMat_mul_self (k : Fin 3) : pauliMat k * pauliMat k = 1 := by
  have hdot : pauliVec k ⬝ᵥ pauliVec k = 1 := by
    fin_cases k <;> simp [dotProduct]
  rw [pauliMat_def, TauCeti.pauli_mul_self, hdot]
  simp

lemma pauliMat_mem_unitaryGroup (k : Fin 3) :
    pauliMat k ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  simp [star_eq_conjTranspose]

/-- Entrywise complex conjugation `A^*` of a complex matrix `A`. -/
def conjMat {m n : Type*} (A : Matrix m n ℂ) : Matrix m n ℂ :=
  A.map star

lemma conjMat_def {m n : Type*} (A : Matrix m n ℂ) : conjMat A = A.map star := by rfl

@[simp]
lemma conjMat_apply {m n : Type*} (A : Matrix m n ℂ) (i : m) (j : n) :
    conjMat A i j = star (A i j) := by rfl

@[simp]
lemma conjMat_conjMat {m n : Type*} (A : Matrix m n ℂ) : conjMat (conjMat A) = A := by
  ext i j
  simp

@[simp]
lemma conjMat_one {n : Type*} [DecidableEq n] :
    conjMat (1 : Matrix n n ℂ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

@[simp]
lemma conjMat_zero {m n : Type*} :
    conjMat (0 : Matrix m n ℂ) = 0 := by
  ext i j
  simp

@[simp]
lemma conjMat_add {m n : Type*} (A B : Matrix m n ℂ) :
    conjMat (A + B) = conjMat A + conjMat B := by
  ext i j
  simp

@[simp]
lemma conjMat_smul {m n : Type*} (c : ℂ) (A : Matrix m n ℂ) :
    conjMat (c • A) = star c • conjMat A := by
  ext i j
  simp

@[simp]
lemma conjMat_mul {l m n : Type*} [Fintype m] (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    conjMat (A * B) = conjMat A * conjMat B := by
  ext i k
  simp [Matrix.mul_apply]

@[simp]
lemma conjMat_kronecker {l m n p : Type*}
    (A : Matrix l m ℂ) (B : Matrix n p ℂ) :
    conjMat (A ⊗ₖ B) = conjMat A ⊗ₖ conjMat B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp

@[simp]
lemma conjMat_conjTranspose {m n : Type*} (A : Matrix m n ℂ) :
    conjMat Aᴴ = (conjMat A)ᴴ := by
  ext i j
  simp

@[simp]
lemma conjMat_transpose {m n : Type*} (A : Matrix m n ℂ) :
    conjMat Aᵀ = (conjMat A)ᵀ := by
  ext i j
  simp

lemma conjMat_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    conjMat U ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  change conjMat U * (conjMat U)ᴴ = 1
  rw [← conjMat_conjTranspose, ← conjMat_mul]
  have hUU : U * Uᴴ = 1 := hU
  rw [hUU, conjMat_one]

lemma trace_conjMat {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    (conjMat A).trace = star A.trace := by
  simp [Matrix.trace]

/-- Two-qubit Pauli coupling `\sigma^{(k)} \otimes \sigma^{(k)}`. -/
def xxCoupling (k : Fin 3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  pauliMat k ⊗ₖ pauliMat k

lemma xxCoupling_def (k : Fin 3) :
    xxCoupling k = pauliMat k ⊗ₖ pauliMat k := by rfl

@[simp]
lemma xxCoupling_apply (k : Fin 3) (i j : Fin 2 × Fin 2) :
    xxCoupling k i j = pauliMat k i.1 j.1 * pauliMat k i.2 j.2 := by rfl

lemma isHermitian_xxCoupling (k : Fin 3) : (xxCoupling k).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have h1 := congr_fun (congr_fun (isHermitian_pauliMat k).eq i₁) j₁
  have h2 := congr_fun (congr_fun (isHermitian_pauliMat k).eq i₂) j₂
  simp only [Matrix.conjTranspose_apply, xxCoupling_apply] at h1 h2 ⊢
  rw [star_mul, h1, h2, mul_comm]

/-- Two-qubit entangling interaction gate
`exp(i \sum_{k=1}^3 J_k \sigma^{(k)} \otimes \sigma^{(k)})` from Eq. `eq:gatesVW` /
`paramVuv`. -/
noncomputable def twoQubitGate (J : Fin 3 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  NormedSpace.exp (I • ∑ k : Fin 3, (J k : ℂ) • xxCoupling k)

lemma twoQubitGate_def (J : Fin 3 → ℝ) :
    twoQubitGate J = NormedSpace.exp (I • ∑ k : Fin 3, (J k : ℂ) • xxCoupling k) := by rfl

lemma twoQubitGate_mem_unitaryGroup (J : Fin 3 → ℝ) :
    twoQubitGate J ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [twoQubitGate_def, Matrix.mem_unitaryGroup_iff]
  change NormedSpace.exp _ * (NormedSpace.exp _)ᴴ = 1
  set H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ∑ k : Fin 3, (J k : ℂ) • xxCoupling k
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (isHermitian_xxCoupling k).eq]
  have hadj : (I • H)ᴴ = -(I • H) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, hH.eq, neg_smul]
  rw [← Matrix.exp_conjTranspose, hadj,
    ← Matrix.exp_add_of_commute (I • H) (-(I • H)) (Commute.neg_right (Commute.refl _)),
    add_neg_cancel, NormedSpace.exp_zero]

/-- Single-qubit unitary rotation `exp(i \theta \cdot \sigma)` from Eq. `paramVuv`. -/
noncomputable def singleQubitRotation (θ : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp (I • TauCeti.pauli θ)

lemma singleQubitRotation_def (θ : Fin 3 → ℝ) :
    singleQubitRotation θ = NormedSpace.exp (I • TauCeti.pauli θ) := by rfl

lemma singleQubitRotation_mem_unitaryGroup (θ : Fin 3 → ℝ) :
    singleQubitRotation θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [singleQubitRotation_def, Matrix.mem_unitaryGroup_iff]
  change NormedSpace.exp _ * (NormedSpace.exp _)ᴴ = 1
  have hH : (TauCeti.pauli θ).IsHermitian := TauCeti.isHermitian_pauli θ
  have hadj : (I • TauCeti.pauli θ)ᴴ = -(I • TauCeti.pauli θ) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, hH.eq, neg_smul]
  rw [← Matrix.exp_conjTranspose, hadj,
    ← Matrix.exp_add_of_commute (I • TauCeti.pauli θ) (-(I • TauCeti.pauli θ))
      (Commute.neg_right (Commute.refl _)),
    add_neg_cancel, NormedSpace.exp_zero]

/-- Space-time index reshuffling map `\tilde{O}_{ki;lj} = O_{ij;kl}` from Eq.
`eq:duallocalgate`. -/
def reshuffleGate (O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ O (p.2, q.2) (p.1, q.1)

lemma reshuffleGate_def (O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    reshuffleGate O = Matrix.of fun p q ↦ O (p.2, q.2) (p.1, q.1) := by rfl

@[simp]
lemma reshuffleGate_apply (O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (k i l j : Fin 2) :
    reshuffleGate O (k, i) (l, j) = O (i, j) (k, l) := by rfl

lemma reshuffleGate_twice_apply (O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (i j k l : Fin 2) :
    reshuffleGate (reshuffleGate O) (i, j) (k, l) = O (l, k) (j, i) := by
  simp [reshuffleGate_apply]

@[simp]
lemma reshuffleGate_iter_four (O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    reshuffleGate (reshuffleGate (reshuffleGate (reshuffleGate O))) = O := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [reshuffleGate_apply]

lemma reshuffleGate_mul_kronecker
    (V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (u v : Matrix (Fin 2) (Fin 2) ℂ) :
    reshuffleGate (V * (u ⊗ₖ v)) = (uᵀ ⊗ₖ 1) * reshuffleGate V * (v ⊗ₖ 1) := by
  ext ⟨k, i⟩ ⟨l, j⟩
  simp only [reshuffleGate_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ ↦ Finset.sum_congr rfl (fun y _ ↦ ?_))
  ring

/-- Dual unitarity of a two-qubit gate `O`: both `O` and its space-time reshuffling
`reshuffleGate O` are unitary (`O \in U(4)` and `\tilde{O} \in U(4)`). -/
def IsDualUnitary (O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  O ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ ∧
    reshuffleGate O ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ

lemma isDualUnitary_iff {O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} :
    IsDualUnitary O ↔
      O ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ ∧
        reshuffleGate O ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by rfl

/-- Periodic one-site cyclic shift operator `\Pi_n` on `n` qubits (`Fin n → Fin 2`),
satisfying `(\Pi_n *ᵥ v) \sigma = v (i \mapsto \sigma (i - 1))`. -/
def siteShift (n : ℕ) [NeZero n] :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun σ τ ↦ if σ = (fun i ↦ τ (i + 1)) then 1 else 0

lemma siteShift_def (n : ℕ) [NeZero n] :
    siteShift n = Matrix.of fun σ τ ↦ if σ = (fun i ↦ τ (i + 1)) then 1 else 0 := by rfl

@[simp]
lemma siteShift_apply (n : ℕ) [NeZero n] (σ τ : Fin n → Fin 2) :
    siteShift n σ τ = if σ = (fun i ↦ τ (i + 1)) then 1 else 0 := by rfl

lemma siteShift_conjTranspose_apply (n : ℕ) [NeZero n] (σ τ : Fin n → Fin 2) :
    (siteShift n)ᴴ σ τ = if τ = (fun i ↦ σ (i + 1)) then 1 else 0 := by
  simp only [Matrix.conjTranspose_apply, siteShift_apply]
  split_ifs <;> simp

lemma siteShift_mem_unitaryGroup (n : ℕ) [NeZero n] :
    siteShift n ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext σ τ
  change ∑ x : Fin n → Fin 2, (siteShift n)ᴴ σ x * siteShift n x τ = (1 : Matrix _ _ ℂ) σ τ
  have hsum : ∑ x : Fin n → Fin 2, (siteShift n)ᴴ σ x * siteShift n x τ =
      if (fun i ↦ σ (i + 1)) = (fun i ↦ τ (i + 1)) then 1 else 0 := by
    simp [eq_comm]
  rw [hsum, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h; simp
  · have hne : (fun i ↦ σ (i + 1)) ≠ (fun i ↦ τ (i + 1)) := by
      intro heq
      apply h
      ext i
      have := congr_fun heq (i - 1)
      simpa [sub_add_cancel] using congrArg Fin.val this
    simp [h, hne]

/-- Equivalence splitting `2 * m` qubit indices `Fin (2 * m) → Fin 2` into `m` pairs
`(Fin m → Fin 2 × Fin 2)`. -/
def pairEquiv (m : ℕ) : (Fin (2 * m) → Fin 2) ≃ (Fin m → Fin 2 × Fin 2) where
  toFun σ j := (σ ⟨2 * j.1, by omega⟩, σ ⟨2 * j.1 + 1, by omega⟩)
  invFun p k :=
    if k.1 % 2 = 0 then (p ⟨k.1 / 2, by omega⟩).1 else (p ⟨k.1 / 2, by omega⟩).2
  left_inv σ := by
    ext ⟨k, hk⟩
    by_cases hmod : k % 2 = 0
    · simp only [hmod, ↓reduceIte]
      refine congrArg Fin.val (congrArg σ (Fin.ext ?_))
      dsimp; omega
    · simp only [hmod, ↓reduceIte]
      refine congrArg Fin.val (congrArg σ (Fin.ext ?_))
      dsimp; omega
  right_inv p := by
    ext j
    · simp [Nat.mul_mod_right]
    · have h1 : (2 * j.1 + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
      simp [hdiv]

@[simp]
lemma pairEquiv_apply (m : ℕ) (σ : Fin (2 * m) → Fin 2) (j : Fin m) :
    pairEquiv m σ j = (σ ⟨2 * j.1, by omega⟩, σ ⟨2 * j.1 + 1, by omega⟩) := by rfl

@[simp]
lemma pairEquiv_symm_apply (m : ℕ) (p : Fin m → Fin 2 × Fin 2) (k : Fin (2 * m)) :
    (pairEquiv m).symm p k =
      if k.1 % 2 = 0 then (p ⟨k.1 / 2, by omega⟩).1 else (p ⟨k.1 / 2, by omega⟩).2 := by rfl

/-- Brickwork layer of `m` two-qubit gates `G : Fin m → End(\mathbb{C}^4)` acting in parallel on
adjacent pairs `(2j, 2j+1)`. -/
def evenBrickLayer {m : ℕ}
    (G : Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin (2 * m) → Fin 2) (Fin (2 * m) → Fin 2) ℂ :=
  Matrix.reindex (pairEquiv m).symm (pairEquiv m).symm (Matrix.piKronecker G)

lemma evenBrickLayer_def {m : ℕ}
    (G : Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    evenBrickLayer G =
      Matrix.reindex (pairEquiv m).symm (pairEquiv m).symm (Matrix.piKronecker G) := by rfl

@[simp]
lemma evenBrickLayer_apply {m : ℕ}
    (G : Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (σ τ : Fin (2 * m) → Fin 2) :
    evenBrickLayer G σ τ = ∏ j : Fin m, G j (pairEquiv m σ j) (pairEquiv m τ j) := by
  simp [evenBrickLayer, Matrix.reindex_apply, Matrix.piKronecker_apply]

lemma evenBrickLayer_conjTranspose {m : ℕ}
    (G : Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (evenBrickLayer G)ᴴ = evenBrickLayer (fun j ↦ (G j)ᴴ) := by
  ext σ τ
  simp [Matrix.conjTranspose_apply, star_prod]

lemma evenBrickLayer_mul {m : ℕ}
    (G H : Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    evenBrickLayer G * evenBrickLayer H = evenBrickLayer (fun j ↦ G j * H j) := by
  ext σ ρ
  rw [Matrix.mul_apply, evenBrickLayer_apply]
  simp_rw [evenBrickLayer_apply]
  rw [Fintype.sum_equiv (pairEquiv m) _ (fun p ↦ (∏ j, G j (pairEquiv m σ j) (p j)) *
      ∏ j, H j (p j) (pairEquiv m ρ j)) (fun τ ↦ rfl)]
  symm
  simp only [Matrix.mul_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

lemma evenBrickLayer_mem_unitaryGroup {m : ℕ}
    {G : Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hG : ∀ j, G j ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    evenBrickLayer G ∈ Matrix.unitaryGroup (Fin (2 * m) → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (evenBrickLayer G)ᴴ * evenBrickLayer G = 1
  rw [evenBrickLayer_conjTranspose, evenBrickLayer_mul]
  have h1 : (fun j ↦ (G j)ᴴ * G j) = fun _ ↦ 1 := by
    ext j p q
    exact congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp (hG j)) p) q
  rw [h1]
  ext σ τ
  simp only [evenBrickLayer_apply, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h; simp
  · have hne : ∃ j, pairEquiv m σ j ≠ pairEquiv m τ j := by
      by_contra hall
      push Not at hall
      exact h ((pairEquiv m).injective (funext hall))
    rcases hne with ⟨j, hj⟩
    rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h)]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr (fun heq ↦ absurd heq hj))

/-- Half-site shifted brickwork layer `\Pi_{2m}^\dag (\otimes_{j} G_j) \Pi_{2m}` acting on
pairs `(2j+1, 2j+2 \pmod{2m})`. -/
def oddBrickLayer {m : ℕ} [NeZero m]
    (G : Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin (2 * m) → Fin 2) (Fin (2 * m) → Fin 2) ℂ :=
  have : NeZero (2 * m) := ⟨by simp [NeZero.ne m]⟩
  (siteShift (2 * m))ᴴ * evenBrickLayer G * siteShift (2 * m)

lemma oddBrickLayer_def {m : ℕ} [NeZero m]
    (G : Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    oddBrickLayer G =
      have : NeZero (2 * m) := ⟨by simp [NeZero.ne m]⟩
      (siteShift (2 * m))ᴴ * evenBrickLayer G * siteShift (2 * m) := by rfl

/-- Floquet time-evolution operator `\mathbb{U} = \mathbb{U}_o \mathbb{U}_e` (Eq.
`eq:evolutionoperator`) on `2L` qubits with even/odd gates `V, W` and single-site gates
`u_x, v_x`. -/
def floquetOperator (L : ℕ) [NeZero L]
    (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (uOdd vOdd uEven vEven : Fin L → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (2 * L) → Fin 2) (Fin (2 * L) → Fin 2) ℂ :=
  evenBrickLayer (fun x ↦ V * (uOdd x ⊗ₖ vOdd x)) *
    oddBrickLayer (fun x ↦ W * (uEven x ⊗ₖ vEven x))

lemma floquetOperator_def (L : ℕ) [NeZero L]
    (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (uOdd vOdd uEven vEven : Fin L → Matrix (Fin 2) (Fin 2) ℂ) :
    floquetOperator L V W uOdd vOdd uEven vEven =
      evenBrickLayer (fun x ↦ V * (uOdd x ⊗ₖ vOdd x)) *
        oddBrickLayer (fun x ↦ W * (uEven x ⊗ₖ vEven x)) := by rfl

/-- Operator-to-state map `A \mapsto |A\rangle` from Eq. `eq:mapping`,
`\langle i j | A \rangle = \langle i | A | j \rangle`. -/
def opToState {ι : Type*} (A : Matrix ι ι ℂ) : ι × ι → ℂ :=
  fun p ↦ A p.1 p.2

lemma opToState_def {ι : Type*} (A : Matrix ι ι ℂ) :
    opToState A = fun p ↦ A p.1 p.2 := by rfl

@[simp]
lemma opToState_apply {ι : Type*} (A : Matrix ι ι ℂ) (i j : ι) :
    opToState A (i, j) = A i j := by rfl

/-- Linear isomorphism identifying operators `Matrix ι ι ℂ` with vectors in `ι × ι → ℂ`. -/
def opToStateLinearEquiv {ι : Type*} :
    Matrix ι ι ℂ ≃ₗ[ℂ] (ι × ι → ℂ) where
  toFun := opToState
  map_add' A B := by ext ⟨i, j⟩; simp
  map_smul' c A := by ext ⟨i, j⟩; simp
  invFun v := Matrix.of fun i j ↦ v (i, j)
  left_inv A := by ext i j; simp
  right_inv v := by ext ⟨i, j⟩; simp

@[simp]
lemma opToStateLinearEquiv_apply {ι : Type*} (A : Matrix ι ι ℂ) :
    opToStateLinearEquiv A = opToState A := by rfl

@[simp]
lemma opToStateLinearEquiv_symm_apply {ι : Type*} (v : ι × ι → ℂ) (i j : ι) :
    opToStateLinearEquiv.symm v i j = v (i, j) := by rfl

lemma kronecker_mulVec_opToState {ι : Type*} [Fintype ι]
    (M N A : Matrix ι ι ℂ) :
    (M ⊗ₖ conjMat N) *ᵥ opToState A = opToState (M * A * Nᴴ) := by
  ext ⟨i₁, i₂⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    conjMat_apply, opToState_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ ↦ ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun x _ ↦ by ring)

lemma star_opToState_dotProduct {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) :
    star (opToState A) ⬝ᵥ opToState B = (Aᴴ * B).trace := by
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, opToState_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

/-- Double-momentum sector projector `Y^{(\nu)} = \frac{1}{t} \sum_{\tau=0}^{t-1}
e^{2\pi i \tau \nu / t} \Pi_{2t}^{2\tau}` from Eq. `eq:Yproj`. -/
noncomputable def doubleMomentumProj (t : ℕ) [NeZero t] (ν : Fin t) :
    Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ :=
  have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  ((t : ℂ)⁻¹) • ∑ τ : Fin t,
    Complex.exp (2 * Real.pi * I * ((τ.1 : ℂ) * (ν.1 : ℂ) / (t : ℂ))) •
      siteShift (2 * t) ^ (2 * τ.1)

lemma doubleMomentumProj_def (t : ℕ) [NeZero t] (ν : Fin t) :
    doubleMomentumProj t ν =
      have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
      ((t : ℂ)⁻¹) • ∑ τ : Fin t,
        Complex.exp (2 * Real.pi * I * ((τ.1 : ℂ) * (ν.1 : ℂ) / (t : ℂ))) •
          siteShift (2 * t) ^ (2 * τ.1) := by rfl

/-- Entrywise probability expectation of a matrix-valued random variable `F : \Omega \to
M_{m,n}(\mathbb{C})` with respect to a measure `\mu`. -/
noncomputable def matrixExpectation {Ω m n : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → Matrix m n ℂ) : Matrix m n ℂ :=
  Matrix.of fun i j ↦ ∫ ω, F ω i j ∂μ

lemma matrixExpectation_def {Ω m n : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → Matrix m n ℂ) :
    matrixExpectation μ F = Matrix.of fun i j ↦ ∫ ω, F ω i j ∂μ := by rfl

@[simp]
lemma matrixExpectation_apply {Ω m n : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → Matrix m n ℂ) (i : m) (j : n) :
    matrixExpectation μ F i j = ∫ ω, F ω i j ∂μ := by rfl

/-- Folded single-site disorder averaging channel `\mathcal{O}` from Eq. `eq:SFFTM2` (with the
corrected backward complex conjugate `conjMat` replacing the source's `u_x^\dag, v_x^\dag`). -/
noncomputable def disorderChannel {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (u v : Ω → Matrix (Fin 2) (Fin 2) ℂ) (t : ℕ) :
    Matrix ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2))
      ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) ℂ :=
  let uOp : Ω → Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ :=
    fun ω ↦ evenBrickLayer (fun _ : Fin t ↦ u ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
  let vOp : Ω → Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ :=
    fun ω ↦ evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ v ω)
  matrixExpectation μ (fun ω ↦ uOp ω ⊗ₖ conjMat (uOp ω)) *
    matrixExpectation μ (fun ω ↦ vOp ω ⊗ₖ conjMat (vOp ω))

lemma disorderChannel_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (u v : Ω → Matrix (Fin 2) (Fin 2) ℂ) (t : ℕ) :
    disorderChannel μ u v t =
      matrixExpectation μ
          (fun ω ↦
            evenBrickLayer (fun _ : Fin t ↦ u ω ⊗ₖ 1) ⊗ₖ
              conjMat (evenBrickLayer (fun _ : Fin t ↦ u ω ⊗ₖ 1))) *
        matrixExpectation μ
          (fun ω ↦
            evenBrickLayer (fun _ : Fin t ↦ 1 ⊗ₖ v ω) ⊗ₖ
              conjMat (evenBrickLayer (fun _ : Fin t ↦ 1 ⊗ₖ v ω))) := by rfl

/-- Space transfer matrix `\mathcal{T}` from Eq. `eq:SFFTM2` acting on the doubled time
lattice `(Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)`. -/
noncomputable def sffTransferMatrix {Ω : Type*} [MeasurableSpace Ω]
    (t : ℕ) [NeZero t]
    (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (μ : Measure Ω) (u v : Ω → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2))
      ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) ℂ :=
  have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  let Vcol := evenBrickLayer (fun _ : Fin t ↦ reshuffleGate V)
  let Wcol := evenBrickLayer (fun _ : Fin t ↦ reshuffleGate W)
  let S := siteShift (2 * t)
  let O := disorderChannel μ u v t
  (Vcol ⊗ₖ conjMat Vcol) * Oᴴ * (S ⊗ₖ conjMat S) *
    (Wcol ⊗ₖ conjMat Wcol) * (Sᴴ ⊗ₖ Sᵀ) * O

lemma sffTransferMatrix_def {Ω : Type*} [MeasurableSpace Ω]
    (t : ℕ) [NeZero t]
    (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (μ : Measure Ω) (u v : Ω → Matrix (Fin 2) (Fin 2) ℂ) :
    sffTransferMatrix t V W μ u v =
      have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
      let Vcol := evenBrickLayer (fun _ : Fin t ↦ reshuffleGate V)
      let Wcol := evenBrickLayer (fun _ : Fin t ↦ reshuffleGate W)
      let S := siteShift (2 * t)
      let O := disorderChannel μ u v t
      (Vcol ⊗ₖ conjMat Vcol) * Oᴴ * (S ⊗ₖ conjMat S) *
        (Wcol ⊗ₖ conjMat Wcol) * (Sᴴ ⊗ₖ Sᵀ) * O := by rfl

/-- Spectral form factor `K(t, L) = \mathbb{E}[|\mathrm{tr}(\mathbb{U}^t)|^2]` (Eq.
`eq:SFFU`) over an i.i.d. spatial ensemble `\mu^{\otimes L}` of four single-site unitaries
`(uOdd, vOdd, uEven, vEven)` per unit cell `x \in Fin L`. -/
noncomputable def spectralFormFactor {Ω : Type*} [MeasurableSpace Ω]
    (t L : ℕ) [NeZero L]
    (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (μ : Measure Ω)
    (uOdd vOdd uEven vEven : Ω → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∫ ω : Fin L → (Ω × Ω × Ω × Ω),
    ‖((floquetOperator L V W
      (fun x ↦ uOdd (ω x).1) (fun x ↦ vOdd (ω x).2.1)
      (fun x ↦ uEven (ω x).2.2.1) (fun x ↦ vEven (ω x).2.2.2)) ^ t).trace‖ ^ 2
    ∂(Measure.pi fun _ ↦ μ.prod (μ.prod (μ.prod μ)))

lemma spectralFormFactor_def {Ω : Type*} [MeasurableSpace Ω]
    (t L : ℕ) [NeZero L]
    (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (μ : Measure Ω)
    (uOdd vOdd uEven vEven : Ω → Matrix (Fin 2) (Fin 2) ℂ) :
    spectralFormFactor t L V W μ uOdd vOdd uEven vEven =
      ∫ ω : Fin L → (Ω × Ω × Ω × Ω),
        ‖((floquetOperator L V W
          (fun x ↦ uOdd (ω x).1) (fun x ↦ vOdd (ω x).2.1)
          (fun x ↦ uEven (ω x).2.2.1) (fun x ↦ vEven (ω x).2.2.2)) ^ t).trace‖ ^ 2
        ∂(Measure.pi fun _ ↦ μ.prod (μ.prod (μ.prod μ))) := by rfl

/-- Minimal model two-qubit gate
`U(\epsilon_1, \epsilon_2) = \exp(i((\pi/4 - \epsilon_1)\sigma^{(1)}\otimes\sigma^{(1)} +
(\pi/4 - \epsilon_2)\sigma^{(2)}\otimes\sigma^{(2)}))` from Eq. `eq:model`. -/
noncomputable def minimalGate (ε₁ ε₂ : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  twoQubitGate ![Real.pi / 4 - ε₁, Real.pi / 4 - ε₂, 0]

lemma minimalGate_def (ε₁ ε₂ : ℝ) :
    minimalGate ε₁ ε₂ = twoQubitGate ![Real.pi / 4 - ε₁, Real.pi / 4 - ε₂, 0] := by rfl

lemma minimalGate_mem_unitaryGroup (ε₁ ε₂ : ℝ) :
    minimalGate ε₁ ε₂ ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
  twoQubitGate_mem_unitaryGroup _

/-- Maximal-disorder single-site commutator projector `\mathcal{O}_s^{(\alpha)}` from Eq.
`eq:model2` (`parity = 0, 1` for `s = 0, 1/2`; `\alpha \in \{0, 2\}` for X, Z), projecting
onto `\ker(\sum_\tau \sigma^{(\alpha)}_{\tau+s} \otimes 1 - 1 \otimes
(\sigma^{(\alpha)}_{\tau+s})^*)`, which equals `\lim_{\sigma \to \infty} \exp(-\sigma^2 H^2/2)`.
-/
noncomputable def minimalDisorderProj (t : ℕ) (parity : Fin 2) (α : Fin 3) :
    Matrix ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2))
      ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) ℂ :=
  let pauliSum : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ :=
    ∑ τ : Fin t, evenBrickLayer (fun j : Fin t ↦
      if j = τ then (if parity = 0 then pauliMat α ⊗ₖ 1 else 1 ⊗ₖ pauliMat α) else 1)
  let H : Matrix ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2))
      ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) ℂ :=
    pauliSum ⊗ₖ 1 - 1 ⊗ₖ (conjMat pauliSum)
  cfc (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) H

lemma minimalDisorderProj_def (t : ℕ) (parity : Fin 2) (α : Fin 3) :
    minimalDisorderProj t parity α =
      let pauliSum : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ :=
        ∑ τ : Fin t, evenBrickLayer (fun j : Fin t ↦
          if j = τ then (if parity = 0 then pauliMat α ⊗ₖ 1 else 1 ⊗ₖ pauliMat α) else 1)
      let H : Matrix ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2))
          ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) ℂ :=
        pauliSum ⊗ₖ 1 - 1 ⊗ₖ (conjMat pauliSum)
      cfc (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) H := by rfl

/-- Uhlmann fidelity `F(\rho_1, \rho_2) = (\mathrm{tr}|\sqrt{\rho_1}\sqrt{\rho_2}|)^2` from
line 784, using `CFC.sqrt` and Schatten-1 norm `Matrix.schattenNorm 1`. -/
noncomputable def uhlmannFidelity {n : Type*} [Fintype n] [DecidableEq n]
    (ρ₁ ρ₂ : Matrix n n ℂ) : ℝ :=
  (Matrix.schattenNorm 1 (CFC.sqrt ρ₁ * CFC.sqrt ρ₂)) ^ 2

lemma uhlmannFidelity_def {n : Type*} [Fintype n] [DecidableEq n]
    (ρ₁ ρ₂ : Matrix n n ℂ) :
    uhlmannFidelity ρ₁ ρ₂ = (Matrix.schattenNorm 1 (CFC.sqrt ρ₁ * CFC.sqrt ρ₂)) ^ 2 := by rfl

end Papers.arxiv_2402_19096
