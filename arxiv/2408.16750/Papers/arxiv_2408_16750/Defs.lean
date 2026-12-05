module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Foligno, Bruno Bertini,
   "Entanglement of Disjoint Intervals in Dual-Unitary Circuits: Exact Results",
   arXiv:2408.16750 (v1), https://arxiv.org/abs/2408.16750, DOI:
   https://doi.org/10.22331/q-2025-03-26-1678. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup
import PaperLib.LinearAlgebra.Matrix.PositiveStochastic

/-!
# Core Dual-Unitary Circuit, Transfer Matrix, and Soliton Definitions

This module formalizes the foundational quantum circuit carriers, folded replica operators,
graphical dual-unitarity contraction identities, spatial transfer matrices, brickwork many-body
time evolution from nearest-neighbor Bell pairs, disjoint-interval entanglement entropy, and
charged soliton projector structures from `arXiv:2408.16750v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_16750.spaceTimeSwap`, `Papers.arxiv_2408_16750.IsDualUnitary`:
  space-time reshuffled two-qudit matrix and the dual-unitarity predicate.
* `Papers.arxiv_2408_16750.swapGate`, `Papers.arxiv_2408_16750.controlLeftGate`,
  `Papers.arxiv_2408_16750.leftDUGate`, `Papers.arxiv_2408_16750.rightDUGate`,
  `Papers.arxiv_2408_16750.genericDUMeasure`: parameterized families of dual-unitary gates
  and their product Haar probability measure.
* `Papers.arxiv_2408_16750.foldedSingle`, `Papers.arxiv_2408_16750.foldedGate`,
  `Papers.arxiv_2408_16750.bulletVec`, `Papers.arxiv_2408_16750.leftTransferMatrix`,
  `Papers.arxiv_2408_16750.rightTransferMatrix`: folded replica space, maximally entangled
  trace state, graphical contraction rules, and spatial transfer matrices.
* `Papers.arxiv_2408_16750.circuitStepMatrix`, `Papers.arxiv_2408_16750.circuitStateVec`,
  `Papers.arxiv_2408_16750.reducedDensityMatrix`,
  `Papers.arxiv_2408_16750.entanglementEntropy`: periodic brickwork many-body evolution and
  von Neumann entanglement entropy of two disjoint intervals.
* `Papers.arxiv_2408_16750.IsCompleteProjSet`,
  `Papers.arxiv_2408_16750.IsChargedDualUnitary`,
  `Papers.arxiv_2408_16750.chargeBlock`, `Papers.arxiv_2408_16750.chargeJointProb`,
  `Papers.arxiv_2408_16750.chargeMutualInfo`: soliton charge projectors, block decomposition,
  and classical charge mutual information.

## Source correspondence

* Setting and generic dual-unitary gate families: `\label{sec:setting}`, `\label{def:def1}`.
* Folded replica diagrams and transfer matrices: `\label{eq:foldedgatepicture}`,
  `\label{eq:T0final}`.
* Charged soliton dual-unitary circuits and mutual information:
  `\label{sec:entanglementcharged}`, `\label{eq:entanglementexpression}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_16750

open scoped Kronecker Matrix ComplexOrder

/-! ### 1. Dual-Unitary Gates and Parameterized Families -/

/-- Space-time reshuffling $\widetilde{U}$ of a two-qudit operator $U$, defined by
$\langle i j | \widetilde{U} | k l \rangle = \langle j l | U | i k \rangle$. -/
def spaceTimeSwap {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q ↦ U (p.2, q.2) (p.1, q.1)
theorem spaceTimeSwap_def {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    spaceTimeSwap U = Matrix.of fun p q ↦ U (p.2, q.2) (p.1, q.1) := by rfl
@[simp] theorem spaceTimeSwap_apply {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (p q : Fin d × Fin d) : spaceTimeSwap U p q = U (p.2, q.2) (p.1, q.1) := by rfl

/-- Fourfold space-time reshuffling returns the original two-qudit matrix. -/
@[simp] theorem spaceTimeSwap_four {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    spaceTimeSwap (spaceTimeSwap (spaceTimeSwap (spaceTimeSwap U))) = U := by ext p q; simp

/-- A two-qudit matrix $U$ is dual-unitary when both $U$ and its space-time reshuffling
$\widetilde{U}$ belong to the unitary group. -/
def IsDualUnitary {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ ∧
    spaceTimeSwap U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ
theorem isDualUnitary_def {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    IsDualUnitary U = (U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ ∧
      spaceTimeSwap U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) := by rfl
@[simp] theorem isDualUnitary_iff {d : ℕ} {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} :
    IsDualUnitary U ↔ U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ ∧
      spaceTimeSwap U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by rfl

/-- A dual-unitary gate is unitary. -/
theorem IsDualUnitary.mem_unitaryGroup {d : ℕ} {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : IsDualUnitary U) : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := hU.1

/-- The space-time reshuffling of a dual-unitary gate is unitary. -/
theorem IsDualUnitary.spaceTimeSwap_mem_unitaryGroup {d : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hU : IsDualUnitary U) :
    spaceTimeSwap U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := hU.2

/-- Two-qudit SWAP gate exchanging the two tensor factors of $\mathbb{C}^d \otimes \mathbb{C}^d$. -/
def swapGate (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0
theorem swapGate_def (d : ℕ) :
    swapGate d = Matrix.of fun p q ↦ if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by rfl
@[simp] theorem swapGate_apply (d : ℕ) (p q : Fin d × Fin d) :
    swapGate d p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by rfl

/-- Left-multiplying a two-qudit matrix by the SWAP gate swaps its row tensor coordinates. -/
theorem swapGate_mul_apply {d : ℕ} (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (p q : Fin d × Fin d) : (swapGate d * X) p q = X p.swap q := by
  rcases p with ⟨p₁, p₂⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p₂ (fun a _ ha ↦ by simp [Ne.symm ha]) (by simp)]
  rw [Finset.sum_eq_single p₁ (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]; simp

/-- Right-multiplying a two-qudit matrix by the SWAP gate swaps its column tensor coordinates. -/
theorem mul_swapGate_apply {d : ℕ} (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (p q : Fin d × Fin d) : (X * swapGate d) p q = X p q.swap := by
  rcases q with ⟨q₁, q₂⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single q₂ (fun a _ ha ↦ by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single q₁ (fun b _ hb ↦ by simp [hb]) (by simp)]; simp

/-- The two-qudit SWAP gate squares to the identity matrix. -/
@[simp] theorem swapGate_mul_self (d : ℕ) : swapGate d * swapGate d = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rw [swapGate_mul_apply]
  by_cases h1 : i₂ = j₂ <;> by_cases h2 : i₁ = j₁ <;> simp [Matrix.one_apply, h1, h2]

/-- The two-qudit SWAP gate is Hermitian. -/
@[simp] theorem swapGate_conjTranspose (d : ℕ) : (swapGate d)ᴴ = swapGate d := by
  ext p q; simp [Matrix.conjTranspose_apply, eq_comm, and_comm]

/-- The two-qudit SWAP gate is unitary. -/
theorem swapGate_mem_unitaryGroup (d : ℕ) :
    swapGate d ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; simp [Matrix.star_eq_conjTranspose]

/-- The two-qudit SWAP gate is invariant under space-time reshuffling. -/
@[simp] theorem spaceTimeSwap_swapGate (d : ℕ) : spaceTimeSwap (swapGate d) = swapGate d := by
  ext p q; simp [eq_comm, and_comm]

/-- The two-qudit SWAP gate is dual-unitary. -/
theorem isDualUnitary_swapGate (d : ℕ) : IsDualUnitary (swapGate d) :=
  ⟨swapGate_mem_unitaryGroup d, by simpa using swapGate_mem_unitaryGroup d⟩

private lemma submatrix_swap_conj {d : ℕ} (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    swapGate d * X * swapGate d = X.submatrix Prod.swap Prod.swap := by
  ext p q; rw [mul_swapGate_apply, swapGate_mul_apply]; rfl

/-- Applying space-time reshuffling twice equals spatial reflection composed with transposition. -/
theorem spaceTimeSwap_spaceTimeSwap {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    spaceTimeSwap (spaceTimeSwap U) = (swapGate d * U * swapGate d)ᵀ := by
  rw [submatrix_swap_conj]; ext p q; rfl

/-- Conjugating a Kronecker product $A \otimes B$ by the SWAP gate exchanges its factors. -/
theorem swapGate_mul_kronecker_mul_swapGate {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    swapGate d * (A ⊗ₖ B) * swapGate d = B ⊗ₖ A := by
  rw [submatrix_swap_conj]; ext p q; simp [Matrix.kroneckerMap_apply, mul_comm]

private lemma kronecker_mem_unitaryGroup {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A ∈ Matrix.unitaryGroup m ℂ) (hB : B ∈ Matrix.unitaryGroup n ℂ) :
    A ⊗ₖ B ∈ Matrix.unitaryGroup (m × n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hA hB ⊢
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]

private lemma transpose_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A ∈ Matrix.unitaryGroup n ℂ) : Aᵀ ∈ Matrix.unitaryGroup n ℂ := by
  have hA' : Aᴴ * A = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hA
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hconj : Aᵀ * (Aᵀ)ᴴ = (Aᴴ * A)ᵀ := by
    ext i j; simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, mul_comm]
  rw [hconj, hA', Matrix.transpose_one]

/-- Dual-unitarity is preserved under space-time reshuffling. -/
theorem IsDualUnitary.of_spaceTimeSwap {d : ℕ} {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : IsDualUnitary U) : IsDualUnitary (spaceTimeSwap U) :=
  ⟨hU.2, spaceTimeSwap_spaceTimeSwap U ▸ transpose_mem_unitaryGroup
    (mul_mem (mul_mem (swapGate_mem_unitaryGroup d) hU.1) (swapGate_mem_unitaryGroup d))⟩

/-- Space-time reshuffling intertwines two-sided local Kronecker multiplication with transposed
single-qudit factors. -/
theorem spaceTimeSwap_kronecker_mul_kronecker {d : ℕ} (A₁ B₁ A₂ B₂ : Matrix (Fin d) (Fin d) ℂ)
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    spaceTimeSwap ((A₁ ⊗ₖ B₁) * U * (A₂ ⊗ₖ B₂)) =
      (A₂ᵀ ⊗ₖ A₁) * spaceTimeSwap U * (B₂ ⊗ₖ B₁ᵀ) := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [spaceTimeSwap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext; arg 2; ext; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Dual-unitarity is preserved under left multiplication by a tensor product of single-qudit
unitaries. -/
theorem IsDualUnitary.kronecker_mul {d : ℕ} {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {A B : Matrix (Fin d) (Fin d) ℂ} (hU : IsDualUnitary U)
    (hA : A ∈ Matrix.unitaryGroup (Fin d) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    IsDualUnitary ((A ⊗ₖ B) * U) := by
  refine ⟨mul_mem (kronecker_mem_unitaryGroup hA hB) hU.1, ?_⟩
  have heq : (A ⊗ₖ B) * U = (A ⊗ₖ B) * U * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ 1) := by simp
  rw [heq, spaceTimeSwap_kronecker_mul_kronecker, Matrix.transpose_one]
  exact mul_mem (mul_mem (kronecker_mem_unitaryGroup (one_mem _) hA) hU.2)
    (kronecker_mem_unitaryGroup (one_mem _) (transpose_mem_unitaryGroup hB))

/-- Dual-unitarity is preserved under right multiplication by a tensor product of single-qudit
unitaries. -/
theorem IsDualUnitary.mul_kronecker {d : ℕ} {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {A B : Matrix (Fin d) (Fin d) ℂ} (hU : IsDualUnitary U)
    (hA : A ∈ Matrix.unitaryGroup (Fin d) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    IsDualUnitary (U * (A ⊗ₖ B)) := by
  refine ⟨mul_mem hU.1 (kronecker_mem_unitaryGroup hA hB), ?_⟩
  have heq : U * (A ⊗ₖ B) = ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ 1) * U * (A ⊗ₖ B) := by simp
  rw [heq, spaceTimeSwap_kronecker_mul_kronecker, Matrix.transpose_one]
  exact mul_mem (mul_mem (kronecker_mem_unitaryGroup (transpose_mem_unitaryGroup hA) (one_mem _))
    hU.2) (kronecker_mem_unitaryGroup hB (one_mem _))

/-- Dual-unitarity is preserved under spatial reflection by the SWAP gate. -/
theorem IsDualUnitary.swapGate_conj {d : ℕ} {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : IsDualUnitary U) : IsDualUnitary (swapGate d * U * swapGate d) := by
  refine ⟨mul_mem (mul_mem (swapGate_mem_unitaryGroup d) hU.1) (swapGate_mem_unitaryGroup d), ?_⟩
  have hswap : spaceTimeSwap (swapGate d * U * swapGate d) = (spaceTimeSwap U)ᵀ := by
    rw [submatrix_swap_conj]; ext p q; simp [Matrix.transpose_apply]
  exact hswap ▸ transpose_mem_unitaryGroup hU.2

/-- Controlled two-qudit gate $U^{[u],\leftarrow}$ acting as $u^{(j)} \otimes |j\rangle\langle j|$
conditioned on the right qudit state $j$. -/
def controlLeftGate {d : ℕ} (u : Fin d → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then u q.2 p.1 q.1 else 0
theorem controlLeftGate_def {d : ℕ} (u : Fin d → Matrix (Fin d) (Fin d) ℂ) :
    controlLeftGate u = Matrix.of fun p q ↦ if p.2 = q.2 then u q.2 p.1 q.1 else 0 := by rfl
@[simp] theorem controlLeftGate_apply {d : ℕ} (u : Fin d → Matrix (Fin d) (Fin d) ℂ)
    (p q : Fin d × Fin d) : controlLeftGate u p q = if p.2 = q.2 then u q.2 p.1 q.1 else 0 := by rfl

/-- Parameter space $U(d) \times U(d)^d$ for the generic dual-unitary gate families. -/
abbrev DUParams (d : ℕ) : Type :=
  Matrix.unitaryGroup (Fin d) ℂ × (Fin d → Matrix.unitaryGroup (Fin d) ℂ)

/-- Left parameterized dual-unitary gate
$S \cdot U^{[u],\leftarrow} \cdot (\mathbf{1}_d \otimes v)$ associated to $p = (v, u)$. -/
noncomputable def leftDUGate {d : ℕ} (p : DUParams d) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  swapGate d * controlLeftGate (fun j ↦ (p.2 j : Matrix (Fin d) (Fin d) ℂ)) *
    ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (p.1 : Matrix (Fin d) (Fin d) ℂ))
theorem leftDUGate_def {d : ℕ} (p : DUParams d) : leftDUGate p =
    swapGate d * controlLeftGate (fun j ↦ (p.2 j : Matrix (Fin d) (Fin d) ℂ)) *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (p.1 : Matrix (Fin d) (Fin d) ℂ)) := by rfl

/-- Right parameterized dual-unitary gate obtained from `leftDUGate` by spatial reflection. -/
noncomputable def rightDUGate {d : ℕ} (p : DUParams d) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  swapGate d * leftDUGate p * swapGate d
theorem rightDUGate_def {d : ℕ} (p : DUParams d) :
    rightDUGate p = swapGate d * leftDUGate p * swapGate d := by rfl

/-- Left parameterized family $\mathcal{S}_{\leftarrow}$ of dual-unitary gates. -/
noncomputable def leftDUFamily (d : ℕ) : Set (Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
  Set.range (leftDUGate (d := d))
theorem leftDUFamily_def (d : ℕ) : leftDUFamily d = Set.range (leftDUGate (d := d)) := by rfl
@[simp] theorem mem_leftDUFamily_iff {d : ℕ} {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} :
    U ∈ leftDUFamily d ↔ ∃ p : DUParams d, leftDUGate p = U := by rfl

/-- Right parameterized family $\mathcal{S}_{\rightarrow}$ of dual-unitary gates. -/
noncomputable def rightDUFamily (d : ℕ) : Set (Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
  Set.range (rightDUGate (d := d))
theorem rightDUFamily_def (d : ℕ) : rightDUFamily d = Set.range (rightDUGate (d := d)) := by rfl
@[simp] theorem mem_rightDUFamily_iff {d : ℕ} {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} :
    U ∈ rightDUFamily d ↔ ∃ p : DUParams d, rightDUGate p = U := by rfl

/-- Matrix elements of the SWAP-composed controlled gate $S \cdot U^{[u],\leftarrow}$. -/
theorem swapGate_mul_controlLeftGate_apply {d : ℕ} (u : Fin d → Matrix (Fin d) (Fin d) ℂ)
    (p q : Fin d × Fin d) :
    (swapGate d * controlLeftGate u) p q = if p.1 = q.2 then u q.2 p.2 q.1 else 0 := by
  rw [swapGate_mul_apply]; simp

/-- Multiplying the SWAP gate by a unitary controlled gate yields a dual-unitary gate. -/
theorem isDualUnitary_swapGate_mul_controlLeftGate {d : ℕ} {u : Fin d → Matrix (Fin d) (Fin d) ℂ}
    (hu : ∀ j : Fin d, u j ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    IsDualUnitary (swapGate d * controlLeftGate u) := by
  have hctrl : controlLeftGate u ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hmul : controlLeftGate u * (controlLeftGate u)ᴴ =
        controlLeftGate (fun j ↦ u j * (u j)ᴴ) := by
      ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, controlLeftGate_apply,
        Matrix.conjTranspose_apply]
      by_cases hpq : p₂ = q₂
      · subst hpq; simp
      · simp only [hpq, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦
          Finset.sum_eq_zero fun s _ ↦ ?_
        by_cases hps : p₂ = s; · subst hps; simp [Ne.symm hpq]
        · simp [hps]
    rw [hmul]; ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    have huj := Matrix.mem_unitaryGroup_iff.mp (hu q₂)
    rw [Matrix.star_eq_conjTranspose] at huj
    by_cases hpq : p₂ = q₂
    · subst hpq; simpa [Matrix.one_apply, Prod.mk.injEq] using congr_fun (congr_fun huj p₁) q₁
    · simp [Prod.mk.injEq, hpq]
  refine ⟨mul_mem (swapGate_mem_unitaryGroup d) hctrl, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  have hlhs : (spaceTimeSwap (swapGate d * controlLeftGate u) *
      (spaceTimeSwap (swapGate d * controlLeftGate u))ᴴ) (p₁, p₂) (q₁, q₂) =
      ∑ r : Fin d, ∑ s : Fin d,
        (if p₂ = r then u r s p₁ else 0) * star (if q₂ = r then u r s q₁ else 0) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Matrix.conjTranspose_apply, spaceTimeSwap_apply, swapGate_mul_controlLeftGate_apply]
  rw [hlhs]; by_cases hpq : p₂ = q₂
  · subst hpq; rw [Finset.sum_eq_single p₂ (fun r _ hr ↦ by simp [Ne.symm hr]) (by simp)]
    have hsum : (∑ s : Fin d, (if p₂ = p₂ then u p₂ s p₁ else 0) *
        star (if p₂ = p₂ then u p₂ s q₁ else 0)) = ((u p₂)ᴴ * u p₂) q₁ p₁ := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
    have huj := Matrix.mem_unitaryGroup_iff'.mp (hu p₂)
    rw [Matrix.star_eq_conjTranspose] at huj
    rw [hsum, huj]; simp [Matrix.one_apply, eq_comm]
  · simp only [Matrix.one_apply, Prod.mk.injEq, hpq, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hpr : p₂ = r; · subst hpr; simp [Ne.symm hpq]
    · simp [hpr]

/-- Every gate in the left parameterized family $\mathcal{S}_{\leftarrow}$ is dual-unitary. -/
theorem isDualUnitary_leftDUGate {d : ℕ} (p : DUParams d) : IsDualUnitary (leftDUGate p) :=
  (isDualUnitary_swapGate_mul_controlLeftGate fun j ↦ (p.2 j).2).mul_kronecker (one_mem _) p.1.2

/-- Every gate in the right parameterized family $\mathcal{S}_{\rightarrow}$ is dual-unitary. -/
theorem isDualUnitary_rightDUGate {d : ℕ} (p : DUParams d) : IsDualUnitary (rightDUGate p) :=
  (isDualUnitary_leftDUGate p).swapGate_conj

/-- Product Haar probability measure on `DUParams d` defining generic dual-unitary circuits. -/
noncomputable def genericDUMeasure (d : ℕ) : MeasureTheory.Measure (DUParams d) :=
  (TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ)).prod
    (MeasureTheory.Measure.pi fun _ : Fin d ↦ TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ))
theorem genericDUMeasure_def (d : ℕ) : genericDUMeasure d =
    (TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ)).prod
      (MeasureTheory.Measure.pi fun _ : Fin d ↦
        TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ)) := by rfl

/-- The generic dual-unitary parameter distribution is a probability measure. -/
instance instIsProbabilityMeasureGenericDUMeasure (d : ℕ) :
    MeasureTheory.IsProbabilityMeasure (genericDUMeasure d) := by
  rw [genericDUMeasure_def]; infer_instance

/-! ### 2. Folded Space, Graphical Contraction Rules, and Transfer Matrices -/

/-- Folded single-site index space pairing forward and complex-conjugate replica indices. -/
abbrev FoldedSite (d : ℕ) : Type := Fin d × Fin d

/-- Folded single-qudit operator $v \otimes v^*$ acting on `FoldedSite d`. -/
noncomputable def foldedSingle {d : ℕ} (v : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (FoldedSite d) (FoldedSite d) ℂ := v ⊗ₖ v.map star
theorem foldedSingle_def {d : ℕ} (v : Matrix (Fin d) (Fin d) ℂ) :
    foldedSingle v = v ⊗ₖ v.map star := by rfl
@[simp] theorem foldedSingle_apply {d : ℕ} (v : Matrix (Fin d) (Fin d) ℂ) (p q : FoldedSite d) :
    foldedSingle v p q = v p.1 q.1 * star (v p.2 q.2) := by rfl

/-- Folded single-qudit representation preserves the identity matrix. -/
@[simp] theorem foldedSingle_one (d : ℕ) : foldedSingle (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;> simp [Matrix.one_apply, h₁, h₂]

/-- Folded single-qudit representation preserves matrix multiplication. -/
theorem foldedSingle_mul {d : ℕ} (u v : Matrix (Fin d) (Fin d) ℂ) :
    foldedSingle (u * v) = foldedSingle u * foldedSingle v := by
  have hmap : (u * v).map star = u.map star * v.map star :=
    Matrix.map_mul (f := (starRingEnd ℂ : ℂ →+* ℂ))
  rw [foldedSingle_def, foldedSingle_def, foldedSingle_def, hmap, Matrix.mul_kronecker_mul]

/-- Folded single-qudit representation preserves conjugate transposition. -/
theorem foldedSingle_conjTranspose {d : ℕ} (v : Matrix (Fin d) (Fin d) ℂ) :
    (foldedSingle v)ᴴ = foldedSingle vᴴ := by ext p q; simp [Matrix.conjTranspose_apply]

/-- Folded single-qudit representation maps unitaries to unitaries. -/
theorem foldedSingle_mem_unitaryGroup {d : ℕ} {v : Matrix (Fin d) (Fin d) ℂ}
    (hv : v ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    foldedSingle v ∈ Matrix.unitaryGroup (FoldedSite d) ℂ := by
  have hvH : vᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hv
  have heq : v.map star = (vᴴ)ᵀ := by ext i j; simp
  exact kronecker_mem_unitaryGroup hv (heq ▸ transpose_mem_unitaryGroup hvH)

/-- Folded two-qudit gate $U \otimes U^*$ on `FoldedSite d × FoldedSite d`, regrouping forward
and conjugate legs on each spatial site. -/
noncomputable def foldedGate {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (FoldedSite d × FoldedSite d) (FoldedSite d × FoldedSite d) ℂ :=
  Matrix.of fun p q ↦ U (p.1.1, p.2.1) (q.1.1, q.2.1) * star (U (p.1.2, p.2.2) (q.1.2, q.2.2))
theorem foldedGate_def {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    foldedGate U = Matrix.of fun p q ↦
      U (p.1.1, p.2.1) (q.1.1, q.2.1) * star (U (p.1.2, p.2.2) (q.1.2, q.2.2)) := by rfl
@[simp] theorem foldedGate_apply {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (p q : FoldedSite d × FoldedSite d) : foldedGate U p q =
      U (p.1.1, p.2.1) (q.1.1, q.2.1) * star (U (p.1.2, p.2.2) (q.1.2, q.2.2)) := by rfl

private lemma foldedGate_eq_submatrix {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    foldedGate U = (U ⊗ₖ U.map star).submatrix
      (Equiv.prodProdProdComm (Fin d) (Fin d) (Fin d) (Fin d))
      (Equiv.prodProdProdComm (Fin d) (Fin d) (Fin d) (Fin d)) := by
  ext ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩ ⟨⟨k₁, k₂⟩, ⟨l₁, l₂⟩⟩; rfl

/-- Folded two-qudit representation preserves the identity gate. -/
@[simp] theorem foldedGate_one (d : ℕ) :
    foldedGate (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) = 1 := by
  ext ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩ ⟨⟨k₁, k₂⟩, ⟨l₁, l₂⟩⟩
  by_cases h1 : i₁ = k₁ <;> by_cases h2 : i₂ = k₂ <;>
    by_cases h3 : j₁ = l₁ <;> by_cases h4 : j₂ = l₂ <;> simp [Matrix.one_apply, h1, h2, h3, h4]

/-- Folded two-qudit representation preserves gate composition. -/
theorem foldedGate_mul {d : ℕ} (U V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    foldedGate (U * V) = foldedGate U * foldedGate V := by
  have hmap : (U * V).map star = U.map star * V.map star :=
    Matrix.map_mul (f := (starRingEnd ℂ : ℂ →+* ℂ))
  rw [foldedGate_eq_submatrix, foldedGate_eq_submatrix, foldedGate_eq_submatrix, hmap,
    Matrix.mul_kronecker_mul, Matrix.submatrix_mul_equiv]

/-- Folded two-qudit representation preserves conjugate transposition. -/
theorem foldedGate_conjTranspose {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (foldedGate U)ᴴ = foldedGate Uᴴ := by ext p q; simp [Matrix.conjTranspose_apply]

/-- Folded two-qudit representation of a Kronecker product factors as the Kronecker product of
folded single-qudit operators. -/
theorem foldedGate_kronecker {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    foldedGate (A ⊗ₖ B) = foldedSingle A ⊗ₖ foldedSingle B := by
  ext ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩ ⟨⟨k₁, k₂⟩, ⟨l₁, l₂⟩⟩; simp [Matrix.kroneckerMap_apply]; ring

/-- Vectorized local identity state $|\circ\rangle = \sum_{i=1}^d |i, i\rangle$ in folded space. -/
def bulletVec (d : ℕ) : FoldedSite d → ℂ := fun p ↦ if p.1 = p.2 then 1 else 0
theorem bulletVec_def (d : ℕ) : bulletVec d = fun p ↦ if p.1 = p.2 then 1 else 0 := by rfl
@[simp] theorem bulletVec_apply (d : ℕ) (p : FoldedSite d) :
    bulletVec d p = if p.1 = p.2 then 1 else 0 := by rfl
@[simp] theorem star_bulletVec (d : ℕ) : star (bulletVec d) = bulletVec d := by ext p; simp
@[simp] theorem dotProduct_bulletVec_self (d : ℕ) : bulletVec d ⬝ᵥ bulletVec d = (d : ℂ) := by
  simp [dotProduct, Fintype.sum_prod_type]

/-- $z$-fold tensor product state $|\circ\rangle^{\otimes z}$ on `Fin z → FoldedSite d`. -/
def bulletTensorVec (d z : ℕ) : (Fin z → FoldedSite d) → ℂ := fun σ ↦ ∏ a : Fin z, bulletVec d (σ a)
theorem bulletTensorVec_def (d z : ℕ) :
    bulletTensorVec d z = fun σ ↦ ∏ a : Fin z, bulletVec d (σ a) := by rfl
@[simp] theorem bulletTensorVec_apply (d z : ℕ) (σ : Fin z → FoldedSite d) :
    bulletTensorVec d z σ = ∏ a : Fin z, bulletVec d (σ a) := by rfl
@[simp] theorem star_bulletTensorVec (d z : ℕ) :
    star (bulletTensorVec d z) = bulletTensorVec d z := by ext σ; simp [Pi.star_apply]

/-- Orthogonal projector $p_{\max} = \sum_{j=1}^d |j, j\rangle\langle j, j|$ onto the diagonal
subspace of a single folded site. -/
def maxPairProj (d : ℕ) : Matrix (FoldedSite d) (FoldedSite d) ℂ :=
  Matrix.diagonal fun p ↦ if p.1 = p.2 then 1 else 0
theorem maxPairProj_def (d : ℕ) :
    maxPairProj d = Matrix.diagonal fun p ↦ if p.1 = p.2 then 1 else 0 := by rfl
@[simp] theorem maxPairProj_apply (d : ℕ) (p q : FoldedSite d) :
    maxPairProj d p q = if p = q then (if p.1 = p.2 then 1 else 0) else 0 :=
  Matrix.diagonal_apply _ p q

/-- $z$-fold projector $P_{\max} = p_{\max}^{\otimes z}$ onto the maximal diagonal sector of the
control transfer matrix. -/
noncomputable def maxBlockProj (d z : ℕ) : Matrix (Fin z → FoldedSite d) (Fin z → FoldedSite d) ℂ :=
  Matrix.piKronecker fun _ : Fin z ↦ maxPairProj d
theorem maxBlockProj_def (d z : ℕ) :
    maxBlockProj d z = Matrix.piKronecker fun _ : Fin z ↦ maxPairProj d := by rfl
@[simp] theorem maxBlockProj_apply (d z : ℕ) (σ τ : Fin z → FoldedSite d) :
    maxBlockProj d z σ τ = ∏ a : Fin z, maxPairProj d (σ a) (τ a) := by simp [maxBlockProj_def]

/-- Folded representation of a unitary two-qudit gate is unitary. -/
theorem foldedGate_mem_unitaryGroup {d : ℕ} {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) :
    foldedGate U ∈ Matrix.unitaryGroup (FoldedSite d × FoldedSite d) ℂ := by
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, foldedGate_conjTranspose,
    ← foldedGate_mul, hUU, foldedGate_one]

/-- Graphical top-contraction unitarity identity: contracting both output legs of a unitary
folded gate with $|\circ\rangle$ leaves $|\circ\rangle \otimes |\circ\rangle$ invariant. -/
theorem vecMul_foldedGate_bulletVec {d : ℕ} {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) :
    (fun p : FoldedSite d × FoldedSite d ↦ bulletVec d p.1 * bulletVec d p.2) ᵥ* foldedGate U =
      fun p ↦ bulletVec d p.1 * bulletVec d p.2 := by
  ext ⟨⟨k₁, k₂⟩, ⟨l₁, l₂⟩⟩
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, bulletVec_apply, foldedGate_apply]
  have hsum : (∑ i₁ : Fin d, ∑ i₂ : Fin d, ∑ j₁ : Fin d, ∑ j₂ : Fin d,
      (if i₁ = i₂ then (1 : ℂ) else 0) * (if j₁ = j₂ then 1 else 0) *
        (U (i₁, j₁) (k₁, l₁) * star (U (i₂, j₂) (k₂, l₂)))) = (Uᴴ * U) (k₂, l₂) (k₁, l₁) := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, mul_comm]
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [hsum, hUU]
  by_cases hk : k₁ = k₂ <;> by_cases hl : l₁ = l₂ <;> simp [Matrix.one_apply, hk, hl, eq_comm]

/-- Graphical bottom-contraction unitarity identity: contracting both input legs of a unitary
folded gate with $|\circ\rangle$ leaves $|\circ\rangle \otimes |\circ\rangle$ invariant. -/
theorem foldedGate_mulVec_bulletVec {d : ℕ} {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) :
    foldedGate U *ᵥ (fun p : FoldedSite d × FoldedSite d ↦ bulletVec d p.1 * bulletVec d p.2) =
      fun p ↦ bulletVec d p.1 * bulletVec d p.2 := by
  ext ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, bulletVec_apply, foldedGate_apply]
  have hsum : (∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ l₁ : Fin d, ∑ l₂ : Fin d,
      U (i₁, j₁) (k₁, l₁) * star (U (i₂, j₂) (k₂, l₂)) *
        ((if k₁ = k₂ then (1 : ℂ) else 0) * (if l₁ = l₂ then 1 else 0))) =
      (U * Uᴴ) (i₁, j₁) (i₂, j₂) := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply]
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [hsum, hUU]
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [Matrix.one_apply, hi, hj]

/-- Graphical right-contraction dual-unitarity identity in folded coordinates: contracting the
right input and output folded legs with $|\circ\rangle$ yields $|\circ\rangle \langle \circ|$ on
the left leg. -/
theorem IsDualUnitary.sum_foldedGate_right_bulletVec {d : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hU : IsDualUnitary U) (p₁ q₁ : FoldedSite d) :
    (∑ q₂ : FoldedSite d, ∑ p₂ : FoldedSite d,
        bulletVec d p₂ * foldedGate U (p₁, p₂) (q₁, q₂) * bulletVec d q₂) =
      bulletVec d p₁ * bulletVec d q₁ := by
  rcases p₁ with ⟨i₁, i₂⟩; rcases q₁ with ⟨k₁, k₂⟩
  simp only [Fintype.sum_prod_type, bulletVec_apply, foldedGate_apply]
  have hsum : (∑ l₁ : Fin d, ∑ l₂ : Fin d, ∑ j₁ : Fin d, ∑ j₂ : Fin d,
      (if j₁ = j₂ then (1 : ℂ) else 0) * (U (i₁, j₁) (k₁, l₁) * star (U (i₂, j₂) (k₂, l₂))) *
        (if l₁ = l₂ then 1 else 0)) =
      (spaceTimeSwap U * (spaceTimeSwap U)ᴴ) (k₁, i₁) (k₂, i₂) := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply]
  have hswap : spaceTimeSwap U * (spaceTimeSwap U)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU.2
  rw [hsum, hswap]
  by_cases hi : i₁ = i₂ <;> by_cases hk : k₁ = k₂ <;> simp [Matrix.one_apply, hi, hk]

/-- Graphical left-contraction dual-unitarity identity in folded coordinates: contracting the
left input and output folded legs with $|\circ\rangle$ yields $|\circ\rangle \langle \circ|$ on
the right leg. -/
theorem IsDualUnitary.sum_foldedGate_left_bulletVec {d : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hU : IsDualUnitary U) (p₂ q₂ : FoldedSite d) :
    (∑ q₁ : FoldedSite d, ∑ p₁ : FoldedSite d,
        bulletVec d p₁ * foldedGate U (p₁, p₂) (q₁, q₂) * bulletVec d q₁) =
      bulletVec d p₂ * bulletVec d q₂ := by
  rcases p₂ with ⟨j₁, j₂⟩; rcases q₂ with ⟨l₁, l₂⟩
  simp only [Fintype.sum_prod_type, bulletVec_apply, foldedGate_apply]
  have hsum : (∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ i₁ : Fin d, ∑ i₂ : Fin d,
      (if i₁ = i₂ then (1 : ℂ) else 0) * (U (i₁, j₁) (k₁, l₁) * star (U (i₂, j₂) (k₂, l₂))) *
        (if k₁ = k₂ then 1 else 0)) =
      ((spaceTimeSwap U)ᴴ * spaceTimeSwap U) (l₂, j₂) (l₁, j₁) := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, mul_comm]
  have hswap : (spaceTimeSwap U)ᴴ * spaceTimeSwap U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU.2
  rw [hsum, hswap]
  by_cases hj : j₁ = j₂ <;> by_cases hl : l₁ = l₂ <;> simp [Matrix.one_apply, hj, hl, eq_comm]

/-- Right partial trace rule for dual-unitary gates:
$\mathrm{tr}_2(U (A \otimes \mathbf{1}_d) U^\dagger) = \mathrm{tr}(A) \mathbf{1}_d$. -/
theorem IsDualUnitary.partialTraceRight_conj_kronecker_one {d : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hU : IsDualUnitary U)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.partialTraceRight (U * (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * Uᴴ) =
      A.trace • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext i₁ i₂
  have hlhs : Matrix.partialTraceRight (U * (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * Uᴴ) i₁ i₂ =
      ∑ k₁ : Fin d, ∑ k₂ : Fin d, A k₁ k₂ *
        ∑ l₁ : Fin d, ∑ j₁ : Fin d, U (i₁, j₁) (k₁, l₁) * star (U (i₂, j₁) (k₂, l₁)) := by
    simp only [Matrix.partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    conv_lhs => arg 2; ext j₁; arg 2; ext k₂; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext k₁; rw [Finset.sum_comm]; arg 2; ext k₂; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ by ring
  have hinner : ∀ k₁ k₂ : Fin d,
      (∑ l₁ : Fin d, ∑ j₁ : Fin d, U (i₁, j₁) (k₁, l₁) * star (U (i₂, j₁) (k₂, l₁))) =
        bulletVec d (i₁, i₂) * bulletVec d (k₁, k₂) := fun k₁ k₂ ↦ by
    rw [← hU.sum_foldedGate_right_bulletVec (i₁, i₂) (k₁, k₂)]; simp [Fintype.sum_prod_type]
  rw [hlhs]; simp_rw [hinner]
  by_cases hi : i₁ = i₂ <;> simp [bulletVec_apply, Matrix.trace, Matrix.diag_apply, hi]

/-- Left partial trace rule for dual-unitary gates:
$\mathrm{tr}_1(U (\mathbf{1}_d \otimes B) U^\dagger) = \mathrm{tr}(B) \mathbf{1}_d$. -/
theorem IsDualUnitary.partialTraceLeft_conj_one_kronecker {d : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hU : IsDualUnitary U)
    (B : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.partialTraceLeft (U * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ B) * Uᴴ) =
      B.trace • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hB : (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ B =
      swapGate d * (B ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * swapGate d :=
    (swapGate_mul_kronecker_mul_swapGate B 1).symm
  have hpt : ∀ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      Matrix.partialTraceLeft (swapGate d * X * swapGate d) = Matrix.partialTraceRight X := by
    intro X; rw [submatrix_swap_conj]; ext a b
    simp [Matrix.partialTraceLeft_apply, Matrix.partialTraceRight_apply]
  have hconj : U * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ B) * Uᴴ =
      swapGate d * ((swapGate d * U * swapGate d) *
        (B ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * (swapGate d * U * swapGate d)ᴴ) * swapGate d := by
    rw [hB]; simp only [Matrix.conjTranspose_mul, swapGate_conjTranspose, Matrix.mul_assoc]
    simp [← Matrix.mul_assoc, swapGate_mul_self]
  rw [hconj, hpt, hU.swapGate_conj.partialTraceRight_conj_kronecker_one]

/-- Left diagonal folded transfer matrix $T^{\mathrm{L}}_z$ of width $z$ constructed from a
two-qudit gate $U$. -/
noncomputable def leftTransferMatrix {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (z : ℕ) : Matrix (Fin z → FoldedSite d) (Fin z → FoldedSite d) ℂ :=
  Matrix.of fun σ τ ↦ ∑ w : Fin (z + 1) → FoldedSite d, bulletVec d (w 0) *
    (∏ a : Fin z, foldedGate U (σ a, w a.castSucc) (w a.succ, τ a)) * bulletVec d (w (Fin.last z))
theorem leftTransferMatrix_def {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (z : ℕ) :
    leftTransferMatrix U z = Matrix.of fun σ τ ↦ ∑ w : Fin (z + 1) → FoldedSite d,
      bulletVec d (w 0) * (∏ a : Fin z, foldedGate U (σ a, w a.castSucc) (w a.succ, τ a)) *
        bulletVec d (w (Fin.last z)) := by rfl
@[simp] theorem leftTransferMatrix_apply {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (z : ℕ) (σ τ : Fin z → FoldedSite d) : leftTransferMatrix U z σ τ =
      ∑ w : Fin (z + 1) → FoldedSite d, bulletVec d (w 0) *
        (∏ a : Fin z, foldedGate U (σ a, w a.castSucc) (w a.succ, τ a)) *
        bulletVec d (w (Fin.last z)) := by rfl

/-- Right diagonal folded transfer matrix $T^{\mathrm{R}}_z$ of width $z$, obtained from
`leftTransferMatrix` by spatial reflection of the local gate. -/
noncomputable def rightTransferMatrix {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (z : ℕ) : Matrix (Fin z → FoldedSite d) (Fin z → FoldedSite d) ℂ :=
  leftTransferMatrix (swapGate d * U * swapGate d) z
theorem rightTransferMatrix_def {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (z : ℕ) :
    rightTransferMatrix U z = leftTransferMatrix (swapGate d * U * swapGate d) z := by rfl
@[simp] theorem rightTransferMatrix_apply {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (z : ℕ) (σ τ : Fin z → FoldedSite d) :
    rightTransferMatrix U z σ τ = leftTransferMatrix (swapGate d * U * swapGate d) z σ τ := by rfl

private noncomputable def transferChain {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    ∀ (z : ℕ), (Fin z → FoldedSite d) → (Fin z → FoldedSite d) → FoldedSite d → ℂ
  | 0, _, _, w₀ => bulletVec d w₀
  | z + 1, σ, τ, w₀ => ∑ w₁ : FoldedSite d,
      foldedGate U (σ 0, w₀) (w₁, τ 0) * transferChain U z (σ ∘ Fin.succ) (τ ∘ Fin.succ) w₁

private lemma sum_prod_eq_transferChain {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    ∀ (z : ℕ) (σ τ : Fin z → FoldedSite d) (w₀ : FoldedSite d),
      (∑ w' : Fin z → FoldedSite d,
        (∏ a : Fin z, foldedGate U (σ a, Fin.cons (α := fun _ ↦ FoldedSite d) w₀ w' a.castSucc)
          (Fin.cons (α := fun _ ↦ FoldedSite d) w₀ w' a.succ, τ a)) *
          bulletVec d (Fin.cons (α := fun _ ↦ FoldedSite d) w₀ w' (Fin.last z))) =
        transferChain U z σ τ w₀
  | 0, _, _, _ => by rw [Fintype.sum_unique]; simp [transferChain]
  | z + 1, σ, τ, w₀ => by
      rw [← (Fin.consEquiv fun _ : Fin (z + 1) ↦ FoldedSite d).sum_comp,
        Fintype.sum_prod_type (α₁ := FoldedSite d)]; simp only [transferChain]
      refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
      rw [← sum_prod_eq_transferChain U z (σ ∘ Fin.succ) (τ ∘ Fin.succ) w₁, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w'' _ ↦ ?_
      rw [Fin.prod_univ_succ, ← Fin.succ_last z]
      simp only [Fin.consEquiv_apply, Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one,
        Fin.cons_one, Fin.cons_succ, mul_assoc]; rfl

private lemma leftTransferMatrix_eq_sum_transferChain {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (z : ℕ) (σ τ : Fin z → FoldedSite d) :
    leftTransferMatrix U z σ τ =
      ∑ w₀ : FoldedSite d, bulletVec d w₀ * transferChain U z σ τ w₀ := by
  rw [leftTransferMatrix_apply, ← (Fin.consEquiv fun _ : Fin (z + 1) ↦ FoldedSite d).sum_comp,
    Fintype.sum_prod_type (α₁ := FoldedSite d)]
  refine Finset.sum_congr rfl fun w₀ _ ↦ ?_
  rw [← sum_prod_eq_transferChain U z σ τ w₀, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Fin.consEquiv_apply, Fin.cons_zero, mul_assoc]

private lemma sum_transferChain_bulletTensorVec {d : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) :
    ∀ (z : ℕ) (σ : Fin z → FoldedSite d) (w₀ : FoldedSite d),
      (∑ τ : Fin z → FoldedSite d, transferChain U z σ τ w₀ * bulletTensorVec d z τ) =
        bulletTensorVec d z σ * bulletVec d w₀
  | 0, _, _ => by rw [Fintype.sum_unique]; simp [transferChain, bulletTensorVec_apply]
  | z + 1, σ, w₀ => by
      rw [← (Fin.consEquiv fun _ : Fin (z + 1) ↦ FoldedSite d).sum_comp,
        Fintype.sum_prod_type (α₁ := FoldedSite d)]
      have hgate := congr_fun (foldedGate_mulVec_bulletVec hU) (σ 0, w₀)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type (α₁ := FoldedSite d)] at hgate
      have h1 : ∀ τ₀ : FoldedSite d,
          (∑ τ' : Fin z → FoldedSite d, transferChain U (z + 1) σ (Fin.cons τ₀ τ') w₀ *
            bulletTensorVec d (z + 1) (Fin.cons τ₀ τ')) =
          bulletTensorVec d z (σ ∘ Fin.succ) * ∑ w₁ : FoldedSite d,
            foldedGate U (σ 0, w₀) (w₁, τ₀) * (bulletVec d w₁ * bulletVec d τ₀) := fun τ₀ ↦ by
        have h2 : ∀ τ' : Fin z → FoldedSite d, transferChain U (z + 1) σ (Fin.cons τ₀ τ') w₀ *
            bulletTensorVec d (z + 1) (Fin.cons τ₀ τ') = ∑ w₁ : FoldedSite d,
              foldedGate U (σ 0, w₀) (w₁, τ₀) * bulletVec d τ₀ *
                (transferChain U z (σ ∘ Fin.succ) τ' w₁ * bulletTensorVec d z τ') := fun τ' ↦ by
          simp only [transferChain, bulletTensorVec_apply, Fin.prod_univ_succ, Fin.cons_zero,
            Fin.cons_succ, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
          have hc : (Fin.cons τ₀ τ' ∘ Fin.succ) = τ' := funext fun _ ↦ rfl
          rw [hc]; ring
        simp_rw [h2]; rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
        rw [← Finset.mul_sum, sum_transferChain_bulletTensorVec hU z (σ ∘ Fin.succ) w₁]; ring
      simp only [Fin.consEquiv_apply, h1]
      rw [← Finset.mul_sum, Finset.sum_comm, hgate, bulletTensorVec_apply, bulletTensorVec_apply,
        Fin.prod_univ_succ]
      change (∏ a : Fin z, bulletVec d ((σ ∘ Fin.succ) a)) *
          (bulletVec d (σ 0) * bulletVec d w₀) =
        (bulletVec d (σ 0) * ∏ a : Fin z, bulletVec d ((σ ∘ Fin.succ) a)) * bulletVec d w₀
      ring

/-- For any unitary local gate $U$, $|\circ\rangle^{\otimes z}$ is a right eigenvector of
`leftTransferMatrix U z` with eigenvalue $d$. -/
theorem leftTransferMatrix_mulVec_bulletTensorVec {d : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (z : ℕ) :
    leftTransferMatrix U z *ᵥ bulletTensorVec d z = (d : ℂ) • bulletTensorVec d z := by
  ext σ; simp only [Matrix.mulVec, dotProduct, leftTransferMatrix_eq_sum_transferChain,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul]; rw [Finset.sum_comm]
  have h1 : ∀ w₀ : FoldedSite d,
      (∑ τ : Fin z → FoldedSite d, bulletVec d w₀ * transferChain U z σ τ w₀ *
        bulletTensorVec d z τ) = (bulletVec d w₀ * bulletVec d w₀) * bulletTensorVec d z σ := by
    intro w₀
    have h2 : (∑ τ : Fin z → FoldedSite d, bulletVec d w₀ * transferChain U z σ τ w₀ *
        bulletTensorVec d z τ) = bulletVec d w₀ * ∑ τ : Fin z → FoldedSite d,
          transferChain U z σ τ w₀ * bulletTensorVec d z τ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h2, sum_transferChain_bulletTensorVec hU z σ w₀]; ring
  simp_rw [h1, ← Finset.sum_mul]
  simpa [dotProduct] using congr_arg (· * bulletTensorVec d z σ) (dotProduct_bulletVec_self d)

/-- For any unitary local gate $U$, $|\circ\rangle^{\otimes z}$ is a left eigenvector of
`leftTransferMatrix U z` with eigenvalue $d$. -/
theorem vecMul_leftTransferMatrix_bulletTensorVec {d : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) :
    ∀ (z : ℕ), bulletTensorVec d z ᵥ* leftTransferMatrix U z = (d : ℂ) • bulletTensorVec d z
  | 0 => by
      ext τ; simp only [Matrix.vecMul, dotProduct, leftTransferMatrix_eq_sum_transferChain,
        transferChain, Pi.smul_apply, smul_eq_mul]; rw [Fintype.sum_unique]
      simpa [bulletTensorVec_apply, dotProduct] using dotProduct_bulletVec_self d
  | z + 1 => by
      ext τ; have ih := congr_fun (vecMul_leftTransferMatrix_bulletTensorVec hU z) (τ ∘ Fin.succ)
      simp only [Matrix.vecMul, dotProduct, leftTransferMatrix_eq_sum_transferChain,
        Pi.smul_apply, smul_eq_mul] at ih ⊢
      have hgate := congr_fun (vecMul_foldedGate_bulletVec hU)
      rw [← (Fin.consEquiv fun _ : Fin (z + 1) ↦ FoldedSite d).sum_comp,
        Fintype.sum_prod_type (α₁ := FoldedSite d)]
      have hinner : ∀ σ₀ : FoldedSite d, ∀ σ' : Fin z → FoldedSite d,
          bulletTensorVec d (z + 1) (Fin.cons σ₀ σ') *
            (∑ w₀ : FoldedSite d, bulletVec d w₀ * transferChain U (z + 1) (Fin.cons σ₀ σ') τ w₀) =
          ∑ w₁ : FoldedSite d,
            (∑ w₀ : FoldedSite d, (bulletVec d σ₀ * bulletVec d w₀) *
              foldedGate U (σ₀, w₀) (w₁, τ 0)) *
            (bulletTensorVec d z σ' * transferChain U z σ' (τ ∘ Fin.succ) w₁) := fun σ₀ σ' ↦ by
        simp only [transferChain, bulletTensorVec_apply, Fin.prod_univ_succ, Fin.cons_zero,
          Fin.cons_succ, Finset.mul_sum]
        have hc : (Fin.cons σ₀ σ' ∘ Fin.succ) = σ' := funext fun _ ↦ rfl
        simp_rw [hc]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp only [Fin.consEquiv_apply, hinner]
      conv_lhs => arg 2; ext σ₀; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      have hw₁ : ∀ w₁ : FoldedSite d, (∑ σ₀ : FoldedSite d,
          (∑ w₀ : FoldedSite d, (bulletVec d σ₀ * bulletVec d w₀) *
            foldedGate U (σ₀, w₀) (w₁, τ 0)) *
          (∑ σ' : Fin z → FoldedSite d,
            bulletTensorVec d z σ' * transferChain U z σ' (τ ∘ Fin.succ) w₁)) =
          bulletVec d (τ 0) * ∑ σ' : Fin z → FoldedSite d,
            bulletTensorVec d z σ' * (bulletVec d w₁ * transferChain U z σ' (τ ∘ Fin.succ) w₁) := by
        intro w₁; rw [← Finset.sum_mul]
        have hg : (∑ σ₀ : FoldedSite d, ∑ w₀ : FoldedSite d,
            (bulletVec d σ₀ * bulletVec d w₀) * foldedGate U (σ₀, w₀) (w₁, τ 0)) =
            bulletVec d w₁ * bulletVec d (τ 0) := by
          simpa [Matrix.vecMul, dotProduct, Fintype.sum_prod_type (α₁ := FoldedSite d)]
            using hgate (w₁, τ 0)
        rw [hg, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [← Finset.mul_sum, hw₁, ← Finset.mul_sum]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]; rw [ih]
      simp only [bulletTensorVec_apply, Fin.prod_univ_succ, Function.comp_apply]; ring

/-- For any unitary local gate $U$, $|\circ\rangle^{\otimes z}$ is an eigenvector of the
adjoint `(leftTransferMatrix U z)ᴴ` with eigenvalue $d$. -/
theorem conjTranspose_leftTransferMatrix_mulVec_bulletTensorVec {d : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (z : ℕ) :
    (leftTransferMatrix U z)ᴴ *ᵥ bulletTensorVec d z = (d : ℂ) • bulletTensorVec d z := by
  have h := congr_arg star (vecMul_leftTransferMatrix_bulletTensorVec hU z)
  rwa [Matrix.star_vecMul, star_bulletTensorVec, star_smul, star_bulletTensorVec,
    RCLike.star_def, Complex.conj_natCast] at h

/-- Right eigenvector property of `rightTransferMatrix` on $|\circ\rangle^{\otimes z}$. -/
theorem rightTransferMatrix_mulVec_bulletTensorVec {d : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (z : ℕ) :
    rightTransferMatrix U z *ᵥ bulletTensorVec d z = (d : ℂ) • bulletTensorVec d z :=
  leftTransferMatrix_mulVec_bulletTensorVec
    (mul_mem (mul_mem (swapGate_mem_unitaryGroup d) hU) (swapGate_mem_unitaryGroup d)) z

/-- Adjoint eigenvector property of `rightTransferMatrix` on $|\circ\rangle^{\otimes z}$. -/
theorem conjTranspose_rightTransferMatrix_mulVec_bulletTensorVec {d : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (z : ℕ) :
    (rightTransferMatrix U z)ᴴ *ᵥ bulletTensorVec d z = (d : ℂ) • bulletTensorVec d z :=
  conjTranspose_leftTransferMatrix_mulVec_bulletTensorVec
    (mul_mem (mul_mem (swapGate_mem_unitaryGroup d) hU) (swapGate_mem_unitaryGroup d)) z

/-- Right multiplication of a local gate by $\mathbf{1}_d \otimes v$ factors out
$(v \otimes v^*)^{\otimes z}$ on the right of `leftTransferMatrix`. -/
theorem leftTransferMatrix_mul_one_kronecker {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (v : Matrix (Fin d) (Fin d) ℂ) (z : ℕ) :
    leftTransferMatrix (U * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ v)) z =
      leftTransferMatrix U z * Matrix.piKronecker (fun _ : Fin z ↦ foldedSingle v) := by
  ext σ τ; simp only [leftTransferMatrix_apply, Matrix.mul_apply, Matrix.piKronecker_apply]
  have hgate : ∀ (a : Fin z) (w₁ w₂ : FoldedSite d),
      foldedGate (U * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ v)) (σ a, w₁) (w₂, τ a) =
        ∑ ρa : FoldedSite d, foldedGate U (σ a, w₁) (w₂, ρa) * foldedSingle v ρa (τ a) := by
    intro a w₁ w₂; rw [foldedGate_mul, foldedGate_kronecker, foldedSingle_one]
    simp [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := FoldedSite d), Matrix.kroneckerMap_apply,
      Matrix.one_apply]
  simp_rw [hgate, Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 3. Brickwork Many-Body Circuit, Initial Bell Chain, and Entanglement -/

/-- Many-body configuration space of a periodic ring of `L` two-qudit unit cells. -/
abbrev CellConfig (L d : ℕ) : Type := Fin L → Fin d × Fin d

/-- Equivalence identifying configurations on `Finset.univ : Finset (Fin L)` with
`CellConfig L d`. -/
def univCellEquiv (L d : ℕ) :
    (↥(Finset.univ : Finset (Fin L)) → Fin d × Fin d) ≃ CellConfig L d where
  toFun σ m := σ ⟨m, Finset.mem_univ m⟩
  invFun σ m := σ m.1
  left_inv _ := rfl
  right_inv _ := rfl
@[simp] theorem univCellEquiv_apply (L d : ℕ)
    (σ : ↥(Finset.univ : Finset (Fin L)) → Fin d × Fin d) (m : Fin L) :
    univCellEquiv L d σ m = σ ⟨m, Finset.mem_univ m⟩ := by rfl
@[simp] theorem univCellEquiv_symm_apply (L d : ℕ)
    (σ : CellConfig L d) (m : ↥(Finset.univ : Finset (Fin L))) :
    (univCellEquiv L d).symm σ m = σ m.1 := by rfl

/-- Normalized nearest-neighbor Bell pair state
$|\psi_0\rangle = \frac{1}{\sqrt{d}} \sum_{i=1}^d |i, i\rangle$. -/
noncomputable def bellPairVec (d : ℕ) : Fin d × Fin d → ℂ :=
  fun p ↦ if p.1 = p.2 then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0
theorem bellPairVec_def (d : ℕ) :
    bellPairVec d = fun p ↦ if p.1 = p.2 then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0 := by rfl
@[simp] theorem bellPairVec_apply (d : ℕ) (p : Fin d × Fin d) :
    bellPairVec d p = if p.1 = p.2 then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0 := by rfl

/-- Initial many-body Bell-pair product state $|\Psi_0\rangle = |\psi_0\rangle^{\otimes L}$. -/
noncomputable def bellChainVec (L d : ℕ) : CellConfig L d → ℂ :=
  fun σ ↦ ∏ m : Fin L, bellPairVec d (σ m)
theorem bellChainVec_def (L d : ℕ) :
    bellChainVec L d = fun σ ↦ ∏ m : Fin L, bellPairVec d (σ m) := by rfl
@[simp] theorem bellChainVec_apply (L d : ℕ) (σ : CellConfig L d) :
    bellChainVec L d σ = ∏ m : Fin L, bellPairVec d (σ m) := by rfl

/-- Half-cell spatial shift equivalence regrouping unit cells $(m, m + 1/2)$ into shifted pairs
$(m + 1/2, m + 1 \bmod L)$ on the periodic ring. -/
def halfShiftEquiv (L d : ℕ) [NeZero L] : CellConfig L d ≃ CellConfig L d where
  toFun σ m := ((σ m).2, (σ ⟨(m.1 + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩).1)
  invFun τ m := ((τ ⟨(m.1 + (L - 1)) % L, Nat.mod_lt _ (NeZero.pos L)⟩).2, (τ m).1)
  left_inv σ := by
    funext m; simp only [Nat.mod_add_mod]
    have hm : (⟨(m.1 + (L - 1) + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = m := Fin.ext <| by
      dsimp only
      have hadd : m.1 + (L - 1) + 1 = m.1 + L := by have := NeZero.pos L; omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt m.2]
    rw [hm]
  right_inv τ := by
    funext m; simp only [Nat.mod_add_mod]
    have hm : (⟨(m.1 + 1 + (L - 1)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = m := Fin.ext <| by
      dsimp only
      have hadd : m.1 + 1 + (L - 1) = m.1 + L := by have := NeZero.pos L; omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt m.2]
    rw [hm]
@[simp] theorem halfShiftEquiv_apply (L d : ℕ) [NeZero L] (σ : CellConfig L d) (m : Fin L) :
    halfShiftEquiv L d σ m =
      ((σ m).2, (σ ⟨(m.1 + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩).1) := by rfl
@[simp] theorem halfShiftEquiv_symm_apply (L d : ℕ) [NeZero L] (τ : CellConfig L d) (m : Fin L) :
    (halfShiftEquiv L d).symm τ m =
      ((τ ⟨(m.1 + (L - 1)) % L, Nat.mod_lt _ (NeZero.pos L)⟩).2, (τ m).1) := by rfl

/-- Even brickwork layer $\mathbb{U}_e = U^{\otimes L}$ acting within each unit cell. -/
noncomputable def evenLayerMatrix {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (L : ℕ) : Matrix (CellConfig L d) (CellConfig L d) ℂ := Matrix.piKronecker fun _ : Fin L ↦ U
theorem evenLayerMatrix_def {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (L : ℕ) :
    evenLayerMatrix U L = Matrix.piKronecker fun _ : Fin L ↦ U := by rfl
@[simp] theorem evenLayerMatrix_apply {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (L : ℕ) (σ τ : CellConfig L d) :
    evenLayerMatrix U L σ τ = ∏ m : Fin L, U (σ m) (τ m) := by simp [evenLayerMatrix_def]

/-- Odd brickwork layer $\mathbb{U}_o$ acting across neighboring unit cells via `halfShiftEquiv`. -/
noncomputable def oddLayerMatrix {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (L : ℕ) [NeZero L] : Matrix (CellConfig L d) (CellConfig L d) ℂ :=
  (evenLayerMatrix U L).submatrix (halfShiftEquiv L d) (halfShiftEquiv L d)
theorem oddLayerMatrix_def {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (L : ℕ) [NeZero L] : oddLayerMatrix U L =
      (evenLayerMatrix U L).submatrix (halfShiftEquiv L d) (halfShiftEquiv L d) := by rfl
@[simp] theorem oddLayerMatrix_apply {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (L : ℕ) [NeZero L] (σ τ : CellConfig L d) :
    oddLayerMatrix U L σ τ =
      evenLayerMatrix U L (halfShiftEquiv L d σ) (halfShiftEquiv L d τ) := by rfl

/-- Single brickwork Floquet step $\mathbb{U} = \mathbb{U}_e \mathbb{U}_o$. -/
noncomputable def circuitStepMatrix {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (L : ℕ) [NeZero L] : Matrix (CellConfig L d) (CellConfig L d) ℂ :=
  evenLayerMatrix U L * oddLayerMatrix U L
theorem circuitStepMatrix_def {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (L : ℕ) [NeZero L] : circuitStepMatrix U L = evenLayerMatrix U L * oddLayerMatrix U L := by rfl

/-- Many-body state vector $|\Psi_t\rangle = \mathbb{U}^t |\Psi_0\rangle$ after `t` brickwork
time steps. -/
noncomputable def circuitStateVec {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (L : ℕ) [NeZero L] (t : ℕ) : CellConfig L d → ℂ :=
  (circuitStepMatrix U L ^ t) *ᵥ bellChainVec L d
theorem circuitStateVec_def {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (L : ℕ) [NeZero L] (t : ℕ) :
    circuitStateVec U L t = (circuitStepMatrix U L ^ t) *ᵥ bellChainVec L d := by rfl

/-- Subsystem $A = [0, \ell) \cup [\ell + x, 2\ell + x)$ of two disjoint intervals of `l` unit
cells separated by `x` unit cells on the ring `Fin L`. -/
def disjointIntervalCells (L l x : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun m : Fin L ↦ m.1 < l ∨ (l + x ≤ m.1 ∧ m.1 < 2 * l + x)
theorem disjointIntervalCells_def (L l x : ℕ) : disjointIntervalCells L l x =
    Finset.univ.filter fun m : Fin L ↦ m.1 < l ∨ (l + x ≤ m.1 ∧ m.1 < 2 * l + x) := by rfl
@[simp] theorem mem_disjointIntervalCells_iff {L l x : ℕ} {m : Fin L} :
    m ∈ disjointIntervalCells L l x ↔ m.1 < l ∨ (l + x ≤ m.1 ∧ m.1 < 2 * l + x) := by
  simp [disjointIntervalCells_def]

/-- When $2\ell + x \le L$, the two-interval subsystem contains exactly $2\ell$ unit cells
($4\ell$ qudits). -/
theorem card_disjointIntervalCells {L l x : ℕ} (hL : 2 * l + x ≤ L) :
    (disjointIntervalCells L l x).card = 2 * l := by
  rw [disjointIntervalCells_def, Finset.filter_or]
  set s₁ : Finset (Fin L) := Finset.univ.filter fun m : Fin L ↦ m.1 < l
  set s₂ : Finset (Fin L) := Finset.univ.filter fun m : Fin L ↦ l + x ≤ m.1 ∧ m.1 < 2 * l + x
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ by
    simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂; omega
  let emb₁ : Fin l ↪ Fin L := ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let emb₂ : Fin l ↪ Fin L := ⟨fun i ↦ ⟨l + x + i.1, by omega⟩, fun _ _ h ↦ by
    have := Fin.mk.inj h; exact Fin.ext (by omega)⟩
  have hs₁ : s₁ = Finset.univ.map emb₁ := by
    ext m; simp only [s₁, emb₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hm ↦ ⟨⟨m.1, hm⟩, Fin.ext rfl⟩, by rintro ⟨i, rfl⟩; exact i.2⟩
  have hs₂ : s₂ = Finset.univ.map emb₂ := by
    ext m; simp only [s₂, emb₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun hm ↦ ⟨⟨m.1 - (l + x), by omega⟩, Fin.ext ?_⟩, ?_⟩
    · change l + x + (m.1 - (l + x)) = m.1; omega
    · rintro ⟨i, rfl⟩; change l + x ≤ l + x + i.1 ∧ l + x + i.1 < 2 * l + x; omega
  rw [Finset.card_union_of_disjoint hdisj, hs₁, hs₂, Finset.card_map, Finset.card_map,
    Finset.card_fin, two_mul]

/-- Reduced density matrix $\rho_A(t) = \mathrm{tr}_{\overline{A}} |\Psi_t\rangle\langle \Psi_t|$
of the disjoint-interval subsystem at time step `t`. -/
noncomputable def reducedDensityMatrix {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (L : ℕ) [NeZero L] (l x t : ℕ) : Matrix (disjointIntervalCells L l x → Fin d × Fin d)
      (disjointIntervalCells L l x → Fin d × Fin d) ℂ :=
  TauCeti.QuantumSpin.partialTrace (Finset.subset_univ (disjointIntervalCells L l x))
    ((Matrix.vecMulVec (circuitStateVec U L t) (star (circuitStateVec U L t))).submatrix
      (univCellEquiv L d) (univCellEquiv L d))
theorem reducedDensityMatrix_def {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (L : ℕ) [NeZero L] (l x t : ℕ) : reducedDensityMatrix U L l x t =
      TauCeti.QuantumSpin.partialTrace (Finset.subset_univ (disjointIntervalCells L l x))
        ((Matrix.vecMulVec (circuitStateVec U L t) (star (circuitStateVec U L t))).submatrix
          (univCellEquiv L d) (univCellEquiv L d)) := by rfl

/-- Both brickwork layers and the Floquet step matrix are unitary when the local gate is unitary. -/
theorem circuitStepMatrix_mem_unitaryGroup {d : ℕ} {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (L : ℕ) [NeZero L] :
    circuitStepMatrix U L ∈ Matrix.unitaryGroup (CellConfig L d) ℂ := by
  have heven : evenLayerMatrix U L ∈ Matrix.unitaryGroup (CellConfig L d) ℂ :=
    evenLayerMatrix_def U L ▸ Matrix.piKronecker_mem_unitaryGroup fun _ ↦ hU
  have hodd : oddLayerMatrix U L ∈ Matrix.unitaryGroup (CellConfig L d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at heven ⊢
    have hconj : ((evenLayerMatrix U L).submatrix (halfShiftEquiv L d) (halfShiftEquiv L d))ᴴ =
        (evenLayerMatrix U L)ᴴ.submatrix (halfShiftEquiv L d) (halfShiftEquiv L d) := by
      ext σ τ; simp [Matrix.conjTranspose_apply]
    rw [oddLayerMatrix_def, hconj, Matrix.submatrix_mul_equiv, heven]; ext; simp [Matrix.one_apply]
  exact circuitStepMatrix_def U L ▸ mul_mem heven hodd

private lemma dotProduct_bellPairVec_self {d : ℕ} (hd : 1 ≤ d) :
    star (bellPairVec d) ⬝ᵥ bellPairVec d = 1 := by
  have hsqrt : (Real.sqrt d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, bellPairVec_apply]
  have h1 : ∀ i : Fin d, (∑ j : Fin d, star (if i = j then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0) *
      (if i = j then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0)) =
      (((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt d : ℝ) : ℂ)⁻¹) := fun i ↦ by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]; simp
  simp_rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have h2 : (d : ℂ) * (((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt d : ℝ) : ℂ)⁻¹) =
      (d : ℂ) * (((Real.sqrt d : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ := by push_cast; ring
  rw [h2, hsqrt]; push_cast; exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

private lemma dotProduct_bellChainVec_self {L d : ℕ} (hd : 1 ≤ d) :
    star (bellChainVec L d) ⬝ᵥ bellChainVec L d = 1 := by
  have hpair : ∑ p : Fin d × Fin d, star (bellPairVec d p) * bellPairVec d p = 1 :=
    dotProduct_bellPairVec_self hd
  change ∑ σ : CellConfig L d, star (bellChainVec L d σ) * bellChainVec L d σ = 1
  have hprod : ∀ σ : CellConfig L d, star (bellChainVec L d σ) * bellChainVec L d σ =
      ∏ m : Fin L, (star (bellPairVec d (σ m)) * bellPairVec d (σ m)) := fun σ ↦ by
    rw [bellChainVec_apply, star_prod, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← (Fintype.prod_sum fun (_ : Fin L) (p : Fin d × Fin d) ↦
    star (bellPairVec d p) * bellPairVec d p), Finset.prod_const, Finset.card_fin, hpair, one_pow]

private lemma isDensityMatrix_vecMulVec_of_norm_one {α : Type*} [Fintype α]
    {ψ : α → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) : (Matrix.vecMulVec ψ (star ψ)).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]; refine ⟨?_, ?_⟩
  · let C : Matrix α (Fin 1) ℂ := Matrix.of fun i _ ↦ ψ i
    have heq : Matrix.vecMulVec ψ (star ψ) = Cᴴᴴ * Cᴴ := by
      ext i j; simp [C, Matrix.vecMulVec_apply, Matrix.mul_apply]
    exact heq ▸ Matrix.posSemidef_conjTranspose_mul_self Cᴴ
  · simpa [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct,
      Pi.star_apply, mul_comm] using hψ

/-- When $d \ge 1$ and the local two-qudit gate $U$ is unitary, the disjoint-interval reduced
density matrix $\rho_A(t)$ is a valid positive semidefinite unit-trace density matrix. -/
theorem isDensityMatrix_reducedDensityMatrix {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (L : ℕ) [NeZero L] (l x t : ℕ) :
    (reducedDensityMatrix U L l x t).IsDensityMatrix := by
  have hstep : circuitStepMatrix U L ^ t ∈ Matrix.unitaryGroup (CellConfig L d) ℂ :=
    pow_mem (circuitStepMatrix_mem_unitaryGroup hU L) t
  have hUU : (circuitStepMatrix U L ^ t)ᴴ * (circuitStepMatrix U L ^ t) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hstep
  have hnorm : star (circuitStateVec U L t) ⬝ᵥ circuitStateVec U L t = 1 := by
    rw [circuitStateVec_def, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      hUU, Matrix.vecMul_one]; exact dotProduct_bellChainVec_self hd
  have hpure : ((Matrix.vecMulVec (circuitStateVec U L t) (star (circuitStateVec U L t))).submatrix
      (univCellEquiv L d) (univCellEquiv L d)).IsDensityMatrix :=
    (Matrix.isDensityMatrix_submatrix_equiv (𝕜 := ℂ) (univCellEquiv L d)).mpr
      (isDensityMatrix_vecMulVec_of_norm_one hnorm)
  rw [reducedDensityMatrix_def, Matrix.isDensityMatrix_iff]
  exact ⟨hpure.posSemidef.quantumSpinPartialTrace _,
    (TauCeti.QuantumSpin.trace_partialTrace _ _).trans hpure.trace⟩

/-- Disjoint-interval von Neumann entanglement entropy
$S_A(t) = -\mathrm{tr}(\rho_A(t) \log \rho_A(t))$. -/
noncomputable def entanglementEntropy {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (L : ℕ) [NeZero L] (l x t : ℕ) : ℝ := (reducedDensityMatrix U L l x t).vonNeumannEntropy
theorem entanglementEntropy_def {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (L : ℕ) [NeZero L] (l x t : ℕ) :
    entanglementEntropy U L l x t = (reducedDensityMatrix U L l x t).vonNeumannEntropy := by rfl

/-! ### 4. Charged Dual-Unitary Soliton Structure and Mutual Information -/

/-- A complete family of mutually orthogonal Hermitian projectors resolving the single-qudit
identity $\sum_\alpha \Pi_\alpha = \mathbf{1}_d$. -/
structure IsCompleteProjSet {d m : ℕ} (P : Fin m → Matrix (Fin d) (Fin d) ℂ) : Prop where
  /-- Each projector in the family is Hermitian. -/
  isHermitian : ∀ α : Fin m, (P α).IsHermitian
  /-- Each projector in the family is idempotent. -/
  mul_self : ∀ α : Fin m, P α * P α = P α
  /-- Distinct projectors in the family are mutually orthogonal. -/
  mul_eq_zero_of_ne : ∀ {α β : Fin m}, α ≠ β → P α * P β = 0
  /-- The projectors sum to the identity matrix on $\mathbb{C}^d$. -/
  sum_eq_one : ∑ α : Fin m, P α = 1

theorem isCompleteProjSet_def {d m : ℕ} (P : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    IsCompleteProjSet P = ((∀ α : Fin m, (P α).IsHermitian) ∧ (∀ α : Fin m, P α * P α = P α) ∧
      (∀ {α β : Fin m}, α ≠ β → P α * P β = 0) ∧ ∑ α : Fin m, P α = 1) := by
  ext; exact ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
@[simp] theorem isCompleteProjSet_iff {d m : ℕ} {P : Fin m → Matrix (Fin d) (Fin d) ℂ} :
    IsCompleteProjSet P ↔ (∀ α : Fin m, (P α).IsHermitian) ∧ (∀ α : Fin m, P α * P α = P α) ∧
      (∀ {α β : Fin m}, α ≠ β → P α * P β = 0) ∧ ∑ α : Fin m, P α = 1 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- Every projector in a complete Hermitian projector set is positive semidefinite. -/
theorem IsCompleteProjSet.posSemidef {d m : ℕ} {P : Fin m → Matrix (Fin d) (Fin d) ℂ}
    (hP : IsCompleteProjSet P) (α : Fin m) : (P α).PosSemidef := by
  have heq : P α = (P α)ᴴ * P α := by rw [(hP.isHermitian α).eq, hP.mul_self α]
  exact heq ▸ Matrix.posSemidef_conjTranspose_mul_self (P α)

/-- A dual-unitary gate $U$ equipped with left-moving and right-moving complete soliton projector
sets satisfying $U (\Pi^{\mathrm{R}}_\alpha \otimes \Pi^{\mathrm{L}}_\beta) =
(\Pi^{\mathrm{L}}_\beta \otimes \Pi^{\mathrm{R}}_\alpha) U$. -/
structure IsChargedDualUnitary {d mL mR : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ) (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ) : Prop where
  /-- The underlying two-qudit gate is dual-unitary. -/
  isDualUnitary : IsDualUnitary U
  /-- The left-moving soliton projectors form a complete orthogonal projector family. -/
  projLeft : IsCompleteProjSet PL
  /-- The right-moving soliton projectors form a complete orthogonal projector family. -/
  projRight : IsCompleteProjSet PR
  /-- Time evolution shifts right-moving and left-moving charge projectors ballistically across
  the gate. -/
  soliton_comm : ∀ (α : Fin mR) (β : Fin mL), U * (PR α ⊗ₖ PL β) = (PL β ⊗ₖ PR α) * U

theorem isChargedDualUnitary_def {d mL mR : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ) (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ) :
    IsChargedDualUnitary U PL PR = (IsDualUnitary U ∧ IsCompleteProjSet PL ∧ IsCompleteProjSet PR ∧
      ∀ (α : Fin mR) (β : Fin mL), U * (PR α ⊗ₖ PL β) = (PL β ⊗ₖ PR α) * U) := by
  ext; exact ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
@[simp] theorem isChargedDualUnitary_iff {d mL mR : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ}
    {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ} : IsChargedDualUnitary U PL PR ↔
      IsDualUnitary U ∧ IsCompleteProjSet PL ∧ IsCompleteProjSet PR ∧
        ∀ (α : Fin mR) (β : Fin mL), U * (PR α ⊗ₖ PL β) = (PL β ⊗ₖ PR α) * U :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- Right-moving single-leg soliton conservation across a charged dual-unitary gate:
$U (\Pi^{\mathrm{R}}_\alpha \otimes \mathbf{1}_d) =
(\mathbf{1}_d \otimes \Pi^{\mathrm{R}}_\alpha) U$. -/
theorem IsChargedDualUnitary.mul_projRight_kronecker_one {d mL mR : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ}
    {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ} (hC : IsChargedDualUnitary U PL PR) (α : Fin mR) :
    U * (PR α ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) =
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ PR α) * U := by
  have hsumL : PR α ⊗ₖ (∑ β : Fin mL, PL β) = ∑ β : Fin mL, (PR α ⊗ₖ PL β) := by
    ext p q; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  have hsumR : (∑ β : Fin mL, PL β) ⊗ₖ PR α = ∑ β : Fin mL, (PL β ⊗ₖ PR α) := by
    ext p q; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  rw [← hC.projLeft.sum_eq_one, hsumL, Matrix.mul_sum, hsumR, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun β _ ↦ hC.soliton_comm α β

/-- Left-moving single-leg soliton conservation across a charged dual-unitary gate:
$U (\mathbf{1}_d \otimes \Pi^{\mathrm{L}}_\beta) =
(\Pi^{\mathrm{L}}_\beta \otimes \mathbf{1}_d) U$. -/
theorem IsChargedDualUnitary.mul_one_kronecker_projLeft {d mL mR : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ}
    {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ} (hC : IsChargedDualUnitary U PL PR) (β : Fin mL) :
    U * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ PL β) =
      (PL β ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * U := by
  have hsumR : (∑ α : Fin mR, PR α) ⊗ₖ PL β = ∑ α : Fin mR, (PR α ⊗ₖ PL β) := by
    ext p q; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  have hsumL : PL β ⊗ₖ (∑ α : Fin mR, PR α) = ∑ α : Fin mR, (PL β ⊗ₖ PR α) := by
    ext p q; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [← hC.projRight.sum_eq_one, hsumR, Matrix.mul_sum, hsumL, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun α _ ↦ hC.soliton_comm α β

/-- Projected charge-sector block
$U^{\alpha, \beta} = (\Pi^{\mathrm{L}}_\beta \otimes \Pi^{\mathrm{R}}_\alpha) U
(\Pi^{\mathrm{R}}_\alpha \otimes \Pi^{\mathrm{L}}_\beta)$ of a two-qudit gate. -/
noncomputable def chargeBlock {d mL mR : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ) (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ)
    (α : Fin mR) (β : Fin mL) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (PL β ⊗ₖ PR α) * U * (PR α ⊗ₖ PL β)
theorem chargeBlock_def {d mL mR : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ) (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ)
    (α : Fin mR) (β : Fin mL) :
    chargeBlock U PL PR α β = (PL β ⊗ₖ PR α) * U * (PR α ⊗ₖ PL β) := by rfl

/-- Effective Hilbert-space dimension $d_\alpha = \mathrm{Re}\,\mathrm{tr}(\Pi_\alpha)$ of a
charge projector sector. -/
noncomputable def chargeDim {d m : ℕ} (P : Fin m → Matrix (Fin d) (Fin d) ℂ) (α : Fin m) : ℝ :=
  RCLike.re (P α).trace
theorem chargeDim_def {d m : ℕ} (P : Fin m → Matrix (Fin d) (Fin d) ℂ) (α : Fin m) :
    chargeDim P α = RCLike.re (P α).trace := by rfl

/-- Joint classical charge probability distribution
$c_{\alpha, \beta} = \mathrm{Re}\,\mathrm{tr}(\Pi^{\mathrm{L}}_\alpha \Pi^{\mathrm{R}}_\beta) / d$
induced by a maximally entangled Bell pair. -/
noncomputable def chargeJointProb {d mL mR : ℕ} (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ)
    (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ) (α : Fin mL) (β : Fin mR) : ℝ :=
  RCLike.re (PL α * PR β).trace / (d : ℝ)
theorem chargeJointProb_def {d mL mR : ℕ} (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ)
    (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ) (α : Fin mL) (β : Fin mR) :
    chargeJointProb PL PR α β = RCLike.re (PL α * PR β).trace / (d : ℝ) := by rfl

/-- Marginal charge probability $c_\alpha = d_\alpha / d$ of a single soliton sector. -/
noncomputable def chargeMarginal {d m : ℕ} (P : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (α : Fin m) : ℝ := chargeDim P α / (d : ℝ)
theorem chargeMarginal_def {d m : ℕ} (P : Fin m → Matrix (Fin d) (Fin d) ℂ) (α : Fin m) :
    chargeMarginal P α = chargeDim P α / (d : ℝ) := by rfl

/-- Classical mutual information $I_{\mathrm{L} : \mathrm{R}}$ between left-moving and
right-moving conserved soliton charges on a Bell pair. -/
noncomputable def chargeMutualInfo {d mL mR : ℕ} (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ)
    (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (∑ α : Fin mL, ∑ β : Fin mR,
      chargeJointProb PL PR α β * Real.log (chargeJointProb PL PR α β)) -
    (∑ α : Fin mL, chargeMarginal PL α * Real.log (chargeMarginal PL α)) -
    (∑ β : Fin mR, chargeMarginal PR β * Real.log (chargeMarginal PR β))
theorem chargeMutualInfo_def {d mL mR : ℕ} (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ)
    (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ) : chargeMutualInfo PL PR =
      (∑ α : Fin mL, ∑ β : Fin mR,
          chargeJointProb PL PR α β * Real.log (chargeJointProb PL PR α β)) -
        (∑ α : Fin mL, chargeMarginal PL α * Real.log (chargeMarginal PL α)) -
        (∑ β : Fin mR, chargeMarginal PR β * Real.log (chargeMarginal PR β)) := by rfl

/-- Each joint charge sector weight $c_{\alpha, \beta}$ is nonnegative for complete Hermitian
projector sets. -/
theorem chargeJointProb_nonneg {d mL mR : ℕ} {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ}
    {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ} (hL : IsCompleteProjSet PL)
    (hR : IsCompleteProjSet PR) (α : Fin mL) (β : Fin mR) : 0 ≤ chargeJointProb PL PR α β := by
  rw [chargeJointProb_def]; refine div_nonneg ?_ (Nat.cast_nonneg d)
  have htr : (PL α * PR β).trace = ((PL α)ᴴ * PR β * PL α).trace := by
    rw [(hL.isHermitian α).eq, Matrix.trace_mul_comm (PL α * PR β) (PL α), ← Matrix.mul_assoc,
      hL.mul_self α]
  have hpsd : ((PL α)ᴴ * PR β * PL α).PosSemidef := by
    simpa [Matrix.mul_assoc] using (hR.posSemidef β).conjTranspose_mul_mul_same (PL α)
  exact htr ▸ (Complex.le_def.mp hpsd.trace_nonneg).1

/-- Summing $c_{\alpha, \beta}$ over right-moving sectors $\beta$ yields the left marginal
$c^{\mathrm{L}}_\alpha$. -/
theorem sum_chargeJointProb_right {d mL mR : ℕ} {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ}
    {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ} (hR : IsCompleteProjSet PR) (α : Fin mL) :
    ∑ β : Fin mR, chargeJointProb PL PR α β = chargeMarginal PL α := by
  simp only [chargeJointProb_def, chargeMarginal_def, chargeDim_def, ← Finset.sum_div]
  congr 1; rw [← map_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hR.sum_eq_one, Matrix.mul_one]

/-- Summing $c_{\alpha, \beta}$ over left-moving sectors $\alpha$ yields the right marginal
$c^{\mathrm{R}}_\beta$. -/
theorem sum_chargeJointProb_left {d mL mR : ℕ} {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ}
    {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ} (hL : IsCompleteProjSet PL) (β : Fin mR) :
    ∑ α : Fin mL, chargeJointProb PL PR α β = chargeMarginal PR β := by
  simp only [chargeJointProb_def, chargeMarginal_def, chargeDim_def, ← Finset.sum_div]
  congr 1; rw [← map_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hL.sum_eq_one, one_mul]

end Papers.arxiv_2408_16750
