module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delfosse, Gilles Zémor, "Correction
   of circuit faults in a stacked quantum memory using rank-metric codes", arXiv:2411.09173
   (v1), https://arxiv.org/abs/2411.09173v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Stacked Quantum Memory and Circuit Fault Rank Bound

This module formalizes Section 5 of Nicolas Delfosse and
Gilles Zémor, *"Correction of circuit faults in a stacked quantum memory using rank-metric codes"*
(`arXiv:2411.09173v1`), building directly on `QuantumInformation.pauliQubitGroup` from
`PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli`:

1. **Stacked Pauli errors and symplectic rank (`StackedPauliError`)**:
   An unphased $\ell \times n$ stacked Pauli error `P : StackedPauliError ℓ n` is represented by
   binary matrices `P.x, P.z : Matrix (Fin ℓ) (Fin n) (ZMod 2)` (with `(0,0) = I`, `(1,0) = X`,
   `(0,1) = Z`, `(1,1) = Y`), forming an elementary abelian $2$-group under componentwise Pauli
   multiplication modulo global phase. It embeds into `QuantumInformation.pauliQubitGroup (ℓ * n)`
   via `finProdFinEquiv` (`toPauliNUnitary`), restricts to row layers `layerSymplectic i` and
   `layerPauli i`, and has rank `stackedRank P` equal to the $\mathbb{F}_2$-rank of its
   $\ell \times 2n$ symplectic matrix `symplecticMatrix P`
   (`stackedRank_eq_rank_symplecticMatrix`).
2. **Clifford gates and row-wise conjugation (`IsCliffordGate`, `cliffordSymplecticAut`)**:
   Every $n$-qubit Clifford unitary $U \in \mathrm{U}(2^n)$ normalizing `pauliQubitGroup n`
   induces an $\mathbb{F}_2$-linear symplectic automorphism `cliffordSymplecticAut hU`, so
   conjugating every layer of a stacked Pauli error preserves `stackedRank`
   (`stackedRank_conjRows`). Moreover, $U^{\otimes \ell}$ (`stackedUnitary ℓ U`) conjugates
   `P.toPauliNUnitary` into `(conjRows hU P).toPauliNUnitary` up to a global Pauli phase
   $\lambda \in \{\pm 1, \pm i\}$ (`stackedUnitary_mul_pauli_mul_inv`).
3. **Cell-support bound and stacked circuit fault rank bound**:
   Any stacked Pauli error supported on a subset $S$ of cells has rank at most $2|S|$
   (`stackedRank_le_two_mul_card_of_supported`), so single- and two-cell faults have rank at most
   $4$. Propagating at most $t$ faulty single- or two-qubit Clifford gates to the left of
   $U_{s-1}^{\otimes \ell} \cdots U_0^{\otimes \ell}$ yields a global Pauli phase $i^k$ and an
   accumulated stacked Pauli error $Q$ with $\mathrm{rank}(Q) \leq 4t$
   (`stacked_faults_rank_le_four_mul`).

## Main declarations

- `Papers.arxiv_2411_09173.StackedPauliError`,
  `Papers.arxiv_2411_09173.StackedPauliError.toPauliNUnitary`,
  `Papers.arxiv_2411_09173.StackedPauliError.layerSymplectic`,
  `Papers.arxiv_2411_09173.StackedPauliError.layerPauli`,
  `Papers.arxiv_2411_09173.StackedPauliError.symplecticMatrix`,
  `Papers.arxiv_2411_09173.StackedPauliError.stackedRank`,
  `Papers.arxiv_2411_09173.StackedPauliError.stackedRank_eq_rank_symplecticMatrix`,
  `Papers.arxiv_2411_09173.StackedPauliError.card_closure_layerSymplectic`
- `Papers.arxiv_2411_09173.IsCliffordGate`,
  `Papers.arxiv_2411_09173.cliffordSymplecticAut`,
  `Papers.arxiv_2411_09173.conjRows`,
  `Papers.arxiv_2411_09173.stackedRank_conjRows`,
  `Papers.arxiv_2411_09173.stackedUnitary`,
  `Papers.arxiv_2411_09173.stackedUnitary_inv`,
  `Papers.arxiv_2411_09173.stackedUnitary_mul_pauli_mul_inv`
- `Papers.arxiv_2411_09173.IsSupportedOnCells`,
  `Papers.arxiv_2411_09173.stackedRank_le_two_mul_card_of_supported`,
  `Papers.arxiv_2411_09173.stackedCircuitUnitary`,
  `Papers.arxiv_2411_09173.faultyStackedCircuitUnitary`,
  `Papers.arxiv_2411_09173.stacked_faults_rank_le_four_mul`,
  `Papers.arxiv_2411_09173.exists_nontrivial_stacked_fault_witness`

## Source correspondence

- `main.tex` (`arXiv:2411.09173v1`):
  - `\label{sec:stacked_implementation}`: `StackedPauliError`, `StackedPauliError.toPauliNUnitary`,
    `StackedPauliError.layerSymplectic`, `StackedPauliError.layerPauli`,
    `StackedPauliError.symplecticMatrix`, `StackedPauliError.stackedRank`,
    `StackedPauliError.stackedRank_eq_rank_symplecticMatrix`,
    `StackedPauliError.card_closure_layerSymplectic`, `IsCliffordGate`,
    `cliffordSymplecticAut`, `conjRows`, `stackedRank_conjRows`, `stackedUnitary`,
    `stackedUnitary_inv`, `stackedUnitary_mul_pauli_mul_inv`, `IsSupportedOnCells`,
    `stackedRank_le_two_mul_card_of_supported`
  - `\label{lemma:w_stacked_faults_induce_rank_4w_change}`: `stackedCircuitUnitary`,
    `faultyStackedCircuitUnitary`, `stacked_faults_rank_le_four_mul`

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix MatrixGroups

namespace Papers.arxiv_2411_09173

section BoolZModBridge

/-- Convert an element of `ZMod 2` to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def zmodTwoToBool (b : ZMod 2) : Bool :=
  decide (b = 1)

/-- Convert a `Bool` to `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZModTwo (b : Bool) : ZMod 2 :=
  if b then 1 else 0

@[simp]
lemma zmodTwoToBool_zero : zmodTwoToBool 0 = false := rfl

@[simp]
lemma zmodTwoToBool_one : zmodTwoToBool 1 = true := rfl

@[simp]
lemma boolToZModTwo_false : boolToZModTwo false = 0 := rfl

@[simp]
lemma boolToZModTwo_true : boolToZModTwo true = 1 := rfl

@[simp]
lemma zmodTwoToBool_boolToZModTwo (b : Bool) : zmodTwoToBool (boolToZModTwo b) = b := by
  cases b <;> rfl

@[simp]
lemma boolToZModTwo_zmodTwoToBool (x : ZMod 2) : boolToZModTwo (zmodTwoToBool x) = x := by
  fin_cases x <;> rfl

lemma zmodTwoToBool_add (x y : ZMod 2) :
    zmodTwoToBool (x + y) = xor (zmodTwoToBool x) (zmodTwoToBool y) := by
  fin_cases x <;> fin_cases y <;> rfl

lemma boolToZModTwo_xor (a b : Bool) :
    boolToZModTwo (xor a b) = boolToZModTwo a + boolToZModTwo b := by
  cases a <;> cases b <;> rfl

end BoolZModBridge

section StackedPauliErrors

/-- An unphased $\ell \times n$ stacked Pauli error, represented by its binary $X$-component
matrix `x` and $Z$-component matrix `z` over $\mathbb{F}_2$, where $(x_{i,j}, z_{i,j})$
encodes $(0,0) \mapsto I$, $(1,0) \mapsto X$, $(0,1) \mapsto Z$, $(1,1) \mapsto Y$. -/
@[ext]
structure StackedPauliError (ℓ n : ℕ) where
  /-- Binary $X$-component matrix over $\mathbb{F}_2$. -/
  x : Matrix (Fin ℓ) (Fin n) (ZMod 2)
  /-- Binary $Z$-component matrix over $\mathbb{F}_2$. -/
  z : Matrix (Fin ℓ) (Fin n) (ZMod 2)

namespace StackedPauliError

variable {ℓ n : ℕ}

/-- The identity (zero) stacked Pauli error with zero $X$- and $Z$-component matrices. -/
instance : Zero (StackedPauliError ℓ n) := ⟨⟨0, 0⟩⟩

/-- Componentwise addition of stacked Pauli errors over $\mathbb{F}_2$ (Pauli multiplication
modulo global phase). -/
instance : Add (StackedPauliError ℓ n) := ⟨fun P Q ↦ ⟨P.x + Q.x, P.z + Q.z⟩⟩

/-- Componentwise negation of stacked Pauli errors over $\mathbb{F}_2$. -/
instance : Neg (StackedPauliError ℓ n) := ⟨fun P ↦ ⟨-P.x, -P.z⟩⟩

/-- Componentwise subtraction of stacked Pauli errors over $\mathbb{F}_2$. -/
instance : Sub (StackedPauliError ℓ n) := ⟨fun P Q ↦ ⟨P.x - Q.x, P.z - Q.z⟩⟩

/-- Additive commutative group structure on $\ell \times n$ stacked Pauli errors over
$\mathbb{F}_2$. -/
instance : AddCommGroup (StackedPauliError ℓ n) where
  add_assoc P Q R := by
    ext i j
    · exact add_assoc (P.x i j) (Q.x i j) (R.x i j)
    · exact add_assoc (P.z i j) (Q.z i j) (R.z i j)
  zero_add P := by
    ext i j
    · exact zero_add (P.x i j)
    · exact zero_add (P.z i j)
  add_zero P := by
    ext i j
    · exact add_zero (P.x i j)
    · exact add_zero (P.z i j)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg P Q := by
    ext i j
    · exact sub_eq_add_neg (P.x i j) (Q.x i j)
    · exact sub_eq_add_neg (P.z i j) (Q.z i j)
  neg_add_cancel P := by
    ext i j
    · exact neg_add_cancel (P.x i j)
    · exact neg_add_cancel (P.z i j)
  add_comm P Q := by
    ext i j
    · exact add_comm (P.x i j) (Q.x i j)
    · exact add_comm (P.z i j) (Q.z i j)

@[simp]
lemma zero_x : (0 : StackedPauliError ℓ n).x = 0 := rfl

@[simp]
lemma zero_z : (0 : StackedPauliError ℓ n).z = 0 := rfl

@[simp]
lemma add_x (P Q : StackedPauliError ℓ n) : (P + Q).x = P.x + Q.x := rfl

@[simp]
lemma add_z (P Q : StackedPauliError ℓ n) : (P + Q).z = P.z + Q.z := rfl

@[simp]
lemma neg_x (P : StackedPauliError ℓ n) : (-P).x = -P.x := rfl

@[simp]
lemma neg_z (P : StackedPauliError ℓ n) : (-P).z = -P.z := rfl

@[simp]
lemma sub_x (P Q : StackedPauliError ℓ n) : (P - Q).x = P.x - Q.x := rfl

@[simp]
lemma sub_z (P Q : StackedPauliError ℓ n) : (P - Q).z = P.z - Q.z := rfl

/-- Flattened $(\ell n)$-qubit $X$-bitstring induced by `P` via `finProdFinEquiv`. -/
def flatX (P : StackedPauliError ℓ n) (idx : Fin (ℓ * n)) : Bool :=
  zmodTwoToBool (P.x (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)

/-- Flattened $(\ell n)$-qubit $Z$-bitstring induced by `P` via `finProdFinEquiv`. -/
def flatZ (P : StackedPauliError ℓ n) (idx : Fin (ℓ * n)) : Bool :=
  zmodTwoToBool (P.z (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)

/-- Unphased $(\ell n)$-qubit Pauli unitary in $\mathrm{U}(2^{\ell n})$ corresponding to `P`. -/
noncomputable def toPauliNUnitary (P : StackedPauliError ℓ n) :
    Matrix.unitaryGroup (Fin (ℓ * n) → Bool) ℂ :=
  QuantumInformation.pauliNUnitary 0 P.flatX P.flatZ

lemma flatX_def (P : StackedPauliError ℓ n) (idx : Fin (ℓ * n)) :
    P.flatX idx =
      zmodTwoToBool (P.x (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) := rfl

lemma flatZ_def (P : StackedPauliError ℓ n) (idx : Fin (ℓ * n)) :
    P.flatZ idx =
      zmodTwoToBool (P.z (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) := rfl

lemma toPauliNUnitary_def (P : StackedPauliError ℓ n) :
    P.toPauliNUnitary = QuantumInformation.pauliNUnitary 0 P.flatX P.flatZ := rfl

/-- Every `P.toPauliNUnitary` belongs to `QuantumInformation.pauliQubitGroup (ℓ * n)`. -/
lemma toPauliNUnitary_mem_pauliQubitGroup (P : StackedPauliError ℓ n) :
    P.toPauliNUnitary ∈ QuantumInformation.pauliQubitGroup (ℓ * n) :=
  QuantumInformation.pauliNUnitary_mem_pauliQubitGroup _ _ _

@[simp]
lemma toPauliNUnitary_zero : (0 : StackedPauliError ℓ n).toPauliNUnitary = 1 := by
  rw [toPauliNUnitary]
  exact QuantumInformation.pauliNUnitary_zero_false_false

/-- Componentwise multiplication of two stacked Pauli unitaries agrees with
`(P + Q).toPauliNUnitary` up to a global Pauli phase $i^k \in \{\pm 1, \pm i\}$. -/
lemma toPauliNUnitary_mul (P Q : StackedPauliError ℓ n) :
    ∃ k : ZMod 4,
      P.toPauliNUnitary * Q.toPauliNUnitary =
        QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) *
          (P + Q).toPauliNUnitary := by
  refine ⟨∑ idx : Fin (ℓ * n),
    QuantumInformation.pauliMulPhase (P.flatX idx) (P.flatZ idx) (Q.flatX idx) (Q.flatZ idx), ?_⟩
  rw [toPauliNUnitary, toPauliNUnitary, toPauliNUnitary, QuantumInformation.pauliNUnitary_mul]
  symm
  rw [QuantumInformation.pauliNUnitary_mul]
  simp only [QuantumInformation.pauliMulPhase_false_false_left, Finset.sum_const_zero, add_zero,
    Bool.false_xor]
  congr 1
  · exact (zero_add _).symm
  · funext idx; simp [flatX, zmodTwoToBool_add]
  · funext idx; simp [flatZ, zmodTwoToBool_add]

/-- Symplectic row vector in $\mathbb{F}_2^n \times \mathbb{F}_2^n$ on layer `i : Fin ℓ`. -/
def layerSymplectic (P : StackedPauliError ℓ n) (i : Fin ℓ) : Fin n → ZMod 2 × ZMod 2 :=
  fun j ↦ (P.x i j, P.z i j)

/-- Unphased $n$-qubit Pauli operator in `QuantumInformation.pauliQubitGroup n` acting on
layer `i : Fin ℓ`. -/
noncomputable def layerPauli (P : StackedPauliError ℓ n) (i : Fin ℓ) :
    QuantumInformation.pauliQubitGroup n :=
  ⟨QuantumInformation.pauliNUnitary 0
      (fun j ↦ zmodTwoToBool (P.x i j)) (fun j ↦ zmodTwoToBool (P.z i j)),
    QuantumInformation.pauliNUnitary_mem_pauliQubitGroup _ _ _⟩

/-- Symplectic $\ell \times 2n$ binary matrix whose `i`-th row concatenates `P.x i` and
`P.z i`. -/
def symplecticMatrix (P : StackedPauliError ℓ n) : Matrix (Fin ℓ) (Fin n ⊕ Fin n) (ZMod 2) :=
  Matrix.of fun i jk ↦ Sum.elim (P.x i) (P.z i) jk

/-- Rank of a stacked Pauli error `P`, defined as the $\mathbb{F}_2$-dimension of the subspace
spanned by its layer symplectic rows `P.layerSymplectic i` ($i = 0, \dots, \ell - 1$). -/
noncomputable def stackedRank (P : StackedPauliError ℓ n) : ℕ :=
  Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range P.layerSymplectic))

lemma stackedRank_def (P : StackedPauliError ℓ n) :
    P.stackedRank =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range P.layerSymplectic)) :=
  rfl

private def symplecticRowEquiv (n : ℕ) :
    (Fin n → ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (Fin n ⊕ Fin n → ZMod 2) where
  toFun v := Sum.elim (fun j ↦ (v j).1) (fun j ↦ (v j).2)
  invFun w j := (w (Sum.inl j), w (Sum.inr j))
  left_inv v := by ext j <;> rfl
  right_inv w := by ext jk; rcases jk with j | j <;> rfl
  map_add' u v := by ext jk; rcases jk with j | j <;> rfl
  map_smul' c v := by ext jk; rcases jk with j | j <;> rfl

/-- `P.stackedRank` coincides with the matrix rank of `P.symplecticMatrix`. -/
theorem stackedRank_eq_rank_symplecticMatrix (P : StackedPauliError ℓ n) :
    P.stackedRank = P.symplecticMatrix.rank := by
  rw [stackedRank, Matrix.rank_eq_finrank_span_row]
  have hmap :
      Submodule.map (symplecticRowEquiv n).toLinearMap
        (Submodule.span (ZMod 2) (Set.range P.layerSymplectic)) =
      Submodule.span (ZMod 2) (Set.range P.symplecticMatrix.row) := by
    rw [LinearMap.map_span, ← Set.range_comp]
    congr 1
  rw [← hmap, LinearEquiv.finrank_map_eq]

/-- Group-rank characterization (`main.tex:293`): the additive subgroup generated by the layer
operators `P.layerSymplectic i` ($i = 0, \dots, \ell - 1$) in the projective Pauli group
$(\mathbb{F}_2 \times \mathbb{F}_2)^n$ has cardinality $2^{\mathrm{stackedRank}(P)}$. -/
theorem card_closure_layerSymplectic (P : StackedPauliError ℓ n) :
    Nat.card ↥(AddSubgroup.closure (Set.range P.layerSymplectic)) = 2 ^ P.stackedRank := by
  let S := Submodule.span (ZMod 2) (Set.range P.layerSymplectic)
  have heq : AddSubgroup.closure (Set.range P.layerSymplectic) = S.toAddSubgroup := by
    apply le_antisymm
    · exact (AddSubgroup.closure_le _).mpr Submodule.subset_span
    · let W : Submodule (ZMod 2) (Fin n → ZMod 2 × ZMod 2) :=
        { carrier := AddSubgroup.closure (Set.range P.layerSymplectic)
          zero_mem' := (AddSubgroup.closure _).zero_mem
          add_mem' := (AddSubgroup.closure _).add_mem
          smul_mem' := fun c v hv ↦ by
            match c with
            | ⟨0, _⟩ =>
              change (0 : ZMod 2) • v ∈ _
              rw [zero_smul]
              exact (AddSubgroup.closure _).zero_mem
            | ⟨1, _⟩ =>
              change (1 : ZMod 2) • v ∈ _
              rw [one_smul]
              exact hv
            | ⟨m + 2, hc⟩ => exact (Nat.not_lt_of_le (Nat.le_add_left 2 m) hc).elim }
      intro x hx
      exact (Submodule.span_le (p := W)).mpr AddSubgroup.subset_closure hx
  rw [heq]
  change Nat.card ↥S = 2 ^ Module.finrank (ZMod 2) S
  let b := Module.finBasis (ZMod 2) ↥S
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

@[simp]
theorem stackedRank_zero : (0 : StackedPauliError ℓ n).stackedRank = 0 := by
  rw [stackedRank_eq_rank_symplecticMatrix]
  have hz : (0 : StackedPauliError ℓ n).symplecticMatrix = 0 := by
    ext i jk; rcases jk with j | j <;> rfl
  rw [hz, Matrix.rank_zero]

private lemma matrix_rank_add_le {R : Type*} [Field R] {m k : Type*} [Fintype k]
    (A B : Matrix m k R) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  have hle : LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)
  exact (Submodule.finrank_mono hle).trans
    ((Nat.le_add_right _ _).trans (Submodule.finrank_sup_add_finrank_inf_eq _ _).le)

/-- Subadditivity of `stackedRank` under componentwise Pauli multiplication `P + Q`. -/
theorem stackedRank_add_le (P Q : StackedPauliError ℓ n) :
    (P + Q).stackedRank ≤ P.stackedRank + Q.stackedRank := by
  rw [stackedRank_eq_rank_symplecticMatrix, stackedRank_eq_rank_symplecticMatrix,
    stackedRank_eq_rank_symplecticMatrix]
  have hsum : (P + Q).symplecticMatrix = P.symplecticMatrix + Q.symplecticMatrix := by
    ext i jk; rcases jk with j | j <;> rfl
  rw [hsum]
  exact matrix_rank_add_le _ _

end StackedPauliError

end StackedPauliErrors

section CliffordAndStackedGates

/-- An $n$-qubit unitary $U \in \mathrm{U}(2^n)$ is a *Clifford gate* if conjugation by $U$
preserves `QuantumInformation.pauliQubitGroup n`. -/
def IsCliffordGate {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Prop :=
  ∀ g ∈ QuantumInformation.pauliQubitGroup n, U * g * U⁻¹ ∈ QuantumInformation.pauliQubitGroup n

/-- The inverse of a Clifford gate is again a Clifford gate. -/
theorem isCliffordGate_inv {n : ℕ} {U : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hU : IsCliffordGate U) : IsCliffordGate U⁻¹ := by
  have hfin : Finite ↥(QuantumInformation.pauliQubitGroup n) :=
    Nat.finite_of_card_ne_zero (by rw [QuantumInformation.natCard_pauliQubitGroup]; positivity)
  let f : ↥(QuantumInformation.pauliQubitGroup n) → ↥(QuantumInformation.pauliQubitGroup n) :=
    fun g ↦ ⟨U * g.1 * U⁻¹, hU g.1 g.2⟩
  have hinj : Function.Injective f := by
    intro g₁ g₂ h
    have hval : U * g₁.1 * U⁻¹ = U * g₂.1 * U⁻¹ := congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel (mul_right_cancel hval))
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
  intro h hh
  obtain ⟨g, hg⟩ := hsurj ⟨h, hh⟩
  have hval : U * g.1 * U⁻¹ = h := congrArg Subtype.val hg
  have hconj : U⁻¹ * h * (U⁻¹)⁻¹ = g.1 := by
    rw [inv_inv, ← hval]
    group
  rw [hconj]
  exact g.2

/-- Symplectic vector in $(\mathbb{F}_2 \times \mathbb{F}_2)^n$ extracted from an element of
`QuantumInformation.pauliQubitGroup n` by forgetting global phase. -/
noncomputable def pauliSymplectic {n : ℕ}
    (g : ↥(QuantumInformation.pauliQubitGroup n)) : Fin n → ZMod 2 × ZMod 2 :=
  let p := (QuantumInformation.equivPauliQubitGroup n).symm g
  fun j ↦ (boolToZModTwo (p.2.1 j), boolToZModTwo (p.2.2 j))

private lemma pauliSymplectic_pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliSymplectic ⟨QuantumInformation.pauliNUnitary k x z,
      QuantumInformation.pauliNUnitary_mem_pauliQubitGroup k x z⟩ =
      fun j ↦ (boolToZModTwo (x j), boolToZModTwo (z j)) := by
  simp [pauliSymplectic]

private lemma pauliSymplectic_mul {n : ℕ}
    (g₁ g₂ : ↥(QuantumInformation.pauliQubitGroup n)) :
    pauliSymplectic (g₁ * g₂) = pauliSymplectic g₁ + pauliSymplectic g₂ := by
  obtain ⟨k₁, x₁, z₁, hg₁⟩ := QuantumInformation.mem_pauliQubitGroup_iff.mp g₁.2
  obtain ⟨k₂, x₂, z₂, hg₂⟩ := QuantumInformation.mem_pauliQubitGroup_iff.mp g₂.2
  have hg₁' : g₁ = ⟨QuantumInformation.pauliNUnitary k₁ x₁ z₁,
      QuantumInformation.pauliNUnitary_mem_pauliQubitGroup k₁ x₁ z₁⟩ := Subtype.ext hg₁
  have hg₂' : g₂ = ⟨QuantumInformation.pauliNUnitary k₂ x₂ z₂,
      QuantumInformation.pauliNUnitary_mem_pauliQubitGroup k₂ x₂ z₂⟩ := Subtype.ext hg₂
  subst hg₁' hg₂'
  have hmul :
      (⟨QuantumInformation.pauliNUnitary k₁ x₁ z₁,
        QuantumInformation.pauliNUnitary_mem_pauliQubitGroup k₁ x₁ z₁⟩ *
       ⟨QuantumInformation.pauliNUnitary k₂ x₂ z₂,
        QuantumInformation.pauliNUnitary_mem_pauliQubitGroup k₂ x₂ z₂⟩ :
        ↥(QuantumInformation.pauliQubitGroup n)) =
      ⟨QuantumInformation.pauliNUnitary
        (k₁ + k₂ + ∑ i : Fin n, QuantumInformation.pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i))
        (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)),
        QuantumInformation.pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ :=
    Subtype.ext (QuantumInformation.pauliNUnitary_mul k₁ k₂ x₁ z₁ x₂ z₂)
  rw [hmul, pauliSymplectic_pauliNUnitary, pauliSymplectic_pauliNUnitary,
    pauliSymplectic_pauliNUnitary]
  ext j <;> simp [boolToZModTwo_xor]

/-- Unphased $n$-qubit Pauli unitary in $\mathrm{U}(2^n)$ associated to a symplectic vector
`v : Fin n → ZMod 2 × ZMod 2`. -/
noncomputable def symplecticToUnitary {n : ℕ} (v : Fin n → ZMod 2 × ZMod 2) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  QuantumInformation.pauliNUnitary 0
    (fun j ↦ zmodTwoToBool (v j).1) (fun j ↦ zmodTwoToBool (v j).2)

private lemma phaseUnitary_comm {n : ℕ} (k : ZMod 4)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) * U =
      U * QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) := by
  apply Subtype.ext
  ext a b
  simp only [Submonoid.coe_mul, QuantumInformation.coe_pauliNUnitary, Matrix.mul_apply,
    QuantumInformation.pauliNMat_def, QuantumInformation.pauliBitMat_false_false]
  have hdiag : ∀ c d : Fin n → Bool,
      (∏ i : Fin n, (1 : Matrix (Fin 2) (Fin 2) ℂ)
        (finTwoEquiv.symm (c i)) (finTwoEquiv.symm (d i))) =
      if c = d then 1 else 0 := by
    intro c d
    by_cases hcd : c = d
    · subst hcd; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hcd
      simp only [hcd, ↓reduceIte]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      exact Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hi)
  simp_rw [hdiag]
  simp [mul_comm]

/-- Action of conjugation by a Clifford gate `U` on symplectic vectors in
$(\mathbb{F}_2 \times \mathbb{F}_2)^n$. -/
noncomputable def cliffordSymplecticFun {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : IsCliffordGate U)
    (v : Fin n → ZMod 2 × ZMod 2) : Fin n → ZMod 2 × ZMod 2 :=
  pauliSymplectic ⟨U * symplecticToUnitary v * U⁻¹,
    hU _ (QuantumInformation.pauliNUnitary_mem_pauliQubitGroup _ _ _)⟩

private lemma cliffordSymplecticFun_pauliNUnitary {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : IsCliffordGate U)
    (k : ZMod 4) (x z : Fin n → Bool) :
    pauliSymplectic ⟨U * QuantumInformation.pauliNUnitary k x z * U⁻¹,
      hU _ (QuantumInformation.pauliNUnitary_mem_pauliQubitGroup k x z)⟩ =
      cliffordSymplecticFun hU (fun j ↦ (boolToZModTwo (x j), boolToZModTwo (z j))) := by
  have hsplit : QuantumInformation.pauliNUnitary k x z =
      QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) *
        symplecticToUnitary (fun j ↦ (boolToZModTwo (x j), boolToZModTwo (z j))) := by
    simp [symplecticToUnitary, QuantumInformation.pauliNUnitary_mul]
  have hconj :
      (⟨U * QuantumInformation.pauliNUnitary k x z * U⁻¹,
        hU _ (QuantumInformation.pauliNUnitary_mem_pauliQubitGroup k x z)⟩ :
        ↥(QuantumInformation.pauliQubitGroup n)) =
      ⟨QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false),
        QuantumInformation.pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ *
      ⟨U * symplecticToUnitary (fun j ↦ (boolToZModTwo (x j), boolToZModTwo (z j))) * U⁻¹,
        hU _ (QuantumInformation.pauliNUnitary_mem_pauliQubitGroup _ _ _)⟩ := by
    apply Subtype.ext
    dsimp only
    rw [hsplit, ← mul_assoc U, ← phaseUnitary_comm k U, Submonoid.coe_mul]
    dsimp only
    group
  rw [hconj, pauliSymplectic_mul, pauliSymplectic_pauliNUnitary]
  ext j <;> simp [cliffordSymplecticFun]

lemma cliffordSymplecticFun_add {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : IsCliffordGate U)
    (v w : Fin n → ZMod 2 × ZMod 2) :
    cliffordSymplecticFun hU (v + w) =
      cliffordSymplecticFun hU v + cliffordSymplecticFun hU w := by
  have hprod_val :
      ((⟨U * symplecticToUnitary v * U⁻¹,
        hU _ (QuantumInformation.pauliNUnitary_mem_pauliQubitGroup _ _ _)⟩ *
       ⟨U * symplecticToUnitary w * U⁻¹,
        hU _ (QuantumInformation.pauliNUnitary_mem_pauliQubitGroup _ _ _)⟩ :
        ↥(QuantumInformation.pauliQubitGroup n)) :
        Matrix.unitaryGroup (Fin n → Bool) ℂ) =
      U * (symplecticToUnitary v * symplecticToUnitary w) * U⁻¹ := by
    change (U * symplecticToUnitary v * U⁻¹) * (U * symplecticToUnitary w * U⁻¹) = _
    rw [← zpow_neg_one]
    group
  have hprod :
      (⟨U * symplecticToUnitary v * U⁻¹,
        hU _ (QuantumInformation.pauliNUnitary_mem_pauliQubitGroup _ _ _)⟩ *
       ⟨U * symplecticToUnitary w * U⁻¹,
        hU _ (QuantumInformation.pauliNUnitary_mem_pauliQubitGroup _ _ _)⟩ :
        ↥(QuantumInformation.pauliQubitGroup n)) =
      ⟨U * (symplecticToUnitary v * symplecticToUnitary w) * U⁻¹,
        hU _ ((QuantumInformation.pauliQubitGroup n).mul_mem
          (QuantumInformation.pauliNUnitary_mem_pauliQubitGroup _ _ _)
          (QuantumInformation.pauliNUnitary_mem_pauliQubitGroup _ _ _))⟩ :=
    Subtype.ext hprod_val
  have hmul_symp :
      symplecticToUnitary v * symplecticToUnitary w =
        QuantumInformation.pauliNUnitary
          (∑ j : Fin n, QuantumInformation.pauliMulPhase
            (zmodTwoToBool (v j).1) (zmodTwoToBool (v j).2)
            (zmodTwoToBool (w j).1) (zmodTwoToBool (w j).2))
          (fun j ↦ zmodTwoToBool ((v + w) j).1)
          (fun j ↦ zmodTwoToBool ((v + w) j).2) := by
    simp only [symplecticToUnitary, QuantumInformation.pauliNUnitary_mul, zero_add]
    congr 1 <;> funext j <;> simp [zmodTwoToBool_add]
  have hsym := congrArg pauliSymplectic hprod
  rw [pauliSymplectic_mul] at hsym
  have harg :
      (⟨U * (symplecticToUnitary v * symplecticToUnitary w) * U⁻¹,
        hU _ ((QuantumInformation.pauliQubitGroup n).mul_mem
          (QuantumInformation.pauliNUnitary_mem_pauliQubitGroup _ _ _)
          (QuantumInformation.pauliNUnitary_mem_pauliQubitGroup _ _ _))⟩ :
        ↥(QuantumInformation.pauliQubitGroup n)) =
      ⟨U * QuantumInformation.pauliNUnitary
        (∑ j : Fin n, QuantumInformation.pauliMulPhase
          (zmodTwoToBool (v j).1) (zmodTwoToBool (v j).2)
          (zmodTwoToBool (w j).1) (zmodTwoToBool (w j).2))
        (fun j ↦ zmodTwoToBool ((v + w) j).1)
        (fun j ↦ zmodTwoToBool ((v + w) j).2) * U⁻¹,
        hU _ (QuantumInformation.pauliNUnitary_mem_pauliQubitGroup _ _ _)⟩ := by
    apply Subtype.ext
    dsimp only
    rw [hmul_symp]
  have hleft : cliffordSymplecticFun hU (v + w) =
      pauliSymplectic ⟨U * QuantumInformation.pauliNUnitary
        (∑ j : Fin n, QuantumInformation.pauliMulPhase
          (zmodTwoToBool (v j).1) (zmodTwoToBool (v j).2)
          (zmodTwoToBool (w j).1) (zmodTwoToBool (w j).2))
        (fun j ↦ zmodTwoToBool ((v + w) j).1)
        (fun j ↦ zmodTwoToBool ((v + w) j).2) * U⁻¹,
        hU _ (QuantumInformation.pauliNUnitary_mem_pauliQubitGroup _ _ _)⟩ := by
    rw [cliffordSymplecticFun_pauliNUnitary]
    congr 1
    ext j <;> simp
  exact (hleft.trans (congrArg pauliSymplectic harg.symm)).trans hsym.symm

lemma cliffordSymplecticFun_inv_apply {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : IsCliffordGate U)
    (v : Fin n → ZMod 2 × ZMod 2) :
    cliffordSymplecticFun (isCliffordGate_inv hU) (cliffordSymplecticFun hU v) = v := by
  let g : ↥(QuantumInformation.pauliQubitGroup n) :=
    ⟨U * symplecticToUnitary v * U⁻¹,
      hU _ (QuantumInformation.pauliNUnitary_mem_pauliQubitGroup _ _ _)⟩
  obtain ⟨k, x, z, hg⟩ := QuantumInformation.mem_pauliQubitGroup_iff.mp g.2
  have hg_sub : g = ⟨QuantumInformation.pauliNUnitary k x z,
      QuantumInformation.pauliNUnitary_mem_pauliQubitGroup k x z⟩ := Subtype.ext hg
  have hv_symp : cliffordSymplecticFun hU v =
      fun j ↦ (boolToZModTwo (x j), boolToZModTwo (z j)) := by
    change pauliSymplectic g = _
    rw [hg_sub, pauliSymplectic_pauliNUnitary]
  rw [hv_symp, ← cliffordSymplecticFun_pauliNUnitary (isCliffordGate_inv hU) k x z]
  have hback :
      (⟨U⁻¹ * QuantumInformation.pauliNUnitary k x z * (U⁻¹)⁻¹,
        isCliffordGate_inv hU _ (QuantumInformation.pauliNUnitary_mem_pauliQubitGroup k x z)⟩ :
        ↥(QuantumInformation.pauliQubitGroup n)) =
      ⟨symplecticToUnitary v,
        QuantumInformation.pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ := by
    apply Subtype.ext
    dsimp only [g] at hg
    dsimp only
    rw [← hg, inv_inv]
    group
  rw [hback]
  simp [symplecticToUnitary, pauliSymplectic_pauliNUnitary]

/-- The $\mathbb{F}_2$-linear symplectic automorphism of $(\mathbb{F}_2 \times \mathbb{F}_2)^n$
induced by conjugation by an $n$-qubit Clifford gate `U`. -/
noncomputable def cliffordSymplecticAut {n : ℕ} {U : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hU : IsCliffordGate U) :
    (Fin n → ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2 × ZMod 2) where
  toFun := cliffordSymplecticFun hU
  map_add' := cliffordSymplecticFun_add hU
  map_smul' c v := by
    match c with
    | ⟨0, _⟩ =>
      have h0 : cliffordSymplecticFun hU 0 + cliffordSymplecticFun hU 0 =
          cliffordSymplecticFun hU 0 := by
        rw [← cliffordSymplecticFun_add hU, add_zero]
      have hzero : cliffordSymplecticFun hU 0 = 0 := by
        calc
          cliffordSymplecticFun hU 0 =
              (cliffordSymplecticFun hU 0 + cliffordSymplecticFun hU 0) -
                cliffordSymplecticFun hU 0 := by abel
          _ = cliffordSymplecticFun hU 0 - cliffordSymplecticFun hU 0 := by rw [h0]
          _ = 0 := sub_self _
      change cliffordSymplecticFun hU ((0 : ZMod 2) • v) =
        (0 : ZMod 2) • cliffordSymplecticFun hU v
      rw [zero_smul, zero_smul]
      exact hzero
    | ⟨1, _⟩ =>
      change cliffordSymplecticFun hU ((1 : ZMod 2) • v) =
        (1 : ZMod 2) • cliffordSymplecticFun hU v
      rw [one_smul, one_smul]
    | ⟨m + 2, hc⟩ =>
      exfalso
      exact Nat.not_lt_of_le (Nat.le_add_left 2 m) hc
  invFun := cliffordSymplecticFun (isCliffordGate_inv hU)
  left_inv := cliffordSymplecticFun_inv_apply hU
  right_inv v := by
    have h := cliffordSymplecticFun_inv_apply (isCliffordGate_inv hU) v
    have hcongr : ∀ {U₁ U₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ}
        (h1 : IsCliffordGate U₁) (h2 : IsCliffordGate U₂), U₁ = U₂ →
        cliffordSymplecticFun h1 (cliffordSymplecticFun (isCliffordGate_inv hU) v) =
          cliffordSymplecticFun h2 (cliffordSymplecticFun (isCliffordGate_inv hU) v) := by
      rintro U₁ U₂ h1 h2 rfl; rfl
    exact (hcongr hU (isCliffordGate_inv (isCliffordGate_inv hU)) (inv_inv U).symm).trans h

/-- Layer-wise conjugation of a stacked Pauli error `P` by an $n$-qubit Clifford gate `U`. -/
noncomputable def conjRows {ℓ n : ℕ} {U : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hU : IsCliffordGate U) (P : StackedPauliError ℓ n) : StackedPauliError ℓ n where
  x := Matrix.of fun i j ↦ (cliffordSymplecticAut hU (P.layerSymplectic i) j).1
  z := Matrix.of fun i j ↦ (cliffordSymplecticAut hU (P.layerSymplectic i) j).2

@[simp]
lemma conjRows_layerSymplectic {ℓ n : ℕ} {U : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hU : IsCliffordGate U) (P : StackedPauliError ℓ n) (i : Fin ℓ) :
    (conjRows hU P).layerSymplectic i = cliffordSymplecticAut hU (P.layerSymplectic i) :=
  rfl

/-- Conjugating every row of a stacked Pauli error by a Clifford gate preserves `stackedRank`. -/
theorem stackedRank_conjRows {ℓ n : ℕ} {U : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hU : IsCliffordGate U) (P : StackedPauliError ℓ n) :
    (conjRows hU P).stackedRank = P.stackedRank := by
  rw [StackedPauliError.stackedRank, StackedPauliError.stackedRank]
  have hmap :
      Submodule.map (cliffordSymplecticAut hU).toLinearMap
        (Submodule.span (ZMod 2) (Set.range P.layerSymplectic)) =
      Submodule.span (ZMod 2) (Set.range (conjRows hU P).layerSymplectic) := by
    rw [LinearMap.map_span, ← Set.range_comp]
    rfl
  rw [← hmap, LinearEquiv.finrank_map_eq]

/-! ### $\ell$-fold tensor-product unitary $U^{\otimes \ell}$ across layers -/

/-- Canonical equivalence splitting an $(\ell n)$-qubit computational basis bitstring into $\ell$
layer bitstrings of length $n$. -/
def layerBitsEquiv (ℓ n : ℕ) : (Fin (ℓ * n) → Bool) ≃ (Fin ℓ → Fin n → Bool) where
  toFun a i j := a (finProdFinEquiv (i, j))
  invFun f idx := f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  left_inv a := by
    ext idx
    exact congrArg a (finProdFinEquiv.apply_symm_apply idx)
  right_inv f := by
    ext i j
    simp

/-- Tensor-product matrix $\bigotimes_{i=0}^{\ell-1} M_i$ on computational basis bitstrings
`Fin (ℓ * n) → Bool`. -/
noncomputable def layerStackMat {ℓ n : ℕ}
    (M : Fin ℓ → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin (ℓ * n) → Bool) (Fin (ℓ * n) → Bool) ℂ :=
  Matrix.of fun a b ↦ ∏ i : Fin ℓ, M i (layerBitsEquiv ℓ n a i) (layerBitsEquiv ℓ n b i)

private lemma layerStackMat_one (ℓ n : ℕ) :
    layerStackMat (fun _ : Fin ℓ ↦ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) = 1 := by
  ext a b
  simp only [layerStackMat, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab; simp
  · rw [Matrix.one_apply_ne hab]
    have hne : layerBitsEquiv ℓ n a ≠ layerBitsEquiv ℓ n b :=
      (layerBitsEquiv ℓ n).injective.ne hab
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    exact Matrix.one_apply_ne hi

private lemma layerStackMat_mul {ℓ n : ℕ}
    (M₁ M₂ : Fin ℓ → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    layerStackMat M₁ * layerStackMat M₂ = layerStackMat (fun i ↦ M₁ i * M₂ i) := by
  classical
  ext a c
  simp only [Matrix.mul_apply, layerStackMat, Matrix.of_apply]
  rw [Fintype.sum_equiv (layerBitsEquiv ℓ n)
    (fun b ↦ (∏ i : Fin ℓ, M₁ i (layerBitsEquiv ℓ n a i) (layerBitsEquiv ℓ n b i)) *
      (∏ i : Fin ℓ, M₂ i (layerBitsEquiv ℓ n b i) (layerBitsEquiv ℓ n c i)))
    (fun f ↦ ∏ i : Fin ℓ, M₁ i (layerBitsEquiv ℓ n a i) (f i) *
      M₂ i (f i) (layerBitsEquiv ℓ n c i))
    (fun b ↦ by rw [← Finset.prod_mul_distrib])]
  rw [← Fintype.prod_sum (fun (i : Fin ℓ) (j : Fin n → Bool) ↦
    M₁ i (layerBitsEquiv ℓ n a i) j * M₂ i j (layerBitsEquiv ℓ n c i))]

private lemma layerStackMat_conjTranspose {ℓ n : ℕ}
    (M : Fin ℓ → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (layerStackMat M)ᴴ = layerStackMat (fun i ↦ (M i)ᴴ) := by
  ext a b
  simp only [Matrix.conjTranspose_apply, layerStackMat, Matrix.of_apply, star_prod]

private lemma layerStackMat_smul {ℓ n : ℕ} (c : Fin ℓ → ℂ)
    (M : Fin ℓ → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    layerStackMat (fun i ↦ c i • M i) = (∏ i : Fin ℓ, c i) • layerStackMat M := by
  ext a b
  simp [layerStackMat, Finset.prod_mul_distrib]

private lemma pauliToLayerStackMat {ℓ n : ℕ} (P : StackedPauliError ℓ n) :
    (P.toPauliNUnitary : Matrix (Fin (ℓ * n) → Bool) (Fin (ℓ * n) → Bool) ℂ) =
      layerStackMat (fun i ↦ (P.layerPauli i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  ext a b
  simp only [StackedPauliError.toPauliNUnitary, QuantumInformation.coe_pauliNUnitary,
    QuantumInformation.pauliNMat_def, QuantumInformation.pauliPhase_zero, one_mul,
    layerStackMat, Matrix.of_apply, StackedPauliError.layerPauli, layerBitsEquiv,
    Equiv.coe_fn_mk]
  rw [Fintype.prod_equiv finProdFinEquiv.symm
    (fun idx ↦ QuantumInformation.pauliBitMat (P.flatX idx) (P.flatZ idx)
      (finTwoEquiv.symm (a idx)) (finTwoEquiv.symm (b idx)))
    (fun p : Fin ℓ × Fin n ↦ QuantumInformation.pauliBitMat
      (zmodTwoToBool (P.x p.1 p.2)) (zmodTwoToBool (P.z p.1 p.2))
      (finTwoEquiv.symm (a (finProdFinEquiv p))) (finTwoEquiv.symm (b (finProdFinEquiv p))))
    (fun idx ↦ by
      have hidx : finProdFinEquiv (finProdFinEquiv.symm idx) = idx :=
        finProdFinEquiv.apply_symm_apply idx
      simp only [StackedPauliError.flatX, StackedPauliError.flatZ]
      congr 1
      · exact congrArg finTwoEquiv.symm (congrArg a hidx.symm)
      · exact congrArg finTwoEquiv.symm (congrArg b hidx.symm))]
  rw [Fintype.prod_prod_type]

/-- Stacked unitary $U^{\otimes \ell} \in \mathrm{U}(2^{\ell n})$ applying an $n$-qubit unitary
`U` simultaneously to each of the $\ell$ layers. -/
noncomputable def stackedUnitary (ℓ : ℕ) {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    Matrix.unitaryGroup (Fin (ℓ * n) → Bool) ℂ :=
  ⟨layerStackMat (fun _ : Fin ℓ ↦ (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, layerStackMat_conjTranspose,
      layerStackMat_mul]
    have hu : (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp U.2
    simp [hu, layerStackMat_one]⟩

@[simp]
lemma coe_stackedUnitary (ℓ : ℕ) {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    (stackedUnitary ℓ U : Matrix (Fin (ℓ * n) → Bool) (Fin (ℓ * n) → Bool) ℂ) =
      layerStackMat (fun _ : Fin ℓ ↦ (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) :=
  rfl

/-- Inverse of an $\ell$-layer stacked unitary $U^{\otimes \ell}$ equals $(U^{-1})^{\otimes \ell}$.
-/
@[simp]
theorem stackedUnitary_inv (ℓ : ℕ) {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    (stackedUnitary ℓ U)⁻¹ = stackedUnitary ℓ U⁻¹ := by
  apply inv_eq_of_mul_eq_one_left
  apply Subtype.ext
  have hU : (U⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ).1 * U.1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel U)
  rw [Submonoid.coe_mul, coe_stackedUnitary, coe_stackedUnitary, layerStackMat_mul]
  simp only [hU, layerStackMat_one]
  rfl

/-- Conjugation identity $U^{\otimes \ell} P (U^{\otimes \ell})^\dagger = i^k P'$ relating
conjugation of a stacked Pauli error `P` by $U^{\otimes \ell}$ to row-wise Clifford conjugation
`conjRows hU P` up to a global Pauli phase $i^k \in \{\pm 1, \pm i\}$. -/
theorem stackedUnitary_mul_pauli_mul_inv {ℓ n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : IsCliffordGate U)
    (P : StackedPauliError ℓ n) :
    ∃ k : ZMod 4,
      stackedUnitary ℓ U * P.toPauliNUnitary * (stackedUnitary ℓ U)⁻¹ =
        QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) *
          (conjRows hU P).toPauliNUnitary := by
  have hlayer : ∀ i : Fin ℓ, ∃ ki : ZMod 4,
      (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (P.layerPauli i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      QuantumInformation.pauliPhase ki •
        ((conjRows hU P).layerPauli i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    intro i
    let gi : ↥(QuantumInformation.pauliQubitGroup n) :=
      ⟨U * (P.layerPauli i).1 * U⁻¹, hU _ (P.layerPauli i).2⟩
    obtain ⟨ki, xi, zi, hgi⟩ := QuantumInformation.mem_pauliQubitGroup_iff.mp gi.2
    have hgi_sub : gi = ⟨QuantumInformation.pauliNUnitary ki xi zi,
        QuantumInformation.pauliNUnitary_mem_pauliQubitGroup ki xi zi⟩ := Subtype.ext hgi
    have hsym : (conjRows hU P).layerSymplectic i =
        fun j ↦ (boolToZModTwo (xi j), boolToZModTwo (zi j)) := by
      rw [conjRows_layerSymplectic]
      change pauliSymplectic gi = _
      rw [hgi_sub, pauliSymplectic_pauliNUnitary]
    have hpauli_eq : ((conjRows hU P).layerPauli i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        QuantumInformation.pauliNMat 0 xi zi := by
      simp only [StackedPauliError.layerPauli, QuantumInformation.coe_pauliNUnitary]
      congr 1 <;> funext j
      · have h1 := congrArg Prod.fst (congrFun hsym j)
        exact (congrArg zmodTwoToBool h1).trans (zmodTwoToBool_boolToZModTwo (xi j))
      · have h2 := congrArg Prod.snd (congrFun hsym j)
        exact (congrArg zmodTwoToBool h2).trans (zmodTwoToBool_boolToZModTwo (zi j))
    refine ⟨ki, ?_⟩
    have hval := congrArg Subtype.val hgi
    dsimp only [gi] at hval
    have hinv : ((U⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ := by
      rw [← Matrix.star_eq_conjTranspose]
      rfl
    rw [Submonoid.coe_mul, Submonoid.coe_mul, hinv,
      QuantumInformation.coe_pauliNUnitary] at hval
    rw [hval, hpauli_eq]
    ext a b
    simp [QuantumInformation.pauliNMat_def]
  choose k_vec hk_vec using hlayer
  refine ⟨∑ i : Fin ℓ, k_vec i, ?_⟩
  apply Subtype.ext
  have hinv_stack : (((stackedUnitary ℓ U)⁻¹ : Matrix.unitaryGroup (Fin (ℓ * n) → Bool) ℂ) :
      Matrix (Fin (ℓ * n) → Bool) (Fin (ℓ * n) → Bool) ℂ) =
      (stackedUnitary ℓ U : Matrix (Fin (ℓ * n) → Bool) (Fin (ℓ * n) → Bool) ℂ)ᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    rfl
  have hphase_mat :
      (QuantumInformation.pauliNUnitary (n := ℓ * n) (∑ i : Fin ℓ, k_vec i)
          (fun _ ↦ false) (fun _ ↦ false) :
        Matrix (Fin (ℓ * n) → Bool) (Fin (ℓ * n) → Bool) ℂ) =
      QuantumInformation.pauliPhase (∑ i : Fin ℓ, k_vec i) • 1 := by
    ext a b
    simp only [QuantumInformation.coe_pauliNUnitary, QuantumInformation.pauliNMat_def,
      QuantumInformation.pauliBitMat_false_false, Matrix.smul_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      simp
    · obtain ⟨idx, hidx⟩ := Function.ne_iff.mp hab
      have h1 : (1 : Matrix (Fin (ℓ * n) → Bool) (Fin (ℓ * n) → Bool) ℂ) a b = 0 :=
        Matrix.one_apply_ne hab
      have h2 : (1 : Matrix (Fin 2) (Fin 2) ℂ)
          (finTwoEquiv.symm (a idx)) (finTwoEquiv.symm (b idx)) = 0 :=
        Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hidx)
      rw [h1, Finset.prod_eq_zero (Finset.mem_univ idx) h2, mul_zero]
  rw [Submonoid.coe_mul, Submonoid.coe_mul, hinv_stack, coe_stackedUnitary,
    pauliToLayerStackMat P, layerStackMat_conjTranspose, layerStackMat_mul, layerStackMat_mul]
  simp_rw [hk_vec]
  rw [layerStackMat_smul, QuantumInformation.prod_pauliPhase,
    ← pauliToLayerStackMat (conjRows hU P),
    Submonoid.coe_mul, hphase_mat, smul_mul_assoc, one_mul]

end CliffordAndStackedGates

section CellSupportAndCircuitFaults

/-- A stacked Pauli error `P` is *supported on cells `S`* if every layer of `P` acts trivially
(`x = 0` and `z = 0`) outside `S : Finset (Fin n)`. -/
def IsSupportedOnCells {ℓ n : ℕ} (S : Finset (Fin n)) (P : StackedPauliError ℓ n) : Prop :=
  ∀ i : Fin ℓ, ∀ j : Fin n, j ∉ S → P.x i j = 0 ∧ P.z i j = 0

/-- **Cell-support rank bound**: a stacked Pauli error supported on a set `S` of cells has
`stackedRank` at most `2 * S.card`. -/
theorem stackedRank_le_two_mul_card_of_supported {ℓ n : ℕ} {S : Finset (Fin n)}
    {P : StackedPauliError ℓ n} (hP : IsSupportedOnCells S P) :
    P.stackedRank ≤ 2 * S.card := by
  classical
  let W : Submodule (ZMod 2) (Fin n → ZMod 2 × ZMod 2) :=
    { carrier := {v | ∀ j : Fin n, j ∉ S → v j = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hu hv j hj ↦ by simp [hu j hj, hv j hj]
      smul_mem' := fun c _ hv j hj ↦ by simp [hv j hj] }
  have hspan : Submodule.span (ZMod 2) (Set.range P.layerSymplectic) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩ j hj
    obtain ⟨hx, hz⟩ := hP i j hj
    exact Prod.ext hx hz
  let e : W ≃ₗ[ZMod 2] (↥S → ZMod 2 × ZMod 2) :=
    { toFun := fun v j ↦ v.1 j.1
      invFun := fun w ↦ ⟨fun j ↦ if hj : j ∈ S then w ⟨j, hj⟩ else 0,
        fun j hj ↦ dite_eq_right fun hmem ↦ (hj hmem).elim⟩
      left_inv := fun v ↦ by
        ext j
        · by_cases hj : j ∈ S
          · simp [hj]
          · simp [hj, congrArg Prod.fst (v.2 j hj)]
        · by_cases hj : j ∈ S
          · simp [hj]
          · simp [hj, congrArg Prod.snd (v.2 j hj)]
      right_inv := fun w ↦ by
        ext ⟨j, hj⟩ <;> simp [hj]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfin : Module.finrank (ZMod 2) W = 2 * S.card := by
    rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype, Module.finrank_prod,
      Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    omega
  calc
    P.stackedRank =
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range P.layerSymplectic)) := rfl
    _ ≤ Module.finrank (ZMod 2) W := Submodule.finrank_mono hspan
    _ = 2 * S.card := hfin

/-- A stacked Pauli error supported on at most `1` cell has `stackedRank ≤ 2`. -/
theorem stackedRank_le_two_of_supported_one {ℓ n : ℕ} {S : Finset (Fin n)}
    {P : StackedPauliError ℓ n} (hS : S.card ≤ 1) (hP : IsSupportedOnCells S P) :
    P.stackedRank ≤ 2 :=
  (stackedRank_le_two_mul_card_of_supported hP).trans (by omega)

/-- A stacked Pauli error supported on at most `2` cells has `stackedRank ≤ 4`. -/
theorem stackedRank_le_four_of_supported_two {ℓ n : ℕ} {S : Finset (Fin n)}
    {P : StackedPauliError ℓ n} (hS : S.card ≤ 2) (hP : IsSupportedOnCells S P) :
    P.stackedRank ≤ 4 :=
  (stackedRank_le_two_mul_card_of_supported hP).trans (by omega)

/-- Fault-free stacked circuit unitary $U_{s-1}^{\otimes \ell} \cdots U_0^{\otimes \ell}$ for an
$s$-gate circuit `U : Fin s → Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def stackedCircuitUnitary (ℓ : ℕ) {n : ℕ} :
    ∀ {s : ℕ}, (Fin s → Matrix.unitaryGroup (Fin n → Bool) ℂ) →
      Matrix.unitaryGroup (Fin (ℓ * n) → Bool) ℂ
  | 0, _ => 1
  | s + 1, U =>
    stackedUnitary ℓ (U (Fin.last s)) *
      stackedCircuitUnitary ℓ (fun r : Fin s ↦ U r.castSucc)

/-- Faulty stacked circuit unitary $P_{s-1} U_{s-1}^{\otimes \ell} \cdots P_0 U_0^{\otimes \ell}$
where each gate $U_r^{\otimes \ell}$ is followed by stacked Pauli error $P_r$. -/
noncomputable def faultyStackedCircuitUnitary (ℓ : ℕ) {n : ℕ} :
    ∀ {s : ℕ}, (Fin s → Matrix.unitaryGroup (Fin n → Bool) ℂ) →
      (Fin s → StackedPauliError ℓ n) →
      Matrix.unitaryGroup (Fin (ℓ * n) → Bool) ℂ
  | 0, _, _ => 1
  | s + 1, U, P =>
    (P (Fin.last s)).toPauliNUnitary * stackedUnitary ℓ (U (Fin.last s)) *
      faultyStackedCircuitUnitary ℓ (fun r : Fin s ↦ U r.castSucc)
        (fun r : Fin s ↦ P r.castSucc)

@[simp]
lemma stackedCircuitUnitary_zero (ℓ : ℕ) {n : ℕ}
    (U : Fin 0 → Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    stackedCircuitUnitary ℓ U = 1 := rfl

@[simp]
lemma stackedCircuitUnitary_succ (ℓ : ℕ) {n s : ℕ}
    (U : Fin (s + 1) → Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    stackedCircuitUnitary ℓ U =
      stackedUnitary ℓ (U (Fin.last s)) *
        stackedCircuitUnitary ℓ (fun r : Fin s ↦ U r.castSucc) := rfl

@[simp]
lemma faultyStackedCircuitUnitary_zero (ℓ : ℕ) {n : ℕ}
    (U : Fin 0 → Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (P : Fin 0 → StackedPauliError ℓ n) :
    faultyStackedCircuitUnitary ℓ U P = 1 := rfl

@[simp]
lemma faultyStackedCircuitUnitary_succ (ℓ : ℕ) {n s : ℕ}
    (U : Fin (s + 1) → Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (P : Fin (s + 1) → StackedPauliError ℓ n) :
    faultyStackedCircuitUnitary ℓ U P =
      (P (Fin.last s)).toPauliNUnitary * stackedUnitary ℓ (U (Fin.last s)) *
        faultyStackedCircuitUnitary ℓ (fun r : Fin s ↦ U r.castSucc)
          (fun r : Fin s ↦ P r.castSucc) := rfl

/-- **Stacked circuit fault rank bound**:
given `s` Clifford gates `U` and stacked Pauli faults `P` such that at most `t` steps are
non-identity (`{r | P r ≠ 0}.ncard ≤ t`) and every faulty step is supported on at most `2` cells,
propagating all faults to the left of $U_{s-1}^{\otimes \ell} \cdots U_0^{\otimes \ell}$ yields a
global Pauli phase $i^k$ (`k : ZMod 4`) and an accumulated stacked error `Q` with
`Q.stackedRank ≤ 4 * t`. -/
theorem stacked_faults_rank_le_four_mul {ℓ n s t : ℕ}
    (U : Fin s → Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (P : Fin s → StackedPauliError ℓ n)
    (hU : ∀ r : Fin s, IsCliffordGate (U r))
    (hsupp : ∀ r : Fin s, P r ≠ 0 → ∃ S : Finset (Fin n), S.card ≤ 2 ∧ IsSupportedOnCells S (P r))
    (hcount : ({r : Fin s | P r ≠ 0} : Set (Fin s)).ncard ≤ t) :
    ∃ (k : ZMod 4) (Q : StackedPauliError ℓ n),
      faultyStackedCircuitUnitary ℓ U P =
        QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) *
          Q.toPauliNUnitary * stackedCircuitUnitary ℓ U ∧
      Q.stackedRank ≤ 4 * t := by
  classical
  induction s generalizing t with
  | zero =>
    refine ⟨0, 0, ?_, by simp⟩
    simp [faultyStackedCircuitUnitary, stackedCircuitUnitary]
  | succ s ih =>
    let U' : Fin s → Matrix.unitaryGroup (Fin n → Bool) ℂ := fun r ↦ U r.castSucc
    let P' : Fin s → StackedPauliError ℓ n := fun r ↦ P r.castSucc
    let t' : ℕ := ({r : Fin s | P' r ≠ 0} : Set (Fin s)).ncard
    have ht'_le : t' + (if P (Fin.last s) ≠ 0 then 1 else 0) ≤ t := by
      have hunion : ({r : Fin (s + 1) | P r ≠ 0} : Set (Fin (s + 1))) =
          (Fin.castSucc '' {r : Fin s | P' r ≠ 0}) ∪
            (if P (Fin.last s) ≠ 0 then {Fin.last s} else ∅) := by
        ext r
        cases r using Fin.lastCases with
        | last =>
          by_cases hlast : P (Fin.last s) = 0
          · simp [hlast]
          · simp [hlast]
        | cast i =>
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Fin.castSucc_inj,
            exists_eq_right, P']
          by_cases hlast : P (Fin.last s) = 0
          · simp [hlast]
          · simp [ne_eq, hlast, Fin.castSucc_ne_last]
      have hdisj : Disjoint (Fin.castSucc '' ({r : Fin s | P' r ≠ 0} : Set (Fin s)))
          (if P (Fin.last s) ≠ 0 then ({Fin.last s} : Set (Fin (s + 1))) else ∅) := by
        rw [Set.disjoint_left]
        rintro _ ⟨i, _, rfl⟩ hmem
        by_cases hlast : P (Fin.last s) = 0
        · simp [hlast] at hmem
        · simp only [ne_eq, hlast, not_false_eq_true, ↓reduceIte, Set.mem_singleton_iff] at hmem
          exact Fin.castSucc_ne_last i hmem
      have hcard_union :
          ({r : Fin (s + 1) | P r ≠ 0} : Set (Fin (s + 1))).ncard =
            t' + (if P (Fin.last s) ≠ 0 then 1 else 0) := by
        rw [hunion, Set.ncard_union_eq hdisj,
          Set.ncard_image_of_injective _ (Fin.castSucc_injective s)]
        by_cases hlast : P (Fin.last s) = 0
        · simp [hlast, t']
        · simp [hlast, t']
      omega
    obtain ⟨k₁, Q₁, hcirc, hrank₁⟩ :=
      ih U' P' (fun r ↦ hU r.castSucc) (fun r hr ↦ hsupp r.castSucc hr) le_rfl
    change Q₁.stackedRank ≤ 4 * t' at hrank₁
    obtain ⟨k₂, hconj⟩ := stackedUnitary_mul_pauli_mul_inv (hU (Fin.last s)) Q₁
    obtain ⟨k₃, hmul⟩ :=
      StackedPauliError.toPauliNUnitary_mul (P (Fin.last s)) (conjRows (hU (Fin.last s)) Q₁)
    refine ⟨k₁ + k₂ + k₃, P (Fin.last s) + conjRows (hU (Fin.last s)) Q₁, ?_, ?_⟩
    · have hconj_step :
          stackedUnitary ℓ (U (Fin.last s)) * Q₁.toPauliNUnitary =
            QuantumInformation.pauliNUnitary k₂ (fun _ ↦ false) (fun _ ↦ false) *
              (conjRows (hU (Fin.last s)) Q₁).toPauliNUnitary *
              stackedUnitary ℓ (U (Fin.last s)) := by
        calc
          stackedUnitary ℓ (U (Fin.last s)) * Q₁.toPauliNUnitary =
              (stackedUnitary ℓ (U (Fin.last s)) * Q₁.toPauliNUnitary *
                (stackedUnitary ℓ (U (Fin.last s)))⁻¹) *
                stackedUnitary ℓ (U (Fin.last s)) := by group
          _ = QuantumInformation.pauliNUnitary k₂ (fun _ ↦ false) (fun _ ↦ false) *
                (conjRows (hU (Fin.last s)) Q₁).toPauliNUnitary *
                stackedUnitary ℓ (U (Fin.last s)) := by rw [hconj]
      have hphase_add : ∀ a b : ZMod 4,
          QuantumInformation.pauliNUnitary (n := ℓ * n) a (fun _ ↦ false) (fun _ ↦ false) *
            QuantumInformation.pauliNUnitary (n := ℓ * n) b (fun _ ↦ false) (fun _ ↦ false) =
          QuantumInformation.pauliNUnitary (n := ℓ * n) (a + b) (fun _ ↦ false) (fun _ ↦ false) :=
        fun a b ↦ by
        simp [QuantumInformation.pauliNUnitary_mul]
      calc
        faultyStackedCircuitUnitary ℓ U P =
            (P (Fin.last s)).toPauliNUnitary * stackedUnitary ℓ (U (Fin.last s)) *
              (QuantumInformation.pauliNUnitary k₁ (fun _ ↦ false) (fun _ ↦ false) *
                Q₁.toPauliNUnitary * stackedCircuitUnitary ℓ U') := by
          rw [faultyStackedCircuitUnitary, hcirc]
        _ = (P (Fin.last s)).toPauliNUnitary *
              (QuantumInformation.pauliNUnitary k₁ (fun _ ↦ false) (fun _ ↦ false) *
                (stackedUnitary ℓ (U (Fin.last s)) * Q₁.toPauliNUnitary)) *
              stackedCircuitUnitary ℓ U' := by
          simp only [mul_assoc]
          rw [← mul_assoc (stackedUnitary ℓ (U (Fin.last s))),
            ← phaseUnitary_comm k₁ (stackedUnitary ℓ (U (Fin.last s))), mul_assoc]
        _ = (P (Fin.last s)).toPauliNUnitary *
              (QuantumInformation.pauliNUnitary k₁ (fun _ ↦ false) (fun _ ↦ false) *
                (QuantumInformation.pauliNUnitary k₂ (fun _ ↦ false) (fun _ ↦ false) *
                  (conjRows (hU (Fin.last s)) Q₁).toPauliNUnitary *
                  stackedUnitary ℓ (U (Fin.last s)))) *
              stackedCircuitUnitary ℓ U' := by
          rw [hconj_step]
        _ = QuantumInformation.pauliNUnitary (k₁ + k₂) (fun _ ↦ false) (fun _ ↦ false) *
              ((P (Fin.last s)).toPauliNUnitary *
                (conjRows (hU (Fin.last s)) Q₁).toPauliNUnitary) *
              stackedCircuitUnitary ℓ U := by
          simp only [stackedCircuitUnitary, U', mul_assoc]
          rw [← hphase_add k₁ k₂, mul_assoc (QuantumInformation.pauliNUnitary (n := ℓ * n) k₁ _ _),
            ← mul_assoc (P (Fin.last s)).toPauliNUnitary,
            ← phaseUnitary_comm k₁ (P (Fin.last s)).toPauliNUnitary,
            mul_assoc (QuantumInformation.pauliNUnitary (n := ℓ * n) k₁ _ _),
            ← mul_assoc (P (Fin.last s)).toPauliNUnitary,
            ← phaseUnitary_comm k₂ (P (Fin.last s)).toPauliNUnitary]
          simp only [mul_assoc]
        _ = QuantumInformation.pauliNUnitary (k₁ + k₂ + k₃) (fun _ ↦ false) (fun _ ↦ false) *
              (P (Fin.last s) + conjRows (hU (Fin.last s)) Q₁).toPauliNUnitary *
              stackedCircuitUnitary ℓ U := by
          rw [hmul, ← hphase_add (k₁ + k₂) k₃]
          group
    · have hstep :
          (P (Fin.last s) + conjRows (hU (Fin.last s)) Q₁).stackedRank ≤
            (P (Fin.last s)).stackedRank + Q₁.stackedRank := by
        calc
          (P (Fin.last s) + conjRows (hU (Fin.last s)) Q₁).stackedRank
            ≤ (P (Fin.last s)).stackedRank + (conjRows (hU (Fin.last s)) Q₁).stackedRank :=
              StackedPauliError.stackedRank_add_le _ _
          _ = (P (Fin.last s)).stackedRank + Q₁.stackedRank := by
              rw [stackedRank_conjRows]
      by_cases hlast : P (Fin.last s) = 0
      · have hzero_left : P (Fin.last s) + conjRows (hU (Fin.last s)) Q₁ =
            conjRows (hU (Fin.last s)) Q₁ := by rw [hlast, zero_add]
        split_ifs at ht'_le with hif
        · exact absurd hlast hif
        · have ht'_le' : t' ≤ t := by omega
          rw [hzero_left, stackedRank_conjRows]
          exact hrank₁.trans (Nat.mul_le_mul_left 4 ht'_le')
      · obtain ⟨S, hScard, hSsupp⟩ := hsupp (Fin.last s) hlast
        have hlast_rank : (P (Fin.last s)).stackedRank ≤ 4 :=
          stackedRank_le_four_of_supported_two hScard hSsupp
        split_ifs at ht'_le with hif
        · have ht'_le' : t' + 1 ≤ t := by omega
          calc
            (P (Fin.last s) + conjRows (hU (Fin.last s)) Q₁).stackedRank
              ≤ (P (Fin.last s)).stackedRank + Q₁.stackedRank := hstep
            _ ≤ 4 + 4 * t' := Nat.add_le_add hlast_rank hrank₁
            _ = 4 * (t' + 1) := by ring
            _ ≤ 4 * t := Nat.mul_le_mul_left 4 ht'_le'
        · exact absurd hlast hif

/-! ### Non-vacuity witness on a $2 \times 2$ stacked memory -/

private lemma pauliSiteX_isCliffordGate {n : ℕ} (i : Fin n) :
    IsCliffordGate (QuantumInformation.pauliSiteX i) := by
  intro g hg
  exact (QuantumInformation.pauliQubitGroup n).mul_mem
    ((QuantumInformation.pauliQubitGroup n).mul_mem
      (QuantumInformation.pauliSiteX_mem_pauliQubitGroup i) hg)
    ((QuantumInformation.pauliQubitGroup n).inv_mem
      (QuantumInformation.pauliSiteX_mem_pauliQubitGroup i))

/-- Concrete non-vacuity witness on a $2 \times 2$ stacked memory (`ℓ = 2`, `n = 2`, `s = 1`,
`t = 1`): a single-cell stacked Pauli error of rank `2` propagated past a Clifford gate yields
an accumulated stacked Pauli error `Q` with `0 < Q.stackedRank` and `Q.stackedRank ≤ 4 * 1`. -/
theorem exists_nontrivial_stacked_fault_witness :
    ∃ (U : Fin 1 → Matrix.unitaryGroup (Fin 2 → Bool) ℂ)
      (P : Fin 1 → StackedPauliError 2 2)
      (k : ZMod 4) (Q : StackedPauliError 2 2),
      (∀ r : Fin 1, IsCliffordGate (U r)) ∧
      ({r : Fin 1 | P r ≠ 0} : Set (Fin 1)).ncard = 1 ∧
      faultyStackedCircuitUnitary 2 U P =
        QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) *
          Q.toPauliNUnitary * stackedCircuitUnitary 2 U ∧
      0 < Q.stackedRank ∧ Q.stackedRank ≤ 4 * 1 := by
  let U : Fin 1 → Matrix.unitaryGroup (Fin 2 → Bool) ℂ :=
    fun _ ↦ QuantumInformation.pauliSiteX (0 : Fin 2)
  let P₀ : StackedPauliError 2 2 :=
    ⟨Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0,
     Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0⟩
  let P : Fin 1 → StackedPauliError 2 2 := fun _ ↦ P₀
  have hP₀_ne : P₀ ≠ 0 := by
    intro h
    have hx00 := congrFun (congrFun (congrArg StackedPauliError.x h) 0) 0
    simp [P₀] at hx00
  have hsupp : ∀ r : Fin 1, P r ≠ 0 →
      ∃ S : Finset (Fin 2), S.card ≤ 2 ∧ IsSupportedOnCells S (P r) := by
    intro _ _
    refine ⟨{0}, by simp, fun i j hj ↦ ?_⟩
    have hj0 : j ≠ 0 := by simpa using hj
    fin_cases i <;> fin_cases j <;> simp_all [P, P₀]
  have hset : ({r : Fin 1 | P r ≠ 0} : Set (Fin 1)) = Set.univ := by
    ext r
    simp [P, hP₀_ne]
  have hcount : ({r : Fin 1 | P r ≠ 0} : Set (Fin 1)).ncard = 1 := by
    rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨k, Q, hcirc, hrank⟩ :=
    stacked_faults_rank_le_four_mul U P (fun _ ↦ pauliSiteX_isCliffordGate 0) hsupp hcount.le
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    rw [hQ0, StackedPauliError.toPauliNUnitary_zero, mul_one] at hcirc
    have hstep : faultyStackedCircuitUnitary 2 U P =
        P₀.toPauliNUnitary * stackedCircuitUnitary 2 U := by
      simp [faultyStackedCircuitUnitary, stackedCircuitUnitary, P]
    rw [hstep] at hcirc
    have hP_phase := mul_right_cancel hcirc
    have hsub_eq :
        (⟨P₀.toPauliNUnitary, P₀.toPauliNUnitary_mem_pauliQubitGroup⟩ :
          ↥(QuantumInformation.pauliQubitGroup (2 * 2))) =
        ⟨QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false),
          QuantumInformation.pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ :=
      Subtype.ext hP_phase
    have htriple := congrArg (QuantumInformation.equivPauliQubitGroup (2 * 2)).symm hsub_eq
    simp only [StackedPauliError.toPauliNUnitary,
      QuantumInformation.equivPauliQubitGroup_symm_apply, Prod.mk.injEq] at htriple
    have hx00 := congrFun htriple.2.1 (finProdFinEquiv (0, 0))
    simp [StackedPauliError.flatX, P₀] at hx00
  refine ⟨U, P, k, Q, fun _ ↦ pauliSiteX_isCliffordGate 0, hcount, hcirc, ?_, hrank⟩
  by_contra h0
  push Not at h0
  have hrank0 : Q.stackedRank = 0 := Nat.le_zero.mp h0
  have hspan0 : Submodule.span (ZMod 2) (Set.range Q.layerSymplectic) = ⊥ :=
    Submodule.finrank_eq_zero.mp hrank0
  apply hQ_ne
  ext i j
  · have hrow : Q.layerSymplectic i = 0 :=
      (Submodule.mem_bot (R := ZMod 2)).mp (hspan0 ▸ Submodule.subset_span ⟨i, rfl⟩)
    exact congrArg Prod.fst (congrFun hrow j)
  · have hrow : Q.layerSymplectic i = 0 :=
      (Submodule.mem_bot (R := ZMod 2)).mp (hspan0 ▸ Submodule.subset_span ⟨i, rfl⟩)
    exact congrArg Prod.snd (congrFun hrow j)

end CellSupportAndCircuitFaults

end Papers.arxiv_2411_09173
