module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Priyabrata Bag, Azad Rohilla, and Harsh Trivedi, "Quantum $U$-channels on $S$-spaces",
arXiv:2404.18160v1, https://arxiv.org/abs/2404.18160. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_18160.KrausChoi
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Convex.Combination
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Quantum $U$-Channels, Quantum $U$-States, Separability, and the $U$-PPT Criterion

Formalization of Section 5 (`\label{sec4}`) of Bag, Rohilla, and Trivedi,
*Quantum $U$-channels on $S$-spaces* (`arXiv:2404.18160v1`):

1. **Quantum channels and quantum $(U_A, U_B)$-channels (Definition 5.1, Remark 5.2, lines
   462–477)**:
   - Standard quantum channels (CP + trace preserving) and their Kraus characterization
     $\phi(V) = \sum_{i} R_i^* V R_i$ with $\sum_{i} R_i R_i^* = I_A$.
   - Quantum $(U_A, U_B)$-channels: $(U_A, U_B)$-CP and $U$-trace preserving
     ($\mathrm{Tr}(U_B^* \psi(V)) = \mathrm{Tr}(U_A^* V)$, equivalently
     $\phi = \mathrm{uUntwist}\,U_A\,U_B\,\psi$ is trace preserving, equivalently
     $\sum_i R_i R_i^* = I_A$ in any Kraus $U$-decomposition; see `README.md#formalization-notes`
     for the literal
     trace-preserving discrepancy in Definition 5.1(2)).
2. **Quantum $U$-states and Proposition 5.5 (Definition 5.3, Example 5.4, lines 478–505)**:
   - Quantum states (bridged to canonical `Matrix.IsDensityMatrix`) and quantum $U$-states
     ($U^* \rho \ge 0$ and $\mathrm{Tr}(U^* \rho) = 1$).
   - Pure rank-one $U$-state $\rho = |U e\rangle\langle e|$ for a unit vector $e \in \mathbb{C}^l$
     (Example 5.4).
   - **Proposition 5.5**: every quantum $(U_A, U_B)$-channel maps quantum $U_A$-states into
     quantum $U_B$-states.
3. **Bipartite $U_A \otimes U_B$-states, separability, entanglement, and $U$-PPT criterion
   (Definition 5.6 and Proposition 5.7, lines 507–529)**:
   - Product states, separable states (bridged to `convexHull ℝ`), entangled states, partial
     transpose $\rho^{\tau} = (t \otimes \mathrm{id})(\rho)$, and PPT states.
   - Product $U_A \otimes U_B$-states, $U_A \otimes U_B$-separable states (bridged to
     `convexHull ℝ`), $U_A \otimes U_B$-entangled states, and $U_A \otimes U_B$-PPT states.
   - **Proposition 5.7 ($U$-PPT criterion)**: every $U_A \otimes U_B$-separable quantum
     $U_A \otimes U_B$-state is $U_A \otimes U_B$-PPT, together with the general reduction
     `isUPPTState_unitaryKron_mul_iff`.

## Main declarations

- `Papers.«arxiv-2404.18160».Mat.cstarTrace`,
  `Papers.«arxiv-2404.18160».Mat.IsTracePreserving`,
  `Papers.«arxiv-2404.18160».Mat.IsQuantumChannel`,
  `Papers.«arxiv-2404.18160».Mat.IsUTracePreserving`,
  `Papers.«arxiv-2404.18160».Mat.IsQuantumUChannel`,
  `Papers.«arxiv-2404.18160».Mat.IsQuantumUChannelLit`,
  `Papers.«arxiv-2404.18160».Mat.isQuantumChannel_iff_exists_kraus`,
  `Papers.«arxiv-2404.18160».Mat.isQuantumUChannel_iff_exists_krausU`: Definition 5.1 & Remark 5.2.
- `Papers.«arxiv-2404.18160».Mat.IsQuantumState`,
  `Papers.«arxiv-2404.18160».Mat.isQuantumState_iff_isDensityMatrix`,
  `Papers.«arxiv-2404.18160».Mat.IsQuantumUState`,
  `Papers.«arxiv-2404.18160».Mat.rankOneUMat`,
  `Papers.«arxiv-2404.18160».Mat.isQuantumUState_rankOneUMat`,
  `Papers.«arxiv-2404.18160».Mat.IsQuantumUChannel.map_isQuantumUState`: Definition 5.3,
  Example 5.4, and Proposition 5.5.
- `Papers.«arxiv-2404.18160».Mat.unitaryTranspose`,
  `Papers.«arxiv-2404.18160».Mat.partialTransposeLeft`,
  `Papers.«arxiv-2404.18160».Mat.IsProductState`,
  `Papers.«arxiv-2404.18160».Mat.IsSeparable`,
  `Papers.«arxiv-2404.18160».Mat.isSeparable_iff_mem_convexHull`,
  `Papers.«arxiv-2404.18160».Mat.IsEntangled`,
  `Papers.«arxiv-2404.18160».Mat.IsPPTState`,
  `Papers.«arxiv-2404.18160».Mat.isPPTState_of_isSeparable`,
  `Papers.«arxiv-2404.18160».Mat.IsProductUState`,
  `Papers.«arxiv-2404.18160».Mat.IsUSeparable`,
  `Papers.«arxiv-2404.18160».Mat.isUSeparable_iff_mem_convexHull`,
  `Papers.«arxiv-2404.18160».Mat.IsUEntangled`,
  `Papers.«arxiv-2404.18160».Mat.IsUPPTState`,
  `Papers.«arxiv-2404.18160».Mat.isUPPTState_of_isUSeparable`,
  `Papers.«arxiv-2404.18160».Mat.isUPPTState_unitaryKron_mul_iff`: Definition 5.6 and
  Proposition 5.7.

## Source correspondence

All references are to `main.tex` (`arXiv:2404.18160v1`):
- Definition 5.1 & Remark 5.2 (lines 462–477): `IsQuantumChannel`, `IsQuantumUChannel`,
  `IsQuantumUChannelLit`, `isQuantumChannel_iff_exists_kraus`,
  `isQuantumUChannel_iff_isQuantumChannel_uUntwist`,
  `isQuantumUChannel_iff_exists_krausU`, `sum_mul_star_unitary_mul_uAdjointMat`.
- Definition 5.3, Example 5.4, Proposition 5.5 (lines 478–505): `IsQuantumState`,
  `isQuantumState_iff_isDensityMatrix`, `IsQuantumUState`, `rankOneUMat`,
  `isQuantumUState_rankOneUMat`, `IsQuantumUChannel.map_isQuantumUState`.
- Definition 5.6 & Proposition 5.7 (lines 507–529): `IsProductState`, `IsSeparable`,
  `isSeparable_iff_mem_convexHull`, `IsEntangled`, `IsPPTState`,
  `isPPTState_of_isSeparable`, `IsProductUState`, `IsUSeparable`,
  `isUSeparable_iff_mem_convexHull`, `IsUEntangled`, `IsUPPTState`,
  `isUPPTState_of_isUSeparable`, `isUPPTState_unitaryKron_mul_iff`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder

namespace Papers.arxiv_2404_18160

namespace Mat

section ChannelsAndStates

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma rect_mul_assoc {a b c d : Type*} [Fintype b] [Fintype c]
    (A : CStarMatrix a b ℂ) (B : CStarMatrix b c ℂ) (C : CStarMatrix c d ℂ) :
    A * B * C = A * (B * C) :=
  CStarMatrix.ofMatrix.symm.injective
    (Matrix.mul_assoc (CStarMatrix.ofMatrix.symm A) (CStarMatrix.ofMatrix.symm B)
      (CStarMatrix.ofMatrix.symm C))

private lemma rect_one_mul {a b : Type*} [Fintype a] [DecidableEq a]
    (A : CStarMatrix a b ℂ) : (1 : CStarMatrix a a ℂ) * A = A :=
  CStarMatrix.ofMatrix.symm.injective (Matrix.one_mul (CStarMatrix.ofMatrix.symm A))

private lemma ofReal_nonneg_of_nonneg {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨by simpa using hr, by simp⟩

/-! ### Trace on `CStarMatrix` -/

/-- Trace of a matrix in `CStarMatrix m m ℂ`. -/
def cstarTrace (A : CStarMatrix m m ℂ) : ℂ :=
  (CStarMatrix.ofMatrix.symm A).trace

/-- Definitional formula for `cstarTrace` as a diagonal sum. -/
theorem cstarTrace_def (A : CStarMatrix m m ℂ) :
    cstarTrace A = ∑ i : m, A i i :=
  by rfl

/-- Identification of `cstarTrace` with `Matrix.trace`. -/
theorem cstarTrace_eq_trace (A : CStarMatrix m m ℂ) :
    cstarTrace A = (CStarMatrix.ofMatrix.symm A).trace :=
  by rfl

/-- `cstarTrace` is additive. -/
@[simp]
theorem cstarTrace_add (A B : CStarMatrix m m ℂ) :
    cstarTrace (A + B) = cstarTrace A + cstarTrace B := by
  simp [cstarTrace_def, Finset.sum_add_distrib]

/-- `cstarTrace` commutes with scalar multiplication. -/
@[simp]
theorem cstarTrace_smul (c : ℂ) (A : CStarMatrix m m ℂ) :
    cstarTrace (c • A) = c * cstarTrace A := by
  simp [cstarTrace_def, Finset.mul_sum]

/-- `cstarTrace` commutes with finite sums. -/
@[simp]
theorem cstarTrace_sum {ι : Type*} (s : Finset ι) (f : ι → CStarMatrix m m ℂ) :
    cstarTrace (∑ i ∈ s, f i) = ∑ i ∈ s, cstarTrace (f i) := by
  simp only [cstarTrace_def, CStarMatrix.sum_apply]
  exact Finset.sum_comm

/-- Trace of a Kronecker product: $\mathrm{Tr}(A \otimes B) = \mathrm{Tr}(A) \mathrm{Tr}(B)$. -/
@[simp]
theorem cstarTrace_kronCStar (A : CStarMatrix m m ℂ) (B : CStarMatrix n n ℂ) :
    cstarTrace (kronCStar A B) = cstarTrace A * cstarTrace B := by
  simp only [cstarTrace_def, kronCStar_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Cyclicity of trace for rectangular `CStarMatrix` products:
$\mathrm{Tr}(A B) = \mathrm{Tr}(B A)$. -/
theorem cstarTrace_mul_comm (A : CStarMatrix m n ℂ) (B : CStarMatrix n m ℂ) :
    cstarTrace (A * B) = cstarTrace (B * A) :=
  Matrix.trace_mul_comm (CStarMatrix.ofMatrix.symm A) (CStarMatrix.ofMatrix.symm B)

/-- Trace of a positive matrix in `CStarMatrix m m ℂ` is nonnegative. -/
theorem cstarTrace_nonneg {A : CStarMatrix m m ℂ} (hA : 0 ≤ A) :
    0 ≤ cstarTrace A :=
  (CStarMatrix.nonneg_iff_posSemidef.mp hA).trace_nonneg

/-- A positive matrix with zero trace is the zero matrix. -/
theorem eq_zero_of_nonneg_of_cstarTrace_eq_zero {A : CStarMatrix m m ℂ} (hA : 0 ≤ A)
    (htr : cstarTrace A = 0) : A = 0 := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  have hsum : ∑ i : m, ∑ j : m, ‖R j i‖ ^ 2 = 0 := by
    have hre := congrArg Complex.re htr
    simp only [cstarTrace_def, CStarMatrix.mul_apply, CStarMatrix.star_apply,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_sum,
      Complex.ofReal_re, Complex.zero_re] at hre
    exact hre
  have hR : R = 0 := by
    ext j i
    have h1 : ∑ j' : m, ‖R j' i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
        Finset.sum_nonneg fun j' _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
    have h2 : ‖R j i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ sq_nonneg _).mp h1 j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
  rw [hR, mul_zero]

/-- Trace of $A \cdot E_{ij}$ equals the $(j, i)$-entry of $A$. -/
theorem cstarTrace_mul_stdBasis [DecidableEq m] (A : CStarMatrix m m ℂ) (i j : m) :
    cstarTrace (A * CStarMatrix.stdBasis i j) = A j i := by
  rw [cstarTrace_def]
  simp only [CStarMatrix.mul_apply, CStarMatrix.stdBasis_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro r _ hrj
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [hrj.symm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Trace of $E_{ij} \cdot A$ equals the $(j, i)$-entry of $A$. -/
theorem cstarTrace_stdBasis_mul [DecidableEq m] (A : CStarMatrix m m ℂ) (i j : m) :
    cstarTrace (CStarMatrix.stdBasis i j * A) = A j i := by
  rw [cstarTrace_mul_comm, cstarTrace_mul_stdBasis]

/-- Trace nondegeneracy: if $\mathrm{Tr}(A X) = 0$ for all $X$, then $A = 0$. -/
theorem eq_zero_of_forall_cstarTrace_mul_eq_zero {A : CStarMatrix m m ℂ}
    (h : ∀ X : CStarMatrix m m ℂ, cstarTrace (A * X) = 0) : A = 0 := by
  classical
  ext j i
  have := h (CStarMatrix.stdBasis i j)
  rwa [cstarTrace_mul_stdBasis] at this

/-! ### Quantum channels and quantum $(U_A, U_B)$-channels (Definition 5.1 & Remark 5.2) -/

/-- A linear map $\phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is **trace preserving** if
$\mathrm{Tr}(\phi(V)) = \mathrm{Tr}(V)$ for all $V \in M_m(\mathbb{C})$. -/
def IsTracePreserving (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) : Prop :=
  ∀ V : CStarMatrix m m ℂ, cstarTrace (φ V) = cstarTrace V

/-- Unfolding characterization of `IsTracePreserving`. -/
@[simp, grind =]
theorem isTracePreserving_iff (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsTracePreserving φ ↔ ∀ V : CStarMatrix m m ℂ, cstarTrace (φ V) = cstarTrace V :=
  Iff.rfl

/-- A linear map $\phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is a **quantum channel** if it is
completely positive and trace preserving (Definition 5.1(1)). -/
def IsQuantumChannel (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) : Prop :=
  IsCompletelyPositive φ ∧ IsTracePreserving φ

/-- Unfolding characterization of `IsQuantumChannel`. -/
@[simp, grind =]
theorem isQuantumChannel_iff (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsQuantumChannel φ ↔ IsCompletelyPositive φ ∧ IsTracePreserving φ :=
  Iff.rfl

/-- Kraus characterization of quantum channels (Remark 5.2, lines 469–474):
$\phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is a quantum channel if and only if there exist
matrices $R_1, \dots, R_l \in M_{m,n}(\mathbb{C})$ such that
$\phi(V) = \sum_{i} R_i^* V R_i$ and $\sum_{i} R_i R_i^* = I_m$. -/
theorem isQuantumChannel_iff_exists_kraus [DecidableEq m]
    (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsQuantumChannel φ ↔
      ∃ (l : ℕ) (R : Fin l → CStarMatrix m n ℂ),
        (∀ V : CStarMatrix m m ℂ, φ V = ∑ i : Fin l, (R i).conjTranspose * V * R i) ∧
        (∑ i : Fin l, R i * (R i).conjTranspose) = 1 := by
  constructor
  · rintro ⟨hcp, htp⟩
    obtain ⟨K, hK⟩ :=
      (CStarMatrix.forall_map_cstarMatrix_nonneg_iff_exists_kraus φ).mp
        ((isCompletelyPositive_iff φ).mp hcp)
    let e := Fintype.equivFin (m × n)
    let R : Fin (Fintype.card (m × n)) → CStarMatrix m n ℂ := fun i ↦ K (e.symm i)
    have hR : ∀ V, φ V =
        ∑ i : Fin (Fintype.card (m × n)), (R i).conjTranspose * V * R i := fun V ↦ by
      rw [hK V]
      exact (Equiv.sum_comp e.symm fun s ↦ (K s).conjTranspose * V * K s).symm
    refine ⟨Fintype.card (m × n), R, hR, ?_⟩
    apply sub_eq_zero.mp
    apply eq_zero_of_forall_cstarTrace_mul_eq_zero
    intro V
    have h1 : cstarTrace ((∑ i, R i * (R i).conjTranspose) * V) = cstarTrace (φ V) := by
      rw [hR V, cstarTrace_sum, Finset.sum_mul, cstarTrace_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [rect_mul_assoc, cstarTrace_mul_comm]
    rw [sub_mul, one_mul]
    have hsub : cstarTrace ((∑ i, R i * (R i).conjTranspose) * V - V) =
        cstarTrace ((∑ i, R i * (R i).conjTranspose) * V) - cstarTrace V := by
      simp [cstarTrace_def, Finset.sum_sub_distrib]
    rw [hsub, h1, htp V, sub_self]
  · rintro ⟨l, R, hR, hsum⟩
    refine ⟨?_, ?_⟩
    · have heq : φ = CStarMatrix.krausLinearMap R := by
        ext V i j; exact congrArg (fun M ↦ M i j) (hR V)
      rw [heq, isCompletelyPositive_iff]
      intro k M hM
      exact (CStarMatrix.krausMap R).map_cstarMatrix_nonneg' k M hM
    · intro V
      rw [hR V, cstarTrace_sum]
      have hcomm :
          ∑ i : Fin l, cstarTrace ((R i).conjTranspose * V * R i) =
            cstarTrace ((∑ i : Fin l, R i * (R i).conjTranspose) * V) := by
        rw [Finset.sum_mul, cstarTrace_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [cstarTrace_mul_comm, ← rect_mul_assoc]
      rw [hcomm, hsum, one_mul]

/-- A linear map $\psi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is
**$(U_A, U_B)$-trace preserving** if $\mathrm{Tr}(U_B^* \psi(V)) = \mathrm{Tr}(U_A^* V)$ for all
$V \in M_m(\mathbb{C})$ (equivalently, $\phi = \mathrm{uUntwist}\,U_A\,U_B\,\psi$ is trace
preserving). -/
def IsUTracePreserving [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) : Prop :=
  ∀ V : CStarMatrix m m ℂ,
    cstarTrace (star (U_B : CStarMatrix n n ℂ) * ψ V) =
      cstarTrace (star (U_A : CStarMatrix m m ℂ) * V)

/-- Unfolding characterization of `IsUTracePreserving`. -/
@[simp, grind =]
theorem isUTracePreserving_iff [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsUTracePreserving U_A U_B ψ ↔
      ∀ V : CStarMatrix m m ℂ,
        cstarTrace (star (U_B : CStarMatrix n n ℂ) * ψ V) =
          cstarTrace (star (U_A : CStarMatrix m m ℂ) * V) :=
  Iff.rfl

/-- `IsUTracePreserving U_A U_B ψ` is equivalent to `IsTracePreserving (uUntwist U_A U_B ψ)`. -/
theorem isUTracePreserving_iff_isTracePreserving_uUntwist [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsUTracePreserving U_A U_B ψ ↔ IsTracePreserving (uUntwist U_A U_B ψ) := by
  constructor
  · intro h V
    rw [uUntwist_apply, h ((U_A : CStarMatrix m m ℂ) * V), ← mul_assoc,
      Unitary.coe_star_mul_self, one_mul]
  · intro h V
    have hV := h (star (U_A : CStarMatrix m m ℂ) * V)
    rw [uUntwist_apply, ← mul_assoc, Unitary.mul_star_self_of_mem U_A.2, one_mul] at hV
    exact hV

/-- A linear map $\psi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is a
**quantum $(U_A, U_B)$-channel** if it is $(U_A, U_B)$-CP and $(U_A, U_B)$-trace preserving
(repaired Definition 5.1(2); see `README.md#formalization-notes`). -/
def IsQuantumUChannel [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) : Prop :=
  IsCompletelyUPositive U_A U_B ψ ∧ IsUTracePreserving U_A U_B ψ

/-- Unfolding characterization of `IsQuantumUChannel`. -/
@[simp, grind =]
theorem isQuantumUChannel_iff [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsQuantumUChannel U_A U_B ψ ↔
      IsCompletelyUPositive U_A U_B ψ ∧ IsUTracePreserving U_A U_B ψ :=
  Iff.rfl

/-- Literal trace-preserving variant of a quantum $(U_A, U_B)$-channel: a linear map
$\psi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ that is $(U_A, U_B)$-CP and satisfies ordinary trace
preservation $\mathrm{Tr}(\psi(V)) = \mathrm{Tr}(V)$, recorded separately from
`IsQuantumUChannel` because ordinary trace preservation does not preserve quantum $U$-states in
general (see `README.md#formalization-notes`). -/
def IsQuantumUChannelLit [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) : Prop :=
  IsCompletelyUPositive U_A U_B ψ ∧ IsTracePreserving ψ

/-- Unfolding characterization of `IsQuantumUChannelLit`. -/
@[simp, grind =]
theorem isQuantumUChannelLit_iff [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsQuantumUChannelLit U_A U_B ψ ↔
      IsCompletelyUPositive U_A U_B ψ ∧ IsTracePreserving ψ :=
  Iff.rfl

/-- A linear map $\psi$ is a quantum $(U_A, U_B)$-channel if and only if
$\phi = \mathrm{uUntwist}\,U_A\,U_B\,\psi$ is a quantum channel. -/
theorem isQuantumUChannel_iff_isQuantumChannel_uUntwist [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsQuantumUChannel U_A U_B ψ ↔ IsQuantumChannel (uUntwist U_A U_B ψ) := by
  rw [isQuantumUChannel_iff, isQuantumChannel_iff,
    isCompletelyUPositive_iff_isCompletelyPositive_uUntwist,
    isUTracePreserving_iff_isTracePreserving_uUntwist]

/-- Kraus $U$-decomposition characterization of quantum $(U_A, U_B)$-channels (lines 475–477):
$\psi$ is a quantum $(U_A, U_B)$-channel iff $\psi(V) = \sum_i R_i^{\#_{A,B}} V R_i$ with
$\sum_i R_i R_i^* = I_A$ (equivalently $\sum_i R_i U_B^* R_i^{\#_{A,B}} = U_A^*$). -/
theorem isQuantumUChannel_iff_exists_krausU [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsQuantumUChannel U_A U_B ψ ↔
      ∃ (l : ℕ) (R : Fin l → CStarMatrix m n ℂ),
        (∀ V : CStarMatrix m m ℂ, ψ V = ∑ i : Fin l, uAdjointMat U_A U_B (R i) * V * R i) ∧
        (∑ i : Fin l, R i * (R i).conjTranspose) = 1 := by
  rw [isQuantumUChannel_iff_isQuantumChannel_uUntwist, isQuantumChannel_iff_exists_kraus]
  constructor
  · rintro ⟨l, R, hR, hsum⟩
    refine ⟨l, R, fun V ↦ ?_, hsum⟩
    have htwist : ψ V = uTwist U_A U_B (uUntwist U_A U_B ψ) V := by rw [uTwist_uUntwist]
    rw [htwist, uTwist_apply, hR (star (U_A : CStarMatrix m m ℂ) * V), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [uAdjointMat_def, rect_mul_assoc]
  · rintro ⟨l, R, hR, hsum⟩
    refine ⟨l, R, fun V ↦ ?_, hsum⟩
    rw [uUntwist_apply, hR ((U_A : CStarMatrix m m ℂ) * V), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hU : star (U_B : CStarMatrix n n ℂ) * (U_B : CStarMatrix n n ℂ) = 1 :=
      Unitary.coe_star_mul_self U_B
    have hUA : star (U_A : CStarMatrix m m ℂ) * (U_A : CStarMatrix m m ℂ) = 1 :=
      Unitary.coe_star_mul_self U_A
    calc
      star (U_B : CStarMatrix n n ℂ) *
          (uAdjointMat U_A U_B (R i) * ((U_A : CStarMatrix m m ℂ) * V) * R i) =
          (star (U_B : CStarMatrix n n ℂ) * (U_B : CStarMatrix n n ℂ)) * (R i).conjTranspose *
            ((star (U_A : CStarMatrix m m ℂ) * (U_A : CStarMatrix m m ℂ)) * V) * R i := by
        simp only [uAdjointMat_def, rect_mul_assoc]
      _ = (R i).conjTranspose * V * R i := by rw [hU, hUA, one_mul, rect_one_mul]

/-- If $\sum_i R_i R_i^* = I_A$, then $\sum_i R_i U_B^* R_i^{\#_{A,B}} = U_A^*$ (line 476). -/
theorem sum_mul_star_unitary_mul_uAdjointMat [DecidableEq m] [DecidableEq n] {ι : Type*}
    [Fintype ι] (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (R : ι → CStarMatrix m n ℂ) (hsum : ∑ i : ι, R i * (R i).conjTranspose = 1) :
    ∑ i : ι, R i * star (U_B : CStarMatrix n n ℂ) * uAdjointMat U_A U_B (R i) =
      star (U_A : CStarMatrix m m ℂ) := by
  have hterm : ∀ i : ι,
      R i * star (U_B : CStarMatrix n n ℂ) * uAdjointMat U_A U_B (R i) =
        (R i * (R i).conjTranspose) * star (U_A : CStarMatrix m m ℂ) := fun i ↦ by
    have hUB : star (U_B : CStarMatrix n n ℂ) * (U_B : CStarMatrix n n ℂ) = 1 :=
      Unitary.coe_star_mul_self U_B
    calc
      R i * star (U_B : CStarMatrix n n ℂ) * uAdjointMat U_A U_B (R i) =
          R i * ((star (U_B : CStarMatrix n n ℂ) * (U_B : CStarMatrix n n ℂ)) *
            (R i).conjTranspose) * star (U_A : CStarMatrix m m ℂ) := by
        simp only [uAdjointMat_def, rect_mul_assoc]
      _ = (R i * (R i).conjTranspose) * star (U_A : CStarMatrix m m ℂ) := by
        rw [hUB, rect_one_mul]
  simp_rw [hterm, ← Finset.sum_mul, hsum, one_mul]

/-! ### Quantum states, quantum $U$-states, rank-one $U$-states, and state preservation -/

/-- A matrix $\rho \in M_m(\mathbb{C})$ is a **quantum state** (density matrix) if $\rho \ge 0$
and $\mathrm{Tr}(\rho) = 1$ (line 478). -/
def IsQuantumState (ρ : CStarMatrix m m ℂ) : Prop :=
  0 ≤ ρ ∧ cstarTrace ρ = 1

/-- Unfolding characterization of `IsQuantumState`. -/
@[simp, grind =]
theorem isQuantumState_iff (ρ : CStarMatrix m m ℂ) :
    IsQuantumState ρ ↔ 0 ≤ ρ ∧ cstarTrace ρ = 1 :=
  Iff.rfl

/-- Bridge between `IsQuantumState` on `CStarMatrix m m ℂ` and the canonical
`Matrix.IsDensityMatrix` predicate on `Matrix m m ℂ`. -/
theorem isQuantumState_iff_isDensityMatrix (ρ : CStarMatrix m m ℂ) :
    IsQuantumState ρ ↔ (CStarMatrix.ofMatrix.symm ρ).IsDensityMatrix := by
  rw [isQuantumState_iff, Matrix.isDensityMatrix_iff, CStarMatrix.nonneg_iff_posSemidef,
    cstarTrace_eq_trace]

/-- A matrix $\rho \in M_m(\mathbb{C})$ is a **quantum $U$-state** ($U$-density matrix) if $\rho$
is $U$-positive ($U^* \rho \ge 0$) and $\mathrm{Tr}(U^* \rho) = 1$ (Definition 5.2,
lines 479–484). -/
def IsQuantumUState [DecidableEq m] (U : unitary (CStarMatrix m m ℂ))
    (ρ : CStarMatrix m m ℂ) : Prop :=
  IsUPositive U ρ ∧ cstarTrace (star (U : CStarMatrix m m ℂ) * ρ) = 1

/-- Unfolding characterization of `IsQuantumUState`. -/
@[simp, grind =]
theorem isQuantumUState_iff [DecidableEq m] (U : unitary (CStarMatrix m m ℂ))
    (ρ : CStarMatrix m m ℂ) :
    IsQuantumUState U ρ ↔ IsQuantumState (star (U : CStarMatrix m m ℂ) * ρ) := by
  rw [IsQuantumUState, isQuantumState_iff, isUPositive_iff]

/-- $U \rho$ is a quantum $U$-state if and only if $\rho$ is a quantum state. -/
theorem isQuantumUState_unitary_mul_iff [DecidableEq m] (U : unitary (CStarMatrix m m ℂ))
    (ρ : CStarMatrix m m ℂ) :
    IsQuantumUState U ((U : CStarMatrix m m ℂ) * ρ) ↔ IsQuantumState ρ := by
  rw [isQuantumUState_iff, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]

/-- The rank-one matrix $|U e\rangle\langle e|$ for a vector $e : m \to \mathbb{C}$
(Example 5.3, lines 486–493). -/
def rankOneUMat [DecidableEq m] (U : unitary (CStarMatrix m m ℂ)) (e : m → ℂ) :
    CStarMatrix m m ℂ :=
  (U : CStarMatrix m m ℂ) * CStarMatrix.ofMatrix (Matrix.vecMulVec e (star e))

/-- Definitional formula for `rankOneUMat`. -/
theorem rankOneUMat_def [DecidableEq m] (U : unitary (CStarMatrix m m ℂ)) (e : m → ℂ) :
    rankOneUMat U e =
      (U : CStarMatrix m m ℂ) * CStarMatrix.ofMatrix (Matrix.vecMulVec e (star e)) :=
  by rfl

/-- Entrywise evaluation of `rankOneUMat`:
$(|U e\rangle\langle e|)_{i j} = \left(\sum_k U_{i k} e_k\right) \overline{e_j}$. -/
@[simp, grind =]
theorem rankOneUMat_apply [DecidableEq m] (U : unitary (CStarMatrix m m ℂ)) (e : m → ℂ)
    (i j : m) :
    rankOneUMat U e i j =
      ∑ k : m, (U : CStarMatrix m m ℂ) i k * (e k * star (e j)) := by
  simp [rankOneUMat_def, CStarMatrix.mul_apply, Matrix.vecMulVec_apply]

/-- **Example 5.4** (lines 486–493): if $e \in \mathbb{C}^m$ is a unit vector
($\sum_i |e_i|^2 = 1$), then $\rho = |U e\rangle\langle e|$ is a quantum $U$-state. -/
theorem isQuantumUState_rankOneUMat [DecidableEq m] (U : unitary (CStarMatrix m m ℂ)) (e : m → ℂ)
    (he : ∑ i : m, star (e i) * e i = 1) :
    IsQuantumUState U (rankOneUMat U e) := by
  rw [rankOneUMat_def, isQuantumUState_unitary_mul_iff, isQuantumState_iff]
  refine ⟨CStarMatrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_vecMulVec_self_star e), ?_⟩
  simp only [cstarTrace_def, CStarMatrix.ofMatrix_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  have hcomm : ∑ i : m, e i * star (e i) = ∑ i : m, star (e i) * e i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hcomm, he]

/-- **Proposition 5.5** (lines 494–505): every quantum $(U_A, U_B)$-channel
$\psi : M_A \to M_B$ maps quantum $U_A$-states into quantum $U_B$-states. -/
theorem IsQuantumUChannel.map_isQuantumUState [DecidableEq m] [DecidableEq n]
    {U_A : unitary (CStarMatrix m m ℂ)} {U_B : unitary (CStarMatrix n n ℂ)}
    {ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ} (hψ : IsQuantumUChannel U_A U_B ψ)
    {V : CStarMatrix m m ℂ} (hV : IsQuantumUState U_A V) :
    IsQuantumUState U_B (ψ V) := by
  have hφ : IsQuantumChannel (uUntwist U_A U_B ψ) :=
    (isQuantumUChannel_iff_isQuantumChannel_uUntwist U_A U_B ψ).mp hψ
  rw [isQuantumUState_iff, isQuantumState_iff]
  have heq : star (U_B : CStarMatrix n n ℂ) * ψ V =
      uUntwist U_A U_B ψ (star (U_A : CStarMatrix m m ℂ) * V) := by
    rw [uUntwist_apply, ← mul_assoc, Unitary.mul_star_self_of_mem U_A.2, one_mul]
  rw [heq]
  refine ⟨?_, ?_⟩
  · let Φ := CompletelyPositiveMap.ofChoiNonneg (uUntwist U_A U_B ψ)
      ((CStarMatrix.forall_map_cstarMatrix_nonneg_iff_choiMatrix_nonneg _).mp
        ((isCompletelyPositive_iff _).mp hφ.1))
    exact map_nonneg Φ ((isUPositive_iff U_A V).mp hV.1)
  · rw [hφ.2, hV.2]

/-! ### Bipartite states, separability, and $U$-PPT criterion (Def 5.5 & Prop 5.6) -/

/-- Transpose of a unitary matrix is unitary. -/
def unitaryTranspose [DecidableEq m] (U : unitary (CStarMatrix m m ℂ)) :
    unitary (CStarMatrix m m ℂ) :=
  ⟨(U : CStarMatrix m m ℂ).transpose, by
    rw [Unitary.mem_iff]
    constructor
    · ext i j
      have h := congrArg (fun M : CStarMatrix m m ℂ ↦ M j i) (Unitary.mul_star_self_of_mem U.2)
      simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.transpose_apply,
        CStarMatrix.one_apply] at h ⊢
      rw [Finset.sum_congr rfl fun r _ ↦ mul_comm _ _, h]
      by_cases hij : i = j
      · subst hij; rfl
      · simp [hij, Ne.symm hij]
    · ext i j
      have h := congrArg (fun M : CStarMatrix m m ℂ ↦ M j i) (Unitary.coe_star_mul_self U)
      simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.transpose_apply,
        CStarMatrix.one_apply] at h ⊢
      rw [Finset.sum_congr rfl fun r _ ↦ mul_comm _ _, h]
      by_cases hij : i = j
      · subst hij; rfl
      · simp [hij, Ne.symm hij]⟩

/-- Underlying matrix of `unitaryTranspose U` is `U.transpose`. -/
@[simp]
theorem coe_unitaryTranspose [DecidableEq m] (U : unitary (CStarMatrix m m ℂ)) :
    (unitaryTranspose U : CStarMatrix m m ℂ) = (U : CStarMatrix m m ℂ).transpose :=
  by rfl

omit [Fintype m] [Fintype n] in
/-- Partial transpose $\tau = t \otimes \mathrm{id}$ on $M_m(\mathbb{C}) \otimes M_n(\mathbb{C})$:
$(\rho^{\tau})_{(i, k), (j, l)} = \rho_{(j, k), (i, l)}$ (line 507). -/
def partialTransposeLeft (ρ : CStarMatrix (m × n) (m × n) ℂ) :
    CStarMatrix (m × n) (m × n) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun p q ↦ ρ (q.1, p.2) (p.1, q.2))

omit [Fintype m] [Fintype n] in
/-- Definitional formula for `partialTransposeLeft`. -/
theorem partialTransposeLeft_def (ρ : CStarMatrix (m × n) (m × n) ℂ) :
    partialTransposeLeft ρ =
      CStarMatrix.ofMatrix (Matrix.of fun p q ↦ ρ (q.1, p.2) (p.1, q.2)) :=
  by rfl

omit [Fintype m] [Fintype n] in
/-- Entrywise evaluation of `partialTransposeLeft`. -/
@[simp, grind =]
theorem partialTransposeLeft_apply (ρ : CStarMatrix (m × n) (m × n) ℂ) (p q : m × n) :
    partialTransposeLeft ρ p q = ρ (q.1, p.2) (p.1, q.2) :=
  by rfl

omit [Fintype m] [Fintype n] in
/-- `partialTransposeLeft` on a Kronecker product is $A^{\mathsf{T}} \otimes B$. -/
@[simp]
theorem partialTransposeLeft_kronCStar (A : CStarMatrix m m ℂ) (B : CStarMatrix n n ℂ) :
    partialTransposeLeft (kronCStar A B) = kronCStar A.transpose B := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [partialTransposeLeft_apply, kronCStar_apply]

omit [Fintype m] [Fintype n] in
/-- `partialTransposeLeft` is additive. -/
@[simp]
theorem partialTransposeLeft_add (ρ σ : CStarMatrix (m × n) (m × n) ℂ) :
    partialTransposeLeft (ρ + σ) = partialTransposeLeft ρ + partialTransposeLeft σ := by
  ext p q; simp

omit [Fintype m] [Fintype n] in
/-- `partialTransposeLeft` commutes with finite sums. -/
@[simp]
theorem partialTransposeLeft_sum {ι : Type*} (s : Finset ι)
    (f : ι → CStarMatrix (m × n) (m × n) ℂ) :
    partialTransposeLeft (∑ i ∈ s, f i) = ∑ i ∈ s, partialTransposeLeft (f i) := by
  ext p q; simp [CStarMatrix.sum_apply]

omit [Fintype m] [Fintype n] in
/-- `partialTransposeLeft` commutes with scalar multiplication. -/
@[simp]
theorem partialTransposeLeft_smul (c : ℂ) (ρ : CStarMatrix (m × n) (m × n) ℂ) :
    partialTransposeLeft (c • ρ) = c • partialTransposeLeft ρ := by
  ext p q; simp

/-- A bipartite matrix $\rho \in M_m(\mathbb{C}) \otimes M_n(\mathbb{C})$ is a
**product state** if $\rho = \rho_A \otimes \rho_B$ with $\rho_A \ge 0$ and $\rho_B \ge 0$
(line 507). -/
def IsProductState (ρ : CStarMatrix (m × n) (m × n) ℂ) : Prop :=
  ∃ (ρ_A : CStarMatrix m m ℂ) (ρ_B : CStarMatrix n n ℂ),
    0 ≤ ρ_A ∧ 0 ≤ ρ_B ∧ ρ = kronCStar ρ_A ρ_B

/-- Unfolding characterization of `IsProductState`. -/
@[simp, grind =]
theorem isProductState_iff (ρ : CStarMatrix (m × n) (m × n) ℂ) :
    IsProductState ρ ↔
      ∃ (ρ_A : CStarMatrix m m ℂ) (ρ_B : CStarMatrix n n ℂ),
        0 ≤ ρ_A ∧ 0 ≤ ρ_B ∧ ρ = kronCStar ρ_A ρ_B :=
  Iff.rfl

/-- A bipartite matrix $\rho \in M_m(\mathbb{C}) \otimes M_n(\mathbb{C})$ is **separable** if it
is a finite convex combination of product states (line 507). -/
def IsSeparable (ρ : CStarMatrix (m × n) (m × n) ℂ) : Prop :=
  ∃ (l : ℕ) (p : Fin l → ℝ) (ρ_A : Fin l → CStarMatrix m m ℂ)
    (ρ_B : Fin l → CStarMatrix n n ℂ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
    (∀ i, 0 ≤ ρ_A i) ∧ (∀ i, 0 ≤ ρ_B i) ∧
    ρ = ∑ i : Fin l, (p i : ℂ) • kronCStar (ρ_A i) (ρ_B i)

/-- Unfolding characterization of `IsSeparable`. -/
@[simp, grind =]
theorem isSeparable_iff (ρ : CStarMatrix (m × n) (m × n) ℂ) :
    IsSeparable ρ ↔
      ∃ (l : ℕ) (p : Fin l → ℝ) (ρ_A : Fin l → CStarMatrix m m ℂ)
        (ρ_B : Fin l → CStarMatrix n n ℂ),
        (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
        (∀ i, 0 ≤ ρ_A i) ∧ (∀ i, 0 ≤ ρ_B i) ∧
        ρ = ∑ i : Fin l, (p i : ℂ) • kronCStar (ρ_A i) (ρ_B i) :=
  Iff.rfl

/-- `IsSeparable` characterizes membership in the real convex hull of `IsProductState`. -/
theorem isSeparable_iff_mem_convexHull (ρ : CStarMatrix (m × n) (m × n) ℂ) :
    IsSeparable ρ ↔
      ρ ∈ convexHull ℝ {σ : CStarMatrix (m × n) (m × n) ℂ | IsProductState σ} := by
  rw [isSeparable_iff, mem_convexHull_iff_exists_fintype]
  constructor
  · rintro ⟨l, p, ρ_A, ρ_B, hp, hsum, hA, hB, rfl⟩
    refine ⟨Fin l, inferInstance, p, fun i ↦ kronCStar (ρ_A i) (ρ_B i),
      hp, hsum, fun i ↦ (isProductState_iff _).mpr ⟨ρ_A i, ρ_B i, hA i, hB i, rfl⟩, ?_⟩
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Complex.coe_smul (p i) (kronCStar (ρ_A i) (ρ_B i))
  · rintro ⟨ι, _, w, z, hw, hsum, hz, rfl⟩
    let e := Fintype.equivFin ι
    let l := Fintype.card ι
    have hprod : ∀ i : Fin l, ∃ ρ_A ρ_B,
        0 ≤ ρ_A ∧ 0 ≤ ρ_B ∧ z (e.symm i) = kronCStar ρ_A ρ_B := fun i ↦
      (isProductState_iff (z (e.symm i))).mp (hz (e.symm i))
    refine ⟨l, fun i ↦ w (e.symm i), fun i ↦ Classical.choose (hprod i),
      fun i ↦ Classical.choose (Classical.choose_spec (hprod i)),
      fun i ↦ hw (e.symm i), ?_,
      fun i ↦ (Classical.choose_spec (Classical.choose_spec (hprod i))).1,
      fun i ↦ (Classical.choose_spec (Classical.choose_spec (hprod i))).2.1, ?_⟩
    · exact (Equiv.sum_comp e.symm w).trans hsum
    · rw [← Equiv.sum_comp e.symm fun x ↦ w x • z x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← (Classical.choose_spec (Classical.choose_spec (hprod i))).2.2]
      exact (Complex.coe_smul (w (e.symm i)) (z (e.symm i))).symm

/-- A finite sum $\sum_k A_k \otimes B_k$ of Kronecker products of positive matrices ($r > 0$)
is separable. -/
theorem isSeparable_of_sum_nonneg {a b : Type*} [Fintype a] [Fintype b]
    {r : ℕ} (hr : 0 < r) (A : Fin r → CStarMatrix a a ℂ) (B : Fin r → CStarMatrix b b ℂ)
    (hA : ∀ k, 0 ≤ A k) (hB : ∀ k, 0 ≤ B k) :
    IsSeparable (∑ k : Fin r, kronCStar (A k) (B k)) := by
  refine ⟨r, fun _ ↦ (1 : ℝ) / r, fun k ↦ (r : ℂ) • A k, B,
    fun _ ↦ by positivity, ?_, fun k ↦ smul_nonneg (by positivity) (hA k), hB, ?_⟩
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hr.ne']
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext p q
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    simp [kronCStar_apply, mul_assoc, hr0]

/-- A bipartite matrix $\rho \in M_m(\mathbb{C}) \otimes M_n(\mathbb{C})$ is **entangled** if
it is not separable (line 507). -/
def IsEntangled (ρ : CStarMatrix (m × n) (m × n) ℂ) : Prop :=
  ¬ IsSeparable ρ

/-- Unfolding characterization of `IsEntangled`. -/
@[simp, grind =]
theorem isEntangled_iff (ρ : CStarMatrix (m × n) (m × n) ℂ) :
    IsEntangled ρ ↔ ¬ IsSeparable ρ :=
  Iff.rfl

/-- A bipartite matrix $\rho \in M_m(\mathbb{C}) \otimes M_n(\mathbb{C})$ is
**positive partial transpose** (PPT) if its partial transpose $\rho^{\tau}$ is positive
(line 507). -/
def IsPPTState (ρ : CStarMatrix (m × n) (m × n) ℂ) : Prop :=
  0 ≤ partialTransposeLeft ρ

/-- Unfolding characterization of `IsPPTState`. -/
@[simp, grind =]
theorem isPPTState_iff (ρ : CStarMatrix (m × n) (m × n) ℂ) :
    IsPPTState ρ ↔ 0 ≤ partialTransposeLeft ρ :=
  Iff.rfl

/-- **Positive partial transpose criterion** (line 507): if a bipartite matrix
$\rho \in M_m(\mathbb{C}) \otimes M_n(\mathbb{C})$ is separable, then $\rho$ is positive partial
transpose. -/
theorem isPPTState_of_isSeparable {ρ : CStarMatrix (m × n) (m × n) ℂ}
    (hsep : IsSeparable ρ) : IsPPTState ρ := by
  rcases hsep with ⟨l, p, ρ_A, ρ_B, hp, _, hA, hB, rfl⟩
  rw [isPPTState_iff, partialTransposeLeft_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [partialTransposeLeft_smul, partialTransposeLeft_kronCStar]
  refine smul_nonneg (ofReal_nonneg_of_nonneg (hp i)) ?_
  exact kronCStar_nonneg ((CStarMatrix.transpose_nonneg_iff (ρ_A i)).mpr (hA i)) (hB i)

/-- A bipartite matrix $\rho \in M_A \otimes M_B$ is a **product $U_A \otimes U_B$-state** if
$\rho = \rho_A \otimes \rho_B$ with $\rho_A$ $U_A$-positive and $\rho_B$ $U_B$-positive
(Definition 5.5(1), line 511). -/
def IsProductUState [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ρ : CStarMatrix (m × n) (m × n) ℂ) : Prop :=
  ∃ (ρ_A : CStarMatrix m m ℂ) (ρ_B : CStarMatrix n n ℂ),
    IsUPositive U_A ρ_A ∧ IsUPositive U_B ρ_B ∧ ρ = kronCStar ρ_A ρ_B

/-- Unfolding characterization of `IsProductUState`. -/
@[simp, grind =]
theorem isProductUState_iff [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ρ : CStarMatrix (m × n) (m × n) ℂ) :
    IsProductUState U_A U_B ρ ↔
      ∃ (ρ_A : CStarMatrix m m ℂ) (ρ_B : CStarMatrix n n ℂ),
        IsUPositive U_A ρ_A ∧ IsUPositive U_B ρ_B ∧ ρ = kronCStar ρ_A ρ_B :=
  Iff.rfl

/-- A bipartite matrix $\rho \in M_A \otimes M_B$ is **$U_A \otimes U_B$-separable** if it is a
convex combination of product $U_A \otimes U_B$-states (Definition 5.5(2), line 512). -/
def IsUSeparable [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ρ : CStarMatrix (m × n) (m × n) ℂ) : Prop :=
  ∃ (l : ℕ) (p : Fin l → ℝ) (ρ_A : Fin l → CStarMatrix m m ℂ)
    (ρ_B : Fin l → CStarMatrix n n ℂ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
    (∀ i, IsUPositive U_A (ρ_A i)) ∧ (∀ i, IsUPositive U_B (ρ_B i)) ∧
    ρ = ∑ i : Fin l, (p i : ℂ) • kronCStar (ρ_A i) (ρ_B i)

/-- Unfolding characterization of `IsUSeparable`. -/
@[simp, grind =]
theorem isUSeparable_iff [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ρ : CStarMatrix (m × n) (m × n) ℂ) :
    IsUSeparable U_A U_B ρ ↔
      ∃ (l : ℕ) (p : Fin l → ℝ) (ρ_A : Fin l → CStarMatrix m m ℂ)
        (ρ_B : Fin l → CStarMatrix n n ℂ),
        (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
        (∀ i, IsUPositive U_A (ρ_A i)) ∧ (∀ i, IsUPositive U_B (ρ_B i)) ∧
        ρ = ∑ i : Fin l, (p i : ℂ) • kronCStar (ρ_A i) (ρ_B i) :=
  Iff.rfl

/-- `IsUSeparable` characterizes membership in the real convex hull of `IsProductUState`. -/
theorem isUSeparable_iff_mem_convexHull [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ρ : CStarMatrix (m × n) (m × n) ℂ) :
    IsUSeparable U_A U_B ρ ↔
      ρ ∈ convexHull ℝ {σ : CStarMatrix (m × n) (m × n) ℂ | IsProductUState U_A U_B σ} := by
  rw [isUSeparable_iff, mem_convexHull_iff_exists_fintype]
  constructor
  · rintro ⟨l, p, ρ_A, ρ_B, hp, hsum, hA, hB, rfl⟩
    refine ⟨Fin l, inferInstance, p, fun i ↦ kronCStar (ρ_A i) (ρ_B i),
      hp, hsum, fun i ↦ (isProductUState_iff U_A U_B _).mpr ⟨ρ_A i, ρ_B i, hA i, hB i, rfl⟩, ?_⟩
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Complex.coe_smul (p i) (kronCStar (ρ_A i) (ρ_B i))
  · rintro ⟨ι, _, w, z, hw, hsum, hz, rfl⟩
    let e := Fintype.equivFin ι
    let l := Fintype.card ι
    have hprod : ∀ i : Fin l, ∃ ρ_A ρ_B,
        IsUPositive U_A ρ_A ∧ IsUPositive U_B ρ_B ∧ z (e.symm i) = kronCStar ρ_A ρ_B := fun i ↦
      (isProductUState_iff U_A U_B (z (e.symm i))).mp (hz (e.symm i))
    refine ⟨l, fun i ↦ w (e.symm i), fun i ↦ Classical.choose (hprod i),
      fun i ↦ Classical.choose (Classical.choose_spec (hprod i)),
      fun i ↦ hw (e.symm i), ?_,
      fun i ↦ (Classical.choose_spec (Classical.choose_spec (hprod i))).1,
      fun i ↦ (Classical.choose_spec (Classical.choose_spec (hprod i))).2.1, ?_⟩
    · exact (Equiv.sum_comp e.symm w).trans hsum
    · rw [← Equiv.sum_comp e.symm fun x ↦ w x • z x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← (Classical.choose_spec (Classical.choose_spec (hprod i))).2.2]
      exact (Complex.coe_smul (w (e.symm i)) (z (e.symm i))).symm

/-- A bipartite matrix $\rho$ is **$U_A \otimes U_B$-entangled** if it is not
$U_A \otimes U_B$-separable (Definition 5.5(3), line 513). -/
def IsUEntangled [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ρ : CStarMatrix (m × n) (m × n) ℂ) : Prop :=
  ¬ IsUSeparable U_A U_B ρ

/-- Unfolding characterization of `IsUEntangled`. -/
@[simp, grind =]
theorem isUEntangled_iff [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ρ : CStarMatrix (m × n) (m × n) ℂ) :
    IsUEntangled U_A U_B ρ ↔ ¬ IsUSeparable U_A U_B ρ :=
  Iff.rfl

/-- A bipartite matrix $\rho \in M_A \otimes M_B$ is **$U_A \otimes U_B$-positive partial
transpose** ($U_A \otimes U_B$-PPT) if $\rho^{\tau}$ is $(U_A^{\mathsf{T}} \otimes U_B)$-positive,
i.e., $(\overline{U_A} \otimes U_B^*) \rho^{\tau} \ge 0$ (Definition 5.5(4), line 514). -/
def IsUPPTState [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ρ : CStarMatrix (m × n) (m × n) ℂ) : Prop :=
  IsUPositive (unitaryKron (unitaryTranspose U_A) U_B) (partialTransposeLeft ρ)

/-- Unfolding characterization of `IsUPPTState`. -/
@[simp, grind =]
theorem isUPPTState_iff [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ρ : CStarMatrix (m × n) (m × n) ℂ) :
    IsUPPTState U_A U_B ρ ↔
      IsUPositive (unitaryKron (unitaryTranspose U_A) U_B) (partialTransposeLeft ρ) :=
  Iff.rfl

/-- $U_A \otimes U_B$-separability is equivalent to ordinary separability of
$(U_A^* \otimes U_B^*) \rho$. -/
theorem isUSeparable_iff_isSeparable_mul [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ρ : CStarMatrix (m × n) (m × n) ℂ) :
    IsUSeparable U_A U_B ρ ↔
      IsSeparable (star (unitaryKron U_A U_B : CStarMatrix (m × n) (m × n) ℂ) * ρ) := by
  constructor
  · rintro ⟨l, p, ρ_A, ρ_B, hp, hsum, hA, hB, rfl⟩
    refine ⟨l, p, fun i ↦ star (U_A : CStarMatrix m m ℂ) * ρ_A i,
      fun i ↦ star (U_B : CStarMatrix n n ℂ) * ρ_B i, hp, hsum,
      fun i ↦ (isUPositive_iff U_A (ρ_A i)).mp (hA i),
      fun i ↦ (isUPositive_iff U_B (ρ_B i)).mp (hB i), ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_smul_comm, coe_unitaryKron, star_kronCStar, kronCStar_mul]
  · rintro ⟨l, p, σ_A, σ_B, hp, hsum, hA, hB, hρ⟩
    refine ⟨l, p, fun i ↦ (U_A : CStarMatrix m m ℂ) * σ_A i,
      fun i ↦ (U_B : CStarMatrix n n ℂ) * σ_B i, hp, hsum,
      fun i ↦ by rw [isUPositive_iff, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]; exact hA i,
      fun i ↦ by rw [isUPositive_iff, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]; exact hB i,
      ?_⟩
    have hmul :=
      congrArg (fun M ↦ (unitaryKron U_A U_B : CStarMatrix (m × n) (m × n) ℂ) * M) hρ
    rw [← mul_assoc, Unitary.mul_star_self_of_mem (unitaryKron U_A U_B).2, one_mul,
      Finset.mul_sum] at hmul
    rw [hmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_smul_comm, coe_unitaryKron, kronCStar_mul]

/-- **Proposition 5.7 ($U$-PPT criterion, lines 517–529)**: if a bipartite matrix
$\rho \in M_A \otimes M_B$ is $U_A \otimes U_B$-separable, then $\rho$ is
$U_A \otimes U_B$-positive partial transpose. -/
theorem isUPPTState_of_isUSeparable [DecidableEq m] [DecidableEq n]
    {U_A : unitary (CStarMatrix m m ℂ)} {U_B : unitary (CStarMatrix n n ℂ)}
    {ρ : CStarMatrix (m × n) (m × n) ℂ} (hsep : IsUSeparable U_A U_B ρ) :
    IsUPPTState U_A U_B ρ := by
  rcases hsep with ⟨l, p, ρ_A, ρ_B, hp, _, hA, hB, rfl⟩
  rw [isUPPTState_iff, isUPositive_iff, partialTransposeLeft_sum, Finset.mul_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [partialTransposeLeft_smul, partialTransposeLeft_kronCStar, mul_smul_comm]
  refine smul_nonneg (ofReal_nonneg_of_nonneg (hp i)) ?_
  rw [coe_unitaryKron, star_kronCStar, kronCStar_mul, coe_unitaryTranspose]
  have hAt : 0 ≤ star (U_A : CStarMatrix m m ℂ).transpose * (ρ_A i).transpose := by
    set P : CStarMatrix m m ℂ := star (U_A : CStarMatrix m m ℂ) * ρ_A i
    have hP : 0 ≤ P := (isUPositive_iff U_A (ρ_A i)).mp (hA i)
    have hρA : ρ_A i = (U_A : CStarMatrix m m ℂ) * P := by
      simp only [P, ← mul_assoc, Unitary.mul_star_self_of_mem U_A.2, one_mul]
    have hPt : 0 ≤ P.transpose := (CStarMatrix.transpose_nonneg_iff P).mpr hP
    have hfac : star (U_A : CStarMatrix m m ℂ).transpose * (ρ_A i).transpose =
        star (U_A : CStarMatrix m m ℂ).transpose * P.transpose *
          (U_A : CStarMatrix m m ℂ).transpose := by
      rw [hρA]
      have htrans_mul : ((U_A : CStarMatrix m m ℂ) * P).transpose =
          P.transpose * (U_A : CStarMatrix m m ℂ).transpose := by
        ext a b
        simp only [CStarMatrix.transpose_apply, CStarMatrix.mul_apply]
        exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      rw [htrans_mul, mul_assoc]
    rw [hfac]
    obtain ⟨Q, hQ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hPt
    rw [hQ]
    have hsq : star (U_A : CStarMatrix m m ℂ).transpose * (star Q * Q) *
        (U_A : CStarMatrix m m ℂ).transpose =
        star (Q * (U_A : CStarMatrix m m ℂ).transpose) *
          (Q * (U_A : CStarMatrix m m ℂ).transpose) := by
      simp only [star_mul, mul_assoc]
    rw [hsq]
    exact star_mul_self_nonneg _
  exact kronCStar_nonneg hAt ((isUPositive_iff U_B (ρ_B i)).mp (hB i))

/-- General $U$-PPT reduction: $(U_A \otimes U_B) C$ is $(U_A \otimes U_B)$-PPT if and only if
$C^{\tau} \ge 0$. -/
theorem isUPPTState_unitaryKron_mul_iff [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (C : CStarMatrix (m × n) (m × n) ℂ) :
    IsUPPTState U_A U_B
      ((unitaryKron U_A U_B : CStarMatrix (m × n) (m × n) ℂ) * C) ↔
      0 ≤ partialTransposeLeft C := by
  let W : unitary (CStarMatrix (m × n) (m × n) ℂ) := unitaryKron (unitaryTranspose U_A) 1
  have hid :
      star (unitaryKron (unitaryTranspose U_A) U_B : CStarMatrix (m × n) (m × n) ℂ) *
          partialTransposeLeft
            ((unitaryKron U_A U_B : CStarMatrix (m × n) (m × n) ℂ) * C) =
        star (W : CStarMatrix (m × n) (m × n) ℂ) * partialTransposeLeft C *
          (W : CStarMatrix (m × n) (m × n) ℂ) := by
    ext ⟨i, a⟩ ⟨j, l⟩
    have hUB : ∀ y : n,
        ∑ k : n, star ((U_B : CStarMatrix n n ℂ) k a) * (U_B : CStarMatrix n n ℂ) k y =
          if a = y then 1 else 0 := fun y ↦ by
      have h := congrArg (fun M : CStarMatrix n n ℂ ↦ M a y) (Unitary.coe_star_mul_self U_B)
      simpa [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.one_apply] using h
    have hlhs :
        (star (unitaryKron (unitaryTranspose U_A) U_B : CStarMatrix (m × n) (m × n) ℂ) *
            partialTransposeLeft
              ((unitaryKron U_A U_B : CStarMatrix (m × n) (m × n) ℂ) * C)) (i, a) (j, l) =
          ∑ r : m, ∑ x : m,
            star ((U_A : CStarMatrix m m ℂ) i r) * C (x, a) (r, l) *
              (U_A : CStarMatrix m m ℂ) j x := by
      rw [CStarMatrix.mul_apply, Fintype.sum_prod_type]
      have hterm : ∀ (r : m) (k : n),
          (star (unitaryKron (unitaryTranspose U_A) U_B :
              CStarMatrix (m × n) (m × n) ℂ)) (i, a) (r, k) *
              partialTransposeLeft
                ((unitaryKron U_A U_B : CStarMatrix (m × n) (m × n) ℂ) * C) (r, k) (j, l) =
            ∑ x : m, ∑ y : n,
              star ((U_A : CStarMatrix m m ℂ) i r) * (U_A : CStarMatrix m m ℂ) j x *
                C (x, y) (r, l) *
                (star ((U_B : CStarMatrix n n ℂ) k a) * (U_B : CStarMatrix n n ℂ) k y) := by
        intro r k
        simp only [coe_unitaryKron, kronCStar_apply, coe_unitaryTranspose, CStarMatrix.star_apply,
          CStarMatrix.transpose_apply, partialTransposeLeft_apply, CStarMatrix.mul_apply,
          Fintype.sum_prod_type, Finset.mul_sum, star_mul']
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        ring
      simp_rw [hterm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      have hcollapse :
          (∑ y : n, ∑ k : n,
              star ((U_A : CStarMatrix m m ℂ) i r) * (U_A : CStarMatrix m m ℂ) j x *
                C (x, y) (r, l) *
                (star ((U_B : CStarMatrix n n ℂ) k a) * (U_B : CStarMatrix n n ℂ) k y)) =
            star ((U_A : CStarMatrix m m ℂ) i r) * C (x, a) (r, l) *
              (U_A : CStarMatrix m m ℂ) j x := by
        have h1 : ∀ y : n,
            (∑ k : n,
                star ((U_A : CStarMatrix m m ℂ) i r) * (U_A : CStarMatrix m m ℂ) j x *
                  C (x, y) (r, l) *
                  (star ((U_B : CStarMatrix n n ℂ) k a) * (U_B : CStarMatrix n n ℂ) k y)) =
              (star ((U_A : CStarMatrix m m ℂ) i r) * (U_A : CStarMatrix m m ℂ) j x *
                C (x, y) (r, l)) * (if a = y then 1 else 0) := fun y ↦ by
          rw [← Finset.mul_sum, hUB y]
        simp_rw [h1]
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, mul_one]
          ring
        · intro y _ hya; simp [hya.symm]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      exact hcollapse
    have hrhs :
        (star (W : CStarMatrix (m × n) (m × n) ℂ) * partialTransposeLeft C *
            (W : CStarMatrix (m × n) (m × n) ℂ)) (i, a) (j, l) =
          ∑ r : m, ∑ x : m,
            star ((U_A : CStarMatrix m m ℂ) i r) * C (x, a) (r, l) *
              (U_A : CStarMatrix m m ℂ) j x := by
      rw [CStarMatrix.mul_apply, Fintype.sum_prod_type]
      have hinner : ∀ (x : m) (u : n),
          (star (W : CStarMatrix (m × n) (m × n) ℂ) * partialTransposeLeft C) (i, a) (x, u) *
              (W : CStarMatrix (m × n) (m × n) ℂ) (x, u) (j, l) =
            (∑ r : m,
                star ((U_A : CStarMatrix m m ℂ) i r) * C (x, a) (r, u) *
                  (U_A : CStarMatrix m m ℂ) j x) *
              (if u = l then 1 else 0) := fun x u ↦ by
        rw [CStarMatrix.mul_apply, Fintype.sum_prod_type]
        have hmid :
            (∑ r : m, ∑ v : n,
                (star (W : CStarMatrix (m × n) (m × n) ℂ)) (i, a) (r, v) *
                  partialTransposeLeft C (r, v) (x, u)) =
              ∑ r : m, star ((U_A : CStarMatrix m m ℂ) i r) * C (x, a) (r, u) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_eq_single a]
          · simp [W, coe_unitaryKron, kronCStar_apply, coe_unitaryTranspose,
              CStarMatrix.star_apply, CStarMatrix.transpose_apply, OneMemClass.coe_one,
              partialTransposeLeft_apply]
          · intro v _ hva
            simp [W, coe_unitaryKron, kronCStar_apply, OneMemClass.coe_one, hva.symm]
          · intro ha; exact (ha (Finset.mem_univ a)).elim
        rw [hmid, Finset.sum_mul]
        have hW : (W : CStarMatrix (m × n) (m × n) ℂ) (x, u) (j, l) =
            (U_A : CStarMatrix m m ℂ) j x * (if u = l then 1 else 0) := by
          simp [W, coe_unitaryKron, kronCStar_apply, coe_unitaryTranspose,
            CStarMatrix.transpose_apply, OneMemClass.coe_one, CStarMatrix.one_apply]
        rw [hW]
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
      simp_rw [hinner]
      have hcollapse2 : ∀ x : m,
          (∑ u : n,
              (∑ r : m,
                  star ((U_A : CStarMatrix m m ℂ) i r) * C (x, a) (r, u) *
                    (U_A : CStarMatrix m m ℂ) j x) *
                (if u = l then 1 else 0)) =
            ∑ r : m,
              star ((U_A : CStarMatrix m m ℂ) i r) * C (x, a) (r, l) *
                (U_A : CStarMatrix m m ℂ) j x := fun x ↦ by
        rw [Finset.sum_eq_single l]
        · simp
        · intro u _ hul; simp [hul]
        · intro hl; exact (hl (Finset.mem_univ l)).elim
      simp_rw [hcollapse2]
      exact Finset.sum_comm
    exact hlhs.trans hrhs.symm
  have hconj (M : CStarMatrix (m × n) (m × n) ℂ) :
      0 ≤ star (W : CStarMatrix (m × n) (m × n) ℂ) * M *
          (W : CStarMatrix (m × n) (m × n) ℂ) ↔
        0 ≤ M := by
    constructor
    · intro hM
      obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
      have hM_eq : M =
          star (R * star (W : CStarMatrix (m × n) (m × n) ℂ)) *
            (R * star (W : CStarMatrix (m × n) (m × n) ℂ)) := by
        calc
          M = (W : CStarMatrix (m × n) (m × n) ℂ) *
                (star (W : CStarMatrix (m × n) (m × n) ℂ) * M *
                  (W : CStarMatrix (m × n) (m × n) ℂ)) *
                star (W : CStarMatrix (m × n) (m × n) ℂ) := by
              simp only [mul_assoc, Unitary.mul_star_self_of_mem W.2, mul_one]
              rw [← mul_assoc, Unitary.mul_star_self_of_mem W.2, one_mul]
          _ = (W : CStarMatrix (m × n) (m × n) ℂ) * (star R * R) *
                star (W : CStarMatrix (m × n) (m × n) ℂ) := by rw [hR]
          _ = star (R * star (W : CStarMatrix (m × n) (m × n) ℂ)) *
                (R * star (W : CStarMatrix (m × n) (m × n) ℂ)) := by
              simp only [star_mul, star_star, mul_assoc]
      rw [hM_eq]
      exact star_mul_self_nonneg _
    · intro hM
      obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
      have hsq :
          star (W : CStarMatrix (m × n) (m × n) ℂ) * (star R * R) *
              (W : CStarMatrix (m × n) (m × n) ℂ) =
            star (R * (W : CStarMatrix (m × n) (m × n) ℂ)) *
              (R * (W : CStarMatrix (m × n) (m × n) ℂ)) := by
        simp only [star_mul, mul_assoc]
      rw [hsq]
      exact star_mul_self_nonneg _
  rw [isUPPTState_iff, isUPositive_iff, hid]
  exact hconj (partialTransposeLeft C)

end ChannelsAndStates

end Mat

end Papers.arxiv_2404_18160
