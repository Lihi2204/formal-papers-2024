module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yin Mo, Lei Zhang, Yu-Ao Chen, Yingjian
   Liu, Tengxiang Lin, Xin Wang, "Parameterized quantum comb and simpler circuits for reversing
   unknown qubit-unitary operations", arXiv:2403.03761 (v2), https://arxiv.org/abs/2403.03761,
   DOI: https://doi.org/10.1038/s41534-025-00979-1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.CombChoi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.SU2.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.Topology.Instances.Matrix

/-!
# Parameterized Quantum Comb (PQComb) Framework and Haar Performance Operators

This module formalizes Section 2.1 (Eq. (1)–(4)) and Section 2.2 (Eq. (5)–(6)) of Mo, Zhang,
Chen, Liu, Lin, and Wang, *"Parameterized quantum comb and simpler circuits for reversing unknown
qubit-unitary operations"* (`arXiv:2403.03761v2`):

1. **Parameterized quantum combs (Eq. (1))**: `ParameterizedComb`, modeling an $m$-slot
   sequential quantum comb whose teeth vary over a parameter space `Θ`.
2. **Process-based and comb-based loss functions (Eq. (2)–(4))**: `choiInnerSimilarity`,
   `processFidelity`, `processLoss`, `combLoss`, `avgPerformanceOp`, the link-product similarity
   identities `choiInnerSimilarity_eq_trace_performanceTensor` and
   `processFidelity_eq_trace_performanceTensor`, and the equivalence `processLoss_eq_combLoss`
   (together with unconditional specializations `processLoss_choiInner_eq_combLoss` and
   `processLoss_fidelity_eq_combLoss`).
3. **Unitary inversion performance operators (Eq. (5)–(6))**: `unitaryInversionPerfOp` (with
   tensor-product evaluation, positivity, global-phase invariance, and continuity/integrability on
   both `TauCeti.SU2` and `Matrix.unitaryGroup (Fin 2) ℂ`), the Haar-averaged performance
   operator `haarInversionPerfOp`, the Monte Carlo empirical performance operator
   `empiricalInversionPerfOp`, and exact pairing theorems when a comb implements `U⁻¹`.
4. **Non-vacuity check**: `demoRXComb`, an explicit `1`-slot parameterized qubit comb realizing
   `QuantumChannel.id (Fin 2)` at `θ = 0` with zero loss and unit loss at `θ = Real.pi`.

All declarations live in `namespace Papers.«arxiv-2403.03761»` under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_03761

open MeasureTheory QuantumInformation
open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

universe u v w

/-! ### 1. Parameterized quantum combs (Eq. (1)) -/

section ParameterizedComb

/-- A parameterized $m$-slot sequential quantum comb indexed by parameter space `Θ` (Eq. (1)). -/
abbrev ParameterizedComb (Θ : Type w) (m : ℕ) (P F : Type u) (I O : Fin m → Type u)
    (Aux : Fin (m + 2) → Type v) [Fintype P] [Fintype F]
    [∀ k, Fintype (I k)] [∀ k, Fintype (O k)] [∀ k, Fintype (Aux k)] : Type _ :=
  Θ → SequentialComb m P F I O Aux

end ParameterizedComb

/-! ### 2. Process similarity, fidelity, and loss functions (Eq. (2)–(4)) -/

section SimilarityAndLoss

/-- Unnormalized Hilbert–Schmidt Choi similarity $\mathrm{Tr}[J_{\Phi} J_{\Psi}]$ between
two quantum channels `Φ, Ψ : QuantumChannel P F`, real-valued by positivity of the Choi
matrices. -/
def choiInnerSimilarity {P F : Type*} [Fintype P] [Fintype F] [DecidableEq P]
    (Φ Ψ : QuantumChannel P F) : ℝ :=
  (CStarMatrix.trace (choiMatrixFlat Φ * choiMatrixFlat Ψ)).re

/-- Definitional unfolding of `choiInnerSimilarity`. -/
theorem choiInnerSimilarity_def {P F : Type*} [Fintype P] [Fintype F] [DecidableEq P]
    (Φ Ψ : QuantumChannel P F) :
    choiInnerSimilarity Φ Ψ =
      (CStarMatrix.trace (choiMatrixFlat Φ * choiMatrixFlat Ψ)).re := by rfl

/-- `choiInnerSimilarity` is nonnegative for all quantum channels `Φ` and `Ψ`. -/
theorem choiInnerSimilarity_nonneg {P F : Type*} [Fintype P] [Fintype F] [DecidableEq P]
    (Φ Ψ : QuantumChannel P F) : 0 ≤ choiInnerSimilarity Φ Ψ :=
  (Complex.nonneg_iff.mp
    (CStarMatrix.trace_mul_nonneg (choiMatrixFlat_nonneg Φ) (choiMatrixFlat_nonneg Ψ))).1

/-- Coercing `choiInnerSimilarity Φ Ψ` back to `ℂ` recovers the full complex trace
`CStarMatrix.trace (choiMatrixFlat Φ * choiMatrixFlat Ψ)`. -/
theorem ofReal_choiInnerSimilarity {P F : Type*} [Fintype P] [Fintype F] [DecidableEq P]
    (Φ Ψ : QuantumChannel P F) :
    (choiInnerSimilarity Φ Ψ : ℂ) =
      CStarMatrix.trace (choiMatrixFlat Φ * choiMatrixFlat Ψ) := by
  have him := (Complex.nonneg_iff.mp
    (CStarMatrix.trace_mul_nonneg (choiMatrixFlat_nonneg Φ) (choiMatrixFlat_nonneg Ψ))).2
  exact Complex.ext rfl him

/-- `choiInnerSimilarity` is symmetric in its two channel arguments. -/
theorem choiInnerSimilarity_comm {P F : Type*} [Fintype P] [Fintype F] [DecidableEq P]
    (Φ Ψ : QuantumChannel P F) : choiInnerSimilarity Φ Ψ = choiInnerSimilarity Ψ Φ := by
  rw [choiInnerSimilarity_def, choiInnerSimilarity_def, CStarMatrix.trace_mul_comm]

/-- Trace inner product of rank-one Choi projectors `choiVecProj U` and `choiVecProj V` equals
`Matrix.trace (Vᴴ * U) * Matrix.trace (Uᴴ * V)`. -/
theorem trace_choiVecProj_mul_choiVecProj {P F : Type*} [Fintype P] [Fintype F]
    (U V : Matrix F P ℂ) :
    CStarMatrix.trace (choiVecProj U * choiVecProj V) =
      (Vᴴ * U).trace * (Uᴴ * V).trace := by
  simp only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
    CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply, choiVecProj_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  have hL :
      (∑ i : P, ∑ j : F, ∑ k : P, ∑ l : F,
          U j i * star (U l k) * (V l k * star (V j i))) =
        (∑ i : P, ∑ j : F, star (V j i) * U j i) *
          ∑ k : P, ∑ l : F, star (U l k) * V l k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hL]

/-- Self-pairing trace `CStarMatrix.trace (choiVecProj U * choiVecProj U)` equals
`(Fintype.card P : ℂ) ^ 2` for any unitary matrix `U ∈ Matrix.unitaryGroup P ℂ`. -/
theorem trace_choiVecProj_mul_self_of_unitary {P : Type*} [Fintype P] [DecidableEq P]
    (U : Matrix P P ℂ) (hU : U ∈ Matrix.unitaryGroup P ℂ) :
    CStarMatrix.trace (choiVecProj U * choiVecProj U) = (Fintype.card P : ℂ) ^ 2 := by
  have hu : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [trace_choiVecProj_mul_choiVecProj, hu, Matrix.trace_one, sq]

/-- Exact Hilbert–Schmidt Choi similarity between two unitary channels `ofUnitary U` and
`ofUnitary V`. -/
theorem choiInnerSimilarity_ofUnitary {P : Type*} [Fintype P] [DecidableEq P]
    (U V : Matrix P P ℂ) (hU : U ∈ Matrix.unitaryGroup P ℂ)
    (hV : V ∈ Matrix.unitaryGroup P ℂ) :
    choiInnerSimilarity (QuantumChannel.ofUnitary U hU) (QuantumChannel.ofUnitary V hV) =
      Complex.normSq (Uᴴ * V).trace := by
  rw [choiInnerSimilarity_def, choiMatrixFlat_ofUnitary, choiMatrixFlat_ofUnitary,
    trace_choiVecProj_mul_choiVecProj]
  have hstar : (Vᴴ * U).trace = star (Uᴴ * V).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [hstar, RCLike.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]
  norm_cast

/-- Self-similarity of a unitary channel `QuantumChannel.ofUnitary U hU` equals
`(Fintype.card P : ℝ) ^ 2`. -/
theorem choiInnerSimilarity_ofUnitary_self {P : Type*} [Fintype P] [DecidableEq P]
    (U : Matrix P P ℂ) (hU : U ∈ Matrix.unitaryGroup P ℂ) :
    choiInnerSimilarity (QuantumChannel.ofUnitary U hU) (QuantumChannel.ofUnitary U hU) =
      (Fintype.card P : ℝ) ^ 2 := by
  rw [choiInnerSimilarity_def, choiMatrixFlat_ofUnitary,
    trace_choiVecProj_mul_self_of_unitary U hU]
  norm_cast

/-- Normalized process fidelity $((|P|^2)^{-1}) \mathrm{Tr}[J_{\Phi} J_{\Psi}]$ between
quantum channels `Φ, Ψ : QuantumChannel P F`. -/
def processFidelity {P F : Type*} [Fintype P] [Fintype F] [DecidableEq P]
    (Φ Ψ : QuantumChannel P F) : ℝ :=
  ((Fintype.card P : ℝ) ^ 2)⁻¹ * choiInnerSimilarity Φ Ψ

/-- Definitional unfolding of `processFidelity`. -/
theorem processFidelity_def {P F : Type*} [Fintype P] [Fintype F] [DecidableEq P]
    (Φ Ψ : QuantumChannel P F) :
    processFidelity Φ Ψ = ((Fintype.card P : ℝ) ^ 2)⁻¹ * choiInnerSimilarity Φ Ψ := by rfl

/-- `processFidelity` is nonnegative for all quantum channels `Φ` and `Ψ`. -/
theorem processFidelity_nonneg {P F : Type*} [Fintype P] [Fintype F] [DecidableEq P]
    (Φ Ψ : QuantumChannel P F) : 0 ≤ processFidelity Φ Ψ :=
  mul_nonneg (by positivity) (choiInnerSimilarity_nonneg Φ Ψ)

/-- `processFidelity` is symmetric in its two channel arguments. -/
theorem processFidelity_comm {P F : Type*} [Fintype P] [Fintype F] [DecidableEq P]
    (Φ Ψ : QuantumChannel P F) : processFidelity Φ Ψ = processFidelity Ψ Φ := by
  simp only [processFidelity_def, choiInnerSimilarity_comm]

/-- Normalized process fidelity of a unitary channel with itself equals `1` whenever
`Nonempty P`. -/
theorem processFidelity_ofUnitary_self {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P]
    (U : Matrix P P ℂ) (hU : U ∈ Matrix.unitaryGroup P ℂ) :
    processFidelity (QuantumChannel.ofUnitary U hU) (QuantumChannel.ofUnitary U hU) = 1 := by
  rw [processFidelity_def, choiInnerSimilarity_ofUnitary_self]
  have hcard : (Fintype.card P : ℝ) ^ 2 ≠ 0 := by positivity
  exact inv_mul_cancel₀ hcard

/-- Process-based empirical loss function (Eq. (2)):
$$\mathcal{L}_p(\theta) = 1 - \frac{1}{N} \sum_{j=1}^N
\mathcal{S}(\widehat{\mathcal{N}}_{j,\mathrm{out}}(\theta), \mathcal{N}_{j,\mathrm{out}}).$$ -/
def processLoss {Θ : Type w} {m : ℕ} {P F : Type u} {I O : Fin m → Type u}
    {Aux : Fin (m + 2) → Type v} [Fintype P] [Fintype F]
    [∀ k, Fintype (I k)] [∀ k, Fintype (O k)] [∀ k, Fintype (Aux k)]
    (comb : ParameterizedComb Θ m P F I O Aux)
    (S : QuantumChannel P F → QuantumChannel P F → ℝ)
    {N : ℕ} (slotSamples : Fin N → ∀ j : Fin m, QuantumChannel (I j) (O j))
    (targetSamples : Fin N → QuantumChannel P F) (θ : Θ) : ℝ :=
  1 - (N : ℝ)⁻¹ * ∑ j : Fin N, S ((comb θ).eval (slotSamples j)) (targetSamples j)

/-- Definitional unfolding of `processLoss`. -/
theorem processLoss_def {Θ : Type w} {m : ℕ} {P F : Type u} {I O : Fin m → Type u}
    {Aux : Fin (m + 2) → Type v} [Fintype P] [Fintype F]
    [∀ k, Fintype (I k)] [∀ k, Fintype (O k)] [∀ k, Fintype (Aux k)]
    (comb : ParameterizedComb Θ m P F I O Aux)
    (S : QuantumChannel P F → QuantumChannel P F → ℝ)
    {N : ℕ} (slotSamples : Fin N → ∀ j : Fin m, QuantumChannel (I j) (O j))
    (targetSamples : Fin N → QuantumChannel P F) (θ : Θ) :
    processLoss comb S slotSamples targetSamples θ =
      1 - (N : ℝ)⁻¹ * ∑ j : Fin N, S ((comb θ).eval (slotSamples j)) (targetSamples j) := by
  rfl

/-- Comb-based loss function (Eq. (4)):
$\mathcal{L}_c(\theta) = 1 - \mathrm{Re}\,\mathrm{Tr}[C_{\mathbf{V}}(\theta) \Omega]$. -/
def combLoss {Θ : Type w} {m : ℕ} {P F : Type u} {I O : Fin m → Type u}
    {Aux : Fin (m + 2) → Type v} [Fintype P] [Fintype F]
    [∀ k, Fintype (I k)] [∀ k, Fintype (O k)] [∀ k, Fintype (Aux k)]
    (comb : ParameterizedComb Θ m P F I O Aux)
    (Ω : CStarMatrix (CombWire m P F I O) (CombWire m P F I O) ℂ) (θ : Θ) : ℝ :=
  1 - (CStarMatrix.trace ((comb θ).choiOperator * Ω)).re

/-- Definitional unfolding of `combLoss`. -/
theorem combLoss_def {Θ : Type w} {m : ℕ} {P F : Type u} {I O : Fin m → Type u}
    {Aux : Fin (m + 2) → Type v} [Fintype P] [Fintype F]
    [∀ k, Fintype (I k)] [∀ k, Fintype (O k)] [∀ k, Fintype (Aux k)]
    (comb : ParameterizedComb Θ m P F I O Aux)
    (Ω : CStarMatrix (CombWire m P F I O) (CombWire m P F I O) ℂ) (θ : Θ) :
    combLoss comb Ω θ = 1 - (CStarMatrix.trace ((comb θ).choiOperator * Ω)).re := by rfl

/-- Empirical average performance operator $\Omega = \frac{1}{N} \sum_{j=1}^N \Omega_j$ in
Eq. (4) (taking value `0` at `N = 0` via `0⁻¹ = 0`). -/
def avgPerformanceOp {W : Type*} {N : ℕ}
    (Ω : Fin N → CStarMatrix W W ℂ) : CStarMatrix W W ℂ :=
  (N : ℂ)⁻¹ • ∑ j : Fin N, Ω j

/-- Definitional unfolding of `avgPerformanceOp`. -/
theorem avgPerformanceOp_def {W : Type*} {N : ℕ} (Ω : Fin N → CStarMatrix W W ℂ) :
    avgPerformanceOp Ω = (N : ℂ)⁻¹ • ∑ j : Fin N, Ω j := by rfl

/-- Entrywise evaluation of `avgPerformanceOp`. -/
@[simp, grind =]
theorem avgPerformanceOp_apply {W : Type*} {N : ℕ} (Ω : Fin N → CStarMatrix W W ℂ)
    (w₁ w₂ : W) :
    avgPerformanceOp Ω w₁ w₂ = (N : ℂ)⁻¹ * ∑ j : Fin N, Ω j w₁ w₂ := by
  rw [avgPerformanceOp_def, CStarMatrix.smul_apply, smul_eq_mul]
  congr 1
  induction (Finset.univ : Finset (Fin N)) using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    rw [← ih]
    simp

/-- `avgPerformanceOp Ω` is positive whenever every sample performance operator `Ω j` is
positive. -/
theorem avgPerformanceOp_nonneg {W : Type*} [Fintype W] {N : ℕ}
    (Ω : Fin N → CStarMatrix W W ℂ) (hΩ : ∀ j : Fin N, 0 ≤ Ω j) :
    0 ≤ avgPerformanceOp Ω := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro x
  have hterm : ∀ k : Fin N, 0 ≤ ∑ i : W, ∑ j : W, star (x i) * Ω k i j * x j :=
    fun k ↦ CStarMatrix.nonneg_iff_forall_sum_nonneg.mp (hΩ k) x
  have hsum :
      (∑ i : W, ∑ j : W, star (x i) * avgPerformanceOp Ω i j * x j) =
        ((N : ℝ)⁻¹ : ℂ) * ∑ k : Fin N, ∑ i : W, ∑ j : W, star (x i) * Ω k i j * x j := by
    let e : (W × W × Fin N) ≃ (Fin N × W × W) :=
      { toFun := fun ⟨i, j, k⟩ ↦ ⟨k, i, j⟩
        invFun := fun ⟨k, i, j⟩ ↦ ⟨i, j, k⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    have hL :
        (∑ i : W, ∑ j : W, star (x i) * avgPerformanceOp Ω i j * x j) =
          ∑ r : W × W × Fin N,
            star (x r.1) * (((N : ℝ)⁻¹ : ℂ) * Ω r.2.2 r.1 r.2.1) * x r.2.1 := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [avgPerformanceOp_apply, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    have hR :
        ((N : ℝ)⁻¹ : ℂ) * ∑ k : Fin N, ∑ i : W, ∑ j : W, star (x i) * Ω k i j * x j =
          ∑ r : Fin N × W × W,
            star (x r.2.1) * (((N : ℝ)⁻¹ : ℂ) * Ω r.1 r.2.1 r.2.2) * x r.2.2 := by
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hL, hR]
    exact Fintype.sum_equiv e _ _ fun ⟨_, _, _⟩ ↦ rfl
  rw [hsum]
  have hnonneg : (0 : ℂ) ≤ ((N : ℝ)⁻¹ : ℂ) :=
    Complex.nonneg_iff.mpr ⟨by simp, by simp⟩
  exact mul_nonneg hnonneg (Finset.sum_nonneg fun k _ ↦ hterm k)

/-- Eq. (3) for `choiInnerSimilarity`: pairing `c.choiOperator` with `performanceTensor
(choiMatrixFlat target) slots` computes the Hilbert–Schmidt Choi similarity. -/
theorem choiInnerSimilarity_eq_trace_performanceTensor
    {m : ℕ} {P F : Type u} {I O : Fin m → Type u} {Aux : Fin (m + 2) → Type v}
    [Fintype P] [Fintype F] [∀ k, Fintype (I k)] [∀ k, Fintype (O k)] [∀ k, Fintype (Aux k)]
    [DecidableEq P] [∀ k, DecidableEq (I k)]
    (c : SequentialComb m P F I O Aux)
    (slots : ∀ j : Fin m, QuantumChannel (I j) (O j))
    (target : QuantumChannel P F) :
    choiInnerSimilarity (c.eval slots) target =
      (CStarMatrix.trace
        (c.choiOperator * performanceTensor (choiMatrixFlat target) slots)).re := by
  rw [choiInnerSimilarity_def, c.trace_choiOperator_mul_performanceTensor]

/-- Eq. (3) for `processFidelity`: normalizing `performanceTensor (choiMatrixFlat target) slots`
by `(|P| ^ 2)⁻¹` gives the process fidelity via link-product trace. -/
theorem processFidelity_eq_trace_performanceTensor
    {m : ℕ} {P F : Type u} {I O : Fin m → Type u} {Aux : Fin (m + 2) → Type v}
    [Fintype P] [Fintype F] [∀ k, Fintype (I k)] [∀ k, Fintype (O k)] [∀ k, Fintype (Aux k)]
    [DecidableEq P] [∀ k, DecidableEq (I k)]
    (c : SequentialComb m P F I O Aux)
    (slots : ∀ j : Fin m, QuantumChannel (I j) (O j))
    (target : QuantumChannel P F) :
    processFidelity (c.eval slots) target =
      (CStarMatrix.trace (c.choiOperator *
        (((Fintype.card P : ℂ) ^ 2)⁻¹ •
          performanceTensor (choiMatrixFlat target) slots))).re := by
  rw [processFidelity_def, choiInnerSimilarity_eq_trace_performanceTensor,
    mul_smul_comm, CStarMatrix.trace_smul, smul_eq_mul]
  have hcast : ((Fintype.card P : ℂ) ^ 2)⁻¹ = ((((Fintype.card P : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.re_ofReal_mul]

/-- General equivalence between process-based loss (Eq. (2)) and comb-based loss (Eq. (4))
whenever the similarity function satisfies Eq. (3) on each sample. -/
theorem processLoss_eq_combLoss {Θ : Type w} {m : ℕ} {P F : Type u} {I O : Fin m → Type u}
    {Aux : Fin (m + 2) → Type v} [Fintype P] [Fintype F]
    [∀ k, Fintype (I k)] [∀ k, Fintype (O k)] [∀ k, Fintype (Aux k)]
    (comb : ParameterizedComb Θ m P F I O Aux)
    (S : QuantumChannel P F → QuantumChannel P F → ℝ)
    {N : ℕ} (slotSamples : Fin N → ∀ j : Fin m, QuantumChannel (I j) (O j))
    (targetSamples : Fin N → QuantumChannel P F)
    (Ω : Fin N → CStarMatrix (CombWire m P F I O) (CombWire m P F I O) ℂ)
    (θ : Θ)
    (hS : ∀ j : Fin N, S ((comb θ).eval (slotSamples j)) (targetSamples j) =
      (CStarMatrix.trace ((comb θ).choiOperator * Ω j)).re) :
    processLoss comb S slotSamples targetSamples θ =
      combLoss comb (avgPerformanceOp Ω) θ := by
  rw [processLoss_def, combLoss_def, avgPerformanceOp_def]
  congr 1
  have htr :
      CStarMatrix.trace ((comb θ).choiOperator * ((N : ℂ)⁻¹ • ∑ j : Fin N, Ω j)) =
        (((N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j : Fin N, CStarMatrix.trace ((comb θ).choiOperator * Ω j) := by
    rw [mul_smul_comm, CStarMatrix.trace_smul, smul_eq_mul, Finset.mul_sum,
      CStarMatrix.trace_sum]
    push_cast
    rfl
  rw [htr, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ hS j

/-- Unconditional equivalence between process-based loss (Eq. (2)) and comb-based loss (Eq. (4))
for `choiInnerSimilarity`. -/
theorem processLoss_choiInner_eq_combLoss {Θ : Type w} {m : ℕ} {P F : Type u}
    {I O : Fin m → Type u} {Aux : Fin (m + 2) → Type v}
    [Fintype P] [Fintype F] [∀ k, Fintype (I k)] [∀ k, Fintype (O k)] [∀ k, Fintype (Aux k)]
    [DecidableEq P] [∀ k, DecidableEq (I k)]
    (comb : ParameterizedComb Θ m P F I O Aux)
    {N : ℕ} (slotSamples : Fin N → ∀ j : Fin m, QuantumChannel (I j) (O j))
    (targetSamples : Fin N → QuantumChannel P F) (θ : Θ) :
    processLoss comb choiInnerSimilarity slotSamples targetSamples θ =
      combLoss comb
        (avgPerformanceOp fun j ↦
          performanceTensor (choiMatrixFlat (targetSamples j)) (slotSamples j)) θ :=
  processLoss_eq_combLoss comb choiInnerSimilarity slotSamples targetSamples _ θ fun j ↦
    choiInnerSimilarity_eq_trace_performanceTensor (comb θ) (slotSamples j) (targetSamples j)

/-- Unconditional equivalence between process-based loss (Eq. (2)) and comb-based loss (Eq. (4))
for `processFidelity`. -/
theorem processLoss_fidelity_eq_combLoss {Θ : Type w} {m : ℕ} {P F : Type u}
    {I O : Fin m → Type u} {Aux : Fin (m + 2) → Type v}
    [Fintype P] [Fintype F] [∀ k, Fintype (I k)] [∀ k, Fintype (O k)] [∀ k, Fintype (Aux k)]
    [DecidableEq P] [∀ k, DecidableEq (I k)]
    (comb : ParameterizedComb Θ m P F I O Aux)
    {N : ℕ} (slotSamples : Fin N → ∀ j : Fin m, QuantumChannel (I j) (O j))
    (targetSamples : Fin N → QuantumChannel P F) (θ : Θ) :
    processLoss comb processFidelity slotSamples targetSamples θ =
      combLoss comb
        (avgPerformanceOp fun j ↦
          ((Fintype.card P : ℂ) ^ 2)⁻¹ •
            performanceTensor (choiMatrixFlat (targetSamples j)) (slotSamples j)) θ :=
  processLoss_eq_combLoss comb processFidelity slotSamples targetSamples _ θ fun j ↦
    processFidelity_eq_trace_performanceTensor (comb θ) (slotSamples j) (targetSamples j)

end SimilarityAndLoss

/-! ### 3. Unitary inversion performance operators (Eq. (5)–(6)) -/

section UnitaryInversionPerfOp

/-- For any unitary matrix `U ∈ Matrix.unitaryGroup n ℂ`, its matrix inverse equals `star U`
(`Uᴴ`). -/
private lemma unitary_inv_eq_star {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    U⁻¹ = star U :=
  Matrix.inv_eq_left_inv (Unitary.star_mul_self_of_mem hU)

/-- Membership in `Matrix.unitaryGroup n ℂ` is closed under matrix inversion. -/
theorem inv_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    U⁻¹ ∈ Matrix.unitaryGroup n ℂ := by
  rw [unitary_inv_eq_star hU]
  exact ((⟨U, hU⟩ : Matrix.unitaryGroup n ℂ)⁻¹).2

/-- Membership in `Matrix.unitaryGroup n ℂ` is closed under scaling by a unit-modulus scalar
`α : ℂ` (`α * star α = 1`). -/
theorem smul_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {α : ℂ} (hα : α * star α = 1) {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    α • U ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  calc
    (α • U) * star (α • U) = (α * star α) • (U * star U) := by
      simp [Matrix.star_eq_conjTranspose, smul_smul, mul_comm]
    _ = 1 := by
      rw [hα, one_smul, Matrix.mem_unitaryGroup_iff.mp hU]

/-- Coercion of `g⁻¹ : TauCeti.SU2` to `Matrix (Fin 2) (Fin 2) ℂ` equals `(g : Matrix _)⁻¹`. -/
theorem coe_su2_inv (g : TauCeti.SU2) :
    ((g⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := by
  rw [unitary_inv_eq_star (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)]
  rfl

/-- Unitary inversion performance operator for a single-qubit unitary `U ∈ U(2)`:
$$|U^{-1}\rangle\!\rangle\langle\!\langle U^{-1}| \otimes
\bigotimes_{j=1}^m |\overline{U}\rangle\!\rangle\langle\!\langle\overline{U}|$$
from Eq. (5). -/
def unitaryInversionPerfOp (m : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    CStarMatrix (CombWire m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2))
      (CombWire m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)) ℂ :=
  performanceTensor (choiVecProj U⁻¹) (fun _ ↦ QuantumChannel.ofUnitary U hU)

/-- Definitional unfolding of `unitaryInversionPerfOp`. -/
theorem unitaryInversionPerfOp_def (m : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    unitaryInversionPerfOp m U hU =
      performanceTensor (choiVecProj U⁻¹) (fun _ ↦ QuantumChannel.ofUnitary U hU) := by rfl

/-- Explicit tensor-product entrywise formula for `unitaryInversionPerfOp` (Eq. (5)). -/
@[simp, grind =]
theorem unitaryInversionPerfOp_apply (m : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (w₁ w₂ : CombWire m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)) :
    unitaryInversionPerfOp m U hU w₁ w₂ =
      choiVecProj U⁻¹ (combWireMainProj w₁) (combWireMainProj w₂) *
        ∏ j : Fin m, choiVecProj (U.map star)
          (combWireSlotProj w₁ j) (combWireSlotProj w₂ j) :=
  performanceTensor_ofUnitary U⁻¹ (fun _ ↦ U) (fun _ ↦ hU) w₁ w₂

/-- Positivity of `unitaryInversionPerfOp m U hU` in `CStarMatrix`. -/
theorem unitaryInversionPerfOp_nonneg (m : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    0 ≤ unitaryInversionPerfOp m U hU :=
  performanceTensor_nonneg (choiVecProj_nonneg U⁻¹) _

/-- `unitaryInversionPerfOp` is invariant under multiplying `U` by a unit-modulus global phase
`α : ℂ` (`α * star α = 1`). -/
theorem unitaryInversionPerfOp_phase_invariant (m : ℕ) (α : ℂ) (hα : α * star α = 1)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hαU : α • U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    unitaryInversionPerfOp m (α • U) hαU = unitaryInversionPerfOp m U hU := by
  have hinv : (α • U)⁻¹ = star α • U⁻¹ := by
    rw [unitary_inv_eq_star hαU, unitary_inv_eq_star hU]
    ext i j
    simp [Matrix.star_apply]
  have hconj : (α • U).map star = star α • U.map star := by
    ext i j
    simp
  have hα' : star α * α = 1 := (mul_comm (star α) α).trans hα
  have hproj_inv (p q : Fin 2 × Fin 2) :
      choiVecProj (α • U)⁻¹ p q = choiVecProj U⁻¹ p q := by
    rw [hinv, choiVecProj_apply, choiVecProj_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, star_mul', star_star]
    calc
      star α * U⁻¹ p.2 p.1 * (α * star (U⁻¹ q.2 q.1))
          = (star α * α) * (U⁻¹ p.2 p.1 * star (U⁻¹ q.2 q.1)) := by ring
      _ = U⁻¹ p.2 p.1 * star (U⁻¹ q.2 q.1) := by rw [hα', one_mul]
  have hproj_conj (p q : Fin 2 × Fin 2) :
      choiVecProj ((α • U).map star) p q = choiVecProj (U.map star) p q := by
    rw [hconj, choiVecProj_apply, choiVecProj_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, star_mul', star_star]
    calc
      star α * (U.map star) p.2 p.1 * (α * star ((U.map star) q.2 q.1))
          = (star α * α) * ((U.map star) p.2 p.1 * star ((U.map star) q.2 q.1)) := by ring
      _ = (U.map star) p.2 p.1 * star ((U.map star) q.2 q.1) := by rw [hα', one_mul]
  ext w₁ w₂
  rw [unitaryInversionPerfOp_apply, unitaryInversionPerfOp_apply, hproj_inv]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ hproj_conj _ _

/-- Continuity of `U ↦ unitaryInversionPerfOp m U hU` on `Matrix.unitaryGroup (Fin 2) ℂ`
(identifying `CStarMatrix` topology with `Matrix` entrywise topology via `ofMatrix.symm`). -/
theorem continuous_unitaryInversionPerfOp_u2 (m : ℕ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
      unitaryInversionPerfOp m (U : Matrix (Fin 2) (Fin 2) ℂ) U.2) := by
  refine CStarMatrix.ofMatrixL.continuous.comp (continuous_matrix fun w₁ w₂ ↦ ?_)
  change Continuous fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
    unitaryInversionPerfOp m (U : Matrix (Fin 2) (Fin 2) ℂ) U.2 w₁ w₂
  have hfun :
      (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
        unitaryInversionPerfOp m (U : Matrix (Fin 2) (Fin 2) ℂ) U.2 w₁ w₂) =
        fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
          (star (U : Matrix (Fin 2) (Fin 2) ℂ) (combWireMainProj w₁).2 (combWireMainProj w₁).1 *
            star (star (U : Matrix (Fin 2) (Fin 2) ℂ)
              (combWireMainProj w₂).2 (combWireMainProj w₂).1)) *
          ∏ j : Fin m,
            (star ((U : Matrix (Fin 2) (Fin 2) ℂ)
              (combWireSlotProj w₁ j).2 (combWireSlotProj w₁ j).1) *
              star (star ((U : Matrix (Fin 2) (Fin 2) ℂ)
                (combWireSlotProj w₂ j).2 (combWireSlotProj w₂ j).1))) := by
    funext U
    rw [unitaryInversionPerfOp_apply, unitary_inv_eq_star U.2]
    simp only [choiVecProj_apply, Matrix.map_apply, Matrix.star_apply]
  rw [hfun]
  have hstar_elem (i j : Fin 2) :
      Continuous fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
        star (U : Matrix (Fin 2) (Fin 2) ℂ) i j :=
    continuous_star.comp (continuous_subtype_val.matrix_elem j i)
  have helem (i j : Fin 2) :
      Continuous fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
        (U : Matrix (Fin 2) (Fin 2) ℂ) i j :=
    continuous_subtype_val.matrix_elem i j
  refine Continuous.mul
    ((hstar_elem _ _).mul (continuous_star.comp (hstar_elem _ _)))
    (continuous_finsetProd Finset.univ fun j _ ↦ ?_)
  exact (continuous_star.comp (helem _ _)).mul
    (continuous_star.comp (continuous_star.comp (helem _ _)))

private lemma integrable_of_continuous_cstar {G W : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [Fintype W]
    (f : G → CStarMatrix W W ℂ) (hf : Continuous f) :
    Integrable f (TauCeti.haarProb G) :=
  TauCeti.integrable_continuousMap G ⟨f, hf⟩

/-- Bochner integrability of `U ↦ unitaryInversionPerfOp m U hU` against normalized Haar
measure on `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem integrable_unitaryInversionPerfOp_u2 (m : ℕ) :
    Integrable (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
      unitaryInversionPerfOp m (U : Matrix (Fin 2) (Fin 2) ℂ) U.2)
      (TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ)) :=
  integrable_of_continuous_cstar _ (continuous_unitaryInversionPerfOp_u2 m)

/-- Continuity of `U ↦ unitaryInversionPerfOp m U hU` on `TauCeti.SU2`. -/
theorem continuous_unitaryInversionPerfOp_su2 (m : ℕ) :
    Continuous (fun U : TauCeti.SU2 ↦
      unitaryInversionPerfOp m (U : Matrix (Fin 2) (Fin 2) ℂ)
        (Matrix.specialUnitaryGroup_le_unitaryGroup U.2)) := by
  let incl : TauCeti.SU2 → Matrix.unitaryGroup (Fin 2) ℂ := fun U ↦
    ⟨(U : Matrix (Fin 2) (Fin 2) ℂ), Matrix.specialUnitaryGroup_le_unitaryGroup U.2⟩
  have hincl : Continuous incl :=
    continuous_subtype_val.subtype_mk fun U ↦ Matrix.specialUnitaryGroup_le_unitaryGroup U.2
  change Continuous (fun U : TauCeti.SU2 ↦
    (fun V : Matrix.unitaryGroup (Fin 2) ℂ ↦
      unitaryInversionPerfOp m (V : Matrix (Fin 2) (Fin 2) ℂ) V.2) (incl U))
  exact (continuous_unitaryInversionPerfOp_u2 m).comp hincl

/-- Bochner integrability of `U ↦ unitaryInversionPerfOp m U hU` against normalized Haar
measure on `TauCeti.SU2`. -/
theorem integrable_unitaryInversionPerfOp_su2 (m : ℕ) :
    Integrable (fun U : TauCeti.SU2 ↦
      unitaryInversionPerfOp m (U : Matrix (Fin 2) (Fin 2) ℂ)
        (Matrix.specialUnitaryGroup_le_unitaryGroup U.2))
      (TauCeti.haarProb TauCeti.SU2) :=
  integrable_of_continuous_cstar _ (continuous_unitaryInversionPerfOp_su2 m)

/-- Haar-averaged unitary inversion performance operator (Eq. (5)) integrated against normalized
Haar probability measure on `TauCeti.SU2`. -/
def haarInversionPerfOp (m : ℕ) :
    CStarMatrix (CombWire m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2))
      (CombWire m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)) ℂ :=
  ∫ U : TauCeti.SU2,
    unitaryInversionPerfOp m (U : Matrix (Fin 2) (Fin 2) ℂ)
      (Matrix.specialUnitaryGroup_le_unitaryGroup U.2)
    ∂TauCeti.haarProb TauCeti.SU2

/-- Definitional unfolding of `haarInversionPerfOp`. -/
theorem haarInversionPerfOp_def (m : ℕ) :
    haarInversionPerfOp m =
      ∫ U : TauCeti.SU2,
        unitaryInversionPerfOp m (U : Matrix (Fin 2) (Fin 2) ℂ)
          (Matrix.specialUnitaryGroup_le_unitaryGroup U.2)
        ∂TauCeti.haarProb TauCeti.SU2 := by rfl

private def cstarEntryCLM {W : Type*} [Fintype W] (i j : W) :
    CStarMatrix W W ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      rw [one_mul]
      exact CStarMatrix.norm_entry_le_norm (M := M) (i := i) (j := j)

private def cstarTraceMulLeftCLM {W : Type*} [Fintype W] (A : CStarMatrix W W ℂ) :
    CStarMatrix W W ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ CStarMatrix.trace (A * M)
      map_add' := fun M N ↦ by rw [mul_add, CStarMatrix.trace_add]
      map_smul' := fun c M ↦ by rw [mul_smul_comm, CStarMatrix.trace_smul, smul_eq_mul]; rfl }
    ((Fintype.card W : ℝ) * ‖A‖) fun M ↦ by
      change ‖CStarMatrix.trace (A * M)‖ ≤ (Fintype.card W : ℝ) * ‖A‖ * ‖M‖
      calc
        ‖CStarMatrix.trace (A * M)‖
            = ‖∑ i : W, (A * M) i i‖ := rfl
        _ ≤ ∑ i : W, ‖(A * M) i i‖ := norm_sum_le Finset.univ _
        _ ≤ ∑ _ : W, ‖A * M‖ :=
          Finset.sum_le_sum fun i _ ↦ CStarMatrix.norm_entry_le_norm (M := A * M) (i := i) (j := i)
        _ = (Fintype.card W : ℝ) * ‖A * M‖ := by simp
        _ ≤ (Fintype.card W : ℝ) * (‖A‖ * ‖M‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le A M) (Nat.cast_nonneg _)
        _ = (Fintype.card W : ℝ) * ‖A‖ * ‖M‖ := by ring

/-- `haarInversionPerfOp m` is positive in `CStarMatrix`. -/
theorem haarInversionPerfOp_nonneg (m : ℕ) : 0 ≤ haarInversionPerfOp m := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro x
  let W := CombWire m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)
  let qCLM : CStarMatrix W W ℂ →L[ℂ] ℂ :=
    ∑ i : W, ∑ j : W, (star (x i) * x j) • cstarEntryCLM i j
  have hq (M : CStarMatrix W W ℂ) : qCLM M = ∑ i : W, ∑ j : W, star (x i) * M i j * x j := by
    have hev (i j : W) : cstarEntryCLM i j M = M i j := rfl
    simp only [qCLM, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, hev, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hquad :
      (∑ i : W, ∑ j : W, star (x i) * haarInversionPerfOp m i j * x j) =
        ∫ U : TauCeti.SU2,
          qCLM (unitaryInversionPerfOp m (U : Matrix (Fin 2) (Fin 2) ℂ)
            (Matrix.specialUnitaryGroup_le_unitaryGroup U.2))
          ∂TauCeti.haarProb TauCeti.SU2 := by
    rw [← hq, haarInversionPerfOp_def,
      ← qCLM.integral_comp_comm (integrable_unitaryInversionPerfOp_su2 m)]
  have hq_int :
      Integrable (fun U : TauCeti.SU2 ↦
        qCLM (unitaryInversionPerfOp m (U : Matrix (Fin 2) (Fin 2) ℂ)
          (Matrix.specialUnitaryGroup_le_unitaryGroup U.2)))
        (TauCeti.haarProb TauCeti.SU2) :=
    qCLM.integrable_comp (integrable_unitaryInversionPerfOp_su2 m)
  have hpt (U : TauCeti.SU2) :
      0 ≤ qCLM (unitaryInversionPerfOp m (U : Matrix (Fin 2) (Fin 2) ℂ)
        (Matrix.specialUnitaryGroup_le_unitaryGroup U.2)) := by
    rw [hq]
    exact CStarMatrix.nonneg_iff_forall_sum_nonneg.mp (unitaryInversionPerfOp_nonneg m _ _) x
  rw [hquad, Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hq_int]
    exact integral_nonneg fun U ↦ (Complex.nonneg_iff.mp (hpt U)).1
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hq_int]
    have him :
        (fun U : TauCeti.SU2 ↦
          Complex.imCLM (qCLM (unitaryInversionPerfOp m (U : Matrix (Fin 2) (Fin 2) ℂ)
            (Matrix.specialUnitaryGroup_le_unitaryGroup U.2)))) = 0 := by
      funext U
      exact ((Complex.nonneg_iff.mp (hpt U)).2).symm
    rw [him, Pi.zero_def, integral_zero]

/-- Link-product Haar trace identity for Eq. (5): pairing `c.choiOperator` with
`haarInversionPerfOp m` equals the `SU(2)` Haar average of the Choi similarity between
`c.eval (ofUnitary U)` and `choiVecProj U⁻¹`. -/
theorem trace_choiOperator_mul_haarInversionPerfOp {m : ℕ}
    {Aux : Fin (m + 2) → Type v} [∀ k, Fintype (Aux k)]
    (c : SequentialComb m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) Aux) :
    CStarMatrix.trace (c.choiOperator * haarInversionPerfOp m) =
      ∫ U : TauCeti.SU2,
        CStarMatrix.trace
          (choiMatrixFlat
            (c.eval (fun _ ↦ QuantumChannel.ofUnitary (U : Matrix (Fin 2) (Fin 2) ℂ)
              (Matrix.specialUnitaryGroup_le_unitaryGroup U.2))) *
            choiVecProj (U : Matrix (Fin 2) (Fin 2) ℂ)⁻¹)
        ∂TauCeti.haarProb TauCeti.SU2 := by
  let L := cstarTraceMulLeftCLM c.choiOperator
  have hL (M : CStarMatrix (CombWire m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2))
      (CombWire m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)) ℂ) :
      L M = CStarMatrix.trace (c.choiOperator * M) := rfl
  rw [← hL, haarInversionPerfOp_def,
    ← L.integral_comp_comm (integrable_unitaryInversionPerfOp_su2 m)]
  congr 1
  funext U
  rw [hL, unitaryInversionPerfOp_def, c.trace_choiOperator_mul_performanceTensor]

/-- Exact unitary inversion on `TauCeti.SU2` gives unnormalized Haar pairing trace `4`. -/
theorem trace_choiOperator_mul_haarInversionPerfOp_eq_four_of_exact {m : ℕ}
    {Aux : Fin (m + 2) → Type v} [∀ k, Fintype (Aux k)]
    (c : SequentialComb m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) Aux)
    (hc : ∀ U : TauCeti.SU2,
      c.eval (fun _ ↦ QuantumChannel.ofUnitary (U : Matrix (Fin 2) (Fin 2) ℂ)
        (Matrix.specialUnitaryGroup_le_unitaryGroup U.2)) =
      QuantumChannel.ofUnitary (U : Matrix (Fin 2) (Fin 2) ℂ)⁻¹
        (inv_mem_unitaryGroup (Matrix.specialUnitaryGroup_le_unitaryGroup U.2))) :
    CStarMatrix.trace (c.choiOperator * haarInversionPerfOp m) = 4 := by
  rw [trace_choiOperator_mul_haarInversionPerfOp]
  have hconst :
      (fun U : TauCeti.SU2 ↦
        CStarMatrix.trace
          (choiMatrixFlat
            (c.eval (fun _ ↦ QuantumChannel.ofUnitary (U : Matrix (Fin 2) (Fin 2) ℂ)
              (Matrix.specialUnitaryGroup_le_unitaryGroup U.2))) *
            choiVecProj (U : Matrix (Fin 2) (Fin 2) ℂ)⁻¹)) =
        fun _ : TauCeti.SU2 ↦ (4 : ℂ) := by
    funext U
    rw [hc U, choiMatrixFlat_ofUnitary,
      trace_choiVecProj_mul_self_of_unitary _
        (inv_mem_unitaryGroup (Matrix.specialUnitaryGroup_le_unitaryGroup U.2))]
    norm_num
  rw [hconst, integral_const, probReal_univ, one_smul]

/-- Exact unitary inversion on `TauCeti.SU2` achieves unit normalized Haar pairing and zero
normalized comb loss `combLoss comb ((4 : ℂ)⁻¹ • haarInversionPerfOp m) θ = 0`. -/
theorem combLoss_haarInversionPerfOp_eq_zero_of_exact {Θ : Type w} {m : ℕ}
    {Aux : Fin (m + 2) → Type v} [∀ k, Fintype (Aux k)]
    (comb : ParameterizedComb Θ m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) Aux)
    (θ : Θ)
    (hc : ∀ U : TauCeti.SU2,
      (comb θ).eval (fun _ ↦ QuantumChannel.ofUnitary (U : Matrix (Fin 2) (Fin 2) ℂ)
        (Matrix.specialUnitaryGroup_le_unitaryGroup U.2)) =
      QuantumChannel.ofUnitary (U : Matrix (Fin 2) (Fin 2) ℂ)⁻¹
        (inv_mem_unitaryGroup (Matrix.specialUnitaryGroup_le_unitaryGroup U.2))) :
    (CStarMatrix.trace ((comb θ).choiOperator * ((4 : ℂ)⁻¹ • haarInversionPerfOp m))).re = 1 ∧
      combLoss comb ((4 : ℂ)⁻¹ • haarInversionPerfOp m) θ = 0 := by
  have htr :
      CStarMatrix.trace ((comb θ).choiOperator * ((4 : ℂ)⁻¹ • haarInversionPerfOp m)) = 1 := by
    rw [mul_smul_comm, CStarMatrix.trace_smul, smul_eq_mul,
      trace_choiOperator_mul_haarInversionPerfOp_eq_four_of_exact (comb θ) hc]
    norm_num
  have hre : (CStarMatrix.trace
      ((comb θ).choiOperator * ((4 : ℂ)⁻¹ • haarInversionPerfOp m))).re = 1 := by
    rw [htr]
    simp
  refine ⟨hre, ?_⟩
  rw [combLoss_def, hre, sub_self]

/-- Empirical Monte Carlo approximation to the unitary inversion performance operator (Eq. (6))
over `N` samples from `TauCeti.SU2`. -/
def empiricalInversionPerfOp (m N : ℕ) (samples : Fin N → TauCeti.SU2) :
    CStarMatrix (CombWire m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2))
      (CombWire m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)) ℂ :=
  avgPerformanceOp fun j ↦
    unitaryInversionPerfOp m (samples j : Matrix (Fin 2) (Fin 2) ℂ)
      (Matrix.specialUnitaryGroup_le_unitaryGroup (samples j).2)

/-- Definitional unfolding of `empiricalInversionPerfOp`. -/
theorem empiricalInversionPerfOp_def (m N : ℕ) (samples : Fin N → TauCeti.SU2) :
    empiricalInversionPerfOp m N samples =
      avgPerformanceOp fun j ↦
        unitaryInversionPerfOp m (samples j : Matrix (Fin 2) (Fin 2) ℂ)
          (Matrix.specialUnitaryGroup_le_unitaryGroup (samples j).2) := by rfl

/-- Positivity of `empiricalInversionPerfOp m N samples` in `CStarMatrix`. -/
theorem empiricalInversionPerfOp_nonneg (m N : ℕ) (samples : Fin N → TauCeti.SU2) :
    0 ≤ empiricalInversionPerfOp m N samples :=
  avgPerformanceOp_nonneg _ fun _ ↦ unitaryInversionPerfOp_nonneg m _ _

/-- Link-product trace identity for the empirical unitary inversion operator
`empiricalInversionPerfOp` (Eq. (6)). -/
theorem trace_choiOperator_mul_empiricalInversionPerfOp {m N : ℕ}
    {Aux : Fin (m + 2) → Type v} [∀ k, Fintype (Aux k)]
    (c : SequentialComb m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) Aux)
    (samples : Fin N → TauCeti.SU2) :
    CStarMatrix.trace (c.choiOperator * empiricalInversionPerfOp m N samples) =
      (N : ℂ)⁻¹ * ∑ j : Fin N,
        CStarMatrix.trace
          (choiMatrixFlat
            (c.eval (fun _ ↦ QuantumChannel.ofUnitary (samples j : Matrix (Fin 2) (Fin 2) ℂ)
              (Matrix.specialUnitaryGroup_le_unitaryGroup (samples j).2))) *
            choiVecProj (samples j : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) := by
  rw [empiricalInversionPerfOp_def, avgPerformanceOp_def, mul_smul_comm, CStarMatrix.trace_smul,
    smul_eq_mul, Finset.mul_sum, CStarMatrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [unitaryInversionPerfOp_def, c.trace_choiOperator_mul_performanceTensor]

/-- Equivalence between empirical process-fidelity loss (Eq. (2)) and normalized comb-based loss
(Eq. (4)) for unitary inversion samples (Eq. (6)). -/
theorem processLoss_empiricalInversion_eq_combLoss {Θ : Type w} {m N : ℕ}
    {Aux : Fin (m + 2) → Type v} [∀ k, Fintype (Aux k)]
    (comb : ParameterizedComb Θ m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) Aux)
    (samples : Fin N → TauCeti.SU2) (θ : Θ) :
    processLoss comb processFidelity
        (fun j _ ↦ QuantumChannel.ofUnitary (samples j : Matrix (Fin 2) (Fin 2) ℂ)
          (Matrix.specialUnitaryGroup_le_unitaryGroup (samples j).2))
        (fun j ↦ QuantumChannel.ofUnitary (samples j : Matrix (Fin 2) (Fin 2) ℂ)⁻¹
          (inv_mem_unitaryGroup (Matrix.specialUnitaryGroup_le_unitaryGroup (samples j).2)))
        θ =
      combLoss comb ((4 : ℂ)⁻¹ • empiricalInversionPerfOp m N samples) θ := by
  rw [processLoss_fidelity_eq_combLoss]
  congr 2
  ext w₁ w₂
  simp only [avgPerformanceOp_apply, CStarMatrix.smul_apply, smul_eq_mul,
    empiricalInversionPerfOp_def]
  have hterm (j : Fin N) :
      ((Fintype.card (Fin 2) : ℂ) ^ 2)⁻¹ *
          performanceTensor
            (choiMatrixFlat (QuantumChannel.ofUnitary (samples j : Matrix (Fin 2) (Fin 2) ℂ)⁻¹
              (inv_mem_unitaryGroup
                (Matrix.specialUnitaryGroup_le_unitaryGroup (samples j).2))))
            (fun _ ↦ QuantumChannel.ofUnitary (samples j : Matrix (Fin 2) (Fin 2) ℂ)
              (Matrix.specialUnitaryGroup_le_unitaryGroup (samples j).2)) w₁ w₂ =
        (4 : ℂ)⁻¹ *
          unitaryInversionPerfOp m (samples j : Matrix (Fin 2) (Fin 2) ℂ)
            (Matrix.specialUnitaryGroup_le_unitaryGroup (samples j).2) w₁ w₂ := by
    rw [choiMatrixFlat_ofUnitary, unitaryInversionPerfOp_def]
    norm_num
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Exact unitary inversion across `samples : Fin N → TauCeti.SU2` (`1 ≤ N`) gives unnormalized
empirical trace `4`. -/
theorem trace_choiOperator_mul_empiricalInversionPerfOp_eq_four_of_exact {m N : ℕ}
    (hN : 1 ≤ N) {Aux : Fin (m + 2) → Type v} [∀ k, Fintype (Aux k)]
    (c : SequentialComb m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) Aux)
    (samples : Fin N → TauCeti.SU2)
    (hc : ∀ j : Fin N,
      c.eval (fun _ ↦ QuantumChannel.ofUnitary (samples j : Matrix (Fin 2) (Fin 2) ℂ)
        (Matrix.specialUnitaryGroup_le_unitaryGroup (samples j).2)) =
      QuantumChannel.ofUnitary (samples j : Matrix (Fin 2) (Fin 2) ℂ)⁻¹
        (inv_mem_unitaryGroup (Matrix.specialUnitaryGroup_le_unitaryGroup (samples j).2))) :
    CStarMatrix.trace (c.choiOperator * empiricalInversionPerfOp m N samples) = 4 := by
  rw [trace_choiOperator_mul_empiricalInversionPerfOp]
  have hterm (j : Fin N) :
      CStarMatrix.trace
          (choiMatrixFlat
            (c.eval (fun _ ↦ QuantumChannel.ofUnitary (samples j : Matrix (Fin 2) (Fin 2) ℂ)
              (Matrix.specialUnitaryGroup_le_unitaryGroup (samples j).2))) *
            choiVecProj (samples j : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) = 4 := by
    rw [hc j, choiMatrixFlat_ofUnitary,
      trace_choiVecProj_mul_self_of_unitary _
        (inv_mem_unitaryGroup (Matrix.specialUnitaryGroup_le_unitaryGroup (samples j).2))]
    norm_num
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hN0, one_mul]

/-- Exact unitary inversion across `samples : Fin N → TauCeti.SU2` (`1 ≤ N`) gives normalized
empirical comb loss `0`. -/
theorem combLoss_empiricalInversionPerfOp_eq_zero_of_exact {Θ : Type w} {m N : ℕ}
    (hN : 1 ≤ N) {Aux : Fin (m + 2) → Type v} [∀ k, Fintype (Aux k)]
    (comb : ParameterizedComb Θ m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) Aux)
    (samples : Fin N → TauCeti.SU2) (θ : Θ)
    (hc : ∀ j : Fin N,
      (comb θ).eval (fun _ ↦ QuantumChannel.ofUnitary (samples j : Matrix (Fin 2) (Fin 2) ℂ)
        (Matrix.specialUnitaryGroup_le_unitaryGroup (samples j).2)) =
      QuantumChannel.ofUnitary (samples j : Matrix (Fin 2) (Fin 2) ℂ)⁻¹
        (inv_mem_unitaryGroup (Matrix.specialUnitaryGroup_le_unitaryGroup (samples j).2))) :
    combLoss comb ((4 : ℂ)⁻¹ • empiricalInversionPerfOp m N samples) θ = 0 := by
  have htr : CStarMatrix.trace ((comb θ).choiOperator *
      ((4 : ℂ)⁻¹ • empiricalInversionPerfOp m N samples)) = 1 := by
    rw [mul_smul_comm, CStarMatrix.trace_smul, smul_eq_mul,
      trace_choiOperator_mul_empiricalInversionPerfOp_eq_four_of_exact hN (comb θ) samples hc]
    norm_num
  rw [combLoss_def, htr]
  simp

end UnitaryInversionPerfOp

/-! ### 4. Concrete non-vacuity check: a 1-slot parameterized RX comb -/

section NonVacuity

/-- Single-qubit X-rotation unitary matrix $R_X(\theta) = \cos(\theta/2) I - i\sin(\theta/2) X$. -/
def rxMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ)

/-- Definitional unfolding of `rxMatrix`. -/
theorem rxMatrix_def (θ : ℝ) :
    rxMatrix θ = Matrix.of fun i j ↦
      if i = j then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ) := by rfl

/-- `rxMatrix θ` is unitary for every `θ : ℝ`. -/
theorem rxMatrix_mem_unitaryGroup (θ : ℝ) :
    rxMatrix θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  have htrig :
      Complex.cos ((θ : ℂ) * (1 / 2)) ^ 2 + Complex.sin ((θ : ℂ) * (1 / 2)) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq _
  have hcos : (starRingEnd ℂ) (Complex.cos ((θ : ℂ) / 2)) = Complex.cos ((θ : ℂ) / 2) := by
    simpa [Complex.ofReal_cos] using Complex.conj_ofReal (Real.cos (θ / 2))
  have hsin : (starRingEnd ℂ) (Complex.sin ((θ : ℂ) / 2)) = Complex.sin ((θ : ℂ) / 2) := by
    simpa [Complex.ofReal_sin] using Complex.conj_ofReal (Real.sin (θ / 2))
  fin_cases i <;> fin_cases j <;>
    simp [rxMatrix_def, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, hcos, hsin]
  · ring_nf
    rw [Complex.I_sq]
    linear_combination htrig
  · ring
  · ring
  · ring_nf
    rw [Complex.I_sq]
    linear_combination htrig

/-- At `θ = 0`, `rxMatrix 0 = 1`. -/
theorem rxMatrix_zero : rxMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rxMatrix_def]

/-- At `θ = Real.pi`, `(rxMatrix Real.pi).trace = 0`. -/
theorem rxMatrix_pi_trace : (rxMatrix Real.pi).trace = 0 := by
  simp [rxMatrix_def, Matrix.trace]

private def demoWireIn0 :
    Fin 2 ≃ Unit × combInWire (Fin 2) (fun _ : Fin 1 ↦ Fin 2) 0 :=
  (Equiv.punitProd (Fin 2)).symm

private def demoWireIn1 :
    Fin 2 ≃ Unit × combInWire (Fin 2) (fun _ : Fin 1 ↦ Fin 2) 1 :=
  (Equiv.punitProd (Fin 2)).symm

private def demoWireOut0 :
    Fin 2 ≃ Unit × combOutWire (fun _ : Fin 1 ↦ Fin 2) (Fin 2) 0 :=
  (Equiv.punitProd (Fin 2)).symm.trans
    (Equiv.prodCongr (Equiv.refl Unit)
      (combOutWireCastEquiv (fun _ : Fin 1 ↦ Fin 2) (Fin 2) 0).symm)

private def demoWireOut1 :
    Fin 2 ≃ Unit × combOutWire (fun _ : Fin 1 ↦ Fin 2) (Fin 2) 1 :=
  (Equiv.punitProd (Fin 2)).symm.trans
    (Equiv.prodCongr (Equiv.refl Unit)
      (combOutWireLastEquiv (fun _ : Fin 1 ↦ Fin 2) (Fin 2)).symm)

/-- Concrete `1`-slot parameterized qubit comb applying `rxMatrix θ` on tooth `0` and identity on
tooth `1`, witnessing non-vacuity of `ParameterizedComb`, `processLoss`, and `combLoss`. -/
def demoRXComb :
    ParameterizedComb ℝ 1 (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Unit) :=
  fun θ ↦
    { initAux := CStarMatrix.stdBasis () ()
      initAux_isDensity := CStarMatrix.isDensityMatrix_pure_stdBasis ()
      tooth := Fin.cases
        (motive := fun k ↦
          QuantumChannel (Unit × combInWire (Fin 2) (fun _ : Fin 1 ↦ Fin 2) k)
            (Unit × combOutWire (fun _ : Fin 1 ↦ Fin 2) (Fin 2) k))
        ((QuantumChannel.ofUnitary (rxMatrix θ) (rxMatrix_mem_unitaryGroup θ)).reindex
          demoWireIn0 demoWireOut0)
        (fun j ↦ match j with
          | ⟨0, _⟩ => (QuantumChannel.id (Fin 2)).reindex demoWireIn1 demoWireOut1) }

/-- Evaluating `demoRXComb θ` with the identity channel in slot `0` yields the single-qubit
unitary rotation channel `QuantumChannel.ofUnitary (rxMatrix θ)`. -/
theorem demoRXComb_eval_id (θ : ℝ) :
    (demoRXComb θ).eval (fun _ ↦ QuantumChannel.id (Fin 2)) =
      QuantumChannel.ofUnitary (rxMatrix θ) (rxMatrix_mem_unitaryGroup θ) := by
  refine QuantumChannel.ext fun X ↦ ?_
  rw [SequentialComb.eval_apply, SequentialComb.composeChain_apply,
    SequentialComb.composeChainPrefix_succ, SequentialComb.composeChainPrefix_zero_eq]
  change CStarMatrix.partialTraceLeftCP Unit (Fin 2)
      (CStarMatrix.reindexₐ ℂ ℂ
        (Equiv.prodCongr (Equiv.refl Unit)
          (combOutWireLastEquiv (fun _ : Fin 1 ↦ Fin 2) (Fin 2)))
        ((demoRXComb θ).tooth 1
          (((QuantumChannel.id Unit).kronecker
            ((QuantumChannel.id (Fin 2)).reindex
              (combOutWireCastEquiv (fun _ : Fin 1 ↦ Fin 2) (Fin 2) 0).symm
              (Equiv.refl (Fin 2))))
            ((demoRXComb θ).tooth 0
              (CStarMatrix.ofMatrix
                (CStarMatrix.ofMatrix.symm
                    (CStarMatrix.stdBasis () () : CStarMatrix Unit Unit ℂ) ⊗ₖ
                  CStarMatrix.ofMatrix.symm X)))))) =
    QuantumChannel.ofUnitary (rxMatrix θ) (rxMatrix_mem_unitaryGroup θ) X
  let Y := QuantumChannel.ofUnitary (rxMatrix θ) (rxMatrix_mem_unitaryGroup θ) X
  have hX :
      CStarMatrix.reindexₐ ℂ ℂ demoWireIn0.symm
          (CStarMatrix.ofMatrix
            (CStarMatrix.ofMatrix.symm
                (CStarMatrix.stdBasis () () : CStarMatrix Unit Unit ℂ) ⊗ₖ
              CStarMatrix.ofMatrix.symm X)) = X := by
    ext i j
    change (CStarMatrix.stdBasis () () : CStarMatrix Unit Unit ℂ) () () * X i j = X i j
    simp [CStarMatrix.stdBasis_apply]
  have htooth0 :
      (demoRXComb θ).tooth 0
          (CStarMatrix.ofMatrix
            (CStarMatrix.ofMatrix.symm
                (CStarMatrix.stdBasis () () : CStarMatrix Unit Unit ℂ) ⊗ₖ
              CStarMatrix.ofMatrix.symm X)) =
        CStarMatrix.ofMatrix
          ((1 : Matrix Unit Unit ℂ) ⊗ₖ
            CStarMatrix.ofMatrix.symm
              (CStarMatrix.reindexₐ ℂ ℂ
                (combOutWireCastEquiv (fun _ : Fin 1 ↦ Fin 2) (Fin 2) 0).symm Y)) := by
    change ((QuantumChannel.ofUnitary (rxMatrix θ) (rxMatrix_mem_unitaryGroup θ)).reindex
        demoWireIn0 demoWireOut0) _ = _
    rw [QuantumChannel.reindex_apply, hX]
    ext ⟨u, a⟩ ⟨v, b⟩
    cases u
    cases v
    change Y (demoWireOut0.symm ((), a)) (demoWireOut0.symm ((), b)) =
      (1 : Matrix Unit Unit ℂ) () () *
        Y ((combOutWireCastEquiv (fun _ : Fin 1 ↦ Fin 2) (Fin 2) 0) a)
          ((combOutWireCastEquiv (fun _ : Fin 1 ↦ Fin 2) (Fin 2) 0) b)
    simp [demoWireOut0]
  have hslot :
      ((QuantumChannel.id Unit).kronecker
          ((QuantumChannel.id (Fin 2)).reindex
            (combOutWireCastEquiv (fun _ : Fin 1 ↦ Fin 2) (Fin 2) 0).symm
            (Equiv.refl (Fin 2))))
          (CStarMatrix.ofMatrix
            ((1 : Matrix Unit Unit ℂ) ⊗ₖ
              CStarMatrix.ofMatrix.symm
                (CStarMatrix.reindexₐ ℂ ℂ
                  (combOutWireCastEquiv (fun _ : Fin 1 ↦ Fin 2) (Fin 2) 0).symm Y))) =
        CStarMatrix.reindexₐ ℂ ℂ demoWireIn1 Y := by
    rw [QuantumChannel.kronecker_ofMatrix_kronecker, QuantumChannel.id_apply,
      QuantumChannel.reindex_apply, Equiv.symm_symm, QuantumChannel.id_apply]
    have hre1 :
        CStarMatrix.reindexₐ ℂ ℂ (Equiv.refl (Fin 2))
            (CStarMatrix.reindexₐ ℂ ℂ (combOutWireCastEquiv (fun _ : Fin 1 ↦ Fin 2) (Fin 2) 0)
              (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm
                (CStarMatrix.reindexₐ ℂ ℂ
                  (combOutWireCastEquiv (fun _ : Fin 1 ↦ Fin 2) (Fin 2) 0).symm Y)))) = Y := by
      ext i j
      change Y ((combOutWireCastEquiv (fun _ : Fin 1 ↦ Fin 2) (Fin 2) 0)
        ((combOutWireCastEquiv (fun _ : Fin 1 ↦ Fin 2) (Fin 2) 0).symm i))
        ((combOutWireCastEquiv (fun _ : Fin 1 ↦ Fin 2) (Fin 2) 0)
        ((combOutWireCastEquiv (fun _ : Fin 1 ↦ Fin 2) (Fin 2) 0).symm j)) = Y i j
      simp
    rw [hre1]
    ext ⟨u, a⟩ ⟨v, b⟩
    cases u
    cases v
    change (1 : Matrix Unit Unit ℂ) () () * Y a b =
      Y (demoWireIn1.symm ((), a)) (demoWireIn1.symm ((), b))
    simp [demoWireIn1]; rfl
  have htooth1 :
      (demoRXComb θ).tooth 1 (CStarMatrix.reindexₐ ℂ ℂ demoWireIn1 Y) =
        CStarMatrix.reindexₐ ℂ ℂ demoWireOut1 Y := by
    change ((QuantumChannel.id (Fin 2)).reindex demoWireIn1 demoWireOut1) _ = _
    rw [QuantumChannel.reindex_apply, QuantumChannel.id_apply]
    have hre2 : CStarMatrix.reindexₐ ℂ ℂ demoWireIn1.symm
        (CStarMatrix.reindexₐ ℂ ℂ demoWireIn1 Y) = Y := by
      ext i j
      change Y (demoWireIn1.symm (demoWireIn1 i)) (demoWireIn1.symm (demoWireIn1 j)) = Y i j
      simp
    rw [hre2]
  rw [htooth0, hslot, htooth1]
  ext i j
  simp only [CStarMatrix.partialTraceLeftCP_apply, Fintype.sum_unique]
  change Y (demoWireOut1.symm ((), (combOutWireLastEquiv _ _).symm i))
    (demoWireOut1.symm ((), (combOutWireLastEquiv _ _).symm j)) = Y i j
  simp [demoWireOut1]

/-- At `θ = 0`, `demoRXComb 0` realizes the identity channel `QuantumChannel.id (Fin 2)`. -/
theorem demoRXComb_zero_eval_id :
    (demoRXComb 0).eval (fun _ ↦ QuantumChannel.id (Fin 2)) = QuantumChannel.id (Fin 2) := by
  rw [demoRXComb_eval_id]
  simp only [rxMatrix_zero, QuantumChannel.ofUnitary_one]

/-- Concrete non-vacuity check: `demoRXComb` achieves `processLoss = 0` and `combLoss = 0` at
`θ = 0`. -/
theorem demoRXComb_loss_zero :
    processLoss demoRXComb processFidelity
        (fun _ : Fin 1 ↦ fun _ ↦ QuantumChannel.id (Fin 2))
        (fun _ ↦ QuantumChannel.id (Fin 2)) 0 = 0 ∧
      combLoss demoRXComb
        (avgPerformanceOp fun _ : Fin 1 ↦
          ((Fintype.card (Fin 2) : ℂ) ^ 2)⁻¹ •
            performanceTensor (choiMatrixFlat (QuantumChannel.id (Fin 2)))
              (fun _ ↦ QuantumChannel.id (Fin 2))) 0 = 0 := by
  have hproc :
      processLoss demoRXComb processFidelity
          (fun _ : Fin 1 ↦ fun _ ↦ QuantumChannel.id (Fin 2))
          (fun _ ↦ QuantumChannel.id (Fin 2)) 0 = 0 := by
    rw [processLoss_def, demoRXComb_zero_eval_id, ← QuantumChannel.ofUnitary_one (Fin 2),
      processFidelity_ofUnitary_self]
    norm_num
  refine ⟨hproc, ?_⟩
  rw [← processLoss_fidelity_eq_combLoss]
  exact hproc

/-- Concrete non-vacuity check: `demoRXComb` has nonzero loss (`processLoss = 1` and
`combLoss = 1`) at `θ = Real.pi`. -/
theorem demoRXComb_loss_pi :
    processLoss demoRXComb processFidelity
        (fun _ : Fin 1 ↦ fun _ ↦ QuantumChannel.id (Fin 2))
        (fun _ ↦ QuantumChannel.id (Fin 2)) Real.pi = 1 ∧
      combLoss demoRXComb
        (avgPerformanceOp fun _ : Fin 1 ↦
          ((Fintype.card (Fin 2) : ℂ) ^ 2)⁻¹ •
            performanceTensor (choiMatrixFlat (QuantumChannel.id (Fin 2)))
              (fun _ ↦ QuantumChannel.id (Fin 2))) Real.pi = 1 := by
  have hfid :
      processFidelity ((demoRXComb Real.pi).eval (fun _ ↦ QuantumChannel.id (Fin 2)))
        (QuantumChannel.id (Fin 2)) = 0 := by
    rw [demoRXComb_eval_id, ← QuantumChannel.ofUnitary_one (Fin 2), processFidelity_def,
      choiInnerSimilarity_ofUnitary]
    simp [rxMatrix_pi_trace]
  have hproc :
      processLoss demoRXComb processFidelity
          (fun _ : Fin 1 ↦ fun _ ↦ QuantumChannel.id (Fin 2))
          (fun _ ↦ QuantumChannel.id (Fin 2)) Real.pi = 1 := by
    rw [processLoss_def]
    simp [hfid]
  refine ⟨hproc, ?_⟩
  rw [← processLoss_fidelity_eq_combLoss]
  exact hproc

end NonVacuity

end Papers.arxiv_2403_03761

end

end
