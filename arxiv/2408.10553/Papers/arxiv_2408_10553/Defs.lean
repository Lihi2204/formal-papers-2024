module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoyang Chen, Guanzhong Li, Lvzhou Li,
   "Implementation of Continuous-Time Quantum Walk on Sparse Graph", arXiv:2408.10553,
   https://arxiv.org/abs/2408.10553, DOI: https://doi.org/10.1103/PhysRevA.110.052215. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Frontier.Quantum.WireNetwork.ActiveSplit
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Core Definitions for Sparse-Graph Continuous-Time Quantum Walks (`arXiv:2408.10553`)

Core definitions and foundational lemmas for the formalization of Zhaoyang Chen, Guanzhong Li,
and Lvzhou Li, *Implementation of Continuous-Time Quantum Walk on Sparse Graph*
(`arXiv:2408.10553`, Section 2 and Section 3).

## Main definitions

- `Papers.arxiv_2408_10553.spectralOpNorm`: the spectral ($\ell^2$ operator) norm
  `‖Matrix.toEuclideanCLM A‖` on complex square matrices.
- `Papers.arxiv_2408_10553.ctqwMatrix`: the continuous-time quantum walk evolution operator
  `exp (-i γ t A)` of a simple graph `G`.
- `Papers.arxiv_2408_10553.starSimpleGraph` and `Papers.arxiv_2408_10553.starAdjMatrix`:
  the spanning star subgraph centered at `c` with leaf set `V'` and its adjacency matrix.
- `Papers.arxiv_2408_10553.elementaryGateSet` and `Papers.arxiv_2408_10553.IsElementaryCircuit`:
  elementary quantum circuits built from arbitrary single-qubit unitaries and controlled
  single-qubit two-qubit gates (strengthening `Cslib.Circuits.Frontier.TwoLocal` and
  `Cslib.Circuits.Frontier.AllBondRankTwo`).
- `Papers.arxiv_2408_10553.appendZeroAncilla` and
  `Papers.arxiv_2408_10553.ImplementsWithAncilla`: clean single-ancilla implementation of an
  `n`-qubit unitary by an `(n + 1)`-qubit quantum circuit.
-/

public section

namespace Papers.arxiv_2408_10553

open Matrix Complex Cslib.Quantum
open scoped Matrix.Norms.L2Operator

/-! ### Spectral ($\ell^2$ operator) norm on complex square matrices -/

section SpectralOpNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The spectral ($\ell^2$ operator) norm of a complex square matrix `A`, defined via Mathlib's
canonical C*-algebra equivalence `Matrix.toEuclideanCLM`. -/
noncomputable def spectralOpNorm (A : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖

/-- Characterization of `spectralOpNorm` in terms of `Matrix.toEuclideanCLM`. -/
theorem spectralOpNorm_eq_toEuclideanCLM (A : Matrix ι ι ℂ) :
    spectralOpNorm A = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ := by
  unfold spectralOpNorm
  rfl

/-- Characterization of `spectralOpNorm` under Mathlib's scoped `L2Operator` norm. -/
theorem spectralOpNorm_eq_l2Norm (A : Matrix ι ι ℂ) :
    spectralOpNorm A = ‖A‖ := by
  unfold spectralOpNorm
  rfl

/-- The spectral norm is nonnegative. -/
theorem spectralOpNorm_nonneg (A : Matrix ι ι ℂ) : 0 ≤ spectralOpNorm A :=
  norm_nonneg _

/-- The spectral norm of the zero matrix is zero. -/
@[simp]
theorem spectralOpNorm_zero : spectralOpNorm (0 : Matrix ι ι ℂ) = 0 := by
  simp [spectralOpNorm]

/-- The spectral norm of the identity matrix is at most `1`. -/
theorem spectralOpNorm_one_le : spectralOpNorm (1 : Matrix ι ι ℂ) ≤ 1 := by
  refine (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) 1).opNorm_le_bound zero_le_one fun x ↦ ?_
  simp

/-- The spectral norm of the identity matrix on a nonempty index type is `1`. -/
theorem spectralOpNorm_one [Nonempty ι] : spectralOpNorm (1 : Matrix ι ι ℂ) = 1 := by
  rw [spectralOpNorm, map_one]
  exact ContinuousLinearMap.norm_id

/-- Negation invariance of the spectral norm. -/
@[simp]
theorem spectralOpNorm_neg (A : Matrix ι ι ℂ) : spectralOpNorm (-A) = spectralOpNorm A := by
  simp [spectralOpNorm]

/-- Subadditivity (triangle inequality) of the spectral norm. -/
theorem spectralOpNorm_add_le (A B : Matrix ι ι ℂ) :
    spectralOpNorm (A + B) ≤ spectralOpNorm A + spectralOpNorm B := by
  rw [spectralOpNorm, map_add]
  exact norm_add_le _ _

/-- Symmetry of spectral-norm distance. -/
theorem spectralOpNorm_sub_comm (A B : Matrix ι ι ℂ) :
    spectralOpNorm (A - B) = spectralOpNorm (B - A) := by
  rw [← neg_sub, spectralOpNorm_neg]

/-- Triangle inequality for spectral-norm distance. -/
theorem spectralOpNorm_sub_le_add (A B C : Matrix ι ι ℂ) :
    spectralOpNorm (A - C) ≤ spectralOpNorm (A - B) + spectralOpNorm (B - C) := by
  have h : A - C = (A - B) + (B - C) := by abel
  rw [h]
  exact spectralOpNorm_add_le _ _

/-- Submultiplicativity of the spectral norm. -/
theorem spectralOpNorm_mul_le (A B : Matrix ι ι ℂ) :
    spectralOpNorm (A * B) ≤ spectralOpNorm A * spectralOpNorm B := by
  rw [spectralOpNorm, map_mul]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Homogeneity of the spectral norm under scalar multiplication. -/
theorem spectralOpNorm_smul (c : ℂ) (A : Matrix ι ι ℂ) :
    spectralOpNorm (c • A) = ‖c‖ * spectralOpNorm A := by
  rw [spectralOpNorm, map_smul, norm_smul]
  rfl

/-- Conjugate-transpose invariance of the spectral norm. -/
theorem spectralOpNorm_conjTranspose (A : Matrix ι ι ℂ) :
    spectralOpNorm Aᴴ = spectralOpNorm A :=
  Matrix.l2_opNorm_conjTranspose A

/-- Operator-norm action bound on Euclidean vectors. -/
theorem norm_toEuclideanCLM_le (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A x‖ ≤ spectralOpNorm A * ‖x‖ :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm x

/-- Upper-bound criterion for the spectral norm via Euclidean vectors. -/
theorem spectralOpNorm_le_of_forall {A : Matrix ι ι ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A x‖ ≤ c * ‖x‖) :
    spectralOpNorm A ≤ c :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).opNorm_le_bound hc h

/-- Entry bound: every matrix entry has magnitude at most the spectral norm. -/
theorem norm_entry_le_spectralOpNorm (A : Matrix ι ι ℂ) (i j : ι) :
    ‖A i j‖ ≤ spectralOpNorm A := by
  have h1 : ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (ket j)).ofLp i‖ ≤
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (ket j)‖ :=
    PiLp.norm_apply_le _ i
  have h2 : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (ket j)‖ ≤ spectralOpNorm A * ‖ket j‖ :=
    norm_toEuclideanCLM_le A (ket j)
  rw [norm_ket, mul_one] at h2
  have h3 : (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (ket j)).ofLp i = A i j := by
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  rw [h3] at h1
  exact h1.trans h2

private theorem norm_toEuclideanCLM_of_unitary {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (x : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hUinv : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hdot : star (U *ᵥ x.ofLp) ⬝ᵥ (U *ᵥ x.ofLp) = star x.ofLp ⬝ᵥ x.ofLp := by
    calc star (U *ᵥ x.ofLp) ⬝ᵥ (U *ᵥ x.ofLp)
        = (star x.ofLp ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ x.ofLp) := by rw [Matrix.star_mulVec]
      _ = star x.ofLp ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ x.ofLp)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = star x.ofLp ⬝ᵥ ((Uᴴ * U) *ᵥ x.ofLp) := by rw [Matrix.mulVec_mulVec]
      _ = star x.ofLp ⬝ᵥ x.ofLp := by rw [hUinv, Matrix.one_mulVec]
  have hre : ∀ v : EuclideanSpace ℂ ι, (star v.ofLp ⬝ᵥ v.ofLp).re = ‖v‖ ^ 2 := by
    intro v
    rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((starRingEnd ℂ) (v.ofLp i) * v.ofLp i).re = ‖v.ofLp i‖ ^ 2
    rw [Complex.conj_mul']
    norm_cast
  have h1 := hre (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U x)
  have h2 := hre x
  rw [← h1, ← h2, Matrix.ofLp_toEuclideanCLM, hdot]

private theorem conjTranspose_mem_unitaryGroup {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change Uᴴ * Uᴴᴴ = 1
  rw [Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp hU

/-- Every unitary matrix has spectral norm at most `1`. -/
theorem spectralOpNorm_unitary_le_one {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    spectralOpNorm U ≤ 1 := by
  refine spectralOpNorm_le_of_forall zero_le_one fun x ↦ ?_
  rw [one_mul, norm_toEuclideanCLM_of_unitary hU x]

/-- Every unitary matrix on a nonempty index type has spectral norm `1`. -/
theorem spectralOpNorm_unitary [Nonempty ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) : spectralOpNorm U = 1 := by
  refine le_antisymm (spectralOpNorm_unitary_le_one hU) ?_
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h1 := norm_toEuclideanCLM_le U (ket i)
  rw [norm_toEuclideanCLM_of_unitary hU (ket i), norm_ket, mul_one] at h1
  exact h1

/-- Left multiplication by a unitary matrix preserves the spectral norm. -/
theorem spectralOpNorm_unitary_mul {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (A : Matrix ι ι ℂ) : spectralOpNorm (U * A) = spectralOpNorm A := by
  refine le_antisymm ?_ ?_
  · calc spectralOpNorm (U * A) ≤ spectralOpNorm U * spectralOpNorm A := spectralOpNorm_mul_le U A
      _ ≤ 1 * spectralOpNorm A :=
        mul_le_mul_of_nonneg_right (spectralOpNorm_unitary_le_one hU) (spectralOpNorm_nonneg A)
      _ = spectralOpNorm A := one_mul _
  · have hUinv : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hUadj : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := conjTranspose_mem_unitaryGroup hU
    calc spectralOpNorm A = spectralOpNorm (Uᴴ * (U * A)) := by
          rw [← Matrix.mul_assoc, hUinv, one_mul]
      _ ≤ spectralOpNorm Uᴴ * spectralOpNorm (U * A) := spectralOpNorm_mul_le Uᴴ (U * A)
      _ ≤ 1 * spectralOpNorm (U * A) :=
        mul_le_mul_of_nonneg_right (spectralOpNorm_unitary_le_one hUadj)
          (spectralOpNorm_nonneg (U * A))
      _ = spectralOpNorm (U * A) := one_mul _

/-- Right multiplication by a unitary matrix preserves the spectral norm. -/
theorem spectralOpNorm_mul_unitary {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (A : Matrix ι ι ℂ) : spectralOpNorm (A * U) = spectralOpNorm A := by
  rw [← spectralOpNorm_conjTranspose, Matrix.conjTranspose_mul,
    spectralOpNorm_unitary_mul (conjTranspose_mem_unitaryGroup hU), spectralOpNorm_conjTranspose]

/-- Telescoping bound for powers of unitary matrices: `‖U^r - V^r‖ ≤ r ‖U - V‖`. -/
theorem spectralOpNorm_pow_sub_pow_le {U V : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ) (r : ℕ) :
    spectralOpNorm (U ^ r - V ^ r) ≤ (r : ℝ) * spectralOpNorm (U - V) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : U ^ (r + 1) - V ^ (r + 1) = (U - V) * U ^ r + V * (U ^ r - V ^ r) := by
      simp only [pow_succ', sub_mul, mul_sub]
      abel
    rw [hsplit]
    calc spectralOpNorm ((U - V) * U ^ r + V * (U ^ r - V ^ r))
        ≤ spectralOpNorm ((U - V) * U ^ r) + spectralOpNorm (V * (U ^ r - V ^ r)) :=
          spectralOpNorm_add_le _ _
      _ = spectralOpNorm (U - V) + spectralOpNorm (U ^ r - V ^ r) := by
          rw [spectralOpNorm_mul_unitary (pow_mem hU r), spectralOpNorm_unitary_mul hV]
      _ ≤ spectralOpNorm (U - V) + (r : ℝ) * spectralOpNorm (U - V) := by linarith
      _ = ((r + 1 : ℕ) : ℝ) * spectralOpNorm (U - V) := by push_cast; ring

/-- For any Hermitian matrix `H` and real time `t`, `exp (-i t H)` is unitary. -/
theorem exp_neg_I_smul_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) *
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H))ᴴ = 1
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq, star_mul', Complex.star_def,
    conj_ofReal, map_neg, Complex.conj_I, neg_neg, ← Matrix.exp_add_of_commute]
  · rw [← add_smul]
    have h0 : (-Complex.I * (t : ℂ)) + Complex.I * (t : ℂ) = 0 := by ring
    rw [h0, zero_smul, NormedSpace.exp_zero]
  · exact ((Commute.refl H).smul_left _).smul_right _

/-- Nonnegative entrywise monotonicity of the spectral norm: if `0 ≤ A i j ≤ B i j` entrywise
(as real numbers embedded in `ℂ`), then `‖A‖ ≤ ‖B‖`. -/
theorem spectralOpNorm_le_of_entrywise_nonneg {A B : Matrix ι ι ℂ}
    (hA : ∀ i j, ∃ r : ℝ, 0 ≤ r ∧ A i j = r)
    (hB : ∀ i j, ∃ r : ℝ, 0 ≤ r ∧ B i j = r)
    (hle : ∀ i j, (A i j).re ≤ (B i j).re) :
    spectralOpNorm A ≤ spectralOpNorm B := by
  refine spectralOpNorm_le_of_forall (spectralOpNorm_nonneg B) fun x ↦ ?_
  let y : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun j ↦ (‖x.ofLp j‖ : ℂ))
  have hy_norm : ‖y‖ = ‖x‖ := by
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, y, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hcomp : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A x‖ ≤
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B y‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsum_le : ‖∑ j : ι, A i j * x.ofLp j‖ ≤ ‖∑ j : ι, B i j * y.ofLp j‖ := by
      have hB_nonneg : 0 ≤ ∑ j : ι, (B i j).re * ‖x.ofLp j‖ := by
        refine Finset.sum_nonneg fun j _ ↦ ?_
        obtain ⟨rb, hrb0, hrb⟩ := hB i j
        rw [hrb, Complex.ofReal_re]
        exact mul_nonneg hrb0 (norm_nonneg _)
      have hB_eq : ∑ j : ι, B i j * y.ofLp j =
          ((∑ j : ι, (B i j).re * ‖x.ofLp j‖ : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        obtain ⟨rb, _, hrb⟩ := hB i j
        simp [hrb, y]
      rw [hB_eq, Complex.norm_real, Real.norm_of_nonneg hB_nonneg]
      calc ‖∑ j : ι, A i j * x.ofLp j‖
          ≤ ∑ j : ι, ‖A i j * x.ofLp j‖ := norm_sum_le _ _
        _ = ∑ j : ι, (A i j).re * ‖x.ofLp j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            obtain ⟨ra, hra0, hra⟩ := hA i j
            rw [norm_mul, hra, Complex.norm_real, Real.norm_of_nonneg hra0, Complex.ofReal_re]
        _ ≤ ∑ j : ι, (B i j).re * ‖x.ofLp j‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_right (hle i j) (norm_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
  calc ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A x‖
      ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B y‖ := hcomp
    _ ≤ spectralOpNorm B * ‖y‖ := norm_toEuclideanCLM_le B y
    _ = spectralOpNorm B * ‖x‖ := by rw [hy_norm]

/-- Subgraph monotonicity for the spectral norm of adjacency matrices: if `G₁ ≤ G₂`, then
`‖A(G₁)‖ ≤ ‖A(G₂)‖`. -/
theorem spectralOpNorm_adjMatrix_le_of_le {G₁ G₂ : SimpleGraph ι}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ ≤ G₂) :
    spectralOpNorm (G₁.adjMatrix ℂ) ≤ spectralOpNorm (G₂.adjMatrix ℂ) := by
  refine spectralOpNorm_le_of_entrywise_nonneg ?_ ?_ ?_
  · intro i j
    by_cases hij : G₁.Adj i j
    · exact ⟨1, zero_le_one, by simp [SimpleGraph.adjMatrix_apply, hij]⟩
    · exact ⟨0, le_rfl, by simp [SimpleGraph.adjMatrix_apply, hij]⟩
  · intro i j
    by_cases hij : G₂.Adj i j
    · exact ⟨1, zero_le_one, by simp [SimpleGraph.adjMatrix_apply, hij]⟩
    · exact ⟨0, le_rfl, by simp [SimpleGraph.adjMatrix_apply, hij]⟩
  · intro i j
    by_cases hij : G₁.Adj i j
    · have hij2 : G₂.Adj i j := h hij
      simp [SimpleGraph.adjMatrix_apply, hij, hij2]
    · by_cases hij2 : G₂.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, hij, hij2]

/-- The spectral norm of a scaled subgraph adjacency matrix is bounded by that of the full graph. -/
theorem spectralOpNorm_smul_adjMatrix_le_of_le {G₁ G₂ : SimpleGraph ι}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ ≤ G₂) (γ : ℝ) :
    spectralOpNorm ((γ : ℂ) • G₁.adjMatrix ℂ) ≤ spectralOpNorm ((γ : ℂ) • G₂.adjMatrix ℂ) := by
  rw [spectralOpNorm_smul, spectralOpNorm_smul]
  exact mul_le_mul_of_nonneg_left (spectralOpNorm_adjMatrix_le_of_le h) (norm_nonneg _)

omit [Fintype ι] [DecidableEq ι] in
/-- The adjacency matrix of any simple graph is Hermitian over `ℂ`. -/
theorem isHermitian_adjMatrix (G : SimpleGraph ι) [DecidableRel G.Adj] :
    (G.adjMatrix ℂ).IsHermitian := by
  ext i j
  by_cases hij : G.Adj i j
  · simp [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, hij, hij.symm]
  · have hji : ¬ G.Adj j i := fun h ↦ hij h.symm
    simp [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, hij, hji]

omit [Fintype ι] [DecidableEq ι] in
/-- Real scalar multiples of a simple graph adjacency matrix are Hermitian over `ℂ`. -/
theorem isHermitian_smul_adjMatrix (G : SimpleGraph ι) [DecidableRel G.Adj] (γ : ℝ) :
    ((γ : ℂ) • G.adjMatrix ℂ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (isHermitian_adjMatrix G).eq,
    Complex.star_def, conj_ofReal]

end SpectralOpNorm

/-! ### Continuous-time quantum walk evolution operator and star graphs -/

section CTQW

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The continuous-time quantum walk (CTQW) evolution operator `e^{-i γ A t}` on a simple graph `G`
with hopping rate `γ : ℝ` and evolution time `t : ℝ` (`arXiv:2408.10553`, Section 2). -/
noncomputable def ctqwMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (γ t : ℝ) :
    Matrix V V ℂ :=
  NormedSpace.exp ((-Complex.I * ((γ * t : ℝ) : ℂ)) • G.adjMatrix ℂ)

/-- Equivalence between `ctqwMatrix G γ t` and `e^{-i t (γ A)}`. -/
theorem ctqwMatrix_eq_exp_smul (G : SimpleGraph V) [DecidableRel G.Adj] (γ t : ℝ) :
    ctqwMatrix G γ t =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • ((γ : ℂ) • G.adjMatrix ℂ)) := by
  unfold ctqwMatrix
  rw [smul_smul]
  congr 2
  push_cast
  ring

/-- The CTQW evolution matrix is unitary. -/
theorem ctqwMatrix_mem_unitaryGroup (G : SimpleGraph V) [DecidableRel G.Adj] (γ t : ℝ) :
    ctqwMatrix G γ t ∈ Matrix.unitaryGroup V ℂ := by
  rw [ctqwMatrix_eq_exp_smul]
  exact exp_neg_I_smul_mem_unitaryGroup (isHermitian_smul_adjMatrix G γ) t

/-- At `t = 0`, the CTQW evolution matrix is the identity. -/
@[simp]
theorem ctqwMatrix_zero (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) :
    ctqwMatrix G γ 0 = 1 := by
  simp [ctqwMatrix]

/-- One-parameter group law for `ctqwMatrix`. -/
theorem ctqwMatrix_add (G : SimpleGraph V) [DecidableRel G.Adj] (γ s t : ℝ) :
    ctqwMatrix G γ (s + t) = ctqwMatrix G γ s * ctqwMatrix G γ t := by
  unfold ctqwMatrix
  rw [← Matrix.exp_add_of_commute]
  · congr 1
    rw [← add_smul]
    congr 1
    push_cast
    ring
  · exact ((Commute.refl (G.adjMatrix ℂ)).smul_left _).smul_right _

/-- A spanning star graph on vertex set `V` centered at `c` with leaf set `V' ⊆ V \ {c}`
(`arXiv:2408.10553`, Section 3). All vertices outside `{c} ∪ V'` are isolated. -/
def starSimpleGraph (c : V) (V' : Finset V) : SimpleGraph V where
  Adj u v := (u = c ∧ v ∈ V' ∧ v ≠ c) ∨ (v = c ∧ u ∈ V' ∧ u ≠ c)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, _, hne⟩ | ⟨rfl, _, hne⟩ <;> exact hne rfl⟩

/-- Decidability of adjacency in `starSimpleGraph`. -/
instance instDecidableRelStarSimpleGraph (c : V) (V' : Finset V) :
    DecidableRel (starSimpleGraph c V').Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = c ∧ v ∈ V' ∧ v ≠ c) ∨ (v = c ∧ u ∈ V' ∧ u ≠ c)))

omit [Fintype V] [DecidableEq V] in
/-- Adjacency characterization for `starSimpleGraph`. -/
theorem starSimpleGraph_adj {c : V} {V' : Finset V} {u v : V} :
    (starSimpleGraph c V').Adj u v ↔
      (u = c ∧ v ∈ V' ∧ v ≠ c) ∨ (v = c ∧ u ∈ V' ∧ u ≠ c) :=
  Iff.rfl

/-- The star adjacency matrix `S = ∑_{x ∈ V'} (|c⟩⟨x| + |x⟩⟨c|)` (`arXiv:2408.10553`,
Theorem 6). -/
noncomputable def starAdjMatrix (c : V) (V' : Finset V) : Matrix V V ℂ :=
  (starSimpleGraph c V').adjMatrix ℂ

omit [Fintype V] in
/-- Entrywise formula for `starAdjMatrix` when `c ∉ V'`. -/
theorem starAdjMatrix_apply {c : V} {V' : Finset V} (hc : c ∉ V') (u v : V) :
    starAdjMatrix c V' u v =
      if (u = c ∧ v ∈ V') ∨ (v = c ∧ u ∈ V') then 1 else 0 := by
  unfold starAdjMatrix
  rw [SimpleGraph.adjMatrix_apply]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro (⟨rfl, hv, _⟩ | ⟨rfl, hu, _⟩)
    · exact Or.inl ⟨rfl, hv⟩
    · exact Or.inr ⟨rfl, hu⟩
  · rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
    · exact Or.inl ⟨rfl, hv, fun h ↦ hc (h ▸ hv)⟩
    · exact Or.inr ⟨rfl, hu, fun h ↦ hc (h ▸ hu)⟩

omit [Fintype V] in
/-- Explicit Dirac outer-product sum representation `S = ∑_{x ∈ V'} (|c⟩⟨x| + |x⟩⟨c|)`
when `c ∉ V'`. -/
theorem starAdjMatrix_eq_sum_single {c : V} {V' : Finset V} (hc : c ∉ V') :
    starAdjMatrix c V' = ∑ x ∈ V', (Matrix.single c x (1 : ℂ) + Matrix.single x c (1 : ℂ)) := by
  ext u v
  rw [starAdjMatrix_apply hc, Matrix.sum_apply]
  simp only [Matrix.add_apply, Matrix.single, Matrix.of_apply, Finset.sum_add_distrib]
  by_cases huv : u = c ∧ v ∈ V'
  · rcases huv with ⟨hu, hv⟩
    have hvc : v ≠ c := fun h ↦ hc (h ▸ hv)
    simp only [hu, true_and, hv, true_or, ↓reduceIte]
    have h1 : (∑ x ∈ V', if x = v then (1 : ℂ) else 0) = 1 := by
      simp [hv]
    have h2 : (∑ x ∈ V', if x = c ∧ c = v then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [hvc.symm]
    rw [h1, h2, add_zero]
  · by_cases hvu : v = c ∧ u ∈ V'
    · rcases hvu with ⟨hv, hu⟩
      have huc : u ≠ c := fun h ↦ hc (h ▸ hu)
      simp only [hv, hu, and_true, or_true, ↓reduceIte]
      have h1 : (∑ x ∈ V', if c = u ∧ x = c then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp [huc.symm]
      have h2 : (∑ x ∈ V', if x = u then (1 : ℂ) else 0) = 1 := by
        simp [hu]
      rw [h1, h2, zero_add]
    · simp only [huv, hvu, or_self, ↓reduceIte]
      have h1 : (∑ x ∈ V', if c = u ∧ x = v then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        split_ifs with h
        · exfalso; exact huv ⟨h.1.symm, h.2 ▸ hx⟩
        · rfl
      have h2 : (∑ x ∈ V', if x = u ∧ c = v then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        split_ifs with h
        · exfalso; exact hvu ⟨h.2.symm, h.1 ▸ hx⟩
        · rfl
      rw [h1, h2, add_zero]

omit [Fintype V] in
/-- `starAdjMatrix` is Hermitian. -/
theorem isHermitian_starAdjMatrix (c : V) (V' : Finset V) :
    (starAdjMatrix c V').IsHermitian :=
  isHermitian_adjMatrix (starSimpleGraph c V')

omit [Fintype V] in
/-- When `V' = ∅`, `starAdjMatrix` is zero. -/
@[simp]
theorem starAdjMatrix_empty (c : V) : starAdjMatrix c ∅ = 0 := by
  ext u v
  simp [starAdjMatrix_apply]

end CTQW

/-! ### Elementary quantum circuits and clean single-ancilla implementation -/

section QuantumCircuitAPI

/-- The elementary gate set consisting of arbitrary single-qubit unitaries `U ∈ U(2)` and
controlled single-qubit two-qubit gates `C(V)` (including `CNOT = C(X)`). Every circuit over
`elementaryGateSet` is both `TwoLocal` and `AllBondRankTwo`. -/
def elementaryGateSet : Set (Σ k, Gate k) :=
  { g | g.1 = 1 ∨ ∃ (h : g.1 = 2) (V : Gate 1), h ▸ g.2 = Gate.controlled V }

/-- A quantum circuit is elementary when every placed gate belongs to `elementaryGateSet`. -/
def IsElementaryCircuit {n : ℕ} (C : Circuit n) : Prop :=
  C.IsOver elementaryGateSet

/-- Membership characterization for `elementaryGateSet`. -/
theorem mem_elementaryGateSet_iff (g : Σ k, Gate k) :
    g ∈ elementaryGateSet ↔
      g.1 = 1 ∨ ∃ (h : g.1 = 2) (V : Gate 1), h ▸ g.2 = Gate.controlled V := by
  unfold elementaryGateSet
  rfl

/-- Characterization of `IsElementaryCircuit`. -/
theorem isElementaryCircuit_iff {n : ℕ} (C : Circuit n) :
    IsElementaryCircuit C ↔
      ∀ g ∈ C, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ elementaryGateSet := by
  unfold IsElementaryCircuit
  rfl

/-- Empty circuit is elementary. -/
theorem isElementaryCircuit_nil {n : ℕ} : IsElementaryCircuit ([] : Circuit n) := by
  intro g hg
  cases hg

/-- Cons of an elementary gate preserves `IsElementaryCircuit`. -/
theorem isElementaryCircuit_cons {n : ℕ} {g : PlacedGate n} {C : Circuit n}
    (hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ elementaryGateSet)
    (hC : IsElementaryCircuit C) : IsElementaryCircuit (g :: C) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hg
  · exact hC x hx

/-- Concatenation of elementary circuits is elementary. -/
theorem isElementaryCircuit_append {n : ℕ} {C D : Circuit n}
    (hC : IsElementaryCircuit C) (hD : IsElementaryCircuit D) :
    IsElementaryCircuit (C ++ D) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hC g h
  · exact hD g h

/-- Every elementary circuit is two-local (`Cslib.Circuits.Frontier.TwoLocal`). -/
theorem IsElementaryCircuit.twoLocal {n : ℕ} {C : Circuit n} (hC : IsElementaryCircuit C) :
    Cslib.Circuits.Frontier.TwoLocal C := by
  intro g hg
  rcases hC g hg with h1 | ⟨h2, _, _⟩
  · dsimp only at h1; change g.arity ≤ 2; omega
  · dsimp only at h2; change g.arity ≤ 2; omega

/-- Every elementary circuit has bond rank at most two
(`Cslib.Circuits.Frontier.AllBondRankTwo`). -/
theorem IsElementaryCircuit.allBondRankTwo {n : ℕ} {C : Circuit n}
    (hC : IsElementaryCircuit C) : Cslib.Circuits.Frontier.AllBondRankTwo C := by
  intro g hg
  rcases hC g hg with h1 | ⟨h2, V, hV⟩
  · dsimp only at h1
    refine ⟨by change g.arity ≤ 2; omega, fun h2 ↦ ?_⟩
    exact absurd (h1.symm.trans h2) (by decide)
  · dsimp only at h2 hV
    refine ⟨by change g.arity ≤ 2; omega, fun h2' ↦ ?_⟩
    have hV' : h2' ▸ g.gate = Gate.controlled V := hV
    rw [hV']
    exact Cslib.Circuits.Frontier.controlled_hasBondRankTwo V

/-- Embedding an `n`-qubit state `|ψ⟩` into `(n + 1)` qubits with a clean `|0⟩` ancilla on
wire `Fin.last n`: `|ψ⟩ ↦ |ψ⟩ ⊗ |0⟩_a`. -/
noncomputable def appendZeroAncilla {n : ℕ} : Qubits n →ₗᵢ[ℂ] Qubits (n + 1) where
  toFun ψ :=
    WithLp.toLp 2 fun w : Fin (n + 1) → Bool ↦
      if w (Fin.last n) = false then ψ.ofLp (Fin.init w) else 0
  map_add' ψ φ := by
    ext w
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c ψ := by
    ext w
    simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq]
    change ∑ w : Fin (n + 1) → Bool,
        ‖if w (Fin.last n) = false then ψ.ofLp (Fin.init w) else 0‖ ^ 2 =
      ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2
    let e : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool :=
      { toFun := fun w ↦ (Fin.init w, w (Fin.last n))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun w ↦ by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp
          · simp [Fin.init]
        right_inv := fun ⟨x, b⟩ ↦ by
          ext i
          · simp [Fin.init]
          · simp }
    rw [Fintype.sum_equiv e
      (fun w ↦ ‖if w (Fin.last n) = false then ψ.ofLp (Fin.init w) else 0‖ ^ 2)
      (fun p ↦ ‖if p.2 = false then ψ.ofLp p.1 else 0‖ ^ 2)
      (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Bool.true_eq_false, ↓reduceIte, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]

/-- Coordinate evaluation of `appendZeroAncilla`. -/
@[simp]
theorem appendZeroAncilla_apply {n : ℕ} (ψ : Qubits n) (w : Fin (n + 1) → Bool) :
    (appendZeroAncilla ψ).ofLp w =
      if w (Fin.last n) = false then ψ.ofLp (Fin.init w) else 0 := by
  unfold appendZeroAncilla
  rfl

/-- `appendZeroAncilla` sends computational basis state `|x⟩` to `|x, 0⟩`. -/
theorem appendZeroAncilla_ket {n : ℕ} (x : Fin n → Bool) :
    appendZeroAncilla (ket x) = ket (Fin.snoc x false) := by
  ext w
  rw [appendZeroAncilla_apply, ket_apply]
  by_cases hw : w (Fin.last n) = false
  · simp only [hw, ↓reduceIte, ket_apply]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [hw]
      · simpa [Fin.init] using congrFun h j
    · intro h
      ext j
      simpa [Fin.init] using congrFun h j.castSucc
  · simp only [hw]
    have hne : w ≠ Fin.snoc x false := fun h ↦ hw (by simpa using congrFun h (Fin.last n))
    simp [hne]

/-- An `(n + 1)`-qubit quantum circuit `C` cleanly implements an `n`-qubit unitary `U` with one
ancilla qubit (wire `Fin.last n`) if `C(|ψ⟩ ⊗ |0⟩_a) = (U|ψ⟩) ⊗ |0⟩_a` for every `n`-qubit
state `|ψ⟩`. -/
def ImplementsWithAncilla {n : ℕ} (C : Circuit (n + 1))
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Prop :=
  ∀ ψ : Qubits n, C.eval (appendZeroAncilla ψ) = appendZeroAncilla (unitaryEquiv U ψ)

/-- Definition characterization for `ImplementsWithAncilla`. -/
theorem implementsWithAncilla_iff {n : ℕ} (C : Circuit (n + 1))
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    ImplementsWithAncilla C U ↔
      ∀ ψ : Qubits n, C.eval (appendZeroAncilla ψ) = appendZeroAncilla (unitaryEquiv U ψ) := by
  unfold ImplementsWithAncilla
  rfl

/-- Checking `ImplementsWithAncilla` reduces to computational basis kets `|x⟩`. -/
theorem implementsWithAncilla_iff_ket {n : ℕ} (C : Circuit (n + 1))
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    ImplementsWithAncilla C U ↔
      ∀ x : Fin n → Bool,
        C.eval (ket (Fin.snoc x false)) = appendZeroAncilla (unitaryEquiv U (ket x)) := by
  constructor
  · intro h x
    rw [← appendZeroAncilla_ket]
    exact h (ket x)
  · intro h ψ
    rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, map_smul, map_smul, map_smul, appendZeroAncilla_ket, h x]

/-- Empty circuit cleanly implements the identity unitary with one ancilla. -/
theorem implementsWithAncilla_nil {n : ℕ} :
    ImplementsWithAncilla ([] : Circuit (n + 1)) 1 := by
  intro ψ
  simp

/-- Sequential composition of circuits cleanly implementing `U₁` and `U₂` cleanly implements
`U₂ * U₁` while reusing the same single ancilla qubit. -/
theorem ImplementsWithAncilla.append {n : ℕ} {C₁ C₂ : Circuit (n + 1)}
    {U₁ U₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (h₁ : ImplementsWithAncilla C₁ U₁) (h₂ : ImplementsWithAncilla C₂ U₂) :
    ImplementsWithAncilla (C₁ ++ C₂) (U₂ * U₁) := by
  intro ψ
  rw [Circuit.eval_append, h₁ ψ, h₂ (unitaryEquiv U₁ ψ), ← unitaryEquiv_mul]

/-- The matrix of a clean ancilla implementation determines `U` uniquely. -/
theorem ImplementsWithAncilla.unique {n : ℕ} {C : Circuit (n + 1)}
    {U₁ U₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (h₁ : ImplementsWithAncilla C U₁) (h₂ : ImplementsWithAncilla C U₂) : U₁ = U₂ := by
  ext y x
  have h := appendZeroAncilla.injective ((h₁ (ket x)).symm.trans (h₂ (ket x)))
  have hy := congrArg (fun φ : Qubits n ↦ φ.ofLp y) h
  simpa [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply] using hy

end QuantumCircuitAPI

end Papers.arxiv_2408_10553
