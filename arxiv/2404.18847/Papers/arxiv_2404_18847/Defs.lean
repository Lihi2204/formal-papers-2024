module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gonzalez Avella, Jakub Czartowski,
   Dardo Goyeneche, Karol Życzkowski, "Cyclic measurements and simplified quantum state
   tomography", arXiv:2404.18847 (v4), https://arxiv.org/abs/2404.18847, DOI:
   https://doi.org/10.22331/q-2025-06-04-1763. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions for Cyclic Measurements and Projective/Simplex Designs

Foundational definitions and algebraic API for cyclic quantum measurements, mutually unbiased
bases, complex projective $t$-designs, probability simplex $t$-designs, state decoherence,
unistochastic matrices, and complex Hadamard matrices from Gonzalez Avella, Czartowski,
Goyeneche, and Życzkowski, *"Cyclic measurements and simplified quantum state tomography"*
(`arXiv:2404.18847v4`):

1. **Basis, column states, projectors, orthonormal completeness**: `stdBasisVec`, `matColState`,
   `stateProj`, `orthonormal_sum_stateProj_eq_one`, `stdBasisVec_orthonormal`,
   `unitary_col_orthonormal`, `unitary_pow_col_orthonormal`, `inner_toEuclideanLin_of_unitary`.
2. **Mutually unbiased bases and cyclic MUB**: `IsUnbiasedBasisPair`, `IsMUB`, `IsCyclicMUB`
   (built on `Orthonormal ℂ`).
3. **Symmetric subspace projector, $t$-copy states, frame potential, Welch bound**:
   `tensorPowerProj`, `permMatrix`, `symSubspaceProj`, `framePotential`, `welchBound`,
   `empiricalTensorProj`, `IsComplexProjectiveDesign`, `IsWeightedComplexProjectiveDesign`.
4. **Probability simplex designs, cyclic $t$-designs, decoherence**: `uniformProbVec`,
   `simplexMonomialExpectation`, `simplexExpectation`, `IsSimplexDesign` (built on
   `ProbabilityTheory.IsProbDist`), `cyclicMeasurementVectors`, `IsCyclicDesign`,
   `decohereState`, `decohereState_eq_diag_conj`, `decohereEnsemble`.
5. **Unistochastic, flat/Fourier benchmark, complex Hadamard, approximate designs**:
   `IsUnistochastic` (built on `doublyStochastic ℝ (Fin d)`), `flatBistochasticMat`,
   `fourierUnitaryMat`, `isUnistochastic_flatBistochasticMat`, `IsComplexHadamard`,
   `principalSubmatrix2`, `IsRobustComplexHadamard`, `IsSkewHadamard`,
   `IsApproxComplexProjectiveDesign`.

## Main declarations

In `Papers.arxiv_2404_18847`: `stdBasisVec`, `matColState`, `stateProj`,
`orthonormal_sum_stateProj_eq_one`, `IsUnbiasedBasisPair`, `IsMUB`, `IsCyclicMUB`,
`tensorPowerProj`, `permMatrix`, `symSubspaceProj`, `framePotential`, `welchBound`,
`empiricalTensorProj`, `IsComplexProjectiveDesign`, `IsWeightedComplexProjectiveDesign`,
`uniformProbVec`, `simplexMonomialExpectation`, `simplexExpectation`, `IsSimplexDesign`,
`cyclicMeasurementVectors`, `IsCyclicDesign`, `decohereState`, `decohereState_eq_diag_conj`,
`decohereEnsemble`, `IsUnistochastic`, `flatBistochasticMat`, `fourierUnitaryMat`,
`isUnistochastic_flatBistochasticMat`, `IsComplexHadamard`, `principalSubmatrix2`,
`IsRobustComplexHadamard`, `IsSkewHadamard`, `IsApproxComplexProjectiveDesign`.

## Source correspondence

- `Paper.tex`, Section 2 (`sec:setting`): Definitions of mutually
  unbiased bases, cyclic MUB (`cyclicMUB`), complex projective $t$-designs and Welch bound (`WB`),
  simplex $t$-designs (`eq:general_simplex_av`), cyclic measurements and cyclic $t$-designs,
  state decoherence and diagonal rotation identity, bistochastic and unistochastic matrices with
  flat/Fourier benchmark, robust and skew complex Hadamard matrices; Section 3.2 (`res2`):
  $\varepsilon$-approximate complex projective $t$-designs (`dfn:epsilon_des`).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix ComplexConjugate

namespace Papers.arxiv_2404_18847

private lemma mul_star_self_complex (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma star_mul_self_complex (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_self_complex]

private lemma inner_eq_sum_star {d : ℕ} (φ ψ : EuclideanSpace ℂ (Fin d)) :
    ⟪φ, ψ⟫_ℂ = ∑ α : Fin d, star (φ α) * ψ α := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [RCLike.inner_apply, Complex.star_def, mul_comm]

private lemma sum_star_mul_self_eq_norm_sq {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) :
    (∑ α : Fin d, star (ψ α) * ψ α) = (‖ψ‖ ^ 2 : ℂ) := by
  rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun α _ ↦ star_mul_self_complex (ψ α)

/-! ### 1. Standard Basis, Matrix Column States, State Projectors, and Orthonormality -/

section BasisAndProjectors

/-- The $\alpha$-th computational basis vector $|\alpha\rangle$ in `EuclideanSpace ℂ (Fin d)`. -/
noncomputable def stdBasisVec (d : ℕ) (α : Fin d) : EuclideanSpace ℂ (Fin d) :=
  EuclideanSpace.single α 1

lemma stdBasisVec_def (d : ℕ) (α : Fin d) : stdBasisVec d α = EuclideanSpace.single α 1 := by rfl

@[simp, grind =] lemma stdBasisVec_apply {d : ℕ} (α β : Fin d) :
    stdBasisVec d α β = if β = α then 1 else 0 := by
  simp [stdBasisVec_def]

@[simp] lemma norm_stdBasisVec {d : ℕ} (α : Fin d) : ‖stdBasisVec d α‖ = 1 := by
  simp [stdBasisVec_def]

/-- The $\beta$-th column of a $d \times d$ complex matrix $M$ viewed as a vector in
`EuclideanSpace ℂ (Fin d)`. -/
noncomputable def matColState {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (β : Fin d) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun α ↦ M α β)

lemma matColState_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (β : Fin d) :
    matColState M β = WithLp.toLp 2 (fun α ↦ M α β) := by rfl

@[simp, grind =] lemma matColState_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (β α : Fin d) :
    matColState M β α = M α β := by rfl

@[simp] lemma matColState_one {d : ℕ} (β : Fin d) :
    matColState (1 : Matrix (Fin d) (Fin d) ℂ) β = stdBasisVec d β := by
  ext α
  simp [Matrix.one_apply, eq_comm]

/-- The inner product of columns $\alpha$ of $A$ and $\beta$ of $B$ equals
$(A^\dagger B)_{\alpha\beta}$. -/
lemma inner_matColState {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (α β : Fin d) :
    ⟪matColState A α, matColState B β⟫_ℂ = (Aᴴ * B) α β := by
  rw [inner_eq_sum_star]
  simp [Matrix.mul_apply]

/-- The rank-one operator $|\psi\rangle\langle\psi|$ on $\mathbb{C}^d$ associated to $\psi$. -/
noncomputable def stateProj {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun α β ↦ ψ α * star (ψ β)

lemma stateProj_def {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) :
    stateProj ψ = Matrix.of fun α β ↦ ψ α * star (ψ β) := by rfl

@[simp, grind =] lemma stateProj_apply {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) (α β : Fin d) :
    stateProj ψ α β = ψ α * star (ψ β) := by rfl

@[simp] lemma stateProj_conjTranspose {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) :
    (stateProj ψ)ᴴ = stateProj ψ := by
  ext α β
  simp [mul_comm]

/-- Completeness relation $\sum_{\alpha=1}^d |b_\alpha\rangle\langle b_\alpha| = \mathbb{I}_d$
for any `Orthonormal ℂ` family of $d$ vectors in `EuclideanSpace ℂ (Fin d)`. -/
theorem orthonormal_sum_stateProj_eq_one {d : ℕ} {b : Fin d → EuclideanSpace ℂ (Fin d)}
    (hb : Orthonormal ℂ b) : ∑ α, stateProj (b α) = 1 := by
  have hb_ite := orthonormal_iff_ite.mp hb
  let B : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun γ α ↦ b α γ
  have hleft : Bᴴ * B = 1 := by
    ext α β
    have hinner : ⟪b α, b β⟫_ℂ = (Bᴴ * B) α β := by
      rw [inner_eq_sum_star]
      simp [B, Matrix.mul_apply]
    rw [← hinner, hb_ite α β, Matrix.one_apply]
  rw [← mul_eq_one_comm.mp hleft]
  ext γ δ
  simp [B, Matrix.mul_apply, Matrix.sum_apply]

/-- The computational basis `stdBasisVec d` is orthonormal over $\mathbb{C}$. -/
theorem stdBasisVec_orthonormal (d : ℕ) : Orthonormal ℂ (stdBasisVec d) := by
  rw [orthonormal_iff_ite]
  intro α β
  rw [stdBasisVec_def, stdBasisVec_def, EuclideanSpace.inner_single_left]
  simp

/-- The columns of any $d \times d$ unitary matrix form an orthonormal family in
`EuclideanSpace ℂ (Fin d)`. -/
theorem unitary_col_orthonormal {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) : Orthonormal ℂ (matColState U) := by
  rw [orthonormal_iff_ite]
  intro α β
  rw [inner_matColState, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_apply]

/-- For any $U \in \mathcal{U}(d)$ and $j \in \mathbb{N}$, the columns of $U^j$ form an
orthonormal family in `EuclideanSpace ℂ (Fin d)`. -/
theorem unitary_pow_col_orthonormal {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (j : ℕ) :
    Orthonormal ℂ (matColState (U ^ j)) :=
  unitary_col_orthonormal (Submonoid.pow_mem (Matrix.unitaryGroup (Fin d) ℂ) hU j)

/-- Unitary matrices act isometrically with respect to the complex inner product on
`EuclideanSpace ℂ (Fin d)`. -/
theorem inner_toEuclideanLin_of_unitary {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (φ ψ : EuclideanSpace ℂ (Fin d)) :
    ⟪Matrix.toEuclideanLin U φ, Matrix.toEuclideanLin U ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  rw [inner_eq_sum_star, inner_eq_sum_star]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  calc ∑ α : Fin d, star (∑ γ : Fin d, U α γ * φ γ) * (∑ β : Fin d, U α β * ψ β)
      = ∑ γ : Fin d, ∑ β : Fin d, (∑ α : Fin d, star (U α γ) * U α β) * (star (φ γ) * ψ β) := by
        simp_rw [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
    _ = ∑ γ : Fin d, ∑ β : Fin d, (1 : Matrix (Fin d) (Fin d) ℂ) γ β * (star (φ γ) * ψ β) := by
        refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
        have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M γ β)
          (Matrix.mem_unitaryGroup_iff'.mp hU)
        rw [show (∑ α : Fin d, star (U α γ) * U α β) = (1 : Matrix (Fin d) (Fin d) ℂ) γ β by
          simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose] using h]
    _ = ∑ γ : Fin d, star (φ γ) * ψ γ :=
        Finset.sum_congr rfl fun γ _ ↦ by simp [Matrix.one_apply]

end BasisAndProjectors

/-! ### 2. Mutually Unbiased Bases and Cyclic MUB -/

section MutuallyUnbiasedBases

/-- Two orthonormal families $\varphi, \psi$ of $d$ vectors in `EuclideanSpace ℂ (Fin d)` are
unbiased if $|\langle\varphi_\alpha, \psi_\beta\rangle|^2 = 1 / d$ for all $\alpha, \beta$. -/
def IsUnbiasedBasisPair {d : ℕ} (φ ψ : Fin d → EuclideanSpace ℂ (Fin d)) : Prop :=
  Orthonormal ℂ φ ∧ Orthonormal ℂ ψ ∧ ∀ α β, ‖⟪φ α, ψ β⟫_ℂ‖ ^ 2 = 1 / (d : ℝ)

lemma isUnbiasedBasisPair_def {d : ℕ} (φ ψ : Fin d → EuclideanSpace ℂ (Fin d)) :
    IsUnbiasedBasisPair φ ψ = (Orthonormal ℂ φ ∧ Orthonormal ℂ ψ ∧
      ∀ α β, ‖⟪φ α, ψ β⟫_ℂ‖ ^ 2 = 1 / (d : ℝ)) := by rfl

@[simp, grind =] lemma isUnbiasedBasisPair_iff {d : ℕ} {φ ψ : Fin d → EuclideanSpace ℂ (Fin d)} :
    IsUnbiasedBasisPair φ ψ ↔ Orthonormal ℂ φ ∧ Orthonormal ℂ ψ ∧
      ∀ α β, ‖⟪φ α, ψ β⟫_ℂ‖ ^ 2 = 1 / (d : ℝ) := by rfl

/-- A family of $m$ orthonormal bases in `EuclideanSpace ℂ (Fin d)` is mutually unbiased (MUB)
if every pair of distinct bases is unbiased. -/
def IsMUB {d m : ℕ} (B : Fin m → Fin d → EuclideanSpace ℂ (Fin d)) : Prop :=
  (∀ i, Orthonormal ℂ (B i)) ∧ ∀ ⦃i j⦄, i ≠ j → IsUnbiasedBasisPair (B i) (B j)

lemma isMUB_def {d m : ℕ} (B : Fin m → Fin d → EuclideanSpace ℂ (Fin d)) :
    IsMUB B = ((∀ i, Orthonormal ℂ (B i)) ∧
      ∀ ⦃i j⦄, i ≠ j → IsUnbiasedBasisPair (B i) (B j)) := by rfl

@[simp, grind =] lemma isMUB_iff {d m : ℕ} {B : Fin m → Fin d → EuclideanSpace ℂ (Fin d)} :
    IsMUB B ↔ (∀ i, Orthonormal ℂ (B i)) ∧
      ∀ ⦃i j⦄, i ≠ j → IsUnbiasedBasisPair (B i) (B j) := by rfl

/-- A unitary matrix $U \in \mathcal{U}(d)$ generates a maximal set of cyclic MUB if the columns
of $U^0, U^1, \dots, U^d$ form $d + 1$ mutually unbiased bases. -/
def IsCyclicMUB (d : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
    IsMUB (fun (j : Fin (d + 1)) (β : Fin d) ↦ matColState (U ^ (j : ℕ)) β)

lemma isCyclicMUB_def (d : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) :
    IsCyclicMUB d U = (U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      IsMUB (fun (j : Fin (d + 1)) (β : Fin d) ↦ matColState (U ^ (j : ℕ)) β)) := by rfl

@[simp, grind =] lemma isCyclicMUB_iff (d : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) :
    IsCyclicMUB d U ↔ U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      IsMUB (fun (j : Fin (d + 1)) (β : Fin d) ↦ matColState (U ^ (j : ℕ)) β) := by rfl

end MutuallyUnbiasedBases

/-! ### 3. Symmetric Subspace Projector, $t$-Copy States, Frame Potential, and Projective Designs -/

section TensorPowerAndDesigns

/-- The $t$-copy operator $|\psi\rangle\langle\psi|^{\otimes t}$ on $(\mathbb{C}^d)^{\otimes t}$
indexed by multi-indices `Fin t → Fin d`. -/
noncomputable def tensorPowerProj {d : ℕ} (t : ℕ) (ψ : EuclideanSpace ℂ (Fin d)) :
    Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ :=
  Matrix.of fun i j ↦ (∏ r : Fin t, ψ (i r)) * star (∏ r : Fin t, ψ (j r))

lemma tensorPowerProj_def {d : ℕ} (t : ℕ) (ψ : EuclideanSpace ℂ (Fin d)) :
    tensorPowerProj t ψ =
      Matrix.of fun i j ↦ (∏ r : Fin t, ψ (i r)) * star (∏ r : Fin t, ψ (j r)) := by rfl

@[simp, grind =] lemma tensorPowerProj_apply {d : ℕ} (t : ℕ) (ψ : EuclideanSpace ℂ (Fin d))
    (i j : Fin t → Fin d) :
    tensorPowerProj t ψ i j = (∏ r : Fin t, ψ (i r)) * star (∏ r : Fin t, ψ (j r)) := by rfl

@[simp] lemma tensorPowerProj_conjTranspose {d : ℕ} (t : ℕ) (ψ : EuclideanSpace ℂ (Fin d)) :
    (tensorPowerProj t ψ)ᴴ = tensorPowerProj t ψ := by
  ext i j
  simp [mul_comm]

/-- The trace of `tensorPowerProj t ψ` equals $\|\psi\|^{2t}$. -/
@[simp] theorem trace_tensorPowerProj {d : ℕ} (t : ℕ) (ψ : EuclideanSpace ℂ (Fin d)) :
    (tensorPowerProj t ψ).trace = (‖ψ‖ ^ (2 * t) : ℂ) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, tensorPowerProj_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [(Fintype.prod_sum (fun (_ : Fin t) (α : Fin d) ↦ ψ α * star (ψ α))).symm]
  have hsum : (∑ α : Fin d, ψ α * star (ψ α)) = (‖ψ‖ ^ 2 : ℂ) := by
    rw [← sum_star_mul_self_eq_norm_sq ψ]
    exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hsum, ← pow_mul, mul_comm 2 t]

/-- The trace of `tensorPowerProj t φ * tensorPowerProj t ψ` equals
$\|\langle\varphi, \psi\rangle_{\mathbb{C}}\|^{2t}$. -/
@[simp] theorem trace_tensorPowerProj_mul {d : ℕ} (t : ℕ) (φ ψ : EuclideanSpace ℂ (Fin d)) :
    (tensorPowerProj t φ * tensorPowerProj t ψ).trace = (‖⟪φ, ψ⟫_ℂ‖ ^ (2 * t) : ℂ) := by
  rw [Matrix.trace]
  have hfactor : ∀ i ∈ Finset.univ, (tensorPowerProj t φ * tensorPowerProj t ψ).diag i =
      ((∏ r, φ (i r)) * star (∏ r, ψ (i r))) *
        ∑ j : Fin t → Fin d, star (∏ r, φ (j r)) * (∏ r, ψ (j r)) := fun i _ ↦ by
    simp only [Matrix.diag_apply, Matrix.mul_apply, tensorPowerProj_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h1 : (∑ i : Fin t → Fin d, (∏ r, φ (i r)) * star (∏ r, ψ (i r))) = ⟪ψ, φ⟫_ℂ ^ t := by
    simp only [star_prod, ← Finset.prod_mul_distrib]
    rw [(Fintype.prod_sum (fun (_ : Fin t) (α : Fin d) ↦ φ α * star (ψ α))).symm]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
  have h2 : (∑ j : Fin t → Fin d, star (∏ r, φ (j r)) * (∏ r, ψ (j r))) = ⟪φ, ψ⟫_ℂ ^ t := by
    simp only [star_prod, ← Finset.prod_mul_distrib]
    rw [(Fintype.prod_sum (fun (_ : Fin t) (α : Fin d) ↦ star (φ α) * ψ α)).symm]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    exact (inner_eq_sum_star φ ψ).symm
  rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul, h1, h2, ← mul_pow,
    ← inner_conj_symm ψ φ, ← Complex.star_def, star_mul_self_complex,
    Complex.ofReal_pow, ← pow_mul, mul_comm 2 t]

/-- The tensor-factor permutation matrix $P_\sigma$ on $(\mathbb{C}^d)^{\otimes t}$ for
$\sigma \in S_t$, with entries $(P_\sigma)_{i, j} = \prod_{r=1}^t \delta_{i_r, j_{\sigma(r)}}$. -/
noncomputable def permMatrix (d t : ℕ) (σ : Equiv.Perm (Fin t)) :
    Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ :=
  Matrix.of fun i j ↦ if (∀ r, i r = j (σ r)) then 1 else 0

lemma permMatrix_def (d t : ℕ) (σ : Equiv.Perm (Fin t)) :
    permMatrix d t σ = Matrix.of fun i j ↦ if (∀ r, i r = j (σ r)) then 1 else 0 := by rfl

@[simp, grind =] lemma permMatrix_apply (d t : ℕ) (σ : Equiv.Perm (Fin t)) (i j : Fin t → Fin d) :
    permMatrix d t σ i j = if (∀ r, i r = j (σ r)) then 1 else 0 := by rfl

private lemma permMatrix_mul (d t : ℕ) (σ τ : Equiv.Perm (Fin t)) :
    permMatrix d t σ * permMatrix d t τ = permMatrix d t (τ * σ) := by
  ext i k
  simp only [Matrix.mul_apply, permMatrix_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Finset.sum_eq_single (fun r ↦ k (τ r))]
  · simp
    rfl
  · intro j _ hj
    have hnot : ¬ ∀ r, j r = k (τ r) := fun h ↦ hj (funext h)
    simp [hnot]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma permMatrix_conjTranspose (d t : ℕ) (σ : Equiv.Perm (Fin t)) :
    (permMatrix d t σ)ᴴ = permMatrix d t σ⁻¹ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, permMatrix_apply]
  have hiff : (∀ r, j r = i (σ r)) ↔ (∀ r, i r = j (σ⁻¹ r)) :=
    ⟨fun h r ↦ by rw [h (σ⁻¹ r)]; simp, fun h r ↦ by rw [h (σ r)]; simp⟩
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · simp

private lemma permMatrix_mul_tensorPowerProj {d : ℕ} (t : ℕ) (σ : Equiv.Perm (Fin t))
    (ψ : EuclideanSpace ℂ (Fin d)) :
    permMatrix d t σ * tensorPowerProj t ψ = tensorPowerProj t ψ := by
  ext i k
  simp only [Matrix.mul_apply, permMatrix_apply, tensorPowerProj_apply]
  rw [Finset.sum_eq_single (fun r ↦ i (σ⁻¹ r))]
  · rw [Equiv.prod_comp σ⁻¹ (fun r ↦ ψ (i r))]
    simp
  · intro j _ hj
    simp [show ¬ ∀ r, i r = j (σ r) from fun h ↦ hj (funext fun r ↦ by rw [h (σ⁻¹ r)]; simp)]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- The symmetric-subspace orthogonal projector
$\Pi_{\mathrm{sym}} = \frac{1}{t!} \sum_{\sigma \in S_t} P_\sigma$ on
$(\mathbb{C}^d)^{\otimes t}$. -/
noncomputable def symSubspaceProj (d t : ℕ) : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ :=
  (1 / (Nat.factorial t : ℂ)) • ∑ σ : Equiv.Perm (Fin t), permMatrix d t σ

lemma symSubspaceProj_def (d t : ℕ) :
    symSubspaceProj d t =
      (1 / (Nat.factorial t : ℂ)) • ∑ σ : Equiv.Perm (Fin t), permMatrix d t σ := by rfl

lemma symSubspaceProj_apply (d t : ℕ) (i j : Fin t → Fin d) :
    symSubspaceProj d t i j =
      (1 / (Nat.factorial t : ℂ)) * ∑ σ : Equiv.Perm (Fin t), permMatrix d t σ i j := by
  simp [symSubspaceProj_def, Matrix.sum_apply]

@[simp] lemma symSubspaceProj_conjTranspose (d t : ℕ) :
    (symSubspaceProj d t)ᴴ = symSubspaceProj d t := by
  rw [symSubspaceProj_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hstar : star (1 / (Nat.factorial t : ℂ)) = 1 / (Nat.factorial t : ℂ) := by simp
  rw [hstar]
  congr 1
  simp_rw [permMatrix_conjTranspose]
  exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin t)))
    (fun σ ↦ permMatrix d t σ⁻¹) (fun σ ↦ permMatrix d t σ) (fun _ ↦ rfl)

/-- The symmetric subspace projector is idempotent:
$\Pi_{\mathrm{sym}}^2 = \Pi_{\mathrm{sym}}$. -/
@[simp] theorem symSubspaceProj_mul_self (d t : ℕ) :
    symSubspaceProj d t * symSubspaceProj d t = symSubspaceProj d t := by
  rw [symSubspaceProj_def, Matrix.smul_mul, mul_smul_comm, smul_smul, Finset.sum_mul]
  have hinner : ∀ σ : Equiv.Perm (Fin t),
      permMatrix d t σ * (∑ τ : Equiv.Perm (Fin t), permMatrix d t τ) =
        ∑ ρ : Equiv.Perm (Fin t), permMatrix d t ρ := fun σ ↦ by
    rw [Finset.mul_sum]
    simp_rw [permMatrix_mul]
    exact Fintype.sum_equiv (Equiv.mulRight σ)
      (fun τ ↦ permMatrix d t (τ * σ)) (fun ρ ↦ permMatrix d t ρ) (fun _ ↦ rfl)
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)]

/-- Left multiplication by $\Pi_{\mathrm{sym}}$ fixes every $t$-copy state operator. -/
@[simp] theorem symSubspaceProj_mul_tensorPowerProj {d : ℕ} (t : ℕ)
    (ψ : EuclideanSpace ℂ (Fin d)) :
    symSubspaceProj d t * tensorPowerProj t ψ = tensorPowerProj t ψ := by
  rw [symSubspaceProj_def, Matrix.smul_mul, Finset.sum_mul]
  simp_rw [permMatrix_mul_tensorPowerProj]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)), one_smul]

/-- Right multiplication by $\Pi_{\mathrm{sym}}$ fixes every $t$-copy state operator. -/
@[simp] theorem tensorPowerProj_mul_symSubspaceProj {d : ℕ} (t : ℕ)
    (ψ : EuclideanSpace ℂ (Fin d)) :
    tensorPowerProj t ψ * symSubspaceProj d t = tensorPowerProj t ψ := by
  have h := congrArg Matrix.conjTranspose (symSubspaceProj_mul_tensorPowerProj t ψ)
  rwa [Matrix.conjTranspose_mul, symSubspaceProj_conjTranspose, tensorPowerProj_conjTranspose] at h

/-- The $t$-th order frame potential
$F_t = \frac{1}{|s|^2} \sum_{i, j \in s} |\langle\psi_i, \psi_j\rangle|^{2t}$ of an ensemble
indexed by $s$. -/
noncomputable def framePotential {d : ℕ} (t : ℕ) {ι : Type*} (s : Finset ι)
    (ψ : ι → EuclideanSpace ℂ (Fin d)) : ℝ :=
  (1 / ((s.card : ℝ) ^ 2)) * ∑ i ∈ s, ∑ j ∈ s, ‖⟪ψ i, ψ j⟫_ℂ‖ ^ (2 * t)

lemma framePotential_def {d : ℕ} (t : ℕ) {ι : Type*} (s : Finset ι)
    (ψ : ι → EuclideanSpace ℂ (Fin d)) :
    framePotential t s ψ =
      (1 / ((s.card : ℝ) ^ 2)) * ∑ i ∈ s, ∑ j ∈ s, ‖⟪ψ i, ψ j⟫_ℂ‖ ^ (2 * t) := by rfl

/-- The $t$-th order Welch lower bound $W(d, t) = \binom{d + t - 1}{t}^{-1}$. -/
noncomputable def welchBound (d t : ℕ) : ℝ := 1 / (Nat.choose (d + t - 1) t : ℝ)

lemma welchBound_def (d t : ℕ) : welchBound d t = 1 / (Nat.choose (d + t - 1) t : ℝ) := by rfl

/-- The empirical $t$-copy average operator
$S_t = \frac{1}{|s|} \sum_{i \in s} |\psi_i\rangle\langle\psi_i|^{\otimes t}$. -/
noncomputable def empiricalTensorProj {d : ℕ} (t : ℕ) {ι : Type*} (s : Finset ι)
    (ψ : ι → EuclideanSpace ℂ (Fin d)) : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ :=
  (1 / (s.card : ℂ)) • ∑ i ∈ s, tensorPowerProj t (ψ i)

lemma empiricalTensorProj_def {d : ℕ} (t : ℕ) {ι : Type*} (s : Finset ι)
    (ψ : ι → EuclideanSpace ℂ (Fin d)) :
    empiricalTensorProj t s ψ = (1 / (s.card : ℂ)) • ∑ i ∈ s, tensorPowerProj t (ψ i) := by rfl

lemma empiricalTensorProj_apply {d : ℕ} (t : ℕ) {ι : Type*} (s : Finset ι)
    (ψ : ι → EuclideanSpace ℂ (Fin d)) (α β : Fin t → Fin d) :
    empiricalTensorProj t s ψ α β =
      (1 / (s.card : ℂ)) * ∑ i ∈ s, tensorPowerProj t (ψ i) α β := by
  simp [empiricalTensorProj_def, Matrix.sum_apply]

@[simp] lemma empiricalTensorProj_conjTranspose {d : ℕ} (t : ℕ) {ι : Type*} (s : Finset ι)
    (ψ : ι → EuclideanSpace ℂ (Fin d)) :
    (empiricalTensorProj t s ψ)ᴴ = empiricalTensorProj t s ψ := by
  rw [empiricalTensorProj_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hstar : star (1 / (s.card : ℂ)) = 1 / (s.card : ℂ) := by simp
  rw [hstar]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ tensorPowerProj_conjTranspose t (ψ i)

/-- A finite nonempty family of unit vectors in `EuclideanSpace ℂ (Fin d)` is a complex
projective $t$-design if its uniform $t$-copy average equals the normalized symmetric-subspace
projector $\binom{d + t - 1}{t}^{-1} \Pi_{\mathrm{sym}}$. -/
def IsComplexProjectiveDesign (d t : ℕ) {ι : Type*} (s : Finset ι)
    (ψ : ι → EuclideanSpace ℂ (Fin d)) : Prop :=
  s.Nonempty ∧ (∀ i ∈ s, ‖ψ i‖ = 1) ∧
    (1 / (s.card : ℂ)) • ∑ i ∈ s, tensorPowerProj t (ψ i) =
      (1 / (Nat.choose (d + t - 1) t : ℂ)) • symSubspaceProj d t

lemma isComplexProjectiveDesign_def (d t : ℕ) {ι : Type*} (s : Finset ι)
    (ψ : ι → EuclideanSpace ℂ (Fin d)) :
    IsComplexProjectiveDesign d t s ψ = (s.Nonempty ∧ (∀ i ∈ s, ‖ψ i‖ = 1) ∧
      (1 / (s.card : ℂ)) • ∑ i ∈ s, tensorPowerProj t (ψ i) =
        (1 / (Nat.choose (d + t - 1) t : ℂ)) • symSubspaceProj d t) := by rfl

@[simp, grind =] lemma isComplexProjectiveDesign_iff (d t : ℕ) {ι : Type*} (s : Finset ι)
    (ψ : ι → EuclideanSpace ℂ (Fin d)) :
    IsComplexProjectiveDesign d t s ψ ↔ s.Nonempty ∧ (∀ i ∈ s, ‖ψ i‖ = 1) ∧
      (1 / (s.card : ℂ)) • ∑ i ∈ s, tensorPowerProj t (ψ i) =
        (1 / (Nat.choose (d + t - 1) t : ℂ)) • symSubspaceProj d t := by rfl

/-- Weighted complex projective $t$-design predicate with probability weights $w$ on $s$
($w_i \ge 0$ and $\sum_{i \in s} w_i = 1$). -/
def IsWeightedComplexProjectiveDesign (d t : ℕ) {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (ψ : ι → EuclideanSpace ℂ (Fin d)) : Prop :=
  (∀ i ∈ s, 0 ≤ w i) ∧ (∑ i ∈ s, w i = 1) ∧ (∀ i ∈ s, ‖ψ i‖ = 1) ∧
    ∑ i ∈ s, (w i : ℂ) • tensorPowerProj t (ψ i) =
      (1 / (Nat.choose (d + t - 1) t : ℂ)) • symSubspaceProj d t

lemma isWeightedComplexProjectiveDesign_def (d t : ℕ) {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (ψ : ι → EuclideanSpace ℂ (Fin d)) :
    IsWeightedComplexProjectiveDesign d t s w ψ = ((∀ i ∈ s, 0 ≤ w i) ∧ (∑ i ∈ s, w i = 1) ∧
      (∀ i ∈ s, ‖ψ i‖ = 1) ∧ ∑ i ∈ s, (w i : ℂ) • tensorPowerProj t (ψ i) =
        (1 / (Nat.choose (d + t - 1) t : ℂ)) • symSubspaceProj d t) := by rfl

@[simp, grind =] lemma isWeightedComplexProjectiveDesign_iff (d t : ℕ) {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (ψ : ι → EuclideanSpace ℂ (Fin d)) :
    IsWeightedComplexProjectiveDesign d t s w ψ ↔ (∀ i ∈ s, 0 ≤ w i) ∧ (∑ i ∈ s, w i = 1) ∧
      (∀ i ∈ s, ‖ψ i‖ = 1) ∧ ∑ i ∈ s, (w i : ℂ) • tensorPowerProj t (ψ i) =
        (1 / (Nat.choose (d + t - 1) t : ℂ)) • symSubspaceProj d t := by rfl

end TensorPowerAndDesigns

/-! ### 4. Simplex $t$-Designs, Cyclic Measurements, Cyclic Designs, and Decoherence -/

section SimplexCyclicDecoherence

/-- The uniform probability vector $(1/d, \dots, 1/d)$ on `Fin d`. -/
noncomputable def uniformProbVec (d : ℕ) : Fin d → ℝ := fun _ ↦ 1 / (d : ℝ)

lemma uniformProbVec_def (d : ℕ) : uniformProbVec d = fun _ ↦ 1 / (d : ℝ) := by rfl

@[simp, grind =] lemma uniformProbVec_apply (d : ℕ) (α : Fin d) :
    uniformProbVec d α = 1 / (d : ℝ) := by rfl

/-- For $1 \le d$, `uniformProbVec d` satisfies `ProbabilityTheory.IsProbDist`. -/
theorem uniformProbVec_isProbDist {d : ℕ} (hd : 1 ≤ d) :
    ProbabilityTheory.IsProbDist (uniformProbVec d) := by
  rw [ProbabilityTheory.isProbDist_iff]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  refine ⟨fun _ ↦ div_nonneg zero_le_one hd_pos.le, ?_⟩
  simp only [uniformProbVec_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega))

/-- Flat Dirichlet-Beta expectation
$\frac{(d - 1)! \prod_{\alpha=1}^d \kappa_\alpha!}{(d - 1 + \sum_{\alpha=1}^d \kappa_\alpha)!}$
of the monomial $\prod_{\alpha=1}^d p_\alpha^{\kappa_\alpha}$ over the $(d - 1)$-dimensional
probability simplex. -/
noncomputable def simplexMonomialExpectation (d : ℕ) (κ : Fin d → ℕ) : ℝ :=
  ((Nat.factorial (d - 1) : ℝ) * ∏ α, (Nat.factorial (κ α) : ℝ)) /
    (Nat.factorial (d - 1 + ∑ α, κ α) : ℝ)

lemma simplexMonomialExpectation_def (d : ℕ) (κ : Fin d → ℕ) :
    simplexMonomialExpectation d κ =
      ((Nat.factorial (d - 1) : ℝ) * ∏ α, (Nat.factorial (κ α) : ℝ)) /
        (Nat.factorial (d - 1 + ∑ α, κ α) : ℝ) := by rfl

private lemma sum_pi_single_nat {d : ℕ} (α : Fin d) (k : ℕ) :
    (∑ β : Fin d, (Pi.single α k : Fin d → ℕ) β) = k := by
  rw [Finset.sum_eq_single α] <;> simp (config := { contextual := true }) [Pi.single_eq_of_ne]

private lemma prod_factorial_pi_single {d : ℕ} (α : Fin d) (k : ℕ) :
    (∏ β : Fin d, (Nat.factorial ((Pi.single α k : Fin d → ℕ) β) : ℝ)) =
      (Nat.factorial k : ℝ) := by
  rw [Finset.prod_eq_single α] <;> simp (config := { contextual := true }) [Pi.single_eq_of_ne]

/-- The flat simplex expectation of $p_\alpha$ equals $1 / d$. -/
theorem simplexMonomialExpectation_single_one {d : ℕ} (α : Fin d) :
    simplexMonomialExpectation d (Pi.single α 1) = 1 / (d : ℝ) := by
  have hd : 1 ≤ d := Nat.succ_le_of_lt α.pos
  rw [simplexMonomialExpectation_def, prod_factorial_pi_single α 1, sum_pi_single_nat α 1]
  have hsub : d - 1 + 1 = d := by omega
  have hfac : Nat.factorial d = d * Nat.factorial (d - 1) := by
    conv_lhs => rw [← hsub]
    rw [Nat.factorial_succ, hsub]
  rw [Nat.factorial_one, Nat.cast_one, mul_one, hsub, hfac, Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - 1))]

/-- The flat simplex expectation of $p_\alpha^2$ equals $\frac{2}{d(d + 1)}$. -/
theorem simplexMonomialExpectation_single_two {d : ℕ} (α : Fin d) :
    simplexMonomialExpectation d (Pi.single α 2) = 2 / ((d : ℝ) * ((d : ℝ) + 1)) := by
  have hd : 1 ≤ d := Nat.succ_le_of_lt α.pos
  rw [simplexMonomialExpectation_def, prod_factorial_pi_single α 2, sum_pi_single_nat α 2]
  have hsub1 : d - 1 + 2 = d + 1 := by omega
  have hsub2 : d - 1 + 1 = d := by omega
  have hfac : Nat.factorial (d + 1) = (d + 1) * (d * Nat.factorial (d - 1)) := by
    rw [Nat.factorial_succ]
    congr 1
    conv_lhs => rw [← hsub2]
    rw [Nat.factorial_succ, hsub2]
  rw [hsub1, hfac]
  push_cast
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  norm_num
  field_simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0), hd1,
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - 1))]

/-- The $\mathbb{R}$-linear flat Lebesgue expectation functional $\langle \cdot \rangle_{\Delta_d}$
on `MvPolynomial (Fin d) ℝ`. -/
noncomputable def simplexExpectation (d : ℕ) : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ where
  toFun f := f.coeff.sum fun κ c ↦ c * simplexMonomialExpectation d κ
  map_add' f g := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
  map_smul' r f := by
    rw [AddMonoidAlgebra.coeff_smul, RingHom.id_apply,
      Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), smul_eq_mul, Finsupp.mul_sum]
    exact Finset.sum_congr rfl fun κ _ ↦ by simp [smul_eq_mul, mul_assoc]

lemma simplexExpectation_def (d : ℕ) :
    (simplexExpectation d : MvPolynomial (Fin d) ℝ → ℝ) =
      fun f ↦ f.coeff.sum fun κ c ↦ c * simplexMonomialExpectation d κ := by rfl

lemma simplexExpectation_apply (d : ℕ) (f : MvPolynomial (Fin d) ℝ) :
    simplexExpectation d f = f.coeff.sum fun κ c ↦ c * simplexMonomialExpectation d κ := by rfl

@[simp, grind =] lemma simplexExpectation_monomial (d : ℕ) (κ : Fin d →₀ ℕ) (c : ℝ) :
    simplexExpectation d (MvPolynomial.monomial κ c) = c * simplexMonomialExpectation d κ := by
  change (Finsupp.single κ c).sum (fun κ c ↦ c * simplexMonomialExpectation d κ) = _
  exact Finsupp.sum_single_index (zero_mul _)

/-- A finite nonempty family of probability distributions (`ProbabilityTheory.IsProbDist`) on
`Fin d` is a simplex $t$-design if the empirical average of every polynomial of total degree at
most $t$ equals its flat Lebesgue simplex expectation `simplexExpectation d f`. -/
def IsSimplexDesign (d t : ℕ) {ι : Type*} (s : Finset ι) (p : ι → Fin d → ℝ) : Prop :=
  s.Nonempty ∧ (∀ i ∈ s, ProbabilityTheory.IsProbDist (p i)) ∧
    ∀ f : MvPolynomial (Fin d) ℝ, f.totalDegree ≤ t →
      (1 / (s.card : ℝ)) * ∑ i ∈ s, MvPolynomial.eval (p i) f = simplexExpectation d f

lemma isSimplexDesign_def (d t : ℕ) {ι : Type*} (s : Finset ι) (p : ι → Fin d → ℝ) :
    IsSimplexDesign d t s p = (s.Nonempty ∧ (∀ i ∈ s, ProbabilityTheory.IsProbDist (p i)) ∧
      ∀ f : MvPolynomial (Fin d) ℝ, f.totalDegree ≤ t →
        (1 / (s.card : ℝ)) * ∑ i ∈ s, MvPolynomial.eval (p i) f = simplexExpectation d f) := by rfl

@[simp, grind =] lemma isSimplexDesign_iff (d t : ℕ) {ι : Type*} (s : Finset ι)
    (p : ι → Fin d → ℝ) :
    IsSimplexDesign d t s p ↔ s.Nonempty ∧ (∀ i ∈ s, ProbabilityTheory.IsProbDist (p i)) ∧
      ∀ f : MvPolynomial (Fin d) ℝ, f.totalDegree ≤ t →
        (1 / (s.card : ℝ)) * ∑ i ∈ s, MvPolynomial.eval (p i) f = simplexExpectation d f := by rfl

/-- The $(k + 1) d$ cyclic measurement vectors formed by the columns of $U^0, U^1, \dots, U^k$. -/
noncomputable def cyclicMeasurementVectors (d k : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) :
    Fin (k + 1) × Fin d → EuclideanSpace ℂ (Fin d) :=
  fun p ↦ matColState (U ^ (p.1 : ℕ)) p.2

lemma cyclicMeasurementVectors_def (d k : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) :
    cyclicMeasurementVectors d k U = fun p ↦ matColState (U ^ (p.1 : ℕ)) p.2 := by rfl

@[simp, grind =] lemma cyclicMeasurementVectors_apply (d k : ℕ) (U : Matrix (Fin d) (Fin d) ℂ)
    (j : Fin (k + 1)) (β : Fin d) :
    cyclicMeasurementVectors d k U (j, β) = matColState (U ^ (j : ℕ)) β := by rfl

/-- For $U \in \mathcal{U}(d)$ and $j_1 \le j_2$, the inner product between column $\beta_1$ of
$U^{j_1}$ and column $\beta_2$ of $U^{j_2}$ equals $(U^{j_2 - j_1})_{\beta_1, \beta_2}$. -/
theorem inner_cyclicMeasurementVectors_of_le {d k : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) {j₁ j₂ : Fin (k + 1)} (hj : (j₁ : ℕ) ≤ (j₂ : ℕ))
    (β₁ β₂ : Fin d) :
    ⟪cyclicMeasurementVectors d k U (j₁, β₁), cyclicMeasurementVectors d k U (j₂, β₂)⟫_ℂ =
      (U ^ ((j₂ : ℕ) - (j₁ : ℕ))) β₁ β₂ := by
  rw [cyclicMeasurementVectors_apply, cyclicMeasurementVectors_apply, inner_matColState]
  have hpow : U ^ (j₂ : ℕ) = U ^ (j₁ : ℕ) * U ^ ((j₂ : ℕ) - (j₁ : ℕ)) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  have hunit : (U ^ (j₁ : ℕ))ᴴ * U ^ (j₁ : ℕ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp
      (Submonoid.pow_mem (Matrix.unitaryGroup (Fin d) ℂ) hU (j₁ : ℕ))
  rw [hpow, ← Matrix.mul_assoc, hunit, Matrix.one_mul]

/-- A unitary matrix $U \in \mathcal{U}(d)$ generates a cyclic $t$-design of order $k$ if the
$(k + 1) d$ columns of $U^0, U^1, \dots, U^k$ form a complex projective $t$-design. -/
def IsCyclicDesign (d k t : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
    IsComplexProjectiveDesign d t Finset.univ (cyclicMeasurementVectors d k U)

lemma isCyclicDesign_def (d k t : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) :
    IsCyclicDesign d k t U = (U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      IsComplexProjectiveDesign d t Finset.univ (cyclicMeasurementVectors d k U)) := by rfl

@[simp, grind =] lemma isCyclicDesign_iff (d k t : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) :
    IsCyclicDesign d k t U ↔ U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      IsComplexProjectiveDesign d t Finset.univ (cyclicMeasurementVectors d k U) := by rfl

/-- Decoherence of a state vector $\psi$ with respect to a vector family $b$:
$p_\alpha = |\langle\psi, b_\alpha\rangle|^2$. -/
noncomputable def decohereState {d : ℕ} (b : Fin d → EuclideanSpace ℂ (Fin d))
    (ψ : EuclideanSpace ℂ (Fin d)) : Fin d → ℝ :=
  fun α ↦ ‖⟪ψ, b α⟫_ℂ‖ ^ 2

lemma decohereState_def {d : ℕ} (b : Fin d → EuclideanSpace ℂ (Fin d))
    (ψ : EuclideanSpace ℂ (Fin d)) : decohereState b ψ = fun α ↦ ‖⟪ψ, b α⟫_ℂ‖ ^ 2 := by rfl

@[simp, grind =] lemma decohereState_apply {d : ℕ} (b : Fin d → EuclideanSpace ℂ (Fin d))
    (ψ : EuclideanSpace ℂ (Fin d)) (α : Fin d) :
    decohereState b ψ α = ‖⟪ψ, b α⟫_ℂ‖ ^ 2 := by rfl

/-- Decoherence of any unit vector $\psi$ with respect to an `Orthonormal ℂ` basis $b$ is a
classical probability distribution (`ProbabilityTheory.IsProbDist`). -/
theorem decohereState_isProbDist {d : ℕ} {b : Fin d → EuclideanSpace ℂ (Fin d)}
    (hb : Orthonormal ℂ b) {ψ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) :
    ProbabilityTheory.IsProbDist (decohereState b ψ) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun _ ↦ sq_nonneg _, ?_⟩
  have hsumC : (∑ α : Fin d, ((‖⟪ψ, b α⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    have hterm : ∀ α ∈ Finset.univ, ((‖⟪ψ, b α⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
        ∑ β : Fin d, ∑ γ : Fin d, star (ψ β) * stateProj (b α) β γ * ψ γ := fun α _ ↦ by
      rw [← mul_star_self_complex ⟪ψ, b α⟫_ℂ, inner_eq_sum_star, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      simp only [star_mul', star_star, stateProj_apply]
      ring
    have hreord : ∀ β ∈ Finset.univ,
        (∑ α : Fin d, ∑ γ : Fin d, star (ψ β) * stateProj (b α) β γ * ψ γ) =
          ∑ γ : Fin d, star (ψ β) * (∑ α : Fin d, stateProj (b α) β γ) * ψ γ := fun β _ ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun γ _ ↦ by simp_rw [Finset.mul_sum, Finset.sum_mul]
    have hcomp : ∀ β γ : Fin d, (∑ α : Fin d, stateProj (b α) β γ) =
        (1 : Matrix (Fin d) (Fin d) ℂ) β γ := fun β γ ↦ by
      simpa [Matrix.sum_apply] using
        congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M β γ) (orthonormal_sum_stateProj_eq_one hb)
    have hdiag : ∀ β ∈ Finset.univ,
        (∑ γ : Fin d, star (ψ β) * (∑ α : Fin d, stateProj (b α) β γ) * ψ γ) =
          star (ψ β) * ψ β := fun β _ ↦ by
      simp_rw [hcomp]
      rw [Finset.sum_eq_single β]
      · simp
      · intro γ _ hγβ
        simp [Ne.symm hγβ]
      · intro hmem
        exact absurd (Finset.mem_univ β) hmem
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.sum_congr rfl hreord,
      Finset.sum_congr rfl hdiag, sum_star_mul_self_eq_norm_sq ψ, hψ]
    simp
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using hsumC)

/-- Decoherence of a state $\psi$ with respect to $b$ equals the main diagonal of the rotated
projector $W |\psi\rangle\langle\psi| W^\dagger$, where
$W_{\alpha\beta} = \overline{b_\alpha(\beta)}$ has the conjugate basis vectors as rows. -/
theorem decohereState_eq_diag_conj {d : ℕ} (b : Fin d → EuclideanSpace ℂ (Fin d))
    (ψ : EuclideanSpace ℂ (Fin d)) (α : Fin d) :
    ((Matrix.of fun γ β ↦ star (b γ β)) * stateProj ψ *
      (Matrix.of fun γ β ↦ star (b γ β))ᴴ) α α = (decohereState b ψ α : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.of_apply, stateProj_apply, Matrix.conjTranspose_apply,
    star_star, decohereState_apply]
  have hcomm : (∑ γ : Fin d, (∑ β : Fin d, star (b α β) * (ψ β * star (ψ γ))) * b α γ) =
      (∑ β : Fin d, star (b α β) * ψ β) * (∑ γ : Fin d, star (ψ γ) * b α γ) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ by ring
  rw [hcomm, ← inner_eq_sum_star (b α) ψ, ← inner_eq_sum_star ψ (b α),
    ← inner_conj_symm ψ (b α), ← Complex.star_def, mul_star_self_complex, norm_star]

/-- Decoherence of an indexed ensemble $\{\psi_i\}$ with respect to a vector family $b$. -/
noncomputable def decohereEnsemble {d : ℕ} {ι : Type*}
    (b : Fin d → EuclideanSpace ℂ (Fin d)) (ψ : ι → EuclideanSpace ℂ (Fin d)) : ι → Fin d → ℝ :=
  fun i ↦ decohereState b (ψ i)

lemma decohereEnsemble_def {d : ℕ} {ι : Type*}
    (b : Fin d → EuclideanSpace ℂ (Fin d)) (ψ : ι → EuclideanSpace ℂ (Fin d)) :
    decohereEnsemble b ψ = fun i ↦ decohereState b (ψ i) := by rfl

@[simp, grind =] lemma decohereEnsemble_apply {d : ℕ} {ι : Type*}
    (b : Fin d → EuclideanSpace ℂ (Fin d)) (ψ : ι → EuclideanSpace ℂ (Fin d))
    (i : ι) (α : Fin d) : decohereEnsemble b ψ i α = ‖⟪ψ i, b α⟫_ℂ‖ ^ 2 := by rfl

end SimplexCyclicDecoherence

/-! ### 5. Unistochastic Matrices, Flat/Fourier Benchmark, Complex Hadamard, and Approx Designs -/

section MatricesAndApproximateDesigns

/-- A real $d \times d$ matrix $B$ is unistochastic if it is doubly stochastic
(`B ∈ doublyStochastic ℝ (Fin d)`) and admits a unitary lift $U \in \mathcal{U}(d)$ satisfying
$B_{\alpha\beta} = \|U_{\alpha\beta}\|^2$ for all $\alpha, \beta$. -/
def IsUnistochastic {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  B ∈ doublyStochastic ℝ (Fin d) ∧
    ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ, ∀ α β, B α β = ‖U α β‖ ^ 2

lemma isUnistochastic_def {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    IsUnistochastic B = (B ∈ doublyStochastic ℝ (Fin d) ∧
      ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ, ∀ α β, B α β = ‖U α β‖ ^ 2) := by rfl

@[simp, grind =] lemma isUnistochastic_iff {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} :
    IsUnistochastic B ↔ B ∈ doublyStochastic ℝ (Fin d) ∧
      ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ, ∀ α β, B α β = ‖U α β‖ ^ 2 := by rfl

/-- For any $U \in \mathcal{U}(d)$, the entrywise squared-modulus matrix $(\|U_{\alpha\beta}\|^2)$
is unistochastic. -/
theorem isUnistochastic_entrywiseNormSq {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    IsUnistochastic (Matrix.of fun α β ↦ ‖U α β‖ ^ 2) := by
  refine ⟨mem_doublyStochastic_iff_sum.mpr ⟨fun _ _ ↦ sq_nonneg _,
    fun α ↦ Complex.ofReal_injective ?_, fun β ↦ Complex.ofReal_injective ?_⟩,
    U, hU, fun _ _ ↦ rfl⟩
  · have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M α α)
      (Matrix.mem_unitaryGroup_iff.mp hU)
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq] at h
    simpa [Complex.ofReal_sum] using
      (Finset.sum_congr rfl fun β _ ↦ (mul_star_self_complex (U α β)).symm).trans h
  · have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M β β)
      (Matrix.mem_unitaryGroup_iff'.mp hU)
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq] at h
    simpa [Complex.ofReal_sum] using
      (Finset.sum_congr rfl fun α _ ↦ (star_mul_self_complex (U α β)).symm).trans h

/-- The flat $d \times d$ matrix with constant entries $B_{\alpha\beta} = 1 / d$. -/
noncomputable def flatBistochasticMat (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun _ _ ↦ 1 / (d : ℝ)

lemma flatBistochasticMat_def (d : ℕ) :
    flatBistochasticMat d = Matrix.of fun _ _ ↦ 1 / (d : ℝ) := by rfl

@[simp, grind =] lemma flatBistochasticMat_apply (d : ℕ) (α β : Fin d) :
    flatBistochasticMat d α β = 1 / (d : ℝ) := by rfl

/-- The discrete Fourier matrix $F_{\alpha\beta} = \frac{1}{\sqrt{d}} e^{2\pi i \alpha\beta / d}$
of order $d$. -/
noncomputable def fourierUnitaryMat (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun α β ↦
    ((1 / Real.sqrt d : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * (α : ℝ) * (β : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I)

lemma fourierUnitaryMat_def (d : ℕ) :
    fourierUnitaryMat d = Matrix.of fun α β : Fin d ↦
      ((1 / Real.sqrt d : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (α : ℝ) * (β : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) := by rfl

@[simp, grind =] lemma fourierUnitaryMat_apply (d : ℕ) (α β : Fin d) :
    fourierUnitaryMat d α β =
      ((1 / Real.sqrt d : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (α : ℝ) * (β : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) := by rfl

/-- For $1 \le d$, `flatBistochasticMat d` belongs to `doublyStochastic ℝ (Fin d)`. -/
theorem flatBistochasticMat_mem_doublyStochastic {d : ℕ} (hd : 1 ≤ d) :
    flatBistochasticMat d ∈ doublyStochastic ℝ (Fin d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ ↦ div_nonneg zero_le_one hd_pos.le, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hd_ne]

/-- For $1 \le d$, the discrete Fourier matrix `fourierUnitaryMat d` is unitary. -/
theorem fourierUnitaryMat_mem_unitaryGroup {d : ℕ} (hd : 1 ≤ d) :
    fourierUnitaryMat d ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  have hdR_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hdR_ne : (d : ℝ) ≠ 0 := hdR_pos.ne'
  have hdC_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext α β
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourierUnitaryMat_apply,
    star_mul', Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
  have hstar_exp : ∀ γ : Fin d,
      (starRingEnd ℂ)
        (Complex.exp (((2 * Real.pi * (β : ℝ) * (γ : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((-(2 * Real.pi * (β : ℝ) * (γ : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    intro γ
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_natCast,
      Complex.conj_I, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_natCast]
    ring
  let θ : ℝ := 2 * Real.pi * ((α : ℝ) - (β : ℝ)) / (d : ℝ)
  let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hterm : ∀ γ : Fin d,
      (((1 / Real.sqrt d : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (α : ℝ) * (γ : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I)) *
      (((1 / Real.sqrt d : ℝ) : ℂ) *
        Complex.exp (((-(2 * Real.pi * (β : ℝ) * (γ : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I)) =
      (1 / (d : ℂ)) * z ^ (γ : ℕ) := by
    intro γ
    have hsqrt : ((1 / Real.sqrt d : ℝ) : ℂ) * ((1 / Real.sqrt d : ℝ) : ℂ) = 1 / (d : ℂ) := by
      rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt hdR_pos.le]
      simp
    have hexp :
        Complex.exp (((2 * Real.pi * (α : ℝ) * (γ : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-(2 * Real.pi * (β : ℝ) * (γ : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I) =
        z ^ (γ : ℕ) := by
      rw [← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      dsimp [θ]
      push_cast
      ring
    calc
      (((1 / Real.sqrt d : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (α : ℝ) * (γ : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I)) *
        (((1 / Real.sqrt d : ℝ) : ℂ) *
          Complex.exp (((-(2 * Real.pi * (β : ℝ) * (γ : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I))
        = (((1 / Real.sqrt d : ℝ) : ℂ) * ((1 / Real.sqrt d : ℝ) : ℂ)) *
            (Complex.exp (((2 * Real.pi * (α : ℝ) * (γ : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) *
              Complex.exp
                (((-(2 * Real.pi * (β : ℝ) * (γ : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I)) := by ring
      _ = (1 / (d : ℂ)) * z ^ (γ : ℕ) := by rw [hsqrt, hexp]
  simp_rw [hstar_exp, hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  by_cases hαβ : α = β
  · subst hαβ
    have hz1 : z = 1 := by
      dsimp [z, θ]
      simp
    simp [hz1, inv_mul_cancel₀ hdC_ne]
  · simp only [hαβ, ↓reduceIte]
    have hzd : z ^ d = 1 := by
      dsimp [z, θ]
      rw [← Complex.exp_nat_mul]
      have harg : (d : ℂ) * (((2 * Real.pi * ((α : ℝ) - (β : ℝ)) / (d : ℝ) : ℝ) : ℂ) *
          Complex.I) = (((α : ℤ) - (β : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hdC_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((α : ℤ) - (β : ℤ))
    have hzne : z ≠ 1 := by
      intro hz1
      have hre : Complex.re z = 1 := by rw [hz1, Complex.one_re]
      have hre_cos : Complex.re z = Real.cos θ := by
        dsimp [z]
        rw [Complex.exp_ofReal_mul_I_re]
      have habs_pos : (1 : ℝ) ≤ |(α : ℝ) - (β : ℝ)| := by
        have hne_nat : (α : ℕ) ≠ (β : ℕ) := fun h ↦ hαβ (Fin.ext h)
        rcases lt_or_gt_of_ne hne_nat with hlt | hgt
        · have hsub : (1 : ℝ) ≤ (β : ℝ) - (α : ℝ) := by
            have : (α : ℕ) + 1 ≤ (β : ℕ) := Nat.succ_le_of_lt hlt
            have : ((α : ℕ) : ℝ) + 1 ≤ ((β : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          rw [abs_sub_comm, abs_of_pos (by linarith)]
          exact hsub
        · have hsub : (1 : ℝ) ≤ (α : ℝ) - (β : ℝ) := by
            have : (β : ℕ) + 1 ≤ (α : ℕ) := Nat.succ_le_of_lt hgt
            have : ((β : ℕ) : ℝ) + 1 ≤ ((α : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          rw [abs_of_pos (by linarith)]
          exact hsub
      have habs_lt : |(α : ℝ) - (β : ℝ)| < (d : ℝ) := by
        have hα_lt : (α : ℝ) < (d : ℝ) := by exact_mod_cast α.isLt
        have hβ_lt : (β : ℝ) < (d : ℝ) := by exact_mod_cast β.isLt
        have hα_nn : (0 : ℝ) ≤ (α : ℝ) := Nat.cast_nonneg _
        have hβ_nn : (0 : ℝ) ≤ (β : ℝ) := Nat.cast_nonneg _
        rw [abs_lt]
        constructor <;> linarith
      let φ : ℝ := Real.pi * |(α : ℝ) - (β : ℝ)| / (d : ℝ)
      have hφ_pos : 0 < φ := by
        dsimp [φ]
        positivity
      have hφ_lt : φ < Real.pi := by
        dsimp [φ]
        rw [div_lt_iff₀ hdR_pos]
        nlinarith [Real.pi_pos]
      have hcos_lt_one : Real.cos φ < 1 := by
        simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hφ_lt.le hφ_pos
      have hcos_gt_neg : -1 < Real.cos φ := by
        simpa using Real.cos_lt_cos_of_nonneg_of_le_pi hφ_pos.le le_rfl hφ_lt
      have h2φ : |θ| = 2 * φ := by
        dsimp [θ, φ]
        rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
          abs_of_pos hdR_pos]
        ring
      have hcos_θ : Real.cos θ < 1 := by
        rw [← Real.cos_abs, h2φ, Real.cos_two_mul]
        nlinarith
      linarith
    have hsum0 : (∑ i ∈ Finset.range d, z ^ i) = 0 := by
      have hgeom := geom_sum_mul z d
      rw [hzd, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hzne)
    rw [hsum0, mul_zero]

/-- For $1 \le d$, the flat bistochastic matrix $B_{\alpha\beta} = 1 / d$ is unistochastic,
witnessed by the discrete Fourier unitary matrix `fourierUnitaryMat d`. -/
theorem isUnistochastic_flatBistochasticMat {d : ℕ} (hd : 1 ≤ d) :
    IsUnistochastic (flatBistochasticMat d) := by
  have hdR_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  refine ⟨flatBistochasticMat_mem_doublyStochastic hd,
    fourierUnitaryMat d, fourierUnitaryMat_mem_unitaryGroup hd, fun α β ↦ ?_⟩
  rw [flatBistochasticMat_apply, fourierUnitaryMat_apply, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), one_div_pow, Real.sq_sqrt hdR_pos.le]

/-- A $d \times d$ complex matrix $H$ is a complex Hadamard matrix if
$H H^\dagger = d\,\mathbb{I}_d$ and $\|H_{\alpha\beta}\| = 1$ for all $\alpha, \beta$. -/
def IsComplexHadamard {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  H * Hᴴ = (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ∧ ∀ α β, ‖H α β‖ = 1

lemma isComplexHadamard_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) :
    IsComplexHadamard H = (H * Hᴴ = (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ∧
      ∀ α β, ‖H α β‖ = 1) := by rfl

@[simp, grind =] lemma isComplexHadamard_iff {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} :
    IsComplexHadamard H ↔ H * Hᴴ = (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ∧
      ∀ α β, ‖H α β‖ = 1 := by rfl

/-- The $2 \times 2$ principal submatrix of $H$ indexed by $(\alpha, \beta)$ with entries
$H_{\alpha\alpha}, H_{\alpha\beta}, H_{\beta\alpha}, H_{\beta\beta}$. -/
def principalSubmatrix2 {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (α β : Fin d) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ H (if i = 0 then α else β) (if j = 0 then α else β)

lemma principalSubmatrix2_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (α β : Fin d) :
    principalSubmatrix2 H α β =
      Matrix.of fun i j ↦ H (if i = 0 then α else β) (if j = 0 then α else β) := by rfl

@[simp, grind =] lemma principalSubmatrix2_apply {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ)
    (α β : Fin d) (i j : Fin 2) :
    principalSubmatrix2 H α β i j = H (if i = 0 then α else β) (if j = 0 then α else β) := by rfl

/-- A complex Hadamard matrix $H$ is robust if every $2 \times 2$ principal submatrix
`principalSubmatrix2 H α β` for $\alpha \ne \beta$ is a $2 \times 2$ complex Hadamard matrix. -/
def IsRobustComplexHadamard {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  IsComplexHadamard H ∧ ∀ ⦃α β : Fin d⦄, α ≠ β → IsComplexHadamard (principalSubmatrix2 H α β)

lemma isRobustComplexHadamard_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) :
    IsRobustComplexHadamard H = (IsComplexHadamard H ∧
      ∀ ⦃α β : Fin d⦄, α ≠ β → IsComplexHadamard (principalSubmatrix2 H α β)) := by rfl

@[simp, grind =] lemma isRobustComplexHadamard_iff {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} :
    IsRobustComplexHadamard H ↔ IsComplexHadamard H ∧
      ∀ ⦃α β : Fin d⦄, α ≠ β → IsComplexHadamard (principalSubmatrix2 H α β) := by rfl

/-- A real $d \times d$ matrix $H$ is a skew Hadamard matrix if $H H^\top = d\,\mathbb{I}_d$,
$H_{\alpha\beta} \in \{\pm 1\}$ for all $\alpha, \beta$, and $H + H^\top = 2\mathbb{I}_d$. -/
def IsSkewHadamard {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  H * Hᵀ = (d : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
    (∀ α β, H α β = 1 ∨ H α β = -1) ∧
    H + Hᵀ = (2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)

lemma isSkewHadamard_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    IsSkewHadamard H = (H * Hᵀ = (d : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      (∀ α β, H α β = 1 ∨ H α β = -1) ∧
      H + Hᵀ = (2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by rfl

@[simp, grind =] lemma isSkewHadamard_iff {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} :
    IsSkewHadamard H ↔ H * Hᵀ = (d : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      (∀ α β, H α β = 1 ∨ H α β = -1) ∧
      H + Hᵀ = (2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

/-- A finite nonempty family of unit vectors in `EuclideanSpace ℂ (Fin d)` is an
$\varepsilon$-approximate complex projective $t$-design if its $t$-th order frame potential
equals $(1 + \varepsilon)\,W(d, t)$. -/
def IsApproxComplexProjectiveDesign (d t : ℕ) (ε : ℝ) {ι : Type*} (s : Finset ι)
    (ψ : ι → EuclideanSpace ℂ (Fin d)) : Prop :=
  s.Nonempty ∧ (∀ i ∈ s, ‖ψ i‖ = 1) ∧ framePotential t s ψ = (1 + ε) * welchBound d t

lemma isApproxComplexProjectiveDesign_def (d t : ℕ) (ε : ℝ) {ι : Type*} (s : Finset ι)
    (ψ : ι → EuclideanSpace ℂ (Fin d)) :
    IsApproxComplexProjectiveDesign d t ε s ψ = (s.Nonempty ∧ (∀ i ∈ s, ‖ψ i‖ = 1) ∧
      framePotential t s ψ = (1 + ε) * welchBound d t) := by rfl

@[simp, grind =] lemma isApproxComplexProjectiveDesign_iff (d t : ℕ) (ε : ℝ) {ι : Type*}
    (s : Finset ι) (ψ : ι → EuclideanSpace ℂ (Fin d)) :
    IsApproxComplexProjectiveDesign d t ε s ψ ↔ s.Nonempty ∧ (∀ i ∈ s, ‖ψ i‖ = 1) ∧
      framePotential t s ψ = (1 + ε) * welchBound d t := by rfl

end MatricesAndApproximateDesigns

end Papers.arxiv_2404_18847
