module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Malavolta, Tomoyuki Morimae, Michael
   Walter, Takashi Yamakawa, "Exponential Quantum One-Wayness and EFI Pairs", arXiv:2404.13699,
   https://arxiv.org/abs/2404.13699. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13699.QuantumGates
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Analysis.CStarAlgebra.Matrix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantum Register Operations, Tensor Powers, and QPT Circuit Models

This module establishes the quantum-information and complexity-theoretic infrastructure for
`arXiv:2404.13699`:

* Register-splitting equivalences (`splitBitsEquiv`, `partialTraceSuffix`, `partialTracePrefix`)
  and index-relabeling invariance for `IsDensityMatrix`, `traceDistance`, and `rootFidelity`.
* Tensor powers of density matrices and POVMs (`tensorPowerMatrix`, `tensorPowerVec`,
  `tensorPowerPOVM`, `tensorBitsEquiv`), together with multiplicativity of `rootFidelity` on
  Kronecker products and tensor powers.
* Uniform and non-uniform QPT circuit models (`UniformQPTCircuit`, `NonUniformQPTAdversary`,
  `NonUniformQPTDistinguisher`, `NonUniformQPTKeyAdversary`, `NonUniformQPTBindingAdversary`)
  built over the universal `QGateCode` gate set with `Turing.MultiTapeTM.ComputableInPolyTime`
  uniformity and `Cslib.PolynomiallyBounded` resource bounds.
* The canonical commitment binding operator (`bindingMatrix`, `bindingNorm`) and its exact
  Uhlmann characterization against `rootFidelity`.

## Main definitions

* `Papers.arxiv_2404_13699.splitBitsEquiv`, `partialTraceSuffix`, `partialTracePrefix`
* `Papers.arxiv_2404_13699.tensorBitsEquiv`, `tensorPowerMatrix`, `tensorPowerPOVM`
* `Papers.arxiv_2404_13699.UniformQPTCircuit`, `NonUniformQPTAdversary`,
  `NonUniformQPTDistinguisher`, `NonUniformQPTKeyAdversary`, `NonUniformQPTBindingAdversary`
* `Papers.arxiv_2404_13699.bindingMatrix`, `bindingNorm`

## Main results

* `Papers.arxiv_2404_13699.rootFidelity_kronecker`, `rootFidelity_tensorPower`:
  multiplicativity of root fidelity.
* `Papers.arxiv_2404_13699.NonUniformQPTDistinguisher.abs_acceptProb_sub_le_traceDistance`:
  distinguishing advantage is bounded by trace distance.
* `Papers.arxiv_2404_13699.bindingNorm_le_rootFidelity`,
  `Papers.arxiv_2404_13699.exists_unitary_bindingNorm_eq_rootFidelity`: Uhlmann
  characterization of statistical binding.
-/

public section

namespace Papers.arxiv_2404_13699

open Matrix Cslib Cslib.Quantum Finset Turing.MultiTapeTM
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Register Splitting and Reindexing -/

/-- Equivalence splitting an `(a + b)`-qubit bitstring into its prefix `Fin a → Bool` and suffix
`Fin b → Bool`. -/
def splitBitsEquiv (a b : ℕ) : (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun x := (fun i => x (Fin.castAdd b i), fun j => x (Fin.natAdd a j))
  invFun p := Fin.addCases p.1 p.2
  left_inv x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [Fin.addCases_left]
    · simp [Fin.addCases_right]
  right_inv p := by
    ext i <;> simp [Fin.addCases_left, Fin.addCases_right]

theorem splitBitsEquiv_symm_castAdd (a b : ℕ) (x : Fin a → Bool) (y : Fin b → Bool) (i : Fin a) :
    (splitBitsEquiv a b).symm (x, y) (Fin.castAdd b i) = x i := by
  simp [splitBitsEquiv]

theorem splitBitsEquiv_symm_natAdd (a b : ℕ) (x : Fin a → Bool) (y : Fin b → Bool) (j : Fin b) :
    (splitBitsEquiv a b).symm (x, y) (Fin.natAdd a j) = y j := by
  simp [splitBitsEquiv]

theorem splitBitsEquiv_fst (a b : ℕ) (x : Fin (a + b) → Bool) (i : Fin a) :
    (splitBitsEquiv a b x).1 i = x (Fin.castAdd b i) := by
  rfl

theorem splitBitsEquiv_snd (a b : ℕ) (x : Fin (a + b) → Bool) (j : Fin b) :
    (splitBitsEquiv a b x).2 j = x (Fin.natAdd a j) := by
  rfl

/-- Isometric reindexing of a state vector along a basis equivalence `e : ι ≃ κ`. -/
def reindexVec {ι κ : Type*} (e : ι ≃ κ) (ψ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ κ :=
  WithLp.toLp 2 (fun k => ψ.ofLp (e.symm k))

theorem reindexVec_apply {ι κ : Type*} (e : ι ≃ κ) (ψ : EuclideanSpace ℂ ι) (k : κ) :
    (reindexVec e ψ).ofLp k = ψ.ofLp (e.symm k) := by rfl

theorem norm_reindexVec {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (ψ : EuclideanSpace ℂ ι) : ‖reindexVec e ψ‖ = ‖ψ‖ := by
  have hsq : ‖reindexVec e ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa [reindexVec_apply] using e.symm.sum_comp fun i : ι => ‖ψ.ofLp i‖ ^ 2
  nlinarith [norm_nonneg (reindexVec e ψ), norm_nonneg ψ]

theorem reindex_pureState {ι κ : Type*} (e : ι ≃ κ) (ψ : EuclideanSpace ℂ ι) :
    Matrix.reindex e e (pureState ψ) = pureState (reindexVec e ψ) := by
  ext i j
  simp [Matrix.reindex_apply, pureState_apply, reindexVec_apply]

theorem isDensityMatrix_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) : IsDensityMatrix (Matrix.reindex e e ρ) := by
  refine ⟨hρ.posSemidef.submatrix e.symm, ?_⟩
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using
    (e.symm.sum_comp fun i : ι => ρ i i).trans hρ.trace_eq_one

/-- Unitary permutation matrix realizing `Matrix.reindex e e A = P * A * Pᴴ`. -/
def reindexMatrix {ι κ : Type*} [DecidableEq κ] (e : ι ≃ κ) : Matrix κ ι ℂ :=
  Matrix.of fun k i => if k = e i then 1 else 0

theorem reindexMatrix_apply {ι κ : Type*} [DecidableEq κ] (e : ι ≃ κ) (k : κ) (i : ι) :
    reindexMatrix e k i = if k = e i then 1 else 0 := by rfl

theorem reindexMatrix_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (e : ι ≃ κ) (ψ : EuclideanSpace ℂ ι) (k : κ) :
    (reindexMatrix e *ᵥ ψ.ofLp) k = ψ.ofLp (e.symm k) := by
  simp only [Matrix.mulVec, dotProduct, reindexMatrix_apply]
  rw [Finset.sum_eq_single (e.symm k)
    (fun i _ hi => by
      rw [ite_eq_right (fun h => hi (by rw [h, Equiv.symm_apply_apply])), zero_mul])
    (fun h => (h (Finset.mem_univ _)).elim)]
  simp

theorem reindexMatrix_conjTranspose_mul {ι κ : Type*} [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) :
    (reindexMatrix e)ᴴ * reindexMatrix e = 1 := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, reindexMatrix, of_apply, Matrix.one_apply,
    apply_ite star, star_one, star_zero]
  rw [Finset.sum_eq_single (e i)
    (fun k _ hk => by simp [hk])
    (fun habs => (habs (Finset.mem_univ _)).elim)]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : e i ≠ e j := fun h => hij (e.injective h)
    simp [hij, hne]

theorem reindexMatrix_mul_conjTranspose {ι κ : Type*} [Fintype ι]
    [DecidableEq κ] (e : ι ≃ κ) :
    reindexMatrix e * (reindexMatrix e)ᴴ = 1 := by
  ext k l
  simp only [Matrix.mul_apply, conjTranspose_apply, reindexMatrix, of_apply, Matrix.one_apply,
    apply_ite star, star_one, star_zero]
  rw [Finset.sum_eq_single (e.symm k)
    (fun i _ hi => by
      have hne : k ≠ e i := fun h => hi (e.symm_apply_eq.mpr h).symm
      simp [hne])
    (fun habs => (habs (Finset.mem_univ _)).elim)]
  simp only [Equiv.apply_symm_apply, ↓reduceIte]
  by_cases hkl : k = l
  · subst hkl; simp
  · have hne : l ≠ k := Ne.symm hkl
    simp [hkl, hne]

theorem reindex_eq_mul_conjTranspose {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    Matrix.reindex e e A = reindexMatrix e * A * (reindexMatrix e)ᴴ := by
  ext k l
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, conjTranspose_apply,
    reindexMatrix, of_apply, apply_ite star, star_one, star_zero]
  rw [Finset.sum_eq_single (e.symm l)
    (fun j _ hj => by
      have hne : l ≠ e j := fun h => hj (e.symm_apply_eq.mpr h).symm
      simp [hne])
    (fun habs => (habs (Finset.mem_univ _)).elim)]
  simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one]
  rw [Finset.sum_eq_single (e.symm k)
    (fun i _ hi => by
      have hne : k ≠ e i := fun h => hi (e.symm_apply_eq.mpr h).symm
      simp [hne])
    (fun habs => (habs (Finset.mem_univ _)).elim)]
  simp

theorem traceDistance_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (ρ σ : Matrix ι ι ℂ) :
    traceDistance (Matrix.reindex e e ρ) (Matrix.reindex e e σ) = traceDistance ρ σ := by
  rw [reindex_eq_mul_conjTranspose e ρ, reindex_eq_mul_conjTranspose e σ,
    ← densityConj_apply, ← densityConj_apply]
  exact traceDistance_densityConj (reindexMatrix_conjTranspose_mul e) ρ σ

theorem rootFidelity_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity (Matrix.reindex e e ρ) (Matrix.reindex e e σ) = rootFidelity ρ σ := by
  let F := Matrix.reindexStarAlgEquiv ℂ ℂ e
  have hsqrt (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
      CFC.sqrt (Matrix.reindex e e A) = Matrix.reindex e e (CFC.sqrt A) := by
    have hpos : (Matrix.reindex e e (CFC.sqrt A)).PosSemidef :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).submatrix e.symm
    have hsq : Matrix.reindex e e (CFC.sqrt A) * Matrix.reindex e e (CFC.sqrt A) =
        Matrix.reindex e e A := by
      change F (CFC.sqrt A) * F (CFC.sqrt A) = F A
      rw [← map_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg]
    rw [← hsq]
    exact CFC.sqrt_mul_self _ hpos.nonneg
  rw [rootFidelity, rootFidelity, hsqrt ρ hρ, hsqrt σ hσ]
  have hmul : Matrix.reindex e e (CFC.sqrt ρ) * Matrix.reindex e e (CFC.sqrt σ) =
      Matrix.reindex e e (CFC.sqrt ρ * CFC.sqrt σ) := by
    change F (CFC.sqrt ρ) * F (CFC.sqrt σ) = F (CFC.sqrt ρ * CFC.sqrt σ)
    exact (map_mul F _ _).symm
  rw [hmul, reindex_eq_mul_conjTranspose e]
  exact Matrix.traceNorm_isometry_conj (reindexMatrix_conjTranspose_mul e) _

/-- Trace out the suffix `b` qubits of an `(a + b)`-qubit state, keeping the prefix `a` qubits. -/
def partialTraceSuffix (a b : ℕ)
    (ρ : Matrix (Fin (a + b) → Bool) (Fin (a + b) → Bool) ℂ) :
    Matrix (Fin a → Bool) (Fin a → Bool) ℂ :=
  partialTraceRight (Matrix.reindex (splitBitsEquiv a b) (splitBitsEquiv a b) ρ)

/-- Trace out the prefix `a` qubits of an `(a + b)`-qubit state, keeping the suffix `b` qubits. -/
def partialTracePrefix (a b : ℕ)
    (ρ : Matrix (Fin (a + b) → Bool) (Fin (a + b) → Bool) ℂ) :
    Matrix (Fin b → Bool) (Fin b → Bool) ℂ :=
  partialTraceLeft (Matrix.reindex (splitBitsEquiv a b) (splitBitsEquiv a b) ρ)

theorem isDensityMatrix_partialTraceSuffix (a b : ℕ)
    {ρ : Matrix (Fin (a + b) → Bool) (Fin (a + b) → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (partialTraceSuffix a b ρ) :=
  (isDensityMatrix_reindex (splitBitsEquiv a b) hρ).partialTraceRight

theorem partialTraceSuffix_apply (a b : ℕ)
    (ρ : Matrix (Fin (a + b) → Bool) (Fin (a + b) → Bool) ℂ) (x y : Fin a → Bool) :
    partialTraceSuffix a b ρ x y =
      ∑ r : Fin b → Bool,
        ρ ((splitBitsEquiv a b).symm (x, r)) ((splitBitsEquiv a b).symm (y, r)) := by
  simp [partialTraceSuffix, partialTraceRight_apply, Matrix.reindex_apply, Matrix.submatrix_apply]

theorem isDensityMatrix_partialTracePrefix (a b : ℕ)
    {ρ : Matrix (Fin (a + b) → Bool) (Fin (a + b) → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (partialTracePrefix a b ρ) :=
  (isDensityMatrix_reindex (splitBitsEquiv a b) hρ).partialTraceLeft

/-! ### Tensor Powers and Multiplicativity of Root Fidelity -/

/-- Equivalence splitting `k * m` qubits into `k` blocks of `m` qubits each. -/
def tensorBitsEquiv (m k : ℕ) : (Fin (k * m) → Bool) ≃ (Fin k → Fin m → Bool) where
  toFun x i j := x ⟨i.1 * m + j.1, by
    have hi := i.2; have hj := j.2
    have : (i.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m hi
    nlinarith⟩
  invFun f r :=
    if hm : m = 0 then False.elim (by rw [hm, mul_zero] at r; exact Fin.elim0 r)
    else
      have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      f ⟨r.1 / m, (Nat.div_lt_iff_lt_mul hmpos).mpr r.2⟩ ⟨r.1 % m, Nat.mod_lt r.1 hmpos⟩
  left_inv x := by
    funext r
    by_cases hm : m = 0
    · exfalso; rw [hm, mul_zero] at r; exact Fin.elim0 r
    · simp only [hm, ↓reduceDIte]
      congr 1; exact Fin.ext (Nat.div_add_mod' r.1 m)
  right_inv f := by
    funext i j
    have hm : m ≠ 0 := by
      intro h; rw [h] at j; exact Fin.elim0 j
    simp only [hm, ↓reduceDIte]
    have hpos : 0 < m := Nat.pos_of_ne_zero hm
    have hdiv : (i.1 * m + j.1) / m = i.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt j.2, zero_add]
    have hmod : (i.1 * m + j.1) % m = j.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
    congr 1 <;> exact Fin.ext (by assumption)

theorem tensorBitsEquiv_apply (m k : ℕ) (x : Fin (k * m) → Bool) (i : Fin k) (j : Fin m) :
    tensorBitsEquiv m k x i j = x ⟨i.1 * m + j.1, by
      have hi := i.2; have hj := j.2
      have : (i.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m hi
      nlinarith⟩ := by
  rfl

/-- `k`-fold tensor power of a square matrix `A` on `Fin k → ι`. -/
def tensorPowerMatrix {ι : Type*} (k : ℕ) (A : Matrix ι ι ℂ) :
    Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  Matrix.of fun x y => ∏ i : Fin k, A (x i) (y i)

theorem tensorPowerMatrix_apply {ι : Type*} (k : ℕ) (A : Matrix ι ι ℂ) (x y : Fin k → ι) :
    tensorPowerMatrix k A x y = ∏ i : Fin k, A (x i) (y i) := by rfl

theorem tensorPowerMatrix_mul {ι : Type*} [Fintype ι] (k : ℕ) (A B : Matrix ι ι ℂ) :
    tensorPowerMatrix k A * tensorPowerMatrix k B = tensorPowerMatrix k (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, tensorPowerMatrix_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i j => A (x i) j * B j (y i)).symm

theorem tensorPowerMatrix_conjTranspose {ι : Type*} (k : ℕ) (A : Matrix ι ι ℂ) :
    (tensorPowerMatrix k A)ᴴ = tensorPowerMatrix k Aᴴ := by
  ext x y
  simp [conjTranspose_apply, tensorPowerMatrix_apply]

theorem tensorPowerMatrix_one {ι : Type*} [DecidableEq ι] (k : ℕ) :
    tensorPowerMatrix k (1 : Matrix ι ι ℂ) = 1 := by
  ext x y
  simp only [tensorPowerMatrix_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i : Fin k, x i ≠ y i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem tensorPowerMatrix_trace {ι : Type*} [Fintype ι] (k : ℕ) (A : Matrix ι ι ℂ) :
    (tensorPowerMatrix k A).trace = A.trace ^ k := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorPowerMatrix_apply]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (j : ι) => A j j)]
  simp

theorem tensorPowerMatrix_posSemidef {ι : Type*} [Finite ι] (k : ℕ)
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : (tensorPowerMatrix k A).PosSemidef := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsq : A = (CFC.sqrt A)ᴴ * CFC.sqrt A := by
    have hH : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
    rw [hH, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  rw [hsq, ← tensorPowerMatrix_mul, ← tensorPowerMatrix_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem isDensityMatrix_tensorPower {ι : Type*} [Fintype ι] (k : ℕ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) : IsDensityMatrix (tensorPowerMatrix k ρ) :=
  ⟨tensorPowerMatrix_posSemidef k hρ.posSemidef, by
    rw [tensorPowerMatrix_trace, hρ.trace_eq_one, one_pow]⟩

/-- `k`-fold tensor power of a state vector `ψ`. -/
def tensorPowerVec {ι : Type*} (k : ℕ) (ψ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (Fin k → ι) :=
  WithLp.toLp 2 (fun x => ∏ i : Fin k, ψ.ofLp (x i))

theorem tensorPowerMatrix_pureState {ι : Type*} (k : ℕ) (ψ : EuclideanSpace ℂ ι) :
    tensorPowerMatrix k (pureState ψ) = pureState (tensorPowerVec k ψ) := by
  ext x y
  simp [tensorPowerMatrix_apply, pureState_apply, tensorPowerVec, Finset.prod_mul_distrib]

/-- Product POVM on `Fin k → ι` obtained by applying `M i` independently to each copy `i`. -/
def tensorPowerPOVM {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (k : ℕ)
    (M : Fin k → POVM α ι) : POVM (Fin k → α) (Fin k → ι) where
  effect a := Matrix.of fun x y => ∏ i : Fin k, (M i).effect (a i) (x i) (y i)
  posSemidef a := by
    have hfac (i : Fin k) : (M i).effect (a i) =
        (CFC.sqrt ((M i).effect (a i)))ᴴ * CFC.sqrt ((M i).effect (a i)) := by
      have hH : (CFC.sqrt ((M i).effect (a i)))ᴴ = CFC.sqrt ((M i).effect (a i)) :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
      rw [hH, CFC.sqrt_mul_sqrt_self _ ((M i).posSemidef (a i)).nonneg]
    let B : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
      Matrix.of fun x y => ∏ i : Fin k, CFC.sqrt ((M i).effect (a i)) (x i) (y i)
    have heq : (Matrix.of fun x y => ∏ i : Fin k, (M i).effect (a i) (x i) (y i)) = Bᴴ * B := by
      ext x y
      simp only [Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply, B]
      have hprod : ∏ i : Fin k, (M i).effect (a i) (x i) (y i) =
          ∏ i : Fin k, ∑ z : ι,
            star (CFC.sqrt ((M i).effect (a i)) z (x i)) *
              CFC.sqrt ((M i).effect (a i)) z (y i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        conv_lhs => rw [hfac i]
        rw [Matrix.mul_apply]
        simp [conjTranspose_apply]
      rw [hprod, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.prod_mul_distrib, Complex.star_def, map_prod (starRingEnd ℂ)]
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self B
  sum_effect := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply]
    have hsum (i : Fin k) : ∑ a : α, (M i).effect a (x i) (y i) = if x i = y i then 1 else 0 := by
      have h1 := congrFun (congrFun (M i).sum_effect (x i)) (y i)
      simpa [Matrix.sum_apply, Matrix.one_apply] using h1
    rw [← Fintype.prod_sum (fun i a => (M i).effect a (x i) (y i))]
    simp only [hsum]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [ite_eq_right hxy]
      obtain ⟨i, hi⟩ : ∃ i : Fin k, x i ≠ y i := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem tensorPowerPOVM_effect_apply {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (k : ℕ) (M : Fin k → POVM α ι) (a : Fin k → α) (x y : Fin k → ι) :
    (tensorPowerPOVM k M).effect a x y = ∏ i : Fin k, (M i).effect (a i) (x i) (y i) := by
  rfl

theorem tensorPowerPOVM_densityProb {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (k : ℕ) (M : Fin k → POVM α ι) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (a : Fin k → α) :
    (tensorPowerPOVM k M).densityProb (tensorPowerMatrix k ρ) a =
      ∏ i : Fin k, (M i).densityProb ρ (a i) := by
  have hcomplex :
      ((tensorPowerPOVM k M).effect a * tensorPowerMatrix k ρ).trace =
        ∏ i : Fin k, ((M i).effect (a i) * ρ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, tensorPowerPOVM,
      tensorPowerMatrix_apply, Matrix.of_apply]
    have h1 : ∀ x : Fin k → ι,
        (∑ z : Fin k → ι, (∏ i, (M i).effect (a i) (x i) (z i)) * ∏ i, ρ (z i) (x i)) =
          ∏ i : Fin k, ∑ u : ι, (M i).effect (a i) (x i) u * ρ u (x i) := fun x => by
      simp_rw [← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum fun i u => (M i).effect (a i) (x i) u * ρ u (x i)).symm
    simp_rw [h1]
    exact (Fintype.prod_sum fun i x => ∑ u : ι, (M i).effect (a i) x u * ρ u x).symm
  have hreal (i : Fin k) :
      ((M i).effect (a i) * ρ).trace = (((M i).densityProb ρ (a i) : ℝ) : ℂ) := by
    have hnn := Matrix.PosSemidef.trace_mul_nonneg ((M i).posSemidef (a i)) hρ
    exact Complex.ext rfl (by simp [POVM.densityProb, (Complex.nonneg_iff.mp hnn).2.symm])
  rw [POVM.densityProb, hcomplex]
  simp_rw [hreal]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]

/-- Trace norm is multiplicative under Kronecker products. -/
theorem traceNorm_kronecker {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (A ⊗ₖ B).traceNorm = A.traceNorm * B.traceNorm := by
  have hposA : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hposB : (Bᴴ * B).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
  have hsqA : (CFC.sqrt (Aᴴ * A)) * (CFC.sqrt (Aᴴ * A)) = Aᴴ * A :=
    CFC.sqrt_mul_sqrt_self _ hposA.nonneg
  have hsqB : (CFC.sqrt (Bᴴ * B)) * (CFC.sqrt (Bᴴ * B)) = Bᴴ * B :=
    CFC.sqrt_mul_sqrt_self _ hposB.nonneg
  have hKpos : (CFC.sqrt (Aᴴ * A) ⊗ₖ CFC.sqrt (Bᴴ * B)).PosSemidef :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).kronecker
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _))
  have hKsq : (CFC.sqrt (Aᴴ * A) ⊗ₖ CFC.sqrt (Bᴴ * B)) *
      (CFC.sqrt (Aᴴ * A) ⊗ₖ CFC.sqrt (Bᴴ * B)) = (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, hsqA, hsqB, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul]
  have hsqrt_eq : CFC.sqrt ((A ⊗ₖ B)ᴴ * (A ⊗ₖ B)) =
      CFC.sqrt (Aᴴ * A) ⊗ₖ CFC.sqrt (Bᴴ * B) := by
    rw [← hKsq]
    exact CFC.sqrt_mul_self (CFC.sqrt (Aᴴ * A) ⊗ₖ CFC.sqrt (Bᴴ * B)) hKpos.nonneg
  rw [Matrix.traceNorm, Matrix.traceNorm, Matrix.traceNorm, hsqrt_eq, Matrix.trace_kronecker]
  have himA : (CFC.sqrt (Aᴴ * A)).trace.im = 0 := by
    have hnn := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))).trace_nonneg
    exact (Complex.nonneg_iff.mp hnn).2.symm
  have himB : (CFC.sqrt (Bᴴ * B)).trace.im = 0 := by
    have hnn := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Bᴴ * B))).trace_nonneg
    exact (Complex.nonneg_iff.mp hnn).2.symm
  simp [Complex.mul_re, himA, himB]

/-- Multiplicativity of root fidelity under Kronecker products. -/
theorem rootFidelity_kronecker {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ρ₁ σ₁ : Matrix ι ι ℂ} {ρ₂ σ₂ : Matrix κ κ ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hσ₁ : σ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef) (hσ₂ : σ₂.PosSemidef) :
    rootFidelity (ρ₁ ⊗ₖ ρ₂) (σ₁ ⊗ₖ σ₂) = rootFidelity ρ₁ σ₁ * rootFidelity ρ₂ σ₂ := by
  have hsqrt_kron {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
      CFC.sqrt (A ⊗ₖ B) = CFC.sqrt A ⊗ₖ CFC.sqrt B := by
    have hKpos : (CFC.sqrt A ⊗ₖ CFC.sqrt B).PosSemidef :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).kronecker
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B))
    have hKsq : (CFC.sqrt A ⊗ₖ CFC.sqrt B) * (CFC.sqrt A ⊗ₖ CFC.sqrt B) = A ⊗ₖ B := by
      rw [← Matrix.mul_kronecker_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg,
        CFC.sqrt_mul_sqrt_self B hB.nonneg]
    rw [← hKsq]
    exact CFC.sqrt_mul_self _ hKpos.nonneg
  rw [rootFidelity, rootFidelity, rootFidelity, hsqrt_kron hρ₁ hρ₂, hsqrt_kron hσ₁ hσ₂,
    ← Matrix.mul_kronecker_mul, traceNorm_kronecker]

/-- Multiplicativity of root fidelity on `k`-fold tensor powers. -/
theorem rootFidelity_tensorPower {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity (tensorPowerMatrix k ρ) (tensorPowerMatrix k σ) = rootFidelity ρ σ ^ k := by
  induction k with
  | zero =>
    have h1 : tensorPowerMatrix 0 ρ = 1 := by
      ext x y; have hxy : x = y := Subsingleton.elim x y; subst hxy; simp [tensorPowerMatrix_apply]
    have h2 : tensorPowerMatrix 0 σ = 1 := by
      ext x y; have hxy : x = y := Subsingleton.elim x y; subst hxy; simp [tensorPowerMatrix_apply]
    rw [h1, h2, pow_zero, rootFidelity]
    have hsqrt1 : CFC.sqrt (1 : Matrix (Fin 0 → ι) (Fin 0 → ι) ℂ) = 1 := by
      have h := CFC.sqrt_mul_self (1 : Matrix (Fin 0 → ι) (Fin 0 → ι) ℂ)
        Matrix.PosSemidef.one.nonneg
      rwa [mul_one] at h
    rw [hsqrt1, mul_one, Matrix.traceNorm, conjTranspose_one, mul_one, hsqrt1]
    simp [Matrix.trace]
  | succ k ih =>
    let e : (Fin (k + 1) → ι) ≃ (Fin k → ι) × ι :=
      { toFun := fun f => (fun i => f (Fin.castSucc i), f (Fin.last k))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun f => Fin.snoc_init_self f
        right_inv := fun p => by
          ext i
          · simp [Fin.snoc_castSucc]
          · simp [Fin.snoc_last] }
    have hre (A : Matrix ι ι ℂ) :
        Matrix.reindex e e (tensorPowerMatrix (k + 1) A) = tensorPowerMatrix k A ⊗ₖ A := by
      have he (p : (Fin k → ι) × ι) : e.symm p = Fin.snoc p.1 p.2 := rfl
      ext ⟨x, a⟩ ⟨y, b⟩
      simp [Matrix.reindex_apply, tensorPowerMatrix_apply, Fin.prod_univ_castSucc, he,
        Fin.snoc_castSucc, Fin.snoc_last, Matrix.kroneckerMap_apply]
    rw [← rootFidelity_reindex e (tensorPowerMatrix_posSemidef (k + 1) hρ)
        (tensorPowerMatrix_posSemidef (k + 1) hσ),
      hre ρ, hre σ,
      rootFidelity_kronecker (tensorPowerMatrix_posSemidef k hρ) (tensorPowerMatrix_posSemidef k hσ)
        hρ hσ,
      ih, pow_succ]

/-! ### Uniform and Non-Uniform QPT Circuit Models -/

/-- A uniform polynomial-time quantum circuit family over `QGateCode`, taking security parameter
`1^n` (encoded in unary). -/
structure UniformQPTCircuit where
  /-- Number of qubits acted on at security parameter `n`. -/
  wires : ℕ → ℕ
  /-- Gate sequence describing the circuit at security parameter `n`. -/
  gates : ℕ → List QGateCode
  wires_poly : ComputableInPolyTime wires encUnary encUnary
  gates_poly : ComputableInPolyTime gates encUnary (encList encQGateCode)
  wellFormed : ∀ n, ∀ g ∈ gates n, g.WellFormed (wires n)

namespace UniformQPTCircuit

/-- Output pure state `Q(1^n)|0...0⟩`. -/
noncomputable def evalState (Q : UniformQPTCircuit) (n : ℕ) : Qubits (Q.wires n) :=
  QGateCode.eval (Q.wires n) (Q.gates n) (ket fun _ => false)

theorem evalState_eq (Q : UniformQPTCircuit) (n : ℕ) :
    Q.evalState n = QGateCode.eval (Q.wires n) (Q.gates n) (ket fun _ => false) := by rfl

/-- Unitary matrix denoted by `Q(1^n)`. -/
noncomputable def unitary (Q : UniformQPTCircuit) (n : ℕ) :
    unitaryGroup (Fin (Q.wires n) → Bool) ℂ :=
  QGateCode.unitary (Q.wires n) (Q.gates n)

theorem norm_evalState (Q : UniformQPTCircuit) (n : ℕ) : ‖Q.evalState n‖ = 1 := by
  rw [evalState, QGateCode.eval_eq_unitaryEquiv, LinearIsometryEquiv.norm_map, norm_ket]

/-- Pure density matrix `Q(1^n)|0...0⟩⟨0...0|Q(1^n)†`. -/
noncomputable def pureDensity (Q : UniformQPTCircuit) (n : ℕ) :
    Matrix (Fin (Q.wires n) → Bool) (Fin (Q.wires n) → Bool) ℂ :=
  pureState (Q.evalState n)

theorem isDensityMatrix_pureDensity (Q : UniformQPTCircuit) (n : ℕ) :
    IsDensityMatrix (Q.pureDensity n) :=
  isDensityMatrix_pureState (Q.norm_evalState n)

theorem wires_polynomiallyBounded (Q : UniformQPTCircuit) : PolynomiallyBounded Q.wires :=
  Q.wires_poly.polynomiallyBounded

theorem gates_length_polynomiallyBounded (Q : UniformQPTCircuit) :
    PolynomiallyBounded (fun n => (Q.gates n).length) :=
  ((ComputableInPolyTime.length_list encQGateCode).comp Q.gates_poly).polynomiallyBounded

end UniformQPTCircuit

/-- Pullback of a POVM `M` along an isometry `V : Matrix κ ι ℂ` (`Vᴴ * V = 1`). -/
def pullbackIsometryPOVM {α ι κ : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : POVM α κ) (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1) :
    POVM α ι where
  effect a := Vᴴ * M.effect a * V
  posSemidef a := (M.posSemidef a).conjTranspose_mul_mul_same V
  sum_effect := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, M.sum_effect, Matrix.mul_one, hV]

theorem pullbackIsometryPOVM_densityProb {α ι κ : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : POVM α κ) {V : Matrix κ ι ℂ} (hV : Vᴴ * V = 1)
    (ρ : Matrix ι ι ℂ) (a : α) :
    (pullbackIsometryPOVM M V hV).densityProb ρ a = M.densityProb (V * ρ * Vᴴ) a := by
  simp only [POVM.densityProb, pullbackIsometryPOVM]
  have htr : (Vᴴ * M.effect a * V * ρ).trace = (M.effect a * (V * ρ * Vᴴ)).trace := by
    calc (Vᴴ * M.effect a * V * ρ).trace
        = (Vᴴ * (M.effect a * V * ρ)).trace := by simp only [Matrix.mul_assoc]
      _ = (M.effect a * V * ρ * Vᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (M.effect a * (V * ρ * Vᴴ)).trace := by simp only [Matrix.mul_assoc]
  rw [htr]

/-- Isometry appending a pure state `|φ⟩` on register `κ` to register `ι`. -/
def appendPureIsometry {ι κ : Type*} [DecidableEq ι] (φ : EuclideanSpace ℂ κ) :
    Matrix (ι × κ) ι ℂ :=
  Matrix.of fun p j => if p.1 = j then φ.ofLp p.2 else 0

theorem appendPureIsometry_apply {ι κ : Type*} [DecidableEq ι] (φ : EuclideanSpace ℂ κ)
    (p : ι × κ) (j : ι) :
    appendPureIsometry φ p j = if p.1 = j then φ.ofLp p.2 else 0 := by rfl

theorem appendPureIsometry_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (φ : EuclideanSpace ℂ κ) (ψ : EuclideanSpace ℂ ι) (p : ι × κ) :
    (appendPureIsometry φ *ᵥ ψ.ofLp) p = ψ.ofLp p.1 * φ.ofLp p.2 := by
  simp only [Matrix.mulVec, dotProduct, appendPureIsometry_apply]
  rw [Finset.sum_eq_single p.1
    (fun j _ hj => by rw [ite_eq_right hj.symm, zero_mul])
    (fun h => (h (Finset.mem_univ _)).elim)]
  simp [mul_comm]

theorem appendPureIsometry_conjTranspose_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {φ : EuclideanSpace ℂ κ} (hφ : ‖φ‖ = 1) :
    (appendPureIsometry (ι := ι) φ)ᴴ * appendPureIsometry (ι := ι) φ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, appendPureIsometry, of_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i
    (fun i' _ hi' => Finset.sum_eq_zero fun k _ => by simp [hi'])
    (fun habs => (habs (Finset.mem_univ _)).elim)]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Complex.star_def, Complex.conj_mul']
    have hsq := EuclideanSpace.norm_sq_eq φ
    rw [hφ, one_pow] at hsq
    exact_mod_cast hsq.symm
  · simp [hij]

theorem appendPureIsometry_conj {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (φ : EuclideanSpace ℂ κ) (ρ : Matrix ι ι ℂ) :
    appendPureIsometry φ * ρ * (appendPureIsometry φ)ᴴ = ρ ⊗ₖ pureState φ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, appendPureIsometry, of_apply,
    Matrix.kroneckerMap_apply, pureState_apply]
  rw [Finset.sum_eq_single j
    (fun j' _ hj' => by simp [Ne.symm hj'])
    (fun habs => (habs (Finset.mem_univ _)).elim)]
  simp only [↓reduceIte]
  rw [Finset.sum_eq_single i
    (fun i' _ hi' => by simp [Ne.symm hi'])
    (fun habs => (habs (Finset.mem_univ _)).elim)]
  simp only [↓reduceIte]
  ring

/-- Computational-basis measurement of qubit `0` on an `m`-qubit register (`0 < m`). -/
noncomputable def measBit0POVM (m : ℕ) (hm : 0 < m) : POVM Bool (Fin m → Bool) :=
  POVM.basis.map fun x : Fin m → Bool => x ⟨0, hm⟩

/-- Computational-basis measurement of the first `k` qubits on an `m`-qubit register (`k ≤ m`). -/
noncomputable def measPrefixPOVM (m k : ℕ) (hk : k ≤ m) :
    POVM (Fin k → Bool) (Fin m → Bool) :=
  POVM.basis.map fun x : Fin m → Bool => fun i : Fin k => x ⟨i.1, by omega⟩

theorem measBit0POVM_densityProb_true (m : ℕ) (hm : 0 < m) (ψ : Qubits m) :
    (measBit0POVM m hm).densityProb (pureState ψ) true =
      ∑ x : Fin m → Bool, if x ⟨0, hm⟩ = true then ‖ψ.ofLp x‖ ^ 2 else 0 := by
  simp only [measBit0POVM, POVM.densityProb, POVM.map_effect, Finset.sum_mul, trace_sum,
    Complex.re_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · have h := POVM.densityProb_basis (pureState ψ) x
    rw [POVM.densityProb] at h
    rw [h, pureState_apply, mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  · simp

theorem measPrefixPOVM_densityProb_pureState (m k : ℕ) (hk : k ≤ m) (ψ : Qubits m)
    (y : Fin k → Bool) :
    (measPrefixPOVM m k hk).densityProb (pureState ψ) y =
      ∑ x : Fin m → Bool,
        if (fun i : Fin k => x ⟨i.1, by omega⟩) = y then ‖ψ.ofLp x‖ ^ 2 else 0 := by
  simp only [measPrefixPOVM, POVM.densityProb, POVM.map_effect, Finset.sum_mul, trace_sum,
    Complex.re_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · have h := POVM.densityProb_basis (pureState ψ) x
    rw [POVM.densityProb] at h
    rw [h, pureState_apply, mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  · simp

/-- A non-uniform QPT quantum algorithm receiving an `inWires n`-qubit quantum input, equipped with
a polynomial-size quantum advice state `|τ_n⟩`, polynomial-size clean ancillas, and a
polynomial-size `QGateCode` circuit. -/
structure NonUniformQPTAdversary (inWires : ℕ → ℕ) where
  /-- Number of quantum advice qubits at security parameter `n`. -/
  adviceWires : ℕ → ℕ
  /-- Number of clean ancilla qubits at security parameter `n`. -/
  ancWires : ℕ → ℕ
  /-- Non-uniform polynomial-size gate sequence at security parameter `n`. -/
  gates : ℕ → List QGateCode
  /-- Pure quantum advice state `|τ_n⟩` on `adviceWires n` qubits. -/
  advice : ∀ n, Qubits (adviceWires n)
  norm_advice : ∀ n, ‖advice n‖ = 1
  adviceWires_poly : PolynomiallyBounded adviceWires
  ancWires_poly : PolynomiallyBounded ancWires
  gates_poly : PolynomiallyBounded (fun n => (gates n).length)
  wellFormed : ∀ n, ∀ g ∈ gates n, g.WellFormed (inWires n + (adviceWires n + ancWires n))

namespace NonUniformQPTAdversary

/-- Total number of qubits in the adversary's workspace. -/
abbrev totalWires {inWires : ℕ → ℕ} (A : NonUniformQPTAdversary inWires) (n : ℕ) : ℕ :=
  inWires n + (A.adviceWires n + A.ancWires n)

theorem totalWires_eq {inWires : ℕ → ℕ} (A : NonUniformQPTAdversary inWires) (n : ℕ) :
    A.totalWires n = inWires n + (A.adviceWires n + A.ancWires n) := rfl

/-- Joint advice-and-ancilla state `|τ_n⟩ ⊗ |0^{anc}⟩`. -/
noncomputable def auxState {inWires : ℕ → ℕ} (A : NonUniformQPTAdversary inWires) (n : ℕ) :
    Qubits (A.adviceWires n + A.ancWires n) :=
  WithLp.toLp 2 fun x =>
    (A.advice n).ofLp (splitBitsEquiv (A.adviceWires n) (A.ancWires n) x).1 *
      (ket (fun _ : Fin (A.ancWires n) => false)).ofLp
        (splitBitsEquiv (A.adviceWires n) (A.ancWires n) x).2

theorem auxState_apply {inWires : ℕ → ℕ} (A : NonUniformQPTAdversary inWires) (n : ℕ)
    (x : Fin (A.adviceWires n + A.ancWires n) → Bool) :
    (A.auxState n).ofLp x =
      (A.advice n).ofLp (splitBitsEquiv (A.adviceWires n) (A.ancWires n) x).1 *
        (ket (fun _ : Fin (A.ancWires n) => false)).ofLp
          (splitBitsEquiv (A.adviceWires n) (A.ancWires n) x).2 := by rfl

theorem norm_auxState {inWires : ℕ → ℕ} (A : NonUniformQPTAdversary inWires) (n : ℕ) :
    ‖A.auxState n‖ = 1 := by
  have hsq : ‖A.auxState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [auxState]
    have hcomp := (splitBitsEquiv (A.adviceWires n) (A.ancWires n)).sum_comp
      fun p : (Fin (A.adviceWires n) → Bool) × (Fin (A.ancWires n) → Bool) =>
        ‖(A.advice n).ofLp p.1 * (ket (fun _ : Fin (A.ancWires n) => false)).ofLp p.2‖ ^ 2
    rw [hcomp]
    simp only [norm_mul, mul_pow, Fintype.sum_prod_type, ← Finset.mul_sum,
      ← EuclideanSpace.norm_sq_eq, A.norm_advice n, norm_ket, one_pow, mul_one]
  nlinarith [norm_nonneg (A.auxState n)]

/-- Isometry mapping an input state on `inWires n` qubits into the adversary's full workspace
(appending `|τ_n⟩ ⊗ |0^{anc}⟩` and applying the circuit unitary `U_n`). -/
noncomputable def execIsometry {inWires : ℕ → ℕ} (A : NonUniformQPTAdversary inWires) (n : ℕ) :
    Matrix (Fin (A.totalWires n) → Bool) (Fin (inWires n) → Bool) ℂ :=
  (QGateCode.unitary (A.totalWires n) (A.gates n) : Matrix _ _ ℂ) *
    reindexMatrix (splitBitsEquiv (inWires n) (A.adviceWires n + A.ancWires n)).symm *
    appendPureIsometry (A.auxState n)

theorem execIsometry_eq {inWires : ℕ → ℕ} (A : NonUniformQPTAdversary inWires) (n : ℕ) :
    A.execIsometry n =
      (QGateCode.unitary (A.totalWires n) (A.gates n) : Matrix _ _ ℂ) *
        reindexMatrix (splitBitsEquiv (inWires n) (A.adviceWires n + A.ancWires n)).symm *
        appendPureIsometry (A.auxState n) := by rfl

theorem execIsometry_conjTranspose_mul {inWires : ℕ → ℕ} (A : NonUniformQPTAdversary inWires)
    (n : ℕ) : (A.execIsometry n)ᴴ * A.execIsometry n = 1 := by
  let U : Matrix (Fin (A.totalWires n) → Bool) (Fin (A.totalWires n) → Bool) ℂ :=
    (QGateCode.unitary (A.totalWires n) (A.gates n)).1
  let P := reindexMatrix (splitBitsEquiv (inWires n) (A.adviceWires n + A.ancWires n)).symm
  let V := appendPureIsometry (ι := Fin (inWires n) → Bool) (A.auxState n)
  dsimp only [execIsometry]
  change (U * P * V)ᴴ * (U * P * V) = 1
  calc (U * P * V)ᴴ * (U * P * V)
      = Vᴴ * Pᴴ * (Uᴴ * U) * P * V := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = Vᴴ * (Pᴴ * P) * V := by
        have hU : Uᴴ * U = 1 :=
          congrArg Subtype.val
            (Unitary.star_mul_self (QGateCode.unitary (A.totalWires n) (A.gates n)))
        rw [hU, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_assoc Vᴴ]
    _ = Vᴴ * V := by
        rw [reindexMatrix_conjTranspose_mul, Matrix.mul_one]
    _ = 1 := appendPureIsometry_conjTranspose_mul (A.norm_auxState n)

/-- Output density matrix on the adversary's workspace given input density matrix `ρ`. -/
noncomputable def outputState {inWires : ℕ → ℕ} (A : NonUniformQPTAdversary inWires) (n : ℕ)
    (ρ : Matrix (Fin (inWires n) → Bool) (Fin (inWires n) → Bool) ℂ) :
    Matrix (Fin (A.totalWires n) → Bool) (Fin (A.totalWires n) → Bool) ℂ :=
  A.execIsometry n * ρ * (A.execIsometry n)ᴴ

theorem outputState_eq {inWires : ℕ → ℕ} (A : NonUniformQPTAdversary inWires) (n : ℕ)
    (ρ : Matrix (Fin (inWires n) → Bool) (Fin (inWires n) → Bool) ℂ) :
    A.outputState n ρ = A.execIsometry n * ρ * (A.execIsometry n)ᴴ := by rfl

end NonUniformQPTAdversary

/-- A non-uniform QPT binary distinguisher outputting wire `0` in the computational basis. -/
structure NonUniformQPTDistinguisher (inWires : ℕ → ℕ) extends
    NonUniformQPTAdversary inWires where
  totalWires_pos : ∀ n, 0 < inWires n + (adviceWires n + ancWires n)

namespace NonUniformQPTDistinguisher

/-- Effective binary POVM on `inWires n` qubits realized by the distinguisher. -/
noncomputable def toPOVM {inWires : ℕ → ℕ} (A : NonUniformQPTDistinguisher inWires) (n : ℕ) :
    POVM Bool (Fin (inWires n) → Bool) :=
  pullbackIsometryPOVM (measBit0POVM (A.totalWires n) (A.totalWires_pos n))
    (A.execIsometry n) (A.execIsometry_conjTranspose_mul n)

/-- Acceptance probability `Pr[A(1^n, ρ) = 1]`. -/
noncomputable def acceptProb {inWires : ℕ → ℕ} (A : NonUniformQPTDistinguisher inWires) (n : ℕ)
    (ρ : Matrix (Fin (inWires n) → Bool) (Fin (inWires n) → Bool) ℂ) : ℝ :=
  (A.toPOVM n).densityProb ρ true

theorem acceptProb_eq_outputState {inWires : ℕ → ℕ} (A : NonUniformQPTDistinguisher inWires)
    (n : ℕ) (ρ : Matrix (Fin (inWires n) → Bool) (Fin (inWires n) → Bool) ℂ) :
    A.acceptProb n ρ =
      (measBit0POVM (A.totalWires n) (A.totalWires_pos n)).densityProb (A.outputState n ρ) true :=
  pullbackIsometryPOVM_densityProb _ (A.execIsometry_conjTranspose_mul n) ρ true

/-- Any non-uniform QPT distinguisher's advantage between two density matrices is bounded by their
trace distance. -/
theorem abs_acceptProb_sub_le_traceDistance {inWires : ℕ → ℕ}
    (A : NonUniformQPTDistinguisher inWires) (n : ℕ)
    {ρ σ : Matrix (Fin (inWires n) → Bool) (Fin (inWires n) → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    |A.acceptProb n ρ - A.acceptProb n σ| ≤ traceDistance ρ σ := by
  have h := POVM.abs_sum_densityProb_sub_le_traceDistance (A.toPOVM n) {true} hρ hσ
  simpa [acceptProb] using h

end NonUniformQPTDistinguisher

/-- A non-uniform QPT key-outputting adversary mapping an `inWires n`-qubit quantum state to a
classical string in `Fin (outWires n) → Bool`. -/
structure NonUniformQPTKeyAdversary (inWires outWires : ℕ → ℕ) extends
    NonUniformQPTAdversary inWires where
  out_le : ∀ n, outWires n ≤ inWires n + (adviceWires n + ancWires n)

namespace NonUniformQPTKeyAdversary

/-- Effective POVM on `inWires n` qubits producing classical output in `Fin (outWires n) → Bool`. -/
noncomputable def toPOVM {inWires outWires : ℕ → ℕ}
    (A : NonUniformQPTKeyAdversary inWires outWires) (n : ℕ) :
    POVM (Fin (outWires n) → Bool) (Fin (inWires n) → Bool) :=
  pullbackIsometryPOVM (measPrefixPOVM (A.totalWires n) (outWires n) (A.out_le n))
    (A.execIsometry n) (A.execIsometry_conjTranspose_mul n)

/-- Probability `Pr[A(1^n, ρ) = k]`. -/
noncomputable def outputProb {inWires outWires : ℕ → ℕ}
    (A : NonUniformQPTKeyAdversary inWires outWires) (n : ℕ)
    (ρ : Matrix (Fin (inWires n) → Bool) (Fin (inWires n) → Bool) ℂ)
    (k : Fin (outWires n) → Bool) : ℝ :=
  (A.toPOVM n).densityProb ρ k

theorem outputProb_eq_outputState {inWires outWires : ℕ → ℕ}
    (A : NonUniformQPTKeyAdversary inWires outWires) (n : ℕ)
    (ρ : Matrix (Fin (inWires n) → Bool) (Fin (inWires n) → Bool) ℂ)
    (k : Fin (outWires n) → Bool) :
    A.outputProb n ρ k =
      (measPrefixPOVM (A.totalWires n) (outWires n) (A.out_le n)).densityProb
        (A.outputState n ρ) k :=
  pullbackIsometryPOVM_densityProb _ (A.execIsometry_conjTranspose_mul n) ρ k

theorem outputProb_nonneg {inWires outWires : ℕ → ℕ}
    (A : NonUniformQPTKeyAdversary inWires outWires) (n : ℕ)
    {ρ : Matrix (Fin (inWires n) → Bool) (Fin (inWires n) → Bool) ℂ}
    (hρ : ρ.PosSemidef) (k : Fin (outWires n) → Bool) :
    0 ≤ A.outputProb n ρ k :=
  (A.toPOVM n).densityProb_nonneg hρ k

theorem sum_outputProb {inWires outWires : ℕ → ℕ}
    (A : NonUniformQPTKeyAdversary inWires outWires) (n : ℕ)
    {ρ : Matrix (Fin (inWires n) → Bool) (Fin (inWires n) → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) :
    ∑ k : Fin (outWires n) → Bool, A.outputProb n ρ k = 1 := by
  simp only [outputProb, (A.toPOVM n).sum_densityProb, hρ.trace_eq_one, Complex.one_re]

end NonUniformQPTKeyAdversary

/-- A non-uniform QPT binding adversary applying a polynomial-size unitary `U_{R, Z}` to the
reveal register `R` (`rWires n` qubits) and a polynomial-size auxiliary register `Z` (`zWires n`
qubits). -/
structure NonUniformQPTBindingAdversary (rWires : ℕ → ℕ) where
  /-- Number of qubits in the adversary's auxiliary register `Z`. -/
  zWires : ℕ → ℕ
  /-- Non-uniform polynomial-size gate sequence implementing `U_{R, Z}`. -/
  gates : ℕ → List QGateCode
  zWires_poly : PolynomiallyBounded zWires
  gates_poly : PolynomiallyBounded (fun n => (gates n).length)
  wellFormed : ∀ n, ∀ g ∈ gates n, g.WellFormed (rWires n + zWires n)

namespace NonUniformQPTBindingAdversary

/-- Unitary matrix `U_{R, Z}` on `(rWires n + zWires n)` qubits. -/
noncomputable def unitary {rWires : ℕ → ℕ} (A : NonUniformQPTBindingAdversary rWires) (n : ℕ) :
    unitaryGroup (Fin (rWires n + A.zWires n) → Bool) ℂ :=
  QGateCode.unitary (rWires n + A.zWires n) (A.gates n)

theorem unitary_eq {rWires : ℕ → ℕ} (A : NonUniformQPTBindingAdversary rWires) (n : ℕ) :
    A.unitary n = QGateCode.unitary (rWires n + A.zWires n) (A.gates n) := by rfl

end NonUniformQPTBindingAdversary

/-! ### Canonical Commitment Binding Operator and Uhlmann Characterization -/

/-- The binding operator `((⟨ψ₁|)_{C,R} ⊗ I_Z) (I_C ⊗ U_{R,Z}) ((|ψ₀⟩)_{C,R} ⊗ I_Z)` acting on
register `Z`, represented as a square matrix on `Fin zWires → Bool`. -/
def bindingMatrix {cWires rWires zWires : ℕ}
    (ψ₀ ψ₁ : Qubits (cWires + rWires))
    (U : Matrix (Fin (rWires + zWires) → Bool) (Fin (rWires + zWires) → Bool) ℂ) :
    Matrix (Fin zWires → Bool) (Fin zWires → Bool) ℂ :=
  Matrix.of fun z' z =>
    ∑ c : Fin cWires → Bool, ∑ r₁ : Fin rWires → Bool, ∑ r₂ : Fin rWires → Bool,
      star (ψ₁.ofLp ((splitBitsEquiv cWires rWires).symm (c, r₁))) *
        U ((splitBitsEquiv rWires zWires).symm (r₁, z'))
          ((splitBitsEquiv rWires zWires).symm (r₂, z)) *
        ψ₀.ofLp ((splitBitsEquiv cWires rWires).symm (c, r₂))

theorem bindingMatrix_apply {cWires rWires zWires : ℕ}
    (ψ₀ ψ₁ : Qubits (cWires + rWires))
    (U : Matrix (Fin (rWires + zWires) → Bool) (Fin (rWires + zWires) → Bool) ℂ)
    (z' z : Fin zWires → Bool) :
    bindingMatrix ψ₀ ψ₁ U z' z =
      ∑ c : Fin cWires → Bool, ∑ r₁ : Fin rWires → Bool, ∑ r₂ : Fin rWires → Bool,
        star (ψ₁.ofLp ((splitBitsEquiv cWires rWires).symm (c, r₁))) *
          U ((splitBitsEquiv rWires zWires).symm (r₁, z'))
            ((splitBitsEquiv rWires zWires).symm (r₂, z)) *
          ψ₀.ofLp ((splitBitsEquiv cWires rWires).symm (c, r₂)) := by rfl

/-- Operator norm `‖((⟨ψ₁|)_{C,R} ⊗ I_Z) (I_C ⊗ U_{R,Z}) ((|ψ₀⟩)_{C,R} ⊗ I_Z)‖` on
`Qubits zWires`. -/
noncomputable def bindingNorm {cWires rWires zWires : ℕ}
    (ψ₀ ψ₁ : Qubits (cWires + rWires))
    (U : Matrix (Fin (rWires + zWires) → Bool) (Fin (rWires + zWires) → Bool) ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (bindingMatrix ψ₀ ψ₁ U)‖

theorem bindingNorm_eq {cWires rWires zWires : ℕ}
    (ψ₀ ψ₁ : Qubits (cWires + rWires))
    (U : Matrix (Fin (rWires + zWires) → Bool) (Fin (rWires + zWires) → Bool) ℂ) :
    bindingNorm ψ₀ ψ₁ U = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (bindingMatrix ψ₀ ψ₁ U)‖ := by rfl

theorem bindingNorm_nonneg {cWires rWires zWires : ℕ}
    (ψ₀ ψ₁ : Qubits (cWires + rWires))
    (U : Matrix (Fin (rWires + zWires) → Bool) (Fin (rWires + zWires) → Bool) ℂ) :
    0 ≤ bindingNorm ψ₀ ψ₁ U :=
  norm_nonneg _

/-- Applying `I_C ⊗ U_{R, Z}` to `|ψ⟩_{C, R} ⊗ |u⟩_Z` as a vector on `(C, (R, Z))`. -/
noncomputable def applyLocalUnitaryVec {cWires rWires zWires : ℕ}
    (U : Matrix (Fin (rWires + zWires) → Bool) (Fin (rWires + zWires) → Bool) ℂ)
    (ψ : Qubits (cWires + rWires)) (u : Qubits zWires) :
    EuclideanSpace ℂ ((Fin cWires → Bool) × (Fin (rWires + zWires) → Bool)) :=
  WithLp.toLp 2 fun p =>
    ∑ r₂ : Fin rWires → Bool, ∑ z : Fin zWires → Bool,
      U p.2 ((splitBitsEquiv rWires zWires).symm (r₂, z)) *
        ψ.ofLp ((splitBitsEquiv cWires rWires).symm (p.1, r₂)) * u.ofLp z

/-- Product state `|ψ⟩_{C, R} ⊗ |v⟩_Z` viewed on `(C, (R, Z))`. -/
def tensorLocalVec {cWires rWires zWires : ℕ}
    (ψ : Qubits (cWires + rWires)) (v : Qubits zWires) :
    EuclideanSpace ℂ ((Fin cWires → Bool) × (Fin (rWires + zWires) → Bool)) :=
  WithLp.toLp 2 fun p =>
    ψ.ofLp ((splitBitsEquiv cWires rWires).symm (p.1, (splitBitsEquiv rWires zWires p.2).1)) *
      v.ofLp (splitBitsEquiv rWires zWires p.2).2

theorem inner_bindingMatrix_eq {cWires rWires zWires : ℕ}
    (ψ₀ ψ₁ : Qubits (cWires + rWires))
    (U : Matrix (Fin (rWires + zWires) → Bool) (Fin (rWires + zWires) → Bool) ℂ)
    (v u : Qubits zWires) :
    inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (bindingMatrix ψ₀ ψ₁ U) u) =
      inner ℂ (tensorLocalVec ψ₁ v) (applyLocalUnitaryVec U ψ₀ u) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, bindingMatrix, Matrix.of_apply,
    tensorLocalVec, applyLocalUnitaryVec, Fintype.sum_prod_type]
  -- Express both sides as a single Fintype sum over `(((c, r₁), z'), (r₂, z))`
  let term (c : Fin cWires → Bool) (r₁ : Fin rWires → Bool) (z' : Fin zWires → Bool)
      (r₂ : Fin rWires → Bool) (z : Fin zWires → Bool) : ℂ :=
    U ((splitBitsEquiv rWires zWires).symm (r₁, z'))
      ((splitBitsEquiv rWires zWires).symm (r₂, z)) *
    ψ₀.ofLp ((splitBitsEquiv cWires rWires).symm (c, r₂)) * u.ofLp z *
    star (ψ₁.ofLp ((splitBitsEquiv cWires rWires).symm (c, r₁))) * star (v.ofLp z')
  have hL :
      (∑ z' : Fin zWires → Bool,
        (∑ z : Fin zWires → Bool,
          (∑ c : Fin cWires → Bool, ∑ r₁ : Fin rWires → Bool, ∑ r₂ : Fin rWires → Bool,
            star (ψ₁.ofLp ((splitBitsEquiv cWires rWires).symm (c, r₁))) *
              U ((splitBitsEquiv rWires zWires).symm (r₁, z'))
                ((splitBitsEquiv rWires zWires).symm (r₂, z)) *
              ψ₀.ofLp ((splitBitsEquiv cWires rWires).symm (c, r₂))) * u.ofLp z) *
        star (v.ofLp z')) =
      ∑ p : (Fin cWires → Bool) × (Fin rWires → Bool) × (Fin zWires → Bool) ×
          (Fin rWires → Bool) × (Fin zWires → Bool),
        term p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp only [Finset.sum_mul]
    let e : ((Fin zWires → Bool) × (Fin zWires → Bool) × (Fin cWires → Bool) ×
        (Fin rWires → Bool) × (Fin rWires → Bool)) ≃
        ((Fin cWires → Bool) × (Fin rWires → Bool) × (Fin zWires → Bool) ×
        (Fin rWires → Bool) × (Fin zWires → Bool)) :=
      { toFun := fun q => (q.2.2.1, q.2.2.2.1, q.1, q.2.2.2.2, q.2.1)
        invFun := fun p => (p.2.2.1, p.2.2.2.2, p.1, p.2.1, p.2.2.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, term]
    refine Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun z _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r₁ _ =>
        Finset.sum_congr rfl fun r₂ _ => by ring
  have hR :
      (∑ c : Fin cWires → Bool, ∑ rz : Fin (rWires + zWires) → Bool,
        (∑ r₂ : Fin rWires → Bool, ∑ z : Fin zWires → Bool,
          U rz ((splitBitsEquiv rWires zWires).symm (r₂, z)) *
            ψ₀.ofLp ((splitBitsEquiv cWires rWires).symm (c, r₂)) * u.ofLp z) *
        star (ψ₁.ofLp ((splitBitsEquiv cWires rWires).symm
            (c, (splitBitsEquiv rWires zWires rz).1)) *
          v.ofLp (splitBitsEquiv rWires zWires rz).2)) =
      ∑ p : (Fin cWires → Bool) × (Fin rWires → Bool) × (Fin zWires → Bool) ×
          (Fin rWires → Bool) × (Fin zWires → Bool),
        term p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp only [Fintype.sum_prod_type, term]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← (splitBitsEquiv rWires zWires).symm.sum_comp]
    simp only [Fintype.sum_prod_type, Equiv.apply_symm_apply, star_mul', Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun z' _ =>
      Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun z _ => by ring
  exact hL.trans hR.symm

theorem partialTraceRight_tensorLocalVec {cWires rWires zWires : ℕ}
    (ψ : Qubits (cWires + rWires)) {v : Qubits zWires} (hv : ‖v‖ = 1) :
    partialTraceRight (pureState (tensorLocalVec ψ v)) =
      partialTraceSuffix cWires rWires (pureState ψ) := by
  ext c₁ c₂
  simp only [partialTraceRight_apply, partialTraceSuffix, Matrix.reindex_apply,
    Matrix.submatrix_apply, pureState_apply, tensorLocalVec]
  rw [← (splitBitsEquiv rWires zWires).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.apply_symm_apply, star_mul']
  refine Finset.sum_congr rfl fun r _ => ?_
  have hv1 : ∑ z : Fin zWires → Bool, v.ofLp z * star (v.ofLp z) = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow] at hsq
    have hmul : ∀ z, v.ofLp z * star (v.ofLp z) = (‖v.ofLp z‖ ^ 2 : ℂ) := fun z => by
      rw [mul_comm, Complex.star_def, Complex.conj_mul']
    simp_rw [hmul]
    exact_mod_cast hsq.symm
  calc ∑ z : Fin zWires → Bool,
        ψ.ofLp ((splitBitsEquiv cWires rWires).symm (c₁, r)) * v.ofLp z *
          (star (ψ.ofLp ((splitBitsEquiv cWires rWires).symm (c₂, r))) * star (v.ofLp z))
      = ∑ z : Fin zWires → Bool,
          ψ.ofLp ((splitBitsEquiv cWires rWires).symm (c₁, r)) *
            star (ψ.ofLp ((splitBitsEquiv cWires rWires).symm (c₂, r))) *
            (v.ofLp z * star (v.ofLp z)) :=
        Finset.sum_congr rfl fun z _ => by ring
    _ = ψ.ofLp ((splitBitsEquiv cWires rWires).symm (c₁, r)) *
          star (ψ.ofLp ((splitBitsEquiv cWires rWires).symm (c₂, r))) := by
        rw [← Finset.mul_sum, hv1, mul_one]

/-- Uhlmann upper bound on statistical binding: for ANY auxiliary register `Z` and ANY unitary
`U_{R, Z}`, the binding norm is at most the root fidelity of the reduced commitment states. -/
theorem bindingNorm_le_rootFidelity {cWires rWires zWires : ℕ}
    (ψ₀ ψ₁ : Qubits (cWires + rWires))
    {U : Matrix (Fin (rWires + zWires) → Bool) (Fin (rWires + zWires) → Bool) ℂ}
    (hU : U ∈ unitaryGroup (Fin (rWires + zWires) → Bool) ℂ) :
    bindingNorm ψ₀ ψ₁ U ≤
      rootFidelity (partialTraceSuffix cWires rWires (pureState ψ₀))
        (partialTraceSuffix cWires rWires (pureState ψ₁)) := by
  let M := Matrix.toEuclideanCLM (𝕜 := ℂ) (bindingMatrix ψ₀ ψ₁ U)
  refine ContinuousLinearMap.opNorm_le_bound M
    (by rw [rootFidelity]; exact Matrix.traceNorm_nonneg _) fun u => ?_
  by_cases hu : u = 0
  · subst hu; simp
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let u' : Qubits zWires := ((‖u‖⁻¹ : ℝ) : ℂ) • u
    have hu'_norm : ‖u'‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos),
        inv_mul_cancel₀ hu_pos.ne']
    by_cases hMu : M u' = 0
    · have h0 : M u = 0 := by
        have : u = ((‖u‖ : ℝ) : ℂ) • u' := by
          simp only [u', smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hu_pos.ne',
            Complex.ofReal_one, one_smul]
        rw [this, map_smul, hMu, smul_zero]
      rw [h0, norm_zero]
      exact mul_nonneg (by rw [rootFidelity]; exact Matrix.traceNorm_nonneg _) (norm_nonneg u)
    · have hMu_pos : 0 < ‖M u'‖ := norm_pos_iff.mpr hMu
      let v' : Qubits zWires := ((‖M u'‖⁻¹ : ℝ) : ℂ) • M u'
      have hv'_norm : ‖v'‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hMu_pos),
          inv_mul_cancel₀ hMu_pos.ne']
      have hinner_val : (inner ℂ v' (M u')).re = ‖M u'‖ := by
        have hself : inner ℂ (M u') (M u') = ((‖M u'‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]
          norm_cast
        simp only [v', inner_smul_left, Complex.conj_ofReal, hself,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        field_simp [hMu_pos.ne']
      -- Relate `applyLocalUnitaryVec U ψ₀ u'` to `(1 ⊗ₖ U) *ᵥ (tensorLocalVec ψ₀ u')`
      have happly : applyLocalUnitaryVec U ψ₀ u' =
          WithLp.toLp 2 (((1 : Matrix (Fin cWires → Bool) (Fin cWires → Bool) ℂ) ⊗ₖ U) *ᵥ
            (tensorLocalVec ψ₀ u').ofLp) := by
        ext ⟨c, rz⟩
        simp only [applyLocalUnitaryVec, tensorLocalVec, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single c
          (fun c' _ hc' => by simp [Ne.symm hc'])
          (fun habs => (habs (Finset.mem_univ _)).elim)]
        simp only [↓reduceIte, one_mul]
        rw [← (splitBitsEquiv rWires zWires).symm.sum_comp]
        simp only [Fintype.sum_prod_type, Equiv.apply_symm_apply, mul_assoc]
      have hinner_eq : inner ℂ v' (M u') =
          inner ℂ (tensorLocalVec ψ₁ v')
            (WithLp.toLp 2 (((1 : Matrix (Fin cWires → Bool) (Fin cWires → Bool) ℂ) ⊗ₖ U) *ᵥ
              (tensorLocalVec ψ₀ u').ofLp)) := by
        rw [← happly]; exact inner_bindingMatrix_eq ψ₀ ψ₁ U v' u'
      have huhl := inner_localUnitary_re_le_rootFidelity
        (tensorLocalVec ψ₀ u') (tensorLocalVec ψ₁ v') U hU
      rw [partialTraceRight_tensorLocalVec ψ₀ hu'_norm,
        partialTraceRight_tensorLocalVec ψ₁ hv'_norm] at huhl
      have hre_symm : (inner ℂ v' (M u')).re =
          (inner ℂ (WithLp.toLp 2 (((1 : Matrix (Fin cWires → Bool) (Fin cWires → Bool) ℂ) ⊗ₖ U) *ᵥ
            (tensorLocalVec ψ₀ u').ofLp)) (tensorLocalVec ψ₁ v')).re := by
        rw [hinner_eq, ← inner_conj_symm, Complex.conj_re]
      have hMu'_le : ‖M u'‖ ≤
          rootFidelity (partialTraceSuffix cWires rWires (pureState ψ₀))
            (partialTraceSuffix cWires rWires (pureState ψ₁)) := by
        linarith
      have hMu_eq : ‖M u‖ = ‖u‖ * ‖M u'‖ := by
        have : u = ((‖u‖ : ℝ) : ℂ) • u' := by
          simp only [u', smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hu_pos.ne',
            Complex.ofReal_one, one_smul]
        conv_lhs =>
          rw [this, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos]
      rw [hMu_eq]
      nlinarith [norm_nonneg u]

/-- Uhlmann attainment for statistical binding: with `zWires = 0`, there exists a unitary `U` on
the reveal register `R` achieving `bindingNorm ψ₀ ψ₁ U = rootFidelity ρ₀ ρ₁`. -/
theorem exists_unitary_bindingNorm_eq_rootFidelity {cWires rWires : ℕ}
    (ψ₀ ψ₁ : Qubits (cWires + rWires)) :
    ∃ U ∈ unitaryGroup (Fin (rWires + 0) → Bool) ℂ,
      bindingNorm ψ₀ ψ₁ U =
        rootFidelity (partialTraceSuffix cWires rWires (pureState ψ₀))
          (partialTraceSuffix cWires rWires (pureState ψ₁)) := by
  let ψ₀' := reindexVec (splitBitsEquiv cWires rWires) ψ₀
  let ψ₁' := reindexVec (splitBitsEquiv cWires rWires) ψ₁
  obtain ⟨U, hU, hinner⟩ := exists_localUnitary_inner_re_eq_rootFidelity ψ₀' ψ₁'
  refine ⟨U, hU, ?_⟩
  apply le_antisymm
  · exact bindingNorm_le_rootFidelity ψ₀ ψ₁ hU
  · let e0 : Qubits 0 := ket (Fin.elim0 : Fin 0 → Bool)
    have he0 : ‖e0‖ = 1 := norm_ket _
    have hle := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (bindingMatrix ψ₀ ψ₁ U)) e0
    rw [he0, mul_one] at hle
    have hcs : (inner ℂ e0 (Matrix.toEuclideanCLM (𝕜 := ℂ) (bindingMatrix ψ₀ ψ₁ U) e0)).re ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (bindingMatrix ψ₀ ψ₁ U) e0‖ := by
      have h1 := Complex.re_le_norm
        (inner ℂ e0 (Matrix.toEuclideanCLM (𝕜 := ℂ) (bindingMatrix ψ₀ ψ₁ U) e0))
      have h2 := norm_inner_le_norm (𝕜 := ℂ) e0
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (bindingMatrix ψ₀ ψ₁ U) e0)
      rw [he0, one_mul] at h2
      exact h1.trans h2
    have hmatch :
        (inner ℂ e0 (Matrix.toEuclideanCLM (𝕜 := ℂ) (bindingMatrix ψ₀ ψ₁ U) e0)).re =
          (inner ℂ (WithLp.toLp 2 (((1 : Matrix (Fin cWires → Bool) (Fin cWires → Bool) ℂ) ⊗ₖ U) *ᵥ
            ψ₀'.ofLp)) ψ₁').re := by
      rw [inner_bindingMatrix_eq, ← inner_conj_symm, Complex.conj_re]
      congr 1
      rw [PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun ⟨c, r⟩ _ => ?_
      have he0_val (z : Fin 0 → Bool) : e0.ofLp z = 1 := by
        simp [e0, ket_apply, Subsingleton.elim z Fin.elim0]
      simp only [tensorLocalVec, applyLocalUnitaryVec, he0_val, mul_one, Matrix.mulVec,
        dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single c
        (fun c' _ hc' => by simp [Ne.symm hc'])
        (fun habs => (habs (Finset.mem_univ _)).elim)]
      simp only [↓reduceIte, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [Fintype.sum_unique]
      have hsymm (z : Fin 0 → Bool) : (splitBitsEquiv rWires 0).symm (r₂, z) = r₂ := by
        ext i; exact splitBitsEquiv_symm_castAdd rWires 0 r₂ z i
      have hUeq (z : Fin 0 → Bool) : U r ((splitBitsEquiv rWires 0).symm (r₂, z)) = U r r₂ :=
        congrArg (fun t : Fin (rWires + 0) → Bool => U r t) (hsymm z)
      exact congrArg₂ (· * ·) (hUeq _) rfl
    have hpt0 : partialTraceRight (pureState ψ₀') =
        partialTraceSuffix cWires rWires (pureState ψ₀) := by
      rw [partialTraceSuffix, reindex_pureState]
    have hpt1 : partialTraceRight (pureState ψ₁') =
        partialTraceSuffix cWires rWires (pureState ψ₁) := by
      rw [partialTraceSuffix, reindex_pureState]
    rw [hpt0, hpt1] at hinner
    rw [← hinner, ← hmatch]
    exact hcs.trans hle

/-- Matrix entry / inner-product bound from `bindingNorm`: for any unit vectors `u, v : Qubits z`,
`‖⟨v | bindingMatrix ψ₀ ψ₁ U | u⟩‖ ≤ bindingNorm ψ₀ ψ₁ U`. -/
theorem norm_inner_bindingMatrix_le {cWires rWires zWires : ℕ}
    (ψ₀ ψ₁ : Qubits (cWires + rWires))
    (U : Matrix (Fin (rWires + zWires) → Bool) (Fin (rWires + zWires) → Bool) ℂ)
    {v u : Qubits zWires} (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) :
    ‖inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (bindingMatrix ψ₀ ψ₁ U) u)‖ ≤
      bindingNorm ψ₀ ψ₁ U := by
  have h1 := norm_inner_le_norm (𝕜 := ℂ) v
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (bindingMatrix ψ₀ ψ₁ U) u)
  have h2 := ContinuousLinearMap.le_opNorm
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (bindingMatrix ψ₀ ψ₁ U)) u
  rw [hv, one_mul] at h1
  rw [hu, mul_one] at h2
  exact h1.trans h2

end Papers.arxiv_2404_13699
