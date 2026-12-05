module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Wojciech Szpankowski, "New
   Bounds on Quantum Sample Complexity of Measurement Classes", arXiv:2408.12683 (v1),
   https://arxiv.org/abs/2408.12683v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2408_12683.Defs
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Quantum Learning Algorithms, Agnostic QPAC & Extreme-Point Reduction

Collective and single-copy quantum learning algorithms, agnostic QPAC learnability, quantum sample
complexity, convex closures, extreme-point concept classes, and extreme-point optimality for
measurement concept classes in `arXiv:2408.12683v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_12683.nSampleState`, `Papers.arxiv_2408_12683.QuantumLearner`,
  `Papers.arxiv_2408_12683.reindexObservable`,
  `Papers.arxiv_2408_12683.QuantumLearner.ofFintype`,
  `Papers.arxiv_2408_12683.piProductObservable`, and
  `Papers.arxiv_2408_12683.SingleCopyQuantumLearner`: `n`-copy product sample states, collective
  and single-copy quantum learners, outcome reindexing, and tensor-product POVMs.
- `Papers.arxiv_2408_12683.learnerSuccessProb`, `Papers.arxiv_2408_12683.learnerFailProb`,
  `Papers.arxiv_2408_12683.AgnoQPACLearnsAt`, `Papers.arxiv_2408_12683.AgnoQPACLearnsWith`,
  `Papers.arxiv_2408_12683.IsAgnoQPACLearnable`, and
  `Papers.arxiv_2408_12683.quantumSampleComplexity`: Born-averaged learner success/failure
  probabilities, agnostic QPAC learnability, and agnostic quantum sample complexity.
- `Papers.arxiv_2408_12683.effectVec`, `Papers.arxiv_2408_12683.convexClosure`,
  `Papers.arxiv_2408_12683.extremeConceptClass`,
  `Papers.arxiv_2408_12683.optLoss_convexClosure_eq`,
  `Papers.arxiv_2408_12683.optLoss_extremeConceptClass_eq`,
  `Papers.arxiv_2408_12683.optLoss_convexClosure_eq_extremeConceptClass`, and
  `Papers.arxiv_2408_12683.exists_mem_extremeConceptClass_genLoss_eq_optLoss`: closed convex
  envelope `C̄`, extreme-point class `C*`, optimality identities, and extreme-point attainment.

## Source correspondence

- Section II.A, Definition 1 (`arXiv:2408.12683v1`, `main.tex:182–184`):
  quantum learners `QuantumLearner` and `SingleCopyQuantumLearner`, `learnerSuccessProb`,
  `AgnoQPACLearnsAt`, `AgnoQPACLearnsWith`, `IsAgnoQPACLearnable`, and `quantumSampleComplexity`.
- Section III.C, Definition 3 (`arXiv:2408.12683v1`,
  `main.tex:370–379, 418`): `effectVec`, `convexClosure`, `extremeConceptClass`,
  `closure_convexHull_image_extremeConceptClass`, and `encard_extremeConceptClass_le`.
- Section IV.B, Lemma 2 (`arXiv:2408.12683v1`, `main.tex:533–543`):
  `optLoss_convexClosure_eq`, `optLoss_extremeConceptClass_eq`,
  `optLoss_convexClosure_eq_extremeConceptClass`, and
  `exists_mem_extremeConceptClass_genLoss_eq_optLoss`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder
open MeasureTheory QuantumInformation

namespace Papers.arxiv_2408_12683

section Helpers

private lemma continuous_ofMatrix {m n : Type*} [Finite m] [Finite n] :
    Continuous (CStarMatrix.ofMatrix : Matrix m n ℂ → CStarMatrix m n ℂ) := by
  cases nonempty_fintype m; cases nonempty_fintype n
  rw [CStarMatrix.ofMatrix_eq_ofMatrixL (m := m) (n := n) (A := ℂ)]
  exact CStarMatrix.ofMatrixL.continuous

private lemma continuous_ofMatrix_symm {m n : Type*} [Finite m] [Finite n] :
    Continuous (CStarMatrix.ofMatrix.symm : CStarMatrix m n ℂ → Matrix m n ℂ) := by
  cases nonempty_fintype m; cases nonempty_fintype n
  have h : (CStarMatrix.ofMatrix.symm : CStarMatrix m n ℂ → Matrix m n ℂ) =
      CStarMatrix.ofMatrixL.symm := by
    ext A
    have happ := congr_fun (CStarMatrix.ofMatrix_eq_ofMatrixL (m := m) (n := n) (A := ℂ))
      (CStarMatrix.ofMatrixL.symm A)
    have hinj : CStarMatrix.ofMatrix.symm A = CStarMatrix.ofMatrixL.symm A :=
      CStarMatrix.ofMatrix.injective (by simp [happ])
    exact congr_arg (fun M : Matrix m n ℂ ↦ M _ _) hinj
  rw [h]; exact CStarMatrix.ofMatrixL.symm.continuous

private lemma ofMatrix_sum {ι m n : Type*} (s : Finset ι) (f : ι → Matrix m n ℂ) :
    CStarMatrix.ofMatrix (∑ i ∈ s, f i) = ∑ i ∈ s, CStarMatrix.ofMatrix (f i) :=
  map_sum (CStarMatrix.ofMatrixₗ (R := ℂ)) f s

private lemma re_trace_mul_eq_of_isHermitian {d : Type*} [Fintype d]
    {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A * B).trace : ℂ) = (((A * B).trace).re : ℂ) := by
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  exact (Complex.conj_eq_iff_re.mp hconj).symm

private lemma prod_re_eq_re_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, f i = ((f i).re : ℂ)) : (∏ i ∈ s, f i).re = ∏ i ∈ s, (f i).re := by
  have hprod : ∏ i ∈ s, f i = ((∏ i ∈ s, (f i).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl hf
  rw [hprod, Complex.ofReal_re]

private lemma cstarMatrix_real_smul_nonneg {d : Type*} [Fintype d]
    {r : ℝ} (hr : 0 ≤ r) {X : CStarMatrix d d ℂ} (hX : 0 ≤ X) : 0 ≤ r • X := by
  rw [CStarMatrix.nonneg_iff_posSemidef] at hX ⊢
  have hsymm : CStarMatrix.ofMatrix.symm (r • X) = r • CStarMatrix.ofMatrix.symm X := by
    ext i j; rfl
  rw [hsymm]; exact hX.smul hr

private lemma locallyConvexSpace_pi_cstarMatrix {d Y : Type*} [Finite d] :
    LocallyConvexSpace ℝ (Y → CStarMatrix d d ℂ) := by
  cases nonempty_fintype d
  let L : CStarMatrix d d ℂ →ₗ[ℝ] (d → d → ℂ) :=
    { toFun := fun A i j ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let H : CStarMatrix d d ℂ ≃ₜ (d → d → ℂ) :=
    { toFun := L, invFun := fun G ↦ CStarMatrix.ofMatrix (Matrix.of G),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply j).comp ((continuous_apply i).comp continuous_ofMatrix_symm),
      continuous_invFun := continuous_ofMatrix.comp (continuous_pi fun i ↦
        continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)) }
  have : LocallyConvexSpace ℝ (CStarMatrix d d ℂ) := H.isInducing.locallyConvexSpace (f := L)
  exact Pi.locallyConvexSpace

end Helpers

/-! ### 1. Quantum Learning Algorithms, Agnostic QPAC & Quantum Sample Complexity -/

section QuantumPAC

/-- Joint `n`-copy product quantum state `ρ₁ ⊗ ⋯ ⊗ ρₙ` on `(Fin n → d)`. -/
def nSampleState {d : Type*} {n : ℕ} (ρs : Fin n → Matrix d d ℂ) :
    CStarMatrix (Fin n → d) (Fin n → d) ℂ :=
  CStarMatrix.ofMatrix (Matrix.piKronecker ρs)

theorem nSampleState_def {d : Type*} {n : ℕ} (ρs : Fin n → Matrix d d ℂ) :
    nSampleState ρs = CStarMatrix.ofMatrix (Matrix.piKronecker ρs) := by rfl
@[simp, grind =] theorem ofMatrix_symm_nSampleState {d : Type*} {n : ℕ}
    (ρs : Fin n → Matrix d d ℂ) :
    CStarMatrix.ofMatrix.symm (nSampleState ρs) = Matrix.piKronecker ρs := by rfl
@[simp] theorem nSampleState_apply {d : Type*} {n : ℕ}
    (ρs : Fin n → Matrix d d ℂ) (σ τ : Fin n → d) :
    nSampleState ρs σ τ = ∏ i : Fin n, ρs i (σ i) (τ i) := by
  simp [nSampleState_def, Matrix.piKronecker_apply]

/-- Tensor product of `n` density matrices is a density matrix on `Fin n → d`. -/
theorem isDensityMatrix_nSampleState {d : Type*} [Fintype d] {n : ℕ}
    {ρs : Fin n → Matrix d d ℂ} (hρs : ∀ i, (ρs i).IsDensityMatrix) :
    CStarMatrix.IsDensityMatrix (nSampleState ρs) := by
  rw [CStarMatrix.isDensityMatrix_def, ofMatrix_symm_nSampleState, Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.PosSemidef.piKronecker fun i ↦ (hρs i).posSemidef, ?_⟩
  rw [Matrix.trace_piKronecker]; exact Finset.prod_eq_one fun i _ ↦ (hρs i).trace

/-- Continuity of the `n`-copy product state map `nSampleState`. -/
theorem continuous_nSampleState {d : Type*} [Finite d] {n : ℕ} :
    Continuous (nSampleState (d := d) (n := n)) := by
  have hpi : Continuous (Matrix.piKronecker :
      (Fin n → Matrix d d ℂ) → Matrix (Fin n → d) (Fin n → d) ℂ) := by
    refine continuous_pi fun σ ↦ continuous_pi fun τ ↦ ?_
    simp only [Matrix.piKronecker_apply]; fun_prop
  exact continuous_ofMatrix.comp hpi

/-- A collective quantum learning algorithm on `d`-level quantum states and label space `Y`. -/
structure QuantumLearner (d Y : Type*) [Fintype d] [Fintype Y] [DecidableEq d] where
  /-- Number of classical measurement outcomes at sample size `n`. -/
  numOutcomes : ℕ → ℕ
  /-- Collective Born-rule POVM on `n` quantum registers given classical labels `y`. -/
  meas : (n : ℕ) → (Fin n → Y) → QuantumObservable (Fin n → d) (Fin (numOutcomes n))
  /-- Predictor output selected from classical labels `y` and measurement outcome `ω`. -/
  select : (n : ℕ) → (Fin n → Y) → Fin (numOutcomes n) → QuantumObservable d Y

/-- Reindex the outcome type of a `QuantumObservable` along an equivalence `e : Ω₁ ≃ Ω₂`. -/
def reindexObservable {n Ω₁ Ω₂ : Type*} [Fintype n] [Fintype Ω₁] [Fintype Ω₂]
    [DecidableEq n] (e : Ω₁ ≃ Ω₂) (A : QuantumObservable n Ω₁) : QuantumObservable n Ω₂ :=
  QuantumObservable.mk (fun ω₂ ↦ A (e.symm ω₂)) (fun ω₂ ↦ A.nonneg (e.symm ω₂))
    (by simpa using Equiv.sum_comp e.symm (fun ω₁ ↦ A ω₁))

theorem reindexObservable_def {n Ω₁ Ω₂ : Type*} [Fintype n] [Fintype Ω₁] [Fintype Ω₂]
    [DecidableEq n] (e : Ω₁ ≃ Ω₂) (A : QuantumObservable n Ω₁) :
    ⇑(reindexObservable e A) = fun ω₂ ↦ A (e.symm ω₂) := by rfl
@[simp, grind =] theorem reindexObservable_apply {n Ω₁ Ω₂ : Type*} [Fintype n] [Fintype Ω₁]
    [Fintype Ω₂] [DecidableEq n] (e : Ω₁ ≃ Ω₂) (A : QuantumObservable n Ω₁) (ω₂ : Ω₂) :
    reindexObservable e A ω₂ = A (e.symm ω₂) := by rfl

/-- Born outcome probability under outcome reindexing pulls back along `e.symm`. -/
theorem bornProb_reindexObservable {n Ω₁ Ω₂ : Type*} [Fintype n] [Fintype Ω₁]
    [Fintype Ω₂] [DecidableEq n] (e : Ω₁ ≃ Ω₂) (A : QuantumObservable n Ω₁)
    (ρ : CStarMatrix n n ℂ) (ω₂ : Ω₂) :
    bornProb (reindexObservable e A) ρ ω₂ = bornProb A ρ (e.symm ω₂) := by simp [bornProb_apply]

/-- Construct a `QuantumLearner d Y` from any family of finite outcome types `Ω n`. -/
@[expose] def QuantumLearner.ofFintype {d Y : Type*} [Fintype d] [Fintype Y] [DecidableEq d]
    {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (meas : (n : ℕ) → (Fin n → Y) → QuantumObservable (Fin n → d) (Ω n))
    (select : (n : ℕ) → (Fin n → Y) → Ω n → QuantumObservable d Y) :
    QuantumLearner d Y where
  numOutcomes n := Fintype.card (Ω n)
  meas n ys := reindexObservable (Fintype.equivFin (Ω n)) (meas n ys)
  select n ys k := select n ys ((Fintype.equivFin (Ω n)).symm k)

@[simp, grind =] theorem QuantumLearner.ofFintype_numOutcomes {d Y : Type*} [Fintype d]
    [Fintype Y] [DecidableEq d] {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (meas : (n : ℕ) → (Fin n → Y) → QuantumObservable (Fin n → d) (Ω n))
    (select : (n : ℕ) → (Fin n → Y) → Ω n → QuantumObservable d Y) (n : ℕ) :
    (QuantumLearner.ofFintype meas select).numOutcomes n = Fintype.card (Ω n) := by rfl
@[simp] theorem QuantumLearner.ofFintype_meas {d Y : Type*} [Fintype d]
    [Fintype Y] [DecidableEq d] {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (meas : (n : ℕ) → (Fin n → Y) → QuantumObservable (Fin n → d) (Ω n))
    (select : (n : ℕ) → (Fin n → Y) → Ω n → QuantumObservable d Y) (n : ℕ) (ys : Fin n → Y) :
    (QuantumLearner.ofFintype meas select).meas n ys =
      reindexObservable (Fintype.equivFin (Ω n)) (meas n ys) := by rfl
@[simp] theorem QuantumLearner.ofFintype_select {d Y : Type*} [Fintype d]
    [Fintype Y] [DecidableEq d] {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (meas : (n : ℕ) → (Fin n → Y) → QuantumObservable (Fin n → d) (Ω n))
    (select : (n : ℕ) → (Fin n → Y) → Ω n → QuantumObservable d Y)
    (n : ℕ) (ys : Fin n → Y) (k : Fin (Fintype.card (Ω n))) :
    (QuantumLearner.ofFintype meas select).select n ys k =
      select n ys ((Fintype.equivFin (Ω n)).symm k) := by rfl

/-- Tensor-product POVM across `n` registers formed via `Matrix.piKronecker`. -/
def piProductObservable {d : Type*} [Fintype d] [DecidableEq d] {n : ℕ}
    {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    (Ms : (i : Fin n) → QuantumObservable d (Ω i)) :
    QuantumObservable (Fin n → d) (∀ i : Fin n, Ω i) :=
  QuantumObservable.mk
    (fun ω ↦ CStarMatrix.ofMatrix
      (Matrix.piKronecker fun i ↦ CStarMatrix.ofMatrix.symm (Ms i (ω i))))
    (fun ω ↦ by
      rw [CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply]
      exact Matrix.PosSemidef.piKronecker fun i ↦
        CStarMatrix.nonneg_iff_posSemidef.mp ((Ms i).nonneg (ω i)))
    (by
      rw [← ofMatrix_sum]; change CStarMatrix.ofMatrix _ = CStarMatrix.ofMatrix 1
      refine congrArg CStarMatrix.ofMatrix ?_
      ext σ τ; simp only [Matrix.sum_apply, Matrix.piKronecker_apply]
      let f : (i : Fin n) → Ω i → ℂ := fun i x ↦ Ms i x (σ i) (τ i)
      change ∑ x : (∀ i : Fin n, Ω i), ∏ i : Fin n, f i (x i) =
        (1 : Matrix (Fin n → d) (Fin n → d) ℂ) σ τ
      rw [← Fintype.prod_sum]
      have h1 : ∀ i : Fin n, (∑ x : Ω i, f i x) = (1 : Matrix d d ℂ) (σ i) (τ i) := fun i ↦ by
        have hsumM : ∑ x : Ω i, CStarMatrix.ofMatrix.symm (Ms i x) = 1 := by
          apply CStarMatrix.ofMatrix.injective
          rw [ofMatrix_sum]; simp only [Equiv.apply_symm_apply, (Ms i).sum_eq_one]; rfl
        have hentry := congr_arg (fun X : Matrix d d ℂ ↦ X (σ i) (τ i)) hsumM
        rw [Matrix.sum_apply] at hentry; exact hentry
      simp_rw [h1, ← Matrix.piKronecker_apply (fun _ : Fin n ↦ (1 : Matrix d d ℂ)) σ τ]
      exact congr_arg (fun X : Matrix (Fin n → d) (Fin n → d) ℂ ↦ X σ τ) Matrix.piKronecker_one)

theorem piProductObservable_def {d : Type*} [Fintype d] [DecidableEq d] {n : ℕ}
    {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)] (Ms : (i : Fin n) → QuantumObservable d (Ω i)) :
    ⇑(piProductObservable Ms) = fun ω : (∀ i : Fin n, Ω i) ↦
      CStarMatrix.ofMatrix (Matrix.piKronecker fun i ↦ CStarMatrix.ofMatrix.symm (Ms i (ω i))) := by
  rfl
@[simp, grind =] theorem piProductObservable_apply {d : Type*} [Fintype d] [DecidableEq d]
    {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    (Ms : (i : Fin n) → QuantumObservable d (Ω i)) (ω : ∀ i : Fin n, Ω i) :
    piProductObservable Ms ω =
      CStarMatrix.ofMatrix (Matrix.piKronecker fun i ↦ CStarMatrix.ofMatrix.symm (Ms i (ω i))) := by
  rfl

/-- Complex Born amplitude of `piProductObservable Ms` on `nSampleState ρs` factors across `i`. -/
theorem prob_piProductObservable_nSampleState {d : Type*} [Fintype d] [DecidableEq d]
    {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    (Ms : (i : Fin n) → QuantumObservable d (Ω i)) (ρs : Fin n → Matrix d d ℂ)
    (ω : ∀ i : Fin n, Ω i) :
    (piProductObservable Ms).prob (nSampleState ρs) ω =
      ∏ i : Fin n, (Ms i).prob (CStarMatrix.ofMatrix (ρs i)) (ω i) := by
  simp only [QuantumObservable.prob_apply, piProductObservable_apply, nSampleState_def,
    CStarMatrix.trace_def, CStarMatrix.ofMatrix_symm_mul, Equiv.symm_apply_apply,
    Matrix.piKronecker_mul, Matrix.trace_piKronecker]

/-- Real Born probability of `piProductObservable Ms` on Hermitian product states factors. -/
theorem bornProb_piProductObservable_nSampleState {d : Type*} [Fintype d] [DecidableEq d]
    {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    (Ms : (i : Fin n) → QuantumObservable d (Ω i)) {ρs : Fin n → Matrix d d ℂ}
    (hρs : ∀ i, (ρs i).IsHermitian) (ω : ∀ i : Fin n, Ω i) :
    bornProb (piProductObservable Ms) (nSampleState ρs) ω =
      ∏ i : Fin n, bornProb (Ms i) (CStarMatrix.ofMatrix (ρs i)) (ω i) := by
  rw [bornProb_apply, prob_piProductObservable_nSampleState]
  simp only [bornProb_apply]
  refine prod_re_eq_re_prod Finset.univ _ fun i _ ↦ ?_
  simp only [QuantumObservable.prob_apply, CStarMatrix.trace_def, CStarMatrix.ofMatrix_symm_mul,
    Equiv.symm_apply_apply]
  exact re_trace_mul_eq_of_isHermitian (hρs i)
    (CStarMatrix.nonneg_iff_posSemidef.mp ((Ms i).nonneg (ω i))).isHermitian

/-- Single-copy quantum learner applying an independent POVM to each sample register `i`. -/
structure SingleCopyQuantumLearner (d Y : Type*) [Fintype d] [Fintype Y]
    [DecidableEq d] (Ω : (n : ℕ) → Fin n → Type*) [∀ n i, Fintype (Ω n i)] where
  /-- Single-copy POVM applied to the `i`-th quantum register at sample size `n`. -/
  singleMeas : (n : ℕ) → (Fin n → Y) → (i : Fin n) → QuantumObservable d (Ω n i)
  /-- Predictor output selected from classical labels `y` and single-copy outcomes `ω`. -/
  select : (n : ℕ) → (Fin n → Y) → (∀ i : Fin n, Ω n i) → QuantumObservable d Y

/-- Coercion of a `SingleCopyQuantumLearner` to a collective `QuantumLearner`. -/
@[expose] def SingleCopyQuantumLearner.toQuantumLearner {d Y : Type*} [Fintype d] [Fintype Y]
    [DecidableEq d] {Ω : (n : ℕ) → Fin n → Type*} [∀ n i, Fintype (Ω n i)]
    (L : SingleCopyQuantumLearner d Y Ω) : QuantumLearner d Y :=
  QuantumLearner.ofFintype (fun n ys ↦ piProductObservable (L.singleMeas n ys)) L.select

theorem SingleCopyQuantumLearner.toQuantumLearner_def {d Y : Type*} [Fintype d] [Fintype Y]
    [DecidableEq d] {Ω : (n : ℕ) → Fin n → Type*} [∀ n i, Fintype (Ω n i)]
    (L : SingleCopyQuantumLearner d Y Ω) :
    L.toQuantumLearner =
      QuantumLearner.ofFintype (fun n ys ↦ piProductObservable (L.singleMeas n ys)) L.select := by
  rfl

/-- Born outcome probability of `L.toQuantumLearner` on `n` density-matrix samples factors into
single-copy Born outcome probabilities. -/
theorem SingleCopyQuantumLearner.bornProb_toQuantumLearner {d Y : Type*} [Fintype d]
    [Fintype Y] [DecidableEq d] {Ω : (n : ℕ) → Fin n → Type*} [∀ n i, Fintype (Ω n i)]
    (L : SingleCopyQuantumLearner d Y Ω) (n : ℕ) (ys : Fin n → Y)
    {ρs : Fin n → Matrix d d ℂ} (hρs : ∀ i, (ρs i).IsDensityMatrix)
    (k : Fin (L.toQuantumLearner.numOutcomes n)) :
    bornProb (L.toQuantumLearner.meas n ys) (nSampleState ρs) k =
      ∏ i : Fin n,
        bornProb (L.singleMeas n ys i) (CStarMatrix.ofMatrix (ρs i))
          (((Fintype.equivFin (∀ j : Fin n, Ω n j)).symm k) i) := by
  let k' : Fin (Fintype.card (∀ j : Fin n, Ω n j)) := k
  change bornProb
    (reindexObservable (Fintype.equivFin (∀ j : Fin n, Ω n j))
      (piProductObservable (L.singleMeas n ys))) (nSampleState ρs) k' = _
  rw [bornProb_reindexObservable]
  exact bornProb_piProductObservable_nSampleState (L.singleMeas n ys)
    (fun i ↦ (hρs i).isHermitian) _

private lemma measurable_bornProb_nSampleState {d Y : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Y] {n k : ℕ}
    (M : QuantumObservable (Fin n → d) (Fin k)) (ω : Fin k) :
    Measurable fun s : Fin n → Matrix d d ℂ × Y ↦
      bornProb M (nSampleState (fun i ↦ (s i).1)) ω := by
  have heq : (fun s : Fin n → Matrix d d ℂ × Y ↦
      bornProb M (nSampleState (fun i ↦ (s i).1)) ω) =
      fun s ↦ (∑ σ : Fin n → d, ∑ τ : Fin n → d,
        (∏ i : Fin n, (s i).1 (σ i) (τ i)) * M ω τ σ).re := by
    ext s; simp [bornProb_apply, QuantumObservable.prob_apply, nSampleState_def,
      CStarMatrix.trace_def, CStarMatrix.ofMatrix_symm_mul, Matrix.trace,
      Matrix.mul_apply, Matrix.piKronecker_apply]
  rw [heq]
  refine Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun σ _ ↦ ?_)
  refine Finset.measurable_sum _ fun τ _ ↦ (Finset.measurable_prod _ fun i _ ↦ ?_).mul
    measurable_const
  exact (measurable_pi_apply (τ i)).comp
    ((measurable_pi_apply (σ i)).comp (measurable_fst.comp (measurable_pi_apply i)))

variable {d Y : Type*} [Fintype d] [Fintype Y] [DecidableEq d] [MeasurableSpace Y]

/-- Probability over `n` i.i.d. samples from `D` and Born measurement randomness that learner `A`
outputs a predictor `M` with `genLoss D l M < optLoss D l C + ε`. -/
def learnerSuccessProb (A : QuantumLearner d Y) (D : Measure (Matrix d d ℂ × Y))
    (l : Y → Y → ℝ) (C : Set (QuantumObservable d Y)) (ε : ℝ) (n : ℕ) : ℝ :=
  ∫ s : Fin n → Matrix d d ℂ × Y, (∑ ω : Fin (A.numOutcomes n),
    {ω' : Fin (A.numOutcomes n) |
      genLoss D l (A.select n (fun i ↦ (s i).2) ω') < optLoss D l C + ε}.indicator
      (fun ω' ↦ bornProb (A.meas n (fun i ↦ (s i).2)) (nSampleState (fun i ↦ (s i).1)) ω') ω)
    ∂Measure.pi (fun _ : Fin n ↦ D)

theorem learnerSuccessProb_def (A : QuantumLearner d Y) (D : Measure (Matrix d d ℂ × Y))
    (l : Y → Y → ℝ) (C : Set (QuantumObservable d Y)) (ε : ℝ) :
    learnerSuccessProb A D l C ε = fun n : ℕ ↦
      ∫ s : Fin n → Matrix d d ℂ × Y, (∑ ω : Fin (A.numOutcomes n),
        {ω' : Fin (A.numOutcomes n) |
          genLoss D l (A.select n (fun i ↦ (s i).2) ω') < optLoss D l C + ε}.indicator
          (fun ω' ↦ bornProb (A.meas n (fun i ↦ (s i).2)) (nSampleState (fun i ↦ (s i).1)) ω') ω)
        ∂Measure.pi (fun _ : Fin n ↦ D) := by rfl
@[simp, grind =] theorem learnerSuccessProb_apply (A : QuantumLearner d Y)
    (D : Measure (Matrix d d ℂ × Y)) (l : Y → Y → ℝ)
    (C : Set (QuantumObservable d Y)) (ε : ℝ) (n : ℕ) :
    learnerSuccessProb A D l C ε n =
      ∫ s : Fin n → Matrix d d ℂ × Y, (∑ ω : Fin (A.numOutcomes n),
        {ω' : Fin (A.numOutcomes n) |
          genLoss D l (A.select n (fun i ↦ (s i).2) ω') < optLoss D l C + ε}.indicator
          (fun ω' ↦ bornProb (A.meas n (fun i ↦ (s i).2)) (nSampleState (fun i ↦ (s i).1)) ω') ω)
        ∂Measure.pi (fun _ : Fin n ↦ D) := by rfl

/-- Outcome-type-indexed formula for `learnerSuccessProb` of `QuantumLearner.ofFintype`. -/
theorem learnerSuccessProb_ofFintype {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (meas : (n : ℕ) → (Fin n → Y) → QuantumObservable (Fin n → d) (Ω n))
    (select : (n : ℕ) → (Fin n → Y) → Ω n → QuantumObservable d Y)
    (D : Measure (Matrix d d ℂ × Y)) (l : Y → Y → ℝ)
    (C : Set (QuantumObservable d Y)) (ε : ℝ) (n : ℕ) :
    learnerSuccessProb (QuantumLearner.ofFintype meas select) D l C ε n =
      ∫ s : Fin n → Matrix d d ℂ × Y, (∑ ω : Ω n,
        {ω' : Ω n | genLoss D l (select n (fun i ↦ (s i).2) ω') < optLoss D l C + ε}.indicator
          (fun ω' ↦ bornProb (meas n (fun i ↦ (s i).2)) (nSampleState (fun i ↦ (s i).1)) ω') ω)
        ∂Measure.pi (fun _ : Fin n ↦ D) := by
  let e := Fintype.equivFin (Ω n)
  change (∫ s : Fin n → Matrix d d ℂ × Y, (∑ k : Fin (Fintype.card (Ω n)),
      {ω' : Fin (Fintype.card (Ω n)) |
        genLoss D l (select n (fun i ↦ (s i).2) (e.symm ω')) < optLoss D l C + ε}.indicator
        (fun ω' ↦ bornProb (reindexObservable e (meas n (fun i ↦ (s i).2)))
          (nSampleState (fun i ↦ (s i).1)) ω') k) ∂Measure.pi (fun _ : Fin n ↦ D)) = _
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only; rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : ω ∈ {ω' : Ω n | genLoss D l (select n (fun i ↦ (s i).2) ω') < optLoss D l C + ε}
  · have hk : e ω ∈ {ω' : Fin (Fintype.card (Ω n)) |
        genLoss D l (select n (fun i ↦ (s i).2) (e.symm ω')) < optLoss D l C + ε} := by
      simpa [e] using h
    rw [Set.indicator_of_mem hk, Set.indicator_of_mem h, bornProb_reindexObservable]; simp [e]
  · have hk : e ω ∉ {ω' : Fin (Fintype.card (Ω n)) |
        genLoss D l (select n (fun i ↦ (s i).2) (e.symm ω')) < optLoss D l C + ε} := by
      simpa [e] using h
    rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem h]

/-- Factored single-copy outcome formula for `learnerSuccessProb` of `L.toQuantumLearner`. -/
theorem SingleCopyQuantumLearner.learnerSuccessProb_toQuantumLearner
    {Ω : (n : ℕ) → Fin n → Type*} [∀ n i, Fintype (Ω n i)]
    (L : SingleCopyQuantumLearner d Y Ω) {D : Measure (Matrix d d ℂ × Y)}
    (hD : IsQuantumSampleDistribution D) (l : Y → Y → ℝ)
    (C : Set (QuantumObservable d Y)) (ε : ℝ) (n : ℕ) :
    learnerSuccessProb L.toQuantumLearner D l C ε n =
      ∫ s : Fin n → Matrix d d ℂ × Y, (∑ ω : (∀ i : Fin n, Ω n i),
        {ω' : (∀ i : Fin n, Ω n i) |
          genLoss D l (L.select n (fun i ↦ (s i).2) ω') < optLoss D l C + ε}.indicator
          (fun ω' ↦ ∏ i : Fin n,
            bornProb (L.singleMeas n (fun j ↦ (s j).2) i)
              (CStarMatrix.ofMatrix (s i).1) (ω' i)) ω) ∂Measure.pi (fun _ : Fin n ↦ D) := by
  have := hD.isProbabilityMeasure
  rw [SingleCopyQuantumLearner.toQuantumLearner_def, learnerSuccessProb_ofFintype]
  have hae : ∀ᵐ s : Fin n → Matrix d d ℂ × Y ∂Measure.pi (fun _ : Fin n ↦ D),
      ∀ i : Fin n, (s i).1.IsDensityMatrix := by
    rw [Filter.eventually_all]
    exact fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ D) i).ae hD.ae_isDensityMatrix
  refine integral_congr_ae ?_; filter_upwards [hae] with s hs
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : ω ∈ {ω' : (∀ i : Fin n, Ω n i) |
      genLoss D l (L.select n (fun i ↦ (s i).2) ω') < optLoss D l C + ε}
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    exact bornProb_piProductObservable_nSampleState (L.singleMeas n (fun j ↦ (s j).2))
      (fun i ↦ (hs i).isHermitian) ω
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]

/-- Failure probability over `n` i.i.d. samples from `D` that learner `A` outputs excess loss
at least `ε`. -/
def learnerFailProb (A : QuantumLearner d Y) (D : Measure (Matrix d d ℂ × Y))
    (l : Y → Y → ℝ) (C : Set (QuantumObservable d Y)) (ε : ℝ) (n : ℕ) : ℝ :=
  ∫ s : Fin n → Matrix d d ℂ × Y, (∑ ω : Fin (A.numOutcomes n),
    {ω' : Fin (A.numOutcomes n) |
      optLoss D l C + ε ≤ genLoss D l (A.select n (fun i ↦ (s i).2) ω')}.indicator
      (fun ω' ↦ bornProb (A.meas n (fun i ↦ (s i).2)) (nSampleState (fun i ↦ (s i).1)) ω') ω)
    ∂Measure.pi (fun _ : Fin n ↦ D)

theorem learnerFailProb_def (A : QuantumLearner d Y) (D : Measure (Matrix d d ℂ × Y))
    (l : Y → Y → ℝ) (C : Set (QuantumObservable d Y)) (ε : ℝ) :
    learnerFailProb A D l C ε = fun n : ℕ ↦
      ∫ s : Fin n → Matrix d d ℂ × Y, (∑ ω : Fin (A.numOutcomes n),
        {ω' : Fin (A.numOutcomes n) |
          optLoss D l C + ε ≤ genLoss D l (A.select n (fun i ↦ (s i).2) ω')}.indicator
          (fun ω' ↦ bornProb (A.meas n (fun i ↦ (s i).2)) (nSampleState (fun i ↦ (s i).1)) ω') ω)
        ∂Measure.pi (fun _ : Fin n ↦ D) := by rfl
@[simp, grind =] theorem learnerFailProb_apply (A : QuantumLearner d Y)
    (D : Measure (Matrix d d ℂ × Y)) (l : Y → Y → ℝ)
    (C : Set (QuantumObservable d Y)) (ε : ℝ) (n : ℕ) :
    learnerFailProb A D l C ε n =
      ∫ s : Fin n → Matrix d d ℂ × Y, (∑ ω : Fin (A.numOutcomes n),
        {ω' : Fin (A.numOutcomes n) |
          optLoss D l C + ε ≤ genLoss D l (A.select n (fun i ↦ (s i).2) ω')}.indicator
          (fun ω' ↦ bornProb (A.meas n (fun i ↦ (s i).2)) (nSampleState (fun i ↦ (s i).1)) ω') ω)
        ∂Measure.pi (fun _ : Fin n ↦ D) := by rfl

private lemma measurable_sampleOutcomeProb [MeasurableSingletonClass Y]
    (A : QuantumLearner d Y) (n : ℕ) (P : (Fin n → Y) → Fin (A.numOutcomes n) → Prop) :
    Measurable (fun s : Fin n → Matrix d d ℂ × Y ↦ ∑ ω : Fin (A.numOutcomes n),
      {ω' : Fin (A.numOutcomes n) | P (fun i ↦ (s i).2) ω'}.indicator (fun ω' ↦
        bornProb (A.meas n (fun i ↦ (s i).2)) (nSampleState (fun i ↦ (s i).1)) ω') ω) := by
  classical
  have hsnd : Measurable fun s : Fin n → Matrix d d ℂ × Y ↦ (fun i ↦ (s i).2) :=
    measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hdecomp : (fun s : Fin n → Matrix d d ℂ × Y ↦ ∑ ω : Fin (A.numOutcomes n),
      {ω' : Fin (A.numOutcomes n) | P (fun i ↦ (s i).2) ω'}.indicator
        (fun ω' ↦ bornProb (A.meas n (fun i ↦ (s i).2)) (nSampleState (fun i ↦ (s i).1)) ω') ω) =
      fun s ↦ ∑ ys : Fin n → Y, (if (fun i ↦ (s i).2) = ys then (1 : ℝ) else 0) *
        ∑ ω : Fin (A.numOutcomes n), {ω' : Fin (A.numOutcomes n) | P ys ω'}.indicator
          (fun ω' ↦ bornProb (A.meas n ys) (nSampleState (fun i ↦ (s i).1)) ω') ω := by
    ext s; simp
  rw [hdecomp]; refine Finset.measurable_sum _ fun ys _ ↦ ?_
  have hind : Measurable fun s : Fin n → Matrix d d ℂ × Y ↦
      if (fun i ↦ (s i).2) = ys then (1 : ℝ) else 0 :=
    (measurable_of_finite fun y : Fin n → Y ↦ if y = ys then (1 : ℝ) else 0).comp hsnd
  refine hind.mul (Finset.measurable_sum _ fun ω _ ↦ ?_)
  by_cases hP : ω ∈ {ω' : Fin (A.numOutcomes n) | P ys ω'}
  · have heq : (fun s : Fin n → Matrix d d ℂ × Y ↦
        {ω' : Fin (A.numOutcomes n) | P ys ω'}.indicator
          (fun ω' ↦ bornProb (A.meas n ys) (nSampleState (fun i ↦ (s i).1)) ω') ω) =
        fun s ↦ bornProb (A.meas n ys) (nSampleState (fun i ↦ (s i).1)) ω := by
      ext s; exact Set.indicator_of_mem hP _
    rw [heq]; exact measurable_bornProb_nSampleState (A.meas n ys) ω
  · have heq : (fun s : Fin n → Matrix d d ℂ × Y ↦
        {ω' : Fin (A.numOutcomes n) | P ys ω'}.indicator
          (fun ω' ↦ bornProb (A.meas n ys) (nSampleState (fun i ↦ (s i).1)) ω') ω) =
        fun _ ↦ (0 : ℝ) := by ext s; exact Set.indicator_of_notMem hP _
    rw [heq]; exact measurable_const

/-- Success and failure probabilities of a quantum learner sum to `1` under any quantum sample
distribution. -/
theorem learnerSuccessProb_add_learnerFailProb [MeasurableSingletonClass Y]
    (A : QuantumLearner d Y) {D : Measure (Matrix d d ℂ × Y)}
    (hD : IsQuantumSampleDistribution D) (l : Y → Y → ℝ)
    (C : Set (QuantumObservable d Y)) (ε : ℝ) (n : ℕ) :
    learnerSuccessProb A D l C ε n + learnerFailProb A D l C ε n = 1 := by
  have := hD.isProbabilityMeasure
  let μ := Measure.pi (fun _ : Fin n ↦ D)
  have hae : ∀ᵐ s : Fin n → Matrix d d ℂ × Y ∂μ, ∀ i : Fin n, (s i).1.IsDensityMatrix := by
    rw [Filter.eventually_all]
    exact fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ D) i).ae hD.ae_isDensityMatrix
  let g (P : (Fin n → Y) → Fin (A.numOutcomes n) → Prop) (s : Fin n → Matrix d d ℂ × Y) : ℝ :=
    ∑ ω : Fin (A.numOutcomes n), {ω' : Fin (A.numOutcomes n) | P (fun i ↦ (s i).2) ω'}.indicator
      (fun ω' ↦ bornProb (A.meas n (fun i ↦ (s i).2)) (nSampleState (fun i ↦ (s i).1)) ω') ω
  have hint : ∀ P, Integrable (g P) μ := fun P ↦ by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (measurable_sampleOutcomeProb A n P).aestronglyMeasurable ?_
    filter_upwards [hae] with s hs
    have hns := isDensityMatrix_nSampleState hs
    have h0 : 0 ≤ g P s := Finset.sum_nonneg fun ω _ ↦ Set.indicator_apply_nonneg fun _ ↦
      bornProb_nonneg (A.meas n (fun i ↦ (s i).2)) hns ω
    rw [Real.norm_of_nonneg h0]
    refine (Finset.sum_le_sum fun ω _ ↦ ?_).trans
      (sum_bornProb_eq_one (A.meas n (fun i ↦ (s i).2)) hns).le
    by_cases hP : ω ∈ {ω' : Fin (A.numOutcomes n) | P (fun i ↦ (s i).2) ω'}
    · rw [Set.indicator_of_mem hP]
    · rw [Set.indicator_of_notMem hP]; exact bornProb_nonneg (A.meas n (fun i ↦ (s i).2)) hns ω
  let P₁ (ys : Fin n → Y) (ω : Fin (A.numOutcomes n)) : Prop :=
    genLoss D l (A.select n ys ω) < optLoss D l C + ε
  let P₂ (ys : Fin n → Y) (ω : Fin (A.numOutcomes n)) : Prop :=
    optLoss D l C + ε ≤ genLoss D l (A.select n ys ω)
  rw [learnerSuccessProb_apply, learnerFailProb_apply]
  change (∫ s, g P₁ s ∂μ) + (∫ s, g P₂ s ∂μ) = 1
  rw [← integral_add (hint P₁) (hint P₂)]
  have hcongr : (∫ s, (g P₁ s + g P₂ s) ∂μ) = ∫ _, (1 : ℝ) ∂μ := by
    refine integral_congr_ae ?_; filter_upwards [hae] with s hs
    dsimp only [g]; rw [← Finset.sum_add_distrib]
    have hadd : ∀ ω : Fin (A.numOutcomes n),
        {ω' | P₁ (fun i ↦ (s i).2) ω'}.indicator
          (fun ω' ↦ bornProb (A.meas n (fun i ↦ (s i).2)) (nSampleState (fun i ↦ (s i).1)) ω') ω +
        {ω' | P₂ (fun i ↦ (s i).2) ω'}.indicator
          (fun ω' ↦ bornProb (A.meas n (fun i ↦ (s i).2)) (nSampleState (fun i ↦ (s i).1)) ω') ω =
        bornProb (A.meas n (fun i ↦ (s i).2)) (nSampleState (fun i ↦ (s i).1)) ω := fun ω ↦ by
      by_cases hlt : genLoss D l (A.select n (fun i ↦ (s i).2) ω) < optLoss D l C + ε
      · rw [Set.indicator_of_mem hlt,
          Set.indicator_of_notMem (fun hge : optLoss D l C + ε ≤ _ ↦ not_le.mpr hlt hge), add_zero]
      · rw [Set.indicator_of_notMem hlt, Set.indicator_of_mem (le_of_not_gt hlt), zero_add]
    simp_rw [hadd]
    exact sum_bornProb_eq_one (A.meas n (fun i ↦ (s i).2)) (isDensityMatrix_nSampleState hs)
  rw [hcongr]; simp [μ]

/-- Confidence bound `1 - δ ≤ learnerSuccessProb` is equivalent to `learnerFailProb ≤ δ`. -/
theorem one_sub_le_learnerSuccessProb_iff [MeasurableSingletonClass Y]
    (A : QuantumLearner d Y) {D : Measure (Matrix d d ℂ × Y)}
    (hD : IsQuantumSampleDistribution D) (l : Y → Y → ℝ)
    (C : Set (QuantumObservable d Y)) (ε δ : ℝ) (n : ℕ) :
    1 - δ ≤ learnerSuccessProb A D l C ε n ↔ learnerFailProb A D l C ε n ≤ δ := by
  have hsum := learnerSuccessProb_add_learnerFailProb A hD l C ε n
  constructor <;> intro h <;> linarith

/-- Learner `A` agnostically QPAC learns `C` at accuracy `ε`, confidence `1 - δ`, and threshold
`N`. -/
def AgnoQPACLearnsAt (A : QuantumLearner d Y) (C : Set (QuantumObservable d Y))
    (l : Y → Y → ℝ) (ε δ : ℝ) (N : ℕ) : Prop :=
  ∀ n > N, ∀ D : Measure (Matrix d d ℂ × Y),
    IsQuantumSampleDistribution D → 1 - δ ≤ learnerSuccessProb A D l C ε n

theorem agnoQPACLearnsAt_def (A : QuantumLearner d Y) (C : Set (QuantumObservable d Y))
    (l : Y → Y → ℝ) (ε δ : ℝ) (N : ℕ) :
    AgnoQPACLearnsAt A C l ε δ N = (∀ n > N, ∀ D : Measure (Matrix d d ℂ × Y),
      IsQuantumSampleDistribution D → 1 - δ ≤ learnerSuccessProb A D l C ε n) := by rfl
@[simp, grind =] theorem agnoQPACLearnsAt_iff {A : QuantumLearner d Y}
    {C : Set (QuantumObservable d Y)} {l : Y → Y → ℝ} {ε δ : ℝ} {N : ℕ} :
    AgnoQPACLearnsAt A C l ε δ N ↔ ∀ n > N, ∀ D : Measure (Matrix d d ℂ × Y),
      IsQuantumSampleDistribution D → 1 - δ ≤ learnerSuccessProb A D l C ε n := by rfl

/-- Monotonicity of `AgnoQPACLearnsAt` in the sample-size threshold `N`. -/
theorem AgnoQPACLearnsAt.mono_threshold {A : QuantumLearner d Y}
    {C : Set (QuantumObservable d Y)} {l : Y → Y → ℝ} {ε δ : ℝ} {N₁ N₂ : ℕ}
    (h : AgnoQPACLearnsAt A C l ε δ N₁) (hle : N₁ ≤ N₂) : AgnoQPACLearnsAt A C l ε δ N₂ := by
  rw [agnoQPACLearnsAt_iff] at h ⊢
  exact fun n hn D hD ↦ h n (lt_of_le_of_lt hle hn) D hD

/-- Learner `A` agnostically QPAC learns `C` with sample-complexity function `nC` over `(0, 1)²`. -/
def AgnoQPACLearnsWith (A : QuantumLearner d Y) (C : Set (QuantumObservable d Y))
    (l : Y → Y → ℝ) (nC : ℝ → ℝ → ℕ) : Prop :=
  ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, AgnoQPACLearnsAt A C l ε δ (nC ε δ)

theorem agnoQPACLearnsWith_def (A : QuantumLearner d Y) (C : Set (QuantumObservable d Y))
    (l : Y → Y → ℝ) (nC : ℝ → ℝ → ℕ) :
    AgnoQPACLearnsWith A C l nC = (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      AgnoQPACLearnsAt A C l ε δ (nC ε δ)) := by rfl
@[simp, grind =] theorem agnoQPACLearnsWith_iff {A : QuantumLearner d Y}
    {C : Set (QuantumObservable d Y)} {l : Y → Y → ℝ} {nC : ℝ → ℝ → ℕ} :
    AgnoQPACLearnsWith A C l nC ↔ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      AgnoQPACLearnsAt A C l ε δ (nC ε δ) := by rfl

/-- Existential agnostic QPAC learnability of concept class `C` under loss `l`. -/
def IsAgnoQPACLearnable (C : Set (QuantumObservable d Y)) (l : Y → Y → ℝ) : Prop :=
  ∃ (A : QuantumLearner d Y) (nC : ℝ → ℝ → ℕ), AgnoQPACLearnsWith A C l nC

theorem isAgnoQPACLearnable_def (C : Set (QuantumObservable d Y)) (l : Y → Y → ℝ) :
    IsAgnoQPACLearnable C l =
      ∃ (A : QuantumLearner d Y) (nC : ℝ → ℝ → ℕ), AgnoQPACLearnsWith A C l nC := by rfl
@[simp, grind =] theorem isAgnoQPACLearnable_iff {C : Set (QuantumObservable d Y)}
    {l : Y → Y → ℝ} :
    IsAgnoQPACLearnable C l ↔
      ∃ (A : QuantumLearner d Y) (nC : ℝ → ℝ → ℕ), AgnoQPACLearnsWith A C l nC := by rfl

/-- Agnostic quantum sample complexity `n_C(ε, δ)`. -/
def quantumSampleComplexity (C : Set (QuantumObservable d Y)) (l : Y → Y → ℝ) (ε δ : ℝ) : ℕ :=
  sInf { N : ℕ | ∃ A : QuantumLearner d Y, AgnoQPACLearnsAt A C l ε δ N }

theorem quantumSampleComplexity_def (C : Set (QuantumObservable d Y)) (l : Y → Y → ℝ) :
    quantumSampleComplexity C l = fun ε δ : ℝ ↦
      sInf { N : ℕ | ∃ A : QuantumLearner d Y, AgnoQPACLearnsAt A C l ε δ N } := by rfl
@[simp, grind =] theorem quantumSampleComplexity_apply (C : Set (QuantumObservable d Y))
    (l : Y → Y → ℝ) (ε δ : ℝ) :
    quantumSampleComplexity C l ε δ =
      sInf { N : ℕ | ∃ A : QuantumLearner d Y, AgnoQPACLearnsAt A C l ε δ N } := by rfl

/-- Any valid QPAC threshold `N` for `(C, l, ε, δ)` upper bounds `quantumSampleComplexity`. -/
theorem quantumSampleComplexity_le_of_agnoQPACLearnsAt {A : QuantumLearner d Y}
    {C : Set (QuantumObservable d Y)} {l : Y → Y → ℝ} {ε δ : ℝ} {N : ℕ}
    (h : AgnoQPACLearnsAt A C l ε δ N) : quantumSampleComplexity C l ε δ ≤ N := by
  rw [quantumSampleComplexity_apply]; exact Nat.sInf_le ⟨A, h⟩

/-- Any sample-complexity function `nC` witnessing `AgnoQPACLearnsWith` upper bounds
`quantumSampleComplexity` on `(0, 1)²`. -/
theorem quantumSampleComplexity_le_of_agnoQPACLearnsWith {A : QuantumLearner d Y}
    {C : Set (QuantumObservable d Y)} {l : Y → Y → ℝ} {nC : ℝ → ℝ → ℕ}
    (h : AgnoQPACLearnsWith A C l nC) {ε δ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    quantumSampleComplexity C l ε δ ≤ nC ε δ :=
  quantumSampleComplexity_le_of_agnoQPACLearnsAt (agnoQPACLearnsWith_iff.mp h ε hε δ hδ)

/-- Lower-bound criterion for `quantumSampleComplexity` when at least one QPAC learner exists. -/
theorem le_quantumSampleComplexity_of_forall {C : Set (QuantumObservable d Y)} {l : Y → Y → ℝ}
    {ε δ : ℝ} {M : ℕ} (hex : ∃ N, ∃ A : QuantumLearner d Y, AgnoQPACLearnsAt A C l ε δ N)
    (hlow : ∀ (N : ℕ) (A : QuantumLearner d Y), AgnoQPACLearnsAt A C l ε δ N → M ≤ N) :
    M ≤ quantumSampleComplexity C l ε δ := by
  rw [quantumSampleComplexity_apply]
  obtain ⟨N₀, A₀, h₀⟩ := hex; exact le_csInf ⟨N₀, A₀, h₀⟩ fun N ⟨A, hA⟩ ↦ hlow N A hA

end QuantumPAC

/-! ### 2. Convex Closure, Extreme Points & Optimal Loss Reduction -/

section ExtremePoints

variable {d Y : Type*} [Fintype d] [Fintype Y] [DecidableEq d]

/-- Embedding of a `QuantumObservable d Y` into `Y → CStarMatrix d d ℂ`. -/
def effectVec (M : QuantumObservable d Y) : Y → CStarMatrix d d ℂ := ⇑M

theorem effectVec_def : effectVec (d := d) (Y := Y) = fun M : QuantumObservable d Y ↦ ⇑M := by rfl
@[simp, grind =] theorem effectVec_apply (M : QuantumObservable d Y) (ŷ : Y) :
    effectVec M ŷ = M ŷ := by rfl

/-- Injectivity of the effect-tuple embedding `effectVec`. -/
theorem effectVec_injective : Function.Injective (effectVec (d := d) (Y := Y)) := by
  rw [effectVec_def]; exact DFunLike.coe_injective

/-- An effect tuple lies in `Set.range effectVec` iff its entries are nonnegative and sum to `1`. -/
theorem mem_range_effectVec_iff {F : Y → CStarMatrix d d ℂ} :
    F ∈ Set.range (effectVec (d := d) (Y := Y)) ↔ (∀ ŷ, 0 ≤ F ŷ) ∧ ∑ ŷ, F ŷ = 1 := by
  rw [effectVec_def]
  exact ⟨fun ⟨M, hM⟩ ↦ hM ▸ ⟨M.nonneg, M.sum_eq_one⟩,
    fun ⟨h1, h2⟩ ↦ ⟨QuantumObservable.mk F h1 h2, rfl⟩⟩

/-- Convexity of the space of POVM effect tuples `Set.range effectVec`. -/
theorem convex_range_effectVec : Convex ℝ (Set.range (effectVec (d := d) (Y := Y))) := by
  intro F hF G hG a b ha hb hab
  rw [mem_range_effectVec_iff] at hF hG ⊢
  refine ⟨fun ŷ ↦ add_nonneg (cstarMatrix_real_smul_nonneg ha (hF.1 ŷ))
    (cstarMatrix_real_smul_nonneg hb (hG.1 ŷ)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
    hF.2, hG.2, ← add_smul, hab, one_smul]

/-- Compactness of the space of POVM effect tuples `Set.range effectVec`. -/
theorem isCompact_range_effectVec : IsCompact (Set.range (effectVec (d := d) (Y := Y))) := by
  have hclosed : IsClosed (Set.range (effectVec (d := d) (Y := Y))) := by
    have heq : Set.range (effectVec (d := d) (Y := Y)) =
        (⋂ ŷ : Y, (fun F : Y → CStarMatrix d d ℂ ↦ F ŷ) ⁻¹' {X : CStarMatrix d d ℂ | 0 ≤ X}) ∩
          {F : Y → CStarMatrix d d ℂ | ∑ ŷ : Y, F ŷ = 1} := by
      ext F; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq,
        mem_range_effectVec_iff]
    rw [heq]
    refine (isClosed_iInter fun ŷ ↦ ?_).inter (isClosed_eq (by fun_prop) continuous_const)
    exact CStarAlgebra.isClosed_nonneg.preimage (continuous_apply ŷ)
  let R : ℝ := ‖(1 : CStarMatrix d d ℂ)‖
  let B : Set (Y → d → d → ℂ) := Set.univ.pi fun _ : Y ↦ Set.univ.pi fun _ : d ↦
    Set.univ.pi fun _ : d ↦ Metric.closedBall (0 : ℂ) R
  have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
    isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) R
  let φ : (Y → d → d → ℂ) → (Y → CStarMatrix d d ℂ) := fun G y ↦ CStarMatrix.ofMatrix (G y)
  have hφ : Continuous φ := continuous_pi fun y ↦ continuous_ofMatrix.comp (continuous_apply y)
  refine (hB.image hφ).of_isClosed_subset hclosed ?_
  rintro F ⟨M, rfl⟩
  refine ⟨fun y ↦ CStarMatrix.ofMatrix.symm (M y), ?_, by ext y i j; simp [φ, effectVec_apply]⟩
  intro y _ i _ j _
  rw [Metric.mem_closedBall, dist_zero_right]
  have hle1 : M y ≤ (1 : CStarMatrix d d ℂ) := by
    rw [← M.sum_eq_one]; exact Finset.single_le_sum (fun y' _ ↦ M.nonneg y') (Finset.mem_univ y)
  exact CStarMatrix.norm_entry_le_norm.trans
    (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle1 (M.nonneg y))

/-- Closed convex envelope `C̄` of a measurement concept class `C`. -/
def convexClosure (C : Set (QuantumObservable d Y)) : Set (QuantumObservable d Y) :=
  effectVec ⁻¹' closure (convexHull ℝ (effectVec '' C))

theorem convexClosure_def (C : Set (QuantumObservable d Y)) :
    convexClosure C = effectVec ⁻¹' closure (convexHull ℝ (effectVec '' C)) := by rfl
@[simp, grind =] theorem mem_convexClosure_iff {C : Set (QuantumObservable d Y)}
    {M : QuantumObservable d Y} :
    M ∈ convexClosure C ↔ effectVec M ∈ closure (convexHull ℝ (effectVec '' C)) := by rfl

/-- Extreme-point concept class `C*` consisting of all extreme points of `convexClosure C`. -/
def extremeConceptClass (C : Set (QuantumObservable d Y)) : Set (QuantumObservable d Y) :=
  effectVec ⁻¹' Set.extremePoints ℝ (closure (convexHull ℝ (effectVec '' C)))

theorem extremeConceptClass_def (C : Set (QuantumObservable d Y)) :
    extremeConceptClass C =
      effectVec ⁻¹' Set.extremePoints ℝ (closure (convexHull ℝ (effectVec '' C))) := by rfl
@[simp, grind =] theorem mem_extremeConceptClass_iff {C : Set (QuantumObservable d Y)}
    {M : QuantumObservable d Y} :
    M ∈ extremeConceptClass C ↔
      effectVec M ∈ Set.extremePoints ℝ (closure (convexHull ℝ (effectVec '' C))) := by rfl

/-- Every concept class `C` is contained in its closed convex envelope `convexClosure C`. -/
theorem subset_convexClosure (C : Set (QuantumObservable d Y)) : C ⊆ convexClosure C :=
  fun M hM ↦ mem_convexClosure_iff.mpr (subset_closure (subset_convexHull ℝ _ ⟨M, hM, rfl⟩))

/-- The extreme-point concept class `extremeConceptClass C` is contained in `convexClosure C`. -/
theorem extremeConceptClass_subset_convexClosure (C : Set (QuantumObservable d Y)) :
    extremeConceptClass C ⊆ convexClosure C :=
  fun _ hM ↦ mem_convexClosure_iff.mpr (mem_extremePoints.mp (mem_extremeConceptClass_iff.mp hM)).1

/-- Image of `convexClosure C` under `effectVec` equals the closed convex hull of
`effectVec '' C`. -/
theorem image_effectVec_convexClosure (C : Set (QuantumObservable d Y)) :
    effectVec '' convexClosure C = closure (convexHull ℝ (effectVec '' C)) := by
  rw [convexClosure_def, Set.image_preimage_eq_iff]
  exact closure_minimal (convexHull_min (Set.image_subset_range _ _) convex_range_effectVec)
    isCompact_range_effectVec.isClosed

/-- Image of `extremeConceptClass C` under `effectVec` equals the extreme points of the closed
convex hull of `effectVec '' C`. -/
theorem image_effectVec_extremeConceptClass (C : Set (QuantumObservable d Y)) :
    effectVec '' extremeConceptClass C =
      Set.extremePoints ℝ (closure (convexHull ℝ (effectVec '' C))) := by
  rw [extremeConceptClass_def, Set.image_preimage_eq_iff]
  exact (extremePoints_subset (𝕜 := ℝ)).trans
    (closure_minimal (convexHull_min (Set.image_subset_range _ _) convex_range_effectVec)
      isCompact_range_effectVec.isClosed)

/-- Compactness of `effectVec '' convexClosure C`. -/
theorem isCompact_image_convexClosure (C : Set (QuantumObservable d Y)) :
    IsCompact (effectVec '' convexClosure C) := by
  rw [image_effectVec_convexClosure]
  exact isCompact_range_effectVec.of_isClosed_subset isClosed_closure
    (closure_minimal (convexHull_min (Set.image_subset_range _ _) convex_range_effectVec)
      isCompact_range_effectVec.isClosed)

/-- Krein–Milman recovery: the closed convex hull of `effectVec '' extremeConceptClass C` equals
`effectVec '' convexClosure C`. -/
theorem closure_convexHull_image_extremeConceptClass (C : Set (QuantumObservable d Y)) :
    closure (convexHull ℝ (effectVec '' extremeConceptClass C)) =
      effectVec '' convexClosure C := by
  have := locallyConvexSpace_pi_cstarMatrix (d := d) (Y := Y)
  have hcomp : IsCompact (closure (convexHull ℝ (effectVec '' C))) := by
    rw [← image_effectVec_convexClosure]; exact isCompact_image_convexClosure C
  rw [image_effectVec_extremeConceptClass, image_effectVec_convexClosure]
  exact closure_convexHull_extremePoints hcomp (convex_convexHull ℝ _).closure

/-- Closed convex envelope of `extremeConceptClass C` coincides with `convexClosure C`. -/
theorem convexClosure_extremeConceptClass (C : Set (QuantumObservable d Y)) :
    convexClosure (extremeConceptClass C) = convexClosure C := by
  rw [convexClosure_def, closure_convexHull_image_extremeConceptClass,
    image_effectVec_convexClosure, ← convexClosure_def]

/-- For finite `C`, `convexClosure C` is the preimage of `convexHull ℝ (effectVec '' C)`. -/
theorem convexClosure_eq_preimage_convexHull_of_finite
    {C : Set (QuantumObservable d Y)} (hC : C.Finite) :
    convexClosure C = effectVec ⁻¹' convexHull ℝ (effectVec '' C) := by
  rw [convexClosure_def, ((hC.image effectVec).isClosed_convexHull ℝ).closure_eq]

/-- For finite `C`, every extreme point of `convexClosure C` lies in `C`. -/
theorem extremeConceptClass_subset_of_finite
    {C : Set (QuantumObservable d Y)} (hC : C.Finite) :
    extremeConceptClass C ⊆ C := by
  intro M hM
  rw [mem_extremeConceptClass_iff, ((hC.image effectVec).isClosed_convexHull ℝ).closure_eq] at hM
  exact effectVec_injective.mem_set_image.mp (extremePoints_convexHull_subset hM)

/-- Extended cardinality bound `|C*| ≤ |C|` for the extreme-point concept class. -/
theorem encard_extremeConceptClass_le (C : Set (QuantumObservable d Y)) :
    (extremeConceptClass C).encard ≤ C.encard := by
  by_cases hC : C.Finite
  · exact Set.encard_le_encard (extremeConceptClass_subset_of_finite hC)
  · rw [Set.Infinite.encard_eq hC]; exact le_top

/-- Any nonempty concept class `C` has a nonempty extreme-point concept class `C*`. -/
theorem extremeConceptClass_nonempty {C : Set (QuantumObservable d Y)} (hC : C.Nonempty) :
    (extremeConceptClass C).Nonempty := by
  have := locallyConvexSpace_pi_cstarMatrix (d := d) (Y := Y)
  have hcomp : IsCompact (closure (convexHull ℝ (effectVec '' C))) := by
    rw [← image_effectVec_convexClosure]; exact isCompact_image_convexClosure C
  have hext : (Set.extremePoints ℝ (closure (convexHull ℝ (effectVec '' C)))).Nonempty :=
    hcomp.extremePoints_nonempty ((hC.image effectVec).convexHull).closure
  rw [← image_effectVec_extremeConceptClass] at hext
  exact hext.of_image

/-- Optimal generalization loss over `convexClosure C` equals `optLoss D l C` for nonempty `C`. -/
theorem optLoss_convexClosure_eq [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D)
    (l : Y → Y → ℝ) {C : Set (QuantumObservable d Y)} (hC : C.Nonempty) :
    optLoss D l (convexClosure C) = optLoss D l C := by
  have hCbar : (convexClosure C).Nonempty := hC.mono (subset_convexClosure C)
  refine le_antisymm ((le_optLoss_iff hD l hC).mpr fun M hM ↦
    optLoss_le_genLoss hD l (subset_convexClosure C hM)) ((le_optLoss_iff hD l hCbar).mpr ?_)
  have hsub : closure (convexHull ℝ (effectVec '' C)) ⊆
      {F : Y → CStarMatrix d d ℂ | optLoss D l C ≤ genLossCLM D l F} := by
    refine closure_minimal (convexHull_min ?_ ?_)
      (isClosed_Ici.preimage (genLossCLM D l).continuous)
    · rintro _ ⟨M, hM, rfl⟩
      change optLoss D l C ≤ genLossCLM D l (⇑M)
      rw [genLossCLM_coe hD l M]; exact optLoss_le_genLoss hD l hM
    · exact (convex_Ici (optLoss D l C)).linear_preimage (genLossCLM D l).toLinearMap
  intro M hM
  have hmem : optLoss D l C ≤ genLossCLM D l (⇑M) := hsub (mem_convexClosure_iff.mp hM)
  rwa [genLossCLM_coe hD l M] at hmem

/-- Optimal generalization loss over `convexClosure C` equals that over `extremeConceptClass C`. -/
theorem optLoss_convexClosure_eq_extremeConceptClass [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {D : Measure (Matrix d d ℂ × Y)}
    (hD : IsQuantumSampleDistribution D) (l : Y → Y → ℝ)
    {C : Set (QuantumObservable d Y)} (hC : C.Nonempty) :
    optLoss D l (convexClosure C) = optLoss D l (extremeConceptClass C) := by
  rw [← convexClosure_extremeConceptClass C]
  exact optLoss_convexClosure_eq hD l (extremeConceptClass_nonempty hC)

/-- Optimal generalization loss over `extremeConceptClass C` equals `optLoss D l C`. -/
theorem optLoss_extremeConceptClass_eq [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {D : Measure (Matrix d d ℂ × Y)} (hD : IsQuantumSampleDistribution D)
    (l : Y → Y → ℝ) {C : Set (QuantumObservable d Y)} (hC : C.Nonempty) :
    optLoss D l (extremeConceptClass C) = optLoss D l C := by
  rw [← optLoss_convexClosure_eq_extremeConceptClass hD l hC, optLoss_convexClosure_eq hD l hC]

/-- The optimal generalization loss `optLoss D l C` of any nonempty concept class `C` is attained
at an extreme point `M ∈ extremeConceptClass C`. -/
theorem exists_mem_extremeConceptClass_genLoss_eq_optLoss [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {D : Measure (Matrix d d ℂ × Y)}
    (hD : IsQuantumSampleDistribution D) (l : Y → Y → ℝ)
    {C : Set (QuantumObservable d Y)} (hC : C.Nonempty) :
    ∃ M ∈ extremeConceptClass C, genLoss D l M = optLoss D l C := by
  have := locallyConvexSpace_pi_cstarMatrix (d := d) (Y := Y)
  let K : Set (Y → CStarMatrix d d ℂ) := closure (convexHull ℝ (effectVec '' C))
  have hKcomp : IsCompact K := by
    rw [show K = effectVec '' convexClosure C from (image_effectVec_convexClosure C).symm]
    exact isCompact_image_convexClosure C
  have hKne : K.Nonempty := ((hC.image effectVec).convexHull).closure
  let f : StrongDual ℝ (Y → CStarMatrix d d ℂ) := -(genLossCLM D l)
  let F : Set (Y → CStarMatrix d d ℂ) := f.toExposed K
  obtain ⟨x₀, hx₀K, hx₀min⟩ := hKcomp.exists_isMinOn hKne (genLossCLM D l).continuous.continuousOn
  have hFne : F.Nonempty := ⟨x₀, hx₀K, fun y hy ↦ neg_le_neg (isMinOn_iff.mp hx₀min y hy)⟩
  have hexp : IsExposed ℝ K F := ContinuousLinearMap.toExposed.isExposed
  have hFcomp : IsCompact F :=
    hKcomp.of_isClosed_subset (hexp.isClosed isClosed_closure) hexp.subset
  obtain ⟨x, hxExtF⟩ := hFcomp.extremePoints_nonempty hFne
  rw [hexp.isExtreme.extremePoints_eq] at hxExtF
  obtain ⟨hxF, hxExtK⟩ := hxExtF
  have hxImg : x ∈ effectVec '' extremeConceptClass C := by
    rwa [image_effectVec_extremeConceptClass]
  obtain ⟨M, hM, rfl⟩ := hxImg
  refine ⟨M, hM, le_antisymm ((le_optLoss_iff hD l hC).mpr fun N hN ↦ ?_) ?_⟩
  · have hNK : effectVec N ∈ K := mem_convexClosure_iff.mp (subset_convexClosure C hN)
    have hle' : genLossCLM D l (⇑M) ≤ genLossCLM D l (⇑N) :=
      neg_le_neg_iff.mp (hxF.2 (effectVec N) hNK)
    rwa [genLossCLM_coe hD l M, genLossCLM_coe hD l N] at hle'
  · rw [← optLoss_extremeConceptClass_eq hD l hC]
    exact optLoss_le_genLoss hD l hM

end ExtremePoints

end Papers.arxiv_2408_12683
end
