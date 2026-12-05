module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Khan, Arvind K. Saibaba,
   "Parametric Kernel Low-Rank Approximations Using Tensor Train Decomposition",
   arXiv:2406.06344, https://arxiv.org/abs/2406.06344, DOI: https://doi.org/10.1137/24m1663879.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06344.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Admissibility, PTTK-Global, and TT-Cross Interpolation

Formalization of three components of Abraham Khan and Arvind K. Saibaba,
*Parametric Kernel Low-Rank Approximations Using Tensor Train Decomposition*
(`arXiv:2406.06344`):

1. **Admissibility and Smoothness**: admissibility and weak admissibility of source/target boxes,
   smoothness of isotropic parametric kernels on admissible boxes, and unconditional smoothness of
   the squared-exponential and multiquadric kernels without admissibility.
2. **PTTK-Global**: optimality of the symmetric part in Frobenius and entrywise Chebyshev norms,
   symmetric block factorization of `symmPart (S * H * Tᵀ)`, thin-QR and spectral factorization,
   existence of the eigendecomposition, positive semidefiniteness of the truncated factors
   (PTTK-Global-1 and PTTK-Global-2), equivalence with the uncompressed form, and exact Frobenius
   truncation error formulas.
3. **Matrix Cross and TT-Cross Interpolation**: exact matrix skeleton decomposition from a
   low-rank factorization, nested multi-index sets, cross intersection matrices, TT-cross slices,
   and exactness of the TT-cross interpolation formula for tensors admitting a tensor-train
   decomposition with invertible interior cross intersection matrices.

All definitions and theorems use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_06344

open scoped BigOperators Matrix

/-! ### 1. Admissibility and Smoothness of Parametric Kernels -/

section Admissibility

/-- Two axis boxes `Bs` and `Bt` are *admissible* if their Euclidean distance is positive. -/
def IsAdmissible {d : ℕ} (Bs Bt : NumericalAnalysis.AxisBox d) : Prop :=
  0 < NumericalAnalysis.boxDist Bs.toSet Bt.toSet

theorem isAdmissible_def {d : ℕ} (Bs Bt : NumericalAnalysis.AxisBox d) :
    IsAdmissible Bs Bt ↔ 0 < NumericalAnalysis.boxDist Bs.toSet Bt.toSet := Iff.rfl

@[simp] theorem isAdmissible_iff {d : ℕ} {Bs Bt : NumericalAnalysis.AxisBox d} :
    IsAdmissible Bs Bt ↔ 0 < NumericalAnalysis.boxDist Bs.toSet Bt.toSet := Iff.rfl

/-- Two axis boxes `Bs` and `Bt` are *weakly admissible* if they intersect at a unique point. -/
def IsWeaklyAdmissible {d : ℕ} (Bs Bt : NumericalAnalysis.AxisBox d) : Prop :=
  ∃! x, x ∈ Bs.toSet ∩ Bt.toSet

theorem isWeaklyAdmissible_def {d : ℕ} (Bs Bt : NumericalAnalysis.AxisBox d) :
    IsWeaklyAdmissible Bs Bt ↔ ∃! x, x ∈ Bs.toSet ∩ Bt.toSet := Iff.rfl

/-- Points in admissible source and target boxes are distinct. -/
theorem ne_of_isAdmissible {d : ℕ} {Bs Bt : NumericalAnalysis.AxisBox d}
    (h : IsAdmissible Bs Bt) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Bs.toSet) (hy : y ∈ Bt.toSet) : x ≠ y := by
  have hpos : 0 < ‖x - y‖ :=
    lt_of_lt_of_le (isAdmissible_iff.mp h) (NumericalAnalysis.boxDist_le_norm hx hy)
  exact sub_ne_zero.mp (norm_pos_iff.mp hpos)

/-- Weakly admissible boxes have distance zero and hence are not admissible. -/
theorem not_isAdmissible_of_isWeaklyAdmissible {d : ℕ} {Bs Bt : NumericalAnalysis.AxisBox d}
    (h : IsWeaklyAdmissible Bs Bt) : ¬ IsAdmissible Bs Bt := by
  intro hadm
  rcases h with ⟨x, ⟨hxs, hxt⟩, -⟩
  exact ne_of_isAdmissible hadm hxs hxt rfl

/-- Isotropic parametric kernel `κ(x, y; ℓ) = g(‖x - y‖₂ / ℓ)` with a single length-scale
parameter `ℓ = θ 0`. -/
noncomputable def isotropicKernel {d : ℕ} (g : ℝ → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  g (‖x - y‖ / θ 0)

theorem isotropicKernel_def {d : ℕ} (g : ℝ → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin 1)) :
    isotropicKernel g x y θ = g (‖x - y‖ / θ 0) := by rfl

@[simp] theorem isotropicKernel_apply {d : ℕ} (g : ℝ → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin 1)) :
    isotropicKernel g x y θ = g (‖x - y‖ / θ 0) := by rfl

/-- Squared-exponential (SE) parametric kernel `κ(x, y; ℓ) = exp(-(‖x - y‖₂ / ℓ)²)`. -/
noncomputable def squaredExponentialKernel {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.exp (-((‖x - y‖ / θ 0) ^ 2))

theorem squaredExponentialKernel_def {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin 1)) :
    squaredExponentialKernel x y θ = Real.exp (-((‖x - y‖ / θ 0) ^ 2)) := by rfl

@[simp] theorem squaredExponentialKernel_apply {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin 1)) :
    squaredExponentialKernel x y θ = Real.exp (-((‖x - y‖ / θ 0) ^ 2)) := by rfl

/-- Multiquadric parametric kernel `κ(x, y; ℓ) = √(1 + (‖x - y‖₂ / ℓ)²)`. -/
noncomputable def multiquadricKernel {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sqrt (1 + (‖x - y‖ / θ 0) ^ 2)

theorem multiquadricKernel_def {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin 1)) :
    multiquadricKernel x y θ = Real.sqrt (1 + (‖x - y‖ / θ 0) ^ 2) := by rfl

@[simp] theorem multiquadricKernel_apply {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin 1)) :
    multiquadricKernel x y θ = Real.sqrt (1 + (‖x - y‖ / θ 0) ^ 2) := by rfl

private noncomputable def diffProjCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1 + d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ (splitDomain ξ).1 - (splitDomain ξ).2.2
      map_add' := fun ξ η ↦ by
        ext i; simp [splitDomain_def, splitIdxLeft_def, splitIdxRight_def]; ring
      map_smul' := fun c ξ ↦ by
        ext i; simp [splitDomain_def, splitIdxLeft_def, splitIdxRight_def]; ring }

private theorem diffProjCLM_apply (d : ℕ) (ξ : EuclideanSpace ℝ (Fin (d + 1 + d))) :
    diffProjCLM d ξ = (splitDomain ξ).1 - (splitDomain ξ).2.2 := by rfl

private noncomputable def paramProjCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1 + d)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ (splitDomain ξ).2.1 0
      map_add' := fun ξ η ↦ by simp [splitDomain_def, splitIdxMid_def]
      map_smul' := fun c ξ ↦ by simp [splitDomain_def, splitIdxMid_def] }

private theorem paramProjCLM_apply (d : ℕ) (ξ : EuclideanSpace ℝ (Fin (d + 1 + d))) :
    paramProjCLM d ξ = (splitDomain ξ).2.1 0 := by rfl

private theorem splitDomain_mem_of_mem_concatBox {d dθ : ℕ}
    {Bs : NumericalAnalysis.AxisBox d} {Bp : NumericalAnalysis.AxisBox dθ}
    {Bt : NumericalAnalysis.AxisBox d} {ξ : EuclideanSpace ℝ (Fin (d + dθ + d))}
    (hξ : ξ ∈ (concatBox Bs Bp Bt).toSet) :
    (splitDomain ξ).1 ∈ Bs.toSet ∧ (splitDomain ξ).2.1 ∈ Bp.toSet ∧
      (splitDomain ξ).2.2 ∈ Bt.toSet := by
  have h := hξ
  rw [← joinDomain_splitDomain ξ, joinDomain_mem_concatBox_iff] at h
  exact h

/-- Smoothness of `f_κ` for an isotropic parametric kernel on admissible boxes with positive
length-scale box `Bp` (`Bp.lower 0 > 0`). Holds for every smoothness order `n : WithTop ℕ∞`,
including `C^∞` (`(∞ : ℕ∞)`) and real-analytic (`⊤`). -/
theorem contDiffOn_fKappa_isotropicKernel {d : ℕ}
    {Bs Bt : NumericalAnalysis.AxisBox d} {Bp : NumericalAnalysis.AxisBox 1}
    {g : ℝ → ℝ} {n : WithTop ℕ∞}
    (hadm : IsAdmissible Bs Bt) (hBp : 0 < Bp.lower 0)
    (hg : ContDiffOn ℝ n g (Set.Ioi 0)) :
    ContDiffOn ℝ n (fKappa (isotropicKernel g)) (concatBox Bs Bp Bt).toSet := by
  intro ξ hξ
  have hmem := splitDomain_mem_of_mem_concatBox hξ
  have hdiff_ne : diffProjCLM d ξ ≠ 0 := by
    rw [diffProjCLM_apply]
    exact sub_ne_zero.mpr (ne_of_isAdmissible hadm hmem.1 hmem.2.2)
  have hparam_pos : 0 < paramProjCLM d ξ := by
    rw [paramProjCLM_apply]
    exact lt_of_lt_of_le hBp ((NumericalAnalysis.AxisBox.mem_toSet_iff.mp hmem.2.1) 0).1
  have hnorm : ContDiffAt ℝ n (fun ζ ↦ ‖diffProjCLM d ζ‖) ξ :=
    (contDiffAt_norm (𝕜 := ℝ) hdiff_ne).comp ξ (diffProjCLM d).contDiff.contDiffAt
  have hdiv : ContDiffAt ℝ n (fun ζ ↦ ‖diffProjCLM d ζ‖ / paramProjCLM d ζ) ξ :=
    hnorm.div (paramProjCLM d).contDiff.contDiffAt (ne_of_gt hparam_pos)
  have hq_pos : 0 < ‖diffProjCLM d ξ‖ / paramProjCLM d ξ :=
    div_pos (norm_pos_iff.mpr hdiff_ne) hparam_pos
  have hg_at : ContDiffAt ℝ n g (‖diffProjCLM d ξ‖ / paramProjCLM d ξ) :=
    hg.contDiffAt (isOpen_Ioi.mem_nhds hq_pos)
  have hcomp : ContDiffAt ℝ n (fun ζ ↦ g (‖diffProjCLM d ζ‖ / paramProjCLM d ζ)) ξ :=
    hg_at.comp ξ hdiv
  have hfun : fKappa (isotropicKernel g) = fun ζ ↦ g (‖diffProjCLM d ζ‖ / paramProjCLM d ζ) := by
    funext ζ; simp [fKappa_def, diffProjCLM_apply, paramProjCLM_apply]
  rw [hfun]
  exact hcomp.contDiffWithinAt

private theorem contDiffAt_sq_ratio {d : ℕ}
    {Bs Bt : NumericalAnalysis.AxisBox d} {Bp : NumericalAnalysis.AxisBox 1}
    {n : WithTop ℕ∞} (hBp : 0 < Bp.lower 0)
    {ξ : EuclideanSpace ℝ (Fin (d + 1 + d))} (hξ : ξ ∈ (concatBox Bs Bp Bt).toSet) :
    ContDiffAt ℝ n (fun ζ ↦ (‖diffProjCLM d ζ‖ / paramProjCLM d ζ) ^ 2) ξ := by
  have hmem := splitDomain_mem_of_mem_concatBox hξ
  have hparam_pos : 0 < paramProjCLM d ξ := by
    rw [paramProjCLM_apply]
    exact lt_of_lt_of_le hBp ((NumericalAnalysis.AxisBox.mem_toSet_iff.mp hmem.2.1) 0).1
  have hnum : ContDiffAt ℝ n (fun ζ ↦ ‖diffProjCLM d ζ‖ ^ 2) ξ :=
    (contDiff_norm_sq ℝ).contDiffAt.comp ξ (diffProjCLM d).contDiff.contDiffAt
  have hden : ContDiffAt ℝ n (fun ζ ↦ (paramProjCLM d ζ) ^ 2) ξ :=
    (paramProjCLM d).contDiff.contDiffAt.pow 2
  have hden_ne : (paramProjCLM d ξ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hparam_pos)
  have heq : (fun ζ ↦ (‖diffProjCLM d ζ‖ / paramProjCLM d ζ) ^ 2) =
      fun ζ ↦ ‖diffProjCLM d ζ‖ ^ 2 / (paramProjCLM d ζ) ^ 2 := by
    funext ζ; rw [div_pow]
  rw [heq]
  exact hnum.div hden hden_ne

/-- The squared-exponential kernel yields a smooth (and analytic) function `f_κ` on
`Bs × Bp × Bt` whenever `Bp.lower 0 > 0`, without any admissibility assumption on `Bs` and `Bt`. -/
theorem contDiffOn_fKappa_squaredExponential {d : ℕ}
    {Bs Bt : NumericalAnalysis.AxisBox d} {Bp : NumericalAnalysis.AxisBox 1}
    {n : WithTop ℕ∞} (hBp : 0 < Bp.lower 0) :
    ContDiffOn ℝ n (fKappa (squaredExponentialKernel (d := d))) (concatBox Bs Bp Bt).toSet := by
  intro ξ hξ
  have hsq := contDiffAt_sq_ratio (n := n) hBp hξ
  have hcomp : ContDiffAt ℝ n
      (fun ζ ↦ Real.exp (-((‖diffProjCLM d ζ‖ / paramProjCLM d ζ) ^ 2))) ξ :=
    Real.contDiff_exp.contDiffAt.comp ξ hsq.neg
  have hfun : fKappa (squaredExponentialKernel (d := d)) =
      fun ζ ↦ Real.exp (-((‖diffProjCLM d ζ‖ / paramProjCLM d ζ) ^ 2)) := by
    funext ζ; simp [fKappa_def, diffProjCLM_apply, paramProjCLM_apply]
  rw [hfun]
  exact hcomp.contDiffWithinAt

/-- The multiquadric kernel yields a smooth (and analytic) function `f_κ` on `Bs × Bp × Bt`
whenever `Bp.lower 0 > 0`, without any admissibility assumption on `Bs` and `Bt`. -/
theorem contDiffOn_fKappa_multiquadric {d : ℕ}
    {Bs Bt : NumericalAnalysis.AxisBox d} {Bp : NumericalAnalysis.AxisBox 1}
    {n : WithTop ℕ∞} (hBp : 0 < Bp.lower 0) :
    ContDiffOn ℝ n (fKappa (multiquadricKernel (d := d))) (concatBox Bs Bp Bt).toSet := by
  intro ξ hξ
  have hsq := contDiffAt_sq_ratio (n := n) hBp hξ
  have hpos : 0 < 1 + (‖diffProjCLM d ξ‖ / paramProjCLM d ξ) ^ 2 := by positivity
  have hcomp : ContDiffAt ℝ n
      (fun ζ ↦ Real.sqrt (1 + (‖diffProjCLM d ζ‖ / paramProjCLM d ζ) ^ 2)) ξ :=
    (Real.contDiffAt_sqrt (ne_of_gt hpos)).comp ξ (contDiffAt_const.add hsq)
  have hfun : fKappa (multiquadricKernel (d := d)) =
      fun ζ ↦ Real.sqrt (1 + (‖diffProjCLM d ζ‖ / paramProjCLM d ζ) ^ 2) := by
    funext ζ; simp [fKappa_def, diffProjCLM_apply, paramProjCLM_apply]
  rw [hfun]
  exact hcomp.contDiffWithinAt

end Admissibility

/-! ### 2. Global Low-Rank Approximation (PTTK-Global) -/

section PTTKGlobal

/-- Symmetric part `(1 / 2) • (A + Aᵀ)` of a real square matrix `A`. -/
noncomputable def symmPart {m : Type*} (A : Matrix m m ℝ) : Matrix m m ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

theorem symmPart_def {m : Type*} (A : Matrix m m ℝ) :
    symmPart A = (1 / 2 : ℝ) • (A + Aᵀ) := by rfl

@[simp] theorem symmPart_apply {m : Type*} (A : Matrix m m ℝ) (i j : m) :
    symmPart A i j = (A i j + A j i) / 2 := by
  simp only [symmPart_def, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul]; ring

theorem symmPart_isSymm {m : Type*} (A : Matrix m m ℝ) : (symmPart A).IsSymm := by
  ext i j; simp [add_comm]

theorem symmPart_eq_self_of_isSymm {m : Type*} {A : Matrix m m ℝ} (hA : A.IsSymm) :
    symmPart A = A := by
  ext i j; have hij : A j i = A i j := congrFun (congrFun hA i) j
  simp only [symmPart_apply, hij]; ring

/-- Frobenius norm `‖A‖_F = √(∑_{i,j} A_{i,j}²)` of a finite real matrix. -/
noncomputable def frobNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (∑ i : m, ∑ j : n, A i j ^ 2)

theorem frobNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm A = Real.sqrt (∑ i : m, ∑ j : n, A i j ^ 2) := by rfl

theorem frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

theorem frobNorm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm A ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Pythagorean identity for Frobenius approximation by symmetric matrices: the skew-symmetric
residual `A - symmPart A` is orthogonal to every symmetric difference `symmPart A - X`. -/
theorem frobNorm_sq_sub_of_isSymm {m : Type*} [Fintype m]
    (A X : Matrix m m ℝ) (hX : X.IsSymm) :
    frobNorm (A - X) ^ 2 =
      frobNorm (A - symmPart A) ^ 2 + frobNorm (symmPart A - X) ^ 2 := by
  rw [frobNorm_sq_eq_sum_sq, frobNorm_sq_eq_sum_sq, frobNorm_sq_eq_sum_sq]
  have hcross : ∑ i : m, ∑ j : m,
      ((A - symmPart A) i j) * ((symmPart A - X) i j) = 0 := by
    have hneg : ∑ i : m, ∑ j : m, ((A - symmPart A) i j) * ((symmPart A - X) i j) =
        -(∑ i : m, ∑ j : m, ((A - symmPart A) i j) * ((symmPart A - X) i j)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hXij : X j i = X i j := congrFun (congrFun hX i) j
      simp only [Matrix.sub_apply, symmPart_apply, hXij]
      ring
    linarith
  have hsplit : ∑ i : m, ∑ j : m, ((A - X) i j) ^ 2 =
      (∑ i : m, ∑ j : m, ((A - symmPart A) i j) ^ 2) +
      (∑ i : m, ∑ j : m, ((symmPart A - X) i j) ^ 2) +
      2 * ∑ i : m, ∑ j : m, ((A - symmPart A) i j) * ((symmPart A - X) i j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.sub_apply]
    ring
  linarith

/-- Optimality of the symmetric part in the Frobenius norm: `symmPart A` minimizes
`‖A - X‖_F` over all symmetric matrices `X`. -/
theorem frobNorm_sub_symmPart_le {m : Type*} [Fintype m]
    (A X : Matrix m m ℝ) (hX : X.IsSymm) :
    frobNorm (A - symmPart A) ≤ frobNorm (A - X) := by
  have hsq : frobNorm (A - symmPart A) ^ 2 ≤ frobNorm (A - X) ^ 2 := by
    rw [frobNorm_sq_sub_of_isSymm A X hX]
    linarith [sq_nonneg (frobNorm (symmPart A - X))]
  have h1 := frobNorm_nonneg (A - symmPart A)
  have h2 := frobNorm_nonneg (A - X)
  nlinarith

/-- Optimality of the symmetric part in the entrywise Chebyshev norm: `symmPart A` minimizes
`‖A - X‖_C` over all symmetric matrices `X`. -/
theorem matrixChebNorm_sub_symmPart_le {m : Type*} [Fintype m]
    (A X : Matrix m m ℝ) (hX : X.IsSymm) :
    matrixChebNorm (A - symmPart A) ≤ matrixChebNorm (A - X) := by
  rw [matrixChebNorm_le_iff (matrixChebNorm_nonneg _)]
  intro i j
  have hXij : X j i = X i j := congrFun (congrFun hX i) j
  have hEntry : (A - symmPart A) i j = ((A - X) i j - (A - X) j i) / 2 := by
    simp only [Matrix.sub_apply, symmPart_apply, hXij]; ring
  rw [hEntry, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri : |(A - X) i j - (A - X) j i| ≤ |(A - X) i j| + |(A - X) j i| :=
    abs_sub _ _
  have h1 : |(A - X) i j| ≤ matrixChebNorm (A - X) := abs_le_matrixChebNorm (A - X) i j
  have h2 : |(A - X) j i| ≤ matrixChebNorm (A - X) := abs_le_matrixChebNorm (A - X) j i
  linarith

/-- Symmetric block core matrix `Ĥ = [[0, (1/2) H], [(1/2) Hᵀ, 0]]` used in PTTK-Global. -/
noncomputable def symmCoreBlock {s t : ℕ} (H : Matrix (Fin s) (Fin t) ℝ) :
    Matrix (Fin s ⊕ Fin t) (Fin s ⊕ Fin t) ℝ :=
  Matrix.fromBlocks 0 ((1 / 2 : ℝ) • H) ((1 / 2 : ℝ) • Hᵀ) 0

theorem symmCoreBlock_def {s t : ℕ} (H : Matrix (Fin s) (Fin t) ℝ) :
    symmCoreBlock H = Matrix.fromBlocks 0 ((1 / 2 : ℝ) • H) ((1 / 2 : ℝ) • Hᵀ) 0 := by rfl

theorem symmCoreBlock_isSymm {s t : ℕ} (H : Matrix (Fin s) (Fin t) ℝ) :
    (symmCoreBlock H).IsSymm := by
  ext (i | i) (j | j) <;> simp [symmCoreBlock_def]

/-- Horizontal concatenation `[S, T]` of two factor matrices with the same row dimension. -/
def concatFactorCols {m s t : ℕ} (S : Matrix (Fin m) (Fin s) ℝ)
    (T : Matrix (Fin m) (Fin t) ℝ) : Matrix (Fin m) (Fin s ⊕ Fin t) ℝ :=
  Matrix.of fun i j ↦ j.elim (S i) (T i)

theorem concatFactorCols_def {m s t : ℕ} (S : Matrix (Fin m) (Fin s) ℝ)
    (T : Matrix (Fin m) (Fin t) ℝ) :
    concatFactorCols S T = Matrix.of fun i j ↦ j.elim (S i) (T i) := by rfl

@[simp] theorem concatFactorCols_apply_inl {m s t : ℕ} (S : Matrix (Fin m) (Fin s) ℝ)
    (T : Matrix (Fin m) (Fin t) ℝ) (i : Fin m) (a : Fin s) :
    concatFactorCols S T i (Sum.inl a) = S i a := by rfl

@[simp] theorem concatFactorCols_apply_inr {m s t : ℕ} (S : Matrix (Fin m) (Fin s) ℝ)
    (T : Matrix (Fin m) (Fin t) ℝ) (i : Fin m) (b : Fin t) :
    concatFactorCols S T i (Sum.inr b) = T i b := by rfl

/-- Symmetric block factorization of the symmetrized PTTK approximation:
`(1 / 2) (S H Tᵀ + T Hᵀ Sᵀ) = [S, T] Ĥ [S, T]ᵀ`. -/
theorem symmPart_pttk_eq_block {m s t : ℕ} (S : Matrix (Fin m) (Fin s) ℝ)
    (H : Matrix (Fin s) (Fin t) ℝ) (T : Matrix (Fin m) (Fin t) ℝ) :
    symmPart (S * H * Tᵀ) =
      concatFactorCols S T * symmCoreBlock H * (concatFactorCols S T)ᵀ := by
  ext i j
  simp only [symmPart_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_sum_type, concatFactorCols_apply_inl, concatFactorCols_apply_inr,
    symmCoreBlock_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
    Matrix.smul_apply, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
  have h1 : (∑ b : Fin t, (∑ a : Fin s, S i a * ((1 / 2 : ℝ) * H a b)) * T j b) =
      (1 / 2 : ℝ) * ∑ b : Fin t, (∑ a : Fin s, S i a * H a b) * T j b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have h2 : (∑ a : Fin s, (∑ b : Fin t, T i b * ((1 / 2 : ℝ) * H a b)) * S j a) =
      (1 / 2 : ℝ) * ∑ b : Fin t, (∑ a : Fin s, S j a * H a b) * T i b := by
    rw [Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [h1, h2]
  ring

/-- Diagonal matrix retaining the nonnegative parts `max (lam i) 0` of eigenvalues. -/
def posPartDiag {k : ℕ} (lam : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i ↦ max (lam i) 0

theorem posPartDiag_def {k : ℕ} (lam : Fin k → ℝ) :
    posPartDiag lam = Matrix.diagonal fun i ↦ max (lam i) 0 := by rfl

@[simp] theorem posPartDiag_apply {k : ℕ} (lam : Fin k → ℝ) (i j : Fin k) :
    posPartDiag lam i j = if i = j then max (lam i) 0 else 0 := by
  simp [posPartDiag_def, Matrix.diagonal_apply]

/-- Diagonal matrix retaining the nonnegative parts of eigenvalues selected by `keep`. -/
def threshDiag {k : ℕ} (lam : Fin k → ℝ) (keep : Fin k → Prop) [DecidablePred keep] :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i ↦ if keep i then max (lam i) 0 else 0

theorem threshDiag_def {k : ℕ} (lam : Fin k → ℝ) (keep : Fin k → Prop) [DecidablePred keep] :
    threshDiag lam keep = Matrix.diagonal fun i ↦ if keep i then max (lam i) 0 else 0 := by rfl

@[simp] theorem threshDiag_apply {k : ℕ} (lam : Fin k → ℝ) (keep : Fin k → Prop)
    [DecidablePred keep] (i j : Fin k) :
    threshDiag lam keep i j = if i = j then (if keep i then max (lam i) 0 else 0) else 0 := by
  simp [threshDiag_def, Matrix.diagonal_apply]

/-- Exact algebraic identity combining the thin QR factorization `[S, T] = Q R` with the
symmetric eigendecomposition `R Ĥ Rᵀ = U Λ Uᵀ`. -/
theorem pttkGlobal_qr_eig_identity {m s t k : ℕ}
    {S : Matrix (Fin m) (Fin s) ℝ} {H : Matrix (Fin s) (Fin t) ℝ}
    {T : Matrix (Fin m) (Fin t) ℝ} {Q : Matrix (Fin m) (Fin k) ℝ}
    {R : Matrix (Fin k) (Fin s ⊕ Fin t) ℝ} {U : Matrix (Fin k) (Fin k) ℝ}
    {lam : Fin k → ℝ}
    (hQR : concatFactorCols S T = Q * R)
    (hEig : R * symmCoreBlock H * Rᵀ = U * Matrix.diagonal lam * Uᵀ) :
    symmPart (S * H * Tᵀ) = Q * U * Matrix.diagonal lam * (Q * U)ᵀ := by
  rw [symmPart_pttk_eq_block, hQR, Matrix.transpose_mul]
  calc Q * R * symmCoreBlock H * (Rᵀ * Qᵀ)
      = Q * (R * symmCoreBlock H * Rᵀ) * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * (U * Matrix.diagonal lam * Uᵀ) * Qᵀ := by rw [hEig]
    _ = Q * U * Matrix.diagonal lam * (Q * U)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Existence of an orthogonal eigendecomposition `R Ĥ Rᵀ = U Λ Uᵀ` for any block core `H` and
factor `R`, via the real spectral theorem. -/
theorem exists_pttkGlobal_eigendecomp {s t k : ℕ}
    (H : Matrix (Fin s) (Fin t) ℝ) (R : Matrix (Fin k) (Fin s ⊕ Fin t) ℝ) :
    ∃ (U : Matrix (Fin k) (Fin k) ℝ) (lam : Fin k → ℝ),
      U.IsOrthonormalCols ∧ R * symmCoreBlock H * Rᵀ = U * Matrix.diagonal lam * Uᵀ := by
  let M : Matrix (Fin k) (Fin k) ℝ := R * symmCoreBlock H * Rᵀ
  have hM : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    change (R * symmCoreBlock H * Rᵀ)ᵀ = R * symmCoreBlock H * Rᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (symmCoreBlock_isSymm H).eq, Matrix.mul_assoc]
  refine ⟨(hM.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ), hM.eigenvalues, ?_, ?_⟩
  · rw [Matrix.isOrthonormalCols_iff]
    have hu := Unitary.coe_star_mul_self hM.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  · have hspec := hM.spectral_theorem
    simpa [M, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def, Matrix.mul_assoc] using hspec

private theorem posSemidef_mul_diagonal_mul_transpose {m k : ℕ}
    (M : Matrix (Fin m) (Fin k) ℝ) (d : Fin k → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (M * Matrix.diagonal d * Mᵀ).PosSemidef := by
  let B : Matrix (Fin m) (Fin k) ℝ := M * Matrix.diagonal (fun i ↦ Real.sqrt (d i))
  have hsq : Matrix.diagonal (fun i ↦ Real.sqrt (d i)) *
      Matrix.diagonal (fun i ↦ Real.sqrt (d i)) = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; exact Real.mul_self_sqrt (hd i)
  have heq : M * Matrix.diagonal d * Mᵀ = B * Bᴴ := by
    simp only [B, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.diagonal_transpose]
    calc M * Matrix.diagonal d * Mᵀ
        = M * (Matrix.diagonal (fun i ↦ Real.sqrt (d i)) *
            Matrix.diagonal (fun i ↦ Real.sqrt (d i))) * Mᵀ := by rw [hsq]
      _ = M * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) *
            (Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Mᵀ) := by simp only [Matrix.mul_assoc]
  rw [heq]
  exact Matrix.posSemidef_self_mul_conjTranspose B

/-- Positive semidefiniteness of the PTTK-Global-1 (`Compress = false`) approximation
`Q (U Λ_+ Uᵀ) Qᵀ`. -/
theorem pttkGlobal1_posSemidef {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ)
    (U : Matrix (Fin k) (Fin k) ℝ) (lam : Fin k → ℝ) :
    (Q * (U * posPartDiag lam * Uᵀ) * Qᵀ).PosSemidef := by
  have heq : Q * (U * posPartDiag lam * Uᵀ) * Qᵀ =
      (Q * U) * Matrix.diagonal (fun i ↦ max (lam i) 0) * (Q * U)ᵀ := by
    simp only [posPartDiag_def, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [heq]
  exact posSemidef_mul_diagonal_mul_transpose (Q * U) (fun i ↦ max (lam i) 0)
    (fun i ↦ le_max_right _ _)

/-- Symmetry of the PTTK-Global-1 approximation `Q (U Λ_+ Uᵀ) Qᵀ`. -/
theorem pttkGlobal1_isSymm {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ)
    (U : Matrix (Fin k) (Fin k) ℝ) (lam : Fin k → ℝ) :
    (Q * (U * posPartDiag lam * Uᵀ) * Qᵀ).IsSymm := by
  have h := (pttkGlobal1_posSemidef Q U lam).isHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- Positive semidefiniteness of the PTTK-Global-2 (`Compress = true`) approximation
`(Q U) Λ̂ (Q U)ᵀ`. -/
theorem pttkGlobal2_posSemidef {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ)
    (U : Matrix (Fin k) (Fin k) ℝ) (lam : Fin k → ℝ)
    (keep : Fin k → Prop) [DecidablePred keep] :
    ((Q * U) * threshDiag lam keep * (Q * U)ᵀ).PosSemidef := by
  rw [threshDiag_def]
  refine posSemidef_mul_diagonal_mul_transpose (Q * U) _ fun i ↦ ?_
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- Symmetry of the PTTK-Global-2 approximation `(Q U) Λ̂ (Q U)ᵀ`. -/
theorem pttkGlobal2_isSymm {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ)
    (U : Matrix (Fin k) (Fin k) ℝ) (lam : Fin k → ℝ)
    (keep : Fin k → Prop) [DecidablePred keep] :
    ((Q * U) * threshDiag lam keep * (Q * U)ᵀ).IsSymm := by
  have h := (pttkGlobal2_posSemidef Q U lam keep).isHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- Equivalence between the compressed form `Z Λ̂ Zᵀ` (`Z = Q U`) and the uncompressed form
`Q A Qᵀ` (`A = U Λ̂ Uᵀ`). -/
theorem pttkGlobal2_eq_uncompressed {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ)
    (U : Matrix (Fin k) (Fin k) ℝ) (lam : Fin k → ℝ)
    (keep : Fin k → Prop) [DecidablePred keep] :
    let Z := Q * U
    let A := U * threshDiag lam keep * Uᵀ
    Z * threshDiag lam keep * Zᵀ = Q * A * Qᵀ := by
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

private theorem frobNorm_sq_eq_trace_transpose_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm A ^ 2 = (Aᵀ * A).trace := by
  rw [frobNorm_sq_eq_sum_sq, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private theorem frobNorm_sq_orth_diag {m k : ℕ} {Z : Matrix (Fin m) (Fin k) ℝ}
    (hZ : Z.IsOrthonormalCols) (d : Fin k → ℝ) :
    frobNorm (Z * Matrix.diagonal d * Zᵀ) ^ 2 = ∑ i : Fin k, (d i) ^ 2 := by
  rw [frobNorm_sq_eq_trace_transpose_mul]
  have hZtZ : Zᵀ * Z = 1 := Matrix.isOrthonormalCols_iff.mp hZ
  have hprod : (Z * Matrix.diagonal d * Zᵀ)ᵀ * (Z * Matrix.diagonal d * Zᵀ) =
      Z * (Matrix.diagonal d * Matrix.diagonal d) * Zᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Zᵀ Z, hZtZ, Matrix.one_mul]
  rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hZtZ, Matrix.one_mul,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact squared Frobenius truncation error of PTTK-Global-1 (zeroing negative eigenvalues) and
PTTK-Global-2 (zeroing negative and discarded eigenvalues). -/
theorem pttkGlobal_frobNorm_truncation_error {m s t k : ℕ}
    {S : Matrix (Fin m) (Fin s) ℝ} {H : Matrix (Fin s) (Fin t) ℝ}
    {T : Matrix (Fin m) (Fin t) ℝ} {Q : Matrix (Fin m) (Fin k) ℝ}
    {R : Matrix (Fin k) (Fin s ⊕ Fin t) ℝ} {U : Matrix (Fin k) (Fin k) ℝ}
    {lam : Fin k → ℝ} (keep : Fin k → Prop) [DecidablePred keep]
    (hQ : Q.IsOrthonormalCols) (hU : U.IsOrthonormalCols)
    (hQR : concatFactorCols S T = Q * R)
    (hEig : R * symmCoreBlock H * Rᵀ = U * Matrix.diagonal lam * Uᵀ) :
    frobNorm (symmPart (S * H * Tᵀ) - Q * (U * posPartDiag lam * Uᵀ) * Qᵀ) ^ 2 =
        ∑ i : Fin k, (min (lam i) 0) ^ 2 ∧
      frobNorm (symmPart (S * H * Tᵀ) - (Q * U) * threshDiag lam keep * (Q * U)ᵀ) ^ 2 =
        ∑ i : Fin k, (lam i - (if keep i then max (lam i) 0 else 0)) ^ 2 := by
  have hId := pttkGlobal_qr_eig_identity hQR hEig
  have hQU : (Q * U).IsOrthonormalCols := hQ.mul hU
  constructor
  · have hdiff : symmPart (S * H * Tᵀ) - Q * (U * posPartDiag lam * Uᵀ) * Qᵀ =
        (Q * U) * Matrix.diagonal (fun i ↦ min (lam i) 0) * (Q * U)ᵀ := by
      rw [hId]
      have h1 : Q * (U * posPartDiag lam * Uᵀ) * Qᵀ =
          (Q * U) * posPartDiag lam * (Q * U)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      have hmin : (fun i ↦ lam i - max (lam i) 0) = fun i ↦ min (lam i) 0 := by
        funext i; rcases le_total (lam i) 0 with h | h <;> simp [h]
      rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, posPartDiag_def, ← hmin, ← Matrix.diagonal_sub]
    rw [hdiff, frobNorm_sq_orth_diag hQU]
  · have hdiff : symmPart (S * H * Tᵀ) - (Q * U) * threshDiag lam keep * (Q * U)ᵀ =
        (Q * U) * Matrix.diagonal (fun i ↦ lam i - (if keep i then max (lam i) 0 else 0)) *
          (Q * U)ᵀ := by
      rw [hId, ← Matrix.sub_mul, ← Matrix.mul_sub, threshDiag_def, ← Matrix.diagonal_sub]
    rw [hdiff, frobNorm_sq_orth_diag hQU]

end PTTKGlobal

/-! ### 3. Matrix Cross and TT-Cross Exact Interpolation -/

section TTCross

/-- Exact matrix skeleton decomposition: if `A = B * C` has rank at most `r` and the `r × r`
intersection submatrix `A(I, J)` is invertible, then `A = A(:, J) A(I, J)⁻¹ A(I, :)`. -/
theorem matrix_skeleton_exact {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin m) (Fin r) ℝ} {C : Matrix (Fin r) (Fin n) ℝ}
    (hBC : A = B * C) (I : Fin r → Fin m) (J : Fin r → Fin n)
    (hIJ : IsUnit (A.submatrix I J)) :
    A = A.submatrix id J * (A.submatrix I J)⁻¹ * A.submatrix I id := by
  have hdet : IsUnit (A.submatrix I J).det := (Matrix.isUnit_iff_isUnit_det _).mp hIJ
  have hcur := Matrix.curApprox_eq_of_factor hBC I J hdet
  rw [Matrix.curApprox_def, Matrix.curCore_def] at hcur
  exact hcur.symm

/-- Ordered left and right multi-index sets `(I^{≤ k}, I^{> k})` of sizes `r_k` for `0 ≤ k ≤ N`,
used in TT-cross approximation. -/
structure NestedIndexSets (N : ℕ) (n : Fin N → ℕ) (r : Fin (N + 1) → ℕ) where
  /-- Left multi-indices `I^{≤ k}_s` on modes `0, ..., k - 1`. -/
  left : (k : ℕ) → (hk : k ≤ N) → Fin (r ⟨k, Nat.lt_succ_of_le hk⟩) →
    ((p : Fin k) → Fin (n ⟨p.1, Nat.lt_of_lt_of_le p.2 hk⟩))
  /-- Right multi-indices `I^{> k}_t` on modes `k, ..., N - 1`. -/
  right : (k : ℕ) → (hk : k ≤ N) → Fin (r ⟨k, Nat.lt_succ_of_le hk⟩) →
    ((q : Fin (N - k)) → Fin (n ⟨k + q.1, by omega⟩))

/-- Nestedness condition on left and right index sets: every prefix of a left index in
`I^{≤ k+1}` belongs to `I^{≤ k}`, and every suffix of a right index in `I^{> k}` belongs to
`I^{> k+1}`. -/
def NestedIndexSets.IsNested {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ}
    (idx : NestedIndexSets N n r) : Prop :=
  (∀ (k : ℕ) (hk : k + 1 ≤ N) (s : Fin (r ⟨k + 1, Nat.lt_succ_of_le hk⟩)),
    ∃ s' : Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
      ∀ p : Fin k,
        idx.left (k + 1) hk s ⟨p.1, Nat.lt_succ_of_lt p.2⟩ =
          idx.left k (Nat.le_of_succ_le hk) s' p) ∧
  (∀ (k : ℕ) (hk : k + 1 ≤ N)
    (t : Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩)),
    ∃ t' : Fin (r ⟨k + 1, Nat.lt_succ_of_le hk⟩),
      ∀ q : Fin (N - (k + 1)),
        Fin.cast (congrArg n (Fin.ext (by dsimp; omega)))
          (idx.right k (Nat.le_of_succ_le hk) t ⟨q.1 + 1, by omega⟩) =
          idx.right (k + 1) hk t' q)

theorem NestedIndexSets.isNested_def {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ}
    (idx : NestedIndexSets N n r) :
    idx.IsNested ↔
      (∀ (k : ℕ) (hk : k + 1 ≤ N) (s : Fin (r ⟨k + 1, Nat.lt_succ_of_le hk⟩)),
        ∃ s' : Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
          ∀ p : Fin k,
            idx.left (k + 1) hk s ⟨p.1, Nat.lt_succ_of_lt p.2⟩ =
              idx.left k (Nat.le_of_succ_le hk) s' p) ∧
      (∀ (k : ℕ) (hk : k + 1 ≤ N)
        (t : Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩)),
        ∃ t' : Fin (r ⟨k + 1, Nat.lt_succ_of_le hk⟩),
          ∀ q : Fin (N - (k + 1)),
            Fin.cast (congrArg n (Fin.ext (by dsimp; omega)))
              (idx.right k (Nat.le_of_succ_le hk) t ⟨q.1 + 1, by omega⟩) =
              idx.right (k + 1) hk t' q) := Iff.rfl

/-- Combine a left prefix multi-index on modes `0 .. k - 1`, a single index on mode `k`, and a
right suffix multi-index on modes `k + 1 .. N - 1` into a full multi-index on `Fin N`. -/
def joinThreeIdx {N : ℕ} {n : Fin N → ℕ} (k : ℕ) (hk : k < N)
    (pre : (p : Fin k) → Fin (n ⟨p.1, Nat.lt_of_lt_of_le p.2 hk.le⟩))
    (mid : Fin (n ⟨k, hk⟩))
    (suf : (q : Fin (N - (k + 1))) → Fin (n ⟨k + 1 + q.1, by omega⟩))
    (p : Fin N) : Fin (n p) :=
  if h1 : p.1 < k then pre ⟨p.1, h1⟩
  else if h2 : p.1 = k then Fin.cast (congrArg n (Fin.ext h2.symm)) mid
  else Fin.cast (congrArg n (Fin.ext (by dsimp; omega))) (suf ⟨p.1 - (k + 1), by omega⟩)

theorem joinThreeIdx_def {N : ℕ} {n : Fin N → ℕ} (k : ℕ) (hk : k < N)
    (pre : (p : Fin k) → Fin (n ⟨p.1, Nat.lt_of_lt_of_le p.2 hk.le⟩))
    (mid : Fin (n ⟨k, hk⟩))
    (suf : (q : Fin (N - (k + 1))) → Fin (n ⟨k + 1 + q.1, by omega⟩))
    (p : Fin N) :
    joinThreeIdx k hk pre mid suf p =
      if h1 : p.1 < k then pre ⟨p.1, h1⟩
      else if h2 : p.1 = k then Fin.cast (congrArg n (Fin.ext h2.symm)) mid
      else Fin.cast (congrArg n (Fin.ext (by dsimp; omega)))
        (suf ⟨p.1 - (k + 1), by omega⟩) := by rfl

/-- Cross intersection matrix `X(I^{≤ k}, I^{> k}) ∈ R^{r_k × r_k}` extracted from the mode-`k`
unfolding of `X`. -/
def crossIntersectionMatrix {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ} {R : Type*}
    (idx : NestedIndexSets N n r) (X : ((p : Fin N) → Fin (n p)) → R)
    (k : ℕ) (hk : k ≤ N) :
    Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) R :=
  Matrix.of fun s t ↦ X (joinUnfoldIdx k hk (idx.left k hk s) (idx.right k hk t))

theorem crossIntersectionMatrix_def {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ} {R : Type*}
    (idx : NestedIndexSets N n r) (X : ((p : Fin N) → Fin (n p)) → R)
    (k : ℕ) (hk : k ≤ N) :
    crossIntersectionMatrix idx X k hk =
      Matrix.of fun s t ↦ X (joinUnfoldIdx k hk (idx.left k hk s) (idx.right k hk t)) := by rfl

@[simp] theorem crossIntersectionMatrix_apply {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ}
    {R : Type*} (idx : NestedIndexSets N n r) (X : ((p : Fin N) → Fin (n p)) → R)
    (k : ℕ) (hk : k ≤ N) (s t : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) :
    crossIntersectionMatrix idx X k hk s t =
      X (joinUnfoldIdx k hk (idx.left k hk s) (idx.right k hk t)) := by rfl

theorem crossIntersectionMatrix_eq_submatrix_unfolding {N : ℕ} {n : Fin N → ℕ}
    {r : Fin (N + 1) → ℕ} {R : Type*} (idx : NestedIndexSets N n r)
    (X : ((p : Fin N) → Fin (n p)) → R) (k : ℕ) (hk : k ≤ N) :
    crossIntersectionMatrix idx X k hk =
      (tensorUnfolding k hk X).submatrix (idx.left k hk) (idx.right k hk) := by
  ext s t; simp

/-- Mode-`k` TT-cross core slice `X(I^{≤ k}, i_k, I^{> k+1}) ∈ R^{r_k × r_{k+1}}` (in 0-based mode
indexing). -/
def ttCrossSlice {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ} {R : Type*}
    (idx : NestedIndexSets N n r) (X : ((p : Fin N) → Fin (n p)) → R)
    (k : ℕ) (hk : k < N) (ik : Fin (n ⟨k, hk⟩)) :
    Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk.le⟩)) (Fin (r ⟨k + 1, Nat.succ_lt_succ hk⟩)) R :=
  Matrix.of fun s t ↦
    X (joinThreeIdx k hk (idx.left k hk.le s) ik (idx.right (k + 1) hk t))

theorem ttCrossSlice_def {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ} {R : Type*}
    (idx : NestedIndexSets N n r) (X : ((p : Fin N) → Fin (n p)) → R)
    (k : ℕ) (hk : k < N) (ik : Fin (n ⟨k, hk⟩)) :
    ttCrossSlice idx X k hk ik = Matrix.of fun s t ↦
      X (joinThreeIdx k hk (idx.left k hk.le s) ik (idx.right (k + 1) hk t)) := by rfl

@[simp] theorem ttCrossSlice_apply {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ} {R : Type*}
    (idx : NestedIndexSets N n r) (X : ((p : Fin N) → Fin (n p)) → R)
    (k : ℕ) (hk : k < N) (ik : Fin (n ⟨k, hk⟩))
    (s : Fin (r ⟨k, Nat.lt_succ_of_le hk.le⟩)) (t : Fin (r ⟨k + 1, Nat.succ_lt_succ hk⟩)) :
    ttCrossSlice idx X k hk ik s t =
      X (joinThreeIdx k hk (idx.left k hk.le s) ik (idx.right (k + 1) hk t)) := by rfl

/-- Prefix matrix product `C_0(i_0) M_1⁻¹ C_1(i_1) ⋯ M_{k-1}⁻¹ C_{k-1}(i_{k-1})` of the TT-cross
interpolation chain through mode `k ≤ N`. -/
noncomputable def ttCrossPrefix {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ}
    (idx : NestedIndexSets N n r) (X : ((p : Fin N) → Fin (n p)) → ℝ)
    (i : (p : Fin N) → Fin (n p)) :
    (k : ℕ) → (hk : k ≤ N) →
      Matrix (Fin (r ⟨0, Nat.zero_lt_succ N⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) ℝ
  | 0, _ => 1
  | 1, hk => ttCrossSlice idx X 0 hk (i ⟨0, hk⟩)
  | k + 2, hk =>
    ttCrossPrefix idx X i (k + 1) (Nat.le_of_succ_le hk) *
      (crossIntersectionMatrix idx X (k + 1) (Nat.le_of_succ_le hk))⁻¹ *
      ttCrossSlice idx X (k + 1) hk (i ⟨k + 1, hk⟩)

theorem ttCrossPrefix_zero {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ}
    (idx : NestedIndexSets N n r) (X : ((p : Fin N) → Fin (n p)) → ℝ)
    (i : (p : Fin N) → Fin (n p)) :
    ttCrossPrefix idx X i 0 (Nat.zero_le N) = 1 := by rfl

theorem ttCrossPrefix_one {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ}
    (idx : NestedIndexSets N n r) (X : ((p : Fin N) → Fin (n p)) → ℝ)
    (i : (p : Fin N) → Fin (n p)) (h1 : 1 ≤ N) :
    ttCrossPrefix idx X i 1 h1 = ttCrossSlice idx X 0 h1 (i ⟨0, h1⟩) := by rfl

theorem ttCrossPrefix_succ_succ {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ}
    (idx : NestedIndexSets N n r) (X : ((p : Fin N) → Fin (n p)) → ℝ)
    (i : (p : Fin N) → Fin (n p)) (k : ℕ) (hk : k + 2 ≤ N) :
    ttCrossPrefix idx X i (k + 2) hk =
      ttCrossPrefix idx X i (k + 1) (Nat.le_of_succ_le hk) *
        (crossIntersectionMatrix idx X (k + 1) (Nat.le_of_succ_le hk))⁻¹ *
        ttCrossSlice idx X (k + 1) hk (i ⟨k + 1, hk⟩) := by rfl

/-- TT-cross interpolation formula evaluating the matrix-chain product
`C_0(i_0) M_1⁻¹ C_1(i_1) ⋯ M_{N-1}⁻¹ C_{N-1}(i_{N-1})` at its `(0, 0)` scalar entry.
Note: in matrix-chain order, each interior inverse `M_k⁻¹` contracts its row index with `C_{k-1}`'s
right bond and its column index with `C_k`'s left bond (`1 ≤ k < N`). -/
noncomputable def ttCrossInterp {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last N))]
    (idx : NestedIndexSets N n r) (X : ((p : Fin N) → Fin (n p)) → ℝ)
    (i : (p : Fin N) → Fin (n p)) : ℝ :=
  ttCrossPrefix idx X i N le_rfl ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last N))⟩

theorem ttCrossInterp_def {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last N))]
    (idx : NestedIndexSets N n r) (X : ((p : Fin N) → Fin (n p)) → ℝ)
    (i : (p : Fin N) → Fin (n p)) :
    ttCrossInterp idx X i =
      ttCrossPrefix idx X i N le_rfl ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last N))⟩ := by
  rfl

private theorem mul_inv_mul_eq_one_of_isUnit_mul {k : ℕ} {P Q : Matrix (Fin k) (Fin k) ℝ}
    (hPQ : IsUnit (P * Q)) : Q * (P * Q)⁻¹ * P = 1 := by
  have hdetPQ : IsUnit (P * Q).det := (Matrix.isUnit_iff_isUnit_det _).mp hPQ
  have hdetMul : IsUnit (P.det * Q.det) := by rwa [Matrix.det_mul] at hdetPQ
  have hPdet : IsUnit P.det := isUnit_of_mul_isUnit_left hdetMul
  have hQdet : IsUnit Q.det := isUnit_of_mul_isUnit_right hdetMul
  have hinv : (P * Q)⁻¹ = Q⁻¹ * P⁻¹ := by
    have hmul : (P * Q) * (Q⁻¹ * P⁻¹) = 1 := by
      calc (P * Q) * (Q⁻¹ * P⁻¹)
          = P * (Q * Q⁻¹) * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = P * 1 * P⁻¹ := by rw [Matrix.mul_nonsing_inv Q hQdet]
        _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv P hPdet]
    calc (P * Q)⁻¹ = (P * Q)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (P * Q)⁻¹ * ((P * Q) * (Q⁻¹ * P⁻¹)) := by rw [hmul]
      _ = ((P * Q)⁻¹ * (P * Q)) * (Q⁻¹ * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 * (Q⁻¹ * P⁻¹) := by rw [Matrix.nonsing_inv_mul (P * Q) hdetPQ]
      _ = Q⁻¹ * P⁻¹ := Matrix.one_mul _
  calc Q * (P * Q)⁻¹ * P = Q * (Q⁻¹ * P⁻¹) * P := by rw [hinv]
    _ = (Q * Q⁻¹) * (P⁻¹ * P) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv Q hQdet, Matrix.nonsing_inv_mul P hPdet, Matrix.one_mul]

private def ttLeftFactor {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ} [NeZero (r 0)]
    (T : TensorTrain.TTDecomposition N n r ℝ) (idx : NestedIndexSets N n r)
    (k : ℕ) (hk : k ≤ N) :
    Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) ℝ :=
  Matrix.of fun s α ↦
    T.prefixMat k hk (joinUnfoldIdx k hk (idx.left k hk s) (idx.right k hk s))
      ⟨0, NeZero.pos (r 0)⟩ α

private def ttRightFactor {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ}
    [NeZero (r (Fin.last N))]
    (T : TensorTrain.TTDecomposition N n r ℝ) (idx : NestedIndexSets N n r)
    (k : ℕ) (hk : k ≤ N) :
    Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) ℝ :=
  Matrix.of fun β t ↦
    T.suffixMat k hk (joinUnfoldIdx k hk (idx.left k hk t) (idx.right k hk t))
      β ⟨0, NeZero.pos (r (Fin.last N))⟩

private theorem ttLeftFactor_zero {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ}
    [NeZero (r 0)] (hr0 : r 0 = 1)
    (T : TensorTrain.TTDecomposition N n r ℝ) (idx : NestedIndexSets N n r) :
    ttLeftFactor T idx 0 (Nat.zero_le N) = 1 := by
  ext s α
  have hr0' : r ⟨0, Nat.zero_lt_succ N⟩ = 1 := hr0
  have hs : s = ⟨0, NeZero.pos (r 0)⟩ := by ext; have := s.2; dsimp; omega
  simp only [ttLeftFactor, Matrix.of_apply, T.prefixMat_zero]
  exact congrFun (congrArg (1 : Matrix _ _ ℝ) hs.symm) α

private theorem ttRightFactor_last {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ}
    [NeZero (r (Fin.last N))] (hrN : r (Fin.last N) = 1)
    (T : TensorTrain.TTDecomposition N n r ℝ) (idx : NestedIndexSets N n r) :
    ttRightFactor T idx N le_rfl = 1 := by
  ext β t
  have hrN' : r ⟨N, Nat.lt_succ_self N⟩ = 1 := hrN
  have ht : t = ⟨0, NeZero.pos (r (Fin.last N))⟩ := by ext; have := t.2; dsimp; omega
  simp only [ttRightFactor, Matrix.of_apply, T.suffixMat_last]
  exact congrArg ((1 : Matrix _ _ ℝ) β) ht.symm

private theorem crossIntersectionMatrix_eq_left_mul_right {N : ℕ} {n : Fin N → ℕ}
    {r : Fin (N + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last N))]
    (T : TensorTrain.TTDecomposition N n r ℝ) (idx : NestedIndexSets N n r)
    (k : ℕ) (hk : k ≤ N) :
    crossIntersectionMatrix idx T.eval k hk =
      ttLeftFactor T idx k hk * ttRightFactor T idx k hk := by
  ext s t
  rw [crossIntersectionMatrix_apply, T.eval_eq_prefixMat_mul_suffixMat k hk, Matrix.mul_apply,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hpre := T.prefixMat_eq_of_eq_lt k hk
    (i := joinUnfoldIdx k hk (idx.left k hk s) (idx.right k hk t))
    (j := joinUnfoldIdx k hk (idx.left k hk s) (idx.right k hk s))
    fun q hq ↦ by simp [joinUnfoldIdx_def, hq]
  have hsuf := T.suffixMat_eq_of_eq_ge k hk
    (i := joinUnfoldIdx k hk (idx.left k hk s) (idx.right k hk t))
    (j := joinUnfoldIdx k hk (idx.left k hk t) (idx.right k hk t))
    fun q hq ↦ by
      have hnot : ¬ q.1 < k := Nat.not_lt.mpr hq
      simp [joinUnfoldIdx_def, hnot]
  simp [ttLeftFactor, ttRightFactor, hpre, hsuf]

private theorem ttCrossSlice_eq_left_mul_slice_mul_right {N : ℕ} {n : Fin N → ℕ}
    {r : Fin (N + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last N))]
    (T : TensorTrain.TTDecomposition N n r ℝ) (idx : NestedIndexSets N n r)
    (k : ℕ) (hk : k < N) (ik : Fin (n ⟨k, hk⟩)) :
    ttCrossSlice idx T.eval k hk ik =
      ttLeftFactor T idx k hk.le * T.slice ⟨k, hk⟩ ik * ttRightFactor T idx (k + 1) hk := by
  ext s t
  let j3 := joinThreeIdx k hk (idx.left k hk.le s) ik (idx.right (k + 1) hk t)
  have hpre : T.prefixMat k hk.le j3 =
      T.prefixMat k hk.le (joinUnfoldIdx k hk.le (idx.left k hk.le s) (idx.right k hk.le s)) :=
    T.prefixMat_eq_of_eq_lt k hk.le fun q hq ↦ by simp [j3, joinThreeIdx_def, joinUnfoldIdx_def, hq]
  have hmid : j3 ⟨k, hk⟩ = ik := by
    simp [j3, joinThreeIdx_def]
  have hsuf : T.suffixMat (k + 1) hk j3 =
      T.suffixMat (k + 1) hk
        (joinUnfoldIdx (k + 1) hk (idx.left (k + 1) hk t) (idx.right (k + 1) hk t)) :=
    T.suffixMat_eq_of_eq_ge (k + 1) hk fun q hq ↦ by
      have h1 : ¬ q.1 < k := by omega
      have h2 : q.1 ≠ k := by omega
      have h3 : ¬ q.1 < k + 1 := by omega
      simp [j3, joinThreeIdx_def, joinUnfoldIdx_def, h1, h2, h3]
  rw [ttCrossSlice_apply]
  change T.eval j3 = _
  rw [T.eval_def, ← T.prefixMat_mul_slice_mul_suffixMat ⟨k, hk⟩ j3]
  simp only [hpre, hmid, hsuf, Matrix.mul_apply, ttLeftFactor, ttRightFactor, Matrix.of_apply]

private theorem ttCrossPrefix_eq_prefixMat_mul_right {N : ℕ} {n : Fin N → ℕ}
    {r : Fin (N + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last N))]
    (hr0 : r 0 = 1) (T : TensorTrain.TTDecomposition N n r ℝ) (idx : NestedIndexSets N n r)
    (hM : ∀ (k : ℕ) (_hk0 : 1 ≤ k) (hkN : k < N),
      IsUnit (crossIntersectionMatrix idx T.eval k hkN.le))
    (i : (p : Fin N) → Fin (n p)) :
    ∀ (k : ℕ) (_hk0 : 1 ≤ k) (hk : k ≤ N),
      ttCrossPrefix idx T.eval i k hk = T.prefixMat k hk i * ttRightFactor T idx k hk
  | 0, hk0, _ => absurd hk0 (by decide)
  | 1, _, hk => by
    rw [ttCrossPrefix_one, ttCrossSlice_eq_left_mul_slice_mul_right, ttLeftFactor_zero hr0,
      Matrix.one_mul, T.prefixMat_succ 0 hk, T.prefixMat_zero, Matrix.one_mul]
  | k + 2, _, hk => by
    have hk' : k + 1 ≤ N := Nat.le_of_succ_le hk
    have ih := ttCrossPrefix_eq_prefixMat_mul_right hr0 T idx hM i (k + 1)
      (Nat.succ_le_succ (Nat.zero_le k)) hk'
    rw [ttCrossPrefix_succ_succ, ih, ttCrossSlice_eq_left_mul_slice_mul_right,
      crossIntersectionMatrix_eq_left_mul_right]
    have hunit : IsUnit (ttLeftFactor T idx (k + 1) hk' * ttRightFactor T idx (k + 1) hk') := by
      rw [← crossIntersectionMatrix_eq_left_mul_right]
      exact hM (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hk
    have hcancel := mul_inv_mul_eq_one_of_isUnit_mul hunit
    calc T.prefixMat (k + 1) hk' i * ttRightFactor T idx (k + 1) hk' *
          (ttLeftFactor T idx (k + 1) hk' * ttRightFactor T idx (k + 1) hk')⁻¹ *
          (ttLeftFactor T idx (k + 1) hk' * T.slice ⟨k + 1, hk⟩ (i ⟨k + 1, hk⟩) *
            ttRightFactor T idx (k + 2) hk)
        = T.prefixMat (k + 1) hk' i *
            (ttRightFactor T idx (k + 1) hk' *
              (ttLeftFactor T idx (k + 1) hk' * ttRightFactor T idx (k + 1) hk')⁻¹ *
              ttLeftFactor T idx (k + 1) hk') *
            T.slice ⟨k + 1, hk⟩ (i ⟨k + 1, hk⟩) * ttRightFactor T idx (k + 2) hk := by
          simp only [Matrix.mul_assoc]
      _ = T.prefixMat (k + 1) hk' i * T.slice ⟨k + 1, hk⟩ (i ⟨k + 1, hk⟩) *
            ttRightFactor T idx (k + 2) hk := by
          rw [hcancel, Matrix.mul_one]
      _ = T.prefixMat (k + 2) hk i * ttRightFactor T idx (k + 2) hk := by
          rw [T.prefixMat_succ (k + 1) hk]

/-- Exactness of TT-cross interpolation: if `X = T.eval` for a tensor-train decomposition `T`
with boundary ranks `r_0 = r_N = 1` and every interior cross intersection matrix
`X(I^{≤ k}, I^{> k})` (`1 ≤ k < N`) is invertible, then the TT-cross interpolant reproduces `X`
identically. -/
theorem ttCrossInterp_eq_of_tt {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last N))]
    (hr0 : r 0 = 1) (hrN : r (Fin.last N) = 1)
    (T : TensorTrain.TTDecomposition N n r ℝ) (idx : NestedIndexSets N n r)
    {X : ((p : Fin N) → Fin (n p)) → ℝ} (hX : X = T.eval)
    (hM : ∀ (k : ℕ), 1 ≤ k → ∀ (hkN : k < N),
      IsUnit (crossIntersectionMatrix idx X k hkN.le)) :
    ttCrossInterp idx X = X := by
  subst hX
  funext i
  rw [ttCrossInterp_def, T.eval_def]
  cases N with
  | zero =>
    rw [ttCrossPrefix_zero, T.prefixMat_zero]
  | succ m =>
    have hpre := ttCrossPrefix_eq_prefixMat_mul_right hr0 T idx hM i (m + 1)
      (Nat.succ_le_succ (Nat.zero_le m)) le_rfl
    rw [hpre, ttRightFactor_last hrN, Matrix.mul_one]

end TTCross

end Papers.arxiv_2406_06344
