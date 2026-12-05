module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Hardeep Bassi, Karnamohit
   Ranka, Christine M. Isborn, "Incorporating memory into propagation of 1-electron reduced
   density matrices", arXiv:2403.15596, https://arxiv.org/abs/2403.15596, DOI:
   https://doi.org/10.1063/5.0223327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2403_15596.SlaterOrbitals

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Reduced Density Operators, the B Tensor, and Constant Trace of 1RDMs

Formalization of Section 4.1 (Definitions 4–6), Section 4.2 (Proposition 1 `\label{Bten}`),
Appendix A.1 (`\label{sect:proofBten}`), and Appendix B (Theorem 1 `\label{constanttrace}`) of
`mainREVISED.tex` (Harish S. Bhat, Hardeep Bassi, Karnamohit Ranka,
and Christine M. Isborn, *Incorporating Memory into Propagation of 1-Electron Reduced Density
Matrices*, `arXiv:2403.15596v2`), proved under standard Lean axioms.

## Main declarations

- `ciWavefn`, `fullDensityOp`, `fullDensityOp_ciWavefn`, `fullDensityOp_matrix_elem`
- `insertCoord₀`, `marginalKernel`, `pairDensity`, `reducedDensityOp`,
  `reducedDensityOp_ciWavefn_eq_sub1`
- `bTensor`, `rdmOfP`, `bMatrix`, `rdmMatrix`, `rdmMatrix_eq_rdmOfP`
- `marginalKernel_ciBasisFn`, `marginalKernel_slaterDet_self`,
  `marginalKernel_slaterDet_single_exc`, `marginalKernel_slaterDet_eq_zero`, `bTensor_eq_sum_slater`
- `bten_erratum_caseII_counterexample`, `bten_erratum_single_integral_counterexample`
- `sum_diag_bTensor_eq`, `rdmOfP_trace_eq`, `rdmMatrix_trace_eq`

## Source correspondence

- `\label{eqn:CIrep}`, `\label{def:fulldenop}`, `\label{eqn:fulldenop}`:
  `ciWavefn`, `fullDensityOp`, `fullDensityOp_ciWavefn`, `fullDensityOp_matrix_elem`.
- `\label{eqn:sub1}`, `\label{eqn:pairdensity}`, `\label{eqn:pairdenop}`:
  `insertCoord₀`, `insertCoord₀_def`, `insertCoord₀_succ_eq_piFinSuccAbove`,
  `marginalKernel`, `pairDensity`, `reducedDensityOp`,
  `reducedDensityOp_eq_sub1_of_integrable`, `reducedDensityOp_ciWavefn_eq_sub1`.
- `\label{redquan}`, `\label{eqn:rdmdef}`, `\label{eqn:Btendef}`:
  `bTensor`, `rdmOfP`, `bMatrix`, `rdmMatrix`, `rdmMatrix_eq_rdmOfP`,
  `rdmMatrix_eq_rdmOfP_ciBasisFn`.
- Proposition 1 (`\label{Bten}`, `\label{eqn:radred10}`, `\label{eqn:radred3}`,
  `\label{eqn:radred4}`): `marginalKernel_ciBasisFn`, `marginalKernel_slaterDet_self`,
  `marginalKernel_slaterDet_single_exc`, `marginalKernel_slaterDet_eq_zero`,
  `slaterMarginalCoeff`, `bTensor_eq_sum_slater`, `bTensor_basis_invariant`.
- Appendix B, Theorem 1 (`\label{constanttrace}`, `\label{eqn:Btrace}`, `\label{eqn:traceQ}`):
  `sum_diag_bTensor_eq`, `rdmOfP_trace_eq`, `rdmMatrix_trace_eq`.

## Formalization notes

1. In `arXiv:2403.15596v2`, Section 4.2, Proposition 1 (`\label{Bten}`, `\label{eqn:radred4}`,
   lines 512–516) asserts that whenever `q ≠ q'`, there exist `a ≠ a'` and `Z` such that the
   marginalized kernel equals `((-1)^Z / N) \phi_{\lceil a/2\rceil} \phi_{\lceil a'/2\rceil}^*`,
   omitting the zero case proved in Appendix A.1 (lines 917–918, 928) when `i(q)` and `i(q')`
   differ in two or more spin-orbitals or in one spin-orbital with opposite spin parity
   (`bten_erratum_caseII_counterexample`).
2. In `arXiv:2403.15596v2`, Section 4.1 (`\label{eqn:Btendef}`, line 488) and Appendix B
   (line 1045), `B_{k,\ell,b,c}` is written as a single spatial integral over `r` rather than
   the double spatial integral induced by `\label{eqn:pairdenop}`. On a two-point Hadamard
   orthonormal basis, the single-integral formula gives `1/2 ≠ 1`
   (`bten_erratum_single_integral_counterexample`).
-/

public section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2403_15596

private lemma integrable_double_sum {X ι₁ ι₂ : Type*} [MeasurableSpace X] {μ : Measure X}
    [Fintype ι₁] [Fintype ι₂] {g : ι₁ → ι₂ → X → ℂ} (hg : ∀ i j, Integrable (g i j) μ) :
    Integrable (fun x ↦ ∑ i, ∑ j, g i j x) μ :=
  integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hg i j

private lemma integral_double_sum {X ι₁ ι₂ : Type*} [MeasurableSpace X] {μ : Measure X}
    [Fintype ι₁] [Fintype ι₂] {g : ι₁ → ι₂ → X → ℂ} (hg : ∀ i j, Integrable (g i j) μ) :
    ∫ x, (∑ i, ∑ j, g i j x) ∂μ = ∑ i, ∑ j, ∫ x, g i j x ∂μ := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hg i j]
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hg i j

/-! ### 1. CI Wave Functions and Full Density Operator (`eqn:CIrep`, `def:fulldenop`) -/

section FullDensity

/-- Configuration interaction wave function `Ψ(X) = ∑ n, a n * Ψ_CI n X` (`eqn:CIrep`). -/
def ciWavefn {R S : Type*} {N N_C : ℕ} (Ψ_CI : Fin N_C → (Fin N → R × S) → ℂ)
    (a : Fin N_C → ℂ) (X : Fin N → R × S) : ℂ := ∑ n : Fin N_C, a n * Ψ_CI n X

theorem ciWavefn_def {R S : Type*} {N N_C : ℕ} (Ψ_CI : Fin N_C → (Fin N → R × S) → ℂ)
    (a : Fin N_C → ℂ) : ciWavefn Ψ_CI a = fun X ↦ ∑ n : Fin N_C, a n * Ψ_CI n X := by rfl

@[simp, grind =] theorem ciWavefn_apply {R S : Type*} {N N_C : ℕ}
    (Ψ_CI : Fin N_C → (Fin N → R × S) → ℂ) (a : Fin N_C → ℂ) (X : Fin N → R × S) :
    ciWavefn Ψ_CI a X = ∑ n : Fin N_C, a n * Ψ_CI n X := by rfl

private lemma memLp_two_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (s : Finset ι) {g : ι → X → ℂ} (hg : ∀ k ∈ s, MemLp (g k) 2 μ) :
    MemLp (fun x ↦ ∑ k ∈ s, g k x) 2 μ := by
  classical
  induction s using Finset.induction with
  | empty => simp [MemLp.zero']
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))

/-- Every CI linear combination of $L^2(\mu)$ basis wave functions belongs to $L^2(\mu)$. -/
theorem ciWavefn_memLp {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {N N_C : ℕ} {μ : Measure (Fin N → R × S)} {Ψ_CI : Fin N_C → (Fin N → R × S) → ℂ}
    (hΨ : ∀ n, MemLp (Ψ_CI n) 2 μ) (a : Fin N_C → ℂ) : MemLp (ciWavefn Ψ_CI a) 2 μ := by
  rw [ciWavefn_def]; exact memLp_two_sum Finset.univ fun n _ ↦ (hΨ n).const_mul (a n)

/-- $L^2$-norm squared of a CI wave function expanded in an $L^2$-orthonormal CI basis. -/
theorem ciWavefn_integral_self {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {N N_C : ℕ} {μ : Measure (Fin N → R × S)} {Ψ_CI : Fin N_C → (Fin N → R × S) → ℂ}
    (hΨ : IsOrthonormalL2 μ Ψ_CI) (a : Fin N_C → ℂ) :
    ∫ X, star (ciWavefn Ψ_CI a X) * ciWavefn Ψ_CI a X ∂μ = star a ⬝ᵥ a := by
  rw [show (fun X ↦ star (ciWavefn Ψ_CI a X) * ciWavefn Ψ_CI a X) = fun X ↦
      ∑ k : Fin N_C, ∑ l : Fin N_C, (star (a k) * a l) * (star (Ψ_CI k X) * Ψ_CI l X) by
    ext X; simp only [ciWavefn_apply, star_sum, star_mul', Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_double_sum fun k l ↦ (hΨ.integrable_conj_mul k l).const_mul _]
  simp_rw [integral_const_mul, hΨ.integral_star_mul]; simp [dotProduct]

/-- Full density operator `P(f)(x) = Ψ(x) ∫ star(Ψ(x')) * f(x') ∂μ` (`def:fulldenop`). -/
noncomputable def fullDensityOp {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Ψ f : X → ℂ) (x : X) : ℂ := Ψ x * ∫ x', star (Ψ x') * f x' ∂μ

theorem fullDensityOp_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (Ψ f : X → ℂ) :
    fullDensityOp μ Ψ f = fun x ↦ Ψ x * ∫ x', star (Ψ x') * f x' ∂μ := by rfl

@[simp, grind =] theorem fullDensityOp_apply {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Ψ f : X → ℂ) (x : X) :
    fullDensityOp μ Ψ f x = Ψ x * ∫ x', star (Ψ x') * f x' ∂μ := by rfl

/-- Expansion of `fullDensityOp` for a CI wave function in the CI outer-product operators
(`eqn:fulldenop`). -/
theorem fullDensityOp_ciWavefn {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {N N_C : ℕ} {μ : Measure (Fin N → R × S)} {Ψ_CI : Fin N_C → (Fin N → R × S) → ℂ}
    (hΨ : ∀ l, MemLp (Ψ_CI l) 2 μ) (a : Fin N_C → ℂ)
    {f : (Fin N → R × S) → ℂ} (hf : MemLp f 2 μ) (X : Fin N → R × S) :
    fullDensityOp μ (ciWavefn Ψ_CI a) f X =
      ∑ k : Fin N_C, ∑ l : Fin N_C,
        (a k * star (a l)) * (Ψ_CI k X * ∫ X', star (Ψ_CI l X') * f X' ∂μ) := by
  rw [fullDensityOp_apply, show (fun X' ↦ star (ciWavefn Ψ_CI a X') * f X') = fun X' ↦
      ∑ l : Fin N_C, star (a l) * (star (Ψ_CI l X') * f X') by
    ext X'; simp only [ciWavefn_apply, star_sum, star_mul', Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum Finset.univ fun l _ ↦ (memLp_two_integrable_star_mul (hΨ l) hf).const_mul _]
  simp_rw [integral_const_mul, ciWavefn_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Matrix elements of `fullDensityOp` in an $L^2$-orthonormal CI basis recover the full density
matrix entries `P_{k,l} = a_k * star(a_l)` (`def:fulldenop`, `eqn:fulltdciden`). -/
theorem fullDensityOp_matrix_elem {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {N N_C : ℕ} {μ : Measure (Fin N → R × S)} {Ψ_CI : Fin N_C → (Fin N → R × S) → ℂ}
    (hΨ : IsOrthonormalL2 μ Ψ_CI) (a : Fin N_C → ℂ) (k l : Fin N_C) :
    ∫ X, star (Ψ_CI k X) * fullDensityOp μ (ciWavefn Ψ_CI a) (Ψ_CI l) X ∂μ =
      a k * star (a l) := by
  have hinner : ∫ X', star (ciWavefn Ψ_CI a X') * Ψ_CI l X' ∂μ = star (a l) := by
    rw [show (fun X' ↦ star (ciWavefn Ψ_CI a X') * Ψ_CI l X') = fun X' ↦
        ∑ m, star (a m) * (star (Ψ_CI m X') * Ψ_CI l X') by
      ext X'; simp only [ciWavefn_apply, star_sum, star_mul', Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_finsetSum Finset.univ fun m _ ↦ (hΨ.integrable_conj_mul m l).const_mul _]
    simp_rw [integral_const_mul, hΨ.integral_star_mul]; simp
  have houter : ∫ X, star (Ψ_CI k X) * ciWavefn Ψ_CI a X ∂μ = a k := by
    rw [show (fun X ↦ star (Ψ_CI k X) * ciWavefn Ψ_CI a X) = fun X ↦
        ∑ m, a m * (star (Ψ_CI k X) * Ψ_CI m X) by
      ext X; simp only [ciWavefn_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_finsetSum Finset.univ fun m _ ↦ (hΨ.integrable_conj_mul k m).const_mul _]
    simp_rw [integral_const_mul, hΨ.integral_star_mul]; simp
  simp_rw [fullDensityOp_apply, hinner, ← mul_assoc]; rw [integral_mul_const, houter]

end FullDensity

/-! ### 2. Marginalization, Pair Density, Reduced Density Operator, and B Tensor -/

section Marginalization

/-- Insert electron `0`'s coordinates `(r, σ₁)` ahead of the remaining `N - 1` coordinates `X'`. -/
def insertCoord₀ {R S : Type*} {N : ℕ} [NeZero N] (r : R) (σ₁ : S)
    (X' : Fin (N - 1) → R × S) : Fin N → R × S :=
  fun j ↦ if _ : j.val = 0 then (r, σ₁) else X' ⟨j.val - 1, by have := NeZero.pos N; omega⟩

theorem insertCoord₀_def {R S : Type*} {N : ℕ} [NeZero N] (r : R) (σ₁ : S)
    (X' : Fin (N - 1) → R × S) : insertCoord₀ r σ₁ X' =
      fun j ↦ if _ : j.val = 0 then (r, σ₁) else
        X' ⟨j.val - 1, by have := NeZero.pos N; omega⟩ := by rfl

@[simp, grind =] theorem insertCoord₀_zero {R S : Type*} {N : ℕ} [NeZero N]
    (r : R) (σ₁ : S) (X' : Fin (N - 1) → R × S) :
    insertCoord₀ r σ₁ X' 0 = (r, σ₁) := by simp [insertCoord₀]

@[simp, grind =] theorem insertCoord₀_succ {R S : Type*} {M : ℕ}
    (r : R) (σ₁ : S) (X' : Fin M → R × S) :
    insertCoord₀ (N := M + 1) r σ₁ X' = Fin.cons (r, σ₁) X' := by
  ext j <;> rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨e, rfl⟩ <;> simp [insertCoord₀]

theorem insertCoord₀_succ_eq_piFinSuccAbove {R S : Type*} [MeasurableSpace R]
    [MeasurableSpace S] {M : ℕ} (r : R) (σ₁ : S) (X' : Fin M → R × S) :
    insertCoord₀ (N := M + 1) r σ₁ X' =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ R × S) 0).symm
        ((r, σ₁), X') := by
  rw [insertCoord₀_succ, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]

/-- Splitting the `elecProdMeasure` integral at `N = M + 1` into `(r, σ₁, X')` coordinates via
`insertCoord₀` and `MeasurableEquiv.piFinSuccAbove`. -/
theorem integral_elecProdMeasure_succ {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS] {M : ℕ}
    {F : (Fin (M + 1) → R × S) → ℂ} (hF : Integrable F (elecProdMeasure μR μS (M + 1))) :
    ∫ X, F X ∂elecProdMeasure μR μS (M + 1) =
      ∫ r, ∫ σ₁, ∫ X', F (insertCoord₀ r σ₁ X') ∂elecProdMeasure μR μS M ∂μS ∂μR := by
  have : SigmaFinite (elecProdMeasure μR μS M) := sigmaFinite_elecProdMeasure μR μS M
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ R × S) 0
  have he : MeasurePreserving e (elecProdMeasure μR μS (M + 1))
      ((μR.prod μS).prod (elecProdMeasure μR μS M)) := by
    rw [elecProdMeasure_def, elecProdMeasure_def]
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ μR.prod μS) 0
  have hcomp : Integrable (fun z ↦ F (e.symm z)) ((μR.prod μS).prod (elecProdMeasure μR μS M)) :=
    (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
  rw [← he.symm.integral_comp' F, integral_prod _ hcomp, integral_prod _ hcomp.integral_prod_left]
  dsimp only [e]; simp_rw [← insertCoord₀_succ_eq_piFinSuccAbove]

/-- Spin- and `(N - 1)`-electron marginalized spatial kernel. -/
noncomputable def marginalKernel {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    (μR : Measure R) (μS : Measure S) {N : ℕ} [NeZero N]
    (F G : (Fin N → R × S) → ℂ) (r r' : R) : ℂ :=
  ∫ σ₁, ∫ X', F (insertCoord₀ r σ₁ X') * star (G (insertCoord₀ r' σ₁ X'))
    ∂elecProdMeasure μR μS (N - 1) ∂μS

theorem marginalKernel_def {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    (μR : Measure R) (μS : Measure S) {N : ℕ} [NeZero N] (F G : (Fin N → R × S) → ℂ) :
    marginalKernel μR μS F G = fun r r' ↦
      ∫ σ₁, ∫ X', F (insertCoord₀ r σ₁ X') * star (G (insertCoord₀ r' σ₁ X'))
        ∂elecProdMeasure μR μS (N - 1) ∂μS := by rfl

@[simp, grind =] theorem marginalKernel_apply {R S : Type*} [MeasurableSpace R]
    [MeasurableSpace S] (μR : Measure R) (μS : Measure S) {N : ℕ} [NeZero N]
    (F G : (Fin N → R × S) → ℂ) (r r' : R) : marginalKernel μR μS F G r r' =
      ∫ σ₁, ∫ X', F (insertCoord₀ r σ₁ X') * star (G (insertCoord₀ r' σ₁ X'))
        ∂elecProdMeasure μR μS (N - 1) ∂μS := by rfl

/-- Conjugating and swapping arguments swaps `F` and `G` in `marginalKernel`. -/
theorem marginalKernel_conj_swap {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    (μR : Measure R) (μS : Measure S) {N : ℕ} [NeZero N]
    (F G : (Fin N → R × S) → ℂ) (r r' : R) :
    star (marginalKernel μR μS F G r' r) = marginalKernel μR μS G F r r' := by
  rw [marginalKernel_apply, marginalKernel_apply, RCLike.star_def, ← integral_conj]
  refine integral_congr_ae <| Filter.Eventually.of_forall fun σ₁ ↦ ?_
  dsimp only; rw [← integral_conj]
  refine integral_congr_ae <| Filter.Eventually.of_forall fun X' ↦ ?_
  dsimp only; simp_rw [← RCLike.star_def, star_mul', star_star, mul_comm]

/-- Sesquilinear expansion of `marginalKernel` for a CI wave function under slice
integrability. -/
theorem marginalKernel_ciWavefn_of_integrable {R S : Type*} [MeasurableSpace R]
    [MeasurableSpace S] {μR : Measure R} {μS : Measure S} {N N_C : ℕ} [NeZero N]
    {Ψ_CI : Fin N_C → (Fin N → R × S) → ℂ} (a : Fin N_C → ℂ) (r r' : R)
    (hintX : ∀ k l σ₁, Integrable (fun X' ↦
      Ψ_CI k (insertCoord₀ r σ₁ X') * star (Ψ_CI l (insertCoord₀ r' σ₁ X')))
      (elecProdMeasure μR μS (N - 1)))
    (hintS : ∀ k l, Integrable (fun σ₁ ↦ ∫ X',
      Ψ_CI k (insertCoord₀ r σ₁ X') * star (Ψ_CI l (insertCoord₀ r' σ₁ X'))
      ∂elecProdMeasure μR μS (N - 1)) μS) :
    marginalKernel μR μS (ciWavefn Ψ_CI a) (ciWavefn Ψ_CI a) r r' =
      ∑ k : Fin N_C, ∑ l : Fin N_C,
        (a k * star (a l)) * marginalKernel μR μS (Ψ_CI k) (Ψ_CI l) r r' := by
  rw [marginalKernel_apply]; simp_rw [show ∀ σ₁ : S,
      (∫ X', ciWavefn Ψ_CI a (insertCoord₀ r σ₁ X') *
        star (ciWavefn Ψ_CI a (insertCoord₀ r' σ₁ X')) ∂elecProdMeasure μR μS (N - 1)) =
      ∑ k : Fin N_C, ∑ l : Fin N_C, (a k * star (a l)) *
        ∫ X', Ψ_CI k (insertCoord₀ r σ₁ X') *
          star (Ψ_CI l (insertCoord₀ r' σ₁ X')) ∂elecProdMeasure μR μS (N - 1) from fun σ₁ ↦ by
    rw [show (fun X' ↦ ciWavefn Ψ_CI a (insertCoord₀ r σ₁ X') *
          star (ciWavefn Ψ_CI a (insertCoord₀ r' σ₁ X'))) = fun X' ↦
        ∑ k, ∑ l, (a k * star (a l)) *
          (Ψ_CI k (insertCoord₀ r σ₁ X') * star (Ψ_CI l (insertCoord₀ r' σ₁ X'))) by
      ext X'; simp only [ciWavefn_apply, star_sum, star_mul', Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_double_sum fun k l ↦ (hintX k l σ₁).const_mul _]
    simp_rw [integral_const_mul]]
  rw [integral_double_sum fun k l ↦ (hintS k l).const_mul _]
  simp_rw [integral_const_mul, marginalKernel_apply]

/-- `1`-electron reduced pair density `ρ(r, r') = N * marginalKernel μR μS Ψ Ψ r r'`
(`eqn:pairdensity`). -/
noncomputable def pairDensity {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    (μR : Measure R) (μS : Measure S) {N : ℕ} [NeZero N]
    (Ψ : (Fin N → R × S) → ℂ) (r r' : R) : ℂ := (N : ℂ) * marginalKernel μR μS Ψ Ψ r r'

theorem pairDensity_def {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    (μR : Measure R) (μS : Measure S) {N : ℕ} [NeZero N] (Ψ : (Fin N → R × S) → ℂ) :
    pairDensity μR μS Ψ = fun r r' ↦ (N : ℂ) * marginalKernel μR μS Ψ Ψ r r' := by rfl

@[simp, grind =] theorem pairDensity_apply {R S : Type*} [MeasurableSpace R]
    [MeasurableSpace S] (μR : Measure R) (μS : Measure S) {N : ℕ} [NeZero N]
    (Ψ : (Fin N → R × S) → ℂ) (r r' : R) :
    pairDensity μR μS Ψ r r' = (N : ℂ) * marginalKernel μR μS Ψ Ψ r r' := by rfl

/-- `1`-electron reduced density operator `Q(f)(r) = ∫ r', pairDensity r r' * f r' ∂μR`
(`eqn:pairdenop`). -/
noncomputable def reducedDensityOp {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    (μR : Measure R) (μS : Measure S) {N : ℕ} [NeZero N]
    (Ψ : (Fin N → R × S) → ℂ) (f : R → ℂ) (r : R) : ℂ :=
  ∫ r', pairDensity μR μS Ψ r r' * f r' ∂μR

theorem reducedDensityOp_def {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    (μR : Measure R) (μS : Measure S) {N : ℕ} [NeZero N]
    (Ψ : (Fin N → R × S) → ℂ) (f : R → ℂ) :
    reducedDensityOp μR μS Ψ f = fun r ↦ ∫ r', pairDensity μR μS Ψ r r' * f r' ∂μR := by rfl

@[simp, grind =] theorem reducedDensityOp_apply {R S : Type*} [MeasurableSpace R]
    [MeasurableSpace S] (μR : Measure R) (μS : Measure S) {N : ℕ} [NeZero N]
    (Ψ : (Fin N → R × S) → ℂ) (f : R → ℂ) (r : R) :
    reducedDensityOp μR μS Ψ f r = ∫ r', pairDensity μR μS Ψ r r' * f r' ∂μR := by rfl

/-- Fubini equivalence between `reducedDensityOp` (`eqn:pairdenop`) and the iterated
marginalization integral (`eqn:sub1`) under joint integrability on
`μR × (μS × elecProdMeasure μR μS (N - 1))`. -/
theorem reducedDensityOp_eq_sub1_of_integrable {R S : Type*} [MeasurableSpace R]
    [MeasurableSpace S] {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N : ℕ} [NeZero N] {Ψ : (Fin N → R × S) → ℂ} {f : R → ℂ} (r : R)
    (hint : Integrable (fun z : R × S × (Fin (N - 1) → R × S) ↦
      Ψ (insertCoord₀ r z.2.1 z.2.2) * star (Ψ (insertCoord₀ z.1 z.2.1 z.2.2)) * f z.1)
      (μR.prod (μS.prod (elecProdMeasure μR μS (N - 1))))) :
    reducedDensityOp μR μS Ψ f r =
      (N : ℂ) * ∫ σ₁, ∫ X', Ψ (insertCoord₀ r σ₁ X') *
        (∫ r', star (Ψ (insertCoord₀ r' σ₁ X')) * f r' ∂μR)
        ∂elecProdMeasure μR μS (N - 1) ∂μS := by
  have : SigmaFinite (elecProdMeasure μR μS (N - 1)) := sigmaFinite_elecProdMeasure μR μS (N - 1)
  let G : R × S × (Fin (N - 1) → R × S) → ℂ := fun z ↦
    Ψ (insertCoord₀ r z.2.1 z.2.2) * star (Ψ (insertCoord₀ z.1 z.2.1 z.2.2)) * f z.1
  have hlhs : (∫ r', marginalKernel μR μS Ψ Ψ r r' * f r' ∂μR) =
      ∫ z, G z ∂(μR.prod (μS.prod (elecProdMeasure μR μS (N - 1)))) := by
    rw [integral_prod G hint]; refine integral_congr_ae ?_
    filter_upwards [((integrable_prod_iff hint.aestronglyMeasurable).mp hint).1] with r' hr'
    rw [integral_prod (fun p ↦ G (r', p)) hr', marginalKernel_apply, ← integral_mul_const]
    exact integral_congr_ae <| Filter.Eventually.of_forall fun σ₁ ↦ (integral_mul_const _ _).symm
  have hrhs : (∫ z, G z ∂(μR.prod (μS.prod (elecProdMeasure μR μS (N - 1))))) =
      ∫ σ₁, ∫ X', Ψ (insertCoord₀ r σ₁ X') * (∫ r', star (Ψ (insertCoord₀ r' σ₁ X')) * f r' ∂μR)
        ∂elecProdMeasure μR μS (N - 1) ∂μS := by
    rw [integral_prod_symm G hint, integral_prod _ hint.integral_prod_right]
    refine integral_congr_ae <| Filter.Eventually.of_forall fun σ₁ ↦
      integral_congr_ae <| Filter.Eventually.of_forall fun X' ↦ ?_
    simp only [mul_assoc]; exact integral_const_mul _ _
  rw [reducedDensityOp_apply]; simp_rw [pairDensity_apply, mul_assoc]
  rw [integral_const_mul, hlhs, hrhs]

/-- `B` tensor `B_{k,l,b,c}` (`eqn:Btendef`). -/
noncomputable def bTensor {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    (μR : Measure R) (μS : Measure S) {N K N_C : ℕ} [NeZero N]
    (Ψ_CI : Fin N_C → (Fin N → R × S) → ℂ) (φ : Fin K → R → ℂ)
    (k l : Fin N_C) (b c : Fin K) : ℂ :=
  (N : ℂ) * ∫ r, star (φ b r) *
    (∫ r', marginalKernel μR μS (Ψ_CI k) (Ψ_CI l) r r' * φ c r' ∂μR) ∂μR

theorem bTensor_def {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    (μR : Measure R) (μS : Measure S) {N K N_C : ℕ} [NeZero N]
    (Ψ_CI : Fin N_C → (Fin N → R × S) → ℂ) (φ : Fin K → R → ℂ) :
    bTensor μR μS Ψ_CI φ = fun k l b c ↦ (N : ℂ) * ∫ r, star (φ b r) *
      (∫ r', marginalKernel μR μS (Ψ_CI k) (Ψ_CI l) r r' * φ c r' ∂μR) ∂μR := by rfl

@[simp, grind =] theorem bTensor_apply {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    (μR : Measure R) (μS : Measure S) {N K N_C : ℕ} [NeZero N]
    (Ψ_CI : Fin N_C → (Fin N → R × S) → ℂ) (φ : Fin K → R → ℂ) (k l : Fin N_C) (b c : Fin K) :
    bTensor μR μS Ψ_CI φ k l b c = (N : ℂ) * ∫ r, star (φ b r) *
      (∫ r', marginalKernel μR μS (Ψ_CI k) (Ψ_CI l) r r' * φ c r' ∂μR) ∂μR := by rfl

/-- `1`-electron reduced density matrix `Q_{b,c} = ∑ k l, P_{k,l} * B_{k,l,b,c}` (`eqn:rdmdef`). -/
def rdmOfP {K N_C : ℕ} (B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ)
    (P : Matrix (Fin N_C) (Fin N_C) ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun b c ↦ ∑ k : Fin N_C, ∑ l : Fin N_C, P k l * B k l b c

theorem rdmOfP_def {K N_C : ℕ} (B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ)
    (P : Matrix (Fin N_C) (Fin N_C) ℂ) :
    rdmOfP B P = Matrix.of fun b c ↦ ∑ k : Fin N_C, ∑ l : Fin N_C, P k l * B k l b c := by rfl

@[simp, grind =] theorem rdmOfP_apply {K N_C : ℕ} (B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ)
    (P : Matrix (Fin N_C) (Fin N_C) ℂ) (b c : Fin K) :
    rdmOfP B P b c = ∑ k : Fin N_C, ∑ l : Fin N_C, P k l * B k l b c := by rfl

/-- Column-major matricization `bMatrix B` (`\widetilde{B}` in `eqn:matvec`). -/
def bMatrix {K N_C : ℕ} (B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ) :
    Matrix (Fin K × Fin K) (Fin N_C × Fin N_C) ℂ :=
  Matrix.of fun cb lk ↦ B lk.2 lk.1 cb.2 cb.1

theorem bMatrix_def {K N_C : ℕ} (B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ) :
    bMatrix B = Matrix.of fun cb lk ↦ B lk.2 lk.1 cb.2 cb.1 := by rfl

@[simp, grind =] theorem bMatrix_apply {K N_C : ℕ}
    (B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ) (cb : Fin K × Fin K) (lk : Fin N_C × Fin N_C) :
    bMatrix B cb lk = B lk.2 lk.1 cb.2 cb.1 := by rfl

/-- Multiplication of `bMatrix B` against vectorized `P` yields vectorized `rdmOfP B P`. -/
theorem bMatrix_mulVec_entry {K N_C : ℕ} (B : Fin N_C → Fin N_C → Fin K → Fin K → ℂ)
    (P : Matrix (Fin N_C) (Fin N_C) ℂ) (c b : Fin K) :
    (bMatrix B *ᵥ (fun lk : Fin N_C × Fin N_C ↦ P lk.2 lk.1)) (c, b) = rdmOfP B P b c := by
  simp only [Matrix.mulVec, dotProduct, bMatrix_apply, rdmOfP_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `1`-electron reduced density matrix `Q_{b,c} = ⟨φ_b, Q(φ_c)⟩` (`eqn:rdmdef`). -/
noncomputable def rdmMatrix {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    (μR : Measure R) (μS : Measure S) {N K : ℕ} [NeZero N]
    (Ψ : (Fin N → R × S) → ℂ) (φ : Fin K → R → ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun b c ↦ ∫ r, star (φ b r) * reducedDensityOp μR μS Ψ (φ c) r ∂μR

theorem rdmMatrix_def {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    (μR : Measure R) (μS : Measure S) {N K : ℕ} [NeZero N]
    (Ψ : (Fin N → R × S) → ℂ) (φ : Fin K → R → ℂ) : rdmMatrix μR μS Ψ φ =
      Matrix.of fun b c ↦ ∫ r, star (φ b r) * reducedDensityOp μR μS Ψ (φ c) r ∂μR := by rfl

@[simp, grind =] theorem rdmMatrix_apply {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    (μR : Measure R) (μS : Measure S) {N K : ℕ} [NeZero N]
    (Ψ : (Fin N → R × S) → ℂ) (φ : Fin K → R → ℂ) (b c : Fin K) :
    rdmMatrix μR μS Ψ φ b c = ∫ r, star (φ b r) * reducedDensityOp μR μS Ψ (φ c) r ∂μR := by rfl

/-- Expansion `rdmMatrix μR μS (ciWavefn Ψ_CI a) φ = rdmOfP (bTensor μR μS Ψ_CI φ) (a * aᴴ)`
(`eqn:rdmdef`) under slice and spatial integrability of the basis kernels. -/
theorem rdmMatrix_eq_rdmOfP {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} {N K N_C : ℕ} [NeZero N]
    {Ψ_CI : Fin N_C → (Fin N → R × S) → ℂ} {φ : Fin K → R → ℂ} (a : Fin N_C → ℂ)
    (hintX : ∀ k l r r' σ₁, Integrable (fun X' ↦
      Ψ_CI k (insertCoord₀ r σ₁ X') * star (Ψ_CI l (insertCoord₀ r' σ₁ X')))
      (elecProdMeasure μR μS (N - 1)))
    (hintS : ∀ k l r r', Integrable (fun σ₁ ↦ ∫ X',
      Ψ_CI k (insertCoord₀ r σ₁ X') * star (Ψ_CI l (insertCoord₀ r' σ₁ X'))
      ∂elecProdMeasure μR μS (N - 1)) μS)
    (hintR' : ∀ k l c r, Integrable (fun r' ↦
      marginalKernel μR μS (Ψ_CI k) (Ψ_CI l) r r' * φ c r') μR)
    (hintR : ∀ k l b c, Integrable (fun r ↦ star (φ b r) *
      ∫ r', marginalKernel μR μS (Ψ_CI k) (Ψ_CI l) r r' * φ c r' ∂μR) μR) :
    rdmMatrix μR μS (ciWavefn Ψ_CI a) φ =
      rdmOfP (bTensor μR μS Ψ_CI φ) (Matrix.vecMulVec a (star a)) := by
  ext b c; rw [rdmMatrix_apply, rdmOfP_apply]
  have hQ : ∀ r : R, reducedDensityOp μR μS (ciWavefn Ψ_CI a) (φ c) r =
      ∑ k : Fin N_C, ∑ l : Fin N_C, ((N : ℂ) * (a k * star (a l))) *
        ∫ r', marginalKernel μR μS (Ψ_CI k) (Ψ_CI l) r r' * φ c r' ∂μR := fun r ↦ by
    rw [reducedDensityOp_apply, show (fun r' ↦ pairDensity μR μS (ciWavefn Ψ_CI a) r r' * φ c r') =
        fun r' ↦ ∑ k, ∑ l, ((N : ℂ) * (a k * star (a l))) *
          (marginalKernel μR μS (Ψ_CI k) (Ψ_CI l) r r' * φ c r') by
      ext r'; rw [pairDensity_apply, marginalKernel_ciWavefn_of_integrable a r r'
        (fun k l σ₁ ↦ hintX k l r r' σ₁) (fun k l ↦ hintS k l r r'), Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_double_sum fun k l ↦ (hintR' k l c r).const_mul _]
    simp_rw [integral_const_mul]
  rw [show (fun r ↦ star (φ b r) * reducedDensityOp μR μS (ciWavefn Ψ_CI a) (φ c) r) =
      fun r ↦ ∑ k, ∑ l, ((N : ℂ) * (a k * star (a l))) *
        (star (φ b r) * ∫ r', marginalKernel μR μS (Ψ_CI k) (Ψ_CI l) r r' * φ c r' ∂μR) by
      ext r; rw [hQ r, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_double_sum fun k l ↦ (hintR k l b c).const_mul _]
  simp_rw [integral_const_mul, bTensor_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end Marginalization

/-! ### 3. Evaluation of the Marginal Kernel and B Tensor (Proposition 1 `Bten`) -/

section EvaluateBTensor

private lemma inv_factorial_succ_mul_factorial (M : ℕ) :
    ((Nat.factorial (M + 1) : ℂ)⁻¹) * (Nat.factorial M : ℂ) = ((M + 1 : ℕ) : ℂ)⁻¹ := by
  have hM : (Nat.factorial M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_assoc, inv_mul_cancel₀ hM, mul_one]

private lemma perm_sign_conj_mul {N : ℕ} (σ₀ τ₀ σ : Equiv.Perm (Fin N)) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign (τ₀ * σ₀⁻¹ * σ) : ℤ) : ℂ) =
      ((Equiv.Perm.sign σ₀ * Equiv.Perm.sign τ₀ : ℤ) : ℂ) := by
  have hsq : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Units.val_mul,
    Units.val_mul, Int.cast_mul, Int.cast_mul, Int.cast_mul]
  rw [show ((Equiv.Perm.sign σ : ℤ) : ℂ) * (((Equiv.Perm.sign τ₀ : ℤ) : ℂ) *
      ((Equiv.Perm.sign σ₀ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) =
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
        (((Equiv.Perm.sign σ₀ : ℤ) : ℂ) * ((Equiv.Perm.sign τ₀ : ℤ) : ℂ)) by ring, hsq, one_mul]

private lemma card_perm_eval_zero_eq (M : ℕ) (k : Fin (M + 1)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (M + 1)) ↦ σ 0 = k).card = Nat.factorial M := by
  have hcard : ∀ j : Fin (M + 1),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (M + 1)) ↦ σ 0 = j).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (M + 1)) ↦ σ 0 = 0).card := fun j ↦
    Finset.card_bij (fun σ _ ↦ Equiv.swap 0 j * σ)
      (fun σ hσ ↦ by simp_all [Equiv.Perm.mul_apply]) (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun τ hτ ↦ ⟨Equiv.swap 0 j * τ, by simp_all [Equiv.Perm.mul_apply], by simp [← mul_assoc]⟩)
  have hsum := Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
    (f := fun σ : Equiv.Perm (Fin (M + 1)) ↦ σ 0) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _
  simp_rw [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    smul_eq_mul, Nat.factorial_succ] at hsum
  exact (hcard k).trans (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos M) hsum.symm)

private lemma sum_perm_eval_zero {M : ℕ} (f : Fin (M + 1) → ℂ) :
    ∑ σ : Equiv.Perm (Fin (M + 1)), f (σ 0) = (Nat.factorial M : ℂ) * ∑ k : Fin (M + 1), f k := by
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : Equiv.Perm (Fin (M + 1)) ↦ σ 0)
    (fun σ ↦ f (σ 0)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2],
    Finset.sum_const, card_perm_eval_zero_eq, nsmul_eq_mul]

private lemma perm_eq_of_succ_eq {M : ℕ} {σ τ : Equiv.Perm (Fin (M + 1))}
    (h : ∀ e : Fin M, σ e.succ = τ e.succ) : σ = τ := by
  have h0 : σ 0 = τ 0 := by
    by_contra hne; obtain ⟨j, hj⟩ := τ.surjective (σ 0)
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨e, rfl⟩
    · exact hne hj.symm
    · exact Fin.succ_ne_zero e (σ.injective ((h e).trans hj))
  exact Equiv.Perm.ext fun j ↦ by
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨e, rfl⟩ <;> [exact h0; exact h e]

private lemma slaterDet_cons_mul_star_eq_sum {R S : Type*} {M K : ℕ}
    (χ : Fin (2 * K) → (R × S) → ℂ) (i i' : Fin (M + 1) ↪ Fin (2 * K))
    (x₁ x₁' : R × S) (X' : Fin M → R × S) :
    slaterDet χ i (Fin.cons x₁ X') * star (slaterDet χ i' (Fin.cons x₁' X')) =
      ((Nat.factorial (M + 1) : ℂ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin (M + 1)), ∑ τ : Equiv.Perm (Fin (M + 1)),
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (χ (i (σ 0)) x₁ * star (χ (i' (τ 0)) x₁'))) *
            ∏ e : Fin M, (star (χ (i' (τ e.succ)) (X' e)) * χ (i (σ e.succ)) (X' e)) := by
  have hsq : ((Real.sqrt (Nat.factorial (M + 1) : ℝ) : ℂ)⁻¹) *
      star ((Real.sqrt (Nat.factorial (M + 1) : ℝ) : ℂ)⁻¹) =
      ((Nat.factorial (M + 1) : ℂ)⁻¹) := by
    rw [star_inv₀, show star (Real.sqrt (Nat.factorial (M + 1) : ℝ) : ℂ) =
        (Real.sqrt (Nat.factorial (M + 1) : ℝ) : ℂ) from Complex.ext (by simp) (by simp),
      ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  rw [slaterDet_eq_sum, slaterDet_eq_sum, star_mul', star_sum, mul_mul_mul_comm, hsq,
    Finset.sum_mul_sum]
  congr 1; refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [star_mul', show star ((Equiv.Perm.sign τ : ℤ) : ℂ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) from
      Complex.ext (by simp) (by simp),
    Fin.prod_univ_succ, Fin.prod_univ_succ, star_mul', star_prod]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (χ _ x₁), ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl fun _ _ ↦ mul_comm _ _]
  ring

private lemma spinOrbital_cons_mul_star_eq_sum {R S : Type*} {M K : ℕ} (φ : Fin K → R → ℂ)
    (α β : S → ℂ) (i i' : Fin (M + 1) ↪ Fin (2 * K)) (r r' : R) (σ₁ : S)
    (X' : Fin M → R × S) :
    slaterDet (spinOrbital φ α β) i (Fin.cons (r, σ₁) X') *
        star (slaterDet (spinOrbital φ α β) i' (Fin.cons (r', σ₁) X')) =
      ((Nat.factorial (M + 1) : ℂ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin (M + 1)), ∑ τ : Equiv.Perm (Fin (M + 1)),
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (φ (spinOrbitalSpatialIdx (i (σ 0))) r *
              star (φ (spinOrbitalSpatialIdx (i' (τ 0))) r')) *
            (star ((fun p : Fin 2 ↦ if p = 0 then α else β)
              (spinOrbitalSpinParity (i' (τ 0))) σ₁) *
              (fun p : Fin 2 ↦ if p = 0 then α else β)
                (spinOrbitalSpinParity (i (σ 0))) σ₁)) *
            ∏ e : Fin M, (star (spinOrbital φ α β (i' (τ e.succ)) (X' e)) *
              spinOrbital φ α β (i (σ e.succ)) (X' e)) := by
  have hsp : ∀ k (x : R × S), spinOrbital φ α β k x = φ (spinOrbitalSpatialIdx k) x.1 *
      (fun p : Fin 2 ↦ if p = 0 then α else β) (spinOrbitalSpinParity k) x.2 := fun k x ↦ by
    rw [spinOrbital_apply]; by_cases hp : spinOrbitalSpinParity k = 0 <;> simp [hp]
  rw [slaterDet_cons_mul_star_eq_sum]
  congr 1; refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [hsp (i (σ 0)), hsp (i' (τ 0)), star_mul']; dsimp only; ring

private lemma ciBasisFn_cons_mul_star_eq_sum {R S : Type*} {M K N_C : ℕ}
    (χ : Fin (2 * K) → (R × S) → ℂ) (ι : Fin N_C → (Fin (M + 1) ↪ Fin (2 * K)))
    (C : Matrix (Fin N_C) (Fin N_C) ℂ) (k l : Fin N_C) (x₁ x₁' : R × S) (X' : Fin M → R × S) :
    ciBasisFn χ ι C k (Fin.cons x₁ X') * star (ciBasisFn χ ι C l (Fin.cons x₁' X')) =
      ∑ q : Fin N_C, ∑ q' : Fin N_C, (C k q * star (C l q')) *
        (slaterDet χ (ι q) (Fin.cons x₁ X') * star (slaterDet χ (ι q') (Fin.cons x₁' X'))) := by
  simp only [ciBasisFn_apply, star_sum, star_mul']; rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def slaterKernelCoeff {M K : ℕ} (i i' : Fin (M + 1) ↪ Fin (2 * K))
    (σ τ : Equiv.Perm (Fin (M + 1))) : ℂ :=
  ((Nat.factorial (M + 1) : ℂ)⁻¹) *
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
    (if spinOrbitalSpinParity (i (σ 0)) = spinOrbitalSpinParity (i' (τ 0)) then (1 : ℂ) else 0) *
    ∏ e : Fin M, (if i (σ e.succ) = i' (τ e.succ) then (1 : ℂ) else 0)

section
variable {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
  {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]

private lemma slaterDet_cons_term_integrable {M K : ℕ} {χ : Fin (2 * K) → (R × S) → ℂ}
    (hχ : ∀ k, MemLp (χ k) 2 (μR.prod μS)) (i i' : Fin (M + 1) ↪ Fin (2 * K))
    (σ τ : Equiv.Perm (Fin (M + 1))) :
    Integrable (fun X' : Fin M → R × S ↦
      ∏ e : Fin M, (star (χ (i' (τ e.succ)) (X' e)) * χ (i (σ e.succ)) (X' e)))
      (elecProdMeasure μR μS M) := by
  rw [elecProdMeasure_def]
  exact Integrable.fintype_prod fun (e : Fin M) ↦
    memLp_two_integrable_star_mul (hχ (i' (τ e.succ))) (hχ (i (σ e.succ)))

private lemma slaterDet_cons_integrable {M K : ℕ} {χ : Fin (2 * K) → (R × S) → ℂ}
    (hχ : ∀ k, MemLp (χ k) 2 (μR.prod μS)) (i i' : Fin (M + 1) ↪ Fin (2 * K))
    (x₁ x₁' : R × S) :
    Integrable (fun X' : Fin M → R × S ↦
      slaterDet χ i (Fin.cons x₁ X') * star (slaterDet χ i' (Fin.cons x₁' X')))
      (elecProdMeasure μR μS M) := by
  simp_rw [slaterDet_cons_mul_star_eq_sum]
  exact Integrable.const_mul (integrable_double_sum fun σ τ ↦
    (slaterDet_cons_term_integrable hχ i i' σ τ).const_mul _) _

private lemma spinOrbital_cons_integral_X_eq_sum {M K : ℕ} {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : ∀ j, MemLp (φ j) 2 μR) (hα : MemLp α 2 μS) (hβ : MemLp β 2 μS)
    (i i' : Fin (M + 1) ↪ Fin (2 * K)) (r r' : R) (σ₁ : S) :
    ∫ X' : Fin M → R × S,
        slaterDet (spinOrbital φ α β) i (Fin.cons (r, σ₁) X') *
          star (slaterDet (spinOrbital φ α β) i' (Fin.cons (r', σ₁) X'))
        ∂elecProdMeasure μR μS M =
      ((Nat.factorial (M + 1) : ℂ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin (M + 1)), ∑ τ : Equiv.Perm (Fin (M + 1)),
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (φ (spinOrbitalSpatialIdx (i (σ 0))) r *
              star (φ (spinOrbitalSpatialIdx (i' (τ 0))) r')) *
            ∫ X' : Fin M → R × S, ∏ e : Fin M,
              (star (spinOrbital φ α β (i' (τ e.succ)) (X' e)) *
                spinOrbital φ α β (i (σ e.succ)) (X' e)) ∂elecProdMeasure μR μS M) *
            (star ((fun p : Fin 2 ↦ if p = 0 then α else β)
              (spinOrbitalSpinParity (i' (τ 0))) σ₁) *
              (fun p : Fin 2 ↦ if p = 0 then α else β)
                (spinOrbitalSpinParity (i (σ 0))) σ₁) := by
  simp_rw [spinOrbital_cons_mul_star_eq_sum]
  rw [integral_const_mul, integral_double_sum fun σ τ ↦
    (slaterDet_cons_term_integrable (spinOrbital_memLp hφ hα hβ) i i' σ τ).const_mul _]
  congr 1; refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [integral_const_mul]; ring

private lemma spinOrbital_cons_integrable_spin {M K : ℕ} {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : ∀ j, MemLp (φ j) 2 μR) (hα : MemLp α 2 μS) (hβ : MemLp β 2 μS)
    (i i' : Fin (M + 1) ↪ Fin (2 * K)) (r r' : R) :
    Integrable (fun σ₁ ↦ ∫ X' : Fin M → R × S,
      slaterDet (spinOrbital φ α β) i (Fin.cons (r, σ₁) X') *
        star (slaterDet (spinOrbital φ α β) i' (Fin.cons (r', σ₁) X'))
      ∂elecProdMeasure μR μS M) μS := by
  have h1 : ∀ a b : Fin (2 * K), Integrable (fun σ₁ : S ↦
      star ((fun p : Fin 2 ↦ if p = 0 then α else β) (spinOrbitalSpinParity a) σ₁) *
        (fun p : Fin 2 ↦ if p = 0 then α else β) (spinOrbitalSpinParity b) σ₁) μS := fun a b ↦ by
    by_cases ha : spinOrbitalSpinParity a = 0 <;> by_cases hb : spinOrbitalSpinParity b = 0 <;>
      simp only [ha, hb, ↓reduceIte]
    exacts [memLp_two_integrable_star_mul hα hα, memLp_two_integrable_star_mul hα hβ,
      memLp_two_integrable_star_mul hβ hα, memLp_two_integrable_star_mul hβ hβ]
  simp_rw [spinOrbital_cons_integral_X_eq_sum hφ hα hβ i i' r r']
  refine Integrable.const_mul (integrable_double_sum fun σ τ ↦ ?_) _
  exact (h1 (i' (τ 0)) (i (σ 0))).const_mul _

private lemma marginalKernel_slaterDet_eq_sum {M K : ℕ} {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    (i i' : Fin (M + 1) ↪ Fin (2 * K)) (r r' : R) :
    marginalKernel μR μS (slaterDet (spinOrbital φ α β) i)
        (slaterDet (spinOrbital φ α β) i') r r' =
      ∑ σ : Equiv.Perm (Fin (M + 1)), ∑ τ : Equiv.Perm (Fin (M + 1)),
        slaterKernelCoeff i i' σ τ *
          (φ (spinOrbitalSpatialIdx (i (σ 0))) r *
            star (φ (spinOrbitalSpatialIdx (i' (τ 0))) r')) := by
  have hS' : IsOrthonormalL2 μS (fun p : Fin 2 ↦ if p = 0 then α else β) :=
    (isSpinBasis_def _ _ _).mp hS
  have ⟨hα, hβ, _⟩ := (isSpinBasis_iff μS α β).mp hS
  have hχ := spinOrbital_isOrthonormalL2_of_isSpinBasis hφ hS
  have hprod : ∀ σ τ : Equiv.Perm (Fin (M + 1)),
      ∫ X' : Fin M → R × S, ∏ e : Fin M,
        (star (spinOrbital φ α β (i' (τ e.succ)) (X' e)) *
          spinOrbital φ α β (i (σ e.succ)) (X' e)) ∂elecProdMeasure μR μS M =
      ∏ e : Fin M, (if i (σ e.succ) = i' (τ e.succ) then (1 : ℂ) else 0) := fun σ τ ↦ by
    rw [elecProdMeasure_def, integral_fintype_prod_eq_prod
      (fun (e : Fin M) x ↦ star (spinOrbital φ α β (i' (τ e.succ)) x) *
        spinOrbital φ α β (i (σ e.succ)) x)]
    exact Finset.prod_congr rfl fun e _ ↦ by
      rw [hχ.integral_star_mul]; by_cases heq : i (σ e.succ) = i' (τ e.succ) <;> simp [heq, eq_comm]
  rw [marginalKernel_apply]; simp only [Nat.succ_sub_one, insertCoord₀_succ]
  simp_rw [spinOrbital_cons_integral_X_eq_sum hφ.memLp hα hβ i i' r r', hprod]
  rw [integral_const_mul, integral_double_sum fun σ τ ↦ (hS'.integrable_conj_mul _ _).const_mul _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_; rw [integral_const_mul, hS'.integral_star_mul]
  by_cases hp : spinOrbitalSpinParity (i (σ 0)) = spinOrbitalSpinParity (i' (τ 0))
  · simp [slaterKernelCoeff, hp]; ring
  · simp [slaterKernelCoeff, hp, eq_comm]

private lemma ciBasisFn_cons_integral_X_eq_sum {M K N_C : ℕ} {χ : Fin (2 * K) → (R × S) → ℂ}
    (hχ : ∀ m, MemLp (χ m) 2 (μR.prod μS))
    (ι : Fin N_C → (Fin (M + 1) ↪ Fin (2 * K))) (C : Matrix (Fin N_C) (Fin N_C) ℂ)
    (k l : Fin N_C) (x₁ x₁' : R × S) :
    ∫ X' : Fin M → R × S,
        ciBasisFn χ ι C k (Fin.cons x₁ X') * star (ciBasisFn χ ι C l (Fin.cons x₁' X'))
        ∂elecProdMeasure μR μS M =
      ∑ q : Fin N_C, ∑ q' : Fin N_C, (C k q * star (C l q')) *
        ∫ X' : Fin M → R × S,
          slaterDet χ (ι q) (Fin.cons x₁ X') * star (slaterDet χ (ι q') (Fin.cons x₁' X'))
          ∂elecProdMeasure μR μS M := by
  simp_rw [ciBasisFn_cons_mul_star_eq_sum]
  rw [integral_double_sum fun q q' ↦ (slaterDet_cons_integrable hχ _ _ x₁ x₁').const_mul _]
  simp_rw [integral_const_mul]

end

/-- Sesquilinear expansion of `marginalKernel` for CI basis functions (`eqn:radred10`,
Proposition 1). -/
theorem marginalKernel_ciBasisFn {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K N_C : ℕ} [NeZero N] {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : ∀ j, MemLp (φ j) 2 μR) (hα : MemLp α 2 μS) (hβ : MemLp β 2 μS)
    (ι : Fin N_C → (Fin N ↪ Fin (2 * K))) (C : Matrix (Fin N_C) (Fin N_C) ℂ)
    (k l : Fin N_C) (r r' : R) :
    marginalKernel μR μS (ciBasisFn (spinOrbital φ α β) ι C k)
        (ciBasisFn (spinOrbital φ α β) ι C l) r r' =
      ∑ q : Fin N_C, ∑ q' : Fin N_C,
        C k q * star (C l q') *
          marginalKernel μR μS (slaterDet (spinOrbital φ α β) (ι q))
            (slaterDet (spinOrbital φ α β) (ι q')) r r' := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  simp only [marginalKernel_apply, Nat.succ_sub_one, insertCoord₀_succ]
  simp_rw [ciBasisFn_cons_integral_X_eq_sum (spinOrbital_memLp hφ hα hβ) ι C k l]
  rw [integral_double_sum fun q q' ↦
    (spinOrbital_cons_integrable_spin hφ hα hβ (ι q) (ι q') r r').const_mul _]
  simp_rw [integral_const_mul]

/-- Proposition 1, Case I (`\label{eqn:radred3}`): diagonal marginalized kernel of a single
Slater determinant. -/
theorem marginalKernel_slaterDet_self {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K : ℕ} [NeZero N] {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    (i : Fin N ↪ Fin (2 * K)) (r r' : R) :
    marginalKernel μR μS (slaterDet (spinOrbital φ α β) i)
        (slaterDet (spinOrbital φ α β) i) r r' =
      ((N : ℂ)⁻¹) * ∑ e : Fin N,
        φ (spinOrbitalSpatialIdx (i e)) r * star (φ (spinOrbitalSpatialIdx (i e)) r') := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rw [marginalKernel_slaterDet_eq_sum hφ hS i i r r']
  have hterm : ∀ σ τ : Equiv.Perm (Fin (M + 1)),
      slaterKernelCoeff i i σ τ * (φ (spinOrbitalSpatialIdx (i (σ 0))) r *
        star (φ (spinOrbitalSpatialIdx (i (τ 0))) r')) =
      if τ = σ then ((Nat.factorial (M + 1) : ℂ)⁻¹) *
        (φ (spinOrbitalSpatialIdx (i (σ 0))) r *
          star (φ (spinOrbitalSpatialIdx (i (σ 0))) r')) else 0 := fun σ τ ↦ by
    by_cases hst : τ = σ
    · subst hst
      have hsq : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      simp [slaterKernelCoeff, mul_assoc, hsq]
    · obtain ⟨e, he⟩ : ∃ e : Fin M, σ e.succ ≠ τ e.succ := by
        by_contra h; push Not at h; exact hst (perm_eq_of_succ_eq h).symm
      have hprod : (∏ e' : Fin M, if i (σ e'.succ) = i (τ e'.succ) then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ e)
          (ite_eq_right_iff.mpr fun h ↦ (he (i.injective h)).elim)
      simp only [slaterKernelCoeff, hprod, mul_zero, zero_mul]
      rw [eq_comm, ite_eq_right_iff]; exact fun h ↦ (hst h).elim
  simp_rw [hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  rw [sum_perm_eval_zero (fun k ↦
      φ (spinOrbitalSpatialIdx (i k)) r * star (φ (spinOrbitalSpatialIdx (i k)) r')),
    ← mul_assoc, inv_factorial_succ_mul_factorial]

private lemma single_exc_unique_pair {M K : ℕ} {i i' : Fin (M + 1) ↪ Fin (2 * K)}
    (hne : Set.range i ≠ Set.range i') {σ₀ τ₀ : Equiv.Perm (Fin (M + 1))}
    (hrest : ∀ j ≠ 0, i (σ₀ j) = i' (τ₀ j)) :
    i (σ₀ 0) ≠ i' (τ₀ 0) ∧ i (σ₀ 0) ∉ Set.range i' ∧ i' (τ₀ 0) ∉ Set.range i ∧
      ∀ σ τ : Equiv.Perm (Fin (M + 1)),
        (∀ e : Fin M, i (σ e.succ) = i' (τ e.succ)) ↔ (σ 0 = σ₀ 0 ∧ τ = τ₀ * σ₀⁻¹ * σ) := by
  have h0_ne : i (σ₀ 0) ≠ i' (τ₀ 0) := fun heq ↦ hne <| by
    have hall : ∀ j, i (σ₀ j) = i' (τ₀ j) := fun j ↦ if hj : j = 0 then hj ▸ heq else hrest j hj
    ext x; exact ⟨fun ⟨k, hk⟩ ↦ ⟨τ₀ (σ₀.symm k), by simpa [← hk] using (hall (σ₀.symm k)).symm⟩,
      fun ⟨k, hk⟩ ↦ ⟨σ₀ (τ₀.symm k), by simpa [← hk] using hall (τ₀.symm k)⟩⟩
  have hnot_i' : i (σ₀ 0) ∉ Set.range i' := fun ⟨k, hk⟩ ↦ by
    by_cases hkz : τ₀.symm k = 0
    · exact h0_ne (hk.symm.trans (congrArg i' ((Equiv.symm_apply_eq τ₀).mp hkz)))
    · have h1 : i (σ₀ (τ₀.symm k)) = i' k := by simpa using hrest (τ₀.symm k) hkz
      exact hkz (σ₀.injective (i.injective (h1.trans hk)))
  have hnot_i : i' (τ₀ 0) ∉ Set.range i := fun ⟨k, hk⟩ ↦ by
    by_cases hkz : σ₀.symm k = 0
    · exact h0_ne ((congrArg i ((Equiv.symm_apply_eq σ₀).mp hkz)).symm.trans hk)
    · have h1 : i k = i' (τ₀ (σ₀.symm k)) := by simpa using hrest (σ₀.symm k) hkz
      exact hkz (τ₀.injective (i'.injective (h1.symm.trans hk)))
  have hne0 : ∀ (σ : Equiv.Perm (Fin (M + 1))), σ 0 = σ₀ 0 → ∀ e : Fin M, σ₀.symm (σ e.succ) ≠ 0 :=
    fun σ hσ0 e h ↦
      Fin.succ_ne_zero e (σ.injective (((Equiv.symm_apply_eq σ₀).mp h).trans hσ0.symm))
  refine ⟨h0_ne, hnot_i', hnot_i, fun σ τ ↦ ⟨fun hsucc ↦ ?_, fun ⟨hσ0, hτ⟩ e ↦ ?_⟩⟩
  · have hσ0 : σ 0 = σ₀ 0 := by
      by_contra hs; obtain ⟨j, hj⟩ := σ.surjective (σ₀ 0)
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨e, rfl⟩
      · exact hs hj
      · exact hnot_i' ⟨τ e.succ, (hsucc e).symm.trans (congrArg i hj)⟩
    refine ⟨hσ0, Equiv.Perm.ext fun k ↦ ?_⟩
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨e, rfl⟩
    · have hτ0 : τ 0 = τ₀ 0 := by
        by_contra ht; obtain ⟨j, hj⟩ := τ.surjective (τ₀ 0)
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨e, rfl⟩
        · exact ht hj
        · exact hnot_i ⟨σ e.succ, (hsucc e).trans (congrArg i' hj)⟩
      simp [Equiv.Perm.mul_apply, hσ0, hτ0]
    · simpa [Equiv.Perm.mul_apply] using i'.injective <|
        (hsucc e).symm.trans (by simpa using hrest _ (hne0 σ hσ0 e))
  · simpa [hτ, Equiv.Perm.mul_apply] using hrest _ (hne0 σ hσ0 e)

private lemma sum_perm_single_exc {M K : ℕ} {i i' : Fin (M + 1) ↪ Fin (2 * K)}
    (hne : Set.range i ≠ Set.range i') {σ₀ τ₀ : Equiv.Perm (Fin (M + 1))}
    (hrest : ∀ j ≠ 0, i (σ₀ j) = i' (τ₀ j)) (F : Fin (2 * K) → Fin (2 * K) → ℂ) :
    ∑ σ : Equiv.Perm (Fin (M + 1)), ∑ τ : Equiv.Perm (Fin (M + 1)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) * F (i (σ 0)) (i' (τ 0)) *
        (∏ e : Fin M, if i (σ e.succ) = i' (τ e.succ) then (1 : ℂ) else 0) =
      (Nat.factorial M : ℂ) * ((Equiv.Perm.sign σ₀ * Equiv.Perm.sign τ₀ : ℤ) : ℂ) *
        F (i (σ₀ 0)) (i' (τ₀ 0)) := by
  obtain ⟨_, _, _, hiff⟩ := single_exc_unique_pair hne hrest
  have hterm : ∀ σ τ : Equiv.Perm (Fin (M + 1)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) * F (i (σ 0)) (i' (τ 0)) *
        (∏ e : Fin M, if i (σ e.succ) = i' (τ e.succ) then (1 : ℂ) else 0) =
      if τ = τ₀ * σ₀⁻¹ * σ then if σ 0 = σ₀ 0 then
        ((Equiv.Perm.sign σ₀ * Equiv.Perm.sign τ₀ : ℤ) : ℂ) * F (i (σ₀ 0)) (i' (τ₀ 0))
      else 0 else 0 := fun σ τ ↦ by
    by_cases hcond : σ 0 = σ₀ 0 ∧ τ = τ₀ * σ₀⁻¹ * σ
    · rcases hcond with ⟨hσ0, hτ⟩
      have hsucc := (hiff σ τ).mpr ⟨hσ0, hτ⟩
      have hτ0 : τ 0 = τ₀ 0 := by simp [hτ, Equiv.Perm.mul_apply, hσ0]
      simp only [hσ0, hτ0, hsucc, ↓reduceIte, Finset.prod_const_one, mul_one]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hτ).elim, hτ, perm_sign_conj_mul]
    · have hnot : ¬ ∀ e : Fin M, i (σ e.succ) = i' (τ e.succ) := fun h ↦ hcond ((hiff σ τ).mp h)
      push Not at hnot; obtain ⟨e, he⟩ := hnot
      rw [Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he]), mul_zero]
      by_cases hτ : τ = τ₀ * σ₀⁻¹ * σ
      · simp [hτ, show σ 0 ≠ σ₀ 0 from fun h ↦ hcond ⟨h, hτ⟩]
      · simp [hτ]
  simp_rw [hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const,
    card_perm_eval_zero_eq, nsmul_eq_mul, mul_assoc]

/-- In Case II (`Set.range i ≠ Set.range i'`) with one differing slot of equal spin parity, the
spatial orbitals of the differing spin-orbitals must be distinct (Appendix A.1, line 932). -/
theorem spinOrbitalSpatialIdx_ne_of_single_exc {N K : ℕ} [NeZero N]
    {i i' : Fin N ↪ Fin (2 * K)} (hne : Set.range i ≠ Set.range i')
    {σ τ : Equiv.Perm (Fin N)} (hrest : ∀ j ≠ 0, i (σ j) = i' (τ j))
    (hpar : spinOrbitalSpinParity (i (σ 0)) = spinOrbitalSpinParity (i' (τ 0))) :
    spinOrbitalSpatialIdx (i (σ 0)) ≠ spinOrbitalSpatialIdx (i' (τ 0)) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  obtain ⟨h0_ne, _⟩ := single_exc_unique_pair hne hrest
  exact fun hsp ↦ h0_ne (spinOrbitalSpatialIdx_and_spinParity_inj (Prod.ext hsp hpar))

/-- Proposition 1, Case II non-zero case (`\label{eqn:radred4}`): when `i` and `i'` differ in
exactly one spin-orbital slot with matching spin parity, the marginalized kernel equals the signed
spatial rank-one term divided by `N`. -/
theorem marginalKernel_slaterDet_single_exc {R S : Type*} [MeasurableSpace R]
    [MeasurableSpace S] {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K : ℕ} [NeZero N] {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    {i i' : Fin N ↪ Fin (2 * K)} (hne : Set.range i ≠ Set.range i')
    {σ₀ τ₀ : Equiv.Perm (Fin N)} (hrest : ∀ j ≠ 0, i (σ₀ j) = i' (τ₀ j))
    (hpar : spinOrbitalSpinParity (i (σ₀ 0)) = spinOrbitalSpinParity (i' (τ₀ 0))) (r r' : R) :
    marginalKernel μR μS (slaterDet (spinOrbital φ α β) i)
        (slaterDet (spinOrbital φ α β) i') r r' =
      (((Equiv.Perm.sign σ₀ * Equiv.Perm.sign τ₀ : ℤ) : ℂ) / (N : ℂ)) *
        φ (spinOrbitalSpatialIdx (i (σ₀ 0))) r *
        star (φ (spinOrbitalSpatialIdx (i' (τ₀ 0))) r') := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rw [marginalKernel_slaterDet_eq_sum hφ hS i i' r r']
  simp_rw [show ∀ σ τ : Equiv.Perm (Fin (M + 1)), slaterKernelCoeff i i' σ τ *
      (φ (spinOrbitalSpatialIdx (i (σ 0))) r * star (φ (spinOrbitalSpatialIdx (i' (τ 0))) r')) =
    ((Nat.factorial (M + 1) : ℂ)⁻¹) * (((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((φ (spinOrbitalSpatialIdx (i (σ 0))) r *
        star (φ (spinOrbitalSpatialIdx (i' (τ 0))) r')) *
        (if spinOrbitalSpinParity (i (σ 0)) = spinOrbitalSpinParity (i' (τ 0)) then 1 else 0)) *
        ∏ e : Fin M, if i (σ e.succ) = i' (τ e.succ) then (1 : ℂ) else 0) from fun _ _ ↦ by
    simp only [slaterKernelCoeff]; ring, ← Finset.mul_sum]
  rw [sum_perm_single_exc hne hrest fun a a' ↦
      (φ (spinOrbitalSpatialIdx a) r * star (φ (spinOrbitalSpatialIdx a') r')) *
        (if spinOrbitalSpinParity a = spinOrbitalSpinParity a' then (1 : ℂ) else 0),
    ite_eq_left_iff.mpr (fun h ↦ (h hpar).elim), mul_one,
    ← mul_assoc ((Nat.factorial (M + 1) : ℂ)⁻¹), ← mul_assoc ((Nat.factorial (M + 1) : ℂ)⁻¹),
    inv_factorial_succ_mul_factorial, show (M.succ : ℂ) = ((M + 1 : ℕ) : ℂ) from rfl]
  ring

private lemma prod_succ_eq_ite_forall {M K : ℕ} (i i' : Fin (M + 1) ↪ Fin (2 * K))
    (σ τ : Equiv.Perm (Fin (M + 1))) :
    (∏ e : Fin M, if i (σ e.succ) = i' (τ e.succ) then (1 : ℂ) else 0) =
      if ∀ j : Fin (M + 1), j ≠ 0 → i (σ j) = i' (τ j) then (1 : ℂ) else 0 := by
  by_cases hall : ∀ j : Fin (M + 1), j ≠ 0 → i (σ j) = i' (τ j)
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hall).elim]
    exact Finset.prod_eq_one fun e _ ↦ by simp [hall e.succ (Fin.succ_ne_zero e)]
  · obtain ⟨e, he⟩ : ∃ e : Fin M, i (σ e.succ) ≠ i' (τ e.succ) := by
      by_contra h; push Not at h
      exact hall fun j hj ↦ by rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨e, rfl⟩ <;> simp_all
    rw [ite_eq_right_iff.mpr fun h ↦ (hall h).elim]
    exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he])

/-- Proposition 1, Case II zero case (omitted in `eqn:radred4`, proved in Appendix A.1 lines
917–918, 928): when no single-slot alignment with matching spin parity exists, `marginalKernel`
vanishes identically. -/
theorem marginalKernel_slaterDet_eq_zero {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K : ℕ} [NeZero N] {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β) {i i' : Fin N ↪ Fin (2 * K)}
    (hno : ¬ ∃ σ τ : Equiv.Perm (Fin N), (∀ j ≠ 0, i (σ j) = i' (τ j)) ∧
      spinOrbitalSpinParity (i (σ 0)) = spinOrbitalSpinParity (i' (τ 0))) (r r' : R) :
    marginalKernel μR μS (slaterDet (spinOrbital φ α β) i)
        (slaterDet (spinOrbital φ α β) i') r r' = 0 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rw [marginalKernel_slaterDet_eq_sum hφ hS i i' r r']
  refine Finset.sum_eq_zero fun σ _ ↦ Finset.sum_eq_zero fun τ _ ↦ ?_
  simp only [slaterKernelCoeff, prod_succ_eq_ite_forall]
  by_cases hp : spinOrbitalSpinParity (i (σ 0)) = spinOrbitalSpinParity (i' (τ 0))
  · simp [show ¬ ∀ j : Fin (M + 1), j ≠ 0 → i (σ j) = i' (τ j) from fun h ↦ hno ⟨σ, τ, h, hp⟩]
  · simp [hp]

/-- Purely combinatorial `B`-tensor matrix element between two Slater determinants `i, i'`. -/
noncomputable def slaterMarginalCoeff {N K : ℕ} [NeZero N]
    (i i' : Fin N ↪ Fin (2 * K)) (b c : Fin K) : ℂ :=
  ((Nat.factorial (N - 1) : ℂ)⁻¹) * ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
    ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
      if spinOrbitalSpatialIdx (i (σ 0)) = b ∧ spinOrbitalSpatialIdx (i' (τ 0)) = c ∧
          spinOrbitalSpinParity (i (σ 0)) = spinOrbitalSpinParity (i' (τ 0)) ∧
          (∀ j ≠ 0, i (σ j) = i' (τ j)) then (1 : ℂ) else 0

theorem slaterMarginalCoeff_def {N K : ℕ} [NeZero N] (i i' : Fin N ↪ Fin (2 * K)) (b c : Fin K) :
    slaterMarginalCoeff i i' b c =
      ((Nat.factorial (N - 1) : ℂ)⁻¹) * ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
          if spinOrbitalSpatialIdx (i (σ 0)) = b ∧ spinOrbitalSpatialIdx (i' (τ 0)) = c ∧
              spinOrbitalSpinParity (i (σ 0)) = spinOrbitalSpinParity (i' (τ 0)) ∧
              (∀ j ≠ 0, i (σ j) = i' (τ j)) then (1 : ℂ) else 0 := by rfl

section
variable {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
  {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]

private lemma marginalKernel_slaterDet_mul_eq {M K : ℕ} {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    (i i' : Fin (M + 1) ↪ Fin (2 * K)) (c : Fin K) (r r' : R) :
    marginalKernel μR μS (slaterDet (spinOrbital φ α β) i)
        (slaterDet (spinOrbital φ α β) i') r r' * φ c r' =
      ∑ σ : Equiv.Perm (Fin (M + 1)), ∑ τ : Equiv.Perm (Fin (M + 1)),
        (slaterKernelCoeff i i' σ τ * φ (spinOrbitalSpatialIdx (i (σ 0))) r) *
          (star (φ (spinOrbitalSpatialIdx (i' (τ 0))) r') * φ c r') := by
  rw [marginalKernel_slaterDet_eq_sum hφ hS i i' r r', Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma marginalKernel_slaterDet_mul_integrable {N K : ℕ} [NeZero N]
    {φ : Fin K → R → ℂ} {α β : S → ℂ} (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    (i i' : Fin N ↪ Fin (2 * K)) (c : Fin K) (r : R) :
    Integrable (fun r' ↦ marginalKernel μR μS (slaterDet (spinOrbital φ α β) i)
      (slaterDet (spinOrbital φ α β) i') r r' * φ c r') μR := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  simp_rw [marginalKernel_slaterDet_mul_eq hφ hS i i' c r]
  exact integrable_double_sum fun σ τ ↦ (hφ.integrable_conj_mul _ _).const_mul _

private lemma star_mul_integral_slaterDet_eq {M K : ℕ} {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    (i i' : Fin (M + 1) ↪ Fin (2 * K)) (b c : Fin K) (r : R) :
    star (φ b r) * ∫ r', marginalKernel μR μS (slaterDet (spinOrbital φ α β) i)
        (slaterDet (spinOrbital φ α β) i') r r' * φ c r' ∂μR =
      ∑ σ : Equiv.Perm (Fin (M + 1)), ∑ τ : Equiv.Perm (Fin (M + 1)),
        (slaterKernelCoeff i i' σ τ *
          if spinOrbitalSpatialIdx (i' (τ 0)) = c then (1 : ℂ) else 0) *
          (star (φ b r) * φ (spinOrbitalSpatialIdx (i (σ 0))) r) := by
  simp_rw [marginalKernel_slaterDet_mul_eq hφ hS i i' c r]
  rw [integral_double_sum fun σ τ ↦ (hφ.integrable_conj_mul _ _).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [integral_const_mul, hφ.integral_star_mul]; ring

private lemma marginalKernel_slaterDet_outer_integrable {N K : ℕ} [NeZero N]
    {φ : Fin K → R → ℂ} {α β : S → ℂ} (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    (i i' : Fin N ↪ Fin (2 * K)) (b c : Fin K) :
    Integrable (fun r ↦ star (φ b r) * ∫ r',
      marginalKernel μR μS (slaterDet (spinOrbital φ α β) i)
        (slaterDet (spinOrbital φ α β) i') r r' * φ c r' ∂μR) μR := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  simp_rw [star_mul_integral_slaterDet_eq hφ hS i i' b c]
  exact integrable_double_sum fun σ τ ↦ (hφ.integrable_conj_mul _ _).const_mul _

end

/-- Exact spatial double-integral evaluation of a pair of Slater determinants in terms of
`slaterMarginalCoeff`. -/
theorem bTensor_slaterDet_eq {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K : ℕ} [NeZero N] {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    (i i' : Fin N ↪ Fin (2 * K)) (b c : Fin K) :
    (N : ℂ) * ∫ r, star (φ b r) *
      (∫ r', marginalKernel μR μS (slaterDet (spinOrbital φ α β) i)
        (slaterDet (spinOrbital φ α β) i') r r' * φ c r' ∂μR) ∂μR =
      slaterMarginalCoeff i i' b c := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  simp_rw [star_mul_integral_slaterDet_eq hφ hS i i' b c]
  rw [integral_double_sum fun σ τ ↦ (hφ.integrable_conj_mul _ _).const_mul _]
  have hterm : ∀ σ τ : Equiv.Perm (Fin (M + 1)),
      ∫ r, (slaterKernelCoeff i i' σ τ *
        if spinOrbitalSpatialIdx (i' (τ 0)) = c then (1 : ℂ) else 0) *
        (star (φ b r) * φ (spinOrbitalSpatialIdx (i (σ 0))) r) ∂μR =
      ((Nat.factorial (M + 1) : ℂ)⁻¹) * (((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
        if spinOrbitalSpatialIdx (i (σ 0)) = b ∧ spinOrbitalSpatialIdx (i' (τ 0)) = c ∧
            spinOrbitalSpinParity (i (σ 0)) = spinOrbitalSpinParity (i' (τ 0)) ∧
            (∀ j ≠ 0, i (σ j) = i' (τ j)) then (1 : ℂ) else 0) := fun σ τ ↦ by
    rw [integral_const_mul, hφ.integral_star_mul]
    simp only [slaterKernelCoeff, prod_succ_eq_ite_forall]
    rw [show (if b = spinOrbitalSpatialIdx (i (σ 0)) then (1 : ℂ) else 0) =
      if spinOrbitalSpatialIdx (i (σ 0)) = b then 1 else 0 by simp only [eq_comm]]
    split_ifs <;> simp_all [mul_assoc]
  have hfac : ((M + 1 : ℕ) : ℂ) * ((Nat.factorial (M + 1) : ℂ)⁻¹) = ((Nat.factorial M : ℂ)⁻¹) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)), one_mul]
  simp_rw [hterm, ← Finset.mul_sum, slaterMarginalCoeff_def, Nat.succ_sub_one,
    show (M.succ : ℂ) = ((M + 1 : ℕ) : ℂ) from rfl, ← mul_assoc, hfac]

/-- Closed form of `slaterMarginalCoeff` on the diagonal `i = i'` (`eqn:radred3`). -/
theorem slaterMarginalCoeff_self {N K : ℕ} [NeZero N] (i : Fin N ↪ Fin (2 * K)) (b c : Fin K) :
    slaterMarginalCoeff i i b c =
      if b = c then ∑ e : Fin N, if spinOrbitalSpatialIdx (i e) = b then (1 : ℂ) else 0 else 0 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rw [slaterMarginalCoeff_def, Nat.succ_sub_one]
  have hterm : ∀ σ τ : Equiv.Perm (Fin (M + 1)),
      ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
        (if spinOrbitalSpatialIdx (i (σ 0)) = b ∧ spinOrbitalSpatialIdx (i (τ 0)) = c ∧
            spinOrbitalSpinParity (i (σ 0)) = spinOrbitalSpinParity (i (τ 0)) ∧
            (∀ j ≠ 0, i (σ j) = i (τ j)) then (1 : ℂ) else 0) =
      if τ = σ then if b = c ∧ spinOrbitalSpatialIdx (i (σ 0)) = b then (1 : ℂ) else 0
      else 0 := fun σ τ ↦ by
    by_cases hst : τ = σ
    · subst hst; by_cases hbc : b = c
      · simp [hbc]
      · simp only [hbc, false_and, ↓reduceIte]
        exact mul_eq_zero_of_right _
          (ite_eq_right_iff.mpr fun h ↦ (hbc (h.1.symm.trans h.2.1)).elim)
    · have hnot : ¬ ∀ j ≠ 0, i (σ j) = i (τ j) := fun h ↦
        hst (perm_eq_of_succ_eq fun e ↦ i.injective (h e.succ (Fin.succ_ne_zero e))).symm
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h.2.2.2).elim, mul_zero,
        ite_eq_right_iff.mpr fun h ↦ (hst h).elim]
  simp_rw [hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [sum_perm_eval_zero (fun k ↦ if b = c ∧ spinOrbitalSpatialIdx (i k) = b then (1 : ℂ) else 0),
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)), one_mul]
  by_cases hbc : b = c <;> simp [hbc]

/-- Closed form of `slaterMarginalCoeff` for distinct combinations differing in one slot with
matching spin parity (`eqn:radred4`). -/
theorem slaterMarginalCoeff_single_exc {N K : ℕ} [NeZero N]
    {i i' : Fin N ↪ Fin (2 * K)} (hne : Set.range i ≠ Set.range i')
    {σ₀ τ₀ : Equiv.Perm (Fin N)} (hrest : ∀ j ≠ 0, i (σ₀ j) = i' (τ₀ j))
    (hpar : spinOrbitalSpinParity (i (σ₀ 0)) = spinOrbitalSpinParity (i' (τ₀ 0))) (b c : Fin K) :
    slaterMarginalCoeff i i' b c = ((Equiv.Perm.sign σ₀ * Equiv.Perm.sign τ₀ : ℤ) : ℂ) *
      if spinOrbitalSpatialIdx (i (σ₀ 0)) = b ∧ spinOrbitalSpatialIdx (i' (τ₀ 0)) = c
        then (1 : ℂ) else 0 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rw [slaterMarginalCoeff_def, Nat.succ_sub_one]
  simp_rw [show ∀ σ τ : Equiv.Perm (Fin (M + 1)),
      ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
        (if spinOrbitalSpatialIdx (i (σ 0)) = b ∧ spinOrbitalSpatialIdx (i' (τ 0)) = c ∧
            spinOrbitalSpinParity (i (σ 0)) = spinOrbitalSpinParity (i' (τ 0)) ∧
            (∀ j ≠ 0, i (σ j) = i' (τ j)) then (1 : ℂ) else 0) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        (if spinOrbitalSpatialIdx (i (σ 0)) = b ∧ spinOrbitalSpatialIdx (i' (τ 0)) = c ∧
            spinOrbitalSpinParity (i (σ 0)) = spinOrbitalSpinParity (i' (τ 0))
          then (1 : ℂ) else 0) *
        ∏ e : Fin M, (if i (σ e.succ) = i' (τ e.succ) then (1 : ℂ) else 0) from fun σ τ ↦ by
    rw [prod_succ_eq_ite_forall]; split_ifs <;> simp_all]
  rw [sum_perm_single_exc hne hrest fun a a' ↦ if spinOrbitalSpatialIdx a = b ∧
      spinOrbitalSpatialIdx a' = c ∧ spinOrbitalSpinParity a = spinOrbitalSpinParity a'
      then (1 : ℂ) else 0,
    ← mul_assoc ((Nat.factorial M : ℂ)⁻¹), ← mul_assoc ((Nat.factorial M : ℂ)⁻¹),
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)), one_mul]
  by_cases hb : spinOrbitalSpatialIdx (i (σ₀ 0)) = b <;>
    by_cases hc : spinOrbitalSpatialIdx (i' (τ₀ 0)) = c <;> simp [hb, hc, hpar]

/-- Closed form of `slaterMarginalCoeff` when no single-slot alignment with matching spin parity
exists (`0`). -/
theorem slaterMarginalCoeff_eq_zero {N K : ℕ} [NeZero N] {i i' : Fin N ↪ Fin (2 * K)}
    (hno : ¬ ∃ σ τ : Equiv.Perm (Fin N), (∀ j ≠ 0, i (σ j) = i' (τ j)) ∧
      spinOrbitalSpinParity (i (σ 0)) = spinOrbitalSpinParity (i' (τ 0))) (b c : Fin K) :
    slaterMarginalCoeff i i' b c = 0 := by
  have hzero : ∀ σ τ : Equiv.Perm (Fin N),
      (if spinOrbitalSpatialIdx (i (σ 0)) = b ∧ spinOrbitalSpatialIdx (i' (τ 0)) = c ∧
          spinOrbitalSpinParity (i (σ 0)) = spinOrbitalSpinParity (i' (τ 0)) ∧
          (∀ j ≠ 0, i (σ j) = i' (τ j)) then (1 : ℂ) else 0) = 0 := fun σ τ ↦
    ite_eq_right_iff.mpr fun h ↦ (hno ⟨σ, τ, h.2.2.2, h.2.2.1⟩).elim
  rw [slaterMarginalCoeff_def]; simp_rw [hzero]; simp

section
variable {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
  {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]

private lemma marginalKernel_ciBasisFn_mul_eq {N K N_C : ℕ} [NeZero N]
    {φ : Fin K → R → ℂ} {α β : S → ℂ} (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    (ι : Fin N_C → (Fin N ↪ Fin (2 * K))) (C : Matrix (Fin N_C) (Fin N_C) ℂ)
    (k l : Fin N_C) (c : Fin K) (r : R) :
    (fun r' ↦ marginalKernel μR μS (ciBasisFn (spinOrbital φ α β) ι C k)
        (ciBasisFn (spinOrbital φ α β) ι C l) r r' * φ c r') =
      fun r' ↦ ∑ q, ∑ q', (C k q * star (C l q')) *
        (marginalKernel μR μS (slaterDet (spinOrbital φ α β) (ι q))
          (slaterDet (spinOrbital φ α β) (ι q')) r r' * φ c r') := by
  have ⟨hα, hβ, _⟩ := (isSpinBasis_iff μS α β).mp hS
  ext r'; rw [marginalKernel_ciBasisFn hφ.memLp hα hβ ι C k l r r', Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma marginalKernel_ciBasisFn_outer_eq_sum {N K N_C : ℕ} [NeZero N]
    {φ : Fin K → R → ℂ} {α β : S → ℂ} (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    (ι : Fin N_C → (Fin N ↪ Fin (2 * K))) (C : Matrix (Fin N_C) (Fin N_C) ℂ)
    (k l : Fin N_C) (b c : Fin K) (r : R) :
    star (φ b r) * ∫ r', marginalKernel μR μS (ciBasisFn (spinOrbital φ α β) ι C k)
        (ciBasisFn (spinOrbital φ α β) ι C l) r r' * φ c r' ∂μR =
      ∑ q : Fin N_C, ∑ q' : Fin N_C, (C k q * star (C l q')) *
        (star (φ b r) * ∫ r', marginalKernel μR μS (slaterDet (spinOrbital φ α β) (ι q))
          (slaterDet (spinOrbital φ α β) (ι q')) r r' * φ c r' ∂μR) := by
  rw [marginalKernel_ciBasisFn_mul_eq hφ hS ι C k l c r, integral_double_sum fun q q' ↦
    (marginalKernel_slaterDet_mul_integrable hφ hS (ι q) (ι q') c r).const_mul _]
  simp_rw [integral_const_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end

/-- Complete basis-independent evaluation of `bTensor` for `ciBasisFn (spinOrbital φ α β) ι C`
purely in terms of `C`, `ι`, and `slaterMarginalCoeff` (Proposition 1). -/
theorem bTensor_eq_sum_slater {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K N_C : ℕ} [NeZero N] {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    (ι : Fin N_C → (Fin N ↪ Fin (2 * K))) (C : Matrix (Fin N_C) (Fin N_C) ℂ)
    (k l : Fin N_C) (b c : Fin K) :
    bTensor μR μS (ciBasisFn (spinOrbital φ α β) ι C) φ k l b c =
      ∑ q : Fin N_C, ∑ q' : Fin N_C,
        C k q * star (C l q') * slaterMarginalCoeff (ι q) (ι q') b c := by
  rw [bTensor_apply]; simp_rw [marginalKernel_ciBasisFn_outer_eq_sum hφ hS ι C k l b c]
  rw [integral_double_sum fun q q' ↦
    (marginalKernel_slaterDet_outer_integrable hφ hS (ι q) (ι q') b c).const_mul _]
  simp_rw [integral_const_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun q' _ ↦ by
    rw [mul_left_comm, bTensor_slaterDet_eq hφ hS (ι q) (ι q') b c]

/-- `bTensor` is invariant across any two choices of orthonormal spatial orbitals, orthonormal spin
functions, and underlying measure spaces. -/
theorem bTensor_basis_invariant {R₁ S₁ R₂ S₂ : Type*}
    [MeasurableSpace R₁] [MeasurableSpace S₁] [MeasurableSpace R₂] [MeasurableSpace S₂]
    {μR₁ : Measure R₁} {μS₁ : Measure S₁} {μR₂ : Measure R₂} {μS₂ : Measure S₂}
    [SigmaFinite μR₁] [SigmaFinite μS₁] [SigmaFinite μR₂] [SigmaFinite μS₂]
    {N K N_C : ℕ} [NeZero N]
    {φ₁ : Fin K → R₁ → ℂ} {α₁ β₁ : S₁ → ℂ} (hφ₁ : IsOrthonormalL2 μR₁ φ₁)
    (hS₁ : IsSpinBasis μS₁ α₁ β₁)
    {φ₂ : Fin K → R₂ → ℂ} {α₂ β₂ : S₂ → ℂ} (hφ₂ : IsOrthonormalL2 μR₂ φ₂)
    (hS₂ : IsSpinBasis μS₂ α₂ β₂)
    (ι : Fin N_C → (Fin N ↪ Fin (2 * K))) (C : Matrix (Fin N_C) (Fin N_C) ℂ) :
    bTensor μR₁ μS₁ (ciBasisFn (spinOrbital φ₁ α₁ β₁) ι C) φ₁ =
      bTensor μR₂ μS₂ (ciBasisFn (spinOrbital φ₂ α₂ β₂) ι C) φ₂ := by
  ext k l b c; rw [bTensor_eq_sum_slater hφ₁ hS₁, bTensor_eq_sum_slater hφ₂ hS₂]

/-- Fubini equivalence (`eqn:sub1`) proved unconditionally for any CI wave function built from
orthonormal spatial and spin orbitals (`ciBasisFn (spinOrbital φ α β) ι C`). -/
theorem reducedDensityOp_ciWavefn_eq_sub1 {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K N_C : ℕ} [NeZero N] {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : ∀ j, MemLp (φ j) 2 μR) (hα : MemLp α 2 μS) (hβ : MemLp β 2 μS)
    (ι : Fin N_C → (Fin N ↪ Fin (2 * K))) (C : Matrix (Fin N_C) (Fin N_C) ℂ)
    (a : Fin N_C → ℂ) {f : R → ℂ} (hf : MemLp f 2 μR) (r : R) :
    reducedDensityOp μR μS (ciWavefn (ciBasisFn (spinOrbital φ α β) ι C) a) f r =
      (N : ℂ) * ∫ σ₁, ∫ X',
        ciWavefn (ciBasisFn (spinOrbital φ α β) ι C) a (insertCoord₀ r σ₁ X') *
          (∫ r', star (ciWavefn (ciBasisFn (spinOrbital φ α β) ι C) a (insertCoord₀ r' σ₁ X')) *
            f r' ∂μR)
        ∂elecProdMeasure μR μS (N - 1) ∂μS := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  let spinFn : Fin 2 → S → ℂ := fun p ↦ if p = 0 then α else β
  have hspin : ∀ p : Fin 2, MemLp (spinFn p) 2 μS := fun p ↦ by
    fin_cases p <;> simp [spinFn, hα, hβ]
  have hint_sl : ∀ q q' : Fin N_C, Integrable (fun z : R × S × (Fin M → R × S) ↦
      slaterDet (spinOrbital φ α β) (ι q) (Fin.cons (r, z.2.1) z.2.2) *
        star (slaterDet (spinOrbital φ α β) (ι q') (Fin.cons (z.1, z.2.1) z.2.2)) * f z.1)
      (μR.prod (μS.prod (elecProdMeasure μR μS M))) := fun q q' ↦ by
    rw [show (fun z : R × S × (Fin M → R × S) ↦
        slaterDet (spinOrbital φ α β) (ι q) (Fin.cons (r, z.2.1) z.2.2) *
          star (slaterDet (spinOrbital φ α β) (ι q') (Fin.cons (z.1, z.2.1) z.2.2)) * f z.1) =
        fun z ↦ ∑ σ, ∑ τ, (((Nat.factorial (M + 1) : ℂ)⁻¹) * ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((Equiv.Perm.sign τ : ℤ) : ℂ) * φ (spinOrbitalSpatialIdx (ι q (σ 0))) r) *
          ((star (φ (spinOrbitalSpatialIdx (ι q' (τ 0))) z.1) * f z.1) *
            ((star (spinFn (spinOrbitalSpinParity (ι q' (τ 0))) z.2.1) *
              spinFn (spinOrbitalSpinParity (ι q (σ 0))) z.2.1) *
              ∏ e : Fin M, (star (spinOrbital φ α β (ι q' (τ e.succ)) (z.2.2 e)) *
                spinOrbital φ α β (ι q (σ e.succ)) (z.2.2 e)))) by
      ext ⟨r', σ₁, X'⟩; rw [spinOrbital_cons_mul_star_eq_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [spinFn]; ring]
    exact integrable_double_sum fun σ τ ↦ Integrable.const_mul (Integrable.mul_prod
      (memLp_two_integrable_star_mul (hφ _) hf)
      (Integrable.mul_prod (memLp_two_integrable_star_mul (hspin _) (hspin _))
        (slaterDet_cons_term_integrable (spinOrbital_memLp hφ hα hβ) (ι q) (ι q') σ τ))) _
  have hint_ci : ∀ k l : Fin N_C, Integrable (fun z : R × S × (Fin M → R × S) ↦
      ciBasisFn (spinOrbital φ α β) ι C k (Fin.cons (r, z.2.1) z.2.2) *
        star (ciBasisFn (spinOrbital φ α β) ι C l (Fin.cons (z.1, z.2.1) z.2.2)) * f z.1)
      (μR.prod (μS.prod (elecProdMeasure μR μS M))) := fun k l ↦ by
    simp_rw [ciBasisFn_cons_mul_star_eq_sum, Finset.sum_mul]
    exact integrable_double_sum fun q q' ↦ ((hint_sl q q').const_mul (C k q * star (C l q'))).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hint_tot : Integrable (fun z : R × S × (Fin (M.succ - 1) → R × S) ↦
      ciWavefn (ciBasisFn (spinOrbital φ α β) ι C) a (insertCoord₀ r z.2.1 z.2.2) *
        star (ciWavefn (ciBasisFn (spinOrbital φ α β) ι C) a (insertCoord₀ z.1 z.2.1 z.2.2)) *
        f z.1) (μR.prod (μS.prod (elecProdMeasure μR μS (M.succ - 1)))) := by
    simp only [Nat.succ_sub_one, ciWavefn_apply, insertCoord₀_succ, star_sum, star_mul']
    simp_rw [Finset.sum_mul_sum, Finset.sum_mul]
    exact integrable_double_sum fun k l ↦ ((hint_ci k l).const_mul (a k * star (a l))).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  simpa only [Nat.succ_sub_one] using reducedDensityOp_eq_sub1_of_integrable r hint_tot

/-- `rdmMatrix_eq_rdmOfP` specialized to `ciBasisFn (spinOrbital φ α β) ι C`, automatically
discharging all integrability hypotheses from `IsOrthonormalL2 μR φ` and `IsSpinBasis μS α β`. -/
theorem rdmMatrix_eq_rdmOfP_ciBasisFn {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K N_C : ℕ} [NeZero N] {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    (ι : Fin N_C → (Fin N ↪ Fin (2 * K))) (C : Matrix (Fin N_C) (Fin N_C) ℂ)
    (a : Fin N_C → ℂ) :
    rdmMatrix μR μS (ciWavefn (ciBasisFn (spinOrbital φ α β) ι C) a) φ =
      rdmOfP (bTensor μR μS (ciBasisFn (spinOrbital φ α β) ι C) φ)
        (Matrix.vecMulVec a (star a)) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  have ⟨hα, hβ, _⟩ := (isSpinBasis_iff μS α β).mp hS
  have hχ := spinOrbital_memLp hφ.memLp hα hβ
  refine rdmMatrix_eq_rdmOfP a (fun k l r r' σ₁ ↦ ?_) (fun k l r r' ↦ ?_)
    (fun k l c r ↦ ?_) (fun k l b c ↦ ?_)
  · simp only [Nat.succ_sub_one, insertCoord₀_succ]; simp_rw [ciBasisFn_cons_mul_star_eq_sum]
    exact integrable_double_sum fun q q' ↦ (slaterDet_cons_integrable hχ _ _ _ _).const_mul _
  · simp only [Nat.succ_sub_one, insertCoord₀_succ, ciBasisFn_cons_integral_X_eq_sum hχ ι C]
    exact integrable_double_sum fun q q' ↦
      (spinOrbital_cons_integrable_spin hφ.memLp hα hβ (ι q) (ι q') r r').const_mul _
  · rw [marginalKernel_ciBasisFn_mul_eq hφ hS ι C k l c r]
    exact integrable_double_sum fun q q' ↦
      (marginalKernel_slaterDet_mul_integrable hφ hS (ι q) (ι q') c r).const_mul _
  · simp_rw [marginalKernel_ciBasisFn_outer_eq_sum hφ hS ι C k l b c]
    exact integrable_double_sum fun q q' ↦
      (marginalKernel_slaterDet_outer_integrable hφ hS (ι q) (ι q') b c).const_mul _

end EvaluateBTensor

/-! ### 4. Erratum Counterexamples -/

section Errata

/-- Spin-orbital pair `{0, 1}` (1-indexed `{1, 2}`) in `Fin (2 * K)` for `K ≥ 2`. -/
def erratumPair0 {K : ℕ} (hK : 2 ≤ K) : Fin 2 ↪ Fin (2 * K) where
  toFun j := if j = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  inj' j₁ j₂ h := by have hv := congrArg Fin.val h; fin_cases j₁ <;> fin_cases j₂ <;> simp_all

theorem erratumPair0_def {K : ℕ} (hK : 2 ≤ K) :
    ⇑(erratumPair0 hK) = fun j ↦ if j = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩ := by rfl

@[simp, grind =] theorem erratumPair0_apply {K : ℕ} (hK : 2 ≤ K) (j : Fin 2) :
    erratumPair0 hK j = if j = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩ := by rfl

/-- Spin-orbital pair `{2, 3}` (1-indexed `{3, 4}`) in `Fin (2 * K)` for `K ≥ 2`. -/
def erratumPair1 {K : ℕ} (hK : 2 ≤ K) : Fin 2 ↪ Fin (2 * K) where
  toFun j := if j = 0 then ⟨2, by omega⟩ else ⟨3, by omega⟩
  inj' j₁ j₂ h := by have hv := congrArg Fin.val h; fin_cases j₁ <;> fin_cases j₂ <;> simp_all

theorem erratumPair1_def {K : ℕ} (hK : 2 ≤ K) :
    ⇑(erratumPair1 hK) = fun j ↦ if j = 0 then ⟨2, by omega⟩ else ⟨3, by omega⟩ := by rfl

@[simp, grind =] theorem erratumPair1_apply {K : ℕ} (hK : 2 ≤ K) (j : Fin 2) :
    erratumPair1 hK j = if j = 0 then ⟨2, by omega⟩ else ⟨3, by omega⟩ := by rfl

/-- **Erratum Counterexample 1** (`\label{Bten}`, `\label{eqn:radred4}`, lines 512–516):
for any `K ≥ 2` and any orthonormal bases `φ` and `(α, β)`, the two-electron combinations
`{0, 1}` and `{2, 3}` (1-indexed `{1, 2}` and `{3, 4}`) have distinct ranges (`q ≠ q'`) yet
their marginalized kernel vanishes identically, refuting the claim in `eqn:radred4` that every
`q ≠ q'` pair takes the non-zero form `((-1)^Z / N) φ_{⌈a/2⌉} φ_{⌈a'/2⌉}^*` (even a.e.). -/
theorem bten_erratum_caseII_counterexample {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {K : ℕ} (hK : 2 ≤ K) {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β) :
    Set.range (erratumPair0 hK) ≠ Set.range (erratumPair1 hK) ∧
      ¬ ∃ (a a' : Fin (2 * K)) (Z : ℤ), a ≠ a' ∧
        ∀ᵐ p ∂(μR.prod μR), marginalKernel μR μS
            (slaterDet (spinOrbital φ α β) (erratumPair0 hK))
            (slaterDet (spinOrbital φ α β) (erratumPair1 hK)) p.1 p.2 =
          ((-1 : ℂ) ^ Z / 2) *
            (φ (spinOrbitalSpatialIdx a) p.1 * star (φ (spinOrbitalSpatialIdx a') p.2)) := by
  let i := erratumPair0 hK; let i' := erratumPair1 hK
  have hdisj : ∀ j k : Fin 2, i j ≠ i' k := fun j k h ↦ by
    have hv := congrArg Fin.val h; fin_cases j <;> fin_cases k <;> simp [i, i'] at hv
  refine ⟨fun h ↦ by obtain ⟨k, hk⟩ := h ▸ Set.mem_range_self (f := i) 0; exact hdisj 0 k hk.symm,
    fun ⟨a, a', Z, _, hae⟩ ↦ ?_⟩
  have hzero := marginalKernel_slaterDet_eq_zero hφ hS (show ¬ ∃ σ τ : Equiv.Perm (Fin 2),
      (∀ j ≠ 0, i (σ j) = i' (τ j)) ∧ spinOrbitalSpinParity (i (σ 0)) =
        spinOrbitalSpinParity (i' (τ 0)) from
    fun ⟨σ, τ, hr, _⟩ ↦ hdisj (σ 1) (τ 1) (hr 1 (by decide)))
  let j := spinOrbitalSpatialIdx a; let j' := spinOrbitalSpatialIdx a'
  have hcongr := integral_congr_ae (show (fun p : R × R ↦
      star (φ j p.1) * marginalKernel μR μS (slaterDet (spinOrbital φ α β) i)
        (slaterDet (spinOrbital φ α β) i') p.1 p.2 * φ j' p.2) =ᵐ[μR.prod μR]
      fun p : R × R ↦ ((-1 : ℂ) ^ Z / 2) *
        ((star (φ j p.1) * φ j p.1) * (star (φ j' p.2) * φ j' p.2)) by
    filter_upwards [hae] with p hp; rw [hp]; ring)
  simp only [hzero, mul_zero, zero_mul, integral_zero] at hcongr
  rw [integral_const_mul, integral_prod_mul (fun r ↦ star (φ j r) * φ j r)
      (fun r' ↦ star (φ j' r') * φ j' r')] at hcongr
  simp only [hφ.integral_star_mul_self, mul_one] at hcongr
  exact (div_ne_zero (zpow_ne_zero Z (by norm_num)) (by norm_num)) hcongr.symm

/-- Pointwise consequence of `bten_erratum_caseII_counterexample`. -/
theorem bten_erratum_caseII_counterexample_pointwise {R S : Type*} [MeasurableSpace R]
    [MeasurableSpace S] {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {K : ℕ} (hK : 2 ≤ K) {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β) :
    ¬ ∃ (a a' : Fin (2 * K)) (Z : ℤ), a ≠ a' ∧
      ∀ r r' : R, marginalKernel μR μS (slaterDet (spinOrbital φ α β) (erratumPair0 hK))
          (slaterDet (spinOrbital φ α β) (erratumPair1 hK)) r r' =
        ((-1 : ℂ) ^ Z / 2) *
          (φ (spinOrbitalSpatialIdx a) r * star (φ (spinOrbitalSpatialIdx a') r')) := by
  rintro ⟨a, a', Z, haa, hpt⟩
  exact (bten_erratum_caseII_counterexample hK hφ hS).2
    ⟨a, a', Z, haa, Filter.Eventually.of_forall fun p ↦ hpt p.1 p.2⟩

private noncomputable def hadamardOrb : Fin 2 → Fin 2 → ℂ
  | 1, 1 => -(Real.sqrt 2 : ℂ)⁻¹
  | _, _ => (Real.sqrt 2 : ℂ)⁻¹

private def spinVec : Fin 2 → Fin 2 → ℂ
  | 0, 0 | 1, 1 => 1
  | _, _ => 0

/-- **Erratum Counterexample 2** (`\label{eqn:Btendef}`, line 488; Appendix B, lines 1045–1047):
on the genuine `2`-point Hadamard orthonormal basis over `(Fin 2, Measure.count)`, replacing the
double spatial integral `bTensor` by the single spatial integral `∫ r, star (φ 0 r) * (φ 0 r *
star (φ 0 r)) * φ 0 r` written literally at lines 488 and 1045 yields `1 / 2 ≠ 1`. -/
theorem bten_erratum_single_integral_counterexample :
    ∃ (φ : Fin 2 → Fin 2 → ℂ) (α β : Fin 2 → ℂ)
      (ι : Fin 1 → (Fin 1 ↪ Fin (2 * 2))) (C : Matrix (Fin 1) (Fin 1) ℂ),
      IsOrthonormalL2 (Measure.count : Measure (Fin 2)) φ ∧
      IsSpinBasis (Measure.count : Measure (Fin 2)) α β ∧
      C ∈ Matrix.unitaryGroup (Fin 1) ℂ ∧
      bTensor (Measure.count : Measure (Fin 2)) (Measure.count : Measure (Fin 2))
        (ciBasisFn (spinOrbital φ α β) ι C) φ 0 0 0 0 = 1 ∧
      (∫ r : Fin 2, star (φ 0 r) * (φ 0 r * star (φ 0 r)) * φ 0 r
        ∂(Measure.count : Measure (Fin 2))) = (1 / 2 : ℂ) ∧ (1 / 2 : ℂ) ≠ 1 := by
  let φ := hadamardOrb; let α := spinVec 0; let β := spinVec 1
  let ι : Fin 1 → (Fin 1 ↪ Fin (2 * 2)) :=
    fun _ ↦ ⟨fun _ ↦ 0, fun x y _ ↦ Subsingleton.elim x y⟩
  let C : Matrix (Fin 1) (Fin 1) ℂ := 1
  have hml : ∀ f : Fin 2 → ℂ, MemLp f 2 (Measure.count : Measure (Fin 2)) := fun _ ↦
    (memLp_two_iff_integrable_sq_norm StronglyMeasurable.of_discrete.aestronglyMeasurable).mpr
      Integrable.of_finite
  have hsq : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hst : star (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ)⁻¹ := Complex.ext (by simp) (by simp)
  have hφ : IsOrthonormalL2 (Measure.count : Measure (Fin 2)) φ := by
    rw [isOrthonormalL2_iff]; refine ⟨fun j ↦ hml (φ j), fun j k ↦ ?_⟩
    rw [integral_count, Fin.sum_univ_two]
    fin_cases j <;> fin_cases k <;> simp [φ, hadamardOrb, hst, hsq] <;> norm_num
  have hS : IsSpinBasis (Measure.count : Measure (Fin 2)) α β := by
    rw [isSpinBasis_iff]; refine ⟨hml α, hml β, ?_, ?_, ?_, ?_⟩ <;>
      rw [integral_count, Fin.sum_univ_two] <;> simp [α, β, spinVec]
  refine ⟨φ, α, β, ι, C, hφ, hS, one_mem _, ?_, ?_, by norm_num⟩
  · rw [bTensor_eq_sum_slater hφ hS ι C 0 0 0 0]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, C, Matrix.one_apply,
      ↓reduceIte, star_one, mul_one, one_mul, slaterMarginalCoeff_self]
    simp [show spinOrbitalSpatialIdx (ι 0 0) = 0 from
      Fin.ext (by rw [spinOrbitalSpatialIdx_val, show (ι 0 0).val = 0 from rfl]; rfl)]
  · rw [integral_count, Fin.sum_univ_two]; simp only [φ, hadamardOrb, hst]
    rw [show (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
        (Real.sqrt 2 : ℂ)⁻¹ = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
        ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) by ring, hsq]; norm_num

end Errata

/-! ### 5. Constant Trace of 1RDMs (Appendix B, Theorem 1 `constanttrace`) -/

section ConstantTrace

/-- Appendix B (`\label{eqn:Btrace}`): trace sum of `bTensor` for arbitrary CI coefficient matrix
`C` equals `N * (C * Cᴴ) k l`. -/
theorem sum_diag_bTensor_eq_mul_conjTranspose {R S : Type*} [MeasurableSpace R]
    [MeasurableSpace S] {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K N_C : ℕ} [NeZero N] {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    {ι : Fin N_C → (Fin N ↪ Fin (2 * K))} (hι : ∀ q q', q ≠ q' → Set.range (ι q) ≠ Set.range (ι q'))
    (C : Matrix (Fin N_C) (Fin N_C) ℂ) (k l : Fin N_C) :
    ∑ b : Fin K, bTensor μR μS (ciBasisFn (spinOrbital φ α β) ι C) φ k l b b =
      (N : ℂ) * (C * Cᴴ) k l := by
  have hdiag : ∀ q q' : Fin N_C,
      ∑ b : Fin K, slaterMarginalCoeff (ι q) (ι q') b b = if q = q' then (N : ℂ) else 0 := by
    intro q q'; by_cases hqq' : q = q'
    · subst hqq'; simp only [↓reduceIte, slaterMarginalCoeff_self]; rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq]
    · simp only [hqq', ↓reduceIte]; have hne := hι q q' hqq'
      by_cases hex : ∃ σ τ : Equiv.Perm (Fin N), (∀ j ≠ 0, ι q (σ j) = ι q' (τ j)) ∧
          spinOrbitalSpinParity (ι q (σ 0)) = spinOrbitalSpinParity (ι q' (τ 0))
      · obtain ⟨σ₀, τ₀, hrest, hpar⟩ := hex
        have hsp_ne := spinOrbitalSpatialIdx_ne_of_single_exc hne hrest hpar
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [slaterMarginalCoeff_single_exc hne hrest hpar b b,
          ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ (hsp_ne (h1.trans h2.symm)).elim, mul_zero]
      · simp [slaterMarginalCoeff_eq_zero hex]
  simp_rw [bTensor_eq_sum_slater hφ hS ι C k l]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hdiag]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm, RCLike.star_def]

/-- Appendix B (`\label{eqn:Btrace}`): trace sum of `bTensor` for a unitary CI coefficient matrix
`C` equals `N * δ_{k, l}`. -/
theorem sum_diag_bTensor_eq {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K N_C : ℕ} [NeZero N] {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    {ι : Fin N_C → (Fin N ↪ Fin (2 * K))} (hι : ∀ q q', q ≠ q' → Set.range (ι q) ≠ Set.range (ι q'))
    {C : Matrix (Fin N_C) (Fin N_C) ℂ} (hC : C ∈ Matrix.unitaryGroup (Fin N_C) ℂ)
    (k l : Fin N_C) :
    ∑ b : Fin K, bTensor μR μS (ciBasisFn (spinOrbital φ α β) ι C) φ k l b b =
      if k = l then (N : ℂ) else 0 := by
  rw [sum_diag_bTensor_eq_mul_conjTranspose hφ hS hι C k l, show C * Cᴴ = 1 by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hC,
    Matrix.one_apply, mul_ite, mul_one, mul_zero]

/-- Appendix B (`\label{eqn:Btrace}`): trace sum of `bTensor` assuming $L^2$-orthonormality of
the CI basis functions directly (deducing unitarity of `C` via
`ciBasisFn_isOrthonormalL2_iff_unitary`). -/
theorem sum_diag_bTensor_eq_of_isOrthonormalL2 {R S : Type*} [MeasurableSpace R]
    [MeasurableSpace S] {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K N_C : ℕ} [NeZero N] {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    {ι : Fin N_C → (Fin N ↪ Fin (2 * K))} (hι : ∀ q q', q ≠ q' → Set.range (ι q) ≠ Set.range (ι q'))
    {C : Matrix (Fin N_C) (Fin N_C) ℂ}
    (hCI : IsOrthonormalL2 (elecProdMeasure μR μS N) (ciBasisFn (spinOrbital φ α β) ι C))
    (k l : Fin N_C) :
    ∑ b : Fin K, bTensor μR μS (ciBasisFn (spinOrbital φ α β) ι C) φ k l b b =
      if k = l then (N : ℂ) else 0 :=
  sum_diag_bTensor_eq hφ hS hι ((ciBasisFn_isOrthonormalL2_iff_unitary
    (spinOrbital_isOrthonormalL2_of_isSpinBasis hφ hS) hι C).mp hCI) k l

/-- Appendix B, Theorem 1 (`\label{constanttrace}`, `\label{eqn:traceQ}`): for any full density
matrix `P` of trace `1`, the 1RDM `rdmOfP (bTensor ...) P` has constant trace `N`. -/
theorem rdmOfP_trace_eq {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K N_C : ℕ} [NeZero N] {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    {ι : Fin N_C → (Fin N ↪ Fin (2 * K))} (hι : ∀ q q', q ≠ q' → Set.range (ι q) ≠ Set.range (ι q'))
    {C : Matrix (Fin N_C) (Fin N_C) ℂ} (hC : C ∈ Matrix.unitaryGroup (Fin N_C) ℂ)
    {P : Matrix (Fin N_C) (Fin N_C) ℂ} (hP : P.trace = 1) :
    (rdmOfP (bTensor μR μS (ciBasisFn (spinOrbital φ α β) ι C) φ) P).trace = (N : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, rdmOfP_apply]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_diag_bTensor_eq hφ hS hι hC]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
  change P.trace * (N : ℂ) = (N : ℂ); rw [hP, one_mul]

/-- Appendix B, Theorem 1 (`\label{constanttrace}`): for any normalized CI wave function
(`star a ⬝ᵥ a = 1`), the 1RDM `rdmMatrix` has constant trace `N`. -/
theorem rdmMatrix_trace_eq {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {μR : Measure R} {μS : Measure S} [SigmaFinite μR] [SigmaFinite μS]
    {N K N_C : ℕ} [NeZero N] {φ : Fin K → R → ℂ} {α β : S → ℂ}
    (hφ : IsOrthonormalL2 μR φ) (hS : IsSpinBasis μS α β)
    {ι : Fin N_C → (Fin N ↪ Fin (2 * K))} (hι : ∀ q q', q ≠ q' → Set.range (ι q) ≠ Set.range (ι q'))
    {C : Matrix (Fin N_C) (Fin N_C) ℂ} (hC : C ∈ Matrix.unitaryGroup (Fin N_C) ℂ)
    {a : Fin N_C → ℂ} (ha : star a ⬝ᵥ a = 1) :
    (rdmMatrix μR μS (ciWavefn (ciBasisFn (spinOrbital φ α β) ι C) a) φ).trace = (N : ℂ) := by
  rw [rdmMatrix_eq_rdmOfP_ciBasisFn hφ hS ι C a]; refine rdmOfP_trace_eq hφ hS hι hC ?_
  simpa only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply,
    mul_comm] using ha

end ConstantTrace

end Papers.arxiv_2403_15596
