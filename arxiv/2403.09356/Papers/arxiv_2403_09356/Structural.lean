module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongtong Li, Guohuan Qiu, "Very weak
   solutions of the Dirichlet problem for 2-Hessian equation", arXiv:2403.09356,
   https://arxiv.org/abs/2403.09356, DOI: https://doi.org/10.1016/j.jde.2025.113577. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09356.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Linear Operator L and Structural Equivalences

Distributional calculus for the second-order matrix operator `L`, classical-to-very-weak
equivalence for `\sigma_2(\nabla^2 v) = f`, and the convex-integration reduction to `-L(A) = f`
and `A = \frac{1}{2}\nabla v \otimes \nabla v + \mathrm{sym}\,\nabla w`.

## Main declarations

* `Papers.«arxiv-2403.09356».linearOpL`, `Papers.«arxiv-2403.09356».linearOpL_def`,
  `Papers.«arxiv-2403.09356».linearOpL_apply`: the second-order linear differential operator
  `L(A) = \sum_{i,j} (\partial_{ii} A_{jj} + \partial_{jj} A_{ii} - 2 \partial_{ij} A_{ij})`.
* `Papers.«arxiv-2403.09356».SolvesLinearOpLWeak`,
  `Papers.«arxiv-2403.09356».solvesLinearOpLWeak_iff`: distributional formulation of `-L(A) = f`
  on `\Omega`.
* `Papers.«arxiv-2403.09356».divergence_free_sigma2Coeff_of_contDiffAt`,
  `Papers.«arxiv-2403.09356».divergence_free_sigma2Coeff`,
  `Papers.«arxiv-2403.09356».integral_sigma2Coeff_mul_symGrad_eq_zero`: divergence-free property of
  the cofactor tensor `\sigma_2^{ij}(\nabla^2 \phi)` and distributional annihilation
  `L(\mathrm{sym}\,\nabla w) = 0`.
* `Papers.«arxiv-2403.09356».isVeryWeakSolution_of_contDiffOn_two`: every classical `C^2(\Omega)`
  solution of `\sigma_2(\nabla^2 v) = f` is a very weak solution on `\Omega`.
* `Papers.«arxiv-2403.09356».linearOpL_smul_one`,
  `Papers.«arxiv-2403.09356».solvesLinearOpLWeak_smul_one`,
  `Papers.«arxiv-2403.09356».solvesLinearOpLWeak_smul_one_add_half_gradOuter`,
  `Papers.«arxiv-2403.09356».isVeryWeakSolution_of_solvesLinearOpLWeak_and_decomp`: identity
  `L(\psi I) = 2(n - 1)\Delta\psi`, weak potential solvers, and the structural equivalence
  reducing `\sigma_2(\nabla^2 v) = f` to `-L(A) = f` and
  `A = \frac{1}{2}\nabla v \otimes \nabla v + \mathrm{sym}\,\nabla w`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.09356`):

* Section 2.1 (`\label{div1}`–`\label{div3}`) —
  `Papers.«arxiv-2403.09356».isVeryWeakSolution_of_contDiffOn_two`.
* Section 3 (`\label{defL}`, `\label{2}`, `\label{4}`, and Part one) —
  `Papers.«arxiv-2403.09356».linearOpL`, `Papers.«arxiv-2403.09356».SolvesLinearOpLWeak`,
  `Papers.«arxiv-2403.09356».divergence_free_sigma2Coeff`,
  `Papers.«arxiv-2403.09356».integral_sigma2Coeff_mul_symGrad_eq_zero`,
  `Papers.«arxiv-2403.09356».linearOpL_smul_one`,
  `Papers.«arxiv-2403.09356».solvesLinearOpLWeak_smul_one`,
  `Papers.«arxiv-2403.09356».solvesLinearOpLWeak_smul_one_add_half_gradOuter`,
  `Papers.«arxiv-2403.09356».isVeryWeakSolution_of_solvesLinearOpLWeak_and_decomp`.

## Formalization notes

See `Papers/arxiv_2403_09356/BoundaryObstruction.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_09356

open MeasureTheory TopologicalSpace
open scoped Distributions ContDiff NNReal Laplacian Topology Convolution

section LinearOperatorL

variable {n : ℕ}

/-- The second-order linear differential operator
`L(A) = \sum_{i,j} (\partial_{ii} A_{jj} + \partial_{jj} A_{ii} - 2 \partial_{ij} A_{ij})`
acting on matrix-valued maps `A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ`. -/
def linearOpL (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    (secondPartialDeriv i i (fun y ↦ A y j j) x +
      secondPartialDeriv j j (fun y ↦ A y i i) x -
      2 * secondPartialDeriv i j (fun y ↦ A y i j) x)

/-- Definitional formula for `linearOpL`. -/
theorem linearOpL_def (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    linearOpL A = fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
      (secondPartialDeriv i i (fun y ↦ A y j j) x +
        secondPartialDeriv j j (fun y ↦ A y i i) x -
        2 * secondPartialDeriv i j (fun y ↦ A y i j) x) := by
  unfold linearOpL; rfl

/-- Pointwise evaluation of `linearOpL`. -/
theorem linearOpL_apply (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    linearOpL A x = ∑ i : Fin n, ∑ j : Fin n,
      (secondPartialDeriv i i (fun y ↦ A y j j) x +
        secondPartialDeriv j j (fun y ↦ A y i i) x -
        2 * secondPartialDeriv i j (fun y ↦ A y i j) x) := by
  unfold linearOpL; rfl

/-- Distributional formulation of `-L(A) = f` on `\Omega`:
`-2 \sum_{i,j} \int_\Omega \sigma_2^{ij}(\nabla^2 \phi) A_{ij} = \int_\Omega f \phi`
for all `\phi \in C_c^\infty(\Omega)`. -/
def SolvesLinearOpLWeak (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ φ : 𝓓(Ω, ℝ),
    -2 * ∑ i : Fin n, ∑ j : Fin n,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), sigma2Coeff φ x i j * A x i j =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x * φ x

/-- Characterization of `SolvesLinearOpLWeak`. -/
theorem solvesLinearOpLWeak_iff (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    SolvesLinearOpLWeak Ω f A ↔
      ∀ φ : 𝓓(Ω, ℝ),
        -2 * ∑ i : Fin n, ∑ j : Fin n,
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), sigma2Coeff φ x i j * A x i j =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x * φ x := by
  rw [SolvesLinearOpLWeak]

private lemma thirdDeriv_apply_comm_left {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 3 g x)
    (a b c : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x a b c =
      fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x b a c := by
  have hg' : ContDiffAt ℝ 2 (fderiv ℝ g) x := hg.fderiv_right (m := 2) (by norm_num)
  have hsymm := (hg'.isSymmSndFDerivAt (by simp)).eq a b
  exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L c) hsymm

private lemma partialDeriv_secondPartialDeriv_eq {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 3 g x) (i a b : Fin n) :
    partialDeriv i (fun y ↦ secondPartialDeriv a b g y) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
  have hD2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ g)) x :=
    ((hg.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  rw [partialDeriv_apply]
  simp_rw [secondPartialDeriv_apply]
  exact TauCeti.fderiv_clm_apply_const_apply₂ hD2 (EuclideanSpace.single a 1)
    (EuclideanSpace.single b 1) (EuclideanSpace.single i 1)

/-- For any `C^3` function at `x`, the cofactor tensor `\sigma_2^{ij}(\nabla^2 \phi)` is
divergence-free: `\sum_i \partial_i \sigma_2^{ij}(\nabla^2 \phi)(x) = 0`. -/
theorem divergence_free_sigma2Coeff_of_contDiffAt {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 3 φ x) (j : Fin n) :
    ∑ i : Fin n, partialDeriv i (fun y ↦ sigma2Coeff φ y i j) x = 0 := by
  have hD2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ φ)) x :=
    (hφ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hsec_cont : ∀ a b : Fin n, ContDiffAt ℝ 1 (secondPartialDeriv a b φ) x := by
    intro a b
    rw [secondPartialDeriv_def]
    exact (hD2.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hsec_diff : ∀ a b : Fin n, DifferentiableAt ℝ (secondPartialDeriv a b φ) x :=
    fun a b ↦ (hsec_cont a b).differentiableAt one_ne_zero
  have hΔ_diff : DifferentiableAt ℝ (Δ φ) x := by
    have hsum : Δ φ = fun y ↦ ∑ k : Fin n, secondPartialDeriv k k φ y :=
      funext (laplacian_eq_sum_secondPartialDeriv φ)
    rw [hsum]
    exact (ContDiffAt.sum fun k _ ↦ hsec_cont k k).differentiableAt one_ne_zero
  have hterm : ∀ i : Fin n,
      partialDeriv i (fun y ↦ sigma2Coeff φ y i j) x =
        (if i = j then partialDeriv i (Δ φ) x else 0) -
          partialDeriv i (fun y ↦ secondPartialDeriv i j φ y) x := by
    intro i
    by_cases hij : i = j
    · subst hij
      have heq : (fun y ↦ sigma2Coeff φ y i i) = Δ φ - secondPartialDeriv i i φ := by
        ext y
        simp only [sigma2Coeff_apply, Pi.sub_apply, ite_true, mul_one]
      rw [heq, partialDeriv_sub i hΔ_diff (hsec_diff i i)]
      simp only [ite_true]
    · have heq : (fun y ↦ sigma2Coeff φ y i j) = -secondPartialDeriv i j φ := by
        ext y
        simp only [sigma2Coeff_apply, Pi.neg_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij,
          mul_zero, zero_sub]
      rw [heq, partialDeriv_neg]
      simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hij, zero_sub]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  have hΔ_deriv : partialDeriv j (Δ φ) x =
      ∑ i : Fin n, partialDeriv j (fun y ↦ secondPartialDeriv i i φ y) x := by
    have hsum : Δ φ = fun y ↦ ∑ i : Fin n, secondPartialDeriv i i φ y :=
      funext (laplacian_eq_sum_secondPartialDeriv φ)
    simp only [partialDeriv_apply, hsum]
    have hd : HasFDerivAt (fun y ↦ ∑ i : Fin n, secondPartialDeriv i i φ y)
        (∑ i : Fin n, fderiv ℝ (secondPartialDeriv i i φ) x) x :=
      HasFDerivAt.fun_sum fun i _ ↦ (hsec_diff i i).hasFDerivAt
    rw [hd.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [hΔ_deriv, sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDeriv_secondPartialDeriv_eq hφ j i i, partialDeriv_secondPartialDeriv_eq hφ i i j]
  rw [thirdDeriv_apply_comm_left hφ,
    TauCeti.fderiv_fderiv_fderiv_apply_comm hφ (by norm_num)]

/-- The cofactor tensor `\sigma_2^{ij}(\nabla^2 \phi)` of a test function
`\phi \in \mathcal{D}(\Omega)` is divergence-free:
`\sum_i \partial_i \sigma_2^{ij}(\nabla^2 \phi)(x) = 0`. -/
theorem divergence_free_sigma2Coeff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(Ω, ℝ)) (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, partialDeriv i (fun y ↦ sigma2Coeff φ y i j) x = 0 :=
  divergence_free_sigma2Coeff_of_contDiffAt
    ((φ.contDiff.of_le (by simp)).contDiffAt (x := x)) j

private lemma setIntegral_mul_eq_integral_of_tsupport_subset
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {ψ g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψΩ : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ψ x * g x = ∫ x, ψ x * g x := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hψΩ hmem), zero_mul]

private lemma integrableOn_mul_of_hasCompactSupport {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {ψ g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_c : Continuous ψ) (hψ_s : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hg : ContinuousOn g (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IntegrableOn (fun x ↦ ψ x * g x) (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
  ((hg.locallyIntegrableOn Ω.isOpen.measurableSet).integrable_smul_left_of_hasCompactSupport
    hψ_c hψ_s hψ_sub).integrableOn

private lemma setIntegral_mul_partialDeriv_eq_neg {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {ψ u : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hu : ContDiffOn ℝ 1 u (Ω : Set (EuclideanSpace ℝ (Fin n)))) (i : Fin n) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ψ x * partialDeriv i u x =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), partialDeriv i ψ x * u x := by
  have hu_cont : ContinuousOn u (Ω : Set _) := hu.continuousOn
  have hdu_cont : ContinuousOn (partialDeriv i u) (Ω : Set _) :=
    continuousOn_partialDeriv Ω.isOpen hu i
  have h1 : Integrable (fun x ↦ ψ x * partialDeriv i u x) volume :=
    (hdu_cont.locallyIntegrableOn Ω.isOpen.measurableSet).integrable_smul_left_of_hasCompactSupport
      hψ.continuous hψc hψΩ
  have h2 : Integrable (fun x ↦ partialDeriv i ψ x * u x) volume :=
    (hu_cont.locallyIntegrableOn Ω.isOpen.measurableSet).integrable_smul_left_of_hasCompactSupport
      (contDiff_partialDeriv (m := 0) (hψ.of_le (by norm_num)) i).continuous
      (hψc.of_isClosed_subset (isClosed_tsupport _) (tsupport_partialDeriv_subset i ψ))
      ((tsupport_partialDeriv_subset i ψ).trans hψΩ)
  have h3 : Integrable (fun x ↦ ψ x * u x) volume :=
    (hu_cont.locallyIntegrableOn Ω.isOpen.measurableSet).integrable_smul_left_of_hasCompactSupport
      hψ.continuous hψc hψΩ
  simp_rw [partialDeriv_apply] at h1 h2
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (v := EuclideanSpace.single i 1) h2 h1 h3
    (fun x _ ↦ hψ.differentiable one_ne_zero x)
    (fun x hx ↦ (hu.differentiableOn one_ne_zero).differentiableAt
      (Ω.isOpen.mem_nhds (hψΩ hx)))
  rw [setIntegral_mul_eq_integral_of_tsupport_subset hψΩ,
    setIntegral_mul_eq_integral_of_tsupport_subset ((tsupport_partialDeriv_subset i ψ).trans hψΩ)]
  simpa only [partialDeriv_apply] using hibp

private lemma contDiff_sigma2Coeff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(Ω, ℝ)) (i j : Fin n) :
    ContDiff ℝ 1 (fun x ↦ sigma2Coeff φ x i j) := by
  have hΔ : ContDiff ℝ 1 (Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ)) :=
    φ.contDiff.laplacian (m := 1) (by simp)
  have hsec : ContDiff ℝ 1 (secondPartialDeriv i j (φ : EuclideanSpace ℝ (Fin n) → ℝ)) :=
    contDiff_secondPartialDeriv (m := 1) (φ.contDiff.of_le (by simp)) i j
  simp_rw [sigma2Coeff_apply]
  exact (hΔ.mul contDiff_const).sub hsec

private lemma hasCompactSupport_sigma2Coeff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(Ω, ℝ)) (i j : Fin n) :
    HasCompactSupport (fun x ↦ sigma2Coeff φ x i j) :=
  φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_sigma2Coeff_subset (φ : _ → ℝ) i j)

private lemma integrable_sigma2Coeff_mul {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(Ω, ℝ)) (i j : Fin n) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContinuousOn g (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IntegrableOn (fun x ↦ sigma2Coeff φ x i j * g x)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
  integrableOn_mul_of_hasCompactSupport (contDiff_sigma2Coeff φ i j).continuous
    (hasCompactSupport_sigma2Coeff φ i j)
    ((tsupport_sigma2Coeff_subset (φ : _ → ℝ) i j).trans φ.tsupport_subset) hg

private lemma integrableOn_partialDeriv_testFun_mul {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(Ω, ℝ)) (i : Fin n) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContinuousOn g (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IntegrableOn (fun x ↦ partialDeriv i (φ : _ → ℝ) x * g x)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
  integrableOn_mul_of_hasCompactSupport
    (contDiff_partialDeriv (m := 0) (φ.contDiff.of_le (by simp)) i).continuous
    (φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_partialDeriv_subset i _))
    ((tsupport_partialDeriv_subset i _).trans φ.tsupport_subset) hg

private lemma integrableOn_secondPartialDeriv_testFun_mul {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(Ω, ℝ)) (i j : Fin n) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContinuousOn g (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IntegrableOn (fun x ↦ secondPartialDeriv i j (φ : _ → ℝ) x * g x)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
  integrableOn_mul_of_hasCompactSupport
    (contDiff_secondPartialDeriv (m := 0) (φ.contDiff.of_le (by simp)) i j).continuous
    (φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_secondPartialDeriv_subset i j _))
    ((tsupport_secondPartialDeriv_subset i j _).trans φ.tsupport_subset) hg

private lemma integrableOn_mul_testFun {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(Ω, ℝ)) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContinuousOn g (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IntegrableOn (fun x ↦ g x * φ x) (Ω : Set (EuclideanSpace ℝ (Fin n))) volume := by
  simpa only [mul_comm (φ _)] using
    integrableOn_mul_of_hasCompactSupport φ.continuous φ.hasCompactSupport φ.tsupport_subset hg

/-- Testing the divergence-free cofactor tensor `\sigma_2^{ij}(\nabla^2 \phi)` against any
symmetric gradient `\mathrm{sym}\,\nabla w` of a `C^1(\Omega)` vector field vanishes identically. -/
theorem integral_sigma2Coeff_mul_symGrad_eq_zero {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffOn ℝ 1 w (Ω : Set (EuclideanSpace ℝ (Fin n)))) (φ : 𝓓(Ω, ℝ)) :
    ∑ i : Fin n, ∑ j : Fin n,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          sigma2Coeff φ x i j * symGrad w x i j = 0 := by
  have hw_comp : ∀ k : Fin n,
      ContDiffOn ℝ 1 (fun y ↦ w y k) (Ω : Set (EuclideanSpace ℝ (Fin n))) := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn hw
  have hpart_cont : ∀ i j : Fin n,
      ContinuousOn (fun x ↦ partialDeriv i (fun y ↦ w y j) x)
        (Ω : Set (EuclideanSpace ℝ (Fin n))) := fun i j ↦
    continuousOn_partialDeriv Ω.isOpen (hw_comp j) i
  have hsymm : ∀ x i j, sigma2Coeff φ x i j = sigma2Coeff φ x j i := fun x i j ↦
    sigma2Coeff_symm ((φ.contDiff.of_le (by simp)).contDiffAt (x := x)) i j
  have hsplit : ∀ i j : Fin n,
      ∫ x in (Ω : Set _), sigma2Coeff φ x i j * symGrad w x i j =
        (1 / 2 : ℝ) * (∫ x in (Ω : Set _),
          sigma2Coeff φ x i j * partialDeriv i (fun y ↦ w y j) x) +
        (1 / 2 : ℝ) * (∫ x in (Ω : Set _),
          sigma2Coeff φ x j i * partialDeriv j (fun y ↦ w y i) x) := by
    intro i j
    have hint1 := integrable_sigma2Coeff_mul φ i j (hpart_cont i j)
    have hint2 := integrable_sigma2Coeff_mul φ j i (hpart_cont j i)
    have hpt : ∀ x, sigma2Coeff φ x i j * symGrad w x i j =
        (1 / 2 : ℝ) * (sigma2Coeff φ x i j * partialDeriv i (fun y ↦ w y j) x) +
        (1 / 2 : ℝ) * (sigma2Coeff φ x j i * partialDeriv j (fun y ↦ w y i) x) := by
      intro x
      simp only [symGrad_apply, partialDeriv_apply]
      rw [← hsymm x i j]
      ring
    simp_rw [hpt]
    rw [integral_add (hint1.const_mul (1 / 2 : ℝ)) (hint2.const_mul (1 / 2 : ℝ)),
      integral_const_mul, integral_const_mul]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : ∑ i : Fin n, ∑ j : Fin n,
      (1 / 2 : ℝ) * (∫ x in (Ω : Set _),
        sigma2Coeff φ x j i * partialDeriv j (fun y ↦ w y i) x) =
      ∑ i : Fin n, ∑ j : Fin n,
        (1 / 2 : ℝ) * (∫ x in (Ω : Set _),
          sigma2Coeff φ x i j * partialDeriv i (fun y ↦ w y j) x) :=
    Finset.sum_comm
  rw [hswap, ← two_mul]
  have hsingle : ∀ j : Fin n,
      ∑ i : Fin n, ∫ x in (Ω : Set _),
        sigma2Coeff φ x i j * partialDeriv i (fun y ↦ w y j) x = 0 := by
    intro j
    have hibp : ∀ i : Fin n,
        ∫ x in (Ω : Set _), sigma2Coeff φ x i j * partialDeriv i (fun y ↦ w y j) x =
          -∫ x in (Ω : Set _),
            partialDeriv i (fun y ↦ sigma2Coeff φ y i j) x * w x j := fun i ↦
      setIntegral_mul_partialDeriv_eq_neg
        (contDiff_sigma2Coeff φ i j)
        (hasCompactSupport_sigma2Coeff φ i j)
        ((tsupport_sigma2Coeff_subset (φ : _ → ℝ) i j).trans φ.tsupport_subset)
        (hw_comp j) i
    simp_rw [hibp, Finset.sum_neg_distrib, neg_eq_zero]
    have hint_div : ∀ i : Fin n,
        IntegrableOn (fun x ↦ partialDeriv i (fun y ↦ sigma2Coeff φ y i j) x * w x j)
          (Ω : Set _) volume := fun i ↦
      integrableOn_mul_of_hasCompactSupport
        (contDiff_partialDeriv (m := 0) ((contDiff_sigma2Coeff φ i j).of_le (by norm_num))
          i).continuous
        ((hasCompactSupport_sigma2Coeff φ i j).of_isClosed_subset (isClosed_tsupport _)
          (tsupport_partialDeriv_subset i _))
        ((tsupport_partialDeriv_subset i _).trans
          ((tsupport_sigma2Coeff_subset (φ : _ → ℝ) i j).trans φ.tsupport_subset))
        (hw_comp j).continuousOn
    rw [← integral_finsetSum _ fun i _ ↦ hint_div i]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
    simp only [← Finset.sum_mul, divergence_free_sigma2Coeff φ j x, zero_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hsingle, mul_zero, Finset.sum_const_zero]

private lemma partialDeriv_half_sq_partialDeriv {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiffOn ℝ 3 v (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) (i j : Fin n) :
    partialDeriv i (fun y ↦ (1 / 2 : ℝ) * (partialDeriv j v y) ^ 2) x =
      partialDeriv j v x * secondPartialDeriv i j v x := by
  have hx3 : ContDiffAt ℝ 3 v x := hv.contDiffAt (Ω.isOpen.mem_nhds hx)
  have hD2v : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hx3.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hvj_diff : DifferentiableAt ℝ (partialDeriv j v) x :=
    ((contDiffOn_partialDeriv (m := 1) Ω.isOpen (hv.of_le (by norm_num)) j).differentiableOn
      one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)
  have hsq_eq : (fun y ↦ (1 / 2 : ℝ) * (partialDeriv j v y) ^ 2) =
      (1 / 2 : ℝ) • (fun y ↦ partialDeriv j v y * partialDeriv j v y) := by
    ext y
    simp [sq]
  rw [hsq_eq, partialDeriv_smul, partialDeriv_mul i hvj_diff hvj_diff,
    ← secondPartialDeriv_eq_partialDeriv hD2v i j]
  ring

private lemma integral_partialDeriv_partialDeriv_mul_half_sq {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(Ω, ℝ)) (v : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n) :
    ∫ x in (Ω : Set _),
        partialDeriv i (partialDeriv i (φ : _ → ℝ)) x *
          ((1 / 2 : ℝ) * (partialDeriv j v x) ^ 2) =
      (1 / 2 : ℝ) * ∫ x in (Ω : Set _),
        secondPartialDeriv i i (φ : _ → ℝ) x * (partialDeriv j v x) ^ 2 := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
  have hD2φ : DifferentiableAt ℝ (fderiv ℝ (φ : _ → ℝ)) x :=
    (φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
  rw [← secondPartialDeriv_eq_partialDeriv hD2φ i i]
  ring

private lemma integral_sigma2Coeff_mul_partialDeriv_eq_of_contDiffOn_three
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiffOn ℝ 3 v (Ω : Set (EuclideanSpace ℝ (Fin n)))) (φ : 𝓓(Ω, ℝ)) :
    -∑ i : Fin n, ∑ j : Fin n,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          sigma2Coeff φ x i j * partialDeriv i v x * partialDeriv j v x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), sigma2 v x * φ x := by
  have hv1 : ContDiffOn ℝ 1 v (Ω : Set _) := hv.of_le (by norm_num)
  have hv2 : ContDiffOn ℝ 2 v (Ω : Set _) := hv.of_le (by norm_num)
  have hv_partial_c1 : ∀ k : Fin n, ContDiffOn ℝ 1 (partialDeriv k v) (Ω : Set _) := fun k ↦
    contDiffOn_partialDeriv (m := 1) Ω.isOpen (hv.of_le (by norm_num)) k
  have hv_sec1 : ∀ a b : Fin n, ContDiffOn ℝ 1 (secondPartialDeriv a b v) (Ω : Set _) := fun a b ↦
    contDiffOn_secondPartialDeriv (m := 1) Ω.isOpen (hv.of_le (by norm_num)) a b
  have hprod_c1 : ∀ i a b : Fin n,
      ContDiffOn ℝ 1 (fun y ↦ partialDeriv i v y * secondPartialDeriv a b v y) (Ω : Set _) :=
    fun i a b ↦ (hv_partial_c1 i).mul (hv_sec1 a b)
  have hsq_c1 : ∀ i : Fin n,
      ContDiffOn ℝ 1 (fun y ↦ (1 / 2 : ℝ) * (partialDeriv i v y) ^ 2) (Ω : Set _) := fun i ↦
    contDiffOn_const.mul ((hv_partial_c1 i).pow 2)
  have hD2v : ∀ x ∈ (Ω : Set _), DifferentiableAt ℝ (fderiv ℝ v) x := fun x hx ↦
    ((hv.contDiffAt (Ω.isOpen.mem_nhds hx)).fderiv_right (m := 2)
      (by norm_num)).differentiableAt (by norm_num)
  have hpt_div : ∀ x ∈ (Ω : Set _), ∀ i j : Fin n,
      secondPartialDeriv i i v x * secondPartialDeriv j j v x -
          (secondPartialDeriv i j v x) ^ 2 =
        partialDeriv i (fun y ↦ partialDeriv i v y * secondPartialDeriv j j v y) x -
          partialDeriv j (fun y ↦ partialDeriv i v y * secondPartialDeriv i j v y) x := by
    intro x hx i j
    have hx3 : ContDiffAt ℝ 3 v x := hv.contDiffAt (Ω.isOpen.mem_nhds hx)
    have hpi : DifferentiableAt ℝ (partialDeriv i v) x :=
      ((hv_partial_c1 i).differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)
    have hpjj : DifferentiableAt ℝ (secondPartialDeriv j j v) x :=
      ((hv_sec1 j j).differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)
    have hpij : DifferentiableAt ℝ (secondPartialDeriv i j v) x :=
      ((hv_sec1 i j).differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)
    rw [partialDeriv_mul i hpi hpjj, partialDeriv_mul j hpi hpij,
      ← secondPartialDeriv_eq_partialDeriv (hD2v x hx) i i,
      ← secondPartialDeriv_eq_partialDeriv (hD2v x hx) j i,
      secondPartialDeriv_comm (hx3.of_le (by norm_num)) j i,
      partialDeriv_secondPartialDeriv_eq hx3 i j j,
      partialDeriv_secondPartialDeriv_eq hx3 j i j,
      thirdDeriv_apply_comm_left hx3]
    ring
  have hstep1 : ∀ i j : Fin n,
      ∫ x in (Ω : Set _),
          (secondPartialDeriv i i v x * secondPartialDeriv j j v x -
            (secondPartialDeriv i j v x) ^ 2) * φ x =
        -(∫ x in (Ω : Set _),
            partialDeriv i (φ : _ → ℝ) x *
              (partialDeriv i v x * secondPartialDeriv j j v x)) +
          (∫ x in (Ω : Set _),
            partialDeriv j (φ : _ → ℝ) x *
              (partialDeriv i v x * secondPartialDeriv i j v x)) := by
    intro i j
    have hcongr : ∫ x in (Ω : Set _),
          (secondPartialDeriv i i v x * secondPartialDeriv j j v x -
            (secondPartialDeriv i j v x) ^ 2) * φ x =
        (∫ x in (Ω : Set _),
          φ x * partialDeriv i (fun y ↦ partialDeriv i v y * secondPartialDeriv j j v y) x) -
        (∫ x in (Ω : Set _),
          φ x * partialDeriv j (fun y ↦ partialDeriv i v y * secondPartialDeriv i j v y) x) := by
      have hint_a := integrableOn_mul_of_hasCompactSupport φ.continuous φ.hasCompactSupport
        φ.tsupport_subset (continuousOn_partialDeriv Ω.isOpen (hprod_c1 i j j) i)
      have hint_b := integrableOn_mul_of_hasCompactSupport φ.continuous φ.hasCompactSupport
        φ.tsupport_subset (continuousOn_partialDeriv Ω.isOpen (hprod_c1 i i j) j)
      rw [← integral_sub hint_a hint_b]
      refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
      rw [hpt_div x hx i j]
      ring
    rw [hcongr,
      setIntegral_mul_partialDeriv_eq_neg (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
        φ.tsupport_subset (hprod_c1 i j j) i,
      setIntegral_mul_partialDeriv_eq_neg (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
        φ.tsupport_subset (hprod_c1 i i j) j]
    ring
  have hstep2a : ∀ i j : Fin n,
      -(∫ x in (Ω : Set _),
          partialDeriv i (φ : _ → ℝ) x * (partialDeriv i v x * secondPartialDeriv j j v x)) =
        (∫ x in (Ω : Set _),
          secondPartialDeriv i j (φ : _ → ℝ) x * partialDeriv i v x * partialDeriv j v x) -
        (1 / 2 : ℝ) * (∫ x in (Ω : Set _),
          secondPartialDeriv i i (φ : _ → ℝ) x * (partialDeriv j v x) ^ 2) := by
    intro i j
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ partialDeriv i (φ : _ → ℝ) y * partialDeriv i v y
    have hψ_cont : ContDiffOn ℝ 1 ψ (Ω : Set _) :=
      ((contDiff_partialDeriv (m := 1) (φ.contDiff.of_le (by simp)) i).contDiffOn).mul
        (hv_partial_c1 i)
    have hψ_supp : HasCompactSupport ψ :=
      HasCompactSupport.mul_right (φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_partialDeriv_subset i _))
    have hψ_sub : tsupport ψ ⊆ (Ω : Set _) :=
      tsupport_mul_subset_left.trans ((tsupport_partialDeriv_subset i _).trans φ.tsupport_subset)
    have hψ_full : ContDiff ℝ 1 ψ := by
      refine contDiff_of_contDiffOn_union_of_isOpen hψ_cont
        ((contDiffOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_) ?_ Ω.isOpen
        (isClosed_tsupport ψ).isOpen_compl
      · exact image_eq_zero_of_notMem_tsupport hx
      · exact Set.eq_univ_of_forall fun x ↦ (em (x ∈ tsupport ψ)).imp (hψ_sub ·) id
    have hibp1 := setIntegral_mul_partialDeriv_eq_neg hψ_full hψ_supp hψ_sub
      (hv_partial_c1 j) j
    have hleft : -(∫ x in (Ω : Set _),
          partialDeriv i (φ : _ → ℝ) x * (partialDeriv i v x * secondPartialDeriv j j v x)) =
        ∫ x in (Ω : Set _), partialDeriv j ψ x * partialDeriv j v x := by
      have heq : ∫ x in (Ω : Set _),
            partialDeriv i (φ : _ → ℝ) x * (partialDeriv i v x * secondPartialDeriv j j v x) =
          ∫ x in (Ω : Set _), ψ x * partialDeriv j (partialDeriv j v) x := by
        refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
        simp only [ψ, secondPartialDeriv_eq_partialDeriv (hD2v x hx) j j]
        ring
      rw [heq, hibp1, neg_neg]
    have hderiv_ψ : ∀ x ∈ (Ω : Set _),
        partialDeriv j ψ x * partialDeriv j v x =
          secondPartialDeriv j i (φ : _ → ℝ) x * partialDeriv i v x * partialDeriv j v x +
            partialDeriv i (φ : _ → ℝ) x *
              partialDeriv i (fun y ↦ (1 / 2 : ℝ) * (partialDeriv j v y) ^ 2) x := by
      intro x hx
      have hφi_diff : DifferentiableAt ℝ (partialDeriv i (φ : _ → ℝ)) x :=
        (contDiff_partialDeriv (m := 1) (φ.contDiff.of_le (by simp)) i).differentiable one_ne_zero x
      have hvi_diff : DifferentiableAt ℝ (partialDeriv i v) x :=
        ((hv_partial_c1 i).differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)
      have hx3 : ContDiffAt ℝ 3 v x := hv.contDiffAt (Ω.isOpen.mem_nhds hx)
      have hD2φ : DifferentiableAt ℝ (fderiv ℝ (φ : _ → ℝ)) x :=
        (φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
      have hdψ : partialDeriv j ψ x =
          secondPartialDeriv j i (φ : _ → ℝ) x * partialDeriv i v x +
            partialDeriv i (φ : _ → ℝ) x * secondPartialDeriv j i v x := by
        change partialDeriv j (fun y ↦ partialDeriv i (φ : _ → ℝ) y * partialDeriv i v y) x = _
        rw [partialDeriv_mul j hφi_diff hvi_diff,
          ← secondPartialDeriv_eq_partialDeriv hD2φ j i,
          ← secondPartialDeriv_eq_partialDeriv (hD2v x hx) j i]
      rw [hdψ, partialDeriv_half_sq_partialDeriv hv hx i j,
        secondPartialDeriv_comm (hx3.of_le (by norm_num)) i j]
      ring
    have hint_A : IntegrableOn
        (fun x ↦ secondPartialDeriv j i (φ : _ → ℝ) x * partialDeriv i v x * partialDeriv j v x)
        (Ω : Set _) volume := by
      simpa only [Pi.mul_apply, mul_assoc] using integrableOn_secondPartialDeriv_testFun_mul φ j i
        ((continuousOn_partialDeriv Ω.isOpen hv1 i).mul (continuousOn_partialDeriv Ω.isOpen hv1 j))
    have hint_B : IntegrableOn
        (fun x ↦ partialDeriv i (φ : _ → ℝ) x *
          partialDeriv i (fun y ↦ (1 / 2 : ℝ) * (partialDeriv j v y) ^ 2) x)
        (Ω : Set _) volume :=
      integrableOn_partialDeriv_testFun_mul φ i (continuousOn_partialDeriv Ω.isOpen (hsq_c1 j) i)
    rw [hleft, setIntegral_congr_fun Ω.isOpen.measurableSet hderiv_ψ, integral_add hint_A hint_B]
    have hibp2 := setIntegral_mul_partialDeriv_eq_neg
      (contDiff_partialDeriv (m := 1) (φ.contDiff.of_le (by simp)) i)
      (φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_partialDeriv_subset i _))
      ((tsupport_partialDeriv_subset i _).trans φ.tsupport_subset)
      (hsq_c1 j) i
    have hterm1 : ∫ x in (Ω : Set _),
          secondPartialDeriv j i (φ : _ → ℝ) x * partialDeriv i v x * partialDeriv j v x =
        ∫ x in (Ω : Set _),
          secondPartialDeriv i j (φ : _ → ℝ) x * partialDeriv i v x * partialDeriv j v x := by
      refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
      rw [secondPartialDeriv_comm ((φ.contDiff.of_le (by simp)).contDiffAt (x := x)) j i]
    rw [hterm1, hibp2, integral_partialDeriv_partialDeriv_mul_half_sq φ v i j]
    ring
  have hstep2b : ∀ i j : Fin n,
      ∫ x in (Ω : Set _),
          partialDeriv j (φ : _ → ℝ) x * (partialDeriv i v x * secondPartialDeriv i j v x) =
        -(1 / 2 : ℝ) * ∫ x in (Ω : Set _),
          secondPartialDeriv j j (φ : _ → ℝ) x * (partialDeriv i v x) ^ 2 := by
    intro i j
    have hcongr : ∫ x in (Ω : Set _),
          partialDeriv j (φ : _ → ℝ) x * (partialDeriv i v x * secondPartialDeriv i j v x) =
        ∫ x in (Ω : Set _),
          partialDeriv j (φ : _ → ℝ) x *
            partialDeriv j (fun y ↦ (1 / 2 : ℝ) * (partialDeriv i v y) ^ 2) x := by
      refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
      have hx3 : ContDiffAt ℝ 3 v x := hv.contDiffAt (Ω.isOpen.mem_nhds hx)
      rw [partialDeriv_half_sq_partialDeriv hv hx j i,
        secondPartialDeriv_comm (hx3.of_le (by norm_num)) j i]
    have hibp := setIntegral_mul_partialDeriv_eq_neg
      (contDiff_partialDeriv (m := 1) (φ.contDiff.of_le (by simp)) j)
      (φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_partialDeriv_subset j _))
      ((tsupport_partialDeriv_subset j _).trans φ.tsupport_subset)
      (hsq_c1 i) j
    rw [hcongr, hibp, integral_partialDeriv_partialDeriv_mul_half_sq φ v j i]
    ring
  have hrhs : ∫ x in (Ω : Set _), sigma2 v x * φ x =
      ∑ i : Fin n, ∑ j : Fin n,
        ∫ x in (Ω : Set _),
          (secondPartialDeriv i i v x * secondPartialDeriv j j v x -
            (secondPartialDeriv i j v x) ^ 2) * φ x := by
    have hint_ij : ∀ i j : Fin n,
        IntegrableOn (fun x ↦ (secondPartialDeriv i i v x * secondPartialDeriv j j v x -
          (secondPartialDeriv i j v x) ^ 2) * φ x) (Ω : Set _) volume := fun i j ↦
      integrableOn_mul_testFun φ
        (((continuousOn_secondPartialDeriv Ω.isOpen hv2 i i).mul
          (continuousOn_secondPartialDeriv Ω.isOpen hv2 j j)).sub
          ((continuousOn_secondPartialDeriv Ω.isOpen hv2 i j).pow 2))
    simp_rw [sigma2_apply, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint_ij i j
  rw [hrhs]
  simp_rw [hstep1, hstep2a, hstep2b, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hint_mixed : ∀ i j : Fin n,
      IntegrableOn (fun x ↦ secondPartialDeriv i j (φ : _ → ℝ) x *
        partialDeriv i v x * partialDeriv j v x) (Ω : Set _) volume := fun i j ↦ by
    simpa only [Pi.mul_apply, mul_assoc] using integrableOn_secondPartialDeriv_testFun_mul φ i j
      ((continuousOn_partialDeriv Ω.isOpen hv1 i).mul (continuousOn_partialDeriv Ω.isOpen hv1 j))
  have hint_diag : ∀ i j : Fin n,
      IntegrableOn (fun x ↦ secondPartialDeriv i i (φ : _ → ℝ) x * (partialDeriv j v x) ^ 2)
        (Ω : Set _) volume := fun i j ↦
    integrableOn_secondPartialDeriv_testFun_mul φ i i
      ((continuousOn_partialDeriv Ω.isOpen hv1 j).pow 2)
  have hlhs : -∑ i : Fin n, ∑ j : Fin n,
        ∫ x in (Ω : Set _), sigma2Coeff φ x i j * partialDeriv i v x * partialDeriv j v x =
      (∑ i : Fin n, ∑ j : Fin n, ∫ x in (Ω : Set _),
        secondPartialDeriv i j (φ : _ → ℝ) x * partialDeriv i v x * partialDeriv j v x) -
      ∑ i : Fin n, ∑ j : Fin n, ∫ x in (Ω : Set _),
        secondPartialDeriv i i (φ : _ → ℝ) x * (partialDeriv j v x) ^ 2 := by
    have hcell : ∀ i j : Fin n,
        ∫ x in (Ω : Set _),
          sigma2Coeff φ x i j * partialDeriv i v x * partialDeriv j v x =
        (if i = j then
          ∫ x in (Ω : Set _), Δ (φ : _ → ℝ) x * (partialDeriv j v x) ^ 2 else 0) -
        (∫ x in (Ω : Set _),
          secondPartialDeriv i j (φ : _ → ℝ) x * partialDeriv i v x * partialDeriv j v x) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        have hcongr : (fun x ↦ sigma2Coeff φ x i i * partialDeriv i v x * partialDeriv i v x) =
            fun x ↦ Δ (φ : _ → ℝ) x * (partialDeriv i v x) ^ 2 -
              secondPartialDeriv i i (φ : _ → ℝ) x * partialDeriv i v x * partialDeriv i v x := by
          ext x
          simp only [sigma2Coeff_apply, ite_true, mul_one]
          ring
        have hint_Δ : IntegrableOn
            (fun x ↦ Δ (φ : _ → ℝ) x * (partialDeriv i v x) ^ 2) (Ω : Set _) volume :=
          integrableOn_mul_of_hasCompactSupport
            ((φ.contDiff.of_le (by simp)).continuous_laplacian)
            φ.hasCompactSupport.laplacian
            ((TauCeti.tsupport_laplacian_subset _).trans φ.tsupport_subset)
            ((continuousOn_partialDeriv Ω.isOpen hv1 i).pow 2)
        rw [hcongr, integral_sub hint_Δ (hint_mixed i i)]
        simp only [ite_true]
      · have hcongr : (fun x ↦ sigma2Coeff φ x i j * partialDeriv i v x * partialDeriv j v x) =
            fun x ↦ -(secondPartialDeriv i j (φ : _ → ℝ) x *
              partialDeriv i v x * partialDeriv j v x) := by
          ext x
          simp only [sigma2Coeff_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij, mul_zero,
            zero_sub]
          ring
        rw [hcongr, integral_neg]
        simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hij, zero_sub]
    simp_rw [hcell, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    have hΔ_sum : ∑ j : Fin n, ∫ x in (Ω : Set _),
          Δ (φ : _ → ℝ) x * (partialDeriv j v x) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, ∫ x in (Ω : Set _),
          secondPartialDeriv i i (φ : _ → ℝ) x * (partialDeriv j v x) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_finsetSum _ fun i _ ↦ hint_diag i j]
      refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
      rw [laplacian_eq_sum_secondPartialDeriv, Finset.sum_mul]
    rw [hΔ_sum]
    ring
  rw [hlhs]
  have hswap2 : ∑ i : Fin n, ∑ j : Fin n, (-(1 / 2 : ℝ) *
      ∫ x in (Ω : Set _), secondPartialDeriv j j (φ : _ → ℝ) x * (partialDeriv i v x) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, -(1 / 2 : ℝ) *
        ∫ x in (Ω : Set _), secondPartialDeriv i i (φ : _ → ℝ) x * (partialDeriv j v x) ^ 2 :=
    Finset.sum_comm
  rw [hswap2]
  simp only [← Finset.mul_sum]
  ring

private lemma integral_sigma2Coeff_mul_partialDeriv_eq_of_contDiffOn_two
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiffOn ℝ 2 v (Ω : Set (EuclideanSpace ℝ (Fin n)))) (φ : 𝓓(Ω, ℝ)) :
    -∑ i : Fin n, ∑ j : Fin n,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          sigma2Coeff φ x i j * partialDeriv i v x * partialDeriv j v x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), sigma2 v x * φ x := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)
  obtain ⟨χ, hχ1, _⟩ := TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞))
    φ.hasCompactSupport.isCompact φ.tsupport_subset
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ χ x * v x
  have hu_contDiff : ContDiff ℝ 2 u := by
    refine contDiff_of_contDiffOn_union_of_isOpen
      (((χ.contDiff.of_le (by simp)).contDiffOn).mul hv)
      ((contDiffOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_) ?_ Ω.isOpen
      (isClosed_tsupport (χ : _ → ℝ)).isOpen_compl
    · simp [u, image_eq_zero_of_notMem_tsupport hx]
    · exact Set.eq_univ_of_forall fun x ↦
        (em (x ∈ tsupport (χ : _ → ℝ))).imp (χ.tsupport_subset ·) id
  have hu_cpt : HasCompactSupport u := χ.hasCompactSupport.mul_right
  obtain ⟨U, hU_open, hKU, hχU⟩ := mem_nhdsSet_iff_exists.mp hχ1
  have hu_eq_v : ∀ x ∈ U, u x = v x := fun x hx ↦ by
    have hχx : χ x = 1 := hχU hx
    dsimp [u]
    rw [hχx, one_mul]
  have hpu_eq : ∀ i x, x ∈ U → partialDeriv i u x = partialDeriv i v x := fun i x hx ↦
    partialDeriv_congr_nhds i <| Filter.eventuallyEq_of_mem (hU_open.mem_nhds hx) hu_eq_v
  have hsu_eq : ∀ i j x, x ∈ U → secondPartialDeriv i j u x = secondPartialDeriv i j v x :=
    fun i j x hx ↦
      secondPartialDeriv_congr_nhds i j <| Filter.eventuallyEq_of_mem (hU_open.mem_nhds hx) hu_eq_v
  have hsig_eq : ∀ x ∈ U, sigma2 u x = sigma2 v x := fun x hx ↦ by
    simp only [sigma2_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsu_eq i i x hx, hsu_eq j j x hx, hsu_eq i j x hx]
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ContDiffBump.shrinking one_pos
  have hρ : Filter.Tendsto (fun m ↦ (ρ m).rOut) Filter.atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  let u_m : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun m ↦
    (ρ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  have hu_m_smooth : ∀ m, ContDiff ℝ ∞ (u_m m) := fun m ↦
    (ρ m).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ m).contDiff_normed hu_contDiff.continuous.locallyIntegrable
  have hid_m : ∀ m,
      -∑ i : Fin n, ∑ j : Fin n,
          ∫ x in (Ω : Set _),
            sigma2Coeff φ x i j * partialDeriv i (u_m m) x * partialDeriv j (u_m m) x =
        ∫ x in (Ω : Set _), sigma2 (u_m m) x * φ x :=
    fun m ↦ integral_sigma2Coeff_mul_partialDeriv_eq_of_contDiffOn_three
      ((hu_m_smooth m).of_le (by simp)).contDiffOn φ
  have hiter_conv : ∀ k : ℕ, k ≤ 2 →
      TendstoUniformly (fun m ↦ iteratedFDeriv ℝ k (u_m m)) (iteratedFDeriv ℝ k u)
        Filter.atTop := by
    intro k hk
    have hcomm : ∀ m, iteratedFDeriv ℝ k (u_m m) =
        (ρ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] iteratedFDeriv ℝ k u :=
      fun m ↦ hu_cpt.iteratedFDeriv_normed_convolution (N := 2) hu_contDiff (ρ m)
        (by exact_mod_cast hk)
    simp_rw [hcomm]
    have huc : UniformContinuous (iteratedFDeriv ℝ k u) :=
      (hu_cpt.iteratedFDeriv k).uniformContinuous_of_continuous
        (hu_contDiff.continuous_iteratedFDeriv (by exact_mod_cast hk))
    exact ContDiffBump.tendstoUniformly_normed_convolution hρ huc
  have hpd_prod_unif : ∀ i j : Fin n,
      TendstoUniformlyOn (fun m x ↦ partialDeriv i (u_m m) x * partialDeriv j (u_m m) x)
        (fun x ↦ partialDeriv i u x * partialDeriv j u x) Filter.atTop
        (tsupport (fun x ↦ sigma2Coeff φ x i j)) := by
    intro i j
    let g₁ : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin n)) ℝ → ℝ :=
      fun L ↦ L ![EuclideanSpace.single i 1] * L ![EuclideanSpace.single j 1]
    have hg₁ : Continuous g₁ :=
      (ContinuousMultilinearMap.apply ℝ _ _ ![EuclideanSpace.single i (1 : ℝ)]).continuous.mul
        (ContinuousMultilinearMap.apply ℝ _ _ ![EuclideanSpace.single j (1 : ℝ)]).continuous
    have hKij_img : IsCompact
        (iteratedFDeriv ℝ 1 u '' tsupport (fun x ↦ sigma2Coeff φ x i j)) :=
      (hasCompactSupport_sigma2Coeff φ i j).isCompact.image
        (hu_contDiff.continuous_iteratedFDeriv (by norm_num))
    have hcomp := hKij_img.comp_tendstoUniformlyOn (fun _ _ ↦ hg₁.continuousAt)
      ((hiter_conv 1 (by norm_num)).tendstoUniformlyOn)
    have heq : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
        g₁ (iteratedFDeriv ℝ 1 w x) = partialDeriv i w x * partialDeriv j w x := fun w x ↦ by
      simp [g₁, partialDeriv_apply, iteratedFDeriv_one_apply]
    simpa only [heq] using hcomp
  have hsig_unif : TendstoUniformlyOn (fun m ↦ sigma2 (u_m m)) (sigma2 u) Filter.atTop K := by
    let g₂ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ → ℝ :=
      fun H ↦ ∑ i : Fin n, ∑ j : Fin n,
        (H ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] *
            H ![EuclideanSpace.single j 1, EuclideanSpace.single j 1] -
          (H ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ^ 2)
    have hg₂ : Continuous g₂ :=
      continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        ((ContinuousMultilinearMap.apply ℝ _ _
            ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)]).continuous.mul
          (ContinuousMultilinearMap.apply ℝ _ _
            ![EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]).continuous).sub
          ((ContinuousMultilinearMap.apply ℝ _ _
            ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]).continuous.pow 2)
    have hK_img : IsCompact (iteratedFDeriv ℝ 2 u '' K) :=
      φ.hasCompactSupport.isCompact.image (hu_contDiff.continuous_iteratedFDeriv le_rfl)
    have hcomp := hK_img.comp_tendstoUniformlyOn (fun _ _ ↦ hg₂.continuousAt)
      ((hiter_conv 2 le_rfl).tendstoUniformlyOn)
    have heq : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
        g₂ (iteratedFDeriv ℝ 2 w x) = sigma2 w x := fun w x ↦ by
      simp [g₂, sigma2_apply, secondPartialDeriv_apply, iteratedFDeriv_two_apply]
    simpa only [heq] using hcomp
  have tendsto_integral_mul_unif : ∀ {F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
      {f g : EuclideanSpace ℝ (Fin n) → ℝ},
      (∀ m, Continuous (F m)) → Continuous f → Continuous g → HasCompactSupport g →
      TendstoUniformlyOn F f Filter.atTop (tsupport g) →
      Filter.Tendsto (fun m ↦ ∫ x, g x * F m x) Filter.atTop (𝓝 (∫ x, g x * f x)) := by
    intro F f g hF_cont hf_cont hg_cont hg_supp hunif
    let K_g := tsupport g
    let bound : EuclideanSpace ℝ (Fin n) → ℝ := K_g.indicator (fun x ↦ |g x| * (|f x| + 1))
    have hK_cpt : IsCompact K_g := hg_supp.isCompact
    have hbound_int : Integrable bound volume :=
      ((hg_cont.abs.mul (hf_cont.abs.add continuous_const)).continuousOn.integrableOn_compact
        hK_cpt).integrable_indicator hK_cpt.measurableSet
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
      (Filter.Eventually.of_forall fun m ↦ (hg_cont.mul (hF_cont m)).aestronglyMeasurable)
      ?_ hbound_int (Filter.Eventually.of_forall fun x ↦ ?_)
    · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif 1 one_pos] with m hm
      refine Filter.Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ K_g
      · have hdist : |f x - F m x| < 1 := by simpa [Real.dist_eq] using hm x hx
        have hFx : |F m x| ≤ |f x| + 1 := by
          have := abs_sub_abs_le_abs_sub (F m x) (f x)
          rw [abs_sub_comm] at this
          linarith
        simp only [bound, Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left hFx (abs_nonneg _)
      · have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [bound, Set.indicator_of_notMem hx, hgx]
    · by_cases hx : x ∈ K_g
      · exact tendsto_const_nhds.mul (hunif.tendsto_at hx)
      · have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [hgx]
  have hlim_lhs : Filter.Tendsto
      (fun m ↦ -∑ i : Fin n, ∑ j : Fin n,
        ∫ x in (Ω : Set _),
          sigma2Coeff φ x i j * partialDeriv i (u_m m) x * partialDeriv j (u_m m) x)
      Filter.atTop
      (𝓝 (-∑ i : Fin n, ∑ j : Fin n,
        ∫ x in (Ω : Set _),
          sigma2Coeff φ x i j * partialDeriv i u x * partialDeriv j u x)) := by
    refine Filter.Tendsto.neg (tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_)
    have hint_lim := tendsto_integral_mul_unif
      (fun m ↦ (contDiff_partialDeriv (m := 0) ((hu_m_smooth m).of_le (by simp)) i).continuous.mul
        (contDiff_partialDeriv (m := 0)
          ((hu_m_smooth m).of_le (by simp)) j).continuous)
      ((contDiff_partialDeriv (m := 0) (hu_contDiff.of_le (by norm_num)) i).continuous.mul
        (contDiff_partialDeriv (m := 0)
          (hu_contDiff.of_le (by norm_num)) j).continuous)
      (contDiff_sigma2Coeff φ i j).continuous (hasCompactSupport_sigma2Coeff φ i j)
      (hpd_prod_unif i j)
    have hsub := (tsupport_sigma2Coeff_subset (φ : _ → ℝ) i j).trans φ.tsupport_subset
    have heq_w : ∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
        ∫ x in (Ω : Set _),
          sigma2Coeff φ x i j * partialDeriv i w x * partialDeriv j w x =
        ∫ x, sigma2Coeff φ x i j * (partialDeriv i w x * partialDeriv j w x) := fun w ↦ by
      simp_rw [mul_assoc]
      exact setIntegral_mul_eq_integral_of_tsupport_subset hsub
    simp_rw [heq_w]
    exact hint_lim
  have hlim_rhs : Filter.Tendsto
      (fun m ↦ ∫ x in (Ω : Set _), sigma2 (u_m m) x * φ x)
      Filter.atTop
      (𝓝 (∫ x in (Ω : Set _), sigma2 u x * φ x)) := by
    have hsig_c : ∀ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 w → Continuous (sigma2 w) :=
      fun w hw ↦ by
        rw [sigma2_def]
        exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
          ((contDiff_secondPartialDeriv (m := 0) hw i i).continuous.mul
            (contDiff_secondPartialDeriv (m := 0) hw j j).continuous).sub
            ((contDiff_secondPartialDeriv (m := 0) hw i j).continuous.pow 2)
    have hint_lim := tendsto_integral_mul_unif
      (fun m ↦ hsig_c (u_m m) ((hu_m_smooth m).of_le (by simp)))
      (hsig_c u hu_contDiff) φ.continuous φ.hasCompactSupport hsig_unif
    have heq_w : ∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
        ∫ x in (Ω : Set _), sigma2 w x * φ x = ∫ x, (φ : _ → ℝ) x * sigma2 w x := fun w ↦ by
      simp_rw [mul_comm (sigma2 w _)]
      exact setIntegral_mul_eq_integral_of_tsupport_subset φ.tsupport_subset
    simp_rw [heq_w]
    exact hint_lim
  have hid_u : -∑ i : Fin n, ∑ j : Fin n,
        ∫ x in (Ω : Set _), sigma2Coeff φ x i j * partialDeriv i u x * partialDeriv j u x =
      ∫ x in (Ω : Set _), sigma2 u x * φ x :=
    tendsto_nhds_unique (hlim_lhs.congr fun m ↦ hid_m m) hlim_rhs
  have hlhs_uv : ∑ i : Fin n, ∑ j : Fin n,
        ∫ x in (Ω : Set _), sigma2Coeff φ x i j * partialDeriv i u x * partialDeriv j u x =
      ∑ i : Fin n, ∑ j : Fin n,
        ∫ x in (Ω : Set _), sigma2Coeff φ x i j * partialDeriv i v x * partialDeriv j v x := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    by_cases hxK : x ∈ K
    · rw [hpu_eq i x (hKU hxK), hpu_eq j x (hKU hxK)]
    · have hnot : x ∉ tsupport (fun y ↦ sigma2Coeff φ y i j) := fun hmem ↦
        hxK (tsupport_sigma2Coeff_subset (φ : _ → ℝ) i j hmem)
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul, zero_mul, zero_mul, zero_mul]
  have hrhs_uv : ∫ x in (Ω : Set _), sigma2 u x * φ x =
      ∫ x in (Ω : Set _), sigma2 v x * φ x := by
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    by_cases hxK : x ∈ K
    · rw [hsig_eq x (hKU hxK)]
    · rw [image_eq_zero_of_notMem_tsupport hxK, mul_zero, mul_zero]
  rwa [hlhs_uv, hrhs_uv] at hid_u

/-- Every classical `C^2(\Omega)` solution of `\sigma_2(\nabla^2 v) = f` is a very weak
solution on `\Omega`. -/
theorem isVeryWeakSolution_of_contDiffOn_two {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {f v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiffOn ℝ 2 v (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (h : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), sigma2 v x = f x) :
    IsVeryWeakSolution Ω f v := by
  refine isVeryWeakSolution_of_contDiffOn_one (hv.of_le one_le_two) fun φ ↦ ?_
  rw [integral_sigma2Coeff_mul_partialDeriv_eq_of_contDiffOn_two hv φ]
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
  rw [h x hx]

/-- Evaluation of `linearOpL` on scalar multiples of the identity matrix:
`L(\psi I) = 2(n - 1)\Delta\psi`. -/
theorem linearOpL_smul_one (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    linearOpL (fun y ↦ ψ y • (1 : Matrix (Fin n) (Fin n) ℝ)) x =
      2 * ((n : ℝ) - 1) * Δ ψ x := by
  have hdiag : ∀ i : Fin n,
      (fun y ↦ (ψ y • (1 : Matrix (Fin n) (Fin n) ℝ)) i i) = ψ := fun i ↦ by
    ext y
    simp
  have hoff : ∀ i j : Fin n, i ≠ j →
      (fun y ↦ (ψ y • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) = fun _ ↦ 0 := fun i j hij ↦ by
    ext y
    simp [hij]
  rw [linearOpL_apply]
  have hterm : ∀ i j : Fin n,
      secondPartialDeriv i i (fun y ↦ (ψ y • (1 : Matrix (Fin n) (Fin n) ℝ)) j j) x +
        secondPartialDeriv j j (fun y ↦ (ψ y • (1 : Matrix (Fin n) (Fin n) ℝ)) i i) x -
        2 * secondPartialDeriv i j (fun y ↦ (ψ y • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) x =
      secondPartialDeriv i i ψ x + secondPartialDeriv j j ψ x -
        (if i = j then 2 * secondPartialDeriv i i ψ x else 0) := by
    intro i j
    rw [hdiag j, hdiag i]
    by_cases hij : i = j
    · subst hij
      rw [hdiag i]
      simp
    · rw [hoff i j hij, secondPartialDeriv_const]
      simp [hij]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← laplacian_eq_sum_secondPartialDeriv]
  ring

/-- A `C^2(\Omega)` solution `\psi` of `-2(n - 1)\Delta\psi = f` yields a weak solution
`\psi I` of `-L(A) = f`. -/
theorem solvesLinearOpLWeak_smul_one {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {f ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (h : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), -(2 * ((n : ℝ) - 1)) * Δ ψ x = f x) :
    SolvesLinearOpLWeak Ω f (fun y ↦ ψ y • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  intro φ
  have hpt : ∀ i j : Fin n,
      ∫ x in (Ω : Set _),
          sigma2Coeff φ x i j * (ψ x • (1 : Matrix (Fin n) (Fin n) ℝ)) i j =
        if i = j then
          ∫ x in (Ω : Set _), (Δ (φ : _ → ℝ) x - secondPartialDeriv i i (φ : _ → ℝ) x) * ψ x
        else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [sigma2Coeff_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        ite_true]
    · simp [hij]
  simp_rw [hpt, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  have hint : ∀ i : Fin n,
      IntegrableOn (fun x ↦ (Δ (φ : _ → ℝ) x - secondPartialDeriv i i (φ : _ → ℝ) x) * ψ x)
        (Ω : Set _) volume := fun i ↦
    integrableOn_mul_of_hasCompactSupport
      ((φ.contDiff.of_le (by simp)).continuous_laplacian.sub
        (contDiff_secondPartialDeriv (m := 0) (φ.contDiff.of_le (by simp)) i i).continuous)
      (HasCompactSupport.sub φ.hasCompactSupport.laplacian
        (φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
          (tsupport_secondPartialDeriv_subset i i _)))
      ((tsupport_sub _ _).trans (Set.union_subset
        ((TauCeti.tsupport_laplacian_subset _).trans φ.tsupport_subset)
        ((tsupport_secondPartialDeriv_subset i i _).trans φ.tsupport_subset)))
      hψ.continuousOn
  rw [← integral_finsetSum _ fun i _ ↦ hint i]
  have hsum_eq :
      ∫ x in (Ω : Set _), ∑ i : Fin n,
          (Δ (φ : _ → ℝ) x - secondPartialDeriv i i (φ : _ → ℝ) x) * ψ x =
        ((n : ℝ) - 1) * ∫ x in (Ω : Set _), Δ (φ : _ → ℝ) x * ψ x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← laplacian_eq_sum_secondPartialDeriv]
    ring
  have hgreen := hψ.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
  have hset_l : ∫ x in (Ω : Set _), Δ (φ : _ → ℝ) x * ψ x =
      ∫ x, Δ (φ : _ → ℝ) x • ψ x := by
    simpa [smul_eq_mul] using setIntegral_mul_eq_integral_of_tsupport_subset
      ((TauCeti.tsupport_laplacian_subset (φ : _ → ℝ)).trans φ.tsupport_subset)
  have hset_r : ∫ x in (Ω : Set _), φ x * Δ ψ x = ∫ x, (φ : _ → ℝ) x • Δ ψ x := by
    simpa [smul_eq_mul] using setIntegral_mul_eq_integral_of_tsupport_subset φ.tsupport_subset
  rw [hsum_eq, hset_l, hgreen, ← hset_r]
  calc -2 * (((n : ℝ) - 1) * ∫ x in (Ω : Set _), φ x * Δ ψ x)
      = -(2 * ((n : ℝ) - 1)) * ∫ x in (Ω : Set _), φ x * Δ ψ x := by ring
    _ = ∫ x in (Ω : Set _), -(2 * ((n : ℝ) - 1)) * (φ x * Δ ψ x) :=
        (integral_const_mul _ _).symm
    _ = ∫ x in (Ω : Set _), f x * φ x := by
        refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
        rw [← h x hx]
        ring

/-- Combining a scalar potential `\psi I` solving `-(2n - 2)\Delta\psi = f - \sigma_2(\nabla^2 v_b)`
with `\frac{1}{2} \nabla v_b \otimes \nabla v_b` yields a weak solution of `-L(A) = f`. -/
theorem solvesLinearOpLWeak_smul_one_add_half_gradOuter
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {f ψ vb : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hvb : ContDiffOn ℝ 2 vb (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (h : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      -(2 * ((n : ℝ) - 1)) * Δ ψ x = f x - sigma2 vb x) :
    SolvesLinearOpLWeak Ω f
      (fun y ↦ ψ y • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 2 : ℝ) • gradOuter vb y) := by
  have hψ_sol := solvesLinearOpLWeak_smul_one hψ h
  have hvb_id : ∀ φ : 𝓓(Ω, ℝ),
      -∑ i : Fin n, ∑ j : Fin n,
          ∫ x in (Ω : Set _),
            sigma2Coeff φ x i j * partialDeriv i vb x * partialDeriv j vb x =
        ∫ x in (Ω : Set _), sigma2 vb x * φ x :=
    fun φ ↦ integral_sigma2Coeff_mul_partialDeriv_eq_of_contDiffOn_two hvb φ
  intro φ
  have h1 : ∀ i j : Fin n,
      IntegrableOn (fun x ↦ sigma2Coeff φ x i j * (ψ x • (1 : Matrix (Fin n) (Fin n) ℝ)) i j)
        (Ω : Set _) volume := fun i j ↦
    integrable_sigma2Coeff_mul φ i j <| by
      by_cases hij : i = j
      · subst hij
        simpa using hψ.continuousOn
      · simpa [hij] using continuousOn_const
  have h2 : ∀ i j : Fin n,
      IntegrableOn (fun x ↦ sigma2Coeff φ x i j * ((1 / 2 : ℝ) • gradOuter vb x) i j)
        (Ω : Set _) volume := fun i j ↦
    integrable_sigma2Coeff_mul φ i j <| by
      have hcont : ContinuousOn
          (fun x ↦ (1 / 2 : ℝ) * (partialDeriv i vb x * partialDeriv j vb x)) (Ω : Set _) :=
        continuousOn_const.mul
          ((continuousOn_partialDeriv Ω.isOpen (hvb.of_le one_le_two) i).mul
            (continuousOn_partialDeriv Ω.isOpen (hvb.of_le one_le_two) j))
      simpa [gradOuter_apply] using hcont
  have hsplit : ∀ i j : Fin n,
      ∫ x in (Ω : Set _),
          sigma2Coeff φ x i j * (ψ x • (1 : Matrix (Fin n) (Fin n) ℝ) +
            (1 / 2 : ℝ) • gradOuter vb x) i j =
        (∫ x in (Ω : Set _),
          sigma2Coeff φ x i j * (ψ x • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) +
        (1 / 2 : ℝ) * (∫ x in (Ω : Set _),
          sigma2Coeff φ x i j * partialDeriv i vb x * partialDeriv j vb x) := by
    intro i j
    have hcongr : (fun x ↦ sigma2Coeff φ x i j *
          (ψ x • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 2 : ℝ) • gradOuter vb x) i j) =
        (fun x ↦ sigma2Coeff φ x i j * (ψ x • (1 : Matrix (Fin n) (Fin n) ℝ)) i j +
          sigma2Coeff φ x i j * ((1 / 2 : ℝ) • gradOuter vb x) i j) := by
      ext x
      simp [Matrix.add_apply, mul_add]
    rw [hcongr, integral_add (h1 i j) (h2 i j)]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, gradOuter_apply]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hrhs_split :
      (∫ x in (Ω : Set _), (f x - sigma2 vb x) * φ x) +
          (∫ x in (Ω : Set _), sigma2 vb x * φ x) =
        ∫ x in (Ω : Set _), f x * φ x := by
    have hsig_c : ContinuousOn (sigma2 vb) (Ω : Set _) := by
      rw [sigma2_def]
      refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
      exact ((continuousOn_secondPartialDeriv Ω.isOpen hvb i i).mul
        (continuousOn_secondPartialDeriv Ω.isOpen hvb j j)).sub
        ((continuousOn_secondPartialDeriv Ω.isOpen hvb i j).pow 2)
    have hf_sub_c : ContinuousOn (fun x ↦ f x - sigma2 vb x) (Ω : Set _) :=
      (continuousOn_const.mul (hψ.continuousOn_laplacian Ω.isOpen)).congr fun x hx ↦ (h x hx).symm
    rw [← integral_add (integrableOn_mul_testFun φ hf_sub_c) (integrableOn_mul_testFun φ hsig_c)]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    ring
  calc -2 * ((∑ i : Fin n, ∑ j : Fin n,
          ∫ x in (Ω : Set _), sigma2Coeff φ x i j * (ψ x • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) +
          ∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) *
            ∫ x in (Ω : Set _), sigma2Coeff φ x i j * partialDeriv i vb x * partialDeriv j vb x)
      = (-2 * ∑ i : Fin n, ∑ j : Fin n,
          ∫ x in (Ω : Set _), sigma2Coeff φ x i j *
            (ψ x • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) +
        (-∑ i : Fin n, ∑ j : Fin n,
          ∫ x in (Ω : Set _), sigma2Coeff φ x i j * partialDeriv i vb x * partialDeriv j vb x) := by
        simp only [← Finset.mul_sum]
        ring
    _ = (∫ x in (Ω : Set _), (f x - sigma2 vb x) * φ x) +
          (∫ x in (Ω : Set _), sigma2 vb x * φ x) := by
        rw [hψ_sol φ, hvb_id φ]
    _ = ∫ x in (Ω : Set _), f x * φ x := hrhs_split

/-- **Structural equivalence**: if `A` solves `-L(A) = f` in the weak sense on `\Omega` and
decomposes as `A = \frac{1}{2} \nabla v \otimes \nabla v + \mathrm{sym}\,\nabla w` with
`v \in C^1(\Omega)` and `w \in C^1(\Omega, \mathbb{R}^n)`, then `v` is a very weak solution
of `\sigma_2(\nabla^2 v) = f` on `\Omega`. -/
theorem isVeryWeakSolution_of_solvesLinearOpLWeak_and_decomp
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hA : SolvesLinearOpLWeak Ω f A)
    (hv : ContDiffOn ℝ 1 v (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hw : ContDiffOn ℝ 1 w (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdecomp : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      A x = (1 / 2 : ℝ) • gradOuter v x + symGrad w x) :
    IsVeryWeakSolution Ω f v := by
  refine isVeryWeakSolution_of_contDiffOn_one hv fun φ ↦ ?_
  have hw_comp : ∀ k : Fin n,
      ContDiffOn ℝ 1 (fun y ↦ w y k) (Ω : Set (EuclideanSpace ℝ (Fin n))) := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn hw
  have hsym_cont : ∀ i j : Fin n,
      ContinuousOn (fun x ↦ symGrad w x i j) (Ω : Set (EuclideanSpace ℝ (Fin n))) := fun i j ↦ by
    have h : ContinuousOn
        (fun x ↦ (1 / 2 : ℝ) *
          (partialDeriv i (fun y ↦ w y j) x + partialDeriv j (fun y ↦ w y i) x))
        (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      continuousOn_const.mul
        ((continuousOn_partialDeriv Ω.isOpen (hw_comp j) i).add
          (continuousOn_partialDeriv Ω.isOpen (hw_comp i) j))
    simpa only [symGrad_apply, partialDeriv_apply] using h
  have hgo_cont : ∀ i j : Fin n,
      ContinuousOn (fun x ↦ (1 / 2 : ℝ) * (partialDeriv i v x * partialDeriv j v x))
        (Ω : Set (EuclideanSpace ℝ (Fin n))) := fun i j ↦
    continuousOn_const.mul
      ((continuousOn_partialDeriv Ω.isOpen hv i).mul
        (continuousOn_partialDeriv Ω.isOpen hv j))
  have hsplit : ∀ i j : Fin n,
      ∫ x in (Ω : Set _), sigma2Coeff φ x i j * A x i j =
        (1 / 2 : ℝ) * (∫ x in (Ω : Set _),
          sigma2Coeff φ x i j * partialDeriv i v x * partialDeriv j v x) +
        (∫ x in (Ω : Set _), sigma2Coeff φ x i j * symGrad w x i j) := by
    intro i j
    have hint1 := integrable_sigma2Coeff_mul φ i j (hgo_cont i j)
    have hint2 := integrable_sigma2Coeff_mul φ i j (hsym_cont i j)
    have hcongr : ∫ x in (Ω : Set _), sigma2Coeff φ x i j * A x i j =
        ∫ x in (Ω : Set _),
          (sigma2Coeff φ x i j * ((1 / 2 : ℝ) * (partialDeriv i v x * partialDeriv j v x)) +
            sigma2Coeff φ x i j * symGrad w x i j) := by
      refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
      rw [hdecomp x hx, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, gradOuter_apply]
      ring
    rw [hcongr, integral_add hint1 hint2]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    ring
  have hAφ := hA φ
  simp_rw [hsplit, Finset.sum_add_distrib] at hAφ
  have hsym0 := integral_sigma2Coeff_mul_symGrad_eq_zero hw φ
  rw [hsym0, add_zero] at hAφ
  simp_rw [← Finset.mul_sum] at hAφ
  calc -∑ i : Fin n, ∑ j : Fin n,
          ∫ x in (Ω : Set _), sigma2Coeff φ x i j * partialDeriv i v x * partialDeriv j v x
      = -2 * ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          ∫ x in (Ω : Set _), sigma2Coeff φ x i j * partialDeriv i v x * partialDeriv j v x) := by
        ring
    _ = ∫ x in (Ω : Set _), f x * φ x := hAφ

end LinearOperatorL

end Papers.arxiv_2403_09356

end
