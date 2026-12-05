module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Shahbaz, Madhu N. Belur, Chayan
   Bhawal, Debasattam Pal, "Optimal k-centers of a graph: a control-theoretic approach",
   arXiv:2406.05512, https://arxiv.org/abs/2406.05512. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05512.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Rayleigh–Schrödinger Eigenpair Perturbation and First-Order Laplacian Shift

This module constructs smooth perturbed eigenpair branches `(perturbedEigenvector,
perturbedEigenvalue)` of real symmetric matrices `A + ε • P` at simple eigenvalues via the
implicit function theorem, proves the first-order eigenvector expansion up to `O(ε ^ 2)` and
the second-order Rayleigh–Schrödinger eigenvalue expansion up to `O(ε ^ 3)`, identifies the
perturbed branch near `ε = 0` with `Matrix.IsHermitian.minEigenvalue` of `A + ε • P` when the
unperturbed eigenvalue is the strict minimum, and establishes the universal first-order
`k ε / n` shift of the perturbed Laplacian smallest eigenvalue on arbitrary connected graphs
(`arXiv:2406.05512v1`), proved under standard Lean axioms.

## Main declarations

- **Smooth perturbed eigenpairs and Rayleigh–Schrödinger expansions**: `perturbedEigenvector`,
  `perturbedEigenvalue`, `perturbedEigenvector_zero`, `perturbedEigenvalue_zero`,
  `contDiffAt_perturbedEigenvector`, `contDiffAt_perturbedEigenvalue`,
  `eventually_perturbedEigenpair`, `eventually_perturbedEigenvalue_eq`,
  `hasDerivAt_perturbedEigenvalue`, `hasDerivAt_perturbedEigenvector`,
  `perturbed_eigenvector_expansion_pi`, `perturbed_eigenvector_expansion`,
  `perturbed_eigenvector_expansion_distinct`, `perturbed_eigenvector_expansion_unnormalized`,
  `perturbed_eigenvalue_second_order`.
- **Minimum-eigenvalue branch identification**: `isHermitian_add_smul`,
  `minEigenvalue_eq_of_strict_min`, `eventually_minEigenvalue_eq_perturbedEigenvalue`,
  `hasDerivAt_minEigenvalue_add_smul`, `minEigenvalue_add_smul_second_order`,
  `minEigenvalue_add_smul_first_order`.
- **Connected-graph Laplacian perturbation**: `lapConstUnitVec`, `lapConstUnitVec_def`,
  `lapConstUnitVec_apply`, `lapMatrix_mulVec_lapConstUnitVec`,
  `dotProduct_lapConstUnitVec_self`, `dotProduct_portProj_lapConstUnitVec`,
  `exists_orthonormalBasis_lapMatrix_of_connected`,
  `minEigenvalue_perturbedLaplacian_second_order_of_eigenbasis`,
  `hasDerivAt_minEigenvalue_perturbedLaplacian`,
  `minEigenvalue_perturbedLaplacian_first_order`,
  `minEigenvalue_perturbedLaplacian_first_order_card`,
  `minEigenvalue_perturbedLaplacian_first_order_independent`.

## Source correspondence

Corresponds to `main.tex`, `proofs.tex`, and `appendix.tex`:
- `\label{prop:eigenvecExpan:stackexchange}` -> `perturbedEigenvector`, `perturbedEigenvalue`,
  `perturbed_eigenvector_expansion`, `perturbed_eigenvector_expansion_distinct`,
  `perturbed_eigenvector_expansion_pi`, `perturbed_eigenvector_expansion_unnormalized`,
  `perturbed_eigenvalue_second_order`.
- `\label{thm:firstorder:general}` -> `hasDerivAt_minEigenvalue_perturbedLaplacian`,
  `minEigenvalue_perturbedLaplacian_first_order`,
  `minEigenvalue_perturbedLaplacian_first_order_card`,
  `minEigenvalue_perturbedLaplacian_first_order_independent`,
  `minEigenvalue_perturbedLaplacian_second_order_of_eigenbasis`.

-/

public section

open scoped BigOperators ContDiff InnerProductSpace Matrix Topology

namespace Papers.arxiv_2406_05512

open Asymptotics Filter Matrix SimpleGraph

/-! ### 1. Smooth Perturbed Eigenpairs and Rayleigh–Schrödinger Expansions -/

section EigenpairPerturbation

private lemma isBigO_sub_firstOrder_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {f' : E} (hf : ContDiffAt ℝ ∞ f 0)
    (hf' : HasDerivAt f f' 0) :
    (fun ε ↦ f ε - (f 0 + ε • f')) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
  obtain ⟨u, hu_nhds, hfu⟩ := hf.contDiffOn (m := (2 : ℕ)) (by simp) (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hu_nhds
  set s : Set ℝ := Metric.ball 0 δ
  have hs_nhds : s ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hδ
  have ho := taylor_isLittleO (convex_ball 0 δ) (Metric.mem_ball_self hδ) (hfu.mono hball)
  rw [nhdsWithin_eq_nhds.mpr hs_nhds] at ho
  have ho' : (fun x ↦ f x - taylorWithinEval f 2 s 0 x) =O[𝓝 0] (fun x ↦ x ^ 2) := by
    simpa [sub_zero] using ho.isBigO
  have hderiv : derivWithin f s 0 = f' := by rw [derivWithin_of_mem_nhds hs_nhds, hf'.deriv]
  have htaylor : ∀ x : ℝ, taylorWithinEval f 2 s 0 x =
      f 0 + x • f' + ((2⁻¹ : ℝ) * x ^ 2) • iteratedDerivWithin 2 f s 0 := fun x ↦ by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, Nat.cast_zero, zero_add, mul_one, inv_one, one_mul,
      sub_zero, pow_one, iteratedDerivWithin_one, hderiv]
    congr 2; norm_num
  have hquad : (fun x : ℝ ↦ ((2⁻¹ : ℝ) * x ^ 2) • iteratedDerivWithin 2 f s 0) =O[𝓝 0]
      (fun x ↦ x ^ 2) := by
    refine IsBigO.of_bound (2⁻¹ * ‖iteratedDerivWithin 2 f s 0‖)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹),
      Real.norm_eq_abs, mul_right_comm]
  refine (ho'.add hquad).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [htaylor x]; abel

variable {V ι : Type*} [Fintype V] [Fintype ι]

private lemma dotProduct_mulVec_of_isHermitian {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (x y : V → ℝ) : x ⬝ᵥ (A *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := by
  have hsym : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]

private lemma dotProduct_mulVec_comm_of_isHermitian {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (x y : V → ℝ) : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_mulVec_of_isHermitian hA, dotProduct_comm]

private lemma orthonormalBasis_dotProduct_self
    (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (k : ι) :
    (w k).ofLp ⬝ᵥ (w k).ofLp = 1 := by
  have horth : ⟪w k, w k⟫_ℝ = 1 := w.inner_eq_one k
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at horth

private lemma orthonormalBasis_dotProduct_of_ne
    (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {k l : ι} (hkl : k ≠ l) :
    (w k).ofLp ⬝ᵥ (w l).ofLp = 0 := by
  have horth : ⟪w k, w l⟫_ℝ = 0 := w.inner_eq_zero hkl
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at horth

private lemma pi_eq_sum_dotProduct
    (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (u : V → ℝ) :
    u = ∑ k : ι, ((w k).ofLp ⬝ᵥ u) • (w k).ofLp := by
  have hsum := (w.sum_repr (WithLp.toLp 2 u)).symm
  have heuc : WithLp.toLp 2 u = ∑ k : ι, ((w k).ofLp ⬝ᵥ u) • w k :=
    hsum.trans (Finset.sum_congr rfl fun k _ ↦ by
      congr 1
      rw [w.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm])
  simpa using congrArg WithLp.ofLp heuc

private lemma card_eq_of_orthonormalBasis
    (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) :
    Fintype.card ι = Fintype.card V := by
  simpa [finrank_euclideanSpace] using w.repr.toLinearEquiv.finrank_eq.symm

private noncomputable def orthonormalBasisOfOrthonormal {κ : Type*} [Fintype κ]
    (b : κ → EuclideanSpace ℝ V) (hb : Orthonormal ℝ b)
    (hcard : Fintype.card κ = Fintype.card V) :
    OrthonormalBasis κ ℝ (EuclideanSpace ℝ V) :=
  (basisOfLinearIndependentOfCardEqFinrank' b hb.linearIndependent
    (hcard.trans finrank_euclideanSpace.symm)).toOrthonormalBasis
    (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank'] using hb)

private lemma orthonormalBasisOfOrthonormal_apply {κ : Type*} [Fintype κ]
    (b : κ → EuclideanSpace ℝ V) (hb : Orthonormal ℝ b)
    (hcard : Fintype.card κ = Fintype.card V)
    (k : κ) : orthonormalBasisOfOrthonormal b hb hcard k = b k := by
  simp [orthonormalBasisOfOrthonormal]

private noncomputable def dotVecCLM (u₀ : V → ℝ) : (V → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ u₀ ⬝ᵥ u
      map_add' := fun _ _ ↦ dotProduct_add _ _ _
      map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }

private noncomputable def dotMulVecCLM (P : Matrix V V ℝ) (u₀ : V → ℝ) : (V → ℝ) →L[ℝ] ℝ :=
  (dotVecCLM u₀).comp (LinearMap.toContinuousLinearMap (Matrix.mulVecLin P))

private def eigenpairImplicitMap (A P : Matrix V V ℝ) (v₀ : V → ℝ)
    (p : ℝ × ((V → ℝ) × ℝ)) : (V → ℝ) × ℝ :=
  ((A + p.1 • P) *ᵥ p.2.1 - p.2.2 • p.2.1, v₀ ⬝ᵥ p.2.1 - 1)

private lemma eigenpairImplicitMap_base {A : Matrix V V ℝ}
    (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp) (j : ι) (P : Matrix V V ℝ) :
    eigenpairImplicitMap A P (w j).ofLp (0, ((w j).ofLp, lam j)) = (0, 0) := by
  simp [eigenpairImplicitMap, hw j, orthonormalBasis_dotProduct_self w j]

private lemma contDiff_eigenpairImplicitMap (A P : Matrix V V ℝ) (v₀ : V → ℝ) :
    ContDiff ℝ ∞ (eigenpairImplicitMap A P v₀) := by
  refine ContDiff.prodMk (contDiff_pi.mpr fun i ↦ ?_) ?_
  · have heq : (fun p : ℝ × ((V → ℝ) × ℝ) ↦ ((A + p.1 • P) *ᵥ p.2.1 - p.2.2 • p.2.1) i) =
        fun p ↦ (∑ m : V, (A i m + p.1 * P i m) * p.2.1 m) - p.2.2 * p.2.1 i := by
      ext p; simp [Matrix.mulVec, dotProduct]
    rw [heq]; fun_prop
  · have heq : (fun p : ℝ × ((V → ℝ) × ℝ) ↦ v₀ ⬝ᵥ p.2.1 - 1) =
        fun p ↦ (∑ m : V, v₀ m * p.2.1 m) - 1 := by
      ext p; simp [dotProduct]
    rw [heq]; fun_prop

private noncomputable def eigenpairLinearDeriv (A : Matrix V V ℝ) (v₀ : V → ℝ) (μ₀ : ℝ) :
    ((V → ℝ) × ℝ) →L[ℝ] ((V → ℝ) × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ (A *ᵥ q.1 - (μ₀ • q.1 + q.2 • v₀), v₀ ⬝ᵥ q.1)
      map_add' := fun q₁ q₂ ↦ by
        ext i
        · simp [Matrix.mulVec_add, smul_add, add_smul]; ring
        · simp [dotProduct_add]
      map_smul' := fun c q ↦ by
        ext i
        · simp [Matrix.mulVec_smul, smul_sub, smul_add, smul_smul, mul_comm c]
        · simp [dotProduct_smul] }

private lemma fderiv_inr_eigenpairImplicitMap (A P : Matrix V V ℝ) (v₀ : V → ℝ) (μ₀ : ℝ) :
    fderiv ℝ (eigenpairImplicitMap A P v₀) (0, (v₀, μ₀)) ∘L
      ContinuousLinearMap.inr ℝ ℝ ((V → ℝ) × ℝ) = eigenpairLinearDeriv A v₀ μ₀ := by
  have hf : HasFDerivAt (eigenpairImplicitMap A P v₀)
      (fderiv ℝ (eigenpairImplicitMap A P v₀) (0, (v₀, μ₀))) (0, (v₀, μ₀)) :=
    ((contDiff_eigenpairImplicitMap A P v₀).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hcomp := hf.comp (v₀, μ₀) (hasFDerivAt_prodMk_right (0 : ℝ) (v₀, μ₀))
  let L₁ : ((V → ℝ) × ℝ) →L[ℝ] (V → ℝ) :=
    LinearMap.toContinuousLinearMap ((Matrix.mulVecLin A).comp (LinearMap.fst ℝ (V → ℝ) ℝ))
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ (V → ℝ) ℝ) (v₀, μ₀) :=
    hasFDerivAt_snd
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ (V → ℝ) ℝ) (v₀, μ₀) :=
    hasFDerivAt_fst
  have hsmul : HasFDerivAt (fun q : (V → ℝ) × ℝ ↦ q.2 • q.1)
      (μ₀ • ContinuousLinearMap.fst ℝ (V → ℝ) ℝ +
        (ContinuousLinearMap.snd ℝ (V → ℝ) ℝ).smulRight v₀) (v₀, μ₀) := by
    simpa [add_comm] using hsnd.smul hfst
  let L₂ : ((V → ℝ) × ℝ) →L[ℝ] ℝ := (dotVecCLM v₀).comp (ContinuousLinearMap.fst ℝ (V → ℝ) ℝ)
  have hdirect : HasFDerivAt (fun q : (V → ℝ) × ℝ ↦ eigenpairImplicitMap A P v₀ (0, q))
      (eigenpairLinearDeriv A v₀ μ₀) (v₀, μ₀) := by
    have heq : (fun q : (V → ℝ) × ℝ ↦ eigenpairImplicitMap A P v₀ (0, q)) =
        fun q ↦ (A *ᵥ q.1 - q.2 • q.1, v₀ ⬝ᵥ q.1 - 1) := by
      ext q <;> simp [eigenpairImplicitMap]
    rw [heq]
    refine ((L₁.hasFDerivAt.sub hsmul).prodMk (L₂.hasFDerivAt.sub_const 1)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun q ↦ by
      ext i <;> simp [L₁, L₂, dotVecCLM, eigenpairLinearDeriv]
  exact hcomp.unique hdirect

private lemma isInvertible_fderiv_inr_eigenpairImplicitMap {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp) {j : ι}
    (hsimple : ∀ k, k ≠ j → lam k ≠ lam j) (P : Matrix V V ℝ) :
    (fderiv ℝ (eigenpairImplicitMap A P (w j).ofLp) (0, ((w j).ofLp, lam j)) ∘L
      ContinuousLinearMap.inr ℝ ℝ ((V → ℝ) × ℝ)).IsInvertible := by
  classical
  rw [fderiv_inr_eigenpairImplicitMap]
  set L := eigenpairLinearDeriv A (w j).ofLp (lam j)
  have hinj : Function.Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨du, dμ⟩ hker
    rw [LinearMap.mem_ker] at hker
    have heq1 : A *ᵥ du = lam j • du + dμ • (w j).ofLp :=
      sub_eq_zero.mp (congrArg Prod.fst hker)
    have h2 : (w j).ofLp ⬝ᵥ du = 0 := congrArg Prod.snd hker
    have hdμ : dμ = 0 := by
      have hdot := congrArg ((w j).ofLp ⬝ᵥ ·) heq1
      rw [dotProduct_mulVec_of_isHermitian hA, hw j, smul_dotProduct, dotProduct_add,
        dotProduct_smul, dotProduct_smul, orthonormalBasis_dotProduct_self w j, h2] at hdot
      simp only [smul_eq_mul] at hdot; linarith
    have heig : A *ᵥ du = lam j • du := by simpa [hdμ] using heq1
    have hdu_coord : ∀ k : ι, (w k).ofLp ⬝ᵥ du = 0 := fun k ↦ by
      by_cases hkj : k = j
      · exact hkj ▸ h2
      · have hdot := congrArg ((w k).ofLp ⬝ᵥ ·) heig
        rw [dotProduct_mulVec_of_isHermitian hA, hw k, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, smul_eq_mul] at hdot
        have hmul0 : (lam k - lam j) * ((w k).ofLp ⬝ᵥ du) = 0 := by linarith
        exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr (hsimple k hkj))
    have hdu : du = 0 := by rw [pi_eq_sum_dotProduct w du]; simp [hdu_coord]
    exact Prod.ext hdu hdμ
  refine ⟨(LinearEquiv.ofBijective L.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv, ?_⟩
  exact ContinuousLinearMap.ext fun _ ↦ rfl

private noncomputable def perturbedEigenpair {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp) {j : ι}
    (hsimple : ∀ k, k ≠ j → lam k ≠ lam j) (P : Matrix V V ℝ) : ℝ → (V → ℝ) × ℝ :=
  let cdf := (contDiff_eigenpairImplicitMap A P (w j).ofLp).contDiffAt
    (x := (0, ((w j).ofLp, lam j)))
  cdf.implicitFunction (by simp)
    (isInvertible_fderiv_inr_eigenpairImplicitMap hA w hw hsimple P)

/-- Smooth perturbed eigenvector branch `v̂_j(ε) : V → ℝ` of `A + ε • P` near `ε = 0`,
normalized by `(w j).ofLp ⬝ᵥ v̂_j(ε) = 1` and constructed via the implicit function theorem at
a simple eigenvalue `lam j` of `A`. -/
noncomputable def perturbedEigenvector {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp) {j : ι}
    (hsimple : ∀ k, k ≠ j → lam k ≠ lam j) (P : Matrix V V ℝ) (ε : ℝ) : V → ℝ :=
  (perturbedEigenpair hA w hw hsimple P ε).1

/-- Smooth perturbed eigenvalue branch `λ̂_j(ε) : ℝ` of `A + ε • P` near `ε = 0` emerging from
a simple eigenvalue `lam j` of `A`. -/
noncomputable def perturbedEigenvalue {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp) {j : ι}
    (hsimple : ∀ k, k ≠ j → lam k ≠ lam j) (P : Matrix V V ℝ) (ε : ℝ) : ℝ :=
  (perturbedEigenpair hA w hw hsimple P ε).2

@[simp]
theorem perturbedEigenvector_zero {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp) {j : ι}
    (hsimple : ∀ k, k ≠ j → lam k ≠ lam j) (P : Matrix V V ℝ) :
    perturbedEigenvector hA w hw hsimple P 0 = (w j).ofLp :=
  congrArg Prod.fst <| ContDiffAt.implicitFunction_apply_self
    ((contDiff_eigenpairImplicitMap A P (w j).ofLp).contDiffAt
      (x := (0, ((w j).ofLp, lam j))))
    (by simp) (isInvertible_fderiv_inr_eigenpairImplicitMap hA w hw hsimple P)

@[simp]
theorem perturbedEigenvalue_zero {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp) {j : ι}
    (hsimple : ∀ k, k ≠ j → lam k ≠ lam j) (P : Matrix V V ℝ) :
    perturbedEigenvalue hA w hw hsimple P 0 = lam j :=
  congrArg Prod.snd <| ContDiffAt.implicitFunction_apply_self
    ((contDiff_eigenpairImplicitMap A P (w j).ofLp).contDiffAt
      (x := (0, ((w j).ofLp, lam j))))
    (by simp) (isInvertible_fderiv_inr_eigenpairImplicitMap hA w hw hsimple P)

/-- `perturbedEigenvector` is `C^∞` at `ε = 0`. -/
theorem contDiffAt_perturbedEigenvector {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp) {j : ι}
    (hsimple : ∀ k, k ≠ j → lam k ≠ lam j) (P : Matrix V V ℝ) :
    ContDiffAt ℝ ∞ (perturbedEigenvector hA w hw hsimple P) 0 :=
  contDiffAt_fst.comp 0 <| ContDiffAt.contDiffAt_implicitFunction
    ((contDiff_eigenpairImplicitMap A P (w j).ofLp).contDiffAt
      (x := (0, ((w j).ofLp, lam j))))
    (by simp) (isInvertible_fderiv_inr_eigenpairImplicitMap hA w hw hsimple P)

/-- `perturbedEigenvalue` is `C^∞` at `ε = 0`. -/
theorem contDiffAt_perturbedEigenvalue {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp) {j : ι}
    (hsimple : ∀ k, k ≠ j → lam k ≠ lam j) (P : Matrix V V ℝ) :
    ContDiffAt ℝ ∞ (perturbedEigenvalue hA w hw hsimple P) 0 :=
  contDiffAt_snd.comp 0 <| ContDiffAt.contDiffAt_implicitFunction
    ((contDiff_eigenpairImplicitMap A P (w j).ofLp).contDiffAt
      (x := (0, ((w j).ofLp, lam j))))
    (by simp) (isInvertible_fderiv_inr_eigenpairImplicitMap hA w hw hsimple P)

/-- Near `ε = 0`, `(perturbedEigenvector, perturbedEigenvalue)` solves the perturbed
eigenvalue equation `(A + ε • P) *ᵥ v̂(ε) = λ̂(ε) • v̂(ε)` with normalization
`(w j).ofLp ⬝ᵥ v̂(ε) = 1`. -/
theorem eventually_perturbedEigenpair {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp) {j : ι}
    (hsimple : ∀ k, k ≠ j → lam k ≠ lam j) (P : Matrix V V ℝ) :
    ∀ᶠ ε in 𝓝 0,
      (A + ε • P) *ᵥ perturbedEigenvector hA w hw hsimple P ε =
        perturbedEigenvalue hA w hw hsimple P ε • perturbedEigenvector hA w hw hsimple P ε ∧
      (w j).ofLp ⬝ᵥ perturbedEigenvector hA w hw hsimple P ε = 1 := by
  have hev := ContDiffAt.eventually_apply_implicitFunction
    ((contDiff_eigenpairImplicitMap A P (w j).ofLp).contDiffAt
      (x := (0, ((w j).ofLp, lam j))))
    (by simp) (isInvertible_fderiv_inr_eigenpairImplicitMap hA w hw hsimple P)
  filter_upwards [hev] with ε hε
  rw [eigenpairImplicitMap_base w hw j P] at hε
  exact ⟨sub_eq_zero.mp (congrArg Prod.fst hε), sub_eq_zero.mp (congrArg Prod.snd hε)⟩

/-- Exact local Rayleigh–Schrödinger identity `λ̂_j(ε) = λ_j + ε (w_j^T P v̂_j(ε))` near
`ε = 0`. -/
theorem eventually_perturbedEigenvalue_eq {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp) {j : ι}
    (hsimple : ∀ k, k ≠ j → lam k ≠ lam j) (P : Matrix V V ℝ) :
    ∀ᶠ ε in 𝓝 0,
      perturbedEigenvalue hA w hw hsimple P ε =
        lam j + ε * ((w j).ofLp ⬝ᵥ (P *ᵥ perturbedEigenvector hA w hw hsimple P ε)) := by
  filter_upwards [eventually_perturbedEigenpair hA w hw hsimple P] with ε ⟨heig, hnorm⟩
  have hdot := congrArg ((w j).ofLp ⬝ᵥ ·) heig
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_mulVec_of_isHermitian hA, hw j, smul_dotProduct, hnorm] at hdot
  simp only [smul_eq_mul, mul_one] at hdot
  exact hdot.symm

/-- First-order Hellmann–Feynman derivative `(d/dε)|_{ε=0} λ̂_j(ε) = w_j^T P w_j`. -/
theorem hasDerivAt_perturbedEigenvalue {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp) {j : ι}
    (hsimple : ∀ k, k ≠ j → lam k ≠ lam j) (P : Matrix V V ℝ) :
    HasDerivAt (perturbedEigenvalue hA w hw hsimple P)
      ((w j).ofLp ⬝ᵥ (P *ᵥ (w j).ofLp)) 0 := by
  set vHat := perturbedEigenvector hA w hw hsimple P
  have hv_diff :=
    (contDiffAt_perturbedEigenvector hA w hw hsimple P).differentiableAt (by simp)
  let hlin := dotMulVecCLM P (w j).ofLp
  have hφ := hlin.hasFDerivAt.comp_hasDerivAt 0 hv_diff.hasDerivAt
  have h1 := ((hasDerivAt_id (0 : ℝ)).mul hφ).const_add (lam j)
  have hmul : HasDerivAt (fun ε ↦ lam j + ε * hlin (vHat ε))
      ((w j).ofLp ⬝ᵥ (P *ᵥ (w j).ofLp)) 0 :=
    h1.congr_deriv (by simp [hlin, dotMulVecCLM, dotVecCLM, perturbedEigenvector_zero])
  exact hmul.congr_of_eventuallyEq (eventually_perturbedEigenvalue_eq hA w hw hsimple P)

section WithDecidableEqIdx

variable [DecidableEq ι]

/-- First derivative `(d/dε)|_{ε=0} v̂_j(ε)` equals the Rayleigh–Schrödinger sum
`∑_{k ≠ j} ((w_j^T P w_k) / (λ_j - λ_k)) w_k`. -/
theorem hasDerivAt_perturbedEigenvector {A P : Matrix V V ℝ} (hA : A.IsHermitian)
    (hP : P.IsHermitian) (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp) {j : ι}
    (hsimple : ∀ k, k ≠ j → lam k ≠ lam j) :
    HasDerivAt (perturbedEigenvector hA w hw hsimple P)
      (∑ k ∈ Finset.univ.erase j,
        (((w j).ofLp ⬝ᵥ (P *ᵥ (w k).ofLp)) / (lam j - lam k)) • (w k).ofLp) 0 := by
  set vHat := perturbedEigenvector hA w hw hsimple P
  set lamHat := perturbedEigenvalue hA w hw hsimple P
  have hv_diff : HasDerivAt vHat (deriv vHat 0) 0 :=
    ((contDiffAt_perturbedEigenvector hA w hw hsimple P).differentiableAt
      (by simp)).hasDerivAt
  have hl_diff := hasDerivAt_perturbedEigenvalue hA w hw hsimple P
  have hev := eventually_perturbedEigenpair hA w hw hsimple P
  have hnorm_deriv : (w j).ofLp ⬝ᵥ deriv vHat 0 = 0 := by
    have hd1 := (dotVecCLM (w j).ofLp).hasFDerivAt.comp_hasDerivAt 0 hv_diff
    have hd2 : HasDerivAt (fun ε ↦ dotVecCLM (w j).ofLp (vHat ε)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq (hev.mono fun _ hε ↦ hε.2)
    exact hd1.unique hd2
  have heig_deriv :
      A *ᵥ deriv vHat 0 + P *ᵥ (w j).ofLp -
        (((w j).ofLp ⬝ᵥ (P *ᵥ (w j).ofLp)) • (w j).ofLp + lam j • deriv vHat 0) = 0 := by
    let LA : (V → ℝ) →L[ℝ] (V → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
    let LP : (V → ℝ) →L[ℝ] (V → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin P)
    have hA_d : HasDerivAt (fun ε ↦ A *ᵥ vHat ε) (A *ᵥ deriv vHat 0) 0 :=
      LA.hasFDerivAt.comp_hasDerivAt 0 hv_diff
    have hP_d : HasDerivAt (fun ε ↦ ε • (P *ᵥ vHat ε)) (P *ᵥ (w j).ofLp) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul (LP.hasFDerivAt.comp_hasDerivAt 0 hv_diff)).congr_deriv
        (by simp [LP, vHat, perturbedEigenvector_zero])
    have hL_d : HasDerivAt (fun ε ↦ lamHat ε • vHat ε)
        (((w j).ofLp ⬝ᵥ (P *ᵥ (w j).ofLp)) • (w j).ofLp + lam j • deriv vHat 0) 0 :=
      (hl_diff.smul hv_diff).congr_deriv
        (by simp [vHat, perturbedEigenvector_zero, perturbedEigenvalue_zero, add_comm])
    have hLHS : HasDerivAt (fun ε ↦ (A + ε • P) *ᵥ vHat ε - lamHat ε • vHat ε)
        (A *ᵥ deriv vHat 0 + P *ᵥ (w j).ofLp -
          (((w j).ofLp ⬝ᵥ (P *ᵥ (w j).ofLp)) • (w j).ofLp + lam j • deriv vHat 0)) 0 :=
      ((hA_d.add hP_d).sub hL_d).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [Matrix.add_mulVec, Matrix.smul_mulVec])
    have hRHS : HasDerivAt (fun ε ↦ (A + ε • P) *ᵥ vHat ε - lamHat ε • vHat ε) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : V → ℝ)).congr_of_eventuallyEq
        (hev.mono fun _ hε ↦ sub_eq_zero.mpr hε.1)
    exact hLHS.unique hRHS
  have hcoord : ∀ k ∈ Finset.univ.erase j,
      (w k).ofLp ⬝ᵥ deriv vHat 0 = ((w j).ofLp ⬝ᵥ (P *ᵥ (w k).ofLp)) / (lam j - lam k) := by
    intro k hk
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hdot := congrArg ((w k).ofLp ⬝ᵥ ·) heig_deriv
    rw [dotProduct_sub, dotProduct_add, dotProduct_add, dotProduct_mulVec_of_isHermitian hA,
      hw k, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      orthonormalBasis_dotProduct_of_ne w hkj, dotProduct_zero,
      dotProduct_mulVec_comm_of_isHermitian hP (w k).ofLp (w j).ofLp] at hdot
    simp only [smul_eq_mul, mul_zero, zero_add] at hdot
    rw [eq_div_iff (sub_ne_zero.mpr (hsimple k hkj).symm)]; linarith
  have hexpand : deriv vHat 0 =
      ∑ k ∈ Finset.univ.erase j,
        (((w j).ofLp ⬝ᵥ (P *ᵥ (w k).ofLp)) / (lam j - lam k)) • (w k).ofLp := by
    rw [pi_eq_sum_dotProduct w (deriv vHat 0), ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      hnorm_deriv, zero_smul, zero_add]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hcoord k hk]
  rwa [← hexpand]

/-- First-order Rayleigh–Schrödinger eigenvector expansion in `V → ℝ` at a simple eigenvalue
`lam j`: `v̂_j(ε) = w_j + ε ∑_{k ≠ j} ((w_j^T P w_k) / (λ_j - λ_k)) w_k + O(ε ^ 2)`. -/
theorem perturbed_eigenvector_expansion_pi {A P : Matrix V V ℝ} (hA : A.IsHermitian)
    (hP : P.IsHermitian) (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp) {j : ι}
    (hsimple : ∀ k, k ≠ j → lam k ≠ lam j) :
    (fun ε ↦ perturbedEigenvector hA w hw hsimple P ε -
      ((w j).ofLp + ε • ∑ k ∈ Finset.univ.erase j,
        (((w j).ofLp ⬝ᵥ (P *ᵥ (w k).ofLp)) / (lam j - lam k)) • (w k).ofLp))
      =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
  simpa [perturbedEigenvector_zero] using isBigO_sub_firstOrder_of_contDiffAt
    (contDiffAt_perturbedEigenvector hA w hw hsimple P)
    (hasDerivAt_perturbedEigenvector hA hP w hw hsimple)

/-- First-order Rayleigh–Schrödinger eigenvector expansion in `EuclideanSpace ℝ V` at a simple
eigenvalue `lam j`. -/
theorem perturbed_eigenvector_expansion {A P : Matrix V V ℝ} (hA : A.IsHermitian)
    (hP : P.IsHermitian) (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp) {j : ι}
    (hsimple : ∀ k, k ≠ j → lam k ≠ lam j) :
    (fun ε ↦ WithLp.toLp 2 (perturbedEigenvector hA w hw hsimple P ε) -
      (w j + ε • ∑ k ∈ Finset.univ.erase j,
        (((w j).ofLp ⬝ᵥ (P *ᵥ (w k).ofLp)) / (lam j - lam k)) • w k))
      =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
  let L : (V → ℝ) →L[ℝ] EuclideanSpace ℝ V :=
    LinearMap.toContinuousLinearMap (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm.toLinearMap
  refine ((L.isBigO_comp _ _).trans
    (perturbed_eigenvector_expansion_pi hA hP w hw hsimple)).congr'
    (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  ext i; simp [L]

/-- First-order Rayleigh–Schrödinger eigenvector expansion when `A` has distinct eigenvalues
(`Function.Injective lam`). -/
theorem perturbed_eigenvector_expansion_distinct {A P : Matrix V V ℝ} (hA : A.IsHermitian)
    (hP : P.IsHermitian) (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp) (hdistinct : Function.Injective lam)
    (j : ι) :
    (fun ε ↦ WithLp.toLp 2
      (perturbedEigenvector hA w hw (j := j) (fun _ hk heq ↦ hk (hdistinct heq)) P ε) -
      (w j + ε • ∑ k ∈ Finset.univ.erase j,
        (((w j).ofLp ⬝ᵥ (P *ᵥ (w k).ofLp)) / (lam j - lam k)) • w k))
      =O[𝓝 0] (fun ε ↦ ε ^ 2) :=
  perturbed_eigenvector_expansion hA hP w hw (fun _ hk heq ↦ hk (hdistinct heq))

/-- Second-order Rayleigh–Schrödinger eigenvalue expansion at a simple eigenvalue `lam j`:
`λ̂_j(ε) = λ_j + (w_j^T P w_j) ε + (∑_{k ≠ j} (w_j^T P w_k)^2 / (λ_j - λ_k)) ε^2 +
O(ε ^ 3)`. -/
theorem perturbed_eigenvalue_second_order {A P : Matrix V V ℝ} (hA : A.IsHermitian)
    (hP : P.IsHermitian) (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp) {j : ι}
    (hsimple : ∀ k, k ≠ j → lam k ≠ lam j) :
    (fun ε ↦ perturbedEigenvalue hA w hw hsimple P ε -
      (lam j + ((w j).ofLp ⬝ᵥ (P *ᵥ (w j).ofLp)) * ε +
        (∑ k ∈ Finset.univ.erase j,
          ((w j).ofLp ⬝ᵥ (P *ᵥ (w k).ofLp)) ^ 2 / (lam j - lam k)) * ε ^ 2))
      =O[𝓝 0] (fun ε ↦ ε ^ 3) := by
  set vHat := perturbedEigenvector hA w hw hsimple P
  set χ : V → ℝ := ∑ k ∈ Finset.univ.erase j,
    (((w j).ofLp ⬝ᵥ (P *ᵥ (w k).ofLp)) / (lam j - lam k)) • (w k).ofLp
  let φ := dotMulVecCLM P (w j).ofLp
  have hχ_val : φ χ = ∑ k ∈ Finset.univ.erase j,
      ((w j).ofLp ⬝ᵥ (P *ᵥ (w k).ofLp)) ^ 2 / (lam j - lam k) := by
    change (w j).ofLp ⬝ᵥ (P *ᵥ χ) = _
    simp only [χ, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hr := (φ.isBigO_comp _ _).trans (perturbed_eigenvector_expansion_pi hA hP w hw hsimple)
  have hmul := (isBigO_refl (fun ε : ℝ ↦ ε) (𝓝 0)).mul hr
  refine hmul.congr' ?_ (Eventually.of_forall fun ε ↦ by dsimp only; ring)
  filter_upwards [eventually_perturbedEigenvalue_eq hA w hw hsimple P] with ε hε
  rw [hε, map_sub, map_add, map_smul, smul_eq_mul, hχ_val]
  change ε * ((w j).ofLp ⬝ᵥ (P *ᵥ vHat ε) - ((w j).ofLp ⬝ᵥ (P *ᵥ (w j).ofLp) + ε * _)) = _
  ring

end WithDecidableEqIdx

/-- Unnormalized orthogonal-eigenvector perturbation formula: for pairwise orthogonal
nonzero eigenvectors `v k` of `A` (`v k ⬝ᵥ v k > 0`), the `v_j`-scaled perturbed eigenvector
branch has first-order correction
`∑_{k ≠ j} ((v_j^T P v_k) / ((λ_j - λ_k) (v_k^T v_k))) v_k + O(ε ^ 2)`. -/
theorem perturbed_eigenvector_expansion_unnormalized {A P : Matrix V V ℝ} (hA : A.IsHermitian)
    (hP : P.IsHermitian) {v : Fin (Fintype.card V) → V → ℝ} {lam : Fin (Fintype.card V) → ℝ}
    (hv_ne : ∀ k, v k ≠ 0) (hv_orth : Pairwise fun k l ↦ v k ⬝ᵥ v l = 0)
    (hv_eig : ∀ k, A *ᵥ v k = lam k • v k) {j : Fin (Fintype.card V)}
    (hsimple : ∀ k, k ≠ j → lam k ≠ lam j) :
    ∃ (vTilde : ℝ → V → ℝ) (lamHat : ℝ → ℝ),
      vTilde 0 = v j ∧ lamHat 0 = lam j ∧
      ContDiffAt ℝ ∞ vTilde 0 ∧ ContDiffAt ℝ ∞ lamHat 0 ∧
      (∀ᶠ ε in 𝓝 0, (A + ε • P) *ᵥ vTilde ε = lamHat ε • vTilde ε ∧
        v j ⬝ᵥ vTilde ε = v j ⬝ᵥ v j) ∧
      (fun ε ↦ vTilde ε - (v j + ε • ∑ k ∈ Finset.univ.erase j,
        ((v j ⬝ᵥ (P *ᵥ v k)) / ((lam j - lam k) * (v k ⬝ᵥ v k))) • v k))
        =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
  have hv_pos : ∀ k, 0 < v k ⬝ᵥ v k := fun k ↦ by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (hv_ne k)
    simpa [dotProduct, sq] using
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  let b : Fin (Fintype.card V) → EuclideanSpace ℝ V :=
    fun k ↦ WithLp.toLp 2 ((1 / Real.sqrt (v k ⬝ᵥ v k)) • v k)
  have hb : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]; intro k l
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change ((1 / Real.sqrt (v k ⬝ᵥ v k)) • v k) ⬝ᵥ ((1 / Real.sqrt (v l ⬝ᵥ v l)) • v l) = _
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    by_cases hkl : k = l
    · subst hkl; simp only [↓reduceIte]
      calc (1 / Real.sqrt (v k ⬝ᵥ v k)) * (1 / Real.sqrt (v k ⬝ᵥ v k) * (v k ⬝ᵥ v k))
          = (v k ⬝ᵥ v k) / (Real.sqrt (v k ⬝ᵥ v k) ^ 2) := by ring
        _ = 1 := by rw [Real.sq_sqrt (hv_pos k).le, div_self (hv_pos k).ne']
    · simp only [hkl, ↓reduceIte, hv_orth hkl, mul_zero]
  let w := orthonormalBasisOfOrthonormal b hb (Fintype.card_fin (Fintype.card V))
  have hw_apply : ∀ k, (w k).ofLp = (1 / Real.sqrt (v k ⬝ᵥ v k)) • v k := fun k ↦ by
    simp [w, orthonormalBasisOfOrthonormal_apply, b]
  have hw_eig : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp := fun k ↦ by
    rw [hw_apply, Matrix.mulVec_smul, hv_eig k, smul_comm]
  let sj := Real.sqrt (v j ⬝ᵥ v j)
  have hsj_ne : sj ≠ 0 := (Real.sqrt_pos.mpr (hv_pos j)).ne'
  refine ⟨fun ε ↦ sj • perturbedEigenvector hA w hw_eig hsimple P ε,
    perturbedEigenvalue hA w hw_eig hsimple P, ?_,
    perturbedEigenvalue_zero hA w hw_eig hsimple P,
    (contDiffAt_const (c := sj)).smul (contDiffAt_perturbedEigenvector hA w hw_eig hsimple P),
    contDiffAt_perturbedEigenvalue hA w hw_eig hsimple P, ?_, ?_⟩
  · dsimp only
    rw [perturbedEigenvector_zero, hw_apply j, smul_smul, mul_one_div_cancel hsj_ne, one_smul]
  · filter_upwards [eventually_perturbedEigenpair hA w hw_eig hsimple P] with ε ⟨heig, hnorm⟩
    refine ⟨by rw [Matrix.mulVec_smul, heig, smul_comm], ?_⟩
    have hj : v j = sj • (w j).ofLp := by
      rw [hw_apply j, smul_smul, mul_one_div_cancel hsj_ne, one_smul]
    calc v j ⬝ᵥ (sj • perturbedEigenvector hA w hw_eig hsimple P ε)
        = (sj • (w j).ofLp) ⬝ᵥ (sj • perturbedEigenvector hA w hw_eig hsimple P ε) := by
          rw [← hj]
      _ = v j ⬝ᵥ v j := by
          rw [smul_dotProduct, dotProduct_smul, hnorm, smul_eq_mul, smul_eq_mul, mul_one,
            Real.mul_self_sqrt (hv_pos j).le]
  · have hbig :=
      (perturbed_eigenvector_expansion_pi hA hP w hw_eig hsimple).const_smul_left sj
    refine hbig.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
    dsimp only [Pi.smul_apply]
    rw [smul_sub, smul_add, hw_apply j, smul_smul, mul_one_div_cancel hsj_ne, one_smul,
      smul_comm sj ε, Finset.smul_sum]
    congr 3
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hw_apply k, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, smul_smul, smul_smul]
    congr 1
    have hsk_ne : Real.sqrt (v k ⬝ᵥ v k) ≠ 0 := (Real.sqrt_pos.mpr (hv_pos k)).ne'
    have hlam_ne : lam j - lam k ≠ 0 :=
      sub_ne_zero.mpr (hsimple k (Finset.ne_of_mem_erase hk)).symm
    change sj * (1 / sj * (1 / Real.sqrt (v k ⬝ᵥ v k) * (v j ⬝ᵥ (P *ᵥ v k))) /
        (lam j - lam k)) * (1 / Real.sqrt (v k ⬝ᵥ v k)) = _
    field_simp [hsj_ne, hsk_ne, hlam_ne]
    rw [Real.sq_sqrt (hv_pos k).le]
    exact (mul_div_cancel_left₀ _ (hv_pos k).ne').symm

end EigenpairPerturbation

/-! ### 2. Identification with `Matrix.IsHermitian.minEigenvalue` at a Strict Minimum -/

section MinEigenvalueIdentification

/-- `A + ε • P` is Hermitian whenever `A` and `P` are Hermitian. -/
theorem isHermitian_add_smul {V : Type*} {A P : Matrix V V ℝ}
    (hA : A.IsHermitian) (hP : P.IsHermitian) (ε : ℝ) :
    (A + ε • P).IsHermitian :=
  hA.add (hP.smul (star_trivial ε))

variable {V ι : Type*} [Fintype V] [Fintype ι]

private lemma quadForm_eq_sum_of_eigenbasis {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp) (y : V → ℝ) :
    let x : EuclideanSpace ℝ V := WithLp.toLp 2 y
    (y ⬝ᵥ y = ∑ k : ι, (w.repr x k) ^ 2) ∧
      (y ⬝ᵥ (A *ᵥ y) = ∑ k : ι, lam k * (w.repr x k) ^ 2) := by
  intro x
  have hnorm : y ⬝ᵥ y = ∑ k : ι, (w.repr x k) ^ 2 := by
    have h1 : y ⬝ᵥ y = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, x, Real.norm_eq_abs]
    rw [h1, ← LinearIsometryEquiv.norm_map w.repr, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  have hrepr : ∀ k : ι, w.repr (WithLp.toLp 2 (A *ᵥ y)) k = lam k * w.repr x k := fun k ↦ by
    rw [w.repr_apply_apply, w.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      dotProduct_mulVec_of_isHermitian hA, hw k, smul_dotProduct, smul_eq_mul,
      dotProduct_comm]
  refine ⟨hnorm, ?_⟩
  calc y ⬝ᵥ (A *ᵥ y) = ⟪x, WithLp.toLp 2 (A *ᵥ y)⟫_ℝ := by
          rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    _ = ⟪w.repr x, w.repr (WithLp.toLp 2 (A *ᵥ y))⟫_ℝ := (w.repr.inner_map_map _ _).symm
    _ = ∑ k : ι, lam k * (w.repr x k) ^ 2 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          change (w.repr (WithLp.toLp 2 (A *ᵥ y)) k) * (w.repr x k) = lam k * (w.repr x k) ^ 2
          rw [hrepr k]; ring

variable [DecidableEq V]

/-- If `lam j` is strictly smaller than every other eigenvalue in an orthonormal eigenbasis
`w` of `A`, then `hA.minEigenvalue = lam j`. -/
theorem minEigenvalue_eq_of_strict_min [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp) {j : ι}
    (hmin : ∀ k, k ≠ j → lam j < lam k) :
    hA.minEigenvalue = lam j := by
  refine le_antisymm ?_ (le_minEigenvalue_of_forall_dotProduct hA fun y ↦ ?_)
  · refine minEigenvalue_le_of_eigenvector hA (fun h0 ↦ ?_) (hw j)
    have h1 := orthonormalBasis_dotProduct_self w j
    simp [h0] at h1
  · obtain ⟨hnorm, hquad⟩ := quadForm_eq_sum_of_eigenbasis hA w hw y
    rw [hnorm, hquad, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases hkj : k = j
    · exact hkj ▸ le_rfl
    · exact (hmin k hkj).le

/-- Near `ε = 0`, `(isHermitian_add_smul hA hP ε).minEigenvalue` agrees with the smooth
branch `perturbedEigenvalue` whenever `lam j` is the unique minimum eigenvalue of `A`. -/
theorem eventually_minEigenvalue_eq_perturbedEigenvalue [Nonempty V] {A P : Matrix V V ℝ}
    (hA : A.IsHermitian) (hP : P.IsHermitian)
    (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp) {j : ι}
    (hmin : ∀ k, k ≠ j → lam j < lam k) :
    ∀ᶠ ε in 𝓝 0,
      (isHermitian_add_smul hA hP ε).minEigenvalue =
        perturbedEigenvalue hA w hw (fun _ hk ↦ (hmin _ hk).ne') P ε := by
  classical
  let hsimple : ∀ k, k ≠ j → lam k ≠ lam j := fun _ hk ↦ (hmin _ hk).ne'
  set vHat := perturbedEigenvector hA w hw hsimple P
  set lamHat := perturbedEigenvalue hA w hw hsimple P
  have hv_close : ∀ᶠ ε in 𝓝 0, ‖WithLp.toLp 2 (vHat ε) - w j‖ < 1 / 2 := by
    let L : (V → ℝ) →L[ℝ] EuclideanSpace ℝ V :=
      LinearMap.toContinuousLinearMap (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm.toLinearMap
    have ht := (L.continuous.continuousAt.comp
      (contDiffAt_perturbedEigenvector hA w hw hsimple P).continuousAt).tendsto
    have h0 : L (vHat 0) = w j := by simp [L, vHat, perturbedEigenvector_zero]
    rw [Function.comp_apply, h0] at ht
    exact (tendsto_iff_norm_sub_tendsto_zero.mp ht).eventually (gt_mem_nhds (by norm_num))
  let gap : ℝ :=
    if h : (Finset.univ.erase j).Nonempty then
      (Finset.univ.erase j).inf' h (fun k ↦ lam k - lam j)
    else 1
  have hgap_pos : 0 < gap := by
    dsimp only [gap]
    split_ifs with h
    · exact (Finset.lt_inf'_iff _).mpr fun k hk ↦
        sub_pos.mpr (hmin k (Finset.ne_of_mem_erase hk))
    · norm_num
  have hgap_le : ∀ k ∈ Finset.univ.erase j, lam j + gap ≤ lam k := fun k hk ↦ by
    have hne : (Finset.univ.erase j).Nonempty := ⟨k, hk⟩
    have hle : gap ≤ lam k - lam j := by
      dsimp only [gap]
      split_ifs
      exact Finset.inf'_le (fun k ↦ lam k - lam j) hk
    linarith
  let M : ℝ := max |hP.minEigenvalue| |hP.maxEigenvalue| + 1
  have hM_pos : 0 < M := by positivity
  have hP_bound : ∀ u : V → ℝ, u ⬝ᵥ u = 1 → |u ⬝ᵥ (P *ᵥ u)| ≤ M := fun u hu1 ↦ by
    have hlo := hP.minEigenvalue_mul_dotProduct_le u
    have hhi := hP.dotProduct_le_maxEigenvalue_mul u
    rw [hu1, mul_one] at hlo hhi
    have hm1 := le_max_left |hP.minEigenvalue| |hP.maxEigenvalue|
    have hm2 := le_max_right |hP.minEigenvalue| |hP.maxEigenvalue|
    have ha1 := neg_abs_le hP.minEigenvalue
    have ha2 := le_abs_self hP.maxEigenvalue
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hε_small : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| < gap / (4 * M) := by
    have ht := tendsto_iff_norm_sub_tendsto_zero.mp (continuous_id.tendsto (0 : ℝ))
    filter_upwards [ht.eventually (gt_mem_nhds (by positivity : 0 < gap / (4 * M)))]
      with ε hε
    simpa [Real.norm_eq_abs] using hε
  have hl_close : ∀ᶠ ε in 𝓝 0, lamHat ε < lam j + gap / 2 := by
    have ht := (contDiffAt_perturbedEigenvalue hA w hw hsimple P).continuousAt.tendsto
    rw [perturbedEigenvalue_zero] at ht
    exact ht.eventually (gt_mem_nhds (by linarith))
  filter_upwards [eventually_perturbedEigenpair hA w hw hsimple P, hv_close, hε_small,
    hl_close] with ε ⟨heig, hnorm⟩ hv_lt hε_lt hl_lt
  change (A + ε • P) *ᵥ vHat ε = lamHat ε • vHat ε at heig
  change (w j).ofLp ⬝ᵥ vHat ε = 1 at hnorm
  have hv_ne : vHat ε ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hnorm; norm_num at hnorm
  have hle := minEigenvalue_le_of_eigenvector (isHermitian_add_smul hA hP ε) hv_ne heig
  by_contra hne_eq
  have hlt_strict := lt_of_le_of_ne hle hne_eq
  obtain ⟨u, hu1, hu_eig⟩ :=
    exists_unit_eigenvector_minEigenvalue (isHermitian_add_smul hA hP ε)
  have horth : u ⬝ᵥ vHat ε = 0 := by
    have h1 : (isHermitian_add_smul hA hP ε).minEigenvalue * (u ⬝ᵥ vHat ε) =
        lamHat ε * (u ⬝ᵥ vHat ε) :=
      calc (isHermitian_add_smul hA hP ε).minEigenvalue * (u ⬝ᵥ vHat ε)
          = ((A + ε • P) *ᵥ u) ⬝ᵥ vHat ε := by rw [hu_eig, smul_dotProduct, smul_eq_mul]
        _ = u ⬝ᵥ ((A + ε • P) *ᵥ vHat ε) :=
              (dotProduct_mulVec_of_isHermitian (isHermitian_add_smul hA hP ε)
                u (vHat ε)).symm
        _ = lamHat ε * (u ⬝ᵥ vHat ε) := by rw [heig, dotProduct_smul, smul_eq_mul]
    exact (mul_eq_zero.mp
      (show ((isHermitian_add_smul hA hP ε).minEigenvalue - lamHat ε) * (u ⬝ᵥ vHat ε) = 0 by
        linarith)).resolve_left (sub_ne_zero.mpr hlt_strict.ne)
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 u
  have hnorm_x : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simpa [dotProduct, sq, x, Real.norm_eq_abs] using hu1
    nlinarith [norm_nonneg x]
  have hcj_sq : (w.repr x j) ^ 2 < 1 / 4 := by
    have hx0 : ⟪WithLp.toLp 2 (vHat ε), x⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_toLp_toLp, star_trivial]; exact horth
    have hrepr_j : w.repr x j = ⟪w j - WithLp.toLp 2 (vHat ε), x⟫_ℝ := by
      rw [w.repr_apply_apply, inner_sub_left, hx0, sub_zero]
    have hcj_abs : |w.repr x j| < 1 / 2 := by
      rw [hrepr_j]
      calc |⟪w j - WithLp.toLp 2 (vHat ε), x⟫_ℝ|
          ≤ ‖w j - WithLp.toLp 2 (vHat ε)‖ * ‖x‖ := abs_real_inner_le_norm _ _
        _ = ‖WithLp.toLp 2 (vHat ε) - w j‖ := by rw [hnorm_x, mul_one, norm_sub_rev]
        _ < 1 / 2 := hv_lt
    have hsq_lt := sq_lt_sq.mpr (show |w.repr x j| < |1 / 2| by simpa using hcj_abs)
    nlinarith
  obtain ⟨hu_sum, hu_quad⟩ := quadForm_eq_sum_of_eigenbasis hA w hw u
  have hrest_sum : ∑ k ∈ Finset.univ.erase j, (w.repr x k) ^ 2 = 1 - (w.repr x j) ^ 2 := by
    have hsplit :=
      Finset.add_sum_erase Finset.univ (fun k ↦ (w.repr x k) ^ 2) (Finset.mem_univ j)
    linarith [hu1.symm.trans hu_sum]
  have hAu_gt : lam j + 3 / 4 * gap < u ⬝ᵥ (A *ᵥ u) := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun k ↦ lam k * (w.repr x k) ^ 2)
      (Finset.mem_univ j)
    have hge : ∑ k ∈ Finset.univ.erase j, (lam j + gap) * (w.repr x k) ^ 2 ≤
        ∑ k ∈ Finset.univ.erase j, lam k * (w.repr x k) ^ 2 :=
      Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hgap_le k hk) (sq_nonneg _)
    rw [← Finset.mul_sum, hrest_sum] at hge
    nlinarith [hu_quad, hsplit]
  have hPu_abs : |ε * (u ⬝ᵥ (P *ᵥ u))| < gap / 4 := by
    rw [abs_mul]
    calc |ε| * |u ⬝ᵥ (P *ᵥ u)| ≤ |ε| * M :=
          mul_le_mul_of_nonneg_left (hP_bound u hu1) (abs_nonneg _)
      _ < (gap / (4 * M)) * M := mul_lt_mul_of_pos_right hε_lt hM_pos
      _ = gap / 4 := by field_simp [hM_pos.ne']
  have hμ_eq : (isHermitian_add_smul hA hP ε).minEigenvalue =
      u ⬝ᵥ (A *ᵥ u) + ε * (u ⬝ᵥ (P *ᵥ u)) := by
    have hd := congrArg (u ⬝ᵥ ·) hu_eig
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, hu1, smul_eq_mul, smul_eq_mul, mul_one] at hd
    exact hd.symm
  linarith [abs_lt.mp hPu_abs]

/-- First derivative
`(d/dε)|_{ε=0} (isHermitian_add_smul hA hP ε).minEigenvalue = w_j^T P w_j` at a unique
minimum eigenvalue `lam j`. -/
theorem hasDerivAt_minEigenvalue_add_smul [Nonempty V] {A P : Matrix V V ℝ}
    (hA : A.IsHermitian) (hP : P.IsHermitian)
    (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp) {j : ι}
    (hmin : ∀ k, k ≠ j → lam j < lam k) :
    HasDerivAt (fun ε : ℝ ↦ (isHermitian_add_smul hA hP ε).minEigenvalue)
      ((w j).ofLp ⬝ᵥ (P *ᵥ (w j).ofLp)) 0 :=
  (hasDerivAt_perturbedEigenvalue hA w hw (fun _ hk ↦ (hmin _ hk).ne')
    P).congr_of_eventuallyEq
    (eventually_minEigenvalue_eq_perturbedEigenvalue hA hP w hw hmin)

/-- Second-order Rayleigh–Schrödinger expansion of
`(isHermitian_add_smul hA hP ε).minEigenvalue` up to `O(ε ^ 3)` at a unique minimum
eigenvalue `lam j`. -/
theorem minEigenvalue_add_smul_second_order [Nonempty V] [DecidableEq ι] {A P : Matrix V V ℝ}
    (hA : A.IsHermitian) (hP : P.IsHermitian)
    (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp) {j : ι}
    (hmin : ∀ k, k ≠ j → lam j < lam k) :
    (fun ε ↦ (isHermitian_add_smul hA hP ε).minEigenvalue -
      (lam j + ((w j).ofLp ⬝ᵥ (P *ᵥ (w j).ofLp)) * ε +
        (∑ k ∈ Finset.univ.erase j,
          ((w j).ofLp ⬝ᵥ (P *ᵥ (w k).ofLp)) ^ 2 / (lam j - lam k)) * ε ^ 2))
      =O[𝓝 0] (fun ε ↦ ε ^ 3) := by
  refine (perturbed_eigenvalue_second_order hA hP w hw
    (fun _ hk ↦ (hmin _ hk).ne')).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_minEigenvalue_eq_perturbedEigenvalue hA hP w hw hmin] with ε hε
  rw [hε]

/-- First-order Rayleigh–Schrödinger expansion of
`(isHermitian_add_smul hA hP ε).minEigenvalue` up to `O(ε ^ 2)` at a unique minimum
eigenvalue `lam j`. -/
theorem minEigenvalue_add_smul_first_order [Nonempty V] {A P : Matrix V V ℝ}
    (hA : A.IsHermitian) (hP : P.IsHermitian)
    (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, A *ᵥ (w k).ofLp = lam k • (w k).ofLp) {j : ι}
    (hmin : ∀ k, k ≠ j → lam j < lam k) :
    (fun ε ↦ (isHermitian_add_smul hA hP ε).minEigenvalue -
      (lam j + ((w j).ofLp ⬝ᵥ (P *ᵥ (w j).ofLp)) * ε))
      =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
  classical
  have h3 := minEigenvalue_add_smul_second_order hA hP w hw hmin
  have h3to2 : (fun ε : ℝ ↦ ε ^ 3) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) := by
    refine IsBigO.of_bound 1 ?_
    have h0 := tendsto_iff_norm_sub_tendsto_zero.mp (continuous_id.tendsto (0 : ℝ))
    filter_upwards [h0.eventually (gt_mem_nhds zero_lt_one)] with ε hε
    have habs : |ε| ≤ 1 := by simpa [Real.norm_eq_abs] using hε.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow]
    nlinarith [sq_nonneg |ε|]
  set c₂ : ℝ := ∑ k ∈ Finset.univ.erase j,
    ((w j).ofLp ⬝ᵥ (P *ᵥ (w k).ofLp)) ^ 2 / (lam j - lam k)
  have hc₂ := (isBigO_refl (fun ε : ℝ ↦ ε ^ 2) (𝓝 0)).const_mul_left c₂
  refine ((h3.trans h3to2).add hc₂).congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only [c₂]; ring

end MinEigenvalueIdentification

/-! ### 3. Connected-Graph Laplacian Zero Mode and Universal First-Order Shift -/

section ConnectedLaplacianPerturbation

/-- Constant unit vector `v ↦ 1 / √|V|` on a finite vertex type `V`. -/
noncomputable def lapConstUnitVec (V : Type*) [Fintype V] : V → ℝ :=
  fun _ ↦ 1 / Real.sqrt (Fintype.card V)

/-- Definitional unfolding of `lapConstUnitVec`. -/
theorem lapConstUnitVec_def (V : Type*) [Fintype V] :
    lapConstUnitVec V = fun _ ↦ 1 / Real.sqrt (Fintype.card V) := by rfl

@[simp]
theorem lapConstUnitVec_apply (V : Type*) [Fintype V] (v : V) :
    lapConstUnitVec V v = 1 / Real.sqrt (Fintype.card V) := by rfl

/-- On a nonempty finite vertex set, `lapConstUnitVec V` has unit Euclidean norm squared. -/
theorem dotProduct_lapConstUnitVec_self {V : Type*} [Fintype V] [Nonempty V] :
    lapConstUnitVec V ⬝ᵥ lapConstUnitVec V = 1 := by
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : (1 / Real.sqrt (Fintype.card V)) ^ 2 = 1 / (Fintype.card V : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
  simp only [dotProduct, lapConstUnitVec_apply, ← sq, hsq, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  exact mul_one_div_cancel hpos.ne'

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `lapConstUnitVec V` lies in the kernel of `G.lapMatrix ℝ` for every graph `G`. -/
theorem lapMatrix_mulVec_lapConstUnitVec (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrix ℝ *ᵥ lapConstUnitVec V = 0 := by
  have h : lapConstUnitVec V = (1 / Real.sqrt (Fintype.card V)) • (1 : V → ℝ) := by ext; simp
  rw [h, Matrix.mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero]

/-- Quadratic form of `portProj S` on `lapConstUnitVec V` equals `|S| / |V|`. -/
theorem dotProduct_portProj_lapConstUnitVec (S : Finset V) :
    lapConstUnitVec V ⬝ᵥ (portProj S *ᵥ lapConstUnitVec V) =
      (S.card : ℝ) / (Fintype.card V : ℝ) := by
  rw [dotProduct_portProj_mulVec]
  have hsq : (1 / Real.sqrt (Fintype.card V)) ^ 2 = 1 / (Fintype.card V : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [lapConstUnitVec_apply, hsq, Finset.sum_const, nsmul_eq_mul]; ring

/-- Every connected graph `G` admits an orthonormal eigenbasis of `G.lapMatrix ℝ` whose `0`-th
vector is `lapConstUnitVec V` with eigenvalue `0` and all remaining eigenvalues strictly
positive. -/
theorem exists_orthonormalBasis_lapMatrix_of_connected {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) :
    ∃ (w : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
      (lam : Fin (Fintype.card V) → ℝ),
      (∀ k, G.lapMatrix ℝ *ᵥ (w k).ofLp = lam k • (w k).ofLp) ∧
      (w ⟨0, @Fintype.card_pos V _ hconn.nonempty⟩).ofLp = lapConstUnitVec V ∧
      lam ⟨0, @Fintype.card_pos V _ hconn.nonempty⟩ = 0 ∧
      ∀ k, k ≠ ⟨0, @Fintype.card_pos V _ hconn.nonempty⟩ → 0 < lam k := by
  rcases hconn.nonempty with ⟨v₀⟩
  have hne : Nonempty V := ⟨v₀⟩
  have hpos_card : 0 < Fintype.card V := Fintype.card_pos
  have hpos_real : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hpos_card
  let hL := G.isHermitian_lapMatrix ℝ
  let q := hL.eigenvectorBasis
  have hmin0 : hL.minEigenvalue = 0 := by
    refine le_antisymm ?_ (le_minEigenvalue_of_forall_dotProduct hL fun y ↦ ?_)
    · refine minEigenvalue_le_of_eigenvector (v := lapConstUnitVec V) hL (fun h0 ↦ ?_)
        (by rw [lapMatrix_mulVec_lapConstUnitVec, zero_smul])
      have hself := dotProduct_lapConstUnitVec_self (V := V)
      simp [h0] at hself
    · rw [zero_mul]; exact (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg y
  let eFin := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let idxLast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt hpos_card zero_lt_one⟩
  let i₀ : V := eFin idxLast
  have hi₀_eig : hL.eigenvalues i₀ = 0 := by
    rw [Matrix.IsHermitian.eigenvalues, eFin.symm_apply_apply,
      ← hL.minEigenvalue_eq_eigenvalues₀_last, hmin0]
  have hconst_of_zero : ∀ i : V, hL.eigenvalues i = 0 →
      (∀ u : V, (q i).ofLp u = (q i).ofLp v₀) ∧ (q i).ofLp v₀ ≠ 0 := fun i hi ↦ by
    have hmul0 : G.lapMatrix ℝ *ᵥ (q i).ofLp = 0 := by
      rw [hL.mulVec_eigenvectorBasis i, hi, zero_smul]
    have hreach := (SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable G).mp hmul0
    have hcst : ∀ u : V, (q i).ofLp u = (q i).ofLp v₀ :=
      fun u ↦ hreach u v₀ (hconn.preconnected u v₀)
    refine ⟨hcst, fun hc0 ↦ ?_⟩
    have hunit := orthonormalBasis_dotProduct_self q i
    have hsum0 : (q i).ofLp ⬝ᵥ (q i).ofLp = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by rw [hcst u, hc0, zero_mul]
    linarith
  have hpos_other : ∀ i : V, i ≠ i₀ → 0 < hL.eigenvalues i := fun i hii₀ ↦ by
    refine lt_of_le_of_ne ((G.posSemidef_lapMatrix ℝ).eigenvalues_nonneg i) fun hzero ↦ ?_
    obtain ⟨hcst_i, hne_i⟩ := hconst_of_zero i hzero.symm
    obtain ⟨hcst_0, hne_0⟩ := hconst_of_zero i₀ hi₀_eig
    have horth : ∑ u : V, (q i).ofLp u * (q i₀).ofLp u = 0 :=
      orthonormalBasis_dotProduct_of_ne q hii₀
    have h2 : ∑ _ : V, (q i).ofLp v₀ * (q i₀).ofLp v₀ = 0 :=
      (Finset.sum_congr rfl fun u _ ↦ by rw [hcst_i u, hcst_0 u]).symm.trans horth
    have hprod : (Fintype.card V : ℝ) * ((q i).ofLp v₀ * (q i₀).ofLp v₀) = 0 := by
      simpa [Finset.sum_const, nsmul_eq_mul] using h2
    exact mul_ne_zero hpos_real.ne' (mul_ne_zero hne_i hne_0) hprod
  have hdot_const_zero :
      ∀ k : V, k ≠ i₀ → lapConstUnitVec V ⬝ᵥ (q k).ofLp = 0 := fun k hk ↦ by
    obtain ⟨hcst_0, hne_0⟩ := hconst_of_zero i₀ hi₀_eig
    have horth : ∑ u : V, (q i₀).ofLp u * (q k).ofLp u = 0 :=
      orthonormalBasis_dotProduct_of_ne q hk.symm
    have h1 : (q i₀).ofLp v₀ * ∑ u : V, (q k).ofLp u = 0 := by
      rw [Finset.mul_sum]
      exact (Finset.sum_congr rfl fun u _ ↦ by rw [hcst_0 u]).trans horth
    have hsum0 : ∑ u : V, (q k).ofLp u = 0 := (mul_eq_zero.mp h1).resolve_left hne_0
    simp [dotProduct, ← Finset.mul_sum, hsum0]
  let bV : V → EuclideanSpace ℝ V :=
    fun i ↦ if i = i₀ then WithLp.toLp 2 (lapConstUnitVec V) else q i
  have hbV_orth : Orthonormal ℝ bV := by
    rw [orthonormal_iff_ite]; intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · simp only [bV, hi, hj, ↓reduceIte]; exact dotProduct_lapConstUnitVec_self
    · have hij : i₀ ≠ j := fun h ↦ hj h.symm
      simp only [bV, hi, hj, hij, ↓reduceIte]; exact hdot_const_zero j hj
    · simp only [bV, hi, hj, ↓reduceIte]
      rw [dotProduct_comm]; exact hdot_const_zero i hi
    · simp only [bV, hi, hj, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; exact orthonormalBasis_dotProduct_self q i
      · simp only [hij, ↓reduceIte]; exact orthonormalBasis_dotProduct_of_ne q hij
  let wV := orthonormalBasisOfOrthonormal bV hbV_orth rfl
  let zeroFin : Fin (Fintype.card V) := ⟨0, hpos_card⟩
  let eSwap : V ≃ Fin (Fintype.card V) := eFin.symm.trans (Equiv.swap idxLast zeroFin)
  have heSwap_symm_zero : eSwap.symm zeroFin = i₀ := by simp [eSwap, i₀]
  refine ⟨wV.reindex eSwap, fun k ↦ hL.eigenvalues (eSwap.symm k), ?_, ?_, ?_, ?_⟩
  · intro k
    rw [OrthonormalBasis.reindex_apply]
    simp only [wV, orthonormalBasisOfOrthonormal_apply, bV]
    by_cases hk : eSwap.symm k = i₀
    · simp only [hk, ↓reduceIte, hi₀_eig, zero_smul]; exact lapMatrix_mulVec_lapConstUnitVec G
    · simp only [hk, ↓reduceIte]; exact hL.mulVec_eigenvectorBasis (eSwap.symm k)
  · rw [OrthonormalBasis.reindex_apply, heSwap_symm_zero]
    simp [wV, orthonormalBasisOfOrthonormal_apply, bV]
  · dsimp only; rw [heSwap_symm_zero, hi₀_eig]
  · exact fun k hk ↦ hpos_other (eSwap.symm k) fun heq ↦
      hk (eSwap.symm.injective (heq.trans heSwap_symm_zero.symm))

/-- Second-order Rayleigh–Schrödinger expansion up to `O(ε ^ 3)` for
`(isHermitian_perturbedLaplacian G ε S).minEigenvalue` given any orthonormal Laplacian
eigenbasis `w` with constant `0`-mode `w i₀ = lapConstUnitVec V` and positive non-zero
modes. -/
theorem minEigenvalue_perturbedLaplacian_second_order_of_eigenbasis [Nonempty V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {lam : ι → ℝ}
    (hw : ∀ k, G.lapMatrix ℝ *ᵥ (w k).ofLp = lam k • (w k).ofLp)
    {i₀ : ι} (hw0 : (w i₀).ofLp = lapConstUnitVec V) (hlam0 : lam i₀ = 0)
    (hlam_pos : ∀ j, j ≠ i₀ → 0 < lam j) (S : Finset V) :
    (fun ε ↦ (isHermitian_perturbedLaplacian G ε S).minEigenvalue -
      (((S.card : ℝ) / (Fintype.card V : ℝ)) * ε -
        (1 / (Fintype.card V : ℝ)) *
          (∑ j ∈ Finset.univ.erase i₀, (∑ p ∈ S, (w j).ofLp p) ^ 2 / lam j) * ε ^ 2))
      =O[𝓝 0] (fun ε ↦ ε ^ 3) := by
  have hmin : ∀ j, j ≠ i₀ → lam i₀ < lam j := fun j hj ↦ hlam0 ▸ hlam_pos j hj
  have h3 := minEigenvalue_add_smul_second_order (G.isHermitian_lapMatrix ℝ)
    (isHermitian_portProj S) w hw hmin
  have h1 : (w i₀).ofLp ⬝ᵥ (portProj S *ᵥ (w i₀).ofLp) =
      (S.card : ℝ) / (Fintype.card V : ℝ) := by rw [hw0, dotProduct_portProj_lapConstUnitVec]
  have h2 : (∑ j ∈ Finset.univ.erase i₀,
      ((w i₀).ofLp ⬝ᵥ (portProj S *ᵥ (w j).ofLp)) ^ 2 / (lam i₀ - lam j)) =
      -(1 / (Fintype.card V : ℝ)) *
        ∑ j ∈ Finset.univ.erase i₀, (∑ p ∈ S, (w j).ofLp p) ^ 2 / lam j := by
    rw [hlam0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdot_j : (w i₀).ofLp ⬝ᵥ (portProj S *ᵥ (w j).ofLp) =
        (1 / Real.sqrt (Fintype.card V)) * ∑ p ∈ S, (w j).ofLp p := by
      rw [hw0]; simp [dotProduct, portProj_mulVec_apply, Finset.sum_ite_mem, Finset.mul_sum]
    have hsq_sqrt : (1 / Real.sqrt (Fintype.card V)) ^ 2 = 1 / (Fintype.card V : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hdot_j, mul_pow, hsq_sqrt, zero_sub, div_neg]; ring
  refine h3.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only
  have heq :
      (isHermitian_add_smul (G.isHermitian_lapMatrix ℝ)
        (isHermitian_portProj S) ε).minEigenvalue =
          (isHermitian_perturbedLaplacian G ε S).minEigenvalue :=
    Matrix.IsHermitian.minEigenvalue_congr (perturbedLaplacian_def G ε S).symm _ _
  rw [heq, h1, h2, hlam0, zero_add]
  ring

/-- Universal first-order derivative
`(d/dε)|_{ε=0} (isHermitian_perturbedLaplacian G ε S).minEigenvalue = |S| / |V|` on any
connected graph `G`. -/
theorem hasDerivAt_minEigenvalue_perturbedLaplacian [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (S : Finset V) :
    HasDerivAt (fun ε ↦ (isHermitian_perturbedLaplacian G ε S).minEigenvalue)
      ((S.card : ℝ) / (Fintype.card V : ℝ)) 0 := by
  obtain ⟨w, lam, hw, hw0, hlam0, hlam_pos⟩ :=
    exists_orthonormalBasis_lapMatrix_of_connected hconn
  have hd := hasDerivAt_minEigenvalue_add_smul (G.isHermitian_lapMatrix ℝ)
    (isHermitian_portProj S) w hw (fun k hk ↦ hlam0 ▸ hlam_pos k hk)
  rw [hw0, dotProduct_portProj_lapConstUnitVec] at hd
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ ?_)
  dsimp only
  exact Matrix.IsHermitian.minEigenvalue_congr (perturbedLaplacian_def G ε S) _ _

/-- Universal first-order `O(ε ^ 2)` expansion
`(isHermitian_perturbedLaplacian G ε S).minEigenvalue = (|S| / |V|) ε + O(ε ^ 2)` on any
connected graph `G`. -/
theorem minEigenvalue_perturbedLaplacian_first_order [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (S : Finset V) :
    (fun ε ↦ (isHermitian_perturbedLaplacian G ε S).minEigenvalue -
      ((S.card : ℝ) / (Fintype.card V : ℝ)) * ε)
      =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
  obtain ⟨w, lam, hw, hw0, hlam0, hlam_pos⟩ :=
    exists_orthonormalBasis_lapMatrix_of_connected hconn
  have h1 := minEigenvalue_add_smul_first_order (G.isHermitian_lapMatrix ℝ)
    (isHermitian_portProj S) w hw (fun k hk ↦ hlam0 ▸ hlam_pos k hk)
  refine h1.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only
  have heq :
      (isHermitian_add_smul (G.isHermitian_lapMatrix ℝ)
        (isHermitian_portProj S) ε).minEigenvalue =
          (isHermitian_perturbedLaplacian G ε S).minEigenvalue :=
    Matrix.IsHermitian.minEigenvalue_congr (perturbedLaplacian_def G ε S).symm _ _
  rw [heq, hlam0, zero_add, hw0, dotProduct_portProj_lapConstUnitVec]

/-- First-order approximation `(k / |V|) ε + O(ε ^ 2)` and derivative `k / |V|` at `ε = 0` for
any connected graph `G` and `k`-element port set `S` (`S.card = k`). -/
theorem minEigenvalue_perturbedLaplacian_first_order_card [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {S : Finset V} {k : ℕ} (hcard : S.card = k) :
    HasDerivAt (fun ε ↦ (isHermitian_perturbedLaplacian G ε S).minEigenvalue)
        ((k : ℝ) / (Fintype.card V : ℝ)) 0 ∧
      (fun ε ↦ (isHermitian_perturbedLaplacian G ε S).minEigenvalue -
        ((k : ℝ) / (Fintype.card V : ℝ)) * ε)
        =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
  subst hcard
  exact ⟨hasDerivAt_minEigenvalue_perturbedLaplacian hconn S,
    minEigenvalue_perturbedLaplacian_first_order hconn S⟩

/-- Independence of edge count and port indices up to first order in `ε`: for any two
connected graphs `G₁, G₂` on `V` (regardless of their edge counts) and any two `k`-element
subsets `S₁, S₂`, the perturbed smallest eigenvalues share the exact first derivative
`k / |V|` at `ε = 0` and differ by `O(ε ^ 2)`. -/
theorem minEigenvalue_perturbedLaplacian_first_order_independent [Nonempty V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected)
    {S₁ S₂ : Finset V} {k : ℕ} (hcard₁ : S₁.card = k) (hcard₂ : S₂.card = k) :
    deriv (fun ε ↦ (isHermitian_perturbedLaplacian G₁ ε S₁).minEigenvalue) 0 =
        (k : ℝ) / (Fintype.card V : ℝ) ∧
      deriv (fun ε ↦ (isHermitian_perturbedLaplacian G₂ ε S₂).minEigenvalue) 0 =
        (k : ℝ) / (Fintype.card V : ℝ) ∧
      (fun ε ↦ (isHermitian_perturbedLaplacian G₁ ε S₁).minEigenvalue -
        (isHermitian_perturbedLaplacian G₂ ε S₂).minEigenvalue)
        =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
  obtain ⟨hd₁, ho₁⟩ := minEigenvalue_perturbedLaplacian_first_order_card hconn₁ hcard₁
  obtain ⟨hd₂, ho₂⟩ := minEigenvalue_perturbedLaplacian_first_order_card hconn₂ hcard₂
  refine ⟨hd₁.deriv, hd₂.deriv, ?_⟩
  refine (ho₁.sub ho₂).congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only; ring

end ConnectedLaplacianPerturbation

end Papers.arxiv_2406_05512
