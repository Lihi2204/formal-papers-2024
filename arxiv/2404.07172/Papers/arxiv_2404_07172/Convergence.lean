module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neel Mishra, Bamdev Mishra, Pratik
   Jawanpuria, Pawan Kumar, "A Gauss-Newton Approach for Min-Max Optimization in Generative
   Adversarial Networks", arXiv:2404.07172 (v1), https://arxiv.org/abs/2404.07172. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2404_07172.FixedPointRate
public import Papers.arxiv_2404_07172.SaddleSpectrum
public import Papers.arxiv_2404_07172.Solver

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Fixed-Point Regularity, Preconditioned Definiteness, and Local Convergence

Integration of the Gauss–Newton min-max solver (`Papers.arxiv_2404_07172.Solver`),
saddle-point Jacobian spectral theory and Hurwitz step-size criterion
(`Papers.arxiv_2404_07172.SaddleSpectrum`), and Ostrowski $R$-linear convergence rate theory
(`Papers.arxiv_2404_07172.FixedPointRate`) for `arXiv:2404.07172v1` ("A Gauss-Newton Approach
for Min-Max Optimization in Generative Adversarial Networks").

## Main declarations

* `Papers.arxiv_2404_07172.contDiffOn_fixedPointMap` and
  `Papers.arxiv_2404_07172.hasFDerivAt_fixedPointMap`: $C^1$ regularity of the Gauss–Newton
  fixed-point operator on open sets and its general product-rule Fréchet derivative.
* `Papers.arxiv_2404_07172.precondMatrix_mul_minimaxJacobianMatrix_of_stationary`,
  `Papers.arxiv_2404_07172.isSpectralNegDef_precondMatrix_mul_minimaxJacobianMatrix`,
  `Papers.arxiv_2404_07172.exists_lam_lt_one_isSpectralNegDef_precondMatrix_mul`, and
  `Papers.arxiv_2404_07172.isSpectralNegDef_neg_precondMatrix_mul_minimaxJacobianMatrix`:
  stationary reduction $A(\bar{p}) v'(\bar{p}) = (1/\lambda - 1) v'(\bar{p})$ and spectral
  negative definiteness for $\lambda \in (0, 1)$, together with the counterexamples
  `Papers.arxiv_2404_07172.skewBilinearGame`
  (`not_isSpectralNegDef_precondMatrix_mul_skewBilinearGame`)
  and `not_isSpectralNegDef_precondMatrix_mul_bilinearSaddleGame`.
* `Papers.arxiv_2404_07172.complexifiedSpectrum_fderiv_fixedPointMap_of_stationary`,
  `Papers.arxiv_2404_07172.eigenvalues_fderiv_fixedPointMap_norm_lt_one_iff`,
  `Papers.arxiv_2404_07172.fixedPointMap_locally_convergent`,
  `Papers.arxiv_2404_07172.algOneIter_locally_convergent`,
  `Papers.arxiv_2404_07172.exists_stepSize_algOneIter_locally_convergent`,
  `Papers.arxiv_2404_07172.algOneIter_locally_convergent_of_maxMinPosDef`, and
  `Papers.arxiv_2404_07172.algOneIter_descentAscent_locally_convergent_of_minMaxPosDef`:
  end-to-end local $R$-linear convergence theorems for the fixed-point map and Algorithm 1,
  plus the large-step divergence counterexample
  `Papers.arxiv_2404_07172.not_tendsto_algOneIter_large_step` (`decoupledStableGame`).
* `Papers.arxiv_2404_07172.coupledQuadraticGame_algOneIter_convergence_witness` and
  `Papers.arxiv_2404_07172.algOneFlopCount_isBigO`: concrete non-degenerate convergence witness
  and asymptotic $\mathcal{O}(m + n)$ per-step operation complexity.

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.07172v1`):

* Section 3 (Eq. (8), line 355): `contDiffOn_fixedPointMap`,
  `hasFDerivAt_fixedPointMap`.
* Section 3 (unnumbered Lemma, lines 368–381):
  `precondMatrix_mul_minimaxJacobianMatrix_of_stationary`,
  `isSpectralNegDef_precondMatrix_mul_minimaxJacobianMatrix`,
  `exists_lam_lt_one_isSpectralNegDef_precondMatrix_mul`,
  `isSpectralNegDef_neg_precondMatrix_mul_minimaxJacobianMatrix`,
  `not_isSpectralNegDef_precondMatrix_mul_skewBilinearGame`,
  `not_isSpectralNegDef_precondMatrix_mul_bilinearSaddleGame`.
* Section 3 (unnumbered Corollary, lines 396–401):
  `complexifiedSpectrum_fderiv_fixedPointMap_of_stationary`,
  `eigenvalues_fderiv_fixedPointMap_norm_lt_one_iff`,
  `fixedPointMap_locally_convergent`,
  `algOneIter_locally_convergent`,
  `exists_stepSize_algOneIter_locally_convergent`,
  `algOneIter_locally_convergent_of_maxMinPosDef`,
  `algOneIter_descentAscent_locally_convergent_of_minMaxPosDef`,
  `not_tendsto_algOneIter_large_step`.
* Section 4.4 (lines 820–821): `algOneFlopCount_isBigO`.

## Formalization Notes

* In Section 3 (`main.tex`, `arXiv:2404.07172v1`), the unnumbered
  lemma at lines 368–370 asserts that at any stationary point $\bar{p}$ of $v$,
  $A(\bar{p}) v'(\bar{p})$ is negative definite for some $\lambda < 1$, omitting both that
  $v'(\bar{p})$ has eigenvalues with strictly negative real part and that $\lambda > 0$. On
  `skewBilinearGame` ($f(x, y) = x_0 y_0$), $(0, 0)$ is both stationary and a global Nash
  equilibrium, yet $A(0, 0) v'(0, 0)$ has purely imaginary eigenvalues $\pm i(1/\lambda - 1)$
  for every $\lambda \ne 0$ (`not_isSpectralNegDef_precondMatrix_mul_skewBilinearGame`); on
  `bilinearSaddleGame` ($f(x, y) = x_0^2 - y_0^2$), $(0, 0)$ is a strict local Nash equilibrium,
  yet $A(0, 0) v'(0, 0)$ has positive eigenvalue $2(1/\lambda - 1)$ for every
  $\lambda \in (0, 1)$ (`not_isSpectralNegDef_precondMatrix_mul_bilinearSaddleGame`).
* In Section 3, the unnumbered convergence corollary at lines 396–398 omits from its statement the
  step-size restriction $\lambda \in (0, 1)$ and
  $0 < h(1/\lambda - 1) < \mathrm{hurwitzStepBound}(\xi)$ (used in its proof at line 400) as well
  as $C^2$ regularity near $\bar{p}$. On `decoupledStableGame` ($f(x, y) = -x_0^2 + y_0^2$),
  $v'(0, 0) = -2 I_2$ has eigenvalues $-2$ with negative real part, yet for $\lambda = 1/2$ and
  $h = 51/49$ ($\sigma = 51/49 > \mathrm{hurwitzStepBound}(-2) = 1$), every open neighborhood of
  $(0, 0)$ contains points whose iterates stay bounded away from $(0, 0)$
  (`not_tendsto_algOneIter_large_step`).
-/

public section

open Filter Matrix Metric Set Topology
open scoped Asymptotics BigOperators ContDiff InnerProductSpace

namespace Papers.arxiv_2404_07172

/-! ### 1. Smoothness and General Jacobian of the Fixed-Point Operator -/

section FixedPointRegularity

variable {m n : ℕ}

private noncomputable def minimaxFieldLinearMap (m n : ℕ) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m ⊕ Fin n) where
  toFun L :=
    let inlL := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))
    let inrL := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))
    let dx := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm (L.comp inlL)
    let dy := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (L.comp inrL)
    WithLp.toLp 2 (Sum.elim dx.ofLp (-dy.ofLp))
  map_add' L₁ L₂ := by
    ext (i | j)
    · simp only [WithLp.ofLp_add, Pi.add_apply, Sum.elim_inl,
        ContinuousLinearMap.add_comp, map_add]
    · simp only [WithLp.ofLp_add, Pi.add_apply, Sum.elim_inr, Pi.neg_apply,
        ContinuousLinearMap.add_comp, map_add, neg_add]
  map_smul' c L := by
    ext (i | j)
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, Sum.elim_inl,
        ContinuousLinearMap.smul_comp, map_smul, RingHom.id_apply]
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, Sum.elim_inr, Pi.neg_apply,
        ContinuousLinearMap.smul_comp, map_smul, RingHom.id_apply, smul_neg]

private noncomputable def minimaxFieldCLM (m n : ℕ) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
  (minimaxFieldLinearMap m n).toContinuousLinearMap

private lemma minimaxField_eq_clm_fderiv
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ (Function.uncurry f) p) :
    minimaxField f p = minimaxFieldCLM m n (fderiv ℝ (Function.uncurry f) p) := by
  let inlL := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))
  let inrL := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))
  ext (i | j)
  · have hmap : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ (z, p.2)) inlL p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    have hcomp : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin m) ↦ f u p.2)
        ((fderiv ℝ (Function.uncurry f) p).comp inlL) p.1 := by
      change HasFDerivAt (Function.uncurry f ∘ fun z : EuclideanSpace ℝ (Fin m) ↦ (z, p.2))
        ((fderiv ℝ (Function.uncurry f) p).comp inlL) p.1
      exact hf.hasFDerivAt.comp p.1 hmap
    rw [minimaxField_apply, minimaxVec_inl, gradX_apply, hcomp.fderiv]
    change _ = ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
      ((fderiv ℝ (Function.uncurry f) p).comp inlL)).ofLp i
    have hi : ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
        ((fderiv ℝ (Function.uncurry f) p).comp inlL)).ofLp i =
        ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
          ((fderiv ℝ (Function.uncurry f) p).comp inlL),
          EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
      simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    rw [hi, InnerProductSpace.toDual_symm_apply]
  · have hmap : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (p.1, z)) inrL p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hcomp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ f p.1 w)
        ((fderiv ℝ (Function.uncurry f) p).comp inrL) p.2 := by
      change HasFDerivAt (Function.uncurry f ∘ fun z : EuclideanSpace ℝ (Fin n) ↦ (p.1, z))
        ((fderiv ℝ (Function.uncurry f) p).comp inrL) p.2
      exact hf.hasFDerivAt.comp p.2 hmap
    rw [minimaxField_apply, minimaxVec_inr, gradY_apply, hcomp.fderiv]
    change _ = -((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      ((fderiv ℝ (Function.uncurry f) p).comp inrL)).ofLp j
    have hj : ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        ((fderiv ℝ (Function.uncurry f) p).comp inrL)).ofLp j =
        ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
          ((fderiv ℝ (Function.uncurry f) p).comp inrL),
          EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
      simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    rw [hj, InnerProductSpace.toDual_symm_apply]

private lemma fixedPointMap_eq_scalar_smul
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    fixedPointMap f h lam p =
      p + h • (prodSumEquiv m n).symm
        ((1 / (lam + ‖minimaxField f p‖ ^ 2) - 1) • minimaxField f p) := by
  have hvv_nn : 0 ≤ minimaxVec f p ⬝ᵥ minimaxVec f p :=
    Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
  have hden : lam + minimaxVec f p ⬝ᵥ minimaxVec f p ≠ 0 := by linarith
  have hnorm : ‖minimaxField f p‖ ^ 2 = minimaxVec f p ⬝ᵥ minimaxVec f p := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [minimaxField_apply, dotProduct, sq]
  rw [fixedPointMap_def, precondMatrix_mulVec_eq hlam.ne' hden, ← hnorm]
  rfl

private lemma contDiffOn_minimaxField
    {Ω : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) Ω) :
    ContDiffOn ℝ 1 (minimaxField f) Ω := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ (Function.uncurry f)) Ω := by
    rw [hΩ.contDiffOn_iff]
    intro p hp
    exact (hf.contDiffAt (hΩ.mem_nhds hp)).fderiv_right (m := 1) (by norm_num)
  have hcomp : ContDiffOn ℝ 1
      (fun p ↦ minimaxFieldCLM m n (fderiv ℝ (Function.uncurry f) p)) Ω :=
    (minimaxFieldCLM m n).contDiff.comp_contDiffOn hfd
  refine hcomp.congr fun p hp ↦ ?_
  have hdiff : DifferentiableAt ℝ (Function.uncurry f) p :=
    (hf.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hp)
  exact minimaxField_eq_clm_fderiv hdiff

/-- If `f` is $C^2$ on an open set `Ω` and `0 < λ`, then `fixedPointMap f h lam` is $C^1$ on
`Ω`. -/
theorem contDiffOn_fixedPointMap
    {Ω : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) Ω)
    (h : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ContDiffOn ℝ 1 (fixedPointMap f h lam) Ω := by
  have hV : ContDiffOn ℝ 1 (minimaxField f) Ω := contDiffOn_minimaxField hΩ hf
  have hnorm : ContDiffOn ℝ 1 (fun p ↦ ‖minimaxField f p‖ ^ 2) Ω :=
    (contDiff_norm_sq ℝ (n := 1)).comp_contDiffOn hV
  have hden : ContDiffOn ℝ 1 (fun p ↦ lam + ‖minimaxField f p‖ ^ 2) Ω :=
    contDiffOn_const.add hnorm
  have hinv : ContDiffOn ℝ 1 (fun p ↦ (lam + ‖minimaxField f p‖ ^ 2)⁻¹) Ω :=
    hden.inv fun p _ ↦ by positivity
  have hc : ContDiffOn ℝ 1 (fun p ↦ 1 / (lam + ‖minimaxField f p‖ ^ 2) - 1) Ω := by
    simpa only [one_div] using hinv.sub contDiffOn_const
  have hfull : ContDiffOn ℝ 1
      (fun p ↦ p + h • (prodSumEquiv m n).symm
        ((1 / (lam + ‖minimaxField f p‖ ^ 2) - 1) • minimaxField f p)) Ω :=
    contDiffOn_id.add
      (((prodSumEquiv m n).symm.contDiff.comp_contDiffOn (hc.smul hV)).const_smul h)
  exact hfull.congr fun p _ ↦ fixedPointMap_eq_scalar_smul f h hlam p

/-- General product-rule Fréchet derivative of `fixedPointMap f h lam` at any $C^2$ point `p`
for `0 < λ`, formalizing $F'(p) = I + h A(p) v'(p) + h A'(p) v(p)$. -/
theorem hasFDerivAt_fixedPointMap
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) p) :
    let E := prodSumEquiv m n
    let J : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
        EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
      (minimaxJacobianMatrix f p).toEuclideanLin.toContinuousLinearMap.comp E.toContinuousLinearMap
    let v : EuclideanSpace ℝ (Fin m ⊕ Fin n) := minimaxField f p
    let d : ℝ := lam + ‖v‖ ^ 2
    HasFDerivAt (fixedPointMap f h lam)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) +
        h • (E.symm.toContinuousLinearMap.comp
          ((1 / d - 1) • J +
            (((-2 / d ^ 2) • ((InnerProductSpace.toDual ℝ
              (EuclideanSpace ℝ (Fin m ⊕ Fin n)) v).comp J)).smulRight v))))
      p := by
  intro E J v d
  have hV : HasFDerivAt (minimaxField f) J p := by
    have h1 := (hasFDerivAt_minimaxField f hf).comp p E.hasFDerivAt
    simpa only [J, E, Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using h1
  have hd_ne : d ≠ 0 := by positivity
  have hden := (hasFDerivAt_const lam p).fun_add hV.norm_sq
  have hinv := (hasFDerivAt_inv hd_ne).comp p hden
  have hc := hinv.sub_const (1 : ℝ)
  have hsmul := hc.smul hV
  have hfull := (hasFDerivAt_id p).add ((E.symm.hasFDerivAt.comp p hsmul).const_smul h)
  have heq : fixedPointMap f h lam =
      fun q ↦ q + h • E.symm (((lam + ‖minimaxField f q‖ ^ 2)⁻¹ - 1) • minimaxField f q) := by
    ext1 q
    rw [fixedPointMap_eq_scalar_smul f h hlam q, one_div]
  rw [heq]
  refine hfull.congr_fderiv ?_
  have hlin :
      (((fun x : ℝ ↦ x⁻¹) ∘ fun i ↦ lam + ‖minimaxField f i‖ ^ 2) p - 1) • J +
        ((ContinuousLinearMap.toSpanSingleton ℝ (-(d ^ 2)⁻¹)).comp
          (0 + (2 : ℕ) • (innerSL ℝ (minimaxField f p)).comp J)).smulRight
          (minimaxField f p) =
        (1 / d - 1) • J +
          (((-2 / d ^ 2) • ((InnerProductSpace.toDual ℝ
            (EuclideanSpace ℝ (Fin m ⊕ Fin n)) v).comp J)).smulRight v) := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    ext k
    simp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, zero_add, innerSL_apply_apply,
      ContinuousLinearMap.toSpanSingleton_apply, InnerProductSpace.toDual_apply_apply,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul,
      Nat.cast_ofNat, smul_eq_mul]
    change (d⁻¹ - 1) * (J w).ofLp k +
        ((2 * ⟪v, J w⟫_ℝ) * (-(d ^ 2)⁻¹)) * v.ofLp k =
      (1 / d - 1) * (J w).ofLp k + ((-2 / d ^ 2) * ⟪v, J w⟫_ℝ) * v.ofLp k
    field_simp [hd_ne]
  exact congrArg
    (fun T ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) +
      h • E.symm.toContinuousLinearMap.comp T)
    hlin

end FixedPointRegularity

/-! ### 2. Preconditioned Jacobian Definiteness and Counterexamples -/

section PreconditionedJacobian

variable {m n : ℕ}

/-- At any stationary point `pBar` (`minimaxVec f pBar = 0`) and `λ ≠ 0`, the preconditioned
Jacobian satisfies `A(pBar) v'(pBar) = (1 / λ - 1) v'(pBar)`. -/
theorem precondMatrix_mul_minimaxJacobianMatrix_of_stationary
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    {lam : ℝ} (hlam : lam ≠ 0)
    (pBar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
    (hv : minimaxVec f pBar = 0) :
    precondMatrix lam (minimaxVec f pBar) * minimaxJacobianMatrix f pBar =
      (1 / lam - 1) • minimaxJacobianMatrix f pBar := by
  rw [hv, precondMatrix_zero hlam, smul_mul_assoc, one_mul]

/-- If `pBar` is a stationary point of `minimaxVec f`, `minimaxJacobianMatrix f pBar` is
spectrally negative definite, and `λ ∈ (0, 1)`, then `A(pBar) v'(pBar)` is spectrally negative
definite. -/
theorem isSpectralNegDef_precondMatrix_mul_minimaxJacobianMatrix
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (pBar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
    (hv : minimaxVec f pBar = 0)
    (hspec : IsSpectralNegDef (minimaxJacobianMatrix f pBar)) :
    IsSpectralNegDef (precondMatrix lam (minimaxVec f pBar) * minimaxJacobianMatrix f pBar) := by
  rw [precondMatrix_mul_minimaxJacobianMatrix_of_stationary f hlam0.ne' pBar hv]
  have hpos : 0 < 1 / lam - 1 := sub_pos.mpr (one_lt_one_div hlam0 hlam1)
  exact (isSpectralNegDef_smul_iff_of_pos (minimaxJacobianMatrix f pBar) hpos).mpr hspec

/-- Under stationary `minimaxVec f pBar = 0` and spectral negative definiteness of
`minimaxJacobianMatrix f pBar`, there exists `λ ∈ (0, 1)` such that `A(pBar) v'(pBar)` is
spectrally negative definite. -/
theorem exists_lam_lt_one_isSpectralNegDef_precondMatrix_mul
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (pBar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
    (hv : minimaxVec f pBar = 0)
    (hspec : IsSpectralNegDef (minimaxJacobianMatrix f pBar)) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      IsSpectralNegDef
        (precondMatrix lam (minimaxVec f pBar) * minimaxJacobianMatrix f pBar) :=
  ⟨1 / 2, by norm_num, by norm_num,
    isSpectralNegDef_precondMatrix_mul_minimaxJacobianMatrix f
      (by norm_num) (by norm_num) pBar hv hspec⟩

/-- Dual min-max counterpart: if `pBar` is stationary, `-minimaxJacobianMatrix f pBar` is
spectrally negative definite, and `λ ∈ (0, 1)`, then `-(A(pBar) v'(pBar))` is spectrally
negative definite. -/
theorem isSpectralNegDef_neg_precondMatrix_mul_minimaxJacobianMatrix
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (pBar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
    (hv : minimaxVec f pBar = 0)
    (hspec : IsSpectralNegDef (-minimaxJacobianMatrix f pBar)) :
    IsSpectralNegDef
      (-(precondMatrix lam (minimaxVec f pBar) * minimaxJacobianMatrix f pBar)) := by
  rw [precondMatrix_mul_minimaxJacobianMatrix_of_stationary f hlam0.ne' pBar hv, ← smul_neg]
  have hpos : 0 < 1 / lam - 1 := sub_pos.mpr (one_lt_one_div hlam0 hlam1)
  exact (isSpectralNegDef_smul_iff_of_pos (-minimaxJacobianMatrix f pBar) hpos).mpr hspec

/-- Purely bilinear zero-sum game `f(x, y) = x₀ y₀` on `ℝ¹ × ℝ¹`: `(0, 0)` is a stationary point
and global Nash equilibrium whose minimax Jacobian `[[0, 1], [-1, 0]]` has purely imaginary
eigenvalues `±i`. -/
@[expose] def skewBilinearGame : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun x y ↦ x.ofLp 0 * y.ofLp 0

theorem skewBilinearGame_def :
    skewBilinearGame =
      fun x y : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0 * y.ofLp 0 := rfl

@[simp, grind =]
theorem skewBilinearGame_apply (x y : EuclideanSpace ℝ (Fin 1)) :
    skewBilinearGame x y = x.ofLp 0 * y.ofLp 0 := rfl

/-- `(0, 0)` is a min-max local Nash equilibrium of `skewBilinearGame`. -/
theorem isLocalNashEq_skewBilinearGame_zero :
    IsLocalNashEq skewBilinearGame (0, 0) := by
  rw [isLocalNashEq_iff]
  exact ⟨1, zero_lt_one, fun p _ ↦ by simp⟩

/-- `(0, 0)` is a max-min local Nash equilibrium of `skewBilinearGame`. -/
theorem isMaxMinLocalNashEq_skewBilinearGame_zero :
    IsMaxMinLocalNashEq skewBilinearGame (0, 0) := by
  rw [isMaxMinLocalNashEq_iff]
  exact ⟨1, zero_lt_one, fun p _ ↦ by simp⟩

private noncomputable def coordX1 :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ _ _)

private noncomputable def coordY1 :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)

@[simp]
private lemma coordX1_apply (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    coordX1 p = p.1.ofLp 0 := rfl

@[simp]
private lemma coordY1_apply (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    coordY1 p = p.2.ofLp 0 := rfl

/-- `(0, 0)` is a stationary point of `minimaxVec skewBilinearGame`. -/
theorem minimaxVec_skewBilinearGame_zero :
    minimaxVec skewBilinearGame (0, 0) = 0 := by
  have hdx : DifferentiableAt ℝ (fun u ↦ skewBilinearGame u 0) 0 := by
    simp [skewBilinearGame_apply]
  have hdy : DifferentiableAt ℝ (fun w ↦ skewBilinearGame 0 w) 0 := by
    simp [skewBilinearGame_apply]
  exact minimaxVec_eq_zero_of_isLocalNashEq isLocalNashEq_skewBilinearGame_zero hdx hdy

private lemma contDiff_skewBilinearGame :
    ContDiff ℝ ⊤ (Function.uncurry skewBilinearGame) := by
  have heq : Function.uncurry skewBilinearGame = fun p ↦ coordX1 p * coordY1 p := rfl
  rw [heq]
  exact coordX1.contDiff.mul coordY1.contDiff

private lemma fderiv_fderiv_uncurry_skewBilinearGame
    (p v₁ v₂ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fderiv ℝ (Function.uncurry skewBilinearGame)) p v₁ v₂ =
      coordY1 v₁ * coordX1 v₂ + coordX1 v₁ * coordY1 v₂ := by
  have hfd : fderiv ℝ (Function.uncurry skewBilinearGame) =
      fun q ↦ coordY1 q • coordX1 + coordX1 q • coordY1 := by
    refine funext fun q ↦ ContinuousLinearMap.ext fun w ↦ ?_
    have hmul := (coordX1.hasFDerivAt (x := q)).fun_mul (coordY1.hasFDerivAt (x := q))
    change fderiv ℝ (fun z ↦ coordX1 z * coordY1 z) q w = _
    rw [hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rw [hfd]
  have hd : HasFDerivAt (fun q ↦ coordY1 q • coordX1 + coordX1 q • coordY1)
      (coordY1.smulRight coordX1 + coordX1.smulRight coordY1) p :=
    (coordY1.hasFDerivAt.smul_const coordX1).fun_add (coordX1.hasFDerivAt.smul_const coordY1)
  rw [hd.fderiv]
  simp

private lemma minimaxVec_bilinearSaddleGame_zero :
    minimaxVec bilinearSaddleGame (0, 0) = 0 := by
  let px : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hfx : (fun u : EuclideanSpace ℝ (Fin 1) ↦ bilinearSaddleGame u 0) =
      fun u ↦ px u ^ 2 := by
    ext u
    simp [bilinearSaddleGame_apply, px]
  have hfy : (fun w : EuclideanSpace ℝ (Fin 1) ↦ bilinearSaddleGame 0 w) =
      fun w ↦ -(px w ^ 2) := by
    ext w
    simp [bilinearSaddleGame_apply, px]
  have hdx : DifferentiableAt ℝ (fun u ↦ bilinearSaddleGame u 0) 0 := by
    rw [hfx]
    exact px.differentiableAt.pow 2
  have hdy : DifferentiableAt ℝ (fun w ↦ bilinearSaddleGame 0 w) 0 := by
    rw [hfy]
    exact (px.differentiableAt.pow 2).neg
  exact minimaxVec_eq_zero_of_isLocalNashEq
    isStrictLocalNashEq_bilinearSaddleGame_zero.isLocalNashEq hdx hdy

/-- Counterexample to the unguarded preconditioned-Jacobian lemma: for `skewBilinearGame`, `(0, 0)`
is both stationary and a global Nash equilibrium, yet `A(0, 0) v'(0, 0)` has purely imaginary
eigenvalues `±i (1/λ - 1)` of real part `0` and is not spectrally negative definite for any
`λ ≠ 0`. -/
theorem not_isSpectralNegDef_precondMatrix_mul_skewBilinearGame
    {lam : ℝ} (hlam : lam ≠ 0) :
    ¬ IsSpectralNegDef
      (precondMatrix lam (minimaxVec skewBilinearGame (0, 0)) *
        minimaxJacobianMatrix skewBilinearGame (0, 0)) := by
  rw [precondMatrix_mul_minimaxJacobianMatrix_of_stationary skewBilinearGame hlam (0, 0)
    minimaxVec_skewBilinearGame_zero]
  set c : ℝ := 1 / lam - 1
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he0 : e0.ofLp 0 = 1 := by simp [e0]
  have hf : ContDiffAt ℝ 2 (Function.uncurry skewBilinearGame)
      ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))) :=
    (contDiff_skewBilinearGame.contDiffAt
      (x := ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))))).of_le (by simp)
  have hxx : hessXX skewBilinearGame 0 0 0 0 = 0 := by
    have h1 := fderiv_fderiv_uncurry_eq skewBilinearGame hf e0 e0 0 0
    have h2 := fderiv_fderiv_uncurry_skewBilinearGame (0, 0) (e0, 0) (e0, 0)
    simp only [WithLp.ofLp_zero, Pi.zero_apply, dotProduct, mulVec, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, he0, coordX1_apply, coordY1_apply]
      at h1 h2
    linarith
  have hxy : hessXY skewBilinearGame 0 0 0 0 = 1 := by
    have h1 := fderiv_fderiv_uncurry_eq skewBilinearGame hf e0 0 0 e0
    have h2 := fderiv_fderiv_uncurry_skewBilinearGame (0, 0) (e0, 0) (0, e0)
    simp only [WithLp.ofLp_zero, Pi.zero_apply, dotProduct, mulVec, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, he0, coordX1_apply, coordY1_apply]
      at h1 h2
    linarith
  have hyx : hessYX skewBilinearGame 0 0 0 0 = 1 := by
    rw [← transpose_hessXY_eq_hessYX skewBilinearGame hf, Matrix.transpose_apply, hxy]
  have hyy : hessYY skewBilinearGame 0 0 0 0 = 0 := by
    have h1 := fderiv_fderiv_uncurry_eq skewBilinearGame hf 0 0 e0 e0
    have h2 := fderiv_fderiv_uncurry_skewBilinearGame (0, 0) (0, e0) (0, e0)
    simp only [WithLp.ofLp_zero, Pi.zero_apply, dotProduct, mulVec, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, he0, coordX1_apply, coordY1_apply]
      at h1 h2
    linarith
  have hchar : (c • minimaxJacobianMatrix skewBilinearGame (0, 0)).charpoly =
      Polynomial.X ^ 2 + Polynomial.C (c ^ 2) := by
    rw [← Matrix.charpoly_reindex finSumFinEquiv, Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), Matrix.reindex_apply]
    have hm00 : (c • minimaxJacobianMatrix skewBilinearGame (0, 0)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm 0 0 = 0 := by
      rw [Matrix.submatrix_apply, Matrix.smul_apply, minimaxJacobianMatrix_def]
      exact show c * hessXX skewBilinearGame 0 0 0 0 = 0 by rw [hxx, mul_zero]
    have hm01 : (c • minimaxJacobianMatrix skewBilinearGame (0, 0)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm 0 1 = c := by
      rw [Matrix.submatrix_apply, Matrix.smul_apply, minimaxJacobianMatrix_def]
      exact show c * hessXY skewBilinearGame 0 0 0 0 = c by rw [hxy, mul_one]
    have hm10 : (c • minimaxJacobianMatrix skewBilinearGame (0, 0)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm 1 0 = -c := by
      rw [Matrix.submatrix_apply, Matrix.smul_apply, minimaxJacobianMatrix_def]
      exact show c * (-hessYX skewBilinearGame 0 0 0 0) = -c by rw [hyx, mul_neg, mul_one]
    have hm11 : (c • minimaxJacobianMatrix skewBilinearGame (0, 0)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm 1 1 = 0 := by
      rw [Matrix.submatrix_apply, Matrix.smul_apply, minimaxJacobianMatrix_def]
      exact show c * (-hessYY skewBilinearGame 0 0 0 0) = 0 by rw [hyy, neg_zero, mul_zero]
    rw [hm00, hm01, hm10, hm11]
    simp only [map_zero, sub_zero, map_neg, map_pow]
    ring
  intro hneg
  have hroot : Polynomial.aeval ((c : ℂ) * Complex.I)
      (c • minimaxJacobianMatrix skewBilinearGame (0, 0)).charpoly = 0 := by
    rw [hchar, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap,
      mul_pow, Complex.I_sq, Complex.ofReal_pow]
    ring
  have hlt := hneg ((c : ℂ) * Complex.I) hroot
  have hre : ((c : ℂ) * Complex.I).re = 0 := by
    simp [Complex.mul_re]
  linarith

/-- Strict local Nash counterexample to the unguarded preconditioned-Jacobian lemma: for
`bilinearSaddleGame` (`f(x, y) = x₀^2 - y₀^2`), `(0, 0)` is a strict local Nash equilibrium, yet
for every `λ ∈ (0, 1)`, `A(0, 0) v'(0, 0)` is not spectrally negative definite. -/
theorem not_isSpectralNegDef_precondMatrix_mul_bilinearSaddleGame
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ¬ IsSpectralNegDef
      (precondMatrix lam (minimaxVec bilinearSaddleGame (0, 0)) *
        minimaxJacobianMatrix bilinearSaddleGame (0, 0)) := by
  rw [precondMatrix_mul_minimaxJacobianMatrix_of_stationary bilinearSaddleGame hlam0.ne' (0, 0)
    minimaxVec_bilinearSaddleGame_zero]
  have hpos : 0 < 1 / lam - 1 := sub_pos.mpr (one_lt_one_div hlam0 hlam1)
  rw [isSpectralNegDef_smul_iff_of_pos (minimaxJacobianMatrix bilinearSaddleGame (0, 0)) hpos]
  exact fun hneg ↦
    not_isSpectralNegSemidef_minimaxJacobianMatrix_bilinearSaddleGame hneg.isSpectralNegSemidef

end PreconditionedJacobian

/-! ### 3. Local Convergence of Algorithm 1 and Fixed-Point Iteration -/

section LocalConvergence

variable {m n : ℕ}

/-- At a $C^2$ stationary point `pBar` with `0 < λ`, the complexified spectrum of
`fderiv ℝ (fixedPointMap f h lam) pBar` equals that of
`1 + (h * (1 / λ - 1)) • minimaxJacobianMatrix f pBar`. -/
theorem complexifiedSpectrum_fderiv_fixedPointMap_of_stationary
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {pBar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) pBar)
    (hv : minimaxVec f pBar = 0) :
    Dynamics.complexifiedSpectrum (fderiv ℝ (fixedPointMap f h lam) pBar).toLinearMap =
      Dynamics.complexifiedSpectrum
        (1 + (h * (1 / lam - 1)) • minimaxJacobianMatrix f pBar).toEuclideanLin := by
  let E := (prodSumEquiv m n).toLinearEquiv
  let σ : ℝ := h * (1 / lam - 1)
  have hfd : fderiv ℝ (fixedPointMap f h lam) pBar =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) +
        σ • ((prodSumEquiv m n).symm.toContinuousLinearMap.comp
          ((minimaxJacobianMatrix f pBar).toEuclideanLin.toContinuousLinearMap.comp
            (prodSumEquiv m n).toContinuousLinearMap)) :=
    (hasFDerivAt_fixedPointMap_of_stationary f h hlam hf hv).fderiv
  have hconj : E.conj (fderiv ℝ (fixedPointMap f h lam) pBar).toLinearMap =
      (1 + σ • minimaxJacobianMatrix f pBar).toEuclideanLin := by
    ext q k
    rw [LinearEquiv.conj_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe, hfd,
      add_apply, ContinuousLinearMap.id_apply, smul_apply, ContinuousLinearMap.comp_apply]
    have hE : (prodSumEquiv m n) (E.symm q) = q :=
      (prodSumEquiv m n).apply_symm_apply q
    have hEsym : (prodSumEquiv m n) ((prodSumEquiv m n).symm
        ((minimaxJacobianMatrix f pBar).toEuclideanLin q)) =
        (minimaxJacobianMatrix f pBar).toEuclideanLin q :=
      (prodSumEquiv m n).apply_symm_apply _
    change ((prodSumEquiv m n) (E.symm q + σ • (prodSumEquiv m n).symm
        ((minimaxJacobianMatrix f pBar).toEuclideanLin ((prodSumEquiv m n) (E.symm q))))).ofLp k =
      ((1 + σ • minimaxJacobianMatrix f pBar).toEuclideanLin q).ofLp k
    rw [map_add, map_smul, hE, hEsym]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      Matrix.toLpLin_apply, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      smul_eq_mul]
  have hchar : (fderiv ℝ (fixedPointMap f h lam) pBar).toLinearMap.charpoly =
      (1 + σ • minimaxJacobianMatrix f pBar).toEuclideanLin.charpoly := by
    rw [← E.charpoly_conj, hconj]
  ext μ
  rw [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly,
    Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly, hchar]

/-- Spectral contraction criterion for `fixedPointMap f h lam` at a stationary point `pBar`:
when `minimaxJacobianMatrix f pBar` is spectrally negative definite, `0 < h`, and `λ ∈ (0, 1)`,
all complexified eigenvalues of `F'(pBar)` lie in the open unit disk if and only if
`h * (1 / λ - 1) < hurwitzStepBound ξ` for every complexified eigenvalue `ξ` of `v'(pBar)`. -/
theorem eigenvalues_fderiv_fixedPointMap_norm_lt_one_iff
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    {h lam : ℝ} (hh : 0 < h) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {pBar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) pBar)
    (hv : minimaxVec f pBar = 0)
    (hspec : IsSpectralNegDef (minimaxJacobianMatrix f pBar)) :
    (∀ μ ∈ Dynamics.complexifiedSpectrum (fderiv ℝ (fixedPointMap f h lam) pBar).toLinearMap,
        ‖μ‖ < 1) ↔
      (∀ ξ ∈ Dynamics.complexifiedSpectrum (minimaxJacobianMatrix f pBar).toEuclideanLin,
        h * (1 / lam - 1) < hurwitzStepBound ξ) := by
  rw [complexifiedSpectrum_fderiv_fixedPointMap_of_stationary f h hlam0 hf hv]
  exact complexifiedSpectrum_one_add_sigma_norm_lt_one_iff
    (minimaxJacobianMatrix f pBar) hspec hh hlam0 hlam1

/-- **Local $R$-linear convergence of `fixedPointMap`**: under $C^2$ regularity on an open set `Ω`,
stationarity `minimaxVec f pBar = 0`, spectral negative definiteness of
`minimaxJacobianMatrix f pBar`, `λ ∈ (0, 1)`, `0 < h`, and the Hurwitz step-size bound
`h * (1 / λ - 1) < hurwitzStepBound ξ`, there is a forward-invariant open neighborhood `U ⊆ Ω` of
`pBar` on which iterates converge to `pBar` at rate $\mathcal{O}(r^k)$ for every
$r \in (\rho(F'(\bar{p})), 1)$. -/
theorem fixedPointMap_locally_convergent
    {Ω : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) Ω)
    {pBar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)} (hpBar : pBar ∈ Ω)
    (hv : minimaxVec f pBar = 0)
    (hspec : IsSpectralNegDef (minimaxJacobianMatrix f pBar))
    {h lam : ℝ} (hh : 0 < h) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hhurwitz : ∀ ξ ∈ Dynamics.complexifiedSpectrum (minimaxJacobianMatrix f pBar).toEuclideanLin,
      h * (1 / lam - 1) < hurwitzStepBound ξ) :
    ∃ U ⊆ Ω, IsOpen U ∧ pBar ∈ U ∧ Set.MapsTo (fixedPointMap f h lam) U U ∧
      ∀ p₀ ∈ U,
        Filter.Tendsto (fun k ↦ (fixedPointMap f h lam)^[k] p₀) Filter.atTop (𝓝 pBar) ∧
          ∀ r : ℝ, spectralRadiusCLM (fderiv ℝ (fixedPointMap f h lam) pBar) < r → r < 1 →
            (fun k ↦ ‖(fixedPointMap f h lam)^[k] p₀ - pBar‖) =O[Filter.atTop]
              (fun k ↦ r ^ k) := by
  have hF : ContDiffOn ℝ 1 (fixedPointMap f h lam) Ω := contDiffOn_fixedPointMap hΩ hf h hlam0
  have hfix : fixedPointMap f h lam pBar = pBar := fixedPointMap_of_stationary f h lam pBar hv
  have hf_at : ContDiffAt ℝ 2 (Function.uncurry f) pBar := hf.contDiffAt (hΩ.mem_nhds hpBar)
  have heig : ∀ μ ∈ Dynamics.complexifiedSpectrum
      ((fderiv ℝ (fixedPointMap f h lam) pBar :
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))) :
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))),
      ‖μ‖ < 1 :=
    (eigenvalues_fderiv_fixedPointMap_norm_lt_one_iff
      f hh hlam0 hlam1 hf_at hv hspec).mpr hhurwitz
  exact tendsto_iterate_of_isFixedPt_of_eigenvalues_norm_lt_one hΩ hF hpBar hfix heig

/-- **Local $R$-linear convergence of Algorithm 1**: under the hypotheses of
`fixedPointMap_locally_convergent`, there is a forward-invariant open neighborhood `U ⊆ Ω` of
`pBar` (`Set.MapsTo (algOneStep f h lam) U U`) on which `algOneIter f h lam p₀ k` converges to
`pBar` at rate $\mathcal{O}(r^k)$ for every $r \in (\rho(F'(\bar{p})), 1)$. -/
theorem algOneIter_locally_convergent
    {Ω : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) Ω)
    {pBar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)} (hpBar : pBar ∈ Ω)
    (hv : minimaxVec f pBar = 0)
    (hspec : IsSpectralNegDef (minimaxJacobianMatrix f pBar))
    {h lam : ℝ} (hh : 0 < h) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hhurwitz : ∀ ξ ∈ Dynamics.complexifiedSpectrum (minimaxJacobianMatrix f pBar).toEuclideanLin,
      h * (1 / lam - 1) < hurwitzStepBound ξ) :
    ∃ U ⊆ Ω, IsOpen U ∧ pBar ∈ U ∧ Set.MapsTo (algOneStep f h lam) U U ∧
      ∀ p₀ ∈ U,
        Filter.Tendsto (fun k ↦ algOneIter f h lam p₀ k) Filter.atTop (𝓝 pBar) ∧
          ∀ r : ℝ, spectralRadiusCLM (fderiv ℝ (fixedPointMap f h lam) pBar) < r → r < 1 →
            (fun k ↦ ‖algOneIter f h lam p₀ k - pBar‖) =O[Filter.atTop] (fun k ↦ r ^ k) := by
  obtain ⟨U, hUΩ, hUopen, hpU, hUmaps, hconv⟩ :=
    fixedPointMap_locally_convergent hΩ hf hpBar hv hspec hh hlam0 hlam1 hhurwitz
  have hstep_eq : algOneStep f h lam = fixedPointMap f h lam :=
    funext (algOneStep_eq_fixedPointMap f h hlam0)
  have hiter_eq : ∀ p₀ k, algOneIter f h lam p₀ k = (fixedPointMap f h lam)^[k] p₀ :=
    fun p₀ k ↦ algOneIter_eq_fixedPointMap_iterate f h hlam0 p₀ k
  refine ⟨U, hUΩ, hUopen, hpU, hstep_eq ▸ hUmaps, fun p₀ hp₀ ↦ ?_⟩
  simpa only [hiter_eq] using hconv p₀ hp₀

private lemma exists_hurwitz_sigma_upperBound
    (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) (hM : IsSpectralNegDef M) :
    ∃ σMax > 0,
      ∀ ξ ∈ Dynamics.complexifiedSpectrum M.toEuclideanLin, σMax ≤ hurwitzStepBound ξ := by
  let P : Polynomial ℂ := M.charpoly.map (algebraMap ℝ ℂ)
  let R : Finset ℂ := P.roots.toFinset
  have hmemR : ∀ ξ : ℂ, ξ ∈ R ↔ ξ ∈ Dynamics.complexifiedSpectrum M.toEuclideanLin := by
    intro ξ
    rw [mem_complexifiedSpectrum_toEuclideanLin_iff, Multiset.mem_toFinset]
    have hPne : P ≠ 0 := (M.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
    rw [Polynomial.mem_roots hPne, Polynomial.IsRoot.def, Polynomial.eval_map,
      ← Polynomial.aeval_def]
  rcases R.eq_empty_or_nonempty with hR_empty | hR_ne
  · refine ⟨1, zero_lt_one, fun ξ hξ ↦ ?_⟩
    have hmem : ξ ∈ R := (hmemR ξ).mpr hξ
    rw [hR_empty] at hmem
    exact (Finset.notMem_empty ξ hmem).elim
  · refine ⟨R.inf' hR_ne hurwitzStepBound, ?_, fun ξ hξ ↦
      Finset.inf'_le hurwitzStepBound ((hmemR ξ).mpr hξ)⟩
    rw [gt_iff_lt, Finset.lt_inf'_iff]
    intro ξ hξ
    exact hurwitzStepBound_pos (hM ξ ((mem_complexifiedSpectrum_toEuclideanLin_iff M ξ).mp
      ((hmemR ξ).mp hξ))).ne

/-- **Existence of convergent step sizes for Algorithm 1**: under $C^2$ regularity on an open set
`Ω`, stationarity `minimaxVec f pBar = 0`, spectral negative definiteness of
`minimaxJacobianMatrix f pBar`, and any `λ ∈ (0, 1)`, there exists `hMax > 0` such that for every
`h ∈ (0, hMax)`, Algorithm 1 converges locally at sharp $R$-linear rate to `pBar`. -/
theorem exists_stepSize_algOneIter_locally_convergent
    {Ω : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) Ω)
    {pBar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)} (hpBar : pBar ∈ Ω)
    (hv : minimaxVec f pBar = 0)
    (hspec : IsSpectralNegDef (minimaxJacobianMatrix f pBar))
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ hMax > 0, ∀ h : ℝ, 0 < h → h < hMax →
      ∃ U ⊆ Ω, IsOpen U ∧ pBar ∈ U ∧ Set.MapsTo (algOneStep f h lam) U U ∧
        ∀ p₀ ∈ U,
          Filter.Tendsto (fun k ↦ algOneIter f h lam p₀ k) Filter.atTop (𝓝 pBar) ∧
            ∀ r : ℝ, spectralRadiusCLM (fderiv ℝ (fixedPointMap f h lam) pBar) < r → r < 1 →
              (fun k ↦ ‖algOneIter f h lam p₀ k - pBar‖) =O[Filter.atTop] (fun k ↦ r ^ k) := by
  obtain ⟨σMax, hσMax, hle⟩ :=
    exists_hurwitz_sigma_upperBound (minimaxJacobianMatrix f pBar) hspec
  have hcoef : 0 < 1 / lam - 1 := sub_pos.mpr (one_lt_one_div hlam0 hlam1)
  refine ⟨σMax / (1 / lam - 1), div_pos hσMax hcoef, fun h hh0 hhMax ↦ ?_⟩
  have hhurwitz : ∀ ξ ∈ Dynamics.complexifiedSpectrum (minimaxJacobianMatrix f pBar).toEuclideanLin,
      h * (1 / lam - 1) < hurwitzStepBound ξ := by
    intro ξ hξ
    have hlt : h * (1 / lam - 1) < σMax := (lt_div_iff₀ hcoef).mp hhMax
    exact hlt.trans_le (hle ξ hξ)
  exact algOneIter_locally_convergent hΩ hf hpBar hv hspec hh0 hlam0 hlam1 hhurwitz

/-- **Second-order max-min local Nash convergence**: if `pBar` is stationary with `-∇²_{xx} f(pBar)`
and `∇²_{yy} f(pBar)` positive definite and `λ ∈ (0, 1)`, then Algorithm 1 converges locally at
$R$-linear rate to `pBar` for all sufficiently small `h > 0`. -/
theorem algOneIter_locally_convergent_of_maxMinPosDef
    {Ω : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) Ω)
    {pBar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)} (hpBar : pBar ∈ Ω)
    (hv : minimaxVec f pBar = 0)
    (hxx : (-hessXX f pBar.1 pBar.2).PosDef)
    (hyy : (hessYY f pBar.1 pBar.2).PosDef)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ hMax > 0, ∀ h : ℝ, 0 < h → h < hMax →
      ∃ U ⊆ Ω, IsOpen U ∧ pBar ∈ U ∧ Set.MapsTo (algOneStep f h lam) U U ∧
        ∀ p₀ ∈ U,
          Filter.Tendsto (fun k ↦ algOneIter f h lam p₀ k) Filter.atTop (𝓝 pBar) ∧
            ∀ r : ℝ, spectralRadiusCLM (fderiv ℝ (fixedPointMap f h lam) pBar) < r → r < 1 →
              (fun k ↦ ‖algOneIter f h lam p₀ k - pBar‖) =O[Filter.atTop] (fun k ↦ r ^ k) := by
  have hf_at : ContDiffAt ℝ 2 (Function.uncurry f) pBar := hf.contDiffAt (hΩ.mem_nhds hpBar)
  have hspec := isSpectralNegDef_minimaxJacobianMatrix_of_posDef hf_at hxx hyy
  exact exists_stepSize_algOneIter_locally_convergent hΩ hf hpBar hv hspec hlam0 hlam1

private lemma minimaxVec_neg_eq
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    minimaxVec (fun x y ↦ -f x y) p = -minimaxVec f p := by
  ext (i | j)
  · simp only [minimaxVec_inl, Pi.neg_apply, gradX_apply, fderiv_fun_neg, neg_apply]
  · simp only [minimaxVec_inr, Pi.neg_apply, gradY_apply, fderiv_fun_neg, neg_apply]

private lemma algOneStep_neg_eq
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h lam : ℝ) (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    algOneStep (fun x y ↦ -f x y) h lam p = algOneStep f (-h) lam p := by
  rw [algOneStep_def, algOneStep_def, minimaxVec_neg_eq]
  set v := minimaxVec f p
  have hu : (1 / Real.sqrt lam) • (-v) = -((1 / Real.sqrt lam) • v) := smul_neg _ _
  dsimp only
  rw [hu]
  have hvec : WithLp.toLp 2 (-(-v - (1 / lam) • (-v -
      ((-((1 / Real.sqrt lam) • v) ⬝ᵥ (-v)) /
        (1 + (-((1 / Real.sqrt lam) • v)) ⬝ᵥ (-((1 / Real.sqrt lam) • v)))) •
        (-((1 / Real.sqrt lam) • v))))) =
      -WithLp.toLp 2 (-(v - (1 / lam) •
      (v - ((((1 / Real.sqrt lam) • v) ⬝ᵥ v) /
        (1 + ((1 / Real.sqrt lam) • v) ⬝ᵥ ((1 / Real.sqrt lam) • v))) •
        ((1 / Real.sqrt lam) • v)))) := by
    ext (i | j) <;> simp <;> ring
  rw [hvec, map_neg, smul_neg, neg_smul]

private lemma algOneIter_neg_eq
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h lam : ℝ) (p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algOneIter (fun x y ↦ -f x y) h lam p₀ k = algOneIter f (-h) lam p₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [algOneIter_succ, algOneIter_succ, ih, algOneStep_neg_eq]

private lemma fixedPointMap_neg_eq
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h lam : ℝ) (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    fixedPointMap (fun x y ↦ -f x y) h lam p = fixedPointMap f (-h) lam p := by
  have hpre : precondMatrix lam (-minimaxVec f p) = precondMatrix lam (minimaxVec f p) := by
    rw [precondMatrix_def, precondMatrix_def, shermanMorrisonInv_def, shermanMorrisonInv_def]
    simp [Matrix.vecMulVec_neg]
  rw [fixedPointMap_def, fixedPointMap_def, minimaxVec_neg_eq, hpre, Matrix.mulVec_neg]
  have hvec : WithLp.toLp 2 (-(precondMatrix lam (minimaxVec f p) *ᵥ minimaxVec f p)) =
      -WithLp.toLp 2 (precondMatrix lam (minimaxVec f p) *ᵥ minimaxVec f p) := by
    ext (i | j) <;> rfl
  rw [hvec, map_neg, smul_neg, neg_smul]

/-- **Second-order min-max local Nash convergence (descent–ascent sign)**: if `pBar` is
stationary with `∇²_{xx} f(pBar)` and `-∇²_{yy} f(pBar)` positive definite (strict local Nash
equilibrium of `min_x max_y f(x, y)`) and `λ ∈ (0, 1)`, then for all sufficiently small `h > 0`,
the descent–ascent iteration `algOneIter f (-h) lam` converges locally at $R$-linear rate to
`pBar`. -/
theorem algOneIter_descentAscent_locally_convergent_of_minMaxPosDef
    {Ω : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) Ω)
    {pBar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)} (hpBar : pBar ∈ Ω)
    (hv : minimaxVec f pBar = 0)
    (hxx : (hessXX f pBar.1 pBar.2).PosDef)
    (hyy : (-hessYY f pBar.1 pBar.2).PosDef)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ hMax > 0, ∀ h : ℝ, 0 < h → h < hMax →
      ∃ U ⊆ Ω, IsOpen U ∧ pBar ∈ U ∧ Set.MapsTo (algOneStep f (-h) lam) U U ∧
        ∀ p₀ ∈ U,
          Filter.Tendsto (fun k ↦ algOneIter f (-h) lam p₀ k) Filter.atTop (𝓝 pBar) ∧
            ∀ r : ℝ, spectralRadiusCLM (fderiv ℝ (fixedPointMap f (-h) lam) pBar) < r → r < 1 →
              (fun k ↦ ‖algOneIter f (-h) lam p₀ k - pBar‖) =O[Filter.atTop]
                (fun k ↦ r ^ k) := by
  have hf_neg : ContDiffOn ℝ 2 (Function.uncurry fun x y ↦ -f x y) Ω := by
    change ContDiffOn ℝ 2 (fun q ↦ -Function.uncurry f q) Ω
    exact hf.neg
  have hv_neg : minimaxVec (fun x y ↦ -f x y) pBar = 0 := by
    rw [minimaxVec_neg_eq, hv, neg_zero]
  have hxx_neg : (-hessXX (fun x y ↦ -f x y) pBar.1 pBar.2).PosDef := by
    have heq : hessXX (fun x y ↦ -f x y) pBar.1 pBar.2 = -hessXX f pBar.1 pBar.2 := by
      ext i i'
      have h1 : fderiv ℝ (fun u ↦ -f u pBar.2) = fun u ↦ -fderiv ℝ (fun w ↦ f w pBar.2) u :=
        funext fun u ↦ fderiv_neg (f := fun w ↦ f w pBar.2) (x := u)
      have h2 : fderiv ℝ (fun u ↦ -fderiv ℝ (fun w ↦ f w pBar.2) u) pBar.1 =
          -fderiv ℝ (fderiv ℝ (fun w ↦ f w pBar.2)) pBar.1 :=
        fderiv_neg (f := fderiv ℝ (fun w ↦ f w pBar.2)) (x := pBar.1)
      simp only [hessXX_apply, Matrix.neg_apply, h1, h2]
      rfl
    rwa [heq, neg_neg]
  have hyy_neg : (hessYY (fun x y ↦ -f x y) pBar.1 pBar.2).PosDef := by
    have heq : hessYY (fun x y ↦ -f x y) pBar.1 pBar.2 = -hessYY f pBar.1 pBar.2 := by
      ext j j'
      have h1 : fderiv ℝ (fun w ↦ -f pBar.1 w) = fun w ↦ -fderiv ℝ (fun z ↦ f pBar.1 z) w :=
        funext fun w ↦ fderiv_neg (f := fun z ↦ f pBar.1 z) (x := w)
      have h2 : fderiv ℝ (fun w ↦ -fderiv ℝ (fun z ↦ f pBar.1 z) w) pBar.2 =
          -fderiv ℝ (fderiv ℝ (fun z ↦ f pBar.1 z)) pBar.2 :=
        fderiv_neg (f := fderiv ℝ (fun z ↦ f pBar.1 z)) (x := pBar.2)
      simp only [hessYY_apply, Matrix.neg_apply, h1, h2]
      rfl
    rwa [heq]
  obtain ⟨hMax, hhMax, hconv⟩ := algOneIter_locally_convergent_of_maxMinPosDef
    hΩ hf_neg hpBar hv_neg hxx_neg hyy_neg hlam0 hlam1
  refine ⟨hMax, hhMax, fun h hh0 hhMax ↦ ?_⟩
  obtain ⟨U, hUΩ, hUopen, hpU, hUmaps, hpt⟩ := hconv h hh0 hhMax
  have hstep : algOneStep (fun x y ↦ -f x y) h lam = algOneStep f (-h) lam :=
    funext (algOneStep_neg_eq f h lam)
  have hfp : fixedPointMap (fun x y ↦ -f x y) h lam = fixedPointMap f (-h) lam :=
    funext (fixedPointMap_neg_eq f h lam)
  refine ⟨U, hUΩ, hUopen, hpU, hstep ▸ hUmaps, fun p₀ hp₀ ↦ ?_⟩
  simpa only [algOneIter_neg_eq, hfp] using hpt p₀ hp₀

/-- Decoupled quadratic game `f(x, y) = -x₀^2 + y₀^2` on `ℝ¹ × ℝ¹`: `(0, 0)` is a stationary point
with `v'(0, 0) = -2 I₂` (spectrally negative definite with double eigenvalue `-2 < 0`). -/
@[expose] def decoupledStableGame : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun x y ↦ -(x.ofLp 0) ^ 2 + (y.ofLp 0) ^ 2

theorem decoupledStableGame_def :
    decoupledStableGame =
      fun x y : EuclideanSpace ℝ (Fin 1) ↦ -(x.ofLp 0) ^ 2 + (y.ofLp 0) ^ 2 := rfl

@[simp, grind =]
theorem decoupledStableGame_apply (x y : EuclideanSpace ℝ (Fin 1)) :
    decoupledStableGame x y = -(x.ofLp 0) ^ 2 + (y.ofLp 0) ^ 2 := rfl

private lemma decoupledStableGame_eq_neg_bilinear (x y : EuclideanSpace ℝ (Fin 1)) :
    decoupledStableGame x y = -bilinearSaddleGame x y := by
  simp [decoupledStableGame_apply, bilinearSaddleGame_apply]
  ring

/-- `(0, 0)` is a stationary point of `minimaxVec decoupledStableGame`. -/
theorem minimaxVec_decoupledStableGame_zero :
    minimaxVec decoupledStableGame (0, 0) = 0 := by
  have heq : decoupledStableGame = fun x y ↦ -bilinearSaddleGame x y :=
    funext fun x ↦ funext (decoupledStableGame_eq_neg_bilinear x)
  rw [heq, minimaxVec_neg_eq, minimaxVec_bilinearSaddleGame_zero, neg_zero]

/-- `minimaxJacobianMatrix decoupledStableGame (0, 0)` is spectrally negative definite. -/
theorem isSpectralNegDef_minimaxJacobianMatrix_decoupledStableGame :
    IsSpectralNegDef (minimaxJacobianMatrix decoupledStableGame (0, 0)) := by
  let px : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hxx_pd : (-hessXX decoupledStableGame 0 0).PosDef := by
    have h2 : -hessXX decoupledStableGame 0 0 = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i i'; fin_cases i; fin_cases i'
      have hfun : (fun u : EuclideanSpace ℝ (Fin 1) ↦ decoupledStableGame u 0) =
          fun u ↦ -(px u ^ 2) := by
        ext u
        simp [decoupledStableGame_apply, px]
      have hfd1 : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 1) ↦ -(px u ^ 2)) =
          fun u ↦ (-2 * px u) • px := by
        refine funext fun u ↦ ContinuousLinearMap.ext fun w ↦ ?_
        have hp := (px.hasFDerivAt (x := u)).pow 2
        rw [hp.fun_neg.fderiv]
        simp
      have hfd2 :=
        ((px.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 1)))).const_mul (-2)).smul_const px
      simp only [Matrix.neg_apply, hessXX_apply, hfun, hfd1, hfd2.fderiv]
      simp [px]
    rw [h2]
    exact (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).smul (by norm_num)
  have hyy_pd : (hessYY decoupledStableGame 0 0).PosDef := by
    have h2 : hessYY decoupledStableGame 0 0 = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext j j'; fin_cases j; fin_cases j'
      have hfun : (fun w : EuclideanSpace ℝ (Fin 1) ↦ decoupledStableGame 0 w) =
          fun w ↦ px w ^ 2 := by
        ext w
        simp [decoupledStableGame_apply, px]
      have hfd1 : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ px w ^ 2) =
          fun w ↦ (2 * px w) • px := by
        refine funext fun w ↦ ContinuousLinearMap.ext fun z ↦ ?_
        have hp := (px.hasFDerivAt (x := w)).pow 2
        rw [hp.fderiv]
        simp
      have hfd2 :=
        ((px.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 1)))).const_mul 2).smul_const px
      simp only [hessYY_apply, hfun, hfd1, hfd2.fderiv]
      simp [px]
    rw [h2]
    exact (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).smul (by norm_num)
  have hf_dec : ContDiffAt ℝ 2 (Function.uncurry decoupledStableGame)
      ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))) := by
    have h1 : ContDiff ℝ ⊤ (Function.uncurry decoupledStableGame) := by
      have heq : Function.uncurry decoupledStableGame =
          fun p ↦ -(coordX1 p ^ 2) + coordY1 p ^ 2 := rfl
      rw [heq]
      exact (coordX1.contDiff.pow 2).neg.add (coordY1.contDiff.pow 2)
    exact (h1.contDiffAt
      (x := ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))))).of_le (by simp)
  exact isSpectralNegDef_minimaxJacobianMatrix_of_posDef hf_dec hxx_pd hyy_pd

private lemma minimaxVec_decoupledStableGame_axis (x₀ : ℝ) :
    minimaxVec decoupledStableGame (WithLp.toLp 2 ![x₀], (0 : EuclideanSpace ℝ (Fin 1))) =
      Sum.elim (fun _ : Fin 1 ↦ -2 * x₀) (fun _ : Fin 1 ↦ 0) := by
  let px : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  ext (i | j)
  · fin_cases i
    have hfun : (fun u : EuclideanSpace ℝ (Fin 1) ↦
        decoupledStableGame u (0 : EuclideanSpace ℝ (Fin 1))) =
        fun u ↦ -(px u ^ 2) := by
      ext u
      simp [decoupledStableGame_apply, px]
    have hp := (px.hasFDerivAt (x := WithLp.toLp 2 ![x₀])).pow 2
    rw [minimaxVec_inl, gradX_apply, hfun, hp.fun_neg.fderiv, Sum.elim_inl]
    simp [px]
  · fin_cases j
    have hfun : (fun w : EuclideanSpace ℝ (Fin 1) ↦
        decoupledStableGame (WithLp.toLp 2 ![x₀]) w) =
        fun w ↦ -x₀ ^ 2 + px w ^ 2 := by
      ext w
      simp [decoupledStableGame_apply, px]
    have hp := (px.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 1)))).pow 2
    rw [minimaxVec_inr, gradY_apply, hfun, (hp.const_add (-x₀ ^ 2)).fderiv, Sum.elim_inr]
    simp [px]

private lemma algOneStep_decoupledStableGame_axis (x₀ : ℝ) :
    algOneStep decoupledStableGame (51 / 49) (1 / 2)
        (WithLp.toLp 2 ![x₀], (0 : EuclideanSpace ℝ (Fin 1))) =
      (WithLp.toLp 2 ![-x₀ * ((53 / 49 - (1208 / 49) * x₀ ^ 2) / (1 + 8 * x₀ ^ 2))],
        (0 : EuclideanSpace ℝ (Fin 1))) := by
  rw [algOneStep_eq_fixedPointMap decoupledStableGame (51 / 49) (by norm_num),
    fixedPointMap_eq_scalar_smul decoupledStableGame (51 / 49) (by norm_num)]
  have hnorm : ‖minimaxField decoupledStableGame
      (WithLp.toLp 2 ![x₀], (0 : EuclideanSpace ℝ (Fin 1)))‖ ^ 2 = 4 * x₀ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [minimaxField_apply, minimaxVec_decoupledStableGame_axis]
    ring
  have hden : (1 / 2 : ℝ) + 4 * x₀ ^ 2 ≠ 0 := by positivity
  ext i
  · fin_cases i
    simp only [prodSumEquiv_symm_apply, Prod.fst_add, Prod.smul_fst, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, Function.comp_apply, minimaxField_apply,
      minimaxVec_decoupledStableGame_axis, Sum.elim_inl, smul_eq_mul, hnorm, Fin.zero_eta,
      Matrix.cons_val_zero]
    field_simp [hden]
    ring
  · fin_cases i
    simp only [prodSumEquiv_symm_apply, Prod.snd_add, Prod.smul_snd, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, Function.comp_apply, minimaxField_apply,
      minimaxVec_decoupledStableGame_axis, Sum.elim_inr, smul_zero, add_zero,
      WithLp.ofLp_zero, Pi.zero_apply]

/-- **Counterexample to unguarded local convergence without the Hurwitz step-size upper bound**:
for `decoupledStableGame` (`f(x, y) = -x₀^2 + y₀^2`), `(0, 0)` is a stationary point whose
minimax Jacobian `-2 I₂` has eigenvalues `-2 < 0`, yet for `λ = 1/2` and `h = 51/49` (where
`σ = 51/49 > hurwitzStepBound (-2) = 1`), every open neighborhood `U` of `(0, 0)` contains a point
`p₀ ∈ U` whose iterates remain strictly bounded away from `(0, 0)`. -/
theorem not_tendsto_algOneIter_large_step :
    ∀ U : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      IsOpen U → ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))) ∈ U →
      ∃ p₀ ∈ U,
        ¬ Filter.Tendsto (fun k ↦ algOneIter decoupledStableGame (51 / 49) (1 / 2) p₀ k)
          Filter.atTop (𝓝 (0, 0)) := by
  intro U hU h0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let x₀ : ℝ := min (δ / 2) (1 / 20)
  have hx₀_pos : 0 < x₀ := lt_min (half_pos hδ) (by norm_num)
  have hx₀_le : x₀ ≤ 1 / 20 := min_le_right _ _
  have hx₀_lt : x₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  let p₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    (WithLp.toLp 2 ![x₀], (0 : EuclideanSpace ℝ (Fin 1)))
  have hp1 : ‖(WithLp.toLp 2 ![x₀] : EuclideanSpace ℝ (Fin 1))‖ = x₀ := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, Real.sqrt_sq hx₀_pos.le]
  have hp₀_dist : dist p₀ (0, 0) = x₀ := by
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, hp1, norm_zero, max_eq_left hx₀_pos.le]
  have hp₀_U : p₀ ∈ U := hball (by rwa [Metric.mem_ball, hp₀_dist])
  refine ⟨p₀, hp₀_U, fun htend ↦ ?_⟩
  let g : ℝ → ℝ := fun x ↦ -x * ((53 / 49 - (1208 / 49) * x ^ 2) / (1 + 8 * x ^ 2))
  have hg_inv : ∀ x : ℝ, x₀ ≤ |x| → |x| ≤ 1 / 20 →
      x₀ ≤ |g x| ∧ |g x| ≤ 1 / 20 := by
    intro x hx_lo hx_hi
    have hx_sq_le : x ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
    have hden_pos : 0 < 1 + 8 * x ^ 2 := by positivity
    have hnum_ge : 1 ≤ (53 / 49 - (1208 / 49) * x ^ 2) / (1 + 8 * x ^ 2) := by
      rw [le_div_iff₀ hden_pos]
      linarith
    have hnum_nn : 0 ≤ (53 / 49 - (1208 / 49) * x ^ 2) / (1 + 8 * x ^ 2) :=
      zero_le_one.trans hnum_ge
    have hg_abs : |g x| = |x| * ((53 / 49 - (1208 / 49) * x ^ 2) / (1 + 8 * x ^ 2)) := by
      simp only [g, neg_mul, abs_neg, abs_mul, abs_of_nonneg hnum_nn]
    rw [hg_abs]
    refine ⟨?_, ?_⟩
    · calc x₀ = x₀ * 1 := (mul_one x₀).symm
        _ ≤ |x| * ((53 / 49 - (1208 / 49) * x ^ 2) / (1 + 8 * x ^ 2)) :=
          mul_le_mul hx_lo hnum_ge zero_le_one (abs_nonneg x)
    · rw [mul_div_assoc', div_le_iff₀ hden_pos, ← sq_abs x]
      have h1 : 0 ≤ 1 - 20 * |x| := by linarith
      have h2 : 0 ≤ 49 - 80 * |x| - 1208 * |x| ^ 2 := by
        have habs_sq : |x| ^ 2 ≤ 1 / 400 := by
          rw [sq_abs]
          linarith
        linarith
      have hprod : 0 ≤ (1 - 20 * |x|) * (49 - 80 * |x| - 1208 * |x| ^ 2) := mul_nonneg h1 h2
      linarith
  have hiter : ∀ k : ℕ, ∃ x_k : ℝ,
      algOneIter decoupledStableGame (51 / 49) (1 / 2) p₀ k =
        (WithLp.toLp 2 ![x_k], (0 : EuclideanSpace ℝ (Fin 1))) ∧
      x₀ ≤ |x_k| ∧ |x_k| ≤ 1 / 20 := by
    intro k
    induction k with
    | zero =>
      refine ⟨x₀, rfl, le_of_eq (abs_of_pos hx₀_pos).symm, ?_⟩
      rw [abs_of_pos hx₀_pos]
      exact hx₀_le
    | succ k ih =>
      obtain ⟨x_k, hiter_k, hlo, hhi⟩ := ih
      refine ⟨g x_k, ?_, hg_inv x_k hlo hhi⟩
      rw [algOneIter_succ, hiter_k]
      exact algOneStep_decoupledStableGame_axis x_k
  have hnorm_tend := htend.norm
  have h0norm : ‖((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1)))‖ = 0 := norm_zero
  rw [h0norm] at hnorm_tend
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hnorm_tend.eventually (Metric.ball_mem_nhds 0 hx₀_pos))
  obtain ⟨x_K, hiter_K, hlo_K, _⟩ := hiter K
  have hnorm_eq : ‖algOneIter decoupledStableGame (51 / 49) (1 / 2) p₀ K‖ = |x_K| := by
    rw [hiter_K, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hlt := hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hnorm_eq] at hlt
  linarith

end LocalConvergence

/-! ### 4. Concrete Non-Degenerate Convergence Witness and Operation Complexity -/

section ConcreteWitnessAndComplexity

/-- Concrete non-degenerate convergence witness on `coupledQuadraticGame`
(`f(x, y) = x₀^2 + 3 x₀ y₀ + 2 y₀^2`): for `λ = 1/2` and `h = 1/2` (`σ = 1/2 < 2`),
all hypotheses of `algOneIter_locally_convergent` hold simultaneously at `(0, 0)` and Algorithm 1
converges locally at $R$-linear rate to `(0, 0)`. -/
theorem coupledQuadraticGame_algOneIter_convergence_witness :
    ∃ U ⊆ (Set.univ : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))),
      IsOpen U ∧ ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))) ∈ U ∧
      Set.MapsTo (algOneStep coupledQuadraticGame (1 / 2) (1 / 2)) U U ∧
      ∀ p₀ ∈ U,
        Filter.Tendsto (fun k ↦ algOneIter coupledQuadraticGame (1 / 2) (1 / 2) p₀ k)
          Filter.atTop (𝓝 (0, 0)) ∧
          ∀ r : ℝ,
            spectralRadiusCLM (fderiv ℝ (fixedPointMap coupledQuadraticGame (1 / 2) (1 / 2))
              (0, 0)) < r → r < 1 →
            (fun k ↦ ‖algOneIter coupledQuadraticGame (1 / 2) (1 / 2) p₀ k - (0, 0)‖)
              =O[Filter.atTop] (fun k ↦ r ^ k) := by
  have hhurwitz : ∀ ξ ∈ Dynamics.complexifiedSpectrum
      (minimaxJacobianMatrix coupledQuadraticGame (0, 0)).toEuclideanLin,
      (1 / 2 : ℝ) * (1 / (1 / 2 : ℝ) - 1) < hurwitzStepBound ξ := by
    intro ξ hξ
    rw [mem_complexifiedSpectrum_toEuclideanLin_iff,
      charpoly_minimaxJacobianMatrix_coupledQuadraticGame, map_pow, map_add,
      Polynomial.aeval_X, map_one, sq_eq_zero_iff, add_eq_zero_iff_eq_neg] at hξ
    rw [hξ, hurwitzStepBound_eq]
    norm_num
  exact algOneIter_locally_convergent isOpen_univ
    (contDiff_coupledQuadraticGame.contDiffOn.of_le (by simp))
    (Set.mem_univ _) minimaxVec_coupledQuadraticGame_zero
    (isSpectralNegDef_minimaxJacobianMatrix_coupledQuadraticGame (0, 0))
    (by norm_num) (by norm_num) (by norm_num) hhurwitz

/-- Per-step arithmetic operation complexity of Algorithm 1 is $\mathcal{O}(m + n)$ jointly in
`(m, n)`. -/
theorem algOneFlopCount_isBigO :
    (fun p : ℕ × ℕ ↦ (algOneFlopCount p.1 p.2 : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ ↦ ((p.1 + p.2 : ℕ) : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨5, eventually_atTop.mpr ⟨(0, 0), fun p _ ↦ ?_⟩⟩
  have hcnt : algOneFlopCount p.1 p.2 = 5 * (p.1 + p.2) := by
    linarith [algOneFlopCount_eq p.1 p.2]
  rw [hcnt]
  push_cast
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

end ConcreteWitnessAndComplexity

end Papers.arxiv_2404_07172
