/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2401_14108.ResonantDecomposition

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lyapunov-Schmidt Reduction and Reduced Bifurcation Jet

This module formalizes the Lyapunov-Schmidt implicit-function reduction and reduced bifurcation jet
expansion of Section 3 in `arXiv:2401.14108v1`.

## Main declarations

* `lyapunovSchmidtU2`, `lyapunovSchmidtTotal`: smooth implicit-
  function branch $U_2(U_1, \varepsilon) \in R_2^\kappa \cap Z$ solving
  $Q A(U_1 + U_2, \varepsilon) = 0$ and full reconstructed profile $U_1 + U_2(U_1, \varepsilon)$.
* `fderiv_lyapunovSchmidtU2_apply`,
  `exists_lyapunovSchmidtU2_sub_eps_zero_bound`,
  `exists_lyapunovSchmidtU2_eps_zero_bound`: first Fréchet derivative at zero and
  quantitative Taylor approximations of $U_2(U_1, \varepsilon)$.
* `bifurcationMap`, `eventually_bifurcationMap_eq_zero_iff`:
  reduced two-dimensional bifurcation map `(x, y, ε) ↦ (-Re(A k₀), -Im(A k₀))` and local
  equivalence with $A(U_1 + U_2(U_1, \varepsilon), \varepsilon) = 0$.
* `bifQuadSumRe`, `bifQuadSumIm`,
  `summable_bifQuadSumRe`, `summable_bifQuadSumIm`,
  `two_div_sq_mul_bifQuadSumRe_eq`,
  `two_div_sq_mul_bifQuadSumIm_eq`: convergent quadratic mode sums appearing in
  the $\varepsilon^2$ forcing term and their exact algebraic identification with
  $(\mathcal{K}^{-1} Q h)^2$.
* `bifurcationJet`, `exists_bifurcationMap_sub_jet_bound`:
  explicit asymptotic bifurcation jet `\eqref{bif2}` and sharp local remainder bound.

## Source correspondence

* `P3.tex` (`arXiv:2401.14108v1`):
  * Section 3 (`\label{res}`, lines 358–660, `\eqref{eqR3}`–`\eqref{bif2}`):
    `lyapunovSchmidtU2`, `lyapunovSchmidtTotal`,
    `bifurcationMap`, `bifQuadSumRe`,
    `bifQuadSumIm`, `bifurcationJet`,
    `exists_bifurcationMap_sub_jet_bound`.

## Formalization Notes

* In `P3.tex` (`arXiv:2401.14108v1`, `\eqref{bif2}`, lines 653 and
  658), the remainder is written as $\varepsilon O(\|(x, y, \varepsilon)\|^2)$, which vanishes at
  $\varepsilon = 0$. From line 578 ($O(\|U_1\|^4)$), the $\varepsilon = 0$ slice retains a quartic
  remainder $O(\|(x, y)\|^4)$ from $(I - Q) B(u_2(U_1))^2$ and higher-order terms of $u_2(U_1)$, so
  the sharp local remainder bound proved in `exists_bifurcationMap_sub_jet_bound`
  is $O(\|(x, y)\|^4 + |\varepsilon| (\|(x, y)\|^2 + |\varepsilon|^2))$. Under the subsequent
  scalings `\eqref{eqScala}` and `\eqref{eqScalb}`, this $O(\|(x, y)\|^4)$ term rescales to
  $O(\varepsilon)$ and $O(\varepsilon^2)$ respectively, leaving the downstream rescaled equations
  unaffected.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2401_14108

/-! ### Implicit function theorem, Taylor approximations, and reduced bifurcation jet -/

section LyapunovSchmidtReduction

private def pairModeRealCLM (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) : ℝ × ℝ →L[ℝ] PeriodicWiener m :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (PeriodicWiener.pairMode m k₀ hk₀ 1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (PeriodicWiener.pairMode m k₀ hk₀ Complex.I)

private theorem pairModeRealCLM_apply (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) (w : ℝ × ℝ) :
    pairModeRealCLM m k₀ hk₀ w =
      PeriodicWiener.pairMode m k₀ hk₀ ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I) := by
  have hne : -k₀ ≠ k₀ := fun h ↦ hk₀ (by omega)
  refine PeriodicWiener.ext_coeff fun k ↦ ?_
  unfold pairModeRealCLM
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', PeriodicWiener.coeff_add, PeriodicWiener.coeff_smul,
    PeriodicWiener.coeff_pairMode]
  by_cases h1 : k = k₀
  · subst h1; simp
  · by_cases h2 : k = -k₀
    · subst h2
      simp only [hne, ↓reduceIte, star_one, mul_one, RCLike.star_def, Complex.conj_I, map_add,
        map_mul, Complex.conj_ofReal]
    · simp [h1, h2]

private theorem resLinOp_pairModeRealCLM {la ω p : ℝ} {k₀ : ℤ}
    (hR : IsSimpleResonance la ω p k₀) (w : ℝ × ℝ) :
    resLinOp la ω p (pairModeRealCLM 2 k₀ hR.k₀_ne_zero w) = 0 := by
  have hmem : pairModeRealCLM 2 k₀ hR.k₀_ne_zero w ∈
      LinearMap.ker (resLinOp la ω p : PeriodicWiener 2 →ₗ[ℝ] PeriodicWiener 0) := by
    rw [ker_resLinOp_eq hR, mem_resKernelSubmodule_iff, pairModeRealCLM_apply]
    exact fun k hk1 hk2 ↦ by simp [hk1, hk2]
  exact hmem

private def resRangeProjCLM (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) :
    PeriodicWiener m →L[ℝ] resRangeSubmodule m k₀ :=
  (resProjCLM m k₀ hk₀).codRestrict (resRangeSubmodule m k₀)
    (resProjCLM_mem_resRangeSubmodule m k₀ hk₀)

private theorem coe_resRangeProjCLM_apply (m : ℕ) (k₀ : ℤ) (hk₀ : k₀ ≠ 0) (U : PeriodicWiener m) :
    (resRangeProjCLM m k₀ hk₀ U : PeriodicWiener m) = resProjCLM m k₀ hk₀ U := (rfl)

private theorem contDiff_resPerturbOp (γ ω : ℝ) (h : PeriodicWiener 0) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (resPerturbOp γ ω h) := by
  let L : PeriodicWiener 2 →L[ℝ] PeriodicWiener 0 :=
    -(γ * ω) • PeriodicWiener.deriv1CLM.comp (PeriodicWiener.inclCLM (Nat.le_succ 1))
  rw [show resPerturbOp γ ω h = fun U ↦ L U + L (PeriodicWiener.mulWeighted U U) + h from
    funext fun U ↦ by rw [resPerturbOp_def]; simp [L, map_add, smul_add]]
  exact (L.contDiff.add (PeriodicWiener.contDiff_clm_mulSelf L)).add contDiff_const

private theorem resPerturbOp_zero (γ ω : ℝ) (h : PeriodicWiener 0) : resPerturbOp γ ω h 0 = h := by
  rw [resPerturbOp_def, show PeriodicWiener.mulWeighted (0 : PeriodicWiener 2) 0 = 0 from
    PeriodicWiener.ext_apply fun _ ↦ by simp]; simp

private theorem resFullOp_zero (γ la ω p : ℝ) (h : PeriodicWiener 0) :
    resFullOp γ la ω p h 0 0 = 0 := by
  rw [resFullOp_def, resQuadOp_def, show PeriodicWiener.mulWeighted (0 : PeriodicWiener 2) 0 = 0
    from PeriodicWiener.ext_apply fun _ ↦ by simp]; simp

private theorem contDiff_resFullOp_uncurry (γ la ω p : ℝ) (h : PeriodicWiener 0) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun z : PeriodicWiener 2 × ℝ ↦ resFullOp γ la ω p h z.1 z.2) := by
  have hq : resQuadOp la ω p = fun U ↦ quadLinear 0 la ω p (PeriodicWiener.mulWeighted U U) :=
    funext (resQuadOp_def la ω p)
  rw [show (fun z : PeriodicWiener 2 × ℝ ↦ resFullOp γ la ω p h z.1 z.2) =
      fun z ↦ resLinOp la ω p z.1 - quadLinear 0 la ω p (PeriodicWiener.mulWeighted z.1 z.1) -
        z.2 • resPerturbOp γ ω h z.1 from
    funext fun z ↦ by rw [resFullOp_def, hq]]
  exact (((resLinOp la ω p).contDiff.comp contDiff_fst).sub
    ((PeriodicWiener.contDiff_clm_mulSelf (quadLinear 0 la ω p)).comp contDiff_fst)).sub
    (contDiff_snd.smul ((contDiff_resPerturbOp γ ω h).comp contDiff_fst))

private theorem hasFDerivAt_resFullOp_zero (γ la ω p : ℝ) (h : PeriodicWiener 0) :
    HasFDerivAt (fun z : PeriodicWiener 2 × ℝ ↦ resFullOp γ la ω p h z.1 z.2)
      ((resLinOp la ω p).comp (ContinuousLinearMap.fst ℝ (PeriodicWiener 2) ℝ) -
        (ContinuousLinearMap.snd ℝ (PeriodicWiener 2) ℝ).smulRight h) (0, 0) := by
  let fstL := ContinuousLinearMap.fst ℝ (PeriodicWiener 2) ℝ
  let sndL := ContinuousLinearMap.snd ℝ (PeriodicWiener 2) ℝ
  have h1 := (resLinOp la ω p).hasFDerivAt.comp ((0 : PeriodicWiener 2), (0 : ℝ)) fstL.hasFDerivAt
  have h2 : HasFDerivAt (fun z : PeriodicWiener 2 × ℝ ↦ resQuadOp la ω p z.1)
      (0 : (PeriodicWiener 2 × ℝ) →L[ℝ] PeriodicWiener 0) (0, 0) := by
    have hq_eq : resQuadOp la ω p = fun U ↦ quadLinear 0 la ω p (PeriodicWiener.mulWeighted U U) :=
      funext (resQuadOp_def la ω p)
    have hq : ContDiff ℝ (⊤ : WithTop ℕ∞) (resQuadOp la ω p) := by
      rw [hq_eq]; exact PeriodicWiener.contDiff_clm_mulSelf (quadLinear 0 la ω p)
    have hd : HasFDerivAt (resQuadOp la ω p) (0 : PeriodicWiener 2 →L[ℝ] PeriodicWiener 0) 0 := by
      have hd0 := (hq.differentiable (by simp) 0).hasFDerivAt
      have hf : fderiv ℝ (resQuadOp la ω p) 0 = 0 := ContinuousLinearMap.ext fun V ↦ by
        rw [hq_eq, PeriodicWiener.fderiv_clm_mulSelf_apply,
          show PeriodicWiener.mulWeighted (0 : PeriodicWiener 2) V = 0 from
            PeriodicWiener.ext_apply fun _ ↦ by simp, map_zero, smul_zero, zero_apply]
      rwa [hf] at hd0
    have hc := hd.comp ((0 : PeriodicWiener 2), (0 : ℝ)) fstL.hasFDerivAt
    rw [ContinuousLinearMap.zero_comp] at hc
    exact hc
  have hp : DifferentiableAt ℝ (resPerturbOp γ ω h) 0 :=
    (contDiff_resPerturbOp γ ω h).differentiable (by simp) 0
  have hp0 := hp.hasFDerivAt.comp ((0 : PeriodicWiener 2), (0 : ℝ)) fstL.hasFDerivAt
  have h3 : HasFDerivAt (fun z : PeriodicWiener 2 × ℝ ↦ z.2 • resPerturbOp γ ω h z.1)
      ((0 : ℝ) • (fderiv ℝ (resPerturbOp γ ω h) 0 ∘L fstL) +
        sndL.smulRight (resPerturbOp γ ω h 0)) (0, 0) :=
    sndL.hasFDerivAt.smul hp0
  have h3' : HasFDerivAt (fun z : PeriodicWiener 2 × ℝ ↦ z.2 • resPerturbOp γ ω h z.1)
      (sndL.smulRight h) (0, 0) := by
    rwa [zero_smul, zero_add, resPerturbOp_zero] at h3
  have hdiff := (h1.sub h2).sub h3'
  rw [sub_zero] at hdiff
  exact hdiff.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    simp [resFullOp_def, fstL])

private def lsInCLM (k₀ : ℤ) (hk₀ : k₀ ≠ 0) :
    (((ℝ × ℝ) × ℝ) × resRangeSubmodule 2 k₀) →L[ℝ] (PeriodicWiener 2 × ℝ) :=
  (((pairModeRealCLM 2 k₀ hk₀).comp ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp
      (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) (resRangeSubmodule 2 k₀))) +
    (resRangeSubmodule 2 k₀).subtypeL.comp
      (ContinuousLinearMap.snd ℝ ((ℝ × ℝ) × ℝ) (resRangeSubmodule 2 k₀))).prod
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp
      (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) (resRangeSubmodule 2 k₀))))

private def lsEqMap (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀)
    (q : ((ℝ × ℝ) × ℝ) × resRangeSubmodule 2 k₀) : resRangeSubmodule 0 k₀ :=
  resRangeProjCLM 0 k₀ hR.k₀_ne_zero (resFullOp γ la ω p h
    (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero ((q.1.1.1 : ℂ) + (q.1.1.2 : ℂ) * Complex.I) +
      q.2.1) q.1.2)

private theorem lsEqMap_eq_comp (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) :
    lsEqMap γ la ω p h hR = (resRangeProjCLM 0 k₀ hR.k₀_ne_zero) ∘
      (fun z : PeriodicWiener 2 × ℝ ↦ resFullOp γ la ω p h z.1 z.2) ∘
      (lsInCLM k₀ hR.k₀_ne_zero) :=
  funext fun _ ↦ by
    simp only [lsEqMap, Function.comp_apply, lsInCLM, ContinuousLinearMap.prod_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Submodule.subtypeL_apply, pairModeRealCLM_apply]

private theorem lsEqMap_zero (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) : lsEqMap γ la ω p h hR (((0, 0), 0), 0) = 0 := by
  rw [lsEqMap_eq_comp]
  change resRangeProjCLM 0 k₀ hR.k₀_ne_zero (resFullOp γ la ω p h
    (lsInCLM k₀ hR.k₀_ne_zero 0).1 (lsInCLM k₀ hR.k₀_ne_zero 0).2) = 0
  rw [map_zero, Prod.fst_zero, Prod.snd_zero, resFullOp_zero, map_zero]

private theorem contDiff_lsEqMap (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) : ContDiff ℝ (⊤ : WithTop ℕ∞) (lsEqMap γ la ω p h hR) := by
  rw [lsEqMap_eq_comp]
  exact (resRangeProjCLM 0 k₀ hR.k₀_ne_zero).contDiff.comp
    ((contDiff_resFullOp_uncurry γ la ω p h).comp (lsInCLM k₀ hR.k₀_ne_zero).contDiff)

private theorem fderiv_lsEqMap_zero (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) :
    fderiv ℝ (lsEqMap γ la ω p h hR) (((0, 0), 0), 0) =
      (resLinEquiv hR : resRangeSubmodule 2 k₀ →L[ℝ] resRangeSubmodule 0 k₀).comp
          (ContinuousLinearMap.snd ℝ ((ℝ × ℝ) × ℝ) (resRangeSubmodule 2 k₀)) -
        ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp
            (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) (resRangeSubmodule 2 k₀))).smulRight
          (resRangeProjCLM 0 k₀ hR.k₀_ne_zero h) := by
  have hin : lsInCLM k₀ hR.k₀_ne_zero (((0, 0), 0), 0) = (0, 0) :=
    map_zero (lsInCLM k₀ hR.k₀_ne_zero)
  have h0 := hasFDerivAt_resFullOp_zero γ la ω p h; rw [← hin] at h0
  have hout : HasFDerivAt (lsEqMap γ la ω p h hR)
      ((resRangeProjCLM 0 k₀ hR.k₀_ne_zero).comp
        (((resLinOp la ω p).comp (ContinuousLinearMap.fst ℝ (PeriodicWiener 2) ℝ) -
            (ContinuousLinearMap.snd ℝ (PeriodicWiener 2) ℝ).smulRight h).comp
          (lsInCLM k₀ hR.k₀_ne_zero))) (((0, 0), 0), 0) := by
    rw [lsEqMap_eq_comp]
    exact (resRangeProjCLM 0 k₀ hR.k₀_ne_zero).hasFDerivAt.comp (((0, 0), 0), 0)
      (h0.comp (((0, 0), 0), 0) (lsInCLM k₀ hR.k₀_ne_zero).hasFDerivAt)
  rw [hout.fderiv]
  refine ContinuousLinearMap.ext fun ⟨⟨dw, dε⟩, du₂⟩ ↦ Subtype.ext ?_
  simp only [ContinuousLinearMap.comp_apply, sub_apply, lsInCLM, ContinuousLinearMap.prod_apply,
    add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Submodule.subtypeL_apply, ContinuousLinearMap.smulRight_apply, map_sub, map_add, map_smul,
    resLinOp_pairModeRealCLM hR dw, zero_add]
  change (resRangeProjCLM 0 k₀ hR.k₀_ne_zero (resLinOp la ω p du₂.1) : PeriodicWiener 0) -
      dε • (resRangeProjCLM 0 k₀ hR.k₀_ne_zero h : PeriodicWiener 0) =
    (resLinEquiv hR du₂ : PeriodicWiener 0) -
      dε • (resRangeProjCLM 0 k₀ hR.k₀_ne_zero h : PeriodicWiener 0)
  rw [coe_resRangeProjCLM_apply,
    (resProjCLM_eq_self_iff hR.k₀_ne_zero).mpr (resLinOp_mem_resRangeSubmodule hR du₂.1),
    coe_resLinEquiv_apply]

private theorem isInvertible_lsEqMap_inr (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) :
    (fderiv ℝ (lsEqMap γ la ω p h hR) (((0, 0), 0), 0) ∘L
      ContinuousLinearMap.inr ℝ ((ℝ × ℝ) × ℝ) (resRangeSubmodule 2 k₀)).IsInvertible := by
  rw [show fderiv ℝ (lsEqMap γ la ω p h hR) (((0, 0), 0), 0) ∘L
      ContinuousLinearMap.inr ℝ ((ℝ × ℝ) × ℝ) (resRangeSubmodule 2 k₀) =
      (resLinEquiv hR : resRangeSubmodule 2 k₀ →L[ℝ] resRangeSubmodule 0 k₀) from by
    rw [fderiv_lsEqMap_zero]; exact ContinuousLinearMap.ext fun _ ↦ by simp]
  exact ContinuousLinearMap.isInvertible_equiv

/-- Smooth Lyapunov-Schmidt range component $U_2(U_1, \varepsilon) \in R_2^\kappa \cap Z$ solving
$Q A(U_1 + U_2, \varepsilon) = 0$ locally near $((0, 0), 0)$, parameterized by
$((x, y), \varepsilon) \in (\mathbb{R} \times \mathbb{R}) \times \mathbb{R}$ with
$U_1 = \mathrm{pairMode}\; 2\; k_0\; (x + i y)$. -/
def lyapunovSchmidtU2 (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) : (ℝ × ℝ) × ℝ → resRangeSubmodule 2 k₀ :=
  ((contDiff_lsEqMap γ la ω p h hR).contDiffAt (x := (((0, 0), 0), 0))).implicitFunction
    (by simp) (isInvertible_lsEqMap_inr γ la ω p h hR)

/-- Full Lyapunov-Schmidt reconstructed profile $U_1 + U_2(U_1, \varepsilon) \in Z$. -/
def lyapunovSchmidtTotal (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (p_arg : (ℝ × ℝ) × ℝ) : PeriodicWiener 2 :=
  PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero ((p_arg.1.1 : ℂ) + (p_arg.1.2 : ℂ) * Complex.I) +
    (lyapunovSchmidtU2 γ la ω p h hR p_arg).1

/-- Definitional equation for `lyapunovSchmidtTotal`. -/
theorem lyapunovSchmidtTotal_def (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (p_arg : (ℝ × ℝ) × ℝ) :
    lyapunovSchmidtTotal γ la ω p h hR p_arg =
      PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero ((p_arg.1.1 : ℂ) + (p_arg.1.2 : ℂ) * Complex.I) +
        (lyapunovSchmidtU2 γ la ω p h hR p_arg).1 := (rfl)

@[simp] theorem lyapunovSchmidtU2_zero (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) : lyapunovSchmidtU2 γ la ω p h hR ((0, 0), 0) = 0 :=
  ContDiffAt.implicitFunction_apply_self _ _ _

@[simp] theorem lyapunovSchmidtTotal_zero (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) : lyapunovSchmidtTotal γ la ω p h hR ((0, 0), 0) = 0 := by
  rw [lyapunovSchmidtTotal_def, lyapunovSchmidtU2_zero]
  exact PeriodicWiener.ext_coeff fun k ↦ by simp

/-- Analytic and smooth regularity of `lyapunovSchmidtU2` at `((0, 0), 0)`. -/
theorem contDiffAt_lyapunovSchmidtU2 (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (lyapunovSchmidtU2 γ la ω p h hR) ((0, 0), 0) :=
  ContDiffAt.contDiffAt_implicitFunction _ _ _

/-- Analytic and smooth regularity of `lyapunovSchmidtTotal` at `((0, 0), 0)`. -/
theorem contDiffAt_lyapunovSchmidtTotal (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (lyapunovSchmidtTotal γ la ω p h hR) ((0, 0), 0) := by
  rw [show lyapunovSchmidtTotal γ la ω p h hR =
      fun p_arg ↦ pairModeRealCLM 2 k₀ hR.k₀_ne_zero p_arg.1 +
        (resRangeSubmodule 2 k₀).subtypeL (lyapunovSchmidtU2 γ la ω p h hR p_arg) from
    funext fun _ ↦ by simp [lyapunovSchmidtTotal_def, pairModeRealCLM_apply]]
  exact ((pairModeRealCLM 2 k₀ hR.k₀_ne_zero).contDiff.contDiffAt.comp _ contDiffAt_fst).add
    ((resRangeSubmodule 2 k₀).subtypeL.contDiff.contDiffAt.comp _
      (contDiffAt_lyapunovSchmidtU2 γ la ω p h hR))

/-- Local uniqueness equivalence characterizing `lyapunovSchmidtU2` as the unique small solution of
the projected equation $Q A(U_1 + u_2, \varepsilon) = 0$. -/
theorem eventually_resProj_resFullOp_eq_zero_iff (γ la ω p : ℝ) {k₀ : ℤ}
    (h : PeriodicWiener 0) (hR : IsSimpleResonance la ω p k₀) :
    ∀ᶠ q : ((ℝ × ℝ) × ℝ) × resRangeSubmodule 2 k₀ in 𝓝 (((0, 0), 0), 0),
      resProjCLM 0 k₀ hR.k₀_ne_zero (resFullOp γ la ω p h
        (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          ((q.1.1.1 : ℂ) + (q.1.1.2 : ℂ) * Complex.I) + q.2.1) q.1.2) = 0 ↔
        lyapunovSchmidtU2 γ la ω p h hR q.1 = q.2 := by
  filter_upwards [((contDiff_lsEqMap γ la ω p h hR).contDiffAt
    (x := (((0, 0), 0), 0))).eventually_apply_eq_iff_implicitFunction (by simp)
    (isInvertible_lsEqMap_inr γ la ω p h hR)] with q hq
  rw [lsEqMap_zero] at hq; exact Subtype.ext_iff.symm.trans hq

/-- Near `((0, 0), 0)`, the range projection of `resFullOp` vanishes along
`lyapunovSchmidtTotal`. -/
theorem eventually_resProj_resFullOp_lyapunovSchmidtTotal (γ la ω p : ℝ) {k₀ : ℤ}
    (h : PeriodicWiener 0) (hR : IsSimpleResonance la ω p k₀) :
    ∀ᶠ p_arg : (ℝ × ℝ) × ℝ in 𝓝 ((0, 0), 0),
      resProjCLM 0 k₀ hR.k₀_ne_zero
        (resFullOp γ la ω p h (lyapunovSchmidtTotal γ la ω p h hR p_arg) p_arg.2) = 0 := by
  filter_upwards [((contDiff_lsEqMap γ la ω p h hR).contDiffAt
    (x := (((0, 0), 0), 0))).eventually_apply_implicitFunction (by simp)
    (isInvertible_lsEqMap_inr γ la ω p h hR)] with p_arg hp
  rw [lsEqMap_zero] at hp; exact congrArg Subtype.val hp

/-- First Fréchet derivative of `(lyapunovSchmidtU2 ...).1` at `((0, 0), 0)`:
$\partial_{U_1} U_2(0, 0) = 0$ and $\partial_\varepsilon U_2(0, 0) = \mathcal{K}^{-1} Q h$. -/
theorem fderiv_lyapunovSchmidtU2_apply (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (dx dy dε : ℝ) :
    fderiv ℝ (fun p_arg ↦ (lyapunovSchmidtU2 γ la ω p h hR p_arg).1) ((0, 0), 0)
      ((dx, dy), dε) = dε • resRightInvCLM hR h := by
  have hs := (((contDiff_lsEqMap γ la ω p h hR).contDiffAt
    (x := (((0, 0), 0), 0))).hasStrictFDerivAt_implicitFunction (by simp)
    (isInvertible_lsEqMap_inr γ la ω p h hR)).hasFDerivAt
  have hval := (resRangeSubmodule 2 k₀).subtypeL.hasFDerivAt.comp (((0, 0), 0)) hs
  change HasFDerivAt (fun p_arg ↦ (lyapunovSchmidtU2 γ la ω p h hR p_arg).1) _ ((0, 0), 0) at hval
  have hinr : fderiv ℝ (lsEqMap γ la ω p h hR) (((0, 0), 0), 0) ∘L
      ContinuousLinearMap.inr ℝ ((ℝ × ℝ) × ℝ) (resRangeSubmodule 2 k₀) =
      (resLinEquiv hR : resRangeSubmodule 2 k₀ →L[ℝ] resRangeSubmodule 0 k₀) := by
    rw [fderiv_lsEqMap_zero]; exact ContinuousLinearMap.ext fun _ ↦ by simp
  have hinl : fderiv ℝ (lsEqMap γ la ω p h hR) (((0, 0), 0), 0) ∘L
      ContinuousLinearMap.inl ℝ ((ℝ × ℝ) × ℝ) (resRangeSubmodule 2 k₀) =
      -(ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).smulRight (resRangeProjCLM 0 k₀ hR.k₀_ne_zero h) := by
    rw [fderiv_lsEqMap_zero]; exact ContinuousLinearMap.ext fun _ ↦ by simp
  rw [hval.fderiv, hinr, hinl, ContinuousLinearMap.inverse_equiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_snd', map_neg, map_smul, neg_neg, Submodule.subtypeL_apply,
    ContinuousLinearEquiv.coe_coe, coe_resLinEquiv_symm_apply, coe_resRangeProjCLM_apply,
    resRightInvCLM_resProjCLM]

private theorem exists_u2_mvt_bounds (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) :
    ∃ (L r : ℝ), 0 < L ∧ 0 < r ∧
      (∀ w : ℝ × ℝ, ‖w‖ < r → ‖(lyapunovSchmidtU2 γ la ω p h hR (w, 0)).1‖ ≤ L * ‖w‖ ^ 2) ∧
      (∀ p_arg : (ℝ × ℝ) × ℝ, ‖p_arg‖ < r →
        ‖(lyapunovSchmidtU2 γ la ω p h hR p_arg).1 -
          (lyapunovSchmidtU2 γ la ω p h hR (p_arg.1, 0)).1 -
          p_arg.2 • resRightInvCLM hR h‖ ≤ L * |p_arg.2| * (‖p_arg.1‖ + |p_arg.2|)) := by
  let u : (ℝ × ℝ) × ℝ → PeriodicWiener 2 := fun q ↦ (lyapunovSchmidtU2 γ la ω p h hR q).1
  have hcu : ContDiffAt ℝ (⊤ : WithTop ℕ∞) u 0 :=
    (resRangeSubmodule 2 k₀).subtypeL.contDiff.contDiffAt.comp ((0, 0), 0)
      (contDiffAt_lyapunovSchmidtU2 γ la ω p h hR)
  have hdiff_ev : ∀ᶠ z in 𝓝 (0 : (ℝ × ℝ) × ℝ), DifferentiableAt ℝ u z :=
    ((hcu.of_le (by simp : (1 : WithTop ℕ∞) ≤ ⊤)).eventually (by simp)).mono fun _ hz ↦
      hz.differentiableAt one_ne_zero
  have hdf0 := (hcu.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  let L : ℝ := ‖fderiv ℝ (fderiv ℝ u) 0‖ + 1
  have hL : 0 < L := by positivity
  have hlip_ev : ∀ᶠ z in 𝓝 (0 : (ℝ × ℝ) × ℝ), ‖fderiv ℝ u z - fderiv ℝ u 0‖ ≤ L * ‖z‖ := by
    filter_upwards [(hasFDerivAt_iff_isLittleO_nhds_zero.mp hdf0.hasFDerivAt).bound zero_lt_one]
      with z hz
    rw [zero_add, one_mul] at hz
    have htri := norm_add_le (fderiv ℝ u z - fderiv ℝ u 0 - fderiv ℝ (fderiv ℝ u) 0 z)
      (fderiv ℝ (fderiv ℝ u) 0 z)
    rw [sub_add_cancel] at htri
    exact htri.trans ((add_le_add hz ((fderiv ℝ (fderiv ℝ u) 0).le_opNorm z)).trans_eq
      (by dsimp only [L]; ring))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hdiff_ev.and hlip_ev)
  let φ : (ℝ × ℝ) × ℝ → PeriodicWiener 2 := fun z ↦ u z - fderiv ℝ u 0 z
  have hφ_mvt : ∀ (R : ℝ), 0 ≤ R → R < r → ∀ x ∈ Metric.closedBall (0 : (ℝ × ℝ) × ℝ) R,
      ∀ y ∈ Metric.closedBall (0 : (ℝ × ℝ) × ℝ) R, ‖φ y - φ x‖ ≤ (L * R) * ‖y - x‖ := by
    intro R _ hRr x hx y hy
    have hsb := Metric.closedBall_subset_ball (x := (0 : (ℝ × ℝ) × ℝ)) hRr
    refine Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hr_sub (hsb hz)).1.sub (fderiv ℝ u 0).differentiableAt)
      (fun z hz ↦ ?_) (convex_closedBall 0 R) hx hy
    rw [show fderiv ℝ φ z = fderiv ℝ u z - fderiv ℝ u 0 by
      dsimp only [φ]
      rw [fderiv_fun_sub (hr_sub (hsb hz)).1 (fderiv ℝ u 0).differentiableAt,
        (fderiv ℝ u 0).fderiv]]
    exact ((hr_sub (hsb hz)).2).trans
      (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_zero_right] using hz) hL.le)
  refine ⟨L, r, hL, hr_pos, fun w hw ↦ ?_, fun p_arg hp ↦ ?_⟩
  · have hm := hφ_mvt ‖w‖ (norm_nonneg w) hw 0 (by simp [norm_nonneg]) (w, 0)
      (by simp [Prod.norm_def])
    have hφ0 : φ 0 = 0 := by
      change (lyapunovSchmidtU2 γ la ω p h hR ((0, 0), 0)).1 - fderiv ℝ u 0 0 = 0
      rw [lyapunovSchmidtU2_zero, map_zero, Submodule.coe_zero, sub_zero]
    have hφw : φ (w, 0) = u (w, 0) := by
      change u (w, 0) - fderiv ℝ u ((0, 0), 0) ((w.1, w.2), 0) = u (w, 0)
      rw [fderiv_lyapunovSchmidtU2_apply, zero_smul, sub_zero]
    rw [hφ0, hφw, sub_zero, show ‖(w, (0 : ℝ)) - (0 : (ℝ × ℝ) × ℝ)‖ = ‖w‖ by
      simp [Prod.norm_def]] at hm
    exact hm.trans_eq (by ring)
  · have hm := hφ_mvt ‖p_arg‖ (norm_nonneg p_arg) hp (p_arg.1, 0) (by simp [Prod.norm_def])
      p_arg (by simp)
    have hdiff_φ : φ p_arg - φ (p_arg.1, 0) =
        u p_arg - u (p_arg.1, 0) - p_arg.2 • resRightInvCLM hR h := by
      change (u p_arg - fderiv ℝ u ((0, 0), 0) ((p_arg.1.1, p_arg.1.2), p_arg.2)) -
        (u (p_arg.1, 0) - fderiv ℝ u ((0, 0), 0) ((p_arg.1.1, p_arg.1.2), 0)) = _
      rw [fderiv_lyapunovSchmidtU2_apply, fderiv_lyapunovSchmidtU2_apply, zero_smul, sub_zero]; abel
    have hnorm_sub : ‖p_arg - (p_arg.1, (0 : ℝ))‖ = |p_arg.2| := by
      rw [show p_arg - (p_arg.1, (0 : ℝ)) = ((0, 0), p_arg.2) by ext <;> simp]
      simp [Prod.norm_def]
    have hnorm_le : ‖p_arg‖ ≤ ‖p_arg.1‖ + |p_arg.2| := by
      rw [Prod.norm_def, Real.norm_eq_abs]
      exact max_le_add_of_nonneg (norm_nonneg _) (abs_nonneg _)
    rw [hdiff_φ, hnorm_sub] at hm
    exact hm.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnorm_le hL.le) (abs_nonneg _)).trans_eq (by ring))

/-- Two-variable Taylor expansion of `(lyapunovSchmidtU2 γ la ω p h hR p_arg).1` around the
`ε = 0` slice `(p_arg.1, 0)`. -/
theorem exists_lyapunovSchmidtU2_sub_eps_zero_bound (γ la ω p : ℝ) {k₀ : ℤ}
    (h : PeriodicWiener 0) (hR : IsSimpleResonance la ω p k₀) :
    ∃ C > 0, ∀ᶠ p_arg : (ℝ × ℝ) × ℝ in 𝓝 ((0, 0), 0),
      ‖(lyapunovSchmidtU2 γ la ω p h hR p_arg).1 -
        (lyapunovSchmidtU2 γ la ω p h hR (p_arg.1, 0)).1 -
        p_arg.2 • resRightInvCLM hR h‖ ≤ C * |p_arg.2| * (‖p_arg.1‖ + |p_arg.2|) := by
  obtain ⟨L, r, hL, hr, _, hsub⟩ := exists_u2_mvt_bounds γ la ω p h hR
  refine ⟨L, hL, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : (ℝ × ℝ) × ℝ) hr] with p_arg hp
  exact hsub p_arg (by simpa [Metric.mem_ball, dist_zero_right] using hp)

/-- At `ε = 0`, quadratic approximation
$U_2(U_1, 0) = \mathcal{K}^{-1} Q \mathcal{F}(U_1) + O(\|w\|^3)$. -/
theorem exists_lyapunovSchmidtU2_eps_zero_bound (γ la ω p : ℝ) {k₀ : ℤ}
    (h : PeriodicWiener 0) (hR : IsSimpleResonance la ω p k₀) :
    ∃ C > 0, ∀ᶠ w : ℝ × ℝ in 𝓝 (0, 0),
      ‖(lyapunovSchmidtU2 γ la ω p h hR (w, 0)).1 -
        resRightInvCLM hR (resQuadOp la ω p (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)))‖ ≤ C * ‖w‖ ^ 3 := by
  obtain ⟨L, r, hL, hr, hu0, _⟩ := exists_u2_mvt_bounds γ la ω p h hR
  have hev0 := (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))).continuousAt.eventually
    (eventually_resProj_resFullOp_lyapunovSchmidtTotal γ la ω p h hR)
  let K₁ : ℝ := ‖pairModeRealCLM 2 k₀ hR.k₀_ne_zero‖
  let M : ℝ := ‖resRightInvCLM hR‖ * ‖quadLinear 0 la ω p‖ * (4 * L * (2 * K₁ + L)) + 1
  refine ⟨M, by positivity, ?_⟩
  filter_upwards [hev0, Metric.ball_mem_nhds (0 : ℝ × ℝ) (lt_min hr zero_lt_one)] with w hw hball
  have hw_lt : ‖w‖ < min r 1 := by simpa [Metric.mem_ball, dist_zero_right] using hball
  have hwr : ‖w‖ < r := hw_lt.trans_le (min_le_left _ _)
  have hw1 : ‖w‖ ≤ 1 := (hw_lt.trans_le (min_le_right _ _)).le
  let U₁ := PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)
  let u₂ := (lyapunovSchmidtU2 γ la ω p h hR (w, 0)).1
  have hu₂_mem : u₂ ∈ resRangeSubmodule 2 k₀ := (lyapunovSchmidtU2 γ la ω p h hR (w, 0)).2
  have hU₁ : U₁ = pairModeRealCLM 2 k₀ hR.k₀_ne_zero w :=
    (pairModeRealCLM_apply 2 k₀ hR.k₀_ne_zero w).symm
  have hfp : u₂ = resRightInvCLM hR (resQuadOp la ω p (U₁ + u₂)) := by
    have hinv := congrArg (resRightInvCLM hR) hw
    rw [map_zero, resRightInvCLM_resProjCLM, resFullOp_def, zero_smul, sub_zero, map_sub,
      lyapunovSchmidtTotal_def] at hinv
    change resRightInvCLM hR (resLinOp la ω p (U₁ + u₂)) -
      resRightInvCLM hR (resQuadOp la ω p (U₁ + u₂)) = 0 at hinv
    rw [map_add, hU₁, resLinOp_pairModeRealCLM hR w, zero_add, resRightInvCLM_resLinOp, ← hU₁,
      (resProjCLM_eq_self_iff hR.k₀_ne_zero).mpr hu₂_mem] at hinv
    exact sub_eq_zero.mp hinv
  have hdiff : u₂ - resRightInvCLM hR (resQuadOp la ω p U₁) =
      resRightInvCLM hR
        (quadLinear 0 la ω p (PeriodicWiener.mulWeighted u₂ ((2 : ℝ) • U₁ + u₂))) := by
    conv_lhs => rw [hfp]
    rw [resQuadOp_def, resQuadOp_def, ← map_sub, ← map_sub,
      show PeriodicWiener.mulWeighted (U₁ + u₂) (U₁ + u₂) - PeriodicWiener.mulWeighted U₁ U₁ =
        PeriodicWiener.mulWeighted u₂ ((2 : ℝ) • U₁ + u₂) from
        PeriodicWiener.ext_apply fun _ ↦ by simp; ring]
  have hu₂_le : ‖u₂‖ ≤ L * ‖w‖ ^ 2 := hu0 w hwr
  have hu₂_lin : ‖u₂‖ ≤ L * ‖w‖ :=
    hu₂_le.trans ((by ring : L * ‖w‖ ^ 2 = L * ‖w‖ * ‖w‖) ▸
      (mul_le_mul_of_nonneg_left hw1 (by positivity)).trans_eq (mul_one _))
  have hU₁_le : ‖U₁‖ ≤ K₁ * ‖w‖ := hU₁ ▸ (pairModeRealCLM 2 k₀ hR.k₀_ne_zero).le_opNorm w
  have hcomb_le : ‖(2 : ℝ) • U₁ + u₂‖ ≤ (2 * K₁ + L) * ‖w‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [hU₁_le, hu₂_lin]
  have hprod_le : ‖PeriodicWiener.mulWeighted u₂ ((2 : ℝ) • U₁ + u₂)‖ ≤
      4 * L * (2 * K₁ + L) * ‖w‖ ^ 3 := by
    refine (PeriodicWiener.norm_mulWeighted_le _ _).trans ?_
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num, mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul hu₂_le hcomb_le (norm_nonneg _) (by positivity)) (by norm_num)).trans_eq
      (by ring)
  rw [hdiff]
  refine ((resRightInvCLM hR).le_opNorm _).trans ?_
  refine (mul_le_mul_of_nonneg_left (((quadLinear 0 la ω p).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _))) (norm_nonneg _)).trans ?_
  dsimp only [M]; linarith [show 0 ≤ ‖w‖ ^ 3 by positivity]

/-- Reduced two-dimensional bifurcation map sending `((x, y), ε)` to
`(-(coeff (resFullOp ... ) k₀).re, -(coeff (resFullOp ... ) k₀).im)`. -/
def bifurcationMap (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (p_arg : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  let c := PeriodicWiener.coeff
    (resFullOp γ la ω p h (lyapunovSchmidtTotal γ la ω p h hR p_arg) p_arg.2) k₀
  (-c.re, -c.im)

/-- Definitional equation for `bifurcationMap`. -/
theorem bifurcationMap_def (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (p_arg : (ℝ × ℝ) × ℝ) :
    bifurcationMap γ la ω p h hR p_arg =
      let c := PeriodicWiener.coeff
        (resFullOp γ la ω p h (lyapunovSchmidtTotal γ la ω p h hR p_arg) p_arg.2) k₀
      (-c.re, -c.im) := (rfl)

/-- Analytic and smooth regularity of `bifurcationMap` at `((0, 0), 0)`. -/
theorem contDiffAt_bifurcationMap (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (bifurcationMap γ la ω p h hR) ((0, 0), 0) := by
  let proj : PeriodicWiener 0 →L[ℝ] ℝ × ℝ :=
    (-(Complex.reCLM.comp (PeriodicWiener.coeffCLM 0 k₀))).prod
      (-(Complex.imCLM.comp (PeriodicWiener.coeffCLM 0 k₀)))
  rw [show bifurcationMap γ la ω p h hR =
      proj ∘ (fun z : PeriodicWiener 2 × ℝ ↦ resFullOp γ la ω p h z.1 z.2) ∘
        fun p_arg : (ℝ × ℝ) × ℝ ↦ (lyapunovSchmidtTotal γ la ω p h hR p_arg, p_arg.2) from
    funext fun p_arg ↦ by simp [bifurcationMap_def, proj]]
  exact proj.contDiff.contDiffAt.comp ((0, 0), 0)
    ((contDiff_resFullOp_uncurry γ la ω p h).contDiffAt.comp ((0, 0), 0)
      ((contDiffAt_lyapunovSchmidtTotal γ la ω p h hR).prodMk contDiffAt_snd))

@[simp] theorem bifurcationMap_zero (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) : bifurcationMap γ la ω p h hR ((0, 0), 0) = (0, 0) := by
  rw [bifurcationMap_def, lyapunovSchmidtTotal_zero, resFullOp_zero]; simp

/-- Near `((0, 0), 0)`, `bifurcationMap` vanishes if and only if `lyapunovSchmidtTotal` solves
`resFullOp = 0`. -/
theorem eventually_bifurcationMap_eq_zero_iff (γ la ω p : ℝ) {k₀ : ℤ}
    (h : PeriodicWiener 0) (hR : IsSimpleResonance la ω p k₀) :
    ∀ᶠ p_arg : (ℝ × ℝ) × ℝ in 𝓝 ((0, 0), 0),
      bifurcationMap γ la ω p h hR p_arg = (0, 0) ↔
        resFullOp γ la ω p h (lyapunovSchmidtTotal γ la ω p h hR p_arg) p_arg.2 = 0 := by
  filter_upwards [eventually_resProj_resFullOp_lyapunovSchmidtTotal γ la ω p h hR] with p_arg hQ
  let F := resFullOp γ la ω p h (lyapunovSchmidtTotal γ la ω p h hR p_arg) p_arg.2
  have hker : F ∈ resKernelSubmodule 0 k₀ := (resProjCLM_eq_zero_iff hR.k₀_ne_zero).mp hQ
  refine ⟨fun hbif ↦ ?_, fun hF ↦ ?_⟩
  · have hre : (PeriodicWiener.coeff F k₀).re = 0 := by
      have h1 := congrArg Prod.fst hbif; change -(PeriodicWiener.coeff F k₀).re = 0 at h1; linarith
    have him : (PeriodicWiener.coeff F k₀).im = 0 := by
      have h2 := congrArg Prod.snd hbif; change -(PeriodicWiener.coeff F k₀).im = 0 at h2; linarith
    have hc0 : PeriodicWiener.coeff F k₀ = 0 := Complex.ext hre him
    refine PeriodicWiener.ext_coeff fun k ↦ ?_
    rw [PeriodicWiener.coeff_zero]
    rcases eq_or_ne k k₀ with rfl | hk1
    · exact hc0
    · rcases eq_or_ne k (-k₀) with rfl | hk2
      · rw [PeriodicWiener.coeff_neg_mode, hc0, star_zero]
      · exact (mem_resKernelSubmodule_iff.mp hker) k hk1 hk2
  · change (-(PeriodicWiener.coeff F k₀).re, -(PeriodicWiener.coeff F k₀).im) = (0, 0)
    rw [show F = 0 from hF]; simp

@[simp] theorem coeff_lyapunovSchmidtTotal_k₀ (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (x y ε : ℝ) :
    PeriodicWiener.coeff (lyapunovSchmidtTotal γ la ω p h hR ((x, y), ε)) k₀ =
      (x : ℂ) + (y : ℂ) * Complex.I := by
  have hu := (mem_resRangeSubmodule_iff.mp (lyapunovSchmidtU2 γ la ω p h hR ((x, y), ε)).2).1
  rw [lyapunovSchmidtTotal_def, PeriodicWiener.coeff_add, PeriodicWiener.coeff_pairMode, hu]
  simp

/-- Real-part infinite series appearing in the `ε ^ 2` coefficient of the reduced bifurcation
equations. -/
def bifQuadSumRe (la ω p : ℝ) (k₀ : ℤ) (h : PeriodicWiener 0) : ℝ :=
  ∑' k : ℤ, if k = 0 ∨ k = k₀ ∨ k = -k₀ ∨ k = 2 * k₀ then 0
    else (k₀ : ℝ) * ((k : ℝ) - (k₀ : ℝ)) *
      (muCoeff h k * muCoeff h (k - k₀) + nuCoeff h k * nuCoeff h (k - k₀)) /
      (resMultiplier la ω p k * resMultiplier la ω p (k - k₀))

/-- Definitional equation for `bifQuadSumRe`. -/
theorem bifQuadSumRe_def (la ω p : ℝ) (k₀ : ℤ) (h : PeriodicWiener 0) :
    bifQuadSumRe la ω p k₀ h = ∑' k : ℤ, if k = 0 ∨ k = k₀ ∨ k = -k₀ ∨ k = 2 * k₀ then 0
      else (k₀ : ℝ) * ((k : ℝ) - (k₀ : ℝ)) *
        (muCoeff h k * muCoeff h (k - k₀) + nuCoeff h k * nuCoeff h (k - k₀)) /
        (resMultiplier la ω p k * resMultiplier la ω p (k - k₀)) := (rfl)

/-- Imaginary-part infinite series appearing in the `ε ^ 2` coefficient of the reduced bifurcation
equations. -/
def bifQuadSumIm (la ω p : ℝ) (k₀ : ℤ) (h : PeriodicWiener 0) : ℝ :=
  ∑' k : ℤ, if k = 0 ∨ k = k₀ ∨ k = -k₀ ∨ k = 2 * k₀ then 0
    else (k₀ : ℝ) * ((k : ℝ) - (k₀ : ℝ)) *
      (muCoeff h (k - k₀) * nuCoeff h k - muCoeff h k * nuCoeff h (k - k₀)) /
      (resMultiplier la ω p k * resMultiplier la ω p (k - k₀))

/-- Definitional equation for `bifQuadSumIm`. -/
theorem bifQuadSumIm_def (la ω p : ℝ) (k₀ : ℤ) (h : PeriodicWiener 0) :
    bifQuadSumIm la ω p k₀ h = ∑' k : ℤ, if k = 0 ∨ k = k₀ ∨ k = -k₀ ∨ k = 2 * k₀ then 0
      else (k₀ : ℝ) * ((k : ℝ) - (k₀ : ℝ)) *
        (muCoeff h (k - k₀) * nuCoeff h k - muCoeff h k * nuCoeff h (k - k₀)) /
        (resMultiplier la ω p k * resMultiplier la ω p (k - k₀)) := (rfl)

private def bifQuadTermComplex {la ω p : ℝ} {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (k : ℤ) : ℂ :=
  (k₀ : ℂ) * ((k : ℂ) - (k₀ : ℂ)) * PeriodicWiener.coeff (resRightInvCLM hR h) k *
    PeriodicWiener.coeff (resRightInvCLM hR h) (k₀ - k)

private theorem bifQuadTermComplex_re_im {la ω p : ℝ} {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (k : ℤ) :
    (bifQuadTermComplex h hR k).re =
      (if k = 0 ∨ k = k₀ ∨ k = -k₀ ∨ k = 2 * k₀ then 0
        else (k₀ : ℝ) * ((k : ℝ) - (k₀ : ℝ)) *
          (muCoeff h k * muCoeff h (k - k₀) + nuCoeff h k * nuCoeff h (k - k₀)) /
          (resMultiplier la ω p k * resMultiplier la ω p (k - k₀))) ∧
    (bifQuadTermComplex h hR k).im =
      (if k = 0 ∨ k = k₀ ∨ k = -k₀ ∨ k = 2 * k₀ then 0
        else (k₀ : ℝ) * ((k : ℝ) - (k₀ : ℝ)) *
          (muCoeff h (k - k₀) * nuCoeff h k - muCoeff h k * nuCoeff h (k - k₀)) /
          (resMultiplier la ω p k * resMultiplier la ω p (k - k₀))) := by
  unfold bifQuadTermComplex
  rw [show k₀ - k = -(k - k₀) by omega, PeriodicWiener.coeff_neg_mode, coeff_resRightInvCLM,
    coeff_resRightInvCLM]
  by_cases hex : k = 0 ∨ k = k₀ ∨ k = -k₀ ∨ k = 2 * k₀
  · simp only [hex, ↓reduceIte]; rcases hex with rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · rw [show 2 * k₀ - k₀ = k₀ by omega]; simp
  · simp only [hex, ↓reduceIte, show ¬(k = k₀ ∨ k = -k₀) by omega,
      show ¬(k - k₀ = k₀ ∨ k - k₀ = -k₀) by omega]
    rw [coeff_eq_muCoeff_add_nuCoeff_I h k, coeff_eq_muCoeff_add_nuCoeff_I h (k - k₀),
      ← Complex.ofReal_inv, ← Complex.ofReal_inv]
    simp only [star_mul', star_add, RCLike.star_def, Complex.conj_ofReal, Complex.conj_I,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
      Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
      div_eq_mul_inv, mul_inv]
    constructor <;> ring

private theorem summable_bifQuadTermComplex {la ω p : ℝ} {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) : Summable (bifQuadTermComplex h hR) := by
  let V₀ := resRightInvCLM hR h
  have hlin : Summable fun j : ℤ ↦ ‖(j : ℂ)‖ * ‖PeriodicWiener.coeff V₀ j‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
      V₀.summable_weight_norm_coeff
    by_cases hj : j = 0
    · subst hj; simp [norm_nonneg]
    · rw [wienerWeight_of_ne_zero 2 hj, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs,
        Int.cast_natCast]
      exact mul_le_mul_of_nonneg_right
        (le_self_pow₀ (by exact_mod_cast Int.natAbs_pos.mpr hj) two_ne_zero) (norm_nonneg _)
  have hshift := (Equiv.subLeft k₀).summable_iff.mpr hlin
  refine Summable.of_norm_bounded (hshift.mul_left (‖(k₀ : ℂ)‖ * ‖V₀‖)) fun k ↦ ?_
  unfold bifQuadTermComplex
  rw [norm_mul, norm_mul, norm_mul, show ‖(k : ℂ) - (k₀ : ℂ)‖ = ‖((k₀ - k : ℤ) : ℂ)‖ by
    rw [Int.cast_sub, ← norm_neg, neg_sub]]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (PeriodicWiener.norm_coeff_le V₀ k)
    (by positivity)) (norm_nonneg _)).trans_eq ?_
  change ‖(k₀ : ℂ)‖ * ‖((k₀ - k : ℤ) : ℂ)‖ * ‖V₀‖ * ‖PeriodicWiener.coeff V₀ (k₀ - k)‖ =
    ‖(k₀ : ℂ)‖ * ‖V₀‖ * (‖((k₀ - k : ℤ) : ℂ)‖ * ‖PeriodicWiener.coeff V₀ (k₀ - k)‖)
  ring

/-- Summability of the series defining `bifQuadSumRe` under `IsSimpleResonance`. -/
theorem summable_bifQuadSumRe {la ω p : ℝ} {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) :
    Summable fun k : ℤ ↦ if k = 0 ∨ k = k₀ ∨ k = -k₀ ∨ k = 2 * k₀ then (0 : ℝ)
      else (k₀ : ℝ) * ((k : ℝ) - (k₀ : ℝ)) *
        (muCoeff h k * muCoeff h (k - k₀) + nuCoeff h k * nuCoeff h (k - k₀)) /
        (resMultiplier la ω p k * resMultiplier la ω p (k - k₀)) :=
  (Complex.hasSum_re (summable_bifQuadTermComplex h hR).hasSum).summable.congr fun k ↦
    (bifQuadTermComplex_re_im h hR k).1

/-- Summability of the series defining `bifQuadSumIm` under `IsSimpleResonance`. -/
theorem summable_bifQuadSumIm {la ω p : ℝ} {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) :
    Summable fun k : ℤ ↦ if k = 0 ∨ k = k₀ ∨ k = -k₀ ∨ k = 2 * k₀ then (0 : ℝ)
      else (k₀ : ℝ) * ((k : ℝ) - (k₀ : ℝ)) *
        (muCoeff h (k - k₀) * nuCoeff h k - muCoeff h k * nuCoeff h (k - k₀)) /
        (resMultiplier la ω p k * resMultiplier la ω p (k - k₀)) :=
  (Complex.hasSum_im (summable_bifQuadTermComplex h hR).hasSum).summable.congr fun k ↦
    (bifQuadTermComplex_re_im h hR k).2

private theorem coeff_mulWeighted_eq_tsum {m : ℕ} (U V : PeriodicWiener m) (k : ℤ) :
    PeriodicWiener.coeff (PeriodicWiener.mulWeighted U V) k =
      ∑' j : ℤ, PeriodicWiener.coeff U j * PeriodicWiener.coeff V (k - j) := by
  rw [PeriodicWiener.coeff_mulWeighted, DiscreteConvolution.AddLpOneAlgebra.ofConv_mul_apply]
  exact tsum_congr fun j ↦ by simp

private theorem tsum_bifQuadTermComplex_eq {la ω p : ℝ} {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) :
    ((-2 / (k₀ : ℝ) ^ 2 : ℝ) : ℂ) * (∑' k : ℤ, bifQuadTermComplex h hR k) =
      PeriodicWiener.coeff
        (PeriodicWiener.mulWeighted (resRightInvCLM hR h) (resRightInvCLM hR h)) k₀ := by
  have hs := summable_bifQuadTermComplex h hR
  have hs_sub := (Equiv.subLeft k₀).summable_iff.mpr hs
  have hshift := (Equiv.subLeft k₀).tsum_eq (bifQuadTermComplex h hR)
  have h2 : (2 : ℂ) * (∑' k : ℤ, bifQuadTermComplex h hR k) = -((k₀ : ℂ) ^ 2) *
      PeriodicWiener.coeff
        (PeriodicWiener.mulWeighted (resRightInvCLM hR h) (resRightInvCLM hR h)) k₀ := by
    calc (2 : ℂ) * (∑' k : ℤ, bifQuadTermComplex h hR k)
        = (∑' k : ℤ, bifQuadTermComplex h hR k) +
            (∑' k : ℤ, bifQuadTermComplex h hR (k₀ - k)) := by
          rw [two_mul]; exact congrArg (_ + ·) hshift.symm
      _ = ∑' k : ℤ, (bifQuadTermComplex h hR k + bifQuadTermComplex h hR (k₀ - k)) :=
            (hs.tsum_add hs_sub).symm
      _ = ∑' k : ℤ, -((k₀ : ℂ) ^ 2) *
            (PeriodicWiener.coeff (resRightInvCLM hR h) k *
              PeriodicWiener.coeff (resRightInvCLM hR h) (k₀ - k)) :=
            tsum_congr fun k ↦ by
              unfold bifQuadTermComplex; rw [show k₀ - (k₀ - k) = k by omega, Int.cast_sub]; ring
      _ = -((k₀ : ℂ) ^ 2) * PeriodicWiener.coeff
            (PeriodicWiener.mulWeighted (resRightInvCLM hR h) (resRightInvCLM hR h)) k₀ := by
            rw [tsum_mul_left, coeff_mulWeighted_eq_tsum]
  have hk0C : ((k₀ : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.mpr hR.k₀_ne_zero)
  calc ((-2 / (k₀ : ℝ) ^ 2 : ℝ) : ℂ) * (∑' k : ℤ, bifQuadTermComplex h hR k)
      = (-(((k₀ : ℂ) ^ 2)⁻¹)) * ((2 : ℂ) * (∑' k : ℤ, bifQuadTermComplex h hR k)) := by
        push_cast; ring
    _ = (((k₀ : ℂ) ^ 2)⁻¹ * (k₀ : ℂ) ^ 2) * PeriodicWiener.coeff
          (PeriodicWiener.mulWeighted (resRightInvCLM hR h) (resRightInvCLM hR h)) k₀ := by
        rw [h2]; ring
    _ = PeriodicWiener.coeff
          (PeriodicWiener.mulWeighted (resRightInvCLM hR h) (resRightInvCLM hR h)) k₀ := by
        rw [inv_mul_cancel₀ hk0C, one_mul]

/-- Exact identification of `-2 / k₀ ^ 2 * bifQuadSumRe` with the real part of the `k₀`-th Fourier
coefficient of `(resRightInvCLM hR h) ^ 2`. -/
theorem two_div_sq_mul_bifQuadSumRe_eq {la ω p : ℝ} {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) :
    -2 / (k₀ : ℝ) ^ 2 * bifQuadSumRe la ω p k₀ h =
      (PeriodicWiener.coeff
        (PeriodicWiener.mulWeighted (resRightInvCLM hR h) (resRightInvCLM hR h)) k₀).re := by
  have hc := congrArg Complex.re (tsum_bifQuadTermComplex_eq h hR)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_tsum (summable_bifQuadTermComplex h hR)] at hc
  rw [← hc, bifQuadSumRe_def]
  exact congrArg _ (tsum_congr fun k ↦ (bifQuadTermComplex_re_im h hR k).1.symm)

/-- Exact identification of `-2 / k₀ ^ 2 * bifQuadSumIm` with the imaginary part of the `k₀`-th
Fourier coefficient of `(resRightInvCLM hR h) ^ 2`. -/
theorem two_div_sq_mul_bifQuadSumIm_eq {la ω p : ℝ} {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) :
    -2 / (k₀ : ℝ) ^ 2 * bifQuadSumIm la ω p k₀ h =
      (PeriodicWiener.coeff
        (PeriodicWiener.mulWeighted (resRightInvCLM hR h) (resRightInvCLM hR h)) k₀).im := by
  have hc := congrArg Complex.im (tsum_bifQuadTermComplex_eq h hR)
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.im_tsum (summable_bifQuadTermComplex h hR)] at hc
  rw [← hc, bifQuadSumIm_def]
  exact congrArg _ (tsum_congr fun k ↦ (bifQuadTermComplex_re_im h hR k).2.symm)

/-- Explicit asymptotic jet of the reduced bifurcation equations at `((x, y), ε)`. -/
def bifurcationJet (γ la ω p : ℝ) (k₀ : ℤ) (h : PeriodicWiener 0)
    (p_arg : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  let x := p_arg.1.1; let y := p_arg.1.2; let ε := p_arg.2
  (2 * (muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0) * ε * x +
      (2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + γ * ω * (k₀ : ℝ)) * ε * y +
      muCoeff h k₀ * ε +
      2 * (1 - resMultiplier la ω p (2 * k₀)) / resMultiplier la ω p (2 * k₀) *
        x * (x ^ 2 + y ^ 2) - 2 * ε ^ 2 / (k₀ : ℝ) ^ 2 * bifQuadSumRe la ω p k₀ h,
    (2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) - γ * ω * (k₀ : ℝ)) * ε * x +
      2 * (-muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0) * ε * y +
      nuCoeff h k₀ * ε +
      2 * (1 - resMultiplier la ω p (2 * k₀)) / resMultiplier la ω p (2 * k₀) *
        y * (x ^ 2 + y ^ 2) - 2 * ε ^ 2 / (k₀ : ℝ) ^ 2 * bifQuadSumIm la ω p k₀ h)

/-- Definitional equation for `bifurcationJet`. -/
theorem bifurcationJet_def (γ la ω p : ℝ) (k₀ : ℤ) (h : PeriodicWiener 0)
    (p_arg : (ℝ × ℝ) × ℝ) :
    bifurcationJet γ la ω p k₀ h p_arg =
      let x := p_arg.1.1; let y := p_arg.1.2; let ε := p_arg.2
      (2 * (muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0) * ε * x +
          (2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + γ * ω * (k₀ : ℝ)) * ε * y +
          muCoeff h k₀ * ε +
          2 * (1 - resMultiplier la ω p (2 * k₀)) / resMultiplier la ω p (2 * k₀) *
            x * (x ^ 2 + y ^ 2) - 2 * ε ^ 2 / (k₀ : ℝ) ^ 2 * bifQuadSumRe la ω p k₀ h,
        (2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) - γ * ω * (k₀ : ℝ)) * ε * x +
          2 * (-muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0) * ε * y +
          nuCoeff h k₀ * ε +
          2 * (1 - resMultiplier la ω p (2 * k₀)) / resMultiplier la ω p (2 * k₀) *
            y * (x ^ 2 + y ^ 2) - 2 * ε ^ 2 / (k₀ : ℝ) ^ 2 * bifQuadSumIm la ω p k₀ h) := (rfl)

@[simp] theorem bifurcationJet_fst (γ la ω p : ℝ) (k₀ : ℤ) (h : PeriodicWiener 0) (x y ε : ℝ) :
    (bifurcationJet γ la ω p k₀ h ((x, y), ε)).1 =
      2 * (muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0) * ε * x +
        (2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + γ * ω * (k₀ : ℝ)) * ε * y +
        muCoeff h k₀ * ε +
        2 * (1 - resMultiplier la ω p (2 * k₀)) / resMultiplier la ω p (2 * k₀) *
          x * (x ^ 2 + y ^ 2) - 2 * ε ^ 2 / (k₀ : ℝ) ^ 2 * bifQuadSumRe la ω p k₀ h := (rfl)

@[simp] theorem bifurcationJet_snd (γ la ω p : ℝ) (k₀ : ℤ) (h : PeriodicWiener 0) (x y ε : ℝ) :
    (bifurcationJet γ la ω p k₀ h ((x, y), ε)).2 =
      (2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) - γ * ω * (k₀ : ℝ)) * ε * x +
        2 * (-muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0) * ε * y +
        nuCoeff h k₀ * ε +
        2 * (1 - resMultiplier la ω p (2 * k₀)) / resMultiplier la ω p (2 * k₀) *
          y * (x ^ 2 + y ^ 2) - 2 * ε ^ 2 / (k₀ : ℝ) ^ 2 * bifQuadSumIm la ω p k₀ h := (rfl)

@[simp] theorem bifurcationJet_zero (γ la ω p : ℝ) (k₀ : ℤ) (h : PeriodicWiener 0) :
    bifurcationJet γ la ω p k₀ h ((0, 0), 0) = (0, 0) := by ext <;> simp

private theorem coeff_mulWeighted_pairMode_left {m : ℕ} (k₀ : ℤ) (hk₀ : k₀ ≠ 0) (c : ℂ)
    (V : PeriodicWiener m) :
    PeriodicWiener.coeff (PeriodicWiener.mulWeighted (PeriodicWiener.pairMode m k₀ hk₀ c) V) k₀ =
      c * PeriodicWiener.coeff V 0 + star c * PeriodicWiener.coeff V (2 * k₀) := by
  have hne : k₀ ≠ -k₀ := fun h ↦ hk₀ (by omega)
  rw [coeff_mulWeighted_eq_tsum, tsum_eq_sum (s := {k₀, -k₀})]
  · rw [Finset.sum_pair hne, PeriodicWiener.coeff_pairMode, PeriodicWiener.coeff_pairMode]
    simp only [↓reduceIte, hne.symm, sub_self, show k₀ - -k₀ = 2 * k₀ by omega]
  · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [PeriodicWiener.coeff_pairMode, hj.1, hj.2]

private theorem coeff_mulWeighted_pairMode_self_k₀ {m : ℕ} (k₀ : ℤ) (hk₀ : k₀ ≠ 0) (c : ℂ) :
    PeriodicWiener.coeff (PeriodicWiener.mulWeighted
      (PeriodicWiener.pairMode m k₀ hk₀ c) (PeriodicWiener.pairMode m k₀ hk₀ c)) k₀ = 0 := by
  rw [coeff_mulWeighted_pairMode_left]
  simp [hk₀.symm, show (0 : ℤ) ≠ -k₀ by omega, show 2 * k₀ ≠ k₀ by omega,
    show 2 * k₀ ≠ -k₀ by omega]

private theorem coeff_mulWeighted_pairMode_self_two_mul {m : ℕ} (k₀ : ℤ) (hk₀ : k₀ ≠ 0) (c : ℂ) :
    PeriodicWiener.coeff (PeriodicWiener.mulWeighted
      (PeriodicWiener.pairMode m k₀ hk₀ c) (PeriodicWiener.pairMode m k₀ hk₀ c))
      (2 * k₀) = c ^ 2 := by
  rw [coeff_mulWeighted_eq_tsum, tsum_eq_single k₀]
  · rw [PeriodicWiener.coeff_pairMode, show 2 * k₀ - k₀ = k₀ by omega]; simp [sq]
  · intro j hj
    by_cases hjneg : j = -k₀
    · subst hjneg
      rw [PeriodicWiener.coeff_pairMode (k := 2 * k₀ - -k₀),
        ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega),
        ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega), mul_zero]
    · rw [PeriodicWiener.coeff_pairMode (k := j), ite_eq_right_iff.mpr fun hc ↦ absurd hc hj,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hjneg, zero_mul]

private theorem norm_coeff_mulWeighted_le {m : ℕ} (U V : PeriodicWiener m) (k : ℤ) :
    ‖PeriodicWiener.coeff (PeriodicWiener.mulWeighted U V) k‖ ≤ ‖U‖ * ‖V‖ := by
  let U₀ := PeriodicWiener.inclCLM (Nat.zero_le m) U
  let V₀ := PeriodicWiener.inclCLM (Nat.zero_le m) V
  have hinc : PeriodicWiener.inclCLM (Nat.zero_le m) (PeriodicWiener.mulWeighted U V) =
      PeriodicWiener.mulWeighted U₀ V₀ :=
    PeriodicWiener.ext_apply fun _ ↦ by
      simp only [PeriodicWiener.inclCLM_apply, PeriodicWiener.mulWeighted_apply, U₀, V₀]
  rw [← PeriodicWiener.coeff_inclCLM (Nat.zero_le m), hinc]
  exact (PeriodicWiener.norm_coeff_le _ k).trans ((PeriodicWiener.lemma_one U₀ V₀).trans
    (mul_le_mul (PeriodicWiener.norm_inclCLM_le _ U) (PeriodicWiener.norm_inclCLM_le _ V)
      (norm_nonneg _) (norm_nonneg _)))

private def jetComplexOp (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (x y ε : ℝ) : ℂ :=
  let c₀ : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  let U₁ := PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero c₀
  let V₀ := resRightInvCLM hR h; let W₂ := resRightInvCLM hR (resQuadOp la ω p U₁)
  ((2 * ε : ℝ) : ℂ) * PeriodicWiener.coeff (PeriodicWiener.mulWeighted U₁ V₀) k₀ +
    ((ε ^ 2 : ℝ) : ℂ) * PeriodicWiener.coeff (PeriodicWiener.mulWeighted V₀ V₀) k₀ +
    ((2 : ℝ) : ℂ) * PeriodicWiener.coeff (PeriodicWiener.mulWeighted U₁ W₂) k₀ +
    (ε : ℂ) * (-((γ * ω : ℝ) : ℂ) * ((k₀ : ℂ) * Complex.I * c₀) + PeriodicWiener.coeff h k₀)

private theorem jet_eq_re_im_op (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (x y ε : ℝ) :
    bifurcationJet γ la ω p k₀ h ((x, y), ε) =
      ((jetComplexOp γ la ω p h hR x y ε).re, (jetComplexOp γ la ω p h hR x y ε).im) := by
  have hk0 : k₀ ≠ 0 := hR.k₀_ne_zero
  have h0_not : ¬((0 : ℤ) = k₀ ∨ (0 : ℤ) = -k₀) := by omega
  have h2_not : ¬(2 * k₀ = k₀ ∨ 2 * k₀ = -k₀) := by omega
  let c₀ : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  let U₁ := PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero c₀
  let V₀ := resRightInvCLM hR h; let W₂ := resRightInvCLM hR (resQuadOp la ω p U₁)
  have hUV : PeriodicWiener.coeff (PeriodicWiener.mulWeighted U₁ V₀) k₀ =
      c₀ * (muCoeff h 0 : ℂ) + star c₀ * ((((resMultiplier la ω p (2 * k₀))⁻¹ : ℝ) : ℂ) *
        ((muCoeff h (2 * k₀) : ℂ) + (nuCoeff h (2 * k₀) : ℂ) * Complex.I)) := by
    rw [coeff_mulWeighted_pairMode_left, coeff_resRightInvCLM,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc h0_not, resMultiplier_zero,
      coeff_eq_muCoeff_add_nuCoeff_I h 0, nuCoeff_zero, coeff_resRightInvCLM,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc h2_not,
      coeff_eq_muCoeff_add_nuCoeff_I h (2 * k₀), Complex.ofReal_inv]; simp
  have hUW : PeriodicWiener.coeff (PeriodicWiener.mulWeighted U₁ W₂) k₀ =
      star c₀ * ((((resMultiplier la ω p (2 * k₀))⁻¹ : ℝ) : ℂ) *
        (((1 - resMultiplier la ω p (2 * k₀) : ℝ) : ℂ) * c₀ ^ 2)) := by
    rw [coeff_mulWeighted_pairMode_left, coeff_resRightInvCLM,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc h0_not, coeff_resQuadOp, resMultiplier_zero,
      sub_self, Complex.ofReal_zero, zero_mul, mul_zero, mul_zero, zero_add,
      coeff_resRightInvCLM, ite_eq_right_iff.mpr fun hc ↦ absurd hc h2_not, coeff_resQuadOp,
      coeff_mulWeighted_pairMode_self_two_mul, Complex.ofReal_inv]
  have hVV_re := two_div_sq_mul_bifQuadSumRe_eq h hR
  have hVV_im := two_div_sq_mul_bifQuadSumIm_eq h hR
  unfold jetComplexOp
  change bifurcationJet γ la ω p k₀ h ((x, y), ε) =
    ((((2 * ε : ℝ) : ℂ) * PeriodicWiener.coeff (PeriodicWiener.mulWeighted U₁ V₀) k₀ +
      ((ε ^ 2 : ℝ) : ℂ) * PeriodicWiener.coeff (PeriodicWiener.mulWeighted V₀ V₀) k₀ +
      ((2 : ℝ) : ℂ) * PeriodicWiener.coeff (PeriodicWiener.mulWeighted U₁ W₂) k₀ +
      (ε : ℂ) * (-((γ * ω : ℝ) : ℂ) * ((k₀ : ℂ) * Complex.I * c₀) +
        PeriodicWiener.coeff h k₀)).re,
     (((2 * ε : ℝ) : ℂ) * PeriodicWiener.coeff (PeriodicWiener.mulWeighted U₁ V₀) k₀ +
      ((ε ^ 2 : ℝ) : ℂ) * PeriodicWiener.coeff (PeriodicWiener.mulWeighted V₀ V₀) k₀ +
      ((2 : ℝ) : ℂ) * PeriodicWiener.coeff (PeriodicWiener.mulWeighted U₁ W₂) k₀ +
      (ε : ℂ) * (-((γ * ω : ℝ) : ℂ) * ((k₀ : ℂ) * Complex.I * c₀) +
        PeriodicWiener.coeff h k₀)).im)
  rw [hUV, hUW, coeff_eq_muCoeff_add_nuCoeff_I h k₀]; dsimp only [c₀]
  ext
  · rw [bifurcationJet_fst]
    simp only [star_add, star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.conj_I, sq,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
      Complex.intCast_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, add_zero, zero_add,
      sub_zero, mul_one, div_eq_mul_inv]
    rw [← hVV_re]; simp only [div_eq_mul_inv, sq]; ring
  · rw [bifurcationJet_snd]
    simp only [star_add, star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.conj_I, sq,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
      Complex.intCast_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, add_zero, zero_add,
      sub_zero, mul_one, div_eq_mul_inv]
    rw [← hVV_im]; simp only [div_eq_mul_inv, sq]; ring

private theorem norm_bifurcationMap_sub_jet_le (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (p_arg : (ℝ × ℝ) × ℝ) :
    let w := p_arg.1; let ε := p_arg.2
    let U₁ := PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)
    let V₀ := resRightInvCLM hR h; let W₂ := resRightInvCLM hR (resQuadOp la ω p U₁)
    let u₂₀ := (lyapunovSchmidtU2 γ la ω p h hR (w, 0)).1
    let u₂ := (lyapunovSchmidtU2 γ la ω p h hR p_arg).1
    let R₀ := u₂₀ - W₂; let Ru := u₂ - u₂₀ - ε • V₀; let E := u₂₀ + Ru
    let U := lyapunovSchmidtTotal γ la ω p h hR p_arg
    ‖bifurcationMap γ la ω p h hR p_arg - bifurcationJet γ la ω p k₀ h p_arg‖ ≤
      2 * (‖U₁‖ * ‖R₀ + Ru‖) + 2 * |ε| * (‖V₀‖ * ‖E‖) + ‖E‖ * ‖E‖ +
        |γ * ω * (k₀ : ℝ)| * |ε| * (‖U‖ * ‖U‖) := by
  intro w ε U₁ V₀ W₂ u₂₀ u₂ R₀ Ru E U
  have hquad_id : PeriodicWiener.mulWeighted U U - PeriodicWiener.mulWeighted U₁ U₁ -
      (2 * ε) • PeriodicWiener.mulWeighted U₁ V₀ - (ε ^ 2) • PeriodicWiener.mulWeighted V₀ V₀ -
      (2 : ℝ) • PeriodicWiener.mulWeighted U₁ W₂ =
      (2 : ℝ) • PeriodicWiener.mulWeighted U₁ (R₀ + Ru) +
        (2 * ε) • PeriodicWiener.mulWeighted V₀ E + PeriodicWiener.mulWeighted E E := by
    rw [show U = U₁ + ε • V₀ + E from by dsimp only [U, E, Ru]; rw [lyapunovSchmidtTotal_def]; abel,
      show W₂ = E - (R₀ + Ru) from by dsimp only [E, R₀]; abel]
    exact PeriodicWiener.ext_apply fun _ ↦ by simp; ring
  have hres0 : resMultiplier la ω p k₀ = 0 := hR.resMultiplier_eq_zero_iff.mpr (Or.inl rfl)
  have hneg_c : -PeriodicWiener.coeff (resFullOp γ la ω p h U ε) k₀ =
      PeriodicWiener.coeff (PeriodicWiener.mulWeighted U U) k₀ +
        (ε : ℂ) * (-((γ * ω : ℝ) : ℂ) * ((k₀ : ℂ) * Complex.I *
          (((w.1 : ℂ) + (w.2 : ℂ) * Complex.I) +
            PeriodicWiener.coeff (PeriodicWiener.mulWeighted U U) k₀)) +
          PeriodicWiener.coeff h k₀) := by
    rw [resFullOp_def, PeriodicWiener.coeff_sub, PeriodicWiener.coeff_sub, coeff_resLinOp, hres0,
      Complex.ofReal_zero, zero_mul, coeff_resQuadOp, hres0, sub_zero, Complex.ofReal_one,
      one_mul, PeriodicWiener.coeff_smul, coeff_resPerturbOp,
      coeff_lyapunovSchmidtTotal_k₀ γ la ω p h hR w.1 w.2 ε]; ring
  let D : ℂ := -PeriodicWiener.coeff (resFullOp γ la ω p h U ε) k₀ -
    jetComplexOp γ la ω p h hR w.1 w.2 ε
  have hmap : bifurcationMap γ la ω p h hR p_arg - bifurcationJet γ la ω p k₀ h p_arg =
      (D.re, D.im) := by
    rw [bifurcationMap_def]; have hjet := jet_eq_re_im_op γ la ω p h hR w.1 w.2 ε
    change (-(PeriodicWiener.coeff (resFullOp γ la ω p h U ε) k₀).re,
      -(PeriodicWiener.coeff (resFullOp γ la ω p h U ε) k₀).im) -
      bifurcationJet γ la ω p k₀ h ((w.1, w.2), ε) = (D.re, D.im)
    rw [hjet]; ext <;> simp [D]
  have hD_eq : D =
      PeriodicWiener.coeff ((2 : ℝ) • PeriodicWiener.mulWeighted U₁ (R₀ + Ru)) k₀ +
        PeriodicWiener.coeff ((2 * ε) • PeriodicWiener.mulWeighted V₀ E) k₀ +
        PeriodicWiener.coeff (PeriodicWiener.mulWeighted E E) k₀ -
        (ε : ℂ) * ((γ * ω : ℝ) : ℂ) * ((k₀ : ℂ) * Complex.I *
          PeriodicWiener.coeff (PeriodicWiener.mulWeighted U U) k₀) := by
    rw [← PeriodicWiener.coeff_add, ← PeriodicWiener.coeff_add, ← hquad_id]
    dsimp only [D]; unfold jetComplexOp
    change -PeriodicWiener.coeff (resFullOp γ la ω p h U ε) k₀ -
      (((2 * ε : ℝ) : ℂ) * PeriodicWiener.coeff (PeriodicWiener.mulWeighted U₁ V₀) k₀ +
        ((ε ^ 2 : ℝ) : ℂ) * PeriodicWiener.coeff (PeriodicWiener.mulWeighted V₀ V₀) k₀ +
        ((2 : ℝ) : ℂ) * PeriodicWiener.coeff (PeriodicWiener.mulWeighted U₁ W₂) k₀ +
        (ε : ℂ) * (-((γ * ω : ℝ) : ℂ) * ((k₀ : ℂ) * Complex.I *
          ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)) + PeriodicWiener.coeff h k₀)) = _
    rw [hneg_c]; simp only [PeriodicWiener.coeff_sub, PeriodicWiener.coeff_smul]
    rw [coeff_mulWeighted_pairMode_self_k₀, sub_zero]; push_cast; ring
  rw [hmap, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (max_le (Complex.abs_re_le_norm D) (Complex.abs_im_le_norm D)).trans ?_
  rw [hD_eq]
  have ht1 : ‖PeriodicWiener.coeff ((2 : ℝ) • PeriodicWiener.mulWeighted U₁ (R₀ + Ru)) k₀‖ ≤
      2 * (‖U₁‖ * ‖R₀ + Ru‖) := by
    rw [PeriodicWiener.coeff_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_left (norm_coeff_mulWeighted_le _ _ _) zero_le_two
  have ht2 : ‖PeriodicWiener.coeff ((2 * ε) • PeriodicWiener.mulWeighted V₀ E) k₀‖ ≤
      2 * |ε| * (‖V₀‖ * ‖E‖) := by
    rw [PeriodicWiener.coeff_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_left (norm_coeff_mulWeighted_le _ _ _) (by positivity)
  have ht3 := norm_coeff_mulWeighted_le E E k₀
  have ht4 : ‖(ε : ℂ) * ((γ * ω : ℝ) : ℂ) * ((k₀ : ℂ) * Complex.I *
      PeriodicWiener.coeff (PeriodicWiener.mulWeighted U U) k₀)‖ ≤
      |γ * ω * (k₀ : ℝ)| * |ε| * (‖U‖ * ‖U‖) := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_intCast, Complex.norm_I, mul_one,
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
      show ((k₀.natAbs : ℝ)) = |(k₀ : ℝ)| by
        rw [← Int.cast_natCast k₀.natAbs, Int.natCast_natAbs, Int.cast_abs]]
    have hm := mul_le_mul_of_nonneg_left (norm_coeff_mulWeighted_le U U k₀)
      (by positivity : 0 ≤ |ε| * |γ * ω| * |(k₀ : ℝ)|)
    calc |ε| * |γ * ω| * (|(k₀ : ℝ)| * ‖PeriodicWiener.coeff (PeriodicWiener.mulWeighted U U) k₀‖)
        = |ε| * |γ * ω| * |(k₀ : ℝ)| *
            ‖PeriodicWiener.coeff (PeriodicWiener.mulWeighted U U) k₀‖ := by ring
      _ ≤ |ε| * |γ * ω| * |(k₀ : ℝ)| * (‖U‖ * ‖U‖) := hm
      _ = |γ * ω * (k₀ : ℝ)| * |ε| * (‖U‖ * ‖U‖) := by rw [abs_mul (γ * ω) (k₀ : ℝ)]; ring
  linarith [norm_sub_le
    (PeriodicWiener.coeff ((2 : ℝ) • PeriodicWiener.mulWeighted U₁ (R₀ + Ru)) k₀ +
      PeriodicWiener.coeff ((2 * ε) • PeriodicWiener.mulWeighted V₀ E) k₀ +
      PeriodicWiener.coeff (PeriodicWiener.mulWeighted E E) k₀)
    ((ε : ℂ) * ((γ * ω : ℝ) : ℂ) * ((k₀ : ℂ) * Complex.I *
      PeriodicWiener.coeff (PeriodicWiener.mulWeighted U U) k₀)),
    norm_add_le
      (PeriodicWiener.coeff ((2 : ℝ) • PeriodicWiener.mulWeighted U₁ (R₀ + Ru)) k₀ +
        PeriodicWiener.coeff ((2 * ε) • PeriodicWiener.mulWeighted V₀ E) k₀)
      (PeriodicWiener.coeff (PeriodicWiener.mulWeighted E E) k₀),
    norm_add_le
      (PeriodicWiener.coeff ((2 : ℝ) • PeriodicWiener.mulWeighted U₁ (R₀ + Ru)) k₀)
      (PeriodicWiener.coeff ((2 * ε) • PeriodicWiener.mulWeighted V₀ E) k₀)]

private theorem scalar_jet_remainder_bound {K₁ Kᵥ L C₀ C₁ A w ε u₁ r₀ ru e u : ℝ}
    (hK₁ : 0 ≤ K₁) (hKᵥ : 0 ≤ Kᵥ) (hL : 0 ≤ L) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hA : 0 ≤ A)
    (hw : 0 ≤ w) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hu₁_le : u₁ ≤ K₁ * w) (hr₀ : 0 ≤ r₀) (hr₀_le : r₀ ≤ C₀ * w ^ 3)
    (hru : 0 ≤ ru) (hru_le : ru ≤ C₁ * ε * (w + ε))
    (he : 0 ≤ e) (he_le : e ≤ L * w ^ 2 + ru)
    (hu : 0 ≤ u) (hu_le : u ≤ (K₁ + L + Kᵥ + 2 * C₁) * (w + ε)) :
    2 * (u₁ * (r₀ + ru)) + 2 * ε * (Kᵥ * e) + e * e + A * ε * (u * u) ≤
      (2 * K₁ * C₀ + 3 * K₁ * C₁ + 2 * Kᵥ * (L + 2 * C₁) +
          (2 * L ^ 2 + 8 * C₁ ^ 2) + A * (2 * (K₁ + L + Kᵥ + 2 * C₁) ^ 2) + 1) *
        (w ^ 4 + ε * (w ^ 2 + ε ^ 2)) := by
  have hwε : 2 * (w * ε) ≤ w ^ 2 + ε ^ 2 := by nlinarith [sq_nonneg (w - ε)]
  have hsum_sq : (w + ε) ^ 2 ≤ 2 * (w ^ 2 + ε ^ 2) := by nlinarith [sq_nonneg (w - ε)]
  have hru_quad : ru ≤ 2 * C₁ * (w ^ 2 + ε ^ 2) :=
    hru_le.trans (by nlinarith [sq_nonneg (w - ε), hC₁])
  have he_quad : e ≤ (L + 2 * C₁) * (w ^ 2 + ε ^ 2) :=
    he_le.trans ((add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg ε)) hL)
      hru_quad).trans_eq (by ring))
  have hb1 : 2 * (u₁ * (r₀ + ru)) ≤
      2 * K₁ * C₀ * w ^ 4 + 3 * K₁ * C₁ * ε * (w ^ 2 + ε ^ 2) := by
    have hstep := mul_le_mul_of_nonneg_left (mul_le_mul hu₁_le (add_le_add hr₀_le hru_le)
      (add_nonneg hr₀ hru) (mul_nonneg hK₁ hw)) zero_le_two
    have h2 : 2 * (w ^ 2 + w * ε) ≤ 3 * (w ^ 2 + ε ^ 2) := by linarith [sq_nonneg ε, hwε]
    have hm := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hK₁ hC₁) hε)
    calc 2 * (u₁ * (r₀ + ru))
        ≤ 2 * (K₁ * w * (C₀ * w ^ 3 + C₁ * ε * (w + ε))) := hstep
      _ = 2 * K₁ * C₀ * w ^ 4 + K₁ * C₁ * ε * (2 * (w ^ 2 + w * ε)) := by ring
      _ ≤ 2 * K₁ * C₀ * w ^ 4 + K₁ * C₁ * ε * (3 * (w ^ 2 + ε ^ 2)) := by linarith
      _ = 2 * K₁ * C₀ * w ^ 4 + 3 * K₁ * C₁ * ε * (w ^ 2 + ε ^ 2) := by ring
  have hb2 : 2 * ε * (Kᵥ * e) ≤ 2 * Kᵥ * (L + 2 * C₁) * ε * (w ^ 2 + ε ^ 2) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he_quad hKᵥ)
      (mul_nonneg zero_le_two hε)).trans_eq (by ring)
  have hb3 : e * e ≤ 2 * L ^ 2 * w ^ 4 + 8 * C₁ ^ 2 * ε * (w ^ 2 + ε ^ 2) := by
    have hsq : e * e ≤ 2 * (L * w ^ 2) ^ 2 + 2 * ru ^ 2 := by
      have h1 := pow_le_pow_left₀ he he_le 2
      have h2 : (L * w ^ 2 + ru) ^ 2 ≤ 2 * (L * w ^ 2) ^ 2 + 2 * ru ^ 2 := by
        nlinarith [sq_nonneg (L * w ^ 2 - ru)]
      linarith [show e * e = e ^ 2 by ring]
    have hε_sq : ε ^ 2 ≤ ε := by nlinarith [hε, hε1]
    have hru2 : ru ^ 2 ≤ 4 * C₁ ^ 2 * ε * (w ^ 2 + ε ^ 2) := by
      have hp := (pow_le_pow_left₀ hru hru_le 2).trans_eq
        (by ring : (C₁ * ε * (w + ε)) ^ 2 = C₁ ^ 2 * (ε ^ 2 * (w + ε) ^ 2))
      have hpr : ε ^ 2 * (w + ε) ^ 2 ≤ 2 * (ε * (w ^ 2 + ε ^ 2)) := by
        calc ε ^ 2 * (w + ε) ^ 2 ≤ ε * (w + ε) ^ 2 := mul_le_mul_of_nonneg_right hε_sq (sq_nonneg _)
          _ ≤ ε * (2 * (w ^ 2 + ε ^ 2)) := mul_le_mul_of_nonneg_left hsum_sq hε
          _ = 2 * (ε * (w ^ 2 + ε ^ 2)) := by ring
      have hnn : 0 ≤ C₁ ^ 2 * ε * (w ^ 2 + ε ^ 2) := by positivity
      calc ru ^ 2 ≤ C₁ ^ 2 * (2 * (ε * (w ^ 2 + ε ^ 2))) :=
            hp.trans (mul_le_mul_of_nonneg_left hpr (sq_nonneg C₁))
        _ = 2 * C₁ ^ 2 * ε * (w ^ 2 + ε ^ 2) := by ring
        _ ≤ 4 * C₁ ^ 2 * ε * (w ^ 2 + ε ^ 2) := by linarith
    have hlw4 : (L * w ^ 2) ^ 2 = L ^ 2 * w ^ 4 := by ring
    linarith
  have hb4 : A * ε * (u * u) ≤ A * (2 * (K₁ + L + Kᵥ + 2 * C₁) ^ 2) * ε * (w ^ 2 + ε ^ 2) := by
    have huu : u * u ≤ 2 * (K₁ + L + Kᵥ + 2 * C₁) ^ 2 * (w ^ 2 + ε ^ 2) :=
      (mul_le_mul hu_le hu_le hu (mul_nonneg (by linarith) (add_nonneg hw hε))).trans
        ((by ring : (K₁ + L + Kᵥ + 2 * C₁) * (w + ε) * ((K₁ + L + Kᵥ + 2 * C₁) * (w + ε)) =
          (K₁ + L + Kᵥ + 2 * C₁) ^ 2 * (w + ε) ^ 2) ▸
          (mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left huu (mul_nonneg hA hε)).trans_eq (by ring)
  let C := 2 * K₁ * C₀ + 3 * K₁ * C₁ + 2 * Kᵥ * (L + 2 * C₁) +
    (2 * L ^ 2 + 8 * C₁ ^ 2) + A * (2 * (K₁ + L + Kᵥ + 2 * C₁) ^ 2) + 1
  have hC1 : 2 * K₁ * C₀ + 2 * L ^ 2 ≤ C := by
    dsimp only [C]
    linarith [show 0 ≤ 3 * K₁ * C₁ by positivity, show 0 ≤ 2 * Kᵥ * (L + 2 * C₁) by positivity,
      show 0 ≤ 8 * C₁ ^ 2 by positivity,
      show 0 ≤ A * (2 * (K₁ + L + Kᵥ + 2 * C₁) ^ 2) by positivity]
  have hC2 : 3 * K₁ * C₁ + 2 * Kᵥ * (L + 2 * C₁) + 8 * C₁ ^ 2 +
      A * (2 * (K₁ + L + Kᵥ + 2 * C₁) ^ 2) ≤ C := by
    dsimp only [C]; linarith [show 0 ≤ 2 * K₁ * C₀ by positivity, show 0 ≤ 2 * L ^ 2 by positivity]
  have hm1 := mul_le_mul_of_nonneg_right hC1 (by positivity : 0 ≤ w ^ 4)
  have hm2 := mul_le_mul_of_nonneg_right hC2 (by positivity : 0 ≤ ε * (w ^ 2 + ε ^ 2))
  linarith [hb1, hb2, hb3, hb4]

/-- **Sharp Bifurcation Jet Remainder Bound**: locally near `((0, 0), 0)`, the difference between
`bifurcationMap` and `bifurcationJet` is bounded by
`C * (‖w‖ ^ 4 + |ε| * (‖w‖ ^ 2 + |ε| ^ 2))`. -/
theorem exists_bifurcationMap_sub_jet_bound (γ la ω p : ℝ) {k₀ : ℤ}
    (h : PeriodicWiener 0) (hR : IsSimpleResonance la ω p k₀) :
    ∃ C > 0, ∀ᶠ p_arg : (ℝ × ℝ) × ℝ in 𝓝 ((0, 0), 0),
      ‖bifurcationMap γ la ω p h hR p_arg - bifurcationJet γ la ω p k₀ h p_arg‖ ≤
        C * (‖p_arg.1‖ ^ 4 + |p_arg.2| * (‖p_arg.1‖ ^ 2 + |p_arg.2| ^ 2)) := by
  obtain ⟨C₀, hC₀_pos, hev₀⟩ := exists_lyapunovSchmidtU2_eps_zero_bound γ la ω p h hR
  obtain ⟨C₁, hC₁_pos, hev₁⟩ := exists_lyapunovSchmidtU2_sub_eps_zero_bound γ la ω p h hR
  obtain ⟨L, r, hL_pos, hr_pos, hu₀_bound, _⟩ := exists_u2_mvt_bounds γ la ω p h hR
  have hev₀' := (continuous_fst.tendsto ((0, 0), (0 : ℝ))).eventually hev₀
  let K₁ : ℝ := ‖pairModeRealCLM 2 k₀ hR.k₀_ne_zero‖
  let Kᵥ : ℝ := ‖resRightInvCLM hR h‖
  let C : ℝ := 2 * K₁ * C₀ + 3 * K₁ * C₁ + 2 * Kᵥ * (L + 2 * C₁) +
    (2 * L ^ 2 + 8 * C₁ ^ 2) + |γ * ω * (k₀ : ℝ)| * (2 * (K₁ + L + Kᵥ + 2 * C₁) ^ 2) + 1
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [hev₀', hev₁, Metric.ball_mem_nhds (0 : (ℝ × ℝ) × ℝ) (lt_min hr_pos zero_lt_one)]
    with p_arg hR₀_le hRu_le hball
  let w := p_arg.1; let ε := p_arg.2
  have hp_lt : ‖p_arg‖ < min r 1 := by simpa [Metric.mem_ball, dist_zero_right] using hball
  have hwr : ‖w‖ < r := (norm_fst_le p_arg).trans_lt (hp_lt.trans_le (min_le_left _ _))
  have hw1 : ‖w‖ ≤ 1 := (norm_fst_le p_arg).trans (hp_lt.trans_le (min_le_right _ _)).le
  have hε1 : |ε| ≤ 1 := by
    have := (norm_snd_le p_arg).trans (hp_lt.trans_le (min_le_right _ _)).le
    rwa [Real.norm_eq_abs] at this
  let U₁ := PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)
  let V₀ := resRightInvCLM hR h; let W₂ := resRightInvCLM hR (resQuadOp la ω p U₁)
  let u₂₀ := (lyapunovSchmidtU2 γ la ω p h hR (w, 0)).1
  let u₂ := (lyapunovSchmidtU2 γ la ω p h hR p_arg).1
  let R₀ := u₂₀ - W₂; let Ru := u₂ - u₂₀ - ε • V₀; let E := u₂₀ + Ru
  let U := lyapunovSchmidtTotal γ la ω p h hR p_arg
  have hU₁_le : ‖U₁‖ ≤ K₁ * ‖w‖ := by
    rw [show U₁ = pairModeRealCLM 2 k₀ hR.k₀_ne_zero w from
      (pairModeRealCLM_apply 2 k₀ hR.k₀_ne_zero w).symm]
    exact (pairModeRealCLM 2 k₀ hR.k₀_ne_zero).le_opNorm w
  have hu₂₀_le : ‖u₂₀‖ ≤ L * ‖w‖ ^ 2 := hu₀_bound w hwr
  have hu₂₀_lin : ‖u₂₀‖ ≤ L * ‖w‖ :=
    hu₂₀_le.trans ((by ring : L * ‖w‖ ^ 2 = L * ‖w‖ * ‖w‖) ▸
      (mul_le_mul_of_nonneg_left hw1 (by positivity)).trans_eq (mul_one _))
  have hRu_lin : ‖Ru‖ ≤ 2 * C₁ * (‖w‖ + |ε|) := by
    have hprod : C₁ * |ε| * (‖w‖ + |ε|) ≤ C₁ * 1 * (‖w‖ + |ε|) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε1 hC₁_pos.le)
        (add_nonneg (norm_nonneg w) (abs_nonneg ε))
    exact hRu_le.trans (hprod.trans (by nlinarith [norm_nonneg w, abs_nonneg ε]))
  have hU_le : ‖U‖ ≤ (K₁ + L + Kᵥ + 2 * C₁) * (‖w‖ + |ε|) := by
    have hU_eq : U = U₁ + ε • V₀ + E := by
      dsimp only [U, E, Ru]; rw [lyapunovSchmidtTotal_def]; abel
    rw [hU_eq]
    have htri : ‖U₁ + ε • V₀ + E‖ ≤ ‖U₁‖ + |ε| * Kᵥ + ‖u₂₀‖ + ‖Ru‖ := by
      have hsm : ‖ε • V₀‖ = |ε| * Kᵥ := by rw [norm_smul, Real.norm_eq_abs]
      linarith [norm_add_le (U₁ + ε • V₀) E, norm_add_le U₁ (ε • V₀), norm_add_le u₂₀ Ru]
    refine htri.trans ?_
    nlinarith [hU₁_le, hu₂₀_lin, hRu_lin, norm_nonneg w, abs_nonneg ε,
      norm_nonneg (pairModeRealCLM 2 k₀ hR.k₀_ne_zero), norm_nonneg V₀]
  have hbd := scalar_jet_remainder_bound (A := |γ * ω * (k₀ : ℝ)|) (norm_nonneg _)
    (norm_nonneg V₀) hL_pos.le hC₀_pos.le hC₁_pos.le (abs_nonneg _) (norm_nonneg w)
    (abs_nonneg ε) hε1 hU₁_le (norm_nonneg R₀) hR₀_le (norm_nonneg Ru) hRu_le (norm_nonneg E)
    ((norm_add_le u₂₀ Ru).trans (add_le_add hu₂₀_le le_rfl)) (norm_nonneg U) hU_le
  have hnorm : 2 * (‖U₁‖ * ‖R₀ + Ru‖) + 2 * |ε| * (‖V₀‖ * ‖E‖) + ‖E‖ * ‖E‖ +
      |γ * ω * (k₀ : ℝ)| * |ε| * (‖U‖ * ‖U‖) ≤
      2 * (‖U₁‖ * (‖R₀‖ + ‖Ru‖)) + 2 * |ε| * (Kᵥ * ‖E‖) + ‖E‖ * ‖E‖ +
        |γ * ω * (k₀ : ℝ)| * |ε| * (‖U‖ * ‖U‖) := by
    have h1 := mul_le_mul_of_nonneg_left (norm_add_le R₀ Ru) (norm_nonneg U₁)
    linarith [mul_le_mul_of_nonneg_left h1 zero_le_two]
  exact ((norm_bifurcationMap_sub_jet_le γ la ω p h hR p_arg).trans hnorm).trans hbd

end LyapunovSchmidtReduction

end Papers.arxiv_2401_14108
