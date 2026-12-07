module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v2,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import Papers.arxiv_2408_15015.NAMScheme
public import Papers.arxiv_2408_15015.RAMConvergence

import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# OAM/RAM Implicit Jacobians and Spectral Bounds for $M^*$

Implicit differentiation of OAM (`\label{th: base_alg_Jacobian}`, `main.tex` lines 570–589,
1188–1226), Fréchet derivative of the lagged RAM map, and spectral $[0, 1]$ / $(0, 1]$ bounds for
$M^*$ (`\label{lemma: lowerboundEigM}`, `\label{lemma: upperboundEigM}`, lines 591–607,
1228–1259).

## Formalization notes
* On `main.tex` line 1236, the paper writes $Q^{1/2} M^* Q^{-1/2} = (Q^{1/2}\Phi)(Q^{1/2}\Phi)^T$;
  since $M = Q K$, the symmetric similarity is
  $Q^{-1/2} M^* Q^{1/2} = (Q^{1/2}\Phi)(Q^{1/2}\Phi)^T$
  (`similarity_namMMatrix_eq_mul_transpose`).
-/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ContDiff ENNReal Matrix NNReal Topology

/-! ### 1. OAM Implicit Jacobian, Fixed-Point Algebra, and Implicit Function -/

section OAMJacobianDefs
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Implicit OAM Jacobian $J^* = (I + (I - M[h, h]) \Gamma[h, h])^{-1} (I - M[h, h])$. -/
def oamImplicitJacobian (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h : X → ℝ) : Matrix X X ℝ :=
  (1 + (1 - namMMatrix d f p_X s_D s_P h h) * namGammaMatrix f p_X s_P h h)⁻¹ *
    (1 - namMMatrix d f p_X s_D s_P h h)
/-- Definitional unfolding of `oamImplicitJacobian`. -/
theorem oamImplicitJacobian_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h : X → ℝ) : oamImplicitJacobian d f p_X s_D s_P h =
      (1 + (1 - namMMatrix d f p_X s_D s_P h h) * namGammaMatrix f p_X s_P h h)⁻¹ *
        (1 - namMMatrix d f p_X s_D s_P h h) := by rfl
/-- Entrywise evaluation of `oamImplicitJacobian`. -/
@[simp, grind =]
theorem oamImplicitJacobian_apply (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h : X → ℝ) (i j : X) : oamImplicitJacobian d f p_X s_D s_P h i j =
      ((1 + (1 - namMMatrix d f p_X s_D s_P h h) * namGammaMatrix f p_X s_P h h)⁻¹ *
        (1 - namMMatrix d f p_X s_D s_P h h)) i j := by rfl
end OAMJacobianDefs

section RAMTiltedVecDefs
variable {X : Type*} [Fintype X]

/-- Lagged RAM marginal update map $u \mapsto (u(i) \, c[u, u](i))_i$. -/
def ramTiltedVec (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : X → ℝ) (i : X) : ℝ := u i * rdpfCoeffC d f p_X s_D s_P u u i
/-- Definitional unfolding of `ramTiltedVec`. -/
theorem ramTiltedVec_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ) (u : X → ℝ) :
    ramTiltedVec d f p_X s_D s_P u = fun i ↦ u i * rdpfCoeffC d f p_X s_D s_P u u i := by rfl
/-- Coordinatewise evaluation of `ramTiltedVec`. -/
@[simp, grind =]
theorem ramTiltedVec_apply (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : X → ℝ) (i : X) :
    ramTiltedVec d f p_X s_D s_P u i = u i * rdpfCoeffC d f p_X s_D s_P u u i := by rfl
/-- Algebraic relation `ramTiltedVec ... u = u - namRootMap ... u u`. -/
theorem ramTiltedVec_eq_sub_namRootMap (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (u : X → ℝ) :
    ramTiltedVec d f p_X s_D s_P u = u - namRootMap d f p_X s_D s_P u u := by
  ext i; simp only [ramTiltedVec_apply, Pi.sub_apply, namRootMap_def]; ring
/-- Lagged tilted marginal coordinates coincide with `ramTiltedVec`. -/
theorem rdpfTiltedMarginal_self_toReal_eq_ramTiltedVec (d : X → X → ℝ) (f : ℝ → ℝ)
    (p_X : PMF X) (s_D s_P : ℝ) (h : PMF X) (i : X) :
    (rdpfTiltedMarginal d f p_X s_D s_P h (fun y ↦ (h y).toReal) i).toReal =
      ramTiltedVec d f p_X s_D s_P (fun y ↦ (h y).toReal) i := by
  rw [rdpfTiltedMarginal_toReal_eq_mul_rdpfCoeffC, ramTiltedVec_apply]
end RAMTiltedVecDefs

section FixedPointAlgebra
variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [DecidableEq X] in
/-- At any full-support fixed point $h^* = q_Y[h^*]$, $c[h^*, h^*](i) = 1$. -/
theorem rdpfCoeffC_fixedPoint_eq_one {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ)
    (s_D : ℝ) {s_P : ℝ} (hsP : 0 ≤ s_P) {p_X hstar : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hhstar : ∀ y, hstar y ≠ 0) (hfp : hstar = oamNextMarginal d f p_X s_D s_P hstar) (i : X) :
    rdpfCoeffC d f p_X s_D s_P (fun y ↦ (hstar y).toReal) (fun y ↦ (hstar y).toReal) i = 1 := by
  have hspec := (oamNextMarginal_spec hf_cvx hf1 hdiff d (s_D := s_D) hsP hp hhstar).1
  rw [← hfp] at hspec
  have htr := congrArg (fun q : PMF X ↦ (q i).toReal) hspec
  rw [rdpfTiltedMarginal_toReal_eq_mul_rdpfCoeffC] at htr
  exact mul_left_cancel₀ (ENNReal.toReal_pos (hhstar i) (hstar.apply_ne_top i)).ne' (by linarith)

/-- At a full-support fixed point $h^*$, $C[h^*, h^*] = I$. -/
theorem namCMatrix_fixedPoint_eq_one {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ)
    (s_D : ℝ) {s_P : ℝ} (hsP : 0 ≤ s_P) {p_X hstar : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hhstar : ∀ y, hstar y ≠ 0) (hfp : hstar = oamNextMarginal d f p_X s_D s_P hstar) :
    namCMatrix d f p_X s_D s_P (fun y ↦ (hstar y).toReal) (fun y ↦ (hstar y).toReal) = 1 := by
  ext i j; rw [namCMatrix_apply, Matrix.one_apply]; split_ifs
  · exact rdpfCoeffC_fixedPoint_eq_one hf_cvx hf1 hdiff d s_D hsP hp hhstar hfp i
  · rfl

/-- Invertibility of `1 + (1 - M*) * Γ*` at a full-support fixed point $h^*$. -/
theorem isUnit_one_add_one_sub_namMMatrix_mul_gamma {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ}
    (hsP : 0 ≤ s_P) {p_X hstar : PMF X} (hp : ∀ x, p_X x ≠ 0) (hhstar : ∀ y, hstar y ≠ 0)
    (hfp : hstar = oamNextMarginal d f p_X s_D s_P hstar) :
    let hr : X → ℝ := fun y ↦ (hstar y).toReal
    IsUnit (1 + (1 - namMMatrix d f p_X s_D s_P hr hr) * namGammaMatrix f p_X s_P hr hr) := by
  intro hr
  have hC1 := namCMatrix_fixedPoint_eq_one hf_cvx hf1 (hf_c2.differentiableOn (by norm_num))
    d s_D hsP hp hhstar hfp
  obtain ⟨i₀⟩ := p_X.support_nonempty
  have hr_pos : ∀ i, 0 < hr i := fun i ↦ ENNReal.toReal_pos (hhstar i) (hstar.apply_ne_top i)
  have hu := isUnit_namJacobianMatrix hf_cvx hf_c2 d hp s_D hsP
    (fun i ↦ (hr_pos i).le) ⟨i₀, hr_pos i₀⟩ hr_pos
  rwa [namJacobianMatrix_def, hC1] at hu

/-- Fixed-point Jacobian identity $J^* = (I - M^*)(I - \Gamma^* J^*)$
(`\label{eq: JacobianEq1}`). -/
theorem oamImplicitJacobian_eq_mul {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ)
    {s_P : ℝ} (hsP : 0 ≤ s_P) {p_X hstar : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hhstar : ∀ y, hstar y ≠ 0) (hfp : hstar = oamNextMarginal d f p_X s_D s_P hstar) :
    let hr : X → ℝ := fun y ↦ (hstar y).toReal
    let M := namMMatrix d f p_X s_D s_P hr hr
    let G := namGammaMatrix f p_X s_P hr hr
    let J := oamImplicitJacobian d f p_X s_D s_P hr
    J = (1 - M) * (1 - G * J) := by
  intro hr M G J
  have hu := isUnit_one_add_one_sub_namMMatrix_mul_gamma hf_cvx hf1 hf_c2 d s_D hsP hp hhstar hfp
  have hmul : (1 + (1 - M) * G) * J = 1 - M := by
    dsimp only [J]; rw [oamImplicitJacobian_def, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mul]
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc] at hmul
  rw [Matrix.mul_sub, Matrix.mul_one]; exact eq_sub_of_add_eq hmul

end FixedPointAlgebra

section SmoothnessAndImplicit
variable {X : Type*}

private lemma S_pos_isOpen [Finite X] : IsOpen {v : X → ℝ | ∀ i, 0 < v i} := by
  rw [show {v : X → ℝ | ∀ i, 0 < v i} = ⋂ i : X, (fun v : X → ℝ ↦ v i) ⁻¹' Set.Ioi 0 by
    ext v; simp]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)

variable [Fintype X]

/-- Joint `ContDiffOn ℝ (k : ℕ∞ω)` regularity of `(h, u) ↦ namRootMap ... h u` on
$(0, \infty)^X \times (0, \infty)^X$ when $f \in C^{k+1}(0, \infty)$ and $p_X > 0$. -/
theorem contDiffOn_namRootMap_prod (k : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) f (Set.Ioi 0)) (d : X → X → ℝ) {p_X : PMF X}
    (hp : ∀ x, p_X x ≠ 0) (s_D s_P : ℝ) :
    let S : Set (X → ℝ) := {v : X → ℝ | ∀ i, 0 < v i}
    ContDiffOn ℝ (k : ℕ∞ω)
      (fun p : (X → ℝ) × (X → ℝ) ↦ namRootMap d f p_X s_D s_P p.1 p.2) (S ×ˢ S) := by
  intro S
  have hf_k : ContDiffOn ℝ (k : ℕ∞ω) f (Set.Ioi 0) := hf.of_le (by exact_mod_cast Nat.le_succ k)
  have hdf_k : ContDiffOn ℝ (k : ℕ∞ω) (deriv f) (Set.Ioi 0) :=
    hf.deriv_of_isOpen isOpen_Ioi (by norm_cast)
  have hfst (j : X) : ContDiffOn ℝ (k : ℕ∞ω) (fun p : (X → ℝ) × (X → ℝ) ↦ p.1 j) (S ×ˢ S) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (X → ℝ) (X → ℝ))).contDiff.contDiffOn
  have hsnd (j : X) : ContDiffOn ℝ (k : ℕ∞ω) (fun p : (X → ℝ) × (X → ℝ) ↦ p.2 j) (S ×ˢ S) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (X → ℝ) (X → ℝ))).contDiff.contDiffOn
  have hdiv (j : X) : ContDiffOn ℝ (k : ℕ∞ω)
      (fun p : (X → ℝ) × (X → ℝ) ↦ (p_X j).toReal / p.2 j) (S ×ˢ S) :=
    contDiffOn_const.div (hsnd j) fun _ hm ↦ (hm.2 j).ne'
  have hmap (j : X) : Set.MapsTo
      (fun p : (X → ℝ) × (X → ℝ) ↦ (p_X j).toReal / p.2 j) (S ×ˢ S) (Set.Ioi 0) :=
    fun _ hm ↦ div_pos (ENNReal.toReal_pos (hp j) (p_X.apply_ne_top j)) (hm.2 j)
  have hA (x j : X) : ContDiffOn ℝ (k : ℕ∞ω)
      (fun p : (X → ℝ) × (X → ℝ) ↦ rdpfTiltA d f p_X s_D s_P p.2 x j) (S ×ˢ S) := by
    simp_rw [rdpfTiltA_def, fDivDualTilt_def]
    exact (contDiffOn_const.sub (contDiffOn_const.mul
      ((hf_k.comp (hdiv j) (hmap j)).sub ((hdiv j).mul (hdf_k.comp (hdiv j) (hmap j)))))).exp
  have hc (i : X) : ContDiffOn ℝ (k : ℕ∞ω)
      (fun p : (X → ℝ) × (X → ℝ) ↦ rdpfCoeffC d f p_X s_D s_P p.1 p.2 i) (S ×ˢ S) := by
    simp_rw [rdpfCoeffC_def]; obtain ⟨x₀⟩ := p_X.support_nonempty
    exact ContDiffOn.sum fun x _ ↦ (contDiffOn_const.mul (hA x i)).div
      (ContDiffOn.sum fun j _ ↦ (hfst j).mul (hA x j)) fun _ hm ↦
        (sum_mul_rdpfTiltA_pos_local (fun j ↦ (hm.1 j).le) ⟨x₀, hm.1 x₀⟩
          d f p_X s_D s_P _ x).ne'
  exact contDiffOn_pi.mpr fun i ↦ by
    simp_rw [namRootMap_def]; exact (hsnd i).sub ((hfst i).mul (hc i))

/-- Left partial Fréchet derivative of `h' ↦ namRootMap d f p_X s_D s_P h' u` at `h > 0`
equals `Matrix.toLin' (-(namCMatrix ... h u - namMMatrix ... h u))`. -/
theorem hasFDerivAt_namRootMap_left [DecidableEq X] (d : X → X → ℝ) (f : ℝ → ℝ)
    (p_X : PMF X) (s_D s_P : ℝ) {h : X → ℝ} (hh : ∀ i, 0 < h i) (u : X → ℝ) :
    HasFDerivAt (fun h' : X → ℝ ↦ namRootMap d f p_X s_D s_P h' u)
      (Matrix.toLin' (-(namCMatrix d f p_X s_D s_P h u -
        namMMatrix d f p_X s_D s_P h u))).toContinuousLinearMap h := by
  let proj : X → (X → ℝ) →L[ℝ] ℝ := fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k
  let A (x y : X) : ℝ := rdpfTiltA d f p_X s_D s_P u x y
  let Z (x : X) (h' : X → ℝ) : ℝ := ∑ k : X, h' k * A x k
  obtain ⟨i₀⟩ := p_X.support_nonempty
  have hZ_pos (x : X) : 0 < Z x h :=
    sum_mul_rdpfTiltA_pos_local (fun i ↦ (hh i).le) ⟨i₀, hh i₀⟩ d f p_X s_D s_P u x
  have hZ_deriv (x : X) : HasFDerivAt (Z x) (∑ k : X, (A x k) • proj k) h :=
    (HasFDerivAt.fun_sum fun k _ ↦ ((proj k).hasFDerivAt.mul_const (A x k))).congr_fderiv
      (by ext w; simp [proj])
  have hcoord (i : X) : HasFDerivAt (fun h' : X → ℝ ↦ namRootMap d f p_X s_D s_P h' u i)
      (∑ j : X, (-(namCMatrix d f p_X s_D s_P h u -
        namMMatrix d f p_X s_D s_P h u) i j) • proj j) h := by
    have hterm (x : X) : HasFDerivAt (fun h' : X → ℝ ↦ (p_X x).toReal * A x i / Z x h')
        (((p_X x).toReal * A x i) • ((ContinuousLinearMap.toSpanSingleton ℝ
          (-(Z x h ^ 2)⁻¹)).comp (∑ j : X, A x j • proj j))) h :=
      (((hasFDerivAt_inv (hZ_pos x).ne').comp h (hZ_deriv x)).const_mul
        ((p_X x).toReal * A x i)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv])
    have hc_deriv : HasFDerivAt (fun h' : X → ℝ ↦ rdpfCoeffC d f p_X s_D s_P h' u i)
        (∑ x : X, ((p_X x).toReal * A x i) • ((ContinuousLinearMap.toSpanSingleton ℝ
          (-(Z x h ^ 2)⁻¹)).comp (∑ j : X, A x j • proj j))) h :=
      (HasFDerivAt.fun_sum fun x _ ↦ hterm x).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [rdpfCoeffC_def, A, Z])
    have hsub : HasFDerivAt (fun h' : X → ℝ ↦ namRootMap d f p_X s_D s_P h' u i) _ h :=
      ((hasFDerivAt_const (u i) h).sub ((proj i).hasFDerivAt.mul hc_deriv)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [namRootMap_def, proj])
    refine hsub.congr_fderiv ?_; ext w
    simp only [zero_sub, neg_add_rev, add_apply, neg_apply, smul_apply,
      FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, proj, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    have hM : h i * ∑ x : X, (p_X x).toReal * A x i * ((∑ j : X, A x j * w j) * -(Z x h ^ 2)⁻¹) =
        -(∑ j : X, namMMatrix d f p_X s_D s_P h u i j * w j) := by
      have hrw (x : X) : (p_X x).toReal * A x i * ((∑ j : X, A x j * w j) * -(Z x h ^ 2)⁻¹) =
          -∑ j : X, ((p_X x).toReal * (A x i * A x j) / Z x h ^ 2) * w j := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hrw, Finset.sum_neg_distrib, mul_neg]
      rw [Finset.sum_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [namMMatrix_apply, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by dsimp [A, Z]; ring
    have hrhs : (∑ j : X, -(namCMatrix d f p_X s_D s_P h u -
        namMMatrix d f p_X s_D s_P h u) i j * w j) =
        -(rdpfCoeffC d f p_X s_D s_P h u i * w i -
          ∑ j : X, namMMatrix d f p_X s_D s_P h u i j * w j) := by
      calc ∑ j : X, -(namCMatrix d f p_X s_D s_P h u -
            namMMatrix d f p_X s_D s_P h u) i j * w j
        _ = ∑ j : X, (namMMatrix d f p_X s_D s_P h u i j * w j -
              namCMatrix d f p_X s_D s_P h u i j * w j) :=
            Finset.sum_congr rfl fun j _ ↦ by
              change -(namCMatrix d f p_X s_D s_P h u i j -
                namMMatrix d f p_X s_D s_P h u i j) * w j = _
              ring
        _ = ∑ j : X, namMMatrix d f p_X s_D s_P h u i j * w j -
              ∑ j : X, namCMatrix d f p_X s_D s_P h u i j * w j := by
            rw [Finset.sum_sub_distrib]
        _ = -(rdpfCoeffC d f p_X s_D s_P h u i * w i -
              ∑ j : X, namMMatrix d f p_X s_D s_P h u i j * w j) := by
            rw [show ∑ j : X, namCMatrix d f p_X s_D s_P h u i j * w j =
                rdpfCoeffC d f p_X s_D s_P h u i * w i from by
              simp only [namCMatrix_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
                Finset.mem_univ, ↓reduceIte]]
            ring
    rw [hM, hrhs]; ring
  refine (hasFDerivAt_pi.mpr hcoord).congr_fderiv ?_; ext w i
  simp only [ContinuousLinearMap.pi_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    smul_eq_mul, proj, ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.neg_apply]

/-- Joint `HasStrictFDerivAt` of `(h, u) ↦ namRootMap ... h u` at `(h, u) ∈ (0, ∞)^X × (0, ∞)^X`
with explicit left and right partial derivatives. -/
theorem hasStrictFDerivAt_namRootMap_prod [DecidableEq X] {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ) {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (s_D s_P : ℝ) {h u : X → ℝ} (hh : ∀ i, 0 < h i) (hu : ∀ i, 0 < u i) :
    let F : (X → ℝ) × (X → ℝ) → (X → ℝ) := fun p ↦ namRootMap d f p_X s_D s_P p.1 p.2
    let L : (X → ℝ) × (X → ℝ) →L[ℝ] (X → ℝ) := fderiv ℝ F (h, u)
    HasStrictFDerivAt F L (h, u) ∧
      L ∘L ContinuousLinearMap.inl ℝ (X → ℝ) (X → ℝ) =
        (Matrix.toLin' (-(namCMatrix d f p_X s_D s_P h u -
          namMMatrix d f p_X s_D s_P h u))).toContinuousLinearMap ∧
      L ∘L ContinuousLinearMap.inr ℝ (X → ℝ) (X → ℝ) =
        (Matrix.toLin' (namJacobianMatrix d f p_X s_D s_P h u)).toContinuousLinearMap := by
  intro F L
  have hF_c1 : ContDiffOn ℝ 1 F ({v : X → ℝ | ∀ i, 0 < v i} ×ˢ {v : X → ℝ | ∀ i, 0 < v i}) := by
    simpa only [Nat.cast_one, Nat.reduceAdd, Nat.cast_ofNat] using
      contDiffOn_namRootMap_prod 1 hf d hp s_D s_P
  have hstrict : HasStrictFDerivAt F L (h, u) :=
    (hF_c1.contDiffAt ((S_pos_isOpen.prod S_pos_isOpen).mem_nhds
      ⟨hh, hu⟩)).hasStrictFDerivAt_fderiv (by norm_num)
  have hinl : HasFDerivAt (fun h' ↦ (h', u)) (ContinuousLinearMap.inl ℝ (X → ℝ) (X → ℝ)) h :=
    (hasFDerivAt_id h).prodMk (hasFDerivAt_const u h)
  have hinr : HasFDerivAt (fun u' ↦ (h, u')) (ContinuousLinearMap.inr ℝ (X → ℝ) (X → ℝ)) u :=
    (hasFDerivAt_const h u).prodMk (hasFDerivAt_id u)
  have hleft : HasFDerivAt (F ∘ fun h' : X → ℝ ↦ (h', u)) _ h :=
    hstrict.hasFDerivAt.comp h hinl
  have hright : HasFDerivAt (F ∘ fun u' : X → ℝ ↦ (h, u')) _ u :=
    hstrict.hasFDerivAt.comp u hinr
  obtain ⟨i₀⟩ := p_X.support_nonempty
  exact ⟨hstrict,
    (hleft.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).unique
      (hasFDerivAt_namRootMap_left d f p_X s_D s_P hh u),
    (hright.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).unique
      (hasFDerivAt_namRootMap hf d hp s_D s_P (fun i ↦ (hh i).le) ⟨i₀, hh i₀⟩ hu)⟩

private noncomputable def matrixCLE [DecidableEq X] (J : Matrix X X ℝ) (hJ : IsUnit J) :
    (X → ℝ) ≃L[ℝ] (X → ℝ) :=
  have hu : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ
  { (Matrix.toLin' J).toContinuousLinearMap with
    invFun := Matrix.toLin' J⁻¹
    left_inv := fun v ↦ by
      change J⁻¹ *ᵥ (J *ᵥ v) = v; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu]
      simp
    right_inv := fun v ↦ by
      change J *ᵥ (J⁻¹ *ᵥ v) = v; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu]
      simp
    continuous_toFun := (Matrix.toLin' J).toContinuousLinearMap.continuous
    continuous_invFun := (Matrix.toLin' J⁻¹).toContinuousLinearMap.continuous }

/-- Existence of a $C^k$ local implicit function `S` around a full-support fixed point `h*`
for $f \in C^{k+1}(0, \infty)$ ($1 \le k$), agreeing with `oamNextMarginal` near `h*`. -/
theorem exists_oamImplicitFun_contDiff_near_fixedPoint [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hf_ck : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ)
    {s_P : ℝ} (hsP : 0 ≤ s_P) {p_X hstar : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hhstar : ∀ y, hstar y ≠ 0) (hfp : hstar = oamNextMarginal d f p_X s_D s_P hstar) :
    let hr : X → ℝ := fun y ↦ (hstar y).toReal
    let J := oamImplicitJacobian d f p_X s_D s_P hr
    ∃ S : (X → ℝ) → (X → ℝ),
      ContDiffAt ℝ (k : ℕ∞ω) S hr ∧
      HasStrictFDerivAt S (Matrix.toLin' J).toContinuousLinearMap hr ∧ S hr = hr ∧
      ∃ δ > 0, ∀ h : PMF X, (fun i ↦ (h i).toReal) ∈ Metric.ball hr δ →
        (∀ i, h i ≠ 0) ∧
        (fun i ↦ (oamNextMarginal d f p_X s_D s_P h i).toReal) = S (fun i ↦ (h i).toReal) := by
  intro hr J
  have hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0) := hf_ck.of_le (by exact_mod_cast Nat.succ_le_succ hk)
  have hdiff := hf_c2.differentiableOn (by norm_num)
  have hr_pos : ∀ i, 0 < hr i := fun i ↦ ENNReal.toReal_pos (hhstar i) (hstar.apply_ne_top i)
  let F : (X → ℝ) × (X → ℝ) → (X → ℝ) := fun p ↦ namRootMap d f p_X s_D s_P p.1 p.2
  have hF_at : ContDiffAt ℝ (k : ℕ∞ω) F (hr, hr) :=
    (contDiffOn_namRootMap_prod k hf_ck d hp s_D s_P).contDiffAt
      ((S_pos_isOpen.prod S_pos_isOpen).mem_nhds ⟨hr_pos, hr_pos⟩)
  obtain ⟨_, hL_left, hL_right⟩ :=
    hasStrictFDerivAt_namRootMap_prod hf_c2 d hp s_D s_P hr_pos hr_pos
  have huJ := isUnit_one_add_one_sub_namMMatrix_mul_gamma hf_cvx hf1 hf_c2 d s_D hsP hp hhstar hfp
  have hC1 := namCMatrix_fixedPoint_eq_one hf_cvx hf1 hdiff d s_D hsP hp hhstar hfp
  let J2 := 1 + (1 - namMMatrix d f p_X s_D s_P hr hr) * namGammaMatrix f p_X s_P hr hr
  let E2 := matrixCLE J2 huJ
  have hright_eq : fderiv ℝ F (hr, hr) ∘L ContinuousLinearMap.inr ℝ (X → ℝ) (X → ℝ) =
      (E2 : (X → ℝ) →L[ℝ] (X → ℝ)) := by rw [hL_right, namJacobianMatrix_def, hC1]; rfl
  have hinv_right :
      (fderiv ℝ F (hr, hr) ∘L ContinuousLinearMap.inr ℝ (X → ℝ) (X → ℝ)).IsInvertible :=
    ⟨E2, hright_eq.symm⟩
  have hpk : (k : ℕ∞ω) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S := hF_at.implicitFunction hpk hinv_right
  have hS_self : S hr = hr := hF_at.implicitFunction_apply_self hpk hinv_right
  have hS_fderiv : HasStrictFDerivAt S (Matrix.toLin' J).toContinuousLinearMap hr := by
    refine (hF_at.hasStrictFDerivAt_implicitFunction hpk hinv_right).congr_fderiv ?_
    rw [show (fderiv ℝ F (hr, hr) ∘L ContinuousLinearMap.inr ℝ (X → ℝ) (X → ℝ)).inverse =
        (E2.symm : (X → ℝ) →L[ℝ] (X → ℝ)) from by
      rw [hright_eq, ContinuousLinearMap.inverse_equiv], hL_left, hC1]
    ext v i
    simp only [ContinuousLinearMap.comp_apply, neg_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply]
    change -(J2⁻¹ *ᵥ ((-(1 - namMMatrix d f p_X s_D s_P hr hr)) *ᵥ v)) i = (J *ᵥ v) i
    simp only [Matrix.neg_mulVec, Matrix.mulVec_neg, Pi.neg_apply, neg_neg, Matrix.mulVec_mulVec]
    rfl
  have hF_self : F (hr, hr) = 0 := by
    simpa [F, hr, ← hfp] using
      (namRootMap_oamNextMarginal hf_cvx hf1 hdiff d (s_D := s_D) hsP hp hhstar).1
  have hev_F : ∀ᶠ v in 𝓝 hr, F (v, S v) = 0 := by
    simpa [hF_self] using hF_at.eventually_apply_implicitFunction hpk hinv_right
  have hev_pos : ∀ᶠ v in 𝓝 hr, ∀ i, 0 < v i := S_pos_isOpen.mem_nhds hr_pos
  have hev_Spos : ∀ᶠ v in 𝓝 hr, ∀ i, 0 < S v i :=
    hS_fderiv.continuousAt.tendsto.eventually (S_pos_isOpen.mem_nhds (by rwa [hS_self]))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hev_F.and (hev_pos.and hev_Spos))
  refine ⟨S, hF_at.contDiffAt_implicitFunction hpk hinv_right, hS_fderiv, hS_self, δ, hδ,
    fun h hh_ball ↦ ?_⟩
  obtain ⟨hFh, hh_pos, hSh_pos⟩ := hball _ hh_ball
  have hh_ne : ∀ i, h i ≠ 0 := fun i hi0 ↦ by have hpos := hh_pos i; simp [hi0] at hpos
  have hsum_one : ∑ i : X, S (fun j ↦ (h j).toReal) i = 1 := by
    have hzero (i : X) : S (fun j ↦ (h j).toReal) i = (h i).toReal *
        rdpfCoeffC d f p_X s_D s_P (fun j ↦ (h j).toReal) (S (fun j ↦ (h j).toReal)) i :=
      sub_eq_zero.mp (by simpa [F, namRootMap_def] using congrFun hFh i)
    simp_rw [hzero]; obtain ⟨i₀⟩ := p_X.support_nonempty
    exact sum_mul_rdpfCoeffC_eq_one_of_nonneg (fun i ↦ (hh_pos i).le) ⟨i₀, hh_pos i₀⟩
      d f p_X s_D s_P (S (fun j ↦ (h j).toReal))
  let q : PMF X := PMF.ofFintype (fun i ↦ ENNReal.ofReal (S (fun j ↦ (h j).toReal) i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hSh_pos i).le, hsum_one, ENNReal.ofReal_one])
  have hq_real : (fun i ↦ (q i).toReal) = S (fun j ↦ (h j).toReal) :=
    funext fun i ↦ ENNReal.toReal_ofReal (hSh_pos i).le
  exact ⟨hh_ne, by rw [← (namRootMap_oamNextMarginal hf_cvx hf1 hdiff d hsP hp hh_ne).2 q
    (by rw [hq_real]; exact hFh), hq_real]⟩

/-- Explicit implicit-function theorem (`\label{th: base_alg_Jacobian}`) for
$f \in C^2(0, \infty)$ around a full-support fixed point `h*`. -/
theorem exists_oamImplicitFun_near_fixedPoint [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ)
    {s_P : ℝ} (hsP : 0 ≤ s_P) {p_X hstar : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hhstar : ∀ y, hstar y ≠ 0) (hfp : hstar = oamNextMarginal d f p_X s_D s_P hstar) :
    let hr : X → ℝ := fun y ↦ (hstar y).toReal
    let J := oamImplicitJacobian d f p_X s_D s_P hr
    ∃ S : (X → ℝ) → (X → ℝ),
      HasStrictFDerivAt S (Matrix.toLin' J).toContinuousLinearMap hr ∧ S hr = hr ∧
      ∃ δ > 0, ∀ h : PMF X, (fun i ↦ (h i).toReal) ∈ Metric.ball hr δ →
        (∀ i, h i ≠ 0) ∧
        (fun i ↦ (oamNextMarginal d f p_X s_D s_P h i).toReal) = S (fun i ↦ (h i).toReal) := by
  obtain ⟨S, _, hS_fderiv, hS_self, δ, hδ, hnear⟩ :=
    exists_oamImplicitFun_contDiff_near_fixedPoint (k := 1) le_rfl hf_cvx hf1
      (by simpa using hf_c2) d s_D hsP hp hhstar hfp
  exact ⟨S, hS_fderiv, hS_self, δ, hδ, hnear⟩

/-- Regularity `ContDiffOn ℝ k` of `ramTiltedVec` on $(0, \infty)^X$ when
$f \in C^{k+1}(0, \infty)$. -/
theorem contDiffOn_ramTiltedVec (k : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) f (Set.Ioi 0)) (d : X → X → ℝ) {p_X : PMF X}
    (hp : ∀ x, p_X x ≠ 0) (s_D s_P : ℝ) :
    ContDiffOn ℝ (k : ℕ∞ω) (ramTiltedVec d f p_X s_D s_P) {v : X → ℝ | ∀ i, 0 < v i} := by
  have hcomp : ContDiffOn ℝ (k : ℕ∞ω) (fun u ↦ namRootMap d f p_X s_D s_P u u)
      {v : X → ℝ | ∀ i, 0 < v i} :=
    (contDiffOn_namRootMap_prod k hf d hp s_D s_P).comp
      (contDiff_id.prodMk contDiff_id).contDiffOn fun _ hu ↦ ⟨hu, hu⟩
  rw [show ramTiltedVec d f p_X s_D s_P = id - fun u ↦ namRootMap d f p_X s_D s_P u u from
    funext fun u ↦ ramTiltedVec_eq_sub_namRootMap ..]
  exact contDiffOn_id.sub hcomp

/-- Strict Fréchet derivative of `ramTiltedVec` at a full-support fixed point $h^*$ equals
`Matrix.toLin' ((1 - M*) * (1 - Γ*))`. -/
theorem hasStrictFDerivAt_ramTiltedVec_fixedPoint [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ)
    {s_P : ℝ} (hsP : 0 ≤ s_P) {p_X hstar : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hhstar : ∀ y, hstar y ≠ 0) (hfp : hstar = oamNextMarginal d f p_X s_D s_P hstar) :
    let hr : X → ℝ := fun y ↦ (hstar y).toReal
    let M := namMMatrix d f p_X s_D s_P hr hr
    let G := namGammaMatrix f p_X s_P hr hr
    HasStrictFDerivAt (ramTiltedVec d f p_X s_D s_P)
      (Matrix.toLin' ((1 - M) * (1 - G))).toContinuousLinearMap hr := by
  intro hr M G
  have hC1 := namCMatrix_fixedPoint_eq_one hf_cvx hf1 (hf_c2.differentiableOn (by norm_num))
    d s_D hsP hp hhstar hfp
  have hr_pos : ∀ i, 0 < hr i := fun i ↦ ENNReal.toReal_pos (hhstar i) (hstar.apply_ne_top i)
  let F : (X → ℝ) × (X → ℝ) → (X → ℝ) := fun p ↦ namRootMap d f p_X s_D s_P p.1 p.2
  obtain ⟨hstrict, hL_left, hL_right⟩ :=
    hasStrictFDerivAt_namRootMap_prod hf_c2 d hp s_D s_P hr_pos hr_pos
  have hsub := (hasStrictFDerivAt_id hr).sub (HasStrictFDerivAt.comp (f := fun u : X → ℝ ↦ (u, u))
    hr hstrict ((hasStrictFDerivAt_id hr).prodMk (hasStrictFDerivAt_id hr)))
  rw [show (id - fun u ↦ namRootMap d f p_X s_D s_P u u) = ramTiltedVec d f p_X s_D s_P from
    funext fun u ↦ (ramTiltedVec_eq_sub_namRootMap ..).symm] at hsub
  refine hsub.congr_fderiv ?_; ext v i
  have hcomp_lin : fderiv ℝ F (hr, hr) (v, v) = -(1 - M) *ᵥ v + (1 + (1 - M) * G) *ᵥ v := by
    have hsplit : (v, v) = ContinuousLinearMap.inl ℝ (X → ℝ) (X → ℝ) v +
        ContinuousLinearMap.inr ℝ (X → ℝ) (X → ℝ) v := by ext <;> simp
    conv_lhs => rw [hsplit, map_add]
    change (fderiv ℝ F (hr, hr) ∘L ContinuousLinearMap.inl ℝ _ _) v +
        (fderiv ℝ F (hr, hr) ∘L ContinuousLinearMap.inr ℝ _ _) v = _
    rw [hL_left, hL_right, hC1, namJacobianMatrix_def, hC1]; rfl
  change v i - (fderiv ℝ F (hr, hr) (v, v)) i = (((1 - M) * (1 - G)) *ᵥ v) i
  rw [hcomp_lin]
  exact congrFun (show v - (-(1 - M) *ᵥ v + (1 + (1 - M) * G) *ᵥ v) = ((1 - M) * (1 - G)) *ᵥ v by
    calc v - (-(1 - M) *ᵥ v + (1 + (1 - M) * G) *ᵥ v)
        = (1 - (-(1 - M) + (1 + (1 - M) * G))) *ᵥ v := by
          simp [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
      _ = ((1 - M) * (1 - G)) *ᵥ v := by congr 1; noncomm_ring) i

end SmoothnessAndImplicit

/-! ### 2. Factorization, Positivity, and Spectral Enclosure of $M^*$ -/

section DistortionMatrixDefs
variable {X : Type*}

/-- Distortion Gibbs kernel matrix $D_{x, y} = \exp(-s_D d(x, y))$. -/
def namDistortionTiltMatrix (d : X → X → ℝ) (s_D : ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y ↦ Real.exp (-s_D * d x y)

/-- Definitional unfolding of `namDistortionTiltMatrix`. -/
theorem namDistortionTiltMatrix_def (d : X → X → ℝ) (s_D : ℝ) :
    namDistortionTiltMatrix d s_D = Matrix.of fun x y ↦ Real.exp (-s_D * d x y) := by rfl

/-- Entrywise evaluation of `namDistortionTiltMatrix`. -/
@[simp, grind =]
theorem namDistortionTiltMatrix_apply (d : X → X → ℝ) (s_D : ℝ) (x y : X) :
    namDistortionTiltMatrix d s_D x y = Real.exp (-s_D * d x y) := by rfl

/-- For Hamming distortion $d_H(x, y) = \mathbf{1}_{x \ne y}$ and $s_D > 0$,
`namDistortionTiltMatrix d s_D` is symmetric positive definite (`main.tex` line 598). -/
theorem posDef_namDistortionTiltMatrix_hamming [Finite X] [DecidableEq X] {s_D : ℝ}
    (hsD : 0 < s_D) :
    (namDistortionTiltMatrix (fun x y : X ↦ if x = y then 0 else 1) s_D).PosDef := by
  have := Fintype.ofFinite X
  let d : X → X → ℝ := fun x y ↦ if x = y then 0 else 1
  let D := namDistortionTiltMatrix d s_D
  have hsym : D.IsSymm := Matrix.IsSymm.ext fun x y ↦ by
    dsimp [D, d]; rw [namDistortionTiltMatrix_apply, namDistortionTiltMatrix_apply]
    by_cases hxy : x = y <;> simp [hxy, eq_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hsym) fun v hv ↦ ?_
  have hquad : star v ⬝ᵥ (D *ᵥ v) =
      (1 - Real.exp (-s_D)) * (∑ x : X, v x ^ 2) + Real.exp (-s_D) * (∑ x : X, v x) ^ 2 := by
    rw [star_trivial, dotProduct]; simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    have hexp_split (x y : X) : v x * (D x y * v y) =
        (if x = y then (1 - Real.exp (-s_D)) * v x ^ 2 else 0) +
          Real.exp (-s_D) * (v x * v y) := by
      dsimp [D, d]; rw [namDistortionTiltMatrix_apply]
      (by_cases hxy : x = y <;> simp [hxy]) <;> ring
    simp_rw [hexp_split, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ]
    simp only [↓reduceIte, ← Finset.mul_sum, sq, Finset.sum_mul]
  change 0 < star v ⬝ᵥ (D *ᵥ v); rw [hquad]
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
      (lt_of_lt_of_le (sq_pos_of_ne_zero hx₀)
        (Finset.single_le_sum (fun x _ ↦ sq_nonneg (v x)) (Finset.mem_univ x₀))))
    (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))

/-- For Hamming distortion and $s_D > 0$, `namDistortionTiltMatrix` is invertible. -/
theorem isUnit_namDistortionTiltMatrix_hamming [Fintype X] [DecidableEq X] {s_D : ℝ}
    (hsD : 0 < s_D) :
    IsUnit (namDistortionTiltMatrix (fun x y : X ↦ if x = y then 0 else 1) s_D) :=
  (posDef_namDistortionTiltMatrix_hamming hsD).isUnit

end DistortionMatrixDefs

section MStarFactorization
variable {X : Type*} [Fintype X]

/-- Normalized tilt factor matrix $\Phi(i, x)$ from `\label{proof: loweboundEigM}`, given by
$\sqrt{p_X(x)} \, A[u](x, i) / \sum_k h(k) A[u](x, k)$. -/
def namPhiMatrix (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) : Matrix X X ℝ :=
  Matrix.of fun i x ↦
    Real.sqrt (p_X x).toReal * rdpfTiltA d f p_X s_D s_P u x i /
      ∑ k : X, h k * rdpfTiltA d f p_X s_D s_P u x k
/-- Definitional unfolding of `namPhiMatrix`. -/
theorem namPhiMatrix_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) : namPhiMatrix d f p_X s_D s_P h u = Matrix.of fun i x ↦
      Real.sqrt (p_X x).toReal * rdpfTiltA d f p_X s_D s_P u x i /
        ∑ k : X, h k * rdpfTiltA d f p_X s_D s_P u x k := by rfl
/-- Entrywise evaluation of `namPhiMatrix`. -/
@[simp, grind =]
theorem namPhiMatrix_apply (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) (i x : X) : namPhiMatrix d f p_X s_D s_P h u i x =
      Real.sqrt (p_X x).toReal * rdpfTiltA d f p_X s_D s_P u x i /
        ∑ k : X, h k * rdpfTiltA d f p_X s_D s_P u x k := by rfl

section PositivityAndSpectrum
variable [DecidableEq X]

/-- Invertibility of the positive diagonal matrix $\mathrm{diag}(\sqrt{w})$. -/
theorem isUnit_diagonal_sqrt {w : X → ℝ} (hw : ∀ i, 0 < w i) :
    IsUnit (Matrix.diagonal fun i ↦ Real.sqrt (w i)) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.sqrt_pos.mpr (hw i)).ne'

/-- Inverse of $\mathrm{diag}(\sqrt{w})$ for entrywise positive $w$. -/
theorem inv_diagonal_sqrt {w : X → ℝ} (hw : ∀ i, 0 < w i) :
    (Matrix.diagonal fun i ↦ Real.sqrt (w i))⁻¹ =
      Matrix.diagonal (fun i ↦ (Real.sqrt (w i))⁻¹) :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    rw [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hw i)).ne']
    · simp [hij]

/-- Symmetric Gram factorization of `M[h, u]` (correcting the $Q^{1/2} / Q^{-1/2}$ order
typo on `main.tex` line 1236):
$Q^{-1/2} M[h, u] Q^{1/2} = (Q^{1/2} \Phi)(Q^{1/2} \Phi)^{\mathsf{T}}$. -/
theorem similarity_namMMatrix_eq_mul_transpose (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) {h : X → ℝ} (hh : ∀ i, 0 < h i) (u : X → ℝ) :
    let Qsqrt := Matrix.diagonal fun i ↦ Real.sqrt (h i)
    let QPhi := Qsqrt * namPhiMatrix d f p_X s_D s_P h u
    Qsqrt⁻¹ * namMMatrix d f p_X s_D s_P h u * Qsqrt = QPhi * QPhiᵀ := by
  intro Qsqrt QPhi; ext i j
  rw [inv_diagonal_sqrt hh, Matrix.mul_diagonal, Matrix.diagonal_mul, namMMatrix_apply,
    Matrix.mul_apply]
  have hQPhi (a x : X) : QPhi a x = Real.sqrt (h a) * namPhiMatrix d f p_X s_D s_P h u a x := by
    dsimp only [QPhi, Qsqrt]; rw [Matrix.diagonal_mul]
  simp_rw [Matrix.transpose_apply, hQPhi, namPhiMatrix_apply]
  have hi_sq : (Real.sqrt (h i))⁻¹ * h i = Real.sqrt (h i) := by
    conv_lhs => rhs; rw [← Real.mul_self_sqrt (hh i).le]
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hh i)).ne', one_mul]
  rw [← mul_assoc _ (h i), hi_sq, mul_assoc (Real.sqrt (h i)), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  conv_lhs =>
    rw [show (p_X x).toReal = Real.sqrt (p_X x).toReal * Real.sqrt (p_X x).toReal from
      (Real.mul_self_sqrt ENNReal.toReal_nonneg).symm]
  simp only [div_eq_mul_inv, ← inv_pow]; ring

/-- Positive semidefiniteness of `Qsqrt⁻¹ * namMMatrix ... * Qsqrt` for any $h > 0$. -/
theorem posSemidef_similarity_namMMatrix (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) {h : X → ℝ} (hh : ∀ i, 0 < h i) (u : X → ℝ) :
    let Qsqrt := Matrix.diagonal fun i ↦ Real.sqrt (h i)
    (Qsqrt⁻¹ * namMMatrix d f p_X s_D s_P h u * Qsqrt).PosSemidef := by
  intro Qsqrt; rw [similarity_namMMatrix_eq_mul_transpose d f p_X s_D s_P hh u]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Multiplicative factorization $\Phi = U D^{\mathsf{T}} V$ separating $s_P$-dependent row
scaling $U$, distortion tilt $D$, and partition column normalization $V$. -/
theorem namPhiMatrix_eq_diag_mul_transpose_mul_diag (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (h u : X → ℝ) :
    let U := Matrix.diagonal fun i ↦ Real.exp (-s_P * fDivDualTilt f (p_X i).toReal (u i))
    let V := Matrix.diagonal fun x ↦
      Real.sqrt (p_X x).toReal / ∑ k : X, h k * rdpfTiltA d f p_X s_D s_P u x k
    namPhiMatrix d f p_X s_D s_P h u = U * (namDistortionTiltMatrix d s_D)ᵀ * V := by
  intro U V; ext i x; dsimp only [U, V]
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
    namDistortionTiltMatrix_apply, namPhiMatrix_apply, rdpfTiltA_def, sub_eq_add_neg,
    Real.exp_add, neg_mul, neg_mul]
  ring

/-- Positive definiteness of `Qsqrt⁻¹ * namMMatrix ... * Qsqrt` whenever $p_X > 0$, $h > 0$,
and `namDistortionTiltMatrix d s_D` is invertible (`\label{lemma: lowerboundEigM}`). -/
theorem posDef_similarity_namMMatrix_of_isUnit (d : X → X → ℝ) (f : ℝ → ℝ) {p_X : PMF X}
    (hp : ∀ x, p_X x ≠ 0) (s_D s_P : ℝ) {h : X → ℝ} (hh : ∀ i, 0 < h i) (u : X → ℝ)
    (hD : IsUnit (namDistortionTiltMatrix d s_D)) :
    let Qsqrt := Matrix.diagonal fun i ↦ Real.sqrt (h i)
    (Qsqrt⁻¹ * namMMatrix d f p_X s_D s_P h u * Qsqrt).PosDef := by
  intro Qsqrt; let QPhi := Qsqrt * namPhiMatrix d f p_X s_D s_P h u
  rw [similarity_namMMatrix_eq_mul_transpose d f p_X s_D s_P hh u]
  obtain ⟨i₀⟩ := p_X.support_nonempty
  have hPhi_u : IsUnit (namPhiMatrix d f p_X s_D s_P h u) := by
    rw [namPhiMatrix_eq_diag_mul_transpose_mul_diag]
    refine ((?_ : IsUnit _).mul ?_).mul ?_
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ (Real.exp_pos _).ne'
    · rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun x _ ↦ div_ne_zero
        (Real.sqrt_pos.mpr (ENNReal.toReal_pos (hp x) (p_X.apply_ne_top x))).ne'
        (sum_mul_rdpfTiltA_pos_local (fun k ↦ (hh k).le) ⟨i₀, hh i₀⟩ d f p_X s_D s_P u x).ne'
  have hQPhiT_u : IsUnit QPhiᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact (isUnit_diagonal_sqrt hh).mul hPhi_u
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.posSemidef_self_mul_conjTranspose QPhi).isHermitian fun v hv ↦ ?_
  have hnz : QPhiᵀ *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
    have := congrArg (QPhiᵀ⁻¹ *ᵥ ·) h0
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det QPhiᵀ).mp hQPhiT_u), Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  have hdot : star v ⬝ᵥ (QPhi * QPhiᵀ) *ᵥ v = (QPhiᵀ *ᵥ v) ⬝ᵥ (QPhiᵀ *ᵥ v) := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [hdot]; obtain ⟨i, hi⟩ := Function.ne_iff.mp hnz
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun k _ ↦ mul_self_nonneg _) (Finset.mem_univ i))

omit [DecidableEq X] in
private lemma map_ofReal_mul (A B : Matrix X X ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- Transfer of a complex eigenvector of `M` across a real matrix similarity
`M_sym = Q⁻¹ * M * Q`. -/
theorem mulVec_similarity_of_mem_spectrum {Q M M_sym : Matrix X X ℝ} (hQ : IsUnit Q)
    (hsim : M_sym = Q⁻¹ * M * Q) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (M.map Complex.ofReal)) :
    ∃ w : X → ℂ, w ≠ 0 ∧ M_sym.map Complex.ofReal *ᵥ w = μ • w := by
  obtain ⟨v, hv, heig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  let w := Q⁻¹.map Complex.ofReal *ᵥ v
  have hmul : Q.map Complex.ofReal *ᵥ w = v := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, ← map_ofReal_mul Q Q⁻¹,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Q).mp hQ),
      Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one, Matrix.one_mulVec]
  refine ⟨w, fun hw0 ↦ hv (by simpa [hw0] using hmul.symm), ?_⟩
  rw [hsim, map_ofReal_mul, map_ofReal_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmul,
    heig, Matrix.mulVec_smul]

/-- Complex eigenvalue and quadratic-form identity for a symmetric real similarity
`M_sym = Q⁻¹ * M * Q`. -/
theorem spectrum_similarity_symm_quad {Q M M_sym : Matrix X X ℝ} (hQ : IsUnit Q)
    (hsim : M_sym = Q⁻¹ * M * Q) (hsym : M_sym.IsSymm) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (M.map Complex.ofReal)) :
    ∃ w : X → ℂ, w ≠ 0 ∧ μ.im = 0 ∧
      M_sym.complexQuadForm w = μ.re * Matrix.complexNormSq w := by
  obtain ⟨w, hw, hMsym_w⟩ := mulVec_similarity_of_mem_spectrum hQ hsim hμ
  have hdot := congrArg (fun z ↦ star w ⬝ᵥ z) hMsym_w
  rw [hsym.star_dotProduct_map_ofReal_mulVec_eq_ofReal w, dotProduct_smul,
    Matrix.star_dotProduct_self_eq_ofReal_complexNormSq w, smul_eq_mul] at hdot
  have him := congrArg Complex.im hdot
  simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero] at him
  have hre := congrArg Complex.re hdot
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  exact ⟨w, hw, (mul_eq_zero.mp (by linarith)).resolve_right
    (Matrix.complexNormSq_pos_iff.mpr hw).ne', hre⟩

/-- **Spectral enclosure for $M^*$ (`\label{lemma: lowerboundEigM}`,
`\label{lemma: upperboundEigM}`)**: at any full-support fixed point $h^*$, every complex
eigenvalue $\lambda$ of $M^*$ is real and lies in $[0, 1]$, and lies in $(0, 1]$ whenever
`namDistortionTiltMatrix d s_D` is invertible. -/
theorem spectrum_namMMatrix_mem_Icc_and_Ioc [MeasurableSpace X] [MeasurableSingletonClass X]
    {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ}
    (hsP : 0 ≤ s_P) {p_X hstar : PMF X} (hp : ∀ x, p_X x ≠ 0) (hhstar : ∀ y, hstar y ≠ 0)
    (hfp : hstar = oamNextMarginal d f p_X s_D s_P hstar) :
    let hr : X → ℝ := fun y ↦ (hstar y).toReal
    let M := namMMatrix d f p_X s_D s_P hr hr
    (∀ μ ∈ spectrum ℂ (M.map Complex.ofReal), μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re ≤ 1) ∧
      (IsUnit (namDistortionTiltMatrix d s_D) →
        ∀ μ ∈ spectrum ℂ (M.map Complex.ofReal), μ.im = 0 ∧ 0 < μ.re ∧ μ.re ≤ 1) := by
  intro hr M
  have hr_pos : ∀ i, 0 < hr i := fun i ↦ ENNReal.toReal_pos (hhstar i) (hstar.apply_ne_top i)
  let Qsqrt := Matrix.diagonal fun i ↦ Real.sqrt (hr i)
  have hQ_u := isUnit_diagonal_sqrt hr_pos
  have hMsym_psd := posSemidef_similarity_namMMatrix d f p_X s_D s_P hr_pos hr
  have hspec_le_one :
      ∀ μ ∈ spectrum ℂ (M.map Complex.ofReal), μ.im = 0 → 0 ≤ μ.re → μ.re ≤ 1 := by
    intro μ hμ him hre_nn
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (Matrix.spectrum_subset_iUnion_gershgorinColDisc _ hμ)
    rw [Matrix.mem_gershgorinColDisc_iff] at hj; obtain ⟨i₀⟩ := p_X.support_nonempty
    have hM_nn : ∀ i k, 0 ≤ M i k := fun i k ↦
      namMMatrix_nonneg d f p_X s_D s_P (fun m ↦ (hr_pos m).le) hr i k
    have hcol : ∑ i : X, M i j = 1 := by
      rw [sum_namMMatrix_col d f p_X s_D s_P (fun m ↦ (hr_pos m).le) ⟨i₀, hr_pos i₀⟩ hr j]
      exact rdpfCoeffC_fixedPoint_eq_one hf_cvx hf1 hdiff d s_D hsP hp hhstar hfp j
    have hoff : (M.map Complex.ofReal).offDiagColSum j = 1 - M j j := by
      rw [Matrix.offDiagColSum_def, Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hM_nn i j)]]
      linarith [Finset.sum_erase_add Finset.univ (fun i ↦ M i j) (Finset.mem_univ j)]
    rw [hoff, Matrix.map_apply] at hj
    have hnorm_le : ‖μ‖ ≤ 1 :=
      (norm_add_le (μ - (M j j : ℂ)) (M j j : ℂ)).trans_eq' (by ring_nf) |>.trans <|
        (add_le_add hj (by rw [Complex.norm_real, Real.norm_of_nonneg (hM_nn j j)])).trans_eq
          (by ring)
    exact (show μ.re ≤ ‖μ‖ by
      conv_rhs => rw [show μ = (μ.re : ℂ) from Complex.ext rfl him, Complex.norm_real,
        Real.norm_of_nonneg hre_nn]).trans hnorm_le
  refine ⟨fun μ hμ ↦ ?_, fun hD μ hμ ↦ ?_⟩
  · obtain ⟨w, hw, him, hquad⟩ :=
      spectrum_similarity_symm_quad hQ_u rfl hMsym_psd.isHermitian.isSymm hμ
    have hre := nonneg_of_mul_nonneg_left (hquad ▸ hMsym_psd.complexQuadForm_nonneg w)
      (Matrix.complexNormSq_pos_iff.mpr hw)
    exact ⟨him, hre, hspec_le_one μ hμ him hre⟩
  · have hMsym_pd := posDef_similarity_namMMatrix_of_isUnit d f hp s_D s_P hr_pos hr hD
    obtain ⟨w, hw, him, hquad⟩ :=
      spectrum_similarity_symm_quad hQ_u rfl hMsym_pd.isHermitian.isSymm hμ
    have hq_pos := hMsym_pd.complexQuadForm_pos hw
    change (Qsqrt⁻¹ * M * Qsqrt).complexQuadForm w = μ.re * Matrix.complexNormSq w at hquad
    change 0 < (Qsqrt⁻¹ * M * Qsqrt).complexQuadForm w at hq_pos
    rw [hquad] at hq_pos
    have hre := pos_of_mul_pos_left hq_pos (Matrix.complexNormSq_pos_iff.mpr hw).le
    exact ⟨him, hre, hspec_le_one μ hμ him hre.le⟩

end PositivityAndSpectrum
end MStarFactorization

end Papers.arxiv_2408_15015
end
