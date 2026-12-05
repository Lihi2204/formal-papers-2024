module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Bary Pradelski, "A geometric decomposition of finite games: Convergence vs. recurrence under
   exponential weights", arXiv:2405.07224, https://arxiv.org/abs/2405.07224v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2405_07224.Divergence

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic


/-!
# Variational Jacobi Calculus, Euclidean Liouville, and Coordinate Conservation

This module formalizes the Jacobi determinant variational identity, Euclidean Liouville's theorem
(`eq:liouville-euclidean`, `App-Geometry.tex:194-231`), and coordinate Riemannian Liouville /
volume conservation on open coordinate domains:

- Variational Jacobian ODE and Jacobi determinant derivative along a $C^2$ flow
  (`hasDerivAt_det_flowJac`, `hasDerivAt_det_flowJac_mul_sqrt_det`).
- Euclidean Liouville theorem (`eq_liouville_euclidean`) and volume conservation for Euclidean
  divergence-free flows (`euclideanDiv_zero_measurePreserving`).
- Coordinate Riemannian Liouville theorem (`riemannianCoordLiouville`) and volume preservation
  (`coordDiv_zero_measure_invariant`), repaired with the $\sqrt{\det G}$ density factor.
-/

@[expose] public section

namespace Papers.arxiv_2405_07224

open MeasureTheory Set
open scoped ContDiff Matrix Topology

section VariationalJacobiCalculus

/-- Coordinate Jacobian matrix of a vector field `X : (κ → ℝ) → (κ → ℝ)` at `y` in the standard
basis `Pi.basisFun ℝ κ`. -/
noncomputable def velJac {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : (κ → ℝ) → (κ → ℝ)) (y : κ → ℝ) : Matrix κ κ ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ κ) (Pi.basisFun ℝ κ) (fderiv ℝ X y).toLinearMap

/-- Coordinate spatial Jacobian matrix of a flow map `Φ t` at `x` in the standard basis
`Pi.basisFun ℝ κ`. -/
noncomputable def flowJac {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Φ : ℝ → (κ → ℝ) → (κ → ℝ)) (t : ℝ) (x : κ → ℝ) : Matrix κ κ ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ κ) (Pi.basisFun ℝ κ) (fderiv ℝ (Φ t) x).toLinearMap

theorem velJac_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : (κ → ℝ) → (κ → ℝ)) (y : κ → ℝ) (i j : κ) :
    velJac X y i j = fderiv ℝ X y (Pi.single j 1) i := by
  simp [velJac]

theorem flowJac_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Φ : ℝ → (κ → ℝ) → (κ → ℝ)) (t : ℝ) (x : κ → ℝ) (i j : κ) :
    flowJac Φ t x i j = fderiv ℝ (Φ t) x (Pi.single j 1) i := by
  simp [flowJac]

theorem trace_velJac_eq_euclideanDiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : (κ → ℝ) → (κ → ℝ)} {y : κ → ℝ} (hX : DifferentiableAt ℝ X y) :
    (velJac X y).trace = euclideanDiv X y := by
  rw [Matrix.trace, euclideanDiv_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.diag_apply, velJac_apply]
  have hcomp : (fun z : κ → ℝ ↦ X z k) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k) ∘ X := rfl
  rw [hcomp, (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k).hasFDerivAt).comp y
    hX.hasFDerivAt).fderiv]
  rfl

theorem det_flowJac_eq_fderiv_det {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Φ : ℝ → (κ → ℝ) → (κ → ℝ)) (t : ℝ) (x : κ → ℝ) :
    (flowJac Φ t x).det = (fderiv ℝ (Φ t) x).det := by
  rw [flowJac, LinearMap.det_toMatrix]

private theorem fderiv_uncurry_inr_eq {κ : Type*} [Fintype κ]
    {Φ : ℝ → (κ → ℝ) → (κ → ℝ)} {U₀ : Set (κ → ℝ)} (hU₀ : IsOpen U₀)
    (hΦ_cd : ContDiffOn ℝ 2 (Function.uncurry Φ) (Set.univ ×ˢ U₀))
    {s : ℝ} {y : κ → ℝ} (hy : y ∈ U₀) (v : κ → ℝ) :
    fderiv ℝ (Function.uncurry Φ) (s, y) (0, v) = fderiv ℝ (Φ s) y v := by
  have hF_diff : DifferentiableAt ℝ (Function.uncurry Φ) (s, y) :=
    (hΦ_cd.contDiffAt ((isOpen_univ.prod hU₀).mem_nhds ⟨trivial, hy⟩)).differentiableAt
      (by norm_num)
  let inrL : (κ → ℝ) →L[ℝ] ℝ × (κ → ℝ) := ContinuousLinearMap.inr ℝ ℝ (κ → ℝ)
  have hinr : HasFDerivAt (fun w : κ → ℝ ↦ (s, w)) inrL y :=
    (hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)
  have hcomp : HasFDerivAt (Φ s) ((fderiv ℝ (Function.uncurry Φ) (s, y)).comp inrL) y :=
    hF_diff.hasFDerivAt.comp y hinr
  rw [hcomp.fderiv]
  rfl

private theorem fderiv_uncurry_inl_eq {κ : Type*} [Fintype κ]
    {Φ : ℝ → (κ → ℝ) → (κ → ℝ)} {X : (κ → ℝ) → (κ → ℝ)} {U₀ : Set (κ → ℝ)} (hU₀ : IsOpen U₀)
    (hΦ_cd : ContDiffOn ℝ 2 (Function.uncurry Φ) (Set.univ ×ˢ U₀))
    (hΦ_ode : ∀ t, ∀ x ∈ U₀, HasDerivAt (fun s ↦ Φ s x) (X (Φ t x)) t)
    {s : ℝ} {y : κ → ℝ} (hy : y ∈ U₀) :
    fderiv ℝ (Function.uncurry Φ) (s, y) (1, 0) = X (Φ s y) := by
  have hF_diff : DifferentiableAt ℝ (Function.uncurry Φ) (s, y) :=
    (hΦ_cd.contDiffAt ((isOpen_univ.prod hU₀).mem_nhds ⟨trivial, hy⟩)).differentiableAt
      (by norm_num)
  have hinl : HasDerivAt (fun u : ℝ ↦ (u, y)) (1, (0 : κ → ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
  have hcomp :
      HasDerivAt (fun u : ℝ ↦ Φ u y) (fderiv ℝ (Function.uncurry Φ) (s, y) (1, 0)) s := by
    simpa only [Function.comp_def, Function.uncurry] using
      hF_diff.hasFDerivAt.comp_hasDerivAt s hinl
  exact hcomp.unique (hΦ_ode s y hy)

theorem contDiffOn_det_flowJac {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Φ : ℝ → (κ → ℝ) → (κ → ℝ)} {U₀ : Set (κ → ℝ)} (hU₀ : IsOpen U₀)
    (hΦ_cd : ContDiffOn ℝ 2 (Function.uncurry Φ) (Set.univ ×ˢ U₀)) :
    ContDiffOn ℝ 1 (fun p : ℝ × (κ → ℝ) ↦ (flowJac Φ p.1 p.2).det) (Set.univ ×ˢ U₀) := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ (Function.uncurry Φ)) (Set.univ ×ˢ U₀) :=
    hΦ_cd.fderiv_of_isOpen (isOpen_univ.prod hU₀) (m := 1) le_rfl
  have hentry (i j : κ) :
      ContDiffOn ℝ 1 (fun p : ℝ × (κ → ℝ) ↦ flowJac Φ p.1 p.2 i j) (Set.univ ×ˢ U₀) := by
    let hproj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) i
    let happ := ContinuousLinearMap.apply ℝ (κ → ℝ) ((0 : ℝ), (Pi.single j 1 : κ → ℝ))
    refine ((hproj.comp happ).contDiff.comp_contDiffOn hfd).congr fun p hp ↦ ?_
    simp only [Function.comp_def, ContinuousLinearMap.coe_comp, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.proj_apply, flowJac_apply, hproj, happ]
    rw [← fderiv_uncurry_inr_eq hU₀ hΦ_cd hp.2]
  have hdet_eq : (fun p : ℝ × (κ → ℝ) ↦ (flowJac Φ p.1 p.2).det) =
      fun p ↦ ∑ σ : Equiv.Perm κ, (Equiv.Perm.sign σ : ℝ) * ∏ j, flowJac Φ p.1 p.2 (σ j) j := by
    ext p; rw [Matrix.det_apply]; simp [Units.smul_def]
  rw [hdet_eq]
  refine ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul ?_
  exact contDiffOn_prod fun j _ ↦ hentry (σ j) j

/-- Variational ODE along a $C^2$ flow:
$\frac{d}{ds}\big|_{s=t} D\Phi_s(x) v = DX(\Phi_t(x)) (D\Phi_t(x) v)$. -/
theorem hasDerivAt_fderiv_flow_apply {κ : Type*} [Fintype κ]
    {Φ : ℝ → (κ → ℝ) → (κ → ℝ)} {X : (κ → ℝ) → (κ → ℝ)} {U₀ : Set (κ → ℝ)} (hU₀ : IsOpen U₀)
    (hΦ_cd : ContDiffOn ℝ 2 (Function.uncurry Φ) (Set.univ ×ˢ U₀))
    (hX_diff : ∀ y ∈ U₀, DifferentiableAt ℝ X y)
    (hΦ_mem : ∀ t, ∀ x ∈ U₀, Φ t x ∈ U₀)
    (hΦ_ode : ∀ t, ∀ x ∈ U₀, HasDerivAt (fun s ↦ Φ s x) (X (Φ t x)) t)
    {t : ℝ} {x : κ → ℝ} (hx : x ∈ U₀) (v : κ → ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ (Φ s) x v) (fderiv ℝ X (Φ t x) (fderiv ℝ (Φ t) x v)) t := by
  let F := Function.uncurry Φ
  have hF_at : ContDiffAt ℝ 2 F (t, x) :=
    hΦ_cd.contDiffAt ((isOpen_univ.prod hU₀).mem_nhds ⟨trivial, hx⟩)
  have hF_symm : IsSymmSndFDerivAt ℝ F (t, x) := hF_at.isSymmSndFDerivAt (by simp)
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ F) (t, x) :=
    (hF_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hinl : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : κ → ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have h_eval_v : HasDerivAt (fun s ↦ fderiv ℝ F (s, x) (0, v))
      (fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (0, v)) t := by
    have hp : HasFDerivAt (fun p : ℝ × (κ → ℝ) ↦ fderiv ℝ F p (0, v))
        ((ContinuousLinearMap.apply ℝ (κ → ℝ) ((0 : ℝ), v)).comp
          (fderiv ℝ (fderiv ℝ F) (t, x))) (t, x) :=
      ((ContinuousLinearMap.apply ℝ (κ → ℝ) ((0 : ℝ), v)).hasFDerivAt).comp (t, x)
        hf'_diff.hasFDerivAt
    exact hp.comp_hasDerivAt t hinl
  have h_eq_t : (fun s ↦ fderiv ℝ F (s, x) (0, v)) = fun s ↦ fderiv ℝ (Φ s) x v := by
    funext s; exact fderiv_uncurry_inr_eq hU₀ hΦ_cd hx v
  rw [h_eq_t] at h_eval_v
  have h_rhs : fderiv ℝ (fderiv ℝ F) (t, x) (0, v) (1, 0) =
      fderiv ℝ X (Φ t x) (fderiv ℝ (Φ t) x v) := by
    have hL : HasFDerivAt (fun y : κ → ℝ ↦ fderiv ℝ F (t, y) (1, 0))
        ((ContinuousLinearMap.apply ℝ (κ → ℝ) ((1 : ℝ), (0 : κ → ℝ))).comp
          ((fderiv ℝ (fderiv ℝ F) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (κ → ℝ)))) x := by
      have hp : HasFDerivAt (fun p : ℝ × (κ → ℝ) ↦ fderiv ℝ F p (1, 0))
          ((ContinuousLinearMap.apply ℝ (κ → ℝ) ((1 : ℝ), (0 : κ → ℝ))).comp
            (fderiv ℝ (fderiv ℝ F) (t, x))) (t, x) :=
        ((ContinuousLinearMap.apply ℝ (κ → ℝ) ((1 : ℝ), (0 : κ → ℝ))).hasFDerivAt).comp (t, x)
          hf'_diff.hasFDerivAt
      have hinr : HasFDerivAt (fun y : κ → ℝ ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ (κ → ℝ)) x :=
        (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
      exact hp.comp x hinr
    have hΦt_diff : DifferentiableAt ℝ (Φ t) x :=
      ((hΦ_cd.contDiffAt ((isOpen_univ.prod hU₀).mem_nhds ⟨trivial, hx⟩)).differentiableAt
        (by norm_num)).comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)).differentiableAt
    have hR : HasFDerivAt (fun y : κ → ℝ ↦ X (Φ t y))
        ((fderiv ℝ X (Φ t x)).comp (fderiv ℝ (Φ t) x)) x :=
      (hX_diff (Φ t x) (hΦ_mem t x hx)).hasFDerivAt.comp x hΦt_diff.hasFDerivAt
    have hev : (fun y : κ → ℝ ↦ fderiv ℝ F (t, y) (1, 0)) =ᶠ[𝓝 x] fun y ↦ X (Φ t y) := by
      filter_upwards [hU₀.mem_nhds hx] with y hy
      exact fderiv_uncurry_inl_eq hU₀ hΦ_cd hΦ_ode hy
    have hfd_eq := (hL.congr_of_eventuallyEq hev.symm).unique hR
    exact congrArg (fun L : (κ → ℝ) →L[ℝ] (κ → ℝ) ↦ L v) hfd_eq
  rwa [hF_symm (1, 0) (0, v), h_rhs] at h_eval_v

private theorem hasDerivAt_flowJac_entry {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Φ : ℝ → (κ → ℝ) → (κ → ℝ)} {X : (κ → ℝ) → (κ → ℝ)} {U₀ : Set (κ → ℝ)} (hU₀ : IsOpen U₀)
    (hΦ_cd : ContDiffOn ℝ 2 (Function.uncurry Φ) (Set.univ ×ˢ U₀))
    (hX_diff : ∀ y ∈ U₀, DifferentiableAt ℝ X y)
    (hΦ_mem : ∀ t, ∀ x ∈ U₀, Φ t x ∈ U₀)
    (hΦ_ode : ∀ t, ∀ x ∈ U₀, HasDerivAt (fun s ↦ Φ s x) (X (Φ t x)) t)
    {t : ℝ} {x : κ → ℝ} (hx : x ∈ U₀) (i j : κ) :
    HasDerivAt (fun s ↦ flowJac Φ s x i j) ((velJac X (Φ t x) * flowJac Φ t x) i j) t := by
  have hv :=
    hasDerivAt_fderiv_flow_apply hU₀ hΦ_cd hX_diff hΦ_mem hΦ_ode (t := t) hx (Pi.single j 1)
  have hi : HasDerivAt (fun s ↦ fderiv ℝ (Φ s) x (Pi.single j 1) i)
      (fderiv ℝ X (Φ t x) (fderiv ℝ (Φ t) x (Pi.single j 1)) i) t :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) i).hasFDerivAt).comp_hasDerivAt t hv
  have hmul : (velJac X (Φ t x) * flowJac Φ t x) i j =
      fderiv ℝ X (Φ t x) (fderiv ℝ (Φ t) x (Pi.single j 1)) i := by
    have hmat : velJac X (Φ t x) * flowJac Φ t x =
        LinearMap.toMatrix (Pi.basisFun ℝ κ) (Pi.basisFun ℝ κ)
          ((fderiv ℝ X (Φ t x)).comp (fderiv ℝ (Φ t) x)).toLinearMap := by
      rw [velJac, flowJac, ← LinearMap.toMatrix_mul]
      rfl
    rw [hmat, LinearMap.toMatrix_apply]
    simp
  simpa only [flowJac_apply, hmul] using hi

section MatrixNormScope
open scoped Matrix.Norms.Operator

/-- **Jacobi determinant variational formula**: along a $C^2$ flow of $X$ on an open set $U_0$,
$\frac{d}{ds}\big|_{s=t} \det D\Phi_s(x) = \det D\Phi_t(x) \, (\mathrm{div}\,X)(\Phi_t(x))$.
Uses `Matrix.fderiv_det_apply_adjugate` so it holds without assuming invertibility. -/
theorem hasDerivAt_det_flowJac {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Φ : ℝ → (κ → ℝ) → (κ → ℝ)} {X : (κ → ℝ) → (κ → ℝ)} {U₀ : Set (κ → ℝ)} (hU₀ : IsOpen U₀)
    (hΦ_cd : ContDiffOn ℝ 2 (Function.uncurry Φ) (Set.univ ×ˢ U₀))
    (hX_diff : ∀ y ∈ U₀, DifferentiableAt ℝ X y)
    (hΦ_mem : ∀ t, ∀ x ∈ U₀, Φ t x ∈ U₀)
    (hΦ_ode : ∀ t, ∀ x ∈ U₀, HasDerivAt (fun s ↦ Φ s x) (X (Φ t x)) t)
    {t : ℝ} {x : κ → ℝ} (hx : x ∈ U₀) :
    HasDerivAt (fun s ↦ (flowJac Φ s x).det) ((flowJac Φ t x).det * euclideanDiv X (Φ t x)) t := by
  let rowsToMatrix : (κ → κ → ℝ) →L[ℝ] Matrix κ κ ℝ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
      cont := (continuous_id : Continuous (fun M : κ → κ → ℝ ↦ M)).matrixOf }
  have hpi : HasDerivAt (fun s ↦ fun i j ↦ flowJac Φ s x i j)
      (fun i j ↦ (velJac X (Φ t x) * flowJac Φ t x) i j) t :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
      hasDerivAt_flowJac_entry hU₀ hΦ_cd hX_diff hΦ_mem hΦ_ode hx i j
  have hmat : HasDerivAt (fun s ↦ flowJac Φ s x) (velJac X (Φ t x) * flowJac Φ t x) t := by
    have heq : (fun s ↦ flowJac Φ s x) = fun s ↦ rowsToMatrix (fun i j ↦ flowJac Φ s x i j) := by
      ext s i j; rfl
    rw [heq]
    exact rowsToMatrix.hasFDerivAt.comp_hasDerivAt t hpi
  have hdet := (Matrix.differentiable_det (flowJac Φ t x)).hasFDerivAt.comp_hasDerivAt t hmat
  have halg : fderiv ℝ Matrix.det (flowJac Φ t x) (velJac X (Φ t x) * flowJac Φ t x) =
      (flowJac Φ t x).det * euclideanDiv X (Φ t x) := by
    let J := flowJac Φ t x
    let V := velJac X (Φ t x)
    rw [Matrix.fderiv_det_apply_adjugate]
    calc (J.adjugate * (V * J)).trace
        = ((J.adjugate * V) * J).trace := by rw [Matrix.mul_assoc]
      _ = (J * (J.adjugate * V)).trace := Matrix.trace_mul_comm (J.adjugate * V) J
      _ = ((J * J.adjugate) * V).trace := by rw [Matrix.mul_assoc]
      _ = ((J.det • (1 : Matrix κ κ ℝ)) * V).trace := by rw [Matrix.mul_adjugate]
      _ = (J.det • V).trace := by rw [Matrix.smul_mul, Matrix.one_mul]
      _ = J.det * V.trace := by rw [Matrix.trace_smul, smul_eq_mul]
      _ = J.det * euclideanDiv X (Φ t x) := by
          rw [trace_velJac_eq_euclideanDiv (hX_diff (Φ t x) (hΦ_mem t x hx))]
  exact hdet.congr_deriv halg

end MatrixNormScope

theorem det_flowJac_pos_of_group {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Φ : ℝ → (κ → ℝ) → (κ → ℝ)} {U₀ : Set (κ → ℝ)} (hU₀ : IsOpen U₀)
    (hΦ_cd : ContDiffOn ℝ 2 (Function.uncurry Φ) (Set.univ ×ˢ U₀))
    (hΦ_mem : ∀ t, ∀ x ∈ U₀, Φ t x ∈ U₀)
    (hΦ_zero : ∀ x ∈ U₀, Φ 0 x = x)
    (hΦ_add : ∀ s t, ∀ x ∈ U₀, Φ (s + t) x = Φ s (Φ t x))
    (t : ℝ) {x : κ → ℝ} (hx : x ∈ U₀) :
    0 < (flowJac Φ t x).det := by
  have hΦ_diff : ∀ s, ∀ y ∈ U₀, DifferentiableAt ℝ (Φ s) y := fun s y hy ↦
    ((hΦ_cd.contDiffAt ((isOpen_univ.prod hU₀).mem_nhds ⟨trivial, hy⟩)).differentiableAt
      (by norm_num)).comp y ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)).differentiableAt
  have hne : ∀ s : ℝ, (flowJac Φ s x).det ≠ 0 := by
    intro s
    have hcomp_eq : (fun y ↦ Φ (-s) (Φ s y)) =ᶠ[𝓝 x] id := by
      filter_upwards [hU₀.mem_nhds hx] with y hy
      change Φ (-s) (Φ s y) = y
      rw [← hΦ_add (-s) s y hy, neg_add_cancel, hΦ_zero y hy]
    have hderiv_id : HasFDerivAt (fun y ↦ Φ (-s) (Φ s y)) (ContinuousLinearMap.id ℝ (κ → ℝ)) x :=
      (hasFDerivAt_id x).congr_of_eventuallyEq hcomp_eq
    have hcomp_deriv : HasFDerivAt (fun y ↦ Φ (-s) (Φ s y))
        ((fderiv ℝ (Φ (-s)) (Φ s x)).comp (fderiv ℝ (Φ s) x)) x :=
      (hΦ_diff (-s) (Φ s x) (hΦ_mem s x hx)).hasFDerivAt.comp x (hΦ_diff s x hx).hasFDerivAt
    have hclm : (fderiv ℝ (Φ (-s)) (Φ s x)).comp (fderiv ℝ (Φ s) x) =
        ContinuousLinearMap.id ℝ (κ → ℝ) := hcomp_deriv.unique hderiv_id
    have hdet_mul : (flowJac Φ (-s) (Φ s x)).det * (flowJac Φ s x).det = 1 := by
      rw [det_flowJac_eq_fderiv_det, det_flowJac_eq_fderiv_det]
      change LinearMap.det (fderiv ℝ (Φ (-s)) (Φ s x)).toLinearMap *
          LinearMap.det (fderiv ℝ (Φ s) x).toLinearMap = 1
      rw [← LinearMap.det_comp, ← ContinuousLinearMap.toLinearMap_comp, hclm]
      exact LinearMap.det_id
    exact right_ne_zero_of_mul_eq_one hdet_mul
  have hdet0 : (flowJac Φ 0 x).det = 1 := by
    have hev : Φ 0 =ᶠ[𝓝 x] id :=
      Filter.eventually_of_mem (hU₀.mem_nhds hx) fun y hy ↦ hΦ_zero y hy
    have hfd : fderiv ℝ (Φ 0) x = ContinuousLinearMap.id ℝ (κ → ℝ) := by
      rw [hev.fderiv_eq, fderiv_id]
    rw [det_flowJac_eq_fderiv_det, hfd]
    exact LinearMap.det_id
  have hcont : Continuous (fun s ↦ (flowJac Φ s x).det) := by
    have heq : (fun s : ℝ ↦ (flowJac Φ s x).det) =
        (fun p : ℝ × (κ → ℝ) ↦ (flowJac Φ p.1 p.2).det) ∘ fun s ↦ (s, x) := rfl
    rw [heq]
    exact (contDiffOn_det_flowJac hU₀ hΦ_cd).continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) fun _ ↦ ⟨trivial, hx⟩
  by_contra hle
  have hlt : (flowJac Φ t x).det < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne t)
  have hmem : (0 : ℝ) ∈ Set.Icc (flowJac Φ t x).det (flowJac Φ 0 x).det :=
    ⟨hlt.le, hdet0 ▸ zero_le_one⟩
  rcases le_total 0 t with ht | ht
  · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' ht hcont.continuousOn hmem
    exact hne c hc
  · obtain ⟨c, _, hc⟩ := intermediate_value_Icc ht hcont.continuousOn hmem
    exact hne c hc

/-- Metric-weighted Jacobi determinant derivative along a $C^2$ flow on an open set $U_0$:
$\frac{d}{ds}\big|_{s=t} \big(\det D\Phi_s(x) \sqrt{\det G(\Phi_s(x))}\big) =
\det D\Phi_t(x) \sqrt{\det G(\Phi_t(x))} \, (\mathrm{div}_G X)(\Phi_t(x))$. -/
theorem hasDerivAt_det_flowJac_mul_sqrt_det {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Φ : ℝ → (κ → ℝ) → (κ → ℝ)} {X : (κ → ℝ) → (κ → ℝ)} {G : (κ → ℝ) → Matrix κ κ ℝ}
    {U₀ : Set (κ → ℝ)} (hU₀ : IsOpen U₀)
    (hΦ_cd : ContDiffOn ℝ 2 (Function.uncurry Φ) (Set.univ ×ˢ U₀))
    (hX_diff : ∀ y ∈ U₀, DifferentiableAt ℝ X y)
    (hΦ_mem : ∀ t, ∀ x ∈ U₀, Φ t x ∈ U₀)
    (hΦ_ode : ∀ t, ∀ x ∈ U₀, HasDerivAt (fun s ↦ Φ s x) (X (Φ t x)) t)
    (hG_diff : ∀ y ∈ U₀, ∀ μ ν, DifferentiableAt ℝ (fun w ↦ G w μ ν) y)
    (hG_pos : ∀ y ∈ U₀, 0 < (G y).det)
    {t : ℝ} {x : κ → ℝ} (hx : x ∈ U₀) :
    HasDerivAt (fun s ↦ (flowJac Φ s x).det * Real.sqrt (G (Φ s x)).det)
      ((flowJac Φ t x).det * Real.sqrt (G (Φ t x)).det * coordDiv G X (Φ t x)) t := by
  have hy_mem : Φ t x ∈ U₀ := hΦ_mem t x hx
  have hdet_G_diff : DifferentiableAt ℝ (fun w ↦ (G w).det) (Φ t x) := by
    have heq : (fun w ↦ (G w).det) =
        fun w ↦ ∑ σ : Equiv.Perm κ, (Equiv.Perm.sign σ : ℝ) * ∏ j, G w (σ j) j := by
      ext w; rw [Matrix.det_apply]; simp [Units.smul_def]
    rw [heq]
    refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_mul ?_ _
    exact (HasFDerivAt.finsetProd fun j _ ↦
      (hG_diff (Φ t x) hy_mem (σ j) j).hasFDerivAt).differentiableAt
  have hsq_diff : DifferentiableAt ℝ (fun w ↦ Real.sqrt (G w).det) (Φ t x) :=
    (Real.hasDerivAt_sqrt (hG_pos (Φ t x) hy_mem).ne').differentiableAt.comp (Φ t x) hdet_G_diff
  have hsq_flow : HasDerivAt (fun s ↦ Real.sqrt (G (Φ s x)).det)
      (fderiv ℝ (fun w ↦ Real.sqrt (G w).det) (Φ t x) (X (Φ t x))) t := by
    simpa only [Function.comp_def] using
      hsq_diff.hasFDerivAt.comp_hasDerivAt t (hΦ_ode t x hx)
  have hbasis_sum :
      fderiv ℝ (fun w ↦ Real.sqrt (G w).det) (Φ t x) (X (Φ t x)) =
        ∑ k : κ, fderiv ℝ (fun w ↦ Real.sqrt (G w).det) (Φ t x) (Pi.single k 1) * X (Φ t x) k := by
    have hdecomp : X (Φ t x) = ∑ k : κ, X (Φ t x) k • Pi.single k (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hbasis_sum] at hsq_flow
  have hprod := (hasDerivAt_det_flowJac hU₀ hΦ_cd hX_diff hΦ_mem hΦ_ode hx).mul hsq_flow
  have hsq_ne : Real.sqrt (G (Φ t x)).det ≠ 0 :=
    (Real.sqrt_pos.mpr (hG_pos (Φ t x) hy_mem)).ne'
  refine hprod.congr_deriv ?_
  rw [coordDiv_eq_two_terms (hG_diff (Φ t x) hy_mem) (hG_pos (Φ t x) hy_mem)
    (hX_diff (Φ t x) hy_mem)]
  have hdiv_sum :
      (∑ k : κ, (fderiv ℝ (fun w ↦ Real.sqrt (G w).det) (Φ t x) (Pi.single k 1) /
          Real.sqrt (G (Φ t x)).det) * X (Φ t x) k) =
        (∑ k : κ, fderiv ℝ (fun w ↦ Real.sqrt (G w).det) (Φ t x) (Pi.single k 1) *
          X (Φ t x) k) / Real.sqrt (G (Φ t x)).det := by
    simp_rw [div_mul_eq_mul_div, Finset.sum_div]
  rw [hdiv_sum]
  field_simp [hsq_ne]
  ring

end VariationalJacobiCalculus

section EuclideanAndCoordinateLiouville

private theorem injOn_of_flow_group {κ : Type*} {Φ : ℝ → (κ → ℝ) → (κ → ℝ)} {U₀ : Set (κ → ℝ)}
    (hΦ_zero : ∀ x ∈ U₀, Φ 0 x = x)
    (hΦ_add : ∀ s t, ∀ x ∈ U₀, Φ (s + t) x = Φ s (Φ t x)) (t : ℝ) :
    Set.InjOn (Φ t) U₀ := fun x hx y hy hxy ↦ by
  calc x = Φ 0 x := (hΦ_zero x hx).symm
    _ = Φ (-t + t) x := by rw [neg_add_cancel]
    _ = Φ (-t) (Φ t x) := hΦ_add (-t) t x hx
    _ = Φ (-t) (Φ t y) := by rw [hxy]
    _ = Φ (-t + t) y := (hΦ_add (-t) t y hy).symm
    _ = Φ 0 y := by rw [neg_add_cancel]
    _ = y := hΦ_zero y hy

private theorem sqrt_det_contDiffOn {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : (κ → ℝ) → Matrix κ κ ℝ} {U₀ : Set (κ → ℝ)} (hU₀ : IsOpen U₀)
    (hG_cd : ∀ μ ν, ContDiffOn ℝ 1 (fun y ↦ G y μ ν) U₀)
    (hG_pos : ∀ y ∈ U₀, 0 < (G y).det) :
    ContDiffOn ℝ 1 (fun y ↦ Real.sqrt (G y).det) U₀ := by
  have hdet_cd : ContDiffOn ℝ 1 (fun y ↦ (G y).det) U₀ := by
    have heq : (fun y ↦ (G y).det) =
        fun y ↦ ∑ σ : Equiv.Perm κ, (Equiv.Perm.sign σ : ℝ) * ∏ j, G y (σ j) j := by
      ext y; rw [Matrix.det_apply]; simp [Units.smul_def]
    rw [heq]
    refine ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul ?_
    exact contDiffOn_prod fun j _ ↦ hG_cd (σ j) j
  intro y hy
  have hsq_at : ContDiffAt ℝ 1 Real.sqrt (G y).det :=
    (Real.contDiffAt_sqrt (hG_pos y hy).ne' (n := (1 : ℕ∞ω)))
  exact (hsq_at.comp y (hdet_cd.contDiffAt (hU₀.mem_nhds hy))).contDiffWithinAt

/-- **Repaired Riemannian Liouville theorem in coordinates** (`App-Geometry.tex:254-256`, corrected
with the missing volume density factor $\sqrt{\det \tilde{g}}$):
for a $C^2$ flow $\Phi$ of a $C^1$ vector field $X$ on an open coordinate domain $U_0$ with $C^1$
positive-definite metric matrix $G$, for every compactly contained measurable
$S \subseteq K \subseteq U_0$,
$\frac{d}{dt}\big|_{t=t_0} \int_{\Phi_t(S)} \sqrt{\det G(y)}\,dy =
\int_{\Phi_{t_0}(S)} \sqrt{\det G(y)} \, (\mathrm{div}_G X)(y)\,dy$. -/
theorem riemannianCoordLiouville {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Φ : ℝ → (κ → ℝ) → (κ → ℝ)} {X : (κ → ℝ) → (κ → ℝ)} {G : (κ → ℝ) → Matrix κ κ ℝ}
    {U₀ : Set (κ → ℝ)} (hU₀ : IsOpen U₀)
    (hΦ_cd : ContDiffOn ℝ 2 (Function.uncurry Φ) (Set.univ ×ˢ U₀))
    (hX_cd : ContDiffOn ℝ 1 X U₀)
    (hΦ_mem : ∀ t, ∀ x ∈ U₀, Φ t x ∈ U₀)
    (hΦ_zero : ∀ x ∈ U₀, Φ 0 x = x)
    (hΦ_add : ∀ s t, ∀ x ∈ U₀, Φ (s + t) x = Φ s (Φ t x))
    (hΦ_ode : ∀ t, ∀ x ∈ U₀, HasDerivAt (fun s ↦ Φ s x) (X (Φ t x)) t)
    (hG_cd : ∀ μ ν, ContDiffOn ℝ 1 (fun y ↦ G y μ ν) U₀)
    (hG_pos : ∀ y ∈ U₀, 0 < (G y).det)
    {K S : Set (κ → ℝ)} (hK : IsCompact K) (hKU : K ⊆ U₀) (hSK : S ⊆ K) (hS_meas : MeasurableSet S)
    (t₀ : ℝ) :
    HasDerivAt (fun t ↦
        (∫⁻ y in Φ t '' S, ENNReal.ofReal (Real.sqrt (G y).det) ∂volume).toReal)
      (∫ y in Φ t₀ '' S, Real.sqrt (G y).det * coordDiv G X y ∂volume) t₀ := by
  let f : ℝ → (κ → ℝ) → ℝ := fun t x ↦ (flowJac Φ t x).det * Real.sqrt (G (Φ t x)).det
  have hX_diff : ∀ y ∈ U₀, DifferentiableAt ℝ X y := fun y hy ↦
    (hX_cd.contDiffAt (hU₀.mem_nhds hy)).differentiableAt one_ne_zero
  have hG_diff : ∀ y ∈ U₀, ∀ μ ν, DifferentiableAt ℝ (fun w ↦ G w μ ν) y := fun y hy μ ν ↦
    ((hG_cd μ ν).contDiffAt (hU₀.mem_nhds hy)).differentiableAt one_ne_zero
  have hf_cd_univ : ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ K) := by
    have hdet_cd := (contDiffOn_det_flowJac hU₀ hΦ_cd).mono (prod_mono_right hKU)
    have hsq_cd := (sqrt_det_contDiffOn hU₀ hG_cd hG_pos).comp
      ((hΦ_cd.of_le (by norm_num)).mono (prod_mono_right hKU)) fun p hp ↦
        hΦ_mem p.1 p.2 (hKU hp.2)
    exact hdet_cd.mul hsq_cd
  have hf_cd : ContDiffOn ℝ 1 f.uncurry (Metric.ball t₀ 1 ×ˢ K) :=
    hf_cd_univ.mono (prod_mono (subset_univ _) subset_rfl)
  have hS_fin : volume S ≠ ⊤ := ((measure_mono hSK).trans_lt hK.measure_lt_top).ne
  have hf_param := hasFDerivAt_integral_of_contDiffOn (Metric.ball_mem_nhds t₀ one_pos)
    hK hS_fin hSK hf_cd
  have hderiv_raw : HasDerivAt (fun t ↦ ∫ x in S, f t x ∂volume)
      ((∫ x in S, fderiv ℝ (fun s ↦ f s x) t₀ ∂volume) 1) t₀ := hf_param.hasDerivAt
  have hint_fderiv : IntegrableOn (fun x ↦ fderiv ℝ (fun s ↦ f s x) t₀) S volume := by
    have hsq_cd := sqrt_det_contDiffOn hU₀ hG_cd hG_pos
    have hfd_div (k : κ) : ContinuousOn
        (fun y ↦ fderiv ℝ (fun w ↦ Real.sqrt (G w).det * X w k) y) U₀ := by
      have hXk : ContDiffOn ℝ 1 (fun w : κ → ℝ ↦ X w k) U₀ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k).contDiff.comp_contDiffOn
          hX_cd
      exact (hsq_cd.mul hXk).continuousOn_fderiv_of_isOpen hU₀ le_rfl
    have hcoord_cont : ContinuousOn (coordDiv G X) U₀ := by
      have heq : coordDiv G X = fun y ↦ (Real.sqrt (G y).det)⁻¹ *
          ∑ k : κ, fderiv ℝ (fun w ↦ Real.sqrt (G w).det * X w k) y (Pi.single k 1) := by
        ext y; rw [coordDiv_def]
      rw [heq]
      refine (hsq_cd.continuousOn.inv₀ fun y hy ↦
        (Real.sqrt_pos.mpr (hG_pos y hy)).ne').mul ?_
      exact continuousOn_finsetSum Finset.univ fun k _ ↦
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ) : κ → ℝ)).continuous.comp_continuousOn
          (hfd_div k)
    have hf_t0 : ContinuousOn (fun x ↦ f t₀ x) K := by
      have hcd_K : ContDiffOn ℝ 1 (fun x ↦ f t₀ x) K := by
        have heq : (fun x ↦ f t₀ x) = Function.uncurry f ∘ fun x ↦ (t₀, x) := rfl
        rw [heq]
        exact hf_cd_univ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx ↦
          ⟨trivial, hx⟩
      exact hcd_K.continuousOn
    have hΦ_t0 : ContinuousOn (Φ t₀) K :=
      hΦ_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨trivial, hKU hx⟩
    have hsmul_cont : ContinuousOn (fun x ↦
        (f t₀ x * coordDiv G X (Φ t₀ x)) • (1 : ℝ →L[ℝ] ℝ)) K :=
      (hf_t0.mul (hcoord_cont.comp hΦ_t0 fun x hx ↦ hΦ_mem t₀ x (hKU hx))).smul
        continuousOn_const
    have heq : ∀ x ∈ K,
        fderiv ℝ (fun s ↦ f s x) t₀ =
          (f t₀ x * coordDiv G X (Φ t₀ x)) • (1 : ℝ →L[ℝ] ℝ) := by
      intro x hx
      have hd := hasDerivAt_det_flowJac_mul_sqrt_det hU₀ hΦ_cd hX_diff hΦ_mem hΦ_ode hG_diff
        hG_pos (hKU hx) (t := t₀)
      rw [hd.hasFDerivAt.fderiv]
      apply ContinuousLinearMap.ext
      intro r
      simp only [ContinuousLinearMap.toSpanSingleton_apply, one_apply_eq_self,
        smul_apply, smul_eq_mul]
      dsimp only [f]
      ring
    have hcont_K : ContinuousOn (fun x ↦ fderiv ℝ (fun s ↦ f s x) t₀) K :=
      hsmul_cont.congr fun x hx ↦ heq x hx
    exact (hcont_K.integrableOn_compact hK).mono_set hSK
  have hclm_eval : (∫ x in S, fderiv ℝ (fun s ↦ f s x) t₀ ∂volume) 1 =
      ∫ x in S, fderiv ℝ (fun s ↦ f s x) t₀ 1 ∂volume :=
    ContinuousLinearMap.integral_apply hint_fderiv 1
  have hderiv_pt (x : κ → ℝ) (hx : x ∈ S) :
      fderiv ℝ (fun s ↦ f s x) t₀ 1 = f t₀ x * coordDiv G X (Φ t₀ x) := by
    have hd := hasDerivAt_det_flowJac_mul_sqrt_det hU₀ hΦ_cd hX_diff hΦ_mem hΦ_ode hG_diff hG_pos
      (hKU (hSK hx)) (t := t₀)
    rw [hd.hasFDerivAt.fderiv]
    dsimp only [f]
    simp
  have hderiv_int : HasDerivAt (fun t ↦ ∫ x in S, f t x ∂volume)
      (∫ x in S, f t₀ x * coordDiv G X (Φ t₀ x) ∂volume) t₀ := by
    rw [hclm_eval] at hderiv_raw
    exact hderiv_raw.congr_deriv (setIntegral_congr_fun hS_meas fun x hx ↦ hderiv_pt x hx)
  have hΦ_diff : ∀ t, ∀ x ∈ U₀, DifferentiableAt ℝ (Φ t) x := fun t x hx ↦
    ((hΦ_cd.contDiffAt ((isOpen_univ.prod hU₀).mem_nhds ⟨trivial, hx⟩)).differentiableAt
      (by norm_num)).comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)).differentiableAt
  have hvol_eq (t : ℝ) :
      (∫⁻ y in Φ t '' S, ENNReal.ofReal (Real.sqrt (G y).det) ∂volume).toReal =
        ∫ x in S, f t x ∂volume := by
    have hfd_w : ∀ x ∈ S, HasFDerivWithinAt (Φ t) (fderiv ℝ (Φ t) x) S x := fun x hx ↦
      (hΦ_diff t x (hKU (hSK hx))).hasFDerivAt.hasFDerivWithinAt
    have hinj : Set.InjOn (Φ t) S := (injOn_of_flow_group hΦ_zero hΦ_add t).mono (hSK.trans hKU)
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS_meas hfd_w hinj]
    have hcongr : ∫⁻ x in S, ENNReal.ofReal |(fderiv ℝ (Φ t) x).det| *
          ENNReal.ofReal (Real.sqrt (G (Φ t x)).det) ∂volume =
        ∫⁻ x in S, ENNReal.ofReal (f t x) ∂volume := by
      refine setLIntegral_congr_fun hS_meas fun x hx ↦ ?_
      have hpos : 0 < (flowJac Φ t x).det :=
        det_flowJac_pos_of_group hU₀ hΦ_cd hΦ_mem hΦ_zero hΦ_add t (hKU (hSK hx))
      have habs : |(fderiv ℝ (Φ t) x).det| = (flowJac Φ t x).det := by
        rw [← det_flowJac_eq_fderiv_det, abs_of_pos hpos]
      rw [habs, ← ENNReal.ofReal_mul hpos.le]
    have hf_cont_K : ContinuousOn (fun x ↦ f t x) K := by
      have hcd_K : ContDiffOn ℝ 1 (fun x ↦ f t x) K := by
        have heq : (fun x ↦ f t x) = Function.uncurry f ∘ fun x ↦ (t, x) := rfl
        rw [heq]
        exact hf_cd_univ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx ↦
          ⟨trivial, hx⟩
      exact hcd_K.continuousOn
    have hf_int : IntegrableOn (f t) S volume := (hf_cont_K.integrableOn_compact hK).mono_set hSK
    have hf_nn : ∀ x ∈ S, 0 ≤ f t x := fun x hx ↦
      mul_nonneg (det_flowJac_pos_of_group hU₀ hΦ_cd hΦ_mem hΦ_zero hΦ_add t (hKU (hSK hx))).le
        (Real.sqrt_nonneg _)
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hf_int ((ae_restrict_iff' hS_meas).mpr
      (Filter.Eventually.of_forall hf_nn)), ENNReal.toReal_ofReal
      (setIntegral_nonneg hS_meas hf_nn)]
  have hrhs : ∫ y in Φ t₀ '' S, Real.sqrt (G y).det * coordDiv G X y ∂volume =
      ∫ x in S, f t₀ x * coordDiv G X (Φ t₀ x) ∂volume := by
    have hfd_w : ∀ x ∈ S, HasFDerivWithinAt (Φ t₀) (fderiv ℝ (Φ t₀) x) S x := fun x hx ↦
      (hΦ_diff t₀ x (hKU (hSK hx))).hasFDerivAt.hasFDerivWithinAt
    have hinj : Set.InjOn (Φ t₀) S := (injOn_of_flow_group hΦ_zero hΦ_add t₀).mono (hSK.trans hKU)
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS_meas hfd_w hinj]
    refine setIntegral_congr_fun hS_meas fun x hx ↦ ?_
    have hpos : 0 < (flowJac Φ t₀ x).det :=
      det_flowJac_pos_of_group hU₀ hΦ_cd hΦ_mem hΦ_zero hΦ_add t₀ (hKU (hSK hx))
    rw [← det_flowJac_eq_fderiv_det, abs_of_pos hpos, smul_eq_mul, ← mul_assoc]
  rw [hrhs]
  exact hderiv_int.congr_of_eventuallyEq (Filter.Eventually.of_forall hvol_eq)

/-- **Euclidean Liouville's theorem (`eq:liouville-euclidean`, `App-Geometry.tex:205-217`)**:
along a $C^2$ global flow $\Phi$ of $X$ on $\mathbb{R}^\kappa$, for every bounded measurable set
$S$, $\frac{d}{dt}\big|_{t=t_0} \mathrm{vol}(\Phi_t(S)) = \int_{\Phi_{t_0}(S)}
\mathrm{div}\,X(y)\,dy$. -/
theorem eq_liouville_euclidean {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Φ : ℝ → (κ → ℝ) → (κ → ℝ)} {X : (κ → ℝ) → (κ → ℝ)}
    (hΦ_cd : ContDiff ℝ 2 (Function.uncurry Φ)) (hX_cd : ContDiff ℝ 1 X)
    (hΦ_zero : ∀ x, Φ 0 x = x) (hΦ_add : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hΦ_ode : ∀ t x, HasDerivAt (fun s ↦ Φ s x) (X (Φ t x)) t)
    {S : Set (κ → ℝ)} (hS_bdd : Bornology.IsBounded S) (hS_meas : MeasurableSet S) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ (volume (Φ t '' S)).toReal)
      (∫ y in Φ t₀ '' S, euclideanDiv X y ∂volume) t₀ := by
  let G₀ : (κ → ℝ) → Matrix κ κ ℝ := fun _ ↦ (1 : Matrix κ κ ℝ)
  have hX_diff : ∀ y, DifferentiableAt ℝ X y := fun y ↦
    (hX_cd.contDiffAt).differentiableAt one_ne_zero
  have hG_cd : ∀ μ ν, ContDiffOn ℝ 1 (fun y ↦ G₀ y μ ν) Set.univ := fun _ _ ↦ contDiffOn_const
  have hG_pos : ∀ y ∈ (Set.univ : Set (κ → ℝ)), 0 < (G₀ y).det := fun _ _ ↦ by
    simp [G₀]
  have hL := riemannianCoordLiouville isOpen_univ hΦ_cd.contDiffOn hX_cd.contDiffOn
    (fun _ _ _ ↦ trivial) (fun x _ ↦ hΦ_zero x) (fun s t x _ ↦ hΦ_add s t x)
    (fun t x _ ↦ hΦ_ode t x) hG_cd hG_pos hS_bdd.isCompact_closure (subset_univ _)
    subset_closure hS_meas t₀
  have hvol_eq (t : ℝ) :
      (volume (Φ t '' S)).toReal =
        (∫⁻ y in Φ t '' S, ENNReal.ofReal (Real.sqrt (G₀ y).det) ∂volume).toReal := by
    simp [G₀]
  have him_meas : MeasurableSet (Φ t₀ '' S) := by
    have him_eq : Φ t₀ '' S = Φ (-t₀) ⁻¹' S := by
      ext y
      refine ⟨?_, fun hy ↦ ⟨Φ (-t₀) y, hy, ?_⟩⟩
      · rintro ⟨x, hx, rfl⟩
        change Φ (-t₀) (Φ t₀ x) ∈ S
        rwa [← hΦ_add (-t₀) t₀ x, neg_add_cancel, hΦ_zero x]
      · rw [← hΦ_add t₀ (-t₀) y, add_neg_cancel, hΦ_zero y]
    rw [him_eq]
    have hcont : Continuous (Φ (-t₀)) :=
      hΦ_cd.continuous.comp (continuous_const.prodMk continuous_id)
    exact hS_meas.preimage hcont.measurable
  have hrhs_eq :
      (∫ y in Φ t₀ '' S, euclideanDiv X y ∂volume) =
        ∫ y in Φ t₀ '' S, Real.sqrt (G₀ y).det * coordDiv G₀ X y ∂volume := by
    refine setIntegral_congr_fun him_meas fun y _ ↦ ?_
    have hdiv : coordDiv G₀ X y = euclideanDiv X y :=
      coordDiv_const_matrix_eq_euclideanDiv (by simp) X y (hX_diff y)
    simp [G₀, hdiv]
  rw [hrhs_eq]
  exact hL.congr_of_eventuallyEq (Filter.Eventually.of_forall hvol_eq)

/-- Pointwise divergence-free flows preserve coordinate weighted volume without compactness
assumptions on $S$: for every measurable $S \subseteq U_0$,
$\int_{\Phi_t(S)} \sqrt{\det G(y)}\,dy = \int_S \sqrt{\det G(x)}\,dx$. -/
theorem coordDiv_zero_measure_invariant {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Φ : ℝ → (κ → ℝ) → (κ → ℝ)} {X : (κ → ℝ) → (κ → ℝ)} {G : (κ → ℝ) → Matrix κ κ ℝ}
    {U₀ : Set (κ → ℝ)} (hU₀ : IsOpen U₀)
    (hΦ_cd : ContDiffOn ℝ 2 (Function.uncurry Φ) (Set.univ ×ˢ U₀))
    (hX_cd : ContDiffOn ℝ 1 X U₀)
    (hΦ_mem : ∀ t, ∀ x ∈ U₀, Φ t x ∈ U₀)
    (hΦ_zero : ∀ x ∈ U₀, Φ 0 x = x)
    (hΦ_add : ∀ s t, ∀ x ∈ U₀, Φ (s + t) x = Φ s (Φ t x))
    (hΦ_ode : ∀ t, ∀ x ∈ U₀, HasDerivAt (fun s ↦ Φ s x) (X (Φ t x)) t)
    (hG_cd : ∀ μ ν, ContDiffOn ℝ 1 (fun y ↦ G y μ ν) U₀)
    (hG_pos : ∀ y ∈ U₀, 0 < (G y).det)
    (hdiv0 : ∀ y ∈ U₀, coordDiv G X y = 0)
    {S : Set (κ → ℝ)} (hSU : S ⊆ U₀) (hS_meas : MeasurableSet S) (t : ℝ) :
    ∫⁻ y in Φ t '' S, ENNReal.ofReal (Real.sqrt (G y).det) ∂volume =
      ∫⁻ x in S, ENNReal.ofReal (Real.sqrt (G x).det) ∂volume := by
  have hX_diff : ∀ y ∈ U₀, DifferentiableAt ℝ X y := fun y hy ↦
    (hX_cd.contDiffAt (hU₀.mem_nhds hy)).differentiableAt one_ne_zero
  have hG_diff : ∀ y ∈ U₀, ∀ μ ν, DifferentiableAt ℝ (fun w ↦ G w μ ν) y := fun y hy μ ν ↦
    ((hG_cd μ ν).contDiffAt (hU₀.mem_nhds hy)).differentiableAt one_ne_zero
  have hΦ_diff : ∀ x ∈ U₀, DifferentiableAt ℝ (Φ t) x := fun x hx ↦
    ((hΦ_cd.contDiffAt ((isOpen_univ.prod hU₀).mem_nhds ⟨trivial, hx⟩)).differentiableAt
      (by norm_num)).comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)).differentiableAt
  have hconst (x : κ → ℝ) (hx : x ∈ U₀) :
      (flowJac Φ t x).det * Real.sqrt (G (Φ t x)).det = Real.sqrt (G x).det := by
    let ψ : ℝ → ℝ := fun s ↦ (flowJac Φ s x).det * Real.sqrt (G (Φ s x)).det
    have hderiv0 : ∀ s : ℝ, HasDerivAt ψ 0 s := fun s ↦ by
      have hd := hasDerivAt_det_flowJac_mul_sqrt_det hU₀ hΦ_cd hX_diff hΦ_mem hΦ_ode hG_diff hG_pos
        hx (t := s)
      rw [hdiv0 (Φ s x) (hΦ_mem s x hx), mul_zero] at hd
      exact hd
    have hψ := is_const_of_deriv_eq_zero (fun s ↦ (hderiv0 s).differentiableAt)
      (fun s ↦ (hderiv0 s).deriv) t 0
    have hdet0 : (flowJac Φ 0 x).det = 1 := by
      have hev : Φ 0 =ᶠ[𝓝 x] id :=
        Filter.eventually_of_mem (hU₀.mem_nhds hx) fun y hy ↦ hΦ_zero y hy
      rw [flowJac, hev.fderiv_eq, fderiv_id]
      change (LinearMap.toMatrix (Pi.basisFun ℝ κ) (Pi.basisFun ℝ κ) LinearMap.id).det = 1
      rw [LinearMap.toMatrix_id, Matrix.det_one]
    simpa [ψ, hdet0, hΦ_zero x hx] using hψ
  have hfd_w : ∀ x ∈ S, HasFDerivWithinAt (Φ t) (fderiv ℝ (Φ t) x) S x := fun x hx ↦
    (hΦ_diff x (hSU hx)).hasFDerivAt.hasFDerivWithinAt
  have hinj : Set.InjOn (Φ t) S := (injOn_of_flow_group hΦ_zero hΦ_add t).mono hSU
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS_meas hfd_w hinj]
  refine setLIntegral_congr_fun hS_meas fun x hx ↦ ?_
  have hpos : 0 < (flowJac Φ t x).det :=
    det_flowJac_pos_of_group hU₀ hΦ_cd hΦ_mem hΦ_zero hΦ_add t (hSU hx)
  rw [← det_flowJac_eq_fderiv_det, abs_of_pos hpos, ← ENNReal.ofReal_mul hpos.le, hconst x (hSU hx)]

/-- **Conservation of Euclidean volume (`App-Geometry.tex:222-231`)**:
every time-$t$ map of a $C^2$ divergence-free flow on $\mathbb{R}^\kappa$ preserves Lebesgue
measure (`MeasurePreserving`). -/
theorem euclideanDiv_zero_measurePreserving {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Φ : ℝ → (κ → ℝ) → (κ → ℝ)} {X : (κ → ℝ) → (κ → ℝ)}
    (hΦ_cd : ContDiff ℝ 2 (Function.uncurry Φ)) (hX_cd : ContDiff ℝ 1 X)
    (hΦ_zero : ∀ x, Φ 0 x = x) (hΦ_add : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hΦ_ode : ∀ t x, HasDerivAt (fun s ↦ Φ s x) (X (Φ t x)) t)
    (hdiv0 : ∀ y, euclideanDiv X y = 0) (t : ℝ) :
    MeasurePreserving (Φ t) volume volume := by
  let G₀ : (κ → ℝ) → Matrix κ κ ℝ := fun _ ↦ (1 : Matrix κ κ ℝ)
  have hX_diff : ∀ y, DifferentiableAt ℝ X y := fun y ↦
    (hX_cd.contDiffAt).differentiableAt one_ne_zero
  have hG_cd : ∀ μ ν, ContDiffOn ℝ 1 (fun y ↦ G₀ y μ ν) Set.univ := fun _ _ ↦ contDiffOn_const
  have hG_pos : ∀ y ∈ (Set.univ : Set (κ → ℝ)), 0 < (G₀ y).det := fun _ _ ↦ by simp [G₀]
  have hcoord0 : ∀ y ∈ (Set.univ : Set (κ → ℝ)), coordDiv G₀ X y = 0 := fun y _ ↦ by
    rw [coordDiv_const_matrix_eq_euclideanDiv (by simp) X y (hX_diff y), hdiv0 y]
  have hcont : Continuous (Φ t) :=
    hΦ_cd.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨hcont.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hcont.measurable hs]
  let pre := Φ t ⁻¹' s
  have hpre_meas : MeasurableSet pre := hcont.measurable hs
  have him : Φ t '' pre = s := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨Φ (-t) y, ?_, ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
    · change Φ t (Φ (-t) y) ∈ s
      rw [← hΦ_add t (-t) y, add_neg_cancel, hΦ_zero y]
      exact hy
    · rw [← hΦ_add t (-t) y, add_neg_cancel, hΦ_zero y]
  have hinv := coordDiv_zero_measure_invariant isOpen_univ hΦ_cd.contDiffOn hX_cd.contDiffOn
    (fun _ _ _ ↦ trivial) (fun x _ ↦ hΦ_zero x) (fun s t x _ ↦ hΦ_add s t x)
    (fun t x _ ↦ hΦ_ode t x) hG_cd hG_pos hcoord0 (subset_univ pre) hpre_meas t
  simpa only [him, G₀, Matrix.det_one, Real.sqrt_one, ENNReal.ofReal_one, setLIntegral_one,
    Measure.restrict_apply_univ] using hinv.symm

end EuclideanAndCoordinateLiouville

end Papers.arxiv_2405_07224
