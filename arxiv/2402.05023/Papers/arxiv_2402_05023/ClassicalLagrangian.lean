module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Hartl, Conrad Gstöttner, Bernd Kolar,
   Markus Schöberl, "On the Exact Linearization of Minimally Underactuated Configuration Flat
   Lagrangian Systems in Generalized State Representation", arXiv:2402.05023,
   https://arxiv.org/abs/2402.05023, DOI: https://doi.org/10.1016/j.ifacol.2024.10.176. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05023.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Classical Lagrangian Control Systems and Equilibrium Jacobian Structure

This module formalizes Section 3 of `arXiv:2402.05023` on minimally underactuated configuration
flat classical Lagrangian control (LC) systems, deriving the Euler-Lagrange equations of motion from
`MechanicalLagrangian.lagrangian` (`\label{equ_of_motion}` -> `\label{lag_sys_class}`), the
equilibrium characterization `G(q_s) u_s = ∇V(q_s)`, existence and properties of the regular
configuration state transformation `q̄ = g(q)` adapting coordinates to the flat output,
kinematic equilibrium partial-derivative
identities, and the rank bounds of Lemma 1.
Upper bounds `R ≤ 4`, `partial_y1_Fq_eqJet`, and the block Jacobian structure of Lemma 1 are
proved in `ClassicalLagrangianBounds.lean`.

## Main declarations

* **Euler-Lagrange equations and equilibria**:
  `Papers.arxiv_2402_05023.MechanicalLagrangian.partialGradU_lagrangian`,
  `Papers.arxiv_2402_05023.MechanicalLagrangian.partialGradX_lagrangian`,
  `Papers.arxiv_2402_05023.MechanicalLagrangian.hasDerivAt_partialGradU_lagrangian_sub`,
  `Papers.arxiv_2402_05023.MechanicalLagrangian.eulerLagrange_iff_accelField`,
  `Papers.arxiv_2402_05023.MechanicalLagrangian.eulerLagrange_iff_isSolution`,
  `Papers.arxiv_2402_05023.MechanicalLagrangian.metric_mulVec_accelField`,
  `Papers.arxiv_2402_05023.MechanicalLagrangian.isEquilibrium_iff_grad_potential`,
  `Papers.arxiv_2402_05023.MechanicalLagrangian.isEquilibrium_iff_mem_and_grad_potential`,
  `Papers.arxiv_2402_05023.MechanicalLagrangian.isEquilibrium_zero_input_iff`.
* **Regular state transformation and flat parameterization**:
  `Papers.arxiv_2402_05023.ConfigStateTransform`,
  `Papers.arxiv_2402_05023.ConfigStateTransform.FqBar`,
  `Papers.arxiv_2402_05023.ConfigStateTransform.vBar`,
  `Papers.arxiv_2402_05023.ConfigStateTransform.FvBar`,
  `Papers.arxiv_2402_05023.ConfigStateTransform.FqBar_first_components`,
  `Papers.arxiv_2402_05023.ConfigStateTransform.FvBar_first_components`,
  `Papers.arxiv_2402_05023.exists_configStateTransform`.
* **Kinematic equilibrium partial derivatives**:
  `Papers.arxiv_2402_05023.fderiv_Fv_eqJet`,
  `Papers.arxiv_2402_05023.partial_succ_Fv_eqJet`,
  `Papers.arxiv_2402_05023.partial_y0_Fv_eqJet`,
  `Papers.arxiv_2402_05023.partial_y1_Fv_eqJet`,
  `Papers.arxiv_2402_05023.partial_y2_Fv_eqJet`,
  `Papers.arxiv_2402_05023.partial_y3_Fv_eqJet`.
* **Lemma 1 equilibrium Jacobian blocks and rank bounds**:
  `Papers.arxiv_2402_05023.jacFq0`,
  `Papers.arxiv_2402_05023.jacFq2`,
  `Papers.arxiv_2402_05023.classicalStateEqJacobian`,
  `Papers.arxiv_2402_05023.classicalStateEqBlockMatrix`,
  `Papers.arxiv_2402_05023.coordJacobian_flatOutput_mul_jacFq0`,
  `Papers.arxiv_2402_05023.coordJacobian_flatOutput_mul_jacFq2`,
  `Papers.arxiv_2402_05023.lem_1_rank_y`,
  `Papers.arxiv_2402_05023.lem_1_rank_y2`.

## Source correspondence

Corresponds to `main.tex`, Section 3:
* Equations and:
  `MechanicalLagrangian.eulerLagrange_iff_accelField`,
  `MechanicalLagrangian.eulerLagrange_iff_isSolution`,
  `MechanicalLagrangian.metric_mulVec_accelField`,
  `MechanicalLagrangian.isEquilibrium_iff_grad_potential`.
* Equations and:
  `ConfigStateTransform`, `exists_configStateTransform`,
  `ConfigStateTransform.FqBar_first_components`,
  `ConfigStateTransform.FvBar_first_components`.
* Kinematic partial-derivative equations:
  `partial_y0_Fv_eqJet`, `partial_y1_Fv_eqJet`, `partial_y2_Fv_eqJet`, `partial_y3_Fv_eqJet`.
* Lemma 1 rank equations:
  `lem_1_rank_y`, `lem_1_rank_y2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05023

open Filter Set Topology
open scoped ContDiff Matrix

/-! ### 1. Euler-Lagrange Equations and Classical Equilibrium Characterization -/

section ClassicalDynamics

/-- Multiplying the classical acceleration vector field `f(q, v, u)` by the Riemannian metric
`g(q)` recovers the Euler-Lagrange force balance `G(q) u - C(q, v) v - ∇V(q)` on `L.domain`. -/
theorem MechanicalLagrangian.metric_mulVec_accelField {p m : ℕ} (L : MechanicalLagrangian p m)
    {q : Fin p → ℝ} (hq : q ∈ L.domain) (v : Fin p → ℝ) (u : Fin m → ℝ) :
    L.metric q *ᵥ L.accelField q v u =
      L.inputMatrix q *ᵥ u - L.coriolisVec q v - AdjointSensitivity.coordGrad L.potential q := by
  have hdet : IsUnit (L.metric q).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (L.isUnit_metric hq)
  rw [MechanicalLagrangian.accelField_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Generalized momentum `∂L / ∂v = g(q) v` obtained by differentiating
`MechanicalLagrangian.lagrangian` with respect to velocity `v`. -/
theorem MechanicalLagrangian.partialGradU_lagrangian {p m : ℕ} (L : MechanicalLagrangian p m)
    {q : Fin p → ℝ} (hq : q ∈ L.domain) (v : Fin p → ℝ) :
    AdjointSensitivity.partialGradU L.lagrangian q v = L.metric q *ᵥ v := by
  have hsym : ∀ k l : Fin p, L.metric q l k = L.metric q k l := fun k l ↦ by
    simpa using (L.posDef_metric q hq).isHermitian.apply k l
  ext i
  rw [AdjointSensitivity.partialGradU_apply]
  let π : Fin p → (Fin p → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) k
  have hL_eq : (fun v' : Fin p → ℝ ↦ L.lagrangian q v') =
      fun v' ↦ (1 / 2 : ℝ) * ∑ k : Fin p, ∑ l : Fin p, L.metric q k l * v' k * v' l -
        L.potential q := by
    ext v'
    simp only [MechanicalLagrangian.lagrangian_def, MechanicalLagrangian.kineticEnergy_def,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hterm : ∀ k l : Fin p,
      HasFDerivAt (fun v' : Fin p → ℝ ↦ L.metric q k l * v' k * v' l)
        ((L.metric q k l * v l) • π k + (L.metric q k l * v k) • π l) v := fun k l ↦ by
    have hmul : HasFDerivAt (fun v' : Fin p → ℝ ↦ (L.metric q k l * v' k) * v' l)
        ((L.metric q k l * v k) • π l + v l • (L.metric q k l • π k)) v := by
      have h1 := ((π k).hasFDerivAt (x := v)).const_mul (L.metric q k l)
      have h2 := (π l).hasFDerivAt (x := v)
      exact h1.mul h2
    refine hmul.congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul, π]
    ring
  have hsum : HasFDerivAt
      (fun v' : Fin p → ℝ ↦
        (1 / 2 : ℝ) * ∑ k : Fin p, ∑ l : Fin p, L.metric q k l * v' k * v' l - L.potential q)
      ((1 / 2 : ℝ) • ∑ k : Fin p, ∑ l : Fin p,
        ((L.metric q k l * v l) • π k + (L.metric q k l * v k) • π l)) v :=
    ((HasFDerivAt.fun_sum fun k _ ↦ HasFDerivAt.fun_sum fun l _ ↦ hterm k l).const_mul
      (1 / 2 : ℝ)).sub_const (L.potential q)
  rw [hL_eq, hsum.fderiv]
  simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, π,
    Pi.single_apply]
  have hsplit : (∑ k : Fin p, ∑ l : Fin p,
      (L.metric q k l * v l * (if k = i then (1 : ℝ) else 0) +
       L.metric q k l * v k * (if l = i then (1 : ℝ) else 0))) =
      ∑ k : Fin p, L.metric q i k * v k + ∑ k : Fin p, L.metric q i k * v k := by
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [hsym k i]
      · intro l _ hli; simp [hli]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hsplit]
  simp only [Matrix.mulVec, dotProduct]
  ring

/-- Configuration gradient `∂L / ∂q` of `MechanicalLagrangian.lagrangian` on `L.domain`. -/
theorem MechanicalLagrangian.partialGradX_lagrangian {p m : ℕ} (L : MechanicalLagrangian p m)
    {q : Fin p → ℝ} (hq : q ∈ L.domain) (v : Fin p → ℝ) (i : Fin p) :
    AdjointSensitivity.partialGradX L.lagrangian q v i =
      (1 / 2 : ℝ) * ∑ k : Fin p, ∑ l : Fin p,
        AdjointSensitivity.coordGrad (fun q' ↦ L.metric q' k l) q i * v k * v l -
      AdjointSensitivity.coordGrad L.potential q i := by
  rw [AdjointSensitivity.partialGradX_apply, AdjointSensitivity.coordGrad_apply]
  have hL_eq : (fun q' : Fin p → ℝ ↦ L.lagrangian q' v) =
      fun q' ↦ (1 / 2 : ℝ) * ∑ k : Fin p, ∑ l : Fin p, L.metric q' k l * v k * v l -
        L.potential q' := by
    ext q'
    simp only [MechanicalLagrangian.lagrangian_def, MechanicalLagrangian.kineticEnergy_def,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hM : ∀ k l : Fin p, DifferentiableAt ℝ (fun q' ↦ L.metric q' k l) q := fun k l ↦
    ((L.smooth_metric k l).differentiableOn (by simp) q hq).differentiableAt
      (L.isOpen_domain.mem_nhds hq)
  have hV : DifferentiableAt ℝ L.potential q :=
    (L.smooth_potential.differentiableOn (by simp) q hq).differentiableAt
      (L.isOpen_domain.mem_nhds hq)
  have hterm : ∀ k l : Fin p,
      HasFDerivAt (fun q' ↦ L.metric q' k l * v k * v l)
        ((v k * v l) • fderiv ℝ (fun q' ↦ L.metric q' k l) q) q := fun k l ↦ by
    have h1 := (((hM k l).hasFDerivAt.mul_const (v k)).mul_const (v l))
    refine h1.congr_fderiv ?_
    ext w
    simp only [smul_apply, smul_eq_mul]
    ring
  have hsum : HasFDerivAt
      (fun q' ↦ (1 / 2 : ℝ) * ∑ k : Fin p, ∑ l : Fin p, L.metric q' k l * v k * v l -
        L.potential q')
      ((1 / 2 : ℝ) • (∑ k : Fin p, ∑ l : Fin p,
        (v k * v l) • fderiv ℝ (fun q' ↦ L.metric q' k l) q) -
        fderiv ℝ L.potential q) q :=
    ((HasFDerivAt.fun_sum fun k _ ↦ HasFDerivAt.fun_sum fun l _ ↦ hterm k l).const_mul
      (1 / 2 : ℝ)).sub hV.hasFDerivAt
  rw [hL_eq, hsum.fderiv]
  simp only [sub_apply, smul_apply, sum_apply, smul_eq_mul, AdjointSensitivity.coordGrad_apply]
  congr 1
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private lemma hasDerivAt_pi_of {p : ℕ} {f : ℝ → Fin p → ℝ} {f' : Fin p → ℝ} {t : ℝ}
    (hf : ∀ i : Fin p, HasDerivAt (fun s ↦ f s i) (f' i) t) : HasDerivAt f f' t := by
  have hfd : HasFDerivAt f
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i)) t :=
    hasFDerivAt_pi.mpr fun i ↦ (hasDerivAt_iff_hasFDerivAt.mp (hf i))
  exact hfd.hasDerivAt.congr_deriv (by ext i; simp)

private lemma hasDerivAt_comp_proj {p : ℕ} {f : ℝ → Fin p → ℝ} {f' : Fin p → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (i : Fin p) : HasDerivAt (fun s ↦ f s i) (f' i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
    t hf

/-- Along any `C^2` curve `q` taking values in `L.domain` near `t`, the Euler-Lagrange
expression `d/dt (∂L/∂q̇^i) - ∂L/∂q^i` matches `(g(q) q̈ + C(q, q̇) + ∇V(q))_i`
(`\label{equ_of_motion}` -> `\label{lag_sys_class}`). -/
theorem MechanicalLagrangian.hasDerivAt_partialGradU_lagrangian_sub
    {p m : ℕ} (L : MechanicalLagrangian p m) {q : ℝ → Fin p → ℝ} {t : ℝ}
    (hq_mem : q t ∈ L.domain) (hq_cd : ContDiffAt ℝ 2 q t) (i : Fin p) :
    HasDerivAt (fun s ↦ AdjointSensitivity.partialGradU L.lagrangian (q s) (deriv q s) i)
      ((L.metric (q t) *ᵥ deriv (deriv q) t + L.coriolisVec (q t) (deriv q t) +
        AdjointSensitivity.coordGrad L.potential (q t)) i +
        AdjointSensitivity.partialGradX L.lagrangian (q t) (deriv q t) i) t := by
  have hq_diff : DifferentiableAt ℝ q t := hq_cd.differentiableAt (by decide)
  have hq_cont : ContinuousAt q t := hq_diff.continuousAt
  have hdq_cd : ContDiffAt ℝ 1 (deriv q) t := by
    have hfd : ContDiffAt ℝ 1 (fun s ↦ fderiv ℝ q s 1) t :=
      (hq_cd.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).clm_apply contDiffAt_const
    have heq : deriv q = fun s ↦ fderiv ℝ q s 1 := funext fun _ ↦ rfl
    rwa [heq]
  have hdq_diff : DifferentiableAt ℝ (deriv q) t := hdq_cd.differentiableAt (by decide)
  have hev : (fun s ↦ AdjointSensitivity.partialGradU L.lagrangian (q s) (deriv q s) i) =ᶠ[𝓝 t]
      fun s ↦ ∑ k : Fin p, L.metric (q s) i k * deriv q s k := by
    filter_upwards [hq_cont.preimage_mem_nhds (L.isOpen_domain.mem_nhds hq_mem)] with s hs
    rw [L.partialGradU_lagrangian hs (deriv q s), Matrix.mulVec, dotProduct]
  have hterm : ∀ k : Fin p,
      HasDerivAt (fun s ↦ L.metric (q s) i k * deriv q s k)
        ((AdjointSensitivity.coordGrad (fun q' ↦ L.metric q' i k) (q t) ⬝ᵥ deriv q t) *
          deriv q t k + L.metric (q t) i k * deriv (deriv q) t k) t := fun k ↦ by
    have hMik_diff : DifferentiableAt ℝ (fun q' ↦ L.metric q' i k) (q t) :=
      ((L.smooth_metric i k).differentiableOn (by simp) (q t) hq_mem).differentiableAt
        (L.isOpen_domain.mem_nhds hq_mem)
    have hMik_t : HasDerivAt (fun s ↦ L.metric (q s) i k)
        (AdjointSensitivity.coordGrad (fun q' ↦ L.metric q' i k) (q t) ⬝ᵥ deriv q t) t := by
      have hc := hMik_diff.hasFDerivAt.comp_hasDerivAt t hq_diff.hasDerivAt
      rwa [AdjointSensitivity.fderiv_eq_dotProduct_coordGrad] at hc
    have hvk_t : HasDerivAt (fun s ↦ deriv q s k) (deriv (deriv q) t k) t :=
      hasDerivAt_comp_proj hdq_diff.hasDerivAt k
    exact hMik_t.mul hvk_t
  have hsum : HasDerivAt (fun s ↦ ∑ k : Fin p, L.metric (q s) i k * deriv q s k)
      (∑ k : Fin p,
        ((AdjointSensitivity.coordGrad (fun q' ↦ L.metric q' i k) (q t) ⬝ᵥ deriv q t) *
          deriv q t k + L.metric (q t) i k * deriv (deriv q) t k)) t :=
    HasDerivAt.fun_sum fun k _ ↦ hterm k
  refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [Pi.add_apply, Pi.add_apply, L.partialGradX_lagrangian hq_mem (deriv q t) i,
    L.coriolisVec_apply]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, Finset.sum_mul]
  have hcor : (∑ k : Fin p, ∑ l : Fin p,
        AdjointSensitivity.coordGrad (fun q' ↦ L.metric q' i k) (q t) l *
          deriv q t l * deriv q t k) =
      (∑ k : Fin p, ∑ l : Fin p,
        (AdjointSensitivity.coordGrad (fun q' ↦ L.metric q' i k) (q t) l -
          (1 / 2 : ℝ) * AdjointSensitivity.coordGrad (fun q' ↦ L.metric q' k l) (q t) i) *
          deriv q t k * deriv q t l) +
      (1 / 2 : ℝ) * ∑ k : Fin p, ∑ l : Fin p,
        AdjointSensitivity.coordGrad (fun q' ↦ L.metric q' k l) (q t) i *
          deriv q t k * deriv q t l := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  linarith

/-- Pointwise equivalence between the Euler-Lagrange equation and
the acceleration ODE `q̈(t) = f(q(t), q̇(t), u)`. -/
theorem MechanicalLagrangian.eulerLagrange_iff_accelField {p m : ℕ}
    (L : MechanicalLagrangian p m) {q : ℝ → Fin p → ℝ} {t : ℝ}
    (hq_mem : q t ∈ L.domain) (hq_cd : ContDiffAt ℝ 2 q t) (u : Fin m → ℝ) :
    (∀ i : Fin p,
      deriv (fun s ↦ AdjointSensitivity.partialGradU L.lagrangian (q s) (deriv q s) i) t -
        AdjointSensitivity.partialGradX L.lagrangian (q t) (deriv q t) i =
      (L.inputMatrix (q t) *ᵥ u) i) ↔
    deriv (deriv q) t = L.accelField (q t) (deriv q t) u := by
  have hder : ∀ i : Fin p,
      deriv (fun s ↦ AdjointSensitivity.partialGradU L.lagrangian (q s) (deriv q s) i) t -
        AdjointSensitivity.partialGradX L.lagrangian (q t) (deriv q t) i =
      (L.metric (q t) *ᵥ deriv (deriv q) t + L.coriolisVec (q t) (deriv q t) +
        AdjointSensitivity.coordGrad L.potential (q t)) i := fun i ↦ by
    rw [(L.hasDerivAt_partialGradU_lagrangian_sub hq_mem hq_cd i).deriv]
    ring
  simp_rw [hder]
  have hunit := L.isUnit_metric hq_mem
  constructor
  · intro hel
    apply Matrix.mulVec_injective_of_isUnit hunit
    rw [L.metric_mulVec_accelField hq_mem]
    ext i
    have hi := hel i
    simp only [Pi.add_apply] at hi
    simp only [Pi.sub_apply]
    linarith
  · intro hacc i
    rw [hacc, L.metric_mulVec_accelField hq_mem]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

private lemma mechStatePair_lt {p : ℕ} (q v : Fin p → ℝ) {idx : Fin (2 * p)} (h : idx.1 < p) :
    mechStatePair q v idx = q ⟨idx.1, h⟩ := dite_eq_left h

private lemma mechStatePair_ge {p : ℕ} (q v : Fin p → ℝ) {idx : Fin (2 * p)} (h : ¬ idx.1 < p) :
    mechStatePair q v idx = v ⟨idx.1 - p, by omega⟩ := dite_eq_right h

/-- Trajectory equivalence between the Euler-Lagrange equations and
solutions of `L.toGeneralizedDynamics` on any time set `I`. -/
theorem MechanicalLagrangian.eulerLagrange_iff_isSolution {p m : ℕ}
    (L : MechanicalLagrangian p m) {I : Set ℝ} {q : ℝ → Fin p → ℝ} {u : ℝ → Fin m → ℝ}
    (hq_mem : ∀ t ∈ I, q t ∈ L.domain) (hq_cd : ∀ t ∈ I, ContDiffAt ℝ 2 q t) :
    L.toGeneralizedDynamics.IsSolution I (fun t ↦ mechStatePair (q t) (deriv q t)) u ↔
      ∀ t ∈ I, ∀ i : Fin p,
        deriv (fun s ↦ AdjointSensitivity.partialGradU L.lagrangian (q s) (deriv q s) i) t -
          AdjointSensitivity.partialGradX L.lagrangian (q t) (deriv q t) i =
        (L.inputMatrix (q t) *ᵥ u t) i := by
  constructor
  · intro hsol t ht
    rw [L.eulerLagrange_iff_accelField (hq_mem t ht) (hq_cd t ht) (u t)]
    have hxt := (hsol t ht).2
    have hv_t : HasDerivAt (deriv q) (L.accelField (q t) (deriv q t) (u t)) t := by
      refine hasDerivAt_pi_of fun i ↦ ?_
      have hcomp := hasDerivAt_comp_proj hxt ⟨p + i.1, by omega⟩
      have hfn : (fun s ↦ mechStatePair (q s) (deriv q s) ⟨p + i.1, by omega⟩) =
          fun s ↦ deriv q s i :=
        funext fun s ↦ congr_fun (mechVPart_mechStatePair (q s) (deriv q s)) i
      have hrhs : L.toGeneralizedDynamics.rhs (mechStatePair (q t) (deriv q t))
          (jetEval 0 L.toGeneralizedDynamics.B u t) ⟨p + i.1, by omega⟩ =
          L.accelField (q t) (deriv q t) (u t) i := by
        have hdyn := L.toGeneralizedDynamics_rhs (mechStatePair (q t) (deriv q t))
          (jetEval 0 L.toGeneralizedDynamics.B u t)
        have h1 := congrArg (fun z ↦ z ⟨p + i.1, by omega⟩) hdyn
        rw [mechQPart_mechStatePair, mechVPart_mechStatePair] at h1
        have hu_eq : (fun j : Fin m ↦
            jetEval 0 L.toGeneralizedDynamics.B u t ⟨j, ⟨0, le_rfl, le_rfl⟩⟩) = u t := by
          ext j
          have hB : L.toGeneralizedDynamics.B j = 0 := congr_fun L.toGeneralizedDynamics_B j
          rw [jetEval_apply (hαA := le_rfl) (hαB := by simp [hB]), iteratedDeriv_zero]
        have h2 := congrArg (fun u' ↦ mechStatePair (deriv q t)
            (L.accelField (q t) (deriv q t) u') ⟨p + i.1, by omega⟩) hu_eq
        have h3 : mechStatePair (deriv q t) (L.accelField (q t) (deriv q t) (u t))
            ⟨p + i.1, by omega⟩ = L.accelField (q t) (deriv q t) (u t) i :=
          congr_fun (mechVPart_mechStatePair (deriv q t) (L.accelField (q t) (deriv q t) (u t))) i
        exact h1.trans (h2.trans h3)
      rw [hfn, hrhs] at hcomp
      exact hcomp
    exact hv_t.deriv
  · intro hel t ht
    have hacc := (L.eulerLagrange_iff_accelField (hq_mem t ht) (hq_cd t ht) (u t)).mp (hel t ht)
    refine ⟨?_, ?_⟩
    · simp only [L.toGeneralizedDynamics_domain, Set.mem_ofPred_eq, mechQPart_mechStatePair]
      exact hq_mem t ht
    · have hq_d : HasDerivAt q (deriv q t) t :=
        ((hq_cd t ht).differentiableAt (by decide)).hasDerivAt
      have hdq_cd : ContDiffAt ℝ 1 (deriv q) t := by
        have hfd : ContDiffAt ℝ 1 (fun s ↦ fderiv ℝ q s 1) t :=
          ((hq_cd t ht).fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).clm_apply contDiffAt_const
        have heq : deriv q = fun s ↦ fderiv ℝ q s 1 := funext fun _ ↦ rfl
        rwa [heq]
      have hdq_d : HasDerivAt (deriv q) (L.accelField (q t) (deriv q t) (u t)) t := by
        rw [← hacc]
        exact (hdq_cd.differentiableAt (by decide)).hasDerivAt
      refine hasDerivAt_pi_of fun idx ↦ ?_
      have hdyn := L.toGeneralizedDynamics_rhs (mechStatePair (q t) (deriv q t))
        (jetEval 0 L.toGeneralizedDynamics.B u t)
      have hdyn_idx := congrArg (fun z ↦ z idx) hdyn
      rw [mechQPart_mechStatePair, mechVPart_mechStatePair] at hdyn_idx
      have hu_eq : (fun j : Fin m ↦
          jetEval 0 L.toGeneralizedDynamics.B u t ⟨j, ⟨0, le_rfl, le_rfl⟩⟩) = u t := by
        ext j
        have hB : L.toGeneralizedDynamics.B j = 0 := congr_fun L.toGeneralizedDynamics_B j
        rw [jetEval_apply (hαA := le_rfl) (hαB := by simp [hB]), iteratedDeriv_zero]
      have hdyn_u := hdyn_idx.trans (congrArg (fun u' ↦
        mechStatePair (deriv q t) (L.accelField (q t) (deriv q t) u') idx) hu_eq)
      rw [hdyn_u]
      by_cases hidx : idx.1 < p
      · have hfn : (fun s ↦ mechStatePair (q s) (deriv q s) idx) =
            fun s ↦ q s ⟨idx.1, hidx⟩ := funext fun s ↦ mechStatePair_lt _ _ hidx
        rw [hfn, mechStatePair_lt _ _ hidx]
        exact hasDerivAt_comp_proj hq_d ⟨idx.1, hidx⟩
      · have hfn : (fun s ↦ mechStatePair (q s) (deriv q s) idx) =
            fun s ↦ deriv q s ⟨idx.1 - p, by omega⟩ :=
          funext fun s ↦ mechStatePair_ge _ _ hidx
        rw [hfn, mechStatePair_ge _ _ hidx]
        exact hasDerivAt_comp_proj hdq_d ⟨idx.1 - p, by omega⟩

/-- An input-configuration pair `(q_s, u_s)` with `q_s ∈ L.domain` is an equilibrium `(q_s, 0, u_s)`
of the classical Lagrangian system if and only if `G(q_s) u_s = ∇V(q_s)`. -/
theorem MechanicalLagrangian.isEquilibrium_iff_grad_potential {p m : ℕ}
    (L : MechanicalLagrangian p m) {qs : Fin p → ℝ} (hqs : qs ∈ L.domain) (us : Fin m → ℝ) :
    L.IsEquilibrium qs us ↔
      L.inputMatrix qs *ᵥ us = AdjointSensitivity.coordGrad L.potential qs := by
  rw [MechanicalLagrangian.isEquilibrium_iff, and_iff_right hqs]
  constructor
  · intro hacc
    have hmul := L.metric_mulVec_accelField hqs 0 us
    rw [hacc, Matrix.mulVec_zero, MechanicalLagrangian.coriolisVec_zero, sub_zero] at hmul
    exact sub_eq_zero.mp hmul.symm
  · intro heq
    rw [MechanicalLagrangian.accelField_def, MechanicalLagrangian.coriolisVec_zero, sub_zero,
      heq, sub_self, Matrix.mulVec_zero]

/-- Global equilibrium characterization without a prior domain hypothesis: `(q_s, 0, u_s)` is an
equilibrium if and only if `q_s ∈ L.domain` and `G(q_s) u_s = ∇V(q_s)`. -/
theorem MechanicalLagrangian.isEquilibrium_iff_mem_and_grad_potential {p m : ℕ}
    (L : MechanicalLagrangian p m) (qs : Fin p → ℝ) (us : Fin m → ℝ) :
    L.IsEquilibrium qs us ↔
      qs ∈ L.domain ∧ L.inputMatrix qs *ᵥ us = AdjointSensitivity.coordGrad L.potential qs := by
  constructor
  · intro h
    exact ⟨h.1, (L.isEquilibrium_iff_grad_potential h.1 us).mp h⟩
  · rintro ⟨hqs, heq⟩
    exact (L.isEquilibrium_iff_grad_potential hqs us).mpr heq

/-- Under zero control input `u_s = 0`, `(q_s, 0, 0)` on `L.domain` is an equilibrium if and only
if `q_s` is a critical point of the potential energy `V`. -/
theorem MechanicalLagrangian.isEquilibrium_zero_input_iff {p m : ℕ}
    (L : MechanicalLagrangian p m) {qs : Fin p → ℝ} (hqs : qs ∈ L.domain) :
    L.IsEquilibrium qs 0 ↔ AdjointSensitivity.coordGrad L.potential qs = 0 := by
  rw [L.isEquilibrium_iff_grad_potential hqs 0, Matrix.mulVec_zero, eq_comm]

end ClassicalDynamics

/-! ### 2. Multi-Index Jet Bounds and Regular State Transformation -/

section StateTransformation

/-- For a configuration flat classical LC system, order `0` lies in `[0, R - 2]`. -/
lemma ConfigFlatClassicalLC.zero_le_R_sub_two {p : ℕ} (C : ConfigFlatClassicalLC p)
    (j : Fin (p - 1)) : (0 : ℤ) ≤ (C.R - MultiIndex.const (p - 1) 2) j := by
  have h := C.two_le_R j; simp only [MultiIndex.const_apply, Pi.sub_apply] at h ⊢; omega

/-- For a configuration flat classical LC system, order `0` lies in `[0, R - 1]`. -/
lemma ConfigFlatClassicalLC.zero_le_R_sub_one {p : ℕ} (C : ConfigFlatClassicalLC p)
    (j : Fin (p - 1)) : (0 : ℤ) ≤ (C.R - MultiIndex.const (p - 1) 1) j := by
  have h := C.two_le_R j; simp only [MultiIndex.const_apply, Pi.sub_apply] at h ⊢; omega

/-- For a configuration flat classical LC system, order `1` lies in `[0, R - 1]`. -/
lemma ConfigFlatClassicalLC.one_le_R_sub_one {p : ℕ} (C : ConfigFlatClassicalLC p)
    (j : Fin (p - 1)) : (1 : ℤ) ≤ (C.R - MultiIndex.const (p - 1) 1) j := by
  have h := C.two_le_R j; simp only [MultiIndex.const_apply, Pi.sub_apply] at h ⊢; omega

/-- Multi-index inequality `R - 1 ≤ (R - 2) + 1`. -/
lemma ConfigFlatClassicalLC.R_sub_one_le_R_sub_two_add_one {p : ℕ}
    (C : ConfigFlatClassicalLC p) :
    C.R - MultiIndex.const (p - 1) 1 ≤
      (C.R - MultiIndex.const (p - 1) 2) + MultiIndex.const (p - 1) 1 :=
  Pi.le_def.mpr fun j ↦ by simp only [Pi.add_apply, Pi.sub_apply, MultiIndex.const_apply]; omega

/-- Multi-index inequality `R - 2 ≤ R - 1`. -/
lemma ConfigFlatClassicalLC.R_sub_two_le_R_sub_one {p : ℕ} (C : ConfigFlatClassicalLC p) :
    C.R - MultiIndex.const (p - 1) 2 ≤ C.R - MultiIndex.const (p - 1) 1 :=
  Pi.le_def.mpr fun j ↦ by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega

/-- Regular configuration coordinate transformation `q̄ = g(q)` extending
the configuration flat output `y = φ(q)` (`g^j(q) = φ^j(q)` for `j = 1, ..., p - 1`) with
invertible Jacobian at the equilibrium configuration `q_s = F_q(y_s)`. -/
structure ConfigStateTransform {p : ℕ} (C : ConfigFlatClassicalLC p) where
  /-- Smooth diffeomorphic coordinate map `g : ℝ^p → ℝ^p` defined on `C.mech.domain`. -/
  toFun : (Fin p → ℝ) → (Fin p → ℝ)
  /-- Smoothness (`C^∞`) of `g` on `C.mech.domain`. -/
  smooth_toFun : ContDiffOn ℝ ∞ toFun C.mech.domain
  /-- First `p - 1` components agree with the configuration flat output `φ(q)`. -/
  first_components : ∀ q ∈ C.mech.domain, ∀ (j : Fin (p - 1)),
    toFun q (Fin.castLT j (by have := C.two_le_p; omega)) = C.flatOutput q j
  /-- Regularity (invertibility of the Jacobian `∂_q g`) at the equilibrium configuration `q_s`. -/
  isUnit_jacobian_eq :
    IsUnit (AdjointSensitivity.coordJacobian toFun
      (C.Fq (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys)))

/-- Transformed configuration parameterization `F_{q̄} = g ∘ F_q`. -/
@[expose] def ConfigStateTransform.FqBar {p : ℕ} {C : ConfigFlatClassicalLC p}
    (T : ConfigStateTransform C) :
    JetSpace 0 (C.R - MultiIndex.const (p - 1) 2) → (Fin p → ℝ) :=
  T.toFun ∘ C.Fq

lemma ConfigStateTransform.FqBar_def {p : ℕ} {C : ConfigFlatClassicalLC p}
    (T : ConfigStateTransform C) : T.FqBar = T.toFun ∘ C.Fq := rfl

@[simp, grind =] lemma ConfigStateTransform.FqBar_apply {p : ℕ} {C : ConfigFlatClassicalLC p}
    (T : ConfigStateTransform C) (Y : JetSpace 0 (C.R - MultiIndex.const (p - 1) 2)) :
    T.FqBar Y = T.toFun (C.Fq Y) := rfl

/-- Transformed velocity map `v̄(q, v) = ∂_q g(q) v`. -/
@[expose] noncomputable def ConfigStateTransform.vBar {p : ℕ} {C : ConfigFlatClassicalLC p}
    (T : ConfigStateTransform C) (q v : Fin p → ℝ) : Fin p → ℝ :=
  AdjointSensitivity.coordJacobian T.toFun q *ᵥ v

lemma ConfigStateTransform.vBar_def {p : ℕ} {C : ConfigFlatClassicalLC p}
    (T : ConfigStateTransform C) (q v : Fin p → ℝ) :
    T.vBar q v = AdjointSensitivity.coordJacobian T.toFun q *ᵥ v := rfl

@[simp, grind =] lemma ConfigStateTransform.vBar_apply {p : ℕ} {C : ConfigFlatClassicalLC p}
    (T : ConfigStateTransform C) (q v : Fin p → ℝ) :
    T.vBar q v = AdjointSensitivity.coordJacobian T.toFun q *ᵥ v := rfl

/-- Transformed velocity parameterization `F_{v̄}(Y) = ∂_q g(F_q(Y)) F_v(Y)`. -/
@[expose] noncomputable def ConfigStateTransform.FvBar {p : ℕ} {C : ConfigFlatClassicalLC p}
    (T : ConfigStateTransform C) (Y : JetSpace 0 (C.R - MultiIndex.const (p - 1) 1)) :
    Fin p → ℝ :=
  T.vBar (C.Fq (jetRestrict le_rfl C.R_sub_two_le_R_sub_one Y)) (C.Fv Y)

lemma ConfigStateTransform.FvBar_def {p : ℕ} {C : ConfigFlatClassicalLC p}
    (T : ConfigStateTransform C) (Y : JetSpace 0 (C.R - MultiIndex.const (p - 1) 1)) :
    T.FvBar Y = T.vBar (C.Fq (jetRestrict le_rfl C.R_sub_two_le_R_sub_one Y)) (C.Fv Y) := rfl

@[simp, grind =] lemma ConfigStateTransform.FvBar_apply {p : ℕ} {C : ConfigFlatClassicalLC p}
    (T : ConfigStateTransform C) (Y : JetSpace 0 (C.R - MultiIndex.const (p - 1) 1)) :
    T.FvBar Y = T.vBar (C.Fq (jetRestrict le_rfl C.R_sub_two_le_R_sub_one Y)) (C.Fv Y) := rfl

/-- First `p - 1` components of the transformed configuration parameterization: `q̄^j = y^j` for
`j = 1, ..., p - 1` throughout `C.domFq`. -/
theorem ConfigStateTransform.FqBar_first_components {p : ℕ} {C : ConfigFlatClassicalLC p}
    (T : ConfigStateTransform C) {Y : JetSpace 0 (C.R - MultiIndex.const (p - 1) 2)}
    (hY : Y ∈ C.domFq) (j : Fin (p - 1)) :
    T.FqBar Y (Fin.castLT j (by have := C.two_le_p; omega)) =
      Y ⟨j, ⟨0, le_rfl, C.zero_le_R_sub_two j⟩⟩ := by
  rw [ConfigStateTransform.FqBar_apply,
    T.first_components (C.Fq Y) (C.mem_domain_Fq Y hY) j]
  exact congr_fun (C.flatOutput_Fq Y hY) j

/-- First `p - 1` components of the transformed velocity parameterization: `v̄^j = y^j_{[1]}`
for `j = 1, ..., p - 1` throughout `C.domFv`. -/
theorem ConfigStateTransform.FvBar_first_components {p : ℕ} {C : ConfigFlatClassicalLC p}
    (T : ConfigStateTransform C) {Y : JetSpace 0 (C.R - MultiIndex.const (p - 1) 1)}
    (hY : Y ∈ C.domFv) (j : Fin (p - 1)) :
    T.FvBar Y (Fin.castLT j (by have := C.two_le_p; omega)) =
      Y ⟨j, ⟨1, Nat.cast_nonneg _, C.one_le_R_sub_one j⟩⟩ := by
  let Yq : JetSpace 0 (C.R - MultiIndex.const (p - 1) 2) :=
    jetRestrict le_rfl C.R_sub_two_le_R_sub_one Y
  have hYq : Yq ∈ C.domFq := C.restrict_domFv_subset_domFq Y hY
  have hFq_dom : C.Fq Yq ∈ C.mech.domain := C.mem_domain_Fq Yq hYq
  have hFq_diff : DifferentiableAt ℝ C.Fq Yq :=
    (C.smooth_Fq.differentiableOn (by simp) Yq hYq).differentiableAt
      (C.isOpen_domFq.mem_nhds hYq)
  have hg_diff : DifferentiableAt ℝ T.toFun (C.Fq Yq) :=
    (T.smooth_toFun.differentiableOn (by simp) (C.Fq Yq) hFq_dom).differentiableAt
      (C.mech.isOpen_domain.mem_nhds hFq_dom)
  rw [ConfigStateTransform.FvBar_apply, ConfigStateTransform.vBar_apply, C.Fv_eq_deriv Y hY,
    jetTotalDeriv_def, jetRestrict_comp, Matrix.mulVec_mulVec,
    ← AdjointSensitivity.coordJacobian_comp hFq_diff hg_diff]
  let hj : j.1 < p := by have := C.two_le_p; omega
  let idx₀ : JetIdx 0 (C.R - MultiIndex.const (p - 1) 2) :=
    ⟨j, ⟨0, le_rfl, C.zero_le_R_sub_two j⟩⟩
  have hrow_ev : (fun Z ↦ (T.toFun ∘ C.Fq) Z (Fin.castLT j hj)) =ᶠ[𝓝 Yq]
      (fun Z ↦ Z idx₀) := by
    filter_upwards [C.isOpen_domFq.mem_nhds hYq] with Z hZ
    exact T.FqBar_first_components hZ j
  have hproj_eq : (fun Z : JetSpace 0 (C.R - MultiIndex.const (p - 1) 2) ↦ Z idx₀) =
      ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) idx₀) := rfl
  have hrow_fderiv : fderiv ℝ (fun Z ↦ (T.toFun ∘ C.Fq) Z (Fin.castLT j hj)) Yq =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) idx₀ := by
    rw [hrow_ev.fderiv_eq, hproj_eq, ContinuousLinearMap.fderiv]
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single idx₀]
  · simp only [AdjointSensitivity.coordJacobian_apply, hrow_fderiv, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, one_mul, idx₀]
    rfl
  · intro idx _ hne
    simp only [AdjointSensitivity.coordJacobian_apply, hrow_fderiv, ContinuousLinearMap.proj_apply,
      Pi.single_eq_of_ne (Ne.symm hne), zero_mul]
  · intro hnotmem
    exact (hnotmem (Finset.mem_univ idx₀)).elim

end StateTransformation

/-! ### 3. Kinematic Equilibrium Jacobians -/

section KinematicEquilibriumJacobians

/-- Directional Fréchet derivative of `F^i_v` at the equilibrium jet `eqJet 0 (R - 1) ys`:
evaluating along a tangent vector `V` yields `∑_{j, α} (∂_{y^j_{[α]}} F^i_q|_{y_s}) V^j_{[α + 1]}`
via the product rule since `y_{s,[α + 1]} = 0`. -/
theorem fderiv_Fv_eqJet {p : ℕ} (C : ConfigFlatClassicalLC p) (i : Fin p)
    (V : JetSpace 0 (C.R - MultiIndex.const (p - 1) 1)) :
    fderiv ℝ (fun Y ↦ C.Fv Y i) (eqJet 0 (C.R - MultiIndex.const (p - 1) 1) C.ys) V =
      ∑ idx : JetIdx 0 (C.R - MultiIndex.const (p - 1) 2),
        AdjointSensitivity.coordJacobian C.Fq
          (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys) i idx *
        V ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
          by have := idx.2.2.2; simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega⟩⟩ := by
  let Yvs := eqJet 0 (C.R - MultiIndex.const (p - 1) 1) C.ys
  let Yqs := eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys
  let π : JetSpace 0 (C.R - MultiIndex.const (p - 1) 1) →L[ℝ]
      JetSpace 0 (C.R - MultiIndex.const (p - 1) 2) :=
    { toFun := jetRestrict le_rfl C.R_sub_two_le_R_sub_one
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (contDiff_jetRestrict le_rfl C.R_sub_two_le_R_sub_one).continuous }
  have hπ_eq : π Yvs = Yqs := rfl
  have hFq_cont : ContDiffAt ℝ ∞ (fun Z ↦ C.Fq Z i) Yqs :=
    (contDiffOn_pi.mp C.smooth_Fq i).contDiffAt (C.isOpen_domFq.mem_nhds C.eqJet_mem_domFq)
  have hterm : ∀ idx : JetIdx 0 (C.R - MultiIndex.const (p - 1) 2),
      HasFDerivAt (fun Y : JetSpace 0 (C.R - MultiIndex.const (p - 1) 1) ↦
        AdjointSensitivity.coordJacobian C.Fq (π Y) i idx *
          Y ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
            by have := idx.2.2.2; simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega⟩⟩)
        (AdjointSensitivity.coordJacobian C.Fq Yqs i idx •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
              by have := idx.2.2.2; simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega⟩⟩)
        Yvs := by
    intro idx
    have hA_cont : ContDiffAt ℝ ∞
        (fun Z ↦ fderiv ℝ (fun Z' ↦ C.Fq Z' i) Z (Pi.single idx 1)) Yqs :=
      (hFq_cont.fderiv_right (by simp)).clm_apply contDiffAt_const
    have hA_diff : DifferentiableAt ℝ (fun Y ↦ AdjointSensitivity.coordJacobian C.Fq (π Y) i idx)
        Yvs := by
      change DifferentiableAt ℝ
        ((fun Z ↦ fderiv ℝ (fun Z' ↦ C.Fq Z' i) Z (Pi.single idx 1)) ∘ π) Yvs
      exact (hA_cont.differentiableAt (by simp)).comp Yvs π.differentiableAt
    let nextIdx : JetIdx 0 (C.R - MultiIndex.const (p - 1) 1) :=
      ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
        by have := idx.2.2.2; simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega⟩⟩
    let projIdx : JetSpace 0 (C.R - MultiIndex.const (p - 1) 1) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) nextIdx
    have hprod := hA_diff.hasFDerivAt.mul projIdx.hasFDerivAt
    have hproj0 : projIdx Yvs = 0 :=
      eqJet_apply 0 (C.R - MultiIndex.const (p - 1) 1) C.ys idx.1 (idx.2.1 + 1)
        (by have := idx.2.2.1; omega)
        (by have := idx.2.2.2; simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega)
    rw [hproj0, zero_smul, add_zero, hπ_eq] at hprod
    exact hprod
  have hsum : HasFDerivAt (fun Y : JetSpace 0 (C.R - MultiIndex.const (p - 1) 1) ↦
      ∑ idx : JetIdx 0 (C.R - MultiIndex.const (p - 1) 2),
        AdjointSensitivity.coordJacobian C.Fq (π Y) i idx *
          Y ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
            by have := idx.2.2.2; simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega⟩⟩)
      (∑ idx : JetIdx 0 (C.R - MultiIndex.const (p - 1) 2),
        AdjointSensitivity.coordJacobian C.Fq Yqs i idx •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
              by have := idx.2.2.2; simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega⟩⟩)
      Yvs :=
    HasFDerivAt.fun_sum fun idx _ ↦ hterm idx
  have hev : (fun Y ↦ C.Fv Y i) =ᶠ[𝓝 Yvs]
      (fun Y ↦ ∑ idx : JetIdx 0 (C.R - MultiIndex.const (p - 1) 2),
        AdjointSensitivity.coordJacobian C.Fq (π Y) i idx *
          Y ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
            by
              have := idx.2.2.2
              simp only [Pi.sub_apply, MultiIndex.const_apply] at *
              omega⟩⟩) := by
    filter_upwards [C.isOpen_domFv.mem_nhds C.eqJet_mem_domFv] with Y hY
    rw [C.Fv_eq_deriv Y hY, jetTotalDeriv_def, jetRestrict_comp, Matrix.mulVec, dotProduct]
    rfl
  rw [hev.fderiv_eq, hsum.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  simp only [smul_apply, smul_eq_mul]
  rfl

/-- General equilibrium kinematic partial derivative identity:
`∂_{y^j_{[α + 1]}} F^i_v|_{y_s} = ∂_{y^j_{[α]}} F^i_q|_{y_s}` whenever `α ≤ R j - 2`. -/
theorem partial_succ_Fv_eqJet {p : ℕ} (C : ConfigFlatClassicalLC p) (i : Fin p)
    (j : Fin (p - 1)) (α : ℕ) (hα : (α : ℤ) ≤ (C.R - MultiIndex.const (p - 1) 2) j) :
    AdjointSensitivity.coordJacobian C.Fv
      (eqJet 0 (C.R - MultiIndex.const (p - 1) 1) C.ys) i
      ⟨j, ⟨α + 1, Nat.cast_nonneg _,
        by simp only [Pi.sub_apply, MultiIndex.const_apply] at hα ⊢; omega⟩⟩ =
    AdjointSensitivity.coordJacobian C.Fq
      (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys) i
      ⟨j, ⟨α, Nat.cast_nonneg _, hα⟩⟩ := by
  rw [AdjointSensitivity.coordJacobian_apply, fderiv_Fv_eqJet]
  let idx₀ : JetIdx 0 (C.R - MultiIndex.const (p - 1) 2) := ⟨j, ⟨α, Nat.cast_nonneg _, hα⟩⟩
  rw [Finset.sum_eq_single idx₀]
  · simp only [idx₀, Pi.single_eq_same, mul_one]
  · intro idx _ hne
    have hne' : (⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
        by have := idx.2.2.2; simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega⟩⟩ :
        JetIdx 0 (C.R - MultiIndex.const (p - 1) 1)) ≠
        ⟨j, ⟨α + 1, Nat.cast_nonneg _,
          by simp only [Pi.sub_apply, MultiIndex.const_apply] at hα ⊢; omega⟩⟩ := by
      intro heq
      apply hne
      rcases idx with ⟨k, ⟨β, hβ0, hβ⟩⟩
      have hk : k = j := congrArg Sigma.fst heq
      subst hk
      have hsub : (⟨β + 1, by omega, by
          simp only [Pi.sub_apply, MultiIndex.const_apply] at hβ ⊢; omega⟩ :
          JetOrderRange 0 ((C.R - MultiIndex.const (p - 1) 1) k)) =
          ⟨α + 1, Nat.cast_nonneg _,
            by simp only [Pi.sub_apply, MultiIndex.const_apply] at hα ⊢; omega⟩ :=
        eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have hβα : β = α := Nat.succ.inj (congrArg JetOrderRange.val hsub)
      subst hβα
      rfl
    rw [Pi.single_eq_of_ne hne', mul_zero]
  · intro hnotmem
    exact (hnotmem (Finset.mem_univ idx₀)).elim

/-- First kinematic equilibrium identity:
`∂_{y^j} F^i_v|_{y_s} = 0`. -/
theorem partial_y0_Fv_eqJet {p : ℕ} (C : ConfigFlatClassicalLC p) (i : Fin p)
    (j : Fin (p - 1)) :
    AdjointSensitivity.coordJacobian C.Fv
      (eqJet 0 (C.R - MultiIndex.const (p - 1) 1) C.ys) i
      ⟨j, ⟨0, le_rfl, C.zero_le_R_sub_one j⟩⟩ = 0 := by
  rw [AdjointSensitivity.coordJacobian_apply, fderiv_Fv_eqJet]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  have hne : (⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
      by have := idx.2.2.2; simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega⟩⟩ :
      JetIdx 0 (C.R - MultiIndex.const (p - 1) 1)) ≠
      ⟨j, ⟨0, le_rfl, C.zero_le_R_sub_one j⟩⟩ := by
    intro heq
    have h0 : idx.2.1 + 1 = 0 :=
      congrArg (fun z : JetIdx 0 (C.R - MultiIndex.const (p - 1) 1) ↦ z.2.1) heq
    omega
  rw [Pi.single_eq_of_ne hne, mul_zero]

/-- Second kinematic equilibrium identity:
`∂_{y^j_{[1]}} F^i_v|_{y_s} = ∂_{y^j} F^i_q|_{y_s}`. -/
theorem partial_y1_Fv_eqJet {p : ℕ} (C : ConfigFlatClassicalLC p) (i : Fin p)
    (j : Fin (p - 1)) :
    AdjointSensitivity.coordJacobian C.Fv
      (eqJet 0 (C.R - MultiIndex.const (p - 1) 1) C.ys) i
      ⟨j, ⟨1, Nat.cast_nonneg _, C.one_le_R_sub_one j⟩⟩ =
    AdjointSensitivity.coordJacobian C.Fq
      (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys) i
      ⟨j, ⟨0, le_rfl, C.zero_le_R_sub_two j⟩⟩ :=
  partial_succ_Fv_eqJet C i j 0 (C.zero_le_R_sub_two j)

/-- Third kinematic equilibrium identity:
`∂_{y^j_{[2]}} F^i_v|_{y_s} = ∂_{y^j_{[1]}} F^i_q|_{y_s}` whenever `3 ≤ R j`. -/
theorem partial_y2_Fv_eqJet {p : ℕ} (C : ConfigFlatClassicalLC p) (i : Fin p)
    (j : Fin (p - 1)) (h3 : 3 ≤ C.R j) :
    AdjointSensitivity.coordJacobian C.Fv
      (eqJet 0 (C.R - MultiIndex.const (p - 1) 1) C.ys) i
      ⟨j, ⟨2, Nat.cast_nonneg _, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩ =
    AdjointSensitivity.coordJacobian C.Fq
      (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys) i
      ⟨j, ⟨1, Nat.cast_nonneg _, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩ :=
  partial_succ_Fv_eqJet C i j 1 (by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega)

/-- Fourth kinematic equilibrium identity:
`∂_{y^j_{[3]}} F^i_v|_{y_s} = ∂_{y^j_{[2]}} F^i_q|_{y_s}` whenever `4 ≤ R j`. -/
theorem partial_y3_Fv_eqJet {p : ℕ} (C : ConfigFlatClassicalLC p) (i : Fin p)
    (j : Fin (p - 1)) (h4 : 4 ≤ C.R j) :
    AdjointSensitivity.coordJacobian C.Fv
      (eqJet 0 (C.R - MultiIndex.const (p - 1) 1) C.ys) i
      ⟨j, ⟨3, Nat.cast_nonneg _, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩ =
    AdjointSensitivity.coordJacobian C.Fq
      (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys) i
      ⟨j, ⟨2, Nat.cast_nonneg _, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩ :=
  partial_succ_Fv_eqJet C i j 2 (by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega)

end KinematicEquilibriumJacobians

/-! ### 4. Lemma 1: Equilibrium State Jacobian Structure and Ranks -/

section Lemma1

/-- Equilibrium Jacobian block `∂_y F_q|_{y_s}` of shape `p × (p - 1)`. -/
@[expose] noncomputable def jacFq0 {p : ℕ} (C : ConfigFlatClassicalLC p) :
    Matrix (Fin p) (Fin (p - 1)) ℝ :=
  Matrix.of fun i j ↦
    AdjointSensitivity.coordJacobian C.Fq
      (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys) i
      ⟨j, ⟨0, le_rfl, C.zero_le_R_sub_two j⟩⟩

lemma jacFq0_def {p : ℕ} (C : ConfigFlatClassicalLC p) :
    jacFq0 C = Matrix.of fun i j ↦
      AdjointSensitivity.coordJacobian C.Fq
        (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys) i
        ⟨j, ⟨0, le_rfl, C.zero_le_R_sub_two j⟩⟩ := rfl

@[simp, grind =] lemma jacFq0_apply {p : ℕ} (C : ConfigFlatClassicalLC p)
    (i : Fin p) (j : Fin (p - 1)) :
    jacFq0 C i j =
      AdjointSensitivity.coordJacobian C.Fq
        (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys) i
        ⟨j, ⟨0, le_rfl, C.zero_le_R_sub_two j⟩⟩ := rfl

/-- Equilibrium Jacobian block `∂_{y_{[2]}} F_q|_{y_s}` of shape `p × (p - 1)` (with zero columns
where `R j < 4` so `y^j_{[2]}` does not enter `F_q(y_{[0, R - 2]})`). -/
@[expose] noncomputable def jacFq2 {p : ℕ} (C : ConfigFlatClassicalLC p) :
    Matrix (Fin p) (Fin (p - 1)) ℝ :=
  Matrix.of fun i j ↦
    if h4 : 4 ≤ C.R j then
      AdjointSensitivity.coordJacobian C.Fq
        (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys) i
        ⟨j, ⟨2, Nat.cast_nonneg _, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩
    else 0

lemma jacFq2_def {p : ℕ} (C : ConfigFlatClassicalLC p) :
    jacFq2 C = Matrix.of fun i j ↦
      if h4 : 4 ≤ C.R j then
        AdjointSensitivity.coordJacobian C.Fq
          (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys) i
          ⟨j, ⟨2, Nat.cast_nonneg _, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩
      else 0 := rfl

@[simp, grind =] lemma jacFq2_apply {p : ℕ} (C : ConfigFlatClassicalLC p)
    (i : Fin p) (j : Fin (p - 1)) :
    jacFq2 C i j =
      if h4 : 4 ≤ C.R j then
        AdjointSensitivity.coordJacobian C.Fq
          (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys) i
          ⟨j, ⟨2, Nat.cast_nonneg _, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩
      else 0 := rfl

/-- Full `2p × 4(p - 1)` equilibrium Jacobian `∂_{y_{[0, 3]}} (F_q, F_v)|_{y_s}` of the classical
state parameterization. -/
@[expose] noncomputable def classicalStateEqJacobian {p : ℕ} (C : ConfigFlatClassicalLC p) :
    Matrix (Fin p ⊕ Fin p) (Fin 4 × Fin (p - 1)) ℝ :=
  Matrix.of fun r c ↦
    Sum.elim
      (fun i ↦
        if hα : (c.1.1 : ℤ) ≤ (C.R - MultiIndex.const (p - 1) 2) c.2 then
          AdjointSensitivity.coordJacobian C.Fq
            (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys) i
            ⟨c.2, ⟨c.1.1, Nat.cast_nonneg _, hα⟩⟩
        else 0)
      (fun i ↦
        if hα : (c.1.1 : ℤ) ≤ (C.R - MultiIndex.const (p - 1) 1) c.2 then
          AdjointSensitivity.coordJacobian C.Fv
            (eqJet 0 (C.R - MultiIndex.const (p - 1) 1) C.ys) i
            ⟨c.2, ⟨c.1.1, Nat.cast_nonneg _, hα⟩⟩
        else 0)
      r

lemma classicalStateEqJacobian_def {p : ℕ} (C : ConfigFlatClassicalLC p) :
    classicalStateEqJacobian C = Matrix.of fun r c ↦
      Sum.elim
        (fun i ↦
          if hα : (c.1.1 : ℤ) ≤ (C.R - MultiIndex.const (p - 1) 2) c.2 then
            AdjointSensitivity.coordJacobian C.Fq
              (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys) i
              ⟨c.2, ⟨c.1.1, Nat.cast_nonneg _, hα⟩⟩
          else 0)
        (fun i ↦
          if hα : (c.1.1 : ℤ) ≤ (C.R - MultiIndex.const (p - 1) 1) c.2 then
            AdjointSensitivity.coordJacobian C.Fv
              (eqJet 0 (C.R - MultiIndex.const (p - 1) 1) C.ys) i
              ⟨c.2, ⟨c.1.1, Nat.cast_nonneg _, hα⟩⟩
          else 0)
        r := rfl

@[simp, grind =] lemma classicalStateEqJacobian_apply_inl {p : ℕ}
    (C : ConfigFlatClassicalLC p) (i : Fin p) (c : Fin 4 × Fin (p - 1)) :
    classicalStateEqJacobian C (Sum.inl i) c =
      if hα : (c.1.1 : ℤ) ≤ (C.R - MultiIndex.const (p - 1) 2) c.2 then
        AdjointSensitivity.coordJacobian C.Fq
          (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys) i
          ⟨c.2, ⟨c.1.1, Nat.cast_nonneg _, hα⟩⟩
      else 0 := rfl

@[simp, grind =] lemma classicalStateEqJacobian_apply_inr {p : ℕ}
    (C : ConfigFlatClassicalLC p) (i : Fin p) (c : Fin 4 × Fin (p - 1)) :
    classicalStateEqJacobian C (Sum.inr i) c =
      if hα : (c.1.1 : ℤ) ≤ (C.R - MultiIndex.const (p - 1) 1) c.2 then
        AdjointSensitivity.coordJacobian C.Fv
          (eqJet 0 (C.R - MultiIndex.const (p - 1) 1) C.ys) i
          ⟨c.2, ⟨c.1.1, Nat.cast_nonneg _, hα⟩⟩
      else 0 := rfl

/-- Explicit `2 × 4` block matrix
`[[∂_y F_q, 0, ∂_{y_{[2]}} F_q, 0], [0, ∂_y F_q, 0, ∂_{y_{[2]}} F_q]]`
evaluated at the equilibrium `y_s`. -/
@[expose] noncomputable def classicalStateEqBlockMatrix {p : ℕ} (C : ConfigFlatClassicalLC p) :
    Matrix (Fin p ⊕ Fin p) (Fin 4 × Fin (p - 1)) ℝ :=
  Matrix.of fun r c ↦
    Sum.elim
      (fun i ↦
        if c.1.1 = 0 then jacFq0 C i c.2
        else if c.1.1 = 2 then jacFq2 C i c.2
        else 0)
      (fun i ↦
        if c.1.1 = 1 then jacFq0 C i c.2
        else if c.1.1 = 3 then jacFq2 C i c.2
        else 0)
      r

lemma classicalStateEqBlockMatrix_def {p : ℕ} (C : ConfigFlatClassicalLC p) :
    classicalStateEqBlockMatrix C = Matrix.of fun r c ↦
      Sum.elim
        (fun i ↦
          if c.1.1 = 0 then jacFq0 C i c.2
          else if c.1.1 = 2 then jacFq2 C i c.2
          else 0)
        (fun i ↦
          if c.1.1 = 1 then jacFq0 C i c.2
          else if c.1.1 = 3 then jacFq2 C i c.2
          else 0)
        r := rfl

@[simp, grind =] lemma classicalStateEqBlockMatrix_apply_inl {p : ℕ}
    (C : ConfigFlatClassicalLC p) (i : Fin p) (c : Fin 4 × Fin (p - 1)) :
    classicalStateEqBlockMatrix C (Sum.inl i) c =
      if c.1.1 = 0 then jacFq0 C i c.2
      else if c.1.1 = 2 then jacFq2 C i c.2
      else 0 := rfl

@[simp, grind =] lemma classicalStateEqBlockMatrix_apply_inr {p : ℕ}
    (C : ConfigFlatClassicalLC p) (i : Fin p) (c : Fin 4 × Fin (p - 1)) :
    classicalStateEqBlockMatrix C (Sum.inr i) c =
      if c.1.1 = 1 then jacFq0 C i c.2
      else if c.1.1 = 3 then jacFq2 C i c.2
      else 0 := rfl

/-- Equilibrium Jacobian identity `∂_q φ|_{q_s} * ∂_y F_q|_{y_s} = I_{p - 1}` directly from
`C.flatOutput_Fq`. -/
theorem coordJacobian_flatOutput_mul_jacFq0 {p : ℕ} (C : ConfigFlatClassicalLC p) :
    AdjointSensitivity.coordJacobian C.flatOutput
        (C.Fq (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys)) *
      jacFq0 C = 1 := by
  let Yqs := eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys
  have hYqs : Yqs ∈ C.domFq := C.eqJet_mem_domFq
  have hqs_dom : C.Fq Yqs ∈ C.mech.domain := C.mem_domain_Fq Yqs hYqs
  have hFq_diff : DifferentiableAt ℝ C.Fq Yqs :=
    (C.smooth_Fq.differentiableOn (by simp) Yqs hYqs).differentiableAt
      (C.isOpen_domFq.mem_nhds hYqs)
  have hφ_diff : DifferentiableAt ℝ C.flatOutput (C.Fq Yqs) :=
    (C.smooth_flatOutput.differentiableOn (by simp) (C.Fq Yqs) hqs_dom).differentiableAt
      (C.mech.isOpen_domain.mem_nhds hqs_dom)
  have hcomp := AdjointSensitivity.coordJacobian_comp hFq_diff hφ_diff
  ext r k
  rw [Matrix.mul_apply]
  let idxᵣ : JetIdx 0 (C.R - MultiIndex.const (p - 1) 2) :=
    ⟨r, ⟨0, le_rfl, C.zero_le_R_sub_two r⟩⟩
  let idxₖ : JetIdx 0 (C.R - MultiIndex.const (p - 1) 2) :=
    ⟨k, ⟨0, le_rfl, C.zero_le_R_sub_two k⟩⟩
  have hsum_eq : (∑ l : Fin p,
        AdjointSensitivity.coordJacobian C.flatOutput (C.Fq Yqs) r l * jacFq0 C l k) =
      (AdjointSensitivity.coordJacobian C.flatOutput (C.Fq Yqs) *
        AdjointSensitivity.coordJacobian C.Fq Yqs) r idxₖ := by
    rw [Matrix.mul_apply]
    rfl
  rw [hsum_eq, ← hcomp]
  have hev : (fun Z ↦ (C.flatOutput ∘ C.Fq) Z r) =ᶠ[𝓝 Yqs] fun Z ↦ Z idxᵣ := by
    filter_upwards [C.isOpen_domFq.mem_nhds hYqs] with Z hZ
    exact congr_fun (C.flatOutput_Fq Z hZ) r
  have hproj_eq : (fun Z : JetSpace 0 (C.R - MultiIndex.const (p - 1) 2) ↦ Z idxᵣ) =
      ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) idxᵣ) := rfl
  rw [AdjointSensitivity.coordJacobian_apply, hev.fderiv_eq, hproj_eq,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply]
  by_cases hrk : r = k
  · subst hrk
    rw [Pi.single_eq_same, Matrix.one_apply_eq r]
  · have hne : idxₖ ≠ idxᵣ := fun h ↦ hrk (congrArg Sigma.fst h).symm
    rw [Pi.single_eq_of_ne hne.symm, Matrix.one_apply_ne hrk]

/-- Equilibrium Jacobian identity `∂_q φ|_{q_s} * ∂_{y_{[2]}} F_q|_{y_s} = 0` directly from
`C.flatOutput_Fq`. -/
theorem coordJacobian_flatOutput_mul_jacFq2 {p : ℕ} (C : ConfigFlatClassicalLC p) :
    AdjointSensitivity.coordJacobian C.flatOutput
        (C.Fq (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys)) *
      jacFq2 C = 0 := by
  let Yqs := eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys
  have hYqs : Yqs ∈ C.domFq := C.eqJet_mem_domFq
  have hqs_dom : C.Fq Yqs ∈ C.mech.domain := C.mem_domain_Fq Yqs hYqs
  have hFq_diff : DifferentiableAt ℝ C.Fq Yqs :=
    (C.smooth_Fq.differentiableOn (by simp) Yqs hYqs).differentiableAt
      (C.isOpen_domFq.mem_nhds hYqs)
  have hφ_diff : DifferentiableAt ℝ C.flatOutput (C.Fq Yqs) :=
    (C.smooth_flatOutput.differentiableOn (by simp) (C.Fq Yqs) hqs_dom).differentiableAt
      (C.mech.isOpen_domain.mem_nhds hqs_dom)
  have hcomp := AdjointSensitivity.coordJacobian_comp hFq_diff hφ_diff
  ext r k
  rw [Matrix.mul_apply, Matrix.zero_apply]
  by_cases h4 : 4 ≤ C.R k
  · let idxᵣ : JetIdx 0 (C.R - MultiIndex.const (p - 1) 2) :=
      ⟨r, ⟨0, le_rfl, C.zero_le_R_sub_two r⟩⟩
    let idxₖ : JetIdx 0 (C.R - MultiIndex.const (p - 1) 2) :=
      ⟨k, ⟨2, Nat.cast_nonneg _,
        by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩
    have hsum_eq : (∑ l : Fin p,
          AdjointSensitivity.coordJacobian C.flatOutput (C.Fq Yqs) r l * jacFq2 C l k) =
        (AdjointSensitivity.coordJacobian C.flatOutput (C.Fq Yqs) *
          AdjointSensitivity.coordJacobian C.Fq Yqs) r idxₖ := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [jacFq2_apply, dite_eq_left h4]
    rw [hsum_eq, ← hcomp]
    have hev : (fun Z ↦ (C.flatOutput ∘ C.Fq) Z r) =ᶠ[𝓝 Yqs] fun Z ↦ Z idxᵣ := by
      filter_upwards [C.isOpen_domFq.mem_nhds hYqs] with Z hZ
      exact congr_fun (C.flatOutput_Fq Z hZ) r
    have hproj_eq : (fun Z : JetSpace 0 (C.R - MultiIndex.const (p - 1) 2) ↦ Z idxᵣ) =
        ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) idxᵣ) := rfl
    have hne : idxₖ ≠ idxᵣ := fun h ↦ by
      have h02 : (2 : ℕ) = 0 := congrArg (fun z ↦ z.2.1) h
      omega
    rw [AdjointSensitivity.coordJacobian_apply, hev.fderiv_eq, hproj_eq,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply, Pi.single_eq_of_ne hne.symm]
  · refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [jacFq2_apply, dite_eq_right_iff.mpr fun h ↦ (h4 h).elim, mul_zero]

private lemma coordJacobian_flatOutput_rank {p : ℕ} (C : ConfigFlatClassicalLC p) :
    (AdjointSensitivity.coordJacobian C.flatOutput
      (C.Fq (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys))).rank = p - 1 := by
  let Dφ := AdjointSensitivity.coordJacobian C.flatOutput
    (C.Fq (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys))
  refine le_antisymm ?_ ?_
  · simpa using Matrix.rank_le_height Dφ
  · calc p - 1 = (1 : Matrix (Fin (p - 1)) (Fin (p - 1)) ℝ).rank := by simp
      _ = (Dφ * jacFq0 C).rank := by rw [coordJacobian_flatOutput_mul_jacFq0 C]
      _ ≤ Dφ.rank := Matrix.rank_mul_le_left Dφ (jacFq0 C)

/-- Lemma 1, eq.: the zero-order equilibrium Jacobian block
`∂_y F_q|_{y_s}` has full column rank `p - 1`. -/
theorem lem_1_rank_y {p : ℕ} (C : ConfigFlatClassicalLC p) :
    (jacFq0 C).rank = p - 1 := by
  let Dφ := AdjointSensitivity.coordJacobian C.flatOutput
    (C.Fq (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys))
  refine le_antisymm ?_ ?_
  · simpa using Matrix.rank_le_width (jacFq0 C)
  · calc p - 1 = (1 : Matrix (Fin (p - 1)) (Fin (p - 1)) ℝ).rank := by simp
      _ = (Dφ * jacFq0 C).rank := by rw [coordJacobian_flatOutput_mul_jacFq0 C]
      _ ≤ (jacFq0 C).rank := Matrix.rank_mul_le_right Dφ (jacFq0 C)

/-- Lemma 1, eq.: the second-order equilibrium Jacobian block
`∂_{y_{[2]}} F_q|_{y_s}` has rank at most `1`. -/
theorem lem_1_rank_y2 {p : ℕ} (C : ConfigFlatClassicalLC p) :
    (jacFq2 C).rank ≤ 1 := by
  let Dφ := AdjointSensitivity.coordJacobian C.flatOutput
    (C.Fq (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys))
  have hker_dim : Module.finrank ℝ (LinearMap.ker Dφ.mulVecLin) = 1 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker Dφ.mulVecLin
    change Dφ.rank + Module.finrank ℝ (LinearMap.ker Dφ.mulVecLin) =
      Module.finrank ℝ (Fin p → ℝ) at hsum
    rw [coordJacobian_flatOutput_rank C, Module.finrank_pi, Fintype.card_fin] at hsum
    have := C.two_le_p
    omega
  have hsub : LinearMap.range (jacFq2 C).mulVecLin ≤ LinearMap.ker Dφ.mulVecLin := by
    rintro v ⟨u, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      coordJacobian_flatOutput_mul_jacFq2 C, Matrix.zero_mulVec]
  calc (jacFq2 C).rank = Module.finrank ℝ (LinearMap.range (jacFq2 C).mulVecLin) := rfl
    _ ≤ Module.finrank ℝ (LinearMap.ker Dφ.mulVecLin) := Submodule.finrank_mono hsub
    _ = 1 := hker_dim

/-- Existence of a regular configuration state transformation `q̄ = g(q)`
for every minimally underactuated configuration flat classical LC system (`main.tex:154`). -/
theorem exists_configStateTransform {p : ℕ} (C : ConfigFlatClassicalLC p) :
    Nonempty (ConfigStateTransform C) := by
  let Yqs := eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys
  let qs := C.Fq Yqs
  let Dφ := AdjointSensitivity.coordJacobian C.flatOutput qs
  have hker_dim : Module.finrank ℝ (LinearMap.ker Dφ.mulVecLin) = 1 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker Dφ.mulVecLin
    change Dφ.rank + Module.finrank ℝ (LinearMap.ker Dφ.mulVecLin) =
      Module.finrank ℝ (Fin p → ℝ) at hsum
    rw [coordJacobian_flatOutput_rank C, Module.finrank_pi, Fintype.card_fin] at hsum
    have := C.two_le_p
    omega
  obtain ⟨w, hw_ne, hw_span⟩ := finrank_eq_one_iff'.mp hker_dim
  have hw_fun_ne : (w : Fin p → ℝ) ≠ 0 := fun h ↦ hw_ne (Subtype.ext h)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin p, (w : Fin p → ℝ) i₀ ≠ 0 :=
    Function.ne_iff.mp hw_fun_ne
  let g : (Fin p → ℝ) → (Fin p → ℝ) :=
    fun q r ↦ if hr : r.1 < p - 1 then C.flatOutput q ⟨r.1, hr⟩ else q i₀
  have hsmooth : ContDiffOn ℝ ∞ g C.mech.domain := by
    rw [contDiffOn_pi]
    intro r
    by_cases hr : r.1 < p - 1
    · refine ((contDiffOn_pi.mp C.smooth_flatOutput) ⟨r.1, hr⟩).congr fun q _ ↦ ?_
      simp [g, hr]
    · refine (contDiff_apply ℝ (fun _ : Fin p ↦ ℝ) i₀).contDiffOn.congr fun q _ ↦ ?_
      simp [g, hr]
  have hfirst : ∀ q ∈ C.mech.domain, ∀ (j : Fin (p - 1)),
      g q (Fin.castLT j (by have := C.two_le_p; omega)) = C.flatOutput q j := by
    intro q _ j
    simp [g]
  have hqs_mem : qs ∈ C.mech.domain := C.mem_domain_Fq Yqs C.eqJet_mem_domFq
  have hg_diff : DifferentiableAt ℝ g qs :=
    (hsmooth.differentiableOn (by simp) qs hqs_mem).differentiableAt
      (C.mech.isOpen_domain.mem_nhds hqs_mem)
  have hφ_diff : DifferentiableAt ℝ C.flatOutput qs :=
    (C.smooth_flatOutput.differentiableOn (by simp) qs hqs_mem).differentiableAt
      (C.mech.isOpen_domain.mem_nhds hqs_mem)
  have hinj : Function.Injective (AdjointSensitivity.coordJacobian g qs).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, AdjointSensitivity.coordJacobian_mulVec hg_diff]
      at hv
    have hv_ker : v ∈ LinearMap.ker Dφ.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
        AdjointSensitivity.coordJacobian_mulVec hφ_diff]
      ext j
      have hvj := congr_fun hv (Fin.castLT j (by have := C.two_le_p; omega))
      have hfd_row : fderiv ℝ (fun q ↦ g q (Fin.castLT j (by have := C.two_le_p; omega))) qs =
          fderiv ℝ (fun q ↦ C.flatOutput q j) qs := by
        have hev : (fun q ↦ g q (Fin.castLT j (by have := C.two_le_p; omega))) =ᶠ[𝓝 qs]
            fun q ↦ C.flatOutput q j := by
          filter_upwards [C.mech.isOpen_domain.mem_nhds hqs_mem] with q hq
          exact hfirst q hq j
        exact hev.fderiv_eq
      change fderiv ℝ g qs v (Fin.castLT j (by have := C.two_le_p; omega)) = 0 at hvj
      change fderiv ℝ C.flatOutput qs v j = 0
      rw [fderiv_pi (fun r ↦ differentiableAt_pi.mp hg_diff r),
        ContinuousLinearMap.pi_apply] at hvj
      rw [fderiv_pi (fun r ↦ differentiableAt_pi.mp hφ_diff r),
        ContinuousLinearMap.pi_apply, ← hfd_row]
      exact hvj
    obtain ⟨c, hc⟩ := hw_span ⟨v, hv_ker⟩
    have hv_last := congr_fun hv ⟨p - 1, by have := C.two_le_p; omega⟩
    have hlast_eq : (fun q ↦ g q ⟨p - 1, by have := C.two_le_p; omega⟩) =
        ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i₀) := by
      ext q
      simp [g]
    change fderiv ℝ g qs v ⟨p - 1, by have := C.two_le_p; omega⟩ = 0 at hv_last
    rw [fderiv_pi (fun r ↦ differentiableAt_pi.mp hg_diff r),
      ContinuousLinearMap.pi_apply] at hv_last
    change fderiv ℝ (fun q ↦ g q ⟨p - 1, by have := C.two_le_p; omega⟩) qs v = 0 at hv_last
    rw [hlast_eq, ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply] at hv_last
    have hcv : c • (w : Fin p → ℝ) = v := congrArg Subtype.val hc
    have hci : c * (w : Fin p → ℝ) i₀ = 0 := by
      have := congr_fun hcv i₀
      simpa [Pi.smul_apply, smul_eq_mul, hv_last] using this
    have hc0 : c = 0 := (mul_eq_zero.mp hci).resolve_right hi₀
    rw [← hcv, hc0, zero_smul]
  exact ⟨⟨g, hsmooth, hfirst, Matrix.mulVec_injective_iff_isUnit.mp hinj⟩⟩

end Lemma1

end Papers.arxiv_2402_05023
