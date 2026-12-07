module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Martin Jaggi, "A New
   First-Order Meta-Learning Algorithm with Convergence Guarantees", arXiv:2409.03682 (v2),
   https://arxiv.org/abs/2409.03682. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2409_03682.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Asymptotics
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Implicit and Perturbation Meta-Gradients for Bi-Level MAML

This module develops the first- and second-order sensitivity theory of Bi-Level MAML (B-MAML)
and First-Order Bi-Level MAML (FO-B-MAML) on a complete real Hilbert space `H`:

1. Strong gradient monotonicity, fixed-point stationarity characterizations, and Lipschitz
   stability of `innerSol` and `perturbedSol`.
2. Inner and perturbed Hessian operators `innerHessian` and `perturbedHessian`, coercivity,
   self-adjointness, invertibility, and inverse operator-norm bounds.
3. Implicit differentiation of `innerSol`, exact meta-gradients of `bmamlTaskObj` and `bmamlObj`,
   linear-system and fixed-point characterizations, and meta-gradient norm bounds.
4. Differentiability of `ν ↦ perturbedSol f fHat lam ν θ` at `ν = 0` (without second-order test
   smoothness) and for `|ν| * L₁ < μ`, proving the perturbation meta-gradient identity.
5. General bi-level inner-problem perturbation identity on a meta-parameter Hilbert space `P`.
6. Closed-form verification on positive-semidefinite quadratic objectives `quadTaskObj`.

## Main declarations

* `Papers.arxiv_2409_03682.strongConvexOn_inner_gradient_sub`,
  `Papers.arxiv_2409_03682.norm_innerSol_sub_le`,
  `Papers.arxiv_2409_03682.norm_perturbedSol_sub_innerSol_le`,
  `Papers.arxiv_2409_03682.norm_perturbedSol_sub_le`.
* `Papers.arxiv_2409_03682.innerHessian`, `Papers.arxiv_2409_03682.perturbedHessian`,
  `Papers.arxiv_2409_03682.innerHessian_coercive`,
  `Papers.arxiv_2409_03682.norm_inverse_innerHessian_le`,
  `Papers.arxiv_2409_03682.norm_inverse_perturbedHessian_le`.
* `Papers.arxiv_2409_03682.hasFDerivAt_innerSol`,
  `Papers.arxiv_2409_03682.hasGradientAt_bmamlTaskObj`,
  `Papers.arxiv_2409_03682.gradient_bmamlTaskObj_eq_inverse_id_add`,
  `Papers.arxiv_2409_03682.gradient_bmamlTaskObj_linear_system_iff`,
  `Papers.arxiv_2409_03682.gradient_bmamlTaskObj_fixedPoint`,
  `Papers.arxiv_2409_03682.gradient_bmamlObj`.
* `Papers.arxiv_2409_03682.hasDerivAt_perturbedSol_zero`,
  `Papers.arxiv_2409_03682.gradient_bmamlTaskObj_eq_neg_smul_deriv_perturbedSol`,
  `Papers.arxiv_2409_03682.hasDerivAt_perturbedSol`,
  `Papers.arxiv_2409_03682.norm_deriv_perturbedSol_le`.
* `Papers.arxiv_2409_03682.hasGradientAt_general_bilevel_perturbation`,
  `Papers.arxiv_2409_03682.gradient_general_bilevel_perturbation_eq_deriv`.
* `Papers.arxiv_2409_03682.quadTaskObj`,
  `Papers.arxiv_2409_03682.perturbedSol_quadTaskObj_eq`,
  `Papers.arxiv_2409_03682.innerSol_quadTaskObj_eq`,
  `Papers.arxiv_2409_03682.gradient_bmamlTaskObj_quadTaskObj_eq`.

## Source correspondence

* `arXiv:2409.03682v2`, Section 3.3 (`eq:MetaGrad`, `eq:linsys`) & Appendix C.2 (`eq:A3`):
  `hasFDerivAt_innerSol`, `hasGradientAt_bmamlTaskObj`, `gradient_bmamlTaskObj`,
  `gradient_bmamlTaskObj_eq_inverse_id_add`, `gradient_bmamlTaskObj_linear_system_iff`,
  `gradient_bmamlTaskObj_fixedPoint`, `norm_gradient_bmamlTaskObj_le`, `gradient_bmamlObj`.
* `arXiv:2409.03682v2`, Section 4 (`prop:1`) & Appendix C.1–C.3 (`eq:App1`, `eq:A1'`,
  `eq:A_nu_Smoothness`, `eq:Implicit1`): `innerSol_fixedPoint_eq`, `perturbedSol_fixedPoint_eq`,
  `norm_innerSol_sub_le`, `norm_perturbedSol_sub_innerSol_le`, `norm_perturbedSol_sub_le`,
  `hasDerivAt_perturbedSol_zero`, `gradient_bmamlTaskObj_eq_neg_smul_deriv_perturbedSol`,
  `hasDerivAt_perturbedSol`, `norm_deriv_perturbedSol_le`.
* `arXiv:2409.03682v2`, Section 7 (`eq:generalInner`):
  `hasGradientAt_general_bilevel_perturbation`,
  `gradient_general_bilevel_perturbation_eq_deriv`.
* `arXiv:2409.03682v2`, Appendix D.1 (`Sec:App_Exp`): `quadTaskObj`, `hasGradientAt_quadTaskObj`,
  `perturbedSol_quadTaskObj_eq`, `innerSol_quadTaskObj_eq`,
  `gradient_bmamlTaskObj_quadTaskObj_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_03682

open Asymptotics Filter Function Set
open scoped InnerProductSpace Topology

/-! ### Strong Gradient Monotonicity and Lipschitz Stability of Solution Maps -/

section Stability
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Strong monotonicity of the gradient of a differentiable `μ`-strongly convex functional on a
real Hilbert space. -/
theorem strongConvexOn_inner_gradient_sub {μ : ℝ} {ψ : H → ℝ}
    (hconv : StrongConvexOn univ μ ψ) (hdiff : Differentiable ℝ ψ) (x y : H) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪gradient ψ x - gradient ψ y, x - y⟫_ℝ := by
  have hxy := hconv.add_add_le_of_hasFDerivWithinAt (mem_univ x) (mem_univ y)
    (hasGradientAt_iff_hasFDerivAt.mp (hdiff x).hasGradientAt).hasFDerivWithinAt
  have hyx := hconv.add_add_le_of_hasFDerivWithinAt (mem_univ y) (mem_univ x)
    (hasGradientAt_iff_hasFDerivAt.mp (hdiff y).hasGradientAt).hasFDerivWithinAt
  have hx_eq : InnerProductSpace.toDual ℝ H (gradient ψ x) (y - x) =
      -⟪gradient ψ x, x - y⟫_ℝ := by
    rw [InnerProductSpace.toDual_apply_apply, ← neg_sub x y, inner_neg_right]
  rw [hx_eq, norm_sub_rev y x] at hxy
  rw [InnerProductSpace.toDual_apply_apply] at hyx
  rw [inner_sub_left]; linarith

/-- Norm lower bound `μ * ‖x - y‖ ≤ ‖gradient ψ x - gradient ψ y‖` for a differentiable
`μ`-strongly convex functional on `H`. -/
theorem strongConvexOn_mul_norm_le_norm_gradient_sub {μ : ℝ} {ψ : H → ℝ}
    (hconv : StrongConvexOn univ μ ψ) (hdiff : Differentiable ℝ ψ) (x y : H) :
    μ * ‖x - y‖ ≤ ‖gradient ψ x - gradient ψ y‖ := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hmono := (strongConvexOn_inner_gradient_sub hconv hdiff x y).trans
      (real_inner_le_norm (gradient ψ x - gradient ψ y) (x - y))
    exact le_of_mul_le_mul_right (by nlinarith) hpos

/-- Fixed-point characterization `innerSol fHat lam θ = θ - lam⁻¹ • gradient fHat (...)` when
`lam ≠ 0`. -/
theorem innerSol_fixedPoint_eq {lam μ : ℝ} {fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (hdiff : Differentiable ℝ fHat)
    (hlam : lam ≠ 0) (θ : H) :
    innerSol fHat lam θ = θ - lam⁻¹ • gradient fHat (innerSol fHat lam θ) := by
  have hstat := congrArg (lam⁻¹ • ·) (hinner.gradient_innerSol hdiff θ)
  rw [smul_add, inv_smul_smul₀ hlam, smul_zero] at hstat
  have hgoal : innerSol fHat lam θ - (θ - lam⁻¹ • gradient fHat (innerSol fHat lam θ)) =
      lam⁻¹ • gradient fHat (innerSol fHat lam θ) + (innerSol fHat lam θ - θ) := by abel
  exact sub_eq_zero.mp (hgoal.trans hstat)

/-- Fixed-point characterization of `perturbedSol f fHat lam ν θ` when `lam ≠ 0` and
`|ν| * L₁ < μ`. -/
theorem perturbedSol_fixedPoint_eq {L₀ L₁ lam μ ν : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htest : TestRegularity L₀ L₁ f)
    (hdiff : Differentiable ℝ fHat) (hlam : lam ≠ 0) (hν : |ν| * L₁ < μ) (θ : H) :
    perturbedSol f fHat lam ν θ =
      θ - lam⁻¹ • (ν • gradient f (perturbedSol f fHat lam ν θ) +
        gradient fHat (perturbedSol f fHat lam ν θ)) := by
  set zν := perturbedSol f fHat lam ν θ
  have hstat := congrArg (lam⁻¹ • ·)
    (gradient_perturbedInnerObj_perturbedSol hinner htest hdiff hν θ)
  rw [smul_add, inv_smul_smul₀ hlam, smul_zero] at hstat
  have hgoal : zν - (θ - lam⁻¹ • (ν • gradient f zν + gradient fHat zν)) =
      lam⁻¹ • (ν • gradient f zν + gradient fHat zν) + (zν - θ) := by abel
  exact sub_eq_zero.mp (hgoal.trans hstat)

/-- Global `(|lam| / μ)`-Lipschitz continuity of `innerSol fHat lam` under `μ`-strong convexity
of the inner objective. -/
theorem norm_innerSol_sub_le {lam μ : ℝ} {fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (hdiff : Differentiable ℝ fHat) (θ θ' : H) :
    ‖innerSol fHat lam θ - innerSol fHat lam θ'‖ ≤ (|lam| / μ) * ‖θ - θ'‖ := by
  obtain ⟨hμ, hsc⟩ := (isInnerStronglyConvex_iff lam μ fHat).mp hinner
  set φ := innerSol fHat lam θ; set φ' := innerSol fHat lam θ'
  have hdiff_obj : Differentiable ℝ (innerObj fHat lam θ) := fun z ↦
    (hasGradientAt_innerObj lam θ z (hdiff z).hasGradientAt).differentiableAt
  have hmono := strongConvexOn_mul_norm_le_norm_gradient_sub (hsc θ) hdiff_obj φ φ'
  have hgφ : gradient (innerObj fHat lam θ) φ = 0 := by
    rw [gradient_innerObj lam θ φ (hdiff φ)]; exact hinner.gradient_innerSol hdiff θ
  have hgφ' : gradient (innerObj fHat lam θ) φ' = lam • (θ' - θ) := by
    have hsplit : gradient fHat φ' + lam • (φ' - θ) =
        (gradient fHat φ' + lam • (φ' - θ')) + lam • (θ' - θ) := by simp only [smul_sub]; abel
    rw [gradient_innerObj lam θ φ' (hdiff φ'), hsplit,
      hinner.gradient_innerSol hdiff θ', zero_add]
  rw [hgφ, hgφ', zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, norm_sub_rev θ' θ] at hmono
  rwa [div_mul_eq_mul_div, le_div_iff₀' hμ]

/-- Nonnegative-`lam` form `(lam / μ) * ‖θ - θ'‖` of `norm_innerSol_sub_le`. -/
theorem norm_innerSol_sub_le_of_nonneg {lam μ : ℝ} {fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (hdiff : Differentiable ℝ fHat)
    (hlam : 0 ≤ lam) (θ θ' : H) :
    ‖innerSol fHat lam θ - innerSol fHat lam θ'‖ ≤ (lam / μ) * ‖θ - θ'‖ := by
  simpa [abs_of_nonneg hlam] using norm_innerSol_sub_le hinner hdiff θ θ'

/-- Under `TrainRegularity LHat₁ LHat₂ fHat`, `0 < lam`, and `2 * LHat₁ ≤ lam`, `innerSol` is
`2`-Lipschitz. -/
theorem norm_innerSol_sub_le_two_mul {LHat₁ LHat₂ lam : ℝ} {fHat : H → ℝ}
    (htrain : TrainRegularity LHat₁ LHat₂ fHat) (hlam_pos : 0 < lam) (hlam : 2 * LHat₁ ≤ lam)
    (θ θ' : H) :
    ‖innerSol fHat lam θ - innerSol fHat lam θ'‖ ≤ 2 * ‖θ - θ'‖ := by
  have hlt : LHat₁ < lam := by linarith [htrain.nonneg_LHat₁]
  have hbound := norm_innerSol_sub_le_of_nonneg (htrain.isInnerStronglyConvex_of_lt hlt)
    htrain.differentiable hlam_pos.le θ θ'
  have hdiv : lam / (lam - LHat₁) ≤ 2 := by rw [div_le_iff₀ (sub_pos.mpr hlt)]; linarith
  exact hbound.trans (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _))

/-- Perturbation stability `‖perturbedSol f fHat lam ν θ - innerSol fHat lam θ‖ ≤ (|ν| * L₀) / μ`
whenever `|ν| * L₁ < μ`. -/
theorem norm_perturbedSol_sub_innerSol_le {L₀ L₁ lam μ ν : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htest : TestRegularity L₀ L₁ f)
    (hdiff : Differentiable ℝ fHat) (hν : |ν| * L₁ < μ) (θ : H) :
    ‖perturbedSol f fHat lam ν θ - innerSol fHat lam θ‖ ≤ (|ν| * L₀) / μ := by
  obtain ⟨hμ, hsc⟩ := (isInnerStronglyConvex_iff lam μ fHat).mp hinner
  set zν := perturbedSol f fHat lam ν θ; set z₀ := innerSol fHat lam θ
  have hdiff_obj : Differentiable ℝ (innerObj fHat lam θ) := fun z ↦
    (hasGradientAt_innerObj lam θ z (hdiff z).hasGradientAt).differentiableAt
  have hmono := strongConvexOn_mul_norm_le_norm_gradient_sub (hsc θ) hdiff_obj zν z₀
  have hgz₀ : gradient (innerObj fHat lam θ) z₀ = 0 := by
    rw [gradient_innerObj lam θ z₀ (hdiff z₀)]; exact hinner.gradient_innerSol hdiff θ
  have hgzν : gradient (innerObj fHat lam θ) zν = -(ν • gradient f zν) := by
    have hstat := gradient_perturbedInnerObj_perturbedSol hinner htest hdiff hν θ
    rw [gradient_innerObj lam θ zν (hdiff zν)]
    have hgoal : (gradient fHat zν + lam • (zν - θ)) - -(ν • gradient f zν) =
        ν • gradient f zν + gradient fHat zν + lam • (zν - θ) := by abel
    exact sub_eq_zero.mp (hgoal.trans hstat)
  rw [hgzν, hgz₀, sub_zero, norm_neg, norm_smul, Real.norm_eq_abs] at hmono
  exact (le_div_iff₀' hμ).mpr
    (hmono.trans (mul_le_mul_of_nonneg_left (htest.norm_grad_le zν) (abs_nonneg ν)))

/-- Specialization of `norm_perturbedSol_sub_innerSol_le` under `2 * LHat₁ ≤ lam` and `0 < lam`,
giving `‖perturbedSol f fHat lam ν θ - innerSol fHat lam θ‖ ≤ (2 * |ν| * L₀) / lam`. -/
theorem norm_perturbedSol_sub_innerSol_le_two_mul {L₀ L₁ LHat₁ LHat₂ lam ν : ℝ} {f fHat : H → ℝ}
    (htrain : TrainRegularity LHat₁ LHat₂ fHat) (htest : TestRegularity L₀ L₁ f)
    (hlam_pos : 0 < lam) (hlam : 2 * LHat₁ ≤ lam) (hν : |ν| * L₁ < lam - LHat₁) (θ : H) :
    ‖perturbedSol f fHat lam ν θ - innerSol fHat lam θ‖ ≤ (2 * |ν| * L₀) / lam := by
  have hlt : LHat₁ < lam := by linarith [htrain.nonneg_LHat₁]
  have hbound := norm_perturbedSol_sub_innerSol_le (htrain.isInnerStronglyConvex_of_lt hlt)
    htest htrain.differentiable hν θ
  have hnum : 0 ≤ |ν| * L₀ := mul_nonneg (abs_nonneg ν) htest.nonneg_L₀
  refine hbound.trans ?_
  rw [div_le_div_iff₀ (sub_pos.mpr hlt) hlam_pos]; nlinarith

/-- Local Lipschitz bound in the perturbation parameter `ν` whenever `|ν₁| * L₁ < μ` and
`|ν₂| * L₁ < μ`. -/
theorem norm_perturbedSol_sub_le {L₀ L₁ lam μ ν₁ ν₂ : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htest : TestRegularity L₀ L₁ f)
    (hdiff : Differentiable ℝ fHat) (hν₁ : |ν₁| * L₁ < μ) (hν₂ : |ν₂| * L₁ < μ) (θ : H) :
    ‖perturbedSol f fHat lam ν₂ θ - perturbedSol f fHat lam ν₁ θ‖ ≤
      (|ν₂ - ν₁| * L₀) / (μ - |ν₁| * L₁) := by
  set z₁ := perturbedSol f fHat lam ν₁ θ; set z₂ := perturbedSol f fHat lam ν₂ θ
  have hsc := perturbedInnerObj_strongConvexOn hinner htest (ν := ν₁) θ
  have hdiff_pert : Differentiable ℝ (perturbedInnerObj f fHat lam ν₁ θ) := fun z ↦
    (hasGradientAt_perturbedInnerObj lam ν₁ θ z (htest.differentiable z).hasGradientAt
      (hdiff z).hasGradientAt).differentiableAt
  have hmono := strongConvexOn_mul_norm_le_norm_gradient_sub hsc hdiff_pert z₂ z₁
  have hgz₁ : gradient (perturbedInnerObj f fHat lam ν₁ θ) z₁ = 0 := by
    rw [gradient_perturbedInnerObj lam ν₁ θ z₁ (htest.differentiable z₁) (hdiff z₁)]
    exact gradient_perturbedInnerObj_perturbedSol hinner htest hdiff hν₁ θ
  have hgz₂ : gradient (perturbedInnerObj f fHat lam ν₁ θ) z₂ = (ν₁ - ν₂) • gradient f z₂ := by
    have hstat₂ := gradient_perturbedInnerObj_perturbedSol hinner htest hdiff hν₂ θ
    have hsplit : ν₁ • gradient f z₂ + gradient fHat z₂ + lam • (z₂ - θ) =
        (ν₂ • gradient f z₂ + gradient fHat z₂ + lam • (z₂ - θ)) +
          (ν₁ - ν₂) • gradient f z₂ := by rw [sub_smul]; abel
    rw [gradient_perturbedInnerObj lam ν₁ θ z₂ (htest.differentiable z₂) (hdiff z₂),
      hsplit, hstat₂, zero_add]
  rw [hgz₂, hgz₁, sub_zero, norm_smul, Real.norm_eq_abs, abs_sub_comm ν₁ ν₂] at hmono
  exact (le_div_iff₀' (sub_pos.mpr hν₁)).mpr
    (hmono.trans (mul_le_mul_of_nonneg_left (htest.norm_grad_le z₂) (abs_nonneg _)))

end Stability

/-! ### Inner and Perturbed Hessian Operators, Coercivity, Self-Adjointness, and Inverses -/

section Hessians

private lemma norm_ringInverse_le_of_coercive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ v : H, c * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ) : ‖Ring.inverse T‖ ≤ c⁻¹ :=
  ContinuousLinearMap.norm_ringInverse_le_of_forall_norm_le (inv_nonneg.mpr hc.le) fun x ↦
    (le_inv_mul_iff₀ hc).mpr (ContinuousLinearMap.mul_norm_le_norm_apply_of_coercive T
      (fun z ↦ by simpa using hcoer z) x)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Proximal inner Hessian operator `∇² fHat(φ) + lam • I` on `H`. -/
noncomputable def innerHessian (fHat : H → ℝ) (lam : ℝ) (φ : H) : H →L[ℝ] H :=
  fderiv ℝ (gradient fHat) φ + lam • ContinuousLinearMap.id ℝ H

theorem innerHessian_def (fHat : H → ℝ) (lam : ℝ) (φ : H) :
    innerHessian fHat lam φ =
      fderiv ℝ (gradient fHat) φ + lam • ContinuousLinearMap.id ℝ H := by rfl

@[simp, grind =] theorem innerHessian_apply (fHat : H → ℝ) (lam : ℝ) (φ v : H) :
    innerHessian fHat lam φ v = fderiv ℝ (gradient fHat) φ v + lam • v := by rfl

/-- Perturbed proximal inner Hessian operator `ν • ∇² f(φ) + ∇² fHat(φ) + lam • I` on `H`. -/
noncomputable def perturbedHessian (f fHat : H → ℝ) (lam ν : ℝ) (φ : H) : H →L[ℝ] H :=
  ν • fderiv ℝ (gradient f) φ + fderiv ℝ (gradient fHat) φ + lam • ContinuousLinearMap.id ℝ H

theorem perturbedHessian_def (f fHat : H → ℝ) (lam ν : ℝ) (φ : H) :
    perturbedHessian f fHat lam ν φ =
      ν • fderiv ℝ (gradient f) φ + fderiv ℝ (gradient fHat) φ +
        lam • ContinuousLinearMap.id ℝ H := by rfl

@[simp, grind =] theorem perturbedHessian_apply (f fHat : H → ℝ) (lam ν : ℝ) (φ v : H) :
    perturbedHessian f fHat lam ν φ v =
      ν • fderiv ℝ (gradient f) φ v + fderiv ℝ (gradient fHat) φ v + lam • v := by rfl

@[simp, grind =] theorem perturbedHessian_zero (f fHat : H → ℝ) (lam : ℝ) (φ : H) :
    perturbedHessian f fHat lam 0 φ = innerHessian fHat lam φ := by ext v; simp

private lemma isSelfAdjoint_fderiv_gradient {ψ : H → ℝ} (hψ : ContDiff ℝ 2 ψ) (φ : H) :
    IsSelfAdjoint (fderiv ℝ (gradient ψ) φ) := by
  have hd : Differentiable ℝ ψ := hψ.differentiable (by decide)
  have hd_grad : Differentiable ℝ (gradient ψ) :=
    (hψ.gradient_right (m := 1) le_rfl).differentiable one_ne_zero
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  exact TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Eventually.of_forall fun y ↦ hd y) (hd_grad φ).hasFDerivAt

private lemma isSelfAdjoint_smul_id (c : ℝ) :
    IsSelfAdjoint (c • ContinuousLinearMap.id ℝ H) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y; simp [real_inner_smul_left, inner_smul_right]

private lemma coercive_of_strongConvexOn_hasFDerivAt_gradient {c : ℝ} {ψ : H → ℝ}
    {T : H →L[ℝ] H} {φ : H} (hconv : StrongConvexOn univ c ψ) (hdiff : Differentiable ℝ ψ)
    (hT : HasFDerivAt (gradient ψ) T φ) (v : H) :
    c * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ := by
  have hF_conv : ConvexOn ℝ univ (fun z : H ↦ ψ z - c / (2 : ℝ) * ‖z‖ ^ 2) :=
    strongConvexOn_iff_convex.mp hconv
  have hF_grad : ∀ z : H,
      HasGradientAt (fun y : H ↦ ψ y - c / (2 : ℝ) * ‖y‖ ^ 2) (gradient ψ z - c • z) z := by
    intro z
    have hq : HasGradientAt (fun y : H ↦ (-c) / 2 * ‖y‖ ^ 2) ((-c) • z) z := by
      simpa using TauCeti.hasGradientAt_mul_norm_sq_add (-c) 0 z
    have hfun : (fun y : H ↦ ψ y - c / (2 : ℝ) * ‖y‖ ^ 2) =
        fun y : H ↦ ψ y + (-c) / 2 * ‖y‖ ^ 2 := by ext y; ring
    rw [hfun, sub_eq_add_neg, ← neg_smul, hasGradientAt_iff_hasFDerivAt, map_add]
    exact (hasGradientAt_iff_hasFDerivAt.mp (hdiff z).hasGradientAt).add
      (hasGradientAt_iff_hasFDerivAt.mp hq)
  have hgrad_eq : gradient (fun y : H ↦ ψ y - c / (2 : ℝ) * ‖y‖ ^ 2) =
      fun z : H ↦ gradient ψ z - c • z := funext fun z ↦ (hF_grad z).gradient
  have hF_hess : HasFDerivAt (gradient (fun y : H ↦ ψ y - c / (2 : ℝ) * ‖y‖ ^ 2))
      (T - c • ContinuousLinearMap.id ℝ H) φ := by
    rw [hgrad_eq]; exact hT.sub ((hasFDerivAt_id φ).const_smul c)
  have hpos := hF_conv.isPositive_of_hasFDerivAt_gradient univ_mem
    (Eventually.of_forall fun y ↦ (hF_grad y).differentiableAt) hF_hess
  have hnonneg : 0 ≤ ⟪(T - c • ContinuousLinearMap.id ℝ H) v, v⟫_ℝ := by
    simpa using hpos.re_inner_nonneg_left v
  rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq] at hnonneg
  linarith

/-- Uniform `μ`-coercivity of `innerHessian fHat lam φ` under `IsInnerStronglyConvex` and
`TrainRegularity`. -/
theorem innerHessian_coercive {LHat₁ LHat₂ lam μ : ℝ} {fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (φ v : H) : μ * ‖v‖ ^ 2 ≤ ⟪innerHessian fHat lam φ v, v⟫_ℝ := by
  obtain ⟨_, hsc⟩ := (isInnerStronglyConvex_iff lam μ fHat).mp hinner
  have hdiff_obj : Differentiable ℝ (innerObj fHat lam 0) := fun z ↦
    (hasGradientAt_innerObj lam 0 z (htrain.differentiable z).hasGradientAt).differentiableAt
  have hgrad_eq : gradient (innerObj fHat lam 0) = fun z : H ↦ gradient fHat z + lam • z := by
    ext z; simp [gradient_innerObj lam 0 z (htrain.differentiable z)]
  have hT : HasFDerivAt (gradient (innerObj fHat lam 0)) (innerHessian fHat lam φ) φ := by
    rw [hgrad_eq, innerHessian_def]
    exact (htrain.differentiable_gradient φ).hasFDerivAt.add ((hasFDerivAt_id φ).const_smul lam)
  exact coercive_of_strongConvexOn_hasFDerivAt_gradient (hsc 0) hdiff_obj hT v

/-- Self-adjointness of `innerHessian fHat lam φ` under `TrainRegularity`. -/
theorem innerHessian_isSelfAdjoint {LHat₁ LHat₂ : ℝ} {fHat : H → ℝ}
    (htrain : TrainRegularity LHat₁ LHat₂ fHat) (lam : ℝ) (φ : H) :
    IsSelfAdjoint (innerHessian fHat lam φ) := by
  rw [innerHessian_def]
  exact (isSelfAdjoint_fderiv_gradient htrain.contDiff_two φ).add (isSelfAdjoint_smul_id lam)

/-- Invertibility (`IsUnit`) of `innerHessian fHat lam φ`. -/
theorem innerHessian_isUnit {LHat₁ LHat₂ lam μ : ℝ} {fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (φ : H) : IsUnit (innerHessian fHat lam φ) :=
  ContinuousLinearMap.isUnit_of_coercive (innerHessian fHat lam φ)
    ((isInnerStronglyConvex_iff lam μ fHat).mp hinner).1
    fun z ↦ by simpa using innerHessian_coercive hinner htrain φ z

/-- Right-inverse identity `innerHessian fHat lam φ (Ring.inverse (...) y) = y`. -/
theorem innerHessian_apply_inverse {LHat₁ LHat₂ lam μ : ℝ} {fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (φ y : H) : innerHessian fHat lam φ (Ring.inverse (innerHessian fHat lam φ) y) = y :=
  ContinuousLinearMap.apply_ringInverse_apply (innerHessian_isUnit hinner htrain φ) y

/-- Left-inverse identity `Ring.inverse (...) (innerHessian fHat lam φ x) = x`. -/
theorem inverse_innerHessian_apply {LHat₁ LHat₂ lam μ : ℝ} {fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (φ x : H) : Ring.inverse (innerHessian fHat lam φ) (innerHessian fHat lam φ x) = x :=
  ContinuousLinearMap.ringInverse_apply_apply (innerHessian_isUnit hinner htrain φ) x

/-- Self-adjointness of `Ring.inverse (innerHessian fHat lam φ)`. -/
theorem inverse_innerHessian_isSelfAdjoint {LHat₁ LHat₂ : ℝ} {fHat : H → ℝ}
    (htrain : TrainRegularity LHat₁ LHat₂ fHat) (lam : ℝ) (φ : H) :
    IsSelfAdjoint (Ring.inverse (innerHessian fHat lam φ)) := by
  rw [isSelfAdjoint_iff, ← Ring.inverse_star,
    isSelfAdjoint_iff.mp (innerHessian_isSelfAdjoint htrain lam φ)]

/-- Operator-norm bound `‖Ring.inverse (innerHessian fHat lam φ)‖ ≤ μ⁻¹`. -/
theorem norm_inverse_innerHessian_le {LHat₁ LHat₂ lam μ : ℝ} {fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (φ : H) : ‖Ring.inverse (innerHessian fHat lam φ)‖ ≤ μ⁻¹ :=
  norm_ringInverse_le_of_coercive ((isInnerStronglyConvex_iff lam μ fHat).mp hinner).1
    (innerHessian_coercive hinner htrain φ)

/-- Quadratic-form lower bound `(μ - |ν| * L₁) * ‖v‖ ^ 2 ≤ ⟪perturbedHessian ... v, v⟫_ℝ`. -/
theorem perturbedHessian_coercive {L₀ L₁ LHat₁ LHat₂ lam μ : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (htest : TestRegularity L₀ L₁ f) (hf : ContDiff ℝ 2 f) (ν : ℝ) (φ v : H) :
    (μ - |ν| * L₁) * ‖v‖ ^ 2 ≤ ⟪perturbedHessian f fHat lam ν φ v, v⟫_ℝ := by
  have hsc := perturbedInnerObj_strongConvexOn hinner htest (ν := ν) 0
  have hdiff_pert : Differentiable ℝ (perturbedInnerObj f fHat lam ν 0) := fun z ↦
    (hasGradientAt_perturbedInnerObj lam ν 0 z (htest.differentiable z).hasGradientAt
      (htrain.differentiable z).hasGradientAt).differentiableAt
  have hgrad_eq : gradient (perturbedInnerObj f fHat lam ν 0) =
      fun z : H ↦ ν • gradient f z + gradient fHat z + lam • z := by
    ext z; simp [gradient_perturbedInnerObj lam ν 0 z (htest.differentiable z)
      (htrain.differentiable z)]
  have hdf_grad : Differentiable ℝ (gradient f) :=
    (hf.gradient_right (m := 1) le_rfl).differentiable one_ne_zero
  have hT : HasFDerivAt (gradient (perturbedInnerObj f fHat lam ν 0))
      (perturbedHessian f fHat lam ν φ) φ := by
    rw [hgrad_eq, perturbedHessian_def]
    exact (((hdf_grad φ).hasFDerivAt.const_smul ν).add
      (htrain.differentiable_gradient φ).hasFDerivAt).add ((hasFDerivAt_id φ).const_smul lam)
  exact coercive_of_strongConvexOn_hasFDerivAt_gradient hsc hdiff_pert hT v

/-- Self-adjointness of `perturbedHessian f fHat lam ν φ` when `f` and `fHat` are `C^2`. -/
theorem perturbedHessian_isSelfAdjoint {LHat₁ LHat₂ : ℝ} {f fHat : H → ℝ}
    (htrain : TrainRegularity LHat₁ LHat₂ fHat) (hf : ContDiff ℝ 2 f) (lam ν : ℝ) (φ : H) :
    IsSelfAdjoint (perturbedHessian f fHat lam ν φ) := by
  have hνf : IsSelfAdjoint (ν • fderiv ℝ (gradient f) φ) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_fderiv_gradient hf φ)
    intro x y
    change ⟪ν • fderiv ℝ (gradient f) φ x, y⟫_ℝ = ⟪x, ν • fderiv ℝ (gradient f) φ y⟫_ℝ
    rw [real_inner_smul_left, inner_smul_right]
    exact congrArg (ν * ·) (hsym x y)
  rw [perturbedHessian_def]
  exact (hνf.add (isSelfAdjoint_fderiv_gradient htrain.contDiff_two φ)).add
    (isSelfAdjoint_smul_id lam)

/-- Invertibility (`IsUnit`) of `perturbedHessian f fHat lam ν φ` whenever `|ν| * L₁ < μ`. -/
theorem perturbedHessian_isUnit {L₀ L₁ LHat₁ LHat₂ lam μ ν : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (htest : TestRegularity L₀ L₁ f) (hf : ContDiff ℝ 2 f) (hν : |ν| * L₁ < μ) (φ : H) :
    IsUnit (perturbedHessian f fHat lam ν φ) :=
  ContinuousLinearMap.isUnit_of_coercive (perturbedHessian f fHat lam ν φ) (sub_pos.mpr hν)
    fun z ↦ by simpa using perturbedHessian_coercive hinner htrain htest hf ν φ z

/-- Right-inverse identity for `perturbedHessian f fHat lam ν φ`. -/
theorem perturbedHessian_apply_inverse {L₀ L₁ LHat₁ LHat₂ lam μ ν : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (htest : TestRegularity L₀ L₁ f) (hf : ContDiff ℝ 2 f) (hν : |ν| * L₁ < μ) (φ y : H) :
    perturbedHessian f fHat lam ν φ (Ring.inverse (perturbedHessian f fHat lam ν φ) y) = y :=
  ContinuousLinearMap.apply_ringInverse_apply
    (perturbedHessian_isUnit hinner htrain htest hf hν φ) y

/-- Left-inverse identity for `perturbedHessian f fHat lam ν φ`. -/
theorem inverse_perturbedHessian_apply {L₀ L₁ LHat₁ LHat₂ lam μ ν : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (htest : TestRegularity L₀ L₁ f) (hf : ContDiff ℝ 2 f) (hν : |ν| * L₁ < μ) (φ x : H) :
    Ring.inverse (perturbedHessian f fHat lam ν φ) (perturbedHessian f fHat lam ν φ x) = x :=
  ContinuousLinearMap.ringInverse_apply_apply
    (perturbedHessian_isUnit hinner htrain htest hf hν φ) x

/-- Self-adjointness of `Ring.inverse (perturbedHessian f fHat lam ν φ)`. -/
theorem inverse_perturbedHessian_isSelfAdjoint {LHat₁ LHat₂ : ℝ} {f fHat : H → ℝ}
    (htrain : TrainRegularity LHat₁ LHat₂ fHat) (hf : ContDiff ℝ 2 f) (lam ν : ℝ) (φ : H) :
    IsSelfAdjoint (Ring.inverse (perturbedHessian f fHat lam ν φ)) := by
  rw [isSelfAdjoint_iff, ← Ring.inverse_star,
    isSelfAdjoint_iff.mp (perturbedHessian_isSelfAdjoint htrain hf lam ν φ)]

/-- Operator-norm bound `‖Ring.inverse (perturbedHessian f fHat lam ν φ)‖ ≤ (μ - |ν| * L₁)⁻¹`
whenever `|ν| * L₁ < μ`. -/
theorem norm_inverse_perturbedHessian_le {L₀ L₁ LHat₁ LHat₂ lam μ ν : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (htest : TestRegularity L₀ L₁ f) (hf : ContDiff ℝ 2 f) (hν : |ν| * L₁ < μ) (φ : H) :
    ‖Ring.inverse (perturbedHessian f fHat lam ν φ)‖ ≤ (μ - |ν| * L₁)⁻¹ :=
  norm_ringInverse_le_of_coercive (sub_pos.mpr hν)
    (perturbedHessian_coercive hinner htrain htest hf ν φ)

end Hessians

/-! ### Implicit Meta-Gradient Formula, Linear System, and Fixed-Point Identity -/

section ImplicitHelpers

private lemma clm_comp_isLittleO {α E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup G] {l : Filter α}
    (L : E →L[ℝ] F) {u : α → E} {v : α → G} (hu : u =o[l] v) :
    (fun x ↦ L (u x)) =o[l] v :=
  (L.isBigO_comp u l).trans_isLittleO hu

private lemma tendsto_and_fderiv_isLittleO_of_isBigO {E F G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : F → G} {Φ' : F →L[ℝ] G} {z : E → F} {x₀ : E} {z₀ : F}
    (hΦ : HasFDerivAt Φ Φ' z₀) (hz : (fun x ↦ z x - z₀) =O[𝓝 x₀] (fun x ↦ x - x₀)) :
    Tendsto z (𝓝 x₀) (𝓝 z₀) ∧
      (fun x ↦ Φ (z x) - Φ z₀ - Φ' (z x - z₀)) =o[𝓝 x₀] (fun x ↦ x - x₀) := by
  have htend : Tendsto z (𝓝 x₀) (𝓝 z₀) :=
    tendsto_sub_nhds_zero_iff.mp (hz.trans_tendsto (tendsto_sub_nhds_zero_iff.mpr tendsto_id))
  exact ⟨htend, (hΦ.isLittleO.comp_tendsto htend).trans_isBigO hz⟩

end ImplicitHelpers

section ImplicitMetaGradient
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Fréchet derivative of `innerSol fHat lam` at `θ`, equal to
`lam • Ring.inverse (innerHessian fHat lam (innerSol fHat lam θ))`. -/
theorem hasFDerivAt_innerSol {LHat₁ LHat₂ lam μ : ℝ} {fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (θ : H) :
    HasFDerivAt (innerSol fHat lam)
      (lam • Ring.inverse (innerHessian fHat lam (innerSol fHat lam θ))) θ := by
  set φ₀ := innerSol fHat lam θ
  set A := innerHessian fHat lam φ₀; set Ainv := Ring.inverse A
  have hA_unit : IsUnit A := innerHessian_isUnit hinner htrain φ₀
  have hbigO : (fun θ' : H ↦ innerSol fHat lam θ' - φ₀) =O[𝓝 θ] (fun θ' : H ↦ θ' - θ) :=
    IsBigO.of_bound (|lam| / μ) (Eventually.of_forall fun θ' ↦
      norm_innerSol_sub_le hinner htrain.differentiable θ' θ)
  have ⟨_, hr_comp⟩ := tendsto_and_fderiv_isLittleO_of_isBigO
    (htrain.differentiable_gradient φ₀).hasFDerivAt hbigO
  rw [hasFDerivAt_iff_isLittleO]
  refine (clm_comp_isLittleO (-Ainv) hr_comp).congr' (Eventually.of_forall fun θ' ↦ ?_)
    EventuallyEq.rfl
  set φ := innerSol fHat lam θ'
  have hstat : (gradient fHat φ + lam • (φ - θ')) - (gradient fHat φ₀ + lam • (φ₀ - θ)) = 0 := by
    rw [hinner.gradient_innerSol htrain.differentiable θ',
      hinner.gradient_innerSol htrain.differentiable θ, sub_self]
  have hlin : A (φ - φ₀) + (gradient fHat φ - gradient fHat φ₀ -
      fderiv ℝ (gradient fHat) φ₀ (φ - φ₀)) = lam • (θ' - θ) := by
    rw [show A (φ - φ₀) = fderiv ℝ (gradient fHat) φ₀ (φ - φ₀) + lam • (φ - φ₀) from
      innerHessian_apply fHat lam φ₀ (φ - φ₀)]
    have halg : (gradient fHat φ + lam • (φ - θ')) - (gradient fHat φ₀ + lam • (φ₀ - θ)) =
        (fderiv ℝ (gradient fHat) φ₀ (φ - φ₀) + lam • (φ - φ₀) +
          (gradient fHat φ - gradient fHat φ₀ - fderiv ℝ (gradient fHat) φ₀ (φ - φ₀))) -
          lam • (θ' - θ) := by simp only [smul_sub]; abel
    rw [halg] at hstat; exact sub_eq_zero.mp hstat
  have happ := congrArg Ainv hlin
  rw [map_add, ContinuousLinearMap.ringInverse_apply_apply hA_unit, map_smul] at happ
  simp only [smul_apply, neg_apply]
  have hgoal : -Ainv (gradient fHat φ - gradient fHat φ₀ -
      fderiv ℝ (gradient fHat) φ₀ (φ - φ₀)) - (φ - φ₀ - lam • Ainv (θ' - θ)) =
      -((φ - φ₀ + Ainv (gradient fHat φ - gradient fHat φ₀ -
        fderiv ℝ (gradient fHat) φ₀ (φ - φ₀))) - lam • Ainv (θ' - θ)) := by abel
  exact sub_eq_zero.mp (hgoal.trans (neg_eq_zero.mpr (sub_eq_zero.mpr happ)))

/-- Implicit meta-gradient characterization `HasGradientAt` for `bmamlTaskObj f fHat lam`. -/
theorem hasGradientAt_bmamlTaskObj {LHat₁ LHat₂ lam μ : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (hf : Differentiable ℝ f) (θ : H) :
    HasGradientAt (bmamlTaskObj f fHat lam)
      (lam • Ring.inverse (innerHessian fHat lam (innerSol fHat lam θ))
        (gradient f (innerSol fHat lam θ))) θ := by
  set φ₀ := innerSol fHat lam θ
  set Ainv := Ring.inverse (innerHessian fHat lam φ₀)
  have hcomp : HasFDerivAt (bmamlTaskObj f fHat lam)
      ((InnerProductSpace.toDual ℝ H (gradient f φ₀)).comp (lam • Ainv)) θ := by
    rw [bmamlTaskObj_def]
    exact (hasGradientAt_iff_hasFDerivAt.mp (hf φ₀).hasGradientAt).comp θ
      (hasFDerivAt_innerSol hinner htrain θ)
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (inverse_innerHessian_isSelfAdjoint htrain lam φ₀)
  have hdual : (InnerProductSpace.toDual ℝ H (gradient f φ₀)).comp (lam • Ainv) =
      InnerProductSpace.toDual ℝ H (lam • Ainv (gradient f φ₀)) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      InnerProductSpace.toDual_apply_apply, inner_smul_right, real_inner_smul_left]
    have hsym_eq : ⟪Ainv (gradient f φ₀), v⟫_ℝ = ⟪gradient f φ₀, Ainv v⟫_ℝ :=
      hsym (gradient f φ₀) v
    rw [hsym_eq]
  rw [hasGradientAt_iff_hasFDerivAt, ← hdual]; exact hcomp

/-- Explicit formula for `gradient (bmamlTaskObj f fHat lam) θ`. -/
theorem gradient_bmamlTaskObj {LHat₁ LHat₂ lam μ : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (hf : Differentiable ℝ f) (θ : H) :
    gradient (bmamlTaskObj f fHat lam) θ =
      lam • Ring.inverse (innerHessian fHat lam (innerSol fHat lam θ))
        (gradient f (innerSol fHat lam θ)) :=
  (hasGradientAt_bmamlTaskObj hinner htrain hf θ).gradient

private lemma innerHessian_eq_smul_id_add {fHat : H → ℝ} {lam : ℝ} (hlam : lam ≠ 0) (φ : H) :
    innerHessian fHat lam φ =
      lam • (ContinuousLinearMap.id ℝ H + lam⁻¹ • fderiv ℝ (gradient fHat) φ) := by
  ext v; simp [innerHessian_apply, smul_add, smul_inv_smul₀ hlam, add_comm]

private lemma isUnit_id_add_inv_smul_hessian {LHat₁ LHat₂ lam μ : ℝ} {fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (hlam : lam ≠ 0) (φ : H) :
    IsUnit (ContinuousLinearMap.id ℝ H + lam⁻¹ • fderiv ℝ (gradient fHat) φ) := by
  set B := ContinuousLinearMap.id ℝ H + lam⁻¹ • fderiv ℝ (gradient fHat) φ
  have hu := innerHessian_isUnit hinner htrain φ
  refine isUnit_iff_exists.mpr ⟨lam • Ring.inverse (innerHessian fHat lam φ), ?_, ?_⟩
  · ext v
    change B (lam • Ring.inverse (innerHessian fHat lam φ) v) = v
    have hB : B = lam⁻¹ • innerHessian fHat lam φ := by
      rw [innerHessian_eq_smul_id_add hlam φ, inv_smul_smul₀ hlam]
    rw [hB, smul_apply, map_smul, ContinuousLinearMap.apply_ringInverse_apply hu,
      inv_smul_smul₀ hlam]
  · ext v
    change (lam • Ring.inverse (innerHessian fHat lam φ)) (B v) = v
    have hBv : lam • B v = innerHessian fHat lam φ v := by
      rw [innerHessian_eq_smul_id_add hlam φ, smul_apply]
    rw [smul_apply, ← map_smul, hBv, ContinuousLinearMap.ringInverse_apply_apply hu]

/-- Normalized implicit meta-gradient formula
`(I + lam⁻¹ • ∇² fHat(φStar(θ)))⁻¹ (∇ f(φStar(θ)))` when `lam ≠ 0`. -/
theorem gradient_bmamlTaskObj_eq_inverse_id_add {LHat₁ LHat₂ lam μ : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (hf : Differentiable ℝ f) (hlam : lam ≠ 0) (θ : H) :
    gradient (bmamlTaskObj f fHat lam) θ =
      Ring.inverse (ContinuousLinearMap.id ℝ H +
          lam⁻¹ • fderiv ℝ (gradient fHat) (innerSol fHat lam θ))
        (gradient f (innerSol fHat lam θ)) := by
  rw [gradient_bmamlTaskObj hinner htrain hf θ,
    innerHessian_eq_smul_id_add hlam (innerSol fHat lam θ)]
  rw [ContinuousLinearMap.ringInverse_eq_inverse, ContinuousLinearMap.inverse_smul,
    ← ContinuousLinearMap.ringInverse_eq_inverse, smul_apply, smul_inv_smul₀ hlam]

/-- Linear-system characterization `(I + lam⁻¹ • ∇² fHat(φStar(θ))) v = ∇ f(φStar(θ)) ↔
v = gradient (bmamlTaskObj f fHat lam) θ` when `lam ≠ 0`. -/
theorem gradient_bmamlTaskObj_linear_system_iff {LHat₁ LHat₂ lam μ : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (hf : Differentiable ℝ f) (hlam : lam ≠ 0) (θ v : H) :
    (ContinuousLinearMap.id ℝ H +
        lam⁻¹ • fderiv ℝ (gradient fHat) (innerSol fHat lam θ)) v =
      gradient f (innerSol fHat lam θ) ↔
      v = gradient (bmamlTaskObj f fHat lam) θ := by
  have hB := isUnit_id_add_inv_smul_hessian hinner htrain hlam (innerSol fHat lam θ)
  rw [gradient_bmamlTaskObj_eq_inverse_id_add hinner htrain hf hlam θ]
  exact ⟨fun hv ↦ by rw [← hv, ContinuousLinearMap.ringInverse_apply_apply hB],
    fun hv ↦ by rw [hv, ContinuousLinearMap.apply_ringInverse_apply hB]⟩

/-- Fixed-point identity `∇ F_i(θ) = ∇ f_i(φStar(θ)) - lam⁻¹ • ∇² fHat_i(φStar(θ)) (∇ F_i(θ))`
when `lam ≠ 0`. -/
theorem gradient_bmamlTaskObj_fixedPoint {LHat₁ LHat₂ lam μ : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (hf : Differentiable ℝ f) (hlam : lam ≠ 0) (θ : H) :
    gradient (bmamlTaskObj f fHat lam) θ =
      gradient f (innerSol fHat lam θ) -
        lam⁻¹ • fderiv ℝ (gradient fHat) (innerSol fHat lam θ)
          (gradient (bmamlTaskObj f fHat lam) θ) := by
  have hsys := (gradient_bmamlTaskObj_linear_system_iff hinner htrain hf hlam θ
    (gradient (bmamlTaskObj f fHat lam) θ)).mpr rfl
  simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply] at hsys
  exact eq_sub_of_add_eq hsys

/-- Uniform bound `‖gradient (bmamlTaskObj f fHat lam) θ‖ ≤ (|lam| * L₀) / μ` under
`IsInnerStronglyConvex`, `TrainRegularity`, and `TestRegularity`. -/
theorem norm_gradient_bmamlTaskObj_le {L₀ L₁ LHat₁ LHat₂ lam μ : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (htest : TestRegularity L₀ L₁ f) (θ : H) :
    ‖gradient (bmamlTaskObj f fHat lam) θ‖ ≤ (|lam| * L₀) / μ := by
  have hμ : 0 < μ := ((isInnerStronglyConvex_iff lam μ fHat).mp hinner).1
  rw [gradient_bmamlTaskObj hinner htrain htest.differentiable θ, norm_smul, Real.norm_eq_abs]
  set φ₀ := innerSol fHat lam θ
  have hop := (ContinuousLinearMap.le_opNorm
    (Ring.inverse (innerHessian fHat lam φ₀)) (gradient f φ₀)).trans
    (mul_le_mul (norm_inverse_innerHessian_le hinner htrain φ₀) (htest.norm_grad_le φ₀)
      (norm_nonneg _) (inv_nonneg.mpr hμ.le))
  have hmul := mul_le_mul_of_nonneg_left hop (abs_nonneg lam)
  rwa [← mul_assoc, mul_comm |lam| μ⁻¹, mul_assoc, inv_mul_eq_div] at hmul

/-- Nonnegative-`lam` form `(lam * L₀) / μ` of `norm_gradient_bmamlTaskObj_le`. -/
theorem norm_gradient_bmamlTaskObj_le_of_nonneg {L₀ L₁ LHat₁ LHat₂ lam μ : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (htest : TestRegularity L₀ L₁ f) (hlam : 0 ≤ lam) (θ : H) :
    ‖gradient (bmamlTaskObj f fHat lam) θ‖ ≤ (lam * L₀) / μ := by
  simpa [abs_of_nonneg hlam] using norm_gradient_bmamlTaskObj_le hinner htrain htest θ

/-- Meta-gradient characterization `HasGradientAt` for the `M`-task empirical outer objective
`bmamlObj f fHat lam`. -/
theorem hasGradientAt_bmamlObj {M : ℕ} {LHat₁ LHat₂ μ : Fin M → ℝ} {lam : ℝ}
    {f fHat : Fin M → H → ℝ}
    (hinner : ∀ i : Fin M, IsInnerStronglyConvex lam (μ i) (fHat i))
    (htrain : ∀ i : Fin M, TrainRegularity (LHat₁ i) (LHat₂ i) (fHat i))
    (hf : ∀ i : Fin M, Differentiable ℝ (f i)) (θ : H) :
    HasGradientAt (bmamlObj f fHat lam)
      ((M : ℝ)⁻¹ • ∑ i : Fin M, gradient (bmamlTaskObj (f i) (fHat i) lam) θ) θ := by
  have hfn : bmamlObj f fHat lam =
      (M : ℝ)⁻¹ • ∑ i : Fin M, bmamlTaskObj (f i) (fHat i) lam := by
    ext z; simp [bmamlObj_apply, Finset.sum_apply, smul_eq_mul]
  rw [hfn, hasGradientAt_iff_hasFDerivAt, map_smul, map_sum]
  exact (HasFDerivAt.sum fun i _ ↦ hasGradientAt_iff_hasFDerivAt.mp
    ((hasGradientAt_bmamlTaskObj (hinner i) (htrain i) (hf i) θ).gradient ▸
      hasGradientAt_bmamlTaskObj (hinner i) (htrain i) (hf i) θ)).const_smul (M : ℝ)⁻¹

/-- Empirical `M`-task meta-gradient identity `gradient (bmamlObj f fHat lam) θ =
(M : ℝ)⁻¹ • ∑ i, gradient (bmamlTaskObj (f i) (fHat i) lam) θ`. -/
theorem gradient_bmamlObj {M : ℕ} {LHat₁ LHat₂ μ : Fin M → ℝ} {lam : ℝ}
    {f fHat : Fin M → H → ℝ}
    (hinner : ∀ i : Fin M, IsInnerStronglyConvex lam (μ i) (fHat i))
    (htrain : ∀ i : Fin M, TrainRegularity (LHat₁ i) (LHat₂ i) (fHat i))
    (hf : ∀ i : Fin M, Differentiable ℝ (f i)) (θ : H) :
    gradient (bmamlObj f fHat lam) θ =
      (M : ℝ)⁻¹ • ∑ i : Fin M, gradient (bmamlTaskObj (f i) (fHat i) lam) θ :=
  (hasGradientAt_bmamlObj hinner htrain hf θ).gradient

end ImplicitMetaGradient

/-! ### Perturbation Solution-Path Derivative and Perturbation Meta-Gradient Identity -/

section PerturbationDerivative
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma eventually_abs_mul_lt {L₁ μ ν : ℝ} (hν : |ν| * L₁ < μ) :
    ∀ᶠ s : ℝ in 𝓝 ν, |s| * L₁ < μ :=
  ((continuous_abs.mul continuous_const).tendsto ν).eventually (gt_mem_nhds hν)

/-- Derivative of `ν ↦ perturbedSol f fHat lam ν θ` at `ν = 0` under `IsInnerStronglyConvex`,
`TrainRegularity`, and `TestRegularity` (without requiring second derivatives of `f`). -/
theorem hasDerivAt_perturbedSol_zero {L₀ L₁ LHat₁ LHat₂ lam μ : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (htest : TestRegularity L₀ L₁ f) (θ : H) :
    HasDerivAt (fun ν ↦ perturbedSol f fHat lam ν θ)
      (-(Ring.inverse (innerHessian fHat lam (innerSol fHat lam θ))
        (gradient f (innerSol fHat lam θ)))) 0 := by
  have hμ : 0 < μ := ((isInnerStronglyConvex_iff lam μ fHat).mp hinner).1
  set z₀ := innerSol fHat lam θ
  set A₀ := innerHessian fHat lam z₀; set Ainv := Ring.inverse A₀
  have hA_unit : IsUnit A₀ := innerHessian_isUnit hinner htrain z₀
  have hev_lt : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), |s| * L₁ < μ :=
    eventually_abs_mul_lt (by simpa using hμ : |(0 : ℝ)| * L₁ < μ)
  have hbigO : (fun s : ℝ ↦ perturbedSol f fHat lam s θ - z₀) =O[𝓝 0] (fun s : ℝ ↦ s - 0) := by
    refine IsBigO.of_bound (L₀ / μ) ?_
    filter_upwards [hev_lt] with s hs
    simpa [Real.norm_eq_abs, sub_zero, mul_div_right_comm, mul_comm] using
      norm_perturbedSol_sub_innerSol_le hinner htest htrain.differentiable hs θ
  have ⟨htend_z, hr_o⟩ := tendsto_and_fderiv_isLittleO_of_isBigO
    (htrain.differentiable_gradient z₀).hasFDerivAt hbigO
  have hgf_tend : Tendsto (fun s : ℝ ↦ gradient f (perturbedSol f fHat lam s θ) -
      gradient f z₀) (𝓝 0) (𝓝 0) := by
    refine squeeze_zero_norm (fun s ↦ htest.lipschitz_grad _ _) ?_
    simpa using ((tendsto_sub_nhds_zero_iff.mpr htend_z).norm).const_mul L₁
  have hgf_o : (fun s : ℝ ↦ s • (gradient f (perturbedSol f fHat lam s θ) - gradient f z₀))
      =o[𝓝 0] (fun s : ℝ ↦ s - 0) :=
    ((isBigO_refl (fun s : ℝ ↦ s) (𝓝 0)).smul_isLittleO
      ((isLittleO_one_iff (F := ℝ)).mpr hgf_tend)).congr_right fun s ↦ by simp
  rw [hasDerivAt_iff_isLittleO]
  refine (clm_comp_isLittleO (-Ainv) (hr_o.add hgf_o)).congr' ?_ EventuallyEq.rfl
  filter_upwards [hev_lt] with s hs
  set zs := perturbedSol f fHat lam s θ
  rw [perturbedSol_zero]
  have hstat : (s • gradient f zs + gradient fHat zs + lam • (zs - θ)) -
      (gradient fHat z₀ + lam • (z₀ - θ)) = 0 := by
    rw [gradient_perturbedInnerObj_perturbedSol hinner htest htrain.differentiable hs θ,
      hinner.gradient_innerSol htrain.differentiable θ, sub_self]
  have hlin : A₀ (zs - z₀) + s • gradient f z₀ +
      ((gradient fHat zs - gradient fHat z₀ - fderiv ℝ (gradient fHat) z₀ (zs - z₀)) +
        s • (gradient f zs - gradient f z₀)) = 0 := by
    rw [show A₀ (zs - z₀) = fderiv ℝ (gradient fHat) z₀ (zs - z₀) + lam • (zs - z₀) from
      innerHessian_apply fHat lam z₀ (zs - z₀)]
    have halg : (s • gradient f zs + gradient fHat zs + lam • (zs - θ)) -
        (gradient fHat z₀ + lam • (z₀ - θ)) =
        (fderiv ℝ (gradient fHat) z₀ (zs - z₀) + lam • (zs - z₀)) + s • gradient f z₀ +
          ((gradient fHat zs - gradient fHat z₀ - fderiv ℝ (gradient fHat) z₀ (zs - z₀)) +
            s • (gradient f zs - gradient f z₀)) := by simp only [smul_sub]; abel
    rwa [halg] at hstat
  have happ := congrArg Ainv hlin
  rw [map_add, map_add, ContinuousLinearMap.ringInverse_apply_apply hA_unit,
    map_smul, map_zero] at happ
  simp only [sub_zero, smul_neg, neg_apply]
  have hgoal : -Ainv ((gradient fHat zs - gradient fHat z₀ -
      fderiv ℝ (gradient fHat) z₀ (zs - z₀)) + s • (gradient f zs - gradient f z₀)) -
      (zs - z₀ - -(s • Ainv (gradient f z₀))) =
      -(zs - z₀ + s • Ainv (gradient f z₀) +
        Ainv ((gradient fHat zs - gradient fHat z₀ - fderiv ℝ (gradient fHat) z₀ (zs - z₀)) +
          s • (gradient f zs - gradient f z₀))) := by abel
  exact sub_eq_zero.mp (hgoal.trans (neg_eq_zero.mpr happ))

/-- Differentiability of `ν ↦ perturbedSol f fHat lam ν θ` at `ν = 0`. -/
theorem differentiableAt_perturbedSol_zero {L₀ L₁ LHat₁ LHat₂ lam μ : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (htest : TestRegularity L₀ L₁ f) (θ : H) :
    DifferentiableAt ℝ (fun ν ↦ perturbedSol f fHat lam ν θ) 0 :=
  (hasDerivAt_perturbedSol_zero hinner htrain htest θ).differentiableAt

/-- Perturbation meta-gradient identity: `gradient (bmamlTaskObj f fHat lam) θ =
-lam • deriv (fun ν ↦ perturbedSol f fHat lam ν θ) 0`. -/
theorem gradient_bmamlTaskObj_eq_neg_smul_deriv_perturbedSol {L₀ L₁ LHat₁ LHat₂ lam μ : ℝ}
    {f fHat : H → ℝ} (hinner : IsInnerStronglyConvex lam μ fHat)
    (htrain : TrainRegularity LHat₁ LHat₂ fHat) (htest : TestRegularity L₀ L₁ f) (θ : H) :
    gradient (bmamlTaskObj f fHat lam) θ =
      -lam • deriv (fun ν ↦ perturbedSol f fHat lam ν θ) 0 := by
  rw [gradient_bmamlTaskObj hinner htrain htest.differentiable θ,
    (hasDerivAt_perturbedSol_zero hinner htrain htest θ).deriv, neg_smul, smul_neg, neg_neg]

/-- Derivative of `s ↦ perturbedSol f fHat lam s θ` at any `ν` satisfying `|ν| * L₁ < μ` when
`f` is additionally `C^2`. -/
theorem hasDerivAt_perturbedSol {L₀ L₁ LHat₁ LHat₂ lam μ ν : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (htest : TestRegularity L₀ L₁ f) (hf : ContDiff ℝ 2 f) (hν : |ν| * L₁ < μ) (θ : H) :
    HasDerivAt (fun s ↦ perturbedSol f fHat lam s θ)
      (-(Ring.inverse (perturbedHessian f fHat lam ν (perturbedSol f fHat lam ν θ))
        (gradient f (perturbedSol f fHat lam ν θ)))) ν := by
  set zν := perturbedSol f fHat lam ν θ
  set Aν := perturbedHessian f fHat lam ν zν; set Ainv := Ring.inverse Aν
  have hA_unit : IsUnit Aν := perturbedHessian_isUnit hinner htrain htest hf hν zν
  have hev_lt : ∀ᶠ s : ℝ in 𝓝 ν, |s| * L₁ < μ := eventually_abs_mul_lt hν
  have hbigO : (fun s : ℝ ↦ perturbedSol f fHat lam s θ - zν) =O[𝓝 ν] (fun s : ℝ ↦ s - ν) := by
    refine IsBigO.of_bound (L₀ / (μ - |ν| * L₁)) ?_
    filter_upwards [hev_lt] with s hs
    simpa [Real.norm_eq_abs, mul_div_right_comm, mul_comm] using
      norm_perturbedSol_sub_le hinner htest htrain.differentiable hν hs θ
  have hdf_grad : Differentiable ℝ (gradient f) :=
    (hf.gradient_right (m := 1) le_rfl).differentiable one_ne_zero
  have ⟨htend_z, hrf_raw⟩ := tendsto_and_fderiv_isLittleO_of_isBigO (hdf_grad zν).hasFDerivAt
    hbigO
  have ⟨_, hrhat_o⟩ := tendsto_and_fderiv_isLittleO_of_isBigO
    (htrain.differentiable_gradient zν).hasFDerivAt hbigO
  have hgf_tend : Tendsto (fun s : ℝ ↦ gradient f (perturbedSol f fHat lam s θ) -
      gradient f zν) (𝓝 ν) (𝓝 0) := by
    have hcont : Continuous (gradient f) := hf.continuous_gradient (by decide)
    simpa [sub_self] using ((hcont.tendsto zν).comp htend_z).sub
      (tendsto_const_nhds (x := gradient f zν))
  have hgf_o : (fun s : ℝ ↦ (s - ν) • (gradient f (perturbedSol f fHat lam s θ) -
      gradient f zν)) =o[𝓝 ν] (fun s : ℝ ↦ s - ν) :=
    ((isBigO_refl (fun s : ℝ ↦ s - ν) (𝓝 ν)).smul_isLittleO
      ((isLittleO_one_iff (F := ℝ)).mpr hgf_tend)).congr_right fun s ↦ by simp
  rw [hasDerivAt_iff_isLittleO]
  refine (clm_comp_isLittleO (-Ainv)
    (((hrf_raw.const_smul_left ν).add hrhat_o).add hgf_o)).congr' ?_ EventuallyEq.rfl
  filter_upwards [hev_lt] with s hs
  set zs := perturbedSol f fHat lam s θ
  have hstat : (s • gradient f zs + gradient fHat zs + lam • (zs - θ)) -
      (ν • gradient f zν + gradient fHat zν + lam • (zν - θ)) = 0 := by
    rw [gradient_perturbedInnerObj_perturbedSol hinner htest htrain.differentiable hs θ,
      gradient_perturbedInnerObj_perturbedSol hinner htest htrain.differentiable hν θ, sub_self]
  have hlin : Aν (zs - zν) + (s - ν) • gradient f zν +
      ((ν • (gradient f zs - gradient f zν - fderiv ℝ (gradient f) zν (zs - zν)) +
        (gradient fHat zs - gradient fHat zν - fderiv ℝ (gradient fHat) zν (zs - zν))) +
        (s - ν) • (gradient f zs - gradient f zν)) = 0 := by
    rw [show Aν (zs - zν) = ν • fderiv ℝ (gradient f) zν (zs - zν) +
        fderiv ℝ (gradient fHat) zν (zs - zν) + lam • (zs - zν) from
      perturbedHessian_apply f fHat lam ν zν (zs - zν)]
    have halg : (s • gradient f zs + gradient fHat zs + lam • (zs - θ)) -
        (ν • gradient f zν + gradient fHat zν + lam • (zν - θ)) =
        (ν • fderiv ℝ (gradient f) zν (zs - zν) + fderiv ℝ (gradient fHat) zν (zs - zν) +
          lam • (zs - zν)) + (s - ν) • gradient f zν +
          ((ν • (gradient f zs - gradient f zν - fderiv ℝ (gradient f) zν (zs - zν)) +
            (gradient fHat zs - gradient fHat zν - fderiv ℝ (gradient fHat) zν (zs - zν))) +
            (s - ν) • (gradient f zs - gradient f zν)) := by
      simp only [smul_sub, sub_smul]; abel
    rwa [halg] at hstat
  have happ := congrArg Ainv hlin
  rw [map_add, map_add, ContinuousLinearMap.ringInverse_apply_apply hA_unit,
    map_smul, map_zero] at happ
  simp only [Pi.smul_apply, smul_neg, neg_apply]
  have hgoal : -Ainv ((ν • (gradient f zs - gradient f zν - fderiv ℝ (gradient f) zν (zs - zν)) +
      (gradient fHat zs - gradient fHat zν - fderiv ℝ (gradient fHat) zν (zs - zν))) +
      (s - ν) • (gradient f zs - gradient f zν)) -
      (zs - zν - -((s - ν) • Ainv (gradient f zν))) =
      -(zs - zν + (s - ν) • Ainv (gradient f zν) +
        Ainv ((ν • (gradient f zs - gradient f zν - fderiv ℝ (gradient f) zν (zs - zν)) +
          (gradient fHat zs - gradient fHat zν - fderiv ℝ (gradient fHat) zν (zs - zν))) +
          (s - ν) • (gradient f zs - gradient f zν))) := by abel
  exact sub_eq_zero.mp (hgoal.trans (neg_eq_zero.mpr happ))

/-- Norm bound `‖deriv (fun s ↦ perturbedSol f fHat lam s θ) ν‖ ≤ L₀ / (μ - |ν| * L₁)` when
`|ν| * L₁ < μ`. -/
theorem norm_deriv_perturbedSol_le {L₀ L₁ LHat₁ LHat₂ lam μ ν : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htrain : TrainRegularity LHat₁ LHat₂ fHat)
    (htest : TestRegularity L₀ L₁ f) (hf : ContDiff ℝ 2 f) (hν : |ν| * L₁ < μ) (θ : H) :
    ‖deriv (fun s ↦ perturbedSol f fHat lam s θ) ν‖ ≤ L₀ / (μ - |ν| * L₁) := by
  have hμν : 0 < μ - |ν| * L₁ := sub_pos.mpr hν
  rw [(hasDerivAt_perturbedSol hinner htrain htest hf hν θ).deriv, norm_neg]
  set zν := perturbedSol f fHat lam ν θ
  have hop := (ContinuousLinearMap.le_opNorm
    (Ring.inverse (perturbedHessian f fHat lam ν zν)) (gradient f zν)).trans
    (mul_le_mul (norm_inverse_perturbedHessian_le hinner htrain htest hf hν zν)
      (htest.norm_grad_le zν) (norm_nonneg _) (inv_nonneg.mpr hμν.le))
  rwa [inv_mul_eq_div] at hop

end PerturbationDerivative

/-! ### General Bi-Level Inner Problem Perturbation Identity -/

section GeneralBilevelPerturbation
variable {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

private lemma isBigO_of_lipschitzOnWith_nhds {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {G : E → F} {x₀ : E} {K : NNReal} {U : Set E} (hU : U ∈ 𝓝 x₀)
    (hlip : LipschitzOnWith K G U) :
    (fun x : E ↦ G x - G x₀) =O[𝓝 x₀] (fun x : E ↦ x - x₀) := by
  have hx₀ : x₀ ∈ U := mem_of_mem_nhds hU
  refine IsBigO.of_bound (K : ℝ) ?_
  filter_upwards [hU] with x hx
  simpa [dist_eq_norm] using hlip.dist_le_mul x hx x₀ hx₀

/-- General bi-level perturbation identity on a meta-parameter Hilbert space `P`: when the
perturbed inner solution map `φStar : ℝ → P → H` satisfies first-order stationarity
`ν • gradient f (φStar ν h) + gradient (g h) (φStar ν h) = 0` near `(0, h₀)` with a
self-adjoint `μ`-coercive inner Hessian `H_φ` and cross-derivative `K`, the derivative at `ν = 0`
of `ν ↦ gradient (fun h' ↦ g h' (φStar ν h₀)) h₀` equals `gradient (fun h ↦ f (φStar 0 h)) h₀`. -/
theorem hasGradientAt_general_bilevel_perturbation {f : H → ℝ} {g : P → H → ℝ}
    {φStar : ℝ → P → H} {h₀ : P} {K : P →L[ℝ] H} {H_φ : H →L[ℝ] H} {μ : ℝ}
    (hf : Differentiable ℝ f)
    (hstat : ∀ᶠ p : ℝ × P in 𝓝 (0, h₀),
      p.1 • gradient f (φStar p.1 p.2) + gradient (g p.2) (φStar p.1 p.2) = 0)
    (hlip_h : ∃ K_h, ∃ U ∈ 𝓝 h₀, LipschitzOnWith K_h (φStar 0) U)
    (hlip_ν : ∃ K_ν, ∃ V ∈ 𝓝 (0 : ℝ), LipschitzOnWith K_ν (fun ν ↦ φStar ν h₀) V)
    (hcont_gf : ContinuousAt (gradient f) (φStar 0 h₀))
    (hd_grad_g : HasFDerivAt (fun p : P × H ↦ gradient (g p.1) p.2)
      (K.comp (ContinuousLinearMap.fst ℝ P H) + H_φ.comp (ContinuousLinearMap.snd ℝ P H))
      (h₀, φStar 0 h₀))
    (hd_partial_h : HasFDerivAt (fun φ : H ↦ gradient (fun h' ↦ g h' φ) h₀)
      (ContinuousLinearMap.adjoint K) (φStar 0 h₀))
    (hsa : IsSelfAdjoint H_φ) (hμ : 0 < μ) (hcoer : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪H_φ v, v⟫_ℝ) :
    HasDerivAt (fun ν ↦ gradient (fun h' ↦ g h' (φStar ν h₀)) h₀)
      (gradient (fun h ↦ f (φStar 0 h)) h₀) 0 := by
  set φ₀ := φStar 0 h₀; set Hinv := Ring.inverse H_φ
  have hH_unit : IsUnit H_φ := ContinuousLinearMap.isUnit_of_coercive H_φ hμ
    fun z ↦ by simpa using hcoer z
  have hHinv_sa : IsSelfAdjoint Hinv := by
    rw [isSelfAdjoint_iff, ← Ring.inverse_star, isSelfAdjoint_iff.mp hsa]
  have hstat₀ : gradient (g h₀) φ₀ = 0 := by simpa using hstat.self_of_nhds
  obtain ⟨K_h, U_h, hU_h, hlip_Uh⟩ := hlip_h
  have hbigO_h := isBigO_of_lipschitzOnWith_nhds hU_h hlip_Uh
  have hbigO_pair : (fun h : P ↦ (h, φStar 0 h) - (h₀, φ₀)) =O[𝓝 h₀] (fun h : P ↦ h - h₀) :=
    (isBigO_refl (fun h : P ↦ h - h₀) (𝓝 h₀)).prod_left hbigO_h
  have ⟨_, hr_pair⟩ := tendsto_and_fderiv_isLittleO_of_isBigO hd_grad_g hbigO_pair
  have hr_h : (fun h : P ↦ gradient (g h) (φStar 0 h) - gradient (g h₀) φ₀ -
      (K (h - h₀) + H_φ (φStar 0 h - φ₀))) =o[𝓝 h₀] (fun h : P ↦ h - h₀) := by
    simpa [Prod.mk_sub_mk] using hr_pair
  have hev_h : ∀ᶠ h : P in 𝓝 h₀, gradient (g h) (φStar 0 h) = 0 := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hstat] with h hh
      using by simpa using hh
  have hfd_φ0 : HasFDerivAt (φStar 0) (-(Hinv.comp K)) h₀ := by
    rw [hasFDerivAt_iff_isLittleO]
    refine (clm_comp_isLittleO (-Hinv) hr_h).congr' ?_ EventuallyEq.rfl
    filter_upwards [hev_h] with h hh
    have hlin : H_φ (φStar 0 h - φ₀) + K (h - h₀) +
        (gradient (g h) (φStar 0 h) - gradient (g h₀) φ₀ -
          (K (h - h₀) + H_φ (φStar 0 h - φ₀))) = 0 := by rw [hh, hstat₀]; abel
    have happ := congrArg Hinv hlin
    rw [map_add, map_add, ContinuousLinearMap.ringInverse_apply_apply hH_unit, map_zero] at happ
    simp only [neg_apply, ContinuousLinearMap.comp_apply]
    have hgoal : -Hinv (gradient (g h) (φStar 0 h) - gradient (g h₀) φ₀ -
        (K (h - h₀) + H_φ (φStar 0 h - φ₀))) - (φStar 0 h - φ₀ - -Hinv (K (h - h₀))) =
        -(φStar 0 h - φ₀ + Hinv (K (h - h₀)) +
          Hinv (gradient (g h) (φStar 0 h) - gradient (g h₀) φ₀ -
            (K (h - h₀) + H_φ (φStar 0 h - φ₀)))) := by abel
    exact sub_eq_zero.mp (hgoal.trans (neg_eq_zero.mpr happ))
  have hgrad_F : gradient (fun h : P ↦ f (φStar 0 h)) h₀ =
      -(ContinuousLinearMap.adjoint K (Hinv (gradient f φ₀))) := by
    have hcomp := (hasGradientAt_iff_hasFDerivAt.mp (hf φ₀).hasGradientAt).comp h₀ hfd_φ0
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hHinv_sa
    have hdual : (InnerProductSpace.toDual ℝ H (gradient f φ₀)).comp (-(Hinv.comp K)) =
        InnerProductSpace.toDual ℝ P
          (-(ContinuousLinearMap.adjoint K (Hinv (gradient f φ₀)))) := by
      ext u
      simp only [ContinuousLinearMap.comp_apply, neg_apply,
        InnerProductSpace.toDual_apply_apply, inner_neg_left, inner_neg_right,
        ContinuousLinearMap.adjoint_inner_left]
      have hsym_eq : ⟪Hinv (gradient f φ₀), K u⟫_ℝ = ⟪gradient f φ₀, Hinv (K u)⟫_ℝ :=
        hsym (gradient f φ₀) (K u)
      rw [hsym_eq]
    exact (hasGradientAt_iff_hasFDerivAt.mpr (hdual ▸ hcomp)).gradient
  obtain ⟨K_ν, V_ν, hV_ν, hlip_Vν⟩ := hlip_ν
  have hd_g0 : HasFDerivAt (gradient (g h₀)) H_φ φ₀ := by
    have hcomp := hd_grad_g.comp φ₀ ((hasFDerivAt_const h₀ φ₀).prodMk (hasFDerivAt_id φ₀))
    have hclm : (K.comp (ContinuousLinearMap.fst ℝ P H) +
        H_φ.comp (ContinuousLinearMap.snd ℝ P H)).comp
          ((0 : H →L[ℝ] P).prod (ContinuousLinearMap.id ℝ H)) = H_φ := by ext v; simp
    simpa only [Function.comp_def, hclm] using hcomp
  have ⟨htend_ν, hr_ν⟩ := tendsto_and_fderiv_isLittleO_of_isBigO (z := fun ν : ℝ ↦ φStar ν h₀)
    hd_g0 (isBigO_of_lipschitzOnWith_nhds hV_ν hlip_Vν)
  have hgf_o : (fun ν : ℝ ↦ ν • (gradient f (φStar ν h₀) - gradient f φ₀)) =o[𝓝 0]
      (fun ν : ℝ ↦ ν - 0) := by
    have hlim : Tendsto (fun ν : ℝ ↦ gradient f (φStar ν h₀) - gradient f φ₀) (𝓝 0) (𝓝 0) := by
      simpa [sub_self] using (hcont_gf.tendsto.comp htend_ν).sub
        (tendsto_const_nhds (x := gradient f φ₀))
    exact ((isBigO_refl (fun ν : ℝ ↦ ν) (𝓝 0)).smul_isLittleO
      ((isLittleO_one_iff (F := ℝ)).mpr hlim)).congr_right fun ν ↦ by simp
  have hderiv_ν : HasDerivAt (fun ν : ℝ ↦ φStar ν h₀) (-(Hinv (gradient f φ₀))) 0 := by
    rw [hasDerivAt_iff_isLittleO]
    refine (clm_comp_isLittleO (-Hinv) (hr_ν.add hgf_o)).congr' ?_ EventuallyEq.rfl
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hstat] with ν hν
    have hlin : H_φ (φStar ν h₀ - φ₀) + ν • gradient f φ₀ +
        ((gradient (g h₀) (φStar ν h₀) - gradient (g h₀) φ₀ - H_φ (φStar ν h₀ - φ₀)) +
          ν • (gradient f (φStar ν h₀) - gradient f φ₀)) = 0 := by
      have halg : H_φ (φStar ν h₀ - φ₀) + ν • gradient f φ₀ +
          ((gradient (g h₀) (φStar ν h₀) - gradient (g h₀) φ₀ - H_φ (φStar ν h₀ - φ₀)) +
            ν • (gradient f (φStar ν h₀) - gradient f φ₀)) =
          (ν • gradient f (φStar ν h₀) + gradient (g h₀) (φStar ν h₀)) -
            gradient (g h₀) φ₀ := by simp only [smul_sub]; abel
      simp only [id_eq] at hν
      rw [halg, hν, hstat₀, sub_self]
    have happ := congrArg Hinv hlin
    rw [map_add, map_add, ContinuousLinearMap.ringInverse_apply_apply hH_unit,
      map_smul, map_zero] at happ
    simp only [sub_zero, smul_neg, neg_apply]
    have hgoal : -Hinv (gradient (g h₀) (φStar ν h₀) - gradient (g h₀) φ₀ -
        H_φ (φStar ν h₀ - φ₀) + ν • (gradient f (φStar ν h₀) - gradient f φ₀)) -
        (φStar ν h₀ - φ₀ - -(ν • Hinv (gradient f φ₀))) =
        -(φStar ν h₀ - φ₀ + ν • Hinv (gradient f φ₀) +
          Hinv (gradient (g h₀) (φStar ν h₀) - gradient (g h₀) φ₀ - H_φ (φStar ν h₀ - φ₀) +
            ν • (gradient f (φStar ν h₀) - gradient f φ₀))) := by abel
    exact sub_eq_zero.mp (hgoal.trans (neg_eq_zero.mpr happ))
  rw [hgrad_F, ← map_neg (ContinuousLinearMap.adjoint K)]
  exact hd_partial_h.comp_hasDerivAt 0 hderiv_ν

/-- Derivative form `gradient (fun h ↦ f (φStar 0 h)) h₀ =
deriv (fun ν ↦ gradient (fun h' ↦ g h' (φStar ν h₀)) h₀) 0` of the general bi-level
perturbation identity. -/
theorem gradient_general_bilevel_perturbation_eq_deriv {f : H → ℝ} {g : P → H → ℝ}
    {φStar : ℝ → P → H} {h₀ : P} {K : P →L[ℝ] H} {H_φ : H →L[ℝ] H} {μ : ℝ}
    (hf : Differentiable ℝ f)
    (hstat : ∀ᶠ p : ℝ × P in 𝓝 (0, h₀),
      p.1 • gradient f (φStar p.1 p.2) + gradient (g p.2) (φStar p.1 p.2) = 0)
    (hlip_h : ∃ K_h, ∃ U ∈ 𝓝 h₀, LipschitzOnWith K_h (φStar 0) U)
    (hlip_ν : ∃ K_ν, ∃ V ∈ 𝓝 (0 : ℝ), LipschitzOnWith K_ν (fun ν ↦ φStar ν h₀) V)
    (hcont_gf : ContinuousAt (gradient f) (φStar 0 h₀))
    (hd_grad_g : HasFDerivAt (fun p : P × H ↦ gradient (g p.1) p.2)
      (K.comp (ContinuousLinearMap.fst ℝ P H) + H_φ.comp (ContinuousLinearMap.snd ℝ P H))
      (h₀, φStar 0 h₀))
    (hd_partial_h : HasFDerivAt (fun φ : H ↦ gradient (fun h' ↦ g h' φ) h₀)
      (ContinuousLinearMap.adjoint K) (φStar 0 h₀))
    (hsa : IsSelfAdjoint H_φ) (hμ : 0 < μ) (hcoer : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪H_φ v, v⟫_ℝ) :
    gradient (fun h ↦ f (φStar 0 h)) h₀ =
      deriv (fun ν ↦ gradient (fun h' ↦ g h' (φStar ν h₀)) h₀) 0 :=
  (hasGradientAt_general_bilevel_perturbation hf hstat hlip_h hlip_ν hcont_gf hd_grad_g
    hd_partial_h hsa hμ hcoer).deriv.symm

end GeneralBilevelPerturbation

/-! ### Closed-Form Verification on Positive-Semidefinite Quadratic Objectives -/

section QuadraticObjective
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic task objective `φ ↦ (1 / 2) * ⟪φ, A φ⟫_ℝ + ⟪φ, b⟫_ℝ` on `H`. -/
noncomputable def quadTaskObj (A : H →L[ℝ] H) (b φ : H) : ℝ :=
  (1 / 2) * ⟪φ, A φ⟫_ℝ + ⟪φ, b⟫_ℝ

theorem quadTaskObj_def (A : H →L[ℝ] H) (b : H) :
    quadTaskObj A b = fun φ ↦ (1 / 2) * ⟪φ, A φ⟫_ℝ + ⟪φ, b⟫_ℝ := by rfl

@[simp, grind =] theorem quadTaskObj_apply (A : H →L[ℝ] H) (b φ : H) :
    quadTaskObj A b φ = (1 / 2) * ⟪φ, A φ⟫_ℝ + ⟪φ, b⟫_ℝ := by rfl

section Complete
variable [CompleteSpace H]

/-- Gradient characterization `HasGradientAt (quadTaskObj A b) (A φ + b) φ` for self-adjoint
`A`. -/
theorem hasGradientAt_quadTaskObj {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (b φ : H) :
    HasGradientAt (quadTaskObj A b) (A φ + b) φ := by
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA
  have hquad := ((hasFDerivAt_id φ).inner ℝ A.hasFDerivAt).const_smul (1 / 2 : ℝ)
  have hlin := (hasFDerivAt_id φ).inner ℝ (hasFDerivAt_const b φ)
  rw [hasGradientAt_iff_hasFDerivAt, quadTaskObj_def]
  refine (hquad.add hlin).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply, id_eq,
    fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, inner_zero_right,
    zero_add, inner_add_left]
  have hsym_eq : ⟪A φ, v⟫_ℝ = ⟪φ, A v⟫_ℝ := hsym φ v
  rw [← hsym_eq, real_inner_comm (A φ) v, real_inner_comm b v]; ring

/-- Explicit gradient `gradient (quadTaskObj A b) φ = A φ + b` for self-adjoint `A`. -/
theorem gradient_quadTaskObj {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (b φ : H) :
    gradient (quadTaskObj A b) φ = A φ + b :=
  (hasGradientAt_quadTaskObj hA b φ).gradient

/-- Hessian identity `fderiv ℝ (gradient (quadTaskObj A b)) φ = A` for self-adjoint `A`. -/
theorem fderiv_gradient_quadTaskObj {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (b φ : H) :
    fderiv ℝ (gradient (quadTaskObj A b)) φ = A := by
  have hgrad : gradient (quadTaskObj A b) = fun z : H ↦ A z + b :=
    funext fun z ↦ gradient_quadTaskObj hA b z
  rw [hgrad]; exact (A.hasFDerivAt.add_const b).fderiv

private lemma isUnit_smul_add_id_of_psd {A : H →L[ℝ] H} {c lam : ℝ}
    (hpsd : ∀ v : H, 0 ≤ ⟪A v, v⟫_ℝ) (hc : 0 ≤ c) (hlam : 0 < lam) :
    IsUnit (c • A + lam • ContinuousLinearMap.id ℝ H) := by
  refine ContinuousLinearMap.isUnit_of_coercive _ hlam fun v ↦ ?_
  have h1 : 0 ≤ c * ⟪A v, v⟫_ℝ := mul_nonneg hc (hpsd v)
  simp only [RCLike.re_to_real, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith

private lemma strongConvexOn_perturbedInnerObj_quadTaskObj {A : H →L[ℝ] H} {b θ : H}
    {lam ν : ℝ} (hA : IsSelfAdjoint A) (hpsd : ∀ v : H, 0 ≤ ⟪A v, v⟫_ℝ) (hν : 0 ≤ 1 + ν) :
    StrongConvexOn univ lam (perturbedInnerObj (quadTaskObj A b) (quadTaskObj A b) lam ν θ) := by
  rw [strongConvexOn_iff_convex]
  set F : H → ℝ := fun φ ↦
    perturbedInnerObj (quadTaskObj A b) (quadTaskObj A b) lam ν θ φ - lam / (2 : ℝ) * ‖φ‖ ^ 2
  have hF_eq : F = fun φ : H ↦ (1 + ν) * quadTaskObj A b φ +
      (InnerProductSpace.toDual ℝ H ((-lam) • θ) φ + (lam / 2) * ‖θ‖ ^ 2) := by
    ext φ
    simp only [F, perturbedInnerObj_apply, norm_sub_sq_real, real_inner_comm _ θ,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    ring
  have hF_grad : ∀ φ : H, HasGradientAt F ((1 + ν) • (A φ + b) - lam • θ) φ := fun φ ↦ by
    have hq : HasGradientAt (fun z : H ↦ (1 + ν) * quadTaskObj A b z)
        ((1 + ν) • (A φ + b)) φ := by
      simpa [Function.comp_def] using
        ((hasDerivAt_id (quadTaskObj A b φ)).const_mul (1 + ν)).comp_hasGradientAt
          (hasGradientAt_quadTaskObj hA b φ)
    have hlin : HasFDerivAt
        (fun z : H ↦ InnerProductSpace.toDual ℝ H ((-lam) • θ) z + (lam / 2) * ‖θ‖ ^ 2)
        (InnerProductSpace.toDual ℝ H ((-lam) • θ)) φ :=
      (InnerProductSpace.toDual ℝ H ((-lam) • θ)).hasFDerivAt.add_const _
    rw [hF_eq, sub_eq_add_neg, ← neg_smul, hasGradientAt_iff_hasFDerivAt, map_add]
    exact (hasGradientAt_iff_hasFDerivAt.mp hq).add hlin
  have hgrad_eq : gradient F = fun φ : H ↦ (1 + ν) • (A φ + b) - lam • θ :=
    funext fun φ ↦ (hF_grad φ).gradient
  refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
    (fun φ _ ↦ (hF_grad φ).differentiableAt)
    (H := fun _ ↦ (1 + ν) • A) (fun φ _ ↦ ?_) (fun _ _ v ↦ ?_)
  · rw [hgrad_eq]
    simpa using ((A.hasFDerivAt.add_const b).const_smul (1 + ν)).sub_const (lam • θ)
  · simp only [smul_apply, real_inner_smul_left]
    exact mul_nonneg hν (hpsd v)

/-- Closed-form perturbed inner solution `((1 + ν) • A + lam • I)⁻¹ (lam • θ - (1 + ν) • b)`
for a self-adjoint positive-semidefinite quadratic objective when `0 ≤ 1 + ν` and `0 < lam`. -/
theorem perturbedSol_quadTaskObj_eq {A : H →L[ℝ] H} {b θ : H} {lam ν : ℝ}
    (hA : IsSelfAdjoint A) (hpsd : ∀ v : H, 0 ≤ ⟪A v, v⟫_ℝ) (hlam : 0 < lam)
    (hν : 0 ≤ 1 + ν) :
    perturbedSol (quadTaskObj A b) (quadTaskObj A b) lam ν θ =
      Ring.inverse ((1 + ν) • A + lam • ContinuousLinearMap.id ℝ H)
        (lam • θ - (1 + ν) • b) := by
  have hsc := strongConvexOn_perturbedInnerObj_quadTaskObj (b := b) (θ := θ) (lam := lam)
    hA hpsd hν
  have hdiff_q : Differentiable ℝ (quadTaskObj A b) := fun z ↦
    (hasGradientAt_quadTaskObj hA b z).differentiableAt
  have hdiff_pert : Differentiable ℝ
      (perturbedInnerObj (quadTaskObj A b) (quadTaskObj A b) lam ν θ) := fun z ↦
    (hasGradientAt_perturbedInnerObj lam ν θ z (hasGradientAt_quadTaskObj hA b z)
      (hasGradientAt_quadTaskObj hA b z)).differentiableAt
  have hex := existsUnique_isMinOn_of_strongConvexOn_differentiable hlam hsc hdiff_pert
  have hconv : ConvexOn ℝ univ (perturbedInnerObj (quadTaskObj A b) (quadTaskObj A b) lam ν θ) :=
    hsc.convexOn fun r ↦ mul_nonneg (div_nonneg hlam.le zero_le_two) (sq_nonneg r)
  set M := (1 + ν) • A + lam • ContinuousLinearMap.id ℝ H
  set φStar := Ring.inverse M (lam • θ - (1 + ν) • b)
  have hM : IsUnit M := isUnit_smul_add_id_of_psd hpsd hν hlam
  refine perturbedSol_eq_of_isMinOn hex
    ((isMinOn_univ_iff_gradient_eq_zero hconv hdiff_pert φStar).mpr ?_)
  rw [gradient_perturbedInnerObj lam ν θ φStar (hdiff_q φStar) (hdiff_q φStar),
    gradient_quadTaskObj hA b φStar]
  have happ := ContinuousLinearMap.apply_ringInverse_apply hM (lam • θ - (1 + ν) • b)
  simp only [M, add_apply, smul_apply, ContinuousLinearMap.id_apply] at happ
  have hgoal : ν • (A φStar + b) + (A φStar + b) + lam • (φStar - θ) =
      ((1 + ν) • A φStar + lam • φStar) - (lam • θ - (1 + ν) • b) := by
    simp only [add_smul, one_smul, smul_add, smul_sub]; abel
  rw [hgoal, happ, sub_self]

/-- Closed-form unperturbed inner solution `(A + lam • I)⁻¹ (lam • θ - b)` for `quadTaskObj A b`
when `0 < lam`. -/
theorem innerSol_quadTaskObj_eq {A : H →L[ℝ] H} {b θ : H} {lam : ℝ}
    (hA : IsSelfAdjoint A) (hpsd : ∀ v : H, 0 ≤ ⟪A v, v⟫_ℝ) (hlam : 0 < lam) :
    innerSol (quadTaskObj A b) lam θ =
      Ring.inverse (A + lam • ContinuousLinearMap.id ℝ H) (lam • θ - b) := by
  simpa using perturbedSol_quadTaskObj_eq (b := b) (θ := θ) hA hpsd hlam
    (by norm_num : (0 : ℝ) ≤ 1 + 0)

private lemma trainRegularity_quadTaskObj {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (b : H) :
    TrainRegularity ‖A‖ 0 (quadTaskObj A b) := by
  rw [trainRegularity_iff]
  refine ⟨norm_nonneg A, le_rfl, ?_, ?_, ?_⟩
  · rw [quadTaskObj_def]
    exact (contDiff_const.mul (contDiff_id.inner ℝ A.contDiff)).add
      (contDiff_id.inner ℝ contDiff_const)
  · intro x y
    rw [gradient_quadTaskObj hA b x, gradient_quadTaskObj hA b y,
      add_sub_add_right_eq_sub, ← map_sub]
    exact A.le_opNorm (x - y)
  · intro x y
    rw [fderiv_gradient_quadTaskObj hA b x, fderiv_gradient_quadTaskObj hA b y, sub_self,
      norm_zero, zero_mul]

/-- Exact derivative at `ν = 0` of `ν ↦ perturbedSol (quadTaskObj A b) (quadTaskObj A b) lam ν θ`
from the closed-form quadratic resolvent. -/
theorem hasDerivAt_perturbedSol_quadTaskObj_zero {A : H →L[ℝ] H} {b θ : H} {lam : ℝ}
    (hA : IsSelfAdjoint A) (hpsd : ∀ v : H, 0 ≤ ⟪A v, v⟫_ℝ) (hlam : 0 < lam) :
    HasDerivAt (fun ν ↦ perturbedSol (quadTaskObj A b) (quadTaskObj A b) lam ν θ)
      (-(Ring.inverse (A + lam • ContinuousLinearMap.id ℝ H)
        (A (Ring.inverse (A + lam • ContinuousLinearMap.id ℝ H) (lam • θ - b)) + b))) 0 := by
  set M : ℝ → H →L[ℝ] H := fun ν ↦ (1 + ν) • A + lam • ContinuousLinearMap.id ℝ H
  set w : ℝ → H := fun ν ↦ lam • θ - (1 + ν) • b
  have hM0_unit : IsUnit (M 0) := by
    simpa [M] using isUnit_smul_add_id_of_psd hpsd zero_le_one hlam
  have hM0_inv : (M 0).IsInvertible :=
    ContinuousLinearMap.IsInvertible.of_inverse
      (by ext y; exact ContinuousLinearMap.apply_ringInverse_apply hM0_unit y)
      (by ext x; exact ContinuousLinearMap.ringInverse_apply_apply hM0_unit x)
  have hM_deriv : HasDerivAt M A 0 := by
    simpa [M, one_smul] using (((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const A).add_const
      (lam • ContinuousLinearMap.id ℝ H)
  have hw_deriv : HasDerivAt w (-b) 0 := by
    simpa [w, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const b).const_sub (lam • θ)
  have hclm := hM_deriv.clm_inverse_apply_of_completeSpace hM0_inv hw_deriv
  have hev : (fun ν : ℝ ↦ (M ν).inverse (w ν)) =ᶠ[𝓝 (0 : ℝ)]
      fun ν ↦ perturbedSol (quadTaskObj A b) (quadTaskObj A b) lam ν θ := by
    have hopen : ∀ᶠ ν : ℝ in 𝓝 (0 : ℝ), (0 : ℝ) < 1 + ν :=
      ((continuous_const.add continuous_id).tendsto 0).eventually
        (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 + 0))
    filter_upwards [hopen] with ν hν
    rw [perturbedSol_quadTaskObj_eq hA hpsd hlam hν.le,
      ContinuousLinearMap.ringInverse_eq_inverse]
  have hd := hclm.congr_of_eventuallyEq hev.symm
  have hval : (M 0).inverse (-b) - (M 0).inverse (A ((M 0).inverse (w 0))) =
      -(Ring.inverse (A + lam • ContinuousLinearMap.id ℝ H)
        (A (Ring.inverse (A + lam • ContinuousLinearMap.id ℝ H) (lam • θ - b)) + b)) := by
    have hM0_eq : M 0 = A + lam • ContinuousLinearMap.id ℝ H := by simp [M]
    have hw0_eq : w 0 = lam • θ - b := by simp [w]
    rw [← ContinuousLinearMap.ringInverse_eq_inverse, hM0_eq, hw0_eq, map_neg, map_add]; abel
  rwa [hval] at hd

/-- Closed-form implicit and perturbation meta-gradient identities for `quadTaskObj A b`:
`gradient (bmamlTaskObj (quadTaskObj A b) (quadTaskObj A b) lam) θ` equals both
`lam • (A + lam • I)⁻¹ (A ((A + lam • I)⁻¹ (lam • θ - b)) + b)` and
`-lam • deriv (fun ν ↦ perturbedSol (quadTaskObj A b) (quadTaskObj A b) lam ν θ) 0`. -/
theorem gradient_bmamlTaskObj_quadTaskObj_eq {A : H →L[ℝ] H} {b θ : H} {lam : ℝ}
    (hA : IsSelfAdjoint A) (hpsd : ∀ v : H, 0 ≤ ⟪A v, v⟫_ℝ) (hlam : 0 < lam) :
    gradient (bmamlTaskObj (quadTaskObj A b) (quadTaskObj A b) lam) θ =
        lam • Ring.inverse (A + lam • ContinuousLinearMap.id ℝ H)
          (A (Ring.inverse (A + lam • ContinuousLinearMap.id ℝ H) (lam • θ - b)) + b) ∧
      gradient (bmamlTaskObj (quadTaskObj A b) (quadTaskObj A b) lam) θ =
        -lam • deriv (fun ν ↦ perturbedSol (quadTaskObj A b) (quadTaskObj A b) lam ν θ) 0 := by
  have hinner : IsInnerStronglyConvex lam lam (quadTaskObj A b) := by
    rw [isInnerStronglyConvex_iff]
    refine ⟨hlam, fun θ' ↦ ?_⟩
    simpa using strongConvexOn_perturbedInnerObj_quadTaskObj (b := b) (θ := θ')
      (lam := lam) (ν := 0) hA hpsd (by norm_num : (0 : ℝ) ≤ 1 + 0)
  have htrain := trainRegularity_quadTaskObj hA b
  have hg : gradient (bmamlTaskObj (quadTaskObj A b) (quadTaskObj A b) lam) θ =
      lam • Ring.inverse (A + lam • ContinuousLinearMap.id ℝ H)
        (A (Ring.inverse (A + lam • ContinuousLinearMap.id ℝ H) (lam • θ - b)) + b) := by
    rw [gradient_bmamlTaskObj hinner htrain htrain.differentiable θ, innerHessian_def,
      fderiv_gradient_quadTaskObj hA b, gradient_quadTaskObj hA b,
      innerSol_quadTaskObj_eq hA hpsd hlam]
  refine ⟨hg, ?_⟩
  rw [hg, (hasDerivAt_perturbedSol_quadTaskObj_zero hA hpsd hlam).deriv, neg_smul, smul_neg,
    neg_neg]

end Complete
end QuadraticObjective

end Papers.arxiv_2409_03682
