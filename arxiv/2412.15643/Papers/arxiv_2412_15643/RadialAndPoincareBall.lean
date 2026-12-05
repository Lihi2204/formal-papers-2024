module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Luo, Xianjing Zheng, "Universal
   inequalities for eigenvalues of the Dirichlet Laplacian on conformally flat Riemannian
   manifolds", arXiv:2412.15643, https://arxiv.org/abs/2412.15643. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15643.ConformalSum
public import Papers.arxiv_2412_15643.UpperHalfSpace

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radial Conformal Factors and the Poincaré Ball Model (Sections 5 & 6)

This module formalizes Section 5 and Section 6 (unit ball / Poincaré ball family) of
Yong Luo and Xianjing Zheng, *"Universal inequalities for eigenvalues of the Dirichlet Laplacian
on conformally flat Riemannian manifolds"* (`arXiv:2412.15643`, lines 435–595):

* **Proposition 1.4 (`proposition_1_4`, Eq. `(1.9)`)**: Yang-type universal inequality for a
  general radial conformal factor `f(r)` on `(U, e^(2f) g)`.
* **Radial power family (`radial_power_inequality`)**: exact conformal inequality on
  `(𝔹ⁿ, 4 (1 - ‖x‖^2)^(-t) g)` (`1 ≤ n`, `t : ℝ`) with conformal factor
  `f(x) = ln(2 / (1 - ‖x‖^2)^(t / 2))`.
* **Corollary 1.5 (`corollary_1_5`, Eq. `(1.10)`) & second proof of Theorem 1.3
  (`theorem_1_3_of_poincareBall`)**: specialization to the Poincaré unit ball model
  `ℍⁿ(-1) = (𝔹ⁿ, 4 (1 - ‖x‖^2)^(-2) g)` (`t = 2`).
* **Proposition 6.2 (`proposition_6_2_repaired`, `proposition_6_2_poincare_case`)**: repaired
  section-6 eigenvalue gap inequality on `(𝔹ⁿ, 4 (1 - ‖x‖^2)^(-t) g)` with the exact
  `(1 - ‖x‖^2)^(2*t - 2)` weight and exact threshold `2 n (n - 2) / (n^2 - 4n - 4)`.
* **Section 6 errata counterexamples (`erratum_radial_weight_discrepancy`,
  `erratum_radial_coeff_sign_counterexample`)** and a concrete 2D square witness
  (`joint_nonvacuity_square_2d`) verifying joint non-vacuity of the main hypotheses.

## Formalization Notes

Two computational slips appear in `main.tex` (`arXiv:2412.15643v1`),
Section 6 (lines 564–595), and are formally refuted and repaired here:
1. **Unadjusted weight exponents in Equation `(6.2)` (`\label{radial case'}`, lines 564–568)**: for
   `e^(2f) = 4 / (1 - r^2)^t`, `e^(-4f) (1 - r^2)^(-2) = (1 - r^2)^(2t - 2) / 16`, which equals
   `(1 - r^2)^t / 16` only when `r = 0` or `t = 2` (refuted at `t = 0, r = 1/2` by
   `erratum_radial_weight_discrepancy`).
2. **Dropped factor of `n` in the Section 6 threshold**: the `|x|^2`-coefficient in Equation `(6.2)`
   (line 567) is `-(n^2 - 4n - 4)/4 * t^2 + t*(n - 2)*n/2`, whose nonzero root is
   `2n(n - 2)/(n^2 - 4n - 4)` rather than `2(n - 2)/(n^2 - 4n - 4)` (refuted at `n = 3, t = -1/2` by
   `erratum_radial_coeff_sign_counterexample`).
-/

public section

open Bundle MeasureTheory Set TauCeti TauCeti.Manifold TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2412_15643

/-! ### Conformal Unit Ball `𝔹ⁿ` and Radial Conformal Factors -/

section RadialGeometry

/-- The open Euclidean unit ball `𝔹ⁿ = {x ∈ ℝⁿ | ‖x‖ < 1}`. -/
@[expose] def unitBall (n : ℕ) : Opens (Eucl n) where
  carrier := {x : Eucl n | ‖x‖ < 1}
  is_open' := isOpen_lt continuous_norm continuous_const

/-- On `𝔹ⁿ`, `1 - ‖y‖^2 > 0`. -/
lemma one_sub_norm_sq_pos {n : ℕ} (y : unitBall n) : 0 < 1 - ‖y.1‖ ^ 2 := by
  have h0 : 0 ≤ ‖y.1‖ := norm_nonneg y.1
  have h1 : ‖y.1‖ < 1 := y.2
  nlinarith

/-- Radial conformal factor `f(x) = ln(2 / (1 - ‖x‖^2)^(t / 2))` on `𝔹ⁿ`, written
`ln 2 - (t / 2) ln(1 - ‖x‖^2)` so `e^(2f(x)) = 4 / (1 - ‖x‖^2)^t`. -/
@[expose] def radialPowerFactor {n : ℕ} (t : ℝ) : unitBall n → ℝ :=
  fun y ↦ Real.log 2 - (t / 2) * Real.log (1 - ‖y.1‖ ^ 2)

/-- Poincaré unit ball conformal factor `f(x) = ln(2 / (1 - ‖x‖^2))` (`t = 2`) for `ℍⁿ(-1)`. -/
@[expose] def poincareBallFactor {n : ℕ} : unitBall n → ℝ :=
  radialPowerFactor 2

lemma poincareBallFactor_apply {n : ℕ} (y : unitBall n) :
    poincareBallFactor y = Real.log (2 / (1 - ‖y.1‖ ^ 2)) := by
  have hpos : 0 < 1 - ‖y.1‖ ^ 2 := one_sub_norm_sq_pos y
  dsimp only [poincareBallFactor, radialPowerFactor]
  rw [Real.log_div (by norm_num) hpos.ne']
  ring

private lemma contDiff_one_sub_norm_sq (n : ℕ) :
    ContDiff ℝ ∞ (fun z : Eucl n ↦ 1 - ‖z‖ ^ 2) := by
  have hnorm2 : ContDiff ℝ ∞ (fun z : Eucl n ↦ ‖z‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq, id_eq] using contDiff_id.inner ℝ contDiff_id
  exact contDiff_const.sub hnorm2

/-- Smoothness (`C^∞`) of `radialPowerFactor t` on `𝔹ⁿ`. -/
theorem contMDiff_radialPowerFactor {n : ℕ} (t : ℝ) :
    ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ (radialPowerFactor (n := n) t) := by
  intro y
  have h1 : ContDiffAt ℝ ∞ (fun z : Eucl n ↦ 1 - ‖z‖ ^ 2) y.1 :=
    (contDiff_one_sub_norm_sq n).contDiffAt
  have hlog : ContDiffAt ℝ ∞ (fun z : Eucl n ↦ Real.log (1 - ‖z‖ ^ 2)) y.1 := by
    simpa only [Function.comp_def] using
      (Real.contDiffOn_log.contDiffAt (isOpen_ne.mem_nhds (one_sub_norm_sq_pos y).ne')).comp y.1 h1
  have hamb : ContDiffAt ℝ ∞ (fun z : Eucl n ↦ Real.log 2 - (t / 2) * Real.log (1 - ‖z‖ ^ 2)) y.1 :=
    contDiffAt_const.sub (contDiffAt_const.mul hlog)
  exact hamb.contMDiffAt.comp y (contMDiff_subtype_val.contMDiffAt)

/-- Smoothness (`C^∞`) of `poincareBallFactor` on `𝔹ⁿ`. -/
theorem contMDiff_poincareBallFactor {n : ℕ} :
    ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ (poincareBallFactor (n := n)) :=
  contMDiff_radialPowerFactor 2

lemma exp_neg_two_mul_radialPowerFactor {n : ℕ} (t : ℝ) (y : unitBall n) :
    Real.exp (-2 * radialPowerFactor t y) = (1 - ‖y.1‖ ^ 2) ^ t / 4 := by
  have hpos : 0 < 1 - ‖y.1‖ ^ 2 := one_sub_norm_sq_pos y
  dsimp only [radialPowerFactor]
  have hlin : -2 * (Real.log 2 - (t / 2) * Real.log (1 - ‖y.1‖ ^ 2)) =
      Real.log (1 - ‖y.1‖ ^ 2) * t - Real.log 4 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    ring
  rw [hlin, Real.exp_sub, Real.exp_log (by norm_num), Real.rpow_def_of_pos hpos]

lemma exp_neg_four_mul_radialPowerFactor {n : ℕ} (t : ℝ) (y : unitBall n) :
    Real.exp (-4 * radialPowerFactor t y) = (1 - ‖y.1‖ ^ 2) ^ (2 * t) / 16 := by
  have h4 : -4 * radialPowerFactor t y =
      (-2 * radialPowerFactor t y) + (-2 * radialPowerFactor t y) := by ring
  rw [h4, Real.exp_add, exp_neg_two_mul_radialPowerFactor, div_mul_div_comm,
    ← Real.rpow_add (one_sub_norm_sq_pos y)]
  norm_num [two_mul]

private lemma hasFDerivAt_radialPower_amb {n : ℕ} (t : ℝ) {z : Eucl n}
    (hz : 1 - ‖z‖ ^ 2 ≠ 0) :
    HasFDerivAt (fun w : Eucl n ↦ Real.log 2 - (t / 2) * Real.log (1 - ‖w‖ ^ 2))
      ((t / (1 - ‖z‖ ^ 2)) • innerSL ℝ z) z := by
  have hnorm : HasFDerivAt (fun w : Eucl n ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
    simpa [two_smul] using (hasFDerivAt_id z).norm_sq
  have hsub : HasFDerivAt (fun w : Eucl n ↦ 1 - ‖w‖ ^ 2) (-((2 : ℝ) • innerSL ℝ z)) z :=
    ((hasFDerivAt_const (1 : ℝ) z).sub hnorm).congr_fderiv (zero_sub _)
  have hlog : HasFDerivAt (fun w : Eucl n ↦ Real.log (1 - ‖w‖ ^ 2))
      ((1 - ‖z‖ ^ 2)⁻¹ • (-((2 : ℝ) • innerSL ℝ z))) z := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_log hz).comp_hasFDerivAt z hsub
  have htot := (hasFDerivAt_const (Real.log 2) z).sub (hlog.const_mul (t / 2))
  refine htot.congr_fderiv ?_
  ext v
  simp only [sub_apply, zero_apply, smul_apply, neg_apply, smul_eq_mul]
  ring

/-- `‖∇ f‖_g^2 = t^2 ‖y‖^2 / (1 - ‖y‖^2)^2` for `f = radialPowerFactor t` on `𝔹ⁿ`. -/
lemma flatNormSqGrad_radialPowerFactor {n : ℕ} (t : ℝ) (y : unitBall n) :
    flatNormSqGrad (contMDiff_radialPowerFactor (n := n) t) y =
      t ^ 2 * ‖y.1‖ ^ 2 / (1 - ‖y.1‖ ^ 2) ^ 2 := by
  let _ : RiemannianBundle (fun z : unitBall n ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
    ⟨(flatMetricOpen (unitBall n)).toRiemannianMetric⟩
  have hy_ne : 1 - ‖y.1‖ ^ 2 ≠ 0 := (one_sub_norm_sq_pos y).ne'
  let fAmb : Eucl n → ℝ := fun w ↦ Real.log 2 - (t / 2) * Real.log (1 - ‖w‖ ^ 2)
  have hfd := hasFDerivAt_radialPower_amb t hy_ne
  have hgrad : gradient fAmb y.1 = (t / (1 - ‖y.1‖ ^ 2)) • y.1 := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_gradient_left, hfd.fderiv]
    simp only [smul_apply, innerSL_apply_apply ℝ, real_inner_smul_left, smul_eq_mul]
  have hcomp : radialPowerFactor (n := n) t = fAmb ∘ Subtype.val := rfl
  rw [flatNormSqGrad_apply]
  simp only
  rw [← real_inner_self_eq_norm_sq, hcomp,
    inner_mgradient_flat_comp_val (unitBall n) hfd.differentiableAt hfd.differentiableAt,
    hgrad, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hy_ne]

/-- `Δ_g f = t (n + (2 - n) ‖y‖^2) / (1 - ‖y‖^2)^2` for `f = radialPowerFactor t` on `𝔹ⁿ`. -/
lemma flatLaplacian_radialPowerFactor {n : ℕ} (t : ℝ) (y : unitBall n) :
    flatLaplacian (contMDiff_radialPowerFactor (n := n) t) y =
      t * ((n : ℝ) + (2 - (n : ℝ)) * ‖y.1‖ ^ 2) / (1 - ‖y.1‖ ^ 2) ^ 2 := by
  let _ : RiemannianBundle (fun z : unitBall n ↦ TangentSpace 𝓘(ℝ, Eucl n) z) :=
    ⟨(flatMetricOpen (unitBall n)).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : Eucl n ↦ TangentSpace 𝓘(ℝ, Eucl n) x) :=
    ⟨(riemannianMetricVectorSpace (Eucl n)).toRiemannianMetric⟩
  have hy_ne : 1 - ‖y.1‖ ^ 2 ≠ 0 := (one_sub_norm_sq_pos y).ne'
  have hiso := isLocalRiemannianIsometry_subtypeVal (unitBall n)
  let fAmb : Eucl n → ℝ := fun w ↦ Real.log 2 - (t / 2) * Real.log (1 - ‖w‖ ^ 2)
  have h1 : ContDiffAt ℝ ∞ (fun z : Eucl n ↦ 1 - ‖z‖ ^ 2) y.1 :=
    (contDiff_one_sub_norm_sq n).contDiffAt
  have hlog : ContDiffAt ℝ ∞ (fun z : Eucl n ↦ Real.log (1 - ‖z‖ ^ 2)) y.1 := by
    simpa only [Function.comp_def] using
      (Real.contDiffOn_log.contDiffAt (isOpen_ne.mem_nhds hy_ne)).comp y.1 h1
  have hfAmb_c2 : ContDiffAt ℝ 2 fAmb y.1 :=
    (contDiffAt_const.sub (contDiffAt_const.mul hlog)).of_le (by simp)
  have hcomp : radialPowerFactor (n := n) t = fAmb ∘ Subtype.val := rfl
  rw [flatLaplacian_apply, hcomp, hiso.laplaceBeltrami_comp (x := y) hfAmb_c2.contMDiffAt]
  let gradFormula : Eucl n → Eucl n := fun z ↦ (t / (1 - ‖z‖ ^ 2)) • z
  have hgrad_ev : gradient fAmb =ᶠ[𝓝 y.1] gradFormula := by
    have hopen : IsOpen {z : Eucl n | 0 < 1 - ‖z‖ ^ 2} :=
      isOpen_lt continuous_const (contDiff_one_sub_norm_sq n).continuous
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds (one_sub_norm_sq_pos y)) fun z hz ↦ ?_
    have hfd := hasFDerivAt_radialPower_amb t (hz : 0 < 1 - ‖z‖ ^ 2).ne'
    apply ext_inner_right ℝ
    intro w
    rw [inner_gradient_left, hfd.fderiv]
    simp only [gradFormula, smul_apply, innerSL_apply_apply ℝ, real_inner_smul_left, smul_eq_mul]
  have hnorm_fd : HasFDerivAt (fun z : Eucl n ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y.1) y.1 := by
    simpa [two_smul] using (hasFDerivAt_id y.1).norm_sq
  have hsub_fd : HasFDerivAt (fun z : Eucl n ↦ 1 - ‖z‖ ^ 2)
      (-((2 : ℝ) • innerSL ℝ y.1)) y.1 :=
    ((hasFDerivAt_const (1 : ℝ) y.1).sub hnorm_fd).congr_fderiv (zero_sub _)
  have hcoeff_fd : HasFDerivAt (fun z : Eucl n ↦ t / (1 - ‖z‖ ^ 2))
      ((2 * t / (1 - ‖y.1‖ ^ 2) ^ 2) • innerSL ℝ y.1) y.1 := by
    have h1 := ((hasDerivAt_inv hy_ne).comp_hasFDerivAt y.1 hsub_fd).const_mul t
    refine h1.congr_fderiv ?_
    ext v
    simp only [smul_apply, neg_apply, innerSL_apply_apply ℝ, smul_eq_mul]
    field_simp [hy_ne]
  have hgf_diff : DifferentiableAt ℝ gradFormula y.1 :=
    hcoeff_fd.differentiableAt.smul differentiableAt_id
  rw [laplaceBeltrami_eq_laplacian_of_differentiableAt_gradient
    (hgf_diff.congr_of_eventuallyEq hgrad_ev),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin n) ℝ)]
  dsimp only
  have hf1_ev : fderiv ℝ fAmb =ᶠ[𝓝 y.1]
      fun z : Eucl n ↦ (t / (1 - ‖z‖ ^ 2)) • innerSL ℝ z := by
    have hopen : IsOpen {z : Eucl n | 0 < 1 - ‖z‖ ^ 2} :=
      isOpen_lt continuous_const (contDiff_one_sub_norm_sq n).continuous
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds (one_sub_norm_sq_pos y)) fun z hz ↦
      (hasFDerivAt_radialPower_amb t (hz : 0 < 1 - ‖z‖ ^ 2).ne').fderiv
  have hf2 : fderiv ℝ (fderiv ℝ fAmb) y.1 =
      fderiv ℝ (fun z : Eucl n ↦ (t / (1 - ‖z‖ ^ 2)) • innerSL ℝ z) y.1 :=
    Filter.EventuallyEq.fderiv_eq hf1_ev
  have hpi : (fun z : Eucl n ↦ (t / (1 - ‖z‖ ^ 2)) • innerSL ℝ z) =
      (fun z : Eucl n ↦ t / (1 - ‖z‖ ^ 2)) • ⇑(innerSL ℝ) := rfl
  have hf2_val := (hcoeff_fd.smul (innerSL ℝ).hasFDerivAt).fderiv
  have hsum_terms :
      (∑ i : Fin n, iteratedFDeriv ℝ 2 fAmb y.1
        ![EuclideanSpace.basisFun (Fin n) ℝ i, EuclideanSpace.basisFun (Fin n) ℝ i]) =
      ∑ i : Fin n, ((2 * t / (1 - ‖y.1‖ ^ 2) ^ 2) * (y.1.ofLp i) ^ 2 +
        t / (1 - ‖y.1‖ ^ 2)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hf2]
    rw [hpi, hf2_val]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, EuclideanSpace.basisFun_apply]
    simp only [innerSL_apply_apply ℝ, EuclideanSpace.inner_single_right, conj_trivial,
      one_mul, smul_eq_mul]
    have hself_i : (EuclideanSpace.single i (1 : ℝ) : Eucl n).ofLp i = 1 := by
      change (Pi.single i (1 : ℝ) : Fin n → ℝ) i = 1
      simp
    rw [hself_i]
    ring
  rw [hsum_terms, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hnorm_sum : (∑ i : Fin n, (y.1.ofLp i) ^ 2) = ‖y.1‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, sq]
  rw [hnorm_sum]
  field_simp [hy_ne]
  ring

end RadialGeometry

/-! ### Proposition 1.4, Corollary 1.5, and Section 6 Radial Results -/

section RadialTheorems

/-- Coordinate-free radial Laplacian expression `f''(r) + (n - 1) f'(r) / r` with its
removable limit `n f''(0)` at the origin `r = 0`. -/
@[expose] def radialLaplacian (n : ℕ) (f' f'' : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r = 0 then (n : ℝ) * f'' 0 else f'' r + ((n : ℝ) - 1) / r * f' r

/-- **Proposition 1.4** (`arXiv:2412.15643`, Proposition 1.4 / Equation `(1.9)`):
for a conformally flat manifold `(U, e^(2f) g)` with radial conformal factor `f` having radial
derivatives `f'`, `f''`, the Dirichlet eigenvalues `λ_0 ≤ … ≤ λ_k` and orthonormal
eigenfunctions `u_0, …, u_{k-1}` satisfy
```
  ∑ i, (λ_k - λ_i)^2 * (n * ∫_Ω e^(-2f) u_i^2)
    ≤ ∑ i, (λ_k - λ_i) *
        (4 λ_i ∫_Ω e^(-2f) u_i^2
         - (n^2 - 4n - 4) ∫_Ω e^(-4f) (f'(‖x‖))^2 u_i^2
         - 2n ∫_Ω e^(-4f) (radialLaplacian n f' f'' ‖x‖) u_i^2).
``` -/
theorem proposition_1_4 {n : ℕ} {U : Opens (Eucl n)} {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ f)
    (f' f'' : ℝ → ℝ)
    (hgrad_rad : ∀ y : U, flatNormSqGrad hf y = (f' ‖y.1‖) ^ 2)
    (hlap_rad : ∀ y : U, flatLaplacian hf y = radialLaplacian n f' f'' ‖y.1‖)
    (Ω : Opens (ConformalOpen hf))
    (hΩ_compact : IsCompact (closure (Ω : Set (ConformalOpen hf))))
    (hdiv : ∀ (v : ConformalOpen hf → ℝ)
        (X : (x : ConformalOpen hf) → TangentSpace 𝓘(ℝ, Eucl n) x),
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen hf))) →
      ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
        (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, Eucl n) (ConformalOpen hf))) →
      ∫ x in (Ω : Set (ConformalOpen hf)),
          v x * divergence 𝓘(ℝ, Eucl n) X x
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) =
        -∫ x in (Ω : Set (ConformalOpen hf)), mvfderiv 𝓘(ℝ, Eucl n) v x (X x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf))
    {k : ℕ} (lam : Fin (k + 1) → ℝ)
    (hlam_le : ∀ i : Fin k, lam i.castSucc ≤ lam (Fin.last k))
    (u : Fin k → ConformalOpen hf → ℝ)
    (hu_smooth : ∀ i, ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 (u i))
    (hu_bdry : ∀ i, Set.EqOn (u i) 0 (frontier (Ω : Set (ConformalOpen hf))))
    (hu_eig : ∀ i, ∀ x ∈ (Ω : Set (ConformalOpen hf)),
      laplaceBeltrami 𝓘(ℝ, Eucl n) (u i) x = -lam i.castSucc * u i x)
    (hu_ortho : ∀ i j,
      ∫ x in (Ω : Set (ConformalOpen hf)), u i x * u j x
        ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) = if i = j then 1 else 0)
    (hrayleigh : ∀ v : ConformalOpen hf → ℝ,
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen hf))) →
      (∀ j : Fin k,
        ∫ x in (Ω : Set (ConformalOpen hf)), v x * u j x
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) = 0) →
      lam (Fin.last k) *
          ∫ x in (Ω : Set (ConformalOpen hf)), v x ^ 2
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) ≤
        ∫ x in (Ω : Set (ConformalOpen hf)),
          v x * (-laplaceBeltrami 𝓘(ℝ, Eucl n) v x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf)) :
    ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
        ((n : ℝ) * ∫ x in (Ω : Set (ConformalOpen hf)),
          Real.exp (-2 * f x.ofWithMetric) * (u i x) ^ 2
          ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf)) ≤
      ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) *
        (4 * lam i.castSucc *
            ∫ x in (Ω : Set (ConformalOpen hf)),
              Real.exp (-2 * f x.ofWithMetric) * (u i x) ^ 2
              ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) -
          ((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4) *
            ∫ x in (Ω : Set (ConformalOpen hf)),
              Real.exp (-4 * f x.ofWithMetric) * (f' ‖x.ofWithMetric.1‖) ^ 2 * (u i x) ^ 2
              ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf) -
          2 * (n : ℝ) *
            ∫ x in (Ω : Set (ConformalOpen hf)),
              Real.exp (-4 * f x.ofWithMetric) *
                (radialLaplacian n f' f'' ‖x.ofWithMetric.1‖) * (u i x) ^ 2
              ∂riemannianVolume 𝓘(ℝ, Eucl n) (ConformalOpen hf)) := by
  have hgen := proposition_1_1_general_conformal hf Ω hΩ_compact hdiv lam hlam_le
    u hu_smooth hu_bdry hu_eig hu_ortho hrayleigh
  simp_rw [hgrad_rad, hlap_rad] at hgen
  exact hgen

/-- **Radial power conformal inequality** (`arXiv:2412.15643`, Sections 5–6):
on `(𝔹ⁿ, 4 (1 - ‖x‖^2)^(-t) g)` (`1 ≤ n`, `t : ℝ`),
```
  ∑ i, (lam k - lam i)^2 * (n * ∫_Ω (1 - ‖x‖^2)^t u_i^2)
    ≤ ∑ i, (lam k - lam i) *
        (4 * lam i * ∫_Ω (1 - ‖x‖^2)^t u_i^2
         - (t * n^2 / 2) * ∫_Ω (1 - ‖x‖^2)^(2*t - 2) u_i^2
         + (-(n^2 - 4n - 4)/4 * t^2 + t*(n - 2)*n/2) *
             ∫_Ω (1 - ‖x‖^2)^(2*t - 2) * ‖x‖^2 * u_i^2).
``` -/
theorem radial_power_inequality {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    (Ω : Opens (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)))
    (hΩ_compact : IsCompact
      (closure (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)))))
    (hdiv : ∀ (v : ConformalOpen (contMDiff_radialPowerFactor (n := n) t) → ℝ)
        (X : (x : ConformalOpen (contMDiff_radialPowerFactor (n := n) t)) →
          TangentSpace 𝓘(ℝ, Eucl n) x),
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)))) →
      ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
        (fun x ↦ (⟨x, X x⟩ :
          TangentBundle 𝓘(ℝ, Eucl n) (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)))) →
      ∫ x in (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))),
          v x * divergence 𝓘(ℝ, Eucl n) X x
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)) =
        -∫ x in (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))),
          mvfderiv 𝓘(ℝ, Eucl n) v x (X x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)))
    {k : ℕ} (lam : Fin (k + 1) → ℝ)
    (hlam_le : ∀ i : Fin k, lam i.castSucc ≤ lam (Fin.last k))
    (u : Fin k → ConformalOpen (contMDiff_radialPowerFactor (n := n) t) → ℝ)
    (hu_smooth : ∀ i, ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 (u i))
    (hu_bdry : ∀ i,
      Set.EqOn (u i) 0
        (frontier (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)))))
    (hu_eig : ∀ i,
      ∀ x ∈ (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))),
        laplaceBeltrami 𝓘(ℝ, Eucl n) (u i) x = -lam i.castSucc * u i x)
    (hu_ortho : ∀ i j,
      ∫ x in (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))), u i x * u j x
        ∂riemannianVolume 𝓘(ℝ, Eucl n)
          (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)) = if i = j then 1 else 0)
    (hrayleigh : ∀ v : ConformalOpen (contMDiff_radialPowerFactor (n := n) t) → ℝ,
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)))) →
      (∀ j : Fin k,
        ∫ x in (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))), v x * u j x
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)) = 0) →
      lam (Fin.last k) *
          ∫ x in (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))), v x ^ 2
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)) ≤
        ∫ x in (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))),
          v x * (-laplaceBeltrami 𝓘(ℝ, Eucl n) v x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))) :
    ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
        ((n : ℝ) *
          ∫ x in (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))),
            (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ t * (u i x) ^ 2
            ∂riemannianVolume 𝓘(ℝ, Eucl n)
              (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))) ≤
      ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) *
        (4 * lam i.castSucc *
            ∫ x in (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))),
              (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ t * (u i x) ^ 2
              ∂riemannianVolume 𝓘(ℝ, Eucl n)
                (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)) -
          (t * (n : ℝ) ^ 2 / 2) *
            ∫ x in (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))),
              (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) * (u i x) ^ 2
              ∂riemannianVolume 𝓘(ℝ, Eucl n)
                (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)) +
          (-((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4) / 4 * t ^ 2 +
              t * ((n : ℝ) - 2) * (n : ℝ) / 2) *
            ∫ x in (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))),
              (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) *
                ‖x.ofWithMetric.1‖ ^ 2 * (u i x) ^ 2
              ∂riemannianVolume 𝓘(ℝ, Eucl n)
                (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))) := by
  have _ := hn
  have : T2Space (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)) :=
    (WithMetric.homeomorph _).symm.t2Space
  have hgen := proposition_1_1_general_conformal (contMDiff_radialPowerFactor (n := n) t) Ω
    hΩ_compact hdiv lam hlam_le u hu_smooth hu_bdry hu_eig hu_ortho hrayleigh
  let dV := riemannianVolume 𝓘(ℝ, Eucl n)
    (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))
  let sΩ : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)) :=
    (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)))
  have hsΩ : MeasurableSet sΩ := Ω.isOpen.measurableSet
  have hexp_t : ∀ i : Fin k,
      ∫ x in sΩ, Real.exp (-2 * radialPowerFactor t x.ofWithMetric) * (u i x) ^ 2 ∂dV =
        (1 / 4 : ℝ) *
          ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ t * (u i x) ^ 2 ∂dV := by
    intro i
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hsΩ fun x _ ↦ ?_
    rw [exp_neg_two_mul_radialPowerFactor]
    ring
  have hcomb : ∀ i : Fin k,
      -((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4) *
          ∫ x in sΩ, Real.exp (-4 * radialPowerFactor t x.ofWithMetric) *
            flatNormSqGrad (contMDiff_radialPowerFactor (n := n) t) x.ofWithMetric *
            (u i x) ^ 2 ∂dV -
        2 * (n : ℝ) *
          ∫ x in sΩ, Real.exp (-4 * radialPowerFactor t x.ofWithMetric) *
            flatLaplacian (contMDiff_radialPowerFactor (n := n) t) x.ofWithMetric *
            (u i x) ^ 2 ∂dV =
        (1 / 4 : ℝ) *
          (-(t * (n : ℝ) ^ 2 / 2) *
              ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) * (u i x) ^ 2 ∂dV +
            (-((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4) / 4 * t ^ 2 +
                t * ((n : ℝ) - 2) * (n : ℝ) / 2) *
              ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) *
                ‖x.ofWithMetric.1‖ ^ 2 * (u i x) ^ 2 ∂dV) := by
    intro i
    have h1 :
        ∫ x in sΩ, Real.exp (-4 * radialPowerFactor t x.ofWithMetric) *
            flatNormSqGrad (contMDiff_radialPowerFactor (n := n) t) x.ofWithMetric *
            (u i x) ^ 2 ∂dV =
          (t ^ 2 / 16) *
            ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) *
              ‖x.ofWithMetric.1‖ ^ 2 * (u i x) ^ 2 ∂dV := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hsΩ fun x _ ↦ ?_
      have hpos : 0 < 1 - ‖x.ofWithMetric.1‖ ^ 2 := one_sub_norm_sq_pos x.ofWithMetric
      have hrpow : (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t) /
          (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ 2 =
          (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) := by
        rw [Real.rpow_sub hpos, Real.rpow_two]
      rw [exp_neg_four_mul_radialPowerFactor, flatNormSqGrad_radialPowerFactor]
      calc (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t) / 16 *
            (t ^ 2 * ‖x.ofWithMetric.1‖ ^ 2 / (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ 2) *
            (u i x) ^ 2
          = (t ^ 2 / 16) * (((1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t) /
              (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ 2) *
              ‖x.ofWithMetric.1‖ ^ 2 * (u i x) ^ 2) := by ring
        _ = _ := by rw [hrpow]
    have h2 :
        ∫ x in sΩ, Real.exp (-4 * radialPowerFactor t x.ofWithMetric) *
            flatLaplacian (contMDiff_radialPowerFactor (n := n) t) x.ofWithMetric *
            (u i x) ^ 2 ∂dV =
          (t * (n : ℝ) / 16) *
              ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) * (u i x) ^ 2 ∂dV +
            (t * (2 - (n : ℝ)) / 16) *
              ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) *
                ‖x.ofWithMetric.1‖ ^ 2 * (u i x) ^ 2 ∂dV := by
      have hcA : Continuous (fun x : ConformalOpen (contMDiff_radialPowerFactor (n := n) t) ↦
          (t * (n : ℝ) / 16) *
            ((1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) * (u i x) ^ 2)) := by
        have hbase : Continuous (fun x : ConformalOpen (contMDiff_radialPowerFactor (n := n) t) ↦
            1 - ‖x.ofWithMetric.1‖ ^ 2) :=
          continuous_const.sub ((continuous_subtype_val.comp
            WithMetric.continuous_ofWithMetric).norm.pow 2)
        exact continuous_const.mul ((hbase.rpow_const fun x ↦
          Or.inl (one_sub_norm_sq_pos x.ofWithMetric).ne').mul ((hu_smooth i).continuous.pow 2))
      have hcB : Continuous (fun x : ConformalOpen (contMDiff_radialPowerFactor (n := n) t) ↦
          (t * (2 - (n : ℝ)) / 16) *
            ((1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) *
              ‖x.ofWithMetric.1‖ ^ 2 * (u i x) ^ 2)) := by
        have hbase : Continuous (fun x : ConformalOpen (contMDiff_radialPowerFactor (n := n) t) ↦
            1 - ‖x.ofWithMetric.1‖ ^ 2) :=
          continuous_const.sub ((continuous_subtype_val.comp
            WithMetric.continuous_ofWithMetric).norm.pow 2)
        have hnorm2 : Continuous (fun x : ConformalOpen (contMDiff_radialPowerFactor (n := n) t) ↦
            ‖x.ofWithMetric.1‖ ^ 2) :=
          (continuous_subtype_val.comp WithMetric.continuous_ofWithMetric).norm.pow 2
        exact continuous_const.mul (((hbase.rpow_const fun x ↦
          Or.inl (one_sub_norm_sq_pos x.ofWithMetric).ne').mul hnorm2).mul
          ((hu_smooth i).continuous.pow 2))
      have hcongr :
          ∫ x in sΩ, Real.exp (-4 * radialPowerFactor t x.ofWithMetric) *
              flatLaplacian (contMDiff_radialPowerFactor (n := n) t) x.ofWithMetric *
              (u i x) ^ 2 ∂dV =
            ∫ x in sΩ, ((t * (n : ℝ) / 16) *
                ((1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) * (u i x) ^ 2) +
              (t * (2 - (n : ℝ)) / 16) *
                ((1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) *
                  ‖x.ofWithMetric.1‖ ^ 2 * (u i x) ^ 2)) ∂dV := by
        refine setIntegral_congr_fun hsΩ fun x _ ↦ ?_
        have hpos : 0 < 1 - ‖x.ofWithMetric.1‖ ^ 2 := one_sub_norm_sq_pos x.ofWithMetric
        have hrpow : (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t) /
            (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ 2 =
            (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) := by
          rw [Real.rpow_sub hpos, Real.rpow_two]
        rw [exp_neg_four_mul_radialPowerFactor, flatLaplacian_radialPowerFactor]
        calc (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t) / 16 *
              (t * ((n : ℝ) + (2 - (n : ℝ)) * ‖x.ofWithMetric.1‖ ^ 2) /
                (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ 2) * (u i x) ^ 2
            = (t * (n : ℝ) / 16) * (((1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t) /
                (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ 2) * (u i x) ^ 2) +
              (t * (2 - (n : ℝ)) / 16) * (((1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t) /
                (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ 2) *
                ‖x.ofWithMetric.1‖ ^ 2 * (u i x) ^ 2) := by ring
          _ = _ := by rw [hrpow]
      have hadd := integral_add
        ((hcA.continuousOn.integrableOn_compact (μ := dV) hΩ_compact).mono_set subset_closure)
        ((hcB.continuousOn.integrableOn_compact (μ := dV) hΩ_compact).mono_set subset_closure)
      rw [hcongr, hadd, integral_const_mul, integral_const_mul]
    rw [h1, h2]
    ring
  have hscaled :
      (1 / 4 : ℝ) *
          (∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
            ((n : ℝ) *
              ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ t * (u i x) ^ 2 ∂dV)) ≤
        (1 / 4 : ℝ) *
          (∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) *
            (4 * lam i.castSucc *
                ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ t * (u i x) ^ 2 ∂dV -
              (t * (n : ℝ) ^ 2 / 2) *
                ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) * (u i x) ^ 2 ∂dV +
              (-((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4) / 4 * t ^ 2 +
                  t * ((n : ℝ) - 2) * (n : ℝ) / 2) *
                ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) *
                  ‖x.ofWithMetric.1‖ ^ 2 * (u i x) ^ 2 ∂dV)) := by
    have hgen' :
        ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
            ((n : ℝ) * ((1 / 4 : ℝ) *
              ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ t * (u i x) ^ 2 ∂dV)) ≤
          ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) *
            (4 * lam i.castSucc * ((1 / 4 : ℝ) *
              ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ t * (u i x) ^ 2 ∂dV) +
              (1 / 4 : ℝ) *
                (-(t * (n : ℝ) ^ 2 / 2) *
                    ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) * (u i x) ^ 2 ∂dV +
                  (-((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4) / 4 * t ^ 2 +
                      t * ((n : ℝ) - 2) * (n : ℝ) / 2) *
                    ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) *
                      ‖x.ofWithMetric.1‖ ^ 2 * (u i x) ^ 2 ∂dV)) := by
      dsimp only [sΩ, dV]
      dsimp only [sΩ, dV] at hexp_t hcomb
      have hlhs_eq :
          ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
              ((n : ℝ) * ((1 / 4 : ℝ) *
                ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ t * (u i x) ^ 2 ∂dV)) =
            ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
              ((n : ℝ) *
                ∫ x in sΩ, Real.exp (-2 * radialPowerFactor t x.ofWithMetric) * (u i x) ^ 2 ∂dV) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hexp_t i]
      have hrhs_eq :
          ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) *
              (4 * lam i.castSucc *
                  ∫ x in sΩ, Real.exp (-2 * radialPowerFactor t x.ofWithMetric) * (u i x) ^ 2 ∂dV -
                ((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4) *
                  ∫ x in sΩ, Real.exp (-4 * radialPowerFactor t x.ofWithMetric) *
                    flatNormSqGrad (contMDiff_radialPowerFactor t) x.ofWithMetric *
                    (u i x) ^ 2 ∂dV -
                2 * (n : ℝ) *
                  ∫ x in sΩ, Real.exp (-4 * radialPowerFactor t x.ofWithMetric) *
                    flatLaplacian (contMDiff_radialPowerFactor t) x.ofWithMetric *
                    (u i x) ^ 2 ∂dV) =
            ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) *
              (4 * lam i.castSucc * ((1 / 4 : ℝ) *
                ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ t * (u i x) ^ 2 ∂dV) +
                (1 / 4 : ℝ) *
                  (-(t * (n : ℝ) ^ 2 / 2) *
                      ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) * (u i x) ^ 2 ∂dV +
                    (-((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4) / 4 * t ^ 2 +
                        t * ((n : ℝ) - 2) * (n : ℝ) / 2) *
                      ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) *
                        ‖x.ofWithMetric.1‖ ^ 2 * (u i x) ^ 2 ∂dV)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hexp_t i, ← hcomb i]; ring
      exact hlhs_eq.trans_le (hgen.trans_eq hrhs_eq)
    have hlhs :
        (1 / 4 : ℝ) *
            (∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
              ((n : ℝ) *
                ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ t * (u i x) ^ 2 ∂dV)) =
          ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
            ((n : ℝ) * ((1 / 4 : ℝ) *
              ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ t * (u i x) ^ 2 ∂dV)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hrhs :
        (1 / 4 : ℝ) *
            (∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) *
              (4 * lam i.castSucc *
                  ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ t * (u i x) ^ 2 ∂dV -
                (t * (n : ℝ) ^ 2 / 2) *
                  ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) * (u i x) ^ 2 ∂dV +
                (-((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4) / 4 * t ^ 2 +
                    t * ((n : ℝ) - 2) * (n : ℝ) / 2) *
                  ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) *
                    ‖x.ofWithMetric.1‖ ^ 2 * (u i x) ^ 2 ∂dV)) =
          ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) *
            (4 * lam i.castSucc * ((1 / 4 : ℝ) *
              ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ t * (u i x) ^ 2 ∂dV) +
              (1 / 4 : ℝ) *
                (-(t * (n : ℝ) ^ 2 / 2) *
                    ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) * (u i x) ^ 2 ∂dV +
                  (-((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4) / 4 * t ^ 2 +
                      t * ((n : ℝ) - 2) * (n : ℝ) / 2) *
                    ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) *
                      ‖x.ofWithMetric.1‖ ^ 2 * (u i x) ^ 2 ∂dV)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlhs, hrhs]
    exact hgen'
  exact le_of_mul_le_mul_left hscaled (by norm_num)

/-- **Corollary 1.5** (`arXiv:2412.15643`, Corollary 1.5 / Equation `(1.10)`):
on the Poincaré unit ball model `ℍⁿ(-1) = (𝔹ⁿ, 4 (1 - ‖x‖^2)^(-2) g)` (`1 ≤ n`),
```
  ∑ i, (lam k - lam i)^2 * (n * ∫_Ω (1 - ‖x‖^2)^2 u_i^2)
    ≤ ∑ i, (lam k - lam i) * (4 * lam i * ∫_Ω (1 - ‖x‖^2)^2 u_i^2
        - n^2 * ∫_Ω (1 - ‖x‖^2)^2 u_i^2 + (2n + 4) * ∫_Ω (1 - ‖x‖^2)^2 * ‖x‖^2 * u_i^2).
``` -/
theorem corollary_1_5 {n : ℕ} (hn : 1 ≤ n)
    (Ω : Opens (ConformalOpen (contMDiff_poincareBallFactor (n := n))))
    (hΩ_compact : IsCompact
      (closure (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n))))))
    (hdiv : ∀ (v : ConformalOpen (contMDiff_poincareBallFactor (n := n)) → ℝ)
        (X : (x : ConformalOpen (contMDiff_poincareBallFactor (n := n))) →
          TangentSpace 𝓘(ℝ, Eucl n) x),
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n))))) →
      ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
        (fun x ↦ (⟨x, X x⟩ :
          TangentBundle 𝓘(ℝ, Eucl n) (ConformalOpen (contMDiff_poincareBallFactor (n := n))))) →
      ∫ x in (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n)))),
          v x * divergence 𝓘(ℝ, Eucl n) X x
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_poincareBallFactor (n := n))) =
        -∫ x in (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n)))),
          mvfderiv 𝓘(ℝ, Eucl n) v x (X x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_poincareBallFactor (n := n))))
    {k : ℕ} (lam : Fin (k + 1) → ℝ)
    (hlam_le : ∀ i : Fin k, lam i.castSucc ≤ lam (Fin.last k))
    (u : Fin k → ConformalOpen (contMDiff_poincareBallFactor (n := n)) → ℝ)
    (hu_smooth : ∀ i, ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 (u i))
    (hu_bdry : ∀ i,
      Set.EqOn (u i) 0
        (frontier (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n))))))
    (hu_eig : ∀ i,
      ∀ x ∈ (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n)))),
        laplaceBeltrami 𝓘(ℝ, Eucl n) (u i) x = -lam i.castSucc * u i x)
    (hu_ortho : ∀ i j,
      ∫ x in (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n)))), u i x * u j x
        ∂riemannianVolume 𝓘(ℝ, Eucl n)
          (ConformalOpen (contMDiff_poincareBallFactor (n := n))) = if i = j then 1 else 0)
    (hrayleigh : ∀ v : ConformalOpen (contMDiff_poincareBallFactor (n := n)) → ℝ,
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n))))) →
      (∀ j : Fin k,
        ∫ x in (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n)))), v x * u j x
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_poincareBallFactor (n := n))) = 0) →
      lam (Fin.last k) *
          ∫ x in (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n)))), v x ^ 2
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_poincareBallFactor (n := n))) ≤
        ∫ x in (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n)))),
          v x * (-laplaceBeltrami 𝓘(ℝ, Eucl n) v x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_poincareBallFactor (n := n)))) :
    ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 *
        ((n : ℝ) *
          ∫ x in (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n)))),
            (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 : ℝ) * (u i x) ^ 2
            ∂riemannianVolume 𝓘(ℝ, Eucl n)
              (ConformalOpen (contMDiff_poincareBallFactor (n := n)))) ≤
      ∑ i : Fin k, (lam (Fin.last k) - lam i.castSucc) *
        (4 * lam i.castSucc *
            ∫ x in (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n)))),
              (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 : ℝ) * (u i x) ^ 2
              ∂riemannianVolume 𝓘(ℝ, Eucl n)
                (ConformalOpen (contMDiff_poincareBallFactor (n := n))) -
          (n : ℝ) ^ 2 *
            ∫ x in (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n)))),
              (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 : ℝ) * (u i x) ^ 2
              ∂riemannianVolume 𝓘(ℝ, Eucl n)
                (ConformalOpen (contMDiff_poincareBallFactor (n := n))) +
          (2 * (n : ℝ) + 4) *
            ∫ x in (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n)))),
              (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 : ℝ) * ‖x.ofWithMetric.1‖ ^ 2 * (u i x) ^ 2
              ∂riemannianVolume 𝓘(ℝ, Eucl n)
                (ConformalOpen (contMDiff_poincareBallFactor (n := n)))) := by
  have hrad := radial_power_inequality hn 2 Ω hΩ_compact hdiv lam hlam_le
    u hu_smooth hu_bdry hu_eig hu_ortho hrayleigh
  have hexp_eq : (2 : ℝ) * 2 - 2 = 2 := by norm_num
  rw [hexp_eq] at hrad
  refine hrad.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have h1 : (2 : ℝ) * (n : ℝ) ^ 2 / 2 = (n : ℝ) ^ 2 := by ring
  have h2 : -((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4) / 4 * (2 : ℝ) ^ 2 +
      2 * ((n : ℝ) - 2) * (n : ℝ) / 2 = 2 * (n : ℝ) + 4 := by ring
  rw [h1, h2]
  rfl

private lemma pos_integral_weight_mul_sq {n : ℕ}
    (Ω : Opens (ConformalOpen (contMDiff_poincareBallFactor (n := n))))
    (hΩ_compact : IsCompact
      (closure (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n))))))
    (w : ConformalOpen (contMDiff_poincareBallFactor (n := n)) → ℝ)
    (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    (u0 : ConformalOpen (contMDiff_poincareBallFactor (n := n)) → ℝ)
    (hu0_smooth : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 u0)
    (hu0_norm :
      ∫ x in (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n)))),
        u0 x * u0 x ∂riemannianVolume 𝓘(ℝ, Eucl n)
          (ConformalOpen (contMDiff_poincareBallFactor (n := n))) = 1) :
    0 < ∫ x in (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n)))),
      w x * (u0 x) ^ 2 ∂riemannianVolume 𝓘(ℝ, Eucl n)
        (ConformalOpen (contMDiff_poincareBallFactor (n := n))) := by
  have : T2Space (ConformalOpen (contMDiff_poincareBallFactor (n := n))) :=
    (WithMetric.homeomorph _).symm.t2Space
  let dV := riemannianVolume 𝓘(ℝ, Eucl n)
    (ConformalOpen (contMDiff_poincareBallFactor (n := n)))
  let sΩ : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n))) :=
    (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n))))
  have hsΩ : MeasurableSet sΩ := Ω.isOpen.measurableSet
  have hnonneg : 0 ≤ ∫ x in sΩ, w x * (u0 x) ^ 2 ∂dV :=
    setIntegral_nonneg hsΩ fun x _ ↦ mul_nonneg (hw_pos x).le (sq_nonneg _)
  refine lt_of_le_of_ne hnonneg (fun heq0 ↦ ?_)
  have hc : Continuous (fun x ↦ w x * (u0 x) ^ 2) :=
    hw_cont.mul (hu0_smooth.continuous.pow 2)
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ mul_nonneg (hw_pos x).le (sq_nonneg _))
    ((hc.continuousOn.integrableOn_compact hΩ_compact).mono_set
      subset_closure)).mp heq0.symm
  have hu0_ae : ∀ᵐ x ∂(dV.restrict sΩ), u0 x * u0 x = 0 := by
    filter_upwards [hae] with x hx
    have hsq0 : (u0 x) ^ 2 = 0 := (mul_eq_zero.mp hx).resolve_left (hw_pos x).ne'
    simpa only [sq] using hsq0
  have hzero : ∫ x in sΩ, u0 x * u0 x ∂dV = 0 := integral_eq_zero_of_ae hu0_ae
  linarith [hu0_norm]

/-- **Second proof of Theorem 1.3** (`arXiv:2412.15643`, Section 5, lines 509–527):
deducing `λ₁ - λ₀ ≤ (4 / n) (λ₀ - (n^2 - 2n - 4) / 4)` from Corollary 1.5 (`k = 1`) on the
Poincaré ball `ℍⁿ(-1)` via `‖x‖ < 1`. -/
theorem theorem_1_3_of_poincareBall {n : ℕ} (hn : 1 ≤ n)
    (Ω : Opens (ConformalOpen (contMDiff_poincareBallFactor (n := n))))
    (hΩ_compact : IsCompact
      (closure (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n))))))
    (hdiv : ∀ (v : ConformalOpen (contMDiff_poincareBallFactor (n := n)) → ℝ)
        (X : (x : ConformalOpen (contMDiff_poincareBallFactor (n := n))) →
          TangentSpace 𝓘(ℝ, Eucl n) x),
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n))))) →
      ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
        (fun x ↦ (⟨x, X x⟩ :
          TangentBundle 𝓘(ℝ, Eucl n) (ConformalOpen (contMDiff_poincareBallFactor (n := n))))) →
      ∫ x in (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n)))),
          v x * divergence 𝓘(ℝ, Eucl n) X x
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_poincareBallFactor (n := n))) =
        -∫ x in (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n)))),
          mvfderiv 𝓘(ℝ, Eucl n) v x (X x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_poincareBallFactor (n := n))))
    (lam : Fin 2 → ℝ) (hlam_lt : lam 0 < lam 1)
    (u0 : ConformalOpen (contMDiff_poincareBallFactor (n := n)) → ℝ)
    (hu0_smooth : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 u0)
    (hu0_bdry :
      Set.EqOn u0 0 (frontier (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n))))))
    (hu0_eig : ∀ x ∈ (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n)))),
      laplaceBeltrami 𝓘(ℝ, Eucl n) u0 x = -lam 0 * u0 x)
    (hu0_norm :
      ∫ x in (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n)))), u0 x * u0 x
        ∂riemannianVolume 𝓘(ℝ, Eucl n)
          (ConformalOpen (contMDiff_poincareBallFactor (n := n))) = 1)
    (hrayleigh : ∀ v : ConformalOpen (contMDiff_poincareBallFactor (n := n)) → ℝ,
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n))))) →
      (∫ x in (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n)))), v x * u0 x
        ∂riemannianVolume 𝓘(ℝ, Eucl n)
          (ConformalOpen (contMDiff_poincareBallFactor (n := n))) = 0) →
      lam 1 * ∫ x in (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n)))), v x ^ 2
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_poincareBallFactor (n := n))) ≤
        ∫ x in (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n)))),
          v x * (-laplaceBeltrami 𝓘(ℝ, Eucl n) v x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_poincareBallFactor (n := n)))) :
    lam 1 - lam 0 ≤ (4 / (n : ℝ)) * (lam 0 - ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 4) / 4) := by
  have : T2Space (ConformalOpen (contMDiff_poincareBallFactor (n := n))) :=
    (WithMetric.homeomorph _).symm.t2Space
  let dV := riemannianVolume 𝓘(ℝ, Eucl n)
    (ConformalOpen (contMDiff_poincareBallFactor (n := n)))
  let sΩ : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n))) :=
    (Ω : Set (ConformalOpen (contMDiff_poincareBallFactor (n := n))))
  have hsΩ : MeasurableSet sΩ := Ω.isOpen.measurableSet
  have hc15 := corollary_1_5 hn Ω hΩ_compact hdiv (k := 1) lam
    (fun i ↦ by fin_cases i; exact hlam_lt.le) (fun _ ↦ u0) (fun _ ↦ hu0_smooth)
    (fun _ ↦ hu0_bdry) (fun i x hx ↦ by fin_cases i; exact hu0_eig x hx)
    (fun i j ↦ by fin_cases i; fin_cases j; simpa using hu0_norm)
    (fun v hv hv0 hortho ↦ hrayleigh v hv hv0 (hortho 0))
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Fin.castSucc_zero,
    Finset.sum_singleton] at hc15
  change (lam 1 - lam 0) ^ 2 * ((n : ℝ) * _) ≤ (lam 1 - lam 0) * _ at hc15
  set W := ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 : ℝ) * (u0 x) ^ 2 ∂dV
  set W2 := ∫ x in sΩ,
    (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 : ℝ) * ‖x.ofWithMetric.1‖ ^ 2 * (u0 x) ^ 2 ∂dV
  have hbase :
      Continuous (fun x : ConformalOpen (contMDiff_poincareBallFactor (n := n)) ↦
        1 - ‖x.ofWithMetric.1‖ ^ 2) :=
    continuous_const.sub
      ((continuous_subtype_val.comp WithMetric.continuous_ofWithMetric).norm.pow 2)
  have hnorm2 :
      Continuous (fun x : ConformalOpen (contMDiff_poincareBallFactor (n := n)) ↦
        ‖x.ofWithMetric.1‖ ^ 2) :=
    (continuous_subtype_val.comp WithMetric.continuous_ofWithMetric).norm.pow 2
  have hW2_le_W : W2 ≤ W := by
    have hc1 : Continuous (fun x : ConformalOpen (contMDiff_poincareBallFactor (n := n)) ↦
        (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 : ℝ) *
          ‖x.ofWithMetric.1‖ ^ 2 * (u0 x) ^ 2) :=
      ((hbase.rpow_const fun x ↦
        Or.inl (one_sub_norm_sq_pos x.ofWithMetric).ne').mul hnorm2).mul
        (hu0_smooth.continuous.pow 2)
    have hc2 : Continuous (fun x : ConformalOpen (contMDiff_poincareBallFactor (n := n)) ↦
        (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 : ℝ) * (u0 x) ^ 2) :=
      (hbase.rpow_const fun x ↦
        Or.inl (one_sub_norm_sq_pos x.ofWithMetric).ne').mul (hu0_smooth.continuous.pow 2)
    refine setIntegral_mono_on
      ((hc1.continuousOn.integrableOn_compact hΩ_compact).mono_set subset_closure)
      ((hc2.continuousOn.integrableOn_compact hΩ_compact).mono_set subset_closure)
      hsΩ fun x _ ↦ ?_
    have hlt1 : ‖x.ofWithMetric.1‖ < 1 := x.ofWithMetric.2
    have hnonneg : 0 ≤ ‖x.ofWithMetric.1‖ := norm_nonneg _
    have hsq1 : ‖x.ofWithMetric.1‖ ^ 2 ≤ 1 := by nlinarith
    have hwt : 0 ≤ (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 : ℝ) :=
      Real.rpow_nonneg (one_sub_norm_sq_pos x.ofWithMetric).le _
    have hu_sq : 0 ≤ (u0 x) ^ 2 := sq_nonneg _
    calc (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 : ℝ) * ‖x.ofWithMetric.1‖ ^ 2 * (u0 x) ^ 2
        = ((1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 : ℝ) * (u0 x) ^ 2) * ‖x.ofWithMetric.1‖ ^ 2 := by
          ring
      _ ≤ ((1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 : ℝ) * (u0 x) ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hsq1 (mul_nonneg hwt hu_sq)
      _ = (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 : ℝ) * (u0 x) ^ 2 := mul_one _
  have hW_pos : 0 < W :=
    pos_integral_weight_mul_sq Ω hΩ_compact
      (fun x ↦ (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 : ℝ))
      (hbase.rpow_const fun x ↦ Or.inl (one_sub_norm_sq_pos x.ofWithMetric).ne')
      (fun x ↦ Real.rpow_pos_of_pos (one_sub_norm_sq_pos x.ofWithMetric) _)
      u0 hu0_smooth hu0_norm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hgap_pos : 0 < lam 1 - lam 0 := sub_pos.mpr hlam_lt
  have hcoeff_pos : 0 ≤ 2 * (n : ℝ) + 4 := by positivity
  have hstep1 :
      (lam 1 - lam 0) * (4 * lam 0 * W - (n : ℝ) ^ 2 * W + (2 * (n : ℝ) + 4) * W2) ≤
        (lam 1 - lam 0) * (4 * lam 0 * W - (n : ℝ) ^ 2 * W + (2 * (n : ℝ) + 4) * W) := by
    refine mul_le_mul_of_nonneg_left ?_ hgap_pos.le
    linarith [mul_le_mul_of_nonneg_left hW2_le_W hcoeff_pos]
  have hfactor :
      (lam 1 - lam 0) * W * ((lam 1 - lam 0) * (n : ℝ)) ≤
        (lam 1 - lam 0) * W * (4 * (lam 0 - ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 4) / 4)) := by
    calc
      (lam 1 - lam 0) * W * ((lam 1 - lam 0) * (n : ℝ)) =
          (lam 1 - lam 0) ^ 2 * ((n : ℝ) * W) := by ring
      _ ≤ (lam 1 - lam 0) * (4 * lam 0 * W - (n : ℝ) ^ 2 * W + (2 * (n : ℝ) + 4) * W2) := hc15
      _ ≤ (lam 1 - lam 0) * (4 * lam 0 * W - (n : ℝ) ^ 2 * W + (2 * (n : ℝ) + 4) * W) := hstep1
      _ = (lam 1 - lam 0) * W * (4 * (lam 0 - ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 4) / 4)) := by ring
  have hcancel :
      (lam 1 - lam 0) * (n : ℝ) ≤ 4 * (lam 0 - ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 4) / 4) :=
    le_of_mul_le_mul_left hfactor (mul_pos hgap_pos hW_pos)
  rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
  linarith

/-- Sharp algebraic sign condition for Section 6 on `(𝔹ⁿ, 4 (1 - ‖x‖^2)^(-t) g)`:
`-(n^2 - 4n - 4)/4 * t^2 + t*(n - 2)*n/2 ≥ 0` under the repaired threshold
`2n(n - 2)/(n^2 - 4n - 4)`. -/
lemma radial_coeff_nonneg {n : ℕ} {t : ℝ}
    (hregime :
      (5 ≤ n ∧ 0 ≤ t ∧
        t ≤ 2 * (n : ℝ) * ((n : ℝ) - 2) / ((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4)) ∨
      (2 ≤ n ∧ n ≤ 4 ∧
        t ≤ 2 * (n : ℝ) * ((n : ℝ) - 2) / ((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4))) :
    0 ≤ -((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4) / 4 * t ^ 2 + t * ((n : ℝ) - 2) * (n : ℝ) / 2 := by
  have hfactor :
      -((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4) / 4 * t ^ 2 + t * ((n : ℝ) - 2) * (n : ℝ) / 2 =
        (t / 4) * (2 * (n : ℝ) * ((n : ℝ) - 2) - ((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4) * t) := by
    ring
  rw [hfactor]
  rcases hregime with ⟨hn5, ht0, ht_le⟩ | ⟨hn2, hn4, ht_le⟩
  · have hn_ge : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
    have hD_pos : 0 < (n : ℝ) ^ 2 - 4 * (n : ℝ) - 4 := by nlinarith
    have hmul := (le_div_iff₀ hD_pos).mp ht_le
    rw [mul_comm] at hmul
    exact mul_nonneg (by linarith) (sub_nonneg.mpr hmul)
  · have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hn_le : (n : ℝ) ≤ 4 := by exact_mod_cast hn4
    have hD_neg : (n : ℝ) ^ 2 - 4 * (n : ℝ) - 4 < 0 := by nlinarith
    have hnum_nonneg : 0 ≤ 2 * (n : ℝ) * ((n : ℝ) - 2) := by nlinarith
    have ht_nonpos : t ≤ 0 := le_trans ht_le (div_nonpos_of_nonneg_of_nonpos hnum_nonneg hD_neg.le)
    have h1 := (le_div_iff_of_neg hD_neg).mp ht_le
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-- **Repaired Proposition 6.2** (`arXiv:2412.15643`, Proposition 6.2):
on `(𝔹ⁿ, 4 (1 - ‖x‖^2)^(-t) g)` (`n ≥ 2`), under the sharp threshold
`0 ≤ t ≤ 2n(n - 2)/(n^2 - 4n - 4)` (`n ≥ 5`) or `t ≤ 2n(n - 2)/(n^2 - 4n - 4)` (`2 ≤ n ≤ 4`),
the first two Dirichlet eigenvalues `0 < λ₀ < λ₁` satisfy the exact weighted bound
```
  (λ₁ - λ₀) * (n * ∫_Ω (1 - ‖x‖^2)^t u_0^2)
    ≤ 4 * λ₀ * ∫_Ω (1 - ‖x‖^2)^t u_0^2
      + (-(n^2 - 4n - 4)/4 * t^2 - n * t) * ∫_Ω (1 - ‖x‖^2)^(2*t - 2) u_0^2.
``` -/
theorem proposition_6_2_repaired {n : ℕ} (hn : 2 ≤ n) (t : ℝ)
    (hregime :
      (5 ≤ n ∧ 0 ≤ t ∧
        t ≤ 2 * (n : ℝ) * ((n : ℝ) - 2) / ((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4)) ∨
      (2 ≤ n ∧ n ≤ 4 ∧
        t ≤ 2 * (n : ℝ) * ((n : ℝ) - 2) / ((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4)))
    (Ω : Opens (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)))
    (hΩ_compact : IsCompact
      (closure (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)))))
    (hdiv : ∀ (v : ConformalOpen (contMDiff_radialPowerFactor (n := n) t) → ℝ)
        (X : (x : ConformalOpen (contMDiff_radialPowerFactor (n := n) t)) →
          TangentSpace 𝓘(ℝ, Eucl n) x),
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 1 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)))) →
      ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent 1
        (fun x ↦ (⟨x, X x⟩ :
          TangentBundle 𝓘(ℝ, Eucl n) (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)))) →
      ∫ x in (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))),
          v x * divergence 𝓘(ℝ, Eucl n) X x
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)) =
        -∫ x in (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))),
          mvfderiv 𝓘(ℝ, Eucl n) v x (X x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)))
    (lam : Fin 2 → ℝ) (hlam_lt : lam 0 < lam 1)
    (u0 : ConformalOpen (contMDiff_radialPowerFactor (n := n) t) → ℝ)
    (hu0_smooth : ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 u0)
    (hu0_bdry :
      Set.EqOn u0 0
        (frontier (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)))))
    (hu0_eig : ∀ x ∈ (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))),
      laplaceBeltrami 𝓘(ℝ, Eucl n) u0 x = -lam 0 * u0 x)
    (hu0_norm :
      ∫ x in (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))), u0 x * u0 x
        ∂riemannianVolume 𝓘(ℝ, Eucl n)
          (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)) = 1)
    (hrayleigh : ∀ v : ConformalOpen (contMDiff_radialPowerFactor (n := n) t) → ℝ,
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) 2 v →
      Set.EqOn v 0 (frontier (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)))) →
      (∫ x in (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))), v x * u0 x
        ∂riemannianVolume 𝓘(ℝ, Eucl n)
          (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)) = 0) →
      lam 1 *
          ∫ x in (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))), v x ^ 2
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)) ≤
        ∫ x in (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))),
          v x * (-laplaceBeltrami 𝓘(ℝ, Eucl n) v x)
          ∂riemannianVolume 𝓘(ℝ, Eucl n)
            (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))) :
    (lam 1 - lam 0) *
        ((n : ℝ) *
          ∫ x in (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))),
            (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ t * (u0 x) ^ 2
            ∂riemannianVolume 𝓘(ℝ, Eucl n)
              (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))) ≤
      4 * lam 0 *
          ∫ x in (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))),
            (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ t * (u0 x) ^ 2
            ∂riemannianVolume 𝓘(ℝ, Eucl n)
              (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)) +
        (-((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4) / 4 * t ^ 2 - (n : ℝ) * t) *
          ∫ x in (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))),
            (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) * (u0 x) ^ 2
            ∂riemannianVolume 𝓘(ℝ, Eucl n)
              (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)) := by
  have : T2Space (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)) :=
    (WithMetric.homeomorph (conformalMetricOpen _)).symm.t2Space
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hrad := radial_power_inequality hn1 t Ω hΩ_compact hdiv (k := 1) lam
    (fun i ↦ by fin_cases i; exact hlam_lt.le) (fun _ ↦ u0) (fun _ ↦ hu0_smooth)
    (fun _ ↦ hu0_bdry) (fun i x hx ↦ by fin_cases i; exact hu0_eig x hx)
    (fun i j ↦ by fin_cases i; fin_cases j; simpa using hu0_norm)
    (fun v hv hv0 hortho ↦ hrayleigh v hv hv0 (hortho 0))
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Fin.castSucc_zero,
    Finset.sum_singleton] at hrad
  let dV := riemannianVolume 𝓘(ℝ, Eucl n)
    (ConformalOpen (contMDiff_radialPowerFactor (n := n) t))
  let sΩ : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)) :=
    (Ω : Set (ConformalOpen (contMDiff_radialPowerFactor (n := n) t)))
  have hsΩ : MeasurableSet sΩ := Ω.isOpen.measurableSet
  have hball_le :
      ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) *
          ‖x.ofWithMetric.1‖ ^ 2 * (u0 x) ^ 2 ∂dV ≤
        ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) * (u0 x) ^ 2 ∂dV := by
    have hbase : Continuous (fun x : ConformalOpen (contMDiff_radialPowerFactor (n := n) t) ↦
        1 - ‖x.ofWithMetric.1‖ ^ 2) :=
      continuous_const.sub ((continuous_subtype_val.comp
        WithMetric.continuous_ofWithMetric).norm.pow 2)
    have hnorm2 : Continuous (fun x : ConformalOpen (contMDiff_radialPowerFactor (n := n) t) ↦
        ‖x.ofWithMetric.1‖ ^ 2) :=
      (continuous_subtype_val.comp WithMetric.continuous_ofWithMetric).norm.pow 2
    have hc1 : Continuous (fun x : ConformalOpen (contMDiff_radialPowerFactor (n := n) t) ↦
        (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) *
          ‖x.ofWithMetric.1‖ ^ 2 * (u0 x) ^ 2) :=
      ((hbase.rpow_const fun x ↦
        Or.inl (one_sub_norm_sq_pos x.ofWithMetric).ne').mul hnorm2).mul
        (hu0_smooth.continuous.pow 2)
    have hc2 : Continuous (fun x : ConformalOpen (contMDiff_radialPowerFactor (n := n) t) ↦
        (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) * (u0 x) ^ 2) :=
      (hbase.rpow_const fun x ↦
        Or.inl (one_sub_norm_sq_pos x.ofWithMetric).ne').mul (hu0_smooth.continuous.pow 2)
    refine setIntegral_mono_on
      ((hc1.continuousOn.integrableOn_compact (μ := dV) hΩ_compact).mono_set subset_closure)
      ((hc2.continuousOn.integrableOn_compact (μ := dV) hΩ_compact).mono_set subset_closure)
      hsΩ fun x _ ↦ ?_
    have hlt1 : ‖x.ofWithMetric.1‖ < 1 := x.ofWithMetric.2
    have hnonneg : 0 ≤ ‖x.ofWithMetric.1‖ := norm_nonneg _
    have hsq1 : ‖x.ofWithMetric.1‖ ^ 2 ≤ 1 := by nlinarith
    have hwt : 0 ≤ (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) :=
      Real.rpow_nonneg (one_sub_norm_sq_pos x.ofWithMetric).le _
    have hu_sq : 0 ≤ (u0 x) ^ 2 := sq_nonneg _
    calc (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) * ‖x.ofWithMetric.1‖ ^ 2 * (u0 x) ^ 2
        = ((1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) * (u0 x) ^ 2) *
            ‖x.ofWithMetric.1‖ ^ 2 := by ring
      _ ≤ ((1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) * (u0 x) ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hsq1 (mul_nonneg hwt hu_sq)
      _ = (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) * (u0 x) ^ 2 := mul_one _
  have hmul := mul_le_mul_of_nonneg_left hball_le (radial_coeff_nonneg hregime)
  have hgap_pos : 0 < lam 1 - lam 0 := sub_pos.mpr hlam_lt
  have hstep :
      (lam 1 - lam 0) *
          ((lam 1 - lam 0) * ((n : ℝ) *
            ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ t * (u0 x) ^ 2 ∂dV)) ≤
        (lam 1 - lam 0) *
          (4 * lam 0 *
              ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ t * (u0 x) ^ 2 ∂dV +
            (-((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4) / 4 * t ^ 2 - (n : ℝ) * t) *
              ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ (2 * t - 2) * (u0 x) ^ 2 ∂dV) := by
    calc (lam 1 - lam 0) *
          ((lam 1 - lam 0) * ((n : ℝ) *
            ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ t * (u0 x) ^ 2 ∂dV))
        = (lam 1 - lam 0) ^ 2 * ((n : ℝ) *
            ∫ x in sΩ, (1 - ‖x.ofWithMetric.1‖ ^ 2) ^ t * (u0 x) ^ 2 ∂dV) := by ring
      _ ≤ _ := hrad
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hgap_pos.le
  exact le_of_mul_le_mul_left hstep hgap_pos

end RadialTheorems

/-! ### Section 6 Errata Counterexamples and Joint Non-Vacuity Witness -/

section ErrataAndNonVacuity

/-- **Erratum 1 counterexample (`arXiv:2412.15643v1`, Section 6, Equation `(6.2)`, line 566)**:
at `t = 0` and `y ∈ 𝔹²` with `‖y‖ = 1/2`, `e^(-4 f(y)) / (1 - ‖y‖^2)^2 = 1 / 9 ≠ 1 / 16 =
(1 - ‖y‖^2)^t / 16`, showing that the weight exponent in Equation `(6.2)` must be `2t - 2`
rather than `t`. -/
theorem erratum_radial_weight_discrepancy :
    ∃ y : unitBall 2,
      Real.exp (-4 * radialPowerFactor 0 y) / (1 - ‖y.1‖ ^ 2) ^ 2 ≠
        (1 - ‖y.1‖ ^ 2) ^ (0 : ℝ) / 16 := by
  let v : Eucl 2 := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have hv_sq : ‖v‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]
    simp [v]
    ring
  have hv_norm : ‖v‖ = 1 / 2 := by
    nlinarith [norm_nonneg v]
  refine ⟨⟨v, by change ‖v‖ < 1; linarith⟩, ?_⟩
  rw [exp_neg_four_mul_radialPowerFactor]
  simp only [hv_norm, mul_zero, Real.rpow_zero]
  norm_num

/-- **Erratum 2 counterexample (`arXiv:2412.15643`, Section 6, line 570 & Proposition 6.2(ii))**:
at `n = 3` and `t = -1/2`, the paper's threshold inequality `t ≤ 2(n - 2)/(n^2 - 4n - 4) = -2/7`
holds, yet the actual `|x|^2`-coefficient `-(n^2 - 4n - 4)/4 * t^2 + t*(n - 2)*n/2 = -5/16 < 0`,
refuting the paper's claim that this coefficient is `≥ 0` whenever `t ≤ 2(n - 2)/(n^2 - 4n - 4)`. -/
theorem erratum_radial_coeff_sign_counterexample :
    let n : ℕ := 3
    let t : ℝ := -1 / 2
    t ≤ 2 * ((n : ℝ) - 2) / ((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4) ∧
      -((n : ℝ) ^ 2 - 4 * (n : ℝ) - 4) / 4 * t ^ 2 + t * ((n : ℝ) - 2) * (n : ℝ) / 2 < 0 := by
  norm_num

/-- Concrete 2D open square `Ω = (0, π) × (1, 1 + π)` inside the flat upper half-space
`(ℝ₊², x_2^0 g)` (`t = 0`), witnessing joint non-vacuity of the domain, Dirichlet boundary
conditions, and PDE eigenvalue equation `Δ̃ u₀ = -2 u₀` (`λ₀ = 2 < λ₁ = 5`). -/
theorem joint_nonvacuity_square_2d :
    let hf := contMDiff_upperHalfSpaceFactor (n := 2) (by norm_num) 0
    ∃ (Ω : Opens (ConformalOpen hf)) (u0 : ConformalOpen hf → ℝ) (lam : Fin 2 → ℝ),
      IsCompact (closure (Ω : Set (ConformalOpen hf))) ∧
      ContMDiff 𝓘(ℝ, Eucl 2) 𝓘(ℝ) 2 u0 ∧
      Set.EqOn u0 0 (frontier (Ω : Set (ConformalOpen hf))) ∧
      (∀ x ∈ (Ω : Set (ConformalOpen hf)),
        laplaceBeltrami 𝓘(ℝ, Eucl 2) u0 x = -lam 0 * u0 x) ∧
      lam 0 < lam 1 ∧
      lam 1 - lam 0 ≤ (4 / (2 : ℝ)) * lam 0 := by
  let hf := contMDiff_upperHalfSpaceFactor (n := 2) (by norm_num) 0
  let sAmb : Set (Eucl 2) :=
    {z : Eucl 2 | 0 < z 0 ∧ z 0 < Real.pi ∧ 1 < z 1 ∧ z 1 < 1 + Real.pi}
  have hsAmb_open : IsOpen sAmb := by
    have h0 : IsOpen {z : Eucl 2 | 0 < z 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
    have h1 : IsOpen {z : Eucl 2 | z 0 < Real.pi} :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous continuous_const
    have h2 : IsOpen {z : Eucl 2 | 1 < z 1} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
    have h3 : IsOpen {z : Eucl 2 | z 1 < 1 + Real.pi} :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous continuous_const
    exact h0.inter (h1.inter (h2.inter h3))
  let Ω : Opens (ConformalOpen hf) :=
    { carrier := {x : ConformalOpen hf | x.ofWithMetric.1 ∈ sAmb}
      is_open' := hsAmb_open.preimage
        (continuous_subtype_val.comp WithMetric.continuous_ofWithMetric) }
  let u0 : ConformalOpen hf → ℝ :=
    fun x ↦ (2 / Real.pi) * Real.sin (x.ofWithMetric.1 0) * Real.sin (x.ofWithMetric.1 1 - 1)
  let lam : Fin 2 → ℝ := ![2, 5]
  refine ⟨Ω, u0, lam, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hbox : IsCompact
        ({x : ConformalOpen hf |
          x.ofWithMetric.1 0 ∈ Icc 0 Real.pi ∧ x.ofWithMetric.1 1 ∈ Icc 1 (1 + Real.pi)}) := by
      let e : ConformalOpen hf ≃ₜ upperHalfSpace (n := 2) (by norm_num) :=
        WithMetric.homeomorph (conformalMetricOpen hf)
      have hbox_U : IsCompact
          ({y : upperHalfSpace (n := 2) (by norm_num) |
            y.1 0 ∈ Icc 0 Real.pi ∧ y.1 1 ∈ Icc 1 (1 + Real.pi)}) := by
        let K : Set (Eucl 2) :=
          WithLp.equiv 2 (Fin 2 → ℝ) ⁻¹'
            (Set.pi univ fun i : Fin 2 ↦ if i = 0 then Icc (0 : ℝ) Real.pi else Icc 1 (1 + Real.pi))
        have hK_comp : IsCompact K := by
          let f := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toHomeomorph
          exact f.isCompact_preimage.mpr
            (isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc)
        have hK_eq : Subtype.val '' ({y : upperHalfSpace (n := 2) (by norm_num) |
            y.1 0 ∈ Icc 0 Real.pi ∧ y.1 1 ∈ Icc 1 (1 + Real.pi)}) = K := by
          ext z
          constructor
          · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩ i _
            fin_cases i
            · simpa using hy0
            · simpa using hy1
          · intro hz
            have hz0 : z 0 ∈ Icc 0 Real.pi := by simpa using hz 0 trivial
            have hz1 : z 1 ∈ Icc 1 (1 + Real.pi) := by simpa using hz 1 trivial
            have hz1_pos : (0 : ℝ) < z 1 := by linarith [hz1.1]
            exact ⟨⟨z, hz1_pos⟩, ⟨hz0, hz1⟩, rfl⟩
        exact (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr (hK_eq ▸ hK_comp)
      have heq_set :
          (e ⁻¹' {y : upperHalfSpace (n := 2) (by norm_num) |
            y.1 0 ∈ Icc 0 Real.pi ∧ y.1 1 ∈ Icc 1 (1 + Real.pi)}) =
          {x : ConformalOpen hf |
            x.ofWithMetric.1 0 ∈ Icc 0 Real.pi ∧ x.ofWithMetric.1 1 ∈ Icc 1 (1 + Real.pi)} := by
        ext x
        simp [e, WithMetric.coe_homeomorph]
      exact heq_set ▸ e.isCompact_preimage.mpr hbox_U
    have hclosed : IsClosed
        ({x : ConformalOpen hf |
          x.ofWithMetric.1 0 ∈ Icc 0 Real.pi ∧ x.ofWithMetric.1 1 ∈ Icc 1 (1 + Real.pi)}) :=
      (isClosed_Icc.preimage
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.comp
          (continuous_subtype_val.comp WithMetric.continuous_ofWithMetric))).inter
        (isClosed_Icc.preimage
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.comp
            (continuous_subtype_val.comp WithMetric.continuous_ofWithMetric)))
    have hsub : closure (Ω : Set (ConformalOpen hf)) ⊆
        {x : ConformalOpen hf |
          x.ofWithMetric.1 0 ∈ Icc 0 Real.pi ∧ x.ofWithMetric.1 1 ∈ Icc 1 (1 + Real.pi)} :=
      hclosed.closure_subset_iff.mpr fun (x : ConformalOpen hf) (hx : x.ofWithMetric.1 ∈ sAmb) ↦
        ⟨⟨hx.1.le, hx.2.1.le⟩, ⟨hx.2.2.1.le, hx.2.2.2.le⟩⟩
    exact hbox.of_isClosed_subset isClosed_closure hsub
  · have hp0 : ContDiff ℝ ∞ (fun z : Eucl 2 ↦ z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
    have hp1 : ContDiff ℝ ∞ (fun z : Eucl 2 ↦ z 1 - 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.sub contDiff_const
    have hamb : ContDiff ℝ ∞
        (fun z : Eucl 2 ↦ (2 / Real.pi) * Real.sin (z 0) * Real.sin (z 1 - 1)) :=
      ((contDiff_const.mul (Real.contDiff_sin.comp hp0)).mul (Real.contDiff_sin.comp hp1))
    exact ((hamb.of_le (by simp)).contMDiff.comp
      (contMDiff_subtype_val.comp WithMetric.contMDiff_ofWithMetric))
  · intro x hx
    have hcl : x ∈ closure (Ω : Set (ConformalOpen hf)) := hx.1
    have hnot : x ∉ (Ω : Set (ConformalOpen hf)) := by
      simpa [Ω.isOpen.interior_eq] using hx.2
    have hclosed : IsClosed
        ({z : ConformalOpen hf |
          z.ofWithMetric.1 0 ∈ Icc 0 Real.pi ∧ z.ofWithMetric.1 1 ∈ Icc 1 (1 + Real.pi)}) :=
      (isClosed_Icc.preimage
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.comp
          (continuous_subtype_val.comp WithMetric.continuous_ofWithMetric))).inter
        (isClosed_Icc.preimage
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.comp
            (continuous_subtype_val.comp WithMetric.continuous_ofWithMetric)))
    have hbox_mem := hclosed.closure_subset_iff.mpr
      (fun (z : ConformalOpen hf) hz ↦ by
        change z.ofWithMetric.1 ∈ sAmb at hz
        exact ⟨⟨hz.1.le, hz.2.1.le⟩, ⟨hz.2.2.1.le, hz.2.2.2.le⟩⟩) hcl
    rcases hbox_mem with ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    dsimp only [u0]
    by_cases heq0 : x.ofWithMetric.1 0 = 0
    · simp [heq0]
    · by_cases heq0' : x.ofWithMetric.1 0 = Real.pi
      · simp [heq0']
      · by_cases heq1 : x.ofWithMetric.1 1 = 1
        · simp [heq1]
        · by_cases heq1' : x.ofWithMetric.1 1 = 1 + Real.pi
          · have hsub : x.ofWithMetric.1 1 - 1 = Real.pi := by linarith
            simp [hsub]
          · exact absurd ⟨lt_of_le_of_ne h0l (Ne.symm heq0), lt_of_le_of_ne h0u heq0',
              lt_of_le_of_ne h1l (Ne.symm heq1), lt_of_le_of_ne h1u heq1'⟩ hnot
  · intro x _
    let uAmb : Eucl 2 → ℝ := fun z ↦ (2 / Real.pi) * Real.sin (z 0) * Real.sin (z 1 - 1)
    have hp0 : ContDiff ℝ ∞ (fun z : Eucl 2 ↦ z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
    have hp1 : ContDiff ℝ ∞ (fun z : Eucl 2 ↦ z 1 - 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.sub contDiff_const
    have huAmb_c2 : ContDiff ℝ 2 uAmb :=
      (((contDiff_const.mul (Real.contDiff_sin.comp hp0)).mul
        (Real.contDiff_sin.comp hp1))).of_le (by simp)
    have hiso :
        (let _ : RiemannianBundle (fun z : upperHalfSpace (n := 2) (by norm_num) ↦
            TangentSpace 𝓘(ℝ, Eucl 2) z) :=
          ⟨(conformalMetricOpen hf).toRiemannianMetric⟩;
        TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, Eucl 2) 𝓘(ℝ, Eucl 2)
          (TauCeti.WithMetric.ofWithMetric :
            ConformalOpen hf → upperHalfSpace (n := 2) (by norm_num))) := by
      let _ : RiemannianBundle (fun z : upperHalfSpace (n := 2) (by norm_num) ↦
          TangentSpace 𝓘(ℝ, Eucl 2) z) :=
        ⟨(conformalMetricOpen hf).toRiemannianMetric⟩
      refine ⟨TauCeti.WithMetric.contMDiff_ofWithMetric, fun z ↦ ?_, fun z v w ↦ ?_⟩
      · rw [TauCeti.WithMetric.mfderiv_ofWithMetric]
        exact ⟨ContinuousLinearEquiv.refl ℝ (TangentSpace 𝓘(ℝ, Eucl 2) z), rfl⟩
      · simp only [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
        rfl
    have hlap_eq :
        laplaceBeltrami 𝓘(ℝ, Eucl 2) u0 x =
          (let _ : RiemannianBundle (fun z : upperHalfSpace (n := 2) (by norm_num) ↦
              TangentSpace 𝓘(ℝ, Eucl 2) z) :=
            ⟨(conformalMetricOpen hf).toRiemannianMetric⟩;
          laplaceBeltrami 𝓘(ℝ, Eucl 2) (uAmb ∘ Subtype.val) x.ofWithMetric) := by
      let _ : RiemannianBundle (fun z : upperHalfSpace (n := 2) (by norm_num) ↦
          TangentSpace 𝓘(ℝ, Eucl 2) z) :=
        ⟨(conformalMetricOpen hf).toRiemannianMetric⟩
      have hu0_eq : u0 = (uAmb ∘ Subtype.val) ∘ TauCeti.WithMetric.ofWithMetric := rfl
      rw [hu0_eq]
      exact hiso.laplaceBeltrami_comp (x := x)
        ((huAmb_c2.contMDiff.comp contMDiff_subtype_val).contMDiffAt)
    rw [hlap_eq, laplaceBeltrami_conformal hf
      ((huAmb_c2.contMDiff.comp contMDiff_subtype_val).contMDiffAt)]
    have hf0 : upperHalfSpaceFactor (n := 2) (by norm_num) 0 x.ofWithMetric = 0 := by
      simp [upperHalfSpaceFactor_apply]
    have hgrad0 :
        (let _ : RiemannianBundle (fun z : upperHalfSpace (n := 2) (by norm_num) ↦
            TangentSpace 𝓘(ℝ, Eucl 2) z) :=
          ⟨(flatMetricOpen (upperHalfSpace (n := 2) (by norm_num))).toRiemannianMetric⟩;
        mgradient 𝓘(ℝ, Eucl 2) (upperHalfSpaceFactor (n := 2) _ 0) x.ofWithMetric) = 0 := by
      let _ : RiemannianBundle (fun z : upperHalfSpace (n := 2) (by norm_num) ↦
          TangentSpace 𝓘(ℝ, Eucl 2) z) :=
        ⟨(flatMetricOpen (upperHalfSpace (n := 2) (by norm_num))).toRiemannianMetric⟩
      apply ext_inner_right ℝ
      intro v
      rw [inner_mgradient, inner_zero_left]
      have hcongr :
          mvfderiv 𝓘(ℝ, Eucl 2) (upperHalfSpaceFactor (n := 2) (by norm_num) 0)
            x.ofWithMetric =
          mvfderiv 𝓘(ℝ, Eucl 2)
            (fun _ : upperHalfSpace (n := 2) (by norm_num) ↦ (0 : ℝ)) x.ofWithMetric := by
        congr 1
        ext z
        simp [upperHalfSpaceFactor_apply]
      rw [DFunLike.congr_fun hcongr v]
      simp [mvfderiv_const]
    dsimp only at hgrad0
    dsimp only
    rw [hf0, hgrad0]
    simp only [mul_zero, Real.exp_zero, one_mul]
    rw [laplaceBeltrami_flat_comp_val _ huAmb_c2 x.ofWithMetric]
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin 2) ℝ)]
    have hp0_fd : ∀ z : Eucl 2, HasFDerivAt (fun w : Eucl 2 ↦ w 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap z := fun _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap.hasFDerivAt
    have hp1_fd : ∀ z : Eucl 2, HasFDerivAt (fun w : Eucl 2 ↦ w 1 - 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap z := fun z ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap.hasFDerivAt.sub_const 1
    have hf1 : fderiv ℝ uAmb = fun z : Eucl 2 ↦
        ((2 / Real.pi) * Real.cos (z 0) * Real.sin (z 1 - 1)) •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap +
        ((2 / Real.pi) * Real.sin (z 0) * Real.cos (z 1 - 1)) •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap := by
      ext z
      have hsin0 := (Real.hasDerivAt_sin (z 0)).comp_hasFDerivAt z (hp0_fd z)
      have hsin1 := (Real.hasDerivAt_sin (z 1 - 1)).comp_hasFDerivAt z (hp1_fd z)
      have htot : HasFDerivAt uAmb
          (((2 / Real.pi) * Real.cos (z 0) * Real.sin (z 1 - 1)) •
              (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap +
            ((2 / Real.pi) * Real.sin (z 0) * Real.cos (z 1 - 1)) •
              (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap) z := by
        refine ((hsin0.const_mul (2 / Real.pi)).mul hsin1).congr_fderiv ?_
        ext v
        simp only [add_apply, smul_apply, Function.comp_apply, smul_eq_mul]
        ring
      rw [htot.fderiv]
    let d0 :=
      (-(2 / Real.pi) * Real.sin (x.ofWithMetric.1 0) * Real.sin (x.ofWithMetric.1 1 - 1)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap +
      ((2 / Real.pi) * Real.cos (x.ofWithMetric.1 0) * Real.cos (x.ofWithMetric.1 1 - 1)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap
    let d1 :=
      ((2 / Real.pi) * Real.cos (x.ofWithMetric.1 0) * Real.cos (x.ofWithMetric.1 1 - 1)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap +
      (-(2 / Real.pi) * Real.sin (x.ofWithMetric.1 0) * Real.sin (x.ofWithMetric.1 1 - 1)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap
    have hc0_fd : HasFDerivAt
        (fun z : Eucl 2 ↦ (2 / Real.pi) * Real.cos (z 0) * Real.sin (z 1 - 1))
        d0 x.ofWithMetric.1 := by
      have hcos0 := (Real.hasDerivAt_cos (x.ofWithMetric.1 0)).comp_hasFDerivAt
        x.ofWithMetric.1 (hp0_fd _)
      have hsin1 := (Real.hasDerivAt_sin (x.ofWithMetric.1 1 - 1)).comp_hasFDerivAt
        x.ofWithMetric.1 (hp1_fd _)
      refine ((hcos0.const_mul (2 / Real.pi)).mul hsin1).congr_fderiv ?_
      ext v
      simp only [d0, add_apply, smul_apply, Function.comp_apply, smul_eq_mul]
      ring
    have hc1_fd : HasFDerivAt
        (fun z : Eucl 2 ↦ (2 / Real.pi) * Real.sin (z 0) * Real.cos (z 1 - 1))
        d1 x.ofWithMetric.1 := by
      have hsin0 := (Real.hasDerivAt_sin (x.ofWithMetric.1 0)).comp_hasFDerivAt
        x.ofWithMetric.1 (hp0_fd _)
      have hcos1 := (Real.hasDerivAt_cos (x.ofWithMetric.1 1 - 1)).comp_hasFDerivAt
        x.ofWithMetric.1 (hp1_fd _)
      refine ((hsin0.const_mul (2 / Real.pi)).mul hcos1).congr_fderiv ?_
      ext v
      simp only [d1, add_apply, smul_apply, Function.comp_apply, smul_eq_mul]
      ring
    have hf2 : fderiv ℝ (fderiv ℝ uAmb) x.ofWithMetric.1 =
        (d0.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap) +
        (d1.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap) := by
      rw [hf1]
      exact ((hc0_fd.smul_const _).add (hc1_fd.smul_const _)).fderiv
    have hp00 : (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap
        (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
      change (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 1; simp
    have hp01 : (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap
        (EuclideanSpace.single 1 (1 : ℝ)) = 0 := by
      change (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 0; simp
    have hp10 : (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap
        (EuclideanSpace.single 0 (1 : ℝ)) = 0 := by
      change (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 0; simp
    have hp11 : (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap
        (EuclideanSpace.single 1 (1 : ℝ)) = 1 := by
      change (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 1; simp
    dsimp only
    rw [Fin.sum_univ_two]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hf2, add_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.basisFun_apply]
    dsimp only [d0, d1]
    simp only [add_apply, smul_apply, hp00, hp01, hp10, hp11, smul_eq_mul, lam,
      Matrix.cons_val_zero, u0]
    ring
  · simp [lam]
    norm_num
  · simp [lam]
    norm_num

end ErrataAndNonVacuity

end Papers.arxiv_2412_15643
