module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Anouar Bahrouni, Abdelhakim Sahbani, Ariel Salort,
"Maximum principles and moving planes method for the fractional p(x,·)-Laplacian",
arXiv:2404.01759 (v1), https://arxiv.org/abs/2404.01759.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2404.01759/README.md.
-/

public import Papers.arxiv_2404_01759.Defs
public import Papers.arxiv_2404_01759.OperatorRegularity

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Erratum Counterexamples for Unit-Ball Radial Symmetry (`Theorem 4.1`, `\label{th3}`)

This module provides compiling counterexamples on genuine carriers for Section 4, `Theorem 4.1`
(`\label{th3}`, `main.tex` lines 667–688) of Bahrouni–Sahbani–Salort,
*Maximum principles and moving planes method for the fractional `p(x, ·)`-Laplacian*
(`arXiv:2404.01759v1`), showing that without radial symmetry/monotonicity of the reaction exponent
`q(x)`, no positive solution in `B_1(0)` can be radially symmetric about the origin and Equation
`\eqref{eq2c}` (`main.tex` line 682) fails.

## Main declarations

* `Papers.«arxiv-2404.01759».fracVarPLaplacian_reflectZero_of_isRadiallySymmetricOrigin`,
* `Papers.«arxiv-2404.01759».not_radiallySymmetric_of_ball_eq_nonradial_pow`,
* `Papers.«arxiv-2404.01759».not_ball_pde_eq2c_of_nonradial_q`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_01759

open MeasureTheory Metric Set
open scoped InnerProductSpace

section BallCounterexamples

variable {N : ℕ}

private theorem norm_reflectDir_zero_eq {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1)
    (x : EuclideanSpace ℝ (Fin N)) : ‖reflectDir ν 0 x‖ = ‖x‖ := by
  have hsq := norm_sub_reflectDir_sq_sub hν 0 x 0
  have hiso : ‖x - reflectDir ν 0 0‖ = ‖reflectDir ν 0 x‖ := by
    simpa [dist_eq_norm, reflectDir_involutive hν 0 x, zero_sub, norm_neg] using
      (isometry_reflectDir hν 0).dist_eq (reflectDir ν 0 x) 0
  rw [hiso] at hsq
  simp only [sub_zero, inner_zero_left, sub_self, mul_zero] at hsq
  nlinarith [norm_nonneg (reflectDir ν 0 x), norm_nonneg x]

/-- Under `(P₂)`, the fractional `p(x, ·)`-Laplacian of any radially symmetric function `u`
around the origin is invariant under hyperplane reflection `reflectDir ν 0` through the origin. -/
theorem fracVarPLaplacian_reflectZero_of_isRadiallySymmetricOrigin {s : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp2 : IsRadialExponentP2 Q p) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_sym : IsRadiallySymmetricOrigin u)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    fracVarPLaplacian s p u (reflectDir ν 0 x) = fracVarPLaplacian s p u x := by
  have htrunc : truncVarPLaplacian s p u (reflectDir ν 0 x) = truncVarPLaplacian s p u x := by
    funext ε
    let href : EuclideanSpace ℝ (Fin N) ≃ₜ EuclideanSpace ℝ (Fin N) :=
      { toFun := reflectDir ν 0
        invFun := reflectDir ν 0
        left_inv := reflectDir_involutive hν 0
        right_inv := reflectDir_involutive hν 0
        continuous_toFun := (isometry_reflectDir hν 0).continuous
        continuous_invFun := (isometry_reflectDir hν 0).continuous }
    have hmp := measurePreserving_reflectDir hν 0
    have hemb : MeasurableEmbedding (reflectDir ν 0) := href.measurableEmbedding
    have hpre : reflectDir ν 0 ⁻¹' (Metric.ball (reflectDir ν 0 x) ε)ᶜ = (Metric.ball x ε)ᶜ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm,
        norm_reflectDir_sub_reflectDir hν 0]
    have hint_eq : ∀ y, varPLaplacianIntegrand s p u (reflectDir ν 0 x) (reflectDir ν 0 y) =
        varPLaplacianIntegrand s p u x y := by
      intro y
      have hux : u (reflectDir ν 0 x) = u x := hu_sym _ _ (norm_reflectDir_zero_eq hν x)
      have huy : u (reflectDir ν 0 y) = u y := hu_sym _ _ (norm_reflectDir_zero_eq hν y)
      have hnorm_eq := norm_reflectDir_sub_reflectDir hν 0 x y
      have hp_eq : p (reflectDir ν 0 x, reflectDir ν 0 y) = p (x, y) :=
        hp2.eq_of_norm_sub_eq hnorm_eq
      simp only [varPLaplacianIntegrand_def, hux, huy, hp_eq, hnorm_eq]
    rw [truncVarPLaplacian_def, truncVarPLaplacian_def, ← hpre,
      ← hmp.setIntegral_preimage_emb hemb (varPLaplacianIntegrand s p u (reflectDir ν 0 x))
        (Metric.ball (reflectDir ν 0 x) ε)ᶜ]
    simp_rw [hint_eq]
  simp only [fracVarPLaplacian_def, htrunc]

/-- **Erratum counterexample for Section 4, Theorem 4.1 (`\label{th3}`)**:
for `N = 1`, `s = 1 / 4`, `m = 1 / 2`, constant `p ≡ 3` (which satisfies `(P₁)` and `(P₂)`), and
the continuous non-radial exponent `q(x) = 3 + x₀` satisfying `q ∈ C(B_1(0), (1, ∞))` and
`p⁺ - 1 ≤ q(x)` on `B_1(0)`, no function `u` with `0 < u(x) < m` in `B_1(0)` solving
`(-Δ)^s_{p(x,·)} u(x) = u(x)^{q(x)}` in `B_1(0)` can be radially symmetric about the origin. -/
theorem not_radiallySymmetric_of_ball_eq_nonradial_pow :
    let p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 3
    let q : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 3 + x 0
    IsVarExponentP1Literal (1 / 4) (1 / 2) p ∧
      IsRadialExponentP2 (fun _ ↦ 3) p ∧
      ContinuousOn q (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, 1 < q x) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, expUpperBound p - 1 ≤ q x) ∧
      ∀ (u : EuclideanSpace ℝ (Fin 1) → ℝ),
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, u x ∈ Set.Ioo 0 (1 / 2)) →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
          fracVarPLaplacian (1 / 4) p u x = u x ^ q x) →
        ¬ IsRadiallySymmetricOrigin u := by
  intro p q
  have hp_low : expLowerBound p = 3 := by
    rw [expLowerBound_def, Set.range_const, csInf_singleton]
  have hp_high : expUpperBound p = 3 := by
    rw [expUpperBound_def, Set.range_const, csSup_singleton]
  have hp1 : IsVarExponentP1Literal (1 / 4) (1 / 2) p := by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, continuous_const,
      fun _ ↦ by norm_num,
      ⟨(0, 0), ⟨Set.mem_range_self ((0, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
        fun _ ⟨_, hy⟩ ↦ hy.le⟩⟩,
      ⟨(0, 0), ⟨Set.mem_range_self ((0, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
        fun _ ⟨_, hy⟩ ↦ hy.ge⟩⟩, ?_, ?_⟩
    · rw [hp_low]
      have hlog_neg : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
        have hneg : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
        rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos _)] at hneg
        linarith
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 :=
        (Real.lt_log_iff_exp_lt zero_lt_two).mpr hexp_half
      have hlog_lt : Real.log (1 / 2 : ℝ) < -(1 / 2) := by
        rw [one_div, Real.log_inv]
        linarith
      have hpos : 0 < -Real.log (1 / 2 : ℝ) := neg_pos.mpr hlog_neg
      have h1 : 1 / (-Real.log (1 / 2 : ℝ)) < 2 := (div_lt_iff₀ hpos).mpr (by linarith)
      rw [div_neg] at h1
      rw [sub_eq_add_neg]
      linarith
    · rw [hp_high]; norm_num
  have hp2 : IsRadialExponentP2 (fun _ : ℝ ↦ (3 : ℝ)) p :=
    ⟨continuousOn_const, fun _ _ ↦ by norm_num, fun _ ↦ rfl, monotoneOn_const,
      Real.strictMonoOn_rpow_Ici_of_exponent_pos (by norm_num)⟩
  have hq_cont : ContinuousOn q (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
    have heq : q = fun x : EuclideanSpace ℝ (Fin 1) ↦
        3 + inner ℝ x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      ext x; simp [q, EuclideanSpace.inner_single_right]
    rw [heq]
    exact (continuous_const.add (continuous_id.inner continuous_const)).continuousOn
  have hq_bounds : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      1 < q x ∧ expUpperBound p - 1 ≤ q x := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hcoord : |x 0| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 1)
    have hx0 : -1 < x 0 := (abs_lt.mp (hcoord.trans_lt hx)).1
    dsimp [q]; rw [hp_high]; exact ⟨by linarith, by linarith⟩
  refine ⟨hp1, hp2, hq_cont, fun x hx ↦ (hq_bounds x hx).1, fun x hx ↦ (hq_bounds x hx).2, ?_⟩
  intro u hu_in hu_sol hu_sym
  let ν : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hν : ‖ν‖ = 1 := by simp [ν]
  let x₀ : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • ν
  have href_x₀ : reflectDir ν 0 x₀ = -x₀ := by
    ext i
    simp only [reflectDir_def, x₀, ν, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, hν,
      one_pow, mul_one, zero_sub, smul_eq_mul]
    ring
  have hx₀_norm : ‖x₀‖ = 1 / 2 := by
    dsimp [x₀]; rw [norm_smul, Real.norm_eq_abs, hν]; norm_num
  have hx₀B : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hx₀_norm]; norm_num
  have hnx₀B : -x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, hx₀_norm]; norm_num
  have hq_x₀ : q x₀ = 7 / 2 := by
    dsimp [q, x₀, ν]; simp; norm_num
  have hq_nx₀ : q (-x₀) = 5 / 2 := by
    dsimp [q, x₀, ν]; simp; norm_num
  have hu_neg : u (-x₀) = u x₀ := hu_sym (-x₀) x₀ (norm_neg x₀)
  have hop_eq : fracVarPLaplacian (1 / 4) p u (-x₀) = fracVarPLaplacian (1 / 4) p u x₀ := by
    rw [← href_x₀]
    exact fracVarPLaplacian_reflectZero_of_isRadiallySymmetricOrigin hp2 hu_sym hν x₀
  rw [hu_sol (-x₀) hnx₀B, hu_sol x₀ hx₀B, hu_neg, hq_nx₀, hq_x₀] at hop_eq
  have hanti := Real.strictAnti_rpow_of_base_lt_one (hu_in x₀ hx₀B).1
    ((hu_in x₀ hx₀B).2.trans (by norm_num))
  exact (hanti (by norm_num : (5 / 2 : ℝ) < 7 / 2)).ne hop_eq.symm

/-- **Erratum counterexample for Section 4, Equation `\eqref{eq2c}` (`main.tex` line 682)**:
under the setting of `not_radiallySymmetric_of_ball_eq_nonradial_pow`, for any radially symmetric
`u` with `0 < u(x) < 1 / 2` in `B_1(0)` solving `(-Δ)^{1/4}_3 u(x) = u(x)^{3 + x₀}` in `B_1(0)`,
at `z = -(1/2) e₀ ∈ H_{e₀, 0} ∩ B_1(0)` we have `w₀(z) = 0` while
`(-Δ)^{1/4}_3 u₀(z) - (-Δ)^{1/4}_3 u(z) > 0`, refuting `= q(z) ξ^{q(z)-1} w₀(z)` when `q` is not
radially nondecreasing. -/
theorem not_ball_pde_eq2c_of_nonradial_q
    (u : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hu_in : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, u x ∈ Set.Ioo 0 (1 / 2))
    (hu_sol : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      fracVarPLaplacian (1 / 4) (fun _ ↦ 3) u x = u x ^ (3 + x 0))
    (hu_sym : IsRadiallySymmetricOrigin u) :
    let ν : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let z : EuclideanSpace ℝ (Fin 1) := -(1 / 2 : ℝ) • ν
    z ∈ leftHalfSpaceDir ν 0 ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ∧
      antiSymmDiffDir ν 0 u z = 0 ∧
      ∀ ξ : ℝ,
        fracVarPLaplacian (1 / 4) (fun _ ↦ 3) (reflectedFunDir ν 0 u) z -
            fracVarPLaplacian (1 / 4) (fun _ ↦ 3) u z ≠
          (3 + z 0) * ξ ^ ((3 + z 0) - 1) * antiSymmDiffDir ν 0 u z := by
  intro ν z
  have hν : ‖ν‖ = 1 := by simp [ν]
  have hp2 : IsRadialExponentP2 (N := 1) (fun _ : ℝ ↦ (3 : ℝ)) (fun _ ↦ 3) :=
    ⟨continuousOn_const, fun _ _ ↦ by norm_num, fun _ ↦ rfl, monotoneOn_const,
      Real.strictMonoOn_rpow_Ici_of_exponent_pos (by norm_num)⟩
  have hz_half : z ∈ leftHalfSpaceDir ν 0 := by
    rw [mem_leftHalfSpaceDir_iff]
    dsimp [z]
    rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, hν]
    norm_num
  have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [z]; rw [norm_smul, Real.norm_eq_abs, hν]; norm_num
  have href_eq : reflectDir ν 0 z = -z := by
    ext i
    simp only [reflectDir_def, z, ν, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, hν,
      one_pow, mul_one, zero_sub, neg_neg, smul_eq_mul]
    ring
  have hnz_ball : -z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rwa [Metric.mem_ball, dist_zero_right, norm_neg, ← dist_zero_right, ← Metric.mem_ball]
  have hw_zero : antiSymmDiffDir ν 0 u z = 0 := by
    rw [antiSymmDiffDir_apply, reflectedFunDir_apply, href_eq, hu_sym (-z) z (norm_neg z), sub_self]
  refine ⟨⟨hz_half, hz_ball⟩, hw_zero, fun ξ ↦ ?_⟩
  rw [hw_zero, mul_zero, fracVarPLaplacian_reflectedFunDir hp2 hν 0 u z, href_eq,
    hu_sol (-z) hnz_ball, hu_sol z hz_ball, hu_sym (-z) z (norm_neg z)]
  have hq_nz : 3 + (-z) 0 = 7 / 2 := by dsimp [z, ν]; simp; norm_num
  have hq_z : 3 + z 0 = 5 / 2 := by dsimp [z, ν]; simp; norm_num
  rw [hq_nz, hq_z]
  have hanti := Real.strictAnti_rpow_of_base_lt_one (hu_in z hz_ball).1
    ((hu_in z hz_ball).2.trans (by norm_num))
  exact sub_ne_zero.mpr (hanti (by norm_num : (5 / 2 : ℝ) < 7 / 2)).ne

end BallCounterexamples

end Papers.arxiv_2404_01759
