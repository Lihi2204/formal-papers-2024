module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antônio H. Ribeiro, Thomas B. Schön, Dave
   Zachariah, Francis Bach, "Efficient Optimization Algorithms for Linear Adversarial Training",
   arXiv:2410.12677 (v2), https://arxiv.org/abs/2410.12677. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2410_12677.AdversarialReformulation
public import Papers.arxiv_2410_12677.Defs
public import Papers.arxiv_2410_12677.Projection
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Counterexamples to Source Statement Discrepancies

Self-contained counterexamples on canonical `EuclideanSpace` and `Matrix` carriers demonstrating
the mathematical discrepancies in `arXiv:2410.12677v2`, proved under standard Lean axioms. Every
counterexample explicitly verifies all standing and local assumptions of the corresponding source
statement.

## Main declarations

* `counterexample_classif_smoothness_one_smooth`: a `1`-smooth, convex, antitone binary margin
  loss `h(z) = (1/2) max(0, -z)^2` with `ρ = 1` and `λ_max((1/n) ∑ x_i x_iᵀ) = 1` for which the
  augmented classification objective `classifObj` is not `((1/2) λ_max)`-smooth.
* `counterexample_proj_l2_polar_branch`: an infeasible point `w0 ∉ classifCone (l2Seminorm 1) 1 1`
  with `‖w0.fst‖ > 0` in the polar cone (`ρ ‖w0.fst‖ + δ w0.snd ≤ 0`) where the two-branch
  boundary formula exits the feasible cone and disagrees with `Optimization.convexProj` (`= 0`).
* `counterexample_proj_l1_missing_ratio`: an infeasible point
  `w0 ∉ classifCone (linfSeminorm 1) 1 2` with `w0.snd > 0` where the unscaled piecewise-linear
  equation `∑ (|β_i| - δ λ)_+ = t + ρ λ` has a unique positive root `λ = 2/3`, yet the induced
  candidate disagrees with `Optimization.convexProj`.
* `counterexample_fgsm_flat_derivative`: a smooth, convex, antitone margin loss
  `h(z) = max(1 - z, 0)^2` where `h'(y ⟪x, β⟫) = 0` causes the FGSM perturbation
  `δ sign(∇_x J(x))` to vanish and strictly underperform `advSampleLoss`.
* `counterexample_joint_convexity_f2`: refutation of joint convexity of
  `f_2(x, Y) = bᵀ Y⁻¹ A x` on both `{Y ≻ 0}` and positive diagonal matrices `{Y = diag(y), y > 0}`.
* `counterexample_eta_formulation_linear_delta`,
  `counterexample_eta_formulation_minimizer_mismatch`: demonstration that using linear `δ` instead
  of `δ^2` in the simplex-extended regression objective disagrees with `advRegObj` both in optimal
  objective value (`9 < 25`) and in global `β`-minimizers.
* `counterexample_ridge_inversion_lemma`: positive-weight witness `(w = 1, γ = 2, δ = 1)` showing
  `(Xᵀ W X + δ Γ)⁻¹ Xᵀ W y ≠ Γ⁻¹ Xᵀ (X Γ Xᵀ + δ W⁻¹)⁻¹ y` (`1/3 ≠ 1/6`) when `Γ` is not inverted
  inside the dual matrix.

## Source correspondence

Documents and witnesses the seven statement discrepancies recorded in
`README.md#formalization-notes`, corresponding to `main.tex` (`arXiv:2410.12677v2`):
* `\label{thm:advtrain-classif-closeform}` (`main.tex:213-221`)
* `\label{thm:proj}` Part 1 (`main.tex:282-283`) and Part 2 / `\label{eq:piecewise-linear}`
  (`main.tex:285-292`)
* `\label{thm:fgsm}` (`main.tex:1120-1130`)
* `\label{thm:joint-convexity}` Part 2 (`main.tex:1203-1212`)
* `\label{thm:advtraining-closeform}` / `\label{original_optimization}` (`main.tex:416-421`,
  `442-443`) and `\label{ell2-attacks}` (`main.tex:1295-1302`)
* `\label{ridge_solution:inversionlemma}` (`main.tex:486-489`)
-/

public section

noncomputable section

open Finset Matrix PaperLib Set
open scoped InnerProductSpace

namespace Papers.arxiv_2410_12677

/-! ### Smoothness Constant for General `1`-Smooth Margin Losses -/

private lemma hasDerivAt_half_sq_hinge (z : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * max 0 (-u) ^ 2) (-max 0 (-z)) z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have heq : (fun u : ℝ ↦ (1 / 2 : ℝ) * max 0 (-u) ^ 2) =ᶠ[nhds z]
        fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2 := by
      filter_upwards [gt_mem_nhds hz] with u hu
      rw [max_eq_right (by linarith : 0 ≤ -u)]; ring
    have hd : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) z z := by
      simpa using (hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ)
    rw [max_eq_right (by linarith : 0 ≤ -z), neg_neg]
    exact hd.congr_of_eventuallyEq heq
  · rw [neg_zero, max_self, neg_zero, hasDerivAt_iff_tendsto]
    refine squeeze_zero (g := fun u : ℝ ↦ (1 / 2 : ℝ) * |u|)
      (fun _ ↦ by positivity) (fun u ↦ ?_) ?_
    · simp only [sub_zero, neg_zero, max_self, zero_pow two_ne_zero, mul_zero, smul_zero,
        Real.norm_eq_abs]
      by_cases hu : u = 0
      · simp [hu]
      · have hle : max 0 (-u) ^ 2 ≤ u ^ 2 := by
          rcases le_total 0 (-u) with h | h
          · rw [max_eq_right h]; ring_nf; exact le_rfl
          · rw [max_eq_left h, zero_pow two_ne_zero]; exact sq_nonneg u
        have h1 : |(1 / 2 : ℝ) * max 0 (-u) ^ 2| ≤ (1 / 2 : ℝ) * |u| ^ 2 := by
          rw [abs_of_nonneg (by positivity), sq_abs]; linarith
        calc |u|⁻¹ * |(1 / 2 : ℝ) * max 0 (-u) ^ 2|
            ≤ |u|⁻¹ * ((1 / 2 : ℝ) * |u| ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (abs_nonneg u))
          _ = (1 / 2 : ℝ) * |u| := by field_simp [abs_ne_zero.mpr hu]
    · have hcont : Continuous (fun u : ℝ ↦ (1 / 2 : ℝ) * |u|) := by fun_prop
      simpa using hcont.tendsto 0
  · have heq : (fun u : ℝ ↦ (1 / 2 : ℝ) * max 0 (-u) ^ 2) =ᶠ[nhds z] fun _ : ℝ ↦ 0 := by
      filter_upwards [lt_mem_nhds hz] with u hu
      simp [max_eq_left (by linarith : -u ≤ 0)]
    rw [max_eq_left (by linarith : -z ≤ 0), neg_zero]
    exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq heq

private lemma antitone_half_sq_hinge :
    Antitone (fun u : ℝ ↦ (1 / 2 : ℝ) * max 0 (-u) ^ 2) := fun a b hab ↦ by
  have hmax : max 0 (-b) ≤ max 0 (-a) := max_le_max_left 0 (neg_le_neg hab)
  nlinarith [le_max_left 0 (-b)]

private lemma convexOn_half_sq_hinge :
    ConvexOn ℝ univ (fun u : ℝ ↦ (1 / 2 : ℝ) * max 0 (-u) ^ 2) := by
  refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  let A : ℝ := max 0 (-a)
  let B : ℝ := max 0 (-b)
  have hA : 0 ≤ A := le_max_left 0 (-a)
  have hB : 0 ≤ B := le_max_left 0 (-b)
  have hmax : max 0 (-(u * a + v * b)) ≤ u * A + v * B :=
    max_le (by positivity) (by nlinarith [le_max_right 0 (-a), le_max_right 0 (-b)])
  have hsq1 : max 0 (-(u * a + v * b)) ^ 2 ≤ (u * A + v * B) ^ 2 := by
    nlinarith [le_max_left 0 (-(u * a + v * b))]
  have hid : (u + v) * (u * A ^ 2 + v * B ^ 2) - (u * A + v * B) ^ 2 =
      u * v * (A - B) ^ 2 := by ring
  rw [huv, one_mul] at hid
  have hsq2 : (u * A + v * B) ^ 2 ≤ u * A ^ 2 + v * B ^ 2 := by
    nlinarith [sq_nonneg (A - B), mul_nonneg hu hv]
  dsimp only [A, B] at hsq1 hsq2
  linarith

private lemma lipschitz_neg_max_zero (a b : ℝ) :
    |-max 0 (-a) - (-max 0 (-b))| ≤ |a - b| := by
  rcases le_total 0 (-a) with ha | ha <;> rcases le_total 0 (-b) with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, neg_neg, neg_neg]
  · rw [max_eq_right ha, max_eq_left hb, neg_neg, neg_zero, sub_zero,
      abs_of_nonpos (by linarith : a ≤ 0), abs_of_nonpos (by linarith : a - b ≤ 0)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, neg_zero, neg_neg, zero_sub, abs_neg,
      abs_of_nonpos (by linarith : b ≤ 0), abs_of_nonneg (by linarith : 0 ≤ a - b)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

/-- Counterexample showing that for a `1`-smooth, convex, antitone binary margin loss
`h(z) = (1/2) max(0, -z)^2`, the augmented classification objective `classifObj ρ h x y` is not
`((1/2) λ_max)`-smooth even when `0 < ρ` and `ρ^2 ≤ λ_max`. -/
theorem counterexample_classif_smoothness_one_smooth :
    let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
    let y : Fin 1 → ℝ := fun _ ↦ 1
    let ρ : ℝ := 1
    let h : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * max 0 (-z) ^ 2
    let h' : ℝ → ℝ := fun z ↦ -max 0 (-z)
    let lamMax : ℝ := (posSemidef_empiricalCov x).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    0 < ρ ∧ Antitone h ∧ ConvexOn ℝ univ h ∧
      (∀ z : ℝ, HasDerivAt h (h' z) z) ∧
      (∀ a b : ℝ, |h' a - h' b| ≤ 1 * |a - b|) ∧
      (∀ i : Fin 1, y i = 1 ∨ y i = -1) ∧
      lamMax = 1 ∧ ρ ^ 2 ≤ lamMax ∧
      ¬ TauCeti.HasLipschitzGrad ((1 / 2 : ℝ) * lamMax) (classifObj ρ h x y)
        (classifGrad ρ h' x y) := by
  intro x y ρ h h' lamMax
  have hcov_trace : (empiricalCov x).trace = 1 := by
    rw [Matrix.trace, Fin.sum_univ_one, empiricalCov_def, Fin.sum_univ_one]
    simp [x, Matrix.vecMulVec_apply]
  have hlam : lamMax = 1 := by
    have htr := (posSemidef_empiricalCov x).isHermitian.trace_eq_sum_eigenvalues
    rw [hcov_trace, Fin.sum_univ_one] at htr
    have heq_eig : (posSemidef_empiricalCov x).isHermitian.eigenvalues 0 = lamMax := by
      dsimp only [lamMax, Matrix.IsHermitian.eigenvalues]; congr 1
      exact Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq (Fin.is_lt _) (Fintype.card_fin 1)))
    simpa [heq_eig] using htr.symm
  refine ⟨zero_lt_one, antitone_half_sq_hinge, convexOn_half_sq_hinge, hasDerivAt_half_sq_hinge,
    fun a b ↦ by simpa [h'] using lipschitz_neg_max_zero a b,
    fun _ ↦ Or.inl rfl, hlam, by rw [hlam]; norm_num [ρ], ?_⟩
  rw [TauCeti.hasLipschitzGrad_iff]
  rintro ⟨_, _, hgrad_lip⟩
  let w1 : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ) :=
    WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ -1), 0)
  let w2 : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ) :=
    WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ -2), 1)
  have hbound := hgrad_lip w1 w2
  rw [hlam, mul_one] at hbound
  have hw_sq : ‖w1 - w2‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_one]
    simp [w1, w2]; norm_num
  have hg_fst : (classifGrad ρ h' x y w1 - classifGrad ρ h' x y w2).fst 0 = 2 := by
    rw [WithLp.sub_fst, PiLp.sub_apply, classifGrad_fst, classifGrad_fst]
    simp [x, y, ρ, h', w1, w2, PiLp.inner_apply]; norm_num
  have hg_snd : (classifGrad ρ h' x y w1 - classifGrad ρ h' x y w2).snd = -2 := by
    rw [WithLp.sub_snd, classifGrad_snd, classifGrad_snd]
    simp [x, y, ρ, h', w1, w2, PiLp.inner_apply]; norm_num
  have hg_sq : ‖classifGrad ρ h' x y w1 - classifGrad ρ h' x y w2‖ ^ 2 = 8 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_one,
      WithLp.ofLp_fst, WithLp.ofLp_snd, hg_fst, hg_snd]
    simp; norm_num
  have hsq_le : ‖classifGrad ρ h' x y w1 - classifGrad ρ h' x y w2‖ ^ 2 ≤
      ((1 / 2 : ℝ) * ‖w1 - w2‖) ^ 2 := by
    nlinarith [norm_nonneg (classifGrad ρ h' x y w1 - classifGrad ρ h' x y w2),
      norm_nonneg (w1 - w2)]
  rw [hg_sq, mul_pow, hw_sq] at hsq_le; norm_num at hsq_le

/-! ### Classification Cone Projection Counterexamples -/

/-- Counterexample in the polar cone (`ρ ‖w0.fst‖ + δ w0.snd ≤ 0`) showing that for an infeasible
point `w0 ∉ classifCone (l2Seminorm 1) δ ρ` with `‖w0.fst‖ > 0`, the two-branch boundary formula
yields a point outside `classifCone (l2Seminorm 1) δ ρ` that disagrees with the true Euclidean
projection `0`. -/
theorem counterexample_proj_l2_polar_branch :
    let δ : ℝ := 1
    let ρ : ℝ := 1
    let w0 : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ) :=
      WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ 1), -2)
    let tSrc : ℝ := δ * (ρ * ‖w0.fst‖ + δ * w0.snd) / (δ ^ 2 + ρ ^ 2)
    let βSrc : EuclideanSpace ℝ (Fin 1) := (ρ * tSrc / (δ * ‖w0.fst‖)) • w0.fst
    (0 < δ ∧ 0 < ρ) ∧ 0 < ‖w0.fst‖ ∧
      w0 ∉ classifCone (l2Seminorm 1) δ ρ ∧
      WithLp.toLp 2 (βSrc, tSrc) ∉ classifCone (l2Seminorm 1) δ ρ ∧
      Optimization.convexProj (classifCone (l2Seminorm 1) δ ρ) w0 = 0 ∧
      WithLp.toLp 2 (βSrc, tSrc) ≠
        Optimization.convexProj (classifCone (l2Seminorm 1) δ ρ) w0 := by
  intro δ ρ w0 tSrc βSrc
  have hnorm_w0 : ‖w0.fst‖ = 1 := by
    have hsq : ‖w0.fst‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]; simp [w0]
    nlinarith [norm_nonneg w0.fst]
  have htSrc : tSrc = -1 / 2 := by dsimp only [tSrc, δ, ρ, w0]; rw [hnorm_w0]; norm_num
  have hnorm_βSrc : ‖βSrc‖ = 1 / 2 := by
    dsimp only [βSrc, δ, ρ]; rw [norm_smul, hnorm_w0, htSrc, Real.norm_eq_abs]; norm_num
  have hw0_notMem : w0 ∉ classifCone (l2Seminorm 1) δ ρ := by
    rw [mem_classifCone_iff, dualNorm_l2Seminorm, hnorm_w0]; norm_num [δ, ρ, w0]
  have hsrc_notMem : WithLp.toLp 2 (βSrc, tSrc) ∉ classifCone (l2Seminorm 1) δ ρ := by
    rw [mem_classifCone_iff, dualNorm_l2Seminorm]
    change ¬ (δ * ‖βSrc‖ ≤ ρ * tSrc)
    rw [hnorm_βSrc, htSrc]; norm_num [δ, ρ]
  have hproj_zero : Optimization.convexProj (classifCone (l2Seminorm 1) δ ρ) w0 = 0 := by
    refine convexProj_classifCone_l2_polar (by norm_num [δ]) (by norm_num [ρ]) ?_
    rw [hnorm_w0]; norm_num [δ, ρ, w0]
  refine ⟨⟨by norm_num [δ], by norm_num [ρ]⟩, by linarith, hw0_notMem, hsrc_notMem, hproj_zero,
    ?_⟩
  rw [hproj_zero]; intro heq
  have hsnd := congrArg WithLp.snd heq
  change tSrc = 0 at hsnd; linarith

/-- Counterexample showing that for `δ = 1`, `ρ = 2`, and `w0 = (3, 1)` (satisfying `0 < w0.snd`
and `w0 ∉ classifCone (linfSeminorm 1) δ ρ`), the unscaled equation
`∑ i, max (|w0.fst i| - δ * lam) 0 = w0.snd + ρ * lam` has unique root `lamSrc = 2 / 3`, yet the
induced vector disagrees with `Optimization.convexProj (classifCone (linfSeminorm 1) δ ρ) w0`. -/
theorem counterexample_proj_l1_missing_ratio :
    let δ : ℝ := 1
    let ρ : ℝ := 2
    let w0 : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ) :=
      WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ 3), 1)
    let lamSrc : ℝ := 2 / 3
    let wSrc : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ) :=
      WithLp.toLp 2
        (WithLp.toLp 2 (fun i ↦ Real.sign (w0.fst i) * max (|w0.fst i| - δ * lamSrc) 0),
          w0.snd + ρ * lamSrc)
    (0 < δ ∧ 0 < ρ ∧ 0 < w0.snd ∧ w0 ∉ classifCone (linfSeminorm 1) δ ρ) ∧ 0 < lamSrc ∧
      (∀ lam : ℝ, ∑ i : Fin 1, max (|w0.fst i| - δ * lam) 0 = w0.snd + ρ * lam ↔ lam = lamSrc) ∧
      wSrc ≠ Optimization.convexProj (classifCone (linfSeminorm 1) δ ρ) w0 := by
  intro δ ρ w0 lamSrc wSrc
  have hw0_notMem : w0 ∉ classifCone (linfSeminorm 1) δ ρ := by
    rw [mem_classifCone_iff, dualNorm_linfSeminorm, l1Seminorm_apply, Fin.sum_univ_one]
    norm_num [δ, ρ, w0]
  have hroot_iff :
      ∀ lam : ℝ, ∑ i : Fin 1, max (|w0.fst i| - δ * lam) 0 = w0.snd + ρ * lam ↔ lam = lamSrc := by
    intro lam; rw [Fin.sum_univ_one]
    change max (|(3 : ℝ)| - 1 * lam) 0 = 1 + 2 * lam ↔ lam = 2 / 3
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3), one_mul]
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rw [max_eq_left (by norm_num)]; norm_num⟩
    rcases le_total (3 - lam) 0 with hle | hge
    · rw [max_eq_right hle] at h; linarith
    · rw [max_eq_left hge] at h; linarith
  have hproj : Optimization.convexProj (classifCone (linfSeminorm 1) δ ρ) w0 =
      WithLp.toLp 2
        (WithLp.toLp 2 (fun i ↦ Real.sign (w0.fst i) * max (|w0.fst i| - δ * (1 / 5 : ℝ)) 0),
          w0.snd + ρ * (1 / 5 : ℝ)) := by
    refine convexProj_classifCone_linf_sign_of_notMem (by norm_num [δ]) (by norm_num [ρ])
      hw0_notMem ?_
    rw [Fin.sum_univ_one]; simp only [δ, ρ, w0]; norm_num
  refine ⟨⟨by norm_num [δ], by norm_num [ρ], by norm_num [w0], hw0_notMem⟩,
    by norm_num [lamSrc], hroot_iff, ?_⟩
  rw [hproj]; intro heq
  have hsnd := congrArg WithLp.snd heq
  change w0.snd + ρ * lamSrc = w0.snd + ρ * (1 / 5 : ℝ) at hsnd
  norm_num [w0, ρ, lamSrc] at hsnd

/-! ### Vanishing Clean-Point Derivative in FGSM -/

/-- Counterexample showing that for a `2`-smooth, convex, antitone binary margin loss
`h(z) = max(1 - z, 0)^2`, the FGSM perturbation `dFgsm = δ sign(∇_x J(x))` vanishes when
`h'(y ⟪x, β⟫) = 0`, strictly failing to achieve the worst-case inner adversarial loss
`advSampleLoss`. -/
theorem counterexample_fgsm_flat_derivative :
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let y : ℝ := 1
    let β : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let δ : ℝ := 1
    let h : ℝ → ℝ := fun z ↦ max (1 - z) 0 ^ 2
    let h' : ℝ → ℝ := fun z ↦ -2 * max (1 - z) 0
    let dFgsm : EuclideanSpace ℝ (Fin 1) :=
      WithLp.toLp 2 (fun j ↦ δ * Real.sign (h' (y * ⟪x, β⟫_ℝ) * y * β j))
    0 < δ ∧ (y = 1 ∨ y = -1) ∧ Antitone h ∧ ConvexOn ℝ univ h ∧
      (∀ z : ℝ, HasDerivAt h (h' z) z) ∧
      (∀ a b : ℝ, |h' a - h' b| ≤ 2 * |a - b|) ∧
      dFgsm = 0 ∧
      h (y * ⟪x + dFgsm, β⟫_ℝ) <
        advSampleLoss (linfSeminorm 1) δ (fun y' z ↦ h (y' * z)) x β y := by
  intro x y β δ h h' dFgsm
  have hh_eq : h = fun z : ℝ ↦ 2 * ((1 / 2 : ℝ) * max 0 (-(z - 1)) ^ 2) := by
    ext z; change max (1 - z) 0 ^ 2 = 2 * ((1 / 2 : ℝ) * max 0 (-(z - 1)) ^ 2)
    rw [neg_sub, max_comm]; ring
  have hanti : Antitone h := fun a b hab ↦ by
    rw [hh_eq]
    exact mul_le_mul_of_nonneg_left (antitone_half_sq_hinge (sub_le_sub_right hab 1)) (by norm_num)
  have hderiv : ∀ z : ℝ, HasDerivAt h (h' z) z := fun z ↦ by
    rw [hh_eq]
    have hd1 := (hasDerivAt_half_sq_hinge (z - 1)).comp z ((hasDerivAt_id z).sub_const 1)
    have hd2 : HasDerivAt (fun z ↦ 2 * ((1 / 2 : ℝ) * max 0 (-(z - 1)) ^ 2))
        (2 * (-max 0 (-(z - 1)) * 1)) z := hd1.const_mul 2
    have hval : h' z = 2 * (-max 0 (-(z - 1)) * 1) := by
      dsimp only [h']; rw [neg_sub, max_comm]; ring
    rwa [hval]
  have hlip : ∀ a b : ℝ, |h' a - h' b| ≤ 2 * |a - b| := fun a b ↦ by
    have hbase := lipschitz_neg_max_zero (a - 1) (b - 1)
    rw [sub_sub_sub_cancel_right] at hbase
    have h1 : h' a - h' b = 2 * (-max 0 (-(a - 1)) - (-max 0 (-(b - 1)))) := by
      dsimp only [h']; rw [neg_sub, neg_sub, max_comm, max_comm (1 - b)]; ring
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hbase (by norm_num)
  have hconv : ConvexOn ℝ univ h := by
    refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
    rw [hh_eq]; simp only [smul_eq_mul]
    have hlin : u * a + v * b - 1 = u • (a - 1) + v • (b - 1) := by
      simp only [smul_eq_mul]
      calc u * a + v * b - 1 = u * a + v * b - (u + v) * 1 := by rw [huv, mul_one]
        _ = u * (a - 1) + v * (b - 1) := by ring
    have hbase := convexOn_half_sq_hinge.2 (mem_univ (a - 1)) (mem_univ (b - 1)) hu hv huv
    rw [← hlin] at hbase; simp only [smul_eq_mul] at hbase; linarith
  have hinner : ⟪x, β⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [x, β]
  have hdFgsm : dFgsm = 0 := by
    ext j; fin_cases j; dsimp only [dFgsm, y, δ, h']; rw [hinner]; norm_num
  have hadv : advSampleLoss (linfSeminorm 1) δ (fun y' z ↦ h (y' * z)) x β y = 1 := by
    rw [advSampleLoss_margin (linfSeminorm 1) (fun _ ↦ (linfSeminorm_eq_zero_iff 1).mp)
      (by norm_num [δ]) hanti x β (Or.inl rfl), dualNorm_linfSeminorm, l1Seminorm_apply,
      Fin.sum_univ_one, hinner]
    norm_num [y, δ, β, h]
  refine ⟨by norm_num [δ], Or.inl rfl, hanti, hconv, hderiv, hlip, hdFgsm, ?_⟩
  rw [hdFgsm, add_zero, hinner, hadv]; norm_num [y, h]

/-! ### Non-Convexity of the Bilinear Matrix-Inverse Term `f_2` -/

private lemma inv_diagonal_fin_one {y : Fin 1 → ℝ} (hy : y 0 ≠ 0) :
    (Matrix.diagonal y)⁻¹ = Matrix.diagonal (fun _ : Fin 1 ↦ (y 0)⁻¹) := by
  let u : (Fin 1 → ℝ)ˣ :=
    ⟨y, fun _ ↦ (y 0)⁻¹, by ext i; fin_cases i; exact mul_inv_cancel₀ hy,
      by ext i; fin_cases i; exact inv_mul_cancel₀ hy⟩
  rw [Matrix.inv_diagonal, show Ring.inverse y = fun _ : Fin 1 ↦ (y 0)⁻¹ from Ring.inverse_unit u]

/-- Counterexample showing that `f_2(x, Y) = bᵀ Y⁻¹ A x` is neither jointly convex on the
positive-definite cone `{(x, Y) | Y.PosDef}` nor jointly convex when restricted to positive
diagonal matrices `{(x, y) | ∀ i, 0 < y_i}`. -/
theorem counterexample_joint_convexity_f2 :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let f2 : (Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun q ↦ b ⬝ᵥ (q.2⁻¹ *ᵥ (A *ᵥ q.1))
    ¬ ConvexOn ℝ {q : (Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ | q.2.PosDef} f2 ∧
      ¬ ConvexOn ℝ {q : (Fin 1 → ℝ) × (Fin 1 → ℝ) | ∀ i : Fin 1, 0 < q.2 i}
        (fun q ↦ f2 (q.1, Matrix.diagonal q.2)) := by
  intro A b f2
  have hf2_diag : ∀ (x y : Fin 1 → ℝ), y 0 ≠ 0 → f2 (x, Matrix.diagonal y) = x 0 / y 0 :=
    fun x y hy0 ↦ by
      dsimp only [f2, A, b]; rw [Matrix.one_mulVec, inv_diagonal_fin_one hy0]
      simp [Matrix.mulVec, dotProduct, Matrix.diagonal, div_eq_inv_mul]
  let x1 : Fin 1 → ℝ := fun _ ↦ -1
  let y1 : Fin 1 → ℝ := fun _ ↦ 1
  let x2 : Fin 1 → ℝ := fun _ ↦ 1
  let y2 : Fin 1 → ℝ := fun _ ↦ 3
  have hnot_diag : ¬ ConvexOn ℝ {q : (Fin 1 → ℝ) × (Fin 1 → ℝ) | ∀ i : Fin 1, 0 < q.2 i}
      (fun q ↦ f2 (q.1, Matrix.diagonal q.2)) := fun hconv ↦ by
    have hineq := hconv.2 (fun _ ↦ by norm_num [y1] : ∀ i, 0 < (x1, y1).2 i)
      (fun _ ↦ by norm_num [y2] : ∀ i, 0 < (x2, y2).2 i)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid_x : ((1 / 2 : ℝ) • x1 + (1 / 2 : ℝ) • x2) 0 = 0 := by simp [x1, x2]
    have hmid_y : ((1 / 2 : ℝ) • y1 + (1 / 2 : ℝ) • y2) 0 = 2 := by simp [y1, y2]; norm_num
    rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk] at hineq; dsimp only at hineq
    rw [hf2_diag _ _ (by rw [hmid_y]; norm_num), hf2_diag x1 y1 (by norm_num [y1]),
      hf2_diag x2 y2 (by norm_num [y2]), hmid_x, hmid_y] at hineq
    norm_num [x1, y1, x2, y2, smul_eq_mul] at hineq
  refine ⟨fun hconv_pd ↦ hnot_diag ?_, hnot_diag⟩
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  refine ⟨fun p1 hp1 p2 hp2 u v hu hv huv i ↦ ?_, fun p1 hp1 p2 hp2 u v hu hv huv ↦ ?_⟩
  · rcases eq_or_lt_of_le hu with rfl | hu_pos
    · rw [zero_add] at huv; subst huv; simpa using hp2 i
    · change 0 < u * p1.2 i + v * p2.2 i
      linarith [mul_pos hu_pos (hp1 i), mul_nonneg hv (hp2 i).le]
  · have hpd1 : (p1.1, Matrix.diagonal p1.2) ∈
        {q : (Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ | q.2.PosDef} := Matrix.PosDef.diagonal hp1
    have hpd2 : (p2.1, Matrix.diagonal p2.2) ∈
        {q : (Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ | q.2.PosDef} := Matrix.PosDef.diagonal hp2
    have hdiag_lin : u • Matrix.diagonal p1.2 + v • Matrix.diagonal p2.2 =
        Matrix.diagonal (u • p1.2 + v • p2.2) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    simpa [Prod.smul_mk, Prod.mk_add_mk, hdiag_lin] using hconv_pd.2 hpd1 hpd2 hu hv huv

/-! ### Linear-`δ` versus `δ^2` Discrepancy in Simplex-Extended Regression -/

/-- Counterexample showing that when `δ = 4 ≠ 1`, the simplex-extended regression objective with
linear `δ` (instead of `δ^2`) has infimum `9` over `η ∈ openSimplex 2` (attained at
`η = (1/3, 2/3)`), strictly disagreeing with `advRegObj (linfSeminorm 1) δ x y β = 25` and
`advRegObj (l2Seminorm 1) δ x y β = 25`. -/
theorem counterexample_eta_formulation_linear_delta :
    let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
    let y : Fin 1 → ℝ := fun _ ↦ 0
    let β : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let δ : ℝ := 4
    let η : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let srcEtaVal : (Fin 2 → ℝ) → ℝ :=
      fun η' ↦ (y 0 - ⟪x 0, β⟫_ℝ) ^ 2 / η' 0 + δ * (β 0) ^ 2 / η' 1
    0 < δ ∧ η ∈ openSimplex 2 ∧ srcEtaVal η = 9 ∧
      (∀ η' ∈ openSimplex 2, 9 ≤ srcEtaVal η') ∧
      sInf (srcEtaVal '' openSimplex 2) = 9 ∧
      advRegObj (linfSeminorm 1) δ x y β = 25 ∧
      advRegObj (l2Seminorm 1) δ x y β = 25 ∧
      sInf (srcEtaVal '' openSimplex 2) < advRegObj (linfSeminorm 1) δ x y β ∧
      sInf (srcEtaVal '' openSimplex 2) < advRegObj (l2Seminorm 1) δ x y β := by
  intro x y β δ η srcEtaVal
  have hinner : ⟪x 0, β⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [x, β]
  have hη_mem : η ∈ openSimplex 2 := by
    rw [mem_openSimplex_iff, Fin.sum_univ_two]
    exact ⟨fun t ↦ by fin_cases t <;> norm_num [η], by norm_num [η]⟩
  have hval_η : srcEtaVal η = 9 := by dsimp only [srcEtaVal, y, δ, β, η]; rw [hinner]; norm_num
  have hlower : ∀ η' ∈ openSimplex 2, 9 ≤ srcEtaVal η' := fun η' hη' ↦ by
    rw [mem_openSimplex_iff, Fin.sum_univ_two] at hη'
    obtain ⟨hpos, hsum⟩ := hη'
    have h0 : 0 < η' 0 := hpos 0
    have h1 : 0 < η' 1 := hpos 1
    dsimp only [srcEtaVal, y, δ, β]; rw [hinner]
    have h9 : 9 * (η' 0 * η' 1) =
        (η' 0 + η' 1) * (η' 1 + 4 * η' 0) - (η' 1 - 2 * η' 0) ^ 2 := by ring
    rw [div_add_div _ _ h0.ne' h1.ne', le_div_iff₀ (mul_pos h0 h1)]
    nlinarith [sq_nonneg (η' 1 - 2 * η' 0)]
  have hsInf : sInf (srcEtaVal '' openSimplex 2) = 9 := by
    refine le_antisymm (csInf_le ⟨9, ?_⟩ ⟨η, hη_mem, hval_η⟩)
      (le_csInf ⟨srcEtaVal η, η, hη_mem, rfl⟩ ?_) <;>
    { rintro r ⟨η', hη', rfl⟩; exact hlower η' hη' }
  have hadv_linf : advRegObj (linfSeminorm 1) δ x y β = 25 := by
    rw [advRegObj_def, Fin.sum_univ_one, dualNorm_linfSeminorm, l1Seminorm_apply, Fin.sum_univ_one,
      hinner]
    norm_num [y, δ, β]
  have hadv_l2 : advRegObj (l2Seminorm 1) δ x y β = 25 := by
    have hnorm_β : ‖β‖ = 1 := by
      have hsq : ‖β‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]; simp [β]
      nlinarith [norm_nonneg β]
    rw [advRegObj_def, Fin.sum_univ_one, dualNorm_l2Seminorm, hnorm_β, hinner]; norm_num [y, δ]
  exact ⟨by norm_num [δ], hη_mem, hval_η, hlower, hsInf, hadv_linf, hadv_l2,
    by linarith, by linarith⟩

/-- Companion counterexample showing that the linear-`δ` simplex formulation does not even share
the same global `β`-minimizer as `advRegObj`: for `x = 3`, `y = 1`, `δ = 4`, `β = 0` is the unique
global minimizer of `advRegObj (linfSeminorm 1) δ x y` (with optimal value `1`), whereas the
linear-`δ` simplex objective attains `1 / 2 < 1` at `β = 1 / 3`, `η = (1/9, 8/9)` while remaining
strictly above `1` at `β = 0` for all `η ∈ openSimplex 2`. -/
theorem counterexample_eta_formulation_minimizer_mismatch :
    let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 3)
    let y : Fin 1 → ℝ := fun _ ↦ 1
    let δ : ℝ := 4
    let βAlt : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1 / 3)
    let ηAlt : Fin 2 → ℝ := ![1 / 9, 8 / 9]
    let srcObj : EuclideanSpace ℝ (Fin 1) → (Fin 2 → ℝ) → ℝ :=
      fun β η ↦ (y 0 - ⟪x 0, β⟫_ℝ) ^ 2 / η 0 + δ * (β 0) ^ 2 / η 1
    0 < δ ∧ IsMinOn (advRegObj (linfSeminorm 1) δ x y) univ 0 ∧
      (∀ β : EuclideanSpace ℝ (Fin 1), β ≠ 0 →
        advRegObj (linfSeminorm 1) δ x y 0 < advRegObj (linfSeminorm 1) δ x y β) ∧
      ηAlt ∈ openSimplex 2 ∧ srcObj βAlt ηAlt = 1 / 2 ∧
      (∀ η ∈ openSimplex 2, 1 < srcObj 0 η) := by
  intro x y δ βAlt ηAlt srcObj
  have hmin0 : IsMinOn (advRegObj (linfSeminorm 1) δ x y) univ 0 := by
    rw [isMinOn_advRegObj_zero_iff_mul_ge (linfSeminorm 1)
      (fun _ ↦ (linfSeminorm_eq_zero_iff 1).mp) (by norm_num [δ]) x y,
      Fin.sum_univ_one, Fin.sum_univ_one, linfSeminorm_le_iff 1 (by norm_num [δ, y])]
    intro j; fin_cases j; simp [x, y, δ]; norm_num
  have hstrict : ∀ β : EuclideanSpace ℝ (Fin 1), β ≠ 0 →
      advRegObj (linfSeminorm 1) δ x y 0 < advRegObj (linfSeminorm 1) δ x y β := fun β hβ ↦ by
    have habs_pos : 0 < |β 0| := abs_pos.mpr fun h0 ↦ hβ (by ext j; fin_cases j; exact h0)
    rw [advRegObj_zero, advRegObj_def, Fin.sum_univ_one, Fin.sum_univ_one, dualNorm_linfSeminorm,
      l1Seminorm_apply, Fin.sum_univ_one, PiLp.inner_apply, Fin.sum_univ_one]
    dsimp only [x, y, δ]
    simp only [Nat.cast_one, inv_one, one_mul, RCLike.inner_apply, conj_trivial]
    have h1 := abs_sub_abs_le_abs_sub (1 : ℝ) (β 0 * 3)
    rw [abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h1; nlinarith
  have hηAlt : ηAlt ∈ openSimplex 2 := by
    rw [mem_openSimplex_iff, Fin.sum_univ_two]
    exact ⟨fun t ↦ by fin_cases t <;> norm_num [ηAlt], by norm_num [ηAlt]⟩
  have hval_alt : srcObj βAlt ηAlt = 1 / 2 := by
    dsimp only [srcObj, x, y, δ, βAlt, ηAlt]
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp; norm_num
  have hval_zero : ∀ η ∈ openSimplex 2, 1 < srcObj 0 η := fun η hη ↦ by
    rw [mem_openSimplex_iff, Fin.sum_univ_two] at hη
    obtain ⟨hpos, hsum⟩ := hη
    have h0 : 0 < η 0 := hpos 0
    have h1 : 0 < η 1 := hpos 1
    dsimp only [srcObj, y, δ]
    simp only [inner_zero_right, sub_zero, one_pow, PiLp.zero_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div, add_zero]
    exact (lt_div_iff₀ h0).mpr (by linarith)
  exact ⟨by norm_num [δ], hmin0, hstrict, hηAlt, hval_alt, hval_zero⟩

/-! ### Missing Inverse on `Γ` in the Weighted Ridge Inversion Formula -/

/-- Counterexample showing that for positive sample weights `w > 0`, positive parameter weights
`γ > 0` (`γ = 2 ≠ 1`), and `δ > 0`, both matrices `Xᵀ W X + δ Γ` and `X Γ Xᵀ + δ W⁻¹` are
nonsingular, yet `(Xᵀ W X + δ Γ)⁻¹ Xᵀ W y` (`= 1/3`) strictly disagrees with
`Γ⁻¹ Xᵀ (X Γ Xᵀ + δ W⁻¹)⁻¹ y` (`= 1/6`). -/
theorem counterexample_ridge_inversion_lemma :
    let X : Matrix (Fin 1) (Fin 1) ℝ := 1
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let γ : Fin 1 → ℝ := fun _ ↦ 2
    let δ : ℝ := 1
    let y : Fin 1 → ℝ := fun _ ↦ 1
    let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal w
    let Γ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal γ
    let lhs : Fin 1 → ℝ := (Xᵀ * W * X + δ • Γ)⁻¹ *ᵥ (Xᵀ *ᵥ (W *ᵥ y))
    let rhs : Fin 1 → ℝ := Γ⁻¹ *ᵥ (Xᵀ *ᵥ ((X * Γ * Xᵀ + δ • W⁻¹)⁻¹ *ᵥ y))
    0 < δ ∧ (∀ i : Fin 1, 0 < w i) ∧ (∀ j : Fin 1, 0 < γ j) ∧
      IsUnit (Xᵀ * W * X + δ • Γ) ∧ IsUnit (X * Γ * Xᵀ + δ • W⁻¹) ∧
      lhs 0 = 1 / 3 ∧ rhs 0 = 1 / 6 ∧ lhs ≠ rhs := by
  intro X w γ δ y W Γ lhs rhs
  have hWinv : W⁻¹ = Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    dsimp only [W, w]; rw [inv_diagonal_fin_one one_ne_zero, inv_one]
  have hΓinv : Γ⁻¹ = Matrix.diagonal (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) := by
    dsimp only [Γ, γ]; rw [inv_diagonal_fin_one (by norm_num), one_div]
  have hM1 : Xᵀ * W * X + δ • Γ = Matrix.diagonal (fun _ : Fin 1 ↦ (3 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j; simp [X, W, w, Γ, γ, δ]; norm_num
  have hM2 : X * Γ * Xᵀ + δ • W⁻¹ = Matrix.diagonal (fun _ : Fin 1 ↦ (3 : ℝ)) := by
    rw [hWinv]; ext i j; fin_cases i; fin_cases j; simp [X, Γ, γ, δ]; norm_num
  have hdiag3_inv : (Matrix.diagonal (fun _ : Fin 1 ↦ (3 : ℝ)))⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ (1 / 3 : ℝ)) := by
    rw [inv_diagonal_fin_one (by norm_num), one_div]
  have hunit3 : IsUnit (Matrix.diagonal (fun _ : Fin 1 ↦ (3 : ℝ))) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_one]
    exact IsUnit.mk0 (3 : ℝ) (by norm_num)
  have hlhs0 : lhs 0 = 1 / 3 := by
    dsimp only [lhs]; rw [hM1, hdiag3_inv]; simp [X, W, w, y, Matrix.mulVec, dotProduct]
  have hrhs0 : rhs 0 = 1 / 6 := by
    dsimp only [rhs]; rw [hM2, hdiag3_inv, hΓinv]
    simp [X, y, Matrix.mulVec, dotProduct]; norm_num
  refine ⟨by norm_num [δ], fun _ ↦ by norm_num [w], fun _ ↦ by norm_num [γ],
    hM1 ▸ hunit3, hM2 ▸ hunit3, hlhs0, hrhs0, fun heq ↦ ?_⟩
  linarith [congrFun heq 0]

end Papers.arxiv_2410_12677

end

end
