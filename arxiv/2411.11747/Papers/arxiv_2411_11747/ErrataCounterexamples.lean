module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Starnes, Guannan Zhang, Viktor
   Reshniak, Clayton Webster, "Anisotropic Gaussian Smoothing for Gradient-based Optimization",
   arXiv:2411.11747, https://arxiv.org/abs/2411.11747. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.SilverStepsize
public import Papers.arxiv_2411_11747.Adam
public import Papers.arxiv_2411_11747.GaussianDifferentiation
public import Papers.arxiv_2411_11747.GaussianMoments
public import Papers.arxiv_2411_11747.GradientDescent
public import Papers.arxiv_2411_11747.SmoothingComparison
public import Papers.arxiv_2411_11747.SmoothingProperties
public import Papers.arxiv_2411_11747.StochasticGradientDescent

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Formalization Notes Counterexamples

Genuine-carrier counterexamples proving necessity of the repaired hypotheses and formulas in
`GradientDescent.lean`, `Adam.lean`, and `AdamConvergence.lean`.

## Main declarations

* `Papers.arxiv_2411_11747.agsgd_convex_reversed_weights_counterexample`: `d = 1` piecewise
  quadratic counterexample (`T = 200`, `lam = 1`, `x0 = 0`) refuting the reversed switching weights
  `∑_{t=1}^{T-1} t * B(Σ_{T-t}, Σ_{T-t+1})` even when `lam * L ≤ 1` and `(2 * lam * T)⁻¹` hold.
* `Papers.arxiv_2411_11747.agsadam_c1_sign_counterexample`: `d = 1` Huber counterexample refuting
  the subtracted `- ∑ B` sign in the definition of `C_1` in Theorem D.2 (`main.tex:1873`).
* `Papers.arxiv_2411_11747.agsadam_lemma19_M_sq_counterexample`: `d = 1` Huber counterexample
  (`M = 10⁻⁴`, `eps = 10⁻⁸`) refuting the unamended second-moment hypothesis `𝔼[‖∇ f_k‖²] ≤ M`
  in the Lemma D.1 lower bound at `t = 0` (`Θ₁ < D₀`) and `t = 1` (`Θ₂ < D₁`).
* `Papers.arxiv_2411_11747.agsadam_rate_M_sq_counterexample`: `d = 1` Huber counterexample
  refuting the unamended second-moment hypothesis `𝔼[‖∇ f_k‖²] ≤ M` in the Theorem D.2 rate bound
  at `T = 1` (for both the original `C3` and the repaired `C3`).

## Source correspondence

From `main.tex` (`arXiv:2411.11747v1`):

* Theorem 3.1 (`main.tex:436`): `agsgd_convex_reversed_weights_counterexample`.
* Lemma D.1 (`main.tex:1605`): `agsadam_lemma19_M_sq_counterexample`.
* Theorem D.2 (`main.tex:1854`): `agsadam_c1_sign_counterexample`,
  `agsadam_rate_M_sq_counterexample`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_11747

section ErrataHelpers

private lemma matrix_fin1_opNorm_err (A : Matrix (Fin 1) (Fin 1) ℝ) : ‖A‖ = |A 0 0| := by
  have hA : A = Matrix.diagonal ![A 0 0] := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  rw [hA, Matrix.l2_opNorm_diagonal, Pi.norm_def]; simp

private lemma abs_huberDeriv_one_le_err (t : ℝ) : |Optimization.huberDeriv 1 t| ≤ 1 := by
  rw [Optimization.huberDeriv_def]
  exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma abs_huberDeriv_one_sub_le_err (s t : ℝ) :
    |Optimization.huberDeriv 1 s - Optimization.huberDeriv 1 t| ≤ |s - t| := by
  simpa [Real.norm_eq_abs, one_mul] using
    (TauCeti.hasLipschitzGrad_iff.1 (Optimization.hasLipschitzGrad_huber zero_le_one)).2.2 s t

private lemma huber1D_one_err_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad (1 : ℝ)
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ Optimization.huber 1 (x 0))
      (fun x ↦ WithLp.toLp 2 ![Optimization.huberDeriv 1 (x 0)]) := by
  refine (TauCeti.hasLipschitzGrad_iff).2 ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd := (Optimization.hasDerivAt_huber zero_le_one (x 0)).comp_hasFDerivAt x
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt (x := x))
    refine hd.congr_fderiv ?_
    ext v; simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]; ring
  · have hsq : ‖(WithLp.toLp 2 ![Optimization.huberDeriv 1 (x 0)] : EuclideanSpace ℝ (Fin 1)) -
        WithLp.toLp 2 ![Optimization.huberDeriv 1 (y 0)]‖ ^ 2 ≤ ((1 : ℝ) * ‖x - y‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
        Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, one_pow, one_mul]
      have h0 := abs_huberDeriv_one_sub_le_err (x 0) (y 0)
      simpa [sq_abs] using sq_le_sq' (abs_le.1 h0).1 (abs_le.1 h0).2
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma shiftedHuber1D_hasLipschitzGrad (c : ℝ) :
    TauCeti.HasLipschitzGrad (1 : ℝ)
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ Optimization.huber 1 (x 0 - c))
      (fun x ↦ WithLp.toLp 2 ![Optimization.huberDeriv 1 (x 0 - c)]) := by
  refine (TauCeti.hasLipschitzGrad_iff).2 ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsub : HasDerivAt (fun z : ℝ ↦ z - c) 1 (x 0) := (hasDerivAt_id (x 0)).sub_const c
    have hd := ((Optimization.hasDerivAt_huber zero_le_one (x 0 - c)).comp (x 0)
      hsub).comp_hasFDerivAt x
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt (x := x))
    refine hd.congr_fderiv ?_
    ext v; simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]; ring
  · have hsq : ‖(WithLp.toLp 2 ![Optimization.huberDeriv 1 (x 0 - c)] :
          EuclideanSpace ℝ (Fin 1)) -
        WithLp.toLp 2 ![Optimization.huberDeriv 1 (y 0 - c)]‖ ^ 2 ≤ ((1 : ℝ) * ‖x - y‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
        Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, one_pow, one_mul]
      have h0 := abs_huberDeriv_one_sub_le_err (x 0 - c) (y 0 - c)
      rw [sub_sub_sub_cancel_right] at h0
      simpa [sq_abs] using sq_le_sq' (abs_le.1 h0).1 (abs_le.1 h0).2
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma scaledHuber1D_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad (1 : ℝ)
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 10000 : ℝ) * Optimization.huber 1 (100 * x 0))
      (fun x ↦ WithLp.toLp 2 ![(1 / 100 : ℝ) * Optimization.huberDeriv 1 (100 * x 0)]) := by
  refine (TauCeti.hasLipschitzGrad_iff).2 ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hmul : HasDerivAt (fun z : ℝ ↦ 100 * z) 100 (x 0) := by
      simpa using (hasDerivAt_id (x 0)).const_mul 100
    have hd := (((Optimization.hasDerivAt_huber zero_le_one (100 * x 0)).comp (x 0)
      hmul).const_mul (1 / 10000 : ℝ)).comp_hasFDerivAt x
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt (x := x))
    refine hd.congr_fderiv ?_
    ext v; simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]; ring
  · have hsq : ‖(WithLp.toLp 2 ![(1 / 100 : ℝ) * Optimization.huberDeriv 1 (100 * x 0)] :
          EuclideanSpace ℝ (Fin 1)) -
        WithLp.toLp 2 ![(1 / 100 : ℝ) * Optimization.huberDeriv 1 (100 * y 0)]‖ ^ 2 ≤
        ((1 : ℝ) * ‖x - y‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
        Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, one_pow, one_mul]
      have h0 := abs_huberDeriv_one_sub_le_err (100 * x 0) (100 * y 0)
      have h1 : |(1 / 100 : ℝ) * Optimization.huberDeriv 1 (100 * x 0) -
          (1 / 100 : ℝ) * Optimization.huberDeriv 1 (100 * y 0)| ≤ |x 0 - y 0| := by
        have hfac : (1 / 100 : ℝ) * Optimization.huberDeriv 1 (100 * x 0) -
            (1 / 100 : ℝ) * Optimization.huberDeriv 1 (100 * y 0) =
            (1 / 100 : ℝ) * (Optimization.huberDeriv 1 (100 * x 0) -
              Optimization.huberDeriv 1 (100 * y 0)) := by
          ring
        have hfac2 : |100 * x 0 - 100 * y 0| = 100 * |x 0 - y 0| := by
          rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
        rw [hfac, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
        rw [hfac2] at h0
        linarith
      simpa [sq_abs] using sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma abs_gaussianSmooth_sub_le_fin1 {L : ℝ}
    {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (S₁ S₂ : Matrix (Fin 1) (Fin 1) ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    |gaussianSmooth S₁ f x - gaussianSmooth S₂ f x| ≤
      (L * (1 : ℝ) / 4) * ‖S₁ ^ 2 - S₂ ^ 2‖ := by
  have h1symm : S₁.IsSymm := by
    rw [Matrix.IsSymm]; ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  have h2symm : S₂.IsSymm := by
    rw [Matrix.IsSymm]; ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  have hord : (S₂ ^ 2 - S₁ ^ 2).PosSemidef ∨ (S₁ ^ 2 - S₂ ^ 2).PosSemidef := by
    have hdiag : ∀ A : Matrix (Fin 1) (Fin 1) ℝ, A = Matrix.diagonal ![A 0 0] := fun A ↦ by
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
    rcases le_total ((S₁ ^ 2) 0 0) ((S₂ ^ 2) 0 0) with hle | hle
    · left; rw [hdiag (S₂ ^ 2 - S₁ ^ 2)]
      exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
        rw [Subsingleton.elim i 0]
        simp only [Matrix.cons_val_zero, Matrix.sub_apply]
        exact sub_nonneg.2 hle
    · right; rw [hdiag (S₁ ^ 2 - S₂ ^ 2)]
      exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
        rw [Subsingleton.elim i 0]
        simp only [Matrix.cons_val_zero, Matrix.sub_apply]
        exact sub_nonneg.2 hle
  have hbd := abs_gaussianSmooth_sub_le_of_posSemidef h1symm h2symm hord hf x
  rw [Nat.cast_one] at hbd
  have hnorm_symm : ‖S₂ ^ 2 - S₁ ^ 2‖ = ‖S₁ ^ 2 - S₂ ^ 2‖ := norm_sub_rev _ _
  rw [hnorm_symm] at hbd
  exact hbd

private lemma fin1_hasGradientAt_and_finAvg_smooth
    {f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ}
    {gradf : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hf_smooth : ∀ k : Fin 1, TauCeti.HasLipschitzGrad 1 (f k) (gradf k)) :
    (∀ k : Fin 1, ∀ x, HasGradientAt (f k) (gradf k x) x) ∧
      TauCeti.HasLipschitzGrad 1
        (fun y ↦ (1 : ℝ)⁻¹ * ∑ k : Fin 1, f k y)
        (fun y ↦ (1 : ℝ)⁻¹ • ∑ k : Fin 1, gradf k y) := by
  refine ⟨fun k x ↦ hasGradientAt_iff_hasFDerivAt.2
    (((hf_smooth k).hasFDerivAt x).congr_fderiv (by ext v; simp)), ?_⟩
  have havg := hasLipschitzGrad_finAvg (by norm_num : 1 ≤ 1) hf_smooth
  simpa only [Nat.cast_one] using havg

end ErrataHelpers

section ConvexReversedWeightsCounterexample

private def asymmQuadScalar (t : ℝ) : ℝ :=
  if t ≤ 0 then t ^ 2 / 2 else t ^ 2 / 6

private def asymmQuadDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then t else t / 3

private lemma asymmQuadDeriv_sub_le (s t : ℝ) :
    |asymmQuadDeriv s - asymmQuadDeriv t| ≤ |s - t| := by
  dsimp only [asymmQuadDeriv]
  split_ifs with hs ht ht
  · rfl
  · rw [abs_le]; constructor <;> rw [abs_of_nonpos (by linarith)] <;> linarith
  · rw [abs_le]; constructor <;> rw [abs_of_nonneg (by linarith)] <;> linarith
  · rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith [abs_nonneg (s - t)]

private lemma hasDerivAt_asymmQuadScalar (t : ℝ) :
    HasDerivAt asymmQuadScalar (asymmQuadDeriv t) t := by
  have hL : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) y y := fun y ↦ by
    simpa using (hasDerivAt_pow 2 y).div_const 2
  have hR : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ z ^ 2 / 6) (y / 3) y := fun y ↦ by
    have h := (hasDerivAt_pow 2 y).div_const (6 : ℝ)
    have hder : ((2 : ℕ) : ℝ) * y ^ (2 - 1) / 6 = y / 3 := by norm_num; ring
    exact hder ▸ h
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : asymmQuadScalar =ᶠ[𝓝 t] fun z : ℝ ↦ z ^ 2 / 2 :=
      (eventually_lt_nhds ht).mono fun z hz ↦ by simp [asymmQuadScalar, hz.le]
    have hd_eq : asymmQuadDeriv t = t := by simp [asymmQuadDeriv, ht.le]
    rw [hd_eq]
    exact (hL t).congr_of_eventuallyEq hev
  · have h0_eq : asymmQuadScalar 0 = 0 := by simp [asymmQuadScalar]
    have hleft : HasDerivWithinAt asymmQuadScalar 0 (Iic 0) 0 := by
      have hev : asymmQuadScalar =ᶠ[𝓝[Iic 0] 0] fun z : ℝ ↦ z ^ 2 / 2 :=
        eventually_nhdsWithin_of_forall fun z hz ↦ by simp [asymmQuadScalar, mem_Iic.1 hz]
      exact (hL 0).hasDerivWithinAt.congr_of_eventuallyEq hev (by norm_num [h0_eq])
    have hright : HasDerivWithinAt asymmQuadScalar 0 (Ici 0) 0 := by
      have hev : asymmQuadScalar =ᶠ[𝓝[Ici 0] 0] fun z : ℝ ↦ z ^ 2 / 6 :=
        eventually_nhdsWithin_of_forall fun z hz ↦ by
          rcases eq_or_lt_of_le (mem_Ici.1 hz) with rfl | hgt
          · simp [asymmQuadScalar]
          · simp [asymmQuadScalar, not_le.2 hgt]
      have h0 : (0 : ℝ) / 3 = 0 := by norm_num
      exact (h0 ▸ (hR 0)).hasDerivWithinAt.congr_of_eventuallyEq hev (by norm_num [h0_eq])
    have hu := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
    simpa [asymmQuadDeriv] using hu
  · have hev : asymmQuadScalar =ᶠ[𝓝 t] fun z : ℝ ↦ z ^ 2 / 6 :=
      (eventually_gt_nhds ht).mono fun z hz ↦ by simp [asymmQuadScalar, not_le.2 hz]
    have hd_eq : asymmQuadDeriv t = t / 3 := by simp [asymmQuadDeriv, not_le.2 ht]
    rw [hd_eq]
    exact (hR t).congr_of_eventuallyEq hev

private lemma asymmQuadScalar_convex : ConvexOn ℝ univ asymmQuadScalar := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hdiff_nn : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have ha_sq : a ^ 2 * x ^ 2 ≤ a * x ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg x)
  have hb_sq : b ^ 2 * y ^ 2 ≤ b * y ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg y)
  simp only [smul_eq_mul, asymmQuadScalar]
  by_cases hxy : a * x + b * y ≤ 0 <;>
    by_cases hx : x ≤ 0 <;>
    by_cases hy : y ≤ 0 <;>
    simp only [hxy, hx, hy, ↓reduceIte]
  · linarith
  · have hyn : 0 < y := lt_of_not_ge hy
    have h1 : b * y * (a * x + b * y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb hyn.le) hxy
    have h2 : a * b * (x * y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hb) (mul_nonpos_of_nonpos_of_nonneg hx hyn.le)
    have h3 : (a * x + b * y) ^ 2 =
        a ^ 2 * x ^ 2 + b * y * (a * x + b * y) + a * b * (x * y) := by ring
    nlinarith [show 0 ≤ b * y ^ 2 by positivity]
  · have hxn : 0 < x := lt_of_not_ge hx
    have h1 : a * x * (a * x + b * y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hxn.le) hxy
    have h2 : a * b * (x * y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hb) (mul_nonpos_of_nonneg_of_nonpos hxn.le hy)
    have h3 : (a * x + b * y) ^ 2 =
        b ^ 2 * y ^ 2 + a * x * (a * x + b * y) + a * b * (x * y) := by ring
    nlinarith [show 0 ≤ a * x ^ 2 by positivity]
  · have hsum_pos : 0 < a * x + b * y := by
      have hxn : 0 < x := lt_of_not_ge hx
      have hyn : 0 < y := lt_of_not_ge hy
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have : b = 1 := by linarith
        subst this; nlinarith
      · nlinarith [mul_pos ha' hxn, mul_nonneg hb hyn.le]
    linarith
  · have : a * x + b * y ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)
    linarith
  · have hz_pos : 0 < a * x + b * y := lt_of_not_ge hxy
    have hz_le : a * x + b * y ≤ b * y := by nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hx]
    have hz_sq : (a * x + b * y) ^ 2 ≤ (b * y) ^ 2 :=
      pow_le_pow_left₀ hz_pos.le hz_le 2
    have hax : 0 ≤ a * x ^ 2 := by positivity
    nlinarith
  · have hz_pos : 0 < a * x + b * y := lt_of_not_ge hxy
    have hz_le : a * x + b * y ≤ a * x := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hb hy]
    have hz_sq : (a * x + b * y) ^ 2 ≤ (a * x) ^ 2 :=
      pow_le_pow_left₀ hz_pos.le hz_le 2
    have hby : 0 ≤ b * y ^ 2 := by positivity
    nlinarith
  · linarith

private lemma asymmQuad1D_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad (1 : ℝ)
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ asymmQuadScalar (x 0))
      (fun x ↦ WithLp.toLp 2 ![asymmQuadDeriv (x 0)]) := by
  refine (TauCeti.hasLipschitzGrad_iff).2 ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd := (hasDerivAt_asymmQuadScalar (x 0)).comp_hasFDerivAt x
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt (x := x))
    refine hd.congr_fderiv ?_
    ext v; simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]; ring
  · have hsq : ‖(WithLp.toLp 2 ![asymmQuadDeriv (x 0)] : EuclideanSpace ℝ (Fin 1)) -
        WithLp.toLp 2 ![asymmQuadDeriv (y 0)]‖ ^ 2 ≤ ((1 : ℝ) * ‖x - y‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
        Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, one_pow, one_mul]
      have h0 := asymmQuadDeriv_sub_le (x 0) (y 0)
      simpa [sq_abs] using sq_le_sq' (abs_le.1 h0).1 (abs_le.1 h0).2
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma integral_abs_mul_exp_neg_sq_fin1 :
    (19 / 20 : ℝ) < ∫ u : EuclideanSpace ℝ (Fin 1), |u 0| * Real.exp (-‖u‖ ^ 2) := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm
  have he_symm_apply : ∀ t : ℝ, e.symm t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := fun _ ↦ rfl
  have hnorm : ∀ t : ℝ, ‖e.symm t‖ = |t| := fun t ↦ by
    rw [he_symm_apply, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hcoord : ∀ t : ℝ, (e.symm t) 0 = t := fun _ ↦ rfl
  have h1d : (∫ u : EuclideanSpace ℝ (Fin 1), |u 0| * Real.exp (-‖u‖ ^ 2)) =
      ∫ t : ℝ, |t| * Real.exp (-t ^ 2) := by
    have hcomp := hmp_symm.integral_comp' (fun u : EuclideanSpace ℝ (Fin 1) ↦
      |u 0| * Real.exp (-‖u‖ ^ 2))
    rw [← hcomp]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp [hcoord t, hnorm t, sq_abs]
  rw [h1d]
  have hint_all : Integrable (fun t : ℝ ↦ |t| * Real.exp (-t ^ 2)) volume := by
    have h1 : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦ ‖u‖ * Real.exp (-‖u‖ ^ 2)) volume := by
      have h0 := integrable_gaussianSmooth_zeroOrder_of_bound (d := 1) (f := fun _ ↦ (1 : ℝ))
        measurable_const (C₀ := 1) (C₁ := 0) (C₂ := 0) (fun _ ↦ by simp) 0 0
      simpa [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm] using h0.norm
    have h2 : Integrable (fun t : ℝ ↦ ‖e.symm t‖ * Real.exp (-‖e.symm t‖ ^ 2)) volume :=
      (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).2 h1
    exact h2.congr (.of_forall fun t ↦ by simp [hnorm t, sq_abs])
  have hsplit : (∫ t : ℝ, |t| * Real.exp (-t ^ 2)) =
      (∫ t in Ioc (-2 : ℝ) 0, |t| * Real.exp (-t ^ 2)) +
        (∫ t in Ioc (0 : ℝ) 2, |t| * Real.exp (-t ^ 2)) +
        ∫ t in (Ioc (-2 : ℝ) 2)ᶜ, |t| * Real.exp (-t ^ 2) := by
    have hI : Ioc (-2 : ℝ) 0 ∪ Ioc (0 : ℝ) 2 = Ioc (-2 : ℝ) 2 :=
      Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)
    have hdisj : Disjoint (Ioc (-2 : ℝ) 0) (Ioc (0 : ℝ) 2) := Ioc_disjoint_Ioc_of_le le_rfl
    rw [← setIntegral_union hdisj measurableSet_Ioc hint_all.integrableOn hint_all.integrableOn, hI,
      integral_add_compl measurableSet_Ioc hint_all]
  have hcomp_nn : 0 ≤ ∫ t in (Ioc (-2 : ℝ) 2)ᶜ, |t| * Real.exp (-t ^ 2) :=
    setIntegral_nonneg measurableSet_Ioc.compl fun t _ ↦
      mul_nonneg (abs_nonneg t) (Real.exp_pos _).le
  have hpos_int : ∫ t in Ioc (0 : ℝ) 2, |t| * Real.exp (-t ^ 2) =
      (1 - Real.exp (-4)) / 2 := by
    have hcongr : ∫ t in Ioc (0 : ℝ) 2, |t| * Real.exp (-t ^ 2) =
        ∫ t in (0 : ℝ)..2, t * Real.exp (-t ^ 2) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [abs_of_pos ht.1]
    rw [hcongr]
    have hd : ∀ t ∈ uIcc (0 : ℝ) 2,
        HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-x ^ 2)) (t * Real.exp (-t ^ 2)) t :=
      fun t _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-(2 * t)) t := by
          convert (hasDerivAt_pow 2 t).neg using 1
          norm_num
        have h2 := (h1.exp).const_mul (-(1 / 2 : ℝ))
        convert h2 using 1; ring
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ t * Real.exp (-t ^ 2)) volume 0 2 :=
      (continuous_id.mul
        (continuous_exp.comp (continuous_neg.comp (continuous_pow 2)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint2]
    norm_num; ring
  have hneg_int : ∫ t in Ioc (-2 : ℝ) 0, |t| * Real.exp (-t ^ 2) =
      (1 - Real.exp (-4)) / 2 := by
    have hcongr : ∫ t in Ioc (-2 : ℝ) 0, |t| * Real.exp (-t ^ 2) =
        ∫ t in (-2 : ℝ)..0, (-t) * Real.exp (-t ^ 2) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 0)]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [abs_of_nonpos ht.2]
    rw [hcongr]
    have hd : ∀ t ∈ uIcc (-2 : ℝ) 0,
        HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-x ^ 2)) ((-t) * Real.exp (-t ^ 2)) t :=
      fun t _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-(2 * t)) t := by
          convert (hasDerivAt_pow 2 t).neg using 1
          norm_num
        have h2 := (h1.exp).const_mul (1 / 2 : ℝ)
        convert h2 using 1; ring
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ (-t) * Real.exp (-t ^ 2)) volume (-2) 0 :=
      ((continuous_neg).mul
        (continuous_exp.comp (continuous_neg.comp (continuous_pow 2)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint2]
    norm_num; ring
  have hexp4 : Real.exp (-4) < 1 / 20 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 4
    have hval : ∑ k ∈ Finset.range 4, (4 : ℝ) ^ k / (Nat.factorial k : ℝ) = 71 / 3 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    have h20 : (20 : ℝ) < Real.exp 4 := by linarith
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 4)]
    linarith
  rw [hsplit, hpos_int, hneg_int]
  linarith

/-- Genuine-carrier counterexample showing that the reversed switching-weight sum
`∑_{t=1}^{T-1} t * B(Σ_{T-t}, Σ_{T-t+1})` in Theorem 3.1 (`main.tex:444, 1294`) is false even
when all standing hypotheses, `lam * L ≤ 1`, and the `(2 * lam * T)⁻¹` factor hold: on `d = 1`
with `f(x) = x₀² / 2` (`x₀ ≤ 0`) and `x₀² / 6` (`x₀ > 0`), `L = 1`, `xStar = 0`, `x0 = 0`,
`lam = 1`, `T = 200`, `S t = diag(1/1000)` for `t < 199` and `S 199 = diag(1)`, and
`B S₁ S₂ = (1/4) * ‖S₁^2 - S₂^2‖`, all hypotheses hold yet `f(x_200) - f(0)` strictly exceeds the
bound with reversed switching weights. -/
theorem agsgd_convex_reversed_weights_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ if x 0 ≤ 0 then x 0 ^ 2 / 2 else x 0 ^ 2 / 6
    let gradf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 ![if x 0 ≤ 0 then x 0 else x 0 / 3]
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let x0 : EuclideanSpace ℝ (Fin 1) := 0
    let delta : ℝ := 1 / 1000
    let S : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦
      if t < 199 then Matrix.diagonal ![delta] else Matrix.diagonal ![1]
    let B : Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ → ℝ :=
      fun S₁ S₂ ↦ (1 * (1 : ℝ) / 4) * ‖S₁ ^ 2 - S₂ ^ 2‖
    let lam : ℝ := 1
    let T : ℕ := 200
    ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f gradf ∧ IsMinOn f univ xStar ∧
      0 < lam ∧ lam * 1 ≤ 1 ∧ (∀ t, (S t).IsSymm ∧ (S t).det ≠ 0) ∧
      (∀ S₁ S₂ x, |gaussianSmooth S₁ f x - gaussianSmooth S₂ f x| ≤ B S₁ S₂) ∧
      ¬ (f (agsgdIter S f lam x0 T) - f xStar ≤
        (2 * lam * T)⁻¹ * ‖x0 - xStar‖ ^ 2 +
          (T : ℝ)⁻¹ * ((1 * (1 : ℝ) / 4) * ∑ t ∈ Finset.range T, ‖S t‖ ^ 2 +
            ∑ t ∈ Finset.Ico 1 T, (t : ℝ) * B (S (T - t - 1)) (S (T - t)))) := by
  intro f gradf xStar x0 delta S B lam T
  have hf_eq : f = fun x : EuclideanSpace ℝ (Fin 1) ↦ asymmQuadScalar (x 0) := rfl
  have hg_eq : gradf = fun x : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![asymmQuadDeriv (x 0)] :=
    rfl
  have hf_smooth : TauCeti.HasLipschitzGrad 1 f gradf := asymmQuad1D_hasLipschitzGrad
  have hconv : ConvexOn ℝ univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    exact asymmQuadScalar_convex.2 (mem_univ (x 0)) (mem_univ (y 0)) ha hb hab
  have hmin : IsMinOn f univ xStar := fun x _ ↦ by
    change asymmQuadScalar (xStar 0) ≤ asymmQuadScalar (x 0)
    have h0 : asymmQuadScalar (xStar 0) = 0 := by simp [xStar, asymmQuadScalar]
    rw [h0]
    dsimp only [asymmQuadScalar]
    split_ifs <;> positivity
  have hS : ∀ t, (S t).IsSymm ∧ (S t).det ≠ 0 := fun t ↦ by
    dsimp only [S]
    split_ifs
    · exact ⟨Matrix.isSymm_diagonal _, by rw [Matrix.det_diagonal]; simp [delta]⟩
    · exact ⟨Matrix.isSymm_diagonal _, by rw [Matrix.det_diagonal]; simp⟩
  have hB : ∀ S₁ S₂ x, |gaussianSmooth S₁ f x - gaussianSmooth S₂ f x| ≤ B S₁ S₂ := by
    intro S₁ S₂ x
    have h1symm : S₁.IsSymm := by
      rw [Matrix.IsSymm]; ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
    have h2symm : S₂.IsSymm := by
      rw [Matrix.IsSymm]; ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
    have hord : (S₂ ^ 2 - S₁ ^ 2).PosSemidef ∨ (S₁ ^ 2 - S₂ ^ 2).PosSemidef := by
      have hdiag : ∀ A : Matrix (Fin 1) (Fin 1) ℝ, A = Matrix.diagonal ![A 0 0] := fun A ↦ by
        ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
      rcases le_total ((S₁ ^ 2) 0 0) ((S₂ ^ 2) 0 0) with hle | hle
      · left; rw [hdiag (S₂ ^ 2 - S₁ ^ 2)]
        exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
          rw [Subsingleton.elim i 0]
          simp only [Matrix.cons_val_zero, Matrix.sub_apply]
          exact sub_nonneg.2 hle
      · right; rw [hdiag (S₁ ^ 2 - S₂ ^ 2)]
        exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
          rw [Subsingleton.elim i 0]
          simp only [Matrix.cons_val_zero, Matrix.sub_apply]
          exact sub_nonneg.2 hle
    have hbd := abs_gaussianSmooth_sub_le_of_posSemidef h1symm h2symm hord hf_smooth x
    rw [Nat.cast_one] at hbd
    dsimp only [B]
    have hnorm_symm : ‖S₂ ^ 2 - S₁ ^ 2‖ = ‖S₁ ^ 2 - S₂ ^ 2‖ := norm_sub_rev _ _
    linarith [hnorm_symm]
  refine ⟨hconv, hf_smooth, hmin, by norm_num, by norm_num, hS, hB, ?_⟩
  intro hle
  have hxt_bd : ∀ t ≤ 199, |agsgdIter S f lam x0 t 0| ≤ 3 * delta := by
    intro t ht
    induction t with
    | zero => simp [x0, delta]
    | succ t ih =>
      have ht_lt : t < 199 := by omega
      have ih_t := ih (by omega)
      have hS_t : S t = Matrix.diagonal ![delta] := by simp [S, ht_lt]
      have hSn : ‖S t‖ = delta := by rw [hS_t, matrix_fin1_opNorm_err]; simp [delta]
      have hdiff_grad := norm_gaussianSmoothGrad_sub_le_firstOrder hf_smooth (S t)
        (agsgdIter S f lam x0 t)
      have hgrad_eq : gradient (gaussianSmooth (S t) f) (agsgdIter S f lam x0 t) =
          gaussianSmoothGrad (S t) gradf (agsgdIter S f lam x0 t) :=
        gradient_gaussianSmooth_of_hasLipschitzGrad hf_smooth (S t) _
      have hdiff0 : |gaussianSmoothGrad (S t) gradf (agsgdIter S f lam x0 t) 0 -
          asymmQuadDeriv (agsgdIter S f lam x0 t 0)| ≤ delta := by
        have hcoord := PiLp.norm_apply_le (gaussianSmoothGrad (S t) gradf (agsgdIter S f lam x0 t) -
          gradf (agsgdIter S f lam x0 t)) 0
        have hsqrt : Real.sqrt ((1 : ℝ) / 2) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
        have hdelta_nn : 0 ≤ delta := by norm_num [delta]
        have hsub0 : (gaussianSmoothGrad (S t) gradf (agsgdIter S f lam x0 t) -
            gradf (agsgdIter S f lam x0 t)) 0 =
            gaussianSmoothGrad (S t) gradf (agsgdIter S f lam x0 t) 0 -
              asymmQuadDeriv (agsgdIter S f lam x0 t 0) := rfl
        rw [hsub0, Real.norm_eq_abs] at hcoord
        have h1 : ‖gaussianSmoothGrad (S t) gradf (agsgdIter S f lam x0 t) -
            gradf (agsgdIter S f lam x0 t)‖ ≤ delta := by
          calc ‖gaussianSmoothGrad (S t) gradf (agsgdIter S f lam x0 t) -
                gradf (agsgdIter S f lam x0 t)‖
              ≤ 1 * ‖S t‖ * Real.sqrt ((1 : ℝ) / 2) := by
                simpa only [Nat.cast_one] using hdiff_grad
            _ ≤ 1 * delta * 1 := by
                rw [hSn]
                exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
            _ = delta := by ring
        exact hcoord.trans h1
      have hstep0 : agsgdIter S f lam x0 (t + 1) 0 =
          (agsgdIter S f lam x0 t 0 - asymmQuadDeriv (agsgdIter S f lam x0 t 0)) -
            (gaussianSmoothGrad (S t) gradf (agsgdIter S f lam x0 t) 0 -
              asymmQuadDeriv (agsgdIter S f lam x0 t 0)) := by
        rw [agsgdIter_succ, hgrad_eq]
        simp only [lam, one_smul, PiLp.sub_apply]
        ring
      have hres : |agsgdIter S f lam x0 t 0 - asymmQuadDeriv (agsgdIter S f lam x0 t 0)| ≤
          2 * delta := by
        set z := agsgdIter S f lam x0 t 0
        rcases le_total z 0 with hz | hz
        · have hdz : asymmQuadDeriv z = z := by simp [asymmQuadDeriv, hz]
          rw [hdz, sub_self, abs_zero]
          norm_num [delta]
        · have hdz : asymmQuadDeriv z = z / 3 := by
            dsimp only [asymmQuadDeriv]; split_ifs with h0
            · rw [le_antisymm h0 hz]; ring
            · rfl
          rw [hdz, show z - z / 3 = (2 / 3 : ℝ) * z by ring,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3), abs_of_nonneg hz]
          have hzt : z ≤ 3 * delta := (abs_le.1 ih_t).2
          have h23 : (2 / 3 : ℝ) * z ≤ 2 * delta := by
            calc (2 / 3 : ℝ) * z ≤ (2 / 3 : ℝ) * (3 * delta) :=
                  mul_le_mul_of_nonneg_left hzt (by norm_num)
              _ = 2 * delta := by ring
          exact h23
      rw [hstep0]
      linarith [abs_sub (agsgdIter S f lam x0 t 0 - asymmQuadDeriv (agsgdIter S f lam x0 t 0))
        (gaussianSmoothGrad (S t) gradf (agsgdIter S f lam x0 t) 0 -
          asymmQuadDeriv (agsgdIter S f lam x0 t 0))]
  have hx199 : |agsgdIter S f lam x0 199 0| ≤ 3 * delta := hxt_bd 199 le_rfl
  have hS199 : S 199 = Matrix.diagonal ![1] := by simp [S]
  have hgrad1_0 : gaussianSmoothGrad (Matrix.diagonal ![1]) gradf 0 0 ≤ -(19 / 120 : ℝ) := by
    have hgrad_formula : gaussianSmoothGrad (Matrix.diagonal ![1]) gradf 0 0 =
        (Real.pi : ℝ) ^ (-(1 : ℝ) / 2) *
          ∫ u : EuclideanSpace ℝ (Fin 1), Real.exp (-‖u‖ ^ 2) * asymmQuadDeriv (u 0) := by
      rw [gaussianSmoothGrad_def, Nat.cast_one, PiLp.smul_apply, smul_eq_mul]
      congr 1
      have hint_g : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦
          Real.exp (-‖u‖ ^ 2) • gradf ((0 : EuclideanSpace ℝ (Fin 1)) +
            (Matrix.diagonal ![1] : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin u)) volume := by
        have hlin : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-‖u‖ ^ 2) • u)
            volume := by
          simpa using integrable_gaussianSmooth_zeroOrder_of_bound (d := 1) (f := fun _ ↦ (1 : ℝ))
            measurable_const (C₀ := 1) (C₁ := 0) (C₂ := 0) (fun _ ↦ by simp) 0 0
        have hg_cont : Continuous gradf := hf_smooth.continuous_grad
        have hS199_cont : Continuous
            (Matrix.diagonal ![1] : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin :=
          (Matrix.diagonal ![1] :
            Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.continuous_of_finiteDimensional
        have haesm : AEStronglyMeasurable (fun u : EuclideanSpace ℝ (Fin 1) ↦
            Real.exp (-‖u‖ ^ 2) • gradf ((0 : EuclideanSpace ℝ (Fin 1)) +
              (Matrix.diagonal ![1] : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin u)) volume :=
          ((continuous_exp.comp (continuous_neg.comp (continuous_norm.pow 2))).smul
            (hg_cont.comp (continuous_const.add hS199_cont))).aestronglyMeasurable
        refine (hlin.norm).mono' haesm (.of_forall fun u ↦ ?_)
        have hder_le : ‖gradf ((0 : EuclideanSpace ℝ (Fin 1)) +
            (Matrix.diagonal ![1] : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin u)‖ ≤ ‖u‖ := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_one, Fin.sum_univ_one]
          simp only [zero_add, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
            Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, gradf,
            Matrix.cons_val_zero, one_mul]
          split_ifs
          · exact le_rfl
          · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
            linarith [abs_nonneg (u 0)]
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
          norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left hder_le (Real.exp_pos _).le
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hint_g
      simpa [gradf, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, asymmQuadDeriv] using hproj.symm
    have hsplit_der : (fun u : EuclideanSpace ℝ (Fin 1) ↦
        Real.exp (-‖u‖ ^ 2) * asymmQuadDeriv (u 0)) =
        fun u ↦ (2 / 3 : ℝ) * (Real.exp (-‖u‖ ^ 2) * u 0) -
          (1 / 3 : ℝ) * (|u 0| * Real.exp (-‖u‖ ^ 2)) := by
      ext u
      dsimp only [asymmQuadDeriv]
      split_ifs with hu
      · rw [abs_of_nonpos hu]; ring
      · rw [abs_of_pos (lt_of_not_ge hu)]; ring
    have hint_lin : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦
        Real.exp (-‖u‖ ^ 2) * u 0) volume := by
      have hid : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦
          Real.exp (-‖u‖ ^ 2) • u) volume := by
        simpa using integrable_gaussianSmooth_zeroOrder_of_bound (d := 1) (f := fun _ ↦ (1 : ℝ))
          measurable_const (C₀ := 1) (C₁ := 0) (C₂ := 0) (fun _ ↦ by simp) 0 0
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp hid
    have hlin0 : (∫ u : EuclideanSpace ℝ (Fin 1), Real.exp (-‖u‖ ^ 2) * u 0) = 0 := by
      have hid := gaussianWeight_integral_smul_id 1
      have hproj := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) hid
      have hid_int : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦
          Real.exp (-‖u‖ ^ 2) • u) volume := by
        simpa using integrable_gaussianSmooth_zeroOrder_of_bound (d := 1) (f := fun _ ↦ (1 : ℝ))
          measurable_const (C₀ := 1) (C₁ := 0) (C₂ := 0) (fun _ ↦ by simp) 0 0
      have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hid_int
      simp only [ContinuousLinearMap.map_zero] at hproj
      rw [← hcomm] at hproj
      simpa [smul_eq_mul] using hproj
    have hint_abs : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦
        |u 0| * Real.exp (-‖u‖ ^ 2)) volume := by
      have hid : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦
          Real.exp (-‖u‖ ^ 2) • u) volume := by
        simpa using integrable_gaussianSmooth_zeroOrder_of_bound (d := 1) (f := fun _ ↦ (1 : ℝ))
          measurable_const (C₀ := 1) (C₁ := 0) (C₂ := 0) (fun _ ↦ by simp) 0 0
      refine (hid.norm).mono' (by fun_prop) (.of_forall fun u ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le),
        norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, mul_comm]
    rw [hgrad_formula, hsplit_der, integral_sub (hint_lin.const_mul _) (hint_abs.const_mul _),
      integral_const_mul, integral_const_mul, hlin0, mul_zero, zero_sub]
    have hpi_inv : (1 / 2 : ℝ) < (Real.pi : ℝ) ^ (-(1 : ℝ) / 2) := by
      have hlt : Real.sqrt Real.pi < 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_four])
      have hinv : (1 / 2 : ℝ) < (Real.sqrt Real.pi)⁻¹ := by
        rw [one_div]
        exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2) (Real.sqrt_pos.2 Real.pi_pos)).2 hlt
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg Real.pi_pos.le] at hinv
      exact hinv.trans_eq (by ring_nf)
    have hint_lt := integral_abs_mul_exp_neg_sq_fin1
    nlinarith [mul_pos (by positivity : (0 : ℝ) < (Real.pi : ℝ) ^ (-(1 : ℝ) / 2))
      (by linarith : (0 : ℝ) < 1 / 3 * ∫ u : EuclideanSpace ℝ (Fin 1),
        |u 0| * Real.exp (-‖u‖ ^ 2))]
  have hS1_smooth := gaussianSmooth_hasLipschitzGrad hf_smooth (Matrix.diagonal ![1])
  have hlip199 : |gaussianSmoothGrad (Matrix.diagonal ![1]) gradf (agsgdIter S f lam x0 199) 0 -
      gaussianSmoothGrad (Matrix.diagonal ![1]) gradf 0 0| ≤ 3 * delta := by
    have hgen : ∀ y : EuclideanSpace ℝ (Fin 1), |y 0| ≤ 3 * delta →
        |gaussianSmoothGrad (Matrix.diagonal ![1]) gradf y 0 -
          gaussianSmoothGrad (Matrix.diagonal ![1]) gradf 0 0| ≤ 3 * delta := by
      intro y hy
      have h1 := hS1_smooth.lipschitz y 0
      have h0 : ‖y - 0‖ ≤ 3 * delta := by
        rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simpa only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] using hy
      have h2 := PiLp.norm_apply_le (gaussianSmoothGrad (Matrix.diagonal ![1]) gradf y -
        gaussianSmoothGrad (Matrix.diagonal ![1]) gradf 0) 0
      rw [Real.norm_eq_abs] at h2
      have h2' : |gaussianSmoothGrad (Matrix.diagonal ![1]) gradf y 0 -
          gaussianSmoothGrad (Matrix.diagonal ![1]) gradf 0 0| ≤
          ‖gaussianSmoothGrad (Matrix.diagonal ![1]) gradf y -
            gaussianSmoothGrad (Matrix.diagonal ![1]) gradf 0‖ := h2
      exact h2'.trans (h1.trans (by rw [one_mul]; exact h0))
    set x199 := agsgdIter S f lam x0 199
    exact hgen x199 hx199
  have hx200_ge : (19 / 120 : ℝ) - 6 * delta ≤ agsgdIter S f lam x0 200 0 := by
    have hgrad_eq : gradient (gaussianSmooth (S 199) f) (agsgdIter S f lam x0 199) =
        gaussianSmoothGrad (Matrix.diagonal ![1]) gradf (agsgdIter S f lam x0 199) := by
      rw [hS199]
      exact gradient_gaussianSmooth_of_hasLipschitzGrad hf_smooth _ _
    have hsub : (agsgdIter S f lam x0 199 -
          lam • gaussianSmoothGrad (Matrix.diagonal ![1]) gradf (agsgdIter S f lam x0 199)) 0 =
        agsgdIter S f lam x0 199 0 -
          gaussianSmoothGrad (Matrix.diagonal ![1]) gradf (agsgdIter S f lam x0 199) 0 := by
      simp only [lam, one_smul, PiLp.sub_apply]
    rw [show (200 : ℕ) = 199 + 1 from rfl, agsgdIter_succ, hgrad_eq, hsub]
    have hx_lo : -(3 * delta) ≤ agsgdIter S f lam x0 199 0 := (abs_le.1 hx199).1
    have hg_hi : gaussianSmoothGrad (Matrix.diagonal ![1]) gradf
        (agsgdIter S f lam x0 199) 0 -
        gaussianSmoothGrad (Matrix.diagonal ![1]) gradf 0 0 ≤ 3 * delta := (abs_le.1 hlip199).2
    have hg199 : gaussianSmoothGrad (Matrix.diagonal ![1]) gradf (agsgdIter S f lam x0 199) 0 ≤
        -(19 / 120 : ℝ) + 3 * delta :=
      (add_le_add hg_hi hgrad1_0).trans_eq' (by ring) |>.trans_eq (add_comm _ _)
    exact (sub_le_sub hx_lo hg199).trans_eq' (by ring)
  have hf200 : (3 / 800 : ℝ) ≤ f (agsgdIter S f lam x0 T) - f xStar := by
    have hfxStar : f xStar = 0 := by simp [f, xStar]
    have hx200_pos : (0 : ℝ) < agsgdIter S f lam x0 200 0 := by
      have h0 : (0 : ℝ) < 19 / 120 - 6 * delta := by norm_num [delta]
      linarith
    have hf_pos : ∀ y : EuclideanSpace ℝ (Fin 1), 0 < y 0 → f y = y 0 ^ 2 / 6 := by
      intro y hy
      dsimp only [f]
      split_ifs with h
      · exact absurd h (not_le.2 hy)
      · rfl
    have hf200_eq : f (agsgdIter S f lam x0 200) = agsgdIter S f lam x0 200 0 ^ 2 / 6 :=
      hf_pos _ hx200_pos
    have hx_low : (15 / 100 : ℝ) ≤ agsgdIter S f lam x0 200 0 := by
      have hnum : (15 / 100 : ℝ) ≤ 19 / 120 - 6 * delta := by norm_num [delta]
      linarith
    have hsq : (15 / 100 : ℝ) ^ 2 ≤ agsgdIter S f lam x0 200 0 ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hx_low 2
    change (3 / 800 : ℝ) ≤ f (agsgdIter S f lam x0 200) - f xStar
    rw [hfxStar, sub_zero, hf200_eq]
    linarith
  have hS_norm_sum : ∑ t ∈ Finset.range T, ‖S t‖ ^ 2 = 199 * delta ^ 2 + 1 := by
    rw [show T = 199 + 1 from rfl, Finset.sum_range_succ]
    have hpre : ∑ t ∈ Finset.range 199, ‖S t‖ ^ 2 = ∑ _t ∈ Finset.range 199, delta ^ 2 := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht_lt : t < 199 := Finset.mem_range.1 ht
      have hSt : S t = Matrix.diagonal ![delta] := by simp [S, ht_lt]
      rw [hSt, matrix_fin1_opNorm_err]; simp [delta]
    rw [hpre, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hS199, matrix_fin1_opNorm_err]
    simp [delta]
  have hB_rev_sum : ∑ t ∈ Finset.Ico 1 T, (t : ℝ) * B (S (T - t - 1)) (S (T - t)) ≤ 1 / 4 := by
    have hsplit : Finset.Ico 1 T = insert 1 (Finset.Ico 2 T) := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail0 : ∑ t ∈ Finset.Ico 2 T, (t : ℝ) * B (S (T - t - 1)) (S (T - t)) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have ht2 : 2 ≤ t ∧ t < 200 := Finset.mem_Ico.1 ht
      have h1 : T - t - 1 < 199 := by omega
      have h2 : T - t < 199 := by omega
      have hS1 : S (T - t - 1) = Matrix.diagonal ![delta] := by simp [S, h1]
      have hS2 : S (T - t) = Matrix.diagonal ![delta] := by simp [S, h2]
      rw [hS1, hS2]
      simp [B]
    have hterm1 : ((1 : ℕ) : ℝ) * B (S (T - 1 - 1)) (S (T - 1)) =
        (1 / 4 : ℝ) * (1 - delta ^ 2) := by
      have h1 : S (T - 1 - 1) = Matrix.diagonal ![delta] := by simp [S, T]
      have h2 : S (T - 1) = Matrix.diagonal ![1] := by simp [S, T]
      rw [h1, h2, Nat.cast_one, one_mul]
      dsimp only [B]
      rw [one_mul, matrix_fin1_opNorm_err]
      have hsub00 : (Matrix.diagonal ![delta] ^ 2 - Matrix.diagonal ![1] ^ 2 :
          Matrix (Fin 1) (Fin 1) ℝ) 0 0 = delta ^ 2 - 1 := by
        simp [sq]
      rw [hsub00, abs_of_nonpos (by norm_num [delta] : delta ^ 2 - 1 ≤ 0)]
      ring
    rw [htail0, add_zero, hterm1]
    norm_num [delta]
  have hx0_norm : ‖x0 - xStar‖ ^ 2 = 0 := by simp [x0, xStar]
  have hlamT : (2 * lam * (T : ℝ))⁻¹ = 1 / 400 := by norm_num [lam, T]
  have hTinv : (T : ℝ)⁻¹ = 1 / 200 := by norm_num [T]
  have hSn_val : 199 * delta ^ 2 + 1 = 1000199 / 1000000 := by norm_num [delta]
  rw [hx0_norm, hS_norm_sum, hlamT, hTinv, hSn_val] at hle
  linarith [hB_rev_sum]

end ConvexReversedWeightsCounterexample

section AdamErrataCounterexamples

/-- Genuine-carrier counterexample refuting the subtracted `- ∑ B` sign in `C_1` of the
finite-horizon AGS-Adam bound: on `d = 1`, `K = 2` with `f k x = Optimization.huber 1 (x 0)`
(`L = 1`, `M = 1`, `fStar = 0`), `x0 = 0`, `S t = diag(2)`, `B S₁ S₂ = (1/4) * ‖S₁^2 - S₂^2‖`,
`B_tilde S₁ S₂ = ‖S₁ - S₂‖ * √(1 / 2)`, `eps = 1`, `beta t = 1/2`, `theta t = 9999/10000`,
`alpha t = eta t = 1/100`, `M_tilde = 1 > 0`, and `T = 1`, all standing hypotheses hold (including
`Summable (fun t ↦ B (S0 (t + 1)) (S0 t))` since `B (S0 (t + 1)) (S0 t) = 0` for `t ≥ 1`) yet
the RHS with `- B` is strictly negative while `𝔼[‖∇ f_{S 0}(x₀)‖^2] ≥ 0`. -/
theorem agsadam_c1_sign_counterexample :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ Optimization.huber 1 (x 0)
    let gradf : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ WithLp.toLp 2 ![Optimization.huberDeriv 1 (x 0)]
    let x0 : EuclideanSpace ℝ (Fin 1) := 0
    let S : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.diagonal ![2]
    let S0 : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
    let beta : ℕ → ℝ := fun _ ↦ 1 / 2
    let theta : ℕ → ℝ := fun _ ↦ 9999 / 10000
    let eta : ℕ → ℝ := fun _ ↦ 1 / 100
    let alpha : ℕ → ℝ := fun _ ↦ 1 / 100
    let eps : ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ → ℝ :=
      fun S₁ S₂ ↦ (1 / 4 : ℝ) * ‖S₁ ^ 2 - S₂ ^ 2‖
    let B_tilde : Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ → ℝ :=
      fun S₁ S₂ ↦ 1 * ‖S₁ - S₂‖ * Real.sqrt ((1 : ℝ) / 2)
    let fBar := fun y ↦ (2 : ℝ)⁻¹ * ∑ k : Fin 2, f k y
    let gradfBar := fun y ↦ (2 : ℝ)⁻¹ • ∑ k : Fin 2, gradf k y
    let C1_paper := (Real.sqrt (1 ^ 2 + eps) / (1 - (1 / 2 : ℝ))) *
      ((fBar x0 - 0) - ∑ t ∈ Finset.range 1, B (S0 (t + 1)) (S0 t))
    let C2 := (Real.sqrt (1 : ℝ) * (1 : ℝ) ^ 4 * 1 * Real.sqrt (1 ^ 2 + eps)) /
      (eps ^ ((3 : ℝ) / 2) * 1 * (1 - (1 / 2 : ℝ)) ^ 2)
    let C3_paper := ((1 : ℝ) ^ 2 * 1 * 1 ^ 2 * (2 + 1) * Real.sqrt (1 ^ 2 + eps)) /
      (eps * 1 ^ 2 * (1 - (1 / 2 : ℝ)) ^ 2)
    (∀ k : Fin 2, ∀ x, HasGradientAt (f k) (gradf k x) x) ∧
      TauCeti.HasLipschitzGrad 1 fBar gradfBar ∧
      (∀ x, (0 : ℝ) ≤ fBar x) ∧ (∀ k x, ‖gradf k x‖ ≤ 1) ∧
      (∀ t, (S t).IsSymm ∧ (S t).PosDef) ∧
      (∀ t, 0 ≤ beta t ∧ beta t ≤ (1 / 2 : ℝ)) ∧
      (∀ t, 0 < theta t ∧ theta t < 1) ∧ (∀ t, 0 < eta t) ∧
      Antitone alpha ∧ (∀ t, 1 * alpha t ≤ eta t ∧ eta t ≤ 1 * alpha t) ∧
      (∀ s t x, |gaussianSmooth (S0 s) fBar x - gaussianSmooth (S0 t) fBar x| ≤
        B (S0 s) (S0 t)) ∧
      Summable (fun t ↦ B (S0 (t + 1)) (S0 t)) ∧
      (∀ S₁ S₂ x, ‖gaussianSmoothGrad S₁ gradfBar x - gaussianSmoothGrad S₂ gradfBar x‖ ≤
        B_tilde S₁ S₂) ∧
      (∀ t, B_tilde (S (t + 1)) (S t) ≤ 1 * eta t) ∧
      ¬ (∃ t < 1,
          ∫ ω, ‖gaussianSmoothGrad (S t) gradfBar
              (agsadamIter S f beta theta eps eta x0 ω t).x‖ ^ 2
              ∂(unifSampleMeasure 2 (by norm_num)) ≤
            (C1_paper + C2 * ∑ t ∈ Finset.range 1, eta t * (1 - theta t) +
              C3_paper * ∑ t ∈ Finset.range 1, eta t ^ 2) / ∑ t ∈ Finset.range 1, eta t) := by
  intro f gradf x0 S S0 beta theta eta alpha eps B B_tilde fBar gradfBar C1_paper C2 C3_paper
  have hf_smooth : ∀ k : Fin 2, TauCeti.HasLipschitzGrad 1 (f k) (gradf k) :=
    fun _ ↦ huber1D_one_err_hasLipschitzGrad
  have hf : ∀ k : Fin 2, ∀ x, HasGradientAt (f k) (gradf k x) x := fun k x ↦
    hasGradientAt_iff_hasFDerivAt.2 (((hf_smooth k).hasFDerivAt x).congr_fderiv (by ext v; simp))
  have hfBar : TauCeti.HasLipschitzGrad 1 fBar gradfBar :=
    hasLipschitzGrad_finAvg (by norm_num : 1 ≤ 2) hf_smooth
  have hmin : ∀ x, (0 : ℝ) ≤ fBar x := fun x ↦ by
    dsimp only [fBar, f]
    rw [Fin.sum_univ_two]
    linarith [Optimization.huber_nonneg zero_le_one (x 0)]
  have hM : ∀ k x, ‖gradf k x‖ ≤ 1 := fun k x ↦ by
    rw [EuclideanSpace.norm_eq]
    simp only [gradf, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Real.sqrt_sq_eq_abs]
    exact abs_huberDeriv_one_le_err (x 0)
  have hS : ∀ t, (S t).IsSymm ∧ (S t).PosDef := fun _ ↦
    ⟨Matrix.isSymm_diagonal _,
      Matrix.posDef_diagonal_iff.2 fun i ↦ by rw [Subsingleton.elim i 0]; norm_num⟩
  have hB : ∀ s t x, |gaussianSmooth (S0 s) fBar x - gaussianSmooth (S0 t) fBar x| ≤
      B (S0 s) (S0 t) := fun s t x ↦
    (abs_gaussianSmooth_sub_le_fin1 hfBar (S0 s) (S0 t) x).trans_eq
      (by dsimp only [B]; ring)
  have hB_sum : Summable (fun t ↦ B (S0 (t + 1)) (S0 t)) := by
    rw [← summable_nat_add_iff 1]
    have hzero : (fun t : ℕ ↦ B (S0 (t + 1 + 1)) (S0 (t + 1))) = fun _ ↦ 0 := by
      ext t
      have h1 : S0 (t + 1 + 1) = Matrix.diagonal ![2] := rfl
      have h2 : S0 (t + 1) = Matrix.diagonal ![2] := rfl
      simp [B, h1, h2]
    rw [hzero]
    exact summable_zero
  have hB_tilde : ∀ S₁ S₂ x,
      ‖gaussianSmoothGrad S₁ gradfBar x - gaussianSmoothGrad S₂ gradfBar x‖ ≤ B_tilde S₁ S₂ :=
    fun S₁ S₂ x ↦
      (norm_gaussianSmoothGrad_sub_gaussianSmoothGrad_le_firstOrder hfBar S₁ S₂ x).trans_eq
        (by dsimp only [B_tilde]; rw [Nat.cast_one])
  have hB_tilde_le : ∀ t, B_tilde (S (t + 1)) (S t) ≤ 1 * eta t := fun _ ↦ by
    dsimp only [B_tilde, S, eta]
    simp only [sub_self, norm_zero, mul_zero, zero_mul, one_mul]
    norm_num
  refine ⟨hf, hfBar, hmin, hM, hS, fun _ ↦ ⟨by norm_num, le_rfl⟩,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num, fun _ _ _ ↦ le_rfl,
    fun _ ↦ ⟨by norm_num [alpha, eta], by norm_num [alpha, eta]⟩, hB, hB_sum, hB_tilde,
    hB_tilde_le, ?_⟩
  rintro ⟨t, _, hle⟩
  have hlhs_nn : 0 ≤ ∫ ω, ‖gaussianSmoothGrad (S t) gradfBar
      (agsadamIter S f beta theta eps eta x0 ω t).x‖ ^ 2
      ∂(unifSampleMeasure 2 (by norm_num)) := integral_nonneg fun _ ↦ sq_nonneg _
  have hfBar0 : fBar x0 = 0 := by
    dsimp only [fBar, f, x0]
    rw [Fin.sum_univ_two]
    simp
  have hB10 : B (S0 1) (S0 0) = 1 := by
    have hsq : S0 1 ^ 2 - S0 0 ^ 2 = Matrix.diagonal ![4] := by
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [S0, S, sq]; norm_num
    have hnorm : ‖S0 1 ^ 2 - S0 0 ^ 2‖ = 4 := by
      rw [hsq, matrix_fin1_opNorm_err]; simp
    dsimp only [B]
    rw [hnorm]
    norm_num
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
    refine ⟨by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two, ?_⟩
    have h4 : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt zero_le_two (by norm_num)
    have h4_eq : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rwa [h4_eq] at h4
  rw [Finset.sum_range_one, Finset.sum_range_one, Finset.sum_range_one] at hle
  have hc1_neg : C1_paper < -2 := by
    dsimp only [C1_paper, eps]
    rw [Finset.sum_range_one, hfBar0, hB10, show (1 : ℝ) ^ 2 + 1 = 2 by norm_num]
    norm_num
    linarith [hsqrt2.1]
  have hc23_small : C2 * (eta 0 * (1 - theta 0)) + C3_paper * eta 0 ^ 2 < 1 := by
    dsimp only [C2, C3_paper, theta, eta, eps]
    have hrew : Real.sqrt (1 ^ 2 + 1) = Real.sqrt 2 := by norm_num
    rw [hrew]
    norm_num
    nlinarith [hsqrt2.2]
  have hrhs_neg : (C1_paper + C2 * (eta 0 * (1 - theta 0)) + C3_paper * eta 0 ^ 2) / eta 0 < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by dsimp only [eta]; norm_num)
  linarith

/-- Counterexample showing Lemma D.1 (`main.tex:1605-1628`) is false
under its stated hypothesis `𝔼[‖∇ f_k‖²] ≤ M` (`M = 10⁻⁴`) instead of `‖∇ f_k(x)‖ ≤ M`: on
`d = 1`, `K = 1` with `f_0(x) = 10⁻⁴ * Optimization.huber 1 (100 * x₀)` (`‖∇ f_0‖ ≤ 10⁻²`, so
`𝔼[‖∇ f_0‖²] ≤ 10⁻⁴ = M`), `x₀ = 1/50`, `S t = diag(1/10000)`, `beta t = 0`, `theta t = 1/2`,
and `eps = 10⁻⁸`, we have `agsadamTheta ... 1 < agsadamD ... 0` (`t = 0`) and
`agsadamTheta ... 2 < agsadamD ... 1` (`t = 1`). -/
theorem agsadam_lemma19_M_sq_counterexample :
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ x ↦ (1 / 10000 : ℝ) * Optimization.huber 1 (100 * x 0)
    let gradf : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ WithLp.toLp 2 ![(1 / 100 : ℝ) * Optimization.huberDeriv 1 (100 * x 0)]
    let fBar := fun y ↦ (1 : ℝ)⁻¹ * ∑ k : Fin 1, f k y
    let gradfBar := fun y ↦ (1 : ℝ)⁻¹ • ∑ k : Fin 1, gradf k y
    let M : ℝ := 1 / 10000
    let eps : ℝ := 1 / 100000000
    let x0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 50)
    let S : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.diagonal ![1 / 10000]
    let beta : ℕ → ℝ := fun _ ↦ 0
    let theta : ℕ → ℝ := fun _ ↦ 1 / 2
    let eta : ℕ → ℝ := fun _ ↦ 1 / 100
    (∀ k : Fin 1, ∀ x, HasGradientAt (f k) (gradf k x) x) ∧
      TauCeti.HasLipschitzGrad 1 fBar gradfBar ∧
      (∀ x, (1 : ℝ)⁻¹ * ∑ k : Fin 1, ‖gradf k x‖ ^ 2 ≤ M) ∧
      ¬ (agsadamD (by norm_num : 1 ≤ 1) 1 M S f gradf beta theta eps eta x0 0 ≤
          agsadamTheta (by norm_num : 1 ≤ 1) S f gradf beta theta eps eta x0 1) ∧
      ¬ (agsadamD (by norm_num : 1 ≤ 1) 1 M S f gradf beta theta eps eta x0 1 ≤
          agsadamTheta (by norm_num : 1 ≤ 1) S f gradf beta theta eps eta x0 2) := by
  intro f gradf fBar gradfBar M eps x0 S beta theta eta
  have hf_smooth : ∀ k : Fin 1, TauCeti.HasLipschitzGrad 1 (f k) (gradf k) :=
    fun _ ↦ scaledHuber1D_hasLipschitzGrad
  obtain ⟨hf, hfBar⟩ := fin1_hasGradientAt_and_finAvg_smooth hf_smooth
  change TauCeti.HasLipschitzGrad 1 fBar gradfBar at hfBar
  have hM_sq : ∀ x, (1 : ℝ)⁻¹ * ∑ k : Fin 1, ‖gradf k x‖ ^ 2 ≤ M := fun x ↦ by
    rw [Fin.sum_univ_one, EuclideanSpace.norm_sq_eq]
    simp only [gradf, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, inv_one, one_mul]
    have h0 : Optimization.huberDeriv 1 (100 * x 0) ^ 2 ≤ 1 := by
      simpa [sq_abs] using sq_le_sq' (abs_le.1 (abs_huberDeriv_one_le_err _)).1
        (abs_le.1 (abs_huberDeriv_one_le_err _)).2
    dsimp only [M]
    nlinarith
  set g : ℝ := gaussianSmoothGrad (S 0) gradfBar x0 0
  have hx0_coord : x0 0 = 1 / 50 := by simp [x0]
  have hgradBar_x0 : gradfBar x0 0 = 1 / 100 := by
    dsimp only [gradfBar, gradf]
    simp only [inv_one, one_smul, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.cons_val_zero, hx0_coord]
    rw [show (100 : ℝ) * (1 / 50) = 2 by norm_num,
      Optimization.huberDeriv_of_le zero_le_one (by norm_num : (1 : ℝ) ≤ 2)]
    norm_num
  have hg_approx : |g - 1 / 100| ≤ 1 / 10000 := by
    have h1 := norm_gaussianSmoothGrad_sub_le_firstOrder hfBar (S 0) x0
    have hSn : ‖S 0‖ = 1 / 10000 := by rw [matrix_fin1_opNorm_err]; simp [S]
    have hsqrt : Real.sqrt ((1 : ℝ) / 2) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
    have hcoord := PiLp.norm_apply_le (gaussianSmoothGrad (S 0) gradfBar x0 - gradfBar x0) 0
    rw [Nat.cast_one, hSn] at h1
    rw [Real.norm_eq_abs] at hcoord
    change |g - gradfBar x0 0| ≤ _ at hcoord
    rw [hgradBar_x0] at hcoord
    nlinarith
  have hg_pos : (99 / 10000 : ℝ) ≤ g := by linarith [(abs_le.1 hg_approx).1]
  have hg_le : g ≤ 101 / 10000 := by linarith [(abs_le.1 hg_approx).2]
  have hf0_grad_all : ∀ y, gradient (gaussianSmooth (S 0) (f 0)) y =
      gaussianSmoothGrad (S 0) gradfBar y := fun y ↦ by
    have hg_0 := gradient_gaussianSmooth_of_hasLipschitzGrad (hf_smooth 0) (S 0) y
    have heq_g : gradf 0 = gradfBar := by ext z i; simp [gradfBar]
    rwa [heq_g] at hg_0
  have hgrad_rew : (fun y ↦ ((1 : ℕ) : ℝ)⁻¹ • ∑ k : Fin 1, gradf k y) = gradfBar := by
    ext y i; simp [gradfBar]
  have hm1_all : ∀ ω : ℕ → Fin 1,
      (agsadamIter S f beta theta eps eta x0 ω 1).m =
        gaussianSmoothGrad (S 0) gradfBar x0 := fun ω ↦ by
    have hω0 : ω 0 = 0 := Subsingleton.elim (ω 0) 0
    rw [agsadamIter_succ_m, agsadamIter_zero_m, agsadamIter_zero_x]
    simp [beta, hω0, hf0_grad_all]
  have hv1_all : ∀ ω : ℕ → Fin 1,
      (agsadamIter S f beta theta eps eta x0 ω 1).v 0 = 1 / 2 * g ^ 2 := fun ω ↦ by
    have hω0 : ω 0 = 0 := Subsingleton.elim (ω 0) 0
    rw [agsadamIter_succ_v, agsadamIter_zero_v, agsadamIter_zero_x]
    simp only [theta, hω0, hf0_grad_all, PiLp.zero_apply, mul_zero, zero_add]
    dsimp only [g]
    ring
  have hden_ub : Real.sqrt (M ^ 2 + eps) < 3 / 20000 := by
    have hsq : M ^ 2 + eps < (3 / 20000 : ℝ) ^ 2 := by norm_num [M, eps]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 20000)]
    exact Real.sqrt_lt_sqrt (by positivity) hsq
  have hinv_lb : (20000 / 3 : ℝ) < 1 / Real.sqrt (M ^ 2 + eps) := by
    have hinv0 := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 3 / 20000)
      (Real.sqrt_pos.2 (by positivity))).2 hden_ub
    rw [one_div]
    linarith [show (20000 / 3 : ℝ) = (3 / 20000 : ℝ)⁻¹ by norm_num]
  have heps_rpow : eps ^ ((3 : ℝ) / 2) = (1 / 1000000000000 : ℝ) := by
    rw [show eps = (1 / 10000 : ℝ) ^ (2 : ℕ) by norm_num [eps],
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hterm2_eq : (M ^ 4 / eps ^ ((3 : ℝ) / 2)) * (1 / 2 : ℝ) = 1 / 20000 := by
    rw [heps_rpow]; norm_num [M]
  refine ⟨hf, hfBar, hM_sq, ?_, ?_⟩
  · intro hle
    have htheta_eq : agsadamTheta (by norm_num : 1 ≤ 1) S f gradf beta theta eps eta x0 1 =
        g ^ 2 / Real.sqrt (1 / 2 * g ^ 2 + eps) := by
      rw [agsadamTheta_succ]
      have hconst : ∀ ω : ℕ → Fin 1,
          ⟪gaussianSmoothGrad (S 0) gradfBar (agsadamIter S f beta theta eps eta x0 ω 0).x,
            adamDir (agsadamIter S f beta theta eps eta x0 ω 1).m
              (agsadamIter S f beta theta eps eta x0 ω 1).v eps⟫ =
          g ^ 2 / Real.sqrt (1 / 2 * g ^ 2 + eps) := fun ω ↦ by
        rw [agsadamIter_zero_x, PiLp.inner_apply, Fin.sum_univ_one]
        simp only [RCLike.inner_apply, conj_trivial, adamDir_apply, hm1_all, hv1_all]
        change (g / Real.sqrt (1 / 2 * g ^ 2 + eps)) * g = g ^ 2 / Real.sqrt (1 / 2 * g ^ 2 + eps)
        ring
      have heq_int : ∫ ω, ⟪gaussianSmoothGrad (S 0) gradfBar
            (agsadamIter S f beta theta eps eta x0 ω 0).x,
          adamDir (agsadamIter S f beta theta eps eta x0 ω (0 + 1)).m
            (agsadamIter S f beta theta eps eta x0 ω (0 + 1)).v eps⟫
          ∂unifSampleMeasure 1 (by norm_num) =
          ∫ ω, (g ^ 2 / Real.sqrt (1 / 2 * g ^ 2 + eps)) ∂unifSampleMeasure 1 (by norm_num) :=
        integral_congr_ae (.of_forall hconst)
      rw [hgrad_rew, heq_int, integral_const, probReal_univ, one_smul]
    have hD_eq : agsadamD (by norm_num : 1 ≤ 1) 1 M S f gradf beta theta eps eta x0 0 =
        (1 / Real.sqrt (M ^ 2 + eps)) * g ^ 2 -
          (M ^ 4 / eps ^ ((3 : ℝ) / 2)) * (1 / 2 : ℝ) := by
      rw [agsadamD_def]
      have hnorm_eq : (∫ ω, ‖gaussianSmoothGrad (S 0) gradfBar
          (agsadamIter S f beta theta eps eta x0 ω 0).x‖ ^ 2
          ∂unifSampleMeasure 1 (by norm_num)) = g ^ 2 := by
        have hconst : ∀ ω : ℕ → Fin 1,
            ‖gaussianSmoothGrad (S 0) gradfBar (agsadamIter S f beta theta eps eta x0 ω 0).x‖ ^ 2 =
              g ^ 2 := fun ω ↦ by
          rw [agsadamIter_zero_x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
          simp [g, Real.norm_eq_abs, sq_abs]
        rw [integral_congr_ae (.of_forall hconst), integral_const, probReal_univ, one_smul]
      simp only [↓reduceIte, mul_zero, zero_mul, sub_zero, Nat.cast_one, Real.sqrt_one, one_mul,
        beta, theta]
      rw [hnorm_eq]
      ring
    rw [htheta_eq, hD_eq] at hle
    have htheta_ub : g ^ 2 / Real.sqrt (1 / 2 * g ^ 2 + eps) < 1 / 50 := by
      have hden : (6 / 1000 : ℝ) < Real.sqrt (1 / 2 * g ^ 2 + eps) := by
        have hsq : (6 / 1000 : ℝ) ^ 2 < 1 / 2 * g ^ 2 + eps := by nlinarith [sq_nonneg g]
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6 / 1000)]
        exact Real.sqrt_lt_sqrt (by norm_num) hsq
      have hnum : g ^ 2 < (1 / 50 : ℝ) * (6 / 1000 : ℝ) := by nlinarith
      exact (div_lt_iff₀ (by positivity)).2 (hnum.trans (mul_lt_mul_of_pos_left hden (by norm_num)))
    have hD_lb : (1 / 2 : ℝ) <
        (1 / Real.sqrt (M ^ 2 + eps)) * g ^ 2 - (M ^ 4 / eps ^ ((3 : ℝ) / 2)) * (1 / 2 : ℝ) := by
      have hg2 : (98 / 1000000 : ℝ) < g ^ 2 := by nlinarith
      have hterm1 : (3 / 5 : ℝ) < (1 / Real.sqrt (M ^ 2 + eps)) * g ^ 2 := by nlinarith
      linarith
    linarith
  · intro hle
    let x1 : EuclideanSpace ℝ (Fin 1) := (agsadamIter S f beta theta eps eta x0 (fun _ ↦ 0) 1).x
    have hx1_all : ∀ ω : ℕ → Fin 1, (agsadamIter S f beta theta eps eta x0 ω 1).x = x1 :=
      fun ω ↦ by
        have hω0 : ω 0 = 0 := Subsingleton.elim (ω 0) 0
        dsimp only [x1]
        rw [agsadamIter_succ_x, agsadamIter_succ_x, hm1_all ω, hm1_all _,
          agsadamIter_succ_v, agsadamIter_succ_v]
        simp only [agsadamIter_zero_x, agsadamIter_zero_v, hω0]
    have hx1_coord : x1 0 = 1 / 50 - (1 / 100) * (g / Real.sqrt (1 / 2 * g ^ 2 + eps)) := by
      dsimp only [x1]
      rw [agsadamIter_succ_x, agsadamIter_zero_x, hm1_all _]
      simp only [eta, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, adamDir_apply, hv1_all _]
      rw [hx0_coord]
    have hr_ub : g / Real.sqrt (1 / 2 * g ^ 2 + eps) < 3 / 2 := by
      have hden_pos : 0 < Real.sqrt (1 / 2 * g ^ 2 + eps) := Real.sqrt_pos.2 (by positivity)
      have heps_pos : (0 : ℝ) < eps := by norm_num [eps]
      have hsq : g ^ 2 < ((3 / 2 : ℝ) * Real.sqrt (1 / 2 * g ^ 2 + eps)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith only [hg_pos, heps_pos]
      rw [div_lt_iff₀ hden_pos]
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have hr_lb : (13 / 10 : ℝ) < g / Real.sqrt (1 / 2 * g ^ 2 + eps) := by
      have hden_pos : 0 < Real.sqrt (1 / 2 * g ^ 2 + eps) := Real.sqrt_pos.2 (by positivity)
      have heps_eq : eps = 1 / 100000000 := rfl
      have hsq : ((13 / 10 : ℝ) * Real.sqrt (1 / 2 * g ^ 2 + eps)) ^ 2 < g ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), heps_eq]
        nlinarith only [hg_pos, hg_le]
      rw [lt_div_iff₀ hden_pos]
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have hx1_lo : (1 / 200 : ℝ) < x1 0 := by linarith only [hx1_coord, hr_ub]
    have hx1_hi : x1 0 < 7 / 1000 := by linarith only [hx1_coord, hr_lb]
    have hgradBar_x1 : gradfBar x1 0 = x1 0 := by
      dsimp only [gradfBar, gradf]
      simp only [inv_one, one_smul, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.cons_val_zero]
      rw [Optimization.huberDeriv_of_abs_le (abs_le.2 ⟨by linarith only [hx1_lo],
        by linarith only [hx1_hi]⟩)]
      ring
    set g1 : ℝ := gaussianSmoothGrad (S 1) gradfBar x1 0
    have hg1_approx : |g1 - x1 0| ≤ 1 / 10000 := by
      have h1 := norm_gaussianSmoothGrad_sub_le_firstOrder hfBar (S 1) x1
      have hSn : ‖S 1‖ = 1 / 10000 := by rw [matrix_fin1_opNorm_err]; simp [S]
      have hsqrt : Real.sqrt ((1 : ℝ) / 2) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
      have hcoord := PiLp.norm_apply_le (gaussianSmoothGrad (S 1) gradfBar x1 - gradfBar x1) 0
      rw [Nat.cast_one, hSn] at h1
      rw [Real.norm_eq_abs] at hcoord
      change |g1 - gradfBar x1 0| ≤ _ at hcoord
      rw [hgradBar_x1] at hcoord
      nlinarith only [h1, hsqrt, hcoord]
    have hg1_pos : (49 / 10000 : ℝ) < g1 := by linarith only [(abs_le.1 hg1_approx).1, hx1_lo]
    have hg1_le : g1 < 71 / 10000 := by linarith only [(abs_le.1 hg1_approx).2, hx1_hi]
    have hm2_all : ∀ ω : ℕ → Fin 1,
        (agsadamIter S f beta theta eps eta x0 ω 2).m =
          gaussianSmoothGrad (S 1) gradfBar x1 := fun ω ↦ by
      have hω1 : ω 1 = 0 := Subsingleton.elim (ω 1) 0
      rw [agsadamIter_succ_m, hx1_all ω]
      have hS1 : S 1 = S 0 := rfl
      simp [beta, hω1, hS1, hf0_grad_all]
    have hv2_all : ∀ ω : ℕ → Fin 1,
        (agsadamIter S f beta theta eps eta x0 ω 2).v 0 =
          1 / 4 * g ^ 2 + 1 / 2 * g1 ^ 2 := fun ω ↦ by
      have hω1 : ω 1 = 0 := Subsingleton.elim (ω 1) 0
      rw [agsadamIter_succ_v]
      dsimp only
      rw [hv1_all ω, hx1_all ω]
      have hS1 : S 1 = S 0 := rfl
      simp only [theta, hω1, hS1, hf0_grad_all]
      change (1 / 2 : ℝ) * (1 / 2 * g ^ 2) + (1 - 1 / 2) * g1 ^ 2 = _
      ring
    have htheta2_eq : agsadamTheta (by norm_num : 1 ≤ 1) S f gradf beta theta eps eta x0 2 =
        g1 ^ 2 / Real.sqrt (1 / 4 * g ^ 2 + 1 / 2 * g1 ^ 2 + eps) := by
      rw [agsadamTheta_succ]
      have hconst : ∀ ω : ℕ → Fin 1,
          ⟪gaussianSmoothGrad (S 1) gradfBar (agsadamIter S f beta theta eps eta x0 ω 1).x,
            adamDir (agsadamIter S f beta theta eps eta x0 ω 2).m
              (agsadamIter S f beta theta eps eta x0 ω 2).v eps⟫ =
          g1 ^ 2 / Real.sqrt (1 / 4 * g ^ 2 + 1 / 2 * g1 ^ 2 + eps) := fun ω ↦ by
        rw [hx1_all ω, PiLp.inner_apply, Fin.sum_univ_one]
        simp only [RCLike.inner_apply, conj_trivial, adamDir_apply, hm2_all, hv2_all]
        change (g1 / Real.sqrt (1 / 4 * g ^ 2 + 1 / 2 * g1 ^ 2 + eps)) * g1 =
          g1 ^ 2 / Real.sqrt (1 / 4 * g ^ 2 + 1 / 2 * g1 ^ 2 + eps)
        ring
      have heq_int : ∫ ω, ⟪gaussianSmoothGrad (S 1) gradfBar
            (agsadamIter S f beta theta eps eta x0 ω 1).x,
          adamDir (agsadamIter S f beta theta eps eta x0 ω (1 + 1)).m
            (agsadamIter S f beta theta eps eta x0 ω (1 + 1)).v eps⟫
          ∂unifSampleMeasure 1 (by norm_num) =
          ∫ ω, (g1 ^ 2 / Real.sqrt (1 / 4 * g ^ 2 + 1 / 2 * g1 ^ 2 + eps))
            ∂unifSampleMeasure 1 (by norm_num) :=
        integral_congr_ae (.of_forall hconst)
      rw [hgrad_rew, heq_int, integral_const, probReal_univ, one_smul]
    have hD1_eq : agsadamD (by norm_num : 1 ≤ 1) 1 M S f gradf beta theta eps eta x0 1 =
        (1 / Real.sqrt (M ^ 2 + eps)) * g1 ^ 2 -
          (M ^ 4 / eps ^ ((3 : ℝ) / 2)) * (1 / 2 : ℝ) := by
      rw [agsadamD_def]
      have hnorm_eq : (∫ ω, ‖gaussianSmoothGrad (S 1) gradfBar
          (agsadamIter S f beta theta eps eta x0 ω 1).x‖ ^ 2
          ∂unifSampleMeasure 1 (by norm_num)) = g1 ^ 2 := by
        have hconst : ∀ ω : ℕ → Fin 1,
            ‖gaussianSmoothGrad (S 1) gradfBar (agsadamIter S f beta theta eps eta x0 ω 1).x‖ ^ 2 =
              g1 ^ 2 := fun ω ↦ by
          rw [hx1_all ω, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
          simp [g1, Real.norm_eq_abs, sq_abs]
        rw [integral_congr_ae (.of_forall hconst), integral_const, probReal_univ, one_smul]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, mul_zero, zero_mul, sub_zero, Nat.cast_one,
        Real.sqrt_one, one_mul, beta, theta]
      rw [hnorm_eq]
      ring
    rw [htheta2_eq, hD1_eq] at hle
    have htheta2_ub : g1 ^ 2 / Real.sqrt (1 / 4 * g ^ 2 + 1 / 2 * g1 ^ 2 + eps) < 1 / 50 := by
      have heps_pos : (0 : ℝ) < eps := by norm_num [eps]
      have hden : (49 / 10000 : ℝ) < Real.sqrt (1 / 4 * g ^ 2 + 1 / 2 * g1 ^ 2 + eps) := by
        have hsq : (49 / 10000 : ℝ) ^ 2 < 1 / 4 * g ^ 2 + 1 / 2 * g1 ^ 2 + eps := by
          nlinarith only [hg_pos, heps_pos, sq_nonneg g1]
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 49 / 10000)]
        exact Real.sqrt_lt_sqrt (by norm_num) hsq
      have hnum : g1 ^ 2 < (1 / 50 : ℝ) * (49 / 10000 : ℝ) := by
        nlinarith only [hg1_pos, hg1_le]
      exact (div_lt_iff₀ (by positivity)).2 (hnum.trans (mul_lt_mul_of_pos_left hden (by norm_num)))
    have hD1_lb : (1 / 10 : ℝ) <
        (1 / Real.sqrt (M ^ 2 + eps)) * g1 ^ 2 - (M ^ 4 / eps ^ ((3 : ℝ) / 2)) * (1 / 2 : ℝ) := by
      have hg1_sq : (24 / 1000000 : ℝ) < g1 ^ 2 := by nlinarith only [hg1_pos]
      have hterm1 : (4 / 25 : ℝ) < (1 / Real.sqrt (M ^ 2 + eps)) * g1 ^ 2 := by
        nlinarith only [hinv_lb, hg1_sq]
      linarith only [hterm1, hterm2_eq]
    linarith only [hle, htheta2_ub, hD1_lb]

/-- Counterexample showing Theorem D.2 (`main.tex:1854-1877`) is false
under its stated hypothesis `𝔼[‖∇ f_k‖²] ≤ M` (`M = 10⁻⁴`) instead of `‖∇ f_k(x)‖ ≤ M`, for both
the original `C3` and the repaired `C3` at `T = 1` (with `B S₁ S₂ = (1/4) * ‖S₁^2 - S₂^2‖`,
so `Summable (fun t ↦ B (S0 (t + 1)) (S0 t))` holds). -/
theorem agsadam_rate_M_sq_counterexample :
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ x ↦ (1 / 10000 : ℝ) * Optimization.huber 1 (100 * x 0)
    let gradf : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ WithLp.toLp 2 ![(1 / 100 : ℝ) * Optimization.huberDeriv 1 (100 * x 0)]
    let fBar := fun y ↦ (1 : ℝ)⁻¹ * ∑ k : Fin 1, f k y
    let gradfBar := fun y ↦ (1 : ℝ)⁻¹ • ∑ k : Fin 1, gradf k y
    let M : ℝ := 1 / 10000
    let eps : ℝ := 1 / 100000000
    let x0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 50)
    let S : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.diagonal ![1 / 10000]
    let S0 : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
    let beta : ℕ → ℝ := fun _ ↦ 0
    let theta : ℕ → ℝ := fun _ ↦ 1 / 2
    let eta : ℕ → ℝ := fun _ ↦ 1 / 100
    let alpha : ℕ → ℝ := fun _ ↦ 1 / 100
    let B : Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ → ℝ :=
      fun S₁ S₂ ↦ (1 * (1 : ℝ) / 4) * ‖S₁ ^ 2 - S₂ ^ 2‖
    let B_tilde : Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ → ℝ :=
      fun S₁ S₂ ↦ 1 * ‖S₁ - S₂‖ * Real.sqrt ((1 : ℝ) / 2)
    let C1_rep := (Real.sqrt (M ^ 2 + eps) / (1 - (0 : ℝ))) *
      ((fBar x0 - 0) + ∑ t ∈ Finset.range 1, B (S0 (t + 1)) (S0 t))
    let C2 := (Real.sqrt (1 : ℝ) * M ^ 4 * 1 * Real.sqrt (M ^ 2 + eps)) /
      (eps ^ ((3 : ℝ) / 2) * 1 * (1 - (0 : ℝ)) ^ 2)
    let C3_rep := ((2 * M ^ 2 * 1 + M * Real.sqrt eps * 1) * Real.sqrt (M ^ 2 + eps)) /
      (eps * (1 - (0 : ℝ)) ^ 2)
    let C3_pap := (M ^ 2 * 1 * 1 ^ 2 * (2 + 1) * Real.sqrt (M ^ 2 + eps)) /
      (eps * 1 ^ 2 * (1 - (0 : ℝ)) ^ 2)
    (∀ k : Fin 1, ∀ x, HasGradientAt (f k) (gradf k x) x) ∧
      TauCeti.HasLipschitzGrad 1 fBar gradfBar ∧
      (∀ x, (0 : ℝ) ≤ fBar x) ∧
      (∀ x, (1 : ℝ)⁻¹ * ∑ k : Fin 1, ‖gradf k x‖ ^ 2 ≤ M) ∧
      (∀ t, (S t).IsSymm ∧ (S t).PosDef) ∧
      (∀ t, 0 ≤ beta t ∧ beta t ≤ (0 : ℝ)) ∧
      (∀ t, 0 < theta t ∧ theta t < 1) ∧ (∀ t, 0 < eta t) ∧
      Antitone alpha ∧ (∀ t, 1 * alpha t ≤ eta t ∧ eta t ≤ 1 * alpha t) ∧
      (∀ s t x, |gaussianSmooth (S0 s) fBar x - gaussianSmooth (S0 t) fBar x| ≤
        B (S0 s) (S0 t)) ∧
      Summable (fun t ↦ B (S0 (t + 1)) (S0 t)) ∧
      (∀ S₁ S₂ x, ‖gaussianSmoothGrad S₁ gradfBar x - gaussianSmoothGrad S₂ gradfBar x‖ ≤
        B_tilde S₁ S₂) ∧
      (∀ t, B_tilde (S (t + 1)) (S t) ≤ 1 * eta t) ∧
      ¬ (∃ t < 1,
          ∫ ω, ‖gaussianSmoothGrad (S t) gradfBar
              (agsadamIter S f beta theta eps eta x0 ω t).x‖ ^ 2
              ∂(unifSampleMeasure 1 (by norm_num)) ≤
            (C1_rep + C2 * ∑ t ∈ Finset.range 1, eta t * (1 - theta t) +
              C3_rep * ∑ t ∈ Finset.range 1, eta t ^ 2) / ∑ t ∈ Finset.range 1, eta t) ∧
      ¬ (∃ t < 1,
          ∫ ω, ‖gaussianSmoothGrad (S t) gradfBar
              (agsadamIter S f beta theta eps eta x0 ω t).x‖ ^ 2
              ∂(unifSampleMeasure 1 (by norm_num)) ≤
            (C1_rep + C2 * ∑ t ∈ Finset.range 1, eta t * (1 - theta t) +
              C3_pap * ∑ t ∈ Finset.range 1, eta t ^ 2) / ∑ t ∈ Finset.range 1, eta t) := by
  intro f gradf fBar gradfBar M eps x0 S S0 beta theta eta alpha B B_tilde
    C1_rep C2 C3_rep C3_pap
  have hf_smooth : ∀ k : Fin 1, TauCeti.HasLipschitzGrad 1 (f k) (gradf k) :=
    fun _ ↦ scaledHuber1D_hasLipschitzGrad
  obtain ⟨hf, hfBar⟩ := fin1_hasGradientAt_and_finAvg_smooth hf_smooth
  change TauCeti.HasLipschitzGrad 1 fBar gradfBar at hfBar
  have hmin : ∀ x, (0 : ℝ) ≤ fBar x := fun x ↦ by
    dsimp only [fBar, f]
    rw [Fin.sum_univ_one]
    exact mul_nonneg (inv_nonneg.2 zero_le_one)
      (mul_nonneg (by norm_num) (Optimization.huber_nonneg zero_le_one (100 * x 0)))
  have hM_sq : ∀ x, (1 : ℝ)⁻¹ * ∑ k : Fin 1, ‖gradf k x‖ ^ 2 ≤ M := fun x ↦ by
    rw [Fin.sum_univ_one, EuclideanSpace.norm_sq_eq]
    simp only [gradf, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, inv_one, one_mul]
    have h0 : Optimization.huberDeriv 1 (100 * x 0) ^ 2 ≤ 1 := by
      simpa [sq_abs] using sq_le_sq' (abs_le.1 (abs_huberDeriv_one_le_err _)).1
        (abs_le.1 (abs_huberDeriv_one_le_err _)).2
    dsimp only [M]; nlinarith
  have hS : ∀ t, (S t).IsSymm ∧ (S t).PosDef := fun _ ↦
    ⟨Matrix.isSymm_diagonal _,
      Matrix.posDef_diagonal_iff.2 fun i ↦ by rw [Subsingleton.elim i 0]; norm_num⟩
  have hB : ∀ s t x, |gaussianSmooth (S0 s) fBar x - gaussianSmooth (S0 t) fBar x| ≤
      B (S0 s) (S0 t) := fun s t x ↦
    abs_gaussianSmooth_sub_le_fin1 hfBar (S0 s) (S0 t) x
  have hB_sum : Summable (fun t ↦ B (S0 (t + 1)) (S0 t)) := by
    rw [← summable_nat_add_iff 1]
    have hzero : (fun t : ℕ ↦ B (S0 (t + 1 + 1)) (S0 (t + 1))) = fun _ ↦ 0 := by
      ext t
      have h1 : S0 (t + 1 + 1) = Matrix.diagonal ![1 / 10000] := rfl
      have h2 : S0 (t + 1) = Matrix.diagonal ![1 / 10000] := rfl
      simp [B, h1, h2]
    rw [hzero]
    exact summable_zero
  have hB_tilde : ∀ S₁ S₂ x,
      ‖gaussianSmoothGrad S₁ gradfBar x - gaussianSmoothGrad S₂ gradfBar x‖ ≤ B_tilde S₁ S₂ :=
    fun S₁ S₂ x ↦
      (norm_gaussianSmoothGrad_sub_gaussianSmoothGrad_le_firstOrder hfBar S₁ S₂ x).trans_eq
        (by dsimp only [B_tilde]; rw [Nat.cast_one])
  have hB_tilde_le : ∀ t, B_tilde (S (t + 1)) (S t) ≤ 1 * eta t := fun _ ↦ by
    dsimp only [B_tilde, S, eta]
    simp only [sub_self, norm_zero, mul_zero, zero_mul, one_mul]
    norm_num
  have hx0_coord : x0 0 = 1 / 50 := by simp [x0]
  have hlhs_ge : (99 / 10000 : ℝ) ^ 2 ≤
      ∫ ω, ‖gaussianSmoothGrad (S 0) gradfBar
          (agsadamIter S f beta theta eps eta x0 ω 0).x‖ ^ 2
        ∂(unifSampleMeasure 1 (by norm_num)) := by
    have hgradBar_x0 : gradfBar x0 = WithLp.toLp 2 ![1 / 100] := by
      ext i; rw [Subsingleton.elim i 0]
      dsimp only [gradfBar, gradf]
      simp only [inv_one, one_smul, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.cons_val_zero, hx0_coord]
      rw [show (100 : ℝ) * (1 / 50) = 2 by norm_num,
        Optimization.huberDeriv_of_le zero_le_one (by norm_num : (1 : ℝ) ≤ 2)]
      norm_num
    have hgrad_norm : ‖gradfBar x0‖ = 1 / 100 := by
      rw [hgradBar_x0, EuclideanSpace.norm_eq]; simp
    have happrox : ‖gaussianSmoothGrad (S 0) gradfBar x0 - gradfBar x0‖ ≤ 1 / 10000 := by
      have h1 := norm_gaussianSmoothGrad_sub_le_firstOrder hfBar (S 0) x0
      have hSn : ‖S 0‖ = 1 / 10000 := by rw [matrix_fin1_opNorm_err]; simp [S]
      have hsqrt : Real.sqrt ((1 : ℝ) / 2) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
      rw [hSn, Nat.cast_one] at h1
      nlinarith
    have hsmooth_ge : (99 / 10000 : ℝ) ≤ ‖gaussianSmoothGrad (S 0) gradfBar x0‖ := by
      have hrev := norm_sub_norm_le (gradfBar x0) (gaussianSmoothGrad (S 0) gradfBar x0)
      rw [norm_sub_rev, hgrad_norm] at hrev
      linarith
    have hconst : (fun ω : ℕ → Fin 1 ↦
        ‖gaussianSmoothGrad (S 0) gradfBar (agsadamIter S f beta theta eps eta x0 ω 0).x‖ ^ 2) =
        fun _ ↦ ‖gaussianSmoothGrad (S 0) gradfBar x0‖ ^ 2 := by
      ext ω; rw [agsadamIter_zero_x]
    rw [hconst, integral_const, probReal_univ, one_smul]
    exact pow_le_pow_left₀ (by norm_num) hsmooth_ge 2
  have hC3_eq : C3_rep = C3_pap := by
    have hM_sqrt : Real.sqrt eps = M := by
      rw [show eps = M ^ 2 by norm_num [M, eps], Real.sqrt_sq (by norm_num [M])]
    dsimp only [C3_rep, C3_pap]
    rw [hM_sqrt]; ring
  have hrhs_lt : (C1_rep + C2 * ∑ t ∈ Finset.range 1, eta t * (1 - theta t) +
      C3_pap * ∑ t ∈ Finset.range 1, eta t ^ 2) / ∑ t ∈ Finset.range 1, eta t <
      (99 / 10000 : ℝ) ^ 2 := by
    have hsqrt_M : Real.sqrt (M ^ 2 + eps) < 3 / 20000 := by
      have hsq : M ^ 2 + eps < (3 / 20000 : ℝ) ^ 2 := by norm_num [M, eps]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 20000)]
      exact Real.sqrt_lt_sqrt (by positivity) hsq
    have hfBar0 : fBar x0 = 3 / 20000 := by
      dsimp only [fBar, f]
      rw [Fin.sum_univ_one, hx0_coord, show (100 : ℝ) * (1 / 50) = 2 by norm_num,
        Optimization.huber_of_lt_abs (by norm_num : (1 : ℝ) < |(2 : ℝ)|)]
      norm_num
    have hB10 : B (S0 1) (S0 0) = 1 / 400000000 := by
      have hsq : S0 1 ^ 2 - S0 0 ^ 2 = Matrix.diagonal ![1 / 100000000] := by
        ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [S0, S, sq]; norm_num
      have hnorm : ‖S0 1 ^ 2 - S0 0 ^ 2‖ = 1 / 100000000 := by
        rw [hsq, matrix_fin1_opNorm_err]; simp
      dsimp only [B]
      rw [hnorm]
      norm_num
    have heps_rpow : eps ^ ((3 : ℝ) / 2) = (1 / 1000000000000 : ℝ) := by
      rw [show eps = (1 / 10000 : ℝ) ^ (2 : ℕ) by norm_num [eps],
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [Finset.sum_range_one, Finset.sum_range_one, Finset.sum_range_one]
    dsimp only [C1_rep, C2, C3_pap]
    rw [Finset.sum_range_one, hfBar0, hB10, heps_rpow, Real.sqrt_one]
    dsimp only [M, eps, eta, theta]
    set s : ℝ := Real.sqrt ((1 / 10000 : ℝ) ^ 2 + 1 / 100000000)
    change _ < (99 / 10000 : ℝ) ^ 2
    ring_nf
    linarith [hsqrt_M]
  refine ⟨hf, hfBar, hmin, hM_sq, hS, fun _ ↦ ⟨le_rfl, le_rfl⟩,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num, fun _ _ _ ↦ le_rfl,
    fun _ ↦ ⟨by norm_num [alpha, eta], by norm_num [alpha, eta]⟩, hB, hB_sum, hB_tilde,
    hB_tilde_le, ?_, ?_⟩
  · rintro ⟨t, ht, hle⟩
    have ht0 : t = 0 := by omega
    subst ht0
    rw [← hC3_eq] at hrhs_lt
    linarith
  · rintro ⟨t, ht, hle⟩
    have ht0 : t = 0 := by omega
    subst ht0
    linarith

end AdamErrataCounterexamples

end Papers.arxiv_2411_11747

end
