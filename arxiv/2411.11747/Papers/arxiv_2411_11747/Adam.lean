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
public import Papers.arxiv_2411_11747.GaussianDifferentiation
public import Papers.arxiv_2411_11747.GaussianMoments
public import Papers.arxiv_2411_11747.StochasticGradientDescent

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Anisotropic Gaussian Smoothing Adam (AGS-Adam): Algorithm and Inner-Product Recurrence

Algorithmic trajectory definition, preconditioned direction bounds, and unrolled expected
gradient-direction inner-product lower bound (Lemma D.1, `main.tex:1605`) for Anisotropic Gaussian
Smoothing Adam (AGS-Adam) on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `Papers.arxiv_2411_11747.AgsAdamState`: iterate state `(x, m, v)` of AGS-Adam.
* `Papers.arxiv_2411_11747.adamDir`: coordinatewise preconditioned direction `m / √(v + eps)`.
* `Papers.arxiv_2411_11747.agsadamIter`: stochastic trajectory of Algorithm 3 (`main.tex:620`).
* `Papers.arxiv_2411_11747.norm_adamDir_le`,
  `Papers.arxiv_2411_11747.inner_self_adamDir_ge`,
  `Papers.arxiv_2411_11747.norm_adamDir_sub_adamDir_le`: deterministic direction bounds.
* `Papers.arxiv_2411_11747.agsadam_inner_prod_lower_bound`: unrolled expected inner-product
  lower bound.
* `Papers.arxiv_2411_11747.sum_eta_mul_geom_sum_lt_le`,
  `Papers.arxiv_2411_11747.sum_eta_mul_geom_sum_le_of_antitone`: geometric double-sum bounds.

## Source correspondence

From `main.tex` (`arXiv:2411.11747v1`), Section 5 and Appendix D:

* Algorithm 3 (`main.tex:620`): `AgsAdamState`, `adamDir`, `agsadamIter`.
* Lemma D.1 (`main.tex:1605`): `agsadam_theta_succ_ge`, `agsadam_inner_prod_lower_bound`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_11747

section AdamDirection

variable {d : ℕ}

/-- State `(x, m, v)` of Anisotropic Gaussian Smoothing Adam. -/
@[ext]
structure AgsAdamState (d : ℕ) where
  /-- Current parameter vector in `EuclideanSpace ℝ (Fin d)`. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- First-moment moving average vector. -/
  m : EuclideanSpace ℝ (Fin d)
  /-- Second-moment coordinatewise moving average vector. -/
  v : EuclideanSpace ℝ (Fin d)

/-- Coordinatewise Adam preconditioned step direction `m / √(v + eps)`. -/
def adamDir (m v : EuclideanSpace ℝ (Fin d)) (eps : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ m j / Real.sqrt (v j + eps)

@[simp]
lemma adamDir_apply (m v : EuclideanSpace ℝ (Fin d)) (eps : ℝ) (j : Fin d) :
    adamDir m v eps j = m j / Real.sqrt (v j + eps) := by
  rw [adamDir]

@[simp]
lemma adamDir_zero_left (v : EuclideanSpace ℝ (Fin d)) (eps : ℝ) :
    adamDir (0 : EuclideanSpace ℝ (Fin d)) v eps = 0 := by
  ext j; simp

lemma adamDir_add_left (m₁ m₂ v : EuclideanSpace ℝ (Fin d)) (eps : ℝ) :
    adamDir (m₁ + m₂) v eps = adamDir m₁ v eps + adamDir m₂ v eps := by
  ext j; simp [add_div]

lemma adamDir_smul_left (c : ℝ) (m v : EuclideanSpace ℝ (Fin d)) (eps : ℝ) :
    adamDir (c • m) v eps = c • adamDir m v eps := by
  ext j; simp [mul_div_assoc]

lemma sqrt_cube_eq_rpow {r : ℝ} (hr : 0 ≤ r) :
    (Real.sqrt r) ^ 3 = r ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr]
  norm_num

/-- Euclidean norm bound on `adamDir m v eps`: for `0 < eps` and `0 ≤ v j`,
`‖adamDir m v eps‖ ≤ ‖m‖ / √eps`. -/
lemma norm_adamDir_le (m v : EuclideanSpace ℝ (Fin d)) {eps : ℝ} (heps : 0 < eps)
    (hv : ∀ j : Fin d, 0 ≤ v j) :
    ‖adamDir m v eps‖ ≤ ‖m‖ / Real.sqrt eps := by
  have hsqrt_pos : 0 < Real.sqrt eps := Real.sqrt_pos.2 heps
  have hsq : ‖adamDir m v eps‖ ^ 2 ≤ (‖m‖ / Real.sqrt eps) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, div_pow, EuclideanSpace.norm_sq_eq, Finset.sum_div]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [adamDir_apply, Real.norm_eq_abs, sq_abs, div_pow]
    have hle : Real.sqrt eps ≤ Real.sqrt (v j + eps) :=
      Real.sqrt_le_sqrt (by linarith [hv j])
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hsqrt_pos)
      (sq_le_sq' (by linarith) hle)
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Lower bound on `⟪g, adamDir g v eps⟫`: when `0 < eps` and `0 ≤ v j ≤ M ^ 2`,
`‖g‖ ^ 2 / √(M ^ 2 + eps) ≤ ⟪g, adamDir g v eps⟫`. -/
lemma inner_self_adamDir_ge (g v : EuclideanSpace ℝ (Fin d)) {M eps : ℝ} (heps : 0 < eps)
    (hv : ∀ j : Fin d, 0 ≤ v j ∧ v j ≤ M ^ 2) :
    ‖g‖ ^ 2 / Real.sqrt (M ^ 2 + eps) ≤ ⟪g, adamDir g v eps⟫ := by
  rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, adamDir_apply, Real.norm_eq_abs, sq_abs]
  rw [div_mul_eq_mul_div, ← sq]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.2 (by linarith [(hv j).1]))
    (Real.sqrt_le_sqrt (by linarith [(hv j).2]))

/-- Stability of `adamDir` under a second-moment update
`v' j = theta * v j + (1 - theta) * g j ^ 2`. -/
lemma norm_adamDir_sub_adamDir_le (m v g : EuclideanSpace ℝ (Fin d)) {M theta eps : ℝ}
    (heps : 0 < eps) (hM : 0 ≤ M) (htheta0 : 0 ≤ theta) (htheta1 : theta ≤ 1)
    (hm : ‖m‖ ≤ M) (hg : ‖g‖ ≤ M) (hv : ∀ j : Fin d, 0 ≤ v j ∧ v j ≤ M ^ 2) :
    let v' : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun j : Fin d ↦ theta * v j + (1 - theta) * (g j) ^ 2
    ‖adamDir m v' eps - adamDir m v eps‖ ≤ (M ^ 3 / eps ^ ((3 : ℝ) / 2)) * (1 - theta) := by
  intro v'
  have hsqrt_pos : 0 < Real.sqrt eps := Real.sqrt_pos.2 heps
  have hcoord : ∀ j : Fin d,
      |(Real.sqrt (v' j + eps))⁻¹ - (Real.sqrt (v j + eps))⁻¹| ≤
        ((1 - theta) * M ^ 2) / (Real.sqrt eps) ^ 3 := fun j ↦ by
    have hvj0 : 0 ≤ v j := (hv j).1
    have hvjM : v j ≤ M ^ 2 := (hv j).2
    have hgjM : (g j) ^ 2 ≤ M ^ 2 := by
      have h1 : |g j| ≤ M := (PiLp.norm_apply_le g j).trans hg
      simpa [sq_abs] using sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    have hv'0 : 0 ≤ v' j := by
      dsimp only [v']
      have h1 : 0 ≤ 1 - theta := sub_nonneg.2 htheta1
      positivity
    set a := Real.sqrt (v' j + eps)
    set b := Real.sqrt (v j + eps)
    have ha_ge : Real.sqrt eps ≤ a := Real.sqrt_le_sqrt (by linarith)
    have hb_ge : Real.sqrt eps ≤ b := Real.sqrt_le_sqrt (by linarith)
    have ha_pos : 0 < a := lt_of_lt_of_le hsqrt_pos ha_ge
    have hb_pos : 0 < b := lt_of_lt_of_le hsqrt_pos hb_ge
    have hab_eq : a⁻¹ - b⁻¹ = (v j - v' j) / (a * b * (a + b)) := by
      have hsq_diff : b ^ 2 - a ^ 2 = v j - v' j := by
        rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
      have h1 : a⁻¹ - b⁻¹ = (b ^ 2 - a ^ 2) / (a * b * (a + b)) := by
        field_simp [ha_pos.ne', hb_pos.ne', (add_pos ha_pos hb_pos).ne']; ring
      rw [h1, hsq_diff]
    have hnum : |v j - v' j| ≤ (1 - theta) * M ^ 2 := by
      have hdiff : v j - v' j = (1 - theta) * (v j - (g j) ^ 2) := by dsimp only [v']; ring
      rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.2 htheta1)]
      exact mul_le_mul_of_nonneg_left
        (abs_le.2 ⟨by linarith [sq_nonneg (g j)], by linarith [sq_nonneg (g j)]⟩)
        (sub_nonneg.2 htheta1)
    have hden : (Real.sqrt eps) ^ 3 ≤ a * b * (a + b) := by
      have h1 : (Real.sqrt eps) ^ 2 ≤ a * b := by
        rw [sq]; exact mul_le_mul ha_ge hb_ge hsqrt_pos.le ha_pos.le
      rw [pow_succ]
      exact mul_le_mul h1 (by linarith) hsqrt_pos.le (mul_pos ha_pos hb_pos).le
    rw [hab_eq, abs_div, abs_of_pos (mul_pos (mul_pos ha_pos hb_pos) (add_pos ha_pos hb_pos))]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hsqrt_pos 3) hden).trans
      (div_le_div_of_nonneg_right hnum (pow_pos hsqrt_pos 3).le)
  have hsq : ‖adamDir m v' eps - adamDir m v eps‖ ^ 2 ≤
      ((M ^ 3 / eps ^ ((3 : ℝ) / 2)) * (1 - theta)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∑ j : Fin d, ‖(adamDir m v' eps - adamDir m v eps) j‖ ^ 2 ≤
        ∑ j : Fin d, (m j) ^ 2 * (((1 - theta) * M ^ 2) / (Real.sqrt eps) ^ 3) ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hsub : (adamDir m v' eps - adamDir m v eps) j =
          m j * ((Real.sqrt (v' j + eps))⁻¹ - (Real.sqrt (v j + eps))⁻¹) := by
        simp only [PiLp.sub_apply, adamDir_apply]; ring
      rw [hsub, Real.norm_eq_abs, sq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_left
        (sq_le_sq' (abs_le.1 (hcoord j)).1 (abs_le.1 (hcoord j)).2) (sq_nonneg _)
    refine hterm.trans ?_
    rw [← Finset.sum_mul]
    have hm_sum : ∑ j : Fin d, (m j) ^ 2 = ‖m‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    rw [hm_sum, sqrt_cube_eq_rpow heps.le]
    have hm_sq : ‖m‖ ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [norm_nonneg m]) hm
    refine (mul_le_mul_of_nonneg_right hm_sq (sq_nonneg _)).trans_eq ?_
    ring
  have hrhs_nn : 0 ≤ (M ^ 3 / eps ^ ((3 : ℝ) / 2)) * (1 - theta) :=
    mul_nonneg (div_nonneg (pow_nonneg hM 3) (by positivity)) (sub_nonneg.2 htheta1)
  exact (abs_le_of_sq_le_sq' hsq hrhs_nn).2

end AdamDirection

section AgsAdamTrajectory

variable {d K : ℕ}

/-- Single step of Anisotropic Gaussian Smoothing Adam. -/
def agsadamStep (S : Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (beta theta eps eta : ℝ) (k : Fin K) (st : AgsAdamState d) : AgsAdamState d :=
  let g := gradient (gaussianSmooth S (f k)) st.x
  let m' := beta • st.m + (1 - beta) • g
  let v' := WithLp.toLp 2 fun j : Fin d ↦ theta * st.v j + (1 - theta) * (g j) ^ 2
  { x := st.x - eta • adamDir m' v' eps
    m := m'
    v := v' }

lemma agsadamStep_def (S : Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (beta theta eps eta : ℝ) (k : Fin K) (st : AgsAdamState d) :
    agsadamStep S f beta theta eps eta k st =
      let g := gradient (gaussianSmooth S (f k)) st.x
      let m' := beta • st.m + (1 - beta) • g
      let v' := WithLp.toLp 2 fun j : Fin d ↦ theta * st.v j + (1 - theta) * (g j) ^ 2
      { x := st.x - eta • adamDir m' v' eps, m := m', v := v' } := by
  rw [agsadamStep]

lemma agsadamStep_m (S : Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (beta theta eps eta : ℝ) (k : Fin K) (st : AgsAdamState d) :
    (agsadamStep S f beta theta eps eta k st).m =
      beta • st.m + (1 - beta) • gradient (gaussianSmooth S (f k)) st.x := by
  simp [agsadamStep]

lemma agsadamStep_v (S : Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (beta theta eps eta : ℝ) (k : Fin K) (st : AgsAdamState d) :
    (agsadamStep S f beta theta eps eta k st).v =
      WithLp.toLp 2 fun j : Fin d ↦
        theta * st.v j + (1 - theta) * (gradient (gaussianSmooth S (f k)) st.x j) ^ 2 := by
  simp [agsadamStep]

lemma agsadamStep_x (S : Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (beta theta eps eta : ℝ) (k : Fin K) (st : AgsAdamState d) :
    (agsadamStep S f beta theta eps eta k st).x =
      st.x - eta • adamDir (agsadamStep S f beta theta eps eta k st).m
        (agsadamStep S f beta theta eps eta k st).v eps := by
  simp [agsadamStep]

/-- Recursive stochastic iterate sequence of Anisotropic Gaussian Smoothing Adam:
`m_0 = 0`, `v_0 = 0`, `x_0` given, and at step `t` uses `k_t = ω t` and smoothing `S t`. -/
def agsadamIter (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (beta theta : ℕ → ℝ) (eps : ℝ) (eta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Fin K) : ℕ → AgsAdamState d
  | 0 => { x := x0, m := 0, v := 0 }
  | t + 1 => agsadamStep (S t) f (beta t) (theta t) eps (eta t) (ω t)
      (agsadamIter S f beta theta eps eta x0 ω t)

/-- Definitional equation for `agsadamIter`. -/
lemma agsadamIter_def (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (beta theta : ℕ → ℝ) (eps : ℝ) (eta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Fin K) (t : ℕ) :
    agsadamIter S f beta theta eps eta x0 ω t = match t with
      | 0 => { x := x0, m := 0, v := 0 }
      | k + 1 => agsadamStep (S k) f (beta k) (theta k) eps (eta k) (ω k)
          (agsadamIter S f beta theta eps eta x0 ω k) := by
  cases t <;> rfl

@[simp]
lemma agsadamIter_zero (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (beta theta : ℕ → ℝ) (eps : ℝ) (eta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Fin K) :
    agsadamIter S f beta theta eps eta x0 ω 0 = { x := x0, m := 0, v := 0 } := by
  simp [agsadamIter]

@[simp]
lemma agsadamIter_succ (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (beta theta : ℕ → ℝ) (eps : ℝ) (eta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Fin K) (t : ℕ) :
    agsadamIter S f beta theta eps eta x0 ω (t + 1) =
      agsadamStep (S t) f (beta t) (theta t) eps (eta t) (ω t)
        (agsadamIter S f beta theta eps eta x0 ω t) := by
  simp [agsadamIter]

lemma agsadamIter_zero_x (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (beta theta : ℕ → ℝ) (eps : ℝ) (eta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Fin K) :
    (agsadamIter S f beta theta eps eta x0 ω 0).x = x0 := by
  simp [agsadamIter_zero]

lemma agsadamIter_zero_m (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (beta theta : ℕ → ℝ) (eps : ℝ) (eta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Fin K) :
    (agsadamIter S f beta theta eps eta x0 ω 0).m = 0 := by
  simp [agsadamIter_zero]

lemma agsadamIter_zero_v (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (beta theta : ℕ → ℝ) (eps : ℝ) (eta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Fin K) :
    (agsadamIter S f beta theta eps eta x0 ω 0).v = 0 := by
  simp [agsadamIter_zero]

lemma agsadamIter_succ_m (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (beta theta : ℕ → ℝ) (eps : ℝ) (eta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Fin K) (t : ℕ) :
    (agsadamIter S f beta theta eps eta x0 ω (t + 1)).m =
      beta t • (agsadamIter S f beta theta eps eta x0 ω t).m +
        (1 - beta t) • gradient (gaussianSmooth (S t) (f (ω t)))
          (agsadamIter S f beta theta eps eta x0 ω t).x := by
  rw [agsadamIter_succ, agsadamStep_m]

lemma agsadamIter_succ_v (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (beta theta : ℕ → ℝ) (eps : ℝ) (eta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Fin K) (t : ℕ) :
    (agsadamIter S f beta theta eps eta x0 ω (t + 1)).v =
      WithLp.toLp 2 fun j : Fin d ↦
        theta t * (agsadamIter S f beta theta eps eta x0 ω t).v j +
          (1 - theta t) * (gradient (gaussianSmooth (S t) (f (ω t)))
            (agsadamIter S f beta theta eps eta x0 ω t).x j) ^ 2 := by
  rw [agsadamIter_succ, agsadamStep_v]

lemma agsadamIter_succ_x (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (beta theta : ℕ → ℝ) (eps : ℝ) (eta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Fin K) (t : ℕ) :
    (agsadamIter S f beta theta eps eta x0 ω (t + 1)).x =
      (agsadamIter S f beta theta eps eta x0 ω t).x -
        eta t • adamDir (agsadamIter S f beta theta eps eta x0 ω (t + 1)).m
          (agsadamIter S f beta theta eps eta x0 ω (t + 1)).v eps := by
  simp [agsadamIter, agsadamStep]

/-- Prefix representation of `agsadamIter`: step `t` depends only on `ω 0, ..., ω (t - 1)`. -/
lemma agsadamIter_prefix (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (beta theta : ℕ → ℝ) (eps : ℝ) (eta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∃ g : (Fin t → Fin K) → AgsAdamState d, ∀ ω : ℕ → Fin K,
      agsadamIter S f beta theta eps eta x0 ω t = g (fun i : Fin t ↦ ω i.1) := by
  let step : ℕ → AgsAdamState d → Fin K → AgsAdamState d :=
    fun k st j ↦ agsadamStep (S k) f (beta k) (theta k) eps (eta k) j st
  have hrec : ∀ n ω, agsadamIter S f beta theta eps eta x0 ω n =
      Nat.rec { x := x0, m := 0, v := 0 } (fun k prev ↦ step k prev (ω k)) n := by
    intro n ω; induction n with
    | zero => rfl
    | succ n ih => simp [agsadamIter_succ, step, ih]
  obtain ⟨g, hg⟩ := exists_prefix_fun_of_rec { x := x0, m := 0, v := 0 } step t
  exact ⟨g, fun ω ↦ (hrec t ω).trans (hg ω)⟩

/-- Uniform bound `‖m_t‖ ≤ M` along all AGS-Adam trajectories for differentiable components with
`‖gradf k x‖ ≤ M`. -/
lemma agsadamIter_m_norm_le {M : ℝ}
    {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin K, ∀ x, HasGradientAt (f k) (gradf k x) x)
    (hM : ∀ k x, ‖gradf k x‖ ≤ M) (hM_nn : 0 ≤ M)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ) (beta theta : ℕ → ℝ)
    (hbeta : ∀ t, 0 ≤ beta t ∧ beta t ≤ 1)
    (eps : ℝ) (eta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Fin K) (t : ℕ) :
    ‖(agsadamIter S f beta theta eps eta x0 ω t).m‖ ≤ M := by
  have hmeas : ∀ k : Fin K, Measurable (gradf k) := fun k ↦ measurable_of_hasGradientAt (hf k)
  induction t with
  | zero => simpa using hM_nn
  | succ t ih =>
    simp only [agsadamIter_succ, agsadamStep]
    have hg_eq : gradient (gaussianSmooth (S t) (f (ω t)))
          (agsadamIter S f beta theta eps eta x0 ω t).x =
        gaussianSmoothGrad (S t) (gradf (ω t))
          (agsadamIter S f beta theta eps eta x0 ω t).x :=
      gradient_gaussianSmooth_of_bounded_grad (hf (ω t)) (hM (ω t)) (S t) _
    have hg_le : ‖gradient (gaussianSmooth (S t) (f (ω t)))
        (agsadamIter S f beta theta eps eta x0 ω t).x‖ ≤ M :=
      hg_eq ▸ norm_gaussianSmoothGrad_le_of_bounded_grad (hmeas (ω t)) (hM (ω t)) (S t) _
    have hb0 : 0 ≤ beta t := (hbeta t).1
    have hb1 : 0 ≤ 1 - beta t := sub_nonneg.2 (hbeta t).2
    calc ‖beta t • (agsadamIter S f beta theta eps eta x0 ω t).m +
            (1 - beta t) • gradient (gaussianSmooth (S t) (f (ω t)))
              (agsadamIter S f beta theta eps eta x0 ω t).x‖
        ≤ beta t * ‖(agsadamIter S f beta theta eps eta x0 ω t).m‖ +
            (1 - beta t) * ‖gradient (gaussianSmooth (S t) (f (ω t)))
              (agsadamIter S f beta theta eps eta x0 ω t).x‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, Real.norm_of_nonneg hb0, norm_smul, Real.norm_of_nonneg hb1]
      _ ≤ beta t * M + (1 - beta t) * M :=
          add_le_add (mul_le_mul_of_nonneg_left ih hb0) (mul_le_mul_of_nonneg_left hg_le hb1)
      _ = M := by ring

/-- Uniform coordinatewise bounds `0 ≤ v_{t, j} ≤ M ^ 2` along all AGS-Adam trajectories for
differentiable components with `‖gradf k x‖ ≤ M`. -/
lemma agsadamIter_v_bounds {M : ℝ}
    {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin K, ∀ x, HasGradientAt (f k) (gradf k x) x)
    (hM : ∀ k x, ‖gradf k x‖ ≤ M)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ) (beta theta : ℕ → ℝ)
    (htheta : ∀ t, 0 ≤ theta t ∧ theta t ≤ 1)
    (eps : ℝ) (eta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Fin K)
    (t : ℕ) (j : Fin d) :
    0 ≤ (agsadamIter S f beta theta eps eta x0 ω t).v j ∧
      (agsadamIter S f beta theta eps eta x0 ω t).v j ≤ M ^ 2 := by
  have hmeas : ∀ k : Fin K, Measurable (gradf k) := fun k ↦ measurable_of_hasGradientAt (hf k)
  induction t with
  | zero => exact ⟨le_rfl, sq_nonneg M⟩
  | succ t ih =>
    simp only [agsadamIter_succ, agsadamStep]
    set g := gradient (gaussianSmooth (S t) (f (ω t)))
      (agsadamIter S f beta theta eps eta x0 ω t).x
    have hg_eq : g = gaussianSmoothGrad (S t) (gradf (ω t))
        (agsadamIter S f beta theta eps eta x0 ω t).x :=
      gradient_gaussianSmooth_of_bounded_grad (hf (ω t)) (hM (ω t)) (S t) _
    have hgj_abs : |g j| ≤ M :=
      (PiLp.norm_apply_le g j).trans
        (hg_eq ▸ norm_gaussianSmoothGrad_le_of_bounded_grad (hmeas (ω t)) (hM (ω t)) (S t) _)
    have hgj_sq : (g j) ^ 2 ≤ M ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (abs_le.1 hgj_abs).1 (abs_le.1 hgj_abs).2
    have ht0 : 0 ≤ theta t := (htheta t).1
    have ht1 : 0 ≤ 1 - theta t := sub_nonneg.2 (htheta t).2
    refine ⟨by positivity [ih.1], ?_⟩
    calc theta t * (agsadamIter S f beta theta eps eta x0 ω t).v j + (1 - theta t) * (g j) ^ 2
        ≤ theta t * M ^ 2 + (1 - theta t) * M ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left ih.2 ht0) (mul_le_mul_of_nonneg_left hgj_sq ht1)
      _ = M ^ 2 := by ring

end AgsAdamTrajectory

section AdamLemma19

variable {d K : ℕ}

/-- Expected gradient-direction inner product `Θ_n` along Anisotropic Gaussian Smoothing Adam,
indexed so `agsadamTheta ... 0 = 0` and
`agsadamTheta ... (n + 1) = 𝔼[⟪∇ f_{S n}(x_n), adamDir m_{n+1} v_{n+1} eps⟫]`. -/
def agsadamTheta (hK : 1 ≤ K) (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (beta theta : ℕ → ℝ) (eps : ℝ) (eta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
      let P := unifSampleMeasure K hK
      let st := agsadamIter S f beta theta eps eta x0
      let gradfBar := fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
      ∫ ω, ⟪gaussianSmoothGrad (S n) gradfBar (st ω n).x,
        adamDir (st ω (n + 1)).m (st ω (n + 1)).v eps⟫ ∂P

/-- Definitional equation for `agsadamTheta`. -/
lemma agsadamTheta_def (hK : 1 ≤ K) (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (beta theta : ℕ → ℝ) (eps : ℝ) (eta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    agsadamTheta hK S f gradf beta theta eps eta x0 n = match n with
      | 0 => 0
      | k + 1 =>
          ∫ ω, ⟪gaussianSmoothGrad (S k) (fun y ↦ (K : ℝ)⁻¹ • ∑ j : Fin K, gradf j y)
              (agsadamIter S f beta theta eps eta x0 ω k).x,
            adamDir (agsadamIter S f beta theta eps eta x0 ω (k + 1)).m
              (agsadamIter S f beta theta eps eta x0 ω (k + 1)).v eps⟫
            ∂(unifSampleMeasure K hK) := by
  cases n <;> rfl

@[simp]
lemma agsadamTheta_zero (hK : 1 ≤ K) (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (beta theta : ℕ → ℝ) (eps : ℝ) (eta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) :
    agsadamTheta hK S f gradf beta theta eps eta x0 0 = 0 := by
  simp [agsadamTheta]

lemma agsadamTheta_succ (hK : 1 ≤ K) (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (beta theta : ℕ → ℝ) (eps : ℝ) (eta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    agsadamTheta hK S f gradf beta theta eps eta x0 (n + 1) =
      ∫ ω, ⟪gaussianSmoothGrad (S n) (fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y)
          (agsadamIter S f beta theta eps eta x0 ω n).x,
        adamDir (agsadamIter S f beta theta eps eta x0 ω (n + 1)).m
          (agsadamIter S f beta theta eps eta x0 ω (n + 1)).v eps⟫
        ∂(unifSampleMeasure K hK) := by
  simp [agsadamTheta]

/-- Auxiliary scalar sequence `D_n` appearing in the one-step lower bound for
`agsadamTheta`. -/
def agsadamD (hK : 1 ≤ K) (L M : ℝ) (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (beta theta : ℕ → ℝ) (eps : ℝ) (eta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  let P := unifSampleMeasure K hK
  let st := agsadamIter S f beta theta eps eta x0
  let gradfBar := fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
  let etaPrev := if n = 0 then (0 : ℝ) else eta (n - 1)
  (-L) * beta n * etaPrev * (∫ ω, ‖adamDir (st ω n).m (st ω n).v eps‖ ^ 2 ∂P) +
    ((1 - beta n) / Real.sqrt (M ^ 2 + eps)) *
      (∫ ω, ‖gaussianSmoothGrad (S n) gradfBar (st ω n).x‖ ^ 2 ∂P) -
    (Real.sqrt (d : ℝ) * M ^ 4 / eps ^ ((3 : ℝ) / 2)) * (1 - theta n)

lemma agsadamD_def (hK : 1 ≤ K) (L M : ℝ) (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (beta theta : ℕ → ℝ) (eps : ℝ) (eta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    agsadamD hK L M S f gradf beta theta eps eta x0 n =
      (-L) * beta n * (if n = 0 then (0 : ℝ) else eta (n - 1)) *
        (∫ ω, ‖adamDir (agsadamIter S f beta theta eps eta x0 ω n).m
          (agsadamIter S f beta theta eps eta x0 ω n).v eps‖ ^ 2 ∂unifSampleMeasure K hK) +
      ((1 - beta n) / Real.sqrt (M ^ 2 + eps)) *
        (∫ ω, ‖gaussianSmoothGrad (S n) (fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y)
          (agsadamIter S f beta theta eps eta x0 ω n).x‖ ^ 2 ∂unifSampleMeasure K hK) -
      (Real.sqrt (d : ℝ) * M ^ 4 / eps ^ ((3 : ℝ) / 2)) * (1 - theta n) := by
  rw [agsadamD]

/-- One-step recurrence for `agsadamTheta` under differentiable bounded-gradient components `f_k`
and `L`-smooth average `f`: `agsadamTheta (t + 1) ≥ beta t * agsadamTheta t + agsadamD t -
(M / √eps) * beta t * (if t = 0 then 0 else B_tilde (S t) (S (t - 1)))`. -/
theorem agsadam_theta_succ_ge (hK : 1 ≤ K) {L M eps : ℝ} (heps : 0 < eps)
    {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin K, ∀ x, HasGradientAt (f k) (gradf k x) x)
    (hfBar : TauCeti.HasLipschitzGrad L
      (fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y)
      (fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y))
    (hM : ∀ k x, ‖gradf k x‖ ≤ M) (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (beta : ℕ → ℝ) (hbeta : ∀ t, 0 ≤ beta t ∧ beta t ≤ 1)
    (theta : ℕ → ℝ) (htheta : ∀ t, 0 ≤ theta t ∧ theta t ≤ 1)
    (eta : ℕ → ℝ) (heta : ∀ t, 0 ≤ eta t)
    (x0 : EuclideanSpace ℝ (Fin d))
    (B_tilde : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (hB_tilde : let gradfBar := fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
      ∀ S₁ S₂ x, ‖gaussianSmoothGrad S₁ gradfBar x - gaussianSmoothGrad S₂ gradfBar x‖ ≤
        B_tilde S₁ S₂)
    (t : ℕ) :
    beta t * agsadamTheta hK S f gradf beta theta eps eta x0 t +
      agsadamD hK L M S f gradf beta theta eps eta x0 t -
      (M / Real.sqrt eps) * beta t * (if t = 0 then 0 else B_tilde (S t) (S (t - 1))) ≤
      agsadamTheta hK S f gradf beta theta eps eta x0 (t + 1) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hM_nn : 0 ≤ M := (norm_nonneg (gradf ⟨0, hK⟩ x0)).trans (hM ⟨0, hK⟩ x0)
  have hmeas : ∀ k : Fin K, Measurable (gradf k) := fun k ↦ measurable_of_hasGradientAt (hf k)
  set P := unifSampleMeasure K hK
  set st := agsadamIter S f beta theta eps eta x0
  set gradfBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
  have hgBar_bd : ∀ S' y, ‖gaussianSmoothGrad S' gradfBar y‖ ≤ M := fun S' y ↦ by
    have hbd : ∀ z, ‖gradfBar z‖ ≤ M := fun z ↦ by
      dsimp only [gradfBar]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hK_pos.le)]
      calc (K : ℝ)⁻¹ * ‖∑ k : Fin K, gradf k z‖
          ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, ‖gradf k z‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hK_pos.le)
        _ ≤ (K : ℝ)⁻¹ * ∑ _k : Fin K, M :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hM k z) (inv_nonneg.2 hK_pos.le)
        _ = M := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hK_pos.ne']
    exact norm_gaussianSmoothGrad_le_of_bounded_grad
      hfBar.continuous_grad.measurable hbd S' y
  have hm_bd : ∀ n ω, ‖(st ω n).m‖ ≤ M := fun n ω ↦
    agsadamIter_m_norm_le hf hM hM_nn S beta theta hbeta eps eta x0 ω n
  have hv_bd : ∀ n ω j, 0 ≤ (st ω n).v j ∧ (st ω n).v j ≤ M ^ 2 := fun n ω j ↦
    agsadamIter_v_bounds hf hM S beta theta htheta eps eta x0 ω n j
  have hu_bd : ∀ n ω, ‖adamDir (st ω n).m (st ω n).v eps‖ ≤ M / Real.sqrt eps := fun n ω ↦
    (norm_adamDir_le _ _ heps (fun j ↦ (hv_bd n ω j).1)).trans
      (div_le_div_of_nonneg_right (hm_bd n ω) (Real.sqrt_pos.2 heps).le)
  have hint_pref : ∀ (n : ℕ) (ψ : AgsAdamState d → ℝ),
      Integrable (fun ω ↦ ψ (st ω n)) P := fun n ψ ↦ by
    obtain ⟨g, hg⟩ := agsadamIter_prefix S f beta theta eps eta x0 n
    exact integrable_of_prefix_fun hK n _ ⟨fun p ↦ ψ (g p), fun ω ↦ congrArg ψ (hg ω)⟩
  let gCur := fun y ↦ gaussianSmoothGrad (S t) gradfBar y
  let uMid := fun ω ↦ adamDir (st ω (t + 1)).m (st ω (t + 1)).v eps
  let uLag := fun ω ↦ adamDir (st ω (t + 1)).m (st ω t).v eps
  obtain ⟨g0, hg0⟩ := agsadamIter_prefix S f beta theta eps eta x0 t
  obtain ⟨g1, hg1⟩ := agsadamIter_prefix S f beta theta eps eta x0 (t + 1)
  have hI_int : Integrable (fun ω ↦ ⟪gCur (st ω t).x, uLag ω⟫) P :=
    integrable_of_prefix_fun hK (t + 1) _
      ⟨fun p ↦ ⟪gCur (g0 fun i : Fin t ↦ p ⟨i.1, Nat.lt_succ_of_lt i.2⟩).x,
        adamDir (g1 p).m (g0 fun i : Fin t ↦ p ⟨i.1, Nat.lt_succ_of_lt i.2⟩).v eps⟫,
        fun ω ↦ by dsimp only [st, uLag]; rw [hg0 ω, hg1 ω]⟩
  have hII_int : Integrable (fun ω ↦ ⟪gCur (st ω t).x, uMid ω - uLag ω⟫) P :=
    integrable_of_prefix_fun hK (t + 1) _
      ⟨fun p ↦ ⟪gCur (g0 fun i : Fin t ↦ p ⟨i.1, Nat.lt_succ_of_lt i.2⟩).x,
        adamDir (g1 p).m (g1 p).v eps -
          adamDir (g1 p).m (g0 fun i : Fin t ↦ p ⟨i.1, Nat.lt_succ_of_lt i.2⟩).v eps⟫,
        fun ω ↦ by dsimp only [st, uMid, uLag]; rw [hg0 ω, hg1 ω]⟩
  have hsplit_eq : agsadamTheta hK S f gradf beta theta eps eta x0 (t + 1) =
      (∫ ω, ⟪gCur (st ω t).x, uLag ω⟫ ∂P) +
        (∫ ω, ⟪gCur (st ω t).x, uMid ω - uLag ω⟫ ∂P) := by
    change ∫ ω, ⟪gCur (st ω t).x, uMid ω⟫ ∂P = _
    rw [← integral_add hI_int hII_int]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only; rw [← inner_add_right, add_sub_cancel]
  have hII_ge : -(Real.sqrt (d : ℝ) * M ^ 4 / eps ^ ((3 : ℝ) / 2)) * (1 - theta t) ≤
      ∫ ω, ⟪gCur (st ω t).x, uMid ω - uLag ω⟫ ∂P := by
    have hpt : ∀ ω, -(Real.sqrt (d : ℝ) * M ^ 4 / eps ^ ((3 : ℝ) / 2)) * (1 - theta t) ≤
        ⟪gCur (st ω t).x, uMid ω - uLag ω⟫ := fun ω ↦ by
      have hg_eq : gradient (gaussianSmooth (S t) (f (ω t))) (st ω t).x =
          gaussianSmoothGrad (S t) (gradf (ω t)) (st ω t).x :=
        gradient_gaussianSmooth_of_bounded_grad (hf (ω t)) (hM (ω t)) (S t) (st ω t).x
      have hdir_le : ‖uMid ω - uLag ω‖ ≤
          (M ^ 3 / eps ^ ((3 : ℝ) / 2)) * (1 - theta t) := by
        dsimp only [uMid, uLag, st, agsadamIter_succ, agsadamStep]
        exact norm_adamDir_sub_adamDir_le _ (agsadamIter S f beta theta eps eta x0 ω t).v _
          heps hM_nn (htheta t).1 (htheta t).2 (hm_bd (t + 1) ω)
          (hg_eq ▸ norm_gaussianSmoothGrad_le_of_bounded_grad (hmeas (ω t)) (hM (ω t)) (S t) _)
          (hv_bd t ω)
      have hcs : |⟪gCur (st ω t).x, uMid ω - uLag ω⟫| ≤
          (Real.sqrt (d : ℝ) * M ^ 4 / eps ^ ((3 : ℝ) / 2)) * (1 - theta t) := by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · have hz : gCur (st ω t).x = 0 := Subsingleton.elim _ 0
          simp [hz]
        · have hd_ge : (1 : ℝ) ≤ Real.sqrt d := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
          have h1 : |⟪gCur (st ω t).x, uMid ω - uLag ω⟫| ≤
              M * ((M ^ 3 / eps ^ ((3 : ℝ) / 2)) * (1 - theta t)) :=
            (abs_real_inner_le_norm _ _).trans
              (mul_le_mul (hgBar_bd (S t) (st ω t).x) hdir_le (norm_nonneg _) hM_nn)
          have h2 : M * ((M ^ 3 / eps ^ ((3 : ℝ) / 2)) * (1 - theta t)) =
              (1 * M ^ 4 / eps ^ ((3 : ℝ) / 2)) * (1 - theta t) := by ring
          have h3 : (1 * M ^ 4 / eps ^ ((3 : ℝ) / 2)) * (1 - theta t) ≤
              (Real.sqrt (d : ℝ) * M ^ 4 / eps ^ ((3 : ℝ) / 2)) * (1 - theta t) := by
            have ht1 : 0 ≤ 1 - theta t := sub_nonneg.2 (htheta t).2
            gcongr
          linarith
      linarith [(neg_le_abs _).trans hcs]
    have h1 := integral_mono (integrable_const _) hII_int hpt
    rwa [integral_const, probReal_univ, one_smul] at h1
  let stepPoint : AgsAdamState d → Fin K → AgsAdamState d :=
    fun s k ↦ agsadamStep (S t) f (beta t) (theta t) eps (eta t) k s
  have hI_eq : ∫ ω, ⟪gCur (st ω t).x, uLag ω⟫ ∂P =
      beta t * (∫ ω, ⟪gCur (st ω t).x, adamDir (st ω t).m (st ω t).v eps⟫ ∂P) +
        (1 - beta t) * (∫ ω, ⟪gCur (st ω t).x, adamDir (gCur (st ω t).x) (st ω t).v eps⟫ ∂P) := by
    have hfact := integral_unifSampleMeasure_prefix_eval hK t
      (Z := fun ω k ↦ (st ω t, k)) (F := fun ω ↦ (st ω t, ω t))
      (fun ω k ↦ by
        simp only [Prod.mk.injEq, and_true, Function.update_self]
        dsimp only [st]
        rw [hg0 (Function.update ω t k), hg0 ω]
        congr 1; ext i; simp [Function.update_of_ne i.isLt.ne])
      ⟨fun p ↦ (g0 (fun i : Fin t ↦ p ⟨i.1, Nat.lt_succ_of_lt i.2⟩), p ⟨t, Nat.lt_succ_self t⟩),
        fun ω ↦ by dsimp only [st]; rw [hg0 ω]⟩
      (fun q : AgsAdamState d × Fin K ↦
        ⟪gCur q.1.x, adamDir (stepPoint q.1 q.2).m q.1.v eps⟫)
    have havg : (fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K,
          ⟪gCur (st ω t).x, adamDir (stepPoint (st ω t) k).m (st ω t).v eps⟫) =
        fun ω ↦ beta t * ⟪gCur (st ω t).x, adamDir (st ω t).m (st ω t).v eps⟫ +
          (1 - beta t) * ⟪gCur (st ω t).x, adamDir (gCur (st ω t).x) (st ω t).v eps⟫ := by
      ext ω
      have hgrad_sum : ∑ k : Fin K, gradient (gaussianSmooth (S t) (f k)) (st ω t).x =
          (K : ℝ) • gCur (st ω t).x := by
        have h1 : (fun k : Fin K ↦ gradient (gaussianSmooth (S t) (f k)) (st ω t).x) =
            fun k : Fin K ↦ gaussianSmoothGrad (S t) (gradf k) (st ω t).x :=
          funext fun k ↦ gradient_gaussianSmooth_of_bounded_grad (hf k) (hM k) (S t) (st ω t).x
        have havg_eq : gCur (st ω t).x =
            (K : ℝ)⁻¹ • ∑ k : Fin K, gaussianSmoothGrad (S t) (gradf k) (st ω t).x :=
          gaussianSmoothGrad_finAvg_of_bounded_grad (S t) hf hM (st ω t).x
        rw [h1, havg_eq, smul_smul, mul_inv_cancel₀ hK_pos.ne', one_smul]
      have hlin : ∀ k : Fin K,
          ⟪gCur (st ω t).x, adamDir (stepPoint (st ω t) k).m (st ω t).v eps⟫ =
            beta t * ⟪gCur (st ω t).x, adamDir (st ω t).m (st ω t).v eps⟫ +
              (1 - beta t) * ⟪gCur (st ω t).x,
                adamDir (gradient (gaussianSmooth (S t) (f k)) (st ω t).x)
                  (st ω t).v eps⟫ := fun k ↦ by
        dsimp only [stepPoint, agsadamStep]
        rw [adamDir_add_left, adamDir_smul_left, adamDir_smul_left, inner_add_right,
          real_inner_smul_right, real_inner_smul_right]
      simp_rw [hlin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have hdir_sum : ∑ k : Fin K, adamDir
            (gradient (gaussianSmooth (S t) (f k)) (st ω t).x) (st ω t).v eps =
          (K : ℝ) • adamDir (gCur (st ω t).x) (st ω t).v eps := by
        ext j
        have hpi : ∀ (s : Finset (Fin K)) (F : Fin K → EuclideanSpace ℝ (Fin d)),
            (∑ k ∈ s, F k) j = ∑ k ∈ s, (F k) j := fun s F ↦ by
          induction s using Finset.induction <;> simp [*]
        rw [hpi Finset.univ _]
        simp only [PiLp.smul_apply, smul_eq_mul, adamDir_apply, ← Finset.sum_div]
        rw [← hpi Finset.univ _, hgrad_sum, PiLp.smul_apply, smul_eq_mul, mul_div_assoc]
      rw [← inner_sum, hdir_sum, real_inner_smul_right]
      field_simp [hK_pos.ne']
    have hfact' : ∫ ω, ⟪gCur (st ω t).x, uLag ω⟫ ∂P =
        ∫ ω, (K : ℝ)⁻¹ * ∑ k : Fin K,
          ⟪gCur (st ω t).x, adamDir (stepPoint (st ω t) k).m (st ω t).v eps⟫ ∂P := hfact
    rw [hfact', havg,
      integral_add (hint_pref t fun s ↦ beta t * ⟪gCur s.x, adamDir s.m s.v eps⟫)
        (hint_pref t fun s ↦ (1 - beta t) * ⟪gCur s.x, adamDir (gCur s.x) s.v eps⟫),
      integral_const_mul, integral_const_mul]
  have hI2_ge : ((1 - beta t) / Real.sqrt (M ^ 2 + eps)) * ∫ ω, ‖gCur (st ω t).x‖ ^ 2 ∂P ≤
      (1 - beta t) * ∫ ω, ⟪gCur (st ω t).x, adamDir (gCur (st ω t).x) (st ω t).v eps⟫ ∂P := by
    have hb1 : 0 ≤ 1 - beta t := sub_nonneg.2 (hbeta t).2
    have hpt : ∀ ω, (1 - beta t) * (‖gCur (st ω t).x‖ ^ 2 / Real.sqrt (M ^ 2 + eps)) ≤
        (1 - beta t) * ⟪gCur (st ω t).x, adamDir (gCur (st ω t).x) (st ω t).v eps⟫ := fun ω ↦
      mul_le_mul_of_nonneg_left
        (inner_self_adamDir_ge (gCur (st ω t).x) (st ω t).v heps (hv_bd t ω)) hb1
    have h1 := integral_mono
      (hint_pref t fun s ↦ (1 - beta t) * (‖gCur s.x‖ ^ 2 / Real.sqrt (M ^ 2 + eps)))
      (hint_pref t fun s ↦ (1 - beta t) * ⟪gCur s.x, adamDir (gCur s.x) s.v eps⟫) hpt
    rw [integral_const_mul, integral_div, integral_const_mul] at h1
    refine le_trans ?_ h1
    ring_nf; rfl
  have hI1_ge : beta t * agsadamTheta hK S f gradf beta theta eps eta x0 t -
      L * beta t * (if t = 0 then (0 : ℝ) else eta (t - 1)) *
        ∫ ω, ‖adamDir (st ω t).m (st ω t).v eps‖ ^ 2 ∂P -
      (M / Real.sqrt eps) * beta t * (if t = 0 then 0 else B_tilde (S t) (S (t - 1))) ≤
      beta t * ∫ ω, ⟪gCur (st ω t).x, adamDir (st ω t).m (st ω t).v eps⟫ ∂P := by
    rcases t with _ | n
    · have h0 : ∫ ω, ⟪gCur (st ω 0).x, adamDir (st ω 0).m (st ω 0).v eps⟫ ∂P = 0 := by
        simp [st]
      simp only [agsadamTheta, ↓reduceIte, mul_zero, zero_mul, sub_self, h0, le_refl]
    · set gPrev := fun y ↦ gaussianSmoothGrad (S n) gradfBar y
      set uPrev := fun ω ↦ adamDir (st ω (n + 1)).m (st ω (n + 1)).v eps
      have hS_smooth := gaussianSmooth_hasLipschitzGrad hfBar (S n)
      have hpt : ∀ ω, ⟪gPrev (st ω n).x, uPrev ω⟫ -
          (L * eta n * ‖uPrev ω‖ ^ 2 + (M / Real.sqrt eps) * B_tilde (S (n + 1)) (S n)) ≤
          ⟪gCur (st ω (n + 1)).x, uPrev ω⟫ := fun ω ↦ by
        have hdiff_le : ‖gCur (st ω (n + 1)).x - gPrev (st ω n).x‖ ≤
            L * eta n * ‖uPrev ω‖ + B_tilde (S (n + 1)) (S n) := by
          have h1 : ‖gCur (st ω (n + 1)).x - gPrev (st ω n).x‖ ≤
              ‖gPrev (st ω (n + 1)).x - gPrev (st ω n).x‖ +
                ‖gCur (st ω (n + 1)).x - gPrev (st ω (n + 1)).x‖ := by
            simpa using norm_add_le (gPrev (st ω (n + 1)).x - gPrev (st ω n).x)
              (gCur (st ω (n + 1)).x - gPrev (st ω (n + 1)).x)
          have hx_diff : (st ω (n + 1)).x - (st ω n).x = -(eta n • uPrev ω) := by
            simp only [st, agsadamIter_succ, agsadamStep, uPrev]; abel
          have hlip : ‖gPrev (st ω (n + 1)).x - gPrev (st ω n).x‖ ≤ L * eta n * ‖uPrev ω‖ := by
            refine (hS_smooth.lipschitz (st ω (n + 1)).x (st ω n).x).trans_eq ?_
            rw [hx_diff, norm_neg, norm_smul, Real.norm_of_nonneg (heta n), mul_assoc]
          have hsw : ‖gCur (st ω (n + 1)).x - gPrev (st ω (n + 1)).x‖ ≤
              B_tilde (S (n + 1)) (S n) :=
            hB_tilde (S (n + 1)) (S n) (st ω (n + 1)).x
          linarith
        have hcs : |⟪gCur (st ω (n + 1)).x - gPrev (st ω n).x, uPrev ω⟫| ≤
            L * eta n * ‖uPrev ω‖ ^ 2 +
              (M / Real.sqrt eps) * B_tilde (S (n + 1)) (S n) := by
          have h1 := (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right hdiff_le (norm_nonneg (uPrev ω)))
          have h2 : ‖uPrev ω‖ * B_tilde (S (n + 1)) (S n) ≤
              (M / Real.sqrt eps) * B_tilde (S (n + 1)) (S n) := by
            have hBnn : 0 ≤ B_tilde (S (n + 1)) (S n) :=
              (norm_nonneg _).trans (hB_tilde (S (n + 1)) (S n) x0)
            exact mul_le_mul_of_nonneg_right (hu_bd (n + 1) ω) hBnn
          nlinarith
        have heq : ⟪gCur (st ω (n + 1)).x, uPrev ω⟫ =
            ⟪gPrev (st ω n).x, uPrev ω⟫ +
              ⟪gCur (st ω (n + 1)).x - gPrev (st ω n).x, uPrev ω⟫ := by
          rw [← inner_add_left]; congr 1; abel
        linarith [(neg_le_abs _).trans hcs]
      obtain ⟨gp, hgp⟩ := agsadamIter_prefix S f beta theta eps eta x0 n
      have hint_lhs : Integrable (fun ω ↦ ⟪gPrev (st ω n).x, uPrev ω⟫ -
          (L * eta n * ‖uPrev ω‖ ^ 2 +
            (M / Real.sqrt eps) * B_tilde (S (n + 1)) (S n))) P :=
        integrable_of_prefix_fun hK (n + 1) _
          ⟨fun p ↦ ⟪gPrev (gp fun i : Fin n ↦ p ⟨i.1, Nat.lt_succ_of_lt i.2⟩).x,
              adamDir (g0 p).m (g0 p).v eps⟫ -
            (L * eta n * ‖adamDir (g0 p).m (g0 p).v eps‖ ^ 2 +
              (M / Real.sqrt eps) * B_tilde (S (n + 1)) (S n)),
            fun ω ↦ by dsimp only [st, uPrev]; rw [hgp ω, hg0 ω]⟩
      have h1 := integral_mono hint_lhs
        (hint_pref (n + 1) fun s ↦ ⟪gCur s.x, adamDir s.m s.v eps⟫) hpt
      have hint_inner : Integrable (fun ω ↦ ⟪gPrev (st ω n).x, uPrev ω⟫) P :=
        integrable_of_prefix_fun hK (n + 1) _
          ⟨fun p ↦ ⟪gPrev (gp fun i : Fin n ↦ p ⟨i.1, Nat.lt_succ_of_lt i.2⟩).x,
              adamDir (g0 p).m (g0 p).v eps⟫,
            fun ω ↦ by dsimp only [st, uPrev]; rw [hgp ω, hg0 ω]⟩
      have hint_err : Integrable (fun ω ↦ L * eta n * ‖uPrev ω‖ ^ 2 +
          (M / Real.sqrt eps) * B_tilde (S (n + 1)) (S n)) P :=
        ((hint_pref (n + 1) fun s ↦ ‖adamDir s.m s.v eps‖ ^ 2).const_mul (L * eta n)).add
          (integrable_const _)
      rw [integral_sub hint_inner hint_err,
        integral_add ((hint_pref (n + 1) fun s ↦ ‖adamDir s.m s.v eps‖ ^ 2).const_mul _)
          (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, one_smul] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (hbeta (n + 1)).1
      have htheta_eq : agsadamTheta hK S f gradf beta theta eps eta x0 (n + 1) =
          ∫ ω, ⟪gPrev (st ω n).x, uPrev ω⟫ ∂P := rfl
      have heta_eq : (if n + 1 = 0 then (0 : ℝ) else eta (n + 1 - 1)) = eta n := rfl
      have hB_eq : (if n + 1 = 0 then (0 : ℝ) else B_tilde (S (n + 1)) (S (n + 1 - 1))) =
          B_tilde (S (n + 1)) (S n) := rfl
      rw [htheta_eq, heta_eq, hB_eq]
      linarith
  dsimp only [agsadamD]
  linarith

/-- Unrolled lower bound on `𝔼[⟪∇ f_{S t}(x_t), adamDir m_{t+1} v_{t+1} eps⟫]` for all
`t : ℕ`, under differentiable bounded-gradient components `f_k` and `L`-smooth average `f`. -/
theorem agsadam_inner_prod_lower_bound (hK : 1 ≤ K) {L M eps : ℝ} (heps : 0 < eps)
    {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin K, ∀ x, HasGradientAt (f k) (gradf k x) x)
    (hfBar : TauCeti.HasLipschitzGrad L
      (fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y)
      (fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y))
    (hM : ∀ k x, ‖gradf k x‖ ≤ M) (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (beta : ℕ → ℝ) (hbeta : ∀ t, 0 ≤ beta t ∧ beta t ≤ 1)
    (theta : ℕ → ℝ) (htheta : ∀ t, 0 ≤ theta t ∧ theta t ≤ 1)
    (eta : ℕ → ℝ) (heta : ∀ t, 0 ≤ eta t)
    (x0 : EuclideanSpace ℝ (Fin d))
    (B_tilde : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (hB_tilde : let gradfBar := fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
      ∀ S₁ S₂ x, ‖gaussianSmoothGrad S₁ gradfBar x - gaussianSmoothGrad S₂ gradfBar x‖ ≤
        B_tilde S₁ S₂)
    (t : ℕ) :
    let D := agsadamD hK L M S f gradf beta theta eps eta x0
    ∑ i ∈ Finset.range (t + 1), (∏ j ∈ Finset.Ico (i + 1) (t + 1), beta j) * D i -
      (M / Real.sqrt eps) * ∑ i ∈ Finset.range t,
        (∏ j ∈ Finset.Ico (i + 1) (t + 1), beta j) * B_tilde (S (i + 1)) (S i) ≤
      agsadamTheta hK S f gradf beta theta eps eta x0 (t + 1) := by
  intro D
  induction t with
  | zero =>
    have hstep := agsadam_theta_succ_ge hK heps hf hfBar hM S beta hbeta theta htheta eta heta x0
      B_tilde hB_tilde 0
    simp only [Finset.range_one, Finset.sum_singleton, Finset.Ico_self, Finset.prod_empty,
      one_mul, Finset.range_zero, Finset.sum_empty, agsadamTheta, ↓reduceIte, mul_zero,
      zero_add, sub_zero] at hstep ⊢
    exact hstep
  | succ t ih =>
    have hstep := agsadam_theta_succ_ge hK heps hf hfBar hM S beta hbeta theta htheta eta heta x0
      B_tilde hB_tilde (t + 1)
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one] at hstep
    have hmul : beta (t + 1) * (∑ i ∈ Finset.range (t + 1),
          (∏ j ∈ Finset.Ico (i + 1) (t + 1), beta j) * D i -
          (M / Real.sqrt eps) * ∑ i ∈ Finset.range t,
            (∏ j ∈ Finset.Ico (i + 1) (t + 1), beta j) * B_tilde (S (i + 1)) (S i)) ≤
        beta (t + 1) * agsadamTheta hK S f gradf beta theta eps eta x0 (t + 1) :=
      mul_le_mul_of_nonneg_left ih (hbeta (t + 1)).1
    have hD_split : ∑ i ∈ Finset.range (t + 2),
          (∏ j ∈ Finset.Ico (i + 1) (t + 2), beta j) * D i =
        beta (t + 1) * ∑ i ∈ Finset.range (t + 1),
          (∏ j ∈ Finset.Ico (i + 1) (t + 1), beta j) * D i + D (t + 1) := by
      rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, one_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.prod_Ico_succ_top (Finset.mem_range.1 hi) beta]; ring
    have hB_split : ∑ i ∈ Finset.range (t + 1),
          (∏ j ∈ Finset.Ico (i + 1) (t + 2), beta j) * B_tilde (S (i + 1)) (S i) =
        beta (t + 1) * ∑ i ∈ Finset.range t,
          (∏ j ∈ Finset.Ico (i + 1) (t + 1), beta j) * B_tilde (S (i + 1)) (S i) +
          beta (t + 1) * B_tilde (S (t + 1)) (S t) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      have htop : ∏ j ∈ Finset.Ico (t + 1) (t + 2), beta j = beta (t + 1) := by
        rw [Finset.prod_Ico_succ_top le_rfl beta, Finset.Ico_self, Finset.prod_empty, one_mul]
      rw [htop]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : i + 1 ≤ t + 1 := Nat.succ_le_succ (Finset.mem_range.1 hi).le
      rw [Finset.prod_Ico_succ_top hi1 beta]; ring
    rw [hD_split, hB_split]
    linarith

end AdamLemma19

section DoubleSumBounds

private lemma sum_range_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, r ^ k ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  induction m with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    exact inv_nonneg.2 h1r.le
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have heq : ∑ k ∈ Finset.range m, r ^ (k + 1) = r * ∑ k ∈ Finset.range m, r ^ k := by
      simp_rw [pow_succ', ← Finset.mul_sum]
    rw [heq, pow_zero]
    have hstep : r * ∑ k ∈ Finset.range m, r ^ k + 1 ≤ r * (1 - r)⁻¹ + 1 :=
      add_le_add_left (mul_le_mul_of_nonneg_left ih hr0) 1
    refine hstep.trans_eq ?_
    field_simp [h1r.ne']
    ring

private lemma sum_range_geom_succ_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, r ^ (k + 1) ≤ r / (1 - r) := by
  have heq : ∑ k ∈ Finset.range m, r ^ (k + 1) = r * ∑ k ∈ Finset.range m, r ^ k := by
    simp_rw [pow_succ', ← Finset.mul_sum]
  rw [heq, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (sum_range_geom_le hr0 hr1 m) hr0

private lemma sum_range_geom_sub_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℕ) :
    ∑ i ∈ Finset.range t, r ^ (t - i) ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  induction t with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    exact div_nonneg hr0 h1r.le
  | succ t ih =>
    rw [Finset.sum_range_succ, show t + 1 - t = 1 by omega, pow_one]
    have hpow : ∑ i ∈ Finset.range t, r ^ (t + 1 - i) = r * ∑ i ∈ Finset.range t, r ^ (t - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hit : i < t := Finset.mem_range.1 hi
      rw [show t + 1 - i = (t - i) + 1 by omega, pow_succ']
    rw [hpow]
    have hstep : r * ∑ i ∈ Finset.range t, r ^ (t - i) + r ≤ r * (r / (1 - r)) + r :=
      add_le_add_left (mul_le_mul_of_nonneg_left ih hr0) r
    refine hstep.trans_eq ?_
    field_simp [h1r.ne']
    ring

/-- Geometric double-sum bound `∑_{t < T} η_t ∑_{i < t} r^{t-i} η_i ≤ (r / (1 - r)) ∑_{t < T} η_t^2`
for `0 ≤ r < 1`. -/
lemma sum_eta_mul_geom_sum_lt_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {eta : ℕ → ℝ} (T : ℕ) :
    ∑ t ∈ Finset.range T, eta t * ∑ i ∈ Finset.range t, r ^ (t - i) * eta i ≤
      (r / (1 - r)) * ∑ t ∈ Finset.range T, eta t ^ 2 := by
  have hamgm : ∀ t i, r ^ (t - i) * (eta t * eta i) ≤
      (1 / 2 : ℝ) * (r ^ (t - i) * eta t ^ 2 + r ^ (t - i) * eta i ^ 2) := fun t i ↦ by
    have hsq : 2 * (eta t * eta i) ≤ eta t ^ 2 + eta i ^ 2 := by
      nlinarith [sq_nonneg (eta t - eta i)]
    have hrpow : 0 ≤ r ^ (t - i) := pow_nonneg hr0 _
    nlinarith
  have hstep1 : ∑ t ∈ Finset.range T, eta t * ∑ i ∈ Finset.range t, r ^ (t - i) * eta i ≤
      (1 / 2 : ℝ) * ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range t,
        (r ^ (t - i) * eta t ^ 2 + r ^ (t - i) * eta i ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [mul_assoc, mul_left_comm] using hamgm t i
  have hsplit : ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range t,
        (r ^ (t - i) * eta t ^ 2 + r ^ (t - i) * eta i ^ 2) =
      (∑ t ∈ Finset.range T, eta t ^ 2 * ∑ i ∈ Finset.range t, r ^ (t - i)) +
        ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range t, r ^ (t - i) * eta i ^ 2 := by
    simp_rw [Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hswap : ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range t, r ^ (t - i) * eta i ^ 2 =
      ∑ i ∈ Finset.range T, eta i ^ 2 * ∑ t ∈ Finset.Ico (i + 1) T, r ^ (t - i) := by
    have hL : ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range t, r ^ (t - i) * eta i ^ 2 =
        ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range T,
          (if i < t then r ^ (t - i) * eta i ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htT : t < T := Finset.mem_range.1 ht
      have hfilt : Finset.range t = (Finset.range T).filter (fun i ↦ i < t) := by
        ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
      rw [hfilt, Finset.sum_filter]
    have hR : ∀ i ∈ Finset.range T,
        eta i ^ 2 * ∑ t ∈ Finset.Ico (i + 1) T, r ^ (t - i) =
          ∑ t ∈ Finset.range T, (if i < t then r ^ (t - i) * eta i ^ 2 else 0) := by
      intro i _
      have hfilt : Finset.Ico (i + 1) T = (Finset.range T).filter (fun t ↦ i < t) := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> ring
    rw [hL, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi ↦ (hR i hi).symm
  have hB1 : ∑ t ∈ Finset.range T, eta t ^ 2 * ∑ i ∈ Finset.range t, r ^ (t - i) ≤
      (r / (1 - r)) * ∑ t ∈ Finset.range T, eta t ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [mul_comm (r / (1 - r))]
    exact mul_le_mul_of_nonneg_left (sum_range_geom_sub_le hr0 hr1 t) (sq_nonneg _)
  have hB2 : ∑ i ∈ Finset.range T, eta i ^ 2 * ∑ t ∈ Finset.Ico (i + 1) T, r ^ (t - i) ≤
      (r / (1 - r)) * ∑ i ∈ Finset.range T, eta i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hinner : ∑ t ∈ Finset.Ico (i + 1) T, r ^ (t - i) ≤ r / (1 - r) := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hcongr : ∑ k ∈ Finset.range (T - (i + 1)), r ^ (i + 1 + k - i) =
          ∑ k ∈ Finset.range (T - (i + 1)), r ^ (k + 1) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1; omega
      rw [hcongr]
      exact sum_range_geom_succ_le hr0 hr1 _
    rw [mul_comm (r / (1 - r))]
    exact mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
  have hhalf : (1 / 2 : ℝ) * ((r / (1 - r)) * ∑ t ∈ Finset.range T, eta t ^ 2 +
      (r / (1 - r)) * ∑ t ∈ Finset.range T, eta t ^ 2) =
      (r / (1 - r)) * ∑ t ∈ Finset.range T, eta t ^ 2 := by ring
  linarith

/-- Geometric double-sum bound under `η_t = Θ(α_t)` for antitone `α`:
`∑_{t < T} η_t ∑_{i ≤ t} r^{t-i} w_i ≤ (C̃_0 / (C_0 * (1 - r))) ∑_{i < T} η_i w_i`. -/
lemma sum_eta_mul_geom_sum_le_of_antitone {r C0 Ctilde0 : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hC0 : 0 < C0) (hC0_le : C0 ≤ Ctilde0) {eta alpha w : ℕ → ℝ} (heta_nn : ∀ t, 0 ≤ eta t)
    (halpha : Antitone alpha)
    (heta_alpha : ∀ t, C0 * alpha t ≤ eta t ∧ eta t ≤ Ctilde0 * alpha t)
    (hw : ∀ t, 0 ≤ w t) (T : ℕ) :
    ∑ t ∈ Finset.range T, eta t * ∑ i ∈ Finset.range (t + 1), r ^ (t - i) * w i ≤
      (Ctilde0 / (C0 * (1 - r))) * ∑ i ∈ Finset.range T, eta i * w i := by
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have hCtilde_nn : 0 ≤ Ctilde0 := hC0.le.trans hC0_le
  have hratio_nn : 0 ≤ Ctilde0 / C0 := div_nonneg hCtilde_nn hC0.le
  have heta_ratio : ∀ {i t : ℕ}, i ≤ t → eta t ≤ (Ctilde0 / C0) * eta i := fun {i t} hit ↦ by
    calc eta t ≤ Ctilde0 * alpha t := (heta_alpha t).2
      _ ≤ Ctilde0 * alpha i := mul_le_mul_of_nonneg_left (halpha hit) hCtilde_nn
      _ = (Ctilde0 / C0) * (C0 * alpha i) := by field_simp [hC0.ne']
      _ ≤ (Ctilde0 / C0) * eta i := mul_le_mul_of_nonneg_left (heta_alpha i).1 hratio_nn
  have hpt : ∑ t ∈ Finset.range T, eta t * ∑ i ∈ Finset.range (t + 1), r ^ (t - i) * w i ≤
      (Ctilde0 / C0) * ∑ t ∈ Finset.range T,
        ∑ i ∈ Finset.range (t + 1), r ^ (t - i) * (eta i * w i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hit : i ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hrw : 0 ≤ r ^ (t - i) * w i := mul_nonneg (pow_nonneg hr0 _) (hw i)
    calc eta t * (r ^ (t - i) * w i) ≤ ((Ctilde0 / C0) * eta i) * (r ^ (t - i) * w i) :=
          mul_le_mul_of_nonneg_right (heta_ratio hit) hrw
      _ = (Ctilde0 / C0) * (r ^ (t - i) * (eta i * w i)) := by ring
  have hswap : ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range (t + 1), r ^ (t - i) * (eta i * w i) =
      ∑ i ∈ Finset.range T, (eta i * w i) * ∑ t ∈ Finset.Ico i T, r ^ (t - i) := by
    have hL : ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range (t + 1), r ^ (t - i) * (eta i * w i) =
        ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range T,
          (if i ≤ t then r ^ (t - i) * (eta i * w i) else 0) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htT : t < T := Finset.mem_range.1 ht
      have hfilt : Finset.range (t + 1) = (Finset.range T).filter (fun i ↦ i ≤ t) := by
        ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
      rw [hfilt, Finset.sum_filter]
    have hR : ∀ i ∈ Finset.range T,
        (eta i * w i) * ∑ t ∈ Finset.Ico i T, r ^ (t - i) =
          ∑ t ∈ Finset.range T, (if i ≤ t then r ^ (t - i) * (eta i * w i) else 0) := by
      intro i _
      have hfilt : Finset.Ico i T = (Finset.range T).filter (fun t ↦ i ≤ t) := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> ring
    rw [hL, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi ↦ (hR i hi).symm
  have hbd : ∑ i ∈ Finset.range T, (eta i * w i) * ∑ t ∈ Finset.Ico i T, r ^ (t - i) ≤
      (1 - r)⁻¹ * ∑ i ∈ Finset.range T, eta i * w i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hge : 0 ≤ eta i * w i := mul_nonneg (heta_nn i) (hw i)
    have hgeom : ∑ t ∈ Finset.Ico i T, r ^ (t - i) ≤ (1 - r)⁻¹ := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hcongr : ∑ k ∈ Finset.range (T - i), r ^ (i + k - i) =
          ∑ k ∈ Finset.range (T - i), r ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1; omega
      rw [hcongr]
      exact sum_range_geom_le hr0 hr1 _
    rw [mul_comm (1 - r)⁻¹]
    exact mul_le_mul_of_nonneg_left hgeom hge
  calc ∑ t ∈ Finset.range T, eta t * ∑ i ∈ Finset.range (t + 1), r ^ (t - i) * w i
      ≤ (Ctilde0 / C0) * ∑ i ∈ Finset.range T, (eta i * w i) *
          ∑ t ∈ Finset.Ico i T, r ^ (t - i) := by rw [← hswap]; exact hpt
    _ ≤ (Ctilde0 / C0) * ((1 - r)⁻¹ * ∑ i ∈ Finset.range T, eta i * w i) :=
        mul_le_mul_of_nonneg_left hbd hratio_nn
    _ = (Ctilde0 / (C0 * (1 - r))) * ∑ i ∈ Finset.range T, eta i * w i := by
        field_simp [hC0.ne', h1r.ne']

end DoubleSumBounds

end Papers.arxiv_2411_11747

end
