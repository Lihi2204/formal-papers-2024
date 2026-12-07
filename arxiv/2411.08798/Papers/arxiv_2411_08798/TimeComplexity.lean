module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berfin Şimşek, Amire Bendjeddou, Daniel
   Hsu, "Learning Gaussian Multi-Index Models with Gradient Flow: Time Complexity and
   Directional Convergence", arXiv:2411.08798 (v2), https://arxiv.org/abs/2411.08798v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2411_08798.Reparameterization

import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Time Complexity of Gaussian Multi-Index Gradient Flow

Formalizes Section 2.1 and
Appendix B.1 of Şimşek–Bendjeddou–Hsu (`arXiv:2411.08798v2`) under standard Lean
axioms.

## Main declarations

* `ellipsoidNormSq`, `ellipsoidNorm`: quadratic metric $s_2(u) = u^T A^{-1} u$ and
  $S(u) = \sqrt{u^T A^{-1} u}$.
* `eq_hoelder_l2`, `eq_hoelder_l2_nat`: Hölder comparison
  $k^{1 - p/2} \|u\|_2^p \le \sum_{j=1}^k u_j^p \le \|u\|_2^p$ for $u_j \ge 0$ and $p \ge 2$
  (`eq:hoelder-l2`).
* `eq_l2_matrix_norm`, `ellipsoidNorm_l2_bounds`, `eq_l2_matrix_norm_eigenvalues`: spectral
  comparison $\lambda_{\min} (u^T A^{-1} u) \le \|u\|_2^2 \le \lambda_{\max} (u^T A^{-1} u)$
  (`eq:l2-matrix-norm`).
* `hasDerivWithinAt_ellipsoidNormSq`: exact time derivative of $s_2(u(t))$ along the projected
  Hermite-series ODE (`eq:matrix-derivative`, `eq:s2-sum`).
* `deriv_ellipsoidNormSq_bounds`, `deriv_ellipsoidNormSq_bounds_half`: upper and lower
  differential inequalities bounding $\frac{d}{dt} s_2(u(t))$ in terms of $s_2(u(t))^{p^*/2}$.
* `time_complexity_p_ge_3`, `time_complexity_p_eq_2`: non-asymptotic necessary and sufficient
  hitting-time bounds for $p^* \ge 3$ and $p^* = 2$ (`thm:time-complexity`,
  `thm:time-complexity-app`).
* `time_complexity_isTheta_p_ge_3`, `time_complexity_isTheta_p_eq_2`,
  `l2_time_complexity_isTheta_p_ge_3`, `l2_time_complexity_isTheta_p_eq_2`: high-dimensional
  `Asymptotics.IsTheta` characterizations $\Theta(d^{p^*/2 - 1})$ and $\Theta(\log d)$ when
  $b_0(d) = \Theta(d^{-1})$.

## Source correspondence

`aistats.tex` (`arXiv:2411.08798v2`): Section 2.1 (lines 245–303)
and Appendix B.1 (lines 753–826).
-/

public section

namespace Papers.arxiv_2411_08798

open Filter Matrix Asymptotics
open scoped Topology InnerProductSpace RealInnerProductSpace

/-! ### Ellipsoidal Norm and Norm Comparison Inequalities -/

section NormBounds

/-- Squared ellipsoidal norm $s_2(u) = u^T A^{-1} u$ induced by $A^{-1}$
(`sec:time-complexity-app`). -/
noncomputable def ellipsoidNormSq {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ) : ℝ :=
  dotProduct u (A⁻¹ *ᵥ u)

/-- Definitional expansion of `ellipsoidNormSq`. -/
theorem ellipsoidNormSq_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    ellipsoidNormSq A = fun u ↦ dotProduct u (A⁻¹ *ᵥ u) := by rfl

/-- Evaluation of `ellipsoidNormSq`. -/
@[simp, grind =]
theorem ellipsoidNormSq_apply {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ) :
    ellipsoidNormSq A u = dotProduct u (A⁻¹ *ᵥ u) := by rfl

/-- Membership in `ellipsoidDomain A` in terms of `ellipsoidNormSq`. -/
theorem mem_ellipsoidDomain_iff_ellipsoidNormSq {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    {u : Fin k → ℝ} : u ∈ ellipsoidDomain A ↔ ellipsoidNormSq A u ≤ 1 := by rfl

/-- Generalized Euclidean norm $S(u) = \sqrt{u^T A^{-1} u}$ (`thm:time-complexity`). -/
noncomputable def ellipsoidNorm {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ) : ℝ :=
  Real.sqrt (ellipsoidNormSq A u)

/-- Definitional expansion of `ellipsoidNorm`. -/
theorem ellipsoidNorm_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    ellipsoidNorm A = fun u ↦ Real.sqrt (ellipsoidNormSq A u) := by rfl

/-- Evaluation of `ellipsoidNorm`. -/
@[simp, grind =]
theorem ellipsoidNorm_apply {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ) :
    ellipsoidNorm A u = Real.sqrt (ellipsoidNormSq A u) := by rfl

private lemma euclidean_norm_sq_eq_sum_sq {k : ℕ} (u : Fin k → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = ∑ j : Fin k, u j ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma euclidean_norm_sq_eq_dotProduct {k : ℕ} (u : Fin k → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = dotProduct u u := by
  rw [euclidean_norm_sq_eq_sum_sq]; simp [dotProduct, sq]

/-- Nonnegativity of `ellipsoidNormSq A u` when `A` is positive definite. -/
theorem ellipsoidNormSq_nonneg {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef)
    (u : Fin k → ℝ) : 0 ≤ ellipsoidNormSq A u := by
  rw [ellipsoidNormSq_apply]; simpa using hA.inv.posSemidef.dotProduct_mulVec_nonneg u

/-- Strict positivity of `ellipsoidNormSq A u` when `A` is positive definite and `u ≠ 0`. -/
theorem ellipsoidNormSq_pos {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef)
    {u : Fin k → ℝ} (hu : u ≠ 0) : 0 < ellipsoidNormSq A u := by
  rw [ellipsoidNormSq_apply]; simpa using hA.inv.re_dotProduct_pos hu

/-- `S(u)^2 = s_2(u)` when `A` is positive definite. -/
theorem sq_ellipsoidNorm {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef)
    (u : Fin k → ℝ) : ellipsoidNorm A u ^ 2 = ellipsoidNormSq A u := by
  rw [ellipsoidNorm_apply, Real.sq_sqrt (ellipsoidNormSq_nonneg hA u)]

/-- **Hölder / $\ell_p$–$\ell_2$ norm inequality (`eq:hoelder-l2`)**: for $k \ge 1$, $u_j \ge 0$,
and real $p \ge 2$,
$k^{1 - p/2} \|u\|_2^p \le \sum_{j=1}^k u_j^p \le \|u\|_2^p$. -/
theorem eq_hoelder_l2 {k : ℕ} (hk : 1 ≤ k) {u : Fin k → ℝ} (hu : ∀ j : Fin k, 0 ≤ u j)
    {p : ℝ} (hp : 2 ≤ p) :
    (k : ℝ) ^ (1 - p / 2) * ‖WithLp.toLp 2 u‖ ^ p ≤ ∑ j : Fin k, u j ^ p ∧
      ∑ j : Fin k, u j ^ p ≤ ‖WithLp.toLp 2 u‖ ^ p := by
  let z : Fin k → ℝ := fun j ↦ u j ^ 2
  have hz : ∀ j : Fin k, 0 ≤ z j := fun j ↦ sq_nonneg (u j)
  have hq : 1 ≤ p / 2 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hnorm_p : ‖WithLp.toLp 2 u‖ ^ p = (∑ j : Fin k, z j) ^ (p / 2) := by
    have hsq : ‖WithLp.toLp 2 u‖ ^ (2 : ℝ) = ∑ j : Fin k, z j := by
      rw [Real.rpow_two, euclidean_norm_sq_eq_sum_sq]
    rw [← hsq, ← Real.rpow_mul (norm_nonneg _)]; ring_nf
  have hterm_p : ∀ j : Fin k, z j ^ (p / 2) = u j ^ p := fun j ↦ by
    dsimp only [z]; rw [← Real.rpow_natCast (u j) 2, ← Real.rpow_mul (hu j)]; ring_nf
  refine ⟨?_, ?_⟩
  · let w : Fin k → ℝ := fun _ ↦ (k : ℝ)⁻¹
    have hj := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w z
      (fun _ _ ↦ inv_nonneg.mpr hk_pos.le) (by simp [w, hk_pos.ne']) (fun j _ ↦ hz j) hq
    dsimp only [w] at hj; simp_rw [← Finset.mul_sum, hterm_p] at hj
    rw [Real.mul_rpow (inv_nonneg.mpr hk_pos.le) (Finset.sum_nonneg fun j _ ↦ hz j),
      Real.inv_rpow hk_pos.le, ← Real.rpow_neg hk_pos.le, ← hnorm_p] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hk_pos.le
    rw [mul_inv_cancel_left₀ hk_pos.ne', ← mul_assoc] at hmul
    exact (le_of_eq (by rw [sub_eq_add_neg, Real.rpow_add hk_pos, Real.rpow_one])).trans hmul
  · rw [hnorm_p]; simp_rw [← hterm_p]
    let S : ℝ := ∑ j : Fin k, z j
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun j _ ↦ hz j) with hS0 | hS_pos
    · have hz0 : ∀ j : Fin k, z j = 0 := fun j ↦
        le_antisymm ((Finset.single_le_sum (fun i _ ↦ hz i) (Finset.mem_univ j)).trans hS0.symm.le)
          (hz j)
      simp [hz0, Real.zero_rpow (by linarith : p / 2 ≠ 0)]
    · have hsum_div : ∑ j : Fin k, (z j / S) ^ (p / 2) ≤ 1 := by
        calc ∑ j : Fin k, (z j / S) ^ (p / 2)
            ≤ ∑ j : Fin k, z j / S := Finset.sum_le_sum fun j _ ↦ by
              rcases eq_or_lt_of_le (hz j) with h0 | hpos
              · simp [← h0, Real.zero_rpow (by linarith : p / 2 ≠ 0)]
              · simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hpos hS_pos)
                  ((div_le_one hS_pos).mpr
                    (Finset.single_le_sum (fun i _ ↦ hz i) (Finset.mem_univ j))) hq
          _ = (∑ j : Fin k, z j) / S := (Finset.sum_div _ _ _).symm
          _ = 1 := div_self hS_pos.ne'
      have hmul := mul_le_mul_of_nonneg_right hsum_div (Real.rpow_nonneg hS_pos.le (p / 2))
      rw [one_mul, Finset.sum_mul] at hmul
      refine (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)).trans hmul
      rw [Real.div_rpow (hz j) hS_pos.le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hS_pos (p / 2)).ne']

/-- Natural-exponent specialization of `eq_hoelder_l2` for integer $p \ge 2$. -/
theorem eq_hoelder_l2_nat {k : ℕ} (hk : 1 ≤ k) {u : Fin k → ℝ} (hu : ∀ j : Fin k, 0 ≤ u j)
    {p : ℕ} (hp : 2 ≤ p) :
    (k : ℝ) ^ (1 - (p : ℝ) / 2) * ‖WithLp.toLp 2 u‖ ^ p ≤ ∑ j : Fin k, u j ^ p ∧
      ∑ j : Fin k, u j ^ p ≤ ‖WithLp.toLp 2 u‖ ^ p := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  simpa only [Real.rpow_natCast] using eq_hoelder_l2 hk hu hp_real

/-- **Quadratic-form / $\ell_2$ norm bounds (`eq:l2-matrix-norm`)**: if $A$ is real symmetric
positive definite (`A.PosDef`) and satisfies
$\lambda_{\min} \|x\|_2^2 \le x^T A x \le \lambda_{\max} \|x\|_2^2$ with $\lambda_{\min},
\lambda_{\max} > 0$, then
$\lambda_{\min} (u^T A^{-1} u) \le \|u\|_2^2 \le \lambda_{\max} (u^T A^{-1} u)$. -/
theorem eq_l2_matrix_norm {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef)
    {lam_min lam_max : ℝ} (hlam_min : 0 < lam_min) (hlam_max : 0 < lam_max)
    (hquad : ∀ x : Fin k → ℝ,
      lam_min * ‖WithLp.toLp 2 x‖ ^ 2 ≤ dotProduct x (A *ᵥ x) ∧
        dotProduct x (A *ᵥ x) ≤ lam_max * ‖WithLp.toLp 2 x‖ ^ 2)
    (u : Fin k → ℝ) :
    lam_min * ellipsoidNormSq A u ≤ ‖WithLp.toLp 2 u‖ ^ 2 ∧
      ‖WithLp.toLp 2 u‖ ^ 2 ≤ lam_max * ellipsoidNormSq A u := by
  have hSymm : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA.isHermitian
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  let y : Fin k → ℝ := A⁻¹ *ᵥ u
  have hAy : A *ᵥ y = u := by
    dsimp only [y]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have hs2_eq : ellipsoidNormSq A u = dotProduct y (A *ᵥ y) := by
    rw [ellipsoidNormSq_apply, show A⁻¹ *ᵥ u = y from rfl, hAy, dotProduct_comm]
  have hyA := (hquad y).1; have huA := (hquad u).2
  rw [euclidean_norm_sq_eq_dotProduct] at hyA huA ⊢; rw [hs2_eq]
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ dotProduct (u - lam_min • y) (u - lam_min • y) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hexp : dotProduct (u - lam_min • y) (u - lam_min • y) =
        dotProduct u u - 2 * lam_min * dotProduct y (A *ᵥ y) + lam_min ^ 2 * dotProduct y y := by
      rw [hAy, dotProduct_sub, sub_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_smul,
        dotProduct_smul, smul_dotProduct, dotProduct_comm u y]
      simp only [smul_eq_mul]; ring
    rw [hexp] at hnn; nlinarith [mul_le_mul_of_nonneg_left hyA hlam_min.le]
  · let s : ℝ := dotProduct y (A *ᵥ y); let r : ℝ := dotProduct u u
    have hy_nn : 0 ≤ dotProduct y y := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    rcases eq_or_lt_of_le (by nlinarith : 0 ≤ s) with hs0 | hs_pos
    · have hy_zero : dotProduct y y = 0 := by nlinarith
      have hy0 : y = 0 := funext fun j ↦ mul_self_eq_zero.mp <| le_antisymm
        ((Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (y i)) (Finset.mem_univ j)).trans
          hy_zero.le) (mul_self_nonneg _)
      have hu0 : u = 0 := by rw [← hAy, hy0, Matrix.mulVec_zero]
      simp [hu0, hy0]
    · have hw_nn : 0 ≤ dotProduct (s • u - r • y) (A *ᵥ (s • u - r • y)) :=
        (mul_nonneg hlam_min.le (sq_nonneg _)).trans (hquad (s • u - r • y)).1
      have hyAu : dotProduct y (A *ᵥ u) = r := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm, hAy]
      have huAy : dotProduct u (A *ᵥ y) = r := by rw [hAy]
      have hexpA : dotProduct (s • u - r • y) (A *ᵥ (s • u - r • y)) =
          s * (s * dotProduct u (A *ᵥ u) - r ^ 2) := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_sub,
          sub_dotProduct, sub_dotProduct]
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hyAu, huAy]
        dsimp only [s, r]; ring
      have hdisc : r ^ 2 ≤ s * dotProduct u (A *ᵥ u) := by
        have := nonneg_of_mul_nonneg_right (hexpA ▸ hw_nn) hs_pos; linarith
      have hr_nn : 0 ≤ r := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
      · change r ≤ lam_max * s; rw [← hr0]; positivity
      · have h1 := hdisc.trans (mul_le_mul_of_nonneg_left huA hs_pos.le)
        change r ≤ lam_max * s; nlinarith

/-- Square-root spectral comparison $\lambda_{\min}^{1/2} S(u) \le \|u\|_2 \le
\lambda_{\max}^{1/2} S(u)$ (`thm:time-complexity` proof sketch). -/
theorem ellipsoidNorm_l2_bounds {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef)
    {lam_min lam_max : ℝ} (hlam_min : 0 < lam_min) (hlam_max : 0 < lam_max)
    (hquad : ∀ x : Fin k → ℝ,
      lam_min * ‖WithLp.toLp 2 x‖ ^ 2 ≤ dotProduct x (A *ᵥ x) ∧
        dotProduct x (A *ᵥ x) ≤ lam_max * ‖WithLp.toLp 2 x‖ ^ 2)
    (u : Fin k → ℝ) :
    Real.sqrt lam_min * ellipsoidNorm A u ≤ ‖WithLp.toLp 2 u‖ ∧
      ‖WithLp.toLp 2 u‖ ≤ Real.sqrt lam_max * ellipsoidNorm A u := by
  obtain ⟨hlow, hhigh⟩ := eq_l2_matrix_norm hA hlam_min hlam_max hquad u
  exact ⟨by rw [ellipsoidNorm_apply, ← Real.sqrt_mul hlam_min.le, ← Real.sqrt_sq (norm_nonneg _)]
            exact Real.sqrt_le_sqrt hlow,
         by rw [ellipsoidNorm_apply, ← Real.sqrt_mul hlam_max.le, ← Real.sqrt_sq (norm_nonneg _)]
            exact Real.sqrt_le_sqrt hhigh⟩

/-- Specialization of `eq_l2_matrix_norm` to `hA.isHermitian.minEigenvalue` and
`hA.isHermitian.maxEigenvalue` (`eq:l2-matrix-norm`). -/
theorem eq_l2_matrix_norm_eigenvalues {k : ℕ} [NeZero k] {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (u : Fin k → ℝ) :
    hA.isHermitian.minEigenvalue * ellipsoidNormSq A u ≤ ‖WithLp.toLp 2 u‖ ^ 2 ∧
      ‖WithLp.toLp 2 u‖ ^ 2 ≤ hA.isHermitian.maxEigenvalue * ellipsoidNormSq A u := by
  refine eq_l2_matrix_norm hA hA.minEigenvalue_pos
    (lt_of_lt_of_le hA.minEigenvalue_pos hA.isHermitian.minEigenvalue_le_maxEigenvalue)
    (fun x ↦ ?_) u
  rw [euclidean_norm_sq_eq_dotProduct]
  exact ⟨hA.isHermitian.minEigenvalue_mul_dotProduct_le x,
    hA.isHermitian.dotProduct_le_maxEigenvalue_mul x⟩

/-- Combined $\ell_p$-vs-$s_2$ bound
$k^{1 - p/2} \lambda_{\min}^{p/2} s_2(u)^{p/2} \le \sum_{j=1}^k u_j^p \le
\lambda_{\max}^{p/2} s_2(u)^{p/2}$ (`sec:time-complexity-app`). -/
theorem lp_norm_ellipsoidNormSq_bounds {k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) {lam_min lam_max : ℝ} (hlam_min : 0 < lam_min) (hlam_max : 0 < lam_max)
    (hquad : ∀ x : Fin k → ℝ,
      lam_min * ‖WithLp.toLp 2 x‖ ^ 2 ≤ dotProduct x (A *ᵥ x) ∧
        dotProduct x (A *ᵥ x) ≤ lam_max * ‖WithLp.toLp 2 x‖ ^ 2)
    {u : Fin k → ℝ} (hu : ∀ j : Fin k, 0 ≤ u j) {p : ℕ} (hp : 2 ≤ p) :
    (k : ℝ) ^ (1 - (p : ℝ) / 2) * lam_min ^ ((p : ℝ) / 2) *
        ellipsoidNormSq A u ^ ((p : ℝ) / 2) ≤ ∑ j : Fin k, u j ^ p ∧
      ∑ j : Fin k, u j ^ p ≤
        lam_max ^ ((p : ℝ) / 2) * ellipsoidNormSq A u ^ ((p : ℝ) / 2) := by
  obtain ⟨hh_low, hh_high⟩ := eq_hoelder_l2_nat hk hu hp
  obtain ⟨hm_low, hm_high⟩ := eq_l2_matrix_norm hA hlam_min hlam_max hquad u
  have hs2_nn := ellipsoidNormSq_nonneg hA u
  have hnorm_pow : ‖WithLp.toLp 2 u‖ ^ p = (‖WithLp.toLp 2 u‖ ^ 2) ^ ((p : ℝ) / 2) := by
    rw [← Real.rpow_natCast (‖WithLp.toLp 2 u‖) 2, ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_natCast]; congr 1; ring
  refine ⟨?_, ?_⟩
  · have hr : lam_min ^ ((p : ℝ) / 2) * ellipsoidNormSq A u ^ ((p : ℝ) / 2) ≤
        ‖WithLp.toLp 2 u‖ ^ p := by
      rw [hnorm_pow, ← Real.mul_rpow hlam_min.le hs2_nn]
      exact Real.rpow_le_rpow (mul_nonneg hlam_min.le hs2_nn) hm_low (by positivity)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg (Nat.cast_nonneg k) _)).trans hh_low
  · rw [← Real.mul_rpow hlam_max.le hs2_nn]
    exact hh_high.trans <| hnorm_pow ▸ Real.rpow_le_rpow (sq_nonneg _) hm_high (by positivity)

end NormBounds

/-! ### Time Derivative of $s_2(u(t))$ and Differential Inequalities -/

section EllipsoidDerivative

private lemma summable_finset_sum_nat' {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (hf : ∀ i ∈ s, Summable (f i)) :
    Summable fun r : ℕ ↦ ∑ i ∈ s, f i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Time derivative of $s_2(u(t))$ (`eq:matrix-derivative`, `eq:s2-sum`)**: along a solution of
`IsProjectedCorrODE A c p_star u₀ u` with $A$ symmetric, invertible, and unit-diagonal,
$\frac{d}{dt} s_2(u(t)) = 2 \sum_{r=0}^{\infty} c_{r+p^*} (r+p^*)
(\sum_{j=1}^k u_j(t)^{r+p^*}) (1 - s_2(u(t)))$. -/
theorem hasDerivWithinAt_ellipsoidNormSq {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hSymm : A.IsSymm) (hdet : IsUnit A.det) (hdiag : ∀ j : Fin k, A j j = 1)
    {c : ℕ → ℝ} {p_star : ℕ} (hp1 : 1 ≤ p_star)
    {u₀ : Fin k → ℝ} {u : ℝ → Fin k → ℝ} (hode : IsProjectedCorrODE A c p_star u₀ u)
    {t : ℝ} (ht : 0 ≤ t)
    (hsummable : ∀ j : Fin k,
      Summable fun r : ℕ ↦ c (r + p_star) * ((r + p_star : ℕ) : ℝ) * u t j ^ (r + p_star - 1)) :
    HasDerivWithinAt (fun τ ↦ ellipsoidNormSq A (u τ))
      (2 * ∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
        (∑ j : Fin k, u t j ^ (r + p_star)) * (1 - ellipsoidNormSq A (u t)))
      (Set.Ici 0) t := by
  have hinv_symm : (A⁻¹)ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSymm.eq]
  have hcoord : ∀ i : Fin k, HasDerivWithinAt (fun τ ↦ u τ i)
      (corrForce A c p_star (u t) i) (Set.Ici 0) t := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt
      t (hode.2 t ht)
  have hquad_d : HasDerivWithinAt (fun τ ↦ ellipsoidNormSq A (u τ))
      (2 * dotProduct (corrForce A c p_star (u t)) (A⁻¹ *ᵥ u t)) (Set.Ici 0) t := by
    have hprod := HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset (Fin k))) fun i _ ↦
      (hcoord i).mul (HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦
        (hcoord j).const_mul (A⁻¹ i j))
    refine hprod.congr_deriv ?_
    rw [Finset.sum_add_distrib]
    have hsymm : (∑ i : Fin k, u t i * ∑ j : Fin k, A⁻¹ i j * corrForce A c p_star (u t) j) =
        dotProduct (corrForce A c p_star (u t)) (A⁻¹ *ᵥ u t) := by
      change dotProduct (u t) (A⁻¹ *ᵥ corrForce A c p_star (u t)) = _
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hinv_symm, dotProduct_comm]
    rw [hsymm]; dsimp only [dotProduct, Matrix.mulVec]; ring
  refine hquad_d.congr_deriv ?_
  let y : Fin k → ℝ := A⁻¹ *ᵥ u t
  have hAy : A *ᵥ y = u t := by
    dsimp only [y]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  congr 1; change dotProduct (corrForce A c p_star (u t)) y = _
  have hpow_succ : ∀ (r : ℕ) (j' : Fin k), u t j' * u t j' ^ (r + p_star - 1) =
      u t j' ^ (r + p_star) := fun r j' ↦ by
    have hsub : r + p_star - 1 + 1 = r + p_star := by omega
    conv_rhs => rw [← hsub, pow_succ']
  have hforce_summ : ∀ j : Fin k,
      Summable fun r : ℕ ↦ c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
        (u t j ^ (r + p_star - 1) +
          (∑ j' ∈ Finset.univ.erase j, A j j' * u t j' ^ (r + p_star - 1)) -
          u t j * ∑ j' : Fin k, u t j' ^ (r + p_star)) := fun j ↦ by
    have h2 := summable_finset_sum_nat' (Finset.univ.erase j) _ fun j' _ ↦
      (hsummable j').mul_left (A j j')
    have h3 := summable_finset_sum_nat' Finset.univ _ fun j' _ ↦
      (hsummable j').mul_left (u t j * u t j')
    refine (((hsummable j).add h2).sub h3).congr fun r ↦ ?_
    rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun j' _ ↦ by ring
    · exact Finset.sum_congr rfl fun j' _ ↦ by rw [← hpow_succ r j']; ring
  dsimp only [dotProduct]
  simp_rw [corrForce_apply, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun j _ ↦ (hforce_summ j).mul_right (y j))]
  refine tsum_congr fun r ↦ ?_
  let w : Fin k → ℝ := fun j' ↦ u t j' ^ (r + p_star - 1)
  have hrow : ∀ j : Fin k, u t j ^ (r + p_star - 1) +
      (∑ j' ∈ Finset.univ.erase j, A j j' * u t j' ^ (r + p_star - 1)) = (A *ᵥ w) j := fun j ↦ by
    dsimp only [Matrix.mulVec, dotProduct, w]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hdiag j, one_mul]
  have hAwy : ∑ j : Fin k, (A *ᵥ w) j * y j = ∑ j : Fin k, u t j ^ (r + p_star) := by
    calc dotProduct (A *ᵥ w) y = dotProduct w (Aᵀ *ᵥ y) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      _ = dotProduct w (u t) := by rw [hSymm.eq, hAy]
      _ = ∑ j : Fin k, u t j ^ (r + p_star) := Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [w]; rw [mul_comm, hpow_succ r j]
  simp_rw [hrow]
  have hsplit : (∑ j : Fin k, c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
      ((A *ᵥ w) j - u t j * ∑ j' : Fin k, u t j' ^ (r + p_star)) * y j) =
      c (r + p_star) * ((r + p_star : ℕ) : ℝ) * (∑ j : Fin k, (A *ᵥ w) j * y j) -
      c (r + p_star) * ((r + p_star : ℕ) : ℝ) * (∑ j' : Fin k, u t j' ^ (r + p_star)) *
        (∑ j : Fin k, u t j * y j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, hAwy]; change _ = _ * (1 - ∑ j : Fin k, u t j * y j); ring

/-- Lower rate constant $C_{\mathrm{low}} = c_{p^*} p^* \lambda_{\min}^{p^*/2} k^{1 - p^*/2}$ for
the differential inequality of $s_2$ on $[0, 1/2]$. -/
noncomputable def ellipsoidRateLow (c : ℕ → ℝ) (p_star : ℕ) (lam_min : ℝ) (k : ℕ) : ℝ :=
  c p_star * (p_star : ℝ) * lam_min ^ ((p_star : ℝ) / 2) * (k : ℝ) ^ (1 - (p_star : ℝ) / 2)

/-- Definitional expansion of `ellipsoidRateLow`. -/
theorem ellipsoidRateLow_def (c : ℕ → ℝ) (p_star : ℕ) (lam_min : ℝ) :
    ellipsoidRateLow c p_star lam_min = fun k : ℕ ↦
      c p_star * (p_star : ℝ) * lam_min ^ ((p_star : ℝ) / 2) *
        (k : ℝ) ^ (1 - (p_star : ℝ) / 2) := by rfl

/-- Evaluation of `ellipsoidRateLow`. -/
@[simp, grind =]
theorem ellipsoidRateLow_apply (c : ℕ → ℝ) (p_star : ℕ) (lam_min : ℝ) (k : ℕ) :
    ellipsoidRateLow c p_star lam_min k =
      c p_star * (p_star : ℝ) * lam_min ^ ((p_star : ℝ) / 2) *
        (k : ℝ) ^ (1 - (p_star : ℝ) / 2) := by rfl

/-- Strict positivity of `ellipsoidRateLow` when $c_{p^*} > 0$, $p^* \ge 1$, $\lambda_{\min} > 0$,
and $k \ge 1$. -/
theorem ellipsoidRateLow_pos {c : ℕ → ℝ} {p_star : ℕ} (hp1 : 1 ≤ p_star)
    (hc_pos : 0 < c p_star) {lam_min : ℝ} (hlam_min : 0 < lam_min) {k : ℕ} (hk : 1 ≤ k) :
    0 < ellipsoidRateLow c p_star lam_min k := by
  rw [ellipsoidRateLow_apply]
  have hp_pos : (0 : ℝ) < (p_star : ℝ) := by exact_mod_cast hp1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  positivity

/-- Upper rate constant $C_{\mathrm{high}} = 2 \sum_{r=0}^{\infty} c_{r+p^*} (r+p^*)
\lambda_{\max}^{(r+p^*)/2}$ for the differential inequality of $s_2$. -/
noncomputable def ellipsoidRateHigh (c : ℕ → ℝ) (p_star : ℕ) (lam_max : ℝ) : ℝ :=
  2 * ∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) * lam_max ^ ((r + p_star : ℝ) / 2)

/-- Definitional expansion of `ellipsoidRateHigh`. -/
theorem ellipsoidRateHigh_def (c : ℕ → ℝ) (p_star : ℕ) :
    ellipsoidRateHigh c p_star = fun lam_max ↦
      2 * ∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
        lam_max ^ ((r + p_star : ℝ) / 2) := by rfl

/-- Evaluation of `ellipsoidRateHigh`. -/
@[simp, grind =]
theorem ellipsoidRateHigh_apply (c : ℕ → ℝ) (p_star : ℕ) (lam_max : ℝ) :
    ellipsoidRateHigh c p_star lam_max =
      2 * ∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
        lam_max ^ ((r + p_star : ℝ) / 2) := by rfl

/-- Strict positivity of `ellipsoidRateHigh` when $c_p \ge 0$, $c_{p^*} > 0$, $p^* \ge 1$,
$\lambda_{\max} > 0$, and the series converges. -/
theorem ellipsoidRateHigh_pos {c : ℕ → ℝ} {p_star : ℕ} (hp1 : 1 ≤ p_star)
    (hc : ∀ p ≥ p_star, 0 ≤ c p) (hc_pos : 0 < c p_star)
    {lam_max : ℝ} (hlam_max : 0 < lam_max)
    (hconv : Summable fun r : ℕ ↦
      c (r + p_star) * ((r + p_star : ℕ) : ℝ) * lam_max ^ ((r + p_star : ℝ) / 2)) :
    0 < ellipsoidRateHigh c p_star lam_max := by
  rw [ellipsoidRateHigh_apply]
  have hp_pos : (0 : ℝ) < (p_star : ℝ) := by exact_mod_cast hp1
  have hle := hconv.le_tsum 0 fun r _ ↦
    mul_nonneg (mul_nonneg (hc _ (by omega)) (Nat.cast_nonneg _))
      (Real.rpow_nonneg hlam_max.le _)
  simp only [zero_add, Nat.cast_zero] at hle
  have h0 : 0 < c p_star * (p_star : ℝ) * lam_max ^ ((p_star : ℝ) / 2) := by positivity
  linarith

private lemma abs_coord_le_sqrt_lam_max {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef)
    {lam_min lam_max : ℝ} (hlam_min : 0 < lam_min) (hlam_max : 0 < lam_max)
    (hquad : ∀ x : Fin k → ℝ,
      lam_min * ‖WithLp.toLp 2 x‖ ^ 2 ≤ dotProduct x (A *ᵥ x) ∧
        dotProduct x (A *ᵥ x) ≤ lam_max * ‖WithLp.toLp 2 x‖ ^ 2)
    {u : Fin k → ℝ} (hs2_le1 : ellipsoidNormSq A u ≤ 1) (j : Fin k) :
    |u j| ≤ Real.sqrt lam_max := by
  have hm := (eq_l2_matrix_norm hA hlam_min hlam_max hquad u).2
  rw [euclidean_norm_sq_eq_sum_sq] at hm
  have hj_le : u j ^ 2 ≤ ∑ i : Fin k, u i ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (u i)) (Finset.mem_univ j)
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)

private lemma rpow_half_eq_sqrt_pow {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    x ^ ((m : ℝ) / 2) = (Real.sqrt x) ^ m := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]; congr 1; ring

private lemma summable_coord_of_ellipsoidNormSq_le_one {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) {lam_min lam_max : ℝ} (hlam_min : 0 < lam_min) (hlam_max : 0 < lam_max)
    (hquad : ∀ x : Fin k → ℝ,
      lam_min * ‖WithLp.toLp 2 x‖ ^ 2 ≤ dotProduct x (A *ᵥ x) ∧
        dotProduct x (A *ᵥ x) ≤ lam_max * ‖WithLp.toLp 2 x‖ ^ 2)
    {c : ℕ → ℝ} {p_star : ℕ} (hp1 : 1 ≤ p_star) (hc : ∀ p ≥ p_star, 0 ≤ c p)
    (hconv : Summable fun r : ℕ ↦
      c (r + p_star) * ((r + p_star : ℕ) : ℝ) * lam_max ^ ((r + p_star : ℝ) / 2))
    {u : Fin k → ℝ} (hs2_le1 : ellipsoidNormSq A u ≤ 1) (j : Fin k) :
    Summable fun r : ℕ ↦ c (r + p_star) * ((r + p_star : ℕ) : ℝ) * u j ^ (r + p_star - 1) := by
  have hsqrt_pos := Real.sqrt_pos.mpr hlam_max
  have habs := abs_coord_le_sqrt_lam_max hA hlam_min hlam_max hquad hs2_le1 j
  refine Summable.of_norm_bounded (hconv.mul_right (Real.sqrt lam_max)⁻¹) fun r ↦ ?_
  have hpow : (Real.sqrt lam_max) ^ (r + p_star - 1) =
      lam_max ^ ((r + p_star : ℝ) / 2) * (Real.sqrt lam_max)⁻¹ := by
    have heq : (Real.sqrt lam_max) ^ (r + p_star) =
        Real.sqrt lam_max * (Real.sqrt lam_max) ^ (r + p_star - 1) := by
      have hsub : r + p_star - 1 + 1 = r + p_star := by omega
      conv_lhs => rw [← hsub, pow_succ']
    have hrpow : lam_max ^ ((r + p_star : ℝ) / 2) = (Real.sqrt lam_max) ^ (r + p_star) := by
      simpa [Nat.cast_add] using rpow_half_eq_sqrt_pow hlam_max.le (r + p_star)
    rw [hrpow, heq]; field_simp [hsqrt_pos.ne']
  have hc_nn : 0 ≤ c (r + p_star) := hc _ (by omega)
  rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg hc_nn,
    Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs]
  calc c (r + p_star) * ((r + p_star : ℕ) : ℝ) * |u j| ^ (r + p_star - 1)
      ≤ c (r + p_star) * ((r + p_star : ℕ) : ℝ) * (Real.sqrt lam_max) ^ (r + p_star - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) habs _) (by positivity)
    _ = _ := by rw [hpow]; ring

/-- **Differential inequalities for $s_2(u(t))$ on $[0, 1]$ (`sec:time-complexity-app`)**:
when $0 \le s_2(u(t)) \le 1$, $u_j(t) \ge 0$, $c_p \ge 0$, and $p^* \ge 2$,
$2 C_{\mathrm{low}} s_2^{p^*/2} (1 - s_2) \le \frac{d}{dt} s_2(u(t)) \le
C_{\mathrm{high}} s_2^{p^*/2} (1 - s_2)$. -/
theorem deriv_ellipsoidNormSq_bounds {k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (hdiag : ∀ j : Fin k, A j j = 1)
    {lam_min lam_max : ℝ} (hlam_min : 0 < lam_min) (hlam_max : 0 < lam_max)
    (hquad : ∀ x : Fin k → ℝ,
      lam_min * ‖WithLp.toLp 2 x‖ ^ 2 ≤ dotProduct x (A *ᵥ x) ∧
        dotProduct x (A *ᵥ x) ≤ lam_max * ‖WithLp.toLp 2 x‖ ^ 2)
    {c : ℕ → ℝ} {p_star : ℕ} (hp2 : 2 ≤ p_star) (hc : ∀ p ≥ p_star, 0 ≤ c p)
    (hconv : Summable fun r : ℕ ↦
      c (r + p_star) * ((r + p_star : ℕ) : ℝ) * lam_max ^ ((r + p_star : ℝ) / 2))
    {u₀ : Fin k → ℝ} {u : ℝ → Fin k → ℝ} (hode : IsProjectedCorrODE A c p_star u₀ u)
    {t : ℝ} (ht : 0 ≤ t) (hu_nn : ∀ j : Fin k, 0 ≤ u t j)
    (hs2_le1 : ellipsoidNormSq A (u t) ≤ 1) :
    2 * ellipsoidRateLow c p_star lam_min k *
        ellipsoidNormSq A (u t) ^ ((p_star : ℝ) / 2) * (1 - ellipsoidNormSq A (u t)) ≤
      derivWithin (fun τ ↦ ellipsoidNormSq A (u τ)) (Set.Ici 0) t ∧
    derivWithin (fun τ ↦ ellipsoidNormSq A (u τ)) (Set.Ici 0) t ≤
      ellipsoidRateHigh c p_star lam_max *
        ellipsoidNormSq A (u t) ^ ((p_star : ℝ) / 2) * (1 - ellipsoidNormSq A (u t)) := by
  have hSymm : A.IsSymm := by simpa [Matrix.IsSymm, Matrix.IsHermitian] using hA.isHermitian
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hd := hasDerivWithinAt_ellipsoidNormSq hSymm hdet hdiag (by omega) hode ht
    (summable_coord_of_ellipsoidNormSq_le_one hA hlam_min hlam_max hquad (by omega) hc hconv
      hs2_le1)
  rw [hd.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  let s2 := ellipsoidNormSq A (u t)
  have hs2_nn : 0 ≤ s2 := ellipsoidNormSq_nonneg hA (u t)
  have h1_sub_nn : 0 ≤ 1 - s2 := sub_nonneg.mpr hs2_le1
  have hterm_le : ∀ r : ℕ,
      c (r + p_star) * ((r + p_star : ℕ) : ℝ) * (∑ j : Fin k, u t j ^ (r + p_star)) * (1 - s2) ≤
        c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
          lam_max ^ ((r + p_star : ℝ) / 2) * (s2 ^ ((p_star : ℝ) / 2) * (1 - s2)) := fun r ↦ by
    have hlp := (lp_norm_ellipsoidNormSq_bounds hk hA hlam_min hlam_max hquad hu_nn
      (by omega : 2 ≤ r + p_star)).2
    have hrpow : s2 ^ (((r + p_star : ℕ) : ℝ) / 2) ≤ s2 ^ ((p_star : ℝ) / 2) := by
      rcases eq_or_lt_of_le hs2_nn with h0 | hpos
      · rw [← h0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
      · exact Real.rpow_le_rpow_of_exponent_ge hpos hs2_le1 (by
          have : (p_star : ℝ) ≤ ((r + p_star : ℕ) : ℝ) := by exact_mod_cast (by omega : p_star ≤ _)
          linarith)
    have h1 : ∑ j : Fin k, u t j ^ (r + p_star) ≤
        lam_max ^ ((r + p_star : ℝ) / 2) * s2 ^ ((p_star : ℝ) / 2) :=
      hlp.trans <| (mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hlam_max.le _)).trans_eq
        (by rw [show ((r + p_star : ℕ) : ℝ) / 2 = (r + p_star : ℝ) / 2 by push_cast; ring])
    have := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (mul_nonneg (hc (r + p_star) (by omega)) (Nat.cast_nonneg (r + p_star)))
        h1_sub_nn)
    linarith
  have hterm_nn : ∀ r : ℕ, 0 ≤ c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
      (∑ j : Fin k, u t j ^ (r + p_star)) * (1 - s2) := fun r ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hc _ (by omega)) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun j _ ↦ pow_nonneg (hu_nn j) _)) h1_sub_nn
  have hmaj := hconv.mul_right (s2 ^ ((p_star : ℝ) / 2) * (1 - s2))
  have hser := Summable.of_nonneg_of_le hterm_nn hterm_le hmaj
  refine ⟨?_, ?_⟩
  · have hr0 := hser.le_tsum 0 fun r _ ↦ hterm_nn r
    simp only [zero_add] at hr0
    have hmul := mul_le_mul_of_nonneg_left
      (lp_norm_ellipsoidNormSq_bounds hk hA hlam_min hlam_max hquad hu_nn hp2).1
      (mul_nonneg (mul_nonneg (hc p_star le_rfl) (Nat.cast_nonneg p_star)) h1_sub_nn)
    rw [ellipsoidRateLow_apply]; change 2 * _ * s2 ^ ((p_star : ℝ) / 2) * (1 - s2) ≤ _; linarith
  · have htsum := Summable.tsum_le_tsum hterm_le hser hmaj
    have hrhs : (∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
        lam_max ^ ((r + p_star : ℝ) / 2) * (s2 ^ ((p_star : ℝ) / 2) * (1 - s2))) =
      (∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
        lam_max ^ ((r + p_star : ℝ) / 2)) * (s2 ^ ((p_star : ℝ) / 2) * (1 - s2)) := tsum_mul_right
    rw [hrhs] at htsum; rw [ellipsoidRateHigh_apply]
    change 2 * (∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
        (∑ j : Fin k, u t j ^ (r + p_star)) * (1 - s2)) ≤
      2 * (∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
        lam_max ^ ((r + p_star : ℝ) / 2)) * s2 ^ ((p_star : ℝ) / 2) * (1 - s2)
    linarith

/-- **Differential inequalities on $s_2(u(t)) \in [0, 1/2]$ (`sec:time-complexity-app`)**:
$C_{\mathrm{low}} s_2^{p^*/2} \le \frac{d}{dt} s_2(u(t)) \le C_{\mathrm{high}} s_2^{p^*/2}$. -/
theorem deriv_ellipsoidNormSq_bounds_half {k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (hdiag : ∀ j : Fin k, A j j = 1)
    {lam_min lam_max : ℝ} (hlam_min : 0 < lam_min) (hlam_max : 0 < lam_max)
    (hquad : ∀ x : Fin k → ℝ,
      lam_min * ‖WithLp.toLp 2 x‖ ^ 2 ≤ dotProduct x (A *ᵥ x) ∧
        dotProduct x (A *ᵥ x) ≤ lam_max * ‖WithLp.toLp 2 x‖ ^ 2)
    {c : ℕ → ℝ} {p_star : ℕ} (hp2 : 2 ≤ p_star) (hc : ∀ p ≥ p_star, 0 ≤ c p)
    (hconv : Summable fun r : ℕ ↦
      c (r + p_star) * ((r + p_star : ℕ) : ℝ) * lam_max ^ ((r + p_star : ℝ) / 2))
    {u₀ : Fin k → ℝ} {u : ℝ → Fin k → ℝ} (hode : IsProjectedCorrODE A c p_star u₀ u)
    {t : ℝ} (ht : 0 ≤ t) (hu_nn : ∀ j : Fin k, 0 ≤ u t j)
    (hs2_half : ellipsoidNormSq A (u t) ≤ 1 / 2) :
    ellipsoidRateLow c p_star lam_min k * ellipsoidNormSq A (u t) ^ ((p_star : ℝ) / 2) ≤
      derivWithin (fun τ ↦ ellipsoidNormSq A (u τ)) (Set.Ici 0) t ∧
    derivWithin (fun τ ↦ ellipsoidNormSq A (u τ)) (Set.Ici 0) t ≤
      ellipsoidRateHigh c p_star lam_max * ellipsoidNormSq A (u t) ^ ((p_star : ℝ) / 2) := by
  obtain ⟨hlow, hhigh⟩ := deriv_ellipsoidNormSq_bounds hk hA hdiag hlam_min hlam_max hquad
    hp2 hc hconv hode ht hu_nn (by linarith)
  have hs2_nn := ellipsoidNormSq_nonneg hA (u t)
  have hlow_nn : 0 ≤ ellipsoidRateLow c p_star lam_min k *
      ellipsoidNormSq A (u t) ^ ((p_star : ℝ) / 2) := by
    rw [ellipsoidRateLow_apply]; have := hc p_star le_rfl; positivity
  have hhigh_nn : 0 ≤ ellipsoidRateHigh c p_star lam_max *
      ellipsoidNormSq A (u t) ^ ((p_star : ℝ) / 2) := by
    rw [ellipsoidRateHigh_apply]
    have hts : 0 ≤ ∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
        lam_max ^ ((r + p_star : ℝ) / 2) :=
      tsum_nonneg fun r ↦ mul_nonneg (mul_nonneg (hc _ (by omega)) (Nat.cast_nonneg _))
        (Real.rpow_nonneg hlam_max.le _)
    positivity
  exact ⟨by nlinarith, by nlinarith⟩

end EllipsoidDerivative

/-! ### Non-Asymptotic Hitting-Time Bounds (`thm:time-complexity`, `thm:time-complexity-app`) -/

section HittingTimeBounds

/-- First hitting time $T_{\mathrm{hit}}(b_1) = \inf \{t \ge 0 : b_1 \le s_2(u(t))\}$ of the
ellipsoidal norm squared $s_2(u(t))$. -/
noncomputable def ellipsoidHittingTime {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (u : ℝ → Fin k → ℝ) (b₁ : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ b₁ ≤ ellipsoidNormSq A (u t)}

/-- Definitional expansion of `ellipsoidHittingTime`. -/
theorem ellipsoidHittingTime_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (u : ℝ → Fin k → ℝ) :
    ellipsoidHittingTime A u =
      fun b₁ ↦ sInf {t : ℝ | 0 ≤ t ∧ b₁ ≤ ellipsoidNormSq A (u t)} := by rfl

/-- Evaluation of `ellipsoidHittingTime`. -/
@[simp, grind =]
theorem ellipsoidHittingTime_apply {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (u : ℝ → Fin k → ℝ) (b₁ : ℝ) :
    ellipsoidHittingTime A u b₁ = sInf {t : ℝ | 0 ≤ t ∧ b₁ ≤ ellipsoidNormSq A (u t)} := by rfl

/-- First hitting time $T_{\ell_2}(\delta) = \inf \{t \ge 0 : \delta \le \|u(t)\|_2\}$ of the
Euclidean norm $\|u(t)\|_2$. -/
noncomputable def l2HittingTime {k : ℕ} (u : ℝ → Fin k → ℝ) (δ : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ δ ≤ ‖WithLp.toLp 2 (u t)‖}

/-- Definitional expansion of `l2HittingTime`. -/
theorem l2HittingTime_def {k : ℕ} (u : ℝ → Fin k → ℝ) :
    l2HittingTime u = fun δ ↦ sInf {t : ℝ | 0 ≤ t ∧ δ ≤ ‖WithLp.toLp 2 (u t)‖} := by rfl

/-- Evaluation of `l2HittingTime`. -/
@[simp, grind =]
theorem l2HittingTime_apply {k : ℕ} (u : ℝ → Fin k → ℝ) (δ : ℝ) :
    l2HittingTime u δ = sInf {t : ℝ | 0 ≤ t ∧ δ ≤ ‖WithLp.toLp 2 (u t)‖} := by rfl

private lemma continuousOn_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {S : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hfn : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_ellipsoidNormSq {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    {c : ℕ → ℝ} {p_star : ℕ} {u₀ : Fin k → ℝ} {u : ℝ → Fin k → ℝ}
    (hode : IsProjectedCorrODE A c p_star u₀ u) :
    ContinuousOn (fun t ↦ ellipsoidNormSq A (u t)) (Set.Ici 0) := by
  have hcont_u : ContinuousOn u (Set.Ici 0) := fun t ht ↦ (hode.2 t ht).continuousWithinAt
  exact continuousOn_finset_sum_real Finset.univ fun i _ ↦
    ((continuous_apply i).comp_continuousOn hcont_u).mul
      (continuousOn_finset_sum_real Finset.univ fun j _ ↦
        continuousOn_const.mul ((continuous_apply j).comp_continuousOn hcont_u))

private lemma mvt_upper_le {Ψ : ℝ → ℝ} {T C : ℝ} (hT : 0 ≤ T)
    (hcont : ContinuousOn Ψ (Set.Icc 0 T)) (h0 : Ψ 0 = 0)
    (hderiv : ∀ t ∈ Set.Ioo 0 T, ∃ ψ' : ℝ, HasDerivAt Ψ ψ' t ∧ C ≤ ψ') : C * T ≤ Ψ T := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp [h0]
  · have hmono : MonotoneOn (fun t ↦ Ψ t - C * t) (Set.Icc 0 T) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
        (hcont.sub (continuousOn_const.mul continuousOn_id))
        (fun t ht ↦ by
          rw [interior_Icc] at ht; obtain ⟨ψ', hd, _⟩ := hderiv t ht
          exact (hd.sub ((hasDerivAt_id t).const_mul C)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht; obtain ⟨ψ', hd, hlow⟩ := hderiv t ht
          have hd_sub : HasDerivAt (fun s : ℝ ↦ Ψ s - C * s) (ψ' - C) t :=
            hd.sub (by simpa [mul_one] using (hasDerivAt_id t).const_mul C)
          rw [hd_sub.deriv]; linarith)
    have h1 := hmono ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
    dsimp only at h1; rw [h0, mul_zero, sub_zero] at h1; linarith

private lemma mvt_sandwich {Φ : ℝ → ℝ} {T C_low C_high : ℝ} (hT : 0 ≤ T)
    (hΦ_cont : ContinuousOn Φ (Set.Icc 0 T)) (hΦ0 : Φ 0 = 0)
    (hΦ_deriv : ∀ t ∈ Set.Ioo 0 T, ∃ φ' : ℝ, HasDerivAt Φ φ' t ∧ C_low ≤ φ' ∧ φ' ≤ C_high) :
    C_low * T ≤ Φ T ∧ Φ T ≤ C_high * T := by
  refine ⟨mvt_upper_le hT hΦ_cont hΦ0 fun t ht ↦
      let ⟨φ', hd, hlo, _⟩ := hΦ_deriv t ht; ⟨φ', hd, hlo⟩, ?_⟩
  have hneg := mvt_upper_le (Ψ := fun t ↦ -Φ t) (C := -C_high) hT hΦ_cont.neg (by simp [hΦ0])
    fun t ht ↦ let ⟨φ', hd, _, hhi⟩ := hΦ_deriv t ht; ⟨-φ', hd.neg, by linarith⟩
  linarith

private lemma traj_deriv_bounds_on_Icc {k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (hdiag : ∀ j : Fin k, A j j = 1) (hA_nn : ∀ j j' : Fin k, 0 ≤ A j j')
    {lam_min lam_max : ℝ} (hlam_min : 0 < lam_min) (hlam_max : 0 < lam_max)
    (hquad : ∀ x : Fin k → ℝ,
      lam_min * ‖WithLp.toLp 2 x‖ ^ 2 ≤ dotProduct x (A *ᵥ x) ∧
        dotProduct x (A *ᵥ x) ≤ lam_max * ‖WithLp.toLp 2 x‖ ^ 2)
    {c : ℕ → ℝ} {p_star : ℕ} (hp2 : 2 ≤ p_star) (hc : ∀ p ≥ p_star, 0 ≤ c p)
    (hconv : Summable fun r : ℕ ↦
      c (r + p_star) * ((r + p_star : ℕ) : ℝ) * lam_max ^ ((r + p_star : ℝ) / 2))
    {u₀ : Fin k → ℝ} (hu₀ : ∀ j : Fin k, 0 < u₀ j)
    {u : ℝ → Fin k → ℝ} (hode : IsProjectedCorrODE A c p_star u₀ u)
    {T : ℝ} (hs2_half : ∀ t ∈ Set.Icc (0 : ℝ) T, ellipsoidNormSq A (u t) ≤ 1 / 2) :
    (∀ t ∈ Set.Icc (0 : ℝ) T, 0 < ellipsoidNormSq A (u t)) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) T, ∃ f' : ℝ,
      HasDerivAt (fun τ ↦ ellipsoidNormSq A (u τ)) f' t ∧
      ellipsoidRateLow c p_star lam_min k * ellipsoidNormSq A (u t) ^ ((p_star : ℝ) / 2) ≤ f' ∧
      f' ≤ ellipsoidRateHigh c p_star lam_max *
        ellipsoidNormSq A (u t) ^ ((p_star : ℝ) / 2)) := by
  have hp1 : 1 ≤ p_star := by omega
  have hconv_sqrt : Summable fun r : ℕ ↦
      c (r + p_star) * ((r + p_star : ℕ) : ℝ) * (Real.sqrt lam_max) ^ (r + p_star) :=
    hconv.congr fun r ↦ by
      congr 1; simpa [Nat.cast_add] using rpow_half_eq_sqrt_pow hlam_max.le (r + p_star)
  have hu_pos : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ j : Fin k, 0 < u t j :=
    pos_quadrant_invariant hp1 hc hA_nn (Real.sqrt_pos.mpr hlam_max) hconv_sqrt hu₀ hode
      fun t ht j ↦ abs_coord_le_sqrt_lam_max hA hlam_min hlam_max hquad
        (by linarith [hs2_half t ht]) j
  refine ⟨fun t ht ↦ ellipsoidNormSq_pos hA fun h0 ↦
      lt_irrefl 0 (by simpa [h0] using hu_pos t ht ⟨0, hk⟩), fun t ht ↦ ?_⟩
  have ht_icc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
  have hSymm : A.IsSymm := by simpa [Matrix.IsSymm, Matrix.IsHermitian] using hA.isHermitian
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hdw := hasDerivWithinAt_ellipsoidNormSq hSymm hdet hdiag hp1 hode ht.1.le
    (summable_coord_of_ellipsoidNormSq_le_one hA hlam_min hlam_max hquad hp1 hc hconv
      (by linarith [hs2_half t ht_icc]))
  have hda : HasDerivAt (fun τ ↦ ellipsoidNormSq A (u τ))
      (derivWithin (fun τ ↦ ellipsoidNormSq A (u τ)) (Set.Ici 0) t) t := by
    rw [hdw.derivWithin (uniqueDiffOn_Ici 0 t ht.1.le)]; exact hdw.hasDerivAt (Ici_mem_nhds ht.1)
  have hbds := deriv_ellipsoidNormSq_bounds_half hk hA hdiag hlam_min hlam_max hquad
    hp2 hc hconv hode ht.1.le (fun j ↦ (hu_pos t ht_icc j).le) (hs2_half t ht_icc)
  exact ⟨_, hda, hbds.1, hbds.2⟩

private lemma hittingTime_of_antideriv {f F : ℝ → ℝ} {b₁ C_low C_high : ℝ}
    (hC_low : 0 < C_low) (hC_high : 0 < C_high) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf0_le : f 0 ≤ b₁) (hF_mono : ∀ x y : ℝ, 0 < x → x ≤ y → F x ≤ F y)
    (hsep : ∀ T : ℝ, 0 ≤ T → (∀ t ∈ Set.Icc (0 : ℝ) T, f t ≤ b₁) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, 0 < f t) ∧
      C_low * T ≤ F (f T) - F (f 0) ∧ F (f T) - F (f 0) ≤ C_high * T) :
    let T_hit := sInf {t : ℝ | 0 ≤ t ∧ b₁ ≤ f t}
    0 ≤ T_hit ∧ f T_hit = b₁ ∧ (∀ t : ℝ, 0 ≤ t → b₁ ≤ f t → T_hit ≤ t) ∧
      C_high⁻¹ * (F b₁ - F (f 0)) ≤ T_hit ∧ T_hit ≤ C_low⁻¹ * (F b₁ - F (f 0)) := by
  let H : Set ℝ := {t : ℝ | 0 ≤ t ∧ b₁ ≤ f t}
  have hf0_pos : 0 < f 0 := (hsep 0 le_rfl (by simpa)).1 0 ⟨le_rfl, le_rfl⟩
  have hne : H.Nonempty := by
    by_contra hempty
    have hlt_all : ∀ t ≥ (0 : ℝ), f t < b₁ := fun t ht ↦ by
      by_contra hge; push Not at hge; exact hempty ⟨t, ht, hge⟩
    let T_star : ℝ := (F b₁ - F (f 0)) / C_low + 1
    have hF_nn : 0 ≤ F b₁ - F (f 0) := sub_nonneg.mpr (hF_mono _ _ hf0_pos hf0_le)
    have hT_pos : 0 < T_star := by positivity
    obtain ⟨hf_pos, hlo, _⟩ := hsep T_star hT_pos.le fun t ht ↦ (hlt_all t ht.1).le
    have hFT_le := hF_mono _ _ (hf_pos T_star ⟨hT_pos.le, le_rfl⟩) (hlt_all T_star hT_pos.le).le
    have hprod : C_low * T_star = F b₁ - F (f 0) + C_low := by
      dsimp only [T_star]; field_simp [hC_low.ne']
    linarith
  have hbdd : BddBelow H := ⟨0, fun t ht ↦ ht.1⟩
  let T_hit : ℝ := sInf H
  have hT_nn : 0 ≤ T_hit := le_csInf hne fun t ht ↦ ht.1
  have hmem : T_hit ∈ H := (isClosed_Ici.isClosed_le continuousOn_const hf_cont).csInf_mem hne hbdd
  have hlt_before : ∀ t ∈ Set.Ico (0 : ℝ) T_hit, f t < b₁ := fun t ht ↦ by
    by_contra hge; push Not at hge; exact not_lt.mpr (csInf_le hbdd ⟨ht.1, hge⟩) ht.2
  have hle_T : f T_hit ≤ b₁ := by
    rcases eq_or_lt_of_le hT_nn with hT0 | hT_pos
    · simpa [← hT0] using hf0_le
    · let seq : ℕ → ℝ := fun n ↦ T_hit - T_hit / (n + 2 : ℝ)
      have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Ico (0 : ℝ) T_hit := fun n ↦ by
        have hden : (1 : ℝ) < (n + 2 : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
        have h1 : 0 < T_hit / (n + 2 : ℝ) := div_pos hT_pos (by positivity)
        have h2 : T_hit / (n + 2 : ℝ) < T_hit := div_lt_self hT_pos hden
        exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
      have hdiv_lim : Tendsto (fun n : ℕ ↦ T_hit / (n + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      have hseq_lim : Tendsto seq atTop (𝓝[Set.Ici 0] T_hit) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa [seq] using tendsto_const_nhds.sub hdiv_lim)
          (Eventually.of_forall fun n ↦ (hseq_mem n).1)
      exact le_of_tendsto ((hf_cont T_hit hT_nn).tendsto.comp hseq_lim)
        (Eventually.of_forall fun n ↦ (hlt_before (seq n) (hseq_mem n)).le)
  have hfT_eq : f T_hit = b₁ := le_antisymm hle_T hmem.2
  obtain ⟨_, hlo, hhi⟩ := hsep T_hit hT_nn fun t ht ↦
    (lt_or_eq_of_le ht.2).elim (fun hlt ↦ (hlt_before t ⟨ht.1, hlt⟩).le) (fun h ↦ h ▸ hle_T)
  rw [hfT_eq] at hlo hhi
  exact ⟨hT_nn, hfT_eq, fun t ht hb ↦ csInf_le hbdd ⟨ht, hb⟩,
    (inv_mul_le_iff₀ hC_high).mpr (by linarith), (le_inv_mul_iff₀ hC_low).mpr (by linarith)⟩

/-- **Non-asymptotic time complexity for $p^* \ge 3$ (`thm:time-complexity`,
`thm:time-complexity-app`)**: starting from $u_j(0) > 0$ with $s_2(u_0) \le b_1 \le 1/2$, the
first hitting time $T_{\mathrm{hit}}(b_1)$ is finite, achieves $s_2(u(T_{\mathrm{hit}})) = b_1$,
and satisfies
$c_1 b_0^{1 - p^*/2} - c_2 \le T_{\mathrm{hit}}(b_1) \le C_1 b_0^{1 - p^*/2}$. -/
theorem time_complexity_p_ge_3 {k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (hdiag : ∀ j : Fin k, A j j = 1) (hA_nn : ∀ j j' : Fin k, 0 ≤ A j j')
    {lam_min lam_max : ℝ} (hlam_min : 0 < lam_min) (hlam_max : 0 < lam_max)
    (hquad : ∀ x : Fin k → ℝ,
      lam_min * ‖WithLp.toLp 2 x‖ ^ 2 ≤ dotProduct x (A *ᵥ x) ∧
        dotProduct x (A *ᵥ x) ≤ lam_max * ‖WithLp.toLp 2 x‖ ^ 2)
    {c : ℕ → ℝ} {p_star : ℕ} (hp3 : 3 ≤ p_star)
    (hc : ∀ p ≥ p_star, 0 ≤ c p) (hc_pos : 0 < c p_star)
    (hconv : Summable fun r : ℕ ↦
      c (r + p_star) * ((r + p_star : ℕ) : ℝ) * lam_max ^ ((r + p_star : ℝ) / 2))
    {u₀ : Fin k → ℝ} (hu₀ : ∀ j : Fin k, 0 < u₀ j)
    {u : ℝ → Fin k → ℝ} (hode : IsProjectedCorrODE A c p_star u₀ u)
    {b₁ : ℝ} (hb₀_le : ellipsoidNormSq A u₀ ≤ b₁) (hb₁_half : b₁ ≤ 1 / 2) :
    0 ≤ ellipsoidHittingTime A u b₁ ∧
    ellipsoidNormSq A (u (ellipsoidHittingTime A u b₁)) = b₁ ∧
    (∀ t : ℝ, 0 ≤ t → b₁ ≤ ellipsoidNormSq A (u t) → ellipsoidHittingTime A u b₁ ≤ t) ∧
    (((p_star : ℝ) / 2 - 1) * ellipsoidRateHigh c p_star lam_max)⁻¹ *
        ellipsoidNormSq A u₀ ^ (1 - (p_star : ℝ) / 2) -
      (((p_star : ℝ) / 2 - 1) * ellipsoidRateHigh c p_star lam_max)⁻¹ *
        b₁ ^ (1 - (p_star : ℝ) / 2) ≤
      ellipsoidHittingTime A u b₁ ∧
    ellipsoidHittingTime A u b₁ ≤
      (((p_star : ℝ) / 2 - 1) * ellipsoidRateLow c p_star lam_min k)⁻¹ *
        ellipsoidNormSq A u₀ ^ (1 - (p_star : ℝ) / 2) := by
  let α : ℝ := (p_star : ℝ) / 2
  have hα_sub : 0 < α - 1 := by
    have : (3 : ℝ) ≤ (p_star : ℝ) := by exact_mod_cast hp3
    dsimp [α]; linarith
  let F : ℝ → ℝ := fun x ↦ -(x ^ (1 - α)) / (α - 1)
  have hC_low_pos := ellipsoidRateLow_pos (by omega : 1 ≤ p_star) hc_pos hlam_min hk
  have hC_high_pos := ellipsoidRateHigh_pos (by omega : 1 ≤ p_star) hc hc_pos hlam_max hconv
  have hf_cont := continuousOn_ellipsoidNormSq A hode
  have hF_mono : ∀ x y : ℝ, 0 < x → x ≤ y → F x ≤ F y := fun x y hx hxy ↦ by
    have hanti : y ^ (1 - α) ≤ x ^ (1 - α) := by
      have h1 := inv_anti₀ (Real.rpow_pos_of_pos hx (α - 1))
        (Real.rpow_le_rpow hx.le hxy hα_sub.le)
      rwa [← Real.rpow_neg hx.le, ← Real.rpow_neg (hx.trans_le hxy).le, neg_sub] at h1
    exact div_le_div_of_nonneg_right (neg_le_neg hanti) hα_sub.le
  obtain ⟨hT_nn, hfT_eq, hT_min, hT_lo, hT_hi⟩ := hittingTime_of_antideriv (F := F) hC_low_pos
    hC_high_pos hf_cont (by simpa [hode.1] using hb₀_le) hF_mono fun T hT hle ↦ by
      obtain ⟨hf_pos, hderiv⟩ := traj_deriv_bounds_on_Icc hk hA hdiag hA_nn hlam_min hlam_max
        hquad (by omega) hc hconv hu₀ hode fun t ht ↦ (hle t ht).trans hb₁_half
      refine ⟨hf_pos, mvt_sandwich hT
        ((((hf_cont.mono Set.Icc_subset_Ici_self).rpow_const fun t ht ↦
          Or.inl (hf_pos t ht).ne').neg.div_const (α - 1)).sub continuousOn_const)
        (by simp) fun t ht ↦ ?_⟩
      obtain ⟨f', hf', hlo, hhi⟩ := hderiv t ht
      have hft_pos := hf_pos t ⟨ht.1.le, ht.2.le⟩
      have hd_Φ : HasDerivAt (fun τ ↦ F (ellipsoidNormSq A (u τ)) - F (ellipsoidNormSq A (u 0)))
          (ellipsoidNormSq A (u t) ^ (-α) * f') t := by
        refine ((((hf'.rpow_const (Or.inl hft_pos.ne')).neg).div_const (α - 1)).sub_const
          _).congr_deriv ?_
        rw [show (1 - α) - 1 = -α by ring]; field_simp [hα_sub.ne']; ring
      have hpos := Real.rpow_pos_of_pos hft_pos (-α)
      have hcancel : ellipsoidNormSq A (u t) ^ (-α) * ellipsoidNormSq A (u t) ^ α = 1 := by
        rw [← Real.rpow_add hft_pos, neg_add_cancel, Real.rpow_zero]
      refine ⟨_, hd_Φ, ?_, ?_⟩
      · calc ellipsoidRateLow c p_star lam_min k
            = ellipsoidNormSq A (u t) ^ (-α) *
                (ellipsoidRateLow c p_star lam_min k * ellipsoidNormSq A (u t) ^ α) := by
                rw [← mul_assoc, mul_comm (ellipsoidNormSq A (u t) ^ (-α)), mul_assoc, hcancel,
                  mul_one]
          _ ≤ _ := mul_le_mul_of_nonneg_left hlo hpos.le
      · calc _ ≤ ellipsoidNormSq A (u t) ^ (-α) *
                (ellipsoidRateHigh c p_star lam_max * ellipsoidNormSq A (u t) ^ α) :=
                mul_le_mul_of_nonneg_left hhi hpos.le
          _ = ellipsoidRateHigh c p_star lam_max := by
                rw [← mul_assoc, mul_comm (ellipsoidNormSq A (u t) ^ (-α)), mul_assoc, hcancel,
                  mul_one]
  have hT_eq : sInf {t : ℝ | 0 ≤ t ∧ b₁ ≤ ellipsoidNormSq A (u t)} =
      ellipsoidHittingTime A u b₁ := by rw [ellipsoidHittingTime_apply]
  rw [hT_eq] at hT_nn hfT_eq hT_min hT_lo hT_hi; rw [hode.1] at hT_lo hT_hi
  have hb₁_rpow : 0 < b₁ ^ (1 - α) := Real.rpow_pos_of_pos (lt_of_lt_of_le
    (ellipsoidNormSq_pos hA fun h0 ↦ lt_irrefl 0 (by simpa [h0] using hu₀ ⟨0, hk⟩)) hb₀_le) _
  refine ⟨hT_nn, hfT_eq, hT_min, ?_, ?_⟩
  · refine (le_of_eq ?_).trans hT_lo
    dsimp only [F, α]; field_simp [hα_sub.ne', hC_high_pos.ne']; ring
  · have hdiff_le : F b₁ - F (ellipsoidNormSq A u₀) ≤
        ellipsoidNormSq A u₀ ^ (1 - α) / (α - 1) := by
      dsimp only [F]; rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hα_sub.le
    calc ellipsoidHittingTime A u b₁
        ≤ (ellipsoidRateLow c p_star lam_min k)⁻¹ * (F b₁ - F (ellipsoidNormSq A u₀)) := hT_hi
      _ ≤ (ellipsoidRateLow c p_star lam_min k)⁻¹ * (ellipsoidNormSq A u₀ ^ (1 - α) / (α - 1)) :=
          mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr hC_low_pos.le)
      _ = _ := by dsimp only [α]; field_simp [hα_sub.ne', hC_low_pos.ne']

/-- **Non-asymptotic time complexity for $p^* = 2$ (`thm:time-complexity`,
`thm:time-complexity-app`)**: starting from $u_j(0) > 0$ with $s_2(u_0) \le b_1 \le 1/2$, the
first hitting time $T_{\mathrm{hit}}(b_1)$ is finite, achieves $s_2(u(T_{\mathrm{hit}})) = b_1$,
and satisfies
$c_1 \log(b_1 / b_0) \le T_{\mathrm{hit}}(b_1) \le C_1 \log(b_1 / b_0)$. -/
theorem time_complexity_p_eq_2 {k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (hdiag : ∀ j : Fin k, A j j = 1) (hA_nn : ∀ j j' : Fin k, 0 ≤ A j j')
    {lam_min lam_max : ℝ} (hlam_min : 0 < lam_min) (hlam_max : 0 < lam_max)
    (hquad : ∀ x : Fin k → ℝ,
      lam_min * ‖WithLp.toLp 2 x‖ ^ 2 ≤ dotProduct x (A *ᵥ x) ∧
        dotProduct x (A *ᵥ x) ≤ lam_max * ‖WithLp.toLp 2 x‖ ^ 2)
    {c : ℕ → ℝ} (hc : ∀ p ≥ 2, 0 ≤ c p) (hc_pos : 0 < c 2)
    (hconv : Summable fun r : ℕ ↦
      c (r + 2) * ((r + 2 : ℕ) : ℝ) * lam_max ^ ((r + 2 : ℝ) / 2))
    {u₀ : Fin k → ℝ} (hu₀ : ∀ j : Fin k, 0 < u₀ j)
    {u : ℝ → Fin k → ℝ} (hode : IsProjectedCorrODE A c 2 u₀ u)
    {b₁ : ℝ} (hb₀_le : ellipsoidNormSq A u₀ ≤ b₁) (hb₁_half : b₁ ≤ 1 / 2) :
    0 ≤ ellipsoidHittingTime A u b₁ ∧
    ellipsoidNormSq A (u (ellipsoidHittingTime A u b₁)) = b₁ ∧
    (∀ t : ℝ, 0 ≤ t → b₁ ≤ ellipsoidNormSq A (u t) → ellipsoidHittingTime A u b₁ ≤ t) ∧
    (ellipsoidRateHigh c 2 lam_max)⁻¹ * Real.log (b₁ / ellipsoidNormSq A u₀) ≤
      ellipsoidHittingTime A u b₁ ∧
    ellipsoidHittingTime A u b₁ ≤
      (ellipsoidRateLow c 2 lam_min k)⁻¹ * Real.log (b₁ / ellipsoidNormSq A u₀) := by
  have hC_low_pos := ellipsoidRateLow_pos (by omega : 1 ≤ 2) hc_pos hlam_min hk
  have hC_high_pos := ellipsoidRateHigh_pos (by omega : 1 ≤ 2) hc hc_pos hlam_max hconv
  have hf_cont := continuousOn_ellipsoidNormSq A hode
  have hrpow1 : ∀ x : ℝ, x ^ (((2 : ℕ) : ℝ) / 2) = x := fun x ↦ by norm_num
  obtain ⟨hT_nn, hfT_eq, hT_min, hT_lo, hT_hi⟩ := hittingTime_of_antideriv (F := Real.log)
    hC_low_pos hC_high_pos hf_cont (by simpa [hode.1] using hb₀_le)
    (fun _ _ hx hxy ↦ Real.log_le_log hx hxy) fun T hT hle ↦ by
      obtain ⟨hf_pos, hderiv⟩ := traj_deriv_bounds_on_Icc hk hA hdiag hA_nn hlam_min hlam_max
        hquad le_rfl hc hconv hu₀ hode fun t ht ↦ (hle t ht).trans hb₁_half
      refine ⟨hf_pos, mvt_sandwich hT
        (((hf_cont.mono Set.Icc_subset_Ici_self).log fun t ht ↦ (hf_pos t ht).ne').sub
          continuousOn_const) (by simp) fun t ht ↦ ?_⟩
      obtain ⟨f', hf', hlo, hhi⟩ := hderiv t ht; rw [hrpow1] at hlo hhi
      have hft_pos := hf_pos t ⟨ht.1.le, ht.2.le⟩
      exact ⟨f' / ellipsoidNormSq A (u t), (hf'.log hft_pos.ne').sub_const _,
        (le_div_iff₀ hft_pos).mpr hlo, (div_le_iff₀ hft_pos).mpr hhi⟩
  have hT_eq : sInf {t : ℝ | 0 ≤ t ∧ b₁ ≤ ellipsoidNormSq A (u t)} =
      ellipsoidHittingTime A u b₁ := by rw [ellipsoidHittingTime_apply]
  have hb₀_pos : 0 < ellipsoidNormSq A u₀ :=
    ellipsoidNormSq_pos hA fun h0 ↦ lt_irrefl 0 (by simpa [h0] using hu₀ ⟨0, hk⟩)
  rw [hT_eq] at hT_nn hfT_eq hT_min hT_lo hT_hi
  rw [hode.1, ← Real.log_div (lt_of_lt_of_le hb₀_pos hb₀_le).ne' hb₀_pos.ne'] at hT_lo hT_hi
  exact ⟨hT_nn, hfT_eq, hT_min, hT_lo, hT_hi⟩

end HittingTimeBounds

/-! ### High-Dimensional Asymptotic `IsTheta` Corollaries (`thm:time-complexity`) -/

section AsymptoticTimeComplexity

private lemma isTheta_of_eventually_bounds {f g : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (h : ∀ᶠ d : ℕ in atTop, 0 ≤ g d ∧ c₁ * g d ≤ f d ∧ f d ≤ c₂ * g d) : f =Θ[atTop] g := by
  refine ⟨IsBigO.of_bound c₂ ?_, IsBigO.of_bound c₁⁻¹ ?_⟩
  · filter_upwards [h] with d ⟨hg_nn, hlow, hhigh⟩
    rw [Real.norm_of_nonneg (le_trans (mul_nonneg hc₁.le hg_nn) hlow), Real.norm_of_nonneg hg_nn]
    exact hhigh
  · filter_upwards [h] with d ⟨hg_nn, hlow, _⟩
    rw [Real.norm_of_nonneg hg_nn, Real.norm_of_nonneg (le_trans (mul_nonneg hc₁.le hg_nn) hlow)]
    exact (le_inv_mul_iff₀ hc₁).mpr (by linarith)

private lemma eventually_bounds_of_isTheta_inv {b₀ : ℕ → ℝ}
    (hb₀_pos : ∀ᶠ d : ℕ in atTop, 0 < b₀ d) (hb₀ : b₀ =Θ[atTop] fun d : ℕ ↦ ((d : ℝ))⁻¹) :
    ∃ m₁ > 0, ∃ m₂ > 0, ∀ᶠ d : ℕ in atTop,
      1 ≤ d ∧ m₁ * ((d : ℝ))⁻¹ ≤ b₀ d ∧ b₀ d ≤ m₂ * ((d : ℝ))⁻¹ := by
  obtain ⟨m₂, hm₂_pos, hm₂⟩ := hb₀.1.exists_pos
  obtain ⟨K, hK_pos, hK⟩ := hb₀.2.exists_pos
  refine ⟨K⁻¹, inv_pos.mpr hK_pos, m₂, hm₂_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hb₀_pos, hm₂.bound, hK.bound] with d hd1 hpos h1 h2
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le)] at h1 h2
  exact ⟨hd1, (inv_mul_le_iff₀ hK_pos).mpr (by linarith), h1⟩

private lemma eventually_mul_inv_le {m b : ℝ} (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, m * ((d : ℝ))⁻¹ ≤ b := by
  have hlim : Tendsto (fun d : ℕ ↦ m * ((d : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop)
  exact (hlim.eventually (gt_mem_nhds hb)).mono fun _ h ↦ h.le

private lemma sq_rpow_neg_half {x : ℝ} (hx : 0 ≤ x) : (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := by
  rw [← Real.rpow_natCast (x ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hx,
    show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]

/-- Coordinatewise initialization $u_{0,j}(d) = \Theta(d^{-1/2})$ implies
$b_0(d) = s_2(u_0(d)) = \Theta(d^{-1})$ (`thm:time-complexity-app`). -/
theorem isTheta_ellipsoidNormSq_of_coord_isTheta {k : ℕ} (hk : 1 ≤ k)
    {A : ℕ → Matrix (Fin k) (Fin k) ℝ} {lam_min lam_max : ℝ}
    (hlam_min : 0 < lam_min) (hlam_max : 0 < lam_max)
    (hA : ∀ᶠ d : ℕ in atTop, (A d).PosDef ∧ ∀ x : Fin k → ℝ,
      lam_min * ‖WithLp.toLp 2 x‖ ^ 2 ≤ dotProduct x (A d *ᵥ x) ∧
        dotProduct x (A d *ᵥ x) ≤ lam_max * ‖WithLp.toLp 2 x‖ ^ 2)
    {u₀ : ℕ → Fin k → ℝ}
    (hu₀ : ∀ j : Fin k, (fun d : ℕ ↦ u₀ d j) =Θ[atTop] fun d : ℕ ↦ (d : ℝ) ^ (-(1 / 2 : ℝ))) :
    (fun d : ℕ ↦ ellipsoidNormSq (A d) (u₀ d)) =Θ[atTop] fun d : ℕ ↦ ((d : ℝ))⁻¹ := by
  let j₀ : Fin k := ⟨0, hk⟩
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := (hu₀ j₀).2.exists_pos
  have hupper_j : ∀ j : Fin k, ∃ M > 0, ∀ᶠ d : ℕ in atTop,
      (u₀ d j) ^ 2 ≤ M ^ 2 * ((d : ℝ))⁻¹ := fun j ↦ by
    obtain ⟨M, hM_pos, hM⟩ := (hu₀ j).1.exists_pos
    refine ⟨M, hM_pos, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ), hM.bound] with d hd1 hbd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hd_pos.le _)] at hbd
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hbd 2
    rwa [sq_abs, mul_pow, sq_rpow_neg_half hd_pos.le] at hsq
  choose M _ hM_ev using hupper_j
  let S_M : ℝ := ∑ j : Fin k, (M j) ^ 2
  refine isTheta_of_eventually_bounds (c₁ := (K₀⁻¹) ^ 2 / lam_max) (c₂ := S_M / lam_min)
    (div_pos (sq_pos_of_pos (inv_pos.mpr hK₀_pos)) hlam_max) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), hA, hK₀.bound, eventually_all.mpr hM_ev] with
    d hd1 ⟨hAd, hqd⟩ hlow₀ hup
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  obtain ⟨hm_low, hm_high⟩ := eq_l2_matrix_norm hAd hlam_min hlam_max hqd (u₀ d)
  rw [euclidean_norm_sq_eq_sum_sq] at hm_low hm_high
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hd_pos.le _), Real.norm_eq_abs] at hlow₀
  have hsq_low : (K₀⁻¹) ^ 2 * ((d : ℝ))⁻¹ ≤ (u₀ d j₀) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity)
      ((inv_mul_le_iff₀ hK₀_pos).mpr (by linarith) : K₀⁻¹ * (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |u₀ d j₀|) 2
    rwa [sq_abs, mul_pow, sq_rpow_neg_half hd_pos.le] at hsq
  have hsum_low : (K₀⁻¹) ^ 2 * ((d : ℝ))⁻¹ ≤ ∑ j : Fin k, (u₀ d j) ^ 2 :=
    hsq_low.trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀))
  have hsum_high : ∑ j : Fin k, (u₀ d j) ^ 2 ≤ S_M * ((d : ℝ))⁻¹ :=
    (Finset.sum_le_sum fun j _ ↦ hup j).trans_eq (Finset.sum_mul _ _ _).symm
  exact ⟨inv_nonneg.mpr hd_pos.le,
    by rw [div_mul_eq_mul_div, div_le_iff₀ hlam_max]; linarith,
    by rw [div_mul_eq_mul_div, le_div_iff₀ hlam_min]; linarith⟩

/-- **Asymptotic time complexity for $p^* \ge 3$ (`thm:time-complexity`)**: when
$b_0(d) = s_2(u_0(d)) = \Theta(d^{-1})$ and $b_1 \in (0, 1/2]$ is fixed,
$T_{\mathrm{hit}}(b_1) = \Theta(d^{p^*/2 - 1})$ as $d \to \infty$. -/
theorem time_complexity_isTheta_p_ge_3 {k : ℕ} (hk : 1 ≤ k)
    {A : ℕ → Matrix (Fin k) (Fin k) ℝ} {lam_min lam_max : ℝ}
    (hlam_min : 0 < lam_min) (hlam_max : 0 < lam_max)
    {c : ℕ → ℝ} {p_star : ℕ} (hp3 : 3 ≤ p_star)
    (hc : ∀ p ≥ p_star, 0 ≤ c p) (hc_pos : 0 < c p_star)
    (hconv : Summable fun r : ℕ ↦
      c (r + p_star) * ((r + p_star : ℕ) : ℝ) * lam_max ^ ((r + p_star : ℝ) / 2))
    {u₀ : ℕ → Fin k → ℝ} {u : ℕ → ℝ → Fin k → ℝ}
    (hsys : ∀ᶠ d : ℕ in atTop, (A d).PosDef ∧ (∀ j : Fin k, A d j j = 1) ∧
      (∀ j j' : Fin k, 0 ≤ A d j j') ∧
      (∀ x : Fin k → ℝ,
        lam_min * ‖WithLp.toLp 2 x‖ ^ 2 ≤ dotProduct x (A d *ᵥ x) ∧
          dotProduct x (A d *ᵥ x) ≤ lam_max * ‖WithLp.toLp 2 x‖ ^ 2) ∧
      (∀ j : Fin k, 0 < u₀ d j) ∧ IsProjectedCorrODE (A d) c p_star (u₀ d) (u d))
    (hb₀ : (fun d : ℕ ↦ ellipsoidNormSq (A d) (u₀ d)) =Θ[atTop] fun d : ℕ ↦ ((d : ℝ))⁻¹)
    {b₁ : ℝ} (hb₁_pos : 0 < b₁) (hb₁_half : b₁ ≤ 1 / 2) :
    (fun d : ℕ ↦ ellipsoidHittingTime (A d) (u d) b₁) =Θ[atTop]
      fun d : ℕ ↦ (d : ℝ) ^ ((p_star : ℝ) / 2 - 1) := by
  have hb₀_pos : ∀ᶠ d : ℕ in atTop, 0 < ellipsoidNormSq (A d) (u₀ d) :=
    hsys.mono fun d ⟨hAd, _, _, _, hu₀d, _⟩ ↦
      ellipsoidNormSq_pos hAd fun h0 ↦ lt_irrefl 0 (by simpa [h0] using hu₀d ⟨0, hk⟩)
  obtain ⟨m₁, hm₁_pos, m₂, hm₂_pos, hmb⟩ := eventually_bounds_of_isTheta_inv hb₀_pos hb₀
  let γ : ℝ := (p_star : ℝ) / 2 - 1
  have hγ_pos : 0 < γ := by
    have : (3 : ℝ) ≤ (p_star : ℝ) := by exact_mod_cast hp3
    dsimp [γ]; linarith
  let c₁ : ℝ := (γ * ellipsoidRateHigh c p_star lam_max)⁻¹
  let c₂ : ℝ := c₁ * b₁ ^ (-γ)
  let C₁ : ℝ := (γ * ellipsoidRateLow c p_star lam_min k)⁻¹
  have hc₁_pos : 0 < c₁ :=
    inv_pos.mpr (mul_pos hγ_pos (ellipsoidRateHigh_pos (by omega) hc hc_pos hlam_max hconv))
  have hC₁_pos : 0 < C₁ :=
    inv_pos.mpr (mul_pos hγ_pos (ellipsoidRateLow_pos (by omega) hc_pos hlam_min hk))
  have hcoeff_pos : 0 < (1 / 2) * (c₁ * m₂ ^ (-γ)) :=
    mul_pos (by norm_num) (mul_pos hc₁_pos (Real.rpow_pos_of_pos hm₂_pos _))
  have hlim_rpow : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ_pos).comp tendsto_natCast_atTop_atTop
  have hev_dom : ∀ᶠ d : ℕ in atTop, c₂ ≤ (1 / 2) * (c₁ * m₂ ^ (-γ)) * (d : ℝ) ^ γ :=
    (hlim_rpow.eventually_ge_atTop (c₂ / ((1 / 2) * (c₁ * m₂ ^ (-γ))))).mono fun d hd ↦ by
      have := (div_le_iff₀ hcoeff_pos).mp hd; linarith
  refine isTheta_of_eventually_bounds (c₁ := (1 / 2) * (c₁ * m₂ ^ (-γ))) (c₂ := C₁ * m₁ ^ (-γ))
    hcoeff_pos ?_
  filter_upwards [hsys, hmb, eventually_mul_inv_le (m := m₂) hb₁_pos, hev_dom] with
    d ⟨hAd, hdiag_d, hAnn_d, hqd, hu₀d, hoded⟩ ⟨hd1, hlow_b, hhigh_b⟩ hm₂_b₁ hdom_d
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hb₀_d_pos : 0 < ellipsoidNormSq (A d) (u₀ d) :=
    lt_of_lt_of_le (mul_pos hm₁_pos (inv_pos.mpr hd_pos)) hlow_b
  obtain ⟨_, _, _, hT_low, hT_high⟩ := time_complexity_p_ge_3 hk hAd hdiag_d hAnn_d
    hlam_min hlam_max hqd hp3 hc hc_pos hconv hu₀d hoded (hhigh_b.trans hm₂_b₁) hb₁_half
  rw [show 1 - (p_star : ℝ) / 2 = -γ by dsimp [γ]; ring] at hT_low hT_high
  have hrpow_inv : (((d : ℝ))⁻¹) ^ (-γ) = (d : ℝ) ^ γ := by
    rw [Real.inv_rpow hd_pos.le, Real.rpow_neg hd_pos.le, inv_inv]
  have hrpow_anti : ∀ {x y : ℝ}, 0 < x → x ≤ y → y ^ (-γ) ≤ x ^ (-γ) := fun hx hxy ↦ by
    have h1 := inv_anti₀ (Real.rpow_pos_of_pos hx γ) (Real.rpow_le_rpow hx.le hxy hγ_pos.le)
    rwa [← Real.rpow_neg hx.le, ← Real.rpow_neg (hx.trans_le hxy).le] at h1
  have hb₀_low : m₂ ^ (-γ) * (d : ℝ) ^ γ ≤ ellipsoidNormSq (A d) (u₀ d) ^ (-γ) := by
    have h1 := hrpow_anti hb₀_d_pos hhigh_b
    rwa [Real.mul_rpow hm₂_pos.le (inv_nonneg.mpr hd_pos.le), hrpow_inv] at h1
  have hb₀_high : ellipsoidNormSq (A d) (u₀ d) ^ (-γ) ≤ m₁ ^ (-γ) * (d : ℝ) ^ γ := by
    have h1 := hrpow_anti (mul_pos hm₁_pos (inv_pos.mpr hd_pos)) hlow_b
    rwa [Real.mul_rpow hm₁_pos.le (inv_nonneg.mpr hd_pos.le), hrpow_inv] at h1
  refine ⟨Real.rpow_nonneg hd_pos.le γ, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hb₀_low hc₁_pos.le
    change (1 / 2) * (c₁ * m₂ ^ (-γ)) * (d : ℝ) ^ γ ≤ _
    change c₁ * ellipsoidNormSq (A d) (u₀ d) ^ (-γ) - c₂ ≤ _ at hT_low; linarith
  · have := mul_le_mul_of_nonneg_left hb₀_high hC₁_pos.le
    change _ ≤ C₁ * m₁ ^ (-γ) * (d : ℝ) ^ γ
    change _ ≤ C₁ * ellipsoidNormSq (A d) (u₀ d) ^ (-γ) at hT_high; linarith

/-- **Asymptotic time complexity for $p^* = 2$ (`thm:time-complexity`)**: when
$b_0(d) = s_2(u_0(d)) = \Theta(d^{-1})$ and $b_1 \in (0, 1/2]$ is fixed,
$T_{\mathrm{hit}}(b_1) = \Theta(\log d)$ as $d \to \infty$. -/
theorem time_complexity_isTheta_p_eq_2 {k : ℕ} (hk : 1 ≤ k)
    {A : ℕ → Matrix (Fin k) (Fin k) ℝ} {lam_min lam_max : ℝ}
    (hlam_min : 0 < lam_min) (hlam_max : 0 < lam_max)
    {c : ℕ → ℝ} (hc : ∀ p ≥ 2, 0 ≤ c p) (hc_pos : 0 < c 2)
    (hconv : Summable fun r : ℕ ↦
      c (r + 2) * ((r + 2 : ℕ) : ℝ) * lam_max ^ ((r + 2 : ℝ) / 2))
    {u₀ : ℕ → Fin k → ℝ} {u : ℕ → ℝ → Fin k → ℝ}
    (hsys : ∀ᶠ d : ℕ in atTop, (A d).PosDef ∧ (∀ j : Fin k, A d j j = 1) ∧
      (∀ j j' : Fin k, 0 ≤ A d j j') ∧
      (∀ x : Fin k → ℝ,
        lam_min * ‖WithLp.toLp 2 x‖ ^ 2 ≤ dotProduct x (A d *ᵥ x) ∧
          dotProduct x (A d *ᵥ x) ≤ lam_max * ‖WithLp.toLp 2 x‖ ^ 2) ∧
      (∀ j : Fin k, 0 < u₀ d j) ∧ IsProjectedCorrODE (A d) c 2 (u₀ d) (u d))
    (hb₀ : (fun d : ℕ ↦ ellipsoidNormSq (A d) (u₀ d)) =Θ[atTop] fun d : ℕ ↦ ((d : ℝ))⁻¹)
    {b₁ : ℝ} (hb₁_pos : 0 < b₁) (hb₁_half : b₁ ≤ 1 / 2) :
    (fun d : ℕ ↦ ellipsoidHittingTime (A d) (u d) b₁) =Θ[atTop]
      fun d : ℕ ↦ Real.log (d : ℝ) := by
  have hb₀_pos : ∀ᶠ d : ℕ in atTop, 0 < ellipsoidNormSq (A d) (u₀ d) :=
    hsys.mono fun d ⟨hAd, _, _, _, hu₀d, _⟩ ↦
      ellipsoidNormSq_pos hAd fun h0 ↦ lt_irrefl 0 (by simpa [h0] using hu₀d ⟨0, hk⟩)
  obtain ⟨m₁, hm₁_pos, m₂, hm₂_pos, hmb⟩ := eventually_bounds_of_isTheta_inv hb₀_pos hb₀
  let c₁ : ℝ := (ellipsoidRateHigh c 2 lam_max)⁻¹
  let C₁ : ℝ := (ellipsoidRateLow c 2 lam_min k)⁻¹
  have hc₁_pos : 0 < c₁ := inv_pos.mpr (ellipsoidRateHigh_pos (by omega) hc hc_pos hlam_max hconv)
  have hC₁_pos : 0 < C₁ := inv_pos.mpr (ellipsoidRateLow_pos (by omega) hc_pos hlam_min hk)
  let M_const : ℝ := max (2 * |Real.log (b₁ / m₂)|) (|Real.log (b₁ / m₁)| + 1)
  refine isTheta_of_eventually_bounds (c₁ := (1 / 2) * c₁) (c₂ := 2 * C₁)
    (mul_pos (by norm_num) hc₁_pos) ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ), hsys, hmb,
      eventually_mul_inv_le (m := m₂) hb₁_pos,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M_const] with
    d hd2 ⟨hAd, hdiag_d, hAnn_d, hqd, hu₀d, hoded⟩ ⟨_, hlow_b, hhigh_b⟩ hm₂_b₁ hlog_big
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hb₀_d_pos : 0 < ellipsoidNormSq (A d) (u₀ d) :=
    lt_of_lt_of_le (mul_pos hm₁_pos (inv_pos.mpr hd_pos)) hlow_b
  obtain ⟨_, _, _, hT_low, hT_high⟩ := time_complexity_p_eq_2 hk hAd hdiag_d hAnn_d
    hlam_min hlam_max hqd hc hc_pos hconv hu₀d hoded (hhigh_b.trans hm₂_b₁) hb₁_half
  have hlog_low : Real.log (d : ℝ) + Real.log (b₁ / m₂) ≤
      Real.log (b₁ / ellipsoidNormSq (A d) (u₀ d)) := by
    have hq : (b₁ / m₂) * (d : ℝ) ≤ b₁ / ellipsoidNormSq (A d) (u₀ d) := by
      rw [le_div_iff₀ hb₀_d_pos]
      have := mul_le_mul_of_nonneg_left hhigh_b (mul_nonneg (div_nonneg hb₁_pos.le hm₂_pos.le)
        hd_pos.le)
      have heq : b₁ / m₂ * (d : ℝ) * (m₂ * ((d : ℝ))⁻¹) = b₁ := by
        field_simp [hd_pos.ne', hm₂_pos.ne']
      linarith
    have := Real.log_le_log (mul_pos (div_pos hb₁_pos hm₂_pos) hd_pos) hq
    rwa [Real.log_mul (div_pos hb₁_pos hm₂_pos).ne' hd_pos.ne', add_comm] at this
  have hlog_high : Real.log (b₁ / ellipsoidNormSq (A d) (u₀ d)) ≤
      Real.log (d : ℝ) + Real.log (b₁ / m₁) := by
    have hq : b₁ / ellipsoidNormSq (A d) (u₀ d) ≤ (b₁ / m₁) * (d : ℝ) := by
      rw [div_le_iff₀ hb₀_d_pos]
      have := mul_le_mul_of_nonneg_left hlow_b (mul_nonneg (div_nonneg hb₁_pos.le hm₁_pos.le)
        hd_pos.le)
      have heq : b₁ / m₁ * (d : ℝ) * (m₁ * ((d : ℝ))⁻¹) = b₁ := by
        field_simp [hd_pos.ne', hm₁_pos.ne']
      linarith
    have := Real.log_le_log (div_pos hb₁_pos hb₀_d_pos) hq
    rwa [Real.log_mul (div_pos hb₁_pos hm₁_pos).ne' hd_pos.ne', add_comm] at this
  have hM1 : 2 * |Real.log (b₁ / m₂)| ≤ Real.log (d : ℝ) := (le_max_left _ _).trans hlog_big
  have hM2 : |Real.log (b₁ / m₁)| + 1 ≤ Real.log (d : ℝ) := (le_max_right _ _).trans hlog_big
  have := neg_abs_le (Real.log (b₁ / m₂))
  have := le_abs_self (Real.log (b₁ / m₁))
  refine ⟨Real.log_nonneg hd_ge1, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left
      (by linarith : (1 / 2) * Real.log (d : ℝ) ≤ Real.log (b₁ / ellipsoidNormSq (A d) (u₀ d)))
      hc₁_pos.le
    change (1 / 2) * c₁ * Real.log (d : ℝ) ≤ _
    change c₁ * Real.log (b₁ / ellipsoidNormSq (A d) (u₀ d)) ≤ _ at hT_low; linarith
  · have := mul_le_mul_of_nonneg_left
      (by linarith : Real.log (b₁ / ellipsoidNormSq (A d) (u₀ d)) ≤ 2 * Real.log (d : ℝ))
      hC₁_pos.le
    change _ ≤ 2 * C₁ * Real.log (d : ℝ)
    change _ ≤ C₁ * Real.log (b₁ / ellipsoidNormSq (A d) (u₀ d)) at hT_high; linarith

private lemma l2HittingTime_isTheta_of_ellipsoid {k : ℕ} (hk : 1 ≤ k)
    {A : ℕ → Matrix (Fin k) (Fin k) ℝ} {lam_min lam_max : ℝ}
    (hlam_min : 0 < lam_min) (hlam_max : 0 < lam_max)
    {u₀ : ℕ → Fin k → ℝ} {u : ℕ → ℝ → Fin k → ℝ} {g : ℕ → ℝ} {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ Real.sqrt (lam_min / 2))
    (hg_nn : ∀ᶠ d : ℕ in atTop, 0 ≤ g d)
    (hb₀ : (fun d : ℕ ↦ ellipsoidNormSq (A d) (u₀ d)) =Θ[atTop] fun d : ℕ ↦ ((d : ℝ))⁻¹)
    (hquad_ev : ∀ᶠ d : ℕ in atTop, (A d).PosDef ∧
      (∀ x : Fin k → ℝ,
        lam_min * ‖WithLp.toLp 2 x‖ ^ 2 ≤ dotProduct x (A d *ᵥ x) ∧
          dotProduct x (A d *ᵥ x) ≤ lam_max * ‖WithLp.toLp 2 x‖ ^ 2) ∧
      (∀ j : Fin k, 0 < u₀ d j) ∧ ContinuousOn (u d) (Set.Ici 0))
    (hΘ : ∀ b₁ : ℝ, 0 < b₁ → b₁ ≤ 1 / 2 →
      (fun d : ℕ ↦ ellipsoidHittingTime (A d) (u d) b₁) =Θ[atTop] g)
    (hfin : ∀ b₁ : ℝ, 0 < b₁ → b₁ ≤ 1 / 2 →
      ∀ᶠ d : ℕ in atTop, ellipsoidNormSq (A d) (u₀ d) ≤ b₁ →
        0 ≤ ellipsoidHittingTime (A d) (u d) b₁ ∧
        ellipsoidNormSq (A d) (u d (ellipsoidHittingTime (A d) (u d) b₁)) = b₁ ∧
        (∀ t : ℝ, 0 ≤ t → b₁ ≤ ellipsoidNormSq (A d) (u d t) →
          ellipsoidHittingTime (A d) (u d) b₁ ≤ t)) :
    (fun d : ℕ ↦ l2HittingTime (u d) δ) =Θ[atTop] g := by
  have hlam_le : lam_min ≤ lam_max := by
    have hlam : ∀ᶠ d : ℕ in atTop, lam_min ≤ lam_max :=
      hquad_ev.mono fun d ⟨_, hqd, hu₀d, _⟩ ↦ by
        have hnorm_pos : 0 < ‖WithLp.toLp 2 (u₀ d)‖ ^ 2 := by
          rw [euclidean_norm_sq_eq_sum_sq]
          exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
            ⟨⟨0, hk⟩, Finset.mem_univ _, sq_pos_of_pos (hu₀d ⟨0, hk⟩)⟩
        have := (hqd (u₀ d)).1.trans (hqd (u₀ d)).2; nlinarith
    exact hlam.exists.choose_spec
  have hb_hi : δ ^ 2 / lam_min ≤ 1 / 2 := by
    rw [div_le_iff₀ hlam_min]
    have hsq := pow_le_pow_left₀ hδ_pos.le hδ_le 2
    rw [Real.sq_sqrt (by positivity)] at hsq; linarith
  have hb_lo : δ ^ 2 / lam_max ≤ 1 / 2 :=
    (div_le_div_of_nonneg_left (sq_nonneg δ) hlam_min hlam_le).trans hb_hi
  have hb₀_pos : ∀ᶠ d : ℕ in atTop, 0 < ellipsoidNormSq (A d) (u₀ d) :=
    hquad_ev.mono fun d ⟨hAd, _, hu₀d, _⟩ ↦
      ellipsoidNormSq_pos hAd fun h0 ↦ lt_irrefl 0 (by simpa [h0] using hu₀d ⟨0, hk⟩)
  obtain ⟨_, _, m₂, _, hmb⟩ := eventually_bounds_of_isTheta_inv hb₀_pos hb₀
  obtain ⟨C_hi, _, hChi⟩ := (hΘ _ (div_pos (sq_pos_of_pos hδ_pos) hlam_min) hb_hi).1.exists_pos
  obtain ⟨K_lo, hKlo_pos, hKlo⟩ :=
    (hΘ _ (div_pos (sq_pos_of_pos hδ_pos) hlam_max) hb_lo).2.exists_pos
  refine isTheta_of_eventually_bounds (c₁ := K_lo⁻¹) (c₂ := C_hi) (inv_pos.mpr hKlo_pos) ?_
  filter_upwards [hg_nn, hquad_ev, hmb,
      eventually_mul_inv_le (m := m₂) (div_pos (sq_pos_of_pos hδ_pos) hlam_max),
      hfin _ (div_pos (sq_pos_of_pos hδ_pos) hlam_max) hb_lo,
      hfin _ (div_pos (sq_pos_of_pos hδ_pos) hlam_min) hb_hi, hChi.bound, hKlo.bound] with
    d hgd ⟨hAd, hqd, _, hcont⟩ ⟨_, _, hhigh_b⟩ hm₂_blow hfin_lo hfin_hi hbd_hi hbd_lo
  have hb₀_lo : ellipsoidNormSq (A d) (u₀ d) ≤ δ ^ 2 / lam_max := hhigh_b.trans hm₂_blow
  obtain ⟨hlo_nn, _, hlo_min⟩ := hfin_lo hb₀_lo
  obtain ⟨hhi_nn, hhi_eq, _⟩ :=
    hfin_hi (hb₀_lo.trans (div_le_div_of_nonneg_left (sq_nonneg δ) hlam_min hlam_le))
  have hcont_l2 : ContinuousOn (fun t ↦ ‖WithLp.toLp 2 (u d t)‖) (Set.Ici 0) := by
    have hfn : (fun t ↦ ‖WithLp.toLp 2 (u d t)‖) = fun t ↦ Real.sqrt (∑ j : Fin k, u d t j ^ 2) :=
      funext fun t ↦ by rw [← Real.sqrt_sq (norm_nonneg _), euclidean_norm_sq_eq_sum_sq]
    rw [hfn]
    exact Real.continuous_sqrt.comp_continuousOn <|
      continuousOn_finset_sum_real Finset.univ fun j _ ↦
        ((continuous_apply j).comp_continuousOn hcont).pow 2
  have hsub : {t : ℝ | 0 ≤ t ∧ δ ^ 2 / lam_min ≤ ellipsoidNormSq (A d) (u d t)} ⊆
      {t : ℝ | 0 ≤ t ∧ δ ≤ ‖WithLp.toLp 2 (u d t)‖} := by
    rintro t ⟨ht, hb⟩; refine ⟨ht, ?_⟩
    have hm := (eq_l2_matrix_norm hAd hlam_min hlam_max hqd (u d t)).1
    have := (div_le_iff₀ hlam_min).mp hb; nlinarith [norm_nonneg (WithLp.toLp 2 (u d t))]
  have hne_hi : {t : ℝ | 0 ≤ t ∧ δ ^ 2 / lam_min ≤ ellipsoidNormSq (A d) (u d t)}.Nonempty :=
    ⟨ellipsoidHittingTime (A d) (u d) (δ ^ 2 / lam_min), hhi_nn, hhi_eq.symm.le⟩
  have hbdd_l2 : BddBelow {t : ℝ | 0 ≤ t ∧ δ ≤ ‖WithLp.toLp 2 (u d t)‖} := ⟨0, fun t ht ↦ ht.1⟩
  have hmem_l2 := (isClosed_Ici.isClosed_le continuousOn_const hcont_l2).csInf_mem
    (hne_hi.mono hsub) hbdd_l2
  have hsand_lo : ellipsoidHittingTime (A d) (u d) (δ ^ 2 / lam_max) ≤ l2HittingTime (u d) δ := by
    refine hlo_min _ hmem_l2.1 ?_
    have hm := (eq_l2_matrix_norm hAd hlam_min hlam_max hqd (u d (l2HittingTime (u d) δ))).2
    have hsq : δ ^ 2 ≤ ‖WithLp.toLp 2 (u d (l2HittingTime (u d) δ))‖ ^ 2 :=
      pow_le_pow_left₀ hδ_pos.le hmem_l2.2 2
    rw [div_le_iff₀ hlam_max]; linarith
  have hsand_hi : l2HittingTime (u d) δ ≤ ellipsoidHittingTime (A d) (u d) (δ ^ 2 / lam_min) :=
    csInf_le_csInf hbdd_l2 hne_hi hsub
  rw [Real.norm_of_nonneg hhi_nn, Real.norm_of_nonneg hgd] at hbd_hi
  rw [Real.norm_of_nonneg hgd, Real.norm_of_nonneg hlo_nn] at hbd_lo
  exact ⟨hgd, ((inv_mul_le_iff₀ hKlo_pos).mpr (by linarith)).trans hsand_lo, hsand_hi.trans hbd_hi⟩

/-- **$\ell_2$-norm asymptotic time complexity for $p^* \ge 3$ (`thm:time-complexity`,
`thm:time-complexity-app`)**: for any fixed target norm $\delta \in (0, \sqrt{\lambda_{\min}/2}]$,
the hitting time $T_{\ell_2}(\delta)$ to reach $\|u(T)\|_2 \ge \delta$ satisfies
$T_{\ell_2}(\delta) = \Theta(d^{p^*/2 - 1})$ as $d \to \infty$. -/
theorem l2_time_complexity_isTheta_p_ge_3 {k : ℕ} (hk : 1 ≤ k)
    {A : ℕ → Matrix (Fin k) (Fin k) ℝ} {lam_min lam_max : ℝ}
    (hlam_min : 0 < lam_min) (hlam_max : 0 < lam_max)
    {c : ℕ → ℝ} {p_star : ℕ} (hp3 : 3 ≤ p_star)
    (hc : ∀ p ≥ p_star, 0 ≤ c p) (hc_pos : 0 < c p_star)
    (hconv : Summable fun r : ℕ ↦
      c (r + p_star) * ((r + p_star : ℕ) : ℝ) * lam_max ^ ((r + p_star : ℝ) / 2))
    {u₀ : ℕ → Fin k → ℝ} {u : ℕ → ℝ → Fin k → ℝ}
    (hsys : ∀ᶠ d : ℕ in atTop, (A d).PosDef ∧ (∀ j : Fin k, A d j j = 1) ∧
      (∀ j j' : Fin k, 0 ≤ A d j j') ∧
      (∀ x : Fin k → ℝ,
        lam_min * ‖WithLp.toLp 2 x‖ ^ 2 ≤ dotProduct x (A d *ᵥ x) ∧
          dotProduct x (A d *ᵥ x) ≤ lam_max * ‖WithLp.toLp 2 x‖ ^ 2) ∧
      (∀ j : Fin k, 0 < u₀ d j) ∧ IsProjectedCorrODE (A d) c p_star (u₀ d) (u d))
    (hb₀ : (fun d : ℕ ↦ ellipsoidNormSq (A d) (u₀ d)) =Θ[atTop] fun d : ℕ ↦ ((d : ℝ))⁻¹)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ Real.sqrt (lam_min / 2)) :
    (fun d : ℕ ↦ l2HittingTime (u d) δ) =Θ[atTop]
      fun d : ℕ ↦ (d : ℝ) ^ ((p_star : ℝ) / 2 - 1) :=
  l2HittingTime_isTheta_of_ellipsoid hk hlam_min hlam_max hδ_pos hδ_le
    (Eventually.of_forall fun d ↦ Real.rpow_nonneg (Nat.cast_nonneg d) _) hb₀
    (hsys.mono fun _ ⟨hAd, _, _, hqd, hu₀d, hoded⟩ ↦
      ⟨hAd, hqd, hu₀d, fun t ht ↦ (hoded.2 t ht).continuousWithinAt⟩)
    (fun _ hb₁ hb₁_half ↦
      time_complexity_isTheta_p_ge_3 hk hlam_min hlam_max hp3 hc hc_pos hconv hsys hb₀ hb₁ hb₁_half)
    (fun _ _ hb₁_half ↦ hsys.mono fun _ ⟨hAd, hdiag_d, hAnn_d, hqd, hu₀d, hoded⟩ hb₀_le ↦ by
      have h := time_complexity_p_ge_3 hk hAd hdiag_d hAnn_d hlam_min hlam_max hqd hp3
        hc hc_pos hconv hu₀d hoded hb₀_le hb₁_half
      exact ⟨h.1, h.2.1, h.2.2.1⟩)

/-- **$\ell_2$-norm asymptotic time complexity for $p^* = 2$ (`thm:time-complexity`,
`thm:time-complexity-app`)**: for any fixed target norm $\delta \in (0, \sqrt{\lambda_{\min}/2}]$,
the hitting time $T_{\ell_2}(\delta)$ to reach $\|u(T)\|_2 \ge \delta$ satisfies
$T_{\ell_2}(\delta) = \Theta(\log d)$ as $d \to \infty$. -/
theorem l2_time_complexity_isTheta_p_eq_2 {k : ℕ} (hk : 1 ≤ k)
    {A : ℕ → Matrix (Fin k) (Fin k) ℝ} {lam_min lam_max : ℝ}
    (hlam_min : 0 < lam_min) (hlam_max : 0 < lam_max)
    {c : ℕ → ℝ} (hc : ∀ p ≥ 2, 0 ≤ c p) (hc_pos : 0 < c 2)
    (hconv : Summable fun r : ℕ ↦
      c (r + 2) * ((r + 2 : ℕ) : ℝ) * lam_max ^ ((r + 2 : ℝ) / 2))
    {u₀ : ℕ → Fin k → ℝ} {u : ℕ → ℝ → Fin k → ℝ}
    (hsys : ∀ᶠ d : ℕ in atTop, (A d).PosDef ∧ (∀ j : Fin k, A d j j = 1) ∧
      (∀ j j' : Fin k, 0 ≤ A d j j') ∧
      (∀ x : Fin k → ℝ,
        lam_min * ‖WithLp.toLp 2 x‖ ^ 2 ≤ dotProduct x (A d *ᵥ x) ∧
          dotProduct x (A d *ᵥ x) ≤ lam_max * ‖WithLp.toLp 2 x‖ ^ 2) ∧
      (∀ j : Fin k, 0 < u₀ d j) ∧ IsProjectedCorrODE (A d) c 2 (u₀ d) (u d))
    (hb₀ : (fun d : ℕ ↦ ellipsoidNormSq (A d) (u₀ d)) =Θ[atTop] fun d : ℕ ↦ ((d : ℝ))⁻¹)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ Real.sqrt (lam_min / 2)) :
    (fun d : ℕ ↦ l2HittingTime (u d) δ) =Θ[atTop] fun d : ℕ ↦ Real.log (d : ℝ) :=
  l2HittingTime_isTheta_of_ellipsoid hk hlam_min hlam_max hδ_pos hδ_le
    ((eventually_ge_atTop (1 : ℕ)).mono fun d hd1 ↦ Real.log_nonneg (by exact_mod_cast hd1)) hb₀
    (hsys.mono fun _ ⟨hAd, _, _, hqd, hu₀d, hoded⟩ ↦
      ⟨hAd, hqd, hu₀d, fun t ht ↦ (hoded.2 t ht).continuousWithinAt⟩)
    (fun _ hb₁ hb₁_half ↦
      time_complexity_isTheta_p_eq_2 hk hlam_min hlam_max hc hc_pos hconv hsys hb₀ hb₁ hb₁_half)
    (fun _ _ hb₁_half ↦ hsys.mono fun _ ⟨hAd, hdiag_d, hAnn_d, hqd, hu₀d, hoded⟩ hb₀_le ↦ by
      have h := time_complexity_p_eq_2 hk hAd hdiag_d hAnn_d hlam_min hlam_max hqd
        hc hc_pos hconv hu₀d hoded hb₀_le hb₁_half
      exact ⟨h.1, h.2.1, h.2.2.1⟩)

/-- **Spherical gradient flow asymptotic time complexity for $p^* \ge 3$ (`thm:time-complexity`)**:
combining `isProjectedCorrODE_of_isSphericalGradientFlow`,
`isTheta_ellipsoidNormSq_of_coord_isTheta`, and `l2_time_complexity_isTheta_p_ge_3`, if $w_d(t)$
solves the spherical gradient flow of `dualSphereLoss σ σ_star (v d) (C d)` with coordinatewise
initialization $\langle v_{d,j}, w_{d,0} \rangle = \Theta(d^{-1/2})$, then the $\ell_2$-norm
hitting time of $u_d(t) = V_d^T w_d(t)$ to reach $\|u_d(T)\|_2 \ge \delta$ satisfies
$T_{\ell_2}(\delta) = \Theta(d^{p^*/2 - 1})$. -/
theorem spherical_time_complexity_isTheta_p_ge_3 {k : ℕ} (hk : 1 ≤ k)
    {σ σ_star : ℝ → ℝ} {p_star : ℕ} (hp3 : 3 ≤ p_star)
    (hp_exp : HasInformationExponent σ_star p_star)
    (hc_pos : AssumpPosInitCoeff σ σ_star p_star)
    (hc_nn : AssumpHermiteCoeff σ σ_star p_star)
    {lam_min lam_max : ℝ} (hlam_min : 0 < lam_min) (hlam_max : 0 < lam_max)
    (hconv : AssumpSeriesConvergence σ σ_star p_star lam_max)
    {v : (d : ℕ) → Fin k → EuclideanSpace ℝ (Fin d)} {C : ℕ → ℝ}
    {w₀ : (d : ℕ) → EuclideanSpace ℝ (Fin d)}
    {w : (d : ℕ) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsys : ∀ᶠ d : ℕ in atTop,
      (Matrix.gram ℝ (v d)).PosDef ∧ (∀ j : Fin k, ‖v d j‖ = 1) ∧ AssumpIndexVectors (v d) ∧
      (∀ x : Fin k → ℝ,
        lam_min * ‖WithLp.toLp 2 x‖ ^ 2 ≤ dotProduct x ((Matrix.gram ℝ (v d)) *ᵥ x) ∧
          dotProduct x ((Matrix.gram ℝ (v d)) *ᵥ x) ≤ lam_max * ‖WithLp.toLp 2 x‖ ^ 2) ∧
      (∀ j : Fin k, 0 < projVec (v d) (w₀ d) j) ∧
      IsSphericalGradientFlow (dualSphereLoss σ σ_star (v d) (C d)) (w₀ d) (w d) ∧
      (∀ t ≥ (0 : ℝ), ∀ j : Fin k, |projVec (v d) (w d t) j| < Real.sqrt lam_max))
    (hu₀ : ∀ j : Fin k,
      (fun d : ℕ ↦ projVec (v d) (w₀ d) j) =Θ[atTop] fun d : ℕ ↦ (d : ℝ) ^ (-(1 / 2 : ℝ)))
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ Real.sqrt (lam_min / 2)) :
    (fun d : ℕ ↦ l2HittingTime (fun t ↦ projVec (v d) (w d t)) δ) =Θ[atTop]
      fun d : ℕ ↦ (d : ℝ) ^ ((p_star : ℝ) / 2 - 1) := by
  have hb₀ := isTheta_ellipsoidNormSq_of_coord_isTheta hk hlam_min hlam_max
    (hsys.mono fun _ h ↦ ⟨h.1, h.2.2.2.1⟩) hu₀
  have hconv' : Summable fun r : ℕ ↦ corrCoeff σ σ_star (r + p_star) *
      ((r + p_star : ℕ) : ℝ) * lam_max ^ ((r + p_star : ℝ) / 2) := by
    rw [assumpSeriesConvergence_iff] at hconv
    refine hconv.congr fun r ↦ ?_
    rw [abs_of_nonneg (mul_nonneg (hc_nn (r + p_star) (by omega)) (Nat.cast_nonneg _))]
  refine l2_time_complexity_isTheta_p_ge_3 hk hlam_min hlam_max hp3 hc_nn hc_pos hconv' ?_
    hb₀ hδ_pos hδ_le
  refine hsys.mono fun d ⟨hpos, hunit, hv, hqd, hu₀d, hflow, hbd⟩ ↦ ?_
  exact ⟨hpos, fun j ↦ by rw [Matrix.gram_apply, real_inner_self_eq_norm_sq, hunit j, one_pow],
    fun j j' ↦ by rw [Matrix.gram_apply]; exact hv j j', hqd, hu₀d,
    isProjectedCorrODE_of_isSphericalGradientFlow hlam_max hp_exp hconv hunit (C d) hflow hbd⟩

/-- **Spherical gradient flow asymptotic time complexity for $p^* = 2$ (`thm:time-complexity`)**:
combining `isProjectedCorrODE_of_isSphericalGradientFlow`,
`isTheta_ellipsoidNormSq_of_coord_isTheta`, and `l2_time_complexity_isTheta_p_eq_2`, when
$p^* = 2$ and $\langle v_{d,j}, w_{d,0} \rangle = \Theta(d^{-1/2})$, the $\ell_2$-norm hitting time
satisfies $T_{\ell_2}(\delta) = \Theta(\log d)$. -/
theorem spherical_time_complexity_isTheta_p_eq_2 {k : ℕ} (hk : 1 ≤ k)
    {σ σ_star : ℝ → ℝ}
    (hp_exp : HasInformationExponent σ_star 2)
    (hc_pos : AssumpPosInitCoeff σ σ_star 2)
    (hc_nn : AssumpHermiteCoeff σ σ_star 2)
    {lam_min lam_max : ℝ} (hlam_min : 0 < lam_min) (hlam_max : 0 < lam_max)
    (hconv : AssumpSeriesConvergence σ σ_star 2 lam_max)
    {v : (d : ℕ) → Fin k → EuclideanSpace ℝ (Fin d)} {C : ℕ → ℝ}
    {w₀ : (d : ℕ) → EuclideanSpace ℝ (Fin d)}
    {w : (d : ℕ) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsys : ∀ᶠ d : ℕ in atTop,
      (Matrix.gram ℝ (v d)).PosDef ∧ (∀ j : Fin k, ‖v d j‖ = 1) ∧ AssumpIndexVectors (v d) ∧
      (∀ x : Fin k → ℝ,
        lam_min * ‖WithLp.toLp 2 x‖ ^ 2 ≤ dotProduct x ((Matrix.gram ℝ (v d)) *ᵥ x) ∧
          dotProduct x ((Matrix.gram ℝ (v d)) *ᵥ x) ≤ lam_max * ‖WithLp.toLp 2 x‖ ^ 2) ∧
      (∀ j : Fin k, 0 < projVec (v d) (w₀ d) j) ∧
      IsSphericalGradientFlow (dualSphereLoss σ σ_star (v d) (C d)) (w₀ d) (w d) ∧
      (∀ t ≥ (0 : ℝ), ∀ j : Fin k, |projVec (v d) (w d t) j| < Real.sqrt lam_max))
    (hu₀ : ∀ j : Fin k,
      (fun d : ℕ ↦ projVec (v d) (w₀ d) j) =Θ[atTop] fun d : ℕ ↦ (d : ℝ) ^ (-(1 / 2 : ℝ)))
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ Real.sqrt (lam_min / 2)) :
    (fun d : ℕ ↦ l2HittingTime (fun t ↦ projVec (v d) (w d t)) δ) =Θ[atTop]
      fun d : ℕ ↦ Real.log (d : ℝ) := by
  have hb₀ := isTheta_ellipsoidNormSq_of_coord_isTheta hk hlam_min hlam_max
    (hsys.mono fun _ h ↦ ⟨h.1, h.2.2.2.1⟩) hu₀
  have hconv' : Summable fun r : ℕ ↦ corrCoeff σ σ_star (r + 2) *
      ((r + 2 : ℕ) : ℝ) * lam_max ^ ((r + 2 : ℝ) / 2) := by
    rw [assumpSeriesConvergence_iff] at hconv
    refine hconv.congr fun r ↦ ?_
    rw [abs_of_nonneg (mul_nonneg (hc_nn (r + 2) (by omega)) (Nat.cast_nonneg _))]
    simp only [Nat.cast_ofNat]
  refine l2_time_complexity_isTheta_p_eq_2 hk hlam_min hlam_max hc_nn hc_pos hconv' ?_
    hb₀ hδ_pos hδ_le
  refine hsys.mono fun d ⟨hpos, hunit, hv, hqd, hu₀d, hflow, hbd⟩ ↦ ?_
  exact ⟨hpos, fun j ↦ by rw [Matrix.gram_apply, real_inner_self_eq_norm_sq, hunit j, one_pow],
    fun j j' ↦ by rw [Matrix.gram_apply]; exact hv j j', hqd, hu₀d,
    isProjectedCorrODE_of_isSphericalGradientFlow hlam_max hp_exp hconv hunit (C d) hflow hbd⟩

end AsymptoticTimeComplexity

end Papers.arxiv_2411_08798
