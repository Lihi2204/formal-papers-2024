module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rose, "Gaussian upper heat kernel
   bounds and Faber-Krahn inequalities on graphs", arXiv:2410.11715,
   https://arxiv.org/abs/2410.11715v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11715.HeatKernelWeightedL2

import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2410_11715.RegularityDoubling

/-!
# Ball-Level and Clean Gaussian Upper Heat Kernel Bounds from Faber-Krahn Inequalities

This module formalizes Subsections 6.2 and 6.3 of Christian Rose, *Gaussian upper heat kernel
bounds and Faber-Krahn inequalities on graphs* (`arXiv:2410.11715v1`), deriving general ball-level
off-diagonal heat kernel bounds and clean Gaussian upper bounds from relative Faber-Krahn
inequalities, together with the normalizing-measure specialization, under standard Lean axioms.

## Main declarations

- **General ball-level off-diagonal upper heat kernel bounds**:
  `Papers.arxiv_2410_11715.upperBoundGammaConst`,
  `Papers.arxiv_2410_11715.upperBoundGammaConst_pos`,
  `Papers.arxiv_2410_11715.upperBoundGammaConst_eq_zero_of_le`,
  `Papers.arxiv_2410_11715.minimalHeatKernel_le_of_faberKrahn_balls`,
  `Papers.arxiv_2410_11715.exists_minimalHeatKernel_le_of_faberKrahn_balls`,
  `Papers.arxiv_2410_11715.minimalHeatKernel_le_of_faberKrahn_balls_eq_dim`.
- **Comparison of polynomial off-diagonal correction terms**:
  `Papers.arxiv_2410_11715.sq_arsinh_le_two_mul_sqrt_sub_one`,
  `Papers.arxiv_2410_11715.sq_arsinh_div_sqrt_sub_one_le_two`.
- **Relative Faber-Krahn to Gaussian upper bounds and normalizing-measure specialization**:
  `Papers.arxiv_2410_11715.gaussianCleanConst`,
  `Papers.arxiv_2410_11715.one_le_gaussianCleanConst`,
  `Papers.arxiv_2410_11715.gaussianCleanConst_pos`,
  `Papers.arxiv_2410_11715.gaussianCleanConst_eq_zero_of_le`,
  `Papers.arxiv_2410_11715.gaussianUpperBound_of_faberKrahn_pos`,
  `Papers.arxiv_2410_11715.gaussianUpperBound_of_faberKrahn`,
  `Papers.arxiv_2410_11715.exists_gaussianUpperBound_of_faberKrahn`,
  `Papers.arxiv_2410_11715.gaussianUpperBound_normalizing_of_faberKrahn`,
  `Papers.arxiv_2410_11715.exists_gaussianUpperBound_normalizing_of_faberKrahn`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.11715v1`), Section 6
(`main.tex:2089–2250`, Remark L2171). Weighted $\ell^2$
bounds and semigroup splitting live in `HeatKernelWeightedL2`, and the $\mathbb{Z}$ scaling
counterexample to the un-repaired denominator in Theorem 6.2 lives in
`GaussianBoundsCounterexample`.

## Formalization Notes

In `main.tex:2095–2118`, multiplying the $z = x$ factor with
denominator $(a_x \tau)^{n_x / 4}$ (`main.tex:2162–2163`) and the $z = y$ factor with denominator
$(a_y \tau)^{n_y / 4}$ yields the denominator $a_x^{n_x / 4} a_y^{n_y / 4} \tau^{n_{xy} / 2}$
rather than $(\sqrt{a_x a_y} \, \tau)^{n_{xy} / 2} = (a_x a_y)^{(n_x + n_y) / 8} \tau^{n_{xy} / 2}$
displayed in `main.tex:2105`. The two expressions coincide when $n_x = n_y$
(`minimalHeatKernel_le_of_faberKrahn_balls_eq_dim`), whereas for $n_x \ne n_y$ the displayed
$\sqrt{a_x a_y}$ expression violates joint measure-weight scaling $(b, m) \mapsto (\lambda b,
\lambda m)$ on $\mathbb{Z}$, as witnessed in `GaussianBoundsCounterexample`.
-/

public section

namespace Papers.arxiv_2410_11715

open WeightedGraph

/-! ### Section 6.2: Ball-Level Off-Diagonal Heat Kernel Bounds -/

section GeneralUpperBound

variable {X : Type*}

/-- Explicit prefactor constant
$C_{n, S} = \sqrt{2^{n / 2 + 4} \, \mathrm{integratedHeatConst}(n, S)}$ for the vertex correction
factor $\Gamma_z^n(\sqrt{\tau_\rho})$ in Theorem 6.2. -/
@[expose] noncomputable def upperBoundGammaConst (n S : ℝ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ (n / 2 + 4) * integratedHeatConst n S)

lemma upperBoundGammaConst_def (n S : ℝ) :
    upperBoundGammaConst n S = Real.sqrt ((2 : ℝ) ^ (n / 2 + 4) * integratedHeatConst n S) := rfl

/-- Strict positivity of `upperBoundGammaConst n S` for all $n, S \in \mathbb{R}$. -/
theorem upperBoundGammaConst_pos (n S : ℝ) : 0 < upperBoundGammaConst n S :=
  Real.sqrt_pos.mpr (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (integratedHeatConst_pos n S))

/-- For small jump sizes $0 \le S \le 1 / 288$ and $n \ge 0$, `upperBoundGammaConst n S`
coincides with its $S = 0$ value. -/
theorem upperBoundGammaConst_eq_zero_of_le {n S : ℝ} (hn : 0 ≤ n) (hS0 : 0 ≤ S)
    (hS1 : S ≤ 1 / 288) : upperBoundGammaConst n S = upperBoundGammaConst n 0 := by
  rw [upperBoundGammaConst_def, upperBoundGammaConst_def,
    integratedHeatConst_eq_zero_of_le hn hS0 hS1]

private lemma exp_two_le_sixteen : Real.exp 2 ≤ 16 := by
  have h1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  exact (pow_le_pow_left₀ (Real.exp_nonneg 1) h1 2).trans (by norm_num)

private lemma single_vertex_weightedNorm_bound {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (z : X) {az nz R₂ t d : ℝ}
    (haz : 0 < az) (hnz : 0 < nz) (hd : 0 ≤ d)
    (hR₂ : 288 * jumpSize b ρ ≤ R₂) (ht : (288 * jumpSize b ρ) ^ 2 ≤ t)
    (hFK : ∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ z (min (Real.sqrt t) R₂) →
      az * (subsetMeasure m U) ^ (-(2 / nz)) ≤ dirichletEigenvalue b m U) :
    let S := jumpSize b ρ
    let τ := min t (R₂ ^ 2)
    let η₀ := etaOpt S d t
    heatKernelWeightedNormSq b m ρ η₀ z (τ / 2) ≤
      (upperBoundGammaConst nz S *
        (max 1 (az ^ (nz / 2) / m z)) ^ (theta S nz (Real.sqrt (tauRho S τ d)) / 2) *
        ((max 1 ((t / S ^ 2) * (Real.arsinh (d * S / t)) ^ 2)) ^ (nz / 4) /
          (az ^ (nz / 4) * τ ^ (nz / 4)))) ^ 2 := by
  intro S τ η₀
  have hS_nn : 0 ≤ S := jumpSize_nonneg b ρ
  have hR_min_ge : 288 * S ≤ min (Real.sqrt t) R₂ :=
    le_min ((Real.sqrt_sq (by positivity : 0 ≤ 288 * S)).symm.trans_le (Real.sqrt_le_sqrt ht)) hR₂
  have hS_pos : 0 < S := jumpSize_pos_of_ball_faberKrahn hG z haz
    ((mul_nonneg (by norm_num) hS_nn).trans hR_min_ge) hFK
  have ht_pos : 0 < t := lt_of_lt_of_le (sq_pos_of_pos (by positivity)) ht
  have hR₂_pos : 0 < R₂ := lt_of_lt_of_le (by positivity) hR₂
  have hτ_pos : 0 < τ := lt_min ht_pos (sq_pos_of_pos hR₂_pos)
  have hτ_le_t : τ ≤ t := min_le_left _ _
  have hsqrt_τ : Real.sqrt τ = min (Real.sqrt t) R₂ := by
    dsimp only [τ]
    rcases le_total t (R₂ ^ 2) with hle | hge
    · have hsr : Real.sqrt t ≤ R₂ :=
        (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hR₂_pos.le)
      rw [min_eq_left hle, min_eq_left hsr]
    · have hsr : R₂ ≤ Real.sqrt t :=
        (Real.sqrt_sq hR₂_pos.le).symm.trans_le (Real.sqrt_le_sqrt hge)
      rw [min_eq_right hge, min_eq_right hsr, Real.sqrt_sq hR₂_pos.le]
  have hη₀_nn : 0 ≤ η₀ := etaOpt_nonneg hS_nn hd ht_pos
  let A := (τ / S ^ 2) * (Real.arsinh (d * S / t)) ^ 2
  let δ := 1 / max 1 A
  have hδ_pos : 0 < δ := div_pos zero_lt_one (zero_lt_one.trans_le (le_max_left 1 A))
  have hδ_le1 : δ ≤ 1 := div_le_one_of_le₀ (le_max_left 1 A) (zero_le_one.trans (le_max_left 1 A))
  have hFK_sqrt : ∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ z (Real.sqrt τ) →
      az * (subsetMeasure m U) ^ (-(2 / nz)) ≤ dirichletEigenvalue b m U := by
    rw [hsqrt_τ]; exact hFK
  have hint := heatKernelWeightedNormSq_le_of_faberKrahn hG z haz hnz
    (hsqrt_τ ▸ hR_min_ge) (div_pos hτ_pos zero_lt_two) hη₀_nn ⟨hδ_pos, hδ_le1⟩ hFK_sqrt
  have hmin_half : min (τ / 2) ((Real.sqrt τ) ^ 2) = τ / 2 := by
    rw [Real.sq_sqrt hτ_pos.le]; exact min_eq_left (by linarith)
  rw [hmin_half] at hint
  have hexp_le : Real.exp (2 * η₀ * Real.sqrt (δ * (τ / 2))) ≤ 16 := by
    have hprod_le : η₀ * Real.sqrt (δ * (τ / 2)) ≤ 1 := by
      have hsq : (η₀ * Real.sqrt (δ * (τ / 2))) ^ 2 ≤ 1 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        dsimp only [η₀, δ, A]
        rw [etaOpt_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hS_pos.ne')]
        by_cases hars : Real.arsinh (d * S / t) = 0
        · simp [hars]
        · have hle_max : (τ / S ^ 2) * (Real.arsinh (d * S / t)) ^ 2 ≤
              max 1 ((τ / S ^ 2) * (Real.arsinh (d * S / t)) ^ 2) := le_max_right 1 _
          calc ((1 / S) * Real.arsinh (d * S / t)) ^ 2 *
                (1 / max 1 ((τ / S ^ 2) * (Real.arsinh (d * S / t)) ^ 2) * (τ / 2))
              = (1 / 2) * (((τ / S ^ 2) * (Real.arsinh (d * S / t)) ^ 2) /
                  max 1 ((τ / S ^ 2) * (Real.arsinh (d * S / t)) ^ 2)) := by
                field_simp [hS_pos.ne']
            _ ≤ (1 / 2) * 1 := mul_le_mul_of_nonneg_left
                ((div_le_one (zero_lt_one.trans_le (le_max_left 1 _))).mpr hle_max) (by norm_num)
            _ ≤ 1 := by norm_num
      nlinarith [mul_nonneg hη₀_nn (Real.sqrt_nonneg (δ * (τ / 2)))]
    exact (Real.exp_le_exp.mpr (by linarith)).trans exp_two_le_sixteen
  have htauRho_le : tauRho S τ d ≤ δ * (τ / 2) := by
    rw [tauRho_def]
    have hars_le : Real.arsinh (d * S / t) ≤ Real.arsinh (d * S / τ) :=
      Real.arsinh_le_arsinh.mpr (div_le_div_of_nonneg_left (by positivity) hτ_pos hτ_le_t)
    have hars_nn : 0 ≤ Real.arsinh (d * S / t) :=
      Real.arsinh_nonneg_iff.mpr (by positivity)
    split_ifs with h0
    · have ht0 : Real.arsinh (d * S / t) = 0 := le_antisymm (hars_le.trans_eq h0) hars_nn
      dsimp only [δ, A]; simp [ht0]
    · dsimp only [δ, A]
      rcases le_total 1 ((τ / S ^ 2) * (Real.arsinh (d * S / t)) ^ 2) with h1 | h1
      · rw [max_eq_right h1]
        have ht_ne : Real.arsinh (d * S / t) ≠ 0 := fun h ↦ by simp [h] at h1; linarith
        have hsq_le : (Real.arsinh (d * S / t)) ^ 2 ≤ (Real.arsinh (d * S / τ)) ^ 2 :=
          pow_le_pow_left₀ hars_nn hars_le 2
        have hval : 1 / ((τ / S ^ 2) * (Real.arsinh (d * S / t)) ^ 2) * (τ / 2) =
            S ^ 2 / (2 * (Real.arsinh (d * S / t)) ^ 2) := by
          field_simp [hS_pos.ne', hτ_pos.ne', ht_ne]
        rw [hval]
        exact (min_le_right _ _).trans (div_le_div_of_nonneg_left (sq_nonneg S)
          (mul_pos zero_lt_two (sq_pos_of_ne_zero ht_ne))
          (mul_le_mul_of_nonneg_left hsq_le zero_le_two))
      · rw [max_eq_left h1, div_one, one_mul]; exact min_le_left _ _
  have htauRho_pos : 0 < tauRho S τ d := tauRho_pos hS_pos hτ_pos
  have htheta_le : theta S nz (Real.sqrt (δ * (τ / 2))) ≤
      theta S nz (Real.sqrt (tauRho S τ d)) :=
    theta_anti_right hS_nn hnz (Real.sqrt_pos.mpr htauRho_pos) (Real.sqrt_le_sqrt htauRho_le)
  have hgam_le : (max 1 (az ^ (nz / 2) / m z)) ^ (theta S nz (Real.sqrt (δ * (τ / 2)))) ≤
      (max 1 (az ^ (nz / 2) / m z)) ^ (theta S nz (Real.sqrt (tauRho S τ d))) :=
    Real.rpow_le_rpow_of_exponent_le (le_max_left 1 _) htheta_le
  have hmax_le : max 1 A ≤ max 1 ((t / S ^ 2) * (Real.arsinh (d * S / t)) ^ 2) :=
    max_le_max_left 1 (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hτ_le_t (sq_nonneg S)) (sq_nonneg _))
  have hden_eq : 1 / (az * δ * (τ / 2)) ^ (nz / 2) =
      (2 : ℝ) ^ (nz / 2) * (max 1 A) ^ (nz / 2) / (az ^ (nz / 2) * τ ^ (nz / 2)) := by
    have h1 : az * δ * (τ / 2) = (az * τ) / (2 * max 1 A) := by
      dsimp only [δ]; field_simp [(zero_lt_one.trans_le (le_max_left 1 A)).ne']
    rw [h1, Real.div_rpow (mul_nonneg haz.le hτ_pos.le) (by positivity),
      Real.mul_rpow haz.le hτ_pos.le, Real.mul_rpow zero_le_two (by positivity), one_div_div]
  have hstep : heatKernelWeightedNormSq b m ρ η₀ z (τ / 2) ≤
      ((2 : ℝ) ^ (nz / 2 + 4) * integratedHeatConst nz S) *
        (max 1 (az ^ (nz / 2) / m z)) ^ (theta S nz (Real.sqrt (tauRho S τ d))) *
        ((max 1 ((t / S ^ 2) * (Real.arsinh (d * S / t)) ^ 2)) ^ (nz / 2) /
          (az ^ (nz / 2) * τ ^ (nz / 2))) := by
    have hpow_max : (max 1 A) ^ (nz / 2) ≤
        (max 1 ((t / S ^ 2) * (Real.arsinh (d * S / t)) ^ 2)) ^ (nz / 2) :=
      Real.rpow_le_rpow (zero_le_one.trans (le_max_left 1 _)) hmax_le (by positivity)
    have h16 : (16 : ℝ) * (2 : ℝ) ^ (nz / 2) = (2 : ℝ) ^ (nz / 2 + 4) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_add zero_lt_two]
      congr 1; ring
    calc heatKernelWeightedNormSq b m ρ η₀ z (τ / 2)
        ≤ integratedHeatConst nz S * Real.exp (2 * η₀ * Real.sqrt (δ * (τ / 2))) *
            ((max 1 (az ^ (nz / 2) / m z)) ^ (theta S nz (Real.sqrt (δ * (τ / 2)))) *
              (1 / (az * δ * (τ / 2)) ^ (nz / 2))) :=
          hint.trans_eq (by ring)
      _ ≤ integratedHeatConst nz S * 16 *
            ((max 1 (az ^ (nz / 2) / m z)) ^ (theta S nz (Real.sqrt (tauRho S τ d))) *
              ((2 : ℝ) ^ (nz / 2) *
                (max 1 ((t / S ^ 2) * (Real.arsinh (d * S / t)) ^ 2)) ^ (nz / 2) /
                (az ^ (nz / 2) * τ ^ (nz / 2)))) := by
          rw [hden_eq]
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left hexp_le (integratedHeatConst_pos nz S).le)
            (mul_le_mul hgam_le
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow_max (by positivity)) (by positivity))
              (by positivity) (Real.rpow_nonneg (zero_le_one.trans (le_max_left 1 _)) _))
            (by positivity) (mul_nonneg (integratedHeatConst_pos nz S).le (by norm_num))
      _ = ((2 : ℝ) ^ (nz / 2 + 4) * integratedHeatConst nz S) *
            (max 1 (az ^ (nz / 2) / m z)) ^ (theta S nz (Real.sqrt (tauRho S τ d))) *
            ((max 1 ((t / S ^ 2) * (Real.arsinh (d * S / t)) ^ 2)) ^ (nz / 2) /
              (az ^ (nz / 2) * τ ^ (nz / 2))) := by
          have hr : integratedHeatConst nz S * 16 *
              ((max 1 (az ^ (nz / 2) / m z)) ^ (theta S nz (Real.sqrt (tauRho S τ d))) *
                ((2 : ℝ) ^ (nz / 2) *
                  (max 1 ((t / S ^ 2) * (Real.arsinh (d * S / t)) ^ 2)) ^ (nz / 2) /
                  (az ^ (nz / 2) * τ ^ (nz / 2)))) =
              ((16 * (2 : ℝ) ^ (nz / 2)) * integratedHeatConst nz S) *
                (max 1 (az ^ (nz / 2) / m z)) ^ (theta S nz (Real.sqrt (tauRho S τ d))) *
                ((max 1 ((t / S ^ 2) * (Real.arsinh (d * S / t)) ^ 2)) ^ (nz / 2) /
                  (az ^ (nz / 2) * τ ^ (nz / 2))) := by ring
          rw [hr, h16]
  refine hstep.trans_eq ?_
  have hrpow_sq : ∀ {u e : ℝ}, 0 ≤ u → (u ^ (e / 2)) ^ 2 = u ^ e := fun {u e} hu ↦ by
    rw [← Real.rpow_natCast (u ^ (e / 2)) 2, ← Real.rpow_mul hu]; congr 1; push_cast; ring
  have hrpow_q : ∀ {u : ℝ}, 0 ≤ u → (u ^ (nz / 4)) ^ 2 = u ^ (nz / 2) := fun {u} hu ↦ by
    rw [← Real.rpow_natCast (u ^ (nz / 4)) 2, ← Real.rpow_mul hu]; congr 1; push_cast; ring
  rw [upperBoundGammaConst_def, mul_pow, mul_pow,
    Real.sq_sqrt (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (integratedHeatConst_pos nz S)).le,
    hrpow_sq (zero_le_one.trans (le_max_left 1 _)), div_pow, mul_pow,
    hrpow_q (zero_le_one.trans (le_max_left 1 _)), hrpow_q haz.le, hrpow_q hτ_pos.le]

/-- **General Ball-Level Off-Diagonal Heat Kernel Upper Bound**: if $a_x, a_y, n_x, n_y > 0$,
$R_2 \ge 288 S$ (in particular $R_2 \ge 2 \cdot 288 S$), $t \ge (288 S)^2$ (in particular
$t \ge 2 \cdot (288 S)^2$), and $\lambda(U) \ge a_z \, m(U)^{-2 / n_z}$ holds on
$B_z(\sqrt{t} \wedge R_2)$ for $z \in \{x, y\}$, then
$p_t(x, y) \le \Gamma_x(\sqrt{\tau_\rho}) \, \Gamma_y(\sqrt{\tau_\rho}) \,
\frac{\bigl[1 \vee \frac{t}{S^2}\mathrm{arsinh}^2(\rho(x, y) S / t)\bigr]^{n_{xy} / 2}}
{a_x^{n_x / 4} a_y^{n_y / 4} (t \wedge R_2^2)^{n_{xy} / 2}}
e^{-\Lambda(t - (t \wedge R_2^2)) - \zeta(S, \rho(x, y), t)}$. -/
theorem minimalHeatKernel_le_of_faberKrahn_balls {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (x y : X) {ax ay nx ny R₂ t : ℝ}
    (hax : 0 < ax) (hay : 0 < ay) (hnx : 0 < nx) (hny : 0 < ny)
    (hR₂ : 288 * jumpSize b ρ ≤ R₂) (ht : (288 * jumpSize b ρ) ^ 2 ≤ t)
    (hFKx : ∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ x (min (Real.sqrt t) R₂) →
      ax * (subsetMeasure m U) ^ (-(2 / nx)) ≤ dirichletEigenvalue b m U)
    (hFKy : ∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ y (min (Real.sqrt t) R₂) →
      ay * (subsetMeasure m U) ^ (-(2 / ny)) ≤ dirichletEigenvalue b m U) :
    let S := jumpSize b ρ
    let τ := min t (R₂ ^ 2)
    let nxy := (nx + ny) / 2
    let rρ := Real.sqrt (tauRho S τ (ρ x y))
    minimalHeatKernel b m t x y ≤
      (upperBoundGammaConst nx S * (max 1 (ax ^ (nx / 2) / m x)) ^ (theta S nx rρ / 2)) *
        (upperBoundGammaConst ny S * (max 1 (ay ^ (ny / 2) / m y)) ^ (theta S ny rρ / 2)) *
        ((max 1 ((t / S ^ 2) * (Real.arsinh (ρ x y * S / t)) ^ 2)) ^ (nxy / 2) /
          (ax ^ (nx / 4) * ay ^ (ny / 4) * τ ^ (nxy / 2))) *
        Real.exp (-spectralBottom b m * (t - τ) - zeta S (ρ x y) t) := by
  intro S τ nxy rρ
  have hS_nn : 0 ≤ S := jumpSize_nonneg b ρ
  have hR_min_ge : 288 * S ≤ min (Real.sqrt t) R₂ :=
    le_min ((Real.sqrt_sq (by positivity : 0 ≤ 288 * S)).symm.trans_le (Real.sqrt_le_sqrt ht)) hR₂
  have hS_pos : 0 < S := jumpSize_pos_of_ball_faberKrahn hG x hax
    ((mul_nonneg (by norm_num) hS_nn).trans hR_min_ge) hFKx
  have ht_pos : 0 < t := lt_of_lt_of_le (sq_pos_of_pos (by positivity)) ht
  have hR₂_pos : 0 < R₂ := lt_of_lt_of_le (by positivity) hR₂
  have hτ_pos : 0 < τ := lt_min ht_pos (sq_pos_of_pos hR₂_pos)
  have hd_nn : 0 ≤ ρ x y := hG.isPseudometric.nonneg x y
  have hsplit := minimalHeatKernel_le_sqrt_weightedNormSq_mul_exp hG x y ht_pos
    (sq_pos_of_pos hR₂_pos)
  dsimp only at hsplit
  have hEx := single_vertex_weightedNorm_bound hG x hax hnx hd_nn hR₂ ht hFKx
  have hEy := single_vertex_weightedNorm_bound hG y hay hny hd_nn hR₂ ht hFKy
  dsimp only at hEx hEy
  let Bx := upperBoundGammaConst nx S * (max 1 (ax ^ (nx / 2) / m x)) ^ (theta S nx rρ / 2) *
    ((max 1 ((t / S ^ 2) * (Real.arsinh (ρ x y * S / t)) ^ 2)) ^ (nx / 4) /
      (ax ^ (nx / 4) * τ ^ (nx / 4)))
  let By := upperBoundGammaConst ny S * (max 1 (ay ^ (ny / 2) / m y)) ^ (theta S ny rρ / 2) *
    ((max 1 ((t / S ^ 2) * (Real.arsinh (ρ x y * S / t)) ^ 2)) ^ (ny / 4) /
      (ay ^ (ny / 4) * τ ^ (ny / 4)))
  have hBx_nn : 0 ≤ Bx := mul_nonneg
    (mul_nonneg (upperBoundGammaConst_pos nx S).le
      (Real.rpow_nonneg (zero_le_one.trans (le_max_left 1 _)) _))
    (div_nonneg (Real.rpow_nonneg (zero_le_one.trans (le_max_left 1 _)) _)
      (mul_nonneg (Real.rpow_nonneg hax.le _) (Real.rpow_nonneg hτ_pos.le _)))
  have hBy_nn : 0 ≤ By := mul_nonneg
    (mul_nonneg (upperBoundGammaConst_pos ny S).le
      (Real.rpow_nonneg (zero_le_one.trans (le_max_left 1 _)) _))
    (div_nonneg (Real.rpow_nonneg (zero_le_one.trans (le_max_left 1 _)) _)
      (mul_nonneg (Real.rpow_nonneg hay.le _) (Real.rpow_nonneg hτ_pos.le _)))
  have hprod_le : heatKernelWeightedNormSq b m ρ (etaOpt S (ρ x y) t) x (τ / 2) *
      heatKernelWeightedNormSq b m ρ (etaOpt S (ρ x y) t) y (τ / 2) ≤ (Bx * By) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul hEx hEy
      (heatKernelWeightedNormSq_nonneg b hG.hm.nonneg ρ _ y _) (sq_nonneg Bx)
  have hsqrt_le : Real.sqrt (heatKernelWeightedNormSq b m ρ (etaOpt S (ρ x y) t) x (τ / 2) *
      heatKernelWeightedNormSq b m ρ (etaOpt S (ρ x y) t) y (τ / 2)) ≤ Bx * By :=
    (Real.sqrt_le_sqrt hprod_le).trans_eq (Real.sqrt_sq (mul_nonneg hBx_nn hBy_nn))
  have hBxBy : Bx * By =
      (upperBoundGammaConst nx S * (max 1 (ax ^ (nx / 2) / m x)) ^ (theta S nx rρ / 2)) *
        (upperBoundGammaConst ny S * (max 1 (ay ^ (ny / 2) / m y)) ^ (theta S ny rρ / 2)) *
        ((max 1 ((t / S ^ 2) * (Real.arsinh (ρ x y * S / t)) ^ 2)) ^ (nxy / 2) /
          (ax ^ (nx / 4) * ay ^ (ny / 4) * τ ^ (nxy / 2))) := by
    dsimp only [Bx, By, nxy]
    have hM_add : (max 1 ((t / S ^ 2) * (Real.arsinh (ρ x y * S / t)) ^ 2)) ^ (nx / 4) *
        (max 1 ((t / S ^ 2) * (Real.arsinh (ρ x y * S / t)) ^ 2)) ^ (ny / 4) =
        (max 1 ((t / S ^ 2) * (Real.arsinh (ρ x y * S / t)) ^ 2)) ^ (((nx + ny) / 2) / 2) := by
      rw [← Real.rpow_add (zero_lt_one.trans_le (le_max_left 1 _))]; congr 1; ring
    have hτ_add : τ ^ (nx / 4) * τ ^ (ny / 4) = τ ^ (((nx + ny) / 2) / 2) := by
      rw [← Real.rpow_add hτ_pos]; congr 1; ring
    rw [← hM_add, ← hτ_add]; ring
  exact hsplit.trans ((mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_nonneg _)).trans_eq
    (by rw [hBxBy]))

/-- Existential form of the general ball-level off-diagonal heat kernel upper bound, exhibiting
constants $C_{n_x, S}, C_{n_y, S} > 0$. -/
theorem exists_minimalHeatKernel_le_of_faberKrahn_balls (nx ny S : ℝ) :
    ∃ Cx Cy : ℝ, 0 < Cx ∧ 0 < Cy ∧
      ∀ {X : Type*} {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ},
        IsIntrinsicPathMetric b m ρ → jumpSize b ρ = S →
        ∀ (x y : X) {ax ay R₂ t : ℝ},
          0 < ax → 0 < ay → 0 < nx → 0 < ny →
          2 * 288 * S ≤ R₂ → 2 * (288 * S) ^ 2 ≤ t →
          (∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ x (min (Real.sqrt t) R₂) →
            ax * (subsetMeasure m U) ^ (-(2 / nx)) ≤ dirichletEigenvalue b m U) →
          (∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ y (min (Real.sqrt t) R₂) →
            ay * (subsetMeasure m U) ^ (-(2 / ny)) ≤ dirichletEigenvalue b m U) →
          let τ := min t (R₂ ^ 2)
          let nxy := (nx + ny) / 2
          let rρ := Real.sqrt (tauRho S τ (ρ x y))
          minimalHeatKernel b m t x y ≤
            (Cx * (max 1 (ax ^ (nx / 2) / m x)) ^ (theta S nx rρ / 2)) *
              (Cy * (max 1 (ay ^ (ny / 2) / m y)) ^ (theta S ny rρ / 2)) *
              ((max 1 ((t / S ^ 2) * (Real.arsinh (ρ x y * S / t)) ^ 2)) ^ (nxy / 2) /
                (ax ^ (nx / 4) * ay ^ (ny / 4) * τ ^ (nxy / 2))) *
              Real.exp (-spectralBottom b m * (t - τ) - zeta S (ρ x y) t) :=
  ⟨upperBoundGammaConst nx S, upperBoundGammaConst ny S,
    upperBoundGammaConst_pos nx S, upperBoundGammaConst_pos ny S,
    fun {X b m ρ} hG hS x y {ax ay R₂ t} hax hay hnx hny hR₂ ht hFKx hFKy ↦ by
      subst hS
      have hS_nn : 0 ≤ jumpSize b ρ := jumpSize_nonneg b ρ
      exact minimalHeatKernel_le_of_faberKrahn_balls hG x y hax hay hnx hny
        (by linarith) (by nlinarith [sq_nonneg (288 * jumpSize b ρ)]) hFKx hFKy⟩

/-- Equal-dimension specialization ($n_x = n_y = n$) of `minimalHeatKernel_le_of_faberKrahn_balls`,
recovering the denominator $\bigl(\sqrt{a_x a_y} \, (t \wedge R_2^2)\bigr)^{n / 2}$. -/
theorem minimalHeatKernel_le_of_faberKrahn_balls_eq_dim {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (x y : X) {ax ay n R₂ t : ℝ}
    (hax : 0 < ax) (hay : 0 < ay) (hn : 0 < n)
    (hR₂ : 288 * jumpSize b ρ ≤ R₂) (ht : (288 * jumpSize b ρ) ^ 2 ≤ t)
    (hFKx : ∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ x (min (Real.sqrt t) R₂) →
      ax * (subsetMeasure m U) ^ (-(2 / n)) ≤ dirichletEigenvalue b m U)
    (hFKy : ∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ y (min (Real.sqrt t) R₂) →
      ay * (subsetMeasure m U) ^ (-(2 / n)) ≤ dirichletEigenvalue b m U) :
    let S := jumpSize b ρ
    let τ := min t (R₂ ^ 2)
    let rρ := Real.sqrt (tauRho S τ (ρ x y))
    minimalHeatKernel b m t x y ≤
      (upperBoundGammaConst n S * (max 1 (ax ^ (n / 2) / m x)) ^ (theta S n rρ / 2)) *
        (upperBoundGammaConst n S * (max 1 (ay ^ (n / 2) / m y)) ^ (theta S n rρ / 2)) *
        ((max 1 ((t / S ^ 2) * (Real.arsinh (ρ x y * S / t)) ^ 2)) /
          (Real.sqrt (ax * ay) * τ)) ^ (n / 2) *
        Real.exp (-spectralBottom b m * (t - τ) - zeta S (ρ x y) t) := by
  intro S τ rρ
  have hgen := minimalHeatKernel_le_of_faberKrahn_balls hG x y hax hay hn hn hR₂ ht hFKx hFKy
  dsimp only at hgen
  refine hgen.trans_eq ?_
  have hτ_nn : 0 ≤ τ := le_min (le_trans (sq_nonneg _) ht) (sq_nonneg R₂)
  have hsqrt_pow : (Real.sqrt (ax * ay)) ^ (n / 2) = ax ^ (n / 4) * ay ^ (n / 4) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow hax.le hay.le, Real.mul_rpow
      (Real.rpow_nonneg hax.le _) (Real.rpow_nonneg hay.le _),
      ← Real.rpow_mul hax.le, ← Real.rpow_mul hay.le]
    congr 1 <;> (congr 1; ring)
  rw [show (n + n) / 2 = n by ring,
    Real.div_rpow (zero_le_one.trans (le_max_left 1 _))
      (mul_nonneg (Real.sqrt_nonneg _) hτ_nn),
    Real.mul_rpow (Real.sqrt_nonneg _) hτ_nn, hsqrt_pow]

end GeneralUpperBound

/-! ### Section 6.3: Polynomial Correction Comparison and Clean Gaussian Upper Bounds -/

section CleanGaussianBounds

/-- **Polynomial Off-Diagonal Correction Bound** (Remark in Section 6): for every
$x \in \mathbb{R}$, $\mathrm{arsinh}(x)^2 \le 2 \bigl(\sqrt{1 + x^2} - 1\bigr)$. -/
theorem sq_arsinh_le_two_mul_sqrt_sub_one (x : ℝ) :
    (Real.arsinh x) ^ 2 ≤ 2 * (Real.sqrt (1 + x ^ 2) - 1) := by
  let u := |Real.arsinh x|
  have hu_nn : 0 ≤ u := abs_nonneg _
  have hu_sq : (Real.arsinh x) ^ 2 = u ^ 2 := (sq_abs _).symm
  have hcosh_eq : Real.sqrt (1 + x ^ 2) = Real.cosh u := by
    rw [← Real.cosh_arsinh x, ← Real.cosh_abs]
  rw [hu_sq, hcosh_eq]
  have hd : ∀ s : ℝ, HasDerivAt (fun r ↦ 2 * (Real.cosh r - 1) - r ^ 2)
      (2 * (Real.sinh s - s)) s := fun s ↦ by
    have h1 := ((Real.hasDerivAt_cosh s).sub_const 1).const_mul 2
    have h2 : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    exact (h1.sub h2).congr_deriv (by ring)
  have hsinh_ge : ∀ s : ℝ, 0 ≤ s → s ≤ Real.sinh s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hpos
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun r ↦ Real.sinh r - r)
        (fun r ↦ Real.cosh r - 1) hpos
        (fun r _ ↦ ((Real.hasDerivAt_sinh r).sub (hasDerivAt_id r)).continuousAt.continuousWithinAt)
        (fun r _ ↦ (Real.hasDerivAt_sinh r).sub (hasDerivAt_id r))
      have hdiv : 0 ≤ (Real.sinh s - s - (Real.sinh 0 - 0)) / (s - 0) :=
        hslope ▸ sub_nonneg.mpr (Real.one_le_cosh c)
      have hnum := ((div_nonneg_iff.mp hdiv).resolve_right fun h ↦ by linarith [h.2]).1
      simp only [Real.sinh_zero, sub_zero] at hnum
      linarith
  rcases eq_or_lt_of_le hu_nn with h0 | hpos
  · rw [← h0]; simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun r ↦ 2 * (Real.cosh r - 1) - r ^ 2) (fun r ↦ 2 * (Real.sinh r - r)) hpos
      (fun r _ ↦ (hd r).continuousAt.continuousWithinAt) (fun r _ ↦ hd r)
    have hderiv_nn : 0 ≤ 2 * (Real.sinh c - c) :=
      mul_nonneg zero_le_two (sub_nonneg.mpr (hsinh_ge c hc.1.le))
    have hdiv : 0 ≤ (2 * (Real.cosh u - 1) - u ^ 2 -
        (2 * (Real.cosh 0 - 1) - 0 ^ 2)) / (u - 0) := hslope ▸ hderiv_nn
    have hnum := ((div_nonneg_iff.mp hdiv).resolve_right fun h ↦ by linarith [h.2]).1
    simp only [Real.cosh_zero, sub_self, mul_zero, sq, sub_zero] at hnum
    linarith

/-- Quotient form of `sq_arsinh_le_two_mul_sqrt_sub_one` for $x \ne 0$:
$\mathrm{arsinh}(x)^2 / (\sqrt{1 + x^2} - 1) \le 2$. -/
theorem sq_arsinh_div_sqrt_sub_one_le_two {x : ℝ} (hx : x ≠ 0) :
    (Real.arsinh x) ^ 2 / (Real.sqrt (1 + x ^ 2) - 1) ≤ 2 := by
  have hden_pos : 0 < Real.sqrt (1 + x ^ 2) - 1 := by
    have hgt : 1 < 1 + x ^ 2 := lt_add_of_pos_right 1 (sq_pos_of_ne_zero hx)
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num [hgt] : (1 : ℝ) ^ 2 < 1 + x ^ 2)]
  exact (div_le_iff₀ hden_pos).mpr (by linarith [sq_arsinh_le_two_mul_sqrt_sub_one x])

variable {X : Type*}

/-- Explicit constant $C_{S, a_x, a_y, n_x, n_y} \ge 1$ in Theorem 6.3
(`gaussianUpperBound_of_faberKrahn`). -/
@[expose] noncomputable def gaussianCleanConst (S ax ay nx ny : ℝ) : ℝ :=
  max 1
    ((2 : ℝ) ^ (nx / 2 + 1) * upperBoundGammaConst nx S *
      ((2 : ℝ) ^ (ny / 2 + 1) * upperBoundGammaConst ny S) /
      (ax ^ (nx / 4) * ay ^ (ny / 4)))

lemma gaussianCleanConst_def (S ax ay nx ny : ℝ) :
    gaussianCleanConst S ax ay nx ny =
      max 1
        ((2 : ℝ) ^ (nx / 2 + 1) * upperBoundGammaConst nx S *
          ((2 : ℝ) ^ (ny / 2 + 1) * upperBoundGammaConst ny S) /
          (ax ^ (nx / 4) * ay ^ (ny / 4))) := rfl

/-- Lower bound $1 \le \mathrm{gaussianCleanConst}(S, a_x, a_y, n_x, n_y)$. -/
theorem one_le_gaussianCleanConst (S ax ay nx ny : ℝ) :
    1 ≤ gaussianCleanConst S ax ay nx ny := le_max_left 1 _

/-- Strict positivity of `gaussianCleanConst`. -/
theorem gaussianCleanConst_pos (S ax ay nx ny : ℝ) :
    0 < gaussianCleanConst S ax ay nx ny :=
  zero_lt_one.trans_le (one_le_gaussianCleanConst S ax ay nx ny)

/-- For small jump sizes $0 \le S \le 1 / 288$ and $n_x, n_y \ge 0$, `gaussianCleanConst`
coincides with its $S = 0$ value. -/
theorem gaussianCleanConst_eq_zero_of_le {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1 / 288)
    (ax ay : ℝ) {nx ny : ℝ} (hnx : 0 ≤ nx) (hny : 0 ≤ ny) :
    gaussianCleanConst S ax ay nx ny = gaussianCleanConst 0 ax ay nx ny := by
  rw [gaussianCleanConst_def, gaussianCleanConst_def,
    upperBoundGammaConst_eq_zero_of_le hnx hS0 hS1,
    upperBoundGammaConst_eq_zero_of_le hny hS0 hS1]

private lemma gamma_clean_bound {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) {R₁ R₂ : ℝ} (hR₁_pos : 0 < R₁)
    {a n : X → ℝ → ℝ} {z : X} (hFK : FaberKrahn b m ρ R₁ R₂ a n {z})
    {s : ℝ} (hs : s ∈ Set.Icc R₁ R₂) (haz : a z s ∈ Set.Ioc 0 1) (hnz : 0 < n z s) (r : ℝ)
    (hr : 0 ≤ r) :
    let S := jumpSize b ρ
    let az' := (a z s / s ^ 2) * (subsetMeasure m (intrinsicBall ρ z s)) ^ (2 / n z s)
    upperBoundGammaConst (n z s) S *
        (max 1 (az' ^ (n z s / 2) / m z)) ^ (theta S (n z s) r / 2) ≤
      (2 : ℝ) ^ (n z s / 2 + 1) * upperBoundGammaConst (n z s) S *
        Real.sqrt (phiLarge b m S n z r s) := by
  intro S az'
  have hs_pos : 0 < s := hR₁_pos.trans_le hs.1
  have hS_nn : 0 ≤ S := jumpSize_nonneg b ρ
  have haz_pos : 0 < a z s := haz.1
  have hmB_pos : 0 < subsetMeasure m (intrinsicBall ρ z s) :=
    subsetMeasure_intrinsicBall_pos hG z hs_pos.le
  have haz'_pow : az' ^ (n z s / 2) =
      (a z s) ^ (n z s / 2) * subsetMeasure m (intrinsicBall ρ z s) / s ^ (n z s) := by
    dsimp only [az']
    rw [Real.mul_rpow (div_pos haz_pos (sq_pos_of_pos hs_pos)).le
        (Real.rpow_nonneg hmB_pos.le _),
      Real.div_rpow haz_pos.le (sq_nonneg s),
      ← Real.rpow_mul hmB_pos.le,
      show (2 / n z s) * (n z s / 2) = 1 by field_simp [hnz.ne'], Real.rpow_one,
      ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le,
      show ((2 : ℕ) : ℝ) * (n z s / 2) = n z s by push_cast; ring, div_mul_eq_mul_div]
  have hFK_s : FaberKrahn b m ρ s s (fun _ _ ↦ a z s) (fun _ _ ↦ n z s) {z} := by
    intro w hw u hu U hU hUsub
    rcases Set.mem_singleton_iff.mp hw with rfl
    obtain rfl := le_antisymm hu.2 hu.1
    exact hFK w (Set.mem_singleton w) u hs U hU hUsub
  have hLR := localRegularity_single_of_faberKrahn_pos hG z haz_pos hnz hs_pos hFK_s
    z (Set.mem_singleton z) s ⟨le_rfl, le_rfl⟩
  dsimp only at hLR
  have hdiv_le : az' ^ (n z s / 2) / m z ≤
      4 ^ (n z s / 2) * nuTerm b m z (n z s) := by
    rw [haz'_pow, div_div, mul_comm (s ^ (n z s)) (m z)]
    have h4eq : (a z s) ^ (n z s / 2) * ((4 / a z s) ^ (n z s / 2) * nuTerm b m z (n z s)) =
        4 ^ (n z s / 2) * nuTerm b m z (n z s) := by
      rw [← mul_assoc, ← Real.mul_rpow haz_pos.le (div_nonneg (by norm_num) haz_pos.le),
        mul_div_cancel₀ 4 haz_pos.ne']
    have hs_eq2 : (subsetMeasure m (intrinsicBall ρ z s) / m z) / s ^ (n z s) ≤
        (4 / a z s) ^ (n z s / 2) * nuTerm b m z (n z s) := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hs_pos _)]
      exact hLR
    calc (a z s) ^ (n z s / 2) * subsetMeasure m (intrinsicBall ρ z s) / (m z * s ^ (n z s))
        = (a z s) ^ (n z s / 2) *
            ((subsetMeasure m (intrinsicBall ρ z s) / m z) / s ^ (n z s)) := by ring
      _ ≤ (a z s) ^ (n z s / 2) * ((4 / a z s) ^ (n z s / 2) * nuTerm b m z (n z s)) :=
          mul_le_mul_of_nonneg_left hs_eq2 (Real.rpow_nonneg haz_pos.le _)
      _ = 4 ^ (n z s / 2) * nuTerm b m z (n z s) := h4eq
  have hmax_le : max 1 (az' ^ (n z s / 2) / m z) ≤
      4 ^ (n z s / 2) * nuTerm b m z (n z s) :=
    max_le (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
      (one_le_nuTerm z hnz.le)) hdiv_le
  have htheta_nn : 0 ≤ theta S (n z s) r / 2 := div_nonneg (theta_nonneg hS_nn hnz hr) zero_le_two
  have hrpow_le : (max 1 (az' ^ (n z s / 2) / m z)) ^ (theta S (n z s) r / 2) ≤
      (4 ^ (n z s / 2) * nuTerm b m z (n z s)) ^ (theta S (n z s) r / 2) :=
    Real.rpow_le_rpow (zero_le_one.trans (le_max_left 1 _)) hmax_le htheta_nn
  have h4_bd : (4 : ℝ) ^ (n z s / 2 * (theta S (n z s) r / 2)) ≤ (2 : ℝ) ^ (n z s / 2 + 1) := by
    have h4_eq : (4 : ℝ) ^ (n z s / 2 * (theta S (n z s) r / 2)) =
        (2 : ℝ) ^ (n z s * theta S (n z s) r / 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    have hexp_le : n z s * theta S (n z s) r / 2 ≤ n z s / 2 + 1 := by
      have hmul := mul_le_mul_of_nonneg_left (theta_le (S := S) (r := r) hnz) hnz.le
      rw [mul_div_cancel₀ _ hnz.ne'] at hmul
      linarith
    rw [h4_eq]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
  have hphi_le : (4 ^ (n z s / 2) * nuTerm b m z (n z s)) ^ (theta S (n z s) r / 2) ≤
      (2 : ℝ) ^ (n z s / 2 + 1) * Real.sqrt (phiLarge b m S n z r s) := by
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (nuTerm_pos b m z (n z s)).le,
      ← Real.rpow_mul (by norm_num)]
    have hnu_eq : (nuTerm b m z (n z s)) ^ (theta S (n z s) r / 2) =
        Real.sqrt (phiLarge b m S n z r s) := by
      rw [phiLarge_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (nuTerm_pos b m z (n z s)).le]
      congr 1; ring
    rw [hnu_eq]
    exact mul_le_mul_of_nonneg_right h4_bd (Real.sqrt_nonneg _)
  have hcomb := mul_le_mul_of_nonneg_left (hrpow_le.trans hphi_le)
    (upperBoundGammaConst_pos (n z s) S).le
  refine hcomb.trans_eq ?_
  ring

private lemma gaussianUpperBound_single_pair {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) {R₁ R₂ : ℝ} (hR₁_pos : 0 < R₁)
    (hR₁ : 288 * jumpSize b ρ ≤ R₁) (hR₁₂ : R₁ ≤ R₂)
    {a n : X → ℝ → ℝ} {x y : X}
    (hax : ∀ s ∈ Set.Icc R₁ R₂, a x s ∈ Set.Ioc 0 1)
    (hay : ∀ s ∈ Set.Icc R₁ R₂, a y s ∈ Set.Ioc 0 1)
    (hnx : ∀ s ∈ Set.Icc R₁ R₂, 0 < n x s)
    (hny : ∀ s ∈ Set.Icc R₁ R₂, 0 < n y s)
    (hFKx : FaberKrahn b m ρ R₁ R₂ a n {x})
    (hFKy : FaberKrahn b m ρ R₁ R₂ a n {y})
    {t : ℝ} (ht_pos : 0 < t) (ht : R₁ ^ 2 ≤ t) :
    let S := jumpSize b ρ
    let s := min (Real.sqrt t) R₂
    let nxy := (n x s + n y s) / 2
    minimalHeatKernel b m t x y ≤
      (gaussianCleanConst S (a x s) (a y s) (n x s) (n y s) * psiTerm b m ρ S n x y s) *
        ((max 1 ((t / S ^ 2) * (Real.arsinh (ρ x y * S / t)) ^ 2)) ^ (nxy / 2) /
          Real.sqrt (subsetMeasure m (intrinsicBall ρ x s) *
            subsetMeasure m (intrinsicBall ρ y s))) *
        Real.exp (-spectralBottom b m * (t - min t (R₂ ^ 2)) - zeta S (ρ x y) t) := by
  intro S s nxy
  have hS_nn : 0 ≤ S := jumpSize_nonneg b ρ
  have hs_mem : s ∈ Set.Icc R₁ R₂ :=
    ⟨le_min ((Real.sqrt_sq hR₁_pos.le).symm.trans_le (Real.sqrt_le_sqrt ht)) hR₁₂, min_le_right _ _⟩
  have hs_pos : 0 < s := hR₁_pos.trans_le hs_mem.1
  have hax_mem := hax s hs_mem
  have hay_mem := hay s hs_mem
  have hnx_pos : 0 < n x s := hnx s hs_mem
  have hny_pos : 0 < n y s := hny s hs_mem
  let τ := min t (R₂ ^ 2)
  have hτ_pos : 0 < τ := lt_min ht_pos (sq_pos_of_pos (hR₁_pos.trans_le hR₁₂))
  have hs_sq : s ^ 2 = τ := by
    rcases le_total t (R₂ ^ 2) with hle | hge
    · have hsr : Real.sqrt t ≤ R₂ :=
        (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (hR₁_pos.trans_le hR₁₂).le)
      dsimp only [s, τ]
      rw [min_eq_left hsr, min_eq_left hle, Real.sq_sqrt ht_pos.le]
    · have hsr : R₂ ≤ Real.sqrt t :=
        (Real.sqrt_sq (hR₁_pos.trans_le hR₁₂).le).symm.trans_le (Real.sqrt_le_sqrt hge)
      dsimp only [s, τ]
      rw [min_eq_right hsr, min_eq_right hge]
  have hmBx_pos : 0 < subsetMeasure m (intrinsicBall ρ x s) :=
    subsetMeasure_intrinsicBall_pos hG x hs_pos.le
  have hmBy_pos : 0 < subsetMeasure m (intrinsicBall ρ y s) :=
    subsetMeasure_intrinsicBall_pos hG y hs_pos.le
  let ax' := (a x s / s ^ 2) * (subsetMeasure m (intrinsicBall ρ x s)) ^ (2 / n x s)
  let ay' := (a y s / s ^ 2) * (subsetMeasure m (intrinsicBall ρ y s)) ^ (2 / n y s)
  have hax'_pos : 0 < ax' := mul_pos (div_pos hax_mem.1 (sq_pos_of_pos hs_pos))
    (Real.rpow_pos_of_pos hmBx_pos _)
  have hay'_pos : 0 < ay' := mul_pos (div_pos hay_mem.1 (sq_pos_of_pos hs_pos))
    (Real.rpow_pos_of_pos hmBy_pos _)
  have hFK'_fn : ∀ (z : X) (az' : ℝ),
      FaberKrahn b m ρ R₁ R₂ a n {z} →
      az' = (a z s / s ^ 2) * (subsetMeasure m (intrinsicBall ρ z s)) ^ (2 / n z s) →
      ∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ z s →
        az' * (subsetMeasure m U) ^ (-(2 / n z s)) ≤ dirichletEigenvalue b m U := by
    intro z az' hFKz haz' U hU hUsub
    have hmU_pos : 0 < subsetMeasure m U :=
      subsetMeasure_pos_of_nonempty_finite hG.hm hU ((hG.hballs z s).subset hUsub)
    have h := hFKz z (Set.mem_singleton z) s hs_mem U hU hUsub
    have hdiv : (subsetMeasure m (intrinsicBall ρ z s) / subsetMeasure m U) ^ (2 / n z s) =
        (subsetMeasure m (intrinsicBall ρ z s)) ^ (2 / n z s) *
          (subsetMeasure m U) ^ (-(2 / n z s)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (subsetMeasure_nonneg hG.hm.nonneg _)
          (inv_nonneg.mpr hmU_pos.le), Real.inv_rpow hmU_pos.le, ← Real.rpow_neg hmU_pos.le]
    rw [hdiv, ← mul_assoc, ← haz'] at h
    exact h
  have hR₂_ge : 288 * S ≤ R₂ := hR₁.trans hR₁₂
  have ht_ge : (288 * S) ^ 2 ≤ t :=
    (pow_le_pow_left₀ (mul_nonneg (by norm_num) hS_nn) hR₁ 2).trans ht
  have hgen := minimalHeatKernel_le_of_faberKrahn_balls hG x y hax'_pos hay'_pos hnx_pos hny_pos
    hR₂_ge ht_ge (hFK'_fn x ax' hFKx rfl) (hFK'_fn y ay' hFKy rfl)
  dsimp only at hgen
  let rρ := Real.sqrt (tauRho S τ (ρ x y))
  have hrρ_eq : rρ = Real.sqrt (tauRho S (s ^ 2) (ρ x y)) := by dsimp only [rρ]; rw [hs_sq]
  have hgam_x := gamma_clean_bound hG hR₁_pos hFKx hs_mem hax_mem hnx_pos rρ (Real.sqrt_nonneg _)
  have hgam_y := gamma_clean_bound hG hR₁_pos hFKy hs_mem hay_mem hny_pos rρ (Real.sqrt_nonneg _)
  dsimp only at hgam_x hgam_y
  have hden_eq : ax' ^ (n x s / 4) * ay' ^ (n y s / 4) * τ ^ (nxy / 2) =
      (a x s ^ (n x s / 4) * a y s ^ (n y s / 4)) *
        Real.sqrt (subsetMeasure m (intrinsicBall ρ x s) *
          subsetMeasure m (intrinsicBall ρ y s)) := by
    have haz_q : ∀ {z : X} {hmBz_pos : 0 < subsetMeasure m (intrinsicBall ρ z s)}
        (hnz : 0 < n z s) (haz : 0 < a z s),
        ((a z s / s ^ 2) * (subsetMeasure m (intrinsicBall ρ z s)) ^ (2 / n z s)) ^ (n z s / 4) =
          a z s ^ (n z s / 4) * Real.sqrt (subsetMeasure m (intrinsicBall ρ z s)) /
            τ ^ (n z s / 4) := by
      intro z hmBz_pos hnz haz
      rw [Real.mul_rpow (div_pos haz (sq_pos_of_pos hs_pos)).le
          (Real.rpow_nonneg hmBz_pos.le _),
        Real.div_rpow haz.le (sq_nonneg s),
        ← Real.rpow_mul hmBz_pos.le,
        show (2 / n z s) * (n z s / 4) = 1 / 2 by field_simp [hnz.ne']; norm_num,
        ← Real.sqrt_eq_rpow, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le,
        show ((2 : ℕ) : ℝ) * (n z s / 4) = n z s / 2 by push_cast; ring]
      have hsτ : s ^ (n z s / 2) = τ ^ (n z s / 4) := by
        rw [← hs_sq, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]
        congr 1; push_cast; ring
      rw [hsτ, div_mul_eq_mul_div]
    rw [show ax' = (a x s / s ^ 2) * (subsetMeasure m (intrinsicBall ρ x s)) ^ (2 / n x s) by rfl,
      show ay' = (a y s / s ^ 2) * (subsetMeasure m (intrinsicBall ρ y s)) ^ (2 / n y s) by rfl,
      haz_q (hmBz_pos := hmBx_pos) hnx_pos hax_mem.1,
      haz_q (hmBz_pos := hmBy_pos) hny_pos hay_mem.1,
      Real.sqrt_mul hmBx_pos.le]
    have hτ_split : τ ^ (nxy / 2) = τ ^ (n x s / 4) * τ ^ (n y s / 4) := by
      rw [← Real.rpow_add hτ_pos]; dsimp only [nxy]; congr 1; ring
    rw [hτ_split]
    have hτx_ne : τ ^ (n x s / 4) ≠ 0 := (Real.rpow_pos_of_pos hτ_pos _).ne'
    have hτy_ne : τ ^ (n y s / 4) ≠ 0 := (Real.rpow_pos_of_pos hτ_pos _).ne'
    field_simp [hτx_ne, hτy_ne]
  have hgam_prod :
      (upperBoundGammaConst (n x s) S *
          (max 1 (ax' ^ (n x s / 2) / m x)) ^ (theta S (n x s) rρ / 2)) *
        (upperBoundGammaConst (n y s) S *
          (max 1 (ay' ^ (n y s / 2) / m y)) ^ (theta S (n y s) rρ / 2)) /
        (a x s ^ (n x s / 4) * a y s ^ (n y s / 4)) ≤
      gaussianCleanConst S (a x s) (a y s) (n x s) (n y s) * psiTerm b m ρ S n x y s := by
    have hmul := mul_le_mul hgam_x hgam_y
      (mul_nonneg (upperBoundGammaConst_pos (n y s) S).le
        (Real.rpow_nonneg (zero_le_one.trans (le_max_left 1 _)) _))
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (upperBoundGammaConst_pos (n x s) S).le) (Real.sqrt_nonneg _))
    have hsqrt_psi : Real.sqrt (phiLarge b m S n x rρ s) *
        Real.sqrt (phiLarge b m S n y rρ s) = psiTerm b m ρ S n x y s := by
      rw [← Real.sqrt_mul (phiLarge_pos _ _ _ _ _ _ _).le, psiTerm_def, hrρ_eq]
    have hden_pos : 0 < a x s ^ (n x s / 4) * a y s ^ (n y s / 4) :=
      mul_pos (Real.rpow_pos_of_pos hax_mem.1 _) (Real.rpow_pos_of_pos hay_mem.1 _)
    have hnum_le :
        (upperBoundGammaConst (n x s) S *
            (max 1 (ax' ^ (n x s / 2) / m x)) ^ (theta S (n x s) rρ / 2)) *
          (upperBoundGammaConst (n y s) S *
            (max 1 (ay' ^ (n y s / 2) / m y)) ^ (theta S (n y s) rρ / 2)) ≤
        ((2 : ℝ) ^ (n x s / 2 + 1) * upperBoundGammaConst (n x s) S *
            ((2 : ℝ) ^ (n y s / 2 + 1) * upperBoundGammaConst (n y s) S)) *
          psiTerm b m ρ S n x y s := by
      refine hmul.trans_eq ?_
      rw [← hsqrt_psi]; ring
    have hdiv_le :
        (upperBoundGammaConst (n x s) S *
            (max 1 (ax' ^ (n x s / 2) / m x)) ^ (theta S (n x s) rρ / 2)) *
          (upperBoundGammaConst (n y s) S *
            (max 1 (ay' ^ (n y s / 2) / m y)) ^ (theta S (n y s) rρ / 2)) /
          (a x s ^ (n x s / 4) * a y s ^ (n y s / 4)) ≤
        ((2 : ℝ) ^ (n x s / 2 + 1) * upperBoundGammaConst (n x s) S *
            ((2 : ℝ) ^ (n y s / 2 + 1) * upperBoundGammaConst (n y s) S) /
            (a x s ^ (n x s / 4) * a y s ^ (n y s / 4))) *
          psiTerm b m ρ S n x y s := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hnum_le hden_pos.le
    refine hdiv_le.trans (mul_le_mul_of_nonneg_right ?_ (psiTerm_pos _ _ _ _ _ _ _ _).le)
    rw [gaussianCleanConst_def]
    exact le_max_right 1 _
  rw [hden_eq] at hgen
  have hrearr :
      (upperBoundGammaConst (n x s) S *
          (max 1 (ax' ^ (n x s / 2) / m x)) ^ (theta S (n x s) rρ / 2)) *
        (upperBoundGammaConst (n y s) S *
          (max 1 (ay' ^ (n y s / 2) / m y)) ^ (theta S (n y s) rρ / 2)) *
        ((max 1 ((t / S ^ 2) * (Real.arsinh (ρ x y * S / t)) ^ 2)) ^ (nxy / 2) /
          ((a x s ^ (n x s / 4) * a y s ^ (n y s / 4)) *
            Real.sqrt (subsetMeasure m (intrinsicBall ρ x s) *
              subsetMeasure m (intrinsicBall ρ y s)))) =
      ((upperBoundGammaConst (n x s) S *
          (max 1 (ax' ^ (n x s / 2) / m x)) ^ (theta S (n x s) rρ / 2)) *
        (upperBoundGammaConst (n y s) S *
          (max 1 (ay' ^ (n y s / 2) / m y)) ^ (theta S (n y s) rρ / 2)) /
        (a x s ^ (n x s / 4) * a y s ^ (n y s / 4))) *
        ((max 1 ((t / S ^ 2) * (Real.arsinh (ρ x y * S / t)) ^ 2)) ^ (nxy / 2) /
          Real.sqrt (subsetMeasure m (intrinsicBall ρ x s) *
            subsetMeasure m (intrinsicBall ρ y s))) := by ring
  rw [hrearr] at hgen
  have hpoly_nn : 0 ≤ (max 1 ((t / S ^ 2) * (Real.arsinh (ρ x y * S / t)) ^ 2)) ^ (nxy / 2) /
      Real.sqrt (subsetMeasure m (intrinsicBall ρ x s) *
        subsetMeasure m (intrinsicBall ρ y s)) :=
    div_nonneg (Real.rpow_nonneg (zero_le_one.trans (le_max_left 1 _)) _) (Real.sqrt_nonneg _)
  exact hgen.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hgam_prod hpoly_nn) (Real.exp_nonneg _))

/-- **Gaussian Upper Bounds from Relative Faber-Krahn ($R_1 > 0$ form)**: if $R_1 > 0$,
$R_1 \ge 288 S$, $R_2 \ge 2 R_1$, and $FK(R_1, R_2, a, n)$ holds in $B \subseteq X$ with
$a_z(s) \in (0, 1]$ and $n_z(s) > 0$, then $G(R_1, R_2, C \Psi, n)$ holds in $B$ with the
explicit constant $C = \mathrm{gaussianCleanConst}(S, a_x(s), a_y(s), n_x(s), n_y(s)) \ge 1$. -/
theorem gaussianUpperBound_of_faberKrahn_pos {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) {R₁ R₂ : ℝ} (hR₁_pos : 0 < R₁)
    (hR₁ : 288 * jumpSize b ρ ≤ R₁) (hR₂ : 2 * R₁ ≤ R₂)
    {a n : X → ℝ → ℝ} {B : Set X}
    (ha : ∀ z ∈ B, ∀ s ∈ Set.Icc R₁ R₂, a z s ∈ Set.Ioc 0 1)
    (hn : ∀ z ∈ B, ∀ s ∈ Set.Icc R₁ R₂, 0 < n z s)
    (hFK : FaberKrahn b m ρ R₁ R₂ a n B) :
    GaussianUpperBound b m ρ R₁ R₂
      (fun x y s ↦ gaussianCleanConst (jumpSize b ρ) (a x s) (a y s) (n x s) (n y s) *
        psiTerm b m ρ (jumpSize b ρ) n x y s) n B := by
  intro x hx y hy t ht_pos ht
  have hFKx : FaberKrahn b m ρ R₁ R₂ a n {x} := fun z hz r hr U hU hUsub ↦
    hFK z ((Set.mem_singleton_iff.mp hz) ▸ hx) r hr U hU hUsub
  have hFKy : FaberKrahn b m ρ R₁ R₂ a n {y} := fun z hz r hr U hU hUsub ↦
    hFK z ((Set.mem_singleton_iff.mp hz) ▸ hy) r hr U hU hUsub
  exact gaussianUpperBound_single_pair hG hR₁_pos hR₁ (by linarith)
    (ha x hx) (ha y hy) (hn x hx) (hn y hy) hFKx hFKy ht_pos ht

/-- **Gaussian Upper Bounds from Relative Faber-Krahn** on a nontrivial graph: if
$R_2 \ge 2 R_1 \ge 2 \cdot 288 S$ and $FK(R_1, R_2, a, n)$ holds in $B \subseteq X$ with
$a_z(s) \in (0, 1]$ and $n_z(s) > 0$, then $G(R_1, R_2, C \Psi, n)$ holds in $B$ with
$C = \mathrm{gaussianCleanConst}(S, a_x(s), a_y(s), n_x(s), n_y(s)) \ge 1$. -/
theorem gaussianUpperBound_of_faberKrahn [Nontrivial X] {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) {R₁ R₂ : ℝ}
    (hR₁ : 288 * jumpSize b ρ ≤ R₁) (hR₂ : 2 * R₁ ≤ R₂)
    {a n : X → ℝ → ℝ} {B : Set X}
    (ha : ∀ z ∈ B, ∀ s ∈ Set.Icc R₁ R₂, a z s ∈ Set.Ioc 0 1)
    (hn : ∀ z ∈ B, ∀ s ∈ Set.Icc R₁ R₂, 0 < n z s)
    (hFK : FaberKrahn b m ρ R₁ R₂ a n B) :
    GaussianUpperBound b m ρ R₁ R₂
      (fun x y s ↦ gaussianCleanConst (jumpSize b ρ) (a x s) (a y s) (n x s) (n y s) *
        psiTerm b m ρ (jumpSize b ρ) n x y s) n B :=
  gaussianUpperBound_of_faberKrahn_pos hG
    (by linarith [jumpSize_pos_of_nontrivial hG]) hR₁ hR₂ ha hn hFK

/-- Existential form of `gaussianUpperBound_of_faberKrahn`: under $R_2 \ge 2 R_1 \ge 2 \cdot 288 S$
and $FK(R_1, R_2, a, n)$ in $B$, there exists $C \ge 1$ (independent of $R_2$) such that
$G(R_1, R_2, C \Psi, n)$ holds in $B$. -/
theorem exists_gaussianUpperBound_of_faberKrahn [Nontrivial X] {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) {R₁ R₂ : ℝ}
    (hR₁ : 288 * jumpSize b ρ ≤ R₁) (hR₂ : 2 * R₁ ≤ R₂)
    {a n : X → ℝ → ℝ} {B : Set X}
    (ha : ∀ z ∈ B, ∀ s ∈ Set.Icc R₁ R₂, a z s ∈ Set.Ioc 0 1)
    (hn : ∀ z ∈ B, ∀ s ∈ Set.Icc R₁ R₂, 0 < n z s)
    (hFK : FaberKrahn b m ρ R₁ R₂ a n B) :
    ∃ C : X → X → ℝ → ℝ, (∀ x y s, 1 ≤ C x y s) ∧
      GaussianUpperBound b m ρ R₁ R₂
        (fun x y s ↦ C x y s * psiTerm b m ρ (jumpSize b ρ) n x y s) n B :=
  ⟨fun x y s ↦ gaussianCleanConst (jumpSize b ρ) (a x s) (a y s) (n x s) (n y s),
    fun _ _ _ ↦ one_le_gaussianCleanConst _ _ _ _ _,
    gaussianUpperBound_of_faberKrahn hG hR₁ hR₂ ha hn hFK⟩

/-- **Clean Gaussian Upper Bounds for the Normalizing Measure**: for
$m = \mathrm{weightedDegree}(b)$, combinatorial distance, $R_2 \ge 2 R_1 \ge 600$, $a \in (0, 1]$,
and $n > 0$, $FK(R_1, R_2, a, n)$ in $B$ implies $G(R_1, R_2, C, n)$ in $B$ with the explicit
constant $C = \mathrm{gaussianCleanConst}(1, a, a, n, n) \ge 1$. -/
theorem gaussianUpperBound_normalizing_of_faberKrahn [Nontrivial X] {b : X → X → ℝ}
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {a n R₁ R₂ : ℝ} {B : Set X}
    (ha : a ∈ Set.Ioc 0 1) (hn : 0 < n) (hR₁ : 300 ≤ R₁) (hR₂ : 2 * R₁ ≤ R₂)
    (hFK : FaberKrahn b (weightedDegree b) (combinatorialDist b hb) R₁ R₂ (fun _ _ ↦ a)
      (fun _ _ ↦ n) B) :
    GaussianUpperBound b (weightedDegree b) (combinatorialDist b hb) R₁ R₂
      (fun _ _ _ ↦ gaussianCleanConst 1 a a n n) (fun _ _ ↦ n) B := by
  have hG := isIntrinsicPathMetric_normalizing hb hfin hconn
  have hS : jumpSize b (combinatorialDist b hb) = 1 :=
    jumpSize_combinatorialDist_eq_one hb hconn
  have hR₁S : 288 * jumpSize b (combinatorialDist b hb) ≤ R₁ := by rw [hS]; linarith
  have hGB := gaussianUpperBound_of_faberKrahn hG hR₁S hR₂
    (fun _ _ _ _ ↦ ha) (fun _ _ _ _ ↦ hn) hFK
  have hpsi : (fun x y s ↦
      gaussianCleanConst (jumpSize b (combinatorialDist b hb)) a a n n *
        psiTerm b (weightedDegree b) (combinatorialDist b hb)
          (jumpSize b (combinatorialDist b hb)) (fun _ _ ↦ n) x y s) =
      fun _ _ _ ↦ gaussianCleanConst 1 a a n n := by
    ext x y s; rw [hS, psiTerm_weightedDegree, mul_one]
  rwa [hpsi] at hGB

/-- Existential form of `gaussianUpperBound_normalizing_of_faberKrahn`, yielding a constant
$C = C_{a, n} \ge 1$ such that $G(R_1, R_2, C, n)$ holds in $B$. -/
theorem exists_gaussianUpperBound_normalizing_of_faberKrahn [Nontrivial X] {b : X → X → ℝ}
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {a n R₁ R₂ : ℝ} {B : Set X}
    (ha : a ∈ Set.Ioc 0 1) (hn : 0 < n) (hR₁ : 300 ≤ R₁) (hR₂ : 2 * R₁ ≤ R₂)
    (hFK : FaberKrahn b (weightedDegree b) (combinatorialDist b hb) R₁ R₂ (fun _ _ ↦ a)
      (fun _ _ ↦ n) B) :
    ∃ C : ℝ, 1 ≤ C ∧
      GaussianUpperBound b (weightedDegree b) (combinatorialDist b hb) R₁ R₂
        (fun _ _ _ ↦ C) (fun _ _ ↦ n) B :=
  ⟨gaussianCleanConst 1 a a n n, one_le_gaussianCleanConst 1 a a n n,
    gaussianUpperBound_normalizing_of_faberKrahn hb hfin hconn ha hn hR₁ hR₂ hFK⟩

end CleanGaussianBounds

end Papers.arxiv_2410_11715
