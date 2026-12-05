module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haizhong Li, Yao Wan, "Classification of
   solutions to the isotropic horospherical p-Minkowski problem in hyperbolic plane",
   arXiv:2405.04301, https://arxiv.org/abs/2405.04301, DOI: https://doi.org/10.1063/5.0264813.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2405_04301.EuclideanPeriod

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Andrews's Kernel Monotonicity, Sign-Swap Duality, and Euclidean Period Monotonicity

Pointwise radial derivative analysis of the rescaled Euclidean period kernels $\hat{J}_p(r, z)$
and $\hat{J}_{p,q}(r, z)$, sign-swap symmetry $\hat{\Theta}_{p,q}(r) = \hat{\Theta}_{-q,-p}(r)$,
and strict radial monotonicity of $\hat{\Theta}_p$ and $\hat{\Theta}_{p,q}$ on $(1, \infty)$ for
the isotropic horospherical $p$-Minkowski and $q$-weighted $p$-Minkowski problems in
$\mathbb{H}^2$ (`arXiv:2405.04301v1`), formalized under standard Lean axioms.

## Main declarations

* `deriv_hatJPQ_pos_counterexample`, `not_forall_deriv_hatJPQ_neg`: explicit rational-parameter
  counterexample at $(p, q, r, z) = (-3/2, 3, 3, -779/3872)$ where
  $\partial_r \hat{J}_{p,q}(r, z)$ is strictly positive despite $p < -1$, $1 \le q$, $1 < r$, and
  $z \in (-1, 1)$.
* `differentiableAt_hatJPQ`, `differentiableOn_hatJPQ`, `differentiableAt_hatJP`,
  `differentiableOn_hatJP`, `deriv_hatJPQ_neg_of_le_neg_p`, `deriv_hatJP_neg`,
  `strictAntiOn_hatJPQ_of_le_neg_p`, `strictAntiOn_hatJP`: radial differentiability and sharp
  pointwise kernel-derivative negativity $\partial_r \hat{J}_{p,q}(r, z) < 0$ for $1 \le q \le -p$
  with $p < -1$ (via Euler-ODE decomposition and maximum principle at $q = 1$, followed by a
  weighted power inequality for $q \ge 1$).
* `strictMonoOn_hatThetaPQ_of_le_neg_p`, `strictMonoOn_hatThetaP`, `prop_4_6`: strict increasing
  monotonicity of $\hat{\Theta}_{p,q}$ for $1 \le q \le -p$ and of $\hat{\Theta}_p$ for $p < -1$.
* `hatThetaPQ_swap`, `strictMonoOn_hatThetaPQ`, `prop_6_11_repaired`: sign-swap duality
  $\hat{\Theta}_{p,q}(r) = \hat{\Theta}_{-q,-p}(r)$ for $p < 0 < q$ and $r > 1$, unconditional
  strict increasing monotonicity of $\hat{\Theta}_{p,q}$ on $(1, \infty)$ for all $p < -1$ and
  $q \ge 1$, and the repaired combined statement.

## Source correspondence

* `main.tex` (`arXiv:2405.04301v1`) — `\label{Prop4.6}`
  (`prop_4_6`, `deriv_hatJP_neg`, `strictMonoOn_hatThetaP`, lines 697–700) and `\label{Prop6.11}`
  (`prop_6_11_repaired`, `deriv_hatJPQ_neg_of_le_neg_p`, `hatThetaPQ_swap`,
  `strictMonoOn_hatThetaPQ`, lines 1116–1118).

## Formalization Notes

* **Proposition 6.11 (`main.tex`, line 1117, `arXiv:2405.04301v1`)**: The first sentence asserts
  that $\frac{\partial}{\partial r} \hat{J}_{p,q}(r, z) < 0$ for all $z \in (-1, 1)$ whenever
  $p < -1$, $q \ge 1$, and $r > 1$. Pointwise negativity of $\partial_r \hat{J}_{p,q}(r, z)$ on
  $(-1, 1)$ holds on the sub-wedge $1 \le q \le -p$ (`deriv_hatJPQ_neg_of_le_neg_p`), whereas for
  $q > -p$ the derivative can become positive near $z = -1$: at
  $(p, q, r, z) = (-3/2, 3, 3, -779/3872)$, one has $\partial_r \hat{J}_{p,q}(r, z) > 0$
  (`deriv_hatJPQ_pos_counterexample`, `not_forall_deriv_hatJPQ_neg`). The second sentence of
  Proposition 6.11 — strict increasing monotonicity of $r \mapsto \hat{\Theta}_{p,q}(r)$ on
  $(1, \infty)$ — holds unconditionally for all $p < -1$ and $q \ge 1$ (`strictMonoOn_hatThetaPQ`,
  `prop_6_11_repaired`), transferred from $1 \le q \le -p$ to $q > -p$ via the sign-swap identity
  $\hat{\Theta}_{p,q}(r) = \hat{\Theta}_{-q,-p}(r)$ (`hatThetaPQ_swap`).
-/

@[expose] public section

open MeasureTheory Set Filter intervalIntegral
open scoped Topology

namespace Papers.arxiv_2405_04301

/-! ### Section 1: Explicit Counterexample to Unrestricted Kernel-Derivative Negativity -/

private noncomputable def counterexampleX (τ : ℝ) : ℝ :=
  3093 / 7744 * τ ^ 5 + 4651 / 7744

private noncomputable def counterexampleW (τ : ℝ) : ℝ :=
  τ ^ 6 + τ ^ 3 + 1 - (τ ^ 6 + τ ^ 3) * counterexampleX τ ^ (-3 / 5 : ℝ)

private lemma counterexampleX_three : counterexampleX 3 = 3125 / 32 := by
  norm_num [counterexampleX]

private lemma counterexampleX_rpow (a : ℝ) :
    counterexampleX 3 ^ (a / 5) = (5 / 2 : ℝ) ^ a := by
  have h5 : counterexampleX 3 = (5 / 2 : ℝ) ^ (5 : ℕ) := by
    rw [counterexampleX_three]; norm_num
  rw [h5, ← Real.rpow_natCast (5 / 2 : ℝ) 5, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

private lemma counterexampleW_three : counterexampleW 3 = 88577 / 125 := by
  have hx : counterexampleX 3 ^ (-3 / 5 : ℝ) = 8 / 125 := by
    rw [show (-3 / 5 : ℝ) = (-3 : ℝ) / 5 by ring, counterexampleX_rpow (-3),
      show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  dsimp [counterexampleW]; rw [hx]; norm_num

private lemma hatJPQ_counterexample_eq_of_one_lt {τ : ℝ} (hτ : 1 < τ) :
    hatJPQ (-3 / 2) 3 τ (-779 / 3872) =
      100 / (τ ^ 5 - 1) ^ 2 *
        (counterexampleX τ ^ (8 / 5 : ℝ) * counterexampleW τ ^ (1 / 3 : ℝ) -
          counterexampleX τ ^ 2) := by
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  have hτ3_sub : τ ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hτ (by norm_num)).ne'
  rw [hatJPQ_def]; dsimp only
  rw [show (4 * (3 : ℝ) - 2 * (-3 / 2 : ℝ)) / 3 = 5 by norm_num]
  have hr5 : τ ^ (5 : ℝ) = τ ^ 5 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hr6 : τ ^ (2 * (3 : ℝ)) = τ ^ 6 := by
    rw [show (2 * (3 : ℝ)) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrm3 : τ ^ (2 * (-3 / 2 : ℝ)) = (τ ^ 3)⁻¹ := by
    rw [show (2 * (-3 / 2 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hτ_pos.le,
      Real.rpow_natCast]
  have hden : 1 - (τ ^ 3)⁻¹ ≠ 0 := fun h ↦
    hτ3_sub (sub_eq_zero.mpr (inv_eq_one.mp (by linarith)))
  have hq1 : (τ ^ 6 - (τ ^ 3)⁻¹) / (1 - (τ ^ 3)⁻¹) = τ ^ 6 + τ ^ 3 + 1 := by
    field_simp [hτ_pos.ne', hden, hτ3_sub]; ring
  have hq2 : (1 - τ ^ 6) / (1 - (τ ^ 3)⁻¹) = -(τ ^ 6 + τ ^ 3) := by
    field_simp [hτ_pos.ne', hden, hτ3_sub]; ring
  have hx_eq : (τ ^ 5 - 1) / 2 * (-779 / 3872) + (τ ^ 5 + 1) / 2 = counterexampleX τ := by
    dsimp [counterexampleX]; ring
  rw [hr5, hr6, hrm3, hq1, hq2, hx_eq, show 4 * (5 : ℝ) ^ 2 = 100 by norm_num,
    show 2 * ((5 : ℝ) - 1) / 5 = 8 / 5 by norm_num,
    show 2 * (-3 / 2 : ℝ) / 5 = -3 / 5 by norm_num]
  dsimp [counterexampleW]; ring_nf

/-- At $(p, q, r, z) = (-3/2, 3, 3, -779/3872)$, the radial derivative of $\hat{J}_{p,q}$ is
strictly positive. -/
theorem deriv_hatJPQ_pos_counterexample :
    0 < deriv (fun τ ↦ hatJPQ (-3 / 2) 3 τ (-779 / 3872)) 3 := by
  have hx3 : counterexampleX 3 = 3125 / 32 := counterexampleX_three
  have hW3 : counterexampleW 3 = 88577 / 125 := counterexampleW_three
  have hx_m35 : counterexampleX 3 ^ (-3 / 5 : ℝ) = 8 / 125 := by
    rw [show (-3 / 5 : ℝ) = (-3 : ℝ) / 5 by ring, counterexampleX_rpow (-3),
      show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]; norm_num
  have hx_m85 : counterexampleX 3 ^ (-8 / 5 : ℝ) = 256 / 390625 := by
    rw [show (-8 / 5 : ℝ) = (-8 : ℝ) / 5 by ring, counterexampleX_rpow (-8),
      show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]; norm_num
  have hx_85 : counterexampleX 3 ^ (8 / 5 : ℝ) = 390625 / 256 := by
    rw [counterexampleX_rpow 8, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]; norm_num
  have hx_35 : counterexampleX 3 ^ (3 / 5 : ℝ) = 125 / 8 := by
    rw [counterexampleX_rpow 3, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]; norm_num
  have hdx : HasDerivAt counterexampleX (1252665 / 7744) 3 := by
    unfold counterexampleX
    exact (((hasDerivAt_pow 5 (3 : ℝ)).const_mul (3093 / 7744)).add_const
      (4651 / 7744)).congr_deriv (by norm_num)
  have hdx_m35 : HasDerivAt (fun τ ↦ counterexampleX τ ^ (-3 / 5 : ℝ))
      (-3006396 / 47265625) 3 := by
    refine (hdx.rpow_const (p := -3 / 5) (Or.inl (by rw [hx3]; norm_num))).congr_deriv ?_
    rw [show (-3 / 5 : ℝ) - 1 = -8 / 5 by ring, hx_m85]; norm_num
  have hdp63 : HasDerivAt (fun τ : ℝ ↦ τ ^ 6 + τ ^ 3) 1485 3 :=
    ((hasDerivAt_pow 6 (3 : ℝ)).fun_add (hasDerivAt_pow 3 (3 : ℝ))).congr_deriv (by norm_num)
  have hdW : HasDerivAt counterexampleW (67970163501 / 47265625) 3 := by
    unfold counterexampleW
    refine ((hdp63.add_const 1).fun_sub (hdp63.fun_mul hdx_m35)).congr_deriv ?_
    rw [hx_m35]; norm_num
  have hdW_13 : HasDerivAt (fun τ ↦ counterexampleW τ ^ (1 / 3 : ℝ))
      (22656721167 / 33493178125 * counterexampleW 3 ^ (1 / 3 : ℝ)) 3 := by
    refine (hdW.rpow_const (p := 1 / 3) (Or.inl (by rw [hW3]; norm_num))).congr_deriv ?_
    rw [Real.rpow_sub_one (by rw [hW3]; norm_num) (1 / 3 : ℝ), hW3]; ring
  have hdx_85 : HasDerivAt (fun τ ↦ counterexampleX τ ^ (8 / 5 : ℝ)) (31316625 / 7744) 3 := by
    refine (hdx.rpow_const (p := 8 / 5) (Or.inl (by rw [hx3]; norm_num))).congr_deriv ?_
    rw [show (8 / 5 : ℝ) - 1 = 3 / 5 by ring, hx_35]; norm_num
  have hdx_sq : HasDerivAt (fun τ ↦ counterexampleX τ ^ 2) (3914578125 / 123904) 3 :=
    (hdx.pow 2).congr_deriv (by rw [hx3]; norm_num)
  have hd_pref : HasDerivAt (fun τ : ℝ ↦ 100 / (τ ^ 5 - 1) ^ 2) (-10125 / 1771561) 3 := by
    have hd_den : HasDerivAt (fun τ : ℝ ↦ (τ ^ 5 - 1) ^ 2) 196020 3 :=
      (((hasDerivAt_pow 5 (3 : ℝ)).sub_const 1).pow 2).congr_deriv (by norm_num)
    exact ((hasDerivAt_const (3 : ℝ) (100 : ℝ)).div hd_den (by norm_num)).congr_deriv
      (by norm_num)
  have hd_inner := (hdx_85.fun_mul hdW_13).fun_sub hdx_sq
  have hd_prod : HasDerivAt
      (fun τ ↦ 100 / (τ ^ 5 - 1) ^ 2 *
        (counterexampleX τ ^ (8 / 5 : ℝ) * counterexampleW τ ^ (1 / 3 : ℝ) -
          counterexampleX τ ^ 2))
      (-1066716084375 / 20085703513216 * counterexampleW 3 ^ (1 / 3 : ℝ) +
        31640625 / 56689952) 3 :=
    (hd_pref.fun_mul hd_inner).congr_deriv (by rw [hx_85, hx3]; ring)
  have hd_J := hd_prod.congr_of_eventuallyEq
    ((lt_mem_nhds (by norm_num : (1 : ℝ) < 3)).mono fun _ hτ ↦
      hatJPQ_counterexample_eq_of_one_lt hτ)
  have hW_lt9 : counterexampleW 3 ^ (1 / 3 : ℝ) < 9 := by
    calc counterexampleW 3 ^ (1 / 3 : ℝ)
        < ((9 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_lt_rpow (by rw [hW3]; norm_num) (by rw [hW3]; norm_num) (by norm_num)
      _ = 9 := by rw [← Real.rpow_natCast 9 3, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [hd_J.deriv]; linarith

/-- The radial derivative of $\hat{J}_{p,q}(r, z)$ is not everywhere negative on the full domain
$p < -1$, $1 \le q$, $1 < r$, $z \in (-1, 1)$. -/
theorem not_forall_deriv_hatJPQ_neg :
    ¬ ∀ (p q r z : ℝ), p < -1 → 1 ≤ q → 1 < r → z ∈ Ioo (-1 : ℝ) 1 →
        deriv (fun τ ↦ hatJPQ p q τ z) r < 0 := by
  intro h
  linarith [h (-3 / 2) 3 3 (-779 / 3872) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩, deriv_hatJPQ_pos_counterexample]

/-! ### Section 2: Reparametrized Kernel `auxJTilde` and Radial Differentiability of `hatJPQ` -/

private noncomputable def hatT (p q r : ℝ) : ℝ :=
  (r ^ ((4 * q - 2 * p) / 3) + 1) / (r ^ ((4 * q - 2 * p) / 3) - 1)

private noncomputable def auxK (ρ t z : ℝ) : ℝ :=
  let A := ((t + 1) / (t + z)) ^ (3 / (2 - ρ))
  let B := ((t - 1) / (t + z)) ^ (3 / (2 - ρ))
  (A * (1 - B ^ ρ) - B * (1 - A ^ ρ)) / (A ^ ρ - B ^ ρ)

private noncomputable def auxJTilde (p q t z : ℝ) : ℝ :=
  (z + t) ^ 2 * (auxK (p / q) t z ^ (1 / q) - 1)

private lemma add_pos_of_mem_Icc {t z : ℝ} (ht : 1 < t) (hz : z ∈ Icc (-1 : ℝ) 1) :
    0 < t + z := by linarith [hz.1]

private lemma ratio_lt_one_lt {t z : ℝ} (ht : 1 < t) (hz : z ∈ Ioo (-1 : ℝ) 1) :
    0 < (t - 1) / (t + z) ∧ (t - 1) / (t + z) < 1 ∧ 1 < (t + 1) / (t + z) := by
  have htz : 0 < t + z := by linarith [hz.1]
  exact ⟨div_pos (by linarith) htz, (div_lt_one htz).mpr (by linarith [hz.1]),
    (one_lt_div htz).mpr (by linarith [hz.2])⟩

private lemma rpow_tangent_pos_of_neg {ρ x : ℝ} (hρ : ρ < 0) (hx0 : 0 < x) (hx1 : x ≠ 1) :
    0 < (1 + ρ * (x - 1) - x ^ ρ) / ρ := by
  set h : ℝ → ℝ := fun u ↦ (1 + ρ * (u - 1) - u ^ ρ) / ρ
  have hh1 : h 1 = 0 := by simp [h]
  have hh_deriv : ∀ u : ℝ, 0 < u → HasDerivAt h (1 - u ^ (ρ - 1)) u := fun u hu ↦ by
    have d1 : HasDerivAt (fun v : ℝ ↦ 1 + ρ * (v - 1)) ρ u := by
      simpa using (((hasDerivAt_id' u).sub_const 1).const_mul ρ).const_add 1
    convert (d1.sub (Real.hasDerivAt_rpow_const (p := ρ) (Or.inl hu.ne'))).div_const ρ using 1
    field_simp [hρ.ne]
  rcases lt_or_gt_of_ne hx1 with hx_lt | hx_gt
  · have hanti : StrictAntiOn h (Icc x 1) := strictAntiOn_of_deriv_neg (convex_Icc x 1)
      (fun u hu ↦ (hh_deriv u (hx0.trans_le hu.1)).continuousAt.continuousWithinAt)
      fun u hu ↦ by
        rw [interior_Icc] at hu; rw [(hh_deriv u (hx0.trans hu.1)).deriv]
        exact sub_neg.mpr
          (Real.one_lt_rpow_of_pos_of_lt_one_of_neg (hx0.trans hu.1) hu.2 (by linarith))
    simpa [hh1] using hanti (left_mem_Icc.mpr hx_lt.le) (right_mem_Icc.mpr hx_lt.le) hx_lt
  · have hmono : StrictMonoOn h (Icc 1 x) := strictMonoOn_of_deriv_pos (convex_Icc 1 x)
      (fun u hu ↦ (hh_deriv u (zero_lt_one.trans_le hu.1)).continuousAt.continuousWithinAt)
      fun u hu ↦ by
        rw [interior_Icc] at hu; rw [(hh_deriv u (zero_lt_one.trans hu.1)).deriv]
        exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hu.1 (by linarith))
    simpa [hh1] using hmono (left_mem_Icc.mpr hx_gt.le) (right_mem_Icc.mpr hx_gt.le) hx_gt

private lemma one_lt_auxK {ρ t z : ℝ} (hρ : ρ < 0) (ht : 1 < t) (hz : z ∈ Ioo (-1 : ℝ) 1) :
    1 < auxK ρ t z := by
  dsimp only [auxK]
  set A := ((t + 1) / (t + z)) ^ (3 / (2 - ρ)); set B := ((t - 1) / (t + z)) ^ (3 / (2 - ρ))
  obtain ⟨hB_base0, hB_base1, hA_base1⟩ := ratio_lt_one_lt ht hz
  have hexp : 0 < 3 / (2 - ρ) := div_pos (by norm_num) (by linarith)
  have hB0 := Real.rpow_pos_of_pos hB_base0 (3 / (2 - ρ))
  have hB1 : B < 1 := Real.rpow_lt_one hB_base0.le hB_base1 hexp
  have hA1 : 1 < A := Real.one_lt_rpow hA_base1 hexp
  have h_tanA := rpow_tangent_pos_of_neg hρ (zero_lt_one.trans hA1) hA1.ne'
  have h_tanB := rpow_tangent_pos_of_neg hρ hB0 hB1.ne
  have hAu : 0 < (A ^ ρ - 1) / ρ :=
    div_pos_of_neg_of_neg (sub_neg.mpr (Real.rpow_lt_one_of_one_lt_of_neg hA1 hρ)) hρ
  have hBv : 0 < (1 - B ^ ρ) / ρ :=
    div_pos_of_neg_of_neg (sub_neg.mpr (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hB0 hB1 hρ)) hρ
  have h_eq_div : (A * (1 - B ^ ρ) - B * (1 - A ^ ρ)) / (A ^ ρ - B ^ ρ) =
      (A * ((1 - B ^ ρ) / ρ) + B * ((A ^ ρ - 1) / ρ)) /
        ((A ^ ρ - 1) / ρ + (1 - B ^ ρ) / ρ) := by
    have hsub1 := (add_pos hAu hBv).ne'
    have hsub2 : A ^ ρ - B ^ ρ ≠ 0 := fun h0 ↦ hsub1 (by
      rw [← add_div, show A ^ ρ - 1 + (1 - B ^ ρ) = A ^ ρ - B ^ ρ by ring, h0, zero_div])
    field_simp [hρ.ne, hsub1, hsub2]; ring
  rw [h_eq_div, one_lt_div (add_pos hAu hBv)]
  have hA_lt : (A ^ ρ - 1) / ρ < A - 1 := by
    rw [show 1 + ρ * (A - 1) - A ^ ρ = ρ * ((A - 1) - (A ^ ρ - 1) / ρ) by
      field_simp [hρ.ne]; ring, mul_div_cancel_left₀ _ hρ.ne] at h_tanA; linarith
  have hB_gt : 1 - B < (1 - B ^ ρ) / ρ := by
    rw [show 1 + ρ * (B - 1) - B ^ ρ = ρ * ((1 - B ^ ρ) / ρ - (1 - B)) by
      field_simp [hρ.ne]; ring, mul_div_cancel_left₀ _ hρ.ne] at h_tanB; linarith
  nlinarith [mul_lt_mul'' hA_lt hB_gt hAu.le (sub_pos.mpr hB1).le]

private lemma auxJTilde_pos {p q t z : ℝ} (hp : p < 0) (hq : 0 < q) (ht : 1 < t)
    (hz : z ∈ Ioo (-1 : ℝ) 1) : 0 < auxJTilde p q t z :=
  mul_pos (sq_pos_of_pos (by linarith [hz.1]))
    (sub_pos.mpr (Real.one_lt_rpow (one_lt_auxK (div_neg_of_neg_of_pos hp hq) ht hz)
      (one_div_pos.mpr hq)))

private lemma hasDerivAt_ratio_rpow {c α t z : ℝ} (hc_pos : 0 < t + c) (htz : 0 < t + z) :
    HasDerivAt (fun τ ↦ ((τ + c) / (τ + z)) ^ α)
      (α * ((t + c) / (t + z)) ^ (α - 1) * ((z - c) / (t + z) ^ 2)) t := by
  have hd_div : HasDerivAt (fun τ ↦ (τ + c) / (τ + z)) ((z - c) / (t + z) ^ 2) t := by
    convert ((hasDerivAt_id' t).add_const c).div ((hasDerivAt_id' t).add_const z) htz.ne' using 1
    ring
  convert hd_div.rpow_const (Or.inl (div_pos hc_pos htz).ne') using 1; ring

private lemma differentiableAt_auxK {ρ t z : ℝ} (hρ : ρ < 0) (ht : 1 < t)
    (hz : z ∈ Ioo (-1 : ℝ) 1) : DifferentiableAt ℝ (fun τ ↦ auxK ρ τ z) t := by
  have htz : 0 < t + z := by linarith [hz.1]
  set α := 3 / (2 - ρ)
  have hA_diff := (hasDerivAt_ratio_rpow (c := 1) (α := α) (by linarith) htz).differentiableAt
  have hB_diff : DifferentiableAt ℝ (fun τ ↦ ((τ - 1) / (τ + z)) ^ α) t := by
    simpa [sub_eq_add_neg] using
      (hasDerivAt_ratio_rpow (c := -1) (α := α) (by linarith) htz).differentiableAt
  obtain ⟨hB_base0, hB_base1, hA_base1⟩ := ratio_lt_one_lt ht hz
  have hexp : 0 < α := div_pos (by norm_num) (by linarith)
  have hB0 : 0 < ((t - 1) / (t + z)) ^ α := Real.rpow_pos_of_pos hB_base0 _
  have hA0 : 0 < ((t + 1) / (t + z)) ^ α := zero_lt_one.trans (Real.one_lt_rpow hA_base1 hexp)
  have hAB_ne : (((t + 1) / (t + z)) ^ α) ^ ρ - (((t - 1) / (t + z)) ^ α) ^ ρ ≠ 0 := fun h ↦ by
    have hB1 := Real.rpow_lt_one hB_base0.le hB_base1 hexp
    have hA1 := Real.one_lt_rpow hA_base1 hexp
    linarith [Real.rpow_left_injOn hρ.ne hA0.le hB0.le (sub_eq_zero.mp h)]
  have hAp_diff := hA_diff.rpow_const (p := ρ) (Or.inl hA0.ne')
  have hBp_diff := hB_diff.rpow_const (p := ρ) (Or.inl hB0.ne')
  exact ((hA_diff.mul ((differentiableAt_const 1).sub hBp_diff)).sub
    (hB_diff.mul ((differentiableAt_const 1).sub hAp_diff))).div (hAp_diff.sub hBp_diff) hAB_ne

private lemma hasDerivAt_auxJTilde {p q t z : ℝ} (hp : p < 0) (hq : 0 < q) (ht : 1 < t)
    (hz : z ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun τ ↦ auxJTilde p q τ z)
      ((z + t) / q * (2 * q * (auxK (p / q) t z ^ (1 / q) - 1) +
        (z + t) * auxK (p / q) t z ^ (1 / q - 1) *
          deriv (fun τ ↦ auxK (p / q) τ z) t)) t := by
  have hρ : p / q < 0 := div_neg_of_neg_of_pos hp hq
  have hK_pos : 0 < auxK (p / q) t z := zero_lt_one.trans (one_lt_auxK hρ ht hz)
  have hK_diff : DifferentiableAt ℝ (fun τ ↦ auxK (p / q) τ z) t :=
    differentiableAt_auxK hρ ht hz
  have hd_sq : HasDerivAt (fun τ ↦ (z + τ) ^ 2) (2 * (z + t)) t := by
    convert ((hasDerivAt_id' t).const_add z).pow 2 using 1; ring
  have hd_pow : HasDerivAt (fun τ ↦ auxK (p / q) τ z ^ (1 / q) - 1)
      (1 / q * auxK (p / q) t z ^ (1 / q - 1) * deriv (fun τ ↦ auxK (p / q) τ z) t) t := by
    convert (hK_diff.hasDerivAt.rpow_const (Or.inl hK_pos.ne')).sub_const 1 using 1; ring
  unfold auxJTilde
  exact (hd_sq.fun_mul hd_pow).congr_deriv (by field_simp [hq.ne'])

private lemma deriv_auxJTilde_pos_iff {p q t z : ℝ} (hp : p < 0) (hq : 0 < q) (ht : 1 < t)
    (hz : z ∈ Ioo (-1 : ℝ) 1) :
    0 < deriv (fun τ ↦ auxJTilde p q τ z) t ↔
      0 < 2 * q * (auxK (p / q) t z ^ (1 / q) - 1) +
        (z + t) * auxK (p / q) t z ^ (1 / q - 1) * deriv (fun τ ↦ auxK (p / q) τ z) t := by
  rw [(hasDerivAt_auxJTilde hp hq ht hz).deriv]
  exact mul_pos_iff_of_pos_left (div_pos (by linarith [hz.1]) hq)

private lemma one_lt_hatT {p q r : ℝ} (hp : p < 0) (hq : 0 < q) (hr : 1 < r) :
    1 < hatT p q r := by
  have hs : 1 < r ^ ((4 * q - 2 * p) / 3) := Real.one_lt_rpow hr (by linarith)
  rw [hatT, one_lt_div (sub_pos.mpr hs)]; linarith

private lemma hasDerivAt_hatT {p q r : ℝ} (hp : p < 0) (hq : 0 < q) (hr : 1 < r) :
    HasDerivAt (hatT p q)
      (-2 * ((4 * q - 2 * p) / 3) * r ^ ((4 * q - 2 * p) / 3 - 1) /
        (r ^ ((4 * q - 2 * p) / 3) - 1) ^ 2) r := by
  set β : ℝ := (4 * q - 2 * p) / 3
  have hβ : 0 < β := by dsimp [β]; linarith
  have hs_ne : r ^ β - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_rpow hr hβ).ne'
  have hd_pow : HasDerivAt (fun τ ↦ τ ^ β) (β * r ^ (β - 1)) r := by
    simpa using (hasDerivAt_id' r).rpow_const (Or.inl (zero_lt_one.trans hr).ne')
  change HasDerivAt (fun τ ↦ (τ ^ β + 1) / (τ ^ β - 1)) _ r
  exact ((hd_pow.add_const 1).div (hd_pow.sub_const 1) hs_ne).congr_deriv (by ring)

private lemma deriv_hatT_neg {p q r : ℝ} (hp : p < 0) (hq : 0 < q) (hr : 1 < r) :
    deriv (hatT p q) r < 0 := by
  set β : ℝ := (4 * q - 2 * p) / 3
  have hβ : 0 < β := by dsimp [β]; linarith
  have hs : 1 < r ^ β := Real.one_lt_rpow hr hβ
  rw [(hasDerivAt_hatT hp hq hr).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hβ)
      (Real.rpow_pos_of_pos (zero_lt_one.trans hr) _))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hs.ne'))

private lemma hatJPQ_eq_mul_auxJTilde {p q r z : ℝ} (hp : p < 0) (hq : 0 < q) (hr : 1 < r)
    (hz : z ∈ Ioo (-1 : ℝ) 1) :
    hatJPQ p q r z = ((4 * q - 2 * p) / 3) ^ 2 * auxJTilde p q (hatT p q r) z := by
  set β : ℝ := (4 * q - 2 * p) / 3; set t : ℝ := hatT p q r
  set s : ℝ := r ^ β; set x : ℝ := (s - 1) / 2 * z + (s + 1) / 2
  have hβ : 0 < β := by dsimp [β]; linarith
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hs_gt1 : 1 < s := Real.one_lt_rpow hr hβ
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt1
  have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_gt1.ne'
  have hx_pos : 0 < x := by
    rw [show x = (1 - z) / 2 * 1 + (1 + z) / 2 * s by dsimp [x]; ring]
    nlinarith [hz.1, hz.2, hs_gt1]
  have ht_gt1 : 1 < t := one_lt_hatT hp hq hr
  have ht_eq : t = (s + 1) / (s - 1) := rfl
  have hzt_eq : z + t = 2 / (s - 1) * x := by rw [ht_eq]; dsimp [x]; field_simp [hs1_ne]
  have htp_div : (t + 1) / (t + z) = s / x := by
    rw [ht_eq]; dsimp [x]; field_simp [hs1_ne, hx_pos.ne']; ring
  have htm_div : (t - 1) / (t + z) = x⁻¹ := by
    rw [ht_eq]; dsimp [x]; field_simp [hs1_ne, hx_pos.ne']; ring
  have hqβ : 3 / (2 - p / q) = 2 * q / β := by
    rw [div_eq_div_iff (by linarith [div_neg_of_neg_of_pos hp hq]) hβ.ne']
    dsimp [β]; field_simp [hq.ne']; ring
  have hXq_pos : 0 < x ^ (2 * q / β) := Real.rpow_pos_of_pos hx_pos _
  have hXp_pos : 0 < x ^ (2 * p / β) := Real.rpow_pos_of_pos hx_pos _
  have hA : ((t + 1) / (t + z)) ^ (3 / (2 - p / q)) = r ^ (2 * q) / x ^ (2 * q / β) := by
    rw [htp_div, Real.div_rpow hs_pos.le hx_pos.le, hqβ, show s = r ^ β from rfl,
      ← Real.rpow_mul hrpos.le, mul_div_cancel₀ _ hβ.ne']
  have hB : ((t - 1) / (t + z)) ^ (3 / (2 - p / q)) = (x ^ (2 * q / β))⁻¹ := by
    rw [htm_div, Real.inv_rpow hx_pos.le, hqβ]
  have hAp : (r ^ (2 * q) / x ^ (2 * q / β)) ^ (p / q) = r ^ (2 * p) / x ^ (2 * p / β) := by
    rw [Real.div_rpow (Real.rpow_pos_of_pos hrpos _).le hXq_pos.le,
      ← Real.rpow_mul hrpos.le, ← Real.rpow_mul hx_pos.le,
      show 2 * q * (p / q) = 2 * p by field_simp [hq.ne'],
      show 2 * q / β * (p / q) = 2 * p / β by field_simp [hq.ne', hβ.ne']]
  have hBp : ((x ^ (2 * q / β))⁻¹) ^ (p / q) = (x ^ (2 * p / β))⁻¹ := by
    rw [Real.inv_rpow hXq_pos.le, ← Real.rpow_mul hx_pos.le,
      show 2 * q / β * (p / q) = 2 * p / β by field_simp [hq.ne', hβ.ne']]
  have hden_ne : 1 - r ^ (2 * p) ≠ 0 :=
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hr (by linarith))).ne'
  have hrp_sub_ne : r ^ (2 * p) - 1 ≠ 0 := fun h ↦ hden_ne (by linarith)
  set U : ℝ := (r ^ (2 * q) - r ^ (2 * p)) / (1 - r ^ (2 * p)) +
    (1 - r ^ (2 * q)) / (1 - r ^ (2 * p)) * x ^ (2 * p / β)
  have hkval : auxK (p / q) t z = U / x ^ (2 * q / β) := by
    dsimp only [auxK, U]; rw [hA, hB, hAp, hBp]
    field_simp [hXp_pos.ne', hXq_pos.ne', hden_ne, hrp_sub_ne]; ring
  have hU_pos : 0 < U := by
    have hk1 := zero_lt_one.trans (one_lt_auxK (div_neg_of_neg_of_pos hp hq) ht_gt1 hz)
    rwa [hkval, div_pos_iff_of_pos_right hXq_pos] at hk1
  have hX2_eq : x ^ 2 / x ^ (2 / β) = x ^ (2 * (β - 1) / β) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_sub hx_pos]
    congr 1; push_cast; field_simp [hβ.ne']
  have hX2b_pos : 0 < x ^ (2 / β) := Real.rpow_pos_of_pos hx_pos _
  rw [hatJPQ_def]; dsimp only [auxJTilde]
  change 4 * β ^ 2 / (s - 1) ^ 2 * (x ^ (2 * (β - 1) / β) * U ^ (1 / q) - x ^ 2) =
    β ^ 2 * ((z + t) ^ 2 * (auxK (p / q) t z ^ (1 / q) - 1))
  rw [hkval, Real.div_rpow hU_pos.le hXq_pos.le, ← Real.rpow_mul hx_pos.le,
    show 2 * q / β * (1 / q) = 2 / β by field_simp [hq.ne', hβ.ne'], hzt_eq, mul_pow,
    show U ^ (1 / q) / x ^ (2 / β) - 1 = (U ^ (1 / q) - x ^ (2 / β)) / x ^ (2 / β) by
      field_simp [hX2b_pos.ne']]
  calc 4 * β ^ 2 / (s - 1) ^ 2 * (x ^ (2 * (β - 1) / β) * U ^ (1 / q) - x ^ 2)
      = 4 * β ^ 2 / (s - 1) ^ 2 * ((x ^ 2 / x ^ (2 / β)) * U ^ (1 / q) - x ^ 2) := by rw [hX2_eq]
    _ = 4 * β ^ 2 / (s - 1) ^ 2 * (x ^ 2 / x ^ (2 / β)) * (U ^ (1 / q) - x ^ (2 / β)) := by
          field_simp [hX2b_pos.ne']
    _ = β ^ 2 * ((2 / (s - 1)) ^ 2 * x ^ 2 * ((U ^ (1 / q) - x ^ (2 / β)) / x ^ (2 / β))) := by
          field_simp [hs1_ne, hX2b_pos.ne']; ring

private lemma hasDerivAt_hatJPQ_of_pos {p q r z : ℝ} (hp : p < 0) (hq : 0 < q) (hr : 1 < r)
    (hz : z ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun τ ↦ hatJPQ p q τ z)
      (((4 * q - 2 * p) / 3) ^ 2 *
        (deriv (fun τ ↦ auxJTilde p q τ z) (hatT p q r) * deriv (hatT p q) r)) r := by
  have hdJ := hasDerivAt_auxJTilde hp hq (one_lt_hatT hp hq hr) hz
  have hdt := hasDerivAt_hatT hp hq hr
  rw [← hdJ.deriv] at hdJ; rw [← hdt.deriv] at hdt
  refine ((hdJ.comp r hdt).const_mul (((4 * q - 2 * p) / 3) ^ 2)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with τ hτ
  exact hatJPQ_eq_mul_auxJTilde hp hq hτ hz

/-- Radial differentiability of $\hat{J}_{p,q}(\cdot, z)$ at $r > 1$ for $p < 0 < q$ and
$z \in (-1, 1)$. -/
theorem differentiableAt_hatJPQ {p q r z : ℝ} (hp : p < 0) (hq : 0 < q) (hr : 1 < r)
    (hz : z ∈ Ioo (-1 : ℝ) 1) : DifferentiableAt ℝ (fun τ ↦ hatJPQ p q τ z) r :=
  (hasDerivAt_hatJPQ_of_pos hp hq hr hz).differentiableAt

/-- Radial differentiability of $\hat{J}_{p,q}(\cdot, z)$ on $(1, \infty)$ for $p < 0 < q$ and
$z \in (-1, 1)$. -/
theorem differentiableOn_hatJPQ {p q z : ℝ} (hp : p < 0) (hq : 0 < q)
    (hz : z ∈ Ioo (-1 : ℝ) 1) : DifferentiableOn ℝ (fun τ ↦ hatJPQ p q τ z) (Ioi 1) :=
  fun _ hr ↦ (differentiableAt_hatJPQ hp hq hr hz).differentiableWithinAt

/-- Radial differentiability of $\hat{J}_p(\cdot, z)$ at $r > 1$ for $p \le -1$ and
$z \in (-1, 1)$. -/
theorem differentiableAt_hatJP {p r z : ℝ} (hp : p ≤ -1) (hr : 1 < r)
    (hz : z ∈ Ioo (-1 : ℝ) 1) : DifferentiableAt ℝ (fun τ ↦ hatJP p τ z) r :=
  (differentiableAt_hatJPQ (by linarith) one_pos hr hz).congr_of_eventuallyEq
    ((lt_mem_nhds hr).mono fun _ hτ ↦ (hatJPQ_one hp hτ hz).symm)

/-- Radial differentiability of $\hat{J}_p(\cdot, z)$ on $(1, \infty)$ for $p \le -1$ and
$z \in (-1, 1)$. -/
theorem differentiableOn_hatJP {p z : ℝ} (hp : p ≤ -1) (hz : z ∈ Ioo (-1 : ℝ) 1) :
    DifferentiableOn ℝ (fun τ ↦ hatJP p τ z) (Ioi 1) :=
  fun _ hr ↦ (differentiableAt_hatJP hp hr hz).differentiableWithinAt

/-! ### Section 3: Andrews's Kernel Monotonicity at `q = 1` via Euler ODE & Maximum Principle -/

private lemma deriv2_nonpos_of_isLocalMax {w w' w'' : ℝ → ℝ} {z₀ : ℝ}
    (hmax : IsLocalMax w z₀) (hd1 : ∀ᶠ z in 𝓝 z₀, HasDerivAt w (w' z) z)
    (hd2 : HasDerivAt w' (w'' z₀) z₀) : w'' z₀ ≤ 0 := by
  have hw'0 : w' z₀ = 0 := hmax.hasDerivAt_eq_zero hd1.self_of_nhds
  by_contra hpos; replace hpos : 0 < w'' z₀ := not_le.mp hpos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hmax.and hd1)
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd2.tendsto_slope_zero_right
    (w'' z₀ / 2) (half_pos hpos)
  set ε := min (δ / 2) (η / 2); have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos hη_pos)
  have hsub_δ : ∀ z ∈ Icc z₀ (z₀ + ε), dist z z₀ < δ := fun z hz ↦ by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hz.1])]
    linarith [hz.2, min_le_left (δ / 2) (η / 2)]
  have hw'_all : ∀ z ∈ Ioo z₀ (z₀ + ε), 0 < w' z := fun z hz ↦ by
    set h := z - z₀; have hh_pos : 0 < h := sub_pos.mpr hz.1
    have h1 := hη hh_pos (by
      rw [Real.dist_0_eq_abs, abs_of_pos hh_pos]
      exact (show h < ε by linarith [hz.2]).trans
        ((min_le_right _ _).trans_lt (half_lt_self hη_pos)))
    rw [Real.dist_eq, hw'0, sub_zero, smul_eq_mul, inv_mul_eq_div] at h1
    have h4 := mul_lt_mul_of_pos_right
      (show w'' z₀ / 2 < w' (z₀ + h) / h by linarith [(abs_lt.mp h1).1]) hh_pos
    rw [div_mul_cancel₀ _ hh_pos.ne', add_sub_cancel] at h4
    exact (mul_pos (half_pos hpos) hh_pos).trans h4
  obtain ⟨ξ, hξ, h_mvt⟩ := exists_hasDerivAt_eq_slope w w' (by linarith)
    (fun z hz ↦ (hδ (hsub_δ z hz)).2.continuousAt.continuousWithinAt)
    (fun z hz ↦ (hδ (hsub_δ z (Ioo_subset_Icc_self hz))).2)
  have hw_gt := mul_pos (h_mvt ▸ hw'_all ξ hξ) (show 0 < z₀ + ε - z₀ by linarith)
  rw [div_mul_cancel₀ _ (by linarith)] at hw_gt
  linarith [(hδ (hsub_δ (z₀ + ε) ⟨by linarith, le_rfl⟩)).1]

private lemma ode_neg_of_boundary_zero {c t : ℝ} (hc : 0 ≤ c) {w w' w'' R : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc (-1 : ℝ) 1)) (hw_m1 : w (-1) = 0) (hw_p1 : w 1 = 0)
    (hd1 : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt w (w' z) z)
    (hd2 : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt w' (w'' z) z)
    (hode : ∀ z ∈ Ioo (-1 : ℝ) 1, w'' z + 1 / (t + z) * w' z = c / (t + z) ^ 2 * w z + R z)
    (hR_pos : ∀ z ∈ Ioo (-1 : ℝ) 1, 0 < R z) : ∀ z ∈ Ioo (-1 : ℝ) 1, w z < 0 := by
  intro z hz
  obtain ⟨z₀, hz₀, hmax_on⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hw_cont
  by_cases hz₀_bd : z₀ = -1 ∨ z₀ = 1
  · have hw_z₀ : w z₀ = 0 := by rcases hz₀_bd with rfl | rfl <;> simp [hw_m1, hw_p1]
    have hw_le : ∀ x ∈ Icc (-1 : ℝ) 1, w x ≤ 0 := fun x hx ↦ hw_z₀ ▸ hmax_on hx
    by_contra hnot_neg
    have hw_eq0 : w z = 0 := le_antisymm (hw_le z (Ioo_subset_Icc_self hz)) (not_lt.mp hnot_neg)
    have hloc : IsLocalMax w z :=
      Filter.eventually_of_mem (Icc_mem_nhds hz.1 hz.2) fun x hx ↦ hw_eq0.symm ▸ hw_le x hx
    have hw''z : w'' z ≤ 0 := deriv2_nonpos_of_isLocalMax hloc
      (Filter.eventually_of_mem (Ioo_mem_nhds hz.1 hz.2) hd1) (hd2 z hz)
    have eq_ode := hode z hz
    rw [hw_eq0, hloc.hasDerivAt_eq_zero (hd1 z hz), mul_zero, mul_zero, add_zero, zero_add]
      at eq_ode
    linarith [hR_pos z hz]
  · obtain ⟨hne1, hne2⟩ := not_or.mp hz₀_bd
    have hz₀_int : z₀ ∈ Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hz₀.1 (Ne.symm hne1), lt_of_le_of_ne hz₀.2 hne2⟩
    have hw_z₀_nn : 0 ≤ w z₀ := by
      simpa [hw_m1] using hmax_on (left_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
    have hloc : IsLocalMax w z₀ := hmax_on.isLocalMax (Icc_mem_nhds hz₀_int.1 hz₀_int.2)
    have hw''0 : w'' z₀ ≤ 0 := deriv2_nonpos_of_isLocalMax hloc
      (Filter.eventually_of_mem (Ioo_mem_nhds hz₀_int.1 hz₀_int.2) hd1) (hd2 z₀ hz₀_int)
    have eq_ode := hode z₀ hz₀_int
    rw [hloc.hasDerivAt_eq_zero (hd1 z₀ hz₀_int), mul_zero, add_zero] at eq_ode
    linarith [add_pos_of_nonneg_of_pos
      (mul_nonneg (div_nonneg hc (sq_nonneg (t + z₀))) hw_z₀_nn) (hR_pos z₀ hz₀_int)]

private lemma ode_pos_of_boundary_zero {c t : ℝ} (hc : 0 ≤ c) {w w' w'' R : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc (-1 : ℝ) 1)) (hw_m1 : w (-1) = 0) (hw_p1 : w 1 = 0)
    (hd1 : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt w (w' z) z)
    (hd2 : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt w' (w'' z) z)
    (hode : ∀ z ∈ Ioo (-1 : ℝ) 1, w'' z + 1 / (t + z) * w' z = c / (t + z) ^ 2 * w z + R z)
    (hR_neg : ∀ z ∈ Ioo (-1 : ℝ) 1, R z < 0) : ∀ z ∈ Ioo (-1 : ℝ) 1, 0 < w z := fun z hz ↦ by
  have hneg := ode_neg_of_boundary_zero (w := fun x ↦ -w x) (w' := fun x ↦ -w' x)
    (w'' := fun x ↦ -w'' x) (R := fun x ↦ -R x) hc hw_cont.neg (by simp [hw_m1])
    (by simp [hw_p1]) (fun x hx ↦ (hd1 x hx).neg) (fun x hx ↦ (hd2 x hx).neg)
    (fun x hx ↦ by linear_combination -hode x hx) (fun x hx ↦ neg_pos.mpr (hR_neg x hx)) z hz
  linarith

private noncomputable def coeffC0 (γ t : ℝ) : ℝ :=
  ((t - 1) ^ 2 * (t + 1) ^ γ - (t + 1) ^ 2 * (t - 1) ^ γ) /
    ((t - 1) ^ (1 - γ) * (t + 1) ^ γ - (t + 1) ^ (1 - γ) * (t - 1) ^ γ)

private noncomputable def coeffC1 (γ t : ℝ) : ℝ :=
  ((t - 1) ^ (1 - γ) * (t + 1) ^ 2 - (t + 1) ^ (1 - γ) * (t - 1) ^ 2) /
    ((t - 1) ^ (1 - γ) * (t + 1) ^ γ - (t + 1) ^ (1 - γ) * (t - 1) ^ γ)

private lemma coeff_denom_ne_zero {p t : ℝ} (hp : p < 0) (ht : 1 < t) :
    let γ := (1 + p) / (2 - p)
    (t - 1) ^ (1 - γ) * (t + 1) ^ γ - (t + 1) ^ (1 - γ) * (t - 1) ^ γ ≠ 0 := by
  intro γ h
  have htm : 0 < t - 1 := by linarith
  have htp : 0 < t + 1 := by linarith
  have h2p : 2 - p ≠ 0 := by linarith
  have h2γ : 1 - 2 * γ ≠ 0 := by
    rw [show 1 - 2 * γ = -3 * p / (2 - p) by dsimp [γ]; field_simp [h2p]; ring]
    exact div_ne_zero (mul_ne_zero (by norm_num) hp.ne) h2p
  have hratio : ((t - 1) / (t + 1)) ^ (1 - 2 * γ) = 1 := by
    rw [Real.div_rpow htm.le htp.le, show 1 - 2 * γ = (1 - γ) - γ by ring,
      Real.rpow_sub htm, Real.rpow_sub htp]
    have hm_pos : (t - 1) ^ γ ≠ 0 := (Real.rpow_pos_of_pos htm _).ne'
    have hp_pos : (t + 1) ^ γ ≠ 0 := (Real.rpow_pos_of_pos htp _).ne'
    rw [div_eq_one_iff_eq (div_ne_zero (Real.rpow_pos_of_pos htp _).ne' hp_pos)]
    field_simp [hm_pos, hp_pos]; linarith [sub_eq_zero.mp h]
  linarith [(div_eq_one_iff_eq htp.ne').mp
    (Real.rpow_left_injOn h2γ (div_pos htm htp).le zero_le_one (by simpa using hratio))]

private lemma auxJTilde_one_eq_euler_basis {p t z : ℝ} (hp : p < 0) (ht : 1 < t)
    (hz : z ∈ Icc (-1 : ℝ) 1) :
    let γ := (1 + p) / (2 - p)
    auxJTilde p 1 t z =
      coeffC0 γ t * (t + z) ^ (1 - γ) + coeffC1 γ t * (t + z) ^ γ - (t + z) ^ 2 := by
  dsimp only [auxJTilde, auxK]; set γ := (1 + p) / (2 - p)
  rw [div_one, div_one, Real.rpow_one]
  have h2p : 2 - p ≠ 0 := by linarith
  have htz : 0 < t + z := add_pos_of_mem_Icc ht hz
  have htm : 0 < t - 1 := by linarith
  have htp : 0 < t + 1 := by linarith
  set α := 3 / (2 - p)
  have hα_val : α = 1 + γ ∧ α * p = 2 * γ - 1 := ⟨by
    change 3 / (2 - p) = 1 + (1 + p) / (2 - p); field_simp [h2p]; ring, by
    change 3 / (2 - p) * p = 2 * ((1 + p) / (2 - p)) - 1; field_simp [h2p]; ring⟩
  set Xz := (t + z) ^ (1 - γ); set Yz := (t + z) ^ γ
  set Xp := (t + 1) ^ (1 - γ); set Yp := (t + 1) ^ γ
  set Xm := (t - 1) ^ (1 - γ); set Ym := (t - 1) ^ γ
  have hXz0 : Xz ≠ 0 := (Real.rpow_pos_of_pos htz _).ne'
  have hYz0 : Yz ≠ 0 := (Real.rpow_pos_of_pos htz _).ne'
  have hXp0 : Xp ≠ 0 := (Real.rpow_pos_of_pos htp _).ne'
  have hYp0 : Yp ≠ 0 := (Real.rpow_pos_of_pos htp _).ne'
  have hXm0 : Xm ≠ 0 := (Real.rpow_pos_of_pos htm _).ne'
  have hYm0 : Ym ≠ 0 := (Real.rpow_pos_of_pos htm _).ne'
  have h_split : ∀ u : ℝ, 0 < u → u = u ^ (1 - γ) * u ^ γ := fun u hu ↦ by
    rw [← Real.rpow_add hu, sub_add_cancel, Real.rpow_one]
  have htz_eq : t + z = Xz * Yz := h_split (t + z) htz
  have htp_eq : t + 1 = Xp * Yp := h_split (t + 1) htp
  have htm_eq : t - 1 = Xm * Ym := h_split (t - 1) htm
  have h_r1 : ∀ u : ℝ, 0 < u →
      (u / (t + z)) ^ α = u ^ (1 - γ) * (u ^ γ) ^ 2 / (Xz * Yz ^ 2) := fun u hu ↦ by
    rw [Real.div_rpow hu.le htz.le, hα_val.1, Real.rpow_add hu, Real.rpow_add htz,
      Real.rpow_one, Real.rpow_one]
    change u * u ^ γ / ((t + z) * Yz) = _
    have hu_eq : u * u ^ γ = u ^ (1 - γ) * (u ^ γ) ^ 2 := by
      linear_combination (u ^ γ) * h_split u hu
    rw [htz_eq, hu_eq]; ring
  have h_r2 : ∀ u : ℝ, 0 < u →
      ((u / (t + z)) ^ α) ^ p = u ^ γ * Xz / (u ^ (1 - γ) * Yz) := fun u hu ↦ by
    have hu1 := (Real.rpow_pos_of_pos hu (1 - γ)).ne'
    have hu2 := (Real.rpow_pos_of_pos hu γ).ne'
    rw [← Real.rpow_mul (div_nonneg hu.le htz.le), hα_val.2, Real.div_rpow hu.le htz.le,
      show 2 * γ - 1 = γ - (1 - γ) by ring, Real.rpow_sub hu, Real.rpow_sub htz]
    change u ^ γ / u ^ (1 - γ) / (Yz / Xz) = _; field_simp [hu1, hu2, hXz0, hYz0]
  have hsub_k : Yp * Xz / (Xp * Yz) - Ym * Xz / (Xm * Yz) =
      (Xm * Yp - Xp * Ym) * Xz / (Xp * Xm * Yz) := by field_simp [hXp0, hXm0, hYz0]
  have hc0_eq : coeffC0 γ t = (Xm ^ 2 * Ym ^ 2 * Yp - Xp ^ 2 * Yp ^ 2 * Ym) /
      (Xm * Yp - Xp * Ym) := by
    dsimp [coeffC0]; change ((t - 1) ^ 2 * Yp - (t + 1) ^ 2 * Ym) / (Xm * Yp - Xp * Ym) = _
    rw [htm_eq, htp_eq]; ring
  have hc1_eq : coeffC1 γ t = (Xm * Xp ^ 2 * Yp ^ 2 - Xp * Xm ^ 2 * Ym ^ 2) /
      (Xm * Yp - Xp * Ym) := by
    dsimp [coeffC1]; change (Xm * (t + 1) ^ 2 - Xp * (t - 1) ^ 2) / (Xm * Yp - Xp * Ym) = _
    rw [htm_eq, htp_eq]; ring
  change (z + t) ^ 2 * (((((t + 1) / (t + z)) ^ α) * (1 - (((t - 1) / (t + z)) ^ α) ^ p) -
      (((t - 1) / (t + z)) ^ α) * (1 - (((t + 1) / (t + z)) ^ α) ^ p)) /
      ((((t + 1) / (t + z)) ^ α) ^ p - (((t - 1) / (t + z)) ^ α) ^ p) - 1) =
    coeffC0 γ t * Xz + coeffC1 γ t * Yz - (t + z) ^ 2
  rw [h_r2 (t + 1) htp, h_r2 (t - 1) htm, h_r1 (t + 1) htp, h_r1 (t - 1) htm]
  change (z + t) ^ 2 * (((Xp * Yp ^ 2 / (Xz * Yz ^ 2)) * (1 - Ym * Xz / (Xm * Yz)) -
      (Xm * Ym ^ 2 / (Xz * Yz ^ 2)) * (1 - Yp * Xz / (Xp * Yz))) /
      (Yp * Xz / (Xp * Yz) - Ym * Xz / (Xm * Yz)) - 1) = _
  rw [hsub_k, hc0_eq, hc1_eq,
    show (z + t) ^ 2 = Xz ^ 2 * Yz ^ 2 by rw [add_comm z t, htz_eq]; ring,
    show (t + z) ^ 2 = Xz ^ 2 * Yz ^ 2 by rw [htz_eq]; ring]
  field_simp [hXz0, hYz0, hXp0, hYp0, hXm0, hYm0, coeff_denom_ne_zero hp ht]; ring

private lemma auxK_bd_eq_one {ρ t : ℝ} (hρ : ρ < 0) (ht : 1 < t) :
    auxK ρ t (-1) = 1 ∧ auxK ρ t 1 = 1 := by
  have htm : 0 < t - 1 := by linarith
  have htp : 0 < t + 1 := by linarith
  have hexp : 0 < 3 / (2 - ρ) := div_pos (by norm_num) (by linarith)
  have hratio : 1 < (t + 1) / (t - 1) := (one_lt_div htm).mpr (by linarith)
  have hratio' : (t - 1) / (t + 1) < 1 := (div_lt_one htp).mpr (by linarith)
  refine ⟨?_, ?_⟩
  · dsimp only [auxK]
    rw [show t + (-1 : ℝ) = t - 1 by ring, div_self htm.ne', Real.one_rpow, Real.one_rpow]
    have hA1 := Real.one_lt_rpow hratio hexp
    have hAp_ne : (((t + 1) / (t - 1)) ^ (3 / (2 - ρ))) ^ ρ - 1 ≠ 0 := fun h0 ↦ by
      linarith [Real.rpow_left_injOn hρ.ne (zero_lt_one.trans hA1).le zero_le_one
        (by simpa using sub_eq_zero.mp h0)]
    rw [div_eq_one_iff_eq hAp_ne]; ring
  · dsimp only [auxK]
    rw [div_self htp.ne', Real.one_rpow, Real.one_rpow]
    have hB0 := Real.rpow_pos_of_pos (div_pos htm htp) (3 / (2 - ρ))
    have hBp_ne : 1 - (((t - 1) / (t + 1)) ^ (3 / (2 - ρ))) ^ ρ ≠ 0 := fun h0 ↦ by
      have hB1 := Real.rpow_lt_one (div_nonneg htm.le htp.le) hratio' hexp
      linarith [Real.rpow_left_injOn hρ.ne hB0.le zero_le_one
        (show _ = (1 : ℝ) ^ ρ by rw [Real.one_rpow]; linarith)]
    rw [div_eq_one_iff_eq hBp_ne]; ring

private lemma hasDerivAt_auxJTilde_one_bd_zero {p t : ℝ} (hp : p < 0) (ht : 1 < t) :
    HasDerivAt (fun τ ↦ auxJTilde p 1 τ (-1)) 0 t ∧
      HasDerivAt (fun τ ↦ auxJTilde p 1 τ 1) 0 t := by
  have hbd : ∀ τ > 1, auxJTilde p 1 τ (-1) = 0 ∧ auxJTilde p 1 τ 1 = 0 := fun τ hτ ↦ by
    obtain ⟨h1, h2⟩ := auxK_bd_eq_one (ρ := p) hp hτ
    exact ⟨by dsimp [auxJTilde]; rw [div_one, h1, Real.one_rpow, sub_self, mul_zero],
      by dsimp [auxJTilde]; rw [div_one, h2, Real.one_rpow, sub_self, mul_zero]⟩
  exact ⟨(hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      ((lt_mem_nhds ht).mono fun _ hτ ↦ (hbd _ hτ).1),
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      ((lt_mem_nhds ht).mono fun _ hτ ↦ (hbd _ hτ).2)⟩

private lemma differentiableAt_coeffC0_C1 {p t : ℝ} (hp : p < 0) (ht : 1 < t) :
    let γ := (1 + p) / (2 - p)
    DifferentiableAt ℝ (coeffC0 γ) t ∧ DifferentiableAt ℝ (coeffC1 γ) t := by
  dsimp only; set γ := (1 + p) / (2 - p)
  have dm : DifferentiableAt ℝ (fun τ : ℝ ↦ τ - 1) t := differentiableAt_id.sub_const 1
  have dp : DifferentiableAt ℝ (fun τ : ℝ ↦ τ + 1) t := differentiableAt_id.add_const 1
  have dm1 := dm.rpow_const (p := 1 - γ) (Or.inl (by linarith))
  have dp1 := dp.rpow_const (p := 1 - γ) (Or.inl (by linarith))
  have dmg := dm.rpow_const (p := γ) (Or.inl (by linarith))
  have dpg := dp.rpow_const (p := γ) (Or.inl (by linarith))
  have hden := coeff_denom_ne_zero hp ht; have dden := (dm1.mul dpg).sub (dp1.mul dmg)
  exact ⟨(((dm.pow 2).mul dpg).sub ((dp.pow 2).mul dmg)).div dden hden,
    ((dm1.mul (dp.pow 2)).sub (dp1.mul (dm.pow 2))).div dden hden⟩

private lemma hasDerivAt_const_add_rpow {t z : ℝ} (β β' : ℝ) (htz : 0 < t + z)
    (hβ : β - 1 = β') : HasDerivAt (fun x : ℝ ↦ (t + x) ^ β) (β * (t + z) ^ β') z := by
  subst hβ
  convert ((hasDerivAt_id' z).const_add t).rpow_const (p := β) (Or.inl htz.ne') using 1; ring

private lemma rpow_sub_nat {a : ℝ} (β μ : ℝ) (ha : 0 < a) (n : ℕ) (h : μ = β - n) :
    a ^ μ = a ^ β / a ^ n := by rw [h, Real.rpow_sub ha, Real.rpow_natCast]

private lemma w_ode_from_v_ode {γ t : ℝ} {u v v' v'' : ℝ → ℝ}
    (hv_d1 : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt v (v' z) z)
    (hv_d2 : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt v' (v'' z) z)
    (hv_ode : ∀ z ∈ Ioo (-1 : ℝ) 1,
      v'' z + γ * (1 - γ) / (t + z) ^ 2 * v z = 2 * γ * (1 - γ) / (t + z) ^ 3 * u z) :
    let w : ℝ → ℝ := fun z ↦ v z * (t + z) ^ (-(1 / 2 : ℝ))
    let w' : ℝ → ℝ := fun z ↦ v' z * (t + z) ^ (-(1 / 2 : ℝ)) -
      (1 / 2 : ℝ) * v z * (t + z) ^ (-(3 / 2 : ℝ))
    let w'' : ℝ → ℝ := fun z ↦ v'' z * (t + z) ^ (-(1 / 2 : ℝ)) -
      v' z * (t + z) ^ (-(3 / 2 : ℝ)) + (3 / 4 : ℝ) * v z * (t + z) ^ (-(5 / 2 : ℝ))
    (∀ z ∈ Ioo (-1 : ℝ) 1, 0 < t + z → HasDerivAt w (w' z) z) ∧
    (∀ z ∈ Ioo (-1 : ℝ) 1, 0 < t + z → HasDerivAt w' (w'' z) z) ∧
    (∀ z ∈ Ioo (-1 : ℝ) 1, 0 < t + z →
      w'' z + 1 / (t + z) * w' z = (1 / 4 - γ * (1 - γ)) / (t + z) ^ 2 * w z +
        2 * γ * (1 - γ) / ((t + z) ^ 3 * Real.sqrt (t + z)) * u z) := by
  dsimp only; refine ⟨fun z hz htz ↦ ?_, fun z hz htz ↦ ?_, fun z hz htz ↦ ?_⟩
  · convert (hv_d1 z hz).mul
      (hasDerivAt_const_add_rpow (-(1 / 2 : ℝ)) (-(3 / 2 : ℝ)) htz (by norm_num)) using 1; ring
  · convert ((hv_d2 z hz).mul
      (hasDerivAt_const_add_rpow (-(1 / 2 : ℝ)) (-(3 / 2 : ℝ)) htz (by norm_num))).sub
      (((hv_d1 z hz).const_mul (1 / 2 : ℝ)).mul
        (hasDerivAt_const_add_rpow (-(3 / 2 : ℝ)) (-(5 / 2 : ℝ)) htz (by norm_num))) using 1
    ring
  · have hsqrt : (t + z) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (t + z))⁻¹ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg htz.le]
    have hv_eq : v'' z = 2 * γ * (1 - γ) / (t + z) ^ 3 * u z -
        γ * (1 - γ) / (t + z) ^ 2 * v z := by linarith [hv_ode z hz]
    rw [rpow_sub_nat (-(1 / 2 : ℝ)) (-(3 / 2 : ℝ)) htz 1 (by norm_num), pow_one,
      rpow_sub_nat (-(1 / 2 : ℝ)) (-(5 / 2 : ℝ)) htz 2 (by norm_num), hv_eq, hsqrt]
    field_simp [htz.ne', (Real.sqrt_pos.mpr htz).ne']; ring

private lemma deriv_auxJTilde_one_pos {p t z : ℝ} (hp : p < -1) (ht : 1 < t)
    (hz : z ∈ Ioo (-1 : ℝ) 1) : 0 < deriv (fun τ ↦ auxJTilde p 1 τ z) t := by
  have hp0 : p < 0 := by linarith
  set γ := (1 + p) / (2 - p)
  have hc_nonneg : 0 ≤ 1 / 4 - γ * (1 - γ) := by
    rw [show 1 / 4 - γ * (1 - γ) = (γ - 1 / 2) ^ 2 by ring]; exact sq_nonneg _
  obtain ⟨hC0_diff, hC1_diff⟩ := differentiableAt_coeffC0_C1 hp0 ht
  set c0 := coeffC0 γ t; set c1 := coeffC1 γ t
  set c0' := deriv (coeffC0 γ) t; set c1' := deriv (coeffC1 γ) t
  set u : ℝ → ℝ := fun x ↦ auxJTilde p 1 t x
  set v : ℝ → ℝ := fun x ↦ c0' * (t + x) ^ (1 - γ) + c0 * (1 - γ) * (t + x) ^ (-γ) +
    c1' * (t + x) ^ γ + c1 * γ * (t + x) ^ (γ - 1) - 2 * (t + x)
  set v' : ℝ → ℝ := fun x ↦ c0' * (1 - γ) * (t + x) ^ (-γ) -
    c0 * γ * (1 - γ) * (t + x) ^ (-γ - 1) + c1' * γ * (t + x) ^ (γ - 1) +
    c1 * γ * (γ - 1) * (t + x) ^ (γ - 2) - 2
  set v'' : ℝ → ℝ := fun x ↦ -c0' * γ * (1 - γ) * (t + x) ^ (-γ - 1) +
    c0 * γ * (1 - γ) * (γ + 1) * (t + x) ^ (-γ - 2) +
    c1' * γ * (γ - 1) * (t + x) ^ (γ - 2) + c1 * γ * (γ - 1) * (γ - 2) * (t + x) ^ (γ - 3)
  have hv_hasDeriv_t :
      ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun τ ↦ auxJTilde p 1 τ x) (v x) t := fun x hx ↦ by
    have htx : 0 < t + x := add_pos_of_mem_Icc ht hx
    have dt_id : HasDerivAt (fun τ ↦ τ + x) 1 t := (hasDerivAt_id' t).add_const x
    have dt1 : HasDerivAt (fun τ ↦ (τ + x) ^ (1 - γ)) ((1 - γ) * (t + x) ^ (-γ)) t := by
      convert dt_id.rpow_const (p := 1 - γ) (Or.inl htx.ne') using 1
      rw [show 1 - γ - 1 = -γ by ring]; ring
    have dt2 : HasDerivAt (fun τ ↦ (τ + x) ^ γ) (γ * (t + x) ^ (γ - 1)) t := by
      convert dt_id.rpow_const (p := γ) (Or.inl htx.ne') using 1; ring
    have dt3 : HasDerivAt (fun τ ↦ (τ + x) ^ 2) (2 * (t + x)) t := by
      convert dt_id.pow 2 using 1; ring
    refine HasDerivAt.congr_of_eventuallyEq ?_
      ((lt_mem_nhds ht).mono fun τ hτ ↦ auxJTilde_one_eq_euler_basis hp0 hτ hx)
    convert ((hC0_diff.hasDerivAt.mul dt1).add (hC1_diff.hasDerivAt.mul dt2)).sub dt3 using 1
    dsimp [v, c0, c1, c0', c1']; ring
  obtain ⟨hd_bd_m1, hd_bd_p1⟩ := hasDerivAt_auxJTilde_one_bd_zero hp0 ht
  have hv_bd_m1 := (hv_hasDeriv_t (-1) (left_mem_Icc.mpr (by norm_num))).unique hd_bd_m1
  have hv_bd_p1 := (hv_hasDeriv_t 1 (right_mem_Icc.mpr (by norm_num))).unique hd_bd_p1
  have hv_d1 : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt v (v' x) x := fun x hx ↦ by
    have htx : 0 < t + x := by linarith [hx.1]
    convert (((((hasDerivAt_const_add_rpow (1 - γ) (-γ) htx (by ring)).const_mul c0').add
      ((hasDerivAt_const_add_rpow (-γ) (-γ - 1) htx rfl).const_mul (c0 * (1 - γ)))).add
      ((hasDerivAt_const_add_rpow γ (γ - 1) htx rfl).const_mul c1')).add
      ((hasDerivAt_const_add_rpow (γ - 1) (γ - 2) htx (by ring)).const_mul (c1 * γ))).sub
      (((hasDerivAt_id' x).const_add t).const_mul 2) using 1
    dsimp [v']; ring
  have hv_d2 : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt v' (v'' x) x := fun x hx ↦ by
    have htx : 0 < t + x := by linarith [hx.1]
    convert (((((hasDerivAt_const_add_rpow (-γ) (-γ - 1) htx rfl).const_mul
      (c0' * (1 - γ))).sub
      ((hasDerivAt_const_add_rpow (-γ - 1) (-γ - 2) htx (by ring)).const_mul
        (c0 * γ * (1 - γ)))).add
      ((hasDerivAt_const_add_rpow (γ - 1) (γ - 2) htx (by ring)).const_mul (c1' * γ))).add
      ((hasDerivAt_const_add_rpow (γ - 2) (γ - 3) htx (by ring)).const_mul
        (c1 * γ * (γ - 1)))).sub_const 2 using 1
    dsimp [v'']; ring
  have hv_ode : ∀ x ∈ Ioo (-1 : ℝ) 1, v'' x + γ * (1 - γ) / (t + x) ^ 2 * v x =
      2 * γ * (1 - γ) / (t + x) ^ 3 * u x := fun x hx ↦ by
    have htx : 0 < t + x := by linarith [hx.1]
    dsimp [v'', v]
    rw [show u x = c0 * (t + x) ^ (1 - γ) + c1 * (t + x) ^ γ - (t + x) ^ 2 from
        auxJTilde_one_eq_euler_basis hp0 ht (Ioo_subset_Icc_self hx),
      rpow_sub_nat (1 - γ) (-γ - 1) htx 2 (by push_cast; ring),
      rpow_sub_nat (1 - γ) (-γ - 2) htx 3 (by push_cast; ring),
      rpow_sub_nat (1 - γ) (-γ) htx 1 (by push_cast; ring),
      rpow_sub_nat γ (γ - 2) htx 2 (by push_cast; ring),
      rpow_sub_nat γ (γ - 3) htx 3 (by push_cast; ring),
      rpow_sub_nat γ (γ - 1) htx 1 (by push_cast; ring), pow_one]
    field_simp [htx.ne']; ring
  obtain ⟨hw_d1, hw_d2, hw_ode⟩ := w_ode_from_v_ode hv_d1 hv_d2 hv_ode
  set w : ℝ → ℝ := fun x ↦ v x * (t + x) ^ (-(1 / 2 : ℝ))
  have hw_cont : ContinuousOn w (Icc (-1 : ℝ) 1) := by
    have hc_tx : ContinuousOn (fun x : ℝ ↦ t + x) (Icc (-1 : ℝ) 1) :=
      continuousOn_const.add continuousOn_id
    have hrp : ∀ β : ℝ, ContinuousOn (fun x : ℝ ↦ (t + x) ^ β) (Icc (-1 : ℝ) 1) :=
      fun β ↦ hc_tx.rpow_const fun _ hx ↦ Or.inl (add_pos_of_mem_Icc ht hx).ne'
    exact ((((((continuousOn_const.mul (hrp (1 - γ))).add
      (continuousOn_const.mul (hrp (-γ)))).add (continuousOn_const.mul (hrp γ))).add
      (continuousOn_const.mul (hrp (γ - 1)))).sub (continuousOn_const.mul hc_tx))).mul
      (hrp (-(1 / 2 : ℝ)))
  have hγ_neg : γ * (1 - γ) < 0 := by
    rw [show γ * (1 - γ) = (1 + p) * (1 - 2 * p) / (2 - p) ^ 2 by
      dsimp [γ]; field_simp [show 2 - p ≠ 0 by linarith]; ring]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith))
      (sq_pos_of_pos (by linarith))
  have hw_pos : 0 < w z := ode_pos_of_boundary_zero hc_nonneg hw_cont
    (by simp [w, hv_bd_m1]) (by simp [w, hv_bd_p1])
    (fun x hx ↦ hw_d1 x hx (by linarith [hx.1]))
    (fun x hx ↦ hw_d2 x hx (by linarith [hx.1]))
    (fun x hx ↦ hw_ode x hx (by linarith [hx.1]))
    (fun x hx ↦ by
      have htx : 0 < t + x := by linarith [hx.1]
      exact mul_neg_of_neg_of_pos
        (div_neg_of_neg_of_pos (by linarith) (mul_pos (pow_pos htx 3) (Real.sqrt_pos.mpr htx)))
        (auxJTilde_pos hp0 one_pos ht hx)) z hz
  have hs_pos : 0 < (t + z) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith [hz.1]) _
  rw [(hv_hasDeriv_t z (Ioo_subset_Icc_self hz)).deriv]; nlinarith

/-! ### Section 4: Sharp Kernel Derivative Negativity for `1 ≤ q ≤ -p` and Monotonicity -/

private lemma rpow_weighted_diff_pos {q x : ℝ} (hq : 1 < q) (hx : 1 < x) :
    2 * q * (x ^ (1 - 1 / q) - x) < 2 * (1 - x) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  set f : ℝ → ℝ := fun u ↦ 2 * (1 - u) - 2 * q * (u ^ (1 - 1 / q) - u)
  have hf1 : f 1 = 0 := by simp [f]
  have hf_deriv : ∀ u : ℝ, 0 < u →
      HasDerivAt f (2 * (q - 1) * (1 - u ^ (-1 / q))) u := fun u hu ↦ by
    have d1 : HasDerivAt (fun v : ℝ ↦ v ^ (1 - 1 / q)) ((1 - 1 / q) * u ^ (-1 / q)) u := by
      convert Real.hasDerivAt_rpow_const (p := 1 - 1 / q) (Or.inl hu.ne') using 1
      rw [show 1 - 1 / q - 1 = -1 / q by ring]
    have d2 := (d1.sub (hasDerivAt_id' u)).const_mul (2 * q)
    have d3 : HasDerivAt (fun v : ℝ ↦ 2 * (1 - v)) (-2) u := by
      simpa using ((hasDerivAt_const u 1).sub (hasDerivAt_id' u)).const_mul 2
    exact (d3.sub d2).congr_deriv (by field_simp [hq0.ne']; ring)
  have hmono : StrictMonoOn f (Icc 1 x) := strictMonoOn_of_deriv_pos (convex_Icc 1 x)
    (fun u hu ↦ (hf_deriv u (zero_lt_one.trans_le hu.1)).continuousAt.continuousWithinAt)
    fun u hu ↦ by
      rw [interior_Icc] at hu; rw [(hf_deriv u (zero_lt_one.trans hu.1)).deriv]
      exact mul_pos (by linarith) (sub_pos.mpr
        (Real.rpow_lt_one_of_one_lt_of_neg hu.1 (div_neg_of_neg_of_pos (by norm_num) hq0)))
  have hpos : 0 < f x := by
    simpa [hf1] using hmono (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx
  dsimp [f] at hpos; linarith

private lemma auxK_neg_one {t z : ℝ} (ht : 1 < t) (hz : z ∈ Icc (-1 : ℝ) 1) :
    auxK (-1) t z = (t ^ 2 + 2 * t * z + 1) / (z + t) ^ 2 := by
  dsimp only [auxK]
  have htz : 0 < t + z := add_pos_of_mem_Icc ht hz
  rw [show (3 : ℝ) / (2 - (-1 : ℝ)) = 1 by norm_num, Real.rpow_one, Real.rpow_one,
    Real.rpow_neg_one, Real.rpow_neg_one]
  have hA := (div_pos (by linarith : 0 < t + 1) htz).ne'
  have hB := (div_pos (by linarith : 0 < t - 1) htz).ne'
  have hsub : ((t + 1) / (t + z))⁻¹ - ((t - 1) / (t + z))⁻¹ ≠ 0 := fun h ↦ by
    rw [inv_div, inv_div] at h
    have := congrArg (· * ((t + 1) * (t - 1))) (sub_eq_zero.mp h)
    field_simp [show t + 1 ≠ 0 by linarith, show t - 1 ≠ 0 by linarith] at this; linarith
  field_simp [htz.ne', hA, hB, hsub, show z + t ≠ 0 by linarith]; ring

private lemma hasDerivAt_auxK_neg_one {t z : ℝ} (ht : 1 < t) (hz : z ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt (fun τ ↦ auxK (-1) τ z) (2 / (z + t) * (1 - auxK (-1) t z)) t := by
  have hzt : 0 < z + t := by linarith [hz.1]
  have hd_zt : HasDerivAt (fun τ ↦ (z + τ) ^ 2) (2 * (z + t)) t := by
    convert ((hasDerivAt_id' t).const_add z).pow 2 using 1; ring
  have hd_rhs : HasDerivAt (fun τ ↦ 1 + (1 - z ^ 2) * ((z + τ) ^ 2)⁻¹)
      (2 / (z + t) * (1 - auxK (-1) t z)) t := by
    convert ((hd_zt.inv (sq_pos_of_pos hzt).ne').const_mul (1 - z ^ 2)).const_add 1 using 1
    rw [auxK_neg_one ht hz]; field_simp [hzt.ne']; ring
  refine hd_rhs.congr_of_eventuallyEq ((lt_mem_nhds ht).mono fun τ hτ ↦ ?_)
  dsimp only; have hzτ : z + τ ≠ 0 := by linarith [hz.1]
  rw [auxK_neg_one hτ hz]; field_simp [hzτ]; ring

private lemma weighted_comb_factor {K q z t D : ℝ} (hK0 : 0 < K) :
    2 * q * (K ^ (1 / q) - 1) + (z + t) * K ^ (1 / q - 1) * D =
      K ^ (1 / q - 1) * ((z + t) * D - 2 * q * (K ^ (1 - 1 / q) - K)) := by
  have hpow1 : K ^ (1 / q - 1) * K ^ (1 - 1 / q) = 1 := by
    rw [← Real.rpow_add hK0, show (1 / q - 1) + (1 - 1 / q) = 0 by ring, Real.rpow_zero]
  have hpow2 : K ^ (1 / q - 1) * K = K ^ (1 / q) := by
    rw [← Real.rpow_add_one hK0.ne', sub_add_cancel]
  linear_combination 2 * q * hpow1 - 2 * q * hpow2

private lemma deriv_auxJTilde_pos_of_le_neg_p {p q t z : ℝ} (hp : p < -1) (hq : 1 ≤ q)
    (hqp : q ≤ -p) (ht : 1 < t) (hz : z ∈ Ioo (-1 : ℝ) 1) :
    0 < deriv (fun τ ↦ auxJTilde p q τ z) t := by
  have hp0 : p < 0 := by linarith
  have hq0 : 0 < q := by linarith
  have hK1 : 1 < auxK (p / q) t z := one_lt_auxK (div_neg_of_neg_of_pos hp0 hq0) ht hz
  have hK0 : 0 < auxK (p / q) t z := zero_lt_one.trans hK1
  rw [deriv_auxJTilde_pos_iff hp0 hq0 ht hz, weighted_comb_factor hK0]
  refine mul_pos (Real.rpow_pos_of_pos hK0 _) ?_
  rcases eq_or_lt_of_le hqp with h_eq | h_lt
  · have hq_gt1 : 1 < q := by linarith
    have hρ : p / q = -1 := by rw [show p = -q by linarith]; exact neg_div_self hq0.ne'
    have hzt0 : z + t ≠ 0 := by linarith [hz.1]
    rw [hρ, (hasDerivAt_auxK_neg_one ht (Ioo_subset_Icc_self hz)).deriv,
      show (z + t) * (2 / (z + t) * (1 - auxK (-1) t z)) = 2 * (1 - auxK (-1) t z) by
        field_simp [hzt0]]
    rw [hρ] at hK1; linarith [rpow_weighted_diff_pos hq_gt1 hK1]
  · have hp1 : p / q < -1 := by rw [div_lt_iff₀ hq0]; linarith
    have hd1 := deriv_auxJTilde_one_pos hp1 ht hz
    rw [deriv_auxJTilde_pos_iff (by linarith) one_pos ht hz, div_one, div_one, sub_self,
      Real.rpow_one, Real.rpow_zero, mul_one, mul_one] at hd1
    have hw_le : 2 * q * (auxK (p / q) t z ^ (1 - 1 / q) - auxK (p / q) t z) ≤
        2 * (1 - auxK (p / q) t z) := by
      rcases eq_or_lt_of_le hq with rfl | hq_gt1
      · simp only [div_one, sub_self, Real.rpow_zero, mul_one, le_rfl]
      · exact (rpow_weighted_diff_pos hq_gt1 hK1).le
    linarith

/-- Sharp pointwise radial derivative negativity $\partial_r \hat{J}_{p,q}(r, z) < 0$ for
$p < -1$, $1 \le q \le -p$, $r > 1$, and $z \in (-1, 1)$. -/
theorem deriv_hatJPQ_neg_of_le_neg_p {p q r z : ℝ} (hp : p < -1) (hq : 1 ≤ q)
    (hqp : q ≤ -p) (hr : 1 < r) (hz : z ∈ Ioo (-1 : ℝ) 1) :
    deriv (fun τ ↦ hatJPQ p q τ z) r < 0 := by
  have hp0 : p < 0 := by linarith
  have hq0 : 0 < q := by linarith
  rw [(hasDerivAt_hatJPQ_of_pos hp0 hq0 hr hz).deriv]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos (by linarith))
    (mul_neg_of_pos_of_neg
      (deriv_auxJTilde_pos_of_le_neg_p hp hq hqp (one_lt_hatT hp0 hq0 hr) hz)
      (deriv_hatT_neg hp0 hq0 hr))

/-- Pointwise radial derivative negativity $\partial_r \hat{J}_p(r, z) < 0$ for $p < -1$,
$r > 1$, and $z \in (-1, 1)$. -/
theorem deriv_hatJP_neg {p r z : ℝ} (hp : p < -1) (hr : 1 < r) (hz : z ∈ Ioo (-1 : ℝ) 1) :
    deriv (fun τ ↦ hatJP p τ z) r < 0 := by
  have hev : (fun τ ↦ hatJP p τ z) =ᶠ[𝓝 r] fun τ ↦ hatJPQ p 1 τ z :=
    (lt_mem_nhds hr).mono fun _ hτ ↦ (hatJPQ_one hp.le hτ hz).symm
  rw [hev.deriv_eq]
  exact deriv_hatJPQ_neg_of_le_neg_p hp le_rfl (by linarith) hr hz

/-- Strict radial decreasing monotonicity of $r \mapsto \hat{J}_{p,q}(r, z)$ on $(1, \infty)$
when $p < -1$, $1 \le q \le -p$, and $z \in (-1, 1)$. -/
theorem strictAntiOn_hatJPQ_of_le_neg_p {p q z : ℝ} (hp : p < -1) (hq : 1 ≤ q)
    (hqp : q ≤ -p) (hz : z ∈ Ioo (-1 : ℝ) 1) :
    StrictAntiOn (fun r ↦ hatJPQ p q r z) (Ioi 1) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 1)
    (differentiableOn_hatJPQ (by linarith) (by linarith) hz).continuousOn
    fun r hr ↦ deriv_hatJPQ_neg_of_le_neg_p hp hq hqp (by simpa [interior_Ioi] using hr) hz

/-- Strict radial decreasing monotonicity of $r \mapsto \hat{J}_p(r, z)$ on $(1, \infty)$ when
$p < -1$ and $z \in (-1, 1)$. -/
theorem strictAntiOn_hatJP {p z : ℝ} (hp : p < -1) (hz : z ∈ Ioo (-1 : ℝ) 1) :
    StrictAntiOn (fun r ↦ hatJP p r z) (Ioi 1) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 1) (differentiableOn_hatJP hp.le hz).continuousOn
    fun r hr ↦ deriv_hatJP_neg hp (by simpa [interior_Ioi] using hr) hz

/-- Strict radial increasing monotonicity of $\hat{\Theta}_{p,q}$ on $(1, \infty)$ when
$p < -1$ and $1 \le q \le -p$. -/
theorem strictMonoOn_hatThetaPQ_of_le_neg_p {p q : ℝ} (hp : p < -1) (hq : 1 ≤ q)
    (hqp : q ≤ -p) : StrictMonoOn (hatThetaPQ p q) (Ioi 1) := by
  have hp0 : p < 0 := by linarith
  have hq0 : 0 < q := by linarith
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  rw [hatThetaPQ_eq_integral_hatJPQ hp.le hq hr₁, hatThetaPQ_eq_integral_hatJPQ hp.le hq hr₂]
  have hne1 : ∀ᵐ z ∂volume, z ≠ (1 : ℝ) := by rw [ae_iff]; simp [measure_singleton (1 : ℝ)]
  have hoo_lt : ∀ z ∈ Ioo (-1 : ℝ) 1,
      (Real.sqrt (hatJPQ p q r₁ z))⁻¹ < (Real.sqrt (hatJPQ p q r₂ z))⁻¹ := fun z hz ↦ by
    have hpos₂ := hatJPQ_pos hp0 hq0 hr₂ hz
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr hpos₂)
      (Real.sqrt_lt_sqrt hpos₂.le (strictAntiOn_hatJPQ_of_le_neg_p hp hq hqp hz hr₁ hr₂ hr₁₂))
  refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
    (by norm_num : (-1 : ℝ) ≤ 1)
    (intervalIntegrable_inv_sqrt_hatJPQ hp0 hq0 hr₁)
    (intervalIntegrable_inv_sqrt_hatJPQ hp0 hq0 hr₂) ?_ ?_
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [hne1] with z hz1 hz
    exact (hoo_lt z ⟨hz.1, lt_of_le_of_ne hz.2 hz1⟩).le
  · rw [Measure.restrict_apply' measurableSet_Ioc]
    have hpos : 0 < volume (Ioo (-1 : ℝ) 1) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by norm_num)
    have hsub : Ioo (-1 : ℝ) 1 ⊆
        {z | (Real.sqrt (hatJPQ p q r₁ z))⁻¹ < (Real.sqrt (hatJPQ p q r₂ z))⁻¹} ∩ Ioc (-1) 1 :=
      fun z hz ↦ ⟨hoo_lt z hz, Ioo_subset_Ioc_self hz⟩
    exact (hpos.trans_le (measure_mono hsub)).ne'

/-- Strict radial increasing monotonicity of $\hat{\Theta}_p$ on $(1, \infty)$ for $p < -1$. -/
theorem strictMonoOn_hatThetaP {p : ℝ} (hp : p < -1) : StrictMonoOn (hatThetaP p) (Ioi 1) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  rw [← hatThetaPQ_one hp.le hr₁, ← hatThetaPQ_one hp.le hr₂]
  exact strictMonoOn_hatThetaPQ_of_le_neg_p hp le_rfl (by linarith) hr₁ hr₂ hr₁₂

/-- Pointwise radial kernel-derivative negativity and strict radial increasing monotonicity of
$\hat{\Theta}_p$ on $(1, \infty)$ for $p < -1$. -/
theorem prop_4_6 {p : ℝ} (hp : p < -1) :
    (∀ r > 1, ∀ z ∈ Ioo (-1 : ℝ) 1, deriv (fun τ ↦ hatJP p τ z) r < 0) ∧
      StrictMonoOn (hatThetaP p) (Ioi 1) :=
  ⟨fun _ hr _ hz ↦ deriv_hatJP_neg hp hr hz, strictMonoOn_hatThetaP hp⟩

/-! ### Section 5: Sign-Swap Symmetry and Unconditional Monotonicity of `hatThetaPQ` -/

private noncomputable def swapInnerBase (p q r s : ℝ) : ℝ :=
  (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * r ^ (2 * q) +
    (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p))

private noncomputable def swapVar (p q r s : ℝ) : ℝ :=
  r * swapInnerBase p q r s ^ (-1 / (2 * q))

private lemma swapInnerBase_pos {p q r s : ℝ} (hp : p < 0) (hq : 0 < q) (hr : 1 < r)
    (hs : s ∈ Icc 1 r) : 0 < swapInnerBase p q r s := by
  have hden : 0 < 1 - r ^ (2 * p) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hr (by linarith))
  have hr2p_le : r ^ (2 * p) ≤ s ^ (2 * p) :=
    Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hs.1) hs.2 (by linarith)
  have hs2p_le : s ^ (2 * p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs.1 (by linarith)
  have ha0 : 0 ≤ (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) := div_nonneg (by linarith) hden.le
  have h1a0 : 0 ≤ (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) :=
    div_nonneg (by linarith) hden.le
  have hsum : (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) +
      (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self hden.ne']
  have hr2q : 1 < r ^ (2 * q) := Real.one_lt_rpow hr (by linarith)
  dsimp [swapInnerBase]; nlinarith

private lemma swapVar_at_endpoints {p q r : ℝ} (hp : p < 0) (hq : 0 < q) (hr : 1 < r) :
    swapVar p q r 1 = r ∧ swapVar p q r r = 1 := by
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hden : 1 - r ^ (2 * p) ≠ 0 :=
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hr (by linarith))).ne'
  refine ⟨?_, ?_⟩
  · dsimp [swapVar, swapInnerBase]
    rw [Real.one_rpow, sub_self, zero_div, zero_mul, zero_add, div_self hden, Real.one_rpow,
      mul_one]
  · dsimp [swapVar, swapInnerBase]
    rw [sub_self, zero_div, add_zero, div_self hden, one_mul, ← Real.rpow_mul hrpos.le,
      show 2 * q * (-1 / (2 * q)) = -1 by field_simp [hq.ne'], Real.rpow_neg_one,
      mul_inv_cancel₀ hrpos.ne']

private lemma hasDerivAt_swapVar {p q r s : ℝ} (hp : p < 0) (hq : 0 < q) (hr : 1 < r)
    (hs : s ∈ Icc 1 r) :
    let U := swapInnerBase p q r s
    let U' := (-2 * p * s ^ (2 * p - 1)) / (1 - r ^ (2 * p)) * (r ^ (2 * q) - 1)
    HasDerivAt (swapVar p q r) (r * (-1 / (2 * q)) * U ^ (-1 / (2 * q) - 1) * U') s ∧
      r * (-1 / (2 * q)) * U ^ (-1 / (2 * q) - 1) * U' ≤ 0 := by
  have hspos : 0 < s := zero_lt_one.trans_le hs.1
  have hden_pos : 0 < 1 - r ^ (2 * p) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hr (by linarith))
  have hU_pos : 0 < swapInnerBase p q r s := swapInnerBase_pos hp hq hr hs
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ (2 * p)) (2 * p * s ^ (2 * p - 1)) s := by
    simpa [mul_comm] using (hasDerivAt_id' s).rpow_const (p := 2 * p) (Or.inl hspos.ne')
  have hd_U : HasDerivAt (swapInnerBase p q r)
      ((-2 * p * s ^ (2 * p - 1)) / (1 - r ^ (2 * p)) * (r ^ (2 * q) - 1)) s := by
    unfold swapInnerBase
    have h1 := (((hasDerivAt_const s (1 : ℝ)).fun_sub hd_pow).div_const
      (1 - r ^ (2 * p))).mul_const (r ^ (2 * q))
    have h2 := (hd_pow.sub_const (r ^ (2 * p))).div_const (1 - r ^ (2 * p))
    exact (h1.fun_add h2).congr_deriv (by ring)
  refine ⟨((hd_U.rpow_const (p := -1 / (2 * q)) (Or.inl hU_pos.ne')).const_mul r).congr_deriv
    (by ring), ?_⟩
  have hU'_pos : 0 < (-2 * p * s ^ (2 * p - 1)) / (1 - r ^ (2 * p)) * (r ^ (2 * q) - 1) :=
    mul_pos (div_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hspos _)) hden_pos)
      (sub_pos.mpr (Real.one_lt_rpow hr (by linarith)))
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (zero_lt_one.trans hr).le
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)))
      (Real.rpow_nonneg hU_pos.le _))
    hU'_pos.le

private lemma swapInnerBase_dual_eq {p q r s : ℝ} (hp : p < 0) (hq : 0 < q) (hr : 1 < r)
    (hs : s ∈ Icc 1 r) :
    swapInnerBase (-q) (-p) r (swapVar p q r s) ^ (1 / (-p)) = (r / s) ^ 2 := by
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hspos : 0 < s := zero_lt_one.trans_le hs.1
  have hU_pos : 0 < swapInnerBase p q r s := swapInnerBase_pos hp hq hr hs
  set Rnq : ℝ := r ^ (2 * -q); set Rq : ℝ := r ^ (2 * q)
  set Rnp : ℝ := r ^ (2 * -p); set Rp : ℝ := r ^ (2 * p)
  have hden_p : 1 - Rp ≠ 0 :=
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hr (by linarith))).ne'
  have hden_q : 1 - Rnq ≠ 0 :=
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hr (by linarith))).ne'
  have hr2q_inv : Rnq * Rq = 1 := by
    dsimp [Rnq, Rq]; rw [← Real.rpow_add hrpos, show 2 * -q + 2 * q = 0 by ring, Real.rpow_zero]
  have hr2p_inv : Rnp * Rp = 1 := by
    dsimp [Rnp, Rp]; rw [← Real.rpow_add hrpos, show 2 * -p + 2 * p = 0 by ring, Real.rpow_zero]
  have hy_pow : swapVar p q r s ^ (2 * -q) = Rnq * swapInnerBase p q r s := by
    dsimp [swapVar, Rnq]
    rw [Real.mul_rpow hrpos.le (Real.rpow_nonneg hU_pos.le _), ← Real.rpow_mul hU_pos.le,
      show (-1 / (2 * q)) * (2 * -q) = 1 by field_simp [hq.ne'], Real.rpow_one]
  have h1_sub : (1 - swapVar p q r s ^ (2 * -q)) / (1 - Rnq) =
      (s ^ (2 * p) - Rp) / (1 - Rp) := by
    rw [hy_pow]; dsimp [swapInnerBase]
    change (1 - Rnq * ((1 - s ^ (2 * p)) / (1 - Rp) * Rq + (s ^ (2 * p) - Rp) / (1 - Rp))) /
      (1 - Rnq) = _
    have hnum : 1 - Rnq * ((1 - s ^ (2 * p)) / (1 - Rp) * Rq +
        (s ^ (2 * p) - Rp) / (1 - Rp)) =
        (s ^ (2 * p) - Rp) / (1 - Rp) * (1 - Rnq) := by
      field_simp [hden_p]; linear_combination -(1 - s ^ (2 * p)) * hr2q_inv
    rw [hnum, mul_div_cancel_right₀ _ hden_q]
  have h2_sub : (swapVar p q r s ^ (2 * -q) - Rnq) / (1 - Rnq) =
      (1 - s ^ (2 * p)) / (1 - Rp) := by
    have hsum : (1 - swapVar p q r s ^ (2 * -q)) / (1 - Rnq) +
        (swapVar p q r s ^ (2 * -q) - Rnq) / (1 - Rnq) = 1 := by
      rw [← add_div, sub_add_sub_cancel, div_self hden_q]
    have hsum2 : (s ^ (2 * p) - Rp) / (1 - Rp) + (1 - s ^ (2 * p)) / (1 - Rp) = 1 := by
      rw [← add_div]; field_simp [hden_p]; ring
    linarith [h1_sub]
  have hinner : swapInnerBase (-q) (-p) r (swapVar p q r s) = (r / s) ^ (-2 * p) := by
    dsimp only [swapInnerBase]
    change (1 - swapVar p q r s ^ (2 * -q)) / (1 - Rnq) * Rnp +
        (swapVar p q r s ^ (2 * -q) - Rnq) / (1 - Rnq) = (r / s) ^ (-2 * p)
    rw [h1_sub, h2_sub, Real.div_rpow hrpos.le hspos.le,
      show -2 * p = -(2 * p) by ring, Real.rpow_neg hspos.le]
    have hr_np : r ^ (-(2 * p)) = Rnp := by dsimp [Rnp]; congr 1; ring
    rw [hr_np]
    have hs2p_ne : s ^ (2 * p) ≠ 0 := (Real.rpow_pos_of_pos hspos _).ne'
    field_simp [hden_p, hs2p_ne]; linear_combination (s ^ (2 * p) - 1) * hr2p_inv
  rw [hinner, ← Real.rpow_mul (div_nonneg hrpos.le hspos.le),
    show (-2 * p) * (1 / -p) = ((2 : ℕ) : ℝ) by push_cast; field_simp [hp.ne],
    Real.rpow_natCast]

/-- Sign-swap symmetry $\hat{\Theta}_{p,q}(r) = \hat{\Theta}_{-q,-p}(r)$ for $p < 0 < q$ and
$1 < r$. -/
theorem hatThetaPQ_swap {p q r : ℝ} (hp : p < 0) (hq : 0 < q) (hr : 1 < r) :
    hatThetaPQ p q r = hatThetaPQ (-q) (-p) r := by
  have hrpos : 0 < r := zero_lt_one.trans hr
  set y : ℝ → ℝ := swapVar p q r
  set y' : ℝ → ℝ := fun s ↦ r * (-1 / (2 * q)) * swapInnerBase p q r s ^ (-1 / (2 * q) - 1) *
    ((-2 * p * s ^ (2 * p - 1)) / (1 - r ^ (2 * p)) * (r ^ (2 * q) - 1))
  obtain ⟨hy1, hyr⟩ : y 1 = r ∧ y r = 1 := swapVar_at_endpoints hp hq hr
  have hy_hd : ∀ s ∈ Icc 1 r, HasDerivAt y (y' s) s :=
    fun s hs ↦ (hasDerivAt_swapVar hp hq hr hs).1
  have hy'_np : ∀ s ∈ Icc 1 r, y' s ≤ 0 := fun s hs ↦ (hasDerivAt_swapVar hp hq hr hs).2
  have hy_cont_Icc : ContinuousOn y (Icc 1 r) :=
    fun s hs ↦ (hy_hd s hs).continuousAt.continuousWithinAt
  have hy_cont : ContinuousOn y (uIcc 1 r) := by rwa [uIcc_of_le hr.le]
  have hy_d_u : ∀ s ∈ Ioo (min 1 r) (max 1 r), HasDerivAt y (y' s) s := fun s hs ↦
    hy_hd s (Ioo_subset_Icc_self (by rwa [min_eq_left hr.le, max_eq_right hr.le] at hs))
  have hy'_np_u : ∀ s ∈ Ioo (min 1 r) (max 1 r), y' s ≤ 0 := fun s hs ↦
    hy'_np s (Ioo_subset_Icc_self (by rwa [min_eq_left hr.le, max_eq_right hr.le] at hs))
  set g₁ : ℝ → ℝ := fun s ↦ (Real.sqrt (hatRadicandPQ p q r s))⁻¹
  set g₂ : ℝ → ℝ := fun u ↦ (Real.sqrt (hatRadicandPQ (-q) (-p) r u))⁻¹
  have hg₁_int : IntervalIntegrable g₁ volume 1 r :=
    intervalIntegrable_inv_sqrt_hatRadicandPQ hp hq hr
  have hg₂_comp_int : IntervalIntegrable (fun s ↦ g₂ (y s) * y' s) volume 1 r := by
    have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos
      hy_cont hy_d_u hy'_np_u (g := g₂)
    rw [hy1, hyr] at hiff
    exact hiff.mpr
      (intervalIntegrable_inv_sqrt_hatRadicandPQ (neg_lt_zero.mpr hq) (neg_pos.mpr hp) hr).symm
  have hcomp_eq : ∫ s in (1 : ℝ)..r, g₂ (y s) * y' s = -hatThetaPQ (-q) (-p) r := by
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
      hy_cont hy_d_u hy'_np_u (g := g₂)
    rw [hy1, hyr, intervalIntegral.integral_symm 1 r] at hsub; rwa [hatThetaPQ_def]
  set F : ℝ → ℝ := fun s ↦ Real.arccos (s * y s / r)
  have hF_cont : ContinuousOn F (Icc 1 r) :=
    Real.continuous_arccos.comp_continuousOn ((continuousOn_id.mul hy_cont_Icc).div_const r)
  have hF_deriv : ∀ s ∈ Ioo 1 r, HasDerivAt F ((-g₁) s - g₂ (y s) * y' s) s := fun s hs ↦ by
    have hs_cc : s ∈ Icc 1 r := Ioo_subset_Icc_self hs
    have hspos : 0 < s := zero_lt_one.trans hs.1
    have hUs : 0 < swapInnerBase p q r s := swapInnerBase_pos hp hq hr hs_cc
    have hys : 0 < y s := mul_pos hrpos (Real.rpow_pos_of_pos hUs _)
    have hI₁ : 0 < hatRadicandPQ p q r s := hatRadicandPQ_pos hp hq hr hs
    have hry_sq : (r / y s) ^ 2 = swapInnerBase p q r s ^ (1 / q) := by
      dsimp [y, swapVar]
      have hpow_ne : swapInnerBase p q r s ^ (-1 / (2 * q)) ≠ 0 :=
        (Real.rpow_pos_of_pos hUs _).ne'
      have hdiv : r / (r * swapInnerBase p q r s ^ (-1 / (2 * q))) =
          (swapInnerBase p q r s ^ (-1 / (2 * q)))⁻¹ := by field_simp [hrpos.ne', hpow_ne]
      rw [hdiv, ← Real.rpow_neg hUs.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hUs.le]
      congr 1; push_cast; field_simp [hq.ne']
    have h1mu_eq1 : 1 - (s * y s / r) ^ 2 = (y s / r) ^ 2 * hatRadicandPQ p q r s := by
      have hrad_eq : hatRadicandPQ p q r s = (r / y s) ^ 2 - s ^ 2 := by
        rw [hatRadicandPQ_def]; exact congrArg (· - s ^ 2) hry_sq.symm
      rw [hrad_eq]; field_simp [hrpos.ne', hys.ne']
    have h1mu_eq2 : 1 - (s * y s / r) ^ 2 = (s / r) ^ 2 * hatRadicandPQ (-q) (-p) r (y s) := by
      have hrad2_eq : hatRadicandPQ (-q) (-p) r (y s) = (r / s) ^ 2 - y s ^ 2 := by
        rw [hatRadicandPQ_def]
        exact congrArg (· - y s ^ 2) (swapInnerBase_dual_eq hp hq hr hs_cc)
      rw [hrad2_eq]; field_simp [hrpos.ne', hspos.ne']
    have h1mu_pos : 0 < 1 - (s * y s / r) ^ 2 := by
      rw [h1mu_eq1]; exact mul_pos (sq_pos_of_pos (div_pos hys hrpos)) hI₁
    have hu_pos : 0 < s * y s / r := div_pos (mul_pos hspos hys) hrpos
    have hu_lt1 : s * y s / r < 1 := by nlinarith [h1mu_pos, hu_pos]
    have hI₂_pos : 0 < hatRadicandPQ (-q) (-p) r (y s) :=
      pos_of_mul_pos_right (h1mu_eq2 ▸ h1mu_pos) (sq_nonneg (s / r))
    have hsqrt1 : Real.sqrt (1 - (s * y s / r) ^ 2) =
        (y s / r) * Real.sqrt (hatRadicandPQ p q r s) := by
      rw [h1mu_eq1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos hys hrpos).le]
    have hsqrt2 : Real.sqrt (1 - (s * y s / r) ^ 2) =
        (s / r) * Real.sqrt (hatRadicandPQ (-q) (-p) r (y s)) := by
      rw [h1mu_eq2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos hspos hrpos).le]
    have hd_inner : HasDerivAt (fun t ↦ t * y t / r) ((1 * y s + s * y' s) / r) s :=
      ((hasDerivAt_id' s).mul (hy_hd s hs_cc)).div_const r
    have hd_arc := HasDerivAt.comp s
      (Real.hasDerivAt_arccos (by linarith : s * y s / r ≠ -1) hu_lt1.ne) hd_inner
    refine hd_arc.congr_deriv ?_
    rw [show -(1 / Real.sqrt (1 - (s * y s / r) ^ 2)) * ((1 * y s + s * y' s) / r) =
        -(y s / r) / Real.sqrt (1 - (s * y s / r) ^ 2) -
          (s / r * y' s) / Real.sqrt (1 - (s * y s / r) ^ 2) by ring]
    congr 1
    · rw [hsqrt1]; dsimp [g₁]; field_simp [(div_pos hys hrpos).ne', (Real.sqrt_pos.mpr hI₁).ne']
    · rw [hsqrt2]; dsimp [g₂]
      field_simp [(div_pos hspos hrpos).ne', (Real.sqrt_pos.mpr hI₂_pos).ne']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le hF_cont hF_deriv
    (hg₁_int.neg.sub hg₂_comp_int)
  have hF1 : F 1 = 0 := by dsimp [F]; rw [hy1, one_mul, div_self hrpos.ne', Real.arccos_one]
  have hFr : F r = 0 := by dsimp [F]; rw [hyr, mul_one, div_self hrpos.ne', Real.arccos_one]
  rw [hF1, hFr, sub_self, intervalIntegral.integral_sub hg₁_int.neg hg₂_comp_int,
    show (∫ s in (1 : ℝ)..r, (-g₁) s) = -hatThetaPQ p q r by
      simp only [Pi.neg_apply, intervalIntegral.integral_neg, hatThetaPQ_def, g₁],
    hcomp_eq] at hftc
  linarith

/-- Unconditional strict radial increasing monotonicity of $\hat{\Theta}_{p,q}$ on $(1, \infty)$
for all $p < -1$ and $q \ge 1$. -/
theorem strictMonoOn_hatThetaPQ {p q : ℝ} (hp : p < -1) (hq : 1 ≤ q) :
    StrictMonoOn (hatThetaPQ p q) (Ioi 1) := by
  rcases le_or_gt q (-p) with hqp | hpq
  · exact strictMonoOn_hatThetaPQ_of_le_neg_p hp hq hqp
  · intro r₁ hr₁ r₂ hr₂ hr₁₂
    rw [hatThetaPQ_swap (by linarith) (by linarith) hr₁,
      hatThetaPQ_swap (by linarith) (by linarith) hr₂]
    exact strictMonoOn_hatThetaPQ_of_le_neg_p (by linarith) (by linarith) (by linarith)
      hr₁ hr₂ hr₁₂

/-- Repaired kernel-derivative and period-monotonicity theorem for $\hat{\Theta}_{p,q}$ when
$p < -1$ and $q \ge 1$: pointwise negativity $\partial_r \hat{J}_{p,q}(r, z) < 0$ on $(-1, 1)$
holds on $1 \le q \le -p$, while strict radial increasing monotonicity of $\hat{\Theta}_{p,q}$
on $(1, \infty)$ holds unconditionally. -/
theorem prop_6_11_repaired {p q : ℝ} (hp : p < -1) (hq : 1 ≤ q) :
    (q ≤ -p → ∀ r > 1, ∀ z ∈ Ioo (-1 : ℝ) 1, deriv (fun τ ↦ hatJPQ p q τ z) r < 0) ∧
      StrictMonoOn (hatThetaPQ p q) (Ioi 1) :=
  ⟨fun hqp _ hr _ hz ↦ deriv_hatJPQ_neg_of_le_neg_p hp hq hqp hr hz,
    strictMonoOn_hatThetaPQ hp hq⟩

end Papers.arxiv_2405_04301
