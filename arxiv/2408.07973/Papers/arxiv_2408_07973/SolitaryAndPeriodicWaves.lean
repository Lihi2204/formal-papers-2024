module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willy Hereman, Ünal Göktaş, "Using
   Symmetries to Investigate the Complete Integrability, Solitary Wave Solutions and Solitons of
   the Gardner Equation", arXiv:2408.07973 (v1), https://arxiv.org/abs/2408.07973v1, DOI:
   https://doi.org/10.3390/mca29050091. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Papers.arxiv_2408_07973.BilinearForm
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration

/-!
# Solitary Wave and Periodic Elliptic Solutions for KdV, mKdV, and Gardner

This module formalizes the solitary wave, shock/kink, table-top, and periodic Jacobi elliptic
solutions of the Korteweg–de Vries, modified Korteweg–de Vries, and focusing/defocusing Gardner
equations from Sections 11, 12, and 13 of Hereman and Göktaş (`arXiv:2408.07973v1`).

## Main declarations

- **Section 11 (KdV)**: `kdvSolitaryWave`, `kdvSolitaryWave_eq_one_sub_tanh_sq`,
  `isKdVSolution_kdvSolitaryWave`, `kdvCnoidalWave`, `isKdVSolution_kdvCnoidalWave`,
  `kdvCnoidalWave_periodic`, `tendsto_kdvCnoidalWave_nhdsLT_one`,
  `errata_kdvCnoidalWave_not_tendsto_zero`.
- **Section 12 (mKdV)**: `mkdvCoshSol`, `contDiff_mkdvCoshSol`, `isMKdVSolution_mkdvCoshSol`,
  `isMKdVSolution_mkdvCoshSol_focus`, `isMKdVSolution_mkdvCoshSol_focus_neg`,
  `errata_mkdvCoshSol_focus_neg_no_blowup`, `isMKdVSolution_mkdvCoshSol_defocus_pos`,
  `isMKdVSolution_mkdvCoshSol_defocus_neg`, `mkdvSechSol`, `isMKdVSolution_mkdvSechSol`.
- **Section 13 (Gardner)**: `tendsto_polarity_atTop`, `tendsto_polarity_atBot`, `gardnerFocusSech`,
  `isGardnerSolution_gardnerFocusSech`, `gardnerFocusCn`, `isGardnerSolution_gardnerFocusCn`,
  `tendsto_gardnerFocusCn_nhdsLT_one`, `gardnerCoshSolU0`, `gardnerCoshSol`,
  `isGardnerSolution_gardnerCoshSol`, `gardnerDefocusTanh`, `gardnerDefocusSn`,
  `tendsto_gardnerDefocusSn_nhdsLT_one`, `gardnerCriticalSpeed`, `gardnerTableTopSol`,
  `tendsto_gardnerTableTopSol_nhdsLT_one`, `gardnerKinkAntikink`,
  `gardnerKinkAntikink_lt_gardnerTableTopSol`, `gardner*_scale` covariance theorems, and
  `PlottedParameterWitnesses` figure witnesses.

## Source correspondence

- `arXiv:2408.07973v1`, Section 11 (`\ref{kdvsolitarysimpler}`, `\ref{kdvcnsimpler}`,
  `\ref{kdv-sech-cn-sols}`, L2852–2895), Section 12 (`\ref{mkdvcoshsolU0nonzero}`,
  `\ref{mkdvcoshsolU0zero}`, L2985–3028, L3081–3092), Section 13 (`\ref{gardnerinvariance}`–
  `\ref{gardnerkinkantikink}`, `\ref{graph-gardnerfocussechcnsols}`,
  `\ref{graph-gardnerdefocustanhsnsols}`, `\ref{graph-gardnerSolutionsGrimshaw}`,
  `\ref{graph-comparisoncoshkinkantikink}`, scaling remark, L3123–3388).

## Formalization notes

- In `arXiv:2408.07973v1`, Section 11 (L2873–2874), the prose states that both
  `\ref{kdvsolitarysimpler}` and `\ref{kdvcnsimpler}` satisfy $\lim_{|x| \to \infty} u(x, t) = 0$
  for all $t$. For $m \in (0, 1)$, $k \ne 0$, and $\alpha \ne 0$, `\ref{kdvcnsimpler}` satisfies
  $|u(t, x)| \ge |8 k^2 (1 - m) / \alpha| > 0$ for all $x \in \mathbb{R}$, so it does not converge
  to $0$ as $x \to \pm\infty$ (`errata_kdvCnoidalWave_not_tendsto_zero`,
  `errata_kdvCnoidalWave_not_tendsto_zero_atBot`).
- In `arXiv:2408.07973v1`, Section 12 (L3009–3010), the prose claims the minus sign in
  `\ref{mkdvcoshsolU0nonzero}` must be excluded to prevent finite-time blow-up. For $\beta > 0$
  and $k \ne 0$, the denominator $U_0 - \sqrt{U_0^2 + 3 k^2 / (2\beta)} \cosh \theta$ is strictly
  negative everywhere, so the minus branch is globally $C^\infty$ smooth and solves mKdV
  (`isMKdVSolution_mkdvCoshSol_focus_neg`, `errata_mkdvCoshSol_focus_neg_no_blowup`).
-/

public section

namespace Papers.arxiv_2408_07973

open Filter Set
open scoped Topology

/-! ### 0. Private traveling-wave ODE, elliptic smoothness, and limit helpers -/

section PrivateHelpers

private lemma hasDerivAt_affine_x (k ω δ t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ k * y - ω * t + δ) k x := by
  simpa using (((hasDerivAt_id x).const_mul k).sub_const (ω * t)).add_const δ

private lemma hasDerivAt_affine_t (k ω δ t x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ k * x - ω * s + δ) (-ω) t := by
  simpa using ((hasDerivAt_const t (k * x)).sub ((hasDerivAt_id t).const_mul ω)).add_const δ

private lemma contDiff_iteratedDeriv_of_add {n k : ℕ} {q : ℝ → ℝ}
    (hq : ContDiff ℝ (n + k : ℕ) q) : ContDiff ℝ (n : ℕ) (iteratedDeriv k q) := by
  induction k generalizing n with
  | zero => simpa [iteratedDeriv_zero] using hq
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have h1 : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (iteratedDeriv k q) :=
      ih (n := n + 1) (by
        have hc : ((n + 1 + k : ℕ) : WithTop ℕ∞) = ((n + (k + 1) : ℕ) : WithTop ℕ∞) := by
          congr 1; omega
        rwa [hc])
    have hfun : deriv (iteratedDeriv k q) = fun x ↦ fderiv ℝ (iteratedDeriv k q) x 1 := by
      funext x; have hle : (1 : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by norm_cast; omega
      exact ((h1.of_le hle).differentiable (by norm_num) x).hasFDerivAt.hasDerivAt.deriv
    rw [hfun]; exact (h1.fderiv_right (by norm_cast)).clm_apply contDiff_const

private lemma hasDerivAt_iteratedDeriv_of_contDiff3 {k : ℕ} {q : ℝ → ℝ}
    (hk : k + 1 ≤ 3) (hq : ContDiff ℝ 3 q) (θ : ℝ) :
    HasDerivAt (iteratedDeriv k q) (iteratedDeriv (k + 1) q θ) θ := by
  have h1 := contDiff_iteratedDeriv_of_add (n := 1) (k := k) (hq.of_le (by norm_cast; omega))
  simpa only [iteratedDeriv_succ] using (h1.differentiable (by norm_num) θ).hasDerivAt

private lemma isGardnerSolution_traveling_poly2 {α β c₀ c₁ b₀ b₁ b₂ b₃ k ω δ : ℝ}
    {q : ℝ → ℝ} (hq : ContDiff ℝ 3 q)
    (hq2 : ∀ θ : ℝ, iteratedDeriv 2 q θ = b₀ + b₁ * q θ + b₂ * q θ ^ 2 + b₃ * q θ ^ 3)
    (hpoly : ∀ z : ℝ, -ω + α * k * (c₀ + c₁ * z) + β * k * (c₀ + c₁ * z) ^ 2 +
      k ^ 3 * (b₁ + 2 * b₂ * z + 3 * b₃ * z ^ 2) = 0) :
    IsGardnerSolution α β (fun t x ↦ c₀ + c₁ * q (k * x - ω * t + δ)) := by
  have hq0 : ∀ θ, HasDerivAt q (deriv q θ) θ :=
    fun θ ↦ (hq.differentiable (by norm_num) θ).hasDerivAt
  have hq3 : ∀ θ, iteratedDeriv 3 q θ =
      (b₁ + 2 * b₂ * q θ + 3 * b₃ * q θ ^ 2) * deriv q θ := fun θ ↦ by
    have hd_lhs := hasDerivAt_iteratedDeriv_of_contDiff3 (k := 2) (by omega) hq θ
    have hd_rhs : HasDerivAt (fun y ↦ b₀ + b₁ * q y + b₂ * q y ^ 2 + b₃ * q y ^ 3)
        ((b₁ + 2 * b₂ * q θ + 3 * b₃ * q θ ^ 2) * deriv q θ) θ := by
      convert (((hasDerivAt_const θ b₀).add ((hq0 θ).const_mul b₁)).add
        (((hq0 θ).pow 2).const_mul b₂)).add (((hq0 θ).pow 3).const_mul b₃) using 1
      ring
    rw [funext hq2] at hd_lhs; exact hd_lhs.unique hd_rhs
  refine isGardnerSolution_iff.mpr ⟨fun t x ↦ (differentiableAt_const c₀).add
    (((hq0 _).comp t (hasDerivAt_affine_t k ω δ t x)).differentiableAt.const_mul c₁), fun t ↦
    contDiff_const.add (contDiff_const.mul
      (hq.comp (((contDiff_const.mul contDiff_id).sub contDiff_const).add contDiff_const))), ?_⟩
  intro t x; set θ := k * x - ω * t + δ
  have hdt : deriv (fun s ↦ c₀ + c₁ * q (k * x - ω * s + δ)) t = -ω * c₁ * deriv q θ := by
    have hd : HasDerivAt (fun s ↦ c₀ + c₁ * q (k * x - ω * s + δ)) _ t :=
      (hasDerivAt_const t c₀).add (((hq0 θ).comp t (hasDerivAt_affine_t k ω δ t x)).const_mul c₁)
    rw [hd.deriv]; ring
  have hdx1 : ∀ y, deriv (fun z ↦ c₀ + c₁ * q (k * z - ω * t + δ)) y =
      k * c₁ * deriv q (k * y - ω * t + δ) := fun y ↦ by
    have hd : HasDerivAt (fun z ↦ c₀ + c₁ * q (k * z - ω * t + δ)) _ y :=
      (hasDerivAt_const y c₀).add (((hq0 _).comp y (hasDerivAt_affine_x k ω δ t y)).const_mul c₁)
    rw [hd.deriv]; ring
  have hdx2 : ∀ y, iteratedDeriv 2 (fun z ↦ c₀ + c₁ * q (k * z - ω * t + δ)) y =
      k ^ 2 * c₁ * iteratedDeriv 2 q (k * y - ω * t + δ) := fun y ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hdx1]
    have hd1 := hasDerivAt_iteratedDeriv_of_contDiff3 (k := 1) (by omega) hq (k * y - ω * t + δ)
    rw [iteratedDeriv_one] at hd1
    have hd : HasDerivAt (fun z ↦ k * c₁ * deriv q (k * z - ω * t + δ)) _ y :=
      (hd1.comp y (hasDerivAt_affine_x k ω δ t y)).const_mul (k * c₁)
    rw [hd.deriv]; ring
  have hdx3 : iteratedDeriv 3 (fun z ↦ c₀ + c₁ * q (k * z - ω * t + δ)) x =
      k ^ 3 * c₁ * (b₁ + 2 * b₂ * q θ + 3 * b₃ * q θ ^ 2) * deriv q θ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, funext hdx2]
    have hd2 := hasDerivAt_iteratedDeriv_of_contDiff3 (k := 2) (by omega) hq θ
    have hd : HasDerivAt (fun z ↦ k ^ 2 * c₁ * iteratedDeriv 2 q (k * z - ω * t + δ)) _ x :=
      (hd2.comp x (hasDerivAt_affine_x k ω δ t x)).const_mul (k ^ 2 * c₁)
    rw [hd.deriv, hq3 θ]; ring
  rw [gardnerResidual_def, hdt, hdx1 x, hdx3]
  linear_combination (c₁ * deriv q θ) * hpoly (q θ)

private lemma gardner_poly_shift {α β c₁ b₁ b₃ k ω : ℝ} (hβ : β ≠ 0)
    (hω : ω = -(α ^ 2 / (4 * β)) * k + b₁ * k ^ 3)
    (hc : β * c₁ ^ 2 + 3 * b₃ * k ^ 2 = 0) (z : ℝ) :
    -ω + α * k * (-(α / (2 * β)) + c₁ * z) + β * k * (-(α / (2 * β)) + c₁ * z) ^ 2 +
      k ^ 3 * (b₁ + 2 * 0 * z + 3 * b₃ * z ^ 2) = 0 := by
  have h1 : α * k * (-(α / (2 * β)) + c₁ * z) + β * k * (-(α / (2 * β)) + c₁ * z) ^ 2 =
      -(α ^ 2 / (4 * β)) * k + k * (β * c₁ ^ 2) * z ^ 2 := by field_simp [hβ]; ring
  rw [hω]; linear_combination h1 + k * z ^ 2 * hc

private lemma contDiff_inv_affine_cosh {a R : ℝ} (hden : ∀ θ : ℝ, a + R * Real.cosh θ ≠ 0)
    {n : WithTop ℕ∞} : ContDiff ℝ n (fun θ : ℝ ↦ (a + R * Real.cosh θ)⁻¹) :=
  (contDiff_const.add (contDiff_const.mul Real.contDiff_cosh)).inv hden

private lemma iteratedDeriv_two_inv_affine_cosh {a R : ℝ}
    (hden : ∀ θ : ℝ, a + R * Real.cosh θ ≠ 0) (θ : ℝ) :
    let q : ℝ → ℝ := fun y ↦ (a + R * Real.cosh y)⁻¹
    iteratedDeriv 2 q θ =
      0 + 1 * q θ + (-3 * a) * q θ ^ 2 + (2 * (a ^ 2 - R ^ 2)) * q θ ^ 3 := by
  intro q
  have hD : ∀ y, HasDerivAt (fun z ↦ a + R * Real.cosh z) (R * Real.sinh y) y := fun y ↦ by
    convert (hasDerivAt_const y a).add ((Real.hasDerivAt_cosh y).const_mul R) using 1; ring
  have hq1_eq : deriv q = fun y ↦ -(R * Real.sinh y) / (a + R * Real.cosh y) ^ 2 :=
    funext fun y ↦ ((hD y).inv (hden y) : HasDerivAt q _ y).deriv
  have hden2 : HasDerivAt (fun y ↦ (a + R * Real.cosh y) ^ 2)
      (2 * (a + R * Real.cosh θ) * (R * Real.sinh θ)) θ := by convert (hD θ).pow 2 using 1; ring
  have hdiv : HasDerivAt (fun y ↦ -(R * Real.sinh y) / (a + R * Real.cosh y) ^ 2) _ θ :=
    (((Real.hasDerivAt_sinh θ).const_mul R).neg).div hden2 (pow_ne_zero 2 (hden θ))
  rw [iteratedDeriv_succ, iteratedDeriv_one, hq1_eq, hdiv.deriv, Pi.neg_apply]
  have hd_ne : a + R * Real.cosh θ ≠ 0 := hden θ
  dsimp only [q]; field_simp [hd_ne]
  linear_combination -2 * R ^ 2 * Real.cosh_sq_sub_sinh_sq θ

private lemma iteratedDeriv_two_tanh (θ : ℝ) :
    iteratedDeriv 2 Real.tanh θ =
      0 + (-2) * Real.tanh θ + 0 * Real.tanh θ ^ 2 + 2 * Real.tanh θ ^ 3 := by
  have hd1 : deriv Real.tanh = fun y ↦ 1 - Real.tanh y ^ 2 := funext fun y ↦ by
    rw [Real.deriv_tanh, ← Real.one_sub_tanh_sq]
  have hd2 : HasDerivAt (fun y ↦ 1 - Real.tanh y ^ 2) _ θ :=
    (hasDerivAt_const θ (1 : ℝ)).sub ((Real.hasDerivAt_tanh θ).pow 2)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv, ← Real.one_sub_tanh_sq]; ring

private lemma contDiff_jacobi_nat {κ : ℝ} (hκ : κ ^ 2 < 1) (n : ℕ) :
    ContDiff ℝ n (TauCeti.Real.jacobiSn κ) ∧ ContDiff ℝ n (TauCeti.Real.jacobiCn κ) ∧
      ContDiff ℝ n (TauCeti.Real.jacobiDn κ) := by
  induction n with
  | zero =>
    exact ⟨contDiff_zero.mpr (TauCeti.Real.continuous_jacobiSn κ),
      contDiff_zero.mpr (TauCeti.Real.continuous_jacobiCn κ),
      contDiff_zero.mpr (TauCeti.Real.continuous_jacobiDn κ)⟩
  | succ m ih =>
    obtain ⟨hsn, hcn, hdn⟩ := ih
    have hdsn : deriv (TauCeti.Real.jacobiSn κ) = _ :=
      funext fun u ↦ (TauCeti.Real.hasDerivAt_jacobiSn hκ u).deriv
    have hdcn : deriv (TauCeti.Real.jacobiCn κ) = _ :=
      funext fun u ↦ (TauCeti.Real.hasDerivAt_jacobiCn hκ u).deriv
    have hddn : deriv (TauCeti.Real.jacobiDn κ) = _ :=
      funext fun u ↦ (TauCeti.Real.hasDerivAt_jacobiDn hκ u).deriv
    refine ⟨contDiff_succ_iff_deriv.mpr
        ⟨fun u ↦ (TauCeti.Real.hasDerivAt_jacobiSn hκ u).differentiableAt, by simp,
          hdsn ▸ hcn.mul hdn⟩,
      contDiff_succ_iff_deriv.mpr
        ⟨fun u ↦ (TauCeti.Real.hasDerivAt_jacobiCn hκ u).differentiableAt, by simp,
          hdcn ▸ hsn.neg.mul hdn⟩,
      contDiff_succ_iff_deriv.mpr
        ⟨fun u ↦ (TauCeti.Real.hasDerivAt_jacobiDn hκ u).differentiableAt, by simp,
          hddn ▸ (contDiff_const.mul hsn).mul hcn⟩⟩

private lemma iteratedDeriv_two_jacobiCn {κ : ℝ} (hκ : κ ^ 2 < 1) (θ : ℝ) :
    iteratedDeriv 2 (TauCeti.Real.jacobiCn κ) θ =
      0 + (2 * κ ^ 2 - 1) * TauCeti.Real.jacobiCn κ θ +
        0 * TauCeti.Real.jacobiCn κ θ ^ 2 + (-2 * κ ^ 2) * TauCeti.Real.jacobiCn κ θ ^ 3 := by
  have hd1 : deriv (TauCeti.Real.jacobiCn κ) = _ :=
    funext fun u ↦ (TauCeti.Real.hasDerivAt_jacobiCn hκ u).deriv
  have hd2 : HasDerivAt (fun u ↦ -TauCeti.Real.jacobiSn κ u * TauCeti.Real.jacobiDn κ u) _ θ :=
    ((TauCeti.Real.hasDerivAt_jacobiSn hκ θ).neg).mul (TauCeti.Real.hasDerivAt_jacobiDn hκ θ)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv, Pi.neg_apply]
  linear_combination -TauCeti.Real.jacobiCn κ θ * TauCeti.Real.jacobiDn_sq hκ.le θ +
    2 * κ ^ 2 * TauCeti.Real.jacobiCn κ θ * TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq κ θ

private lemma iteratedDeriv_two_jacobiSn {κ : ℝ} (hκ : κ ^ 2 < 1) (θ : ℝ) :
    iteratedDeriv 2 (TauCeti.Real.jacobiSn κ) θ =
      0 + (-(1 + κ ^ 2)) * TauCeti.Real.jacobiSn κ θ +
        0 * TauCeti.Real.jacobiSn κ θ ^ 2 + (2 * κ ^ 2) * TauCeti.Real.jacobiSn κ θ ^ 3 := by
  have hd1 : deriv (TauCeti.Real.jacobiSn κ) = _ :=
    funext fun u ↦ (TauCeti.Real.hasDerivAt_jacobiSn hκ u).deriv
  have hd2 : HasDerivAt (fun u ↦ TauCeti.Real.jacobiCn κ u * TauCeti.Real.jacobiDn κ u) _ θ :=
    (TauCeti.Real.hasDerivAt_jacobiCn hκ θ).mul (TauCeti.Real.hasDerivAt_jacobiDn hκ θ)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv]
  linear_combination -TauCeti.Real.jacobiSn κ θ * TauCeti.Real.jacobiDn_sq hκ.le θ -
    κ ^ 2 * TauCeti.Real.jacobiSn κ θ * TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq κ θ

private lemma iteratedDeriv_two_jacobiCn_sq {κ : ℝ} (hκ : κ ^ 2 < 1) (θ : ℝ) :
    let q : ℝ → ℝ := fun u ↦ TauCeti.Real.jacobiCn κ u ^ 2
    iteratedDeriv 2 q θ =
      2 * (1 - κ ^ 2) + (8 * κ ^ 2 - 4) * q θ + (-6 * κ ^ 2) * q θ ^ 2 + 0 * q θ ^ 3 := by
  intro q
  have hd1 : deriv q = fun u ↦ -2 * TauCeti.Real.jacobiCn κ u *
      (TauCeti.Real.jacobiSn κ u * TauCeti.Real.jacobiDn κ u) := funext fun u ↦ by
    have h : HasDerivAt q _ u := (TauCeti.Real.hasDerivAt_jacobiCn hκ u).pow 2
    rw [h.deriv]; ring
  have hd2 : HasDerivAt (fun u ↦ -2 * TauCeti.Real.jacobiCn κ u *
      (TauCeti.Real.jacobiSn κ u * TauCeti.Real.jacobiDn κ u)) _ θ :=
    (((TauCeti.Real.hasDerivAt_jacobiCn hκ θ).const_mul (-2)).mul
      ((TauCeti.Real.hasDerivAt_jacobiSn hκ θ).mul (TauCeti.Real.hasDerivAt_jacobiDn hκ θ)))
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv]
  set s := TauCeti.Real.jacobiSn κ θ; set c := TauCeti.Real.jacobiCn κ θ
  have hd_sq := TauCeti.Real.jacobiDn_sq hκ.le θ
  have hs_sq := TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq κ θ
  dsimp only [q]
  linear_combination (2 * s ^ 2 - 2 * c ^ 2) * hd_sq +
    (2 - 2 * κ ^ 2 * (s ^ 2 - 3 * c ^ 2 + 1)) * hs_sq

private lemma tendsto_cosh_affine_atTop {k : ℝ} (hk : k ≠ 0) (b : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.cosh (k * x + b)) atTop atTop := by
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · exact Real.tendsto_cosh_atBot.comp
      ((tendsto_id.const_mul_atTop_of_neg hneg).atBot_add tendsto_const_nhds)
  · exact Real.tendsto_cosh_atTop.comp
      ((tendsto_id.const_mul_atTop hpos).atTop_add tendsto_const_nhds)

private lemma tendsto_inv_affine_cosh_atTop {k R : ℝ} (hk : k ≠ 0) (hR : R ≠ 0) (a b : ℝ) :
    Tendsto (fun x : ℝ ↦ (a + R * Real.cosh (k * x + b))⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ |R| * Real.cosh (k * x + b) - |a|) atTop atTop :=
    ((tendsto_cosh_affine_atTop hk b).const_mul_atTop (abs_pos.mpr hR)).atTop_add tendsto_const_nhds
  have hnorm : Tendsto (fun x : ℝ ↦ ‖a + R * Real.cosh (k * x + b)‖) atTop atTop := by
    refine tendsto_atTop_mono (fun x ↦ ?_) h1
    rw [Real.norm_eq_abs]
    have htri := abs_sub_abs_le_abs_sub (R * Real.cosh (k * x + b)) (-a)
    rwa [sub_neg_eq_add, add_comm (R * _), abs_neg, abs_mul, abs_of_pos (Real.cosh_pos _)] at htri
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simpa only [Function.comp_def, norm_inv] using tendsto_inv_atTop_zero.comp hnorm

private lemma tendsto_atBot_of_neg {f : ℝ → ℝ} {L : ℝ}
    (h : Tendsto (fun x ↦ f (-x)) atTop (𝓝 L)) : Tendsto f atBot (𝓝 L) := by
  simpa [Function.comp_def] using h.comp tendsto_neg_atBot_atTop

private lemma tendsto_nhdsLT_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ)
    (hab : f a = b) : Tendsto f (𝓝[<] a) (𝓝 b) :=
  hab ▸ (hf.continuousAt (x := a)).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_sqrt_nhdsLT_one : Tendsto Real.sqrt (𝓝[<] 1) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_nhdsLT_of_continuous Real.continuous_sqrt 1 1 Real.sqrt_one, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with m hm
  rw [mem_Iio, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hm.1.le hm.2

private lemma lipschitzWith_jacobiCn (κ : ℝ) : LipschitzWith 1 (TauCeti.Real.jacobiCn κ) := by
  rw [show TauCeti.Real.jacobiCn κ = Real.cos ∘ TauCeti.Real.jacobiAm κ from
    funext (TauCeti.Real.jacobiCn_def κ)]
  simpa using Real.lipschitzWith_cos.comp (TauCeti.Real.lipschitzWith_jacobiAm κ)

private lemma lipschitzWith_jacobiSn (κ : ℝ) : LipschitzWith 1 (TauCeti.Real.jacobiSn κ) := by
  rw [show TauCeti.Real.jacobiSn κ = Real.sin ∘ TauCeti.Real.jacobiAm κ from
    funext (TauCeti.Real.jacobiSn_def κ)]
  simpa using Real.lipschitzWith_sin.comp (TauCeti.Real.lipschitzWith_jacobiAm κ)

private lemma tendsto_lip_joint {F : ℝ → ℝ → ℝ} {θ : ℝ → ℝ} {θ₁ L : ℝ}
    (hlip : ∀ κ, LipschitzWith 1 (F κ))
    (hfix : Tendsto (fun m ↦ F (Real.sqrt m) θ₁) (𝓝[<] 1) (𝓝 L))
    (hθ : Tendsto θ (𝓝[<] 1) (𝓝 θ₁)) :
    Tendsto (fun m ↦ F (Real.sqrt m) (θ m)) (𝓝[<] 1) (𝓝 L) := by
  have herr : Tendsto (fun m ↦ dist (θ m) θ₁ + dist (F (Real.sqrt m) θ₁) L) (𝓝[<] 1) (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp hθ).add (tendsto_iff_dist_tendsto_zero.mp hfix)
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_) herr)
  refine (dist_triangle _ (F (Real.sqrt m) θ₁) _).trans ?_
  gcongr; simpa using (hlip (Real.sqrt m)).dist_le_mul (θ m) θ₁

private lemma tendsto_jacobiCn_sqrt_joint {θ : ℝ → ℝ} {θ₁ : ℝ}
    (hθ : Tendsto θ (𝓝[<] 1) (𝓝 θ₁)) :
    Tendsto (fun m ↦ TauCeti.Real.jacobiCn (Real.sqrt m) (θ m))
      (𝓝[<] 1) (𝓝 ((Real.cosh θ₁)⁻¹)) := by
  have hfix : Tendsto (fun m ↦ TauCeti.Real.jacobiCn (Real.sqrt m) θ₁)
      (𝓝[<] 1) (𝓝 ((Real.cosh θ₁)⁻¹)) := by
    have h0 := (TauCeti.Real.tendsto_jacobiCn_nhdsLT_one θ₁).comp tendsto_sqrt_nhdsLT_one
    rwa [one_div] at h0
  exact tendsto_lip_joint lipschitzWith_jacobiCn hfix hθ

private lemma tendsto_jacobiSn_sqrt_joint {θ : ℝ → ℝ} {θ₁ : ℝ}
    (hθ : Tendsto θ (𝓝[<] 1) (𝓝 θ₁)) :
    Tendsto (fun m ↦ TauCeti.Real.jacobiSn (Real.sqrt m) (θ m))
      (𝓝[<] 1) (𝓝 (Real.tanh θ₁)) :=
  tendsto_lip_joint lipschitzWith_jacobiSn
    ((TauCeti.Real.tendsto_jacobiSn_nhdsLT_one θ₁).comp tendsto_sqrt_nhdsLT_one) hθ

end PrivateHelpers

/-! ### 1. KdV solitary and cnoidal wave solutions (Section 11) -/

section KdVWaves

/-- Traveling $\mathrm{sech}^2$ solitary wave profile
$\frac{12 k^2}{\alpha} \mathrm{sech}^2(k x - 4 k^3 t + \delta)$ of the KdV equation. -/
noncomputable def kdvSolitaryWave (α k δ t x : ℝ) : ℝ :=
  (12 * k ^ 2 / α) * (Real.cosh (k * x - 4 * k ^ 3 * t + δ))⁻¹ ^ 2

lemma kdvSolitaryWave_def (α k δ : ℝ) : kdvSolitaryWave α k δ =
    fun t x ↦ (12 * k ^ 2 / α) * (Real.cosh (k * x - 4 * k ^ 3 * t + δ))⁻¹ ^ 2 := by rfl

@[simp, grind =]
lemma kdvSolitaryWave_apply (α k δ t x : ℝ) : kdvSolitaryWave α k δ t x =
    (12 * k ^ 2 / α) * (Real.cosh (k * x - 4 * k ^ 3 * t + δ))⁻¹ ^ 2 := by rfl

/-- Hyperbolic tangent representation
$\frac{12 k^2}{\alpha}(1 - \tanh^2(k x - 4 k^3 t + \delta))$ of `kdvSolitaryWave`. -/
theorem kdvSolitaryWave_eq_one_sub_tanh_sq (α k δ t x : ℝ) :
    kdvSolitaryWave α k δ t x =
      (12 * k ^ 2 / α) * (1 - Real.tanh (k * x - 4 * k ^ 3 * t + δ) ^ 2) := by
  rw [kdvSolitaryWave_apply, Real.one_sub_tanh_sq, one_div, inv_pow]

private lemma iteratedDeriv_two_inv_cosh_sq (θ : ℝ) :
    let q : ℝ → ℝ := fun y ↦ (Real.cosh y)⁻¹ ^ 2
    iteratedDeriv 2 q θ = 0 + 4 * q θ + (-6) * q θ ^ 2 + 0 * q θ ^ 3 := by
  intro q
  have hq1 : deriv q = fun y ↦ -2 * Real.sinh y / Real.cosh y ^ 3 := funext fun y ↦ by
    have hc := (Real.cosh_pos y).ne'
    have h : HasDerivAt (fun z ↦ (1 : ℝ) / Real.cosh z ^ 2) _ y :=
      (hasDerivAt_const y 1).div ((Real.hasDerivAt_cosh y).pow 2) (pow_ne_zero 2 hc)
    rw [show q = fun z ↦ 1 / Real.cosh z ^ 2 from funext fun z ↦ by simp [q, inv_pow, one_div],
      h.deriv]; field_simp [hc]; ring
  have hc := (Real.cosh_pos θ).ne'
  have hd2 : HasDerivAt (fun y ↦ -2 * Real.sinh y / Real.cosh y ^ 3) _ θ :=
    ((Real.hasDerivAt_sinh θ).const_mul (-2)).div ((Real.hasDerivAt_cosh θ).pow 3) (by positivity)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hq1, hd2.deriv]; dsimp only [q]
  field_simp [hc]; linear_combination -6 * Real.cosh θ ^ 2 * Real.cosh_sq_sub_sinh_sq θ

/-- For $\alpha \ne 0$, `kdvSolitaryWave α k δ` solves the KdV equation
$u_t + \alpha u u_x + u_{3x} = 0$. -/
theorem isKdVSolution_kdvSolitaryWave {α : ℝ} (hα : α ≠ 0) (k δ : ℝ) :
    IsKdVSolution α (kdvSolitaryWave α k δ) := by
  rw [isKdVSolution_def, show kdvSolitaryWave α k δ = fun t x ↦ 0 + (12 * k ^ 2 / α) *
    (fun y ↦ (Real.cosh y)⁻¹ ^ 2) (k * x - 4 * k ^ 3 * t + δ) from funext fun _ ↦ funext fun _ ↦ by
      simp [kdvSolitaryWave_apply]]
  refine isGardnerSolution_traveling_poly2
    ((Real.contDiff_cosh.inv fun y ↦ (Real.cosh_pos y).ne').pow 2)
    iteratedDeriv_two_inv_cosh_sq fun z ↦ by field_simp [hα]; ring

/-- Spatial decay of `kdvSolitaryWave` to $0$ as $x \to +\infty$ when $k \ne 0$. -/
theorem tendsto_kdvSolitaryWave_atTop {k : ℝ} (hk : k ≠ 0) (α δ t : ℝ) :
    Tendsto (fun x ↦ kdvSolitaryWave α k δ t x) atTop (𝓝 0) := by
  have hpow : Tendsto (fun x ↦ (Real.cosh (k * x - 4 * k ^ 3 * t + δ))⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg, add_assoc] using
      (tendsto_inv_affine_cosh_atTop hk one_ne_zero 0 (-(4 * k ^ 3 * t) + δ)).pow 2
  simpa [kdvSolitaryWave_apply] using hpow.const_mul (12 * k ^ 2 / α)

/-- Spatial decay of `kdvSolitaryWave` to $0$ as $x \to -\infty$ when $k \ne 0$. -/
theorem tendsto_kdvSolitaryWave_atBot {k : ℝ} (hk : k ≠ 0) (α δ t : ℝ) :
    Tendsto (fun x ↦ kdvSolitaryWave α k δ t x) atBot (𝓝 0) := by
  refine tendsto_atBot_of_neg ?_
  have heq : (fun x ↦ kdvSolitaryWave α k δ t (-x)) = fun x ↦ kdvSolitaryWave α (-k) δ (-t) x := by
    funext x; simp only [kdvSolitaryWave_apply, neg_sq]
    rw [show k * -x - 4 * k ^ 3 * t + δ = -k * x - 4 * (-k) ^ 3 * -t + δ by ring]
  rw [heq]; exact tendsto_kdvSolitaryWave_atTop (neg_ne_zero.mpr hk) α δ (-t)

/-- Periodic Jacobi elliptic cnoidal wave profile
$\frac{8 k^2}{\alpha}(1 - m) + \frac{12 k^2}{\alpha} m \, \mathrm{cn}^2(k x - 4 k^3 t + \delta; m)$
of the KdV equation, parameterized by $m = \kappa^2 \in [0, 1)$ via modulus $\kappa = \sqrt{m}$. -/
noncomputable def kdvCnoidalWave (α k δ m t x : ℝ) : ℝ :=
  (8 * k ^ 2 / α) * (1 - m) +
    (12 * k ^ 2 / α) * m * TauCeti.Real.jacobiCn (Real.sqrt m) (k * x - 4 * k ^ 3 * t + δ) ^ 2

lemma kdvCnoidalWave_def (α k δ m : ℝ) : kdvCnoidalWave α k δ m = fun t x ↦ (8 * k ^ 2 / α) *
    (1 - m) + (12 * k ^ 2 / α) * m *
      TauCeti.Real.jacobiCn (Real.sqrt m) (k * x - 4 * k ^ 3 * t + δ) ^ 2 := by rfl

@[simp, grind =]
lemma kdvCnoidalWave_apply (α k δ m t x : ℝ) : kdvCnoidalWave α k δ m t x = (8 * k ^ 2 / α) *
    (1 - m) + (12 * k ^ 2 / α) * m *
      TauCeti.Real.jacobiCn (Real.sqrt m) (k * x - 4 * k ^ 3 * t + δ) ^ 2 := by rfl

/-- For $\alpha \ne 0$ and $0 \le m < 1$, `kdvCnoidalWave α k δ m` is a global classical solution
of the KdV equation $u_t + \alpha u u_x + u_{3x} = 0$. -/
theorem isKdVSolution_kdvCnoidalWave {α m : ℝ} (hα : α ≠ 0) (hm0 : 0 ≤ m) (hm1 : m < 1)
    (k δ : ℝ) : IsKdVSolution α (kdvCnoidalWave α k δ m) := by
  have hκ_sq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0
  have hκ : Real.sqrt m ^ 2 < 1 := by rwa [hκ_sq]
  rw [isKdVSolution_def, kdvCnoidalWave_def]
  refine isGardnerSolution_traveling_poly2 ((contDiff_jacobi_nat hκ 3).2.1.pow 2)
    (iteratedDeriv_two_jacobiCn_sq hκ) fun z ↦ ?_
  rw [hκ_sq]; field_simp [hα]; ring

/-- Spatial periodicity of `kdvCnoidalWave` with period $2 K(\sqrt{m}) / k$ for $0 \le m < 1$ and
$k \ne 0$. -/
theorem kdvCnoidalWave_periodic {k m : ℝ} (hk : k ≠ 0) (hm0 : 0 ≤ m) (hm1 : m < 1)
    (α δ t : ℝ) :
    Function.Periodic (kdvCnoidalWave α k δ m t)
      (2 * TauCeti.Real.legendreK (Real.sqrt m) / k) := by
  have hκ : Real.sqrt m ^ 2 < 1 := by rwa [Real.sq_sqrt hm0]
  intro x; simp only [kdvCnoidalWave_apply]
  have harg : k * (x + 2 * TauCeti.Real.legendreK (Real.sqrt m) / k) - 4 * k ^ 3 * t + δ =
      (k * x - 4 * k ^ 3 * t + δ) + 2 * TauCeti.Real.legendreK (Real.sqrt m) := by
    field_simp [hk]; ring
  rw [harg, TauCeti.Real.jacobiCn_antiperiodic hκ, neg_sq]

/-- Peak minus trough oscillation amplitude of `kdvCnoidalWave` across a quarter period. -/
theorem kdvCnoidalWave_peak_sub_trough {k m : ℝ} (hk : k ≠ 0) (hm0 : 0 ≤ m) (hm1 : m < 1)
    (α δ t : ℝ) :
    kdvCnoidalWave α k δ m t ((4 * k ^ 3 * t - δ) / k) -
      kdvCnoidalWave α k δ m t ((4 * k ^ 3 * t - δ + TauCeti.Real.legendreK (Real.sqrt m)) / k) =
      12 * k ^ 2 * m / α := by
  have hκ : Real.sqrt m ^ 2 < 1 := by rwa [Real.sq_sqrt hm0]
  simp only [kdvCnoidalWave_apply]
  have h0 : k * ((4 * k ^ 3 * t - δ) / k) - 4 * k ^ 3 * t + δ = 0 := by field_simp [hk]; ring
  have hK : k * ((4 * k ^ 3 * t - δ + TauCeti.Real.legendreK (Real.sqrt m)) / k) -
      4 * k ^ 3 * t + δ = TauCeti.Real.legendreK (Real.sqrt m) := by field_simp [hk]; ring
  rw [h0, hK, TauCeti.Real.jacobiCn_zero, TauCeti.Real.jacobiCn_legendreK hκ]; ring

/-- Pointwise degeneration of `kdvCnoidalWave` to `kdvSolitaryWave` as $m \to 1^-$. -/
theorem tendsto_kdvCnoidalWave_nhdsLT_one (α k δ t x : ℝ) :
    Tendsto (fun m ↦ kdvCnoidalWave α k δ m t x) (𝓝[<] 1) (𝓝 (kdvSolitaryWave α k δ t x)) := by
  set θ := k * x - 4 * k ^ 3 * t + δ
  have hm : Tendsto (fun m : ℝ ↦ m) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hcn := tendsto_jacobiCn_sqrt_joint (tendsto_const_nhds (x := θ))
  simpa [kdvCnoidalWave_apply, kdvSolitaryWave_apply, θ] using
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hm).const_mul (8 * k ^ 2 / α)).add
      ((hm.const_mul (12 * k ^ 2 / α)).mul (hcn.pow 2))

/-- Lower bound $|(8 k^2 / \alpha)(1 - m)| \le |u|$ on `kdvCnoidalWave` for $m \in [0, 1]$. -/
theorem abs_kdvCnoidalWave_ge {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (α k δ t x : ℝ) :
    |(8 * k ^ 2 / α) * (1 - m)| ≤ |kdvCnoidalWave α k δ m t x| := by
  set S := 2 * (1 - m) +
    3 * m * TauCeti.Real.jacobiCn (Real.sqrt m) (k * x - 4 * k ^ 3 * t + δ) ^ 2
  have h2m : 0 ≤ 2 * (1 - m) := mul_nonneg (by norm_num) (sub_nonneg.mpr hm1)
  have hS : 2 * (1 - m) ≤ S := le_add_of_nonneg_right (by positivity)
  rw [show kdvCnoidalWave α k δ m t x = (4 * k ^ 2 / α) * S by
      dsimp only [S]; rw [kdvCnoidalWave_apply]; ring,
    show (8 * k ^ 2 / α) * (1 - m) = (4 * k ^ 2 / α) * (2 * (1 - m)) by ring,
    abs_mul (4 * k ^ 2 / α), abs_mul (4 * k ^ 2 / α),
    abs_of_nonneg (h2m.trans hS), abs_of_nonneg h2m]
  exact mul_le_mul_of_nonneg_left hS (abs_nonneg _)

/-- Disproof of the vanishing-boundary claim for `kdvCnoidalWave` as $x \to +\infty$ when
$0 < m < 1$, $k \ne 0$, and $\alpha \ne 0$. -/
theorem errata_kdvCnoidalWave_not_tendsto_zero {α k m : ℝ} (hα : α ≠ 0) (hk : k ≠ 0)
    (hm0 : 0 < m) (hm1 : m < 1) (δ t : ℝ) :
    ¬ Tendsto (fun x ↦ kdvCnoidalWave α k δ m t x) atTop (𝓝 0) := fun h ↦ by
  have hc_pos : 0 < |(8 * k ^ 2 / α) * (1 - m)| :=
    abs_pos.mpr (mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk)) hα)
      (sub_ne_zero.mpr hm1.ne'))
  have habs : Tendsto (fun x ↦ |kdvCnoidalWave α k δ m t x|) atTop (𝓝 0) := by simpa using h.abs
  obtain ⟨x, hx⟩ := (habs.eventually (Iio_mem_nhds hc_pos)).exists
  exact not_le_of_gt hx (abs_kdvCnoidalWave_ge hm0.le hm1.le α k δ t x)

/-- Disproof of the vanishing-boundary claim for `kdvCnoidalWave` as $x \to -\infty$ when
$0 < m < 1$, $k \ne 0$, and $\alpha \ne 0$. -/
theorem errata_kdvCnoidalWave_not_tendsto_zero_atBot {α k m : ℝ} (hα : α ≠ 0) (hk : k ≠ 0)
    (hm0 : 0 < m) (hm1 : m < 1) (δ t : ℝ) :
    ¬ Tendsto (fun x ↦ kdvCnoidalWave α k δ m t x) atBot (𝓝 0) := fun h ↦ by
  have heq : (fun x ↦ kdvCnoidalWave α (-k) δ m (-t) x) =
      (fun y ↦ kdvCnoidalWave α k δ m t y) ∘ Neg.neg := by
    funext x; simp only [Function.comp_def, kdvCnoidalWave_apply, neg_sq]
    rw [show -k * x - 4 * (-k) ^ 3 * -t + δ = k * -x - 4 * k ^ 3 * t + δ by ring]
  exact errata_kdvCnoidalWave_not_tendsto_zero hα (neg_ne_zero.mpr hk) hm0 hm1 δ (-t)
    (heq ▸ h.comp tendsto_neg_atTop_atBot)

end KdVWaves

/-! ### 2. mKdV $\cosh$ and $\mathrm{sech}$ solitary wave solutions (Section 12) -/

section MKdVWaves

/-- Solitary wave profile on a constant pedestal $U_0$,
$U(T, X) = U_0 + \frac{3 k^2}{\beta(U_0 + s\sqrt{U_0^2 + 3 k^2 / (2\beta)} \cosh\Theta)}$ with
$\Theta = k X - (\beta U_0^2 + k^2) k T + \delta$ and branch sign $s \in \{-1, 1\}$, for mKdV. -/
noncomputable def mkdvCoshSol (β U₀ k δ s T X : ℝ) : ℝ :=
  U₀ + 3 * k ^ 2 / (β * (U₀ + s * Real.sqrt (U₀ ^ 2 + 3 * k ^ 2 / (2 * β)) *
    Real.cosh (k * X - (β * U₀ ^ 2 + k ^ 2) * k * T + δ)))

lemma mkdvCoshSol_def (β U₀ k δ s : ℝ) : mkdvCoshSol β U₀ k δ s = fun T X ↦ U₀ + 3 * k ^ 2 /
    (β * (U₀ + s * Real.sqrt (U₀ ^ 2 + 3 * k ^ 2 / (2 * β)) *
      Real.cosh (k * X - (β * U₀ ^ 2 + k ^ 2) * k * T + δ))) := by rfl

@[simp, grind =]
lemma mkdvCoshSol_apply (β U₀ k δ s T X : ℝ) : mkdvCoshSol β U₀ k δ s T X = U₀ + 3 * k ^ 2 /
    (β * (U₀ + s * Real.sqrt (U₀ ^ 2 + 3 * k ^ 2 / (2 * β)) *
      Real.cosh (k * X - (β * U₀ ^ 2 + k ^ 2) * k * T + δ))) := by rfl

/-- Joint smoothness of `mkdvCoshSol` on $\mathbb{R} \times \mathbb{R}$ when $\beta \ne 0$ and the
$\cosh$ denominator never vanishes. -/
theorem contDiff_mkdvCoshSol {β U₀ k s : ℝ} (hβ : β ≠ 0)
    (hden : ∀ θ : ℝ, U₀ + s * Real.sqrt (U₀ ^ 2 + 3 * k ^ 2 / (2 * β)) * Real.cosh θ ≠ 0)
    (δ : ℝ) : ContDiff ℝ ⊤ (Function.uncurry (mkdvCoshSol β U₀ k δ s)) := by
  have hθ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ k * p.2 - (β * U₀ ^ 2 + k ^ 2) * k * p.1 + δ) :=
    ((contDiff_const.mul contDiff_snd).sub (contDiff_const.mul contDiff_fst)).add contDiff_const
  exact contDiff_const.add (contDiff_const.div
    (contDiff_const.mul (contDiff_const.add (contDiff_const.mul (Real.contDiff_cosh.comp hθ))))
    fun _ ↦ mul_ne_zero hβ (hden _))

/-- Unified classical solution theorem for `mkdvCoshSol` ($U_T + \beta U^2 U_X + U_{3X} = 0$). -/
theorem isMKdVSolution_mkdvCoshSol {β U₀ k s : ℝ} (hβ : β ≠ 0) (hs : s ^ 2 = 1)
    (hrad : 0 ≤ U₀ ^ 2 + 3 * k ^ 2 / (2 * β))
    (hden : ∀ θ : ℝ, U₀ + s * Real.sqrt (U₀ ^ 2 + 3 * k ^ 2 / (2 * β)) * Real.cosh θ ≠ 0)
    (δ : ℝ) : IsMKdVSolution β (mkdvCoshSol β U₀ k δ s) := by
  set R := s * Real.sqrt (U₀ ^ 2 + 3 * k ^ 2 / (2 * β))
  have hR_sq : R ^ 2 = U₀ ^ 2 + 3 * k ^ 2 / (2 * β) := by
    dsimp only [R]; rw [mul_pow, hs, one_mul, Real.sq_sqrt hrad]
  rw [isMKdVSolution_def, show mkdvCoshSol β U₀ k δ s = fun T X ↦ U₀ + (3 * k ^ 2 / β) *
      (U₀ + R * Real.cosh (k * X - (β * U₀ ^ 2 + k ^ 2) * k * T + δ))⁻¹ by
    funext T X; rw [mkdvCoshSol_apply, div_mul_eq_div_div, div_eq_mul_inv]]
  refine isGardnerSolution_traveling_poly2 (contDiff_inv_affine_cosh hden)
    (iteratedDeriv_two_inv_affine_cosh hden) fun z ↦ ?_
  rw [hR_sq]; field_simp [hβ]; ring

/-- In the focusing regime $\beta > 0$ with $k \ne 0$, the positive-branch denominator
$U_0 + \sqrt{U_0^2 + 3 k^2 / (2\beta)} \cosh\theta$ is strictly positive everywhere. -/
theorem mkdvCoshSol_focus_denom_pos {β k : ℝ} (hβ : 0 < β) (hk : k ≠ 0) (U₀ θ : ℝ) :
    0 < U₀ + Real.sqrt (U₀ ^ 2 + 3 * k ^ 2 / (2 * β)) * Real.cosh θ := by
  have hfrac : 0 < 3 * k ^ 2 / (2 * β) := by positivity
  have hsqrt_gt : |U₀| < Real.sqrt (U₀ ^ 2 + 3 * k ^ 2 / (2 * β)) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg U₀) (by linarith)
  have hmul := le_mul_of_one_le_right ((abs_nonneg U₀).trans_lt hsqrt_gt).le (Real.one_le_cosh θ)
  linarith [neg_abs_le U₀]

/-- Joint smoothness of the focusing mKdV $\cosh$ solution ($\beta > 0$, $k \ne 0$). -/
theorem contDiff_mkdvCoshSol_focus {β k : ℝ} (hβ : 0 < β) (hk : k ≠ 0) (U₀ δ : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (mkdvCoshSol β U₀ k δ 1)) :=
  contDiff_mkdvCoshSol hβ.ne' (fun θ ↦ by
    simpa only [one_mul] using (mkdvCoshSol_focus_denom_pos hβ hk U₀ θ).ne') δ

/-- In the focusing regime $\beta > 0$ with $k \ne 0$, `mkdvCoshSol β U₀ k δ 1` solves mKdV for
every $U_0, \delta \in \mathbb{R}$. -/
theorem isMKdVSolution_mkdvCoshSol_focus {β k : ℝ} (hβ : 0 < β) (hk : k ≠ 0) (U₀ δ : ℝ) :
    IsMKdVSolution β (mkdvCoshSol β U₀ k δ 1) :=
  isMKdVSolution_mkdvCoshSol hβ.ne' (one_pow 2) (by positivity) (fun θ ↦ by
    simpa only [one_mul] using (mkdvCoshSol_focus_denom_pos hβ hk U₀ θ).ne') δ

/-- In the focusing regime $\beta > 0$ with $k \ne 0$, the minus-branch denominator
$U_0 - \sqrt{U_0^2 + 3 k^2 / (2\beta)} \cosh\theta$ is strictly negative everywhere. -/
theorem mkdvCoshSol_focus_denom_neg {β k : ℝ} (hβ : 0 < β) (hk : k ≠ 0) (U₀ θ : ℝ) :
    U₀ - Real.sqrt (U₀ ^ 2 + 3 * k ^ 2 / (2 * β)) * Real.cosh θ < 0 := by
  have h := mkdvCoshSol_focus_denom_pos hβ hk (-U₀) θ; rw [neg_sq] at h; linarith

/-- Focusing mKdV minus-branch ($\beta > 0$, $k \ne 0$): negative denominator everywhere and
global solution to `IsMKdVSolution β`. -/
theorem isMKdVSolution_mkdvCoshSol_focus_neg {β k : ℝ} (hβ : 0 < β) (hk : k ≠ 0) (U₀ δ : ℝ) :
    (∀ T X : ℝ, U₀ - Real.sqrt (U₀ ^ 2 + 3 * k ^ 2 / (2 * β)) *
        Real.cosh (k * X - (β * U₀ ^ 2 + k ^ 2) * k * T + δ) < 0) ∧
      IsMKdVSolution β (mkdvCoshSol β U₀ k δ (-1)) :=
  ⟨fun T X ↦ mkdvCoshSol_focus_denom_neg hβ hk U₀ _,
    isMKdVSolution_mkdvCoshSol hβ.ne' (by norm_num) (by positivity) (fun θ ↦ by
      have h := mkdvCoshSol_focus_denom_neg hβ hk U₀ θ
      exact (by linarith : U₀ + (-1) * _ * Real.cosh θ < 0).ne) δ⟩

/-- Non-constant witness ($\beta = 6, U_0 = 1, k = 2, \delta = 0$) showing that the minus branch
of the focusing mKdV $\cosh$ solitary wave is globally smooth without finite-time blow-up. -/
theorem errata_mkdvCoshSol_focus_neg_no_blowup :
    let u := mkdvCoshSol 6 1 2 0 (-1)
    ContDiff ℝ ⊤ (Function.uncurry u) ∧ IsMKdVSolution 6 u ∧ u 0 0 ≠ u 0 1 := by
  refine ⟨contDiff_mkdvCoshSol (β := 6) (U₀ := 1) (k := 2) (s := -1) (by norm_num) (fun θ ↦ by
      have h := mkdvCoshSol_focus_denom_neg (β := 6) (k := 2) (by norm_num) (by norm_num) 1 θ
      exact (by linarith : (1 : ℝ) + (-1) * Real.sqrt (1 ^ 2 + 3 * 2 ^ 2 / (2 * 6)) *
        Real.cosh θ < 0).ne) 0,
    (isMKdVSolution_mkdvCoshSol_focus_neg (by norm_num) (by norm_num) 1 0).2, ?_⟩
  simp only [mkdvCoshSol_apply]
  rw [show (2 : ℝ) * 0 - (6 * 1 ^ 2 + 2 ^ 2) * 2 * 0 + 0 = 0 by norm_num,
    show (2 : ℝ) * 1 - (6 * 1 ^ 2 + 2 ^ 2) * 2 * 0 + 0 = 2 by norm_num,
    show (1 : ℝ) ^ 2 + 3 * 2 ^ 2 / (2 * 6) = 2 by norm_num, Real.cosh_zero]
  have hsq : (1 : ℝ) < Real.sqrt 2 := by rw [← Real.sqrt_one]; gcongr; norm_num
  have hc2 : (1 : ℝ) < Real.cosh 2 := Real.one_lt_cosh.mpr (by norm_num)
  intro heq
  have hdiv : 3 * (2 : ℝ) ^ 2 / (6 * (1 + (-1) * Real.sqrt 2 * 1)) =
      3 * (2 : ℝ) ^ 2 / (6 * (1 + (-1) * Real.sqrt 2 * Real.cosh 2)) := by linarith
  rw [div_eq_div_iff (by linarith) (by nlinarith)] at hdiv; nlinarith

/-- Defocusing mKdV $\cosh$ solution for $\beta < 0$, $U_0 > 0$, $k^2 < \frac{2|\beta|}{3} U_0^2$,
and $s = 1$. -/
theorem isMKdVSolution_mkdvCoshSol_defocus_pos {β U₀ k : ℝ} (hβ : β < 0) (hU₀ : 0 < U₀)
    (hk : k ^ 2 < 2 * |β| / 3 * U₀ ^ 2) (δ : ℝ) :
    IsMKdVSolution β (mkdvCoshSol β U₀ k δ 1) := by
  have hrad : 0 < U₀ ^ 2 + 3 * k ^ 2 / (2 * β) := by
    rw [abs_of_neg hβ] at hk
    have hdiv : 3 * k ^ 2 / (-2 * β) < U₀ ^ 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    linarith [show 3 * k ^ 2 / (2 * β) = -(3 * k ^ 2 / (-2 * β)) by ring]
  refine isMKdVSolution_mkdvCoshSol hβ.ne (one_pow 2) hrad.le (fun θ ↦ ?_) δ
  have h1 := Real.sqrt_pos.mpr hrad; have h2 := Real.cosh_pos θ
  exact (by positivity : 0 < U₀ + 1 * Real.sqrt (U₀ ^ 2 + 3 * k ^ 2 / (2 * β)) * Real.cosh θ).ne'

/-- Defocusing mKdV $\cosh$ solution for $\beta < 0$, $U_0 < 0$, $k^2 < \frac{2|\beta|}{3} U_0^2$,
and $s = -1$. -/
theorem isMKdVSolution_mkdvCoshSol_defocus_neg {β U₀ k : ℝ} (hβ : β < 0) (hU₀ : U₀ < 0)
    (hk : k ^ 2 < 2 * |β| / 3 * U₀ ^ 2) (δ : ℝ) :
    IsMKdVSolution β (mkdvCoshSol β U₀ k δ (-1)) := by
  have hrad : 0 < U₀ ^ 2 + 3 * k ^ 2 / (2 * β) := by
    rw [abs_of_neg hβ] at hk
    have hdiv : 3 * k ^ 2 / (-2 * β) < U₀ ^ 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    linarith [show 3 * k ^ 2 / (2 * β) = -(3 * k ^ 2 / (-2 * β)) by ring]
  refine isMKdVSolution_mkdvCoshSol hβ.ne (by norm_num) hrad.le (fun θ ↦ ?_) δ
  have hp := mul_pos (Real.sqrt_pos.mpr hrad) (Real.cosh_pos θ)
  exact (by linarith : U₀ + (-1) * Real.sqrt (U₀ ^ 2 + 3 * k ^ 2 / (2 * β)) * Real.cosh θ < 0).ne

/-- Asymptotic convergence of `mkdvCoshSol` to $U_0$ as $X \to +\infty$. -/
theorem tendsto_mkdvCoshSol_atTop {β U₀ k s : ℝ} (hβ : β ≠ 0) (hk : k ≠ 0) (hs : s ≠ 0)
    (hrad : 0 < U₀ ^ 2 + 3 * k ^ 2 / (2 * β)) (δ T : ℝ) :
    Tendsto (fun X ↦ mkdvCoshSol β U₀ k δ s T X) atTop (𝓝 U₀) := by
  set R := s * Real.sqrt (U₀ ^ 2 + 3 * k ^ 2 / (2 * β))
  have hbR : β * R ≠ 0 := mul_ne_zero hβ (mul_ne_zero hs (Real.sqrt_pos.mpr hrad).ne')
  have hinv := tendsto_inv_affine_cosh_atTop hk hbR (β * U₀) (-((β * U₀ ^ 2 + k ^ 2) * k * T) + δ)
  have hq : Tendsto (fun X ↦ 3 * k ^ 2 /
      (β * (U₀ + R * Real.cosh (k * X - (β * U₀ ^ 2 + k ^ 2) * k * T + δ)))) atTop (𝓝 0) := by
    rw [show (fun X ↦ 3 * k ^ 2 /
        (β * (U₀ + R * Real.cosh (k * X - (β * U₀ ^ 2 + k ^ 2) * k * T + δ)))) = fun X ↦
      (3 * k ^ 2) *
        (β * U₀ + (β * R) * Real.cosh (k * X + (-((β * U₀ ^ 2 + k ^ 2) * k * T) + δ)))⁻¹ by
      funext X; rw [div_eq_mul_inv, show k * X - (β * U₀ ^ 2 + k ^ 2) * k * T + δ =
        k * X + (-((β * U₀ ^ 2 + k ^ 2) * k * T) + δ) by ring, mul_add, ← mul_assoc β R]]
    simpa using hinv.const_mul (3 * k ^ 2)
  simpa [mkdvCoshSol_apply, R] using hq.const_add U₀

/-- Asymptotic convergence of `mkdvCoshSol` to $U_0$ as $X \to -\infty$. -/
theorem tendsto_mkdvCoshSol_atBot {β U₀ k s : ℝ} (hβ : β ≠ 0) (hk : k ≠ 0) (hs : s ≠ 0)
    (hrad : 0 < U₀ ^ 2 + 3 * k ^ 2 / (2 * β)) (δ T : ℝ) :
    Tendsto (fun X ↦ mkdvCoshSol β U₀ k δ s T X) atBot (𝓝 U₀) := by
  refine tendsto_atBot_of_neg ?_
  have heq : (fun X ↦ mkdvCoshSol β U₀ k δ s T (-X)) =
      fun X ↦ mkdvCoshSol β U₀ (-k) δ s (-T) X := by
    funext X; simp only [mkdvCoshSol_apply, neg_sq]
    rw [show k * -X - (β * U₀ ^ 2 + k ^ 2) * k * T + δ =
      -k * X - (β * U₀ ^ 2 + k ^ 2) * -k * -T + δ by ring]
  rw [heq]; exact tendsto_mkdvCoshSol_atTop hβ (neg_ne_zero.mpr hk) hs (by rwa [neg_sq]) δ (-T)

/-- Zero-pedestal $\mathrm{sech}$ solitary wave profile
$U(T, X) = s \sqrt{6 / \beta} \, k \, \mathrm{sech}(k X - k^3 T + \delta)$ of focusing mKdV. -/
noncomputable def mkdvSechSol (β k δ s T X : ℝ) : ℝ :=
  s * Real.sqrt (6 / β) * k * (Real.cosh (k * X - k ^ 3 * T + δ))⁻¹

lemma mkdvSechSol_def (β k δ s : ℝ) :
    mkdvSechSol β k δ s =
      fun T X ↦ s * Real.sqrt (6 / β) * k * (Real.cosh (k * X - k ^ 3 * T + δ))⁻¹ := by rfl

@[simp, grind =]
lemma mkdvSechSol_apply (β k δ s T X : ℝ) :
    mkdvSechSol β k δ s T X =
      s * Real.sqrt (6 / β) * k * (Real.cosh (k * X - k ^ 3 * T + δ))⁻¹ := by rfl

/-- At $U_0 = 0$ with $\beta > 0$, $k > 0$, and $s^2 = 1$, `mkdvCoshSol` reduces to
`mkdvSechSol`. -/
theorem mkdvCoshSol_zero_eq_mkdvSechSol {β k s : ℝ} (hβ : 0 < β) (hk : 0 < k) (hs : s ^ 2 = 1)
    (δ T X : ℝ) : mkdvCoshSol β 0 k δ s T X = mkdvSechSol β k δ s T X := by
  have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0] at hs; norm_num at hs
  set c := Real.sqrt (3 / (2 * β))
  have hc_ne : c ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hbc : 2 * β * c ^ 2 = 3 := by rw [Real.sq_sqrt (by positivity)]; field_simp [hβ.ne']
  have hrad : Real.sqrt (0 ^ 2 + 3 * k ^ 2 / (2 * β)) = c * k := by
    rw [show (0 : ℝ) ^ 2 + 3 * k ^ 2 / (2 * β) = (3 / (2 * β)) * k ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hk.le]
  have hsqrt_rel : Real.sqrt (6 / β) = 2 * c := by
    rw [show (6 : ℝ) / β = 2 ^ 2 * (3 / (2 * β)) by field_simp [hβ.ne']; ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hcosh_ne : Real.cosh (k * X - k ^ 3 * T + δ) ≠ 0 := (Real.cosh_pos _).ne'
  calc mkdvCoshSol β 0 k δ s T X
      = (2 * β * c ^ 2 * s ^ 2) * k ^ 2 / (β * s * c * k * Real.cosh (k * X - k ^ 3 * T + δ)) := by
          rw [hbc, hs, mul_one, mkdvCoshSol_apply, zero_add, hrad,
            show k * X - (β * 0 ^ 2 + k ^ 2) * k * T + δ = k * X - k ^ 3 * T + δ by ring]
          congr 1; ring
    _ = s * (2 * c) * k * (Real.cosh (k * X - k ^ 3 * T + δ))⁻¹ := by
          field_simp [hβ.ne', hs_ne, hc_ne, hcosh_ne, hk.ne']
    _ = mkdvSechSol β k δ s T X := by rw [mkdvSechSol_apply, hsqrt_rel]

/-- Joint smoothness of `mkdvSechSol` on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_mkdvSechSol (β k δ s : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (mkdvSechSol β k δ s)) := by
  have hθ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ k * p.2 - k ^ 3 * p.1 + δ) :=
    ((contDiff_const.mul contDiff_snd).sub (contDiff_const.mul contDiff_fst)).add contDiff_const
  exact contDiff_const.mul ((Real.contDiff_cosh.comp hθ).inv fun _ ↦ (Real.cosh_pos _).ne')

/-- For $\beta > 0$ and $s^2 = 1$, `mkdvSechSol β k δ s` solves the focusing mKdV equation. -/
theorem isMKdVSolution_mkdvSechSol {β s : ℝ} (hβ : 0 < β) (hs : s ^ 2 = 1) (k δ : ℝ) :
    IsMKdVSolution β (mkdvSechSol β k δ s) := by
  have hden : ∀ θ : ℝ, 0 + 1 * Real.cosh θ ≠ 0 := fun θ ↦ by simpa using (Real.cosh_pos θ).ne'
  rw [isMKdVSolution_def, show mkdvSechSol β k δ s = fun T X ↦
      0 + (s * Real.sqrt (6 / β) * k) * (0 + 1 * Real.cosh (k * X - k ^ 3 * T + δ))⁻¹ by
    funext T X; simp [mkdvSechSol_apply]]
  refine isGardnerSolution_traveling_poly2 (contDiff_inv_affine_cosh hden)
    (iteratedDeriv_two_inv_affine_cosh hden) fun z ↦ ?_
  have hsq : Real.sqrt (6 / β) ^ 2 = 6 / β := Real.sq_sqrt (by positivity)
  calc -(k ^ 3) + 0 * k * (0 + s * Real.sqrt (6 / β) * k * z) +
        β * k * (0 + s * Real.sqrt (6 / β) * k * z) ^ 2 +
        k ^ 3 * (1 + 2 * (-3 * 0) * z + 3 * (2 * (0 ^ 2 - 1 ^ 2)) * z ^ 2)
      = k ^ 3 * ((β * s ^ 2 * Real.sqrt (6 / β) ^ 2 - 6) * z ^ 2) := by ring
    _ = 0 := by rw [hs, hsq]; field_simp [hβ.ne']; ring

/-- Spatial decay of `mkdvSechSol` to $0$ as $X \to +\infty$ for $k \ne 0$. -/
theorem tendsto_mkdvSechSol_atTop {k : ℝ} (hk : k ≠ 0) (β δ s T : ℝ) :
    Tendsto (fun X ↦ mkdvSechSol β k δ s T X) atTop (𝓝 0) := by
  have h0 : Tendsto (fun X ↦ (Real.cosh (k * X - k ^ 3 * T + δ))⁻¹) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg, add_assoc] using
      tendsto_inv_affine_cosh_atTop hk one_ne_zero 0 (-(k ^ 3 * T) + δ)
  simpa [mkdvSechSol_apply] using h0.const_mul (s * Real.sqrt (6 / β) * k)

/-- Spatial decay of `mkdvSechSol` to $0$ as $X \to -\infty$ for $k \ne 0$. -/
theorem tendsto_mkdvSechSol_atBot {k : ℝ} (hk : k ≠ 0) (β δ s T : ℝ) :
    Tendsto (fun X ↦ mkdvSechSol β k δ s T X) atBot (𝓝 0) := by
  refine tendsto_atBot_of_neg ?_
  have heq : (fun X ↦ mkdvSechSol β k δ s T (-X)) = fun X ↦ mkdvSechSol β (-k) δ (-s) (-T) X := by
    funext X; simp only [mkdvSechSol_apply]
    rw [show k * -X - k ^ 3 * T + δ = -k * X - (-k) ^ 3 * -T + δ by ring]; ring
  rw [heq]; exact tendsto_mkdvSechSol_atTop (neg_ne_zero.mpr hk) β δ (-s) (-T)

end MKdVWaves

/-! ### 3. Polarity symmetry and focusing Gardner solutions (Section 13, Case I) -/

section FocusingGardner

/-- Asymptotic boundary shift under the polarity transformation $u \mapsto -(u + \alpha / \beta)$
as $x \to +\infty$. -/
theorem tendsto_polarity_atTop {α β t : ℝ} {u : ℝ → ℝ → ℝ}
    (h : Tendsto (fun x ↦ u t x) atTop (𝓝 0)) :
    Tendsto (fun x ↦ -(u t x + α / β)) atTop (𝓝 (-α / β)) := by
  simpa [neg_div] using (h.add_const (α / β)).neg

/-- Asymptotic boundary shift under the polarity transformation $u \mapsto -(u + \alpha / \beta)$
as $x \to -\infty$. -/
theorem tendsto_polarity_atBot {α β t : ℝ} {u : ℝ → ℝ → ℝ}
    (h : Tendsto (fun x ↦ u t x) atBot (𝓝 0)) :
    Tendsto (fun x ↦ -(u t x + α / β)) atBot (𝓝 (-α / β)) := by
  simpa [neg_div] using (h.add_const (α / β)).neg

/-- Focusing Gardner $\mathrm{sech}$ solitary wave profile
$u(t, x) = -\left(\frac{\alpha}{2\beta} + s \sqrt{\frac{6}{\beta}} k \,
\mathrm{sech}\,\theta\right)$ with $\theta = k x - (k^2 - \frac{\alpha^2}{4\beta}) k t + \delta$. -/
noncomputable def gardnerFocusSech (α β k δ s t x : ℝ) : ℝ :=
  -(α / (2 * β) + s * Real.sqrt (6 / β) * k *
    (Real.cosh (k * x - (k ^ 2 - α ^ 2 / (4 * β)) * k * t + δ))⁻¹)

lemma gardnerFocusSech_def (α β k δ s : ℝ) : gardnerFocusSech α β k δ s = fun t x ↦
    -(α / (2 * β) + s * Real.sqrt (6 / β) * k *
      (Real.cosh (k * x - (k ^ 2 - α ^ 2 / (4 * β)) * k * t + δ))⁻¹) := by rfl

@[simp, grind =]
lemma gardnerFocusSech_apply (α β k δ s t x : ℝ) : gardnerFocusSech α β k δ s t x =
    -(α / (2 * β) + s * Real.sqrt (6 / β) * k *
      (Real.cosh (k * x - (k ^ 2 - α ^ 2 / (4 * β)) * k * t + δ))⁻¹) := by rfl

/-- Exact Galilean generation of `gardnerFocusSech` from `mkdvSechSol` with opposite sign $-s$. -/
theorem gardnerFocusSech_eq_galileanToGardner (α β k δ s : ℝ) :
    gardnerFocusSech α β k δ s = galileanToGardner α β (mkdvSechSol β k δ (-s)) := by
  funext t x
  rw [gardnerFocusSech_apply, galileanToGardner_apply, mkdvSechSol_apply,
    show k * (x + α ^ 2 / (4 * β) * t) - k ^ 3 * t + δ =
      k * x - (k ^ 2 - α ^ 2 / (4 * β)) * k * t + δ by ring]; ring

/-- For $\beta > 0$ and $s^2 = 1$, `gardnerFocusSech α β k δ s` solves the focusing Gardner
equation via the Galilean transformation from `mkdvSechSol`. -/
theorem isGardnerSolution_gardnerFocusSech {β s : ℝ} (hβ : 0 < β) (hs : s ^ 2 = 1)
    (α k δ : ℝ) : IsGardnerSolution α β (gardnerFocusSech α β k δ s) := by
  rw [gardnerFocusSech_eq_galileanToGardner]
  exact (isMKdVSolution_mkdvSechSol hβ (by rwa [neg_sq]) k δ).toGardner hβ.ne'
    ((contDiff_mkdvSechSol β k δ (-s)).differentiable (by norm_num))

/-- Focusing Gardner Jacobi elliptic $\mathrm{cn}$ periodic wave profile with
$\theta = k x + ((1 - 2 m) k^2 + \frac{\alpha^2}{4\beta}) k t + \delta$. -/
noncomputable def gardnerFocusCn (α β k δ m s t x : ℝ) : ℝ :=
  -(α / (2 * β) + s * Real.sqrt (6 / β) * k * Real.sqrt m *
    TauCeti.Real.jacobiCn (Real.sqrt m)
      (k * x + ((1 - 2 * m) * k ^ 2 + α ^ 2 / (4 * β)) * k * t + δ))

lemma gardnerFocusCn_def (α β k δ m s : ℝ) : gardnerFocusCn α β k δ m s = fun t x ↦
    -(α / (2 * β) + s * Real.sqrt (6 / β) * k * Real.sqrt m * TauCeti.Real.jacobiCn (Real.sqrt m)
      (k * x + ((1 - 2 * m) * k ^ 2 + α ^ 2 / (4 * β)) * k * t + δ)) := by rfl

@[simp, grind =]
lemma gardnerFocusCn_apply (α β k δ m s t x : ℝ) : gardnerFocusCn α β k δ m s t x =
    -(α / (2 * β) + s * Real.sqrt (6 / β) * k * Real.sqrt m * TauCeti.Real.jacobiCn (Real.sqrt m)
      (k * x + ((1 - 2 * m) * k ^ 2 + α ^ 2 / (4 * β)) * k * t + δ)) := by rfl

/-- For $\beta > 0$, $0 \le m < 1$, and $s^2 = 1$, `gardnerFocusCn` solves focusing Gardner. -/
theorem isGardnerSolution_gardnerFocusCn {β m s : ℝ} (hβ : 0 < β) (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hs : s ^ 2 = 1) (α k δ : ℝ) : IsGardnerSolution α β (gardnerFocusCn α β k δ m s) := by
  have hκ_sq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0
  have hκ : Real.sqrt m ^ 2 < 1 := by rwa [hκ_sq]
  have hsq6 : Real.sqrt (6 / β) ^ 2 = 6 / β := Real.sq_sqrt (by positivity)
  rw [show gardnerFocusCn α β k δ m s = fun t x ↦
      -(α / (2 * β)) + (-s * Real.sqrt (6 / β) * k * Real.sqrt m) *
        TauCeti.Real.jacobiCn (Real.sqrt m)
          (k * x - (-(((1 - 2 * m) * k ^ 2 + α ^ 2 / (4 * β)) * k)) * t + δ) by
    funext t x; rw [gardnerFocusCn_apply,
      show k * x - (-(((1 - 2 * m) * k ^ 2 + α ^ 2 / (4 * β)) * k)) * t + δ =
        k * x + ((1 - 2 * m) * k ^ 2 + α ^ 2 / (4 * β)) * k * t + δ by ring]; ring]
  refine isGardnerSolution_traveling_poly2 (contDiff_jacobi_nat hκ 3).2.1
    (iteratedDeriv_two_jacobiCn hκ) (gardner_poly_shift hβ.ne' (by rw [hκ_sq]; ring) ?_)
  calc β * (-s * Real.sqrt (6 / β) * k * Real.sqrt m) ^ 2 + 3 * (-2 * Real.sqrt m ^ 2) * k ^ 2
      = β * (s ^ 2 * Real.sqrt (6 / β) ^ 2 * k ^ 2 * Real.sqrt m ^ 2) -
          6 * Real.sqrt m ^ 2 * k ^ 2 := by ring
    _ = 0 := by rw [hs, hsq6, hκ_sq]; field_simp [hβ.ne']; ring

/-- Spatial periodicity of `gardnerFocusCn` with period $4 K(\sqrt{m}) / k$ ($0 \le m < 1$,
$k \ne 0$). -/
theorem gardnerFocusCn_periodic {k m : ℝ} (hk : k ≠ 0) (hm0 : 0 ≤ m) (hm1 : m < 1)
    (α β δ s t : ℝ) :
    Function.Periodic (gardnerFocusCn α β k δ m s t)
      (4 * TauCeti.Real.legendreK (Real.sqrt m) / k) := by
  have hκ : Real.sqrt m ^ 2 < 1 := by rwa [Real.sq_sqrt hm0]
  intro x; simp only [gardnerFocusCn_apply]
  rw [show k * (x + 4 * TauCeti.Real.legendreK (Real.sqrt m) / k) +
      ((1 - 2 * m) * k ^ 2 + α ^ 2 / (4 * β)) * k * t + δ =
    (k * x + ((1 - 2 * m) * k ^ 2 + α ^ 2 / (4 * β)) * k * t + δ) +
      4 * TauCeti.Real.legendreK (Real.sqrt m) by field_simp [hk]; ring,
    TauCeti.Real.jacobiCn_periodic hκ]

/-- Pointwise degeneration of `gardnerFocusCn` to `gardnerFocusSech` as $m \to 1^-$. -/
theorem tendsto_gardnerFocusCn_nhdsLT_one (α β k δ s t x : ℝ) :
    Tendsto (fun m ↦ gardnerFocusCn α β k δ m s t x)
      (𝓝[<] 1) (𝓝 (gardnerFocusSech α β k δ s t x)) := by
  have hsqrt := tendsto_nhdsLT_of_continuous Real.continuous_sqrt 1 1 Real.sqrt_one
  have hθ := tendsto_nhdsLT_of_continuous
    (f := fun m : ℝ ↦ k * x + ((1 - 2 * m) * k ^ 2 + α ^ 2 / (4 * β)) * k * t + δ)
    (by fun_prop) 1 (k * x - (k ^ 2 - α ^ 2 / (4 * β)) * k * t + δ) (by ring)
  have hprod := (hsqrt.const_mul (s * Real.sqrt (6 / β) * k)).mul (tendsto_jacobiCn_sqrt_joint hθ)
  simpa [gardnerFocusCn_apply, gardnerFocusSech_apply, mul_assoc] using
    ((tendsto_const_nhds (x := α / (2 * β))).add hprod).neg

/-- General $\cosh$ solitary wave profile of the focusing Gardner equation with pedestal $U_0$:
$u(t, x) = U_0 - \frac{\alpha}{2\beta} +
\frac{3 k^2}{\beta(U_0 + \sqrt{U_0^2 + 3 k^2 / (2\beta)} \cosh\theta)}$, where
$\theta = k x - (k^2 + \beta U_0^2 - \frac{\alpha^2}{4\beta}) k t + \delta$. -/
noncomputable def gardnerCoshSolU0 (α β U₀ k δ t x : ℝ) : ℝ :=
  U₀ - α / (2 * β) + 3 * k ^ 2 / (β * (U₀ + Real.sqrt (U₀ ^ 2 + 3 * k ^ 2 / (2 * β)) *
    Real.cosh (k * x - (k ^ 2 + β * U₀ ^ 2 - α ^ 2 / (4 * β)) * k * t + δ)))

lemma gardnerCoshSolU0_def (α β U₀ k δ : ℝ) : gardnerCoshSolU0 α β U₀ k δ = fun t x ↦
    U₀ - α / (2 * β) + 3 * k ^ 2 / (β * (U₀ + Real.sqrt (U₀ ^ 2 + 3 * k ^ 2 / (2 * β)) *
      Real.cosh (k * x - (k ^ 2 + β * U₀ ^ 2 - α ^ 2 / (4 * β)) * k * t + δ))) := by rfl

@[simp, grind =]
lemma gardnerCoshSolU0_apply (α β U₀ k δ t x : ℝ) : gardnerCoshSolU0 α β U₀ k δ t x =
    U₀ - α / (2 * β) + 3 * k ^ 2 / (β * (U₀ + Real.sqrt (U₀ ^ 2 + 3 * k ^ 2 / (2 * β)) *
      Real.cosh (k * x - (k ^ 2 + β * U₀ ^ 2 - α ^ 2 / (4 * β)) * k * t + δ))) := by rfl

/-- Exact Galilean generation of `gardnerCoshSolU0` from `mkdvCoshSol β U₀ k δ 1`. -/
theorem gardnerCoshSolU0_eq_galileanToGardner (α β U₀ k δ : ℝ) :
    gardnerCoshSolU0 α β U₀ k δ = galileanToGardner α β (mkdvCoshSol β U₀ k δ 1) := by
  funext t x
  rw [gardnerCoshSolU0_apply, galileanToGardner_apply, mkdvCoshSol_apply, one_mul,
    show k * (x + α ^ 2 / (4 * β) * t) - (β * U₀ ^ 2 + k ^ 2) * k * t + δ =
      k * x - (k ^ 2 + β * U₀ ^ 2 - α ^ 2 / (4 * β)) * k * t + δ by ring]; ring

/-- For $\beta > 0$ and $k \ne 0$, `gardnerCoshSolU0 α β U₀ k δ` solves the focusing Gardner
equation for every $U_0, \alpha, \delta \in \mathbb{R}$. -/
theorem isGardnerSolution_gardnerCoshSolU0 {β k : ℝ} (hβ : 0 < β) (hk : k ≠ 0)
    (α U₀ δ : ℝ) : IsGardnerSolution α β (gardnerCoshSolU0 α β U₀ k δ) := by
  rw [gardnerCoshSolU0_eq_galileanToGardner]
  exact (isMKdVSolution_mkdvCoshSol_focus hβ hk U₀ δ).toGardner hβ.ne'
    ((contDiff_mkdvCoshSol_focus hβ hk U₀ δ).differentiable (by norm_num))

/-- Zero-background Gardner $\cosh$ / Grimshaw solitary wave profile
$u(t, x) = \frac{6 k^2}{\alpha(1 + \sqrt{1 + (6\beta / \alpha^2) k^2} \cosh(k x - k^3 t + \delta))}$
for the Gardner equation $u_t + \alpha u u_x + \beta u^2 u_x + u_{3x} = 0$. -/
noncomputable def gardnerCoshSol (α β k δ t x : ℝ) : ℝ :=
  6 * k ^ 2 / (α * (1 + Real.sqrt (1 + 6 * β / α ^ 2 * k ^ 2) * Real.cosh (k * x - k ^ 3 * t + δ)))

lemma gardnerCoshSol_def (α β k δ : ℝ) : gardnerCoshSol α β k δ = fun t x ↦ 6 * k ^ 2 /
    (α * (1 + Real.sqrt (1 + 6 * β / α ^ 2 * k ^ 2) * Real.cosh (k * x - k ^ 3 * t + δ))) := by rfl

@[simp, grind =]
lemma gardnerCoshSol_apply (α β k δ t x : ℝ) : gardnerCoshSol α β k δ t x = 6 * k ^ 2 /
    (α * (1 + Real.sqrt (1 + 6 * β / α ^ 2 * k ^ 2) * Real.cosh (k * x - k ^ 3 * t + δ))) := by rfl

/-- Specializing `gardnerCoshSolU0` to $U_0 = \alpha / (2\beta)$ ($\alpha > 0$, $\beta > 0$)
recovers `gardnerCoshSol`. -/
theorem gardnerCoshSolU0_eq_gardnerCoshSol {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k δ t x : ℝ) :
    gardnerCoshSolU0 α β (α / (2 * β)) k δ t x = gardnerCoshSol α β k δ t x := by
  have hphase : k * x - (k ^ 2 + β * (α / (2 * β)) ^ 2 - α ^ 2 / (4 * β)) * k * t + δ =
      k * x - k ^ 3 * t + δ := by field_simp [hβ.ne']; ring
  have hsqrt : Real.sqrt ((α / (2 * β)) ^ 2 + 3 * k ^ 2 / (2 * β)) =
      (α / (2 * β)) * Real.sqrt (1 + 6 * β / α ^ 2 * k ^ 2) := by
    rw [show (α / (2 * β)) ^ 2 + 3 * k ^ 2 / (2 * β) =
        (α / (2 * β)) ^ 2 * (1 + 6 * β / α ^ 2 * k ^ 2) by field_simp [hα.ne', hβ.ne']; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hc := Real.cosh_pos (k * x - k ^ 3 * t + δ)
  have hden1 : 0 < 1 + Real.sqrt (1 + 6 * β / α ^ 2 * k ^ 2) * Real.cosh (k * x - k ^ 3 * t + δ) :=
    by positivity
  rw [gardnerCoshSolU0_apply, gardnerCoshSol_apply, sub_self, zero_add, hphase, hsqrt]
  field_simp [hα.ne', hβ.ne', hden1.ne']; ring

/-- Unified solution theorem for `gardnerCoshSol` across focusing ($\beta > 0$), KdV ($\beta = 0$),
and defocusing ($\beta < 0$) regimes whenever $\alpha \ne 0$ and
$0 \le 1 + \frac{6\beta}{\alpha^2} k^2$. -/
theorem isGardnerSolution_gardnerCoshSol {α β k : ℝ} (hα : α ≠ 0)
    (hrad : 0 ≤ 1 + 6 * β / α ^ 2 * k ^ 2) (δ : ℝ) :
    IsGardnerSolution α β (gardnerCoshSol α β k δ) := by
  set R := Real.sqrt (1 + 6 * β / α ^ 2 * k ^ 2)
  have hR_sq : R ^ 2 = 1 + 6 * β / α ^ 2 * k ^ 2 := Real.sq_sqrt hrad
  have hden : ∀ θ : ℝ, 1 + R * Real.cosh θ ≠ 0 := fun θ ↦ by
    have hc := Real.cosh_pos θ; exact (by positivity : 0 < 1 + R * Real.cosh θ).ne'
  rw [show gardnerCoshSol α β k δ = fun t x ↦
      0 + (6 * k ^ 2 / α) * (1 + R * Real.cosh (k * x - k ^ 3 * t + δ))⁻¹ by
    funext t x; rw [gardnerCoshSol_apply, zero_add, div_mul_eq_div_div, div_eq_mul_inv]]
  refine isGardnerSolution_traveling_poly2 (contDiff_inv_affine_cosh hden)
    (iteratedDeriv_two_inv_affine_cosh hden) fun z ↦ ?_
  rw [hR_sq]; field_simp [hα]; ring

/-- For $\alpha \ne 0$ and $\beta \ge 0$, `gardnerCoshSol α β k δ` solves the Gardner equation for
all wave numbers $k \in \mathbb{R}$. -/
theorem isGardnerSolution_gardnerCoshSol_focus {α β : ℝ} (hα : α ≠ 0) (hβ : 0 ≤ β) (k δ : ℝ) :
    IsGardnerSolution α β (gardnerCoshSol α β k δ) :=
  isGardnerSolution_gardnerCoshSol hα (by positivity) δ

/-- Spatial decay of `gardnerCoshSol` to $0$ as $x \to +\infty$ when $k \ne 0$ and
$0 < 1 + \frac{6\beta}{\alpha^2} k^2$. -/
theorem tendsto_gardnerCoshSol_atTop {α β k : ℝ} (hk : k ≠ 0)
    (hrad : 0 < 1 + 6 * β / α ^ 2 * k ^ 2) (δ t : ℝ) :
    Tendsto (fun x ↦ gardnerCoshSol α β k δ t x) atTop (𝓝 0) := by
  have hR : Real.sqrt (1 + 6 * β / α ^ 2 * k ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  have hinv := tendsto_inv_affine_cosh_atTop hk hR 1 (-(k ^ 3 * t) + δ)
  rw [show (fun x ↦ gardnerCoshSol α β k δ t x) = fun x ↦ (6 * k ^ 2 / α) *
      (1 + Real.sqrt (1 + 6 * β / α ^ 2 * k ^ 2) * Real.cosh (k * x - k ^ 3 * t + δ))⁻¹ by
    funext x; rw [gardnerCoshSol_apply, div_mul_eq_div_div, div_eq_mul_inv]]
  simpa [sub_eq_add_neg, add_assoc] using hinv.const_mul (6 * k ^ 2 / α)

/-- Spatial decay of `gardnerCoshSol` to $0$ as $x \to -\infty$ when $k \ne 0$ and
$0 < 1 + \frac{6\beta}{\alpha^2} k^2$. -/
theorem tendsto_gardnerCoshSol_atBot {α β k : ℝ} (hk : k ≠ 0)
    (hrad : 0 < 1 + 6 * β / α ^ 2 * k ^ 2) (δ t : ℝ) :
    Tendsto (fun x ↦ gardnerCoshSol α β k δ t x) atBot (𝓝 0) := by
  refine tendsto_atBot_of_neg ?_
  have heq : (fun x ↦ gardnerCoshSol α β k δ t (-x)) =
      fun x ↦ gardnerCoshSol α β (-k) δ (-t) x := by
    funext x; simp only [gardnerCoshSol_apply, neg_sq]
    rw [show k * -x - k ^ 3 * t + δ = -k * x - (-k) ^ 3 * -t + δ by ring]
  rw [heq]; exact tendsto_gardnerCoshSol_atTop (neg_ne_zero.mpr hk) (by rwa [neg_sq]) δ (-t)

end FocusingGardner

/-! ### 4. Defocusing Gardner solutions, table-top limit, and kink–antikink pair (Section 13) -/

section DefocusingGardner

/-- Defocusing Gardner $\tanh$ shock/kink wave profile
$u(t, x) = -\left(\frac{\alpha}{2\beta} + s \sqrt{-\frac{6}{\beta}} k \, \tanh\theta\right)$ with
$\theta = k x + (2 k^2 + \frac{\alpha^2}{4\beta}) k t + \delta$ for $\beta < 0$. -/
noncomputable def gardnerDefocusTanh (α β k δ s t x : ℝ) : ℝ :=
  -(α / (2 * β) + s * Real.sqrt (-6 / β) * k *
    Real.tanh (k * x + (2 * k ^ 2 + α ^ 2 / (4 * β)) * k * t + δ))

lemma gardnerDefocusTanh_def (α β k δ s : ℝ) : gardnerDefocusTanh α β k δ s = fun t x ↦
    -(α / (2 * β) + s * Real.sqrt (-6 / β) * k *
      Real.tanh (k * x + (2 * k ^ 2 + α ^ 2 / (4 * β)) * k * t + δ)) := by rfl

@[simp, grind =]
lemma gardnerDefocusTanh_apply (α β k δ s t x : ℝ) : gardnerDefocusTanh α β k δ s t x =
    -(α / (2 * β) + s * Real.sqrt (-6 / β) * k *
      Real.tanh (k * x + (2 * k ^ 2 + α ^ 2 / (4 * β)) * k * t + δ)) := by rfl

/-- For $\beta < 0$ and $s^2 = 1$, `gardnerDefocusTanh α β k δ s` solves the defocusing Gardner
equation. -/
theorem isGardnerSolution_gardnerDefocusTanh {β s : ℝ} (hβ : β < 0) (hs : s ^ 2 = 1)
    (α k δ : ℝ) : IsGardnerSolution α β (gardnerDefocusTanh α β k δ s) := by
  have hsq6 : Real.sqrt (-6 / β) ^ 2 = -6 / β :=
    Real.sq_sqrt (div_nonneg_of_nonpos (by norm_num) hβ.le)
  rw [show gardnerDefocusTanh α β k δ s = fun t x ↦
      -(α / (2 * β)) + (-s * Real.sqrt (-6 / β) * k) *
        Real.tanh (k * x - (-((2 * k ^ 2 + α ^ 2 / (4 * β)) * k)) * t + δ) by
    funext t x; rw [gardnerDefocusTanh_apply,
      show k * x - (-((2 * k ^ 2 + α ^ 2 / (4 * β)) * k)) * t + δ =
        k * x + (2 * k ^ 2 + α ^ 2 / (4 * β)) * k * t + δ by ring]; ring]
  refine isGardnerSolution_traveling_poly2 Real.contDiff_tanh iteratedDeriv_two_tanh
    (gardner_poly_shift hβ.ne (by ring) ?_)
  calc β * (-s * Real.sqrt (-6 / β) * k) ^ 2 + 3 * 2 * k ^ 2
      = β * (s ^ 2 * Real.sqrt (-6 / β) ^ 2 * k ^ 2) + 6 * k ^ 2 := by ring
    _ = 0 := by rw [hs, hsq6]; field_simp [hβ.ne]; ring

/-- Defocusing Gardner Jacobi elliptic $\mathrm{sn}$ periodic wave profile
$u(t, x) = -\left(\frac{\alpha}{2\beta} + s \sqrt{-\frac{6}{\beta}} k \sqrt{m} \,
\mathrm{sn}(\theta; m)\right)$ with
$\theta = k x + ((1 + m) k^2 + \frac{\alpha^2}{4\beta}) k t + \delta$ for $\beta < 0$. -/
noncomputable def gardnerDefocusSn (α β k δ m s t x : ℝ) : ℝ :=
  -(α / (2 * β) + s * Real.sqrt (-6 / β) * k * Real.sqrt m *
    TauCeti.Real.jacobiSn (Real.sqrt m)
      (k * x + ((1 + m) * k ^ 2 + α ^ 2 / (4 * β)) * k * t + δ))

lemma gardnerDefocusSn_def (α β k δ m s : ℝ) : gardnerDefocusSn α β k δ m s = fun t x ↦
    -(α / (2 * β) + s * Real.sqrt (-6 / β) * k * Real.sqrt m * TauCeti.Real.jacobiSn (Real.sqrt m)
      (k * x + ((1 + m) * k ^ 2 + α ^ 2 / (4 * β)) * k * t + δ)) := by rfl

@[simp, grind =]
lemma gardnerDefocusSn_apply (α β k δ m s t x : ℝ) : gardnerDefocusSn α β k δ m s t x =
    -(α / (2 * β) + s * Real.sqrt (-6 / β) * k * Real.sqrt m * TauCeti.Real.jacobiSn (Real.sqrt m)
      (k * x + ((1 + m) * k ^ 2 + α ^ 2 / (4 * β)) * k * t + δ)) := by rfl

/-- For $\beta < 0$, $0 \le m < 1$, and $s^2 = 1$, `gardnerDefocusSn α β k δ m s` solves the
defocusing Gardner equation. -/
theorem isGardnerSolution_gardnerDefocusSn {β m s : ℝ} (hβ : β < 0) (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hs : s ^ 2 = 1) (α k δ : ℝ) : IsGardnerSolution α β (gardnerDefocusSn α β k δ m s) := by
  have hκ_sq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0
  have hκ : Real.sqrt m ^ 2 < 1 := by rwa [hκ_sq]
  have hsq6 : Real.sqrt (-6 / β) ^ 2 = -6 / β :=
    Real.sq_sqrt (div_nonneg_of_nonpos (by norm_num) hβ.le)
  rw [show gardnerDefocusSn α β k δ m s = fun t x ↦
      -(α / (2 * β)) + (-s * Real.sqrt (-6 / β) * k * Real.sqrt m) *
        TauCeti.Real.jacobiSn (Real.sqrt m)
          (k * x - (-(((1 + m) * k ^ 2 + α ^ 2 / (4 * β)) * k)) * t + δ) by
    funext t x; rw [gardnerDefocusSn_apply,
      show k * x - (-(((1 + m) * k ^ 2 + α ^ 2 / (4 * β)) * k)) * t + δ =
        k * x + ((1 + m) * k ^ 2 + α ^ 2 / (4 * β)) * k * t + δ by ring]; ring]
  refine isGardnerSolution_traveling_poly2 (contDiff_jacobi_nat hκ 3).1
    (iteratedDeriv_two_jacobiSn hκ) (gardner_poly_shift hβ.ne (by rw [hκ_sq]; ring) ?_)
  calc β * (-s * Real.sqrt (-6 / β) * k * Real.sqrt m) ^ 2 + 3 * (2 * Real.sqrt m ^ 2) * k ^ 2
      = β * (s ^ 2 * Real.sqrt (-6 / β) ^ 2 * k ^ 2 * Real.sqrt m ^ 2) +
          6 * Real.sqrt m ^ 2 * k ^ 2 := by ring
    _ = 0 := by rw [hs, hsq6, hκ_sq]; field_simp [hβ.ne]; ring

/-- Spatial periodicity of `gardnerDefocusSn` with period $4 K(\sqrt{m}) / k$ ($0 \le m < 1$,
$k \ne 0$). -/
theorem gardnerDefocusSn_periodic {k m : ℝ} (hk : k ≠ 0) (hm0 : 0 ≤ m) (hm1 : m < 1)
    (α β δ s t : ℝ) :
    Function.Periodic (gardnerDefocusSn α β k δ m s t)
      (4 * TauCeti.Real.legendreK (Real.sqrt m) / k) := by
  have hκ : Real.sqrt m ^ 2 < 1 := by rwa [Real.sq_sqrt hm0]
  intro x; simp only [gardnerDefocusSn_apply]
  rw [show k * (x + 4 * TauCeti.Real.legendreK (Real.sqrt m) / k) +
      ((1 + m) * k ^ 2 + α ^ 2 / (4 * β)) * k * t + δ =
    (k * x + ((1 + m) * k ^ 2 + α ^ 2 / (4 * β)) * k * t + δ) +
      4 * TauCeti.Real.legendreK (Real.sqrt m) by field_simp [hk]; ring,
    TauCeti.Real.jacobiSn_periodic hκ]

/-- Pointwise degeneration of `gardnerDefocusSn` to `gardnerDefocusTanh` as $m \to 1^-$. -/
theorem tendsto_gardnerDefocusSn_nhdsLT_one (α β k δ s t x : ℝ) :
    Tendsto (fun m ↦ gardnerDefocusSn α β k δ m s t x)
      (𝓝[<] 1) (𝓝 (gardnerDefocusTanh α β k δ s t x)) := by
  have hsqrt := tendsto_nhdsLT_of_continuous Real.continuous_sqrt 1 1 Real.sqrt_one
  have hθ := tendsto_nhdsLT_of_continuous
    (f := fun m : ℝ ↦ k * x + ((1 + m) * k ^ 2 + α ^ 2 / (4 * β)) * k * t + δ)
    (by fun_prop) 1 (k * x + (2 * k ^ 2 + α ^ 2 / (4 * β)) * k * t + δ) (by ring)
  have hprod := (hsqrt.const_mul (s * Real.sqrt (-6 / β) * k)).mul (tendsto_jacobiSn_sqrt_joint hθ)
  simpa [gardnerDefocusSn_apply, gardnerDefocusTanh_apply, mul_assoc] using
    ((tendsto_const_nhds (x := α / (2 * β))).add hprod).neg

/-- Critical wave speed $V_{\mathrm{crit}} = \frac{\alpha^2}{6|\beta|}$ bounding the speed $V = k^2$
of the zero-background $\cosh$ solitary wave in the defocusing Gardner equation ($\beta < 0$). -/
noncomputable def gardnerCriticalSpeed (α β : ℝ) : ℝ := α ^ 2 / (6 * |β|)

lemma gardnerCriticalSpeed_def (α β : ℝ) : gardnerCriticalSpeed α β = α ^ 2 / (6 * |β|) := by rfl

/-- For $\alpha \ne 0$ and $\beta < 0$, the radicand $1 + \frac{6\beta}{\alpha^2} k^2$ of
`gardnerCoshSol` is strictly positive if and only if $k^2 < V_{\mathrm{crit}}$. -/
theorem gardner_radicand_pos_iff_lt_criticalSpeed {α β : ℝ} (hα : α ≠ 0) (hβ : β < 0) (k : ℝ) :
    0 < 1 + 6 * β / α ^ 2 * k ^ 2 ↔ k ^ 2 < gardnerCriticalSpeed α β := by
  rw [gardnerCriticalSpeed_def, abs_of_neg hβ, lt_div_iff₀ (by linarith : 0 < 6 * (-β))]
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have heq : 6 * β / α ^ 2 * k ^ 2 = -(6 * (-β) / α ^ 2 * k ^ 2) := by ring
  constructor <;> intro h
  · have h1 := mul_lt_mul_of_pos_right (by linarith : 6 * (-β) / α ^ 2 * k ^ 2 < 1) hα2
    have hsimp : (6 * (-β) / α ^ 2 * k ^ 2) * α ^ 2 = k ^ 2 * (6 * (-β)) := by
      field_simp [hα2.ne']
    linarith
  · have hdiv : 6 * (-β) / α ^ 2 * k ^ 2 < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one hα2]; linarith
    linarith

/-- For $\alpha \ne 0$ and $\beta < 0$, the radicand $1 + \frac{6\beta}{\alpha^2} k^2$ vanishes if
and only if $k^2 = V_{\mathrm{crit}}$. -/
theorem gardner_radicand_eq_zero_iff_eq_criticalSpeed {α β : ℝ} (hα : α ≠ 0) (hβ : β < 0)
    (k : ℝ) : 1 + 6 * β / α ^ 2 * k ^ 2 = 0 ↔ k ^ 2 = gardnerCriticalSpeed α β := by
  rw [gardnerCriticalSpeed_def, abs_of_neg hβ]
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα; have hb : β ≠ 0 := hβ.ne
  constructor <;> intro h <;> (field_simp [hα2, hb] at h ⊢; linarith)

/-- At $k = 2$ with $\beta < 0$, $2^2 < V_{\mathrm{crit}}$ iff $|\beta| < \alpha^2 / 24$. -/
theorem gardner_criticalSpeed_k_two_iff {α β : ℝ} (hβ : β < 0) :
    (2 : ℝ) ^ 2 < gardnerCriticalSpeed α β ↔ |β| < α ^ 2 / 24 := by
  have habs : 0 < |β| := abs_pos.mpr hβ.ne
  rw [gardnerCriticalSpeed_def, lt_div_iff₀ (by positivity), lt_div_iff₀ (by norm_num)]
  constructor <;> intro h <;> linarith

/-- Subcritical defocusing Gardner $\cosh$ solitary wave theorem ($k^2 < V_{\mathrm{crit}}$). -/
theorem isGardnerSolution_gardnerCoshSol_defocus {α β k : ℝ} (hα : α ≠ 0) (hβ : β < 0)
    (hk : k ^ 2 < gardnerCriticalSpeed α β) (δ : ℝ) :
    IsGardnerSolution α β (gardnerCoshSol α β k δ) :=
  isGardnerSolution_gardnerCoshSol hα
    ((gardner_radicand_pos_iff_lt_criticalSpeed hα hβ k).mpr hk).le δ

/-- Specialized defocusing Gardner table-top solitary wave profile ($\alpha = 6$, $\beta = -6$,
$\delta = 0$): $u(t, x) = \frac{k^2}{1 + \sqrt{1 - k^2} \cosh(k x - k^3 t)}$. -/
noncomputable def gardnerTableTopSol (k t x : ℝ) : ℝ :=
  k ^ 2 / (1 + Real.sqrt (1 - k ^ 2) * Real.cosh (k * x - k ^ 3 * t))

lemma gardnerTableTopSol_def (k : ℝ) : gardnerTableTopSol k =
    fun t x ↦ k ^ 2 / (1 + Real.sqrt (1 - k ^ 2) * Real.cosh (k * x - k ^ 3 * t)) := by rfl

@[simp, grind =]
lemma gardnerTableTopSol_apply (k t x : ℝ) : gardnerTableTopSol k t x =
    k ^ 2 / (1 + Real.sqrt (1 - k ^ 2) * Real.cosh (k * x - k ^ 3 * t)) := by rfl

/-- Exact identification of `gardnerTableTopSol k` with `gardnerCoshSol 6 (-6) k 0`. -/
theorem gardnerTableTopSol_eq_gardnerCoshSol (k t x : ℝ) :
    gardnerTableTopSol k t x = gardnerCoshSol 6 (-6) k 0 t x := by
  rw [gardnerTableTopSol_apply, gardnerCoshSol_apply, add_zero,
    show 1 + 6 * (-6 : ℝ) / 6 ^ 2 * k ^ 2 = 1 - k ^ 2 by ring]
  have hc := Real.cosh_pos (k * x - k ^ 3 * t)
  have hden : 1 + Real.sqrt (1 - k ^ 2) * Real.cosh (k * x - k ^ 3 * t) ≠ 0 :=
    (by positivity : 0 < 1 + Real.sqrt (1 - k ^ 2) * Real.cosh (k * x - k ^ 3 * t)).ne'
  field_simp [hden]

/-- For $|k| \le 1$, `gardnerTableTopSol k` solves `IsGardnerSolution 6 (-6)`. -/
theorem isGardnerSolution_gardnerTableTopSol {k : ℝ} (hk : |k| ≤ 1) :
    IsGardnerSolution 6 (-6) (gardnerTableTopSol k) := by
  rw [show gardnerTableTopSol k = gardnerCoshSol 6 (-6) k 0 from
    funext fun t ↦ funext fun x ↦ gardnerTableTopSol_eq_gardnerCoshSol k t x]
  obtain ⟨hk1, hk2⟩ := abs_le.mp hk
  exact isGardnerSolution_gardnerCoshSol (by norm_num) (by nlinarith) 0

/-- Critical flat-top limit at $t = 0$: `gardnerTableTopSol k 0 x → 1` as $k \to 1^-$. -/
theorem tendsto_gardnerTableTopSol_nhdsLT_one (x : ℝ) :
    Tendsto (fun k ↦ gardnerTableTopSol k 0 x) (𝓝[<] 1) (𝓝 1) := by
  have hden : Continuous (fun k : ℝ ↦ 1 + Real.sqrt (1 - k ^ 2) * Real.cosh (k * x - k ^ 3 * 0)) :=
    by fun_prop
  have hcont : ContinuousAt (fun k ↦ gardnerTableTopSol k 0 x) 1 :=
    (continuous_pow 2).continuousAt.div hden.continuousAt (by simp)
  simpa [gardnerTableTopSol_apply] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))

/-- Pelinovsky–Slyunyaev kink–antikink superposition approximation to `gardnerTableTopSol`:
$u(t, x) = \frac{1}{2}\left(\tanh\left(\frac{k}{2}(x - k^2 t + \Delta)\right) -
\tanh\left(\frac{k}{2}(x - k^2 t - \Delta)\right)\right)$ with
$\Delta = \frac{2}{k} \mathrm{artanh}(1 - \sqrt{1 - k^2})$. -/
noncomputable def gardnerKinkAntikink (k t x : ℝ) : ℝ :=
  (1 / 2) *
    (Real.tanh ((k / 2) * (x - k ^ 2 * t + (2 / k) * Real.artanh (1 - Real.sqrt (1 - k ^ 2)))) -
      Real.tanh ((k / 2) * (x - k ^ 2 * t - (2 / k) * Real.artanh (1 - Real.sqrt (1 - k ^ 2)))))

lemma gardnerKinkAntikink_def (k : ℝ) : gardnerKinkAntikink k = fun t x ↦ (1 / 2) *
    (Real.tanh ((k / 2) * (x - k ^ 2 * t + (2 / k) * Real.artanh (1 - Real.sqrt (1 - k ^ 2)))) -
      Real.tanh
        ((k / 2) * (x - k ^ 2 * t - (2 / k) * Real.artanh (1 - Real.sqrt (1 - k ^ 2))))) := by rfl

@[simp, grind =]
lemma gardnerKinkAntikink_apply (k t x : ℝ) : gardnerKinkAntikink k t x = (1 / 2) *
    (Real.tanh ((k / 2) * (x - k ^ 2 * t + (2 / k) * Real.artanh (1 - Real.sqrt (1 - k ^ 2)))) -
      Real.tanh
        ((k / 2) * (x - k ^ 2 * t - (2 / k) * Real.artanh (1 - Real.sqrt (1 - k ^ 2))))) := by rfl

/-- Peak value of `gardnerTableTopSol` along the crest $x = k^2 t$ for $|k| \le 1$. -/
theorem gardnerTableTopSol_peak {k : ℝ} (hk : |k| ≤ 1) (t : ℝ) :
    gardnerTableTopSol k t (k ^ 2 * t) = 1 - Real.sqrt (1 - k ^ 2) := by
  obtain ⟨hk1, hk2⟩ := abs_le.mp hk
  have hden : 1 + Real.sqrt (1 - k ^ 2) ≠ 0 := by positivity
  rw [gardnerTableTopSol_apply, show k * (k ^ 2 * t) - k ^ 3 * t = 0 by ring, Real.cosh_zero,
    mul_one, div_eq_iff hden]
  linear_combination Real.sq_sqrt (by nlinarith : 0 ≤ 1 - k ^ 2)

/-- Peak value of `gardnerKinkAntikink` along the crest $x = k^2 t$ for $0 < k < 1$. -/
theorem gardnerKinkAntikink_peak {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (t : ℝ) :
    gardnerKinkAntikink k t (k ^ 2 * t) = 1 - Real.sqrt (1 - k ^ 2) := by
  have hr0 : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hr1 : Real.sqrt (1 - k ^ 2) < 1 :=
    (Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)).trans_eq Real.sqrt_one
  rw [gardnerKinkAntikink_apply,
    show (k / 2) * (k ^ 2 * t - k ^ 2 * t + (2 / k) * Real.artanh (1 - Real.sqrt (1 - k ^ 2))) =
      Real.artanh (1 - Real.sqrt (1 - k ^ 2)) by field_simp [hk0.ne']; ring,
    show (k / 2) * (k ^ 2 * t - k ^ 2 * t - (2 / k) * Real.artanh (1 - Real.sqrt (1 - k ^ 2))) =
      -Real.artanh (1 - Real.sqrt (1 - k ^ 2)) by field_simp [hk0.ne']; ring,
    Real.tanh_neg, Real.tanh_artanh ⟨by linarith, by linarith⟩]; ring

/-- Exact crest agreement between `gardnerKinkAntikink` and `gardnerTableTopSol` at $x = k^2 t$ for
$0 < k < 1$. -/
theorem gardnerKinkAntikink_eq_gardnerTableTopSol_peak {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (t : ℝ) : gardnerKinkAntikink k t (k ^ 2 * t) = gardnerTableTopSol k t (k ^ 2 * t) := by
  rw [gardnerKinkAntikink_peak hk0 hk1 t,
    gardnerTableTopSol_peak (abs_le.mpr ⟨by linarith, hk1.le⟩) t]

/-- Spatial decay of `gardnerKinkAntikink` to $0$ as $x \to +\infty$ for $0 < k < 1$. -/
theorem tendsto_gardnerKinkAntikink_atTop {k : ℝ} (hk : 0 < k) (hk1 : k < 1) (t : ℝ) :
    Tendsto (fun x ↦ gardnerKinkAntikink k t x) atTop (𝓝 0) := by
  have hrad : 0 < 1 - k ^ 2 := by nlinarith
  set b := (2 / k) * Real.artanh (1 - Real.sqrt (1 - k ^ 2))
  have hk2 : 0 < k / 2 := by positivity
  have h1 : Tendsto (fun x ↦ Real.tanh ((k / 2) * x + (k / 2) * (-k ^ 2 * t + b))) atTop (𝓝 1) :=
    Real.tendsto_tanh_atTop.comp ((tendsto_id.const_mul_atTop hk2).atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun x ↦ Real.tanh ((k / 2) * x + (k / 2) * (-k ^ 2 * t - b))) atTop (𝓝 1) :=
    Real.tendsto_tanh_atTop.comp ((tendsto_id.const_mul_atTop hk2).atTop_add tendsto_const_nhds)
  rw [show (fun x ↦ gardnerKinkAntikink k t x) = fun x ↦ (1 / 2) *
      (Real.tanh ((k / 2) * x + (k / 2) * (-k ^ 2 * t + b)) -
        Real.tanh ((k / 2) * x + (k / 2) * (-k ^ 2 * t - b))) by
    funext x; rw [gardnerKinkAntikink_apply]; congr 2 <;> congr 1 <;> (dsimp only [b]; ring)]
  simpa only [sub_self, mul_zero] using (h1.sub h2).const_mul ((1 : ℝ) / 2)

/-- Spatial decay of `gardnerKinkAntikink` to $0$ as $x \to -\infty$ for $0 < k < 1$. -/
theorem tendsto_gardnerKinkAntikink_atBot {k : ℝ} (hk : 0 < k) (hk1 : k < 1) (t : ℝ) :
    Tendsto (fun x ↦ gardnerKinkAntikink k t x) atBot (𝓝 0) := by
  refine tendsto_atBot_of_neg ?_
  have heq : (fun x ↦ gardnerKinkAntikink k t (-x)) = fun x ↦ gardnerKinkAntikink k (-t) x := by
    funext x; simp only [gardnerKinkAntikink_apply]
    set b := (2 / k) * Real.artanh (1 - Real.sqrt (1 - k ^ 2))
    rw [show (k / 2) * (-x - k ^ 2 * t + b) = -((k / 2) * (x - k ^ 2 * (-t) - b)) by ring,
      show (k / 2) * (-x - k ^ 2 * t - b) = -((k / 2) * (x - k ^ 2 * (-t) + b)) by ring,
      Real.tanh_neg, Real.tanh_neg]; ring
  rw [heq]; exact tendsto_gardnerKinkAntikink_atTop hk hk1 (-t)

/-- Everywhere off the crest $x = k^2 t$ (for $0 < k < 1$), `gardnerKinkAntikink` lies strictly
below the exact table-top wave `gardnerTableTopSol`. -/
theorem gardnerKinkAntikink_lt_gardnerTableTopSol {k x : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (t : ℝ)
    (hx : x ≠ k ^ 2 * t) : gardnerKinkAntikink k t x < gardnerTableTopSol k t x := by
  set r := Real.sqrt (1 - k ^ 2)
  have hr_sq : r ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (by nlinarith)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have hr1 : r < 1 := (Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)).trans_eq Real.sqrt_one
  set a := 1 - r
  have ha0 : 0 < a := by dsimp only [a]; linarith
  have ha1 : a < 1 := by dsimp only [a]; linarith
  set α₀ := Real.artanh a
  have htanh_a : Real.tanh α₀ = a := Real.tanh_artanh ⟨by linarith, ha1⟩
  set y := (k / 2) * (x - k ^ 2 * t)
  have hy_ne : y ≠ 0 := mul_ne_zero (div_ne_zero hk0.ne' two_ne_zero) (sub_ne_zero.mpr hx)
  set τ := Real.tanh y
  have hτ_ne : τ ≠ 0 := by simpa only [Real.tanh_zero] using Real.tanh_strictMono.injective.ne hy_ne
  have h1_sub_τ : 1 - τ ^ 2 = 1 / Real.cosh y ^ 2 := Real.one_sub_tanh_sq y
  have h1_sub_τ_pos : 0 < 1 - τ ^ 2 := by rw [h1_sub_τ]; positivity
  have hden_ka_pos : 0 < 1 - a ^ 2 * τ ^ 2 := by nlinarith [sq_nonneg τ]
  have hd_pm : (1 + τ * a) * (1 - τ * a) ≠ 0 := by
    rw [show (1 + τ * a) * (1 - τ * a) = 1 - a ^ 2 * τ ^ 2 by ring]; exact hden_ka_pos.ne'
  obtain ⟨hd_plus, hd_minus⟩ := mul_ne_zero_iff.mp hd_pm
  have hka_eq : gardnerKinkAntikink k t x = a * (1 - τ ^ 2) / (1 - a ^ 2 * τ ^ 2) := by
    have hp1 : (k / 2) * (x - k ^ 2 * t + (2 / k) * α₀) = y + α₀ := by
      dsimp only [y]; field_simp [hk0.ne']
    have hp2 : (k / 2) * (x - k ^ 2 * t - (2 / k) * α₀) = y + (-α₀) := by
      dsimp only [y]; field_simp [hk0.ne']; ring
    rw [gardnerKinkAntikink_apply, show Real.artanh (1 - Real.sqrt (1 - k ^ 2)) = α₀ from rfl,
      hp1, hp2, Real.tanh_add, Real.tanh_add, Real.tanh_neg, htanh_a,
      show 1 + Real.tanh y * -a = 1 - Real.tanh y * a by ring,
      show Real.tanh y + -a = Real.tanh y - a by ring]
    change (1 / 2) * ((τ + a) / (1 + τ * a) - (τ - a) / (1 - τ * a)) = _
    rw [div_sub_div _ _ hd_plus hd_minus, ← mul_div_assoc, one_div_mul_eq_div, div_div,
      div_eq_div_iff (mul_ne_zero two_ne_zero (mul_ne_zero hd_plus hd_minus)) hden_ka_pos.ne']
    ring
  have hcosh_2y : Real.cosh (k * x - k ^ 3 * t) = (1 + τ ^ 2) / (1 - τ ^ 2) := by
    have hc_ne : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
    rw [show k * x - k ^ 3 * t = y + y by dsimp only [y]; ring, Real.cosh_add,
      eq_div_iff h1_sub_τ_pos.ne', h1_sub_τ]
    dsimp only [τ]; rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc_ne]
  have hden_tt_pos : 0 < (1 + r) - (1 - r) * τ ^ 2 := by
    have h1r : 0 < 1 - r := by linarith
    rw [show (1 + r) - (1 - r) * τ ^ 2 = (1 - r) * (1 - τ ^ 2) + 2 * r by ring]; positivity
  have htt_eq : gardnerTableTopSol k t x =
      (1 - r ^ 2) * (1 - τ ^ 2) / ((1 + r) - (1 - r) * τ ^ 2) := by
    rw [gardnerTableTopSol_apply, show Real.sqrt (1 - k ^ 2) = r from rfl, hcosh_2y,
      show k ^ 2 = 1 - r ^ 2 by linarith [hr_sq],
      show 1 + r * ((1 + τ ^ 2) / (1 - τ ^ 2)) = ((1 + r) - (1 - r) * τ ^ 2) / (1 - τ ^ 2) by
        rw [← mul_div_assoc, one_add_div h1_sub_τ_pos.ne']; congr 1; ring, div_div_eq_mul_div]
  have hdiff : gardnerTableTopSol k t x - gardnerKinkAntikink k t x =
      r ^ 2 * (1 - r) ^ 2 * τ ^ 2 * (1 - τ ^ 2) /
        ((1 - (1 - r) ^ 2 * τ ^ 2) * ((1 + r) - (1 - r) * τ ^ 2)) := by
    rw [htt_eq, hka_eq]; dsimp only [a] at hden_ka_pos ⊢
    rw [div_sub_div _ _ hden_tt_pos.ne' hden_ka_pos.ne',
      div_eq_div_iff (mul_ne_zero hden_tt_pos.ne' hden_ka_pos.ne')
        (mul_ne_zero hden_ka_pos.ne' hden_tt_pos.ne')]; ring
  have h1r_ne : 1 - r ≠ 0 := by linarith
  dsimp only [a] at hden_ka_pos
  rw [← sub_pos, hdiff]; positivity

/-- Analytic non-equality between `gardnerKinkAntikink` and `gardnerTableTopSol` at $k = 1 / 2$. -/
theorem exists_gardnerKinkAntikink_ne_gardnerTableTopSol :
    ∃ x : ℝ, gardnerKinkAntikink (1 / 2) 0 x ≠ gardnerTableTopSol (1 / 2) 0 x :=
  ⟨1, (gardnerKinkAntikink_lt_gardnerTableTopSol (by norm_num) (by norm_num) 0 (by norm_num)).ne⟩

end DefocusingGardner

/-! ### 5. Scaling homogeneity covariance of Gardner wave families (Section 13) -/

section ScalingHomogeneity

/-- Scaling homogeneity of `gardnerFocusSech` under $(x, t, u, \alpha, k)$ dilation. -/
theorem gardnerFocusSech_scale (κ α β k δ s t x : ℝ) :
    gardnerFocusSech (κ * α) β (κ * k) δ s t x =
      κ * gardnerFocusSech α β k δ s (κ ^ 3 * t) (κ * x) := by
  simp only [gardnerFocusSech_apply]
  rw [show (κ * k) * x - ((κ * k) ^ 2 - (κ * α) ^ 2 / (4 * β)) * (κ * k) * t + δ =
    k * (κ * x) - (k ^ 2 - α ^ 2 / (4 * β)) * k * (κ ^ 3 * t) + δ by ring]; ring

/-- Scaling homogeneity of `gardnerFocusCn` under $(x, t, u, \alpha, k)$ dilation. -/
theorem gardnerFocusCn_scale (κ α β k δ m s t x : ℝ) :
    gardnerFocusCn (κ * α) β (κ * k) δ m s t x =
      κ * gardnerFocusCn α β k δ m s (κ ^ 3 * t) (κ * x) := by
  simp only [gardnerFocusCn_apply]
  rw [show (κ * k) * x + ((1 - 2 * m) * (κ * k) ^ 2 + (κ * α) ^ 2 / (4 * β)) * (κ * k) * t + δ =
    k * (κ * x) + ((1 - 2 * m) * k ^ 2 + α ^ 2 / (4 * β)) * k * (κ ^ 3 * t) + δ by ring]; ring

/-- Scaling homogeneity of `gardnerCoshSol` for $\kappa \ne 0$. -/
theorem gardnerCoshSol_scale {κ : ℝ} (hκ : κ ≠ 0) (α β k δ t x : ℝ) :
    gardnerCoshSol (κ * α) β (κ * k) δ t x =
      κ * gardnerCoshSol α β k δ (κ ^ 3 * t) (κ * x) := by
  simp only [gardnerCoshSol_apply]
  by_cases hα : α = 0
  · subst hα; simp
  · have hc := Real.cosh_pos (k * (κ * x) - k ^ 3 * (κ ^ 3 * t) + δ)
    have hden : 0 < 1 + Real.sqrt (1 + 6 * β / α ^ 2 * k ^ 2) *
        Real.cosh (k * (κ * x) - k ^ 3 * (κ ^ 3 * t) + δ) := by positivity
    rw [show 1 + 6 * β / (κ * α) ^ 2 * (κ * k) ^ 2 = 1 + 6 * β / α ^ 2 * k ^ 2 by
        field_simp [hκ, hα],
      show (κ * k) * x - (κ * k) ^ 3 * t + δ = k * (κ * x) - k ^ 3 * (κ ^ 3 * t) + δ by ring]
    field_simp [hκ, hα, hden.ne']

/-- Scaling homogeneity of `gardnerCoshSolU0` for $\kappa \ge 0$. -/
theorem gardnerCoshSolU0_scale {κ : ℝ} (hκ : 0 ≤ κ) (α β U₀ k δ t x : ℝ) :
    gardnerCoshSolU0 (κ * α) β (κ * U₀) (κ * k) δ t x =
      κ * gardnerCoshSolU0 α β U₀ k δ (κ ^ 3 * t) (κ * x) := by
  rcases eq_or_lt_of_le hκ with rfl | hκ_pos
  · simp [gardnerCoshSolU0_apply]
  · simp only [gardnerCoshSolU0_apply]
    set θ := k * (κ * x) - (k ^ 2 + β * U₀ ^ 2 - α ^ 2 / (4 * β)) * k * (κ ^ 3 * t) + δ
    have hsqrt : Real.sqrt ((κ * U₀) ^ 2 + 3 * (κ * k) ^ 2 / (2 * β)) =
        κ * Real.sqrt (U₀ ^ 2 + 3 * k ^ 2 / (2 * β)) := by
      rw [show (κ * U₀) ^ 2 + 3 * (κ * k) ^ 2 / (2 * β) =
          κ ^ 2 * (U₀ ^ 2 + 3 * k ^ 2 / (2 * β)) by ring,
        Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ]
    set D := β * (U₀ + Real.sqrt (U₀ ^ 2 + 3 * k ^ 2 / (2 * β)) * Real.cosh θ)
    rw [hsqrt, show (κ * k) * x - ((κ * k) ^ 2 + β * (κ * U₀) ^ 2 -
        (κ * α) ^ 2 / (4 * β)) * (κ * k) * t + δ = θ by dsimp only [θ]; ring,
      show β * (κ * U₀ + κ * Real.sqrt (U₀ ^ 2 + 3 * k ^ 2 / (2 * β)) * Real.cosh θ) =
        κ * D by dsimp only [D]; ring,
      show 3 * (κ * k) ^ 2 = κ * (κ * (3 * k ^ 2)) by ring,
      mul_div_mul_left _ _ hκ_pos.ne', mul_div_assoc]; ring

/-- Scaling homogeneity of `gardnerDefocusTanh` under $(x, t, u, \alpha, k)$ dilation. -/
theorem gardnerDefocusTanh_scale (κ α β k δ s t x : ℝ) :
    gardnerDefocusTanh (κ * α) β (κ * k) δ s t x =
      κ * gardnerDefocusTanh α β k δ s (κ ^ 3 * t) (κ * x) := by
  simp only [gardnerDefocusTanh_apply]
  rw [show (κ * k) * x + (2 * (κ * k) ^ 2 + (κ * α) ^ 2 / (4 * β)) * (κ * k) * t + δ =
    k * (κ * x) + (2 * k ^ 2 + α ^ 2 / (4 * β)) * k * (κ ^ 3 * t) + δ by ring]; ring

/-- Scaling homogeneity of `gardnerDefocusSn` under $(x, t, u, \alpha, k)$ dilation. -/
theorem gardnerDefocusSn_scale (κ α β k δ m s t x : ℝ) :
    gardnerDefocusSn (κ * α) β (κ * k) δ m s t x =
      κ * gardnerDefocusSn α β k δ m s (κ ^ 3 * t) (κ * x) := by
  simp only [gardnerDefocusSn_apply]
  rw [show (κ * k) * x + ((1 + m) * (κ * k) ^ 2 + (κ * α) ^ 2 / (4 * β)) * (κ * k) * t + δ =
    k * (κ * x) + ((1 + m) * k ^ 2 + α ^ 2 / (4 * β)) * k * (κ ^ 3 * t) + δ by ring]; ring

end ScalingHomogeneity

/-! ### 6. Plotted parameter witnesses (Figures 1–5) -/

section PlottedParameterWitnesses

/-- Plotted KdV solitary and cnoidal wave parameter witnesses ($\alpha = 6, k = 2, \delta = 0$). -/
theorem fig1_kdv_plotted_witnesses :
    (IsKdVSolution 6 (kdvSolitaryWave 6 2 0) ∧
      kdvSolitaryWave 6 2 0 0 0 ≠ kdvSolitaryWave 6 2 0 0 1) ∧
    (IsKdVSolution 6 (kdvCnoidalWave 6 2 0 (9 / 10)) ∧ kdvCnoidalWave 6 2 0 (9 / 10) 0 0 ≠
      kdvCnoidalWave 6 2 0 (9 / 10) 0 (TauCeti.Real.legendreK (Real.sqrt (9 / 10)) / 2)) := by
  refine ⟨⟨isKdVSolution_kdvSolitaryWave (by norm_num) 2 0, ?_⟩,
    ⟨isKdVSolution_kdvCnoidalWave (by norm_num) (by norm_num) (by norm_num) 2 0, ?_⟩⟩
  · simp only [kdvSolitaryWave_apply, mul_zero, mul_one, sub_zero, add_zero, Real.cosh_zero,
      inv_one, one_pow]
    have := inv_lt_one_of_one_lt₀ (Real.one_lt_cosh.mpr (by norm_num : (2 : ℝ) ≠ 0))
    have := inv_pos.mpr (Real.cosh_pos 2); nlinarith
  · have hamp := kdvCnoidalWave_peak_sub_trough (α := 6) (k := 2) (m := 9 / 10)
      (by norm_num) (by norm_num) (by norm_num) 0 0
    rw [show (4 * (2 : ℝ) ^ 3 * 0 - 0) / 2 = 0 by norm_num, show (4 * (2 : ℝ) ^ 3 * 0 - 0 +
      TauCeti.Real.legendreK (Real.sqrt (9 / 10))) / 2 =
        TauCeti.Real.legendreK (Real.sqrt (9 / 10)) / 2 by ring] at hamp
    intro heq; rw [heq, sub_self] at hamp; norm_num at hamp

/-- Plotted focusing Gardner $\mathrm{sech}$ and $\mathrm{cn}$ witnesses ($\alpha=12, \beta=6$). -/
theorem fig2_focus_plotted_witnesses :
    (IsGardnerSolution 12 6 (gardnerFocusSech 12 6 2 0 (-1)) ∧
      gardnerFocusSech 12 6 2 0 (-1) 0 0 ≠ gardnerFocusSech 12 6 2 0 (-1) 0 1) ∧
    (∀ m ∈ ({1 / 4, 9 / 10} : Set ℝ), IsGardnerSolution 12 6 (gardnerFocusCn 12 6 2 0 m (-1)) ∧
      gardnerFocusCn 12 6 2 0 m (-1) 0 0 ≠
        gardnerFocusCn 12 6 2 0 m (-1) 0 (TauCeti.Real.legendreK (Real.sqrt m) / 2)) := by
  refine ⟨⟨isGardnerSolution_gardnerFocusSech (by norm_num) (by norm_num) 12 2 0, ?_⟩,
    fun m hm ↦ ?_⟩
  · simp only [gardnerFocusSech_apply, mul_zero, mul_one, sub_zero, add_zero, Real.cosh_zero,
      inv_one, show Real.sqrt (6 / 6 : ℝ) = 1 by norm_num]
    have := inv_lt_one_of_one_lt₀ (Real.one_lt_cosh.mpr (by norm_num : (2 : ℝ) ≠ 0))
    intro heq; linarith
  · obtain ⟨hm0, hm1, hmp⟩ : 0 ≤ m ∧ m < 1 ∧ 0 < m := by rcases hm with rfl | rfl <;> norm_num
    have hκ : Real.sqrt m ^ 2 < 1 := by rwa [Real.sq_sqrt hm0]
    refine ⟨isGardnerSolution_gardnerFocusCn (by norm_num) hm0 hm1 (by norm_num) 12 2 0, ?_⟩
    simp only [gardnerFocusCn_apply, mul_zero, add_zero, TauCeti.Real.jacobiCn_zero]
    rw [show 2 * (TauCeti.Real.legendreK (Real.sqrt m) / 2) =
      TauCeti.Real.legendreK (Real.sqrt m) by ring, TauCeti.Real.jacobiCn_legendreK hκ,
      show Real.sqrt (6 / 6 : ℝ) = 1 by norm_num]
    intro heq; linarith [Real.sqrt_pos.mpr hmp]

/-- Plotted defocusing Gardner $\tanh$ and $\mathrm{sn}$ witnesses ($\alpha=12, \beta=-6$). -/
theorem fig3_defocus_plotted_witnesses :
    (IsGardnerSolution 12 (-6) (gardnerDefocusTanh 12 (-6) 2 0 (-1)) ∧
      gardnerDefocusTanh 12 (-6) 2 0 (-1) 0 0 ≠ gardnerDefocusTanh 12 (-6) 2 0 (-1) 0 1) ∧
    (∀ m ∈ ({1 / 4, 9 / 10} : Set ℝ),
      IsGardnerSolution 12 (-6) (gardnerDefocusSn 12 (-6) 2 0 m (-1)) ∧
        gardnerDefocusSn 12 (-6) 2 0 m (-1) 0 0 ≠
          gardnerDefocusSn 12 (-6) 2 0 m (-1) 0 (TauCeti.Real.legendreK (Real.sqrt m) / 2)) := by
  refine ⟨⟨isGardnerSolution_gardnerDefocusTanh (by norm_num) (by norm_num) 12 2 0, ?_⟩,
    fun m hm ↦ ?_⟩
  · simp only [gardnerDefocusTanh_apply, mul_zero, mul_one, add_zero, Real.tanh_zero,
      show Real.sqrt (-6 / (-6 : ℝ)) = 1 by norm_num]
    have := (Real.tanh_strictMono (by norm_num : (0 : ℝ) < 2)).trans_eq' Real.tanh_zero
    intro heq; linarith
  · obtain ⟨hm0, hm1, hmp⟩ : 0 ≤ m ∧ m < 1 ∧ 0 < m := by rcases hm with rfl | rfl <;> norm_num
    have hκ : Real.sqrt m ^ 2 < 1 := by rwa [Real.sq_sqrt hm0]
    refine ⟨isGardnerSolution_gardnerDefocusSn (by norm_num) hm0 hm1 (by norm_num) 12 2 0, ?_⟩
    simp only [gardnerDefocusSn_apply, mul_zero, add_zero, TauCeti.Real.jacobiSn_zero]
    rw [show 2 * (TauCeti.Real.legendreK (Real.sqrt m) / 2) =
      TauCeti.Real.legendreK (Real.sqrt m) by ring, TauCeti.Real.jacobiSn_legendreK hκ,
      show Real.sqrt (-6 / (-6 : ℝ)) = 1 by norm_num]
    intro heq; linarith [Real.sqrt_pos.mpr hmp]

/-- Plotted Grimshaw table-top witnesses ($\alpha = 6, \beta = -6$) for six $k \in (0, 1)$. -/
theorem fig4_tableTop_plotted_witnesses :
    ∀ k ∈ ({1 / 2, 5 / 8, 3 / 4, 9999 / 10000, 999995 / 1000000, 9999995 / 10000000} : Set ℝ),
      IsGardnerSolution 6 (-6) (gardnerTableTopSol k) ∧
        gardnerTableTopSol k 0 0 ≠ gardnerTableTopSol k 0 1 := by
  intro k hk
  obtain ⟨hk0, hk1⟩ := show 0 < k ∧ k < 1 by rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  refine ⟨isGardnerSolution_gardnerTableTopSol (abs_le.mpr ⟨by linarith, hk1.le⟩), ?_⟩
  simp only [gardnerTableTopSol_apply, mul_zero, mul_one, sub_zero, Real.cosh_zero]
  have := mul_pos (sq_pos_of_pos hk0) (Real.sqrt_pos.mpr (by nlinarith : 0 < 1 - k ^ 2))
  have := Real.one_lt_cosh.mpr hk0.ne'
  intro heq; rw [div_eq_div_iff (by positivity) (by positivity)] at heq; nlinarith

/-- Strict kink–antikink vs. table-top comparison at $t = 0$ for four values of $k \in (0, 1)$. -/
theorem fig5_kinkAntikink_comparison_witnesses :
    ∀ k ∈ ({9999 / 10000, 4 / 5, 2 / 5, 1 / 5} : Set ℝ), ∀ x : ℝ, x ≠ 0 →
      gardnerKinkAntikink k 0 x < gardnerTableTopSol k 0 x := by
  intro k hk x hx
  obtain ⟨hk0, hk1⟩ := show 0 < k ∧ k < 1 by rcases hk with rfl | rfl | rfl | rfl <;> norm_num
  exact gardnerKinkAntikink_lt_gardnerTableTopSol hk0 hk1 0 (by simpa using hx)

end PlottedParameterWitnesses

end Papers.arxiv_2408_07973
