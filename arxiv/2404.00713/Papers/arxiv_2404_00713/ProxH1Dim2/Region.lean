module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqing Jia, Ashley Prater-Bennette, Lixin
   Shen, "Computing Proximity Operators of Scale and Signed Permutation Invariant Functions",
   arXiv:2404.00713v1, https://arxiv.org/abs/2404.00713. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_00713/README.md.
-/

public import Papers.arxiv_2404_00713.ProxH1Dim2.Sphere

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Proximity Operator of $h_1$: Two-Dimensional Angular Analysis

This module formalizes the angular parameterization of $\mathbb{S}^1_+$, the helper functions
$Q(\theta)$ and $L(\theta)$, the convexity and root-count properties of $L$,
and the $\mathbf{w}$-step minimizer characterization in $\mathbb{R}^2_\downarrow$ from Section
4.2 of *Computing Proximity Operators of Scale and Signed
Permutation Invariant Functions* (`arXiv:2404.00713v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_00713.alphaH1`, `Papers.arxiv_2404_00713.wThetaH1`,
  `Papers.arxiv_2404_00713.QH1`, `Papers.arxiv_2404_00713.LH1`:
  the angle $\alpha(\mathbf{x})$, unit vector $\mathbf{w}(\theta) = (\cos \theta, \sin \theta)$,
  quadratic objective $Q(\theta)$, and factored derivative factor $L(\theta)$.
- `Papers.arxiv_2404_00713.strictConvexOn_LH1`,
  `Papers.arxiv_2404_00713.LH1_zero_val`, `Papers.arxiv_2404_00713.LH1Deriv_zero_val`,
  `Papers.arxiv_2404_00713.LH1_halfAlpha_pos`,
  `Papers.arxiv_2404_00713.LH1Deriv_halfAlpha_pos`,
  `Papers.arxiv_2404_00713.LH1_at_most_two_roots`:
  the convexity, endpoint values/derivatives, and root bound for $L$ on $[0, \alpha/2]$.
- `Papers.arxiv_2404_00713.thetaStarH1`, `Papers.arxiv_2404_00713.wStarH1`,
  `Papers.arxiv_2404_00713.isMinOn_QH1_thetaStarH1`,
  `Papers.arxiv_2404_00713.isMinOn_wrdG_h1_finTwo`:
  explicit $\mathbf{w}$-step minimizer $\mathbf{w}^\star = (\cos\theta^\star, \sin\theta^\star)$
  and full characterization of global minimizers of $G$ on $\mathbb{S}^1_+$.

## Source correspondence

Corresponds to `\label{lemma:L}` and `\label{prop:h1:n=2}` (lines 1251–1358) in
`MP_Main.tex`.

## Formalization Notes

- In the proof of `\label{lemma:L}` (`MP_Main.tex`, line 1307), the intermediate display for
  $L'(0)$ carries an extra $1/\rho$ factor (`2\sqrt{2}/(\rho\|\vx\|_2^2)` instead of
  `2\sqrt{2}/\|\vx\|_2^2`), while the equivalence $L'(0) \ge 0 \iff \kappa \le (\sqrt{5}-1)/2$
  holds as stated.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2404_00713

/-! ### 1. Angular parameterization $\alpha(\mathbf{x})$, $\mathbf{w}(\theta)$, $Q(\theta)$ -/

section AngularSetup

/-- The angle $\alpha \in [0, \pi/2]$ associated with $\mathbf{x} \in \mathbb{R}^2_\downarrow$,
given by $\arctan(2\kappa/(1-\kappa^2))$ for $\kappa = x_1/x_0 < 1$ and $\pi/2$ for $x_0 = x_1$. -/
noncomputable def alphaH1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 1 < x 0 then Real.arctan (2 * (x 1 / x 0) / (1 - (x 1 / x 0) ^ 2)) else Real.pi / 2

lemma alphaH1_def (x : EuclideanSpace ℝ (Fin 2)) :
    alphaH1 x =
      if x 1 < x 0 then Real.arctan (2 * (x 1 / x 0) / (1 - (x 1 / x 0) ^ 2))
      else Real.pi / 2 :=
  rfl

/-- Unit vector $\mathbf{w}(\theta) = (\cos\theta, \sin\theta)^\top$ in `EuclideanSpace ℝ (Fin 2)`.
-/
noncomputable def wThetaH1 (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

lemma wThetaH1_def (θ : ℝ) :
    wThetaH1 θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := rfl

@[simp, grind =] lemma wThetaH1_zero (θ : ℝ) : wThetaH1 θ 0 = Real.cos θ := rfl
@[simp, grind =] lemma wThetaH1_one (θ : ℝ) : wThetaH1 θ 1 = Real.sin θ := rfl

lemma wThetaH1_zero_angle : wThetaH1 0 = EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [wThetaH1_def]

lemma wThetaH1_mem_unitSpherePlus {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    wThetaH1 θ ∈ unitSpherePlus 2 := by
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [mem_unitSphere_iff, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp only [wThetaH1_zero, wThetaH1_one, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  · fin_cases i
    · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    · exact Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])

lemma mem_unitSpherePlus_two_iff {w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ unitSpherePlus 2 ↔ ∃ θ ∈ Set.Icc 0 (Real.pi / 2), w = wThetaH1 θ := by
  constructor
  · intro hw
    have hw_sq : w 0 ^ 2 + w 1 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) (mem_unitSphere_iff.mp hw.1)
      simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using h
    have hw1_le : w 1 ≤ 1 := by nlinarith [sq_nonneg (w 0), hw.2 1]
    have hw1_ge : -1 ≤ w 1 := by linarith [hw.2 1]
    let θ : ℝ := Real.arcsin (w 1)
    have hθ_mem : θ ∈ Set.Icc 0 (Real.pi / 2) :=
      ⟨Real.arcsin_nonneg.mpr (hw.2 1), Real.arcsin_le_pi_div_two _⟩
    refine ⟨θ, hθ_mem, ?_⟩
    have hsin : Real.sin θ = w 1 := Real.sin_arcsin hw1_ge hw1_le
    have hcos : Real.cos θ = w 0 := by
      rw [Real.cos_arcsin, show 1 - w 1 ^ 2 = w 0 ^ 2 by linarith, Real.sqrt_sq (hw.2 0)]
    ext i; fin_cases i <;> simp [wThetaH1_def, hcos, hsin]
  · rintro ⟨θ, hθ, rfl⟩
    exact wThetaH1_mem_unitSpherePlus hθ

lemma wThetaH1_injOn : Set.InjOn wThetaH1 (Set.Icc 0 (Real.pi / 2)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have hsin : Real.sin θ₁ = Real.sin θ₂ := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq
  exact Real.injOn_sin ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2⟩
    ⟨by linarith [hθ₂.1, Real.pi_pos], hθ₂.2⟩ hsin

lemma alphaH1_nonneg {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ monotoneCone 2) :
    0 ≤ alphaH1 x := by
  rw [alphaH1_def]
  split_ifs with hlt
  · have hx0 : 0 < x 0 := lt_of_le_of_lt (hx.1 1) hlt
    have hκ0 : 0 ≤ x 1 / x 0 := div_nonneg (hx.1 1) hx0.le
    have hκ1 : x 1 / x 0 < 1 := (div_lt_one hx0).mpr hlt
    have hden : 0 < 1 - (x 1 / x 0) ^ 2 := by nlinarith
    exact Real.arctan_nonneg.mpr (div_nonneg (mul_nonneg two_pos.le hκ0) hden.le)
  · positivity

lemma alphaH1_le_pi_div_two (x : EuclideanSpace ℝ (Fin 2)) :
    alphaH1 x ≤ Real.pi / 2 := by
  rw [alphaH1_def]
  split_ifs
  · exact (Real.arctan_lt_pi_div_two _).le
  · exact le_rfl

lemma alphaH1_lt_pi_div_two {x : EuclideanSpace ℝ (Fin 2)} (hlt : x 1 < x 0) :
    alphaH1 x < Real.pi / 2 := by
  rw [alphaH1_def, ite_eq_left hlt]
  exact Real.arctan_lt_pi_div_two _

private lemma norm_sq_two (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma norm_sq_pos_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x ≠ 0) :
    0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)

private lemma x0_pos_of_monotone_ne_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ monotoneCone 2) (hx0 : x ≠ 0) : 0 < x 0 := by
  by_contra hle; push Not at hle
  have hx0_eq : x 0 = 0 := le_antisymm hle (hx.1 0)
  have hx1_eq : x 1 = 0 := le_antisymm ((hx.2 0 1 (by decide)).trans_eq hx0_eq) (hx.1 1)
  exact hx0 (by ext i; fin_cases i <;> assumption)

lemma cos_alphaH1 {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ monotoneCone 2) (hx0 : x ≠ 0) :
    Real.cos (alphaH1 x) = (x 0 ^ 2 - x 1 ^ 2) / ‖x‖ ^ 2 := by
  have hx0_pos : 0 < x 0 := x0_pos_of_monotone_ne_zero hx hx0
  rw [alphaH1_def, norm_sq_two]
  split_ifs with hlt
  · let κ : ℝ := x 1 / x 0
    have hκ0 : 0 ≤ κ := div_nonneg (hx.1 1) hx0_pos.le
    have hκ1 : κ < 1 := (div_lt_one hx0_pos).mpr hlt
    have hden_pos : 0 < 1 - κ ^ 2 := by nlinarith
    have h1 : 1 + (2 * κ / (1 - κ ^ 2)) ^ 2 = ((1 + κ ^ 2) / (1 - κ ^ 2)) ^ 2 := by
      field_simp [hden_pos.ne']; ring
    rw [Real.cos_arctan, h1, Real.sqrt_sq (div_nonneg (by positivity) hden_pos.le), one_div_div]
    have hκ_sq : κ ^ 2 = x 1 ^ 2 / x 0 ^ 2 := by dsimp [κ]; ring
    rw [hκ_sq]; field_simp [hx0_pos.ne']
  · have heq : x 1 = x 0 := le_antisymm (hx.2 0 1 (by decide)) (not_lt.mp hlt)
    simp [heq]

lemma sin_alphaH1 {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ monotoneCone 2) (hx0 : x ≠ 0) :
    Real.sin (alphaH1 x) = 2 * x 0 * x 1 / ‖x‖ ^ 2 := by
  have hx0_pos : 0 < x 0 := x0_pos_of_monotone_ne_zero hx hx0
  rw [alphaH1_def, norm_sq_two]
  split_ifs with hlt
  · let κ : ℝ := x 1 / x 0
    have hκ0 : 0 ≤ κ := div_nonneg (hx.1 1) hx0_pos.le
    have hκ1 : κ < 1 := (div_lt_one hx0_pos).mpr hlt
    have hden_pos : 0 < 1 - κ ^ 2 := by nlinarith
    have h1 : 1 + (2 * κ / (1 - κ ^ 2)) ^ 2 = ((1 + κ ^ 2) / (1 - κ ^ 2)) ^ 2 := by
      field_simp [hden_pos.ne']; ring
    rw [Real.sin_arctan, h1, Real.sqrt_sq (div_nonneg (by positivity) hden_pos.le)]
    have hκ_def : κ = x 1 / x 0 := rfl
    rw [hκ_def]; field_simp [hden_pos.ne', hx0_pos.ne']
    have hdiff : x 0 ^ 2 - x 1 ^ 2 ≠ 0 := by nlinarith [hx.1 1]
    field_simp [hdiff]
  · have heq : x 1 = x 0 := le_antisymm (hx.2 0 1 (by decide)) (not_lt.mp hlt)
    rw [heq, Real.sin_pi_div_two]
    have hne : x 0 ^ 2 + x 0 ^ 2 ≠ 0 := by positivity
    field_simp [hne]; ring

/-- Quadratic objective $Q(\theta) := G(\mathbf{w}(\theta))$ on $[0, \pi/4]$. -/
noncomputable def QH1 (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ρ * ‖x‖ ^ 2 * Real.cos (θ - alphaH1 x / 2) ^ 2 +
    Real.sqrt 2 * Real.sin (θ + Real.pi / 4)

lemma QH1_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    QH1 ρ x θ = -(1 / 2 : ℝ) * ρ * ‖x‖ ^ 2 * Real.cos (θ - alphaH1 x / 2) ^ 2 +
      Real.sqrt 2 * Real.sin (θ + Real.pi / 4) := rfl

lemma wrdG_hpEReal_one_wThetaH1 (ρ : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ monotoneCone 2) (hx0 : x ≠ 0) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    wrdG (hpEReal 1) ρ x (wThetaH1 θ) = ((QH1 ρ x θ : ℝ) : EReal) := by
  rw [wrdG_hpEReal_one_eq_real ρ x (wThetaH1_mem_unitSpherePlus hθ), QH1_def, EReal.coe_eq_coe_iff]
  have hsum : ∑ i : Fin 2, wThetaH1 θ i = Real.sqrt 2 * Real.sin (θ + Real.pi / 4) := by
    rw [Fin.sum_univ_two, wThetaH1_zero, wThetaH1_one, Real.sin_add, Real.sin_pi_div_four,
      Real.cos_pi_div_four]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [hsq]; ring
  have hquad : ⟪x, wThetaH1 θ⟫_ℝ ^ 2 = ‖x‖ ^ 2 * Real.cos (θ - alphaH1 x / 2) ^ 2 := by
    have hinner : ⟪x, wThetaH1 θ⟫_ℝ = x 0 * Real.cos θ + x 1 * Real.sin θ := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [wThetaH1_zero, wThetaH1_one]; ring
    have hcos_sq : Real.cos (θ - alphaH1 x / 2) ^ 2 =
        (1 + Real.cos (2 * θ - alphaH1 x)) / 2 := by
      have h2 : 2 * (θ - alphaH1 x / 2) = 2 * θ - alphaH1 x := by ring
      rw [Real.cos_sq, ← h2]; ring
    rw [hinner, hcos_sq, Real.cos_sub, cos_alphaH1 hx hx0, sin_alphaH1 hx hx0,
      Real.cos_two_mul', Real.sin_two_mul, norm_sq_two]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hne : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
      have := norm_sq_pos_of_ne_zero hx0; rw [norm_sq_two] at this; exact this.ne'
    field_simp [hne]
    have hcos_sq_eq : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
    calc (x 0 * Real.cos θ + x 1 * Real.sin θ) ^ 2 * 2
        = 2 * (x 0 ^ 2 * (1 - Real.sin θ ^ 2) + 2 * x 0 * x 1 * Real.cos θ * Real.sin θ +
            x 1 ^ 2 * Real.sin θ ^ 2) := by rw [← hcos_sq_eq]; ring
      _ = x 0 ^ 2 + x 1 ^ 2 +
            (((1 - Real.sin θ ^ 2) - Real.sin θ ^ 2) * (x 0 ^ 2 - x 1 ^ 2) +
              x 0 * Real.cos θ * x 1 * Real.sin θ * 2 ^ 2) := by ring
      _ = x 0 ^ 2 + x 1 ^ 2 +
            ((Real.cos θ ^ 2 - Real.sin θ ^ 2) * (x 0 ^ 2 - x 1 ^ 2) +
              x 0 * Real.cos θ * x 1 * Real.sin θ * 2 ^ 2) := by rw [← hcos_sq_eq]
  rw [hsum, hquad]; ring

end AngularSetup

/-! ### 2. Derivatives, strict convexity of $L(\theta)$, and $\mathbf{w}$-step characterization -/

section LConvexityAndWStep

/-- Factored derivative term
$L(\theta) = \frac{\sin(2\theta-\alpha)}{\cos(\theta+\pi/4)} +
\frac{2\sqrt{2}}{\rho\|\mathbf{x}\|_2^2}$. -/
noncomputable def LH1 (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : ℝ :=
  Real.sin (2 * θ - alphaH1 x) / Real.cos (θ + Real.pi / 4) +
    2 * Real.sqrt 2 / (ρ * ‖x‖ ^ 2)

lemma LH1_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    LH1 ρ x θ = Real.sin (2 * θ - alphaH1 x) / Real.cos (θ + Real.pi / 4) +
      2 * Real.sqrt 2 / (ρ * ‖x‖ ^ 2) := rfl

/-- Explicit first derivative of `LH1 ρ x`. -/
noncomputable def LH1Deriv (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : ℝ :=
  (2 * Real.cos (2 * θ - alphaH1 x) * Real.cos (θ + Real.pi / 4) +
      Real.sin (2 * θ - alphaH1 x) * Real.sin (θ + Real.pi / 4)) /
    Real.cos (θ + Real.pi / 4) ^ 2

/-- Explicit second derivative of `LH1 ρ x`. -/
noncomputable def LH1Deriv2 (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * Real.sin (2 * θ - alphaH1 x) * (Real.sin (2 * θ) - 1) +
      2 * Real.cos (alphaH1 x)) /
    Real.cos (θ + Real.pi / 4) ^ 3

private lemma cos_theta_add_pi_div_four_pos {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (Real.pi / 4)) :
    0 < Real.cos (θ + Real.pi / 4) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩

lemma cos_theta_add_pi_div_four_pos_of_Icc {x : EuclideanSpace ℝ (Fin 2)}
    (hlt : x 1 < x 0) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (alphaH1 x / 2)) :
    0 < Real.cos (θ + Real.pi / 4) :=
  cos_theta_add_pi_div_four_pos
    ⟨hθ.1, lt_of_le_of_lt hθ.2 (by linarith [alphaH1_lt_pi_div_two hlt])⟩

private lemma hasDerivAt_cos_two_sub (c θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (2 * t - c)) (-2 * Real.sin (2 * θ - c)) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t - c) 2 θ := by
    simpa using ((hasDerivAt_id θ).const_mul (2 : ℝ)).sub_const c
  have h2 := (Real.hasDerivAt_cos (2 * θ - c)).comp θ h1
  change HasDerivAt (fun t : ℝ ↦ Real.cos (2 * t - c)) (-Real.sin (2 * θ - c) * 2) θ at h2
  convert h2 using 1
  ring

private lemma hasDerivAt_sin_two_sub (c θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t - c)) (2 * Real.cos (2 * θ - c)) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t - c) 2 θ := by
    simpa using ((hasDerivAt_id θ).const_mul (2 : ℝ)).sub_const c
  have h2 := (Real.hasDerivAt_sin (2 * θ - c)).comp θ h1
  change HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t - c)) (Real.cos (2 * θ - c) * 2) θ at h2
  convert h2 using 1
  ring

private lemma hasDerivAt_cos_add (c θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (t + c)) (-Real.sin (θ + c)) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t + c) 1 θ := (hasDerivAt_id θ).add_const c
  have h2 := (Real.hasDerivAt_cos (θ + c)).comp θ h1
  change HasDerivAt (fun t : ℝ ↦ Real.cos (t + c)) (-Real.sin (θ + c) * 1) θ at h2
  simpa using h2

private lemma hasDerivAt_sin_add (c θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (t + c)) (Real.cos (θ + c)) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t + c) 1 θ := (hasDerivAt_id θ).add_const c
  have h2 := (Real.hasDerivAt_sin (θ + c)).comp θ h1
  change HasDerivAt (fun t : ℝ ↦ Real.sin (t + c)) (Real.cos (θ + c) * 1) θ at h2
  simpa using h2

lemma hasDerivAt_QH1 (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    HasDerivAt (QH1 ρ x)
      ((1 / 2 : ℝ) * ρ * ‖x‖ ^ 2 * Real.sin (2 * θ - alphaH1 x) +
        Real.sqrt 2 * Real.cos (θ + Real.pi / 4)) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos (t - alphaH1 x / 2))
      (-Real.sin (θ - alphaH1 x / 2)) θ := by
    have ha : HasDerivAt (fun t : ℝ ↦ t - alphaH1 x / 2) 1 θ :=
      (hasDerivAt_id θ).sub_const _
    have hc := (Real.hasDerivAt_cos (θ - alphaH1 x / 2)).comp θ ha
    change HasDerivAt (fun t : ℝ ↦ Real.cos (t - alphaH1 x / 2))
      (-Real.sin (θ - alphaH1 x / 2) * 1) θ at hc
    simpa using hc
  have h1sq : HasDerivAt (fun t : ℝ ↦ Real.cos (t - alphaH1 x / 2) ^ 2)
      (2 * Real.cos (θ - alphaH1 x / 2) * (-Real.sin (θ - alphaH1 x / 2))) θ := by
    have h := h1.pow 2
    convert h using 1; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (t + Real.pi / 4))
      (Real.cos (θ + Real.pi / 4)) θ := hasDerivAt_sin_add (Real.pi / 4) θ
  have hcomb := (h1sq.const_mul (-(1 / 2 : ℝ) * ρ * ‖x‖ ^ 2)).add
    (h2.const_mul (Real.sqrt 2))
  have heq_fun : (fun y ↦ -(1 / 2) * ρ * ‖x‖ ^ 2 * Real.cos (y - alphaH1 x / 2) ^ 2) +
      (fun y ↦ Real.sqrt 2 * Real.sin (y + Real.pi / 4)) = QH1 ρ x := by
    ext y; rfl
  rw [heq_fun] at hcomb
  convert hcomb using 1
  have hsin2 : Real.sin (2 * θ - alphaH1 x) =
      2 * Real.sin (θ - alphaH1 x / 2) * Real.cos (θ - alphaH1 x / 2) := by
    have := Real.sin_two_mul (θ - alphaH1 x / 2)
    rwa [show 2 * (θ - alphaH1 x / 2) = 2 * θ - alphaH1 x by ring] at this
  rw [hsin2]; ring

lemma deriv_QH1_eq_LH1 {ρ : ℝ} (hρ : ρ ≠ 0) {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x ≠ 0)
    {θ : ℝ} (hcos : Real.cos (θ + Real.pi / 4) ≠ 0) :
    deriv (QH1 ρ x) θ =
      (1 / 2 : ℝ) * ρ * ‖x‖ ^ 2 * Real.cos (θ + Real.pi / 4) * LH1 ρ x θ := by
  rw [(hasDerivAt_QH1 ρ x θ).deriv, LH1_def]
  have hnx : ‖x‖ ^ 2 ≠ 0 := (norm_sq_pos_of_ne_zero hx0).ne'
  rw [mul_add]
  have h1 : (1 / 2 : ℝ) * ρ * ‖x‖ ^ 2 * Real.cos (θ + Real.pi / 4) *
      (Real.sin (2 * θ - alphaH1 x) / Real.cos (θ + Real.pi / 4)) =
      (1 / 2 : ℝ) * ρ * ‖x‖ ^ 2 * Real.sin (2 * θ - alphaH1 x) := by
    rw [mul_assoc, mul_div_cancel₀ _ hcos]
  have h2 : (1 / 2 : ℝ) * ρ * ‖x‖ ^ 2 * Real.cos (θ + Real.pi / 4) *
      (2 * Real.sqrt 2 / (ρ * ‖x‖ ^ 2)) =
      Real.sqrt 2 * Real.cos (θ + Real.pi / 4) := by
    have hrhs : (1 / 2 : ℝ) * ρ * ‖x‖ ^ 2 * (2 * Real.sqrt 2 / (ρ * ‖x‖ ^ 2)) =
        Real.sqrt 2 := by
      field_simp [hρ, hnx]
    calc (1 / 2 : ℝ) * ρ * ‖x‖ ^ 2 * Real.cos (θ + Real.pi / 4) *
          (2 * Real.sqrt 2 / (ρ * ‖x‖ ^ 2))
        = (1 / 2 : ℝ) * ρ * ‖x‖ ^ 2 * (2 * Real.sqrt 2 / (ρ * ‖x‖ ^ 2)) *
            Real.cos (θ + Real.pi / 4) := by ring
      _ = Real.sqrt 2 * Real.cos (θ + Real.pi / 4) := by rw [hrhs]
  rw [h1, h2]

lemma hasDerivAt_LH1 {ρ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    (hcos : Real.cos (θ + Real.pi / 4) ≠ 0) :
    HasDerivAt (LH1 ρ x) (LH1Deriv x θ) θ := by
  have hnum := hasDerivAt_sin_two_sub (alphaH1 x) θ
  have hden := hasDerivAt_cos_add (Real.pi / 4) θ
  have hdiv := (hnum.div hden hcos).add_const (2 * Real.sqrt 2 / (ρ * ‖x‖ ^ 2))
  have heq_fun : (fun y ↦ ((fun t ↦ Real.sin (2 * t - alphaH1 x)) /
      (fun t ↦ Real.cos (t + Real.pi / 4))) y + 2 * Real.sqrt 2 / (ρ * ‖x‖ ^ 2)) =
      LH1 ρ x := by
    ext y; rfl
  rw [heq_fun] at hdiv
  convert hdiv using 1
  dsimp [LH1Deriv]; ring

lemma hasDerivAt_LH1Deriv {x : EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    (hcos : Real.cos (θ + Real.pi / 4) ≠ 0) :
    HasDerivAt (LH1Deriv x) (LH1Deriv2 x θ) θ := by
  let u : ℝ → ℝ := fun t ↦ 2 * Real.cos (2 * t - alphaH1 x) * Real.cos (t + Real.pi / 4) +
    Real.sin (2 * t - alphaH1 x) * Real.sin (t + Real.pi / 4)
  let v : ℝ → ℝ := fun t ↦ Real.cos (t + Real.pi / 4) ^ 2
  have hc2 := hasDerivAt_cos_two_sub (alphaH1 x) θ
  have hs2 := hasDerivAt_sin_two_sub (alphaH1 x) θ
  have hc1 := hasDerivAt_cos_add (Real.pi / 4) θ
  have hs1 := hasDerivAt_sin_add (Real.pi / 4) θ
  have hu : HasDerivAt u
      (-4 * Real.sin (2 * θ - alphaH1 x) * Real.cos (θ + Real.pi / 4) -
        2 * Real.cos (2 * θ - alphaH1 x) * Real.sin (θ + Real.pi / 4) +
        2 * Real.cos (2 * θ - alphaH1 x) * Real.sin (θ + Real.pi / 4) +
        Real.sin (2 * θ - alphaH1 x) * Real.cos (θ + Real.pi / 4)) θ := by
    have ha := (hc2.const_mul 2).mul hc1
    have hb := hs2.mul hs1
    convert ha.add hb using 1; ring
  have hv : HasDerivAt v
      (-2 * Real.cos (θ + Real.pi / 4) * Real.sin (θ + Real.pi / 4)) θ := by
    have h := hc1.pow 2
    convert h using 1; ring
  have hdiv := hu.div hv (pow_ne_zero 2 hcos)
  have heq_fun : u / v = LH1Deriv x := by ext y; rfl
  rw [heq_fun] at hdiv
  convert hdiv using 1
  dsimp [LH1Deriv2, u, v]
  have hsin2th : Real.sin (2 * θ) =
      Real.sin (θ + Real.pi / 4) ^ 2 - Real.cos (θ + Real.pi / 4) ^ 2 := by
    have h1 : Real.cos (2 * θ + Real.pi / 2) = -Real.sin (2 * θ) := Real.cos_add_pi_div_two _
    have h2 : 2 * θ + Real.pi / 2 = 2 * (θ + Real.pi / 4) := by ring
    rw [← neg_neg (Real.sin (2 * θ)), ← h1, h2, Real.cos_two_mul']
    have hcs := Real.cos_sq_add_sin_sq (θ + Real.pi / 4)
    linarith
  have htwocos : 2 * Real.sin (θ + Real.pi / 4) * Real.cos (θ + Real.pi / 4) =
      Real.cos (2 * θ) := by
    have h1 := Real.sin_two_mul (θ + Real.pi / 4)
    have h2 : 2 * (θ + Real.pi / 4) = 2 * θ + Real.pi / 2 := by ring
    rw [h2, Real.sin_add_pi_div_two] at h1
    linarith
  have hcos_alpha : Real.cos (alphaH1 x) =
      Real.cos (2 * θ - alphaH1 x) * Real.cos (2 * θ) +
        Real.sin (2 * θ - alphaH1 x) * Real.sin (2 * θ) := by
    have h1 : alphaH1 x = 2 * θ - (2 * θ - alphaH1 x) := by ring
    conv_lhs => rw [h1, Real.cos_sub]
    ring
  have hcs : Real.cos (θ + Real.pi / 4) ^ 2 + Real.sin (θ + Real.pi / 4) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  rw [hcos_alpha, ← htwocos, hsin2th]
  have hpow4 : (Real.cos (θ + Real.pi / 4) ^ 2) ^ 2 = Real.cos (θ + Real.pi / 4) ^ 4 := by ring
  rw [hpow4]
  have hs_sq : Real.sin (θ + Real.pi / 4) ^ 2 = 1 - Real.cos (θ + Real.pi / 4) ^ 2 := by
    linarith
  have hnum_eq :
      ((1 / 2 : ℝ) * Real.sin (2 * θ - alphaH1 x) *
          ((Real.sin (θ + Real.pi / 4) ^ 2 - Real.cos (θ + Real.pi / 4) ^ 2) - 1) +
        2 * (Real.cos (2 * θ - alphaH1 x) *
            (2 * Real.sin (θ + Real.pi / 4) * Real.cos (θ + Real.pi / 4)) +
          Real.sin (2 * θ - alphaH1 x) *
            (Real.sin (θ + Real.pi / 4) ^ 2 - Real.cos (θ + Real.pi / 4) ^ 2))) *
        Real.cos (θ + Real.pi / 4) =
      (-4 * Real.sin (2 * θ - alphaH1 x) * Real.cos (θ + Real.pi / 4) -
          2 * Real.cos (2 * θ - alphaH1 x) * Real.sin (θ + Real.pi / 4) +
          2 * Real.cos (2 * θ - alphaH1 x) * Real.sin (θ + Real.pi / 4) +
          Real.sin (2 * θ - alphaH1 x) * Real.cos (θ + Real.pi / 4)) *
        Real.cos (θ + Real.pi / 4) ^ 2 -
        (2 * Real.cos (2 * θ - alphaH1 x) * Real.cos (θ + Real.pi / 4) +
          Real.sin (2 * θ - alphaH1 x) * Real.sin (θ + Real.pi / 4)) *
        (-2 * Real.cos (θ + Real.pi / 4) * Real.sin (θ + Real.pi / 4)) := by
    linear_combination (1 / 2 : ℝ) * Real.sin (2 * θ - alphaH1 x) * Real.cos (θ + Real.pi / 4) * hcs
  calc ((1 / 2 : ℝ) * Real.sin (2 * θ - alphaH1 x) *
          (Real.sin (θ + Real.pi / 4) ^ 2 - Real.cos (θ + Real.pi / 4) ^ 2 - 1) +
        2 * (Real.cos (2 * θ - alphaH1 x) *
            (2 * Real.sin (θ + Real.pi / 4) * Real.cos (θ + Real.pi / 4)) +
          Real.sin (2 * θ - alphaH1 x) *
            (Real.sin (θ + Real.pi / 4) ^ 2 - Real.cos (θ + Real.pi / 4) ^ 2))) /
        Real.cos (θ + Real.pi / 4) ^ 3
      = (((1 / 2 : ℝ) * Real.sin (2 * θ - alphaH1 x) *
            ((Real.sin (θ + Real.pi / 4) ^ 2 - Real.cos (θ + Real.pi / 4) ^ 2) - 1) +
          2 * (Real.cos (2 * θ - alphaH1 x) *
              (2 * Real.sin (θ + Real.pi / 4) * Real.cos (θ + Real.pi / 4)) +
            Real.sin (2 * θ - alphaH1 x) *
              (Real.sin (θ + Real.pi / 4) ^ 2 - Real.cos (θ + Real.pi / 4) ^ 2))) *
          Real.cos (θ + Real.pi / 4)) / Real.cos (θ + Real.pi / 4) ^ 4 := by
        field_simp [hcos]
    _ = ((-4 * Real.sin (2 * θ - alphaH1 x) * Real.cos (θ + Real.pi / 4) -
            2 * Real.cos (2 * θ - alphaH1 x) * Real.sin (θ + Real.pi / 4) +
            2 * Real.cos (2 * θ - alphaH1 x) * Real.sin (θ + Real.pi / 4) +
            Real.sin (2 * θ - alphaH1 x) * Real.cos (θ + Real.pi / 4)) *
          Real.cos (θ + Real.pi / 4) ^ 2 -
          (2 * Real.cos (2 * θ - alphaH1 x) * Real.cos (θ + Real.pi / 4) +
            Real.sin (2 * θ - alphaH1 x) * Real.sin (θ + Real.pi / 4)) *
          (-2 * Real.cos (θ + Real.pi / 4) * Real.sin (θ + Real.pi / 4))) /
        Real.cos (θ + Real.pi / 4) ^ 4 := by rw [hnum_eq]

lemma LH1Deriv2_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ monotoneCone 2) (hx0 : x ≠ 0)
    (hlt : x 1 < x 0) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (alphaH1 x / 2)) :
    0 < LH1Deriv2 x θ := by
  have hcos_pos : 0 < Real.cos (θ + Real.pi / 4) := cos_theta_add_pi_div_four_pos_of_Icc hlt hθ
  have hα_lt : alphaH1 x < Real.pi / 2 := alphaH1_lt_pi_div_two hlt
  have hα_nn : 0 ≤ alphaH1 x := alphaH1_nonneg hx
  have hsin_le0 : Real.sin (2 * θ - alphaH1 x) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hθ.2])
      (by linarith [hθ.1, hα_lt, Real.pi_pos])
  have hsin2_le1 : Real.sin (2 * θ) ≤ 1 := Real.sin_le_one _
  have hterm1 : 0 ≤ (1 / 2 : ℝ) * Real.sin (2 * θ - alphaH1 x) * (Real.sin (2 * θ) - 1) :=
    mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsin_le0) (by linarith)
  have hcos_α_pos : 0 < Real.cos (alphaH1 x) := by
    rw [cos_alphaH1 hx hx0]
    have hx0_pos : 0 < x 0 := x0_pos_of_monotone_ne_zero hx hx0
    have hnum : 0 < x 0 ^ 2 - x 1 ^ 2 := by nlinarith [hx.1 1]
    exact div_pos hnum (norm_sq_pos_of_ne_zero hx0)
  rw [LH1Deriv2]
  exact div_pos (by linarith) (pow_pos hcos_pos 3)

lemma strictConvexOn_LH1 {ρ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ monotoneCone 2) (hx0 : x ≠ 0) (hlt : x 1 < x 0) :
    StrictConvexOn ℝ (Set.Icc 0 (alphaH1 x / 2)) (LH1 ρ x) := by
  have hα_lt : alphaH1 x < Real.pi / 2 := alphaH1_lt_pi_div_two hlt
  have hcont : ContinuousOn (LH1 ρ x) (Set.Icc 0 (alphaH1 x / 2)) := fun θ hθ ↦
    (hasDerivAt_LH1 (cos_theta_add_pi_div_four_pos_of_Icc hlt
      hθ).ne').continuousAt.continuousWithinAt
  refine strictConvexOn_of_deriv2_pos (convex_Icc 0 (alphaH1 x / 2)) hcont fun θ hθ ↦ ?_
  have hθ_icc : θ ∈ Set.Icc 0 (alphaH1 x / 2) := interior_subset hθ
  have hcos_ne : ∀ t ∈ Set.Ioo 0 (alphaH1 x / 2), Real.cos (t + Real.pi / 4) ≠ 0 := fun t ht ↦
    (cos_theta_add_pi_div_four_pos_of_Icc hlt (Set.Ioo_subset_Icc_self ht)).ne'
  have h_eq : Set.EqOn (deriv (LH1 ρ x)) (LH1Deriv x) (Set.Ioo 0 (alphaH1 x / 2)) := fun t ht ↦
    (hasDerivAt_LH1 (hcos_ne t ht)).deriv
  have hθ_ioo : θ ∈ Set.Ioo 0 (alphaH1 x / 2) := by rwa [interior_Icc] at hθ
  have hderiv2 : deriv (deriv (LH1 ρ x)) θ = deriv (LH1Deriv x) θ := by
    have hnhds : Set.Ioo 0 (alphaH1 x / 2) ∈ nhds θ := isOpen_Ioo.mem_nhds hθ_ioo
    exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem hnhds h_eq)
  change 0 < (deriv^[2] (LH1 ρ x)) θ
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hderiv2,
    (hasDerivAt_LH1Deriv (hcos_ne θ hθ_ioo)).deriv]
  exact LH1Deriv2_pos hx hx0 hlt hθ_icc

lemma LH1_zero_val {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ monotoneCone 2) (hx0 : x ≠ 0) :
    LH1 ρ x 0 = 2 * Real.sqrt 2 / (ρ * ‖x‖ ^ 2) * (1 - ρ * x 0 * x 1) := by
  rw [LH1_def, mul_zero, zero_sub, zero_add, Real.sin_neg, Real.cos_pi_div_four,
    sin_alphaH1 hx hx0]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnx : ‖x‖ ^ 2 ≠ 0 := (norm_sq_pos_of_ne_zero hx0).ne'
  have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hρ.ne', hnx, hsq2_ne]
  rw [hsq]; ring

lemma LH1Deriv_zero_val {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ monotoneCone 2) (hx0 : x ≠ 0) :
    LH1Deriv x 0 = 2 * Real.sqrt 2 / ‖x‖ ^ 2 * (x 0 ^ 2 - x 1 ^ 2 - x 0 * x 1) := by
  rw [LH1Deriv, mul_zero, zero_sub, zero_add, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four, cos_alphaH1 hx hx0, sin_alphaH1 hx hx0]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnx : ‖x‖ ^ 2 ≠ 0 := (norm_sq_pos_of_ne_zero hx0).ne'
  have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hnx, hsq2_ne]
  rw [hsq]; ring

lemma LH1Deriv_zero_nonneg_iff {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ monotoneCone 2) (hx0 : x ≠ 0) (hlt : x 1 < x 0) :
    0 ≤ LH1Deriv x 0 ↔ x 1 / x 0 ≤ (Real.sqrt 5 - 1) / 2 := by
  rw [LH1Deriv_zero_val hx hx0]
  have hx0_pos : 0 < x 0 := x0_pos_of_monotone_ne_zero hx hx0
  have hfac_pos : 0 < 2 * Real.sqrt 2 / ‖x‖ ^ 2 := by
    exact div_pos (by positivity) (norm_sq_pos_of_ne_zero hx0)
  rw [mul_nonneg_iff_of_pos_left hfac_pos]
  let κ : ℝ := x 1 / x 0
  have hκ0 : 0 ≤ κ := div_nonneg (hx.1 1) hx0_pos.le
  have hκ1 : κ < 1 := (div_lt_one hx0_pos).mpr hlt
  have hx1_eq : x 1 = κ * x 0 := by dsimp [κ]; field_simp [hx0_pos.ne']
  have hpoly : x 0 ^ 2 - x 1 ^ 2 - x 0 * x 1 = x 0 ^ 2 * (1 - κ ^ 2 - κ) := by
    rw [hx1_eq]; ring
  rw [hpoly, mul_nonneg_iff_of_pos_left (sq_pos_of_pos hx0_pos)]
  have h5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hquad : 1 - κ ^ 2 - κ = ((Real.sqrt 5 - 1) / 2 - κ) * (κ + (Real.sqrt 5 + 1) / 2) := by
    nlinarith [h5_sq]
  rw [hquad]
  have hpos2 : 0 < κ + (Real.sqrt 5 + 1) / 2 := by positivity
  rw [mul_nonneg_iff_of_pos_right hpos2, sub_nonneg]

lemma LH1_halfAlpha_pos {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x ≠ 0) :
    0 < LH1 ρ x (alphaH1 x / 2) := by
  rw [LH1_def, show 2 * (alphaH1 x / 2) - alphaH1 x = 0 by ring, Real.sin_zero, zero_div,
    zero_add]
  exact div_pos (by positivity) (mul_pos hρ (norm_sq_pos_of_ne_zero hx0))

lemma LH1Deriv_halfAlpha_pos {x : EuclideanSpace ℝ (Fin 2)} (hlt : x 1 < x 0)
    (hx : x ∈ monotoneCone 2) :
    0 < LH1Deriv x (alphaH1 x / 2) := by
  have hcos_pos : 0 < Real.cos (alphaH1 x / 2 + Real.pi / 4) :=
    cos_theta_add_pi_div_four_pos_of_Icc hlt ⟨by linarith [alphaH1_nonneg hx], le_rfl⟩
  rw [LH1Deriv, show 2 * (alphaH1 x / 2) - alphaH1 x = 0 by ring, Real.cos_zero, Real.sin_zero,
    mul_one, zero_mul, add_zero]
  exact div_pos (mul_pos two_pos hcos_pos) (sq_pos_of_pos hcos_pos)

lemma LH1_at_most_two_roots {ρ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ monotoneCone 2) (hx0 : x ≠ 0) (hlt : x 1 < x 0) :
    ∀ θ₁ θ₂ θ₃ : ℝ,
      θ₁ ∈ Set.Icc 0 (alphaH1 x / 2) → θ₂ ∈ Set.Icc 0 (alphaH1 x / 2) →
      θ₃ ∈ Set.Icc 0 (alphaH1 x / 2) →
      θ₁ < θ₂ → θ₂ < θ₃ →
      LH1 ρ x θ₁ = 0 → LH1 ρ x θ₂ = 0 → LH1 ρ x θ₃ = 0 → False := by
  intro θ₁ θ₂ θ₃ hθ₁ hθ₂ hθ₃ h12 h23 hz1 hz2 hz3
  have hconv := strictConvexOn_LH1 (ρ := ρ) hx hx0 hlt
  let a : ℝ := (θ₃ - θ₂) / (θ₃ - θ₁)
  let b : ℝ := (θ₂ - θ₁) / (θ₃ - θ₁)
  have hpos13 : 0 < θ₃ - θ₁ := by linarith
  have ha : 0 < a := div_pos (by linarith) hpos13
  have hb : 0 < b := div_pos (by linarith) hpos13
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [hpos13.ne']; ring
  have hcomb : a • θ₁ + b • θ₃ = θ₂ := by
    dsimp [a, b, HSMul.hSMul, SMul.smul]; field_simp [hpos13.ne']; ring
  have hlt_val := hconv.2 hθ₁ hθ₃ (by linarith) ha hb hab
  rw [hcomb, hz1, hz2, hz3, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero] at hlt_val
  exact lt_irrefl 0 hlt_val

private lemma QH1_strictMonoOn_halfAlpha_pi_div_four {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ monotoneCone 2) (hlt : x 1 < x 0) :
    StrictMonoOn (QH1 ρ x) (Set.Icc (alphaH1 x / 2) (Real.pi / 4)) := by
  have hdiff : DifferentiableOn ℝ (QH1 ρ x) (Set.Icc (alphaH1 x / 2) (Real.pi / 4)) :=
    fun θ _ ↦ (hasDerivAt_QH1 ρ x θ).differentiableAt.differentiableWithinAt
  have hα_nn : 0 ≤ alphaH1 x := alphaH1_nonneg hx
  have hα_lt : alphaH1 x < Real.pi / 2 := alphaH1_lt_pi_div_two hlt
  have hx0 : x ≠ 0 := fun h0 ↦ by have h1 := hlt; rw [h0] at h1; norm_num at h1
  have hpos : ∀ θ ∈ Set.Ioo (alphaH1 x / 2) (Real.pi / 4), 0 < deriv (QH1 ρ x) θ := by
    intro θ hθ
    rw [(hasDerivAt_QH1 ρ x θ).deriv]
    have hsin_pos : 0 < Real.sin (2 * θ - alphaH1 x) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
        (by linarith [hθ.2, hα_nn, Real.pi_pos])
    have hcos_pos : 0 < Real.cos (θ + Real.pi / 4) :=
      cos_theta_add_pi_div_four_pos ⟨by linarith [hθ.1, hα_nn], hθ.2⟩
    have h1 : 0 < (1 / 2 : ℝ) * ρ * ‖x‖ ^ 2 * Real.sin (2 * θ - alphaH1 x) :=
      mul_pos (mul_pos (mul_pos (by positivity) hρ) (norm_sq_pos_of_ne_zero hx0)) hsin_pos
    have h2 : 0 < Real.sqrt 2 * Real.cos (θ + Real.pi / 4) :=
      mul_pos (Real.sqrt_pos.mpr two_pos) hcos_pos
    linarith
  exact strictMonoOn_of_deriv_pos (convex_Icc _ _) hdiff.continuousOn
    (fun θ hθ ↦ hpos θ (by rwa [interior_Icc] at hθ))

private lemma QH1_refl_lt {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ monotoneCone 2) (hlt : x 1 < x 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (Real.pi / 4) (Real.pi / 2)) :
    QH1 ρ x (Real.pi / 2 - θ) < QH1 ρ x θ := by
  have hx0 : x ≠ 0 := fun h0 ↦ by have h1 := hlt; rw [h0] at h1; norm_num at h1
  have hsum_eq : Real.sin ((Real.pi / 2 - θ) + Real.pi / 4) = Real.sin (θ + Real.pi / 4) := by
    have h1 : (Real.pi / 2 - θ) + Real.pi / 4 = Real.pi - (θ + Real.pi / 4) := by ring
    rw [h1, Real.sin_pi_sub]
  rw [QH1_def, QH1_def, hsum_eq]
  have hcos_eq1 : Real.cos (θ - alphaH1 x / 2) ^ 2 =
      (1 + Real.cos (2 * θ - alphaH1 x)) / 2 := by
    have h2 : 2 * (θ - alphaH1 x / 2) = 2 * θ - alphaH1 x := by ring
    rw [Real.cos_sq, ← h2]; ring
  have hcos_eq2 : Real.cos ((Real.pi / 2 - θ) - alphaH1 x / 2) ^ 2 =
      (1 + Real.cos (Real.pi - (2 * θ + alphaH1 x))) / 2 := by
    have h2 : 2 * ((Real.pi / 2 - θ) - alphaH1 x / 2) = Real.pi - (2 * θ + alphaH1 x) := by ring
    rw [Real.cos_sq, ← h2]; ring
  rw [hcos_eq1, hcos_eq2, Real.cos_pi_sub]
  have hdiff_cos : Real.cos (2 * θ - alphaH1 x) - (-Real.cos (2 * θ + alphaH1 x)) =
      2 * Real.cos (2 * θ) * Real.cos (alphaH1 x) := by
    rw [Real.cos_sub, Real.cos_add]; ring
  have hcos_2th_neg : Real.cos (2 * θ) < 0 := by
    have h1 : Real.cos (2 * θ) = -Real.sin (2 * θ - Real.pi / 2) := by
      have h3 := Real.cos_add_pi_div_two (2 * θ - Real.pi / 2)
      have heq2 : 2 * θ - Real.pi / 2 + Real.pi / 2 = 2 * θ := by ring
      rwa [heq2] at h3
    rw [h1, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hcos_α_pos : 0 < Real.cos (alphaH1 x) := by
    rw [cos_alphaH1 hx hx0]
    have hx0_pos : 0 < x 0 := x0_pos_of_monotone_ne_zero hx hx0
    exact div_pos (by nlinarith [hx.1 1]) (norm_sq_pos_of_ne_zero hx0)
  have hlt_cos : (1 + Real.cos (2 * θ - alphaH1 x)) / 2 <
      (1 + -Real.cos (2 * θ + alphaH1 x)) / 2 := by
    have hneg : Real.cos (2 * θ - alphaH1 x) - (-Real.cos (2 * θ + alphaH1 x)) < 0 := by
      rw [hdiff_cos]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hcos_2th_neg) hcos_α_pos
    linarith
  have hfac : 0 < (1 / 2 : ℝ) * ρ * ‖x‖ ^ 2 :=
    mul_pos (mul_pos (by positivity) hρ) (norm_sq_pos_of_ne_zero hx0)
  nlinarith

/-- Unique interior critical point $\theta_0 \in (0, \alpha/2)$ of $L$ when $L'(0) < 0$. -/
noncomputable def thetaZeroLH1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Classical.epsilon fun θ ↦ θ ∈ Set.Ioo 0 (alphaH1 x / 2) ∧ LH1Deriv x θ = 0

lemma existsUnique_thetaZeroLH1 {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ monotoneCone 2)
    (hx0 : x ≠ 0) (hlt : x 1 < x 0) (hderiv_neg : LH1Deriv x 0 < 0) :
    ∃! θ₀ : ℝ, θ₀ ∈ Set.Ioo 0 (alphaH1 x / 2) ∧ LH1Deriv x θ₀ = 0 := by
  have hα_pos : 0 < alphaH1 x := by
    rw [alphaH1_def, ite_eq_left hlt]
    have hx0_pos : 0 < x 0 := x0_pos_of_monotone_ne_zero hx hx0
    by_cases hx1 : x 1 = 0
    · exfalso
      rw [LH1Deriv_zero_val hx hx0, hx1] at hderiv_neg
      have hfac : 0 < 2 * Real.sqrt 2 / ‖x‖ ^ 2 :=
        div_pos (by positivity) (norm_sq_pos_of_ne_zero hx0)
      have hpos : 0 < x 0 ^ 2 - 0 ^ 2 - x 0 * 0 := by
        have := sq_pos_of_pos hx0_pos; linarith
      linarith [mul_pos hfac hpos]
    · have hκ_pos : 0 < x 1 / x 0 :=
        div_pos (lt_of_le_of_ne (hx.1 1) (Ne.symm hx1)) hx0_pos
      have hκ1 : x 1 / x 0 < 1 := (div_lt_one hx0_pos).mpr hlt
      exact Real.arctan_pos.mpr (div_pos (mul_pos two_pos hκ_pos) (by nlinarith))
  have hhalf_pos : 0 < alphaH1 x / 2 := half_pos hα_pos
  have hcont : ContinuousOn (LH1Deriv x) (Set.Icc 0 (alphaH1 x / 2)) := fun θ hθ ↦
    (hasDerivAt_LH1Deriv (cos_theta_add_pi_div_four_pos_of_Icc hlt
      hθ).ne').continuousAt.continuousWithinAt
  have hpos_end := LH1Deriv_halfAlpha_pos hlt hx
  have hmem : (0 : ℝ) ∈ Set.Icc (LH1Deriv x 0) (LH1Deriv x (alphaH1 x / 2)) :=
    ⟨hderiv_neg.le, hpos_end.le⟩
  obtain ⟨θ₀, hθ₀_icc, hθ₀_eq⟩ := intermediate_value_Icc hhalf_pos.le hcont hmem
  have hθ₀_ioo : θ₀ ∈ Set.Ioo 0 (alphaH1 x / 2) := by
    refine ⟨lt_of_le_of_ne hθ₀_icc.1 fun h0 ↦ ?_, lt_of_le_of_ne hθ₀_icc.2 fun h1 ↦ ?_⟩
    · rw [← h0] at hθ₀_eq; linarith
    · rw [← h1] at hpos_end; linarith
  refine ⟨θ₀, ⟨hθ₀_ioo, hθ₀_eq⟩, fun θ' ⟨hθ'_ioo, hθ'_eq⟩ ↦ ?_⟩
  have hsm : StrictMonoOn (LH1Deriv x) (Set.Icc 0 (alphaH1 x / 2)) := by
    have hdiff : DifferentiableOn ℝ (LH1Deriv x) (Set.Icc 0 (alphaH1 x / 2)) := fun θ hθ ↦
      (hasDerivAt_LH1Deriv
        (cos_theta_add_pi_div_four_pos_of_Icc hlt hθ).ne').differentiableAt.differentiableWithinAt
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hdiff.continuousOn fun θ hθ ↦ ?_
    have hθ_icc : θ ∈ Set.Icc 0 (alphaH1 x / 2) := interior_subset hθ
    rw [(hasDerivAt_LH1Deriv (cos_theta_add_pi_div_four_pos_of_Icc hlt hθ_icc).ne').deriv]
    exact LH1Deriv2_pos hx hx0 hlt hθ_icc
  exact hsm.injOn (Set.Ioo_subset_Icc_self hθ'_ioo) (Set.Ioo_subset_Icc_self hθ₀_ioo)
    (hθ'_eq.trans hθ₀_eq.symm)

lemma thetaZeroLH1_spec {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ monotoneCone 2)
    (hx0 : x ≠ 0) (hlt : x 1 < x 0) (hderiv_neg : LH1Deriv x 0 < 0) :
    thetaZeroLH1 x ∈ Set.Ioo 0 (alphaH1 x / 2) ∧ LH1Deriv x (thetaZeroLH1 x) = 0 :=
  Classical.epsilon_spec (existsUnique_thetaZeroLH1 hx hx0 hlt hderiv_neg).exists

lemma thetaZeroLH1_unique {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ monotoneCone 2)
    (hx0 : x ≠ 0) (hlt : x 1 < x 0) (hderiv_neg : LH1Deriv x 0 < 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (alphaH1 x / 2)) (hder : LH1Deriv x θ = 0) :
    θ = thetaZeroLH1 x :=
  (existsUnique_thetaZeroLH1 hx hx0 hlt hderiv_neg).unique ⟨hθ, hder⟩
    (thetaZeroLH1_spec hx hx0 hlt hderiv_neg)

/-- Unique root $\theta_1$ of $L$ in the interval `(a, alphaH1 x / 2)`. -/
noncomputable def thetaOneLH1 (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (a : ℝ) : ℝ :=
  Classical.epsilon fun θ ↦ θ ∈ Set.Ioo a (alphaH1 x / 2) ∧ LH1 ρ x θ = 0

lemma existsUnique_root_LH1_Ioo {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x ≠ 0) (hlt : x 1 < x 0)
    {a : ℝ} (ha0 : 0 ≤ a) (ha_lt : a < alphaH1 x / 2)
    (ha_neg : LH1 ρ x a < 0)
    (hstrict_pos : ∀ t ∈ Set.Ioo a (alphaH1 x / 2), 0 < LH1Deriv x t) :
    ∃! θ₁ : ℝ, θ₁ ∈ Set.Ioo a (alphaH1 x / 2) ∧ LH1 ρ x θ₁ = 0 := by
  have hcont : ContinuousOn (LH1 ρ x) (Set.Icc a (alphaH1 x / 2)) := fun θ hθ ↦
    (hasDerivAt_LH1 (cos_theta_add_pi_div_four_pos_of_Icc hlt
      ⟨ha0.trans hθ.1, hθ.2⟩).ne').continuousAt.continuousWithinAt
  have hpos_end := LH1_halfAlpha_pos hρ hx0
  obtain ⟨θ₁, hθ₁_icc, hθ₁_eq⟩ :=
    intermediate_value_Icc ha_lt.le hcont ⟨ha_neg.le, hpos_end.le⟩
  have hθ₁_ioo : θ₁ ∈ Set.Ioo a (alphaH1 x / 2) := by
    refine ⟨lt_of_le_of_ne hθ₁_icc.1 fun heq ↦ ?_, lt_of_le_of_ne hθ₁_icc.2 fun heq ↦ ?_⟩
    · rw [← heq] at hθ₁_eq; linarith
    · rw [← heq] at hpos_end; linarith
  have hsm : StrictMonoOn (LH1 ρ x) (Set.Icc a (alphaH1 x / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun θ hθ ↦ ?_
    have hθ_ioo : θ ∈ Set.Ioo a (alphaH1 x / 2) := by rwa [interior_Icc] at hθ
    have hθ_icc : θ ∈ Set.Icc 0 (alphaH1 x / 2) :=
      ⟨ha0.trans hθ_ioo.1.le, hθ_ioo.2.le⟩
    rw [(hasDerivAt_LH1 (cos_theta_add_pi_div_four_pos_of_Icc hlt hθ_icc).ne').deriv]
    exact hstrict_pos θ hθ_ioo
  exact ⟨θ₁, ⟨hθ₁_ioo, hθ₁_eq⟩, fun θ' ⟨hθ', hθ'_eq⟩ ↦
    hsm.injOn (Set.Ioo_subset_Icc_self hθ') (Set.Ioo_subset_Icc_self hθ₁_ioo)
      (hθ'_eq.trans hθ₁_eq.symm)⟩

/-- Optimal angle $\theta^\star \in [0, \alpha/2]$ solving the $\mathbf{w}$-step of `h1`
on $\mathbb{R}^2_\downarrow$ for $x_1 < x_0$. -/
noncomputable def thetaStarH1 (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if ρ * x 0 * x 1 < 1 then
    if x 1 / x 0 ≤ (Real.sqrt 5 - 1) / 2 then 0
    else if 0 ≤ LH1 ρ x (thetaZeroLH1 x) then 0
    else
      let θ₁ := thetaOneLH1 ρ x (thetaZeroLH1 x)
      if QH1 ρ x 0 ≤ QH1 ρ x θ₁ then 0 else θ₁
  else if ρ * x 0 * x 1 = 1 then
    if x 1 / x 0 ≤ (Real.sqrt 5 - 1) / 2 then 0 else thetaOneLH1 ρ x 0
  else thetaOneLH1 ρ x 0

lemma thetaStarH1_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    thetaStarH1 ρ x =
      if ρ * x 0 * x 1 < 1 then
        if x 1 / x 0 ≤ (Real.sqrt 5 - 1) / 2 then 0
        else if 0 ≤ LH1 ρ x (thetaZeroLH1 x) then 0
        else
          let θ₁ := thetaOneLH1 ρ x (thetaZeroLH1 x)
          if QH1 ρ x 0 ≤ QH1 ρ x θ₁ then 0 else θ₁
      else if ρ * x 0 * x 1 = 1 then
        if x 1 / x 0 ≤ (Real.sqrt 5 - 1) / 2 then 0 else thetaOneLH1 ρ x 0
      else thetaOneLH1 ρ x 0 :=
  rfl

/-- Optimal unit vector $\mathbf{w}^\star = (\cos \theta^\star, \sin \theta^\star)^\top$
for the $\mathbf{w}$-step of $h_1$ on $\mathbb{R}^2_\downarrow$. -/
noncomputable def wStarH1 (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  wThetaH1 (thetaStarH1 ρ x)

lemma wStarH1_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    wStarH1 ρ x = wThetaH1 (thetaStarH1 ρ x) := rfl

private lemma QH1_lt_of_LH1_pos {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x ≠ 0) (hlt : x 1 < x 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ alphaH1 x / 2)
    (hpos : ∀ t ∈ Set.Ioo a b, 0 < LH1 ρ x t) :
    StrictMonoOn (QH1 ρ x) (Set.Icc a b) := by
  have hdiff : DifferentiableOn ℝ (QH1 ρ x) (Set.Icc a b) :=
    fun θ _ ↦ (hasDerivAt_QH1 ρ x θ).differentiableAt.differentiableWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hdiff.continuousOn fun θ hθ ↦ ?_
  have hθ_ioo : θ ∈ Set.Ioo a b := by rwa [interior_Icc] at hθ
  have hθ_icc : θ ∈ Set.Icc 0 (alphaH1 x / 2) := ⟨ha.trans hθ_ioo.1.le, hθ_ioo.2.le.trans hb⟩
  have hcos_pos := cos_theta_add_pi_div_four_pos_of_Icc hlt hθ_icc
  rw [deriv_QH1_eq_LH1 hρ.ne' hx0 hcos_pos.ne']
  exact mul_pos (mul_pos (mul_pos (mul_pos (by positivity) hρ) (norm_sq_pos_of_ne_zero hx0))
    hcos_pos) (hpos θ hθ_ioo)

private lemma QH1_strictAnti_of_LH1_neg {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x ≠ 0) (hlt : x 1 < x 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ alphaH1 x / 2)
    (hneg : ∀ t ∈ Set.Ioo a b, LH1 ρ x t < 0) :
    StrictAntiOn (QH1 ρ x) (Set.Icc a b) := by
  have hdiff : DifferentiableOn ℝ (QH1 ρ x) (Set.Icc a b) :=
    fun θ _ ↦ (hasDerivAt_QH1 ρ x θ).differentiableAt.differentiableWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hdiff.continuousOn fun θ hθ ↦ ?_
  have hθ_ioo : θ ∈ Set.Ioo a b := by rwa [interior_Icc] at hθ
  have hθ_icc : θ ∈ Set.Icc 0 (alphaH1 x / 2) := ⟨ha.trans hθ_ioo.1.le, hθ_ioo.2.le.trans hb⟩
  have hcos_pos := cos_theta_add_pi_div_four_pos_of_Icc hlt hθ_icc
  rw [deriv_QH1_eq_LH1 hρ.ne' hx0 hcos_pos.ne']
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (mul_pos (by positivity) hρ)
    (norm_sq_pos_of_ne_zero hx0)) hcos_pos) (hneg θ hθ_ioo)

private lemma LH1Deriv_strictMonoOn {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ monotoneCone 2) (hx0 : x ≠ 0) (hlt : x 1 < x 0) :
    StrictMonoOn (LH1Deriv x) (Set.Icc 0 (alphaH1 x / 2)) := by
  have hdiff : DifferentiableOn ℝ (LH1Deriv x) (Set.Icc 0 (alphaH1 x / 2)) := fun θ hθ ↦
    (hasDerivAt_LH1Deriv
      (cos_theta_add_pi_div_four_pos_of_Icc hlt hθ).ne').differentiableAt.differentiableWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hdiff.continuousOn fun θ hθ ↦ ?_
  have hθ_icc : θ ∈ Set.Icc 0 (alphaH1 x / 2) := interior_subset hθ
  rw [(hasDerivAt_LH1Deriv (cos_theta_add_pi_div_four_pos_of_Icc hlt hθ_icc).ne').deriv]
  exact LH1Deriv2_pos hx hx0 hlt hθ_icc

private lemma LH1Deriv_pos_on_Ioi_of_nonneg {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ monotoneCone 2) (hx0 : x ≠ 0) (hlt : x 1 < x 0) (h0 : 0 ≤ LH1Deriv x 0)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 (alphaH1 x / 2)) :
    0 < LH1Deriv x t := by
  have hsm := LH1Deriv_strictMonoOn hx hx0 hlt
  have hα_pos : 0 < alphaH1 x := by linarith [ht.1, ht.2]
  have hlt_der : LH1Deriv x 0 < LH1Deriv x t :=
    hsm ⟨le_rfl, (half_pos hα_pos).le⟩ ⟨ht.1.le, ht.2⟩ ht.1
  linarith

private lemma strictMonoOn_LH1_of_LH1Deriv_nonneg {ρ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ monotoneCone 2) (hx0 : x ≠ 0) (hlt : x 1 < x 0) (h0 : 0 ≤ LH1Deriv x 0) :
    StrictMonoOn (LH1 ρ x) (Set.Icc 0 (alphaH1 x / 2)) := by
  have hcont : ContinuousOn (LH1 ρ x) (Set.Icc 0 (alphaH1 x / 2)) := fun θ hθ ↦
    (hasDerivAt_LH1 (cos_theta_add_pi_div_four_pos_of_Icc hlt
      hθ).ne').continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun θ hθ ↦ ?_
  have hθ_ioo : θ ∈ Set.Ioo 0 (alphaH1 x / 2) := by rwa [interior_Icc] at hθ
  have hθ_icc : θ ∈ Set.Icc 0 (alphaH1 x / 2) := Set.Ioo_subset_Icc_self hθ_ioo
  rw [(hasDerivAt_LH1 (cos_theta_add_pi_div_four_pos_of_Icc hlt hθ_icc).ne').deriv]
  exact LH1Deriv_pos_on_Ioi_of_nonneg hx hx0 hlt h0 ⟨hθ_ioo.1, hθ_ioo.2.le⟩

lemma thetaStarH1_mem_Icc_halfAlpha {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ monotoneCone 2) (hx0 : x ≠ 0) (hlt : x 1 < x 0) :
    thetaStarH1 ρ x ∈ Set.Icc 0 (alphaH1 x / 2) := by
  have hα_nn : 0 ≤ alphaH1 x := alphaH1_nonneg hx
  have hhalf_nn : 0 ≤ alphaH1 x / 2 := by positivity
  rw [thetaStarH1]
  by_cases hlt_p : ρ * x 0 * x 1 < 1
  · rw [ite_eq_left hlt_p]
    by_cases hκ_le : x 1 / x 0 ≤ (Real.sqrt 5 - 1) / 2
    · rw [ite_eq_left hκ_le]; exact ⟨le_rfl, hhalf_nn⟩
    · rw [ite_eq_right hκ_le]
      by_cases hL0_nn : 0 ≤ LH1 ρ x (thetaZeroLH1 x)
      · rw [ite_eq_left hL0_nn]; exact ⟨le_rfl, hhalf_nn⟩
      · rw [ite_eq_right hL0_nn]
        dsimp only
        split_ifs
        · exact ⟨le_rfl, hhalf_nn⟩
        · have hder_neg : LH1Deriv x 0 < 0 :=
            not_le.mp ((LH1Deriv_zero_nonneg_iff hx hx0 hlt).not.mpr hκ_le)
          obtain ⟨hθ₀_ioo, _⟩ := thetaZeroLH1_spec hx hx0 hlt hder_neg
          have hsm_der := LH1Deriv_strictMonoOn hx hx0 hlt
          have hpos_der : ∀ t ∈ Set.Ioo (thetaZeroLH1 x) (alphaH1 x / 2), 0 < LH1Deriv x t :=
            fun t ht ↦ by
              have := hsm_der (Set.Ioo_subset_Icc_self hθ₀_ioo)
                ⟨hθ₀_ioo.1.le.trans ht.1.le, ht.2.le⟩ ht.1
              linarith
          have hL0_neg : LH1 ρ x (thetaZeroLH1 x) < 0 := not_le.mp hL0_nn
          have hspec := Classical.epsilon_spec
            (existsUnique_root_LH1_Ioo hρ hx0 hlt hθ₀_ioo.1.le hθ₀_ioo.2 hL0_neg hpos_der).exists
          exact ⟨hθ₀_ioo.1.le.trans hspec.1.1.le, hspec.1.2.le⟩
  · rw [ite_eq_right hlt_p]
    by_cases heq_p : ρ * x 0 * x 1 = 1
    · rw [ite_eq_left heq_p]
      by_cases hκ_le2 : x 1 / x 0 ≤ (Real.sqrt 5 - 1) / 2
      · rw [ite_eq_left hκ_le2]; exact ⟨le_rfl, hhalf_nn⟩
      · rw [ite_eq_right hκ_le2]
        have hder_neg : LH1Deriv x 0 < 0 :=
          not_le.mp ((LH1Deriv_zero_nonneg_iff hx hx0 hlt).not.mpr hκ_le2)
        obtain ⟨hθ₀_ioo, _⟩ := thetaZeroLH1_spec hx hx0 hlt hder_neg
        have hL0_eq : LH1 ρ x 0 = 0 := by
          rw [LH1_zero_val hρ hx hx0, heq_p, sub_self, mul_zero]
        have hcont : ContinuousOn (LH1 ρ x) (Set.Icc 0 (alphaH1 x / 2)) := fun θ hθ ↦
          (hasDerivAt_LH1 (cos_theta_add_pi_div_four_pos_of_Icc hlt
            hθ).ne').continuousAt.continuousWithinAt
        have hanti : StrictAntiOn (LH1 ρ x) (Set.Icc 0 (thetaZeroLH1 x)) := by
          refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
            (hcont.mono (Set.Icc_subset_Icc_right hθ₀_ioo.2.le)) fun θ hθ ↦ ?_
          have hθ_ioo : θ ∈ Set.Ioo 0 (thetaZeroLH1 x) := by rwa [interior_Icc] at hθ
          have hθ_icc : θ ∈ Set.Icc 0 (alphaH1 x / 2) :=
            ⟨hθ_ioo.1.le, hθ_ioo.2.le.trans hθ₀_ioo.2.le⟩
          rw [(hasDerivAt_LH1 (cos_theta_add_pi_div_four_pos_of_Icc hlt hθ_icc).ne').deriv]
          have := (LH1Deriv_strictMonoOn hx hx0 hlt) hθ_icc (Set.Ioo_subset_Icc_self hθ₀_ioo)
            hθ_ioo.2
          linarith
        have hLθ₀_neg : LH1 ρ x (thetaZeroLH1 x) < 0 := by
          have := hanti ⟨le_rfl, hθ₀_ioo.1.le⟩ ⟨hθ₀_ioo.1.le, le_rfl⟩ hθ₀_ioo.1
          linarith
        have hsm_der := LH1Deriv_strictMonoOn hx hx0 hlt
        have hpos_der : ∀ t ∈ Set.Ioo (thetaZeroLH1 x) (alphaH1 x / 2), 0 < LH1Deriv x t :=
          fun t ht ↦ by
            have := hsm_der (Set.Ioo_subset_Icc_self hθ₀_ioo)
              ⟨hθ₀_ioo.1.le.trans ht.1.le, ht.2.le⟩ ht.1
            linarith
        obtain ⟨θ₁, hθ₁_ioo, hθ₁_eq⟩ :=
          (existsUnique_root_LH1_Ioo hρ hx0 hlt hθ₀_ioo.1.le hθ₀_ioo.2 hLθ₀_neg hpos_der).exists
        have hex : ∃ θ ∈ Set.Ioo 0 (alphaH1 x / 2), LH1 ρ x θ = 0 :=
          ⟨θ₁, ⟨hθ₀_ioo.1.trans hθ₁_ioo.1, hθ₁_ioo.2⟩, hθ₁_eq⟩
        have hspec := Classical.epsilon_spec hex
        exact ⟨hspec.1.1.le, hspec.1.2.le⟩
    · rw [ite_eq_right heq_p]
      have hL0_neg : LH1 ρ x 0 < 0 := by
        rw [LH1_zero_val hρ hx hx0]
        have hgt : 1 < ρ * x 0 * x 1 := lt_of_le_of_ne (not_lt.mp hlt_p) (Ne.symm heq_p)
        have hfac : 0 < 2 * Real.sqrt 2 / (ρ * ‖x‖ ^ 2) :=
          div_pos (by positivity) (mul_pos hρ (norm_sq_pos_of_ne_zero hx0))
        exact mul_neg_of_pos_of_neg hfac (sub_neg.mpr hgt)
      have hα_pos : 0 < alphaH1 x := by
        have hx1_pos : 0 < x 1 := by
          have hgt : 1 < ρ * x 0 * x 1 := lt_of_le_of_ne (not_lt.mp hlt_p) (Ne.symm heq_p)
          by_contra hx1_le
          have hx1_eq : x 1 = 0 := le_antisymm (not_lt.mp hx1_le) (hx.1 1)
          rw [hx1_eq, mul_zero] at hgt; linarith
        have hx0_pos : 0 < x 0 := x0_pos_of_monotone_ne_zero hx hx0
        rw [alphaH1_def, ite_eq_left hlt]
        have hκ1 : x 1 / x 0 < 1 := (div_lt_one hx0_pos).mpr hlt
        exact Real.arctan_pos.mpr (div_pos (mul_pos two_pos (div_pos hx1_pos hx0_pos))
          (by nlinarith [div_nonneg hx1_pos.le hx0_pos.le]))
      have hcont : ContinuousOn (LH1 ρ x) (Set.Icc 0 (alphaH1 x / 2)) := fun θ hθ ↦
        (hasDerivAt_LH1 (cos_theta_add_pi_div_four_pos_of_Icc hlt
          hθ).ne').continuousAt.continuousWithinAt
      obtain ⟨θ₁, hθ₁_icc, hθ₁_eq⟩ := intermediate_value_Icc (half_pos hα_pos).le hcont
        ⟨hL0_neg.le, (LH1_halfAlpha_pos hρ hx0).le⟩
      have hθ₁_ioo : θ₁ ∈ Set.Ioo 0 (alphaH1 x / 2) := by
        refine ⟨lt_of_le_of_ne hθ₁_icc.1 fun h0 ↦ ?_, lt_of_le_of_ne hθ₁_icc.2 fun h1 ↦ ?_⟩
        · rw [← h0] at hθ₁_eq; linarith
        · have hp := LH1_halfAlpha_pos hρ hx0 (ρ := ρ); rw [← h1] at hp; linarith
      have hex : ∃ θ ∈ Set.Ioo 0 (alphaH1 x / 2), LH1 ρ x θ = 0 := ⟨θ₁, hθ₁_ioo, hθ₁_eq⟩
      have hspec := Classical.epsilon_spec hex
      exact ⟨hspec.1.1.le, hspec.1.2.le⟩

/-- Complete minimization of `QH1 ρ x` on `[0, π/2]`. -/
theorem isMinOn_QH1_thetaStarH1 {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ monotoneCone 2) (hx0 : x ≠ 0) (hlt : x 1 < x 0) :
    IsMinOn (QH1 ρ x) (Set.Icc 0 (Real.pi / 2)) (thetaStarH1 ρ x) ∧
    (∀ θ ∈ Set.Icc 0 (Real.pi / 2),
      QH1 ρ x θ = QH1 ρ x (thetaStarH1 ρ x) →
        θ ∈ Set.Icc 0 (alphaH1 x / 2) ∧
        (θ = thetaStarH1 ρ x ∨
          (ρ * x 0 * x 1 < 1 ∧ (Real.sqrt 5 - 1) / 2 < x 1 / x 0 ∧
            LH1 ρ x (thetaZeroLH1 x) < 0 ∧
            QH1 ρ x 0 = QH1 ρ x (thetaOneLH1 ρ x (thetaZeroLH1 x)) ∧
            (θ = 0 ∨ θ = thetaOneLH1 ρ x (thetaZeroLH1 x))))) := by
  have hα_nn : 0 ≤ alphaH1 x := alphaH1_nonneg hx
  have hα_lt : alphaH1 x < Real.pi / 2 := alphaH1_lt_pi_div_two hlt
  have hhalf_le : alphaH1 x / 2 ≤ Real.pi / 4 := by linarith
  have hsm_mid := QH1_strictMonoOn_halfAlpha_pi_div_four hρ hx hlt
  have hmin_to_pi2 : ∀ θStar ∈ Set.Icc 0 (alphaH1 x / 2),
      IsMinOn (QH1 ρ x) (Set.Icc 0 (alphaH1 x / 2)) θStar →
      IsMinOn (QH1 ρ x) (Set.Icc 0 (Real.pi / 2)) θStar ∧
      ∀ θ ∈ Set.Icc 0 (Real.pi / 2), QH1 ρ x θ = QH1 ρ x θStar →
        θ ∈ Set.Icc 0 (alphaH1 x / 2) := by
    intro θStar hθStar_icc hmin_sub
    have hmin_pi4 : IsMinOn (QH1 ρ x) (Set.Icc 0 (Real.pi / 4)) θStar ∧
        ∀ θ ∈ Set.Icc 0 (Real.pi / 4), QH1 ρ x θ = QH1 ρ x θStar →
          θ ∈ Set.Icc 0 (alphaH1 x / 2) := by
      refine ⟨fun θ hθ ↦ ?_, fun θ hθ heq ↦ ?_⟩
      · rcases le_or_gt θ (alphaH1 x / 2) with hle | hgt
        · exact hmin_sub ⟨hθ.1, hle⟩
        · have h1 : QH1 ρ x θStar ≤ QH1 ρ x (alphaH1 x / 2) :=
            hmin_sub ⟨by positivity, le_rfl⟩
          have h2 : QH1 ρ x (alphaH1 x / 2) < QH1 ρ x θ :=
            hsm_mid ⟨le_rfl, hhalf_le⟩ ⟨hgt.le, hθ.2⟩ hgt
          exact h1.trans h2.le
      · by_contra hnot
        have hgt : alphaH1 x / 2 < θ := lt_of_not_ge fun hle ↦ hnot ⟨hθ.1, hle⟩
        have h1 : QH1 ρ x θStar ≤ QH1 ρ x (alphaH1 x / 2) :=
          hmin_sub ⟨by positivity, le_rfl⟩
        have h2 : QH1 ρ x (alphaH1 x / 2) < QH1 ρ x θ :=
          hsm_mid ⟨le_rfl, hhalf_le⟩ ⟨hgt.le, hθ.2⟩ hgt
        linarith
    refine ⟨fun θ hθ ↦ ?_, fun θ hθ heq ↦ ?_⟩
    · rcases le_or_gt θ (Real.pi / 4) with hle | hgt
      · exact hmin_pi4.1 ⟨hθ.1, hle⟩
      · have hrefl := QH1_refl_lt hρ hx hlt ⟨hgt, hθ.2⟩
        have hpi4 : QH1 ρ x θStar ≤ QH1 ρ x (Real.pi / 2 - θ) :=
          hmin_pi4.1 ⟨by linarith [hθ.2], by linarith [hgt]⟩
        exact hpi4.trans hrefl.le
    · rcases le_or_gt θ (Real.pi / 4) with hle | hgt
      · exact hmin_pi4.2 θ ⟨hθ.1, hle⟩ heq
      · exfalso
        have hrefl := QH1_refl_lt hρ hx hlt ⟨hgt, hθ.2⟩
        have hpi4 : QH1 ρ x θStar ≤ QH1 ρ x (Real.pi / 2 - θ) :=
          hmin_pi4.1 ⟨by linarith [hθ.2], by linarith [hgt]⟩
        linarith
  have hcont_L : ContinuousOn (LH1 ρ x) (Set.Icc 0 (alphaH1 x / 2)) := fun θ hθ ↦
    (hasDerivAt_LH1 (cos_theta_add_pi_div_four_pos_of_Icc hlt
      hθ).ne').continuousAt.continuousWithinAt
  have hfrom_Lpos : (∀ θ ∈ Set.Ioo 0 (alphaH1 x / 2), 0 < LH1 ρ x θ) →
      IsMinOn (QH1 ρ x) (Set.Icc 0 (alphaH1 x / 2)) 0 ∧
      ∀ θ ∈ Set.Icc 0 (alphaH1 x / 2), QH1 ρ x θ = QH1 ρ x 0 → θ = 0 := by
    intro hpos
    have hsm := QH1_lt_of_LH1_pos hρ hx0 hlt le_rfl le_rfl hpos
    refine ⟨fun θ hθ ↦ ?_, fun θ hθ heq ↦ ?_⟩
    · rcases eq_or_lt_of_le hθ.1 with rfl | hgt
      · exact le_rfl
      · exact (hsm ⟨le_rfl, by linarith [hθ.2]⟩ hθ hgt).le
    · by_contra hne
      have hgt : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hne)
      have := hsm ⟨le_rfl, by linarith [hθ.2]⟩ hθ hgt
      linarith
  have hfrom_Lneg_pos : ∀ {θ₁ : ℝ}, θ₁ ∈ Set.Ioo 0 (alphaH1 x / 2) →
      (∀ t ∈ Set.Ioo 0 θ₁, LH1 ρ x t < 0) →
      (∀ t ∈ Set.Ioo θ₁ (alphaH1 x / 2), 0 < LH1 ρ x t) →
      IsMinOn (QH1 ρ x) (Set.Icc 0 (alphaH1 x / 2)) θ₁ ∧
      ∀ θ ∈ Set.Icc 0 (alphaH1 x / 2), QH1 ρ x θ = QH1 ρ x θ₁ → θ = θ₁ := by
    intro θ₁ hθ₁ hneg hpos
    have hanti := QH1_strictAnti_of_LH1_neg hρ hx0 hlt le_rfl hθ₁.2.le hneg
    have hmono := QH1_lt_of_LH1_pos hρ hx0 hlt hθ₁.1.le le_rfl hpos
    refine ⟨fun θ hθ ↦ ?_, fun θ hθ heq ↦ ?_⟩
    · rcases le_total θ θ₁ with hle | hge
      · rcases eq_or_lt_of_le hle with rfl | hlt_t
        · exact le_rfl
        · exact (hanti ⟨hθ.1, hlt_t.le⟩ ⟨hθ₁.1.le, le_rfl⟩ hlt_t).le
      · rcases eq_or_lt_of_le hge with rfl | hgt_t
        · exact le_rfl
        · exact (hmono ⟨le_rfl, hθ₁.2.le⟩ ⟨hgt_t.le, hθ.2⟩ hgt_t).le
    · rcases lt_trichotomy θ θ₁ with hlt_t | rfl | hgt_t
      · have := hanti ⟨hθ.1, hlt_t.le⟩ ⟨hθ₁.1.le, le_rfl⟩ hlt_t; linarith
      · rfl
      · have := hmono ⟨le_rfl, hθ₁.2.le⟩ ⟨hgt_t.le, hθ.2⟩ hgt_t; linarith
  have hanti_and_mono_of_der_neg : ∀ {θ₀ : ℝ}, θ₀ ∈ Set.Ioo 0 (alphaH1 x / 2) →
      LH1Deriv x θ₀ = 0 →
      StrictAntiOn (LH1 ρ x) (Set.Icc 0 θ₀) ∧
      StrictMonoOn (LH1 ρ x) (Set.Icc θ₀ (alphaH1 x / 2)) := by
    intro θ₀ hθ₀ hθ₀_der
    have hsm_der := LH1Deriv_strictMonoOn hx hx0 hlt
    refine ⟨?_, ?_⟩
    · refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (hcont_L.mono (Set.Icc_subset_Icc_right hθ₀.2.le)) fun θ hθ ↦ ?_
      have hθ_ioo : θ ∈ Set.Ioo 0 θ₀ := by rwa [interior_Icc] at hθ
      have hθ_icc : θ ∈ Set.Icc 0 (alphaH1 x / 2) := ⟨hθ_ioo.1.le, hθ_ioo.2.le.trans hθ₀.2.le⟩
      rw [(hasDerivAt_LH1 (cos_theta_add_pi_div_four_pos_of_Icc hlt hθ_icc).ne').deriv]
      have := hsm_der hθ_icc (Set.Ioo_subset_Icc_self hθ₀) hθ_ioo.2
      linarith
    · refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (hcont_L.mono (Set.Icc_subset_Icc_left hθ₀.1.le)) fun θ hθ ↦ ?_
      have hθ_ioo : θ ∈ Set.Ioo θ₀ (alphaH1 x / 2) := by rwa [interior_Icc] at hθ
      have hθ_icc : θ ∈ Set.Icc 0 (alphaH1 x / 2) := ⟨hθ₀.1.le.trans hθ_ioo.1.le, hθ_ioo.2.le⟩
      rw [(hasDerivAt_LH1 (cos_theta_add_pi_div_four_pos_of_Icc hlt hθ_icc).ne').deriv]
      have := hsm_der (Set.Ioo_subset_Icc_self hθ₀) hθ_icc hθ_ioo.1
      linarith
  by_cases hlt_p : ρ * x 0 * x 1 < 1
  · have hL0_pos : 0 < LH1 ρ x 0 := by
      rw [LH1_zero_val hρ hx hx0]
      exact mul_pos (div_pos (by positivity) (mul_pos hρ (norm_sq_pos_of_ne_zero hx0)))
        (sub_pos.mpr hlt_p)
    by_cases hκ_le : x 1 / x 0 ≤ (Real.sqrt 5 - 1) / 2
    · have hθ_eq : thetaStarH1 ρ x = 0 := by
        rw [thetaStarH1, ite_eq_left hlt_p, ite_eq_left hκ_le]
      rw [hθ_eq]
      have hder0 : 0 ≤ LH1Deriv x 0 := (LH1Deriv_zero_nonneg_iff hx hx0 hlt).mpr hκ_le
      have hsm_L := strictMonoOn_LH1_of_LH1Deriv_nonneg (ρ := ρ) hx hx0 hlt hder0
      have hL_pos : ∀ θ ∈ Set.Ioo 0 (alphaH1 x / 2), 0 < LH1 ρ x θ := fun θ hθ ↦ by
        have := hsm_L ⟨le_rfl, by linarith [hθ.1, hθ.2]⟩ (Set.Ioo_subset_Icc_self hθ) hθ.1
        linarith
      obtain ⟨hmin0, huniq0⟩ := hfrom_Lpos hL_pos
      obtain ⟨hmin_all, hmem_all⟩ := hmin_to_pi2 0 ⟨le_rfl, by positivity⟩ hmin0
      refine ⟨hmin_all, fun θ hθ heq ↦ ?_⟩
      have hθ_sub := hmem_all θ hθ heq
      exact ⟨hθ_sub, Or.inl (huniq0 θ hθ_sub heq)⟩
    · have hder_neg : LH1Deriv x 0 < 0 :=
        not_le.mp ((LH1Deriv_zero_nonneg_iff hx hx0 hlt).not.mpr hκ_le)
      obtain ⟨hθ₀_ioo, hθ₀_der⟩ := thetaZeroLH1_spec hx hx0 hlt hder_neg
      obtain ⟨hanti_L, hmono_L⟩ := hanti_and_mono_of_der_neg hθ₀_ioo hθ₀_der
      by_cases hL0_nn : 0 ≤ LH1 ρ x (thetaZeroLH1 x)
      · have hθ_eq : thetaStarH1 ρ x = 0 := by
          rw [thetaStarH1, ite_eq_left hlt_p, ite_eq_right hκ_le, ite_eq_left hL0_nn]
        rw [hθ_eq]
        have hL_pos_ne : ∀ θ ∈ Set.Ioo 0 (alphaH1 x / 2), θ ≠ thetaZeroLH1 x → 0 < LH1 ρ x θ :=
          fun θ hθ hne ↦ by
            rcases lt_or_gt_of_ne hne with hlt_z | hgt_z
            · have := hanti_L ⟨hθ.1.le, hlt_z.le⟩ ⟨hθ₀_ioo.1.le, le_rfl⟩ hlt_z
              linarith
            · have := hmono_L ⟨le_rfl, hθ₀_ioo.2.le⟩ ⟨hgt_z.le, hθ.2.le⟩ hgt_z
              linarith
        have hmin0 : IsMinOn (QH1 ρ x) (Set.Icc 0 (alphaH1 x / 2)) 0 ∧
            ∀ θ ∈ Set.Icc 0 (alphaH1 x / 2), QH1 ρ x θ = QH1 ρ x 0 → θ = 0 := by
          have hm1 := QH1_lt_of_LH1_pos hρ hx0 hlt le_rfl hθ₀_ioo.2.le
            (fun t ht ↦ hL_pos_ne t ⟨ht.1, ht.2.trans hθ₀_ioo.2⟩ ht.2.ne)
          have hm2 := QH1_lt_of_LH1_pos hρ hx0 hlt hθ₀_ioo.1.le le_rfl
            (fun t ht ↦ hL_pos_ne t ⟨hθ₀_ioo.1.trans ht.1, ht.2⟩ ht.1.ne')
          refine ⟨fun θ hθ ↦ ?_, fun θ hθ heq ↦ ?_⟩
          · rcases le_total θ (thetaZeroLH1 x) with hle | hge
            · rcases eq_or_lt_of_le hθ.1 with rfl | hgt0
              · exact le_rfl
              · exact (hm1 ⟨le_rfl, hθ₀_ioo.1.le⟩ ⟨hθ.1, hle⟩ hgt0).le
            · have h1 := hm1 ⟨le_rfl, hθ₀_ioo.1.le⟩ ⟨hθ₀_ioo.1.le, le_rfl⟩ hθ₀_ioo.1
              rcases eq_or_lt_of_le hge with rfl | hgt_z
              · exact h1.le
              · have h2 := hm2 ⟨le_rfl, hθ₀_ioo.2.le⟩ ⟨hge, hθ.2⟩ hgt_z
                exact (h1.trans h2).le
          · by_contra hne
            have hgt : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hne)
            rcases le_total θ (thetaZeroLH1 x) with hle | hge
            · have := hm1 ⟨le_rfl, hθ₀_ioo.1.le⟩ ⟨hθ.1, hle⟩ hgt; linarith
            · have h1 := hm1 ⟨le_rfl, hθ₀_ioo.1.le⟩ ⟨hθ₀_ioo.1.le, le_rfl⟩ hθ₀_ioo.1
              rcases eq_or_lt_of_le hge with rfl | hgt_z
              · linarith
              · have h2 := hm2 ⟨le_rfl, hθ₀_ioo.2.le⟩ ⟨hge, hθ.2⟩ hgt_z
                linarith
        obtain ⟨hmin_all, hmem_all⟩ := hmin_to_pi2 0 ⟨le_rfl, by positivity⟩ hmin0.1
        refine ⟨hmin_all, fun θ hθ heq ↦ ?_⟩
        have hθ_sub := hmem_all θ hθ heq
        exact ⟨hθ_sub, Or.inl (hmin0.2 θ hθ_sub heq)⟩
      · have hLθ₀_neg : LH1 ρ x (thetaZeroLH1 x) < 0 := not_le.mp hL0_nn
        have hpos_der : ∀ t ∈ Set.Ioo (thetaZeroLH1 x) (alphaH1 x / 2), 0 < LH1Deriv x t :=
          fun t ht ↦ by
            have := (LH1Deriv_strictMonoOn hx hx0 hlt) (Set.Ioo_subset_Icc_self hθ₀_ioo)
              ⟨hθ₀_ioo.1.le.trans ht.1.le, ht.2.le⟩ ht.1
            linarith
        have hex1 := existsUnique_root_LH1_Ioo hρ hx0 hlt hθ₀_ioo.1.le hθ₀_ioo.2 hLθ₀_neg hpos_der
        let θ₁ : ℝ := thetaOneLH1 ρ x (thetaZeroLH1 x)
        have hθ₁_spec : θ₁ ∈ Set.Ioo (thetaZeroLH1 x) (alphaH1 x / 2) ∧ LH1 ρ x θ₁ = 0 :=
          Classical.epsilon_spec hex1.exists
        have hex0 : ∃ θ₀' ∈ Set.Ioo 0 (thetaZeroLH1 x), LH1 ρ x θ₀' = 0 := by
          obtain ⟨θ₀', hθ₀'_icc, hθ₀'_eq⟩ := intermediate_value_Icc' hθ₀_ioo.1.le
            (hcont_L.mono (Set.Icc_subset_Icc_right hθ₀_ioo.2.le)) ⟨hLθ₀_neg.le, hL0_pos.le⟩
          refine ⟨θ₀', ⟨lt_of_le_of_ne hθ₀'_icc.1 fun h0 ↦ ?_,
            lt_of_le_of_ne hθ₀'_icc.2 fun h1 ↦ ?_⟩, hθ₀'_eq⟩
          · rw [← h0] at hθ₀'_eq; linarith
          · rw [h1] at hθ₀'_eq; linarith
        obtain ⟨θ₀', hθ₀'_ioo, hθ₀'_eq⟩ := hex0
        have hL_pos1 : ∀ t ∈ Set.Ioo 0 θ₀', 0 < LH1 ρ x t := fun t ht ↦ by
          have := hanti_L ⟨ht.1.le, ht.2.le.trans hθ₀'_ioo.2.le⟩
            ⟨hθ₀'_ioo.1.le, hθ₀'_ioo.2.le⟩ ht.2
          linarith
        have hL_neg1 : ∀ t ∈ Set.Ioo θ₀' (thetaZeroLH1 x), LH1 ρ x t < 0 := fun t ht ↦ by
          have := hanti_L ⟨hθ₀'_ioo.1.le, hθ₀'_ioo.2.le⟩
            ⟨hθ₀'_ioo.1.le.trans ht.1.le, ht.2.le⟩ ht.1
          linarith
        have hL_neg2 : ∀ t ∈ Set.Ioo (thetaZeroLH1 x) θ₁, LH1 ρ x t < 0 := fun t ht ↦ by
          have := hmono_L ⟨ht.1.le, ht.2.le.trans hθ₁_spec.1.2.le⟩
            ⟨hθ₁_spec.1.1.le, hθ₁_spec.1.2.le⟩ ht.2
          linarith
        have hL_pos2 : ∀ t ∈ Set.Ioo θ₁ (alphaH1 x / 2), 0 < LH1 ρ x t := fun t ht ↦ by
          have := hmono_L ⟨hθ₁_spec.1.1.le, hθ₁_spec.1.2.le⟩
            ⟨hθ₁_spec.1.1.le.trans ht.1.le, ht.2.le⟩ ht.1
          linarith
        have hmin_0_or_θ₁ : ∀ θ ∈ Set.Icc 0 (alphaH1 x / 2),
            min (QH1 ρ x 0) (QH1 ρ x θ₁) ≤ QH1 ρ x θ ∧
            (QH1 ρ x θ = min (QH1 ρ x 0) (QH1 ρ x θ₁) → θ = 0 ∨ θ = θ₁) := by
          intro θ hθ
          have hm_0_θ₀' := QH1_lt_of_LH1_pos hρ hx0 hlt le_rfl
            (hθ₀'_ioo.2.le.trans hθ₀_ioo.2.le) hL_pos1
          have hm_θ₀'_z := QH1_strictAnti_of_LH1_neg hρ hx0 hlt hθ₀'_ioo.1.le hθ₀_ioo.2.le
            hL_neg1
          have hm_z_θ₁ := QH1_strictAnti_of_LH1_neg hρ hx0 hlt hθ₀_ioo.1.le hθ₁_spec.1.2.le
            hL_neg2
          have hm_θ₁_end := QH1_lt_of_LH1_pos hρ hx0 hlt (hθ₀_ioo.1.le.trans hθ₁_spec.1.1.le)
            le_rfl hL_pos2
          rcases le_total θ θ₀' with h1 | h1
          · rcases eq_or_lt_of_le h1 with rfl | hlt1
            · have hq := hm_0_θ₀' ⟨le_rfl, hθ₀'_ioo.1.le⟩ ⟨hθ₀'_ioo.1.le, le_rfl⟩ hθ₀'_ioo.1
              refine ⟨(min_le_left _ _).trans hq.le, fun heq ↦ ?_⟩
              exfalso; have := min_le_left (QH1 ρ x 0) (QH1 ρ x θ₁); linarith
            · rcases eq_or_lt_of_le hθ.1 with rfl | hgt0
              · exact ⟨min_le_left _ _, fun _ ↦ Or.inl rfl⟩
              · have hq := hm_0_θ₀' ⟨le_rfl, hθ₀'_ioo.1.le⟩ ⟨hθ.1, h1⟩ hgt0
                refine ⟨(min_le_left _ _).trans hq.le, fun heq ↦ ?_⟩
                exfalso; have := min_le_left (QH1 ρ x 0) (QH1 ρ x θ₁); linarith
          · rcases le_total θ (thetaZeroLH1 x) with h2 | h2
            · have hq := hm_z_θ₁ ⟨le_rfl, hθ₁_spec.1.1.le⟩ ⟨hθ₁_spec.1.1.le, le_rfl⟩
                hθ₁_spec.1.1
              have hq' : QH1 ρ x (thetaZeroLH1 x) ≤ QH1 ρ x θ := by
                rcases eq_or_lt_of_le h2 with rfl | hlt2
                · exact le_rfl
                · exact (hm_θ₀'_z ⟨h1, h2⟩ ⟨hθ₀'_ioo.2.le, le_rfl⟩ hlt2).le
              have hlt_min : QH1 ρ x θ₁ < QH1 ρ x θ := by linarith
              refine ⟨(min_le_right _ _).trans hlt_min.le, fun heq ↦ ?_⟩
              exfalso; have := min_le_right (QH1 ρ x 0) (QH1 ρ x θ₁); linarith
            · rcases le_total θ θ₁ with h3 | h3
              · rcases eq_or_lt_of_le h3 with rfl | hlt3
                · exact ⟨min_le_right _ _, fun _ ↦ Or.inr rfl⟩
                · have hq := hm_z_θ₁ ⟨h2, h3⟩ ⟨hθ₁_spec.1.1.le, le_rfl⟩ hlt3
                  refine ⟨(min_le_right _ _).trans hq.le, fun heq ↦ ?_⟩
                  exfalso; have := min_le_right (QH1 ρ x 0) (QH1 ρ x θ₁); linarith
              · rcases eq_or_lt_of_le h3 with rfl | hgt3
                · exact ⟨min_le_right _ _, fun _ ↦ Or.inr rfl⟩
                · have hq := hm_θ₁_end ⟨le_rfl, hθ₁_spec.1.2.le⟩ ⟨h3, hθ.2⟩ hgt3
                  refine ⟨(min_le_right _ _).trans hq.le, fun heq ↦ ?_⟩
                  exfalso; have := min_le_right (QH1 ρ x 0) (QH1 ρ x θ₁); linarith
        by_cases hQ_le : QH1 ρ x 0 ≤ QH1 ρ x θ₁
        · have hθ_eq : thetaStarH1 ρ x = 0 := by
            rw [thetaStarH1, ite_eq_left hlt_p, ite_eq_right hκ_le, ite_eq_right hL0_nn]
            exact ite_eq_left hQ_le
          rw [hθ_eq]
          have hmin0 : IsMinOn (QH1 ρ x) (Set.Icc 0 (alphaH1 x / 2)) 0 := fun θ hθ ↦ by
            have := (hmin_0_or_θ₁ θ hθ).1; rwa [min_eq_left hQ_le] at this
          obtain ⟨hmin_all, hmem_all⟩ := hmin_to_pi2 0 ⟨le_rfl, by positivity⟩ hmin0
          refine ⟨hmin_all, fun θ hθ heq ↦ ?_⟩
          have hθ_sub := hmem_all θ hθ heq
          have heq_min : QH1 ρ x θ = min (QH1 ρ x 0) (QH1 ρ x θ₁) := by
            rwa [min_eq_left hQ_le]
          rcases (hmin_0_or_θ₁ θ hθ_sub).2 heq_min with rfl | rfl
          · exact ⟨hθ_sub, Or.inl rfl⟩
          · have hQ_eq : QH1 ρ x 0 = QH1 ρ x θ₁ := le_antisymm hQ_le heq.le
            exact ⟨hθ_sub, Or.inr ⟨hlt_p, not_le.mp hκ_le, hLθ₀_neg, hQ_eq, Or.inr rfl⟩⟩
        · have hQ_gt : QH1 ρ x θ₁ < QH1 ρ x 0 := not_le.mp hQ_le
          have hθ_eq : thetaStarH1 ρ x = θ₁ := by
            rw [thetaStarH1, ite_eq_left hlt_p, ite_eq_right hκ_le, ite_eq_right hL0_nn]
            exact ite_eq_right hQ_le
          rw [hθ_eq]
          have hmin1 : IsMinOn (QH1 ρ x) (Set.Icc 0 (alphaH1 x / 2)) θ₁ := fun θ hθ ↦ by
            have := (hmin_0_or_θ₁ θ hθ).1; rwa [min_eq_right hQ_gt.le] at this
          obtain ⟨hmin_all, hmem_all⟩ :=
            hmin_to_pi2 θ₁ ⟨hθ₀_ioo.1.le.trans hθ₁_spec.1.1.le, hθ₁_spec.1.2.le⟩ hmin1
          refine ⟨hmin_all, fun θ hθ heq ↦ ?_⟩
          have hθ_sub := hmem_all θ hθ heq
          have heq_min : QH1 ρ x θ = min (QH1 ρ x 0) (QH1 ρ x θ₁) := by
            rwa [min_eq_right hQ_gt.le]
          rcases (hmin_0_or_θ₁ θ hθ_sub).2 heq_min with rfl | rfl
          · exact absurd heq hQ_gt.ne'
          · exact ⟨hθ_sub, Or.inl rfl⟩
  · have hge_p : 1 ≤ ρ * x 0 * x 1 := not_lt.mp hlt_p
    by_cases heq_p : ρ * x 0 * x 1 = 1
    · have hL0_eq : LH1 ρ x 0 = 0 := by
        rw [LH1_zero_val hρ hx hx0, heq_p, sub_self, mul_zero]
      by_cases hκ_le : x 1 / x 0 ≤ (Real.sqrt 5 - 1) / 2
      · have hθ_eq : thetaStarH1 ρ x = 0 := by
          rw [thetaStarH1, ite_eq_right hlt_p, ite_eq_left heq_p, ite_eq_left hκ_le]
        rw [hθ_eq]
        have hder0 : 0 ≤ LH1Deriv x 0 := (LH1Deriv_zero_nonneg_iff hx hx0 hlt).mpr hκ_le
        have hsm_L := strictMonoOn_LH1_of_LH1Deriv_nonneg (ρ := ρ) hx hx0 hlt hder0
        have hL_pos : ∀ θ ∈ Set.Ioo 0 (alphaH1 x / 2), 0 < LH1 ρ x θ := fun θ hθ ↦ by
          have := hsm_L ⟨le_rfl, by linarith [hθ.1, hθ.2]⟩ (Set.Ioo_subset_Icc_self hθ) hθ.1
          linarith
        obtain ⟨hmin0, huniq0⟩ := hfrom_Lpos hL_pos
        obtain ⟨hmin_all, hmem_all⟩ := hmin_to_pi2 0 ⟨le_rfl, by positivity⟩ hmin0
        refine ⟨hmin_all, fun θ hθ heq ↦ ?_⟩
        have hθ_sub := hmem_all θ hθ heq
        exact ⟨hθ_sub, Or.inl (huniq0 θ hθ_sub heq)⟩
      · have hθ_eq : thetaStarH1 ρ x = thetaOneLH1 ρ x 0 := by
          rw [thetaStarH1, ite_eq_right hlt_p, ite_eq_left heq_p, ite_eq_right hκ_le]
        have hder_neg : LH1Deriv x 0 < 0 :=
          not_le.mp ((LH1Deriv_zero_nonneg_iff hx hx0 hlt).not.mpr hκ_le)
        obtain ⟨hθ₀_ioo, hθ₀_der⟩ := thetaZeroLH1_spec hx hx0 hlt hder_neg
        obtain ⟨hanti_L, hmono_L⟩ := hanti_and_mono_of_der_neg hθ₀_ioo hθ₀_der
        have hLθ₀_neg : LH1 ρ x (thetaZeroLH1 x) < 0 := by
          have := hanti_L ⟨le_rfl, hθ₀_ioo.1.le⟩ ⟨hθ₀_ioo.1.le, le_rfl⟩ hθ₀_ioo.1
          linarith
        have hpos_der : ∀ t ∈ Set.Ioo (thetaZeroLH1 x) (alphaH1 x / 2), 0 < LH1Deriv x t :=
          fun t ht ↦ by
            have := (LH1Deriv_strictMonoOn hx hx0 hlt) (Set.Ioo_subset_Icc_self hθ₀_ioo)
              ⟨hθ₀_ioo.1.le.trans ht.1.le, ht.2.le⟩ ht.1
            linarith
        obtain ⟨θ₁, hθ₁_spec, hθ₁_uniq⟩ :=
          existsUnique_root_LH1_Ioo hρ hx0 hlt hθ₀_ioo.1.le hθ₀_ioo.2 hLθ₀_neg hpos_der
        have hroot_ioo : ∀ θ ∈ Set.Ioo 0 (alphaH1 x / 2), LH1 ρ x θ = 0 ↔ θ = θ₁ := by
          intro θ hθ
          constructor
          · intro hL
            rcases lt_trichotomy θ (thetaZeroLH1 x) with hlt_z | rfl | hgt_z
            · have := hanti_L ⟨le_rfl, hθ₀_ioo.1.le⟩ ⟨hθ.1.le, hlt_z.le⟩ hθ.1
              linarith
            · linarith
            · exact hθ₁_uniq θ ⟨⟨hgt_z, hθ.2⟩, hL⟩
          · rintro rfl; exact hθ₁_spec.2
        have hε_eq : thetaOneLH1 ρ x 0 = θ₁ := by
          have hex : ∃ θ ∈ Set.Ioo 0 (alphaH1 x / 2), LH1 ρ x θ = 0 :=
            ⟨θ₁, ⟨hθ₀_ioo.1.trans hθ₁_spec.1.1, hθ₁_spec.1.2⟩, hθ₁_spec.2⟩
          have hspec := Classical.epsilon_spec hex
          exact (hroot_ioo _ hspec.1).mp hspec.2
        rw [hθ_eq, hε_eq]
        have hL_neg : ∀ t ∈ Set.Ioo 0 θ₁, LH1 ρ x t < 0 := fun t ht ↦ by
          rcases lt_trichotomy t (thetaZeroLH1 x) with hlt_z | rfl | hgt_z
          · have := hanti_L ⟨le_rfl, hθ₀_ioo.1.le⟩ ⟨ht.1.le, hlt_z.le⟩ ht.1; linarith
          · exact hLθ₀_neg
          · have := hmono_L ⟨hgt_z.le, ht.2.le.trans hθ₁_spec.1.2.le⟩
              ⟨hθ₁_spec.1.1.le, hθ₁_spec.1.2.le⟩ ht.2
            linarith [hθ₁_spec.2]
        have hL_pos : ∀ t ∈ Set.Ioo θ₁ (alphaH1 x / 2), 0 < LH1 ρ x t := fun t ht ↦ by
          have := hmono_L ⟨hθ₁_spec.1.1.le, hθ₁_spec.1.2.le⟩
            ⟨hθ₁_spec.1.1.le.trans ht.1.le, ht.2.le⟩ ht.1
          linarith [hθ₁_spec.2]
        obtain ⟨hmin1, huniq1⟩ :=
          hfrom_Lneg_pos ⟨hθ₀_ioo.1.trans hθ₁_spec.1.1, hθ₁_spec.1.2⟩ hL_neg hL_pos
        obtain ⟨hmin_all, hmem_all⟩ :=
          hmin_to_pi2 θ₁ ⟨(hθ₀_ioo.1.trans hθ₁_spec.1.1).le, hθ₁_spec.1.2.le⟩ hmin1
        refine ⟨hmin_all, fun θ hθ heq ↦ ?_⟩
        have hθ_sub := hmem_all θ hθ heq
        exact ⟨hθ_sub, Or.inl (huniq1 θ hθ_sub heq)⟩
    · have hgt_p : 1 < ρ * x 0 * x 1 := lt_of_le_of_ne hge_p (Ne.symm heq_p)
      have hθ_eq : thetaStarH1 ρ x = thetaOneLH1 ρ x 0 := by
        rw [thetaStarH1, ite_eq_right hlt_p, ite_eq_right heq_p]
      have hL0_neg : LH1 ρ x 0 < 0 := by
        rw [LH1_zero_val hρ hx hx0]
        exact mul_neg_of_pos_of_neg
          (div_pos (by positivity) (mul_pos hρ (norm_sq_pos_of_ne_zero hx0))) (sub_neg.mpr hgt_p)
      have hα_pos : 0 < alphaH1 x := by
        have hx1_pos : 0 < x 1 := by
          by_contra hx1_le
          have hx1_eq : x 1 = 0 := le_antisymm (not_lt.mp hx1_le) (hx.1 1)
          rw [hx1_eq, mul_zero] at hgt_p; linarith
        have hx0_pos : 0 < x 0 := x0_pos_of_monotone_ne_zero hx hx0
        rw [alphaH1_def, ite_eq_left hlt]
        have hκ1 : x 1 / x 0 < 1 := (div_lt_one hx0_pos).mpr hlt
        exact Real.arctan_pos.mpr (div_pos (mul_pos two_pos (div_pos hx1_pos hx0_pos))
          (by nlinarith [div_nonneg hx1_pos.le hx0_pos.le]))
      have hex_root : ∃ θ ∈ Set.Ioo 0 (alphaH1 x / 2), LH1 ρ x θ = 0 := by
        obtain ⟨θ₁, hθ₁_icc, hθ₁_eq⟩ := intermediate_value_Icc (half_pos hα_pos).le hcont_L
          ⟨hL0_neg.le, (LH1_halfAlpha_pos hρ hx0).le⟩
        refine ⟨θ₁, ⟨lt_of_le_of_ne hθ₁_icc.1 fun h0 ↦ ?_,
          lt_of_le_of_ne hθ₁_icc.2 fun h1 ↦ ?_⟩, hθ₁_eq⟩
        · rw [← h0] at hθ₁_eq; linarith
        · have hp := LH1_halfAlpha_pos hρ hx0 (ρ := ρ); rw [← h1] at hp; linarith
      let θ₁ : ℝ := thetaOneLH1 ρ x 0
      have hθ₁_spec : θ₁ ∈ Set.Ioo 0 (alphaH1 x / 2) ∧ LH1 ρ x θ₁ = 0 :=
        Classical.epsilon_spec hex_root
      have hroot_uniq : ∀ θ ∈ Set.Ioo 0 (alphaH1 x / 2), LH1 ρ x θ = 0 → θ = θ₁ := by
        intro θ hθ hL
        by_contra hne
        have hconv := strictConvexOn_LH1 (ρ := ρ) hx hx0 hlt
        rcases lt_or_gt_of_ne hne with hlt_1 | hgt_1
        · let a : ℝ := (θ₁ - θ) / θ₁
          let b : ℝ := θ / θ₁
          have ha : 0 < a := div_pos (by linarith) hθ₁_spec.1.1
          have hb : 0 < b := div_pos hθ.1 hθ₁_spec.1.1
          have hab : a + b = 1 := by dsimp [a, b]; field_simp [hθ₁_spec.1.1.ne']; ring
          have hcomb : a • 0 + b • θ₁ = θ := by
            dsimp [a, b, HSMul.hSMul, SMul.smul]; field_simp [hθ₁_spec.1.1.ne']; ring
          have hlt_v := hconv.2 ⟨le_rfl, (half_pos hα_pos).le⟩ (Set.Ioo_subset_Icc_self hθ₁_spec.1)
            hθ₁_spec.1.1.ne ha hb hab
          rw [hcomb, hL, hθ₁_spec.2, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hlt_v
          have hneg : a * LH1 ρ x 0 < 0 := mul_neg_of_pos_of_neg ha hL0_neg
          linarith
        · let a : ℝ := (θ - θ₁) / θ
          let b : ℝ := θ₁ / θ
          have ha : 0 < a := div_pos (by linarith) hθ.1
          have hb : 0 < b := div_pos hθ₁_spec.1.1 hθ.1
          have hab : a + b = 1 := by dsimp [a, b]; field_simp [hθ.1.ne']; ring
          have hcomb : a • 0 + b • θ = θ₁ := by
            dsimp [a, b, HSMul.hSMul, SMul.smul]; field_simp [hθ.1.ne']; ring
          have hlt_v := hconv.2 ⟨le_rfl, (half_pos hα_pos).le⟩ (Set.Ioo_subset_Icc_self hθ)
            hθ.1.ne ha hb hab
          rw [hcomb, hθ₁_spec.2, hL, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hlt_v
          have hneg : a * LH1 ρ x 0 < 0 := mul_neg_of_pos_of_neg ha hL0_neg
          linarith
      have hL_neg : ∀ t ∈ Set.Ioo 0 θ₁, LH1 ρ x t < 0 := fun t ht ↦ by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq_0 | hpos_t
        · exact absurd (hroot_uniq t ⟨ht.1, ht.2.trans hθ₁_spec.1.2⟩ heq_0.symm) ht.2.ne
        · obtain ⟨θ', hθ'_icc, hθ'_eq⟩ := intermediate_value_Icc ht.1.le
            (hcont_L.mono (Set.Icc_subset_Icc_right (ht.2.le.trans hθ₁_spec.1.2.le)))
            ⟨hL0_neg.le, hpos_t.le⟩
          have hθ'_ioo : θ' ∈ Set.Ioo 0 (alphaH1 x / 2) :=
            ⟨lt_of_le_of_ne hθ'_icc.1 fun h0 ↦ by rw [← h0] at hθ'_eq; linarith,
              hθ'_icc.2.trans_lt (ht.2.trans hθ₁_spec.1.2)⟩
          have heq_θ₁ := hroot_uniq θ' hθ'_ioo hθ'_eq
          linarith [hθ'_icc.2, ht.2]
      have hL_pos : ∀ t ∈ Set.Ioo θ₁ (alphaH1 x / 2), 0 < LH1 ρ x t := fun t ht ↦ by
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with heq_0 | hneg_t
        · exact absurd (hroot_uniq t ⟨hθ₁_spec.1.1.trans ht.1, ht.2⟩ heq_0) ht.1.ne'
        · obtain ⟨θ', hθ'_icc, hθ'_eq⟩ := intermediate_value_Icc ht.2.le
            (hcont_L.mono (Set.Icc_subset_Icc_left (hθ₁_spec.1.1.le.trans ht.1.le)))
            ⟨hneg_t.le, (LH1_halfAlpha_pos hρ hx0).le⟩
          have hθ'_ioo : θ' ∈ Set.Ioo 0 (alphaH1 x / 2) :=
            ⟨hθ₁_spec.1.1.trans_le (ht.1.le.trans hθ'_icc.1),
              lt_of_le_of_ne hθ'_icc.2 fun h1 ↦ by
                have hp := LH1_halfAlpha_pos hρ hx0 (ρ := ρ); rw [← h1] at hp; linarith⟩
          have heq_θ₁ := hroot_uniq θ' hθ'_ioo hθ'_eq
          linarith [hθ'_icc.1, ht.1]
      rw [hθ_eq]
      obtain ⟨hmin1, huniq1⟩ := hfrom_Lneg_pos hθ₁_spec.1 hL_neg hL_pos
      obtain ⟨hmin_all, hmem_all⟩ := hmin_to_pi2 θ₁ (Set.Ioo_subset_Icc_self hθ₁_spec.1) hmin1
      refine ⟨hmin_all, fun θ hθ heq ↦ ?_⟩
      have hθ_sub := hmem_all θ hθ heq
      exact ⟨hθ_sub, Or.inl (huniq1 θ hθ_sub heq)⟩

/-- Minimization of $G(\mathbf{w})$ on $\mathbb{S}^1_+$ for $\mathbf{x} \in \mathbb{R}^2_\downarrow$
with $x_1 < x_0$. -/
theorem isMinOn_wrdG_h1_finTwo {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ monotoneCone 2) (hx0 : x ≠ 0) (hlt : x 1 < x 0) :
    wStarH1 ρ x ∈ unitSpherePlus 2 ∧
    IsMinOn (wrdG (hpEReal 1) ρ x) (unitSpherePlus 2) (wStarH1 ρ x) ∧
    (∀ w ∈ unitSpherePlus 2,
      wrdG (hpEReal 1) ρ x w = wrdG (hpEReal 1) ρ x (wStarH1 ρ x) →
        w = wStarH1 ρ x ∨
          (ρ * x 0 * x 1 < 1 ∧ (Real.sqrt 5 - 1) / 2 < x 1 / x 0 ∧
            LH1 ρ x (thetaZeroLH1 x) < 0 ∧
            QH1 ρ x 0 = QH1 ρ x (thetaOneLH1 ρ x (thetaZeroLH1 x)) ∧
            (w = wThetaH1 0 ∨ w = wThetaH1 (thetaOneLH1 ρ x (thetaZeroLH1 x))))) := by
  have hα_lt : alphaH1 x < Real.pi / 2 := alphaH1_lt_pi_div_two hlt
  have hθStar_icc := thetaStarH1_mem_Icc_halfAlpha hρ hx hx0 hlt
  have hθStar_pi2 : thetaStarH1 ρ x ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨hθStar_icc.1, hθStar_icc.2.trans (by linarith [Real.pi_pos])⟩
  obtain ⟨hminQ, huniqQ⟩ := isMinOn_QH1_thetaStarH1 hρ hx hx0 hlt
  refine ⟨wThetaH1_mem_unitSpherePlus hθStar_pi2, fun w hw ↦ ?_, fun w hw heq ↦ ?_⟩
  · obtain ⟨θ, hθ, rfl⟩ := mem_unitSpherePlus_two_iff.mp hw
    change wrdG (hpEReal 1) ρ x (wThetaH1 (thetaStarH1 ρ x)) ≤
      wrdG (hpEReal 1) ρ x (wThetaH1 θ)
    rw [wrdG_hpEReal_one_wThetaH1 ρ hx hx0 hθStar_pi2,
      wrdG_hpEReal_one_wThetaH1 ρ hx hx0 hθ, EReal.coe_le_coe_iff]
    exact hminQ hθ
  · obtain ⟨θ, hθ, rfl⟩ := mem_unitSpherePlus_two_iff.mp hw
    rw [wStarH1_def, wrdG_hpEReal_one_wThetaH1 ρ hx hx0 hθ,
      wrdG_hpEReal_one_wThetaH1 ρ hx hx0 hθStar_pi2, EReal.coe_eq_coe_iff] at heq
    rcases (huniqQ θ hθ heq).2 with rfl | ⟨h1, h2, h3, h4, rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h1, h2, h3, h4, Or.inl rfl⟩
    · exact Or.inr ⟨h1, h2, h3, h4, Or.inr rfl⟩

end LConvexityAndWStep

end Papers.arxiv_2404_00713

