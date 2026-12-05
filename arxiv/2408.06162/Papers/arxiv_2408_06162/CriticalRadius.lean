module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alviu Rey Nasir, José Luís Da Silva, Jingle
   Magallanes, Herry Pribawanto Suryawan, Roshin Marielle Nasir-Britos, "A Kuramoto Model for
   the Bound State Aharonov-Bohm Effect", arXiv:2408.06162 (v1),
   https://arxiv.org/abs/2408.06162v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06162.Model
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Critical Radius Analysis for the Aharonov-Bohm Kuramoto Model

Rigorous analysis of the critical radius $R_{\mathrm{crit}}$ and concavity-flipping behavior
of the reduced angular-phase velocity ratio `abVelocityRatio` from Nasir et al., *A Kuramoto Model
for the Bound State Aharonov-Bohm Effect* (`arXiv:2408.06162v1`), proved under standard Lean
axioms.

## Main declarations
- `Papers.arxiv_2408_06162.criticalRadiusHalf`: critical radius $R_{\mathrm{crit}} = 1 / (2k)$
  for $\alpha = -1 / 2$.
- `Papers.arxiv_2408_06162.abVelocityRatio_neg_half_const_iff`: characterization of constant
  velocity ratio $-1 / 2$ on $[0, \pi]$ via $R = R_{\mathrm{crit}}$.
- `Papers.arxiv_2408_06162.strictConcaveOn_abVelocityRatio_neg_half`,
  `Papers.arxiv_2408_06162.strictConvexOn_abVelocityRatio_neg_half`: concavity/convexity
  inversion across $R_{\mathrm{crit}}$ and unique extrema at $\theta = \pi / 2$.
- `Papers.arxiv_2408_06162.abVelocityRatio_neg_half_flip_symmetry`,
  `Papers.arxiv_2408_06162.abVelocityRatio_neg_half_gt_inv_asymmetry`: reflection symmetry at
  $R = 1 / k$ versus $R = 0$ and loss of amplitude symmetry for $R > 1 / k$.
- `Papers.arxiv_2408_06162.criticalRadiusHalf_deBroglie`: de Broglie scaling formula for
  $R_{\mathrm{crit}}$ in terms of $\hbar$, $m_0$, and $|\dot{\theta}_0|$.
- `Papers.arxiv_2408_06162.deriv_abVelocityRatio_neg_third`,
  `Papers.arxiv_2408_06162.deriv2_abVelocityRatio_neg_third`,
  `Papers.arxiv_2408_06162.strictConcaveOn_abVelocityRatio_neg_third`,
  `Papers.arxiv_2408_06162.abVelocityRatio_neg_third_inflection`: exact derivatives, sharp
  concavity threshold $R k \le 4 / 27$, and inflection sign-change behavior for $R k > 4 / 27$
  (including $R k = 0.22$).
- `Papers.arxiv_2408_06162.tendsto_abVelocityRatio_rk_zero`: limit as $R k \to 0$.

## Source correspondence (`Nasir_et_al_...tex`, `arXiv:2408.06162v1`)
- Interference-point independence (L230): `abVelocityRatio_pi`.
- Concavity inversion & critical radius $R_{\mathrm{crit}} = 0.5 / k$ for $\alpha = -1 / 2$
  (L291-295, L383-385, Figs. 2, 3): `criticalRadiusHalf`, `abVelocityRatio_neg_half`,
  `abVelocityRatio_neg_half_const_iff`, `strictConcaveOn_abVelocityRatio_neg_half`,
  `strictConvexOn_abVelocityRatio_neg_half`.
- Symmetry at $R = 1 / k$ and asymmetry for $R > 1 / k$ (L396):
  `abVelocityRatio_neg_half_flip_symmetry`, `abVelocityRatio_neg_half_gt_inv_asymmetry`.
- de Broglie scaling Eq. (29) (L389-393): `criticalRadiusHalf_deBroglie`.
- $\alpha = -1 / 3$ inflection analysis around $R k \approx 0.22$ (L295, L387, Figs. 2b, 3b):
  `two_mul_sin_lt_three_mul_sin_two_thirds`, `strictConcaveOn_abVelocityRatio_neg_third`,
  `abVelocityRatio_neg_third_inflection`, `abVelocityRatio_neg_third_inflection_022`.
- Small-$R k$ convergence (L395): `tendsto_abVelocityRatio_rk_zero`.
-/

public section

namespace Papers.arxiv_2408_06162

open Real Set Filter

/-! ### Helper trigonometric lemmas -/

private lemma sin_lt_one_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hne : θ ≠ Real.pi / 2) : Real.sin θ < 1 := by
  refine lt_of_le_of_ne (Real.sin_le_one θ) fun hsin ↦ hne ?_
  have hsq : Real.cos θ ^ 2 = 0 := by
    have h1 := Real.sin_sq_add_cos_sq θ
    rw [hsin, one_pow] at h1
    linarith
  have hcos : Real.cos θ = Real.cos (Real.pi / 2) := by
    rw [sq_eq_zero_iff.mp hsq, Real.cos_pi_div_two]
  have hpi2 : Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, half_le_self Real.pi_pos.le⟩
  exact Real.strictAntiOn_cos.injOn hθ hpi2 hcos

/-! ### Critical radius and concavity inversion for `α = -1 / 2` -/

section AlphaNegHalf

/-- Critical radius $R_{\mathrm{crit}}(k) = 1 / (2 k)$ for $\alpha = -1 / 2$. -/
noncomputable def criticalRadiusHalf (k : ℝ) : ℝ :=
  1 / (2 * k)

/-- Definitional unfolding of `criticalRadiusHalf`. -/
theorem criticalRadiusHalf_def (k : ℝ) : criticalRadiusHalf k = 1 / (2 * k) := by
  rfl

/-- Positivity of `criticalRadiusHalf k` when $k > 0$. -/
theorem criticalRadiusHalf_pos {k : ℝ} (hk : 0 < k) : 0 < criticalRadiusHalf k := by
  rw [criticalRadiusHalf_def]
  positivity

/-- At the interference angle $\theta = \pi$, `abVelocityRatio α R k π` is independent of $R$ and
$k$, coinciding with `limitVelocityRatio α`. -/
theorem abVelocityRatio_pi (α R k : ℝ) :
    abVelocityRatio α R k Real.pi = limitVelocityRatio α := by
  rw [abVelocityRatio_def, limitVelocityRatio_def, Real.sin_pi, mul_zero, sub_zero,
    show -2 * Real.pi * α = -(2 * Real.pi * α) by ring, Real.sin_neg]
  ring

/-- Simplified formula for `abVelocityRatio` at $\alpha = -1 / 2$:
$\dot{\Theta}_1 / \dot{\theta} = -1 / 2 + (1 / 2 - R k) \sin\theta$. -/
theorem abVelocityRatio_neg_half (R k θ : ℝ) :
    abVelocityRatio (-1 / 2) R k θ = -1 / 2 + (1 / 2 - R * k) * Real.sin θ := by
  rw [abVelocityRatio_def, show -2 * θ * (-1 / 2) = θ by ring]
  ring

/-- At $R = R_{\mathrm{crit}}(k)$ with $k \neq 0$, the velocity ratio is identically $-1 / 2$. -/
theorem abVelocityRatio_neg_half_at_criticalRadius {k : ℝ} (hk : k ≠ 0) (θ : ℝ) :
    abVelocityRatio (-1 / 2) (criticalRadiusHalf k) k θ = -1 / 2 := by
  rw [abVelocityRatio_neg_half, criticalRadiusHalf_def]
  have hmul : 1 / (2 * k) * k = 1 / 2 := by
    field_simp
  rw [hmul, sub_self, zero_mul, add_zero]

/-- For $k > 0$, `abVelocityRatio (-1 / 2) R k` is constant equal to $-1 / 2$ on $[0, \pi]$
if and only if $R = R_{\mathrm{crit}}(k)$. -/
theorem abVelocityRatio_neg_half_const_iff {R k : ℝ} (hk : 0 < k) :
    (∀ θ ∈ Set.Icc 0 Real.pi, abVelocityRatio (-1 / 2) R k θ = -1 / 2) ↔
      R = criticalRadiusHalf k := by
  constructor
  · intro h
    have hpi2 : Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
      ⟨by positivity, half_le_self Real.pi_pos.le⟩
    have hval := h (Real.pi / 2) hpi2
    rw [abVelocityRatio_neg_half, Real.sin_pi_div_two, mul_one] at hval
    have hrk : R * k = 1 / 2 := by linarith
    rw [criticalRadiusHalf_def]
    field_simp [hk.ne']
    linarith
  · intro hR θ _
    rw [hR]
    exact abVelocityRatio_neg_half_at_criticalRadius hk.ne' θ

/-- Evaluation of `abVelocityRatio (-1 / 2) R k` at the midpoint $\theta = \pi / 2$. -/
theorem abVelocityRatio_neg_half_pi_div_two (R k : ℝ) :
    abVelocityRatio (-1 / 2) R k (Real.pi / 2) = -R * k := by
  rw [abVelocityRatio_neg_half, Real.sin_pi_div_two]
  ring

private lemma mul_lt_half_of_lt_criticalRadiusHalf {R k : ℝ} (hk : 0 < k)
    (hR : R < criticalRadiusHalf k) : R * k < 1 / 2 := by
  rw [criticalRadiusHalf_def] at hR
  calc
    R * k < (1 / (2 * k)) * k := mul_lt_mul_of_pos_right hR hk
    _ = 1 / 2 := by field_simp [hk.ne']

private lemma half_lt_mul_of_criticalRadiusHalf_lt {R k : ℝ} (hk : 0 < k)
    (hR : criticalRadiusHalf k < R) : 1 / 2 < R * k := by
  rw [criticalRadiusHalf_def] at hR
  calc
    1 / 2 = (1 / (2 * k)) * k := by field_simp [hk.ne']
    _ < R * k := mul_lt_mul_of_pos_right hR hk

/-- For $k > 0$ and $R < R_{\mathrm{crit}}(k)$, the reduced velocity ratio at $\alpha = -1 / 2$ is
strictly concave on $[0, \pi]$. -/
theorem strictConcaveOn_abVelocityRatio_neg_half {R k : ℝ} (hk : 0 < k)
    (hR : R < criticalRadiusHalf k) :
    StrictConcaveOn ℝ (Set.Icc 0 Real.pi) (abVelocityRatio (-1 / 2) R k) := by
  have hc : 0 < 1 / 2 - R * k := sub_pos.mpr (mul_lt_half_of_lt_criticalRadiusHalf hk hR)
  refine ⟨strictConcaveOn_sin_Icc.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hsin := strictConcaveOn_sin_Icc.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul, abVelocityRatio_neg_half] at hsin ⊢
  nlinarith [mul_lt_mul_of_pos_left hsin hc]

/-- For $k > 0$ and $R < R_{\mathrm{crit}}(k)$, the midpoint value at $\theta = \pi / 2$
strictly exceeds $-1 / 2$. -/
theorem abVelocityRatio_neg_half_max_gt {R k : ℝ} (hk : 0 < k)
    (hR : R < criticalRadiusHalf k) :
    -1 / 2 < abVelocityRatio (-1 / 2) R k (Real.pi / 2) := by
  rw [abVelocityRatio_neg_half_pi_div_two]
  linarith [mul_lt_half_of_lt_criticalRadiusHalf hk hR]

/-- For $k > 0$ and $R < R_{\mathrm{crit}}(k)$, $\theta = \pi / 2$ maximizes
`abVelocityRatio (-1 / 2) R k`. -/
theorem abVelocityRatio_neg_half_le_pi_div_two {R k : ℝ} (hk : 0 < k)
    (hR : R < criticalRadiusHalf k) (θ : ℝ) :
    abVelocityRatio (-1 / 2) R k θ ≤ abVelocityRatio (-1 / 2) R k (Real.pi / 2) := by
  have hc : 0 ≤ 1 / 2 - R * k := sub_nonneg.mpr (mul_lt_half_of_lt_criticalRadiusHalf hk hR).le
  rw [abVelocityRatio_neg_half_pi_div_two, abVelocityRatio_neg_half]
  linarith [mul_le_mul_of_nonneg_left (Real.sin_le_one θ) hc]

/-- For $k > 0$ and $R < R_{\mathrm{crit}}(k)$, `abVelocityRatio (-1 / 2) R k` is strictly below
its peak value at every $\theta \in [0, \pi] \setminus \{\pi / 2\}$. -/
theorem abVelocityRatio_neg_half_lt_pi_div_two {R k : ℝ} (hk : 0 < k)
    (hR : R < criticalRadiusHalf k) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hne : θ ≠ Real.pi / 2) :
    abVelocityRatio (-1 / 2) R k θ < abVelocityRatio (-1 / 2) R k (Real.pi / 2) := by
  have hc : 0 < 1 / 2 - R * k := sub_pos.mpr (mul_lt_half_of_lt_criticalRadiusHalf hk hR)
  rw [abVelocityRatio_neg_half_pi_div_two, abVelocityRatio_neg_half]
  linarith [mul_lt_mul_of_pos_left (sin_lt_one_of_mem_Icc hθ hne) hc]

/-- Uniqueness of the global maximizer $\theta = \pi / 2$ on $[0, \pi]$ for $k > 0$ and
$R < R_{\mathrm{crit}}(k)$. -/
theorem abVelocityRatio_neg_half_isMaxOn_iff {R k : ℝ} (hk : 0 < k)
    (hR : R < criticalRadiusHalf k) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    (∀ θ' ∈ Set.Icc 0 Real.pi,
        abVelocityRatio (-1 / 2) R k θ' ≤ abVelocityRatio (-1 / 2) R k θ) ↔
      θ = Real.pi / 2 := by
  constructor
  · intro hmax
    by_contra hne
    have hpi2 : Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
      ⟨by positivity, half_le_self Real.pi_pos.le⟩
    linarith [hmax (Real.pi / 2) hpi2, abVelocityRatio_neg_half_lt_pi_div_two hk hR hθ hne]
  · intro h θ' _
    rw [h]
    exact abVelocityRatio_neg_half_le_pi_div_two hk hR θ'

/-- For $k > 0$ and $R > R_{\mathrm{crit}}(k)$, the reduced velocity ratio at $\alpha = -1 / 2$ is
strictly convex on $[0, \pi]$. -/
theorem strictConvexOn_abVelocityRatio_neg_half {R k : ℝ} (hk : 0 < k)
    (hR : criticalRadiusHalf k < R) :
    StrictConvexOn ℝ (Set.Icc 0 Real.pi) (abVelocityRatio (-1 / 2) R k) := by
  have hc : 1 / 2 - R * k < 0 := sub_neg.mpr (half_lt_mul_of_criticalRadiusHalf_lt hk hR)
  refine ⟨strictConcaveOn_sin_Icc.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hsin := strictConcaveOn_sin_Icc.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul, abVelocityRatio_neg_half] at hsin ⊢
  nlinarith [mul_lt_mul_of_neg_left hsin hc]

/-- For $k > 0$ and $R > R_{\mathrm{crit}}(k)$, the midpoint value at $\theta = \pi / 2$ is
strictly below $-1 / 2$. -/
theorem abVelocityRatio_neg_half_min_lt {R k : ℝ} (hk : 0 < k)
    (hR : criticalRadiusHalf k < R) :
    abVelocityRatio (-1 / 2) R k (Real.pi / 2) < -1 / 2 := by
  rw [abVelocityRatio_neg_half_pi_div_two]
  linarith [half_lt_mul_of_criticalRadiusHalf_lt hk hR]

/-- For $k > 0$ and $R > R_{\mathrm{crit}}(k)$, $\theta = \pi / 2$ minimizes
`abVelocityRatio (-1 / 2) R k`. -/
theorem abVelocityRatio_neg_half_pi_div_two_le {R k : ℝ} (hk : 0 < k)
    (hR : criticalRadiusHalf k < R) (θ : ℝ) :
    abVelocityRatio (-1 / 2) R k (Real.pi / 2) ≤ abVelocityRatio (-1 / 2) R k θ := by
  have hc : 1 / 2 - R * k ≤ 0 := sub_nonpos.mpr (half_lt_mul_of_criticalRadiusHalf_lt hk hR).le
  rw [abVelocityRatio_neg_half_pi_div_two, abVelocityRatio_neg_half]
  linarith [mul_le_mul_of_nonpos_left (Real.sin_le_one θ) hc]

/-- For $k > 0$ and $R > R_{\mathrm{crit}}(k)$, `abVelocityRatio (-1 / 2) R k` strictly exceeds
its minimum at every $\theta \in [0, \pi] \setminus \{\pi / 2\}$. -/
theorem abVelocityRatio_neg_half_pi_div_two_lt {R k : ℝ} (hk : 0 < k)
    (hR : criticalRadiusHalf k < R) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hne : θ ≠ Real.pi / 2) :
    abVelocityRatio (-1 / 2) R k (Real.pi / 2) < abVelocityRatio (-1 / 2) R k θ := by
  have hc : 1 / 2 - R * k < 0 := sub_neg.mpr (half_lt_mul_of_criticalRadiusHalf_lt hk hR)
  rw [abVelocityRatio_neg_half_pi_div_two, abVelocityRatio_neg_half]
  linarith [mul_lt_mul_of_neg_left (sin_lt_one_of_mem_Icc hθ hne) hc]

/-- Uniqueness of the global minimizer $\theta = \pi / 2$ on $[0, \pi]$ for $k > 0$ and
$R > R_{\mathrm{crit}}(k)$. -/
theorem abVelocityRatio_neg_half_isMinOn_iff {R k : ℝ} (hk : 0 < k)
    (hR : criticalRadiusHalf k < R) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    (∀ θ' ∈ Set.Icc 0 Real.pi,
        abVelocityRatio (-1 / 2) R k θ ≤ abVelocityRatio (-1 / 2) R k θ') ↔
      θ = Real.pi / 2 := by
  constructor
  · intro hmin
    by_contra hne
    have hpi2 : Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
      ⟨by positivity, half_le_self Real.pi_pos.le⟩
    linarith [hmin (Real.pi / 2) hpi2, abVelocityRatio_neg_half_pi_div_two_lt hk hR hθ hne]
  · intro h θ' _
    rw [h]
    exact abVelocityRatio_neg_half_pi_div_two_le hk hR θ'

/-- Reflection symmetry across $-1 / 2$ between $R = 1 / k$ and the limit $R = 0$ when
$\alpha = -1 / 2$ and $k \neq 0$. -/
theorem abVelocityRatio_neg_half_flip_symmetry {k : ℝ} (hk : k ≠ 0) (θ : ℝ) :
    abVelocityRatio (-1 / 2) (1 / k) k θ + abVelocityRatio (-1 / 2) 0 k θ = -1 := by
  rw [abVelocityRatio_neg_half, abVelocityRatio_neg_half, one_div_mul_cancel hk]
  ring

/-- For $k > 0$ and $R > 1 / k$, the deviation from $-1 / 2$ at $\theta = \pi / 2$ strictly
exceeds the corresponding deviation at $R = 0$, breaking the reflection symmetry. -/
theorem abVelocityRatio_neg_half_gt_inv_asymmetry {R k : ℝ} (hk : 0 < k) (hR : 1 / k < R) :
    |abVelocityRatio (-1 / 2) 0 k (Real.pi / 2) - (-1 / 2)| <
      |abVelocityRatio (-1 / 2) R k (Real.pi / 2) - (-1 / 2)| := by
  rw [abVelocityRatio_neg_half, abVelocityRatio_neg_half, Real.sin_pi_div_two]
  have hrk : 1 < R * k := by
    calc
      1 = (1 / k) * k := (one_div_mul_cancel hk.ne').symm
      _ < R * k := mul_lt_mul_of_pos_right hR hk
  have hleft : (-1 / 2 : ℝ) + (1 / 2 - 0 * k) * 1 - -1 / 2 = 1 / 2 := by ring
  have hright : (-1 / 2 : ℝ) + (1 / 2 - R * k) * 1 - -1 / 2 = 1 / 2 - R * k := by ring
  rw [hleft, hright, abs_of_pos (by positivity), abs_of_neg (by linarith)]
  linarith

end AlphaNegHalf

/-! ### de Broglie wavelength scaling of the critical radius -/

section DeBroglie

/-- de Broglie scaling relation for the critical radius at $\alpha = -1 / 2$:
$R_{\mathrm{crit}} = \sqrt{\hbar / m_0} \sqrt{1 / 2} |\dot{\theta}_0|^{-1 / 2}$. -/
theorem criticalRadiusHalf_deBroglie {hbar m₀ θ₀' R_crit lam₀ k : ℝ}
    (hhbar : 0 < hbar) (hm₀ : 0 < m₀) (hθ₀' : θ₀' ≠ 0) (hR : 0 < R_crit)
    (hlam : lam₀ = 2 * Real.pi * hbar / (m₀ * R_crit * |θ₀'|))
    (hk : k = 2 * Real.pi / lam₀) (hcrit : R_crit = criticalRadiusHalf k) :
    R_crit = Real.sqrt (hbar / m₀) * Real.sqrt (1 / 2) * (|θ₀'|) ^ (-(1 / 2 : ℝ)) := by
  have habs : 0 < |θ₀'| := abs_pos.mpr hθ₀'
  have hk_eq : k = m₀ * R_crit * |θ₀'| / hbar := by
    rw [hk, hlam]
    field_simp [Real.pi_ne_zero, hhbar.ne', hm₀.ne', hR.ne', habs.ne']
  have h1 : R_crit = 1 / (2 * (m₀ * R_crit * |θ₀'| / hbar)) := by
    calc R_crit = criticalRadiusHalf k := hcrit
      _ = 1 / (2 * k) := criticalRadiusHalf_def k
      _ = 1 / (2 * (m₀ * R_crit * |θ₀'| / hbar)) := by rw [hk_eq]
  have hRsq : R_crit ^ 2 = (hbar / m₀) * (1 / 2) * |θ₀'|⁻¹ := by
    have hprod_eq : R_crit * (2 * m₀ * R_crit * |θ₀'|) = hbar := by
      field_simp [hhbar.ne', hm₀.ne', hR.ne', habs.ne'] at h1; linarith
    field_simp [hm₀.ne', habs.ne']
    linear_combination hprod_eq
  have hrpow : (|θ₀'|) ^ (-(1 / 2 : ℝ)) = Real.sqrt (|θ₀'|⁻¹) := by
    rw [Real.rpow_neg habs.le, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  have hhm : 0 ≤ hbar / m₀ := div_nonneg hhbar.le hm₀.le
  rw [hrpow, ← Real.sqrt_mul hhm, ← Real.sqrt_mul (mul_nonneg hhm (by positivity)),
    ← hRsq, Real.sqrt_sq hR.le]

end DeBroglie

/-! ### Derivative, concavity, and inflection analysis for `α = -1 / 3` -/

section AlphaNegThird

private lemma hasDerivAt_two_thirds_mul (θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2 * s / 3) (2 / 3 : ℝ) θ := by
  rw [show (fun s : ℝ ↦ 2 * s / 3) = fun s ↦ (2 / 3 : ℝ) * s from funext fun s ↦ by ring]
  simpa using (hasDerivAt_id' θ).const_mul (2 / 3 : ℝ)

/-- Simplified formula for `abVelocityRatio` at $\alpha = -1 / 3$:
$\dot{\Theta}_1 / \dot{\theta} = -1 / 3 - R k \sin\theta + \frac{1}{2}\sin(2\theta / 3)$. -/
theorem abVelocityRatio_neg_third (R k θ : ℝ) :
    abVelocityRatio (-1 / 3) R k θ =
      -1 / 3 - R * k * Real.sin θ + (1 / 2 : ℝ) * Real.sin (2 * θ / 3) := by
  rw [abVelocityRatio_def, show -2 * θ * (-1 / 3) = 2 * θ / 3 by ring]

/-- First derivative of `abVelocityRatio (-1 / 3) R k` everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_abVelocityRatio_neg_third (R k θ : ℝ) :
    HasDerivAt (abVelocityRatio (-1 / 3) R k)
      (-R * k * Real.cos θ + (1 / 3 : ℝ) * Real.cos (2 * θ / 3)) θ := by
  rw [funext (abVelocityRatio_neg_third R k)]
  have h1 : HasDerivAt (fun s ↦ (-1 / 3 : ℝ) - R * k * Real.sin s) (-(R * k * Real.cos θ)) θ := by
    convert (hasDerivAt_const θ (-1 / 3 : ℝ)).fun_sub
      ((Real.hasDerivAt_sin θ).const_mul (R * k)) using 1; ring
  have h2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Real.sin (2 * s / 3))
      ((1 / 3 : ℝ) * Real.cos (2 * θ / 3)) θ := by
    convert (hasDerivAt_two_thirds_mul θ).sin.const_mul (1 / 2 : ℝ) using 1; ring
  convert h1.fun_add h2 using 1; ring

/-- Exact formula for `deriv (abVelocityRatio (-1 / 3) R k)`. -/
theorem deriv_abVelocityRatio_neg_third (R k θ : ℝ) :
    deriv (abVelocityRatio (-1 / 3) R k) θ =
      -R * k * Real.cos θ + (1 / 3 : ℝ) * Real.cos (2 * θ / 3) :=
  (hasDerivAt_abVelocityRatio_neg_third R k θ).deriv

/-- Derivative of `deriv (abVelocityRatio (-1 / 3) R k)` everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_deriv_abVelocityRatio_neg_third (R k θ : ℝ) :
    HasDerivAt (deriv (abVelocityRatio (-1 / 3) R k))
      (R * k * Real.sin θ - (2 / 9 : ℝ) * Real.sin (2 * θ / 3)) θ := by
  rw [funext (deriv_abVelocityRatio_neg_third R k)]
  have h1 : HasDerivAt (fun s ↦ -R * k * Real.cos s) (R * k * Real.sin θ) θ := by
    convert (Real.hasDerivAt_cos θ).const_mul (-R * k) using 1; ring
  have h2 : HasDerivAt (fun s ↦ (1 / 3 : ℝ) * Real.cos (2 * s / 3))
      (-((2 / 9 : ℝ) * Real.sin (2 * θ / 3))) θ := by
    convert (hasDerivAt_two_thirds_mul θ).cos.const_mul (1 / 3 : ℝ) using 1; ring
  convert h1.fun_add h2 using 1

/-- Exact formula for the second derivative `deriv^[2] (abVelocityRatio (-1 / 3) R k)`. -/
theorem deriv2_abVelocityRatio_neg_third (R k θ : ℝ) :
    deriv^[2] (abVelocityRatio (-1 / 3) R k) θ =
      R * k * Real.sin θ - (2 / 9 : ℝ) * Real.sin (2 * θ / 3) := by
  change deriv (deriv (abVelocityRatio (-1 / 3) R k)) θ = _
  exact (hasDerivAt_deriv_abVelocityRatio_neg_third R k θ).deriv

private lemma three_sin_two_sub_two_sin_three (u : ℝ) :
    3 * Real.sin (2 * u) - 2 * Real.sin (3 * u) =
      2 * Real.sin u * (1 - Real.cos u) * (1 + 4 * Real.cos u) := by
  rw [show 3 * u = 2 * u + u by ring, Real.sin_add (2 * u) u, Real.sin_two_mul, Real.cos_two_mul]
  ring

/-- Sharp trigonometric bound $2\sin\theta < 3\sin(2\theta / 3)$ for $\theta \in (0, \pi)$. -/
theorem two_mul_sin_lt_three_mul_sin_two_thirds {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    2 * Real.sin θ < 3 * Real.sin (2 * θ / 3) := by
  set u : ℝ := θ / 3
  have hu0 : 0 < u := div_pos hθ.1 (by norm_num)
  have hupi3 : u < Real.pi / 3 := div_lt_div_of_pos_right hθ.2 (by norm_num)
  have hupi : u < Real.pi := hupi3.trans (div_lt_self Real.pi_pos (by norm_num))
  have hsin_u : 0 < Real.sin u := Real.sin_pos_of_mem_Ioo ⟨hu0, hupi⟩
  have hcos_lt : Real.cos u < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu0.le, hupi.le⟩ hu0
  have hcos_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], hupi3.trans (div_lt_div_of_pos_left Real.pi_pos (by norm_num)
      (by norm_num))⟩
  have hpos : 0 < 2 * Real.sin u * (1 - Real.cos u) * (1 + 4 * Real.cos u) :=
    mul_pos (mul_pos (mul_pos two_pos hsin_u) (sub_pos.mpr hcos_lt)) (by positivity)
  rw [← three_sin_two_sub_two_sin_three u, show 2 * u = 2 * θ / 3 by dsimp [u]; ring,
    show 3 * u = θ by dsimp [u]; ring] at hpos
  linarith

/-- For $R k \le 4 / 27$ (in particular $0 \le R k \le 4 / 27$), the second derivative of
`abVelocityRatio (-1 / 3) R k` is strictly negative on $(0, \pi)$. -/
theorem deriv2_abVelocityRatio_neg_third_neg {R k θ : ℝ} (hRK : R * k ≤ 4 / 27)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    deriv^[2] (abVelocityRatio (-1 / 3) R k) θ < 0 := by
  rw [deriv2_abVelocityRatio_neg_third]
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  have htrig := two_mul_sin_lt_three_mul_sin_two_thirds hθ
  linarith [mul_le_mul_of_nonneg_right hRK hsin.le]

/-- For $R k \le 4 / 27$ (in particular $0 \le R k \le 4 / 27$), `abVelocityRatio (-1 / 3) R k`
is strictly concave on $[0, \pi]$. -/
theorem strictConcaveOn_abVelocityRatio_neg_third {R k : ℝ} (hRK : R * k ≤ 4 / 27) :
    StrictConcaveOn ℝ (Set.Icc 0 Real.pi) (abVelocityRatio (-1 / 3) R k) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 Real.pi) ?_ fun θ hθ ↦ ?_
  · exact fun θ _ ↦ (hasDerivAt_abVelocityRatio_neg_third R k θ).continuousAt.continuousWithinAt
  · rw [interior_Icc] at hθ
    exact deriv2_abVelocityRatio_neg_third_neg hRK hθ

/-- Third derivative of `abVelocityRatio (-1 / 3) R k` everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_deriv2_abVelocityRatio_neg_third (R k θ : ℝ) :
    HasDerivAt (deriv^[2] (abVelocityRatio (-1 / 3) R k))
      (R * k * Real.cos θ - (4 / 27 : ℝ) * Real.cos (2 * θ / 3)) θ := by
  rw [funext (deriv2_abVelocityRatio_neg_third R k)]
  have h1 : HasDerivAt (fun s ↦ R * k * Real.sin s) (R * k * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul (R * k)
  have h2 : HasDerivAt (fun s ↦ (2 / 9 : ℝ) * Real.sin (2 * s / 3))
      ((4 / 27 : ℝ) * Real.cos (2 * θ / 3)) θ := by
    convert (hasDerivAt_two_thirds_mul θ).sin.const_mul (2 / 9 : ℝ) using 1; ring
  exact h1.fun_sub h2

/-- For $R k > 4 / 27$, the second derivative of `abVelocityRatio (-1 / 3) R k` is strictly
positive in a right-neighborhood of $0$. -/
theorem deriv2_abVelocityRatio_neg_third_eventually_pos {R k : ℝ} (hRK : 4 / 27 < R * k) :
    ∀ᶠ θ in nhdsWithin 0 (Set.Ioi 0), 0 < deriv^[2] (abVelocityRatio (-1 / 3) R k) θ := by
  have hd0 : HasDerivAt (deriv^[2] (abVelocityRatio (-1 / 3) R k)) (R * k - 4 / 27) 0 := by
    convert hasDerivAt_deriv2_abVelocityRatio_neg_third R k 0 using 1; simp
  have hpos_slope : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
      0 < t⁻¹ * deriv^[2] (abVelocityRatio (-1 / 3) R k) t := by
    have hg0 : deriv^[2] (abVelocityRatio (-1 / 3) R k) 0 = 0 := by
      rw [deriv2_abVelocityRatio_neg_third]; simp
    refine (hd0.tendsto_slope_zero_right.eventually (Ioi_mem_nhds (sub_pos.mpr hRK))).mono ?_
    intro t ht; simpa [smul_eq_mul, hg0] using ht
  filter_upwards [hpos_slope, self_mem_nhdsWithin] with t hmul ht0
  exact pos_of_mul_pos_right hmul (inv_pos.mpr ht0).le

/-- Exact value of `deriv^[2] (abVelocityRatio (-1 / 3) R k)` at $\theta = \pi$. -/
theorem deriv2_abVelocityRatio_neg_third_at_pi (R k : ℝ) :
    deriv^[2] (abVelocityRatio (-1 / 3) R k) Real.pi = -(Real.sqrt 3 / 9) := by
  rw [deriv2_abVelocityRatio_neg_third, Real.sin_pi, mul_zero, zero_sub,
    show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  ring

/-- For all $R, k$, the second derivative of `abVelocityRatio (-1 / 3) R k` is strictly negative
in a left-neighborhood of $\pi$. -/
theorem deriv2_abVelocityRatio_neg_third_eventually_neg (R k : ℝ) :
    ∀ᶠ θ in nhdsWithin Real.pi (Set.Iio Real.pi),
      deriv^[2] (abVelocityRatio (-1 / 3) R k) θ < 0 := by
  have hcont : ContinuousAt (deriv^[2] (abVelocityRatio (-1 / 3) R k)) Real.pi :=
    (hasDerivAt_deriv2_abVelocityRatio_neg_third R k Real.pi).continuousAt
  have hneg : deriv^[2] (abVelocityRatio (-1 / 3) R k) Real.pi < 0 := by
    rw [deriv2_abVelocityRatio_neg_third_at_pi]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hneg)

/-- For $R k > 4 / 27$, the second derivative of `abVelocityRatio (-1 / 3) R k` is positive near
$0^+$, negative near $\pi^-$, and vanishes at an interior inflection point in $(0, \pi)$. -/
theorem abVelocityRatio_neg_third_inflection {R k : ℝ} (hRK : 4 / 27 < R * k) :
    (∃ θ₁ ∈ Set.Ioo 0 Real.pi, 0 < deriv^[2] (abVelocityRatio (-1 / 3) R k) θ₁) ∧
      (∃ θ₂ ∈ Set.Ioo 0 Real.pi, deriv^[2] (abVelocityRatio (-1 / 3) R k) θ₂ < 0) ∧
      (∃ θ₀ ∈ Set.Ioo 0 Real.pi, deriv^[2] (abVelocityRatio (-1 / 3) R k) θ₀ = 0) := by
  obtain ⟨ε, hε, hpos_on⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp (deriv2_abVelocityRatio_neg_third_eventually_pos hRK)
  obtain ⟨a, ha, hneg_on⟩ :=
    mem_nhdsLT_iff_exists_Ioo_subset.mp (deriv2_abVelocityRatio_neg_third_eventually_neg R k)
  set θ₁ : ℝ := min (ε / 2) (Real.pi / 4)
  have hθ₁_pos : 0 < θ₁ := lt_min (half_pos hε) (div_pos Real.pi_pos (by norm_num))
  have hθ₁_lt_pi2 : θ₁ < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hg₁ : 0 < deriv^[2] (abVelocityRatio (-1 / 3) R k) θ₁ :=
    hpos_on ⟨hθ₁_pos, (min_le_left _ _).trans_lt (half_lt_self hε)⟩
  set b : ℝ := max (Real.pi / 2) a
  have hb_lt_pi : b < Real.pi := max_lt (half_lt_self Real.pi_pos) ha
  set θ₂ : ℝ := (b + Real.pi) / 2
  have hb_lt_θ₂ : b < θ₂ := left_lt_add_div_two.mpr hb_lt_pi
  have hθ₂_lt_pi : θ₂ < Real.pi := add_div_two_lt_right.mpr hb_lt_pi
  have hθ₂_pos : 0 < θ₂ :=
    lt_of_lt_of_le (div_pos Real.pi_pos two_pos) ((le_max_left _ _).trans hb_lt_θ₂.le)
  have hg₂ : deriv^[2] (abVelocityRatio (-1 / 3) R k) θ₂ < 0 :=
    hneg_on ⟨(le_max_right _ _).trans_lt hb_lt_θ₂, hθ₂_lt_pi⟩
  have hθ₁₂ : θ₁ < θ₂ := hθ₁_lt_pi2.trans_le ((le_max_left _ _).trans hb_lt_θ₂.le)
  have hcont : ContinuousOn (deriv^[2] (abVelocityRatio (-1 / 3) R k)) (Set.Icc θ₁ θ₂) :=
    fun θ _ ↦ (hasDerivAt_deriv2_abVelocityRatio_neg_third R k θ).continuousAt.continuousWithinAt
  obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := intermediate_value_Icc' hθ₁₂.le hcont ⟨hg₂.le, hg₁.le⟩
  have hθ₀_ne1 : θ₀ ≠ θ₁ := fun h ↦ by rw [h] at hθ₀_eq; linarith
  have hθ₀_ne2 : θ₀ ≠ θ₂ := fun h ↦ by rw [h] at hθ₀_eq; linarith
  refine ⟨⟨θ₁, ⟨hθ₁_pos, hθ₁_lt_pi2.trans (half_lt_self Real.pi_pos)⟩, hg₁⟩,
    ⟨θ₂, ⟨hθ₂_pos, hθ₂_lt_pi⟩, hg₂⟩, ⟨θ₀, ⟨hθ₁_pos.trans ?_, ?_⟩, hθ₀_eq⟩⟩
  · exact lt_of_le_of_ne hθ₀_mem.1 hθ₀_ne1.symm
  · exact (lt_of_le_of_ne hθ₀_mem.2 hθ₀_ne2).trans hθ₂_lt_pi

/-- Specialization of the $\alpha = -1 / 3$ inflection behavior to $R k = 0.22$, together with
explicit positivity of the second derivative at $\theta = \pi / 2$. -/
theorem abVelocityRatio_neg_third_inflection_022 {R k : ℝ} (hRK : R * k = 0.22) :
    0 < deriv^[2] (abVelocityRatio (-1 / 3) R k) (Real.pi / 2) ∧
      (∃ θ₁ ∈ Set.Ioo 0 Real.pi, 0 < deriv^[2] (abVelocityRatio (-1 / 3) R k) θ₁) ∧
      (∃ θ₂ ∈ Set.Ioo 0 Real.pi, deriv^[2] (abVelocityRatio (-1 / 3) R k) θ₂ < 0) ∧
      (∃ θ₀ ∈ Set.Ioo 0 Real.pi, deriv^[2] (abVelocityRatio (-1 / 3) R k) θ₀ = 0) := by
  have hgt : (4 / 27 : ℝ) < R * k := by rw [hRK]; norm_num
  refine ⟨?_, abVelocityRatio_neg_third_inflection hgt⟩
  rw [deriv2_abVelocityRatio_neg_third, hRK, Real.sin_pi_div_two,
    show 2 * (Real.pi / 2) / 3 = Real.pi / 3 by ring, Real.sin_pi_div_three]
  have hsqrt : Real.sqrt 3 < 1.98 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

/-- For $R k > 4 / 27$, `abVelocityRatio (-1 / 3) R k` fails to be concave on $[0, \pi]$. -/
theorem not_concaveOn_abVelocityRatio_neg_third {R k : ℝ} (hRK : 4 / 27 < R * k) :
    ¬ ConcaveOn ℝ (Set.Icc 0 Real.pi) (abVelocityRatio (-1 / 3) R k) := by
  intro hconc
  obtain ⟨ε, hε, hpos_on⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp (deriv2_abVelocityRatio_neg_third_eventually_pos hRK)
  set δ : ℝ := min ε Real.pi
  have hδ : 0 < δ := lt_min hε Real.pi_pos
  have hconv : StrictConvexOn ℝ (Set.Ioo 0 δ) (abVelocityRatio (-1 / 3) R k) := by
    refine strictConvexOn_of_deriv2_pos (convex_Ioo 0 δ) ?_ fun θ hθ ↦ ?_
    · exact fun θ _ ↦ (hasDerivAt_abVelocityRatio_neg_third R k θ).continuousAt.continuousWithinAt
    · rw [interior_Ioo] at hθ
      exact hpos_on ⟨hθ.1, hθ.2.trans_le (min_le_left _ _)⟩
  have hx_oo : δ / 3 ∈ Set.Ioo 0 δ := ⟨by positivity, by linarith⟩
  have hy_oo : 2 * δ / 3 ∈ Set.Ioo 0 δ := ⟨by positivity, by linarith⟩
  have hlt := hconv.2 hx_oo hy_oo (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hx_cc : δ / 3 ∈ Set.Icc 0 Real.pi := ⟨hx_oo.1.le, (hx_oo.2.trans_le (min_le_right _ _)).le⟩
  have hy_cc : 2 * δ / 3 ∈ Set.Icc 0 Real.pi :=
    ⟨hy_oo.1.le, (hy_oo.2.trans_le (min_le_right _ _)).le⟩
  have hle := hconc.2 hx_cc hy_cc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  linarith

/-- Exact threshold characterization: `abVelocityRatio (-1 / 3) R k` is strictly concave on
$[0, \pi]$ if and only if $R k \le 4 / 27$. -/
theorem strictConcaveOn_abVelocityRatio_neg_third_iff (R k : ℝ) :
    StrictConcaveOn ℝ (Set.Icc 0 Real.pi) (abVelocityRatio (-1 / 3) R k) ↔ R * k ≤ 4 / 27 := by
  refine ⟨fun h ↦ not_lt.mp fun hgt ↦ not_concaveOn_abVelocityRatio_neg_third hgt h.concaveOn,
    strictConcaveOn_abVelocityRatio_neg_third⟩

end AlphaNegThird

/-! ### Convergence as `R * k → 0` -/

section SmallRKLimit

/-- Convergence of the reduced velocity ratio as $R k \to 0$. -/
theorem tendsto_abVelocityRatio_rk_zero (α θ : ℝ) :
    Filter.Tendsto
      (fun rk : ℝ ↦ α - rk * Real.sin θ + (1 / 2 : ℝ) * Real.sin (-2 * θ * α))
      (nhds 0) (nhds (α + (1 / 2 : ℝ) * Real.sin (-2 * θ * α))) := by
  have hcont : Continuous
      (fun rk : ℝ ↦ α - rk * Real.sin θ + (1 / 2 : ℝ) * Real.sin (-2 * θ * α)) :=
    (continuous_const.sub (continuous_id.mul continuous_const)).add continuous_const
  simpa using hcont.tendsto 0

/-- Convergence of `abVelocityRatio α R k θ` to `abVelocityRatio α 0 k θ` as $R \to 0$. -/
theorem tendsto_abVelocityRatio_radius_zero (α k θ : ℝ) :
    Filter.Tendsto (fun R : ℝ ↦ abVelocityRatio α R k θ)
      (nhds 0) (nhds (abVelocityRatio α 0 k θ)) := by
  rw [show (fun R : ℝ ↦ abVelocityRatio α R k θ) =
      fun R ↦ α - (R * k) * Real.sin θ + (1 / 2 : ℝ) * Real.sin (-2 * θ * α)
    from funext fun R ↦ abVelocityRatio_def α R k θ, abVelocityRatio_def]
  have hcont : Continuous
      (fun R : ℝ ↦ α - (R * k) * Real.sin θ + (1 / 2 : ℝ) * Real.sin (-2 * θ * α)) :=
    (continuous_const.sub ((continuous_id.mul continuous_const).mul continuous_const)).add
      continuous_const
  simpa using hcont.tendsto 0

end SmallRKLimit

end Papers.arxiv_2408_06162
