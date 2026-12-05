module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navin Patel, Henri Huijberts, Kaspar
   Althoefer, Ketao Zhang, "Mathematical Tri-State Model for Bee Shimmering Propagation
   Dynamics", arXiv:2401.14145 (v1), https://arxiv.org/abs/2401.14145. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14145.Defs
public import PaperLib.Analysis.ODE.PlanarEquilibrium

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Major Shimmering Equilibrium and Linearization of the Tri-State IAR Model

Formalization of the nullcline analysis, existence and uniqueness of the interior major shimmering
steady state, linearization matrix, Hopf-bifurcation exclusion, and local asymptotic stability
for Proposition 3 and Equations `\label{18}`–`\label{21}` of `arXiv:2401.14145v1`
(*Mathematical Tri-State Model for Bee Shimmering Propagation Dynamics*).

## Main declarations

* `Papers.«arxiv-2401.14145».delta_pos_of_one_sub_exp_lt`,
  `Papers.«arxiv-2401.14145».r₂_pos_of_one_sub_exp_le`: positivity of `δ` and `r₂` in the major
  shimmering parameter regime `0 ≤ r₂`, `1 - exp (-δ) ≤ r₂ < δ`.
* `Papers.«arxiv-2401.14145».x₂Nullcline`, `Papers.«arxiv-2401.14145».x₁Nullcline`,
  `Papers.«arxiv-2401.14145».x₂Nullcline_def`, `Papers.«arxiv-2401.14145».x₁Nullcline_def`,
  `Papers.«arxiv-2401.14145».iarVectorField_snd_eq_zero_iff`,
  `Papers.«arxiv-2401.14145».iarVectorField_fst_eq_zero_iff`,
  `Papers.«arxiv-2401.14145».x₂Nullcline_strictMonoOn`,
  `Papers.«arxiv-2401.14145».tendsto_x₂Nullcline_nhdsGT_zero`,
  `Papers.«arxiv-2401.14145».x₂Nullcline_one`, `Papers.«arxiv-2401.14145».one_le_x₂Nullcline_one`,
  `Papers.«arxiv-2401.14145».x₁Nullcline_zero`, `Papers.«arxiv-2401.14145».x₁Nullcline_one`,
  `Papers.«arxiv-2401.14145».x₁Nullcline_strictAntiOn`,
  `Papers.«arxiv-2401.14145».x₁Nullcline_mem_Ioo`: steady-state nullcline functions `g(x₂)`
  (`\label{18}`) and `h(x₂)` (`\label{19}`), component vanishing equivalences, strict
  monotonicity/antitonicity, and boundary values/limits.
* `Papers.«arxiv-2401.14145».existsUnique_majorShimmeringEquilibrium`,
  `Papers.«arxiv-2401.14145».majorShimmeringEquilibrium_coords_mem_Ioo`: existence and uniqueness
  of the major shimmering steady state `x* ∈ (0, 1) × (0, 1) ⊆ 𝒮* = [0, 1] × (0, 1]`.
* `Papers.«arxiv-2401.14145».majorLinearizationMatrix`,
  `Papers.«arxiv-2401.14145».majorLinearizationMatrix_def`,
  `Papers.«arxiv-2401.14145».majorLinearizationMatrix_zero_zero`,
  `Papers.«arxiv-2401.14145».majorLinearizationMatrix_zero_one`,
  `Papers.«arxiv-2401.14145».majorLinearizationMatrix_one_zero`,
  `Papers.«arxiv-2401.14145».majorLinearizationMatrix_one_one`,
  `Papers.«arxiv-2401.14145».hasFDerivAt_iarVectorField`,
  `Papers.«arxiv-2401.14145».majorLinearizationMatrix_trace_neg`,
  `Papers.«arxiv-2401.14145».majorLinearizationMatrix_det_pos`,
  `Papers.«arxiv-2401.14145».isLocallyAsymptoticallyStable_majorShimmeringEquilibrium`:
  Jacobian matrix at `x*`, Hopf-bifurcation exclusion (`\label{20}`–`\label{21}`), positive
  determinant, and local asymptotic stability via the Planar Indirect Lyapunov Theorem.
* `Papers.«arxiv-2401.14145».fig4a_majorShimmeringRegime_witness`: non-degenerate parameter
  witness for Figure 4(a) (`r₂ = 0.9`, `r₃ = 0.1`, `λ = 0.8`, `k_B = 10`, `k_G = 1`, `α = β = 0.9`)
  admitting a unique locally asymptotically stable interior steady state in `𝒮*`.

## Source correspondence

- `Manuscript.tex` Section 2.5 (`\label{Prp3}`) & Appendix (`\label{proof3}`,
  `\label{18}`–`\label{21}`): nullclines `g(x₂)` and `h(x₂)`, uniqueness of the interior
  steady state `x* ∈ 𝒮*`, linearization trace/determinant analysis, and local asymptotic
  stability of `x*`.

## Formalization notes

None.
-/

public section

open Filter Matrix Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2401_14145

/-! ### 1. Parameter Positivity and Nullcline Functions (`\label{18}`–`\label{19}`) -/

section Nullclines

/-- In the major shimmering regime `0 ≤ r₂` and `r₂ < δ`, the effective generator rate `δ` is
strictly positive. -/
theorem delta_pos_of_one_sub_exp_lt {r₂ δ : ℝ} (hr₂ : 0 ≤ r₂) (hlt : r₂ < δ) : 0 < δ :=
  lt_of_le_of_lt hr₂ hlt

/-- When `0 < δ` and `1 - exp (-δ) ≤ r₂`, the active-to-relapsed rate `r₂` is strictly
positive. -/
theorem r₂_pos_of_one_sub_exp_le {r₂ δ : ℝ} (hδ : 0 < δ) (hle : 1 - Real.exp (-δ) ≤ r₂) :
    0 < r₂ := by
  have hexp : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)
  linarith

/-- Second-component nullcline `g(x₂) = r₂ * x₂ / (1 - exp (-δ * x₂))` in `\label{18}`. -/
noncomputable def x₂Nullcline (r₂ δ x₂ : ℝ) : ℝ :=
  r₂ * x₂ / (1 - Real.exp (-δ * x₂))

/-- First-component nullcline
`h(x₂) = r₃ * (1 - x₂) / (r₃ + (1 - exp (-δ * x₂)) + x₂ * (1 - exp (-γ * x₂)))` in
`\label{19}`. -/
noncomputable def x₁Nullcline (r₃ γ δ x₂ : ℝ) : ℝ :=
  r₃ * (1 - x₂) / (r₃ + (1 - Real.exp (-δ * x₂)) + x₂ * (1 - Real.exp (-γ * x₂)))

/-- Defining equality for `x₂Nullcline`. -/
theorem x₂Nullcline_def (r₂ δ x₂ : ℝ) :
    x₂Nullcline r₂ δ x₂ = r₂ * x₂ / (1 - Real.exp (-δ * x₂)) := by
  simp [x₂Nullcline]

/-- Defining equality for `x₁Nullcline`. -/
theorem x₁Nullcline_def (r₃ γ δ x₂ : ℝ) :
    x₁Nullcline r₃ γ δ x₂ =
      r₃ * (1 - x₂) / (r₃ + (1 - Real.exp (-δ * x₂)) + x₂ * (1 - Real.exp (-γ * x₂))) := by
  simp [x₁Nullcline]

private lemma one_sub_exp_neg_mul_pos {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    0 < 1 - Real.exp (-c * x) := by
  have hneg : -c * x < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hx
  linarith [Real.exp_lt_one_iff.mpr hneg]

private lemma one_sub_exp_neg_mul_nonneg {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    0 ≤ 1 - Real.exp (-c * x) := by
  have hle : -c * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hx
  linarith [Real.exp_le_one_iff.mpr hle]

private lemma x₁Nullcline_denom_pos {r₃ γ δ x₂ : ℝ} (hr₃ : 0 < r₃) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hx₂ : 0 ≤ x₂) :
    0 < r₃ + (1 - Real.exp (-δ * x₂)) + x₂ * (1 - Real.exp (-γ * x₂)) := by
  have h1 := one_sub_exp_neg_mul_nonneg hδ hx₂
  have h2 := mul_nonneg hx₂ (one_sub_exp_neg_mul_nonneg hγ hx₂)
  linarith

/-- Vanishing of the second component of `iarVectorField` for `0 < δ`, `0 < x₂` is equivalent to
`x₁ = x₂Nullcline r₂ δ x₂` (`\label{18}`). -/
theorem iarVectorField_snd_eq_zero_iff {r₂ r₃ γ δ x₁ x₂ : ℝ} (hδ : 0 < δ) (hx₂ : 0 < x₂) :
    (iarVectorField r₂ r₃ γ δ (x₁, x₂)).2 = 0 ↔ x₁ = x₂Nullcline r₂ δ x₂ := by
  have hden : 1 - Real.exp (-δ * x₂) ≠ 0 := (one_sub_exp_neg_mul_pos hδ hx₂).ne'
  rw [iarVectorField_snd, x₂Nullcline_def]
  constructor
  · intro h
    have heq : x₁ * (1 - Real.exp (-δ * x₂)) = r₂ * x₂ := by linarith
    exact (eq_div_iff hden).mpr heq
  · intro h
    have heq : x₁ * (1 - Real.exp (-δ * x₂)) = r₂ * x₂ := (eq_div_iff hden).mp h
    linarith

/-- Vanishing of the first component of `iarVectorField` for `0 < r₃`, `0 ≤ γ`, `0 ≤ δ`,
`0 ≤ x₂` is equivalent to `x₁ = x₁Nullcline r₃ γ δ x₂` (`\label{19}`). -/
theorem iarVectorField_fst_eq_zero_iff {r₂ r₃ γ δ x₁ x₂ : ℝ}
    (hr₃ : 0 < r₃) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hx₂ : 0 ≤ x₂) :
    (iarVectorField r₂ r₃ γ δ (x₁, x₂)).1 = 0 ↔ x₁ = x₁Nullcline r₃ γ δ x₂ := by
  have hden : r₃ + (1 - Real.exp (-δ * x₂)) + x₂ * (1 - Real.exp (-γ * x₂)) ≠ 0 :=
    (x₁Nullcline_denom_pos hr₃ hγ hδ hx₂).ne'
  rw [iarVectorField_fst, x₁Nullcline_def]
  have hid : -x₁ * x₂ * (1 - Real.exp (-γ * x₂)) + r₃ * (1 - x₁ - x₂) -
      x₁ * (1 - Real.exp (-δ * x₂)) =
      r₃ * (1 - x₂) -
        x₁ * (r₃ + (1 - Real.exp (-δ * x₂)) + x₂ * (1 - Real.exp (-γ * x₂))) := by
    ring
  rw [hid, sub_eq_zero, eq_comm, eq_div_iff hden]

private noncomputable def scaledExpQuot (u : ℝ) : ℝ :=
  u / (1 - Real.exp (-u))

private lemma hasDerivAt_scaledExpQuot {u : ℝ} (hu : 0 < u) :
    HasDerivAt scaledExpQuot
      (Real.exp (-u) * (Real.exp u - 1 - u) / (1 - Real.exp (-u)) ^ 2) u := by
  have hden : 1 - Real.exp (-u) ≠ 0 := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)]
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-u)) u := by
    simpa using (((hasDerivAt_id u).neg.exp).const_sub (1 : ℝ)).congr_deriv (by simp)
  refine ((hasDerivAt_id u).div hexp hden).congr_deriv ?_
  have hexp_prod : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  congr 1
  calc 1 * (1 - Real.exp (-u)) - u * Real.exp (-u)
      = Real.exp (-u) * Real.exp u - Real.exp (-u) - u * Real.exp (-u) := by
          rw [one_mul, hexp_prod]
    _ = Real.exp (-u) * (Real.exp u - 1 - u) := by ring

private lemma strictMonoOn_scaledExpQuot : StrictMonoOn scaledExpQuot (Ioi 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi (0 : ℝ))
    (f' := fun u ↦ Real.exp (-u) * (Real.exp u - 1 - u) / (1 - Real.exp (-u)) ^ 2)
    (fun u hu ↦ (hasDerivAt_scaledExpQuot hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hasDerivAt_scaledExpQuot (by simpa [interior_Ioi] using hu)).hasDerivWithinAt)
    (fun u hu ↦ ?_)
  have hu' : 0 < u := by simpa [interior_Ioi] using hu
  have hexp_gt : 1 + u < Real.exp u := by linarith [Real.add_one_lt_exp hu'.ne']
  have hden : 0 < 1 - Real.exp (-u) := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu')]
  exact div_pos (mul_pos (Real.exp_pos (-u)) (by linarith)) (sq_pos_of_pos hden)

/-- `x₂Nullcline r₂ δ` is strictly increasing on `(0, ∞)` when `0 < r₂` and `0 < δ`. -/
theorem x₂Nullcline_strictMonoOn {r₂ δ : ℝ} (hr₂ : 0 < r₂) (hδ : 0 < δ) :
    StrictMonoOn (x₂Nullcline r₂ δ) (Ioi 0) := by
  intro x hx y hy hxy
  have hq : x₂Nullcline r₂ δ x = (r₂ / δ) * scaledExpQuot (δ * x) := by
    rw [x₂Nullcline_def, scaledExpQuot]; field_simp [hδ.ne']
  have hq' : x₂Nullcline r₂ δ y = (r₂ / δ) * scaledExpQuot (δ * y) := by
    rw [x₂Nullcline_def, scaledExpQuot]; field_simp [hδ.ne']
  rw [hq, hq']
  exact mul_lt_mul_of_pos_left
    (strictMonoOn_scaledExpQuot (mul_pos hδ hx) (mul_pos hδ hy) (mul_lt_mul_of_pos_left hxy hδ))
    (div_pos hr₂ hδ)

/-- Right-hand limit `x₂Nullcline r₂ δ x₂ → r₂ / δ` as `x₂ → 0⁺` when `0 < δ`. -/
theorem tendsto_x₂Nullcline_nhdsGT_zero (r₂ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (x₂Nullcline r₂ δ) (𝓝[>] 0) (𝓝 (r₂ / δ)) := by
  have hd : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) 1 0 :=
    (((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub (1 : ℝ)).congr_deriv (by simp)
  have hslope : Tendsto (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (𝓝[≠] 0) (𝓝 1) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hd).congr' (Filter.Eventually.of_forall fun u ↦ ?_)
    simp [slope_def_field]
  have hquot : Tendsto scaledExpQuot (𝓝[≠] 0) (𝓝 1) := by
    have hinv := hslope.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' (Filter.Eventually.of_forall fun u ↦ ?_)
    simp [scaledExpQuot, inv_div]
  have hmul : Tendsto (fun x₂ : ℝ ↦ δ * x₂) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)).const_mul δ
    · filter_upwards [self_mem_nhdsWithin] with x₂ hx₂
      exact (mul_pos hδ hx₂).ne'
  have hcomp : Tendsto (fun x₂ : ℝ ↦ (r₂ / δ) * scaledExpQuot (δ * x₂)) (𝓝[>] 0)
      (𝓝 ((r₂ / δ) * 1)) :=
    (hquot.comp hmul).const_mul (r₂ / δ)
  rw [mul_one] at hcomp
  refine hcomp.congr' (Filter.Eventually.of_forall fun x₂ ↦ ?_)
  rw [x₂Nullcline_def, scaledExpQuot]
  field_simp [hδ.ne']

@[simp]
theorem x₂Nullcline_one (r₂ δ : ℝ) :
    x₂Nullcline r₂ δ 1 = r₂ / (1 - Real.exp (-δ)) := by
  simp [x₂Nullcline]

/-- At `x₂ = 1`, `1 ≤ x₂Nullcline r₂ δ 1` whenever `0 < δ` and `1 - exp (-δ) ≤ r₂`. -/
theorem one_le_x₂Nullcline_one {r₂ δ : ℝ} (hδ : 0 < δ) (hle : 1 - Real.exp (-δ) ≤ r₂) :
    1 ≤ x₂Nullcline r₂ δ 1 := by
  rw [x₂Nullcline_one]
  exact (one_le_div (by simpa using one_sub_exp_neg_mul_pos hδ zero_lt_one)).mpr hle

@[simp]
theorem x₁Nullcline_zero {r₃ : ℝ} (hr₃ : r₃ ≠ 0) (γ δ : ℝ) :
    x₁Nullcline r₃ γ δ 0 = 1 := by
  simp [x₁Nullcline, hr₃]

@[simp]
theorem x₁Nullcline_one (r₃ γ δ : ℝ) :
    x₁Nullcline r₃ γ δ 1 = 0 := by
  simp [x₁Nullcline]

/-- `x₁Nullcline r₃ γ δ` is strictly decreasing on `[0, 1]` when `0 < r₃`, `0 < δ`, `0 ≤ γ`. -/
theorem x₁Nullcline_strictAntiOn {r₃ γ δ : ℝ} (hr₃ : 0 < r₃) (hγ : 0 ≤ γ) (hδ : 0 < δ) :
    StrictAntiOn (x₁Nullcline r₃ γ δ) (Icc 0 1) := by
  intro x hx y hy hxy
  rw [x₁Nullcline_def, x₁Nullcline_def]
  have hDx : 0 < r₃ + (1 - Real.exp (-δ * x)) + x * (1 - Real.exp (-γ * x)) :=
    x₁Nullcline_denom_pos hr₃ hγ hδ.le hx.1
  have hDy : 0 < r₃ + (1 - Real.exp (-δ * y)) + y * (1 - Real.exp (-γ * y)) :=
    x₁Nullcline_denom_pos hr₃ hγ hδ.le hy.1
  have hnum_lt : r₃ * (1 - y) < r₃ * (1 - x) := mul_lt_mul_of_pos_left (by linarith) hr₃
  have hnum_pos : 0 < r₃ * (1 - x) := mul_pos hr₃ (by linarith [hy.2])
  have hexp_δ : 1 - Real.exp (-δ * x) < 1 - Real.exp (-δ * y) := by
    have : -δ * y < -δ * x := mul_lt_mul_of_neg_left hxy (neg_lt_zero.mpr hδ)
    linarith [Real.exp_lt_exp.mpr this]
  have hexp_γ : x * (1 - Real.exp (-γ * x)) ≤ y * (1 - Real.exp (-γ * y)) := by
    refine mul_le_mul hxy.le ?_ (one_sub_exp_neg_mul_nonneg hγ hx.1) hy.1
    have : -γ * y ≤ -γ * x := mul_le_mul_of_nonpos_left hxy.le (neg_nonpos.mpr hγ)
    linarith [Real.exp_le_exp.mpr this]
  have hden_lt : r₃ + (1 - Real.exp (-δ * x)) + x * (1 - Real.exp (-γ * x)) <
      r₃ + (1 - Real.exp (-δ * y)) + y * (1 - Real.exp (-γ * y)) := by linarith
  exact (div_lt_div_of_pos_right hnum_lt hDy).trans (div_lt_div_of_pos_left hnum_pos hDx hden_lt)

/-- For `x₂ ∈ (0, 1)`, `x₁Nullcline r₃ γ δ x₂ ∈ (0, 1)` when `0 < r₃`, `0 ≤ γ`, `0 ≤ δ`. -/
theorem x₁Nullcline_mem_Ioo {r₃ γ δ x₂ : ℝ} (hr₃ : 0 < r₃) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hx₂ : x₂ ∈ Ioo 0 1) :
    x₁Nullcline r₃ γ δ x₂ ∈ Ioo 0 1 := by
  rw [x₁Nullcline_def, mem_Ioo]
  have hden := x₁Nullcline_denom_pos hr₃ hγ hδ hx₂.1.le
  have hnum : 0 < r₃ * (1 - x₂) := mul_pos hr₃ (sub_pos.mpr hx₂.2)
  refine ⟨div_pos hnum hden, (div_lt_one hden).mpr ?_⟩
  have h1 := one_sub_exp_neg_mul_nonneg hδ hx₂.1.le
  have h2 := mul_nonneg hx₂.1.le (one_sub_exp_neg_mul_nonneg hγ hx₂.1.le)
  have h3 : 0 < r₃ * x₂ := mul_pos hr₃ hx₂.1
  linarith

end Nullclines

/-! ### 2. Existence and Uniqueness of the Major Shimmering Equilibrium on `𝒮*` -/

section MajorEquilibrium

/-- **Existence and uniqueness of the major shimmering equilibrium on `𝒮* = [0, 1] × (0, 1]`**:
for `0 ≤ r₂`, `1 - exp (-δ) ≤ r₂ < δ`, `0 < r₃`, and `0 ≤ γ`, there exists a unique equilibrium
`x* ∈ unitSquareStar` of `iarVectorField r₂ r₃ γ δ`. -/
theorem existsUnique_majorShimmeringEquilibrium {r₂ r₃ γ δ : ℝ}
    (hr₂ : 0 ≤ r₂) (hr₂_low : 1 - Real.exp (-δ) ≤ r₂) (hr₂_high : r₂ < δ)
    (hr₃ : 0 < r₃) (hγ : 0 ≤ γ) :
    ∃! xStar : ℝ × ℝ, xStar ∈ unitSquareStar ∧ iarVectorField r₂ r₃ γ δ xStar = 0 := by
  have hδ : 0 < δ := delta_pos_of_one_sub_exp_lt hr₂ hr₂_high
  have hr₂_pos : 0 < r₂ := r₂_pos_of_one_sub_exp_le hδ hr₂_low
  let k : ℝ → ℝ := fun x₂ ↦ x₂Nullcline r₂ δ x₂ - x₁Nullcline r₃ γ δ x₂
  have hk_mono : StrictMonoOn k (Ioc 0 1) := by
    intro a ha b hb hab
    have hg := x₂Nullcline_strictMonoOn hr₂_pos hδ ha.1 hb.1 hab
    have hh := x₁Nullcline_strictAntiOn hr₃ hγ hδ ⟨ha.1.le, ha.2⟩ ⟨hb.1.le, hb.2⟩ hab
    dsimp [k]; linarith
  have hk_cont : ContinuousOn k (Ioc 0 1) := by
    refine ContinuousOn.sub ?_ ?_
    · refine (continuousOn_const.mul continuousOn_id).div ?_ fun x hx ↦
        (one_sub_exp_neg_mul_pos hδ hx.1).ne'
      exact continuousOn_const.sub (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn
    · refine (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div ?_
        fun x hx ↦ (x₁Nullcline_denom_pos hr₃ hγ hδ.le hx.1.le).ne'
      refine (continuousOn_const.add (continuousOn_const.sub (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn)).add
        (continuousOn_id.mul (continuousOn_const.sub (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn))
  have hk_lim : Tendsto k (𝓝[>] 0) (𝓝 (r₂ / δ - 1)) := by
    have hh_lim : Tendsto (x₁Nullcline r₃ γ δ) (𝓝[>] 0) (𝓝 1) := by
      have hh0 : ContinuousAt (x₁Nullcline r₃ γ δ) 0 := by
        refine ((continuous_const.mul (continuous_const.sub continuous_id)).continuousAt).div ?_
          (by simpa using (x₁Nullcline_denom_pos hr₃ hγ hδ.le le_rfl).ne')
        refine (continuous_const.add (continuous_const.sub (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)))).add
          (continuous_id.mul (continuous_const.sub (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)))) |>.continuousAt
      simpa [x₁Nullcline_zero hr₃.ne'] using tendsto_nhdsWithin_of_tendsto_nhds hh0.tendsto
    exact (tendsto_x₂Nullcline_nhdsGT_zero r₂ hδ).sub hh_lim
  have hk_neg_lt : r₂ / δ - 1 < 0 := sub_neg.mpr ((div_lt_one hδ).mpr hr₂_high)
  obtain ⟨ε, hε_neg, hε_mem⟩ :=
    ((hk_lim.eventually (Iio_mem_nhds hk_neg_lt)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨hε_pos, hε_lt1⟩ := mem_Ioo.mp hε_mem
  have hk_one : 0 < k 1 := by
    dsimp [k]; rw [x₁Nullcline_one]; linarith [one_le_x₂Nullcline_one hδ hr₂_low]
  have hsub : Icc ε 1 ⊆ Ioc 0 1 := fun x hx ↦ ⟨lt_of_lt_of_le hε_pos hx.1, hx.2⟩
  obtain ⟨x₂Star, hx₂_icc, hk_zero⟩ :=
    intermediate_value_Icc hε_lt1.le (hk_cont.mono hsub) ⟨hε_neg.le, hk_one.le⟩
  have hx₂_ne_ε : x₂Star ≠ ε := fun h ↦ by linarith [h ▸ hk_zero]
  have hx₂_ne_one : x₂Star ≠ 1 := fun h ↦ by linarith [h ▸ hk_zero]
  have hx₂_ioo : x₂Star ∈ Ioo 0 1 :=
    ⟨lt_trans hε_pos (lt_of_le_of_ne hx₂_icc.1 hx₂_ne_ε.symm),
      lt_of_le_of_ne hx₂_icc.2 hx₂_ne_one⟩
  let xStar : ℝ × ℝ := (x₁Nullcline r₃ γ δ x₂Star, x₂Star)
  have hx₁_ioo : xStar.1 ∈ Ioo 0 1 := x₁Nullcline_mem_Ioo hr₃ hγ hδ.le hx₂_ioo
  have hxStar_mem : xStar ∈ unitSquareStar :=
    mem_unitSquareStar_iff.mpr ⟨⟨hx₁_ioo.1.le, hx₁_ioo.2.le⟩, ⟨hx₂_ioo.1, hx₂_ioo.2.le⟩⟩
  have hxStar_eq_g : xStar.1 = x₂Nullcline r₂ δ x₂Star := by
    dsimp [xStar, k] at hk_zero ⊢; linarith
  have hxStar_zero : iarVectorField r₂ r₃ γ δ xStar = 0 := by
    ext
    · exact (iarVectorField_fst_eq_zero_iff hr₃ hγ hδ.le hx₂_ioo.1.le).mpr rfl
    · exact (iarVectorField_snd_eq_zero_iff hδ hx₂_ioo.1).mpr hxStar_eq_g
  refine ⟨xStar, ⟨hxStar_mem, hxStar_zero⟩, fun ⟨y₁, y₂⟩ ⟨hy_mem, hy_zero⟩ ↦ ?_⟩
  have hy₂_ioc : y₂ ∈ Ioc 0 1 := (mem_unitSquareStar_iff.mp hy_mem).2
  have hy_eq_g : y₁ = x₂Nullcline r₂ δ y₂ :=
    (iarVectorField_snd_eq_zero_iff hδ hy₂_ioc.1).mp (congrArg Prod.snd hy_zero)
  have hy_eq_h : y₁ = x₁Nullcline r₃ γ δ y₂ :=
    (iarVectorField_fst_eq_zero_iff hr₃ hγ hδ.le hy₂_ioc.1.le).mp (congrArg Prod.fst hy_zero)
  have hky : k y₂ = k x₂Star := by
    rw [hk_zero]; dsimp [k]; linarith
  have hy₂_eq : y₂ = x₂Star := hk_mono.injOn hy₂_ioc ⟨hx₂_ioo.1, hx₂_ioo.2.le⟩ hky
  ext
  · rw [hy_eq_h, hy₂_eq]
  · exact hy₂_eq

/-- Every equilibrium `x* ∈ unitSquareStar` of `iarVectorField r₂ r₃ γ δ` in the major shimmering
regime has both coordinates strictly in `(0, 1)`. -/
theorem majorShimmeringEquilibrium_coords_mem_Ioo {r₂ r₃ γ δ : ℝ} {xStar : ℝ × ℝ}
    (hr₂ : 0 ≤ r₂) (hr₂_low : 1 - Real.exp (-δ) ≤ r₂) (hr₂_high : r₂ < δ)
    (hr₃ : 0 < r₃) (hγ : 0 ≤ γ)
    (hmem : xStar ∈ unitSquareStar) (hzero : iarVectorField r₂ r₃ γ δ xStar = 0) :
    xStar.1 ∈ Ioo 0 1 ∧ xStar.2 ∈ Ioo 0 1 := by
  rcases xStar with ⟨x₁Star, x₂Star⟩
  have hδ : 0 < δ := delta_pos_of_one_sub_exp_lt hr₂ hr₂_high
  have hx₂_ioc : x₂Star ∈ Ioc 0 1 := (mem_unitSquareStar_iff.mp hmem).2
  have hx_eq_g : x₁Star = x₂Nullcline r₂ δ x₂Star :=
    (iarVectorField_snd_eq_zero_iff hδ hx₂_ioc.1).mp (congrArg Prod.snd hzero)
  have hx_eq_h : x₁Star = x₁Nullcline r₃ γ δ x₂Star :=
    (iarVectorField_fst_eq_zero_iff hr₃ hγ hδ.le hx₂_ioc.1.le).mp (congrArg Prod.fst hzero)
  have hx₂_ne_one : x₂Star ≠ 1 := fun h1 ↦ by
    have hg1 : 1 ≤ x₁Star := by rw [hx_eq_g, h1]; exact one_le_x₂Nullcline_one hδ hr₂_low
    have hh1 : x₁Star = 0 := by rw [hx_eq_h, h1, x₁Nullcline_one]
    linarith
  have hx₂_ioo : x₂Star ∈ Ioo 0 1 := ⟨hx₂_ioc.1, lt_of_le_of_ne hx₂_ioc.2 hx₂_ne_one⟩
  refine ⟨?_, hx₂_ioo⟩
  rw [hx_eq_h]
  exact x₁Nullcline_mem_Ioo hr₃ hγ hδ.le hx₂_ioo

end MajorEquilibrium

/-! ### 3. Linearization and Hopf-Bifurcation Exclusion (`\label{20}`–`\label{21}`) -/

section MajorLinearization

/-- Jacobian matrix `Df(x₁, x₂)` of `iarVectorField r₂ r₃ γ δ` at `(x₁, x₂)`
(`\label{20}`–`\label{21}`). -/
noncomputable def majorLinearizationMatrix (r₂ r₃ γ δ x₁ x₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(x₂ * (1 - Real.exp (-γ * x₂)) + r₃ + (1 - Real.exp (-δ * x₂)))
    | 0, 1 => -x₁ * (1 - Real.exp (-γ * x₂) + γ * x₂ * Real.exp (-γ * x₂)) -
        r₃ - δ * x₁ * Real.exp (-δ * x₂)
    | 1, 0 => 1 - Real.exp (-δ * x₂)
    | 1, 1 => -r₂ + δ * x₁ * Real.exp (-δ * x₂)

/-- Defining matrix formula for `majorLinearizationMatrix`. -/
theorem majorLinearizationMatrix_def (r₂ r₃ γ δ x₁ x₂ : ℝ) :
    majorLinearizationMatrix r₂ r₃ γ δ x₁ x₂ =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => -(x₂ * (1 - Real.exp (-γ * x₂)) + r₃ + (1 - Real.exp (-δ * x₂)))
        | 0, 1 => -x₁ * (1 - Real.exp (-γ * x₂) + γ * x₂ * Real.exp (-γ * x₂)) -
            r₃ - δ * x₁ * Real.exp (-δ * x₂)
        | 1, 0 => 1 - Real.exp (-δ * x₂)
        | 1, 1 => -r₂ + δ * x₁ * Real.exp (-δ * x₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [majorLinearizationMatrix]

@[simp]
theorem majorLinearizationMatrix_zero_zero (r₂ r₃ γ δ x₁ x₂ : ℝ) :
    majorLinearizationMatrix r₂ r₃ γ δ x₁ x₂ 0 0 =
      -(x₂ * (1 - Real.exp (-γ * x₂)) + r₃ + (1 - Real.exp (-δ * x₂))) := by
  simp [majorLinearizationMatrix]

@[simp]
theorem majorLinearizationMatrix_zero_one (r₂ r₃ γ δ x₁ x₂ : ℝ) :
    majorLinearizationMatrix r₂ r₃ γ δ x₁ x₂ 0 1 =
      -x₁ * (1 - Real.exp (-γ * x₂) + γ * x₂ * Real.exp (-γ * x₂)) -
        r₃ - δ * x₁ * Real.exp (-δ * x₂) := by
  simp [majorLinearizationMatrix]

@[simp]
theorem majorLinearizationMatrix_one_zero (r₂ r₃ γ δ x₁ x₂ : ℝ) :
    majorLinearizationMatrix r₂ r₃ γ δ x₁ x₂ 1 0 = 1 - Real.exp (-δ * x₂) := by
  simp [majorLinearizationMatrix]

@[simp]
theorem majorLinearizationMatrix_one_one (r₂ r₃ γ δ x₁ x₂ : ℝ) :
    majorLinearizationMatrix r₂ r₃ γ δ x₁ x₂ 1 1 = -r₂ + δ * x₁ * Real.exp (-δ * x₂) := by
  simp [majorLinearizationMatrix]

private lemma hasFDerivAt_one_sub_exp_snd_at (c : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ 1 - Real.exp (-c * p.2))
      ((c * Real.exp (-c * x.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  have h0 := ((Real.hasDerivAt_exp (-c * x.2)).comp x.2
    ((hasDerivAt_id x.2).const_mul (-c))).const_sub (1 : ℝ)
  have h1 : HasDerivAt (fun x₂ : ℝ ↦ 1 - Real.exp (-c * x₂)) (c * Real.exp (-c * x.2)) x.2 :=
    h0.congr_deriv (by simp; ring)
  have h2 := h1.hasFDerivAt.comp x
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x))
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ (c * Real.exp (-c * x.2)) ∘SL
      ContinuousLinearMap.snd ℝ ℝ ℝ =
      (c * Real.exp (-c * x.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    ContinuousLinearMap.ext fun v ↦ by simp [mul_comm]
  exact hclm ▸ h2

/-- Fréchet derivative of `iarVectorField r₂ r₃ γ δ` at any `x : ℝ × ℝ` equals
`ODE.prodMatrixCLM (majorLinearizationMatrix r₂ r₃ γ δ x.1 x.2)`. -/
theorem hasFDerivAt_iarVectorField (r₂ r₃ γ δ : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (iarVectorField r₂ r₃ γ δ)
      (ODE.prodMatrixCLM (majorLinearizationMatrix r₂ r₃ γ δ x.1 x.2)) x := by
  have hx₁ : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    hasFDerivAt_fst
  have hx₂ : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    hasFDerivAt_snd
  have hexpγ := hasFDerivAt_one_sub_exp_snd_at γ x
  have hexpδ := hasFDerivAt_one_sub_exp_snd_at δ x
  have ht1 : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.1 * p.2 * (1 - Real.exp (-γ * p.2)))
      ((-x.2 * (1 - Real.exp (-γ * x.2))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-x.1 * (1 - Real.exp (-γ * x.2) + γ * x.2 * Real.exp (-γ * x.2))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    ((((hx₁.mul hx₂).mul hexpγ).const_mul (-1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by dsimp; ring)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp; ring)
  have ht2 : HasFDerivAt (fun p : ℝ × ℝ ↦ r₃ * (1 - p.1 - p.2))
      ((-r₃) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-r₃) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
    have h12 := ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub hx₁).sub hx₂
    exact (h12.const_mul r₃).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp; ring)
  have ht3 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * (1 - Real.exp (-δ * p.2)))
      ((1 - Real.exp (-δ * x.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (δ * x.1 * Real.exp (-δ * x.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    (hx₁.mul hexpδ).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp; ring)
  have hf₁ : HasFDerivAt (fun p : ℝ × ℝ ↦ (iarVectorField r₂ r₃ γ δ p).1)
      ((majorLinearizationMatrix r₂ r₃ γ δ x.1 x.2 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (majorLinearizationMatrix r₂ r₃ γ δ x.1 x.2 0 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    (((ht1.add ht2).sub ht3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ⟨p₁, p₂⟩ ↦ by
        simp only [iarVectorField_fst]; dsimp)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp; ring)
  have hf₂ : HasFDerivAt (fun p : ℝ × ℝ ↦ (iarVectorField r₂ r₃ γ δ p).2)
      ((majorLinearizationMatrix r₂ r₃ γ δ x.1 x.2 1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (majorLinearizationMatrix r₂ r₃ γ δ x.1 x.2 1 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    (((hx₂.const_mul (-r₂)).add ht3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ⟨p₁, p₂⟩ ↦ by
        simp only [iarVectorField_snd]; dsimp)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp; ring)
  exact (hf₁.prodMk hf₂).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [ODE.prodMatrixCLM_apply])

private lemma majorLinearizationMatrix_one_one_neg {r₂ r₃ γ δ : ℝ} {xStar : ℝ × ℝ}
    (hr₂ : 0 ≤ r₂) (hr₂_low : 1 - Real.exp (-δ) ≤ r₂) (hr₂_high : r₂ < δ)
    (hr₃ : 0 < r₃) (hγ : 0 ≤ γ)
    (hmem : xStar ∈ unitSquareStar) (hzero : iarVectorField r₂ r₃ γ δ xStar = 0) :
    majorLinearizationMatrix r₂ r₃ γ δ xStar.1 xStar.2 1 1 < 0 := by
  have hδ : 0 < δ := delta_pos_of_one_sub_exp_lt hr₂ hr₂_high
  obtain ⟨hx₁_ioo, hx₂_ioo⟩ :=
    majorShimmeringEquilibrium_coords_mem_Ioo hr₂ hr₂_low hr₂_high hr₃ hγ hmem hzero
  rcases xStar with ⟨x₁Star, x₂Star⟩
  have hsnd : r₂ * x₂Star = x₁Star * (1 - Real.exp (-δ * x₂Star)) := by
    have h := congrArg Prod.snd hzero
    simp only [iarVectorField_snd, Prod.snd_zero] at h
    linarith
  let u : ℝ := δ * x₂Star
  have hu : 0 < u := mul_pos hδ hx₂_ioo.1
  have hexp_gt : 1 + u < Real.exp u := by linarith [Real.add_one_lt_exp hu.ne']
  have hexp_prod : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hid : x₂Star * (majorLinearizationMatrix r₂ r₃ γ δ x₁Star x₂Star 1 1) =
      -(x₁Star * Real.exp (-u) * (Real.exp u - 1 - u)) := by
    rw [majorLinearizationMatrix_one_one]
    have hu_neg : -δ * x₂Star = -u := by dsimp [u]; ring
    have h1 : x₂Star * (-r₂ + δ * x₁Star * Real.exp (-δ * x₂Star)) =
        -(r₂ * x₂Star) + x₁Star * u * Real.exp (-u) := by
      rw [hu_neg]
      dsimp [u]
      ring
    rw [h1, hsnd, hu_neg]
    calc -(x₁Star * (1 - Real.exp (-u))) + x₁Star * u * Real.exp (-u)
        = -(x₁Star * (Real.exp (-u) * Real.exp u - Real.exp (-u))) +
            x₁Star * u * Real.exp (-u) := by rw [hexp_prod]
      _ = -(x₁Star * Real.exp (-u) * (Real.exp u - 1 - u)) := by ring
  have hprod_neg : x₂Star * (majorLinearizationMatrix r₂ r₃ γ δ x₁Star x₂Star 1 1) < 0 := by
    rw [hid]
    exact neg_lt_zero.mpr (mul_pos (mul_pos hx₁_ioo.1 (Real.exp_pos (-u))) (by linarith))
  exact (mul_neg_iff.mp hprod_neg).resolve_right (fun h ↦ by linarith [hx₂_ioo.1]) |>.2

/-- **Hopf-bifurcation exclusion (`\label{20}`–`\label{21}`)**: the trace of the linearization
matrix at the major shimmering steady state `x* ∈ unitSquareStar` is strictly negative. -/
theorem majorLinearizationMatrix_trace_neg {r₂ r₃ γ δ : ℝ} {xStar : ℝ × ℝ}
    (hr₂ : 0 ≤ r₂) (hr₂_low : 1 - Real.exp (-δ) ≤ r₂) (hr₂_high : r₂ < δ)
    (hr₃ : 0 < r₃) (hγ : 0 ≤ γ)
    (hmem : xStar ∈ unitSquareStar) (hzero : iarVectorField r₂ r₃ γ δ xStar = 0) :
    (majorLinearizationMatrix r₂ r₃ γ δ xStar.1 xStar.2).trace < 0 := by
  have hδ : 0 < δ := delta_pos_of_one_sub_exp_lt hr₂ hr₂_high
  obtain ⟨_, hx₂_ioo⟩ :=
    majorShimmeringEquilibrium_coords_mem_Ioo hr₂ hr₂_low hr₂_high hr₃ hγ hmem hzero
  have h00 : majorLinearizationMatrix r₂ r₃ γ δ xStar.1 xStar.2 0 0 < 0 := by
    rw [majorLinearizationMatrix_zero_zero]
    have h1 := mul_nonneg hx₂_ioo.1.le (one_sub_exp_neg_mul_nonneg hγ hx₂_ioo.1.le)
    have h2 := one_sub_exp_neg_mul_pos hδ hx₂_ioo.1
    linarith
  have h11 := majorLinearizationMatrix_one_one_neg hr₂ hr₂_low hr₂_high hr₃ hγ hmem hzero
  rw [Matrix.trace_fin_two]
  linarith

/-- The determinant of the linearization matrix at the major shimmering steady state
`x* ∈ unitSquareStar` is strictly positive. -/
theorem majorLinearizationMatrix_det_pos {r₂ r₃ γ δ : ℝ} {xStar : ℝ × ℝ}
    (hr₂ : 0 ≤ r₂) (hr₂_low : 1 - Real.exp (-δ) ≤ r₂) (hr₂_high : r₂ < δ)
    (hr₃ : 0 < r₃) (hγ : 0 ≤ γ)
    (hmem : xStar ∈ unitSquareStar) (hzero : iarVectorField r₂ r₃ γ δ xStar = 0) :
    0 < (majorLinearizationMatrix r₂ r₃ γ δ xStar.1 xStar.2).det := by
  have hδ : 0 < δ := delta_pos_of_one_sub_exp_lt hr₂ hr₂_high
  obtain ⟨hx₁_ioo, hx₂_ioo⟩ :=
    majorShimmeringEquilibrium_coords_mem_Ioo hr₂ hr₂_low hr₂_high hr₃ hγ hmem hzero
  have h00 : majorLinearizationMatrix r₂ r₃ γ δ xStar.1 xStar.2 0 0 < 0 := by
    rw [majorLinearizationMatrix_zero_zero]
    have h1 := mul_nonneg hx₂_ioo.1.le (one_sub_exp_neg_mul_nonneg hγ hx₂_ioo.1.le)
    have h2 := one_sub_exp_neg_mul_pos hδ hx₂_ioo.1
    linarith
  have h01 : majorLinearizationMatrix r₂ r₃ γ δ xStar.1 xStar.2 0 1 < 0 := by
    rw [majorLinearizationMatrix_zero_one]
    have h1 : 0 ≤ xStar.1 *
        (1 - Real.exp (-γ * xStar.2) + γ * xStar.2 * Real.exp (-γ * xStar.2)) :=
      mul_nonneg hx₁_ioo.1.le (add_nonneg (one_sub_exp_neg_mul_nonneg hγ hx₂_ioo.1.le)
        (mul_nonneg (mul_nonneg hγ hx₂_ioo.1.le) (Real.exp_pos _).le))
    have h2 : 0 ≤ δ * xStar.1 * Real.exp (-δ * xStar.2) :=
      mul_nonneg (mul_nonneg hδ.le hx₁_ioo.1.le) (Real.exp_pos _).le
    linarith
  have h10 : 0 < majorLinearizationMatrix r₂ r₃ γ δ xStar.1 xStar.2 1 0 := by
    rw [majorLinearizationMatrix_one_zero]
    exact one_sub_exp_neg_mul_pos hδ hx₂_ioo.1
  have h11 := majorLinearizationMatrix_one_one_neg hr₂ hr₂_low hr₂_high hr₃ hγ hmem hzero
  rw [Matrix.det_fin_two]
  nlinarith [mul_pos_of_neg_of_neg h00 h11, mul_neg_of_neg_of_pos h01 h10]

/-- Local asymptotic stability of the major shimmering steady state `x* ∈ unitSquareStar` via
the Planar Indirect Lyapunov Theorem. -/
theorem isLocallyAsymptoticallyStable_majorShimmeringEquilibrium {r₂ r₃ γ δ : ℝ}
    {xStar : ℝ × ℝ} (hr₂ : 0 ≤ r₂) (hr₂_low : 1 - Real.exp (-δ) ≤ r₂) (hr₂_high : r₂ < δ)
    (hr₃ : 0 < r₃) (hγ : 0 ≤ γ)
    (hmem : xStar ∈ unitSquareStar) (hzero : iarVectorField r₂ r₃ γ δ xStar = 0) :
    ODE.IsLocallyAsymptoticallyStable (iarVectorField r₂ r₃ γ δ) xStar :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hzero
    (hasFDerivAt_iarVectorField r₂ r₃ γ δ xStar)
    (majorLinearizationMatrix_trace_neg hr₂ hr₂_low hr₂_high hr₃ hγ hmem hzero)
    (majorLinearizationMatrix_det_pos hr₂ hr₂_low hr₂_high hr₃ hγ hmem hzero)

/-- Non-degenerate parameter witness for the Figure 4(a) major shimmering regime
(`r₂ = 0.9`, `r₃ = 0.1`, `λ = 0.8`, `k_B = 10`, `k_G = 1`, `α = 0.9`, `β = 0.9`): all major
shimmering hypotheses hold and `iarVectorField` admits a unique interior steady state
`x* ∈ unitSquareStar` which is locally asymptotically stable. -/
theorem fig4a_majorShimmeringRegime_witness :
    ∃! xStar ∈ unitSquareStar,
      iarVectorField 0.9 0.1 (gammaParam 0.8 0.9 10) (deltaParam 0.8 0.9 1) xStar = 0 ∧
        ODE.IsLocallyAsymptoticallyStable
          (iarVectorField 0.9 0.1 (gammaParam 0.8 0.9 10) (deltaParam 0.8 0.9 1)) xStar := by
  have hr₂ : (0 : ℝ) ≤ 0.9 := by norm_num
  have hr₃ : (0 : ℝ) < 0.1 := by norm_num
  have hγ : 0 ≤ gammaParam 0.8 0.9 10 :=
    gammaParam_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hδ_eq : deltaParam 0.8 0.9 1 = (9 / 10 : ℝ) * Real.log 5 := by
    rw [deltaParam_def]
    norm_num
  have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hexp10 : Real.exp 10 < Real.exp (9 * Real.log 5) := by
    calc
      Real.exp 10 = Real.exp ((10 : ℕ) * (1 : ℝ)) := by norm_num
      _ = Real.exp 1 ^ 10 := Real.exp_nat_mul 1 10
      _ < (3 : ℝ) ^ 10 := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
      _ < (5 : ℝ) ^ 9 := by norm_num
      _ = Real.exp (Real.log 5) ^ 9 := by rw [Real.exp_log (by norm_num)]
      _ = Real.exp ((9 : ℕ) * Real.log 5) := (Real.exp_nat_mul (Real.log 5) 9).symm
      _ = Real.exp (9 * Real.log 5) := by norm_num
  have hlog5_gt : (10 : ℝ) < 9 * Real.log 5 := Real.exp_lt_exp.mp hexp10
  have hr₂_high : (0.9 : ℝ) < deltaParam 0.8 0.9 1 := by
    rw [hδ_eq]
    linarith
  have hδ_lt : deltaParam 0.8 0.9 1 < Real.log 5 := by
    rw [hδ_eq]
    linarith
  have hexp_neg : (1 / 5 : ℝ) < Real.exp (-deltaParam 0.8 0.9 1) := by
    calc
      (1 / 5 : ℝ) = (Real.exp (Real.log 5))⁻¹ := by rw [Real.exp_log (by norm_num)]; norm_num
      _ = Real.exp (-Real.log 5) := (Real.exp_neg (Real.log 5)).symm
      _ < Real.exp (-deltaParam 0.8 0.9 1) := Real.exp_lt_exp.mpr (neg_lt_neg hδ_lt)
  have hr₂_low : 1 - Real.exp (-deltaParam 0.8 0.9 1) ≤ 0.9 := by linarith
  obtain ⟨xStar, ⟨hx_mem, hx_zero⟩, hx_uniq⟩ :=
    existsUnique_majorShimmeringEquilibrium hr₂ hr₂_low hr₂_high hr₃ hγ
  have hx_las :
      ODE.IsLocallyAsymptoticallyStable
        (iarVectorField 0.9 0.1 (gammaParam 0.8 0.9 10) (deltaParam 0.8 0.9 1)) xStar :=
    isLocallyAsymptoticallyStable_majorShimmeringEquilibrium
      hr₂ hr₂_low hr₂_high hr₃ hγ hx_mem hx_zero
  exact ⟨xStar, ⟨hx_mem, hx_zero, hx_las⟩, fun y ⟨hy_mem, hy_zero, _⟩ ↦ hx_uniq y ⟨hy_mem, hy_zero⟩⟩

end MajorLinearization

end Papers.arxiv_2401_14145
