module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2411_07951.Bubbles

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Concentration Parameter `δ_β`, Planar Symmetries, and Multi-Bubble Ansatz

Unique concentration parameter `δ_β ∈ (0, e⁻²)`, planar rotations `\mathscr{R}_θ`, reflections,
polygon vertices `ξ_{t,j}`, multi-bubble sum `V`, and total kernel mode `Z_{k,t}` for
Fernández–Medina–Pistoia (*Blowing-up solutions to competitive critical systems in dimension 3*,
`arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.deltaBeta`, `existsUnique_deltaBeta`, `deltaBeta_pos`,
  `deltaBeta_lt_exp_neg_two`, `sqrt_deltaBeta_mul_abs_log`, `deltaBeta_mul_abs_eq`,
  `sqrt_deltaBeta_mul_abs_eq`, `tendsto_deltaBeta_atBot`, `tendsto_abs_log_deltaBeta_atBot`:
  unique concentration parameter `δ_β ∈ (0, e⁻²)` solving `δ^{1/2} |log δ| = -1 / β` for
  `β < -√2`.
* `rotMatrix`, `rot`, `reflX2`, `reflX3`, `rotPoly`:
  planar rotations `\mathscr{R}_θ`, coordinate reflections across `x₂ = 0` and `x₃ = 0`, and
  fractional polygon rotations `\mathscr{R}_{r,k}`.
* `xi`, `Utj`, `UtjD1p0`, `V`, `VD1p0`, `Z0tj`, `Z0tjD1p0`, `Zkt`, `ZktD1p0`:
  polygon centers `ξ_{t,j}`, multi-bubble sum `V = ∑ U_{t,j}`, and kernel sum `Z_{k,t}`.

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * `\eqref{E.rotmatrix}`, `\eqref{E.rotation}`, `\eqref{E.rotationIntro}`:
    `rotMatrix`, `rot`, `rotPoly`.
  * `\eqref{E.delta_beta}`, `\eqref{E.sumofbubbles}`, `\eqref{E.Z}`:
    `deltaBeta`, `xi`, `Utj`, `V`, `VD1p0`, `Z0tj`, `Zkt`, `ZktD1p0`.

## Formalization Notes

None in this module (concentration parameter and ansatz definitions; see
`SymmetryAndProjections.lean` and `Errata.lean` for `\eqref{E.Kk}`, `\ref{T.mainResultIntro}`,
and `\ref{P.reduction3}`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

/-! ### 1. Concentration Parameter `δ_β` -/

private def deltaFn (δ : ℝ) : ℝ :=
  Real.sqrt δ * (-Real.log δ)

private lemma deltaFn_eq_mul_abs_log {δ : ℝ} (hδ : δ ≤ Real.exp (-2)) :
    Real.sqrt δ * |Real.log δ| = deltaFn δ := by
  by_cases h0 : δ ≤ 0
  · have hsqrt : Real.sqrt δ = 0 := Real.sqrt_eq_zero'.mpr h0
    simp [deltaFn, hsqrt]
  · push Not at h0
    have hlog : Real.log δ ≤ -2 := by
      have := Real.log_le_log h0 hδ
      rwa [Real.log_exp] at this
    rw [deltaFn, abs_of_nonpos (by linarith)]

private lemma deltaFn_strictMonoOn :
    StrictMonoOn deltaFn (Set.Ioc 0 (Real.exp (-2))) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) ?_ fun x hx ↦ ?_
  · intro x hx
    rcases hx with ⟨hx0, _⟩
    exact ((Real.continuous_sqrt.continuousAt).mul
      ((Real.continuousAt_log hx0.ne').neg)).continuousWithinAt
  · rw [interior_Ioc] at hx
    rcases hx with ⟨hx0, hxe⟩
    have hsqrt_d : HasDerivAt Real.sqrt (2 * Real.sqrt x)⁻¹ x := by
      simpa only [one_div] using Real.hasDerivAt_sqrt hx0.ne'
    have hlog_d : HasDerivAt (fun y ↦ -Real.log y) (-x⁻¹) x :=
      (Real.hasDerivAt_log hx0.ne').neg
    have hf : HasDerivAt deltaFn
        ((2 * Real.sqrt x)⁻¹ * (-Real.log x) + Real.sqrt x * (-x⁻¹)) x :=
      hsqrt_d.mul hlog_d
    rw [hf.deriv]
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hlog_lt : Real.log x < -2 := by
      have := Real.log_lt_log hx0 hxe
      rwa [Real.log_exp] at this
    have hsimp : (2 * Real.sqrt x)⁻¹ * (-Real.log x) + Real.sqrt x * (-x⁻¹) =
        (2 * Real.sqrt x)⁻¹ * (-Real.log x - 2) := by
      have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
      field_simp [hsqrt_pos.ne', hx0.ne']
      rw [hsq]
      ring
    rw [hsimp]
    exact mul_pos (inv_pos.mpr (by positivity)) (by linarith)

private lemma one_div_sqrt_two_lt_two_div_exp : (1 : ℝ) / Real.sqrt 2 < 2 / Real.exp 1 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hsq : Real.exp 1 ^ 2 < 8 := by nlinarith
  rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr two_pos) he_pos, one_mul, ← Real.sqrt_sq he_pos.le,
    ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)]
  apply Real.sqrt_lt_sqrt (sq_nonneg _)
  rw [mul_pow, Real.sq_sqrt two_pos.le]
  linarith

/-- Existence and uniqueness of `δ ∈ (0, e⁻²)` solving `√δ |log δ| = -1 / β` when `β < -√2`. -/
theorem existsUnique_deltaBeta {β : ℝ} (hβ : β < -Real.sqrt 2) :
    ∃! δ ∈ Set.Ioo (0 : ℝ) (Real.exp (-2)), Real.sqrt δ * |Real.log δ| = -1 / β := by
  have hβ_neg : β < 0 := hβ.trans (neg_lt_zero.mpr (Real.sqrt_pos.mpr two_pos))
  have hrhs_pos : 0 < -1 / β := div_pos_of_neg_of_neg (by norm_num) hβ_neg
  have hrhs_lt : -1 / β < 2 / Real.exp 1 := by
    have hlt : -1 / β < 1 / Real.sqrt 2 := by
      rw [show -1 / β = (-β)⁻¹ by ring, one_div]
      exact inv_strictAnti₀ (Real.sqrt_pos.mpr two_pos) (by linarith)
    exact hlt.trans one_div_sqrt_two_lt_two_div_exp
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / (-1 / β) + 2)
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) < N :=
      lt_of_le_of_lt (by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hrhs_pos]) hN
    exact_mod_cast this.le
  let a : ℝ := Real.exp (-2 * (N : ℝ))
  let b : ℝ := Real.exp (-2)
  have ha0 : 0 < a := Real.exp_pos _
  have hab : a < b := Real.exp_lt_exp.mpr (by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith)
  have hfa : deltaFn a < -1 / β := by
    have hsqrt_a : Real.sqrt a = Real.exp (-(N : ℝ)) := by
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, sq, ← Real.exp_add]
      ring_nf
    have hlog_a : -Real.log a = 2 * (N : ℝ) := by rw [Real.log_exp]; ring
    have hexpN : (N : ℝ) ^ 2 / 2 ≤ Real.exp (N : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) N) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at h
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hN_pos : (0 : ℝ) < N := by positivity
    rw [deltaFn, hsqrt_a, hlog_a, Real.exp_neg, inv_mul_eq_div]
    calc 2 * (N : ℝ) / Real.exp (N : ℝ)
        ≤ 2 * (N : ℝ) / ((N : ℝ) ^ 2 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hexpN
      _ = 4 / (N : ℝ) := by field_simp [hN_pos.ne']; norm_num
      _ < -1 / β := by
          rw [div_lt_iff₀ hN_pos]
          have h1 : 4 / (-1 / β) < (N : ℝ) := by linarith
          rw [div_lt_iff₀ hrhs_pos] at h1
          linarith
  have hfb : deltaFn b = 2 / Real.exp 1 := by
    have hsqrt_b : Real.sqrt b = (Real.exp 1)⁻¹ := by
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (by positivity),
        ← Real.exp_neg 1, sq, ← Real.exp_add]
      ring_nf
    rw [deltaFn, hsqrt_b, Real.log_exp]; ring
  have hcont : ContinuousOn deltaFn (Set.Icc a b) := by
    intro x hx
    have hx0 : x ≠ 0 := (ha0.trans_le hx.1).ne'
    exact ((Real.continuous_sqrt.continuousAt).mul
      ((Real.continuousAt_log hx0).neg)).continuousWithinAt
  obtain ⟨δ, hδ_mem, hδ_eq⟩ :=
    intermediate_value_Ioo hab.le hcont ⟨hfa, hfb ▸ hrhs_lt⟩
  have hδ_Ioo : δ ∈ Set.Ioo 0 (Real.exp (-2)) := ⟨ha0.trans hδ_mem.1, hδ_mem.2⟩
  refine ⟨δ, ⟨hδ_Ioo, ?_⟩, fun δ' hδ' ↦ ?_⟩
  · rw [deltaFn_eq_mul_abs_log hδ_Ioo.2.le]; exact hδ_eq
  · exact deltaFn_strictMonoOn.injOn ⟨hδ'.1.1, hδ'.1.2.le⟩ ⟨hδ_Ioo.1, hδ_Ioo.2.le⟩
      (by rw [← deltaFn_eq_mul_abs_log hδ'.1.2.le, hδ'.2, ← hδ_eq])

/-- Unique concentration parameter `δ_β ∈ (0, e⁻²)` solving `δ^{1/2} |log δ| = -1 / β`
for `β < -√2` (`0` otherwise). -/
def deltaBeta (β : ℝ) : ℝ :=
  if hβ : β < -Real.sqrt 2 then Classical.choose (existsUnique_deltaBeta hβ).exists else 0

/-- Unfolding lemma for `deltaBeta`. -/
theorem deltaBeta_def (β : ℝ) :
    deltaBeta β =
      if hβ : β < -Real.sqrt 2 then Classical.choose (existsUnique_deltaBeta hβ).exists else 0 :=
  by rfl

/-- Strict positivity `0 < deltaBeta β` for `β < -√2`. -/
theorem deltaBeta_pos {β : ℝ} (hβ : β < -Real.sqrt 2) : 0 < deltaBeta β := by
  rw [deltaBeta_def]; split_ifs
  exact (Classical.choose_spec (existsUnique_deltaBeta hβ).exists).1.1

/-- Upper bound `deltaBeta β < e⁻²` for `β < -√2`. -/
theorem deltaBeta_lt_exp_neg_two {β : ℝ} (hβ : β < -Real.sqrt 2) :
    deltaBeta β < Real.exp (-2) := by
  rw [deltaBeta_def]; split_ifs
  exact (Classical.choose_spec (existsUnique_deltaBeta hβ).exists).1.2

/-- Defining equation `√(δ_β) |log δ_β| = -1 / β` for `β < -√2`. -/
theorem sqrt_deltaBeta_mul_abs_log {β : ℝ} (hβ : β < -Real.sqrt 2) :
    Real.sqrt (deltaBeta β) * |Real.log (deltaBeta β)| = -1 / β := by
  rw [deltaBeta_def]; split_ifs
  exact (Classical.choose_spec (existsUnique_deltaBeta hβ).exists).2

/-- Uniqueness characterization of `deltaBeta β` for `β < -√2`. -/
theorem eq_deltaBeta_of_mem_Ioo {β δ : ℝ} (hβ : β < -Real.sqrt 2)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (Real.exp (-2))) (heq : Real.sqrt δ * |Real.log δ| = -1 / β) :
    δ = deltaBeta β :=
  (existsUnique_deltaBeta hβ).unique ⟨hδ, heq⟩
    ⟨⟨deltaBeta_pos hβ, deltaBeta_lt_exp_neg_two hβ⟩, sqrt_deltaBeta_mul_abs_log hβ⟩

/-- `|log δ_β| = -log δ_β` for `β < -√2`. -/
theorem abs_log_deltaBeta_eq_neg_log {β : ℝ} (hβ : β < -Real.sqrt 2) :
    |Real.log (deltaBeta β)| = -Real.log (deltaBeta β) := by
  have hlog : Real.log (deltaBeta β) < -2 := by
    have := Real.log_lt_log (deltaBeta_pos hβ) (deltaBeta_lt_exp_neg_two hβ)
    rwa [Real.log_exp] at this
  exact abs_of_neg (by linarith)

/-- Lower bound `2 < |log δ_β|` for `β < -√2`. -/
theorem two_lt_abs_log_deltaBeta {β : ℝ} (hβ : β < -Real.sqrt 2) :
    2 < |Real.log (deltaBeta β)| := by
  have hlog : Real.log (deltaBeta β) < -2 := by
    have := Real.log_lt_log (deltaBeta_pos hβ) (deltaBeta_lt_exp_neg_two hβ)
    rwa [Real.log_exp] at this
  rw [abs_log_deltaBeta_eq_neg_log hβ]; linarith

/-- Exact balance identity `δ_β |β| = √(δ_β) / |log δ_β|` for `β < -√2`. -/
theorem deltaBeta_mul_abs_eq {β : ℝ} (hβ : β < -Real.sqrt 2) :
    deltaBeta β * |β| = Real.sqrt (deltaBeta β) / |Real.log (deltaBeta β)| := by
  have hβ_neg : β < 0 := hβ.trans (neg_lt_zero.mpr (Real.sqrt_pos.mpr two_pos))
  have hlog_pos : 0 < |Real.log (deltaBeta β)| := by linarith [two_lt_abs_log_deltaBeta hβ]
  have hsq : Real.sqrt (deltaBeta β) * Real.sqrt (deltaBeta β) = deltaBeta β :=
    Real.mul_self_sqrt (deltaBeta_pos hβ).le
  have h1 := sqrt_deltaBeta_mul_abs_log hβ
  have habsβ : |β| = -β := abs_of_neg hβ_neg
  rw [habsβ]
  have hinvβ : (-β)⁻¹ = Real.sqrt (deltaBeta β) * |Real.log (deltaBeta β)| := by
    simpa only [div_eq_mul_inv, neg_mul, one_mul, neg_inv] using h1.symm
  have hβ_eq : -β = (Real.sqrt (deltaBeta β) * |Real.log (deltaBeta β)|)⁻¹ := by
    rw [← hinvβ, inv_inv]
  rw [hβ_eq]
  have hsqrt_pos : 0 < Real.sqrt (deltaBeta β) := Real.sqrt_pos.mpr (deltaBeta_pos hβ)
  calc deltaBeta β * (Real.sqrt (deltaBeta β) * |Real.log (deltaBeta β)|)⁻¹
      = (Real.sqrt (deltaBeta β) * Real.sqrt (deltaBeta β)) /
          (Real.sqrt (deltaBeta β) * |Real.log (deltaBeta β)|) := by
          rw [hsq, div_eq_mul_inv]
    _ = Real.sqrt (deltaBeta β) / |Real.log (deltaBeta β)| := by
          field_simp [hsqrt_pos.ne', hlog_pos.ne']

/-- Exact scaling `√(δ_β) |β| = 1 / |log δ_β|` for `β < -√2`. -/
theorem sqrt_deltaBeta_mul_abs_eq {β : ℝ} (hβ : β < -Real.sqrt 2) :
    Real.sqrt (deltaBeta β) * |β| = 1 / |Real.log (deltaBeta β)| := by
  have hβ_neg : β < 0 := hβ.trans (neg_lt_zero.mpr (Real.sqrt_pos.mpr two_pos))
  have hlog_pos : 0 < |Real.log (deltaBeta β)| := by linarith [two_lt_abs_log_deltaBeta hβ]
  have hsqrt_pos : 0 < Real.sqrt (deltaBeta β) := Real.sqrt_pos.mpr (deltaBeta_pos hβ)
  have h1 := sqrt_deltaBeta_mul_abs_log hβ
  rw [abs_of_neg hβ_neg]
  have h2 : Real.sqrt (deltaBeta β) * |Real.log (deltaBeta β)| * (-β) = 1 := by
    calc Real.sqrt (deltaBeta β) * |Real.log (deltaBeta β)| * (-β)
        = (-1 / β) * (-β) := by rw [h1]
      _ = 1 := by field_simp [hβ_neg.ne]
  rw [← h2]
  field_simp [hlog_pos.ne']

/-- Monotonicity: `β₁ ≤ β₂ < -√2` implies `deltaBeta β₁ ≤ deltaBeta β₂`. -/
theorem deltaBeta_le_of_le {β₁ β₂ : ℝ} (h12 : β₁ ≤ β₂) (h2 : β₂ < -Real.sqrt 2) :
    deltaBeta β₁ ≤ deltaBeta β₂ := by
  have h1 : β₁ < -Real.sqrt 2 := lt_of_le_of_lt h12 h2
  have hβ₁_neg : β₁ < 0 := h1.trans (neg_lt_zero.mpr (Real.sqrt_pos.mpr two_pos))
  have hβ₂_neg : β₂ < 0 := h2.trans (neg_lt_zero.mpr (Real.sqrt_pos.mpr two_pos))
  have hfn : deltaFn (deltaBeta β₁) ≤ deltaFn (deltaBeta β₂) := by
    rw [← deltaFn_eq_mul_abs_log (deltaBeta_lt_exp_neg_two h1).le,
      ← deltaFn_eq_mul_abs_log (deltaBeta_lt_exp_neg_two h2).le,
      sqrt_deltaBeta_mul_abs_log h1, sqrt_deltaBeta_mul_abs_log h2,
      show -1 / β₁ = (-β₁)⁻¹ by ring, show -1 / β₂ = (-β₂)⁻¹ by ring]
    exact (inv_le_inv₀ (neg_pos.mpr hβ₁_neg) (neg_pos.mpr hβ₂_neg)).mpr (by linarith)
  by_contra hlt
  push Not at hlt
  have hs := deltaFn_strictMonoOn ⟨deltaBeta_pos h2, (deltaBeta_lt_exp_neg_two h2).le⟩
    ⟨deltaBeta_pos h1, (deltaBeta_lt_exp_neg_two h1).le⟩ hlt
  linarith

/-- Asymptotic decay `δ_β → 0` as `β → -∞`. -/
theorem tendsto_deltaBeta_atBot : Tendsto deltaBeta atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_atBot]
  let δ₁ : ℝ := min (ε / 2) (Real.exp (-3))
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (Real.exp_pos _)
  have hδ₁_lt : δ₁ < Real.exp (-2) :=
    (min_le_right _ _).trans_lt (Real.exp_lt_exp.mpr (by norm_num))
  have hf_pos : 0 < deltaFn δ₁ := by
    rw [← deltaFn_eq_mul_abs_log hδ₁_lt.le]
    have hlog : Real.log δ₁ < -2 := by
      have := Real.log_lt_log hδ₁_pos hδ₁_lt; rwa [Real.log_exp] at this
    exact mul_pos (Real.sqrt_pos.mpr hδ₁_pos) (by rw [abs_of_neg (by linarith)]; linarith)
  refine ⟨min (-(deltaFn δ₁)⁻¹ - 1) (-Real.sqrt 2 - 1), fun β hβ ↦ ?_⟩
  have hβ_lt : β < -Real.sqrt 2 := lt_of_le_of_lt (hβ.trans (min_le_right _ _)) (by linarith)
  have hβ_neg : β < 0 := hβ_lt.trans (neg_lt_zero.mpr (Real.sqrt_pos.mpr two_pos))
  have hβ1 : β < -(deltaFn δ₁)⁻¹ := lt_of_le_of_lt (hβ.trans (min_le_left _ _)) (by linarith)
  have hfn_lt : deltaFn (deltaBeta β) < deltaFn δ₁ := by
    rw [← deltaFn_eq_mul_abs_log (deltaBeta_lt_exp_neg_two hβ_lt).le,
      sqrt_deltaBeta_mul_abs_log hβ_lt, show -1 / β = (-β)⁻¹ by ring,
      inv_lt_comm₀ (neg_pos.mpr hβ_neg) hf_pos]
    linarith
  have hδ_lt : deltaBeta β < δ₁ := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with h | h
    · rw [h] at hfn_lt; exact lt_irrefl _ hfn_lt
    · have := deltaFn_strictMonoOn ⟨hδ₁_pos, hδ₁_lt.le⟩
        ⟨deltaBeta_pos hβ_lt, (deltaBeta_lt_exp_neg_two hβ_lt).le⟩ h
      linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos (deltaBeta_pos hβ_lt)]
  exact hδ_lt.trans_le ((min_le_left _ _).trans (by linarith))

/-- Divergence `|log δ_β| → +∞` as `β → -∞`. -/
theorem tendsto_abs_log_deltaBeta_atBot :
    Tendsto (fun β ↦ |Real.log (deltaBeta β)|) atBot atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  have hM : 0 < Real.exp (-max M 3) := Real.exp_pos _
  obtain ⟨B, hB⟩ := Filter.eventually_atBot.mp
    ((Metric.tendsto_nhds.mp tendsto_deltaBeta_atBot) (Real.exp (-max M 3)) hM)
  rw [Filter.eventually_atBot]
  refine ⟨min B (-Real.sqrt 2 - 1), fun β hβ ↦ ?_⟩
  have hβ_lt : β < -Real.sqrt 2 := lt_of_le_of_lt (hβ.trans (min_le_right _ _)) (by linarith)
  have hδ_lt : deltaBeta β < Real.exp (-max M 3) := by
    have := hB β (hβ.trans (min_le_left _ _))
    rwa [Real.dist_eq, sub_zero, abs_of_pos (deltaBeta_pos hβ_lt)] at this
  have hlog : Real.log (deltaBeta β) < -max M 3 := by
    have := Real.log_lt_log (deltaBeta_pos hβ_lt) hδ_lt
    rwa [Real.log_exp] at this
  rw [abs_log_deltaBeta_eq_neg_log hβ_lt]
  linarith [le_max_left M 3]

/-! ### 2. Planar Rotations, Reflections, Polygon Centers, and Multi-Bubble Profiles -/

/-- Rotation matrix `\mathscr{R}_θ` in the `(x₁, x₂)`-plane on `ℝ³`. -/
def rotMatrix (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos θ
    | 0, 1 => -Real.sin θ
    | 1, 0 => Real.sin θ
    | 1, 1 => Real.cos θ
    | 2, 2 => 1
    | _, _ => 0

/-- Unfolding lemma for `rotMatrix`. -/
theorem rotMatrix_def (θ : ℝ) :
    rotMatrix θ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Real.cos θ
      | 0, 1 => -Real.sin θ
      | 1, 0 => Real.sin θ
      | 1, 1 => Real.cos θ
      | 2, 2 => 1
      | _, _ => 0 := by rfl

private def rotFun (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ match i with
    | 0 => Real.cos θ * x 0 - Real.sin θ * x 1
    | 1 => Real.sin θ * x 0 + Real.cos θ * x 1
    | 2 => x 2

private lemma rotFun_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    rotFun θ x i = match i with
      | 0 => Real.cos θ * x 0 - Real.sin θ * x 1
      | 1 => Real.sin θ * x 0 + Real.cos θ * x 1
      | 2 => x 2 := rfl

private lemma rotFun_add_angle (θ₁ θ₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rotFun θ₁ (rotFun θ₂ x) = rotFun (θ₁ + θ₂) x := by
  ext i
  fin_cases i <;> simp only [rotFun_apply, Real.cos_add, Real.sin_add] <;> ring

private lemma norm_rotFun (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ‖rotFun θ x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, rotFun_apply]
  calc (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
        (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 + x 2 ^ 2
      = (x 0 ^ 2 + x 1 ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + x 2 ^ 2 := by ring
    _ = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Planar rotation `\mathscr{R}_θ` as a linear isometric equivalence of `ℝ³`. -/
def rot (θ : ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := rotFun θ
  invFun := rotFun (-θ)
  left_inv x := by
    rw [rotFun_add_angle, neg_add_cancel]
    ext i; fin_cases i <;> simp [rotFun_apply]
  right_inv x := by
    rw [rotFun_add_angle, add_neg_cancel]
    ext i; fin_cases i <;> simp [rotFun_apply]
  map_add' x y := by
    ext i; fin_cases i
    · simp [rotFun_apply]; ring
    · simp [rotFun_apply]; ring
    · simp [rotFun_apply]
  map_smul' c x := by
    ext i; fin_cases i
    · simp [rotFun_apply]; ring
    · simp [rotFun_apply]; ring
    · simp [rotFun_apply]
  norm_map' := norm_rotFun θ

/-- Zero-th coordinate of `rot θ x`. -/
@[simp] theorem rot_apply_zero (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rot θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := by rfl

/-- First coordinate of `rot θ x`. -/
@[simp] theorem rot_apply_one (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rot θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := by rfl

/-- Second coordinate of `rot θ x`. -/
@[simp] theorem rot_apply_two (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rot θ x 2 = x 2 := by rfl

/-- `rot 0` is the identity isometry on `ℝ³`. -/
@[simp] theorem rot_zero : rot 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext x i; fin_cases i <;> simp

/-- Angle addition law `rot θ₁ (rot θ₂ x) = rot (θ₁ + θ₂) x`. -/
theorem rot_add (θ₁ θ₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rot θ₁ (rot θ₂ x) = rot (θ₁ + θ₂) x :=
  rotFun_add_angle θ₁ θ₂ x

/-- Inverse of `rot θ` is `rot (-θ)`. -/
@[simp] theorem rot_symm (θ : ℝ) : (rot θ).symm = rot (-θ) := by
  ext x i; fin_cases i <;> rfl

/-- Rotation by `2π m` (`m : ℤ`) is the identity. -/
theorem rot_two_pi_mul_int (m : ℤ) :
    rot (2 * Real.pi * m) = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext x i
  have hc : Real.cos (2 * Real.pi * m) = 1 := by
    simpa only [zero_add, mul_comm (2 * Real.pi) (m : ℝ), Real.cos_zero] using
      Real.cos_add_int_mul_two_pi 0 m
  have hs : Real.sin (2 * Real.pi * m) = 0 := by
    simpa only [zero_add, mul_comm (2 * Real.pi) (m : ℝ), Real.sin_zero] using
      Real.sin_add_int_mul_two_pi 0 m
  fin_cases i <;> simp [hc, hs]

/-- Matrix multiplication representation of `rot θ`. -/
theorem rot_eq_mulVec (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    rot θ x i = ∑ j : Fin 3, rotMatrix θ i j * x j := by
  rw [Fin.sum_univ_three, rotMatrix_def]
  fin_cases i
  · simp; ring
  · simp
  · simp

private def reflX2Fun (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ match i with
    | 0 => x 0
    | 1 => -x 1
    | 2 => x 2

private lemma norm_reflX2Fun (x : EuclideanSpace ℝ (Fin 3)) : ‖reflX2Fun x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [reflX2Fun]

/-- Reflection `(x₁, x₂, x₃) ↦ (x₁, -x₂, x₃)` across the `x₂ = 0` plane. -/
def reflX2 : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := reflX2Fun
  invFun := reflX2Fun
  left_inv x := by ext i; fin_cases i <;> simp [reflX2Fun]
  right_inv x := by ext i; fin_cases i <;> simp [reflX2Fun]
  map_add' x y := by ext i; (fin_cases i <;> simp [reflX2Fun]); ring
  map_smul' c x := by ext i; fin_cases i <;> simp [reflX2Fun]
  norm_map' := norm_reflX2Fun

/-- Zero-th coordinate of `reflX2 x`. -/
@[simp] theorem reflX2_apply_zero (x : EuclideanSpace ℝ (Fin 3)) : reflX2 x 0 = x 0 := by rfl
/-- First coordinate of `reflX2 x`. -/
@[simp] theorem reflX2_apply_one (x : EuclideanSpace ℝ (Fin 3)) : reflX2 x 1 = -x 1 := by rfl
/-- Second coordinate of `reflX2 x`. -/
@[simp] theorem reflX2_apply_two (x : EuclideanSpace ℝ (Fin 3)) : reflX2 x 2 = x 2 := by rfl
/-- `reflX2` is its own inverse. -/
@[simp] theorem reflX2_symm : reflX2.symm = reflX2 := by rfl

/-- Conjugation of `rot θ` by `reflX2`. -/
theorem reflX2_rot (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    reflX2 (rot θ x) = rot (-θ) (reflX2 x) := by
  ext i; fin_cases i
  · simp
  · simp; ring
  · simp

private def reflX3Fun (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ match i with
    | 0 => x 0
    | 1 => x 1
    | 2 => -x 2

private lemma norm_reflX3Fun (x : EuclideanSpace ℝ (Fin 3)) : ‖reflX3Fun x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [reflX3Fun]

/-- Reflection `(x₁, x₂, x₃) ↦ (x₁, x₂, -x₃)` across the `x₃ = 0` plane. -/
def reflX3 : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := reflX3Fun
  invFun := reflX3Fun
  left_inv x := by ext i; fin_cases i <;> simp [reflX3Fun]
  right_inv x := by ext i; fin_cases i <;> simp [reflX3Fun]
  map_add' x y := by ext i; (fin_cases i <;> simp [reflX3Fun]); ring
  map_smul' c x := by ext i; fin_cases i <;> simp [reflX3Fun]
  norm_map' := norm_reflX3Fun

/-- Zero-th coordinate of `reflX3 x`. -/
@[simp] theorem reflX3_apply_zero (x : EuclideanSpace ℝ (Fin 3)) : reflX3 x 0 = x 0 := by rfl
/-- First coordinate of `reflX3 x`. -/
@[simp] theorem reflX3_apply_one (x : EuclideanSpace ℝ (Fin 3)) : reflX3 x 1 = x 1 := by rfl
/-- Second coordinate of `reflX3 x`. -/
@[simp] theorem reflX3_apply_two (x : EuclideanSpace ℝ (Fin 3)) : reflX3 x 2 = -x 2 := by rfl
/-- `reflX3` is its own inverse. -/
@[simp] theorem reflX3_symm : reflX3.symm = reflX3 := by rfl

/-- Commutation of `reflX3` with `rot θ`. -/
theorem reflX3_rot (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    reflX3 (rot θ x) = rot θ (reflX3 x) := by
  ext i; fin_cases i <;> simp

/-- Rotation `\mathscr{R}_{r,k} = \mathscr{R}_{((r : ℕ)/q)(2π/k)}` for `r : Fin q`. -/
def rotPoly (q k : ℕ) (r : Fin q) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  rot (((r : ℕ) : ℝ) / (q : ℝ) * (2 * Real.pi / (k : ℝ)))

/-- Unfolding lemma for `rotPoly`. -/
theorem rotPoly_def (q k : ℕ) (r : Fin q) :
    rotPoly q k r = rot (((r : ℕ) : ℝ) / (q : ℝ) * (2 * Real.pi / (k : ℝ))) := by rfl

/-- `rotPoly q k 0` is the identity. -/
@[simp] theorem rotPoly_zero (q k : ℕ) [NeZero q] :
    rotPoly q k 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
  rw [rotPoly_def]; simp

/-- Polygon centers `ξ_{t,j} = √(1 - t² δ_β²) (cos(2πj/k), sin(2πj/k), 0)` for `j : Fin k`. -/
def xi (k : ℕ) (t β : ℝ) (j : Fin k) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ match i with
    | 0 => Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) * Real.cos (2 * Real.pi * (j : ℕ) / k)
    | 1 => Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) * Real.sin (2 * Real.pi * (j : ℕ) / k)
    | 2 => 0

/-- Unfolding lemma for `xi`. -/
theorem xi_def (k : ℕ) (t β : ℝ) (j : Fin k) :
    xi k t β j = (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ match i with
      | 0 => Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) * Real.cos (2 * Real.pi * (j : ℕ) / k)
      | 1 => Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) * Real.sin (2 * Real.pi * (j : ℕ) / k)
      | 2 => 0 := by rfl

/-- Zero-th coordinate of `xi k t β j`. -/
@[simp] theorem xi_apply_zero (k : ℕ) (t β : ℝ) (j : Fin k) :
    xi k t β j 0 =
      Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) * Real.cos (2 * Real.pi * (j : ℕ) / k) := by rfl

/-- First coordinate of `xi k t β j`. -/
@[simp] theorem xi_apply_one (k : ℕ) (t β : ℝ) (j : Fin k) :
    xi k t β j 1 =
      Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) * Real.sin (2 * Real.pi * (j : ℕ) / k) := by rfl

/-- Second coordinate of `xi k t β j`. -/
@[simp] theorem xi_apply_two (k : ℕ) (t β : ℝ) (j : Fin k) :
    xi k t β j 2 = 0 := by rfl

/-- Squared norm `‖ξ_{t,j}‖² = 1 - t² δ_β²` whenever `t² δ_β² ≤ 1`. -/
theorem norm_sq_xi {k : ℕ} {t β : ℝ} (htδ : t ^ 2 * deltaBeta β ^ 2 ≤ 1) (j : Fin k) :
    ‖xi k t β j‖ ^ 2 = 1 - t ^ 2 * deltaBeta β ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [xi_apply_zero, xi_apply_one, xi_apply_two, Real.norm_eq_abs, sq_abs, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  have h1 : (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) *
        Real.cos (2 * Real.pi * (j : ℕ) / k)) ^ 2 +
      (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) *
        Real.sin (2 * Real.pi * (j : ℕ) / k)) ^ 2 =
      Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) ^ 2 *
        (Real.cos (2 * Real.pi * (j : ℕ) / k) ^ 2 +
          Real.sin (2 * Real.pi * (j : ℕ) / k) ^ 2) := by ring
  rw [h1, Real.cos_sq_add_sin_sq, mul_one, Real.sq_sqrt (by linarith)]

/-- Polygon vertex bubble `U_{t,j} = bubble (t * δ_β) (ξ_{t,j})`. -/
def Utj (k : ℕ) (t β : ℝ) (j : Fin k) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  bubble (t * deltaBeta β) (xi k t β j)

/-- Unfolding lemma for `Utj`. -/
theorem Utj_def (k : ℕ) (t β : ℝ) (j : Fin k) (x : EuclideanSpace ℝ (Fin 3)) :
    Utj k t β j x = bubble (t * deltaBeta β) (xi k t β j) x := by rfl

/-- Polygon vertex bubble `U_{t,j}` in `\dot{H}^1(ℝ³)`. -/
def UtjD1p0 (k : ℕ) (t β : ℝ) (j : Fin k) : DotH1 :=
  bubbleD1p0 (t * deltaBeta β) (xi k t β j)

/-- Unfolding lemma for `UtjD1p0`. -/
theorem UtjD1p0_def (k : ℕ) (t β : ℝ) (j : Fin k) :
    UtjD1p0 k t β j = bubbleD1p0 (t * deltaBeta β) (xi k t β j) := by rfl

/-- Multi-bubble sum `V = ∑_{j=1}^k U_{t,j}`. -/
def V (k : ℕ) (t β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j : Fin k, Utj k t β j x

/-- Unfolding lemma for `V`. -/
theorem V_def (k : ℕ) (t β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    V k t β x = ∑ j : Fin k, Utj k t β j x := by rfl

/-- Multi-bubble sum `V` in `\dot{H}^1(ℝ³)`. -/
def VD1p0 (k : ℕ) (t β : ℝ) : DotH1 :=
  ∑ j : Fin k, UtjD1p0 k t β j

/-- Unfolding lemma for `VD1p0`. -/
theorem VD1p0_def (k : ℕ) (t β : ℝ) :
    VD1p0 k t β = ∑ j : Fin k, UtjD1p0 k t β j := by rfl

/-- `embVal (VD1p0 k t β) =ᵐ V k t β` for `t > 0`, `β < -√2`. -/
theorem embVal_VD1p0_ae {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) :
    embVal (VD1p0 k t β) =ᵐ[volume] V k t β := by
  have htd : 0 < t * deltaBeta β := mul_pos ht (deltaBeta_pos hβ)
  have hsum := embVal_sum_ae (Finset.univ : Finset (Fin k)) (UtjD1p0 k t β)
  have hall : ∀ᵐ x ∂volume, ∀ j : Fin k, embVal (UtjD1p0 k t β j) x = Utj k t β j x :=
    ae_all_iff.mpr fun j ↦ embVal_bubbleD1p0_ae htd (xi k t β j)
  filter_upwards [hsum, hall] with x hx1 hx2
  rw [VD1p0_def, hx1, V_def]
  exact Finset.sum_congr rfl fun j _ ↦ hx2 j

/-- `V k t β` belongs to `L⁶(ℝ³)` for `t > 0`, `β < -√2`. -/
theorem memLp_V {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) :
    MemLp (V k t β) 6 volume :=
  (memLp_embVal (VD1p0 k t β)).ae_eq (embVal_VD1p0_ae ht hβ)

/-- Strict positivity `0 < V k t β x` for `1 ≤ k`, `t > 0`, `β < -√2`. -/
theorem V_pos {k : ℕ} (hk : 1 ≤ k) {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (x : EuclideanSpace ℝ (Fin 3)) : 0 < V k t β x := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [V_def]
  exact Finset.sum_pos (fun j _ ↦ bubble_pos (mul_pos ht (deltaBeta_pos hβ)) _ x)
    Finset.univ_nonempty

/-- Nonnegativity `0 ≤ V k t β x` for `0 ≤ t`, `β < -√2`. -/
theorem V_nonneg {k : ℕ} {t β : ℝ} (ht : 0 ≤ t) (hβ : β < -Real.sqrt 2)
    (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ V k t β x := by
  rw [V_def]
  exact Finset.sum_nonneg fun j _ ↦ bubble_nonneg (mul_nonneg ht (deltaBeta_pos hβ).le) _ x

/-- Polygon vertex kernel mode `Z^{(0)}_{t δ_β, ξ_{t,j}}`. -/
def Z0tj (k : ℕ) (t β : ℝ) (j : Fin k) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  Z0Bubble (t * deltaBeta β) (xi k t β j)

/-- Unfolding lemma for `Z0tj`. -/
theorem Z0tj_def (k : ℕ) (t β : ℝ) (j : Fin k) (x : EuclideanSpace ℝ (Fin 3)) :
    Z0tj k t β j x = Z0Bubble (t * deltaBeta β) (xi k t β j) x := by rfl

/-- Polygon vertex kernel mode `Z^{(0)}_{t δ_β, ξ_{t,j}}` in `\dot{H}^1(ℝ³)`. -/
def Z0tjD1p0 (k : ℕ) (t β : ℝ) (j : Fin k) : DotH1 :=
  Z0BubbleD1p0 (t * deltaBeta β) (xi k t β j)

/-- Unfolding lemma for `Z0tjD1p0`. -/
theorem Z0tjD1p0_def (k : ℕ) (t β : ℝ) (j : Fin k) :
    Z0tjD1p0 k t β j = Z0BubbleD1p0 (t * deltaBeta β) (xi k t β j) := by rfl

/-- Total kernel mode `Z_{k,t} = ∑_{j=1}^k Z^{(0)}_{t δ_β, ξ_{t,j}}`. -/
def Zkt (k : ℕ) (t β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j : Fin k, Z0tj k t β j x

/-- Unfolding lemma for `Zkt`. -/
theorem Zkt_def (k : ℕ) (t β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Zkt k t β x = ∑ j : Fin k, Z0tj k t β j x := by rfl

/-- Total kernel mode `Z_{k,t}` in `\dot{H}^1(ℝ³)`. -/
def ZktD1p0 (k : ℕ) (t β : ℝ) : DotH1 :=
  ∑ j : Fin k, Z0tjD1p0 k t β j

/-- Unfolding lemma for `ZktD1p0`. -/
theorem ZktD1p0_def (k : ℕ) (t β : ℝ) :
    ZktD1p0 k t β = ∑ j : Fin k, Z0tjD1p0 k t β j := by rfl

/-- `embVal (ZktD1p0 k t β) =ᵐ Zkt k t β` for `t > 0`, `β < -√2`. -/
theorem embVal_ZktD1p0_ae {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) :
    embVal (ZktD1p0 k t β) =ᵐ[volume] Zkt k t β := by
  have htd : 0 < t * deltaBeta β := mul_pos ht (deltaBeta_pos hβ)
  have hsum := embVal_sum_ae (Finset.univ : Finset (Fin k)) (Z0tjD1p0 k t β)
  have hall : ∀ᵐ x ∂volume, ∀ j : Fin k, embVal (Z0tjD1p0 k t β j) x = Z0tj k t β j x :=
    ae_all_iff.mpr fun j ↦ embVal_Z0BubbleD1p0_ae htd (xi k t β j)
  filter_upwards [hsum, hall] with x hx1 hx2
  rw [ZktD1p0_def, hx1, Zkt_def]
  exact Finset.sum_congr rfl fun j _ ↦ hx2 j

/-- `Zkt k t β` belongs to `L⁶(ℝ³)` for `t > 0`, `β < -√2`. -/
theorem memLp_Zkt {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) :
    MemLp (Zkt k t β) 6 volume :=
  (memLp_embVal (ZktD1p0 k t β)).ae_eq (embVal_ZktD1p0_ae ht hβ)

/-- Pointwise bound `|Z_{k,t}(x)| ≤ V(x)` for `0 ≤ t`, `β < -√2`. -/
theorem abs_Zkt_le_V {k : ℕ} {t β : ℝ} (ht : 0 ≤ t) (hβ : β < -Real.sqrt 2)
    (x : EuclideanSpace ℝ (Fin 3)) : |Zkt k t β x| ≤ V k t β x := by
  rw [Zkt_def, V_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  exact abs_Z0Bubble_le_bubble (mul_nonneg ht (deltaBeta_pos hβ).le) _ x

end Papers.arxiv_2411_07951
