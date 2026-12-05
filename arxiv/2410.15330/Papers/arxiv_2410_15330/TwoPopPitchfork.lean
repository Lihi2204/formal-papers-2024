module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Z. Kiss, Christian Bick, Péter L.
   Simon, "Decoding how higher-order network interactions shape complex contagion dynamics",
   arXiv:2410.15330 (v1), https://arxiv.org/abs/2410.15330, DOI:
   https://doi.org/10.1007/s00285-025-02247-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Bifurcation.ScalarNormalForm
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2410_15330.TwoPopSymmetric

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Symmetry-Breaking Pitchfork Bifurcations in Two Coupled Populations

Formalization in Lean under standard Lean axioms of Sections 4.1.2–4.1.3 ("Two symmetrically
coupled populations: Symmetry breaking and asymmetric steady states") of Kiss, Bick, and Simon
(`arXiv:2410.15330v1`), covering:
1. Theorem `theo_two_pop_bif`: the pitchfork polynomial $f(y)$ along the symmetric branch, the
   explicit critical curve $S(d)$, its parametric equivalence and monotonicity, the lower bound
   $\gamma / \beta < S(d)$, the complete three-regime classification in $(d_1 / d_2, h_1)$, and
   construction of smooth 2D branches of asymmetric equilibria via Hadamard divided-slope
   desingularization at every simple transverse pitchfork root.
2. Proposition `prop_asymmetric_subcritical_unstable`: positive Jacobian trace
   $\lambda^\parallel + \lambda^\perp = 2 \tau d_2 (1 - y) > 0$ at every transverse bifurcation
   point ($0 \le y < 1$, $\tau > 0$, $d_2 > 0$) and full 2D instability of all equilibria—both
   symmetric and asymmetric—in an open neighborhood of the bifurcation point.

## Main declarations

- `pitchforkPoly`, `symmTransEigenval_along_branch`, `twoPopPitchforkCurve`,
  `twoPopPitchforkCurve_parametric_eq`, `twoPopPitchforkCurve_parametric_strictMono`,
  `gamma_div_beta_lt_twoPopPitchforkCurve`, `pitchforkPoly_pos_of_lt_curve`,
  `pitchforkPoly_two_roots_of_curve_lt`, `exists_asymmetric_pitchfork_branch`, `theo_two_pop_bif`.
- `prop_asymmetric_subcritical_unstable`.

## Source correspondence

Formalizes `main_final_arxiv.tex` lines 991–1136 (`arXiv:2410.15330v1`):
- Section 4.1.2, Theorem `theo:two_pop_bif`: `pitchforkPoly`, `twoPopPitchforkCurve`,
  `exists_asymmetric_pitchfork_branch`, `theo_two_pop_bif`.
- Section 4.1.3, Proposition 4.3: `prop_asymmetric_subcritical_unstable`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Set Topology
open scoped ContDiff

namespace Papers.arxiv_2410_15330

/-! ### 1. Pitchfork Polynomial, Critical Curve S(d), and Classification -/

section PitchforkCurveAndClassification

/-- Pitchfork bifurcation polynomial
`f(y) = 2 * γ * d₂ + (d₁ - d₂) * γ * y - (d₁ + 3 * d₂) * β * h₁ * y * (1 - y) ^ 2`
obtained by eliminating `τ` between `symmBranchTau` and `symmTransEigenval = 0`. -/
@[expose] def pitchforkPoly (d₁ d₂ h₁ γ β y : ℝ) : ℝ :=
  2 * γ * d₂ + (d₁ - d₂) * γ * y - (d₁ + 3 * d₂) * β * h₁ * y * (1 - y) ^ 2

/-- Definitional unfolding of `pitchforkPoly`. -/
theorem pitchforkPoly_def (d₁ d₂ h₁ γ β y : ℝ) : pitchforkPoly d₁ d₂ h₁ γ β y =
    2 * γ * d₂ + (d₁ - d₂) * γ * y - (d₁ + 3 * d₂) * β * h₁ * y * (1 - y) ^ 2 := rfl

/-- Evaluation of `pitchforkPoly`. -/
@[simp, grind =]
theorem pitchforkPoly_apply (d₁ d₂ h₁ γ β y : ℝ) : pitchforkPoly d₁ d₂ h₁ γ β y =
    2 * γ * d₂ + (d₁ - d₂) * γ * y - (d₁ + 3 * d₂) * β * h₁ * y * (1 - y) ^ 2 := rfl

private lemma pitchforkPoly_eq_fn (d₁ d₂ h₁ γ β : ℝ) : pitchforkPoly d₁ d₂ h₁ γ β = fun y ↦
    2 * γ * d₂ + (d₁ - d₂) * γ * y - (d₁ + 3 * d₂) * β * h₁ * y * (1 - y) ^ 2 := rfl

/-- Elimination identity along the nontrivial symmetric branch:
`(d₁ + d₂) * (1 - y) * symmTransEigenval d₁ d₂ h₁ γ β (symmBranchTau d₁ d₂ h₁ γ β y) y =
  -pitchforkPoly d₁ d₂ h₁ γ β y` for `d₁ + d₂ ≠ 0` and `y ≠ 1`. -/
theorem symmTransEigenval_along_branch (d₁ d₂ h₁ γ β y : ℝ)
    (hd : d₁ + d₂ ≠ 0) (hy : y ≠ 1) :
    (d₁ + d₂) * (1 - y) *
        symmTransEigenval d₁ d₂ h₁ γ β (symmBranchTau d₁ d₂ h₁ γ β y) y =
      -pitchforkPoly d₁ d₂ h₁ γ β y := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  simp only [symmTransEigenval_apply, symmBranchTau_apply, pitchforkPoly_apply]
  field_simp; ring

/-- Exact derivative `HasDerivAt` of `pitchforkPoly d₁ d₂ h₁ γ β` at `y`. -/
theorem hasDerivAt_pitchforkPoly (d₁ d₂ h₁ γ β y : ℝ) :
    HasDerivAt (pitchforkPoly d₁ d₂ h₁ γ β)
      ((d₁ - d₂) * γ - (d₁ + 3 * d₂) * β * h₁ * (1 - 3 * y) * (1 - y)) y := by
  have h1 := (hasDerivAt_const y (2 * γ * d₂)).fun_add
    ((hasDerivAt_id y).const_mul ((d₁ - d₂) * γ))
  have hsq := ((hasDerivAt_id y).const_sub 1).pow 2
  have hprod := (hasDerivAt_id y).fun_mul hsq
  refine ((h1.fun_sub (hprod.const_mul ((d₁ + 3 * d₂) * β * h₁))).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ ?_)).congr_deriv ?_
  · simp only [pitchforkPoly_apply, Pi.pow_apply, id_eq]; ring
  · simp only [id_eq, Nat.cast_ofNat]; norm_num; ring

/-- First derivative of `pitchforkPoly d₁ d₂ h₁ γ β` at `y`. -/
theorem deriv_pitchforkPoly (d₁ d₂ h₁ γ β y : ℝ) :
    deriv (pitchforkPoly d₁ d₂ h₁ γ β) y =
      (d₁ - d₂) * γ - (d₁ + 3 * d₂) * β * h₁ * (1 - 3 * y) * (1 - y) :=
  (hasDerivAt_pitchforkPoly d₁ d₂ h₁ γ β y).deriv

/-- Endpoint value of `pitchforkPoly` at `y = 0`. -/
theorem pitchforkPoly_zero_left (d₁ d₂ h₁ γ β : ℝ) :
    pitchforkPoly d₁ d₂ h₁ γ β 0 = 2 * γ * d₂ := by simp

/-- Endpoint value of `pitchforkPoly` at `y = 1`. -/
theorem pitchforkPoly_one (d₁ d₂ h₁ γ β : ℝ) :
    pitchforkPoly d₁ d₂ h₁ γ β 1 = γ * (d₁ + d₂) := by simp only [pitchforkPoly_apply]; ring

/-- Midpoint value `pitchforkPoly d₁ d₂ h₁ γ β (1 / 2) = (d₁ + 3 * d₂) / 8 * (4 * γ - β * h₁)`. -/
theorem pitchforkPoly_half (d₁ d₂ h₁ γ β : ℝ) :
    pitchforkPoly d₁ d₂ h₁ γ β (1 / 2) = (d₁ + 3 * d₂) / 8 * (4 * γ - β * h₁) := by
  simp only [pitchforkPoly_apply]; ring

/-- At any root `y ≠ 1` of `pitchforkPoly d₁ d₂ h₁ γ β y = 0`, the symmetric branch parameter
simplifies to `symmBranchTau d₁ d₂ h₁ γ β y = γ * (1 - 2 * y) / ((d₁ + 3 * d₂) * (1 - y) ^ 2)`. -/
theorem symmBranchTau_of_pitchforkPoly_eq_zero (d₁ d₂ h₁ γ β y : ℝ)
    (hd : d₁ + d₂ ≠ 0) (hd3 : d₁ + 3 * d₂ ≠ 0) (hy : y ≠ 1)
    (hroot : pitchforkPoly d₁ d₂ h₁ γ β y = 0) :
    symmBranchTau d₁ d₂ h₁ γ β y = γ * (1 - 2 * y) / ((d₁ + 3 * d₂) * (1 - y) ^ 2) := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hpoly : (d₁ + 3 * d₂) * β * h₁ * y * (1 - y) ^ 2 = 2 * γ * d₂ + (d₁ - d₂) * γ * y := by
    simp only [pitchforkPoly_apply] at hroot; linarith
  have htau : symmBranchTau d₁ d₂ h₁ γ β y =
      (γ - β * h₁ * y * (1 - y)) / ((d₁ + d₂) * (1 - y)) := by
    rw [symmBranchTau_apply]; field_simp
  rw [htau, div_eq_div_iff (mul_ne_zero hd h1y) (mul_ne_zero hd3 (pow_ne_zero 2 h1y))]
  calc (γ - β * h₁ * y * (1 - y)) * ((d₁ + 3 * d₂) * (1 - y) ^ 2)
      = γ * (d₁ + 3 * d₂) * (1 - y) ^ 2 -
          ((d₁ + 3 * d₂) * β * h₁ * y * (1 - y) ^ 2) * (1 - y) := by ring
    _ = γ * (d₁ + 3 * d₂) * (1 - y) ^ 2 - (2 * γ * d₂ + (d₁ - d₂) * γ * y) * (1 - y) := by
        rw [hpoly]
    _ = γ * (1 - 2 * y) * ((d₁ + d₂) * (1 - y)) := by ring

/-- Critical symmetry-breaking curve `S(d)` separating zero-pitchfork and two-pitchfork
regimes in the `(d, h₁)` plane (`d = d₁ / d₂`). -/
@[expose] noncomputable def twoPopPitchforkCurve (β γ d : ℝ) : ℝ :=
  let u := (3 + Real.sqrt (5 + 4 * d)) / 2
  (γ / β) * u ^ 3 / ((d + 3) * (u - 1))

/-- Definitional unfolding of `twoPopPitchforkCurve`. -/
theorem twoPopPitchforkCurve_def (β γ d : ℝ) : twoPopPitchforkCurve β γ d =
    let u := (3 + Real.sqrt (5 + 4 * d)) / 2; (γ / β) * u ^ 3 / ((d + 3) * (u - 1)) := rfl

/-- Evaluation of `twoPopPitchforkCurve`. -/
@[simp, grind =]
theorem twoPopPitchforkCurve_apply (β γ d : ℝ) : twoPopPitchforkCurve β γ d =
    let u := (3 + Real.sqrt (5 + 4 * d)) / 2; (γ / β) * u ^ 3 / ((d + 3) * (u - 1)) := rfl

private lemma two_lt_sqrt_five : (2 : ℝ) < Real.sqrt 5 :=
  (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

private lemma pitchforkTargetY_mem {d : ℝ} (hd : 0 < d) :
    let y_t := 2 / (3 + Real.sqrt (5 + 4 * d))
    y_t ∈ Ioo (0 : ℝ) ((3 - Real.sqrt 5) / 2) ∧ y_t < 1 / 2 := by
  intro y_t
  have hs5 : Real.sqrt 5 < Real.sqrt (5 + 4 * d) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hs2 : (2 : ℝ) < Real.sqrt (5 + 4 * d) := lt_trans two_lt_sqrt_five hs5
  have hrat : (3 - Real.sqrt 5) / 2 = 2 / (3 + Real.sqrt 5) := by
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); field_simp; linarith
  refine ⟨⟨div_pos zero_lt_two (by linarith),
      hrat ▸ div_lt_div_of_pos_left zero_lt_two (by positivity) (by linarith)⟩, ?_⟩
  rw [show (1 / 2 : ℝ) = 2 / 4 by norm_num]
  exact div_lt_div_of_pos_left zero_lt_two (by norm_num) (by linarith)

/-- Parametric equivalence for `twoPopPitchforkCurve β γ d` (`0 < d`, `β ≠ 0`): at
`y_t = 2 / (3 + sqrt(5 + 4 * d))`, `d = (1 - 3 * y_t + y_t ^ 2) / y_t ^ 2` and
`β * twoPopPitchforkCurve β γ d = γ / ((1 - 3 * y_t + 4 * y_t ^ 2) * (1 - y_t))`. -/
theorem twoPopPitchforkCurve_parametric_eq (β γ d : ℝ) (hβ : β ≠ 0) (hd : 0 < d) :
    let y_t := 2 / (3 + Real.sqrt (5 + 4 * d))
    y_t ∈ Ioo (0 : ℝ) ((3 - Real.sqrt 5) / 2) ∧ d = (1 - 3 * y_t + y_t ^ 2) / y_t ^ 2 ∧
    β * twoPopPitchforkCurve β γ d = γ / ((1 - 3 * y_t + 4 * y_t ^ 2) * (1 - y_t)) := by
  intro y_t
  obtain ⟨hmem, _⟩ := pitchforkTargetY_mem hd
  set s : ℝ := Real.sqrt (5 + 4 * d)
  have hs_sq : s ^ 2 - 5 = 4 * d := by rw [Real.sq_sqrt (by linarith)]; ring
  have hy_ne : y_t ≠ 0 := hmem.1.ne'
  have h3s_y : (3 + s) * y_t = 2 := by
    change (3 + s) * (2 / (3 + s)) = 2
    exact mul_div_cancel₀ 2 (by linarith [Real.sqrt_nonneg (5 + 4 * d)])
  have hd_eq : d = (1 - 3 * y_t + y_t ^ 2) / y_t ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hy_ne)]
    calc d * y_t ^ 2 = (s ^ 2 - 5) / 4 * y_t ^ 2 := by rw [hs_sq]; ring
      _ = ((3 + s) * y_t) ^ 2 / 4 - 3 * ((3 + s) * y_t) * y_t / 2 + y_t ^ 2 := by ring
      _ = 1 - 3 * y_t + y_t ^ 2 := by rw [h3s_y]; ring
  have hd3_eq : d + 3 = (1 - 3 * y_t + 4 * y_t ^ 2) / y_t ^ 2 := by rw [hd_eq]; field_simp; ring
  set u : ℝ := (3 + s) / 2
  have hu_y : u = y_t⁻¹ := by change (3 + s) / 2 = (2 / (3 + s))⁻¹; rw [inv_div]
  have hu_gt : 1 < u := by
    have hs2 : (2 : ℝ) < s :=
      lt_trans two_lt_sqrt_five (Real.sqrt_lt_sqrt (by norm_num) (by linarith))
    change 1 < (3 + s) / 2; linarith
  have hden_rel : (1 - 3 * y_t + 4 * y_t ^ 2) * (1 - y_t) = (d + 3) * (u - 1) / u ^ 3 := by
    rw [hd3_eq, hu_y]; field_simp
  refine ⟨hmem, hd_eq, ?_⟩
  rw [twoPopPitchforkCurve_apply]
  change β * ((γ / β) * u ^ 3 / ((d + 3) * (u - 1))) =
    γ / ((1 - 3 * y_t + 4 * y_t ^ 2) * (1 - y_t))
  rw [hden_rel]
  have hden1 : (d + 3) * (u - 1) ≠ 0 := mul_ne_zero (by linarith) (sub_ne_zero.mpr hu_gt.ne')
  field_simp [hβ, hden1]

private lemma strictAntiOn_dParam :
    StrictAntiOn (fun y : ℝ ↦ (1 - 3 * y + y ^ 2) / y ^ 2)
      (Ioo (0 : ℝ) ((3 - Real.sqrt 5) / 2)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hy₁_lt : y₁ < 2 / 3 := by linarith [hy₁.2, two_lt_sqrt_five]
  have hy₂_lt : y₂ < 2 / 3 := by linarith [hy₂.2, two_lt_sqrt_five]
  rw [div_lt_div_iff₀ (sq_pos_of_pos hy₂.1) (sq_pos_of_pos hy₁.1)]
  have hdiff : (1 - 3 * y₁ + y₁ ^ 2) * y₂ ^ 2 - (1 - 3 * y₂ + y₂ ^ 2) * y₁ ^ 2 =
      (y₂ - y₁) * (y₁ + y₂ - 3 * y₁ * y₂) := by ring
  have hfac : 0 < y₁ + y₂ - 3 * y₁ * y₂ := by nlinarith [hy₁.1, hy₂.1]
  nlinarith [sub_pos.mpr hlt]

private lemma strictMonoOn_hParam (γ : ℝ) (hγ : 0 < γ) :
    StrictMonoOn (fun y : ℝ ↦ γ / ((1 - 3 * y + 4 * y ^ 2) * (1 - y)))
      (Ioo (0 : ℝ) ((3 - Real.sqrt 5) / 2)) := by
  have hden_pos : ∀ y ∈ Ioo (0 : ℝ) ((3 - Real.sqrt 5) / 2),
      0 < (1 - 3 * y + 4 * y ^ 2) * (1 - y) := fun y hy ↦ by
    have hy_half : y < 1 / 2 := by linarith [hy.2, two_lt_sqrt_five]
    have hq : 0 < 1 - 3 * y + 4 * y ^ 2 := by
      nlinarith [sq_nonneg (1 - 3 / 2 * y), sq_pos_of_pos hy.1]
    exact mul_pos hq (by linarith)
  intro y₁ hy₁ y₂ hy₂ hlt
  refine div_lt_div_of_pos_left hγ (hden_pos y₂ hy₂) ?_
  have hy₁_half : y₁ < 1 / 2 := by linarith [hy₁.2, two_lt_sqrt_five]
  have hy₂_half : y₂ < 1 / 2 := by linarith [hy₂.2, two_lt_sqrt_five]
  have hdiff : (1 - 3 * y₁ + 4 * y₁ ^ 2) * (1 - y₁) -
      (1 - 3 * y₂ + 4 * y₂ ^ 2) * (1 - y₂) =
      (y₂ - y₁) * (4 - 7 * (y₁ + y₂) + 4 * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2)) := by ring
  have hpos2 : 0 < 4 - 7 * (y₁ + y₂) + 4 * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2) := by
    have hsq1 : 0 ≤ (y₁ - y₂) ^ 2 := sq_nonneg _
    have hsq2 : 0 < (1 - (y₁ + y₂)) * (4 - 3 * (y₁ + y₂)) := mul_pos (by linarith) (by linarith)
    nlinarith
  nlinarith [sub_pos.mpr hlt]

/-- Strict monotonicity of the parametric curve `(d(y), β * h₁(y))` on
`y ∈ (0, (3 - sqrt 5) / 2)` and strict anti-monotonicity of `d ↦ twoPopPitchforkCurve β γ d`
on `(0, ∞)`. -/
theorem twoPopPitchforkCurve_parametric_strictMono (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) :
    StrictAntiOn (fun y : ℝ ↦ (1 - 3 * y + y ^ 2) / y ^ 2)
      (Ioo (0 : ℝ) ((3 - Real.sqrt 5) / 2)) ∧
    StrictMonoOn (fun y : ℝ ↦ γ / ((1 - 3 * y + 4 * y ^ 2) * (1 - y)))
      (Ioo (0 : ℝ) ((3 - Real.sqrt 5) / 2)) ∧
    StrictAntiOn (twoPopPitchforkCurve β γ) (Ioi (0 : ℝ)) := by
  refine ⟨strictAntiOn_dParam, strictMonoOn_hParam γ hγ, ?_⟩
  intro d₁ hd₁ d₂ hd₂ hlt
  obtain ⟨hy₁_mem, hd₁_eq, hS₁_eq⟩ := twoPopPitchforkCurve_parametric_eq β γ d₁ hβ.ne' hd₁
  obtain ⟨hy₂_mem, hd₂_eq, hS₂_eq⟩ := twoPopPitchforkCurve_parametric_eq β γ d₂ hβ.ne' hd₂
  set y₁ := 2 / (3 + Real.sqrt (5 + 4 * d₁)); set y₂ := 2 / (3 + Real.sqrt (5 + 4 * d₂))
  have hy_lt : y₂ < y₁ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · rw [hd₁_eq, hd₂_eq, heq] at hlt; exact lt_irrefl _ hlt
    · have hd_gt := strictAntiOn_dParam hy₁_mem hy₂_mem hgt; linarith [hd₁_eq, hd₂_eq]
  have hmul_lt := strictMonoOn_hParam γ hγ hy₂_mem hy₁_mem hy_lt
  dsimp only at hmul_lt; rw [← hS₁_eq, ← hS₂_eq] at hmul_lt
  exact lt_of_mul_lt_mul_left hmul_lt hβ.le

/-- Lower bound `γ / β < twoPopPitchforkCurve β γ d` for all `0 < β`, `0 < γ`, `0 < d`. -/
theorem gamma_div_beta_lt_twoPopPitchforkCurve (β γ d : ℝ)
    (hβ : 0 < β) (hγ : 0 < γ) (hd : 0 < d) : γ / β < twoPopPitchforkCurve β γ d := by
  rw [twoPopPitchforkCurve_apply]
  set u : ℝ := (3 + Real.sqrt (5 + 4 * d)) / 2
  have hu_gt : 1 < u := by
    have hs2 : (2 : ℝ) < Real.sqrt (5 + 4 * d) :=
      lt_trans two_lt_sqrt_five (Real.sqrt_lt_sqrt (by norm_num) (by linarith))
    change 1 < (3 + Real.sqrt (5 + 4 * d)) / 2; linarith
  have hs_sq : Real.sqrt (5 + 4 * d) ^ 2 = 5 + 4 * d := Real.sq_sqrt (by linarith)
  have hd3_eq : d + 3 = u ^ 2 - 3 * u + 4 := by
    change d + 3 = ((3 + Real.sqrt (5 + 4 * d)) / 2) ^ 2 -
      3 * ((3 + Real.sqrt (5 + 4 * d)) / 2) + 4
    linarith [show ((3 + Real.sqrt (5 + 4 * d)) / 2) ^ 2 -
      3 * ((3 + Real.sqrt (5 + 4 * d)) / 2) + 4 =
      (Real.sqrt (5 + 4 * d) ^ 2 + 7) / 4 by ring, hs_sq]
  have hden_pos : 0 < (d + 3) * (u - 1) := mul_pos (by linarith) (sub_pos.mpr hu_gt)
  have hsos : 0 < u ^ 3 - (d + 3) * (u - 1) := by
    rw [hd3_eq, show u ^ 3 - (u ^ 2 - 3 * u + 4) * (u - 1) =
      4 * (u - 7 / 8) ^ 2 + 15 / 16 by ring]
    positivity
  have hfrac_gt : 1 < u ^ 3 / ((d + 3) * (u - 1)) := (one_lt_div hden_pos).mpr (sub_pos.mp hsos)
  calc γ / β = (γ / β) * 1 := (mul_one _).symm
    _ < (γ / β) * (u ^ 3 / ((d + 3) * (u - 1))) := mul_lt_mul_of_pos_left hfrac_gt (div_pos hγ hβ)
    _ = (γ / β) * u ^ 3 / ((d + 3) * (u - 1)) := by ring

private lemma pitchforkPoly_crit_identity (d₁ d₂ γ β : ℝ) (hβ : β ≠ 0) (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) :
    let d := d₁ / d₂; let y_t := 2 / (3 + Real.sqrt (5 + 4 * d))
    let h_c := twoPopPitchforkCurve β γ d
    ∀ y : ℝ, y_t ^ 2 * (1 - y_t) * pitchforkPoly d₁ d₂ h_c γ β y =
      γ * d₂ * (y - y_t) ^ 2 * (2 - 2 * y_t - y) := by
  dsimp only
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = d₁ / d₂ := ⟨_, rfl⟩
  have hd_pos : 0 < d := hd_def ▸ div_pos hd₁ hd₂
  obtain ⟨h_c, hc_def⟩ : ∃ h_c : ℝ, h_c = twoPopPitchforkCurve β γ d := ⟨_, rfl⟩
  obtain ⟨hy_t_mem, hy_t_half⟩ := pitchforkTargetY_mem hd_pos
  obtain ⟨-, hd_eq, hS_eq⟩ := twoPopPitchforkCurve_parametric_eq β γ d hβ hd_pos
  obtain ⟨y_t, hy_t_def⟩ : ∃ y_t : ℝ, y_t = 2 / (3 + Real.sqrt (5 + 4 * d)) := ⟨_, rfl⟩
  rw [← hd_def, ← hy_t_def, ← hc_def]
  rw [← hy_t_def] at hd_eq hS_eq hy_t_mem hy_t_half; rw [← hc_def] at hS_eq
  have hy_t_pos : 0 < y_t := hy_t_mem.1
  have h1y_t_pos : 0 < 1 - y_t := sub_pos.mpr (lt_trans hy_t_half (by norm_num))
  have hquad_pos : 0 < 1 - 3 * y_t + 4 * y_t ^ 2 := by
    nlinarith [sq_nonneg (1 - 3 / 2 * y_t), sq_pos_of_pos hy_t_pos]
  have hd₁_eq : d₁ = d₂ * (1 - 3 * y_t + y_t ^ 2) / y_t ^ 2 := by
    rw [show d₁ = d₂ * d by rw [hd_def]; field_simp, hd_eq]; ring
  have hd3' : d₁ + 3 * d₂ = d₂ * (1 - 3 * y_t + 4 * y_t ^ 2) / y_t ^ 2 := by
    rw [hd₁_eq]; field_simp [hy_t_pos.ne']; ring
  have hcoeff : (d₁ + 3 * d₂) * β * h_c = γ * d₂ / (y_t ^ 2 * (1 - y_t)) := by
    rw [hd3', mul_assoc, hS_eq]; field_simp [hy_t_pos.ne', h1y_t_pos.ne', hquad_pos.ne']
    rw [show 1 - 3 * y_t + y_t ^ 2 * 4 = 1 - 3 * y_t + 4 * y_t ^ 2 by ring,
      mul_div_cancel_left₀ _ hquad_pos.ne']
  intro y; simp only [pitchforkPoly_apply]
  rw [show (d₁ + 3 * d₂) * β * h_c * y * (1 - y) ^ 2 =
    ((d₁ + 3 * d₂) * β * h_c) * y * (1 - y) ^ 2 by ring, hcoeff, hd₁_eq]
  field_simp [hy_t_pos.ne', h1y_t_pos.ne']; ring

/-- When `h₁ < twoPopPitchforkCurve β γ (d₁ / d₂)`, `pitchforkPoly d₁ d₂ h₁ γ β y` is strictly
positive on the entire closed interval `[0, 1]`. -/
theorem pitchforkPoly_pos_of_lt_curve (d₁ d₂ h₁ γ β : ℝ)
    (hγ : 0 < γ) (hβ : 0 < β) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hlt : h₁ < twoPopPitchforkCurve β γ (d₁ / d₂)) :
    ∀ y ∈ Icc (0 : ℝ) 1, 0 < pitchforkPoly d₁ d₂ h₁ γ β y := by
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = d₁ / d₂ := ⟨_, rfl⟩
  have hd_pos : 0 < d := hd_def ▸ div_pos hd₁ hd₂
  obtain ⟨h_c, hc_def⟩ : ∃ h_c : ℝ, h_c = twoPopPitchforkCurve β γ d := ⟨_, rfl⟩
  obtain ⟨hy_t_mem, hy_t_half⟩ := pitchforkTargetY_mem hd_pos
  obtain ⟨y_t, hy_t_def⟩ : ∃ y_t : ℝ, y_t = 2 / (3 + Real.sqrt (5 + 4 * d)) := ⟨_, rfl⟩
  have hy_t_pos : 0 < y_t := hy_t_def ▸ hy_t_mem.1
  have hy_t_half' : y_t < 1 / 2 := hy_t_def ▸ hy_t_half
  have h1y_t_pos : 0 < 1 - y_t := sub_pos.mpr (lt_trans hy_t_half' (by norm_num))
  have hcrit := pitchforkPoly_crit_identity d₁ d₂ γ β hβ.ne' hd₁ hd₂
  dsimp only at hcrit; rw [← hd_def, ← hy_t_def, ← hc_def] at hcrit
  have hlt' : h₁ < h_c := hc_def ▸ hd_def ▸ hlt
  intro y hy
  have hdecomp : pitchforkPoly d₁ d₂ h₁ γ β y = pitchforkPoly d₁ d₂ h_c γ β y +
      (d₁ + 3 * d₂) * β * (h_c - h₁) * y * (1 - y) ^ 2 := by simp only [pitchforkPoly_apply]; ring
  have hden_pos : 0 < y_t ^ 2 * (1 - y_t) := mul_pos (sq_pos_of_pos hy_t_pos) h1y_t_pos
  have h2y_pos : 0 < 2 - 2 * y_t - y := by linarith [hy.2, hy_t_half']
  have hmul_nonneg : 0 ≤ (y_t ^ 2 * (1 - y_t)) * pitchforkPoly d₁ d₂ h_c γ β y := by
    rw [hcrit y]; positivity
  have hterm1_nonneg : 0 ≤ pitchforkPoly d₁ d₂ h_c γ β y :=
    nonneg_of_mul_nonneg_right hmul_nonneg hden_pos
  have hcoeff_pos : 0 < (d₁ + 3 * d₂) * β * (h_c - h₁) :=
    mul_pos (mul_pos (by linarith) hβ) (sub_pos.mpr hlt')
  have hterm2_nonneg : 0 ≤ (d₁ + 3 * d₂) * β * (h_c - h₁) * y * (1 - y) ^ 2 :=
    mul_nonneg (mul_nonneg hcoeff_pos.le hy.1) (sq_nonneg _)
  rw [hdecomp]
  rcases eq_or_ne y y_t with h_eq | hne
  · rw [h_eq]
    have hterm2_pos : 0 < (d₁ + 3 * d₂) * β * (h_c - h₁) * y_t * (1 - y_t) ^ 2 :=
      mul_pos (mul_pos hcoeff_pos hy_t_pos) (sq_pos_of_pos h1y_t_pos)
    linarith [h_eq ▸ hterm1_nonneg]
  · have hne_sq : 0 < (y - y_t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hmul_pos : 0 < (y_t ^ 2 * (1 - y_t)) * pitchforkPoly d₁ d₂ h_c γ β y := by
      rw [hcrit y]; positivity
    exact add_pos_of_pos_of_nonneg (pos_of_mul_pos_right hmul_pos hden_pos.le) hterm2_nonneg

private lemma quadratic_vanish_of_three_roots {A B C x₁ x₂ x₃ : ℝ}
    (h12 : x₁ < x₂) (h23 : x₂ < x₃) (hr1 : A * x₁ ^ 2 + B * x₁ + C = 0)
    (hr2 : A * x₂ ^ 2 + B * x₂ + C = 0) (hr3 : A * x₃ ^ 2 + B * x₃ + C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have hd12 : (x₂ - x₁) * (A * (x₂ + x₁) + B) = 0 := by linarith
  have hd23 : (x₃ - x₂) * (A * (x₃ + x₂) + B) = 0 := by linarith
  have hl12 : A * (x₂ + x₁) + B = 0 := (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr h12.ne')
  have hl23 : A * (x₃ + x₂) + B = 0 := (mul_eq_zero.mp hd23).resolve_left (sub_ne_zero.mpr h23.ne')
  have hd13 : (x₃ - x₁) * A = 0 := by linarith
  have hA : A = 0 := (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr (h12.trans h23).ne')
  have hB : B = 0 := by rw [hA, zero_mul, zero_add] at hl12; exact hl12
  exact ⟨hA, hB, by rw [hA, hB] at hr1; linarith⟩

private lemma pitchforkPoly_factor_of_three_roots {d₁ d₂ h₁ γ β y₁ y₂ y₃ : ℝ}
    (h12 : y₁ < y₂) (h23 : y₂ < y₃) (hr1 : pitchforkPoly d₁ d₂ h₁ γ β y₁ = 0)
    (hr2 : pitchforkPoly d₁ d₂ h₁ γ β y₂ = 0) (hr3 : pitchforkPoly d₁ d₂ h₁ γ β y₃ = 0) :
    ∀ y : ℝ, pitchforkPoly d₁ d₂ h₁ γ β y =
      -((d₁ + 3 * d₂) * β * h₁) * (y - y₁) * (y - y₂) * (y - y₃) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (d₁ + 3 * d₂) * β * h₁ := ⟨_, rfl⟩; rw [← hc]
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ, A = 2 * c - c * (y₁ + y₂ + y₃) := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = (d₁ - d₂) * γ - c + c * (y₁ * y₂ + y₁ * y₃ + y₂ * y₃) :=
    ⟨_, rfl⟩
  obtain ⟨C, hC_def⟩ : ∃ C : ℝ, C = 2 * γ * d₂ - c * (y₁ * y₂ * y₃) := ⟨_, rfl⟩
  have hquad : ∀ y : ℝ, pitchforkPoly d₁ d₂ h₁ γ β y + c * (y - y₁) * (y - y₂) * (y - y₃) =
      A * y ^ 2 + B * y + C := fun y ↦ by
    simp only [pitchforkPoly_apply, hc, hA_def, hB_def, hC_def]; ring
  obtain ⟨hA, hB, hC⟩ := quadratic_vanish_of_three_roots h12 h23
    (by rw [← hquad y₁, hr1]; ring) (by rw [← hquad y₂, hr2]; ring) (by rw [← hquad y₃, hr3]; ring)
  intro y
  have hsum0 : pitchforkPoly d₁ d₂ h₁ γ β y + c * (y - y₁) * (y - y₂) * (y - y₃) = 0 := by
    rw [hquad y, hA, hB, hC]; ring
  linarith

private lemma deriv_neg_c_triple {c y₁ y₂ y₃ y : ℝ} :
    HasDerivAt (fun z : ℝ ↦ -c * (z - y₁) * (z - y₂) * (z - y₃))
      (-c * ((y - y₂) * (y - y₃) + (y - y₁) * (y - y₃) + (y - y₁) * (y - y₂))) y := by
  have h1 : HasDerivAt (fun z : ℝ ↦ -c * (z - y₁)) (-c * 1) y :=
    ((hasDerivAt_id y).sub_const y₁).const_mul (-c)
  refine (((h1.fun_mul ((hasDerivAt_id y).sub_const y₂)).fun_mul
    ((hasDerivAt_id y).sub_const y₃)).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ ?_)).congr_deriv ?_
  · simp only [id_eq]
  · simp only [id_eq]; ring

private lemma exists_pitchforkPoly_root_gt_one {d₁ d₂ h₁ γ β : ℝ}
    (hγ : 0 < γ) (hd₂ : 0 < d₂) (hc_pos : 0 < (d₁ + 3 * d₂) * β * h₁)
    (h1_pos : 0 < pitchforkPoly d₁ d₂ h₁ γ β 1)
    (hcont : Continuous (pitchforkPoly d₁ d₂ h₁ γ β)) :
    ∃ y₃ > (1 : ℝ), pitchforkPoly d₁ d₂ h₁ γ β y₃ = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (d₁ + 3 * d₂) * β * h₁ := ⟨_, rfl⟩
  rw [← hc] at hc_pos
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (d₁ - d₂) * γ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max 2 ((2 * γ * d₂ + |b| + 1) / c + 2) := ⟨_, rfl⟩
  have hM_ge2 : 2 ≤ M := hM ▸ le_max_left _ _; have hM_gt1 : 1 < M := by linarith
  have hM1_gt : (2 * γ * d₂ + |b| + 1) / c < M - 1 := by
    have hle : (2 * γ * d₂ + |b| + 1) / c + 2 ≤ M := hM ▸ le_max_right _ _; linarith
  have hcM1 := (div_lt_iff₀' hc_pos).mp hM1_gt
  have hsq_ge : M - 1 ≤ (M - 1) ^ 2 := by nlinarith
  have hcM1_sq := lt_of_lt_of_le hcM1 (mul_le_mul_of_nonneg_left hsq_ge hc_pos.le)
  have h1 : 2 * γ * d₂ + b * M ≤ M * (2 * γ * d₂ + |b|) := by
    have hbM := mul_le_mul_of_nonneg_right (le_abs_self b) (by linarith : 0 ≤ M)
    have hγM := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * γ * d₂) hM_gt1.le
    linarith
  have hlt_add : 2 * γ * d₂ + |b| < 2 * γ * d₂ + |b| + 1 := lt_add_one _
  have h2 : M * (2 * γ * d₂ + |b|) < M * (c * (M - 1) ^ 2) :=
    mul_lt_mul_of_pos_left (lt_trans hlt_add hcM1_sq) (by linarith)
  have h3 : M * (c * (M - 1) ^ 2) = c * M * (1 - M) ^ 2 := by ring
  have hM_neg : pitchforkPoly d₁ d₂ h₁ γ β M < 0 := by
    simp only [pitchforkPoly_apply, ← hc, ← hb]; linarith
  obtain ⟨y₃, hy₃_Icc, hy₃_eq⟩ := intermediate_value_Icc' hM_gt1.le hcont.continuousOn
    ⟨hM_neg.le, h1_pos.le⟩
  refine ⟨y₃, lt_of_le_of_ne hy₃_Icc.1 fun h ↦ ?_, hy₃_eq⟩
  rw [← h] at hy₃_eq; linarith

/-- When `twoPopPitchforkCurve β γ (d₁ / d₂) < h₁`, `pitchforkPoly d₁ d₂ h₁ γ β` has exactly two
roots `0 < y_p₁ < y_t < y_p₂ < 1` in `[0, 1]`, with `deriv < 0` at `y_p₁`, `deriv > 0` at
`y_p₂`, `symmBranchTau ... y_p₁ > 0` always, and `symmBranchTau ... y_p₂ > 0 ↔ h₁ < 4 * γ / β`. -/
theorem pitchforkPoly_two_roots_of_curve_lt (d₁ d₂ h₁ γ β : ℝ)
    (hγ : 0 < γ) (hβ : 0 < β) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hgt : twoPopPitchforkCurve β γ (d₁ / d₂) < h₁) :
    let y_t := 2 / (3 + Real.sqrt (5 + 4 * (d₁ / d₂)))
    ∃ y_p₁ ∈ Ioo (0 : ℝ) y_t, ∃ y_p₂ ∈ Ioo y_t 1,
      {y ∈ Icc (0 : ℝ) 1 | pitchforkPoly d₁ d₂ h₁ γ β y = 0} = {y_p₁, y_p₂} ∧
      deriv (pitchforkPoly d₁ d₂ h₁ γ β) y_p₁ < 0 ∧
      0 < deriv (pitchforkPoly d₁ d₂ h₁ γ β) y_p₂ ∧
      0 < symmBranchTau d₁ d₂ h₁ γ β y_p₁ ∧
      (0 < symmBranchTau d₁ d₂ h₁ γ β y_p₂ ↔ h₁ < 4 * γ / β) := by
  dsimp only
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = d₁ / d₂ := ⟨_, rfl⟩
  have hd_pos : 0 < d := hd_def ▸ div_pos hd₁ hd₂
  obtain ⟨h_c, hc_def⟩ : ∃ h_c : ℝ, h_c = twoPopPitchforkCurve β γ d := ⟨_, rfl⟩
  obtain ⟨hy_t_mem, hy_t_half⟩ := pitchforkTargetY_mem hd_pos
  generalize hy_t_def : 2 / (3 + Real.sqrt (5 + 4 * (d₁ / d₂))) = y_t
  have hy_t_eq : y_t = 2 / (3 + Real.sqrt (5 + 4 * d)) := hy_t_def ▸ hd_def ▸ rfl
  have hy_t_pos : 0 < y_t := hy_t_eq ▸ hy_t_mem.1
  have hy_t_half' : y_t < 1 / 2 := hy_t_eq ▸ hy_t_half
  have hy_t_lt1 : y_t < 1 := lt_trans hy_t_half' (by norm_num)
  have h1y_t_pos : 0 < 1 - y_t := sub_pos.mpr hy_t_lt1
  have hden_pos : 0 < y_t ^ 2 * (1 - y_t) := mul_pos (sq_pos_of_pos hy_t_pos) h1y_t_pos
  have hcrit := pitchforkPoly_crit_identity d₁ d₂ γ β hβ.ne' hd₁ hd₂
  dsimp only at hcrit; rw [← hd_def, ← hy_t_eq, ← hc_def] at hcrit
  have hhc_zero : pitchforkPoly d₁ d₂ h_c γ β y_t = 0 :=
    (mul_eq_zero.mp (by rw [hcrit y_t]; ring)).resolve_left hden_pos.ne'
  have hgt' : h_c < h₁ := hc_def ▸ hd_def ▸ hgt
  have hyt_neg : pitchforkPoly d₁ d₂ h₁ γ β y_t < 0 := by
    have hdiff : pitchforkPoly d₁ d₂ h₁ γ β y_t = pitchforkPoly d₁ d₂ h_c γ β y_t -
        (d₁ + 3 * d₂) * β * (h₁ - h_c) * y_t * (1 - y_t) ^ 2 := by
      simp only [pitchforkPoly_apply]; ring
    have hsub_pos : 0 < h₁ - h_c := sub_pos.mpr hgt'
    have hpos : 0 < (d₁ + 3 * d₂) * β * (h₁ - h_c) * y_t * (1 - y_t) ^ 2 := by positivity
    linarith
  have h0_pos : 0 < pitchforkPoly d₁ d₂ h₁ γ β 0 := by rw [pitchforkPoly_zero_left]; positivity
  have h1_pos : 0 < pitchforkPoly d₁ d₂ h₁ γ β 1 := by
    rw [pitchforkPoly_one]; exact mul_pos hγ (by linarith)
  have hcont : Continuous (pitchforkPoly d₁ d₂ h₁ γ β) := by rw [pitchforkPoly_eq_fn]; fun_prop
  obtain ⟨y_p₁, hy_p₁_Icc, hy_p₁_eq⟩ :=
    intermediate_value_Icc' hy_t_pos.le hcont.continuousOn ⟨hyt_neg.le, h0_pos.le⟩
  have hy_p₁_Ioo : y_p₁ ∈ Ioo 0 y_t :=
    ⟨lt_of_le_of_ne hy_p₁_Icc.1 fun h ↦ by rw [← h] at hy_p₁_eq; linarith,
     lt_of_le_of_ne hy_p₁_Icc.2 fun h ↦ by rw [h] at hy_p₁_eq; linarith⟩
  obtain ⟨y_p₂, hy_p₂_Icc, hy_p₂_eq⟩ :=
    intermediate_value_Icc hy_t_lt1.le hcont.continuousOn ⟨hyt_neg.le, h1_pos.le⟩
  have hy_p₂_Ioo : y_p₂ ∈ Ioo y_t 1 :=
    ⟨lt_of_le_of_ne hy_p₂_Icc.1 fun h ↦ by rw [← h] at hy_p₂_eq; linarith,
     lt_of_le_of_ne hy_p₂_Icc.2 fun h ↦ by rw [h] at hy_p₂_eq; linarith⟩
  have hγβ_lt := gamma_div_beta_lt_twoPopPitchforkCurve β γ d hβ hγ hd_pos
  rw [← hc_def] at hγβ_lt
  have hh₁_pos : 0 < h₁ := lt_trans (lt_trans (div_pos hγ hβ) hγβ_lt) hgt'
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (d₁ + 3 * d₂) * β * h₁ := ⟨_, rfl⟩
  have hc_pos : 0 < c := hc ▸ mul_pos (mul_pos (by linarith) hβ) hh₁_pos
  obtain ⟨y_p₃, hy_p₃_gt1, hy_p₃_eq⟩ :=
    exists_pitchforkPoly_root_gt_one hγ hd₂ (hc ▸ hc_pos) h1_pos hcont
  have h12 : y_p₁ < y_p₂ := hy_p₁_Ioo.2.trans hy_p₂_Ioo.1
  have h23 : y_p₂ < y_p₃ := hy_p₂_Ioo.2.trans hy_p₃_gt1
  have hfac := pitchforkPoly_factor_of_three_roots h12 h23 hy_p₁_eq hy_p₂_eq hy_p₃_eq
  rw [← hc] at hfac
  have hd_eq_fn : deriv (pitchforkPoly d₁ d₂ h₁ γ β) = fun y ↦
      -c * ((y - y_p₂) * (y - y_p₃) + (y - y_p₁) * (y - y_p₃) + (y - y_p₁) * (y - y_p₂)) := by
    ext y; rw [funext hfac]; exact deriv_neg_c_triple.deriv
  refine ⟨y_p₁, hy_p₁_Ioo, y_p₂, hy_p₂_Ioo, ?_, ?_, ?_, ?_, ?_⟩
  · ext y; simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hy_Icc, hy_eq⟩ ↦ ?_, ?_⟩
    · rw [hfac y] at hy_eq
      rcases mul_eq_zero.mp hy_eq with h12_eq | h3_eq
      · rcases mul_eq_zero.mp h12_eq with h1_eq | h2_eq
        · rcases mul_eq_zero.mp h1_eq with hc0 | hy1
          · exact absurd (neg_eq_zero.mp hc0) hc_pos.ne'
          · exact Or.inl (sub_eq_zero.mp hy1)
        · exact Or.inr (sub_eq_zero.mp h2_eq)
      · exact absurd h3_eq (sub_ne_zero.mpr (lt_of_le_of_lt hy_Icc.2 hy_p₃_gt1).ne)
    · rintro (rfl | rfl)
      · exact ⟨⟨hy_p₁_Ioo.1.le, (hy_p₁_Ioo.2.trans hy_t_lt1).le⟩, hy_p₁_eq⟩
      · exact ⟨⟨(hy_t_pos.trans hy_p₂_Ioo.1).le, hy_p₂_Ioo.2.le⟩, hy_p₂_eq⟩
  · rw [hd_eq_fn]
    have hsimp : -c * ((y_p₁ - y_p₂) * (y_p₁ - y_p₃) + (y_p₁ - y_p₁) * (y_p₁ - y_p₃) +
        (y_p₁ - y_p₁) * (y_p₁ - y_p₂)) = -(c * ((y_p₁ - y_p₂) * (y_p₁ - y_p₃))) := by ring
    dsimp only; rw [hsimp]
    exact neg_neg_of_pos (mul_pos hc_pos
      (mul_pos_of_neg_of_neg (sub_neg.mpr h12) (sub_neg.mpr (h12.trans h23))))
  · rw [hd_eq_fn]
    have hsimp : -c * ((y_p₂ - y_p₂) * (y_p₂ - y_p₃) + (y_p₂ - y_p₁) * (y_p₂ - y_p₃) +
        (y_p₂ - y_p₁) * (y_p₂ - y_p₂)) = -(c * (y_p₂ - y_p₁) * (y_p₂ - y_p₃)) := by ring
    dsimp only; rw [hsimp]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos hc_pos (sub_pos.mpr h12))
      (sub_neg.mpr h23))
  · have hy_p₁_lt1 : y_p₁ < 1 := hy_p₁_Ioo.2.trans hy_t_lt1
    rw [symmBranchTau_of_pitchforkPoly_eq_zero d₁ d₂ h₁ γ β y_p₁ (by linarith) (by linarith)
      hy_p₁_lt1.ne hy_p₁_eq]
    exact div_pos (mul_pos hγ (by linarith [hy_p₁_Ioo.2, hy_t_half']))
      (mul_pos (by linarith) (sq_pos_of_pos (sub_pos.mpr hy_p₁_lt1)))
  · rw [symmBranchTau_of_pitchforkPoly_eq_zero d₁ d₂ h₁ γ β y_p₂ (by linarith) (by linarith)
      hy_p₂_Ioo.2.ne hy_p₂_eq]
    have hden : 0 < (d₁ + 3 * d₂) * (1 - y_p₂) ^ 2 :=
      mul_pos (by linarith) (sq_pos_of_pos (sub_pos.mpr hy_p₂_Ioo.2))
    rw [div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left hγ]
    have hp1_half : 0 < 1 / 2 - y_p₁ := by linarith [hy_p₁_Ioo.2, hy_t_half']
    have hp3_half : 1 / 2 - y_p₃ < 0 := by linarith [hy_p₃_gt1]
    have hiff_half : 0 < 1 - 2 * y_p₂ ↔ 0 < pitchforkPoly d₁ d₂ h₁ γ β (1 / 2) := by
      rw [hfac (1 / 2)]; constructor
      · intro h
        have hneg_all := mul_neg_of_pos_of_neg
          (mul_pos (mul_pos hc_pos hp1_half) (by linarith : 0 < 1 / 2 - y_p₂)) hp3_half
        linarith
      · intro h; by_contra hle; push Not at hle
        have hnonpos : 1 / 2 - y_p₂ ≤ 0 := by linarith
        have hnonneg_all := mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (mul_pos hc_pos hp1_half).le hnonpos) hp3_half.le
        linarith
    rw [hiff_half, pitchforkPoly_half]
    have hd3_pos : 0 < (d₁ + 3 * d₂) / 8 := by linarith
    rw [mul_pos_iff_of_pos_left hd3_pos, sub_pos, mul_comm β h₁, ← lt_div_iff₀ hβ]

end PitchforkCurveAndClassification

/-! ### 2. Asymmetric Equilibria Branch and Subcritical Instability -/

section AsymmetricBranchAndProposition43

private def asymmDenom (d₁ d₂ x v : ℝ) : ℝ := (d₁ + d₂) * x * (1 - x) - (d₁ - d₂) * v ^ 2

private def asymmNum (h₁ γ β x v : ℝ) : ℝ :=
  γ * x - β * h₁ * (x ^ 2 * (1 - x) + (1 - 3 * x) * v ^ 2)

private def asymmReducedFactor (d₁ d₂ h₁ γ β x v : ℝ) : ℝ :=
  asymmNum h₁ γ β x v * (d₁ - d₂ - 2 * d₁ * x) +
    asymmDenom d₁ d₂ x v * (β * h₁ * (2 * x - 3 * x ^ 2 - v ^ 2) - γ)

private lemma asymmReducedFactor_zero_right (d₁ d₂ h₁ γ β x : ℝ) :
    asymmReducedFactor d₁ d₂ h₁ γ β x 0 = -x * pitchforkPoly d₁ d₂ h₁ γ β x := by
  simp only [asymmReducedFactor, asymmNum, asymmDenom, pitchforkPoly_apply]; ring

private lemma symmTwoPopField_eq_zero_of_asymm (d₁ d₂ h₁ γ β x v : ℝ)
    (hden : asymmDenom d₁ d₂ x v ≠ 0)
    (hred : v * asymmReducedFactor d₁ d₂ h₁ γ β x v = 0) :
    symmTwoPopField d₁ d₂ h₁ γ β (asymmNum h₁ γ β x v / asymmDenom d₁ d₂ x v)
      (fun i ↦ if i = 0 then x + v else x - v) = 0 := by
  set τ : ℝ := asymmNum h₁ γ β x v / asymmDenom d₁ d₂ x v
  have h0_id : asymmNum h₁ γ β x v * (1 - (x + v)) * (d₁ * (x + v) + d₂ * (x - v)) +
      asymmDenom d₁ d₂ x v * (β * h₁ * (1 - (x + v)) * (x + v) ^ 2 - γ * (x + v)) =
      v * asymmReducedFactor d₁ d₂ h₁ γ β x v := by
    simp only [asymmNum, asymmDenom, asymmReducedFactor]; ring
  have h1_id : asymmNum h₁ γ β x v * (1 - (x - v)) * (d₂ * (x + v) + d₁ * (x - v)) +
      asymmDenom d₁ d₂ x v * (β * h₁ * (1 - (x - v)) * (x - v) ^ 2 - γ * (x - v)) =
      -(v * asymmReducedFactor d₁ d₂ h₁ γ β x v) := by
    simp only [asymmNum, asymmDenom, asymmReducedFactor]; ring
  ext i; fin_cases i
  · change τ * (1 - (x + v)) * (d₁ * (x + v) + d₂ * (x - v)) +
      β * h₁ * (1 - (x + v)) * (x + v) ^ 2 - γ * (x + v) = 0
    have h_eq : τ * (1 - (x + v)) * (d₁ * (x + v) + d₂ * (x - v)) +
        β * h₁ * (1 - (x + v)) * (x + v) ^ 2 - γ * (x + v) =
        (v * asymmReducedFactor d₁ d₂ h₁ γ β x v) / asymmDenom d₁ d₂ x v := by
      rw [← h0_id]; dsimp only [τ]; field_simp; ring
    rw [h_eq, hred, zero_div]
  · change τ * (1 - (x - v)) * (d₂ * (x + v) + d₁ * (x - v)) +
      β * h₁ * (1 - (x - v)) * (x - v) ^ 2 - γ * (x - v) = 0
    have h_eq : τ * (1 - (x - v)) * (d₂ * (x + v) + d₁ * (x - v)) +
        β * h₁ * (1 - (x - v)) * (x - v) ^ 2 - γ * (x - v) =
        (-(v * asymmReducedFactor d₁ d₂ h₁ γ β x v)) / asymmDenom d₁ d₂ x v := by
      rw [← h1_id]; dsimp only [τ]; field_simp; ring
    rw [h_eq, hred, neg_zero, zero_div]

/-- At every simple transverse root `y_p ∈ Ioo 0 1` of `pitchforkPoly d₁ d₂ h₁ γ β`
(`d₁ + d₂ ≠ 0`, `pitchforkPoly ... y_p = 0`, `deriv (pitchforkPoly ...) y_p ≠ 0`), Hadamard
divided-slope desingularization produces a smooth (`C^∞`) 2D branch `v ↦ (τBranch v, yBranch v)`
of asymmetric equilibria bifurcating from `(symmBranchTau ... y_p, (y_p, y_p))`. -/
theorem exists_asymmetric_pitchfork_branch (d₁ d₂ h₁ γ β y_p : ℝ)
    (hd : d₁ + d₂ ≠ 0) (hy : y_p ∈ Ioo (0 : ℝ) 1)
    (hroot : pitchforkPoly d₁ d₂ h₁ γ β y_p = 0)
    (hsimple : deriv (pitchforkPoly d₁ d₂ h₁ γ β) y_p ≠ 0) :
    ∃ ε > (0 : ℝ), ∃ τBranch : ℝ → ℝ, ∃ yBranch : ℝ → Fin 2 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) τBranch (Ioo (-ε) ε) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) yBranch (Ioo (-ε) ε) ∧
      yBranch 0 = (fun _ ↦ y_p) ∧ τBranch 0 = symmBranchTau d₁ d₂ h₁ γ β y_p ∧
      (∀ v ∈ Ioo (-ε) ε, v ≠ 0 → yBranch v 0 ≠ yBranch v 1) ∧
      (∀ v ∈ Ioo (-ε) ε, symmTwoPopField d₁ d₂ h₁ γ β (τBranch v) (yBranch v) = 0) ∧
      (∀ v ∈ Ioo (-ε) ε, τBranch (-v) = τBranch v) ∧
      Bifurcation.IsBifurcationPointAlong
        (fun p : ℝ × (Fin 2 → ℝ) ↦ symmTwoPopField d₁ d₂ h₁ γ β p.1 p.2)
        (fun _ ↦ fun _ ↦ y_p) (symmBranchTau d₁ d₂ h₁ γ β y_p) := by
  let fRed : ℝ × ℝ → ℝ := fun p ↦ p.2 * asymmReducedFactor d₁ d₂ h₁ γ β (y_p + p.1) p.2
  have hf : ContDiffOn ℝ ((⊤ : ℕ∞) + 1 : ℕ∞) fRed univ :=
    (by simp only [fRed, asymmReducedFactor, asymmNum, asymmDenom]; fun_prop :
      ContDiff ℝ ((⊤ : ℕ∞) + 1 : ℕ∞) fRed).contDiffOn
  have hf0 : ∀ u : ℝ, (u, (0 : ℝ)) ∈ univ → fRed (u, 0) = 0 := fun u _ ↦ by simp [fRed]
  have hderiv_v : ∀ u : ℝ, deriv (fun v ↦ fRed (u, v)) 0 =
      -(y_p + u) * pitchforkPoly d₁ d₂ h₁ γ β (y_p + u) := fun u ↦ by
    let g : ℝ → ℝ := fun v ↦ asymmReducedFactor d₁ d₂ h₁ γ β (y_p + u) v
    have hg_diff : DifferentiableAt ℝ g 0 :=
      (by simp only [g, asymmReducedFactor, asymmNum, asymmDenom]; fun_prop :
        ContDiff ℝ 1 g).differentiable one_ne_zero 0
    have hmul : HasDerivAt (fun v : ℝ ↦ v * g v) (1 * g 0 + 0 * deriv g 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).fun_mul hg_diff.hasDerivAt
    change deriv (fun v : ℝ ↦ v * g v) 0 = _
    rw [hmul.deriv, one_mul, zero_mul, add_zero]
    exact asymmReducedFactor_zero_right d₁ d₂ h₁ γ β (y_p + u)
  have hdu0 : deriv (fun v ↦ fRed (0, v)) 0 = 0 := by rw [hderiv_v 0, add_zero, hroot, mul_zero]
  have htrans_val : deriv (fun u ↦ deriv (fun v ↦ fRed (u, v)) 0) 0 =
      -y_p * deriv (pitchforkPoly d₁ d₂ h₁ γ β) y_p := by
    rw [funext hderiv_v]
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_add y_p).neg
    have hp_cont : ContDiff ℝ 1 (pitchforkPoly d₁ d₂ h₁ γ β) := by
      rw [pitchforkPoly_eq_fn]; fun_prop
    have hp_diff : HasDerivAt (pitchforkPoly d₁ d₂ h₁ γ β)
        (deriv (pitchforkPoly d₁ d₂ h₁ γ β) y_p) (y_p + 0) := by
      rw [add_zero]; exact (hp_cont.differentiable one_ne_zero y_p).hasDerivAt
    have hprod := (h1.fun_mul (hp_diff.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add y_p))).deriv
    change deriv (fun u : ℝ ↦ -(y_p + u) * pitchforkPoly d₁ d₂ h₁ γ β (y_p + u)) 0 = _ at hprod
    rw [hprod]; simp only [Function.comp_apply, Pi.neg_apply, id_eq, add_zero, hroot]; ring
  have htrans : deriv (fun u ↦ deriv (fun v ↦ fRed (u, v)) 0) 0 ≠ 0 :=
    htrans_val ▸ mul_ne_zero (neg_ne_zero.mpr hy.1.ne') hsimple
  obtain ⟨ε₀, hε₀, η₀, hη₀, -, uCurve, huC, huC0, huC_mem, huC_zero, hG_iff, -, -⟩ :=
    Bifurcation.exists_secondary_branch_of_dividedSlope isOpen_univ (mem_univ _) (by decide)
      hf hf0 hdu0 htrans
  have huC_even : ∀ v ∈ Ioo (-ε₀) ε₀, uCurve (-v) = uCurve v :=
    Bifurcation.secondary_branch_even_of_odd isOpen_univ (subset_univ _)
      (fun u v _ ↦ by simp only [fRed, asymmReducedFactor, asymmNum, asymmDenom]; ring)
      huC_mem hG_iff
  have hIoo₀ : Ioo (-ε₀) ε₀ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hε₀) hε₀
  have hden_cont : ContinuousAt (fun v : ℝ ↦ asymmDenom d₁ d₂ (y_p + uCurve v) v) 0 := by
    have h1 : ContinuousAt (fun v : ℝ ↦ y_p + uCurve v) 0 :=
      continuousAt_const.add (huC.continuousOn.continuousAt hIoo₀)
    simp only [asymmDenom]
    exact (((continuousAt_const.mul h1).mul (continuousAt_const.sub h1)).sub
      (continuousAt_const.mul (continuousAt_id.pow 2)))
  have hden0 : asymmDenom d₁ d₂ (y_p + uCurve 0) 0 ≠ 0 := by
    rw [huC0, add_zero]; simp only [asymmDenom, ne_eq, sq, mul_zero, sub_zero]
    exact mul_ne_zero (mul_ne_zero hd hy.1.ne') (sub_ne_zero.mpr hy.2.ne')
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.mp (hden_cont.eventually_ne hden0)
  set ε : ℝ := min ε₀ ε₁; have hε : 0 < ε := lt_min hε₀ hε₁
  have hsub₀ : Ioo (-ε) ε ⊆ Ioo (-ε₀) ε₀ :=
    fun v hv ↦ ⟨by linarith [hv.1, min_le_left ε₀ ε₁], by linarith [hv.2, min_le_left ε₀ ε₁]⟩
  have hden_ne : ∀ v ∈ Ioo (-ε) ε, asymmDenom d₁ d₂ (y_p + uCurve v) v ≠ 0 :=
    fun v hv ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hv.1, min_le_right ε₀ ε₁], by linarith [hv.2, min_le_right ε₀ ε₁]⟩)
  set τBranch : ℝ → ℝ :=
    fun v ↦ asymmNum h₁ γ β (y_p + uCurve v) v / asymmDenom d₁ d₂ (y_p + uCurve v) v
  set yBranch : ℝ → Fin 2 → ℝ :=
    fun v i ↦ if i = 0 then (y_p + uCurve v) + v else (y_p + uCurve v) - v
  have hx' : ContDiffOn ℝ (⊤ : ℕ∞) (fun v ↦ y_p + uCurve v) (Ioo (-ε) ε) :=
    contDiffOn_const.add (huC.mono hsub₀)
  have hτ_cont : ContDiffOn ℝ (⊤ : ℕ∞) τBranch (Ioo (-ε) ε) := by
    refine ContDiffOn.div ?_ ?_ hden_ne
    · simp only [asymmNum]
      exact (contDiffOn_const.mul hx').sub (contDiffOn_const.mul
        (((hx'.pow 2).mul (contDiffOn_const.sub hx')).add
          ((contDiffOn_const.sub (contDiffOn_const.mul hx')).mul (contDiffOn_id.pow 2))))
    · simp only [asymmDenom]
      exact ((contDiffOn_const.mul hx').mul (contDiffOn_const.sub hx')).sub
        (contDiffOn_const.mul (contDiffOn_id.pow 2))
  have hy_cont : ContDiffOn ℝ (⊤ : ℕ∞) yBranch (Ioo (-ε) ε) := by
    refine contDiffOn_pi.mpr fun i ↦ ?_; fin_cases i
    · simpa [yBranch] using hx'.add contDiffOn_id
    · simpa [yBranch] using hx'.sub contDiffOn_id
  have hy0 : yBranch 0 = fun _ ↦ y_p := by ext i; fin_cases i <;> simp [yBranch, huC0]
  have hτ0 : τBranch 0 = symmBranchTau d₁ d₂ h₁ γ β y_p := by
    simp only [τBranch, huC0, add_zero, asymmNum, asymmDenom, symmBranchTau_apply]
    have hy_ne0 : y_p ≠ 0 := hy.1.ne'; have h1y_ne : 1 - y_p ≠ 0 := sub_ne_zero.mpr hy.2.ne'
    field_simp; ring
  have hasymm : ∀ v ∈ Ioo (-ε) ε, v ≠ 0 → yBranch v 0 ≠ yBranch v 1 := by
    intro v _ hv heq; simp only [yBranch, ↓reduceIte, one_ne_zero] at heq; exact hv (by linarith)
  have heq_zero : ∀ v ∈ Ioo (-ε) ε, symmTwoPopField d₁ d₂ h₁ γ β (τBranch v) (yBranch v) = 0 :=
    fun v hv ↦ symmTwoPopField_eq_zero_of_asymm d₁ d₂ h₁ γ β (y_p + uCurve v) v
      (hden_ne v hv) (huC_zero v (hsub₀ hv))
  refine ⟨ε, hε, τBranch, yBranch, hτ_cont, hy_cont, hy0, hτ0, hasymm, heq_zero,
    fun v hv ↦ by simp only [τBranch, asymmNum, asymmDenom, huC_even v (hsub₀ hv), neg_sq], ?_⟩
  have hIoo_nhds : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hε) hε
  refine Bifurcation.IsBifurcationPointAlong.of_curve ?_
    (hτ_cont.continuousOn.continuousAt hIoo_nhds)
    (hy_cont.continuousOn.continuousAt hIoo_nhds) hτ0 hy0 ?_
  · rw [symmTwoPopField_diag_eq_zero_iff_of_ne_one _ _ _ _ _ _ _ hd hy.2.ne]; exact Or.inr rfl
  · filter_upwards [nhdsWithin_le_nhds hIoo_nhds, self_mem_nhdsWithin] with v hv hv0
    refine ⟨heq_zero v hv, fun heq_diag ↦ hasymm v hv hv0 ?_⟩
    rw [congrFun heq_diag 0, congrFun heq_diag 1]

/-- Complete two-population bifurcation classification in the `(d₁ / d₂, h₁)` plane:
1. Parametric equivalence of the critical curve `S(d) = twoPopPitchforkCurve β γ d` with
   `d = (1 - 3 y + y^2) / y^2` and `β h₁ = γ / ((1 - 3 y + 4 y^2)(1 - y))` at
   `y = 2 / (3 + sqrt(5 + 4 d))`, and strict monotonicity of the parametric curve.
2. Strict lower bound `γ / β < twoPopPitchforkCurve β γ d` for all `0 < β, 0 < γ, 0 < d`.
3. Complete three-regime classification for `0 < γ, 0 < β, 0 < d₁, 0 < d₂`:
   - `h₁ < γ / β`: forward symmetric bifurcation diagram and zero pitchfork points (`f(y) > 0`
     on `[0, 1]`).
   - `γ / β < h₁ < S(d₁ / d₂)`: backward symmetric bifurcation diagram and zero pitchfork points
     (`f(y) > 0` on `[0, 1]`).
   - `S(d₁ / d₂) < h₁`: backward symmetric bifurcation diagram and exactly two pitchfork points
     `0 < y_p₁ < y_t < y_p₂ < 1` in `[0, 1]`, with `f'(y_p₁) < 0 < f'(y_p₂)`, `τ(y_p₁) > 0`, and
     `τ(y_p₂) > 0 ↔ h₁ < 4 γ / β`.
4. Existence of a smooth 2D bifurcating curve of asymmetric equilibria at every simple transverse
   pitchfork root `y_p ∈ (0, 1)`. -/
theorem theo_two_pop_bif (d₁ d₂ h₁ γ β : ℝ) :
    (0 < β → 0 < γ →
      (∀ d > (0 : ℝ), let y_t := 2 / (3 + Real.sqrt (5 + 4 * d))
        y_t ∈ Ioo (0 : ℝ) ((3 - Real.sqrt 5) / 2) ∧ d = (1 - 3 * y_t + y_t ^ 2) / y_t ^ 2 ∧
        β * twoPopPitchforkCurve β γ d = γ / ((1 - 3 * y_t + 4 * y_t ^ 2) * (1 - y_t))) ∧
      StrictAntiOn (fun y : ℝ ↦ (1 - 3 * y + y ^ 2) / y ^ 2)
        (Ioo (0 : ℝ) ((3 - Real.sqrt 5) / 2)) ∧
      StrictMonoOn (fun y : ℝ ↦ γ / ((1 - 3 * y + 4 * y ^ 2) * (1 - y)))
        (Ioo (0 : ℝ) ((3 - Real.sqrt 5) / 2)) ∧
      StrictAntiOn (twoPopPitchforkCurve β γ) (Ioi (0 : ℝ))) ∧
    (∀ d > (0 : ℝ), 0 < β → 0 < γ → γ / β < twoPopPitchforkCurve β γ d) ∧
    (0 < γ → 0 < β → 0 < d₁ → 0 < d₂ →
      (h₁ < γ / β →
        (∀ τ ∈ Ico (0 : ℝ) (γ / (d₁ + d₂)),
          ODE.IsLocallyAsymptoticallyStable (symmTwoPopField d₁ d₂ h₁ γ β τ) 0 ∧
          ∀ y ∈ Ico (0 : ℝ) 1, symmTwoPopField d₁ d₂ h₁ γ β τ (fun _ ↦ y) = 0 → y = 0) ∧
        (∀ τ > γ / (d₁ + d₂),
          ¬ ODE.IsLyapunovStable (symmTwoPopField d₁ d₂ h₁ γ β τ) 0 ∧
          ∃! yStar ∈ Ioo (0 : ℝ) 1, symmTwoPopField d₁ d₂ h₁ γ β τ (fun _ ↦ yStar) = 0 ∧
            ODE.IsLocallyAsymptoticallyStable (symmTwoPopField d₁ d₂ h₁ γ β τ)
              (fun _ ↦ yStar)) ∧
        ∀ y ∈ Icc (0 : ℝ) 1, 0 < pitchforkPoly d₁ d₂ h₁ γ β y) ∧
      (γ / β < h₁ → h₁ < twoPopPitchforkCurve β γ (d₁ / d₂) →
        (let yStar := 1 - Real.sqrt (γ / (β * h₁))
         let τStar := (2 * Real.sqrt (γ * (β * h₁)) - β * h₁) / (d₁ + d₂)
         yStar ∈ Ioo (0 : ℝ) 1 ∧ τStar < γ / (d₁ + d₂) ∧
         symmTwoPopField d₁ d₂ h₁ γ β τStar (fun _ ↦ yStar) = 0 ∧
         (∀ y ∈ Ioo (0 : ℝ) yStar,
           symmTwoPopField d₁ d₂ h₁ γ β (symmBranchTau d₁ d₂ h₁ γ β y) (fun _ ↦ y) = 0 ∧
           ¬ ODE.IsLyapunovStable (symmTwoPopField d₁ d₂ h₁ γ β (symmBranchTau d₁ d₂ h₁ γ β y))
             (fun _ ↦ y)) ∧
         (∀ y ∈ Ioo yStar 1,
           symmTwoPopField d₁ d₂ h₁ γ β (symmBranchTau d₁ d₂ h₁ γ β y) (fun _ ↦ y) = 0 ∧
           (0 ≤ symmBranchTau d₁ d₂ h₁ γ β y →
             ODE.IsLocallyAsymptoticallyStable
               (symmTwoPopField d₁ d₂ h₁ γ β (symmBranchTau d₁ d₂ h₁ γ β y)) (fun _ ↦ y))) ∧
         ∀ τ ∈ Ioo (max 0 τStar) (γ / (d₁ + d₂)),
           ∃ yLow ∈ Ioo (0 : ℝ) yStar, ∃ yHigh ∈ Ioo yStar 1,
             {y ∈ Ico (0 : ℝ) 1 | symmTwoPopField d₁ d₂ h₁ γ β τ (fun _ ↦ y) = 0} =
               {0, yLow, yHigh} ∧
             ODE.IsLocallyAsymptoticallyStable (symmTwoPopField d₁ d₂ h₁ γ β τ) 0 ∧
             ¬ ODE.IsLyapunovStable (symmTwoPopField d₁ d₂ h₁ γ β τ) (fun _ ↦ yLow) ∧
             ODE.IsLocallyAsymptoticallyStable (symmTwoPopField d₁ d₂ h₁ γ β τ) (fun _ ↦ yHigh)) ∧
        ∀ y ∈ Icc (0 : ℝ) 1, 0 < pitchforkPoly d₁ d₂ h₁ γ β y) ∧
      (twoPopPitchforkCurve β γ (d₁ / d₂) < h₁ →
        (let yStar := 1 - Real.sqrt (γ / (β * h₁))
         let τStar := (2 * Real.sqrt (γ * (β * h₁)) - β * h₁) / (d₁ + d₂)
         yStar ∈ Ioo (0 : ℝ) 1 ∧ τStar < γ / (d₁ + d₂) ∧
         symmTwoPopField d₁ d₂ h₁ γ β τStar (fun _ ↦ yStar) = 0 ∧
         (∀ y ∈ Ioo (0 : ℝ) yStar,
           symmTwoPopField d₁ d₂ h₁ γ β (symmBranchTau d₁ d₂ h₁ γ β y) (fun _ ↦ y) = 0 ∧
           ¬ ODE.IsLyapunovStable (symmTwoPopField d₁ d₂ h₁ γ β (symmBranchTau d₁ d₂ h₁ γ β y))
             (fun _ ↦ y)) ∧
         (∀ y ∈ Ioo yStar 1,
           symmTwoPopField d₁ d₂ h₁ γ β (symmBranchTau d₁ d₂ h₁ γ β y) (fun _ ↦ y) = 0 ∧
           (0 ≤ symmBranchTau d₁ d₂ h₁ γ β y →
             ODE.IsLocallyAsymptoticallyStable
               (symmTwoPopField d₁ d₂ h₁ γ β (symmBranchTau d₁ d₂ h₁ γ β y)) (fun _ ↦ y))) ∧
         ∀ τ ∈ Ioo (max 0 τStar) (γ / (d₁ + d₂)),
           ∃ yLow ∈ Ioo (0 : ℝ) yStar, ∃ yHigh ∈ Ioo yStar 1,
             {y ∈ Ico (0 : ℝ) 1 | symmTwoPopField d₁ d₂ h₁ γ β τ (fun _ ↦ y) = 0} =
               {0, yLow, yHigh} ∧
             ODE.IsLocallyAsymptoticallyStable (symmTwoPopField d₁ d₂ h₁ γ β τ) 0 ∧
             ¬ ODE.IsLyapunovStable (symmTwoPopField d₁ d₂ h₁ γ β τ) (fun _ ↦ yLow) ∧
             ODE.IsLocallyAsymptoticallyStable (symmTwoPopField d₁ d₂ h₁ γ β τ) (fun _ ↦ yHigh)) ∧
        let y_t := 2 / (3 + Real.sqrt (5 + 4 * (d₁ / d₂)))
        ∃ y_p₁ ∈ Ioo (0 : ℝ) y_t, ∃ y_p₂ ∈ Ioo y_t 1,
          {y ∈ Icc (0 : ℝ) 1 | pitchforkPoly d₁ d₂ h₁ γ β y = 0} = {y_p₁, y_p₂} ∧
          deriv (pitchforkPoly d₁ d₂ h₁ γ β) y_p₁ < 0 ∧
          0 < deriv (pitchforkPoly d₁ d₂ h₁ γ β) y_p₂ ∧
          0 < symmBranchTau d₁ d₂ h₁ γ β y_p₁ ∧
          (0 < symmBranchTau d₁ d₂ h₁ γ β y_p₂ ↔ h₁ < 4 * γ / β)) ∧
      (∀ y_p ∈ Ioo (0 : ℝ) 1,
        pitchforkPoly d₁ d₂ h₁ γ β y_p = 0 → deriv (pitchforkPoly d₁ d₂ h₁ γ β) y_p ≠ 0 →
        ∃ ε > (0 : ℝ), ∃ τBranch : ℝ → ℝ, ∃ yBranch : ℝ → Fin 2 → ℝ,
          ContDiffOn ℝ (⊤ : ℕ∞) τBranch (Ioo (-ε) ε) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) yBranch (Ioo (-ε) ε) ∧
          yBranch 0 = (fun _ ↦ y_p) ∧ τBranch 0 = symmBranchTau d₁ d₂ h₁ γ β y_p ∧
          (∀ v ∈ Ioo (-ε) ε, v ≠ 0 → yBranch v 0 ≠ yBranch v 1) ∧
          (∀ v ∈ Ioo (-ε) ε, symmTwoPopField d₁ d₂ h₁ γ β (τBranch v) (yBranch v) = 0) ∧
          (∀ v ∈ Ioo (-ε) ε, τBranch (-v) = τBranch v) ∧
          Bifurcation.IsBifurcationPointAlong
            (fun p : ℝ × (Fin 2 → ℝ) ↦ symmTwoPopField d₁ d₂ h₁ γ β p.1 p.2)
            (fun _ ↦ fun _ ↦ y_p) (symmBranchTau d₁ d₂ h₁ γ β y_p))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hβ hγ
    obtain ⟨h1, h2, h3⟩ := twoPopPitchforkCurve_parametric_strictMono β γ hβ hγ
    exact ⟨fun d hd ↦ twoPopPitchforkCurve_parametric_eq β γ d hβ.ne' hd, h1, h2, h3⟩
  · exact fun d hd hβ hγ ↦ gamma_div_beta_lt_twoPopPitchforkCurve β γ d hβ hγ hd
  · intro hγ hβ hd₁ hd₂
    have hd_sum : 0 < d₁ + d₂ := by linarith
    have hcurve_gt := gamma_div_beta_lt_twoPopPitchforkCurve β γ (d₁ / d₂) hβ hγ (div_pos hd₁ hd₂)
    obtain ⟨-, hdiag_fwd, hdiag_bwd⟩ := theo_symm_diagonal_bifurcation d₁ d₂ h₁ γ β
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hlt
      obtain ⟨hf1, hf2⟩ :=
        hdiag_fwd hγ hd_sum hd₂.le (by rw [mul_comm]; exact (lt_div_iff₀ hβ).mp hlt)
      exact ⟨hf1, hf2, pitchforkPoly_pos_of_lt_curve d₁ d₂ h₁ γ β hγ hβ hd₁ hd₂
        (hlt.trans hcurve_gt)⟩
    · intro hgt hlt
      exact ⟨hdiag_bwd hγ (by rw [mul_comm]; exact (div_lt_iff₀ hβ).mp hgt) hd_sum hd₂.le,
        pitchforkPoly_pos_of_lt_curve d₁ d₂ h₁ γ β hγ hβ hd₁ hd₂ hlt⟩
    · intro hgt
      have hβh : γ < β * h₁ := by rw [mul_comm]; exact (div_lt_iff₀ hβ).mp (hcurve_gt.trans hgt)
      exact ⟨hdiag_bwd hγ hβh hd_sum hd₂.le,
        pitchforkPoly_two_roots_of_curve_lt d₁ d₂ h₁ γ β hγ hβ hd₁ hd₂ hgt⟩
    · intro y_p hy_p hroot hsimple
      exact exists_asymmetric_pitchfork_branch d₁ d₂ h₁ γ β y_p hd_sum.ne' hy_p hroot hsimple

/-- Subcriticality and 2D instability of all pitchfork-emerging equilibria:
1. At any symmetric point `(y, y)` with `y < 1`, `0 < τ`, `0 < d₂` where
   `symmTransEigenval d₁ d₂ h₁ γ β τ y = 0`, the parallel eigenvalue satisfies
   `symmParEigenval d₁ d₂ h₁ γ β τ y = 2 * τ * d₂ * (1 - y) > 0`, the Jacobian trace equals
   `2 * τ * d₂ * (1 - y) > 0`, and if `(y, y)` is an equilibrium it is neither Lyapunov stable
   nor locally asymptotically stable in 2D.
2. At any transverse bifurcation point `(τ_p, (y_p, y_p))` with `y_p < 1`, `0 < τ_p`, `0 < d₂`
   and `symmTransEigenval d₁ d₂ h₁ γ β τ_p y_p = 0`, there exists an open neighborhood `W` of
   `(τ_p, (y_p, y_p))` in `ℝ × (Fin 2 → ℝ)` such that every equilibrium `(τ, y) ∈ W` (symmetric or
   asymmetric, including all points on any continuous bifurcating asymmetric branch near `v = 0`)
   fails both `ODE.IsLyapunovStable` and `ODE.IsLocallyAsymptoticallyStable`. -/
theorem prop_asymmetric_subcritical_unstable (d₁ d₂ h₁ γ β : ℝ) :
    (∀ τ y : ℝ, y < 1 → 0 < τ → 0 < d₂ →
      symmTransEigenval d₁ d₂ h₁ γ β τ y = 0 →
      symmParEigenval d₁ d₂ h₁ γ β τ y = 2 * τ * d₂ * (1 - y) ∧
      0 < symmParEigenval d₁ d₂ h₁ γ β τ y ∧
      (twoPopJacobian d₁ d₂ d₂ d₁ h₁ h₁ γ β τ (fun _ ↦ y)).trace = 2 * τ * d₂ * (1 - y) ∧
      0 < (twoPopJacobian d₁ d₂ d₂ d₁ h₁ h₁ γ β τ (fun _ ↦ y)).trace ∧
      (symmTwoPopField d₁ d₂ h₁ γ β τ (fun _ ↦ y) = 0 →
        ¬ ODE.IsLyapunovStable (symmTwoPopField d₁ d₂ h₁ γ β τ) (fun _ ↦ y) ∧
        ¬ ODE.IsLocallyAsymptoticallyStable (symmTwoPopField d₁ d₂ h₁ γ β τ) (fun _ ↦ y))) ∧
    (∀ τ_p y_p : ℝ, y_p < 1 → 0 < τ_p → 0 < d₂ →
      symmTransEigenval d₁ d₂ h₁ γ β τ_p y_p = 0 →
      ∃ W : Set (ℝ × (Fin 2 → ℝ)), IsOpen W ∧ (τ_p, (fun _ : Fin 2 ↦ y_p)) ∈ W ∧
        (∀ p ∈ W, symmTwoPopField d₁ d₂ h₁ γ β p.1 p.2 = 0 →
          ¬ ODE.IsLyapunovStable (symmTwoPopField d₁ d₂ h₁ γ β p.1) p.2 ∧
          ¬ ODE.IsLocallyAsymptoticallyStable (symmTwoPopField d₁ d₂ h₁ γ β p.1) p.2) ∧
        (∀ {ε : ℝ} {τBranch : ℝ → ℝ} {yBranch : ℝ → Fin 2 → ℝ},
          0 < ε → ContinuousAt τBranch 0 → ContinuousAt yBranch 0 →
          τBranch 0 = τ_p → yBranch 0 = (fun _ ↦ y_p) →
          (∀ v ∈ Ioo (-ε) ε, symmTwoPopField d₁ d₂ h₁ γ β (τBranch v) (yBranch v) = 0) →
          ∃ δ ∈ Ioo (0 : ℝ) ε, ∀ v ∈ Ioo (-δ) δ,
            ¬ ODE.IsLyapunovStable (symmTwoPopField d₁ d₂ h₁ γ β (τBranch v)) (yBranch v) ∧
            ¬ ODE.IsLocallyAsymptoticallyStable
              (symmTwoPopField d₁ d₂ h₁ γ β (τBranch v)) (yBranch v))) := by
  have hpoint : ∀ τ y : ℝ, y < 1 → 0 < τ → 0 < d₂ →
      symmTransEigenval d₁ d₂ h₁ γ β τ y = 0 →
      symmParEigenval d₁ d₂ h₁ γ β τ y = 2 * τ * d₂ * (1 - y) ∧
      0 < symmParEigenval d₁ d₂ h₁ γ β τ y ∧
      (twoPopJacobian d₁ d₂ d₂ d₁ h₁ h₁ γ β τ (fun _ ↦ y)).trace = 2 * τ * d₂ * (1 - y) ∧
      0 < (twoPopJacobian d₁ d₂ d₂ d₁ h₁ h₁ γ β τ (fun _ ↦ y)).trace ∧
      (symmTwoPopField d₁ d₂ h₁ γ β τ (fun _ ↦ y) = 0 →
        ¬ ODE.IsLyapunovStable (symmTwoPopField d₁ d₂ h₁ γ β τ) (fun _ ↦ y) ∧
        ¬ ODE.IsLocallyAsymptoticallyStable (symmTwoPopField d₁ d₂ h₁ γ β τ) (fun _ ↦ y)) := by
    intro τ y hy1 hτ hd₂ htrans
    have hsub := symmParEigenval_sub_symmTransEigenval d₁ d₂ h₁ γ β τ y
    have hpar_eq : symmParEigenval d₁ d₂ h₁ γ β τ y = 2 * τ * d₂ * (1 - y) := by linarith
    have hpar_pos : 0 < symmParEigenval d₁ d₂ h₁ γ β τ y :=
      hpar_eq ▸ mul_pos (mul_pos (mul_pos zero_lt_two hτ) hd₂) (sub_pos.mpr hy1)
    have htr_eq : (twoPopJacobian d₁ d₂ d₂ d₁ h₁ h₁ γ β τ (fun _ ↦ y)).trace =
        2 * τ * d₂ * (1 - y) := by
      rw [Matrix.trace_fin_two]; simp only [twoPopJacobian_apply, ↓reduceIte, one_ne_zero]
      simp only [symmTransEigenval_apply] at htrans; linarith
    exact ⟨hpar_eq, hpar_pos, htr_eq, htr_eq ▸ hpar_eq ▸ hpar_pos, fun heq ↦
      ⟨symmTwoPopField_diag_not_isLyapunovStable_of_par_pos d₁ d₂ h₁ γ β τ y heq hpar_pos,
       symmTwoPopField_diag_not_isLocallyAsymptoticallyStable_of_par_pos
         d₁ d₂ h₁ γ β τ y heq hpar_pos⟩⟩
  refine ⟨hpoint, ?_⟩
  intro τ_p y_p hy_p1 hτ_p hd₂ htrans
  obtain ⟨-, -, -, htr_pos, _⟩ := hpoint τ_p y_p hy_p1 hτ_p hd₂ htrans
  let trFn : ℝ × (Fin 2 → ℝ) → ℝ :=
    fun p ↦ (twoPopJacobian d₁ d₂ d₂ d₁ h₁ h₁ γ β p.1 p.2).trace
  have htr_cont : Continuous trFn := by
    simp only [trFn, Matrix.trace_fin_two, twoPopJacobian_apply, ↓reduceIte, one_ne_zero]
    have hτc : Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ p.1) := continuous_fst
    have h0c : Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 0) :=
      (continuous_apply 0).comp continuous_snd
    have h1c : Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 1) :=
      (continuous_apply 1).comp continuous_snd
    fun_prop
  set W : Set (ℝ × (Fin 2 → ℝ)) := trFn ⁻¹' Ioi 0
  have hW_open : IsOpen W := isOpen_Ioi.preimage htr_cont
  have hW_unstab : ∀ p ∈ W, symmTwoPopField d₁ d₂ h₁ γ β p.1 p.2 = 0 →
      ¬ ODE.IsLyapunovStable (symmTwoPopField d₁ d₂ h₁ γ β p.1) p.2 ∧
      ¬ ODE.IsLocallyAsymptoticallyStable (symmTwoPopField d₁ d₂ h₁ γ β p.1) p.2 := by
    intro ⟨τ, y⟩ hp heq
    have hfc := (contDiff_twoPopField d₁ d₂ d₂ d₁ h₁ h₁ γ β τ 1).contDiffAt (x := y)
    have hf' := hasFDerivAt_twoPopField d₁ d₂ d₂ d₁ h₁ h₁ γ β τ y
    exact ⟨planar_not_isLyapunovStable_of_trace_pos_or_det_neg heq hfc hf' (Or.inl hp),
      planar_not_isLocallyAsymptoticallyStable_of_trace_pos_or_det_neg heq hfc hf' (Or.inl hp)⟩
  refine ⟨W, hW_open, htr_pos, hW_unstab, ?_⟩
  intro ε τBranch yBranch hε hτ_cont hy_cont hτ0 hy0 heq_branch
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.mp
    ((hτ_cont.prodMk hy_cont).preimage_mem_nhds (hW_open.mem_nhds (by rwa [hτ0, hy0])))
  refine ⟨min (ε / 2) δ₀, ⟨lt_min (half_pos hε) hδ₀,
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)⟩, fun v hv ↦ ?_⟩
  exact hW_unstab (τBranch v, yBranch v)
    (hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
               exact ⟨by linarith [hv.1, min_le_right (ε / 2) δ₀],
                 by linarith [hv.2, min_le_right (ε / 2) δ₀]⟩))
    (heq_branch v ⟨by linarith [hv.1, min_le_left (ε / 2) δ₀],
      by linarith [hv.2, min_le_left (ε / 2) δ₀]⟩)

end AsymmetricBranchAndProposition43

end Papers.arxiv_2410_15330

end
