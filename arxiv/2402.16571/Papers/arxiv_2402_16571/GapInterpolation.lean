module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Dahinden, Liang Jin, "On the causal
   discontinuity of Morse spacetimes", arXiv:2402.16571, https://arxiv.org/abs/2402.16571v1, DOI:
   https://doi.org/10.4310/ATMP.250611221012. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16571.HorizontalBarrier
public import PaperLib.Analysis.ODE.SqrtDrift

/-!
# `lem:FloatAway`, Box Transversality, and Gap Interpolation (`lem:BreachTheGap`)

Formalizes the square-root drift detachment lemma (`lem:FloatAway`, ll. 920--936), the uniform
box transversality bound `(1 / 25) b ≤ ∂_x(Δ / A²)` (ll. 980--1008), and the smooth
gap-breaching interpolation barrier (`lem:BreachTheGap`, ll. 904--1014) of
`main.tex` (`arXiv:2402.16571v1`).

## Main declarations

* `Papers.arxiv_2402_16571.lem_FloatAway`
* `Papers.arxiv_2402_16571.horiz_transversality_ge_eight`
* `Papers.arxiv_2402_16571.horiz_transversality_large_b`
* `Papers.arxiv_2402_16571.lem_BreachTheGap`
-/

@[expose] public section

noncomputable section

open Filter Function Metric Real Set Topology
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2402_16571

private theorem sqrt2_bounds_gi :
    (1414 : ℝ) / 1000 < Real.sqrt 2 ∧ Real.sqrt 2 < 1415 / 1000 :=
  ⟨lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) (by rw [Real.sq_sqrt zero_le_two]; norm_num),
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [Real.sq_sqrt zero_le_two]; norm_num)⟩

private theorem quartic_t_bounds_gi {t : ℝ} (ht : |t| ≤ Real.sqrt 2 - 1) :
    0 ≤ t ^ 4 - 6 * t ^ 2 + 1 := by
  have hfac : t ^ 4 - 6 * t ^ 2 + 1 =
      (t ^ 2 - (Real.sqrt 2 - 1) ^ 2) * (t ^ 2 - (Real.sqrt 2 + 1) ^ 2) := by
    calc t ^ 4 - 6 * t ^ 2 + 1
        = t ^ 4 - (2 * Real.sqrt 2 ^ 2 + 2) * t ^ 2 + (Real.sqrt 2 ^ 2 - 1) ^ 2 := by
          rw [Real.sq_sqrt zero_le_two]; ring
      _ = (t ^ 2 - (Real.sqrt 2 - 1) ^ 2) * (t ^ 2 - (Real.sqrt 2 + 1) ^ 2) := by ring
  obtain ⟨hs1, _⟩ := sqrt2_bounds_gi
  have ht2 : t ^ 2 ≤ (Real.sqrt 2 - 1) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hlt : (Real.sqrt 2 - 1) ^ 2 < (Real.sqrt 2 + 1) ^ 2 := by nlinarith
  rw [hfac]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-! ### 1. `lem:FloatAway` and Box Transversality -/

/-- Square-root drift detachment lemma `lem:FloatAway` (`main.tex`, ll. 920--936). -/
theorem lem_FloatAway {V : ℝ → ℝ → ℝ} (T : ℝ) {c C : ℝ} (hc : 0 < c) (hC : c ≤ C)
    (hV_lip : ∀ x > 0, ∀ t : ℝ, ∃ U ∈ 𝓝 (x, t), ∃ L : ℝ≥0, LipschitzOnWith L (uncurry V) U)
    (hV0 : ∀ t, V 0 t = 0)
    (hV_bound : ∀ x ≥ 0, ∀ t, c * Real.sqrt x ≤ V x t ∧ V x t ≤ C * Real.sqrt x) :
    ∃ X : ℝ → ℝ, (∀ t, 0 ≤ X t) ∧ (∀ t ≤ T, X t = 0) ∧
      (∀ t, HasDerivAt X (V (X t) t) t) ∧
      (∀ t ≥ T, (1 / 4 : ℝ) * c ^ 2 * (t - T) ^ 2 ≤ X t ∧
        X t ≤ (1 / 4 : ℝ) * C ^ 2 * (t - T) ^ 2) :=
  ODE.exists_drift_sol_of_sqrt_bound_of_lipschitz T hc hC hV_lip hV0 hV_bound

/-- Uniform box transversality bound `(1 / 25) b ≤ ∂_x(Δ / A²)` for all `b ≥ 8`,
`t ∈ [-1 / 10, 0]`, and `x ∈ [3 / (4 b), 3 / (2 b)]` (`main.tex`, ll. 980--1008). -/
theorem horiz_transversality_ge_eight {b t x : ℝ} (hb : 8 ≤ b) (ht : t ∈ Icc (-1 / 10) 0)
    (hx : x ∈ Icc (3 / (4 * b)) (3 / (2 * b))) :
    (1 / 25 : ℝ) * b ≤ deriv (fun y ↦ horizQuadDelta b t y / horizQuadA b t y ^ 2) x := by
  have hb0 : 0 < b := by linarith
  set X := b * x
  have hX_lo : 3 / 4 ≤ X := by
    dsimp only [X]; have := mul_le_mul_of_nonneg_left hx.1 hb0.le
    field_simp [hb0.ne'] at this; linarith
  have hX_hi : X ≤ 3 / 2 := by
    dsimp only [X]; have := mul_le_mul_of_nonneg_left hx.2 hb0.le
    field_simp [hb0.ne'] at this; linarith
  have hx_eq : x = X / b := by dsimp only [X]; field_simp [hb0.ne']
  have ht2_hi : t ^ 2 ≤ 1 / 100 := by nlinarith [ht.1, ht.2]
  have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
  set A₀ := horizQuadA b t x
  have hA_eq : A₀ = -(X ^ 2 * (1 + t ^ 2) + 1 - 6 * t ^ 2 + t ^ 4) := by
    dsimp only [A₀]; rw [horizQuadA_def, horizG_def, hx_eq]; field_simp [hb0.ne']; ring
  have hA_neg : A₀ < 0 := by rw [hA_eq]; nlinarith [sq_nonneg (t ^ 2)]
  have hA_lo : -4 ≤ A₀ := by
    rw [hA_eq]; have : X ^ 2 ≤ 9 / 4 := by nlinarith
    have : t ^ 4 ≤ 1 / 10000 := by nlinarith
    nlinarith
  have hdG : HasDerivAt (horizG b t) (2 * b ^ 2 * x) x :=
    (((hasDerivAt_pow 2 x).const_mul (b ^ 2)).const_add (t ^ 2 + 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by rw [horizG_def]; ring) |>.congr_deriv (by ring)
  have hdA : HasDerivAt (horizQuadA b t) (-(1 + t ^ 2) * (2 * b ^ 2 * x)) x :=
    ((hdG.const_mul (1 + t ^ 2)).const_sub (8 * t ^ 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ horizQuadA_def b t y) |>.congr_deriv (by ring)
  set Qy : ℝ → ℝ := fun y ↦ y ^ 4 * b ^ 2 - y ^ 2 * ((b ^ 2 - 4 * b + 1) * (1 + t ^ 2) + 8 * b) +
    (t ^ 4 - 6 * t ^ 2 + 1)
  have hdQ : HasDerivAt Qy (4 * x ^ 3 * b ^ 2 -
      2 * x * ((b ^ 2 - 4 * b + 1) * (1 + t ^ 2) + 8 * b)) x :=
    ((((hasDerivAt_pow 4 x).mul_const (b ^ 2)).sub ((hasDerivAt_pow 2 x).mul_const
      ((b ^ 2 - 4 * b + 1) * (1 + t ^ 2) + 8 * b))).add_const
      (t ^ 4 - 6 * t ^ 2 + 1)).congr_deriv (by ring)
  set dΔ := -(2 * b ^ 2 * x) * Qy x - horizG b t x *
    (4 * x ^ 3 * b ^ 2 - 2 * x * ((b ^ 2 - 4 * b + 1) * (1 + t ^ 2) + 8 * b))
  have hdΔ : HasDerivAt (horizQuadDelta b t) dΔ x :=
    ((hdG.mul hdQ).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        change horizQuadDelta b t y = -(horizG b t y * Qy y); rw [horizQuadDelta_eq]; ring)
      |>.congr_deriv (by dsimp only [dΔ]; ring)
  have hdA2 : HasDerivAt (fun y ↦ horizQuadA b t y ^ 2)
      (2 * A₀ * (-(1 + t ^ 2) * (2 * b ^ 2 * x))) x :=
    (hdA.fun_pow 2).congr_deriv (by dsimp only [A₀]; ring)
  have hd_quot : HasDerivAt (fun y ↦ horizQuadDelta b t y / horizQuadA b t y ^ 2)
      ((A₀ * dΔ - 2 * horizQuadDelta b t x * (-(1 + t ^ 2) * (2 * b ^ 2 * x))) / A₀ ^ 3) x := by
    refine (hdΔ.div hdA2 (pow_ne_zero 2 hA_neg.ne)).congr_deriv ?_
    dsimp only [A₀]
    rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hA_neg.ne)) (pow_ne_zero 3 hA_neg.ne)]
    ring
  rw [hd_quot.deriv]
  have hA3_neg : A₀ ^ 3 < 0 := Odd.pow_neg (by decide) hA_neg
  have hA3_lo : -64 ≤ A₀ ^ 3 := by
    have hnegA : (-A₀) ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    linarith
  rw [le_div_iff_of_neg hA3_neg]
  set N := -(A₀ * dΔ - 2 * horizQuadDelta b t x * (-(1 + t ^ 2) * (2 * b ^ 2 * x)))
  suffices hN : (64 / 25 : ℝ) * b ≤ N by nlinarith only [hA3_lo, hA3_neg, hN, hb0]
  have hN_eq : b * N = 4 * X * b ^ 2 *
        (X ^ 2 * (1 - 9 * t ^ 2 - 9 * t ^ 4 + t ^ 6) + (1 - 34 * t ^ 4 + t ^ 8)) +
      8 * X * b * (1 - t ^ 2) *
        (X ^ 2 * (1 - 14 * t ^ 2 + t ^ 4) + (1 - 5 * t ^ 2 - 5 * t ^ 4 + t ^ 6)) +
      2 * X * (-X ^ 6 * (1 + t ^ 2) - 3 * X ^ 4 * (1 - 6 * t ^ 2 + t ^ 4) -
        X ^ 2 * (1 + 3 * t ^ 2 + 3 * t ^ 4 + t ^ 6) +
        (1 - 4 * t ^ 2 - 10 * t ^ 4 - 4 * t ^ 6 + t ^ 8)) := by
    dsimp only [N, dΔ, Qy, A₀]; rw [horizQuadDelta_eq, horizQuadA_def, horizG_def, hx_eq]
    field_simp [hb0.ne']; ring
  have hX2_lo : 9 / 16 ≤ X ^ 2 := by nlinarith only [hX_lo]
  have hX2_hi : X ^ 2 ≤ 9 / 4 := by nlinarith only [hX_hi, hX_lo]
  have hX4_hi : X ^ 4 ≤ 81 / 16 := by nlinarith only [hX2_hi, sq_nonneg X]
  have hX6_hi : X ^ 6 ≤ 729 / 64 := by
    calc X ^ 6 = (X ^ 2) ^ 3 := by ring
      _ ≤ (9 / 4) ^ 3 := pow_le_pow_left₀ (sq_nonneg X) hX2_hi 3
      _ = 729 / 64 := by norm_num
  have ht4_hi : t ^ 4 ≤ 1 / 10000 := by nlinarith only [ht2_hi, ht2_nn]
  have ht6_hi : t ^ 6 ≤ 1 / 1000000 := by nlinarith only [ht4_hi, ht2_hi, ht2_nn]
  have ht8_nn : 0 ≤ t ^ 8 := by positivity
  have hterm1 : (44 / 10 : ℝ) * b ^ 2 ≤
      4 * X * b ^ 2 * (X ^ 2 * (1 - 9 * t ^ 2 - 9 * t ^ 4 + t ^ 6) + (1 - 34 * t ^ 4 + t ^ 8)) := by
    have h1 : 9 / 10 ≤ 1 - 9 * t ^ 2 - 9 * t ^ 4 + t ^ 6 := by
      linarith only [ht2_hi, ht4_hi, pow_nonneg ht2_nn 3]
    have h2 : 99 / 100 ≤ 1 - 34 * t ^ 4 + t ^ 8 := by linarith only [ht4_hi, ht8_nn]
    set P₁ := X ^ 2 * (1 - 9 * t ^ 2 - 9 * t ^ 4 + t ^ 6) + (1 - 34 * t ^ 4 + t ^ 8)
    have h3 : (239 / 160 : ℝ) ≤ P₁ := by
      have hm := mul_le_mul_of_nonneg_left h1 (sq_nonneg X)
      have hn : 9 / 10 * (9 / 16) ≤ 9 / 10 * X ^ 2 := by linarith only [hX2_lo]
      dsimp only [P₁]; linarith only [h2, hm, hn]
    have h4 : (44 / 10 : ℝ) ≤ 4 * X * P₁ := by nlinarith only [h3, hX_lo]
    exact (mul_le_mul_of_nonneg_right h4 (sq_nonneg b)).trans_eq (by ring)
  have hterm2 : 0 ≤ 8 * X * b * (1 - t ^ 2) *
      (X ^ 2 * (1 - 14 * t ^ 2 + t ^ 4) + (1 - 5 * t ^ 2 - 5 * t ^ 4 + t ^ 6)) := by
    have h2 : 0 ≤ 1 - 14 * t ^ 2 + t ^ 4 := by nlinarith only [ht2_hi, ht2_nn]
    have h3 : 0 ≤ 1 - 5 * t ^ 2 - 5 * t ^ 4 + t ^ 6 := by
      linarith only [ht2_hi, ht4_hi, pow_nonneg ht2_nn 3]
    exact mul_nonneg (mul_nonneg (by nlinarith only [hX_lo, hb0]) (by linarith only [ht2_hi]))
      (add_nonneg (mul_nonneg (sq_nonneg X) h2) h3)
  have hterm3 : -90 ≤ 2 * X * (-X ^ 6 * (1 + t ^ 2) - 3 * X ^ 4 * (1 - 6 * t ^ 2 + t ^ 4) -
      X ^ 2 * (1 + 3 * t ^ 2 + 3 * t ^ 4 + t ^ 6) +
      (1 - 4 * t ^ 2 - 10 * t ^ 4 - 4 * t ^ 6 + t ^ 8)) := by
    have h_p6 : -(729 / 64) * (101 / 100) ≤ -X ^ 6 * (1 + t ^ 2) := by
      have : X ^ 6 * (1 + t ^ 2) ≤ (729 / 64) * (101 / 100) := by
        nlinarith only [hX6_hi, ht2_hi, ht2_nn, show (0 : ℝ) ≤ X ^ 6 by positivity]
      linarith only [this]
    have h_p4 : -3 * (81 / 16) ≤ -3 * X ^ 4 * (1 - 6 * t ^ 2 + t ^ 4) := by
      have hqt_le : 1 - 6 * t ^ 2 + t ^ 4 ≤ 1 := by nlinarith only [ht2_hi, ht2_nn]
      have hqt_nn : 0 ≤ 1 - 6 * t ^ 2 + t ^ 4 := by
        linarith only [ht2_hi, ht4_hi, sq_nonneg (t ^ 2)]
      have : X ^ 4 * (1 - 6 * t ^ 2 + t ^ 4) ≤ 81 / 16 := by
        nlinarith only [hX4_hi, hqt_le, hqt_nn, show (0 : ℝ) ≤ X ^ 4 by positivity]
      linarith only [this]
    have h_p2 : -(9 / 4) * (11 / 10) ≤ -X ^ 2 * (1 + 3 * t ^ 2 + 3 * t ^ 4 + t ^ 6) := by
      have : X ^ 2 * (1 + 3 * t ^ 2 + 3 * t ^ 4 + t ^ 6) ≤ (9 / 4) * (11 / 10) := by
        nlinarith only [hX2_hi, ht2_hi, ht4_hi, ht6_hi, sq_nonneg X]
      linarith only [this]
    have h_p0 : 0 ≤ 1 - 4 * t ^ 2 - 10 * t ^ 4 - 4 * t ^ 6 + t ^ 8 := by
      linarith only [ht2_hi, ht4_hi, ht6_hi, ht8_nn]
    have h_in : -30 ≤ -X ^ 6 * (1 + t ^ 2) - 3 * X ^ 4 * (1 - 6 * t ^ 2 + t ^ 4) -
        X ^ 2 * (1 + 3 * t ^ 2 + 3 * t ^ 4 + t ^ 6) +
        (1 - 4 * t ^ 2 - 10 * t ^ 4 - 4 * t ^ 6 + t ^ 8) := by
      linarith only [h_p6, h_p4, h_p2, h_p0]
    nlinarith only [h_in, hX_lo, hX_hi]
  have hbN : (64 / 25 : ℝ) * b ^ 2 ≤ b * N := by
    rw [hN_eq]; nlinarith only [hterm1, hterm2, hterm3, hb, sq_nonneg (b - 8)]
  exact le_of_mul_le_mul_left (by nlinarith only [hbN]) hb0

/-- Asymptotic box transversality statement (`main.tex`, ll. 980--1008). -/
theorem horiz_transversality_large_b :
    ∃ b₀ : ℝ, ∀ b ≥ b₀, ∀ t ∈ Icc (-1 / 10) 0, ∀ x ∈ Icc (3 / (4 * b)) (3 / (2 * b)),
      (1 / 25 : ℝ) * b ≤ deriv (fun y ↦ horizQuadDelta b t y / horizQuadA b t y ^ 2) x :=
  ⟨8, fun _ hb _ ht _ hx ↦ horiz_transversality_ge_eight hb ht hx⟩

/-! ### 2. Smooth Interpolation Curve (`lem:BreachTheGap`, `subsec:interpolation`) -/

private theorem hasDerivAt_s_div_sqrt {K : ℝ} (hK : 0 < K) (t : ℝ) :
    let s := 10 * (t + 1 / 10)
    HasDerivAt (fun r ↦ (10 * (r + 1 / 10)) / Real.sqrt (1 + K * (10 * (r + 1 / 10)) ^ 2))
      (10 / (Real.sqrt (1 + K * s ^ 2)) ^ 3) t := by
  intro s
  have hpos : 0 < 1 + K * s ^ 2 := by positivity
  set R := Real.sqrt (1 + K * s ^ 2)
  have hR0 : R ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hR2 : R ^ 2 = 1 + K * s ^ 2 := Real.sq_sqrt hpos.le
  have hds : HasDerivAt (fun r : ℝ ↦ 10 * (r + 1 / 10)) 10 t :=
    ((hasDerivAt_id t).add_const (1 / 10 : ℝ)).const_mul (10 : ℝ) |>.congr_deriv (by simp)
  have hdin : HasDerivAt (fun r : ℝ ↦ 1 + K * (10 * (r + 1 / 10)) ^ 2) (20 * K * s) t :=
    (((hds.pow 2).const_mul K).const_add 1).congr_deriv (by dsimp only [s]; ring)
  refine (hds.div (hdin.sqrt hpos.ne') hR0).congr_deriv ?_
  change (10 * R - s * (20 * K * s / (2 * R))) / R ^ 2 = 10 / R ^ 3
  dsimp only [s] at hR2 ⊢; field_simp [hR0]; rw [hR2]; ring

private theorem breach_x0_bounds {b : ℝ} (hb1000 : 1000 ≤ b) :
    19 / 20 ≤ b * xPlusMinus b (-1 / 10) ∧ b * xPlusMinus b (-1 / 10) ≤ 97 / 100 := by
  have hb4 : 4 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have ha0 : |(-1 / 10 : ℝ)| ≤ Real.sqrt 2 - 1 := by norm_num; linarith [sqrt2_bounds_gi.1]
  refine ⟨?_, ?_⟩
  · have hden : 0 < (b ^ 2 - 4 * b + 1) * (1 + (-1 / 10 : ℝ) ^ 2) + 8 * b := by nlinarith
    have hsq_lo : (19 / (20 * b)) ^ 2 ≤
        (1 - 6 * (-1 / 10 : ℝ) ^ 2 + (-1 / 10 : ℝ) ^ 4) /
          ((b ^ 2 - 4 * b + 1) * (1 + (-1 / 10 : ℝ) ^ 2) + 8 * b) := by
      rw [div_pow, mul_pow, div_le_div_iff₀ (by positivity) hden]; nlinarith [sq_nonneg (b - 1000)]
    have hlt := (Real.sqrt_le_sqrt hsq_lo).trans (eq_BoxEstimate hb4 ha0)
    rw [Real.sqrt_sq (by positivity)] at hlt
    have hm := mul_le_mul_of_nonneg_left hlt hb0.le
    rwa [show b * (19 / (20 * b)) = 19 / 20 by field_simp [hb0.ne']] at hm
  · set φ₀ := (b ^ 2 - 4 * b + 1) * (1 + (-1 / 10 : ℝ) ^ 2) + 8 * b
    set ψ₀ := 4 * b ^ 2 * ((-1 / 10 : ℝ) ^ 4 - 6 * (-1 / 10 : ℝ) ^ 2 + 1)
    set R₀ := Real.sqrt (φ₀ ^ 2 - ψ₀)
    have hφ_ge : b ^ 2 ≤ φ₀ := by dsimp only [φ₀]; nlinarith
    have hψ_le : ψ₀ ≤ 4 * b ^ 2 := by dsimp only [ψ₀]; nlinarith
    have hφ2 : b ^ 4 ≤ φ₀ ^ 2 := by nlinarith [hb0, sq_nonneg b]
    have hrad0 : 0 < φ₀ ^ 2 - ψ₀ := by
      have h4b : 4 * b ^ 2 < b ^ 4 := by
        have h4 : (4 : ℝ) < b ^ 2 := by nlinarith [hb1000]
        nlinarith [h4, sq_pos_of_pos hb0]
      linarith only [hφ2, hψ_le, h4b]
    have hR0 : 0 < R₀ := Real.sqrt_pos.mpr hrad0
    have hR2 : R₀ ^ 2 = φ₀ ^ 2 - 4 * b ^ 2 * (9401 / 10000) := by
      rw [Real.sq_sqrt hrad0.le]; dsimp only [ψ₀]; norm_num
    have hR_ge : b ^ 2 ≤ R₀ :=
      le_of_pow_le_pow_left₀ two_ne_zero hR0.le (by rw [hR2]; dsimp only [φ₀]; nlinarith)
    have hsum : 0 < φ₀ + R₀ := by nlinarith [hb0, hφ_ge, hR_ge]
    have hx_eq : xPlusMinus b (-1 / 10) = Real.sqrt (φ₀ - R₀) / (Real.sqrt 2 * b) := by
      rw [xPlusMinus_def]
    have hx2_sq : xPlusMinus b (-1 / 10) ^ 2 = (φ₀ - R₀) / (2 * b ^ 2) := by
      have hdiff : 0 ≤ φ₀ - R₀ := by nlinarith
      rw [hx_eq, div_pow, mul_pow, Real.sq_sqrt hdiff, Real.sq_sqrt zero_le_two]
    have hprod : (φ₀ - R₀) * (φ₀ + R₀) = 4 * b ^ 2 * (9401 / 10000) := by linarith [hR2]
    have hsq2 : xPlusMinus b (-1 / 10) ^ 2 = 2 * (9401 / 10000) / (φ₀ + R₀) := by
      rw [hx2_sq, div_eq_div_iff (by positivity) hsum.ne']; linarith [hprod]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, hsq2, mul_div_assoc', div_le_iff₀ hsum]
    nlinarith

private theorem breach_region1 {b t x₀ v₀ A₀ B₀ V₁ γ_val v u w s : ℝ} (hb1000 : 1000 ≤ b)
    (ht : t ∈ Icc (-1 / 10) 0) (hs : s = 10 * (t + 1 / 10))
    (hs_u : s ≤ (30 / b) * u) (hu_pos : 0 < u) (hu_hi : u ≤ 3 / 4)
    (hA0_eq : A₀ = horizQuadA b (-1 / 10) x₀) (hB0_eq : B₀ = horizQuadB b (-1 / 10) x₀)
    (hv0_eq : v₀ = -B₀ / A₀) (hA0_neg : A₀ < 0) (hA0_lo : -19 / 10 ≤ A₀)
    (hV1_pos : 0 < V₁) (hV1_hi : V₁ ≤ 22 / 1000) (hV1_def : V₁ = (v₀ + 4 / b) / 10)
    (hx0_bd : 19 / 20 ≤ b * x₀ ∧ b * x₀ ≤ 97 / 100) (hρ0 : rhoOnConePoly b (-1 / 10) x₀ = 0)
    (hX_reg : 93 / 100 ≤ b * γ_val ∧ b * γ_val ≤ 135 / 100)
    (hX_lo : (43 / 250 : ℝ) * u ≤ b * γ_val - b * x₀)
    (hX_hi : b * γ_val - b * x₀ ≤ (501 / 1000 : ℝ) * u)
    (hv_eq : v = 40 * t / b + 10 * V₁ * w ^ 3) (hv_reg : 9 / 100 ≤ v ∧ v ≤ 11 / 50)
    (hw_pos : 0 < w) (hw_le : w ≤ 1) (hw2 : w ^ 2 = 1 / (1 + u ^ 2)) :
    0 ≤ horizQuadA b t γ_val * v ^ 2 + 2 * horizQuadB b t γ_val * v + horizQuadC b t γ_val := by
  have hb0 : 0 < b := by linarith
  set X := b * γ_val; set X₀ := b * x₀
  have hγ_eq : γ_val = X / b := by dsimp only [X]; field_simp [hb0.ne']
  have hx0_eq : x₀ = X₀ / b := by dsimp only [X₀]; field_simp [hb0.ne']
  have ht_shift : t + 1 / 10 ≤ (3 / b) * u := by
    have h1 : 10 * (t + 1 / 10) ≤ (30 / b) * u := by rw [← hs]; exact hs_u
    have h2 : (30 / b) * u = 10 * ((3 / b) * u) := by ring
    linarith only [h1, h2]
  have h3b : (3 / b) * u ≤ (3 / 1000 : ℝ) * u :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb1000)
      hu_pos.le
  have h1t2 : 1 / 100 - t ^ 2 ≤ (3 / 5000 : ℝ) * u := by
    have hfa : 1 / 100 - t ^ 2 = (t + 1 / 10) * (1 / 10 - t) := by ring
    rw [hfa]
    exact (mul_le_mul (ht_shift.trans h3b) (by linarith only [ht.1] : 1 / 10 - t ≤ 1 / 5)
      (by linarith only [ht.2]) (by positivity)).trans (by linarith only [hu_pos])
  have hΔ_lo : (58 / 100 : ℝ) * u ≤ horizQuadDelta b t γ_val := by
    set φ := fun r : ℝ ↦ (b ^ 2 - 4 * b + 1) * (1 + r ^ 2) + 8 * b
    set q := fun r : ℝ ↦ r ^ 4 - 6 * r ^ 2 + 1
    have hrho_id : rhoOnConePoly b t γ_val - rhoOnConePoly b (-1 / 10) x₀ =
        (γ_val ^ 2 - x₀ ^ 2) * (φ t - b ^ 2 * (γ_val ^ 2 + x₀ ^ 2)) -
          x₀ ^ 2 * (φ (-1 / 10) - φ t) - (q t - q (-1 / 10)) := by
      rw [rhoOnConePoly_def, rhoOnConePoly_def]; dsimp only [φ, q]; ring
    have hmain_fac : (γ_val ^ 2 - x₀ ^ 2) * (φ t - b ^ 2 * (γ_val ^ 2 + x₀ ^ 2)) =
        (X - X₀) * (X + X₀) * ((φ t - (X ^ 2 + X₀ ^ 2)) / b ^ 2) := by
      dsimp only [X, X₀]; field_simp [hb0.ne']; ring
    have hφ_sub : (99 / 100 : ℝ) ≤ (φ t - (X ^ 2 + X₀ ^ 2)) / b ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hb0)]
      have hX2a : X ^ 2 ≤ (135 / 100) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hX_reg.1]) hX_reg.2 2
      have hX2b : X₀ ^ 2 ≤ (97 / 100) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hx0_bd.1]) hx0_bd.2 2
      have hb4 : 0 ≤ b ^ 2 - 4 * b + 1 := by nlinarith only [hb1000]
      have hφ_lo : b ^ 2 + 4 * b + 1 ≤ φ t := by
        dsimp only [φ]; linarith only [mul_nonneg hb4 (sq_nonneg t)]
      have hb_lin : (3 : ℝ) ≤ (1 / 100) * b ^ 2 + 4 * b := by
        have : 1000 * b ≤ b ^ 2 := by nlinarith only [hb1000]
        linarith only [this, hb1000]
      linarith only [hX2a, hX2b, hφ_lo, hb_lin]
    have hmain_lo : (320 / 1000 : ℝ) * u ≤
        (γ_val ^ 2 - x₀ ^ 2) * (φ t - b ^ 2 * (γ_val ^ 2 + x₀ ^ 2)) := by
      rw [hmain_fac]
      have hXX0_lo : 188 / 100 ≤ X + X₀ := by linarith only [hx0_bd.1, hX_reg.1]
      have hXX0_nn : 0 ≤ X - X₀ := by linarith only [hX_lo, hu_pos]
      have hprod : (43 / 250 : ℝ) * u * (188 / 100) ≤ (X - X₀) * (X + X₀) :=
        mul_le_mul hX_lo hXX0_lo (by norm_num) hXX0_nn
      have hmul := mul_le_mul hprod hφ_sub (by norm_num)
        (mul_nonneg hXX0_nn (by linarith only [hXX0_lo]))
      linarith only [hmul, hu_pos]
    have hphi_err : x₀ ^ 2 * (φ (-1 / 10) - φ t) ≤ (1 / 1000 : ℝ) * u := by
      have h1_x0 : X₀ ^ 2 ≤ (97 / 100) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hx0_bd.1]) hx0_bd.2 2
      have h2_x0 : b ^ 2 * x₀ ^ 2 = X₀ ^ 2 := by dsimp only [X₀]; ring
      have hx02 : b ^ 2 * x₀ ^ 2 ≤ 1 := by linarith only [h1_x0, h2_x0]
      have h1 : φ (-1 / 10) - φ t ≤ b ^ 2 * ((3 / 5000 : ℝ) * u) := by
        rw [show φ (-1 / 10) - φ t = (b ^ 2 - 4 * b + 1) * (1 / 100 - t ^ 2) by
          dsimp only [φ]; ring]
        have hnn : 0 ≤ 1 / 100 - t ^ 2 := by nlinarith only [ht.1, ht.2]
        exact mul_le_mul (by linarith only [hb1000] : b ^ 2 - 4 * b + 1 ≤ b ^ 2)
          h1t2 hnn (sq_nonneg b)
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg x₀)
      have h3 : x₀ ^ 2 * (b ^ 2 * ((3 / 5000 : ℝ) * u)) =
          (b ^ 2 * x₀ ^ 2) * ((3 / 5000 : ℝ) * u) := by ring
      have h4 := mul_le_mul_of_nonneg_right hx02 (by positivity : 0 ≤ (3 / 5000 : ℝ) * u)
      linarith only [h2, h3, h4, hu_pos]
    have hq_err : q t - q (-1 / 10) ≤ (4 / 1000 : ℝ) * u := by
      rw [show q t - q (-1 / 10) = (1 / 100 - t ^ 2) * (6 - (1 / 100 + t ^ 2)) by
        dsimp only [q]; ring]
      exact (mul_le_mul h1t2 (by linarith only [sq_nonneg t] : 6 - (1 / 100 + t ^ 2) ≤ 6)
        (by nlinarith only [ht.1, ht.2]) (by positivity)).trans (by linarith only [hu_pos])
    have hrho_lo : (315 / 1000 : ℝ) * u ≤ rhoOnConePoly b t γ_val := by
      linarith only [hrho_id, hρ0, hmain_lo, hphi_err, hq_err]
    have hG_lo : 186 / 100 ≤ horizG b t γ_val := by
      rw [horizG_def, show b ^ 2 * γ_val ^ 2 = X ^ 2 by dsimp only [X]; ring]
      have : (93 / 100) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by norm_num) hX_reg.1 2
      linarith only [this, sq_nonneg t]
    rw [horizQuadDelta_eq_horizG_mul_rhoOnConePoly]
    exact (by linarith only [hu_pos] : (58 / 100 : ℝ) * u ≤ (186 / 100) * ((315 / 1000) * u)).trans
      (mul_le_mul hG_lo hrho_lo (by positivity) (by linarith only [hG_lo]))
  have hAv0B0 : A₀ * v₀ + B₀ = 0 := by
    rw [hv0_eq, mul_div_cancel₀ _ hA0_neg.ne, neg_add_cancel]
  set D := horizQuadA b t γ_val * v + horizQuadB b t γ_val
  have hsplit : D = A₀ * (v - v₀) + ((horizQuadA b t γ_val - A₀) * v +
      (horizQuadB b t γ_val - B₀)) := by dsimp only [D]; linear_combination hAv0B0
  have hpart1 : |A₀ * (v - v₀)| ≤ (32 / 100 : ℝ) * u := by
    have hveq : v - v₀ = 40 * (t + 1 / 10) / b - 10 * V₁ * (1 - w ^ 3) := by
      rw [hv_eq, hV1_def]; ring
    have h1w3 : 0 ≤ 1 - w ^ 3 ∧ 1 - w ^ 3 ≤ (3 / 4 : ℝ) * u := by
      refine ⟨sub_nonneg.2 (pow_le_one₀ hw_pos.le hw_le), ?_⟩
      have hw3 : 1 - w ^ 3 ≤ (3 / 2) * (1 - w ^ 2) := by
        have hpos_w : 0 ≤ (1 - w) ^ 2 * (w + 1 / 2) := by positivity
        linarith only [hpos_w]
      have h1w2 : 1 - w ^ 2 = u ^ 2 / (1 + u ^ 2) := by
        rw [hw2]; field_simp [(by positivity : 1 + u ^ 2 ≠ 0)]; ring
      have hu_div : u / (1 + u ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [sq_nonneg (1 - u)]
      rw [h1w2, show u ^ 2 / (1 + u ^ 2) = u * (u / (1 + u ^ 2)) by ring] at hw3
      exact hw3.trans (by linarith only [mul_le_mul_of_nonneg_left hu_div hu_pos.le])
    have h40_abs : |40 * (t + 1 / 10) / b| ≤ (1 / 1000 : ℝ) * u := by
      rw [abs_of_nonneg (div_nonneg (by linarith only [ht.1]) hb0.le),
        show 40 * (t + 1 / 10) / b = (40 / b) * (t + 1 / 10) by ring]
      have hm40 : (40 / b) * (t + 1 / 10) ≤ (40 / 1000 : ℝ) * ((3 / 1000 : ℝ) * u) :=
        mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb1000)
          (ht_shift.trans h3b) (by linarith only [ht.1]) (by norm_num)
      linarith only [hm40, hu_pos]
    have hvdiff_abs : |v - v₀| ≤ (166 / 1000 : ℝ) * u := by
      rw [hveq]
      have h2 : |10 * V₁ * (1 - w ^ 3)| ≤ (165 / 1000 : ℝ) * u := by
        rw [abs_of_nonneg (mul_nonneg (by linarith only [hV1_pos]) h1w3.1)]
        have hm2 : 10 * V₁ * (1 - w ^ 3) ≤ (22 / 100 : ℝ) * ((3 / 4 : ℝ) * u) :=
          mul_le_mul (by linarith only [hV1_hi]) h1w3.2 h1w3.1 (by norm_num)
        linarith only [hm2, hu_pos]
      linarith only [abs_sub (40 * (t + 1 / 10) / b) (10 * V₁ * (1 - w ^ 3)), h40_abs, h2]
    rw [abs_mul, abs_of_neg hA0_neg]
    have hmA : -A₀ * |v - v₀| ≤ (19 / 10 : ℝ) * ((166 / 1000 : ℝ) * u) :=
      mul_le_mul (by linarith only [hA0_lo]) hvdiff_abs (abs_nonneg _) (by norm_num)
    linarith only [hmA, hu_pos]
  have hpart2 : |(horizQuadA b t γ_val - A₀) * v + (horizQuadB b t γ_val - B₀)| ≤
      (14 / 100 : ℝ) * u := by
    have hA_diff : horizQuadA b t γ_val - A₀ =
        (t ^ 2 - 1 / 100) * (599 / 100 - t ^ 2 - X ^ 2) - (101 / 100) * (X + X₀) * (X - X₀) := by
      rw [hA0_eq, horizQuadA_def, horizQuadA_def, horizG_def, horizG_def, hγ_eq, hx0_eq]
      field_simp [hb0.ne']; ring
    have hB_diff : horizQuadB b t γ_val - B₀ =
        (2 / 5) * (X - X₀) - 4 * (t + 1 / 10) * X +
          (t * X * (t ^ 2 + X ^ 2 - 3) + (1 / 10) * X₀ * (1 / 100 + X₀ ^ 2 - 3)) / b := by
      rw [hB0_eq, horizQuadB_def, horizQuadB_def, horizG_def, horizG_def, hγ_eq, hx0_eq]
      field_simp [hb0.ne']; ring
    have ht2_diff : -(3 / 5000 : ℝ) * u ≤ t ^ 2 - 1 / 100 ∧ t ^ 2 - 1 / 100 ≤ 0 :=
      ⟨by linarith only [h1t2], by nlinarith only [ht.1, ht.2]⟩
    have hsum_X : 188 / 100 ≤ X + X₀ ∧ X + X₀ ≤ 58 / 25 :=
      ⟨by linarith only [hX_reg.1, hx0_bd.1], by linarith only [hX_reg.2, hx0_bd.2]⟩
    have hXdiff_abs : |X - X₀| ≤ (501 / 1000 : ℝ) * u :=
      abs_le.2 ⟨by linarith only [hX_lo, hu_pos], hX_hi⟩
    have hmid_abs : |(2 / 5 - (101 / 100) * (X + X₀) * v) * (X - X₀)| ≤ (116 / 1000 : ℝ) * u := by
      have hc : |2 / 5 - (101 / 100) * (X + X₀) * v| ≤ 23 / 100 := by
        rw [abs_le]
        have h1 : (188 / 100 : ℝ) * (9 / 100) ≤ (X + X₀) * v :=
          mul_le_mul hsum_X.1 hv_reg.1 (by norm_num) (by linarith only [hsum_X.1])
        have h2 : (X + X₀) * v ≤ (58 / 25 : ℝ) * (11 / 50) :=
          mul_le_mul hsum_X.2 hv_reg.2 (by linarith only [hv_reg.1]) (by norm_num)
        exact ⟨by nlinarith only [h2], by nlinarith only [h1]⟩
      rw [abs_mul]
      have hm := mul_le_mul hc hXdiff_abs (abs_nonneg _) (by norm_num)
      linarith only [hm, hu_pos]
    have hAr_abs : |(t ^ 2 - 1 / 100) * (599 / 100 - t ^ 2 - X ^ 2) * v| ≤
        (1 / 1000 : ℝ) * u := by
      have ht2 : t ^ 2 ≤ 1 / 100 := by nlinarith only [ht.1, ht.2]
      have hX2 : X ^ 2 ≤ 9 / 4 := by nlinarith only [hX_reg.1, hX_reg.2]
      have h6 : 0 ≤ 599 / 100 - t ^ 2 - X ^ 2 ∧ 599 / 100 - t ^ 2 - X ^ 2 ≤ 6 :=
        ⟨by linarith only [ht2, hX2], by linarith only [sq_nonneg t, sq_nonneg X]⟩
      rw [abs_mul, abs_mul, abs_of_nonpos ht2_diff.2, abs_of_nonneg h6.1,
        abs_of_nonneg (by linarith only [hv_reg.1])]
      have hp1 : -(t ^ 2 - 1 / 100) * (599 / 100 - t ^ 2 - X ^ 2) ≤ (3 / 5000 : ℝ) * u * 6 :=
        mul_le_mul (by linarith only [ht2_diff.1]) h6.2 h6.1 (by positivity)
      have hm := mul_le_mul hp1 hv_reg.2 (by linarith only [hv_reg.1]) (by positivity)
      linarith only [hm, hu_pos]
    have htX_abs : |-4 * (t + 1 / 10) * X| ≤ (17 / 1000 : ℝ) * u := by
      rw [abs_le, show -4 * (t + 1 / 10) * X = -4 * ((t + 1 / 10) * X) by ring]
      have h1 : (t + 1 / 10) * X ≤ (405 / 100000 : ℝ) * u :=
        (mul_le_mul (ht_shift.trans h3b) hX_reg.2 (by linarith only [hX_reg.1])
          (by positivity)).trans (by nlinarith only [hu_pos])
      have h2 : 0 ≤ (t + 1 / 10) * X :=
        mul_nonneg (by linarith only [ht.1]) (by linarith only [hX_reg.1])
      exact ⟨by linarith only [h1, hu_pos], by linarith only [h2, hu_pos]⟩
    have htail_abs : |(t * X * (t ^ 2 + X ^ 2 - 3) +
        (1 / 10) * X₀ * (1 / 100 + X₀ ^ 2 - 3)) / b| ≤ (6 / 1000 : ℝ) * u := by
      have hnum_eq : t * X * (t ^ 2 + X ^ 2 - 3) + (1 / 10) * X₀ * (1 / 100 + X₀ ^ 2 - 3) =
          (t + 1 / 10) * X * (t ^ 2 + X ^ 2 - 3) -
            (1 / 10) * (X - X₀) * (X ^ 2 + X * X₀ + X₀ ^ 2 - 299 / 100) -
            (1 / 10) * X * (t ^ 2 - 1 / 100) := by ring
      rw [abs_div, abs_of_pos hb0, hnum_eq, div_le_iff₀ hb0]
      have ht2 : t ^ 2 ≤ 1 / 100 := by nlinarith only [ht.1, ht.2]
      have hX2 : X ^ 2 ≤ 9 / 4 := by nlinarith only [hX_reg.1, hX_reg.2]
      have h1_in : -6 ≤ X * (t ^ 2 + X ^ 2 - 3) ∧ X * (t ^ 2 + X ^ 2 - 3) ≤ 0 :=
        ⟨by nlinarith only [hX_reg.1, hX_reg.2, ht2, sq_nonneg t],
          by nlinarith only [hX_reg.1, hX_reg.2, ht2]⟩
      have h1 : |(t + 1 / 10) * X * (t ^ 2 + X ^ 2 - 3)| ≤ u := by
        rw [abs_le, mul_assoc]
        exact ⟨by nlinarith only [ht.1, ht_shift, h3b, h1_in.1, h1_in.2, hu_pos],
          by nlinarith only [ht.1, ht_shift, h3b, h1_in.1, h1_in.2, hu_pos]⟩
      have h2_in : -4 ≤ X ^ 2 + X * X₀ + X₀ ^ 2 - 299 / 100 ∧
          X ^ 2 + X * X₀ + X₀ ^ 2 - 299 / 100 ≤ 4 :=
        ⟨by nlinarith only [hX_reg.1, hx0_bd.1],
          by nlinarith only [hX_reg.2, hx0_bd.2, hX_reg.1, hx0_bd.1]⟩
      have h2 : |(1 / 10) * (X - X₀) * (X ^ 2 + X * X₀ + X₀ ^ 2 - 299 / 100)| ≤ u := by
        rw [abs_le]
        constructor <;> nlinarith only [hX_lo, hX_hi, hu_pos, h2_in.1, h2_in.2]
      have h3 : |(1 / 10) * X * (t ^ 2 - 1 / 100)| ≤ u := by
        rw [abs_le]; constructor <;>
          nlinarith only [ht2_diff.1, ht2_diff.2, hX_reg.1, hX_reg.2, hu_pos]
      have ha1 := abs_sub ((t + 1 / 10) * X * (t ^ 2 + X ^ 2 - 3) -
        (1 / 10) * (X - X₀) * (X ^ 2 + X * X₀ + X₀ ^ 2 - 299 / 100))
        ((1 / 10) * X * (t ^ 2 - 1 / 100))
      have ha2 := abs_sub ((t + 1 / 10) * X * (t ^ 2 + X ^ 2 - 3))
        ((1 / 10) * (X - X₀) * (X ^ 2 + X * X₀ + X₀ ^ 2 - 299 / 100))
      have h3u : (3 : ℝ) * u ≤ (6 / 1000) * u * b := by nlinarith only [hb1000, hu_pos]
      linarith only [h1, h2, h3, ha1, ha2, h3u]
    rw [hA_diff, hB_diff]
    have heq_p2 :
        ((t ^ 2 - 1 / 100) * (599 / 100 - t ^ 2 - X ^ 2) - (101 / 100) * (X + X₀) * (X - X₀)) * v +
        ((2 / 5) * (X - X₀) - 4 * (t + 1 / 10) * X +
          (t * X * (t ^ 2 + X ^ 2 - 3) + (1 / 10) * X₀ * (1 / 100 + X₀ ^ 2 - 3)) / b) =
        (t ^ 2 - 1 / 100) * (599 / 100 - t ^ 2 - X ^ 2) * v +
          (2 / 5 - (101 / 100) * (X + X₀) * v) * (X - X₀) +
          (-4 * (t + 1 / 10) * X +
            (t * X * (t ^ 2 + X ^ 2 - 3) + (1 / 10) * X₀ * (1 / 100 + X₀ ^ 2 - 3)) / b) := by ring
    rw [heq_p2]
    have ha1 := abs_add_le ((t ^ 2 - 1 / 100) * (599 / 100 - t ^ 2 - X ^ 2) * v +
      (2 / 5 - (101 / 100) * (X + X₀) * v) * (X - X₀)) (-4 * (t + 1 / 10) * X +
      (t * X * (t ^ 2 + X ^ 2 - 3) + (1 / 10) * X₀ * (1 / 100 + X₀ ^ 2 - 3)) / b)
    have ha2 := abs_add_le ((t ^ 2 - 1 / 100) * (599 / 100 - t ^ 2 - X ^ 2) * v)
      ((2 / 5 - (101 / 100) * (X + X₀) * v) * (X - X₀))
    have ha3 := abs_add_le (-4 * (t + 1 / 10) * X)
      ((t * X * (t ^ 2 + X ^ 2 - 3) + (1 / 10) * X₀ * (1 / 100 + X₀ ^ 2 - 3)) / b)
    linarith only [ha1, ha2, ha3, hAr_abs, hmid_abs, htX_abs, htail_abs]
  have hDavb_abs : |D| ≤ (46 / 100 : ℝ) * u := by
    rw [hsplit]; exact (abs_add_le _ _).trans (by linarith only [hpart1, hpart2])
  have hD2_u : D ^ 2 ≤ (1587 / 10000 : ℝ) * u := by
    have hsq : D ^ 2 ≤ ((46 / 100 : ℝ) * u) ^ 2 := by
      rw [← sq_abs D]; exact pow_le_pow_left₀ (abs_nonneg D) hDavb_abs 2
    nlinarith only [hsq, hu_pos, hu_hi]
  have hA_bounds1 : -29 / 10 ≤ horizQuadA b t γ_val ∧ horizQuadA b t γ_val < 0 := by
    rw [horizQuadA_def, horizG_def, hγ_eq, show b ^ 2 * (X / b) ^ 2 = X ^ 2 by field_simp [hb0.ne']]
    have ht2 : t ^ 2 ≤ 1 / 100 := by nlinarith only [ht.1, ht.2]
    have hX2 : X ^ 2 ≤ 18225 / 10000 := by nlinarith only [hX_reg.1, hX_reg.2]
    exact ⟨by nlinarith only [ht2, hX2, sq_nonneg t],
      by nlinarith only [hX_reg.1, ht2, sq_nonneg t]⟩
  have hmul_A : horizQuadA b t γ_val *
      (horizQuadA b t γ_val * v ^ 2 + 2 * horizQuadB b t γ_val * v + horizQuadC b t γ_val) =
      D ^ 2 - horizQuadDelta b t γ_val := by dsimp only [D]; rw [horizQuadDelta_def]; ring
  exact nonneg_of_mul_nonpos_right (by rw [hmul_A]; linarith only [hD2_u, hΔ_lo, hu_pos])
    hA_bounds1.2

private theorem breach_region2 {b ε t x₀ V₁ dx K γ_val v s : ℝ} (hb1000 : 1000 ≤ b)
    (hbε : 2000 / ε ≤ b) (hε0 : 0 < ε) (ht : t ∈ Icc (-1 / 10) 0)
    (hs : s = 10 * (t + 1 / 10)) (hs_le : s ≤ 1) (hs_gt : 3 / (4 * Real.sqrt K) < s)
    (hx0_lo : 19 / 20 ≤ b * x₀) (hdx_def : dx = (6 / 5 + ε) / b - x₀) (hdx_pos : 0 < dx)
    (hdx_hi : b * dx ≤ 1 / 2) (hV1_pos : 0 < V₁) (hV1_hi : V₁ ≤ 22 / 1000)
    (hK_lo : 1400 ≤ K) (hK_eq : K = (V₁ / dx) ^ 2 - 1) (hsqrtK_lo : (1 / 30 : ℝ) * b ≤ Real.sqrt K)
    (hγ_eq : γ_val = x₀ + (20 / b) * (t ^ 2 - 1 / 100) + V₁ * (s / Real.sqrt (1 + K * s ^ 2)))
    (hX_hi : b * γ_val ≤ 3 / 2)
    (hv_eq : v = 40 * t / b + 10 * V₁ / (Real.sqrt (1 + K * s ^ 2)) ^ 3) :
    0 ≤ horizQuadA b t γ_val * v ^ 2 + 2 * horizQuadB b t γ_val * v + horizQuadC b t γ_val := by
  have hb0 : 0 < b := by linarith
  have hK_pos : 0 < K := by linarith
  have hs_pos : 0 < s := lt_trans (by positivity) hs_gt
  set R := Real.sqrt (1 + K * s ^ 2); set X := b * γ_val
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R ^ 2 = 1 + K * s ^ 2 := Real.sq_sqrt (by positivity)
  have hKs2_lo : 9 / 16 ≤ K * s ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hs_gt.le (Real.sqrt_nonneg K)
    rw [show Real.sqrt K * (3 / (4 * Real.sqrt K)) = 3 / 4 by
      field_simp [(Real.sqrt_pos.mpr hK_pos).ne']] at hm
    have hsq := pow_le_pow_left₀ (by norm_num) hm 2
    rw [mul_pow, Real.sq_sqrt hK_pos.le] at hsq; linarith only [hsq]
  have hX_ident : X = 1 + ε + 20 * t ^ 2 - (b * dx - b * V₁ * (s / R)) := by
    dsimp only [X]; rw [hγ_eq, hdx_def]; field_simp [hb0.ne']; ring
  have hX_lo2 : 1 + ε / 2 + 5 * t ^ 2 ≤ X := by
    rw [hX_ident]; have hVK_eq : (V₁ / dx) ^ 2 = 1 + K := by rw [hK_eq]; ring
    rcases le_or_gt s (1 / 10) with hs10 | hs10
    · have ht_hi : t ≤ -9 / 100 := by linarith only [hs, hs10]
      have ht2_lo : 81 / 10000 ≤ t ^ 2 := by nlinarith only [ht_hi, ht.2]
      have hsR_lo : (3 / 5 : ℝ) * (dx / V₁) ≤ s / R := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        have hdV2 : (dx / V₁) ^ 2 * (1 + K) = 1 := by
          rw [← hVK_eq]; field_simp [hV1_pos.ne', hdx_pos.ne']
        have h1 : ((3 / 5 : ℝ) * (dx / V₁)) ^ 2 * R ^ 2 =
            (9 / 25) * ((1 + K * s ^ 2) / (1 + K)) := by
          rw [hR2, mul_pow, ← hVK_eq]; field_simp [hV1_pos.ne', hdx_pos.ne']; ring
        rw [div_pow, le_div_iff₀ (sq_pos_of_pos hR_pos), h1, mul_div_assoc',
          div_le_iff₀ (by positivity)]
        nlinarith only [hK_lo, hKs2_lo]
      have hbVsR : (3 / 5 : ℝ) * (b * dx) ≤ b * V₁ * (s / R) := by
        have := mul_le_mul_of_nonneg_left hsR_lo (mul_nonneg hb0.le hV1_pos.le)
        rwa [show b * V₁ * ((3 / 5) * (dx / V₁)) = (3 / 5) * (b * dx) by
          field_simp [hV1_pos.ne']] at this
      have hdx_eps : b * dx ≤ 1 / 4 + ε := by
        rw [hdx_def, mul_sub, mul_div_cancel₀ _ hb0.ne']; linarith only [hx0_lo]
      nlinarith only [hbVsR, hdx_eps, ht2_lo, hε0]
    · have hs2_lo : 1 / 100 ≤ s ^ 2 := by nlinarith only [hs10]
      have hbdx_nn : 0 ≤ b * dx := mul_nonneg hb0.le hdx_pos.le
      have h1_sub : b * dx - b * V₁ * (s / R) ≤ (b * dx) / (1 + K * s ^ 2) := by
        rw [show b * V₁ * (s / R) = (b * dx) * (s * (V₁ / dx) / R) by
          field_simp [hdx_pos.ne', hR_pos.ne']]
        suffices hsub : 1 - 1 / (1 + K * s ^ 2) ≤ s * (V₁ / dx) / R by
          have := mul_le_mul_of_nonneg_left hsub hbdx_nn
          nlinarith only [this, show (b * dx) * (1 - 1 / (1 + K * s ^ 2)) =
            b * dx - (b * dx) / (1 + K * s ^ 2) by ring]
        rw [show 1 - 1 / (1 + K * s ^ 2) = K * s ^ 2 / (1 + K * s ^ 2) by
          field_simp [(by positivity : 1 + K * s ^ 2 ≠ 0)]; ring]
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        simp only [div_pow, mul_pow, hVK_eq, hR2]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hs_le1 : s ^ 2 ≤ 1 := by nlinarith only [hs_pos, hs_le]
        have hrem : 0 ≤ (K * s ^ 2) * (1 - s ^ 2) :=
          mul_nonneg (by positivity) (by linarith only [hs_le1])
        nlinarith only [hrem, hK_pos, sq_nonneg (K * s ^ 2), sq_nonneg s]
      have hden_lo : (1 / 90000 : ℝ) * b ^ 2 ≤ 1 + K * s ^ 2 := by
        have hK_b2 : (1 / 900 : ℝ) * b ^ 2 ≤ K := by
          have := pow_le_pow_left₀ (by positivity) hsqrtK_lo 2
          rw [Real.sq_sqrt hK_pos.le] at this; linarith only [this]
        nlinarith only [hK_b2, hs2_lo]
      have hquot_hi : (b * dx) / (1 + K * s ^ 2) ≤ 45000 / b ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hb0)]
        have h1 := mul_le_mul hdx_hi hden_lo (by positivity) (by norm_num)
        linarith only [h1]
      have h45_eps : 45000 / b ^ 2 < ε / 2 := by
        have hb_45 : 45000 / b ^ 2 ≤ 45 / b := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hb0) hb0]; nlinarith only [hb1000]
        have h45_lt : 45 / b < ε / 2 := by
          rw [div_lt_div_iff₀ hb0 zero_lt_two]; linarith only [(div_le_iff₀ hε0).1 hbε, hε0]
        linarith only [hb_45, h45_lt]
      linarith only [h1_sub, hquot_hi, h45_eps, sq_nonneg t]
  have hX_ge1 : 1 ≤ X := by nlinarith only [hX_lo2, hε0, sq_nonneg t]
  have hγ_eq' : γ_val = X / b := by dsimp only [X]; field_simp [hb0.ne']
  have ht2_hi : t ^ 2 ≤ 1 / 100 := by nlinarith only [ht.1, ht.2]
  have hX2_hi : X ^ 2 ≤ 9 / 4 := by nlinarith only [hX_hi, hX_ge1]
  have hC_lo : ε + 9 * t ^ 2 + 3 / b ≤ horizQuadC b t γ_val := by
    rw [horizQuadC_def, horizG_def, hγ_eq']
    rw [show 2 * (b + 1) ^ 2 * (X / b) ^ 2 - (1 + (X / b) ^ 2) * (t ^ 2 + b ^ 2 * (X / b) ^ 2 + 1) =
      (X ^ 2 - 1 - t ^ 2) + (4 * X ^ 2 * b + 2 * X ^ 2 - X ^ 2 * (1 + t ^ 2 + X ^ 2)) / b ^ 2 by
      field_simp [hb0.ne']; ring]
    have hX2_lo : 1 + ε + 10 * t ^ 2 ≤ X ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hX_lo2 2
      nlinarith only [this, sq_nonneg ε, sq_nonneg (t ^ 2), mul_nonneg hε0.le (sq_nonneg t)]
    have hrem : 3 / b ≤ (4 * X ^ 2 * b + 2 * X ^ 2 - X ^ 2 * (1 + t ^ 2 + X ^ 2)) / b ^ 2 := by
      rw [div_le_div_iff₀ hb0 (sq_pos_of_pos hb0)]
      have hX2_1 : 1 ≤ X ^ 2 := by nlinarith only [hX_ge1]
      have hcore : 3 * b ≤ 4 * X ^ 2 * b + 2 * X ^ 2 - X ^ 2 * (1 + t ^ 2 + X ^ 2) := by
        nlinarith only [hb1000, hX2_1, hX2_hi, ht2_hi, sq_nonneg t]
      nlinarith only [hcore, hb0]
    linarith only [hX2_lo, hrem]
  have hA_bounds2 : -4 ≤ horizQuadA b t γ_val ∧ horizQuadA b t γ_val ≤ 0 := by
    rw [horizQuadA_def, horizG_def, hγ_eq',
      show b ^ 2 * (X / b) ^ 2 = X ^ 2 by field_simp [hb0.ne']]
    exact ⟨by nlinarith only [ht2_hi, hX2_hi, sq_nonneg t],
      by nlinarith only [hX_ge1, ht2_hi, sq_nonneg t]⟩
  have hB_bounds2 : 0 ≤ horizQuadB b t γ_val ∧ horizQuadB b t γ_val ≤ 7 * (-t) := by
    rw [show horizQuadB b t γ_val = (-t) * X * (4 + (4 - (t ^ 2 + X ^ 2 + 1)) / b) by
      rw [horizQuadB_def, horizG_def, hγ_eq']; field_simp [hb0.ne']; ring]
    have hd : 0 ≤ (4 - (t ^ 2 + X ^ 2 + 1)) / b ∧ (4 - (t ^ 2 + X ^ 2 + 1)) / b ≤ 1 / 100 :=
      ⟨div_nonneg (by linarith only [ht2_hi, hX2_hi]) hb0.le,
        by rw [div_le_div_iff₀ hb0 (by norm_num)]
           nlinarith only [hb1000, ht2_hi, hX2_hi, sq_nonneg t, sq_nonneg X]⟩
    have ht_nn : 0 ≤ -t := by linarith only [ht.2]
    have hX_nn : 0 ≤ X := by linarith only [hX_ge1]
    have h4d : 0 ≤ 4 + (4 - (t ^ 2 + X ^ 2 + 1)) / b := by linarith only [hd.1]
    have htx_ub : (-t) * X ≤ (3 / 2) * (-t) := by nlinarith only [hX_hi, ht_nn]
    exact ⟨mul_nonneg (mul_nonneg ht_nn hX_nn) h4d, by nlinarith only [htx_ub, hd.1, hd.2, ht_nn]⟩
  rcases le_or_gt v 0 with hv_np | hv_pos
  · have hv_ge_t : 40 * t / b ≤ v := by
      rw [hv_eq]; linarith only [show 0 ≤ 10 * V₁ / R ^ 3 by positivity]
    have huv : 0 ≤ -v ∧ -v ≤ (40 / b) * (-t) :=
      ⟨by linarith only [hv_np],
        by linarith only [hv_ge_t, show -(40 * t / b) = (40 / b) * (-t) by ring]⟩
    have hv2_hi : v ^ 2 ≤ t ^ 2 := by
      have h40 : 40 / b ≤ 1 := by rw [div_le_one hb0]; linarith only [hb1000]
      have h1 : -v ≤ -t := by nlinarith only [h40, huv.2, show 0 ≤ -t by linarith only [ht.2]]
      simpa only [neg_sq] using pow_le_pow_left₀ huv.1 h1 2
    have hAv2 : -4 * t ^ 2 ≤ horizQuadA b t γ_val * v ^ 2 := by
      nlinarith only [hA_bounds2.1, hv2_hi, sq_nonneg v]
    have h2Bv : -t ^ 2 ≤ 2 * horizQuadB b t γ_val * v := by
      have h1 : horizQuadB b t γ_val * (-v) ≤ (7 * (-t)) * ((40 / b) * (-t)) :=
        mul_le_mul hB_bounds2.2 huv.2 huv.1 (by linarith only [ht.2])
      have h560 : (560 / b) * t ^ 2 ≤ t ^ 2 := by
        have : 560 / b ≤ 1 := by rw [div_le_one hb0]; linarith only [hb1000]
        nlinarith only [this, sq_nonneg t]
      linarith only [h1, h560, show 2 * (7 * (-t)) * ((40 / b) * (-t)) = (560 / b) * t ^ 2 by ring]
    have h3b_pos : 0 < 3 / b := div_pos (by norm_num) hb0
    linarith only [hAv2, h2Bv, hC_lo, hε0, h3b_pos, sq_nonneg t]
  · rcases le_or_gt v (1 / b) with hv_small | hv_big
    · have h2Bv : 0 ≤ 2 * horizQuadB b t γ_val * v :=
        mul_nonneg (by linarith only [hB_bounds2.1]) hv_pos.le
      have hv2 : v ^ 2 ≤ 1 / b ^ 2 := by
        have := pow_le_pow_left₀ hv_pos.le hv_small 2; rwa [div_pow, one_pow] at this
      have hAv2 : -4 / b ^ 2 ≤ horizQuadA b t γ_val * v ^ 2 := by
        have h1 := mul_le_mul_of_nonpos_left hv2 hA_bounds2.2
        have h2 : -4 * (1 / b ^ 2) ≤ horizQuadA b t γ_val * (1 / b ^ 2) :=
          mul_le_mul_of_nonneg_right hA_bounds2.1 (by positivity)
        linarith only [h1, h2, show -4 * (1 / b ^ 2) = -4 / b ^ 2 by ring]
      have h4b2 : -2 / b ≤ -4 / b ^ 2 := by
        rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (sq_pos_of_pos hb0) hb0]
        nlinarith only [hb1000]
      have h1b_pos : 0 < 1 / b := by positivity
      linarith only [hAv2, h2Bv, h4b2, hC_lo, hε0, h1b_pos, sq_nonneg t,
        show (-2 : ℝ) / b + 3 / b = 1 / b by ring]
    · have hs_lt_half : s < 1 / 2 := by
        by_contra hs_ge; rw [not_lt] at hs_ge
        have hK_b2 : (1 / 900 : ℝ) * b ^ 2 ≤ K := by
          have := pow_le_pow_left₀ (by positivity) hsqrtK_lo 2
          rw [Real.sq_sqrt hK_pos.le] at this; linarith only [this]
        have hR2_lo : (b / 60) ^ 2 ≤ R ^ 2 := by
          rw [hR2]; have : 1 / 4 ≤ s ^ 2 := by nlinarith only [hs_ge]
          have : (b / 60) ^ 2 = (1 / 3600) * b ^ 2 := by ring
          nlinarith only [hK_b2, this, ‹1 / 4 ≤ s ^ 2›]
        have hR_lo : b / 60 ≤ R := le_of_pow_le_pow_left₀ two_ne_zero hR_pos.le hR2_lo
        have hR3_lo : 4 * b ≤ R ^ 3 := by
          have h1 := pow_le_pow_left₀ (by positivity) hR_lo 3
          have h2 : 4 * b ≤ (b / 60) ^ 3 := by
            rw [div_pow, le_div_iff₀ (by norm_num)]; nlinarith only [hb1000, sq_nonneg (b - 1000)]
          linarith only [h1, h2]
        have hterm_lt : 10 * V₁ / R ^ 3 < 1 / b := by
          rw [div_lt_div_iff₀ (pow_pos hR_pos 3) hb0]; nlinarith only [hV1_hi, hR3_lo, hb0]
        have ht_np : 40 * t / b ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith only [ht.2]) hb0.le
        rw [hv_eq] at hv_big; linarith only [hv_big, hterm_lt, ht_np]
      have ht_neg : 1 / 20 < -t := by linarith only [hs, hs_lt_half]
      have hB_lo : 1 / 5 ≤ horizQuadB b t γ_val := by
        rw [show horizQuadB b t γ_val = (-t) * X * (4 + (4 - (t ^ 2 + X ^ 2 + 1)) / b) by
          rw [horizQuadB_def, horizG_def, hγ_eq']; field_simp [hb0.ne']; ring]
        have hd : 0 ≤ (4 - (t ^ 2 + X ^ 2 + 1)) / b :=
          div_nonneg (by linarith only [ht2_hi, hX2_hi]) hb0.le
        have htx : 1 / 20 ≤ -t * X := by nlinarith only [ht_neg, hX_ge1]
        nlinarith only [htx, hd]
      have hv_lt : v ≤ 113 / 1000 := by
        have hR3_ge : 15625 / 8000 ≤ R ^ 3 := by
          refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
          rw [show (R ^ 3) ^ 2 = (R ^ 2) ^ 3 by ring, hR2]
          have : (25 / 16 : ℝ) ^ 3 ≤ (1 + K * s ^ 2) ^ 3 :=
            pow_le_pow_left₀ (by norm_num) (by linarith only [hKs2_lo]) 3
          nlinarith only [this]
        have h1 : 10 * V₁ / R ^ 3 ≤ (22 / 100) / (15625 / 8000) := by
          rw [div_le_div_iff₀ (pow_pos hR_pos 3) (by norm_num)]; nlinarith only [hV1_hi, hR3_ge]
        have ht_np : 40 * t / b ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith only [ht.2]) hb0.le
        rw [hv_eq]; linarith only [h1, ht_np]
      have hA_lo : -7 / 2 ≤ horizQuadA b t γ_val := by
        rw [horizQuadA_def, horizG_def, hγ_eq', show b ^ 2 * (X / b) ^ 2 = X ^ 2 by
          field_simp [hb0.ne']]
        nlinarith only [ht2_hi, hX2_hi, sq_nonneg t]
      have hAv2B : 0 ≤ horizQuadA b t γ_val * v + 2 * horizQuadB b t γ_val := by
        nlinarith only [hA_lo, hB_lo, hv_pos, hv_lt]
      have h3b_pos : 0 < 3 / b := div_pos (by norm_num) hb0
      nlinarith only [mul_nonneg hAv2B hv_pos.le, hC_lo, hε0, h3b_pos, sq_nonneg t]

/-- Smooth gap-breaching barrier lemma `lem:BreachTheGap` (`main.tex`, ll. 904--906): for any
`ε ∈ (0, 1 / 4)` and all sufficiently large `b`, there is a `C^∞` curve `γ` from
`(-1 / 10, xPlusMinus b (-1 / 10))` to `(0, (1 + ε) / b)` whose tangent `(1, deriv γ t)` is a
negative barrier vector across `[-1 / 10, 0]`. -/
theorem lem_BreachTheGap {ε : ℝ} (hε : ε ∈ Ioo 0 (1 / 4)) :
    ∃ b₀ : ℝ, ∀ b ≥ b₀, ∃ γ : ℝ → ℝ, ContDiff ℝ ∞ γ ∧
      γ (-1 / 10) = xPlusMinus b (-1 / 10) ∧ γ 0 = (1 + ε) / b ∧
      ∀ t ∈ Icc (-1 / 10) 0, IsNegBarrierVec b t (γ t) 1 (deriv γ t) := by
  rcases hε with ⟨hε0, hε4⟩
  refine ⟨max 1000 (2000 / ε), fun b hb ↦ ?_⟩
  have hb1000 : 1000 ≤ b := le_trans (le_max_left _ _) hb
  have hbε : 2000 / ε ≤ b := le_trans (le_max_right _ _) hb
  have hb0 : 0 < b := by linarith
  have hb4 : 4 ≤ b := by linarith
  set x₀ := xPlusMinus b (-1 / 10)
  have hx₀_def : x₀ = xPlusMinus b (-1 / 10) := rfl
  obtain ⟨hx0_lo, hx0_hi⟩ := breach_x0_bounds hb1000
  rw [← hx₀_def] at hx0_lo hx0_hi
  set A₀ := horizQuadA b (-1 / 10) x₀; set B₀ := horizQuadB b (-1 / 10) x₀
  set v₀ := -B₀ / A₀; set V₁ := (v₀ + 4 / b) / 10
  set dx := (6 / 5 + ε) / b - x₀; set K := (V₁ / dx) ^ 2 - 1
  have ha0 : |(-1 / 10 : ℝ)| ≤ Real.sqrt 2 - 1 := by norm_num; linarith [sqrt2_bounds_gi.1]
  have hdx_lo : 23 / 100 ≤ b * dx := by
    dsimp only [dx]; rw [mul_sub, mul_div_cancel₀ _ hb0.ne']; linarith only [hx0_hi, hε0]
  have hdx_hi : b * dx ≤ 1 / 2 := by
    dsimp only [dx]; rw [mul_sub, mul_div_cancel₀ _ hb0.ne']; linarith only [hx0_lo, hε4]
  have hdx_pos : 0 < dx := pos_of_mul_pos_right (by linarith only [hdx_lo]) hb0.le
  have hG0_bounds : 191 / 100 ≤ horizG b (-1 / 10) x₀ ∧ horizG b (-1 / 10) x₀ ≤ 196 / 100 := by
    rw [horizG_def, show b ^ 2 * x₀ ^ 2 = (b * x₀) ^ 2 by ring]
    constructor <;> nlinarith only [hx0_lo, hx0_hi]
  have hA0_lo : -19 / 10 ≤ A₀ ∧ A₀ ≤ -184 / 100 := by
    dsimp only [A₀]; rw [horizQuadA_def]
    constructor <;> nlinarith only [hG0_bounds.1, hG0_bounds.2]
  have hA0_neg : A₀ < 0 := by linarith only [hA0_lo.2]
  have hB0_bounds : 38 / 100 ≤ B₀ ∧ B₀ ≤ 389 / 1000 := by
    have hBeq : B₀ = (b * x₀) / 10 * (4 + (4 - horizG b (-1 / 10) x₀) / b) := by
      dsimp only [B₀]; rw [horizQuadB_def]; field_simp [hb0.ne']; ring
    rw [hBeq]
    have hd1 : 0 ≤ (4 - horizG b (-1 / 10) x₀) / b :=
      div_nonneg (by linarith only [hG0_bounds.2]) hb0.le
    have hd2 : (4 - horizG b (-1 / 10) x₀) / b ≤ 3 / 1000 := by
      rw [div_le_div_iff₀ hb0 (by norm_num)]; linarith only [hG0_bounds.1, hb1000]
    constructor <;> nlinarith only [hx0_lo, hx0_hi, hd1, hd2]
  have hv0_bounds : 1 / 5 ≤ v₀ ∧ v₀ ≤ 212 / 1000 := by
    dsimp only [v₀]
    exact ⟨(le_div_iff_of_neg hA0_neg).2 (by linarith only [hA0_lo.1, hB0_bounds.1]),
      (div_le_iff_of_neg hA0_neg).2 (by linarith only [hA0_lo.2, hB0_bounds.2])⟩
  have hV1_bounds : 2 / 100 ≤ V₁ ∧ V₁ ≤ 22 / 1000 := by
    dsimp only [V₁]
    have h4b : 0 < 4 / b ∧ 4 / b ≤ 4 / 1000 :=
      ⟨div_pos (by norm_num) hb0, div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb1000⟩
    constructor <;> linarith only [hv0_bounds.1, hv0_bounds.2, h4b.1, h4b.2]
  have hratio_lo : (1 / 25 : ℝ) * b ≤ V₁ / dx := by
    rw [show V₁ / dx = (b * V₁) / (b * dx) by field_simp [hb0.ne', hdx_pos.ne'],
      le_div_iff₀ (by linarith only [hdx_lo])]
    nlinarith only [hV1_bounds.1, hdx_hi, hb0]
  have hK_lo : 1400 ≤ K := by
    dsimp only [K]
    have h40 : (40 : ℝ) ≤ V₁ / dx := by linarith only [hratio_lo, hb1000]
    have h40_sq : (40 : ℝ) ^ 2 ≤ (V₁ / dx) ^ 2 := by nlinarith only [h40]
    linarith only [h40_sq]
  have hK_pos : 0 < K := by linarith only [hK_lo]
  have hsqrtK_lo : (1 / 30 : ℝ) * b ≤ Real.sqrt K := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg K) ?_
    rw [Real.sq_sqrt hK_pos.le]; dsimp only [K]
    have hsq : ((1 / 25 : ℝ) * b) ^ 2 ≤ (V₁ / dx) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hratio_lo 2
    nlinarith only [hsq, hb1000, sq_nonneg (b - 1000)]
  set sfn : ℝ → ℝ := fun t ↦ 10 * (t + 1 / 10)
  set γ : ℝ → ℝ := fun t ↦
    x₀ + (20 / b) * (t ^ 2 - 1 / 100) + V₁ * (sfn t / Real.sqrt (1 + K * sfn t ^ 2))
  have hγ_smooth : ContDiff ℝ ∞ γ := by
    have hs_cd : ContDiff ℝ ∞ sfn := contDiff_const.mul (contDiff_id.add contDiff_const)
    have hdiv_cd : ContDiff ℝ ∞ (fun t ↦ sfn t / Real.sqrt (1 + K * sfn t ^ 2)) :=
      hs_cd.div ((contDiff_const.add (contDiff_const.mul (hs_cd.pow 2))).sqrt
        fun t ↦ (by positivity : (0 : ℝ) < 1 + K * sfn t ^ 2).ne')
        fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    exact (contDiff_const.add (contDiff_const.mul ((contDiff_id.pow 2).sub contDiff_const))).add
      (contDiff_const.mul hdiv_cd)
  have hγ_start : γ (-1 / 10) = x₀ := by dsimp only [γ, sfn]; norm_num
  have hγ_end : γ 0 = (1 + ε) / b := by
    dsimp only [γ, sfn]
    rw [show 10 * ((0 : ℝ) + 1 / 10) = 1 by norm_num,
      show 1 + K * (1 : ℝ) ^ 2 = (V₁ / dx) ^ 2 by dsimp only [K]; ring,
      Real.sqrt_sq (div_pos (by linarith only [hV1_bounds.1]) hdx_pos).le,
      show V₁ * (1 / (V₁ / dx)) = dx by
        field_simp [(by linarith only [hV1_bounds.1] : V₁ ≠ 0), hdx_pos.ne']]
    dsimp only [dx]; field_simp [hb0.ne']; ring
  have hdγ : ∀ t : ℝ, HasDerivAt γ
      (40 * t / b + 10 * V₁ / (Real.sqrt (1 + K * sfn t ^ 2)) ^ 3) t := fun t ↦ by
    have hd1 : HasDerivAt (fun r : ℝ ↦ x₀ + (20 / b) * (r ^ 2 - 1 / 100)) (40 * t / b) t :=
      ((((hasDerivAt_pow 2 t).sub_const (1 / 100 : ℝ)).const_mul (20 / b)).const_add x₀).congr_deriv
        (by ring)
    exact (hd1.add ((hasDerivAt_s_div_sqrt hK_pos t).const_mul V₁)).congr_deriv
      (by dsimp only [sfn]; ring)
  set vfn : ℝ → ℝ := fun t ↦ 40 * t / b + 10 * V₁ / (Real.sqrt (1 + K * sfn t ^ 2)) ^ 3
  have hQ_start : horizQuadA b (-1 / 10) (γ (-1 / 10)) * vfn (-1 / 10) ^ 2 +
      2 * horizQuadB b (-1 / 10) (γ (-1 / 10)) * vfn (-1 / 10) +
      horizQuadC b (-1 / 10) (γ (-1 / 10)) = 0 := by
    have hv_start : vfn (-1 / 10) = v₀ := by dsimp only [vfn, sfn]; norm_num [V₁]; ring
    rw [hγ_start, hv_start]
    have hΔ0 := horizQuadDelta_xPlusMinus hb4 ha0
    rw [horizQuadDelta_def, ← hx₀_def] at hΔ0
    have hΔ1 : B₀ ^ 2 - A₀ * horizQuadC b (-1 / 10) x₀ = 0 := hΔ0
    have hmul : A₀ * (A₀ * v₀ ^ 2 + 2 * B₀ * v₀ + horizQuadC b (-1 / 10) x₀) =
        (A₀ * v₀ + B₀) ^ 2 - (B₀ ^ 2 - A₀ * horizQuadC b (-1 / 10) x₀) := by ring
    have hAv : A₀ * v₀ + B₀ = 0 := by
      rw [show v₀ = -B₀ / A₀ from rfl, mul_div_cancel₀ _ hA0_neg.ne, neg_add_cancel]
    rw [hAv, zero_pow two_ne_zero, hΔ1, sub_self] at hmul
    exact (mul_eq_zero.1 hmul).resolve_left hA0_neg.ne
  refine ⟨γ, hγ_smooth, hγ_start, hγ_end, fun t ht ↦ ?_⟩
  rw [(hdγ t).deriv, isNegBarrierVec_horiz_iff]
  change _ ∧ 0 ≤ horizQuadA b t (γ t) * vfn t ^ 2 + 2 * horizQuadB b t (γ t) * vfn t +
    horizQuadC b t (γ t)
  have hs_bounds : 0 ≤ sfn t ∧ sfn t ≤ 1 := ⟨by dsimp only [sfn]; linarith only [ht.1],
    by dsimp only [sfn]; linarith only [ht.2]⟩
  have hX_bounds : 3 / 4 ≤ b * γ t ∧ b * γ t ≤ 3 / 2 := by
    have hterm_nn : 0 ≤ b * V₁ * (sfn t / Real.sqrt (1 + K * sfn t ^ 2)) :=
      mul_nonneg (mul_nonneg hb0.le (by linarith only [hV1_bounds.1]))
        (div_nonneg hs_bounds.1 (Real.sqrt_nonneg _))
    have hterm_hi : b * V₁ * (sfn t / Real.sqrt (1 + K * sfn t ^ 2)) ≤ b * dx := by
      rcases eq_or_lt_of_le hs_bounds.1 with hs0 | _
      · rw [← hs0, zero_div, mul_zero]; exact mul_nonneg hb0.le hdx_pos.le
      · have hle_sq : (sfn t / Real.sqrt (1 + K * sfn t ^ 2)) ^ 2 ≤ (dx / V₁) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
          have hdV : (dx / V₁) ^ 2 * (1 + K) = 1 := by
            rw [show 1 + K = (V₁ / dx) ^ 2 by dsimp only [K]; ring]
            field_simp [(by linarith only [hV1_bounds.1] : V₁ ≠ 0), hdx_pos.ne']
          have hs2 : sfn t ^ 2 ≤ 1 := by nlinarith only [hs_bounds.1, hs_bounds.2]
          have h1s : 0 ≤ (dx / V₁) ^ 2 * (1 - sfn t ^ 2) :=
            mul_nonneg (sq_nonneg _) (by linarith only [hs2])
          have hid : (dx / V₁) ^ 2 * (1 + K * sfn t ^ 2) - sfn t ^ 2 =
              (1 - sfn t ^ 2) * (dx / V₁) ^ 2 + sfn t ^ 2 * ((dx / V₁) ^ 2 * (1 + K) - 1) := by ring
          rw [← sub_nonneg, hid, hdV, sub_self, mul_zero, add_zero]
          exact mul_nonneg (by linarith only [hs2]) (sq_nonneg _)
        have hmul := mul_le_mul_of_nonneg_left
          (le_of_pow_le_pow_left₀ two_ne_zero
            (div_nonneg hdx_pos.le (by linarith only [hV1_bounds.1])) hle_sq)
          (mul_nonneg hb0.le (by linarith only [hV1_bounds.1] : 0 ≤ V₁))
        rwa [show b * V₁ * (dx / V₁) = b * dx by
          field_simp [(by linarith only [hV1_bounds.1] : V₁ ≠ 0)]] at hmul
    have ht2 : t ^ 2 ≤ 1 / 100 := by nlinarith only [ht.1, ht.2]
    rw [show b * γ t = b * x₀ + 20 * (t ^ 2 - 1 / 100) +
      b * V₁ * (sfn t / Real.sqrt (1 + K * sfn t ^ 2)) by
        dsimp only [γ]; field_simp [hb0.ne']]
    exact ⟨by linarith only [hx0_lo, sq_nonneg t, hterm_nn],
      by linarith only [hx0_hi, hterm_hi, hdx_hi, ht2]⟩
  have hv_bounds : -4 / b ≤ vfn t ∧ vfn t ≤ 11 / 50 := by
    dsimp only [vfn]
    have hR_ge1 : 1 ≤ (Real.sqrt (1 + K * sfn t ^ 2)) ^ 3 :=
      one_le_pow₀ (Real.one_le_sqrt.2 (by linarith [mul_nonneg hK_pos.le (sq_nonneg (sfn t))]))
    have hhi_term : 10 * V₁ / (Real.sqrt (1 + K * sfn t ^ 2)) ^ 3 ≤ 10 * V₁ :=
      div_le_self (by linarith only [hV1_bounds.1]) hR_ge1
    have ht_lo : -4 / b ≤ 40 * t / b :=
      div_le_div_of_nonneg_right (by linarith only [ht.1]) hb0.le
    have hterm_nn : 0 ≤ 10 * V₁ / (Real.sqrt (1 + K * sfn t ^ 2)) ^ 3 :=
      div_nonneg (by linarith only [hV1_bounds.1]) (pow_nonneg (Real.sqrt_nonneg _) 3)
    have h40_np : 40 * t / b ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith only [ht.2]) hb0.le
    exact ⟨by linarith only [ht_lo, hterm_nn], by linarith only [hhi_term, hV1_bounds.2, h40_np]⟩
  have hsign : 0 < -2 * vfn t * t + (b + 1) * γ t := by
    have hγ_lo : 3 / (4 * b) ≤ γ t := by
      rw [div_le_iff₀ (by positivity : 0 < 4 * b)]; linarith only [hX_bounds.1]
    have hbγ : 3 / 4 ≤ (b + 1) * γ t := by
      have hm := mul_le_mul_of_nonneg_left hγ_lo (by linarith only [hb0] : 0 ≤ b + 1)
      have h1 : (b + 1) * (3 / (4 * b)) = 3 / 4 + 3 / (4 * b) := by
        field_simp [hb0.ne']
      linarith only [hm, h1, div_pos (by norm_num : (0 : ℝ) < 3) (by positivity : 0 < 4 * b)]
    have h4b : -1 / 250 ≤ -4 / b := by
      rw [show (-1 / 250 : ℝ) = -(4 / 1000) by norm_num, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb1000
    nlinarith only [ht.1, ht.2, hv_bounds.1, hv_bounds.2, h4b, hbγ]
  refine ⟨hsign, ?_⟩
  rcases eq_or_lt_of_le hs_bounds.1 with hs0 | hs_pos
  · have ht0 : t = -1 / 10 := by dsimp only [sfn] at hs0; linarith only [hs0]
    rw [ht0]; exact hQ_start.ge
  set t_split := -1 / 10 + 3 / (40 * Real.sqrt K)
  rcases le_or_gt t t_split with ht_reg1 | ht_reg2
  · set s := sfn t; set u := Real.sqrt K * s; set R := Real.sqrt (1 + K * s ^ 2); set w := 1 / R
    have hu_pos : 0 < u := mul_pos (Real.sqrt_pos.mpr hK_pos) hs_pos
    have hu_hi : u ≤ 3 / 4 := by
      have ht_le : t + 1 / 10 ≤ 3 / (40 * Real.sqrt K) := by
        dsimp only [t_split] at ht_reg1; linarith only [ht_reg1]
      have hm := mul_le_mul_of_nonneg_left ht_le
        (mul_nonneg (Real.sqrt_nonneg K) (by norm_num : (0 : ℝ) ≤ 10))
      have heq : Real.sqrt K * 10 * (3 / (40 * Real.sqrt K)) = 3 / 4 := by
        field_simp [(Real.sqrt_pos.mpr hK_pos).ne']; ring
      dsimp only [u, s, sfn]; linarith only [hm, heq]
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hw_pos : 0 < w := div_pos one_pos hR_pos
    have hw2 : w ^ 2 = 1 / (1 + u ^ 2) := by
      rw [show w ^ 2 = 1 / R ^ 2 by dsimp only [w]; rw [div_pow, one_pow],
        show R ^ 2 = 1 + K * s ^ 2 by dsimp only [R]; exact Real.sq_sqrt (by positivity),
        show u ^ 2 = K * s ^ 2 by dsimp only [u]; rw [mul_pow, Real.sq_sqrt hK_pos.le]]
    have h1R : 1 ≤ R := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [mul_nonneg hK_pos.le (sq_nonneg s)])
    have hw_bounds : 4 / 5 ≤ w ∧ w ≤ 1 :=
      ⟨le_of_pow_le_pow_left₀ two_ne_zero hw_pos.le
          (by rw [hw2, le_div_iff₀ (by positivity)]; nlinarith only [hu_pos, hu_hi]),
        div_le_one_of_le₀ h1R hR_pos.le⟩
    have hs_u : s ≤ (30 / b) * u := by
      have hm := mul_le_mul_of_nonneg_right hsqrtK_lo hs_pos.le
      rw [show (30 / b) * u = (30 * u) / b by ring, le_div_iff₀ hb0]
      dsimp only [u] at hm ⊢; linarith only [hm]
    have hVK_gt : 1 ≤ (V₁ / dx) / Real.sqrt K := by
      rw [one_le_div (Real.sqrt_pos.mpr hK_pos)]
      exact le_of_pow_le_pow_left₀ two_ne_zero
        (div_nonneg (by linarith only [hV1_bounds.1]) hdx_pos.le)
        (by rw [Real.sq_sqrt hK_pos.le]; dsimp only [K]; linarith)
    have hVK_hi : (V₁ / dx) / Real.sqrt K ≤ 1001 / 1000 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hK_pos)]
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt hK_pos.le]; dsimp only [K]; nlinarith only [hK_lo]
    have hbVs : (23 / 100 : ℝ) * u ≤ b * V₁ * s ∧ b * V₁ * s ≤ (501 / 1000 : ℝ) * u := by
      rw [show b * V₁ * s = (b * dx) * ((V₁ / dx) / Real.sqrt K) * u by
        dsimp only [u]; field_simp [hb0.ne', hdx_pos.ne', (Real.sqrt_pos.mpr hK_pos).ne']]
      exact ⟨mul_le_mul_of_nonneg_right
          (by nlinarith only [mul_le_mul hdx_lo hVK_gt (by norm_num) (by linarith only [hdx_lo])])
          hu_pos.le,
        mul_le_mul_of_nonneg_right
          (by nlinarith only [mul_le_mul hdx_hi hVK_hi (by positivity) (by norm_num)]) hu_pos.le⟩
    have ht_shift1 : t + 1 / 10 ≤ (3 / b) * u := by
      have h1 : 10 * (t + 1 / 10) = s := rfl
      have h2 : (30 / b) * u = 10 * ((3 / b) * u) := by ring
      linarith only [h1, h2, hs_u]
    have h3b1 : (3 / b) * u ≤ (3 / 1000 : ℝ) * u :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb1000)
        hu_pos.le
    have ht2_diff : -(3 / 5000 : ℝ) * u ≤ t ^ 2 - 1 / 100 ∧ t ^ 2 - 1 / 100 ≤ 0 := by
      rw [show t ^ 2 - 1 / 100 = (t + 1 / 10) * (t - 1 / 10) by ring]
      exact ⟨by nlinarith only [ht.1, ht.2, ht_shift1, h3b1, hu_pos],
        by nlinarith only [ht.1, ht.2]⟩
    have hX_shift : (43 / 250 : ℝ) * u ≤ b * γ t - b * x₀ ∧
        b * γ t - b * x₀ ≤ (501 / 1000 : ℝ) * u := by
      have hbVsw : (46 / 250 : ℝ) * u ≤ b * V₁ * s * w ∧ b * V₁ * s * w ≤ (501 / 1000 : ℝ) * u :=
        ⟨by nlinarith only [hbVs.1, hw_bounds.1, hw_pos, hu_pos],
          by nlinarith only [hbVs.2, hw_bounds.2, hw_pos, hu_pos]⟩
      rw [show b * γ t - b * x₀ = 20 * (t ^ 2 - 1 / 100) + b * V₁ * s * w by
        dsimp only [γ, s, w, R]; field_simp [hb0.ne', hR_pos.ne']; ring]
      exact ⟨by linarith only [ht2_diff.1, hbVsw.1], by linarith only [ht2_diff.2, hbVsw.2]⟩
    have hρ0 : rhoOnConePoly b (-1 / 10) x₀ = 0 :=
      (mem_omegaBoundarySet_iff b (-1 / 10) x₀).1
        (hx₀_def ▸ xPlusMinus_mem_omegaBoundarySet hb4 ha0)
    have hv_eq_w : vfn t = 40 * t / b + 10 * V₁ * w ^ 3 := by
      dsimp only [vfn, w, R, s]; field_simp [hR_pos.ne']
    have hv_reg1 : 9 / 100 ≤ vfn t ∧ vfn t ≤ 11 / 50 := by
      have hw3_lo : 64 / 125 ≤ w ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 5) hw_bounds.1 3; linarith only [this]
      have h4b : -4 / 1000 ≤ 40 * t / b := by
        rw [le_div_iff₀ hb0]; nlinarith only [ht.1, hb1000]
      exact ⟨by rw [hv_eq_w]; nlinarith only [hV1_bounds.1, hw3_lo, h4b], hv_bounds.2⟩
    exact breach_region1 hb1000 ht rfl hs_u hu_pos hu_hi rfl rfl rfl hA0_neg hA0_lo.1
      (by linarith only [hV1_bounds.1]) hV1_bounds.2 rfl ⟨hx0_lo, hx0_hi⟩ hρ0
      ⟨by linarith only [hx0_lo, hX_shift.1, hu_pos], by linarith only [hx0_hi, hX_shift.2, hu_hi]⟩
      hX_shift.1 hX_shift.2 hv_eq_w hv_reg1 hw_pos hw_bounds.2 hw2
  · exact breach_region2 hb1000 hbε hε0 ht rfl hs_bounds.2
      (by dsimp only [t_split] at ht_reg2
          rw [show 3 / (4 * Real.sqrt K) = 10 * (3 / (40 * Real.sqrt K)) by ring]
          linarith only [ht_reg2])
      hx0_lo rfl hdx_pos hdx_hi (by linarith only [hV1_bounds.1]) hV1_bounds.2 hK_lo rfl hsqrtK_lo
      rfl hX_bounds.2 rfl

end Papers.arxiv_2402_16571

end
