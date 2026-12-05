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

public import Papers.arxiv_2402_16571.OmegaRegions

/-!
# Horizontal Barriers, `x_{+-}`, and Hyperbolic Barriers

Formalizes the horizontal `v₁ = 1` barrier characterization (`subsec:horizontal`, `eq:Criterion3`),
the upper-inner boundary branch `xPlusMinus` (`x_{+-}`, `eq:BoxEstimate`), statement-discrepancy
witnesses on `∂Ω⁺` and `eq:HoelderVectorField`, and the hyperbolic barrier (`lem:HyperbolicBarrier`,
`eq:ConfirmHyperbolicBarrier`, `b = 8` and `b ≥ 8` barrier proofs) of
`main.tex` (`arXiv:2402.16571v1`).

## Main declarations

* `horizG`, `horizQuadA`, `horizQuadB`, `horizQuadC`, `horizQuadDelta`, `eq_Criterion3`,
  `horizQuadDelta_eq`, `horizQuadDelta_eq_horizG_mul_rhoOnConePoly`.
* `xPlusMinus`, `xPlusMinus_zero`, `xPlusMinus_mem_omegaBoundarySet`, `horizQuadDelta_xPlusMinus`,
  `strictAntiOn_xPlusMinus`, `strictMonoOn_xPlusMinus`, `eq_BoxEstimate`, `xPlusMinus_mem_Ioo_box`.
* `erratum_omegaPlusBoundary_timelike`, `erratum_b8_quad_interp_not_barrier`,
  `erratum_hoelderVectorField_num_ne`, `erratum_hoelderVectorField_third_fraction_ne_of`,
  `erratum_hoelderVectorField_third_fraction_ne`.
* `hyperbolicBarrier`, `confirmHyperbolicBarrierPoly`, `eq_ConfirmHyperbolicBarrier`,
  `lem_HyperbolicBarrier`, `erratum_hyperbolicBarrier_a_zero`,
  `erratum_hyperbolicBarrier_uniform_b_false`, `isNegBarrierVec_hyperbolicBarrier_eight`,
  `isNegBarrierVec_hyperbolicBarrier_two_of_ge_eight`.

## Formalization Notes

* At `b = 8, t = -1 / 10`, `(1, deriv (xPlusMinus 8) (-1 / 10))` is strictly `C₁`-timelike
  (`erratum_omegaPlusBoundary_timelike`), and `x_{+-}(t) + a (t + 1 / 10)²` fails `eq:Criterion3`
  at `t = -1 / 10` for all `a : ℝ` (`erratum_b8_quad_interp_not_barrier`).
* In `eq:HoelderVectorField` (`l. 913`), `-B` has coefficient `4(b + 1)` rather than `2(b + 1)`
  (`erratum_hoelderVectorField_num_ne`), and the third fraction negates `D` and the denominator
  without negating `x t (2b + 1 - b² x² - t²)` (`erratum_hoelderVectorField_third_fraction_ne`).
* In `lem:HyperbolicBarrier` (`ll. 821--825`, `l. 882`), `a` must satisfy `a > 1` and be fixed
  before choosing `b₀`; at `a = 0` (`erratum_hyperbolicBarrier_a_zero`) or when `b₀` is chosen
  uniformly before `a > 1` (`erratum_hyperbolicBarrier_uniform_b_false`), the barrier fails for
  large `t`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Real Set Topology
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2402_16571

/-! ### 1. Horizontal Barrier Characterization and `x_{+-}` (`subsec:horizontal`) -/

section HorizontalCharacterization

/-- Squared reduced gradient norm `G(b, t, x) = t² + b² x² + 1` (`subsec:horizontal`, l. 772). -/
def horizG (b t x : ℝ) : ℝ := t ^ 2 + b ^ 2 * x ^ 2 + 1
theorem horizG_def (b t x : ℝ) : horizG b t x = t ^ 2 + b ^ 2 * x ^ 2 + 1 := rfl

/-- Quadratic leading coefficient `A(b, t, x) = 8 t² - (1 + t²) G` in `eq:Criterion3`. -/
def horizQuadA (b t x : ℝ) : ℝ := 8 * t ^ 2 - (1 + t ^ 2) * horizG b t x
theorem horizQuadA_def (b t x : ℝ) : horizQuadA b t x = 8 * t ^ 2 - (1 + t ^ 2) * horizG b t x :=
  rfl

/-- Linear half-coefficient `B(b, t, x) = x t (-4(b + 1) + G)` in `eq:Criterion3`. -/
def horizQuadB (b t x : ℝ) : ℝ := x * t * (-4 * (b + 1) + horizG b t x)
theorem horizQuadB_def (b t x : ℝ) : horizQuadB b t x = x * t * (-4 * (b + 1) + horizG b t x) :=
  rfl

/-- Constant coefficient `C(b, t, x) = 2(b + 1)² x² - (1 + x²) G` in `eq:Criterion3`. -/
def horizQuadC (b t x : ℝ) : ℝ := 2 * (b + 1) ^ 2 * x ^ 2 - (1 + x ^ 2) * horizG b t x
theorem horizQuadC_def (b t x : ℝ) :
    horizQuadC b t x = 2 * (b + 1) ^ 2 * x ^ 2 - (1 + x ^ 2) * horizG b t x := rfl

/-- Reduced discriminant `Δ(b, t, x) = B² - A C` of `eq:Criterion3` (`main.tex`, l. 786). -/
def horizQuadDelta (b t x : ℝ) : ℝ := horizQuadB b t x ^ 2 - horizQuadA b t x * horizQuadC b t x
theorem horizQuadDelta_def (b t x : ℝ) :
    horizQuadDelta b t x = horizQuadB b t x ^ 2 - horizQuadA b t x * horizQuadC b t x := rfl

/-- `horizG` is strictly positive everywhere. -/
theorem horizG_pos (b t x : ℝ) : 0 < horizG b t x := by rw [horizG_def]; positivity

/-- Algebraic rearrangement `eq:Criterion3` (`main.tex`, ll. 774--782). -/
theorem eq_Criterion3 (b t x v : ℝ) :
    2 * (-2 * v * t + (b + 1) * x) ^ 2 - (1 + v ^ 2 + (x - v * t) ^ 2) * horizG b t x =
      horizQuadA b t x * v ^ 2 + 2 * horizQuadB b t x * v + horizQuadC b t x := by
  simp only [horizQuadA_def, horizQuadB_def, horizQuadC_def, horizG_def]; ring

/-- Horizontal `v₁ = 1` non-timelikeness characterization via `eq:Criterion3`. -/
theorem not_isProjTimelike_horiz_iff (b t x v : ℝ) :
    ¬ IsProjTimelike b 2 t x 1 v ↔
      0 ≤ horizQuadA b t x * v ^ 2 + 2 * horizQuadB b t x * v + horizQuadC b t x := by
  rw [criterionC2_nonTimelike_iff (Or.inl one_ne_zero), ← sub_nonneg]
  have h := eq_Criterion3 b t x v; rw [horizG_def] at h
  exact ⟨fun h0 ↦ by linarith, fun h0 ↦ by linarith⟩

/-- Strict positivity of `eq:Criterion3` implies `C₁`-spacelikeness of `(1, v)`. -/
theorem isProjSpacelike_horiz_of_pos {b t x v : ℝ}
    (h : 0 < horizQuadA b t x * v ^ 2 + 2 * horizQuadB b t x * v + horizQuadC b t x) :
    IsProjSpacelike b 2 t x 1 v := by
  refine criterionC2_spacelike_of_gt (Or.inl one_ne_zero) ?_
  have heq := eq_Criterion3 b t x v; rw [horizG_def] at heq; linarith

/-- Horizontal `v₁ = 1` negative-barrier characterization via `eq:Criterion3`. -/
theorem isNegBarrierVec_horiz_iff (b t x v : ℝ) :
    IsNegBarrierVec b t x 1 v ↔ 0 < -2 * v * t + (b + 1) * x ∧
      0 ≤ horizQuadA b t x * v ^ 2 + 2 * horizQuadB b t x * v + horizQuadC b t x := by
  rw [isNegBarrierVec_iff]
  have heq := eq_Criterion3 b t x v; rw [horizG_def] at heq
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Midnight-formula slope interval `[v_-, v_+]` for non-timelike tangents (`main.tex` l. 784). -/
theorem horiz_quad_nonneg_iff_mem_Icc {b t x : ℝ} (hA : horizQuadA b t x < 0)
    (hΔ : 0 ≤ horizQuadDelta b t x) (v : ℝ) :
    0 ≤ horizQuadA b t x * v ^ 2 + 2 * horizQuadB b t x * v + horizQuadC b t x ↔
      v ∈ Icc ((-horizQuadB b t x + Real.sqrt (horizQuadDelta b t x)) / horizQuadA b t x)
        ((-horizQuadB b t x - Real.sqrt (horizQuadDelta b t x)) / horizQuadA b t x) := by
  have hfac : horizQuadA b t x *
      (horizQuadA b t x * v ^ 2 + 2 * horizQuadB b t x * v + horizQuadC b t x) =
      (horizQuadA b t x * v + horizQuadB b t x) ^ 2 - horizQuadDelta b t x := by
    rw [horizQuadDelta_def]; ring
  have hmul : 0 ≤ horizQuadA b t x * v ^ 2 + 2 * horizQuadB b t x * v + horizQuadC b t x ↔
      horizQuadA b t x *
        (horizQuadA b t x * v ^ 2 + 2 * horizQuadB b t x * v + horizQuadC b t x) ≤ 0 :=
    ⟨fun h ↦ mul_nonpos_of_nonpos_of_nonneg hA.le h, fun h ↦ nonneg_of_mul_nonpos_right h hA⟩
  rw [hmul, hfac, sub_nonpos]
  nth_rw 1 [← Real.sq_sqrt hΔ]
  rw [sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg _), abs_le, mem_Icc,
    div_le_iff_of_neg hA, le_div_iff_of_neg hA]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- When `horizQuadA < 0` and `horizQuadDelta < 0`, no horizontal non-timelike vector exists. -/
theorem horiz_quad_neg_of_delta_neg {b t x : ℝ} (hA : horizQuadA b t x < 0)
    (hΔ : horizQuadDelta b t x < 0) (v : ℝ) :
    horizQuadA b t x * v ^ 2 + 2 * horizQuadB b t x * v + horizQuadC b t x < 0 := by
  have hfac : horizQuadA b t x *
      (horizQuadA b t x * v ^ 2 + 2 * horizQuadB b t x * v + horizQuadC b t x) =
      (horizQuadA b t x * v + horizQuadB b t x) ^ 2 - horizQuadDelta b t x := by
    rw [horizQuadDelta_def]; ring
  exact neg_of_mul_pos_right
    (by rw [hfac]; nlinarith [sq_nonneg (horizQuadA b t x * v + horizQuadB b t x)]) hA.le

/-- Quartic factorization of `horizQuadDelta` (`main.tex`, ll. 790--793). -/
theorem horizQuadDelta_eq (b t x : ℝ) :
    horizQuadDelta b t x = -horizG b t x *
      (x ^ 4 * b ^ 2 - x ^ 2 * ((b ^ 2 - 4 * b + 1) * (1 + t ^ 2) + 8 * b) +
        (t ^ 4 - 6 * t ^ 2 + 1)) := by
  simp only [horizQuadDelta_def, horizQuadA_def, horizQuadB_def, horizQuadC_def, horizG_def]; ring

/-- Relation `Δ = G · rhoOnConePoly` linking `horizQuadDelta` to `∂Ω` (`eq:RhoOnCone`). -/
theorem horizQuadDelta_eq_horizG_mul_rhoOnConePoly (b t x : ℝ) :
    horizQuadDelta b t x = horizG b t x * rhoOnConePoly b t x := by
  rw [horizQuadDelta_eq, horizG_def, rhoOnConePoly_def]; ring

/-- Upper-inner branch `x_{+-}(t)` of `∂Ω⁺` (`subsec:horizontal`, `main.tex`, ll. 796--798). -/
def xPlusMinus (b t : ℝ) : ℝ :=
  let φ := (b ^ 2 - 4 * b + 1) * (1 + t ^ 2) + 8 * b
  let ψ := 4 * b ^ 2 * (t ^ 4 - 6 * t ^ 2 + 1)
  Real.sqrt (φ - Real.sqrt (φ ^ 2 - ψ)) / (Real.sqrt 2 * b)

theorem xPlusMinus_def (b t : ℝ) :
    xPlusMinus b t =
      let φ := (b ^ 2 - 4 * b + 1) * (1 + t ^ 2) + 8 * b
      let ψ := 4 * b ^ 2 * (t ^ 4 - 6 * t ^ 2 + 1)
      Real.sqrt (φ - Real.sqrt (φ ^ 2 - ψ)) / (Real.sqrt 2 * b) := rfl

private theorem quartic_t_factor (t : ℝ) :
    t ^ 4 - 6 * t ^ 2 + 1 = (t ^ 2 - (Real.sqrt 2 - 1) ^ 2) * (t ^ 2 - (Real.sqrt 2 + 1) ^ 2) := by
  calc t ^ 4 - 6 * t ^ 2 + 1
      = t ^ 4 - (2 * Real.sqrt 2 ^ 2 + 2) * t ^ 2 + (Real.sqrt 2 ^ 2 - 1) ^ 2 := by
        rw [Real.sq_sqrt zero_le_two]; ring
    _ = (t ^ 2 - (Real.sqrt 2 - 1) ^ 2) * (t ^ 2 - (Real.sqrt 2 + 1) ^ 2) := by ring

private theorem sqrt2_bounds : (1414 : ℝ) / 1000 < Real.sqrt 2 ∧ Real.sqrt 2 < 1415 / 1000 :=
  ⟨lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) (by rw [Real.sq_sqrt zero_le_two]; norm_num),
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [Real.sq_sqrt zero_le_two]; norm_num)⟩

private theorem quartic_t_bounds {t : ℝ} (ht : |t| ≤ Real.sqrt 2 - 1) :
    0 ≤ t ^ 4 - 6 * t ^ 2 + 1 ∧ t ^ 4 - 6 * t ^ 2 + 1 ≤ 1 := by
  obtain ⟨hs1, hs2⟩ := sqrt2_bounds
  have ht2 : t ^ 2 ≤ (Real.sqrt 2 - 1) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hlt : (Real.sqrt 2 - 1) ^ 2 < (Real.sqrt 2 + 1) ^ 2 := by nlinarith
  refine ⟨by
      rw [quartic_t_factor]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith), ?_⟩
  have ht1 : t ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg t]

private theorem xPlusMinus_radicand_props {b t : ℝ} (hb : 4 ≤ b) (ht : |t| ≤ Real.sqrt 2 - 1) :
    let φ := (b ^ 2 - 4 * b + 1) * (1 + t ^ 2) + 8 * b
    let ψ := 4 * b ^ 2 * (t ^ 4 - 6 * t ^ 2 + 1)
    let R := Real.sqrt (φ ^ 2 - ψ)
    0 < φ ∧ 0 ≤ ψ ∧ 0 < φ ^ 2 - ψ ∧ 0 < R ∧ R ≤ φ ∧ 0 ≤ φ - R ∧ 0 < φ + R ∧
      xPlusMinus b t ^ 2 = (φ - R) / (2 * b ^ 2) ∧
      xPlusMinus b t ^ 2 = 2 * (t ^ 4 - 6 * t ^ 2 + 1) / (φ + R) := by
  set φ := (b ^ 2 - 4 * b + 1) * (1 + t ^ 2) + 8 * b
  set ψ := 4 * b ^ 2 * (t ^ 4 - 6 * t ^ 2 + 1)
  set R := Real.sqrt (φ ^ 2 - ψ)
  obtain ⟨hq0, hq1⟩ := quartic_t_bounds ht
  have hb0 : 0 < b := by linarith
  have hb4 : 0 < b ^ 2 - 4 * b + 1 := by nlinarith
  have hφ_ge : b ^ 2 + 4 * b + 1 ≤ φ := by dsimp only [φ]; nlinarith [sq_nonneg t]
  have hφ_pos : 0 < φ := by nlinarith
  have hψ_nn : 0 ≤ ψ := mul_nonneg (by positivity) hq0
  have hψ_le : ψ ≤ 4 * b ^ 2 := by dsimp only [ψ]; nlinarith
  have hrad : 0 < φ ^ 2 - ψ := by nlinarith
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hrad
  have hR_sq : R ^ 2 = φ ^ 2 - ψ := Real.sq_sqrt hrad.le
  have hR_le : R ≤ φ := by nlinarith
  have hdiff : 0 ≤ φ - R := sub_nonneg.mpr hR_le
  have hsum : 0 < φ + R := add_pos hφ_pos hR_pos
  have hsq1 : xPlusMinus b t ^ 2 = (φ - R) / (2 * b ^ 2) := by
    rw [xPlusMinus_def, div_pow, mul_pow, Real.sq_sqrt hdiff, Real.sq_sqrt zero_le_two]
  have hsq2 : xPlusMinus b t ^ 2 = 2 * (t ^ 4 - 6 * t ^ 2 + 1) / (φ + R) := by
    rw [hsq1]
    have hprod : (φ - R) * (φ + R) = 4 * b ^ 2 * (t ^ 4 - 6 * t ^ 2 + 1) := by
      dsimp only [ψ] at hR_sq; nlinarith
    field_simp [hb0.ne', hsum.ne']; linear_combination hprod
  exact ⟨hφ_pos, hψ_nn, hrad, hR_pos, hR_le, hdiff, hsum, hsq1, hsq2⟩

/-- Even symmetry `x_{+-}(b, -t) = x_{+-}(b, t)`. -/
theorem xPlusMinus_neg (b t : ℝ) : xPlusMinus b (-t) = xPlusMinus b t := by
  simp only [xPlusMinus_def, neg_sq, Even.neg_pow (by decide : Even 4)]

/-- At `t = 0`, `xPlusMinus b 0` coincides with `underlineBeta b` (`b > 0`). -/
theorem xPlusMinus_zero {b : ℝ} (hb : 0 < b) : xPlusMinus b 0 = underlineBeta b := by
  set P := b ^ 2 + 4 * b + 1; set R := Real.sqrt (P ^ 2 - 4 * b ^ 2)
  have hrad : 0 < P ^ 2 - 4 * b ^ 2 := by dsimp only [P]; nlinarith
  have hR0 : 0 < R := Real.sqrt_pos.mpr hrad
  have hR2 : R ^ 2 = P ^ 2 - 4 * b ^ 2 := Real.sq_sqrt hrad.le
  have hdiff : 0 < P - R := sub_pos.mpr (by nlinarith [sq_pos_of_pos hb, show 0 < P by positivity])
  have hx_eq : xPlusMinus b 0 = Real.sqrt (P - R) / (Real.sqrt 2 * b) := by
    rw [xPlusMinus_def, show (b ^ 2 - 4 * b + 1) * (1 + (0 : ℝ) ^ 2) + 8 * b = P by
      dsimp only [P]; ring,
      show 4 * b ^ 2 * ((0 : ℝ) ^ 4 - 6 * (0 : ℝ) ^ 2 + 1) = 4 * b ^ 2 by ring]
  have hx_pos : 0 < xPlusMinus b 0 := by
    rw [hx_eq]; exact div_pos (Real.sqrt_pos.mpr hdiff) (by positivity)
  have hx2 : xPlusMinus b 0 ^ 2 = (P - R) / (2 * b ^ 2) := by
    rw [hx_eq, div_pow, mul_pow, Real.sq_sqrt hdiff.le, Real.sq_sqrt zero_le_two]
  have hx_root : b ^ 2 * xPlusMinus b 0 ^ 4 - P * xPlusMinus b 0 ^ 2 + 1 = 0 := by
    rw [show xPlusMinus b 0 ^ 4 = (xPlusMinus b 0 ^ 2) ^ 2 by ring, hx2]
    field_simp [hb.ne']; linear_combination hR2
  have hu_bd :=
    (mem_omegaBoundarySet_iff b 0 (underlineBeta b)).1 (underlineBeta_mem_omegaBoundarySet hb)
  have hv_bd :=
    (mem_omegaBoundarySet_iff b 0 (overlineBeta b)).1 (overlineBeta_mem_omegaBoundarySet hb)
  rw [rhoOnConePoly_zero_left_eq, neg_eq_zero] at hu_bd hv_bd
  have huv := underlineBeta_lt_overlineBeta hb
  have hv_gt : 1 / b < overlineBeta b ^ 2 := by
    rw [← underlineBeta_mul_overlineBeta hb]; nlinarith [underlineBeta_pos hb]
  have hx_lt : xPlusMinus b 0 ^ 2 < 1 / b := by
    rw [hx2, div_lt_div_iff₀ (by positivity) hb]
    have hPR' : P - 2 * b < R :=
      lt_of_pow_lt_pow_left₀ 2 hR0.le (by rw [hR2]; dsimp only [P]; nlinarith)
    nlinarith
  have hsum_uv : b ^ 2 * (underlineBeta b ^ 2 + overlineBeta b ^ 2) = P := by
    have hsub : (underlineBeta b ^ 2 - overlineBeta b ^ 2) *
        (b ^ 2 * (underlineBeta b ^ 2 + overlineBeta b ^ 2) - P) = 0 := by
      dsimp only [P]; linear_combination hu_bd - hv_bd
    exact sub_eq_zero.1 ((mul_eq_zero.1 hsub).resolve_left (by nlinarith [underlineBeta_pos hb]))
  have hfac_x : b ^ 2 * (xPlusMinus b 0 ^ 2 - underlineBeta b ^ 2) *
      (xPlusMinus b 0 ^ 2 - overlineBeta b ^ 2) = 0 := by
    have h1 : b ^ 2 * xPlusMinus b 0 ^ 4 - P * xPlusMinus b 0 ^ 2 -
        (b ^ 2 * underlineBeta b ^ 4 - P * underlineBeta b ^ 2) = 0 := by
      dsimp only [P] at hx_root hu_bd ⊢; linarith
    linear_combination h1 - (xPlusMinus b 0 ^ 2 - underlineBeta b ^ 2) * hsum_uv
  have hsq_eq : xPlusMinus b 0 ^ 2 = underlineBeta b ^ 2 :=
    sub_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 hfac_x).resolve_right (by linarith))).resolve_left
      (pow_ne_zero 2 hb.ne'))
  exact (sq_eq_sq₀ hx_pos.le (underlineBeta_pos hb).le).1 hsq_eq

/-- At the inner `x₁`-apex `√2 - 1`, `xPlusMinus b (√2 - 1) = 0` for `b ≥ 0`. -/
theorem xPlusMinus_sqrt_two_sub_one {b : ℝ} (hb : 0 ≤ b) :
    xPlusMinus b (Real.sqrt 2 - 1) = 0 := by
  rw [xPlusMinus_def]
  have h0 : (Real.sqrt 2 - 1) ^ 4 - 6 * (Real.sqrt 2 - 1) ^ 2 + 1 = 0 := by
    rw [quartic_t_factor]; ring
  obtain ⟨hs1, hs2⟩ := sqrt2_bounds
  have hφ_nn : 0 ≤ (b ^ 2 - 4 * b + 1) * (1 + (Real.sqrt 2 - 1) ^ 2) + 8 * b := by
    have hc : (b ^ 2 - 4 * b + 1) * (1 + (Real.sqrt 2 - 1) ^ 2) + 8 * b =
        (4 - 2 * Real.sqrt 2) * b ^ 2 + (8 * Real.sqrt 2 - 8) * b + (4 - 2 * Real.sqrt 2) := by
      calc (b ^ 2 - 4 * b + 1) * (1 + (Real.sqrt 2 - 1) ^ 2) + 8 * b
          = (b ^ 2 - 4 * b + 1) * (2 + Real.sqrt 2 ^ 2 - 2 * Real.sqrt 2) + 8 * b := by ring
        _ = (4 - 2 * Real.sqrt 2) * b ^ 2 + (8 * Real.sqrt 2 - 8) * b + (4 - 2 * Real.sqrt 2) := by
          rw [Real.sq_sqrt zero_le_two]; ring
    rw [hc]
    exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (sq_nonneg b))
      (mul_nonneg (by linarith) hb)) (by linarith)
  simp only [h0, mul_zero, sub_zero, Real.sqrt_sq hφ_nn, sub_self, Real.sqrt_zero, zero_div]

/-- At the inner `x₁`-apex `-(√2 - 1)`, `xPlusMinus b (-(√2 - 1)) = 0` for `b ≥ 0`. -/
theorem xPlusMinus_neg_sqrt_two_sub_one {b : ℝ} (hb : 0 ≤ b) :
    xPlusMinus b (-(Real.sqrt 2 - 1)) = 0 := by
  rw [xPlusMinus_neg, xPlusMinus_sqrt_two_sub_one hb]

/-- `horizQuadDelta` vanishes identically along `(t, xPlusMinus b t)` (`4 ≤ b`, `|t| ≤ √2 - 1`). -/
theorem horizQuadDelta_xPlusMinus {b t : ℝ} (hb : 4 ≤ b) (ht : |t| ≤ Real.sqrt 2 - 1) :
    horizQuadDelta b t (xPlusMinus b t) = 0 := by
  obtain ⟨_, _, hrad, _, _, _, _, hsq1, _⟩ := xPlusMinus_radicand_props hb ht
  set φ := (b ^ 2 - 4 * b + 1) * (1 + t ^ 2) + 8 * b
  set ψ := 4 * b ^ 2 * (t ^ 4 - 6 * t ^ 2 + 1)
  set R := Real.sqrt (φ ^ 2 - ψ)
  have hR2 : R ^ 2 = φ ^ 2 - ψ := Real.sq_sqrt hrad.le
  rw [horizQuadDelta_eq, show xPlusMinus b t ^ 4 = (xPlusMinus b t ^ 2) ^ 2 by ring, hsq1]
  have hq : ((φ - R) / (2 * b ^ 2)) ^ 2 * b ^ 2 - ((φ - R) / (2 * b ^ 2)) * φ +
      (t ^ 4 - 6 * t ^ 2 + 1) = 0 := by
    field_simp [(by linarith : b ≠ 0)]; dsimp only [ψ] at hR2; linear_combination hR2
  change -horizG b t (xPlusMinus b t) * _ = 0; rw [hq, mul_zero]

/-- `(t, xPlusMinus b t)` lies on `∂Ω` (`omegaBoundarySet b`) for `4 ≤ b` and `|t| ≤ √2 - 1`. -/
theorem xPlusMinus_mem_omegaBoundarySet {b t : ℝ} (hb : 4 ≤ b) (ht : |t| ≤ Real.sqrt 2 - 1) :
    (t, xPlusMinus b t) ∈ omegaBoundarySet b := by
  rw [mem_omegaBoundarySet_iff]
  have hΔ := horizQuadDelta_xPlusMinus hb ht; rw [horizQuadDelta_eq_horizG_mul_rhoOnConePoly] at hΔ
  exact (mul_eq_zero.1 hΔ).resolve_left (horizG_pos b t (xPlusMinus b t)).ne'

/-- `xPlusMinus b` is strictly decreasing on `[0, √2 - 1]` for `4 ≤ b`
(`main.tex`, ll. 799--801). -/
theorem strictAntiOn_xPlusMinus {b : ℝ} (hb : 4 ≤ b) :
    StrictAntiOn (xPlusMinus b) (Icc 0 (Real.sqrt 2 - 1)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have ha₁ : |t₁| ≤ Real.sqrt 2 - 1 := by rw [abs_of_nonneg ht₁.1]; exact ht₁.2
  have ha₂ : |t₂| ≤ Real.sqrt 2 - 1 := by rw [abs_of_nonneg ht₂.1]; exact ht₂.2
  obtain ⟨_, _, hrad₁, _, _, _, hsum₁, _, hsq₁⟩ := xPlusMinus_radicand_props hb ha₁
  obtain ⟨_, _, _, _, _, _, hsum₂, _, hsq₂⟩ := xPlusMinus_radicand_props hb ha₂
  have ht_sq : t₁ ^ 2 < t₂ ^ 2 := pow_lt_pow_left₀ hlt ht₁.1 two_ne_zero
  obtain ⟨_, hs2⟩ := sqrt2_bounds
  have ht₂_le : t₂ ^ 2 ≤ 1 := by have := pow_le_pow_left₀ ht₂.1 ht₂.2 2; nlinarith
  have hq_gt : t₂ ^ 4 - 6 * t₂ ^ 2 + 1 < t₁ ^ 4 - 6 * t₁ ^ 2 + 1 := by nlinarith
  have hq₂_nn : 0 ≤ t₂ ^ 4 - 6 * t₂ ^ 2 + 1 := (quartic_t_bounds ha₂).1
  have hb4 : 0 < b ^ 2 - 4 * b + 1 := by nlinarith
  have hφ_lt : (b ^ 2 - 4 * b + 1) * (1 + t₁ ^ 2) + 8 * b <
      (b ^ 2 - 4 * b + 1) * (1 + t₂ ^ 2) + 8 * b := by
    linarith [mul_lt_mul_of_pos_left (add_lt_add_left ht_sq 1) hb4]
  have hφ_nn : 0 ≤ (b ^ 2 - 4 * b + 1) * (1 + t₁ ^ 2) + 8 * b := by positivity
  have hφ_sq : ((b ^ 2 - 4 * b + 1) * (1 + t₁ ^ 2) + 8 * b) ^ 2 <
      ((b ^ 2 - 4 * b + 1) * (1 + t₂ ^ 2) + 8 * b) ^ 2 := sq_lt_sq' (by linarith) hφ_lt
  have hψ_gt : 4 * b ^ 2 * (t₂ ^ 4 - 6 * t₂ ^ 2 + 1) <
      4 * b ^ 2 * (t₁ ^ 4 - 6 * t₁ ^ 2 + 1) := mul_lt_mul_of_pos_left hq_gt (by positivity)
  have hR_lt := Real.sqrt_lt_sqrt hrad₁.le (sub_lt_sub hφ_sq hψ_gt)
  have hsum_lt := add_lt_add hφ_lt hR_lt
  have hsq_lt : xPlusMinus b t₂ ^ 2 < xPlusMinus b t₁ ^ 2 := by
    rw [hsq₁, hsq₂, div_lt_div_iff₀ hsum₂ hsum₁]
    exact (mul_le_mul_of_nonneg_left hsum_lt.le (by linarith)).trans_lt
      (mul_lt_mul_of_pos_right (by linarith) hsum₂)
  exact lt_of_pow_lt_pow_left₀ 2 (by rw [xPlusMinus_def]; positivity) hsq_lt

/-- `xPlusMinus b` is strictly increasing on `[-(√2 - 1), 0]` for `4 ≤ b` (`main.tex`, l. 801). -/
theorem strictMonoOn_xPlusMinus {b : ℝ} (hb : 4 ≤ b) :
    StrictMonoOn (xPlusMinus b) (Icc (-(Real.sqrt 2 - 1)) 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [← xPlusMinus_neg b t₁, ← xPlusMinus_neg b t₂]
  exact strictAntiOn_xPlusMinus hb ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
    ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩ (by linarith)

/-- Lower bound `eq:BoxEstimate` (`main.tex`, ll. 805--807) on `xPlusMinus b t`. -/
theorem eq_BoxEstimate {b t : ℝ} (hb : 4 ≤ b) (ht : |t| ≤ Real.sqrt 2 - 1) :
    Real.sqrt ((1 - 6 * t ^ 2 + t ^ 4) / ((b ^ 2 - 4 * b + 1) * (1 + t ^ 2) + 8 * b)) ≤
      xPlusMinus b t := by
  obtain ⟨hφ, _, _, _, hR_le, _, hsum, _, hsq2⟩ := xPlusMinus_radicand_props hb ht
  obtain ⟨hq0, _⟩ := quartic_t_bounds ht
  rw [← Real.sqrt_sq (by rw [xPlusMinus_def]; positivity : 0 ≤ xPlusMinus b t)]
  refine Real.sqrt_le_sqrt ?_; rw [hsq2, div_le_div_iff₀ hφ hsum]; nlinarith

/-- Box enclosure `xPlusMinus b t ∈ (3 / (4 b), 3 / (2 b))` for `b ≥ 8` and `t ∈ [-1 / 10, 0]`
(`main.tex`, ll. 815, 1039). -/
theorem xPlusMinus_mem_Ioo_box {b t : ℝ} (hb : 8 ≤ b) (ht : t ∈ Icc (-1 / 10) 0) :
    xPlusMinus b t ∈ Ioo (3 / (4 * b)) (3 / (2 * b)) := by
  obtain ⟨hs1, _⟩ := sqrt2_bounds
  have hb4 : 4 ≤ b := by linarith
  have hsub : Icc (-1 / 10 : ℝ) 0 ⊆ Icc (-(Real.sqrt 2 - 1)) 0 :=
    fun u hu ↦ ⟨by linarith [hu.1], hu.2⟩
  have ha0 : |(-1 / 10 : ℝ)| ≤ Real.sqrt 2 - 1 := by norm_num; linarith
  have hmono : xPlusMinus b (-1 / 10) ≤ xPlusMinus b t := by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · exact le_rfl
    · exact (strictMonoOn_xPlusMinus hb4 (hsub ⟨le_rfl, by norm_num⟩) (hsub ht) hlt).le
  have hmono0 : xPlusMinus b t ≤ xPlusMinus b 0 := by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact le_rfl
    · exact (strictMonoOn_xPlusMinus hb4 (hsub ht) (hsub ⟨by norm_num, le_rfl⟩) hlt).le
  have hlo : 3 / (4 * b) < xPlusMinus b (-1 / 10) := by
    refine lt_of_lt_of_le ?_ (eq_BoxEstimate hb4 ha0)
    have hden : 0 < (b ^ 2 - 4 * b + 1) * (1 + (-1 / 10 : ℝ) ^ 2) + 8 * b := by nlinarith
    refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (div_nonneg (by norm_num) hden.le), div_pow, mul_pow,
      div_lt_div_iff₀ (by positivity) hden]; nlinarith
  have hhi : xPlusMinus b 0 < 3 / (2 * b) := by
    obtain ⟨_, _, _, hR0, _, _, hsum0, _, hsq0⟩ :=
      xPlusMinus_radicand_props hb4 (by rw [abs_zero]; linarith : |(0 : ℝ)| ≤ Real.sqrt 2 - 1)
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [hsq0, div_pow, mul_pow, div_lt_div_iff₀ hsum0 (by positivity)]; nlinarith
  exact ⟨hlo.trans_le hmono, hmono0.trans_lt hhi⟩

end HorizontalCharacterization

/-! ### 2. Statement-Discrepancy Witnesses on `∂Ω⁺` and `eq:HoelderVectorField` -/

section ErrataWitnesses

private theorem hasDerivAt_xPlusMinus_eight :
    ∃ v₀ : ℝ, HasDerivAt (xPlusMinus 8) v₀ (-1 / 10) ∧ v₀ < 1 / 10 := by
  set φfn : ℝ → ℝ := fun t ↦ (8 ^ 2 - 4 * 8 + 1) * (1 + t ^ 2) + 8 * 8
  set ψfn : ℝ → ℝ := fun t ↦ 4 * 8 ^ 2 * (t ^ 4 - 6 * t ^ 2 + 1)
  set φ₀ : ℝ := 9733 / 100; set ψ₀ : ℝ := 150416 / 625
  set R₀ : ℝ := Real.sqrt (φ₀ ^ 2 - ψ₀); set S₀ : ℝ := Real.sqrt (φ₀ - R₀)
  have hφ_val : φfn (-1 / 10) = φ₀ := by dsimp only [φfn, φ₀]; norm_num
  have hψ_val : ψfn (-1 / 10) = ψ₀ := by dsimp only [ψfn, ψ₀]; norm_num
  have hrad_pos : 0 < φ₀ ^ 2 - ψ₀ := by dsimp only [φ₀, ψ₀]; norm_num
  have hR2 : R₀ ^ 2 = φ₀ ^ 2 - ψ₀ := Real.sq_sqrt hrad_pos.le
  have hR_lo : 9608 / 100 < R₀ :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by rw [hR2]; dsimp only [φ₀, ψ₀]; norm_num)
  have hR_pos : 0 < R₀ := by linarith
  have hdiff_pos : 0 < φ₀ - R₀ := by
    have hR_hi : R₀ < 961 / 10 :=
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hR2]; dsimp only [φ₀, ψ₀]; norm_num)
    dsimp only [φ₀]; linarith
  have hS2 : S₀ ^ 2 = φ₀ - R₀ := Real.sq_sqrt hdiff_pos.le
  have hS_lo : 11 / 10 < S₀ := by
    have hR_hi : R₀ < 961 / 10 :=
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hR2]; dsimp only [φ₀, ψ₀]; norm_num)
    refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) ?_
    rw [hS2]; dsimp only [φ₀]; linarith
  have hdφ : HasDerivAt φfn (-33 / 5) (-1 / 10) := by
    have hd := (((hasDerivAt_pow 2 (-1 / 10 : ℝ)).const_add 1).const_mul (33 : ℝ)).add_const 64
    exact (hd.congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp only [φfn]; ring)).congr_deriv (by norm_num)
  have hdψ : HasDerivAt ψfn (38272 / 125) (-1 / 10) := by
    have hq : HasDerivAt (fun t : ℝ ↦ t ^ 4 - 6 * t ^ 2 + 1) (598 / 500) (-1 / 10) := by
      have h1 := (hasDerivAt_pow 4 (-1 / 10 : ℝ)).sub ((hasDerivAt_pow 2 (-1 / 10 : ℝ)).const_mul 6)
      exact ((h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).add_const 1).congr_deriv
        (by norm_num)
    exact ((hq.const_mul (256 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp only [ψfn]; ring)).congr_deriv (by norm_num)
  have hd_rad : HasDerivAt (fun t ↦ φfn t ^ 2 - ψfn t)
      (2 * φ₀ * (-33 / 5) - 38272 / 125) (-1 / 10) :=
    ((hdφ.pow 2).sub hdψ).congr_deriv (by rw [hφ_val]; ring)
  have hd_R : HasDerivAt (fun t ↦ Real.sqrt (φfn t ^ 2 - ψfn t))
      ((-33 / 5 * φ₀ - 19136 / 125) / R₀) (-1 / 10) := by
    refine (hd_rad.sqrt (by rw [hφ_val, hψ_val]; exact hrad_pos.ne')).congr_deriv ?_
    rw [hφ_val, hψ_val]
    field_simp [hR_pos.ne']; ring
  have hd_S : HasDerivAt (fun t ↦ Real.sqrt (φfn t - Real.sqrt (φfn t ^ 2 - ψfn t)))
      ((-33 / 5 - (-33 / 5 * φ₀ - 19136 / 125) / R₀) / (2 * S₀)) (-1 / 10) := by
    have hd_sub : HasDerivAt (fun t ↦ φfn t - Real.sqrt (φfn t ^ 2 - ψfn t))
        (-33 / 5 - (-33 / 5 * φ₀ - 19136 / 125) / R₀) (-1 / 10) := hdφ.sub hd_R
    refine (hd_sub.sqrt
      (by rw [hφ_val, hψ_val]; exact hdiff_pos.ne')).congr_deriv ?_
    rw [hφ_val, hψ_val]
  refine ⟨((-33 / 5 - (-33 / 5 * φ₀ - 19136 / 125) / R₀) / (2 * S₀ * (8 * Real.sqrt 2))),
    ((hd_S.div_const (Real.sqrt 2 * 8)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (xPlusMinus_def 8 _).symm)).congr_deriv (by ring), ?_⟩
  obtain ⟨hs1, _⟩ := sqrt2_bounds
  have hden_lo : 20 < 2 * S₀ * (8 * Real.sqrt 2) := by nlinarith
  rw [div_lt_iff₀ (by linarith)]
  have hdiv : (33 / 5 * φ₀ + 19136 / 125) / R₀ < 83 / 10 := by
    rw [div_lt_iff₀ hR_pos]; dsimp only [φ₀]; linarith
  have h_lhs : -33 / 5 - (-33 / 5 * φ₀ - 19136 / 125) / R₀ < 17 / 10 := by
    rw [show -33 / 5 - (-33 / 5 * φ₀ - 19136 / 125) / R₀ =
      -33 / 5 + (33 / 5 * φ₀ + 19136 / 125) / R₀ by ring]
    linarith
  linarith

/-- At `b = 8, t = -1 / 10`, `(1, deriv (xPlusMinus 8) (-1 / 10))` to `∂Ω⁺` is strictly
`C₁`-timelike and not a negative barrier vector (`main.tex`, ll. 603--605, 911). -/
theorem erratum_omegaPlusBoundary_timelike :
    DifferentiableAt ℝ (xPlusMinus 8) (-1 / 10) ∧
      IsProjTimelike 8 2 (-1 / 10) (xPlusMinus 8 (-1 / 10)) 1 (deriv (xPlusMinus 8) (-1 / 10)) ∧
      ¬ IsNegBarrierVec 8 (-1 / 10) (xPlusMinus 8 (-1 / 10)) 1
        (deriv (xPlusMinus 8) (-1 / 10)) := by
  obtain ⟨_, hderiv, hv_lt⟩ := hasDerivAt_xPlusMinus_eight
  set x₀ := xPlusMinus 8 (-1 / 10); set v₀ := deriv (xPlusMinus 8) (-1 / 10)
  have hv0_lt : v₀ < 1 / 10 := by dsimp only [v₀]; rw [hderiv.deriv]; exact hv_lt
  have hx_lo : 3 / 32 < x₀ := by
    have := (xPlusMinus_mem_Ioo_box (by norm_num : (8 : ℝ) ≤ 8)
      (by norm_num : (-1 / 10 : ℝ) ∈ Icc (-1 / 10) 0)).1
    dsimp only [x₀]; linarith
  have hx_hi : x₀ < 102 / 1000 := by
    have hm := strictMonoOn_xPlusMinus (by norm_num : (4 : ℝ) ≤ 8)
      ⟨by linarith [sqrt2_bounds.1], by norm_num⟩ ⟨by linarith [sqrt2_bounds.1], le_rfl⟩
      (by norm_num : (-1 / 10 : ℝ) < 0)
    have h0 := xPlusMinus_zero (by norm_num : (0 : ℝ) < 8)
    have hb8 := underlineBeta_eight_bounds.2; dsimp only [x₀]; linarith
  have hG_lo : 1 + 1 / 100 + 9 / 16 < horizG 8 (-1 / 10) x₀ := by rw [horizG_def]; nlinarith
  have hG_hi : horizG 8 (-1 / 10) x₀ < 17 / 10 := by rw [horizG_def]; nlinarith
  have hA_neg : horizQuadA 8 (-1 / 10) x₀ < 0 := by rw [horizQuadA_def]; linarith
  have hA_lo : -17 / 10 < horizQuadA 8 (-1 / 10) x₀ := by rw [horizQuadA_def]; linarith
  have hB_lo : 1 / 10 < -horizQuadB 8 (-1 / 10) x₀ / horizQuadA 8 (-1 / 10) x₀ := by
    rw [lt_div_iff_of_neg hA_neg]
    have hB_ge : 3 / 10 < horizQuadB 8 (-1 / 10) x₀ := by rw [horizQuadB_def]; nlinarith
    linarith
  have hΔ0 : horizQuadDelta 8 (-1 / 10) x₀ = 0 :=
    horizQuadDelta_xPlusMinus (by norm_num) (by norm_num; linarith [sqrt2_bounds.1])
  have hQ_neg : horizQuadA 8 (-1 / 10) x₀ * v₀ ^ 2 + 2 * horizQuadB 8 (-1 / 10) x₀ * v₀ +
      horizQuadC 8 (-1 / 10) x₀ < 0 := by
    have hne : horizQuadA 8 (-1 / 10) x₀ * v₀ + horizQuadB 8 (-1 / 10) x₀ ≠ 0 := fun h0 ↦ by
      have : v₀ = -horizQuadB 8 (-1 / 10) x₀ / horizQuadA 8 (-1 / 10) x₀ := by
        rw [eq_div_iff hA_neg.ne]; linarith
      linarith
    have hfac : horizQuadA 8 (-1 / 10) x₀ *
        (horizQuadA 8 (-1 / 10) x₀ * v₀ ^ 2 + 2 * horizQuadB 8 (-1 / 10) x₀ * v₀ +
          horizQuadC 8 (-1 / 10) x₀) =
        (horizQuadA 8 (-1 / 10) x₀ * v₀ + horizQuadB 8 (-1 / 10) x₀) ^ 2 := by
      have hΔ' := hΔ0; rw [horizQuadDelta_def] at hΔ'; nlinarith
    exact neg_of_mul_pos_right (hfac ▸ sq_pos_of_ne_zero hne) hA_neg.le
  exact ⟨hderiv.differentiableAt,
    by_contra fun hnt ↦ by linarith [(not_isProjTimelike_horiz_iff 8 (-1 / 10) x₀ v₀).1 hnt],
    fun hb ↦ by linarith [((isNegBarrierVec_horiz_iff 8 (-1 / 10) x₀ v₀).1 hb).2]⟩

/-- For every `a : ℝ`, the `sec:B8` quadratic ansatz `g(t) = x_{+-}(8, t) + a (t + 1 / 10)²`
(`main.tex`, ll. 1037--1043) fails the barrier inequality at `t = -1 / 10`. -/
theorem erratum_b8_quad_interp_not_barrier (a : ℝ) :
    let g : ℝ → ℝ := fun t ↦ xPlusMinus 8 t + a * (t + 1 / 10) ^ 2
    DifferentiableAt ℝ g (-1 / 10) ∧ g (-1 / 10) = xPlusMinus 8 (-1 / 10) ∧
      deriv g (-1 / 10) = deriv (xPlusMinus 8) (-1 / 10) ∧
      horizQuadA 8 (-1 / 10) (g (-1 / 10)) * deriv g (-1 / 10) ^ 2 +
        2 * horizQuadB 8 (-1 / 10) (g (-1 / 10)) * deriv g (-1 / 10) +
        horizQuadC 8 (-1 / 10) (g (-1 / 10)) < 0 ∧
      ¬ IsNegBarrierVec 8 (-1 / 10) (g (-1 / 10)) 1 (deriv g (-1 / 10)) := by
  intro g
  obtain ⟨hdiff, htim, hnot_bar⟩ := erratum_omegaPlusBoundary_timelike
  have hq : HasDerivAt (fun t : ℝ ↦ a * (t + 1 / 10) ^ 2) 0 (-1 / 10) :=
    (((hasDerivAt_id (-1 / 10 : ℝ)).add_const (1 / 10 : ℝ)).pow 2).const_mul a |>.congr_deriv
      (by norm_num)
  have hdg : HasDerivAt g (deriv (xPlusMinus 8) (-1 / 10)) (-1 / 10) :=
    (hdiff.hasDerivAt.add hq).congr_deriv (add_zero _)
  have hg0 : g (-1 / 10) = xPlusMinus 8 (-1 / 10) := by dsimp only [g]; norm_num
  have hdg_eq : deriv g (-1 / 10) = deriv (xPlusMinus 8) (-1 / 10) := hdg.deriv
  refine ⟨hdg.differentiableAt, hg0, hdg_eq, ?_, by rw [hg0, hdg_eq]; exact hnot_bar⟩
  rw [hg0, hdg_eq]; by_contra hge; rw [not_lt] at hge
  exact ((not_isProjTimelike_horiz_iff 8 (-1 / 10) _ _).2 hge) htim

/-- In `eq:HoelderVectorField` (`main.tex`, l. 913), `-horizQuadB` has coefficient `4(b + 1)`
rather than `2(b + 1)`. -/
theorem erratum_hoelderVectorField_num_ne {b t x : ℝ} (hb : -1 < b) (ht : t ≠ 0) (hx : x ≠ 0) :
    -x * t * (horizG b t x - 2 * (b + 1)) ≠ -horizQuadB b t x ∧
      -horizQuadB b t x = x * t * (4 * b + 3 - b ^ 2 * x ^ 2 - t ^ 2) := by
  refine ⟨fun h ↦ ?_, by rw [horizQuadB_def, horizG_def]; ring⟩
  rw [horizQuadB_def] at h
  rcases mul_eq_zero.1 (by linear_combination -h : 2 * (b + 1) * (x * t) = 0) with hb0 | hxt
  · linarith
  · exact (mul_ne_zero hx ht) hxt

/-- General criterion for the third fraction in `eq:HoelderVectorField` (`main.tex`, l. 913) to
differ from both the first fraction `(-B - D) / A` and the second fraction: because the third
denominator equals `-A`, equality with the first reduces to `B = x t (2b + 1 - b² x² - t²)`
(which holds at `(1, 2, 1, 0)` even though `-B ≠ x t (2b + 1 - b² x² - t²)`), while equality
with the second reduces to `x t (2b + 1 - b² x² - t²) = 0`. -/
theorem erratum_hoelderVectorField_third_fraction_ne_of {b t x D : ℝ}
    (hA : horizQuadA b t x ≠ 0)
    (h1 : horizQuadB b t x ≠ x * t * (2 * b + 1 - b ^ 2 * x ^ 2 - t ^ 2))
    (h2 : x * t * (2 * b + 1 - b ^ 2 * x ^ 2 - t ^ 2) ≠ 0) :
    (x * t * (2 * b + 1 - b ^ 2 * x ^ 2 - t ^ 2) + D) /
        (t ^ 4 + t ^ 2 * x ^ 2 * b ^ 2 + x ^ 2 * b ^ 2 - 6 * t ^ 2 + 1) ≠
      (-horizQuadB b t x - D) / horizQuadA b t x ∧
    (x * t * (2 * b + 1 - b ^ 2 * x ^ 2 - t ^ 2) + D) /
        (t ^ 4 + t ^ 2 * x ^ 2 * b ^ 2 + x ^ 2 * b ^ 2 - 6 * t ^ 2 + 1) ≠
      (-x * t * (horizG b t x - 2 * (b + 1)) - D) /
        (8 * t ^ 2 - (1 + t ^ 2) * horizG b t x) := by
  have hden3 : t ^ 4 + t ^ 2 * x ^ 2 * b ^ 2 + x ^ 2 * b ^ 2 - 6 * t ^ 2 + 1 =
      -horizQuadA b t x := by
    rw [horizQuadA_def, horizG_def]; ring
  have hden2 : 8 * t ^ 2 - (1 + t ^ 2) * horizG b t x = horizQuadA b t x := by
    rw [horizQuadA_def]
  have hnum2 : -x * t * (horizG b t x - 2 * (b + 1)) =
      x * t * (2 * b + 1 - b ^ 2 * x ^ 2 - t ^ 2) := by
    rw [horizG_def]; ring
  rw [hden3, hden2, hnum2]
  refine ⟨fun heq ↦ h1 ?_, fun heq ↦ h2 ?_⟩
  · rw [div_eq_div_iff (neg_ne_zero.mpr hA) hA] at heq
    have hmul : (x * t * (2 * b + 1 - b ^ 2 * x ^ 2 - t ^ 2) + D) * horizQuadA b t x =
        (horizQuadB b t x + D) * horizQuadA b t x := by
      linear_combination heq
    linarith [mul_right_cancel₀ hA hmul]
  · rw [div_eq_div_iff (neg_ne_zero.mpr hA) hA] at heq
    have hmul : (x * t * (2 * b + 1 - b ^ 2 * x ^ 2 - t ^ 2) + D) * horizQuadA b t x =
        (-(x * t * (2 * b + 1 - b ^ 2 * x ^ 2 - t ^ 2)) + D) * horizQuadA b t x := by
      linear_combination heq
    linarith [mul_right_cancel₀ hA hmul]

/-- Concrete witness at `(b, t, x, D) = (8, -1 / 10, 1 / 10, 0)` showing all three fractions in
`eq:HoelderVectorField` (`main.tex`, l. 913) take pairwise distinct values `687 / 3173`,
`327 / 3173`, and `-327 / 3173`. -/
theorem erratum_hoelderVectorField_third_fraction_ne :
    let b : ℝ := 8
    let t : ℝ := -1 / 10
    let x : ℝ := 1 / 10
    let D : ℝ := 0
    let f1 : ℝ := (-horizQuadB b t x - D) / horizQuadA b t x
    let f2 : ℝ := (-x * t * (horizG b t x - 2 * (b + 1)) - D) /
      (8 * t ^ 2 - (1 + t ^ 2) * horizG b t x)
    let f3 : ℝ := (x * t * (2 * b + 1 - b ^ 2 * x ^ 2 - t ^ 2) + D) /
      (t ^ 4 + t ^ 2 * x ^ 2 * b ^ 2 + x ^ 2 * b ^ 2 - 6 * t ^ 2 + 1)
    f1 = 687 / 3173 ∧ f2 = 327 / 3173 ∧ f3 = -327 / 3173 ∧
      f3 ≠ f1 ∧ f3 ≠ f2 ∧ f1 ≠ f2 := by
  intro b t x D f1 f2 f3
  have hne := erratum_hoelderVectorField_third_fraction_ne_of (b := b) (t := t) (x := x) (D := D)
    (by dsimp only [b, t, x]; rw [horizQuadA_def, horizG_def]; norm_num)
    (by dsimp only [b, t, x]; rw [horizQuadB_def, horizG_def]; norm_num)
    (by dsimp only [b, t, x]; norm_num)
  have hf1 : f1 = 687 / 3173 := by
    dsimp only [f1, b, t, x, D]; rw [horizQuadB_def, horizQuadA_def, horizG_def]; norm_num
  have hf2 : f2 = 327 / 3173 := by
    dsimp only [f2, b, t, x, D]; rw [horizG_def]; norm_num
  have hf3 : f3 = -327 / 3173 := by
    dsimp only [f3, b, t, x, D]; norm_num
  exact ⟨hf1, hf2, hf3, hne.1, hne.2, by rw [hf1, hf2]; norm_num⟩

end ErrataWitnesses

/-! ### 3. Hyperbolic Barrier (`lem:HyperbolicBarrier`, `eq:ConfirmHyperbolicBarrier`) -/

section HyperbolicBarrier

/-- Hyperbolic barrier profile `γ(t) = β √(1 + a t²)` (`lem:HyperbolicBarrier`, l. 823). -/
def hyperbolicBarrier (β a t : ℝ) : ℝ := β * Real.sqrt (1 + a * t ^ 2)
theorem hyperbolicBarrier_def (β a t : ℝ) :
    hyperbolicBarrier β a t = β * Real.sqrt (1 + a * t ^ 2) := rfl

/-- Quartic polynomial in `eq:ConfirmHyperbolicBarrier` (`main.tex`, ll. 874--878). -/
def confirmHyperbolicBarrierPoly (b a β t : ℝ) : ℝ :=
  t ^ 4 * (a ^ 2 * β ^ 2 * (b ^ 2 - 4 * b + 1) - a ^ 3 * b ^ 2 * β ^ 4 - a) +
    t ^ 2 * (-(a ^ 2 + a) * b ^ 2 * β ^ 4 + (2 * a * b ^ 2 - a ^ 2 - 4 * a - 1) * β ^ 2 -
      (1 + a)) +
    (-b ^ 2 * β ^ 4 + (b ^ 2 + 4 * b + 1) * β ^ 2 - 1)

theorem confirmHyperbolicBarrierPoly_def (b a β t : ℝ) :
    confirmHyperbolicBarrierPoly b a β t =
      t ^ 4 * (a ^ 2 * β ^ 2 * (b ^ 2 - 4 * b + 1) - a ^ 3 * b ^ 2 * β ^ 4 - a) +
        t ^ 2 * (-(a ^ 2 + a) * b ^ 2 * β ^ 4 + (2 * a * b ^ 2 - a ^ 2 - 4 * a - 1) * β ^ 2 -
          (1 + a)) +
        (-b ^ 2 * β ^ 4 + (b ^ 2 + 4 * b + 1) * β ^ 2 - 1) := rfl

/-- Derivative `a β t / √(1 + a t²)` of `hyperbolicBarrier β a` when `1 + a t² > 0`. -/
theorem hasDerivAt_hyperbolicBarrier {β a t : ℝ} (ha : 0 < 1 + a * t ^ 2) :
    HasDerivAt (hyperbolicBarrier β a) (a * β * t / Real.sqrt (1 + a * t ^ 2)) t := by
  have hinner : HasDerivAt (fun u : ℝ ↦ 1 + a * u ^ 2) (2 * a * t) t :=
    (((hasDerivAt_pow 2 t).const_mul a).const_add 1).congr_deriv (by ring)
  exact ((hinner.sqrt ha.ne').const_mul β).congr_deriv
    (by field_simp [(Real.sqrt_pos.mpr ha).ne'])

/-- Exact identity reducing `eq:Criterion3` along `hyperbolicBarrier` to
`confirmHyperbolicBarrierPoly` (`main.tex`, ll. 843--878). -/
theorem eq_ConfirmHyperbolicBarrier {b a β t : ℝ} (ha : 0 < 1 + a * t ^ 2) :
    (1 + a * t ^ 2) *
      (horizQuadA b t (hyperbolicBarrier β a t) * deriv (hyperbolicBarrier β a) t ^ 2 +
        2 * horizQuadB b t (hyperbolicBarrier β a t) * deriv (hyperbolicBarrier β a) t +
        horizQuadC b t (hyperbolicBarrier β a t)) =
      confirmHyperbolicBarrierPoly b a β t := by
  rw [(hasDerivAt_hyperbolicBarrier ha).deriv]
  set S := Real.sqrt (1 + a * t ^ 2)
  have hS0 : S ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hS2 : S ^ 2 = 1 + a * t ^ 2 := Real.sq_sqrt ha.le
  simp only [horizQuadA_def, horizQuadB_def, horizQuadC_def, horizG_def, hyperbolicBarrier_def,
    confirmHyperbolicBarrierPoly_def]
  change (1 + a * t ^ 2) *
      ((8 * t ^ 2 - (1 + t ^ 2) * (t ^ 2 + b ^ 2 * (β * S) ^ 2 + 1)) * (a * β * t / S) ^ 2 +
        2 * ((β * S) * t * (-4 * (b + 1) + (t ^ 2 + b ^ 2 * (β * S) ^ 2 + 1))) *
          (a * β * t / S) +
        (2 * (b + 1) ^ 2 * (β * S) ^ 2 - (1 + (β * S) ^ 2) *
          (t ^ 2 + b ^ 2 * (β * S) ^ 2 + 1))) = _
  field_simp [hS0]; rw [hS2]; ring

private theorem isNegBarrier_and_spacelike_of_confirm_pos {b a β t : ℝ} (hb : 1 ≤ b)
    (ha : 0 ≤ a) (hβ : 0 < β) (hp : 0 < confirmHyperbolicBarrierPoly b a β t) :
    IsNegBarrierVec b t (hyperbolicBarrier β a t) 1 (deriv (hyperbolicBarrier β a) t) ∧
      IsProjSpacelike b 2 t (hyperbolicBarrier β a t) 1 (deriv (hyperbolicBarrier β a) t) := by
  have h1a : 0 < 1 + a * t ^ 2 := by positivity
  have hS_pos : 0 < Real.sqrt (1 + a * t ^ 2) := Real.sqrt_pos.mpr h1a
  have hQ_pos := pos_of_mul_pos_right (by rwa [eq_ConfirmHyperbolicBarrier h1a]) h1a.le
  have hlin : 0 < -2 * deriv (hyperbolicBarrier β a) t * t +
      (b + 1) * hyperbolicBarrier β a t := by
    rw [(hasDerivAt_hyperbolicBarrier h1a).deriv, hyperbolicBarrier_def]
    have heq : -2 * (a * β * t / Real.sqrt (1 + a * t ^ 2)) * t +
        (b + 1) * (β * Real.sqrt (1 + a * t ^ 2)) =
        β * ((b + 1) + (b - 1) * a * t ^ 2) / Real.sqrt (1 + a * t ^ 2) := by
      field_simp [hS_pos.ne']; rw [Real.sq_sqrt h1a.le]; ring
    rw [heq]
    have hnn : 0 ≤ (b - 1) * a * t ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith : 0 ≤ b - 1) ha) (sq_nonneg t)
    exact div_pos (mul_pos hβ (by linarith)) hS_pos
  exact ⟨(isNegBarrierVec_horiz_iff _ _ _ _).2 ⟨hlin, hQ_pos.le⟩,
    isProjSpacelike_horiz_of_pos hQ_pos⟩

/-- Repaired `lem:HyperbolicBarrier` (`main.tex`, ll. 821--891): requires both `1 < a` and that
`a > 1` be fixed before choosing `b₀` (`main.tex`, l. 882; reversing the quantifier order fails,
see `erratum_hyperbolicBarrier_uniform_b_false`). For any fixed `a > 1` and `ε > 0`, for all
sufficiently large `b ≥ b₀`, `hyperbolicBarrier ((1 + ε) / b) a` is a spacelike negative barrier
on `[0, ∞)`. -/
theorem lem_HyperbolicBarrier {a ε : ℝ} (ha : 1 < a) (hε : 0 < ε) :
    ∃ b₀ : ℝ, ∀ b ≥ b₀, ∀ t ≥ 0,
      IsNegBarrierVec b t (hyperbolicBarrier ((1 + ε) / b) a t) 1
        (deriv (hyperbolicBarrier ((1 + ε) / b) a) t) ∧
      IsProjSpacelike b 2 t (hyperbolicBarrier ((1 + ε) / b) a t) 1
        (deriv (hyperbolicBarrier ((1 + ε) / b) a) t) := by
  set M := 1 + ε
  have hM : 1 < M := by dsimp only [M]; linarith
  have hM2 : 1 < M ^ 2 := one_lt_pow₀ hM two_ne_zero
  have haM2 : 1 < a * M ^ 2 := by nlinarith
  have hc4 : 0 < a ^ 2 * M ^ 2 - a := by
    rw [show a ^ 2 * M ^ 2 - a = a * (a * M ^ 2 - 1) by ring]; nlinarith
  have hc2 : 0 < 2 * a * M ^ 2 - (1 + a) := by
    rw [show 2 * a * M ^ 2 - (1 + a) = a * (M ^ 2 - 1) + (a * M ^ 2 - 1) by ring]; nlinarith
  have hc0 : 0 < M ^ 2 - 1 := by linarith
  set B4 := (4 * a ^ 2 * M ^ 2 + a ^ 3 * M ^ 4) / (a ^ 2 * M ^ 2 - a)
  set B2 := ((a ^ 2 + a) * M ^ 4 + (a ^ 2 + 4 * a + 1) * M ^ 2) / (2 * a * M ^ 2 - (1 + a))
  set B0 := M ^ 4 / (M ^ 2 - 1)
  refine ⟨max 1 (max B4 (max B2 B0)), fun b hb t _ ↦ ?_⟩
  have hb1 : 1 ≤ b := le_trans (le_max_left _ _) hb
  have hb0 : 0 < b := by linarith
  have hbB4 : B4 ≤ b := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb)
  have hbB2 : B2 ≤ b := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb))
  have hbB0 : B0 ≤ b := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb))
  have hb_sq : b ≤ b ^ 2 := by nlinarith
  refine isNegBarrier_and_spacelike_of_confirm_pos hb1 (by linarith) (div_pos (by linarith) hb0) ?_
  rw [confirmHyperbolicBarrierPoly_def]
  have hk4 : 0 ≤ a ^ 2 * (M / b) ^ 2 * (b ^ 2 - 4 * b + 1) - a ^ 3 * b ^ 2 * (M / b) ^ 4 - a := by
    rw [show a ^ 2 * (M / b) ^ 2 * (b ^ 2 - 4 * b + 1) - a ^ 3 * b ^ 2 * (M / b) ^ 4 - a =
      ((a ^ 2 * M ^ 2 - a) * b ^ 2 - 4 * a ^ 2 * M ^ 2 * b + a ^ 2 * M ^ 2 - a ^ 3 * M ^ 4) /
        b ^ 2 by field_simp [hb0.ne']; ring]
    refine div_nonneg ?_ (sq_nonneg b)
    have hmul : 4 * a ^ 2 * M ^ 2 + a ^ 3 * M ^ 4 ≤ b * (a ^ 2 * M ^ 2 - a) :=
      (div_le_iff₀ hc4).1 hbB4
    have hm1 := mul_le_mul_of_nonneg_left hb_sq hc4.le
    have hpow : a ^ 3 * M ^ 4 ≤ a ^ 3 * M ^ 4 * b := le_mul_of_one_le_right (by positivity) hb1
    nlinarith [sq_nonneg a, sq_nonneg M]
  have hk2 : 0 ≤ -(a ^ 2 + a) * b ^ 2 * (M / b) ^ 4 +
      (2 * a * b ^ 2 - a ^ 2 - 4 * a - 1) * (M / b) ^ 2 - (1 + a) := by
    rw [show -(a ^ 2 + a) * b ^ 2 * (M / b) ^ 4 +
      (2 * a * b ^ 2 - a ^ 2 - 4 * a - 1) * (M / b) ^ 2 - (1 + a) =
      ((2 * a * M ^ 2 - (1 + a)) * b ^ 2 -
        ((a ^ 2 + a) * M ^ 4 + (a ^ 2 + 4 * a + 1) * M ^ 2)) / b ^ 2 by
      field_simp [hb0.ne']; ring]
    refine div_nonneg ?_ (sq_nonneg b)
    have hmul : (a ^ 2 + a) * M ^ 4 + (a ^ 2 + 4 * a + 1) * M ^ 2 ≤
        b * (2 * a * M ^ 2 - (1 + a)) := (div_le_iff₀ hc2).1 hbB2
    have hpow := le_mul_of_one_le_right (add_nonneg (by positivity) (by positivity)) hb1
    nlinarith [mul_le_mul_of_nonneg_left hb_sq hc2.le]
  have hk0 : 0 < -b ^ 2 * (M / b) ^ 4 + (b ^ 2 + 4 * b + 1) * (M / b) ^ 2 - 1 := by
    rw [show -b ^ 2 * (M / b) ^ 4 + (b ^ 2 + 4 * b + 1) * (M / b) ^ 2 - 1 =
      ((M ^ 2 - 1) * b ^ 2 + (4 * b + 1) * M ^ 2 - M ^ 4) / b ^ 2 by field_simp [hb0.ne']; ring]
    refine div_pos ?_ (sq_pos_of_pos hb0)
    have hmul : M ^ 4 ≤ b * (M ^ 2 - 1) := (div_le_iff₀ hc0).1 hbB0
    have h41 : 0 < (4 * b + 1) * M ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hb_sq hc0.le,
      le_mul_of_one_le_right (by positivity : 0 ≤ M ^ 4) hb1]
  nlinarith [mul_nonneg (by positivity : 0 ≤ t ^ 4) hk4, mul_nonneg (sq_nonneg t) hk2]

/-- At `a = 0`, `hyperbolicBarrier ((1 + ε) / b) 0` is positive (`0 < (1 + ε) / b`) yet fails to
be a barrier for large `t ≥ 0` for every `b > 0` and `ε > 0` (`lem:HyperbolicBarrier` domain
check). -/
theorem erratum_hyperbolicBarrier_a_zero {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ t ≥ 0, 0 < hyperbolicBarrier ((1 + ε) / b) 0 t ∧
      ¬ IsNegBarrierVec b t (hyperbolicBarrier ((1 + ε) / b) 0 t) 1
        (deriv (hyperbolicBarrier ((1 + ε) / b) 0) t) := by
  set β := (1 + ε) / b
  set C₀ := -b ^ 2 * β ^ 4 + (b ^ 2 + 4 * b + 1) * β ^ 2 - 1
  set t := |C₀| + 1
  have hβ_pos : 0 < hyperbolicBarrier β 0 t := by
    rw [hyperbolicBarrier_def, zero_mul, add_zero, Real.sqrt_one, mul_one]
    exact div_pos (by linarith) hb
  refine ⟨t, by positivity, hβ_pos, fun hbar ↦ ?_⟩
  have hQ := ((isNegBarrierVec_horiz_iff b t (hyperbolicBarrier β 0 t)
    (deriv (hyperbolicBarrier β 0) t)).1 hbar).2
  have hid := eq_ConfirmHyperbolicBarrier (b := b) (a := 0) (β := β) (t := t) (by norm_num)
  rw [zero_mul, add_zero, one_mul, confirmHyperbolicBarrierPoly_def] at hid
  have ht1 : 1 ≤ t := by dsimp only [t]; linarith [abs_nonneg C₀]
  have ht_sq : |C₀| + 1 ≤ t ^ 2 := by nlinarith
  have hp_neg : confirmHyperbolicBarrierPoly b 0 β t < 0 := by
    rw [confirmHyperbolicBarrierPoly_def]; nlinarith [le_abs_self C₀, sq_nonneg β]
  rw [confirmHyperbolicBarrierPoly_def] at hp_neg; linarith

/-- Reversing the quantifier order in `lem:HyperbolicBarrier` (`main.tex`, l. 822 vs. l. 882) so
that `b₀` is chosen uniformly before `a > 1` fails for every `ε > 0` and `b₀ : ℝ`: taking
`b = max b₀ 1` and `a = max 2 (2 * b ^ 2)` forces the `t^4` coefficient of
`confirmHyperbolicBarrierPoly b a ((1 + ε) / b) t` to be strictly negative, so for large `t ≥ 0`
the curve fails both `IsNegBarrierVec` and `IsProjSpacelike`. -/
theorem erratum_hyperbolicBarrier_uniform_b_false (b₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ≥ b₀, ∃ a > 1, ∃ t ≥ 0,
      ¬ IsNegBarrierVec b t (hyperbolicBarrier ((1 + ε) / b) a t) 1
          (deriv (hyperbolicBarrier ((1 + ε) / b) a) t) ∧
        ¬ IsProjSpacelike b 2 t (hyperbolicBarrier ((1 + ε) / b) a t) 1
          (deriv (hyperbolicBarrier ((1 + ε) / b) a) t) := by
  set b : ℝ := max b₀ 1
  set a : ℝ := max 2 (2 * b ^ 2)
  set M : ℝ := 1 + ε
  set β : ℝ := M / b
  have hb0 : b₀ ≤ b := le_max_left _ _
  have hb1 : 1 ≤ b := le_max_right _ _
  have hb_pos : 0 < b := by linarith
  have ha2 : 2 ≤ a := le_max_left _ _
  have ha1 : 1 < a := by linarith
  have ha_b : 2 * b ^ 2 ≤ a := le_max_right _ _
  have hM : 1 < M := by dsimp only [M]; linarith
  set K4 : ℝ := a ^ 2 * β ^ 2 * (b ^ 2 - 4 * b + 1) - a ^ 3 * b ^ 2 * β ^ 4 - a
  set K2 : ℝ := -(a ^ 2 + a) * b ^ 2 * β ^ 4 +
    (2 * a * b ^ 2 - a ^ 2 - 4 * a - 1) * β ^ 2 - (1 + a)
  set K0 : ℝ := -b ^ 2 * β ^ 4 + (b ^ 2 + 4 * b + 1) * β ^ 2 - 1
  have hK4_ub : K4 ≤ -a * (a * M ^ 2 * (2 * M ^ 2 - 1) + 1) := by
    have hK4_eq : K4 =
        (a ^ 2 * M ^ 2 * (b ^ 2 - 4 * b + 1) - a ^ 3 * M ^ 4 - a * b ^ 2) / b ^ 2 := by
      dsimp only [K4, β]; field_simp [hb_pos.ne']
    rw [hK4_eq, div_le_iff₀ (sq_pos_of_pos hb_pos)]
    have hb41 : b ^ 2 - 4 * b + 1 ≤ b ^ 2 := by linarith
    have h1 : a ^ 2 * M ^ 2 * (b ^ 2 - 4 * b + 1) ≤ a ^ 2 * M ^ 2 * b ^ 2 :=
      mul_le_mul_of_nonneg_left hb41 (by positivity)
    have h2 : 2 * a ^ 2 * M ^ 4 * b ^ 2 ≤ a ^ 3 * M ^ 4 := by
      calc 2 * a ^ 2 * M ^ 4 * b ^ 2
          = a ^ 2 * M ^ 4 * (2 * b ^ 2) := by ring
        _ ≤ a ^ 2 * M ^ 4 * a := mul_le_mul_of_nonneg_left ha_b (by positivity)
        _ = a ^ 3 * M ^ 4 := by ring
    linarith [show -a * (a * M ^ 2 * (2 * M ^ 2 - 1) + 1) * b ^ 2 =
      a ^ 2 * M ^ 2 * b ^ 2 - 2 * a ^ 2 * M ^ 4 * b ^ 2 - a * b ^ 2 by ring]
  have hM2 : 1 < M ^ 2 := one_lt_pow₀ hM two_ne_zero
  have hK4_neg : K4 < 0 := by
    have h2M : 0 < 2 * M ^ 2 - 1 := by linarith
    have hpos : 0 < a * (a * M ^ 2 * (2 * M ^ 2 - 1) + 1) := by positivity
    linarith
  set t : ℝ := (|K2| + |K0| + 1) / (-K4) + 1
  have ht1 : 1 ≤ t := le_add_of_nonneg_left (div_nonneg (by positivity) (by linarith))
  have ht0 : 0 ≤ t := by linarith
  have ht_sq : t ≤ t ^ 2 := by nlinarith
  have htK4 : t ^ 2 * K4 ≤ -(|K2| + |K0| + 1) := by
    have htK : -K4 * t = |K2| + |K0| + 1 + (-K4) := by
      dsimp only [t]; rw [mul_add, mul_div_cancel₀ _ (by linarith : -K4 ≠ 0), mul_one]
    nlinarith
  have hp_neg : confirmHyperbolicBarrierPoly b a β t < 0 := by
    rw [confirmHyperbolicBarrierPoly_def]
    change t ^ 4 * K4 + t ^ 2 * K2 + K0 < 0
    have hmid : t ^ 2 * K4 + |K2| ≤ -(|K0| + 1) := by linarith
    have hsq1 : 1 ≤ t ^ 2 := by nlinarith
    have hprod : t ^ 2 * (t ^ 2 * K4 + |K2|) ≤ 1 * (-(|K0| + 1)) :=
      le_trans (mul_le_mul_of_nonpos_right hsq1 (by linarith [abs_nonneg K0])) (by linarith)
    have hK2 : t ^ 2 * K2 ≤ t ^ 2 * |K2| :=
      mul_le_mul_of_nonneg_left (le_abs_self K2) (sq_nonneg t)
    have hK0 : K0 ≤ |K0| := le_abs_self K0
    nlinarith [show t ^ 4 * K4 + t ^ 2 * |K2| = t ^ 2 * (t ^ 2 * K4 + |K2|) by ring]
  have h1a : 0 < 1 + a * t ^ 2 := by positivity
  have hQ_neg : horizQuadA b t (hyperbolicBarrier β a t) *
        deriv (hyperbolicBarrier β a) t ^ 2 +
      2 * horizQuadB b t (hyperbolicBarrier β a t) *
        deriv (hyperbolicBarrier β a) t +
      horizQuadC b t (hyperbolicBarrier β a t) < 0 := by
    have hid := eq_ConfirmHyperbolicBarrier (b := b) (a := a) (β := β) (t := t) h1a
    exact neg_of_mul_neg_right (by linarith [hid, hp_neg]) h1a.le
  refine ⟨b, hb0, a, ha1, t, ht0, fun hbar ↦ ?_, fun hsp ↦ ?_⟩
  · have hQ := ((isNegBarrierVec_horiz_iff b t (hyperbolicBarrier β a t)
      (deriv (hyperbolicBarrier β a) t)).1 hbar).2
    linarith
  · have htim : IsProjTimelike b 2 t (hyperbolicBarrier β a t) 1
        (deriv (hyperbolicBarrier β a) t) := by
      by_contra hnt
      linarith [(not_isProjTimelike_horiz_iff b t (hyperbolicBarrier β a t)
        (deriv (hyperbolicBarrier β a) t)).1 hnt]
    obtain ⟨s, hs⟩ := htim
    have hqs := hsp s
    rw [isQuotientTimelike_iff] at hs
    rw [isQuotientSpacelike_iff] at hqs
    linarith

/-- Explicit `b = 8, a = 6, β = 102 / 1000` positivity of `confirmHyperbolicBarrierPoly`
(`main.tex`, l. 1053). -/
theorem confirmHyperbolicBarrierPoly_eight_pos (t : ℝ) :
    0 < confirmHyperbolicBarrierPoly 8 6 (102 / 1000) t := by
  rw [confirmHyperbolicBarrierPoly_def]; nlinarith [show 0 ≤ t ^ 4 by positivity, sq_nonneg t]

/-- At `b = 8, a = 6, β = 102 / 1000`, `hyperbolicBarrier` is a spacelike negative barrier for
all `t : ℝ` (`main.tex`, l. 1053). -/
theorem isNegBarrierVec_hyperbolicBarrier_eight (t : ℝ) :
    IsNegBarrierVec 8 t (hyperbolicBarrier (102 / 1000) 6 t) 1
      (deriv (hyperbolicBarrier (102 / 1000) 6) t) ∧
    IsProjSpacelike 8 2 t (hyperbolicBarrier (102 / 1000) 6 t) 1
      (deriv (hyperbolicBarrier (102 / 1000) 6) t) :=
  isNegBarrier_and_spacelike_of_confirm_pos (by norm_num) (by norm_num) (by norm_num)
    (confirmHyperbolicBarrierPoly_eight_pos t)

/-- Uniform positivity of `confirmHyperbolicBarrierPoly b 2 (6 / (5 b)) t` for all `b ≥ 8` and
`t : ℝ`. -/
theorem confirmHyperbolicBarrierPoly_two_pos_of_ge_eight {b : ℝ} (hb : 8 ≤ b) (t : ℝ) :
    0 < confirmHyperbolicBarrierPoly b 2 (6 / (5 * b)) t := by
  have hb0 : 0 < b := by linarith
  rw [confirmHyperbolicBarrierPoly_def, show t ^ 4 * (2 ^ 2 * (6 / (5 * b)) ^ 2 *
      (b ^ 2 - 4 * b + 1) - 2 ^ 3 * b ^ 2 * (6 / (5 * b)) ^ 4 - 2) +
    t ^ 2 * (-(2 ^ 2 + 2) * b ^ 2 * (6 / (5 * b)) ^ 4 +
      (2 * 2 * b ^ 2 - 2 ^ 2 - 4 * 2 - 1) * (6 / (5 * b)) ^ 2 - (1 + 2)) +
    (-b ^ 2 * (6 / (5 * b)) ^ 4 + (b ^ 2 + 4 * b + 1) * (6 / (5 * b)) ^ 2 - 1) =
    (t ^ 4 * (2350 * b ^ 2 - 14400 * b - 6768) + t ^ 2 * (1725 * b ^ 2 - 19476) +
      (275 * b ^ 2 + 3600 * b - 396)) / (625 * b ^ 2) by field_simp [hb0.ne']; ring]
  refine div_pos ?_ (by positivity)
  have hc4 : 0 < 2350 * b ^ 2 - 14400 * b - 6768 := by nlinarith [sq_nonneg (b - 8)]
  nlinarith [show 0 ≤ t ^ 4 by positivity, sq_nonneg t]

/-- Uniform hyperbolic barrier for all `b ≥ 8` and `t : ℝ` at `a = 2, β = 6 / (5 b)`. -/
theorem isNegBarrierVec_hyperbolicBarrier_two_of_ge_eight {b : ℝ} (hb : 8 ≤ b) (t : ℝ) :
    IsNegBarrierVec b t (hyperbolicBarrier (6 / (5 * b)) 2 t) 1
      (deriv (hyperbolicBarrier (6 / (5 * b)) 2) t) :=
  (isNegBarrier_and_spacelike_of_confirm_pos (by linarith) (by norm_num)
    (div_pos (by norm_num) (by positivity))
    (confirmHyperbolicBarrierPoly_two_pos_of_ge_eight hb t)).1

/-- Uniform spacelikeness of `hyperbolicBarrier (6 / (5 b)) 2` for all `b ≥ 8` and `t : ℝ`. -/
theorem isProjSpacelike_hyperbolicBarrier_two_of_ge_eight {b : ℝ} (hb : 8 ≤ b) (t : ℝ) :
    IsProjSpacelike b 2 t (hyperbolicBarrier (6 / (5 * b)) 2 t) 1
      (deriv (hyperbolicBarrier (6 / (5 * b)) 2) t) :=
  (isNegBarrier_and_spacelike_of_confirm_pos (by linarith) (by norm_num)
    (div_pos (by norm_num) (by positivity))
    (confirmHyperbolicBarrierPoly_two_pos_of_ge_eight hb t)).2

end HyperbolicBarrier

end Papers.arxiv_2402_16571

end
