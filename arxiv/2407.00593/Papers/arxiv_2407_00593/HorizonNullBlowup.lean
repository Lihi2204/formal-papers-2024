module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Zhao, Shing-Tung Yau, Lars Andersson,
   "A proposal of quasi-local mass for 2-surfaces of timelike mean curvature", arXiv:2407.00593
   (v1), https://arxiv.org/abs/2407.00593. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2407.00593/README.md.
-/

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Papers.arxiv_2407_00593.CanonicalGauge
public import Papers.arxiv_2407_00593.HorizonContinuity
public import Papers.arxiv_2407_00593.HorizonLogRewrite
public import Papers.arxiv_2407_00593.MinkowskiReference
public import Papers.arxiv_2407_00593.TimelikeFrame
public import Papers.arxiv_2407_00593.TimelikeQLE
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Null-Frame Horizon Blowup and Blowdown Without Remainder Assumptions

This module completes the formalization of Theorem `thm:limit_horizon_spacelike`
(`Main.tex:308–331`) in Section 3.3 (`subsec:continuity_horizon`) of Zhao, Yau, and Andersson
(`arXiv:2407.00593v1`) by establishing blowdown (`QLE^{new}_k → -∞`), blowup (`QLE_k → +∞`),
and non-solvability of both optimal embedding equations near a non-$\mathbb{R}^3$-embeddable
horizon directly from the smooth null-frame expansion hypotheses (`Θ_+`, `Θ_-`, `connNull`,
bounded `|∇τ_k|` and `|Δτ_k|`, and uniform `|Θ_{-,k}| ≥ c_- > 0`):

1. **Pointwise logarithmic variable pairing bounds (`Main.tex:319, 325–327`)**: controls
   `-u * ln(±u / s + √(A² + (u / s)²))` in the `ỹ` horizon rewrite.
2. **Null-frame timelike blowdown and OEE breakdown (`Main.tex:308–331`)**
   (`timelikeQLE_nullFrame_tendsto_atBot_and_no_OEE_of_not_isometricEmbedding_R3`).
3. **Null-frame spacelike blowup and OEE breakdown (`Main.tex:308–331`)**
   (`spacelikeQLE_nullFrame_tendsto_atTop_and_no_OEE_of_not_isometricEmbedding_R3`).

## Main declarations

All public declarations live in `namespace Papers.«arxiv-2407.00593»`:

* `timelikeQLE_nullFrame_tendsto_atBot_and_no_OEE_of_not_isometricEmbedding_R3`
* `spacelikeQLE_nullFrame_tendsto_atTop_and_no_OEE_of_not_isometricEmbedding_R3`

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2407.00593v1`), Section 3.3
(lines 308–331).
-/

public section

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2407_00593

section NullHorizonBlowup

/-- **Timelike logarithmic variable pairing upper bound (`Main.tex:319, 327`).** For `0 < A ≤ ε`,
`0 < s ≤ 1`, and any `u : ℝ`,
`-u * ln(u / s + √(A² + (u / s)²)) ≤ -(2 * max (-u) 0 * ln(1 / ε)) + 1 / (2e)`. -/
private lemma timelike_logPlus_pairing_upper_bound {A ε s : ℝ}
    (hA : 0 < A) (hAε : A ≤ ε) (hs0 : 0 < s) (hs1 : s ≤ 1) (u : ℝ) :
    -u * Real.log (u / s + Real.sqrt (A ^ 2 + (u / s) ^ 2)) ≤
      -(2 * max (-u) 0 * Real.log (1 / ε)) + 1 / (2 * Real.exp 1) := by
  have hlog_pos : ∀ z : ℝ, 0 < z + Real.sqrt (A ^ 2 + z ^ 2) := fun z ↦ by
    have hlt : |z| < Real.sqrt (A ^ 2 + z ^ 2) := by
      calc |z| = Real.sqrt (z ^ 2) := (Real.sqrt_sq_eq_abs z).symm
        _ < Real.sqrt (A ^ 2 + z ^ 2) :=
          Real.sqrt_lt_sqrt (sq_nonneg z) (by nlinarith [sq_pos_of_pos hA])
    linarith [neg_abs_le z]
  rcases le_or_gt 0 u with hu_nn | hu_neg
  · have hmax : max (-u) 0 = 0 := max_eq_right (neg_nonpos.mpr hu_nn)
    rw [hmax, mul_zero, zero_mul, neg_zero, zero_add]
    rcases eq_or_lt_of_le hu_nn with rfl | hu_pos
    · simp only [neg_zero, zero_mul]
      positivity
    · set x := u / s
      have hx_pos : 0 < x := div_pos hu_pos hs0
      have hu_le_x : u ≤ x := by
        dsimp only [x]
        rw [le_div_iff₀ hs0]
        exact mul_le_of_le_one_right hu_pos.le hs1
      have hge_2u : 2 * u ≤ x + Real.sqrt (A ^ 2 + x ^ 2) := by
        have hlt : x < Real.sqrt (A ^ 2 + x ^ 2) := by
          calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx_pos.le).symm
            _ < Real.sqrt (A ^ 2 + x ^ 2) :=
              Real.sqrt_lt_sqrt (sq_nonneg x) (by nlinarith [sq_pos_of_pos hA])
        linarith
      have hlog_ge : Real.log (2 * u) ≤ Real.log (x + Real.sqrt (A ^ 2 + x ^ 2)) :=
        Real.log_le_log (by positivity) hge_2u
      have hmul_ge := mul_le_mul_of_nonneg_left hlog_ge hu_pos.le
      have hbound := real_mul_log_ge_neg_inv_exp (by positivity : 0 < 2 * u)
      have hb_rew : 2 * u * Real.log (2 * u) = 2 * (u * Real.log (2 * u)) := by ring
      have hb_half : 2 * -(1 / (2 * Real.exp 1)) = -(1 / Real.exp 1) := by ring
      have hb' : -(1 / (2 * Real.exp 1)) ≤ u * Real.log (2 * u) := by linarith
      have hneg :
          -u * Real.log (x + Real.sqrt (A ^ 2 + x ^ 2)) =
            -(u * Real.log (x + Real.sqrt (A ^ 2 + x ^ 2))) := by ring
      linarith
  · set v := -u
    have hv_pos : 0 < v := neg_pos.mpr hu_neg
    have hmax : max (-u) 0 = v := max_eq_left hv_pos.le
    rw [hmax]
    set y := v / s
    have hy_pos : 0 < y := div_pos hv_pos hs0
    have hu_eq : u / s = -y := by dsimp only [y, v]; ring
    rw [hu_eq, neg_sq]
    have hsum_pos : 0 < y + Real.sqrt (A ^ 2 + y ^ 2) := hlog_pos y
    have hprod : (-y + Real.sqrt (A ^ 2 + y ^ 2)) * (y + Real.sqrt (A ^ 2 + y ^ 2)) = A ^ 2 := by
      have hsq := Real.sq_sqrt (by positivity : 0 ≤ A ^ 2 + y ^ 2)
      calc (-y + Real.sqrt (A ^ 2 + y ^ 2)) * (y + Real.sqrt (A ^ 2 + y ^ 2))
          = Real.sqrt (A ^ 2 + y ^ 2) ^ 2 - y ^ 2 := by ring
        _ = A ^ 2 := by linarith
    have hrat : -y + Real.sqrt (A ^ 2 + y ^ 2) = A ^ 2 / (y + Real.sqrt (A ^ 2 + y ^ 2)) :=
      eq_div_of_mul_eq hsum_pos.ne' hprod
    rw [hrat, Real.log_div (sq_pos_of_pos hA).ne' hsum_pos.ne', Real.log_pow]
    push_cast
    have hv_le_y : v ≤ y := by
      dsimp only [y]
      rw [le_div_iff₀ hs0]
      exact mul_le_of_le_one_right hv_pos.le hs1
    have hge_2v : 2 * v ≤ y + Real.sqrt (A ^ 2 + y ^ 2) := by
      have hlt : y < Real.sqrt (A ^ 2 + y ^ 2) := by
        calc y = Real.sqrt (y ^ 2) := (Real.sqrt_sq hy_pos.le).symm
          _ < Real.sqrt (A ^ 2 + y ^ 2) :=
            Real.sqrt_lt_sqrt (sq_nonneg y) (by nlinarith [sq_pos_of_pos hA])
      linarith
    have hlog_ge : Real.log (2 * v) ≤ Real.log (y + Real.sqrt (A ^ 2 + y ^ 2)) :=
      Real.log_le_log (by positivity) hge_2v
    have hmul_ge := mul_le_mul_of_nonneg_left hlog_ge hv_pos.le
    have hbound := real_mul_log_ge_neg_inv_exp (by positivity : 0 < 2 * v)
    have hb_rew : 2 * v * Real.log (2 * v) = 2 * (v * Real.log (2 * v)) := by ring
    have hb_half : 2 * -(1 / (2 * Real.exp 1)) = -(1 / Real.exp 1) := by ring
    have hb' : -(1 / (2 * Real.exp 1)) ≤ v * Real.log (2 * v) := by linarith
    have hlogA : Real.log A ≤ -Real.log (1 / ε) := by
      rw [one_div, Real.log_inv, neg_neg]
      exact Real.log_le_log hA hAε
    have hmulA : 2 * v * Real.log A ≤ -(2 * v * Real.log (1 / ε)) := by
      have h1 := mul_le_mul_of_nonneg_left hlogA (by positivity : 0 ≤ 2 * v)
      linarith
    have hrew : v * ((2 : ℝ) * Real.log A - Real.log (y + Real.sqrt (A ^ 2 + y ^ 2))) =
        2 * v * Real.log A - v * Real.log (y + Real.sqrt (A ^ 2 + y ^ 2)) := by ring
    rw [hrew]
    linarith

/-- **Spacelike logarithmic variable pairing lower bound (`Main.tex:325`).** For `0 < A ≤ ε`,
`1 ≤ s ≤ S`, and any `u : ℝ`,
`2 * max u 0 * ln(1 / ε) - S / (2e) ≤ -u * ln(-u / s + √(A² + (u / s)²))`. -/
private lemma spacelike_logPlus_pairing_lower_bound {A ε s S : ℝ}
    (hA : 0 < A) (hAε : A ≤ ε) (hs1 : 1 ≤ s) (hsS : s ≤ S) (u : ℝ) :
    2 * max u 0 * Real.log (1 / ε) - S / (2 * Real.exp 1) ≤
      -u * Real.log (-u / s + Real.sqrt (A ^ 2 + (u / s) ^ 2)) := by
  have hs_pos : 0 < s := by linarith
  have hS_pos : 0 < S := by linarith
  have hlog_pos : ∀ z : ℝ, 0 < z + Real.sqrt (A ^ 2 + z ^ 2) := fun z ↦ by
    have hlt : |z| < Real.sqrt (A ^ 2 + z ^ 2) := by
      calc |z| = Real.sqrt (z ^ 2) := (Real.sqrt_sq_eq_abs z).symm
        _ < Real.sqrt (A ^ 2 + z ^ 2) :=
          Real.sqrt_lt_sqrt (sq_nonneg z) (by nlinarith [sq_pos_of_pos hA])
    linarith [neg_abs_le z]
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
  · have hmax : max u 0 = 0 := max_eq_right hu_neg.le
    rw [hmax, mul_zero, zero_mul, zero_sub]
    set v := -u
    have hv_pos : 0 < v := neg_pos.mpr hu_neg
    set y := v / s
    have hy_pos : 0 < y := div_pos hv_pos hs_pos
    rw [show (u / s) ^ 2 = y ^ 2 by dsimp only [y, v]; ring]
    have hv_ge : 2 * v / S ≤ 2 * y := by
      dsimp only [y]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) hs_pos hsS
    have hge_2y : 2 * y ≤ y + Real.sqrt (A ^ 2 + y ^ 2) := by
      have hlt : y < Real.sqrt (A ^ 2 + y ^ 2) := by
        calc y = Real.sqrt (y ^ 2) := (Real.sqrt_sq hy_pos.le).symm
          _ < Real.sqrt (A ^ 2 + y ^ 2) :=
            Real.sqrt_lt_sqrt (sq_nonneg y) (by nlinarith [sq_pos_of_pos hA])
      linarith
    have hlog_ge : Real.log (2 * v / S) ≤ Real.log (y + Real.sqrt (A ^ 2 + y ^ 2)) :=
      Real.log_le_log (by positivity) (hv_ge.trans hge_2y)
    have hmul_ge := mul_le_mul_of_nonneg_left hlog_ge hv_pos.le
    have hbound := real_mul_log_ge_neg_inv_exp (div_pos (mul_pos two_pos hv_pos) hS_pos)
    have hscaled : -(S / (2 * Real.exp 1)) ≤ v * Real.log (2 * v / S) := by
      have h1 := mul_le_mul_of_nonneg_left hbound (div_nonneg hS_pos.le two_pos.le)
      have h2 : S / 2 * (-(1 / Real.exp 1)) = -(S / (2 * Real.exp 1)) := by ring
      have h3 : S / 2 * (2 * v / S * Real.log (2 * v / S)) = v * Real.log (2 * v / S) := by
        field_simp [hS_pos.ne']
      linarith
    linarith
  · simp only [max_self, mul_zero, zero_mul, zero_sub, neg_zero]
    exact neg_nonpos.mpr (by positivity)
  · have hmax : max u 0 = u := max_eq_left hu_pos.le
    rw [hmax]
    set x := u / s
    have hx_pos : 0 < x := div_pos hu_pos hs_pos
    have hneg_u : -u / s = -x := by dsimp only [x]; ring
    have hsq_u : (u / s) ^ 2 = x ^ 2 := rfl
    rw [hneg_u, hsq_u]
    have hsum_pos : 0 < x + Real.sqrt (A ^ 2 + x ^ 2) := hlog_pos x
    have hprod : (-x + Real.sqrt (A ^ 2 + x ^ 2)) * (x + Real.sqrt (A ^ 2 + x ^ 2)) = A ^ 2 := by
      have hsq := Real.sq_sqrt (by positivity : 0 ≤ A ^ 2 + x ^ 2)
      calc (-x + Real.sqrt (A ^ 2 + x ^ 2)) * (x + Real.sqrt (A ^ 2 + x ^ 2))
          = Real.sqrt (A ^ 2 + x ^ 2) ^ 2 - x ^ 2 := by ring
        _ = A ^ 2 := by linarith
    have hrat : -x + Real.sqrt (A ^ 2 + x ^ 2) = A ^ 2 / (x + Real.sqrt (A ^ 2 + x ^ 2)) :=
      eq_div_of_mul_eq hsum_pos.ne' hprod
    rw [hrat, Real.log_div (sq_pos_of_pos hA).ne' hsum_pos.ne', Real.log_pow]
    push_cast
    have hu_ge : 2 * u / S ≤ 2 * x := by
      dsimp only [x]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) hs_pos hsS
    have hge_2x : 2 * x ≤ x + Real.sqrt (A ^ 2 + x ^ 2) := by
      have hlt : x < Real.sqrt (A ^ 2 + x ^ 2) := by
        calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx_pos.le).symm
          _ < Real.sqrt (A ^ 2 + x ^ 2) :=
            Real.sqrt_lt_sqrt (sq_nonneg x) (by nlinarith [sq_pos_of_pos hA])
      linarith
    have hlog_ge : Real.log (2 * u / S) ≤ Real.log (x + Real.sqrt (A ^ 2 + x ^ 2)) :=
      Real.log_le_log (by positivity) (hu_ge.trans hge_2x)
    have hmul_ge := mul_le_mul_of_nonneg_left hlog_ge hu_pos.le
    have hbound := real_mul_log_ge_neg_inv_exp (div_pos (mul_pos two_pos hu_pos) hS_pos)
    have hscaled : -(S / (2 * Real.exp 1)) ≤ u * Real.log (2 * u / S) := by
      have h1 := mul_le_mul_of_nonneg_left hbound (div_nonneg hS_pos.le two_pos.le)
      have h2 : S / 2 * (-(1 / Real.exp 1)) = -(S / (2 * Real.exp 1)) := by ring
      have h3 : S / 2 * (2 * u / S * Real.log (2 * u / S)) = u * Real.log (2 * u / S) := by
        field_simp [hS_pos.ne']
      linarith
    have hlogA : Real.log A ≤ -Real.log (1 / ε) := by
      rw [one_div, Real.log_inv, neg_neg]
      exact Real.log_le_log hA hAε
    have hmulA : 2 * u * Real.log (1 / ε) ≤ -(2 * u * Real.log A) := by
      have h1 := mul_le_mul_of_nonneg_left hlogA (by positivity : 0 ≤ 2 * u)
      linarith
    have hrew : -u * ((2 : ℝ) * Real.log A - Real.log (x + Real.sqrt (A ^ 2 + x ^ 2))) =
        -(2 * u * Real.log A) + u * Real.log (x + Real.sqrt (A ^ 2 + x ^ 2)) := by ring
    rw [hrew]
    linarith

private lemma sqrt_add_sq_two_le_hn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ a + b)]
  exact Real.sqrt_le_sqrt (by nlinarith)

private lemma sqrt_mul_cosh_arsinh_eq_hn {a s u : ℝ} (ha : 0 < a) (hs : 0 < s) :
    s * a * Real.cosh (Real.arsinh (u / (a * s))) = Real.sqrt (a ^ 2 * s ^ 2 + u ^ 2) := by
  have h1 := Real.cosh_sq_sub_sinh_sq (Real.arsinh (u / (a * s)))
  rw [Real.sinh_arsinh] at h1
  have hhyp : Real.cosh (Real.arsinh (u / (a * s))) ^ 2 = 1 + (u / (a * s)) ^ 2 := by
    linarith
  have hsq : (s * a * Real.cosh (Real.arsinh (u / (a * s)))) ^ 2 = a ^ 2 * s ^ 2 + u ^ 2 := by
    calc (s * a * Real.cosh (Real.arsinh (u / (a * s)))) ^ 2
        = s ^ 2 * a ^ 2 * Real.cosh (Real.arsinh (u / (a * s))) ^ 2 := by ring
      _ = s ^ 2 * a ^ 2 * (1 + (u / (a * s)) ^ 2) := by rw [hhyp]
      _ = a ^ 2 * s ^ 2 + u ^ 2 := by field_simp [ha.ne', hs.ne']
  rw [← hsq, Real.sqrt_sq (mul_nonneg (mul_nonneg hs.le ha.le) (Real.cosh_pos _).le)]

private lemma log_add_arsinh_eq_hn {a s u : ℝ} (ha : 0 < a) (hs : 0 < s) :
    Real.log a + Real.arsinh (u / (a * s)) =
      Real.log (u / s + Real.sqrt (a ^ 2 + (u / s) ^ 2)) := by
  change Real.log a + Real.log (u / (a * s) + Real.sqrt (1 + (u / (a * s)) ^ 2)) =
    Real.log (u / s + Real.sqrt (a ^ 2 + (u / s) ^ 2))
  have hsq : 1 + (u / (a * s)) ^ 2 = (a ^ 2 + (u / s) ^ 2) / a ^ 2 := by
    field_simp [ha.ne', hs.ne']
  have hmul_sqrt : a * Real.sqrt (1 + (u / (a * s)) ^ 2) = Real.sqrt (a ^ 2 + (u / s) ^ 2) := by
    rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le, mul_div_cancel₀ _ ha.ne']
  have hpos1 : 0 < u / (a * s) + Real.sqrt (1 + (u / (a * s)) ^ 2) := by
    have hlt : |u / (a * s)| < Real.sqrt (1 + (u / (a * s)) ^ 2) := by
      calc |u / (a * s)| = Real.sqrt ((u / (a * s)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ < Real.sqrt (1 + (u / (a * s)) ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith [neg_abs_le (u / (a * s))]
  rw [← Real.log_mul ha.ne' hpos1.ne', mul_add, hmul_sqrt]
  congr 1
  have ha_mul : a * (u / (a * s)) = u / s := by field_simp [ha.ne', hs.ne']
  rw [ha_mul]

section ClosedManifoldNullHorizonLimits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma continuous_inner_tangent_hn {V W : (x : M) → TangentSpace I x}
    (hV : Continuous (fun x ↦ (⟨x, V x⟩ : TangentBundle I M)))
    (hW : Continuous (fun x ↦ (⟨x, W x⟩ : TangentBundle I M))) :
    Continuous (fun x ↦ inner ℝ (V x) (W x)) :=
  Continuous.inner_bundle (B := M) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id) hV hW

omit [I.Boundaryless] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma mvfderiv_log_abs_neg_eq_hn {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hf_neg : ∀ x, f x < 0) (x : M) (Y : TangentSpace I x) :
    mvfderiv I (fun y ↦ Real.log |f y|) x Y =
      inner ℝ (TauCeti.Manifold.mgradient I f x) Y / f x := by
  have hfun : (fun y ↦ Real.log |f y|) = Real.log ∘ (-f) := by
    funext y; simp [abs_of_neg (hf_neg y)]
  have hmd : MDifferentiableAt I 𝓘(ℝ) (-f) x :=
    ((hf.neg).of_le (by norm_num)).mdifferentiable one_ne_zero x
  have hcomp := TauCeti.mvfderiv_scalar_comp hmd
    (Real.hasDerivAt_log (neg_pos.mpr (hf_neg x)).ne').differentiableAt
  rw [hfun, hcomp, smul_apply, Pi.neg_apply,
    (Real.hasDerivAt_log (neg_pos.mpr (hf_neg x)).ne').deriv,
    smul_eq_mul, mvfderiv_neg, neg_apply, TauCeti.Manifold.inner_mgradient]
  field_simp [(hf_neg x).ne]

/-- **Theorem `thm:limit_horizon_spacelike` (null-frame timelike blowdown and OEE
non-solvability, `Main.tex:308–331`).** Uses `timelikeQLE_horizon_logPlus_decomposition` to cancel
`∇ln|H|` against `α_J` in `ỹ = ln|H| + θ` and derives `QLE^{new}_k → -∞` and `div j^{new}_k ≠ 0`
directly from smooth uniform bounds (`|H₀| ≤ H₀_max`, `‖α_{H₀}‖ ≤ A₀`, `Θ_+ < 0`,
`Θ_- ≤ -c_- < 0`, `‖∇Θ_-‖ ≤ M_-`, `|connNull(∇τ)| ≤ C_conn`, `‖∇τ‖ ≤ G < 1`, `|Δτ| ≤ D`),
`|H_k| → 0` uniformly, and non-`ℝ³`-embeddability of the limiting horizon. -/
theorem timelikeQLE_nullFrame_tendsto_atBot_and_no_OEE_of_not_isometricEmbedding_R3
    [ConnectedSpace M]
    (absH0 : ℕ → M → ℝ) (αH0 : ℕ → (x : M) → TangentSpace I x)
    (θPlus θMinus τ : ℕ → M → ℝ)
    (connNull : ℕ → (x : M) → TangentSpace I x → ℝ)
    (αJ : ℕ → (x : M) → TangentSpace I x)
    (X_lim : M → Fin 4 → ℝ) (T₀ : Fin 4 → ℝ)
    (hno_emb : ¬ ∃ X₀ : M → EuclideanSpace ℝ (Fin 3),
      PaperLib.Geometry.Riemannian.IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ X₀)
    (hX_lim : IsMinkowskiIsometricEmbedding I ∞ X_lim)
    (hT₀ : IsFutureTimelikeMinkowski T₀)
    (habsH0 : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (absH0 k))
    (habsH0_pos : ∀ k x, 0 < absH0 k x)
    {H₀_max : ℝ} (habsH0_le : ∀ k x, absH0 k x ≤ H₀_max)
    (hαH0 : ∀ k, ContMDiff I I.tangent ∞ (T% (αH0 k)))
    {A₀ : ℝ} (hαH0_bound : ∀ k x, ‖αH0 k x‖ ≤ A₀)
    (hθPlus : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (θPlus k))
    (hθMinus : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (θMinus k))
    (hPlus_neg : ∀ k x, θPlus k x < 0)
    {c_minus M_minus : ℝ} (hc_minus : 0 < c_minus)
    (hMinus_le : ∀ k x, θMinus k x ≤ -c_minus)
    (hθMinus_grad : ∀ k x, ‖TauCeti.Manifold.mgradient I (θMinus k) x‖ ≤ M_minus)
    (hconn_cont : ∀ k, Continuous (fun x ↦ connNull k x (TauCeti.Manifold.mgradient I (τ k) x)))
    {C_conn : ℝ}
    (hconn_bound : ∀ k x, |connNull k x (TauCeti.Manifold.mgradient I (τ k) x)| ≤ C_conn)
    (hαJ : ∀ k, ContMDiff I I.tangent ∞ (T% (αJ k)))
    (hαJ_eq : ∀ k x (Y : TangentSpace I x),
      inner ℝ (αJ k x) Y =
        mvfderiv I (fun y ↦ Real.log (Real.sqrt (θPlus k y * θMinus k y))) x Y -
          mvfderiv I (fun y ↦ Real.log |θMinus k y|) x Y -
          (1 / 2 : ℝ) * connNull k x Y)
    (hτ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (τ k))
    {G D : ℝ} (hG1 : G < 1)
    (hgrad_bound : ∀ k x, ‖TauCeti.Manifold.mgradient I (τ k) x‖ ≤ G)
    (hlap_bound : ∀ k x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ≤ D)
    (hlap_conv : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x : M,
      |TauCeti.Manifold.laplaceBeltrami I (τ k) x -
        TauCeti.Manifold.laplaceBeltrami I (minkowskiTimeFunction X_lim T₀) x| ≤ ε)
    (habsH_tendsto : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x : M,
      Real.sqrt (θPlus k x * θMinus k x) ≤ ε) :
    let absH : ℕ → M → ℝ := fun k x ↦ Real.sqrt (θPlus k x * θMinus k x)
    Tendsto (fun k ↦ timelikeQLE I (absH0 k) (absH k) (αH0 k) (αJ k) (τ k))
        atTop atBot ∧
      ∃ N : ℕ, ∀ k ≥ N,
        ¬ ∀ x : M, TauCeti.Manifold.divergence I
          (timelikeCurrent I (absH0 k) (absH k) (αH0 k) (αJ k) (τ k)) x = 0 := by
  intro absH
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold I (2 + 1) M := IsManifold.of_le (n := ∞) (by decide)
  let μ := TauCeti.riemannianVolume I M
  have hfin : IsFiniteMeasure μ := by infer_instance
  let V := μ.real Set.univ
  have hMinus_neg : ∀ k x, θMinus k x < 0 := fun k x ↦
    (hMinus_le k x).trans_lt (neg_lt_zero.mpr hc_minus)
  have hprod_pos : ∀ k x, 0 < θPlus k x * θMinus k x := fun k x ↦
    mul_pos_of_neg_of_neg (hPlus_neg k x) (hMinus_neg k x)
  have habsH_pos : ∀ k x, 0 < absH k x := fun k x ↦ Real.sqrt_pos.mpr (hprod_pos k x)
  have habsH : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (absH k) := fun k ↦
    contMDiff_sqrt_pos ((hθPlus k).mul (hθMinus k)) (hprod_pos k)
  obtain ⟨c₀, hc₀, hlap_lb⟩ :=
    eventually_integral_abs_laplaceBeltrami_ge_of_not_isometricEmbedding_R3
      τ X_lim T₀ hno_emb hX_lim hT₀ hτ hlap_conv
  have hne : Nonempty M := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    rw [Filter.eventually_atTop] at hlap_lb
    obtain ⟨N, hN⟩ := hlap_lb
    have h0 := hN N le_rfl
    rw [MeasureTheory.integral_of_isEmpty] at h0
    linarith
  obtain ⟨x₀⟩ := hne
  have hH₀_nn : 0 ≤ H₀_max := (habsH0_pos 0 x₀).le.trans (habsH0_le 0 x₀)
  have hA₀_nn : 0 ≤ A₀ := (norm_nonneg (αH0 0 x₀)).trans (hαH0_bound 0 x₀)
  have hG_nn : 0 ≤ G :=
    (norm_nonneg (TauCeti.Manifold.mgradient I (τ 0) x₀)).trans (hgrad_bound 0 x₀)
  have hD_nn : 0 ≤ D := (abs_nonneg _).trans (hlap_bound 0 x₀)
  have hM_nn : 0 ≤ M_minus :=
    (norm_nonneg (TauCeti.Manifold.mgradient I (θMinus 0) x₀)).trans (hθMinus_grad 0 x₀)
  have hC_nn : 0 ≤ C_conn := (abs_nonneg _).trans (hconn_bound 0 x₀)
  let S := Real.sqrt (1 + G ^ 2)
  let B_tl := (H₀_max * S + D) + A₀ * G + (D + 1) + (M_minus * G) / c_minus +
    (1 / 2 : ℝ) * C_conn
  have hblowdown : Tendsto (fun k ↦ timelikeQLE I (absH0 k) (absH k) (αH0 k) (αJ k) (τ k))
      atTop atBot := by
    rw [Filter.tendsto_atBot]
    intro R
    rw [Filter.eventually_atTop]
    let L := max 1 ((-8 * Real.pi * R + B_tl * V + (1 / (2 * Real.exp 1)) * V) / c₀)
    have hL1 : 1 ≤ L := le_max_left _ _
    let ε := min (1 / 2 : ℝ) (Real.exp (-L))
    have hε_pos : 0 < ε := lt_min (by norm_num) (Real.exp_pos _)
    have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hlog_ge : L ≤ Real.log (1 / ε) := by
      have h1 : 1 / Real.exp (-L) ≤ 1 / ε :=
        one_div_le_one_div_of_le hε_pos (min_le_right _ _)
      have hexp_eq : 1 / Real.exp (-L) = Real.exp L := by rw [Real.exp_neg]; field_simp
      rw [hexp_eq] at h1
      calc L = Real.log (Real.exp L) := (Real.log_exp L).symm
        _ ≤ Real.log (1 / ε) := Real.log_le_log (Real.exp_pos L) h1
    obtain ⟨N₁, hN₁⟩ := habsH_tendsto ε hε_pos
    rw [eventually_atTop] at hlap_lb
    obtain ⟨N₂, hN₂⟩ := hlap_lb
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have hk1 : N₁ ≤ k := le_of_max_le_left hk
    have hk2 : N₂ ≤ k := le_of_max_le_right hk
    have hgrad_lt : ∀ x, ‖TauCeti.Manifold.mgradient I (τ k) x‖ < 1 :=
      fun x ↦ (hgrad_bound k x).trans_lt hG1
    have hgrad_sq_lt : ∀ x, ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2 < 1 := fun x ↦ by
      nlinarith [hgrad_lt x, norm_nonneg (TauCeti.Manifold.mgradient I (τ k) x)]
    let θ₀ := referenceGaugeAngle I (absH0 k) (τ k)
    let θ := timelikeSurfaceAngle I (absH k) (τ k)
    let yTilde : M → ℝ := fun x ↦
      timelikeHorizonLogPlus (absH k x) (‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2)
        (TauCeti.Manifold.laplaceBeltrami I (τ k) x)
    have hθ₀_sm : ContMDiff I 𝓘(ℝ) ∞ θ₀ :=
      contMDiff_referenceGaugeAngle (habsH0 k) (habsH0_pos k) (hτ k)
    have hθ_sm : ContMDiff I 𝓘(ℝ) ∞ θ :=
      contMDiff_timelikeSurfaceAngle (habsH k) (habsH_pos k) (hτ k) hgrad_lt
    have hlogH_sm : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.log (absH k x)) := fun x ↦
      ((Real.contDiffAt_log.mpr (habsH_pos k x).ne').contMDiffAt).comp x (habsH k x)
    have hyTilde_eq : yTilde = fun x ↦ Real.log (absH k x) + θ x := by
      funext x; exact timelikeHorizonLogPlus_eq_log_add_angle (habsH_pos k x) (hgrad_sq_lt x)
    have hyTilde_sm : ContMDiff I 𝓘(ℝ) ∞ yTilde := by rw [hyTilde_eq]; exact hlogH_sm.add hθ_sm
    have hgrad_τ := contMDiff_mgradient_inf (hτ k)
    have hgrad_θM := contMDiff_mgradient_inf (hθMinus k)
    have hΔτ := contMDiff_laplaceBeltrami_inf (hτ k)
    have hΔy := contMDiff_laplaceBeltrami_inf hyTilde_sm
    have hgn_cont : Continuous (fun x ↦ ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) :=
      (Continuous.norm_bundle (B := M) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
        hgrad_τ.continuous).pow 2
    let rem : M → ℝ := fun x ↦
      Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) *
          Real.cosh (θ₀ x) * absH0 k x +
        θ₀ x * TauCeti.Manifold.laplaceBeltrami I (τ k) x -
        inner ℝ (αH0 k x) (TauCeti.Manifold.mgradient I (τ k) x) +
        Real.sqrt (TauCeti.Manifold.laplaceBeltrami I (τ k) x ^ 2 +
          absH k x ^ 2 * (1 - ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2)) -
        mvfderiv I (fun y ↦ Real.log |θMinus k y|) x (TauCeti.Manifold.mgradient I (τ k) x) -
        (1 / 2 : ℝ) * connNull k x (TauCeti.Manifold.mgradient I (τ k) x)
    have hlogM_eq : (fun x ↦ mvfderiv I (fun y ↦ Real.log |θMinus k y|) x
          (TauCeti.Manifold.mgradient I (τ k) x)) =
        fun x ↦ inner ℝ (TauCeti.Manifold.mgradient I (θMinus k) x)
          (TauCeti.Manifold.mgradient I (τ k) x) / θMinus k x := by
      funext x
      exact mvfderiv_log_abs_neg_eq_hn (hθMinus k) (hMinus_neg k) x _
    have hlogM_cont : Continuous (fun x ↦ mvfderiv I (fun y ↦ Real.log |θMinus k y|) x
        (TauCeti.Manifold.mgradient I (τ k) x)) := by
      rw [hlogM_eq]
      exact (continuous_inner_tangent_hn hgrad_θM.continuous hgrad_τ.continuous).div
        (hθMinus k).continuous fun x ↦ (hMinus_neg k x).ne
    have hrem_cont : Continuous rem :=
      ((((((continuous_const.add hgn_cont).sqrt.mul
        (Real.continuous_cosh.comp hθ₀_sm.continuous)).mul
        (habsH0 k).continuous).add (hθ₀_sm.continuous.mul hΔτ.continuous)).sub
        (continuous_inner_tangent_hn (hαH0 k).continuous hgrad_τ.continuous)).add
        ((hΔτ.continuous.pow 2).add (((habsH k).continuous.pow 2).mul
          (continuous_const.sub hgn_cont))).sqrt |>.sub hlogM_cont).sub
        (continuous_const.mul (hconn_cont k))
    have hrem_pw : ∀ x : M, rem x ≤ B_tl := fun x ↦ by
      set g := TauCeti.Manifold.mgradient I (τ k) x
      set u := TauCeti.Manifold.laplaceBeltrami I (τ k) x
      set s_sp := Real.sqrt (1 + ‖g‖ ^ 2)
      have hs_sp_pos : 0 < s_sp := Real.sqrt_pos.mpr (by positivity)
      have hs_sp_le : s_sp ≤ S := by
        apply Real.sqrt_le_sqrt
        have := hgrad_bound k x
        have := norm_nonneg g
        nlinarith
      have hterm1 : s_sp * Real.cosh (θ₀ x) * absH0 k x ≤ H₀_max * S + D := by
        have hcomm : s_sp * Real.cosh (θ₀ x) * absH0 k x =
            s_sp * absH0 k x * Real.cosh (θ₀ x) := by ring
        rw [hcomm]
        have hθ₀_eq : θ₀ x = Real.arsinh (-u / (absH0 k x * s_sp)) := rfl
        have hcosh := sqrt_mul_cosh_arsinh_eq_hn (habsH0_pos k x) hs_sp_pos (u := -u)
        have hsq2 : Real.sqrt ((absH0 k x * s_sp) ^ 2 + |u| ^ 2) ≤ absH0 k x * s_sp + |u| :=
          sqrt_add_sq_two_le_hn (mul_nonneg (habsH0_pos k x).le hs_sp_pos.le) (abs_nonneg u)
        have hmul_le : absH0 k x * s_sp ≤ H₀_max * S :=
          mul_le_mul (habsH0_le k x) hs_sp_le hs_sp_pos.le hH₀_nn
        have hrad : absH0 k x ^ 2 * s_sp ^ 2 + (-u) ^ 2 = (absH0 k x * s_sp) ^ 2 + |u| ^ 2 := by
          rw [sq_abs]; ring
        rw [hθ₀_eq, hcosh, hrad]
        linarith [hlap_bound k x]
      have hterm2 : θ₀ x * u ≤ 0 := by
        rcases le_total 0 u with hu | hu
        · have harg : -u / (absH0 k x * s_sp) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu)
              (mul_pos (habsH0_pos k x) hs_sp_pos).le
          have hars : θ₀ x ≤ 0 := by
            simpa [θ₀, referenceGaugeAngle_def, s_sp, u, g] using
              Real.arsinh_strictMono.monotone harg
          exact mul_nonpos_of_nonpos_of_nonneg hars hu
        · have harg : 0 ≤ -u / (absH0 k x * s_sp) :=
            div_nonneg (neg_nonneg.mpr hu) (mul_pos (habsH0_pos k x) hs_sp_pos).le
          have hars : 0 ≤ θ₀ x := by
            simpa [θ₀, referenceGaugeAngle_def, s_sp, u, g] using
              Real.arsinh_strictMono.monotone harg
          exact mul_nonpos_of_nonneg_of_nonpos hars hu
      have hterm3 : -inner ℝ (αH0 k x) g ≤ A₀ * G := by
        have hcs := abs_real_inner_le_norm (αH0 k x) g
        have h1 : |inner ℝ (αH0 k x) g| ≤ A₀ * G :=
          hcs.trans (mul_le_mul (hαH0_bound k x) (hgrad_bound k x) (norm_nonneg g) hA₀_nn)
        linarith [(abs_le.mp h1).1]
      have hterm4 : Real.sqrt (u ^ 2 + absH k x ^ 2 * (1 - ‖g‖ ^ 2)) ≤ D + 1 := by
        have hsub_le : 1 - ‖g‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg g]
        have hsub_nn : 0 ≤ 1 - ‖g‖ ^ 2 := sub_nonneg.mpr (hgrad_sq_lt x).le
        have hle_rad : u ^ 2 + absH k x ^ 2 * (1 - ‖g‖ ^ 2) ≤ |u| ^ 2 + (1 : ℝ) ^ 2 := by
          have hA1 : absH k x ≤ 1 := (hN₁ k hk1 x).trans hε_le1
          have hsqA : absH k x ^ 2 ≤ 1 := by nlinarith [(habsH_pos k x).le]
          rw [sq_abs]
          nlinarith [sq_nonneg (absH k x)]
        calc Real.sqrt (u ^ 2 + absH k x ^ 2 * (1 - ‖g‖ ^ 2))
            ≤ Real.sqrt (|u| ^ 2 + 1 ^ 2) := Real.sqrt_le_sqrt hle_rad
          _ ≤ |u| + 1 := sqrt_add_sq_two_le_hn (abs_nonneg u) zero_le_one
          _ ≤ D + 1 := by linarith [hlap_bound k x]
      have hterm5 : -mvfderiv I (fun y ↦ Real.log |θMinus k y|) x g ≤ (M_minus * G) / c_minus := by
        rw [congrFun hlogM_eq x]
        have hcs := abs_real_inner_le_norm (TauCeti.Manifold.mgradient I (θMinus k) x) g
        have hnum : |inner ℝ (TauCeti.Manifold.mgradient I (θMinus k) x) g| ≤ M_minus * G :=
          hcs.trans (mul_le_mul (hθMinus_grad k x) (hgrad_bound k x) (norm_nonneg g) hM_nn)
        have hden : c_minus ≤ |θMinus k x| := by
          rw [abs_of_neg (hMinus_neg k x)]
          linarith [hMinus_le k x]
        have habs : |inner ℝ (TauCeti.Manifold.mgradient I (θMinus k) x) g / θMinus k x| ≤
            (M_minus * G) / c_minus := by
          rw [abs_div]
          exact div_le_div₀ (by positivity) hnum hc_minus hden
        linarith [(abs_le.mp habs).1]
      have hterm6 : -((1 / 2 : ℝ) * connNull k x g) ≤ (1 / 2 : ℝ) * C_conn := by
        linarith [(abs_le.mp (hconn_bound k x)).1]
      change (s_sp * Real.cosh (θ₀ x) * absH0 k x + θ₀ x * u - inner ℝ (αH0 k x) g +
        Real.sqrt (u ^ 2 + absH k x ^ 2 * (1 - ‖g‖ ^ 2)) -
        mvfderiv I (fun y ↦ Real.log |θMinus k y|) x g - (1 / 2 : ℝ) * connNull k x g) ≤ B_tl
      dsimp only [B_tl]
      linarith
    have hrem_int_le : ∫ x, rem x ∂μ ≤ B_tl * V := by
      have hi_r : Integrable rem μ :=
        hrem_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint := integral_mono hi_r (integrable_const _) hrem_pw
      rwa [integral_const, smul_eq_mul, mul_comm V B_tl] at hint
    have hibp := TauCeti.Manifold.integral_mul_laplaceBeltrami (I := I)
      ((hτ k).of_le (by norm_num)) (HasCompactSupport.of_compactSpace (τ k))
      (hyTilde_sm.of_le (by norm_num))
    have hibp_swap := TauCeti.Manifold.integral_mul_laplaceBeltrami (I := I)
      (hyTilde_sm.of_le (by norm_num)) (HasCompactSupport.of_compactSpace yTilde)
      ((hτ k).of_le (by norm_num))
    have hpair_eq : -∫ x, τ k x * TauCeti.Manifold.laplaceBeltrami I yTilde x ∂μ =
        ∫ x, -(yTilde x * TauCeti.Manifold.laplaceBeltrami I (τ k) x) ∂μ := by
      have hcomm : ∫ x, inner ℝ (TauCeti.Manifold.mgradient I (τ k) x)
            (TauCeti.Manifold.mgradient I yTilde x) ∂μ =
          ∫ x, inner ℝ (TauCeti.Manifold.mgradient I yTilde x)
            (TauCeti.Manifold.mgradient I (τ k) x) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
      rw [integral_neg]
      linarith
    have hpw_ub : ∀ x : M, -(yTilde x * TauCeti.Manifold.laplaceBeltrami I (τ k) x) ≤
        -(2 * max (-TauCeti.Manifold.laplaceBeltrami I (τ k) x) 0 * Real.log (1 / ε)) +
          1 / (2 * Real.exp 1) := by
      intro x
      have hsub_pos : 0 < 1 - ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2 := by
        nlinarith [hgrad_lt x, norm_nonneg (TauCeti.Manifold.mgradient I (τ k) x)]
      set s := Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2)
      have hs0 : 0 < s := Real.sqrt_pos.mpr hsub_pos
      have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr
        (by linarith [sq_nonneg ‖TauCeti.Manifold.mgradient I (τ k) x‖])
      have htl := timelike_logPlus_pairing_upper_bound (habsH_pos k x) (hN₁ k hk1 x) hs0 hs1
        (TauCeti.Manifold.laplaceBeltrami I (τ k) x)
      have hy_eq : yTilde x = Real.log (TauCeti.Manifold.laplaceBeltrami I (τ k) x / s +
          Real.sqrt (absH k x ^ 2 + (TauCeti.Manifold.laplaceBeltrami I (τ k) x / s) ^ 2)) := by
        have h1 := log_add_arsinh_eq_hn (habsH_pos k x) hs0
          (u := TauCeti.Manifold.laplaceBeltrami I (τ k) x)
        have hθ_eq : θ x = Real.arsinh (TauCeti.Manifold.laplaceBeltrami I (τ k) x /
            (absH k x * s)) := rfl
        rw [congrFun hyTilde_eq x, hθ_eq, h1]
      rw [hy_eq]
      linarith
    have hi_lb : Integrable (fun x ↦ -(yTilde x * TauCeti.Manifold.laplaceBeltrami I (τ k) x)) μ :=
      (hyTilde_sm.continuous.mul hΔτ.continuous).neg.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi_ub : Integrable (fun x ↦
        -(2 * max (-TauCeti.Manifold.laplaceBeltrami I (τ k) x) 0 * Real.log (1 / ε)) +
          1 / (2 * Real.exp 1)) μ :=
      ((((hΔτ.continuous.neg.max continuous_const).const_mul 2).mul
        continuous_const).neg.add continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_mono := integral_mono hi_lb hi_ub hpw_ub
    have hi_neg_max : Integrable (fun x ↦
        -(2 * max (-TauCeti.Manifold.laplaceBeltrami I (τ k) x) 0 * Real.log (1 / ε))) μ :=
      (((hΔτ.continuous.neg.max continuous_const).const_mul 2).mul
        continuous_const).neg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmul_assoc : (fun x ↦ 2 * max (-TauCeti.Manifold.laplaceBeltrami I (τ k) x) 0 *
          Real.log (1 / ε)) =
        fun x ↦ (2 * Real.log (1 / ε)) * max (-TauCeti.Manifold.laplaceBeltrami I (τ k) x) 0 := by
      funext x; ring
    rw [integral_add hi_neg_max (integrable_const _), integral_neg, integral_neg, hmul_assoc,
      integral_const_mul, integral_const, smul_eq_mul,
      (integral_max_laplaceBeltrami_eq_half_integral_abs ((hτ k).of_le (by norm_num))).2]
      at hint_mono
    have h2half : -(2 * Real.log (1 / ε) *
        ((1 / 2 : ℝ) * ∫ x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ∂μ)) =
        -(Real.log (1 / ε) * ∫ x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ∂μ) := by ring
    rw [h2half, mul_comm V] at hint_mono
    have hlog_nn : 0 ≤ Real.log (1 / ε) := (by linarith : (0 : ℝ) ≤ L).trans hlog_ge
    have hprod_lb : c₀ * L ≤
        Real.log (1 / ε) * ∫ x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ∂μ := by
      calc c₀ * L ≤ (∫ x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ∂μ) * Real.log (1 / ε) :=
            mul_le_mul (hN₂ k hk2) hlog_ge (by linarith) (by linarith [hc₀, hN₂ k hk2])
        _ = Real.log (1 / ε) * ∫ x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ∂μ := by ring
    have hL_ge : (-8 * Real.pi * R + B_tl * V + (1 / (2 * Real.exp 1)) * V) / c₀ ≤ L :=
      le_max_right _ _
    have hL_mul : -8 * Real.pi * R + B_tl * V + (1 / (2 * Real.exp 1)) * V ≤ c₀ * L := by
      rwa [div_le_iff₀ hc₀, mul_comm L c₀] at hL_ge
    have hdecomp :
        8 * Real.pi * timelikeQLE I (absH0 k) (absH k) (αH0 k) (αJ k) (τ k) =
          ∫ x, (rem x - τ k x * TauCeti.Manifold.laplaceBeltrami I yTilde x) ∂μ :=
      timelikeQLE_horizon_logPlus_decomposition
        (absH0 k) (αH0 k) (θPlus k) (θMinus k) (τ k) (connNull k) (αJ k)
        (habsH0 k) (habsH0_pos k) (hαH0 k) (hθPlus k) (hθMinus k) (hPlus_neg k) (hMinus_neg k)
        (hconn_cont k) (hαJ_eq k) (hτ k) hgrad_lt
    have hi_rem : Integrable rem μ :=
      hrem_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_y : Integrable (fun x ↦ τ k x * TauCeti.Manifold.laplaceBeltrami I yTilde x) μ :=
      ((hτ k).continuous.mul hΔy.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hi_rem hi_y] at hdecomp
    have h8pi : 8 * Real.pi * timelikeQLE I (absH0 k) (absH k) (αH0 k) (αJ k) (τ k) ≤
        8 * Real.pi * R := by
      rw [integral_neg] at hpair_eq
      dsimp only [μ] at hdecomp hpair_eq hint_mono hrem_int_le hprod_lb
      linarith
    have hpi : 0 < 8 * Real.pi := by positivity
    exact (mul_le_mul_iff_right₀ hpi).mp h8pi
  refine ⟨hblowdown, no_timelikeOEE_solution_near_horizon absH0 absH τ αH0 αJ
    habsH0 habsH0_pos habsH habsH_pos hαH0 hαJ hτ
    (fun k x ↦ (hgrad_bound k x).trans_lt hG1) hblowdown⟩

/-- **Theorem `thm:limit_horizon_spacelike` (null-frame spacelike blowup and OEE
non-solvability, `Main.tex:308–331`).** Uses the logarithmic variable `ỹ_{sp} = ln|H| + θ`
to cancel `∇ln|H|` against `α_H` and derives `QLE_k → +∞` and `div j_k ≠ 0` directly from
smooth uniform bounds (`0 < |H₀| ≤ H₀_max`, `‖α_{v_0}‖ ≤ A₀`, `Θ_+ > 0`, `Θ_- ≤ -c_- < 0`,
`‖∇Θ_-‖ ≤ M_-`, `|connNull(∇τ)| ≤ C_conn`, `‖∇τ‖ ≤ G`, `|Δτ| ≤ D`), `|H_k| → 0` uniformly, and
non-`ℝ³`-embeddability of the limiting horizon. -/
theorem spacelikeQLE_nullFrame_tendsto_atTop_and_no_OEE_of_not_isometricEmbedding_R3
    [ConnectedSpace M]
    (normH₀ : ℕ → M → ℝ) (αv₀ : ℕ → (x : M) → TangentSpace I x)
    (θPlus θMinus τ : ℕ → M → ℝ)
    (connNull : ℕ → (x : M) → TangentSpace I x → ℝ)
    (αH : ℕ → (x : M) → TangentSpace I x)
    (X_lim : M → Fin 4 → ℝ) (T₀ : Fin 4 → ℝ)
    (hno_emb : ¬ ∃ X₀ : M → EuclideanSpace ℝ (Fin 3),
      PaperLib.Geometry.Riemannian.IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ X₀)
    (hX_lim : IsMinkowskiIsometricEmbedding I ∞ X_lim)
    (hT₀ : IsFutureTimelikeMinkowski T₀)
    (hnormH₀ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (normH₀ k))
    (hnormH₀_pos : ∀ k x, 0 < normH₀ k x)
    {H₀_max : ℝ} (hnormH₀_le : ∀ k x, normH₀ k x ≤ H₀_max)
    (hαv₀ : ∀ k, ContMDiff I I.tangent ∞ (T% (αv₀ k)))
    {A₀ : ℝ} (hαv₀_bound : ∀ k x, ‖αv₀ k x‖ ≤ A₀)
    (hθPlus : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (θPlus k))
    (hθMinus : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (θMinus k))
    (hPlus_pos : ∀ k x, 0 < θPlus k x)
    {c_minus M_minus : ℝ} (hc_minus : 0 < c_minus)
    (hMinus_le : ∀ k x, θMinus k x ≤ -c_minus)
    (hθMinus_grad : ∀ k x, ‖TauCeti.Manifold.mgradient I (θMinus k) x‖ ≤ M_minus)
    (hconn_cont : ∀ k, Continuous (fun x ↦ connNull k x (TauCeti.Manifold.mgradient I (τ k) x)))
    {C_conn : ℝ}
    (hconn_bound : ∀ k x, |connNull k x (TauCeti.Manifold.mgradient I (τ k) x)| ≤ C_conn)
    (hαH : ∀ k, ContMDiff I I.tangent ∞ (T% (αH k)))
    (hαH_eq : ∀ k x (Y : TangentSpace I x),
      inner ℝ (αH k x) Y =
        mvfderiv I (fun y ↦ Real.log (Real.sqrt (-(θPlus k y * θMinus k y)))) x Y -
          mvfderiv I (fun y ↦ Real.log |θMinus k y|) x Y -
          (1 / 2 : ℝ) * connNull k x Y)
    (hτ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (τ k))
    {G D : ℝ}
    (hgrad_bound : ∀ k x, ‖TauCeti.Manifold.mgradient I (τ k) x‖ ≤ G)
    (hlap_bound : ∀ k x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ≤ D)
    (hlap_conv : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x : M,
      |TauCeti.Manifold.laplaceBeltrami I (τ k) x -
        TauCeti.Manifold.laplaceBeltrami I (minkowskiTimeFunction X_lim T₀) x| ≤ ε)
    (habsH_tendsto : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x : M,
      Real.sqrt (-(θPlus k x * θMinus k x)) ≤ ε) :
    let absH : ℕ → M → ℝ := fun k x ↦ Real.sqrt (-(θPlus k x * θMinus k x))
    let αv : ℕ → (x : M) → TangentSpace I x := fun k x ↦
      αH k x + TauCeti.Manifold.mgradient I (spacelikeSurfaceAngle I (absH k) (τ k)) x
    Tendsto (fun k ↦ spacelikeQLE I (normH₀ k) (absH k) (τ k) (αv₀ k) (αv k))
        atTop atTop ∧
      ∃ N : ℕ, ∀ k ≥ N,
        ¬ ∀ x : M, TauCeti.Manifold.divergence I
          (spacelikeCurrent I (normH₀ k) (absH k) (τ k) (αv₀ k) (αv k)) x = 0 := by
  intro absH αv
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by decide)
  let μ := TauCeti.riemannianVolume I M
  have hfin : IsFiniteMeasure μ := by infer_instance
  let V := μ.real Set.univ
  have hMinus_neg : ∀ k x, θMinus k x < 0 := fun k x ↦
    (hMinus_le k x).trans_lt (neg_lt_zero.mpr hc_minus)
  have hprod_pos : ∀ k x, 0 < -(θPlus k x * θMinus k x) := fun k x ↦ by
    nlinarith [hPlus_pos k x, hMinus_neg k x]
  have habsH_pos : ∀ k x, 0 < absH k x := fun k x ↦ Real.sqrt_pos.mpr (hprod_pos k x)
  have habsH : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (absH k) := fun k ↦
    contMDiff_sqrt_pos (((hθPlus k).mul (hθMinus k)).neg) (hprod_pos k)
  obtain ⟨c₀, hc₀, hlap_lb⟩ :=
    eventually_integral_abs_laplaceBeltrami_ge_of_not_isometricEmbedding_R3
      τ X_lim T₀ hno_emb hX_lim hT₀ hτ hlap_conv
  have hne : Nonempty M := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    rw [Filter.eventually_atTop] at hlap_lb
    obtain ⟨N, hN⟩ := hlap_lb
    have h0 := hN N le_rfl
    rw [MeasureTheory.integral_of_isEmpty] at h0
    linarith
  obtain ⟨x₀⟩ := hne
  have hH₀_nn : 0 ≤ H₀_max := (hnormH₀_pos 0 x₀).le.trans (hnormH₀_le 0 x₀)
  have hA₀_nn : 0 ≤ A₀ := (norm_nonneg (αv₀ 0 x₀)).trans (hαv₀_bound 0 x₀)
  have hG_nn : 0 ≤ G :=
    (norm_nonneg (TauCeti.Manifold.mgradient I (τ 0) x₀)).trans (hgrad_bound 0 x₀)
  have hD_nn : 0 ≤ D := (abs_nonneg _).trans (hlap_bound 0 x₀)
  have hM_nn : 0 ≤ M_minus :=
    (norm_nonneg (TauCeti.Manifold.mgradient I (θMinus 0) x₀)).trans (hθMinus_grad 0 x₀)
  have hC_nn : 0 ≤ C_conn := (abs_nonneg _).trans (hconn_bound 0 x₀)
  let S := Real.sqrt (1 + G ^ 2)
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  let B_sp := A₀ * G + (S + D) + (M_minus * G) / c_minus + (1 / 2 : ℝ) * C_conn
  have hblowup : Tendsto (fun k ↦ spacelikeQLE I (normH₀ k) (absH k) (τ k) (αv₀ k) (αv k))
      atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    rw [Filter.eventually_atTop]
    let L := max 1 ((8 * Real.pi * R + B_sp * V + (S / (2 * Real.exp 1)) * V) / c₀)
    have hL1 : 1 ≤ L := le_max_left _ _
    let ε := min (1 / 2 : ℝ) (Real.exp (-L))
    have hε_pos : 0 < ε := lt_min (by norm_num) (Real.exp_pos _)
    have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hlog_ge : L ≤ Real.log (1 / ε) := by
      have h1 : 1 / Real.exp (-L) ≤ 1 / ε :=
        one_div_le_one_div_of_le hε_pos (min_le_right _ _)
      have hexp_eq : 1 / Real.exp (-L) = Real.exp L := by rw [Real.exp_neg]; field_simp
      rw [hexp_eq] at h1
      calc L = Real.log (Real.exp L) := (Real.log_exp L).symm
        _ ≤ Real.log (1 / ε) := Real.log_le_log (Real.exp_pos L) h1
    obtain ⟨N₁, hN₁⟩ := habsH_tendsto ε hε_pos
    rw [eventually_atTop] at hlap_lb
    obtain ⟨N₂, hN₂⟩ := hlap_lb
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have hk1 : N₁ ≤ k := le_of_max_le_left hk
    have hk2 : N₂ ≤ k := le_of_max_le_right hk
    let θ₀ := spacelikeSurfaceAngle I (normH₀ k) (τ k)
    let θ := spacelikeSurfaceAngle I (absH k) (τ k)
    let yTildeSp : M → ℝ := fun x ↦ Real.log (absH k x) + θ x
    have hθ₀_sm : ContMDiff I 𝓘(ℝ) ∞ θ₀ :=
      contMDiff_referenceGaugeAngle (hnormH₀ k) (hnormH₀_pos k) (hτ k)
    have hθ_sm : ContMDiff I 𝓘(ℝ) ∞ θ :=
      contMDiff_referenceGaugeAngle (habsH k) (habsH_pos k) (hτ k)
    have hlogH_sm : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.log (absH k x)) := fun x ↦
      ((Real.contDiffAt_log.mpr (habsH_pos k x).ne').contMDiffAt).comp x (habsH k x)
    have hyTildeSp_sm : ContMDiff I 𝓘(ℝ) ∞ yTildeSp := hlogH_sm.add hθ_sm
    have hgrad_τ := contMDiff_mgradient_inf (hτ k)
    have hgrad_θM := contMDiff_mgradient_inf (hθMinus k)
    have hgrad_y := contMDiff_mgradient_inf hyTildeSp_sm
    have hΔτ := contMDiff_laplaceBeltrami_inf (hτ k)
    have hgn_cont : Continuous (fun x ↦ ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) :=
      (Continuous.norm_bundle (B := M) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
        hgrad_τ.continuous).pow 2
    let rem : M → ℝ := fun x ↦
      Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) *
          normH₀ k x * Real.cosh (θ₀ x) -
        inner ℝ (αv₀ k x) (TauCeti.Manifold.mgradient I (τ k) x) -
        Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2) *
          absH k x * Real.cosh (θ x) -
        mvfderiv I (fun y ↦ Real.log |θMinus k y|) x (TauCeti.Manifold.mgradient I (τ k) x) -
        (1 / 2 : ℝ) * connNull k x (TauCeti.Manifold.mgradient I (τ k) x)
    have hlogM_eq : (fun x ↦ mvfderiv I (fun y ↦ Real.log |θMinus k y|) x
          (TauCeti.Manifold.mgradient I (τ k) x)) =
        fun x ↦ inner ℝ (TauCeti.Manifold.mgradient I (θMinus k) x)
          (TauCeti.Manifold.mgradient I (τ k) x) / θMinus k x := by
      funext x
      exact mvfderiv_log_abs_neg_eq_hn (hθMinus k) (hMinus_neg k) x _
    have hlogM_cont : Continuous (fun x ↦ mvfderiv I (fun y ↦ Real.log |θMinus k y|) x
        (TauCeti.Manifold.mgradient I (τ k) x)) := by
      rw [hlogM_eq]
      exact (continuous_inner_tangent_hn hgrad_θM.continuous hgrad_τ.continuous).div
        (hθMinus k).continuous fun x ↦ (hMinus_neg k x).ne
    have hrem_cont : Continuous rem :=
      (((((continuous_const.add hgn_cont).sqrt.mul (hnormH₀ k).continuous).mul
        (Real.continuous_cosh.comp hθ₀_sm.continuous)).sub
        (continuous_inner_tangent_hn (hαv₀ k).continuous hgrad_τ.continuous)).sub
        (((continuous_const.add hgn_cont).sqrt.mul (habsH k).continuous).mul
          (Real.continuous_cosh.comp hθ_sm.continuous)) |>.sub hlogM_cont).sub
        (continuous_const.mul (hconn_cont k))
    have hpair_cont : Continuous (fun x ↦
        inner ℝ (TauCeti.Manifold.mgradient I yTildeSp x) (TauCeti.Manifold.mgradient I (τ k) x)) :=
      continuous_inner_tangent_hn hgrad_y.continuous hgrad_τ.continuous
    have hpt : (fun x ↦ spacelikeMassDensity I (normH₀ k) (absH k) (τ k) x +
          inner ℝ (spacelikeCurrent I (normH₀ k) (absH k) (τ k) (αv₀ k) (αv k) x)
            (TauCeti.Manifold.mgradient I (τ k) x)) =
        fun x ↦ rem x +
          inner ℝ (TauCeti.Manifold.mgradient I yTildeSp x)
            (TauCeti.Manifold.mgradient I (τ k) x) := by
      funext x
      have hθ₀_sinh : Real.sinh (θ₀ x) = -TauCeti.Manifold.laplaceBeltrami I (τ k) x /
          (normH₀ k x * Real.sqrt (1 + inner ℝ (TauCeti.Manifold.mgradient I (τ k) x)
            (TauCeti.Manifold.mgradient I (τ k) x))) := by
        dsimp only [θ₀]
        rw [spacelikeSurfaceAngle_def, Real.sinh_arsinh, real_inner_self_eq_norm_sq]
      have hθ_sinh : Real.sinh (θ x) = -TauCeti.Manifold.laplaceBeltrami I (τ k) x /
          (absH k x * Real.sqrt (1 + inner ℝ (TauCeti.Manifold.mgradient I (τ k) x)
            (TauCeti.Manifold.mgradient I (τ k) x))) := by
        dsimp only [θ]
        rw [spacelikeSurfaceAngle_def, Real.sinh_arsinh, real_inner_self_eq_norm_sq]
      have hgrad_split : inner ℝ (TauCeti.Manifold.mgradient I yTildeSp x)
            (TauCeti.Manifold.mgradient I (τ k) x) =
          mvfderiv I (fun y ↦ Real.log (absH k y)) x (TauCeti.Manifold.mgradient I (τ k) x) +
            inner ℝ (TauCeti.Manifold.mgradient I θ x) (TauCeti.Manifold.mgradient I (τ k) x) := by
        have hd1 := (hlogH_sm.of_le (by norm_num)).mdifferentiable one_ne_zero
        have hd2 := (hθ_sm.of_le (by norm_num)).mdifferentiable one_ne_zero
        have hy_fun : yTildeSp = (fun y ↦ Real.log (absH k y)) + θ := rfl
        rw [hy_fun, TauCeti.Manifold.mgradient_add (I := I) hd1 hd2, Pi.add_apply,
          inner_add_left, TauCeti.Manifold.inner_mgradient]
      rw [spacelikeMassDensity_add_inner_current_eq I (hnormH₀_pos k x) (habsH_pos k x)
        hθ₀_sinh hθ_sinh]
      dsimp only [rem, αv]
      rw [inner_add_left, hαH_eq k x (TauCeti.Manifold.mgradient I (τ k) x), hgrad_split,
        real_inner_self_eq_norm_sq]
      dsimp only [absH, θ₀, θ]
      ring
    have hrem_pw : ∀ x : M, -B_sp ≤ rem x := fun x ↦ by
      set g := TauCeti.Manifold.mgradient I (τ k) x
      set u := TauCeti.Manifold.laplaceBeltrami I (τ k) x
      set s_sp := Real.sqrt (1 + ‖g‖ ^ 2)
      have hs_sp_pos : 0 < s_sp := Real.sqrt_pos.mpr (by positivity)
      have hs_sp_le : s_sp ≤ S := by
        apply Real.sqrt_le_sqrt
        have := hgrad_bound k x
        have := norm_nonneg g
        nlinarith
      have hterm1 : 0 ≤ s_sp * normH₀ k x * Real.cosh (θ₀ x) :=
        mul_nonneg (mul_nonneg hs_sp_pos.le (hnormH₀_pos k x).le) (Real.cosh_pos _).le
      have hterm2 : -(A₀ * G) ≤ -inner ℝ (αv₀ k x) g := by
        have hcs := abs_real_inner_le_norm (αv₀ k x) g
        have h1 : |inner ℝ (αv₀ k x) g| ≤ A₀ * G :=
          hcs.trans (mul_le_mul (hαv₀_bound k x) (hgrad_bound k x) (norm_nonneg g) hA₀_nn)
        linarith [(abs_le.mp h1).2]
      have hterm3 : -(S + D) ≤ -(s_sp * absH k x * Real.cosh (θ x)) := by
        have hcosh := sqrt_mul_cosh_arsinh_eq_hn (habsH_pos k x) hs_sp_pos (u := -u)
        have hsq2 : Real.sqrt ((absH k x * s_sp) ^ 2 + |u| ^ 2) ≤ absH k x * s_sp + |u| :=
          sqrt_add_sq_two_le_hn (mul_nonneg (habsH_pos k x).le hs_sp_pos.le) (abs_nonneg u)
        have hA1 : absH k x ≤ 1 := (hN₁ k hk1 x).trans hε_le1
        have hmul_le : absH k x * s_sp ≤ S := by
          simpa using mul_le_mul hA1 hs_sp_le hs_sp_pos.le zero_le_one
        have hrad : absH k x ^ 2 * s_sp ^ 2 + (-u) ^ 2 = (absH k x * s_sp) ^ 2 + |u| ^ 2 := by
          rw [sq_abs]; ring
        have hθ_eq : θ x = Real.arsinh (-u / (absH k x * s_sp)) := rfl
        rw [hθ_eq, hcosh, hrad]
        linarith [hlap_bound k x]
      have hterm4 : -((M_minus * G) / c_minus) ≤
          -mvfderiv I (fun y ↦ Real.log |θMinus k y|) x g := by
        rw [congrFun hlogM_eq x]
        have hcs := abs_real_inner_le_norm (TauCeti.Manifold.mgradient I (θMinus k) x) g
        have hnum : |inner ℝ (TauCeti.Manifold.mgradient I (θMinus k) x) g| ≤ M_minus * G :=
          hcs.trans (mul_le_mul (hθMinus_grad k x) (hgrad_bound k x) (norm_nonneg g) hM_nn)
        have hden : c_minus ≤ |θMinus k x| := by
          rw [abs_of_neg (hMinus_neg k x)]
          linarith [hMinus_le k x]
        have habs : |inner ℝ (TauCeti.Manifold.mgradient I (θMinus k) x) g / θMinus k x| ≤
            (M_minus * G) / c_minus := by
          rw [abs_div]
          exact div_le_div₀ (by positivity) hnum hc_minus hden
        linarith [(abs_le.mp habs).2]
      have hterm5 : -((1 / 2 : ℝ) * C_conn) ≤ -((1 / 2 : ℝ) * connNull k x g) := by
        linarith [(abs_le.mp (hconn_bound k x)).2]
      change -B_sp ≤ s_sp * normH₀ k x * Real.cosh (θ₀ x) - inner ℝ (αv₀ k x) g -
        s_sp * absH k x * Real.cosh (θ x) -
        mvfderiv I (fun y ↦ Real.log |θMinus k y|) x g - (1 / 2 : ℝ) * connNull k x g
      dsimp only [B_sp]
      linarith
    have hrem_int_ge : -(B_sp * V) ≤ ∫ x, rem x ∂μ := by
      have hi_r : Integrable rem μ :=
        hrem_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint := integral_mono (integrable_const _) hi_r hrem_pw
      rwa [integral_const, smul_eq_mul, mul_comm V (-B_sp), neg_mul] at hint
    have hibp := integral_inner_mgradient_eq_neg_mul_laplace hyTildeSp_sm (hτ k)
    have hpw_lb : ∀ x : M,
        2 * max (TauCeti.Manifold.laplaceBeltrami I (τ k) x) 0 * Real.log (1 / ε) -
            S / (2 * Real.exp 1) ≤
          -(yTildeSp x * TauCeti.Manifold.laplaceBeltrami I (τ k) x) := by
      intro x
      set s := Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I (τ k) x‖ ^ 2)
      have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr
        (by linarith [sq_nonneg ‖TauCeti.Manifold.mgradient I (τ k) x‖])
      have hs_pos : 0 < s := by linarith
      have hsS : s ≤ S := by
        dsimp only [s, S]
        apply Real.sqrt_le_sqrt
        have := hgrad_bound k x
        have := norm_nonneg (TauCeti.Manifold.mgradient I (τ k) x)
        nlinarith
      have hsp := spacelike_logPlus_pairing_lower_bound (habsH_pos k x) (hN₁ k hk1 x) hs1 hsS
        (TauCeti.Manifold.laplaceBeltrami I (τ k) x)
      have hy_eq : yTildeSp x = Real.log (-TauCeti.Manifold.laplaceBeltrami I (τ k) x / s +
          Real.sqrt (absH k x ^ 2 + (TauCeti.Manifold.laplaceBeltrami I (τ k) x / s) ^ 2)) := by
        have h1 := log_add_arsinh_eq_hn (habsH_pos k x) hs_pos
          (u := -TauCeti.Manifold.laplaceBeltrami I (τ k) x)
        have hsq_eq : (-TauCeti.Manifold.laplaceBeltrami I (τ k) x / s) ^ 2 =
            (TauCeti.Manifold.laplaceBeltrami I (τ k) x / s) ^ 2 := by ring
        rw [hsq_eq] at h1
        exact h1
      rw [hy_eq]
      linarith
    have hi_lb : Integrable (fun x ↦
        2 * max (TauCeti.Manifold.laplaceBeltrami I (τ k) x) 0 * Real.log (1 / ε) -
          S / (2 * Real.exp 1)) μ :=
      ((((hΔτ.continuous.max continuous_const).const_mul 2).mul continuous_const).sub
        continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_ub : Integrable (fun x ↦
        -(yTildeSp x * TauCeti.Manifold.laplaceBeltrami I (τ k) x)) μ :=
      (hyTildeSp_sm.continuous.mul hΔτ.continuous).neg.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_mono := integral_mono hi_lb hi_ub hpw_lb
    have hi_pos_max : Integrable (fun x ↦
        2 * max (TauCeti.Manifold.laplaceBeltrami I (τ k) x) 0 * Real.log (1 / ε)) μ :=
      (((hΔτ.continuous.max continuous_const).const_mul 2).mul
        continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmul_assoc : (fun x ↦ 2 * max (TauCeti.Manifold.laplaceBeltrami I (τ k) x) 0 *
          Real.log (1 / ε)) =
        fun x ↦ (2 * Real.log (1 / ε)) * max (TauCeti.Manifold.laplaceBeltrami I (τ k) x) 0 := by
      funext x; ring
    rw [integral_sub hi_pos_max (integrable_const _), hmul_assoc, integral_const_mul,
      integral_const, smul_eq_mul, integral_neg,
      (integral_max_laplaceBeltrami_eq_half_integral_abs ((hτ k).of_le (by norm_num))).1]
      at hint_mono
    have h2half : 2 * Real.log (1 / ε) *
        ((1 / 2 : ℝ) * ∫ x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ∂μ) =
        Real.log (1 / ε) * ∫ x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ∂μ := by ring
    rw [h2half, mul_comm V] at hint_mono
    have hlog_nn : 0 ≤ Real.log (1 / ε) := (by linarith : (0 : ℝ) ≤ L).trans hlog_ge
    have hprod_lb : c₀ * L ≤
        Real.log (1 / ε) * ∫ x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ∂μ := by
      calc c₀ * L ≤ (∫ x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ∂μ) * Real.log (1 / ε) :=
            mul_le_mul (hN₂ k hk2) hlog_ge (by linarith) (by linarith [hc₀, hN₂ k hk2])
        _ = Real.log (1 / ε) * ∫ x, |TauCeti.Manifold.laplaceBeltrami I (τ k) x| ∂μ := by ring
    have hL_ge : (8 * Real.pi * R + B_sp * V + (S / (2 * Real.exp 1)) * V) / c₀ ≤ L :=
      le_max_right _ _
    have hL_mul : 8 * Real.pi * R + B_sp * V + (S / (2 * Real.exp 1)) * V ≤ c₀ * L := by
      rwa [div_le_iff₀ hc₀, mul_comm L c₀] at hL_ge
    rw [spacelikeQLE_def, hpt,
      integral_add (hrem_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hpair_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      hibp]
    have hpi : 0 < 8 * Real.pi := by positivity
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hpi, mul_comm R (8 * Real.pi)]
    dsimp only [μ] at hint_mono hrem_int_ge hprod_lb
    linarith
  have hαv_sm : ∀ k, ContMDiff I I.tangent ∞ (T% (αv k)) := fun k ↦ by
    have hθ_sm : ContMDiff I 𝓘(ℝ) ∞ (spacelikeSurfaceAngle I (absH k) (τ k)) :=
      contMDiff_referenceGaugeAngle (habsH k) (habsH_pos k) (hτ k)
    exact (hαH k).add_section (contMDiff_mgradient_inf hθ_sm)
  have hj_sm : ∀ k, ContMDiff I I.tangent 1
      (T% (spacelikeCurrent I (normH₀ k) (absH k) (τ k) (αv₀ k) (αv k))) := fun k ↦
    contMDiff_spacelikeCurrent (hnormH₀ k) (hnormH₀_pos k) (habsH k) (habsH_pos k) (hτ k)
      (hαv₀ k) (hαv_sm k)
  refine ⟨hblowup, no_spacelikeOEE_solution_near_horizon normH₀ absH τ αv₀ αv
    (fun k ↦ (hnormH₀ k).continuous) (fun k ↦ (habsH k).continuous) hτ hj_sm
    hH₀_nn (fun k x ↦ (hnormH₀_pos k x).le) hnormH₀_le hblowup⟩

end ClosedManifoldNullHorizonLimits

end NullHorizonBlowup

end Papers.arxiv_2407_00593
end
