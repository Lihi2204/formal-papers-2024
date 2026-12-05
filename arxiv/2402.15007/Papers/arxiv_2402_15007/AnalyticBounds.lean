module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Schmidt, "Explicit bounds for a
   Gaussian decomposition Lemma of Sellke", arXiv:2402.15007, https://arxiv.org/abs/2402.15007.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2402_15007.Defs
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Analytic Bounds for Explicit Sellke Gaussian Decomposition (`arXiv:2402.15007`)

Analytic and geometric estimates used in the proof of Lemma 1 of Tobias Schmidt's note
*"Explicit bounds for a Gaussian decomposition Lemma of Sellke"* (`arXiv:2402.15007`), proved
under standard Lean axioms:

1. Abramowitz–Stegun lower bound for the complementary error function `erfc(z) / 2` and its
   specialization at `z = √(log(δ⁻¹) / 2)`.
2. Containment of the Euclidean closed ball of radius `√(log(δ⁻¹))` inside any closed symmetric
   convex body `K ⊆ ℝ^d` whose complement has standard Gaussian mass at most `δ`.
3. Distance lower bound `d(x, K) ≥ (C̃ - 1) R` for points outside `C̃ K` when `B(0, R) ⊆ K`.
4. Explicit quintic Hermite `C^2` cutoff `σ : ℝ → ℝ` satisfying `IsSmoothCutoff R C σ`.

## Main declarations

- `Papers.arxiv_2402_15007.half_erfc_gt_lower_bound`: strict lower bound
  `(1 / √π) * exp(-z^2) / (z + √(z^2 + 2)) < erfc(z) / 2` for all `z : ℝ`.
- `Papers.arxiv_2402_15007.half_erfc_sqrt_half_log_inv_gt`: tail lower bound
  `δ < erfc(√(log(δ⁻¹)) / √2) / 2` under `π (2 log(δ⁻¹) + 8) ≤ δ⁻¹`.
- `Papers.arxiv_2402_15007.closedBall_subset_of_stdGaussian_compl_le`: ball containment
  `Metric.closedBall 0 (√(log(δ⁻¹))) ⊆ K` for closed symmetric convex `K`.
- `Papers.arxiv_2402_15007.le_infDist_of_notMem_smul`: distance lower bound
  `(C̃ - 1) * R ≤ Metric.infDist x K` when `x ∉ C̃ • K`.
- `Papers.arxiv_2402_15007.exists_smooth_cutoff`: existence of a `C^2` cutoff function
  satisfying `IsSmoothCutoff (√(log(δ⁻¹))) (8 * n^2 / (n^2 - 1)) σ`.

## Source correspondence

- Complementary error function bound: `main.tex` (L94–L109).
- Ball containment `B(√(log(δ⁻¹))) ⊆ K`: `main.tex` (L86–L110).
- Distance estimate `d(x, K) ≥ (C̃ - 1) R`: `main.tex` (L146).
- `C^2` cutoff `σ` existence: `main.tex` (L125–L133).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_15007

open MeasureTheory Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace

/-! ### Complementary error function lower bounds -/

private noncomputable def erfcLowerApprox (t : ℝ) : ℝ :=
  (1 / Real.sqrt Real.pi) * (Real.exp (-t ^ 2) / (t + Real.sqrt (t ^ 2 + 2)))

private noncomputable def erfcGap (t : ℝ) : ℝ :=
  TauCeti.Real.erfc t / 2 - erfcLowerApprox t

private lemma self_add_sqrt_sq_add_two_pos (t : ℝ) : 0 < t + Real.sqrt (t ^ 2 + 2) := by
  have h1 : |t| < Real.sqrt (t ^ 2 + 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
  have h2 : -t ≤ |t| := neg_le_abs t
  linarith

private lemma hasDerivAt_erfcGap (t : ℝ) :
    HasDerivAt erfcGap
      (-Real.exp (-t ^ 2) / Real.sqrt Real.pi *
        ((Real.sqrt (t ^ 2 + 2) - t) /
          (Real.sqrt (t ^ 2 + 2) * (t + Real.sqrt (t ^ 2 + 2)) ^ 2))) t := by
  set s := Real.sqrt (t ^ 2 + 2)
  set d := t + s
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = t ^ 2 + 2 := Real.sq_sqrt (by positivity)
  have hd_pos : 0 < d := self_add_sqrt_sq_add_two_pos t
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := hpi_pos.ne'
  have h1 : HasDerivAt (fun x ↦ TauCeti.Real.erfc x / 2)
      (-(2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) / 2) t :=
    (TauCeti.Real.hasDerivAt_erfc t).div_const 2
  have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have h_inner : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 2) (2 * t) t :=
    hp2.add_const (2 : ℝ)
  have h_sqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + 2)) (2 * t / (2 * s)) t :=
    h_inner.sqrt (by positivity)
  have h_den : HasDerivAt (fun x : ℝ ↦ x + Real.sqrt (x ^ 2 + 2)) (1 + 2 * t / (2 * s)) t :=
    (hasDerivAt_id' t).add h_sqrt
  have h_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2)) (Real.exp (-t ^ 2) * (-2 * t)) t := by
    have hneg : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-2 * t) t := by
      convert hp2.neg using 1
      ring
    exact (Real.hasDerivAt_exp _).comp t hneg
  have h_quot : HasDerivAt (fun x ↦ Real.exp (-x ^ 2) / (x + Real.sqrt (x ^ 2 + 2)))
      ((Real.exp (-t ^ 2) * (-2 * t) * d - Real.exp (-t ^ 2) * (1 + 2 * t / (2 * s))) / d ^ 2)
      t :=
    h_exp.div h_den hd_ne
  have h_approx : HasDerivAt erfcLowerApprox
      ((1 / Real.sqrt Real.pi) *
        ((Real.exp (-t ^ 2) * (-2 * t) * d - Real.exp (-t ^ 2) * (1 + 2 * t / (2 * s))) /
          d ^ 2)) t :=
    h_quot.const_mul (1 / Real.sqrt Real.pi)
  convert h1.sub h_approx using 1
  · rfl
  · field_simp [hpi_ne, hs_ne, hd_ne]
    have hd : d = t + s := rfl
    have hs_sq' : s ^ 2 = t ^ 2 + 2 := hs_sq
    clear_value s d
    rw [hd]
    ring_nf
    rw [show s ^ 3 = s * s ^ 2 by ring, hs_sq']
    ring

private lemma strictAnti_erfcGap : StrictAnti erfcGap := by
  refine strictAnti_of_hasDerivAt_neg hasDerivAt_erfcGap fun t ↦ ?_
  have hs_pos : 0 < Real.sqrt (t ^ 2 + 2) := Real.sqrt_pos.mpr (by positivity)
  have hd_pos : 0 < t + Real.sqrt (t ^ 2 + 2) := self_add_sqrt_sq_add_two_pos t
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hexp_pos : 0 < Real.exp (-t ^ 2) := Real.exp_pos _
  have hdiff_pos : 0 < Real.sqrt (t ^ 2 + 2) - t := by
    have h1 : t ≤ |t| := le_abs_self t
    have h2 : |t| < Real.sqrt (t ^ 2 + 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
    linarith
  have hneg_pos : 0 < Real.exp (-t ^ 2) / Real.sqrt Real.pi *
      ((Real.sqrt (t ^ 2 + 2) - t) /
        (Real.sqrt (t ^ 2 + 2) * (t + Real.sqrt (t ^ 2 + 2)) ^ 2)) := by
    positivity
  rw [neg_div, neg_mul, neg_lt_zero]
  exact hneg_pos

private lemma tendsto_erfcGap_atTop : Tendsto erfcGap atTop (𝓝 0) := by
  have h1 : Tendsto (fun t ↦ TauCeti.Real.erfc t / 2) atTop (𝓝 0) := by
    simpa using TauCeti.Real.tendsto_erfc_atTop.div_const 2
  have h1_div : Tendsto (fun t : ℝ ↦ 1 / t) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have h2_quot : Tendsto (fun t ↦ Real.exp (-t ^ 2) / (t + Real.sqrt (t ^ 2 + 2))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1_div ?_ ?_
    · filter_upwards with t
      have hd_pos : 0 < t + Real.sqrt (t ^ 2 + 2) := self_add_sqrt_sq_add_two_pos t
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := by linarith
      have hd_ge : t ≤ t + Real.sqrt (t ^ 2 + 2) := by
        linarith [Real.sqrt_nonneg (t ^ 2 + 2)]
      have hexp_le : Real.exp (-t ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith
      calc
        Real.exp (-t ^ 2) / (t + Real.sqrt (t ^ 2 + 2))
            ≤ 1 / (t + Real.sqrt (t ^ 2 + 2)) := by gcongr
        _ ≤ 1 / t := one_div_le_one_div_of_le ht_pos hd_ge
  have h2 : Tendsto erfcLowerApprox atTop (𝓝 0) := by
    have hmul := h2_quot.const_mul (1 / Real.sqrt Real.pi)
    rw [mul_zero] at hmul
    exact hmul
  have hsub := h1.sub h2
  rw [sub_self] at hsub
  exact hsub

/-- The classical lower bound `(1 / √π) * exp (-z^2) / (z + √(z^2 + 2)) < erfc(z) / 2` for the
complementary error function on `ℝ`. -/
lemma half_erfc_gt_lower_bound (z : ℝ) :
    (1 / Real.sqrt Real.pi) * (Real.exp (-z ^ 2) / (z + Real.sqrt (z ^ 2 + 2))) <
      TauCeti.Real.erfc z / 2 := by
  rw [← sub_pos]
  have hlt : erfcGap (z + 1) < erfcGap z := strictAnti_erfcGap (lt_add_one z)
  have hle : 0 ≤ erfcGap (z + 1) :=
    le_of_tendsto tendsto_erfcGap_atTop
      (eventually_atTop.mpr ⟨z + 1, fun _ ht ↦ strictAnti_erfcGap.antitone ht⟩)
  dsimp only [erfcGap, erfcLowerApprox] at hlt hle
  linarith

/-- Lower bound `δ < erfc(√(log(δ⁻¹)) / √2) / 2` for `0 < δ < 1` satisfying
`π (2 log(δ⁻¹) + 8) ≤ δ⁻¹`. -/
lemma half_erfc_sqrt_half_log_inv_gt {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsmall : Real.pi * (2 * Real.log δ⁻¹ + 8) ≤ δ⁻¹) :
    δ < TauCeti.Real.erfc (Real.sqrt (Real.log δ⁻¹) / Real.sqrt 2) / 2 := by
  set L := Real.log δ⁻¹
  set z := Real.sqrt L / Real.sqrt 2
  have hinv1 : 1 < δ⁻¹ := (one_lt_inv₀ hδ0).mpr hδ1
  have hL_pos : 0 < L := Real.log_pos hinv1
  have hz_nonneg : 0 ≤ z := by positivity
  have hz_sq : z ^ 2 = L / 2 := by
    simp only [z, div_pow, Real.sq_sqrt hL_pos.le, Real.sq_sqrt zero_le_two]
  have hexp_eq : Real.exp (-z ^ 2) = Real.sqrt δ := by
    have hsq : Real.exp (-z ^ 2) ^ 2 = δ := by
      rw [← Real.exp_nat_mul]
      have harg : (2 : ℝ) * -z ^ 2 = -L := by linarith
      rw [Nat.cast_ofNat, harg, Real.exp_neg, Real.exp_log (inv_pos.mpr hδ0), inv_inv]
    rw [← Real.sqrt_sq (Real.exp_pos _).le, hsq]
  have hz_le_sqrt : z ≤ Real.sqrt (z ^ 2 + 2) :=
    calc
      z = Real.sqrt (z ^ 2) := (Real.sqrt_sq hz_nonneg).symm
      _ ≤ Real.sqrt (z ^ 2 + 2) := Real.sqrt_le_sqrt (by linarith)
  have hden_le : z + Real.sqrt (z ^ 2 + 2) ≤ Real.sqrt (2 * L + 8) := by
    have h4 : (2 : ℝ) * Real.sqrt (z ^ 2 + 2) = Real.sqrt (2 * L + 8) := by
      have h2 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      calc
        2 * Real.sqrt (z ^ 2 + 2) = Real.sqrt 4 * Real.sqrt (z ^ 2 + 2) := by rw [← h2]
        _ = Real.sqrt (4 * (z ^ 2 + 2)) := (Real.sqrt_mul (by norm_num) _).symm
        _ = Real.sqrt (2 * L + 8) := by congr 1; linarith
    linarith
  have hprod_le : Real.sqrt Real.pi * (z + Real.sqrt (z ^ 2 + 2)) ≤ (Real.sqrt δ)⁻¹ := by
    calc
      Real.sqrt Real.pi * (z + Real.sqrt (z ^ 2 + 2))
          ≤ Real.sqrt Real.pi * Real.sqrt (2 * L + 8) := by gcongr
      _ = Real.sqrt (Real.pi * (2 * L + 8)) := (Real.sqrt_mul Real.pi_pos.le _).symm
      _ ≤ Real.sqrt δ⁻¹ := Real.sqrt_le_sqrt hsmall
      _ = (Real.sqrt δ)⁻¹ := Real.sqrt_inv δ
  have hden_pos : 0 < z + Real.sqrt (z ^ 2 + 2) := self_add_sqrt_sq_add_two_pos z
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  calc
    δ = Real.sqrt δ / (Real.sqrt δ)⁻¹ := by
      rw [div_inv_eq_mul, Real.mul_self_sqrt hδ0.le]
    _ ≤ Real.sqrt δ / (Real.sqrt Real.pi * (z + Real.sqrt (z ^ 2 + 2))) := by
      gcongr
    _ = (1 / Real.sqrt Real.pi) * (Real.exp (-z ^ 2) / (z + Real.sqrt (z ^ 2 + 2))) := by
      rw [hexp_eq]
      field_simp [hpi_pos.ne', hden_pos.ne']
    _ < TauCeti.Real.erfc z / 2 := half_erfc_gt_lower_bound z

/-! ### Ball containment in symmetric convex sets of large Gaussian measure -/

/-- If `K ⊆ ℝ^d` is symmetric, closed, and convex with `stdGaussian Kᶜ ≤ δ` for `0 < δ < 0.5`
and `π (2 log(δ⁻¹) + 8) ≤ δ⁻¹`, then `K` contains the closed Euclidean ball of radius
`√(log(δ⁻¹))`. -/
lemma closedBall_subset_of_stdGaussian_compl_le {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_symm : ∀ x ∈ K, -x ∈ K) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ < 0.5)
    (hsmall : Real.pi * (2 * Real.log δ⁻¹ + 8) ≤ δ⁻¹)
    (hK_meas : ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) Kᶜ ≤ ENNReal.ofReal δ) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (Real.log δ⁻¹)) ⊆ K := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  have hK_ne : K.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal δ := by
      have hm : μ Kᶜ ≤ ENNReal.ofReal δ := hK_meas
      rw [hemp, Set.compl_empty, measure_univ] at hm
      exact hm
    have h2 : (1 : ℝ) ≤ δ := (ENNReal.ofReal_le_ofReal_iff hδ0.le).mp (by simpa using h1)
    linarith
  have _h0K : (0 : EuclideanSpace ℝ (Fin d)) ∈ K := by
    obtain ⟨y₀, hy₀⟩ := hK_ne
    have hmid := hK_conv hy₀ (hK_symm y₀ hy₀) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [smul_neg] using hmid
  set c := Real.sqrt (Real.log δ⁻¹)
  intro x hx
  by_contra hxK
  obtain ⟨v, hvK, hv_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hK_ne hK_closed.isComplete hK_conv x
  have hxv_ne : x - v ≠ 0 := sub_ne_zero.mpr (ne_of_mem_of_not_mem hvK hxK).symm
  have hxv_pos : 0 < ‖x - v‖ := norm_pos_iff.mpr hxv_ne
  have hproj : ∀ w ∈ K, inner ℝ (x - v) (w - v) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hK_conv hvK).mp hv_min
  set u : EuclideanSpace ℝ (Fin d) := (‖x - v‖)⁻¹ • (x - v)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxv_pos.le), inv_mul_cancel₀ hxv_pos.ne']
  have huv_lt : inner ℝ u v < inner ℝ u x := by
    have hsub : inner ℝ u x - inner ℝ u v = ‖x - v‖ := by
      rw [← inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
        ← mul_assoc, inv_mul_cancel₀ hxv_pos.ne', one_mul]
    linarith
  have hux_le : inner ℝ u x ≤ c := by
    calc
      inner ℝ u x ≤ ‖u‖ * ‖x‖ := real_inner_le_norm u x
      _ = ‖x‖ := by rw [hu_norm, one_mul]
      _ ≤ c := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hhalf_sub : {y : EuclideanSpace ℝ (Fin d) | c < inner ℝ u y} ⊆ Kᶜ := by
    intro y hy hwK
    have hw_le : inner ℝ u y ≤ inner ℝ u v := by
      have h1 : inner ℝ u (y - v) ≤ 0 := by
        rw [real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hxv_pos.le) (hproj y hwK)
      have hsub := inner_sub_right (𝕜 := ℝ) u y v
      linarith
    have hmem : c < inner ℝ u y := hy
    linarith
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ u
  have hL_norm : ‖L‖ = 1 := by
    simpa [L] using hu_norm
  have hmap : μ.map L = ProbabilityTheory.gaussianReal 0 1 := by
    rw [ProbabilityTheory.IsGaussian.map_eq_gaussianReal L,
      ProbabilityTheory.integral_strongDual_stdGaussian L,
      ProbabilityTheory.variance_dual_stdGaussian L, hL_norm]
    simp
  have htail_gt : δ < (μ.map L).real (Set.Ioi c) := by
    rw [hmap, TauCeti.Probability.measureReal_Ioi_gaussianReal 0 one_ne_zero c]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    exact half_erfc_sqrt_half_log_inv_gt hδ0 (by linarith) hsmall
  have hpre : L ⁻¹' Set.Ioi c = {y : EuclideanSpace ℝ (Fin d) | c < inner ℝ u y} := by
    ext y
    simp [L]
  have htail_le : (μ.map L).real (Set.Ioi c) ≤ δ := by
    rw [map_measureReal_apply L.continuous.measurable measurableSet_Ioi, hpre]
    calc
      μ.real {y : EuclideanSpace ℝ (Fin d) | c < inner ℝ u y} ≤ μ.real Kᶜ :=
        measureReal_mono hhalf_sub
      _ = (μ Kᶜ).toReal := rfl
      _ ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono (by simp) hK_meas
      _ = δ := ENNReal.toReal_ofReal hδ0.le
  linarith

/-! ### Distance lower bound outside dilated convex bodies -/

/-- If `K` is convex and contains `Metric.closedBall 0 R` (`R > 0`), then every point outside
`C̃ • K` (`C̃ > 1`) has distance at least `(C̃ - 1) * R` from `K`. -/
lemma le_infDist_of_notMem_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_conv : Convex ℝ K) {R : ℝ} (hR : 0 < R)
    (hball : Metric.closedBall (0 : E) R ⊆ K) {Ctilde : ℝ} (hC : 1 < Ctilde)
    {x : E} (hx : x ∉ Ctilde • K) :
    (Ctilde - 1) * R ≤ Metric.infDist x K := by
  have h0K : (0 : E) ∈ K := hball (Metric.mem_closedBall_self hR.le)
  have hK_ne : K.Nonempty := ⟨0, h0K⟩
  have : Nonempty K := hK_ne.to_subtype
  rw [Metric.infDist_eq_iInf]
  refine le_ciInf fun ⟨y, hyK⟩ ↦ ?_
  by_contra! hlt
  rw [dist_eq_norm] at hlt
  have hC_pos : 0 < Ctilde := by linarith
  have hCm1_pos : 0 < Ctilde - 1 := by linarith
  set z : E := (Ctilde - 1)⁻¹ • (x - y)
  have hz_ball : z ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hCm1_pos.le)]
    calc
      (Ctilde - 1)⁻¹ * ‖x - y‖ ≤ (Ctilde - 1)⁻¹ * ((Ctilde - 1) * R) := by gcongr
      _ = R := inv_mul_cancel_left₀ hCm1_pos.ne' R
  have hzK : z ∈ K := hball hz_ball
  set w : E := Ctilde⁻¹ • y + ((Ctilde - 1) / Ctilde) • z
  have hwK : w ∈ K := by
    refine hK_conv hyK hzK (inv_nonneg.mpr hC_pos.le) (by positivity) ?_
    field_simp [hC_pos.ne']
    ring
  have hCw : Ctilde • w = x := by
    dsimp only [w, z]
    rw [smul_add, smul_smul, mul_inv_cancel₀ hC_pos.ne', one_smul, smul_smul,
      mul_div_cancel₀ _ hC_pos.ne', smul_smul, mul_inv_cancel₀ hCm1_pos.ne', one_smul]
    abel
  exact hx ⟨w, hwK, hCw⟩

/-! ### Explicit `C^2` cutoff function -/

private def hermitePoly (t : ℝ) : ℝ :=
  1 - 10 * t ^ 3 + 15 * t ^ 4 - 6 * t ^ 5

private def hermitePolyDeriv (t : ℝ) : ℝ :=
  -30 * t ^ 2 * (1 - t) ^ 2

private def hermitePolySecondDeriv (t : ℝ) : ℝ :=
  -60 * t * (1 - t) * (1 - 2 * t)

private lemma hasDerivAt_hermitePoly (t : ℝ) :
    HasDerivAt hermitePoly (hermitePolyDeriv t) t := by
  have hp3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ 2) t := by
    simpa using hasDerivAt_pow 3 t
  have hp4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * t ^ 3) t := by
    simpa using hasDerivAt_pow 4 t
  have hp5 : HasDerivAt (fun x : ℝ ↦ x ^ 5) (5 * t ^ 4) t := by
    simpa using hasDerivAt_pow 5 t
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - 10 * x ^ 3 + 15 * x ^ 4 - 6 * x ^ 5)
      (0 - 10 * (3 * t ^ 2) + 15 * (4 * t ^ 3) - 6 * (5 * t ^ 4)) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub (hp3.const_mul 10)).add (hp4.const_mul 15)).sub
      (hp5.const_mul 6)
  convert h1 using 1
  · ext x
    dsimp only [hermitePoly]
  · dsimp only [hermitePolyDeriv]
    ring

private lemma hasDerivAt_hermitePolyDeriv (t : ℝ) :
    HasDerivAt hermitePolyDeriv (hermitePolySecondDeriv t) t := by
  have h_eq : hermitePolyDeriv = fun x : ℝ ↦ -30 * x ^ 2 + 60 * x ^ 3 - 30 * x ^ 4 := by
    ext x
    dsimp only [hermitePolyDeriv]
    ring
  rw [h_eq]
  have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hp3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ 2) t := by
    simpa using hasDerivAt_pow 3 t
  have hp4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * t ^ 3) t := by
    simpa using hasDerivAt_pow 4 t
  convert ((hp2.const_mul (-30)).add (hp3.const_mul 60)).sub (hp4.const_mul 30) using 1
  dsimp only [hermitePolySecondDeriv]
  ring

private noncomputable def smoothStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else if 1 ≤ t then 0 else hermitePoly t

private noncomputable def smoothStepDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else hermitePolyDeriv t

private noncomputable def smoothStepSecondDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else hermitePolySecondDeriv t

private lemma smoothStep_eq_hermitePoly_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    smoothStep t = hermitePoly t := by
  rcases eq_or_lt_of_le ht0 with rfl | h0
  · simp [smoothStep, hermitePoly]
  · rcases eq_or_lt_of_le ht1 with rfl | h1
    · simp [smoothStep, hermitePoly]
      norm_num
    · simp [smoothStep, not_le.mpr h0, not_le.mpr h1]

private lemma smoothStepDeriv_eq_hermitePolyDeriv_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    smoothStepDeriv t = hermitePolyDeriv t := by
  rcases eq_or_lt_of_le ht0 with rfl | h0
  · simp [smoothStepDeriv, hermitePolyDeriv]
  · rcases eq_or_lt_of_le ht1 with rfl | h1
    · simp [smoothStepDeriv, hermitePolyDeriv]
    · simp [smoothStepDeriv, not_le.mpr h0, not_le.mpr h1]

private lemma smoothStepSecondDeriv_eq_hermitePolySecondDeriv_of_mem_Icc {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    smoothStepSecondDeriv t = hermitePolySecondDeriv t := by
  rcases eq_or_lt_of_le ht0 with rfl | h0
  · simp [smoothStepSecondDeriv, hermitePolySecondDeriv]
  · rcases eq_or_lt_of_le ht1 with rfl | h1
    · simp [smoothStepSecondDeriv, hermitePolySecondDeriv]
    · simp [smoothStepSecondDeriv, not_le.mpr h0, not_le.mpr h1]

private lemma hasDerivAt_smoothStep (t : ℝ) :
    HasDerivAt smoothStep (smoothStepDeriv t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hev : smoothStep =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht0] with s hs
      have hs' : s ≤ 0 := (Set.mem_Iio.mp hs).le
      simp [smoothStep, hs']
    simpa [smoothStepDeriv, ht0.le] using (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt smoothStep 0 (Set.Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (1 : ℝ)).congr (fun s hs ↦ ?_) ?_
      · have hs' : s ≤ 0 := Set.mem_Iic.mp hs
        simp [smoothStep, hs']
      · simp [smoothStep]
    have hright : HasDerivWithinAt smoothStep 0 (Set.Ici 0) 0 := by
      have hev : smoothStep =ᶠ[𝓝[Set.Ici 0] 0] hermitePoly := by
        filter_upwards [Ico_mem_nhdsGE (zero_lt_one (α := ℝ))] with s hs
        exact smoothStep_eq_hermitePoly_of_mem_Icc hs.1 hs.2.le
      have h0 : HasDerivWithinAt hermitePoly 0 (Set.Ici 0) 0 := by
        simpa [hermitePolyDeriv] using (hasDerivAt_hermitePoly 0).hasDerivWithinAt
      exact h0.congr_of_eventuallyEq hev (by simp [smoothStep, hermitePoly])
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    simpa [smoothStepDeriv] using hunion
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hev : smoothStep =ᶠ[𝓝 t] hermitePoly := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
        exact smoothStep_eq_hermitePoly_of_mem_Icc hs.1.le hs.2.le
      simpa [smoothStepDeriv, not_le.mpr ht0, not_le.mpr ht1] using
        (hasDerivAt_hermitePoly t).congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt smoothStep 0 (Set.Iic 1) 1 := by
        have hev : smoothStep =ᶠ[𝓝[Set.Iic 1] 1] hermitePoly := by
          filter_upwards [Ioc_mem_nhdsLE (zero_lt_one (α := ℝ))] with s hs
          exact smoothStep_eq_hermitePoly_of_mem_Icc hs.1.le hs.2
        have h1 : HasDerivWithinAt hermitePoly 0 (Set.Iic 1) 1 := by
          simpa [hermitePolyDeriv] using (hasDerivAt_hermitePoly 1).hasDerivWithinAt
        refine h1.congr_of_eventuallyEq hev ?_
        simp [smoothStep, hermitePoly]
        norm_num
      have hright : HasDerivWithinAt smoothStep 0 (Set.Ici 1) 1 := by
        refine (hasDerivWithinAt_const (1 : ℝ) (Set.Ici 1) (0 : ℝ)).congr (fun s hs ↦ ?_) ?_
        · have hs' : (1 : ℝ) ≤ s := Set.mem_Ici.mp hs
          have hs0 : ¬ s ≤ 0 := by linarith
          simp [smoothStep, hs0, hs']
        · simp [smoothStep]
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      simpa [smoothStepDeriv] using hunion
    · have hev : smoothStep =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht1] with s hs
        have hs' : 1 < s := Set.mem_Ioi.mp hs
        have hs0 : ¬ s ≤ 0 := by linarith
        simp [smoothStep, hs0, hs'.le]
      have ht0' : ¬ t ≤ 0 := by linarith
      simpa [smoothStepDeriv, ht0', ht1.le] using
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_smoothStepDeriv (t : ℝ) :
    HasDerivAt smoothStepDeriv (smoothStepSecondDeriv t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hev : smoothStepDeriv =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht0] with s hs
      have hs' : s ≤ 0 := (Set.mem_Iio.mp hs).le
      simp [smoothStepDeriv, hs']
    simpa [smoothStepSecondDeriv, ht0.le] using
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt smoothStepDeriv 0 (Set.Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr (fun s hs ↦ ?_) ?_
      · have hs' : s ≤ 0 := Set.mem_Iic.mp hs
        simp [smoothStepDeriv, hs']
      · simp [smoothStepDeriv]
    have hright : HasDerivWithinAt smoothStepDeriv 0 (Set.Ici 0) 0 := by
      have hev : smoothStepDeriv =ᶠ[𝓝[Set.Ici 0] 0] hermitePolyDeriv := by
        filter_upwards [Ico_mem_nhdsGE (zero_lt_one (α := ℝ))] with s hs
        exact smoothStepDeriv_eq_hermitePolyDeriv_of_mem_Icc hs.1 hs.2.le
      have h0 : HasDerivWithinAt hermitePolyDeriv 0 (Set.Ici 0) 0 := by
        simpa [hermitePolySecondDeriv] using (hasDerivAt_hermitePolyDeriv 0).hasDerivWithinAt
      exact h0.congr_of_eventuallyEq hev (by simp [smoothStepDeriv, hermitePolyDeriv])
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    simpa [smoothStepSecondDeriv] using hunion
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hev : smoothStepDeriv =ᶠ[𝓝 t] hermitePolyDeriv := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
        exact smoothStepDeriv_eq_hermitePolyDeriv_of_mem_Icc hs.1.le hs.2.le
      simpa [smoothStepSecondDeriv, not_le.mpr ht0, not_le.mpr ht1] using
        (hasDerivAt_hermitePolyDeriv t).congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt smoothStepDeriv 0 (Set.Iic 1) 1 := by
        have hev : smoothStepDeriv =ᶠ[𝓝[Set.Iic 1] 1] hermitePolyDeriv := by
          filter_upwards [Ioc_mem_nhdsLE (zero_lt_one (α := ℝ))] with s hs
          exact smoothStepDeriv_eq_hermitePolyDeriv_of_mem_Icc hs.1.le hs.2
        have h1 : HasDerivWithinAt hermitePolyDeriv 0 (Set.Iic 1) 1 := by
          simpa [hermitePolySecondDeriv] using (hasDerivAt_hermitePolyDeriv 1).hasDerivWithinAt
        exact h1.congr_of_eventuallyEq hev (by simp [smoothStepDeriv, hermitePolyDeriv])
      have hright : HasDerivWithinAt smoothStepDeriv 0 (Set.Ici 1) 1 := by
        refine (hasDerivWithinAt_const (1 : ℝ) (Set.Ici 1) (0 : ℝ)).congr (fun s hs ↦ ?_) ?_
        · have hs' : (1 : ℝ) ≤ s := Set.mem_Ici.mp hs
          have hs0 : ¬ s ≤ 0 := by linarith
          simp [smoothStepDeriv, hs0, hs']
        · simp [smoothStepDeriv]
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      simpa [smoothStepSecondDeriv] using hunion
    · have hev : smoothStepDeriv =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht1] with s hs
        have hs' : 1 < s := Set.mem_Ioi.mp hs
        have hs0 : ¬ s ≤ 0 := by linarith
        simp [smoothStepDeriv, hs0, hs'.le]
      have ht0' : ¬ t ≤ 0 := by linarith
      simpa [smoothStepSecondDeriv, ht0', ht1.le] using
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma continuous_smoothStepSecondDeriv : Continuous smoothStepSecondDeriv := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hev : smoothStepSecondDeriv =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht0] with s hs
      have hs' : s ≤ 0 := (Set.mem_Iio.mp hs).le
      simp [smoothStepSecondDeriv, hs']
    exact continuousAt_const.congr hev.symm
  · have hleft : ContinuousWithinAt smoothStepSecondDeriv (Set.Iic 0) 0 := by
      refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun s hs ↦ ?_) ?_
      · have hs' : s ≤ 0 := Set.mem_Iic.mp hs
        simp [smoothStepSecondDeriv, hs']
      · simp [smoothStepSecondDeriv]
    have hright : ContinuousWithinAt smoothStepSecondDeriv (Set.Ici 0) 0 := by
      have hev : smoothStepSecondDeriv =ᶠ[𝓝[Set.Ici 0] 0] hermitePolySecondDeriv := by
        filter_upwards [Ico_mem_nhdsGE (zero_lt_one (α := ℝ))] with s hs
        exact smoothStepSecondDeriv_eq_hermitePolySecondDeriv_of_mem_Icc hs.1 hs.2.le
      have hc : ContinuousWithinAt hermitePolySecondDeriv (Set.Ici 0) 0 := by
        unfold hermitePolySecondDeriv
        fun_prop
      exact hc.congr_of_eventuallyEq hev (by simp [smoothStepSecondDeriv, hermitePolySecondDeriv])
    have hunion := hleft.union hright
    rwa [Set.Iic_union_Ici, continuousWithinAt_univ] at hunion
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hev : smoothStepSecondDeriv =ᶠ[𝓝 t] hermitePolySecondDeriv := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
        exact smoothStepSecondDeriv_eq_hermitePolySecondDeriv_of_mem_Icc hs.1.le hs.2.le
      have hc : ContinuousAt hermitePolySecondDeriv t := by
        unfold hermitePolySecondDeriv
        fun_prop
      exact hc.congr hev.symm
    · have hleft : ContinuousWithinAt smoothStepSecondDeriv (Set.Iic 1) 1 := by
        have hev : smoothStepSecondDeriv =ᶠ[𝓝[Set.Iic 1] 1] hermitePolySecondDeriv := by
          filter_upwards [Ioc_mem_nhdsLE (zero_lt_one (α := ℝ))] with s hs
          exact smoothStepSecondDeriv_eq_hermitePolySecondDeriv_of_mem_Icc hs.1.le hs.2
        have hc : ContinuousWithinAt hermitePolySecondDeriv (Set.Iic 1) 1 := by
          unfold hermitePolySecondDeriv
          fun_prop
        exact hc.congr_of_eventuallyEq hev (by simp [smoothStepSecondDeriv, hermitePolySecondDeriv])
      have hright : ContinuousWithinAt smoothStepSecondDeriv (Set.Ici 1) 1 := by
        refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun s hs ↦ ?_) ?_
        · have hs' : (1 : ℝ) ≤ s := Set.mem_Ici.mp hs
          have hs0 : ¬ s ≤ 0 := by linarith
          simp [smoothStepSecondDeriv, hs0, hs']
        · simp [smoothStepSecondDeriv]
      have hunion := hleft.union hright
      rwa [Set.Iic_union_Ici, continuousWithinAt_univ] at hunion
    · have hev : smoothStepSecondDeriv =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht1] with s hs
        have hs' : 1 < s := Set.mem_Ioi.mp hs
        have hs0 : ¬ s ≤ 0 := by linarith
        simp [smoothStepSecondDeriv, hs0, hs'.le]
      exact continuousAt_const.congr hev.symm

private lemma contDiff_two_smoothStep : ContDiff ℝ 2 smoothStep := by
  have h1 : ContDiff ℝ 1 smoothStepDeriv := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_smoothStepDeriv t).differentiableAt, fun h0 ↦ ?_, ?_⟩
    · simp at h0
    · have hd2 : deriv smoothStepDeriv = smoothStepSecondDeriv :=
        funext fun t ↦ (hasDerivAt_smoothStepDeriv t).deriv
      rw [hd2, Nat.cast_zero, contDiff_zero]
      exact continuous_smoothStepSecondDeriv
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_smoothStep t).differentiableAt, fun h1' ↦ ?_, ?_⟩
  · simp at h1'
  · have hd1 : deriv smoothStep = smoothStepDeriv :=
      funext fun t ↦ (hasDerivAt_smoothStep t).deriv
    rwa [hd1]

private lemma smoothStepDeriv_nonpos (t : ℝ) : smoothStepDeriv t ≤ 0 := by
  dsimp only [smoothStepDeriv, hermitePolyDeriv]
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · have h1 : 0 ≤ t ^ 2 := sq_nonneg t
    have h2 : 0 ≤ (1 - t) ^ 2 := sq_nonneg (1 - t)
    nlinarith

private lemma abs_smoothStepDeriv_le_thirty_mul {t : ℝ} (ht0 : 0 ≤ t) :
    |smoothStepDeriv t| ≤ 30 * t := by
  rw [abs_of_nonpos (smoothStepDeriv_nonpos t)]
  dsimp only [smoothStepDeriv, hermitePolyDeriv]
  split_ifs with h0 h1
  · linarith
  · linarith
  · push Not at h0 h1
    have hsq : t ^ 2 ≤ t := by nlinarith
    have h1m : (1 - t) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg t, sq_nonneg (1 - t)]

private lemma abs_smoothStepSecondDeriv_le_fifteen (t : ℝ) :
    |smoothStepSecondDeriv t| ≤ 15 := by
  dsimp only [smoothStepSecondDeriv, hermitePolySecondDeriv]
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1
    have hprod : 0 ≤ t * (1 - t) ∧ t * (1 - t) ≤ 1 / 4 :=
      ⟨by nlinarith, by nlinarith [sq_nonneg (t - 1 / 2)]⟩
    have hlin : -1 ≤ 1 - 2 * t ∧ 1 - 2 * t ≤ 1 := ⟨by linarith, by linarith⟩
    rw [abs_le]
    constructor <;> nlinarith

/-- Existence of a `C^2` cutoff function `σ : ℝ → ℝ` satisfying `IsSmoothCutoff R C σ` for
`R = √(log(δ⁻¹))` and `C = 8 n^2 / (n^2 - 1)` when `0 < δ < 0.5`, `π (2 log(δ⁻¹) + 8) ≤ δ⁻¹`,
and `n > 1`. -/
lemma exists_smooth_cutoff {δ n : ℝ} (hδ0 : 0 < δ) (hδ_half : δ < 0.5)
    (hsmall : Real.pi * (2 * Real.log δ⁻¹ + 8) ≤ δ⁻¹) (hn : 1 < n) :
    ∃ σ : ℝ → ℝ, IsSmoothCutoff (Real.sqrt (Real.log δ⁻¹)) (8 * n ^ 2 / (n ^ 2 - 1)) σ := by
  set R := Real.sqrt (Real.log δ⁻¹)
  set C := 8 * n ^ 2 / (n ^ 2 - 1)
  set L := 3 * C * R - 1
  have hinv_gt_two : 2 < δ⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hδ0]
    linarith
  have hlog_pos : 0 < Real.log δ⁻¹ := Real.log_pos (by linarith)
  have hinv_gt_24 : 24 < δ⁻¹ := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    nlinarith
  have hexp3_lt : Real.exp 3 < δ⁻¹ := by
    have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have he3_lt : Real.exp 3 < 24 := by
      rw [he3]
      calc
        Real.exp 1 ^ 3 < (2.72 : ℝ) ^ 3 := by gcongr
        _ < 24 := by norm_num
    linarith
  have hlog_gt_three : 3 < Real.log δ⁻¹ :=
    (Real.lt_log_iff_exp_lt (inv_pos.mpr hδ0)).mpr hexp3_lt
  have hR_sq : R ^ 2 = Real.log δ⁻¹ := Real.sq_sqrt hlog_pos.le
  have hR_gt_one : 1 < R := by nlinarith [Real.sqrt_nonneg (Real.log δ⁻¹)]
  have hn2_sub_pos : 0 < n ^ 2 - 1 := by nlinarith
  have hC_gt_eight : 8 < C := by
    rw [lt_div_iff₀ hn2_sub_pos]
    nlinarith
  have hL_ge : 5 / 2 * C * R ≤ L := by
    dsimp only [L]
    nlinarith
  have hL_pos : 0 < L := by nlinarith
  let σ : ℝ → ℝ := fun x ↦ R ^ 2 * smoothStep ((x - 1) / L)
  have hc1 : ContDiff ℝ 2 σ := by
    have haff : ContDiff ℝ 2 (fun x : ℝ ↦ (x - 1) / L) :=
      (contDiff_id.sub contDiff_const).div_const L
    exact contDiff_const.mul (contDiff_two_smoothStep.comp haff)
  have hc2 : AntitoneOn σ (Set.Ici 0) := by
    have hdiff : Differentiable ℝ σ := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ ↦ (y - 1) / L) (1 / L) x :=
        ((hasDerivAt_id' x).sub_const 1).div_const L
      exact (((hasDerivAt_smoothStep ((x - 1) / L)).comp x h1).const_mul (R ^ 2)).differentiableAt
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hdiff.continuous.continuousOn
      (hdiff.differentiableOn) fun x _ ↦ ?_
    have h1 : HasDerivAt (fun y : ℝ ↦ (y - 1) / L) (1 / L) x :=
      ((hasDerivAt_id' x).sub_const 1).div_const L
    have hd := (((hasDerivAt_smoothStep ((x - 1) / L)).comp x h1).const_mul (R ^ 2)).deriv
    dsimp only [Function.comp_def] at hd
    rw [hd]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg R)
      (mul_nonpos_of_nonpos_of_nonneg (smoothStepDeriv_nonpos _) (by positivity))
  have hc3 : ∀ x, x ≤ 1 → σ x = R ^ 2 := by
    intro x hx
    have ht : (x - 1) / L ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hL_pos.le
    simp [σ, smoothStep, ht]
  have hc4 : ∀ x, 3 * C * R ≤ x → σ x = 0 := by
    intro x hx
    have ht_ge : 1 ≤ (x - 1) / L := by
      rw [le_div_iff₀ hL_pos]
      dsimp only [L]
      linarith
    have ht_not_le : ¬ (x - 1) / L ≤ 0 := by linarith
    simp [σ, smoothStep, ht_not_le, ht_ge]
  have hc5 : ∀ x, 1 ≤ x → |deriv σ x| ≤ (x - 1) / C := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ ↦ (y - 1) / L) (1 / L) x :=
      ((hasDerivAt_id' x).sub_const 1).div_const L
    have hd := (((hasDerivAt_smoothStep ((x - 1) / L)).comp x h1).const_mul (R ^ 2)).deriv
    dsimp only [Function.comp_def] at hd
    rw [hd, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg R), abs_of_pos (one_div_pos.mpr hL_pos)]
    have ht0 : 0 ≤ (x - 1) / L := div_nonneg (by linarith) hL_pos.le
    have hstep := abs_smoothStepDeriv_le_thirty_mul ht0
    have hL_sq : 25 / 4 * C ^ 2 * R ^ 2 ≤ L ^ 2 := by
      have : (5 / 2 * C * R) ^ 2 ≤ L ^ 2 := by gcongr
      linarith
    calc
      R ^ 2 * (|smoothStepDeriv ((x - 1) / L)| * (1 / L))
          ≤ R ^ 2 * ((30 * ((x - 1) / L)) * (1 / L)) := by gcongr
      _ = (30 * R ^ 2 / L ^ 2) * (x - 1) := by field_simp [hL_pos.ne']
      _ ≤ (30 * R ^ 2 / (25 / 4 * C ^ 2 * R ^ 2)) * (x - 1) := by gcongr
      _ = (24 / (5 * C)) * ((x - 1) / C) := by
        have hR2 : R ^ 2 ≠ 0 := by positivity
        calc
          30 * R ^ 2 / (25 / 4 * C ^ 2 * R ^ 2) * (x - 1)
              = (30 / (25 / 4)) * (R ^ 2 / R ^ 2) * ((x - 1) / C ^ 2) := by ring
          _ = (24 / 5) * 1 * ((x - 1) / C ^ 2) := by rw [div_self hR2]; norm_num
          _ = 24 / (5 * C) * ((x - 1) / C) := by ring
      _ ≤ 1 * ((x - 1) / C) := by
        have hratio : 24 / (5 * C) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        gcongr
      _ = (x - 1) / C := one_mul _
  have hc6 : ∀ x, 0 ≤ x → |iteratedDeriv 2 σ x| ≤ 1 / C := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ (y - 1) / L) (1 / L) x :=
      ((hasDerivAt_id' x).sub_const 1).div_const L
    have hd_fun : deriv σ = fun y ↦ R ^ 2 * (smoothStepDeriv ((y - 1) / L) * (1 / L)) := by
      ext y
      have hy : HasDerivAt (fun z : ℝ ↦ (z - 1) / L) (1 / L) y :=
        ((hasDerivAt_id' y).sub_const 1).div_const L
      have hdy := (((hasDerivAt_smoothStep ((y - 1) / L)).comp y hy).const_mul (R ^ 2)).deriv
      dsimp only [Function.comp_def] at hdy
      exact hdy
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd_fun]
    have hd2 : HasDerivAt (fun y : ℝ ↦ R ^ 2 * (smoothStepDeriv ((y - 1) / L) * (1 / L)))
        (R ^ 2 * (smoothStepSecondDeriv ((x - 1) / L) * (1 / L) * (1 / L))) x := by
      have hcomp := (hasDerivAt_smoothStepDeriv ((x - 1) / L)).comp x h1
      dsimp only [Function.comp_def] at hcomp
      exact (hcomp.mul_const (1 / L)).const_mul (R ^ 2)
    rw [hd2.deriv, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg R),
      abs_of_pos (one_div_pos.mpr hL_pos)]
    have hstep2 := abs_smoothStepSecondDeriv_le_fifteen ((x - 1) / L)
    have hL_sq : 25 / 4 * C ^ 2 * R ^ 2 ≤ L ^ 2 := by
      have : (5 / 2 * C * R) ^ 2 ≤ L ^ 2 := by gcongr
      linarith
    calc
      R ^ 2 * (|smoothStepSecondDeriv ((x - 1) / L)| * (1 / L) * (1 / L))
          ≤ R ^ 2 * (15 * (1 / L) * (1 / L)) := by gcongr
      _ = 15 * R ^ 2 / L ^ 2 := by field_simp [hL_pos.ne']
      _ ≤ 15 * R ^ 2 / (25 / 4 * C ^ 2 * R ^ 2) := by gcongr
      _ = (12 / (5 * C)) * (1 / C) := by
        have hR2 : R ^ 2 ≠ 0 := by positivity
        calc
          15 * R ^ 2 / (25 / 4 * C ^ 2 * R ^ 2)
              = (15 / (25 / 4)) * (R ^ 2 / R ^ 2) * (1 / C ^ 2) := by ring
          _ = (12 / 5) * 1 * (1 / C ^ 2) := by rw [div_self hR2]; norm_num
          _ = 12 / (5 * C) * (1 / C) := by ring
      _ ≤ 1 * (1 / C) := by
        have hratio : 12 / (5 * C) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        gcongr
      _ = 1 / C := one_mul _
  exact ⟨σ, (isSmoothCutoff_iff _ _ _).mpr ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩⟩

end Papers.arxiv_2402_15007
