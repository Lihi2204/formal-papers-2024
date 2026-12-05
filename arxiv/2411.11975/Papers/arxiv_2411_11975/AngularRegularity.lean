module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Francisco J.
   Cruz-Zamorano, Luis Rodríguez-Piazza, "Examples in Discrete Iteration of Arbitrary Intervals
   of Slopes", arXiv:2411.11975, https://arxiv.org/abs/2411.11975v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2411_11975.Basic
public import Papers.arxiv_2411_11975.HerglotzRepresentation

import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Complex.Herglotz
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Angular Regularity, Moment Shift, and Herglotz Density

Section 3 angular regularity and Herglotz measure results:

1. **Angular Class `C_A^p(τ)`**: `IsAngularClassAt`, showing that a holomorphic map on `𝔻` with
   an angular derivative at a boundary fixed point `τ` belongs to `C_A^1(τ)`
   (`isAngularClassAt_one_of_hasAngularDerivAt`), and in particular every non-elliptic self-map of
   `𝔻` belongs to `C_A^1(τ)` at its Denjoy–Wolff point `τ`
   (`isAngularClassAt_one_of_isNonEllipticDiscSelfMap`).
2. **Moment Shift Identity & Nontangential Limit**: for a self-map `f : ℍ → ℍ` represented by
   `(β, μ)` with `∫ |t| ∂μ < ∞`, we have
   `f(z) - z = (β - ∫ t ∂μ) + ∫ (1 + t^2) / (t - z) ∂μ`
   (`sub_id_eq_shift_add_integral_of_integrable_abs`), the remainder integral vanishes
   nontangentially at `∞` (`hasNontangentialLimit_herglotz_remainder_zero`), and if
   `f(iy) - iy → 0` as `y → +∞`, then `β = ∫ t ∂μ`
   (`beta_eq_integral_id_of_tendsto_sub_id_zero`).
3. **Second-Order Angular Regularity (Proposition 3.4)**: every parabolic self-map `f : ℍ → ℍ`
   with Denjoy–Wolff point `∞`, represented by `(β, μ)` with `∫ |t| ∂μ < ∞`, conjugates to a
   disc self-map `φ ∈ C_A^2(τ)` (`isAngularClassAt_two_of_integrable_abs`).
4. **Explicit Herglotz Density for Bounded Boundary-Continuous Perturbations**: if `f(z) - z` is
   continuous on `closure ℍ`, bounded on `ℍ`, and has nonnegative imaginary part on `ℍ`, then
   `μ` is absolutely continuous with respect to Lebesgue measure with density
   `(1 / π) * Im(f(t) - t) / (1 + t^2)` (`herglotz_measure_eq_withDensity_of_bounded_continuousOn`).

## Main declarations

* `Papers.arxiv_2411_11975.IsAngularClassAt`,
  `Papers.arxiv_2411_11975.isAngularClassAt_def`.
* `Papers.arxiv_2411_11975.isAngularClassAt_one_of_hasAngularDerivAt`,
  `Papers.arxiv_2411_11975.isAngularClassAt_one_of_isNonEllipticDiscSelfMap`.
* `Papers.arxiv_2411_11975.sub_id_eq_shift_add_integral_of_integrable_abs`,
  `Papers.arxiv_2411_11975.hasNontangentialLimit_herglotz_remainder_zero`,
  `Papers.arxiv_2411_11975.beta_eq_integral_id_of_tendsto_sub_id_zero`.
* `Papers.arxiv_2411_11975.isAngularClassAt_two_of_integrable_abs`.
* `Papers.arxiv_2411_11975.herglotz_measure_eq_withDensity_of_bounded_continuousOn`.

## Source correspondence

* Section 3 (`arXiv:2411.11975v1`): definition of `C_A^p(τ)`, Julia–Wolff–Carathéodory
  consequence `C_A^1(τ)`, Proposition 3.4 (`C_A^2(τ)` from `∫ |t| dμ < ∞`), and the Poisson /
  Herglotz density and moment identity used in the proof of Proposition 3.3.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real UpperHalfPlane

namespace Papers.arxiv_2411_11975

/-! ### 1. Angular Class `C_A^p(τ)` -/

/-- A holomorphic map `φ : 𝔻 → ℂ` with boundary fixed point `τ ∈ ∂𝔻` belongs to the
**angular class of order `p`** at `τ`, denoted `φ ∈ C_A^p(τ)`, if there exist `c_1, …, c_p ∈ ℂ`
and a holomorphic function `γ : 𝔻 → ℂ` such that
`φ(z) = τ + ∑_{k=1}^p (c_k / k!) (z - τ)^k + γ(z)` for `z ∈ 𝔻` and
`∠lim_{z → τ} γ(z) / (z - τ)^p = 0`. -/
def IsAngularClassAt (φ : ℂ → ℂ) (τ : ℂ) (p : ℕ) : Prop :=
  ‖τ‖ = 1 ∧ DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ Complex.HasNontangentialLimit φ τ τ ∧
    ∃ (c : Fin p → ℂ) (γ : ℂ → ℂ),
      DifferentiableOn ℂ γ (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        φ z = τ +
          (∑ k : Fin p, c k / ((k.1 + 1).factorial : ℂ) * (z - τ) ^ (k.1 + 1)) + γ z) ∧
      Complex.HasNontangentialLimit (fun z ↦ γ z / (z - τ) ^ p) τ 0

/-- Unfolding lemma for `IsAngularClassAt`. -/
theorem isAngularClassAt_def (φ : ℂ → ℂ) (τ : ℂ) (p : ℕ) :
    IsAngularClassAt φ τ p ↔
      ‖τ‖ = 1 ∧ DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ Complex.HasNontangentialLimit φ τ τ ∧
        ∃ (c : Fin p → ℂ) (γ : ℂ → ℂ),
          DifferentiableOn ℂ γ (ball (0 : ℂ) 1) ∧
          (∀ z ∈ ball (0 : ℂ) 1,
            φ z = τ +
              (∑ k : Fin p, c k / ((k.1 + 1).factorial : ℂ) * (z - τ) ^ (k.1 + 1)) + γ z) ∧
          Complex.HasNontangentialLimit (fun z ↦ γ z / (z - τ) ^ p) τ 0 :=
  Iff.rfl

/-- Any holomorphic map `φ : 𝔻 → ℂ` with finite angular derivative `c` at a boundary fixed point
`τ ∈ ∂𝔻` belongs to the first-order angular class `C_A^1(τ)`. -/
theorem isAngularClassAt_one_of_hasAngularDerivAt {φ : ℂ → ℂ} {τ c : ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hang : Complex.HasAngularDerivAt φ τ τ c) :
    IsAngularClassAt φ τ 1 := by
  have hτ : ‖τ‖ = 1 := (Complex.hasAngularDerivAt_iff.mp hang).1
  have hnt : Complex.HasNontangentialLimit φ τ τ := hang.hasNontangentialLimit
  have hderiv : Complex.HasNontangentialLimit (fun z ↦ (τ - φ z) / (τ - z)) τ c :=
    (Complex.hasAngularDerivAt_iff.mp hang).2.2
  rw [isAngularClassAt_def]
  refine ⟨hτ, hφ, hnt, fun _ ↦ c, fun z ↦ φ z - τ - c * (z - τ), ?_, ?_, ?_⟩
  · exact (hφ.sub (differentiableOn_const τ)).sub
      ((differentiableOn_const c).mul (differentiableOn_id.sub (differentiableOn_const τ)))
  · intro z _
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, Nat.factorial_one, Nat.cast_one,
      div_one, pow_one]
    ring
  · rw [Complex.hasNontangentialLimit_iff]
    intro M hM
    have hM_lim := (Complex.hasNontangentialLimit_iff.mp hderiv) M hM
    have hsub : Tendsto (fun z ↦ (τ - φ z) / (τ - z) - c) (𝓝[Complex.stolzRegion τ M] τ) (𝓝 0) := by
      simpa using hM_lim.sub (tendsto_const_nhds (x := c))
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hball : z ∈ ball (0 : ℂ) 1 := Complex.stolzRegion_subset_ball τ M hz
    have hzτ : z - τ ≠ 0 := by
      intro h0
      rw [sub_eq_zero.mp h0, mem_ball_zero_iff, hτ] at hball
      exact lt_irrefl 1 hball
    have hτz : τ - z ≠ 0 := neg_ne_zero.mp (by simpa [neg_sub] using hzτ)
    rw [pow_one]
    field_simp [hzτ, hτz]
    ring

/-- As a consequence of the Julia–Wolff–Carathéodory theorem, every non-elliptic holomorphic
self-map `g` of `𝔻` belongs to the first-order angular class `C_A^1(τ)` at its Denjoy–Wolff
point `τ`. -/
theorem isAngularClassAt_one_of_isNonEllipticDiscSelfMap {g : ℂ → ℂ} {τ : ℂ}
    (hg : IsNonEllipticDiscSelfMap g)
    (hconv : TendstoLocallyUniformlyOn (fun n w ↦ g^[n] w) (fun _ ↦ τ) atTop (ball (0 : ℂ) 1)) :
    IsAngularClassAt g τ 1 := by
  rcases isNonEllipticDiscSelfMap_iff.mp hg with ⟨hdiff, hmaps, hnofix⟩
  have hnot_aut : ¬ Complex.IsEllipticAut g := fun haut ↦ by
    obtain ⟨_, _, z₀, hz₀, hgz₀⟩ := Complex.isEllipticAut_iff.mp haut
    exact hnofix z₀ hz₀ hgz₀
  rcases Complex.exists_fixedPt_or_denjoy_wolff_sphere hdiff hmaps hnot_aut with
    ⟨z₀, hz₀, hgz₀, _, _⟩ | ⟨_, τ', ⟨_, hconv', _, δ, _, _, hang⟩, _⟩
  · exact (hnofix z₀ hz₀ hgz₀).elim
  · have hτ_eq : τ = τ' :=
      tendsto_nhds_unique (hconv.tendsto_at (mem_ball_self one_pos))
        (hconv'.tendsto_at (mem_ball_self one_pos))
    subst hτ_eq
    exact isAngularClassAt_one_of_hasAngularDerivAt hdiff hang

/-! ### 2. Moment Shift Identity and Nontangential Limit -/

/-- If `f : ℍ → ℍ` is represented by `(β, μ)` with `∫ |t| ∂μ < ∞`, then for every `z ∈ ℍ`,
`f(z) - z = (β - ∫ t ∂μ) + ∫ (1 + t^2) / (t - z) ∂μ`. -/
theorem sub_id_eq_shift_add_integral_of_integrable_abs {f : ℂ → ℂ} {β : ℝ} {μ : Measure ℝ}
    (hrep : IsRepresentedByPair f β μ) (hint : Integrable (fun t : ℝ ↦ |t|) μ)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    f z - z = ((β - ∫ t : ℝ, t ∂μ : ℝ) : ℂ) +
      ∫ t : ℝ, ((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z) ∂μ := by
  rcases (isRepresentedByPair_def f β μ).mp hrep with ⟨hfin, hfz⟩
  have hz_im : 0 < z.im := hz
  have htid : Integrable (fun t : ℝ ↦ t) μ :=
    (integrable_norm_iff (by fun_prop : AEStronglyMeasurable (fun t : ℝ ↦ t) μ)).mp
      (by simpa [Real.norm_eq_abs] using hint)
  have htidC : Integrable (fun t : ℝ ↦ (t : ℂ)) μ := Complex.ofRealCLM.integrable_comp htid
  have hker : Integrable (TauCeti.nevanlinnaKernel z) μ := TauCeti.integrable_nevanlinnaKernel hz μ
  have hsplit : ∀ t : ℝ,
      ((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z) = TauCeti.nevanlinnaKernel z t + (t : ℂ) := by
    intro t
    have htz : (t : ℂ) - z ≠ 0 := by
      intro h0
      have := congrArg im h0
      simp at this
      linarith
    rw [TauCeti.nevanlinnaKernel_def]
    push_cast
    field_simp [htz]
    ring
  have hint_eq : (∫ t : ℝ, ((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z) ∂μ) =
      (∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ) + ((∫ t : ℝ, t ∂μ : ℝ) : ℂ) := by
    simp_rw [hsplit]
    rw [integral_add hker htidC]
    congr 1
    simpa using (Complex.ofRealCLM.integral_comp_comm htid)
  rw [hfz z hz, herglotzGeneralExpr_def, hint_eq]
  push_cast
  ring

private lemma im_cayleyToUHP_eq {τ w : ℂ} (hτ : ‖τ‖ = 1) (hw : w ∈ ball (0 : ℂ) 1) :
    (cayleyToUHP τ w).im = (1 - ‖w‖ ^ 2) / ‖τ - w‖ ^ 2 := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hτw : τ - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, mem_ball_zero_iff, hτ] at hw; exact lt_irrefl 1 hw
  have hmul : (τ + w) * starRingEnd ℂ (τ - w) =
      ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) + (w * starRingEnd ℂ τ - τ * starRingEnd ℂ w) := by
    rw [map_sub, add_mul, mul_sub, mul_sub]
    have h1 : τ * starRingEnd ℂ τ = 1 := by rw [mul_comm, Complex.conj_mul', hτ]; norm_num
    have h2 : w * starRingEnd ℂ w = (‖w‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    calc τ * starRingEnd ℂ τ - τ * starRingEnd ℂ w +
          (w * starRingEnd ℂ τ - w * starRingEnd ℂ w)
        = (τ * starRingEnd ℂ τ - w * starRingEnd ℂ w) +
            (w * starRingEnd ℂ τ - τ * starRingEnd ℂ w) := by ring
      _ = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) + (w * starRingEnd ℂ τ - τ * starRingEnd ℂ w) := by
          rw [h1, h2, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  have him_diff : (w * starRingEnd ℂ τ - τ * starRingEnd ℂ w).re = 0 := by
    have hconj : starRingEnd ℂ (w * starRingEnd ℂ τ) = τ * starRingEnd ℂ w := by
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    rw [sub_re, ← hconj, Complex.conj_re, sub_self]
  rw [cayleyToUHP_def, show I * (τ + w) / (τ - w) = I * ((τ + w) / (τ - w)) by ring,
    mul_im, I_re, zero_mul, I_im, one_mul, zero_add]
  rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, mul_re, ofReal_re, ofReal_im, mul_zero,
    sub_zero, hmul, add_re, ofReal_re, him_diff, add_zero, Complex.normSq_eq_norm_sq,
    div_eq_mul_inv]

private lemma norm_cayleyToUHP_le_of_stolz {τ w : ℂ} {M : ℝ}
    (hτ : ‖τ‖ = 1) (hw : w ∈ Complex.stolzRegion τ M) :
    1 / (M * ‖τ - w‖) ≤ (cayleyToUHP τ w).im ∧
      ‖cayleyToUHP τ w‖ ≤ 2 * M * (cayleyToUHP τ w).im := by
  rcases Complex.mem_stolzRegion_iff.mp hw with ⟨hball, hstolz⟩
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hball
  have hτw_pos : 0 < ‖τ - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    rw [← h, hτ] at hw1; exact lt_irrefl 1 hw1)
  have hM_pos : 0 < M := by
    have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr hw1
    nlinarith
  have him_eq : (cayleyToUHP τ w).im = (1 - ‖w‖ ^ 2) / ‖τ - w‖ ^ 2 :=
    im_cayleyToUHP_eq hτ hball
  have h1w_le : 1 - ‖w‖ ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have him_ge : 1 / (M * ‖τ - w‖) ≤ (cayleyToUHP τ w).im := by
    rw [him_eq, div_le_div_iff₀ (mul_pos hM_pos hτw_pos) (sq_pos_of_pos hτw_pos)]
    calc 1 * ‖τ - w‖ ^ 2 = ‖τ - w‖ * ‖τ - w‖ := by ring
      _ ≤ (M * (1 - ‖w‖)) * ‖τ - w‖ := by gcongr
      _ ≤ (M * (1 - ‖w‖ ^ 2)) * ‖τ - w‖ := by gcongr
      _ = (1 - ‖w‖ ^ 2) * (M * ‖τ - w‖) := by ring
  refine ⟨him_ge, ?_⟩
  have hnorm_z : ‖cayleyToUHP τ w‖ ≤ 2 / ‖τ - w‖ := by
    rw [cayleyToUHP_def, norm_div, norm_mul, norm_I, one_mul]
    have hadd : ‖τ + w‖ ≤ 2 := by
      calc ‖τ + w‖ ≤ ‖τ‖ + ‖w‖ := norm_add_le τ w
        _ ≤ 1 + 1 := by linarith
        _ = 2 := by norm_num
    exact div_le_div_of_nonneg_right hadd hτw_pos.le
  calc ‖cayleyToUHP τ w‖ ≤ 2 / ‖τ - w‖ := hnorm_z
    _ = 2 * M * (1 / (M * ‖τ - w‖)) := by field_simp [hM_pos.ne', hτw_pos.ne']
    _ ≤ 2 * M * (cayleyToUHP τ w).im := by gcongr

/-- For any finite measure `μ` on `ℝ` with `∫ |t| ∂μ < ∞` and any `τ ∈ ∂𝔻`, the remainder integral
`w ↦ ∫ (1 + t^2) / (t - S(w)) ∂μ` has nontangential limit `0` at `τ`. -/
theorem hasNontangentialLimit_herglotz_remainder_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (fun t : ℝ ↦ |t|) μ) {τ : ℂ} (hτ : ‖τ‖ = 1) :
    Complex.HasNontangentialLimit
      (fun w ↦ ∫ t : ℝ, ((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - cayleyToUHP τ w) ∂μ) τ 0 := by
  rw [Complex.hasNontangentialLimit_iff]
  intro M hM
  have h0 : (0 : ℂ) = ∫ _ : ℝ, (0 : ℂ) ∂μ := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun t : ℝ ↦ 1 + 4 * M * |t|)
    ?_ ?_ ((integrable_const (1 : ℝ)).add (hint.const_mul (4 * M))) (ae_of_all _ fun t ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have hz : cayleyToUHP τ w ∈ UpperHalfPlane.upperHalfPlaneSet :=
      cayleyToUHP_mapsTo hτ (Complex.stolzRegion_subset_ball τ M hw)
    have hcont : Continuous (fun t : ℝ ↦ ((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - cayleyToUHP τ w)) := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun t h0 ↦ ?_
      have := congrArg im h0
      simp only [sub_im, ofReal_im, zero_sub, zero_im, neg_eq_zero] at this
      exact (show (0 : ℝ) < (cayleyToUHP τ w).im from hz).ne' this
    exact hcont.aestronglyMeasurable
  · have hball_mem : ball τ (1 / M) ∈ 𝓝[Complex.stolzRegion τ M] τ :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds τ (div_pos one_pos (by linarith)))
    filter_upwards [self_mem_nhdsWithin, hball_mem] with w hw hw_ball
    refine ae_of_all _ fun t ↦ ?_
    set z := cayleyToUHP τ w
    obtain ⟨him_ge, hnorm_le⟩ := norm_cayleyToUHP_le_of_stolz hτ hw
    have hτw_pos : 0 < ‖τ - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
      have hb := Complex.stolzRegion_subset_ball τ M hw
      rw [← h, mem_ball_zero_iff, hτ] at hb
      exact lt_irrefl 1 hb)
    have hτw_lt : ‖τ - w‖ < 1 / M := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hw_ball
    have him1 : 1 ≤ z.im := by
      have h1 : 1 ≤ 1 / (M * ‖τ - w‖) := by
        rw [one_le_div (mul_pos (by linarith) hτw_pos)]
        have hlt := (lt_div_iff₀ (by linarith : (0 : ℝ) < M)).mp hτw_lt
        linarith
      exact h1.trans him_ge
    have hden_im : z.im ≤ ‖(t : ℂ) - z‖ := by
      have h := abs_im_le_norm ((t : ℂ) - z)
      simp only [sub_im, ofReal_im, zero_sub, abs_neg] at h
      exact (le_abs_self z.im).trans h
    have hden_pos : 0 < ‖(t : ℂ) - z‖ := lt_of_lt_of_le (by linarith) hden_im
    have ht_ratio : |t| ≤ 4 * M * ‖(t : ℂ) - z‖ := by
      by_cases hle : |t| ≤ 2 * ‖z‖
      · calc |t| ≤ 2 * ‖z‖ := hle
          _ ≤ 2 * (2 * M * z.im) := by gcongr
          _ = 4 * M * z.im := by ring
          _ ≤ 4 * M * ‖(t : ℂ) - z‖ := by gcongr
      · push Not at hle
        have hrev : |t| - ‖z‖ ≤ ‖(t : ℂ) - z‖ := by
          simpa [Complex.norm_real] using norm_sub_norm_le (t : ℂ) z
        have hhalf : |t| ≤ 2 * ‖(t : ℂ) - z‖ := by linarith
        nlinarith [norm_nonneg ((t : ℂ) - z)]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + t ^ 2),
      div_le_iff₀ hden_pos]
    have ht_sq : t ^ 2 = |t| * |t| := by rw [← sq_abs, sq]
    rw [ht_sq]
    nlinarith [abs_nonneg t]
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ᶠ w in 𝓝[Complex.stolzRegion τ M] τ,
        ‖((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - cayleyToUHP τ w)‖ ≤
          (1 + t ^ 2) * M * ‖τ - w‖ := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      set z := cayleyToUHP τ w
      obtain ⟨him_ge, _⟩ := norm_cayleyToUHP_le_of_stolz hτ hw
      have hτw_pos : 0 < ‖τ - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
        have hb := Complex.stolzRegion_subset_ball τ M hw
        rw [← h, mem_ball_zero_iff, hτ] at hb
        exact lt_irrefl 1 hb)
      have hz_im : 0 < z.im := cayleyToUHP_mapsTo hτ (Complex.stolzRegion_subset_ball τ M hw)
      have hden_im : z.im ≤ ‖(t : ℂ) - z‖ := by
        have h := abs_im_le_norm ((t : ℂ) - z)
        simp only [sub_im, ofReal_im, zero_sub, abs_neg] at h
        exact (le_abs_self z.im).trans h
      have hden_pos : 0 < ‖(t : ℂ) - z‖ := lt_of_lt_of_le hz_im hden_im
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + t ^ 2)]
      calc (1 + t ^ 2) / ‖(t : ℂ) - z‖
          ≤ (1 + t ^ 2) / z.im := div_le_div_of_nonneg_left (by positivity) hz_im hden_im
        _ ≤ (1 + t ^ 2) / (1 / (M * ‖τ - w‖)) :=
            div_le_div_of_nonneg_left (by positivity)
              (div_pos one_pos (mul_pos (by linarith) hτw_pos)) him_ge
        _ = (1 + t ^ 2) * M * ‖τ - w‖ := by field_simp
    have hrhs : Tendsto (fun w : ℂ ↦ (1 + t ^ 2) * M * ‖τ - w‖)
        (𝓝[Complex.stolzRegion τ M] τ) (𝓝 0) := by
      have hsub : Tendsto (fun w : ℂ ↦ ‖τ - w‖) (𝓝[Complex.stolzRegion τ M] τ) (𝓝 0) := by
        have h1 : Tendsto (fun w : ℂ ↦ ‖τ - w‖) (𝓝 τ) (𝓝 ‖τ - τ‖) :=
          (continuous_const.sub continuous_id).norm.tendsto τ
        simpa using h1.mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.mul hsub
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hle

private lemma tendsto_one_add_div_one_sub_atTop' :
    Tendsto (fun r : ℝ ↦ (1 + r) / (1 - r)) (𝓝[<] 1) atTop := by
  have hnum : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝[<] 1) (𝓝 2) := by
    have hc : ContinuousAt (fun r : ℝ ↦ 1 + r) 1 := by fun_prop
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h1
  have hden : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun r : ℝ ↦ 1 - r) 1 := by fun_prop
      have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      simpa using h1
    · filter_upwards [self_mem_nhdsWithin] with r hr; exact sub_pos.mpr hr
  exact hnum.pos_mul_atTop (by norm_num : (0 : ℝ) < 2) (tendsto_inv_nhdsGT_zero.comp hden)

/-- If `f : ℍ → ℍ` is represented by `(β, μ)` with `∫ |t| ∂μ < ∞` and `f(iy) - iy → 0` as
`y → +∞`, then `β = ∫ t ∂μ`. -/
theorem beta_eq_integral_id_of_tendsto_sub_id_zero {f : ℂ → ℂ} {β : ℝ} {μ : Measure ℝ}
    (hrep : IsRepresentedByPair f β μ) (hint : Integrable (fun t : ℝ ↦ |t|) μ)
    (hlim : Tendsto (fun y : ℝ ↦ f ((y : ℂ) * I) - (y : ℂ) * I) atTop (𝓝 0)) :
    β = ∫ t : ℝ, t ∂μ := by
  have : IsFiniteMeasure μ := ((isRepresentedByPair_def f β μ).mp hrep).1
  have hrad := (hasNontangentialLimit_herglotz_remainder_zero hint norm_one).tendsto_radial norm_one
  have hlim_r : Tendsto (fun r : ℝ ↦
      f ((((1 + r) / (1 - r) : ℝ) : ℂ) * I) - (((1 + r) / (1 - r) : ℝ) : ℂ) * I)
      (𝓝[<] 1) (𝓝 0) := hlim.comp tendsto_one_add_div_one_sub_atTop'
  have hlim_rhs : Tendsto (fun r : ℝ ↦
      ((β - ∫ t : ℝ, t ∂μ : ℝ) : ℂ) +
        ∫ t : ℝ, ((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - cayleyToUHP 1 ((r : ℂ) * 1)) ∂μ)
      (𝓝[<] 1) (𝓝 ((β - ∫ t : ℝ, t ∂μ : ℝ) : ℂ)) := by
    simpa using tendsto_const_nhds.add hrad
  have hcongr : ∀ᶠ r : ℝ in 𝓝[<] 1,
      f ((((1 + r) / (1 - r) : ℝ) : ℂ) * I) - (((1 + r) / (1 - r) : ℝ) : ℂ) * I =
        ((β - ∫ t : ℝ, t ∂μ : ℝ) : ℂ) +
          ∫ t : ℝ, ((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - cayleyToUHP 1 ((r : ℂ) * 1)) ∂μ := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
    have hS : cayleyToUHP 1 ((r : ℂ) * 1) = (((1 + r) / (1 - r) : ℝ) : ℂ) * I := by
      rw [cayleyToUHP_def]
      have h1r : (1 : ℂ) - (r : ℂ) ≠ 0 := by
        intro h0; have := congrArg re h0; simp at this; linarith
      push_cast; field_simp [h1r]
    have hy : 0 < (1 + r) / (1 - r) := div_pos (by linarith) (sub_pos.mpr hr1)
    have hz_mem : (((1 + r) / (1 - r) : ℝ) : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by
      change 0 < ((((1 + r) / (1 - r) : ℝ) : ℂ) * I).im
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero]
      exact hy
    rw [hS]
    exact sub_id_eq_shift_add_integral_of_integrable_abs hrep hint hz_mem
  have heq : ((β - ∫ t : ℝ, t ∂μ : ℝ) : ℂ) = 0 :=
    tendsto_nhds_unique (hlim_rhs.congr' (hcongr.mono fun _ h ↦ h.symm)) hlim_r
  have hreal : β - ∫ t : ℝ, t ∂μ = 0 := by exact_mod_cast heq
  linarith

/-! ### 3. Proposition 3.4: Second-Order Angular Regularity from First Moment -/

/-- **Proposition 3.4**: Let `f : ℍ → ℍ` be a parabolic self-map with Denjoy–Wolff point `∞`,
represented by `(β, μ)` with `∫ |t| ∂μ < ∞`. Then the Cayley-conjugated disc self-map
`φ(w) = S⁻¹(f(S(w)))` with Denjoy–Wolff point `τ ∈ ∂𝔻` belongs to the angular class `C_A^2(τ)`.
-/
theorem isAngularClassAt_two_of_integrable_abs {f : ℂ → ℂ} {β : ℝ} {μ : Measure ℝ} {τ : ℂ}
    (hpar : IsUHPParabolic f) (hrep : IsRepresentedByPair f β μ)
    (hint : Integrable (fun t : ℝ ↦ |t|) μ) (hτ : ‖τ‖ = 1) :
    IsAngularClassAt (fun w ↦ cayleyFromUHP τ (f (cayleyToUHP τ w))) τ 2 := by
  have : IsFiniteMeasure μ := ((isRepresentedByPair_def f β μ).mp hrep).1
  have hf : IsUHPSelfMap f := (isUHPParabolic_iff.mp hpar).1
  set φ : ℂ → ℂ := fun w ↦ cayleyFromUHP τ (f (cayleyToUHP τ w))
  set b : ℝ := β - ∫ t : ℝ, t ∂μ
  set h : ℂ → ℂ := fun z ↦ ∫ t : ℝ, ((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z) ∂μ
  set d : ℂ → ℂ := fun w ↦ (b : ℂ) + h (cayleyToUHP τ w)
  set q : ℂ → ℂ := fun w ↦ d w * (w - τ) / (2 * I * τ)
  have hτ0 : τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ
  have h2Iτ : (2 : ℂ) * I * τ ≠ 0 := by simp [I_ne_zero, hτ0]
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
    (differentiableOn_cayleyFromUHP τ).comp
      (hf.differentiableOn.comp (differentiableOn_cayleyToUHP hτ) (cayleyToUHP_mapsTo hτ))
      (fun w hw ↦ hf.mapsTo (cayleyToUHP_mapsTo hτ hw))
  have hφ_sub : ∀ w ∈ ball (0 : ℂ) 1,
      φ w - τ = (w - τ) / (1 - q w) ∧ 1 - q w ≠ 0 := by
    intro w hw
    set z := cayleyToUHP τ w
    have hz : z ∈ UpperHalfPlane.upperHalfPlaneSet := cayleyToUHP_mapsTo hτ hw
    have hfz : f z ∈ UpperHalfPlane.upperHalfPlaneSet := hf.mapsTo hz
    have hzI : z + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hz.le
    have hfzI : f z + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hfz.le
    have hwτ : w - τ ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by
      rw [h0, mem_ball_zero_iff, hτ] at hw; exact lt_irrefl 1 hw
    have hw_sub : w - τ = -2 * I * τ / (z + I) := by
      have hw_eq : w = cayleyFromUHP τ z := (cayleyFromUHP_cayleyToUHP hτ hw).symm
      rw [hw_eq, cayleyFromUHP_def, eq_div_iff hzI]
      calc (τ * ((z - I) / (z + I)) - τ) * (z + I)
          = τ * ((z - I) / (z + I) * (z + I)) - τ * (z + I) := by ring
        _ = τ * (z - I) - τ * (z + I) := by rw [div_mul_cancel₀ _ hzI]
        _ = -2 * I * τ := by ring
    have hφ_sub' : φ w - τ = -2 * I * τ / (f z + I) := by
      have hfz_eq : cayleyFromUHP τ (f (cayleyToUHP τ w)) =
          τ * ((f z - I) / (f z + I)) := by
        rw [cayleyFromUHP_def]
      rw [show φ w = cayleyFromUHP τ (f (cayleyToUHP τ w)) from rfl, hfz_eq,
        eq_div_iff hfzI]
      calc (τ * ((f z - I) / (f z + I)) - τ) * (f z + I)
          = τ * ((f z - I) / (f z + I) * (f z + I)) - τ * (f z + I) := by ring
        _ = τ * (f z - I) - τ * (f z + I) := by rw [div_mul_cancel₀ _ hfzI]
        _ = -2 * I * τ := by ring
    have hfz_eq : f z = z + d w := by
      have hsub := sub_id_eq_shift_add_integral_of_integrable_abs hrep hint hz
      dsimp only [d, b, h, z]
      linear_combination hsub
    have hden_rel : (f z + I) * (w - τ) = -(2 * I * τ) * (1 - q w) := by
      have hzI_rel : (z + I) * (w - τ) = -(2 * I * τ) := by
        rw [hw_sub]; field_simp [hzI]
      dsimp only [q]
      rw [hfz_eq]
      have h1 : (z + d w + I) * (w - τ) = (z + I) * (w - τ) + d w * (w - τ) := by ring
      rw [h1, hzI_rel]
      field_simp [h2Iτ]
      ring
    have h1q_ne : 1 - q w ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hden_rel
      exact mul_ne_zero hfzI hwτ hden_rel
    refine ⟨?_, h1q_ne⟩
    rw [hφ_sub', div_eq_div_iff hfzI h1q_ne]
    linear_combination -hden_rel
  have hh_nt : Complex.HasNontangentialLimit (fun w ↦ h (cayleyToUHP τ w)) τ 0 :=
    hasNontangentialLimit_herglotz_remainder_zero hint hτ
  have hd_nt : ∀ M > 1, Tendsto d (𝓝[Complex.stolzRegion τ M] τ) (𝓝 (b : ℂ)) := by
    intro M hM
    have h1 := (Complex.hasNontangentialLimit_iff.mp hh_nt) M hM
    simpa [d] using tendsto_const_nhds.add h1
  have hq_nt : ∀ M > 1, Tendsto q (𝓝[Complex.stolzRegion τ M] τ) (𝓝 0) := by
    intro M hM
    have hw_sub_lim : Tendsto (fun w : ℂ ↦ w - τ) (𝓝[Complex.stolzRegion τ M] τ) (𝓝 0) := by
      have h1 : Tendsto (fun w : ℂ ↦ w - τ) (𝓝 τ) (𝓝 (τ - τ)) :=
        (continuous_id.sub continuous_const).tendsto τ
      simpa using h1.mono_left nhdsWithin_le_nhds
    simpa [q] using ((hd_nt M hM).mul hw_sub_lim).div_const (2 * I * τ)
  have hφ_nt : Complex.HasNontangentialLimit φ τ τ := by
    rw [Complex.hasNontangentialLimit_iff]
    intro M hM
    have hw_sub_lim : Tendsto (fun w : ℂ ↦ w - τ) (𝓝[Complex.stolzRegion τ M] τ) (𝓝 0) := by
      have h1 : Tendsto (fun w : ℂ ↦ w - τ) (𝓝 τ) (𝓝 (τ - τ)) :=
        (continuous_id.sub continuous_const).tendsto τ
      simpa using h1.mono_left nhdsWithin_le_nhds
    have h1q_lim : Tendsto (fun w ↦ 1 - q w) (𝓝[Complex.stolzRegion τ M] τ) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hq_nt M hM)
    have hlim : Tendsto (fun w ↦ τ + (w - τ) / (1 - q w))
        (𝓝[Complex.stolzRegion τ M] τ) (𝓝 τ) := by
      simpa using tendsto_const_nhds.add (hw_sub_lim.div h1q_lim one_ne_zero)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hsub := (hφ_sub w (Complex.stolzRegion_subset_ball τ M hw)).1
    linear_combination -hsub
  let c : Fin 2 → ℂ := ![1, (b : ℂ) / (I * τ)]
  let γ : ℂ → ℂ := fun w ↦ φ w - τ - (w - τ) - ((b : ℂ) / (2 * I * τ)) * (w - τ) ^ 2
  rw [isAngularClassAt_def]
  refine ⟨hτ, hφ_diff, hφ_nt, c, γ, ?_, ?_, ?_⟩
  · exact ((hφ_diff.sub (differentiableOn_const τ)).sub
      (differentiableOn_id.sub (differentiableOn_const τ))).sub
      ((differentiableOn_const _).mul
        ((differentiableOn_id.sub (differentiableOn_const τ)).pow 2))
  · intro z _
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_add, Nat.factorial_one,
      Nat.cast_one, div_one, pow_one, c,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, γ]
    have hIτ : I * τ ≠ 0 := mul_ne_zero I_ne_zero hτ0
    have h2nat : ((2 : ℕ).factorial : ℂ) = 2 := by norm_num
    rw [h2nat]
    field_simp [h2Iτ, hIτ]
    ring
  · rw [Complex.hasNontangentialLimit_iff]
    intro M hM
    have h1q_lim : Tendsto (fun w ↦ 1 - q w) (𝓝[Complex.stolzRegion τ M] τ) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hq_nt M hM)
    have hden_lim : Tendsto (fun w ↦ 2 * I * τ * (1 - q w))
        (𝓝[Complex.stolzRegion τ M] τ) (𝓝 (2 * I * τ)) := by
      simpa using tendsto_const_nhds.mul h1q_lim
    have hlim : Tendsto (fun w ↦ d w / (2 * I * τ * (1 - q w)) - (b : ℂ) / (2 * I * τ))
        (𝓝[Complex.stolzRegion τ M] τ) (𝓝 0) := by
      have hdiv := (hd_nt M hM).div hden_lim h2Iτ
      simpa using hdiv.sub (tendsto_const_nhds (x := (b : ℂ) / (2 * I * τ)))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hball : w ∈ ball (0 : ℂ) 1 := Complex.stolzRegion_subset_ball τ M hw
    obtain ⟨hsub, h1q⟩ := hφ_sub w hball
    have hwτ : w - τ ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by
      rw [h0, mem_ball_zero_iff, hτ] at hball; exact lt_irrefl 1 hball
    have hγ_eq : γ w = (φ w - τ) - (w - τ) - ((b : ℂ) / (2 * I * τ)) * (w - τ) ^ 2 := rfl
    rw [hγ_eq, hsub]
    dsimp only [q] at h1q ⊢
    have hden1 : 2 * I * τ - d w * (w - τ) ≠ 0 := by
      intro h0
      apply h1q
      rw [sub_eq_zero]
      have hdiv : d w * (w - τ) / (2 * I * τ) = 1 :=
        (div_eq_one_iff_eq h2Iτ).mpr (sub_eq_zero.mp h0).symm
      exact hdiv.symm
    have hrew1 : (w - τ) / (1 - d w * (w - τ) / (2 * I * τ)) - (w - τ) =
        d w * (w - τ) ^ 2 / (2 * I * τ - d w * (w - τ)) := by
      rw [div_sub' h1q, div_eq_div_iff h1q hden1]
      field_simp [h2Iτ]
      ring
    have hrew2 : d w / (2 * I * τ * (1 - d w * (w - τ) / (2 * I * τ))) =
        d w / (2 * I * τ - d w * (w - τ)) := by
      have hmul : 2 * I * τ * (1 - d w * (w - τ) / (2 * I * τ)) = 2 * I * τ - d w * (w - τ) := by
        field_simp [h2Iτ]
      rw [hmul]
    rw [hrew1, hrew2]
    have hpow2 : (w - τ) ^ 2 ≠ 0 := pow_ne_zero 2 hwτ
    rw [sub_div, mul_div_right_comm, mul_div_cancel_right₀ _ hpow2,
      mul_div_cancel_right₀ _ hpow2]

/-! ### 4. Explicit Herglotz Density for Bounded Boundary-Continuous Perturbations -/

private lemma closure_upperHalfPlaneSet_eq :
    closure UpperHalfPlane.upperHalfPlaneSet = {z : ℂ | 0 ≤ z.im} := by
  refine Subset.antisymm ?_ ?_
  · exact closure_minimal (fun z hz ↦ (le_of_lt hz : (0 : ℝ) ≤ z.im))
      (isClosed_le continuous_const Complex.continuous_im)
  · intro z hz
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ z + (((n : ℝ) + 1)⁻¹ : ℝ) * I, fun n ↦ ?_, ?_⟩
    · change 0 < (z + (((n : ℝ) + 1)⁻¹ : ℝ) * I).im
      simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
        add_zero]
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith [show 0 ≤ z.im from hz]
    · have h0 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h0C : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I) atTop (𝓝 0) := by
        simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp h0).mul tendsto_const_nhds
      simpa using tendsto_const_nhds.add h0C

private lemma circleMap_two_mul_arctan_add_pi (t : ℝ) :
    circleMap 0 1 (2 * Real.arctan t + Real.pi) = (TauCeti.boundaryCayley t : ℂ) := by
  have hsq : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have h1t : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  have hcos : Real.cos (2 * Real.arctan t + Real.pi) = (t ^ 2 - 1) / (t ^ 2 + 1) := by
    rw [Real.cos_add_pi, Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, hsq]
    field_simp [h1t]; ring
  have hsin : Real.sin (2 * Real.arctan t + Real.pi) = -(2 * t) / (t ^ 2 + 1) := by
    rw [Real.sin_add_pi, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hmul : t / √(1 + t ^ 2) * (1 / √(1 + t ^ 2)) = t / (1 + t ^ 2) := by
      rw [div_mul_div_comm, mul_one, ← sq, hsq]
    rw [mul_assoc, hmul]
    field_simp [h1t]; ring
  rw [circleMap, zero_add, Complex.ofReal_one, one_mul, TauCeti.coe_boundaryCayley]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, hcos, TauCeti.boundaryCayley_re]
  · rw [Complex.exp_ofReal_mul_I_im, hsin, TauCeti.boundaryCayley_im]

private lemma circleMap_ne_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    circleMap 0 1 θ ≠ 1 := by
  rw [circleMap, zero_add, Complex.ofReal_one, one_mul]
  intro h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  have hmul : (θ : ℂ) = (n : ℂ) * (2 * Real.pi : ℂ) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    calc (θ : ℂ) * I = (n : ℂ) * (2 * Real.pi * I) := hn
      _ = (n : ℂ) * (2 * Real.pi : ℂ) * I := by ring
  have hreal : θ = (n : ℝ) * (2 * Real.pi) := by
    have := congrArg re hmul
    simpa using this
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hn0 : (0 : ℝ) < (n : ℝ) := by nlinarith [hθ.1]
  have hn1 : (n : ℝ) < 1 := by nlinarith [hθ.2]
  have hn0' : (0 : ℤ) < n := by exact_mod_cast hn0
  have hn1' : n < 1 := by exact_mod_cast hn1
  omega

private lemma image_two_mul_arctan_add_pi :
    (fun t : ℝ ↦ 2 * Real.arctan t + Real.pi) '' univ = Ioo 0 (2 * Real.pi) := by
  ext θ
  simp only [mem_image, mem_univ, true_and, mem_Ioo]
  constructor
  · rintro ⟨t, rfl⟩
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have h2 := Real.arctan_lt_pi_div_two t
    constructor <;> linarith
  · rintro ⟨h0, h2pi⟩
    refine ⟨Real.tan ((θ - Real.pi) / 2), ?_⟩
    rw [Real.arctan_tan (by linarith) (by linarith)]
    ring

/-- If `f : ℍ → ℍ` is represented by `(β, μ)` and `h(z) = f(z) - z` is continuous on `closure ℍ`,
bounded on `ℍ`, and satisfies `Im(h(z)) ≥ 0` on `ℍ`, then `μ` is absolutely continuous with
respect to Lebesgue measure with explicit density `(1 / π) * Im(f(t) - t) / (1 + t^2)`. -/
theorem herglotz_measure_eq_withDensity_of_bounded_continuousOn
    {f : ℂ → ℂ} {β : ℝ} {μ : Measure ℝ}
    (hf : IsUHPSelfMap f) (hrep : IsRepresentedByPair f β μ)
    (hcont : ContinuousOn (fun z ↦ f z - z) (closure UpperHalfPlane.upperHalfPlaneSet))
    (hbdd : ∃ M : ℝ, ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ‖f z - z‖ ≤ M)
    (him : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (f z - z).im) :
    μ = volume.withDensity
        (fun t : ℝ ↦ ENNReal.ofReal ((f (t : ℂ) - (t : ℂ)).im / (Real.pi * (1 + t ^ 2)))) ∧
      μ ≪ volume := by
  set h : ℂ → ℂ := fun z ↦ f z - z
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := (norm_nonneg (h I)).trans (hM I (by simp))
  have hcl_im : ∀ z ∈ closure UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (h z).im := by
    intro z hz
    have hclosed : IsClosed {w : ℂ | w ∈ closure UpperHalfPlane.upperHalfPlaneSet ∧ 0 ≤ (h w).im} :=
      (Complex.continuous_im.comp_continuousOn hcont).preimage_isClosed_of_isClosed
        isClosed_closure isClosed_Ici
    have hmem : z ∈ {w : ℂ | w ∈ closure UpperHalfPlane.upperHalfPlaneSet ∧ 0 ≤ (h w).im} := by
      have hinc : UpperHalfPlane.upperHalfPlaneSet ⊆
          {w : ℂ | w ∈ closure UpperHalfPlane.upperHalfPlaneSet ∧ 0 ≤ (h w).im} :=
        fun w hw ↦ ⟨subset_closure hw, him w hw⟩
      exact closure_minimal hinc hclosed hz
    exact hmem.2
  have hcl_norm : ∀ z ∈ closure UpperHalfPlane.upperHalfPlaneSet, ‖h z‖ ≤ M := by
    intro z hz
    have hclosed : IsClosed {w : ℂ | w ∈ closure UpperHalfPlane.upperHalfPlaneSet ∧ ‖h w‖ ≤ M} :=
      (continuous_norm.comp_continuousOn hcont).preimage_isClosed_of_isClosed
        isClosed_closure isClosed_Iic
    have hmem : z ∈ {w : ℂ | w ∈ closure UpperHalfPlane.upperHalfPlaneSet ∧ ‖h w‖ ≤ M} := by
      have hinc : UpperHalfPlane.upperHalfPlaneSet ⊆
          {w : ℂ | w ∈ closure UpperHalfPlane.upperHalfPlaneSet ∧ ‖h w‖ ≤ M} :=
        fun w hw ↦ ⟨subset_closure hw, hM w hw⟩
      exact closure_minimal hinc hclosed hz
    exact hmem.2
  have ht_cl : ∀ t : ℝ, (t : ℂ) ∈ closure UpperHalfPlane.upperHalfPlaneSet := by
    intro t; rw [closure_upperHalfPlaneSet_eq]; simp
  set F : ℂ → ℂ := fun w ↦ -I * h (cayleyToUHP 1 w)
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) :=
    (differentiableOn_const (-I)).mul
      ((hf.differentiableOn.sub differentiableOn_id).comp
        (differentiableOn_cayleyToUHP h1) (cayleyToUHP_mapsTo h1))
  have hS_maps_cl : MapsTo (cayleyToUHP 1) (closedBall (0 : ℂ) 1 \ {1})
      (closure UpperHalfPlane.upperHalfPlaneSet) := by
    intro w hw
    rw [closure_upperHalfPlaneSet_eq, cayleyToUHP_def]
    exact TauCeti.bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff.mapsTo hw
  have hS_cont_cl : ContinuousOn (cayleyToUHP 1) (closedBall (0 : ℂ) 1 \ {1}) := by
    refine ContinuousOn.congr (f := fun w : ℂ ↦ I * (1 + w) / (1 - w)) ?_
      (fun w _ ↦ cayleyToUHP_def 1 w)
    refine ((continuousOn_const.mul (continuousOn_const.add continuousOn_id)).div
      (continuousOn_const.sub continuousOn_id)) fun w hw h0 ↦ ?_
    exact hw.2 (sub_eq_zero.mp h0).symm
  have hF_cont_cl : ContinuousOn F (closedBall (0 : ℂ) 1 \ {1}) :=
    continuousOn_const.mul (hcont.comp hS_cont_cl hS_maps_cl)
  have hF_re : ∀ w : ℂ, (F w).re = (h (cayleyToUHP 1 w)).im := fun w ↦ by
    simp [F]
  have hF_im : ∀ w : ℂ, (F w).im = -(h (cayleyToUHP 1 w)).re := fun w ↦ by
    simp [F]
  have hF_rep : ∀ w ∈ ball (0 : ℂ) 1,
      F w = ((2 * Real.pi)⁻¹ •
        ∫ θ in Ioo 0 (2 * Real.pi),
          herglotzRieszKernel 0 w (circleMap 0 1 θ) •
            ((h (cayleyToUHP 1 (circleMap 0 1 θ))).im : ℂ)) +
        (F 0).im * I := by
    intro w hw
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hFr_eq : ∀ᶠ r : ℝ in 𝓝[<] 1,
        F ((r : ℂ) * w) =
          ((2 * Real.pi)⁻¹ •
            ∫ θ in Ioo 0 (2 * Real.pi),
              herglotzRieszKernel 0 w (circleMap 0 1 θ) •
                ((F ((r : ℂ) * circleMap 0 1 θ)).re : ℂ)) +
            (F 0).im * I := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
      let Fr : ℂ → ℂ := fun u ↦ F ((r : ℂ) * u)
      have hmaps_cl : MapsTo (fun u : ℂ ↦ (r : ℂ) * u) (closure (ball (0 : ℂ) 1))
          (ball (0 : ℂ) 1) := by
        intro u hu
        rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff] at hu
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact (mul_le_of_le_one_right hr0.le hu).trans_lt hr1
      have hFr_dc : DiffContOnCl ℂ Fr (ball (0 : ℂ) 1) :=
        ⟨hF_diff.comp ((differentiableOn_const (r : ℂ)).mul differentiableOn_id)
            (fun u hu ↦ hmaps_cl (subset_closure hu)),
          hF_diff.continuousOn.comp
            (continuousOn_const.mul continuousOn_id) hmaps_cl⟩
      have havg := hFr_dc.circleAverage_herglotzRieszKernel_smul_re_add hw
      rw [Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity),
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at havg
      simpa [Fr] using havg.symm
    have hlhs : Tendsto (fun r : ℝ ↦ F ((r : ℂ) * w)) (𝓝[<] 1) (𝓝 (F w)) := by
      have hcont_at : ContinuousAt F w :=
        hF_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hw)
      have hmul : Tendsto (fun r : ℝ ↦ (r : ℂ) * w) (𝓝[<] 1) (𝓝 w) := by
        have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * w) (𝓝 1) (𝓝 ((1 : ℂ) * w)) :=
          (Complex.continuous_ofReal.mul continuous_const).tendsto 1
        simpa using h1.mono_left nhdsWithin_le_nhds
      exact hcont_at.tendsto.comp hmul
    have hint_lim : Tendsto (fun r : ℝ ↦
        ∫ θ in Ioo 0 (2 * Real.pi),
          herglotzRieszKernel 0 w (circleMap 0 1 θ) •
            ((F ((r : ℂ) * circleMap 0 1 θ)).re : ℂ))
        (𝓝[<] 1)
        (𝓝 (∫ θ in Ioo 0 (2 * Real.pi),
          herglotzRieszKernel 0 w (circleMap 0 1 θ) •
            ((h (cayleyToUHP 1 (circleMap 0 1 θ))).im : ℂ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun _ : ℝ ↦ ((1 + ‖w‖) / (1 - ‖w‖)) * M) ?_ ?_ (integrable_const _) ?_
      · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
        have hcont_r : Continuous (fun θ : ℝ ↦
            herglotzRieszKernel 0 w (circleMap 0 1 θ) •
              ((F ((r : ℂ) * circleMap 0 1 θ)).re : ℂ)) := by
          have hk : Continuous (fun θ : ℝ ↦ herglotzRieszKernel 0 w (circleMap 0 1 θ)) := by
            simp_rw [herglotzRieszKernel_def, sub_zero]
            refine Continuous.div ((continuous_circleMap 0 1).add continuous_const)
              ((continuous_circleMap 0 1).sub continuous_const) fun θ h0 ↦ ?_
            have hnorm : ‖circleMap 0 1 θ‖ = 1 := by simp [circleMap]
            rw [sub_eq_zero.mp h0] at hnorm
            linarith
          have hFr_c : Continuous (fun θ : ℝ ↦ F ((r : ℂ) * circleMap 0 1 θ)) := by
            refine hF_diff.continuousOn.comp_continuous
              (continuous_const.mul (continuous_circleMap 0 1)) fun θ ↦ ?_
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
              norm_circleMap_zero, abs_one, mul_one]
            exact hr1
          exact hk.smul (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hFr_c))
        exact hcont_r.aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
        refine ae_of_all _ fun θ ↦ ?_
        set ζ := circleMap 0 1 θ
        have hζ1 : ‖ζ‖ = 1 := by simp [ζ, circleMap]
        have hker_le : ‖herglotzRieszKernel 0 w ζ‖ ≤ (1 + ‖w‖) / (1 - ‖w‖) := by
          rw [herglotzRieszKernel_def, sub_zero, sub_zero, norm_div]
          have hnum : ‖ζ + w‖ ≤ 1 + ‖w‖ := by
            calc ‖ζ + w‖ ≤ ‖ζ‖ + ‖w‖ := norm_add_le ζ w
              _ = 1 + ‖w‖ := by rw [hζ1]
          have hden : 1 - ‖w‖ ≤ ‖ζ - w‖ := by
            have := norm_sub_norm_le ζ w
            rwa [hζ1] at this
          exact div_le_div₀ (by positivity) hnum (sub_pos.mpr hw_lt) hden
        have hrζ_ball : (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hζ1,
            mul_one]
          exact hr1
        have hre_le : ‖((F ((r : ℂ) * ζ)).re : ℂ)‖ ≤ M := by
          rw [Complex.norm_real, Real.norm_eq_abs, hF_re]
          exact (abs_im_le_norm _).trans (hM _ (cayleyToUHP_mapsTo h1 hrζ_ball))
        rw [smul_eq_mul, norm_mul]
        exact mul_le_mul hker_le hre_le (norm_nonneg _) (div_nonneg (by positivity)
          (sub_pos.mpr hw_lt).le)
      · rw [ae_restrict_iff' measurableSet_Ioo]
        refine ae_of_all _ fun θ hθ ↦ ?_
        set ζ := circleMap 0 1 θ
        have hζ_mem : ζ ∈ closedBall (0 : ℂ) 1 \ {1} :=
          ⟨by rw [mem_closedBall_zero_iff]; simp [ζ, circleMap],
            circleMap_ne_one_of_mem_Ioo hθ⟩
        have hmaps_r : ∀ᶠ r : ℝ in 𝓝[<] 1, (r : ℂ) * ζ ∈ closedBall (0 : ℂ) 1 \ {1} := by
          filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
          refine ⟨?_, ?_⟩
          · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
            simp only [ζ, norm_circleMap_zero, abs_one, mul_one]; exact hr1.le
          · intro h1eq
            have hnorm := congrArg norm h1eq
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_one] at hnorm
            simp only [ζ, norm_circleMap_zero, abs_one, mul_one] at hnorm
            linarith
        have hmul_lim : Tendsto (fun r : ℝ ↦ (r : ℂ) * ζ) (𝓝[<] 1)
            (𝓝[closedBall (0 : ℂ) 1 \ {1}] ζ) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, hmaps_r⟩
          have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * ζ) (𝓝 1) (𝓝 ((1 : ℂ) * ζ)) :=
            (Complex.continuous_ofReal.mul continuous_const).tendsto 1
          simpa using h1.mono_left nhdsWithin_le_nhds
        have hF_lim : Tendsto (fun r : ℝ ↦ F ((r : ℂ) * ζ)) (𝓝[<] 1) (𝓝 (F ζ)) :=
          (hF_cont_cl ζ hζ_mem).tendsto.comp hmul_lim
        have hre_lim : Tendsto (fun r : ℝ ↦ ((F ((r : ℂ) * ζ)).re : ℂ)) (𝓝[<] 1)
            (𝓝 ((h (cayleyToUHP 1 ζ)).im : ℂ)) := by
          rw [← hF_re ζ]
          exact (Complex.continuous_ofReal.comp Complex.continuous_re).tendsto (F ζ) |>.comp hF_lim
        exact tendsto_const_nhds.smul hre_lim
    have hrhs : Tendsto (fun r : ℝ ↦
        ((2 * Real.pi)⁻¹ •
          ∫ θ in Ioo 0 (2 * Real.pi),
            herglotzRieszKernel 0 w (circleMap 0 1 θ) •
              ((F ((r : ℂ) * circleMap 0 1 θ)).re : ℂ)) +
          (F 0).im * I)
        (𝓝[<] 1)
        (𝓝 (((2 * Real.pi)⁻¹ •
          ∫ θ in Ioo 0 (2 * Real.pi),
            herglotzRieszKernel 0 w (circleMap 0 1 θ) •
              ((h (cayleyToUHP 1 (circleMap 0 1 θ))).im : ℂ)) +
          (F 0).im * I)) :=
      ((tendsto_const_nhds (x := (2 * Real.pi)⁻¹)).smul hint_lim).add
        (tendsto_const_nhds (x := (F 0).im * I))
    exact tendsto_nhds_unique (hlhs.congr' hFr_eq) hrhs
  let g : ℝ → ℝ := fun t ↦ (h (t : ℂ)).im / (Real.pi * (1 + t ^ 2))
  let μ_ac : Measure ℝ := volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal (g t))
  have hg_cont : Continuous g := by
    have hh_real : Continuous (fun t : ℝ ↦ (h (t : ℂ)).im) :=
      (Complex.continuous_im.comp_continuousOn hcont).comp_continuous
        Complex.continuous_ofReal ht_cl
    exact hh_real.div (by fun_prop) (fun t ↦ by positivity)
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun t ↦
    div_nonneg (hcl_im (t : ℂ) (ht_cl t)) (by positivity)
  have hg_int : Integrable g volume := by
    have hdom : Integrable (fun t : ℝ ↦ (M / Real.pi) * (1 + t ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul (M / Real.pi)
    refine hdom.mono' hg_cont.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nonneg t)]
    have him_le : (h (t : ℂ)).im ≤ M :=
      (le_abs_self _).trans ((abs_im_le_norm _).trans (hcl_norm (t : ℂ) (ht_cl t)))
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1t_ne : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    calc (h (t : ℂ)).im / (Real.pi * (1 + t ^ 2))
        ≤ M / (Real.pi * (1 + t ^ 2)) := div_le_div_of_nonneg_right him_le (by positivity)
      _ = (M / Real.pi) * (1 + t ^ 2)⁻¹ := by field_simp [hpi_ne, h1t_ne]
  have hμ_ac_fin : IsFiniteMeasure μ_ac := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hg_int.lintegral_lt_top
  have hf_rep_ac : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      f z = herglotzGeneralExpr 1 (h I).re μ_ac z := by
    intro z hz
    let w : ℂ := (z - I) / (z + I)
    have hw : w ∈ ball (0 : ℂ) 1 := TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hz
    have hSw : cayleyToUHP 1 w = z := by
      rw [cayleyToUHP_def]
      exact TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
        (TauCeti.add_I_ne_zero_of_im_nonneg hz.le)
    have hFw := hF_rep w hw
    have hcov : ∫ θ in Ioo 0 (2 * Real.pi),
          herglotzRieszKernel 0 w (circleMap 0 1 θ) •
            ((h (cayleyToUHP 1 (circleMap 0 1 θ))).im : ℂ) =
        ∫ t : ℝ, (2 / (1 + t ^ 2) : ℝ) •
          (herglotzRieszKernel 0 w (TauCeti.boundaryCayley t : ℂ) • ((h (t : ℂ)).im : ℂ)) := by
      rw [← image_two_mul_arctan_add_pi]
      have hderiv : ∀ t ∈ (univ : Set ℝ),
          HasDerivWithinAt (fun x : ℝ ↦ 2 * Real.arctan x + Real.pi)
            (2 / (1 + t ^ 2)) univ t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.arctan x + Real.pi) (2 * (1 + t ^ 2)⁻¹) t := by
          simpa using ((Real.hasDerivAt_arctan t).const_mul 2).add_const Real.pi
        have h2 : (2 : ℝ) * (1 + t ^ 2)⁻¹ = 2 / (1 + t ^ 2) := by ring
        rw [← h2]
        exact h1.hasDerivWithinAt
      have hinj : InjOn (fun x : ℝ ↦ 2 * Real.arctan x + Real.pi) univ := by
        intro x _ y _ hxy
        exact Real.arctan_injective (by linarith)
      rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj,
        Measure.restrict_univ]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only
      have hpos : (0 : ℝ) < 2 / (1 + t ^ 2) := by positivity
      rw [abs_of_pos hpos, circleMap_two_mul_arctan_add_pi t]
      have hSt : cayleyToUHP 1 (TauCeti.boundaryCayley t : ℂ) = (t : ℂ) := by
        rw [cayleyToUHP_def, TauCeti.coe_boundaryCayley]
        exact TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
          (TauCeti.add_I_ne_zero_of_im_nonneg (by simp))
      rw [hSt]
    have hFw' : F w = ((2 * Real.pi)⁻¹ •
        (∫ t : ℝ, (2 / (1 + t ^ 2) : ℝ) •
          (herglotzRieszKernel 0 w (TauCeti.boundaryCayley t : ℂ) • ((h (t : ℂ)).im : ℂ)))) +
        (F 0).im * I := by
      rw [← hcov]
      exact hFw
    have hIFw := congrArg (I * ·) hFw'
    have hIF_lhs : I * F w = h z := by
      dsimp only [F]
      rw [hSw, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
    have hF0_term : I * ((F 0).im * I) = ((h I).re : ℂ) := by
      have hS0 : cayleyToUHP 1 0 = I := by simp [cayleyToUHP_def]
      rw [hF_im, hS0]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    have hmul_int : I * ((2 * Real.pi)⁻¹ •
        ∫ t : ℝ, (2 / (1 + t ^ 2) : ℝ) •
          (herglotzRieszKernel 0 w (TauCeti.boundaryCayley t : ℂ) • ((h (t : ℂ)).im : ℂ))) =
        ∫ t : ℝ, g t • TauCeti.nevanlinnaKernel z t := by
      rw [mul_smul_comm, ← integral_const_mul, ← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only
      have hker := TauCeti.I_mul_herglotzKernel_cayley z t hz
      have hhrk : herglotzRieszKernel 0 w (TauCeti.boundaryCayley t : ℂ) =
          ((TauCeti.boundaryCayley t : ℂ) + w) / ((TauCeti.boundaryCayley t : ℂ) - w) := by
        simp [herglotzRieszKernel_def]
      rw [hhrk]
      simp only [Complex.real_smul, smul_eq_mul]
      push_cast
      have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h1t0 : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (by positivity : (1 : ℝ) + t ^ 2 ≠ 0)
      have hmul_ker : ((2 * Real.pi : ℂ)⁻¹ *
          (I * ((2 / (1 + (t : ℂ) ^ 2)) *
            (((TauCeti.boundaryCayley t : ℂ) + w) / ((TauCeti.boundaryCayley t : ℂ) - w) *
              ((h (t : ℂ)).im : ℂ))))) =
          ((h (t : ℂ)).im / (Real.pi * (1 + t ^ 2)) : ℂ) *
            (I * (((TauCeti.boundaryCayley t : ℂ) + w) /
              ((TauCeti.boundaryCayley t : ℂ) - w))) := by
        field_simp [hpi0, h1t0]
      rw [hmul_ker, hker]
      simp [g]
    rw [hIF_lhs, mul_add, hF0_term, hmul_int] at hIFw
    have hwith : (∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ_ac) =
        ∫ t : ℝ, g t • TauCeti.nevanlinnaKernel z t := by
      rw [integral_withDensity_eq_integral_toReal_smul (hg_cont.measurable.ennreal_ofReal)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hg_nonneg t)]
    rw [herglotzGeneralExpr_def, hwith]
    have hfz : f z = z + h z := by dsimp only [h]; ring
    rw [hfz, hIFw]
    simp only [Complex.ofReal_one]
    ring
  obtain ⟨triple, _, huniq⟩ := existsUnique_herglotz_representation hf
  rcases (isRepresentedByPair_def f β μ).mp hrep with ⟨hfin, hfz⟩
  have heq₁ : ((1 : ℝ), β, μ) = triple := huniq (1, β, μ) ⟨zero_le_one, hfin, hfz⟩
  have heq₂ : ((1 : ℝ), (h I).re, μ_ac) = triple :=
    huniq (1, (h I).re, μ_ac) ⟨zero_le_one, hμ_ac_fin, hf_rep_ac⟩
  have hμ_eq : μ = μ_ac := congrArg (fun x : ℝ × ℝ × Measure ℝ ↦ x.2.2) (heq₁.trans heq₂.symm)
  exact ⟨hμ_eq, hμ_eq ▸ withDensity_absolutelyContinuous volume _⟩

end Papers.arxiv_2411_11975
