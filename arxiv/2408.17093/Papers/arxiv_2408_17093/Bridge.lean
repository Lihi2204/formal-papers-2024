module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladan Jaguzović, "On Hollenbeck-Verbitsky
   conjecture for $4/3 < p < 2$ and reverse Riesz-type inequalities for $2<p<4$",
   arXiv:2408.17093, https://arxiv.org/abs/2408.17093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.TorusRieszProjection
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.PowerAngle
public import Papers.arxiv_2408_17093.TwoVarReduction

import TauCeti.MeasureTheory.Integral.Circle.Haar
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Analytic Bridge for Direct and Reverse Riesz-Type Inequalities (`arxiv:2408.17093`)

Connects the two-variable polar reduction theorems of `TwoVarReduction` to the `L^p` Riesz and
co-Riesz projections on `AddCircle (1 : ℝ)` (`AddCircle.rieszProjection`,
`AddCircle.coRieszProjection`) via:

1. Pointwise polar reduction of the Hollenbeck–Verbitsky inequalities for `(z, w) ∈ ℂ × ℂ` to
   `hvPhi` and `hvF`.
2. Holomorphic polynomial extensions on the closed unit disc and subharmonic circle-average
   integration for `Complex.powerAngleKernel` (`4/3 < p < 2` and `2 < p < 4`).
3. Continuity of the `s₀`-power-mean functional via `PiLp`, density of trigonometric polynomials
   (`AddCircle.span_fourierLp_closure_eq_top`), and monotonicity in `s > 0` (`powerMeanTwo_mono`).

## Main declarations

* `Papers.arxiv_2408_17093.rieszPlus`, `Papers.arxiv_2408_17093.rieszMinus`: `L^p(𝕋)` Riesz
  and co-Riesz projections for `1 < p < ∞` without `[Fact (1 ≤ ENNReal.ofReal p)]` binders.
* `Papers.arxiv_2408_17093.pointwise_direct_riesz_ineq`,
  `Papers.arxiv_2408_17093.pointwise_reverse_riesz_ineq`: pointwise complex inequalities.
* `Papers.arxiv_2408_17093.memLp_powerMeanTwo_riesz`,
  `Papers.arxiv_2408_17093.memLp_rpow_add_rpow_riesz`: `L^p` membership of power means.
* `Papers.arxiv_2408_17093.direct_riesz_powerMean_of_hvF_nonneg`,
  `Papers.arxiv_2408_17093.direct_riesz_of_hvF_nonneg`: conditional direct Riesz inequalities
  for `4/3 < p < 2` and `0 < s ≤ rieszConjExp p`.
* `Papers.arxiv_2408_17093.reverse_riesz_powerMean_of_hvF_nonpos`,
  `Papers.arxiv_2408_17093.reverse_riesz_of_hvF_nonpos`: conditional reverse Riesz
  inequalities for `2 < p < 4` and `rieszConjExp p ≤ s`.

## Source correspondence

Corresponds to
`Riesz-inequalities-and-reverse-Riesz-inequalities.tex`
(as retrieved, `arXiv:2408.17093`), Section 2 (L150–167) and Section 3 (L568–579), under standard
Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_17093

open Complex Filter Finset MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

private abbrev μT : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle (T := 1)

private lemma one_le_ofReal_of_one_lt {p : ℝ} (hp : 1 < p) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hp.le

private lemma one_lt_ofReal_of_one_lt {p : ℝ} (hp : 1 < p) : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hp

/-! ### Riesz and Co-Riesz Projections on `Lᵖ(𝕋)` (`1 < p < ∞`) -/

/-- The Riesz projection `P₊` on `Lᵖ(𝕋)` (`1 < p < ∞`) without a `Fact` typeclass binder. -/
def rieszPlus (p : ℝ) (hp : 1 < p) :
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
    Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1)) :=
  @AddCircle.rieszProjection (ENNReal.ofReal p) ⟨by simpa using hp.le⟩
    (by simpa using hp) ENNReal.ofReal_ne_top

/-- The co-Riesz projection `P₋ = I - P₊` on `Lᵖ(𝕋)` (`1 < p < ∞`) without a `Fact`
typeclass binder. -/
def rieszMinus (p : ℝ) (hp : 1 < p) :
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
    Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1)) :=
  @AddCircle.coRieszProjection (ENNReal.ofReal p) ⟨by simpa using hp.le⟩
    (by simpa using hp) ENNReal.ofReal_ne_top

/-- Definitional identification of `rieszPlus` with `AddCircle.rieszProjection`. -/
theorem rieszPlus_eq_rieszProjection (p : ℝ) (hp : 1 < p) :
    rieszPlus p hp =
      @AddCircle.rieszProjection (ENNReal.ofReal p) ⟨by simpa using hp.le⟩
        (by simpa using hp) ENNReal.ofReal_ne_top := by
  rw [rieszPlus]

/-- Definitional identification of `rieszMinus` with `AddCircle.coRieszProjection`. -/
theorem rieszMinus_eq_coRieszProjection (p : ℝ) (hp : 1 < p) :
    rieszMinus p hp =
      @AddCircle.coRieszProjection (ENNReal.ofReal p) ⟨by simpa using hp.le⟩
        (by simpa using hp) ENNReal.ofReal_ne_top := by
  rw [rieszMinus]

/-- Pointwise evaluation `rieszMinus p hp f = f - rieszPlus p hp f`. -/
@[simp]
theorem rieszMinus_apply (p : ℝ) (hp : 1 < p)
    (f : Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))) :
    rieszMinus p hp f = f - rieszPlus p hp f := by
  rw [rieszMinus_eq_coRieszProjection, rieszPlus_eq_rieszProjection]
  exact @AddCircle.coRieszProjection_apply (ENNReal.ofReal p) ⟨one_le_ofReal_of_one_lt hp⟩
    (one_lt_ofReal_of_one_lt hp) ENNReal.ofReal_ne_top f

/-- Decomposition `P₊ f + P₋ f = f` in `Lᵖ(𝕋)`. -/
theorem rieszPlus_add_rieszMinus (p : ℝ) (hp : 1 < p)
    (f : Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))) :
    rieszPlus p hp f + rieszMinus p hp f = f := by
  rw [rieszMinus_apply, add_sub_cancel]

/-- Action of `rieszPlus` on Fourier modes. -/
@[simp]
theorem rieszPlus_fourierLp (p : ℝ) (hp : 1 < p) (n : ℤ) :
    rieszPlus p hp (@fourierLp 1 _ (ENNReal.ofReal p) ⟨by simpa using hp.le⟩ n) =
      if 0 ≤ n then @fourierLp 1 _ (ENNReal.ofReal p) ⟨by simpa using hp.le⟩ n else 0 :=
  @AddCircle.rieszProjection_fourierLp (ENNReal.ofReal p) ⟨one_le_ofReal_of_one_lt hp⟩
    (one_lt_ofReal_of_one_lt hp) ENNReal.ofReal_ne_top n

/-- Action of `rieszMinus` on Fourier modes. -/
theorem rieszMinus_fourierLp (p : ℝ) (hp : 1 < p) (n : ℤ) :
    rieszMinus p hp (@fourierLp 1 _ (ENNReal.ofReal p) ⟨by simpa using hp.le⟩ n) =
      if n < 0 then @fourierLp 1 _ (ENNReal.ofReal p) ⟨by simpa using hp.le⟩ n else 0 :=
  @AddCircle.coRieszProjection_fourierLp (ENNReal.ofReal p) ⟨one_le_ofReal_of_one_lt hp⟩
    (one_lt_ofReal_of_one_lt hp) ENNReal.ofReal_ne_top n

/-! ### Pointwise Polar Reduction on `ℂ × ℂ` -/

private lemma norm_add_star_sq (z w : ℂ) :
    ‖z + star w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (z * w).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    RCLike.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma norm_add_star_comm (z w : ℂ) : ‖z + star w‖ = ‖w + star z‖ := by
  calc ‖z + star w‖ = ‖star (z + star w)‖ := (norm_star _).symm
    _ = ‖w + star z‖ := by simp only [star_add, star_star, add_comm]

private lemma pointwise_hv_eq_rpow_mul_hvPhi {p s : ℝ} (hs : 0 < s)
    {z w : ℂ} (hz : z ≠ 0) :
    -(((‖z‖ ^ s + ‖w‖ ^ s) / 2) ^ (p / s)) +
        ‖z + star w‖ ^ p / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
        Real.tan (Real.pi / (2 * p)) * Complex.powerAngleKernel (p / 2) (z * w) =
      ‖z‖ ^ p * hvPhi (‖w‖ / ‖z‖) (Complex.arg (z * w)) p s := by
  set r : ℝ := ‖w‖ / ‖z‖
  set t : ℝ := Complex.arg (z * w)
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hr0 : 0 ≤ r := div_nonneg (norm_nonneg w) hz_pos.le
  have hw_eq : ‖w‖ = ‖z‖ * r := by
    dsimp [r]; rw [mul_div_cancel₀ _ hz_pos.ne']
  have hterm1 : ((‖z‖ ^ s + ‖w‖ ^ s) / 2) ^ (p / s) =
      ‖z‖ ^ p * ((1 + r ^ s) / 2) ^ (p / s) := by
    have hnum : (‖z‖ ^ s + ‖w‖ ^ s) / 2 = ‖z‖ ^ s * ((1 + r ^ s) / 2) := by
      rw [hw_eq, Real.mul_rpow hz_pos.le hr0]; ring
    rw [hnum, Real.mul_rpow (Real.rpow_nonneg hz_pos.le s) (by positivity),
      ← Real.rpow_mul hz_pos.le, mul_div_cancel₀ _ hs.ne']
  have hQ_nn : 0 ≤ 1 + r ^ 2 + 2 * r * Real.cos t := by
    nlinarith [sq_nonneg (1 - r), Real.neg_one_le_cos t]
  have hnorm_sq : ‖z + star w‖ ^ 2 = ‖z‖ ^ 2 * (1 + r ^ 2 + 2 * r * Real.cos t) := by
    rw [norm_add_star_sq, ← Complex.norm_mul_cos_arg (z * w), norm_mul, hw_eq]
    dsimp [t]; ring
  have hterm2 : ‖z + star w‖ ^ p =
      ‖z‖ ^ p * (1 + r ^ 2 + 2 * r * Real.cos t) ^ (p / 2) := by
    have hsq : ‖z + star w‖ ^ p = (‖z + star w‖ ^ 2) ^ (p / 2) := by
      rw [← Real.rpow_natCast ‖z + star w‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    have hzsq : (‖z‖ ^ 2) ^ (p / 2) = ‖z‖ ^ p := by
      rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hz_pos.le]
      congr 1; ring
    rw [hsq, hnorm_sq, Real.mul_rpow (sq_nonneg ‖z‖) hQ_nn, hzsq]
  have hterm3 : Complex.powerAngleKernel (p / 2) (z * w) =
      ‖z‖ ^ p * r ^ (p / 2) * Real.cos (t * p / 2) := by
    rw [Complex.powerAngleKernel_def, norm_mul, hw_eq]
    have hpow : (‖z‖ * (‖z‖ * r)) ^ (p / 2) = ‖z‖ ^ p * r ^ (p / 2) := by
      have hz2 : (‖z‖ ^ 2) ^ (p / 2) = ‖z‖ ^ p := by
        rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hz_pos.le]
        congr 1; ring
      rw [show ‖z‖ * (‖z‖ * r) = ‖z‖ ^ 2 * r by ring,
        Real.mul_rpow (sq_nonneg ‖z‖) hr0, hz2]
    rw [hpow]; dsimp [t]; ring_nf
  rw [hterm1, hterm2, hterm3, hvPhi_apply]; ring

/-- Pointwise Hollenbeck–Verbitsky polar inequality for `4 / 3 < p < 2` assuming `hvF ≥ 0`. -/
theorem pointwise_direct_riesz_ineq {p : ℝ} (hp1 : 4 / 3 < p) (hp2 : p < 2)
    (hF : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ hvF r p (rieszConjExp p)) (z w : ℂ) :
    0 ≤ -(((‖z‖ ^ rieszConjExp p + ‖w‖ ^ rieszConjExp p) / 2) ^ (p / rieszConjExp p)) +
        ‖z + star w‖ ^ p / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
        Real.tan (Real.pi / (2 * p)) * Complex.powerAngleKernel (p / 2) (z * w) := by
  set s := rieszConjExp p
  have hp0 : 0 < p := by linarith
  have hs0 : 0 < s := by linarith [rieszConjExp_mem_Ioo_two_four hp1 hp2]
  have haux : ∀ u v : ℂ, ‖v‖ ≤ ‖u‖ →
      0 ≤ -(((‖u‖ ^ s + ‖v‖ ^ s) / 2) ^ (p / s)) +
        ‖u + star v‖ ^ p / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
        Real.tan (Real.pi / (2 * p)) * Complex.powerAngleKernel (p / 2) (u * v) := by
    intro u v hvu
    rcases eq_or_ne u 0 with rfl | hu
    · have hv0 : v = 0 := norm_eq_zero.mp (le_antisymm (by simpa using hvu) (norm_nonneg v))
      subst hv0
      have hps : p / s ≠ 0 := by positivity
      simp [Real.zero_rpow hp0.ne', Real.zero_rpow hs0.ne', Real.zero_rpow hps,
        Complex.powerAngleKernel_zero (by positivity : 0 < p / 2)]
    · rw [pointwise_hv_eq_rpow_mul_hvPhi hs0 hu]
      have hmem_r : ‖v‖ / ‖u‖ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (norm_nonneg v) (norm_nonneg u),
          (div_le_one (norm_pos_iff.mpr hu)).mpr hvu⟩
      have hmem_t : Complex.arg (u * v) ∈ Set.Icc (-Real.pi) Real.pi :=
        ⟨(Complex.arg_mem_Ioc _).1.le, (Complex.arg_mem_Ioc _).2⟩
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg u) p)
        (hvPhi_nonneg_of_hvF_nonneg hp1 hp2 hF _ hmem_r _ hmem_t)
  rcases le_total ‖w‖ ‖z‖ with hwz | hzw
  · exact haux z w hwz
  · simpa only [add_comm (‖z‖ ^ s), mul_comm z w, norm_add_star_comm z w] using haux w z hzw

/-- Pointwise reverse Hollenbeck–Verbitsky polar inequality for `2 < p < 4` assuming `hvF ≤ 0`. -/
theorem pointwise_reverse_riesz_ineq {p : ℝ} (hp1 : 2 < p) (hp2 : p < 4)
    (hF : ∀ r ∈ Set.Icc (0 : ℝ) 1, hvF r p (rieszConjExp p) ≤ 0) (z w : ℂ) :
    ‖z + star w‖ ^ p / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
        ((‖z‖ ^ rieszConjExp p + ‖w‖ ^ rieszConjExp p) / 2) ^ (p / rieszConjExp p) -
        Real.tan (Real.pi / (2 * p)) * Complex.powerAngleKernel (p / 2) (z * w) ≤ 0 := by
  set s := rieszConjExp p
  have hp0 : 0 < p := by linarith
  have hs0 : 0 < s := by linarith [rieszConjExp_mem_Ioo_four_thirds_two hp1 hp2]
  have haux : ∀ u v : ℂ, ‖v‖ ≤ ‖u‖ →
      -(((‖u‖ ^ s + ‖v‖ ^ s) / 2) ^ (p / s)) +
        ‖u + star v‖ ^ p / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
        Real.tan (Real.pi / (2 * p)) * Complex.powerAngleKernel (p / 2) (u * v) ≤ 0 := by
    intro u v hvu
    rcases eq_or_ne u 0 with rfl | hu
    · have hv0 : v = 0 := norm_eq_zero.mp (le_antisymm (by simpa using hvu) (norm_nonneg v))
      subst hv0
      have hps : p / s ≠ 0 := by positivity
      simp [Real.zero_rpow hp0.ne', Real.zero_rpow hs0.ne', Real.zero_rpow hps,
        Complex.powerAngleKernel_zero (by positivity : 0 < p / 2)]
    · rw [pointwise_hv_eq_rpow_mul_hvPhi hs0 hu]
      have hmem_r : ‖v‖ / ‖u‖ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (norm_nonneg v) (norm_nonneg u),
          (div_le_one (norm_pos_iff.mpr hu)).mpr hvu⟩
      have hmem_t : Complex.arg (u * v) ∈ Set.Icc (-Real.pi) Real.pi :=
        ⟨(Complex.arg_mem_Ioc _).1.le, (Complex.arg_mem_Ioc _).2⟩
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (norm_nonneg u) p)
        (hvPhi_nonpos_of_hvF_nonpos hp1 hp2 hF _ hmem_r _ hmem_t)
  rcases le_total ‖w‖ ‖z‖ with hwz | hzw
  · linarith [haux z w hwz]
  · have h := haux w z hzw
    rw [add_comm (‖w‖ ^ s) (‖z‖ ^ s), mul_comm w z, ← norm_add_star_comm z w] at h
    linarith

/-! ### `Lᵖ` Membership and `PiLp` Continuity of Power Means -/

private lemma powerMeanTwo_le_max {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    powerMeanTwo s a b ≤ max a b := by
  simp only [powerMeanTwo_apply, abs_of_nonneg ha, abs_of_nonneg hb]
  have h1 : a ^ s ≤ max a b ^ s := Real.rpow_le_rpow ha (le_max_left a b) hs.le
  have h2 : b ^ s ≤ max a b ^ s := Real.rpow_le_rpow hb (le_max_right a b) hs.le
  have havg : (a ^ s + b ^ s) / 2 ≤ max a b ^ s := by linarith
  have hr := Real.rpow_le_rpow (by positivity) havg (by positivity : (0 : ℝ) ≤ 1 / s)
  rwa [← Real.rpow_mul (le_trans ha (le_max_left a b)), mul_one_div_cancel hs.ne',
    Real.rpow_one] at hr

/-- `Lᵖ` membership of the two-term `s`-power mean of `(P₊ f, P₋ f)` for `1 < p`, `s > 0`. -/
theorem memLp_powerMeanTwo_riesz {p s : ℝ} (hp : 1 < p) (hs : 0 < s)
    (f : Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))) :
    MemLp (fun t ↦ powerMeanTwo s
        ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
      (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1)) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_lt hp⟩
  have hP_mem : MemLp (fun t ↦ ‖rieszPlus p hp f t‖ + ‖rieszMinus p hp f t‖)
      (ENNReal.ofReal p) μT :=
    (Lp.memLp (rieszPlus p hp f)).norm.add (Lp.memLp (rieszMinus p hp f)).norm
  have hcont : Continuous fun uv : ℝ × ℝ ↦ powerMeanTwo s uv.1 uv.2 := by
    simp only [powerMeanTwo_def]
    refine Continuous.rpow (Continuous.div_const (Continuous.add ?_ ?_) 2) continuous_const
      (fun _ ↦ Or.inr (by positivity))
    · exact (continuous_abs.comp continuous_fst).rpow continuous_const (fun _ ↦ Or.inr hs)
    · exact (continuous_abs.comp continuous_snd).rpow continuous_const (fun _ ↦ Or.inr hs)
  have hmeas : AEStronglyMeasurable
      (fun t ↦ powerMeanTwo s ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖) μT :=
    hcont.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (rieszPlus p hp f)).norm.prodMk
        (Lp.aestronglyMeasurable (rieszMinus p hp f)).norm)
  refine hP_mem.mono' hmeas (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (powerMeanTwo_nonneg s _ _)]
  exact (powerMeanTwo_le_max hs (norm_nonneg _) (norm_nonneg _)).trans
    (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))

/-- `Lᵖ` membership of `(‖P₊ f‖^s + ‖P₋ f‖^s)^(1/s)` for `1 < p`, `s > 0`. -/
theorem memLp_rpow_add_rpow_riesz {p s : ℝ} (hp : 1 < p) (hs : 0 < s)
    (f : Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))) :
    MemLp (fun t ↦ (‖rieszPlus p hp f t‖ ^ s + ‖rieszMinus p hp f t‖ ^ s) ^ (1 / s))
      (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1)) := by
  have hsmul := (memLp_powerMeanTwo_riesz hp hs f).const_smul ((2 : ℝ) ^ (1 / s))
  refine hsmul.ae_eq (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  have heq := two_rpow_mul_powerMeanTwo s ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at heq

private lemma abs_powerMeanTwo_sub_le {s : ℝ} (hs : 1 < s) (u₁ v₁ u₂ v₂ : ℂ) :
    |powerMeanTwo s ‖u₁‖ ‖v₁‖ - powerMeanTwo s ‖u₂‖ ‖v₂‖| ≤ ‖u₁ - u₂‖ + ‖v₁ - v₂‖ := by
  set sE : ℝ≥0∞ := ENNReal.ofReal s
  have : Fact (1 ≤ sE) := ⟨one_le_ofReal_of_one_lt hs⟩
  have hs0 : 0 < s := by linarith
  have hsE_pos : 0 < sE.toReal := by
    dsimp [sE]; rwa [ENNReal.toReal_ofReal hs0.le]
  let x₁ : PiLp sE (fun _ : Bool ↦ ℂ) := WithLp.toLp sE (fun b ↦ if b then u₁ else v₁)
  let x₂ : PiLp sE (fun _ : Bool ↦ ℂ) := WithLp.toLp sE (fun b ↦ if b then u₂ else v₂)
  let d₁ : PiLp sE (fun _ : Bool ↦ ℂ) := WithLp.toLp sE (fun b ↦ if b then u₁ - u₂ else 0)
  let d₂ : PiLp sE (fun _ : Bool ↦ ℂ) := WithLp.toLp sE (fun b ↦ if b then 0 else v₁ - v₂)
  have hnorm_pair : ∀ a b : ℂ,
      ‖WithLp.toLp sE (fun t : Bool ↦ if t then a else b)‖ =
        (‖a‖ ^ s + ‖b‖ ^ s) ^ (1 / s) := fun a b ↦ by
    rw [PiLp.norm_eq_sum hsE_pos, Fintype.sum_bool]
    simp [sE, ENNReal.toReal_ofReal hs0.le]
  have hx₁ : powerMeanTwo s ‖u₁‖ ‖v₁‖ = (2 : ℝ) ^ (-(1 / s)) * ‖x₁‖ := by
    rw [hnorm_pair u₁ v₁, Real.rpow_neg zero_le_two,
      ← abs_of_nonneg (norm_nonneg u₁), ← abs_of_nonneg (norm_nonneg v₁),
      ← two_rpow_mul_powerMeanTwo s ‖u₁‖ ‖v₁‖,
      inv_mul_cancel_left₀ (Real.rpow_pos_of_pos zero_lt_two _).ne']
    simp only [abs_norm]
  have hx₂ : powerMeanTwo s ‖u₂‖ ‖v₂‖ = (2 : ℝ) ^ (-(1 / s)) * ‖x₂‖ := by
    rw [hnorm_pair u₂ v₂, Real.rpow_neg zero_le_two,
      ← abs_of_nonneg (norm_nonneg u₂), ← abs_of_nonneg (norm_nonneg v₂),
      ← two_rpow_mul_powerMeanTwo s ‖u₂‖ ‖v₂‖,
      inv_mul_cancel_left₀ (Real.rpow_pos_of_pos zero_lt_two _).ne']
    simp only [abs_norm]
  have hd₁ : ‖d₁‖ = ‖u₁ - u₂‖ := by
    rw [hnorm_pair (u₁ - u₂) 0, norm_zero, Real.zero_rpow hs0.ne', add_zero,
      ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hs0.ne', Real.rpow_one]
  have hd₂ : ‖d₂‖ = ‖v₁ - v₂‖ := by
    rw [hnorm_pair 0 (v₁ - v₂), norm_zero, Real.zero_rpow hs0.ne', zero_add,
      ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hs0.ne', Real.rpow_one]
  have hdiff : x₁ - x₂ = d₁ + d₂ := by
    ext b; cases b <;> simp [x₁, x₂, d₁, d₂]
  have h2le : (2 : ℝ) ^ (-(1 / s)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (by positivity))
  calc |powerMeanTwo s ‖u₁‖ ‖v₁‖ - powerMeanTwo s ‖u₂‖ ‖v₂‖|
      = (2 : ℝ) ^ (-(1 / s)) * |‖x₁‖ - ‖x₂‖| := by
        rw [hx₁, hx₂, ← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg zero_le_two _)]
    _ ≤ 1 * |‖x₁‖ - ‖x₂‖| := mul_le_mul_of_nonneg_right h2le (abs_nonneg _)
    _ = |‖x₁‖ - ‖x₂‖| := one_mul _
    _ ≤ ‖x₁ - x₂‖ := abs_norm_sub_norm_le x₁ x₂
    _ = ‖d₁ + d₂‖ := by rw [hdiff]
    _ ≤ ‖d₁‖ + ‖d₂‖ := norm_add_le d₁ d₂
    _ = ‖u₁ - u₂‖ + ‖v₁ - v₂‖ := by rw [hd₁, hd₂]

private lemma continuous_toReal_eLpNorm_powerMeanTwo {p s₀ : ℝ} (hp : 1 < p) (hs₀ : 1 < s₀) :
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_lt hp⟩
    Continuous (fun g : Lp ℂ (ENNReal.ofReal p) μT ↦
      (eLpNorm (fun t ↦ powerMeanTwo s₀ ‖rieszPlus p hp g t‖ ‖rieszMinus p hp g t‖)
        (ENNReal.ofReal p) μT).toReal) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_lt hp⟩
  have hs₀_pos : 0 < s₀ := by linarith
  set pE : ℝ≥0∞ := ENNReal.ofReal p
  set φ : Lp ℂ pE μT → ℝ := fun g ↦
    (eLpNorm (fun t ↦ powerMeanTwo s₀ ‖rieszPlus p hp g t‖ ‖rieszMinus p hp g t‖) pE μT).toReal
  let L : ℝ := ‖rieszPlus p hp‖ + ‖rieszMinus p hp‖
  have hlip : ∀ g₁ g₂ : Lp ℂ pE μT, |φ g₁ - φ g₂| ≤ L * ‖g₁ - g₂‖ := fun g₁ g₂ ↦ by
    have hm₁ := memLp_powerMeanTwo_riesz hp hs₀_pos g₁
    have hm₂ := memLp_powerMeanTwo_riesz hp hs₀_pos g₂
    set F₁ : Lp ℝ pE μT := hm₁.toLp _
    set F₂ : Lp ℝ pE μT := hm₂.toLp _
    have hφ₁ : φ g₁ = ‖F₁‖ := by rw [Lp.norm_toLp]
    have hφ₂ : φ g₂ = ‖F₂‖ := by rw [Lp.norm_toLp]
    have hdiff_le : ‖F₁ - F₂‖ ≤ ‖rieszPlus p hp (g₁ - g₂)‖ + ‖rieszMinus p hp (g₁ - g₂)‖ := by
      have hae : ((F₁ - F₂ : Lp ℝ pE μT) : AddCircle (1 : ℝ) → ℝ) =ᵐ[μT]
          fun t ↦ powerMeanTwo s₀ ‖rieszPlus p hp g₁ t‖ ‖rieszMinus p hp g₁ t‖ -
            powerMeanTwo s₀ ‖rieszPlus p hp g₂ t‖ ‖rieszMinus p hp g₂ t‖ := by
        filter_upwards [Lp.coeFn_sub F₁ F₂, hm₁.coeFn_toLp, hm₂.coeFn_toLp] with t h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      have hae_rhs : ∀ᵐ t ∂μT,
          ‖(F₁ - F₂ : Lp ℝ pE μT) t‖ ≤
            ‖‖(rieszPlus p hp (g₁ - g₂) : Lp ℂ pE μT) t‖ +
              ‖(rieszMinus p hp (g₁ - g₂) : Lp ℂ pE μT) t‖‖ := by
        have hP_sub : (rieszPlus p hp (g₁ - g₂) : Lp ℂ pE μT) =ᵐ[μT]
            fun t ↦ rieszPlus p hp g₁ t - rieszPlus p hp g₂ t := by
          rw [map_sub]; exact Lp.coeFn_sub _ _
        have hM_sub : (rieszMinus p hp (g₁ - g₂) : Lp ℂ pE μT) =ᵐ[μT]
            fun t ↦ rieszMinus p hp g₁ t - rieszMinus p hp g₂ t := by
          rw [map_sub]; exact Lp.coeFn_sub _ _
        filter_upwards [hae, hP_sub, hM_sub] with t ht htP htM
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖_‖ + ‖_‖)]
        rw [ht, Real.norm_eq_abs, htP, htM]
        exact abs_powerMeanTwo_sub_le hs₀ _ _ _ _
      have heLp : eLpNorm (F₁ - F₂ : Lp ℝ pE μT) pE μT ≤
          eLpNorm (rieszPlus p hp (g₁ - g₂) : Lp ℂ pE μT) pE μT +
            eLpNorm (rieszMinus p hp (g₁ - g₂) : Lp ℂ pE μT) pE μT := by
        have h1 := eLpNorm_mono_ae (p := pE) (Lp.aestronglyMeasurable (F₁ - F₂)) hae_rhs
        have h2 : eLpNorm (fun t ↦ ‖(rieszPlus p hp (g₁ - g₂) : Lp ℂ pE μT) t‖ +
              ‖(rieszMinus p hp (g₁ - g₂) : Lp ℂ pE μT) t‖) pE μT ≤
            eLpNorm (fun t ↦ ‖(rieszPlus p hp (g₁ - g₂) : Lp ℂ pE μT) t‖) pE μT +
              eLpNorm (fun t ↦ ‖(rieszMinus p hp (g₁ - g₂) : Lp ℂ pE μT) t‖) pE μT :=
          eLpNorm_add_le Fact.out
        rw [eLpNorm_norm _ (Lp.aestronglyMeasurable _),
          eLpNorm_norm _ (Lp.aestronglyMeasurable _)] at h2
        exact h1.trans h2
      have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨(Lp.memLp _).eLpNorm_lt_top.ne, (Lp.memLp _).eLpNorm_lt_top.ne⟩) heLp
      rw [ENNReal.toReal_add (Lp.memLp _).eLpNorm_lt_top.ne (Lp.memLp _).eLpNorm_lt_top.ne] at hreal
      simpa only [Lp.norm_def] using hreal
    calc |φ g₁ - φ g₂|
        = |‖F₁‖ - ‖F₂‖| := by rw [hφ₁, hφ₂]
      _ ≤ ‖F₁ - F₂‖ := abs_norm_sub_norm_le F₁ F₂
      _ ≤ ‖rieszPlus p hp (g₁ - g₂)‖ + ‖rieszMinus p hp (g₁ - g₂)‖ := hdiff_le
      _ ≤ ‖rieszPlus p hp‖ * ‖g₁ - g₂‖ + ‖rieszMinus p hp‖ * ‖g₁ - g₂‖ :=
          add_le_add ((rieszPlus p hp).le_opNorm _) ((rieszMinus p hp).le_opNorm _)
      _ = L * ‖g₁ - g₂‖ := by dsimp [L]; ring
  rw [Metric.continuous_iff]
  intro g ε hε
  refine ⟨ε / (L + 1), div_pos hε (by positivity), fun g' hg' ↦ ?_⟩
  rw [dist_eq_norm] at hg'
  rw [Real.dist_eq]
  calc |φ g' - φ g|
      ≤ L * ‖g' - g‖ := hlip g' g
    _ ≤ (L + 1) * ‖g' - g‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hg' (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-! ### Trigonometric Polynomial Analytic Extensions and Circle-Average Integration -/

private lemma coeFn_finset_sum_fourierLp (p : ℝ) (hp : 1 < p) (S : Finset ℤ) (a : ℤ → ℂ) :
    ((∑ j ∈ S, a j • @fourierLp 1 _ (ENNReal.ofReal p) ⟨one_le_ofReal_of_one_lt hp⟩ j :
        Lp ℂ (ENNReal.ofReal p) μT) : AddCircle (1 : ℝ) → ℂ) =ᵐ[μT]
      fun x ↦ ∑ j ∈ S, a j * fourier (T := (1 : ℝ)) j x := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_lt hp⟩
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ (ENNReal.ofReal p) μT
  | insert j S hjS ih =>
    rw [Finset.sum_insert hjS]
    have heq : (fun x ↦ ∑ k ∈ insert j S, a k * fourier (T := (1 : ℝ)) k x) =
        fun x ↦ a j * fourier (T := (1 : ℝ)) j x +
          ∑ k ∈ S, a k * fourier (T := (1 : ℝ)) k x := by
      funext x; rw [Finset.sum_insert hjS]
    rw [heq]
    filter_upwards [Lp.coeFn_add (a j • fourierLp (T := 1) (ENNReal.ofReal p) j)
        (∑ k ∈ S, a k • fourierLp (T := 1) (ENNReal.ofReal p) k),
      Lp.coeFn_smul (a j) (fourierLp (T := 1) (ENNReal.ofReal p) j),
      coeFn_fourierLp (T := 1) (ENNReal.ofReal p) j, ih] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]

private lemma fourier_one_nonneg (x : AddCircle (1 : ℝ)) {j : ℤ} (hj : 0 ≤ j) :
    fourier (T := (1 : ℝ)) j x = (AddCircle.toCircle x : ℂ) ^ j.toNat := by
  rw [fourier_apply, AddCircle.toCircle_zsmul]
  have hj' : j = (j.toNat : ℤ) := (Int.toNat_of_nonneg hj).symm
  conv_lhs => rw [hj', zpow_natCast, Circle.coe_pow]

private lemma star_mul_toCircle_neg (x : AddCircle (1 : ℝ)) (c : ℂ) {j : ℤ} (hj : j < 0) :
    star (star c * (AddCircle.toCircle x : ℂ) ^ (-j).toNat) =
      c * fourier (T := (1 : ℝ)) j x := by
  rw [star_mul', star_star, star_pow, RCLike.star_def, ← Circle.coe_inv_eq_conj,
    Circle.coe_inv, fourier_apply, AddCircle.toCircle_zsmul]
  have hj' : j = -((-j).toNat : ℤ) := by omega
  conv_rhs => rw [hj', zpow_neg, zpow_natCast, Circle.coe_inv, Circle.coe_pow, ← inv_pow]

private def trigPlus (S : Finset ℤ) (a : ℤ → ℂ) (ζ : ℂ) : ℂ :=
  ∑ j ∈ S.filter (0 ≤ ·), a j * ζ ^ j.toNat

private def trigMinus (S : Finset ℤ) (a : ℤ → ℂ) (ζ : ℂ) : ℂ :=
  ∑ j ∈ S.filter (· < 0), star (a j) * ζ ^ (-j).toNat

private lemma trigMinus_zero (S : Finset ℤ) (a : ℤ → ℂ) : trigMinus S a 0 = 0 :=
  Finset.sum_eq_zero fun j hj ↦ by
    have hpos : 0 < (-j).toNat := by have := (Finset.mem_filter.mp hj).2; omega
    rw [zero_pow hpos.ne', mul_zero]

private lemma differentiable_trigPlus_mul_trigMinus (S : Finset ℤ) (a : ℤ → ℂ) :
    Differentiable ℂ (fun ζ ↦ trigPlus S a ζ * trigMinus S a ζ) :=
  (Differentiable.fun_sum fun j _ ↦
      (differentiable_const (a j)).mul (differentiable_id.pow _)).mul
    (Differentiable.fun_sum fun j _ ↦
      (differentiable_const (star (a j))).mul (differentiable_id.pow _))

private lemma rieszPlus_trigPoly_ae (p : ℝ) (hp : 1 < p) (S : Finset ℤ) (a : ℤ → ℂ) :
    (rieszPlus p hp
        (∑ j ∈ S, a j • @fourierLp 1 _ (ENNReal.ofReal p) ⟨one_le_ofReal_of_one_lt hp⟩ j) :
        AddCircle (1 : ℝ) → ℂ) =ᵐ[μT]
      fun x ↦ trigPlus S a (AddCircle.toCircle x : ℂ) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_lt hp⟩
  have hP_eq : rieszPlus p hp (∑ j ∈ S, a j • fourierLp (T := 1) (ENNReal.ofReal p) j) =
      ∑ j ∈ S.filter (0 ≤ ·), a j • fourierLp (T := 1) (ENNReal.ofReal p) j := by
    rw [map_sum]; simp_rw [map_smul, rieszPlus_fourierLp, smul_ite, smul_zero]
    rw [← Finset.sum_filter]
  rw [hP_eq]
  refine (coeFn_finset_sum_fourierLp p hp (S.filter (0 ≤ ·)) a).trans
    (Filter.Eventually.of_forall ?_)
  intro x
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [fourier_one_nonneg x (Finset.mem_filter.mp hj).2]

private lemma rieszMinus_trigPoly_ae (p : ℝ) (hp : 1 < p) (S : Finset ℤ) (a : ℤ → ℂ) :
    (rieszMinus p hp
        (∑ j ∈ S, a j • @fourierLp 1 _ (ENNReal.ofReal p) ⟨one_le_ofReal_of_one_lt hp⟩ j) :
        AddCircle (1 : ℝ) → ℂ) =ᵐ[μT]
      fun x ↦ star (trigMinus S a (AddCircle.toCircle x : ℂ)) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_lt hp⟩
  have hM_eq : rieszMinus p hp (∑ j ∈ S, a j • fourierLp (T := 1) (ENNReal.ofReal p) j) =
      ∑ j ∈ S.filter (· < 0), a j • fourierLp (T := 1) (ENNReal.ofReal p) j := by
    rw [map_sum]; simp_rw [map_smul, rieszMinus_fourierLp, smul_ite, smul_zero]
    rw [← Finset.sum_filter]
  rw [hM_eq]
  refine (coeFn_finset_sum_fourierLp p hp (S.filter (· < 0)) a).trans
    (Filter.Eventually.of_forall ?_)
  intro x
  dsimp only [trigMinus]
  rw [star_sum]
  exact Finset.sum_congr rfl fun j hj ↦
    (star_mul_toCircle_neg x (a j) (Finset.mem_filter.mp hj).2).symm

private lemma trigPoly_ae_eq (p : ℝ) (hp : 1 < p) (S : Finset ℤ) (a : ℤ → ℂ) :
    ((∑ j ∈ S, a j • @fourierLp 1 _ (ENNReal.ofReal p) ⟨one_le_ofReal_of_one_lt hp⟩ j :
        Lp ℂ (ENNReal.ofReal p) μT) : AddCircle (1 : ℝ) → ℂ) =ᵐ[μT]
      fun x ↦ trigPlus S a (AddCircle.toCircle x : ℂ) +
        star (trigMinus S a (AddCircle.toCircle x : ℂ)) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_lt hp⟩
  set f := ∑ j ∈ S, a j • fourierLp (T := 1) (ENNReal.ofReal p) j
  have hadd : (f : AddCircle (1 : ℝ) → ℂ) =ᵐ[μT]
      (rieszPlus p hp f : AddCircle (1 : ℝ) → ℂ) + (rieszMinus p hp f : AddCircle (1 : ℝ) → ℂ) := by
    conv_lhs => rw [← rieszPlus_add_rieszMinus p hp f]
    exact Lp.coeFn_add _ _
  filter_upwards [hadd, rieszPlus_trigPoly_ae p hp S a, rieszMinus_trigPoly_ae p hp S a]
    with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]

private lemma toReal_eLpNorm_rpow_eq_integral_norm_rpow {E : Type*} [NormedAddCommGroup E]
    {p : ℝ} (hp : 0 < p) {h : AddCircle (1 : ℝ) → E} (hmem : MemLp h (ENNReal.ofReal p) μT) :
    (eLpNorm h (ENNReal.ofReal p) μT).toReal ^ p = ∫ x : AddCircle (1 : ℝ), ‖h x‖ ^ p ∂μT := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hnorm := congrArg ENNReal.toReal (hmem.eLpNorm_eq_integral_rpow_norm hp0 hp_top)
  have hI : 0 ≤ ∫ x : AddCircle (1 : ℝ), ‖h x‖ ^ p ∂μT :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (Real.rpow_nonneg hI _)] at hnorm
  rw [hnorm, Real.rpow_inv_rpow hI hp.ne']

private lemma integrable_continuous_addCircle {f : AddCircle (1 : ℝ) → ℝ} (hf : Continuous f) :
    Integrable f μT :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma trigPoly_integral_comparison {p : ℝ} (hp : 1 < p) (hs₀ : 0 < rieszConjExp p)
    (S : Finset ℤ) (a : ℤ → ℂ) :
    let f : Lp ℂ (ENNReal.ofReal p) μT :=
      ∑ j ∈ S, a j • @fourierLp 1 _ (ENNReal.ofReal p) ⟨one_le_ofReal_of_one_lt hp⟩ j
    let A : ℝ := (eLpNorm (fun t ↦
      powerMeanTwo (rieszConjExp p) ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
      (ENNReal.ofReal p) μT).toReal
    (∫ x : AddCircle (1 : ℝ),
        ((‖trigPlus S a (AddCircle.toCircle x : ℂ)‖ ^ rieszConjExp p +
          ‖trigMinus S a (AddCircle.toCircle x : ℂ)‖ ^ rieszConjExp p) / 2) ^
          (p / rieszConjExp p) ∂μT = A ^ p) ∧
    (∫ x : AddCircle (1 : ℝ),
        ‖trigPlus S a (AddCircle.toCircle x : ℂ) +
          star (trigMinus S a (AddCircle.toCircle x : ℂ))‖ ^ p /
            (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) ∂μT =
      (‖f‖ / (2 * Real.cos (Real.pi / (2 * p)))) ^ p) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_lt hp⟩
  have hp0 : 0 < p := by linarith
  set f : Lp ℂ (ENNReal.ofReal p) μT := ∑ j ∈ S, a j • fourierLp (T := 1) (ENNReal.ofReal p) j
  set s₀ : ℝ := rieszConjExp p
  have hLHS : (eLpNorm (fun t ↦ powerMeanTwo s₀ ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
      (ENNReal.ofReal p) μT).toReal ^ p =
      ∫ x : AddCircle (1 : ℝ),
        ((‖trigPlus S a (AddCircle.toCircle x : ℂ)‖ ^ s₀ +
          ‖trigMinus S a (AddCircle.toCircle x : ℂ)‖ ^ s₀) / 2) ^ (p / s₀) ∂μT := by
    rw [toReal_eLpNorm_rpow_eq_integral_norm_rpow hp0 (memLp_powerMeanTwo_riesz hp hs₀ f)]
    refine integral_congr_ae ?_
    filter_upwards [rieszPlus_trigPoly_ae p hp S a, rieszMinus_trigPoly_ae p hp S a]
      with x hxP hxM
    rw [Real.norm_of_nonneg (powerMeanTwo_nonneg s₀ _ _), hxP, hxM, norm_star,
      powerMeanTwo_rpow_div, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
  have hRHS : ∫ x : AddCircle (1 : ℝ),
      ‖trigPlus S a (AddCircle.toCircle x : ℂ) +
        star (trigMinus S a (AddCircle.toCircle x : ℂ))‖ ^ p /
          (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) ∂μT =
      (‖f‖ / (2 * Real.cos (Real.pi / (2 * p)))) ^ p := by
    rw [integral_div, Lp.norm_def,
      Real.div_rpow ENNReal.toReal_nonneg (mul_pos zero_lt_two (cos_pi_div_two_mul_pos hp)).le,
      toReal_eLpNorm_rpow_eq_integral_norm_rpow hp0 (Lp.memLp f),
      Real.mul_rpow zero_le_two (cos_pi_div_two_mul_pos hp).le]
    congr 1
    exact integral_congr_ae ((trigPoly_ae_eq p hp S a).mono fun x hx ↦ by
      dsimp only at hx; dsimp only [f]; rw [hx])
  exact ⟨hLHS.symm, hRHS⟩

private lemma trigPoly_direct_riesz_of_hvF_nonneg {p : ℝ} (hp1 : 4 / 3 < p) (hp2 : p < 2)
    (hF : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ hvF r p (rieszConjExp p))
    (S : Finset ℤ) (a : ℤ → ℂ) :
    let hp : 1 < p := by linarith
    let f : Lp ℂ (ENNReal.ofReal p) μT :=
      ∑ j ∈ S, a j • @fourierLp 1 _ (ENNReal.ofReal p) ⟨one_le_ofReal_of_one_lt hp⟩ j
    (eLpNorm (fun t ↦
      powerMeanTwo (rieszConjExp p) ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
      (ENNReal.ofReal p) μT).toReal ≤
      (1 / (2 * Real.cos (Real.pi / (2 * p)))) * ‖f‖ := by
  intro hp f
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_lt hp⟩
  set s₀ : ℝ := rieszConjExp p
  have hp0 : 0 < p := by linarith
  have hs₀ : 0 < s₀ := by linarith [rieszConjExp_mem_Ioo_two_four hp1 hp2]
  have hsubh := Complex.powerAngleKernel_comp_le_circleAverage (α := p / 2)
    (by linarith) (by linarith) isOpen_univ
    (differentiable_trigPlus_mul_trigMinus S a).differentiableOn
    (c := (0 : ℂ)) (R := (1 : ℝ)) (Set.subset_univ _)
  rw [trigMinus_zero, mul_zero, Complex.powerAngleKernel_zero (by positivity : 0 < p / 2),
    ← AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)] at hsubh
  simp only [Complex.ofReal_one, one_mul, add_zero] at hsubh
  have htoCircle : Continuous fun x : AddCircle (1 : ℝ) ↦ (AddCircle.toCircle x : ℂ) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  have hgP_cont : Continuous fun x : AddCircle (1 : ℝ) ↦ trigPlus S a (AddCircle.toCircle x : ℂ) :=
    continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (htoCircle.pow _)
  have hgM_cont : Continuous fun x : AddCircle (1 : ℝ) ↦ trigMinus S a (AddCircle.toCircle x : ℂ) :=
    continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (htoCircle.pow _)
  set C : ℝ := 2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p
  let f₁ : AddCircle (1 : ℝ) → ℝ := fun x ↦
    ((‖trigPlus S a (AddCircle.toCircle x : ℂ)‖ ^ s₀ +
      ‖trigMinus S a (AddCircle.toCircle x : ℂ)‖ ^ s₀) / 2) ^ (p / s₀)
  let f₂ : AddCircle (1 : ℝ) → ℝ := fun x ↦
    ‖trigPlus S a (AddCircle.toCircle x : ℂ) +
      star (trigMinus S a (AddCircle.toCircle x : ℂ))‖ ^ p / C
  let f₃ : AddCircle (1 : ℝ) → ℝ := fun x ↦
    Real.tan (Real.pi / (2 * p)) *
      Complex.powerAngleKernel (p / 2)
        (trigPlus S a (AddCircle.toCircle x : ℂ) * trigMinus S a (AddCircle.toCircle x : ℂ))
  have hf₁ : Integrable f₁ μT := integrable_continuous_addCircle
    ((((hgP_cont.norm.rpow continuous_const (fun _ ↦ Or.inr hs₀)).add
      (hgM_cont.norm.rpow continuous_const (fun _ ↦ Or.inr hs₀))).div_const 2).rpow
      continuous_const (fun _ ↦ Or.inr (by positivity)))
  have hf₂ : Integrable f₂ μT := integrable_continuous_addCircle
    (((hgP_cont.add hgM_cont.star).norm.rpow continuous_const (fun _ ↦ Or.inr hp0)).div_const C)
  have hf₃ : Integrable f₃ μT := integrable_continuous_addCircle
    (continuous_const.mul ((Complex.continuous_powerAngleKernel (by positivity)).comp
      (hgP_cont.mul hgM_cont)))
  have hint_pt : 0 ≤ ∫ x : AddCircle (1 : ℝ), (-f₁ x + f₂ x - f₃ x) ∂μT :=
    integral_nonneg fun x ↦ pointwise_direct_riesz_ineq hp1 hp2 hF _ _
  have hsplit : ∫ x : AddCircle (1 : ℝ), (-f₁ x + f₂ x - f₃ x) ∂μT =
      -(∫ x : AddCircle (1 : ℝ), f₁ x ∂μT) + (∫ x : AddCircle (1 : ℝ), f₂ x ∂μT) -
        (∫ x : AddCircle (1 : ℝ), f₃ x ∂μT) := by
    have h12 : Integrable (fun x ↦ -f₁ x + f₂ x) μT := hf₁.neg.add hf₂
    have hs := integral_sub (f := fun x ↦ -f₁ x + f₂ x) (g := f₃) h12 hf₃
    have ha : ∫ x : AddCircle (1 : ℝ), (-f₁ x + f₂ x) ∂μT =
        -(∫ x : AddCircle (1 : ℝ), f₁ x ∂μT) + (∫ x : AddCircle (1 : ℝ), f₂ x ∂μT) := by
      simpa only [Pi.neg_apply, integral_neg] using
        integral_add (f := fun x ↦ -f₁ x) (g := f₂) hf₁.neg hf₂
    linarith
  have hf₃_nn : 0 ≤ ∫ x : AddCircle (1 : ℝ), f₃ x ∂μT := by
    dsimp [f₃]; rw [integral_const_mul]
    exact mul_nonneg (tan_pi_div_two_mul_pos hp).le hsubh
  have hint_le : ∫ x : AddCircle (1 : ℝ), f₁ x ∂μT ≤ ∫ x : AddCircle (1 : ℝ), f₂ x ∂μT := by
    linarith
  obtain ⟨h1, h2⟩ := trigPoly_integral_comparison hp hs₀ S a
  rw [h1, h2] at hint_le
  have hcos_pos : 0 < 2 * Real.cos (Real.pi / (2 * p)) :=
    mul_pos zero_lt_two (cos_pi_div_two_mul_pos hp)
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg p) hint_le
    (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [← Real.rpow_mul ENNReal.toReal_nonneg,
    ← Real.rpow_mul (div_nonneg (norm_nonneg f) hcos_pos.le),
    mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at hrpow
  simpa only [one_div, inv_mul_eq_div] using hrpow

private lemma trigPoly_reverse_riesz_of_hvF_nonpos {p : ℝ} (hp1 : 2 < p) (hp2 : p < 4)
    (hF : ∀ r ∈ Set.Icc (0 : ℝ) 1, hvF r p (rieszConjExp p) ≤ 0)
    (S : Finset ℤ) (a : ℤ → ℂ) :
    let hp : 1 < p := by linarith
    let f : Lp ℂ (ENNReal.ofReal p) μT :=
      ∑ j ∈ S, a j • @fourierLp 1 _ (ENNReal.ofReal p) ⟨one_le_ofReal_of_one_lt hp⟩ j
    ‖f‖ ≤
      (2 * Real.cos (Real.pi / (2 * p))) *
        (eLpNorm (fun t ↦
          powerMeanTwo (rieszConjExp p) ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
          (ENNReal.ofReal p) μT).toReal := by
  intro hp f
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_lt hp⟩
  set s₀ : ℝ := rieszConjExp p
  have hp0 : 0 < p := by linarith
  have hs₀ : 0 < s₀ := by linarith [rieszConjExp_mem_Ioo_four_thirds_two hp1 hp2]
  have hsubh := Complex.neg_powerAngleKernel_comp_le_circleAverage (α := p / 2)
    (by linarith) (by linarith) isOpen_univ
    (differentiable_trigPlus_mul_trigMinus S a).differentiableOn
    (c := (0 : ℂ)) (R := (1 : ℝ)) (Set.subset_univ _)
  rw [trigMinus_zero, mul_zero, Complex.powerAngleKernel_zero (by positivity : 0 < p / 2), neg_zero,
    ← AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)] at hsubh
  simp only [Complex.ofReal_one, one_mul, add_zero, integral_neg] at hsubh
  have htoCircle : Continuous fun x : AddCircle (1 : ℝ) ↦ (AddCircle.toCircle x : ℂ) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  have hgP_cont : Continuous fun x : AddCircle (1 : ℝ) ↦ trigPlus S a (AddCircle.toCircle x : ℂ) :=
    continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (htoCircle.pow _)
  have hgM_cont : Continuous fun x : AddCircle (1 : ℝ) ↦ trigMinus S a (AddCircle.toCircle x : ℂ) :=
    continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (htoCircle.pow _)
  set C : ℝ := 2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p
  let f₁ : AddCircle (1 : ℝ) → ℝ := fun x ↦
    ((‖trigPlus S a (AddCircle.toCircle x : ℂ)‖ ^ s₀ +
      ‖trigMinus S a (AddCircle.toCircle x : ℂ)‖ ^ s₀) / 2) ^ (p / s₀)
  let f₂ : AddCircle (1 : ℝ) → ℝ := fun x ↦
    ‖trigPlus S a (AddCircle.toCircle x : ℂ) +
      star (trigMinus S a (AddCircle.toCircle x : ℂ))‖ ^ p / C
  let f₃ : AddCircle (1 : ℝ) → ℝ := fun x ↦
    Real.tan (Real.pi / (2 * p)) *
      Complex.powerAngleKernel (p / 2)
        (trigPlus S a (AddCircle.toCircle x : ℂ) * trigMinus S a (AddCircle.toCircle x : ℂ))
  have hf₁ : Integrable f₁ μT := integrable_continuous_addCircle
    ((((hgP_cont.norm.rpow continuous_const (fun _ ↦ Or.inr hs₀)).add
      (hgM_cont.norm.rpow continuous_const (fun _ ↦ Or.inr hs₀))).div_const 2).rpow
      continuous_const (fun _ ↦ Or.inr (by positivity)))
  have hf₂ : Integrable f₂ μT := integrable_continuous_addCircle
    (((hgP_cont.add hgM_cont.star).norm.rpow continuous_const (fun _ ↦ Or.inr hp0)).div_const C)
  have hf₃ : Integrable f₃ μT := integrable_continuous_addCircle
    (continuous_const.mul ((Complex.continuous_powerAngleKernel (by positivity)).comp
      (hgP_cont.mul hgM_cont)))
  have hint_pt : ∫ x : AddCircle (1 : ℝ), (f₂ x - f₁ x - f₃ x) ∂μT ≤ 0 :=
    integral_nonpos fun x ↦ pointwise_reverse_riesz_ineq hp1 hp2 hF _ _
  have hsplit : ∫ x : AddCircle (1 : ℝ), (f₂ x - f₁ x - f₃ x) ∂μT =
      (∫ x : AddCircle (1 : ℝ), f₂ x ∂μT) - (∫ x : AddCircle (1 : ℝ), f₁ x ∂μT) -
        (∫ x : AddCircle (1 : ℝ), f₃ x ∂μT) := by
    have hs1 := integral_sub (f := fun x ↦ f₂ x - f₁ x) (g := f₃) (hf₂.sub hf₁) hf₃
    have hs2 := integral_sub (f := f₂) (g := f₁) hf₂ hf₁
    linarith
  have hf₃_np : ∫ x : AddCircle (1 : ℝ), f₃ x ∂μT ≤ 0 := by
    dsimp [f₃]; rw [integral_const_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (tan_pi_div_two_mul_pos hp).le (by linarith)
  have hint_le : ∫ x : AddCircle (1 : ℝ), f₂ x ∂μT ≤ ∫ x : AddCircle (1 : ℝ), f₁ x ∂μT := by
    linarith
  obtain ⟨h1, h2⟩ := trigPoly_integral_comparison hp hs₀ S a
  rw [h1, h2] at hint_le
  have hcos_pos : 0 < 2 * Real.cos (Real.pi / (2 * p)) :=
    mul_pos zero_lt_two (cos_pi_div_two_mul_pos hp)
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (norm_nonneg f) hcos_pos.le) p)
    hint_le (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [← Real.rpow_mul (div_nonneg (norm_nonneg f) hcos_pos.le),
    ← Real.rpow_mul ENNReal.toReal_nonneg,
    mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at hrpow
  exact (div_le_iff₀' hcos_pos).mp hrpow

/-! ### Density Lifting and `s`-Monotonicity Bridge Theorems -/

private lemma dense_span_fourierLp (p : ℝ) (hp : 1 < p) :
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_lt hp⟩
    Dense (Submodule.span ℂ
      (Set.range (@fourierLp 1 _ (ENNReal.ofReal p) ⟨one_le_ofReal_of_one_lt hp⟩)) :
      Set (Lp ℂ (ENNReal.ofReal p) μT)) := by
  intro _ x
  change x ∈ (Submodule.span ℂ
    (Set.range (@fourierLp 1 _ (ENNReal.ofReal p) ⟨one_le_ofReal_of_one_lt hp⟩))).topologicalClosure
  rw [@_root_.span_fourierLp_closure_eq_top 1 _ (ENNReal.ofReal p) ⟨one_le_ofReal_of_one_lt hp⟩
    ENNReal.ofReal_ne_top]
  trivial

private lemma eLpNorm_rpow_add_rpow_eq_two_rpow_mul_powerMeanTwo {p s : ℝ} (hp : 1 < p)
    (f : Lp ℂ (ENNReal.ofReal p) μT) :
    (eLpNorm (fun t ↦ (‖rieszPlus p hp f t‖ ^ s + ‖rieszMinus p hp f t‖ ^ s) ^ (1 / s))
        (ENNReal.ofReal p) μT).toReal =
      (2 : ℝ) ^ (1 / s) *
        (eLpNorm (fun t ↦ powerMeanTwo s ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
          (ENNReal.ofReal p) μT).toReal := by
  have heq : (fun t ↦ (‖rieszPlus p hp f t‖ ^ s + ‖rieszMinus p hp f t‖ ^ s) ^ (1 / s)) =
      (2 : ℝ) ^ (1 / s) •
        fun t ↦ powerMeanTwo s ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖ := by
    funext t
    rw [Pi.smul_apply, smul_eq_mul, two_rpow_mul_powerMeanTwo,
      abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
  rw [heq, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (Real.rpow_nonneg zero_le_two _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_two _)]

/-- Conditional direct Riesz inequality in power-mean form for `4 / 3 < p < 2` and
`0 < s ≤ rieszConjExp p`, assuming `hvF r p (rieszConjExp p) ≥ 0` on `[0, 1]`. -/
theorem direct_riesz_powerMean_of_hvF_nonneg {p s : ℝ} (hp1 : 4 / 3 < p) (hp2 : p < 2)
    (hs1 : 0 < s) (hs2 : s ≤ rieszConjExp p)
    (hF : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ hvF r p (rieszConjExp p))
    (f : Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))) :
    (eLpNorm (fun t ↦ powerMeanTwo s ‖rieszPlus p (lt_trans (by norm_num) hp1) f t‖
        ‖rieszMinus p (lt_trans (by norm_num) hp1) f t‖)
      (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))).toReal ≤
      (1 / (2 * Real.cos (Real.pi / (2 * p)))) * ‖f‖ := by
  have hp : 1 < p := lt_trans (by norm_num) hp1
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_lt hp⟩
  set s₀ : ℝ := rieszConjExp p
  have hs₀ : 1 < s₀ := by linarith [rieszConjExp_mem_Ioo_two_four hp1 hp2]
  have hdense := dense_span_fourierLp p hp
  have hcontL := continuous_toReal_eLpNorm_powerMeanTwo hp hs₀
  have hcontR : Continuous (fun g : Lp ℂ (ENNReal.ofReal p) μT ↦
      (1 / (2 * Real.cos (Real.pi / (2 * p)))) * ‖g‖) :=
    continuous_const.mul continuous_norm
  have hsub : (Submodule.span ℂ
      (Set.range (@fourierLp 1 _ (ENNReal.ofReal p) ⟨one_le_ofReal_of_one_lt hp⟩)) :
        Set (Lp ℂ (ENNReal.ofReal p) μT)) ⊆
      {g | (eLpNorm (fun t ↦ powerMeanTwo s₀ ‖rieszPlus p hp g t‖ ‖rieszMinus p hp g t‖)
        (ENNReal.ofReal p) μT).toReal ≤ (1 / (2 * Real.cos (Real.pi / (2 * p)))) * ‖g‖} := by
    intro g hg
    rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hg
    obtain ⟨c, rfl⟩ := hg
    change (eLpNorm (fun t ↦ powerMeanTwo s₀ ‖rieszPlus p hp (c.sum _) t‖
        ‖rieszMinus p hp (c.sum _) t‖) (ENNReal.ofReal p) μT).toReal ≤ _
    rw [Finsupp.sum]
    convert trigPoly_direct_riesz_of_hvF_nonneg hp1 hp2 hF c.support c
  have hclosed : IsClosed
      {g : Lp ℂ (ENNReal.ofReal p) μT |
        (eLpNorm (fun t ↦ powerMeanTwo s₀ ‖rieszPlus p hp g t‖ ‖rieszMinus p hp g t‖)
          (ENNReal.ofReal p) μT).toReal ≤ (1 / (2 * Real.cos (Real.pi / (2 * p)))) * ‖g‖} :=
    isClosed_le hcontL hcontR
  have hs₀_ineq :
      (eLpNorm (fun t ↦ powerMeanTwo s₀ ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
        (ENNReal.ofReal p) μT).toReal ≤ (1 / (2 * Real.cos (Real.pi / (2 * p)))) * ‖f‖ :=
    (hdense.closure_eq ▸ closure_minimal hsub hclosed) (Set.mem_univ f)
  have hmono_eLp :
      eLpNorm (fun t ↦ powerMeanTwo s ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
        (ENNReal.ofReal p) μT ≤
      eLpNorm (fun t ↦ powerMeanTwo s₀ ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
        (ENNReal.ofReal p) μT := by
    refine eLpNorm_mono_real (memLp_powerMeanTwo_riesz hp hs1 f).aestronglyMeasurable fun t ↦ ?_
    rw [Real.norm_of_nonneg (powerMeanTwo_nonneg s _ _)]
    exact powerMeanTwo_mono hs1 hs2 _ _
  have hmono := ENNReal.toReal_mono
    (memLp_powerMeanTwo_riesz hp (by linarith) f).eLpNorm_lt_top.ne hmono_eLp
  exact hmono.trans hs₀_ineq

/-- Conditional direct Riesz inequality for `4 / 3 < p < 2` and `0 < s ≤ rieszConjExp p`,
assuming `hvF r p (rieszConjExp p) ≥ 0` on `[0, 1]`. -/
theorem direct_riesz_of_hvF_nonneg {p s : ℝ} (hp1 : 4 / 3 < p) (hp2 : p < 2)
    (hs1 : 0 < s) (hs2 : s ≤ rieszConjExp p)
    (hF : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ hvF r p (rieszConjExp p))
    (f : Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))) :
    (eLpNorm (fun t ↦
        (‖rieszPlus p (lt_trans (by norm_num) hp1) f t‖ ^ s +
          ‖rieszMinus p (lt_trans (by norm_num) hp1) f t‖ ^ s) ^ (1 / s))
      (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))).toReal ≤
      rieszOptConst s p * ‖f‖ := by
  have hp : 1 < p := lt_trans (by norm_num) hp1
  rw [eLpNorm_rpow_add_rpow_eq_two_rpow_mul_powerMeanTwo hp f]
  have hpm := direct_riesz_powerMean_of_hvF_nonneg hp1 hp2 hs1 hs2 hF f
  calc (2 : ℝ) ^ (1 / s) *
        (eLpNorm (fun t ↦ powerMeanTwo s ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
          (ENNReal.ofReal p) μT).toReal
      ≤ (2 : ℝ) ^ (1 / s) * ((1 / (2 * Real.cos (Real.pi / (2 * p)))) * ‖f‖) :=
        mul_le_mul_of_nonneg_left hpm (Real.rpow_nonneg zero_le_two _)
    _ = rieszOptConst s p * ‖f‖ := by simp only [rieszOptConst_apply]; ring

/-- Conditional reverse Riesz inequality in power-mean form for `2 < p < 4` and
`rieszConjExp p ≤ s`, assuming `hvF r p (rieszConjExp p) ≤ 0` on `[0, 1]`. -/
theorem reverse_riesz_powerMean_of_hvF_nonpos {p s : ℝ} (hp1 : 2 < p) (hp2 : p < 4)
    (hs : rieszConjExp p ≤ s)
    (hF : ∀ r ∈ Set.Icc (0 : ℝ) 1, hvF r p (rieszConjExp p) ≤ 0)
    (f : Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))) :
    ‖f‖ ≤
      (2 * Real.cos (Real.pi / (2 * p))) *
        (eLpNorm (fun t ↦ powerMeanTwo s ‖rieszPlus p (lt_trans (by norm_num) hp1) f t‖
            ‖rieszMinus p (lt_trans (by norm_num) hp1) f t‖)
          (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))).toReal := by
  have hp : 1 < p := lt_trans (by norm_num) hp1
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_lt hp⟩
  set s₀ : ℝ := rieszConjExp p
  have hs₀ : 1 < s₀ := by linarith [rieszConjExp_mem_Ioo_four_thirds_two hp1 hp2]
  have hs₀_pos : 0 < s₀ := by linarith
  have hs1 : 0 < s := lt_of_lt_of_le hs₀_pos hs
  have hdense := dense_span_fourierLp p hp
  have hcontL := continuous_toReal_eLpNorm_powerMeanTwo hp hs₀
  have hcontR : Continuous (fun g : Lp ℂ (ENNReal.ofReal p) μT ↦
      (2 * Real.cos (Real.pi / (2 * p))) *
        (eLpNorm (fun t ↦ powerMeanTwo s₀ ‖rieszPlus p hp g t‖ ‖rieszMinus p hp g t‖)
          (ENNReal.ofReal p) μT).toReal) :=
    continuous_const.mul hcontL
  have hsub : (Submodule.span ℂ
      (Set.range (@fourierLp 1 _ (ENNReal.ofReal p) ⟨one_le_ofReal_of_one_lt hp⟩)) :
        Set (Lp ℂ (ENNReal.ofReal p) μT)) ⊆
      {g | ‖g‖ ≤ (2 * Real.cos (Real.pi / (2 * p))) *
        (eLpNorm (fun t ↦ powerMeanTwo s₀ ‖rieszPlus p hp g t‖ ‖rieszMinus p hp g t‖)
          (ENNReal.ofReal p) μT).toReal} := by
    intro g hg
    rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hg
    obtain ⟨c, rfl⟩ := hg
    change _ ≤ (2 * Real.cos (Real.pi / (2 * p))) *
      (eLpNorm (fun t ↦ powerMeanTwo s₀ ‖rieszPlus p hp (c.sum _) t‖
        ‖rieszMinus p hp (c.sum _) t‖) (ENNReal.ofReal p) μT).toReal
    rw [Finsupp.sum]
    convert trigPoly_reverse_riesz_of_hvF_nonpos hp1 hp2 hF c.support c
  have hclosed : IsClosed
      {g : Lp ℂ (ENNReal.ofReal p) μT | ‖g‖ ≤ (2 * Real.cos (Real.pi / (2 * p))) *
        (eLpNorm (fun t ↦ powerMeanTwo s₀ ‖rieszPlus p hp g t‖ ‖rieszMinus p hp g t‖)
          (ENNReal.ofReal p) μT).toReal} :=
    isClosed_le continuous_norm hcontR
  have hs₀_ineq : ‖f‖ ≤ (2 * Real.cos (Real.pi / (2 * p))) *
      (eLpNorm (fun t ↦ powerMeanTwo s₀ ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
        (ENNReal.ofReal p) μT).toReal :=
    (hdense.closure_eq ▸ closure_minimal hsub hclosed) (Set.mem_univ f)
  have hmono_eLp :
      eLpNorm (fun t ↦ powerMeanTwo s₀ ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
        (ENNReal.ofReal p) μT ≤
      eLpNorm (fun t ↦ powerMeanTwo s ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
        (ENNReal.ofReal p) μT := by
    refine eLpNorm_mono_real (memLp_powerMeanTwo_riesz hp hs₀_pos f).aestronglyMeasurable fun t ↦ ?_
    rw [Real.norm_of_nonneg (powerMeanTwo_nonneg s₀ _ _)]
    exact powerMeanTwo_mono hs₀_pos hs _ _
  have hmono := ENNReal.toReal_mono (memLp_powerMeanTwo_riesz hp hs1 f).eLpNorm_lt_top.ne hmono_eLp
  exact hs₀_ineq.trans (mul_le_mul_of_nonneg_left hmono
    (mul_pos zero_lt_two (cos_pi_div_two_mul_pos hp)).le)

/-- Conditional reverse Riesz inequality for `2 < p < 4` and `rieszConjExp p ≤ s`,
assuming `hvF r p (rieszConjExp p) ≤ 0` on `[0, 1]`. -/
theorem reverse_riesz_of_hvF_nonpos {p s : ℝ} (hp1 : 2 < p) (hp2 : p < 4)
    (hs : rieszConjExp p ≤ s)
    (hF : ∀ r ∈ Set.Icc (0 : ℝ) 1, hvF r p (rieszConjExp p) ≤ 0)
    (f : Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))) :
    ‖f‖ ≤
      reverseRieszOptConst s p *
        (eLpNorm (fun t ↦
            (‖rieszPlus p (lt_trans (by norm_num) hp1) f t‖ ^ s +
              ‖rieszMinus p (lt_trans (by norm_num) hp1) f t‖ ^ s) ^ (1 / s))
          (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))).toReal := by
  have hp : 1 < p := lt_trans (by norm_num) hp1
  rw [eLpNorm_rpow_add_rpow_eq_two_rpow_mul_powerMeanTwo hp f]
  have hpm := reverse_riesz_powerMean_of_hvF_nonpos hp1 hp2 hs hF f
  have hconst : reverseRieszOptConst s p * (2 : ℝ) ^ (1 / s) =
      2 * Real.cos (Real.pi / (2 * p)) := by
    simp only [reverseRieszOptConst_apply]
    rw [mul_right_comm, ← Real.rpow_add zero_lt_two, sub_add_cancel, Real.rpow_one]
  calc ‖f‖
      ≤ (2 * Real.cos (Real.pi / (2 * p))) *
          (eLpNorm (fun t ↦ powerMeanTwo s ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
            (ENNReal.ofReal p) μT).toReal := hpm
    _ = reverseRieszOptConst s p * ((2 : ℝ) ^ (1 / s) *
          (eLpNorm (fun t ↦ powerMeanTwo s ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
            (ENNReal.ofReal p) μT).toReal) := by
        rw [← hconst, mul_assoc]

end Papers.arxiv_2408_17093

end
