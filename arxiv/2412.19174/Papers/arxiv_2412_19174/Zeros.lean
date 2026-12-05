module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergő Nemes, "Asymptotic expansions for the
   generalised trigonometric integral and its zeros", arXiv:2412.19174,
   https://arxiv.org/abs/2412.19174, DOI: https://doi.org/10.1016/j.jmaa.2025.129463. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CosineIntegral.Zeros
public import PaperLib.Analysis.SpecialFunctions.SineIntegral
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
public import Papers.arxiv_2412_19174.Defs
public import Papers.arxiv_2412_19174.InverseAsymptotics
public import Papers.arxiv_2412_19174.PhaseBasic
public import Papers.arxiv_2412_19174.PhaseInverse
public import Papers.arxiv_2412_19174.ReversionCoefficients

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2412_19174.PhaseAsymptotics

/-!
# Positive Zeros `z_κ(a)` of `ti(a, z, α)`, Enveloping Asymptotics, and Comparisons

This module formalizes Section 1 and Section 4 zero theory (`paper.tex:203-231, 244-250`) of
Gergő Nemes, *Asymptotic expansions for the generalised trigonometric integral and its zeros*,
`arXiv:2412.19174`, under standard Lean axioms.

## Main declarations

- `tendsto_shiftedPhase_Ioi_atTop`, `tendsto_phase_Ioi_atTop`, `image_phase_Ioi_eq`,
  `image_shiftedPhase_Ioi_eq`, `bijOn_phase_Ioi`, `bijOn_shiftedPhase_Ioi`: bijectivity of
  `φ(a, ·)` onto `(π / 4 * (a + |a|), ∞)` and `Φ(a, ·)` onto `(π / 4 * (a + |a| - 2), ∞)`
  (`paper.tex:204-207`).
- `continuousOn_inversePhase_Ioi_threshold`, `inversePhase_pos_of_gt`,
  `shiftedPhase_inversePhase_real`, `inversePhase_shiftedPhase_real`: real properties of `X(a, w)`
  on `w > π / 4 * (a + |a| - 2)` (`paper.tex:219`).
- `inversePhase_not_monoOn_left_counterexample`, `inversePhase_not_monotoneOn_left`: Erratum #4
  counterexample refuting the printed claim (`paper.tex:219`) that `X(a, w)` is strictly
  monotonically increasing in `a`.
- `tiZeroKappa`, `tiZero`, `tiZeroKappa_pos`, `tiZeroKappa_strictMonoOn`,
  `shiftedPhase_tiZeroKappa`, `phase_tiZeroKappa`, `ti_tiZero_eq_zero`,
  `ti_eq_zero_iff_exists_tiZero`, `tiZero_strictMonoOn`, `tiZero_starting_index`,
  `tiZero_zero_left_zero_eq_cosineIntegralZero`, `sineIntegral_tiZero_half`: complete
  classification of positive real zeros of `ti(a, ·, α)` for `a < 1`, indexing starting at
  `k = -1` or `k = 0`, and classical cosine/sine integral identifications (`\eqref{kcond}`,
  `\eqref{Xrelation}`).
- `tiZeroKappa_eq_trunc`, `tiZeroKappa_enveloping`, `tiZeroKappa_even_lt`, `tiZeroKappa_lt_odd`,
  `tiZeroKappa_asymptotic_bound`: enveloping asymptotic expansion `\eqref{zasymp}` of `z_κ(a)`.
- `lsva2016UpperBound`, `tiZeroKappa_n1_gt_lsva2016UpperBound`,
  `tiZeroKappa_n2_lt_lsva2016UpperBound`, `tiZeroKappa_lt_n3_lt_lsva2016UpperBound`: comparisons
  with the Lobo-Segura–Villalobos-Arias (2016) upper bound (`paper.tex:246-250`).

## Formalization Notes

- At `paper.tex:219`, the paper asserts that `X(a, w)` is strictly monotonically increasing in both
  `a` and `w`. In fact `X(a, w) = w + (1 - a) / w + O(w⁻³)` decreases with `a`; we record this
  via `inversePhase_not_monoOn_left_counterexample` (`a₁ = 0 < a₂ = 1 / 2`, `w = 4`).
-/

public section

namespace Papers.arxiv_2412_19174

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Real

/-! ### 1. Positive-real range of `φ` and `Φ`, and real properties of `X(a, w)` -/

section RealBijection

/-- For `a < 1`, `(shiftedPhase a (x : ℂ)).re → +∞` as `x → +∞`. -/
theorem tendsto_shiftedPhase_Ioi_atTop {a : ℝ} (ha : a < 1) :
    Tendsto (fun x : ℝ ↦ (shiftedPhase a (x : ℂ)).re) atTop atTop := by
  have hre : Tendsto (fun x : ℝ ↦ (shiftedPhase a (x : ℂ)).re - x) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.sub_re, Complex.ofReal_re, Complex.zero_re] using
      Complex.continuous_re.continuousAt.tendsto.comp (tendsto_shiftedPhase_sub_id_Ioi ha)
  have hsum : Tendsto (fun x : ℝ ↦ ((shiftedPhase a (x : ℂ)).re - x) + x) atTop atTop :=
    hre.add_atTop tendsto_id
  simpa only [sub_add_cancel] using hsum

/-- For `a < 1`, `(phase a (x : ℂ)).re → +∞` as `x → +∞` (`paper.tex:205`). -/
theorem tendsto_phase_Ioi_atTop {a : ℝ} (ha : a < 1) :
    Tendsto (fun x : ℝ ↦ (phase a (x : ℂ)).re) atTop atTop := by
  have h := (tendsto_shiftedPhase_Ioi_atTop ha).atTop_add (tendsto_const_nhds (x := Real.pi / 2))
  refine h.congr fun x ↦ ?_
  simp only [shiftedPhase_def, Complex.sub_re, Complex.div_ofNat_re, Complex.ofReal_re,
    sub_add_cancel]

private lemma image_phase_Ioi_subset {a : ℝ} (ha : a < 1) :
    (fun x : ℝ ↦ (phase a (x : ℂ)).re) '' Ioi 0 ⊆ Ioi (Real.pi / 4 * (a + |a|)) := by
  rintro _ ⟨x, hx, rfl⟩
  have hlt := strictMonoOn_phase_Ici ha le_rfl (le_of_lt hx) hx
  have h0 : (phase a ((0 : ℝ) : ℂ)).re = Real.pi / 4 * (a + |a|) := by
    rw [Complex.ofReal_zero, phase_zero_right, Complex.ofReal_re]
  change Real.pi / 4 * (a + |a|) < (phase a (x : ℂ)).re
  linarith

/-- Exact image of `(0, ∞)` under `x ↦ φ(a, x)` (`paper.tex:204-207`). -/
theorem image_phase_Ioi_eq {a : ℝ} (ha : a < 1) :
    (fun x : ℝ ↦ (phase a (x : ℂ)).re) '' Ioi 0 = Ioi (Real.pi / 4 * (a + |a|)) := by
  refine Subset.antisymm (image_phase_Ioi_subset ha) fun y hy ↦ ?_
  have h0 : Tendsto (fun x : ℝ ↦ (phase a (x : ℂ)).re) (𝓝[>] 0)
      (𝓝 (Real.pi / 4 * (a + |a|))) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      Complex.continuous_re.continuousAt.tendsto.comp (tendsto_phase_nhdsGT_zero ha)
  obtain ⟨x₁, hx₁_lt, hx₁_pos⟩ :=
    ((h0.eventually (gt_mem_nhds hy)).and eventually_mem_nhdsWithin).exists
  obtain ⟨X₂, hX₂⟩ :=
    eventually_atTop.mp ((tendsto_phase_Ioi_atTop ha).eventually (eventually_gt_atTop y))
  set x₂ : ℝ := max x₁ X₂
  have hx₂_gt : y < (phase a (x₂ : ℂ)).re := hX₂ x₂ (le_max_right x₁ X₂)
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc (le_max_left x₁ X₂)
    (Complex.continuous_re.comp_continuousOn ((continuousOn_phase_re_nonneg ha).comp
      Complex.continuous_ofReal.continuousOn fun t ht ↦ by
        change 0 ≤ (t : ℂ).re
        simpa using (hx₁_pos.trans_le ht.1).le)) ⟨hx₁_lt.le, hx₂_gt.le⟩
  exact ⟨x, hx₁_pos.trans_le hx_mem.1, hx_eq⟩

/-- Exact image of `(0, ∞)` under `x ↦ Φ(a, x)` (`paper.tex:204-207`). -/
theorem image_shiftedPhase_Ioi_eq {a : ℝ} (ha : a < 1) :
    (fun x : ℝ ↦ (shiftedPhase a (x : ℂ)).re) '' Ioi 0 =
      Ioi (Real.pi / 4 * (a + |a| - 2)) := by
  ext y
  have heq : (fun x : ℝ ↦ (shiftedPhase a (x : ℂ)).re) =
      fun x : ℝ ↦ (phase a (x : ℂ)).re - Real.pi / 2 := by
    ext x
    simp only [shiftedPhase_def, Complex.sub_re, Complex.div_ofNat_re, Complex.ofReal_re]
  rw [heq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hmem : (phase a (x : ℂ)).re ∈ Ioi (Real.pi / 4 * (a + |a|)) :=
      (image_phase_Ioi_eq ha) ▸ ⟨x, hx, rfl⟩
    change Real.pi / 4 * (a + |a| - 2) < (phase a (x : ℂ)).re - Real.pi / 2
    have hlt : Real.pi / 4 * (a + |a|) < (phase a (x : ℂ)).re := hmem
    linarith
  · intro hy
    change Real.pi / 4 * (a + |a| - 2) < y at hy
    have hy' : y + Real.pi / 2 ∈ Ioi (Real.pi / 4 * (a + |a|)) := by
      change Real.pi / 4 * (a + |a|) < y + Real.pi / 2
      linarith
    rw [← image_phase_Ioi_eq ha] at hy'
    obtain ⟨x, hx, hxq⟩ := hy'
    exact ⟨x, hx, by linarith⟩

/-- For `a < 1`, `x ↦ (phase a x).re` maps `(0, ∞)` bijectively onto `(π / 4 * (a + |a|), ∞)`
(`paper.tex:204-207`). -/
theorem bijOn_phase_Ioi {a : ℝ} (ha : a < 1) :
    BijOn (fun x : ℝ ↦ (phase a (x : ℂ)).re) (Ioi 0) (Ioi (Real.pi / 4 * (a + |a|))) :=
  ⟨fun x hx ↦ (image_phase_Ioi_eq ha) ▸ ⟨x, hx, rfl⟩, (strictMonoOn_phase_Ioi ha).injOn,
    fun _ hy ↦ (image_phase_Ioi_eq ha) ▸ hy⟩

/-- For `a < 1`, `x ↦ (shiftedPhase a x).re` maps `(0, ∞)` bijectively onto
`(π / 4 * (a + |a| - 2), ∞)` (`paper.tex:207, 219`). -/
theorem bijOn_shiftedPhase_Ioi {a : ℝ} (ha : a < 1) :
    BijOn (fun x : ℝ ↦ (shiftedPhase a (x : ℂ)).re) (Ioi 0)
      (Ioi (Real.pi / 4 * (a + |a| - 2))) :=
  ⟨fun x hx ↦ (image_shiftedPhase_Ioi_eq ha) ▸ ⟨x, hx, rfl⟩,
    (strictMonoOn_shiftedPhase_Ioi ha).injOn,
    fun _ hy ↦ (image_shiftedPhase_Ioi_eq ha) ▸ hy⟩

private lemma ofReal_mem_image_shiftedPhase {a w : ℝ} (ha : a < 1)
    (hw : Real.pi / 4 * (a + |a| - 2) < w) :
    (w : ℂ) ∈ shiftedPhase a '' {z : ℂ | 0 < z.re} := by
  rw [image_shiftedPhase_re_pos_eq ha]
  change boundaryCurveRe a ha (w : ℂ).im < (w : ℂ).re
  simpa only [Complex.ofReal_im, Complex.ofReal_re, boundaryCurveRe_zero ha] using hw

/-- For `a < 1`, `w ↦ (inversePhase a w).re` is continuous on `(π / 4 * (a + |a| - 2), ∞)`
(`paper.tex:219`). -/
theorem continuousOn_inversePhase_Ioi_threshold {a : ℝ} (ha : a < 1) :
    ContinuousOn (fun w : ℝ ↦ (inversePhase a (w : ℂ)).re) (Ioi (Real.pi / 4 * (a + |a| - 2))) :=
  Complex.continuous_re.comp_continuousOn
    ((differentiableOn_inversePhase_image ha).continuousOn.comp
      Complex.continuous_ofReal.continuousOn fun _ hw ↦ ofReal_mem_image_shiftedPhase ha hw)

/-- For `a < 1` and `w > π / 4 * (a + |a| - 2)`, `(inversePhase a w).re > 0` (`paper.tex:219`). -/
theorem inversePhase_pos_of_gt {a w : ℝ} (ha : a < 1) (hw : Real.pi / 4 * (a + |a| - 2) < w) :
    0 < (inversePhase a (w : ℂ)).re :=
  re_inversePhase_pos (ofReal_mem_image_shiftedPhase ha hw)

/-- Real-axis right-inverse identity `Φ(a, X(a, w)) = w` for `w > π / 4 * (a + |a| - 2)`. -/
theorem shiftedPhase_inversePhase_real {a w : ℝ} (ha : a < 1)
    (hw : Real.pi / 4 * (a + |a| - 2) < w) :
    shiftedPhase a (((inversePhase a (w : ℂ)).re : ℝ) : ℂ) = (w : ℂ) := by
  have him : inversePhase a (w : ℂ) = (((inversePhase a (w : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [inversePhase_im_eq_zero ha hw])
  rw [← him]
  exact shiftedPhase_inversePhase (ofReal_mem_image_shiftedPhase ha hw)

/-- Real-axis left-inverse identity `X(a, Φ(a, x)) = x` for `x > 0`. -/
theorem inversePhase_shiftedPhase_real {a x : ℝ} (ha : a < 1) (hx : 0 < x) :
    (inversePhase a (((shiftedPhase a (x : ℂ)).re : ℝ) : ℂ)).re = x := by
  have him : shiftedPhase a (x : ℂ) = (((shiftedPhase a (x : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [shiftedPhase_im_eq_zero ha hx.le])
  have hx_re : 0 < (x : ℂ).re := by simpa using hx
  rw [← him, inversePhase_shiftedPhase ha hx_re, Complex.ofReal_re]

end RealBijection

/-! ### 2. Erratum #4: Counterexample to `a`-monotonicity of `X(a, w)` (`paper.tex:219`) -/

section Erratum4

/-- Counterexample refuting the printed claim (`paper.tex:219`) that `X(a, w)` is strictly
monotonically increasing in `a`: at `a₁ = 0 < a₂ = 1 / 2 < 1` and `w = 4`,
`X(1 / 2, 4) < 33 / 8 < 25 / 6 < X(0, 4)`. -/
theorem inversePhase_not_monoOn_left_counterexample :
    (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 ∧ (1 / 2 : ℝ) < 1 ∧
      (inversePhase (1 / 2) (4 : ℂ)).re < (inversePhase 0 (4 : ℂ)).re := by
  refine ⟨by norm_num, zero_lt_one, by norm_num, ?_⟩
  have hc1 : inversePhaseCoeff 1 (1 - (0 : ℝ)) = 16 := by
    rw [show (1 - (0 : ℝ)) = 1 by norm_num, inversePhaseCoeff_def, inversePhasePoly_one,
      map_add, map_add, map_pow, map_mul, map_mul, map_ofNat, map_ofNat, Polynomial.aeval_X]
    norm_num
  have htr0 := congrArg Complex.re (inversePhase_eq_trunc 1 0 (4 : ℂ))
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, Nat.cast_zero, mul_zero,
    zero_add, div_one, pow_one, Complex.add_re,
    show ((4 : ℂ) : ℂ).re = 4 from rfl,
    show ((inversePhaseCoeff 0 (1 - 0) : ℝ) : ℂ) = (1 : ℂ) by simp, Complex.one_re,
    Complex.div_ofNat_re] at htr0
  have henv0 := inversePhaseRemainder_enveloping 1 (a := 0) zero_lt_one (by norm_num : (0 : ℝ) < 4)
  have hrem0 : -(1 / 12 : ℝ) < (inversePhaseRemainder 1 0 (4 : ℂ)).re := by
    have hlt := (abs_lt.mp henv0.1).1
    rw [hc1] at hlt
    norm_num at hlt
    exact hlt
  have hlo : (25 / 6 : ℝ) < (inversePhase 0 (4 : ℂ)).re := by
    norm_num at htr0
    linarith
  have htr12 := congrArg Complex.re (inversePhase_eq_trunc 0 (1 / 2) (4 : ℂ))
  simp only [Finset.range_zero, Finset.sum_empty, add_zero, Complex.add_re,
    show ((4 : ℂ) : ℂ).re = 4 from rfl] at htr12
  have henv12 :=
    inversePhaseRemainder_enveloping 0 (a := 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 4)
  have hrem12 : (inversePhaseRemainder 0 (1 / 2) (4 : ℂ)).re < 1 / 8 := by
    have hlt := (abs_lt.mp henv12.1).2
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, inversePhaseCoeff_zero] at hlt
    norm_num at hlt
    exact hlt
  have hhi : (inversePhase (1 / 2) (4 : ℂ)).re < 33 / 8 := by linarith
  linarith

/-- For `w = 4`, `a ↦ (inversePhase a (4 : ℂ)).re` is NOT monotone on `Iio 1` (`paper.tex:219`). -/
theorem inversePhase_not_monotoneOn_left :
    ¬ MonotoneOn (fun a : ℝ ↦ (inversePhase a (4 : ℂ)).re) (Iio 1) := by
  intro hm
  obtain ⟨h0_lt, h01, h12, hlt⟩ := inversePhase_not_monoOn_left_counterexample
  have hle := hm (show (0 : ℝ) ∈ Iio 1 from h01) (show (1 / 2 : ℝ) ∈ Iio 1 from h12) h0_lt.le
  linarith

end Erratum4

/-! ### 3. Zero classification `z_κ(a)` and classical cosine/sine integral zeros -/

section ZeroClassification

/-- Real zero parametrization `z_κ(a) = X(a, π * κ)` (`\eqref{Xrelation}`, `paper.tex:221`). -/
noncomputable def tiZeroKappa (a κ : ℝ) : ℝ :=
  (inversePhase a ((Real.pi * κ : ℝ) : ℂ)).re

/-- Unfolding lemma for `tiZeroKappa`. -/
theorem tiZeroKappa_def (a κ : ℝ) :
    tiZeroKappa a κ = (inversePhase a ((Real.pi * κ : ℝ) : ℂ)).re := by
  with_unfolding_all rfl

/-- Indexed positive zero `z_{k + α}(a) = X(a, π * (k + α))` (`paper.tex:215-221`). -/
noncomputable def tiZero (a α : ℝ) (k : ℤ) : ℝ :=
  tiZeroKappa a ((k : ℝ) + α)

/-- Unfolding lemma for `tiZero`. -/
theorem tiZero_def (a α : ℝ) (k : ℤ) : tiZero a α k = tiZeroKappa a ((k : ℝ) + α) := by
  with_unfolding_all rfl

/-- Positivity `z_κ(a) > 0` for `a < 1` and `κ > (a + |a| - 2) / 4` (`paper.tex:219`). -/
theorem tiZeroKappa_pos {a κ : ℝ} (ha : a < 1) (hκ : (a + |a| - 2) / 4 < κ) :
    0 < tiZeroKappa a κ := by
  rw [tiZeroKappa_def]
  exact inversePhase_pos_of_gt ha (by nlinarith [Real.pi_pos])

/-- Strict monotonicity of `κ ↦ z_κ(a)` on `((a + |a| - 2) / 4, ∞)` (`paper.tex:215`). -/
theorem tiZeroKappa_strictMonoOn {a : ℝ} (ha : a < 1) :
    StrictMonoOn (tiZeroKappa a) (Ioi ((a + |a| - 2) / 4)) := by
  intro κ₁ hκ₁ κ₂ hκ₂ hlt
  have h1 : Real.pi * κ₁ ∈ Ioi (Real.pi / 4 * (a + |a| - 2)) := by
    change (a + |a| - 2) / 4 < κ₁ at hκ₁
    change Real.pi / 4 * (a + |a| - 2) < Real.pi * κ₁
    nlinarith [Real.pi_pos]
  have h2 : Real.pi * κ₂ ∈ Ioi (Real.pi / 4 * (a + |a| - 2)) := by
    change (a + |a| - 2) / 4 < κ₂ at hκ₂
    change Real.pi / 4 * (a + |a| - 2) < Real.pi * κ₂
    nlinarith [Real.pi_pos]
  rw [tiZeroKappa_def, tiZeroKappa_def]
  exact strictMonoOn_inversePhase_Ioi ha h1 h2 (mul_lt_mul_of_pos_left hlt Real.pi_pos)

/-- Shifted-phase identity `Φ(a, z_κ(a)) = π * κ` (`paper.tex:217`). -/
theorem shiftedPhase_tiZeroKappa {a κ : ℝ} (ha : a < 1) (hκ : (a + |a| - 2) / 4 < κ) :
    shiftedPhase a (tiZeroKappa a κ : ℂ) = ((Real.pi * κ : ℝ) : ℂ) := by
  rw [tiZeroKappa_def]
  exact shiftedPhase_inversePhase_real ha (by nlinarith [Real.pi_pos])

/-- Phase identity `φ(a, z_κ(a)) = π * (κ + 1 / 2)` (`paper.tex:209, 217`). -/
theorem phase_tiZeroKappa {a κ : ℝ} (ha : a < 1) (hκ : (a + |a| - 2) / 4 < κ) :
    phase a (tiZeroKappa a κ : ℂ) = ((Real.pi * (κ + 1 / 2) : ℝ) : ℂ) := by
  have h := shiftedPhase_tiZeroKappa ha hκ
  rw [shiftedPhase_def, sub_eq_iff_eq_add] at h
  rw [h]
  push_cast
  ring

/-- Every `tiZero a α k` satisfying `\eqref{kcond}` is a positive zero of `ti a · α`
(`paper.tex:211-216`). -/
theorem ti_tiZero_eq_zero {a α : ℝ} {k : ℤ} (ha : a < 1)
    (hk : (a + |a| - 2) / 4 < (k : ℝ) + α) :
    ti (a : ℂ) (tiZero a α k : ℂ) α = 0 := by
  have hx : 0 < tiZero a α k := tiZeroKappa_pos ha hk
  rw [ti_eq_modulus_mul_cos_phase ha hx α, tiZero_def, phase_tiZeroKappa ha hk]
  have harg : ((Real.pi * ((k : ℝ) + α + 1 / 2) : ℝ) : ℂ) - Real.pi * (α : ℂ) =
      (((k : ℝ) * Real.pi + Real.pi / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg, ← Complex.ofReal_cos,
    show (k : ℝ) * Real.pi + Real.pi / 2 = ((2 * (k : ℝ) + 1) * Real.pi / 2) by ring,
    Real.cos_eq_zero_iff.mpr ⟨k, rfl⟩, Complex.ofReal_zero, mul_zero]

/-- Complete classification of positive real zeros of `ti(a, ·, α)` for `a < 1`
(`paper.tex:207-216`). -/
theorem ti_eq_zero_iff_exists_tiZero {a α x : ℝ} (ha : a < 1) (hx : 0 < x) :
    ti (a : ℂ) (x : ℂ) α = 0 ↔
      ∃ k : ℤ, (a + |a| - 2) / 4 < (k : ℝ) + α ∧ x = tiZero a α k := by
  constructor
  · intro hti
    rw [ti_eq_modulus_mul_cos_phase ha hx α] at hti
    have hcos0 : Complex.cos (phase a (x : ℂ) - Real.pi * α) = 0 :=
      (mul_eq_zero.mp hti).resolve_left (Complex.ofReal_ne_zero.mpr (modulus_pos ha hx).ne')
    have him : phase a (x : ℂ) = (((phase a (x : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext rfl (phase_im_eq_zero ha hx.le)
    rw [him, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_cos,
      Complex.ofReal_eq_zero] at hcos0
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos0
    have hsh : (shiftedPhase a (x : ℂ)).re = Real.pi * ((k : ℝ) + α) := by
      rw [shiftedPhase_def, Complex.sub_re, Complex.div_ofNat_re, Complex.ofReal_re]
      linarith
    have hk_cond : (a + |a| - 2) / 4 < (k : ℝ) + α := by
      have hmem : (shiftedPhase a (x : ℂ)).re ∈ Ioi (Real.pi / 4 * (a + |a| - 2)) :=
        (image_shiftedPhase_Ioi_eq ha) ▸ ⟨x, hx, rfl⟩
      rw [hsh] at hmem
      change Real.pi / 4 * (a + |a| - 2) < Real.pi * ((k : ℝ) + α) at hmem
      nlinarith [Real.pi_pos]
    refine ⟨k, hk_cond, ?_⟩
    rw [tiZero_def, tiZeroKappa_def, ← hsh]
    exact (inversePhase_shiftedPhase_real ha hx).symm
  · rintro ⟨k, hk, rfl⟩
    exact ti_tiZero_eq_zero ha hk

/-- Strict monotonicity of the admissible zero sequence `k ↦ tiZero a α k` (`paper.tex:215`). -/
theorem tiZero_strictMonoOn {a α : ℝ} (ha : a < 1) :
    StrictMonoOn (tiZero a α) {k : ℤ | (a + |a| - 2) / 4 < (k : ℝ) + α} := by
  intro k₁ hk₁ k₂ hk₂ hlt
  rw [tiZero_def, tiZero_def]
  exact tiZeroKappa_strictMonoOn ha (by change (a + |a| - 2) / 4 < (k₁ : ℝ) + α; exact hk₁)
    (by change (a + |a| - 2) / 4 < (k₂ : ℝ) + α; exact hk₂)
    (by have : (k₁ : ℝ) < k₂ := Int.cast_lt.mpr hlt; linarith)

/-- Exact starting-index characterization (`\eqref{kcond}`, `paper.tex:215`): for `a < 1` and
`0 ≤ α < 1`, the admissible integer indices `k : ℤ` begin at `k = -1` if
`(a + |a| - 2) / 4 - α < -1`, and at `k = 0` otherwise. -/
theorem tiZero_starting_index {a α : ℝ} (ha : a < 1) (hα0 : 0 ≤ α) (hα1 : α < 1) (k : ℤ) :
    (a + |a| - 2) / 4 < (k : ℝ) + α ↔
      (if (a + |a| - 2) / 4 - α < -1 then (-1 : ℤ) ≤ k else (0 : ℤ) ≤ k) := by
  have h2 : a + |a| < 2 := by
    rcases le_or_gt a 0 with ha0 | ha0
    · rw [abs_of_nonpos ha0, add_neg_cancel]; exact two_pos
    · rw [abs_of_pos ha0]; linarith
  have h0 : 0 ≤ a + |a| := neg_le_iff_add_nonneg'.mp (neg_le_abs a)
  split_ifs with hstart
  · constructor
    · intro hk
      by_contra hlt
      push Not at hlt
      have hk2 : (k : ℝ) ≤ -2 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      linarith
    · intro hk
      rcases eq_or_lt_of_le hk with rfl | hgt
      · push_cast; linarith
      · have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
        linarith
  · push Not at hstart
    constructor
    · intro hk
      by_contra hlt
      push Not at hlt
      have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      linarith
    · intro hk
      have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast hk
      linarith

/-- Identification `c_k = z_k(0)` (`paper.tex:216`) for the positive zeros of
`Real.cosineIntegral`. -/
theorem tiZero_zero_left_zero_eq_cosineIntegralZero (k : ℕ) :
    tiZero 0 0 (k : ℤ) = Real.cosineIntegralZero k := by
  rw [tiZero_def, tiZeroKappa_def, Int.cast_natCast, add_zero]
  have hph := phase_zero_cosineIntegralZero k
  have hsh : shiftedPhase 0 (Real.cosineIntegralZero k : ℂ) = ((Real.pi * (k : ℝ) : ℝ) : ℂ) := by
    rw [shiftedPhase_def, hph]
    push_cast
    ring
  have hre : (shiftedPhase 0 (Real.cosineIntegralZero k : ℂ)).re = Real.pi * (k : ℝ) := by
    rw [hsh, Complex.ofReal_re]
  rw [← hre]
  exact inversePhase_shiftedPhase_real zero_lt_one (Real.cosineIntegralZero_pos k)

/-- At `a = 0, α = 1 / 2`, `z_{k+1/2}(0)` (`k ≥ 0`) satisfies `Si(z_{k+1/2}(0)) = π / 2`
(`paper.tex:74, 216`). -/
theorem sineIntegral_tiZero_half {k : ℤ} (hk : 0 ≤ k) :
    Real.sineIntegral (tiZero 0 (1 / 2) k) = Real.pi / 2 := by
  have hk_cond : ((0 : ℝ) + |(0 : ℝ)| - 2) / 4 < (k : ℝ) + 1 / 2 := by
    have : (0 : ℝ) ≤ k := by exact_mod_cast hk
    norm_num
    linarith
  have hx : 0 < tiZero 0 (1 / 2) k := tiZeroKappa_pos zero_lt_one hk_cond
  have hti := ti_tiZero_eq_zero zero_lt_one hk_cond
  rw [Complex.ofReal_zero, ti_zero_left_half hx] at hti
  have hre := congrArg Complex.re hti
  simp only [Complex.ofReal_re, Complex.zero_re] at hre
  linarith

end ZeroClassification

/-! ### 4. Asymptotic expansion `(1.17)` of `z_κ(a)` and LSVA (2016) comparison -/

section ZeroAsymptotics

/-- Exact truncated asymptotic expansion `\eqref{zasymp}` (`paper.tex:229, 244`) for `z_κ(a)`. -/
theorem tiZeroKappa_eq_trunc (N : ℕ) (a κ : ℝ) :
    tiZeroKappa a κ = Real.pi * κ +
      ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * inversePhaseCoeff n (1 - a) / (2 * (n : ℝ) + 1) /
          (Real.pi * κ) ^ (2 * n + 1) +
      (inversePhaseRemainder N a ((Real.pi * κ : ℝ) : ℂ)).re := by
  have hre := congrArg Complex.re (inversePhase_eq_trunc N a ((Real.pi * κ : ℝ) : ℂ))
  have hsum : (∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * ((inversePhaseCoeff n (1 - a) : ℝ) : ℂ) /
      (2 * (n : ℂ) + 1) / ((Real.pi * κ : ℝ) : ℂ) ^ (2 * n + 1)).re =
      ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * inversePhaseCoeff n (1 - a) / (2 * (n : ℝ) + 1) /
        (Real.pi * κ) ^ (2 * n + 1) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have heq : (-1 : ℂ) ^ n * ((inversePhaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) /
        ((Real.pi * κ : ℝ) : ℂ) ^ (2 * n + 1) =
        (((-1 : ℝ) ^ n * inversePhaseCoeff n (1 - a) / (2 * (n : ℝ) + 1) /
          (Real.pi * κ) ^ (2 * n + 1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [heq, Complex.ofReal_re]
  rw [← tiZeroKappa_def, Complex.add_re, Complex.add_re, Complex.ofReal_re, hsum] at hre
  exact hre

/-- Strict enveloping bound (`paper.tex:244`) for `z_κ(a)` when `a < 1` and `κ > 0`. -/
theorem tiZeroKappa_enveloping (N : ℕ) {a κ : ℝ} (ha : a < 1) (hκ : 0 < κ) :
    |tiZeroKappa a κ - (Real.pi * κ + ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * inversePhaseCoeff n (1 - a) / (2 * (n : ℝ) + 1) /
          (Real.pi * κ) ^ (2 * n + 1))| <
        inversePhaseCoeff N (1 - a) / (2 * (N : ℝ) + 1) / (Real.pi * κ) ^ (2 * N + 1) ∧
      0 < (-1 : ℝ) ^ N * (tiZeroKappa a κ - (Real.pi * κ + ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * inversePhaseCoeff n (1 - a) / (2 * (n : ℝ) + 1) /
          (Real.pi * κ) ^ (2 * n + 1))) := by
  have hsub : tiZeroKappa a κ - (Real.pi * κ + ∑ n ∈ Finset.range N,
      (-1 : ℝ) ^ n * inversePhaseCoeff n (1 - a) / (2 * (n : ℝ) + 1) /
        (Real.pi * κ) ^ (2 * n + 1)) =
      (inversePhaseRemainder N a ((Real.pi * κ : ℝ) : ℂ)).re := by
    rw [tiZeroKappa_eq_trunc N a κ]; ring
  rw [hsub]
  exact inversePhaseRemainder_enveloping N ha (mul_pos Real.pi_pos hκ)

/-- Even partial sums of `\eqref{zasymp}` are strict lower bounds for `z_κ(a)` (`paper.tex:244`). -/
theorem tiZeroKappa_even_lt (m : ℕ) {a κ : ℝ} (ha : a < 1) (hκ : 0 < κ) :
    Real.pi * κ + ∑ n ∈ Finset.range (2 * m),
      (-1 : ℝ) ^ n * inversePhaseCoeff n (1 - a) / (2 * (n : ℝ) + 1) /
        (Real.pi * κ) ^ (2 * n + 1) < tiZeroKappa a κ := by
  have hpos := (tiZeroKappa_enveloping (2 * m) ha hκ).2
  have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  rw [h1, one_mul] at hpos
  linarith

/-- Odd partial sums of `\eqref{zasymp}` are strict upper bounds for `z_κ(a)` (`paper.tex:244`). -/
theorem tiZeroKappa_lt_odd (m : ℕ) {a κ : ℝ} (ha : a < 1) (hκ : 0 < κ) :
    tiZeroKappa a κ < Real.pi * κ + ∑ n ∈ Finset.range (2 * m + 1),
      (-1 : ℝ) ^ n * inversePhaseCoeff n (1 - a) / (2 * (n : ℝ) + 1) /
        (Real.pi * κ) ^ (2 * n + 1) := by
  have hpos := (tiZeroKappa_enveloping (2 * m + 1) ha hκ).2
  have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [h1, neg_one_mul] at hpos
  linarith

/-- Asymptotic remainder bound `\eqref{zasymp}` (`paper.tex:229`) for `z_κ(a)`. -/
theorem tiZeroKappa_asymptotic_bound {a : ℝ} (ha : a < 1) (N : ℕ) :
    ∃ C > 0, ∃ K₀ > 0, ∀ κ : ℝ, K₀ ≤ κ →
      |tiZeroKappa a κ - (Real.pi * κ + ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * inversePhaseCoeff n (1 - a) / (2 * (n : ℝ) + 1) /
          (Real.pi * κ) ^ (2 * n + 1))| ≤ C / (Real.pi * κ) ^ (2 * N + 1) := by
  refine ⟨inversePhaseCoeff N (1 - a) / (2 * (N : ℝ) + 1),
    div_pos (inversePhaseCoeff_pos N ha) (by positivity), 1, zero_lt_one, fun κ hκ ↦ ?_⟩
  exact (tiZeroKappa_enveloping N ha (zero_lt_one.trans_le hκ)).1.le

/-- The Lobo-Segura–Villalobos-Arias (2016) upper bound (`paper.tex:248`). -/
noncomputable def lsva2016UpperBound (a κ : ℝ) : ℝ :=
  Real.pi * κ + inversePhaseCoeff 0 (1 - a) / (Real.pi * κ) *
    (2 / (1 + Real.sqrt (1 + 4 * (1 - a) / (Real.pi * κ) ^ 2)))

/-- Unfolding lemma for `lsva2016UpperBound`. -/
theorem lsva2016UpperBound_def (a κ : ℝ) :
    lsva2016UpperBound a κ = Real.pi * κ + inversePhaseCoeff 0 (1 - a) / (Real.pi * κ) *
      (2 / (1 + Real.sqrt (1 + 4 * (1 - a) / (Real.pi * κ) ^ 2))) := by
  with_unfolding_all rfl

private lemma one_sub_lsvaFactor_lt {a κ : ℝ} (ha : a < 1) (hκ : 0 < κ) :
    let u := 4 * (1 - a) / (Real.pi * κ) ^ 2
    let s := Real.sqrt (1 + u)
    1 - 2 / (1 + s) < (1 - a) / (Real.pi * κ) ^ 2 := by
  intro u s
  have hw_pos : 0 < Real.pi * κ := mul_pos Real.pi_pos hκ
  have hx_pos : 0 < 1 - a := sub_pos.mpr ha
  have hu_pos : 0 < u := div_pos (by positivity) (sq_pos_of_pos hw_pos)
  have hs_gt : 1 < s := Real.lt_sqrt_of_sq_lt (by linarith)
  have hs_sq : s ^ 2 = 1 + u := Real.sq_sqrt (by positivity)
  have h1ps : 1 + s ≠ 0 := by linarith
  have hdiff : 1 - 2 / (1 + s) = u / (1 + s) ^ 2 := by
    field_simp [h1ps]
    linarith [hs_sq]
  rw [hdiff]
  have hden : 4 < (1 + s) ^ 2 := by nlinarith
  calc u / (1 + s) ^ 2 < u / 4 := div_lt_div_of_pos_left hu_pos (by norm_num) hden
    _ = (1 - a) / (Real.pi * κ) ^ 2 := by dsimp only [u]; ring

private lemma inversePhaseCoeff_one_sub_sq (x : ℝ) :
    inversePhaseCoeff 1 x / 3 - x ^ 2 = (x ^ 3 + 6 * x ^ 2 + 6 * x) / 3 := by
  rw [inversePhaseCoeff_def, inversePhasePoly_one, map_add, map_add, map_pow, map_mul, map_mul,
    map_ofNat, map_ofNat, Polynomial.aeval_X]
  norm_num
  ring

/-- The 1-term Theorem 1.3 upper bound strictly exceeds the LSVA (2016) upper bound
(`paper.tex:246-250`). -/
theorem tiZeroKappa_n1_gt_lsva2016UpperBound {a κ : ℝ} (ha : a < 1) (hκ : 0 < κ) :
    lsva2016UpperBound a κ < Real.pi * κ + inversePhaseCoeff 0 (1 - a) / (Real.pi * κ) := by
  have hw_pos : 0 < Real.pi * κ := mul_pos Real.pi_pos hκ
  have hx_pos : 0 < 1 - a := sub_pos.mpr ha
  have hu_pos : 0 < 4 * (1 - a) / (Real.pi * κ) ^ 2 := by positivity
  have hs_gt : 1 < Real.sqrt (1 + 4 * (1 - a) / (Real.pi * κ) ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  have hfrac : 2 / (1 + Real.sqrt (1 + 4 * (1 - a) / (Real.pi * κ) ^ 2)) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  rw [lsva2016UpperBound_def]
  have hc0_pos : 0 < inversePhaseCoeff 0 (1 - a) := by rw [inversePhaseCoeff_zero]; exact hx_pos
  nlinarith [div_pos hc0_pos hw_pos]

/-- The 2-term partial sum of `\eqref{zasymp}` lies strictly below the LSVA (2016) upper bound
for ALL `a < 1` and `κ > 0` (`paper.tex:246-250`). -/
theorem tiZeroKappa_n2_lt_lsva2016UpperBound {a κ : ℝ} (ha : a < 1) (hκ : 0 < κ) :
    Real.pi * κ + inversePhaseCoeff 0 (1 - a) / (Real.pi * κ) -
      inversePhaseCoeff 1 (1 - a) / (3 * (Real.pi * κ) ^ 3) < lsva2016UpperBound a κ := by
  have hw_pos : 0 < Real.pi * κ := mul_pos Real.pi_pos hκ
  have hx_pos : 0 < 1 - a := sub_pos.mpr ha
  have hfac := one_sub_lsvaFactor_lt ha hκ
  have hgap : (1 - a) / (Real.pi * κ) *
      (1 - 2 / (1 + Real.sqrt (1 + 4 * (1 - a) / (Real.pi * κ) ^ 2))) <
      (1 - a) ^ 2 / (Real.pi * κ) ^ 3 := by
    refine (mul_lt_mul_of_pos_left hfac (div_pos hx_pos hw_pos)).trans_eq ?_
    ring
  have hc1 : (1 - a) ^ 2 / (Real.pi * κ) ^ 3 <
      inversePhaseCoeff 1 (1 - a) / (3 * (Real.pi * κ) ^ 3) := by
    have hdiff := inversePhaseCoeff_one_sub_sq (1 - a)
    have hpos : 0 < ((1 - a) ^ 3 + 6 * (1 - a) ^ 2 + 6 * (1 - a)) / 3 := by positivity
    rw [div_lt_div_iff₀ (pow_pos hw_pos 3) (mul_pos (by norm_num) (pow_pos hw_pos 3))]
    nlinarith [pow_pos hw_pos 3]
  rw [lsva2016UpperBound_def, inversePhaseCoeff_zero]
  linarith

/-- For every `a < 1` and sufficiently large `κ`, the 3-term upper bound from Theorem 1.3 is
strictly sharper than the LSVA (2016) upper bound (`paper.tex:246-250`). -/
theorem tiZeroKappa_lt_n3_lt_lsva2016UpperBound {a : ℝ} (ha : a < 1) :
    ∀ᶠ κ : ℝ in atTop,
      tiZeroKappa a κ <
        Real.pi * κ + inversePhaseCoeff 0 (1 - a) / (Real.pi * κ) -
          inversePhaseCoeff 1 (1 - a) / (3 * (Real.pi * κ) ^ 3) +
          inversePhaseCoeff 2 (1 - a) / (5 * (Real.pi * κ) ^ 5) ∧
      Real.pi * κ + inversePhaseCoeff 0 (1 - a) / (Real.pi * κ) -
          inversePhaseCoeff 1 (1 - a) / (3 * (Real.pi * κ) ^ 3) +
          inversePhaseCoeff 2 (1 - a) / (5 * (Real.pi * κ) ^ 5) <
        lsva2016UpperBound a κ := by
  have hx_pos : 0 < 1 - a := sub_pos.mpr ha
  set δ : ℝ := ((1 - a) ^ 3 + 6 * (1 - a) ^ 2 + 6 * (1 - a)) / 3
  have hδ_pos : 0 < δ := by positivity
  set c2 : ℝ := inversePhaseCoeff 2 (1 - a) / 5
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (eventually_gt_atTop
    (max 1 (Real.sqrt (c2 / δ) / Real.pi)))
  rw [eventually_atTop]
  refine ⟨max 1 (K₀ + 1), fun κ hκ ↦ ?_⟩
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hκ)
  have hκ_gt : Real.sqrt (c2 / δ) / Real.pi < κ :=
    lt_of_le_of_lt (le_max_right _ _) (hK₀ κ (by linarith [le_max_right (1 : ℝ) (K₀ + 1)]))
  have hw_pos : 0 < Real.pi * κ := mul_pos Real.pi_pos hκ_pos
  have hw_sq : c2 / δ < (Real.pi * κ) ^ 2 := by
    have h1 : Real.sqrt (c2 / δ) < Real.pi * κ := by
      linarith [(div_lt_iff₀ Real.pi_pos).mp hκ_gt]
    rcases le_or_gt (c2 / δ) 0 with hc2 | hc2
    · exact lt_of_le_of_lt hc2 (sq_pos_of_pos hw_pos)
    · rw [← Real.sqrt_sq hw_pos.le] at h1
      exact (Real.sqrt_lt_sqrt_iff hc2.le).mp h1
  have hc2_lt : c2 < δ * (Real.pi * κ) ^ 2 := by linarith [(div_lt_iff₀ hδ_pos).mp hw_sq]
  refine ⟨?_, ?_⟩
  · have hodd := tiZeroKappa_lt_odd 1 ha hκ_pos
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hodd
    norm_num at hodd
    rw [inversePhaseCoeff_zero]
    have heq : Real.pi * κ + (1 - a) / (Real.pi * κ) -
        inversePhaseCoeff 1 (1 - a) / (3 * (Real.pi * κ) ^ 3) +
        inversePhaseCoeff 2 (1 - a) / (5 * (Real.pi * κ) ^ 5) =
        Real.pi * κ + ((1 - a) / (Real.pi * κ) +
          -inversePhaseCoeff 1 (1 - a) / 3 / (Real.pi * κ) ^ 3 +
          inversePhaseCoeff 2 (1 - a) / 5 / (Real.pi * κ) ^ 5) := by ring
    linarith
  · have hfac := one_sub_lsvaFactor_lt ha hκ_pos
    have hgap : (1 - a) / (Real.pi * κ) *
        (1 - 2 / (1 + Real.sqrt (1 + 4 * (1 - a) / (Real.pi * κ) ^ 2))) <
        (1 - a) ^ 2 / (Real.pi * κ) ^ 3 := by
      refine (mul_lt_mul_of_pos_left hfac (div_pos hx_pos hw_pos)).trans_eq ?_
      ring
    have hdiff := inversePhaseCoeff_one_sub_sq (1 - a)
    have hterm : c2 / (Real.pi * κ) ^ 5 <
        inversePhaseCoeff 1 (1 - a) / (3 * (Real.pi * κ) ^ 3) -
          (1 - a) ^ 2 / (Real.pi * κ) ^ 3 := by
      have hw5 : 0 < (Real.pi * κ) ^ 5 := pow_pos hw_pos 5
      rw [show inversePhaseCoeff 1 (1 - a) / (3 * (Real.pi * κ) ^ 3) -
          (1 - a) ^ 2 / (Real.pi * κ) ^ 3 =
          δ / (Real.pi * κ) ^ 3 by dsimp only [δ]; rw [← hdiff]; ring]
      rw [show δ / (Real.pi * κ) ^ 3 = (δ * (Real.pi * κ) ^ 2) / (Real.pi * κ) ^ 5 by
        field_simp [hw_pos.ne']]
      exact div_lt_div_of_pos_right hc2_lt hw5
    have hc2_eq : inversePhaseCoeff 2 (1 - a) / (5 * (Real.pi * κ) ^ 5) = c2 / (Real.pi * κ) ^ 5 :=
      by dsimp only [c2]; ring
    rw [lsva2016UpperBound_def, inversePhaseCoeff_zero, hc2_eq]
    linarith

end ZeroAsymptotics

end Papers.arxiv_2412_19174
