module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaofeng Lin, Yanqi Qiu, Kai Wang, "Number
   rigid determinantal point processes induced by generalized Cantor sets", arXiv:2407.14168v1,
   https://arxiv.org/abs/2407.14168. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14168.BufetovCutoff
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bufetov Cutoff Variance Energy Estimates

This module formalizes the four-domain variance energy decomposition, asymptotic vanishing as
$R \to +\infty$, and **Lemma B** (`main.tex:326`) of Section 3 of Zhaofeng Lin, Yanqi Qiu,
and Kai Wang, *Number rigid determinantal point processes induced by generalized Cantor sets*
(`arXiv:2407.14168v1`).

## Source correspondence

- `weightedCutoffIntegrand`, `weightedCutoffEnergy`: Section 1 & Section 3, weighted variance
  functional.
- `cutoffDomain1`–`cutoffDomain4`, `setIntegral_weightedCutoffIntegrand_domain1_le`–`domain4_le`:
  Section 3.1–3.4, Eq. (9)–Eq. (12) (`main.tex:553–654`).
- `integrable_weightedCutoffIntegrand`, `tendsto_weightedCutoffEnergy_bufetovCutoff`: Section 3,
  Eq. (8) (`main.tex:511`).
- `exists_cutoff_weighted_double_integral_lt`: Section 1 & Section 3.5, **Lemma B**
  (`main.tex:326–331`).
-/

public section

namespace Papers.arxiv_2407_14168

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ### Weighted cutoff energy and active subdomains -/

/-- The pairwise integrand of the weighted cutoff variance energy. -/
noncomputable def weightedCutoffIntegrand (δ : ℝ) (φ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ((φ p.1 - φ p.2) / (p.1 - p.2)) ^ 2 * (1 + (Real.log (1 + |p.1 - p.2|)) ^ δ)

/-- Unfolding identity for `weightedCutoffIntegrand`. -/
theorem weightedCutoffIntegrand_def (δ : ℝ) (φ : ℝ → ℝ) (p : ℝ × ℝ) :
    weightedCutoffIntegrand δ φ p =
      ((φ p.1 - φ p.2) / (p.1 - p.2)) ^ 2 * (1 + (Real.log (1 + |p.1 - p.2|)) ^ δ) := by
  unfold weightedCutoffIntegrand; rfl

/-- Weighted $H^{1/2}$-type double-integral energy governing the variance of linear statistics. -/
noncomputable def weightedCutoffEnergy (δ : ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, weightedCutoffIntegrand δ φ p ∂(volume.prod volume)

/-- Unfolding identity for `weightedCutoffEnergy`. -/
theorem weightedCutoffEnergy_def (δ : ℝ) (φ : ℝ → ℝ) :
    weightedCutoffEnergy δ φ =
      ∫ p : ℝ × ℝ, weightedCutoffIntegrand δ φ p ∂(volume.prod volume) := by
  unfold weightedCutoffEnergy; rfl

/-- First active subdomain $D_1(r, R) = \{x : r < |x| < R\} \times \{y : r < |y| < R\}$. -/
def cutoffDomain1 (r R : ℝ) : Set (ℝ × ℝ) :=
  {x : ℝ | r < |x| ∧ |x| < R} ×ˢ {y : ℝ | r < |y| ∧ |y| < R}

/-- Unfolding identity for `cutoffDomain1`. -/
theorem cutoffDomain1_def (r R : ℝ) :
    cutoffDomain1 r R = {x : ℝ | r < |x| ∧ |x| < R} ×ˢ {y : ℝ | r < |y| ∧ |y| < R} := by
  unfold cutoffDomain1; rfl

/-- Second active subdomain $D_2(r, R) = \{x : |x| < r\} \times \{y : r < |y| < R\}$. -/
def cutoffDomain2 (r R : ℝ) : Set (ℝ × ℝ) := {x : ℝ | |x| < r} ×ˢ {y : ℝ | r < |y| ∧ |y| < R}

/-- Unfolding identity for `cutoffDomain2`. -/
theorem cutoffDomain2_def (r R : ℝ) :
    cutoffDomain2 r R = {x : ℝ | |x| < r} ×ˢ {y : ℝ | r < |y| ∧ |y| < R} := by
  unfold cutoffDomain2; rfl

/-- Third active subdomain $D_3(r, R) = \{x : |x| < r\} \times \{y : R < |y|\}$. -/
def cutoffDomain3 (r R : ℝ) : Set (ℝ × ℝ) := {x : ℝ | |x| < r} ×ˢ {y : ℝ | R < |y|}

/-- Unfolding identity for `cutoffDomain3`. -/
theorem cutoffDomain3_def (r R : ℝ) :
    cutoffDomain3 r R = {x : ℝ | |x| < r} ×ˢ {y : ℝ | R < |y|} := by unfold cutoffDomain3; rfl

/-- Fourth active subdomain $D_4(r, R) = \{x : r < |x| < R\} \times \{y : R < |y|\}$. -/
def cutoffDomain4 (r R : ℝ) : Set (ℝ × ℝ) := {x : ℝ | r < |x| ∧ |x| < R} ×ˢ {y : ℝ | R < |y|}

/-- Unfolding identity for `cutoffDomain4`. -/
theorem cutoffDomain4_def (r R : ℝ) :
    cutoffDomain4 r R = {x : ℝ | r < |x| ∧ |x| < R} ×ˢ {y : ℝ | R < |y|} := by
  unfold cutoffDomain4; rfl

/-! ### Common measurability and symmetry helpers -/

private lemma weightedCutoffIntegrand_nonneg {δ : ℝ} (φ : ℝ → ℝ) (p : ℝ × ℝ) :
    0 ≤ weightedCutoffIntegrand δ φ p := by
  rw [weightedCutoffIntegrand_def]
  exact mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one
    (Real.rpow_nonneg (Real.log_nonneg (by linarith [abs_nonneg (p.1 - p.2)])) δ))

private lemma weightedCutoffIntegrand_swap (δ : ℝ) (φ : ℝ → ℝ) (p : ℝ × ℝ) :
    weightedCutoffIntegrand δ φ p.swap = weightedCutoffIntegrand δ φ p := by
  rw [weightedCutoffIntegrand_def, weightedCutoffIntegrand_def]
  dsimp only [Prod.fst_swap, Prod.snd_swap]
  rw [show ((φ p.2 - φ p.1) / (p.2 - p.1)) ^ 2 = ((φ p.1 - φ p.2) / (p.1 - p.2)) ^ 2 from by
    rw [← neg_sub (φ p.1) (φ p.2), ← neg_sub p.1 p.2, neg_div_neg_eq], abs_sub_comm]

private lemma measurable_weightedCutoffIntegrand {δ : ℝ} {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (weightedCutoffIntegrand δ φ) := by
  rw [show weightedCutoffIntegrand δ φ = fun p : ℝ × ℝ ↦
      ((φ p.1 - φ p.2) / (p.1 - p.2)) ^ 2 * (1 + (Real.log (1 + |p.1 - p.2|)) ^ δ) from
    funext (weightedCutoffIntegrand_def δ φ)]
  have hd : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
  exact (((hφ.comp measurable_fst).sub (hφ.comp measurable_snd)).div hd |>.pow_const 2).mul
    (measurable_const.add
      ((measurable_const.add (continuous_abs.measurable.comp hd)).log.pow_const δ))

private lemma measurable_log_ratio_sq :
    Measurable (fun p : ℝ × ℝ ↦ ((Real.log p.1 - Real.log p.2) / (p.1 - p.2)) ^ 2) :=
  (((Real.measurable_log.comp measurable_fst).sub (Real.measurable_log.comp measurable_snd)).div
    (measurable_fst.sub measurable_snd)).pow_const 2

private lemma measurableSet_cutoffDomain1 (r R : ℝ) : MeasurableSet (cutoffDomain1 r R) := by
  rw [cutoffDomain1_def]; exact (measurableSet_abs_Ioo r R).prod (measurableSet_abs_Ioo r R)

private lemma measurableSet_cutoffDomain2 (r R : ℝ) : MeasurableSet (cutoffDomain2 r R) := by
  rw [cutoffDomain2_def]; exact (measurableSet_abs_lt r).prod (measurableSet_abs_Ioo r R)

private lemma measurableSet_cutoffDomain3 (r R : ℝ) : MeasurableSet (cutoffDomain3 r R) := by
  rw [cutoffDomain3_def]; exact (measurableSet_abs_lt r).prod (measurableSet_abs_gt R)

private lemma measurableSet_cutoffDomain4 (r R : ℝ) : MeasurableSet (cutoffDomain4 r R) := by
  rw [cutoffDomain4_def]; exact (measurableSet_abs_Ioo r R).prod (measurableSet_abs_gt R)

private lemma integrableOn_cutoffDomain_of_bound {δ r R : ℝ}
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {g : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g S (volume.prod volume))
    (hbound : ∀ p ∈ S, weightedCutoffIntegrand δ (bufetovCutoff r R) p ≤ g p) :
    IntegrableOn (weightedCutoffIntegrand δ (bufetovCutoff r R)) S (volume.prod volume) := by
  refine hg.mono'
    (measurable_weightedCutoffIntegrand (measurable_bufetovCutoff r R)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hS] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (weightedCutoffIntegrand_nonneg _ _)]; exact hbound p hp

private lemma setIntegral_cutoffDomain_le_of_bound {δ r R : ℝ}
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {g : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g S (volume.prod volume))
    (hbound : ∀ p ∈ S, weightedCutoffIntegrand δ (bufetovCutoff r R) p ≤ g p) :
    ∫ p in S, weightedCutoffIntegrand δ (bufetovCutoff r R) p ∂(volume.prod volume) ≤
      ∫ p in S, g p ∂(volume.prod volume) :=
  setIntegral_mono_on (integrableOn_cutoffDomain_of_bound hS hg hbound) hg hS hbound

private lemma integrableOn_abs_lt_one (r : ℝ) :
    IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) {x : ℝ | |x| < r} := by
  rw [show {x : ℝ | |x| < r} = Ioo (-r) r by ext x; exact abs_lt (a := x) (b := r)]
  exact integrableOn_const (hs := (measure_Ioo_lt_top (a := -r) (b := r)).ne)

private lemma integrableOn_inv_mul_const {r R : ℝ} (hr0 : 0 < r) (M : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x⁻¹ * M) (Ioo r R) :=
  ((ContinuousOn.integrableOn_Icc (f := fun x : ℝ ↦ x⁻¹) fun _ hx ↦
    (continuousAt_inv₀ (hr0.trans_le hx.1).ne').continuousWithinAt).mono_set
    Ioo_subset_Icc_self).mul_const M

private lemma volume_real_abs_lt {r : ℝ} (hr0 : 0 < r) :
    volume.real {x : ℝ | |x| < r} = 2 * r := by
  rw [show {x : ℝ | |x| < r} = Ioo (-r) r by ext x; exact abs_lt (a := x) (b := r),
    Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring

private lemma map_addRight_preimage (r : ℝ) (s : Set ℝ) :
    Measure.map ⇑(Homeomorph.addRight r) (volume.restrict (⇑(Homeomorph.addRight r) ⁻¹' s)) =
      volume.restrict s := by
  have heq : (⇑(Homeomorph.addRight r) : ℝ → ℝ) = (· + r) := rfl
  rw [← (Homeomorph.addRight r).measurableEmbedding.restrict_map, heq, map_add_right_eq_self]

private lemma map_addRight_Ioo (r R : ℝ) :
    Measure.map ⇑(Homeomorph.addRight r) (volume.restrict (Ioo 0 (R - r))) =
      volume.restrict (Ioo r R) := by
  have hpre : Ioo 0 (R - r) = ⇑(Homeomorph.addRight r) ⁻¹' Ioo r R := by
    ext x; simp [lt_sub_iff_add_lt]
  rw [hpre]
  exact map_addRight_preimage r (Ioo r R)

private lemma map_addRight_Ioi_sub (r R : ℝ) :
    Measure.map ⇑(Homeomorph.addRight r) (volume.restrict (Ioi (R - r))) =
      volume.restrict (Ioi R) := by
  have hpre : Ioi (R - r) = ⇑(Homeomorph.addRight r) ⁻¹' Ioi R := by ext x; simp
  rw [hpre]; exact map_addRight_preimage r (Ioi R)

private lemma abs_sub_abs_le_abs_sub' (x y : ℝ) : |(|x| - |y|)| ≤ |x - y| :=
  abs_sub_le_iff.mpr
    ⟨abs_sub_abs_le_abs_sub x y, by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub y x⟩

private lemma sub_le_abs_sub_of_abs_lt {r x y : ℝ} (hx : |x| < r) : |y| - r ≤ |x - y| := by
  calc |y| - r ≤ |y| - |x| := by linarith
    _ ≤ |(|y| - |x|)| := le_abs_self _
    _ ≤ |y - x| := abs_sub_abs_le_abs_sub' y x
    _ = |x - y| := abs_sub_comm _ _

private lemma setIntegral_prod_one_mul {s t : Set ℝ} (g : ℝ → ℝ) :
    ∫ p in s ×ˢ t, g p.2 ∂(volume.prod volume) = volume.real s * ∫ y in t, g y := by
  simpa [setIntegral_const, smul_eq_mul] using
    setIntegral_prod_mul (μ := volume) (ν := volume) (s := s) (t := t) (fun _ : ℝ ↦ (1 : ℝ)) g

/-! ### Domain 1 estimates -/

private lemma domain1_pointwise_bound {δ r R : ℝ} (hδ0 : 0 < δ) (hr0 : 0 < r) (_hrR : r < R)
    {p : ℝ × ℝ} (hp : p ∈ cutoffDomain1 r R) :
    weightedCutoffIntegrand δ (bufetovCutoff r R) p ≤
      ((max 1 r) ^ 2 * (1 + (Real.log (1 + 2 * R)) ^ δ) / (Real.log (1 + R - r)) ^ 2) *
        ((Real.log |p.1| - Real.log |p.2|) / (|p.1| - |p.2|)) ^ 2 := by
  rw [cutoffDomain1_def] at hp; simp only [mem_prod, mem_ofPred_eq] at hp
  rcases hp with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  let L : ℝ := Real.log (1 + R - r)
  let A : ℝ := Real.log (1 + |p.2| - r) - Real.log (1 + |p.1| - r)
  rw [weightedCutoffIntegrand_def, bufetovCutoff_eq_sub_of_lt hx1 hx2,
    bufetovCutoff_eq_sub_of_lt hy1 hy2,
    show (1 - Real.log (1 + |p.1| - r) / L) - (1 - Real.log (1 + |p.2| - r) / L) = A / L by ring]
  rcases eq_or_ne |p.1| |p.2| with heq | hne
  · simp [A, heq]
  have hL : 0 < L := Real.log_pos (by linarith)
  have habs_ne : |p.1| - |p.2| ≠ 0 := sub_ne_zero.mpr hne
  have hxy_ge : |(|p.1| - |p.2|)| ≤ |p.1 - p.2| := abs_sub_abs_le_abs_sub' p.1 p.2
  have hxy_pos : 0 < |p.1 - p.2| := lt_of_lt_of_le (abs_pos.mpr habs_ne) hxy_ge
  have hnum : |A| ≤ max 1 r * |(Real.log |p.1| - Real.log |p.2|)| := by
    dsimp [A]; rw [abs_sub_comm]; exact abs_log_one_add_sub_le hr0 hx1 hy1
  have hq : |(A / L) / (p.1 - p.2)| ≤
      (max 1 r / L) * |(Real.log |p.1| - Real.log |p.2|) / (|p.1| - |p.2|)| := by
    rw [abs_div, abs_div, abs_of_pos hL, abs_div]
    calc (|A| / L) / |p.1 - p.2| ≤
          (max 1 r * |(Real.log |p.1| - Real.log |p.2|)| / L) / |(|p.1| - |p.2|)| :=
        div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hnum hL.le)
          (abs_pos.mpr habs_ne) hxy_ge
      _ = (max 1 r / L) * (|(Real.log |p.1| - Real.log |p.2|)| / |(|p.1| - |p.2|)|) := by ring
  have hlog0 : 0 ≤ Real.log (1 + |p.1 - p.2|) :=
    Real.log_nonneg (by linarith [abs_nonneg (p.1 - p.2)])
  have hw : 1 + (Real.log (1 + |p.1 - p.2|)) ^ δ ≤ 1 + (Real.log (1 + 2 * R)) ^ δ :=
    add_le_add_right (Real.rpow_le_rpow hlog0
      (Real.log_le_log (by linarith [abs_nonneg (p.1 - p.2)]) (by linarith [abs_sub p.1 p.2]))
      hδ0.le) 1
  have hw0 : 0 ≤ 1 + (Real.log (1 + |p.1 - p.2|)) ^ δ :=
    add_nonneg zero_le_one (Real.rpow_nonneg hlog0 δ)
  rw [← sq_abs ((A / L) / (p.1 - p.2))]
  calc |(A / L) / (p.1 - p.2)| ^ 2 * (1 + (Real.log (1 + |p.1 - p.2|)) ^ δ) ≤
      ((max 1 r / L) * |(Real.log |p.1| - Real.log |p.2|) / (|p.1| - |p.2|)|) ^ 2 *
        (1 + (Real.log (1 + 2 * R)) ^ δ) := by gcongr
    _ = ((max 1 r) ^ 2 * (1 + (Real.log (1 + 2 * R)) ^ δ) / L ^ 2) *
          ((Real.log |p.1| - Real.log |p.2|) / (|p.1| - |p.2|)) ^ 2 := by rw [mul_pow, sq_abs]; ring

/-- Integrability of the weighted cutoff integrand on $D_1(r, R)$. -/
theorem integrableOn_weightedCutoffIntegrand_domain1 {δ r R : ℝ}
    (hδ0 : 0 < δ) (_hδ1 : δ < 1) (hr0 : 0 < r) (hrR : r < R) :
    IntegrableOn (weightedCutoffIntegrand δ (bufetovCutoff r R)) (cutoffDomain1 r R)
      (volume.prod volume) := by
  let c : ℝ := (max 1 r) ^ 2 * (1 + (Real.log (1 + 2 * R)) ^ δ) / (Real.log (1 + R - r)) ^ 2
  exact integrableOn_cutoffDomain_of_bound (measurableSet_cutoffDomain1 r R)
    (g := fun p : ℝ × ℝ ↦ c * ((Real.log |p.1| - Real.log |p.2|) / (|p.1| - |p.2|)) ^ 2)
    ((integrableOn_abs_prod_Ioo hr0.le measurable_log_ratio_sq
      (g := fun x y : ℝ ↦ ((Real.log x - Real.log y) / (x - y)) ^ 2)
      (integrableOn_log_sub_div_sub_sq hr0 hrR)).const_mul c)
    fun _ hp ↦ domain1_pointwise_bound hδ0 hr0 hrR hp

/-- Upper bound (Eq. (9), `main.tex:553–555`) on the integral over $D_1(r, R)$. -/
theorem setIntegral_weightedCutoffIntegrand_domain1_le {δ r R : ℝ}
    (hδ0 : 0 < δ) (_hδ1 : δ < 1) (hr0 : 0 < r) (hrR : r < R) :
    ∫ p in cutoffDomain1 r R, weightedCutoffIntegrand δ (bufetovCutoff r R) p
        ∂(volume.prod volume) ≤
      4 * (max 1 r) ^ 2 * (1 + (Real.log (1 + 2 * R)) ^ δ) * (Real.log R - Real.log r) /
        (Real.log (1 + R - r)) ^ 2 * ∫ t in Ioi (0 : ℝ), (Real.log t / (t - 1)) ^ 2 := by
  let c : ℝ := (max 1 r) ^ 2 * (1 + (Real.log (1 + 2 * R)) ^ δ) / (Real.log (1 + R - r)) ^ 2
  have h1 := setIntegral_cutoffDomain_le_of_bound (measurableSet_cutoffDomain1 r R)
    (g := fun p : ℝ × ℝ ↦ c * ((Real.log |p.1| - Real.log |p.2|) / (|p.1| - |p.2|)) ^ 2)
    ((integrableOn_abs_prod_Ioo hr0.le measurable_log_ratio_sq
      (g := fun x y : ℝ ↦ ((Real.log x - Real.log y) / (x - y)) ^ 2)
      (integrableOn_log_sub_div_sub_sq hr0 hrR)).const_mul c)
    fun _ hp ↦ domain1_pointwise_bound hδ0 hr0 hrR hp
  rw [integral_const_mul, cutoffDomain1_def,
    setIntegral_abs_prod_Ioo hr0.le measurable_log_ratio_sq
      (g := fun x y : ℝ ↦ ((Real.log x - Real.log y) / (x - y)) ^ 2)
      (integrableOn_log_sub_div_sub_sq hr0 hrR),
    setIntegral_prod _ (integrableOn_log_sub_div_sub_sq hr0 hrR)] at h1
  have hinner : ∫ x in Ioo r R, ∫ y in Ioo r R, ((Real.log x - Real.log y) / (x - y)) ^ 2 ≤
      (Real.log R - Real.log r) * ∫ t in Ioi (0 : ℝ), (Real.log t / (t - 1)) ^ 2 := by
    calc
      ∫ x in Ioo r R, ∫ y in Ioo r R, ((Real.log x - Real.log y) / (x - y)) ^ 2 ≤
          ∫ x in Ioo r R, x⁻¹ * ∫ t in Ioi (0 : ℝ), (Real.log t / (t - 1)) ^ 2 := by
        apply setIntegral_mono_on
          (Integrable.integral_prod_left
            (f := fun p : ℝ × ℝ ↦ ((Real.log p.1 - Real.log p.2) / (p.1 - p.2)) ^ 2)
            (by rw [Measure.prod_restrict]; exact integrableOn_log_sub_div_sub_sq hr0 hrR))
          (integrableOn_inv_mul_const hr0 _) measurableSet_Ioo
        intro x hx
        have hx0 : 0 < x := hr0.trans hx.1
        have hrew : ∫ y in Ioo r R, ((Real.log x - Real.log y) / (x - y)) ^ 2 =
            x⁻¹ ^ 2 * ∫ y in Ioo r R, (Real.log (x⁻¹ * y) / (x⁻¹ * y - 1)) ^ 2 := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
          rw [← inv_mul_eq_div, Real.log_mul (inv_ne_zero hx0.ne') (hr0.trans hy.1).ne',
            Real.log_inv]
          field_simp [hx0.ne']; ring
        rw [hrew]
        have hmono : ∫ y in Ioo r R, (Real.log (x⁻¹ * y) / (x⁻¹ * y - 1)) ^ 2 ≤
            x * ∫ t in Ioi 0, (Real.log t / (t - 1)) ^ 2 := by
          calc ∫ y in Ioo r R, (Real.log (x⁻¹ * y) / (x⁻¹ * y - 1)) ^ 2 ≤
                ∫ y in Ioi 0, (Real.log (x⁻¹ * y) / (x⁻¹ * y - 1)) ^ 2 :=
              setIntegral_mono_set (integrableOn_scaled_log_div_sub_one_sq hx0)
                (ae_of_all _ fun _ ↦ sq_nonneg _)
                (ae_of_all _ fun _ hy ↦ hr0.trans hy.1)
            _ = x * ∫ t in Ioi 0, (Real.log t / (t - 1)) ^ 2 := by
              rw [integral_comp_mul_left_Ioi (fun t : ℝ ↦ (Real.log t / (t - 1)) ^ 2) 0
                (inv_pos.mpr hx0), inv_inv, mul_zero, smul_eq_mul]
        calc x⁻¹ ^ 2 * ∫ y in Ioo r R, (Real.log (x⁻¹ * y) / (x⁻¹ * y - 1)) ^ 2 ≤
              x⁻¹ ^ 2 * (x * ∫ t in Ioi 0, (Real.log t / (t - 1)) ^ 2) :=
            mul_le_mul_of_nonneg_left hmono (sq_nonneg _)
          _ = x⁻¹ * ∫ t in Ioi 0, (Real.log t / (t - 1)) ^ 2 := by field_simp [hx0.ne']
      _ = (Real.log R - Real.log r) * ∫ t in Ioi (0 : ℝ), (Real.log t / (t - 1)) ^ 2 := by
        rw [integral_mul_const, integral_Ioo_inv hr0 hrR]
  have hc0 : 0 ≤ c := div_nonneg (mul_nonneg (sq_nonneg _)
    (add_nonneg zero_le_one (Real.rpow_nonneg (Real.log_nonneg (by linarith)) δ))) (sq_nonneg _)
  calc ∫ p in cutoffDomain1 r R, weightedCutoffIntegrand δ (bufetovCutoff r R) p
        ∂(volume.prod volume) ≤
      c * (4 * ∫ x in Ioo r R, ∫ y in Ioo r R, ((Real.log x - Real.log y) / (x - y)) ^ 2) := h1
    _ ≤ c * (4 * ((Real.log R - Real.log r) *
          ∫ t in Ioi (0 : ℝ), (Real.log t / (t - 1)) ^ 2)) := by gcongr
    _ = 4 * (max 1 r) ^ 2 * (1 + (Real.log (1 + 2 * R)) ^ δ) * (Real.log R - Real.log r) /
          (Real.log (1 + R - r)) ^ 2 * ∫ t in Ioi (0 : ℝ), (Real.log t / (t - 1)) ^ 2 := by
      dsimp [c]; ring

/-! ### Domain 2 estimates -/

private lemma domain2_pointwise_bound {δ r R : ℝ} (hδ0 : 0 < δ) (_hr0 : 0 < r) (_hrR : r < R)
    {p : ℝ × ℝ} (hp : p ∈ cutoffDomain2 r R) :
    weightedCutoffIntegrand δ (bufetovCutoff r R) p ≤
      ((1 + (Real.log (1 + R + r)) ^ δ) / (Real.log (1 + R - r)) ^ 2) *
        (Real.log (1 + |p.2| - r) / (|p.2| - r)) ^ 2 := by
  rw [cutoffDomain2_def] at hp; simp only [mem_prod, mem_ofPred_eq] at hp
  rcases hp with ⟨hx, ⟨hy1, hy2⟩⟩
  let L : ℝ := Real.log (1 + R - r)
  let B : ℝ := Real.log (1 + |p.2| - r)
  rw [weightedCutoffIntegrand_def, bufetovCutoff_eq_one_of_abs_le (le_of_lt hx),
    bufetovCutoff_eq_sub_of_lt hy1 hy2, show 1 - (1 - B / L) = B / L by ring]
  have hL : 0 < L := Real.log_pos (by linarith)
  have hB : 0 ≤ B := Real.log_nonneg (by linarith)
  have hyr : 0 < |p.2| - r := by linarith
  have hxy_ge : |p.2| - r ≤ |p.1 - p.2| := sub_le_abs_sub_of_abs_lt hx
  have hq : ((B / L) / (p.1 - p.2)) ^ 2 ≤ (1 / L ^ 2) * (B / (|p.2| - r)) ^ 2 := by
    rw [← sq_abs ((B / L) / (p.1 - p.2)), abs_div, abs_div, abs_of_nonneg hB, abs_of_pos hL]
    calc ((B / L) / |p.1 - p.2|) ^ 2 ≤ ((B / L) / (|p.2| - r)) ^ 2 := by gcongr
      _ = (1 / L ^ 2) * (B / (|p.2| - r)) ^ 2 := by ring
  have hlog0 : 0 ≤ Real.log (1 + |p.1 - p.2|) :=
    Real.log_nonneg (by linarith [abs_nonneg (p.1 - p.2)])
  have hw : 1 + (Real.log (1 + |p.1 - p.2|)) ^ δ ≤ 1 + (Real.log (1 + R + r)) ^ δ :=
    add_le_add_right (Real.rpow_le_rpow hlog0
      (Real.log_le_log (by linarith [abs_nonneg (p.1 - p.2)]) (by linarith [abs_sub p.1 p.2]))
      hδ0.le) 1
  have hw0 : 0 ≤ 1 + (Real.log (1 + |p.1 - p.2|)) ^ δ :=
    add_nonneg zero_le_one (Real.rpow_nonneg hlog0 δ)
  calc ((B / L) / (p.1 - p.2)) ^ 2 * (1 + (Real.log (1 + |p.1 - p.2|)) ^ δ) ≤
      ((1 / L ^ 2) * (B / (|p.2| - r)) ^ 2) * (1 + (Real.log (1 + R + r)) ^ δ) := by gcongr
    _ = ((1 + (Real.log (1 + R + r)) ^ δ) / L ^ 2) * (B / (|p.2| - r)) ^ 2 := by ring

private lemma integrableOn_log_one_add_sub_div_sq {r R : ℝ} (_hr0 : 0 < r) (_hrR : r < R) :
    IntegrableOn (fun y : ℝ ↦ (Real.log (1 + y - r) / (y - r)) ^ 2) (Ioo r R) := by
  rw [IntegrableOn, ← map_addRight_Ioo r R,
    (Homeomorph.addRight r).measurableEmbedding.integrable_map_iff]
  refine (integrableOn_log_one_add_div_sq.mono_set
    (show Ioo 0 (R - r) ⊆ Ioi 0 from fun _ hy ↦ hy.1)).congr_fun
    (fun _ _ ↦ by dsimp [Function.comp_def]; ring_nf) measurableSet_Ioo

private lemma integrableOn_domain2Dominant {δ r R : ℝ} (hr0 : 0 < r) (hrR : r < R) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ ((1 + (Real.log (1 + R + r)) ^ δ) / (Real.log (1 + R - r)) ^ 2) *
        (Real.log (1 + |p.2| - r) / (|p.2| - r)) ^ 2)
      (cutoffDomain2 r R) (volume.prod volume) := by
  have hy := ((integrableOn_abs_Ioo_iff hr0.le).mpr
    (integrableOn_log_one_add_sub_div_sq hr0 hrR)).const_mul
    ((1 + (Real.log (1 + R + r)) ^ δ) / (Real.log (1 + R - r)) ^ 2)
  rw [cutoffDomain2_def]; simpa [IntegrableOn, Measure.prod_restrict] using
    (integrableOn_abs_lt_one r).mul_prod hy

/-- Integrability of the weighted cutoff integrand on $D_2(r, R)$. -/
theorem integrableOn_weightedCutoffIntegrand_domain2 {δ r R : ℝ}
    (hδ0 : 0 < δ) (_hδ1 : δ < 1) (hr0 : 0 < r) (hrR : r < R) :
    IntegrableOn (weightedCutoffIntegrand δ (bufetovCutoff r R)) (cutoffDomain2 r R)
      (volume.prod volume) :=
  integrableOn_cutoffDomain_of_bound (measurableSet_cutoffDomain2 r R)
    (integrableOn_domain2Dominant hr0 hrR) fun _ hp ↦ domain2_pointwise_bound hδ0 hr0 hrR hp

/-- Upper bound (Eq. (10), `main.tex:578–580`) on the integral over $D_2(r, R)$. -/
theorem setIntegral_weightedCutoffIntegrand_domain2_le {δ r R : ℝ}
    (hδ0 : 0 < δ) (_hδ1 : δ < 1) (hr0 : 0 < r) (hrR : r < R) :
    ∫ p in cutoffDomain2 r R, weightedCutoffIntegrand δ (bufetovCutoff r R) p
        ∂(volume.prod volume) ≤
      4 * r * (1 + (Real.log (1 + R + r)) ^ δ) / (Real.log (1 + R - r)) ^ 2 *
        ∫ t in Ioi (0 : ℝ), (Real.log (1 + t) / t) ^ 2 := by
  let c : ℝ := (1 + (Real.log (1 + R + r)) ^ δ) / (Real.log (1 + R - r)) ^ 2
  have h1 := setIntegral_cutoffDomain_le_of_bound (measurableSet_cutoffDomain2 r R)
    (integrableOn_domain2Dominant (δ := δ) hr0 hrR)
    fun _ hp ↦ domain2_pointwise_bound hδ0 hr0 hrR hp
  rw [cutoffDomain2_def,
    setIntegral_prod_one_mul (fun y : ℝ ↦ c * (Real.log (1 + |y| - r) / (|y| - r)) ^ 2),
    volume_real_abs_lt hr0, integral_const_mul,
    setIntegral_abs_Ioo hr0.le (fun y : ℝ ↦ (Real.log (1 + y - r) / (y - r)) ^ 2)] at h1
  have htrans : ∫ y in Ioo r R, (Real.log (1 + y - r) / (y - r)) ^ 2 ≤
      ∫ t in Ioi (0 : ℝ), (Real.log (1 + t) / t) ^ 2 := by
    rw [← map_addRight_Ioo r R, (Homeomorph.addRight r).measurableEmbedding.integral_map]
    change ∫ t in Ioo 0 (R - r), (Real.log (1 + (t + r) - r) / (t + r - r)) ^ 2 ≤ _
    rw [show ∫ t in Ioo 0 (R - r), (Real.log (1 + (t + r) - r) / (t + r - r)) ^ 2 =
        ∫ t in Ioo 0 (R - r), (Real.log (1 + t) / t) ^ 2 from
      setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring_nf]
    exact setIntegral_mono_set integrableOn_log_one_add_div_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _)
      (ae_of_all _ fun _ ht ↦ ht.1)
  have hc0 : 0 ≤ c := div_nonneg (add_nonneg zero_le_one
    (Real.rpow_nonneg (Real.log_nonneg (by linarith)) δ)) (sq_nonneg _)
  calc ∫ p in cutoffDomain2 r R, weightedCutoffIntegrand δ (bufetovCutoff r R) p
        ∂(volume.prod volume) ≤
      2 * r * (c * (2 * ∫ y in Ioo r R, (Real.log (1 + y - r) / (y - r)) ^ 2)) := h1
    _ ≤ 2 * r * (c * (2 * ∫ t in Ioi (0 : ℝ), (Real.log (1 + t) / t) ^ 2)) := by gcongr
    _ = 4 * r * (1 + (Real.log (1 + R + r)) ^ δ) / (Real.log (1 + R - r)) ^ 2 *
          ∫ t in Ioi (0 : ℝ), (Real.log (1 + t) / t) ^ 2 := by dsimp [c]; ring

/-! ### Domain 3 estimates -/

private lemma domain3_pointwise_bound {δ r R : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (_hr0 : 0 < r) (hrR : r < R) {p : ℝ × ℝ} (hp : p ∈ cutoffDomain3 r R) :
    weightedCutoffIntegrand δ (bufetovCutoff r R) p ≤
      (|p.2| - r) ^ (-2 : ℝ) + (|p.2| - r) ^ (-(2 - δ)) := by
  rw [cutoffDomain3_def] at hp; simp only [mem_prod, mem_ofPred_eq] at hp
  rcases hp with ⟨hx, hy⟩
  rw [weightedCutoffIntegrand_def, bufetovCutoff_eq_one_of_abs_le (le_of_lt hx),
    bufetovCutoff_eq_zero_of_abs_ge hrR (le_of_lt hy)]
  have hyr : 0 < |p.2| - r := by linarith
  have hxy_ge : |p.2| - r ≤ |p.1 - p.2| := sub_le_abs_sub_of_abs_lt hx
  have hxy_pos : 0 < |p.1 - p.2| := hyr.trans_le hxy_ge
  have hlog : (Real.log (1 + |p.1 - p.2|)) ^ δ ≤ |p.1 - p.2| ^ δ := by
    refine Real.rpow_le_rpow (Real.log_nonneg (by linarith)) ?_ hδ0.le
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + |p.1 - p.2|)]
  have hrew : ((1 - (0 : ℝ)) / (p.1 - p.2)) ^ 2 = |p.1 - p.2| ^ (-2 : ℝ) := by
    rw [sub_zero, one_div, inv_pow, ← sq_abs (p.1 - p.2), Real.rpow_neg hxy_pos.le, Real.rpow_two]
  rw [hrew]
  calc |p.1 - p.2| ^ (-2 : ℝ) * (1 + (Real.log (1 + |p.1 - p.2|)) ^ δ) ≤
        |p.1 - p.2| ^ (-2 : ℝ) * (1 + |p.1 - p.2| ^ δ) := by gcongr
    _ = |p.1 - p.2| ^ (-2 : ℝ) + |p.1 - p.2| ^ (-(2 - δ)) := by
      rw [mul_add, mul_one, ← Real.rpow_add hxy_pos]; ring_nf
    _ ≤ (|p.2| - r) ^ (-2 : ℝ) + (|p.2| - r) ^ (-(2 - δ)) :=
      add_le_add (Real.rpow_le_rpow_of_nonpos hyr hxy_ge (by norm_num))
        (Real.rpow_le_rpow_of_nonpos hyr hxy_ge (by linarith))

private lemma integrableOn_sub_rpow_Ioi {r R p : ℝ} (hrR : r < R) (hp : p < -1) :
    IntegrableOn (fun y : ℝ ↦ (y - r) ^ p) (Ioi R) := by
  rw [IntegrableOn, ← map_addRight_Ioi_sub r R,
    (Homeomorph.addRight r).measurableEmbedding.integrable_map_iff]
  refine (integrableOn_Ioi_rpow_of_lt hp (by linarith)).congr_fun
    (fun _ _ ↦ by dsimp [Function.comp_def]; ring_nf) measurableSet_Ioi

private lemma setIntegral_sub_rpow_Ioi {r R p : ℝ} (hrR : r < R) (hp : p < -1) :
    ∫ y in Ioi R, (y - r) ^ p = 1 / ((-p - 1) * (R - r) ^ (-p - 1)) := by
  rw [← map_addRight_Ioi_sub r R, (Homeomorph.addRight r).measurableEmbedding.integral_map]
  change ∫ u in Ioi (R - r), (u + r - r) ^ p = _
  rw [show ∫ u in Ioi (R - r), (u + r - r) ^ p = ∫ u in Ioi (R - r), u ^ p from
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring_nf,
    integral_Ioi_rpow_of_lt hp (by linarith),
    show (R - r) ^ (p + 1) = ((R - r) ^ (-p - 1))⁻¹ by
      rw [← Real.rpow_neg (by linarith)]; ring_nf]
  have hne1 : p + 1 ≠ 0 := by linarith
  have hne2 : -p - 1 ≠ 0 := by linarith
  field_simp [hne1, hne2]; ring

private lemma integrableOn_domain3Dominant {δ r R : ℝ} (hδ1 : δ < 1) (hr0 : 0 < r) (hrR : r < R) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (|p.2| - r) ^ (-2 : ℝ) + (|p.2| - r) ^ (-(2 - δ)))
      (cutoffDomain3 r R) (volume.prod volume) := by
  have hy := (integrableOn_abs_Ioi_iff (hr0.trans hrR).le).mpr
    ((integrableOn_sub_rpow_Ioi hrR (by norm_num : (-2 : ℝ) < -1)).add
      (integrableOn_sub_rpow_Ioi hrR (by linarith : -(2 - δ) < -1)))
  rw [cutoffDomain3_def]; simpa [IntegrableOn, Measure.prod_restrict] using
    (integrableOn_abs_lt_one r).mul_prod hy

/-- Integrability of the weighted cutoff integrand on $D_3(r, R)$. -/
theorem integrableOn_weightedCutoffIntegrand_domain3 {δ r R : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr0 : 0 < r) (hrR : r < R) :
    IntegrableOn (weightedCutoffIntegrand δ (bufetovCutoff r R)) (cutoffDomain3 r R)
      (volume.prod volume) :=
  integrableOn_cutoffDomain_of_bound (measurableSet_cutoffDomain3 r R)
    (integrableOn_domain3Dominant hδ1 hr0 hrR)
    fun _ hp ↦ domain3_pointwise_bound hδ0 hδ1 hr0 hrR hp

/-- Upper bound (Eq. (11), `main.tex:607–609`) on the integral over $D_3(r, R)$. -/
theorem setIntegral_weightedCutoffIntegrand_domain3_le {δ r R : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr0 : 0 < r) (hrR : r < R) :
    ∫ p in cutoffDomain3 r R, weightedCutoffIntegrand δ (bufetovCutoff r R) p
        ∂(volume.prod volume) ≤
      4 * r * (1 / (R - r) + 1 / ((1 - δ) * (R - r) ^ (1 - δ))) := by
  have h1 := setIntegral_cutoffDomain_le_of_bound (measurableSet_cutoffDomain3 r R)
    (integrableOn_domain3Dominant hδ1 hr0 hrR)
    fun _ hp ↦ domain3_pointwise_bound hδ0 hδ1 hr0 hrR hp
  rw [cutoffDomain3_def,
    setIntegral_prod_one_mul (fun y : ℝ ↦ (|y| - r) ^ (-2 : ℝ) + (|y| - r) ^ (-(2 - δ))),
    volume_real_abs_lt hr0,
    setIntegral_abs_Ioi (hr0.trans hrR).le (fun y : ℝ ↦ (y - r) ^ (-2 : ℝ) + (y - r) ^ (-(2 - δ))),
    integral_add (integrableOn_sub_rpow_Ioi hrR (by norm_num : (-2 : ℝ) < -1))
      (integrableOn_sub_rpow_Ioi hrR (by linarith : -(2 - δ) < -1)),
    setIntegral_sub_rpow_Ioi hrR (by norm_num), setIntegral_sub_rpow_Ioi hrR (by linarith),
    show -(-2 : ℝ) - 1 = 1 by ring, show -(-(2 - δ)) - 1 = 1 - δ by ring, Real.rpow_one] at h1
  calc ∫ p in cutoffDomain3 r R, weightedCutoffIntegrand δ (bufetovCutoff r R) p
        ∂(volume.prod volume) ≤
      2 * r * (2 * (1 / (1 * (R - r)) + 1 / ((1 - δ) * (R - r) ^ (1 - δ)))) := h1
    _ = 4 * r * (1 / (R - r) + 1 / ((1 - δ) * (R - r) ^ (1 - δ))) := by ring

/-! ### Domain 4 estimates -/

private noncomputable def domain4UpperKernel (δ R : ℝ) (p : ℝ × ℝ) : ℝ :=
  ((Real.log p.1 - Real.log p.2) / (p.1 - p.2)) ^ 2 *
    ((1 + (Real.log (1 + R)) ^ δ) + Real.log (1 + p.2 / p.1) / (Real.log (1 + R)) ^ (1 - δ))

private lemma measurable_domain4UpperKernel (δ R : ℝ) : Measurable (domain4UpperKernel δ R) := by
  unfold domain4UpperKernel
  exact measurable_log_ratio_sq.mul (measurable_const.add
    (((measurable_const.add (measurable_snd.div measurable_fst)).log).div_const _))

private lemma domain4UpperKernel_congr_scale {δ R x y : ℝ} (hx0 : 0 < x) (hy0 : 0 < y) :
    domain4UpperKernel δ R (x, y) =
      x⁻¹ ^ 2 * ((Real.log (x⁻¹ * y) / (x⁻¹ * y - 1)) ^ 2 *
        ((1 + (Real.log (1 + R)) ^ δ) +
          Real.log (1 + x⁻¹ * y) / (Real.log (1 + R)) ^ (1 - δ))) := by
  dsimp only [domain4UpperKernel]
  have heq : ((Real.log x - Real.log y) / (x - y)) ^ 2 =
      x⁻¹ ^ 2 * ((-Real.log x + Real.log y) / (x⁻¹ * y - 1)) ^ 2 := by
    rw [show x⁻¹ * y - 1 = x⁻¹ * (y - x) by rw [mul_sub, inv_mul_cancel₀ hx0.ne'],
      show -Real.log x + Real.log y = -(Real.log x - Real.log y) by ring,
      show x - y = -(y - x) by ring]
    field_simp [hx0.ne']
  rw [heq, ← inv_mul_eq_div, Real.log_mul (inv_ne_zero hx0.ne') hy0.ne', Real.log_inv]; ring_nf

private lemma domain4_pointwise_bound {δ r R : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hr0 : 0 < r) (hrR : r < R) {p : ℝ × ℝ} (hp : p ∈ cutoffDomain4 r R) :
    weightedCutoffIntegrand δ (bufetovCutoff r R) p ≤
      ((max 1 r) ^ 2 / (Real.log (1 + R - r)) ^ 2) * domain4UpperKernel δ R (|p.1|, |p.2|) := by
  rw [cutoffDomain4_def] at hp; simp only [mem_prod, mem_ofPred_eq] at hp
  rcases hp with ⟨⟨hx1, hx2⟩, hy⟩
  let L : ℝ := Real.log (1 + R - r)
  let A : ℝ := L - Real.log (1 + |p.1| - r)
  rw [weightedCutoffIntegrand_def, bufetovCutoff_eq_sub_of_lt hx1 hx2,
    bufetovCutoff_eq_zero_of_abs_ge hrR (le_of_lt hy)]
  have hL : 0 < L := Real.log_pos (by linarith)
  have hdiff_ne : |p.1| - |p.2| ≠ 0 := by linarith
  have hxy_ge : |(|p.1| - |p.2|)| ≤ |p.1 - p.2| := abs_sub_abs_le_abs_sub' p.1 p.2
  have hxy_le : |p.1 - p.2| ≤ |p.1| * (1 + |p.2| / |p.1|) := by
    have hx_pos : 0 < |p.1| := hr0.trans hx1
    have hrew : |p.1| * (1 + |p.2| / |p.1|) = |p.1| + |p.2| := by field_simp [hx_pos.ne']
    rw [hrew]; exact abs_sub p.1 p.2
  have hnum0 : 0 ≤ A := sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
  have hnum : |A| ≤ max 1 r * |(Real.log |p.1| - Real.log |p.2|)| := by
    rw [abs_of_nonneg hnum0]
    calc L - Real.log (1 + |p.1| - r) ≤ Real.log (1 + |p.2| - r) - Real.log (1 + |p.1| - r) :=
          sub_le_sub_right (Real.log_le_log (by linarith) (by linarith)) _
      _ ≤ |(Real.log (1 + |p.1| - r) - Real.log (1 + |p.2| - r))| := by
          rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ max 1 r * |(Real.log |p.1| - Real.log |p.2|)| :=
          abs_log_one_add_sub_le hr0 hx1 (hrR.trans hy)
  have hAL : (1 - Real.log (1 + |p.1| - r) / L) - 0 = A / L := by
    dsimp [A]; rw [sub_zero]; field_simp [hL.ne']
  rw [hAL]
  have hq : ((A / L) / (p.1 - p.2)) ^ 2 ≤
      ((max 1 r) ^ 2 / L ^ 2) * ((Real.log |p.1| - Real.log |p.2|) / (|p.1| - |p.2|)) ^ 2 := by
    rw [← sq_abs ((A / L) / (p.1 - p.2)), abs_div, abs_div, abs_of_pos hL,
      ← sq_abs ((Real.log |p.1| - Real.log |p.2|) / (|p.1| - |p.2|)), abs_div]
    calc ((|A| / L) / |p.1 - p.2|) ^ 2 ≤
          ((max 1 r * |(Real.log |p.1| - Real.log |p.2|)| / L) / |(|p.1| - |p.2|)|) ^ 2 := by gcongr
      _ = ((max 1 r) ^ 2 / L ^ 2) *
            (|(Real.log |p.1| - Real.log |p.2|)| / |(|p.1| - |p.2|)|) ^ 2 := by ring
  have hw : 1 + (Real.log (1 + |p.1 - p.2|)) ^ δ ≤ (1 + (Real.log (1 + R)) ^ δ) +
      Real.log (1 + |p.2| / |p.1|) / (Real.log (1 + R)) ^ (1 - δ) := by
    have h1 : (Real.log (1 + |p.1 - p.2|)) ^ δ ≤ (Real.log (1 + R * (1 + |p.2| / |p.1|))) ^ δ := by
      refine Real.rpow_le_rpow (Real.log_nonneg (by linarith [abs_nonneg (p.1 - p.2)]))
        (Real.log_le_log (by linarith [abs_nonneg (p.1 - p.2)]) ?_) hδ0.le
      have hnonneg : 0 ≤ 1 + |p.2| / |p.1| := by positivity
      nlinarith
    linarith [rpow_log_one_add_mul_le hδ0 hδ1 (hr0.trans hrR)
      (div_nonneg (abs_nonneg p.2) (abs_nonneg p.1))]
  have hw0 : 0 ≤ 1 + (Real.log (1 + |p.1 - p.2|)) ^ δ :=
    add_nonneg zero_le_one
      (Real.rpow_nonneg (Real.log_nonneg (by linarith [abs_nonneg (p.1 - p.2)])) δ)
  dsimp only [domain4UpperKernel]
  calc ((A / L) / (p.1 - p.2)) ^ 2 * (1 + (Real.log (1 + |p.1 - p.2|)) ^ δ) ≤
      (((max 1 r) ^ 2 / L ^ 2) * ((Real.log |p.1| - Real.log |p.2|) / (|p.1| - |p.2|)) ^ 2) *
        ((1 + (Real.log (1 + R)) ^ δ) +
          Real.log (1 + |p.2| / |p.1|) / (Real.log (1 + R)) ^ (1 - δ)) := by gcongr
    _ = ((max 1 r) ^ 2 / L ^ 2) * (((Real.log |p.1| - Real.log |p.2|) / (|p.1| - |p.2|)) ^ 2 *
          ((1 + (Real.log (1 + R)) ^ δ) +
            Real.log (1 + |p.2| / |p.1|) / (Real.log (1 + R)) ^ (1 - δ))) := by ring

private lemma integrableOn_domain4Ref1D (a b : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (Real.log t / (t - 1)) ^ 2 * (a + Real.log (1 + t) / b)) (Ioi 1) := by
  have hint1 := integrableOn_log_div_sub_one_sq.mono_set (Ioi_subset_Ioi zero_le_one)
  have hsum : IntegrableOn
      (fun t : ℝ ↦ a * (Real.log t / (t - 1)) ^ 2 +
        ((Real.log t / (t - 1)) ^ 2 * Real.log (1 + t)) / b) (Ioi 1) :=
    (hint1.const_mul a).add (integrableOn_log_div_sub_one_sq_mul_log_one_add.div_const b)
  exact hsum.congr_fun (fun _ _ ↦ by ring) measurableSet_Ioi

private lemma domain4UpperKernel_integral_right_le {δ r R x : ℝ}
    (hr0 : 0 < r) (hrR : r < R) (hx : x ∈ Ioo r R) :
    ∫ y in Ioi R, domain4UpperKernel δ R (x, y) ≤
      x⁻¹ * ((1 + (Real.log (1 + R)) ^ δ) * (∫ t in Ioi (1 : ℝ), (Real.log t / (t - 1)) ^ 2) +
        (∫ t in Ioi (1 : ℝ), (Real.log t / (t - 1)) ^ 2 * Real.log (1 + t)) /
          (Real.log (1 + R)) ^ (1 - δ)) := by
  let a : ℝ := 1 + (Real.log (1 + R)) ^ δ
  let b : ℝ := (Real.log (1 + R)) ^ (1 - δ)
  let M : ℝ := a * (∫ t in Ioi (1 : ℝ), (Real.log t / (t - 1)) ^ 2) +
      (∫ t in Ioi (1 : ℝ), (Real.log t / (t - 1)) ^ 2 * Real.log (1 + t)) / b
  have hlog1R_pos : 0 < Real.log (1 + R) := Real.log_pos (by linarith [hr0.trans hrR])
  have ha : 0 ≤ a := add_nonneg zero_le_one (Real.rpow_nonneg hlog1R_pos.le δ)
  have hb : 0 < b := Real.rpow_pos_of_pos hlog1R_pos _
  have hx0 : 0 < x := hr0.trans hx.1
  rw [show ∫ y in Ioi R, domain4UpperKernel δ R (x, y) = x⁻¹ ^ 2 * ∫ y in Ioi R,
        (Real.log (x⁻¹ * y) / (x⁻¹ * y - 1)) ^ 2 * (a + Real.log (1 + x⁻¹ * y) / b) from by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦
        domain4UpperKernel_congr_scale hx0 ((hr0.trans hrR).trans hy),
    integral_comp_mul_left_Ioi
      (fun t : ℝ ↦ (Real.log t / (t - 1)) ^ 2 * (a + Real.log (1 + t) / b)) R (inv_pos.mpr hx0),
    inv_inv, smul_eq_mul]
  have hsub_le : ∫ t in Ioi (x⁻¹ * R),
      (Real.log t / (t - 1)) ^ 2 * (a + Real.log (1 + t) / b) ≤ M := by
    have h1 : ∫ t in Ioi (x⁻¹ * R), (Real.log t / (t - 1)) ^ 2 * (a + Real.log (1 + t) / b) ≤
        ∫ t in Ioi (1 : ℝ), (Real.log t / (t - 1)) ^ 2 * (a + Real.log (1 + t) / b) := by
      refine setIntegral_mono_set (integrableOn_domain4Ref1D a b)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ mul_nonneg (sq_nonneg _)
          (add_nonneg ha (div_nonneg (Real.log_nonneg (by linarith [mem_Ioi.mp ht])) hb.le))) ?_
      refine ae_of_all _ fun t ht ↦ ?_
      have h1 : 1 ≤ x⁻¹ * R := by rw [inv_mul_eq_div]; exact ((one_lt_div hx0).mpr hx.2).le
      exact h1.trans_lt ht
    have hsplit : ∫ t in Ioi (1 : ℝ),
        (Real.log t / (t - 1)) ^ 2 * (a + Real.log (1 + t) / b) = M := by
      have hint1 := integrableOn_log_div_sub_one_sq.mono_set (Ioi_subset_Ioi zero_le_one)
      rw [show ∫ t in Ioi (1 : ℝ), (Real.log t / (t - 1)) ^ 2 * (a + Real.log (1 + t) / b) =
            ∫ t in Ioi (1 : ℝ), (a * (Real.log t / (t - 1)) ^ 2 +
              ((Real.log t / (t - 1)) ^ 2 * Real.log (1 + t)) / b) from
          setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring,
        integral_add (hint1.const_mul a)
          (integrableOn_log_div_sub_one_sq_mul_log_one_add.div_const b),
        integral_const_mul, integral_div]
    linarith
  calc x⁻¹ ^ 2 * (x * ∫ t in Ioi (x⁻¹ * R),
        (Real.log t / (t - 1)) ^ 2 * (a + Real.log (1 + t) / b)) ≤
      x⁻¹ ^ 2 * (x * M) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsub_le hx0.le) (sq_nonneg _)
    _ = x⁻¹ * M := by field_simp [hx0.ne']

private lemma integrableOn_domain4UpperKernel {δ r R : ℝ}
    (_hδ0 : 0 < δ) (_hδ1 : δ < 1) (hr0 : 0 < r) (hrR : r < R) :
    IntegrableOn (domain4UpperKernel δ R) (Ioo r R ×ˢ Ioi R) (volume.prod volume) := by
  let a : ℝ := 1 + (Real.log (1 + R)) ^ δ
  let b : ℝ := (Real.log (1 + R)) ^ (1 - δ)
  have hlog1R_pos : 0 < Real.log (1 + R) := Real.log_pos (by linarith [hr0.trans hrR])
  have ha : 0 ≤ a := add_nonneg zero_le_one (Real.rpow_nonneg hlog1R_pos.le δ)
  have hb : 0 < b := Real.rpow_pos_of_pos hlog1R_pos _
  rw [IntegrableOn, ← Measure.prod_restrict,
    integrable_prod_iff (measurable_domain4UpperKernel δ R).aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hr0.trans hx.1
    let e := Homeomorph.mulLeft₀ x⁻¹ (inv_ne_zero hx0.ne')
    have he_eq : (⇑e : ℝ → ℝ) = (x⁻¹ * ·) := rfl
    have hpre : Ioi R = e ⁻¹' Ioi (R / x) := by
      ext y; simp only [mem_preimage, he_eq, mem_Ioi]
      constructor <;> intro h
      · rw [div_lt_iff₀ hx0]; nlinarith [inv_mul_cancel₀ hx0.ne']
      · rw [div_lt_iff₀ hx0] at h; nlinarith [inv_mul_cancel₀ hx0.ne']
    have hmap : Measure.map ⇑e (volume.restrict (Ioi R)) =
        ENNReal.ofReal x • volume.restrict (Ioi (R / x)) := by
      rw [hpre, ← e.measurableEmbedding.restrict_map, he_eq,
        Real.map_volume_mul_left (inv_ne_zero hx0.ne'), Measure.restrict_smul, inv_inv,
        abs_of_pos hx0]
    have hsub1 := ((integrableOn_domain4Ref1D a b).mono_set
      (Ioi_subset_Ioi ((one_lt_div hx0).mpr hx.2).le)).smul_measure
      (c := ENNReal.ofReal x) ENNReal.ofReal_ne_top
    have hsub2' : Integrable (fun t ↦ (Real.log t / (t - 1)) ^ 2 * (a + Real.log (1 + t) / b))
        (Measure.map ⇑e (volume.restrict (Ioi R))) := hmap.symm ▸ hsub1
    refine IntegrableOn.congr_fun
      (((e.measurableEmbedding.integrable_map_iff).mp hsub2').mul_const (x⁻¹ ^ 2))
      (fun y hy ↦ ?_) measurableSet_Ioi
    rw [domain4UpperKernel_congr_scale hx0 ((hr0.trans hrR).trans hy)]; dsimp [a, b, e]; ring
  · let M : ℝ := a * (∫ t in Ioi (1 : ℝ), (Real.log t / (t - 1)) ^ 2) +
        (∫ t in Ioi (1 : ℝ), (Real.log t / (t - 1)) ^ 2 * Real.log (1 + t)) / b
    refine (integrableOn_inv_mul_const hr0 M).mono'
      ((measurable_domain4UpperKernel δ R).norm.stronglyMeasurable.integral_prod_right'
        ).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hr0.trans hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hnonneg : ∀ y ∈ Ioi R, 0 ≤ domain4UpperKernel δ R (x, y) := fun y hy ↦ by
      dsimp only [domain4UpperKernel]; refine mul_nonneg (sq_nonneg _) ?_
      have hy0 : 0 ≤ y / x := div_nonneg ((hr0.trans hrR).trans (mem_Ioi.mp hy)).le hx0.le
      exact add_nonneg ha (div_nonneg (Real.log_nonneg (by linarith)) hb.le)
    rw [setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ Real.norm_of_nonneg (hnonneg y hy)]
    exact domain4UpperKernel_integral_right_le hr0 hrR hx

/-- Integrability of the weighted cutoff integrand on $D_4(r, R)$. -/
theorem integrableOn_weightedCutoffIntegrand_domain4 {δ r R : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr0 : 0 < r) (hrR : r < R) :
    IntegrableOn (weightedCutoffIntegrand δ (bufetovCutoff r R)) (cutoffDomain4 r R)
      (volume.prod volume) := by
  let c : ℝ := (max 1 r) ^ 2 / (Real.log (1 + R - r)) ^ 2
  exact integrableOn_cutoffDomain_of_bound (measurableSet_cutoffDomain4 r R)
    (g := fun p : ℝ × ℝ ↦ c * domain4UpperKernel δ R (|p.1|, |p.2|))
    ((integrableOn_abs_prod_Ioo_Ioi hr0.le (hr0.trans hrR).le
      (g := fun x y ↦ domain4UpperKernel δ R (x, y)) (measurable_domain4UpperKernel δ R)
      (integrableOn_domain4UpperKernel hδ0 hδ1 hr0 hrR)).const_mul c)
    fun _ hp ↦ domain4_pointwise_bound hδ0 hδ1 hr0 hrR hp

/-- Upper bound (Eq. (12), `main.tex:654–656`) on the integral over $D_4(r, R)$. -/
theorem setIntegral_weightedCutoffIntegrand_domain4_le {δ r R : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr0 : 0 < r) (hrR : r < R) :
    ∫ p in cutoffDomain4 r R, weightedCutoffIntegrand δ (bufetovCutoff r R) p
        ∂(volume.prod volume) ≤
      4 * (max 1 r) ^ 2 * (Real.log R - Real.log r) / (Real.log (1 + R - r)) ^ 2 *
        ((1 + (Real.log (1 + R)) ^ δ) *
          (∫ t in Ioi (1 : ℝ), (Real.log t / (t - 1)) ^ 2) +
          (∫ t in Ioi (1 : ℝ), (Real.log t / (t - 1)) ^ 2 * Real.log (1 + t)) /
            (Real.log (1 + R)) ^ (1 - δ)) := by
  let c : ℝ := (max 1 r) ^ 2 / (Real.log (1 + R - r)) ^ 2
  have hk := integrableOn_domain4UpperKernel hδ0 hδ1 hr0 hrR
  have hint_abs := integrableOn_abs_prod_Ioo_Ioi hr0.le (hr0.trans hrR).le
    (g := fun x y ↦ domain4UpperKernel δ R (x, y)) (measurable_domain4UpperKernel δ R) hk
  have h1 := setIntegral_cutoffDomain_le_of_bound (measurableSet_cutoffDomain4 r R)
    (g := fun p : ℝ × ℝ ↦ c * domain4UpperKernel δ R (|p.1|, |p.2|))
    (hint_abs.const_mul c) fun _ hp ↦ domain4_pointwise_bound hδ0 hδ1 hr0 hrR hp
  rw [integral_const_mul, cutoffDomain4_def, setIntegral_prod _ hint_abs] at h1
  simp_rw [fun x : ℝ ↦
    setIntegral_abs_Ioi (hr0.trans hrR).le (fun y : ℝ ↦ domain4UpperKernel δ R (|x|, y))] at h1
  rw [integral_const_mul,
    setIntegral_abs_Ioo hr0.le (fun x : ℝ ↦ ∫ y in Ioi R, domain4UpperKernel δ R (x, y)),
    ← setIntegral_prod _ hk] at h1
  let M : ℝ := (1 + (Real.log (1 + R)) ^ δ) *
      (∫ t in Ioi (1 : ℝ), (Real.log t / (t - 1)) ^ 2) +
      (∫ t in Ioi (1 : ℝ), (Real.log t / (t - 1)) ^ 2 * Real.log (1 + t)) /
        (Real.log (1 + R)) ^ (1 - δ)
  have hinner : ∫ p in Ioo r R ×ˢ Ioi R, domain4UpperKernel δ R p ∂(volume.prod volume) ≤
      (Real.log R - Real.log r) * M := by
    rw [setIntegral_prod _ hk]
    calc ∫ x in Ioo r R, ∫ y in Ioi R, domain4UpperKernel δ R (x, y) ≤
          ∫ x in Ioo r R, x⁻¹ * M :=
        setIntegral_mono_on
          (Integrable.integral_prod_left
            (by rw [Measure.prod_restrict]; exact integrableOn_domain4UpperKernel hδ0 hδ1 hr0 hrR))
          (integrableOn_inv_mul_const hr0 M)
          measurableSet_Ioo fun _ hx ↦ domain4UpperKernel_integral_right_le hr0 hrR hx
      _ = (Real.log R - Real.log r) * M := by rw [integral_mul_const, integral_Ioo_inv hr0 hrR]
  have hc0 : 0 ≤ c := div_nonneg (sq_nonneg _) (sq_nonneg _)
  calc ∫ p in cutoffDomain4 r R, weightedCutoffIntegrand δ (bufetovCutoff r R) p
        ∂(volume.prod volume) ≤
      c * (2 * (2 * ∫ p in Ioo r R ×ˢ Ioi R, domain4UpperKernel δ R p ∂(volume.prod volume))) := h1
    _ ≤ c * (2 * (2 * ((Real.log R - Real.log r) * M))) := by gcongr
    _ = 4 * (max 1 r) ^ 2 * (Real.log R - Real.log r) / (Real.log (1 + R - r)) ^ 2 * M := by
      dsimp [c]; ring

/-! ### Global integrability, limit as $R \to +\infty$, and Lemma B -/

private noncomputable def swapHomeo : ℝ × ℝ ≃ₜ ℝ × ℝ := Homeomorph.prodComm ℝ ℝ

private noncomputable def symmDomain (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := S ∪ swapHomeo ⁻¹' S

private lemma measurableSet_symmDomain {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    MeasurableSet (symmDomain S) := hS.union (hS.preimage swapHomeo.continuous.measurable)

private lemma map_swapHomeo_restrict {S : Set (ℝ × ℝ)} :
    Measure.map ⇑swapHomeo ((volume.prod volume).restrict (swapHomeo ⁻¹' S)) =
      (volume.prod volume).restrict S := by
  have heq : (⇑swapHomeo : ℝ × ℝ → ℝ × ℝ) = Prod.swap := rfl
  rw [← swapHomeo.measurableEmbedding.restrict_map, heq, Measure.prod_swap]

private lemma integrableOn_swap_domain {δ r R : ℝ} {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hint : IntegrableOn (weightedCutoffIntegrand δ (bufetovCutoff r R)) S (volume.prod volume)) :
    IntegrableOn (weightedCutoffIntegrand δ (bufetovCutoff r R)) (swapHomeo ⁻¹' S)
      (volume.prod volume) := by
  have hint' : Integrable (weightedCutoffIntegrand δ (bufetovCutoff r R))
      (Measure.map ⇑swapHomeo ((volume.prod volume).restrict (swapHomeo ⁻¹' S))) :=
    map_swapHomeo_restrict.symm ▸ hint
  exact IntegrableOn.congr_fun (swapHomeo.measurableEmbedding.integrable_map_iff.mp hint')
    (fun p _ ↦ weightedCutoffIntegrand_swap δ (bufetovCutoff r R) p)
    (hS.preimage swapHomeo.continuous.measurable)

private lemma integrableOn_symmDomain {δ r R : ℝ} {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hint : IntegrableOn (weightedCutoffIntegrand δ (bufetovCutoff r R)) S (volume.prod volume)) :
    IntegrableOn (weightedCutoffIntegrand δ (bufetovCutoff r R)) (symmDomain S)
      (volume.prod volume) := hint.union (integrableOn_swap_domain hS hint)

private lemma setIntegral_union_le {f : ℝ × ℝ → ℝ} (hf : ∀ p, 0 ≤ f p)
    {s t : Set (ℝ × ℝ)} (ht : MeasurableSet t)
    (hfs : IntegrableOn f s (volume.prod volume)) (hft : IntegrableOn f t (volume.prod volume)) :
    ∫ p in s ∪ t, f p ∂(volume.prod volume) ≤
      (∫ p in s, f p ∂(volume.prod volume)) + ∫ p in t, f p ∂(volume.prod volume) := by
  rw [show s ∪ t = (s \ t) ∪ t from by
      ext x; simp only [mem_union, Set.mem_sdiff]; by_cases hx : x ∈ t <;> simp [hx],
    setIntegral_union disjoint_sdiff_self_left ht (hfs.mono_set sdiff_subset) hft]
  have hmono : ∫ p in s \ t, f p ∂(volume.prod volume) ≤ ∫ p in s, f p ∂(volume.prod volume) :=
    setIntegral_mono_set hfs (ae_of_all _ hf) (ae_of_all _ fun _ hx ↦ hx.1)
  linarith

private lemma setIntegral_symmDomain_le {δ r R : ℝ} {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hint : IntegrableOn (weightedCutoffIntegrand δ (bufetovCutoff r R)) S (volume.prod volume)) :
    ∫ p in symmDomain S, weightedCutoffIntegrand δ (bufetovCutoff r R) p ∂(volume.prod volume) ≤
      2 * ∫ p in S, weightedCutoffIntegrand δ (bufetovCutoff r R) p ∂(volume.prod volume) := by
  have hmeas : MeasurableSet (swapHomeo ⁻¹' S) := hS.preimage swapHomeo.continuous.measurable
  have hswap : ∫ p in swapHomeo ⁻¹' S, weightedCutoffIntegrand δ (bufetovCutoff r R) p
        ∂(volume.prod volume) =
      ∫ p in S, weightedCutoffIntegrand δ (bufetovCutoff r R) p ∂(volume.prod volume) := by
    rw [← map_swapHomeo_restrict (S := S), swapHomeo.measurableEmbedding.integral_map]
    exact setIntegral_congr_fun hmeas fun p _ ↦
      (weightedCutoffIntegrand_swap δ (bufetovCutoff r R) p).symm
  have hle := setIntegral_union_le (weightedCutoffIntegrand_nonneg (bufetovCutoff r R))
    hmeas hint (integrableOn_swap_domain hS hint)
  unfold symmDomain; linarith

private noncomputable def activeCutoffsUnion (r R : ℝ) : Set (ℝ × ℝ) :=
  cutoffDomain1 r R ∪ symmDomain (cutoffDomain2 r R) ∪
    symmDomain (cutoffDomain3 r R) ∪ symmDomain (cutoffDomain4 r R)

private lemma measurableSet_activeCutoffsUnion (r R : ℝ) :
    MeasurableSet (activeCutoffsUnion r R) :=
  (((measurableSet_cutoffDomain1 r R).union
    (measurableSet_symmDomain (measurableSet_cutoffDomain2 r R))).union
    (measurableSet_symmDomain (measurableSet_cutoffDomain3 r R))).union
    (measurableSet_symmDomain (measurableSet_cutoffDomain4 r R))

private lemma integrableOn_activeCutoffsUnion {δ r R : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr0 : 0 < r) (hrR : r < R) :
    IntegrableOn (weightedCutoffIntegrand δ (bufetovCutoff r R)) (activeCutoffsUnion r R)
      (volume.prod volume) :=
  (((integrableOn_weightedCutoffIntegrand_domain1 hδ0 hδ1 hr0 hrR).union
    (integrableOn_symmDomain (measurableSet_cutoffDomain2 r R)
      (integrableOn_weightedCutoffIntegrand_domain2 hδ0 hδ1 hr0 hrR))).union
    (integrableOn_symmDomain (measurableSet_cutoffDomain3 r R)
      (integrableOn_weightedCutoffIntegrand_domain3 hδ0 hδ1 hr0 hrR))).union
    (integrableOn_symmDomain (measurableSet_cutoffDomain4 r R)
      (integrableOn_weightedCutoffIntegrand_domain4 hδ0 hδ1 hr0 hrR))

private lemma ae_eq_indicator_activeCutoffsUnion {δ r R : ℝ} (hrR : r < R) :
    weightedCutoffIntegrand δ (bufetovCutoff r R) =ᵐ[volume.prod volume]
      (activeCutoffsUnion r R).indicator (weightedCutoffIntegrand δ (bufetovCutoff r R)) := by
  have hvol_eq : ∀ c : ℝ, volume {x : ℝ | |x| = c} = 0 := fun c ↦
    measure_mono_null (fun x hx ↦ by
      rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl (by simp; linarith [mem_ofPred_eq.mp hx])
      · exact Or.inr (by simp; linarith [mem_ofPred_eq.mp hx]))
      (measure_union_null (measure_singleton c) (measure_singleton (-c)))
  have hnull : (volume.prod volume) ({p : ℝ × ℝ | |p.1| = r} ∪ {p : ℝ × ℝ | |p.1| = R} ∪
      {p : ℝ × ℝ | |p.2| = r} ∪ {p : ℝ × ℝ | |p.2| = R}) = 0 := by
    have h1 : ∀ c : ℝ, (volume.prod volume) {p : ℝ × ℝ | |p.1| = c} = 0 := fun c ↦ by
      rw [show {p : ℝ × ℝ | |p.1| = c} = {x : ℝ | |x| = c} ×ˢ univ by ext; simp,
        Measure.prod_prod, hvol_eq, zero_mul]
    have h2 : ∀ c : ℝ, (volume.prod volume) {p : ℝ × ℝ | |p.2| = c} = 0 := fun c ↦ by
      rw [show {p : ℝ × ℝ | |p.2| = c} = univ ×ˢ {y : ℝ | |y| = c} by ext; simp,
        Measure.prod_prod, hvol_eq, mul_zero]
    exact measure_union_null (measure_union_null (measure_union_null (h1 r) (h1 R)) (h2 r)) (h2 R)
  filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
  by_cases hmem : p ∈ activeCutoffsUnion r R
  · simp [hmem]
  rw [indicator_of_notMem hmem]
  simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or] at hp
  rcases hp with ⟨⟨⟨hx_r, hx_R⟩, hy_r⟩, hy_R⟩
  have htrich : ∀ x : ℝ, |x| ≠ r → |x| ≠ R → |x| < r ∨ (r < |x| ∧ |x| < R) ∨ R < |x| :=
    fun x hxr hxR ↦ by
      rcases lt_or_gt_of_ne hxr with h1 | h1
      · exact Or.inl h1
      · rcases lt_or_gt_of_ne hxR with h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr h2)
  have hzero : bufetovCutoff r R p.1 = bufetovCutoff r R p.2 := by
    rcases htrich p.1 hx_r hx_R with hx1 | hx2 | hx3 <;>
    rcases htrich p.2 hy_r hy_R with hy1 | hy2 | hy3
    · rw [bufetovCutoff_eq_one_of_abs_le hx1.le, bufetovCutoff_eq_one_of_abs_le hy1.le]
    · exact absurd
        (Or.inl (Or.inl (Or.inr (Or.inl (by rw [cutoffDomain2_def]; exact ⟨hx1, hy2⟩))))) hmem
    · exact absurd
        (Or.inl (Or.inr (Or.inl (by rw [cutoffDomain3_def]; exact ⟨hx1, hy3⟩)))) hmem
    · exact absurd
        (Or.inl (Or.inl (Or.inr (Or.inr (by rw [cutoffDomain2_def]; exact ⟨hy1, hx2⟩))))) hmem
    · exact absurd
        (Or.inl (Or.inl (Or.inl (by rw [cutoffDomain1_def]; exact ⟨hx2, hy2⟩)))) hmem
    · exact absurd (Or.inr (Or.inl (by rw [cutoffDomain4_def]; exact ⟨hx2, hy3⟩))) hmem
    · exact absurd (Or.inl (Or.inr (Or.inr (by rw [cutoffDomain3_def]; exact ⟨hy1, hx3⟩)))) hmem
    · exact absurd (Or.inr (Or.inr (by rw [cutoffDomain4_def]; exact ⟨hy2, hx3⟩))) hmem
    · rw [bufetovCutoff_eq_zero_of_abs_ge hrR hx3.le, bufetovCutoff_eq_zero_of_abs_ge hrR hy3.le]
  simp [weightedCutoffIntegrand_def, hzero]

/-- Global integrability of the weighted cutoff integrand for `bufetovCutoff r R` on $\mathbb{R}^2$
when `0 < δ < 1` and `0 < r < R`. -/
theorem integrable_weightedCutoffIntegrand {δ r R : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr0 : 0 < r) (hrR : r < R) :
    Integrable (weightedCutoffIntegrand δ (bufetovCutoff r R)) (volume.prod volume) :=
  ((integrableOn_activeCutoffsUnion hδ0 hδ1 hr0 hrR).integrable_indicator
    (measurableSet_activeCutoffsUnion r R)).congr (ae_eq_indicator_activeCutoffsUnion hrR).symm

private lemma weightedCutoffEnergy_bufetovCutoff_le {δ r R : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr0 : 0 < r) (hrR : r < R) :
    weightedCutoffEnergy δ (bufetovCutoff r R) ≤
      (∫ p in cutoffDomain1 r R, weightedCutoffIntegrand δ (bufetovCutoff r R) p
        ∂(volume.prod volume)) +
      2 * (∫ p in cutoffDomain2 r R, weightedCutoffIntegrand δ (bufetovCutoff r R) p
        ∂(volume.prod volume)) +
      2 * (∫ p in cutoffDomain3 r R, weightedCutoffIntegrand δ (bufetovCutoff r R) p
        ∂(volume.prod volume)) +
      2 * (∫ p in cutoffDomain4 r R, weightedCutoffIntegrand δ (bufetovCutoff r R) p
        ∂(volume.prod volume)) := by
  have hd1 := integrableOn_weightedCutoffIntegrand_domain1 hδ0 hδ1 hr0 hrR
  have hd2 := integrableOn_weightedCutoffIntegrand_domain2 hδ0 hδ1 hr0 hrR
  have hd3 := integrableOn_weightedCutoffIntegrand_domain3 hδ0 hδ1 hr0 hrR
  have hd4 := integrableOn_weightedCutoffIntegrand_domain4 hδ0 hδ1 hr0 hrR
  have hs2 := integrableOn_symmDomain (measurableSet_cutoffDomain2 r R) hd2
  have hs3 := integrableOn_symmDomain (measurableSet_cutoffDomain3 r R) hd3
  have hs4 := integrableOn_symmDomain (measurableSet_cutoffDomain4 r R) hd4
  have hnn := weightedCutoffIntegrand_nonneg (δ := δ) (bufetovCutoff r R)
  rw [weightedCutoffEnergy_def, integral_congr_ae (ae_eq_indicator_activeCutoffsUnion hrR),
    integral_indicator (measurableSet_activeCutoffsUnion r R), activeCutoffsUnion]
  have hu3 := setIntegral_union_le hnn
    (measurableSet_symmDomain (measurableSet_cutoffDomain4 r R)) ((hd1.union hs2).union hs3) hs4
  have hu2 := setIntegral_union_le hnn
    (measurableSet_symmDomain (measurableSet_cutoffDomain3 r R)) (hd1.union hs2) hs3
  have hu1 := setIntegral_union_le hnn
    (measurableSet_symmDomain (measurableSet_cutoffDomain2 r R)) hd1 hs2
  have hb2 := setIntegral_symmDomain_le (measurableSet_cutoffDomain2 r R) hd2
  have hb3 := setIntegral_symmDomain_le (measurableSet_cutoffDomain3 r R) hd3
  have hb4 := setIntegral_symmDomain_le (measurableSet_cutoffDomain4 r R) hd4
  linarith

private lemma tendsto_log_rpow_ratio {α β : ℝ} (hpos : 0 < β - α) :
    Tendsto (fun R : ℝ ↦ (Real.log R) ^ α / (Real.log R) ^ β) atTop (𝓝 0) := by
  have hev : (fun R : ℝ ↦ (Real.log R) ^ α / (Real.log R) ^ β) =ᶠ[atTop]
      fun R : ℝ ↦ (Real.log R) ^ (-(β - α)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    rw [← Real.rpow_sub (Real.log_pos hR)]; ring_nf
  rw [tendsto_congr' hev]
  exact (tendsto_rpow_neg_atTop hpos).comp Real.tendsto_log_atTop

/-- Asymptotic vanishing (Eq. (8), `main.tex:511`) of `weightedCutoffEnergy δ (bufetovCutoff r R)`
as `R → +∞` for fixed `0 < δ < 1` and `0 < r`. -/
theorem tendsto_weightedCutoffEnergy_bufetovCutoff {δ r : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr : 0 < r) :
    Tendsto (fun R ↦ weightedCutoffEnergy δ (bufetovCutoff r R)) atTop (𝓝 0) := by
  let I₁ : ℝ := ∫ t in Ioi (0 : ℝ), (Real.log t / (t - 1)) ^ 2
  let I₂ : ℝ := ∫ t in Ioi (0 : ℝ), (Real.log (1 + t) / t) ^ 2
  let I₄a : ℝ := ∫ t in Ioi (1 : ℝ), (Real.log t / (t - 1)) ^ 2
  let I₄b : ℝ := ∫ t in Ioi (1 : ℝ), (Real.log t / (t - 1)) ^ 2 * Real.log (1 + t)
  let u1 : ℝ → ℝ := fun R ↦ 32 * (max 1 r) ^ 2 * I₁ * ((Real.log R) ^ (1 : ℝ) /
    (Real.log R) ^ (2 : ℝ) + (2 : ℝ) ^ δ * ((Real.log R) ^ (1 + δ) / (Real.log R) ^ (2 : ℝ)))
  let u2 : ℝ → ℝ := fun R ↦ 16 * r * I₂ * ((Real.log R) ^ (0 : ℝ) /
    (Real.log R) ^ (2 : ℝ) + (2 : ℝ) ^ δ * ((Real.log R) ^ δ / (Real.log R) ^ (2 : ℝ)))
  let u3 : ℝ → ℝ := fun R ↦ 4 * r * (1 / (R - r) + 1 / ((1 - δ) * (R - r) ^ (1 - δ)))
  let u4 : ℝ → ℝ := fun R ↦ 32 * (max 1 r) ^ 2 * (I₄a * ((Real.log R) ^ (1 : ℝ) /
    (Real.log R) ^ (2 : ℝ) + (2 : ℝ) ^ δ * ((Real.log R) ^ (1 + δ) / (Real.log R) ^ (2 : ℝ))) +
    (2 : ℝ) ^ (1 - δ) * I₄b * ((Real.log R) ^ (1 : ℝ) / (Real.log R) ^ (3 - δ)))
  have h10 := tendsto_log_rpow_ratio (by norm_num : 0 < (2 : ℝ) - 1)
  have h1d := tendsto_log_rpow_ratio (by linarith : 0 < (2 : ℝ) - (1 + δ))
  have hu1 : Tendsto u1 atTop (𝓝 0) := by
    simpa [u1] using (h10.add (h1d.const_mul ((2 : ℝ) ^ δ))).const_mul (32 * (max 1 r) ^ 2 * I₁)
  have hu2 : Tendsto u2 atTop (𝓝 0) := by
    simpa [u2] using ((tendsto_log_rpow_ratio (by norm_num : 0 < (2 : ℝ) - 0)).add
      ((tendsto_log_rpow_ratio (by linarith : 0 < (2 : ℝ) - δ)).const_mul
        ((2 : ℝ) ^ δ))).const_mul (16 * r * I₂)
  have hu3 : Tendsto u3 atTop (𝓝 0) := by
    have hRr : Tendsto (fun R : ℝ ↦ R - r) atTop atTop := tendsto_id.atTop_add tendsto_const_nhds
    simpa [u3] using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hRr |>.add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (((tendsto_rpow_atTop (by linarith : 0 < 1 - δ)).comp hRr).const_mul_atTop
          (by linarith : 0 < 1 - δ)))).const_mul (4 * r)
  have hu4 : Tendsto u4 atTop (𝓝 0) := by
    simpa [u4] using (((h10.add (h1d.const_mul ((2 : ℝ) ^ δ))).const_mul I₄a).add
      ((tendsto_log_rpow_ratio (by linarith : 0 < (3 - δ) - 1)).const_mul
        ((2 : ℝ) ^ (1 - δ) * I₄b))).const_mul (32 * (max 1 r) ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ((hu1.add (hu2.const_mul 2)).add (hu3.const_mul 2)).add (hu4.const_mul 2))
    (Filter.Eventually.of_forall fun R ↦ by
      rw [weightedCutoffEnergy_def]; exact integral_nonneg (weightedCutoffIntegrand_nonneg _)) ?_
  filter_upwards [eventually_gt_atTop (max (max (2 * r + 4) (r⁻¹ + 4)) 4)] with R hR
  have hrR : r < R := by
    linarith [le_max_left (2 * r + 4) (r⁻¹ + 4), le_max_left (max (2 * r + 4) (r⁻¹ + 4)) 4]
  have hR4 : 4 < R := lt_of_le_of_lt (le_max_right _ _) hR
  have hR2r : 2 * r + 4 < R := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hR
  have hRrinv : r⁻¹ + 4 < R := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hR
  have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith)
  have hlog1R_pos : 0 < Real.log (1 + R) := Real.log_pos (by linarith)
  have hlogRr_ge : Real.log R / 2 ≤ Real.log (1 + R - r) := by
    have h1 : Real.log R ≤ 2 * Real.log (1 + R - r) :=
      calc Real.log R ≤ Real.log ((1 + R - r) ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
        _ = 2 * Real.log (1 + R - r) := Real.log_pow _ 2
    linarith
  have hlog_le_2R : ∀ u : ℝ, 1 ≤ u → u ≤ 1 + 2 * R →
      (Real.log u) ^ δ ≤ (2 : ℝ) ^ δ * (Real.log R) ^ δ := fun u hu1 hu2 ↦ by
    have h1 : Real.log u ≤ 2 * Real.log R :=
      calc Real.log u ≤ Real.log (R ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
        _ = 2 * Real.log R := Real.log_pow R 2
    calc (Real.log u) ^ δ ≤ (2 * Real.log R) ^ δ :=
          Real.rpow_le_rpow (Real.log_nonneg hu1) h1 hδ0.le
      _ = (2 : ℝ) ^ δ * (Real.log R) ^ δ := Real.mul_rpow zero_le_two hlogR_pos.le
  have hlog2R := hlog_le_2R (1 + 2 * R) (by linarith) le_rfl
  have hlogRr_sum := hlog_le_2R (1 + R + r) (by linarith) (by linarith)
  have hlog1R := hlog_le_2R (1 + R) (by linarith) (by linarith)
  have hlog1R_den : (Real.log R / 2) ^ (1 - δ) ≤ (Real.log (1 + R)) ^ (1 - δ) :=
    Real.rpow_le_rpow (by positivity)
      (le_trans hlogRr_ge (Real.log_le_log (by linarith) (by linarith))) (by linarith)
  have hlog_diff : Real.log R - Real.log r ≤ 2 * Real.log R := by
    have hneg : -Real.log r ≤ Real.log R := by
      rw [← Real.log_inv]; exact Real.log_le_log (inv_pos.mpr hr) (by linarith)
    linarith
  have hI1_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ sq_nonneg _
  have hI2_nn : 0 ≤ I₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hI4a_nn : 0 ≤ I₄a := integral_nonneg fun _ ↦ sq_nonneg _
  have hI4b_nn : 0 ≤ I₄b := setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith [mem_Ioi.mp ht]))
  have hden : (Real.log R / 2) ^ 2 ≤ (Real.log (1 + R - r)) ^ 2 := by gcongr
  let J (S : Set (ℝ × ℝ)) : ℝ :=
    ∫ p in S, weightedCutoffIntegrand δ (bufetovCutoff r R) p ∂(volume.prod volume)
  have hb1 : J (cutoffDomain1 r R) ≤ u1 R := by
    have hnum : (1 + (Real.log (1 + 2 * R)) ^ δ) * (Real.log R - Real.log r) ≤
        (1 + (2 : ℝ) ^ δ * (Real.log R) ^ δ) * (2 * Real.log R) :=
      mul_le_mul (by linarith) hlog_diff
        (sub_nonneg.mpr (Real.log_le_log hr hrR.le)) (by positivity)
    calc J (cutoffDomain1 r R) ≤
          4 * (max 1 r) ^ 2 * ((1 + (Real.log (1 + 2 * R)) ^ δ) * (Real.log R - Real.log r)) /
            (Real.log (1 + R - r)) ^ 2 * I₁ := by
          dsimp [J]
          convert setIntegral_weightedCutoffIntegrand_domain1_le hδ0 hδ1 hr hrR using 1; ring
      _ ≤ 4 * (max 1 r) ^ 2 * ((1 + (2 : ℝ) ^ δ * (Real.log R) ^ δ) * (2 * Real.log R)) /
            (Real.log R / 2) ^ 2 * I₁ := by gcongr
      _ = u1 R := by dsimp [u1]; rw [Real.rpow_add hlogR_pos, Real.rpow_one, Real.rpow_two]; ring
  have hb2 : J (cutoffDomain2 r R) ≤ u2 R := by
    calc J (cutoffDomain2 r R) ≤
          4 * r * (1 + (Real.log (1 + R + r)) ^ δ) / (Real.log (1 + R - r)) ^ 2 * I₂ :=
          setIntegral_weightedCutoffIntegrand_domain2_le hδ0 hδ1 hr hrR
      _ ≤ 4 * r * (1 + (2 : ℝ) ^ δ * (Real.log R) ^ δ) / (Real.log R / 2) ^ 2 * I₂ := by gcongr
      _ = u2 R := by dsimp [u2]; rw [Real.rpow_zero, Real.rpow_two]; ring
  have hb3 : J (cutoffDomain3 r R) ≤ u3 R :=
    setIntegral_weightedCutoffIntegrand_domain3_le hδ0 hδ1 hr hrR
  have hb4 : J (cutoffDomain4 r R) ≤ u4 R := by
    have hden2 : 0 < (Real.log R / 2) ^ (1 - δ) := Real.rpow_pos_of_pos (by positivity) _
    have hfac0 : 0 ≤ (1 + (Real.log (1 + R)) ^ δ) * I₄a + I₄b / (Real.log (1 + R)) ^ (1 - δ) :=
      add_nonneg (mul_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg hlog1R_pos.le δ)) hI4a_nn)
        (div_nonneg hI4b_nn (Real.rpow_nonneg hlog1R_pos.le _))
    calc J (cutoffDomain4 r R) ≤
          4 * (max 1 r) ^ 2 * (Real.log R - Real.log r) / (Real.log (1 + R - r)) ^ 2 *
            ((1 + (Real.log (1 + R)) ^ δ) * I₄a + I₄b / (Real.log (1 + R)) ^ (1 - δ)) :=
          setIntegral_weightedCutoffIntegrand_domain4_le hδ0 hδ1 hr hrR
      _ ≤ 4 * (max 1 r) ^ 2 * (2 * Real.log R) / (Real.log R / 2) ^ 2 *
            ((1 + (2 : ℝ) ^ δ * (Real.log R) ^ δ) * I₄a + I₄b / (Real.log R / 2) ^ (1 - δ)) := by
          gcongr
      _ = u4 R := by
          dsimp [u4]; rw [Real.div_rpow hlogR_pos.le zero_le_two, Real.rpow_add hlogR_pos,
            show (3 : ℝ) - δ = 2 + (1 - δ) by ring, Real.rpow_add hlogR_pos,
            Real.rpow_one, Real.rpow_two]
          field_simp [(Real.rpow_pos_of_pos hlogR_pos (1 - δ)).ne']; ring
  have htot : weightedCutoffEnergy δ (bufetovCutoff r R) ≤ J (cutoffDomain1 r R) +
      2 * J (cutoffDomain2 r R) + 2 * J (cutoffDomain3 r R) + 2 * J (cutoffDomain4 r R) :=
    weightedCutoffEnergy_bufetovCutoff_le hδ0 hδ1 hr hrR
  linarith

/-- **Lemma B** (`main.tex:326–331`): for any $0 < \varepsilon < 1$, $0 < \delta < 1$, and
$0 < r < +\infty$, there exists a bounded compactly supported measurable function
$\phi : \mathbb{R} \to \mathbb{R}$ equal to $1$ on $[-r, r]$ whose weighted double-integral
variance energy is strictly less than $\varepsilon$. -/
theorem exists_cutoff_weighted_double_integral_lt {ε δ r : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr : 0 < r) :
    ∃ φ : ℝ → ℝ, Measurable φ ∧ HasCompactSupport φ ∧ (∃ C, ∀ x, |φ x| ≤ C) ∧
      (∀ x ∈ Icc (-r) r, φ x = 1) ∧
      Integrable (weightedCutoffIntegrand δ φ) (volume.prod volume) ∧
      weightedCutoffEnergy δ φ < ε := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp (tendsto_weightedCutoffEnergy_bufetovCutoff hδ0 hδ1 hr)).2
      (min ε 1) (lt_min hε0 zero_lt_one))
  let R : ℝ := max R₀ (r + 1)
  have hrR : r < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨bufetovCutoff r R, measurable_bufetovCutoff r R,
    hasCompactSupport_bufetovCutoff hr hrR, ⟨1, fun x ↦ ?_⟩, fun x hx ↦ ?_,
    integrable_weightedCutoffIntegrand hδ0 hδ1 hr hrR, ?_⟩
  · obtain ⟨h0, h1⟩ := bufetovCutoff_mem_Icc (x := x) hr hrR
    rw [abs_of_nonneg h0]; exact h1
  · exact bufetovCutoff_eq_one_of_abs_le (abs_le.mpr hx)
  · rw [← min_eq_left hε1.le]; exact hR₀ R (le_max_left _ _)

end Papers.arxiv_2407_14168
