module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Pironneau, "Numerical Simulation of
   Polarized Light and Temperature with a Refractive Interface", arXiv:2407.02108,
   https://arxiv.org/abs/2407.02108. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02108.SourceSplits
public import Papers.arxiv_2407_02108.IntegralRepresentation

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.FinCases

/-!
# Exponential Kernel Fubini Interchange and Fresnel Matrix Integrability

Reusable measurability, uniform boundedness, Fubini-Tonelli interchange, and `IntervalIntegrable`
infrastructure on piecewise-constant refractive layers for Olivier Pironneau, *"Numerical Simulation
of Polarized Light and Temperature with a Refractive Interface"* (`arXiv:2407.02108`), using
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_02108
noncomputable section

open Matrix MeasureTheory Filter
open scoped Topology Interval

private lemma eval_intervalIntegral_fin2 {f : ℝ → Fin 2 → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (i : Fin 2) :
    (∫ x in a..b, f x) i = ∫ x in a..b, f x i := by
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  simpa [p] using (p.intervalIntegral_comp_comm hf).symm

private lemma intervalIntegrable_fin2_iff {f : ℝ → Fin 2 → ℝ} {a b : ℝ} :
    IntervalIntegrable f volume a b ↔
      ∀ i : Fin 2, IntervalIntegrable (fun x ↦ f x i) volume a b := by
  simp only [intervalIntegrable_iff]; exact integrable_pi_iff

private lemma mono_Icc_kappa {κ : ℝ → ℝ} {a b p q : ℝ} (hab : a ≤ b)
    (hκ : IntervalIntegrable κ volume a b) (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) :
    IntervalIntegrable κ volume p q :=
  hκ.mono_set (Set.uIcc_subset_uIcc (by rwa [Set.uIcc_of_le hab]) (by rwa [Set.uIcc_of_le hab]))

private lemma continuousOn_kappa_seg {κ : ℝ → ℝ} {a b : ℝ} (left? : Bool) (hab : a ≤ b)
    (hκ : IntervalIntegrable κ volume a b) :
    ContinuousOn (fun z' ↦ if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y)
      (Set.Icc a b) := by
  have hprim := intervalIntegral.continuousOn_primitive_interval' hκ
    (by rw [Set.uIcc_of_le hab]; exact Set.left_mem_Icc.mpr hab)
  rw [Set.uIcc_of_le hab] at hprim
  cases left?
  · refine ((continuousOn_const (c := ∫ y in a..b, κ y)).sub hprim).congr fun z' hz' ↦ ?_
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (mono_Icc_kappa hab hκ (Set.left_mem_Icc.mpr hab) hz')
      (mono_Icc_kappa hab hκ hz' (Set.right_mem_Icc.mpr hab))
    simp only [Bool.false_eq_true, ↓reduceIte, Pi.sub_apply]; linarith
  · exact hprim.congr fun z' _ ↦ by simp

private lemma nonneg_kappa_seg {κ : ℝ → ℝ} {a b : ℝ} (left? : Bool)
    (hκ : ∀ y ∈ Set.Icc a b, 0 ≤ κ y) {z' : ℝ} (hz' : z' ∈ Set.Icc a b) :
    0 ≤ (if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y) := by
  cases left?
  · simpa using intervalIntegral.integral_nonneg hz'.2 fun y hy ↦ hκ y ⟨hz'.1.trans hy.1, hy.2⟩
  · simpa using intervalIntegral.integral_nonneg hz'.1 fun y hy ↦ hκ y ⟨hy.1, hy.2.trans hz'.2⟩

private lemma aesm_intervalIntegrable_of_bdd {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hm : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)))
    (hb : ∀ x ∈ Set.Ioc a b, |f x| ≤ C) : IntervalIntegrable f volume a b := by
  have hio := Measure.integrableOn_of_bounded (μ := volume.restrict (Set.Ioc a b)) (s := Set.univ)
    (by simp [Real.volume_Ioc]) hm (M := C) (by
      rw [Measure.restrict_univ]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs]; exact hb x hx)
  rw [IntegrableOn, Measure.restrict_univ] at hio
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hio

private lemma intervalIntegrable_fin2_of_bounded {f : ℝ → Fin 2 → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hm : ∀ i, AEStronglyMeasurable (fun x ↦ f x i) (volume.restrict (Set.Ioc a b)))
    (hb : ∀ x ∈ Set.Ioc a b, ∀ i, |f x i| ≤ C) : IntervalIntegrable f volume a b :=
  intervalIntegrable_fin2_iff.mpr fun i ↦
    aesm_intervalIntegrable_of_bdd hab (hm i) fun x hx ↦ hb x hx i

private lemma continuous_snellCos (r : ℝ) : Continuous (snellCos r) := by
  rw [show snellCos r = fun μ ↦ Real.sqrt (1 - r ^ 2 * (1 - μ ^ 2)) from
    funext (snellCos_apply r)]
  fun_prop

private lemma snellCos_mem_Icc_zero_one {r μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    snellCos r μ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨snellCos_nonneg r μ, ?_⟩; rw [snellCos_apply, Real.sqrt_le_one]
  nlinarith [sq_nonneg r, show 0 ≤ 1 - μ ^ 2 by nlinarith [hμ.1, hμ.2] ]

private lemma aesm_exp_div_fn (κ η : ℝ → ℝ) (c d : ℝ) (hη : Measurable η) :
    AEStronglyMeasurable (fun μ : ℝ ↦ Real.exp (-∫ y in c..d, κ y / η μ))
      (volume.restrict (Set.Ioc 0 1)) := by
  rw [show (fun μ : ℝ ↦ Real.exp (-∫ y in c..d, κ y / η μ)) =
      fun μ : ℝ ↦ Real.exp (-(∫ y in c..d, κ y) / η μ) from
    funext fun μ ↦ by rw [intervalIntegral.integral_div, neg_div] ]
  exact (Real.continuous_exp.measurable.comp (measurable_const.div hη)).aestronglyMeasurable

private lemma abs_exp_div_fn_le_one {κ : ℝ → ℝ} {c d η : ℝ} (hcd : c ≤ d)
    (hκ : ∀ y ∈ Set.Icc c d, 0 ≤ κ y) (hη : 0 ≤ η) :
    |Real.exp (-∫ y in c..d, κ y / η)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  exact intervalIntegral.integral_nonneg hcd fun y hy ↦ div_nonneg (hκ y hy) hη

private lemma integral_exp_neg_div_le {κ : ℝ → ℝ} {a b η κ₀ : ℝ} (left? : Bool) (hab : a ≤ b)
    (hη : 0 < η) (hκ₀ : 0 < κ₀) (hκ_lb : ∀ y ∈ Set.Icc a b, κ₀ ≤ κ y)
    (hκ_int : IntervalIntegrable κ volume a b) :
    ∫ z' in a..b, Real.exp (-(if left? then ∫ y in a..z', κ y / η else ∫ y in z'..b, κ y / η))
      * η⁻¹ ≤ κ₀⁻¹ := by
  let Kη : ℝ → ℝ := fun z' ↦ if left? then ∫ y in a..z', κ y / η else ∫ y in z'..b, κ y / η
  let L : ℝ → ℝ := fun z' ↦ if left? then z' - a else b - z'
  have hle : ∀ z' ∈ Set.Icc a b,
      Real.exp (-Kη z') * η⁻¹ ≤ Real.exp (-(L z' * (κ₀ / η))) * η⁻¹ := fun z' hz' ↦ by
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ?_)) (inv_nonneg.mpr hη.le)
    cases left?
    · simpa [Kη, L, intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc] using
        intervalIntegral.integral_mono_on hz'.2 intervalIntegrable_const
          ((mono_Icc_kappa hab hκ_int hz' (Set.right_mem_Icc.mpr hab)).div_const η)
          fun y hy ↦ div_le_div_of_nonneg_right (hκ_lb y ⟨hz'.1.trans hy.1, hy.2⟩) hη.le
    · simpa [Kη, L, intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc] using
        intervalIntegral.integral_mono_on hz'.1 intervalIntegrable_const
          ((mono_Icc_kappa hab hκ_int (Set.left_mem_Icc.mpr hab) hz').div_const η)
          fun y hy ↦ div_le_div_of_nonneg_right (hκ_lb y ⟨hy.1, hy.2.trans hz'.2⟩) hη.le
  have hc1 : ContinuousOn (fun z' ↦ Real.exp (-Kη z') * η⁻¹) (Set.Icc a b) :=
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_kappa_seg left? hab (hκ_int.div_const η)).neg).mul_const _
  have hc2 : ContinuousOn (fun z' ↦ Real.exp (-(L z' * (κ₀ / η))) * η⁻¹) (Set.Icc a b) := by
    cases left? <;> dsimp [L] <;> fun_prop
  have hd : ∀ z' ∈ Set.uIcc a b, HasDerivAt
      (fun t ↦ (if left? then -κ₀⁻¹ else κ₀⁻¹) * Real.exp (-(L t * (κ₀ / η))))
      (Real.exp (-(L z' * (κ₀ / η))) * η⁻¹) z' := fun z' _ ↦ by
    cases left? <;> dsimp [L]
    · have h1 : HasDerivAt (fun t ↦ -((b - t) * (κ₀ / η))) (κ₀ / η) z' := by
        simpa [Pi.neg_def] using
          ((((hasDerivAt_id z').const_sub b).mul_const (κ₀ / η)).neg).congr_deriv (by ring)
      refine (h1.exp.const_mul κ₀⁻¹).congr_deriv ?_; field_simp [hκ₀.ne', hη.ne']
    · have h1 : HasDerivAt (fun t ↦ -((t - a) * (κ₀ / η))) (-(κ₀ / η)) z' := by
        simpa [Pi.neg_def] using (((hasDerivAt_id z').sub_const a).mul_const (κ₀ / η)).neg
      refine (h1.exp.const_mul (-κ₀⁻¹)).congr_deriv ?_; field_simp [hκ₀.ne', hη.ne']
  have hmono := intervalIntegral.integral_mono_on hab (hc1.intervalIntegrable_of_Icc
    (μ := volume) hab) (hc2.intervalIntegrable_of_Icc (μ := volume) hab) hle
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc2.intervalIntegrable_of_Icc (μ := volume) hab)] at hmono
  refine hmono.trans ?_; cases left? <;> simp [L] <;>
    nlinarith [inv_pos.mpr hκ₀, Real.exp_pos (-((b - a) * (κ₀ / η)))]

/-- Tonelli/Fubini interchange for exponential radiative transfer kernels on `(0, 1) × (a, b)`. -/
theorem swap_exp_direct_kernel {κ η φ g : ℝ → ℝ} {a b κ₀ Cg : ℝ} (p : ℤ) (left? : Bool)
    (hab : a ≤ b) (hκ₀ : 0 < κ₀) (hp : p = -1 ∨ p = 1)
    (hκ_lb : ∀ y ∈ Set.Icc a b, κ₀ ≤ κ y) (hκ_int : IntervalIntegrable κ volume a b)
    (hη_cont : Continuous η) (hη_mem : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, η μ ∈ Set.Icc (0 : ℝ) 1)
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Set.Ioc 0 1)))
    (hφ_bdd : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |φ μ| ≤ 1)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioc a b)))
    (hg_bdd : ∀ z' ∈ Set.Ioc a b, |g z'| ≤ Cg) (hCg : 0 ≤ Cg) :
    let K : ℝ → ℝ := fun z' ↦ if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y
    let F : ℝ → ℝ → ℝ := fun μ z' ↦
      φ μ * (if 0 < η μ then Real.exp (-K z' / η μ) * η μ ^ p else 0) * g z'
    IntervalIntegrable (fun μ ↦ ∫ z' in a..b, F μ z') volume 0 1 ∧
      IntervalIntegrable (fun z' ↦ (∫ μ in (0 : ℝ)..1,
        φ μ * (if 0 < η μ then Real.exp (-K z' / η μ) * η μ ^ p else 0)) * g z') volume a b ∧
      ∫ μ in (0 : ℝ)..1, ∫ z' in a..b, F μ z' = ∫ z' in a..b, (∫ μ in (0 : ℝ)..1,
        φ μ * (if 0 < η μ then Real.exp (-K z' / η μ) * η μ ^ p else 0)) * g z' := by
  intro K F
  set μ₁ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  set μ₂ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hK_cont := continuousOn_kappa_seg left? hab hκ_int
  have hκ_nn : ∀ y ∈ Set.Icc a b, 0 ≤ κ y := fun y hy ↦ hκ₀.le.trans (hκ_lb y hy)
  have hK_meas : AEStronglyMeasurable K μ₂ :=
    (hK_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_prod_meas : AEStronglyMeasurable F.uncurry (μ₁.prod μ₂) := by
    have hc : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Ioi 0) := fun x hx ↦
      (continuousAt_zpow₀ x p (Or.inl (Set.mem_Ioi.mp hx).ne')).continuousWithinAt
    have hpow := (((hc.measurable_piecewise (continuousOn_const (c := (0 : ℝ)))
      measurableSet_Ioi).comp hη_cont.measurable).aestronglyMeasurable (μ := μ₁)).comp_fst
      (ν := μ₂)
    have hexp := Real.continuous_exp.comp_aestronglyMeasurable
      (hK_meas.comp_snd.aemeasurable.neg.div
        (hη_cont.aestronglyMeasurable (μ := μ₁) |>.comp_fst).aemeasurable).aestronglyMeasurable
    refine ((hφ_meas.comp_fst.mul (hpow.mul hexp)).mul hg_meas.comp_snd).congr
      (ae_of_all _ fun q ↦ ?_)
    dsimp [F, Function.uncurry]; by_cases h : 0 < η q.1
    · simp only [h, ↓reduceIte, Set.piecewise, Set.mem_Ioi]; ring
    · simp [h, Set.piecewise, Set.mem_Ioi]
  have hprod_int : Integrable F.uncurry (μ₁.prod μ₂) := by
    rw [integrable_prod_iff h_prod_meas]; refine ⟨?_, ?_⟩
    · filter_upwards [h_prod_meas.prodMk_left] with μ hslice
      refine integrableOn_univ.mp (Measure.integrableOn_of_bounded (s := Set.univ)
        (by simp [μ₂, Real.volume_Ioc]) hslice
        (M := |φ μ| * (if 0 < η μ then η μ ^ p else 0) * Cg) ?_)
      rw [Measure.restrict_univ]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with z' hz'
      by_cases hη0 : 0 < η μ
      · have h1 : Real.exp (-K z' / η μ) ≤ 1 := Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
            (nonneg_kappa_seg left? hκ_nn (Set.Ioc_subset_Icc_self hz'))) hη0.le)
        simp only [Function.uncurry, F, Real.norm_eq_abs, hη0, ↓reduceIte, abs_mul,
          abs_of_pos (Real.exp_pos _), abs_of_pos (zpow_pos hη0 p)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1
          (zpow_nonneg hη0.le p)) (abs_nonneg _)) (hg_bdd z' hz') (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
      · simp [Function.uncurry, F, hη0]
    · refine integrableOn_univ.mp (Measure.integrableOn_of_bounded (s := Set.univ)
        (by simp [μ₁, Real.volume_Ioc]) h_prod_meas.norm.integral_prod_right'
        (M := Cg * (κ₀⁻¹ + (b - a))) ?_)
      rw [Measure.restrict_univ]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with μ hμ
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      by_cases hη0 : 0 < η μ
      · have hp_le : η μ ^ p ≤ (η μ)⁻¹ := by
          rcases hp with rfl | rfl
          · simp
          · simpa only [zpow_one] using
              (hη_mem μ hμ).2.trans ((one_le_inv₀ hη0).mpr (hη_mem μ hμ).2)
        have hint_exp : Integrable (fun z' ↦ Cg * (Real.exp (-K z' / η μ) * (η μ)⁻¹)) μ₂ :=
          ((continuousOn_const.mul ((Real.continuous_exp.comp_continuousOn
            (hK_cont.neg.div_const (η μ))).mul_const _)).intervalIntegrable_of_Icc (μ := volume)
              hab).1.mono_set Set.Subset.rfl
        have hmono := integral_mono_of_nonneg (f := fun z' ↦ ‖F μ z'‖)
          (ae_of_all _ fun _ ↦ norm_nonneg _) hint_exp (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with z' hz'
            simp only [F, Real.norm_eq_abs, hη0, ↓reduceIte, abs_mul,
              abs_of_pos (Real.exp_pos _), abs_of_pos (zpow_pos hη0 p)]
            calc |φ μ| * (Real.exp (-K z' / η μ) * η μ ^ p) * |g z'|
                ≤ 1 * (Real.exp (-K z' / η μ) * (η μ)⁻¹) * Cg := by
                  gcongr; exacts [hφ_bdd μ hμ, hg_bdd z' hz']
              _ = Cg * (Real.exp (-K z' / η μ) * (η μ)⁻¹) := by ring)
        dsimp only [μ₂] at hmono ⊢
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hab,
          ← intervalIntegral.integral_of_le hab] at hmono
        have hcongr : ∫ z' in a..b, Real.exp (-K z' / η μ) * (η μ)⁻¹ = ∫ z' in a..b, Real.exp
            (-(if left? then ∫ y in a..z', κ y / η μ else ∫ y in z'..b, κ y / η μ)) * (η μ)⁻¹ :=
          intervalIntegral.integral_congr fun z' _ ↦ by
            cases left? <;> simp [K, intervalIntegral.integral_div, neg_div]
        rw [← intervalIntegral.integral_of_le hab]
        refine hmono.trans (le_trans (mul_le_mul_of_nonneg_left (hcongr ▸
          integral_exp_neg_div_le left? hab hη0 hκ₀ hκ_lb hκ_int) hCg) ?_)
        gcongr; linarith [sub_nonneg.mpr hab]
      · simp only [Function.uncurry, F, hη0, ↓reduceIte, mul_zero, zero_mul, norm_zero,
          integral_zero]
        exact mul_nonneg hCg (add_nonneg (inv_nonneg.mpr hκ₀.le) (sub_nonneg.mpr hab))
  have hprod : IntegrableOn F.uncurry (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc a b) := by
    rwa [Set.uIoc_of_le zero_le_one, Set.uIoc_of_le hab, IntegrableOn, Measure.volume_eq_prod,
      ← Measure.prod_restrict]
  refine ⟨?_, ?_, ?_⟩
  · have hi := hprod_int.integral_prod_left; dsimp only [μ₁, μ₂] at hi
    simp_rw [← intervalIntegral.integral_of_le hab] at hi
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi
  · have hi := hprod_int.integral_prod_right; dsimp only [μ₁, μ₂] at hi
    simp_rw [← intervalIntegral.integral_of_le zero_le_one] at hi
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hi.congr (ae_of_all _
      fun z' ↦ by dsimp [F]; rw [← intervalIntegral.integral_mul_const]))
  · rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hprod]
    exact intervalIntegral.integral_congr fun z' _ ↦ by
      dsimp [F]; rw [← intervalIntegral.integral_mul_const]

/-- Interval integrability of the attenuated quadratic source term on `[a, b]`. -/
theorem intervalIntegrable_pcBranch_src {κ : ℝ → ℝ} {S : ℝ → ℝ → Fin 2 → ℝ}
    {S0 S2 : ℝ → Fin 2 → ℝ} {a b c CS : ℝ} (left? : Bool) (hab : a ≤ b)
    (hκ_nn : ∀ y ∈ Set.Icc a b, 0 ≤ κ y) (hκ_int : IntervalIntegrable κ volume a b)
    (hS : ∀ z' ∈ Set.Icc a b, ∀ μ', S z' μ' = S0 z' + (μ' ^ 2) • S2 z')
    (hS0_meas : ∀ j, AEStronglyMeasurable (fun z' ↦ S0 z' j) (volume.restrict (Set.Ioc a b)))
    (hS2_meas : ∀ j, AEStronglyMeasurable (fun z' ↦ S2 z' j) (volume.restrict (Set.Ioc a b)))
    (hS_bdd : ∀ z' ∈ Set.Ioc a b, ∀ j, |S0 z' j| ≤ CS ∧ |S2 z' j| ≤ CS) :
    IntervalIntegrable (fun z' ↦ Real.exp
      (-(if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y) / c) •
        (if 0 < c then c⁻¹ • S z' c else 0)) volume a b := by
  have hK_cont := continuousOn_kappa_seg left? hab hκ_int
  have hK_nn : ∀ z' ∈ Set.Icc a b,
      0 ≤ (if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y) := fun z' hz' ↦
    nonneg_kappa_seg left? hκ_nn hz'
  by_cases hc : 0 < c
  · refine intervalIntegrable_fin2_of_bounded hab (C := c⁻¹ * (CS + c ^ 2 * CS))
      (fun j ↦ ?_) (fun z' hz' j ↦ ?_)
    · have hexp_m : AEStronglyMeasurable (fun z' ↦ Real.exp
          (-(if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y) / c))
          (volume.restrict (Set.Ioc a b)) :=
        ((Real.continuous_exp.comp_continuousOn (hK_cont.neg.div_const c)).mono
          Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      refine (hexp_m.mul ((((hS0_meas j).const_mul c⁻¹).add
        (((hS2_meas j).const_mul (c ^ 2)).const_mul c⁻¹)))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z' hz'
      simp [hc, hS z' (Set.Ioc_subset_Icc_self hz') c, mul_add]
    · have hexp1 : Real.exp
          (-(if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y) / c) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (hK_nn z' (Set.Ioc_subset_Icc_self hz'))) hc.le)
      simp only [hc, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
        hS z' (Set.Ioc_subset_Icc_self hz'), Pi.add_apply, abs_mul,
        abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.mpr hc)]
      have habs : |S0 z' j + c ^ 2 * S2 z' j| ≤ CS + c ^ 2 * CS := (abs_add_le _ _).trans
        (by rw [abs_mul, abs_of_nonneg (sq_nonneg c)]
            exact add_le_add (hS_bdd z' hz' j).1
              (mul_le_mul_of_nonneg_left (hS_bdd z' hz' j).2 (sq_nonneg _)))
      exact (mul_le_mul hexp1 (mul_le_mul_of_nonneg_left habs (inv_pos.mpr hc).le)
        (by positivity) zero_le_one).trans_eq (one_mul _)
  · simp [hc]

/-- Fubini interchange for a single directional branch over `[0, 1] × [a, b]`. -/
theorem directBranch_fubini {κ η φ : ℝ → ℝ} {S : ℝ → ℝ → Fin 2 → ℝ}
    {S0 S2 : ℝ → Fin 2 → ℝ} {a b κ₀ CS : ℝ} (left? : Bool) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ_lb : ∀ y ∈ Set.Icc a b, κ₀ ≤ κ y) (hκ_int : IntervalIntegrable κ volume a b)
    (hη_cont : Continuous η) (hη_mem : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, η μ ∈ Set.Icc (0 : ℝ) 1)
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Set.Ioc 0 1)))
    (hφ_bdd : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |φ μ| ≤ 1)
    (hS : ∀ z' ∈ Set.Icc a b, ∀ μ', S z' μ' = S0 z' + (μ' ^ 2) • S2 z')
    (hS0_meas : ∀ j, AEStronglyMeasurable (fun z' ↦ S0 z' j) (volume.restrict (Set.Ioc a b)))
    (hS2_meas : ∀ j, AEStronglyMeasurable (fun z' ↦ S2 z' j) (volume.restrict (Set.Ioc a b)))
    (hS_bdd : ∀ z' ∈ Set.Ioc a b, ∀ j, |S0 z' j| ≤ CS ∧ |S2 z' j| ≤ CS) (hCS : 0 ≤ CS) :
    let K : ℝ → ℝ := fun z' ↦ if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y
    let src : ℝ → ℝ → Fin 2 → ℝ := fun μ z' ↦
      Real.exp (-K z' / η μ) • (if 0 < η μ then (η μ)⁻¹ • S z' (η μ) else 0)
    let km : ℤ → ℝ → ℝ := fun p z' ↦ ∫ μ in (0 : ℝ)..1,
      φ μ * (if 0 < η μ then Real.exp (-K z' / η μ) * η μ ^ p else 0)
    IntervalIntegrable (fun μ ↦ φ μ • ∫ z' in a..b, src μ z') volume 0 1 ∧
      IntervalIntegrable (fun z' ↦ km (-1) z' • S0 z' + km 1 z' • S2 z') volume a b ∧
      ∫ μ in (0 : ℝ)..1, φ μ • ∫ z' in a..b, src μ z' =
        ∫ z' in a..b, (km (-1) z' • S0 z' + km 1 z' • S2 z') := by
  intro K src km
  have hK_cont := continuousOn_kappa_seg left? hab hκ_int
  have hκ_nn : ∀ y ∈ Set.Icc a b, 0 ≤ κ y := fun y hy ↦ hκ₀.le.trans (hκ_lb y hy)
  have hK_nn : ∀ z' ∈ Set.Icc a b, 0 ≤ K z' := fun z' hz' ↦ nonneg_kappa_seg left? hκ_nn hz'
  have ht0 (i : Fin 2) := swap_exp_direct_kernel (p := -1) left? hab hκ₀ (Or.inl rfl) hκ_lb
    hκ_int hη_cont hη_mem hφ_meas hφ_bdd (hS0_meas i) (fun z' hz' ↦ (hS_bdd z' hz' i).1) hCS
  have ht1 (i : Fin 2) := swap_exp_direct_kernel (p := 1) left? hab hκ₀ (Or.inr rfl) hκ_lb
    hκ_int hη_cont hη_mem hφ_meas hφ_bdd (hS2_meas i) (fun z' hz' ↦ (hS_bdd z' hz' i).2) hCS
  have hsrc_int (μ : ℝ) : IntervalIntegrable (src μ) volume a b :=
    intervalIntegrable_pcBranch_src left? hab hκ_nn hκ_int hS hS0_meas hS2_meas hS_bdd
  have hcomp_term (μ : ℝ) (p : ℤ) (g : ℝ → ℝ)
      (hm : AEStronglyMeasurable g (volume.restrict (Set.Ioc a b)))
      (hb : ∀ z' ∈ Set.Ioc a b, |g z'| ≤ CS) :
      IntervalIntegrable (fun z' ↦ φ μ *
        (if 0 < η μ then Real.exp (-K z' / η μ) * η μ ^ p else 0) * g z') volume a b := by
    by_cases hη0 : 0 < η μ
    · have hexp : AEStronglyMeasurable (fun z' ↦ φ μ * (Real.exp (-K z' / η μ) * η μ ^ p) * g z')
          (volume.restrict (Set.Ioc a b)) :=
        (((Real.continuous_exp.comp_continuousOn (hK_cont.neg.div_const (η μ))).mono
          Set.Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc |>.const_mul
            (φ μ * η μ ^ p)).mul hm).congr (ae_of_all _ fun _ ↦ by
          simp only [Pi.mul_apply, Pi.neg_apply, Function.comp_apply, K]; ring)
      refine (aesm_intervalIntegrable_of_bdd hab hexp
        (C := |φ μ| * η μ ^ p * CS) fun z' hz' ↦ ?_).congr_uIoo fun _ _ ↦ by simp [hη0]
      have hexp1 : Real.exp (-K z' / η μ) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
          (hK_nn z' (Set.Ioc_subset_Icc_self hz'))) hη0.le)
      simp only [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (zpow_nonneg hη0.le p)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp1
        (zpow_nonneg hη0.le p)) (abs_nonneg _)) (hb z' hz') (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    · simp [hη0]
  have hdecomp (μ : ℝ) (i : Fin 2) : (φ μ • ∫ z' in a..b, src μ z') i =
      (∫ z' in a..b, φ μ * (if 0 < η μ then Real.exp (-K z' / η μ) * η μ ^ (-1 : ℤ) else 0) *
        S0 z' i) +
      (∫ z' in a..b, φ μ * (if 0 < η μ then Real.exp (-K z' / η μ) * η μ ^ (1 : ℤ) else 0) *
        S2 z' i) := by
    rw [Pi.smul_apply, smul_eq_mul, eval_intervalIntegral_fin2 (hsrc_int μ) i,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add
        (hcomp_term μ (-1) (fun z' ↦ S0 z' i) (hS0_meas i) fun z' hz' ↦ (hS_bdd z' hz' i).1)
        (hcomp_term μ 1 (fun z' ↦ S2 z' i) (hS2_meas i) fun z' hz' ↦ (hS_bdd z' hz' i).2)]
    refine intervalIntegral.integral_congr fun z' hz' ↦ ?_
    rw [Set.uIcc_of_le hab] at hz'
    by_cases hη0 : 0 < η μ
    · simp only [src, hη0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, hS z' hz' (η μ), Pi.add_apply,
        _root_.zpow_neg_one, zpow_one]
      field_simp [hη0.ne']
    · simp [src, hη0]
  have hl_int : IntervalIntegrable (fun μ ↦ φ μ • ∫ z' in a..b, src μ z') volume 0 1 :=
    intervalIntegrable_fin2_iff.mpr fun i ↦
      (intervalIntegrable_congr fun μ _ ↦ hdecomp μ i).mpr ((ht0 i).1.add (ht1 i).1)
  have hr_int : IntervalIntegrable (fun z' ↦ km (-1) z' • S0 z' + km 1 z' • S2 z') volume a b :=
    intervalIntegrable_fin2_iff.mpr fun i ↦
      (intervalIntegrable_congr fun z' _ ↦ rfl).mpr ((ht0 i).2.1.add (ht1 i).2.1)
  refine ⟨hl_int, hr_int, ?_⟩
  ext i; rw [eval_intervalIntegral_fin2 hl_int i, eval_intervalIntegral_fin2 hr_int i]
  simp_rw [fun μ ↦ hdecomp μ i]
  rw [intervalIntegral.integral_add (ht0 i).1 (ht1 i).1, (ht0 i).2.2, (ht1 i).2.2,
    ← intervalIntegral.integral_add (ht0 i).2.1 (ht1 i).2.1]
  rfl

/-- Attenuation formula along a segment inside a constant-index region containing `z`. -/
theorem attenuation_pc_same {κ n : ℝ → ℝ} {z μ a b : ℝ} (hab : a ≤ b) (hμ : 0 < μ)
    (hnz : n z ≠ 0) (hn_eq : ∀ y ∈ Set.Ioo a b, n y = n z) :
    attenuation κ n z μ a b = Real.exp (-∫ y in a..b, κ y / μ) := by
  rw [attenuation_apply]; congr 2
  refine intervalIntegral.integral_congr_Ioo_of_le hab fun y hy ↦ ?_
  rw [charSnellCos_eq_abs_of_eq (hn_eq y hy) hnz, abs_of_pos hμ]

/-- Attenuation formula across an interface into a region of constant index `r`. -/
theorem attenuation_pc_cross {κ n : ℝ → ℝ} {z μ a b c r : ℝ} (hab : a ≤ b)
    (h1 : n z = c) (h2 : ∀ y ∈ Set.Ioo a b, n y = r) :
    attenuation κ n z μ a b = Real.exp (-∫ y in a..b, κ y / snellCos (c / r) μ) := by
  rw [attenuation_apply]; congr 2
  refine intervalIntegral.integral_congr_Ioo_of_le hab fun y hy ↦ ?_
  rw [charSnellCos_apply, h1, h2 y hy]

/-- Piecewise integrability of `κ / charSnellCos` across an interface at `Y`. -/
theorem intervalIntegrable_div_charSnellCos_pc {n κ : ℝ → ℝ} {Y Z z μ c1 c2 : ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hκ : IntervalIntegrable κ volume 0 Z)
    (h1 : ∀ y, y < Y → charSnellCos n z μ y = c1)
    (h2 : ∀ y, Y < y → charSnellCos n z μ y = c2) :
    IntervalIntegrable (fun y ↦ κ y / charSnellCos n z μ y) volume 0 Z := by
  have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le
  exact ((mono_Icc_kappa h0Z hκ ⟨le_rfl, h0Z⟩ ⟨hY.le, hYZ.le⟩).div_const c1 |>.congr_uIoo
      fun y hy ↦ by rw [Set.uIoo_of_le hY.le] at hy; rw [h1 y hy.2]).trans
    ((mono_Icc_kappa h0Z hκ ⟨hY.le, hYZ.le⟩ ⟨h0Z, le_rfl⟩).div_const c2 |>.congr_uIoo
      fun y hy ↦ by rw [Set.uIoo_of_le hYZ.le] at hy; rw [h2 y hy.1])

/-- Measurability of every entry of `fresnelX2 r`. -/
theorem measurable_fresnelX2 (r : ℝ) (i j : Fin 2) :
    Measurable (fun μ ↦ fresnelX2 r μ i j) := by
  have hs := (continuous_snellCos r).measurable
  have hheav : Measurable (fun μ ↦ heaviside (μ - criticalCos r)) := by
    rw [show (fun μ ↦ heaviside (μ - criticalCos r)) =
        fun μ ↦ if (0 : ℝ) ≤ μ - criticalCos r then 1 else 0 from
      funext fun μ ↦ heaviside_apply _]
    exact Measurable.ite (measurableSet_le measurable_const (measurable_id.sub_const _))
      measurable_const measurable_const
  have ha : Measurable (fresnelReflA r) := by
    rw [show fresnelReflA r = fun μ ↦
        (1 / 2 : ℝ) * ((μ - r * snellCos r μ) / (μ + r * snellCos r μ)) ^ 2 from
      funext (fresnelReflA_apply r)]
    exact measurable_const.mul (((measurable_id.sub (measurable_const.mul hs)).div
      (measurable_id.add (measurable_const.mul hs))).pow_const 2)
  have hb : Measurable (fresnelReflB r) := by
    rw [show fresnelReflB r = fun μ ↦
        (1 / 2 : ℝ) * ((r * μ - snellCos r μ) / (r * μ + snellCos r μ)) ^ 2 from
      funext (fresnelReflB_apply r)]
    exact measurable_const.mul ((((measurable_const.mul measurable_id).sub hs).div
      ((measurable_const.mul measurable_id).add hs)).pow_const 2)
  fin_cases i <;> fin_cases j <;>
    simp only [fresnelX2_apply, fresnelX_apply, fresnelG_apply, fresnelGamma_apply] <;>
    split_ifs <;> fun_prop

/-- Measurability of every entry of `fresnelY2 r`. -/
theorem measurable_fresnelY2 (r : ℝ) (i j : Fin 2) :
    Measurable (fun μ ↦ fresnelY2 r μ i j) := by
  have hs := (continuous_snellCos r).measurable
  have hheav : Measurable (fun μ ↦ heaviside (μ - criticalCos r)) := by
    rw [show (fun μ ↦ heaviside (μ - criticalCos r)) =
        fun μ ↦ if (0 : ℝ) ≤ μ - criticalCos r then 1 else 0 from
      funext fun μ ↦ heaviside_apply _]
    exact Measurable.ite (measurableSet_le measurable_const (measurable_id.sub_const _))
      measurable_const measurable_const
  have ha : Measurable (fresnelTransA r) := by
    rw [show fresnelTransA r = fun μ ↦
        2 * r * μ * snellCos r μ / (μ + r * snellCos r μ) ^ 2 from
      funext (fresnelTransA_apply r)]
    exact ((measurable_const.mul measurable_id).mul hs).div
      ((measurable_id.add (measurable_const.mul hs)).pow_const 2)
  have hb : Measurable (fresnelTransB r) := by
    rw [show fresnelTransB r = fun μ ↦
        2 * r * μ * snellCos r μ / (r * μ + snellCos r μ) ^ 2 from
      funext (fresnelTransB_apply r)]
    exact ((measurable_const.mul measurable_id).mul hs).div
      (((measurable_const.mul measurable_id).add hs).pow_const 2)
  fin_cases i <;> fin_cases j <;>
    simp only [fresnelY2_apply, fresnelY_apply, fresnelD_apply] <;>
    split_ifs <;> fun_prop

/-- Measurability of every entry of `fresnelXDiag r`. -/
theorem measurable_fresnelXDiag (r : ℝ) (i j : Fin 2) :
    Measurable (fun μ ↦ fresnelXDiag r μ i j) := by
  fin_cases i <;> fin_cases j
  · change Measurable fun μ ↦ fresnelXDiag r μ 0 0
    rw [show (fun μ ↦ fresnelXDiag r μ 0 0) = fun μ ↦ fresnelX2 r μ 0 0 + fresnelX2 r μ 0 1 from
      funext fun μ ↦ by simp]
    exact (measurable_fresnelX2 r 0 0).add (measurable_fresnelX2 r 0 1)
  · simp [fresnelXDiag_apply]
  · simp [fresnelXDiag_apply]
  · change Measurable fun μ ↦ fresnelXDiag r μ 1 1
    rw [show (fun μ ↦ fresnelXDiag r μ 1 1) = fun μ ↦ fresnelX2 r μ 0 0 - fresnelX2 r μ 0 1 from
      funext fun μ ↦ by simp]
    exact (measurable_fresnelX2 r 0 0).sub (measurable_fresnelX2 r 0 1)

/-- Measurability of every entry of `fresnelYDiag r`. -/
theorem measurable_fresnelYDiag (r : ℝ) (i j : Fin 2) :
    Measurable (fun μ ↦ fresnelYDiag r μ i j) := by
  fin_cases i <;> fin_cases j
  · change Measurable fun μ ↦ fresnelYDiag r μ 0 0
    rw [show (fun μ ↦ fresnelYDiag r μ 0 0) = fun μ ↦ fresnelY2 r μ 0 0 + fresnelY2 r μ 0 1 from
      funext fun μ ↦ by simp]
    exact (measurable_fresnelY2 r 0 0).add (measurable_fresnelY2 r 0 1)
  · simp [fresnelYDiag_apply]
  · simp [fresnelYDiag_apply]
  · change Measurable fun μ ↦ fresnelYDiag r μ 1 1
    rw [show (fun μ ↦ fresnelYDiag r μ 1 1) = fun μ ↦ fresnelY2 r μ 0 0 - fresnelY2 r μ 0 1 from
      funext fun μ ↦ by simp]
    exact (measurable_fresnelY2 r 0 0).sub (measurable_fresnelY2 r 0 1)

/-- Entrywise bound `|fresnelXDiag r μ i j| ≤ 1` for `0 < r` and `μ ∈ (0, 1]`. -/
theorem fresnelXDiag_abs_le_one {r μ : ℝ} (hr : 0 < r) (hμ : μ ∈ Set.Ioc (0 : ℝ) 1)
    (i j : Fin 2) : |fresnelXDiag r μ i j| ≤ 1 :=
  abs_le.mpr ⟨by linarith [fresnelXDiag_entry_nonneg hr hμ.1 hμ.2 i j],
    fresnelXDiag_entry_le_one hr hμ.1 hμ.2 i j⟩

/-- Entrywise bound `|fresnelYDiag r μ i j| ≤ 1` for `0 < r` and `μ ∈ (0, 1]`. -/
theorem fresnelYDiag_abs_le_one {r μ : ℝ} (hr : 0 < r) (hμ : μ ∈ Set.Ioc (0 : ℝ) 1)
    (i j : Fin 2) : |fresnelYDiag r μ i j| ≤ 1 :=
  abs_le.mpr ⟨by linarith [fresnelYDiag_entry_nonneg hr hμ.1 hμ.2 i j],
    fresnelYDiag_entry_le_one hr hμ.1 hμ.2 i j⟩

/-- Entrywise bound `|fresnelX2 r μ i j| ≤ 1` for `0 < r` and `μ ∈ (0, 1]`. -/
theorem fresnelX2_abs_le_one {r μ : ℝ} (hr : 0 < r) (hμ : μ ∈ Set.Ioc (0 : ℝ) 1)
    (i j : Fin 2) : |fresnelX2 r μ i j| ≤ 1 := by
  have h0 := fresnelXDiag_entry_nonneg hr hμ.1 hμ.2 0 0
  have h0' := fresnelXDiag_entry_le_one hr hμ.1 hμ.2 0 0
  have h1 := fresnelXDiag_entry_nonneg hr hμ.1 hμ.2 1 1
  have h1' := fresnelXDiag_entry_le_one hr hμ.1 hμ.2 1 1
  simp only [fresnelXDiag_apply, Fin.isValue, and_self, ↓reduceIte, Fin.reduceEq] at h0 h0' h1 h1'
  have hs10 : fresnelX2 r μ 1 0 = fresnelX2 r μ 0 1 := by simp
  have hs11 : fresnelX2 r μ 1 1 = fresnelX2 r μ 0 0 := by simp
  fin_cases i <;> fin_cases j <;> dsimp
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [hs10]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [hs11]; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Entrywise bound `|fresnelY2 r μ i j| ≤ 1` for `0 < r` and `μ ∈ (0, 1]`. -/
theorem fresnelY2_abs_le_one {r μ : ℝ} (hr : 0 < r) (hμ : μ ∈ Set.Ioc (0 : ℝ) 1)
    (i j : Fin 2) : |fresnelY2 r μ i j| ≤ 1 := by
  have h0 := fresnelYDiag_entry_nonneg hr hμ.1 hμ.2 0 0
  have h0' := fresnelYDiag_entry_le_one hr hμ.1 hμ.2 0 0
  have h1 := fresnelYDiag_entry_nonneg hr hμ.1 hμ.2 1 1
  have h1' := fresnelYDiag_entry_le_one hr hμ.1 hμ.2 1 1
  simp only [fresnelYDiag_apply, Fin.isValue, and_self, ↓reduceIte, Fin.reduceEq] at h0 h0' h1 h1'
  have hs10 : fresnelY2 r μ 1 0 = fresnelY2 r μ 0 1 := by simp
  have hs11 : fresnelY2 r μ 1 1 = fresnelY2 r μ 0 0 := by simp
  fin_cases i <;> fin_cases j <;> dsimp
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [hs10]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [hs11]; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Linearity of `pcBranchForward` and `pcBranchBackward` under matrix multiplication `M *ᵥ ·`. -/
theorem pcBranch_mulVec_comm {κ : ℝ → ℝ} {v : ℝ → Fin 2 → ℝ} {S : ℝ → ℝ → Fin 2 → ℝ}
    {S0 S2 : ℝ → Fin 2 → ℝ} {a b CS : ℝ} (M : Matrix (Fin 2) (Fin 2) ℝ) (left? : Bool)
    (hab : a ≤ b) (hκ_nn : ∀ y ∈ Set.Icc a b, 0 ≤ κ y)
    (hκ_int : IntervalIntegrable κ volume a b)
    (hS : ∀ z' ∈ Set.Icc a b, ∀ μ', S z' μ' = S0 z' + (μ' ^ 2) • S2 z')
    (hS0_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S0 z' j) (volume.restrict (Set.Ioc a b)))
    (hS2_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S2 z' j) (volume.restrict (Set.Ioc a b)))
    (hS_b : ∀ z' ∈ Set.Ioc a b, ∀ j, |S0 z' j| ≤ CS ∧ |S2 z' j| ≤ CS) (ν : ℝ) :
    M *ᵥ (if left? then pcBranchBackward κ v S a b ν else pcBranchForward κ v S a b ν) =
      if left? then pcBranchBackward κ (fun x ↦ M *ᵥ v x) (fun z' μ' ↦ M *ᵥ S z' μ') a b ν
      else pcBranchForward κ (fun x ↦ M *ᵥ v x) (fun z' μ' ↦ M *ᵥ S z' μ') a b ν := by
  let L := (Matrix.mulVecLin M).toContinuousLinearMap
  have hi := intervalIntegrable_pcBranch_src (c := ν) left? hab hκ_nn hκ_int hS hS0_m hS2_m hS_b
  cases left? <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi
  · have hi' : IntervalIntegrable (fun z' ↦ Real.exp (-∫ y in z'..b, κ y / ν) •
        (if 0 < ν then ν⁻¹ • S z' ν else 0)) volume a b :=
      hi.congr_ae (ae_of_all _ fun z' ↦ by simp [intervalIntegral.integral_div, neg_div])
    simp only [Bool.false_eq_true, ↓reduceIte, pcBranchForward_apply]
    change L (_ + _) = _
    rw [map_add, map_smul, ← L.intervalIntegral_comp_comm hi']
    congr 2; ext z'
    simp only [L, map_smul]
    split_ifs <;> simp
  · have hi' : IntervalIntegrable (fun z' ↦ Real.exp (-∫ y in a..z', κ y / ν) •
        (if 0 < ν then ν⁻¹ • S z' ν else 0)) volume a b :=
      hi.congr_ae (ae_of_all _ fun z' ↦ by simp [intervalIntegral.integral_div, neg_div])
    simp only [↓reduceIte, pcBranchBackward_apply]
    change L (_ + _) = _
    rw [map_add, map_smul, ← L.intervalIntegral_comp_comm hi']
    congr 2; ext z'
    simp only [L, map_smul]
    split_ifs <;> simp

/-- Integrability over `(0, 1)` of a matrix-weighted piecewise-constant characteristic branch. -/
theorem pcBranch_mulVec_intervalIntegrable {κ η e_z : ℝ → ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {v : ℝ → Fin 2 → ℝ} {S : ℝ → ℝ → Fin 2 → ℝ} {S0 S2 : ℝ → Fin 2 → ℝ} {a b κ₀ CM CB CS : ℝ}
    (left? : Bool) (hab : a ≤ b) (hκ₀ : 0 < κ₀) (hκ_lb : ∀ y ∈ Set.Icc a b, κ₀ ≤ κ y)
    (hκ_int : IntervalIntegrable κ volume a b) (hη_cont : Continuous η)
    (hη_mem : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, η μ ∈ Set.Icc (0 : ℝ) 1)
    (he_m : AEStronglyMeasurable e_z (volume.restrict (Set.Ioc 0 1)))
    (he_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |e_z μ| ≤ 1)
    (hM_m : ∀ i j, AEStronglyMeasurable (fun μ ↦ M μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hM_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |M μ i j| ≤ CM)
    (hv_m : ∀ i, Measurable (fun x ↦ v x i))
    (hv_b : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, |v ((if left? then (-1 : ℝ) else 1) * μ) i| ≤ CB)
    (hS : ∀ z' ∈ Set.Icc a b, ∀ μ', S z' μ' = S0 z' + (μ' ^ 2) • S2 z')
    (hS0_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S0 z' j) (volume.restrict (Set.Ioc a b)))
    (hS2_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S2 z' j) (volume.restrict (Set.Ioc a b)))
    (hS_b : ∀ z' ∈ Set.Ioc a b, ∀ j, |S0 z' j| ≤ CS ∧ |S2 z' j| ≤ CS) (hCS : 0 ≤ CS) :
    IntervalIntegrable (fun μ ↦ e_z μ • (M μ *ᵥ (if left? then
      pcBranchBackward κ v S a b (η μ) else pcBranchForward κ v S a b (η μ)))) volume 0 1 := by
  let C : ℝ := |CM| + 1
  have hC : 0 < C := by positivity
  let sgn : ℝ := if left? then -1 else 1
  have hκ_nn : ∀ y ∈ Set.Icc a b, 0 ≤ κ y := fun y hy ↦ hκ₀.le.trans (hκ_lb y hy)
  have hbd : IntervalIntegrable (fun μ ↦ e_z μ • (M μ *ᵥ
      (Real.exp (-∫ y in a..b, κ y / η μ) • v (sgn * η μ)))) volume 0 1 := by
    refine intervalIntegrable_fin2_of_bounded zero_le_one (C := 2 * C * (|CB| + 1)) (fun i ↦ ?_)
      fun μ hμ i ↦ ?_
    · have hexp := aesm_exp_div_fn κ η a b hη_cont.measurable
      have hvm : ∀ j, AEStronglyMeasurable (fun μ ↦ v (sgn * η μ) j)
          (volume.restrict (Set.Ioc 0 1)) :=
        fun j ↦ ((hv_m j).comp (continuous_const.mul hη_cont).measurable).aestronglyMeasurable
      exact ((he_m.mul hexp).mul (((hM_m i 0).mul (hvm 0)).add ((hM_m i 1).mul (hvm 1)))).congr
        (ae_of_all _ fun μ ↦ by
          simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
            dotProduct, Fin.sum_univ_two]; ring)
    · have hexp1 := abs_exp_div_fn_le_one hab hκ_nn (hη_mem μ hμ).1
      have hM0 : |M μ i 0| ≤ C :=
        (hM_b μ hμ i 0).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
      have hM1 : |M μ i 1| ≤ C :=
        (hM_b μ hμ i 1).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
      have hv0 : |v (sgn * η μ) 0| ≤ |CB| + 1 :=
        (hv_b _ (hη_mem μ hμ) 0).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
      have hv1 : |v (sgn * η μ) 1| ≤ |CB| + 1 :=
        (hv_b _ (hη_mem μ hμ) 1).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, abs_mul]
      calc |e_z μ| * |M μ i 0 * (Real.exp (-∫ y in a..b, κ y / η μ) * v (sgn * η μ) 0) +
            M μ i 1 * (Real.exp (-∫ y in a..b, κ y / η μ) * v (sgn * η μ) 1)|
          ≤ 1 * (|M μ i 0| * (1 * |v (sgn * η μ) 0|) + |M μ i 1| * (1 * |v (sgn * η μ) 1|)) := by
            refine mul_le_mul (he_b μ hμ) ((abs_add_le _ _).trans ?_) (abs_nonneg _) zero_le_one
            simp only [abs_mul]; gcongr
        _ ≤ 1 * (C * (1 * (|CB| + 1)) + C * (1 * (|CB| + 1))) := by gcongr
        _ = 2 * C * (|CB| + 1) := by ring
  have hterm (i j : Fin 2) : IntervalIntegrable (fun μ ↦ (e_z μ * M μ i j) * (∫ z' in a..b,
      Real.exp (-(if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y) / η μ) •
        (if 0 < η μ then (η μ)⁻¹ • S z' (η μ) else 0)) j) volume 0 1 := by
    let φ : ℝ → ℝ := fun μ ↦ (e_z μ * M μ i j) / C
    have hφ_m : AEStronglyMeasurable φ (volume.restrict (Set.Ioc 0 1)) :=
      ((he_m.mul (hM_m i j)).mul_const C⁻¹).congr (ae_of_all _ fun _ ↦ (div_eq_mul_inv _ _).symm)
    have hφ_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |φ μ| ≤ 1 := fun μ hμ ↦ by
      rw [abs_div, abs_of_pos hC, div_le_one hC, abs_mul]
      exact (mul_le_mul (he_b μ hμ) ((hM_b μ hμ i j).trans ((le_abs_self _).trans
        (le_add_of_nonneg_right zero_le_one))) (abs_nonneg _) zero_le_one).trans_eq (one_mul C)
    have hi := ((intervalIntegrable_fin2_iff.mp (directBranch_fubini (S := S) (S0 := S0)
      (S2 := S2) left? hab hκ₀ hκ_lb hκ_int hη_cont hη_mem hφ_m hφ_b hS hS0_m hS2_m hS_b
      hCS).1) j).const_mul C
    exact hi.congr_ae (ae_of_all _ fun μ ↦ by
      simp only [φ, Pi.smul_apply, smul_eq_mul]; field_simp [hC.ne'])
  have hsrc : IntervalIntegrable (fun μ ↦ e_z μ • (M μ *ᵥ ∫ z' in a..b,
      Real.exp (-(if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y) / η μ) •
        (if 0 < η μ then (η μ)⁻¹ • S z' (η μ) else 0))) volume 0 1 :=
    intervalIntegrable_fin2_iff.mpr fun i ↦ ((hterm i 0).add (hterm i 1)).congr_ae
      (ae_of_all _ fun μ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)
  refine (hbd.add hsrc).congr_ae (ae_of_all _ fun μ ↦ ?_)
  cases left? <;> simp only [Bool.false_eq_true, ↓reduceIte, pcBranchForward_apply,
    pcBranchBackward_apply, Matrix.mulVec_add, smul_add, sgn, one_mul, neg_one_mul] <;>
    congr 3 <;> ext z' <;> simp [intervalIntegral.integral_div, neg_div]

/-- Interval integrability on `[a, b]` of a matrix moment kernel multiplying a bounded source. -/
theorem snellExpKernel_mulVec_intervalIntegrable {κ η e_z : ℝ → ℝ}
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {g : ℝ → Fin 2 → ℝ} {a b κ₀ CM Cg : ℝ} (p : ℤ)
    (left? : Bool) (hab : a ≤ b) (hκ₀ : 0 < κ₀) (hp : p = -1 ∨ p = 1)
    (hκ_lb : ∀ y ∈ Set.Icc a b, κ₀ ≤ κ y) (hκ_int : IntervalIntegrable κ volume a b)
    (hη_cont : Continuous η) (hη_mem : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, η μ ∈ Set.Icc (0 : ℝ) 1)
    (he_m : AEStronglyMeasurable e_z (volume.restrict (Set.Ioc 0 1)))
    (he_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |e_z μ| ≤ 1)
    (hM_m : ∀ i j, AEStronglyMeasurable (fun μ ↦ M μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hM_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |M μ i j| ≤ CM)
    (hg_m : ∀ j, AEStronglyMeasurable (fun z' ↦ g z' j) (volume.restrict (Set.Ioc a b)))
    (hg_b : ∀ z' ∈ Set.Ioc a b, ∀ j, |g z' j| ≤ Cg) (hCg : 0 ≤ Cg) :
    let K : ℝ → ℝ := fun z' ↦ if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y
    IntervalIntegrable (fun z' ↦ (Matrix.of fun i j ↦ ∫ μ in (0 : ℝ)..1,
      e_z μ * (if 0 < η μ then Real.exp (-K z' / η μ) * η μ ^ p else 0) * M μ i j) *ᵥ g z')
      volume a b := by
  intro K
  let C : ℝ := |CM| + 1
  have hC : 0 < C := by positivity
  have hterm (i j : Fin 2) : IntervalIntegrable (fun z' ↦ (∫ μ in (0 : ℝ)..1,
      e_z μ * (if 0 < η μ then Real.exp (-K z' / η μ) * η μ ^ p else 0) * M μ i j) *
      g z' j) volume a b := by
    let φ : ℝ → ℝ := fun μ ↦ (e_z μ * M μ i j) / C
    have hφ_m : AEStronglyMeasurable φ (volume.restrict (Set.Ioc 0 1)) :=
      ((he_m.mul (hM_m i j)).mul_const C⁻¹).congr (ae_of_all _ fun _ ↦ (div_eq_mul_inv _ _).symm)
    have hφ_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |φ μ| ≤ 1 := fun μ hμ ↦ by
      rw [abs_div, abs_of_pos hC, div_le_one hC, abs_mul]
      exact (mul_le_mul (he_b μ hμ) ((hM_b μ hμ i j).trans ((le_abs_self _).trans
        (le_add_of_nonneg_right zero_le_one))) (abs_nonneg _) zero_le_one).trans_eq (one_mul C)
    have hi := ((swap_exp_direct_kernel p left? hab hκ₀ hp hκ_lb hκ_int hη_cont hη_mem hφ_m
      hφ_b (hg_m j) (fun z' hz' ↦ hg_b z' hz' j) hCg).2.1).const_mul C
    exact hi.congr_ae (ae_of_all _ fun z' ↦ by
      dsimp only
      rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
      congr 1; refine intervalIntegral.integral_congr fun μ _ ↦ ?_
      dsimp [φ, K]; by_cases hη : 0 < η μ
      · simp only [hη, ↓reduceIte]; field_simp [hC.ne']
      · simp [hη])
  exact intervalIntegrable_fin2_iff.mpr fun i ↦ ((hterm i 0).add (hterm i 1)).congr_ae
    (ae_of_all _ fun z' ↦ by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply])

end
end Papers.arxiv_2407_02108
