module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Shivam Nadimpalli,
   Rocco A. Servedio, Erik Waingarten, "Lower Bounds for Convexity Testing", arXiv:2410.17958,
   https://arxiv.org/abs/2410.17958. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17958.PrelimsHaar

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# Section 6 (Part 1c): Johnstone's Two-Sided $\chi^2(n)$ Tail Bound (`lem:johnstone`)

This module formalizes **Lemma 34 (`lem:johnstone`, `sections/two-sided-nonadaptive.tex:97-101`)**
of `arXiv:2410.17958`:

For every $n \ge 1$ and every $0 \le t < 1/2$, a chi-squared random variable
$\boldsymbol{x} \sim \chi^2(n)$ (equivalently $\|\boldsymbol{g}\|^2$ for
$\boldsymbol{g} \sim N(0, I_n)$) satisfies
$$\Pr_{\boldsymbol{x} \sim \chi^2(n)}\bigl[|\boldsymbol{x} - n| \ge t n\bigr]
  \le e^{-(3/16)\,n t^2}.$$
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2410_17958

/-! ### Integrability, continuity, and interval representation of `chiSquaredPDFReal` -/

private theorem three_lt_pi : (3 : ℝ) < π := by
  have h := Real.sin_lt (div_pos pi_pos (by norm_num : (0 : ℝ) < 6))
  rw [Real.sin_pi_div_six] at h
  linarith

private theorem integrable_chiSquaredPDFReal_nat {n : ℕ} (hn : 1 ≤ n) :
    Integrable (TauCeti.Probability.chiSquaredPDFReal n) volume := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure n) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hn_pos.le
  have hmeas := TauCeti.Probability.measurable_chiSquaredPDFReal (n : ℝ)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (ae_of_all _ (TauCeti.Probability.chiSquaredPDFReal_nonneg hn_pos.le))]
  have hlt : ∫⁻ x, TauCeti.Probability.chiSquaredPDF n x = 1 := by
    have hwd := TauCeti.Probability.chiSquaredMeasure_eq_withDensity hn_pos
    calc ∫⁻ x, TauCeti.Probability.chiSquaredPDF n x
        = (volume.withDensity (TauCeti.Probability.chiSquaredPDF n)) univ := by
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = TauCeti.Probability.chiSquaredMeasure n univ := by rw [← hwd]
      _ = 1 := measure_univ
  simpa [TauCeti.Probability.chiSquaredPDF_eq_ofReal] using hlt.trans_lt ENNReal.one_lt_top

private theorem integral_chiSquaredPDFReal_nat_eq_one {n : ℕ} (hn : 1 ≤ n) :
    ∫ x, TauCeti.Probability.chiSquaredPDFReal n x = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure n) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hn_pos.le
  have hint := integrable_chiSquaredPDFReal_nat hn
  have hnn : 0 ≤ᵐ[volume] TauCeti.Probability.chiSquaredPDFReal n :=
    ae_of_all _ (TauCeti.Probability.chiSquaredPDFReal_nonneg hn_pos.le)
  rw [integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable]
  simp_rw [← TauCeti.Probability.chiSquaredPDF_eq_ofReal]
  have hwd := TauCeti.Probability.chiSquaredMeasure_eq_withDensity hn_pos
  have hl : ∫⁻ x, TauCeti.Probability.chiSquaredPDF n x = 1 := by
    calc ∫⁻ x, TauCeti.Probability.chiSquaredPDF n x
        = (volume.withDensity (TauCeti.Probability.chiSquaredPDF n)) univ := by
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = TauCeti.Probability.chiSquaredMeasure n univ := by rw [← hwd]
      _ = 1 := measure_univ
  simp [hl]

private theorem continuousOn_chiSquaredPDFReal_Ioi (n : ℕ) :
    ContinuousOn (TauCeti.Probability.chiSquaredPDFReal n) (Ioi 0) := by
  refine ContinuousOn.congr (f := fun x : ℝ ↦
      x ^ ((n : ℝ) / 2 - 1) * Real.exp (-x / 2) /
        (2 ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2))) ?_ fun x hx ↦
    TauCeti.Probability.chiSquaredPDFReal_of_nonneg (le_of_lt hx)
  intro x hx
  exact (((continuousAt_id.rpow continuousAt_const (Or.inl hx.out.ne')).mul
    (Real.continuous_exp.continuousAt.comp
      (continuousAt_id.neg.div_const 2))).div_const _).continuousWithinAt

private noncomputable def tailChi (n : ℕ) (s : ℝ) : ℝ :=
  1 - ∫ x in ((1 - s) * (n : ℝ))..((1 + s) * (n : ℝ)),
    TauCeti.Probability.chiSquaredPDFReal n x

private theorem tailChi_zero (n : ℕ) : tailChi n 0 = 1 := by
  simp [tailChi]

private theorem chiSquared_tail_eq_tailChi {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs0 : 0 ≤ s) :
    (TauCeti.Probability.chiSquaredMeasure n).real
      {x : ℝ | s * (n : ℝ) ≤ |x - (n : ℝ)|} = tailChi n s := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let μ := TauCeti.Probability.chiSquaredMeasure n
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hn_pos.le
  have hcompl : {x : ℝ | s * (n : ℝ) ≤ |x - (n : ℝ)|} =
      (Ioo ((1 - s) * (n : ℝ)) ((1 + s) * (n : ℝ)))ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_Ioo, not_and_or, not_lt]
    constructor
    · intro h
      rcases le_or_gt x (n : ℝ) with hx | hx
      · rw [abs_of_nonpos (by linarith)] at h
        exact Or.inl (by linarith)
      · rw [abs_of_pos (by linarith)] at h
        exact Or.inr (by linarith)
    · rintro (h | h)
      · have : (n : ℝ) - x ≤ |x - (n : ℝ)| := by rw [abs_sub_comm]; exact le_abs_self _
        linarith
      · have : x - (n : ℝ) ≤ |x - (n : ℝ)| := le_abs_self _
        linarith
  rw [hcompl, probReal_compl_eq_one_sub measurableSet_Ioo]
  dsimp [tailChi]
  congr 1
  have hab : (1 - s) * (n : ℝ) ≤ (1 + s) * (n : ℝ) := by nlinarith
  have hwd := TauCeti.Probability.chiSquaredMeasure_eq_withDensity hn_pos
  have hint := (integrable_chiSquaredPDFReal_nat hn).integrableOn
    (s := Ioo ((1 - s) * (n : ℝ)) ((1 + s) * (n : ℝ)))
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo ((1 - s) * (n : ℝ)) ((1 + s) * (n : ℝ)))]
      TauCeti.Probability.chiSquaredPDFReal n :=
    ae_of_all _ (TauCeti.Probability.chiSquaredPDFReal_nonneg hn_pos.le)
  rw [measureReal_def, hwd, withDensity_apply _ measurableSet_Ioo]
  have hl := integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable
  simp_rw [← TauCeti.Probability.chiSquaredPDF_eq_ofReal] at hl
  rw [← hl, intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private theorem tailChi_eq_tails {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs0 : 0 ≤ s) :
    tailChi n s =
      (∫ x in Iic ((1 - s) * (n : ℝ)), TauCeti.Probability.chiSquaredPDFReal n x) +
        ∫ x in Ioi ((1 + s) * (n : ℝ)), TauCeti.Probability.chiSquaredPDFReal n x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hab : (1 - s) * (n : ℝ) ≤ (1 + s) * (n : ℝ) := by nlinarith
  have hint := integrable_chiSquaredPDFReal_nat hn
  have htot := integral_chiSquaredPDFReal_nat_eq_one hn
  have hsplit := integral_add_compl (s := Ioc ((1 - s) * (n : ℝ)) ((1 + s) * (n : ℝ)))
    measurableSet_Ioc hint
  have hcompl_eq : (Ioc ((1 - s) * (n : ℝ)) ((1 + s) * (n : ℝ)))ᶜ =
      Iic ((1 - s) * (n : ℝ)) ∪ Ioi ((1 + s) * (n : ℝ)) := by
    ext x
    simp only [mem_compl_iff, mem_Ioc, mem_union, mem_Iic, mem_Ioi]
    exact ⟨fun h ↦ if hx : x ≤ (1 - s) * n then Or.inl hx else Or.inr (by grind),
      fun h ⟨h1, h2⟩ ↦ h.elim (fun hx ↦ by linarith) (fun hx ↦ by linarith)⟩
  have hdisj : Disjoint (Iic ((1 - s) * (n : ℝ))) (Ioi ((1 + s) * (n : ℝ))) :=
    Set.disjoint_left.2 fun x hx1 hx2 ↦ by linarith [mem_Iic.1 hx1, mem_Ioi.1 hx2]
  rw [hcompl_eq, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn,
    htot] at hsplit
  dsimp [tailChi]
  rw [intervalIntegral.integral_of_le hab]
  linarith

private theorem hasDerivAt_tailChi {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs_lo : -1 / 2 < s) (hs_hi : s < 3 / 4) :
    HasDerivAt (tailChi n)
      (-((n : ℝ) * (TauCeti.Probability.chiSquaredPDFReal n ((1 + s) * (n : ℝ)) +
        TauCeti.Probability.chiSquaredPDFReal n ((1 - s) * (n : ℝ))))) s := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let f := TauCeti.Probability.chiSquaredPDFReal n
  let F : ℝ → ℝ := fun y ↦ ∫ x in (n : ℝ)..y, f x
  have hF_deriv : ∀ y > (0 : ℝ), HasDerivAt F (f y) y := fun y hy ↦ by
    have hint : IntervalIntegrable f volume (n : ℝ) y := by
      have hsub : uIcc (n : ℝ) y ⊆ Ioi 0 := by
        intro z hz
        rw [mem_uIcc] at hz
        rcases hz with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact mem_Ioi.2 (by linarith)
      exact ((continuousOn_chiSquaredPDFReal_Ioi n).mono hsub).intervalIntegrable
    have hcont : ContinuousAt f y :=
      (continuousOn_chiSquaredPDFReal_Ioi n).continuousAt (Ioi_mem_nhds hy)
    exact intervalIntegral.integral_hasDerivAt_right hint
      ⟨Ioi 0, Ioi_mem_nhds hy, (continuousOn_chiSquaredPDFReal_Ioi n).aestronglyMeasurable
        measurableSet_Ioi⟩ hcont
  have heq : tailChi n =ᶠ[𝓝 s]
      ((fun _ : ℝ ↦ (1 : ℝ)) -
        ((fun u : ℝ ↦ F ((1 + u) * (n : ℝ))) - fun u : ℝ ↦ F ((1 - u) * (n : ℝ)))) := by
    have hmem : Ioo (-1 / 2 : ℝ) (3 / 4) ∈ 𝓝 s := Ioo_mem_nhds hs_lo hs_hi
    filter_upwards [hmem] with u hu
    have h1 : 0 < (1 - u) * (n : ℝ) := mul_pos (by linarith [hu.2]) hn_pos
    have h2 : 0 < (1 + u) * (n : ℝ) := mul_pos (by linarith [hu.1]) hn_pos
    have hint_ab : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable f volume a b :=
      fun a b ha hb ↦ by
        have hsub : uIcc a b ⊆ Ioi 0 := by
          intro z hz
          rw [mem_uIcc] at hz
          rcases hz with ⟨hz1, _⟩ | ⟨hz1, _⟩ <;> exact mem_Ioi.2 (by linarith)
        exact ((continuousOn_chiSquaredPDFReal_Ioi n).mono hsub).intervalIntegrable
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint_ab ((1 - u) * n) n h1 hn_pos) (hint_ab n ((1 + u) * n) hn_pos h2)
    have hsymm : ∫ x in (n : ℝ)..((1 - u) * (n : ℝ)), f x =
        -∫ x in ((1 - u) * (n : ℝ))..(n : ℝ), f x :=
      intervalIntegral.integral_symm ((1 - u) * (n : ℝ)) (n : ℝ)
    simp only [Pi.sub_apply]
    dsimp [tailChi, F]
    linarith
  have hy_pos : 0 < (1 + s) * (n : ℝ) := mul_pos (by linarith) hn_pos
  have hy_neg : 0 < (1 - s) * (n : ℝ) := mul_pos (by linarith) hn_pos
  have hd_pos : HasDerivAt (fun u : ℝ ↦ F ((1 + u) * (n : ℝ)))
      (f ((1 + s) * (n : ℝ)) * (n : ℝ)) s := by
    have hlin : HasDerivAt (fun u : ℝ ↦ (1 + u) * (n : ℝ)) (n : ℝ) s :=
      (((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).mul_const (n : ℝ)).congr_deriv
        (by ring)
    exact (hF_deriv _ hy_pos).comp s hlin
  have hd_neg : HasDerivAt (fun u : ℝ ↦ F ((1 - u) * (n : ℝ)))
      (f ((1 - s) * (n : ℝ)) * -(n : ℝ)) s := by
    have hlin : HasDerivAt (fun u : ℝ ↦ (1 - u) * (n : ℝ)) (-(n : ℝ)) s :=
      (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const (n : ℝ)).congr_deriv
        (by ring)
    exact (hF_deriv _ hy_neg).comp s hlin
  refine (((hasDerivAt_const s (1 : ℝ)).sub (hd_pos.sub hd_neg)).congr_of_eventuallyEq
    heq).congr_deriv ?_
  dsimp [f]
  ring

/-! ### Antotonicity of `johnstoneRatio` and quasiconcavity transfer -/

private noncomputable def johnstoneRatio (n : ℕ) (s : ℝ) : ℝ :=
  (TauCeti.Probability.chiSquaredPDFReal n ((1 + s) * (n : ℝ)) +
    TauCeti.Probability.chiSquaredPDFReal n ((1 - s) * (n : ℝ))) /
    (s * Real.exp (-(3 / 16) * (n : ℝ) * s ^ 2))

private theorem antitoneOn_johnstoneRatio {n : ℕ} (hn : 1 ≤ n) {b : ℝ}
    (hb_half : b ≤ 1 / 2)
    (hcond : ∀ s ∈ Ioo 0 b, (n : ℝ) * s ^ 2 * (3 * s - 1) ≤ 8 * (2 * s + 1)) :
    AntitoneOn (johnstoneRatio n) (Ioc 0 b) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set C : ℝ := (n : ℝ) ^ ((n : ℝ) / 2 - 1) /
    (2 ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2))
  have hC_pos : 0 < C := by
    dsimp [C]
    exact div_pos (Real.rpow_pos_of_pos hn_pos _)
      (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (half_pos hn_pos)))
  let Lpos : ℝ → ℝ := fun s ↦
    ((n : ℝ) / 2 - 1) * Real.log (1 + s) - ((n : ℝ) / 2) * (1 + s) - Real.log s +
      (3 / 16) * (n : ℝ) * s ^ 2
  let Lneg : ℝ → ℝ := fun s ↦
    ((n : ℝ) / 2 - 1) * Real.log (1 - s) - ((n : ℝ) / 2) * (1 - s) - Real.log s +
      (3 / 16) * (n : ℝ) * s ^ 2
  have hrew : ∀ s ∈ Ioc 0 b,
      johnstoneRatio n s = C * (Real.exp (Lpos s) + Real.exp (Lneg s)) := fun s hs ↦ by
    have hs0 : 0 < s := hs.1
    have hs_lt1 : s < 1 := lt_of_le_of_lt (hs.2.trans hb_half) (by norm_num)
    have h1p : 0 < 1 + s := by linarith
    have h1m : 0 < 1 - s := by linarith
    have hf1 : TauCeti.Probability.chiSquaredPDFReal n ((1 + s) * (n : ℝ)) =
        C * ((1 + s) ^ ((n : ℝ) / 2 - 1) * Real.exp (-((n : ℝ) / 2) * (1 + s))) := by
      dsimp [C]
      rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg (mul_pos h1p hn_pos).le,
        Real.mul_rpow h1p.le hn_pos.le,
        show -((1 + s) * (n : ℝ)) / 2 = -((n : ℝ) / 2) * (1 + s) by ring]
      ring
    have hf2 : TauCeti.Probability.chiSquaredPDFReal n ((1 - s) * (n : ℝ)) =
        C * ((1 - s) ^ ((n : ℝ) / 2 - 1) * Real.exp (-((n : ℝ) / 2) * (1 - s))) := by
      dsimp [C]
      rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg (mul_pos h1m hn_pos).le,
        Real.mul_rpow h1m.le hn_pos.le,
        show -((1 - s) * (n : ℝ)) / 2 = -((n : ℝ) / 2) * (1 - s) by ring]
      ring
    have hexp_pos : Real.exp (Lpos s) =
        (1 + s) ^ ((n : ℝ) / 2 - 1) * Real.exp (-((n : ℝ) / 2) * (1 + s)) /
          (s * Real.exp (-(3 / 16) * (n : ℝ) * s ^ 2)) := by
      have hLp : Lpos s =
          (((n : ℝ) / 2 - 1) * Real.log (1 + s) + -((n : ℝ) / 2) * (1 + s)) -
            (Real.log s + -(3 / 16) * (n : ℝ) * s ^ 2) := by dsimp [Lpos]; ring
      rw [hLp, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hs0,
        mul_comm ((n : ℝ) / 2 - 1), ← Real.rpow_def_of_pos h1p]
    have hexp_neg : Real.exp (Lneg s) =
        (1 - s) ^ ((n : ℝ) / 2 - 1) * Real.exp (-((n : ℝ) / 2) * (1 - s)) /
          (s * Real.exp (-(3 / 16) * (n : ℝ) * s ^ 2)) := by
      have hLn : Lneg s =
          (((n : ℝ) / 2 - 1) * Real.log (1 - s) + -((n : ℝ) / 2) * (1 - s)) -
            (Real.log s + -(3 / 16) * (n : ℝ) * s ^ 2) := by dsimp [Lneg]; ring
      rw [hLn, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hs0,
        mul_comm ((n : ℝ) / 2 - 1), ← Real.rpow_def_of_pos h1m]
    dsimp [johnstoneRatio]
    rw [hf1, hf2, hexp_pos, hexp_neg]
    ring
  have hLpos_anti : AntitoneOn Lpos (Ioc 0 b) := by
    have hd : ∀ s ∈ Ioc 0 b, HasDerivAt Lpos
        (((n : ℝ) * s ^ 2 * (3 * s - 1) - 8 * (2 * s + 1)) / (8 * s * (1 + s))) s :=
      fun s hs ↦ by
        have hs0 : 0 < s := hs.1
        have h1p : 0 < 1 + s := by linarith
        have hd1 : HasDerivAt (fun u : ℝ ↦ ((n : ℝ) / 2 - 1) * Real.log (1 + u))
            (((n : ℝ) / 2 - 1) / (1 + s)) s :=
          ((((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).log h1p.ne').const_mul
            ((n : ℝ) / 2 - 1)).congr_deriv (by simp only [Pi.add_apply, id_eq]; ring)
        have hd2 : HasDerivAt (fun u : ℝ ↦ ((n : ℝ) / 2) * (1 + u)) ((n : ℝ) / 2) s :=
          (((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).const_mul
            ((n : ℝ) / 2)).congr_deriv (by ring)
        have hd3 : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs0.ne'
        have hd4 : HasDerivAt (fun u : ℝ ↦ (3 / 16) * (n : ℝ) * u ^ 2)
            ((3 / 8) * (n : ℝ) * s) s :=
          (((hasDerivAt_pow 2 s).const_mul ((3 / 16) * (n : ℝ)))).congr_deriv
            (by push_cast; ring)
        refine (((hd1.sub hd2).sub hd3).add hd4).congr_deriv ?_
        have hs_ne : s ≠ 0 := hs0.ne'
        have h1p_ne : 1 + s ≠ 0 := h1p.ne'
        field_simp [hs_ne, h1p_ne]
        ring
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 b)
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs_in : s ∈ Ioo 0 b := by rwa [interior_Ioc] at hs
    rw [(hd s ⟨hs_in.1, hs_in.2.le⟩).deriv]
    have hs0 : 0 < s := hs_in.1
    have h1p : 0 < 1 + s := by linarith
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    linarith [hcond s hs_in]
  have hLneg_anti : AntitoneOn Lneg (Ioc 0 b) := by
    have hd : ∀ s ∈ Ioc 0 b, HasDerivAt Lneg
        ((-(n : ℝ) * s ^ 2 * (1 + 3 * s) + 8 * (2 * s - 1)) / (8 * s * (1 - s))) s :=
      fun s hs ↦ by
        have hs0 : 0 < s := hs.1
        have h1m : 0 < 1 - s := by linarith [hs.2, hb_half]
        have hd1 : HasDerivAt (fun u : ℝ ↦ ((n : ℝ) / 2 - 1) * Real.log (1 - u))
            (-(((n : ℝ) / 2 - 1) / (1 - s))) s :=
          ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).log h1m.ne').const_mul
            ((n : ℝ) / 2 - 1)).congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
        have hd2 : HasDerivAt (fun u : ℝ ↦ ((n : ℝ) / 2) * (1 - u)) (-((n : ℝ) / 2)) s :=
          (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).const_mul
            ((n : ℝ) / 2)).congr_deriv (by ring)
        have hd3 : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs0.ne'
        have hd4 : HasDerivAt (fun u : ℝ ↦ (3 / 16) * (n : ℝ) * u ^ 2)
            ((3 / 8) * (n : ℝ) * s) s :=
          (((hasDerivAt_pow 2 s).const_mul ((3 / 16) * (n : ℝ)))).congr_deriv
            (by push_cast; ring)
        refine (((hd1.sub hd2).sub hd3).add hd4).congr_deriv ?_
        have hs_ne : s ≠ 0 := hs0.ne'
        have h1m_ne : 1 - s ≠ 0 := h1m.ne'
        field_simp [hs_ne, h1m_ne]
        ring
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 b)
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs_in : s ∈ Ioo 0 b := by rwa [interior_Ioc] at hs
    rw [(hd s ⟨hs_in.1, hs_in.2.le⟩).deriv]
    have hs0 : 0 < s := hs_in.1
    have hs_le_half : s ≤ 1 / 2 := hs_in.2.le.trans hb_half
    have h1m : 0 < 1 - s := by linarith
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    have hterm1 : 0 ≤ (n : ℝ) * s ^ 2 * (1 + 3 * s) := by positivity
    linarith
  intro s₁ hs₁ s₂ hs₂ hle
  rw [hrew s₁ hs₁, hrew s₂ hs₂]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (Real.exp_le_exp.2 (hLpos_anti hs₁ hs₂ hle))
      (Real.exp_le_exp.2 (hLneg_anti hs₁ hs₂ hle))) hC_pos.le

private theorem tailChi_le_exp_of_antitoneOn {n : ℕ} (hn : 1 ≤ n) {b : ℝ}
    (hb_pos : 0 < b) (hb_half : b ≤ 1 / 2)
    (hanti : AntitoneOn (johnstoneRatio n) (Ioc 0 b))
    (hend : 3 / 8 ≤ johnstoneRatio n b ∨
      tailChi n b ≤ Real.exp (-(3 / 16) * (n : ℝ) * b ^ 2))
    {s : ℝ} (hs0 : 0 ≤ s) (hsb : s ≤ b) :
    tailChi n s ≤ Real.exp (-(3 / 16) * (n : ℝ) * s ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let h : ℝ → ℝ := fun u ↦ Real.exp (-(3 / 16) * (n : ℝ) * u ^ 2) - tailChi n u
  have hh0 : h 0 = 0 := by simp [h, tailChi_zero]
  have hh_deriv : ∀ u ∈ Icc (0 : ℝ) b,
      HasDerivAt h
        (-(3 / 8) * (n : ℝ) * u * Real.exp (-(3 / 16) * (n : ℝ) * u ^ 2) +
          (n : ℝ) * (TauCeti.Probability.chiSquaredPDFReal n ((1 + u) * (n : ℝ)) +
            TauCeti.Probability.chiSquaredPDFReal n ((1 - u) * (n : ℝ)))) u := fun u hu ↦ by
    have hd_exp : HasDerivAt (fun v : ℝ ↦ Real.exp (-(3 / 16) * (n : ℝ) * v ^ 2))
        (-(3 / 8) * (n : ℝ) * u * Real.exp (-(3 / 16) * (n : ℝ) * u ^ 2)) u := by
      have hq : HasDerivAt (fun v : ℝ ↦ -(3 / 16) * (n : ℝ) * v ^ 2)
          (-(3 / 8) * (n : ℝ) * u) u :=
        ((hasDerivAt_pow 2 u).const_mul (-(3 / 16) * (n : ℝ))).congr_deriv (by push_cast; ring)
      exact hq.exp.congr_deriv (by ring)
    have hd_tail := hasDerivAt_tailChi hn (s :=
      u) (by linarith [hu.1]) (by linarith [hu.2, hb_half])
    exact (hd_exp.sub hd_tail).congr_deriv (by ring)
  have hh_deriv_ratio : ∀ u ∈ Ioc 0 b,
      deriv h u = (n : ℝ) * u * Real.exp (-(3 / 16) * (n : ℝ) * u ^ 2) *
        (johnstoneRatio n u - 3 / 8) := fun u hu ↦ by
    rw [(hh_deriv u ⟨hu.1.le, hu.2⟩).deriv]
    have hu_ne : u ≠ 0 := hu.1.ne'
    have hexp_ne : Real.exp (-(3 / 16) * (n : ℝ) * u ^ 2) ≠ 0 := (Real.exp_pos _).ne'
    dsimp [johnstoneRatio]
    field_simp [hu_ne, hexp_ne]
    ring
  suffices hnn : 0 ≤ h s by dsimp [h] at hnn; linarith
  rcases hs0.eq_or_lt' with rfl | hs_pos
  · rw [hh0]
  rcases hsb.eq_or_lt with rfl | hs_lt_b
  · rcases hend with hjr_b | hhb
    · have hmono : MonotoneOn h (Icc 0 s) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
          (fun u hu ↦ (hh_deriv u hu).continuousAt.continuousWithinAt)
          (fun u hu ↦ (hh_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
          fun u hu ↦ by
            rw [interior_Icc] at hu
            rw [hh_deriv_ratio u ⟨hu.1, hu.2.le⟩]
            have hge := hjr_b.trans (hanti ⟨hu.1, hu.2.le⟩ ⟨hs_pos, le_rfl⟩ hu.2.le)
            have hu0 : 0 < u := hu.1
            exact mul_nonneg (by positivity) (by linarith)
      rw [← hh0]
      exact hmono (left_mem_Icc.2 hs_pos.le) (right_mem_Icc.2 hs_pos.le) hs_pos.le
    · dsimp [h]; linarith
  · rcases le_or_gt (3 / 8 : ℝ) (johnstoneRatio n s) with hjr_s | hjr_s
    · have hmono : MonotoneOn h (Icc 0 s) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
          (fun u hu ↦ (hh_deriv u ⟨hu.1, hu.2.trans hs_lt_b.le⟩).continuousAt.continuousWithinAt)
          (fun u hu ↦ (hh_deriv u ⟨(interior_subset hu).1,
            (interior_subset hu).2.trans hs_lt_b.le⟩).differentiableAt.differentiableWithinAt)
          fun u hu ↦ by
            rw [interior_Icc] at hu
            rw [hh_deriv_ratio u ⟨hu.1, hu.2.le.trans hs_lt_b.le⟩]
            have hge := hjr_s.trans
              (hanti ⟨hu.1, hu.2.le.trans hs_lt_b.le⟩ ⟨hs_pos, hs_lt_b.le⟩ hu.2.le)
            have hu0 : 0 < u := hu.1
            exact mul_nonneg (by positivity) (by linarith)
      rw [← hh0]
      exact hmono (left_mem_Icc.2 hs_pos.le) (right_mem_Icc.2 hs_pos.le) hs_pos.le
    · rcases hend with hjr_b | hhb
      · exfalso
        have := hanti ⟨hs_pos, hs_lt_b.le⟩ ⟨hb_pos, le_rfl⟩ hs_lt_b.le
        linarith
      · have hanti_h : AntitoneOn h (Icc s b) :=
          antitoneOn_of_deriv_nonpos (convex_Icc s b)
            (fun u hu ↦ (hh_deriv u ⟨hs_pos.le.trans hu.1, hu.2⟩).continuousAt.continuousWithinAt)
            (fun u hu ↦ (hh_deriv u ⟨hs_pos.le.trans (interior_subset hu).1,
              (interior_subset hu).2⟩).differentiableAt.differentiableWithinAt)
            fun u hu ↦ by
              rw [interior_Icc] at hu
              rw [hh_deriv_ratio u ⟨hs_pos.trans hu.1, hu.2.le⟩]
              have hle := hanti ⟨hs_pos, hs_lt_b.le⟩ ⟨hs_pos.trans hu.1, hu.2.le⟩ hu.1.le
              have hu0 : 0 < u := hs_pos.trans hu.1
              exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        have hhb0 : 0 ≤ h b := by dsimp [h]; linarith
        exact hhb0.trans
          (hanti_h (left_mem_Icc.2 hs_lt_b.le) (right_mem_Icc.2 hs_lt_b.le) hs_lt_b.le)

/-! ### Regime 1 (`1 ≤ n ≤ 8`): `3 / 8 ≤ johnstoneRatio n (1 / 2)` -/

private theorem exp_neg_ge_cubic {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  let g : ℝ → ℝ := fun v ↦ (1 - v + v ^ 2 / 2) - Real.exp (-v)
  have hg_mono : MonotoneOn g (Ici 0) := by
    have hdg : ∀ v : ℝ, HasDerivAt g (Real.exp (-v) - (1 - v)) v := fun v ↦
      ((((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).add
        ((hasDerivAt_pow 2 v).div_const 2)).sub
        (hasDerivAt_neg v).exp).congr_deriv (by push_cast; ring)
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun v _ ↦ (hdg v).continuousAt.continuousWithinAt)
      (fun v _ ↦ (hdg v).differentiableAt.differentiableWithinAt) fun v _ ↦ by
        rw [(hdg v).deriv]; linarith [Real.add_one_le_exp (-v)]
  let f : ℝ → ℝ := fun v ↦ Real.exp (-v) - (1 - v + v ^ 2 / 2 - v ^ 3 / 6)
  have hf_mono : MonotoneOn f (Ici 0) := by
    have hdf : ∀ v : ℝ, HasDerivAt f (-Real.exp (-v) + (1 - v + v ^ 2 / 2)) v := fun v ↦ by
      have he : HasDerivAt (fun w : ℝ ↦ Real.exp (-w)) (-Real.exp (-v)) v :=
        (hasDerivAt_neg v).exp.congr_deriv (by ring)
      have hp : HasDerivAt (fun w : ℝ ↦ 1 - w + w ^ 2 / 2 - w ^ 3 / 6)
          (-1 + v - v ^ 2 / 2) v :=
        ((((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).add
          ((hasDerivAt_pow 2 v).div_const 2)).sub
          ((hasDerivAt_pow 3 v).div_const 6)).congr_deriv (by push_cast; ring)
      exact (he.sub hp).congr_deriv (by ring)
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun v _ ↦ (hdf v).continuousAt.continuousWithinAt)
      (fun v _ ↦ (hdf v).differentiableAt.differentiableWithinAt) fun v hv ↦ by
        rw [(hdf v).deriv]
        have hgv := hg_mono (mem_Ici.2 le_rfl) (interior_subset hv) (interior_subset hv)
        dsimp [g] at hgv; simp at hgv; linarith
  have hfu := hf_mono (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu
  dsimp [f] at hfu; simp at hfu; linarith

private theorem exp_neg_quarter_mul_ge (k : ℕ) :
    (299 / 384 : ℝ) ^ k ≤ Real.exp (-(k : ℝ) / 4) := by
  have hq : (299 / 384 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    have h := exp_neg_ge_cubic (u := 1 / 4) (by norm_num)
    linarith [show (299 / 384 : ℝ) = 1 - (1 / 4) + (1 / 4) ^ 2 / 2 - (1 / 4) ^ 3 / 6 by norm_num]
  calc (299 / 384 : ℝ) ^ k
      ≤ (Real.exp (-(1 / 4 : ℝ))) ^ k := pow_le_pow_left₀ (by norm_num) hq k
    _ = Real.exp (-(k : ℝ) / 4) := by rw [← Real.exp_nat_mul]; congr 1; ring

private theorem exp_neg_le_inv_pow_add {v : ℝ} (hv0 : 0 ≤ v) :
    Real.exp (-v) ≤ 1 / (1 + v / 16) ^ 16 := by
  have h1 : 1 + v / 16 ≤ Real.exp (v / 16) := by
    linarith [Real.add_one_le_exp (v / 16)]
  have hp : (1 + v / 16) ^ 16 ≤ Real.exp v := by
    calc (1 + v / 16) ^ 16 ≤ (Real.exp (v / 16)) ^ 16 :=
          pow_le_pow_left₀ (by positivity) h1 16
      _ = Real.exp v := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [Real.exp_neg, inv_eq_one_div]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) hp

private theorem johnstoneRatio_half_ge_of_le_eight {n : ℕ} (hn1 : 1 ≤ n) (hn8 : n ≤ 8) :
    3 / 8 ≤ johnstoneRatio n (1 / 2) := by
  have hsqrt_pi : √π ≤ 1773 / 1000 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, Real.pi_lt_d4.le.trans (by norm_num)⟩
  have hpi_pos : 0 < √π := Real.sqrt_pos.2 pi_pos
  dsimp [johnstoneRatio]
  rw [le_div_iff₀ (mul_pos (by norm_num) (Real.exp_pos _))]
  have hrhs : (3 / 8 : ℝ) * (1 / 2 * Real.exp (-(3 / 16) * (n : ℝ) * (1 / 2) ^ 2)) ≤
      (3 / 16) * (1 / (1 + (3 * (n : ℝ) / 64) / 16) ^ 16) := by
    have he := exp_neg_le_inv_pow_add (v := 3 * (n : ℝ) / 64) (by positivity)
    have hr : -(3 / 16) * (n : ℝ) * (1 / 2) ^ 2 = -(3 * (n : ℝ) / 64) := by ring
    rw [hr]
    nlinarith
  refine hrhs.trans ?_
  have hp_nonneg : 0 ≤ (1 + (1 / 2 : ℝ)) * (n : ℝ) := by positivity
  have hm_nonneg : 0 ≤ (1 - (1 / 2 : ℝ)) * (n : ℝ) := by positivity
  rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hp_nonneg,
    TauCeti.Probability.chiSquaredPDFReal_of_nonneg hm_nonneg]
  have he1 : (299 / 384 : ℝ) ^ (3 * n) ≤ Real.exp (-(3 * (n : ℝ) / 4)) :=
    (exp_neg_quarter_mul_ge (3 * n)).trans_eq (by push_cast; congr 1; ring)
  have he2 : (299 / 384 : ℝ) ^ n ≤ Real.exp (-((n : ℝ) / 4)) :=
    (exp_neg_quarter_mul_ge n).trans_eq (by congr 1; ring)
  have hexp1 : -((1 + (1 / 2 : ℝ)) * (n : ℝ)) / 2 = -(3 * (n : ℝ) / 4) := by ring
  have hexp2 : -((1 - (1 / 2 : ℝ)) * (n : ℝ)) / 2 = -((n : ℝ) / 4) := by ring
  rw [hexp1, hexp2]
  interval_cases n
  · -- n = 1
    simp only [Nat.cast_one, mul_one, pow_one] at he2 ⊢
    have h15 : (1 + (1 / 2 : ℝ)) ^ ((1 : ℝ) / 2 - 1) = (√(3 / 2 : ℝ))⁻¹ := by
      rw [show (1 + (1 / 2 : ℝ)) = 3 / 2 by norm_num,
        show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.sqrt_eq_rpow]
    have h05 : (1 - (1 / 2 : ℝ)) ^ ((1 : ℝ) / 2 - 1) = √2 := by
      rw [show (1 - (1 / 2 : ℝ)) = 2⁻¹ by norm_num,
        show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num,
        Real.inv_rpow zero_le_two, Real.rpow_neg (by positivity), inv_inv, Real.sqrt_eq_rpow]
    have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) = √2 := (Real.sqrt_eq_rpow 2).symm
    rw [h15, h05, h2, Real.Gamma_one_half_eq]
    have ht1 : 0 ≤ (√(3 / 2 : ℝ))⁻¹ * Real.exp (-(3 * 1 / 4)) / (√2 * √π) := by positivity
    have ht2 : (299 / 384 : ℝ) / (1773 / 1000) ≤
        √2 * Real.exp (-((1 : ℝ) / 4)) / (√2 * √π) := by
      rw [mul_div_mul_left _ _ (Real.sqrt_pos.2 two_pos).ne']
      exact div_le_div₀ (Real.exp_pos _).le he2 hpi_pos hsqrt_pi
    have hnum : (3 / 16 : ℝ) * (1 / (1 + 3 * 1 / 64 / 16) ^ 16) ≤
        (299 / 384 : ℝ) / (1773 / 1000) := by norm_num
    linarith
  · -- n = 2
    simp only [Nat.cast_ofNat] at he1 he2 ⊢
    rw [show (2 : ℝ) / 2 = (1 : ℕ) by norm_num, show ((1 : ℕ) : ℝ) - 1 = (0 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, Nat.cast_one, Real.Gamma_one]
    norm_num at he1 he2 ⊢
    linarith
  · -- n = 3
    simp only [Nat.cast_ofNat] at he1 he2 ⊢
    have hg3 : Real.Gamma ((3 : ℝ) / 2) = (1 / 2) * √π := by
      rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
    have hp3 : ((1 + (1 / 2 : ℝ)) * 3) ^ ((3 : ℝ) / 2 - 1) = 3 / √2 := by
      rw [show (1 + (1 / 2 : ℝ)) * 3 = 9 / 2 by norm_num,
        show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hm3 : ((1 - (1 / 2 : ℝ)) * 3) ^ ((3 : ℝ) / 2 - 1) = √3 / √2 := by
      rw [show (1 - (1 / 2 : ℝ)) * 3 = 3 / 2 by norm_num,
        show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        Real.sqrt_div (by norm_num)]
    have h23 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * √2 := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add two_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [hg3, hp3, hm3, h23]
    have hsq3_lb : (17 / 10 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    have hden_eq : 2 * √2 * (1 / 2 * √π) = √2 * √π := by ring
    rw [hden_eq]
    have hc1 : 3 / √2 * Real.exp (-(3 * 3 / 4)) / (√2 * √π) =
        (3 / 2) * Real.exp (-(3 * 3 / 4)) / √π := by
      have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
      field_simp [Real.sqrt_ne_zero'.2 two_pos, hpi_pos.ne']
      nlinarith [hs2]
    have hc2 : √3 / √2 * Real.exp (-(3 / 4)) / (√2 * √π) =
        (√3 / 2) * Real.exp (-(3 / 4)) / √π := by
      have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
      field_simp [Real.sqrt_ne_zero'.2 two_pos, hpi_pos.ne']
      nlinarith [hs2]
    rw [hc1, hc2]
    have hb1 : (3 / 2) * (299 / 384 : ℝ) ^ 9 / (1773 / 1000) ≤
        (3 / 2) * Real.exp (-(3 * 3 / 4)) / √π :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left he1 (by norm_num)) hpi_pos hsqrt_pi
    have hb2 : (17 / 20) * (299 / 384 : ℝ) ^ 3 / (1773 / 1000) ≤
        (√3 / 2) * Real.exp (-(3 / 4)) / √π :=
      div_le_div₀ (by positivity)
        (mul_le_mul (by linarith) he2 (by norm_num) (by positivity)) hpi_pos hsqrt_pi
    have hnum : (3 / 16 : ℝ) * (1 / (1 + 3 * 3 / 64 / 16) ^ 16) ≤
        (3 / 2) * (299 / 384 : ℝ) ^ 9 / (1773 / 1000) +
          (17 / 20) * (299 / 384 : ℝ) ^ 3 / (1773 / 1000) := by norm_num
    linarith
  · -- n = 4
    simp only [Nat.cast_ofNat] at he1 he2 ⊢
    rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, show ((2 : ℕ) : ℝ) - 1 = (1 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast,
      show ((2 : ℕ) : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 1]
    norm_num [Nat.factorial] at he1 he2 ⊢
    linarith
  · -- n = 5
    simp only [Nat.cast_ofNat] at he1 he2 ⊢
    have hg5 : Real.Gamma ((5 : ℝ) / 2) = (3 / 4) * √π := by
      rw [show (5 : ℝ) / 2 = 3 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
        show (3 : ℝ) / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    have hp5 : ((1 + (1 / 2 : ℝ)) * 5) ^ ((5 : ℝ) / 2 - 1) = (15 / 2) * √15 / √2 := by
      rw [show (1 + (1 / 2 : ℝ)) * 5 = 15 / 2 by norm_num,
        show (5 : ℝ) / 2 - 1 = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow,
        Real.sqrt_div (by norm_num), mul_div_assoc]
    have hm5 : ((1 - (1 / 2 : ℝ)) * 5) ^ ((5 : ℝ) / 2 - 1) = (5 / 2) * √5 / √2 := by
      rw [show (1 - (1 / 2 : ℝ)) * 5 = 5 / 2 by norm_num,
        show (5 : ℝ) / 2 - 1 = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow,
        Real.sqrt_div (by norm_num), mul_div_assoc]
    have h25 : (2 : ℝ) ^ ((5 : ℝ) / 2) = 4 * √2 := by
      rw [show (5 : ℝ) / 2 = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add two_pos,
        Real.rpow_natCast, ← Real.sqrt_eq_rpow]; norm_num
    rw [hg5, hp5, hm5, h25]
    have hsq15 : (19 / 5 : ℝ) ≤ √15 := Real.le_sqrt_of_sq_le (by norm_num)
    have hsq5 : (11 / 5 : ℝ) ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
    have hc1 : (15 / 2) * √15 / √2 * Real.exp (-(3 * 5 / 4)) / (4 * √2 * (3 / 4 * √π)) =
        (5 / 4) * √15 * Real.exp (-(3 * 5 / 4)) / √π := by
      have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
      field_simp [Real.sqrt_ne_zero'.2 two_pos, hpi_pos.ne']
      nlinarith [hs2]
    have hc2 : (5 / 2) * √5 / √2 * Real.exp (-(5 / 4)) / (4 * √2 * (3 / 4 * √π)) =
        (5 / 12) * √5 * Real.exp (-(5 / 4)) / √π := by
      have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
      field_simp [Real.sqrt_ne_zero'.2 two_pos, hpi_pos.ne']
      nlinarith [hs2]
    rw [hc1, hc2]
    have hb1 : (5 / 4) * (19 / 5) * (299 / 384 : ℝ) ^ 15 / (1773 / 1000) ≤
        (5 / 4) * √15 * Real.exp (-(3 * 5 / 4)) / √π :=
      div_le_div₀ (by positivity)
        (mul_le_mul (by linarith) he1 (by norm_num) (by positivity)) hpi_pos hsqrt_pi
    have hb2 : (5 / 12) * (11 / 5) * (299 / 384 : ℝ) ^ 5 / (1773 / 1000) ≤
        (5 / 12) * √5 * Real.exp (-(5 / 4)) / √π :=
      div_le_div₀ (by positivity)
        (mul_le_mul (by linarith) he2 (by norm_num) (by positivity)) hpi_pos hsqrt_pi
    have hnum : (3 / 16 : ℝ) * (1 / (1 + 3 * 5 / 64 / 16) ^ 16) ≤
        (5 / 4) * (19 / 5) * (299 / 384 : ℝ) ^ 15 / (1773 / 1000) +
          (5 / 12) * (11 / 5) * (299 / 384 : ℝ) ^ 5 / (1773 / 1000) := by norm_num
    linarith
  · -- n = 6
    simp only [Nat.cast_ofNat] at he1 he2 ⊢
    rw [show (6 : ℝ) / 2 = (3 : ℕ) by norm_num, show ((3 : ℕ) : ℝ) - 1 = (2 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast,
      show ((3 : ℕ) : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 2]
    norm_num [Nat.factorial] at he1 he2 ⊢
    linarith
  · -- n = 7
    simp only [Nat.cast_ofNat] at he1 he2 ⊢
    have hg7 : Real.Gamma ((7 : ℝ) / 2) = (15 / 8) * √π := by
      rw [show (7 : ℝ) / 2 = 5 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
        show (5 : ℝ) / 2 = 3 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
        show (3 : ℝ) / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    have hp7 : ((1 + (1 / 2 : ℝ)) * 7) ^ ((7 : ℝ) / 2 - 1) = (441 / 4) * √21 / √2 := by
      rw [show (1 + (1 / 2 : ℝ)) * 7 = 21 / 2 by norm_num,
        show (7 : ℝ) / 2 - 1 = (2 : ℕ) + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow,
        Real.sqrt_div (by norm_num)]
      ring
    have hm7 : ((1 - (1 / 2 : ℝ)) * 7) ^ ((7 : ℝ) / 2 - 1) = (49 / 4) * √7 / √2 := by
      rw [show (1 - (1 / 2 : ℝ)) * 7 = 7 / 2 by norm_num,
        show (7 : ℝ) / 2 - 1 = (2 : ℕ) + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow,
        Real.sqrt_div (by norm_num)]
      ring
    have h27 : (2 : ℝ) ^ ((7 : ℝ) / 2) = 8 * √2 := by
      rw [show (7 : ℝ) / 2 = (3 : ℕ) + 1 / 2 by norm_num, Real.rpow_add two_pos,
        Real.rpow_natCast, ← Real.sqrt_eq_rpow]; norm_num
    rw [hg7, hp7, hm7, h27]
    have hsq21 : (9 / 2 : ℝ) ≤ √21 := Real.le_sqrt_of_sq_le (by norm_num)
    have hsq7 : (13 / 5 : ℝ) ≤ √7 := Real.le_sqrt_of_sq_le (by norm_num)
    have hc1 : (441 / 4) * √21 / √2 * Real.exp (-(3 * 7 / 4)) / (8 * √2 * (15 / 8 * √π)) =
        (147 / 40) * √21 * Real.exp (-(3 * 7 / 4)) / √π := by
      have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
      field_simp [Real.sqrt_ne_zero'.2 two_pos, hpi_pos.ne']
      nlinarith [hs2]
    have hc2 : (49 / 4) * √7 / √2 * Real.exp (-(7 / 4)) / (8 * √2 * (15 / 8 * √π)) =
        (49 / 120) * √7 * Real.exp (-(7 / 4)) / √π := by
      have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
      field_simp [Real.sqrt_ne_zero'.2 two_pos, hpi_pos.ne']
      nlinarith [hs2]
    rw [hc1, hc2]
    have hb1 : (147 / 40) * (9 / 2) * (299 / 384 : ℝ) ^ 21 / (1773 / 1000) ≤
        (147 / 40) * √21 * Real.exp (-(3 * 7 / 4)) / √π :=
      div_le_div₀ (by positivity)
        (mul_le_mul (by linarith) he1 (by norm_num) (by positivity)) hpi_pos hsqrt_pi
    have hb2 : (49 / 120) * (13 / 5) * (299 / 384 : ℝ) ^ 7 / (1773 / 1000) ≤
        (49 / 120) * √7 * Real.exp (-(7 / 4)) / √π :=
      div_le_div₀ (by positivity)
        (mul_le_mul (by linarith) he2 (by norm_num) (by positivity)) hpi_pos hsqrt_pi
    have hnum : (3 / 16 : ℝ) * (1 / (1 + 3 * 7 / 64 / 16) ^ 16) ≤
        (147 / 40) * (9 / 2) * (299 / 384 : ℝ) ^ 21 / (1773 / 1000) +
          (49 / 120) * (13 / 5) * (299 / 384 : ℝ) ^ 7 / (1773 / 1000) := by norm_num
    linarith
  · -- n = 8
    simp only [Nat.cast_ofNat] at he1 he2 ⊢
    rw [show (8 : ℝ) / 2 = (4 : ℕ) by norm_num, show ((4 : ℕ) : ℝ) - 1 = (3 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast,
      show ((4 : ℕ) : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 3]
    norm_num [Nat.factorial] at he1 he2 ⊢
    linarith

/-! ### Stirling density bound and FTC tail bounds for `n ≥ 9` -/

private theorem gamma_add_half_ge_factorial_div_sqrt (m : ℕ) :
    (m ! : ℝ) / √((m : ℝ) + 1 / 2) ≤ Real.Gamma ((m : ℝ) + 1 / 2) := by
  have hx1 : (m : ℝ) + 1 / 2 ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by positivity)
  have hx2 : (m : ℝ) + 3 / 2 ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by positivity)
  have hconv := Real.convexOn_log_Gamma.2 hx1 hx2
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • ((m : ℝ) + 1 / 2) + (1 / 2 : ℝ) • ((m : ℝ) + 3 / 2) =
      (m : ℝ) + 1 := by simp [smul_eq_mul]; ring
  rw [hmid] at hconv
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  have hg_pos : 0 < Real.Gamma ((m : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos hx1
  have hm_pos : 0 < (m : ℝ) + 1 / 2 := hx1
  have hg_step : Real.Gamma ((m : ℝ) + 3 / 2) =
      ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) := by
    rw [show (m : ℝ) + 3 / 2 = ((m : ℝ) + 1 / 2) + 1 by ring, Real.Gamma_add_one hm_pos.ne']
  have hfac : Real.Gamma ((m : ℝ) + 1) = (m ! : ℝ) := Real.Gamma_nat_eq_factorial m
  rw [hfac, hg_step, Real.log_mul hm_pos.ne' hg_pos.ne'] at hconv
  have hlog_le : Real.log (m ! : ℝ) ≤
      Real.log (√((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2)) := by
    rw [Real.log_mul (Real.sqrt_pos.2 hm_pos).ne' hg_pos.ne', Real.log_sqrt hm_pos.le]
    linarith
  have hexp := Real.exp_le_exp.2 hlog_le
  rw [Real.exp_log (Nat.cast_pos.2 (Nat.factorial_pos m)),
    Real.exp_log (mul_pos (Real.sqrt_pos.2 hm_pos) hg_pos)] at hexp
  exact (div_le_iff₀' (Real.sqrt_pos.2 hm_pos)).2 hexp

private theorem chiSquaredPDFReal_le_stirling {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : 0 < c) :
    TauCeti.Probability.chiSquaredPDFReal n (c * (n : ℝ)) ≤
      (c * Real.exp (1 - c)) ^ ((n : ℝ) / 2) / (2 * c * √(π * ((n : ℝ) - 1))) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : 0 < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.2 hn
    linarith
  rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg (mul_pos hc hn_pos).le]
  have hfact_c : (c * (n : ℝ)) ^ ((n : ℝ) / 2 - 1) * Real.exp (-(c * (n : ℝ)) / 2) /
        (2 ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2)) =
      (c * Real.exp (1 - c)) ^ ((n : ℝ) / 2) *
        (((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2) /
          (c * (n : ℝ) * Real.Gamma ((n : ℝ) / 2))) := by
    have hcn : 0 < c * (n : ℝ) := mul_pos hc hn_pos
    have hr1 : (c * (n : ℝ)) ^ ((n : ℝ) / 2 - 1) =
        (c ^ ((n : ℝ) / 2) * (n : ℝ) ^ ((n : ℝ) / 2)) / (c * (n : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add hcn, Real.rpow_neg_one, Real.mul_rpow hc.le hn_pos.le]
      ring
    have hr2 : Real.exp (-(c * (n : ℝ)) / 2) =
        (Real.exp (1 - c)) ^ ((n : ℝ) / 2) / (Real.exp 1) ^ ((n : ℝ) / 2) := by
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_sub]
      congr 1; ring
    have hr3 : (c * Real.exp (1 - c)) ^ ((n : ℝ) / 2) =
        c ^ ((n : ℝ) / 2) * (Real.exp (1 - c)) ^ ((n : ℝ) / 2) :=
      Real.mul_rpow hc.le (Real.exp_pos _).le
    have hr4 : ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2) =
        (n : ℝ) ^ ((n : ℝ) / 2) / (2 ^ ((n : ℝ) / 2) * (Real.exp 1) ^ ((n : ℝ) / 2)) := by
      rw [Real.div_rpow hn_pos.le (by positivity), Real.mul_rpow zero_le_two (Real.exp_pos _).le]
    rw [hr1, hr2, hr3, hr4]
    field_simp [(Real.rpow_pos_of_pos two_pos _).ne',
      (Real.rpow_pos_of_pos (Real.exp_pos 1) _).ne',
      (Real.Gamma_pos_of_pos (half_pos hn_pos)).ne', hc.ne', hn_pos.ne']
  rw [hfact_c, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_
    (Real.rpow_pos_of_pos (mul_pos hc (Real.exp_pos _)) _).le
  -- Suffices: `((n / (2 * e)) ^ (n / 2)) / (n * Gamma(n / 2)) ≤ 1 / (2 * √(π * (n - 1)))`
  suffices hcore : ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2) /
      ((n : ℝ) * Real.Gamma ((n : ℝ) / 2)) ≤ 1 / (2 * √(π * ((n : ℝ) - 1))) by
    calc ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2) /
          (c * (n : ℝ) * Real.Gamma ((n : ℝ) / 2))
        = c⁻¹ * (((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2) /
            ((n : ℝ) * Real.Gamma ((n : ℝ) / 2))) := by ring
      _ ≤ c⁻¹ * (1 / (2 * √(π * ((n : ℝ) - 1)))) :=
          mul_le_mul_of_nonneg_left hcore (inv_nonneg.2 hc.le)
      _ = (2 * c * √(π * ((n : ℝ) - 1)))⁻¹ := by ring
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · -- Even `n = 2 * m` (`m ≥ 2`)
    have hm2 : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := by positivity
    have hnh : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
    have hng : ((2 * m : ℕ) : ℝ) * Real.Gamma (((2 * m : ℕ) : ℝ) / 2) = 2 * (m ! : ℝ) := by
      rw [hnh]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring,
        Real.Gamma_nat_eq_factorial k, Nat.factorial_succ]
      push_cast; ring
    rw [hng, hnh, show ((2 * m : ℕ) : ℝ) / (2 * Real.exp 1) = (m : ℝ) / Real.exp 1 by
      push_cast; ring, Real.rpow_natCast]
    have hstir := Stirling.le_factorial_stirling m
    have hle1 : ((m : ℝ) / Real.exp 1) ^ m / (2 * (m ! : ℝ)) ≤ 1 / (2 * √(2 * π * (m : ℝ))) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    refine hle1.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_)
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
    push_cast
    nlinarith [pi_pos]
  · -- Odd `n = 2 * m + 1` (`m ≥ 1`)
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := by positivity
    have hnh : ((2 * m + 1 : ℕ) : ℝ) / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
    have hm_half_pos : 0 < (m : ℝ) + 1 / 2 := by positivity
    have hgam_lb := gamma_add_half_ge_factorial_div_sqrt m
    have hstir := Stirling.le_factorial_stirling m
    have hden_lb : 2 * √((m : ℝ) + 1 / 2) * √(2 * π * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m ≤
        ((2 * m + 1 : ℕ) : ℝ) * Real.Gamma (((2 * m + 1 : ℕ) : ℝ) / 2) := by
      rw [hnh, show ((2 * m + 1 : ℕ) : ℝ) = 2 * ((m : ℝ) + 1 / 2) by push_cast; ring]
      have h1 : √((m : ℝ) + 1 / 2) * (m ! : ℝ) ≤
          ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) := by
        have hmul := mul_le_mul_of_nonneg_left hgam_lb (Real.sqrt_pos.2 hm_half_pos).le
        have hsq : √((m : ℝ) + 1 / 2) * ((m ! : ℝ) / √((m : ℝ) + 1 / 2)) = (m ! : ℝ) :=
          mul_div_cancel₀ _ (Real.sqrt_pos.2 hm_half_pos).ne'
        have hsq2 : √((m : ℝ) + 1 / 2) * √((m : ℝ) + 1 / 2) = (m : ℝ) + 1 / 2 :=
          Real.mul_self_sqrt hm_half_pos.le
        calc √((m : ℝ) + 1 / 2) * (m ! : ℝ)
            = √((m : ℝ) + 1 / 2) * (√((m : ℝ) + 1 / 2) * ((m ! : ℝ) / √((m : ℝ) + 1 / 2))) := by
              rw [hsq]
          _ ≤ √((m : ℝ) + 1 / 2) * (√((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2)) :=
              mul_le_mul_of_nonneg_left hmul (Real.sqrt_pos.2 hm_half_pos).le
          _ = ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) := by rw [← mul_assoc, hsq2]
      have h2 : √((m : ℝ) + 1 / 2) * (√(2 * π * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) ≤
          √((m : ℝ) + 1 / 2) * (m ! : ℝ) :=
        mul_le_mul_of_nonneg_left hstir (Real.sqrt_pos.2 hm_half_pos).le
      linarith
    have hnum_ub : (((2 * m + 1 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) ≤
        √((m : ℝ) + 1 / 2) * ((m : ℝ) / Real.exp 1) ^ m := by
      rw [hnh, show ((2 * m + 1 : ℕ) : ℝ) / (2 * Real.exp 1) =
          ((m : ℝ) + 1 / 2) / Real.exp 1 by push_cast; ring,
        Real.rpow_add (div_pos hm_half_pos (Real.exp_pos 1)), Real.rpow_natCast,
        ← Real.sqrt_eq_rpow, Real.sqrt_div hm_half_pos.le, mul_comm]
      have hratio : (((m : ℝ) + 1 / 2) / Real.exp 1) ^ m =
          (1 + 1 / (2 * (m : ℝ))) ^ m * ((m : ℝ) / Real.exp 1) ^ m := by
        rw [← mul_pow]
        congr 1
        field_simp [hm_pos.ne', (Real.exp_pos 1).ne']
      have h1_exp : (1 + 1 / (2 * (m : ℝ))) ^ m ≤ √(Real.exp 1) := by
        have hstep : 1 + 1 / (2 * (m : ℝ)) ≤ Real.exp (1 / (2 * (m : ℝ))) := by
          linarith [Real.add_one_le_exp (1 / (2 * (m : ℝ)))]
        calc (1 + 1 / (2 * (m : ℝ))) ^ m
            ≤ (Real.exp (1 / (2 * (m : ℝ)))) ^ m := pow_le_pow_left₀ (by positivity) hstep m
          _ = Real.exp (1 / 2) := by
              rw [← Real.exp_nat_mul]
              congr 1; field_simp [hm_pos.ne']
          _ = √(Real.exp 1) := by rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num
      rw [hratio]
      calc √((m : ℝ) + 1 / 2) / √(Real.exp 1) *
            ((1 + 1 / (2 * (m : ℝ))) ^ m * ((m : ℝ) / Real.exp 1) ^ m)
          ≤ √((m : ℝ) + 1 / 2) / √(Real.exp 1) *
              (√(Real.exp 1) * ((m : ℝ) / Real.exp 1) ^ m) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h1_exp (by positivity)) (by positivity)
        _ = √((m : ℝ) + 1 / 2) * ((m : ℝ) / Real.exp 1) ^ m := by
            field_simp [(Real.sqrt_pos.2 (Real.exp_pos 1)).ne']
    have hsq_eq : √(π * (((2 * m + 1 : ℕ) : ℝ) - 1)) = √(2 * π * (m : ℝ)) := by
      congr 1; push_cast; ring
    rw [hsq_eq]
    rw [div_le_div_iff₀ (mul_pos (by positivity)
      (Real.Gamma_pos_of_pos (by rw [hnh]; exact hm_half_pos))) (by positivity)]
    calc (((2 * m + 1 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) *
          (2 * √(2 * π * (m : ℝ)))
        ≤ (√((m : ℝ) + 1 / 2) * ((m : ℝ) / Real.exp 1) ^ m) * (2 * √(2 * π * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right hnum_ub (by positivity)
      _ = 2 * √((m : ℝ) + 1 / 2) * √(2 * π * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by ring
      _ ≤ 1 * (((2 * m + 1 : ℕ) : ℝ) * Real.Gamma (((2 * m + 1 : ℕ) : ℝ) / 2)) := by
          rw [one_mul]; exact hden_lb

private theorem kl_upper_rate_ge {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    (s - Real.log (1 + s)) / 2 ≥ (3 / 16) * s ^ 2 := by
  -- First show `log (3 / 2) ≤ 13 / 32` via degree-4 Taylor lower bound on `exp (13 / 32)`
  have hlog32 : Real.log (3 / 2) ≤ 13 / 32 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 32) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    have hgt : (3 / 2 : ℝ) ≤ Real.exp (13 / 32) := by norm_num at hsum; linarith
    exact (Real.log_le_iff_le_exp (by norm_num)).2 hgt
  let g : ℝ → ℝ := fun u ↦ (u - Real.log (1 + u)) / 2 - (3 / 16) * u ^ 2
  have hg0 : g 0 = 0 := by simp [g]
  have hg_half : 0 ≤ g (1 / 2) := by
    dsimp [g]
    rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
    linarith
  have hd : ∀ u ∈ Icc (0 : ℝ) (1 / 2),
      HasDerivAt g (u * (1 - 3 * u) / (8 * (1 + u))) u := fun u hu ↦ by
    have h1u : 0 < 1 + u := by linarith [hu.1]
    have hd1 : HasDerivAt (fun v : ℝ ↦ (v - Real.log (1 + v)) / 2)
        ((1 - 1 / (1 + u)) / 2) u :=
      (((hasDerivAt_id u).sub
        (((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).log h1u.ne')).div_const 2).congr_deriv
        (by simp only [Pi.add_apply, id_eq]; ring)
    have hd2 : HasDerivAt (fun v : ℝ ↦ (3 / 16) * v ^ 2) ((3 / 8) * u) u :=
      ((hasDerivAt_pow 2 u).const_mul (3 / 16 : ℝ)).congr_deriv (by push_cast; ring)
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [h1u.ne']
    ring
  suffices hnn : 0 ≤ g s by dsimp [g] at hnn; linarith
  rcases le_or_gt s (1 / 3) with hs13 | hs13
  · have hmono : MonotoneOn g (Icc 0 (1 / 3)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
        (fun u hu ↦ (hd u ⟨hu.1, hu.2.trans (by norm_num)⟩).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hd u ⟨(interior_subset hu).1,
          (interior_subset hu).2.trans (by norm_num)⟩).differentiableAt.differentiableWithinAt)
        fun u hu ↦ by
          rw [interior_Icc] at hu
          obtain ⟨hu1, hu2⟩ := hu
          rw [(hd u ⟨hu1.le, hu2.le.trans (by norm_num)⟩).deriv]
          exact div_nonneg (mul_nonneg hu1.le (by linarith)) (by linarith)
    rw [← hg0]
    exact hmono (left_mem_Icc.2 (by norm_num)) ⟨hs0, hs13⟩ hs0
  · have hanti : AntitoneOn g (Icc (1 / 3) (1 / 2)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc (1 / 3) (1 / 2))
        (fun u hu ↦ (hd u ⟨(by norm_num : (0 : ℝ) ≤ 1 / 3).trans hu.1,
          hu.2⟩).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hd u ⟨(by norm_num : (0 : ℝ) ≤ 1 / 3).trans (interior_subset hu).1,
          (interior_subset hu).2⟩).differentiableAt.differentiableWithinAt)
        fun u hu ↦ by
          rw [interior_Icc] at hu
          obtain ⟨hu1, hu2⟩ := hu
          rw [(hd u ⟨by linarith, hu2.le⟩).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by linarith)
    exact hg_half.trans (hanti ⟨hs13.le, hs1⟩ (right_mem_Icc.2 (by norm_num)) hs1)

private theorem kl_lower_rate_ge {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    (-s - Real.log (1 - s)) / 2 ≥ (3 / 16) * s ^ 2 := by
  let g : ℝ → ℝ := fun u ↦ (-u - Real.log (1 - u)) / 2 - (3 / 16) * u ^ 2
  have hg0 : g 0 = 0 := by simp [g]
  have hd : ∀ u ∈ Icc (0 : ℝ) (1 / 2),
      HasDerivAt g (u * (1 + 3 * u) / (8 * (1 - u))) u := fun u hu ↦ by
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have hd1 : HasDerivAt (fun v : ℝ ↦ (-v - Real.log (1 - v)) / 2)
        ((-1 + 1 / (1 - u)) / 2) u :=
      (((hasDerivAt_id u).neg.sub
        (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).log h1u.ne')).div_const 2).congr_deriv
        (by simp only [Pi.sub_apply, id_eq]; ring)
    have hd2 : HasDerivAt (fun v : ℝ ↦ (3 / 16) * v ^ 2) ((3 / 8) * u) u :=
      ((hasDerivAt_pow 2 u).const_mul (3 / 16 : ℝ)).congr_deriv (by push_cast; ring)
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [h1u.ne']
    ring
  have hmono : MonotoneOn g (Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ by
        rw [interior_Icc] at hu
        obtain ⟨hu0, hu2⟩ := hu
        rw [(hd u ⟨hu0.le, hu2.le⟩).deriv]
        have h1u : 0 < 1 - u := by linarith
        positivity
  have hnn : 0 ≤ g s := by
    rw [← hg0]
    exact hmono (left_mem_Icc.2 (by norm_num)) ⟨hs0, hs1⟩ hs0
  dsimp [g] at hnn
  linarith

private theorem upper_tail_chiSquaredPDFReal_le {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi ((1 + s) * (n : ℝ)), TauCeti.Probability.chiSquaredPDFReal n x ≤
      (2 * (1 + s) / s) * TauCeti.Probability.chiSquaredPDFReal n ((1 + s) * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set a : ℝ := (1 + s) * (n : ℝ)
  have ha_pos : 0 < a := mul_pos (by linarith) hn_pos
  set r : ℝ := s / (2 * (1 + s))
  have hr_pos : 0 < r := div_pos hs (by linarith)
  let fa := TauCeti.Probability.chiSquaredPDFReal n a
  have hfa_nn : 0 ≤ fa := TauCeti.Probability.chiSquaredPDFReal_nonneg hn_pos.le a
  -- Pointwise exponential majorant on `Ioi a`
  have hpt : ∀ x ∈ Ioi a,
      TauCeti.Probability.chiSquaredPDFReal n x ≤ fa * Real.exp (-r * (x - a)) := fun x hx ↦ by
    have hx_pos : 0 < x := ha_pos.trans hx
    dsimp [fa]
    rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hx_pos.le,
      TauCeti.Probability.chiSquaredPDFReal_of_nonneg ha_pos.le]
    set den : ℝ := 2 ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2)
    have hden_pos : 0 < den := mul_pos (Real.rpow_pos_of_pos two_pos _)
      (Real.Gamma_pos_of_pos (half_pos hn_pos))
    set u : ℝ := (x - a) / a
    have hu_nn : 0 ≤ u := div_nonneg (by linarith [hx.out]) ha_pos.le
    have hxa : x = a * (1 + u) := by dsimp [u]; field_simp [ha_pos.ne']; ring
    have hpow_le : (1 + u) ^ ((n : ℝ) / 2 - 1) ≤ Real.exp (((n : ℝ) / 2) * u) := by
      have h1u_pos : 0 < 1 + u := by positivity
      have hlog : Real.log (1 + u) ≤ u := by
        have := Real.add_one_le_exp u
        exact (Real.log_le_iff_le_exp h1u_pos).2 (by linarith)
      rw [Real.rpow_def_of_pos h1u_pos]
      refine Real.exp_le_exp.2 ?_
      rcases le_or_gt 0 ((n : ℝ) / 2 - 1) with hk | hk
      · calc Real.log (1 + u) * ((n : ℝ) / 2 - 1)
            ≤ u * ((n : ℝ) / 2 - 1) := mul_le_mul_of_nonneg_right hlog hk
          _ ≤ ((n : ℝ) / 2) * u := by linarith
      · have hlog_nn : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
        have hneg : Real.log (1 + u) * ((n : ℝ) / 2 - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hlog_nn hk.le
        exact hneg.trans (by positivity)
    have hexp_eq : ((n : ℝ) / 2) * u - x / 2 = -a / 2 - r * (x - a) := by
      dsimp [u, r, a]
      have h1s_ne : 1 + s ≠ 0 := by linarith
      field_simp [hn_pos.ne', h1s_ne]
      ring
    have hx_pow : x ^ ((n : ℝ) / 2 - 1) =
        a ^ ((n : ℝ) / 2 - 1) * (1 + u) ^ ((n : ℝ) / 2 - 1) := by
      rw [hxa, Real.mul_rpow ha_pos.le (by positivity)]
    calc x ^ ((n : ℝ) / 2 - 1) * Real.exp (-x / 2) / den
        = (a ^ ((n : ℝ) / 2 - 1) / den) * ((1 + u) ^ ((n : ℝ) / 2 - 1) * Real.exp (-x / 2)) := by
          rw [hx_pow]; ring
      _ ≤ (a ^ ((n : ℝ) / 2 - 1) / den) * (Real.exp (((n : ℝ) / 2) * u) * Real.exp (-x / 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le) (by positivity)
      _ = (a ^ ((n : ℝ) / 2 - 1) * Real.exp (-a / 2) / den) * Real.exp (-r * (x - a)) := by
          rw [← Real.exp_add, show ((n : ℝ) / 2) * u + -x / 2 = ((n : ℝ) / 2) * u - x / 2 by ring,
            hexp_eq, show -a / 2 - r * (x - a) = -a / 2 + (-r * (x - a)) by ring, Real.exp_add]
          ring
  let maj : ℝ → ℝ := fun x ↦ fa * Real.exp (-r * (x - a))
  let prim : ℝ → ℝ := fun x ↦ -(fa / r) * Real.exp (-r * (x - a))
  have hderiv : ∀ x ∈ Ioi a, HasDerivAt prim (maj x) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ -r * (y - a)) (-r) x :=
      (((hasDerivAt_id x).sub (hasDerivAt_const x a)).const_mul (-r)).congr_deriv (by ring)
    exact (hlin.exp.const_mul (-(fa / r))).congr_deriv
      (by dsimp [maj]; field_simp [hr_pos.ne'])
  have htend : Tendsto prim atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ -r * (x - a)) atTop atBot :=
      (tendsto_id.atTop_add (tendsto_const_nhds (x := -a))).const_mul_atTop_of_neg
        (neg_lt_zero.2 hr_pos) |>.congr fun x ↦ by simp only [id_eq]; ring
    simpa [prim] using (Real.tendsto_exp_atBot.comp h1).const_mul (-(fa / r))
  have hcont : ContinuousWithinAt prim (Ici a) a :=
    (Continuous.continuousAt (by fun_prop)).continuousWithinAt
  have hmaj_int : IntegrableOn maj (Ioi a) volume :=
    integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun x _ ↦ by dsimp [maj]; positivity) htend
  have hmaj_val : ∫ x in Ioi a, maj x = (2 * (1 + s) / s) * fa := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hmaj_int htend]
    dsimp [prim, r]
    rw [sub_self, mul_zero, Real.exp_zero, mul_one]
    field_simp [hs.ne', (show (1 : ℝ) + s ≠ 0 by linarith)]
    ring
  exact (setIntegral_mono_on (integrable_chiSquaredPDFReal_nat hn).integrableOn hmaj_int
    measurableSet_Ioi hpt).trans_eq hmaj_val

private theorem lower_tail_chiSquaredPDFReal_le {n : ℕ} (hn : 3 ≤ n) {s : ℝ}
    (hs1 : s < 1) (hs_gt : 2 / (n : ℝ) < s) :
    ∫ x in Iic ((1 - s) * (n : ℝ)), TauCeti.Probability.chiSquaredPDFReal n x ≤
      (2 * (1 - s) / (s - 2 / (n : ℝ))) *
        TauCeti.Probability.chiSquaredPDFReal n ((1 - s) * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_half_gt1 : 0 < (n : ℝ) / 2 - 1 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.2 hn
    linarith
  set b : ℝ := (1 - s) * (n : ℝ)
  have hb_pos : 0 < b := mul_pos (by linarith) hn_pos
  set r : ℝ := (s - 2 / (n : ℝ)) / (2 * (1 - s))
  have hr_pos : 0 < r := div_pos (by linarith) (by linarith)
  let fb := TauCeti.Probability.chiSquaredPDFReal n b
  -- Restrict `Iic b` to `Ioc 0 b` since `chiSquaredPDFReal n x = 0` for `x ≤ 0` (`n ≥ 3`)
  have hIic_eq : ∫ x in Iic b, TauCeti.Probability.chiSquaredPDFReal n x =
      ∫ x in Ioc 0 b, TauCeti.Probability.chiSquaredPDFReal n x := by
    have hsplit : Iic b = Iic 0 ∪ Ioc 0 b := (Iic_union_Ioc_eq_Iic hb_pos.le).symm
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 b) :=
      Set.disjoint_left.2 fun x hx1 hx2 ↦ by linarith [mem_Iic.1 hx1, hx2.1]
    have hint := integrable_chiSquaredPDFReal_nat (by omega : 1 ≤ n)
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn]
    have hzero : ∫ x in Iic (0 : ℝ), TauCeti.Probability.chiSquaredPDFReal n x = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rcases (mem_Iic.1 hx).eq_or_lt with rfl | hx_neg
      · rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg le_rfl,
          Real.zero_rpow hn_half_gt1.ne', zero_mul, zero_div]
      · exact TauCeti.Probability.chiSquaredPDFReal_of_neg hx_neg
    rw [hzero, zero_add]
  rw [hIic_eq]
  -- Pointwise majorant `fb * exp(-r * (b - x))` on `Ioc 0 b`
  have hpt : ∀ x ∈ Ioc 0 b,
      TauCeti.Probability.chiSquaredPDFReal n x ≤ fb * Real.exp (-r * (b - x)) := fun x hx ↦ by
    dsimp [fb]
    rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hx.1.le,
      TauCeti.Probability.chiSquaredPDFReal_of_nonneg hb_pos.le]
    set den : ℝ := 2 ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2)
    have hden_pos : 0 < den := mul_pos (Real.rpow_pos_of_pos two_pos _)
      (Real.Gamma_pos_of_pos (half_pos hn_pos))
    set u : ℝ := (b - x) / b
    have hu_lt1 : u < 1 := by
      dsimp [u]
      rw [div_lt_one hb_pos]
      linarith [hx.1]
    have hxb : x = b * (1 - u) := by dsimp [u]; field_simp [hb_pos.ne']; ring
    have hpow_le : (1 - u) ^ ((n : ℝ) / 2 - 1) ≤ Real.exp (-(((n : ℝ) / 2 - 1) * u)) := by
      have h1u_pos : 0 < 1 - u := by linarith
      have hlog : Real.log (1 - u) ≤ -u :=
        (Real.log_le_iff_le_exp h1u_pos).2 (by linarith [Real.add_one_le_exp (-u)])
      rw [Real.rpow_def_of_pos h1u_pos]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hlog hn_half_gt1.le
      linarith
    have hexp_eq : -(((n : ℝ) / 2 - 1) * u) - x / 2 = -b / 2 - r * (b - x) := by
      dsimp [u, r, b]
      have h1s_ne : 1 - s ≠ 0 := by linarith
      field_simp [hn_pos.ne', h1s_ne]
      ring
    have hx_pow : x ^ ((n : ℝ) / 2 - 1) =
        b ^ ((n : ℝ) / 2 - 1) * (1 - u) ^ ((n : ℝ) / 2 - 1) := by
      rw [hxb, Real.mul_rpow hb_pos.le (by linarith)]
    calc x ^ ((n : ℝ) / 2 - 1) * Real.exp (-x / 2) / den
        = (b ^ ((n : ℝ) / 2 - 1) / den) * ((1 - u) ^ ((n : ℝ) / 2 - 1) * Real.exp (-x / 2)) := by
          rw [hx_pow]; ring
      _ ≤ (b ^ ((n : ℝ) / 2 - 1) / den) *
            (Real.exp (-(((n : ℝ) / 2 - 1) * u)) * Real.exp (-x / 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le) (by positivity)
      _ = (b ^ ((n : ℝ) / 2 - 1) * Real.exp (-b / 2) / den) * Real.exp (-r * (b - x)) := by
          rw [← Real.exp_add, show -(((n : ℝ) / 2 - 1) * u) + -x / 2 =
            -(((n : ℝ) / 2 - 1) * u) - x / 2 by ring, hexp_eq,
            show -b / 2 - r * (b - x) = -b / 2 + (-r * (b - x)) by ring, Real.exp_add]
          ring
  let maj : ℝ → ℝ := fun x ↦ fb * Real.exp (-r * (b - x))
  have hmaj_int : IntegrableOn maj (Ioc 0 b) volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmaj_ub : ∫ x in Ioc 0 b, maj x ≤ (2 * (1 - s) / (s - 2 / (n : ℝ))) * fb := by
    rw [← intervalIntegral.integral_of_le hb_pos.le]
    have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (fb / r) * Real.exp (-r * (b - y))) (maj x) x :=
      fun x ↦ by
        have hlin : HasDerivAt (fun y : ℝ ↦ -r * (b - y)) r x :=
          (((hasDerivAt_const x b).sub (hasDerivAt_id x)).const_mul (-r)).congr_deriv (by ring)
        exact (hlin.exp.const_mul (fb / r)).congr_deriv
          (by dsimp [maj]; field_simp [hr_pos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      ((Continuous.intervalIntegrable (by fun_prop) 0 b)), sub_self, mul_zero, Real.exp_zero,
      mul_one]
    have hfb_nn : 0 ≤ fb := TauCeti.Probability.chiSquaredPDFReal_nonneg hn_pos.le b
    have hsub_nn : 0 ≤ fb / r * Real.exp (-r * (b - 0)) := by positivity
    have hdiv_eq : fb / r = (2 * (1 - s) / (s - 2 / (n : ℝ))) * fb := by
      dsimp [r]
      field_simp [(show s - 2 / (n : ℝ) ≠ 0 by linarith), (show (1 : ℝ) - s ≠ 0 by linarith)]
    linarith
  exact (setIntegral_mono_on
    (integrable_chiSquaredPDFReal_nat (by omega : 1 ≤ n)).integrableOn hmaj_int
    measurableSet_Ioc hpt).trans hmaj_ub

private theorem tailChi_half_le_of_ge_nine {n : ℕ} (hn : 9 ≤ n) :
    tailChi n (1 / 2) ≤ Real.exp (-(3 / 16) * (n : ℝ) * (1 / 2) ^ 2) := by
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn9 : (9 : ℝ) ≤ n := Nat.cast_le.2 hn
  rw [tailChi_eq_tails (by omega) (by norm_num)]
  have hup := upper_tail_chiSquaredPDFReal_le (n := n) (by omega) (s := 1 / 2) (by norm_num)
  have hlo := lower_tail_chiSquaredPDFReal_le hn3 (s := 1 / 2) (by norm_num)
    (by rw [div_lt_div_iff₀ hn_pos (by norm_num)]; linarith)
  have hst_p := chiSquaredPDFReal_le_stirling hn3 (c := 1 + (1 / 2 : ℝ)) (by norm_num)
  have hst_m := chiSquaredPDFReal_le_stirling hn3 (c := 1 - (1 / 2 : ℝ)) (by norm_num)
  -- Rate bounds at `s = 1 / 2`
  have hr_p : ((1 + (1 / 2 : ℝ)) * Real.exp (1 - (1 + (1 / 2 : ℝ)))) ^ ((n : ℝ) / 2) ≤
      Real.exp (-(3 / 16) * (n : ℝ) * (1 / 2) ^ 2) := by
    have h15 : (0 : ℝ) < (1 + (1 / 2 : ℝ)) * Real.exp (1 - (1 + (1 / 2 : ℝ))) := by positivity
    rw [Real.rpow_def_of_pos h15, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    refine Real.exp_le_exp.2 ?_
    have hkl := kl_upper_rate_ge (s := 1 / 2) (by norm_num) le_rfl
    have := mul_le_mul_of_nonneg_right hkl hn_pos.le
    linarith
  -- Improved lower-tail base at `s = 1 / 2`: `(1/2 * exp(1/2)) ≤ (132 / 145) * exp(-3 / 32)`
  have hr_m : ((1 - (1 / 2 : ℝ)) * Real.exp (1 - (1 - (1 / 2 : ℝ)))) ^ ((n : ℝ) / 2) ≤
      (132 / 145 : ℝ) ^ (4 : ℕ) * Real.exp (-(3 / 16) * (n : ℝ) * (1 / 2) ^ 2) := by
    have hexp_half : Real.exp (1 / 2) ≤ 33 / 20 := by
      have hl : 20 / 33 ≤ Real.exp (-(1 / 2 : ℝ)) := by
        have h := exp_neg_quarter_mul_ge 2
        have heq : -((2 : ℕ) : ℝ) / 4 = -(1 / 2 : ℝ) := by norm_num
        rw [heq] at h
        exact (by norm_num : (20 / 33 : ℝ) ≤ (299 / 384) ^ 2).trans h
      rw [show (1 / 2 : ℝ) = -(-(1 / 2 : ℝ)) by ring, Real.exp_neg]
      calc (Real.exp (-(1 / 2 : ℝ)))⁻¹ ≤ (20 / 33 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hl
        _ = 33 / 20 := by norm_num
    have hbase : (1 - (1 / 2 : ℝ)) * Real.exp (1 - (1 - (1 / 2 : ℝ))) ≤
        (132 / 145) * Real.exp (-3 / 32) := by
      have he32 : 29 / 32 ≤ Real.exp (-3 / 32) := by
        linarith [Real.add_one_le_exp (-3 / 32 : ℝ)]
      have h1 : (1 - (1 / 2 : ℝ)) * Real.exp (1 - (1 - (1 / 2 : ℝ))) ≤ 33 / 40 := by
        rw [show (1 : ℝ) - (1 - 1 / 2) = 1 / 2 by norm_num]; linarith
      calc (1 - (1 / 2 : ℝ)) * Real.exp (1 - (1 - (1 / 2 : ℝ)))
          ≤ 33 / 40 := h1
        _ = (132 / 145) * (29 / 32) := by norm_num
        _ ≤ (132 / 145) * Real.exp (-3 / 32) :=
            mul_le_mul_of_nonneg_left he32 (by norm_num)
    calc ((1 - (1 / 2 : ℝ)) * Real.exp (1 - (1 - (1 / 2 : ℝ)))) ^ ((n : ℝ) / 2)
        ≤ ((132 / 145) * Real.exp (-3 / 32)) ^ ((n : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hbase (by positivity)
      _ = (132 / 145 : ℝ) ^ ((n : ℝ) / 2) * (Real.exp (-3 / 32)) ^ ((n : ℝ) / 2) :=
          Real.mul_rpow (by norm_num) (Real.exp_pos _).le
      _ ≤ (132 / 145 : ℝ) ^ (4 : ℝ) * (Real.exp (-3 / 32)) ^ ((n : ℝ) / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _ = (132 / 145 : ℝ) ^ (4 : ℕ) * Real.exp (-(3 / 16) * (n : ℝ) * (1 / 2) ^ 2) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← Real.exp_mul]
          congr 2; ring
  set sqn := √(π * ((n : ℝ) - 1))
  have hsqn_pos : 0 < sqn := Real.sqrt_pos.2 (mul_pos pi_pos (by linarith))
  have hsqn_ge : √24 ≤ sqn := Real.sqrt_le_sqrt (by nlinarith [three_lt_pi])
  set E := Real.exp (-(3 / 16) * (n : ℝ) * (1 / 2) ^ 2)
  have hup_tot : ∫ x in Ioi ((1 + (1 / 2 : ℝ)) * (n : ℝ)),
      TauCeti.Probability.chiSquaredPDFReal n x ≤ (2 / sqn) * E := by
    calc ∫ x in Ioi ((1 + (1 / 2 : ℝ)) * (n : ℝ)), TauCeti.Probability.chiSquaredPDFReal n x
        ≤ 6 * (((1 + (1 / 2 : ℝ)) * Real.exp (1 - (1 + (1 / 2 : ℝ)))) ^ ((n : ℝ) / 2) /
            (2 * (1 + (1 / 2 : ℝ)) * sqn)) := by
          have : 2 * (1 + (1 / 2 : ℝ)) / (1 / 2) = 6 := by norm_num
          rw [this] at hup
          exact hup.trans (mul_le_mul_of_nonneg_left hst_p (by norm_num))
      _ ≤ 6 * (E / (3 * sqn)) := by
          rw [show (2 : ℝ) * (1 + 1 / 2) * sqn = 3 * sqn by ring]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr_p (by positivity))
            (by norm_num)
      _ = (2 / sqn) * E := by ring
  have hlo_tot : ∫ x in Iic ((1 - (1 / 2 : ℝ)) * (n : ℝ)),
      TauCeti.Probability.chiSquaredPDFReal n x ≤
        ((18 / 5) * (132 / 145 : ℝ) ^ (4 : ℕ) / sqn) * E := by
    have hfac_le : 2 * (1 - (1 / 2 : ℝ)) / ((1 / 2 : ℝ) - 2 / (n : ℝ)) ≤ 18 / 5 := by
      have hden_pos : 0 < (1 / 2 : ℝ) - 2 / (n : ℝ) := by
        rw [sub_pos, div_lt_div_iff₀ hn_pos (by norm_num)]; linarith
      rw [div_le_iff₀ hden_pos]
      have h2n : 2 / (n : ℝ) ≤ 2 / 9 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn9
      linarith
    calc ∫ x in Iic ((1 - (1 / 2 : ℝ)) * (n : ℝ)), TauCeti.Probability.chiSquaredPDFReal n x
        ≤ (18 / 5) * TauCeti.Probability.chiSquaredPDFReal n ((1 - (1 / 2 : ℝ)) * (n : ℝ)) :=
          hlo.trans (mul_le_mul_of_nonneg_right hfac_le
            (TauCeti.Probability.chiSquaredPDFReal_nonneg hn_pos.le _))
      _ ≤ (18 / 5) * (((132 / 145 : ℝ) ^ (4 : ℕ) * E) / (1 * sqn)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have h1 : 2 * (1 - (1 / 2 : ℝ)) * sqn = 1 * sqn := by ring
          exact hst_m.trans (by rw [h1]; exact div_le_div_of_nonneg_right hr_m (by positivity))
      _ = ((18 / 5) * (132 / 145 : ℝ) ^ (4 : ℕ) / sqn) * E := by ring
  have hcoef_le1 : 2 / sqn + (18 / 5) * (132 / 145 : ℝ) ^ (4 : ℕ) / sqn ≤ 1 := by
    rw [← add_div, div_le_one hsqn_pos]
    have hnum_le : 2 + (18 / 5) * (132 / 145 : ℝ) ^ (4 : ℕ) ≤ √24 :=
      Real.le_sqrt_of_sq_le (by norm_num)
    exact hnum_le.trans hsqn_ge
  calc (∫ x in Iic ((1 - (1 / 2 : ℝ)) * (n : ℝ)), TauCeti.Probability.chiSquaredPDFReal n x) +
        ∫ x in Ioi ((1 + (1 / 2 : ℝ)) * (n : ℝ)), TauCeti.Probability.chiSquaredPDFReal n x
      ≤ (2 / sqn + (18 / 5) * (132 / 145 : ℝ) ^ (4 : ℕ) / sqn) * E := by linarith
    _ ≤ 1 * E := mul_le_mul_of_nonneg_right hcoef_le1 (Real.exp_pos _).le
    _ = E := one_mul E

private theorem tailChi_le_of_ge_twentyfive_and_ge_third {n : ℕ} (hn : 25 ≤ n)
    {s : ℝ} (hs_lo : 1 / 3 ≤ s) (hs_hi : s ≤ 1 / 2) :
    tailChi n s ≤ Real.exp (-(3 / 16) * (n : ℝ) * s ^ 2) := by
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn25 : (25 : ℝ) ≤ n := Nat.cast_le.2 hn
  have hs0 : 0 < s := by linarith
  rw [tailChi_eq_tails (by omega) hs0.le]
  have hup := upper_tail_chiSquaredPDFReal_le (n := n) (by omega) hs0
  have hlo := lower_tail_chiSquaredPDFReal_le hn3 (show s < 1 by linarith)
    (by have : 2 / (n : ℝ) ≤ 2 / 25 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn25
        linarith)
  have hst_p := chiSquaredPDFReal_le_stirling hn3 (c := 1 + s) (by linarith)
  have hst_m := chiSquaredPDFReal_le_stirling hn3 (c := 1 - s) (by linarith)
  set E := Real.exp (-(3 / 16) * (n : ℝ) * s ^ 2)
  set sqn := √(π * ((n : ℝ) - 1))
  have hsqn_pos : 0 < sqn := Real.sqrt_pos.2 (mul_pos pi_pos (by linarith))
  have hsqn_ge : (7 : ℝ) ≤ sqn := Real.le_sqrt_of_sq_le (by nlinarith [three_lt_pi])
  have hr_p : ((1 + s) * Real.exp (1 - (1 + s))) ^ ((n : ℝ) / 2) ≤ E := by
    have hpos : 0 < (1 + s) * Real.exp (1 - (1 + s)) := by positivity
    rw [Real.rpow_def_of_pos hpos, Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
    refine Real.exp_le_exp.2 ?_
    have hkl := kl_upper_rate_ge hs0.le hs_hi
    have := mul_le_mul_of_nonneg_right hkl hn_pos.le
    linarith
  have hr_m : ((1 - s) * Real.exp (1 - (1 - s))) ^ ((n : ℝ) / 2) ≤ E := by
    have hpos : 0 < (1 - s) * Real.exp (1 - (1 - s)) := mul_pos (by linarith) (Real.exp_pos _)
    rw [Real.rpow_def_of_pos hpos, Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
    refine Real.exp_le_exp.2 ?_
    have hkl := kl_lower_rate_ge hs0.le hs_hi
    have := mul_le_mul_of_nonneg_right hkl hn_pos.le
    linarith
  have hup_tot : ∫ x in Ioi ((1 + s) * (n : ℝ)), TauCeti.Probability.chiSquaredPDFReal n x ≤
      (3 / sqn) * E := by
    calc ∫ x in Ioi ((1 + s) * (n : ℝ)), TauCeti.Probability.chiSquaredPDFReal n x
        ≤ (2 * (1 + s) / s) * (E / (2 * (1 + s) * sqn)) :=
          hup.trans (mul_le_mul_of_nonneg_left
            (hst_p.trans (div_le_div_of_nonneg_right hr_p (by positivity))) (by positivity))
      _ = (1 / (s * sqn)) * E := by
          field_simp [(show (1 : ℝ) + s ≠ 0 by linarith), hs0.ne', hsqn_pos.ne']
      _ ≤ (3 / sqn) * E := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          rw [div_le_div_iff₀ (mul_pos hs0 hsqn_pos) hsqn_pos]
          nlinarith
  have hlo_tot : ∫ x in Iic ((1 - s) * (n : ℝ)), TauCeti.Probability.chiSquaredPDFReal n x ≤
      (4 / sqn) * E := by
    have h1s_pos : 0 < 1 - s := by linarith
    have hdiff_ge : (1 / 4 : ℝ) ≤ s - 2 / (n : ℝ) := by
      have : 2 / (n : ℝ) ≤ 2 / 25 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn25
      linarith
    have hdiff_pos : 0 < s - 2 / (n : ℝ) := by linarith
    calc ∫ x in Iic ((1 - s) * (n : ℝ)), TauCeti.Probability.chiSquaredPDFReal n x
        ≤ (2 * (1 - s) / (s - 2 / (n : ℝ))) * (E / (2 * (1 - s) * sqn)) :=
          hlo.trans (mul_le_mul_of_nonneg_left
            (hst_m.trans (div_le_div_of_nonneg_right hr_m (by positivity))) (by positivity))
      _ = (1 / ((s - 2 / (n : ℝ)) * sqn)) * E := by
          field_simp [(show (1 : ℝ) - s ≠ 0 by linarith), hdiff_pos.ne', hsqn_pos.ne']
      _ ≤ (4 / sqn) * E := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          rw [div_le_div_iff₀ (mul_pos hdiff_pos hsqn_pos) hsqn_pos]
          nlinarith
  have h7 : 3 / sqn + 4 / sqn ≤ 1 := by
    rw [← add_div, div_le_one hsqn_pos]
    linarith
  calc (∫ x in Iic ((1 - s) * (n : ℝ)), TauCeti.Probability.chiSquaredPDFReal n x) +
        ∫ x in Ioi ((1 + s) * (n : ℝ)), TauCeti.Probability.chiSquaredPDFReal n x
      ≤ (3 / sqn + 4 / sqn) * E := by linarith
    _ ≤ 1 * E := mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
    _ = E := one_mul E

/-! ### Headline Lemma 34 (`lem:johnstone`, `sections/two-sided-nonadaptive.tex:97-101`) -/

/-- **Lemma 34 (`lem:johnstone`, `two-sided-nonadaptive.tex:97-101`)**:
for every $n \ge 1$ and $0 \le t < 1/2$, a chi-squared random variable
$\boldsymbol{x} \sim \chi^2(n)$ satisfies
$\Pr_{\boldsymbol{x} \sim \chi^2(n)}[|\boldsymbol{x} - n| \ge t n] \le e^{-(3/16) n t^2}$. -/
theorem chiSquared_johnstone_tail {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    (TauCeti.Probability.chiSquaredMeasure n).real
      {x : ℝ | t * (n : ℝ) ≤ |x - (n : ℝ)|} ≤
      Real.exp (-(3 / 16) * (n : ℝ) * t ^ 2) := by
  rw [chiSquared_tail_eq_tailChi hn ht0]
  rcases le_or_gt n 24 with hn24 | hn25
  · -- `1 ≤ n ≤ 24`: `johnstoneRatio n` is `AntitoneOn (Ioc 0 (1 / 2))`!
    have hanti : AntitoneOn (johnstoneRatio n) (Ioc 0 (1 / 2)) := by
      refine antitoneOn_johnstoneRatio hn le_rfl fun s hs ↦ ?_
      have hn_le : (n : ℝ) ≤ 24 := Nat.cast_le.2 hn24
      rcases le_or_gt (3 * s - 1) 0 with hneg | hpos
      · have h1 : (n : ℝ) * s ^ 2 * (3 * s - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
        linarith [hs.1]
      · have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith [hs.1, hs.2]
        have h3s : 3 * s - 1 ≤ 1 / 2 := by linarith [hs.2]
        have hprod : (n : ℝ) * s ^ 2 * (3 * s - 1) ≤ 24 * (1 / 4) * (1 / 2) := by
          calc (n : ℝ) * s ^ 2 * (3 * s - 1)
              ≤ 24 * (1 / 4) * (3 * s - 1) := by
                refine mul_le_mul_of_nonneg_right ?_ hpos.le
                exact mul_le_mul hn_le hs2 (sq_nonneg s) (by norm_num)
            _ ≤ 24 * (1 / 4) * (1 / 2) := mul_le_mul_of_nonneg_left h3s (by norm_num)
        linarith [hs.1]
    rcases le_or_gt n 8 with hn8 | hn9
    · exact tailChi_le_exp_of_antitoneOn hn (by norm_num) le_rfl hanti
        (Or.inl (johnstoneRatio_half_ge_of_le_eight hn hn8)) ht0 ht1.le
    · exact tailChi_le_exp_of_antitoneOn hn (by norm_num) le_rfl hanti
        (Or.inr (tailChi_half_le_of_ge_nine (by omega))) ht0 ht1.le
  · -- `n ≥ 25`: split at `t ≤ 1 / 3` vs `1 / 3 < t < 1 / 2`!
    rcases le_or_gt t (1 / 3) with ht13 | ht13
    · have hanti13 : AntitoneOn (johnstoneRatio n) (Ioc 0 (1 / 3)) := by
        refine antitoneOn_johnstoneRatio hn (by norm_num) fun s hs ↦ ?_
        have h1 : (n : ℝ) * s ^ 2 * (3 * s - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hs.2])
        linarith [hs.1]
      exact tailChi_le_exp_of_antitoneOn hn (by norm_num) (by norm_num) hanti13
        (Or.inr (tailChi_le_of_ge_twentyfive_and_ge_third (by omega) le_rfl (by norm_num)))
        ht0 ht13
    · exact tailChi_le_of_ge_twentyfive_and_ge_third (by omega) ht13.le ht1.le

/-- **Lemma 34 in Gaussian coordinates (`lem:johnstone`)**: for $\boldsymbol{g} \sim N(0, I_n)$
($n \ge 1$) and $0 \le t < 1/2$,
$\Pr_{\boldsymbol{g} \sim N(0, I_n)}\bigl[|\|\boldsymbol{g}\|^2 - n| \ge t n\bigr] \le
e^{-(3/16) n t^2}$. -/
theorem chiSquared_johnstone_norm_sq_tail {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    (gaussianMeasure n).real {x : Euc n | t * (n : ℝ) ≤ |‖x‖ ^ 2 - (n : ℝ)|} ≤
      Real.exp (-(3 / 16) * (n : ℝ) * t ^ 2) := by
  have hlaw : (gaussianMeasure n).map (fun x : Euc n ↦ ‖x‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure n := by
    rw [gaussianMeasure_eq_stdGaussian, TauCeti.Probability.stdGaussian_map_norm_sq,
      finrank_euclideanSpace_fin]
  have hm : MeasurableSet {r : ℝ | t * (n : ℝ) ≤ |r - (n : ℝ)|} :=
    measurableSet_le measurable_const (by fun_prop)
  have hpre : {x : Euc n | t * (n : ℝ) ≤ |‖x‖ ^ 2 - (n : ℝ)|} =
      (fun x : Euc n ↦ ‖x‖ ^ 2) ⁻¹' {r : ℝ | t * (n : ℝ) ≤ |r - (n : ℝ)|} := rfl
  rw [hpre, ← map_measureReal_apply (by fun_prop) hm, hlaw]
  exact chiSquared_johnstone_tail hn ht0 ht1

end Papers.arxiv_2410_17958

