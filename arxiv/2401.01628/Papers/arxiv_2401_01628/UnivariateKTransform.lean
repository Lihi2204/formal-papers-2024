module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Chakroborty, Ram Iyer, A. Alexandre
   Trindade, "On the use of the M-quantiles for outlier detection in multivariate data",
   arXiv:2401.01628, https://arxiv.org/abs/2401.01628. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01628.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Univariate K-Function and Second-Derivative Identity

Formalizes Lemma 3.5 (`\label{Lemma 4}`, eq. `\ref{eqn: Lemma 4.2}`) of Sajal Chakroborty, Ram
Iyer, and A. Alexandre Trindade, *On the use of the M-quantiles for outlier detection in
multivariate data* (`arXiv:2401.01628`), together with the continuous-density remark at the end of
its proof and the isometric identification with the `d = 1` case of `kFunction`.

## Main declarations

- `Papers.arxiv_2401_01628.kFunction1D`: univariate (`d = 1`) K-function
  `f_μ(s) = ∫ x, (|s - x| - |x|) ρ(x) dx` on `ℝ`.
- `Papers.arxiv_2401_01628.isBoundedPdf_one_of_real`,
  `Papers.arxiv_2401_01628.kFunction1D_eq_kFunction`: canonical identification between univariate
  bounded PDFs on `ℝ` and `IsBoundedPdf 1` / `kFunction` on `EuclideanSpace ℝ (Fin 1)`.
- `Papers.arxiv_2401_01628.hasDerivAt_kFunction1D`, `Papers.arxiv_2401_01628.deriv_kFunction1D`:
  everywhere differentiability of `kFunction1D ρ` with derivative
  `f_μ'(s) = ∫_{(-∞, s]} ρ - ∫_{(s, ∞)} ρ = 2 ∫_{(-∞, s]} ρ - 1`.
- `Papers.arxiv_2401_01628.ae_hasDerivAt_deriv_kFunction1D`,
  `Papers.arxiv_2401_01628.ae_deriv_deriv_kFunction1D`: almost-everywhere second-derivative
  identity `f_μ''(s) = 2 ρ(s)` via the Lebesgue Differentiation Theorem.
- `Papers.arxiv_2401_01628.hasDerivAt_deriv_kFunction1D_of_continuousAt`,
  `Papers.arxiv_2401_01628.deriv_deriv_kFunction1D_of_continuousAt`: pointwise second-derivative
  identity `f_μ''(s) = 2 ρ(s)` at any point of continuity of `ρ`.

## Source correspondence

- `Main.tex` (`arXiv:2401.01628`), Section 3 (`\label{Lemma 4}`,
  eq. `\ref{eqn: Lemma 4.2}`, lines 636–650) and Section 7 (`Proof of Lemma \ref{Lemma 4}`,
  eq. `\ref{eq:lemma3_4 conclusion}`, lines 1159–1203).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_01628

open MeasureTheory Metric Set Filter
open scoped Topology

/-- The univariate (`d = 1`) K-function `f_μ(s) = ∫ x, (|s - x| - |x|) * ρ(x) dx` on `ℝ` for a
density `ρ : ℝ → ℝ`. -/
noncomputable def kFunction1D (ρ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x : ℝ, (|s - x| - |x|) * ρ x

/-- Definitional unfolding lemma for `kFunction1D`. -/
theorem kFunction1D_def (ρ : ℝ → ℝ) (s : ℝ) :
    kFunction1D ρ s = ∫ x : ℝ, (|s - x| - |x|) * ρ x := by
  rfl

/-- The univariate K-function vanishes at `s = 0`. -/
@[simp]
theorem kFunction1D_zero (ρ : ℝ → ℝ) : kFunction1D ρ 0 = 0 := by
  simp [kFunction1D_def]

/-! ### Isometric bridge between `ℝ` and `EuclideanSpace ℝ (Fin 1)` -/

private noncomputable def finOneIsometry : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := EuclideanSpace.single 0 t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext i
    fin_cases i
    simp
  right_inv t := by simp
  norm_map' x := by
    change |x 0| = ‖x‖
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private lemma finOneIsometry_measurePreserving :
    MeasurePreserving finOneIsometry volume volume :=
  finOneIsometry.measurePreserving

/-- A univariate bounded probability density on `ℝ` induces an `IsBoundedPdf 1` on
`EuclideanSpace ℝ (Fin 1)` via coordinate `0`. -/
theorem isBoundedPdf_one_of_real {ρ : ℝ → ℝ} (hmeas : AEStronglyMeasurable ρ volume)
    (hnonneg : ∀ᵐ x, 0 ≤ ρ x) (hbdd : ∃ M, 0 ≤ M ∧ ∀ᵐ x, ρ x ≤ M) (hint : ∫ x, ρ x = 1) :
    IsBoundedPdf 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ ρ (x 0)) where
  aestronglyMeasurable :=
    (finOneIsometry_measurePreserving.aestronglyMeasurable_comp_iff
      finOneIsometry.toHomeomorph.measurableEmbedding).mpr hmeas
  nonneg := finOneIsometry_measurePreserving.quasiMeasurePreserving.ae hnonneg
  bdd := by
    rcases hbdd with ⟨M, hM0, hM⟩
    exact ⟨M, hM0, finOneIsometry_measurePreserving.quasiMeasurePreserving.ae hM⟩
  integral_eq_one := by
    change ∫ x, ρ (finOneIsometry x) = 1
    rw [finOneIsometry_measurePreserving.integral_comp
      finOneIsometry.toHomeomorph.measurableEmbedding ρ, hint]

/-- The univariate K-function `kFunction1D ρ s` agrees with the `d = 1` general K-function
`kFunction` applied to `pdfMeasure 1 (fun x ↦ ρ (x 0))` at `EuclideanSpace.single 0 s`. -/
theorem kFunction1D_eq_kFunction {ρ : ℝ → ℝ} (hmeas : AEStronglyMeasurable ρ volume)
    (hnonneg : ∀ᵐ x, 0 ≤ ρ x) (hbdd : ∃ M, 0 ≤ M ∧ ∀ᵐ x, ρ x ≤ M) (hint : ∫ x, ρ x = 1)
    (s : ℝ) :
    kFunction1D ρ s =
      kFunction (pdfMeasure 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ ρ (x 0)))
        (EuclideanSpace.single 0 s) := by
  have hpdf : IsBoundedPdf 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ ρ (x 0)) :=
    isBoundedPdf_one_of_real hmeas hnonneg hbdd hint
  rw [kFunction_def, hpdf.integral_pdfMeasure, kFunction1D_def]
  have hcomp :
      (fun x : EuclideanSpace ℝ (Fin 1) ↦
        ρ (x 0) • (‖x - EuclideanSpace.single 0 s‖ - ‖x‖)) =
      fun x : EuclideanSpace ℝ (Fin 1) ↦
        (|s - finOneIsometry x| - |finOneIsometry x|) * ρ (finOneIsometry x) := by
    ext x
    have h1 : ‖x - EuclideanSpace.single 0 s‖ = |s - x 0| := by
      rw [norm_sub_rev, ← finOneIsometry.norm_map]
      change |s - x 0| = |(EuclideanSpace.single (0 : Fin 1) s - x) 0|
      simp
    have h2 : ‖x‖ = |x 0| := by
      rw [← finOneIsometry.norm_map]
      rfl
    change ρ (x 0) • (‖x - EuclideanSpace.single 0 s‖ - ‖x‖) = (|s - x 0| - |x 0|) * ρ (x 0)
    rw [h1, h2, smul_eq_mul, mul_comm]
  rw [hcomp, finOneIsometry_measurePreserving.integral_comp
    finOneIsometry.toHomeomorph.measurableEmbedding (fun t : ℝ ↦ (|s - t| - |t|) * ρ t)]

/-! ### Integrability and difference-quotient identities for `kFunction1D` -/

private lemma integrable_of_integral_eq_one {ρ : ℝ → ℝ} (hint : ∫ x, ρ x = 1) :
    Integrable ρ volume := by
  by_contra hnot
  have hzero : ∫ x, ρ x = 0 := integral_undef hnot
  linarith

private lemma integrable_kFunction1D_integrand {ρ : ℝ → ℝ} (hint : ∫ x, ρ x = 1) (s : ℝ) :
    Integrable (fun x : ℝ ↦ (|s - x| - |x|) * ρ x) volume := by
  have hρ := integrable_of_integral_eq_one hint
  refine Integrable.mono' (hρ.norm.const_mul |s|) ?_ (ae_of_all _ fun x ↦ ?_)
  · exact (((continuous_const.sub continuous_id).abs.sub continuous_abs).aestronglyMeasurable.mul
      hρ.aestronglyMeasurable)
  · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_le]
    have htri1 : |s - x| ≤ |s| + |x| := by
      simpa [sub_eq_add_neg] using abs_add_le s (-x)
    have htri2 : |x| ≤ |s| + |s - x| := by
      calc
        |x| = |s + (x - s)| := by ring_nf
        _ ≤ |s| + |x - s| := abs_add_le s (x - s)
        _ = |s| + |s - x| := by rw [abs_sub_comm]
    constructor <;> linarith

private lemma integrableOn_sub_mul_Ioc {ρ : ℝ → ℝ} (hint : ∫ x, ρ x = 1) {a b c : ℝ}
    (hc : c ∈ Set.Icc a b) :
    IntegrableOn (fun x : ℝ ↦ (c - x) * ρ x) (Set.Ioc a b) volume := by
  have hρ := integrable_of_integral_eq_one hint
  refine Integrable.mono' (hρ.integrableOn.norm.const_mul (b - a)) ?_ ?_
  · exact ((continuous_const.sub continuous_id).aestronglyMeasurable.mul
      hρ.aestronglyMeasurable.restrict)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [hc.1, hc.2, hx.1, hx.2]

private lemma integrableOn_sub_right_mul_Ioc {ρ : ℝ → ℝ} (hint : ∫ x, ρ x = 1) {a b c : ℝ}
    (hc : c ∈ Set.Icc a b) :
    IntegrableOn (fun x : ℝ ↦ (x - c) * ρ x) (Set.Ioc a b) volume := by
  have hneg := (integrableOn_sub_mul_Ioc hint hc).neg
  refine hneg.congr_fun (fun x _ ↦ ?_) measurableSet_Ioc
  simp only [Pi.neg_apply]
  ring

private lemma kFunction1D_sub_eq_integral {ρ : ℝ → ℝ} (hint : ∫ x, ρ x = 1) (s h : ℝ) :
    kFunction1D ρ (s + h) - kFunction1D ρ s =
      ∫ x : ℝ, (|s + h - x| - |s - x|) * ρ x := by
  rw [kFunction1D_def, kFunction1D_def,
    ← integral_sub (integrable_kFunction1D_integrand hint (s + h))
      (integrable_kFunction1D_integrand hint s)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  ring

private lemma kFunction1D_sub_eq_of_pos {ρ : ℝ → ℝ} (hint : ∫ x, ρ x = 1) (s : ℝ) {h : ℝ}
    (hh : 0 < h) :
    kFunction1D ρ (s + h) - kFunction1D ρ s =
      h * ((∫ x in Set.Iic s, ρ x) - (∫ x in Set.Ioi s, ρ x)) +
        2 * ∫ x in Set.Ioc s (s + h), (s + h - x) * ρ x := by
  have hρ := integrable_of_integral_eq_one hint
  have hdiff : Integrable (fun x : ℝ ↦ (|s + h - x| - |s - x|) * ρ x) volume := by
    have heq : (fun x : ℝ ↦ (|s + h - x| - |s - x|) * ρ x) =
        fun x ↦ ((|s + h - x| - |x|) * ρ x) - ((|s - x| - |x|) * ρ x) := by
      ext x
      ring
    rw [heq]
    exact (integrable_kFunction1D_integrand hint (s + h)).sub
      (integrable_kFunction1D_integrand hint s)
  have hsplit :
      ∫ x : ℝ, (|s + h - x| - |s - x|) * ρ x =
        (∫ x in Set.Iic s, (|s + h - x| - |s - x|) * ρ x) +
          (∫ x in Set.Ioc s (s + h), (|s + h - x| - |s - x|) * ρ x) +
          (∫ x in Set.Ioi (s + h), (|s + h - x| - |s - x|) * ρ x) := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := s + h),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hdiff.integrableOn hdiff.integrableOn,
      ← Set.Iic_union_Ioc_eq_Iic (by linarith : s ≤ s + h),
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hdiff.integrableOn hdiff.integrableOn]
  have hIic :
      ∫ x in Set.Iic s, (|s + h - x| - |s - x|) * ρ x =
        h * ∫ x in Set.Iic s, ρ x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
    rw [Set.mem_Iic] at hx
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring
  have hIoc :
      ∫ x in Set.Ioc s (s + h), (|s + h - x| - |s - x|) * ρ x =
        (-h) * (∫ x in Set.Ioc s (s + h), ρ x) +
          2 * ∫ x in Set.Ioc s (s + h), (s + h - x) * ρ x := by
    have hcongr :
        ∫ x in Set.Ioc s (s + h), (|s + h - x| - |s - x|) * ρ x =
          ∫ x in Set.Ioc s (s + h), ((-h) * ρ x + 2 * ((s + h - x) * ρ x)) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [Set.mem_Ioc] at hx
      rw [abs_of_nonneg (by linarith [hx.2]), abs_of_neg (by linarith [hx.1])]
      ring
    have hint1 : IntegrableOn (fun x : ℝ ↦ (-h) * ρ x) (Set.Ioc s (s + h)) volume :=
      hρ.integrableOn.const_mul (-h)
    have hint2 : IntegrableOn (fun x : ℝ ↦ 2 * ((s + h - x) * ρ x)) (Set.Ioc s (s + h)) volume :=
      (integrableOn_sub_mul_Ioc hint ⟨by linarith, le_rfl⟩).const_mul 2
    rw [hcongr, integral_add hint1 hint2, integral_const_mul, integral_const_mul]
  have hIoi :
      ∫ x in Set.Ioi (s + h), (|s + h - x| - |s - x|) * ρ x =
        (-h) * ∫ x in Set.Ioi (s + h), ρ x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [Set.mem_Ioi] at hx
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    ring
  have hIoi_split :
      (∫ x in Set.Ioc s (s + h), ρ x) + (∫ x in Set.Ioi (s + h), ρ x) =
        ∫ x in Set.Ioi s, ρ x := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hρ.integrableOn hρ.integrableOn, Set.Ioc_union_Ioi_eq_Ioi (by linarith : s ≤ s + h)]
  calc
    kFunction1D ρ (s + h) - kFunction1D ρ s
      = (h * ∫ x in Set.Iic s, ρ x) +
          ((-h) * (∫ x in Set.Ioc s (s + h), ρ x) +
            2 * ∫ x in Set.Ioc s (s + h), (s + h - x) * ρ x) +
          (-h) * ∫ x in Set.Ioi (s + h), ρ x := by
        rw [kFunction1D_sub_eq_integral hint, hsplit, hIic, hIoc, hIoi]
    _ = h * (∫ x in Set.Iic s, ρ x) -
          h * ((∫ x in Set.Ioc s (s + h), ρ x) + (∫ x in Set.Ioi (s + h), ρ x)) +
          2 * ∫ x in Set.Ioc s (s + h), (s + h - x) * ρ x := by ring
    _ = h * ((∫ x in Set.Iic s, ρ x) - (∫ x in Set.Ioi s, ρ x)) +
          2 * ∫ x in Set.Ioc s (s + h), (s + h - x) * ρ x := by
        rw [hIoi_split]
        ring

private lemma kFunction1D_sub_eq_of_neg {ρ : ℝ → ℝ} (hint : ∫ x, ρ x = 1) (s : ℝ) {h : ℝ}
    (hh : h < 0) :
    kFunction1D ρ (s + h) - kFunction1D ρ s =
      h * ((∫ x in Set.Iic s, ρ x) - (∫ x in Set.Ioi s, ρ x)) +
        2 * ∫ x in Set.Ioc (s + h) s, (x - (s + h)) * ρ x := by
  have hρ := integrable_of_integral_eq_one hint
  have hdiff : Integrable (fun x : ℝ ↦ (|s + h - x| - |s - x|) * ρ x) volume := by
    have heq : (fun x : ℝ ↦ (|s + h - x| - |s - x|) * ρ x) =
        fun x ↦ ((|s + h - x| - |x|) * ρ x) - ((|s - x| - |x|) * ρ x) := by
      ext x
      ring
    rw [heq]
    exact (integrable_kFunction1D_integrand hint (s + h)).sub
      (integrable_kFunction1D_integrand hint s)
  have hsplit :
      ∫ x : ℝ, (|s + h - x| - |s - x|) * ρ x =
        (∫ x in Set.Iic (s + h), (|s + h - x| - |s - x|) * ρ x) +
          (∫ x in Set.Ioc (s + h) s, (|s + h - x| - |s - x|) * ρ x) +
          (∫ x in Set.Ioi s, (|s + h - x| - |s - x|) * ρ x) := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := s),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hdiff.integrableOn hdiff.integrableOn,
      ← Set.Iic_union_Ioc_eq_Iic (by linarith : s + h ≤ s),
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hdiff.integrableOn hdiff.integrableOn]
  have hIic :
      ∫ x in Set.Iic (s + h), (|s + h - x| - |s - x|) * ρ x =
        h * ∫ x in Set.Iic (s + h), ρ x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
    rw [Set.mem_Iic] at hx
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring
  have hIoc :
      ∫ x in Set.Ioc (s + h) s, (|s + h - x| - |s - x|) * ρ x =
        h * (∫ x in Set.Ioc (s + h) s, ρ x) +
          2 * ∫ x in Set.Ioc (s + h) s, (x - (s + h)) * ρ x := by
    have hcongr :
        ∫ x in Set.Ioc (s + h) s, (|s + h - x| - |s - x|) * ρ x =
          ∫ x in Set.Ioc (s + h) s, (h * ρ x + 2 * ((x - (s + h)) * ρ x)) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [Set.mem_Ioc] at hx
      rw [abs_of_neg (by linarith [hx.1]), abs_of_nonneg (by linarith [hx.2])]
      ring
    have hint1 : IntegrableOn (fun x : ℝ ↦ h * ρ x) (Set.Ioc (s + h) s) volume :=
      hρ.integrableOn.const_mul h
    have hint2 : IntegrableOn (fun x : ℝ ↦ 2 * ((x - (s + h)) * ρ x)) (Set.Ioc (s + h) s) volume :=
      (integrableOn_sub_right_mul_Ioc hint ⟨le_rfl, by linarith⟩).const_mul 2
    rw [hcongr, integral_add hint1 hint2, integral_const_mul, integral_const_mul]
  have hIoi :
      ∫ x in Set.Ioi s, (|s + h - x| - |s - x|) * ρ x =
        (-h) * ∫ x in Set.Ioi s, ρ x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [Set.mem_Ioi] at hx
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    ring
  have hIic_split :
      (∫ x in Set.Iic (s + h), ρ x) + (∫ x in Set.Ioc (s + h) s, ρ x) =
        ∫ x in Set.Iic s, ρ x := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hρ.integrableOn hρ.integrableOn, Set.Iic_union_Ioc_eq_Iic (by linarith : s + h ≤ s)]
  calc
    kFunction1D ρ (s + h) - kFunction1D ρ s
      = (h * ∫ x in Set.Iic (s + h), ρ x) +
          (h * (∫ x in Set.Ioc (s + h) s, ρ x) +
            2 * ∫ x in Set.Ioc (s + h) s, (x - (s + h)) * ρ x) +
          (-h) * ∫ x in Set.Ioi s, ρ x := by
        rw [kFunction1D_sub_eq_integral hint, hsplit, hIic, hIoc, hIoi]
    _ = h * ((∫ x in Set.Iic (s + h), ρ x) + (∫ x in Set.Ioc (s + h) s, ρ x)) -
          h * (∫ x in Set.Ioi s, ρ x) +
          2 * ∫ x in Set.Ioc (s + h) s, (x - (s + h)) * ρ x := by ring
    _ = h * ((∫ x in Set.Iic s, ρ x) - (∫ x in Set.Ioi s, ρ x)) +
          2 * ∫ x in Set.Ioc (s + h) s, (x - (s + h)) * ρ x := by
        rw [hIic_split]
        ring

private lemma slope_kFunction1D_sub_norm_le {ρ : ℝ → ℝ} (hnonneg : ∀ᵐ x, 0 ≤ ρ x)
    {M : ℝ} (hM : ∀ᵐ x, ρ x ≤ M) (hint : ∫ x, ρ x = 1) (s : ℝ) {h : ℝ}
    (hh : h ≠ 0) :
    ‖h⁻¹ • (kFunction1D ρ (s + h) - kFunction1D ρ s) -
        ((∫ x in Set.Iic s, ρ x) - (∫ x in Set.Ioi s, ρ x))‖ ≤
      2 * M * |h| := by
  rcases lt_trichotomy h 0 with hneg | rfl | hpos
  · have hrem :
        h⁻¹ • (kFunction1D ρ (s + h) - kFunction1D ρ s) -
          ((∫ x in Set.Iic s, ρ x) - (∫ x in Set.Ioi s, ρ x)) =
          (2 * h⁻¹) * ∫ x in Set.Ioc (s + h) s, (x - (s + h)) * ρ x := by
      rw [kFunction1D_sub_eq_of_neg hint s hneg, smul_eq_mul]
      field_simp [hh]
      ring
    have hint_bound :
        ‖∫ x in Set.Ioc (s + h) s, (x - (s + h)) * ρ x‖ ≤ ((-h) * M) * (-h) := by
      have hvol : volume.real (Set.Ioc (s + h) s) = -h := by
        rw [Real.volume_real_Ioc_of_le (by linarith)]
        ring
      calc
        ‖∫ x in Set.Ioc (s + h) s, (x - (s + h)) * ρ x‖
          ≤ ((-h) * M) * volume.real (Set.Ioc (s + h) s) := by
            refine norm_setIntegral_le_of_norm_le_const_ae' measure_Ioc_lt_top ?_
            filter_upwards [hnonneg, hM] with x hx0 hxM hxIoc
            rw [Set.mem_Ioc] at hxIoc
            have h1 : 0 ≤ x - (s + h) := by linarith [hxIoc.1]
            have h2 : x - (s + h) ≤ -h := by linarith [hxIoc.2]
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 hx0)]
            exact mul_le_mul h2 hxM hx0 (by linarith)
        _ = ((-h) * M) * (-h) := by rw [hvol]
    rw [hrem, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_inv, ← Real.norm_eq_abs]
    have hinv_nonneg : 0 ≤ 2 * |h|⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.mpr (abs_nonneg h))
    calc
      2 * |h|⁻¹ * ‖∫ x in Set.Ioc (s + h) s, (x - (s + h)) * ρ x‖
        ≤ 2 * |h|⁻¹ * (((-h) * M) * (-h)) :=
          mul_le_mul_of_nonneg_left hint_bound hinv_nonneg
      _ = 2 * (-h)⁻¹ * (((-h) * M) * (-h)) := by rw [abs_of_neg hneg]
      _ = 2 * M * (-h) := by
          have hne : -h ≠ 0 := by linarith
          field_simp [hne]
      _ = 2 * M * |h| := by rw [abs_of_neg hneg]
  · exact absurd rfl hh
  · have hrem :
        h⁻¹ • (kFunction1D ρ (s + h) - kFunction1D ρ s) -
          ((∫ x in Set.Iic s, ρ x) - (∫ x in Set.Ioi s, ρ x)) =
          (2 * h⁻¹) * ∫ x in Set.Ioc s (s + h), (s + h - x) * ρ x := by
      rw [kFunction1D_sub_eq_of_pos hint s hpos, smul_eq_mul]
      field_simp [hh]
      ring
    have hint_bound :
        ‖∫ x in Set.Ioc s (s + h), (s + h - x) * ρ x‖ ≤ (h * M) * h := by
      have hvol : volume.real (Set.Ioc s (s + h)) = h := by
        rw [Real.volume_real_Ioc_of_le (by linarith)]
        ring
      calc
        ‖∫ x in Set.Ioc s (s + h), (s + h - x) * ρ x‖
          ≤ (h * M) * volume.real (Set.Ioc s (s + h)) := by
            refine norm_setIntegral_le_of_norm_le_const_ae' measure_Ioc_lt_top ?_
            filter_upwards [hnonneg, hM] with x hx0 hxM hxIoc
            rw [Set.mem_Ioc] at hxIoc
            have h1 : 0 ≤ s + h - x := by linarith [hxIoc.2]
            have h2 : s + h - x ≤ h := by linarith [hxIoc.1]
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 hx0)]
            exact mul_le_mul h2 hxM hx0 hpos.le
        _ = (h * M) * h := by rw [hvol]
    rw [hrem, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_inv, ← Real.norm_eq_abs]
    have hinv_nonneg : 0 ≤ 2 * |h|⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.mpr (abs_nonneg h))
    calc
      2 * |h|⁻¹ * ‖∫ x in Set.Ioc s (s + h), (s + h - x) * ρ x‖
        ≤ 2 * |h|⁻¹ * ((h * M) * h) :=
          mul_le_mul_of_nonneg_left hint_bound hinv_nonneg
      _ = 2 * h⁻¹ * ((h * M) * h) := by rw [abs_of_pos hpos]
      _ = 2 * M * h := by
          field_simp [hh]
      _ = 2 * M * |h| := by rw [abs_of_pos hpos]

/-! ### First and second derivatives of `kFunction1D` (Lemma 3.5 / `\label{Lemma 4}`) -/

/-- For every `s : ℝ`, the univariate K-function `kFunction1D ρ` is differentiable at `s` with
derivative `f_μ'(s) = ∫_{(-∞, s]} ρ(x) dx - ∫_{(s, ∞)} ρ(x) dx`. -/
theorem hasDerivAt_kFunction1D {ρ : ℝ → ℝ} (hnonneg : ∀ᵐ x, 0 ≤ ρ x)
    (hbdd : ∃ M, 0 ≤ M ∧ ∀ᵐ x, ρ x ≤ M) (hint : ∫ x, ρ x = 1) (s : ℝ) :
    HasDerivAt (kFunction1D ρ) ((∫ x in Set.Iic s, ρ x) - (∫ x in Set.Ioi s, ρ x)) s := by
  rcases hbdd with ⟨M, _, hM⟩
  rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff]
  have hlim : Tendsto (fun h : ℝ ↦ 2 * M * |h|) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun h : ℝ ↦ 2 * M * |h|) :=
      continuous_const.mul continuous_abs
    have h0 : (2 * M * |(0 : ℝ)|) = 0 := by simp
    simpa [h0] using (hcont.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact slope_kFunction1D_sub_norm_le hnonneg hM hint s hh

/-- The first derivative of `kFunction1D ρ` at `s : ℝ` equals `2 F(s) - 1 = 2 ∫_{(-∞, s]} ρ - 1`. -/
theorem deriv_kFunction1D {ρ : ℝ → ℝ} (hnonneg : ∀ᵐ x, 0 ≤ ρ x)
    (hbdd : ∃ M, 0 ≤ M ∧ ∀ᵐ x, ρ x ≤ M) (hint : ∫ x, ρ x = 1) (s : ℝ) :
    deriv (kFunction1D ρ) s = 2 * (∫ x in Set.Iic s, ρ x) - 1 := by
  have hρ := integrable_of_integral_eq_one hint
  have hsum : (∫ x in Set.Iic s, ρ x) + (∫ x in Set.Ioi s, ρ x) = 1 := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hρ.integrableOn hρ.integrableOn, Set.Iic_union_Ioi, setIntegral_univ, hint]
  rw [(hasDerivAt_kFunction1D hnonneg hbdd hint s).deriv]
  linarith

private lemma integral_Iic_eq_add_intervalIntegral {ρ : ℝ → ℝ} (hint : ∫ x, ρ x = 1) (s : ℝ) :
    ∫ x in Set.Iic s, ρ x = (∫ x in Set.Iic 0, ρ x) + ∫ x in (0 : ℝ)..s, ρ x := by
  have hρ := integrable_of_integral_eq_one hint
  rcases le_total 0 s with hs | hs
  · rw [intervalIntegral.integral_of_le hs, ← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc hρ.integrableOn hρ.integrableOn, Set.Iic_union_Ioc_eq_Iic hs]
  · rw [intervalIntegral.integral_of_ge hs]
    have hsplit : (∫ x in Set.Iic s, ρ x) + (∫ x in Set.Ioc s 0, ρ x) =
        ∫ x in Set.Iic 0, ρ x := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hρ.integrableOn hρ.integrableOn, Set.Iic_union_Ioc_eq_Iic hs]
    linarith

private lemma hasDerivAt_deriv_kFunction1D_of_integral {ρ : ℝ → ℝ} (hnonneg : ∀ᵐ x, 0 ≤ ρ x)
    (hbdd : ∃ M, 0 ≤ M ∧ ∀ᵐ x, ρ x ≤ M) (hint : ∫ x, ρ x = 1) {s : ℝ}
    (hs : HasDerivAt (fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, ρ x) (ρ s) s) :
    HasDerivAt (deriv (kFunction1D ρ)) (2 * ρ s) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * ((∫ x in Set.Iic 0, ρ x) + ∫ x in (0 : ℝ)..t, ρ x) - 1)
      (2 * ρ s) s := by
    have hadd := (hasDerivAt_const s (∫ x in Set.Iic 0, ρ x)).add hs
    simpa using (hadd.const_mul 2).sub_const (1 : ℝ)
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [deriv_kFunction1D hnonneg hbdd hint t, integral_Iic_eq_add_intervalIntegral hint t]

/-- **Lemma 3.5 (`\label{Lemma 4}`, eq. `\ref{eqn: Lemma 4.2}`)**: For almost every `s ∈ ℝ`, the
first derivative `deriv (kFunction1D ρ)` is differentiable at `s` with derivative `2 * ρ s`. -/
theorem ae_hasDerivAt_deriv_kFunction1D {ρ : ℝ → ℝ} (hnonneg : ∀ᵐ x, 0 ≤ ρ x)
    (hbdd : ∃ M, 0 ≤ M ∧ ∀ᵐ x, ρ x ≤ M) (hint : ∫ x, ρ x = 1) :
    ∀ᵐ s ∂volume, HasDerivAt (deriv (kFunction1D ρ)) (2 * ρ s) s := by
  have hρ := integrable_of_integral_eq_one hint
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hρ.locallyIntegrable] with s hs
  exact hasDerivAt_deriv_kFunction1D_of_integral hnonneg hbdd hint (hs 0)

/-- **Lemma 3.5 (`\label{Lemma 4}`, eq. `\ref{eqn: Lemma 4.2}`)**: For almost every `s ∈ ℝ`, the
second derivative of the univariate K-function equals `2 * ρ s`. -/
theorem ae_deriv_deriv_kFunction1D {ρ : ℝ → ℝ} (hnonneg : ∀ᵐ x, 0 ≤ ρ x)
    (hbdd : ∃ M, 0 ≤ M ∧ ∀ᵐ x, ρ x ≤ M) (hint : ∫ x, ρ x = 1) :
    ∀ᵐ s ∂volume, deriv (deriv (kFunction1D ρ)) s = 2 * ρ s := by
  filter_upwards [ae_hasDerivAt_deriv_kFunction1D hnonneg hbdd hint] with s hs
  exact hs.deriv

/-- At any point `s : ℝ` where `ρ` is continuous, `deriv (kFunction1D ρ)` is differentiable at `s`
with derivative `2 * ρ s` (remark at the end of the proof of Lemma 3.5). -/
theorem hasDerivAt_deriv_kFunction1D_of_continuousAt {ρ : ℝ → ℝ} (hnonneg : ∀ᵐ x, 0 ≤ ρ x)
    (hbdd : ∃ M, 0 ≤ M ∧ ∀ᵐ x, ρ x ≤ M) (hint : ∫ x, ρ x = 1) {s : ℝ}
    (hcont : ContinuousAt ρ s) :
    HasDerivAt (deriv (kFunction1D ρ)) (2 * ρ s) s := by
  have hρ := integrable_of_integral_eq_one hint
  have hs : HasDerivAt (fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, ρ x) (ρ s) s :=
    intervalIntegral.integral_hasDerivAt_right
      (hρ.intervalIntegrable : IntervalIntegrable ρ volume 0 s)
      hρ.aestronglyMeasurable.stronglyMeasurableAtFilter hcont
  exact hasDerivAt_deriv_kFunction1D_of_integral hnonneg hbdd hint hs

/-- At any point `s : ℝ` where `ρ` is continuous, the second derivative of `kFunction1D ρ` equals
`2 * ρ s`. -/
theorem deriv_deriv_kFunction1D_of_continuousAt {ρ : ℝ → ℝ} (hnonneg : ∀ᵐ x, 0 ≤ ρ x)
    (hbdd : ∃ M, 0 ≤ M ∧ ∀ᵐ x, ρ x ≤ M) (hint : ∫ x, ρ x = 1) {s : ℝ}
    (hcont : ContinuousAt ρ s) :
    deriv (deriv (kFunction1D ρ)) s = 2 * ρ s :=
  (hasDerivAt_deriv_kFunction1D_of_continuousAt hnonneg hbdd hint hcont).deriv

end Papers.arxiv_2401_01628
