module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. William Townes, "Exponential tilting of
   subweibull distributions", arXiv:2407.11386, https://arxiv.org/abs/2407.11386. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.TwoSidedLaplace
public import Mathlib.Probability.Distributions.Exponential

/-!
# Two-Sided Laplace Transforms

Formalization of the two-sided Laplace transform of a real-valued random variable, its basic
analytic and measure-theoretic properties, open-interval uniqueness for probability distributions,
and a counterexample showing that finiteness on the open interval cannot be omitted.

## Main declarations

- `Papers.arxiv_2407_11386.eLaplaceTransform`: extended (`ℝ≥0∞`-valued) two-sided Laplace
  transform `∫⁻ ω, ENNReal.ofReal (Real.exp (-t * X ω)) ∂μ`.
- `Papers.arxiv_2407_11386.laplaceTransform`: totalized (`ℝ`-valued) two-sided Laplace transform
  `∫ ω, Real.exp (-t * X ω) ∂μ`.
- `Papers.arxiv_2407_11386.identDistrib_of_eLaplaceTransform_eqOn`: open-interval uniqueness of
  probability distributions from equality and finiteness of `eLaplaceTransform` on `(a, b)`.
- `Papers.arxiv_2407_11386.identDistrib_of_laplaceTransform_eqOn`: open-interval uniqueness of
  probability distributions from equality and integrability of `laplaceTransform` on `(a, b)`.
- `Papers.arxiv_2407_11386.eLaplaceTransform_expMeasure_eq_top` and
  `Papers.arxiv_2407_11386.laplace_unique_counterexample`: `Exp(1)` and `Exp(2)` have equal
  extended (`⊤`) and totalized (`0`) Laplace transforms on `(-3, -2)` while having distinct
  distributions.

## Source correspondence

- `exp_tilt.tex` (`arXiv:2407.11386v1`), Section 2:
  - Definition 2.1: `eLaplaceTransform`, `laplaceTransform`.
  - Lemma 1: `identDistrib_of_eLaplaceTransform_eqOn`,
    `identDistrib_of_laplaceTransform_eqOn` (making explicit the finiteness/integrability condition
    on `(a, b)` noted in the accompanying prose; see `README.md` under Formalization Notes).
  - Unguarded uniqueness counterexample: `eLaplaceTransform_expMeasure_eq_top`,
    `laplace_unique_counterexample`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2407_11386

section Basic

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ} {t : ℝ}

/-- Extended two-sided Laplace transform of a real random variable `X` with respect to `μ`,
taking values in `ℝ≥0∞`: `∫⁻ ω, ENNReal.ofReal (Real.exp (-t * X ω)) ∂μ`. -/
def eLaplaceTransform (X : Ω → ℝ) (μ : Measure Ω) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (Real.exp (-t * X ω)) ∂μ

/-- Two-sided Laplace transform of a real random variable `X` with respect to `μ`, defined as
the Bochner integral `∫ ω, Real.exp (-t * X ω) ∂μ` (totalized to `0` when
`fun ω ↦ Real.exp (-t * X ω)` is not `μ`-integrable). -/
def laplaceTransform (X : Ω → ℝ) (μ : Measure Ω) (t : ℝ) : ℝ :=
  ∫ ω, Real.exp (-t * X ω) ∂μ

/-- Definitional unfolding lemma for `eLaplaceTransform`. -/
lemma eLaplaceTransform_def (X : Ω → ℝ) (μ : Measure Ω) (t : ℝ) :
    eLaplaceTransform X μ t = ∫⁻ ω, ENNReal.ofReal (Real.exp (-t * X ω)) ∂μ := rfl

/-- Definitional unfolding lemma for `laplaceTransform`. -/
lemma laplaceTransform_def (X : Ω → ℝ) (μ : Measure Ω) (t : ℝ) :
    laplaceTransform X μ t = ∫ ω, Real.exp (-t * X ω) ∂μ := rfl

/-- Evaluating `eLaplaceTransform` at `0` yields the total mass `μ Set.univ`. -/
@[simp]
theorem eLaplaceTransform_zero : eLaplaceTransform X μ 0 = μ Set.univ := by
  simp [eLaplaceTransform]

/-- Evaluating `laplaceTransform` at `0` yields the real total mass `μ.real Set.univ`. -/
@[simp]
theorem laplaceTransform_zero : laplaceTransform X μ 0 = μ.real Set.univ := by
  simp [laplaceTransform]

/-- The two-sided Laplace transform at `t` coincides with the moment-generating function at `-t`. -/
theorem laplaceTransform_eq_mgf_neg : laplaceTransform X μ t = mgf X μ (-t) := rfl

/-- For an `AEMeasurable` random variable `X`, finiteness of `eLaplaceTransform X μ t` is
equivalent to `μ`-integrability of `fun ω ↦ Real.exp (-t * X ω)`. -/
theorem eLaplaceTransform_lt_top_iff_integrable (hX : AEMeasurable X μ) :
    eLaplaceTransform X μ t < ⊤ ↔ Integrable (fun ω ↦ Real.exp (-t * X ω)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (-t * X ω)) μ := by fun_prop
  have hcongr : (∫⁻ ω, ‖Real.exp (-t * X ω)‖ₑ ∂μ) = eLaplaceTransform X μ t :=
    lintegral_congr fun ω ↦ Real.eNorm_of_nonneg (Real.exp_pos _).le
  rw [Integrable, HasFiniteIntegral, hcongr]
  exact (and_iff_right hmeas).symm

/-- For an `AEMeasurable` random variable `X`, the Bochner two-sided Laplace transform equals
`(eLaplaceTransform X μ t).toReal`. -/
theorem laplaceTransform_eq_toReal_eLaplaceTransform (hX : AEMeasurable X μ) :
    laplaceTransform X μ t = (eLaplaceTransform X μ t).toReal :=
  integral_eq_lintegral_of_nonneg_ae
    (ae_of_all μ fun ω ↦ (Real.exp_pos (-t * X ω)).le) (by fun_prop)

/-- The extended two-sided Laplace transform of an `AEMeasurable` random variable is strictly
positive under any nonzero measure. -/
theorem eLaplaceTransform_pos [NeZero μ] (hX : AEMeasurable X μ) :
    0 < eLaplaceTransform X μ t := by
  rw [eLaplaceTransform, pos_iff_ne_zero]
  intro h0
  rw [lintegral_eq_zero_iff' (by fun_prop)] at h0
  have hne : (ae μ).NeBot := ae_neBot.2 (NeZero.ne μ)
  obtain ⟨ω, hω⟩ := h0.exists
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hω
  linarith [Real.exp_pos (-t * X ω)]

/-- The two-sided Laplace transform is strictly positive under any nonzero measure whenever
`fun ω ↦ Real.exp (-t * X ω)` is integrable. -/
theorem laplaceTransform_pos [NeZero μ]
    (hX : Integrable (fun ω ↦ Real.exp (-t * X ω)) μ) :
    0 < laplaceTransform X μ t :=
  mgf_pos' (NeZero.ne μ) hX

/-- The extended two-sided Laplace transform depends only on the pushforward law `μ.map X`. -/
theorem eLaplaceTransform_id_map (hX : AEMeasurable X μ) :
    eLaplaceTransform id (μ.map X) = eLaplaceTransform X μ := by
  ext t
  simp only [eLaplaceTransform, id_eq]
  exact lintegral_map' (by fun_prop) hX

/-- The two-sided Laplace transform depends only on the pushforward law `μ.map X`. -/
theorem laplaceTransform_id_map (hX : AEMeasurable X μ) :
    laplaceTransform id (μ.map X) = laplaceTransform X μ := by
  ext t
  simp only [laplaceTransform_eq_mgf_neg]
  exact congr_fun (mgf_id_map hX) (-t)

/-- Identically distributed random variables have identical extended two-sided Laplace
transforms. -/
theorem eLaplaceTransform_congr_identDistrib (h : IdentDistrib X Y μ μ') :
    eLaplaceTransform X μ = eLaplaceTransform Y μ' := by
  rw [← eLaplaceTransform_id_map h.aemeasurable_fst,
    ← eLaplaceTransform_id_map h.aemeasurable_snd, h.map_eq]

/-- Identically distributed random variables have identical two-sided Laplace transforms. -/
theorem laplaceTransform_congr_identDistrib (h : IdentDistrib X Y μ μ') :
    laplaceTransform X μ = laplaceTransform Y μ' := by
  rw [← laplaceTransform_id_map h.aemeasurable_fst,
    ← laplaceTransform_id_map h.aemeasurable_snd, h.map_eq]

end Basic

section Uniqueness

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ} {a b : ℝ}

/-- Open-interval uniqueness for the Bochner two-sided Laplace transform: if two real random
variables have integrable and equal two-sided Laplace transforms on a nonempty open interval
`(a, b) ⊆ ℝ` (not necessarily containing `0`), then they are identically distributed. -/
theorem identDistrib_of_laplaceTransform_eqOn
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hXa : AEMeasurable X μ) (hYa : AEMeasurable Y μ') (hab : a < b)
    (hX : ∀ t ∈ Set.Ioo a b, Integrable (fun ω ↦ Real.exp (-t * X ω)) μ)
    (hY : ∀ t ∈ Set.Ioo a b, Integrable (fun ω ↦ Real.exp (-t * Y ω)) μ')
    (hEq : ∀ t ∈ Set.Ioo a b, laplaceTransform X μ t = laplaceTransform Y μ' t) :
    IdentDistrib X Y μ μ' := by
  have hneg : ∀ {s : ℝ}, s ∈ Set.Ioo (-b) (-a) → -s ∈ Set.Ioo a b :=
    fun hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine identDistrib_of_mgf_eqOn_Ioo hXa hYa (neg_lt_neg hab)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · simpa using hX (-s) (hneg hs)
  · simpa using hY (-s) (hneg hs)
  · simpa [laplaceTransform_eq_mgf_neg] using hEq (-s) (hneg hs)

/-- Open-interval uniqueness for the extended two-sided Laplace transform: if two real random
variables have finite and equal extended two-sided Laplace transforms on a nonempty open interval
`(a, b) ⊆ ℝ` (not necessarily containing `0`), then they are identically distributed. -/
theorem identDistrib_of_eLaplaceTransform_eqOn
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hXa : AEMeasurable X μ) (hYa : AEMeasurable Y μ') (hab : a < b)
    (hX : ∀ t ∈ Set.Ioo a b, eLaplaceTransform X μ t < ⊤)
    (hEq : ∀ t ∈ Set.Ioo a b, eLaplaceTransform X μ t = eLaplaceTransform Y μ' t) :
    IdentDistrib X Y μ μ' := by
  refine identDistrib_of_laplaceTransform_eqOn hXa hYa hab
    (fun t ht ↦ (eLaplaceTransform_lt_top_iff_integrable hXa).mp (hX t ht))
    (fun t ht ↦ (eLaplaceTransform_lt_top_iff_integrable hYa).mp (hEq t ht ▸ hX t ht))
    (fun t ht ↦ ?_)
  rw [laplaceTransform_eq_toReal_eLaplaceTransform hXa,
    laplaceTransform_eq_toReal_eLaplaceTransform hYa, hEq t ht]

end Uniqueness

section Counterexample

/-- For an exponential distribution with rate `r > 0`, the extended two-sided Laplace transform
diverges to `⊤` whenever `t ≤ -r`. -/
theorem eLaplaceTransform_expMeasure_eq_top {r t : ℝ} (hr : 0 < r) (ht : t ≤ -r) :
    eLaplaceTransform id (expMeasure r) t = ⊤ := by
  rw [eLaplaceTransform, expMeasure, gammaMeasure]
  change ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-t * x))
      ∂(volume.withDensity fun x ↦ ENNReal.ofReal (gammaPDFReal 1 r x)) = ⊤
  rw [lintegral_withDensity_eq_lintegral_mul volume
    (measurable_gammaPDFReal 1 r).ennreal_ofReal (by fun_prop)]
  rw [eq_top_iff]
  calc
    (⊤ : ℝ≥0∞) = ENNReal.ofReal r * ⊤ :=
      (ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr).ne').symm
    _ = ENNReal.ofReal r * volume (Set.Ioi (0 : ℝ)) := by rw [Real.volume_Ioi]
    _ = ∫⁻ _ in Set.Ioi (0 : ℝ), ENNReal.ofReal r ∂volume := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (gammaPDFReal 1 r x) * ENNReal.ofReal (Real.exp (-t * x)) ∂volume := by
      refine setLIntegral_mono_ae (by fun_prop)
        (ae_of_all volume fun x (hx : 0 < x) ↦ ?_)
      have hpdf : gammaPDFReal 1 r x = r * Real.exp (-(r * x)) := by
        simp [gammaPDFReal, ite_eq_left hx.le]
      rw [hpdf, ← ENNReal.ofReal_mul (mul_nonneg hr.le (Real.exp_pos _).le)]
      apply ENNReal.ofReal_le_ofReal
      have hexp : 1 ≤ Real.exp ((-t - r) * x) :=
        Real.one_le_exp (mul_nonneg (by linarith) hx.le)
      calc
        r = r * 1 := (mul_one r).symm
        _ ≤ r * Real.exp ((-t - r) * x) := mul_le_mul_of_nonneg_left hexp hr.le
        _ = r * Real.exp (-(r * x)) * Real.exp (-t * x) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
    _ ≤ ∫⁻ x : ℝ,
          ((fun x ↦ ENNReal.ofReal (gammaPDFReal 1 r x)) *
            fun x ↦ ENNReal.ofReal (Real.exp (-t * x))) x ∂volume :=
      setLIntegral_le_lintegral _ _

/-- Counterexample showing that finiteness on the open interval cannot be omitted from two-sided
Laplace uniqueness: on `(-3, -2)`, `Exp(1)` and `Exp(2)` have equal extended Laplace transforms
(both `⊤`) and equal totalized Bochner Laplace transforms (both `0`), yet are not identically
distributed. -/
theorem laplace_unique_counterexample :
    (∀ t ∈ Set.Ioo (-3 : ℝ) (-2),
      eLaplaceTransform id (expMeasure 1) t = eLaplaceTransform id (expMeasure 2) t) ∧
    (∀ t ∈ Set.Ioo (-3 : ℝ) (-2),
      laplaceTransform id (expMeasure 1) t = laplaceTransform id (expMeasure 2) t) ∧
    ¬ IdentDistrib id id (expMeasure 1) (expMeasure 2) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, exists_not_identDistrib_of_mgf_undef_on_Ioo.2⟩
  · rw [eLaplaceTransform_expMeasure_eq_top zero_lt_one (by linarith [ht.2]),
      eLaplaceTransform_expMeasure_eq_top zero_lt_two (by linarith [ht.2])]
  · rw [laplaceTransform_eq_toReal_eLaplaceTransform aemeasurable_id,
      laplaceTransform_eq_toReal_eLaplaceTransform aemeasurable_id,
      eLaplaceTransform_expMeasure_eq_top zero_lt_one (by linarith [ht.2]),
      eLaplaceTransform_expMeasure_eq_top zero_lt_two (by linarith [ht.2])]

end Counterexample

end Papers.arxiv_2407_11386
