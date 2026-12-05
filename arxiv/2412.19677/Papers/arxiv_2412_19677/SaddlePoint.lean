module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Deep ReLU networks --
   injectivity capacity upper bounds", arXiv:2412.19677 (v1), https://arxiv.org/abs/2412.19677v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19677.Defs
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Gaussian.Basic
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Plain RDT Variational Identities, Inner Optimizers, and Closed-Form Gaussian Integrals

Formalizes the square-root variational identities, exact piecewise scalar inner optimizations, and
closed-form Gaussian expectations for plain Random Duality Theory (RDT) from Mihailo Stojnic,
*"Deep ReLU networks -- injectivity capacity upper bounds"*, `arXiv:2412.19677v1` (Sections 3 & 5).
Everything in this module is proved under standard Lean axioms.

## Main declarations

- `sqrt_le_add_div_four`, `sqrt_eq_sInf_add_div_four`, `neg_sqrt_eq_sSup_neg_add_div_four`,
  `euclNorm_eq_sInf_add_div_four`: variational square-root identities.
- `fq1InnerObj`, `fq1Bar`, `sInf_fq1InnerObj_eq_fq1Bar`, `fq1I11`, `fq1HatPos`,
  `fq1HatNegCorrected`, `fq1HatNegPaper`, `integral_fq1Bar_of_pos`, `integral_fq1Bar_of_nonpos`,
  `fq1`, `integrable_fq1Bar_prod`, `fq1_eq_add_setIntegral`: piecewise ReLU-quadratic inner optimum
  and conditional/unconditional Gaussian expectations.
- `realSign`, `fq2InnerObj`, `fq2Bar`, `sInf_fq2InnerObj_eq_add_fq2Bar`, `f2Bar`, `fq2`,
  `integrable_fq2Bar`, `integrable_sq_add_fq2Bar`, `integral_fq2Bar_gaussianReal`,
  `integral_sq_add_fq2Bar_gaussianReal`: piecewise active-support inner optimum and closed-form
  Gaussian expectations.
- `fq1HatNegPaper_ne_fq1HatNegCorrected_neg_one`, `tendsto_fq1HatNegPaper_atBot_atTop`,
  `integral_fq1Bar_one_zero_nonpos`: explicit counterexamples for the negative-branch expectation
  formula discrepancy in `(eq:hrd14)`.

## Source correspondence

- `sqrt_eq_sInf_add_div_four`, `neg_sqrt_eq_sSup_neg_add_div_four`: `(eq:hrd5)`, `(eq:3layhrd5)`,
  `(eq:plhrd5)`.
- `fq1Bar`, `sInf_fq1InnerObj_eq_fq1Bar`: `(eq:hrd11)`, `(eq:hrd12)`, `(eq:plhrd9)`,
  `(eq:plhrd12)`.
- `fq2Bar`, `f2Bar`, `fq2`: `(eq:hrd9)`–`(eq:hrd10a0)`, `(eq:negprac19a1a1)`, `(eq:plhrd12a0)`.
- `fq1HatPos`, `fq1HatNegCorrected`, `fq1`, `fq1_eq_add_setIntegral`: `(eq:hrd13)`–`(eq:hrd15)`.

## Formalization Notes

- In `(eq:hrd9)`, `(eq:hrd11)`, and `(eq:plhrd9)`, `\max_{z_i}` and `\max_{t_i}` are written for
  the inner minimizations `\min_{z_i}` and `\min_{t_i}` from `(eq:hrd8)`; the piecewise closed
  forms in `(eq:hrd12)`, `(eq:plhrd12)`, and `(eq:plhrd12a0)` evaluate the true `\min`.
- In `(eq:hrd14)` (`\hat{f}_{q,2} = (g_i^{(1)})^2 / (4 \bar{\gamma}_1) - I_{11}` for
  `g_i^{(1)} ≤ 0`), the Gaussian probability factor
  `\frac{1}{2}(\mathrm{erf}(\bar{C}/\sqrt{2}) + 1)` multiplying `(g_i^{(1)})^2 / (4 \bar{\gamma}_1)`
  on `{h_i^{(2)} ≤ \bar{C}}` is omitted (`fq1HatNegPaper` diverges to `+∞` as `g_i^{(1)} → -∞`,
  whereas the true integral `fq1HatNegCorrected` is `≤ 0`).
-/

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_19677

public section

/-! ### Part 1: Variational Square-Root Identity -/

/-- AM-GM upper bound `√a ≤ γ + a / (4 γ)` for `a ≥ 0` and `γ > 0`. -/
theorem sqrt_le_add_div_four {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ) :
    √a ≤ γ + a / (4 * γ) := by
  have hsq : 0 ≤ (2 * γ - √a) ^ 2 := sq_nonneg _
  have hexp : (2 * γ - √a) ^ 2 = 4 * γ ^ 2 - 4 * γ * √a + a := by
    calc (2 * γ - √a) ^ 2
        = 4 * γ ^ 2 - 4 * γ * √a + (√a) ^ 2 := by ring
      _ = 4 * γ ^ 2 - 4 * γ * √a + a := by rw [Real.sq_sqrt ha]
  rw [hexp] at hsq
  have hdiv : 0 ≤ (4 * γ ^ 2 - 4 * γ * √a + a) / (4 * γ) :=
    div_nonneg hsq (by positivity)
  have hsplit : (4 * γ ^ 2 - 4 * γ * √a + a) / (4 * γ) = γ - √a + a / (4 * γ) := by
    field_simp [hγ.ne']
  linarith

/-- Exact attainment of `γ + a / (4 γ) = √a` at `γ = √a / 2` when `a > 0`. -/
theorem add_div_four_eq_sqrt {a : ℝ} (ha : 0 < a) :
    √a / 2 + a / (4 * (√a / 2)) = √a := by
  have hsq : √a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  calc √a / 2 + a / (4 * (√a / 2))
      = √a / 2 + (√a) ^ 2 / (2 * √a) := by rw [Real.sq_sqrt ha.le]; ring
    _ = √a := by field_simp [hsq]; ring

/-- Variational square-root representation `√a = inf_{γ > 0} (γ + a / (4 γ))` for `a ≥ 0`. -/
theorem sqrt_eq_sInf_add_div_four {a : ℝ} (ha : 0 ≤ a) :
    √a = sInf {x : ℝ | ∃ γ : ℝ, 0 < γ ∧ x = γ + a / (4 * γ)} := by
  let S : Set ℝ := {x : ℝ | ∃ γ : ℝ, 0 < γ ∧ x = γ + a / (4 * γ)}
  have hne : S.Nonempty := ⟨1 + a / 4, 1, one_pos, by ring⟩
  have hbdd : BddBelow S := by
    refine ⟨√a, ?_⟩
    rintro x ⟨γ, hγ, rfl⟩
    exact sqrt_le_add_div_four ha hγ
  refine le_antisymm (le_csInf hne ?_) ?_
  · rintro x ⟨γ, hγ, rfl⟩
    exact sqrt_le_add_div_four ha hγ
  · rcases ha.eq_or_lt with rfl | hapos
    · rw [Real.sqrt_zero]
      by_contra hlt
      push Not at hlt
      have hpos : 0 < sInf S := hlt
      have hmem : sInf S / 2 ∈ S := by
        refine ⟨sInf S / 2, by linarith, ?_⟩
        simp
      have hle : sInf S ≤ sInf S / 2 := csInf_le hbdd hmem
      linarith
    · have hγ : 0 < √a / 2 := half_pos (Real.sqrt_pos.mpr hapos)
      have hmem : √a ∈ S := ⟨√a / 2, hγ, (add_div_four_eq_sqrt hapos).symm⟩
      exact csInf_le hbdd hmem

/-- Negated variational square-root representation `-√a = sup_{γ > 0} (-γ - a / (4 γ))` for
`a ≥ 0`. -/
theorem neg_sqrt_eq_sSup_neg_add_div_four {a : ℝ} (ha : 0 ≤ a) :
    -√a = sSup {x : ℝ | ∃ γ : ℝ, 0 < γ ∧ x = -γ - a / (4 * γ)} := by
  let T : Set ℝ := {x : ℝ | ∃ γ : ℝ, 0 < γ ∧ x = -γ - a / (4 * γ)}
  have hne : T.Nonempty := ⟨-1 - a / 4, 1, one_pos, by ring⟩
  have hbdd : BddAbove T := by
    refine ⟨-√a, ?_⟩
    rintro x ⟨γ, hγ, rfl⟩
    linarith [sqrt_le_add_div_four ha hγ]
  refine le_antisymm ?_ (csSup_le hne ?_)
  · rcases ha.eq_or_lt with rfl | hapos
    · rw [Real.sqrt_zero, neg_zero]
      by_contra hgt
      push Not at hgt
      have hmem : sSup T / 2 ∈ T := by
        refine ⟨-(sSup T / 2), by linarith, ?_⟩
        simp
      have hle : sSup T / 2 ≤ sSup T := le_csSup hbdd hmem
      linarith
    · have hγ : 0 < √a / 2 := half_pos (Real.sqrt_pos.mpr hapos)
      refine le_csSup hbdd ⟨√a / 2, hγ, ?_⟩
      linarith [add_div_four_eq_sqrt hapos]
  · rintro x ⟨γ, hγ, rfl⟩
    linarith [sqrt_le_add_div_four ha hγ]

/-- Euclidean norm variational representation
`euclNorm v = inf_{γ > 0} (γ + (∑ i, v i ^ 2) / (4 γ))`. -/
theorem euclNorm_eq_sInf_add_div_four {d : ℕ} (v : Fin d → ℝ) :
    euclNorm v = sInf {x : ℝ | ∃ γ : ℝ, 0 < γ ∧ x = γ + (∑ i : Fin d, v i ^ 2) / (4 * γ)} := by
  rw [euclNorm_def]
  exact sqrt_eq_sInf_add_div_four (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-! ### Part 2: Piecewise Inner Optimizers and Closed-Form Gaussian Integrals -/

private lemma integrable_quad_gaussianReal (c₀ c₁ c₂ : ℝ) :
    Integrable (fun x : ℝ ↦ c₀ + c₁ * x + c₂ * x ^ 2) (gaussianReal 0 1) := by
  have h0 : Integrable (fun _ : ℝ ↦ c₀) (gaussianReal 0 1) := integrable_const c₀
  have h1 : Integrable (fun x : ℝ ↦ c₁ * x) (gaussianReal 0 1) :=
    ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).const_mul c₁
  have h2 : Integrable (fun x : ℝ ↦ c₂ * x ^ 2) (gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq.const_mul c₂
  exact (h0.add h1).add h2

private lemma integrable_pdf_mul_quad (c₀ c₁ c₂ : ℝ) :
    Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x * (c₀ + c₁ * x + c₂ * x ^ 2)) := by
  have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero).mp (integrable_quad_gaussianReal c₀ c₁ c₂)
  simpa [smul_eq_mul] using h

private lemma integral_sq_gaussianReal_zero_one :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable] at hvar
  simpa using hvar

private lemma tendsto_gaussianPDFReal_atBot :
    Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
  have hmul : Tendsto (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) atBot (𝓝 0) :=
    TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left atBot_le_cocompact
  have hmul_abs : Tendsto (fun x : ℝ ↦ |x * gaussianPDFReal 0 1 x|) atBot (𝓝 0) := by
    simpa using hmul.abs
  refine squeeze_zero' (Eventually.of_forall fun x ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)
    ?_ hmul_abs
  filter_upwards [Iic_mem_atBot (-1 : ℝ)] with x hx
  have hxle : x ≤ -1 := mem_Iic.mp hx
  have hxabs : 1 ≤ |x| := by rw [abs_of_neg (by linarith)]; linarith
  rw [abs_mul, abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)]
  nlinarith [ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x]

private lemma tendsto_cdf_gaussianReal_atBot :
    Tendsto (cdf (gaussianReal 0 1)) atBot (𝓝 0) := by
  have hdiv : Tendsto (fun x : ℝ ↦ x / √2) atBot atBot :=
    Filter.Tendsto.atBot_div_const (by positivity) tendsto_id
  have herf : Tendsto (fun x : ℝ ↦ (1 + TauCeti.Real.erf (x / √2)) / 2) atBot
      (𝓝 ((1 + (-1 : ℝ)) / 2)) :=
    ((tendsto_const_nhds.add (TauCeti.Real.tendsto_erf_atBot.comp hdiv)).div_const 2)
  norm_num at herf
  exact herf.congr fun x ↦ (TauCeti.Probability.cdf_gaussianReal_zero_one x).symm

private lemma tendsto_cdf_gaussianReal_atTop :
    Tendsto (cdf (gaussianReal 0 1)) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun x : ℝ ↦ x / √2) atTop atTop :=
    Filter.Tendsto.atTop_div_const (by positivity) tendsto_id
  have herf : Tendsto (fun x : ℝ ↦ (1 + TauCeti.Real.erf (x / √2)) / 2) atTop
      (𝓝 ((1 + (1 : ℝ)) / 2)) :=
    ((tendsto_const_nhds.add (TauCeti.Real.tendsto_erf_atTop.comp hdiv)).div_const 2)
  norm_num at herf
  exact herf.congr fun x ↦ (TauCeti.Probability.cdf_gaussianReal_zero_one x).symm

private lemma integral_Iic_sub_sq_gaussianPDFReal (A C : ℝ) :
    ∫ h in Iic C, gaussianPDFReal 0 1 h * (A - h) ^ 2 =
      (1 / 2) * (A ^ 2 + 1) * (TauCeti.Real.erf (C / √2) + 1) +
        Real.exp (-C ^ 2 / 2) * (2 * A - C) / √(2 * Real.pi) := by
  let F : ℝ → ℝ := fun h ↦
    (A ^ 2 + 1) * cdf (gaussianReal 0 1) h + (2 * A - h) * gaussianPDFReal 0 1 h
  have hderiv : ∀ h ∈ Iic C, HasDerivAt F (gaussianPDFReal 0 1 h * (A - h) ^ 2) h := by
    intro h _
    have h1 := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero h).const_mul
      (A ^ 2 + 1)
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * A - x) (-1) h :=
      (hasDerivAt_id h).const_sub (2 * A)
    have h3 := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 h
    convert h1.add (h2.mul h3) using 1
    simp only [sub_zero, NNReal.coe_one, div_one]
    ring
  have hint : IntegrableOn (fun h : ℝ ↦ gaussianPDFReal 0 1 h * (A - h) ^ 2) (Iic C) := by
    have heq : (fun h : ℝ ↦ gaussianPDFReal 0 1 h * (A - h) ^ 2) =
        fun h : ℝ ↦ gaussianPDFReal 0 1 h * (A ^ 2 + (-2 * A) * h + 1 * h ^ 2) := by
      ext h; ring
    rw [heq]
    exact (integrable_pdf_mul_quad (A ^ 2) (-2 * A) 1).integrableOn
  have hbot : Tendsto F atBot (𝓝 0) := by
    have h1 : Tendsto (fun h ↦ (A ^ 2 + 1) * cdf (gaussianReal 0 1) h) atBot (𝓝 0) := by
      simpa using tendsto_cdf_gaussianReal_atBot.const_mul (A ^ 2 + 1)
    have h2a : Tendsto (fun h ↦ 2 * A * gaussianPDFReal 0 1 h) atBot (𝓝 0) := by
      simpa using tendsto_gaussianPDFReal_atBot.const_mul (2 * A)
    have h2b : Tendsto (fun h ↦ h * gaussianPDFReal 0 1 h) atBot (𝓝 0) :=
      TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
        atBot_le_cocompact
    have h2 : Tendsto (fun h ↦ (2 * A - h) * gaussianPDFReal 0 1 h) atBot (𝓝 0) := by
      have := h2a.sub h2b
      rw [sub_zero] at this
      exact this.congr fun h ↦ by ring
    simpa using h1.add h2
  have hftc := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint hbot
  rw [hftc, sub_zero]
  simp only [F, TauCeti.Probability.cdf_gaussianReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one, show -(C ^ 2 / 2) = -C ^ 2 / 2 by ring]
  ring

private lemma integral_Iic_neg_sq_gaussianPDFReal_zero :
    ∫ g in Iic (0 : ℝ), gaussianPDFReal 0 1 g * (-g ^ 2) = -(1 / 2 : ℝ) := by
  let G : ℝ → ℝ := fun g ↦ g * gaussianPDFReal 0 1 g - cdf (gaussianReal 0 1) g
  have hderiv : ∀ g ∈ Iic (0 : ℝ), HasDerivAt G (gaussianPDFReal 0 1 g * (-g ^ 2)) g := by
    intro g _
    have h1 := (hasDerivAt_id' g).mul (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 g)
    have h2 := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero g
    have hsub : HasDerivAt G
        (1 * gaussianPDFReal 0 1 g + g * (-(g - 0) / (1 : ℝ≥0) * gaussianPDFReal 0 1 g) -
          gaussianPDFReal 0 1 g) g :=
      (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    convert hsub using 1
    simp only [sub_zero, NNReal.coe_one, div_one]
    ring
  have hint : IntegrableOn (fun g : ℝ ↦ gaussianPDFReal 0 1 g * (-g ^ 2)) (Iic 0) := by
    have heq : (fun g : ℝ ↦ gaussianPDFReal 0 1 g * (-g ^ 2)) =
        fun g : ℝ ↦ gaussianPDFReal 0 1 g * (0 + 0 * g + (-1) * g ^ 2) := by
      ext g; ring
    rw [heq]
    exact (integrable_pdf_mul_quad 0 0 (-1)).integrableOn
  have hbot : Tendsto G atBot (𝓝 0) := by
    have h1 := TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
      atBot_le_cocompact
    simpa using h1.sub tendsto_cdf_gaussianReal_atBot
  rw [MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint hbot, sub_zero]
  simp [G, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]

private lemma integral_Ioi_neg_sq_gaussianPDFReal (a : ℝ) :
    ∫ g in Ioi a, gaussianPDFReal 0 1 g * (-g ^ 2) =
      -(Real.exp (-a ^ 2 / 2) * a / √(2 * Real.pi) +
        (1 / 2) * TauCeti.Real.erfc (a / √2)) := by
  let G : ℝ → ℝ := fun g ↦ g * gaussianPDFReal 0 1 g - cdf (gaussianReal 0 1) g
  have hderiv : ∀ g ∈ Ici a, HasDerivAt G (gaussianPDFReal 0 1 g * (-g ^ 2)) g := by
    intro g _
    have h1 := (hasDerivAt_id' g).mul (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 g)
    have h2 := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero g
    have hsub : HasDerivAt G
        (1 * gaussianPDFReal 0 1 g + g * (-(g - 0) / (1 : ℝ≥0) * gaussianPDFReal 0 1 g) -
          gaussianPDFReal 0 1 g) g :=
      (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    convert hsub using 1
    simp only [sub_zero, NNReal.coe_one, div_one]
    ring
  have hint : IntegrableOn (fun g : ℝ ↦ gaussianPDFReal 0 1 g * (-g ^ 2)) (Ioi a) := by
    have heq : (fun g : ℝ ↦ gaussianPDFReal 0 1 g * (-g ^ 2)) =
        fun g : ℝ ↦ gaussianPDFReal 0 1 g * (0 + 0 * g + (-1) * g ^ 2) := by
      ext g; ring
    rw [heq]
    exact (integrable_pdf_mul_quad 0 0 (-1)).integrableOn
  have htop : Tendsto G atTop (𝓝 (-1)) := by
    have h1 := TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
      atTop_le_cocompact
    simpa using h1.sub tendsto_cdf_gaussianReal_atTop
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop]
  simp only [G, TauCeti.Probability.cdf_gaussianReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Real.erfc_def,
    show -(a ^ 2 / 2) = -a ^ 2 / 2 by ring]
  ring

/-- Scalar ReLU-quadratic inner objective
`(g₁ - z)² / (4 gbar1) + relu z * h₂ + γ * (relu z)²`. -/
noncomputable def fq1InnerObj (g₁ h₂ gbar1 γ z : ℝ) : ℝ :=
  (g₁ - z) ^ 2 / (4 * gbar1) + relu z * h₂ + γ * relu z ^ 2

theorem fq1InnerObj_def (g₁ h₂ gbar1 γ z : ℝ) :
    fq1InnerObj g₁ h₂ gbar1 γ z =
      (g₁ - z) ^ 2 / (4 * gbar1) + relu z * h₂ + γ * relu z ^ 2 := by
  unfold fq1InnerObj; rfl

/-- Exact piecewise scalar optimum `f̄_{q,1}(g₁, h₂, gbar1, γ)` of `fq1InnerObj` over `z ∈ ℝ`. -/
noncomputable def fq1Bar (g₁ h₂ gbar1 γ : ℝ) : ℝ :=
  let qPos := g₁ ^ 2 / (4 * gbar1) -
    relu (g₁ - 2 * h₂ * gbar1) ^ 2 / (4 * gbar1 * (1 + 4 * γ * gbar1))
  if g₁ ≤ 0 then min 0 qPos else qPos

theorem fq1Bar_def (g₁ h₂ gbar1 γ : ℝ) :
    fq1Bar g₁ h₂ gbar1 γ =
      if g₁ ≤ 0 then
        min 0 (g₁ ^ 2 / (4 * gbar1) -
          relu (g₁ - 2 * h₂ * gbar1) ^ 2 / (4 * gbar1 * (1 + 4 * γ * gbar1)))
      else
        g₁ ^ 2 / (4 * gbar1) -
          relu (g₁ - 2 * h₂ * gbar1) ^ 2 / (4 * gbar1 * (1 + 4 * γ * gbar1)) := by
  unfold fq1Bar; rfl

/-- Pointwise lower bound `fq1Bar g₁ h₂ gbar1 γ ≤ fq1InnerObj g₁ h₂ gbar1 γ z` for all `z : ℝ`
when `gbar1 > 0` and `1 + 4 γ gbar1 > 0`. -/
theorem fq1Bar_le_fq1InnerObj {g₁ h₂ gbar1 γ : ℝ} (hgbar1 : 0 < gbar1)
    (hden : 0 < 1 + 4 * γ * gbar1) (z : ℝ) :
    fq1Bar g₁ h₂ gbar1 γ ≤ fq1InnerObj g₁ h₂ gbar1 γ z := by
  rw [fq1Bar_def, fq1InnerObj_def]
  rcases le_total z 0 with hz | hz
  · rw [relu_of_nonpos hz]
    simp only [zero_mul, zero_pow (by positivity : 2 ≠ 0), mul_zero, add_zero]
    split_ifs with hg₁
    · exact le_trans (min_le_left _ _) (div_nonneg (sq_nonneg _) (by positivity))
    · push Not at hg₁
      have hsq : g₁ ^ 2 ≤ (g₁ - z) ^ 2 := by nlinarith
      have hsub : 0 ≤ relu (g₁ - 2 * h₂ * gbar1) ^ 2 / (4 * gbar1 * (1 + 4 * γ * gbar1)) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hdiv : g₁ ^ 2 / (4 * gbar1) ≤ (g₁ - z) ^ 2 / (4 * gbar1) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      linarith
  · rw [relu_of_nonneg hz]
    let β := g₁ - 2 * h₂ * gbar1
    let α := 1 + 4 * γ * gbar1
    have hq_le : g₁ ^ 2 / (4 * gbar1) - relu β ^ 2 / (4 * gbar1 * α) ≤
        (g₁ - z) ^ 2 / (4 * gbar1) + z * h₂ + γ * z ^ 2 := by
      have hident : (g₁ - z) ^ 2 / (4 * gbar1) + z * h₂ + γ * z ^ 2 =
          (g₁ ^ 2 + α * z ^ 2 - 2 * β * z) / (4 * gbar1) := by
        dsimp [α, β]; field_simp [hgbar1.ne']; ring
      rw [hident]
      rcases le_total β 0 with hβ | hβ
      · rw [relu_of_nonpos hβ]
        simp only [zero_pow (by positivity : 2 ≠ 0), zero_div, sub_zero]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      · rw [relu_of_nonneg hβ]
        have hα : α ≠ 0 := hden.ne'
        have hcomp : g₁ ^ 2 / (4 * gbar1) - β ^ 2 / (4 * gbar1 * α) =
            (g₁ ^ 2 - β ^ 2 / α) / (4 * gbar1) := by field_simp [hgbar1.ne', hα]
        rw [hcomp]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hsq : 0 ≤ α * (z - β / α) ^ 2 := mul_nonneg hden.le (sq_nonneg _)
        have hexp : α * (z - β / α) ^ 2 = α * z ^ 2 - 2 * β * z + β ^ 2 / α := by
          field_simp [hα]; ring
        linarith
    split_ifs with hg₁
    · exact le_trans (min_le_right _ _) hq_le
    · exact hq_le

/-- Attainment of `fq1Bar g₁ h₂ gbar1 γ` by an explicit real minimizer `z`. -/
theorem exists_fq1InnerObj_eq_fq1Bar {g₁ h₂ gbar1 γ : ℝ}
    (hgbar1 : 0 < gbar1) (hden : 0 < 1 + 4 * γ * gbar1) :
    ∃ z : ℝ, fq1InnerObj g₁ h₂ gbar1 γ z = fq1Bar g₁ h₂ gbar1 γ := by
  let β := g₁ - 2 * h₂ * gbar1
  let α := 1 + 4 * γ * gbar1
  let zPos := relu β / α
  have hzPos_nn : 0 ≤ zPos := div_nonneg (relu_nonneg β) hden.le
  have hval_zPos : fq1InnerObj g₁ h₂ gbar1 γ zPos =
      g₁ ^ 2 / (4 * gbar1) - relu β ^ 2 / (4 * gbar1 * α) := by
    rw [fq1InnerObj_def, relu_of_nonneg hzPos_nn]
    rcases le_total β 0 with hβ | hβ
    · have hz0 : zPos = 0 := by simp [zPos, relu_of_nonpos hβ]
      rw [hz0, relu_of_nonpos hβ]; simp
    · have hα : α ≠ 0 := hden.ne'
      have hz1 : zPos = β / α := by simp [zPos, relu_of_nonneg hβ]
      rw [hz1, relu_of_nonneg hβ]
      field_simp [hgbar1.ne', hα]
      dsimp [α, β]; ring
  rw [fq1Bar_def]
  split_ifs with hg₁
  · rcases le_total 0 (g₁ ^ 2 / (4 * gbar1) - relu β ^ 2 / (4 * gbar1 * α)) with hmin | hmin
    · refine ⟨g₁, ?_⟩
      rw [min_eq_left hmin, fq1InnerObj_def, relu_of_nonpos hg₁]; simp
    · exact ⟨zPos, by rw [min_eq_right hmin, hval_zPos]⟩
  · exact ⟨zPos, hval_zPos⟩

/-- Exact variational identity `inf_{z ∈ ℝ} fq1InnerObj g₁ h₂ gbar1 γ z = fq1Bar g₁ h₂ gbar1 γ`
for `gbar1 > 0` and `1 + 4 γ gbar1 > 0`. -/
theorem sInf_fq1InnerObj_eq_fq1Bar (g₁ h₂ : ℝ) {gbar1 γ : ℝ}
    (hgbar1 : 0 < gbar1) (hden : 0 < 1 + 4 * γ * gbar1) :
    sInf {v : ℝ | ∃ z : ℝ, v = fq1InnerObj g₁ h₂ gbar1 γ z} = fq1Bar g₁ h₂ gbar1 γ := by
  let S : Set ℝ := {v : ℝ | ∃ z : ℝ, v = fq1InnerObj g₁ h₂ gbar1 γ z}
  obtain ⟨z₀, hz₀⟩ := exists_fq1InnerObj_eq_fq1Bar (g₁ := g₁) (h₂ := h₂) hgbar1 hden
  have hne : S.Nonempty := ⟨_, z₀, rfl⟩
  have hbdd : BddBelow S :=
    ⟨fq1Bar g₁ h₂ gbar1 γ, fun _ ⟨z, hz⟩ ↦ hz ▸ fq1Bar_le_fq1InnerObj hgbar1 hden z⟩
  exact le_antisymm (csInf_le hbdd ⟨z₀, hz₀.symm⟩)
    (le_csInf hne fun _ ⟨z, hz⟩ ↦ hz ▸ fq1Bar_le_fq1InnerObj hgbar1 hden z)

/-- Joint continuity of `(g₁, h₂) ↦ fq1Bar g₁ h₂ gbar1 γ` when `gbar1 > 0` and
`1 + 4 γ gbar1 > 0`. -/
theorem continuous_fq1Bar {gbar1 γ : ℝ} (hgbar1 : 0 < gbar1) (hden : 0 < 1 + 4 * γ * gbar1) :
    Continuous (fun p : ℝ × ℝ ↦ fq1Bar p.1 p.2 gbar1 γ) := by
  have hrelu : Continuous (fun x : ℝ ↦ relu x) := by
    rw [funext relu_def]; exact continuous_id.max continuous_const
  let qPos : ℝ × ℝ → ℝ := fun p ↦
    p.1 ^ 2 / (4 * gbar1) - relu (p.1 - 2 * p.2 * gbar1) ^ 2 / (4 * gbar1 * (1 + 4 * γ * gbar1))
  have hq : Continuous qPos := by dsimp [qPos]; fun_prop
  have heq : (fun p : ℝ × ℝ ↦ fq1Bar p.1 p.2 gbar1 γ) =
      fun p ↦ if p.1 ≤ 0 then min 0 (qPos p) else qPos p := by
    ext p; exact fq1Bar_def p.1 p.2 gbar1 γ
  rw [heq]
  refine Continuous.if_le (continuous_const.min hq) hq continuous_fst continuous_const fun p hp ↦ ?_
  simp only [qPos, hp, zero_pow (by positivity : 2 ≠ 0), zero_div, zero_sub]
  exact min_eq_right (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity)))

/-- Auxiliary integral expression `I₁₁(Ā, B̄, C̄)` for the conditional Gaussian expectation of
`fq1Bar`. -/
noncomputable def fq1I11 (aBar bBar cBar : ℝ) : ℝ :=
  bBar * ((1 / 2) * (aBar ^ 2 + 1) * (TauCeti.Real.erf (cBar / √2) + 1) +
    Real.exp (-cBar ^ 2 / 2) * (2 * aBar - cBar) / √(2 * Real.pi))

theorem fq1I11_def (aBar bBar cBar : ℝ) :
    fq1I11 aBar bBar cBar =
      bBar * ((1 / 2) * (aBar ^ 2 + 1) * (TauCeti.Real.erf (cBar / √2) + 1) +
        Real.exp (-cBar ^ 2 / 2) * (2 * aBar - cBar) / √(2 * Real.pi)) := by
  unfold fq1I11; rfl

/-- Closed-form conditional expectation `f̂_{q,1}(g₁, gbar1, γ)` for `g₁ > 0`. -/
noncomputable def fq1HatPos (g₁ gbar1 γ : ℝ) : ℝ :=
  let aBar := g₁ / (2 * gbar1);
  let bBar := gbar1 / (1 + 4 * γ * gbar1);
  g₁ ^ 2 / (4 * gbar1) - fq1I11 aBar bBar aBar

theorem fq1HatPos_def (g₁ gbar1 γ : ℝ) :
    fq1HatPos g₁ gbar1 γ =
      g₁ ^ 2 / (4 * gbar1) -
        fq1I11 (g₁ / (2 * gbar1)) (gbar1 / (1 + 4 * γ * gbar1)) (g₁ / (2 * gbar1)) := by
  unfold fq1HatPos; rfl

/-- Cutoff threshold `C̄(g₁, gbar1, γ)` for the active branch of `fq1Bar` when `g₁ ≤ 0`. -/
noncomputable def fq1CutoffNeg (g₁ gbar1 γ : ℝ) : ℝ :=
  (g₁ - √(|-g₁ ^ 2| * (1 + 4 * γ * gbar1))) / (2 * gbar1)

theorem fq1CutoffNeg_def (g₁ gbar1 γ : ℝ) :
    fq1CutoffNeg g₁ gbar1 γ =
      (g₁ - √(|-g₁ ^ 2| * (1 + 4 * γ * gbar1))) / (2 * gbar1) := by
  unfold fq1CutoffNeg; rfl

/-- Literal formula `g₁² / (4 gbar1) - I₁₁` printed for `g₁ ≤ 0` without the Gaussian tail-weight
prefactor on `g₁² / (4 gbar1)`. -/
noncomputable def fq1HatNegPaper (g₁ gbar1 γ : ℝ) : ℝ :=
  g₁ ^ 2 / (4 * gbar1) -
    fq1I11 (g₁ / (2 * gbar1)) (gbar1 / (1 + 4 * γ * gbar1)) (fq1CutoffNeg g₁ gbar1 γ)

theorem fq1HatNegPaper_def (g₁ gbar1 γ : ℝ) :
    fq1HatNegPaper g₁ gbar1 γ =
      g₁ ^ 2 / (4 * gbar1) -
        fq1I11 (g₁ / (2 * gbar1)) (gbar1 / (1 + 4 * γ * gbar1)) (fq1CutoffNeg g₁ gbar1 γ) := by
  unfold fq1HatNegPaper; rfl

/-- Exact conditional Gaussian expectation
`((1 / 2) * (erf(C̄ / √2) + 1)) * (g₁² / (4 gbar1)) - I₁₁` for `g₁ ≤ 0`. -/
noncomputable def fq1HatNegCorrected (g₁ gbar1 γ : ℝ) : ℝ :=
  let cBar := fq1CutoffNeg g₁ gbar1 γ;
  ((1 / 2) * (TauCeti.Real.erf (cBar / √2) + 1)) * (g₁ ^ 2 / (4 * gbar1)) -
    fq1I11 (g₁ / (2 * gbar1)) (gbar1 / (1 + 4 * γ * gbar1)) cBar

theorem fq1HatNegCorrected_def (g₁ gbar1 γ : ℝ) :
    fq1HatNegCorrected g₁ gbar1 γ =
      ((1 / 2) * (TauCeti.Real.erf (fq1CutoffNeg g₁ gbar1 γ / √2) + 1)) * (g₁ ^ 2 / (4 * gbar1)) -
        fq1I11 (g₁ / (2 * gbar1)) (gbar1 / (1 + 4 * γ * gbar1)) (fq1CutoffNeg g₁ gbar1 γ) := by
  unfold fq1HatNegCorrected; rfl

/-- Algebraic rescaling of the active quadratic term in `fq1Bar`:
`relu (g₁ - 2 h₂ gbar1)² / (4 gbar1 (1 + 4 γ gbar1)) =
(gbar1 / (1 + 4 γ gbar1)) * relu (g₁ / (2 gbar1) - h₂)²`. -/
theorem fq1Bar_relu_sq_div_eq (g₁ h₂ : ℝ) {gbar1 γ : ℝ} (hgbar1 : 0 < gbar1) :
    relu (g₁ - 2 * h₂ * gbar1) ^ 2 / (4 * gbar1 * (1 + 4 * γ * gbar1)) =
      (gbar1 / (1 + 4 * γ * gbar1)) * relu (g₁ / (2 * gbar1) - h₂) ^ 2 := by
  let A := g₁ / (2 * gbar1)
  have hlin : g₁ - 2 * h₂ * gbar1 = (2 * gbar1) * (A - h₂) := by
    dsimp [A]; field_simp [hgbar1.ne']
  have hrmul : relu ((2 * gbar1) * (A - h₂)) = (2 * gbar1) * relu (A - h₂) := by
    rcases le_total (A - h₂) 0 with hle | hge
    · rw [relu_of_nonpos hle,
        relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle), mul_zero]
    · rw [relu_of_nonneg hge, relu_of_nonneg (by positivity)]
  rw [hlin, hrmul]
  dsimp [A]
  field_simp [hgbar1.ne']
  ring

private lemma norm_fq1Bar_le (g₁ h₂ : ℝ) {gbar1 γ : ℝ}
    (hgbar1 : 0 < gbar1) (hden : 0 < 1 + 4 * γ * gbar1) :
    ‖fq1Bar g₁ h₂ gbar1 γ‖ ≤
      (1 / (4 * gbar1) + gbar1 / (2 * gbar1 ^ 2 * (1 + 4 * γ * gbar1))) * g₁ ^ 2 +
        (2 * gbar1 / (1 + 4 * γ * gbar1)) * h₂ ^ 2 := by
  let B := gbar1 / (1 + 4 * γ * gbar1)
  let A := g₁ / (2 * gbar1)
  have hB : 0 < B := div_pos hgbar1 hden
  have hrew : relu (g₁ - 2 * h₂ * gbar1) ^ 2 / (4 * gbar1 * (1 + 4 * γ * gbar1)) =
      B * relu (A - h₂) ^ 2 := fq1Bar_relu_sq_div_eq g₁ h₂ hgbar1
  have hrl : relu (A - h₂) ^ 2 ≤ 2 * A ^ 2 + 2 * h₂ ^ 2 := by
    rcases le_total (A - h₂) 0 with hle | hge
    · rw [relu_of_nonpos hle]; nlinarith [sq_nonneg A, sq_nonneg h₂]
    · rw [relu_of_nonneg hge]; nlinarith [sq_nonneg (A + h₂)]
  rw [Real.norm_eq_abs, fq1Bar_def, hrew]
  have h1 : 0 ≤ g₁ ^ 2 / (4 * gbar1) := div_nonneg (sq_nonneg _) (by positivity)
  have h2 : 0 ≤ B * relu (A - h₂) ^ 2 := mul_nonneg hB.le (sq_nonneg _)
  have h3 : B * relu (A - h₂) ^ 2 ≤ 2 * B * A ^ 2 + 2 * B * h₂ ^ 2 := by nlinarith
  have hA_nn : 0 ≤ 2 * B * A ^ 2 := mul_nonneg (mul_nonneg two_pos.le hB.le) (sq_nonneg _)
  have hh_nn : 0 ≤ 2 * B * h₂ ^ 2 := mul_nonneg (mul_nonneg two_pos.le hB.le) (sq_nonneg _)
  have hrhs : g₁ ^ 2 / (4 * gbar1) + 2 * B * A ^ 2 + 2 * B * h₂ ^ 2 =
      (1 / (4 * gbar1) + gbar1 / (2 * gbar1 ^ 2 * (1 + 4 * γ * gbar1))) * g₁ ^ 2 +
        (2 * gbar1 / (1 + 4 * γ * gbar1)) * h₂ ^ 2 := by
    dsimp [A, B]; field_simp [hgbar1.ne']
  rw [← hrhs]
  split_ifs with hg₁
  · rw [abs_le]
    exact ⟨le_min (by linarith) (by linarith), le_trans (min_le_left _ _) (by linarith)⟩
  · rw [abs_le]
    constructor <;> linarith

private lemma integrable_fq1Bar_snd (g₁ : ℝ) {gbar1 γ : ℝ}
    (hgbar1 : 0 < gbar1) (hden : 0 < 1 + 4 * γ * gbar1) :
    Integrable (fun h₂ : ℝ ↦ fq1Bar g₁ h₂ gbar1 γ) (gaussianReal 0 1) := by
  have hcont : Continuous (fun h₂ : ℝ ↦ fq1Bar g₁ h₂ gbar1 γ) :=
    (continuous_fq1Bar hgbar1 hden).comp (continuous_const.prodMk continuous_id)
  let c₀ := (1 / (4 * gbar1) + gbar1 / (2 * gbar1 ^ 2 * (1 + 4 * γ * gbar1))) * g₁ ^ 2
  let c₂ := 2 * gbar1 / (1 + 4 * γ * gbar1)
  refine Integrable.mono' (integrable_quad_gaussianReal c₀ 0 c₂)
    hcont.aestronglyMeasurable (Eventually.of_forall fun h₂ ↦ ?_)
  simpa [c₀, c₂] using norm_fq1Bar_le g₁ h₂ hgbar1 hden

/-- Exact conditional Gaussian expectation
`∫ h₂, fq1Bar g₁ h₂ gbar1 γ ∂N(0, 1) = fq1HatPos g₁ gbar1 γ` for `g₁ > 0`, `gbar1 > 0`, and
`1 + 4 γ gbar1 > 0`. -/
theorem integral_fq1Bar_of_pos {g₁ gbar1 γ : ℝ} (hg₁ : 0 < g₁)
    (hgbar1 : 0 < gbar1) (hden : 0 < 1 + 4 * γ * gbar1) :
    ∫ h₂ : ℝ, fq1Bar g₁ h₂ gbar1 γ ∂(gaussianReal 0 1) = fq1HatPos g₁ gbar1 γ := by
  let A := g₁ / (2 * gbar1)
  let B := gbar1 / (1 + 4 * γ * gbar1)
  have hrew : ∀ h₂ : ℝ, fq1Bar g₁ h₂ gbar1 γ = g₁ ^ 2 / (4 * gbar1) - B * relu (A - h₂) ^ 2 := by
    intro h₂
    rw [fq1Bar_def, ite_eq_right (not_le_of_gt hg₁), fq1Bar_relu_sq_div_eq g₁ h₂ hgbar1]
  have hint_sub : Integrable (fun h₂ : ℝ ↦ B * relu (A - h₂) ^ 2) (gaussianReal 0 1) := by
    have heq : (fun h₂ : ℝ ↦ B * relu (A - h₂) ^ 2) =
        fun h₂ ↦ g₁ ^ 2 / (4 * gbar1) - fq1Bar g₁ h₂ gbar1 γ := by ext h₂; linarith [hrew h₂]
    rw [heq]
    exact (integrable_const _).sub (integrable_fq1Bar_snd g₁ hgbar1 hden)
  calc ∫ h₂ : ℝ, fq1Bar g₁ h₂ gbar1 γ ∂(gaussianReal 0 1)
      = ∫ h₂ : ℝ, (g₁ ^ 2 / (4 * gbar1) - B * relu (A - h₂) ^ 2) ∂(gaussianReal 0 1) := by
        simp_rw [hrew]
    _ = g₁ ^ 2 / (4 * gbar1) - B * ∫ h₂ : ℝ, relu (A - h₂) ^ 2 ∂(gaussianReal 0 1) := by
        rw [integral_sub (integrable_const _) hint_sub, integral_const, probReal_univ, one_smul,
          integral_const_mul]
    _ = fq1HatPos g₁ gbar1 γ := by
        rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
        simp only [smul_eq_mul]
        have hind : (fun x : ℝ ↦ gaussianPDFReal 0 1 x * relu (A - x) ^ 2) =
            (Iic A).indicator (fun x ↦ gaussianPDFReal 0 1 x * (A - x) ^ 2) := by
          ext x
          by_cases hx : x ≤ A
          · rw [indicator_of_mem hx, relu_of_nonneg (sub_nonneg.mpr hx)]
          · push Not at hx
            rw [indicator_of_notMem (not_le_of_gt hx), relu_of_nonpos (by linarith)]; simp
        rw [hind, integral_indicator measurableSet_Iic, integral_Iic_sub_sq_gaussianPDFReal A A,
          fq1HatPos_def, fq1I11_def]

/-- Exact conditional Gaussian expectation
`∫ h₂, fq1Bar g₁ h₂ gbar1 γ ∂N(0, 1) = fq1HatNegCorrected g₁ gbar1 γ` for `g₁ ≤ 0`, `gbar1 > 0`,
and `1 + 4 γ gbar1 > 0`. -/
theorem integral_fq1Bar_of_nonpos {g₁ gbar1 γ : ℝ} (hg₁ : g₁ ≤ 0)
    (hgbar1 : 0 < gbar1) (hden : 0 < 1 + 4 * γ * gbar1) :
    ∫ h₂ : ℝ, fq1Bar g₁ h₂ gbar1 γ ∂(gaussianReal 0 1) = fq1HatNegCorrected g₁ gbar1 γ := by
  let A := g₁ / (2 * gbar1)
  let B := gbar1 / (1 + 4 * γ * gbar1)
  let C := fq1CutoffNeg g₁ gbar1 γ
  have hC_eq : C = A - (-g₁) * √(1 + 4 * γ * gbar1) / (2 * gbar1) := by
    dsimp [C, A]
    rw [fq1CutoffNeg_def, abs_neg, abs_of_nonneg (sq_nonneg g₁),
      Real.sqrt_mul (sq_nonneg g₁), Real.sqrt_sq_eq_abs, abs_of_nonpos hg₁]
    ring
  have hC_le_A : C ≤ A := by
    rw [hC_eq]
    have : 0 ≤ (-g₁) * √(1 + 4 * γ * gbar1) / (2 * gbar1) :=
      div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (by positivity)
    linarith
  have hAC_sq : B * (A - C) ^ 2 = g₁ ^ 2 / (4 * gbar1) := by
    let α := 1 + 4 * γ * gbar1
    have hα : α ≠ 0 := hden.ne'
    have hdiff : A - C = (-g₁) * √α / (2 * gbar1) := by dsimp [α]; linarith [hC_eq]
    rw [hdiff, show B = gbar1 / α from rfl]
    have hsq : √α ^ 2 = α := Real.sq_sqrt hden.le
    calc gbar1 / α * ((-g₁) * √α / (2 * gbar1)) ^ 2
        = gbar1 / α * (g₁ ^ 2 * √α ^ 2 / (4 * gbar1 ^ 2)) := by ring
      _ = g₁ ^ 2 / (4 * gbar1) := by rw [hsq]; field_simp [hgbar1.ne', hα]
  have hB : 0 < B := div_pos hgbar1 hden
  have hind : ∀ h₂ : ℝ, gaussianPDFReal 0 1 h₂ * fq1Bar g₁ h₂ gbar1 γ =
      (Iic C).indicator
        (fun h ↦ gaussianPDFReal 0 1 h * (g₁ ^ 2 / (4 * gbar1)) -
          B * (gaussianPDFReal 0 1 h * (A - h) ^ 2)) h₂ := by
    intro h₂
    rw [fq1Bar_def, ite_eq_left hg₁, fq1Bar_relu_sq_div_eq g₁ h₂ hgbar1]
    by_cases hh : h₂ ≤ C
    · have hAh : A - C ≤ A - h₂ := by linarith
      have hAnn : 0 ≤ A - C := by linarith
      have hsq_ge : B * (A - C) ^ 2 ≤ B * (A - h₂) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hB.le
      rw [indicator_of_mem hh, relu_of_nonneg (by linarith),
        min_eq_right (by linarith [hAC_sq])]; ring
    · push Not at hh
      rw [indicator_of_notMem (not_le_of_gt hh)]
      have hrl_le : relu (A - h₂) ≤ A - C := by
        rcases le_total (A - h₂) 0 with hle | hge
        · rw [relu_of_nonpos hle]; linarith
        · rw [relu_of_nonneg hge]; linarith
      have hsq_le : B * relu (A - h₂) ^ 2 ≤ B * (A - C) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [relu_nonneg (A - h₂)]) hB.le
      rw [min_eq_left (by linarith [hAC_sq]), mul_zero]
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  simp_rw [hind]
  rw [integral_indicator measurableSet_Iic]
  have hint1 :
      IntegrableOn (fun h : ℝ ↦ gaussianPDFReal 0 1 h * (g₁ ^ 2 / (4 * gbar1))) (Iic C) := by
    rw [show (fun h : ℝ ↦ gaussianPDFReal 0 1 h * (g₁ ^ 2 / (4 * gbar1))) =
      fun h ↦ gaussianPDFReal 0 1 h * (g₁ ^ 2 / (4 * gbar1) + 0 * h + 0 * h ^ 2) by ext h; ring]
    exact (integrable_pdf_mul_quad _ 0 0).integrableOn
  have hint2 : IntegrableOn
      (fun h : ℝ ↦ B * (gaussianPDFReal 0 1 h * (A - h) ^ 2)) (Iic C) := by
    rw [show (fun h : ℝ ↦ B * (gaussianPDFReal 0 1 h * (A - h) ^ 2)) =
      fun h ↦ B * (gaussianPDFReal 0 1 h * (A ^ 2 + (-2 * A) * h + 1 * h ^ 2)) by ext h; ring]
    exact (integrable_pdf_mul_quad (A ^ 2) (-2 * A) 1).integrableOn.const_mul B
  rw [integral_sub hint1 hint2]
  have hc1 : ∫ h in Iic C, gaussianPDFReal 0 1 h * (g₁ ^ 2 / (4 * gbar1)) =
      ((1 / 2) * (TauCeti.Real.erf (C / √2) + 1)) * (g₁ ^ 2 / (4 * gbar1)) := by
    have hcomm : (fun h : ℝ ↦ gaussianPDFReal 0 1 h * (g₁ ^ 2 / (4 * gbar1))) =
        fun h ↦ (g₁ ^ 2 / (4 * gbar1)) * gaussianPDFReal 0 1 h := by ext h; ring
    rw [hcomm, integral_const_mul, TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero C]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    ring
  rw [hc1, integral_const_mul, integral_Iic_sub_sq_gaussianPDFReal A C, fq1HatNegCorrected_def,
    fq1I11_def]

/-- Joint integrability of `(g₁, h₂) ↦ fq1Bar g₁ h₂ gbar1 γ` under `N(0, 1) ⊗ N(0, 1)` when
`gbar1 > 0` and `1 + 4 γ gbar1 > 0`. -/
theorem integrable_fq1Bar_prod {gbar1 γ : ℝ} (hgbar1 : 0 < gbar1) (hden : 0 < 1 + 4 * γ * gbar1) :
    Integrable (fun p : ℝ × ℝ ↦ fq1Bar p.1 p.2 gbar1 γ)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let c₁ := 1 / (4 * gbar1) + gbar1 / (2 * gbar1 ^ 2 * (1 + 4 * γ * gbar1))
  let c₂ := 2 * gbar1 / (1 + 4 * γ * gbar1)
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have hdom : Integrable (fun p : ℝ × ℝ ↦ c₁ * p.1 ^ 2 + c₂ * p.2 ^ 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ((hsq.const_mul c₁).comp_fst (gaussianReal 0 1)).add
      ((hsq.const_mul c₂).comp_snd (gaussianReal 0 1))
  exact Integrable.mono' hdom (continuous_fq1Bar hgbar1 hden).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ norm_fq1Bar_le p.1 p.2 hgbar1 hden)

/-- Unconditional 2D standard Gaussian expectation
`f_{q,1}(gbar1, γ) = 𝔼[f̄_{q,1}(g₁, h₂, gbar1, γ)]`. -/
noncomputable def fq1 (gbar1 γ : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, fq1Bar p.1 p.2 gbar1 γ ∂((gaussianReal 0 1).prod (gaussianReal 0 1))

theorem fq1_def (gbar1 γ : ℝ) :
    fq1 gbar1 γ =
      ∫ p : ℝ × ℝ, fq1Bar p.1 p.2 gbar1 γ ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  unfold fq1; rfl

/-- Reduction of `fq1 gbar1 γ` to one-dimensional Gaussian integrals over `(0, ∞)` and `(-∞, 0]`
(`(eq:hrd15)` with the exact negative-branch expectation `fq1HatNegCorrected`). -/
theorem fq1_eq_add_setIntegral {gbar1 γ : ℝ} (hgbar1 : 0 < gbar1) (hden : 0 < 1 + 4 * γ * gbar1) :
    fq1 gbar1 γ =
      (∫ g₁ in Ioi 0, gaussianPDFReal 0 1 g₁ * fq1HatPos g₁ gbar1 γ) +
        (∫ g₁ in Iic 0, gaussianPDFReal 0 1 g₁ * fq1HatNegCorrected g₁ gbar1 γ) := by
  have hint_prod := integrable_fq1Bar_prod hgbar1 hden
  rw [fq1_def, integral_prod _ hint_prod]
  let inner : ℝ → ℝ := fun g₁ ↦ ∫ h₂ : ℝ, fq1Bar g₁ h₂ gbar1 γ ∂(gaussianReal 0 1)
  have hinner_int : Integrable inner (gaussianReal 0 1) := hint_prod.integral_prod_left
  have hpdf_int : Integrable (fun g₁ : ℝ ↦ gaussianPDFReal 0 1 g₁ * inner g₁) := by
    have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero).mp hinner_int
    simpa [smul_eq_mul] using h
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  change ∫ g₁ : ℝ, gaussianPDFReal 0 1 g₁ * inner g₁ = _
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hpdf_int.integrableOn hpdf_int.integrableOn]
  have hpos : ∫ g₁ in Ioi (0 : ℝ), gaussianPDFReal 0 1 g₁ * inner g₁ =
      ∫ g₁ in Ioi (0 : ℝ), gaussianPDFReal 0 1 g₁ * fq1HatPos g₁ gbar1 γ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun g₁ hg₁ ↦ ?_
    dsimp only [inner]
    rw [integral_fq1Bar_of_pos hg₁ hgbar1 hden]
  have hneg : ∫ g₁ in Iic (0 : ℝ), gaussianPDFReal 0 1 g₁ * inner g₁ =
      ∫ g₁ in Iic (0 : ℝ), gaussianPDFReal 0 1 g₁ * fq1HatNegCorrected g₁ gbar1 γ := by
    refine setIntegral_congr_fun measurableSet_Iic fun g₁ hg₁ ↦ ?_
    dsimp only [inner]
    rw [integral_fq1Bar_of_nonpos hg₁ hgbar1 hden]
  rw [hneg, hpos, add_comm]

/-- Standard three-valued real sign function (`1` on `(0, ∞)`, `-1` on `(-∞, 0)`, `0` at `0`). -/
noncomputable def realSign (u : ℝ) : ℝ :=
  if 0 < u then 1 else if u < 0 then -1 else 0

theorem realSign_def (u : ℝ) :
    realSign u = if 0 < u then 1 else if u < 0 then -1 else 0 := by
  unfold realSign; rfl

@[simp]
theorem realSign_zero : realSign 0 = 0 := by
  rw [realSign_def]; simp

theorem realSign_of_pos {u : ℝ} (hu : 0 < u) : realSign u = 1 := by
  rw [realSign_def, ite_eq_left hu]

theorem realSign_of_neg {u : ℝ} (hu : u < 0) : realSign u = -1 := by
  rw [realSign_def, ite_eq_right (not_lt_of_gt hu), ite_eq_left hu]

/-- Scalar active-support inner objective `(g₂ - u)² + ν₁ * realSign u`. -/
noncomputable def fq2InnerObj (g₂ ν₁ u : ℝ) : ℝ :=
  (g₂ - u) ^ 2 + ν₁ * realSign u

theorem fq2InnerObj_def (g₂ ν₁ u : ℝ) :
    fq2InnerObj g₂ ν₁ u = (g₂ - u) ^ 2 + ν₁ * realSign u := by
  unfold fq2InnerObj; rfl

/-- Piecewise scalar function `f̄_{q,2}(g₂, ν₁)`: `-g₂² - ν₁` for `g₂ ≤ 0`, `-ν₁` for
`0 < g₂ ≤ √(2 ν₁)`, and `-g₂² + ν₁` for `g₂ > √(2 ν₁)`. -/
noncomputable def fq2Bar (g₂ ν₁ : ℝ) : ℝ :=
  if g₂ ≤ 0 then
    -g₂ ^ 2 - ν₁
  else if g₂ ≤ √(2 * ν₁) then
    -ν₁
  else
    -g₂ ^ 2 + ν₁

theorem fq2Bar_def (g₂ ν₁ : ℝ) :
    fq2Bar g₂ ν₁ =
      if g₂ ≤ 0 then -g₂ ^ 2 - ν₁
      else if g₂ ≤ √(2 * ν₁) then -ν₁
      else -g₂ ^ 2 + ν₁ := by
  unfold fq2Bar; rfl

@[simp]
theorem fq2Bar_of_nonpos {g₂ : ℝ} (hg₂ : g₂ ≤ 0) (ν₁ : ℝ) :
    fq2Bar g₂ ν₁ = -g₂ ^ 2 - ν₁ := by
  rw [fq2Bar_def, ite_eq_left hg₂]

theorem fq2Bar_of_pos_of_le {g₂ ν₁ : ℝ} (hg₀ : 0 < g₂) (hgle : g₂ ≤ √(2 * ν₁)) :
    fq2Bar g₂ ν₁ = -ν₁ := by
  rw [fq2Bar_def, ite_eq_right (not_le_of_gt hg₀), ite_eq_left hgle]

theorem fq2Bar_of_gt {g₂ ν₁ : ℝ} (hg₀ : 0 < g₂) (hggt : √(2 * ν₁) < g₂) :
    fq2Bar g₂ ν₁ = -g₂ ^ 2 + ν₁ := by
  rw [fq2Bar_def, ite_eq_right (not_le_of_gt hg₀), ite_eq_right (not_le_of_gt hggt)]

/-- Continuity of `g₂ ↦ fq2Bar g₂ ν₁` on `ℝ` for every `ν₁ ≥ 0`. -/
theorem continuous_fq2Bar {ν₁ : ℝ} (hν₁ : 0 ≤ ν₁) :
    Continuous (fun g₂ : ℝ ↦ fq2Bar g₂ ν₁) := by
  have hinner : Continuous (fun g₂ : ℝ ↦ if g₂ ≤ √(2 * ν₁) then -ν₁ else -g₂ ^ 2 + ν₁) := by
    refine Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const ?_
    intro x hx
    rw [hx, Real.sq_sqrt (by positivity)]
    ring
  have heq : (fun g₂ : ℝ ↦ fq2Bar g₂ ν₁) =
      fun g₂ ↦ if g₂ ≤ 0 then -g₂ ^ 2 - ν₁ else if g₂ ≤ √(2 * ν₁) then -ν₁ else -g₂ ^ 2 + ν₁ := by
    ext g₂; exact fq2Bar_def g₂ ν₁
  rw [heq]
  refine Continuous.if_le (by fun_prop) hinner continuous_id continuous_const ?_
  intro x hx
  rw [hx, ite_eq_left (Real.sqrt_nonneg _)]
  ring

/-- Exact variational identity `inf_{u ∈ ℝ} ((g₂ - u)² + ν₁ * realSign u) = g₂² + fq2Bar g₂ ν₁`
for `ν₁ ≥ 0`. -/
theorem sInf_fq2InnerObj_eq_add_fq2Bar (g₂ : ℝ) {ν₁ : ℝ} (hν₁ : 0 ≤ ν₁) :
    sInf {v : ℝ | ∃ u : ℝ, v = fq2InnerObj g₂ ν₁ u} = g₂ ^ 2 + fq2Bar g₂ ν₁ := by
  let S : Set ℝ := {v : ℝ | ∃ u : ℝ, v = fq2InnerObj g₂ ν₁ u}
  have hne : S.Nonempty := ⟨_, 0, rfl⟩
  have hlow : ∀ u : ℝ, g₂ ^ 2 + fq2Bar g₂ ν₁ ≤ fq2InnerObj g₂ ν₁ u := by
    intro u
    rw [fq2InnerObj_def, fq2Bar_def]
    rcases lt_trichotomy u 0 with hu | rfl | hu
    · rw [realSign_of_neg hu]
      split_ifs with hg₀ hga
      · nlinarith [sq_nonneg (g₂ - u)]
      · push Not at hg₀
        nlinarith [mul_neg_of_pos_of_neg hg₀ hu, sq_nonneg u]
      · push Not at hg₀ hga
        have h2ν : 2 * ν₁ < g₂ ^ 2 := by
          have := Real.sq_sqrt (show 0 ≤ 2 * ν₁ by positivity)
          nlinarith [Real.sqrt_nonneg (2 * ν₁)]
        nlinarith [mul_neg_of_pos_of_neg hg₀ hu, sq_nonneg u]
    · rw [realSign_zero, mul_zero, add_zero, sub_zero]
      split_ifs with hg₀ hga
      · linarith [sq_nonneg g₂]
      · linarith
      · push Not at hg₀ hga
        have h2ν : 2 * ν₁ < g₂ ^ 2 := by
          have := Real.sq_sqrt (show 0 ≤ 2 * ν₁ by positivity)
          nlinarith [Real.sqrt_nonneg (2 * ν₁)]
        linarith
    · rw [realSign_of_pos hu]
      split_ifs with hg₀ hga
      · nlinarith [sq_nonneg (g₂ - u)]
      · have h2ν : g₂ ^ 2 ≤ 2 * ν₁ := by
          push Not at hg₀
          calc g₂ ^ 2 ≤ √(2 * ν₁) ^ 2 := by nlinarith
            _ = 2 * ν₁ := Real.sq_sqrt (by positivity)
        nlinarith [sq_nonneg (g₂ - u)]
      · nlinarith [sq_nonneg (g₂ - u)]
  have hbdd : BddBelow S := by
    refine ⟨g₂ ^ 2 + fq2Bar g₂ ν₁, ?_⟩
    rintro v ⟨u, rfl⟩
    exact hlow u
  refine le_antisymm ?_ (le_csInf hne fun v ⟨u, hu⟩ ↦ hu ▸ hlow u)
  by_contra hgt
  push Not at hgt
  set ε := sInf S - (g₂ ^ 2 + fq2Bar g₂ ν₁) with hε_def
  have hε : 0 < ε := sub_pos.mpr hgt
  rcases le_or_gt g₂ 0 with hg₀ | hg₀
  · rcases hg₀.eq_or_lt with rfl | hgneg
    · let u₀ := -√(ε / 2)
      have hu₀ : u₀ < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr (by positivity))
      have hle := csInf_le hbdd ⟨u₀, rfl⟩
      rw [fq2InnerObj_def, realSign_of_neg hu₀] at hle
      have hsq : (0 - u₀) ^ 2 = ε / 2 := by
        dsimp [u₀]; rw [sub_neg_eq_add, zero_add, Real.sq_sqrt (by positivity)]
      have hval : (0 : ℝ) ^ 2 + fq2Bar 0 ν₁ = -ν₁ := by simp
      linarith
    · have hle := csInf_le hbdd ⟨g₂, rfl⟩
      rw [fq2InnerObj_def, realSign_of_neg hgneg, sub_self] at hle
      have hval : g₂ ^ 2 + fq2Bar g₂ ν₁ = -ν₁ := by rw [fq2Bar_of_nonpos hg₀]; ring
      linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]
  · rcases le_or_gt g₂ (√(2 * ν₁)) with hga | hga
    · let δ := min 1 (ε / (4 * g₂ + 2))
      have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
      have hδ_le1 : δ ≤ 1 := min_le_left _ _
      have hδ_le2 : δ * (2 * g₂ + 1) ≤ ε / 2 := by
        have h1 : δ ≤ ε / (4 * g₂ + 2) := min_le_right _ _
        have h2 : (4 * g₂ + 2) = 2 * (2 * g₂ + 1) := by ring
        rw [h2, le_div_iff₀ (by positivity)] at h1
        linarith
      have hle := csInf_le hbdd ⟨-δ, rfl⟩
      rw [fq2InnerObj_def, realSign_of_neg (neg_lt_zero.mpr hδ_pos)] at hle
      have hexp : (g₂ - -δ) ^ 2 = g₂ ^ 2 + δ * (2 * g₂ + δ) := by ring
      have hval : g₂ ^ 2 + fq2Bar g₂ ν₁ = g₂ ^ 2 - ν₁ := by
        rw [fq2Bar_of_pos_of_le hg₀ hga]; ring
      have hδ2 : δ * (2 * g₂ + δ) ≤ δ * (2 * g₂ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      linarith
    · have hle := csInf_le hbdd ⟨g₂, rfl⟩
      rw [fq2InnerObj_def, realSign_of_pos hg₀, sub_self] at hle
      have hval : g₂ ^ 2 + fq2Bar g₂ ν₁ = ν₁ := by rw [fq2Bar_of_gt hg₀ hga]; ring
      linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]

/-- Auxiliary tail term `f̄_x(ν₁)` in the closed-form Gaussian expectation of `fq2Bar`. -/
noncomputable def fxBar (ν₁ : ℝ) : ℝ :=
  let aBar := √(2 * ν₁);
  -(Real.exp (-aBar ^ 2 / 2) * aBar / √(2 * Real.pi) +
    (1 / 2) * TauCeti.Real.erfc (aBar / √2))

theorem fxBar_def (ν₁ : ℝ) :
    fxBar ν₁ = -(Real.exp (-√(2 * ν₁) ^ 2 / 2) * √(2 * ν₁) / √(2 * Real.pi) +
      (1 / 2) * TauCeti.Real.erfc (√(2 * ν₁) / √2)) := by
  unfold fxBar; rfl

/-- Negative half-line contribution `f̄₂₁(ν₁) = -1/2 - ν₁/2`. -/
noncomputable def f21Bar (ν₁ : ℝ) : ℝ :=
  -(1 / 2 : ℝ) - ν₁ / 2

theorem f21Bar_def (ν₁ : ℝ) : f21Bar ν₁ = -(1 / 2 : ℝ) - ν₁ / 2 := by
  unfold f21Bar; rfl

/-- Upper tail contribution `f̄₂₂(ν₁) = f̄_x(ν₁) + (ν₁ / 2) erfc(√(2 ν₁) / √2)`. -/
noncomputable def f22Bar (ν₁ : ℝ) : ℝ :=
  fxBar ν₁ + (ν₁ / 2) * TauCeti.Real.erfc (√(2 * ν₁) / √2)

theorem f22Bar_def (ν₁ : ℝ) :
    f22Bar ν₁ = fxBar ν₁ + (ν₁ / 2) * TauCeti.Real.erfc (√(2 * ν₁) / √2) := by
  unfold f22Bar; rfl

/-- Middle interval contribution `f̄₂₃(ν₁) = -ν₁ (1/2 - (1/2) erfc(√(2 ν₁) / √2))`. -/
noncomputable def f23Bar (ν₁ : ℝ) : ℝ :=
  -ν₁ * (1 / 2 - (1 / 2) * TauCeti.Real.erfc (√(2 * ν₁) / √2))

theorem f23Bar_def (ν₁ : ℝ) :
    f23Bar ν₁ = -ν₁ * (1 / 2 - (1 / 2) * TauCeti.Real.erfc (√(2 * ν₁) / √2)) := by
  unfold f23Bar; rfl

/-- Sum `f̄₂(ν₁) = f̄₂₁(ν₁) + f̄₂₂(ν₁) + f̄₂₃(ν₁)`. -/
noncomputable def f2Bar (ν₁ : ℝ) : ℝ :=
  f21Bar ν₁ + f22Bar ν₁ + f23Bar ν₁

theorem f2Bar_def (ν₁ : ℝ) : f2Bar ν₁ = f21Bar ν₁ + f22Bar ν₁ + f23Bar ν₁ := by
  unfold f2Bar; rfl

/-- Closed-form second-layer quantity `f_{q,2}(ν₁) = 1 + f̄₂(ν₁)`. -/
noncomputable def fq2 (ν₁ : ℝ) : ℝ :=
  1 + f2Bar ν₁

theorem fq2_def (ν₁ : ℝ) : fq2 ν₁ = 1 + f2Bar ν₁ := by
  unfold fq2; rfl

/-- Integrability of `g ↦ fq2Bar g ν₁` under `N(0, 1)` for `ν₁ ≥ 0`. -/
theorem integrable_fq2Bar {ν₁ : ℝ} (hν₁ : 0 ≤ ν₁) :
    Integrable (fun g : ℝ ↦ fq2Bar g ν₁) (gaussianReal 0 1) := by
  refine Integrable.mono' (integrable_quad_gaussianReal ν₁ 0 1)
    (continuous_fq2Bar hν₁).aestronglyMeasurable (Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, fq2Bar_def]
  split_ifs with hg₀ hga
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg g]
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg g]
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg g]

/-- Integrability of `g ↦ g² + fq2Bar g ν₁` under `N(0, 1)` for `ν₁ ≥ 0`. -/
theorem integrable_sq_add_fq2Bar {ν₁ : ℝ} (hν₁ : 0 ≤ ν₁) :
    Integrable (fun g : ℝ ↦ g ^ 2 + fq2Bar g ν₁) (gaussianReal 0 1) := by
  have hsq_int : Integrable (fun g : ℝ ↦ g ^ 2) (gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  exact hsq_int.add (integrable_fq2Bar hν₁)

/-- Exact Gaussian expectation `∫ g, fq2Bar g ν₁ ∂N(0, 1) = f2Bar ν₁` for `ν₁ ≥ 0`. -/
theorem integral_fq2Bar_gaussianReal {ν₁ : ℝ} (hν₁ : 0 ≤ ν₁) :
    ∫ g : ℝ, fq2Bar g ν₁ ∂(gaussianReal 0 1) = f2Bar ν₁ := by
  let a := √(2 * ν₁)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hint_pdf : Integrable (fun g : ℝ ↦ gaussianPDFReal 0 1 g * fq2Bar g ν₁) := by
    have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero).mp (integrable_fq2Bar hν₁)
    simpa [smul_eq_mul] using h
  have hint_neg_sq : Integrable (fun g : ℝ ↦ gaussianPDFReal 0 1 g * (-g ^ 2)) := by
    have heq : (fun g : ℝ ↦ gaussianPDFReal 0 1 g * (-g ^ 2)) =
        fun g ↦ gaussianPDFReal 0 1 g * (0 + 0 * g + (-1) * g ^ 2) := by
      ext g; ring
    rw [heq]
    exact integrable_pdf_mul_quad 0 0 (-1)
  have hint_const : Integrable (fun g : ℝ ↦ ν₁ * gaussianPDFReal 0 1 g) := by
    have heq : (fun g : ℝ ↦ ν₁ * gaussianPDFReal 0 1 g) =
        fun g ↦ ν₁ * (gaussianPDFReal 0 1 g * (1 + 0 * g + 0 * g ^ 2)) := by
      ext g; ring
    rw [heq]
    exact (integrable_pdf_mul_quad 1 0 0).const_mul ν₁
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := 0),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_pdf.integrableOn hint_pdf.integrableOn]
  have hsplit_pos : Ioi (0 : ℝ) = Ioc 0 a ∪ Ioi a := (Ioc_union_Ioi_eq_Ioi ha).symm
  rw [hsplit_pos, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    hint_pdf.integrableOn hint_pdf.integrableOn]
  have hI1 : ∫ g in Iic (0 : ℝ), gaussianPDFReal 0 1 g * fq2Bar g ν₁ = f21Bar ν₁ := by
    have hcongr : EqOn (fun g ↦ gaussianPDFReal 0 1 g * fq2Bar g ν₁)
        (fun g ↦ gaussianPDFReal 0 1 g * (-g ^ 2) - ν₁ * gaussianPDFReal 0 1 g) (Iic 0) := by
      intro g hg
      dsimp only
      rw [fq2Bar_of_nonpos hg]
      ring
    rw [setIntegral_congr_fun measurableSet_Iic hcongr,
      integral_sub hint_neg_sq.integrableOn hint_const.integrableOn,
      integral_Iic_neg_sq_gaussianPDFReal_zero, integral_const_mul,
      TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero 0, f21Bar_def]
    simp only [sub_self, zero_div, TauCeti.Real.erf_zero, add_zero]
    ring
  have hI3 : ∫ g in Ioc (0 : ℝ) a, gaussianPDFReal 0 1 g * fq2Bar g ν₁ = f23Bar ν₁ := by
    have hcongr : EqOn (fun g ↦ gaussianPDFReal 0 1 g * fq2Bar g ν₁)
        (fun g ↦ -ν₁ * gaussianPDFReal 0 1 g) (Ioc 0 a) := by
      intro g hg
      dsimp only
      rw [fq2Bar_of_pos_of_le hg.1 hg.2]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul,
      ← intervalIntegral.integral_of_le ha,
      TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 0 a, f23Bar_def,
      TauCeti.Real.erfc_def]
    simp only [sub_zero, NNReal.coe_one, mul_one, zero_div, TauCeti.Real.erf_zero]
    ring
  have hI2 : ∫ g in Ioi a, gaussianPDFReal 0 1 g * fq2Bar g ν₁ = f22Bar ν₁ := by
    have hcongr : EqOn (fun g ↦ gaussianPDFReal 0 1 g * fq2Bar g ν₁)
        (fun g ↦ gaussianPDFReal 0 1 g * (-g ^ 2) + ν₁ * gaussianPDFReal 0 1 g) (Ioi a) := by
      intro g hg
      dsimp only
      have hg0 : 0 < g := lt_of_le_of_lt ha hg
      rw [fq2Bar_of_gt hg0 hg]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_add hint_neg_sq.integrableOn hint_const.integrableOn,
      integral_Ioi_neg_sq_gaussianPDFReal a, integral_const_mul,
      TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero a,
      TauCeti.Probability.cdf_gaussianReal_zero_one, f22Bar_def, fxBar_def,
      TauCeti.Real.erfc_def]
    simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one, neg_div, TauCeti.Real.erf_neg]
    ring
  rw [hI1, hI3, hI2, f2Bar_def]
  ring

/-- Closed-form Gaussian expectation identity `∫ g, (g² + fq2Bar g ν₁) ∂N(0, 1) = fq2 ν₁`
(`= 1 + f2Bar ν₁`) for `ν₁ ≥ 0`. -/
theorem integral_sq_add_fq2Bar_gaussianReal {ν₁ : ℝ} (hν₁ : 0 ≤ ν₁) :
    ∫ g : ℝ, (g ^ 2 + fq2Bar g ν₁) ∂(gaussianReal 0 1) = fq2 ν₁ := by
  have hsq_int : Integrable (fun g : ℝ ↦ g ^ 2) (gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  rw [integral_add hsq_int (integrable_fq2Bar hν₁), integral_sq_gaussianReal_zero_one,
    integral_fq2Bar_gaussianReal hν₁, fq2_def]

/-! ### Part 3: Counterexample for the Negative-Branch Integral Formula -/

/-- At `g₁ = -1, gbar1 = 1, γ = 0`, `fq1HatNegPaper` strictly exceeds `fq1HatNegCorrected` (and
hence differs from it). -/
theorem fq1HatNegPaper_ne_fq1HatNegCorrected_neg_one :
    fq1HatNegPaper (-1) 1 0 ≠ fq1HatNegCorrected (-1) 1 0 := by
  intro heq
  rw [fq1HatNegPaper_def, fq1HatNegCorrected_def] at heq
  have hdiff : (1 - (1 / 2) * (TauCeti.Real.erf (fq1CutoffNeg (-1) 1 0 / √2) + 1)) *
      ((-1 : ℝ) ^ 2 / (4 * 1)) = 0 := by linarith
  have hlt : TauCeti.Real.erf (fq1CutoffNeg (-1) 1 0 / √2) < 1 :=
    TauCeti.Real.erf_lt_one _
  nlinarith

/-- As `g → -∞`, the literal formula `fq1HatNegPaper g 1 0` diverges to `+∞`. -/
theorem tendsto_fq1HatNegPaper_atBot_atTop :
    Tendsto (fun g : ℝ ↦ fq1HatNegPaper g 1 0) atBot atTop := by
  have hsq_top : Tendsto (fun g : ℝ ↦ g ^ 2) atBot atTop :=
    ((tendsto_pow_atTop (by positivity : 2 ≠ 0)).comp tendsto_neg_atBot_atTop).congr
      fun g ↦ by simp
  have hdiv_top : Tendsto (fun g : ℝ ↦ g ^ 2 / 4 - 1 / 2) atBot atTop :=
    ((Filter.Tendsto.atTop_div_const (by positivity : (0 : ℝ) < 4) hsq_top).atTop_add
      (tendsto_const_nhds (x := -(1 / 2 : ℝ)))).congr fun g ↦ by ring
  refine tendsto_atTop_mono' atBot ?_ hdiv_top
  filter_upwards [Iic_mem_atBot (0 : ℝ)] with g hg
  have hC : fq1CutoffNeg g 1 0 = g := by
    rw [fq1CutoffNeg_def, abs_neg, abs_of_nonneg (sq_nonneg g)]
    simp only [mul_zero, add_zero, mul_one, Real.sqrt_sq_eq_abs, abs_of_nonpos hg]
    ring
  rw [fq1HatNegPaper_def, hC, fq1I11_def]
  have hzero : 2 * (g / (2 * 1)) - g = 0 := by ring
  rw [hzero]
  simp only [mul_zero, zero_div, add_zero, mul_one, div_one]
  have hq : (1 / 2) * (TauCeti.Real.erf (g / √2) + 1) = ProbabilityTheory.gaussianQ (-g) := by
    rw [ProbabilityTheory.gaussianQ_eq_erfc_div_two, TauCeti.Real.erfc_def, neg_div,
      TauCeti.Real.erf_neg]
    ring
  have hq_le : ProbabilityTheory.gaussianQ (-g) ≤ (1 / 2) * Real.exp (-g ^ 2 / 2) := by
    simpa [neg_sq] using
      ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two (neg_nonneg.mpr hg)
  have hexp_le : Real.exp (-g ^ 2 / 2) * (g ^ 2 / 2 + 1) ≤ 1 := by
    have h1 : g ^ 2 / 2 + 1 ≤ Real.exp (g ^ 2 / 2) := Real.add_one_le_exp (g ^ 2 / 2)
    calc Real.exp (-g ^ 2 / 2) * (g ^ 2 / 2 + 1)
        ≤ Real.exp (-g ^ 2 / 2) * Real.exp (g ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (-g ^ 2 / 2 + g ^ 2 / 2) := (Real.exp_add _ _).symm
      _ = 1 := by rw [show -g ^ 2 / 2 + g ^ 2 / 2 = 0 by ring, Real.exp_zero]
  have hI_le : ((1 / 2) * ((g / 2) ^ 2 + 1) * (TauCeti.Real.erf (g / √2) + 1)) ≤ 1 / 2 := by
    have hrw : (1 / 2) * ((g / 2) ^ 2 + 1) * (TauCeti.Real.erf (g / √2) + 1) =
        ((g ^ 2 + 4) / 4) * ProbabilityTheory.gaussianQ (-g) := by
      rw [← hq]; ring
    rw [hrw]
    have hstep1 : ((g ^ 2 + 4) / 4) * ProbabilityTheory.gaussianQ (-g) ≤
        ((g ^ 2 + 4) / 8) * Real.exp (-g ^ 2 / 2) := by
      nlinarith [sq_nonneg g]
    have hstep2 : ((g ^ 2 + 4) / 8) * Real.exp (-g ^ 2 / 2) ≤
        ((2 * g ^ 2 + 4) / 8) * Real.exp (-g ^ 2 / 2) := by
      have : (g ^ 2 + 4) / 8 ≤ (2 * g ^ 2 + 4) / 8 := by nlinarith [sq_nonneg g]
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    have hstep3 : ((2 * g ^ 2 + 4) / 8) * Real.exp (-g ^ 2 / 2) =
        (1 / 2) * (Real.exp (-g ^ 2 / 2) * (g ^ 2 / 2 + 1)) := by ring
    linarith
  linarith

/-- For every `g : ℝ`, the true Gaussian integral `∫ h, fq1Bar g h 1 0 ∂N(0, 1)` is nonpositive. -/
theorem integral_fq1Bar_one_zero_nonpos (g : ℝ) :
    ∫ h : ℝ, fq1Bar g h 1 0 ∂(gaussianReal 0 1) ≤ 0 := by
  have hp : ∀ h : ℝ, fq1Bar g h 1 0 ≤ relu g * h := by
    intro h
    have hle := fq1Bar_le_fq1InnerObj (g₁ := g) (h₂ := h) (gbar1 := 1) (γ := 0)
      one_pos (by norm_num) g
    rw [fq1InnerObj_def] at hle
    simpa using hle
  have hint_rhs : Integrable (fun h : ℝ ↦ relu g * h) (gaussianReal 0 1) :=
    ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).const_mul (relu g)
  calc ∫ h : ℝ, fq1Bar g h 1 0 ∂(gaussianReal 0 1)
      ≤ ∫ h : ℝ, relu g * h ∂(gaussianReal 0 1) :=
        integral_mono (integrable_fq1Bar_snd g one_pos (by norm_num)) hint_rhs hp
    _ = relu g * ∫ h : ℝ, h ∂(gaussianReal 0 1) := integral_const_mul _ _
    _ = 0 := by simp

end

end Papers.arxiv_2412_19677
